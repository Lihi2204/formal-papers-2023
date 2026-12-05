module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub N. Aliyev, "Geometric Properties of
   Planar and Spherical Interception Curves", arXiv:2305.07873 (v1),
   https://arxiv.org/abs/2305.07873, DOI: https://doi.org/10.3390/axioms12070704. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07873.PlanarCurve
public import Papers.arxiv_2305_07873.SphericalCurve
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Geometry.Manifold.Instances.Sphere

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Mercator and Stereographic Projections of the Spherical Interception Curve

Formalization of the Mercator projection, stereographic projection, spherical spiral, and
Table 1 correspondence from Section 3 of Yagub N. Aliyev,
*Geometric Properties of Planar and Spherical Interception Curves* (`arXiv:2305.07873v1`).

## Main definitions

* `Papers.«arxiv-2305.07873».mercatorLatY` — vertical Mercator projection coordinate
  `ln tan(π / 4 + lat / 2)`.
* `Papers.«arxiv-2305.07873».mercatorCurveY` — Mercator curve `y(x) = ln coth(x / 2)`.
* `Papers.«arxiv-2305.07873».sphericalSpiralPt` — spherical spiral (rhumb line)
  `(cos θ / cosh θ, sin θ / cosh θ, tanh θ)`.
* `Papers.«arxiv-2305.07873».stereoProj` — stereographic projection from North Pole `B(0, 0, 1)`
  onto `z = 0`.
* `Papers.«arxiv-2305.07873».cylinderHelixPt` — 3D helix `(cos θ, sin θ, θ)` on the unit
  cylinder `x^2 + y^2 = 1`.
* `Papers.«arxiv-2305.07873».cylinderMercatorPt` — 3D Mercator curve
  `(cos θ, sin θ, ln coth(θ / 2))` on the unit cylinder `x^2 + y^2 = 1`.

## Main results

* `Papers.«arxiv-2305.07873».mercator_of_gudermannian_eq` — Mercator image of the spherical
  interception curve is `y = ln coth(x / 2)`.
* `Papers.«arxiv-2305.07873».mercator_of_sphericalSpiral_eq` — Mercator image of the spherical
  spiral is the helix `y = x`.
* `Papers.«arxiv-2305.07873».mercatorCurveY_involutive` — self-inverse symmetry `y(y(x)) = x`.
* `Papers.«arxiv-2305.07873».hasDerivAt_mercatorCurveY_and_cot_BPT` — slope `-1 / sinh θ` matches
  `cot ∠BPT` on `S^2`.
* `Papers.«arxiv-2305.07873».sphericalSpiral_meridian_angle` — the spherical spiral meets
  meridians at constant angle `π / 4`.
* `Papers.«arxiv-2305.07873».mercator_spiral_and_orthogonal_intersection`,
  `Papers.«arxiv-2305.07873».curves_orthogonal_intersection_all_surfaces` — orthogonal
  intersection of the interception curve and spherical spiral at `x₀ = ln(1 + √2)` on `S^2`,
  the cylinder, and `ℝ²`.
* `Papers.«arxiv-2305.07873».stereoProj_curves_and_asymptote` — stereographic images
  `r = coth(θ / 2)` (with horizontal asymptote `y = 2`) and `r = e^θ`.
* `Papers.«arxiv-2305.07873».cylinder_curves_on_unit_cylinder_and_orthogonal` — unit-cylinder
  membership of `cylinderHelixPt` and `cylinderMercatorPt` and their orthogonal intersection at
  `x₀ = ln(1 + √2)`.
* `Papers.«arxiv-2305.07873».stereoProj_eq_stereographic` — canonical bridge between `stereoProj`
  and Mathlib's `stereographic` projection onto `(ℝ ∙ B)ᗮ`.
* `Papers.«arxiv-2305.07873».mercator_chart_orthogonal_intersection` — explicit orthogonal tangent
  vectors `(1, -1)` and `(1, 1)` (inner product `0`, angle `π / 2`) on the Mercator `(x, y)` chart.
-/

open Filter Topology Set

public section

namespace Papers.arxiv_2305_07873

/-! ### Projection and Spiral Definitions -/

/-- Vertical Mercator projection coordinate `y = ln tan(π / 4 + lat / 2)` as a function of
latitude `lat = π / 2 - φ`. -/
@[expose] noncomputable def mercatorLatY (lat : ℝ) : ℝ :=
  Real.log (Real.tan (Real.pi / 4 + lat / 2))

lemma mercatorLatY_def (lat : ℝ) :
    mercatorLatY lat = Real.log (Real.tan (Real.pi / 4 + lat / 2)) := rfl

/-- Mercator projection curve `y(x) = ln coth(x / 2)` on the cylinder `(x, y)` for `x > 0`. -/
@[expose] noncomputable def mercatorCurveY (x : ℝ) : ℝ :=
  Real.log (Real.coth (x / 2))

lemma mercatorCurveY_def (x : ℝ) :
    mercatorCurveY x = Real.log (Real.coth (x / 2)) := rfl

/-- The spherical spiral (rhumb line / loxodrome at angle `π / 4`)
`(cos θ / cosh θ, sin θ / cosh θ, tanh θ)` from Table 1. -/
@[expose] noncomputable def sphericalSpiralPt (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePt (Real.cos θ / Real.cosh θ) (Real.sin θ / Real.cosh θ) (Real.tanh θ)

lemma sphericalSpiralPt_def (θ : ℝ) :
    sphericalSpiralPt θ =
      spacePt (Real.cos θ / Real.cosh θ) (Real.sin θ / Real.cosh θ) (Real.tanh θ) := rfl

/-- Stereographic projection from North Pole `B(0, 0, 1)` onto the equatorial plane `z = 0`. -/
@[expose] noncomputable def stereoProj (P : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  planePt (P 0 / (1 - P 2)) (P 1 / (1 - P 2))

lemma stereoProj_def (P : EuclideanSpace ℝ (Fin 3)) :
    stereoProj P = planePt (P 0 / (1 - P 2)) (P 1 / (1 - P 2)) := rfl

/-- Helix `(cos θ, sin θ, θ)` on the unit cylinder `x^2 + y^2 = 1`, representing the Mercator
projection of the spherical spiral (`untitled-2.tex`, Section 3 and Table 1). -/
@[expose] noncomputable def cylinderHelixPt (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePt (Real.cos θ) (Real.sin θ) θ

lemma cylinderHelixPt_def (θ : ℝ) :
    cylinderHelixPt θ = spacePt (Real.cos θ) (Real.sin θ) θ := rfl

/-- Mercator-projected interception curve `(cos θ, sin θ, ln coth(θ / 2))` on the unit cylinder
`x^2 + y^2 = 1` (`untitled-2.tex`, Section 3 and Table 1). -/
@[expose] noncomputable def cylinderMercatorPt (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePt (Real.cos θ) (Real.sin θ) (mercatorCurveY θ)

lemma cylinderMercatorPt_def (θ : ℝ) :
    cylinderMercatorPt θ = spacePt (Real.cos θ) (Real.sin θ) (mercatorCurveY θ) := rfl

theorem norm_sphericalSpiralPt (θ : ℝ) : ‖sphericalSpiralPt θ‖ = 1 := by
  rw [sphericalSpiralPt_def, norm_spacePt_eq_one_iff, Real.tanh_eq_sinh_div_cosh]
  have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h2 : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  have hc : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  field_simp [hc]
  linarith [h1, h2]

theorem sphericalSpiralPt_mem_sphere (θ : ℝ) :
    sphericalSpiralPt θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  mem_unitSphere_iff.mpr (norm_sphericalSpiralPt θ)

/-! ### Vector Calculus Helpers -/

private lemma hasDerivAt_spacePt {f g h : ℝ → ℝ} {θ df dg dh : ℝ}
    (hf : HasDerivAt f df θ) (hg : HasDerivAt g dg θ) (hh : HasDerivAt h dh θ) :
    HasDerivAt (fun t : ℝ ↦ spacePt (f t) (g t) (h t)) (spacePt df dg dh) θ := by
  let e0 := ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 0
  let e1 := ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 1
  let e2 := ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 2
  have hpi : HasDerivAt (fun t : ℝ ↦ e0 (f t) + e1 (g t) + e2 (h t))
      (e0 df + e1 dg + e2 dh) θ :=
    ((e0.hasFDerivAt.comp_hasDerivAt θ hf).add
      (e1.hasFDerivAt.comp_hasDerivAt θ hg)).add
      (e2.hasFDerivAt.comp_hasDerivAt θ hh)
  have hfn : (fun t : ℝ ↦ e0 (f t) + e1 (g t) + e2 (h t)) =
      fun t : ℝ ↦ ![f t, g t, h t] := by
    ext t i; fin_cases i <;> simp [e0, e1, e2]
  have hval : e0 df + e1 dg + e2 dh = ![df, dg, dh] := by
    ext i; fin_cases i <;> simp [e0, e1, e2]
  rw [hfn, hval] at hpi
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    θ hpi

private lemma hasDerivAt_planePt {f g : ℝ → ℝ} {θ df dg : ℝ}
    (hf : HasDerivAt f df θ) (hg : HasDerivAt g dg θ) :
    HasDerivAt (fun t : ℝ ↦ planePt (f t) (g t)) (planePt df dg) θ := by
  let e0 := ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 0
  let e1 := ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 1
  have hpi : HasDerivAt (fun t : ℝ ↦ e0 (f t) + e1 (g t)) (e0 df + e1 dg) θ :=
    (e0.hasFDerivAt.comp_hasDerivAt θ hf).add (e1.hasFDerivAt.comp_hasDerivAt θ hg)
  have hfn : (fun t : ℝ ↦ e0 (f t) + e1 (g t)) = fun t : ℝ ↦ ![f t, g t] := by
    ext t i; fin_cases i <;> simp [e0, e1]
  have hval : e0 df + e1 dg = ![df, dg] := by
    ext i; fin_cases i <;> simp [e0, e1]
  rw [hfn, hval] at hpi
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    θ hpi

private lemma hasDerivAt_sphericalSpiralPt (θ : ℝ) :
    HasDerivAt sphericalSpiralPt
      (spacePt
        ((-Real.sin θ - Real.cos θ * Real.tanh θ) / Real.cosh θ)
        ((Real.cos θ - Real.sin θ * Real.tanh θ) / Real.cosh θ)
        ((Real.cosh θ ^ 2)⁻¹)) θ := by
  have hc : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  have hch : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  have hx : HasDerivAt (fun t : ℝ ↦ Real.cos t / Real.cosh t)
      ((-Real.sin θ - Real.cos θ * Real.tanh θ) / Real.cosh θ) θ := by
    convert (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_cosh θ) hc using 1
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc]
  have hy : HasDerivAt (fun t : ℝ ↦ Real.sin t / Real.cosh t)
      ((Real.cos θ - Real.sin θ * Real.tanh θ) / Real.cosh θ) θ := by
    convert (Real.hasDerivAt_sin θ).div (Real.hasDerivAt_cosh θ) hc using 1
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc]
  have hz : HasDerivAt Real.tanh ((Real.cosh θ ^ 2)⁻¹) θ := by
    have heq : Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t := by
      ext t
      exact Real.tanh_eq_sinh_div_cosh t
    rw [heq]
    convert (Real.hasDerivAt_sinh θ).div (Real.hasDerivAt_cosh θ) hc using 1
    have h1 : Real.cosh θ * Real.cosh θ - Real.sinh θ * Real.sinh θ = 1 := by
      linear_combination hch
    rw [h1, one_div]
  exact hasDerivAt_spacePt hx hy hz

private lemma coth_half_eq {z : ℝ} (hz : z ≠ 0) :
    Real.coth (z / 2) = (Real.exp z + 1) / (Real.exp z - 1) := by
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  have hsq : Real.exp (z / 2) ^ 2 = Real.exp z := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsub : Real.exp z - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hz (Real.exp_injective (h.trans Real.exp_zero.symm))
  have hsub_e : Real.exp (z / 2) ^ 2 - 1 ≠ 0 := by
    rw [hsq]
    exact hsub
  field_simp [(Real.exp_pos (z / 2)).ne', hsub, hsub_e]
  rw [hsq]
  ring

private lemma hasDerivAt_coth_half {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.coth (s / 2)) (-(2 * Real.sinh (t / 2) ^ 2)⁻¹) t := by
  have hd_div : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const 2
  have hd0 : HasDerivAt (Real.coth ∘ fun s : ℝ ↦ s / 2)
      ((-1 / Real.sinh (t / 2) ^ 2) * (1 / 2)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_coth (div_ne_zero ht two_ne_zero)) hd_div
  have hval : (-1 / Real.sinh (t / 2) ^ 2) * (1 / 2) = -(2 * Real.sinh (t / 2) ^ 2)⁻¹ := by
    ring
  exact hval ▸ hd0

private lemma log_one_add_sqrt_two_vals :
    0 < Real.log (1 + Real.sqrt 2) ∧
    Real.sinh (Real.log (1 + Real.sqrt 2)) = 1 ∧
    Real.cosh (Real.log (1 + Real.sqrt 2)) = Real.sqrt 2 ∧
    Real.coth (Real.log (1 + Real.sqrt 2) / 2) = 1 + Real.sqrt 2 := by
  set x₀ := Real.log (1 + Real.sqrt 2)
  have harg : 0 < 1 + Real.sqrt 2 := by positivity
  have hx₀_pos : 0 < x₀ := Real.log_pos (by linarith [Real.sqrt_pos.mpr zero_lt_two])
  have hexp : Real.exp x₀ = 1 + Real.sqrt 2 := Real.exp_log harg
  have hrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsinh : Real.sinh x₀ = 1 := by
    rw [Real.sinh_eq, Real.exp_neg, hexp]
    field_simp [harg.ne']
    linear_combination hrt2
  have hcosh : Real.cosh x₀ = Real.sqrt 2 := by
    rw [Real.cosh_eq, Real.exp_neg, hexp]
    field_simp [harg.ne']
    linarith [hrt2]
  have hcoth_half : Real.coth (x₀ / 2) = 1 + Real.sqrt 2 := by
    have hsub_r : 1 + Real.sqrt 2 - 1 = Real.sqrt 2 := by ring
    rw [coth_half_eq hx₀_pos.ne', hexp, hsub_r]
    field_simp [hrt2_ne]
    linear_combination -hrt2
  exact ⟨hx₀_pos, hsinh, hcosh, hcoth_half⟩

/-! ### Mercator Projection Properties -/

/-- Under Mercator projection, the spherical interception curve `φ = Real.gudermannian θ` maps to
`y = ln coth(θ / 2)` for all `θ : ℝ`. -/
theorem mercator_of_gudermannian_eq (θ : ℝ) :
    mercatorLatY (Real.pi / 2 - Real.gudermannian θ) = mercatorCurveY θ := by
  rw [mercatorLatY_def, mercatorCurveY_def]
  have harg : Real.pi / 4 + (Real.pi / 2 - Real.gudermannian θ) / 2 =
      Real.pi / 2 - Real.gudermannian θ / 2 := by ring
  rw [harg, Real.tan_pi_div_two_sub, Real.gudermannian_eq_two_arctan_tanh_half]
  have hhalf : 2 * Real.arctan (Real.tanh (θ / 2)) / 2 = Real.arctan (Real.tanh (θ / 2)) := by
    ring
  rw [hhalf, Real.tan_arctan, ← Real.coth_eq_inv_tanh]

/-- Under Mercator projection, the spherical spiral `sphericalSpiralPt θ` maps to the helix
`y = x` on the cylinder. -/
theorem mercator_of_sphericalSpiral_eq (θ : ℝ) :
    mercatorLatY (Real.pi / 2 - sphericalDist northPoleB (sphericalSpiralPt θ)) = θ := by
  have hmem := Real.gudermannian_mem_Ioo θ
  have h0 : 0 ≤ Real.pi / 2 - Real.gudermannian θ := by linarith [hmem.2]
  have hpi : Real.pi / 2 - Real.gudermannian θ ≤ Real.pi := by linarith [hmem.1]
  have hdist :
      sphericalDist northPoleB (sphericalSpiralPt θ) = Real.pi / 2 - Real.gudermannian θ := by
    refine sphericalDist_eq_of_cos_eq norm_northPoleB (norm_sphericalSpiralPt θ) h0 hpi ?_
    rw [northPoleB_def, sphericalSpiralPt_def, inner_spacePt, Real.cos_pi_div_two_sub,
      Real.sin_gudermannian]
    ring
  rw [hdist]
  have hlat : Real.pi / 2 - (Real.pi / 2 - Real.gudermannian θ) = Real.gudermannian θ := by ring
  rw [hlat, mercatorLatY_def]
  have hadd : Real.pi / 4 + Real.gudermannian θ / 2 = Real.gudermannian θ / 2 + Real.pi / 4 := by
    ring
  rw [hadd, ← Real.invGudermannian_eq_log_tan hmem, Real.invGudermannian_gudermannian]

/-- `y(x) = ln coth(x / 2)` is self-inverse (`y(y(x)) = x`) for `x > 0`, expressing reflection
symmetry of the Mercator-projected interception curve across the line `y = x`. -/
theorem mercatorCurveY_involutive {x : ℝ} (hx : 0 < x) :
    mercatorCurveY (mercatorCurveY x) = x := by
  unfold mercatorCurveY
  have hcoth_gt : 1 < Real.coth (x / 2) := Real.one_lt_coth_of_pos (half_pos hx)
  set y := Real.log (Real.coth (x / 2))
  have hy_pos : 0 < y := Real.log_pos hcoth_gt
  have hexp_y : Real.exp y = Real.coth (x / 2) := Real.exp_log (by linarith)
  have hsub_x : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hx).ne'
  rw [coth_half_eq hy_pos.ne', hexp_y, coth_half_eq hx.ne']
  have hnum : (Real.exp x + 1) / (Real.exp x - 1) + 1 = 2 * Real.exp x / (Real.exp x - 1) := by
    rw [div_add_one hsub_x]
    congr 1
    ring
  have hden : (Real.exp x + 1) / (Real.exp x - 1) - 1 = 2 / (Real.exp x - 1) := by
    rw [div_sub_one hsub_x]
    congr 1
    ring
  rw [hnum, hden]
  have hdiv : 2 * Real.exp x / (Real.exp x - 1) / (2 / (Real.exp x - 1)) = Real.exp x := by
    field_simp [hsub_x]
  rw [hdiv, Real.log_exp]

/-- Derivative of the Mercator curve `y'(θ) = -1 / sinh θ`, matching `cot ∠BPT` on `S^2`
by conformality of the Mercator projection. -/
theorem hasDerivAt_mercatorCurveY_and_cot_BPT {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt mercatorCurveY (-(Real.sinh θ)⁻¹) θ ∧
      Real.cos
          (InnerProductGeometry.sphericalAngle
            ⟨northPoleB, northPoleB_mem_sphere⟩
            ⟨sphericalPt θ (Real.gudermannian θ),
              sphericalPt_mem_sphere θ (Real.gudermannian θ)⟩
            ⟨sphericalTangentT θ, sphericalTangentT_mem_sphere θ⟩) /
        Real.sin
          (InnerProductGeometry.sphericalAngle
            ⟨northPoleB, northPoleB_mem_sphere⟩
            ⟨sphericalPt θ (Real.gudermannian θ),
              sphericalPt_mem_sphere θ (Real.gudermannian θ)⟩
            ⟨sphericalTangentT θ, sphericalTangentT_mem_sphere θ⟩) =
          -(Real.sinh θ)⁻¹ := by
  have hsinh_half : 0 < Real.sinh (θ / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hcosh_half : 0 < Real.cosh (θ / 2) := Real.cosh_pos (θ / 2)
  have hcoth_pos : 0 < Real.coth (θ / 2) := Real.coth_pos_of_pos (by linarith)
  have hd_coth : HasDerivAt (fun t : ℝ ↦ Real.coth (t / 2))
      (-(2 * Real.sinh (θ / 2) ^ 2)⁻¹) θ := hasDerivAt_coth_half hθ.ne'
  refine ⟨?_, ?_⟩
  · unfold mercatorCurveY
    convert hd_coth.log hcoth_pos.ne' using 1
    rw [Real.coth_def]
    have hsinh_double : Real.sinh θ = 2 * Real.sinh (θ / 2) * Real.cosh (θ / 2) := by
      have h2 : 2 * (θ / 2) = θ := by ring
      conv_lhs => rw [← h2, Real.sinh_two_mul]
    rw [hsinh_double]
    field_simp [hsinh_half.ne', hcosh_half.ne']
  · rw [theorem5_part4 hθ]
    have hPQ := sphericalDist_sphericalPt_equatorPt θ
      (Real.neg_pi_div_two_lt_gudermannian θ).le (Real.gudermannian_lt_pi_div_two θ).le
    rw [hPQ]
    have hang : Real.pi / 2 - Real.gudermannian θ + Real.pi / 2 =
        Real.pi - Real.gudermannian θ := by ring
    rw [hang, Real.cos_pi_sub, Real.sin_pi_sub, ← Real.tan_gudermannian θ,
      Real.tan_eq_sin_div_cos]
    have hsinφ_pos : 0 < Real.sin (Real.gudermannian θ) :=
      Real.sin_pos_of_mem_Ioo
        ⟨gudermannian_pos hθ, by linarith [Real.gudermannian_lt_pi_div_two θ, Real.pi_pos]⟩
    have hcosφ_pos : 0 < Real.cos (Real.gudermannian θ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.neg_pi_div_two_lt_gudermannian θ, Real.pi_pos],
        Real.gudermannian_lt_pi_div_two θ⟩
    field_simp [hsinφ_pos.ne', hcosφ_pos.ne']

/-! ### Spherical Spiral Meridian Angle and Orthogonal Intersections -/

/-- The spherical spiral `sphericalSpiralPt θ` intersects every meridian at the constant angle
`π / 4` relative to the unit northward meridian tangent
`(-cos θ tanh θ, -sin θ tanh θ, sech θ)`. -/
theorem sphericalSpiral_meridian_angle (θ : ℝ) :
    InnerProductGeometry.angle (deriv sphericalSpiralPt θ)
      (spacePt (-(Real.cos θ * Real.tanh θ)) (-(Real.sin θ * Real.tanh θ)) (Real.cosh θ)⁻¹) =
      Real.pi / 4 := by
  set m := spacePt (-(Real.cos θ * Real.tanh θ)) (-(Real.sin θ * Real.tanh θ)) (Real.cosh θ)⁻¹
  have hc_pos : 0 < Real.cosh θ := Real.cosh_pos θ
  have hc : Real.cosh θ ≠ 0 := hc_pos.ne'
  have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h2 : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  rw [(hasDerivAt_sphericalSpiralPt θ).deriv]
  set v := spacePt
    ((-Real.sin θ - Real.cos θ * Real.tanh θ) / Real.cosh θ)
    ((Real.cos θ - Real.sin θ * Real.tanh θ) / Real.cosh θ)
    ((Real.cosh θ ^ 2)⁻¹)
  have hm_norm : ‖m‖ = 1 := by
    rw [norm_spacePt_eq_one_iff, Real.tanh_eq_sinh_div_cosh]
    field_simp [hc]
    linear_combination Real.sinh θ ^ 2 * h1 - h2
  have hv_norm : ‖v‖ = Real.sqrt 2 / Real.cosh θ := by
    have hsq : ‖v‖ ^ 2 = (Real.sqrt 2 / Real.cosh θ) ^ 2 := by
      rw [norm_spacePt_sq, Real.tanh_eq_sinh_div_cosh]
      have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      field_simp [hc]
      rw [hrt2_sq]
      linear_combination (Real.cosh θ ^ 2 + Real.sinh θ ^ 2) * h1 - h2
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hvm : inner ℝ v m = (Real.cosh θ)⁻¹ := by
    rw [inner_spacePt, Real.tanh_eq_sinh_div_cosh]
    field_simp [hc]
    linear_combination Real.sinh θ ^ 2 * h1 - h2
  apply Real.injOn_cos
  · exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  · rw [InnerProductGeometry.cos_angle, hvm, hv_norm, hm_norm, mul_one, Real.cos_pi_div_four]
    have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [hc, hrt2]
    linarith [hrt2_sq]

/-- Spherical spiral membership on `S^2` and orthogonal intersection on the Mercator cylinder
at `x₀ = ln(1 + √2)`. -/
theorem mercator_spiral_and_orthogonal_intersection :
    (∀ θ : ℝ, sphericalSpiralPt θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    (∃ x₀ : ℝ, 0 < x₀ ∧ mercatorCurveY x₀ = x₀ ∧
      HasDerivAt mercatorCurveY (-1) x₀) := by
  refine ⟨sphericalSpiralPt_mem_sphere, ?_⟩
  obtain ⟨hx₀_pos, hsinh, _, hcoth_half⟩ := log_one_add_sqrt_two_vals
  refine ⟨Real.log (1 + Real.sqrt 2), hx₀_pos, ?_, ?_⟩
  · unfold mercatorCurveY
    rw [hcoth_half]
  · have hd := (hasDerivAt_mercatorCurveY_and_cot_BPT hx₀_pos).1
    rw [hsinh, inv_one] at hd
    exact hd

/-- Stereographic projection of the spherical interception curve has polar equation
`r = coth(θ / 2) = (tan(φ / 2))⁻¹` with horizontal asymptote `y = 2` as `x → +∞` (`θ → 0⁺`),
while stereographic projection of the spherical spiral is the logarithmic spiral `r = e^θ`. -/
theorem stereoProj_curves_and_asymptote :
    (∀ {θ : ℝ}, 0 < θ →
      stereoProj (sphericalPt θ (Real.gudermannian θ)) =
        planePt (Real.coth (θ / 2) * Real.cos θ) (Real.coth (θ / 2) * Real.sin θ) ∧
      ‖stereoProj (sphericalPt θ (Real.gudermannian θ))‖ = Real.coth (θ / 2) ∧
      Real.coth (θ / 2) = (Real.tan (Real.gudermannian θ / 2))⁻¹) ∧
    Tendsto (fun θ : ℝ ↦ stereoProj (sphericalPt θ (Real.gudermannian θ)) 0)
      (nhdsWithin 0 (Ioi 0)) atTop ∧
    Tendsto (fun θ : ℝ ↦ stereoProj (sphericalPt θ (Real.gudermannian θ)) 1)
      (nhdsWithin 0 (Ioi 0)) (nhds 2) ∧
    (∀ θ : ℝ,
      stereoProj (sphericalSpiralPt θ) =
        planePt (Real.exp θ * Real.cos θ) (Real.exp θ * Real.sin θ) ∧
      ‖stereoProj (sphericalSpiralPt θ)‖ = Real.exp θ) := by
  have hgd_formula : ∀ {θ : ℝ}, 0 < θ →
      stereoProj (sphericalPt θ (Real.gudermannian θ)) =
        planePt (Real.coth (θ / 2) * Real.cos θ) (Real.coth (θ / 2) * Real.sin θ) ∧
      ‖stereoProj (sphericalPt θ (Real.gudermannian θ))‖ = Real.coth (θ / 2) ∧
      Real.coth (θ / 2) = (Real.tan (Real.gudermannian θ / 2))⁻¹ := by
    intro θ hθ
    set φ := Real.gudermannian θ
    have hφ_pos : 0 < φ := gudermannian_pos hθ
    have hφ_lt : φ < Real.pi / 2 := Real.gudermannian_lt_pi_div_two θ
    have hcoth_eq : Real.sin φ / (1 - Real.cos φ) = Real.coth (θ / 2) := by
      rw [Real.sin_gudermannian, Real.cos_gudermannian, Real.tanh_eq_sinh_div_cosh, Real.coth_def]
      have h2 : 2 * (θ / 2) = θ := by ring
      have hsin2 : Real.sinh θ = 2 * Real.sinh (θ / 2) * Real.cosh (θ / 2) := by
        conv_lhs => rw [← h2, Real.sinh_two_mul]
      have hcos2 : Real.cosh θ = Real.cosh (θ / 2) ^ 2 + Real.sinh (θ / 2) ^ 2 := by
        conv_lhs => rw [← h2, Real.cosh_two_mul]
      have hch : Real.cosh (θ / 2) ^ 2 - Real.sinh (θ / 2) ^ 2 = 1 :=
        Real.cosh_sq_sub_sinh_sq (θ / 2)
      have hs_half : Real.sinh (θ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
      have hden : Real.cosh (θ / 2) ^ 2 + Real.sinh (θ / 2) ^ 2 ≠ 0 := by positivity
      have hden1 : 1 - (Real.cosh (θ / 2) ^ 2 + Real.sinh (θ / 2) ^ 2)⁻¹ ≠ 0 := by
        rw [← hcos2]
        have hgt : 1 < Real.cosh θ := Real.one_lt_cosh.mpr hθ.ne'
        have hlt1 : (Real.cosh θ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
        linarith
      rw [hsin2, hcos2, div_eq_div_iff (by positivity) hs_half]
      field_simp [hden]
      linear_combination -hch
    have hproj : stereoProj (sphericalPt θ φ) =
        planePt (Real.coth (θ / 2) * Real.cos θ) (Real.coth (θ / 2) * Real.sin θ) := by
      rw [stereoProj_def, sphericalPt_def]
      simp only [spacePt_apply_zero, spacePt_apply_one, spacePt_apply_two]
      congr 1 <;>
      · rw [← hcoth_eq]
        ring
    have hnorm : ‖stereoProj (sphericalPt θ φ)‖ = Real.coth (θ / 2) := by
      rw [hproj, norm_planePt]
      have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hrad : (Real.coth (θ / 2) * Real.cos θ) ^ 2 + (Real.coth (θ / 2) * Real.sin θ) ^ 2 =
          Real.coth (θ / 2) ^ 2 := by
        linear_combination Real.coth (θ / 2) ^ 2 * h1
      rw [hrad, Real.sqrt_sq (Real.coth_pos_of_pos (by linarith)).le]
    have htan_inv : Real.coth (θ / 2) = (Real.tan (φ / 2))⁻¹ := by
      dsimp [φ]
      rw [Real.gudermannian_eq_two_arctan_tanh_half, mul_div_cancel_left₀ _ two_ne_zero,
        Real.tan_arctan, Real.coth_eq_inv_tanh]
    exact ⟨hproj, hnorm, htan_inv⟩
  have hhalf : Tendsto (fun θ : ℝ ↦ θ / 2) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun θ : ℝ ↦ θ / 2) := continuous_id.div_const 2
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact half_pos (mem_Ioi.mp hθ)
  refine ⟨hgd_formula, ?_, ?_, ?_⟩
  · have hnum : Tendsto (fun θ : ℝ ↦ Real.cosh (θ / 2) * Real.cos θ)
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hc : Continuous (fun θ : ℝ ↦ Real.cosh (θ / 2) * Real.cos θ) :=
        (Real.continuous_cosh.comp (continuous_id.div_const 2)).mul Real.continuous_cos
      exact ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).trans_eq (by simp)
    have hsinh_gt : Tendsto (fun θ : ℝ ↦ Real.sinh (θ / 2))
        (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun θ : ℝ ↦ Real.sinh (θ / 2)) :=
          Real.continuous_sinh.comp (continuous_id.div_const 2)
        simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with θ hθ
        exact Real.sinh_pos_iff.mpr (half_pos (mem_Ioi.mp hθ))
    have hinv : Tendsto (fun θ : ℝ ↦ (Real.sinh (θ / 2))⁻¹) (nhdsWithin 0 (Ioi 0)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsinh_gt
    have hprod := hnum.pos_mul_atTop zero_lt_one hinv
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    rw [(hgd_formula hθ).1]
    simp only [planePt_apply_zero, Real.coth_def]
    ring
  · have hsin_slope : Tendsto (fun θ : ℝ ↦ Real.sin θ / θ) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simp only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul,
        inv_mul_eq_div] at hd
      exact hd.mono_left
        (nhdsWithin_mono 0 (fun (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt (mem_Ioi.mp hx)))
    have hsinh_slope : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hd := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
      simp only [zero_add, Real.sinh_zero, sub_zero, Real.cosh_zero, smul_eq_mul,
        inv_mul_eq_div] at hd
      exact hd.mono_left
        (nhdsWithin_mono 0 (fun (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt (mem_Ioi.mp hx)))
    have hsinh_half_slope :
        Tendsto (fun θ : ℝ ↦ (θ / 2) / Real.sinh (θ / 2)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have hcomp := (hsinh_slope.comp hhalf).inv₀ one_ne_zero
      rw [inv_one] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with θ _
      simp [Function.comp, inv_div]
    have hcosh_lim : Tendsto (fun θ : ℝ ↦ (2 : ℝ) * Real.cosh (θ / 2))
        (nhdsWithin 0 (Ioi 0)) (nhds 2) := by
      have hc : Continuous (fun θ : ℝ ↦ (2 : ℝ) * Real.cosh (θ / 2)) :=
        continuous_const.mul (Real.continuous_cosh.comp (continuous_id.div_const 2))
      exact ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).trans_eq (by simp)
    have hprod := hcosh_lim.mul (hsin_slope.mul hsinh_half_slope)
    rw [mul_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ0 : (θ : ℝ) ≠ 0 := (mem_Ioi.mp hθ).ne'
    have hs_half : Real.sinh (θ / 2) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (half_pos (mem_Ioi.mp hθ))).ne'
    rw [(hgd_formula hθ).1]
    simp only [planePt_apply_one, Real.coth_def]
    field_simp [hθ0, hs_half]
  · intro θ
    have hcosh_pos : 0 < Real.cosh θ := Real.cosh_pos θ
    have hratio : (Real.cosh θ)⁻¹ / (1 - Real.tanh θ) = Real.exp θ := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
      have he_ne : Real.exp θ ≠ 0 := (Real.exp_pos θ).ne'
      field_simp [he_ne, hcosh_pos.ne']
      ring
    have hproj : stereoProj (sphericalSpiralPt θ) =
        planePt (Real.exp θ * Real.cos θ) (Real.exp θ * Real.sin θ) := by
      rw [stereoProj_def, sphericalSpiralPt_def]
      simp only [spacePt_apply_zero, spacePt_apply_one, spacePt_apply_two, div_eq_mul_inv]
      congr 1 <;>
      · rw [mul_assoc, ← div_eq_mul_inv, hratio]
        ring
    refine ⟨hproj, ?_⟩
    rw [hproj, norm_planePt]
    have h1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hrad : (Real.exp θ * Real.cos θ) ^ 2 + (Real.exp θ * Real.sin θ) ^ 2 =
        Real.exp θ ^ 2 := by
      linear_combination Real.exp θ ^ 2 * h1
    rw [hrad, Real.sqrt_sq (Real.exp_pos θ).le]

/-- At `x₀ = ln(1 + √2)`, the spherical interception curve and the spherical spiral intersect
orthogonally on `S^2`, on the Mercator cylinder (`y = ln coth(x / 2)` and `y = x`), and under
stereographic projection on `ℝ²`. -/
theorem curves_orthogonal_intersection_all_surfaces :
    let x₀ : ℝ := Real.log (1 + Real.sqrt 2)
    sphericalPt x₀ (Real.gudermannian x₀) = sphericalSpiralPt x₀ ∧
      inner ℝ (deriv (fun t : ℝ ↦ sphericalPt t (Real.gudermannian t)) x₀)
        (deriv sphericalSpiralPt x₀) = 0 ∧
      mercatorCurveY x₀ = x₀ ∧
      HasDerivAt mercatorCurveY (-1) x₀ ∧
      stereoProj (sphericalPt x₀ (Real.gudermannian x₀)) = stereoProj (sphericalSpiralPt x₀) ∧
      inner ℝ (deriv (fun t : ℝ ↦ stereoProj (sphericalPt t (Real.gudermannian t))) x₀)
        (deriv (fun t : ℝ ↦ stereoProj (sphericalSpiralPt t)) x₀) = 0 := by
  intro x₀
  obtain ⟨hx₀_pos, hsinh, hcosh, hcoth_half⟩ := log_one_add_sqrt_two_vals
  have hrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have htanh : Real.tanh x₀ = (Real.sqrt 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, hsinh, hcosh, one_div]
  have hsin_gd : Real.sin (Real.gudermannian x₀) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sin_gudermannian, htanh]
  have hcos_gd : Real.cos (Real.gudermannian x₀) = (Real.sqrt 2)⁻¹ := by
    rw [Real.cos_gudermannian, hcosh]
  have hpt_eq : sphericalPt x₀ (Real.gudermannian x₀) = sphericalSpiralPt x₀ := by
    rw [sphericalPt_def, sphericalSpiralPt_def, hsin_gd, hcos_gd, htanh, hcosh]
    simp only [div_eq_mul_inv]
  have hsph_orth : inner ℝ (deriv (fun t : ℝ ↦ sphericalPt t (Real.gudermannian t)) x₀)
      (deriv sphericalSpiralPt x₀) = 0 := by
    have hd_gd : HasDerivAt Real.gudermannian (Real.cos (Real.gudermannian x₀)) x₀ :=
      Real.cos_gudermannian x₀ ▸ Real.hasDerivAt_gudermannian x₀
    rw [(hasDerivAt_sphericalPt_comp hd_gd).deriv, (hasDerivAt_sphericalSpiralPt x₀).deriv,
      inner_spacePt, hsin_gd, hcos_gd, htanh, hcosh]
    have h1 : Real.sin x₀ ^ 2 + Real.cos x₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq x₀
    field_simp [hrt2_ne]
    ring_nf
    rw [hrt2_sq]
    linarith [h1]
  have hmerc_eq : mercatorCurveY x₀ = x₀ := by
    unfold mercatorCurveY
    rw [hcoth_half]
  have hmerc_deriv : HasDerivAt mercatorCurveY (-1) x₀ := by
    have hd := (hasDerivAt_mercatorCurveY_and_cot_BPT hx₀_pos).1
    rw [hsinh, inv_one] at hd
    exact hd
  have hst_eq : stereoProj (sphericalPt x₀ (Real.gudermannian x₀)) =
      stereoProj (sphericalSpiralPt x₀) := congrArg stereoProj hpt_eq
  have hst_orth : inner ℝ (deriv (fun t : ℝ ↦ stereoProj (sphericalPt t (Real.gudermannian t))) x₀)
      (deriv (fun t : ℝ ↦ stereoProj (sphericalSpiralPt t)) x₀) = 0 := by
    set r := 1 + Real.sqrt 2
    have hexp : Real.exp x₀ = r := Real.exp_log (by positivity)
    have hderiv_coth : HasDerivAt (fun t : ℝ ↦ Real.coth (t / 2)) (-r) x₀ := by
      have hc_sq : Real.coth (x₀ / 2) ^ 2 - 1 = 1 / Real.sinh (x₀ / 2) ^ 2 :=
        Real.coth_sq_sub_one (half_pos hx₀_pos).ne'
      have hinv_sinh : (Real.sinh (x₀ / 2) ^ 2)⁻¹ = 2 * r := by
        rw [← one_div, ← hc_sq, hcoth_half]
        dsimp [r]
        linear_combination hrt2_sq
      have hx₀_ne : x₀ ≠ 0 := hx₀_pos.ne'
      have hval : -(2 * Real.sinh (x₀ / 2) ^ 2)⁻¹ = -r := by
        rw [mul_inv, hinv_sinh]
        ring
      exact hval ▸ hasDerivAt_coth_half hx₀_ne
    have hd_curve_aux : HasDerivAt
        (fun t : ℝ ↦ planePt (Real.coth (t / 2) * Real.cos t) (Real.coth (t / 2) * Real.sin t))
        (planePt (-r * Real.cos x₀ - r * Real.sin x₀)
          (-r * Real.sin x₀ + r * Real.cos x₀)) x₀ := by
      have hx : HasDerivAt (fun t : ℝ ↦ Real.coth (t / 2) * Real.cos t)
          (-r * Real.cos x₀ - r * Real.sin x₀) x₀ := by
        convert hderiv_coth.mul (Real.hasDerivAt_cos x₀) using 1
        rw [hcoth_half]
        ring
      have hy : HasDerivAt (fun t : ℝ ↦ Real.coth (t / 2) * Real.sin t)
          (-r * Real.sin x₀ + r * Real.cos x₀) x₀ := by
        convert hderiv_coth.mul (Real.hasDerivAt_sin x₀) using 1
        rw [hcoth_half]
      exact hasDerivAt_planePt hx hy
    have hev_curve : (fun t : ℝ ↦ stereoProj (sphericalPt t (Real.gudermannian t))) =ᶠ[nhds x₀]
        fun t : ℝ ↦ planePt (Real.coth (t / 2) * Real.cos t) (Real.coth (t / 2) * Real.sin t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx₀_pos] with t ht
      exact (stereoProj_curves_and_asymptote.1 ht).1
    have hd_curve : HasDerivAt
        (fun t : ℝ ↦ stereoProj (sphericalPt t (Real.gudermannian t)))
        (planePt (-r * Real.cos x₀ - r * Real.sin x₀)
          (-r * Real.sin x₀ + r * Real.cos x₀)) x₀ :=
      hd_curve_aux.congr_of_eventuallyEq hev_curve
    have hsp_eq : (fun t : ℝ ↦ stereoProj (sphericalSpiralPt t)) =
        fun t : ℝ ↦ planePt (Real.exp t * Real.cos t) (Real.exp t * Real.sin t) :=
      funext fun t ↦ (stereoProj_curves_and_asymptote.2.2.2 t).1
    have hd_sp : HasDerivAt (fun t : ℝ ↦ stereoProj (sphericalSpiralPt t))
        (planePt (r * Real.cos x₀ - r * Real.sin x₀)
          (r * Real.sin x₀ + r * Real.cos x₀)) x₀ := by
      rw [hsp_eq]
      have hx : HasDerivAt (fun t : ℝ ↦ Real.exp t * Real.cos t)
          (r * Real.cos x₀ - r * Real.sin x₀) x₀ := by
        convert (Real.hasDerivAt_exp x₀).mul (Real.hasDerivAt_cos x₀) using 1
        rw [hexp]
        ring
      have hy : HasDerivAt (fun t : ℝ ↦ Real.exp t * Real.sin t)
          (r * Real.sin x₀ + r * Real.cos x₀) x₀ := by
        convert (Real.hasDerivAt_exp x₀).mul (Real.hasDerivAt_sin x₀) using 1
        rw [hexp]
      exact hasDerivAt_planePt hx hy
    rw [hd_curve.deriv, hd_sp.deriv, inner_planePt]
    ring
  exact ⟨hpt_eq, hsph_orth, hmerc_eq, hmerc_deriv, hst_eq, hst_orth⟩

/-- Both 3D Mercator curves lie on the unit cylinder `x^2 + y^2 = 1` for all `θ : ℝ`, and they
intersect orthogonally at `x₀ = ln(1 + √2)`. -/
theorem cylinder_curves_on_unit_cylinder_and_orthogonal :
    (∀ θ : ℝ,
      (cylinderHelixPt θ 0) ^ 2 + (cylinderHelixPt θ 1) ^ 2 = 1 ∧
      (cylinderMercatorPt θ 0) ^ 2 + (cylinderMercatorPt θ 1) ^ 2 = 1) ∧
    (let x₀ : ℝ := Real.log (1 + Real.sqrt 2)
    cylinderMercatorPt x₀ = cylinderHelixPt x₀ ∧
      inner ℝ (deriv cylinderMercatorPt x₀) (deriv cylinderHelixPt x₀) = 0) := by
  refine ⟨?_, ?_⟩
  · intro θ
    rw [cylinderHelixPt_def, cylinderMercatorPt_def]
    simp only [spacePt_apply_zero, spacePt_apply_one]
    have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    exact ⟨h1, h1⟩
  · intro x₀
    have hmerc_eq : mercatorCurveY x₀ = x₀ :=
      curves_orthogonal_intersection_all_surfaces.2.2.1
    have hmerc_deriv : HasDerivAt mercatorCurveY (-1) x₀ :=
      curves_orthogonal_intersection_all_surfaces.2.2.2.1
    have hpt : cylinderMercatorPt x₀ = cylinderHelixPt x₀ := by
      rw [cylinderMercatorPt_def, cylinderHelixPt_def, hmerc_eq]
    have hd_merc : HasDerivAt cylinderMercatorPt
        (spacePt (-Real.sin x₀) (Real.cos x₀) (-1)) x₀ :=
      hasDerivAt_spacePt (Real.hasDerivAt_cos x₀) (Real.hasDerivAt_sin x₀) hmerc_deriv
    have hd_helix : HasDerivAt cylinderHelixPt
        (spacePt (-Real.sin x₀) (Real.cos x₀) 1) x₀ :=
      hasDerivAt_spacePt (Real.hasDerivAt_cos x₀) (Real.hasDerivAt_sin x₀) (hasDerivAt_id x₀)
    refine ⟨hpt, ?_⟩
    rw [hd_merc.deriv, hd_helix.deriv, inner_spacePt]
    linear_combination Real.sin_sq_add_cos_sq x₀

/-- Bridge between `stereoProj` (projection onto the equatorial plane `z = 0` with factor
`1 / (1 - z)`) and Mathlib's canonical `stereographic` (projection onto `(ℝ ∙ B)ᗮ` with diameter
factor `2 / (1 - z)`):
`((stereographic norm_northPoleB P : (ℝ ∙ northPoleB)ᗮ) : EuclideanSpace ℝ (Fin 3)) =
  (2 : ℝ) • spacePt (stereoProj P.1 0) (stereoProj P.1 1) 0`. -/
theorem stereoProj_eq_stereographic
    (P : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((stereographic norm_northPoleB P : (ℝ ∙ northPoleB)ᗮ) : EuclideanSpace ℝ (Fin 3)) =
      (2 : ℝ) • spacePt (stereoProj P.1 0) (stereoProj P.1 1) 0 := by
  let u : EuclideanSpace ℝ (Fin 3) := spacePt (P.1 0) (P.1 1) 0
  have hP_decomp : P.1 = u + P.1 2 • northPoleB := by
    ext i
    rw [northPoleB_def]
    fin_cases i <;> simp [u]
  have hu_mem : u ∈ (ℝ ∙ northPoleB)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp only [u]
    rw [northPoleB_def, inner_spacePt]
    ring
  have hproj :
      (((ℝ ∙ northPoleB)ᗮ.orthogonalProjectionOnto P.1 : (ℝ ∙ northPoleB)ᗮ) :
        EuclideanSpace ℝ (Fin 3)) = u := by
    have hmap : (ℝ ∙ northPoleB)ᗮ.orthogonalProjectionOnto P.1 = ⟨u, hu_mem⟩ := by
      rw [hP_decomp, map_add, map_smul,
        Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero northPoleB,
        smul_zero, add_zero]
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, hu_mem⟩
    rw [hmap]
  have hinner : inner ℝ northPoleB P.1 = P.1 2 := by
    have hP_eq : P.1 = spacePt (P.1 0) (P.1 1) (P.1 2) := by
      ext i
      fin_cases i <;> rfl
    calc inner ℝ northPoleB P.1
        = inner ℝ (spacePt 0 0 1) (spacePt (P.1 0) (P.1 1) (P.1 2)) := by
            rw [← hP_eq, northPoleB_def]
      _ = P.1 2 := by rw [inner_spacePt]; ring
  rw [stereographic_apply, Submodule.coe_smul_of_tower, hproj, hinner, stereoProj_def]
  ext i
  fin_cases i <;> simp [u] <;> ring

/-- On the Mercator `(x, y)` chart, the curves `t ↦ (t, mercatorCurveY t)` and `t ↦ (t, t)`
intersect at `x₀ = ln(1 + √2)` with orthogonal tangent vectors `(1, -1)` and `(1, 1)`
(inner product `0` and angle `π / 2`). -/
theorem mercator_chart_orthogonal_intersection :
    let x₀ : ℝ := Real.log (1 + Real.sqrt 2)
    planePt x₀ (mercatorCurveY x₀) = planePt x₀ x₀ ∧
      inner ℝ (deriv (fun t : ℝ ↦ planePt t (mercatorCurveY t)) x₀)
        (deriv (fun t : ℝ ↦ planePt t t) x₀) = 0 ∧
      InnerProductGeometry.angle (deriv (fun t : ℝ ↦ planePt t (mercatorCurveY t)) x₀)
        (deriv (fun t : ℝ ↦ planePt t t) x₀) = Real.pi / 2 := by
  intro x₀
  have hmerc_eq : mercatorCurveY x₀ = x₀ :=
    curves_orthogonal_intersection_all_surfaces.2.2.1
  have hmerc_deriv : HasDerivAt mercatorCurveY (-1) x₀ :=
    curves_orthogonal_intersection_all_surfaces.2.2.2.1
  have hd_curve : HasDerivAt (fun t : ℝ ↦ planePt t (mercatorCurveY t)) (planePt 1 (-1)) x₀ :=
    hasDerivAt_planePt (hasDerivAt_id x₀) hmerc_deriv
  have hd_diag : HasDerivAt (fun t : ℝ ↦ planePt t t) (planePt 1 1) x₀ :=
    hasDerivAt_planePt (hasDerivAt_id x₀) (hasDerivAt_id x₀)
  have hinner : inner ℝ (deriv (fun t : ℝ ↦ planePt t (mercatorCurveY t)) x₀)
      (deriv (fun t : ℝ ↦ planePt t t) x₀) = 0 := by
    rw [hd_curve.deriv, hd_diag.deriv, inner_planePt]
    ring
  refine ⟨by rw [hmerc_eq], hinner, ?_⟩
  apply Real.injOn_cos
  · exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  · rw [InnerProductGeometry.cos_angle, hinner, zero_div, Real.cos_pi_div_two]

end Papers.arxiv_2305_07873
