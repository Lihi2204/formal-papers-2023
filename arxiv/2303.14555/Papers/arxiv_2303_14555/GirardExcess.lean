module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Chern, Sadashige Ishida, "Area
   formula for spherical polygons via prequantization", arXiv:2303.14555,
   https://arxiv.org/abs/2303.14555, DOI: https://doi.org/10.1137/23m1565255. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14555.Dihedral
public import Papers.arxiv_2303_14555.HopfPrequantum
public import Papers.arxiv_2303_14555.SegmentIntegral
public import Papers.arxiv_2303_14555.SO3Prequantum

/-!
# Spinor Pullback, Girard Spherical Excess Theorem, Pole Decomposition, and Erratum 2

This file establishes the compatibility between the quaternionic Hopf prequantum bundle
`(S³, hopfOneForm)` and the orthonormal-frame prequantum bundle `(SO(3), so3OneForm)` under the
spinor double cover `Quaternion.sphereToSO3 : S³ → SO(3)`, proves the exact Girard spherical excess
formula equating `2 * Complex.arg` of the three-dihedral holonomy to the signed spherical area
`Real.sign (det3 x₀ x₁ x₂) * (2π - ∑ᵢ ϑᵢ)`, derives the pole-triangulation dihedral decomposition,
and disproves the uncorrected sign on `π` in `\label{eq:unsigned_triangle_area}` via both a
single-triangle counterexample and an octant-barycenter pole-triangulation counterexample modulo
`4π`, following Albert Chern and Sadashige Ishida, *Area formula for spherical polygons via
prequantization* (`arXiv:2303.14555`). All proofs rely exclusively on standard Lean axioms.

## Main declarations

- **Spinor pullback of `1`-forms and horizontal lifts**:
  `mpullback_sphereToSO3_so3OneForm`, `mul_hopfCircleAction_smul`,
  `sphereToSO3_hopfCircleAction_smul_exp_neg_half`, `so3Proj_sphereToSO3_horizontalLiftArc`,
  `isHorizontalCurve_sphereToSO3_horizontalLiftArc`.
- **Non-degenerate spherical triangles and Girard's spherical excess theorem**:
  `det3_cycle_left`, `det3_cycle_right`, `det3_swap_right`, `ne_left_of_det3_ne_zero`,
  `ne_neg_left_of_det3_ne_zero`, `ne_right_of_det3_ne_zero`, `ne_neg_right_of_det3_ne_zero`,
  `ne_closing_of_det3_ne_zero`, `ne_neg_closing_of_det3_ne_zero`,
  `unitCross_ne_neg_of_det3_ne_zero`, `girardExteriorSum`, `girardUnsignedArea`,
  `paperUnsignedTriangleArea`, `paperUnsignedTriangleArea_add_girardUnsignedArea`,
  `circleExp_girardExteriorSum_eq_star_sq_fiberRatio`,
  `two_mul_arg_fiberRatio_three_dihedral_eq_girard`.
- **Pole-lift dihedral decomposition**:
  `fiberRatio_poleLift_eq_three_dihedral`, `coe_fiberRatio_poleLift_eq`.
- **Erratum 2 counterexamples**:
  `wedgeX₁`, `paperUnsignedTriangleArea_ne_girardUnsignedArea_wedge`, `octantBarycenter`,
  `det3_octant_barycenter`, `octant_barycenter_paperPoleSum_ne_mod_four_pi`.

## Source correspondence

- Spinor pullback `α = π₁^* η` (`main.tex:927`, `arXiv:2303.14555`):
  `mpullback_sphereToSO3_so3OneForm`, `sphereToSO3_hopfCircleAction_smul_exp_neg_half`,
  `isHorizontalCurve_sphereToSO3_horizontalLiftArc`.
- Pole triangulation and spherical excess (`\label{eq:gauss_bonnet}`, `main.tex:973–993`,
  `arXiv:2303.14555`):
  `two_mul_arg_fiberRatio_three_dihedral_eq_girard`, `fiberRatio_poleLift_eq_three_dihedral`,
  `coe_fiberRatio_poleLift_eq`.

## Formalization Notes

- **Sign error on `π` in the unsigned spherical triangle area formula
  (`\label{eq:unsigned_triangle_area}`, `main.tex:979–985`, `arXiv:2303.14555`)**:
  Equation `\label{eq:unsigned_triangle_area}` defines the unsigned spherical triangle area in
  terms of the unsigned exterior turning angles `ϑᵢ ∈ (0, π)` as `-π + ∑_{i=1}^3 ϑᵢ`, whereas
  Girard's theorem gives `A = 2π - ∑_{i=1}^3 ϑᵢ` (`girardUnsignedArea`), so the paper's formula
  evaluates to `π - A` (`paperUnsignedTriangleArea_add_girardUnsignedArea`). On the wedge triangle
  `(sphereI, wedgeX₁, sphereK)` with `wedgeX₁ = (3/5, 4/5, 0)`, the true area is `arccos(3/5)`
  while `-π + ∑ ϑᵢ = π - arccos(3/5)` (`paperUnsignedTriangleArea_ne_girardUnsignedArea_wedge`).
  Subdividing the positive octant `(sphereI, sphereJ, sphereK)` (whose area is `π / 2`) into
  three positively oriented triangles from its barycenter `octantBarycenter = (1/√3, 1/√3, 1/√3)`
  yields `3π - π/2 = 5π/2` instead of `π/2`, which fails even modulo `4π` in
  `AddCircle (4 * Real.pi)` (`octant_barycenter_paperPoleSum_ne_mod_four_pi`).
-/

public section

namespace Papers.arxiv_2303_14555

noncomputable section

open Metric Quaternion Set TauCeti WithLp
open scoped ContDiff InnerProductSpace Manifold Matrix
  Matrix.SpecialOrthogonalGroup.SO3Manifold

attribute [local instance] Quaternion.fact_finrank_real_eq_three_add_one

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "S³" => Metric.sphere (0 : ℍ[ℝ]) 1

/-! ### 1. Spinor pullback of `1`-forms and horizontal lift compatibility -/

/-- Pullback of `so3OneForm` along the spinor double cover `Quaternion.sphereToSO3` equals
`hopfOneForm`. -/
theorem mpullback_sphereToSO3_so3OneForm :
    SmoothForm.mpullback Quaternion.sphereToSO3 Quaternion.contMDiff_sphereToSO3
      so3OneForm = hopfOneForm := by
  apply Subtype.ext; ext q v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, so3OneForm_mpullback_sphereToSO3_apply, hopfOneForm_apply]
  rfl

/-- Left multiplication in `S³` commutes with the principal `Circle` action `hopfCircleAction`. -/
theorem mul_hopfCircleAction_smul (r q : S³) (u : Circle) :
    r * hopfCircleAction.smul u q = hopfCircleAction.smul u (r * q) := by
  simp [hopfCircleAction_smul_def, mul_assoc]

/-- Rotating by `Circle.exp (-θ / 2)` under `hopfCircleAction` projects under `sphereToSO3` to
rotating by `Circle.exp θ` under `so3CircleAction`. -/
theorem sphereToSO3_hopfCircleAction_smul_exp_neg_half (q : S³) (θ : ℝ) :
    Quaternion.sphereToSO3 (hopfCircleAction.smul (Circle.exp (-θ / 2)) q) =
      so3CircleAction.smul (Circle.exp θ) (Quaternion.sphereToSO3 q) := by
  rw [hopfCircleAction_smul_def, so3CircleAction_smul_def]
  have h1 : q * quatOfCircle (Circle.exp (-θ / 2))⁻¹ =
      ⟨q.1 * (quatOfCircle (Circle.exp (-θ / 2))⁻¹).1,
        Metric.unitSphere.coe_mul q (quatOfCircle (Circle.exp (-θ / 2))⁻¹) ▸
          (q * quatOfCircle (Circle.exp (-θ / 2))⁻¹).2⟩ := Subtype.ext rfl
  rw [h1, Quaternion.sphereToSO3_mul, ← Circle.exp_neg, neg_div, neg_neg,
    sphereToSO3_quatOfCircle_exp_div_two]

/-- Projecting `Quaternion.sphereToSO3 (horizontalLiftArc p₀ p₁ q₀ t)` to `S²` recovers
`greatCircleArc p₀ p₁ t` whenever `hopfMap q₀ = p₀`. -/
theorem so3Proj_sphereToSO3_horizontalLiftArc {p₀ p₁ : S²} {q₀ : S³}
    (hq₀ : hopfMap q₀ = p₀) (t : ℝ) :
    so3Proj (Quaternion.sphereToSO3 (horizontalLiftArc p₀ p₁ q₀ t)) =
      greatCircleArc p₀ p₁ t := by
  rw [so3Proj_sphereToSO3, hopfMap_horizontalLiftArc hq₀]

/-- The spinor image `t ↦ Quaternion.sphereToSO3 (horizontalLiftArc p₀ p₁ q₀ t)` is horizontal
with respect to `so3OneForm` on every parameter interval `a..b`. -/
theorem isHorizontalCurve_sphereToSO3_horizontalLiftArc {p₀ p₁ : S²} {q₀ : S³}
    (hq₀ : hopfMap q₀ = p₀) (a b : ℝ) :
    IsHorizontalCurve (𝓡 3) so3OneForm
      (fun t ↦ Quaternion.sphereToSO3 (horizontalLiftArc p₀ p₁ q₀ t)) a b := by
  have hpull : SmoothForm.mpullback Quaternion.sphereToSO3 Quaternion.contMDiff_sphereToSO3
      so3OneForm = hopfOneForm := mpullback_sphereToSO3_so3OneForm
  rw [isHorizontalCurve_def]
  intro t ht
  let γ : ℝ → S³ := horizontalLiftArc p₀ p₁ q₀
  let F : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun s ↦ Quaternion.sphereToSO3 (γ s)
  have hmd_g : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t :=
    ((contMDiff_horizontalLiftArc p₀ p₁ q₀ (k := 1)) t).mdifferentiableAt one_ne_zero
  have hmd_s : MDifferentiableAt (𝓡 3) (𝓡 3) Quaternion.sphereToSO3 (γ t) :=
    ((Quaternion.contMDiff_sphereToSO3.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
      (γ t)).mdifferentiableAt one_ne_zero
  have hvel : Manifold.curveVelocity (𝓡 3) F t =
      mfderiv (𝓡 3) (𝓡 3) Quaternion.sphereToSO3 (γ t) (Manifold.curveVelocity (𝓡 3) γ t) := by
    have hd := ((Manifold.hasMFDerivAt_curveVelocity (hmd_s.comp t hmd_g)).mfderiv).symm.trans
      (hmd_s.hasMFDerivAt.comp t (Manifold.hasMFDerivAt_curveVelocity hmd_g)).mfderiv
    have hd1 := DFunLike.congr_fun hd (1 : ℝ)
    change (1 : ℝ) • Manifold.curveVelocity (𝓡 3) F t =
      mfderiv (𝓡 3) (𝓡 3) Quaternion.sphereToSO3 (γ t)
        ((1 : ℝ) • Manifold.curveVelocity (𝓡 3) γ t) at hd1
    rw [one_smul, one_smul] at hd1
    exact hd1
  have hmp : (SmoothForm.mpullback Quaternion.sphereToSO3 Quaternion.contMDiff_sphereToSO3
      so3OneForm).1 (γ t) ![Manifold.curveVelocity (𝓡 3) γ t] =
      so3OneForm.1 (F t) ![Manifold.curveVelocity (𝓡 3) F t] := by
    rw [SmoothForm.mpullback_apply, hvel]
    exact congrArg (so3OneForm.1 (F t)) (funext fun i ↦ by fin_cases i; rfl)
  change so3OneForm.1 (F t) ![Manifold.curveVelocity (𝓡 3) F t] = 0
  rw [← hmp, hpull]
  exact (isHorizontalCurve_def hopfOneForm γ a b).mp
    (isHorizontalCurve_horizontalLiftArc hq₀ a b) t ht

/-! ### 2. Non-degenerate spherical triangles and Girard's spherical excess theorem -/

private lemma inner_fin3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = ofLp u 0 * ofLp v 0 + ofLp u 1 * ofLp v 1 + ofLp u 2 * ofLp v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm, add_assoc]

private lemma sphere_coord_sq_sum (p : S²) :
    ofLp p.1 0 ^ 2 + ofLp p.1 1 ^ 2 + ofLp p.1 2 ^ 2 = 1 := by
  have h1 : ⟪p.1, p.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p.2, one_pow]
  rw [inner_fin3_eq] at h1; linarith

/-- Left cyclic invariance `det3 u v w = det3 v w u` of the scalar triple product. -/
theorem det3_cycle_left (u v w : EuclideanSpace ℝ (Fin 3)) : det3 u v w = det3 v w u := by
  simp only [det3_def, inner_fin3_eq, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Right cyclic invariance `det3 u v w = det3 w u v` of the scalar triple product. -/
theorem det3_cycle_right (u v w : EuclideanSpace ℝ (Fin 3)) : det3 u v w = det3 w u v :=
  (det3_cycle_left u v w).trans (det3_cycle_left v w u)

/-- Antisymmetry `det3 u w v = -det3 u v w` under swapping the last two arguments. -/
theorem det3_swap_right (u v w : EuclideanSpace ℝ (Fin 3)) : det3 u w v = -det3 u v w := by
  simp only [det3_def, inner_fin3_eq, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma det3_self_left (u w : EuclideanSpace ℝ (Fin 3)) : det3 u u w = 0 := by
  simp only [det3_def, inner_fin3_eq, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma det3_neg_left (u v w : EuclideanSpace ℝ (Fin 3)) : det3 (-u) v w = -det3 u v w := by
  simp only [det3_def, inner_neg_left]

/-- Non-collinear vertices (`det3 x₀ x₁ x₂ ≠ 0`) have `x₀ ≠ x₁`. -/
theorem ne_left_of_det3_ne_zero {x₀ x₁ x₂ : S²} (hdet : det3 x₀.1 x₁.1 x₂.1 ≠ 0) : x₀ ≠ x₁ := by
  intro h; apply hdet; rw [h, det3_self_left]

/-- Non-collinear vertices (`det3 x₀ x₁ x₂ ≠ 0`) have `x₀ ≠ -x₁`. -/
theorem ne_neg_left_of_det3_ne_zero {x₀ x₁ x₂ : S²} (hdet : det3 x₀.1 x₁.1 x₂.1 ≠ 0) :
    x₀ ≠ -x₁ := by
  intro h; apply hdet
  rw [show x₀.1 = -x₁.1 from congrArg Subtype.val h, det3_neg_left, det3_self_left, neg_zero]

/-- Non-collinear vertices (`det3 x₀ x₁ x₂ ≠ 0`) have `x₁ ≠ x₂`. -/
theorem ne_right_of_det3_ne_zero {x₀ x₁ x₂ : S²} (hdet : det3 x₀.1 x₁.1 x₂.1 ≠ 0) : x₁ ≠ x₂ :=
  ne_left_of_det3_ne_zero (by rwa [← det3_cycle_left])

/-- Non-collinear vertices (`det3 x₀ x₁ x₂ ≠ 0`) have `x₁ ≠ -x₂`. -/
theorem ne_neg_right_of_det3_ne_zero {x₀ x₁ x₂ : S²} (hdet : det3 x₀.1 x₁.1 x₂.1 ≠ 0) :
    x₁ ≠ -x₂ :=
  ne_neg_left_of_det3_ne_zero (by rwa [← det3_cycle_left])

/-- Non-collinear vertices (`det3 x₀ x₁ x₂ ≠ 0`) have `x₂ ≠ x₀`. -/
theorem ne_closing_of_det3_ne_zero {x₀ x₁ x₂ : S²} (hdet : det3 x₀.1 x₁.1 x₂.1 ≠ 0) : x₂ ≠ x₀ :=
  ne_left_of_det3_ne_zero (by rwa [← det3_cycle_right])

/-- Non-collinear vertices (`det3 x₀ x₁ x₂ ≠ 0`) have `x₂ ≠ -x₀`. -/
theorem ne_neg_closing_of_det3_ne_zero {x₀ x₁ x₂ : S²} (hdet : det3 x₀.1 x₁.1 x₂.1 ≠ 0) :
    x₂ ≠ -x₀ :=
  ne_neg_left_of_det3_ne_zero (by rwa [← det3_cycle_right])

private lemma norm_cross_sq_sphere (p q : S²) :
    ‖toLp 2 (ofLp p.1 ⨯₃ ofLp q.1)‖ ^ 2 = 1 - ⟪p.1, q.1⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin3_eq, inner_fin3_eq]
  have hp := sphere_coord_sq_sum p; have hq := sphere_coord_sq_sum q
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  nlinarith [sq_nonneg (ofLp p.1 0), sq_nonneg (ofLp p.1 1), sq_nonneg (ofLp p.1 2)]

private lemma norm_cross_pos_of_ne_of_ne_neg {p q : S²} (hp : p ≠ q) (h : p ≠ -q) :
    0 < ‖toLp 2 (ofLp p.1 ⨯₃ ofLp q.1)‖ := by
  refine norm_pos_iff.mpr fun hw ↦ ?_
  have hsq := norm_cross_sq_sphere p q
  rw [hw, norm_zero, zero_pow two_ne_zero] at hsq
  rcases sq_eq_one_iff.mp (by linarith : ⟪p.1, q.1⟫_ℝ ^ 2 = 1) with hc1 | hcm1
  · have hdiff : ‖p.1 - q.1‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp p.2, mem_sphere_zero_iff_norm.mp q.2, hc1]
      ring
    exact hp (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))))
  · linarith [one_add_inner_pos_of_ne_neg h]

private lemma norm_unitCross_of_ne_of_ne_neg {p q : S²} (hp : p ≠ q) (h : p ≠ -q) :
    ‖unitCross p q‖ = 1 := by
  have hn := norm_cross_pos_of_ne_of_ne_neg hp h
  rw [unitCross_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn, inv_mul_cancel₀ hn.ne']

/-- Consecutive edge normals `unitCross x₂ x₀` and `unitCross x₀ x₁` of a non-collinear spherical
triangle (`det3 x₀ x₁ x₂ ≠ 0`) are non-antipodal. -/
theorem unitCross_ne_neg_of_det3_ne_zero {x₀ x₁ x₂ : S²} (hdet : det3 x₀.1 x₁.1 x₂.1 ≠ 0) :
    unitCross x₂ x₀ ≠ -unitCross x₀ x₁ := by
  intro hanti
  have hn₂₀ := norm_cross_pos_of_ne_of_ne_neg
    (ne_closing_of_det3_ne_zero hdet) (ne_neg_closing_of_det3_ne_zero hdet)
  have hn₀₁ := norm_cross_pos_of_ne_of_ne_neg
    (ne_left_of_det3_ne_zero hdet) (ne_neg_left_of_det3_ne_zero hdet)
  have hsc : toLp 2 (ofLp x₀.1 ⨯₃ ofLp x₁.1) =
      (-(‖toLp 2 (ofLp x₀.1 ⨯₃ ofLp x₁.1)‖ * ‖toLp 2 (ofLp x₂.1 ⨯₃ ofLp x₀.1)‖⁻¹)) •
        toLp 2 (ofLp x₂.1 ⨯₃ ofLp x₀.1) := by
    have h1 := congrArg (fun v ↦ (-‖toLp 2 (ofLp x₀.1 ⨯₃ ofLp x₁.1)‖) • v) hanti.symm
    rw [unitCross_def, unitCross_def, smul_neg, neg_smul, neg_neg, smul_smul, smul_smul,
      mul_inv_cancel₀ hn₀₁.ne', one_smul, neg_mul] at h1
    exact h1
  have hd0 : det3 x₂.1 x₀.1 x₁.1 = 0 := by
    rw [det3_def, hsc, inner_smul_right]
    have horth : ⟪x₂.1, toLp 2 (ofLp x₂.1 ⨯₃ ofLp x₀.1)⟫_ℝ = 0 := by
      simp only [inner_fin3_eq, cross_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [horth, mul_zero]
  exact hdet ((det3_cycle_right x₀.1 x₁.1 x₂.1).trans hd0)

/-- Sum `∑ᵢ arccos ⟪unitCross x_{i-1} xᵢ, unitCross xᵢ x_{i+1}⟫` of the three unsigned exterior
turning angles of a spherical triangle `(x₀, x₁, x₂)` on `S²`. -/
def girardExteriorSum (x₀ x₁ x₂ : S²) : ℝ :=
  Real.arccos ⟪unitCross x₂ x₀, unitCross x₀ x₁⟫_ℝ +
    Real.arccos ⟪unitCross x₀ x₁, unitCross x₁ x₂⟫_ℝ +
    Real.arccos ⟪unitCross x₁ x₂, unitCross x₂ x₀⟫_ℝ

/-- Unfolding identity for `girardExteriorSum`. -/
theorem girardExteriorSum_def (x₀ x₁ x₂ : S²) :
    girardExteriorSum x₀ x₁ x₂ =
      Real.arccos ⟪unitCross x₂ x₀, unitCross x₀ x₁⟫_ℝ +
        Real.arccos ⟪unitCross x₀ x₁, unitCross x₁ x₂⟫_ℝ +
        Real.arccos ⟪unitCross x₁ x₂, unitCross x₂ x₀⟫_ℝ := by rfl

/-- Unsigned spherical excess (area) `2π - girardExteriorSum x₀ x₁ x₂` of a spherical triangle
`(x₀, x₁, x₂)` on `S²` by Girard's theorem. -/
def girardUnsignedArea (x₀ x₁ x₂ : S²) : ℝ :=
  2 * Real.pi - girardExteriorSum x₀ x₁ x₂

/-- Unfolding identity for `girardUnsignedArea`. -/
theorem girardUnsignedArea_def (x₀ x₁ x₂ : S²) :
    girardUnsignedArea x₀ x₁ x₂ = 2 * Real.pi - girardExteriorSum x₀ x₁ x₂ := by rfl

/-- Uncorrected unsigned spherical triangle area formula `-π + girardExteriorSum x₀ x₁ x₂`
written in `\label{eq:unsigned_triangle_area}` of `arXiv:2303.14555`. -/
def paperUnsignedTriangleArea (x₀ x₁ x₂ : S²) : ℝ :=
  -Real.pi + girardExteriorSum x₀ x₁ x₂

/-- Unfolding identity for `paperUnsignedTriangleArea`. -/
theorem paperUnsignedTriangleArea_def (x₀ x₁ x₂ : S²) :
    paperUnsignedTriangleArea x₀ x₁ x₂ = -Real.pi + girardExteriorSum x₀ x₁ x₂ := by rfl

/-- The uncorrected formula `paperUnsignedTriangleArea` and the true spherical excess
`girardUnsignedArea` sum identically to `π`. -/
theorem paperUnsignedTriangleArea_add_girardUnsignedArea (x₀ x₁ x₂ : S²) :
    paperUnsignedTriangleArea x₀ x₁ x₂ + girardUnsignedArea x₀ x₁ x₂ = Real.pi := by
  rw [paperUnsignedTriangleArea_def, girardUnsignedArea_def]; ring

private lemma gram_det3_sq (x₀ x₁ x₂ : S²) :
    det3 x₀.1 x₁.1 x₂.1 ^ 2 =
      1 + 2 * ⟪x₀.1, x₁.1⟫_ℝ * ⟪x₁.1, x₂.1⟫_ℝ * ⟪x₂.1, x₀.1⟫_ℝ -
        ⟪x₁.1, x₂.1⟫_ℝ ^ 2 - ⟪x₂.1, x₀.1⟫_ℝ ^ 2 - ⟪x₀.1, x₁.1⟫_ℝ ^ 2 := by
  have h0 := sphere_coord_sq_sum x₀
  have h1 := sphere_coord_sq_sum x₁
  have h2 := sphere_coord_sq_sum x₂
  simp only [det3_def, inner_fin3_eq, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  set u0 := ofLp x₀.1 0; set u1 := ofLp x₀.1 1; set u2 := ofLp x₀.1 2
  set v0 := ofLp x₁.1 0; set v1 := ofLp x₁.1 1; set v2 := ofLp x₁.1 2
  set w0 := ofLp x₂.1 0; set w1 := ofLp x₂.1 1; set w2 := ofLp x₂.1 2
  have h01 : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 1 := h0
  have h11 : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 1 := h1
  have h21 : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 = 1 := h2
  have h_alg :
      (u0 * (v1 * w2 - v2 * w1) + u1 * (v2 * w0 - v0 * w2) + u2 * (v0 * w1 - v1 * w0)) ^ 2 =
        (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * (w0 ^ 2 + w1 ^ 2 + w2 ^ 2) +
          2 * (u0 * v0 + u1 * v1 + u2 * v2) * (v0 * w0 + v1 * w1 + v2 * w2) *
            (w0 * u0 + w1 * u1 + w2 * u2) -
          (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * (v0 * w0 + v1 * w1 + v2 * w2) ^ 2 -
          (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * (w0 * u0 + w1 * u1 + w2 * u2) ^ 2 -
          (w0 ^ 2 + w1 ^ 2 + w2 ^ 2) * (u0 * v0 + u1 * v1 + u2 * v2) ^ 2 := by ring
  rw [h_alg, h01, h11, h21]; ring

private lemma circleExp_arccos_unitCross {x₀ x₁ x₂ : S²} (hdet : 0 < det3 x₀.1 x₁.1 x₂.1) :
    (Circle.exp (Real.arccos ⟪unitCross x₂ x₀, unitCross x₀ x₁⟫_ℝ) : ℂ) =
      (((⟪x₂.1, x₀.1⟫_ℝ * ⟪x₀.1, x₁.1⟫_ℝ - ⟪x₁.1, x₂.1⟫_ℝ : ℝ) : ℂ) +
        (det3 x₀.1 x₁.1 x₂.1 : ℂ) * Complex.I) /
        (Real.sqrt (1 - ⟪x₂.1, x₀.1⟫_ℝ ^ 2) * Real.sqrt (1 - ⟪x₀.1, x₁.1⟫_ℝ ^ 2)) := by
  have hn₂₀ : ‖toLp 2 (ofLp x₂.1 ⨯₃ ofLp x₀.1)‖ = Real.sqrt (1 - ⟪x₂.1, x₀.1⟫_ℝ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_cross_sq_sphere]
  have hn₀₁ : ‖toLp 2 (ofLp x₀.1 ⨯₃ ofLp x₁.1)‖ = Real.sqrt (1 - ⟪x₀.1, x₁.1⟫_ℝ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_cross_sq_sphere]
  have hp₂₀ : 0 < ‖toLp 2 (ofLp x₂.1 ⨯₃ ofLp x₀.1)‖ :=
    norm_cross_pos_of_ne_of_ne_neg
      (ne_closing_of_det3_ne_zero hdet.ne') (ne_neg_closing_of_det3_ne_zero hdet.ne')
  have hp₀₁ : 0 < ‖toLp 2 (ofLp x₀.1 ⨯₃ ofLp x₁.1)‖ :=
    norm_cross_pos_of_ne_of_ne_neg
      (ne_left_of_det3_ne_zero hdet.ne') (ne_neg_left_of_det3_ne_zero hdet.ne')
  set n₂₀ := ‖toLp 2 (ofLp x₂.1 ⨯₃ ofLp x₀.1)‖
  set n₀₁ := ‖toLp 2 (ofLp x₀.1 ⨯₃ ofLp x₁.1)‖
  set a := ⟪x₁.1, x₂.1⟫_ℝ
  set b := ⟪x₂.1, x₀.1⟫_ℝ
  set c := ⟪x₀.1, x₁.1⟫_ℝ
  set Δ := det3 x₀.1 x₁.1 x₂.1
  have hcos : ⟪unitCross x₂ x₀, unitCross x₀ x₁⟫_ℝ = (b * c - a) / (n₂₀ * n₀₁) := by
    rw [unitCross_def, unitCross_def, real_inner_smul_left, real_inner_smul_right]
    have hlag : ⟪toLp 2 (ofLp x₂.1 ⨯₃ ofLp x₀.1), toLp 2 (ofLp x₀.1 ⨯₃ ofLp x₁.1)⟫_ℝ =
        b * c - a := by
      have h0 := sphere_coord_sq_sum x₀
      simp only [a, b, c, inner_fin3_eq, cross_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination
        -(ofLp x₁.1 0 * ofLp x₂.1 0 + ofLp x₁.1 1 * ofLp x₂.1 1 + ofLp x₁.1 2 * ofLp x₂.1 2) * h0
    rw [hlag]; ring
  have hsin : Real.sqrt (1 - ⟪unitCross x₂ x₀, unitCross x₀ x₁⟫_ℝ ^ 2) = Δ / (n₂₀ * n₀₁) := by
    have hsq : 1 - ((b * c - a) / (n₂₀ * n₀₁)) ^ 2 = (Δ / (n₂₀ * n₀₁)) ^ 2 := by
      have hn₂₀_sq : n₂₀ ^ 2 = 1 - b ^ 2 := norm_cross_sq_sphere x₂ x₀
      have hn₀₁_sq : n₀₁ ^ 2 = 1 - c ^ 2 := norm_cross_sq_sphere x₀ x₁
      have hgram : Δ ^ 2 = 1 + 2 * c * a * b - a ^ 2 - b ^ 2 - c ^ 2 := by
        simpa [a, b, c, Δ] using gram_det3_sq x₀ x₁ x₂
      rw [div_pow, div_pow, one_sub_div (by positivity : (n₂₀ * n₀₁) ^ 2 ≠ 0), mul_pow,
        hn₂₀_sq, hn₀₁_sq, hgram]
      congr 1; ring
    rw [hcos, hsq, Real.sqrt_sq (by positivity)]
  have hb1 : -1 ≤ ⟪unitCross x₂ x₀, unitCross x₀ x₁⟫_ℝ := by
    have hn1 := norm_unitCross_of_ne_of_ne_neg
      (ne_closing_of_det3_ne_zero hdet.ne') (ne_neg_closing_of_det3_ne_zero hdet.ne')
    have hn2 := norm_unitCross_of_ne_of_ne_neg
      (ne_left_of_det3_ne_zero hdet.ne') (ne_neg_left_of_det3_ne_zero hdet.ne')
    have habs := abs_real_inner_le_norm (unitCross x₂ x₀) (unitCross x₀ x₁)
    rw [hn1, hn2, mul_one] at habs; exact (abs_le.mp habs).1
  have hb2 : ⟪unitCross x₂ x₀, unitCross x₀ x₁⟫_ℝ ≤ 1 := by
    have hn1 := norm_unitCross_of_ne_of_ne_neg
      (ne_closing_of_det3_ne_zero hdet.ne') (ne_neg_closing_of_det3_ne_zero hdet.ne')
    have hn2 := norm_unitCross_of_ne_of_ne_neg
      (ne_left_of_det3_ne_zero hdet.ne') (ne_neg_left_of_det3_ne_zero hdet.ne')
    have habs := abs_real_inner_le_norm (unitCross x₂ x₀) (unitCross x₀ x₁)
    rw [hn1, hn2, mul_one] at habs; exact (abs_le.mp habs).2
  apply Complex.ext
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arccos hb1 hb2, hcos, hn₂₀, hn₀₁,
      ← Complex.ofReal_mul, Complex.div_ofReal_re]
    simp
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arccos, hsin, hn₂₀, hn₀₁,
      ← Complex.ofReal_mul, Complex.div_ofReal_im]
    simp

private lemma girard_complex_poly_identity (a b c Δ : ℝ)
    (hgram : Δ ^ 2 = 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) :
    ((2 : ℝ) : ℂ) * (((b * c - a : ℝ) : ℂ) + (Δ : ℂ) * Complex.I) *
        (((c * a - b : ℝ) : ℂ) + (Δ : ℂ) * Complex.I) *
        (((a * b - c : ℝ) : ℂ) + (Δ : ℂ) * Complex.I) =
      (((1 - a) * (1 - b) * (1 - c) : ℝ) : ℂ) *
        (((1 + a + b + c : ℝ) : ℂ) - (Δ : ℂ) * Complex.I) ^ 2 := by
  apply Complex.ext <;> simp [sq]
  · linear_combination (1 + a + b + c - a * b - b * c - c * a - a * b * c) * hgram
  · linear_combination -2 * Δ * hgram

/-- On any positively oriented non-degenerate spherical triangle (`0 < det3 x₀ x₁ x₂`),
`Circle.exp (girardExteriorSum x₀ x₁ x₂)` equals `(star z) ^ 2` where `z` is the three-dihedral
`fiberRatio` holonomy. -/
theorem circleExp_girardExteriorSum_eq_star_sq_fiberRatio {x₀ x₁ x₂ : S²}
    (hdet : 0 < det3 x₀.1 x₁.1 x₂.1) {q₀ : S³} (hq₀ : hopfMap q₀ = x₀)
    (hf : hopfMap (dihedralSphere x₂ x₀ (ne_neg_closing_of_det3_ne_zero hdet.ne') *
        (dihedralSphere x₁ x₂ (ne_neg_right_of_det3_ne_zero hdet.ne') *
          (dihedralSphere x₀ x₁ (ne_neg_left_of_det3_ne_zero hdet.ne') * q₀))) = hopfMap q₀ :=
      (hopfMap_three_dihedralSphere_mul (ne_neg_left_of_det3_ne_zero hdet.ne')
        (ne_neg_right_of_det3_ne_zero hdet.ne')
        (ne_neg_closing_of_det3_ne_zero hdet.ne') hq₀).trans hq₀.symm) :
    (Circle.exp (girardExteriorSum x₀ x₁ x₂) : ℂ) =
      star (fiberRatio
          (dihedralSphere x₂ x₀ (ne_neg_closing_of_det3_ne_zero hdet.ne') *
            (dihedralSphere x₁ x₂ (ne_neg_right_of_det3_ne_zero hdet.ne') *
              (dihedralSphere x₀ x₁ (ne_neg_left_of_det3_ne_zero hdet.ne') * q₀))) q₀ hf : ℂ) ^ 2
      := by
  have hdet1 : 0 < det3 x₁.1 x₂.1 x₀.1 := by rwa [← det3_cycle_left]
  have hdet2 : 0 < det3 x₂.1 x₀.1 x₁.1 := by rwa [← det3_cycle_right]
  set a := ⟪x₁.1, x₂.1⟫_ℝ
  set b := ⟪x₂.1, x₀.1⟫_ℝ
  set c := ⟪x₀.1, x₁.1⟫_ℝ
  set Δ := det3 x₀.1 x₁.1 x₂.1
  have hgram : Δ ^ 2 = 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 := by
    rw [show Δ = det3 x₀.1 x₁.1 x₂.1 from rfl, gram_det3_sq x₀ x₁ x₂]
    dsimp only [a, b, c]; ring
  have h1ma : 0 < 1 - a := by
    have hn := norm_cross_sq_sphere x₁ x₂
    have hp := norm_cross_pos_of_ne_of_ne_neg
      (ne_right_of_det3_ne_zero hdet.ne') (ne_neg_right_of_det3_ne_zero hdet.ne')
    nlinarith [sq_pos_of_pos hp,
      one_add_inner_pos_of_ne_neg (ne_neg_right_of_det3_ne_zero hdet.ne')]
  have h1mb : 0 < 1 - b := by
    have hn := norm_cross_sq_sphere x₂ x₀
    have hp := norm_cross_pos_of_ne_of_ne_neg
      (ne_closing_of_det3_ne_zero hdet.ne') (ne_neg_closing_of_det3_ne_zero hdet.ne')
    nlinarith [sq_pos_of_pos hp,
      one_add_inner_pos_of_ne_neg (ne_neg_closing_of_det3_ne_zero hdet.ne')]
  have h1mc : 0 < 1 - c := by
    have hn := norm_cross_sq_sphere x₀ x₁
    have hp := norm_cross_pos_of_ne_of_ne_neg
      (ne_left_of_det3_ne_zero hdet.ne') (ne_neg_left_of_det3_ne_zero hdet.ne')
    nlinarith [sq_pos_of_pos hp, one_add_inner_pos_of_ne_neg (ne_neg_left_of_det3_ne_zero hdet.ne')]
  have h1pa : 0 < 1 + a := one_add_inner_pos_of_ne_neg (ne_neg_right_of_det3_ne_zero hdet.ne')
  have h1pb : 0 < 1 + b := one_add_inner_pos_of_ne_neg (ne_neg_closing_of_det3_ne_zero hdet.ne')
  have h1pc : 0 < 1 + c := one_add_inner_pos_of_ne_neg (ne_neg_left_of_det3_ne_zero hdet.ne')
  have h0 := circleExp_arccos_unitCross hdet
  have h1 := circleExp_arccos_unitCross hdet1
  have h2 := circleExp_arccos_unitCross hdet2
  rw [← det3_cycle_left] at h1
  rw [← det3_cycle_right] at h2
  have hlhs : (Circle.exp (girardExteriorSum x₀ x₁ x₂) : ℂ) =
      ((((b * c - a : ℝ) : ℂ) + (Δ : ℂ) * Complex.I) *
        (((c * a - b : ℝ) : ℂ) + (Δ : ℂ) * Complex.I) *
        (((a * b - c : ℝ) : ℂ) + (Δ : ℂ) * Complex.I)) /
      (((1 - a ^ 2) * (1 - b ^ 2) * (1 - c ^ 2) : ℝ) : ℂ) := by
    rw [girardExteriorSum_def, Circle.exp_add, Circle.exp_add, Circle.coe_mul, Circle.coe_mul,
      h0, h1, h2]
    have hsq_a : (Real.sqrt (1 - a ^ 2) : ℂ) * (Real.sqrt (1 - a ^ 2) : ℂ) =
        ((1 - a ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by nlinarith)
    have hsq_b : (Real.sqrt (1 - b ^ 2) : ℂ) * (Real.sqrt (1 - b ^ 2) : ℂ) =
        ((1 - b ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by nlinarith)
    have hsq_c : (Real.sqrt (1 - c ^ 2) : ℂ) * (Real.sqrt (1 - c ^ 2) : ℂ) =
        ((1 - c ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by nlinarith)
    rw [div_mul_div_comm, div_mul_div_comm]
    congr 1
    calc (Real.sqrt (1 - b ^ 2) : ℂ) * Real.sqrt (1 - c ^ 2) *
          (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - a ^ 2)) *
          (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2))
        = (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - a ^ 2)) *
            (Real.sqrt (1 - b ^ 2) * Real.sqrt (1 - b ^ 2)) *
            (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2)) := by ring
      _ = (((1 - a ^ 2) * (1 - b ^ 2) * (1 - c ^ 2) : ℝ) : ℂ) := by
          rw [hsq_a, hsq_b, hsq_c]; push_cast; ring
  have hrhs : star (fiberRatio
      (dihedralSphere x₂ x₀ (ne_neg_closing_of_det3_ne_zero hdet.ne') *
        (dihedralSphere x₁ x₂ (ne_neg_right_of_det3_ne_zero hdet.ne') *
          (dihedralSphere x₀ x₁ (ne_neg_left_of_det3_ne_zero hdet.ne') * q₀))) q₀ hf : ℂ) ^ 2 =
      (((1 + a + b + c : ℝ) : ℂ) - (Δ : ℂ) * Complex.I) ^ 2 /
        (((2 : ℝ) : ℂ) * (((1 + a) * (1 + b) * (1 + c) : ℝ) : ℂ)) := by
    rw [coe_fiberRatio_three_dihedralSphere (ne_neg_left_of_det3_ne_zero hdet.ne')
      (ne_neg_right_of_det3_ne_zero hdet.ne')
      (ne_neg_closing_of_det3_ne_zero hdet.ne') hq₀ hf, Complex.star_def, map_div₀, map_add,
      map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, ← sub_eq_add_neg]
    have hden : (Real.sqrt (2 * (1 + c) * (1 + a) * (1 + b)) : ℂ) ^ 2 =
        ((2 : ℝ) : ℂ) * (((1 + a) * (1 + b) * (1 + c) : ℝ) : ℂ) := by
      have hr : Real.sqrt (2 * (1 + c) * (1 + a) * (1 + b)) ^ 2 =
          2 * ((1 + a) * (1 + b) * (1 + c)) := by
        rw [Real.sq_sqrt (by positivity)]; ring
      exact_mod_cast hr
    rw [div_pow, hden]
    congr 2; congr 1; push_cast; ring
  rw [hlhs, hrhs]
  have h1m_ne : (((1 - a) * (1 - b) * (1 - c) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (1 - a) * (1 - b) * (1 - c) ≠ 0)
  have h1p_ne : (((1 + a) * (1 + b) * (1 + c) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (1 + a) * (1 + b) * (1 + c) ≠ 0)
  have h2ne : ((2 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hfac : (((1 - a ^ 2) * (1 - b ^ 2) * (1 - c ^ 2) : ℝ) : ℂ) =
      (((1 - a) * (1 - b) * (1 - c) : ℝ) : ℂ) *
        (((1 + a) * (1 + b) * (1 + c) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hfac, div_eq_div_iff (mul_ne_zero h1m_ne h1p_ne) (mul_ne_zero h2ne h1p_ne)]
  have hpoly := girard_complex_poly_identity a b c Δ hgram
  linear_combination (((1 + a) * (1 + b) * (1 + c) : ℝ) : ℂ) * hpoly

private lemma arccos_inner_triangle_le_two_pi (n₀ n₁ n₂ : S²) :
    Real.arccos ⟪n₀.1, n₁.1⟫_ℝ + Real.arccos ⟪n₁.1, n₂.1⟫_ℝ + Real.arccos ⟪n₂.1, n₀.1⟫_ℝ ≤
      2 * Real.pi := by
  by_contra hgt
  push Not at hgt
  set α := Real.arccos ⟪n₀.1, n₁.1⟫_ℝ
  set β := Real.arccos ⟪n₁.1, n₂.1⟫_ℝ
  set γ := Real.arccos ⟪n₂.1, n₀.1⟫_ℝ
  have hα_le : α ≤ Real.pi := Real.arccos_le_pi _
  have hβ_le : β ≤ Real.pi := Real.arccos_le_pi _
  have hγ_nonneg : 0 ≤ γ := Real.arccos_nonneg _
  have hγ_le : γ ≤ Real.pi := Real.arccos_le_pi _
  have hcos_lt : Real.cos γ < Real.cos ((Real.pi - α) + (Real.pi - β)) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hγ_le (by linarith)
  have hcos_id : Real.cos ((Real.pi - α) + (Real.pi - β)) =
      Real.cos α * Real.cos β - Real.sin α * Real.sin β := by
    rw [show (Real.pi - α) + (Real.pi - β) = 2 * Real.pi - (α + β) by ring,
      Real.cos_two_pi_sub, Real.cos_add]
  have hb (p q : S²) : -1 ≤ ⟪p.1, q.1⟫_ℝ ∧ ⟪p.1, q.1⟫_ℝ ≤ 1 := by
    have habs := abs_real_inner_le_norm p.1 q.1
    rw [mem_sphere_zero_iff_norm.mp p.2, mem_sphere_zero_iff_norm.mp q.2, mul_one] at habs
    exact abs_le.mp habs
  have hcosα : Real.cos α = ⟪n₀.1, n₁.1⟫_ℝ := Real.cos_arccos (hb n₀ n₁).1 (hb n₀ n₁).2
  have hcosβ : Real.cos β = ⟪n₁.1, n₂.1⟫_ℝ := Real.cos_arccos (hb n₁ n₂).1 (hb n₁ n₂).2
  have hcosγ : Real.cos γ = ⟪n₂.1, n₀.1⟫_ℝ := Real.cos_arccos (hb n₂ n₀).1 (hb n₂ n₀).2
  have hsinα : Real.sin α = ‖toLp 2 (ofLp n₀.1 ⨯₃ ofLp n₁.1)‖ := by
    rw [Real.sin_arccos, ← Real.sqrt_sq (norm_nonneg _), norm_cross_sq_sphere]
  have hsinβ : Real.sin β = ‖toLp 2 (ofLp n₁.1 ⨯₃ ofLp n₂.1)‖ := by
    rw [Real.sin_arccos, ← Real.sqrt_sq (norm_nonneg _), norm_cross_sq_sphere]
  rw [hcos_id, hcosα, hcosβ, hcosγ, hsinα, hsinβ] at hcos_lt
  have hlag : ⟪toLp 2 (ofLp n₀.1 ⨯₃ ofLp n₁.1), toLp 2 (ofLp n₁.1 ⨯₃ ofLp n₂.1)⟫_ℝ =
      ⟪n₀.1, n₁.1⟫_ℝ * ⟪n₁.1, n₂.1⟫_ℝ - ⟪n₂.1, n₀.1⟫_ℝ := by
    have h1 := sphere_coord_sq_sum n₁
    simp only [inner_fin3_eq, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination
      -(ofLp n₀.1 0 * ofLp n₂.1 0 + ofLp n₀.1 1 * ofLp n₂.1 1 + ofLp n₀.1 2 * ofLp n₂.1 2) * h1
  have hcs := real_inner_le_norm (toLp 2 (ofLp n₀.1 ⨯₃ ofLp n₁.1))
    (toLp 2 (ofLp n₁.1 ⨯₃ ofLp n₂.1))
  linarith

private lemma two_mul_arg_fiberRatio_three_dihedral_of_pos {x₀ x₁ x₂ : S²}
    (hdet : 0 < det3 x₀.1 x₁.1 x₂.1) {q₀ : S³} (hq₀ : hopfMap q₀ = x₀)
    (hf : hopfMap (dihedralSphere x₂ x₀ (ne_neg_closing_of_det3_ne_zero hdet.ne') *
        (dihedralSphere x₁ x₂ (ne_neg_right_of_det3_ne_zero hdet.ne') *
          (dihedralSphere x₀ x₁ (ne_neg_left_of_det3_ne_zero hdet.ne') * q₀))) = hopfMap q₀ :=
      (hopfMap_three_dihedralSphere_mul (ne_neg_left_of_det3_ne_zero hdet.ne')
        (ne_neg_right_of_det3_ne_zero hdet.ne')
        (ne_neg_closing_of_det3_ne_zero hdet.ne') hq₀).trans hq₀.symm) :
    2 * Complex.arg (fiberRatio
        (dihedralSphere x₂ x₀ (ne_neg_closing_of_det3_ne_zero hdet.ne') *
          (dihedralSphere x₁ x₂ (ne_neg_right_of_det3_ne_zero hdet.ne') *
            (dihedralSphere x₀ x₁ (ne_neg_left_of_det3_ne_zero hdet.ne') * q₀))) q₀ hf : ℂ) =
      girardUnsignedArea x₀ x₁ x₂ := by
  set z := fiberRatio
    (dihedralSphere x₂ x₀ (ne_neg_closing_of_det3_ne_zero hdet.ne') *
      (dihedralSphere x₁ x₂ (ne_neg_right_of_det3_ne_zero hdet.ne') *
        (dihedralSphere x₀ x₁ (ne_neg_left_of_det3_ne_zero hdet.ne') * q₀))) q₀ hf
  set S := girardExteriorSum x₀ x₁ x₂
  have him_pos : 0 < (z : ℂ).im := by
    rw [im_fiberRatio_three_dihedralSphere _ _ _ hq₀]
    have hc₀₁ := one_add_inner_pos_of_ne_neg (ne_neg_left_of_det3_ne_zero hdet.ne')
    have hc₁₂ := one_add_inner_pos_of_ne_neg (ne_neg_right_of_det3_ne_zero hdet.ne')
    have hc₂₀ := one_add_inner_pos_of_ne_neg (ne_neg_closing_of_det3_ne_zero hdet.ne')
    exact div_pos hdet (Real.sqrt_pos.mpr (by positivity))
  have harg_pos : 0 < Complex.arg (z : ℂ) := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him_pos.le) fun h0 ↦ ?_
    have hz1 : z = 1 := by rw [← Circle.exp_arg z, ← h0, Circle.exp_zero]
    rw [hz1, Circle.coe_one, Complex.one_im] at him_pos
    exact lt_irrefl 0 him_pos
  have harg_lt : Complex.arg (z : ℂ) < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi (z : ℂ)) fun heq ↦ ?_
    have him0 := (Complex.arg_eq_pi_iff.mp heq).2
    linarith
  have hn₂₀ : ‖unitCross x₂ x₀‖ = 1 := norm_unitCross_of_ne_of_ne_neg
    (ne_closing_of_det3_ne_zero hdet.ne') (ne_neg_closing_of_det3_ne_zero hdet.ne')
  have hn₀₁ : ‖unitCross x₀ x₁‖ = 1 := norm_unitCross_of_ne_of_ne_neg
    (ne_left_of_det3_ne_zero hdet.ne') (ne_neg_left_of_det3_ne_zero hdet.ne')
  have hn₁₂ : ‖unitCross x₁ x₂‖ = 1 := norm_unitCross_of_ne_of_ne_neg
    (ne_right_of_det3_ne_zero hdet.ne') (ne_neg_right_of_det3_ne_zero hdet.ne')
  have hS_nonneg : 0 ≤ S := add_nonneg (add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _))
    (Real.arccos_nonneg _)
  have hS_le : S ≤ 2 * Real.pi := arccos_inner_triangle_le_two_pi
    ⟨unitCross x₂ x₀, mem_sphere_zero_iff_norm.mpr hn₂₀⟩
    ⟨unitCross x₀ x₁, mem_sphere_zero_iff_norm.mpr hn₀₁⟩
    ⟨unitCross x₁ x₂, mem_sphere_zero_iff_norm.mpr hn₁₂⟩
  have hexp_eq : Circle.exp (S + 2 * Complex.arg (z : ℂ)) = 1 := by
    apply Subtype.ext
    rw [Circle.exp_add, Circle.coe_mul,
      circleExp_girardExteriorSum_eq_star_sq_fiberRatio hdet hq₀ hf,
      two_mul, Circle.exp_add, Circle.coe_mul, Circle.exp_arg, Circle.coe_one]
    change (star (z : ℂ) ^ 2) * ((z : ℂ) * (z : ℂ)) = 1
    rw [Complex.star_def, sq, ← mul_assoc, mul_assoc (starRingEnd ℂ (z : ℂ)),
      ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one, mul_one,
      ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hexp_eq
  have hpi := Real.pi_pos
  have hk_lt : (k : ℝ) < 2 := by nlinarith
  have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk_int_lt : k < 2 := by exact_mod_cast hk_lt
  have hk_int_gt : 0 < k := by exact_mod_cast hk_gt
  have hk1 : k = 1 := by omega
  rw [hk1, Int.cast_one, one_mul] at hk
  rw [girardUnsignedArea_def]; dsimp only [S] at hk; linarith

private lemma girardExteriorSum_swap_right (x₀ x₁ x₂ : S²) :
    girardExteriorSum x₀ x₂ x₁ = girardExteriorSum x₀ x₁ x₂ := by
  have huc (p q : S²) : unitCross q p = -unitCross p q := by
    have hanti : toLp 2 (ofLp q.1 ⨯₃ ofLp p.1) = -toLp 2 (ofLp p.1 ⨯₃ ofLp q.1) := by
      rw [← cross_anticomm (ofLp p.1) (ofLp q.1), WithLp.toLp_neg]
    rw [unitCross_def, unitCross_def, hanti, norm_neg, smul_neg]
  rw [girardExteriorSum_def, girardExteriorSum_def, huc x₂ x₀, huc x₀ x₁, huc x₁ x₂,
    inner_neg_left, inner_neg_right, neg_neg, real_inner_comm (unitCross x₀ x₁) (unitCross x₂ x₀),
    inner_neg_left, inner_neg_right, neg_neg, real_inner_comm (unitCross x₁ x₂) (unitCross x₀ x₁),
    inner_neg_left, inner_neg_right, neg_neg, real_inner_comm (unitCross x₂ x₀) (unitCross x₁ x₂)]
  ring

/-- **Girard's Spherical Excess Theorem**: for any non-collinear spherical triangle `(x₀, x₁, x₂)`
on `S²` (`det3 x₀ x₁ x₂ ≠ 0`) and any initial Hopf lift `q₀` over `x₀`, `2 * Complex.arg` of the
three-dihedral holonomy equals the signed spherical excess
`Real.sign (det3 x₀ x₁ x₂) * (2π - ∑ᵢ ϑᵢ)`. -/
theorem two_mul_arg_fiberRatio_three_dihedral_eq_girard {x₀ x₁ x₂ : S²}
    (hdet : det3 x₀.1 x₁.1 x₂.1 ≠ 0) {q₀ : S³} (hq₀ : hopfMap q₀ = x₀)
    (hf : hopfMap (dihedralSphere x₂ x₀ (ne_neg_closing_of_det3_ne_zero hdet) *
        (dihedralSphere x₁ x₂ (ne_neg_right_of_det3_ne_zero hdet) *
          (dihedralSphere x₀ x₁ (ne_neg_left_of_det3_ne_zero hdet) * q₀))) = hopfMap q₀ :=
      (hopfMap_three_dihedralSphere_mul (ne_neg_left_of_det3_ne_zero hdet)
        (ne_neg_right_of_det3_ne_zero hdet)
        (ne_neg_closing_of_det3_ne_zero hdet) hq₀).trans hq₀.symm) :
    2 * Complex.arg (fiberRatio
        (dihedralSphere x₂ x₀ (ne_neg_closing_of_det3_ne_zero hdet) *
          (dihedralSphere x₁ x₂ (ne_neg_right_of_det3_ne_zero hdet) *
            (dihedralSphere x₀ x₁ (ne_neg_left_of_det3_ne_zero hdet) * q₀))) q₀ hf : ℂ) =
      Real.sign (det3 x₀.1 x₁.1 x₂.1) * girardUnsignedArea x₀ x₁ x₂ := by
  rcases lt_trichotomy (det3 x₀.1 x₁.1 x₂.1) 0 with hneg | hzero | hpos
  · have hswap_pos : 0 < det3 x₀.1 x₂.1 x₁.1 := by rw [det3_swap_right]; linarith
    have hsw := two_mul_arg_fiberRatio_three_dihedral_of_pos hswap_pos hq₀
    set z := fiberRatio
      (dihedralSphere x₂ x₀ (ne_neg_closing_of_det3_ne_zero hdet) *
        (dihedralSphere x₁ x₂ (ne_neg_right_of_det3_ne_zero hdet) *
          (dihedralSphere x₀ x₁ (ne_neg_left_of_det3_ne_zero hdet) * q₀))) q₀ hf
    set z' := fiberRatio
      (dihedralSphere x₁ x₀ (ne_neg_closing_of_det3_ne_zero hswap_pos.ne') *
        (dihedralSphere x₂ x₁ (ne_neg_right_of_det3_ne_zero hswap_pos.ne') *
          (dihedralSphere x₀ x₂ (ne_neg_left_of_det3_ne_zero hswap_pos.ne') * q₀))) q₀
      ((hopfMap_three_dihedralSphere_mul (ne_neg_left_of_det3_ne_zero hswap_pos.ne')
        (ne_neg_right_of_det3_ne_zero hswap_pos.ne')
        (ne_neg_closing_of_det3_ne_zero hswap_pos.ne') hq₀).trans hq₀.symm)
    have hconj : (z' : ℂ) = star (z : ℂ) := by
      apply Complex.ext
      · rw [Complex.star_def, Complex.conj_re, re_fiberRatio_three_dihedralSphere _ _ _ hq₀,
          re_fiberRatio_three_dihedralSphere _ _ _ hq₀, real_inner_comm x₀.1 x₂.1,
          real_inner_comm x₂.1 x₁.1, real_inner_comm x₁.1 x₀.1]
        congr 1
        · ring
        · congr 1; ring
      · rw [Complex.star_def, Complex.conj_im, im_fiberRatio_three_dihedralSphere _ _ _ hq₀,
          im_fiberRatio_three_dihedralSphere _ _ _ hq₀, det3_swap_right,
          real_inner_comm x₀.1 x₂.1, real_inner_comm x₂.1 x₁.1, real_inner_comm x₁.1 x₀.1,
          neg_div]
        congr 3; ring
    have him_ne : (z : ℂ).im ≠ 0 := by
      rw [im_fiberRatio_three_dihedralSphere _ _ _ hq₀]
      have hc₀₁ := one_add_inner_pos_of_ne_neg (ne_neg_left_of_det3_ne_zero hdet)
      have hc₁₂ := one_add_inner_pos_of_ne_neg (ne_neg_right_of_det3_ne_zero hdet)
      have hc₂₀ := one_add_inner_pos_of_ne_neg (ne_neg_closing_of_det3_ne_zero hdet)
      exact div_ne_zero hdet (Real.sqrt_ne_zero'.mpr (by positivity))
    have hne_pi : Complex.arg (z : ℂ) ≠ Real.pi := fun heq ↦
      him_ne (Complex.arg_eq_pi_iff.mp heq).2
    have harg_conj : Complex.arg (star (z : ℂ)) = -Complex.arg (z : ℂ) := by
      rw [Complex.star_def, Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h hne_pi]
    have harea_swap : girardUnsignedArea x₀ x₂ x₁ = girardUnsignedArea x₀ x₁ x₂ := by
      rw [girardUnsignedArea_def, girardUnsignedArea_def, girardExteriorSum_swap_right]
    rw [Real.sign_of_neg hneg, neg_one_mul]
    linarith [hsw, congrArg Complex.arg hconj, harg_conj, harea_swap]
  · exact absurd hzero hdet
  · rw [Real.sign_of_pos hpos, one_mul]
    exact two_mul_arg_fiberRatio_three_dihedral_of_pos hpos hq₀ hf

/-! ### 3. Pole-lift dihedral decomposition -/

/-- **Pole-lift dihedral decomposition**: lifting vertices `p₀, p₁` from a pole lift `q_Z` over `Z`
via `q₀ = Dihedral(Z, p₀) * q_Z` and `q₁ = Dihedral(Z, p₁) * q_Z` identifies the edge dihedral
ratio `fiberRatio (Dihedral(p₀, p₁) * q₀) q₁` with the three-dihedral triangle holonomy around
`(Z, p₀, p₁)`. -/
theorem fiberRatio_poleLift_eq_three_dihedral {Z p₀ p₁ : S²} {q_Z : S³}
    (hqZ : hopfMap q_Z = Z) (hZ₀ : Z ≠ -p₀) (hZ₁ : Z ≠ -p₁) (h₀₁ : p₀ ≠ -p₁)
    (hf₁ : hopfMap (dihedralSphere p₀ p₁ h₀₁ * (dihedralSphere Z p₀ hZ₀ * q_Z)) =
      hopfMap (dihedralSphere Z p₁ hZ₁ * q_Z) :=
      (hopfMap_dihedralSphere_mul h₀₁ (hopfMap_dihedralSphere_mul hZ₀ hqZ)).trans
        (hopfMap_dihedralSphere_mul hZ₁ hqZ).symm)
    (hf₂ : hopfMap (dihedralSphere p₁ Z (ne_neg_symm hZ₁) *
        (dihedralSphere p₀ p₁ h₀₁ * (dihedralSphere Z p₀ hZ₀ * q_Z))) = hopfMap q_Z :=
      (hopfMap_three_dihedralSphere_mul hZ₀ h₀₁ (ne_neg_symm hZ₁) hqZ).trans hqZ.symm) :
    fiberRatio (dihedralSphere p₀ p₁ h₀₁ * (dihedralSphere Z p₀ hZ₀ * q_Z))
        (dihedralSphere Z p₁ hZ₁ * q_Z) hf₁ =
      fiberRatio (dihedralSphere p₁ Z (ne_neg_symm hZ₁) *
        (dihedralSphere p₀ p₁ h₀₁ * (dihedralSphere Z p₀ hZ₀ * q_Z))) q_Z hf₂ := by
  apply quatOfCircle_injective; apply Subtype.ext
  rw [coe_quatOfCircle_fiberRatio, coe_quatOfCircle_fiberRatio,
    Metric.unitSphere.coe_mul, star_mul, ← coe_dihedralSphere_symm hZ₁ (ne_neg_symm hZ₁),
    Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul,
    Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul]
  simp only [mul_assoc]

/-- Complex value of the pole-lift edge dihedral ratio in cyclic `(p₀, p₁, Z)` coordinates. -/
theorem coe_fiberRatio_poleLift_eq {Z p₀ p₁ : S²} {q_Z : S³}
    (hqZ : hopfMap q_Z = Z) (hZ₀ : Z ≠ -p₀) (hZ₁ : Z ≠ -p₁) (h₀₁ : p₀ ≠ -p₁)
    (hf : hopfMap (dihedralSphere p₀ p₁ h₀₁ * (dihedralSphere Z p₀ hZ₀ * q_Z)) =
      hopfMap (dihedralSphere Z p₁ hZ₁ * q_Z) :=
      (hopfMap_dihedralSphere_mul h₀₁ (hopfMap_dihedralSphere_mul hZ₀ hqZ)).trans
        (hopfMap_dihedralSphere_mul hZ₁ hqZ).symm) :
    (fiberRatio (dihedralSphere p₀ p₁ h₀₁ * (dihedralSphere Z p₀ hZ₀ * q_Z))
        (dihedralSphere Z p₁ hZ₁ * q_Z) hf : ℂ) =
      (((1 + ⟪p₀.1, p₁.1⟫_ℝ + ⟪p₁.1, Z.1⟫_ℝ + ⟪Z.1, p₀.1⟫_ℝ : ℝ) : ℂ) +
        (det3 p₀.1 p₁.1 Z.1 : ℂ) * Complex.I) /
        Real.sqrt (2 * (1 + ⟪p₀.1, p₁.1⟫_ℝ) * (1 + ⟪p₁.1, Z.1⟫_ℝ) * (1 + ⟪Z.1, p₀.1⟫_ℝ)) := by
  rw [fiberRatio_poleLift_eq_three_dihedral hqZ hZ₀ hZ₁ h₀₁ hf,
    coe_fiberRatio_three_dihedralSphere hZ₀ h₀₁ (ne_neg_symm hZ₁) hqZ,
    det3_cycle_left Z.1 p₀.1 p₁.1]
  congr 1
  · congr 2; ring
  · congr 2; ring

/-! ### 4. Erratum 2 counterexamples to `\label{eq:unsigned_triangle_area}` -/

/-- Point `(3/5, 4/5, 0)` on `S²`, forming a right spherical wedge `(sphereI, wedgeX₁, sphereK)`
of area `arccos(3/5)`. -/
def wedgeX₁ : S² :=
  ⟨toLp 2 ![3 / 5, 4 / 5, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    norm_num⟩

/-- **Single-triangle counterexample to `\label{eq:unsigned_triangle_area}`**: on the positively
oriented wedge `(sphereI, wedgeX₁, sphereK)` (`det3 = 4 / 5 > 0`), `girardUnsignedArea` equals
`Real.arccos (3 / 5)` while `paperUnsignedTriangleArea` equals `Real.pi - Real.arccos (3 / 5)`,
so the two formulas disagree. -/
theorem paperUnsignedTriangleArea_ne_girardUnsignedArea_wedge :
    det3 sphereI.1 wedgeX₁.1 sphereK.1 = 4 / 5 ∧
      girardUnsignedArea sphereI wedgeX₁ sphereK = Real.arccos (3 / 5) ∧
      paperUnsignedTriangleArea sphereI wedgeX₁ sphereK = Real.pi - Real.arccos (3 / 5) ∧
      paperUnsignedTriangleArea sphereI wedgeX₁ sphereK ≠
        girardUnsignedArea sphereI wedgeX₁ sphereK := by
  have hdet : det3 sphereI.1 wedgeX₁.1 sphereK.1 = 4 / 5 := by
    rw [det3_def, inner_fin3_eq]
    simp [coe_sphereI, wedgeX₁, coe_sphereK, cross_apply]
  have huc_ki : unitCross sphereK sphereI = sphereJ.1 := by
    rw [unitCross_def]
    have hcr : toLp 2 (ofLp sphereK.1 ⨯₃ ofLp sphereI.1) = sphereJ.1 := by
      ext i; fin_cases i <;> simp [coe_sphereI, coe_sphereJ, coe_sphereK, cross_apply]
    rw [hcr, mem_sphere_zero_iff_norm.mp sphereJ.2, inv_one, one_smul]
  have huc_iw : unitCross sphereI wedgeX₁ = sphereK.1 := by
    rw [unitCross_def]
    have hcr : toLp 2 (ofLp sphereI.1 ⨯₃ ofLp wedgeX₁.1) = (4 / 5 : ℝ) • sphereK.1 := by
      ext i; fin_cases i <;> simp [coe_sphereI, wedgeX₁, coe_sphereK, cross_apply]
    rw [hcr, norm_smul, mem_sphere_zero_iff_norm.mp sphereK.2, mul_one, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5), smul_smul, inv_mul_cancel₀ (by norm_num),
      one_smul]
  have huc_wk : unitCross wedgeX₁ sphereK = toLp 2 ![4 / 5, -3 / 5, 0] := by
    rw [unitCross_def]
    have hcr : toLp 2 (ofLp wedgeX₁.1 ⨯₃ ofLp sphereK.1) = toLp 2 ![4 / 5, -3 / 5, 0] := by
      ext i; fin_cases i <;> simp [wedgeX₁, coe_sphereK, cross_apply]; norm_num
    have hnorm : ‖toLp 2 (![4 / 5, -3 / 5, 0] : Fin 3 → ℝ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hcr, hnorm, inv_one, one_smul]
  have hin1 : ⟪unitCross sphereK sphereI, unitCross sphereI wedgeX₁⟫_ℝ = 0 := by
    rw [huc_ki, huc_iw, inner_fin3_eq]; simp [coe_sphereJ, coe_sphereK]
  have hin2 : ⟪unitCross sphereI wedgeX₁, unitCross wedgeX₁ sphereK⟫_ℝ = 0 := by
    rw [huc_iw, huc_wk, inner_fin3_eq]; simp [coe_sphereK]
  have hin3 : ⟪unitCross wedgeX₁ sphereK, unitCross sphereK sphereI⟫_ℝ = -(3 / 5) := by
    rw [huc_wk, huc_ki, inner_fin3_eq]; simp [coe_sphereJ]; norm_num
  have hgir : girardUnsignedArea sphereI wedgeX₁ sphereK = Real.arccos (3 / 5) := by
    rw [girardUnsignedArea_def, girardExteriorSum_def, hin1, hin2, hin3, Real.arccos_zero,
      Real.arccos_neg]; ring
  have hpap :
      paperUnsignedTriangleArea sphereI wedgeX₁ sphereK = Real.pi - Real.arccos (3 / 5) := by
    linarith [paperUnsignedTriangleArea_add_girardUnsignedArea sphereI wedgeX₁ sphereK]
  refine ⟨hdet, hgir, hpap, fun heq ↦ ?_⟩
  rw [hgir, hpap] at heq
  have hhalf : Real.arccos (3 / 5) = Real.pi / 2 := by linarith
  have hcos := congrArg Real.cos hhalf
  rw [Real.cos_arccos (by norm_num) (by norm_num), Real.cos_pi_div_two] at hcos
  norm_num at hcos

/-- Normalized barycenter `(1/√3, 1/√3, 1/√3)` of the positive octant on `S²`. -/
def octantBarycenter : S² :=
  ⟨toLp 2 ![(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num⟩

/-- Each of the three sub-triangles `(v i, v (finRotate 3 i), octantBarycenter)` subdividing the
positive octant `v = ![sphereI, sphereJ, sphereK]` has determinant `(Real.sqrt 3)⁻¹ > 0`. -/
theorem det3_octant_barycenter (i : Fin 3) :
    let v : Fin 3 → S² := ![sphereI, sphereJ, sphereK]
    det3 (v i).1 (v (finRotate 3 i)).1 octantBarycenter.1 = (Real.sqrt 3)⁻¹ := by
  intro v
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  fin_cases i
  · change det3 sphereI.1 (v (finRotate 3 0)).1 octantBarycenter.1 = _
    rw [r0, det3_def, inner_fin3_eq]
    simp [v, coe_sphereI, coe_sphereJ, octantBarycenter, cross_apply]
  · change det3 sphereJ.1 (v (finRotate 3 1)).1 octantBarycenter.1 = _
    rw [r1, det3_def, inner_fin3_eq]
    simp [v, coe_sphereJ, coe_sphereK, octantBarycenter, cross_apply]
  · change det3 sphereK.1 (v (finRotate 3 2)).1 octantBarycenter.1 = _
    rw [r2, det3_def, inner_fin3_eq]
    simp [v, coe_sphereK, coe_sphereI, octantBarycenter, cross_apply]

/-- **Octant-barycenter pole-triangulation counterexample modulo `4π`**: subdividing the positive
octant `v = ![sphereI, sphereJ, sphereK]` from the interior pole `Z = octantBarycenter` produces
three positively oriented sub-triangles whose signed `girardUnsignedArea` sum equals `π / 2`,
whereas the paper's `\label{eq:gauss_bonnet}` + `\label{eq:unsigned_triangle_area}` sum equals
`5π / 2`, which differs from `π / 2` both in `ℝ` and in `AddCircle (4 * Real.pi)`. -/
theorem octant_barycenter_paperPoleSum_ne_mod_four_pi :
    let v : Fin 3 → S² := ![sphereI, sphereJ, sphereK]
    (∀ i : Fin 3, 0 < det3 (v i).1 (v (finRotate 3 i)).1 octantBarycenter.1) ∧
      (∑ i : Fin 3, Real.sign (det3 (v i).1 (v (finRotate 3 i)).1 octantBarycenter.1) *
        girardUnsignedArea (v i) (v (finRotate 3 i)) octantBarycenter = Real.pi / 2) ∧
      (∑ i : Fin 3, Real.sign (det3 (v i).1 (v (finRotate 3 i)).1 octantBarycenter.1) *
        paperUnsignedTriangleArea (v i) (v (finRotate 3 i)) octantBarycenter =
          5 * Real.pi / 2) ∧
      ((5 * Real.pi / 2 : ℝ) : AddCircle (4 * Real.pi)) ≠
        ((Real.pi / 2 : ℝ) : AddCircle (4 * Real.pi)) := by
  intro v
  have hpos : ∀ i : Fin 3, 0 < det3 (v i).1 (v (finRotate 3 i)).1 octantBarycenter.1 := fun i ↦ by
    rw [det3_octant_barycenter i]; positivity
  have hsign : ∀ i : Fin 3,
      Real.sign (det3 (v i).1 (v (finRotate 3 i)).1 octantBarycenter.1) = 1 := fun i ↦
    Real.sign_of_pos (hpos i)
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have hsub_area (a b : S²) (hd : det3 a.1 b.1 octantBarycenter.1 = (Real.sqrt 3)⁻¹)
      (hab : ⟪a.1, b.1⟫_ℝ = 0)
      (haz : ⟪a.1, octantBarycenter.1⟫_ℝ = (Real.sqrt 3)⁻¹)
      (hbz : ⟪b.1, octantBarycenter.1⟫_ℝ = (Real.sqrt 3)⁻¹) :
      girardUnsignedArea a b octantBarycenter = Real.pi / 6 := by
    have hd_pos : 0 < det3 a.1 b.1 octantBarycenter.1 := by rw [hd]; positivity
    have hza : ⟪octantBarycenter.1, a.1⟫_ℝ = (Real.sqrt 3)⁻¹ :=
      (real_inner_comm a.1 octantBarycenter.1).trans haz
    obtain ⟨q₀, hq₀⟩ := hopfMap_surjective a
    have hgir := two_mul_arg_fiberRatio_three_dihedral_eq_girard hd_pos.ne' hq₀
    rw [Real.sign_of_pos hd_pos, one_mul] at hgir
    set z := fiberRatio
      (dihedralSphere octantBarycenter a (ne_neg_closing_of_det3_ne_zero hd_pos.ne') *
        (dihedralSphere b octantBarycenter (ne_neg_right_of_det3_ne_zero hd_pos.ne') *
          (dihedralSphere a b (ne_neg_left_of_det3_ne_zero hd_pos.ne') * q₀))) q₀ _
    have hre_pos : 0 < (z : ℂ).re := by
      rw [re_fiberRatio_three_dihedralSphere _ _ _ hq₀, hab, hbz, hza]
      have hden : 0 < Real.sqrt (2 * (1 + 0) * (1 + (Real.sqrt 3)⁻¹) * (1 + (Real.sqrt 3)⁻¹)) :=
        Real.sqrt_pos.mpr (by positivity)
      exact div_pos (by positivity) hden
    have him_pos : 0 < (z : ℂ).im := by
      rw [im_fiberRatio_three_dihedralSphere _ _ _ hq₀, hd]
      have hc₀₁ := one_add_inner_pos_of_ne_neg (ne_neg_left_of_det3_ne_zero hd_pos.ne')
      have hc₁₂ := one_add_inner_pos_of_ne_neg (ne_neg_right_of_det3_ne_zero hd_pos.ne')
      have hc₂₀ := one_add_inner_pos_of_ne_neg (ne_neg_closing_of_det3_ne_zero hd_pos.ne')
      exact div_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
    have harg_pos : 0 < Complex.arg (z : ℂ) := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him_pos.le) fun h0 ↦ ?_
      have hz1 : z = 1 := by rw [← Circle.exp_arg z, ← h0, Circle.exp_zero]
      rw [hz1, Circle.coe_one, Complex.one_im] at him_pos
      exact lt_irrefl 0 him_pos
    have harg_lt : Complex.arg (z : ℂ) < Real.pi / 2 :=
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
    have hcube : (z ^ 3 : Circle) = Circle.exp (Real.pi / 4) := by
      apply Subtype.ext; apply Complex.ext
      · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
        push_cast
        rw [coe_fiberRatio_three_dihedralSphere _ _ _ hq₀, hab, hbz, hza, hd]
        set s := Real.sqrt 3
        set D := Real.sqrt (2 * (1 + 0) * (1 + s⁻¹) * (1 + s⁻¹))
        have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hs_ne : s ≠ 0 := by positivity
        have hD_eq : D = Real.sqrt 2 * (s + 1) / s := by
          have hr : 2 * (1 + 0) * (1 + s⁻¹) * (1 + s⁻¹) = 2 * (1 + s⁻¹) ^ 2 := by ring
          dsimp only [D]
          rw [hr, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
          field_simp [hs_ne]
        have hr2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hr2_ne : Real.sqrt 2 ≠ 0 := by positivity
        have hs1_ne : s + 1 ≠ 0 := by positivity
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, pow_three,
          Complex.div_ofReal_re, Complex.div_ofReal_im]
        rw [hD_eq]
        field_simp [hs_ne, hr2_ne, hs1_ne]
        have hs3 : s ^ 3 = 3 * s := by rw [show s ^ 3 = s ^ 2 * s by ring, hs_sq]
        have hr4 : Real.sqrt 2 ^ 4 = 4 := by
          rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hr2_sq]; norm_num
        ring_nf; rw [hs3, hs_sq, hr4]; ring
      · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]
        push_cast
        rw [coe_fiberRatio_three_dihedralSphere _ _ _ hq₀, hab, hbz, hza, hd]
        set s := Real.sqrt 3
        set D := Real.sqrt (2 * (1 + 0) * (1 + s⁻¹) * (1 + s⁻¹))
        have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hs_ne : s ≠ 0 := by positivity
        have hD_eq : D = Real.sqrt 2 * (s + 1) / s := by
          have hr : 2 * (1 + 0) * (1 + s⁻¹) * (1 + s⁻¹) = 2 * (1 + s⁻¹) ^ 2 := by ring
          dsimp only [D]
          rw [hr, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
          field_simp [hs_ne]
        have hr2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hr2_ne : Real.sqrt 2 ≠ 0 := by positivity
        have hs1_ne : s + 1 ≠ 0 := by positivity
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, pow_three,
          Complex.div_ofReal_re, Complex.div_ofReal_im]
        rw [hD_eq]
        field_simp [hs_ne, hr2_ne, hs1_ne]
        have hs3 : s ^ 3 = 3 * s := by rw [show s ^ 3 = s ^ 2 * s by ring, hs_sq]
        have hr4 : Real.sqrt 2 ^ 4 = 4 := by
          rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hr2_sq]; norm_num
        ring_nf; rw [hs3, hs_sq, hr4]; ring
    have hexp3 : Circle.exp (3 * Complex.arg (z : ℂ)) = Circle.exp (Real.pi / 4) := by
      rw [show (3 : ℝ) * Complex.arg (z : ℂ) =
          Complex.arg (z : ℂ) + (Complex.arg (z : ℂ) + Complex.arg (z : ℂ)) by ring,
        Circle.exp_add, Circle.exp_add, Circle.exp_arg, ← pow_three, hcube]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hexp3
    have hpi := Real.pi_pos
    have hk_lt : (k : ℝ) < 1 := by nlinarith
    have hk_gt : -1 < (k : ℝ) := by nlinarith
    have hk_int_lt : k < 1 := by exact_mod_cast hk_lt
    have hk_int_gt : -1 < k := by exact_mod_cast hk_gt
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero, zero_mul] at hk
    linarith
  have hgir_sum :
      ∑ i : Fin 3, Real.sign (det3 (v i).1 (v (finRotate 3 i)).1 octantBarycenter.1) *
        girardUnsignedArea (v i) (v (finRotate 3 i)) octantBarycenter = Real.pi / 2 := by
    simp only [hsign, one_mul, Fin.sum_univ_three]
    have ha0 : girardUnsignedArea (v 0) (v (finRotate 3 0)) octantBarycenter = Real.pi / 6 := by
      have hd := det3_octant_barycenter 0
      dsimp only at hd
      rw [r0] at hd ⊢
      exact hsub_area sphereI sphereJ hd
        (by rw [inner_fin3_eq]; simp [coe_sphereI, coe_sphereJ])
        (by rw [inner_fin3_eq]; simp [coe_sphereI, octantBarycenter])
        (by rw [inner_fin3_eq]; simp [coe_sphereJ, octantBarycenter])
    have ha1 : girardUnsignedArea (v 1) (v (finRotate 3 1)) octantBarycenter = Real.pi / 6 := by
      have hd := det3_octant_barycenter 1
      dsimp only at hd
      rw [r1] at hd ⊢
      exact hsub_area sphereJ sphereK hd
        (by rw [inner_fin3_eq]; simp [coe_sphereJ, coe_sphereK])
        (by rw [inner_fin3_eq]; simp [coe_sphereJ, octantBarycenter])
        (by rw [inner_fin3_eq]; simp [coe_sphereK, octantBarycenter])
    have ha2 : girardUnsignedArea (v 2) (v (finRotate 3 2)) octantBarycenter = Real.pi / 6 := by
      have hd := det3_octant_barycenter 2
      dsimp only at hd
      rw [r2] at hd ⊢
      exact hsub_area sphereK sphereI hd
        (by rw [inner_fin3_eq]; simp [coe_sphereK, coe_sphereI])
        (by rw [inner_fin3_eq]; simp [coe_sphereK, octantBarycenter])
        (by rw [inner_fin3_eq]; simp [coe_sphereI, octantBarycenter])
    rw [ha0, ha1, ha2]; ring
  have hpap_sum :
      ∑ i : Fin 3, Real.sign (det3 (v i).1 (v (finRotate 3 i)).1 octantBarycenter.1) *
        paperUnsignedTriangleArea (v i) (v (finRotate 3 i)) octantBarycenter =
          5 * Real.pi / 2 := by
    have hrew : ∀ i : Fin 3,
        Real.sign (det3 (v i).1 (v (finRotate 3 i)).1 octantBarycenter.1) *
          paperUnsignedTriangleArea (v i) (v (finRotate 3 i)) octantBarycenter =
        Real.pi - Real.sign (det3 (v i).1 (v (finRotate 3 i)).1 octantBarycenter.1) *
          girardUnsignedArea (v i) (v (finRotate 3 i)) octantBarycenter := fun i ↦ by
      rw [hsign i, one_mul, one_mul]
      linarith [paperUnsignedTriangleArea_add_girardUnsignedArea
        (v i) (v (finRotate 3 i)) octantBarycenter]
    simp only [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, hgir_sum]
    ring
  refine ⟨hpos, hgir_sum, hpap_sum, fun hmod ↦ ?_⟩
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff] at hmod
  obtain ⟨k, hk⟩ := hmod
  rw [zsmul_eq_mul] at hk
  have hk_int : 2 * k = 1 := by
    exact_mod_cast mul_right_cancel₀ Real.pi_pos.ne'
      (by linarith : (2 * k : ℝ) * Real.pi = 1 * Real.pi)
  omega

end

end Papers.arxiv_2303_14555
