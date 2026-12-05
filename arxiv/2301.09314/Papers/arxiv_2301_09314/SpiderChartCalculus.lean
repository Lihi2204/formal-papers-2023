module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Khimshiashvili, Dirk Siersma, "Hooke
   and Coulomn Energy of Tripod Spiders", arXiv:2301.09314 (v1),
   https://arxiv.org/abs/2301.09314. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09314.SpiderManifold
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Planar Coordinate Calculus and Fold/Corner Derivatives for 3-Leg Spiders (`arXiv:2301.09314v1`)

This module develops the planar basis calculus, derivatives of the semicircle arc map
`circleArcPoint`, and exact first/second derivatives and Jacobian determinants of the algebraic
fold and corner projections (`foldProj`, `cornerProj`) needed for the smooth oriented atlas and
Morse index calculations on `SpiderConfiguration` (`arXiv:2301.09314v1`, Section 2.5).

## Main declarations

- `Papers.arxiv_2301_09314.planeBasisVec0`, `Papers.arxiv_2301_09314.planeBasisVec1`,
  `Papers.arxiv_2301_09314.det_plane_eq_planarCross`,
  `Papers.arxiv_2301_09314.det_plane_eq_planarCross_unit`,
  `Papers.arxiv_2301_09314.det_orientReflectCLM`: basis vectors and determinant identities on
  `Plane`.
- `Papers.arxiv_2301_09314.hasDerivAt_circleArcPoint`,
  `Papers.arxiv_2301_09314.deriv_circleArcPoint_zero`,
  `Papers.arxiv_2301_09314.hasDerivAt_deriv_circleArcPoint_zero`,
  `Papers.arxiv_2301_09314.circleArcPoint_injective`: first and second derivatives and
  injectivity of the algebraic semicircle parametrization.
- `Papers.arxiv_2301_09314.foldP`, `Papers.arxiv_2301_09314.foldProj`,
  `Papers.arxiv_2301_09314.hasFDerivAt_foldProj`,
  `Papers.arxiv_2301_09314.fderiv_foldProj_zero`,
  `Papers.arxiv_2301_09314.fderiv_fderiv_foldProj_zero`,
  `Papers.arxiv_2301_09314.det_fderiv_foldProj`: 1-leg fold chart coordinate projection and its
  first/second derivatives and Jacobian determinant.
- `Papers.arxiv_2301_09314.cornerP`, `Papers.arxiv_2301_09314.cornerQ`,
  `Papers.arxiv_2301_09314.cornerProj`,
  `Papers.arxiv_2301_09314.det_fderiv_cornerProj`,
  `Papers.arxiv_2301_09314.fderiv_cornerProj_zero`,
  `Papers.arxiv_2301_09314.fderiv_fderiv_cornerProj_zero`: 2-leg corner chart coordinate
  projection and its first/second derivatives and Jacobian determinant.

## Source correspondence

- Section 2.5 (`Spider3Leg_Jan12.tex`, lines 226–265): local fold and corner coordinates for the
  configuration space $\mathcal{C}$ and projection $\pi : \mathcal{C} \to W$.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology unitInterval
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2301_09314

/-! ### Section 1: Planar Linear Algebra and `circleArcPoint` Calculus -/

section PlanarCalculus

private lemma plane_inner_eq (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma plane_ext_iff {u v : Plane} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

/-- First standard basis vector `(1, 0)` of `Plane`. -/
@[expose] def planeBasisVec0 : Plane := WithLp.toLp 2 ![1, 0]

/-- Second standard basis vector `(0, 1)` of `Plane`. -/
@[expose] def planeBasisVec1 : Plane := WithLp.toLp 2 ![0, 1]

@[simp]
theorem planeBasisVec0_apply (i : Fin 2) : planeBasisVec0 i = if i = 0 then 1 else 0 := by
  fin_cases i <;> rfl

@[simp]
theorem planeBasisVec1_apply (i : Fin 2) : planeBasisVec1 i = if i = 0 then 0 else 1 := by
  fin_cases i <;> rfl

private lemma plane_eq_coord_smul (v : Plane) :
    v = v 0 • planeBasisVec0 + v 1 • planeBasisVec1 := by
  rw [plane_ext_iff]; constructor <;> simp

theorem det_plane_eq_planarCross (L : Plane →L[ℝ] Plane) :
    LinearMap.det (L : Plane →ₗ[ℝ] Plane) =
      EuclideanGeometry.planarCross (L planeBasisVec0) (L planeBasisVec1) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb0 : b 0 = planeBasisVec0 := by
    rw [plane_ext_iff]; simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = planeBasisVec1 := by
    rw [plane_ext_iff]; simp [b, EuclideanSpace.basisFun_apply]
  have hrepr : ∀ v (i : Fin 2), b.repr v i = v i := by
    intro v i
    change ((EuclideanSpace.basisFun (Fin 2) ℝ).repr v) i = v i
    simp
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb0, hb1, hrepr,
    EuclideanGeometry.planarCross_def]
  ring

theorem det_plane_eq_planarCross_unit (L : Plane →L[ℝ] Plane) {u : Plane} (hu : ‖u‖ = 1) :
    LinearMap.det (L : Plane →ₗ[ℝ] Plane) =
      EuclideanGeometry.planarCross (L u) (L (EuclideanGeometry.rot90 u)) := by
  rw [det_plane_eq_planarCross]
  have hLu : L u = u 0 • L planeBasisVec0 + u 1 • L planeBasisVec1 := by
    conv_lhs => rw [plane_eq_coord_smul u, map_add, map_smul, map_smul]
  have hLru : L (EuclideanGeometry.rot90 u) =
      (-u 1) • L planeBasisVec0 + u 0 • L planeBasisVec1 := by
    conv_lhs =>
      rw [show EuclideanGeometry.rot90 u = (-u 1) • planeBasisVec0 + u 0 • planeBasisVec1 from
        plane_ext_iff.mpr (by simp), map_add, map_smul, map_smul]
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := real_inner_self_eq_norm_sq u
    rw [plane_inner_eq, hu, one_pow] at this
    linarith
  rw [hLu, hLru, EuclideanGeometry.planarCross_add_left, EuclideanGeometry.planarCross_add_right,
    EuclideanGeometry.planarCross_add_right, EuclideanGeometry.planarCross_smul_left,
    EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_left,
    EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_right,
    EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_smul_right,
    EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self,
    EuclideanGeometry.planarCross_self, EuclideanGeometry.planarCross_antisymm (L planeBasisVec1)]
  calc
    EuclideanGeometry.planarCross (L planeBasisVec0) (L planeBasisVec1)
        = (u 0 ^ 2 + u 1 ^ 2) *
            EuclideanGeometry.planarCross (L planeBasisVec0) (L planeBasisVec1) := by
          rw [hsq, one_mul]
    _ = _ := by ring

@[simp]
theorem det_orientReflectCLM (b : Bool) :
    LinearMap.det (orientReflectCLM b : Plane →ₗ[ℝ] Plane) = signBool b := by
  rw [det_plane_eq_planarCross]
  simp [EuclideanGeometry.planarCross_def]

theorem planarCross_mul_planarCross (w₁ w₂ v₀ v₁ : Plane) :
    EuclideanGeometry.planarCross w₁ w₂ * EuclideanGeometry.planarCross v₀ v₁ =
      ⟪w₁, v₀⟫ * ⟪w₂, v₁⟫ - ⟪w₁, v₁⟫ * ⟪w₂, v₀⟫ := by
  rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def,
    plane_inner_eq, plane_inner_eq, plane_inner_eq, plane_inner_eq]
  ring

theorem eq_zero_of_inner_ortho {v₁ v₂ w : Plane}
    (hcr : EuclideanGeometry.planarCross v₁ v₂ ≠ 0) (h1 : ⟪v₁, w⟫ = 0) (h2 : ⟪v₂, w⟫ = 0) :
    w = 0 := by
  have hmul := planarCross_mul_planarCross v₁ v₂ w (EuclideanGeometry.rot90 w)
  rw [h1, h2, zero_mul, mul_zero, sub_zero, EuclideanGeometry.planarCross_self_rot90] at hmul
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hcr))

theorem hasDerivAt_circleArcPoint (A u : Plane) {a y : ℝ} (hy : |y| < a) :
    HasDerivAt (circleArcPoint A u a)
      ((-y / Real.sqrt (a ^ 2 - y ^ 2)) • u + EuclideanGeometry.rot90 u) y := by
  have hrad : 0 < a ^ 2 - y ^ 2 := by
    have : y ^ 2 < a ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
    linarith
  have hsub : HasDerivAt (fun t : ℝ ↦ a ^ 2 - t ^ 2) (-2 * y) y := by
    simpa [mul_comm] using (hasDerivAt_const y (a ^ 2)).fun_sub ((hasDerivAt_id y).fun_pow 2)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (a ^ 2 - t ^ 2))
      ((-2 * y) / (2 * Real.sqrt (a ^ 2 - y ^ 2))) y := hsub.sqrt hrad.ne'
  have hcoef : (-2 * y) / (2 * Real.sqrt (a ^ 2 - y ^ 2)) = -y / Real.sqrt (a ^ 2 - y ^ 2) := by
    have hsnz : Real.sqrt (a ^ 2 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
    field_simp [hsnz]
  rw [hcoef] at hsqrt
  have hfull :
      HasDerivAt (fun t ↦ A + Real.sqrt (a ^ 2 - t ^ 2) • u + t • EuclideanGeometry.rot90 u)
        ((-y / Real.sqrt (a ^ 2 - y ^ 2)) • u + EuclideanGeometry.rot90 u) y := by
    simpa using ((hasDerivAt_const y A).fun_add (hsqrt.smul_const u)).fun_add
      ((hasDerivAt_id y).smul_const (EuclideanGeometry.rot90 u))
  refine hfull.congr_of_eventuallyEq (Eventually.of_forall fun i ↦ ?_)
  simp [circleArcPoint_def]

theorem deriv_circleArcPoint_zero (A u : Plane) {a : ℝ} (ha : 0 < a) :
    deriv (circleArcPoint A u a) 0 = EuclideanGeometry.rot90 u := by
  simpa using (hasDerivAt_circleArcPoint A u (by simpa using ha : |(0 : ℝ)| < a)).deriv

theorem hasDerivAt_deriv_circleArcPoint_zero (A u : Plane) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (deriv (circleArcPoint A u a)) (-(a⁻¹) • u) 0 := by
  have hnum : HasDerivAt (fun t : ℝ ↦ -t) (-1 : ℝ) 0 := (hasDerivAt_id 0).fun_neg
  have hsub : HasDerivAt (fun t : ℝ ↦ a ^ 2 - t ^ 2) 0 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (a ^ 2)).fun_sub ((hasDerivAt_id (0 : ℝ)).fun_pow 2)
  have hden0 : Real.sqrt (a ^ 2 - (0 : ℝ) ^ 2) = a := by simp [Real.sqrt_sq ha.le]
  have hden := hsub.sqrt (by norm_num; exact ha.ne')
  have hdiv := hnum.fun_div hden (by rw [hden0]; exact ha.ne')
  have hval : ((-1 : ℝ) * Real.sqrt (a ^ 2 - (0 : ℝ) ^ 2) -
      -0 * (0 / (2 * Real.sqrt (a ^ 2 - (0 : ℝ) ^ 2)))) /
      Real.sqrt (a ^ 2 - (0 : ℝ) ^ 2) ^ 2 = -(a⁻¹) := by
    rw [hden0]; simp only [neg_zero, zero_div, zero_mul, sub_zero, neg_mul, one_mul]
    field_simp [ha.ne']
  rw [hval] at hdiv
  have hev : deriv (circleArcPoint A u a) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (-t / Real.sqrt (a ^ 2 - t ^ 2)) • u + EuclideanGeometry.rot90 u := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr ha) ha] with t ht
    exact (hasDerivAt_circleArcPoint A u (abs_lt.mpr ht)).deriv
  exact ((hdiv.smul_const u).add_const _).congr_of_eventuallyEq hev

theorem circleArcPoint_injective {A u : Plane} (hu : ‖u‖ = 1) (a : ℝ) :
    Function.Injective (circleArcPoint A u a) := fun _ _ h ↦ by
  simpa [inner_circleArcPoint_rot90 hu] using
    congrArg (fun p ↦ ⟪p - A, EuclideanGeometry.rot90 u⟫) h

end PlanarCalculus

/-! ### Section 2: Fold & Corner Projections, First/Second Derivatives, and Jacobians -/

section FoldAndCornerDerivatives

/-- First coordinate linear projection `v ↦ v 0` on `Plane`. -/
noncomputable def proj0CLM : Plane →L[ℝ] ℝ := innerSL ℝ planeBasisVec0

/-- Second coordinate linear projection `v ↦ v 1` on `Plane`. -/
noncomputable def proj1CLM : Plane →L[ℝ] ℝ := innerSL ℝ planeBasisVec1

@[simp]
theorem proj0CLM_apply (v : Plane) : proj0CLM v = v 0 := by
  simp [proj0CLM, plane_inner_eq]

@[simp]
theorem proj1CLM_apply (v : Plane) : proj1CLM v = v 1 := by
  simp [proj1CLM, plane_inner_eq]

private noncomputable def smulRightCLM (L : Plane →L[ℝ] ℝ) :
    Plane →L[ℝ] (Plane →L[ℝ] Plane) :=
  let f : Plane →ₗ[ℝ] (Plane →L[ℝ] Plane) :=
    { toFun := fun p ↦ L.smulRight p
      map_add' := fun p q ↦ ContinuousLinearMap.ext fun v ↦ by simp [smul_add]
      map_smul' := fun c p ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [ContinuousLinearMap.smulRight_apply, RingHom.id_apply,
          FunLike.coe_smul, Pi.smul_apply]
        exact smul_comm _ _ _ }
  ⟨f, f.continuous_of_finiteDimensional⟩

@[simp]
private lemma smulRightCLM_apply (L : Plane →L[ℝ] ℝ) (p : Plane) :
    smulRightCLM L p = L.smulRight p :=
  rfl

private lemma hasDerivAt_comp_clm {g : ℝ → Plane} {v : Plane} (L : Plane →L[ℝ] ℝ) {y : Plane}
    (hg : HasDerivAt g v (L y)) :
    HasFDerivAt (fun z ↦ g (L z)) (L.smulRight v) y := by
  refine (hg.hasFDerivAt.comp y L.hasFDerivAt).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun z ↦ by simp

/-- Leg-1 elbow point along the semicircle fold chart. -/
noncomputable def foldP (A u₁ : Plane) (a₁ : ℝ) (flip : Bool) (y : Plane) : Plane :=
  circleArcPoint A u₁ a₁ (orientReflect flip y 0)

theorem foldP_def (A u₁ : Plane) (a₁ : ℝ) (flip : Bool) (y : Plane) :
    foldP A u₁ a₁ flip y = circleArcPoint A u₁ a₁ (orientReflect flip y 0) := by
  rfl

/-- Workspace projection `spiderProj` in a leg-1 fold chart. -/
noncomputable def foldProj (A u₁ u₂ : Plane) (a₁ b₁ : ℝ) (flip : Bool) (y : Plane) : Plane :=
  circleArcPoint (foldP A u₁ a₁ flip y) u₂ b₁ (orientReflect flip y 1)

theorem foldProj_def (A u₁ u₂ : Plane) (a₁ b₁ : ℝ) (flip : Bool) (y : Plane) :
    foldProj A u₁ u₂ a₁ b₁ flip y =
      circleArcPoint (foldP A u₁ a₁ flip y) u₂ b₁ (orientReflect flip y 1) := by
  rfl

theorem foldProj_eq_add (A u₁ u₂ : Plane) (a₁ b₁ : ℝ) (flip : Bool) (y : Plane) :
    foldProj A u₁ u₂ a₁ b₁ flip y =
      circleArcPoint A u₁ a₁ (orientReflect flip y 0) +
        circleArcPoint 0 u₂ b₁ (orientReflect flip y 1) := by
  simp only [foldProj_def, foldP_def, circleArcPoint_def, zero_add]
  abel

@[simp]
theorem foldP_zero {A u₁ : Plane} {a₁ : ℝ} (ha₁ : 0 ≤ a₁) (flip : Bool) :
    foldP A u₁ a₁ flip 0 = A + a₁ • u₁ := by
  simp [foldP_def, circleArcPoint_zero ha₁]

@[simp]
theorem foldProj_zero {A u₁ u₂ : Plane} {a₁ b₁ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (flip : Bool) :
    foldProj A u₁ u₂ a₁ b₁ flip 0 = A + a₁ • u₁ + b₁ • u₂ := by
  simp [foldProj_def, foldP_zero ha₁, circleArcPoint_zero hb₁]

theorem hasFDerivAt_foldProj (A u₁ u₂ : Plane) {a₁ b₁ : ℝ} (flip : Bool) {y : Plane}
    (hy0 : |orientReflect flip y 0| < a₁) (hy1 : |orientReflect flip y 1| < b₁) :
    HasFDerivAt (foldProj A u₁ u₂ a₁ b₁ flip)
      ((proj0CLM.comp (orientReflectCLM flip)).smulRight
          (deriv (circleArcPoint A u₁ a₁) (orientReflect flip y 0)) +
        (proj1CLM.comp (orientReflectCLM flip)).smulRight
          (deriv (circleArcPoint 0 u₂ b₁) (orientReflect flip y 1))) y := by
  set L₀ : Plane →L[ℝ] ℝ := proj0CLM.comp (orientReflectCLM flip)
  set L₁ : Plane →L[ℝ] ℝ := proj1CLM.comp (orientReflectCLM flip)
  have hL0y : L₀ y = orientReflect flip y 0 := by simp [L₀]
  have hL1y : L₁ y = orientReflect flip y 1 := by simp [L₁]
  have hd0 : HasDerivAt (circleArcPoint A u₁ a₁)
      (deriv (circleArcPoint A u₁ a₁) (orientReflect flip y 0)) (L₀ y) := by
    have hd := hasDerivAt_circleArcPoint A u₁ hy0
    rw [hd.deriv]; rw [hL0y]; exact hd
  have hd1 : HasDerivAt (circleArcPoint 0 u₂ b₁)
      (deriv (circleArcPoint 0 u₂ b₁) (orientReflect flip y 1)) (L₁ y) := by
    have hd := hasDerivAt_circleArcPoint 0 u₂ hy1
    rw [hd.deriv]; rw [hL1y]; exact hd
  refine ((hasDerivAt_comp_clm L₀ hd0).fun_add
    (hasDerivAt_comp_clm L₁ hd1)).congr_of_eventuallyEq ?_
  filter_upwards with z
  simp [foldProj_eq_add, L₀, L₁]

theorem fderiv_foldProj_zero (A u₁ u₂ : Plane) {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (flip : Bool) (v : Plane) :
    fderiv ℝ (foldProj A u₁ u₂ a₁ b₁ flip) 0 v =
      v 0 • EuclideanGeometry.rot90 u₁ +
        (signBool flip * v 1) • EuclideanGeometry.rot90 u₂ := by
  rw [(hasFDerivAt_foldProj A u₁ u₂ flip (by simpa using ha₁) (by simpa using hb₁)).fderiv]
  simp [deriv_circleArcPoint_zero A u₁ ha₁, deriv_circleArcPoint_zero 0 u₂ hb₁]

theorem fderiv_fderiv_foldProj_zero (A u₁ u₂ : Plane) {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (flip : Bool) (v w : Plane) :
    fderiv ℝ (fderiv ℝ (foldProj A u₁ u₂ a₁ b₁ flip)) 0 v w =
      -((v 0 * w 0) * a₁⁻¹) • u₁ - ((v 1 * w 1) * b₁⁻¹) • u₂ := by
  set L₀ : Plane →L[ℝ] ℝ := proj0CLM.comp (orientReflectCLM flip)
  set L₁ : Plane →L[ℝ] ℝ := proj1CLM.comp (orientReflectCLM flip)
  have hnhds : {z : Plane | |L₀ z| < a₁ ∧ |L₁ z| < b₁} ∈ 𝓝 (0 : Plane) :=
    IsOpen.mem_nhds ((isOpen_lt L₀.continuous.abs continuous_const).inter
      (isOpen_lt L₁.continuous.abs continuous_const)) ⟨by simpa using ha₁, by simpa using hb₁⟩
  have hev : fderiv ℝ (foldProj A u₁ u₂ a₁ b₁ flip) =ᶠ[𝓝 (0 : Plane)]
      fun z ↦ smulRightCLM L₀ (deriv (circleArcPoint A u₁ a₁) (L₀ z)) +
        smulRightCLM L₁ (deriv (circleArcPoint 0 u₂ b₁) (L₁ z)) := by
    filter_upwards [hnhds] with z hz
    have hz0 : |orientReflect flip z 0| < a₁ := by simpa [L₀] using hz.1
    have hz1 : |orientReflect flip z 1| < b₁ := by simpa [L₁] using hz.2
    have hL0z : L₀ z = orientReflect flip z 0 := by simp [L₀]
    have hL1z : L₁ z = orientReflect flip z 1 := by simp [L₁]
    rw [(hasFDerivAt_foldProj A u₁ u₂ flip hz0 hz1).fderiv, ← hL0z, ← hL1z]
    rfl
  have hL00 : L₀ 0 = 0 := by simp [L₀]
  have hL10 : L₁ 0 = 0 := by simp [L₁]
  have hd0 : HasFDerivAt (fun z ↦ deriv (circleArcPoint A u₁ a₁) (L₀ z))
      (L₀.smulRight (-(a₁⁻¹) • u₁)) 0 := by
    have hd := hasDerivAt_deriv_circleArcPoint_zero A u₁ ha₁
    rw [← hL00] at hd
    exact hasDerivAt_comp_clm L₀ hd
  have hd1 : HasFDerivAt (fun z ↦ deriv (circleArcPoint 0 u₂ b₁) (L₁ z))
      (L₁.smulRight (-(b₁⁻¹) • u₂)) 0 := by
    have hd := hasDerivAt_deriv_circleArcPoint_zero 0 u₂ hb₁
    rw [← hL10] at hd
    exact hasDerivAt_comp_clm L₁ hd
  have htot := ((smulRightCLM L₀).hasFDerivAt.comp 0 hd0).fun_add
    ((smulRightCLM L₁).hasFDerivAt.comp 0 hd1)
  rw [(htot.congr_of_eventuallyEq hev).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smulRightCLM_apply,
    ContinuousLinearMap.smulRight_apply, L₀, L₁, proj0CLM_apply, proj1CLM_apply,
    orientReflectCLM_apply, orientReflect_apply_zero, orientReflect_apply_one]
  have hsb := signBool_sq flip
  rw [smul_smul, smul_smul, smul_smul, smul_smul]
  have h1 : w 0 * v 0 * -a₁⁻¹ = -(v 0 * w 0 * a₁⁻¹) := by ring
  have h2 : signBool flip * w 1 * (signBool flip * v 1) * -b₁⁻¹ = -(v 1 * w 1 * b₁⁻¹) := by
    linear_combination -(w 1 * v 1 * b₁⁻¹) * hsb
  rw [h1, h2, neg_smul, neg_smul, ← sub_eq_add_neg]

theorem det_fderiv_foldProj (A u₁ : Plane) {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (hu₁ : ‖u₁‖ = 1) (ε₁ flip : Bool) {y : Plane}
    (hy0 : |orientReflect flip y 0| < a₁) (hy1 : |orientReflect flip y 1| < b₁) :
    let u₂ := signBool ε₁ • u₁
    let P := foldP A u₁ a₁ flip y
    let X := foldProj A u₁ u₂ a₁ b₁ flip y
    let s₁ := Real.sqrt (a₁ ^ 2 - orientReflect flip y 0 ^ 2)
    let s₂ := Real.sqrt (b₁ ^ 2 - orientReflect flip y 1 ^ 2)
    LinearMap.det (fderiv ℝ (foldProj A u₁ u₂ a₁ b₁ flip) y : Plane →ₗ[ℝ] Plane) =
      -(signBool flip) * EuclideanGeometry.planarCross (X - A) (P - A) / (s₁ * s₂) := by
  intro u₂ P X s₁ s₂
  have hs1 : 0 < s₁ := Real.sqrt_pos.mpr (by
    have : orientReflect flip y 0 ^ 2 < a₁ ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (orientReflect flip y 0)]
    linarith)
  have hs2 : 0 < s₂ := Real.sqrt_pos.mpr (by
    have : orientReflect flip y 1 ^ 2 < b₁ ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (orientReflect flip y 1)]
    linarith)
  rw [(hasFDerivAt_foldProj A u₁ u₂ flip hy0 hy1).fderiv, det_plane_eq_planarCross]
  have hd0 : deriv (circleArcPoint A u₁ a₁) (orientReflect flip y 0) =
      (-(orientReflect flip y 0) / s₁) • u₁ + EuclideanGeometry.rot90 u₁ :=
    (hasDerivAt_circleArcPoint A u₁ hy0).deriv
  have hd1 : deriv (circleArcPoint 0 u₂ b₁) (orientReflect flip y 1) =
      (-(orientReflect flip y 1) / s₂) • u₂ + EuclideanGeometry.rot90 u₂ :=
    (hasDerivAt_circleArcPoint 0 u₂ hy1).deriv
  have hB00 : (proj0CLM.comp (orientReflectCLM flip)) planeBasisVec0 = 1 := by simp
  have hB10 : (proj1CLM.comp (orientReflectCLM flip)) planeBasisVec0 = 0 := by simp
  have hB01 : (proj0CLM.comp (orientReflectCLM flip)) planeBasisVec1 = 0 := by simp
  have hB11 : (proj1CLM.comp (orientReflectCLM flip)) planeBasisVec1 = signBool flip := by simp
  have hL0 : ((proj0CLM.comp (orientReflectCLM flip)).smulRight
      (deriv (circleArcPoint A u₁ a₁) (orientReflect flip y 0)) +
      (proj1CLM.comp (orientReflectCLM flip)).smulRight
      (deriv (circleArcPoint 0 u₂ b₁) (orientReflect flip y 1))) planeBasisVec0 =
      (-(orientReflect flip y 0) / s₁) • u₁ + EuclideanGeometry.rot90 u₁ := by
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, hB00, hB10, zero_smul,
      one_smul, add_zero]
    exact hd0
  have hL1 : ((proj0CLM.comp (orientReflectCLM flip)).smulRight
      (deriv (circleArcPoint A u₁ a₁) (orientReflect flip y 0)) +
      (proj1CLM.comp (orientReflectCLM flip)).smulRight
      (deriv (circleArcPoint 0 u₂ b₁) (orientReflect flip y 1))) planeBasisVec1 =
      (signBool flip * signBool ε₁) •
        ((-(orientReflect flip y 1) / s₂) • u₁ + EuclideanGeometry.rot90 u₁) := by
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, hB01, hB11, zero_smul, zero_add]
    rw [hd1]
    simp only [u₂, EuclideanGeometry.rot90_smul]
    module
  have hdet_lhs :
      EuclideanGeometry.planarCross
        ((-(orientReflect flip y 0) / s₁) • u₁ + EuclideanGeometry.rot90 u₁)
        ((signBool flip * signBool ε₁) •
          ((-(orientReflect flip y 1) / s₂) • u₁ + EuclideanGeometry.rot90 u₁)) =
      (signBool flip * signBool ε₁) *
        (orientReflect flip y 1 / s₂ - orientReflect flip y 0 / s₁) := by
    simp only [EuclideanGeometry.planarCross_add_left, EuclideanGeometry.planarCross_add_right,
      EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_right,
      EuclideanGeometry.planarCross_self, EuclideanGeometry.planarCross_self_rot90, hu₁, one_pow,
      EuclideanGeometry.planarCross_antisymm (EuclideanGeometry.rot90 u₁) u₁]
    ring
  have hPA : P - A = s₁ • u₁ + orientReflect flip y 0 • EuclideanGeometry.rot90 u₁ := by
    simp [P, foldP_def, circleArcPoint_def, s₁, add_assoc]
  have hXP : X - P =
      signBool ε₁ • (s₂ • u₁ + orientReflect flip y 1 • EuclideanGeometry.rot90 u₁) := by
    simp only [X, P, foldProj_def, circleArcPoint_def, u₂, s₂, EuclideanGeometry.rot90_smul]
    module
  have hcross_eq : EuclideanGeometry.planarCross (X - A) (P - A) =
      signBool ε₁ * (s₂ * orientReflect flip y 0 - s₁ * orientReflect flip y 1) := by
    rw [show X - A = (X - P) + (P - A) by abel, EuclideanGeometry.planarCross_add_left,
      EuclideanGeometry.planarCross_self, add_zero, hXP, hPA]
    simp only [EuclideanGeometry.planarCross_add_left, EuclideanGeometry.planarCross_add_right,
      EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_right,
      EuclideanGeometry.planarCross_self, EuclideanGeometry.planarCross_self_rot90, hu₁, one_pow,
      EuclideanGeometry.planarCross_antisymm (EuclideanGeometry.rot90 u₁) u₁]
    ring
  rw [hL0, hL1, hdet_lhs, hcross_eq]
  field_simp [hs1.ne', hs2.ne']
  ring

/-- Leg-1 elbow point along the 2-leg corner chart. -/
noncomputable def cornerP (A u₁ : Plane) (a₁ : ℝ) (flip : Bool) (y : Plane) : Plane :=
  circleArcPoint A u₁ a₁ (orientReflect flip y 0)

/-- Leg-2 elbow point along the 2-leg corner chart. -/
noncomputable def cornerQ (B u₂ : Plane) (a₂ : ℝ) (flip : Bool) (y : Plane) : Plane :=
  circleArcPoint B u₂ a₂ (orientReflect flip y 1)

/-- Workspace projection `spiderProj` in a 2-leg corner chart. -/
noncomputable def cornerProj (A B u₁ u₂ : Plane) (a₁ b₁ a₂ b₂ : ℝ)
    (σ₁₂ flip : Bool) (y : Plane) : Plane :=
  circleInterSigned (cornerP A u₁ a₁ flip y) (cornerQ B u₂ a₂ flip y) b₁ b₂ (signBool σ₁₂)

theorem cornerP_def (A u₁ : Plane) (a₁ : ℝ) (flip : Bool) (y : Plane) :
    cornerP A u₁ a₁ flip y = circleArcPoint A u₁ a₁ (orientReflect flip y 0) := by
  rfl

theorem cornerQ_def (B u₂ : Plane) (a₂ : ℝ) (flip : Bool) (y : Plane) :
    cornerQ B u₂ a₂ flip y = circleArcPoint B u₂ a₂ (orientReflect flip y 1) := by
  rfl

theorem cornerProj_def (A B u₁ u₂ : Plane) (a₁ b₁ a₂ b₂ : ℝ) (σ₁₂ flip : Bool) (y : Plane) :
    cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y =
      circleInterSigned (cornerP A u₁ a₁ flip y) (cornerQ B u₂ a₂ flip y)
        b₁ b₂ (signBool σ₁₂) := by
  rfl

@[simp]
theorem cornerP_zero {A u₁ : Plane} {a₁ : ℝ} (ha₁ : 0 ≤ a₁) (flip : Bool) :
    cornerP A u₁ a₁ flip 0 = A + a₁ • u₁ := by
  simp [cornerP_def, circleArcPoint_zero ha₁]

@[simp]
theorem cornerQ_zero {B u₂ : Plane} {a₂ : ℝ} (ha₂ : 0 ≤ a₂) (flip : Bool) :
    cornerQ B u₂ a₂ flip 0 = B + a₂ • u₂ := by
  simp [cornerQ_def, circleArcPoint_zero ha₂]

theorem contDiffAt_circleArc_coord (A u : Plane) {a : ℝ} (L : Plane →L[ℝ] ℝ) {y : Plane}
    (hy : |L y| < a) :
    ContDiffAt ℝ ∞ (fun z ↦ circleArcPoint A u a (L z)) y :=
  ((contDiffOn_circleArcPoint A u a).contDiffAt
    (Ioo_mem_nhds (abs_lt.mp hy).1 (abs_lt.mp hy).2)).comp y L.contDiff.contDiffAt

theorem contDiffAt_cornerP (A u₁ : Plane) {a₁ : ℝ} (flip : Bool) {y : Plane}
    (hy0 : |orientReflect flip y 0| < a₁) :
    ContDiffAt ℝ ∞ (cornerP A u₁ a₁ flip) y := by
  have h : cornerP A u₁ a₁ flip =
      fun z ↦ circleArcPoint A u₁ a₁ ((proj0CLM.comp (orientReflectCLM flip)) z) := by
    ext z; simp [cornerP_def]
  rw [h]
  exact contDiffAt_circleArc_coord A u₁ _ (by simpa using hy0)

theorem contDiffAt_cornerQ (B u₂ : Plane) {a₂ : ℝ} (flip : Bool) {y : Plane}
    (hy1 : |orientReflect flip y 1| < a₂) :
    ContDiffAt ℝ ∞ (cornerQ B u₂ a₂ flip) y := by
  have h : cornerQ B u₂ a₂ flip =
      fun z ↦ circleArcPoint B u₂ a₂ ((proj1CLM.comp (orientReflectCLM flip)) z) := by
    ext z; simp [cornerQ_def]
  rw [h]
  exact contDiffAt_circleArc_coord B u₂ _ (by simpa using hy1)

theorem contDiffAt_circleInterSigned {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (s : ℝ)
    {p₁ p₂ : Plane} (hlo : |r₁ - r₂| < dist p₁ p₂) (hhi : dist p₁ p₂ < r₁ + r₂) :
    ContDiffAt ℝ ∞ (fun p : Plane × Plane ↦ circleInterSigned p.1 p.2 r₁ r₂ s) (p₁, p₂) := by
  refine (contDiffOn_circleInterSigned hr₁ hr₂ s).contDiffAt (Metric.mem_nhds_iff.mpr ?_)
  let ε := min (dist p₁ p₂ - |r₁ - r₂|) (r₁ + r₂ - dist p₁ p₂) / 2
  have hε : 0 < ε := div_pos (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)) two_pos
  refine ⟨ε, hε, fun q hq ↦ ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
  have hε1 : ε ≤ (dist p₁ p₂ - |r₁ - r₂|) / 2 :=
    div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
  have hε2 : ε ≤ (r₁ + r₂ - dist p₁ p₂) / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
  have htri1 := dist_triangle p₁ q.1 p₂
  have htri2 := dist_triangle q.1 q.2 p₂
  have htri3 := dist_triangle q.1 p₁ q.2
  have htri4 := dist_triangle p₁ p₂ q.2
  have hq1 : dist p₁ q.1 < ε := by rw [dist_comm]; exact hq.1
  have hq2 : dist p₂ q.2 < ε := by rw [dist_comm]; exact hq.2
  exact ⟨by linarith, by linarith⟩

theorem cornerProj_setup (A B u₁ u₂ : Plane) {a₁ b₁ a₂ b₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (σ₁₂ flip : Bool) {y : Plane}
    (hy0 : |orientReflect flip y 0| < a₁) (hy1 : |orientReflect flip y 1| < a₂)
    (hlo : |b₁ - b₂| < dist (cornerP A u₁ a₁ flip y) (cornerQ B u₂ a₂ flip y))
    (hhi : dist (cornerP A u₁ a₁ flip y) (cornerQ B u₂ a₂ flip y) < b₁ + b₂) :
    ContDiffAt ℝ ∞ (cornerP A u₁ a₁ flip) y ∧
    ContDiffAt ℝ ∞ (cornerQ B u₂ a₂ flip) y ∧
    ContDiffAt ℝ ∞ (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip) y ∧
    ((fun z ↦ ‖cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip z - cornerP A u₁ a₁ flip z‖ ^ 2)
      =ᶠ[𝓝 y] fun _ ↦ b₁ ^ 2) ∧
    ((fun z ↦ ‖cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip z - cornerQ B u₂ a₂ flip z‖ ^ 2)
      =ᶠ[𝓝 y] fun _ ↦ b₂ ^ 2) := by
  have hcP := contDiffAt_cornerP A u₁ flip hy0
  have hcQ := contDiffAt_cornerQ B u₂ flip hy1
  have hcX : ContDiffAt ℝ ∞ (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip) y := by
    have hfun : cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip =
        (fun p : Plane × Plane ↦ circleInterSigned p.1 p.2 b₁ b₂ (signBool σ₁₂)) ∘
          fun z ↦ (cornerP A u₁ a₁ flip z, cornerQ B u₂ a₂ flip z) := rfl
    rw [hfun]
    exact (contDiffAt_circleInterSigned hb₁ hb₂ (signBool σ₁₂) hlo hhi).comp y (hcP.prodMk hcQ)
  have hPQ_nhds : { z : Plane | dist (cornerP A u₁ a₁ flip z) (cornerQ B u₂ a₂ flip z) ∈
      Ioo |b₁ - b₂| (b₁ + b₂) } ∈ 𝓝 y :=
    (hcP.continuousAt.dist hcQ.continuousAt) (isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩)
  refine ⟨hcP, hcQ, hcX, ?_, ?_⟩
  · filter_upwards [hPQ_nhds] with z hz
    have hne := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) hz.1)
    rw [← dist_eq_norm, cornerProj_def,
      dist_circleInterSigned_left hne hb₁ hb₂ hz.1.le hz.2.le]
  · filter_upwards [hPQ_nhds] with z hz
    have hne := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) hz.1)
    rw [← dist_eq_norm, cornerProj_def,
      dist_circleInterSigned_right hne hb₁ hb₂ hz.1.le hz.2.le]

private lemma fderiv_norm_sq_const_orth {f g : Plane → Plane} {y : Plane} {r : ℝ}
    (hconst : (fun z ↦ ‖f z - g z‖ ^ 2) =ᶠ[𝓝 y] fun _ ↦ r ^ 2)
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (v : Plane) :
    ⟪f y - g y, fderiv ℝ f y v - fderiv ℝ g y v⟫ = 0 := by
  have h0 : fderiv ℝ (fun z ↦ ‖f z - g z‖ ^ 2) y = 0 := by rw [hconst.fderiv_eq]; simp
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).norm_sq.fderiv] at h0
  have hv := DFunLike.congr_fun h0 v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, sub_apply,
    zero_apply, nsmul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left two_ne_zero

theorem det_fderiv_cornerProj (A B u₁ u₂ : Plane) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 < a₂) (hb₂ : 0 ≤ b₂)
    (σ₁₂ flip : Bool) {y : Plane}
    (hy0 : |orientReflect flip y 0| < a₁) (hy1 : |orientReflect flip y 1| < a₂)
    (hlo : |b₁ - b₂| < dist (cornerP A u₁ a₁ flip y) (cornerQ B u₂ a₂ flip y))
    (hhi : dist (cornerP A u₁ a₁ flip y) (cornerQ B u₂ a₂ flip y) < b₁ + b₂) :
    let P := cornerP A u₁ a₁ flip y
    let Q := cornerQ B u₂ a₂ flip y
    let X := cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y
    let s₁ := Real.sqrt (a₁ ^ 2 - orientReflect flip y 0 ^ 2)
    let s₂ := Real.sqrt (a₂ ^ 2 - orientReflect flip y 1 ^ 2)
    EuclideanGeometry.planarCross (Q - P) (X - P) *
        LinearMap.det (fderiv ℝ (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip) y :
          Plane →ₗ[ℝ] Plane) =
      signBool flip *
        (EuclideanGeometry.planarCross (X - A) (P - A) *
          EuclideanGeometry.planarCross (X - B) (Q - B)) / (s₁ * s₂) := by
  intro P Q X s₁ s₂
  have hs1 : 0 < s₁ := Real.sqrt_pos.mpr (by
    have : orientReflect flip y 0 ^ 2 < a₁ ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (orientReflect flip y 0)]
    linarith)
  have hs2 : 0 < s₂ := Real.sqrt_pos.mpr (by
    have : orientReflect flip y 1 ^ 2 < a₂ ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (orientReflect flip y 1)]
    linarith)
  obtain ⟨hcP, hcQ, hcX, hPsq, hQsq⟩ :=
    cornerProj_setup A B u₁ u₂ hb₁ hb₂ σ₁₂ flip hy0 hy1 hlo hhi
  set L₀ : Plane →L[ℝ] ℝ := proj0CLM.comp (orientReflectCLM flip)
  set L₁ : Plane →L[ℝ] ℝ := proj1CLM.comp (orientReflectCLM flip)
  have hL0y : L₀ y = orientReflect flip y 0 := by simp [L₀]
  have hL1y : L₁ y = orientReflect flip y 1 := by simp [L₁]
  have hdP : HasFDerivAt (cornerP A u₁ a₁ flip)
      (L₀.smulRight (deriv (circleArcPoint A u₁ a₁) (orientReflect flip y 0))) y := by
    have hd : HasDerivAt (circleArcPoint A u₁ a₁)
        (deriv (circleArcPoint A u₁ a₁) (orientReflect flip y 0)) (L₀ y) := by
      have h := hasDerivAt_circleArcPoint A u₁ hy0
      rw [h.deriv]; rw [hL0y]; exact h
    refine (hasDerivAt_comp_clm L₀ hd).congr_of_eventuallyEq ?_
    filter_upwards with z; simp [cornerP_def, L₀]
  have hdQ : HasFDerivAt (cornerQ B u₂ a₂ flip)
      (L₁.smulRight (deriv (circleArcPoint B u₂ a₂) (orientReflect flip y 1))) y := by
    have hd : HasDerivAt (circleArcPoint B u₂ a₂)
        (deriv (circleArcPoint B u₂ a₂) (orientReflect flip y 1)) (L₁ y) := by
      have h := hasDerivAt_circleArcPoint B u₂ hy1
      rw [h.deriv]; rw [hL1y]; exact h
    refine (hasDerivAt_comp_clm L₁ hd).congr_of_eventuallyEq ?_
    filter_upwards with z; simp [cornerQ_def, L₁]
  have hdX := hcX.differentiableAt (by norm_num)
  have hdP_d := hcP.differentiableAt (by norm_num)
  have hdQ_d := hcQ.differentiableAt (by norm_num)
  have hXP_orth := fderiv_norm_sq_const_orth hPsq hdX hdP_d
  have hXQ_orth := fderiv_norm_sq_const_orth hQsq hdX hdQ_d
  have hP_rot : s₁ • deriv (circleArcPoint A u₁ a₁) (orientReflect flip y 0) =
      EuclideanGeometry.rot90 (P - A) := by
    have hdr := (hasDerivAt_circleArcPoint A u₁ hy0).deriv
    have hPA : P - A = s₁ • u₁ + orientReflect flip y 0 • EuclideanGeometry.rot90 u₁ := by
      simp [P, cornerP_def, circleArcPoint_def, s₁, add_assoc]
    rw [hdr, hPA, EuclideanGeometry.rot90_add, EuclideanGeometry.rot90_smul,
      EuclideanGeometry.rot90_smul, EuclideanGeometry.rot90_rot90, smul_add, smul_smul,
      mul_div_cancel₀ _ hs1.ne']
    module
  have hQ_rot : s₂ • deriv (circleArcPoint B u₂ a₂) (orientReflect flip y 1) =
      EuclideanGeometry.rot90 (Q - B) := by
    have hdr := (hasDerivAt_circleArcPoint B u₂ hy1).deriv
    have hQB : Q - B = s₂ • u₂ + orientReflect flip y 1 • EuclideanGeometry.rot90 u₂ := by
      simp [Q, cornerQ_def, circleArcPoint_def, s₂, add_assoc]
    rw [hdr, hQB, EuclideanGeometry.rot90_add, EuclideanGeometry.rot90_smul,
      EuclideanGeometry.rot90_smul, EuclideanGeometry.rot90_rot90, smul_add, smul_smul,
      mul_div_cancel₀ _ hs2.ne']
    module
  have hB00 : L₀ planeBasisVec0 = 1 := by simp [L₀]
  have hB11 : L₁ planeBasisVec1 = signBool flip := by simp [L₁]
  have hB10 : L₁ planeBasisVec0 = 0 := by simp [L₁]
  have hB01 : L₀ planeBasisVec1 = 0 := by simp [L₀]
  have hXP_e0 : ⟪X - P, fderiv ℝ (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip) y
      planeBasisVec0⟫ = -EuclideanGeometry.planarCross (X - A) (P - A) / s₁ := by
    have he := hXP_orth planeBasisVec0
    rw [inner_sub_right, sub_eq_zero, hdP.fderiv] at he
    simp only [ContinuousLinearMap.smulRight_apply, hB00, one_smul] at he
    have hin : s₁ * ⟪X - P, deriv (circleArcPoint A u₁ a₁) (orientReflect flip y 0)⟫ =
        -EuclideanGeometry.planarCross (X - A) (P - A) := by
      rw [← inner_smul_right, hP_rot, real_inner_comm,
        ← EuclideanGeometry.planarCross_eq_inner_rot90,
        show X - A = (X - P) + (P - A) by abel, EuclideanGeometry.planarCross_add_left,
        EuclideanGeometry.planarCross_self, add_zero,
        EuclideanGeometry.planarCross_antisymm (X - P) (P - A), neg_neg]
    rw [he, eq_div_iff hs1.ne', mul_comm, hin]
  have hXQ_e1 : ⟪X - Q, fderiv ℝ (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip) y
      planeBasisVec1⟫ = -signBool flip * EuclideanGeometry.planarCross (X - B) (Q - B) / s₂ := by
    have he := hXQ_orth planeBasisVec1
    rw [inner_sub_right, sub_eq_zero, hdQ.fderiv] at he
    simp only [ContinuousLinearMap.smulRight_apply, hB11, inner_smul_right] at he
    have hin : s₂ * ⟪X - Q, deriv (circleArcPoint B u₂ a₂) (orientReflect flip y 1)⟫ =
        -EuclideanGeometry.planarCross (X - B) (Q - B) := by
      rw [← inner_smul_right, hQ_rot, real_inner_comm,
        ← EuclideanGeometry.planarCross_eq_inner_rot90,
        show X - B = (X - Q) + (Q - B) by abel, EuclideanGeometry.planarCross_add_left,
        EuclideanGeometry.planarCross_self, add_zero,
        EuclideanGeometry.planarCross_antisymm (X - Q) (Q - B), neg_neg]
    rw [he, eq_div_iff hs2.ne']
    linear_combination (signBool flip) * hin
  have hXQ_e0 : ⟪X - Q, fderiv ℝ (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip) y
      planeBasisVec0⟫ = 0 := by
    have he := hXQ_orth planeBasisVec0
    rw [inner_sub_right, sub_eq_zero, hdQ.fderiv] at he
    simpa [hB10] using he
  have hXP_e1 : ⟪X - P, fderiv ℝ (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip) y
      planeBasisVec1⟫ = 0 := by
    have he := hXP_orth planeBasisVec1
    rw [inner_sub_right, sub_eq_zero, hdP.fderiv] at he
    simpa [hB01] using he
  have hQPX : EuclideanGeometry.planarCross (Q - P) (X - P) =
      EuclideanGeometry.planarCross (X - P) (X - Q) := by
    rw [show Q - P = (X - P) - (X - Q) by abel, EuclideanGeometry.planarCross_sub_left,
      EuclideanGeometry.planarCross_self, zero_sub,
      EuclideanGeometry.planarCross_antisymm (X - Q) (X - P), neg_neg]
  rw [hQPX, det_plane_eq_planarCross, planarCross_mul_planarCross, hXP_e0, hXQ_e1,
    hXP_e1, hXQ_e0]
  field_simp [hs1.ne', hs2.ne']
  ring

theorem fderiv_cornerProj_zero (A B u₁ u₂ : Plane) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 < a₂) (hb₂ : 0 ≤ b₂)
    (σ₁₂ flip : Bool)
    (hlo : |b₁ - b₂| < dist (A + a₁ • u₁) (B + a₂ • u₂))
    (hhi : dist (A + a₁ • u₁) (B + a₂ • u₂) < b₁ + b₂)
    (hcr₁ : EuclideanGeometry.planarCross
      (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip 0 - A) (a₁ • u₁) = 0)
    (hcr₂ : EuclideanGeometry.planarCross
      (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip 0 - B) (a₂ • u₂) = 0) :
    fderiv ℝ (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip) 0 = 0 := by
  set P₀ := cornerP A u₁ a₁ flip 0
  set Q₀ := cornerQ B u₂ a₂ flip 0
  set X₀ := cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip 0
  have hP₀ : P₀ = A + a₁ • u₁ := cornerP_zero ha₁.le flip
  have hQ₀ : Q₀ = B + a₂ • u₂ := cornerQ_zero ha₂.le flip
  have hlo' : |b₁ - b₂| < dist P₀ Q₀ := by simpa [P₀, Q₀, hP₀, hQ₀] using hlo
  have hhi' : dist P₀ Q₀ < b₁ + b₂ := by simpa [P₀, Q₀, hP₀, hQ₀] using hhi
  obtain ⟨hcP, hcQ, hcX, hPsq, hQsq⟩ := cornerProj_setup A B u₁ u₂ hb₁ hb₂ σ₁₂ flip
    (by simpa using ha₁) (by simpa using ha₂) hlo' hhi'
  have hXP_orth := fderiv_norm_sq_const_orth hPsq (hcX.differentiableAt (by norm_num))
    (hcP.differentiableAt (by norm_num))
  have hXQ_orth := fderiv_norm_sq_const_orth hQsq (hcX.differentiableAt (by norm_num))
    (hcQ.differentiableAt (by norm_num))
  set L₀ : Plane →L[ℝ] ℝ := proj0CLM.comp (orientReflectCLM flip)
  set L₁ : Plane →L[ℝ] ℝ := proj1CLM.comp (orientReflectCLM flip)
  have hL00 : L₀ 0 = 0 := by simp [L₀]
  have hL10 : L₁ 0 = 0 := by simp [L₁]
  have hdP : HasFDerivAt (cornerP A u₁ a₁ flip)
      (L₀.smulRight (EuclideanGeometry.rot90 u₁)) 0 := by
    have hd : HasDerivAt (circleArcPoint A u₁ a₁) (EuclideanGeometry.rot90 u₁) (L₀ 0) := by
      rw [hL00]
      simpa using hasDerivAt_circleArcPoint A u₁ (by simpa using ha₁ : |(0 : ℝ)| < a₁)
    refine (hasDerivAt_comp_clm L₀ hd).congr_of_eventuallyEq ?_
    filter_upwards with z; simp [cornerP_def, L₀]
  have hdQ : HasFDerivAt (cornerQ B u₂ a₂ flip)
      (L₁.smulRight (EuclideanGeometry.rot90 u₂)) 0 := by
    have hd : HasDerivAt (circleArcPoint B u₂ a₂) (EuclideanGeometry.rot90 u₂) (L₁ 0) := by
      rw [hL10]
      simpa using hasDerivAt_circleArcPoint B u₂ (by simpa using ha₂ : |(0 : ℝ)| < a₂)
    refine (hasDerivAt_comp_clm L₁ hd).congr_of_eventuallyEq ?_
    filter_upwards with z; simp [cornerQ_def, L₁]
  have hXP_u1 : ⟪X₀ - P₀, EuclideanGeometry.rot90 u₁⟫ = 0 := by
    have hin : a₁ * ⟪X₀ - P₀, EuclideanGeometry.rot90 u₁⟫ = 0 := by
      rw [← inner_smul_right, show a₁ • EuclideanGeometry.rot90 u₁ =
          EuclideanGeometry.rot90 (P₀ - A) by rw [hP₀, add_sub_cancel_left,
          EuclideanGeometry.rot90_smul], real_inner_comm,
        ← EuclideanGeometry.planarCross_eq_inner_rot90,
        show X₀ - P₀ = (X₀ - A) - (P₀ - A) by abel, EuclideanGeometry.planarCross_sub_right,
        EuclideanGeometry.planarCross_self, sub_zero,
        EuclideanGeometry.planarCross_antisymm (P₀ - A) (X₀ - A), hP₀, add_sub_cancel_left,
        hcr₁, neg_zero]
    exact (mul_eq_zero.mp hin).resolve_left ha₁.ne'
  have hXQ_u2 : ⟪X₀ - Q₀, EuclideanGeometry.rot90 u₂⟫ = 0 := by
    have hin : a₂ * ⟪X₀ - Q₀, EuclideanGeometry.rot90 u₂⟫ = 0 := by
      rw [← inner_smul_right, show a₂ • EuclideanGeometry.rot90 u₂ =
          EuclideanGeometry.rot90 (Q₀ - B) by rw [hQ₀, add_sub_cancel_left,
          EuclideanGeometry.rot90_smul], real_inner_comm,
        ← EuclideanGeometry.planarCross_eq_inner_rot90,
        show X₀ - Q₀ = (X₀ - B) - (Q₀ - B) by abel, EuclideanGeometry.planarCross_sub_right,
        EuclideanGeometry.planarCross_self, sub_zero,
        EuclideanGeometry.planarCross_antisymm (Q₀ - B) (X₀ - B), hQ₀, add_sub_cancel_left,
        hcr₂, neg_zero]
    exact (mul_eq_zero.mp hin).resolve_left ha₂.ne'
  have hcr_PQ : EuclideanGeometry.planarCross (X₀ - P₀) (X₀ - Q₀) ≠ 0 := by
    have hcr' : EuclideanGeometry.planarCross (Q₀ - P₀) (X₀ - P₀) ≠ 0 := by
      have hpos := planarCross_circleInterSigned_pos_of_strict (signBool_ne_zero σ₁₂) hb₁ hb₂ hlo'
        hhi'
      intro hz; simp only [X₀, cornerProj_def, P₀, Q₀] at hz; rw [hz, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    intro hz; apply hcr'
    rw [show Q₀ - P₀ = (X₀ - P₀) - (X₀ - Q₀) by abel, EuclideanGeometry.planarCross_sub_left,
      EuclideanGeometry.planarCross_self, zero_sub,
      EuclideanGeometry.planarCross_antisymm (X₀ - Q₀) (X₀ - P₀), hz, neg_zero, neg_zero]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  refine eq_zero_of_inner_ortho hcr_PQ ?_ ?_
  · have h := hXP_orth v
    rw [inner_sub_right, sub_eq_zero, hdP.fderiv] at h
    simp only [ContinuousLinearMap.smulRight_apply] at h
    change ⟪X₀ - P₀, fderiv ℝ (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip) 0 v⟫ =
      ⟪X₀ - P₀, L₀ v • EuclideanGeometry.rot90 u₁⟫ at h
    rwa [inner_smul_right, hXP_u1, mul_zero] at h
  · have h := hXQ_orth v
    rw [inner_sub_right, sub_eq_zero, hdQ.fderiv] at h
    simp only [ContinuousLinearMap.smulRight_apply] at h
    change ⟪X₀ - Q₀, fderiv ℝ (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip) 0 v⟫ =
      ⟪X₀ - Q₀, L₁ v • EuclideanGeometry.rot90 u₂⟫ at h
    rwa [inner_smul_right, hXQ_u2, mul_zero] at h

private lemma second_deriv_norm_sq_const {G : Plane → Plane} {r : ℝ}
    (hcG : ContDiffAt ℝ 2 G 0) (hconst : (fun z ↦ ‖G z‖ ^ 2) =ᶠ[𝓝 (0 : Plane)] fun _ ↦ r ^ 2)
    (v w : Plane) :
    ⟪G 0, fderiv ℝ (fderiv ℝ G) 0 v w⟫ = -⟪fderiv ℝ G 0 v, fderiv ℝ G 0 w⟫ := by
  have hG_ev : ∀ᶠ z in 𝓝 (0 : Plane), ContDiffAt ℝ 2 G z := hcG.eventually (by simp)
  have h0_ev : ∀ᶠ z in 𝓝 (0 : Plane), fderiv ℝ (fun y ↦ ‖G y‖ ^ 2) z = 0 := by
    filter_upwards [eventually_eventuallyEq_nhds.mpr hconst] with z hz
    rw [hz.fderiv_eq]; simp
  have hinner_ev : (fun z ↦ ⟪G z, fderiv ℝ G z w⟫) =ᶠ[𝓝 (0 : Plane)] fun _ ↦ 0 := by
    filter_upwards [hG_ev, h0_ev] with z hz h0
    have hdG : HasFDerivAt G (fderiv ℝ G z) z := (hz.differentiableAt (by norm_num)).hasFDerivAt
    rw [hdG.norm_sq.fderiv] at h0
    have hw := DFunLike.congr_fun h0 w
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply,
      nsmul_eq_mul] at hw
    exact (mul_eq_zero.mp hw).resolve_left two_ne_zero
  have hdG0 : HasFDerivAt G (fderiv ℝ G 0) 0 := (hcG.differentiableAt (by norm_num)).hasFDerivAt
  have hdG'0 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) 0) 0 :=
    ((hcG.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hdin : HasFDerivAt (fun z ↦ ⟪G z, fderiv ℝ G z w⟫)
      (fderivInnerCLM ℝ (G 0, fderiv ℝ G 0 w) ∘SL
        (fderiv ℝ G 0).prod ((ContinuousLinearMap.apply ℝ Plane w) ∘SL fderiv ℝ (fderiv ℝ G) 0))
      0 :=
    hdG0.inner ℝ ((ContinuousLinearMap.apply ℝ Plane w).hasFDerivAt.comp 0 hdG'0)
  have hz0 : fderiv ℝ (fun z ↦ ⟪G z, fderiv ℝ G z w⟫) 0 = 0 := by
    rw [hinner_ev.fderiv_eq]; simp
  rw [hdin.fderiv] at hz0
  have hv := DFunLike.congr_fun hz0 v
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.apply_apply, zero_apply] at hv
  linarith

private lemma fderiv_fderiv_sub {f g : Plane → Plane}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    fderiv ℝ (fderiv ℝ (fun z ↦ f z - g z)) 0 =
      fderiv ℝ (fderiv ℝ f) 0 - fderiv ℝ (fderiv ℝ g) 0 := by
  have hf_ev : ∀ᶠ z in 𝓝 (0 : Plane), DifferentiableAt ℝ f z :=
    ((hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono fun z hz ↦
      hz.differentiableAt (by norm_num)
  have hg_ev : ∀ᶠ z in 𝓝 (0 : Plane), DifferentiableAt ℝ g z :=
    ((hg.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono fun z hz ↦
      hz.differentiableAt (by norm_num)
  have hev : fderiv ℝ (fun z ↦ f z - g z) =ᶠ[𝓝 (0 : Plane)]
      fun z ↦ fderiv ℝ f z - fderiv ℝ g z := by
    filter_upwards [hf_ev, hg_ev] with z hzf hzg
    exact (hzf.hasFDerivAt.fun_sub hzg.hasFDerivAt).fderiv
  have hdf' := ((hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ ∞)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hdg' := ((hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ ∞)).differentiableAt
    (by norm_num)).hasFDerivAt
  exact ((hdf'.fun_sub hdg').congr_of_eventuallyEq hev).fderiv

private lemma fderiv_circleArc_coord (A u : Plane) {a : ℝ} (ha : 0 < a) (L : Plane →L[ℝ] ℝ) :
    fderiv ℝ (fun z ↦ circleArcPoint A u a (L z)) 0 = L.smulRight (EuclideanGeometry.rot90 u) ∧
    fderiv ℝ (fderiv ℝ (fun z ↦ circleArcPoint A u a (L z))) 0 =
      (smulRightCLM L).comp (L.smulRight (-(a⁻¹) • u)) := by
  have hL0 : L 0 = 0 := L.map_zero
  have h1 : fderiv ℝ (fun z ↦ circleArcPoint A u a (L z)) 0 =
      L.smulRight (EuclideanGeometry.rot90 u) := by
    have hd : HasDerivAt (circleArcPoint A u a) (EuclideanGeometry.rot90 u) (L 0) := by
      rw [hL0]
      simpa using hasDerivAt_circleArcPoint A u (by simpa using ha : |(0 : ℝ)| < a)
    exact (hasDerivAt_comp_clm L hd).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fun z ↦ circleArcPoint A u a (L z))) 0 =
      (smulRightCLM L).comp (L.smulRight (-(a⁻¹) • u)) := by
    have hnhds : {z : Plane | |L z| < a} ∈ 𝓝 (0 : Plane) :=
      IsOpen.mem_nhds (isOpen_lt L.continuous.abs continuous_const) (by simpa [hL0] using ha)
    have hev : fderiv ℝ (fun z ↦ circleArcPoint A u a (L z)) =ᶠ[𝓝 (0 : Plane)]
        fun z ↦ smulRightCLM L (deriv (circleArcPoint A u a) (L z)) := by
      filter_upwards [hnhds] with z hz
      have h := hasDerivAt_circleArcPoint A u hz
      exact (hasDerivAt_comp_clm L (h.deriv ▸ h)).fderiv
    have hd0 : HasFDerivAt (fun z ↦ deriv (circleArcPoint A u a) (L z))
        (L.smulRight (-(a⁻¹) • u)) 0 := by
      have hd := hasDerivAt_deriv_circleArcPoint_zero A u ha
      rw [← hL0] at hd
      exact hasDerivAt_comp_clm L hd
    exact (((smulRightCLM L).hasFDerivAt.comp 0 hd0).congr_of_eventuallyEq hev).fderiv
  exact ⟨h1, h2⟩

theorem fderiv_fderiv_cornerProj_zero (A B u₁ u₂ : Plane) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 < a₂) (hb₂ : 0 ≤ b₂)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (σ₁₂ flip : Bool)
    (hlo : |b₁ - b₂| < dist (A + a₁ • u₁) (B + a₂ • u₂))
    (hhi : dist (A + a₁ • u₁) (B + a₂ • u₂) < b₁ + b₂)
    (hcr₁ : EuclideanGeometry.planarCross
      (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip 0 - A) (a₁ • u₁) = 0)
    (hcr₂ : EuclideanGeometry.planarCross
      (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip 0 - B) (a₂ • u₂) = 0)
    (v w : Plane) :
    let X₀ := cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip 0
    let P₀ := A + a₁ • u₁
    let Q₀ := B + a₂ • u₂
    ⟪X₀ - P₀, fderiv ℝ (fderiv ℝ (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip)) 0 v w⟫ =
        -(v 0 * w 0) * (1 + a₁⁻¹ * ⟪X₀ - P₀, u₁⟫) ∧
      ⟪X₀ - Q₀, fderiv ℝ (fderiv ℝ (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip)) 0 v w⟫ =
        -(v 1 * w 1) * (1 + a₂⁻¹ * ⟪X₀ - Q₀, u₂⟫) := by
  intro X₀ P₀ Q₀
  set L₀ : Plane →L[ℝ] ℝ := proj0CLM.comp (orientReflectCLM flip)
  set L₁ : Plane →L[ℝ] ℝ := proj1CLM.comp (orientReflectCLM flip)
  set Xfun := cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip
  set Pfun := cornerP A u₁ a₁ flip
  set Qfun := cornerQ B u₂ a₂ flip
  have hP₀ : cornerP A u₁ a₁ flip 0 = P₀ := cornerP_zero ha₁.le flip
  have hQ₀ : cornerQ B u₂ a₂ flip 0 = Q₀ := cornerQ_zero ha₂.le flip
  have hlo' : |b₁ - b₂| < dist (Pfun 0) (Qfun 0) := by simpa [Pfun, Qfun, hP₀, hQ₀] using hlo
  have hhi' : dist (Pfun 0) (Qfun 0) < b₁ + b₂ := by simpa [Pfun, Qfun, hP₀, hQ₀] using hhi
  obtain ⟨hcP, hcQ, hcX, hPsq, hQsq⟩ := cornerProj_setup A B u₁ u₂ hb₁ hb₂ σ₁₂ flip
    (by simpa using ha₁) (by simpa using ha₂) hlo' hhi'
  have hfX0 := fderiv_cornerProj_zero A B u₁ u₂ ha₁ hb₁ ha₂ hb₂ σ₁₂ flip hlo hhi hcr₁ hcr₂
  have hPfun_eq : Pfun = fun z ↦ circleArcPoint A u₁ a₁ (L₀ z) :=
    funext fun z ↦ by simp [Pfun, cornerP_def, L₀]
  have hQfun_eq : Qfun = fun z ↦ circleArcPoint B u₂ a₂ (L₁ z) :=
    funext fun z ↦ by simp [Qfun, cornerQ_def, L₁]
  obtain ⟨hP_f1, hP_f2⟩ := fderiv_circleArc_coord A u₁ ha₁ L₀
  obtain ⟨hQ_f1, hQ_f2⟩ := fderiv_circleArc_coord B u₂ ha₂ L₁
  rw [← hPfun_eq] at hP_f1 hP_f2
  rw [← hQfun_eq] at hQ_f1 hQ_f2
  have hsd1 := second_deriv_norm_sq_const ((hcX.sub hcP).of_le (by norm_num)) hPsq v w
  have hsd2 := second_deriv_norm_sq_const ((hcX.sub hcQ).of_le (by norm_num)) hQsq v w
  have hf1_P : fderiv ℝ (fun z ↦ Xfun z - Pfun z) 0 = -(fderiv ℝ Pfun 0) := by
    rw [((hcX.differentiableAt (by norm_num)).hasFDerivAt.fun_sub
      (hcP.differentiableAt (by norm_num)).hasFDerivAt).fderiv, hfX0, zero_sub]
  have hf1_Q : fderiv ℝ (fun z ↦ Xfun z - Qfun z) 0 = -(fderiv ℝ Qfun 0) := by
    rw [((hcX.differentiableAt (by norm_num)).hasFDerivAt.fun_sub
      (hcQ.differentiableAt (by norm_num)).hasFDerivAt).fderiv, hfX0, zero_sub]
  have hL0_val : ∀ z : Plane, L₀ z = z 0 := fun z ↦ by simp [L₀]
  have hL1_val : ∀ z : Plane, L₁ z = signBool flip * z 1 := fun z ↦ by simp [L₁]
  refine ⟨?_, ?_⟩
  · rw [fderiv_fderiv_sub hcX hcP, hf1_P, hP₀] at hsd1
    simp only [sub_apply, neg_apply, inner_neg_left, inner_neg_right, neg_neg,
      inner_sub_right] at hsd1
    rw [hP_f1, hP_f2] at hsd1
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      smulRightCLM_apply, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      EuclideanGeometry.norm_rot90, hu₁, one_pow, mul_one, hL0_val, conj_trivial] at hsd1
    change ⟪X₀ - P₀, fderiv ℝ (fderiv ℝ Xfun) 0 v w⟫ -
        w 0 * (v 0 * (-a₁⁻¹ * ⟪X₀ - P₀, u₁⟫)) = -(w 0 * v 0) at hsd1
    linarith
  · rw [fderiv_fderiv_sub hcX hcQ, hf1_Q, hQ₀] at hsd2
    simp only [sub_apply, neg_apply, inner_neg_left, inner_neg_right, neg_neg,
      inner_sub_right] at hsd2
    rw [hQ_f1, hQ_f2] at hsd2
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      smulRightCLM_apply, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      EuclideanGeometry.norm_rot90, hu₂, one_pow, mul_one, hL1_val, conj_trivial] at hsd2
    have hsb := signBool_sq flip
    change ⟪X₀ - Q₀, fderiv ℝ (fderiv ℝ Xfun) 0 v w⟫ -
        (signBool flip * w 1) * ((signBool flip * v 1) * (-a₂⁻¹ * ⟪X₀ - Q₀, u₂⟫)) =
      -((signBool flip * w 1) * (signBool flip * v 1)) at hsd2
    linear_combination hsd2 - (w 1 * v 1 * (1 + a₂⁻¹ * ⟪X₀ - Q₀, u₂⟫)) * hsb

end FoldAndCornerDerivatives

end Papers.arxiv_2301_09314
