module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Lee, Yun-Feng Lo, Jen-Ming Wu,
   Min-Hsiu Hsieh, "Characterizing First Arrival Position Channels: Noise Distribution and
   Capacity Analysis", arXiv:2306.08353 (v1), https://arxiv.org/abs/2306.08353. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_08353.DiffusionGenerator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# 3D Exterior Spherical Receiver Green and Poisson Kernels (`arXiv:2306.08353v1`, Appendix D)

This module formalizes the zero-drift 3D exterior spherical receiver analysis from Appendix D
(`Appendix0.tex`, lines 319–364) of Lee, Lo, Wu, and Hsieh (`arXiv:2306.08353v1`) under standard
Lean axioms:

- Spherical cosine angle `sphericalCosAngle` and unit-sphere parameterization `sphericalUnitVec`,
- Kelvin-image exterior Laplace Green kernel `exteriorSphereGreen3D`, Dirichlet boundary vanishing
  `exteriorSphereGreen3D_eq_zero_on_sphere`, and outward-normal derivative identity
  `abs_greenNormalDeriv_exteriorSphereGreen3D` yielding `exteriorSpherePoissonKernel`,
- Harmonicity `harmonicAt_exteriorSpherePoissonKernel` and vanishing Laplacian
  `laplacian_exteriorSpherePoissonKernel_eq_zero` in the exterior domain `{x | R < ‖x‖}`,
- Spherical-coordinate exterior Poisson integral `exteriorSphereLaplaceSol`, surface-element
  connection `exteriorSphereLaplaceSol_eq_poissonKernel_integral`, and exact total hitting mass
  `exteriorSphereLaplaceSol_const_one` (`R / r` for `0 < R < r`).

## Main declarations

- `Papers.«arxiv-2306.08353».sphericalCosAngle`, `Papers.«arxiv-2306.08353».sphericalUnitVec`
- `Papers.«arxiv-2306.08353».exteriorSphereGreen3D`,
  `Papers.«arxiv-2306.08353».exteriorSphereGreen3D_eq_zero_on_sphere`,
  `Papers.«arxiv-2306.08353».abs_greenNormalDeriv_exteriorSphereGreen3D`
- `Papers.«arxiv-2306.08353».exteriorSpherePoissonKernel`,
  `Papers.«arxiv-2306.08353».harmonicAt_exteriorSpherePoissonKernel`,
  `Papers.«arxiv-2306.08353».laplacian_exteriorSpherePoissonKernel_eq_zero`
- `Papers.«arxiv-2306.08353».exteriorSphereLaplaceSol`,
  `Papers.«arxiv-2306.08353».exteriorSphereLaplaceSol_eq_poissonKernel_integral`,
  `Papers.«arxiv-2306.08353».exteriorSphereLaplaceSol_const_one`,
  `Papers.«arxiv-2306.08353».exteriorSphereLaplaceSol_one_two_ne_one`,
  `Papers.«arxiv-2306.08353».exteriorSphereConditionalAngularDensity`,
  `Papers.«arxiv-2306.08353».integral_exteriorSphereConditionalAngularDensity_eq_one`

## Source correspondence

- `Appendix0.tex`, lines 319–364 (`\label{eq:43}` and line 354): zero-drift 3D spherical receiver
  Laplace BVP, exterior Poisson integral formula, normal-derivative kernel identification, and
  normalized conditional angular density.

## Formalization notes

- `Appendix0.tex`, lines 361–362 identify the exterior Poisson normal derivative
  `|∂G/∂n_y(x, y)|` directly with a unit-mass probability density via `\label{eq:main}`. Because
  zero-drift 3D Brownian motion in the unbounded exterior `{x ∈ ℝ³ | ‖x‖ > R}` is transient, its
  total hitting mass on `{‖y‖ = R}` from radius `r = ‖x‖ > R` is the sub-unit hitting probability
  `R / r < 1` rather than `1`, proved unconditionally in `exteriorSphereLaplaceSol_const_one` with
  concrete witness `exteriorSphereLaplaceSol_one_two_ne_one` (`R = 1, r = 2`). Conditioning on
  hitting divides by `R / r` (`exteriorSphereConditionalAngularDensity`,
  `integral_exteriorSphereConditionalAngularDensity_eq_one`).
-/

public section
noncomputable section
namespace Papers.arxiv_2306_08353

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti
open scoped RealInnerProductSpace Topology

/-! ### 3D Exterior Spherical Receiver (`Appendix0.tex`, lines 319–364) -/
section SphericalReceiver3D

/-- Spherical cosine angle `cos θ cos θ₀ + sin θ sin θ₀ cos(φ - φ₀)` between directions `(θ, φ)`
and `(θ₀, φ₀)`. -/
def sphericalCosAngle (θ φ θ₀ φ₀ : ℝ) : ℝ :=
  Real.cos θ * Real.cos θ₀ + Real.sin θ * Real.sin θ₀ * Real.cos (φ - φ₀)

theorem sphericalCosAngle_def :
    sphericalCosAngle = fun θ φ θ₀ φ₀ ↦
      Real.cos θ * Real.cos θ₀ + Real.sin θ * Real.sin θ₀ * Real.cos (φ - φ₀) := by rfl

@[simp, grind =] theorem sphericalCosAngle_apply (θ φ θ₀ φ₀ : ℝ) : sphericalCosAngle θ φ θ₀ φ₀ =
    Real.cos θ * Real.cos θ₀ + Real.sin θ * Real.sin θ₀ * Real.cos (φ - φ₀) := by rfl

/-- Unit vector `[sin θ cos φ, sin θ sin φ, cos θ]ᵀ ∈ ℝ³` in spherical coordinates. -/
def sphericalUnitVec (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

theorem sphericalUnitVec_def (θ φ : ℝ) : sphericalUnitVec θ φ =
    WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := by rfl

@[simp, grind =] theorem sphericalUnitVec_apply (θ φ : ℝ) (i : Fin 3) :
    sphericalUnitVec θ φ i =
      ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] i := by rfl

/-- Unit Euclidean norm `‖sphericalUnitVec θ φ‖ = 1` for all spherical angles `(θ, φ)`. -/
@[simp] theorem norm_sphericalUnitVec (θ φ : ℝ) : ‖sphericalUnitVec θ φ‖ = 1 := by
  have hsq : ‖sphericalUnitVec θ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [sphericalUnitVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    change (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2 = 1
    linear_combination Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.sin_sq_add_cos_sq θ
  rw [← sqrt_sq (norm_nonneg _), hsq, sqrt_one]

/-- Inner product identity `⟪sphericalUnitVec θ φ, sphericalUnitVec θ₀ φ₀⟫_ℝ =
sphericalCosAngle θ φ θ₀ φ₀`. -/
@[simp] theorem inner_sphericalUnitVec (θ φ θ₀ φ₀ : ℝ) :
    ⟪sphericalUnitVec θ φ, sphericalUnitVec θ₀ φ₀⟫_ℝ = sphericalCosAngle θ φ θ₀ φ₀ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [sphericalUnitVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial, sphericalCosAngle_apply, Real.cos_sub]
  change (Real.sin θ₀ * Real.cos φ₀) * (Real.sin θ * Real.cos φ) +
      (Real.sin θ₀ * Real.sin φ₀) * (Real.sin θ * Real.sin φ) + Real.cos θ₀ * Real.cos θ = _
  ring

/-- Kelvin-image Green's function for the 3D Laplace equation exterior to `{y ∈ ℝ³ | ‖y‖ = R}`. -/
def exteriorSphereGreen3D (R : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / (4 * π * ‖x - y‖) - (R / ‖x‖) / (4 * π * ‖(R / ‖x‖) ^ 2 • x - y‖)

theorem exteriorSphereGreen3D_def (R : ℝ) :
    exteriorSphereGreen3D R = fun x y ↦
      1 / (4 * π * ‖x - y‖) - (R / ‖x‖) / (4 * π * ‖(R / ‖x‖) ^ 2 • x - y‖) := by rfl

@[simp, grind =] theorem exteriorSphereGreen3D_apply (R : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    exteriorSphereGreen3D R x y =
      1 / (4 * π * ‖x - y‖) - (R / ‖x‖) / (4 * π * ‖(R / ‖x‖) ^ 2 • x - y‖) := by rfl

/-- Exterior 3D spherical Poisson kernel `(‖x‖² - R²) / (4 π R ‖x - y‖³)`. -/
def exteriorSpherePoissonKernel (R : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (‖x‖ ^ 2 - R ^ 2) / (4 * π * R * ‖x - y‖ ^ 3)

theorem exteriorSpherePoissonKernel_def (R : ℝ) :
    exteriorSpherePoissonKernel R = fun x y ↦ (‖x‖ ^ 2 - R ^ 2) / (4 * π * R * ‖x - y‖ ^ 3) := by
  rfl

@[simp, grind =] theorem exteriorSpherePoissonKernel_apply (R : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    exteriorSpherePoissonKernel R x y = (‖x‖ ^ 2 - R ^ 2) / (4 * π * R * ‖x - y‖ ^ 3) := by rfl

/-- Spherical-coordinate Poisson integral for the exterior 3D Laplace boundary value problem on
`{x ∈ ℝ³ | R ≤ ‖x‖}`. -/
def exteriorSphereLaplaceSol (R : ℝ) (g : ℝ → ℝ → ℝ) (r θ φ : ℝ) : ℝ :=
  (R / (4 * π)) * ∫ φ₀ in (0 : ℝ)..(2 * π), ∫ θ₀ in (0 : ℝ)..π,
    g θ₀ φ₀ * ((r ^ 2 - R ^ 2) /
      (r ^ 2 - 2 * r * R * sphericalCosAngle θ φ θ₀ φ₀ + R ^ 2) ^ (3 / 2 : ℝ)) * Real.sin θ₀

theorem exteriorSphereLaplaceSol_def (R : ℝ) (g : ℝ → ℝ → ℝ) :
    exteriorSphereLaplaceSol R g = fun r θ φ ↦ (R / (4 * π)) * ∫ φ₀ in (0 : ℝ)..(2 * π),
      ∫ θ₀ in (0 : ℝ)..π, g θ₀ φ₀ * ((r ^ 2 - R ^ 2) /
        (r ^ 2 - 2 * r * R * sphericalCosAngle θ φ θ₀ φ₀ + R ^ 2) ^ (3 / 2 : ℝ)) *
        Real.sin θ₀ := by rfl

@[simp, grind =] theorem exteriorSphereLaplaceSol_apply (R : ℝ) (g : ℝ → ℝ → ℝ) (r θ φ : ℝ) :
    exteriorSphereLaplaceSol R g r θ φ = (R / (4 * π)) * ∫ φ₀ in (0 : ℝ)..(2 * π),
      ∫ θ₀ in (0 : ℝ)..π, g θ₀ φ₀ * ((r ^ 2 - R ^ 2) /
        (r ^ 2 - 2 * r * R * sphericalCosAngle θ φ θ₀ φ₀ + R ^ 2) ^ (3 / 2 : ℝ)) *
        Real.sin θ₀ := by rfl

private lemma norm_kelvinImage_sub_eq {R : ℝ} (hR : 0 < R) {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : 0 < ‖x‖) (hy : ‖y‖ = R) : ‖(R / ‖x‖) ^ 2 • x - y‖ = (R / ‖x‖) * ‖x - y‖ := by
  have hsq : ‖(R / ‖x‖) ^ 2 • x - y‖ ^ 2 = ((R / ‖x‖) * ‖x - y‖) ^ 2 := by
    conv_lhs => rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inner_smul_left, RCLike.conj_to_real, hy]
    conv_rhs => rw [mul_pow, norm_sub_sq_real, hy]
    field_simp [hx.ne']; ring
  rw [← sqrt_sq (norm_nonneg _), hsq, sqrt_sq (by positivity)]

/-- Dirichlet boundary vanishing of `exteriorSphereGreen3D` on `{y ∈ ℝ³ | ‖y‖ = R}` for
`0 < R < ‖x‖`. -/
theorem exteriorSphereGreen3D_eq_zero_on_sphere {R : ℝ} (hR : 0 < R)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : R < ‖x‖) (hy : ‖y‖ = R) :
    exteriorSphereGreen3D R x y = 0 := by
  have hx0 : 0 < ‖x‖ := hR.trans hx
  rw [exteriorSphereGreen3D_apply, norm_kelvinImage_sub_eq hR hx0 hy]
  have hxy : ‖x - y‖ ≠ 0 := fun h0 ↦ hx.ne (by rw [sub_eq_zero.mp (norm_eq_zero.mp h0), hy])
  field_simp [Real.pi_ne_zero, hR.ne', hx0.ne', hxy]; ring

private lemma hasFDerivAt_inv_norm_sub {a y : EuclideanSpace ℝ (Fin 3)} (hya : y ≠ a) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ 1 / (4 * π * ‖a - z‖))
      ((4 * π * ‖a - y‖ ^ 3)⁻¹ • innerSL ℝ (a - y)) y := by
  have hrpow := ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) (sub_ne_zero.mpr hya)).comp y
    (hasFDerivAt_id y |>.sub_const a)).const_mul (4 * π)⁻¹
  have hfn : (fun z : EuclideanSpace ℝ (Fin 3) ↦
      (4 * π)⁻¹ * ((fun w ↦ ‖w‖ ^ (-1 : ℝ)) ∘ fun z ↦ id z - a) z) =
      fun z ↦ 1 / (4 * π * ‖a - z‖) := by
    ext z; dsimp only [Function.comp_apply, id_eq]; rw [norm_sub_rev, Real.rpow_neg_one]; ring
  rw [hfn] at hrpow; refine hrpow.congr_fderiv ?_; ext v
  simp only [ContinuousLinearMap.comp_id, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    smul_eq_mul, norm_sub_rev y a, show (-1 : ℝ) - 2 = -(3 : ℕ) by norm_num,
    Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
  rw [show ⟪y - a, v⟫_ℝ = -⟪a - y, v⟫_ℝ by rw [← neg_sub a y, inner_neg_left]]; ring

/-- Outward normal derivative of `exteriorSphereGreen3D` along `{y ∈ ℝ³ | ‖y‖ = R}` with respect
to the outward normal `-R⁻¹ • y` of the exterior domain (`0 < R < ‖x‖`). -/
theorem abs_greenNormalDeriv_exteriorSphereGreen3D {R : ℝ} (hR : 0 < R)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : R < ‖x‖) (hy : ‖y‖ = R) :
    |greenNormalDeriv (exteriorSphereGreen3D R) (fun y ↦ -(R⁻¹ • y)) x y| =
      exteriorSpherePoissonKernel R x y := by
  have hx0 : 0 < ‖x‖ := hR.trans hx; let xStar := (R / ‖x‖) ^ 2 • x
  have hyx : y ≠ x := fun h ↦ hx.ne (h ▸ hy).symm
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
  have hxStar_norm : ‖xStar - y‖ = (R / ‖x‖) * ‖x - y‖ := norm_kelvinImage_sub_eq hR hx0 hy
  have hyxStar : y ≠ xStar := fun h ↦
    (mul_pos (div_pos hR hx0) hxy_pos).ne' (hxStar_norm.symm.trans (by rw [h, sub_self, norm_zero]))
  let g₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ 1 / (4 * π * ‖x - z‖)
  let g₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ (R / ‖x‖) * (1 / (4 * π * ‖xStar - z‖))
  have hd : HasFDerivAt (g₁ - g₂) _ y :=
    (hasFDerivAt_inv_norm_sub hyx).sub ((hasFDerivAt_inv_norm_sub hyxStar).const_mul (R / ‖x‖))
  have hfn : exteriorSphereGreen3D R x = g₁ - g₂ := by
    ext z; dsimp [g₁, g₂]; rw [exteriorSphereGreen3D_apply]; ring
  have hG : greenNormalDeriv (exteriorSphereGreen3D R) (fun y ↦ -(R⁻¹ • y)) x y =
      -exteriorSpherePoissonKernel R x y := by
    rw [greenNormalDeriv_apply, hfn, hd.fderiv]
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, innerSL_apply_apply,
      smul_eq_mul, inner_neg_right, inner_smul_right, hxStar_norm]
    rw [inner_sub_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hy, exteriorSpherePoissonKernel_apply]
    field_simp [Real.pi_ne_zero, hR.ne', hx0.ne', hxy_pos.ne']; ring
  have hnum : 0 < ‖x‖ ^ 2 - R ^ 2 :=
    sub_pos.mpr (sq_lt_sq.mpr (by rwa [abs_of_pos hR, abs_of_pos hx0]))
  rw [hG, abs_neg, exteriorSpherePoissonKernel_apply, abs_of_pos (by positivity)]

/-- Harmonicity of `x ↦ exteriorSpherePoissonKernel R x y` at every exterior point `0 < R < ‖x‖`
for boundary point `‖y‖ = R`. -/
theorem harmonicAt_exteriorSpherePoissonKernel {R : ℝ} (hR : 0 < R)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : R < ‖x‖) (hy : ‖y‖ = R) :
    HarmonicAt (fun z ↦ exteriorSpherePoissonKernel R z y) x := by
  have hxy : x ≠ y := fun h ↦ hx.ne (h ▸ hy).symm
  have hw : x + -y ≠ 0 := by rwa [← sub_eq_add_neg, sub_ne_zero]
  have hsum := ((TauCeti.harmonicAt_norm_rpow_two_sub_finrank hw).add
    (TauCeti.harmonicAt_inner_mul_norm_rpow_neg_finrank ((2 : ℝ) • y) hw)).const_smul
    (c := (4 * π * R)⁻¹)
  have heq : (fun z ↦ exteriorSpherePoissonKernel R z y) =ᶠ[𝓝 x] fun z ↦
      (4 * π * R)⁻¹ • (‖z + -y‖ ^ (2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) +
        ⟪(2 : ℝ) • y, z + -y⟫_ℝ *
          ‖z + -y‖ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ))) := by
    filter_upwards [eventually_ne_nhds hxy] with z hz
    have hzy : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, show (2 : ℝ) - 3 = -1 by norm_num,
      ← sub_eq_add_neg, exteriorSpherePoissonKernel_apply, smul_eq_mul, inner_smul_left,
      RCLike.conj_to_real]
    have hnorm : ‖z‖ ^ 2 - R ^ 2 = ‖z - y‖ ^ 2 + 2 * ⟪y, z - y⟫_ℝ := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hy, real_inner_comm]; ring
    rw [hnorm, Real.rpow_neg_one, show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hzy.le,
      Real.rpow_natCast]; field_simp [Real.pi_ne_zero, hR.ne', hzy.ne']
  exact (harmonicAt_congr_nhds heq).mpr (TauCeti.harmonicAt_comp_add_right_iff.mpr hsum)

/-- Vanishing Laplacian `Δ (fun z ↦ exteriorSpherePoissonKernel R z y) x = 0` for `0 < R < ‖x‖`
and `‖y‖ = R`. -/
theorem laplacian_exteriorSpherePoissonKernel_eq_zero {R : ℝ} (hR : 0 < R)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : R < ‖x‖) (hy : ‖y‖ = R) :
    Δ (fun z ↦ exteriorSpherePoissonKernel R z y) x = 0 :=
  (harmonicAt_exteriorSpherePoissonKernel hR hx hy).2.self_of_nhds

/-- Surface-element identity relating `exteriorSphereLaplaceSol` to the spherical integral of
`exteriorSpherePoissonKernel` against `R² sin θ₀ dθ₀ dφ₀`. -/
theorem exteriorSphereLaplaceSol_eq_poissonKernel_integral {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (g : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    exteriorSphereLaplaceSol R g r θ φ = ∫ φ₀ in (0 : ℝ)..(2 * π), ∫ θ₀ in (0 : ℝ)..π,
      g θ₀ φ₀ * exteriorSpherePoissonKernel R (r • sphericalUnitVec θ φ)
        (R • sphericalUnitVec θ₀ φ₀) * (R ^ 2 * Real.sin θ₀) := by
  rw [exteriorSphereLaplaceSol_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun φ₀ _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun θ₀ _ ↦ ?_
  have hnx : ‖r • sphericalUnitVec θ φ‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, norm_sphericalUnitVec, mul_one]
  have hdiff_sq : ‖r • sphericalUnitVec θ φ - R • sphericalUnitVec θ₀ φ₀‖ ^ 2 =
      r ^ 2 - 2 * r * R * sphericalCosAngle θ φ θ₀ φ₀ + R ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hr, abs_of_pos hR, norm_sphericalUnitVec, norm_sphericalUnitVec,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_sphericalUnitVec]; ring
  have hcube : (r ^ 2 - 2 * r * R * sphericalCosAngle θ φ θ₀ φ₀ + R ^ 2) ^ (3 / 2 : ℝ) =
      ‖r • sphericalUnitVec θ φ - R • sphericalUnitVec θ₀ φ₀‖ ^ 3 := by
    rw [← hdiff_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (3 / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [exteriorSpherePoissonKernel_apply, hnx, ← hcube]; field_simp [Real.pi_ne_zero, hR.ne']

private def sphereDenom (r R α : ℝ) (p : ℝ × ℝ) : ℝ :=
  r ^ 2 - 2 * r * R * (Real.cos α * Real.cos p.2 + Real.sin α * Real.sin p.2 * Real.cos p.1) + R ^ 2

private lemma sphereDenom_eq (r R α : ℝ) (p : ℝ × ℝ) :
    sphereDenom r R α p = r ^ 2 - 2 * r * R * sphericalCosAngle α 0 p.2 p.1 + R ^ 2 := by
  rw [sphericalCosAngle_apply, zero_sub, Real.cos_neg]; rfl

private lemma sphereDenom_pos {R r : ℝ} (hR : 0 < R) (hr : R < r) (α : ℝ) (p : ℝ × ℝ) :
    0 < sphereDenom r R α p := by
  rw [sphereDenom_eq]
  have habs : |sphericalCosAngle α 0 p.2 p.1| ≤ 1 := by
    rw [← inner_sphericalUnitVec]; exact (abs_real_inner_le_norm _ _).trans (by simp)
  nlinarith [(abs_le.mp habs).2, mul_pos (hR.trans hr) hR, sq_pos_of_pos (sub_pos.mpr hr)]

private lemma continuous_uncurry_sphereDenom_rpow {R r : ℝ} (hR : 0 < R) (hr : R < r) (q : ℝ) :
    Continuous (fun x : ℝ × (ℝ × ℝ) ↦ (sphereDenom r R x.1 x.2) ^ q) := by
  have hc1 : Continuous (fun x : ℝ × (ℝ × ℝ) ↦ x.1) := continuous_fst
  have hc21 : Continuous (fun x : ℝ × (ℝ × ℝ) ↦ x.2.1) := continuous_fst.comp continuous_snd
  have hc22 : Continuous (fun x : ℝ × (ℝ × ℝ) ↦ x.2.2) := continuous_snd.comp continuous_snd
  have htrig : Continuous (fun x : ℝ × (ℝ × ℝ) ↦
      Real.cos x.1 * Real.cos x.2.2 + Real.sin x.1 * Real.sin x.2.2 * Real.cos x.2.1) :=
    ((Real.continuous_cos.comp hc1).mul (Real.continuous_cos.comp hc22)).add
      (((Real.continuous_sin.comp hc1).mul (Real.continuous_sin.comp hc22)).mul
        (Real.continuous_cos.comp hc21))
  have hc : Continuous (fun x : ℝ × (ℝ × ℝ) ↦ sphereDenom r R x.1 x.2) :=
    (continuous_const.sub (continuous_const.mul htrig)).add continuous_const
  exact hc.rpow_const fun x ↦ Or.inl (sphereDenom_pos hR hr x.1 x.2).ne'

private lemma continuous_sphereDenom_rpow {R r : ℝ} (hR : 0 < R) (hr : R < r) (α q : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ (sphereDenom r R α p) ^ q) := by
  have h := (continuous_uncurry_sphereDenom_rpow hR hr q).comp (Continuous.prodMk_right α)
  exact h

private def sphereBoxMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Ioc (0 : ℝ) π))

private lemma sphereBoxMeasure_eq : sphereBoxMeasure =
    (volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Ioc (0 : ℝ) π)) := rfl

private instance instIsFiniteMeasureSphereBoxMeasure : IsFiniteMeasure sphereBoxMeasure := by
  rw [sphereBoxMeasure_eq]; infer_instance

private lemma integrable_sphereBoxMeasure {K : ℝ × ℝ → ℝ} (hKc : Continuous K) :
    Integrable K sphereBoxMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc
    (s := Icc (0 : ℝ) (2 * π)) (t := Icc (0 : ℝ) π)).exists_bound_of_continuousOn hKc.continuousOn
  refine Integrable.of_bound hKc.aestronglyMeasurable C ?_
  rw [sphereBoxMeasure_eq, Measure.prod_restrict,
    ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
  exact ae_of_all _ fun p hp ↦ hC p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩

private lemma sphereBoxIntegral_eq_iterated {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ p, f p ∂sphereBoxMeasure = ∫ φ₀ in (0 : ℝ)..(2 * π), ∫ θ₀ in (0 : ℝ)..π, f (φ₀, θ₀) := by
  have hfi := integrable_sphereBoxMeasure hf; rw [sphereBoxMeasure_eq] at hfi ⊢
  rw [integral_prod _ hfi, intervalIntegral.integral_of_le (by positivity)]
  exact integral_congr_ae
    (ae_of_all _ fun _ ↦ (intervalIntegral.integral_of_le Real.pi_pos.le).symm)

private def sphereDerivIntegrand (r R α : ℝ) (p : ℝ × ℝ) : ℝ :=
  3 * r * R * (sphereDenom r R α p) ^ (-(5 / 2 : ℝ)) *
    (-Real.sin α * Real.cos p.2 + Real.cos α * Real.sin p.2 * Real.cos p.1) * Real.sin p.2

private lemma integral_sphereDerivIntegrand_eq_zero {R r : ℝ} (hR : 0 < R) (hr : R < r) (α : ℝ) :
    ∫ p, sphereDerivIntegrand r R α p ∂sphereBoxMeasure = 0 := by
  let H : ℝ × ℝ → ℝ := fun p ↦ (sphereDenom r R α p) ^ (-(3 / 2 : ℝ))
  let D5 : ℝ × ℝ → ℝ := fun p ↦ (sphereDenom r R α p) ^ (-(5 / 2 : ℝ))
  let A' : ℝ × ℝ → ℝ := fun p ↦ Real.cos p.2 * Real.cos p.1 * H p + Real.sin p.2 * Real.cos p.1 *
    (3 * r * R * D5 p * (-Real.cos α * Real.sin p.2 + Real.sin α * Real.cos p.2 * Real.cos p.1))
  let B' : ℝ × ℝ → ℝ := fun p ↦ -Real.cos p.2 * Real.cos p.1 * H p - Real.cos p.2 * Real.sin p.1 *
    (3 * r * R * D5 p * (-Real.sin α * Real.sin p.2 * Real.sin p.1))
  have hH : Continuous H := continuous_sphereDenom_rpow hR hr α (-(3 / 2 : ℝ))
  have hD5 : Continuous D5 := continuous_sphereDenom_rpow hR hr α (-(5 / 2 : ℝ))
  have hc1 : Continuous (Real.cos ∘ Prod.fst : ℝ × ℝ → ℝ) := Real.continuous_cos.comp continuous_fst
  have hs1 : Continuous (Real.sin ∘ Prod.fst : ℝ × ℝ → ℝ) := Real.continuous_sin.comp continuous_fst
  have hc2 : Continuous (Real.cos ∘ Prod.snd : ℝ × ℝ → ℝ) := Real.continuous_cos.comp continuous_snd
  have hs2 : Continuous (Real.sin ∘ Prod.snd : ℝ × ℝ → ℝ) := Real.continuous_sin.comp continuous_snd
  have hAc : Continuous A' :=
    ((hc2.mul hc1).mul hH).add ((hs2.mul hc1).mul ((continuous_const.mul hD5).mul
      ((continuous_const.mul hs2).add ((continuous_const.mul hc2).mul hc1))))
  have hBc : Continuous B' :=
    ((hc2.neg.mul hc1).mul hH).sub ((hc2.mul hs1).mul ((continuous_const.mul hD5).mul
      ((continuous_const.mul hs2).mul hs1)))
  have hdiv : sphereDerivIntegrand r R α = fun p ↦ -(A' p + B' p) := by
    ext p; change 3 * r * R * D5 p * _ * _ = _; dsimp only [A', B']
    linear_combination
      3 * r * R * D5 p * Real.sin α * Real.sin p.2 * Real.cos p.2 * Real.cos_sq_add_sin_sq p.1
  have hintA : ∫ p, A' p ∂sphereBoxMeasure = 0 := by
    have hAc_i := integrable_sphereBoxMeasure hAc; rw [sphereBoxMeasure_eq] at hAc_i ⊢
    rw [integral_prod A' hAc_i]; refine integral_eq_zero_of_ae (ae_of_all _ fun φ₀ ↦ ?_)
    dsimp only [Pi.zero_apply]; rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    let A₀ : ℝ → ℝ := fun t ↦ Real.sin t * Real.cos φ₀ * H (φ₀, t)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := A₀) (f' := fun t ↦ A' (φ₀, t))
      (fun t _ ↦ by
        have h1 := ((Real.hasDerivAt_cos t).const_mul (Real.cos α)).add
          (((Real.hasDerivAt_sin t).const_mul (Real.sin α)).mul_const (Real.cos φ₀))
        have hdD : HasDerivAt (fun s ↦ sphereDenom r R α (φ₀, s)) (-2 * r * R *
            (-Real.cos α * Real.sin t + Real.sin α * Real.cos t * Real.cos φ₀)) t := by
          simpa [sphereDenom, sub_eq_add_neg, mul_assoc] using
            ((h1.const_mul (-2 * r * R)).const_add (r ^ 2)).add_const (R ^ 2)
        exact (((Real.hasDerivAt_sin t).mul_const (Real.cos φ₀)).mul
          (hdD.rpow_const (Or.inl (sphereDenom_pos hR hr α (φ₀, t)).ne'))).congr_deriv
          (by dsimp [A', H, D5]; rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num]; ring))
      ((hAc.comp (Continuous.prodMk_right φ₀)).intervalIntegrable 0 π)
    rw [hftc]; simp [A₀]
  have hintB : ∫ p, B' p ∂sphereBoxMeasure = 0 := by
    have hBc_i := integrable_sphereBoxMeasure hBc; rw [sphereBoxMeasure_eq] at hBc_i ⊢
    rw [integral_prod_symm B' hBc_i]; refine integral_eq_zero_of_ae (ae_of_all _ fun θ₀ ↦ ?_)
    dsimp only [Pi.zero_apply]; rw [← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2 * π)]
    let B₀ : ℝ → ℝ := fun u ↦ -Real.cos θ₀ * Real.sin u * H (u, θ₀)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := B₀) (f' := fun u ↦ B' (u, θ₀))
      (fun u _ ↦ by
        have h2 := ((Real.hasDerivAt_cos u).const_mul
          (Real.sin α * Real.sin θ₀)).const_add (Real.cos α * Real.cos θ₀)
        have hdD : HasDerivAt (fun s ↦ sphereDenom r R α (s, θ₀))
            (-2 * r * R * (-Real.sin α * Real.sin θ₀ * Real.sin u)) u := by
          simpa [sphereDenom, sub_eq_add_neg, mul_assoc] using
            ((h2.const_mul (-2 * r * R)).const_add (r ^ 2)).add_const (R ^ 2)
        exact (((Real.hasDerivAt_sin u).const_mul (-Real.cos θ₀)).mul
          (hdD.rpow_const (Or.inl (sphereDenom_pos hR hr α (u, θ₀)).ne'))).congr_deriv
          (by dsimp [B', H, D5]; rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num]; ring))
      ((hBc.comp (Continuous.prodMk_left θ₀)).intervalIntegrable 0 (2 * π))
    rw [hftc]; simp [B₀]
  simp only [hdiv, integral_neg,
    integral_add (integrable_sphereBoxMeasure hAc) (integrable_sphereBoxMeasure hBc),
    hintA, hintB, add_zero, neg_zero]

private lemma sphereBoxIntegral_const_theta {R r : ℝ} (hR : 0 < R) (hr : R < r) (θ : ℝ) :
    (∫ p, (sphereDenom r R θ p) ^ (-(3 / 2 : ℝ)) * Real.sin p.2 ∂sphereBoxMeasure) =
      ∫ p, (sphereDenom r R 0 p) ^ (-(3 / 2 : ℝ)) * Real.sin p.2 ∂sphereBoxMeasure := by
  let F : ℝ → ℝ × ℝ → ℝ := fun α p ↦ (sphereDenom r R α p) ^ (-(3 / 2 : ℝ)) * Real.sin p.2
  have hFc (α : ℝ) : Continuous (F α) :=
    (continuous_sphereDenom_rpow hR hr α (-(3 / 2 : ℝ))).mul
      (Real.continuous_sin.comp continuous_snd)
  have hF'c : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ sphereDerivIntegrand r R q.1 q.2) := by
    have hc1 : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ q.1) := continuous_fst
    have hc21 : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) := continuous_fst.comp continuous_snd
    have hc22 : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) := continuous_snd.comp continuous_snd
    have htrig : Continuous (fun q : ℝ × (ℝ × ℝ) ↦
        -Real.sin q.1 * Real.cos q.2.2 + Real.cos q.1 * Real.sin q.2.2 * Real.cos q.2.1) :=
      ((Real.continuous_sin.comp hc1).neg.mul (Real.continuous_cos.comp hc22)).add
        (((Real.continuous_cos.comp hc1).mul (Real.continuous_sin.comp hc22)).mul
          (Real.continuous_cos.comp hc21))
    exact ((continuous_const.mul (continuous_uncurry_sphereDenom_rpow hR hr (-(5 / 2 : ℝ)))).mul
      htrig).mul (Real.continuous_sin.comp hc22)
  have hF'α (α : ℝ) : Continuous (sphereDerivIntegrand r R α) := by
    have h := hF'c.comp (Continuous.prodMk_right α)
    exact h
  have hdJ (α : ℝ) : HasDerivAt (fun β ↦ ∫ p, F β p ∂sphereBoxMeasure) 0 α := by
    obtain ⟨Bnd, hBnd⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      (s := Icc (α - 1) (α + 1))
      (t := Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) π)).exists_bound_of_continuousOn hF'c.continuousOn
    have hae : ∀ᵐ p ∂sphereBoxMeasure, ∀ β ∈ Ioo (α - 1) (α + 1),
        ‖sphereDerivIntegrand r R β p‖ ≤ Bnd := by
      rw [sphereBoxMeasure_eq, Measure.prod_restrict,
        ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
      exact ae_of_all _ fun p hp β hβ ↦
        hBnd (β, p) ⟨Ioo_subset_Icc_self hβ, Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
    have hd_pt (p : ℝ × ℝ) (β : ℝ) : HasDerivAt (fun γ ↦ F γ p)
        (sphereDerivIntegrand r R β p) β := by
      have hκ : HasDerivAt
          (fun γ ↦ Real.cos γ * Real.cos p.2 + Real.sin γ * Real.sin p.2 * Real.cos p.1)
          (-Real.sin β * Real.cos p.2 + Real.cos β * Real.sin p.2 * Real.cos p.1) β :=
        (((Real.hasDerivAt_cos β).mul_const (Real.cos p.2)).add
          ((Real.hasDerivAt_sin β).mul_const (Real.sin p.2 * Real.cos p.1))).congr_of_eventuallyEq
          (Eventually.of_forall fun γ ↦ by dsimp; ring) |>.congr_deriv (by ring)
      have hD_der : HasDerivAt (fun γ ↦ sphereDenom r R γ p) (-2 * r * R *
          (-Real.sin β * Real.cos p.2 + Real.cos β * Real.sin p.2 * Real.cos p.1)) β := by
        simpa [sphereDenom, sub_eq_add_neg, mul_assoc] using
          ((hκ.const_mul (-2 * r * R)).const_add (r ^ 2)).add_const (R ^ 2)
      exact ((hD_der.rpow_const (Or.inl (sphereDenom_pos hR hr β p).ne')).mul_const
        (Real.sin p.2)).congr_deriv
        (by dsimp [sphereDerivIntegrand]; rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num]; ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
      (F' := sphereDerivIntegrand r R) (x₀ := α) (s := Ioo (α - 1) (α + 1))
      (bound := fun _ ↦ Bnd) (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun β ↦ (hFc β).aestronglyMeasurable)
      (integrable_sphereBoxMeasure (hFc α)) (hF'α α).aestronglyMeasurable hae
      (integrable_const Bnd) (ae_of_all _ fun p β _ ↦ hd_pt p β)).2.congr_deriv
      (integral_sphereDerivIntegrand_eq_zero hR hr α)
  exact is_const_of_deriv_eq_zero (fun α ↦ (hdJ α).differentiableAt) (fun α ↦ (hdJ α).deriv) θ 0

/-- Exact total hitting mass `exteriorSphereLaplaceSol R (fun _ _ ↦ 1) r θ φ = R / r` for any
exterior radius `0 < R < r` and spherical angles `(θ, φ)`. -/
theorem exteriorSphereLaplaceSol_const_one {R r : ℝ} (hR : 0 < R) (hr : R < r) (θ φ : ℝ) :
    exteriorSphereLaplaceSol R (fun _ _ ↦ 1) r θ φ = R / r := by
  have hr0 : 0 < r := hR.trans hr; have hsub : 0 < r - R := sub_pos.mpr hr
  have hadd : 0 < r + R := by linarith
  have hphi : exteriorSphereLaplaceSol R (fun _ _ ↦ 1) r θ φ =
      exteriorSphereLaplaceSol R (fun _ _ ↦ 1) r θ 0 := by
    let G : ℝ → ℝ := fun u ↦ ∫ θ₀ in (0 : ℝ)..π, ((r ^ 2 - R ^ 2) /
      (r ^ 2 - 2 * r * R * (Real.cos θ * Real.cos θ₀ + Real.sin θ * Real.sin θ₀ * Real.cos u) +
        R ^ 2) ^ (3 / 2 : ℝ)) * Real.sin θ₀
    have hG_per : Function.Periodic G (2 * π) := fun u ↦ by dsimp [G]; simp_rw [Real.cos_add_two_pi]
    have hrew (ψ : ℝ) : exteriorSphereLaplaceSol R (fun _ _ ↦ 1) r θ ψ =
        (R / (4 * π)) * ∫ φ₀ in (0 : ℝ)..(2 * π), G (φ₀ - ψ) := by
      rw [exteriorSphereLaplaceSol_apply]; congr 1
      refine intervalIntegral.integral_congr fun φ₀ _ ↦
        intervalIntegral.integral_congr fun θ₀ _ ↦ ?_
      rw [sphericalCosAngle_apply, one_mul, ← Real.cos_neg (ψ - φ₀), neg_sub]
    rw [hrew φ, hrew 0, intervalIntegral.integral_comp_sub_right G φ,
      intervalIntegral.integral_comp_sub_right G 0]
    simpa [sub_eq_add_neg, add_comm] using
      congrArg ((R / (4 * π)) * ·) (hG_per.intervalIntegral_add_eq (-φ) 0)
  have hFc (α : ℝ) :
      Continuous (fun p : ℝ × ℝ ↦ (sphereDenom r R α p) ^ (-(3 / 2 : ℝ)) * Real.sin p.2) :=
    (continuous_sphereDenom_rpow hR hr α (-(3 / 2 : ℝ))).mul
      (Real.continuous_sin.comp continuous_snd)
  have hsol (α : ℝ) : exteriorSphereLaplaceSol R (fun _ _ ↦ 1) r α 0 = (R / (4 * π)) *
      (r ^ 2 - R ^ 2) * ∫ p, (sphereDenom r R α p) ^ (-(3 / 2 : ℝ)) * Real.sin p.2
        ∂sphereBoxMeasure := by
    rw [exteriorSphereLaplaceSol_apply, sphereBoxIntegral_eq_iterated (hFc α),
      mul_assoc (R / (4 * π))]; apply congrArg ((R / (4 * π)) * ·)
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun φ₀ _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun θ₀ _ ↦ ?_
    rw [Real.rpow_neg (sphereDenom_pos hR hr α (φ₀, θ₀)).le, sphereDenom_eq]; dsimp only; ring
  rw [hphi, hsol θ, sphereBoxIntegral_const_theta hR hr θ, sphereBoxIntegral_eq_iterated (hFc 0)]
  have hinner (φ₀ : ℝ) : ∫ θ₀ in (0 : ℝ)..π,
      (sphereDenom r R 0 (φ₀, θ₀)) ^ (-(3 / 2 : ℝ)) * Real.sin θ₀ = 2 / (r * (r ^ 2 - R ^ 2)) := by
    let Φ : ℝ → ℝ :=
      fun t ↦ -(r * R)⁻¹ * (r ^ 2 - 2 * r * R * Real.cos t + R ^ 2) ^ (-(1 / 2 : ℝ))
    have hq_pos (t : ℝ) : 0 < r ^ 2 - 2 * r * R * Real.cos t + R ^ 2 := by
      simpa [sphereDenom] using sphereDenom_pos hR hr 0 (φ₀, t)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Φ)
      (f' := fun t ↦ (sphereDenom r R 0 (φ₀, t)) ^ (-(3 / 2 : ℝ)) * Real.sin t) (fun t _ ↦ by
        have hd1 : HasDerivAt (fun s ↦ r ^ 2 - 2 * r * R * Real.cos s + R ^ 2)
            (2 * r * R * Real.sin t) t := by
          simpa [sub_eq_add_neg, mul_assoc] using
            (((Real.hasDerivAt_cos t).const_mul (-2 * r * R)).const_add (r ^ 2)).add_const (R ^ 2)
        refine ((hd1.rpow_const (Or.inl (hq_pos t).ne')).const_mul (-(r * R)⁻¹)).congr_deriv ?_
        dsimp [sphereDenom]; rw [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, zero_mul,
          add_zero, show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num]; field_simp [hr0.ne', hR.ne'])
      (((hFc 0).comp (Continuous.prodMk_right φ₀)).intervalIntegrable 0 π)
    rw [hftc]; dsimp only [Φ]
    rw [Real.cos_pi, Real.cos_zero, show r ^ 2 - 2 * r * R * (-1) + R ^ 2 = (r + R) ^ 2 by ring,
      show r ^ 2 - 2 * r * R * 1 + R ^ 2 = (r - R) ^ 2 by ring,
      ← Real.rpow_natCast (r + R) 2, ← Real.rpow_mul hadd.le,
      ← Real.rpow_natCast (r - R) 2, ← Real.rpow_mul hsub.le,
      show ((2 : ℕ) : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    have hdiff_ne : r ^ 2 - R ^ 2 ≠ 0 := by nlinarith
    field_simp [hr0.ne', hR.ne', hadd.ne', hsub.ne', hdiff_ne]; ring
  rw [intervalIntegral.integral_congr fun φ₀ _ ↦ hinner φ₀,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hdiff_ne : r ^ 2 - R ^ 2 ≠ 0 := by nlinarith
  field_simp [Real.pi_ne_zero, hr0.ne', hdiff_ne]; ring

/-- Concrete witness `exteriorSphereLaplaceSol 1 (fun _ _ ↦ 1) 2 0 0 ≠ 1` of sub-unit exterior
hitting mass for sphere radius `R = 1` and initial radius `r = 2`. -/
theorem exteriorSphereLaplaceSol_one_two_ne_one :
    exteriorSphereLaplaceSol 1 (fun _ _ ↦ 1) 2 0 0 ≠ 1 := by
  rw [exteriorSphereLaplaceSol_const_one zero_lt_one one_lt_two]; norm_num

/-- Normalized conditional angular hitting density on `[0, π] × [0, 2π]` for zero-drift 3D Brownian
motion starting at radius `r > R > 0` conditioned on hitting `{‖y‖ = R}` (dividing the unnormalized
Poisson angular kernel by the hitting probability `R / r`). -/
def exteriorSphereConditionalAngularDensity (R r θ φ θ₀ φ₀ : ℝ) : ℝ :=
  (r / (4 * π)) * ((r ^ 2 - R ^ 2) /
    (r ^ 2 - 2 * r * R * sphericalCosAngle θ φ θ₀ φ₀ + R ^ 2) ^ (3 / 2 : ℝ)) * Real.sin θ₀

theorem exteriorSphereConditionalAngularDensity_def (R r θ φ θ₀ φ₀ : ℝ) :
    exteriorSphereConditionalAngularDensity R r θ φ θ₀ φ₀ =
      (r / (4 * π)) * ((r ^ 2 - R ^ 2) /
        (r ^ 2 - 2 * r * R * sphericalCosAngle θ φ θ₀ φ₀ + R ^ 2) ^ (3 / 2 : ℝ)) *
        Real.sin θ₀ := by rfl

/-- Nonnegativity of `exteriorSphereConditionalAngularDensity` for `0 < R < r` and
`θ₀ ∈ Icc 0 π`. -/
theorem exteriorSphereConditionalAngularDensity_nonneg {R r : ℝ} (hR : 0 < R) (hr : R < r)
    (θ φ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc 0 π) (φ₀ : ℝ) :
    0 ≤ exteriorSphereConditionalAngularDensity R r θ φ θ₀ φ₀ := by
  have hr0 : 0 < r := hR.trans hr
  have hr2 : 0 < r ^ 2 - R ^ 2 := by nlinarith
  have hden : 0 < r ^ 2 - 2 * r * R * sphericalCosAngle θ φ θ₀ φ₀ + R ^ 2 := by
    have hcos : sphericalCosAngle θ φ θ₀ φ₀ ≤ 1 := by
      rw [← inner_sphericalUnitVec]
      exact (real_inner_le_norm _ _).trans_eq (by simp)
    have hmul : 2 * r * R * sphericalCosAngle θ φ θ₀ φ₀ ≤ 2 * r * R := by
      nlinarith [mul_pos hr0 hR, hcos]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr), hmul]
  have hsin : 0 ≤ Real.sin θ₀ := Real.sin_nonneg_of_mem_Icc hθ₀
  rw [exteriorSphereConditionalAngularDensity_def]
  positivity

/-- Unit total mass of `exteriorSphereConditionalAngularDensity` over `(φ₀, θ₀) ∈ [0, 2π] × [0, π]`
for `0 < R < r`. -/
theorem integral_exteriorSphereConditionalAngularDensity_eq_one {R r : ℝ} (hR : 0 < R)
    (hr : R < r) (θ φ : ℝ) :
    (∫ φ₀ in (0 : ℝ)..(2 * π), ∫ θ₀ in (0 : ℝ)..π,
      exteriorSphereConditionalAngularDensity R r θ φ θ₀ φ₀) = 1 := by
  have hr0 : 0 < r := hR.trans hr
  have hrel : (∫ φ₀ in (0 : ℝ)..(2 * π), ∫ θ₀ in (0 : ℝ)..π,
        exteriorSphereConditionalAngularDensity R r θ φ θ₀ φ₀) =
      (r / R) * exteriorSphereLaplaceSol R (fun _ _ ↦ 1) r θ φ := by
    rw [exteriorSphereLaplaceSol_apply, ← mul_assoc,
      show (r / R) * (R / (4 * π)) = r / (4 * π) by field_simp [hR.ne', Real.pi_ne_zero],
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ₀ _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ₀ _ ↦ ?_
    rw [exteriorSphereConditionalAngularDensity_def]; ring
  rw [hrel, exteriorSphereLaplaceSol_const_one hR hr θ φ]
  field_simp [hR.ne', hr0.ne']

end SphericalReceiver3D

end Papers.arxiv_2306_08353
end
