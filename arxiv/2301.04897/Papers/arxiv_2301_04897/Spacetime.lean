module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Faizuddin Ahmed, Biswa
   Ranjan Datta, "Geometrical Properties of a Point-like Global Monopole Spacetime",
   arXiv:2301.04897 (v2), https://arxiv.org/abs/2301.04897v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.PseudoRiemannian.ContractedBianchi
public import PaperLib.Geometry.Riemannian.Pseudosymmetry

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.ModelChart
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Point-Like Global Monopole Spacetime: Metric, Levi-Civita Connection, and Curvature

Smooth 4D connected Lorentzian geometry of the point-like global monopole (PGM) spacetime on
`pgmOpen = {x ∈ ℝ⁴ | 0 < r ∧ θ ∈ (0, π)}` with `ds² = -dt² + α⁻² dr² + r² (dθ² + sin² θ dφ²)`:
domain `pgmOpen` (`PgmManifold`), coordinates, `pgmAlpha`, metric `pgmMetric α hα`, frames
`pgmCoordVec` / `pgmOrthonormalFrame`, `pgmTimeOrientation`, Christoffel symbols `pgmChristoffel`,
connection `leviCivitaConnection_pgmCoordVec`, splitting `pgmProj0 ⊕ pgmProj1`, curvature
`curvatureTensor_pgmMetric_eq`, `riemannTensor_pgmMetric_apply`, `ricciTensor_pgmMetric_apply`,
`ricciOp_pgmMetric_eq`, and `scalarCurvature_pgmMetric`.

## Source correspondence & errata
`main.tex` (`arXiv:2301.04897v2`): Eq. (1.1), Eq. (3.1),  (ll. 300–303), Eqs. (3.2)–(3.3), Eq.
(5.1).
Section 2 (l. 120) defines `I_R(X, Y) = [∇_X, ∇_Y] - ∇_{[X, Y]}`, matching Eq. (5.1); Eqs.
(3.2)–(3.3) use `-I_R` (`riemannTensor_pgmCoordVec_two_three_ne_paper_display`; see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2301_04897

open Bundle CovariantDerivative LinearMap.BilinForm Manifold Set TauCeti.Manifold
open TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

/-! ### 1. Coordinate Domain `pgmOpen`, Projections, Benchmark Points, and Scale Parameter -/

/-- Model space `ℝ⁴ = EuclideanSpace ℝ (Fin 4)` for spherical coordinates `(t, r, θ, φ)`. -/
abbrev PgmModel : Type := EuclideanSpace ℝ (Fin 4)
private def projE4 (i : Fin 4) : PgmModel →L[ℝ] ℝ := EuclideanSpace.proj i
/-- Construct a vector `(t, r, θ, φ)` in `PgmModel`. -/
def mkPgmVec (t r θ φ : ℝ) : PgmModel := WithLp.toLp 2 ![t, r, θ, φ]
theorem mkPgmVec_def (t r θ φ : ℝ) : mkPgmVec t r θ φ = WithLp.toLp 2 ![t, r, θ, φ] := by rfl
@[simp, grind =] theorem mkPgmVec_zero (t r θ φ : ℝ) : mkPgmVec t r θ φ 0 = t := by rfl
@[simp, grind =] theorem mkPgmVec_one (t r θ φ : ℝ) : mkPgmVec t r θ φ 1 = r := by rfl
@[simp, grind =] theorem mkPgmVec_two (t r θ φ : ℝ) : mkPgmVec t r θ φ 2 = θ := by rfl
@[simp, grind =] theorem mkPgmVec_three (t r θ φ : ℝ) : mkPgmVec t r θ φ 3 = φ := by rfl
/-- Regular spherical coordinate domain `{x ∈ ℝ⁴ | 0 < x₁ ∧ x₂ ∈ (0, π)}` of the PGM spacetime. -/
def pgmOpen : Opens (EuclideanSpace ℝ (Fin 4)) where
  carrier := {x : EuclideanSpace ℝ (Fin 4) | 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi}
  is_open' := (isOpen_Ioi.preimage (projE4 1).continuous).inter
    (isOpen_Ioo.preimage (projE4 2).continuous)
/-- Smooth four-dimensional connected manifold underlying the PGM spacetime. -/
abbrev PgmManifold : Type := pgmOpen
theorem pgmOpen_def :
    (pgmOpen : Set PgmModel) = {x : PgmModel | 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi} := by rfl
@[simp, grind =] theorem mem_pgmOpen_iff {x : PgmModel} :
    x ∈ pgmOpen ↔ 0 < x 1 ∧ x 2 ∈ Set.Ioo 0 Real.pi := by rfl
/-- Construct a point in `pgmOpen` from spherical coordinates `(t, r, θ, φ)`. -/
def mkPgmPt (t r θ φ : ℝ) (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 Real.pi) : pgmOpen :=
  ⟨mkPgmVec t r θ φ, hr, hθ⟩
/-- Time coordinate `t = x₀` on `pgmOpen`. -/
def pgmT (x : pgmOpen) : ℝ := x.1 0
/-- Radial coordinate `r = x₁ > 0` on `pgmOpen`. -/
def pgmR (x : pgmOpen) : ℝ := x.1 1
/-- Polar angle coordinate `θ = x₂ ∈ (0, π)` on `pgmOpen`. -/
def pgmTheta (x : pgmOpen) : ℝ := x.1 2
/-- Azimuthal angle coordinate `φ = x₃` on `pgmOpen`. -/
def pgmPhi (x : pgmOpen) : ℝ := x.1 3
theorem pgmT_def (x : pgmOpen) : pgmT x = x.1 0 := by rfl
theorem pgmR_def (x : pgmOpen) : pgmR x = x.1 1 := by rfl
theorem pgmTheta_def (x : pgmOpen) : pgmTheta x = x.1 2 := by rfl
theorem pgmPhi_def (x : pgmOpen) : pgmPhi x = x.1 3 := by rfl
@[simp, grind =] theorem pgmT_mkPgmPt (t r θ φ : ℝ) (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    pgmT (mkPgmPt t r θ φ hr hθ) = t := by rfl
@[simp, grind =] theorem pgmR_mkPgmPt (t r θ φ : ℝ) (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    pgmR (mkPgmPt t r θ φ hr hθ) = r := by rfl
@[simp, grind =] theorem pgmTheta_mkPgmPt (t r θ φ : ℝ) (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) : pgmTheta (mkPgmPt t r θ φ hr hθ) = θ := by rfl
@[simp, grind =] theorem pgmPhi_mkPgmPt (t r θ φ : ℝ) (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    pgmPhi (mkPgmPt t r θ φ hr hθ) = φ := by rfl
private lemma contMDiff_projE4 (i : Fin 4) :
    ContMDiff 𝓘(ℝ, PgmModel) 𝓘(ℝ) ∞ (fun x : pgmOpen ↦ projE4 i x.1) :=
  (projE4 i).contDiff.contMDiff.comp contMDiff_subtype_val
theorem contMDiff_pgmT : ContMDiff 𝓘(ℝ, PgmModel) 𝓘(ℝ) ∞ pgmT := contMDiff_projE4 0
theorem contMDiff_pgmR : ContMDiff 𝓘(ℝ, PgmModel) 𝓘(ℝ) ∞ pgmR := contMDiff_projE4 1
theorem contMDiff_pgmTheta : ContMDiff 𝓘(ℝ, PgmModel) 𝓘(ℝ) ∞ pgmTheta := contMDiff_projE4 2
theorem contMDiff_pgmPhi : ContMDiff 𝓘(ℝ, PgmModel) 𝓘(ℝ) ∞ pgmPhi := contMDiff_projE4 3
theorem pgmR_pos (x : pgmOpen) : 0 < pgmR x := x.2.1
theorem pgmR_ne_zero (x : pgmOpen) : pgmR x ≠ 0 := (pgmR_pos x).ne'
theorem pgmTheta_pos (x : pgmOpen) : 0 < pgmTheta x := x.2.2.1
theorem pgmTheta_lt_pi (x : pgmOpen) : pgmTheta x < Real.pi := x.2.2.2
theorem sin_pgmTheta_pos (x : pgmOpen) : 0 < Real.sin (pgmTheta x) :=
  Real.sin_pos_of_pos_of_lt_pi (pgmTheta_pos x) (pgmTheta_lt_pi x)
theorem sin_pgmTheta_ne_zero (x : pgmOpen) : Real.sin (pgmTheta x) ≠ 0 := (sin_pgmTheta_pos x).ne'
/-- Smooth cotangent function `cot θ = cos θ / sin θ` on `pgmOpen`. -/
def pgmCot (x : pgmOpen) : ℝ := Real.cos (pgmTheta x) / Real.sin (pgmTheta x)
theorem pgmCot_def (x : pgmOpen) :
    pgmCot x = Real.cos (pgmTheta x) / Real.sin (pgmTheta x) := by rfl
theorem pgmCot_mul_sin (x : pgmOpen) : pgmCot x * Real.sin (pgmTheta x) = Real.cos (pgmTheta x) :=
  div_mul_cancel₀ _ (sin_pgmTheta_ne_zero x)
theorem contMDiff_pgmCot : ContMDiff 𝓘(ℝ, PgmModel) 𝓘(ℝ) ∞ pgmCot :=
  (Real.contDiff_cos.contMDiff.comp contMDiff_pgmTheta).div₀
    (Real.contDiff_sin.contMDiff.comp contMDiff_pgmTheta) sin_pgmTheta_ne_zero
/-- Equatorial benchmark point `(0, 1, π / 2, 0)` in `pgmOpen`. -/
def pgmEquatorialPt : pgmOpen :=
  mkPgmPt 0 1 (Real.pi / 2) 0 one_pos ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
@[simp, grind =] theorem pgmT_equatorialPt : pgmT pgmEquatorialPt = 0 := by rfl
@[simp, grind =] theorem pgmR_equatorialPt : pgmR pgmEquatorialPt = 1 := by rfl
@[simp, grind =] theorem pgmTheta_equatorialPt : pgmTheta pgmEquatorialPt = Real.pi / 2 := by rfl
@[simp, grind =] theorem pgmPhi_equatorialPt : pgmPhi pgmEquatorialPt = 0 := by rfl
theorem sin_pgmTheta_equatorialPt : Real.sin (pgmTheta pgmEquatorialPt) = 1 := by
  simp [Real.sin_pi_div_two]
theorem cos_pgmTheta_equatorialPt : Real.cos (pgmTheta pgmEquatorialPt) = 0 := by
  simp [Real.cos_pi_div_two]
@[simp, grind =] theorem pgmCot_equatorialPt : pgmCot pgmEquatorialPt = 0 := by simp [pgmCot_def]
/-- Mid-latitude benchmark point `(0, 1, π / 4, 0)` in `pgmOpen` (`sin(2θ) = 1`, `cot θ = 1`). -/
def pgmMidLatPt : pgmOpen :=
  mkPgmPt 0 1 (Real.pi / 4) 0 one_pos ⟨by positivity, div_lt_self Real.pi_pos (by norm_num)⟩
@[simp, grind =] theorem pgmT_midLatPt : pgmT pgmMidLatPt = 0 := by rfl
@[simp, grind =] theorem pgmR_midLatPt : pgmR pgmMidLatPt = 1 := by rfl
@[simp, grind =] theorem pgmTheta_midLatPt : pgmTheta pgmMidLatPt = Real.pi / 4 := by rfl
@[simp, grind =] theorem pgmPhi_midLatPt : pgmPhi pgmMidLatPt = 0 := by rfl
@[simp, grind =] theorem pgmCot_midLatPt : pgmCot pgmMidLatPt = 1 := by
  rw [pgmCot_def, pgmTheta_midLatPt, Real.cos_pi_div_four, Real.sin_pi_div_four,
    div_self (by positivity)]
theorem sin_two_mul_pgmTheta_midLatPt : Real.sin (2 * pgmTheta pgmMidLatPt) = 1 := by
  rw [pgmTheta_midLatPt, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
instance instNonemptyPgmOpen : Nonempty pgmOpen := ⟨pgmEquatorialPt⟩
theorem convex_pgmOpen_carrier : Convex ℝ (pgmOpen : Set PgmModel) := fun _ hx _ hy _ _ ha hb h ↦
  ⟨by simpa using Set.mem_Ioi.mp (convex_Ioi (0 : ℝ) hx.1 hy.1 ha hb h),
   by simpa using convex_Ioo 0 Real.pi hx.2 hy.2 ha hb h⟩
theorem isConnected_pgmOpen_carrier : IsConnected (pgmOpen : Set PgmModel) :=
  ⟨⟨pgmEquatorialPt.1, pgmEquatorialPt.2⟩, convex_pgmOpen_carrier.isPreconnected⟩
instance instConnectedSpacePgmOpen : ConnectedSpace pgmOpen :=
  isConnected_iff_connectedSpace.mp isConnected_pgmOpen_carrier
instance instPreconnectedSpacePgmOpen : PreconnectedSpace pgmOpen := inferInstance
/-- Squared global monopole scale parameter `α² = 1 - 8 π η₀²`. -/
def pgmAlphaSq (η₀ : ℝ) : ℝ := 1 - 8 * Real.pi * η₀ ^ 2
/-- Positive global monopole parameter `α = √(1 - 8 π η₀²)`. -/
def pgmAlpha (η₀ : ℝ) : ℝ := Real.sqrt (pgmAlphaSq η₀)
theorem pgmAlphaSq_def (η₀ : ℝ) : pgmAlphaSq η₀ = 1 - 8 * Real.pi * η₀ ^ 2 := by rfl
theorem pgmAlpha_def (η₀ : ℝ) : pgmAlpha η₀ = Real.sqrt (pgmAlphaSq η₀) := by rfl
theorem pgmAlphaSq_pos {η₀ : ℝ} (h : 8 * Real.pi * η₀ ^ 2 < 1) : 0 < pgmAlphaSq η₀ := sub_pos.mpr h
theorem pgmAlphaSq_lt_one {η₀ : ℝ} (hη : η₀ ≠ 0) : pgmAlphaSq η₀ < 1 :=
  sub_lt_self 1 (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_ne_zero hη))
theorem pgmAlpha_pos {η₀ : ℝ} (h : 8 * Real.pi * η₀ ^ 2 < 1) : 0 < pgmAlpha η₀ :=
  Real.sqrt_pos.mpr (pgmAlphaSq_pos h)
theorem pgmAlpha_ne_zero {η₀ : ℝ} (h : 8 * Real.pi * η₀ ^ 2 < 1) : pgmAlpha η₀ ≠ 0 :=
  (pgmAlpha_pos h).ne'
theorem pgmAlpha_sq {η₀ : ℝ} (h : 8 * Real.pi * η₀ ^ 2 ≤ 1) : pgmAlpha η₀ ^ 2 = pgmAlphaSq η₀ :=
  Real.sq_sqrt (sub_nonneg.mpr h)
theorem pgmAlpha_sq_lt_one {η₀ : ℝ} (hη : η₀ ≠ 0) (h : 8 * Real.pi * η₀ ^ 2 < 1) :
    pgmAlpha η₀ ^ 2 < 1 := by rw [pgmAlpha_sq h.le]; exact pgmAlphaSq_lt_one hη
theorem pgmAlpha_sq_ne_one {η₀ : ℝ} (hη : η₀ ≠ 0) (h : 8 * Real.pi * η₀ ^ 2 < 1) :
    pgmAlpha η₀ ^ 2 ≠ 1 := (pgmAlpha_sq_lt_one hη h).ne
/-- Concrete physical symmetry-breaking scale `η₀ = √(3 / (32 π))` realizing `α = 1 / 2`. -/
theorem pgmAlpha_benchmark_half : let η₀ := Real.sqrt (3 / (32 * Real.pi))
    η₀ ≠ 0 ∧ 8 * Real.pi * η₀ ^ 2 < 1 ∧ pgmAlpha η₀ = 1 / 2 := by
  have hsq : Real.sqrt (3 / (32 * Real.pi)) ^ 2 = 3 / (32 * Real.pi) := Real.sq_sqrt (by positivity)
  have hprod : 8 * Real.pi * (3 / (32 * Real.pi)) = 3 / 4 := by field_simp [Real.pi_ne_zero]; ring
  refine ⟨(Real.sqrt_pos.mpr (by positivity)).ne', by rw [hsq, hprod]; norm_num, ?_⟩
  rw [pgmAlpha_def, pgmAlphaSq_def, hsq, hprod, show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-! ### 2. Smooth PGM Lorentzian Metric, Coordinate & Orthonormal Frames, and Time Orientation -/

/-- Coordinate 1-form `dx^i` (`dt, dr, dθ, dφ`) on `TangentSpace` at `x : pgmOpen`. -/
def pgmCoordForm (i : Fin 4) (x : pgmOpen) : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] ℝ :=
  (projE4 i).toLinearMap.comp ((NormedSpace.fromTangentSpace x.1).toLinearMap.comp
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, PgmModel)) x).toLinearMap)
theorem pgmCoordForm_def (i : Fin 4) (x : pgmOpen) (u : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmCoordForm i x u = (NormedSpace.fromTangentSpace x.1
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, PgmModel)) x u)) i := by rfl
/-- Coordinate vector field `∂_i` (`∂_t, ∂_r, ∂_θ, ∂_φ`) on `pgmOpen`. -/
def pgmCoordVec (i : Fin 4) (x : pgmOpen) : TangentSpace 𝓘(ℝ, PgmModel) x :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, PgmModel)) x).symm
    ((NormedSpace.fromTangentSpace x.1).symm (EuclideanSpace.single i 1))
theorem pgmCoordVec_def (i : Fin 4) (x : pgmOpen) :
    pgmCoordVec i x = (tangentSpaceOpenEquiv (I := 𝓘(ℝ, PgmModel)) x).symm
      ((NormedSpace.fromTangentSpace x.1).symm (EuclideanSpace.single i 1)) := by rfl
/-- Each coordinate vector field `pgmCoordVec i` is smooth (`C^∞`) on `pgmOpen`. -/
theorem contMDiff_pgmCoordVec (i : Fin 4) : CMDiff ∞ (T% (pgmCoordVec i)) := by
  have heq : pgmCoordVec i = VectorField.mpullback 𝓘(ℝ, PgmModel) 𝓘(ℝ, PgmModel)
      (Subtype.val : pgmOpen → PgmModel)
      (TauCeti.constVectorField (EuclideanSpace.single i (1 : ℝ))) := funext fun x ↦ by
    rw [VectorField.mpullback_apply, mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv,
      TauCeti.constVectorField_apply, pgmCoordVec_def]; rfl
  rw [heq]; exact (TauCeti.contMDiff_constVectorField _).mpullback_vectorField contMDiff_subtype_val
    (fun x ↦ ⟨tangentSpaceOpenEquiv (I := 𝓘(ℝ, PgmModel)) x, (mfderiv_subtype_val x).symm⟩) le_rfl
@[simp, grind =] theorem pgmCoordForm_pgmCoordVec (i j : Fin 4) (x : pgmOpen) :
    pgmCoordForm i x (pgmCoordVec j x) = if i = j then 1 else 0 := by
  rw [pgmCoordForm_def, pgmCoordVec_def]
  simp only [ContinuousLinearEquiv.apply_symm_apply, PiLp.single_apply]
/-- Decomposition of any tangent vector at `x : pgmOpen` along `pgmCoordVec`. -/
theorem eq_sum_pgmCoordForm_smul (x : pgmOpen) (u : TangentSpace 𝓘(ℝ, PgmModel) x) :
    u = ∑ i : Fin 4, pgmCoordForm i x u • pgmCoordVec i x := by
  apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, PgmModel)) x).injective
  apply (NormedSpace.fromTangentSpace x.1).injective; ext j
  change pgmCoordForm j x u = pgmCoordForm j x (∑ i : Fin 4, pgmCoordForm i x u • pgmCoordVec i x)
  simp [Finset.sum_ite_eq]
/-- Coordinate basis `(∂_t, ∂_r, ∂_θ, ∂_φ)` of `TangentSpace 𝓘(ℝ, PgmModel) x`. -/
def pgmCoordBasis (x : pgmOpen) : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, PgmModel) x) :=
  Module.Basis.ofEquivFun
    { toFun := fun u i ↦ pgmCoordForm i x u
      map_add' := fun u v ↦ funext fun i ↦ map_add (pgmCoordForm i x) u v
      map_smul' := fun c u ↦ funext fun i ↦ map_smul (pgmCoordForm i x) c u
      invFun := fun c ↦ ∑ i : Fin 4, c i • pgmCoordVec i x
      left_inv := fun u ↦ (eq_sum_pgmCoordForm_smul x u).symm
      right_inv := fun c ↦ funext fun j ↦ by simp [Finset.sum_ite_eq] }
@[simp] theorem pgmCoordBasis_apply (x : pgmOpen) (i : Fin 4) :
    pgmCoordBasis x i = pgmCoordVec i x := by
  simp [pgmCoordBasis, Module.Basis.coe_ofEquivFun]
@[simp] theorem pgmCoordBasis_repr_apply (x : pgmOpen)
    (u : TangentSpace 𝓘(ℝ, PgmModel) x) (i : Fin 4) :
    (pgmCoordBasis x).repr u i = pgmCoordForm i x u := by
  rw [pgmCoordBasis, Module.Basis.ofEquivFun_repr_apply]; rfl
private def pgmAmbientField (α : ℝ) (y : PgmModel) :
    TangentSpace 𝓘(ℝ, PgmModel) y →L[ℝ] TangentSpace 𝓘(ℝ, PgmModel) y →L[ℝ] ℝ :=
  -(projE4 0).smulRight (projE4 0) + (1 / α ^ 2) • (projE4 1).smulRight (projE4 1) +
    (y 1 ^ 2) • (projE4 2).smulRight (projE4 2) +
    (y 1 ^ 2 * Real.sin (y 2) ^ 2) • (projE4 3).smulRight (projE4 3)
private lemma pgmAmbientField_apply (α : ℝ) (y : PgmModel) (u v : TangentSpace 𝓘(ℝ, PgmModel) y) :
    pgmAmbientField α y u v =
      -((NormedSpace.fromTangentSpace y u) 0 * (NormedSpace.fromTangentSpace y v) 0) +
      (1 / α ^ 2) * ((NormedSpace.fromTangentSpace y u) 1 * (NormedSpace.fromTangentSpace y v) 1) +
      y 1 ^ 2 * ((NormedSpace.fromTangentSpace y u) 2 * (NormedSpace.fromTangentSpace y v) 2) +
      (y 1 ^ 2 * Real.sin (y 2) ^ 2) *
        ((NormedSpace.fromTangentSpace y u) 3 * (NormedSpace.fromTangentSpace y v) 3) := by rfl
private lemma contMDiff_pgmAmbientField (α : ℝ) :
    ContMDiff 𝓘(ℝ, PgmModel) (𝓘(ℝ, PgmModel).prod 𝓘(ℝ, PgmModel →L[ℝ] PgmModel →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (PgmModel →L[ℝ] PgmModel →L[ℝ] ℝ) y (pgmAmbientField α y)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace 𝓘(ℝ, PgmModel))
    (W := fun y ↦ TangentSpace 𝓘(ℝ, PgmModel) y →L[ℝ] ℝ) (pgmAmbientField α)).2 fun X hX ↦
    (TauCeti.Manifold.contMDiff_hom_iff (V := TangentSpace 𝓘(ℝ, PgmModel))
      (W := Bundle.Trivial PgmModel ℝ) (fun y ↦ pgmAmbientField α y (X y))).2 fun Y hY ↦ ?_
  have hXY (i : Fin 4) : ContDiff ℝ ∞ (fun y : PgmModel ↦
      (NormedSpace.fromTangentSpace y (X y)) i * (NormedSpace.fromTangentSpace y (Y y)) i) :=
    ((projE4 i).contDiff.comp ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX)).mul
      ((projE4 i).contDiff.comp ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hY))
  have hf : ContDiff ℝ ∞ (fun y ↦ pgmAmbientField α y (X y) (Y y)) :=
    (((hXY 0).neg.add (contDiff_const.mul (hXY 1))).add
      (((projE4 1).contDiff.pow 2).mul (hXY 2))).add
      ((((projE4 1).contDiff.pow 2).mul ((Real.contDiff_sin.comp (projE4 2).contDiff).pow 2)).mul
        (hXY 3))
  intro y; rw [contMDiffAt_totalSpace_iff]; exact ⟨contMDiffAt_id, hf.contMDiff.contMDiffAt⟩

/-- Smooth nondegenerate Lorentzian metric of the point-like global monopole spacetime on `pgmOpen`
with line element `ds² = -dt² + α⁻² dr² + r² dθ² + r² sin² θ dφ²`. -/
def pgmMetric (α : ℝ) (hα : α ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, PgmModel)) (M := pgmOpen) where
  toContMDiffSection := ⟨restrictOpenTangentSpaceBilinear (pgmAmbientField α) pgmOpen,
    fun x ↦ contMDiffAt_restrictOpenTangentSpaceBilinear (contMDiff_pgmAmbientField α x.1)⟩
  symm x := ⟨fun u v ↦ by
    change restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, PgmModel)) (pgmAmbientField α) pgmOpen x u v
      = restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, PgmModel)) (pgmAmbientField α) pgmOpen x v u
    simp only [restrictOpenTangentSpaceBilinear_apply, pgmAmbientField_apply]; ring⟩
  nondegenerate x := by
    have hsep : ∀ u : TangentSpace 𝓘(ℝ, PgmModel) x,
        (∀ v, (restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, PgmModel))
          (pgmAmbientField α) pgmOpen x).toBilinForm u v = 0) → u = 0 := by
      intro u hu; rw [eq_sum_pgmCoordForm_smul x u]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := hu (pgmCoordVec i x)
      simp only [ContinuousLinearMap.toBilinForm_apply, restrictOpenTangentSpaceBilinear_apply,
        pgmAmbientField_apply, ← pgmCoordForm_def, pgmCoordForm_pgmCoordVec] at hi
      have h0 : pgmCoordForm i x u = 0 := by
        fin_cases i
        · simpa using hi
        · exact (mul_eq_zero.mp (by simpa using hi)).resolve_left (by positivity)
        · exact (mul_eq_zero.mp (by simpa [pgmR_def] using hi)).resolve_left
            (pow_ne_zero 2 (pgmR_ne_zero x))
        · exact (mul_eq_zero.mp (by simpa [pgmR_def, pgmTheta_def] using hi)).resolve_left
            (mul_ne_zero (pow_ne_zero 2 (pgmR_ne_zero x)) (pow_ne_zero 2 (sin_pgmTheta_ne_zero x)))
      rw [h0, zero_smul]
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
      have hvu := hv u
      change restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, PgmModel)) (pgmAmbientField α)
        pgmOpen x u v = 0 at hvu
      rw [ContinuousLinearMap.toBilinForm_apply, restrictOpenTangentSpaceBilinear_apply,
        pgmAmbientField_apply]
      rw [restrictOpenTangentSpaceBilinear_apply, pgmAmbientField_apply] at hvu
      linear_combination hvu⟩
@[simp, grind =] theorem pgmMetric_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmMetric α hα x u v = -(pgmCoordForm 0 x u * pgmCoordForm 0 x v) +
      (1 / α ^ 2) * (pgmCoordForm 1 x u * pgmCoordForm 1 x v) +
      pgmR x ^ 2 * (pgmCoordForm 2 x u * pgmCoordForm 2 x v) +
      (pgmR x ^ 2 * Real.sin (pgmTheta x) ^ 2) * (pgmCoordForm 3 x u * pgmCoordForm 3 x v) := by
  change restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, PgmModel))
    (pgmAmbientField α) pgmOpen x u v = _
  rw [restrictOpenTangentSpaceBilinear_apply, pgmAmbientField_apply]; rfl
theorem pgmMetric_def (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmMetric α hα x u v = -(pgmCoordForm 0 x u * pgmCoordForm 0 x v) +
      (1 / α ^ 2) * (pgmCoordForm 1 x u * pgmCoordForm 1 x v) +
      pgmR x ^ 2 * (pgmCoordForm 2 x u * pgmCoordForm 2 x v) +
      (pgmR x ^ 2 * Real.sin (pgmTheta x) ^ 2) * (pgmCoordForm 3 x u * pgmCoordForm 3 x v) :=
  pgmMetric_apply α hα x u v
private lemma mvfderiv_projE4_apply (j : Fin 4) (x : pgmOpen) (u : TangentSpace 𝓘(ℝ, PgmModel) x) :
    mvfderiv 𝓘(ℝ, PgmModel) (fun y : pgmOpen ↦ projE4 j y.1) x u = pgmCoordForm j x u := by
  rw [mvfderiv_apply_eq_mfderiv_apply,
    show (fun y : pgmOpen ↦ projE4 j y.1) = projE4 j ∘ Subtype.val from rfl,
    mfderiv_comp x (((projE4 j).contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_eq_fderiv, (projE4 j).fderiv]; rfl
private lemma mvfderiv_projE4_coord (i j : Fin 4) (x : pgmOpen) :
    mvfderiv 𝓘(ℝ, PgmModel) (fun y : pgmOpen ↦ projE4 j y.1) x (pgmCoordVec i x) =
      if i = j then 1 else 0 := by
  rw [mvfderiv_projE4_apply, pgmCoordForm_pgmCoordVec]; simp only [eq_comm]
theorem mvfderiv_pgmT (i : Fin 4) (x : pgmOpen) :
    mvfderiv 𝓘(ℝ, PgmModel) pgmT x (pgmCoordVec i x) = if i = 0 then 1 else 0 :=
  mvfderiv_projE4_coord i 0 x
theorem mvfderiv_pgmR (i : Fin 4) (x : pgmOpen) :
    mvfderiv 𝓘(ℝ, PgmModel) pgmR x (pgmCoordVec i x) = if i = 1 then 1 else 0 :=
  mvfderiv_projE4_coord i 1 x
theorem mvfderiv_pgmTheta (i : Fin 4) (x : pgmOpen) :
    mvfderiv 𝓘(ℝ, PgmModel) pgmTheta x (pgmCoordVec i x) = if i = 2 then 1 else 0 :=
  mvfderiv_projE4_coord i 2 x
theorem mvfderiv_pgmPhi (i : Fin 4) (x : pgmOpen) :
    mvfderiv 𝓘(ℝ, PgmModel) pgmPhi x (pgmCoordVec i x) = if i = 3 then 1 else 0 :=
  mvfderiv_projE4_coord i 3 x
private lemma mvfderiv_comp_scalar {g : pgmOpen → ℝ} (hg : ContMDiff 𝓘(ℝ, PgmModel) 𝓘(ℝ) ∞ g)
    (f : ℝ → ℝ) {f' : ℝ} (x : pgmOpen) (hf : HasDerivAt f f' (g x))
    (u : TangentSpace 𝓘(ℝ, PgmModel) x) :
    mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ f (g y)) x u = mvfderiv 𝓘(ℝ, PgmModel) g x u * f' := by
  rw [mvfderiv_apply_eq_mfderiv_apply, show (fun y ↦ f (g y)) = f ∘ g from rfl,
    mfderiv_comp x hf.differentiableAt.mdifferentiableAt ((hg x).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, ← mvfderiv_apply_eq_mfderiv_apply (f := f), mvfderiv_eq_fderiv,
    hf.hasFDerivAt.fderiv]
  have hmv : mfderiv 𝓘(ℝ, PgmModel) 𝓘(ℝ) g x u =
      (NormedSpace.fromTangentSpace (g x)).symm (mvfderiv 𝓘(ℝ, PgmModel) g x u) := by
    apply (NormedSpace.fromTangentSpace (g x)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← mvfderiv_apply_eq_mfderiv_apply]; rfl
  rw [hmv]; rfl
theorem mvfderiv_pgmCot (i : Fin 4) (x : pgmOpen) :
    mvfderiv 𝓘(ℝ, PgmModel) pgmCot x (pgmCoordVec i x) =
      if i = 2 then -(1 / Real.sin (pgmTheta x) ^ 2) else 0 := by
  have hcot : HasDerivAt (fun θ ↦ Real.cos θ / Real.sin θ)
      (-(1 / Real.sin (pgmTheta x) ^ 2)) (pgmTheta x) := by
    convert (Real.hasDerivAt_cos (pgmTheta x)).div (Real.hasDerivAt_sin (pgmTheta x))
      (sin_pgmTheta_ne_zero x) using 1
    have := Real.sin_sq_add_cos_sq (pgmTheta x); field_simp [sin_pgmTheta_ne_zero x]; linarith
  rw [show pgmCot = fun y ↦ Real.cos (pgmTheta y) / Real.sin (pgmTheta y) from rfl,
    mvfderiv_comp_scalar contMDiff_pgmTheta _ x hcot, mvfderiv_pgmTheta]; split_ifs <;> ring
/-- Coordinate vector fields on `pgmOpen` pairwise commute: `[∂_i, ∂_j] = 0`. -/
@[simp] theorem mlieBracket_pgmCoordVec (i j : Fin 4) :
    mlieBracket 𝓘(ℝ, PgmModel) (pgmCoordVec i) (pgmCoordVec j) = 0 := by
  funext x; rw [Pi.zero_apply, eq_sum_pgmCoordForm_smul x
    (mlieBracket 𝓘(ℝ, PgmModel) (pgmCoordVec i) (pgmCoordVec j) x)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hbr := mvfderiv_mlieBracket (contMDiff_projE4 k x) (by simp)
    ((contMDiff_pgmCoordVec i x).mdifferentiableAt (by simp))
    ((contMDiff_pgmCoordVec j x).mdifferentiableAt (by simp))
  rw [mvfderiv_projE4_apply] at hbr
  have hc (m : Fin 4) : (fun y : pgmOpen ↦ mvfderiv 𝓘(ℝ, PgmModel) (fun z : pgmOpen ↦ projE4 k z.1)
      y (pgmCoordVec m y)) = fun _ ↦ if k = m then 1 else 0 :=
    funext fun y ↦ by rw [mvfderiv_projE4_apply, pgmCoordForm_pgmCoordVec]
  simp only [hc, mvfderiv_const, _root_.zero_apply, sub_self] at hbr; rw [hbr, zero_smul]
/-- Metric components `g_{ij}` on coordinate vector fields `pgmCoordVec`. -/
theorem pgmMetric_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) (i j : Fin 4) :
    pgmMetric α hα x (pgmCoordVec i x) (pgmCoordVec j x) =
      if i = j then ![-1, 1 / α ^ 2, pgmR x ^ 2, pgmR x ^ 2 * Real.sin (pgmTheta x) ^ 2] i
      else 0 := by fin_cases i <;> fin_cases j <;> simp
/-- Musical sharp `g♯(dx^i)` of the coordinate 1-forms (`dt ↦ -∂_t`, `dr ↦ α² ∂_r`,
`dθ ↦ r⁻² ∂_θ`, `dφ ↦ (r sin θ)⁻² ∂_φ`). -/
theorem metricSharp_pgmCoordForm (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) (i : Fin 4) :
    (pgmMetric α hα x).toBilinForm.metricSharp ((pgmMetric α hα).nondegenerate x)
        (pgmCoordForm i x) =
      ![-1, α ^ 2, 1 / pgmR x ^ 2, 1 / (pgmR x ^ 2 * Real.sin (pgmTheta x) ^ 2)] i •
        pgmCoordVec i x := by
  symm; rw [LinearMap.BilinForm.eq_metricSharp_iff]; intro w
  rw [eq_sum_pgmCoordForm_smul x w, map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.toBilinForm_apply]
  have hr := pgmR_ne_zero x; have hs := sin_pgmTheta_ne_zero x
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hα, hr, hs]
/-- Pseudo-orthonormal Lorentz frame `(∂_t, α ∂_r, r⁻¹ ∂_θ, (r sin θ)⁻¹ ∂_φ)` on `pgmOpen`. -/
def pgmOrthonormalFrame (α : ℝ) (i : Fin 4) (x : pgmOpen) : TangentSpace 𝓘(ℝ, PgmModel) x :=
  ![1, α, 1 / pgmR x, 1 / (pgmR x * Real.sin (pgmTheta x))] i • pgmCoordVec i x
@[simp, grind =] theorem pgmCoordForm_pgmOrthonormalFrame (α : ℝ) (i j : Fin 4) (x : pgmOpen) :
    pgmCoordForm i x (pgmOrthonormalFrame α j x) =
      if i = j then ![1, α, 1 / pgmR x, 1 / (pgmR x * Real.sin (pgmTheta x))] j else 0 := by
  simp [pgmOrthonormalFrame]
/-- Lorentzian metric pairing of `pgmOrthonormalFrame`: `diag(-1, 1, 1, 1)`. -/
theorem pgmMetric_pgmOrthonormalFrame (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) (i j : Fin 4) :
    pgmMetric α hα x (pgmOrthonormalFrame α i x) (pgmOrthonormalFrame α j x) =
      if i = j then ![-1, 1, 1, 1] i else 0 := by
  have hr := pgmR_ne_zero x; have hs := sin_pgmTheta_ne_zero x
  fin_cases i <;> fin_cases j <;> simp [pgmOrthonormalFrame] <;> field_simp [hα, hr, hs]
/-- Orthonormal basis of `TangentSpace 𝓘(ℝ, PgmModel) x` from `pgmOrthonormalFrame`. -/
def pgmOrthonormalBasis (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, PgmModel) x) :=
  (pgmCoordBasis x).unitsSMul
    ![1, Units.mk0 α hα, Units.mk0 (1 / pgmR x) (one_div_ne_zero (pgmR_ne_zero x)),
      Units.mk0 (1 / (pgmR x * Real.sin (pgmTheta x)))
        (one_div_ne_zero (mul_ne_zero (pgmR_ne_zero x) (sin_pgmTheta_ne_zero x)))]
@[simp] theorem pgmOrthonormalBasis_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) (i : Fin 4) :
    pgmOrthonormalBasis α hα x i = pgmOrthonormalFrame α i x := by
  rw [pgmOrthonormalBasis, Module.Basis.unitsSMul_apply, Units.smul_def, pgmCoordBasis_apply,
    pgmOrthonormalFrame]; fin_cases i <;> rfl
/-- The PGM metric has Lorentzian signature `(3, 1)` at every point `x : pgmOpen`. -/
@[simp, grind =] theorem signature_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).signature x = (3, 1) := by
  let B := (pgmMetric α hα x).toBilinForm
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap
    (((pgmMetric α hα).nondegenerate x).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp ((pgmMetric α hα).symm x)))
  rw [Module.finrank_eq_card_basis (pgmCoordBasis x), Fintype.card_fin] at hsum
  have hpos := LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho B
    (v := fun i : Fin 3 ↦ pgmOrthonormalFrame α i.succ x)
    ((LinearMap.BilinForm.iIsOrtho_def).2 fun i j hij ↦ by
      simp only [B, ContinuousLinearMap.toBilinForm_apply, pgmMetric_pgmOrthonormalFrame,
        (Fin.succ_injective _).ne hij, ↓reduceIte])
    fun i ↦ by
      change 0 < pgmMetric α hα x (pgmOrthonormalFrame α i.succ x) (pgmOrthonormalFrame α i.succ x)
      rw [pgmMetric_pgmOrthonormalFrame α hα]; fin_cases i <;> norm_num
  have hneg := LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho B
    (v := fun (_ : Fin 1) ↦ pgmOrthonormalFrame α 0 x)
    ((LinearMap.BilinForm.iIsOrtho_def).2 fun (i j : Fin 1) h ↦ (h (Subsingleton.elim i j)).elim)
    fun _ ↦ by
      change pgmMetric α hα x (pgmOrthonormalFrame α 0 x) (pgmOrthonormalFrame α 0 x) < 0
      rw [pgmMetric_pgmOrthonormalFrame α hα]; norm_num
  change 3 ≤ _ at hpos; change 1 ≤ _ at hneg; dsimp only [B] at hsum hpos hneg
  exact Prod.ext (by rw [ContMDiffNondegenerateMetric.signature_fst]; omega)
    (by rw [ContMDiffNondegenerateMetric.signature_snd]; omega)
/-- `pgmMetric α hα` is a smooth Lorentzian metric of spatial dimension `3`. -/
theorem isLorentzianMetric_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    IsLorentzianMetric 3 (pgmMetric α hα) :=
  (isLorentzianMetric_iff 3 _).mpr (signature_pgmMetric α hα)
/-- Future time orientation on `(pgmOpen, pgmMetric α hα)` generated by `∂_t = pgmCoordVec 0`. -/
def pgmTimeOrientation (α : ℝ) (hα : α ≠ 0) : TimeOrientation (pgmMetric α hα) where
  timeField := ⟨pgmCoordVec 0, contMDiff_pgmCoordVec 0⟩
  timelike x := by simp
@[simp, grind =] theorem pgmTimeOrientation_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    pgmTimeOrientation α hα x = pgmCoordVec 0 x := by rfl

/-! ### 3. Christoffel Symbols and Levi-Civita Connection -/

/-- Second-kind Christoffel symbols `Γ^k_{ij}` (`k` upper, `i, j` lower in `(t, r, θ, φ)`). -/
def pgmChristoffel (α : ℝ) (x : pgmOpen) (i j k : Fin 4) : ℝ :=
  if (i = 1 ∧ j = 2 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 2) ∨
      (i = 1 ∧ j = 3 ∧ k = 3) ∨ (i = 3 ∧ j = 1 ∧ k = 3) then 1 / pgmR x
  else if i = 2 ∧ j = 2 ∧ k = 1 then -pgmR x * α ^ 2
  else if (i = 2 ∧ j = 3 ∧ k = 3) ∨ (i = 3 ∧ j = 2 ∧ k = 3) then pgmCot x
  else if i = 3 ∧ j = 3 ∧ k = 1 then -pgmR x * α ^ 2 * Real.sin (pgmTheta x) ^ 2
  else if i = 3 ∧ j = 3 ∧ k = 2 then -Real.cos (pgmTheta x) * Real.sin (pgmTheta x) else 0
theorem pgmChristoffel_def (α : ℝ) (x : pgmOpen) (i j k : Fin 4) :
    pgmChristoffel α x i j k =
      if (i = 1 ∧ j = 2 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 2) ∨
          (i = 1 ∧ j = 3 ∧ k = 3) ∨ (i = 3 ∧ j = 1 ∧ k = 3) then 1 / pgmR x
      else if i = 2 ∧ j = 2 ∧ k = 1 then -pgmR x * α ^ 2
      else if (i = 2 ∧ j = 3 ∧ k = 3) ∨ (i = 3 ∧ j = 2 ∧ k = 3) then pgmCot x
      else if i = 3 ∧ j = 3 ∧ k = 1 then -pgmR x * α ^ 2 * Real.sin (pgmTheta x) ^ 2
      else if i = 3 ∧ j = 3 ∧ k = 2 then -Real.cos (pgmTheta x) * Real.sin (pgmTheta x) else 0 :=
  by rfl
/-- Torsion-free symmetry `Γ^k_{ji} = Γ^k_{ij}` of `pgmChristoffel`. -/
theorem pgmChristoffel_symm (α : ℝ) (x : pgmOpen) (i j k : Fin 4) :
    pgmChristoffel α x j i k = pgmChristoffel α x i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
/-- Each Christoffel component `x ↦ pgmChristoffel α x i j k` is `C^∞` on `pgmOpen`. -/
theorem contMDiff_pgmChristoffel (α : ℝ) (i j k : Fin 4) :
    ContMDiff 𝓘(ℝ, PgmModel) 𝓘(ℝ) ∞ (fun x ↦ pgmChristoffel α x i j k) := by
  have hsin := Real.contDiff_sin.contMDiff.comp contMDiff_pgmTheta
  have hcos := Real.contDiff_cos.contMDiff.comp contMDiff_pgmTheta
  have hinv := (contMDiff_const (c := (1 : ℝ))).div₀ contMDiff_pgmR pgmR_ne_zero
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [pgmChristoffel, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self,
      and_false, false_and, or_self, or_false, false_or, ↓reduceIte]
  all_goals first
    | exact contMDiff_const | exact hinv | exact contMDiff_pgmCot
    | exact contMDiff_pgmR.neg.mul contMDiff_const
    | exact (contMDiff_pgmR.neg.mul contMDiff_const).mul (hsin.pow 2) | exact hcos.neg.mul hsin
private lemma mvfderiv_pgmR_comp (f : ℝ → ℝ) {f' : ℝ} (c : Fin 4) (x : pgmOpen)
    (hf : HasDerivAt f f' (pgmR x)) :
    mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ f (pgmR y)) x (pgmCoordVec c x) =
      if c = 1 then f' else 0 := by
  rw [mvfderiv_comp_scalar contMDiff_pgmR _ x hf, mvfderiv_pgmR]; split_ifs <;> ring
private lemma mvfderiv_pgmTheta_comp (f : ℝ → ℝ) {f' : ℝ} (c : Fin 4) (x : pgmOpen)
    (hf : HasDerivAt f f' (pgmTheta x)) :
    mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ f (pgmTheta y)) x (pgmCoordVec c x) =
      if c = 2 then f' else 0 := by
  rw [mvfderiv_comp_scalar contMDiff_pgmTheta _ x hf, mvfderiv_pgmTheta]; split_ifs <;> ring
private lemma mvfderiv_pgmMetric_coord (α : ℝ) (hα : α ≠ 0) (a b c : Fin 4) (x : pgmOpen) :
    mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ pgmMetric α hα y (pgmCoordVec a y) (pgmCoordVec b y)) x
        (pgmCoordVec c x) =
      if a = 2 ∧ b = 2 then (if c = 1 then 2 * pgmR x else 0)
      else if a = 3 ∧ b = 3 then
        (if c = 1 then 2 * pgmR x * Real.sin (pgmTheta x) ^ 2
         else if c = 2 then 2 * pgmR x ^ 2 * Real.sin (pgmTheta x) * Real.cos (pgmTheta x) else 0)
      else 0 := by
  have hr2 y : mvfderiv 𝓘(ℝ, PgmModel) (fun z ↦ pgmR z ^ 2) y (pgmCoordVec c y) =
      if c = 1 then 2 * pgmR y else 0 :=
    mvfderiv_pgmR_comp (· ^ 2) c y (by simpa using hasDerivAt_pow 2 (pgmR y))
  have hs2 y : mvfderiv 𝓘(ℝ, PgmModel) (fun z ↦ Real.sin (pgmTheta z) ^ 2) y (pgmCoordVec c y) =
      if c = 2 then 2 * Real.sin (pgmTheta y) * Real.cos (pgmTheta y) else 0 :=
    mvfderiv_pgmTheta_comp (fun θ ↦ Real.sin θ ^ 2) c y
      (by convert (Real.hasDerivAt_sin (pgmTheta y)).pow 2 using 1; ring)
  by_cases hab : a = b
  · subst hab; fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [show (fun y ↦ pgmMetric α hα y (pgmCoordVec 0 y) (pgmCoordVec 0 y)) = fun _ ↦ -1 from
        funext fun y ↦ by simp, mvfderiv_const, _root_.zero_apply]; simp
    · rw [show (fun y ↦ pgmMetric α hα y (pgmCoordVec 1 y) (pgmCoordVec 1 y)) =
        fun _ ↦ 1 / α ^ 2 from funext fun y ↦ by simp, mvfderiv_const, _root_.zero_apply]; simp
    · rw [show (fun y ↦ pgmMetric α hα y (pgmCoordVec 2 y) (pgmCoordVec 2 y)) =
        fun y ↦ pgmR y ^ 2 from funext fun y ↦ by simp, hr2]; simp
    · have hf1 : MDiffAt (fun y : pgmOpen ↦ pgmR y ^ 2) x :=
        ((contMDiff_pgmR.pow 2) x).mdifferentiableAt (by simp)
      have hf2 : MDiffAt (fun y : pgmOpen ↦ Real.sin (pgmTheta y) ^ 2) x :=
        (((Real.contDiff_sin.contMDiff.comp contMDiff_pgmTheta).pow 2) x).mdifferentiableAt
          (by simp)
      rw [show (fun y ↦ pgmMetric α hα y (pgmCoordVec 3 y) (pgmCoordVec 3 y)) =
          (fun y ↦ pgmR y ^ 2) * (fun y ↦ Real.sin (pgmTheta y) ^ 2) from funext fun y ↦ by simp,
        mvfderiv_mul hf1 hf2, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, hr2, hs2,
        smul_eq_mul, smul_eq_mul]
      fin_cases c <;> simp <;> ring
  · rw [show (fun y ↦ pgmMetric α hα y (pgmCoordVec a y) (pgmCoordVec b y)) = fun _ ↦ 0 from
      funext fun y ↦ by simp only [pgmMetric_pgmCoordVec, hab, ↓reduceIte],
      mvfderiv_const, _root_.zero_apply]
    fin_cases a <;> fin_cases b <;> simp at hab ⊢

/-- Exact Koszul evaluation of the Levi-Civita connection of `pgmMetric α hα` on coordinate vector
fields: `∇_{∂_i} ∂_j = ∑_k Γ^k_{ij} ∂_k`. -/
theorem leviCivitaConnection_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (i j : Fin 4) (x : pgmOpen) :
    (pgmMetric α hα).leviCivitaConnection (pgmCoordVec j) x (pgmCoordVec i x) =
      ∑ k : Fin 4, pgmChristoffel α x i j k • pgmCoordVec k x := by
  suffices h : ∀ k : Fin 4, 2 * pgmMetric α hα x
        ((pgmMetric α hα).leviCivitaConnection (pgmCoordVec j) x (pgmCoordVec i x))
        (pgmCoordVec k x) =
      2 * pgmMetric α hα x (∑ m : Fin 4, pgmChristoffel α x i j m • pgmCoordVec m x)
        (pgmCoordVec k x) by
    rw [← sub_eq_zero]; refine ((pgmMetric α hα).nondegenerate x).1 _ fun v ↦ ?_
    rw [eq_sum_pgmCoordForm_smul x v, map_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, ContinuousLinearMap.toBilinForm_apply, map_sub, _root_.sub_apply]
    have hk := mul_left_cancel₀ two_ne_zero (h k); rw [sub_eq_zero.mpr hk, mul_zero]
  intro k
  rw [(pgmMetric α hα).two_apply_leviCivitaConnection_eq_koszul
      ((contMDiff_pgmCoordVec i x).mdifferentiableAt (by simp))
      ((contMDiff_pgmCoordVec j x).mdifferentiableAt (by simp))
      ((contMDiff_pgmCoordVec k x).mdifferentiableAt (by simp)),
    ContMDiffNondegenerateMetric.koszul_apply]
  simp only [mlieBracket_pgmCoordVec, Pi.zero_apply, map_zero, _root_.zero_apply, add_zero,
    sub_zero, mvfderiv_pgmMetric_coord]
  simp only [Fin.sum_univ_four, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    pgmMetric_apply, smul_eq_mul, pgmCoordForm_pgmCoordVec, pgmChristoffel, pgmCot_def]
  have hr := pgmR_ne_zero x; have hs := sin_pgmTheta_ne_zero x
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp only [Fin.reduceEq, and_self, and_false, false_and, or_self, or_false, false_or,
      ↓reduceIte, add_zero] <;>
    (field_simp [hα, hr, hs]; ring)

/-- Leibniz rule for `leviCivitaConnection` on a scaled coordinate vector field `f • ∂_k`. -/
theorem leviCivitaConnection_smul_pgmCoordVec (α : ℝ) (hα : α ≠ 0) {f : pgmOpen → ℝ} {x : pgmOpen}
    (hf : MDiffAt f x) (k : Fin 4) (u : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection (fun y ↦ f y • pgmCoordVec k y) x u =
      f x • (pgmMetric α hα).leviCivitaConnection (pgmCoordVec k) x u +
        mvfderiv 𝓘(ℝ, PgmModel) f x u • pgmCoordVec k x :=
  (pgmMetric α hα).leviCivitaConnection.covariantDerivative_smul_section_apply hf
    ((contMDiff_pgmCoordVec k x).mdifferentiableAt (by simp)) u

/-- Coordinate Leibniz expansion of `leviCivitaConnection` on `y ↦ ∑_k f_k(y) • ∂_k|_y`. -/
theorem leviCivitaConnection_sum_smul_pgmCoordVec (α : ℝ) (hα : α ≠ 0)
    {f : Fin 4 → pgmOpen → ℝ} {x : pgmOpen} (hf : ∀ k, MDiffAt (f k) x)
    (u : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection (fun y ↦ ∑ k : Fin 4, f k y • pgmCoordVec k y) x u =
      ∑ k : Fin 4, (f k x • (pgmMetric α hα).leviCivitaConnection (pgmCoordVec k) x u +
        mvfderiv 𝓘(ℝ, PgmModel) (f k) x u • pgmCoordVec k x) := by
  have hfn : (fun y ↦ ∑ k : Fin 4, f k y • pgmCoordVec k y) =
      ∑ k ∈ Finset.univ, f k • pgmCoordVec k := funext fun y ↦ by simp
  rw [hfn, TauCeti.Manifold.covariantDerivative_sum
    (pgmMetric α hα).leviCivitaConnection.isCovariantDerivativeOnUniv (Set.mem_univ x)
    fun k _ ↦ (hf k).smul_section ((contMDiff_pgmCoordVec k x).mdifferentiableAt (by simp)),
    _root_.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ leviCivitaConnection_smul_pgmCoordVec α hα (hf k) k u

/-! ### 4. Orthogonal Splitting `V₀ ⊕ V₁`, Curvature, Riemann, Ricci, and Scalar Curvature -/

/-- Projection onto the radial-temporal subspace `V₀ = span(∂_t, ∂_r)` at `x : pgmOpen`. -/
def pgmProj0 (x : pgmOpen) : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x :=
  (pgmCoordForm 0 x).smulRight (pgmCoordVec 0 x) + (pgmCoordForm 1 x).smulRight (pgmCoordVec 1 x)
/-- Projection onto the spherical subspace `V₁ = span(∂_θ, ∂_φ)` at `x : pgmOpen`. -/
def pgmProj1 (x : pgmOpen) : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x :=
  (pgmCoordForm 2 x).smulRight (pgmCoordVec 2 x) + (pgmCoordForm 3 x).smulRight (pgmCoordVec 3 x)
@[simp, grind =] theorem pgmProj0_apply (x : pgmOpen) (u : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmProj0 x u = pgmCoordForm 0 x u • pgmCoordVec 0 x + pgmCoordForm 1 x u • pgmCoordVec 1 x :=
  by rfl
@[simp, grind =] theorem pgmProj1_apply (x : pgmOpen) (u : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmProj1 x u = pgmCoordForm 2 x u • pgmCoordVec 2 x + pgmCoordForm 3 x u • pgmCoordVec 3 x :=
  by rfl
/-- Complementary splitting `pgmProj0 x u + pgmProj1 x u = u` of `TangentSpace 𝓘(ℝ, PgmModel) x`.
-/
theorem pgmProj0_add_pgmProj1_apply (x : pgmOpen) (u : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmProj0 x u + pgmProj1 x u = u := by
  (conv_rhs => rw [eq_sum_pgmCoordForm_smul x u]); simp [Fin.sum_univ_four, add_assoc]
theorem pgmProj0_idem (x : pgmOpen) (u : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmProj0 x (pgmProj0 x u) = pgmProj0 x u := by simp
theorem pgmProj1_idem (x : pgmOpen) (u : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmProj1 x (pgmProj1 x u) = pgmProj1 x u := by simp
theorem pgmProj0_pgmProj1 (x : pgmOpen) (u : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmProj0 x (pgmProj1 x u) = 0 := by simp
theorem pgmProj1_pgmProj0 (x : pgmOpen) (u : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmProj1 x (pgmProj0 x u) = 0 := by simp
/-- `pgmProj0` is self-adjoint with respect to `pgmMetric α hα`. -/
theorem pgmMetric_pgmProj0_comm (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmMetric α hα x (pgmProj0 x u) v = pgmMetric α hα x u (pgmProj0 x v) := by
  simp [pgmProj0_apply]; ring
/-- `pgmProj1` is self-adjoint with respect to `pgmMetric α hα`. -/
theorem pgmMetric_pgmProj1_comm (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmMetric α hα x (pgmProj1 x u) v = pgmMetric α hα x u (pgmProj1 x v) := by
  simp [pgmProj1_apply]; ring
theorem pgmMetric_pgmProj1_pgmProj1 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmMetric α hα x (pgmProj1 x u) (pgmProj1 x v) = pgmMetric α hα x (pgmProj1 x u) v := by
  rw [← pgmMetric_pgmProj1_comm, pgmProj1_idem]
/-- Orthogonal splitting `g(pgmProj0 u, pgmProj1 v) = 0` between `V₀` and `V₁`. -/
theorem pgmMetric_pgmProj0_pgmProj1 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmMetric α hα x (pgmProj0 x u) (pgmProj1 x v) = 0 := by simp

private lemma curvatureTensor_pgmCoordVec_upper (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    {i j : Fin 4} (hij : i < j) (k : Fin 4) :
    (pgmMetric α hα).leviCivitaConnection.curvatureTensor x
        (pgmCoordVec i x) (pgmCoordVec j x) (pgmCoordVec k x) =
      ((1 - α ^ 2) / pgmR x ^ 2) • ((pgmMetric α hα x).toBilinForm.wedgeEndo
        (pgmProj1 x (pgmCoordVec i x)) (pgmProj1 x (pgmCoordVec j x)) (pgmCoordVec k x)) := by
  have h1r c : mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ 1 / pgmR y) x (pgmCoordVec c x) =
      if c = 1 then -(1 / pgmR x ^ 2) else 0 :=
    mvfderiv_pgmR_comp (1 / ·) c x (by simpa [one_div] using hasDerivAt_inv (pgmR_ne_zero x))
  have hnr c : mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ -pgmR y * α ^ 2) x (pgmCoordVec c x) =
      if c = 1 then -α ^ 2 else 0 :=
    mvfderiv_pgmR_comp (-· * α ^ 2) c x (by simpa using (hasDerivAt_id (pgmR x)).neg.mul_const _)
  have hcs c : mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ -Real.cos (pgmTheta y) * Real.sin (pgmTheta y)) x
      (pgmCoordVec c x) = if c = 2 then Real.sin (pgmTheta x) ^ 2 - Real.cos (pgmTheta x) ^ 2
      else 0 := mvfderiv_pgmTheta_comp (fun θ ↦ -Real.cos θ * Real.sin θ) c x (by
    convert (Real.hasDerivAt_cos (pgmTheta x)).neg.mul (Real.hasDerivAt_sin (pgmTheta x)) using 1
    simp only [Pi.neg_apply]; ring)
  have hns c : mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ -pgmR y * α ^ 2 * Real.sin (pgmTheta y) ^ 2) x
      (pgmCoordVec c x) = if c = 1 then -α ^ 2 * Real.sin (pgmTheta x) ^ 2 else if c = 2 then
      -2 * pgmR x * α ^ 2 * Real.sin (pgmTheta x) * Real.cos (pgmTheta x) else 0 := by
    have hf1 : MDiffAt (fun y : pgmOpen ↦ -pgmR y * α ^ 2) x :=
      ((contMDiff_pgmR.neg.mul contMDiff_const) x).mdifferentiableAt (by simp)
    have hf2 : MDiffAt (fun y : pgmOpen ↦ Real.sin (pgmTheta y) ^ 2) x :=
      (((Real.contDiff_sin.contMDiff.comp contMDiff_pgmTheta).pow 2) x).mdifferentiableAt
        (by simp)
    have hmul := mvfderiv_mul hf1 hf2
    rw [show (fun y ↦ -pgmR y * α ^ 2 * Real.sin (pgmTheta y) ^ 2) =
        (fun y ↦ -pgmR y * α ^ 2) * (fun y ↦ Real.sin (pgmTheta y) ^ 2) from rfl, hmul]
    simp only [_root_.add_apply, _root_.smul_apply, hnr, smul_eq_mul,
      mvfderiv_pgmTheta_comp (fun θ ↦ Real.sin θ ^ 2) c x
        ((Real.hasDerivAt_sin (pgmTheta x)).pow 2)]
    fin_cases c <;> simp <;> ring
  rw [((pgmMetric α hα).leviCivitaConnection).curvatureTensor_apply x (contMDiff_pgmCoordVec i)
    (contMDiff_pgmCoordVec j) (contMDiff_pgmCoordVec k),
    CovariantDerivative.curvatureOperator_apply, mlieBracket_pgmCoordVec, Pi.zero_apply,
    map_zero, sub_zero, funext (leviCivitaConnection_pgmCoordVec α hα j k),
    funext (leviCivitaConnection_pgmCoordVec α hα i k),
    leviCivitaConnection_sum_smul_pgmCoordVec α hα
      (fun m ↦ (contMDiff_pgmChristoffel α j k m x).mdifferentiableAt (by simp)),
    leviCivitaConnection_sum_smul_pgmCoordVec α hα
      (fun m ↦ (contMDiff_pgmChristoffel α i k m x).mdifferentiableAt (by simp)),
    LinearMap.BilinForm.wedgeEndo_apply, ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearMap.toBilinForm_apply, pgmMetric_apply, pgmMetric_apply]
  apply (pgmCoordBasis x).ext_elem; intro l
  rw [pgmCoordBasis_repr_apply, pgmCoordBasis_repr_apply]
  simp only [leviCivitaConnection_pgmCoordVec, pgmProj1_apply, map_sub, map_sum, map_add, map_smul,
    pgmCoordForm_pgmCoordVec, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  have hr := pgmR_ne_zero x; have hs := sin_pgmTheta_ne_zero x
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals first
    | exact absurd hij (by decide)
    | (fin_cases k <;> fin_cases l <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        simp only [pgmChristoffel, Fin.reduceEq, and_self, and_false, false_and, or_self,
          or_false, false_or, ↓reduceIte, mvfderiv_const, _root_.zero_apply, h1r, hnr,
          mvfderiv_pgmCot, hns, hcs] <;>
        (try simp only [pgmCot_def]) <;>
        first | (ring; done) | (field_simp [hα, hr, hs]; (try simp only [Real.cos_sq']); ring))

/-- Exact `(1, 3)` curvature tensor formula of `pgmMetric α hα`:
`R̃(u, v) = ((1 - α²) / r²) (pgmProj1 u ∧_g pgmProj1 v)`. -/
theorem curvatureTensor_pgmMetric_eq (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection.curvatureTensor x u v =
      ((1 - α ^ 2) / pgmR x ^ 2) •
        ((pgmMetric α hα x).toBilinForm.wedgeEndo (pgmProj1 x u) (pgmProj1 x v)) := by
  let T₁ := (pgmMetric α hα).leviCivitaConnection.curvatureTensor x
  let T₂ := ((1 - α ^ 2) / pgmR x ^ 2) •
    ((((pgmMetric α hα x).toBilinForm.wedgeEndoBilin).comp (pgmProj1 x)).flip.comp
      (pgmProj1 x)).flip
  have hT : T₁ = T₂ := by
    apply (pgmCoordBasis x).ext; intro i; apply (pgmCoordBasis x).ext; intro j
    apply (pgmCoordBasis x).ext; intro k
    simp only [pgmCoordBasis_apply, T₁, T₂, LinearMap.smul_apply, LinearMap.flip_apply,
      LinearMap.comp_apply, LinearMap.BilinForm.wedgeEndoBilin_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact curvatureTensor_pgmCoordVec_upper α hα x hij k
    · simp [CovariantDerivative.curvatureTensor_self, LinearMap.BilinForm.wedgeEndo_self]
    · rw [CovariantDerivative.curvatureTensor_antisymm, LinearMap.neg_apply,
        LinearMap.BilinForm.wedgeEndo_swap, LinearMap.neg_apply, smul_neg,
        curvatureTensor_pgmCoordVec_upper α hα x hji k]
  simpa only [T₁, T₂, LinearMap.smul_apply, LinearMap.flip_apply, LinearMap.comp_apply,
    LinearMap.BilinForm.wedgeEndoBilin_apply] using congrArg (fun L ↦ L u v) hT

/-- Nonvanishing `(1, 3)` curvature component `R̃(∂_θ, ∂_φ) ∂_φ = (1 - α²) sin² θ ∂_θ`. -/
theorem curvatureTensor_pgmCoordVec_two_three_three (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).leviCivitaConnection.curvatureTensor x
        (pgmCoordVec 2 x) (pgmCoordVec 3 x) (pgmCoordVec 3 x) =
      ((1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2) • pgmCoordVec 2 x := by
  simp only [curvatureTensor_pgmMetric_eq, LinearMap.smul_apply,
    LinearMap.BilinForm.wedgeEndo_apply, pgmProj1_apply, pgmCoordForm_pgmCoordVec, Fin.reduceEq,
    ↓reduceIte, one_smul, zero_smul, add_zero, zero_add, ContinuousLinearMap.toBilinForm_apply,
    pgmMetric_pgmCoordVec, sub_zero, smul_smul]
  congr 1; change ((1 - α ^ 2) / pgmR x ^ 2) * (pgmR x ^ 2 * Real.sin (pgmTheta x) ^ 2) = _
  field_simp [pgmR_ne_zero x]
/-- Nonvanishing `(1, 3)` curvature component `R̃(∂_θ, ∂_φ) ∂_θ = -(1 - α²) ∂_φ`. -/
theorem curvatureTensor_pgmCoordVec_two_three_two (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).leviCivitaConnection.curvatureTensor x
        (pgmCoordVec 2 x) (pgmCoordVec 3 x) (pgmCoordVec 2 x) =
      -(1 - α ^ 2) • pgmCoordVec 3 x := by
  simp only [curvatureTensor_pgmMetric_eq, LinearMap.smul_apply,
    LinearMap.BilinForm.wedgeEndo_apply, pgmProj1_apply, pgmCoordForm_pgmCoordVec, Fin.reduceEq,
    ↓reduceIte, one_smul, zero_smul, add_zero, zero_add, ContinuousLinearMap.toBilinForm_apply,
    pgmMetric_pgmCoordVec, zero_sub, smul_neg, smul_smul, neg_smul]
  congr 2; change ((1 - α ^ 2) / pgmR x ^ 2) * pgmR x ^ 2 = _; field_simp [pgmR_ne_zero x]
/-- Lowered `(0, 4)` Riemann tensor formula on `(pgmOpen, pgmMetric α hα)` via `pgmProj1`. -/
theorem riemannTensor_pgmMetric_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v w z : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x u v w z =
      ((1 - α ^ 2) / pgmR x ^ 2) *
        (pgmMetric α hα x (pgmProj1 x v) w * pgmMetric α hα x (pgmProj1 x u) z -
          pgmMetric α hα x (pgmProj1 x u) w * pgmMetric α hα x (pgmProj1 x v) z) := by
  simp only [ContMDiffNondegenerateMetric.riemannTensor_apply, curvatureTensor_pgmMetric_eq,
    LinearMap.smul_apply, LinearMap.BilinForm.wedgeEndo_apply,
    ContinuousLinearMap.toBilinForm_apply, map_smul, map_sub, _root_.smul_apply,
    _root_.sub_apply, smul_eq_mul]
/-- Nonvanishing `(0, 4)` Riemann component `R(∂_θ, ∂_φ, ∂_θ, ∂_φ) = -(1 - α²) r² sin² θ`. -/
theorem riemannTensor_pgmCoordVec_two_three (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x
        (pgmCoordVec 2 x) (pgmCoordVec 3 x) (pgmCoordVec 2 x) (pgmCoordVec 3 x) =
      -(1 - α ^ 2) * pgmR x ^ 2 * Real.sin (pgmTheta x) ^ 2 := by
  simp only [ContMDiffNondegenerateMetric.riemannTensor_apply,
    curvatureTensor_pgmCoordVec_two_three_two, neg_smul, map_neg, map_smul, _root_.neg_apply,
    _root_.smul_apply, smul_eq_mul, pgmMetric_apply, pgmCoordForm_pgmCoordVec, Fin.reduceEq,
    ↓reduceIte]
  ring
/-- At `pgmEquatorialPt` for `α² ≠ 1`, `R(∂_θ, ∂_φ, ∂_θ, ∂_φ)` has the opposite sign to
`-r² (-1 + α²) sin² θ`. -/
theorem riemannTensor_pgmCoordVec_two_three_ne_paper_display {α : ℝ} (hα : α ≠ 0)
    (hα1 : α ^ 2 ≠ 1) :
    (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection pgmEquatorialPt
        (pgmCoordVec 2 pgmEquatorialPt) (pgmCoordVec 3 pgmEquatorialPt)
        (pgmCoordVec 2 pgmEquatorialPt) (pgmCoordVec 3 pgmEquatorialPt) ≠
      -pgmR pgmEquatorialPt ^ 2 * (-1 + α ^ 2) * Real.sin (pgmTheta pgmEquatorialPt) ^ 2 := by
  rw [riemannTensor_pgmCoordVec_two_three, pgmR_equatorialPt, sin_pgmTheta_equatorialPt]
  intro heq; apply hα1; linarith
/-- Exact Ricci tensor formula on `(pgmOpen, pgmMetric α hα)`:
`S(u, v) = ((1 - α²) / r²) g(pgmProj1 u, pgmProj1 v)`. -/
theorem ricciTensor_pgmMetric_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection.ricciTensor x u v =
      ((1 - α ^ 2) / pgmR x ^ 2) * pgmMetric α hα x (pgmProj1 x u) (pgmProj1 x v) := by
  rw [((pgmMetric α hα).leviCivitaConnection).ricciTensor_eq_sum x (pgmCoordBasis x) u v,
    Fin.sum_univ_four]
  simp only [pgmCoordBasis_apply, pgmCoordBasis_repr_apply, curvatureTensor_pgmMetric_eq,
    LinearMap.smul_apply, LinearMap.BilinForm.wedgeEndo_apply,
    ContinuousLinearMap.toBilinForm_apply, pgmMetric_apply]
  simp only [pgmProj1_apply, map_smul, map_sub, map_add, pgmCoordForm_pgmCoordVec, Fin.reduceEq,
    ↓reduceIte, smul_eq_mul]; ring
theorem ricciTensor_pgmCoordVec_two_two (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).leviCivitaConnection.ricciTensor x (pgmCoordVec 2 x) (pgmCoordVec 2 x) =
      1 - α ^ 2 := by
  simp only [ricciTensor_pgmMetric_apply, pgmProj1_apply, pgmCoordForm_pgmCoordVec, Fin.reduceEq,
    ↓reduceIte, one_smul, zero_smul, add_zero, pgmMetric_pgmCoordVec]
  change ((1 - α ^ 2) / pgmR x ^ 2) * pgmR x ^ 2 = _; field_simp [pgmR_ne_zero x]
theorem ricciTensor_pgmCoordVec_three_three (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).leviCivitaConnection.ricciTensor x (pgmCoordVec 3 x) (pgmCoordVec 3 x) =
      (1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 := by
  simp only [ricciTensor_pgmMetric_apply, pgmProj1_apply, pgmCoordForm_pgmCoordVec, Fin.reduceEq,
    ↓reduceIte, one_smul, zero_smul, zero_add, pgmMetric_pgmCoordVec]
  change ((1 - α ^ 2) / pgmR x ^ 2) * (pgmR x ^ 2 * Real.sin (pgmTheta x) ^ 2) = _
  field_simp [pgmR_ne_zero x]
theorem ricciTensor_pgmCoordVec_zero_left (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection.ricciTensor x (pgmCoordVec 0 x) v = 0 := by
  rw [ricciTensor_pgmMetric_apply]; simp
theorem ricciTensor_pgmCoordVec_one_left (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection.ricciTensor x (pgmCoordVec 1 x) v = 0 := by
  rw [ricciTensor_pgmMetric_apply]; simp
/-- Exact Ricci operator formula `ricciOp = ((1 - α²) / r²) • pgmProj1`. -/
theorem ricciOp_pgmMetric_eq (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).ricciOp (pgmMetric α hα).leviCivitaConnection x =
      ((1 - α ^ 2) / pgmR x ^ 2) • pgmProj1 x := by
  symm; rw [ContMDiffNondegenerateMetric.ricciOp_def, LinearMap.BilinForm.eq_metricOp_iff]
  intro u v; simp only [ContinuousLinearMap.toBilinForm_apply, LinearMap.smul_apply, map_smul,
    smul_eq_mul, ricciTensor_pgmMetric_apply, pgmMetric_pgmProj1_pgmProj1]
/-- Exact scalar curvature of `(pgmOpen, pgmMetric α hα)`: `κ = 2 (1 - α²) / r²`. -/
theorem scalarCurvature_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).scalarCurvature (pgmMetric α hα).leviCivitaConnection x =
      2 * (1 - α ^ 2) / pgmR x ^ 2 := by
  rw [ContMDiffNondegenerateMetric.scalarCurvature_eq_trace_ricciOp, ricciOp_pgmMetric_eq,
    map_smul, smul_eq_mul, LinearMap.trace_eq_matrix_trace ℝ (pgmCoordBasis x), Matrix.trace,
    Fin.sum_univ_four]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, pgmCoordBasis_apply, pgmProj1_apply,
    map_add, map_smul, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, Finsupp.coe_add,
    Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pgmCoordBasis_repr_apply]; ring
end
end Papers.arxiv_2301_04897
