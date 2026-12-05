/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekun Yang, Xiao Zhang, "Geodesics on
   metrics of Eguchi-Hanson type", arXiv:2305.18621 (v1), https://arxiv.org/abs/2305.18621v1, DOI:
   https://doi.org/10.1140/epjc/s10052-023-11762-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_18621/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Metrics of Eguchi-Hanson Type and Cartan-Maurer Forms

This module formalizes the Cartan-Maurer one-forms on $\mathrm{SU}(2) \cong S^3$, the radial
potential functions for Ricci-flat and scalar-flat metrics of Eguchi-Hanson type, the smooth
Riemannian manifold structure on the coordinate chart domain, and the coordinate metric and inverse
metric matrices.

## Main declarations

* `Papers.arxiv_2305_18621.CoordSpace`, `Papers.arxiv_2305_18621.coordBasis`: four-dimensional
  Euclidean coordinate space `(r, θ, φ, ψ)` and its standard orthonormal basis.
* `Papers.arxiv_2305_18621.maurerCartanOne`, `Papers.arxiv_2305_18621.maurerCartanTwo`,
  `Papers.arxiv_2305_18621.maurerCartanThree`: the Cartan-Maurer one-forms `σ₁, σ₂, σ₃`, with
  exterior derivative identities `mextDeriv_maurerCartanOne`, `mextDeriv_maurerCartanTwo`, and
  `mextDeriv_maurerCartanThree`.
* `Papers.arxiv_2305_18621.ricciFlatPotential`,
  `Papers.arxiv_2305_18621.scalarFlatPotential`: the Ricci-flat and scalar-flat Eguchi-Hanson
  potential functions, together with `scalarFlat_quartic_factorization` and positivity lemmas.
* `Papers.arxiv_2305_18621.EguchiHansonDomain`, `Papers.arxiv_2305_18621.eguchiHansonMetric`,
  `Papers.arxiv_2305_18621.EguchiHansonSpace`, `Papers.arxiv_2305_18621.scalarFlatSpace`,
  `Papers.arxiv_2305_18621.ricciFlatSpace`: the open coordinate manifold and smooth Riemannian
  metric of Eguchi-Hanson type.
* `Papers.arxiv_2305_18621.eguchiHansonMetricMatrix`,
  `Papers.arxiv_2305_18621.eguchiHansonInvMetricMatrix`: the coordinate metric and inverse
  metric components.

## Source correspondence

* Section 2 of `arXiv:2305.18621v1`: Cartan-Maurer one-forms (`σ₁, σ₂, σ₃`), metric `\ref{EH-0}`,
  Ricci-flat potential `\ref{EH-}`, scalar-flat potential `\ref{f0}`, quartic factorization, and
  coordinate metric components `g_{ij}` and `g^{ij}`.

## Formalization Notes

* None in Section 2.
-/

public section

noncomputable section

open Bundle Manifold Real Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2305_18621

/-! ### Coordinate Space and Basis -/

/-- Four-dimensional Euclidean coordinate space with coordinates `(r, θ, φ, ψ)`. -/
abbrev CoordSpace : Type := EuclideanSpace ℝ (Fin 4)

/-- Smooth model with corners on `CoordSpace`. -/
abbrev coordModel : ModelWithCorners ℝ CoordSpace CoordSpace := 𝓘(ℝ, CoordSpace)

/-- Standard coordinate basis `(∂_r, ∂_θ, ∂_φ, ∂_ψ)` of `CoordSpace`. -/
def coordBasis : Module.Basis (Fin 4) ℝ CoordSpace :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

@[simp]
theorem coordBasis_repr (x : CoordSpace) (i : Fin 4) : coordBasis.repr x i = x i :=
  (rfl)

@[simp]
theorem coordBasis_apply (i j : Fin 4) : coordBasis i j = if i.1 = j.1 then (1 : ℝ) else 0 := by
  simp [coordBasis, EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.ext_iff, eq_comm]

/-- Radial coordinate `r = x 0`. -/
def coordR (x : CoordSpace) : ℝ := x 0

/-- Polar angle coordinate `θ = x 1`. -/
def coordTheta (x : CoordSpace) : ℝ := x 1

/-- Azimuthal angle coordinate `φ = x 2`. -/
def coordPhi (x : CoordSpace) : ℝ := x 2

/-- Hopf fiber angle coordinate `ψ = x 3`. -/
def coordPsi (x : CoordSpace) : ℝ := x 3

@[simp] theorem coordR_def (x : CoordSpace) : coordR x = x 0 := (rfl)
@[simp] theorem coordTheta_def (x : CoordSpace) : coordTheta x = x 1 := (rfl)
@[simp] theorem coordPhi_def (x : CoordSpace) : coordPhi x = x 2 := (rfl)
@[simp] theorem coordPsi_def (x : CoordSpace) : coordPsi x = x 3 := (rfl)

/-- Construct a point of `CoordSpace` from `(r, θ, φ, ψ)`. -/
def mkCoord (r θ φ ψ : ℝ) : CoordSpace :=
  !₂[r, θ, φ, ψ]

/-- Unfolding lemma for `mkCoord`. -/
theorem mkCoord_def (r θ φ ψ : ℝ) : mkCoord r θ φ ψ = !₂[r, θ, φ, ψ] := (rfl)

@[simp] theorem mkCoord_zero (r θ φ ψ : ℝ) : mkCoord r θ φ ψ 0 = r := (rfl)
@[simp] theorem mkCoord_one (r θ φ ψ : ℝ) : mkCoord r θ φ ψ 1 = θ := (rfl)
@[simp] theorem mkCoord_two (r θ φ ψ : ℝ) : mkCoord r θ φ ψ 2 = φ := (rfl)
@[simp] theorem mkCoord_three (r θ φ ψ : ℝ) : mkCoord r θ φ ψ 3 = ψ := (rfl)

private def coordCLM (i : Fin 4) : CoordSpace →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
private theorem coordCLM_apply (i : Fin 4) (x : CoordSpace) : coordCLM i x = x i :=
  (rfl)

private theorem hasFDerivAt_coord (i : Fin 4) (x : CoordSpace) :
    HasFDerivAt (fun y : CoordSpace ↦ y i) (coordCLM i) x :=
  (coordCLM i).hasFDerivAt

private def coordOneFormVec (i : Fin 4) : CoordSpace [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ CoordSpace ℝ (0 : Fin 1) (coordCLM i)

@[simp]
private theorem coordOneFormVec_apply (i : Fin 4) (v : Fin 1 → CoordSpace) :
    coordOneFormVec i v = (v 0) i :=
  ContinuousAlternatingMap.ofSubsingleton_apply_apply ..

/-! ### Cartan-Maurer One-Forms and Exterior Derivatives -/

private def maurerCartanOneFun (x : CoordSpace) : CoordSpace [⋀^Fin 1]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (sin (x 3) • coordOneFormVec 1 - (sin (x 1) * cos (x 3)) • coordOneFormVec 2)

private def maurerCartanTwoFun (x : CoordSpace) : CoordSpace [⋀^Fin 1]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((-cos (x 3)) • coordOneFormVec 1 - (sin (x 1) * sin (x 3)) • coordOneFormVec 2)

private def maurerCartanThreeFun (x : CoordSpace) : CoordSpace [⋀^Fin 1]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (coordOneFormVec 3 + cos (x 1) • coordOneFormVec 2)

/-- First Cartan-Maurer one-form `σ₁ = (1 / 2) * (sin ψ dθ - sin θ cos ψ dφ)`. -/
def maurerCartanOne : RoughForm coordModel CoordSpace ℝ 1 :=
  maurerCartanOneFun

/-- Second Cartan-Maurer one-form `σ₂ = (1 / 2) * (-cos ψ dθ - sin θ sin ψ dφ)`. -/
def maurerCartanTwo : RoughForm coordModel CoordSpace ℝ 1 :=
  maurerCartanTwoFun

/-- Third Cartan-Maurer one-form `σ₃ = (1 / 2) * (dψ + cos θ dφ)`. -/
def maurerCartanThree : RoughForm coordModel CoordSpace ℝ 1 :=
  maurerCartanThreeFun

@[simp]
private theorem maurerCartanOneFun_apply (x : CoordSpace) (v : Fin 1 → CoordSpace) :
    maurerCartanOneFun x v =
      (1 / 2 : ℝ) * (sin (x 3) * (v 0) 1 - sin (x 1) * cos (x 3) * (v 0) 2) := by
  simp [maurerCartanOneFun]

@[simp]
private theorem maurerCartanTwoFun_apply (x : CoordSpace) (v : Fin 1 → CoordSpace) :
    maurerCartanTwoFun x v =
      (1 / 2 : ℝ) * (-cos (x 3) * (v 0) 1 - sin (x 1) * sin (x 3) * (v 0) 2) := by
  simp [maurerCartanTwoFun]

@[simp]
private theorem maurerCartanThreeFun_apply (x : CoordSpace) (v : Fin 1 → CoordSpace) :
    maurerCartanThreeFun x v = (1 / 2 : ℝ) * ((v 0) 3 + cos (x 1) * (v 0) 2) := by
  simp [maurerCartanThreeFun]
  ring

@[simp]
theorem maurerCartanOne_apply (x : CoordSpace) (v : Fin 1 → TangentSpace coordModel x) :
    maurerCartanOne x v =
      (1 / 2 : ℝ) * (sin (x 3) * coordTheta (v 0) -
        sin (x 1) * cos (x 3) * coordPhi (v 0)) :=
  maurerCartanOneFun_apply x v

@[simp]
theorem maurerCartanTwo_apply (x : CoordSpace) (v : Fin 1 → TangentSpace coordModel x) :
    maurerCartanTwo x v =
      (1 / 2 : ℝ) * (-cos (x 3) * coordTheta (v 0) -
        sin (x 1) * sin (x 3) * coordPhi (v 0)) :=
  maurerCartanTwoFun_apply x v

@[simp]
theorem maurerCartanThree_apply (x : CoordSpace) (v : Fin 1 → TangentSpace coordModel x) :
    maurerCartanThree x v =
      (1 / 2 : ℝ) * (coordPsi (v 0) + cos (x 1) * coordPhi (v 0)) :=
  maurerCartanThreeFun_apply x v

private theorem differentiable_maurerCartanOneFun : Differentiable ℝ maurerCartanOneFun := by
  unfold maurerCartanOneFun
  refine Differentiable.const_smul ?_ (1 / 2 : ℝ)
  refine Differentiable.sub ?_ ?_
  · exact (differentiable_sin.comp (coordCLM 3).differentiable).smul (differentiable_const _)
  · exact ((differentiable_sin.comp (coordCLM 1).differentiable).mul
      (differentiable_cos.comp (coordCLM 3).differentiable)).smul (differentiable_const _)

private theorem differentiable_maurerCartanTwoFun : Differentiable ℝ maurerCartanTwoFun := by
  unfold maurerCartanTwoFun
  refine Differentiable.const_smul ?_ (1 / 2 : ℝ)
  refine Differentiable.sub ?_ ?_
  · exact (differentiable_cos.comp (coordCLM 3).differentiable).neg.smul (differentiable_const _)
  · exact ((differentiable_sin.comp (coordCLM 1).differentiable).mul
      (differentiable_sin.comp (coordCLM 3).differentiable)).smul (differentiable_const _)

private theorem differentiable_maurerCartanThreeFun : Differentiable ℝ maurerCartanThreeFun := by
  unfold maurerCartanThreeFun
  refine Differentiable.const_smul ?_ (1 / 2 : ℝ)
  exact (differentiable_const _).add
    ((differentiable_cos.comp (coordCLM 1).differentiable).smul (differentiable_const _))

private theorem fderiv_maurerCartanOneFun_apply (x w : CoordSpace) :
    fderiv ℝ (fun y ↦ maurerCartanOneFun y (fun _ ↦ w)) x =
      (1 / 2 : ℝ) •
        ((w 1 * cos (x 3) + w 2 * sin (x 1) * sin (x 3)) • coordCLM 3 -
          (w 2 * cos (x 1) * cos (x 3)) • coordCLM 1) := by
  have h1 : HasFDerivAt (fun y : CoordSpace ↦ sin (y 3)) (cos (x 3) • coordCLM 3) x := by
    refine ((hasDerivAt_sin (x 3)).comp_hasFDerivAt x (hasFDerivAt_coord 3 x)).congr_fderiv ?_
    ext u; simp [smul_eq_mul]
  have ha : HasFDerivAt (fun y : CoordSpace ↦ sin (y 1)) (cos (x 1) • coordCLM 1) x := by
    refine ((hasDerivAt_sin (x 1)).comp_hasFDerivAt x (hasFDerivAt_coord 1 x)).congr_fderiv ?_
    ext u; simp [smul_eq_mul]
  have hb : HasFDerivAt (fun y : CoordSpace ↦ cos (y 3)) ((-sin (x 3)) • coordCLM 3) x := by
    refine ((hasDerivAt_cos (x 3)).comp_hasFDerivAt x (hasFDerivAt_coord 3 x)).congr_fderiv ?_
    ext u; simp [smul_eq_mul]
  have hcomb : HasFDerivAt (fun y : CoordSpace ↦ maurerCartanOneFun y (fun _ ↦ w))
      ((1 / 2 : ℝ) •
        ((w 1 * cos (x 3) + w 2 * sin (x 1) * sin (x 3)) • coordCLM 3 -
          (w 2 * cos (x 1) * cos (x 3)) • coordCLM 1)) x := by
    have hfun : (fun y : CoordSpace ↦ maurerCartanOneFun y (fun _ ↦ w)) =
        fun y : CoordSpace ↦ (1 / 2 : ℝ) * (sin (y 3) * w 1 - sin (y 1) * cos (y 3) * w 2) := by
      funext y
      exact maurerCartanOneFun_apply y (fun _ ↦ w)
    rw [hfun]
    refine ((h1.mul_const (w 1)).sub ((ha.mul hb).mul_const (w 2))).const_mul
      (1 / 2 : ℝ) |>.congr_fderiv ?_
    ext u
    simp [coordCLM_apply]
    ring
  exact hcomb.fderiv

private theorem fderiv_maurerCartanTwoFun_apply (x w : CoordSpace) :
    fderiv ℝ (fun y ↦ maurerCartanTwoFun y (fun _ ↦ w)) x =
      (1 / 2 : ℝ) •
        ((w 1 * sin (x 3) - w 2 * sin (x 1) * cos (x 3)) • coordCLM 3 -
          (w 2 * cos (x 1) * sin (x 3)) • coordCLM 1) := by
  have h1 : HasFDerivAt (fun y : CoordSpace ↦ -cos (y 3)) (sin (x 3) • coordCLM 3) x := by
    refine ((hasDerivAt_cos (x 3)).neg.comp_hasFDerivAt x (hasFDerivAt_coord 3 x)).congr_fderiv ?_
    ext u; simp [smul_eq_mul]
  have ha : HasFDerivAt (fun y : CoordSpace ↦ sin (y 1)) (cos (x 1) • coordCLM 1) x := by
    refine ((hasDerivAt_sin (x 1)).comp_hasFDerivAt x (hasFDerivAt_coord 1 x)).congr_fderiv ?_
    ext u; simp [smul_eq_mul]
  have hb : HasFDerivAt (fun y : CoordSpace ↦ sin (y 3)) (cos (x 3) • coordCLM 3) x := by
    refine ((hasDerivAt_sin (x 3)).comp_hasFDerivAt x (hasFDerivAt_coord 3 x)).congr_fderiv ?_
    ext u; simp [smul_eq_mul]
  have hcomb : HasFDerivAt (fun y : CoordSpace ↦ maurerCartanTwoFun y (fun _ ↦ w))
      ((1 / 2 : ℝ) •
        ((w 1 * sin (x 3) - w 2 * sin (x 1) * cos (x 3)) • coordCLM 3 -
          (w 2 * cos (x 1) * sin (x 3)) • coordCLM 1)) x := by
    have hfun : (fun y : CoordSpace ↦ maurerCartanTwoFun y (fun _ ↦ w)) =
        fun y : CoordSpace ↦ (1 / 2 : ℝ) * (-cos (y 3) * w 1 - sin (y 1) * sin (y 3) * w 2) := by
      funext y
      exact maurerCartanTwoFun_apply y (fun _ ↦ w)
    rw [hfun]
    refine ((h1.mul_const (w 1)).sub ((ha.mul hb).mul_const (w 2))).const_mul
      (1 / 2 : ℝ) |>.congr_fderiv ?_
    ext u
    simp [coordCLM_apply]
    ring
  exact hcomb.fderiv

private theorem fderiv_maurerCartanThreeFun_apply (x w : CoordSpace) :
    fderiv ℝ (fun y ↦ maurerCartanThreeFun y (fun _ ↦ w)) x =
      (-(1 / 2 : ℝ) * w 2 * sin (x 1)) • coordCLM 1 := by
  have h1 : HasFDerivAt (fun y : CoordSpace ↦ cos (y 1)) ((-sin (x 1)) • coordCLM 1) x := by
    refine ((hasDerivAt_cos (x 1)).comp_hasFDerivAt x (hasFDerivAt_coord 1 x)).congr_fderiv ?_
    ext u; simp [smul_eq_mul]
  have hcomb : HasFDerivAt (fun y : CoordSpace ↦ maurerCartanThreeFun y (fun _ ↦ w))
      ((-(1 / 2 : ℝ) * w 2 * sin (x 1)) • coordCLM 1) x := by
    have hfun : (fun y : CoordSpace ↦ maurerCartanThreeFun y (fun _ ↦ w)) =
        fun y : CoordSpace ↦ (1 / 2 : ℝ) * (w 3 + cos (y 1) * w 2) := by
      funext y
      exact maurerCartanThreeFun_apply y (fun _ ↦ w)
    rw [hfun]
    refine ((hasFDerivAt_const (w 3) x).add (h1.mul_const (w 2))).const_mul
      (1 / 2 : ℝ) |>.congr_fderiv ?_
    ext u
    simp [coordCLM_apply]
    ring
  exact hcomb.fderiv

/-- First Cartan-Maurer structural equation: `dσ₁ = 2 σ₂ ∧ σ₃`. -/
theorem mextDeriv_maurerCartanOne :
    mextDeriv maurerCartanOne = (2 : ℝ) • maurerCartanTwo.wedge maurerCartanThree := by
  funext x
  ext v
  rw [show v = ![v 0, v 1] by funext i; fin_cases i <;> rfl]
  rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, TauCeti.RoughForm.wedge_apply_one_one,
    maurerCartanTwo_apply, maurerCartanThree_apply, maurerCartanTwo_apply, maurerCartanThree_apply]
  refine (congrArg (fun A ↦ A ![v 0, v 1]) (TauCeti.mextDeriv_eq_extDeriv maurerCartanOne x)).trans
    ?_
  let w0 : CoordSpace := v 0
  let w1 : CoordSpace := v 1
  change extDeriv maurerCartanOneFun x ![w0, w1] =
    (2 : ℝ) •
      ((1 / 2) * (-cos (x 3) * w0 1 - sin (x 1) * sin (x 3) * w0 2) *
        ((1 / 2) * (w1 3 + cos (x 1) * w1 2)) -
        (1 / 2) * (-cos (x 3) * w1 1 - sin (x 1) * sin (x 3) * w1 2) *
          ((1 / 2) * (w0 3 + cos (x 1) * w0 2)))
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt (differentiable_maurerCartanOneFun x),
    fderiv_maurerCartanOneFun_apply, fderiv_maurerCartanOneFun_apply]
  simp [smul_eq_mul]
  ring

/-- Second Cartan-Maurer structural equation: `dσ₂ = 2 σ₃ ∧ σ₁`. -/
theorem mextDeriv_maurerCartanTwo :
    mextDeriv maurerCartanTwo = (2 : ℝ) • maurerCartanThree.wedge maurerCartanOne := by
  funext x
  ext v
  rw [show v = ![v 0, v 1] by funext i; fin_cases i <;> rfl]
  rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, TauCeti.RoughForm.wedge_apply_one_one,
    maurerCartanThree_apply, maurerCartanOne_apply, maurerCartanThree_apply, maurerCartanOne_apply]
  refine (congrArg (fun A ↦ A ![v 0, v 1]) (TauCeti.mextDeriv_eq_extDeriv maurerCartanTwo x)).trans
    ?_
  let w0 : CoordSpace := v 0
  let w1 : CoordSpace := v 1
  change extDeriv maurerCartanTwoFun x ![w0, w1] =
    (2 : ℝ) •
      ((1 / 2) * (w0 3 + cos (x 1) * w0 2) *
        ((1 / 2) * (sin (x 3) * w1 1 - sin (x 1) * cos (x 3) * w1 2)) -
        (1 / 2) * (w1 3 + cos (x 1) * w1 2) *
          ((1 / 2) * (sin (x 3) * w0 1 - sin (x 1) * cos (x 3) * w0 2)))
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt (differentiable_maurerCartanTwoFun x),
    fderiv_maurerCartanTwoFun_apply, fderiv_maurerCartanTwoFun_apply]
  simp [smul_eq_mul]
  ring

/-- Third Cartan-Maurer structural equation: `dσ₃ = 2 σ₁ ∧ σ₂`. -/
theorem mextDeriv_maurerCartanThree :
    mextDeriv maurerCartanThree = (2 : ℝ) • maurerCartanOne.wedge maurerCartanTwo := by
  funext x
  ext v
  rw [show v = ![v 0, v 1] by funext i; fin_cases i <;> rfl]
  rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, TauCeti.RoughForm.wedge_apply_one_one,
    maurerCartanOne_apply, maurerCartanTwo_apply, maurerCartanOne_apply, maurerCartanTwo_apply]
  refine (congrArg (fun A ↦ A ![v 0, v 1])
    (TauCeti.mextDeriv_eq_extDeriv maurerCartanThree x)).trans ?_
  let w0 : CoordSpace := v 0
  let w1 : CoordSpace := v 1
  change extDeriv maurerCartanThreeFun x ![w0, w1] =
    (2 : ℝ) •
      ((1 / 2) * (sin (x 3) * w0 1 - sin (x 1) * cos (x 3) * w0 2) *
        ((1 / 2) * (-cos (x 3) * w1 1 - sin (x 1) * sin (x 3) * w1 2)) -
        (1 / 2) * (sin (x 3) * w1 1 - sin (x 1) * cos (x 3) * w1 2) *
          ((1 / 2) * (-cos (x 3) * w0 1 - sin (x 1) * sin (x 3) * w0 2)))
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt (differentiable_maurerCartanThreeFun x),
    fderiv_maurerCartanThreeFun_apply, fderiv_maurerCartanThreeFun_apply]
  simp only [smul_apply, coordCLM_apply, smul_eq_mul]
  have htrig : sin (x 3) ^ 2 + cos (x 3) ^ 2 = 1 := sin_sq_add_cos_sq (x 3)
  calc
    -(1 / 2 : ℝ) * w1 2 * sin (x 1) * w0 1 - (-(1 / 2 : ℝ) * w0 2 * sin (x 1) * w1 1)
      = -(1 / 2 : ℝ) * sin (x 1) * 1 * (w0 1 * w1 2 - w1 1 * w0 2) := by ring
    _ = -(1 / 2 : ℝ) * sin (x 1) * (sin (x 3) ^ 2 + cos (x 3) ^ 2) *
          (w0 1 * w1 2 - w1 1 * w0 2) := by rw [htrig]
    _ = _ := by ring

/-! ### Potential Functions and Coordinate Domains -/

/-- Ricci-flat Eguchi-Hanson radial potential `f(r) = 1 - B / r⁴`. -/
def ricciFlatPotential (B r : ℝ) : ℝ :=
  1 - B / r ^ 4

@[simp]
theorem ricciFlatPotential_def (B r : ℝ) :
    ricciFlatPotential B r = 1 - B / r ^ 4 :=
  (rfl)

/-- Parameter `A = -((n - 2) / 2) * √(B / (n - 1))` in the scalar-flat potential. -/
def scalarFlatCoeffA (n : ℕ) (B : ℝ) : ℝ :=
  -(((n : ℝ) - 2) / 2) * √(B / ((n : ℝ) - 1))

/-- Unfolding lemma for `scalarFlatCoeffA`. -/
theorem scalarFlatCoeffA_def (n : ℕ) (B : ℝ) :
    scalarFlatCoeffA n B = -(((n : ℝ) - 2) / 2) * √(B / ((n : ℝ) - 1)) := (rfl)

/-- Scalar-flat Eguchi-Hanson-type radial potential `f(r) = 1 - 2A / r² - B / r⁴`. -/
def scalarFlatPotential (n : ℕ) (B r : ℝ) : ℝ :=
  1 - 2 * scalarFlatCoeffA n B / r ^ 2 - B / r ^ 4

/-- Unfolding lemma for `scalarFlatPotential`. -/
theorem scalarFlatPotential_def (n : ℕ) (B r : ℝ) :
    scalarFlatPotential n B r = 1 - 2 * scalarFlatCoeffA n B / r ^ 2 - B / r ^ 4 := (rfl)

/-- Removable singularity radius `r₀ = (B / (n - 1))^(1/4)` for scalar-flat metrics. -/
def scalarFlatRadius (n : ℕ) (B : ℝ) : ℝ :=
  (B / ((n : ℝ) - 1)) ^ ((1 : ℝ) / 4)

/-- Unfolding lemma for `scalarFlatRadius`. -/
theorem scalarFlatRadius_def (n : ℕ) (B : ℝ) :
    scalarFlatRadius n B = (B / ((n : ℝ) - 1)) ^ ((1 : ℝ) / 4) := (rfl)

/-- Removable singularity radius `B^(1/4)` for Ricci-flat Eguchi-Hanson metrics. -/
def ricciFlatRadius (B : ℝ) : ℝ :=
  B ^ ((1 : ℝ) / 4)

/-- Unfolding lemma for `ricciFlatRadius`. -/
theorem ricciFlatRadius_def (B : ℝ) : ricciFlatRadius B = B ^ ((1 : ℝ) / 4) := (rfl)

/-- For `n = 2`, `scalarFlatCoeffA 2 B = 0`. -/
@[simp]
theorem scalarFlatCoeffA_two (B : ℝ) : scalarFlatCoeffA 2 B = 0 := by
  simp [scalarFlatCoeffA]

/-- For `n = 2`, the scalar-flat potential reduces to the Ricci-flat Eguchi-Hanson potential. -/
@[simp]
theorem ricciFlatPotential_eq_scalarFlatPotential (B r : ℝ) :
    scalarFlatPotential 2 B r = ricciFlatPotential B r := by
  simp [scalarFlatPotential, ricciFlatPotential]

/-- For `n = 2`, `scalarFlatRadius 2 B = ricciFlatRadius B`. -/
@[simp]
theorem scalarFlatRadius_two (B : ℝ) : scalarFlatRadius 2 B = ricciFlatRadius B := by
  simp [scalarFlatRadius, ricciFlatRadius]
  norm_num

/-- For `n ≥ 2` and `B > 0`, `scalarFlatRadius n B` is strictly positive. -/
theorem scalarFlatRadius_pos {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B) :
    0 < scalarFlatRadius n B := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  exact rpow_pos_of_pos (div_pos hB hn1) _

/-- For `B > 0`, `ricciFlatRadius B` is strictly positive. -/
theorem ricciFlatRadius_pos {B : ℝ} (hB : 0 < B) : 0 < ricciFlatRadius B :=
  rpow_pos_of_pos hB _

/-- `(scalarFlatRadius n B) ^ 2 = √(B / (n - 1))` for `B ≥ 0` and `n ≥ 2`. -/
theorem scalarFlatRadius_sq {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 ≤ B) :
    scalarFlatRadius n B ^ 2 = √(B / ((n : ℝ) - 1)) := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hx : 0 ≤ B / ((n : ℝ) - 1) := div_nonneg hB hn1
  rw [scalarFlatRadius, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx]
  norm_num

/-- `(scalarFlatRadius n B) ^ 4 = B / (n - 1)` for `B ≥ 0` and `n ≥ 2`. -/
theorem scalarFlatRadius_pow_four {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 ≤ B) :
    scalarFlatRadius n B ^ 4 = B / ((n : ℝ) - 1) := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, scalarFlatRadius_sq hn hB, sq_sqrt (div_nonneg hB hn1)]

/-- `(ricciFlatRadius B) ^ 4 = B` for `B ≥ 0`. -/
theorem ricciFlatRadius_pow_four {B : ℝ} (hB : 0 ≤ B) : ricciFlatRadius B ^ 4 = B := by
  have h := scalarFlatRadius_pow_four (n := 2) le_rfl hB
  rw [scalarFlatRadius_two] at h
  linarith

/-- `(ricciFlatRadius B) ^ 2 = √B` for `B ≥ 0`. -/
theorem ricciFlatRadius_sq {B : ℝ} (hB : 0 ≤ B) : ricciFlatRadius B ^ 2 = √B := by
  have h := scalarFlatRadius_sq (n := 2) le_rfl hB
  rw [scalarFlatRadius_two, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, div_one] at h
  exact h

/-- Quartic factorization identity for `scalarFlatPotential`:
`r⁴ - 2 A r² - B = (r² - √(B / (n - 1))) * (r² + √((n - 1) * B))`. -/
theorem scalarFlat_quartic_factorization {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 ≤ B) (r : ℝ) :
    r ^ 4 - 2 * scalarFlatCoeffA n B * r ^ 2 - B =
      (r ^ 2 - √(B / ((n : ℝ) - 1))) * (r ^ 2 + √(((n : ℝ) - 1) * B)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hprod : √(B / ((n : ℝ) - 1)) * √(((n : ℝ) - 1) * B) = B := by
    rw [← sqrt_mul (div_nonneg hB hn1.le)]
    have heq : B / ((n : ℝ) - 1) * (((n : ℝ) - 1) * B) = B ^ 2 := by
      field_simp [hn1.ne']
    rw [heq, sqrt_sq hB]
  have hdiff : √(((n : ℝ) - 1) * B) - √(B / ((n : ℝ) - 1)) = -2 * scalarFlatCoeffA n B := by
    have hmul : √(((n : ℝ) - 1) * B) = ((n : ℝ) - 1) * √(B / ((n : ℝ) - 1)) := by
      have heq : ((n : ℝ) - 1) * B = ((n : ℝ) - 1) ^ 2 * (B / ((n : ℝ) - 1)) := by
        field_simp [hn1.ne']
      rw [heq, sqrt_mul (sq_nonneg _), sqrt_sq hn1.le]
    rw [hmul, scalarFlatCoeffA]
    ring
  symm
  calc
    (r ^ 2 - √(B / ((n : ℝ) - 1))) * (r ^ 2 + √(((n : ℝ) - 1) * B))
      = r ^ 4 + (√(((n : ℝ) - 1) * B) - √(B / ((n : ℝ) - 1))) * r ^ 2 -
          √(B / ((n : ℝ) - 1)) * √(((n : ℝ) - 1) * B) := by ring
    _ = r ^ 4 - 2 * scalarFlatCoeffA n B * r ^ 2 - B := by
      rw [hdiff, hprod]
      ring

/-- Factorized expression for `scalarFlatPotential n B r` in terms of
`r₀ = scalarFlatRadius n B`. -/
theorem scalarFlatPotential_eq_factorized {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 ≤ B)
    {r : ℝ} (hr : r ≠ 0) :
    scalarFlatPotential n B r =
      ((r ^ 2 - scalarFlatRadius n B ^ 2) * (r ^ 2 + √(((n : ℝ) - 1) * B))) / r ^ 4 := by
  have hnum : r ^ 4 * scalarFlatPotential n B r = r ^ 4 - 2 * scalarFlatCoeffA n B * r ^ 2 - B := by
    simp only [scalarFlatPotential]
    field_simp [hr]
  rw [eq_div_iff (pow_ne_zero 4 hr), mul_comm, hnum, scalarFlatRadius_sq hn hB]
  exact scalarFlat_quartic_factorization hn hB r

/-- At the removable singularity `r = r₀`, the scalar-flat potential vanishes. -/
theorem scalarFlatPotential_self_eq_zero {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B) :
    scalarFlatPotential n B (scalarFlatRadius n B) = 0 := by
  rw [scalarFlatPotential_eq_factorized hn hB.le (scalarFlatRadius_pos hn hB).ne']
  simp

/-- For `r > r₀`, the scalar-flat potential is strictly positive. -/
theorem scalarFlatPotential_pos {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B) {r : ℝ}
    (hr : scalarFlatRadius n B < r) :
    0 < scalarFlatPotential n B r := by
  have hr0 := scalarFlatRadius_pos hn hB
  have hr_pos : 0 < r := hr0.trans hr
  rw [scalarFlatPotential_eq_factorized hn hB.le hr_pos.ne']
  have hsq : scalarFlatRadius n B ^ 2 < r ^ 2 := by nlinarith
  have hfac2 : 0 < r ^ 2 + √(((n : ℝ) - 1) * B) := by positivity
  exact div_pos (mul_pos (sub_pos.mpr hsq) hfac2) (pow_pos hr_pos 4)

/-- For `r > B^(1/4)`, the Ricci-flat Eguchi-Hanson potential is strictly positive. -/
theorem ricciFlatPotential_pos {B : ℝ} (hB : 0 < B) {r : ℝ} (hr : ricciFlatRadius B < r) :
    0 < ricciFlatPotential B r := by
  rw [← ricciFlatPotential_eq_scalarFlatPotential]
  exact scalarFlatPotential_pos (n := 2) le_rfl hB (by rwa [scalarFlatRadius_two])

/-- `scalarFlatPotential n B` is smooth on `(0, ∞)`. -/
theorem contDiffOn_scalarFlatPotential (n : ℕ) (B : ℝ) :
    ContDiffOn ℝ ∞ (scalarFlatPotential n B) (Ioi 0) := by
  unfold scalarFlatPotential
  refine ((contDiffOn_const.sub ?_).sub ?_)
  · exact contDiffOn_const.div (contDiffOn_id.pow 2) fun r hr ↦ pow_ne_zero 2 hr.ne'
  · exact contDiffOn_const.div (contDiffOn_id.pow 4) fun r hr ↦ pow_ne_zero 4 hr.ne'

/-- `ricciFlatPotential B` is smooth on `(0, ∞)`. -/
theorem contDiffOn_ricciFlatPotential (B : ℝ) :
    ContDiffOn ℝ ∞ (ricciFlatPotential B) (Ioi 0) := by
  refine (contDiffOn_scalarFlatPotential 2 B).congr fun r _ ↦ ?_
  exact (ricciFlatPotential_eq_scalarFlatPotential B r).symm

/-- Derivative of `scalarFlatPotential n B` at `r ≠ 0`:
`f'(r) = 4 A / r³ + 4 B / r⁵`. -/
theorem hasDerivAt_scalarFlatPotential (n : ℕ) (B : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (scalarFlatPotential n B)
      (4 * scalarFlatCoeffA n B / r ^ 3 + 4 * B / r ^ 5) r := by
  unfold scalarFlatPotential
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * scalarFlatCoeffA n B / x ^ 2)
      ((0 * r ^ 2 - 2 * scalarFlatCoeffA n B * (↑2 * r ^ (2 - 1) * 1)) / (r ^ 2) ^ 2) r :=
    (hasDerivAt_const r _).div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 hr)
  have h4 : HasDerivAt (fun x : ℝ ↦ B / x ^ 4)
      ((0 * r ^ 4 - B * (↑4 * r ^ (4 - 1) * 1)) / (r ^ 4) ^ 2) r :=
    (hasDerivAt_const r B).div ((hasDerivAt_id' r).pow 4) (pow_ne_zero 4 hr)
  refine (((hasDerivAt_const r (1 : ℝ)).sub h2).sub h4).congr_deriv ?_
  push_cast
  field_simp [hr]
  ring

/-- `deriv (scalarFlatPotential n B) r = 4 * A / r³ + 4 * B / r⁵` for `r ≠ 0`. -/
theorem deriv_scalarFlatPotential (n : ℕ) (B : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (scalarFlatPotential n B) r =
      4 * scalarFlatCoeffA n B / r ^ 3 + 4 * B / r ^ 5 :=
  (hasDerivAt_scalarFlatPotential n B hr).deriv

/-- Derivative of `ricciFlatPotential B` at `r ≠ 0`: `f'(r) = 4 * B / r⁵`. -/
theorem hasDerivAt_ricciFlatPotential (B : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (ricciFlatPotential B) (4 * B / r ^ 5) r := by
  have h := (hasDerivAt_scalarFlatPotential 2 B hr).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (ricciFlatPotential_eq_scalarFlatPotential B x).symm)
  simpa using h

/-- `deriv (ricciFlatPotential B) r = 4 * B / r⁵` for `r ≠ 0`. -/
theorem deriv_ricciFlatPotential (B : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (ricciFlatPotential B) r = 4 * B / r ^ 5 :=
  (hasDerivAt_ricciFlatPotential B hr).deriv

/-- Derivative of `r ↦ r² * scalarFlatPotential n B r` at `r ≠ 0` equals `2 * r + 2 * B / r³`
(which is strictly positive for all `r > 0` and `B > 0`). -/
theorem hasDerivAt_sq_mul_scalarFlatPotential (n : ℕ) (B : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 * scalarFlatPotential n B x)
      (2 * r + 2 * B / r ^ 3) r := by
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (↑2 * r ^ (2 - 1) * 1) r := (hasDerivAt_id' r).pow 2
  refine (hsq.mul (hasDerivAt_scalarFlatPotential n B hr)).congr_deriv ?_
  unfold scalarFlatPotential
  push_cast
  field_simp [hr]
  ring

/-- For `B > 0` and `r > 0`, `scalarFlatPotential n B r = 1` implies
`deriv (scalarFlatPotential n B) r > 0`; in particular `f(r) = 1` and `f'(r) = 0` have no common
solution on `(0, ∞)`. -/
theorem deriv_scalarFlatPotential_pos_of_eq_one (n : ℕ) {B : ℝ} (hB : 0 < B) {r : ℝ}
    (hr : 0 < r) (hf1 : scalarFlatPotential n B r = 1) :
    0 < deriv (scalarFlatPotential n B) r := by
  rw [deriv_scalarFlatPotential n B hr.ne']
  have hrel : 2 * scalarFlatCoeffA n B * r ^ 2 + B = 0 := by
    have h := hf1
    unfold scalarFlatPotential at h
    have hmul : r ^ 4 * (1 - 2 * scalarFlatCoeffA n B / r ^ 2 - B / r ^ 4) = r ^ 4 * 1 :=
      congrArg (r ^ 4 * ·) h
    have hexp : r ^ 4 * (1 - 2 * scalarFlatCoeffA n B / r ^ 2 - B / r ^ 4) =
        r ^ 4 - 2 * scalarFlatCoeffA n B * r ^ 2 - B := by
      field_simp [hr.ne']
    linarith
  have heq : 4 * scalarFlatCoeffA n B / r ^ 3 + 4 * B / r ^ 5 = 2 * B / r ^ 5 := by
    have h2A : 2 * scalarFlatCoeffA n B * r ^ 2 = -B := by linarith
    field_simp [hr.ne']
    linarith
  rw [heq]
  positivity

/-- Closed coordinate box (2.4) for Ricci-flat Eguchi-Hanson metrics:
`r ≥ B^(1/4)`, `0 ≤ θ ≤ π`, `0 ≤ φ ≤ 2π`, `0 ≤ ψ ≤ 2π`. -/
def IsInRicciFlatBox (B : ℝ) (x : CoordSpace) : Prop :=
  ricciFlatRadius B ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ π ∧ 0 ≤ x 2 ∧ x 2 ≤ 2 * π ∧ 0 ≤ x 3 ∧ x 3 ≤ 2 * π

/-- Closed coordinate box (2.6) for scalar-flat Eguchi-Hanson-type metrics:
`r ≥ (B / (n - 1))^(1/4)`, `0 ≤ θ ≤ π`, `0 ≤ φ ≤ 2π`, `0 ≤ ψ ≤ 4π / n`. -/
def IsInScalarFlatBox (n : ℕ) (B : ℝ) (x : CoordSpace) : Prop :=
  scalarFlatRadius n B ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ π ∧ 0 ≤ x 2 ∧ x 2 ≤ 2 * π ∧
    0 ≤ x 3 ∧ x 3 ≤ 4 * π / n

/-! ### Open Coordinate Chart and Smooth Riemannian Metric -/

/-- Open coordinate chart domain `{x | 0 < r, 0 < θ < π, 0 < f(r)}` on which the Eguchi-Hanson-type
line element defines a smooth positive-definite Riemannian metric. -/
def EguchiHansonDomain (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi 0)) : Opens CoordSpace where
  carrier := {x : CoordSpace | 0 < x 0 ∧ 0 < x 1 ∧ x 1 < π ∧ 0 < f (x 0)}
  is_open' := by
    have h0 : IsOpen {x : CoordSpace | 0 < x 0} :=
      isOpen_Ioi.preimage (coordCLM 0).continuous
    have h1 : IsOpen {x : CoordSpace | 0 < x 1} :=
      isOpen_Ioi.preimage (coordCLM 1).continuous
    have h2 : IsOpen {x : CoordSpace | x 1 < π} :=
      isOpen_Iio.preimage (coordCLM 1).continuous
    have hsub : ContinuousOn (fun x : CoordSpace ↦ f (x 0)) {x : CoordSpace | 0 < x 0} :=
      hf.comp (coordCLM 0).continuous.continuousOn fun _ hx ↦ hx
    have h3 : IsOpen ({x : CoordSpace | 0 < x 0} ∩ (fun x : CoordSpace ↦ f (x 0)) ⁻¹' Ioi 0) :=
      hsub.isOpen_inter_preimage h0 isOpen_Ioi
    have heq : {x : CoordSpace | 0 < x 0 ∧ 0 < x 1 ∧ x 1 < π ∧ 0 < f (x 0)} =
        (({x : CoordSpace | 0 < x 0} ∩ (fun x : CoordSpace ↦ f (x 0)) ⁻¹' Ioi 0) ∩
          {x : CoordSpace | 0 < x 1}) ∩ {x : CoordSpace | x 1 < π} := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq]
      tauto
    rw [heq]
    exact (h3.inter h1).inter h2

@[simp]
theorem mem_eguchiHansonDomain_iff {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {x : CoordSpace} :
    x ∈ EguchiHansonDomain f hf ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 1 < π ∧ 0 < f (x 0) :=
  Iff.rfl

private def coordPairBilin (i j : Fin 4) : CoordSpace →L[ℝ] CoordSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (coordCLM i) (coordCLM j)

@[simp]
private theorem coordPairBilin_apply (i j : Fin 4) (v w : CoordSpace) :
    coordPairBilin i j v w = v i * w j :=
  (rfl)

/-- Fibrewise bilinear pairing of the Eguchi-Hanson-type metric in coordinates:
`ds² = f⁻¹ dr² + r² (σ₁² + σ₂² + f σ₃²)`. -/
def eguchiHansonBilin (f : ℝ → ℝ) (x : CoordSpace) : CoordSpace →L[ℝ] CoordSpace →L[ℝ] ℝ :=
  (f (x 0))⁻¹ • coordPairBilin 0 0 +
    (x 0 ^ 2 / 4) • coordPairBilin 1 1 +
    (x 0 ^ 2 / 4 * (f (x 0) * cos (x 1) ^ 2 + sin (x 1) ^ 2)) • coordPairBilin 2 2 +
    (x 0 ^ 2 / 4 * f (x 0) * cos (x 1)) • (coordPairBilin 2 3 + coordPairBilin 3 2) +
    (x 0 ^ 2 / 4 * f (x 0)) • coordPairBilin 3 3

/-- Evaluation of `eguchiHansonBilin f x v w`. -/
theorem eguchiHansonBilin_apply (f : ℝ → ℝ) (x v w : CoordSpace) :
    eguchiHansonBilin f x v w =
      (f (x 0))⁻¹ * (v 0 * w 0) +
        (x 0 ^ 2 / 4) * (v 1 * w 1 + sin (x 1) ^ 2 * (v 2 * w 2) +
          f (x 0) * (v 3 + cos (x 1) * v 2) * (w 3 + cos (x 1) * w 2)) := by
  simp only [eguchiHansonBilin, add_apply, smul_apply, coordPairBilin_apply, smul_eq_mul]
  ring

/-- The coordinate bilinear form `eguchiHansonBilin` equals the Cartan-Maurer line element
`f⁻¹ dr² + r² (σ₁² + σ₂² + f σ₃²)`. -/
theorem eguchiHansonBilin_eq_maurerCartan (f : ℝ → ℝ) (x : CoordSpace)
    (v w : TangentSpace coordModel x) :
    eguchiHansonBilin f x v w =
      (f (x 0))⁻¹ * (coordR v * coordR w) +
        x 0 ^ 2 * (maurerCartanOne x ![v] * maurerCartanOne x ![w] +
          maurerCartanTwo x ![v] * maurerCartanTwo x ![w] +
          f (x 0) * (maurerCartanThree x ![v] * maurerCartanThree x ![w])) := by
  rw [maurerCartanOne_apply, maurerCartanOne_apply,
    maurerCartanTwo_apply, maurerCartanTwo_apply,
    maurerCartanThree_apply, maurerCartanThree_apply]
  simp only [Matrix.cons_val_zero]
  let v0 : CoordSpace := v
  let w0 : CoordSpace := w
  change eguchiHansonBilin f x v0 w0 =
    (f (x 0))⁻¹ * (v0 0 * w0 0) +
      x 0 ^ 2 * ((1 / 2) * (sin (x 3) * v0 1 - sin (x 1) * cos (x 3) * v0 2) *
          ((1 / 2) * (sin (x 3) * w0 1 - sin (x 1) * cos (x 3) * w0 2)) +
        (1 / 2) * (-cos (x 3) * v0 1 - sin (x 1) * sin (x 3) * v0 2) *
          ((1 / 2) * (-cos (x 3) * w0 1 - sin (x 1) * sin (x 3) * w0 2)) +
        f (x 0) * ((1 / 2) * (v0 3 + cos (x 1) * v0 2) * ((1 / 2) * (w0 3 + cos (x 1) * w0 2))))
  rw [eguchiHansonBilin_apply]
  have htrig : sin (x 3) ^ 2 + cos (x 3) ^ 2 = 1 := sin_sq_add_cos_sq (x 3)
  calc
    (f (x 0))⁻¹ * (v0 0 * w0 0) +
        (x 0 ^ 2 / 4) * (v0 1 * w0 1 + sin (x 1) ^ 2 * (v0 2 * w0 2) +
          f (x 0) * (v0 3 + cos (x 1) * v0 2) * (w0 3 + cos (x 1) * w0 2))
      = (f (x 0))⁻¹ * (v0 0 * w0 0) +
          (x 0 ^ 2 / 4) * (1 * (v0 1 * w0 1) +
            1 * sin (x 1) ^ 2 * (v0 2 * w0 2) +
            f (x 0) * (v0 3 + cos (x 1) * v0 2) * (w0 3 + cos (x 1) * w0 2)) := by ring
    _ = (f (x 0))⁻¹ * (v0 0 * w0 0) +
          (x 0 ^ 2 / 4) * ((sin (x 3) ^ 2 + cos (x 3) ^ 2) * (v0 1 * w0 1) +
            (sin (x 3) ^ 2 + cos (x 3) ^ 2) * sin (x 1) ^ 2 * (v0 2 * w0 2) +
            f (x 0) * (v0 3 + cos (x 1) * v0 2) * (w0 3 + cos (x 1) * w0 2)) := by
        rw [htrig]
    _ = _ := by ring

private theorem eguchiHansonBilin_symm (f : ℝ → ℝ) (x v w : CoordSpace) :
    eguchiHansonBilin f x v w = eguchiHansonBilin f x w v := by
  rw [eguchiHansonBilin_apply, eguchiHansonBilin_apply]
  ring

private theorem eguchiHansonBilin_pos {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    {x : CoordSpace} (hx : x ∈ EguchiHansonDomain f hf) {v : CoordSpace} (hv : v ≠ 0) :
    0 < eguchiHansonBilin f x v v := by
  rcases hx with ⟨hr, hθ0, hθπ, hfpos⟩
  have hsin : 0 < sin (x 1) := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  rw [eguchiHansonBilin_apply]
  have t0 : 0 ≤ (f (x 0))⁻¹ * (v 0 * v 0) :=
    mul_nonneg (inv_nonneg.mpr hfpos.le) (mul_self_nonneg _)
  have t1 : 0 ≤ v 1 * v 1 := mul_self_nonneg _
  have t2 : 0 ≤ sin (x 1) ^ 2 * (v 2 * v 2) := mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  have t3 : 0 ≤ f (x 0) * (v 3 + cos (x 1) * v 2) * (v 3 + cos (x 1) * v 2) := by
    have : f (x 0) * (v 3 + cos (x 1) * v 2) * (v 3 + cos (x 1) * v 2) =
        f (x 0) * (v 3 + cos (x 1) * v 2) ^ 2 := by ring
    rw [this]
    exact mul_nonneg hfpos.le (sq_nonneg _)
  have hr2 : 0 < x 0 ^ 2 / 4 := by positivity
  by_contra! hle
  have h0_zero : (f (x 0))⁻¹ * (v 0 * v 0) = 0 := by nlinarith
  have hrest_zero : v 1 * v 1 + sin (x 1) ^ 2 * (v 2 * v 2) +
      f (x 0) * (v 3 + cos (x 1) * v 2) * (v 3 + cos (x 1) * v 2) = 0 := by nlinarith
  have hv0 : v 0 = 0 := by
    rcases mul_eq_zero.mp h0_zero with h | h
    · exact absurd h (inv_pos.mpr hfpos).ne'
    · exact mul_self_eq_zero.mp h
  have hv1 : v 1 = 0 := mul_self_eq_zero.mp (by nlinarith)
  have hv2 : v 2 = 0 := by
    have : sin (x 1) ^ 2 * (v 2 * v 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sq_eq_zero_iff.mp h) hsin.ne'
    · exact mul_self_eq_zero.mp h
  have hv3 : v 3 = 0 := by
    have : f (x 0) * (v 3 + cos (x 1) * v 2) ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hfpos.ne'
    · have hsum := sq_eq_zero_iff.mp h
      rw [hv2, mul_zero, add_zero] at hsum
      exact hsum
  apply hv
  ext i
  fin_cases i <;> simp [hv0, hv1, hv2, hv3]

private theorem contDiffAt_eguchiHansonBilin {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    {x : CoordSpace} (hx : x ∈ EguchiHansonDomain f hf.continuousOn) :
    ContDiffAt ℝ ∞ (eguchiHansonBilin f) x := by
  let _ : NormedAddCommGroup (CoordSpace →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (CoordSpace →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (CoordSpace →L[ℝ] CoordSpace →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (CoordSpace →L[ℝ] CoordSpace →L[ℝ] ℝ) := inferInstance
  rcases hx with ⟨hr, _, _, hfpos⟩
  have hf_at : ContDiffAt ℝ ∞ (fun y : CoordSpace ↦ f (y 0)) x :=
    (hf.contDiffAt (isOpen_Ioi.mem_nhds hr)).comp x (coordCLM 0).contDiff.contDiffAt
  have hfinv : ContDiffAt ℝ ∞ (fun y : CoordSpace ↦ (f (y 0))⁻¹) x :=
    hf_at.inv hfpos.ne'
  have hr2 : ContDiffAt ℝ ∞ (fun y : CoordSpace ↦ y 0 ^ 2 / 4) x :=
    ((coordCLM 0).contDiff.contDiffAt.pow 2).div_const 4
  have hcos : ContDiffAt ℝ ∞ (fun y : CoordSpace ↦ cos (y 1)) x :=
    contDiff_cos.contDiffAt.comp x (coordCLM 1).contDiff.contDiffAt
  have hsin : ContDiffAt ℝ ∞ (fun y : CoordSpace ↦ sin (y 1)) x :=
    contDiff_sin.contDiffAt.comp x (coordCLM 1).contDiff.contDiffAt
  have hc22 : ContDiffAt ℝ ∞
      (fun y : CoordSpace ↦ y 0 ^ 2 / 4 * (f (y 0) * cos (y 1) ^ 2 + sin (y 1) ^ 2)) x :=
    hr2.mul ((hf_at.mul (hcos.pow 2)).add (hsin.pow 2))
  have hc23 : ContDiffAt ℝ ∞ (fun y : CoordSpace ↦ y 0 ^ 2 / 4 * f (y 0) * cos (y 1)) x :=
    (hr2.mul hf_at).mul hcos
  have hc33 : ContDiffAt ℝ ∞ (fun y : CoordSpace ↦ y 0 ^ 2 / 4 * f (y 0)) x :=
    hr2.mul hf_at
  unfold eguchiHansonBilin
  exact ((((hfinv.smul contDiffAt_const).add (hr2.smul contDiffAt_const)).add
    (hc22.smul contDiffAt_const)).add (hc23.smul contDiffAt_const)).add
    (hc33.smul contDiffAt_const)

private def eguchiHansonAmbientBilin (f : ℝ → ℝ) (y : CoordSpace) :
    TangentSpace coordModel y →L[ℝ] TangentSpace coordModel y →L[ℝ] ℝ :=
  eguchiHansonBilin f y

private def eguchiHansonBilinearSection (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    TauCeti.Manifold.BilinearSection coordModel CoordSpace
      (fun x : EguchiHansonDomain f hf.continuousOn ↦ TangentSpace coordModel x) ℝ ∞ where
  toFun := TauCeti.Manifold.restrictOpenTangentSpaceBilinear (eguchiHansonAmbientBilin f)
    (EguchiHansonDomain f hf.continuousOn)
  contMDiff_toFun x := by
    let _ : NormedAddCommGroup (CoordSpace →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (CoordSpace →L[ℝ] ℝ) := inferInstance
    let _ : NormedAddCommGroup (CoordSpace →L[ℝ] CoordSpace →L[ℝ] ℝ) := inferInstance
    let _ : NormedSpace ℝ (CoordSpace →L[ℝ] CoordSpace →L[ℝ] ℝ) := inferInstance
    refine TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear (I := coordModel)
      (b := eguchiHansonAmbientBilin f) ?_
    rw [contMDiffAt_section_iff]
    refine (contDiffAt_eguchiHansonBilin hf x.2).contMDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    ext v w
    simp [eguchiHansonAmbientBilin, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
    rfl

private theorem eguchiHansonBilinearSection_mem {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    eguchiHansonBilinearSection f hf ∈
      TauCeti.Manifold.positiveDefiniteBilinearSections coordModel ∞ CoordSpace
        (fun x : EguchiHansonDomain f hf.continuousOn ↦ TangentSpace coordModel x) := by
  rw [TauCeti.Manifold.mem_positiveDefiniteBilinearSections,
    TauCeti.Manifold.mem_symmetricBilinearSections]
  refine ⟨fun x v w ↦ ?_, fun x v hv ↦ ?_⟩
  · change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (eguchiHansonAmbientBilin f) _ x v w =
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear (eguchiHansonAmbientBilin f) _ x w v
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    exact eguchiHansonBilin_symm f x.1 _ _
  · change 0 <
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear (eguchiHansonAmbientBilin f) _ x v v
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    have hv' : TauCeti.Manifold.tangentSpaceOpenEquiv (I := coordModel) x v ≠ 0 :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := coordModel) x).toLinearEquiv.map_ne_zero_iff.mpr
        hv
    exact eguchiHansonBilin_pos hf.continuousOn x.2 hv'

/-- Smooth positive-definite Riemannian metric of Eguchi-Hanson type on `EguchiHansonDomain f`. -/
def eguchiHansonMetric (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContMDiffRiemannianMetric coordModel ∞ CoordSpace
      (fun x : EguchiHansonDomain f hf.continuousOn ↦ TangentSpace coordModel x) :=
  Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    (eguchiHansonBilinearSection f hf) (eguchiHansonBilinearSection_mem hf)

/-- Riemannian manifold carrying the Eguchi-Hanson-type metric for radial potential `f`. -/
abbrev EguchiHansonSpace (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioi 0)) : Type :=
  TauCeti.WithMetric (eguchiHansonMetric f hf)

/-- Scalar-flat Eguchi-Hanson-type Riemannian manifold for integer parameter `n ≥ 2` and `B > 0`. -/
abbrev scalarFlatSpace (n : ℕ) (B : ℝ) : Type :=
  EguchiHansonSpace (scalarFlatPotential n B) (contDiffOn_scalarFlatPotential n B)

/-- Ricci-flat Eguchi-Hanson Riemannian manifold for parameter `B > 0`. -/
abbrev ricciFlatSpace (B : ℝ) : Type :=
  EguchiHansonSpace (ricciFlatPotential B) (contDiffOn_ricciFlatPotential B)

/-- Construct a point of `EguchiHansonSpace f hf` from coordinate point `x ∈ EguchiHansonDomain`. -/
def mkEguchiHansonPoint {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (x : CoordSpace) (hx : x ∈ EguchiHansonDomain f hf.continuousOn) :
    EguchiHansonSpace f hf :=
  TauCeti.WithMetric.toWithMetric (eguchiHansonMetric f hf) ⟨x, hx⟩

@[simp]
theorem coe_mkEguchiHansonPoint {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (x : CoordSpace) (hx : x ∈ EguchiHansonDomain f hf.continuousOn) :
    ((mkEguchiHansonPoint hf x hx).ofWithMetric : CoordSpace) = x :=
  (rfl)

/-- The inner product on `EguchiHansonSpace f hf` agrees with `eguchiHansonBilin`. -/
theorem eguchiHansonSpace_inner_eq {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (x : EguchiHansonSpace f hf) (v w : TangentSpace coordModel x) :
    inner ℝ v w =
      eguchiHansonBilin f (x.ofWithMetric : CoordSpace)
        (mvfderiv coordModel (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) x v)
        (mvfderiv coordModel (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) x w) := by
  rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
    TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
    TauCeti.Manifold.mvfderiv_subtype_val_apply, TauCeti.Manifold.mvfderiv_subtype_val_apply]
  unfold eguchiHansonMetric
  rw [Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (eguchiHansonAmbientBilin f)
      (EguchiHansonDomain f hf.continuousOn) x.ofWithMetric
      (mfderiv coordModel coordModel TauCeti.WithMetric.ofWithMetric x v)
      (mfderiv coordModel coordModel TauCeti.WithMetric.ofWithMetric x w) = _
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
  simp only [eguchiHansonAmbientBilin, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rfl

/-! ### Coordinate Metric Matrix and Inverse Metric Matrix -/

/-- Explicit `4 × 4` coordinate metric matrix `g_{ij}`:
`g_{rr} = f⁻¹`, `g_{θθ} = r²/4`, `g_{φφ} = (r²/4)(f cos²θ + sin²θ)`,
`g_{φψ} = g_{ψφ} = (r²/4) f cos θ`, `g_{ψψ} = (r²/4) f`. -/
def eguchiHansonMetricMatrix (f : ℝ → ℝ) (x : CoordSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    let r := x 0
    let θ := x 1
    match i.1, j.1 with
    | 0, 0 => (f r)⁻¹
    | 1, 1 => r ^ 2 / 4
    | 2, 2 => r ^ 2 / 4 * (f r * cos θ ^ 2 + sin θ ^ 2)
    | 2, 3 => r ^ 2 / 4 * f r * cos θ
    | 3, 2 => r ^ 2 / 4 * f r * cos θ
    | 3, 3 => r ^ 2 / 4 * f r
    | _, _ => 0

/-- Explicit `4 × 4` inverse coordinate metric matrix `g^{ij}`:
`g^{rr} = f`, `g^{θθ} = 4/r²`, `g^{φφ} = 4/(r² sin²θ)`,
`g^{φψ} = g^{ψφ} = -4 cos θ / (r² sin²θ)`, `g^{ψψ} = (4/r²)(cot²θ + f⁻¹)`. -/
def eguchiHansonInvMetricMatrix (f : ℝ → ℝ) (x : CoordSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    let r := x 0
    let θ := x 1
    match i.1, j.1 with
    | 0, 0 => f r
    | 1, 1 => 4 / r ^ 2
    | 2, 2 => 4 / (r ^ 2 * sin θ ^ 2)
    | 2, 3 => -4 * cos θ / (r ^ 2 * sin θ ^ 2)
    | 3, 2 => -4 * cos θ / (r ^ 2 * sin θ ^ 2)
    | 3, 3 => 4 / r ^ 2 * (cos θ ^ 2 / sin θ ^ 2 + (f r)⁻¹)
    | _, _ => 0

@[simp]
theorem eguchiHansonMetricMatrix_toBilinForm (f : ℝ → ℝ) (x : CoordSpace) :
    LinearMap.toMatrix₂ coordBasis coordBasis (eguchiHansonBilin f x).toBilinForm =
      eguchiHansonMetricMatrix f x := by
  have hv3 : (3 : Fin 4).val = 3 := rfl
  ext i j
  rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply, eguchiHansonBilin_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [eguchiHansonMetricMatrix, Matrix.of_apply, coordBasis_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Nat.reduceEqDiff, ↓reduceIte]; ring)

/-- On `EguchiHansonDomain f`, `eguchiHansonInvMetricMatrix f x` is the right inverse of
`eguchiHansonMetricMatrix f x`. -/
theorem eguchiHansonMetricMatrix_mul_inv {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    {x : CoordSpace} (hx : x ∈ EguchiHansonDomain f hf) :
    eguchiHansonMetricMatrix f x * eguchiHansonInvMetricMatrix f x = 1 := by
  have hv3 : (3 : Fin 4).val = 3 := rfl
  rcases hx with ⟨hr, hθ0, hθπ, hfpos⟩
  have hsin : sin (x 1) ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  have hr0 : x 0 ≠ 0 := hr.ne'
  have hf0 : f (x 0) ≠ 0 := hfpos.ne'
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    (simp only [eguchiHansonMetricMatrix, eguchiHansonInvMetricMatrix, Matrix.of_apply,
      Matrix.one_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
      Nat.reduceEqDiff, ↓reduceIte];
      field_simp; ring)

/-- On `EguchiHansonDomain f`, the matrix inverse of `eguchiHansonMetricMatrix f x` equals
`eguchiHansonInvMetricMatrix f x`. -/
theorem eguchiHansonMetricMatrix_inv_eq {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    {x : CoordSpace} (hx : x ∈ EguchiHansonDomain f hf) :
    (eguchiHansonMetricMatrix f x)⁻¹ = eguchiHansonInvMetricMatrix f x :=
  Matrix.inv_eq_right_inv (eguchiHansonMetricMatrix_mul_inv hf hx)

/-- On `EguchiHansonSpace f hf`, `Riemannian.Tensor.chartGramMatrix` is conjugate to
`eguchiHansonMetricMatrix f` by the constant basis-change matrix between `Module.finBasis` and
`coordBasis`. -/
theorem chartGramMatrix_eq_conj_eguchiHansonMetricMatrix {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (α x : EguchiHansonSpace f hf) :
    Riemannian.Tensor.chartGramMatrix (I := coordModel) α x =
      (coordBasis.toMatrix (Module.finBasis ℝ CoordSpace))ᵀ *
        eguchiHansonMetricMatrix f (x.ofWithMetric : CoordSpace) *
        coordBasis.toMatrix (Module.finBasis ℝ CoordSpace) := by
  let C := coordBasis.toMatrix (Module.finBasis ℝ CoordSpace)
  have hframe (k : Fin (Module.finrank ℝ CoordSpace)) :
      mvfderiv coordModel (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) x
        (Riemannian.Tensor.chartLocalFrame (I := coordModel) α k x) =
        Module.finBasis ℝ CoordSpace k := by
    have hx : x ∈ (chartAt CoordSpace α).source := by
      rw [TauCeti.WithMetric.mem_chartAt_source_iff]
      simp [Opens.chartAt_eq]
    have hsub (i : Fin 4) :
        mvfderiv coordModel
          (fun y : EguchiHansonSpace f hf ↦ (y.ofWithMetric : CoordSpace) i) x
          (Riemannian.Tensor.chartLocalFrame (I := coordModel) α k x) =
          (Module.finBasis ℝ CoordSpace k) i := by
      have hdiff : MDifferentiableAt coordModel 𝓘(ℝ)
          (fun y : EguchiHansonSpace f hf ↦ (y.ofWithMetric : CoordSpace) i) x :=
        ((coordCLM i).contDiff.contMDiff.mdifferentiableAt one_ne_zero).comp x
          ((contMDiff_subtype_val.mdifferentiableAt one_ne_zero).comp x
            (TauCeti.WithMetric.contMDiff_ofWithMetric.mdifferentiableAt one_ne_zero))
      rw [Riemannian.Tensor.mvfderiv_chartLocalFrame α hx hdiff k]
      have hxext : extChartAt coordModel α x = (x.ofWithMetric : CoordSpace) := by
        rw [TauCeti.WithMetric.extChartAt_apply]
        simp [extChartAt, Opens.chartAt_eq]
      have hev : ((fun y : EguchiHansonSpace f hf ↦ (y.ofWithMetric : CoordSpace) i) ∘
          (extChartAt coordModel α).symm) =ᶠ[𝓝 (extChartAt coordModel α x)]
          fun z : CoordSpace ↦ z i := by
        rw [hxext]
        filter_upwards [(EguchiHansonDomain f hf.continuousOn).isOpen.mem_nhds x.ofWithMetric.2]
          with y hy
        have hsymm :
            (((extChartAt coordModel α.ofWithMetric).symm y :
              EguchiHansonDomain f hf.continuousOn) : CoordSpace) = y := by
          have hyS : (⟨y, hy⟩ : EguchiHansonDomain f hf.continuousOn) ∈
              (chartAt CoordSpace α.ofWithMetric).source := by
            simp [Opens.chartAt_eq]
          have hyval : chartAt CoordSpace α.ofWithMetric ⟨y, hy⟩ = y := by
            simp [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
          have hyT : y ∈ (chartAt CoordSpace α.ofWithMetric).target :=
            hyval ▸ (chartAt CoordSpace α.ofWithMetric).map_source hyS
          simpa [extChartAt, Opens.chartAt_eq] using
            (chartAt CoordSpace (α.ofWithMetric : CoordSpace)).subtypeRestr_symm_apply
              ⟨α.ofWithMetric⟩ hyT
        simpa [Function.comp_apply, TauCeti.WithMetric.extChartAt_symm_apply] using
          congrArg (fun z : CoordSpace ↦ z i) hsymm
      rw [hev.fderiv_eq, (hasFDerivAt_coord i _).fderiv]
      rfl
    ext i
    have hdiff0 : MDifferentiableAt coordModel 𝓘(ℝ, CoordSpace)
        (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) x :=
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero).comp x
        (TauCeti.WithMetric.contMDiff_ofWithMetric.mdifferentiableAt one_ne_zero)
    have hlin :
        mvfderiv coordModel
          (fun y : EguchiHansonSpace f hf ↦ (y.ofWithMetric : CoordSpace) i) x =
          (coordCLM i).comp
            (mvfderiv coordModel (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) x) := by
      change mvfderiv coordModel (coordCLM i ∘ (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)) x =
        _
      ext v
      simp only [mvfderiv, ContinuousLinearMap.comp_apply]
      have hd1 : MDifferentiableAt 𝓘(ℝ, CoordSpace) 𝓘(ℝ) (coordCLM i)
          ((Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) x) :=
        (coordCLM i).contDiff.contMDiff.mdifferentiableAt one_ne_zero
      rw [mfderiv_comp x hd1 hdiff0, ContinuousLinearMap.comp_apply,
        (coordCLM i).hasFDerivAt.hasMFDerivAt.mfderiv]
      rfl
    have happ := DFunLike.congr_fun hlin (Riemannian.Tensor.chartLocalFrame (I := coordModel) α k x)
    exact happ.symm.trans (hsub i)
  have hexp (u : CoordSpace) : u = ∑ l : Fin 4, u l • coordBasis l := by
    simpa only [coordBasis_repr] using (coordBasis.sum_repr u).symm
  ext i j
  rw [Riemannian.Tensor.chartGramMatrix_apply, eguchiHansonSpace_inner_eq, hframe i, hframe j]
  let bi := Module.finBasis ℝ CoordSpace i
  let bj := Module.finBasis ℝ CoordSpace j
  change eguchiHansonBilin f (x.ofWithMetric : CoordSpace) bi bj = _
  conv_lhs => rw [hexp bi, hexp bj]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have hentry (l m : Fin 4) :
      eguchiHansonBilin f (x.ofWithMetric : CoordSpace) (coordBasis l) (coordBasis m) =
        eguchiHansonMetricMatrix f (x.ofWithMetric : CoordSpace) l m := by
    rw [← eguchiHansonMetricMatrix_toBilinForm, LinearMap.toMatrix₂_apply,
      ContinuousLinearMap.toBilinForm_apply]
  have hC (l : Fin 4) (k : Fin (Module.finrank ℝ CoordSpace)) :
      (Module.finBasis ℝ CoordSpace k) l = C l k := by
    rw [← coordBasis_repr, ← Module.Basis.toMatrix_apply]
  simp only [hentry, bi, bj, hC, Matrix.mul_apply, Matrix.transpose_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

end Papers.arxiv_2305_18621
