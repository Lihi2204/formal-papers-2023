module
/- Source paper attribution (adapted work):
   Adapted from: Dima Abou El Nasser El Yafi and Victor Péron, "Efficient Asymptotic Models for
   Axisymmetric Eddy Current Problems in Linear Ferromagnetic Materials", arXiv:2302.10457 (v1),
   https://arxiv.org/abs/2302.10457v1. Copyright (c) 2023 Dima Abou El Nasser El Yafi and Victor
   Péron, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2302_10457.Parameters

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tubular Geometry, Frenet Frame, and Multiscale Boundary-Layer Profiles

This module formalizes the interface curve geometry, Frenet frame, tubular normal coordinates,
and decaying boundary-layer profile ODEs from Section 3.3 and Appendix A of `arXiv:2302.10457v1`
(building on `Papers.arxiv_2302_10457.Parameters` for $\hat{\alpha} = (1 - i)/2$):

1. **Arc-length interface curves, torus lift, Frenet frame, and curvature**
   (`Section 3.3 Notation 5` and `Appendix A`):
   `IsLocalArcLengthCurve`, `IsArcLengthInterfaceCurve`,
   `interfaceCurveTorus`, `interfaceNormal`,
   `interfaceCurvature`, unit-speed Frenet equations
   (`deriv_deriv_r_eq`, `deriv_deriv_z_eq`), and smoothness and
   periodicity properties.
2. **Tubular coordinate map, Jacobian, local $C^\infty$-diffeomorphism, and smooth cutoffs**
   (`Appendix A`, `main.tex:570--577`, and `main.tex:308`):
   `tubularMap`, `tubularJacobianMatrix`,
   `tubularJacobianInvMatrix`, `contDiff_tubularMap`,
   `hasFDerivAt_tubularMap`, `det_fderiv_tubularMap`,
   `tubularMap_jacobian_det_pos_of_curv_bound`,
   `exists_local_diffeo_tubularMap`,
   `exists_local_diffeo_tubularMap_of_curv_bound`,
   `IsTubularCutoff`, and `exists_isTubularCutoff`,
   along with concrete instantiations on a closed circle torus interface
   $(R_0 + \rho_0 \cos(\xi/\rho_0), \rho_0 \sin(\xi/\rho_0))$ and the vertical cylinder
   interface $(R_1, \xi)$.
3. **Boundary-layer profile ODEs and Erratum 3a**
   (`Section 3.3.1` and `Appendix A.3`, Eqs. (18), (20), (32)--(36)):
   `profileA0`, `profileA1Paper`, `profileA1`,
   exponential decay as $Y_3 \to +\infty$, full if-and-only-if ODE uniqueness characterizations for
   $\mathfrak{A}_0$ and $\mathfrak{A}_1$, the exact ODE satisfied by `profileA1Paper`, and
   `erratum_profileA1_constant_rhs_no_decaying_solution` showing that the literal
   constant-RHS equation printed in Eq. (35) (`main.tex:686`, omitting the exponential factor
   $e^{-Y_3/\hat{\alpha}}$) has no decaying solution whenever the curvature forcing is nonzero.

## Main declarations

* Curve geometry and Frenet equations: `IsLocalArcLengthCurve`,
  `IsArcLengthInterfaceCurve`,
  `IsArcLengthInterfaceCurve.toLocal`,
  `interfaceCurveTorus`, `continuous_interfaceCurveTorus`,
  `interfaceNormal`, `interfaceNormal_norm_sq`,
  `interfaceNormal_dot_tangent`, `interfaceCurvature`,
  `interfaceCurvature_periodic`, `contDiff_interfaceCurvature`,
  `deriv_deriv_r_eq`, `deriv_deriv_z_eq`.
* Tubular coordinates, Jacobian, diffeomorphism theorem, and cutoffs:
  `tubularMap`, `tubularMap_zero`,
  `tubularMap_add_period_left`, `contDiff_tubularMap`,
  `tubularJacobianMatrix`, `tubularJacobianInvMatrix`,
  `hasFDerivAt_tubularMap`, `tubularMap_partials`,
  `det_fderiv_tubularMap`,
  `tubularMap_jacobian_det_pos_of_curv_bound`,
  `exists_local_diffeo_tubularMap`,
  `exists_local_diffeo_tubularMap_of_curv_bound`,
  `circleInterfaceR`, `circleInterfaceZ`,
  `isArcLengthInterfaceCurve_circle`, `interfaceCurvature_circle`,
  `cylinderInterfaceR`, `cylinderInterfaceZ`,
  `isLocalArcLengthCurve_cylinder`, `interfaceNormal_cylinder`,
  `interfaceCurvature_cylinder`, `tubularMap_cylinder`,
  `IsTubularCutoff`, `exists_isTubularCutoff`.
* Boundary-layer profiles and ODE characterizations: `profileA0`,
  `profileA1Paper`, `profileA1`,
  `tendsto_profileA0_atTop_nhds_zero`,
  `tendsto_profileA1_atTop_nhds_zero`,
  `tendsto_profileA1Paper_atTop_nhds_zero`,
  `profileA0_ode_iff`, `profileA1_ode_iff`,
  `profileA1Paper_satisfies_plus_ode`,
  `erratum_profileA1_constant_rhs_no_decaying_solution`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.10457v1`), Section 3.3 and
Appendix A:
* Section 3.3, Notation 5 (`main.tex:298--309`, Eq. (15) `\label{unit normal vector}`), and
  Appendix A (`main.tex:570--578`): `IsLocalArcLengthCurve`, `IsArcLengthInterfaceCurve`,
  `interfaceCurveTorus`, `interfaceNormal`, `interfaceCurvature`, `deriv_deriv_r_eq`,
  `deriv_deriv_z_eq`, `tubularMap`, `tubularMap_partials`, `det_fderiv_tubularMap`,
  `tubularMap_jacobian_det_pos_of_curv_bound`, `exists_local_diffeo_tubularMap`,
  `exists_local_diffeo_tubularMap_of_curv_bound`, `isArcLengthInterfaceCurve_circle`,
  `interfaceCurvature_circle`, `isLocalArcLengthCurve_cylinder`, `interfaceCurvature_cylinder`,
  `IsTubularCutoff`, `exists_isTubularCutoff`.
* Section 3.3.1 and Appendix A.3, Eqs. (18), (20), (32)--(36) (`\label{U_theta,0 ODE}`,
  `main.tex:333--352, 664--693`): `profileA0`, `profileA1Paper`, `profileA1`,
  `tendsto_profileA0_atTop_nhds_zero`, `tendsto_profileA1_atTop_nhds_zero`,
  `tendsto_profileA1Paper_atTop_nhds_zero`, `profileA0_ode_iff`, `profileA1_ode_iff`,
  `profileA1Paper_satisfies_plus_ode`, `erratum_profileA1_constant_rhs_no_decaying_solution`.

## Formalization Notes

* Eq. (35) (`\label{U_theta,1 ODE}`, `main.tex:686`) prints a constant right-hand side
  $\frac{1}{\hat{\alpha}} (k + \frac{z'}{r})(\xi) A_0^+$ without the decaying factor
  $\mathrm{e}^{-Y_3 / \hat{\alpha}}$ coming from $C_1 \mathfrak{A}_0$;
  `erratum_profileA1_constant_rhs_no_decaying_solution` proves no solution decays to $0$ as
  $Y_3 \to +\infty$ when the forcing is nonzero.
* Eq. (20) (`main.tex:350`) and Eq. (36) (`main.tex:692`) print a minus sign before
  $\frac{Y_3}{2}(k + \frac{z'}{r})A_0^+$ corresponding to $+C_1 \mathfrak{A}_0$ (from Eq. (29),
  `main.tex:621`) rather than $-C_1 \mathfrak{A}_0$ (from
  $\delta^2 \mathrm{D} = \sum_{n \ge 0} \delta^n C_n$, `main.tex:598`); both `profileA1`
  (repaired `+` sign) and `profileA1Paper` (printed `-` sign) are formalized with exact ODEs.
-/

@[expose] public section

namespace Papers.arxiv_2302_10457

open Electromagnetism

open Filter Matrix
open scoped Topology

/-! ### Smooth Arc-Length Interface Curves, Frenet Frame, and Curvature -/

section InterfaceCurves

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`), positive radius $r(\xi) > 0$, and unit-speed arc-length
condition $r'(\xi)^2 + z'(\xi)^2 = 1$ for an open or local meridian interface curve
$\xi \mapsto (r(\xi), z(\xi))$. -/
def IsLocalArcLengthCurve (r z : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) r ∧ ContDiff ℝ (⊤ : ℕ∞) z ∧
  (∀ ξ : ℝ, 0 < r ξ) ∧ (∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1)

lemma isLocalArcLengthCurve_def (r z : ℝ → ℝ) :
    IsLocalArcLengthCurve r z ↔
      ContDiff ℝ (⊤ : ℕ∞) r ∧ ContDiff ℝ (⊤ : ℕ∞) z ∧
      (∀ ξ : ℝ, 0 < r ξ) ∧ (∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1) := Iff.rfl

@[simp, grind =]
lemma isLocalArcLengthCurve_iff {r z : ℝ → ℝ} :
    IsLocalArcLengthCurve r z ↔
      ContDiff ℝ (⊤ : ℕ∞) r ∧ ContDiff ℝ (⊤ : ℕ∞) z ∧
      (∀ ξ : ℝ, 0 < r ξ) ∧ (∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1) := Iff.rfl

/-- Smooth $L$-periodic arc-length parametrization $\xi \mapsto (r(\xi), z(\xi))$ of a closed
meridian interface curve $\Sigma^m \subset (0, +\infty) \times \mathbb{R}$ of length $L > 0$. -/
def IsArcLengthInterfaceCurve (L : ℝ) (r z : ℝ → ℝ) : Prop :=
  0 < L ∧ ContDiff ℝ (⊤ : ℕ∞) r ∧ ContDiff ℝ (⊤ : ℕ∞) z ∧
  Function.Periodic r L ∧ Function.Periodic z L ∧
  (∀ ξ : ℝ, 0 < r ξ) ∧ (∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1)

lemma isArcLengthInterfaceCurve_def (L : ℝ) (r z : ℝ → ℝ) :
    IsArcLengthInterfaceCurve L r z ↔
      0 < L ∧ ContDiff ℝ (⊤ : ℕ∞) r ∧ ContDiff ℝ (⊤ : ℕ∞) z ∧
      Function.Periodic r L ∧ Function.Periodic z L ∧
      (∀ ξ : ℝ, 0 < r ξ) ∧ (∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1) := Iff.rfl

@[simp, grind =]
lemma isArcLengthInterfaceCurve_iff {L : ℝ} {r z : ℝ → ℝ} :
    IsArcLengthInterfaceCurve L r z ↔
      0 < L ∧ ContDiff ℝ (⊤ : ℕ∞) r ∧ ContDiff ℝ (⊤ : ℕ∞) z ∧
      Function.Periodic r L ∧ Function.Periodic z L ∧
      (∀ ξ : ℝ, 0 < r ξ) ∧ (∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1) := Iff.rfl

/-- Every closed $L$-periodic arc-length interface curve satisfies `IsLocalArcLengthCurve`. -/
theorem IsArcLengthInterfaceCurve.toLocal {L : ℝ} {r z : ℝ → ℝ}
    (h : IsArcLengthInterfaceCurve L r z) : IsLocalArcLengthCurve r z :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Lifting an $L$-periodic interface parametrization $\xi \mapsto (r(\xi), z(\xi))$ to the
additive circle $\mathbb{T}_L = \mathbb{R} / L\mathbb{Z}$. -/
noncomputable def interfaceCurveTorus {L : ℝ} {r z : ℝ → ℝ}
    (hr : Function.Periodic r L) (hz : Function.Periodic z L) : AddCircle L → ℝ × ℝ :=
  Function.Periodic.lift
    (show Function.Periodic (fun ξ ↦ (r ξ, z ξ)) L from fun ξ ↦ Prod.ext (hr ξ) (hz ξ))

lemma interfaceCurveTorus_def {L : ℝ} {r z : ℝ → ℝ}
    (hr : Function.Periodic r L) (hz : Function.Periodic z L) :
    interfaceCurveTorus hr hz = Function.Periodic.lift
      (show Function.Periodic (fun ξ ↦ (r ξ, z ξ)) L from fun ξ ↦ Prod.ext (hr ξ) (hz ξ)) := rfl

@[simp, grind =]
lemma interfaceCurveTorus_coe {L : ℝ} {r z : ℝ → ℝ}
    (hr : Function.Periodic r L) (hz : Function.Periodic z L) (ξ : ℝ) :
    interfaceCurveTorus hr hz (ξ : AddCircle L) = (r ξ, z ξ) := rfl

/-- Continuity of the lifted circle map $\mathbb{T}_L \to \mathbb{R}^2$ for any
`IsArcLengthInterfaceCurve`. -/
theorem continuous_interfaceCurveTorus {L : ℝ} {r z : ℝ → ℝ}
    (h : IsArcLengthInterfaceCurve L r z) :
    Continuous (interfaceCurveTorus h.2.2.2.1 h.2.2.2.2.1) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    (h.2.1.continuous.prodMk h.2.2.1.continuous)

/-- Inward unit normal vector $n(\xi) = (-z'(\xi), r'(\xi))$ along the meridian interface
curve $(r(\xi), z(\xi))$. -/
noncomputable def interfaceNormal (r z : ℝ → ℝ) (ξ : ℝ) : ℝ × ℝ := (-deriv z ξ, deriv r ξ)

lemma interfaceNormal_def (r z : ℝ → ℝ) (ξ : ℝ) :
    interfaceNormal r z ξ = (-deriv z ξ, deriv r ξ) := rfl

@[simp, grind =]
lemma interfaceNormal_fst (r z : ℝ → ℝ) (ξ : ℝ) :
    (interfaceNormal r z ξ).1 = -deriv z ξ := rfl

@[simp, grind =]
lemma interfaceNormal_snd (r z : ℝ → ℝ) (ξ : ℝ) :
    (interfaceNormal r z ξ).2 = deriv r ξ := rfl

/-- Unit squared length of `interfaceNormal` for any unit-speed parametrization:
$(-z'(\xi))^2 + r'(\xi)^2 = 1$. -/
theorem interfaceNormal_norm_sq {r z : ℝ → ℝ}
    (hunit : ∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1) (ξ : ℝ) :
    (interfaceNormal r z ξ).1 ^ 2 + (interfaceNormal r z ξ).2 ^ 2 = 1 := by
  simp only [interfaceNormal_fst, interfaceNormal_snd, neg_sq]
  linarith [hunit ξ]

/-- Orthogonality of `interfaceNormal` to the unit tangent $(r'(\xi), z'(\xi))$:
$r'(\xi)(-z'(\xi)) + z'(\xi) r'(\xi) = 0$. -/
theorem interfaceNormal_dot_tangent (r z : ℝ → ℝ) (ξ : ℝ) :
    deriv r ξ * (interfaceNormal r z ξ).1 + deriv z ξ * (interfaceNormal r z ξ).2 = 0 := by
  simp only [interfaceNormal_fst, interfaceNormal_snd]
  ring

/-- Signed curvature $k(\xi) = r'(\xi) z''(\xi) - z'(\xi) r''(\xi)$ of the meridian curve. -/
noncomputable def interfaceCurvature (r z : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  deriv r ξ * deriv (deriv z) ξ - deriv z ξ * deriv (deriv r) ξ

lemma interfaceCurvature_def (r z : ℝ → ℝ) (ξ : ℝ) :
    interfaceCurvature r z ξ = deriv r ξ * deriv (deriv z) ξ - deriv z ξ * deriv (deriv r) ξ :=
  rfl

private lemma periodic_deriv {f : ℝ → ℝ} {L : ℝ} (hf : Function.Periodic f L) :
    Function.Periodic (deriv f) L := fun x ↦ by
  rw [← deriv_comp_add_const, hf.funext]

/-- Periodicity of `interfaceCurvature` when $r$ and $z$ are $L$-periodic. -/
theorem interfaceCurvature_periodic {L : ℝ} {r z : ℝ → ℝ}
    (hr : Function.Periodic r L) (hz : Function.Periodic z L) :
    Function.Periodic (interfaceCurvature r z) L := fun ξ ↦ by
  simp only [interfaceCurvature_def, (periodic_deriv hr) ξ, (periodic_deriv hz) ξ,
    (periodic_deriv (periodic_deriv hr)) ξ, (periodic_deriv (periodic_deriv hz)) ξ]

/-- Smoothness of `interfaceCurvature` when $r, z$ are $C^\infty$. -/
theorem contDiff_interfaceCurvature {r z : ℝ → ℝ}
    (hr : ContDiff ℝ (⊤ : ℕ∞) r) (hz : ContDiff ℝ (⊤ : ℕ∞) z) :
    ContDiff ℝ (⊤ : ℕ∞) (interfaceCurvature r z) := by
  have hdr : ContDiff ℝ (⊤ : ℕ∞) (deriv r) := ContDiff.deriv' (n := (⊤ : ℕ∞)) hr
  have hdz : ContDiff ℝ (⊤ : ℕ∞) (deriv z) := ContDiff.deriv' (n := (⊤ : ℕ∞)) hz
  have hd2r : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv r)) := ContDiff.deriv' (n := (⊤ : ℕ∞)) hdr
  have hd2z : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv z)) := ContDiff.deriv' (n := (⊤ : ℕ∞)) hdz
  exact (hdr.mul hd2z).sub (hdz.mul hd2r)

private lemma unit_speed_deriv_orth {r z : ℝ → ℝ} (hr : ContDiff ℝ 2 r) (hz : ContDiff ℝ 2 z)
    (hunit : ∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1) (ξ : ℝ) :
    deriv r ξ * deriv (deriv r) ξ + deriv z ξ * deriv (deriv z) ξ = 0 := by
  have hdr : Differentiable ℝ (deriv r) := (ContDiff.deriv' (n := 1) hr).differentiable (by simp)
  have hdz : Differentiable ℝ (deriv z) := (ContDiff.deriv' (n := 1) hz).differentiable (by simp)
  have h1 : HasDerivAt (deriv r) (deriv (deriv r) ξ) ξ := (hdr ξ).hasDerivAt
  have h2 : HasDerivAt (deriv z) (deriv (deriv z) ξ) ξ := (hdz ξ).hasDerivAt
  have hsum : HasDerivAt (fun t ↦ deriv r t ^ 2 + deriv z t ^ 2)
      (2 * deriv r ξ * deriv (deriv r) ξ + 2 * deriv z ξ * deriv (deriv z) ξ) ξ := by
    convert (h1.pow 2).add (h2.pow 2) using 1
    ring
  have h0 := hsum.unique ((hasDerivAt_const ξ (1 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hunit))
  linarith

/-- First Frenet equation in components: for a $C^2$ unit-speed curve,
$r''(\xi) = -k(\xi)\, z'(\xi)$. -/
theorem deriv_deriv_r_eq {r z : ℝ → ℝ} (hr : ContDiff ℝ 2 r) (hz : ContDiff ℝ 2 z)
    (hunit : ∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1) (ξ : ℝ) :
    deriv (deriv r) ξ = -interfaceCurvature r z ξ * deriv z ξ := by
  have horth := unit_speed_deriv_orth hr hz hunit ξ
  have hu := hunit ξ
  rw [interfaceCurvature_def]
  linear_combination -deriv (deriv r) ξ * hu + deriv r ξ * horth

/-- Second Frenet equation in components: for a $C^2$ unit-speed curve,
$z''(\xi) = k(\xi)\, r'(\xi)$. -/
theorem deriv_deriv_z_eq {r z : ℝ → ℝ} (hr : ContDiff ℝ 2 r) (hz : ContDiff ℝ 2 z)
    (hunit : ∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1) (ξ : ℝ) :
    deriv (deriv z) ξ = interfaceCurvature r z ξ * deriv r ξ := by
  have horth := unit_speed_deriv_orth hr hz hunit ξ
  have hu := hunit ξ
  rw [interfaceCurvature_def]
  linear_combination -deriv (deriv z) ξ * hu + deriv z ξ * horth

end InterfaceCurves

/-! ### Tubular Coordinate Map, Jacobian Determinant, Local Diffeomorphism, and Cutoffs -/

section TubularCoordinates

/-- Tubular normal coordinate change $\Psi(\xi, h) = (r(\xi) - h z'(\xi),\, z(\xi) + h r'(\xi))$
parameterizing an inner collar neighborhood $\mathscr{U}_-^m$ of $\Sigma^m$. -/
noncomputable def tubularMap (r z : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (r q.1 - q.2 * deriv z q.1, z q.1 + q.2 * deriv r q.1)

lemma tubularMap_def (r z : ℝ → ℝ) (q : ℝ × ℝ) :
    tubularMap r z q = (r q.1 - q.2 * deriv z q.1, z q.1 + q.2 * deriv r q.1) := rfl

@[simp, grind =]
lemma tubularMap_fst (r z : ℝ → ℝ) (q : ℝ × ℝ) :
    (tubularMap r z q).1 = r q.1 - q.2 * deriv z q.1 := rfl

@[simp, grind =]
lemma tubularMap_snd (r z : ℝ → ℝ) (q : ℝ × ℝ) :
    (tubularMap r z q).2 = z q.1 + q.2 * deriv r q.1 := rfl

@[simp, grind =]
lemma tubularMap_zero (r z : ℝ → ℝ) (ξ : ℝ) : tubularMap r z (ξ, 0) = (r ξ, z ξ) := by
  simp [tubularMap_def]

/-- Periodicity of `tubularMap` in the arc-length coordinate $\xi$ when $r, z$ are $L$-periodic. -/
theorem tubularMap_add_period_left {L : ℝ} {r z : ℝ → ℝ}
    (hr : Function.Periodic r L) (hz : Function.Periodic z L) (ξ h : ℝ) :
    tubularMap r z (ξ + L, h) = tubularMap r z (ξ, h) := by
  simp only [tubularMap_def, hr ξ, hz ξ, (periodic_deriv hr) ξ, (periodic_deriv hz) ξ]

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of the tubular map $\Psi$ when $r, z$ are $C^\infty$. -/
theorem contDiff_tubularMap {r z : ℝ → ℝ}
    (hr : ContDiff ℝ (⊤ : ℕ∞) r) (hz : ContDiff ℝ (⊤ : ℕ∞) z) :
    ContDiff ℝ (⊤ : ℕ∞) (tubularMap r z) := by
  have hdr : ContDiff ℝ (⊤ : ℕ∞) (deriv r) := ContDiff.deriv' (n := (⊤ : ℕ∞)) hr
  have hdz : ContDiff ℝ (⊤ : ℕ∞) (deriv z) := ContDiff.deriv' (n := (⊤ : ℕ∞)) hz
  exact ((hr.comp contDiff_fst).sub (contDiff_snd.mul (hdz.comp contDiff_fst))).prodMk
    ((hz.comp contDiff_fst).add (contDiff_snd.mul (hdr.comp contDiff_fst)))

/-- Exact $2 \times 2$ Jacobian matrix of $\Psi(\xi, h)$ at $q = (\xi, h)$:
$$\begin{pmatrix} (1 - h k(\xi)) r'(\xi) & -z'(\xi) \\
(1 - h k(\xi)) z'(\xi) & r'(\xi) \end{pmatrix}.$$ -/
noncomputable def tubularJacobianMatrix (r z : ℝ → ℝ) (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![
    ![(1 - q.2 * interfaceCurvature r z q.1) * deriv r q.1, -deriv z q.1],
    ![(1 - q.2 * interfaceCurvature r z q.1) * deriv z q.1, deriv r q.1]]

lemma tubularJacobianMatrix_def (r z : ℝ → ℝ) (q : ℝ × ℝ) :
    tubularJacobianMatrix r z q = Matrix.of ![
      ![(1 - q.2 * interfaceCurvature r z q.1) * deriv r q.1, -deriv z q.1],
      ![(1 - q.2 * interfaceCurvature r z q.1) * deriv z q.1, deriv r q.1]] := rfl

/-- Explicit inverse $2 \times 2$ Jacobian matrix of $\Psi(\xi, h)$ at $q = (\xi, h)$:
$$\frac{1}{1 - h k(\xi)}
\begin{pmatrix} r'(\xi) & z'(\xi) \\
-(1 - h k(\xi)) z'(\xi) & (1 - h k(\xi)) r'(\xi) \end{pmatrix}.$$ -/
noncomputable def tubularJacobianInvMatrix (r z : ℝ → ℝ) (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (1 - q.2 * interfaceCurvature r z q.1)) • Matrix.of ![
    ![deriv r q.1, deriv z q.1],
    ![-(1 - q.2 * interfaceCurvature r z q.1) * deriv z q.1,
      (1 - q.2 * interfaceCurvature r z q.1) * deriv r q.1]]

lemma tubularJacobianInvMatrix_def (r z : ℝ → ℝ) (q : ℝ × ℝ) :
    tubularJacobianInvMatrix r z q =
      (1 / (1 - q.2 * interfaceCurvature r z q.1)) • Matrix.of ![
        ![deriv r q.1, deriv z q.1],
        ![-(1 - q.2 * interfaceCurvature r z q.1) * deriv z q.1,
          (1 - q.2 * interfaceCurvature r z q.1) * deriv r q.1]] := rfl

private lemma tubularJacobianMatrix_mul_inv {r z : ℝ → ℝ}
    (hunit : ∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1) (q : ℝ × ℝ)
    (hdet : 1 - q.2 * interfaceCurvature r z q.1 ≠ 0) :
    tubularJacobianInvMatrix r z q * tubularJacobianMatrix r z q = 1 ∧
      tubularJacobianMatrix r z q * tubularJacobianInvMatrix r z q = 1 := by
  have hu : deriv r q.1 ^ 2 + deriv z q.1 ^ 2 = 1 := hunit q.1
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tubularJacobianMatrix_def, tubularJacobianInvMatrix_def,
        Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hdet]; linear_combination hu
    · ring
    · ring
    · field_simp [hdet]; linear_combination (1 - q.2 * interfaceCurvature r z q.1) * hu
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tubularJacobianMatrix_def, tubularJacobianInvMatrix_def,
        Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hdet]; linear_combination (1 - q.2 * interfaceCurvature r z q.1) * hu
    · ring
    · ring
    · field_simp [hdet]; linear_combination hu

/-- Exact Fr\'echet derivative of `tubularMap r z` at $q = (\xi, h)$ for any $C^2$ unit-speed
curve, represented by `tubularJacobianMatrix r z q`. -/
theorem hasFDerivAt_tubularMap {r z : ℝ → ℝ} (hr : ContDiff ℝ 2 r) (hz : ContDiff ℝ 2 z)
    (hunit : ∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1) (q : ℝ × ℝ) :
    HasFDerivAt (tubularMap r z)
      ((Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
        (tubularJacobianMatrix r z q)).toContinuousLinearMap) q := by
  have hr1 : HasDerivAt r (deriv r q.1) q.1 := (hr.differentiable (by simp) q.1).hasDerivAt
  have hz1 : HasDerivAt z (deriv z q.1) q.1 := (hz.differentiable (by simp) q.1).hasDerivAt
  have hdr : HasDerivAt (deriv r) (deriv (deriv r) q.1) q.1 :=
    ((ContDiff.deriv' (n := 1) hr).differentiable (by simp) q.1).hasDerivAt
  have hdz : HasDerivAt (deriv z) (deriv (deriv z) q.1) q.1 :=
    ((ContDiff.deriv' (n := 1) hz).differentiable (by simp) q.1).hasDerivAt
  have hr1p := hr1.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hz1p := hz1.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hdrp := hdr.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hdzp := hdz.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hprod1 := hr1p.sub (hasFDerivAt_snd.mul hdzp)
  have hprod2 := hz1p.add (hasFDerivAt_snd.mul hdrp)
  refine (hprod1.prodMk hprod2).congr_fderiv ?_
  have hA : tubularJacobianMatrix r z q =
      !![tubularJacobianMatrix r z q 0 0, tubularJacobianMatrix r z q 0 1;
        tubularJacobianMatrix r z q 1 0, tubularJacobianMatrix r z q 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hA, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hfr_r := deriv_deriv_r_eq hr hz hunit q.1
  have hfr_z := deriv_deriv_z_eq hr hz hunit q.1
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_
  · simp [tubularJacobianMatrix_def, hfr_z]; ring
  · simp [tubularJacobianMatrix_def, hfr_r]; ring

/-- Exact partial derivative formulas for the first and second components of `tubularMap r z` with
respect to $\xi$ and $h$. -/
theorem tubularMap_partials {r z : ℝ → ℝ} (hr : ContDiff ℝ 2 r) (hz : ContDiff ℝ 2 z)
    (hunit : ∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1) (ξ h : ℝ) :
    (fderiv ℝ (tubularMap r z) (ξ, h) (1, 0)).1 =
      (1 - h * interfaceCurvature r z ξ) * deriv r ξ ∧
    (fderiv ℝ (tubularMap r z) (ξ, h) (0, 1)).1 = -deriv z ξ ∧
    (fderiv ℝ (tubularMap r z) (ξ, h) (1, 0)).2 =
      (1 - h * interfaceCurvature r z ξ) * deriv z ξ ∧
    (fderiv ℝ (tubularMap r z) (ξ, h) (0, 1)).2 = deriv r ξ := by
  rw [(hasFDerivAt_tubularMap hr hz hunit (ξ, h)).fderiv]
  have hA : tubularJacobianMatrix r z (ξ, h) =
      !![tubularJacobianMatrix r z (ξ, h) 0 0, tubularJacobianMatrix r z (ξ, h) 0 1;
        tubularJacobianMatrix r z (ξ, h) 1 0, tubularJacobianMatrix r z (ξ, h) 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hA, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  simp [tubularJacobianMatrix_def]

/-- Exact Jacobian determinant of `tubularMap r z` at $(\xi, h)$:
$\det D\Psi(\xi, h) = 1 - h\, k(\xi)$. -/
theorem det_fderiv_tubularMap {r z : ℝ → ℝ} (hr : ContDiff ℝ 2 r) (hz : ContDiff ℝ 2 z)
    (hunit : ∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1) (ξ h : ℝ) :
    (fderiv ℝ (tubularMap r z) (ξ, h)).det = 1 - h * interfaceCurvature r z ξ := by
  rw [(hasFDerivAt_tubularMap hr hz hunit (ξ, h)).fderiv,
    LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two]
  simp only [tubularJacobianMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hu := hunit ξ
  calc (1 - h * interfaceCurvature r z ξ) * deriv r ξ * deriv r ξ -
        (-deriv z ξ) * ((1 - h * interfaceCurvature r z ξ) * deriv z ξ)
      = (1 - h * interfaceCurvature r z ξ) * (deriv r ξ ^ 2 + deriv z ξ ^ 2) := by ring
    _ = 1 - h * interfaceCurvature r z ξ := by rw [hu, mul_one]

/-- Strict positivity of the Jacobian determinant $\det D\Psi(\xi, h) = 1 - h k(\xi) > 0$
under the curvature-depth bound $h_0 K < 1$ on $0 \le h < h_0$ (with $|k(\xi)| \le K$). -/
theorem tubularMap_jacobian_det_pos_of_curv_bound {r z : ℝ → ℝ} (hr : ContDiff ℝ 2 r)
    (hz : ContDiff ℝ 2 z) (hunit : ∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1)
    {h₀ K : ℝ} (hK : ∀ ξ : ℝ, |interfaceCurvature r z ξ| ≤ K) (hb : h₀ * K < 1)
    {ξ h : ℝ} (hh0 : 0 ≤ h) (hh : h < h₀) :
    0 < (fderiv ℝ (tubularMap r z) (ξ, h)).det := by
  rw [det_fderiv_tubularMap hr hz hunit ξ h]
  have hK_nn : 0 ≤ K := (abs_nonneg _).trans (hK ξ)
  have h1 : h * interfaceCurvature r z ξ ≤ h * K :=
    mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans (hK ξ)) hh0
  have h2 : h * K ≤ h₀ * K := mul_le_mul_of_nonneg_right hh.le hK_nn
  linarith

/-- Local $C^\infty$-diffeomorphism theorem for `tubularMap r z` at any $(\xi, h)$ where
$1 - h k(\xi) \ne 0$: produces an `OpenPartialHomeomorph` extending `tubularMap r z` around
$(\xi, h)$ whose inverse is $C^\infty$ at $\Psi(\xi, h)$ with Fr\'echet derivative equal to the
explicit inverse Jacobian matrix `tubularJacobianInvMatrix`. -/
theorem exists_local_diffeo_tubularMap {r z : ℝ → ℝ}
    (hr : ContDiff ℝ (⊤ : ℕ∞) r) (hz : ContDiff ℝ (⊤ : ℕ∞) z)
    (hunit : ∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1) (ξ h : ℝ)
    (hdet : 1 - h * interfaceCurvature r z ξ ≠ 0) :
    ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (Φ : ℝ × ℝ → ℝ × ℝ) = tubularMap r z ∧
      (ξ, h) ∈ Φ.source ∧
      tubularMap r z (ξ, h) ∈ Φ.target ∧
      ContDiffAt ℝ (⊤ : ℕ∞) Φ.symm (tubularMap r z (ξ, h)) ∧
      fderiv ℝ Φ.symm (tubularMap r z (ξ, h)) =
        (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
          (tubularJacobianInvMatrix r z (ξ, h))).toContinuousLinearMap := by
  let q : ℝ × ℝ := (ξ, h)
  let A_clm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
      (tubularJacobianMatrix r z q)).toContinuousLinearMap
  let B_clm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
      (tubularJacobianInvMatrix r z q)).toContinuousLinearMap
  obtain ⟨hBA, hAB⟩ := tubularJacobianMatrix_mul_inv hunit q hdet
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse A_clm B_clm
    (fun v ↦ by
      change (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) (tubularJacobianInvMatrix r z q))
        ((Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) (tubularJacobianMatrix r z q)) v) = v
      rw [← LinearMap.comp_apply, ← Matrix.toLin_mul, hBA, Matrix.toLin_one]; rfl)
    (fun v ↦ by
      change (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) (tubularJacobianMatrix r z q))
        ((Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) (tubularJacobianInvMatrix r z q)) v) = v
      rw [← LinearMap.comp_apply, ← Matrix.toLin_mul, hAB, Matrix.toLin_one]; rfl)
  have hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) (tubularMap r z) q :=
    (contDiff_tubularMap hr hz).contDiffAt
  have he_fderiv : HasFDerivAt (tubularMap r z) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q :=
    hasFDerivAt_tubularMap (hr.of_le (by simp)) (hz.of_le (by simp)) hunit q
  let Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
    hf_cd.toOpenPartialHomeomorph (tubularMap r z) he_fderiv (by simp)
  have hstrict : HasStrictFDerivAt (tubularMap r z) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q :=
    hf_cd.hasStrictFDerivAt he_fderiv (by simp)
  refine ⟨Φ, rfl, hf_cd.mem_toOpenPartialHomeomorph_source he_fderiv (by simp),
    hf_cd.image_mem_toOpenPartialHomeomorph_target he_fderiv (by simp),
    hf_cd.to_localInverse he_fderiv (by simp), ?_⟩
  exact (hstrict.to_localInverse.hasFDerivAt).fderiv

/-- Curvature-bounded tubular neighborhood diffeomorphism theorem (`Appendix A`, `main.tex:576`):
when $\forall \xi, |k(\xi)| \le K$ and $h_0 K < 1$, `tubularMap r z` is a local
$C^\infty$-diffeomorphism at every $(\xi, h)$ with $0 \le h < h_0$. -/
theorem exists_local_diffeo_tubularMap_of_curv_bound {r z : ℝ → ℝ}
    (hr : ContDiff ℝ (⊤ : ℕ∞) r) (hz : ContDiff ℝ (⊤ : ℕ∞) z)
    (hunit : ∀ ξ : ℝ, deriv r ξ ^ 2 + deriv z ξ ^ 2 = 1)
    {h₀ K : ℝ} (hK : ∀ ξ : ℝ, |interfaceCurvature r z ξ| ≤ K) (hb : h₀ * K < 1)
    {ξ h : ℝ} (hh0 : 0 ≤ h) (hh : h < h₀) :
    ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (Φ : ℝ × ℝ → ℝ × ℝ) = tubularMap r z ∧
      (ξ, h) ∈ Φ.source ∧
      tubularMap r z (ξ, h) ∈ Φ.target ∧
      ContDiffAt ℝ (⊤ : ℕ∞) Φ.symm (tubularMap r z (ξ, h)) ∧
      fderiv ℝ Φ.symm (tubularMap r z (ξ, h)) =
        (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
          (tubularJacobianInvMatrix r z (ξ, h))).toContinuousLinearMap := by
  have hpos : 0 < (fderiv ℝ (tubularMap r z) (ξ, h)).det :=
    tubularMap_jacobian_det_pos_of_curv_bound (hr.of_le (by simp)) (hz.of_le (by simp))
      hunit hK hb hh0 hh
  rw [det_fderiv_tubularMap (hr.of_le (by simp)) (hz.of_le (by simp)) hunit ξ h] at hpos
  exact exists_local_diffeo_tubularMap hr hz hunit ξ h hpos.ne'

end TubularCoordinates

/-! ### Circle and Vertical Cylinder Instantiations and Smooth Cutoffs -/

section TubularInstancesAndCutoffs

/-- Radial coordinate $r(\xi) = R_0 + \rho_0 \cos(\xi / \rho_0)$ of a torus meridian circle of
minor radius $\rho_0 > 0$ centered at $(R_0, 0)$. -/
noncomputable def circleInterfaceR (R₀ ρ₀ ξ : ℝ) : ℝ := R₀ + ρ₀ * Real.cos (ξ / ρ₀)

/-- Axial coordinate $z(\xi) = \rho_0 \sin(\xi / \rho_0)$ of a torus meridian circle of minor
radius $\rho_0 > 0$. -/
noncomputable def circleInterfaceZ (ρ₀ ξ : ℝ) : ℝ := ρ₀ * Real.sin (ξ / ρ₀)

lemma circleInterfaceR_def (R₀ ρ₀ ξ : ℝ) :
    circleInterfaceR R₀ ρ₀ ξ = R₀ + ρ₀ * Real.cos (ξ / ρ₀) := rfl

lemma circleInterfaceZ_def (ρ₀ ξ : ℝ) :
    circleInterfaceZ ρ₀ ξ = ρ₀ * Real.sin (ξ / ρ₀) := rfl

private lemma deriv_circleInterfaceR (R₀ ρ₀ : ℝ) (hρ : 0 < ρ₀) :
    deriv (circleInterfaceR R₀ ρ₀) = fun t ↦ -Real.sin (t / ρ₀) := by
  ext t
  have h1 : HasDerivAt (fun s : ℝ ↦ s / ρ₀) (1 / ρ₀) t := by
    simpa using (hasDerivAt_id t).div_const ρ₀
  have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (s / ρ₀)) (-Real.sin (t / ρ₀) * (1 / ρ₀)) t :=
    HasDerivAt.comp (h₂ := Real.cos) t (Real.hasDerivAt_cos (t / ρ₀)) h1
  have h2 : HasDerivAt (circleInterfaceR R₀ ρ₀)
      (0 + ρ₀ * (-Real.sin (t / ρ₀) * (1 / ρ₀))) t :=
    (hasDerivAt_const t R₀).add (hc.const_mul ρ₀)
  rw [h2.deriv, zero_add]
  field_simp [hρ.ne']

private lemma deriv_circleInterfaceZ (ρ₀ : ℝ) (hρ : 0 < ρ₀) :
    deriv (circleInterfaceZ ρ₀) = fun t ↦ Real.cos (t / ρ₀) := by
  ext t
  have h1 : HasDerivAt (fun s : ℝ ↦ s / ρ₀) (1 / ρ₀) t := by
    simpa using (hasDerivAt_id t).div_const ρ₀
  have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (s / ρ₀)) (Real.cos (t / ρ₀) * (1 / ρ₀)) t :=
    HasDerivAt.comp (h₂ := Real.sin) t (Real.hasDerivAt_sin (t / ρ₀)) h1
  have h2 : HasDerivAt (circleInterfaceZ ρ₀) (ρ₀ * (Real.cos (t / ρ₀) * (1 / ρ₀))) t :=
    hs.const_mul ρ₀
  rw [h2.deriv]
  field_simp [hρ.ne']

/-- The circle of minor radius $\rho_0 > 0$ centered at $(R_0, 0)$ with $R_0 > \rho_0$ is a closed
$2\pi \rho_0$-periodic arc-length interface curve. -/
theorem isArcLengthInterfaceCurve_circle {R₀ ρ₀ : ℝ} (hρ : 0 < ρ₀) (hR : ρ₀ < R₀) :
    IsArcLengthInterfaceCurve (2 * Real.pi * ρ₀)
      (circleInterfaceR R₀ ρ₀) (circleInterfaceZ ρ₀) := by
  rw [isArcLengthInterfaceCurve_iff]
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add (contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_id.div_const ρ₀)))
  · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const ρ₀))
  · intro ξ
    simp only [circleInterfaceR_def, add_div, mul_div_cancel_right₀ _ hρ.ne', Real.cos_add_two_pi]
  · intro ξ
    simp only [circleInterfaceZ_def, add_div, mul_div_cancel_right₀ _ hρ.ne', Real.sin_add_two_pi]
  · intro ξ
    have hcos : -1 ≤ Real.cos (ξ / ρ₀) := Real.neg_one_le_cos (ξ / ρ₀)
    dsimp [circleInterfaceR]
    nlinarith
  · intro ξ
    rw [deriv_circleInterfaceR R₀ ρ₀ hρ, deriv_circleInterfaceZ ρ₀ hρ]
    have hsc := Real.sin_sq_add_cos_sq (ξ / ρ₀)
    linarith [show (-Real.sin (ξ / ρ₀)) ^ 2 = Real.sin (ξ / ρ₀) ^ 2 by ring]

/-- Constant signed curvature $k(\xi) = 1 / \rho_0$ on the circle interface of minor radius
$\rho_0 > 0$. -/
theorem interfaceCurvature_circle {R₀ ρ₀ : ℝ} (hρ : 0 < ρ₀) (ξ : ℝ) :
    interfaceCurvature (circleInterfaceR R₀ ρ₀) (circleInterfaceZ ρ₀) ξ = 1 / ρ₀ := by
  rw [interfaceCurvature_def, deriv_circleInterfaceR R₀ ρ₀ hρ, deriv_circleInterfaceZ ρ₀ hρ]
  have h1 : HasDerivAt (fun s : ℝ ↦ s / ρ₀) (1 / ρ₀) ξ := by
    simpa using (hasDerivAt_id ξ).div_const ρ₀
  have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (s / ρ₀)) (Real.cos (ξ / ρ₀) * (1 / ρ₀)) ξ :=
    HasDerivAt.comp (h₂ := Real.sin) ξ (Real.hasDerivAt_sin (ξ / ρ₀)) h1
  have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (s / ρ₀)) (-Real.sin (ξ / ρ₀) * (1 / ρ₀)) ξ :=
    HasDerivAt.comp (h₂ := Real.cos) ξ (Real.hasDerivAt_cos (ξ / ρ₀)) h1
  have hneg_sin : deriv (fun t : ℝ ↦ -Real.sin (t / ρ₀)) ξ = -(Real.cos (ξ / ρ₀) * (1 / ρ₀)) :=
    hs.neg.deriv
  have hcos : deriv (fun t : ℝ ↦ Real.cos (t / ρ₀)) ξ = -Real.sin (ξ / ρ₀) * (1 / ρ₀) := hc.deriv
  dsimp only
  rw [hneg_sin, hcos]
  have hsc := Real.sin_sq_add_cos_sq (ξ / ρ₀)
  calc (-Real.sin (ξ / ρ₀)) * (-Real.sin (ξ / ρ₀) * (1 / ρ₀)) -
        Real.cos (ξ / ρ₀) * (-(Real.cos (ξ / ρ₀) * (1 / ρ₀)))
      = (1 / ρ₀) * (Real.sin (ξ / ρ₀) ^ 2 + Real.cos (ξ / ρ₀) ^ 2) := by ring
    _ = 1 / ρ₀ := by rw [hsc, mul_one]

/-- Radial coordinate $r(\xi) = R_1$ of the vertical cylindrical interface at radius $R_1 > 0$. -/
def cylinderInterfaceR (R₁ _ξ : ℝ) : ℝ := R₁

/-- Axial coordinate $z(\xi) = \xi$ of the vertical cylindrical interface. -/
def cylinderInterfaceZ (ξ : ℝ) : ℝ := ξ

lemma cylinderInterfaceR_def (R₁ ξ : ℝ) : cylinderInterfaceR R₁ ξ = R₁ := rfl

lemma cylinderInterfaceZ_def (ξ : ℝ) : cylinderInterfaceZ ξ = ξ := rfl

/-- For any $R_1 > 0$, the vertical cylinder line $\xi \mapsto (R_1, \xi)$ satisfies
`IsLocalArcLengthCurve`. -/
theorem isLocalArcLengthCurve_cylinder {R₁ : ℝ} (hR₁ : 0 < R₁) :
    IsLocalArcLengthCurve (cylinderInterfaceR R₁) cylinderInterfaceZ := by
  rw [isLocalArcLengthCurve_iff]
  refine ⟨contDiff_const, contDiff_id, fun _ ↦ hR₁, fun ξ ↦ ?_⟩
  have hr : deriv (cylinderInterfaceR R₁) ξ = 0 := by
    rw [show cylinderInterfaceR R₁ = fun _ ↦ R₁ from rfl, deriv_const]
  have hz : deriv cylinderInterfaceZ ξ = 1 := by
    rw [show cylinderInterfaceZ = (fun t : ℝ ↦ t) from rfl, deriv_id'']
  rw [hr, hz]
  norm_num

/-- Inward normal vector $n(\xi) = (-1, 0)$ on the vertical cylinder interface $(R_1, \xi)$. -/
theorem interfaceNormal_cylinder (R₁ ξ : ℝ) :
    interfaceNormal (cylinderInterfaceR R₁) cylinderInterfaceZ ξ = (-1, 0) := by
  have hr : deriv (cylinderInterfaceR R₁) ξ = 0 := by
    rw [show cylinderInterfaceR R₁ = fun _ ↦ R₁ from rfl, deriv_const]
  have hz : deriv cylinderInterfaceZ ξ = 1 := by
    rw [show cylinderInterfaceZ = (fun t : ℝ ↦ t) from rfl, deriv_id'']
  simp [interfaceNormal_def, hr, hz]

/-- Zero curvature $k(\xi) = 0$ on the vertical cylinder interface $(R_1, \xi)$. -/
theorem interfaceCurvature_cylinder (R₁ ξ : ℝ) :
    interfaceCurvature (cylinderInterfaceR R₁) cylinderInterfaceZ ξ = 0 := by
  have h1 : deriv (cylinderInterfaceR R₁) = 0 := by
    ext t; rw [show cylinderInterfaceR R₁ = fun _ ↦ R₁ from rfl, deriv_const]; rfl
  have h2 : deriv cylinderInterfaceZ = fun _ ↦ (1 : ℝ) := by
    ext t; rw [show cylinderInterfaceZ = (fun s : ℝ ↦ s) from rfl, deriv_id'']
  rw [interfaceCurvature_def, h1, h2]
  simp

/-- Tubular coordinate evaluation $\Psi(\xi, h) = (R_1 - h, \xi)$ on the vertical cylinder
interface $(R_1, \xi)$. -/
theorem tubularMap_cylinder (R₁ ξ h : ℝ) :
    tubularMap (cylinderInterfaceR R₁) cylinderInterfaceZ (ξ, h) = (R₁ - h, ξ) := by
  have hr : deriv (cylinderInterfaceR R₁) ξ = 0 := by
    rw [show cylinderInterfaceR R₁ = fun _ ↦ R₁ from rfl, deriv_const]
  have hz : deriv cylinderInterfaceZ ξ = 1 := by
    rw [show cylinderInterfaceZ = (fun t : ℝ ↦ t) from rfl, deriv_id'']
  simp [tubularMap_def, cylinderInterfaceR_def, cylinderInterfaceZ_def, hr, hz]

/-- Smooth tubular cutoff predicate (`main.tex:308`): $0 < h_1 < h_0$,
$\chi \in C^\infty(\mathbb{R})$, $\chi(h) = 1$ for $|h| \le h_1$, and $\chi(h) = 0$ for
$h \ge h_0$. -/
def IsTubularCutoff (h₁ h₀ : ℝ) (χ : ℝ → ℝ) : Prop :=
  0 < h₁ ∧ h₁ < h₀ ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧
  (∀ h : ℝ, |h| ≤ h₁ → χ h = 1) ∧ (∀ h : ℝ, h₀ ≤ h → χ h = 0)

lemma isTubularCutoff_def (h₁ h₀ : ℝ) (χ : ℝ → ℝ) :
    IsTubularCutoff h₁ h₀ χ ↔
      0 < h₁ ∧ h₁ < h₀ ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ h : ℝ, |h| ≤ h₁ → χ h = 1) ∧ (∀ h : ℝ, h₀ ≤ h → χ h = 0) := Iff.rfl

@[simp, grind =]
lemma isTubularCutoff_iff {h₁ h₀ : ℝ} {χ : ℝ → ℝ} :
    IsTubularCutoff h₁ h₀ χ ↔
      0 < h₁ ∧ h₁ < h₀ ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ h : ℝ, |h| ≤ h₁ → χ h = 1) ∧ (∀ h : ℝ, h₀ ≤ h → χ h = 0) := Iff.rfl

/-- Existence of a genuine smooth tubular cutoff function $\chi \in C^\infty(\mathbb{R})$ for any
radii $0 < h_1 < h_0$, constructed from Mathlib's `Real.smoothTransition`. -/
theorem exists_isTubularCutoff {h₁ h₀ : ℝ} (hh₁ : 0 < h₁) (hh : h₁ < h₀) :
    ∃ χ : ℝ → ℝ, IsTubularCutoff h₁ h₀ χ := by
  refine ⟨fun h ↦ Real.smoothTransition ((h₀ - h) / (h₀ - h₁)), hh₁, hh, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  · intro h hle
    refine Real.smoothTransition.one_of_one_le ?_
    have hup : h ≤ h₁ := (abs_le.mp hle).2
    rw [le_div_iff₀ (sub_pos.mpr hh)]
    linarith
  · intro h hge
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) (sub_pos.mpr hh).le)

end TubularInstancesAndCutoffs

/-! ### Boundary-Layer Profile ODEs and Erratum 3a -/

section BoundaryLayerProfiles

/-- Order-0 boundary-layer profile
$\mathfrak{A}_0(\xi, Y_3) = a_0\, \mathrm{e}^{-Y_3 / \hat{\alpha}}$ (`Eqs. (18)/(33)`). -/
noncomputable def profileA0 (a0 : ℂ) (Y₃ : ℝ) : ℂ :=
  a0 * Complex.exp (-(Y₃ : ℂ) / alphaHat)

lemma profileA0_def (a0 : ℂ) (Y₃ : ℝ) :
    profileA0 a0 Y₃ = a0 * Complex.exp (-(Y₃ : ℂ) / alphaHat) := rfl

@[simp, grind =]
lemma profileA0_zero (a0 : ℂ) : profileA0 a0 0 = a0 := by simp [profileA0_def]

/-- Order-1 boundary-layer profile as literally written in `Eqs. (20)/(36)` (`main.tex:350, 692`),
with the minus sign $-\frac{Y_3}{2}(k + z'/r)a_0$ matching $+C_1 \mathfrak{A}_0$. -/
noncomputable def profileA1Paper (δ₀ curvTerm : ℝ) (a0 a1 : ℂ) (Y₃ : ℝ) : ℂ :=
  ((1 / (alphaHat * (δ₀ : ℂ) ^ 2)) * a1 - ((Y₃ : ℂ) / 2) * (curvTerm : ℂ) * a0) *
    Complex.exp (-(Y₃ : ℂ) / alphaHat)

lemma profileA1Paper_def (δ₀ curvTerm : ℝ) (a0 a1 : ℂ) (Y₃ : ℝ) :
    profileA1Paper δ₀ curvTerm a0 a1 Y₃ =
      ((1 / (alphaHat * (δ₀ : ℂ) ^ 2)) * a1 - ((Y₃ : ℂ) / 2) * (curvTerm : ℂ) * a0) *
        Complex.exp (-(Y₃ : ℂ) / alphaHat) := rfl

@[simp, grind =]
lemma profileA1Paper_zero (δ₀ curvTerm : ℝ) (a0 a1 : ℂ) :
    profileA1Paper δ₀ curvTerm a0 a1 0 = (1 / (alphaHat * (δ₀ : ℂ) ^ 2)) * a1 := by
  simp [profileA1Paper_def]

/-- Repaired order-1 boundary-layer profile
$\mathfrak{A}_1(\xi, Y_3) = \bigl(\frac{1}{\hat{\alpha}\delta_0^2} a_1 +
\frac{Y_3}{2}(k + z'/r)a_0\bigr)\mathrm{e}^{-Y_3/\hat{\alpha}}$ solving
$(\partial_{Y_3}^2 - \hat{\alpha}^{-2})\mathfrak{A}_1 = -C_1 \mathfrak{A}_0 =
-(1/\hat{\alpha})(k + z'/r) a_0 \mathrm{e}^{-Y_3/\hat{\alpha}}$. -/
noncomputable def profileA1 (δ₀ curvTerm : ℝ) (a0 a1 : ℂ) (Y₃ : ℝ) : ℂ :=
  ((1 / (alphaHat * (δ₀ : ℂ) ^ 2)) * a1 + ((Y₃ : ℂ) / 2) * (curvTerm : ℂ) * a0) *
    Complex.exp (-(Y₃ : ℂ) / alphaHat)

lemma profileA1_def (δ₀ curvTerm : ℝ) (a0 a1 : ℂ) (Y₃ : ℝ) :
    profileA1 δ₀ curvTerm a0 a1 Y₃ =
      ((1 / (alphaHat * (δ₀ : ℂ) ^ 2)) * a1 + ((Y₃ : ℂ) / 2) * (curvTerm : ℂ) * a0) *
        Complex.exp (-(Y₃ : ℂ) / alphaHat) := rfl

@[simp, grind =]
lemma profileA1_zero (δ₀ curvTerm : ℝ) (a0 a1 : ℂ) :
    profileA1 δ₀ curvTerm a0 a1 0 = (1 / (alphaHat * (δ₀ : ℂ) ^ 2)) * a1 := by
  simp [profileA1_def]

private lemma inv_alphaHat_ne_zero : (1 / alphaHat) ≠ 0 := by
  intro h
  have hre := re_one_div_alphaHat
  rw [h, Complex.zero_re] at hre
  norm_num at hre

private lemma neg_div_alphaHat_eq (y : ℝ) :
    -(y : ℂ) / alphaHat = -(1 / alphaHat) * (y : ℂ) := by ring

private lemma hasDerivAt_exp_neg_div_alphaHat (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-(t : ℂ) / alphaHat))
      (-(1 / alphaHat) * Complex.exp (-(y : ℂ) / alphaHat)) y := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -(1 / alphaHat) * (t : ℂ)) (-(1 / alphaHat) * 1) y :=
    Complex.ofRealCLM.hasDerivAt.const_mul (-(1 / alphaHat))
  have heq : (fun t : ℝ ↦ Complex.exp (-(1 / alphaHat) * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (-(t : ℂ) / alphaHat) := funext fun t ↦ by rw [neg_div_alphaHat_eq]
  rw [← heq, neg_div_alphaHat_eq, mul_one] at *
  simpa [mul_comm] using hlin.cexp

private lemma tendsto_exp_neg_div_alphaHat_atTop :
    Tendsto (fun y : ℝ ↦ Complex.exp (-(y : ℂ) / alphaHat)) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun y : ℝ ↦ ‖Complex.exp (-(y : ℂ) / alphaHat)‖) atTop (𝓝 0) := by
    have heq : (fun y : ℝ ↦ ‖Complex.exp (-(y : ℂ) / alphaHat)‖) =
        fun y : ℝ ↦ Real.exp (-y) := funext fun y ↦ by
      rw [Complex.norm_exp, neg_div_alphaHat_eq]
      have hre : (-(1 / alphaHat) * (y : ℂ)).re = -y := by
        rw [neg_mul, Complex.neg_re, Complex.mul_re, re_one_div_alphaHat, im_one_div_alphaHat]
        simp
      rw [hre]
    rw [heq]
    exact Real.tendsto_exp_neg_atTop_nhds_zero
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

private lemma tendsto_coe_mul_exp_neg_div_alphaHat_atTop :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * Complex.exp (-(y : ℂ) / alphaHat)) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun y : ℝ ↦ ‖(y : ℂ) * Complex.exp (-(y : ℂ) / alphaHat)‖) atTop (𝓝 0) := by
    have heq : (fun y : ℝ ↦ ‖(y : ℂ) * Complex.exp (-(y : ℂ) / alphaHat)‖) =
        fun y : ℝ ↦ |y| * Real.exp (-y) := funext fun y ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, neg_div_alphaHat_eq]
      have hre : (-(1 / alphaHat) * (y : ℂ)).re = -y := by
        rw [neg_mul, Complex.neg_re, Complex.mul_re, re_one_div_alphaHat, im_one_div_alphaHat]
        simp
      rw [hre]
    rw [heq]
    refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    simp [abs_of_nonneg hy]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Exponential decay $\mathfrak{A}_0(Y_3) \to 0$ as $Y_3 \to +\infty$. -/
theorem tendsto_profileA0_atTop_nhds_zero (a0 : ℂ) :
    Tendsto (profileA0 a0) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ ↦ a0 * Complex.exp (-(y : ℂ) / alphaHat)) atTop (𝓝 (a0 * 0)) :=
    tendsto_const_nhds.mul tendsto_exp_neg_div_alphaHat_atTop
  rw [mul_zero] at h
  exact h.congr fun y ↦ (profileA0_def a0 y).symm

/-- Exponential decay $\mathfrak{A}_1(Y_3) \to 0$ as $Y_3 \to +\infty$ for `profileA1`. -/
theorem tendsto_profileA1_atTop_nhds_zero (δ₀ curvTerm : ℝ) (a0 a1 : ℂ) :
    Tendsto (profileA1 δ₀ curvTerm a0 a1) atTop (𝓝 0) := by
  set c₁ : ℂ := (1 / (alphaHat * (δ₀ : ℂ) ^ 2)) * a1
  set c₂ : ℂ := ((curvTerm : ℂ) * a0) / 2
  have h1 : Tendsto (fun y : ℝ ↦ c₁ * Complex.exp (-(y : ℂ) / alphaHat)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul tendsto_exp_neg_div_alphaHat_atTop
  have h2 : Tendsto (fun y : ℝ ↦ c₂ * ((y : ℂ) * Complex.exp (-(y : ℂ) / alphaHat)))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul tendsto_coe_mul_exp_neg_div_alphaHat_atTop
  have hsum : Tendsto (fun y : ℝ ↦
      c₁ * Complex.exp (-(y : ℂ) / alphaHat) +
        c₂ * ((y : ℂ) * Complex.exp (-(y : ℂ) / alphaHat))) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine hsum.congr fun y ↦ ?_
  dsimp [profileA1_def, c₁, c₂]
  ring

/-- Exponential decay of `profileA1Paper` as $Y_3 \to +\infty$. -/
theorem tendsto_profileA1Paper_atTop_nhds_zero (δ₀ curvTerm : ℝ) (a0 a1 : ℂ) :
    Tendsto (profileA1Paper δ₀ curvTerm a0 a1) atTop (𝓝 0) := by
  have h := tendsto_profileA1_atTop_nhds_zero δ₀ (-curvTerm) a0 a1
  refine h.congr fun y ↦ ?_
  simp only [profileA1Paper_def, profileA1_def, Complex.ofReal_neg]
  ring

private lemma linear_decaying_ode_general_sol {u : ℝ → ℂ}
    (hu : DifferentiableOn ℝ u (Set.Ioi 0))
    (hdu : DifferentiableOn ℝ (deriv u) (Set.Ioi 0))
    {lam : ℂ} (hlam_ne : lam ≠ 0)
    (hode : ∀ y > 0, deriv (deriv u) y - lam ^ 2 * u y = 0) :
    ∃ c₁ c₂ : ℂ, ∀ y > 0,
      u y = c₁ * Complex.exp (lam * (y : ℂ)) + c₂ * Complex.exp (-lam * (y : ℂ)) := by
  let w : ℝ → ℂ := fun y ↦ deriv u y + lam * u y
  have hw_diff : DifferentiableOn ℝ w (Set.Ioi 0) := fun y hy ↦
    (hdu.differentiableAt (isOpen_Ioi.mem_nhds hy)).differentiableWithinAt.add
      ((hu.differentiableAt (isOpen_Ioi.mem_nhds hy)).differentiableWithinAt.const_mul lam)
  have hw_deriv : ∀ y > 0, deriv w y = lam * w y := fun y hy ↦ by
    have h1 := (hdu.differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt
    have h2 := ((hu.differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt).const_mul lam
    have hsum : HasDerivAt w (deriv (deriv u) y + lam * deriv u y) y := h1.add h2
    rw [hsum.deriv]
    have hode_y := hode y hy
    dsimp [w]
    linear_combination hode_y
  let g1 : ℝ → ℂ := fun y ↦ Complex.exp (-lam * (y : ℂ)) * w y
  have hg1_diff : DifferentiableOn ℝ g1 (Set.Ioi 0) := fun y hy ↦ by
    have hexp : DifferentiableAt ℝ (fun t : ℝ ↦ Complex.exp (-lam * (t : ℂ))) y :=
      (Complex.ofRealCLM.differentiableAt.const_mul (-lam)).cexp
    exact (hexp.mul (hw_diff.differentiableAt (isOpen_Ioi.mem_nhds hy))).differentiableWithinAt
  have hg1_deriv : Set.EqOn (deriv g1) 0 (Set.Ioi 0) := fun y hy ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-lam * (t : ℂ)))
        (Complex.exp (-lam * (y : ℂ)) * (-lam)) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (-lam)).cexp
    have hw_y : HasDerivAt w (lam * w y) y := by
      rw [← hw_deriv y hy]
      exact (hw_diff.differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt
    have hprod : HasDerivAt g1 (Complex.exp (-lam * (y : ℂ)) * (-lam) * w y +
        Complex.exp (-lam * (y : ℂ)) * (lam * w y)) y := hexp.mul hw_y
    rw [hprod.deriv]
    simp only [Pi.zero_apply]
    ring
  obtain ⟨C, hC⟩ :=
    isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hg1_diff hg1_deriv
  have hw_eq : ∀ y > 0, w y = C * Complex.exp (lam * (y : ℂ)) := fun y hy ↦ by
    have hCy := hC y hy
    dsimp [g1] at hCy
    calc w y = Complex.exp (lam * (y : ℂ)) * (Complex.exp (-lam * (y : ℂ)) * w y) := by
          rw [← mul_assoc, ← Complex.exp_add]; simp
      _ = Complex.exp (lam * (y : ℂ)) * C := by rw [hCy]
      _ = C * Complex.exp (lam * (y : ℂ)) := mul_comm _ _
  let g2 : ℝ → ℂ := fun y ↦
    Complex.exp (lam * (y : ℂ)) * u y - (C / (2 * lam)) * Complex.exp (2 * lam * (y : ℂ))
  have hg2_diff : DifferentiableOn ℝ g2 (Set.Ioi 0) := fun y hy ↦ by
    have he1 : DifferentiableAt ℝ (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ))) y :=
      (Complex.ofRealCLM.differentiableAt.const_mul lam).cexp
    have he2 : DifferentiableAt ℝ (fun t : ℝ ↦ Complex.exp (2 * lam * (t : ℂ))) y :=
      (Complex.ofRealCLM.differentiableAt.const_mul (2 * lam)).cexp
    exact ((he1.mul (hu.differentiableAt (isOpen_Ioi.mem_nhds hy))).sub
      (he2.const_mul (C / (2 * lam)))).differentiableWithinAt
  have hg2_deriv : Set.EqOn (deriv g2) 0 (Set.Ioi 0) := fun y hy ↦ by
    have he1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)))
        (Complex.exp (lam * (y : ℂ)) * lam) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul lam).cexp
    have he2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (2 * lam * (t : ℂ)))
        (Complex.exp (2 * lam * (y : ℂ)) * (2 * lam)) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (2 * lam)).cexp
    have hu_y : HasDerivAt u (deriv u y) y :=
      (hu.differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt
    have hg2_y : HasDerivAt g2
        ((Complex.exp (lam * (y : ℂ)) * lam * u y + Complex.exp (lam * (y : ℂ)) * deriv u y) -
          (C / (2 * lam)) * (Complex.exp (2 * lam * (y : ℂ)) * (2 * lam))) y :=
      (he1.mul hu_y).sub (he2.const_mul (C / (2 * lam)))
    rw [hg2_y.deriv]
    simp only [Pi.zero_apply]
    have hwy : deriv u y = C * Complex.exp (lam * (y : ℂ)) - lam * u y := by
      have := hw_eq y hy
      dsimp [w] at this
      linear_combination this
    rw [hwy]
    have hexp2 : Complex.exp (2 * lam * (y : ℂ)) =
        Complex.exp (lam * (y : ℂ)) * Complex.exp (lam * (y : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hdiv : C / (2 * lam) * (Complex.exp (lam * (y : ℂ)) * Complex.exp (lam * (y : ℂ)) *
        (2 * lam)) = C * Complex.exp (lam * (y : ℂ)) * Complex.exp (lam * (y : ℂ)) := by
      have h2 : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam_ne
      calc C / (2 * lam) * (Complex.exp (lam * (y : ℂ)) * Complex.exp (lam * (y : ℂ)) *
            (2 * lam))
          = (C / (2 * lam) * (2 * lam)) *
              (Complex.exp (lam * (y : ℂ)) * Complex.exp (lam * (y : ℂ))) := by ring
        _ = C * (Complex.exp (lam * (y : ℂ)) * Complex.exp (lam * (y : ℂ))) := by
            rw [div_mul_cancel₀ _ h2]
        _ = C * Complex.exp (lam * (y : ℂ)) * Complex.exp (lam * (y : ℂ)) := by ring
    rw [hexp2, hdiv]
    ring
  obtain ⟨c₂, hc₂⟩ :=
    isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hg2_diff hg2_deriv
  refine ⟨C / (2 * lam), c₂, fun y hy ↦ ?_⟩
  have hcy := hc₂ y hy
  dsimp [g2] at hcy
  have hmul : Complex.exp (lam * (y : ℂ)) * u y =
      (C / (2 * lam)) * Complex.exp (2 * lam * (y : ℂ)) + c₂ := by
    linear_combination hcy
  calc u y = Complex.exp (-lam * (y : ℂ)) * (Complex.exp (lam * (y : ℂ)) * u y) := by
        rw [← mul_assoc, ← Complex.exp_add]; simp
    _ = Complex.exp (-lam * (y : ℂ)) *
          ((C / (2 * lam)) * Complex.exp (2 * lam * (y : ℂ)) + c₂) := by rw [hmul]
    _ = (C / (2 * lam)) * (Complex.exp (-lam * (y : ℂ)) * Complex.exp (2 * lam * (y : ℂ))) +
          c₂ * Complex.exp (-lam * (y : ℂ)) := by ring
    _ = (C / (2 * lam)) * Complex.exp (lam * (y : ℂ)) + c₂ * Complex.exp (-lam * (y : ℂ)) := by
        rw [← Complex.exp_add, show -lam * (y : ℂ) + 2 * lam * (y : ℂ) = lam * (y : ℂ) by ring]

private lemma decaying_homog_ode_unique {u : ℝ → ℂ}
    (hu : DifferentiableOn ℝ u (Set.Ioi 0))
    (hdu : DifferentiableOn ℝ (deriv u) (Set.Ioi 0))
    (hc : ContinuousWithinAt u (Set.Ici 0) 0)
    (a0 : ℂ)
    (hode : ∀ y > 0, deriv (deriv u) y - (1 / alphaHat) ^ 2 * u y = 0)
    (hu0 : u 0 = a0)
    (hlim : Tendsto u atTop (𝓝 0)) :
    ∀ y ≥ 0, u y = profileA0 a0 y := by
  set lam : ℂ := 1 / alphaHat
  have hlam_re : 0 < lam.re := by rw [re_one_div_alphaHat]; norm_num
  obtain ⟨c₁, c₂, hu_pos⟩ :=
    linear_decaying_ode_general_sol hu hdu inv_alphaHat_ne_zero hode
  have hc₁_zero : c₁ = 0 := by
    by_contra hc1_ne
    have hlim_neg : Tendsto (fun y : ℝ ↦ c₂ * Complex.exp (-lam * (y : ℂ))) atTop (𝓝 0) := by
      have hre_neg : Tendsto (fun y : ℝ ↦ Real.exp (-(lam.re * y))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlam_re)
      have hnorm : Tendsto (fun y : ℝ ↦ ‖c₂ * Complex.exp (-lam * (y : ℂ))‖) atTop (𝓝 0) := by
        have heq : (fun y : ℝ ↦ ‖c₂ * Complex.exp (-lam * (y : ℂ))‖) =
            fun y : ℝ ↦ ‖c₂‖ * Real.exp (-(lam.re * y)) := by
          ext y; rw [norm_mul, Complex.norm_exp]; simp
        rw [heq]
        simpa using hre_neg.const_mul ‖c₂‖
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    have hlim_pos : Tendsto (fun y : ℝ ↦ c₁ * Complex.exp (lam * (y : ℂ))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun y : ℝ ↦ u y - c₂ * Complex.exp (-lam * (y : ℂ))) atTop (𝓝 0) := by
        simpa using hlim.sub hlim_neg
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [hu_pos y hy]; ring
    have hnorm_pos : Tendsto (fun y : ℝ ↦ ‖c₁ * Complex.exp (lam * (y : ℂ))‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hlim_pos
    have hnorm_atTop : Tendsto (fun y : ℝ ↦ ‖c₁‖ * Real.exp (lam.re * y)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlam_re)).const_mul_atTop
        (norm_pos_iff.mpr hc1_ne)
    have heq_norm : (fun y : ℝ ↦ ‖c₁ * Complex.exp (lam * (y : ℂ))‖) =
        fun y : ℝ ↦ ‖c₁‖ * Real.exp (lam.re * y) := by
      ext y; rw [norm_mul, Complex.norm_exp]; simp
    rw [heq_norm] at hnorm_pos
    exact not_tendsto_atTop_of_tendsto_nhds hnorm_pos hnorm_atTop
  have hu_pos' : ∀ y > 0, u y = c₂ * Complex.exp (-lam * (y : ℂ)) := fun y hy ↦ by
    rw [hu_pos y hy, hc₁_zero, zero_mul, zero_add]
  have hc2_eq : c₂ = a0 := by
    have htend1 : Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (𝓝 a0) := by
      rw [← hu0]
      exact hc.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have htend2 : Tendsto (fun y : ℝ ↦ c₂ * Complex.exp (-lam * (y : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c₂) := by
      have hcont : Continuous (fun y : ℝ ↦ c₂ * Complex.exp (-lam * (y : ℂ))) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have htend1' : Tendsto (fun y : ℝ ↦ c₂ * Complex.exp (-lam * (y : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 a0) :=
      htend1.congr' (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hu_pos' y hy)
    exact tendsto_nhds_unique htend2 htend1'
  intro y hy
  rcases eq_or_lt_of_le hy with rfl | hy'
  · simp [hu0, profileA0_zero]
  · rw [hu_pos' y hy', hc2_eq, profileA0_def, neg_div_alphaHat_eq]

private lemma profileA0_second_deriv (a0 : ℂ) :
    ∀ y : ℝ, deriv (deriv (profileA0 a0)) y = (1 / alphaHat) ^ 2 * profileA0 a0 y := by
  have hd1 : deriv (profileA0 a0) =
      fun t : ℝ ↦ a0 * (-(1 / alphaHat)) * Complex.exp (-(t : ℂ) / alphaHat) := by
    ext t
    have h := (hasDerivAt_exp_neg_div_alphaHat t).const_mul a0
    rw [show profileA0 a0 = fun s : ℝ ↦ a0 * Complex.exp (-(s : ℂ) / alphaHat) from rfl, h.deriv]
    ring
  intro y
  rw [hd1]
  have h2 := (hasDerivAt_exp_neg_div_alphaHat y).const_mul (a0 * (-(1 / alphaHat)))
  rw [h2.deriv, profileA0_def]
  ring

private lemma profileA1_second_deriv_sub (δ₀ curvTerm : ℝ) (a0 a1 : ℂ) (y : ℝ) :
    deriv (deriv (profileA1 δ₀ curvTerm a0 a1)) y -
      (1 / alphaHat) ^ 2 * profileA1 δ₀ curvTerm a0 a1 y =
      -(1 / alphaHat) * (curvTerm : ℂ) * a0 * Complex.exp (-(y : ℂ) / alphaHat) := by
  set c₁ : ℂ := (1 / (alphaHat * (δ₀ : ℂ) ^ 2)) * a1
  set c₂ : ℂ := ((curvTerm : ℂ) * a0) / 2
  have hfun : profileA1 δ₀ curvTerm a0 a1 =
      fun t : ℝ ↦ (c₁ + (t : ℂ) * c₂) * Complex.exp (-(t : ℂ) / alphaHat) := by
    ext t; simp only [profileA1_def, c₁, c₂]; ring
  have hd1_at : ∀ t : ℝ, HasDerivAt (profileA1 δ₀ curvTerm a0 a1)
      ((c₂ - (1 / alphaHat) * (c₁ + (t : ℂ) * c₂)) * Complex.exp (-(t : ℂ) / alphaHat)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ c₁ + (s : ℂ) * c₂) (0 + 1 * c₂) t :=
      (hasDerivAt_const t c₁).add (Complex.ofRealCLM.hasDerivAt.mul_const c₂)
    have hprod := hlin.mul (hasDerivAt_exp_neg_div_alphaHat t)
    rw [hfun]
    convert hprod using 1
    ring
  have hd1 : deriv (profileA1 δ₀ curvTerm a0 a1) =
      fun t : ℝ ↦ (c₂ - (1 / alphaHat) * (c₁ + (t : ℂ) * c₂)) *
        Complex.exp (-(t : ℂ) / alphaHat) := funext fun t ↦ (hd1_at t).deriv
  have hlin2 : HasDerivAt (fun s : ℝ ↦ c₂ - (1 / alphaHat) * (c₁ + (s : ℂ) * c₂))
      (0 - (1 / alphaHat) * (0 + 1 * c₂)) y :=
    (hasDerivAt_const y c₂).sub
      (((hasDerivAt_const y c₁).add (Complex.ofRealCLM.hasDerivAt.mul_const c₂)).const_mul
        (1 / alphaHat))
  have hd2 : HasDerivAt (fun t : ℝ ↦ (c₂ - (1 / alphaHat) * (c₁ + (t : ℂ) * c₂)) *
      Complex.exp (-(t : ℂ) / alphaHat))
      ((0 - (1 / alphaHat) * (0 + 1 * c₂)) * Complex.exp (-(y : ℂ) / alphaHat) +
        (c₂ - (1 / alphaHat) * (c₁ + (y : ℂ) * c₂)) *
          (-(1 / alphaHat) * Complex.exp (-(y : ℂ) / alphaHat))) y :=
    hlin2.mul (hasDerivAt_exp_neg_div_alphaHat y)
  rw [hd1, hd2.deriv, hfun]
  dsimp only [c₁, c₂]
  ring

/-- Order-0 decaying boundary-layer ODE characterization (`Eqs. (32)--(33)`): a function $u$
decaying to $0$ as $Y_3 \to +\infty$ with $u(0) = a_0$ solves $u'' - \hat{\alpha}^{-2} u = 0$ on
$(0, +\infty)$ if and only if $u = \mathfrak{A}_0$ on $[0, \infty)$. -/
theorem profileA0_ode_iff {u : ℝ → ℂ} (hu : DifferentiableOn ℝ u (Set.Ioi 0))
    (hdu : DifferentiableOn ℝ (deriv u) (Set.Ioi 0))
    (hc : ContinuousWithinAt u (Set.Ici 0) 0) (a0 : ℂ) :
    ((∀ y > 0, deriv (deriv u) y - (1 / alphaHat) ^ 2 * u y = 0) ∧
      u 0 = a0 ∧ Tendsto u atTop (𝓝 0)) ↔
    (∀ y ≥ 0, u y = profileA0 a0 y) := by
  constructor
  · rintro ⟨hode, hu0, hlim⟩
    exact decaying_homog_ode_unique hu hdu hc a0 hode hu0 hlim
  · intro heq
    refine ⟨fun y hy ↦ ?_, ?_, ?_⟩
    · have hev_d : deriv u =ᶠ[𝓝 y] deriv (profileA0 a0) :=
        eventually_of_mem (Ioi_mem_nhds hy) fun t ht ↦
          Filter.EventuallyEq.deriv_eq
            (eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ heq s hs.le)
      rw [Filter.EventuallyEq.deriv_eq hev_d, heq y hy.le, profileA0_second_deriv, sub_self]
    · simpa [profileA0_zero] using heq 0 le_rfl
    · refine (tendsto_profileA0_atTop_nhds_zero a0).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      exact (heq y hy).symm

/-- Order-1 decaying boundary-layer ODE characterization (repaired sign matching Eq. (29)
`\label{vdelta}`): $u'' - \hat{\alpha}^{-2} u = -(1/\hat{\alpha}) \mathrm{curvTerm}\, a_0
\mathrm{e}^{-Y_3/\hat{\alpha}}$ on $(0, \infty)$ with $u(0) = (\hat{\alpha}\delta_0^2)^{-1} a_1$
and $u(Y_3) \to 0$ as $Y_3 \to +\infty$ holds if and only if
$u = \mathfrak{A}_1$ on $[0, \infty)$. -/
theorem profileA1_ode_iff {u : ℝ → ℂ} (hu : DifferentiableOn ℝ u (Set.Ioi 0))
    (hdu : DifferentiableOn ℝ (deriv u) (Set.Ioi 0))
    (hc : ContinuousWithinAt u (Set.Ici 0) 0) (δ₀ curvTerm : ℝ) (a0 a1 : ℂ) :
    ((∀ y > 0, deriv (deriv u) y - (1 / alphaHat) ^ 2 * u y =
        -(1 / alphaHat) * (curvTerm : ℂ) * a0 * Complex.exp (-(y : ℂ) / alphaHat)) ∧
      u 0 = (1 / (alphaHat * (δ₀ : ℂ) ^ 2)) * a1 ∧
      Tendsto u atTop (𝓝 0)) ↔
    (∀ y ≥ 0, u y = profileA1 δ₀ curvTerm a0 a1 y) := by
  let p : ℝ → ℂ := fun y ↦ ((y : ℂ) / 2) * (curvTerm : ℂ) * a0 * Complex.exp (-(y : ℂ) / alphaHat)
  have hp_cd : ContDiff ℝ (⊤ : ℕ∞) p := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ ((y : ℂ) / 2) * (curvTerm : ℂ) * a0) :=
      ((Complex.ofRealCLM.contDiff.div_const 2).mul contDiff_const).mul contDiff_const
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ Complex.exp (-(y : ℂ) / alphaHat)) :=
      ((Complex.ofRealCLM.contDiff.neg).div_const alphaHat).cexp
    exact h1.mul h2
  have hp_diff : Differentiable ℝ p := hp_cd.differentiable (by simp)
  have hdp_diff : Differentiable ℝ (deriv p) :=
    (ContDiff.deriv' (n := (⊤ : ℕ∞)) hp_cd).differentiable (by simp)
  have hp_zero : p 0 = 0 := by simp [p]
  have hp_ode : ∀ y : ℝ, deriv (deriv p) y - (1 / alphaHat) ^ 2 * p y =
      -(1 / alphaHat) * (curvTerm : ℂ) * a0 * Complex.exp (-(y : ℂ) / alphaHat) := fun y ↦ by
    have hp_eq : p = profileA1 δ₀ curvTerm a0 0 := funext fun t ↦ by simp [p, profileA1_def]
    rw [hp_eq]
    exact profileA1_second_deriv_sub δ₀ curvTerm a0 0 y
  have hp_lim : Tendsto p atTop (𝓝 0) := by
    have hp_eq : p = profileA1 δ₀ curvTerm a0 0 := funext fun t ↦ by simp [p, profileA1_def]
    rw [hp_eq]
    exact tendsto_profileA1_atTop_nhds_zero δ₀ curvTerm a0 0
  have hdiff_sub : ∀ y > 0, deriv (fun t ↦ u t - p t) y = deriv u y - deriv p y := fun y hy ↦
    ((hu.differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt.sub
      (hp_diff y).hasDerivAt).deriv
  have hd2_sub : ∀ y > 0,
      deriv (deriv (fun t ↦ u t - p t)) y = deriv (deriv u) y - deriv (deriv p) y := fun y hy ↦ by
    have hev : deriv (fun t ↦ u t - p t) =ᶠ[𝓝 y] fun t ↦ deriv u t - deriv p t :=
      eventually_of_mem (Ioi_mem_nhds hy) fun t ht ↦ hdiff_sub t ht
    rw [hev.deriv_eq]
    exact ((hdu.differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt.sub
      (hdp_diff y).hasDerivAt).deriv
  constructor
  · rintro ⟨hode, hu0, hlim⟩
    let v : ℝ → ℂ := fun y ↦ u y - p y
    have hv_diff : DifferentiableOn ℝ v (Set.Ioi 0) := fun y hy ↦
      ((hu.differentiableAt (isOpen_Ioi.mem_nhds hy)).sub (hp_diff y)).differentiableWithinAt
    have hdv_diff : DifferentiableOn ℝ (deriv v) (Set.Ioi 0) := fun y hy ↦ by
      have hev : deriv v =ᶠ[𝓝 y] fun t ↦ deriv u t - deriv p t :=
        eventually_of_mem (Ioi_mem_nhds hy) fun t ht ↦ hdiff_sub t ht
      have hd_at : DifferentiableAt ℝ (fun t ↦ deriv u t - deriv p t) y :=
        (hdu.differentiableAt (isOpen_Ioi.mem_nhds hy)).sub (hdp_diff y)
      exact (hd_at.congr_of_eventuallyEq hev).differentiableWithinAt
    have hvc : ContinuousWithinAt v (Set.Ici 0) 0 :=
      hc.sub (hp_diff.continuous.continuousWithinAt)
    have hv_ode : ∀ y > 0, deriv (deriv v) y - (1 / alphaHat) ^ 2 * v y = 0 := fun y hy ↦ by
      rw [hd2_sub y hy]
      dsimp only [v]
      linear_combination hode y hy - hp_ode y
    have hv0 : v 0 = (1 / (alphaHat * (δ₀ : ℂ) ^ 2)) * a1 := by
      dsimp [v]; rw [hu0, hp_zero, sub_zero]
    have hv_lim : Tendsto v atTop (𝓝 0) := by simpa [v] using hlim.sub hp_lim
    have hv_sol := decaying_homog_ode_unique hv_diff hdv_diff hvc
      ((1 / (alphaHat * (δ₀ : ℂ) ^ 2)) * a1) hv_ode hv0 hv_lim
    intro y hy
    have hvy := hv_sol y hy
    dsimp [v, profileA0, p] at hvy
    rw [profileA1_def]
    linear_combination hvy
  · intro heq
    refine ⟨fun y hy ↦ ?_, ?_, ?_⟩
    · have hev_d : deriv u =ᶠ[𝓝 y] deriv (profileA1 δ₀ curvTerm a0 a1) :=
        eventually_of_mem (Ioi_mem_nhds hy) fun t ht ↦
          Filter.EventuallyEq.deriv_eq
            (eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ heq s hs.le)
      rw [Filter.EventuallyEq.deriv_eq hev_d, heq y hy.le, profileA1_second_deriv_sub]
    · simpa [profileA1_zero] using heq 0 le_rfl
    · refine (tendsto_profileA1_atTop_nhds_zero δ₀ curvTerm a0 a1).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      exact (heq y hy).symm

/-- Exact ODE satisfied by `profileA1Paper` (with the paper's printed minus sign on the linear
term, corresponding to the opposite sign
$+(1/\hat{\alpha})(k + z'/r)a_0 \mathrm{e}^{-Y_3/\hat{\alpha}}$ on the right-hand side). -/
theorem profileA1Paper_satisfies_plus_ode (δ₀ curvTerm : ℝ) (a0 a1 : ℂ) :
    (∀ y > 0, deriv (deriv (profileA1Paper δ₀ curvTerm a0 a1)) y -
        (1 / alphaHat) ^ 2 * profileA1Paper δ₀ curvTerm a0 a1 y =
      (1 / alphaHat) * (curvTerm : ℂ) * a0 * Complex.exp (-(y : ℂ) / alphaHat)) ∧
    profileA1Paper δ₀ curvTerm a0 a1 0 = (1 / (alphaHat * (δ₀ : ℂ) ^ 2)) * a1 ∧
    Tendsto (profileA1Paper δ₀ curvTerm a0 a1) atTop (𝓝 0) := by
  have heq : profileA1Paper δ₀ curvTerm a0 a1 = profileA1 δ₀ (-curvTerm) a0 a1 := funext fun y ↦ by
    simp [profileA1Paper_def, profileA1_def, sub_eq_add_neg]
  refine ⟨fun y _ ↦ ?_, profileA1Paper_zero δ₀ curvTerm a0 a1,
    tendsto_profileA1Paper_atTop_nhds_zero δ₀ curvTerm a0 a1⟩
  rw [heq, profileA1_second_deriv_sub]
  simp [neg_mul]

/-- **Erratum 3a (`Eq. (35)`, `main.tex:686`)**: the literal constant-RHS
ODE $(\partial_{Y_3}^2 - \hat{\alpha}^{-2}) u = \frac{1}{\hat{\alpha}} \mathrm{curvTerm}\, a_0$
(omitting the factor $\mathrm{e}^{-Y_3 / \hat{\alpha}}$) admits **no** twice-differentiable
solution on $(0, +\infty)$ satisfying $u(Y_3) \to 0$ as $Y_3 \to +\infty$ whenever
$\mathrm{curvTerm} \cdot a_0 \ne 0$. -/
theorem erratum_profileA1_constant_rhs_no_decaying_solution {curvTerm : ℝ} {a0 : ℂ}
    (hne : (curvTerm : ℂ) * a0 ≠ 0) {u : ℝ → ℂ}
    (hu : DifferentiableOn ℝ u (Set.Ioi 0))
    (hdu : DifferentiableOn ℝ (deriv u) (Set.Ioi 0))
    (hode : ∀ y > 0, deriv (deriv u) y - (1 / alphaHat) ^ 2 * u y =
      (1 / alphaHat) * (curvTerm : ℂ) * a0) :
    ¬ Tendsto u atTop (𝓝 0) := by
  intro hlim
  set lam : ℂ := 1 / alphaHat
  set rhs : ℂ := lam * (curvTerm : ℂ) * a0
  have hlam_re : 0 < lam.re := by rw [re_one_div_alphaHat]; norm_num
  have hrhs_ne : rhs ≠ 0 := mul_ne_zero (mul_ne_zero inv_alphaHat_ne_zero
    (fun h ↦ hne (by simp [h]))) (fun h ↦ hne (by simp [h]))
  set constSol : ℂ := rhs / lam ^ 2
  have hconst_ne : constSol ≠ 0 := div_ne_zero hrhs_ne (pow_ne_zero 2 inv_alphaHat_ne_zero)
  let v : ℝ → ℂ := fun y ↦ u y + constSol
  have hv_diff : DifferentiableOn ℝ v (Set.Ioi 0) := fun y hy ↦
    ((hu.differentiableAt (isOpen_Ioi.mem_nhds hy)).add_const constSol).differentiableWithinAt
  have hv_deriv_eq : ∀ y > 0, deriv v y = deriv u y := fun y hy ↦
    ((hu.differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt.add_const constSol).deriv
  have hdv_diff : DifferentiableOn ℝ (deriv v) (Set.Ioi 0) := fun y hy ↦
    (hdu.differentiableAt (isOpen_Ioi.mem_nhds hy)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hy) fun t ht ↦ hv_deriv_eq t ht)
      |>.differentiableWithinAt
  have hv_ode : ∀ y > 0, deriv (deriv v) y - lam ^ 2 * v y = 0 := fun y hy ↦ by
    have hev : deriv v =ᶠ[𝓝 y] deriv u :=
      eventually_of_mem (Ioi_mem_nhds hy) fun t ht ↦ hv_deriv_eq t ht
    rw [hev.deriv_eq]
    have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 inv_alphaHat_ne_zero
    have hmul : lam ^ 2 * constSol = rhs := mul_div_cancel₀ rhs hlam2
    dsimp only [v]
    linear_combination hode y hy - hmul
  obtain ⟨c₁, c₂, hv_rep⟩ :=
    linear_decaying_ode_general_sol hv_diff hdv_diff inv_alphaHat_ne_zero hv_ode
  have hlim_neg : Tendsto (fun y : ℝ ↦ c₂ * Complex.exp (-lam * (y : ℂ))) atTop (𝓝 0) := by
    have hre_neg : Tendsto (fun y : ℝ ↦ Real.exp (-(lam.re * y))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlam_re)
    have hnorm : Tendsto (fun y : ℝ ↦ ‖c₂ * Complex.exp (-lam * (y : ℂ))‖) atTop (𝓝 0) := by
      have heq : (fun y : ℝ ↦ ‖c₂ * Complex.exp (-lam * (y : ℂ))‖) =
          fun y : ℝ ↦ ‖c₂‖ * Real.exp (-(lam.re * y)) := by
        ext y; rw [norm_mul, Complex.norm_exp]; simp
      rw [heq]
      simpa using hre_neg.const_mul ‖c₂‖
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hlim_pos : Tendsto (fun y : ℝ ↦ c₁ * Complex.exp (lam * (y : ℂ))) atTop (𝓝 constSol) := by
    have hsub : Tendsto (fun y : ℝ ↦ (u y + constSol) - c₂ * Complex.exp (-lam * (y : ℂ)))
        atTop (𝓝 (0 + constSol - 0)) := (hlim.add tendsto_const_nhds).sub hlim_neg
    rw [zero_add, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hvy := hv_rep y hy
    dsimp only [v] at hvy
    linear_combination hvy
  rcases eq_or_ne c₁ 0 with rfl | hc1_ne
  · simp only [zero_mul] at hlim_pos
    exact hconst_ne (tendsto_nhds_unique hlim_pos tendsto_const_nhds)
  · have hnorm_nhds : Tendsto (fun y : ℝ ↦ ‖c₁ * Complex.exp (lam * (y : ℂ))‖)
        atTop (𝓝 ‖constSol‖) := hlim_pos.norm
    have hnorm_atTop : Tendsto (fun y : ℝ ↦ ‖c₁‖ * Real.exp (lam.re * y)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlam_re)).const_mul_atTop
        (norm_pos_iff.mpr hc1_ne)
    have heq_norm : (fun y : ℝ ↦ ‖c₁ * Complex.exp (lam * (y : ℂ))‖) =
        fun y : ℝ ↦ ‖c₁‖ * Real.exp (lam.re * y) := by
      ext y; rw [norm_mul, Complex.norm_exp]; simp
    rw [heq_norm] at hnorm_nhds
    exact not_tendsto_atTop_of_tendsto_nhds hnorm_nhds hnorm_atTop

end BoundaryLayerProfiles

end Papers.arxiv_2302_10457
