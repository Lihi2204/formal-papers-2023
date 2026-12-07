module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v2), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2312_09592.RadauSuperconvergence

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Explicit Spectral Discontinuous Galerkin and Spectral Deferred Correction Time Schemes

This module formalizes the ODE model and integral equation, the temporal discontinuous Galerkin
(DG) weak formulation and defect equation on right Legendre–Gauss–Radau nodes, the explicit
spectral discontinuous Galerkin (`ExSDG`) and explicit spectral deferred correction (`ExSDC`)
schemes, their fixed-point and quadrature-weight equivalence, and a concrete counterexample showing
that the literal printed initial-stage line of Algorithm 2 fails even on a constant-velocity ODE.
All results are proved under standard Lean axioms.

## Main declarations

All declarations below are in `namespace Papers.«arxiv-2312.09592»`:

* ODE system and integral form (`eq:ODEs`, `eq:integral`): `IsODESolution`, `ode_integral_eq`.
* Physical nodal Lagrange representation and DG weak form (`eq:uh`, `eq:weak`, `eq:weak-delta`):
  `radauPhysLagrange`, `radauNodalFun`, `radauDGWeakForm_iff_sdgMatrixL`, `sdgDefectShiftVec`,
  `sdgQuadVec`, `sdgMatrixLDelta_defect_iff_exSDGSweep`.
* Explicit SDG scheme (`algorithm:SDG`): `exSDGInit`, `exSDGSweep`, `exSDGIterate`, `exSDGStep`,
  `exSDGTrajectory`, `exSDGSweep_eq_self_iff_radauCollocation`.
* Explicit SDC weights, Remark 4.3 equivalence, literal line-479 counterexample, and repaired
  scheme (`algorithm:SDC`): `sdcWeight`, `sdcInitWeight`,
  `sdcWeight_eq_sdgMatrixLWave_mul_radauRefWeight`,
  `sdcInitWeight_eq_sdgMatrixLWave_zero_mul_radauRefWeight`, `printedExSDCSweep`,
  `printedExSDCIterate`, `printedExSDCStep`, `printedExSDCTrajectory`,
  `printedExSDC_const_velocity_error_eq`, `not_printedExSDC_order_min`, `exSDCSweep`,
  `exSDCIterate`, `exSDCStep`, `exSDCTrajectory`, `exSDCSweep_eq_self_iff_radauCollocation`.

## Source correspondence

* `TimeDG_PP2023.tex` (`arXiv:2312.09592v2`, Section 4):
  - Equations `(eq:ODEs)` (lines 298–304) and `(eq:integral)` (line 460): `IsODESolution`,
    `ode_integral_eq`.
  - Equations `(eq:weak)`, `(eq:uh)`, and reference matrix form (lines 315–354):
    `radauPhysLagrange`, `radauNodalFun`, `radauDGWeakForm_iff_sdgMatrixL`.
  - Section 4.1.1 defect derivation `(eq:weak-delta)` (lines 400–438): `sdgDefectShiftVec`,
    `sdgQuadVec`, `sdgMatrixLDelta_defect_iff_exSDGSweep`.
  - Algorithm 1 (`algorithm:SDG`, lines 356–377): `exSDGInit`, `exSDGSweep`, `exSDGIterate`,
    `exSDGStep`, `exSDGTrajectory`, `exSDGSweep_eq_self_iff_radauCollocation`.
  - Algorithm 2 (`algorithm:SDC`, lines 464–490) and Remark 4.3: `sdcWeight`, `sdcInitWeight`,
    `sdcWeight_eq_sdgMatrixLWave_mul_radauRefWeight`,
    `sdcInitWeight_eq_sdgMatrixLWave_zero_mul_radauRefWeight`, `exSDCSweep`, `exSDCStep`,
    `exSDCTrajectory`, `exSDCSweep_eq_self_iff_radauCollocation`.

## Formalization notes

* In `TimeDG_PP2023.tex` (`arXiv:2312.09592v2`, Algorithm 2,
  line 479), the successive SDC sweep sets `u^{k+1}_{n,0} = u_n` at the first right Gauss–Radau
  node `t_{n,0} > t_n` (while `t_{n,p} = t_{n+1}`), omitting the integral contribution over
  `[t_n, t_{n,0}]` with weights `S_{0,j} = ∫_{-1}^{ξ_0} ℓ_j(s) ds`. Because `t_{n,0} > t_n`,
  even on the exact constant-velocity ODE `u'(t) = (1)` (`u(0) = 0`), the literal printed update
  yields global error `T * radauUnitNode p 0 > 0` independent of `N` and `K ≥ 1`
  (`printedExSDC_const_velocity_error_eq`, `not_printedExSDC_order_min`). Restoring the initial
  quadrature correction `u_n + (Δt_n / 2) ∑_{j=0}^p S_{0,j} f(t_{n,j}, u^k_{n,j})` at `t_{n,0}`
  matches the right Gauss–Radau collocation fixed point (`exSDCSweep_eq_self_iff_radauCollocation`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Polynomial Matrix Topology ContDiff

namespace Papers.arxiv_2312_09592

/-! ### 1. ODE System and Integral Formulation -/

section ODEFormulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solution predicate for the initial-value ODE system `u'(t) = f t (u t)` on `[0, T]` with
`u 0 = u₀` and `0 < T`. -/
def IsODESolution (f : ℝ → E → E) (T : ℝ) (u₀ : E) (u : ℝ → E) : Prop :=
  0 < T ∧ u 0 = u₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt u (f t (u t)) t

theorem isODESolution_def (f : ℝ → E → E) (T : ℝ) (u₀ : E) (u : ℝ → E) :
    IsODESolution f T u₀ u =
      (0 < T ∧ u 0 = u₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt u (f t (u t)) t) := rfl

@[simp, grind =]
theorem isODESolution_iff {f : ℝ → E → E} {T : ℝ} {u₀ : E} {u : ℝ → E} :
    IsODESolution f T u₀ u ↔
      0 < T ∧ u 0 = u₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt u (f t (u t)) t := Iff.rfl

/-- **Integral formulation of the ODE system**: for any `C⁰` vector field `f` in a real Banach
space `E`, every ODE solution `u` on `[0, T]` satisfies
`u t₂ = u t₁ + ∫ ξ in t₁..t₂, f ξ (u ξ)` for all `t₁, t₂ ∈ [0, T]`. -/
theorem ode_integral_eq [CompleteSpace E] {f : ℝ → E → E} {T : ℝ} {u₀ : E} {u : ℝ → E}
    (hu : IsODESolution f T u₀ u) (hf : Continuous (Function.uncurry f))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) :
    u t₂ = u t₁ + ∫ ξ in t₁..t₂, f ξ (u ξ) := by
  have hu_cont : ContinuousOn u (Set.Icc 0 T) :=
    fun t ht ↦ (hu.2.2 t ht).continuousAt.continuousWithinAt
  have hsub : Set.uIcc t₁ t₂ ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ht₁ ht₂
  have hcont_fu : ContinuousOn (fun ξ ↦ f ξ (u ξ)) (Set.uIcc t₁ t₂) :=
    (hf.comp_continuousOn (continuousOn_id.prodMk hu_cont)).mono hsub
  have hint : IntervalIntegrable (fun ξ ↦ f ξ (u ξ)) volume t₁ t₂ :=
    hcont_fu.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hu.2.2 t (hsub ht)) hint
  rw [hftc]; abel

end ODEFormulation

/-! ### 2. Temporal DG Weak Form and Section 4.1.1 Defect Derivation -/

section DGWeakAndDefect

/-- Physical Lagrange basis polynomial `ℓ_{n,m}` on the right Gauss–Radau nodes
`radauNode t_n dt p`. -/
def radauPhysLagrange (t_n dt : ℝ) (p : ℕ) (m : Fin (p + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ (radauNode t_n dt p) m

theorem radauPhysLagrange_def (t_n dt : ℝ) (p : ℕ) (m : Fin (p + 1)) :
    radauPhysLagrange t_n dt p m = Lagrange.basis Finset.univ (radauNode t_n dt p) m := rfl

@[simp, grind =]
theorem radauPhysLagrange_eval_affine {t_n dt : ℝ} (hdt : dt ≠ 0) (p : ℕ) (m : Fin (p + 1))
    (τ : ℝ) :
    (radauPhysLagrange t_n dt p m).eval (t_n + (dt / 2) * (τ + 1)) =
      (radauLagrange p m).eval τ := by
  have hnodes : radauNode t_n dt p = fun k ↦ t_n + (dt / 2) * (radauRefNode p k + 1) :=
    funext (radauNode_eq_add_half_mul t_n dt p)
  have href : radauNode t_n dt p = fun k ↦ (t_n + dt / 2) + (dt / 2) * radauRefNode p k := by
    ext k; rw [hnodes]; ring
  rw [radauPhysLagrange_def, href, show t_n + (dt / 2) * (τ + 1) = (t_n + dt / 2) + (dt / 2) * τ
    by ring, Lagrange.eval_basis_affine (div_ne_zero hdt two_ne_zero), radauLagrange_def]

theorem radauPhysLagrange_derivative_eval_affine {t_n dt : ℝ} (hdt : dt ≠ 0) (p : ℕ)
    (m : Fin (p + 1)) (τ : ℝ) :
    (radauPhysLagrange t_n dt p m).derivative.eval (t_n + (dt / 2) * (τ + 1)) =
      (dt / 2)⁻¹ * (radauLagrange p m).derivative.eval τ := by
  have hnodes : radauNode t_n dt p = fun k ↦ (t_n + dt / 2) + (dt / 2) * radauRefNode p k := by
    ext k; rw [radauNode_eq_add_half_mul]; ring
  rw [radauPhysLagrange_def, hnodes, show t_n + (dt / 2) * (τ + 1) = (t_n + dt / 2) + (dt / 2) * τ
    by ring, Lagrange.eval_derivative_basis_affine (div_ne_zero hdt two_ne_zero),
    radauLagrange_def]

/-- Physical-interval nodal DG polynomial representation `u_h(t) = ∑ m, ℓ_{n,m}(t) • U m`. -/
def radauNodalFun {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t_n dt : ℝ) (p : ℕ) (U : Fin (p + 1) → E) (t : ℝ) : E :=
  ∑ m : Fin (p + 1), ((radauPhysLagrange t_n dt p m).eval t) • U m

theorem radauNodalFun_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t_n dt : ℝ) (p : ℕ) (U : Fin (p + 1) → E) :
    radauNodalFun t_n dt p U = fun t ↦
      ∑ m : Fin (p + 1), ((radauPhysLagrange t_n dt p m).eval t) • U m := rfl

@[simp, grind =]
theorem radauNodalFun_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t_n dt : ℝ) (p : ℕ) (U : Fin (p + 1) → E) (t : ℝ) :
    radauNodalFun t_n dt p U t =
      ∑ m : Fin (p + 1), ((radauPhysLagrange t_n dt p m).eval t) • U m := rfl

theorem radauNodalFun_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t_n dt : ℝ} (hdt : dt ≠ 0) (p : ℕ) (U : Fin (p + 1) → E) (τ : ℝ) :
    radauNodalFun t_n dt p U (t_n + (dt / 2) * (τ + 1)) =
      ∑ m : Fin (p + 1), ((radauLagrange p m).eval τ) • U m := by
  simp only [radauNodalFun_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [radauPhysLagrange_eval_affine hdt]

/-- **Weak-form to reference-matrix equivalence** on `[t_n, t_n + dt]` (`0 < dt`): the physical DG
variational equations for all nodal test functions `ℓ_{n,i}` hold if and only if the reference
matrix system `L U + (Δt / 2) F(U) + B = 0` holds in `E`. -/
theorem radauDGWeakForm_iff_sdgMatrixL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} {f : ℝ → E → E} {t_n dt : ℝ} (hdt : 0 < dt)
    {u_n : E} {U : Fin (p + 1) → E}
    (hf_int : ∀ i : Fin (p + 1),
      IntervalIntegrable (fun τ ↦ ((radauLagrange p i).eval τ) •
        f (t_n + (dt / 2) * (τ + 1)) (∑ m : Fin (p + 1), ((radauLagrange p m).eval τ) • U m))
        volume (-1) 1)
    (i : Fin (p + 1)) :
    (-(∑ m : Fin (p + 1), (∫ t in t_n..(t_n + dt),
        (radauPhysLagrange t_n dt p m).eval t *
          (radauPhysLagrange t_n dt p i).derivative.eval t) • U m) +
      (if i = Fin.last p then U (Fin.last p) else 0) -
      ((radauPhysLagrange t_n dt p i).eval t_n) • u_n =
        ∫ t in t_n..(t_n + dt),
          ((radauPhysLagrange t_n dt p i).eval t) • f t (radauNodalFun t_n dt p U t)) ↔
    ((∑ j : Fin (p + 1), sdgMatrixL p i j • U j) +
      (dt / 2) • (∫ τ in (-1 : ℝ)..1, ((radauLagrange p i).eval τ) •
        f (t_n + (dt / 2) * (τ + 1))
          (∑ m : Fin (p + 1), ((radauLagrange p m).eval τ) • U m)) +
      ((radauLagrange p i).eval (-1)) • u_n = 0) := by
  have hdt2 : dt / 2 ≠ 0 := div_ne_zero hdt.ne' two_ne_zero
  have haff_tn : t_n = t_n + (dt / 2) * ((-1 : ℝ) + 1) := by ring
  have hleft_eval : (radauPhysLagrange t_n dt p i).eval t_n = (radauLagrange p i).eval (-1) := by
    have h := radauPhysLagrange_eval_affine (t_n := t_n) hdt.ne' p i (-1)
    rwa [← haff_tn] at h
  have hstiff : ∀ m : Fin (p + 1),
      ∫ t in t_n..(t_n + dt),
        (radauPhysLagrange t_n dt p m).eval t *
          (radauPhysLagrange t_n dt p i).derivative.eval t =
      ∫ τ in (-1 : ℝ)..1,
        (radauLagrange p i).derivative.eval τ * (radauLagrange p m).eval τ := fun m ↦ by
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
      (f := fun t ↦ (radauPhysLagrange t_n dt p m).eval t *
        (radauPhysLagrange t_n dt p i).derivative.eval t) hdt2 (t_n + dt / 2)
    have hlow : (dt / 2) * (-1 : ℝ) + (t_n + dt / 2) = t_n := by ring
    have hhigh : (dt / 2) * (1 : ℝ) + (t_n + dt / 2) = t_n + dt := by ring
    rw [hlow, hhigh, smul_eq_mul] at hcomp
    have hcongr : (∫ τ in (-1 : ℝ)..1,
        (radauPhysLagrange t_n dt p m).eval ((dt / 2) * τ + (t_n + dt / 2)) *
          (radauPhysLagrange t_n dt p i).derivative.eval ((dt / 2) * τ + (t_n + dt / 2))) =
        (dt / 2)⁻¹ * ∫ τ in (-1 : ℝ)..1,
          (radauLagrange p i).derivative.eval τ * (radauLagrange p m).eval τ := by
      have h1 : ∀ τ : ℝ, (dt / 2) * τ + (t_n + dt / 2) = t_n + (dt / 2) * (τ + 1) := fun τ ↦ by
        ring
      simp_rw [h1, radauPhysLagrange_eval_affine hdt.ne',
        radauPhysLagrange_derivative_eval_affine hdt.ne']
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [hcongr] at hcomp
    have hcomp' := congrArg ((dt / 2) * ·) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ hdt2, one_mul, ← mul_assoc, mul_inv_cancel₀ hdt2,
      one_mul] at hcomp'
    exact hcomp'.symm
  have hrhs_int :
      ∫ t in t_n..(t_n + dt),
        ((radauPhysLagrange t_n dt p i).eval t) • f t (radauNodalFun t_n dt p U t) =
      (dt / 2) • ∫ τ in (-1 : ℝ)..1, ((radauLagrange p i).eval τ) •
        f (t_n + (dt / 2) * (τ + 1))
          (∑ m : Fin (p + 1), ((radauLagrange p m).eval τ) • U m) := by
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
      (f := fun t ↦ ((radauPhysLagrange t_n dt p i).eval t) • f t (radauNodalFun t_n dt p U t))
      hdt2 (t_n + dt / 2)
    have hlow : (dt / 2) * (-1 : ℝ) + (t_n + dt / 2) = t_n := by ring
    have hhigh : (dt / 2) * (1 : ℝ) + (t_n + dt / 2) = t_n + dt := by ring
    rw [hlow, hhigh] at hcomp
    have h1 : ∀ τ : ℝ, (dt / 2) * τ + (t_n + dt / 2) = t_n + (dt / 2) * (τ + 1) := fun τ ↦ by ring
    have hcongr : (∫ τ in (-1 : ℝ)..1,
        ((radauPhysLagrange t_n dt p i).eval ((dt / 2) * τ + (t_n + dt / 2))) •
          f ((dt / 2) * τ + (t_n + dt / 2))
            (radauNodalFun t_n dt p U ((dt / 2) * τ + (t_n + dt / 2)))) =
        ∫ τ in (-1 : ℝ)..1, ((radauLagrange p i).eval τ) •
          f (t_n + (dt / 2) * (τ + 1))
            (∑ m : Fin (p + 1), ((radauLagrange p m).eval τ) • U m) :=
      intervalIntegral.integral_congr fun τ _ ↦ by
        rw [h1, radauPhysLagrange_eval_affine hdt.ne', radauNodalFun_affine hdt.ne']
    rw [hcongr] at hcomp
    have hcomp' := congrArg ((dt / 2) • ·) hcomp
    rw [smul_smul, mul_inv_cancel₀ hdt2, one_smul] at hcomp'
    exact hcomp'.symm
  have hmatL : ∑ j : Fin (p + 1), sdgMatrixL p i j • U j =
      (∑ m : Fin (p + 1), (∫ τ in (-1 : ℝ)..1,
        (radauLagrange p i).derivative.eval τ * (radauLagrange p m).eval τ) • U m) -
      (if i = Fin.last p then U (Fin.last p) else 0) := by
    simp only [sdgMatrixL_apply, sub_smul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single (Fin.last p)]
    · by_cases hi : i = Fin.last p <;> simp [hi]
    · intro j _ hj; simp [hj]
    · intro hl; exact absurd (Finset.mem_univ _) hl
  simp_rw [hstiff]
  rw [hleft_eval, hrhs_int, hmatL]
  have := hf_int i
  constructor <;> intro h
  · rw [← sub_eq_zero] at h ⊢
    convert congrArg Neg.neg h using 1 <;> abel
  · rw [← sub_eq_zero] at h ⊢
    convert congrArg Neg.neg h using 1 <;> abel

/-- Subdiagonal quadrature shift vector `F_Δ(U)` with zero initial entry and `m`-th shifted entry
`ω_m • f(t_{n,m}, U_m)` used in the backward-difference temporal DG defect equation. -/
def sdgDefectShiftVec {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (U : Fin (p + 1) → E) : Fin (p + 1) → E :=
  Fin.cases 0 (fun m ↦ radauRefWeight p m.castSucc • f (radauNode t_n dt p m.castSucc)
    (U m.castSucc))

theorem sdgDefectShiftVec_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (U : Fin (p + 1) → E) :
    sdgDefectShiftVec p f t_n dt U =
      Fin.cases 0 (fun m ↦ radauRefWeight p m.castSucc • f (radauNode t_n dt p m.castSucc)
        (U m.castSucc)) := rfl

@[simp, grind =]
theorem sdgDefectShiftVec_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (U : Fin (p + 1) → E) :
    sdgDefectShiftVec p f t_n dt U 0 = 0 := Fin.cases_zero

@[simp, grind =]
theorem sdgDefectShiftVec_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (U : Fin (p + 1) → E) (m : Fin p) :
    sdgDefectShiftVec p f t_n dt U m.succ =
      radauRefWeight p m.castSucc • f (radauNode t_n dt p m.castSucc) (U m.castSucc) :=
  Fin.cases_succ m

/-- Quadrature right-hand side vector `F^{quad}(U)_j = ω_j f(t_{n,j}, U_j)`. -/
def sdgQuadVec {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (U : Fin (p + 1) → E) (j : Fin (p + 1)) : E :=
  radauRefWeight p j • f (radauNode t_n dt p j) (U j)

theorem sdgQuadVec_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (U : Fin (p + 1) → E) :
    sdgQuadVec p f t_n dt U =
      fun j ↦ radauRefWeight p j • f (radauNode t_n dt p j) (U j) := rfl

@[simp, grind =]
theorem sdgQuadVec_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (U : Fin (p + 1) → E) (j : Fin (p + 1)) :
    sdgQuadVec p f t_n dt U j = radauRefWeight p j • f (radauNode t_n dt p j) (U j) := rfl

/-! ### 3. Explicit SDG Scheme -/

/-- Initial explicit Euler sweep `U^0` on the right Gauss–Radau grid. -/
def exSDGInit {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) : Fin (p + 1) → E :=
  Fin.induction
    (u_n + (radauNode t_n dt p 0 - t_n) • f t_n u_n)
    (fun m prev ↦
      prev + (radauNode t_n dt p m.succ - radauNode t_n dt p m.castSucc) •
        f (radauNode t_n dt p m.castSucc) prev)

theorem exSDGInit_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) :
    exSDGInit p f t_n dt u_n =
      Fin.induction (u_n + (radauNode t_n dt p 0 - t_n) • f t_n u_n)
        (fun m prev ↦ prev + (radauNode t_n dt p m.succ - radauNode t_n dt p m.castSucc) •
          f (radauNode t_n dt p m.castSucc) prev) := rfl

@[simp, grind =]
theorem exSDGInit_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) :
    exSDGInit p f t_n dt u_n 0 = u_n + (radauNode t_n dt p 0 - t_n) • f t_n u_n :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem exSDGInit_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (m : Fin p) :
    exSDGInit p f t_n dt u_n m.succ =
      exSDGInit p f t_n dt u_n m.castSucc +
        (radauNode t_n dt p m.succ - radauNode t_n dt p m.castSucc) •
          f (radauNode t_n dt p m.castSucc) (exSDGInit p f t_n dt u_n m.castSucc) :=
  Fin.induction_succ _ _ m

/-- One explicit SDG correction sweep on the right Gauss–Radau grid. -/
def exSDGSweep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) : Fin (p + 1) → E :=
  Fin.induction
    (u_n + (dt / 2) • ∑ j : Fin (p + 1),
      (sdgMatrixLWave p 0 j * radauRefWeight p j) • f (radauNode t_n dt p j) (U j))
    (fun m curr ↦
      curr + ((dt / 2) * radauRefWeight p m.castSucc) •
          (f (radauNode t_n dt p m.castSucc) curr -
            f (radauNode t_n dt p m.castSucc) (U m.castSucc)) +
        (dt / 2) • ∑ j : Fin (p + 1),
          (sdgMatrixLWave p m.succ j * radauRefWeight p j) • f (radauNode t_n dt p j) (U j))

theorem exSDGSweep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) :
    exSDGSweep p f t_n dt u_n U =
      Fin.induction
        (u_n + (dt / 2) • ∑ j : Fin (p + 1),
          (sdgMatrixLWave p 0 j * radauRefWeight p j) • f (radauNode t_n dt p j) (U j))
        (fun m curr ↦
          curr + ((dt / 2) * radauRefWeight p m.castSucc) •
              (f (radauNode t_n dt p m.castSucc) curr -
                 f (radauNode t_n dt p m.castSucc) (U m.castSucc)) +
            (dt / 2) • ∑ j : Fin (p + 1),
              (sdgMatrixLWave p m.succ j * radauRefWeight p j) •
                f (radauNode t_n dt p j) (U j)) := rfl

@[simp, grind =]
theorem exSDGSweep_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) :
    exSDGSweep p f t_n dt u_n U 0 =
      u_n + (dt / 2) • ∑ j : Fin (p + 1),
        (sdgMatrixLWave p 0 j * radauRefWeight p j) • f (radauNode t_n dt p j) (U j) :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem exSDGSweep_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) (m : Fin p) :
    exSDGSweep p f t_n dt u_n U m.succ =
      exSDGSweep p f t_n dt u_n U m.castSucc +
        ((dt / 2) * radauRefWeight p m.castSucc) •
          (f (radauNode t_n dt p m.castSucc) (exSDGSweep p f t_n dt u_n U m.castSucc) -
            f (radauNode t_n dt p m.castSucc) (U m.castSucc)) +
        (dt / 2) • ∑ j : Fin (p + 1),
          (sdgMatrixLWave p m.succ j * radauRefWeight p j) • f (radauNode t_n dt p j) (U j) :=
  Fin.induction_succ _ _ m

/-- `K`-th iterated nodal stage vector of `ExSDG_p^K`. -/
def exSDGIterate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) : Fin (p + 1) → E :=
  (exSDGSweep p f t_n dt u_n)^[K] (exSDGInit p f t_n dt u_n)

theorem exSDGIterate_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) :
    exSDGIterate p K f t_n dt u_n =
      (exSDGSweep p f t_n dt u_n)^[K] (exSDGInit p f t_n dt u_n) := rfl

@[simp, grind =]
theorem exSDGIterate_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) :
    exSDGIterate p 0 f t_n dt u_n = exSDGInit p f t_n dt u_n := rfl

@[simp, grind =]
theorem exSDGIterate_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) :
    exSDGIterate p (K + 1) f t_n dt u_n =
      exSDGSweep p f t_n dt u_n (exSDGIterate p K f t_n dt u_n) :=
  Function.iterate_succ_apply' (exSDGSweep p f t_n dt u_n) K (exSDGInit p f t_n dt u_n)

/-- One-step `ExSDG_p^K` time advance `u_{n+1} = u_{n,p}^K`. -/
def exSDGStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) : E :=
  exSDGIterate p K f t_n dt u_n (Fin.last p)

theorem exSDGStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) :
    exSDGStep p K f t_n dt u_n = exSDGIterate p K f t_n dt u_n (Fin.last p) := rfl

@[simp, grind =]
theorem exSDGStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) :
    exSDGStep p K f t_n dt u_n = exSDGIterate p K f t_n dt u_n (Fin.last p) := rfl

/-- Uniform-step `ExSDG_p^K` discrete trajectory starting at `(t₀, u₀)` with step size `dt`. -/
def exSDGTrajectory {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t₀ dt : ℝ) (u₀ : E) : ℕ → E
  | 0 => u₀
  | n + 1 => exSDGStep p K f (t₀ + (n : ℝ) * dt) dt (exSDGTrajectory p K f t₀ dt u₀ n)

@[simp, grind =]
theorem exSDGTrajectory_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t₀ dt : ℝ) (u₀ : E) :
    exSDGTrajectory p K f t₀ dt u₀ 0 = u₀ := rfl

@[simp, grind =]
theorem exSDGTrajectory_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t₀ dt : ℝ) (u₀ : E) (n : ℕ) :
    exSDGTrajectory p K f t₀ dt u₀ (n + 1) =
      exSDGStep p K f (t₀ + (n : ℝ) * dt) dt (exSDGTrajectory p K f t₀ dt u₀ n) := rfl

/-- **Backward-difference defect-equation equivalence**: the simplified backward-difference defect
equation with `L_Δ` and `F_Δ` characterizes `U_next = exSDGSweep p f t_n dt u_n U_prev` exactly. -/
theorem sdgMatrixLDelta_defect_iff_exSDGSweep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U_prev U_next : Fin (p + 1) → E) :
    (∀ i : Fin (p + 1),
      -(∑ j : Fin (p + 1), sdgMatrixLDelta p i j • U_next j) =
        (dt / 2) • (sdgDefectShiftVec p f t_n dt U_next i -
          sdgDefectShiftVec p f t_n dt U_prev i) +
        (dt / 2) • (∑ j : Fin (p + 1), sdgMatrixLWave p i j • sdgQuadVec p f t_n dt U_prev j) +
        (∑ j : Fin (p + 1), sdgMatrixLWave p i j * (radauLagrange p j).eval (-1)) • u_n) ↔
      U_next = exSDGSweep p f t_n dt u_n U_prev := by
  have hB : ∀ i : Fin (p + 1),
      (∑ j : Fin (p + 1), sdgMatrixLWave p i j * (radauLagrange p j).eval (-1)) =
        if i.1 = 0 then 1 else 0 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun (sdgMatrixLWave_mulVec_eval_neg_one p) i
  have hF : ∀ i : Fin (p + 1),
      (∑ j : Fin (p + 1), sdgMatrixLWave p i j • sdgQuadVec p f t_n dt U_prev j) =
        ∑ j : Fin (p + 1), (sdgMatrixLWave p i j * radauRefWeight p j) •
          f (radauNode t_n dt p j) (U_prev j) := fun i ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [sdgQuadVec_apply, smul_smul]
  have hL_zero : ∀ V : Fin (p + 1) → E,
      -(∑ j : Fin (p + 1), sdgMatrixLDelta p 0 j • V j) = V 0 := fun V ↦ by
    rw [Finset.sum_eq_single 0]
    · simp [sdgMatrixLDelta_apply]
    · intro j _ hj; simp only [sdgMatrixLDelta_apply]
      split_ifs with h1 h2
      · exact absurd h1.symm hj
      · exact absurd h2 (Nat.zero_ne_add_one j.1)
      · exact zero_smul ℝ _
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hL_succ : ∀ (V : Fin (p + 1) → E) (m : Fin p),
      -(∑ j : Fin (p + 1), sdgMatrixLDelta p m.succ j • V j) = V m.succ - V m.castSucc :=
    fun V m ↦ by
      have hne : m.castSucc ≠ m.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m.castSucc),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m.succ⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase m.castSucc).erase m.succ,
          sdgMatrixLDelta p m.succ j • V j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        have hj_succ : j ≠ m.succ := (Finset.mem_erase.mp hj).1
        have hj_cast : j ≠ m.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp only [sdgMatrixLDelta_apply]
        split_ifs with h1 h2
        · exact absurd h1.symm hj_succ
        · exact absurd (Fin.ext (by rw [Fin.val_castSucc]; rw [Fin.val_succ] at h2; omega))
            hj_cast
        · exact zero_smul ℝ _
      have h1 : sdgMatrixLDelta p m.succ m.castSucc = 1 := by
        simp only [sdgMatrixLDelta_apply]
        split_ifs with ha hb
        · exact absurd ha.symm hne
        · rfl
        · exfalso; exact hb (by rw [Fin.val_succ, Fin.val_castSucc])
      have h2 : sdgMatrixLDelta p m.succ m.succ = -1 := by simp [sdgMatrixLDelta_apply]
      rw [hrest, add_zero, h1, h2, one_smul, neg_one_smul]; abel
  constructor
  · intro h
    ext i
    refine Fin.induction ?_ (fun m ih ↦ ?_) i
    · have h0 := h 0
      rw [hL_zero, sdgDefectShiftVec_zero, sdgDefectShiftVec_zero, sub_self, smul_zero, zero_add,
        hF, hB] at h0
      simpa [exSDGSweep_zero, add_comm u_n] using h0
    · have hm := h m.succ
      rw [hL_succ, sdgDefectShiftVec_succ, sdgDefectShiftVec_succ, ← smul_sub, smul_smul, hF,
        hB] at hm
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        zero_smul, add_zero] at hm
      rw [exSDGSweep_succ, ← ih, add_assoc]
      exact eq_add_of_sub_eq' hm
  · rintro rfl i
    refine Fin.cases ?_ (fun m ↦ ?_) i
    · rw [hL_zero, sdgDefectShiftVec_zero, sdgDefectShiftVec_zero, sub_self, smul_zero, zero_add,
        hF, hB, exSDGSweep_zero]
      simp [add_comm]
    · rw [hL_succ, sdgDefectShiftVec_succ, sdgDefectShiftVec_succ, ← smul_sub, smul_smul, hF, hB,
        exSDGSweep_succ]
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        zero_smul, add_zero]
      abel

/-- **Fixed-point characterization of `ExSDG` sweeps**: `Y` is a fixed point of `exSDGSweep` if
and only if `Y` is the stage solution of the `(p + 1)`-stage right Gauss–Radau collocation method.
-/
theorem exSDGSweep_eq_self_iff_radauCollocation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (Y : Fin (p + 1) → E) :
    exSDGSweep p f t_n dt u_n Y = Y ↔
      (radauCollocationTableau p).IsStageSolutionNonauto f t_n dt u_n Y := by
  rw [radauCollocationTableau_isStageSolutionNonauto_iff_sdgMatrixLWave]
  constructor
  · intro hY
    refine ⟨?_, fun m ↦ ?_⟩
    · have h0 := congrFun hY 0
      rw [exSDGSweep_zero] at h0
      exact h0.symm
    · have hm := congrFun hY m.succ
      rw [exSDGSweep_succ, hY] at hm
      simp only [sub_self, smul_zero, add_zero] at hm
      exact hm.symm
  · rintro ⟨h0, hm⟩
    ext i
    refine Fin.induction ?_ (fun m ih ↦ ?_) i
    · rw [exSDGSweep_zero, ← h0]
    · rw [exSDGSweep_succ, ih, sub_self, smul_zero, add_zero, ← hm m]

/-! ### 4. Explicit SDC Weights, Unshifted Sweep Counterexample, and Repaired Scheme -/

/-- Subinterval spectral quadrature weight `S_{m+1, j} = ∫_{ξ_m}^{ξ_{m+1}} ℓ_j(s) ds`. -/
def sdcWeight (p : ℕ) (m : Fin p) (j : Fin (p + 1)) : ℝ :=
  ∫ s in radauRefNode p m.castSucc..radauRefNode p m.succ, (radauLagrange p j).eval s

theorem sdcWeight_def (p : ℕ) (m : Fin p) (j : Fin (p + 1)) :
    sdcWeight p m j =
      ∫ s in radauRefNode p m.castSucc..radauRefNode p m.succ, (radauLagrange p j).eval s := rfl

@[simp, grind =]
theorem sdcWeight_apply (p : ℕ) (m : Fin p) (j : Fin (p + 1)) :
    sdcWeight p m j =
      ∫ s in radauRefNode p m.castSucc..radauRefNode p m.succ, (radauLagrange p j).eval s := rfl

/-- Initial subinterval spectral quadrature weight `S_{0, j} = ∫_{-1}^{ξ_0} ℓ_j(s) ds` for the
left subinterval `[t_n, t_{n,0}]`. -/
def sdcInitWeight (p : ℕ) (j : Fin (p + 1)) : ℝ :=
  ∫ s in (-1 : ℝ)..radauRefNode p 0, (radauLagrange p j).eval s

theorem sdcInitWeight_def (p : ℕ) (j : Fin (p + 1)) :
    sdcInitWeight p j = ∫ s in (-1 : ℝ)..radauRefNode p 0, (radauLagrange p j).eval s := rfl

@[simp, grind =]
theorem sdcInitWeight_apply (p : ℕ) (j : Fin (p + 1)) :
    sdcInitWeight p j = ∫ s in (-1 : ℝ)..radauRefNode p 0, (radauLagrange p j).eval s := rfl

/-- Physical-interval scaling formula:
`(2 / dt) * ∫_{t_{n,m}}^{t_{n,m+1}} ℓ_{n,j}(t) dt = S_{m+1, j}` for `dt ≠ 0`. -/
theorem two_div_mul_integral_radauPhysLagrange_eq_sdcWeight
    {t_n dt : ℝ} (hdt : dt ≠ 0) (p : ℕ) (m : Fin p) (j : Fin (p + 1)) :
    (2 / dt) * ∫ t in radauNode t_n dt p m.castSucc..radauNode t_n dt p m.succ,
        (radauPhysLagrange t_n dt p j).eval t =
      sdcWeight p m j := by
  have hdt2 : dt / 2 ≠ 0 := div_ne_zero hdt two_ne_zero
  have hcomp := intervalIntegral.integral_comp_mul_add
    (a := radauRefNode p m.castSucc) (b := radauRefNode p m.succ)
    (f := fun t ↦ (radauPhysLagrange t_n dt p j).eval t) hdt2 (t_n + dt / 2)
  have ha : (dt / 2) * radauRefNode p m.castSucc + (t_n + dt / 2) =
      radauNode t_n dt p m.castSucc := by
    rw [radauNode_eq_add_half_mul]; ring
  have hb : (dt / 2) * radauRefNode p m.succ + (t_n + dt / 2) =
      radauNode t_n dt p m.succ := by
    rw [radauNode_eq_add_half_mul]; ring
  rw [ha, hb, smul_eq_mul] at hcomp
  have hcongr : (∫ s in radauRefNode p m.castSucc..radauRefNode p m.succ,
      (radauPhysLagrange t_n dt p j).eval ((dt / 2) * s + (t_n + dt / 2))) =
      sdcWeight p m j := by
    rw [sdcWeight_apply]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show (dt / 2) * s + (t_n + dt / 2) = t_n + (dt / 2) * (s + 1) by ring]
    exact radauPhysLagrange_eval_affine hdt p j s
  rw [hcongr] at hcomp
  have hcomp' := congrArg ((dt / 2) * ·) hcomp
  rw [← mul_assoc, mul_inv_cancel₀ hdt2, one_mul] at hcomp'
  rw [← hcomp']
  field_simp [hdt]

/-- **SDG-to-SDC quadrature weight identity**: `S_{m+1, j} = \tilde{L}_{m+1, j} * ω_j`. -/
theorem sdcWeight_eq_sdgMatrixLWave_mul_radauRefWeight (p : ℕ) (m : Fin p) (j : Fin (p + 1)) :
    sdcWeight p m j = sdgMatrixLWave p m.succ j * radauRefWeight p j := by
  rw [sdcWeight_apply, sdgMatrixLWave_succ_mul_radauRefWeight]

/-- **SDG-to-SDC initial-subinterval weight identity**: `S_{0, j} = \tilde{L}_{0, j} * ω_j`. -/
theorem sdcInitWeight_eq_sdgMatrixLWave_zero_mul_radauRefWeight (p : ℕ) (j : Fin (p + 1)) :
    sdcInitWeight p j = sdgMatrixLWave p 0 j * radauRefWeight p j := by
  rw [sdcInitWeight_apply, sdgMatrixLWave_zero_mul_radauRefWeight]

/-- Exact sum of initial SDC weights equals `radauRefNode p 0 + 1 = 2 * radauUnitNode p 0`. -/
theorem sum_sdcInitWeight (p : ℕ) :
    ∑ j : Fin (p + 1), sdcInitWeight p j = 2 * radauUnitNode p 0 := by
  simp_rw [sdcInitWeight_apply]
  rw [← intervalIntegral.integral_finsetSum fun j _ ↦
    (radauLagrange p j).continuous.intervalIntegrable _ _]
  have h1 : (∫ s in (-1 : ℝ)..radauRefNode p 0, ∑ j : Fin (p + 1), (radauLagrange p j).eval s) =
      ∫ s in (-1 : ℝ)..radauRefNode p 0, (1 : ℝ) :=
    intervalIntegral.integral_congr fun s _ ↦ sum_eval_radauLagrange p s
  rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one, radauUnitNode_apply]
  ring

/-- Unshifted explicit SDC sweep setting `u_{n,0}^{k+1} = u_n` without advancing over
`[t_n, t_{n,0}]`. -/
def printedExSDCSweep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) : Fin (p + 1) → E :=
  Fin.induction u_n
    (fun m curr ↦
      curr + (radauNode t_n dt p m.succ - radauNode t_n dt p m.castSucc) •
          (f (radauNode t_n dt p m.castSucc) curr -
            f (radauNode t_n dt p m.castSucc) (U m.castSucc)) +
        (dt / 2) • ∑ j : Fin (p + 1), sdcWeight p m j • f (radauNode t_n dt p j) (U j))

@[simp, grind =]
theorem printedExSDCSweep_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) :
    printedExSDCSweep p f t_n dt u_n U 0 = u_n := Fin.induction_zero _ _

@[simp, grind =]
theorem printedExSDCSweep_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) (m : Fin p) :
    printedExSDCSweep p f t_n dt u_n U m.succ =
      printedExSDCSweep p f t_n dt u_n U m.castSucc +
        (radauNode t_n dt p m.succ - radauNode t_n dt p m.castSucc) •
          (f (radauNode t_n dt p m.castSucc) (printedExSDCSweep p f t_n dt u_n U m.castSucc) -
            f (radauNode t_n dt p m.castSucc) (U m.castSucc)) +
        (dt / 2) • ∑ j : Fin (p + 1), sdcWeight p m j • f (radauNode t_n dt p j) (U j) :=
  Fin.induction_succ _ _ m

/-- `K`-th iterated stage vector of the unshifted initial-stage explicit SDC sweep. -/
def printedExSDCIterate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) : Fin (p + 1) → E :=
  (printedExSDCSweep p f t_n dt u_n)^[K] (exSDGInit p f t_n dt u_n)

/-- One-step time advance of the unshifted initial-stage explicit SDC sweep. -/
def printedExSDCStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) : E :=
  printedExSDCIterate p K f t_n dt u_n (Fin.last p)

/-- Uniform-step discrete trajectory of the unshifted initial-stage explicit SDC sweep. -/
def printedExSDCTrajectory {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t₀ dt : ℝ) (u₀ : E) : ℕ → E
  | 0 => u₀
  | n + 1 =>
    printedExSDCStep p K f (t₀ + (n : ℝ) * dt) dt (printedExSDCTrajectory p K f t₀ dt u₀ n)

/-- Repaired explicit right Gauss–Radau SDC sweep, restoring the initial subinterval quadrature
term `(Δt / 2) ∑ j, S_{0,j} f(t_{n,j}, u_{n,j}^k)` at node `t_{n,0}`. -/
def exSDCSweep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) : Fin (p + 1) → E :=
  Fin.induction
    (u_n + (dt / 2) • ∑ j : Fin (p + 1), sdcInitWeight p j • f (radauNode t_n dt p j) (U j))
    (fun m curr ↦
      curr + (radauNode t_n dt p m.succ - radauNode t_n dt p m.castSucc) •
          (f (radauNode t_n dt p m.castSucc) curr -
            f (radauNode t_n dt p m.castSucc) (U m.castSucc)) +
        (dt / 2) • ∑ j : Fin (p + 1), sdcWeight p m j • f (radauNode t_n dt p j) (U j))

theorem exSDCSweep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) :
    exSDCSweep p f t_n dt u_n U =
      Fin.induction
        (u_n + (dt / 2) • ∑ j : Fin (p + 1), sdcInitWeight p j • f (radauNode t_n dt p j) (U j))
        (fun m curr ↦
          curr + (radauNode t_n dt p m.succ - radauNode t_n dt p m.castSucc) •
              (f (radauNode t_n dt p m.castSucc) curr -
                f (radauNode t_n dt p m.castSucc) (U m.castSucc)) +
            (dt / 2) • ∑ j : Fin (p + 1), sdcWeight p m j • f (radauNode t_n dt p j) (U j)) :=
  rfl

@[simp, grind =]
theorem exSDCSweep_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) :
    exSDCSweep p f t_n dt u_n U 0 =
      u_n + (dt / 2) • ∑ j : Fin (p + 1), sdcInitWeight p j • f (radauNode t_n dt p j) (U j) :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem exSDCSweep_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) (m : Fin p) :
    exSDCSweep p f t_n dt u_n U m.succ =
      exSDCSweep p f t_n dt u_n U m.castSucc +
        (radauNode t_n dt p m.succ - radauNode t_n dt p m.castSucc) •
          (f (radauNode t_n dt p m.castSucc) (exSDCSweep p f t_n dt u_n U m.castSucc) -
            f (radauNode t_n dt p m.castSucc) (U m.castSucc)) +
        (dt / 2) • ∑ j : Fin (p + 1), sdcWeight p m j • f (radauNode t_n dt p j) (U j) :=
  Fin.induction_succ _ _ m

/-- `K`-th iterated nodal stage vector of the repaired right Gauss–Radau `ExSDC_p^K` scheme. -/
def exSDCIterate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) : Fin (p + 1) → E :=
  (exSDCSweep p f t_n dt u_n)^[K] (exSDGInit p f t_n dt u_n)

theorem exSDCIterate_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) :
    exSDCIterate p K f t_n dt u_n =
      (exSDCSweep p f t_n dt u_n)^[K] (exSDGInit p f t_n dt u_n) := rfl

@[simp, grind =]
theorem exSDCIterate_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) :
    exSDCIterate p 0 f t_n dt u_n = exSDGInit p f t_n dt u_n := rfl

@[simp, grind =]
theorem exSDCIterate_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) :
    exSDCIterate p (K + 1) f t_n dt u_n =
      exSDCSweep p f t_n dt u_n (exSDCIterate p K f t_n dt u_n) :=
  Function.iterate_succ_apply' (exSDCSweep p f t_n dt u_n) K (exSDGInit p f t_n dt u_n)

/-- One-step `ExSDC_p^K` time advance `u_{n+1} = u_{n,p}^K`. -/
def exSDCStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) : E :=
  exSDCIterate p K f t_n dt u_n (Fin.last p)

theorem exSDCStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) :
    exSDCStep p K f t_n dt u_n = exSDCIterate p K f t_n dt u_n (Fin.last p) := rfl

@[simp, grind =]
theorem exSDCStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) :
    exSDCStep p K f t_n dt u_n = exSDCIterate p K f t_n dt u_n (Fin.last p) := rfl

/-- Uniform-step `ExSDC_p^K` discrete trajectory starting at `(t₀, u₀)` with step size `dt`. -/
def exSDCTrajectory {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t₀ dt : ℝ) (u₀ : E) : ℕ → E
  | 0 => u₀
  | n + 1 => exSDCStep p K f (t₀ + (n : ℝ) * dt) dt (exSDCTrajectory p K f t₀ dt u₀ n)

@[simp, grind =]
theorem exSDCTrajectory_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t₀ dt : ℝ) (u₀ : E) :
    exSDCTrajectory p K f t₀ dt u₀ 0 = u₀ := rfl

@[simp, grind =]
theorem exSDCTrajectory_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p K : ℕ) (f : ℝ → E → E) (t₀ dt : ℝ) (u₀ : E) (n : ℕ) :
    exSDCTrajectory p K f t₀ dt u₀ (n + 1) =
      exSDCStep p K f (t₀ + (n : ℝ) * dt) dt (exSDCTrajectory p K f t₀ dt u₀ n) := rfl

/-- Fixed-point characterization of the repaired right Gauss–Radau `exSDCSweep`. -/
theorem exSDCSweep_eq_self_iff_radauCollocation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (Y : Fin (p + 1) → E) :
    exSDCSweep p f t_n dt u_n Y = Y ↔
      (radauCollocationTableau p).IsStageSolutionNonauto f t_n dt u_n Y := by
  rw [radauCollocationTableau_isStageSolutionNonauto_iff_sdgMatrixLWave]
  have h0_eq : (∑ j : Fin (p + 1), sdcInitWeight p j • f (radauNode t_n dt p j) (Y j)) =
      ∑ j : Fin (p + 1), (sdgMatrixLWave p 0 j * radauRefWeight p j) •
        f (radauNode t_n dt p j) (Y j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [sdcInitWeight_eq_sdgMatrixLWave_zero_mul_radauRefWeight]
  have hm_eq : ∀ m : Fin p,
      (∑ j : Fin (p + 1), sdcWeight p m j • f (radauNode t_n dt p j) (Y j)) =
      ∑ j : Fin (p + 1), (sdgMatrixLWave p m.succ j * radauRefWeight p j) •
        f (radauNode t_n dt p j) (Y j) := fun m ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [sdcWeight_eq_sdgMatrixLWave_mul_radauRefWeight]
  constructor
  · intro hY
    refine ⟨?_, fun m ↦ ?_⟩
    · have h0 := congrFun hY 0
      rw [exSDCSweep_zero, h0_eq] at h0
      exact h0.symm
    · have hm := congrFun hY m.succ
      rw [exSDCSweep_succ, hY, hm_eq] at hm
      simp only [sub_self, smul_zero, add_zero] at hm
      exact hm.symm
  · rintro ⟨h0, hm⟩
    ext i
    refine Fin.induction ?_ (fun m ih ↦ ?_) i
    · rw [exSDCSweep_zero, h0_eq, ← h0]
    · rw [exSDCSweep_succ, ih, sub_self, smul_zero, add_zero, hm_eq, ← hm m]

/-- **Unshifted initial-stage explicit SDC constant-velocity counterexample**:
on the 1D ODE `u'(t) = (1)` with `u(0) = 0`, for every polynomial degree `p : ℕ`, every sweep count
`K ≥ 1`, every `T > 0`, and every step count `N ≥ 1`, the unshifted explicit SDC sweep
(`u_{n,0}^{k+1} = u_n`) misses the exact solution `u(T) = (T)` by exact error
`T * radauUnitNode p 0 > 0`. -/
theorem printedExSDC_const_velocity_error_eq (p : ℕ) {K : ℕ} (hK : 1 ≤ K) {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 1 ≤ N) :
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ EuclideanSpace.single 0 1
    let u₀ : EuclideanSpace ℝ (Fin 1) := 0
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 t
    ContDiff ℝ ∞ (Function.uncurry f) ∧ IsODESolution f T u₀ u ∧
      ‖printedExSDCTrajectory p K f 0 (T / (N : ℝ)) u₀ N - u T‖ = T * radauUnitNode p 0 ∧
      0 < T * radauUnitNode p 0 := by
  intro f u₀ u
  have hf_smooth : ContDiff ℝ ∞ (Function.uncurry f) := contDiff_const
  have hu_sol : IsODESolution f T u₀ u := by
    refine ⟨hT, ?_, fun t _ ↦ ?_⟩
    · ext i; simp [u, u₀]
    · have hconst : u = fun s : ℝ ↦ s • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1 := by
        ext s i; fin_cases i; simp [u]
      rw [hconst]
      simpa [f] using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1))
  -- Exact evaluation of printedExSDCSweep for constant f
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hsweep : ∀ (t_n dt : ℝ) (u_n : EuclideanSpace ℝ (Fin 1)) (U : Fin (p + 1) → _),
      ∀ m : Fin (p + 1),
        printedExSDCSweep p f t_n dt u_n U m =
          u_n + (dt * (radauUnitNode p m - radauUnitNode p 0)) • e₀ := by
    intro t_n dt u_n U m
    refine Fin.induction ?_ (fun k ih ↦ ?_) m
    · simp [printedExSDCSweep_zero]
    · rw [printedExSDCSweep_succ, ih]
      have hf_diff : f (radauNode t_n dt p k.castSucc)
            (u_n + (dt * (radauUnitNode p k.castSucc - radauUnitNode p 0)) • e₀) -
          f (radauNode t_n dt p k.castSucc) (U k.castSucc) = 0 := sub_self e₀
      have hsum : (∑ j : Fin (p + 1), sdcWeight p k j • f (radauNode t_n dt p j) (U j)) =
          (radauRefNode p k.succ - radauRefNode p k.castSucc) • e₀ := by
        have hconst : ∀ j : Fin (p + 1), f (radauNode t_n dt p j) (U j) = e₀ := fun _ ↦ rfl
        simp_rw [hconst, ← Finset.sum_smul, sdcWeight_apply]
        have hint : ∑ j : Fin (p + 1),
            ∫ s in radauRefNode p k.castSucc..radauRefNode p k.succ, (radauLagrange p j).eval s =
            radauRefNode p k.succ - radauRefNode p k.castSucc := by
          rw [← intervalIntegral.integral_finsetSum fun j _ ↦
            (radauLagrange p j).continuous.intervalIntegrable _ _]
          have h1 : (∫ s in radauRefNode p k.castSucc..radauRefNode p k.succ,
              ∑ j : Fin (p + 1), (radauLagrange p j).eval s) =
              ∫ _ in radauRefNode p k.castSucc..radauRefNode p k.succ, (1 : ℝ) :=
            intervalIntegral.integral_congr fun s _ ↦ sum_eval_radauLagrange p s
          rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]
        rw [hint]
      rw [hf_diff, smul_zero, add_zero, hsum, smul_smul, add_assoc, ← add_smul]
      congr 1; congr 1
      rw [radauUnitNode_apply, radauUnitNode_apply, radauUnitNode_apply]; ring
  have hstep : ∀ (t_n dt : ℝ) (u_n : EuclideanSpace ℝ (Fin 1)),
      printedExSDCStep p K f t_n dt u_n = u_n + (dt * (1 - radauUnitNode p 0)) • e₀ := by
    intro t_n dt u_n
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    change ((printedExSDCSweep p f t_n dt u_n)^[K' + 1]
      (exSDGInit p f t_n dt u_n)) (Fin.last p) = _
    rw [Function.iterate_succ_apply']
    simpa [radauUnitNode_last] using
      hsweep t_n dt u_n ((printedExSDCSweep p f t_n dt u_n)^[K'] (exSDGInit p f t_n dt u_n))
        (Fin.last p)
  have htraj : ∀ n : ℕ,
      printedExSDCTrajectory p K f 0 (T / (N : ℝ)) u₀ n =
        ((n : ℝ) * (T / (N : ℝ)) * (1 - radauUnitNode p 0)) • e₀ := by
    intro n; induction n with
    | zero => simp [printedExSDCTrajectory, u₀]
    | succ n ih =>
      rw [printedExSDCTrajectory, hstep, ih, ← add_smul]
      congr 1; push_cast; ring
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hdiff : printedExSDCTrajectory p K f 0 (T / (N : ℝ)) u₀ N - u T =
      (-(T * radauUnitNode p 0)) • e₀ := by
    rw [htraj N, mul_div_cancel₀ _ hN0]
    have huT : u T = T • e₀ := by
      ext i; fin_cases i; simp [u, e₀]
    rw [huT, ← sub_smul]
    congr 1; ring
  have herr_norm : ‖printedExSDCTrajectory p K f 0 (T / (N : ℝ)) u₀ N - u T‖ =
      T * radauUnitNode p 0 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, PiLp.norm_single]
    simp only [norm_one, mul_one, abs_neg]
    have hpos_radau : 0 < radauUnitNode p 0 := (radauUnitNode_mem_Ioc p 0).1
    rw [abs_of_pos (mul_pos hT hpos_radau)]
  have hpos_err : 0 < T * radauUnitNode p 0 := mul_pos hT (radauUnitNode_mem_Ioc p 0).1
  refine ⟨hf_smooth, hu_sol, herr_norm, hpos_err⟩

/-- **The unshifted initial-stage explicit SDC scheme fails to achieve order
`min (2*p + 1) (K + 1)`** (witnessed for `p = 1`, `K = 2`, `T = 1` on `u' = (1)`, `u(0) = 0`). -/
theorem not_printedExSDC_order_min :
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ EuclideanSpace.single 0 1
    let u₀ : EuclideanSpace ℝ (Fin 1) := 0
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 t
    ContDiff ℝ ∞ (Function.uncurry f) ∧ IsODESolution f 1 u₀ u ∧
      ¬ ∃ C ≥ 0, ∀ N : ℕ, 1 ≤ N →
        ‖printedExSDCTrajectory 1 2 f 0 (1 / (N : ℝ)) u₀ N - u 1‖ ≤
          C * (1 / (N : ℝ)) ^ min (2 * 1 + 1) (2 + 1) := by
  intro f u₀ u
  have hc := printedExSDC_const_velocity_error_eq 1 (by omega : 1 ≤ 2) zero_lt_one (N := 1) le_rfl
  refine ⟨hc.1, hc.2.1, ?_⟩
  rintro ⟨C, hC0, hC⟩
  have hmin : min (2 * 1 + 1) (2 + 1) = 3 := by norm_num
  have hrad : radauUnitNode 1 0 = 1 / 3 := radauUnitNode_one.1
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (3 * C)
  let N' : ℕ := max N 1
  have hN'1 : 1 ≤ N' := le_max_right N 1
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hbound := hC N' hN'1
  have herr := (printedExSDC_const_velocity_error_eq 1 (by omega : 1 ≤ 2) zero_lt_one hN'1).2.2.1
  rw [herr, one_mul, hrad, hmin] at hbound
  have hN'_ge1 : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'1
  have hpow : (1 / (N' : ℝ)) ^ 3 ≤ 1 / (N' : ℝ) := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by positivity)
      (div_le_one_of_le₀ hN'_ge1 hN'_pos.le) (by omega : 1 ≤ 3)
  have hC_ge : 1 / 3 ≤ C / (N' : ℝ) := by
    calc (1 / 3 : ℝ) ≤ C * (1 / (N' : ℝ)) ^ 3 := hbound
      _ ≤ C * (1 / (N' : ℝ)) := mul_le_mul_of_nonneg_left hpow hC0
      _ = C / (N' : ℝ) := by ring
  have hlt : (N' : ℝ) ≤ 3 * C := by
    rw [le_div_iff₀ hN'_pos] at hC_ge; linarith
  have hN_le : (N : ℝ) ≤ (N' : ℝ) := by exact_mod_cast le_max_left N 1
  linarith

end DGWeakAndDefect

end Papers.arxiv_2312_09592
