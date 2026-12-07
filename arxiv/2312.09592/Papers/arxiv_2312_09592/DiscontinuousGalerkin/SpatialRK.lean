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

public import Papers.arxiv_2312_09592.DiscontinuousGalerkin.Spaces
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Polynomial

/-!
# Lax–Friedrichs DG Spatial Operator, Runge–Kutta Schemes, and Time-Step Scaling

This module formalizes under standard Lean axioms the Lax–Friedrichs numerical flux,
semi-discrete DG weak form and modal ODE operator `dgSpatialOp`, global conservation and linear
advection energy dissipation, TVD RK3 and classical RK4 equivalence to `ButcherTableau`, and
accuracy-matched time-step scaling from Xiaozhou Li, *Efficient Time Discretization for Exploring
Spatial Superconvergence of Discontinuous Galerkin Methods* (`arXiv:2312.09592v2`).

## Main declarations

- **Lax–Friedrichs flux and semi-discrete DG operator**: `laxFriedrichsFlux`,
  `dgCellSpatialForm`, `SatisfiesDGWeakForm`, `dgSpatialOp`,
  `inner_dgSpatialOp_eq_sum_dgCellSpatialForm`, `satisfiesDGWeakForm_dgModalEquiv_iff`,
  `sum_dgCellSpatialForm_const_one`, `sum_dgCellSpatialForm_linear_self`,
  `sum_dgCellSpatialForm_linear_self_nonpos`.
- **Runge–Kutta integrators and superconvergence time-step scaling**: `tvdRK3Stage1`,
  `tvdRK3Stage2`, `tvdRK3Step`, `tvdRK3Step_eq_shuOsherRK3Tableau`,
  `tvdRK3Step_strong_stability_const`, `tvdRK3Step_strong_stability_nonauto`,
  `classicRK4Tableau`, `rk4Step_eq_classicRK4Tableau`, `effectiveTimeStep`,
  `rk3MatchedTimeStep`, `rk3MatchedTimeStep_pow_three`, `exists_rk3MatchedTimeStep_lt_cfl`.

## Source correspondence

- Section 2 (`\label{eq:weak-s}`, `\label{eq:system}`, `\label{eq:RK3}`): `laxFriedrichsFlux`,
  `dgCellSpatialForm`, `SatisfiesDGWeakForm`, `dgSpatialOp`, `tvdRK3Stage1`, `tvdRK3Stage2`,
  `tvdRK3Step`.
- Sections 3.1–3.2 and 5.1 (`\label{eq:t-cond}`, `\label{eq:order}`, `\label{eq:RK4}`):
  `classicRK4Tableau`, `effectiveTimeStep`, `rk3MatchedTimeStep`,
  `exists_rk3MatchedTimeStep_lt_cfl`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial

namespace Papers.arxiv_2312_09592

/-! ### 1. Lax–Friedrichs Numerical Flux, Semi-Discrete DG Weak Form, and Spatial ODE Operator -/

/-- Lax–Friedrichs numerical flux
$\hat{f}(u^-, u^+) = \frac{1}{2}\bigl(f(u^-) + f(u^+) - \alpha (u^+ - u^-)\bigr)$. -/
def laxFriedrichsFlux (f : ℝ → ℝ) (α uMinus uPlus : ℝ) : ℝ :=
  (f uMinus + f uPlus - α * (uPlus - uMinus)) / 2

/-- Definitional unfolding of `laxFriedrichsFlux`. -/
lemma laxFriedrichsFlux_def (f : ℝ → ℝ) (α uMinus uPlus : ℝ) :
    laxFriedrichsFlux f α uMinus uPlus = (f uMinus + f uPlus - α * (uPlus - uMinus)) / 2 := rfl

/-- Consistency of the Lax–Friedrichs flux: $\hat{f}(u, u) = f(u)$. -/
@[simp, grind =]
theorem laxFriedrichsFlux_self (f : ℝ → ℝ) (α u : ℝ) :
    laxFriedrichsFlux f α u u = f u := by
  simp [laxFriedrichsFlux]

/-- Monotonicity of the Lax–Friedrichs flux in its left argument $u^-$ when
$\forall x,\, |f'(x)| \le \alpha$. -/
theorem laxFriedrichsFlux_mono_left {f : ℝ → ℝ} (hf : Differentiable ℝ f) {α : ℝ}
    (hα : ∀ x : ℝ, |deriv f x| ≤ α) (uPlus : ℝ) :
    Monotone fun uMinus ↦ laxFriedrichsFlux f α uMinus uPlus := by
  intro a b hab
  simp only [laxFriedrichsFlux]
  have hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x := fun x _ ↦ hf x
  have hle : |f b - f a| ≤ α * (b - a) := by
    have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le hdiff
      (fun x _ ↦ hα x) (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hnorm
  linarith [(abs_le.mp hle).1]

/-- Antitonicity of the Lax–Friedrichs flux in its right argument $u^+$ when
$\forall x,\, |f'(x)| \le \alpha$. -/
theorem laxFriedrichsFlux_anti_right {f : ℝ → ℝ} (hf : Differentiable ℝ f) {α : ℝ}
    (hα : ∀ x : ℝ, |deriv f x| ≤ α) (uMinus : ℝ) :
    Antitone fun uPlus ↦ laxFriedrichsFlux f α uMinus uPlus := by
  intro a b hab
  simp only [laxFriedrichsFlux]
  have hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x := fun x _ ↦ hf x
  have hle : |f b - f a| ≤ α * (b - a) := by
    have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le hdiff
      (fun x _ ↦ hα x) (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hnorm
  linarith [(abs_le.mp hle).2]

/-- Upwind simplification for linear advection $f(u) = c u$ with $\alpha = |c|$: when $c \ge 0$,
`laxFriedrichsFlux` equals the left-biased upwind flux $c u^-$. -/
@[simp, grind =]
theorem laxFriedrichsFlux_linear_nonneg {c : ℝ} (hc : 0 ≤ c) (uMinus uPlus : ℝ) :
    laxFriedrichsFlux (fun w ↦ c * w) |c| uMinus uPlus = c * uMinus := by
  simp only [laxFriedrichsFlux, abs_of_nonneg hc]
  ring

/-- Upwind simplification for linear advection $f(u) = c u$ with $\alpha = |c|$: when $c \le 0$,
`laxFriedrichsFlux` equals the right-biased upwind flux $c u^+$. -/
@[simp, grind =]
theorem laxFriedrichsFlux_linear_nonpos {c : ℝ} (hc : c ≤ 0) (uMinus uPlus : ℝ) :
    laxFriedrichsFlux (fun w ↦ c * w) |c| uMinus uPlus = c * uPlus := by
  simp only [laxFriedrichsFlux, abs_of_nonpos hc]
  ring

/-- Cell spatial DG bilinear/semilinear form on cell $I_j = [x_j, x_{j+1}]$:
$\int_{x_j}^{x_{j+1}} f(u(x)) v'(x)\,dx - \hat{f}_{j+1} v(x_{j+1}^-) + \hat{f}_j v(x_j^+)$. -/
def dgCellSpatialForm (f : ℝ → ℝ) (α a b : ℝ) (N : ℕ) (u v : ℝ → ℝ) (j : Fin N) : ℝ :=
  (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), f (u x) * deriv v x) -
    laxFriedrichsFlux f α (leftTrace u (meshNode a b N (j.1 + 1)))
      (rightTrace u (meshNode a b N (j.1 + 1))) * leftTrace v (meshNode a b N (j.1 + 1)) +
    laxFriedrichsFlux f α (leftTrace u (meshNode a b N j.1))
      (rightTrace u (meshNode a b N j.1)) * rightTrace v (meshNode a b N j.1)

/-- Definitional unfolding of `dgCellSpatialForm`. -/
lemma dgCellSpatialForm_def (f : ℝ → ℝ) (α a b : ℝ) (N : ℕ) (u v : ℝ → ℝ) (j : Fin N) :
    dgCellSpatialForm f α a b N u v j =
      (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), f (u x) * deriv v x) -
        laxFriedrichsFlux f α (leftTrace u (meshNode a b N (j.1 + 1)))
          (rightTrace u (meshNode a b N (j.1 + 1))) * leftTrace v (meshNode a b N (j.1 + 1)) +
        laxFriedrichsFlux f α (leftTrace u (meshNode a b N j.1))
          (rightTrace u (meshNode a b N j.1)) * rightTrace v (meshNode a b N j.1) := rfl

/-- Polynomial-representative formula for `dgCellSpatialForm` when $u, v \in \mathrm{dgSpace}$. -/
theorem dgCellSpatialForm_eq_cellPoly {f : ℝ → ℝ} {α a b : ℝ} (hab : a < b) {N p : ℕ}
    {u v : ℝ → ℝ} (hu : u ∈ dgSpace a b N p) (hv : v ∈ dgSpace a b N p) (j : Fin N) :
    dgCellSpatialForm f α a b N u v j =
      (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        f ((cellPoly hu j).eval x) * (cellPoly hv j).derivative.eval x) -
        laxFriedrichsFlux f α (leftTrace u (meshNode a b N (j.1 + 1)))
          (rightTrace u (meshNode a b N (j.1 + 1))) * leftTrace v (meshNode a b N (j.1 + 1)) +
        laxFriedrichsFlux f α (leftTrace u (meshNode a b N j.1))
          (rightTrace u (meshNode a b N j.1)) * rightTrace v (meshNode a b N j.1) := by
  simp only [dgCellSpatialForm]
  congr 2
  have h1 := intervalIntegral_eq_eval_cellPoly hab hu j (fun x y ↦ f y * deriv v x)
  have h2 := intervalIntegral_deriv_eq_cellPoly hab hv j
    (fun x y ↦ f ((cellPoly hu j).eval x) * y)
  exact h1.trans h2

/-- Semi-discrete DG weak formulation predicate on `periodicDGSpace a b N p`:
$\int_{I_j} u_t v_h\,dx = \mathrm{dgCellSpatialForm}(f, \alpha, a, b, N, u(t), v_h, j)$ for all
$v_h \in \mathrm{periodicDGSpace}(a, b, N, p)$ and all $j \in \mathrm{Fin}\ N$. -/
def SatisfiesDGWeakForm (f : ℝ → ℝ) (α a b : ℝ) (N p : ℕ) (u du : ℝ → ℝ) : Prop :=
  u ∈ periodicDGSpace a b N p ∧ du ∈ periodicDGSpace a b N p ∧
    ∀ v ∈ periodicDGSpace a b N p, ∀ j : Fin N,
      (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), du x * v x) =
        dgCellSpatialForm f α a b N u v j

/-- Definitional unfolding of `SatisfiesDGWeakForm`. -/
lemma satisfiesDGWeakForm_def (f : ℝ → ℝ) (α a b : ℝ) (N p : ℕ) (u du : ℝ → ℝ) :
    SatisfiesDGWeakForm f α a b N p u du =
      (u ∈ periodicDGSpace a b N p ∧ du ∈ periodicDGSpace a b N p ∧
        ∀ v ∈ periodicDGSpace a b N p, ∀ j : Fin N,
          (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), du x * v x) =
            dgCellSpatialForm f α a b N u v j) := rfl

/-- Discrete spatial DG ODE operator $\mathcal{L}_h$ in modal Legendre coordinates on
`EuclideanSpace ℝ (Fin (N * (p + 1)))`. -/
def dgSpatialOp (f : ℝ → ℝ) (α a b : ℝ) (hab : a < b) (N : ℕ) (hN : 0 < N) (p : ℕ)
    (c : EuclideanSpace ℝ (Fin (N * (p + 1)))) : EuclideanSpace ℝ (Fin (N * (p + 1))) :=
  WithLp.toLp 2 fun idx ↦ ∑ j : Fin N,
    dgCellSpatialForm f α a b N (dgModalEquiv hab hN p c : ℝ → ℝ)
      (dgModalBasisFun a b N p hN idx) j

/-- Riesz variational characterization of `dgSpatialOp`:
$\langle \mathcal{L}_h(c), d \rangle = \sum_j \mathrm{dgCellSpatialForm}(\Phi c, \Phi d, j)$
for continuous flux $f$. -/
theorem inner_dgSpatialOp_eq_sum_dgCellSpatialForm {f : ℝ → ℝ} (hf : Continuous f)
    {α a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ)
    (c d : EuclideanSpace ℝ (Fin (N * (p + 1)))) :
    inner ℝ (dgSpatialOp f α a b hab N hN p c) d =
      ∑ j : Fin N, dgCellSpatialForm f α a b N (dgModalEquiv hab hN p c : ℝ → ℝ)
        (dgModalEquiv hab hN p d : ℝ → ℝ) j := by
  let u : ℝ → ℝ := (dgModalEquiv hab hN p c : ℝ → ℝ)
  have hu : u ∈ dgSpace a b N p := (dgModalEquiv hab hN p c).2.2
  have hin : inner ℝ (dgSpatialOp f α a b hab N hN p c) d =
      ∑ idx : Fin (N * (p + 1)), d idx *
        ∑ j : Fin N, dgCellSpatialForm f α a b N u (dgModalBasisFun a b N p hN idx) j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dgSpatialOp, dotProduct, u]
  rw [hin]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hform : (∑ idx : Fin (N * (p + 1)),
      d idx * dgCellSpatialForm f α a b N u (dgModalBasisFun a b N p hN idx) j) =
      dgCellSpatialForm f α a b N u (dgModalEquiv hab hN p d : ℝ → ℝ) j := by
    let Φd : ℝ → ℝ := (dgModalEquiv hab hN p d : ℝ → ℝ)
    have hΦd : Φd ∈ periodicDGSpace a b N p := (dgModalEquiv hab hN p d).2
    have hpoly_eq : cellPoly hΦd.2 j = ∑ idx : Fin (N * (p + 1)),
        d idx • cellPoly (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j := by
      refine cellPoly_unique hab hΦd.2 j fun x hx ↦ ?_
      dsimp only
      rw [Polynomial.eval_finsetSum]
      simp only [Φd, dgModalEquiv_apply, Polynomial.eval_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [eqOn_cellPoly (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j hx]
    have hderiv_lin : ∀ x : ℝ, (cellPoly hΦd.2 j).derivative.eval x =
        ∑ idx : Fin (N * (p + 1)), d idx *
          (cellPoly
            (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j).derivative.eval x := by
      intro x
      rw [hpoly_eq]
      simp only [Polynomial.derivative_sum, Polynomial.derivative_smul, Polynomial.eval_finsetSum,
        Polynomial.eval_smul, smul_eq_mul]
    have hL_lin : leftTrace Φd (meshNode a b N (j.1 + 1)) =
        ∑ idx : Fin (N * (p + 1)), d idx *
          leftTrace (dgModalBasisFun a b N p hN idx) (meshNode a b N (j.1 + 1)) := by
      rw [leftTrace_meshNode_succ_eq_cellPoly hab hΦd.2 j, hpoly_eq,
        Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Polynomial.eval_smul, smul_eq_mul,
        leftTrace_meshNode_succ_eq_cellPoly hab
          (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j]
    have hR_lin : rightTrace Φd (meshNode a b N j.1) =
        ∑ idx : Fin (N * (p + 1)), d idx *
          rightTrace (dgModalBasisFun a b N p hN idx) (meshNode a b N j.1) := by
      rw [rightTrace_meshNode_eq_cellPoly hab hΦd.2 j, hpoly_eq, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Polynomial.eval_smul, smul_eq_mul,
        rightTrace_meshNode_eq_cellPoly hab (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j]
    have hint_lin : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
          f ((cellPoly hu j).eval x) * (cellPoly hΦd.2 j).derivative.eval x) =
        ∑ idx : Fin (N * (p + 1)), d idx *
          ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
            f ((cellPoly hu j).eval x) *
              (cellPoly
                (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j).derivative.eval x := by
      have hfn : (fun x ↦
            f ((cellPoly hu j).eval x) * (cellPoly hΦd.2 j).derivative.eval x) =
          fun x ↦ ∑ idx : Fin (N * (p + 1)), d idx *
            (f ((cellPoly hu j).eval x) *
              (cellPoly
                (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j).derivative.eval x) := by
        ext x
        rw [hderiv_lin x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ by ring
      rw [hfn, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun idx _ ↦ intervalIntegral.integral_const_mul _ _
      · intro idx _
        have hc : Continuous (fun x ↦ d idx * (f ((cellPoly hu j).eval x) *
            (cellPoly
              (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j).derivative.eval x)) :=
          continuous_const.mul ((hf.comp (cellPoly hu j).continuous).mul
            (cellPoly
              (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j).derivative.continuous)
        exact hc.intervalIntegrable _ _
    rw [dgCellSpatialForm_eq_cellPoly hab hu hΦd.2 j, hint_lin, hL_lin, hR_lin]
    have hcell_idx : ∀ idx : Fin (N * (p + 1)),
        dgCellSpatialForm f α a b N u (dgModalBasisFun a b N p hN idx) j =
          (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
            f ((cellPoly hu j).eval x) *
              (cellPoly
                (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j).derivative.eval x) -
            laxFriedrichsFlux f α (leftTrace u (meshNode a b N (j.1 + 1)))
              (rightTrace u (meshNode a b N (j.1 + 1))) *
              leftTrace (dgModalBasisFun a b N p hN idx) (meshNode a b N (j.1 + 1)) +
            laxFriedrichsFlux f α (leftTrace u (meshNode a b N j.1))
              (rightTrace u (meshNode a b N j.1)) *
              rightTrace (dgModalBasisFun a b N p hN idx) (meshNode a b N j.1) :=
      fun idx ↦ dgCellSpatialForm_eq_cellPoly hab hu
        (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j
    simp_rw [hcell_idx]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2 : (∑ x : Fin (N * (p + 1)), d x *
          (laxFriedrichsFlux f α (leftTrace u (meshNode a b N (j.1 + 1)))
              (rightTrace u (meshNode a b N (j.1 + 1))) *
            leftTrace (dgModalBasisFun a b N p hN x) (meshNode a b N (j.1 + 1)))) =
        laxFriedrichsFlux f α (leftTrace u (meshNode a b N (j.1 + 1)))
            (rightTrace u (meshNode a b N (j.1 + 1))) *
          ∑ x : Fin (N * (p + 1)), d x *
            leftTrace (dgModalBasisFun a b N p hN x) (meshNode a b N (j.1 + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ by ring
    have h3 : (∑ x : Fin (N * (p + 1)), d x *
          (laxFriedrichsFlux f α (leftTrace u (meshNode a b N j.1))
              (rightTrace u (meshNode a b N j.1)) *
            rightTrace (dgModalBasisFun a b N p hN x) (meshNode a b N j.1))) =
        laxFriedrichsFlux f α (leftTrace u (meshNode a b N j.1))
            (rightTrace u (meshNode a b N j.1)) *
          ∑ x : Fin (N * (p + 1)), d x *
            rightTrace (dgModalBasisFun a b N p hN x) (meshNode a b N j.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ by ring
    rw [h2, h3]
  exact hform

/-- Equivalence between `SatisfiesDGWeakForm` and the modal ODE equation
`dc = dgSpatialOp ... c`. -/
theorem satisfiesDGWeakForm_dgModalEquiv_iff {f : ℝ → ℝ} (hf : Continuous f) {α a b : ℝ}
    (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ)
    (c dc : EuclideanSpace ℝ (Fin (N * (p + 1)))) :
    SatisfiesDGWeakForm f α a b N p (dgModalEquiv hab hN p c : ℝ → ℝ)
        (dgModalEquiv hab hN p dc : ℝ → ℝ) ↔
      dc = dgSpatialOp f α a b hab N hN p c := by
  let u : ℝ → ℝ := (dgModalEquiv hab hN p c : ℝ → ℝ)
  let du : ℝ → ℝ := (dgModalEquiv hab hN p dc : ℝ → ℝ)
  have cell_integral_basis : ∀ (dc' : EuclideanSpace ℝ (Fin (N * (p + 1))))
      (j : Fin N) (idx : Fin (N * (p + 1))),
      (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        (dgModalEquiv hab hN p dc' : ℝ → ℝ) x * dgModalBasisFun a b N p hN idx x) =
        if (finProdFinEquiv.symm idx).1 = j then dc' idx else 0 := by
    intro dc' j idx
    have hdc_mem := (dgModalEquiv hab hN p dc').2.2
    have hidx_mem := (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2
    rw [intervalIntegral_eq_eval_cellPoly hab hdc_mem j
      (fun x y ↦ y * dgModalBasisFun a b N p hN idx x)]
    rw [intervalIntegral_eq_eval_cellPoly hab hidx_mem j
      (fun x y ↦ (cellPoly hdc_mem j).eval x * y)]
    by_cases hj : (finProdFinEquiv.symm idx).1 = j
    · simp only [hj, ↓reduceIte]
      have hcoord : dc' idx = ∫ x in a..b,
          (dgModalEquiv hab hN p dc' : ℝ → ℝ) x * dgModalBasisFun a b N p hN idx x := by
        have hli := (dgModalEquiv hab hN p).left_inv dc'
        exact (congrArg (fun z : EuclideanSpace ℝ (Fin (N * (p + 1))) ↦ z idx) hli).symm
      rw [hcoord, intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN hdc_mem hidx_mem]
      symm
      rw [Finset.sum_eq_single j]
      · intro j' _ hj'
        have hne : j' ≠ (finProdFinEquiv.symm idx).1 := by rw [hj]; exact hj'
        have hcp := cellPoly_dgModalBasisFun hab hN idx j'
        simp only [hne, ↓reduceIte] at hcp
        rw [hcp]
        simp
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    · simp only [hj, ↓reduceIte]
      have hcp := cellPoly_dgModalBasisFun hab hN idx j
      simp only [Ne.symm hj, ↓reduceIte] at hcp
      rw [hcp]
      simp
  have cell_form_basis : ∀ (j : Fin N) (idx : Fin (N * (p + 1))),
      dgCellSpatialForm f α a b N u (dgModalBasisFun a b N p hN idx) j =
        if (finProdFinEquiv.symm idx).1 = j then
          ∑ j' : Fin N, dgCellSpatialForm f α a b N u (dgModalBasisFun a b N p hN idx) j'
        else 0 := by
    intro j idx
    by_cases hj : (finProdFinEquiv.symm idx).1 = j
    · simp only [hj, ↓reduceIte]
      symm
      rw [Finset.sum_eq_single j]
      · intro j' _ hj'
        have hu := (dgModalEquiv hab hN p c).2.2
        have hidx := (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2
        have hcp := cellPoly_dgModalBasisFun hab hN idx j'
        have hne : j' ≠ (finProdFinEquiv.symm idx).1 := by rw [hj]; exact hj'
        simp only [hne, ↓reduceIte] at hcp
        rw [dgCellSpatialForm_eq_cellPoly hab hu hidx j',
          leftTrace_meshNode_succ_eq_cellPoly hab hidx j',
          rightTrace_meshNode_eq_cellPoly hab hidx j', hcp]
        simp
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    · simp only [hj, ↓reduceIte]
      have hu := (dgModalEquiv hab hN p c).2.2
      have hidx := (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2
      have hcp := cellPoly_dgModalBasisFun hab hN idx j
      simp only [Ne.symm hj, ↓reduceIte] at hcp
      rw [dgCellSpatialForm_eq_cellPoly hab hu hidx j,
        leftTrace_meshNode_succ_eq_cellPoly hab hidx j,
        rightTrace_meshNode_eq_cellPoly hab hidx j, hcp]
      simp
  constructor
  · intro ⟨_, _, hweak⟩
    ext idx
    have hidx := hweak (dgModalBasisFun a b N p hN idx)
      (dgModalBasisFun_mem_periodicDGSpace hab hN idx)
    have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hidx j
    have hmul : (∫ x in a..b, du x * dgModalBasisFun a b N p hN idx x) =
        ∑ j : Fin N, ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
          du x * dgModalBasisFun a b N p hN idx x :=
      intervalIntegral_add_cells a b hN fun j ↦
        intervalIntegrable_dgSpace_mul_on_cell hab (dgModalEquiv hab hN p dc).2.2
          (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j
    rw [← hmul] at hsum
    have hcoord : (∫ x in a..b, du x * dgModalBasisFun a b N p hN idx x) = dc idx := by
      have hli := (dgModalEquiv hab hN p).left_inv dc
      exact congrArg (fun z : EuclideanSpace ℝ (Fin (N * (p + 1))) ↦ z idx) hli
    rw [hcoord] at hsum
    simpa [dgSpatialOp] using hsum
  · rintro rfl
    refine ⟨(dgModalEquiv hab hN p c).2, (dgModalEquiv hab hN p _).2, fun v hv j ↦ ?_⟩
    obtain ⟨d, hd⟩ := (dgModalEquiv hab hN p).surjective ⟨v, hv⟩
    have hv_eq : v = (dgModalEquiv hab hN p d : ℝ → ℝ) := by
      simpa using congrArg Subtype.val hd.symm
    rw [hv_eq]
    let Φd : ℝ → ℝ := (dgModalEquiv hab hN p d : ℝ → ℝ)
    let rhs : ℝ → ℝ := (dgModalEquiv hab hN p (dgSpatialOp f α a b hab N hN p c) : ℝ → ℝ)
    have hrhs_mem : rhs ∈ dgSpace a b N p :=
      (dgModalEquiv hab hN p (dgSpatialOp f α a b hab N hN p c)).2.2
    have hΦd_mem : Φd ∈ dgSpace a b N p := (dgModalEquiv hab hN p d).2.2
    have hpoly_d : cellPoly hΦd_mem j = ∑ idx : Fin (N * (p + 1)),
        d idx • cellPoly (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j := by
      refine cellPoly_unique hab hΦd_mem j fun x hx ↦ ?_
      dsimp only
      rw [Polynomial.eval_finsetSum]
      simp only [Φd, dgModalEquiv_apply, Polynomial.eval_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [eqOn_cellPoly (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j hx]
    have hLHS : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), rhs x * Φd x) =
        ∑ idx : Fin (N * (p + 1)), d idx *
          ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
            rhs x * dgModalBasisFun a b N p hN idx x := by
      rw [intervalIntegral_eq_eval_cellPoly hab hrhs_mem j (fun x y ↦ y * Φd x),
        intervalIntegral_eq_eval_cellPoly hab hΦd_mem j
          (fun x y ↦ (cellPoly hrhs_mem j).eval x * y)]
      have hfn : (fun x ↦ (cellPoly hrhs_mem j).eval x * (cellPoly hΦd_mem j).eval x) =
          fun x ↦ ∑ idx : Fin (N * (p + 1)), d idx *
            ((cellPoly hrhs_mem j).eval x *
              (cellPoly (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j).eval x) := by
        ext x
        rw [hpoly_d, Polynomial.eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        simp only [Polynomial.eval_smul, smul_eq_mul]
        ring
      rw [hfn, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have h1 := intervalIntegral_eq_eval_cellPoly hab hrhs_mem j
          (fun x y ↦ y * dgModalBasisFun a b N p hN idx x)
        have h2 := intervalIntegral_eq_eval_cellPoly hab
          (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j
          (fun x y ↦ (cellPoly hrhs_mem j).eval x * y)
        exact (h1.trans h2).symm
      · intro idx _
        have hcont : Continuous (fun x ↦ d idx * ((cellPoly hrhs_mem j).eval x *
            (cellPoly (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j).eval x)) :=
          continuous_const.mul ((cellPoly hrhs_mem j).continuous.mul
            (cellPoly (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j).continuous)
        exact hcont.intervalIntegrable _ _
    have hRHS : dgCellSpatialForm f α a b N u Φd j = ∑ idx : Fin (N * (p + 1)),
        d idx * dgCellSpatialForm f α a b N u (dgModalBasisFun a b N p hN idx) j := by
      have hu := (dgModalEquiv hab hN p c).2.2
      have hderiv_lin : ∀ x : ℝ, (cellPoly hΦd_mem j).derivative.eval x =
          ∑ idx : Fin (N * (p + 1)), d idx *
            (cellPoly (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j).derivative.eval
              x := by
        intro x
        rw [hpoly_d]
        simp only [Polynomial.derivative_sum, Polynomial.derivative_smul, Polynomial.eval_finsetSum,
          Polynomial.eval_smul, smul_eq_mul]
      have hL_lin : leftTrace Φd (meshNode a b N (j.1 + 1)) =
          ∑ idx : Fin (N * (p + 1)), d idx *
            leftTrace (dgModalBasisFun a b N p hN idx) (meshNode a b N (j.1 + 1)) := by
        rw [leftTrace_meshNode_succ_eq_cellPoly hab hΦd_mem j, hpoly_d,
          Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [Polynomial.eval_smul, smul_eq_mul,
          leftTrace_meshNode_succ_eq_cellPoly hab
            (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j]
      have hR_lin : rightTrace Φd (meshNode a b N j.1) =
          ∑ idx : Fin (N * (p + 1)), d idx *
            rightTrace (dgModalBasisFun a b N p hN idx) (meshNode a b N j.1) := by
        rw [rightTrace_meshNode_eq_cellPoly hab hΦd_mem j, hpoly_d, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [Polynomial.eval_smul, smul_eq_mul,
          rightTrace_meshNode_eq_cellPoly hab (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j]
      have hint_lin : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
            f ((cellPoly hu j).eval x) * (cellPoly hΦd_mem j).derivative.eval x) =
          ∑ idx : Fin (N * (p + 1)), d idx *
            ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
              f ((cellPoly hu j).eval x) *
                (cellPoly
                  (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j).derivative.eval x := by
        have hfn : (fun x ↦
              f ((cellPoly hu j).eval x) * (cellPoly hΦd_mem j).derivative.eval x) =
            fun x ↦ ∑ idx : Fin (N * (p + 1)), d idx *
              (f ((cellPoly hu j).eval x) *
                (cellPoly
                  (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j).derivative.eval x) := by
          ext x
          rw [hderiv_lin x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ ↦ by ring
        rw [hfn, intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun idx _ ↦ intervalIntegral.integral_const_mul _ _
        · intro idx _
          have hc : Continuous (fun x ↦ d idx * (f ((cellPoly hu j).eval x) *
              (cellPoly
                (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j).derivative.eval x)) :=
            continuous_const.mul ((hf.comp (cellPoly hu j).continuous).mul
              (cellPoly
                (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j).derivative.continuous)
          exact hc.intervalIntegrable _ _
      rw [dgCellSpatialForm_eq_cellPoly hab hu hΦd_mem j, hint_lin, hL_lin, hR_lin]
      have hcell_idx : ∀ idx : Fin (N * (p + 1)),
          dgCellSpatialForm f α a b N u (dgModalBasisFun a b N p hN idx) j =
            (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
              f ((cellPoly hu j).eval x) *
                (cellPoly
                  (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j).derivative.eval x) -
              laxFriedrichsFlux f α (leftTrace u (meshNode a b N (j.1 + 1)))
                (rightTrace u (meshNode a b N (j.1 + 1))) *
                leftTrace (dgModalBasisFun a b N p hN idx) (meshNode a b N (j.1 + 1)) +
              laxFriedrichsFlux f α (leftTrace u (meshNode a b N j.1))
                (rightTrace u (meshNode a b N j.1)) *
                rightTrace (dgModalBasisFun a b N p hN idx) (meshNode a b N j.1) :=
        fun idx ↦ dgCellSpatialForm_eq_cellPoly hab hu
          (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j
      simp_rw [hcell_idx]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h2 : (∑ idx : Fin (N * (p + 1)), d idx *
            (laxFriedrichsFlux f α (leftTrace u (meshNode a b N (j.1 + 1)))
                (rightTrace u (meshNode a b N (j.1 + 1))) *
              leftTrace (dgModalBasisFun a b N p hN idx) (meshNode a b N (j.1 + 1)))) =
          laxFriedrichsFlux f α (leftTrace u (meshNode a b N (j.1 + 1)))
              (rightTrace u (meshNode a b N (j.1 + 1))) *
            ∑ idx : Fin (N * (p + 1)), d idx *
              leftTrace (dgModalBasisFun a b N p hN idx) (meshNode a b N (j.1 + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ by ring
      have h3 : (∑ idx : Fin (N * (p + 1)), d idx *
            (laxFriedrichsFlux f α (leftTrace u (meshNode a b N j.1))
                (rightTrace u (meshNode a b N j.1)) *
              rightTrace (dgModalBasisFun a b N p hN idx) (meshNode a b N j.1))) =
          laxFriedrichsFlux f α (leftTrace u (meshNode a b N j.1))
            (rightTrace u (meshNode a b N j.1)) *
            ∑ idx : Fin (N * (p + 1)), d idx *
              rightTrace (dgModalBasisFun a b N p hN idx) (meshNode a b N j.1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ by ring
      rw [h2, h3]
    change (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), rhs x * Φd x) =
      dgCellSpatialForm f α a b N u Φd j
    rw [hLHS, hRHS]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [cell_integral_basis (dgSpatialOp f α a b hab N hN p c) j idx, cell_form_basis j idx]
    split_ifs with hj
    · change d idx * (dgSpatialOp f α a b hab N hN p c) idx =
        d idx * ∑ j', dgCellSpatialForm f α a b N u (dgModalBasisFun a b N p hN idx) j'
      rfl
    · rfl

/-- Discrete global conservation of mass on `periodicDGSpace a b N p`: testing against $v \equiv 1$
and summing over all $N$ cells cancels every numerical flux telescopically to $0$. -/
theorem sum_dgCellSpatialForm_const_one {f : ℝ → ℝ} {α a b : ℝ} {N p : ℕ}
    (hN : 0 < N) {u : ℝ → ℝ} (hu : u ∈ periodicDGSpace a b N p) :
    (∑ j : Fin N, dgCellSpatialForm f α a b N u (fun _ ↦ 1) j) = 0 := by
  have hterm : ∀ j : Fin N, dgCellSpatialForm f α a b N u (fun _ ↦ 1) j =
      laxFriedrichsFlux f α (leftTrace u (meshNode a b N j.1))
        (rightTrace u (meshNode a b N j.1)) -
      laxFriedrichsFlux f α (leftTrace u (meshNode a b N (j.1 + 1)))
        (rightTrace u (meshNode a b N (j.1 + 1))) := fun j ↦ by
    have hd : ∀ x : ℝ, deriv (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := fun _ ↦ deriv_const _ _
    simp [dgCellSpatialForm, hd, leftTrace_const, rightTrace_const]
    ring
  simp_rw [hterm]
  have hsum : (∑ j : Fin N,
      (laxFriedrichsFlux f α (leftTrace u (meshNode a b N j.1))
          (rightTrace u (meshNode a b N j.1)) -
        laxFriedrichsFlux f α (leftTrace u (meshNode a b N (j.1 + 1)))
          (rightTrace u (meshNode a b N (j.1 + 1))))) =
      laxFriedrichsFlux f α (leftTrace u (meshNode a b N 0))
        (rightTrace u (meshNode a b N 0)) -
      laxFriedrichsFlux f α (leftTrace u (meshNode a b N N))
        (rightTrace u (meshNode a b N N)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      laxFriedrichsFlux f α (leftTrace u (meshNode a b N k)) (rightTrace u (meshNode a b N k)) -
      laxFriedrichsFlux f α (leftTrace u (meshNode a b N (k + 1)))
        (rightTrace u (meshNode a b N (k + 1)))) N]
    exact Finset.sum_range_sub' (fun k ↦ laxFriedrichsFlux f α
      (leftTrace u (meshNode a b N k)) (rightTrace u (meshNode a b N k))) N
  rw [hsum, meshNode_zero, meshNode_self a b hN,
    leftTrace_periodicDGSpace_endpoints hu, rightTrace_periodicDGSpace_endpoints hu, sub_self]

/-- Energy dissipation identity for linear advection $f(u) = c u$ with Lax–Friedrichs flux
$\alpha = |c|$ on `periodicDGSpace a b N p`:
$\sum_{j=0}^{N-1} \mathrm{dgCellSpatialForm}(c \cdot \mathrm{id}, |c|, a, b, N, u, u, j)
  = -\frac{|c|}{2} \sum_{j=0}^{N-1} (u(x_j^+) - u(x_j^-))^2 \le 0$. -/
theorem sum_dgCellSpatialForm_linear_self {c a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    {u : ℝ → ℝ} (hu : u ∈ periodicDGSpace a b N p) :
    (∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N u u j) =
      -(|c| / 2) * ∑ j : Fin N, (rightTrace u (meshNode a b N j.1) -
        leftTrace u (meshNode a b N j.1)) ^ 2 := by
  have hcell : ∀ j : Fin N,
      dgCellSpatialForm (fun w ↦ c * w) |c| a b N u u j =
        (c / 2 * (leftTrace u (meshNode a b N (j.1 + 1)) ^ 2 -
            rightTrace u (meshNode a b N j.1) ^ 2)) -
          laxFriedrichsFlux (fun w ↦ c * w) |c| (leftTrace u (meshNode a b N (j.1 + 1)))
            (rightTrace u (meshNode a b N (j.1 + 1))) *
            leftTrace u (meshNode a b N (j.1 + 1)) +
          laxFriedrichsFlux (fun w ↦ c * w) |c| (leftTrace u (meshNode a b N j.1))
            (rightTrace u (meshNode a b N j.1)) *
            rightTrace u (meshNode a b N j.1) := fun j ↦ by
    rw [dgCellSpatialForm_eq_cellPoly hab hu.2 hu.2 j]
    let P := cellPoly hu.2 j
    let F : ℝ → ℝ := fun x ↦ c / 2 * P.eval x ^ 2
    have hderiv : ∀ x ∈ Set.uIcc (meshNode a b N j.1) (meshNode a b N (j.1 + 1)),
        HasDerivAt F (c * P.eval x * P.derivative.eval x) x := fun x _ ↦ by
      have hp : HasDerivAt (fun y ↦ P.eval y ^ 2) (2 * P.eval x * P.derivative.eval x) x :=
        HasDerivAt.pow (P.hasDerivAt x) 2 |>.congr_deriv (by ring)
      exact (hp.const_mul (c / 2)).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun x ↦ c * P.eval x * P.derivative.eval x) volume
        (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) :=
      ((continuous_const.mul P.continuous).mul P.derivative.continuous).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hftc, leftTrace_meshNode_succ_eq_cellPoly hab hu.2 j,
      rightTrace_meshNode_eq_cellPoly hab hu.2 j]
    dsimp only [F, P]
    ring
  simp_rw [hcell]
  let ψ : ℕ → ℝ := fun k ↦
    c / 2 * (leftTrace u (meshNode a b N k)) ^ 2 -
      laxFriedrichsFlux (fun w ↦ c * w) |c| (leftTrace u (meshNode a b N k))
        (rightTrace u (meshNode a b N k)) * leftTrace u (meshNode a b N k)
  have hdecomp : ∀ j : Fin N,
      (c / 2 * (leftTrace u (meshNode a b N (j.1 + 1)) ^ 2 -
          rightTrace u (meshNode a b N j.1) ^ 2)) -
        laxFriedrichsFlux (fun w ↦ c * w) |c| (leftTrace u (meshNode a b N (j.1 + 1)))
          (rightTrace u (meshNode a b N (j.1 + 1))) *
          leftTrace u (meshNode a b N (j.1 + 1)) +
        laxFriedrichsFlux (fun w ↦ c * w) |c| (leftTrace u (meshNode a b N j.1))
          (rightTrace u (meshNode a b N j.1)) *
          rightTrace u (meshNode a b N j.1) =
      (ψ (j.1 + 1) - ψ j.1) +
        -(|c| / 2) *
          (rightTrace u (meshNode a b N j.1) - leftTrace u (meshNode a b N j.1)) ^ 2 := by
    intro j
    dsimp only [ψ, laxFriedrichsFlux]
    ring
  simp_rw [hdecomp, Finset.sum_add_distrib]
  have htel : (∑ j : Fin N, (ψ (j.1 + 1) - ψ j.1)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ψ (k + 1) - ψ k) N, Finset.sum_range_sub ψ N]
    have heq : ψ N = ψ 0 := by
      dsimp only [ψ]
      rw [meshNode_zero, meshNode_self a b hN,
        leftTrace_periodicDGSpace_endpoints hu, rightTrace_periodicDGSpace_endpoints hu]
    linarith
  rw [htel, zero_add, ← Finset.mul_sum]

/-- Nonpositivity of the linear advection semi-discrete DG energy inner product. -/
theorem sum_dgCellSpatialForm_linear_self_nonpos {c a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    {u : ℝ → ℝ} (hu : u ∈ periodicDGSpace a b N p) :
    (∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N u u j) ≤ 0 := by
  rw [sum_dgCellSpatialForm_linear_self hab hN hu]
  have hsum : 0 ≤ ∑ j : Fin N, (rightTrace u (meshNode a b N j.1) -
      leftTrace u (meshNode a b N j.1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (abs_nonneg c) (by norm_num)))
    hsum

/-! ### 2. TVD RK3, Classical RK4, and Superconvergence Time-Step Scaling -/

section TimeDiscretization

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- First intermediate stage $u^{(1)} = u^n + \Delta t\,\mathcal{L}_h(t_n, u^n)$ of the 3-stage
TVD/SSP Runge–Kutta scheme. -/
def tvdRK3Stage1 (L : ℝ → E → E) (tₙ dt : ℝ) (uₙ : E) : E :=
  uₙ + dt • L tₙ uₙ

/-- Definitional unfolding of `tvdRK3Stage1`. -/
lemma tvdRK3Stage1_def (L : ℝ → E → E) (tₙ dt : ℝ) (uₙ : E) :
    tvdRK3Stage1 L tₙ dt uₙ = uₙ + dt • L tₙ uₙ := rfl

/-- Second intermediate stage
$u^{(2)} = \frac{3}{4} u^n + \frac{1}{4}(u^{(1)} + \Delta t\,\mathcal{L}_h(t_n + \Delta t,
u^{(1)}))$ of the 3-stage TVD/SSP Runge–Kutta scheme. -/
def tvdRK3Stage2 (L : ℝ → E → E) (tₙ dt : ℝ) (uₙ : E) : E :=
  (3 / 4 : ℝ) • uₙ + (1 / 4 : ℝ) • (tvdRK3Stage1 L tₙ dt uₙ +
    dt • L (tₙ + dt) (tvdRK3Stage1 L tₙ dt uₙ))

/-- Definitional unfolding of `tvdRK3Stage2`. -/
lemma tvdRK3Stage2_def (L : ℝ → E → E) (tₙ dt : ℝ) (uₙ : E) :
    tvdRK3Stage2 L tₙ dt uₙ = (3 / 4 : ℝ) • uₙ + (1 / 4 : ℝ) • (tvdRK3Stage1 L tₙ dt uₙ +
      dt • L (tₙ + dt) (tvdRK3Stage1 L tₙ dt uₙ)) := rfl

/-- Final output
$u^{n+1} = \frac{1}{3} u^n + \frac{2}{3}(u^{(2)} + \Delta t\,\mathcal{L}_h(t_n +
\frac{1}{2}\Delta t, u^{(2)}))$ of the 3-stage TVD/SSP Runge–Kutta scheme. -/
def tvdRK3Step (L : ℝ → E → E) (tₙ dt : ℝ) (uₙ : E) : E :=
  (1 / 3 : ℝ) • uₙ + (2 / 3 : ℝ) • (tvdRK3Stage2 L tₙ dt uₙ +
    dt • L (tₙ + (1 / 2 : ℝ) * dt) (tvdRK3Stage2 L tₙ dt uₙ))

/-- Definitional unfolding of `tvdRK3Step`. -/
lemma tvdRK3Step_def (L : ℝ → E → E) (tₙ dt : ℝ) (uₙ : E) :
    tvdRK3Step L tₙ dt uₙ = (1 / 3 : ℝ) • uₙ + (2 / 3 : ℝ) • (tvdRK3Stage2 L tₙ dt uₙ +
      dt • L (tₙ + (1 / 2 : ℝ) * dt) (tvdRK3Stage2 L tₙ dt uₙ)) := rfl

/-- Exact equivalence between `tvdRK3Step` and `shuOsherRK3Tableau.explicitStepNonauto`. -/
theorem tvdRK3Step_eq_shuOsherRK3Tableau (L : ℝ → E → E) (tₙ dt : ℝ) (uₙ : E) :
    tvdRK3Step L tₙ dt uₙ = shuOsherRK3Tableau.explicitStepNonauto L tₙ dt uₙ := by
  have hs0 : shuOsherRK3Tableau.explicitStagesNonauto L tₙ dt uₙ 0 = uₙ :=
    shuOsherRK3Tableau.explicitStagesNonauto_zero L tₙ dt uₙ
  have hs1 : shuOsherRK3Tableau.explicitStagesNonauto L tₙ dt uₙ 1 = tvdRK3Stage1 L tₙ dt uₙ := by
    rw [ButcherTableau.explicitStagesNonauto_apply, Fin.sum_univ_three]
    have hlt10 : ((0 : Fin 3) : ℕ) < ((1 : Fin 3) : ℕ) := by decide
    have hlt11 : ¬ ((1 : Fin 3) : ℕ) < ((1 : Fin 3) : ℕ) := by decide
    have hlt12 : ¬ ((2 : Fin 3) : ℕ) < ((1 : Fin 3) : ℕ) := by decide
    simp only [hlt10, hlt11, hlt12, ↓reduceIte, hs0, shuOsherRK3Tableau_nodes_zero, mul_zero,
      add_zero, shuOsherRK3Tableau_matrix_one_zero, one_smul]
    simp [tvdRK3Stage1]
  have hs2 : shuOsherRK3Tableau.explicitStagesNonauto L tₙ dt uₙ 2 = tvdRK3Stage2 L tₙ dt uₙ := by
    rw [ButcherTableau.explicitStagesNonauto_apply, Fin.sum_univ_three]
    have hlt20 : ((0 : Fin 3) : ℕ) < ((2 : Fin 3) : ℕ) := by decide
    have hlt21 : ((1 : Fin 3) : ℕ) < ((2 : Fin 3) : ℕ) := by decide
    have hlt22 : ¬ ((2 : Fin 3) : ℕ) < ((2 : Fin 3) : ℕ) := by decide
    simp only [hlt20, hlt21, hlt22, ↓reduceIte]
    rw [hs0, hs1, shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_nodes_zero, shuOsherRK3Tableau_nodes_one, mul_zero, add_zero, mul_one,
      tvdRK3Stage2_def, tvdRK3Stage1_def]
    simp only [add_zero, smul_add, smul_smul]
    module
  rw [ButcherTableau.explicitStepNonauto_eq_add_smul, Fin.sum_univ_three, hs0, hs1, hs2]
  simp only [Fin.isValue, shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_nodes_zero,
    mul_zero, add_zero, shuOsherRK3Tableau_weights_one, shuOsherRK3Tableau_nodes_one, mul_one,
    shuOsherRK3Tableau_weights_two, shuOsherRK3Tableau_nodes_two]
  rw [tvdRK3Step_def, tvdRK3Stage2_def, tvdRK3Stage1_def]
  rw [show tₙ + dt * (1 / 2 : ℝ) = tₙ + (1 / 2 : ℝ) * dt by ring]
  simp only [smul_add, smul_smul]
  module

/-- Autonomous specialization: `tvdRK3Step` coincides with the 3-stage Gottlieb–Shu–Osher SSP
output `shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt uₙ 3`. -/
theorem tvdRK3Step_const_eq_shuOsherStages (L : E → E) (tₙ dt : ℝ) (uₙ : E) :
    tvdRK3Step (fun _ ↦ L) tₙ dt uₙ =
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt uₙ 3 := by
  rw [tvdRK3Step_eq_shuOsherRK3Tableau, ButcherTableau.explicitStepNonauto_const,
    shuOsherStages_three_eq_stageOut, ButcherTableau.explicitStep_apply]
  congr 1
  exact (shuOsherRK3Tableau.eq_explicitStages_of_isStageSolution shuOsherRK3Tableau_isExplicit
    (shuOsherRK3Tableau_isStageSolution L dt uₙ)).symm

/-- Autonomous strong stability preservation for `tvdRK3Step` via `shuOsherRK3_strong_stability`. -/
theorem tvdRK3Step_strong_stability_const {J : E → ℝ} {L : E → E} {τ_FE dt : ℝ} (tₙ : ℝ) (uₙ : E)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : E, J (forwardEulerStep L τ u) ≤ J u)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ τ_FE) :
    J (tvdRK3Step (fun _ ↦ L) tₙ dt uₙ) ≤ J uₙ := by
  rw [tvdRK3Step_const_eq_shuOsherStages]
  exact (shuOsherRK3_strong_stability uₙ hJ hFE hdt_nonneg hdt_le).2

/-- Direct non-autonomous strong stability preservation for `tvdRK3Step`: if every frozen-time
forward Euler step `u + dt • L s u` preserves a convex functional `J`, then
`J (tvdRK3Step L tₙ dt uₙ) ≤ J uₙ`. -/
theorem tvdRK3Step_strong_stability_nonauto {J : E → ℝ} {L : ℝ → E → E} (tₙ dt : ℝ) (uₙ : E)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ s : ℝ, ∀ u : E, J (u + dt • L s u) ≤ J u) :
    J (tvdRK3Step L tₙ dt uₙ) ≤ J uₙ := by
  let u1 := tvdRK3Stage1 L tₙ dt uₙ
  let u2 := tvdRK3Stage2 L tₙ dt uₙ
  have hu1 : J u1 ≤ J uₙ := hFE tₙ uₙ
  have hu2 : J u2 ≤ J uₙ := by
    rw [show u2 = (3 / 4 : ℝ) • uₙ + (1 / 4 : ℝ) • (u1 + dt • L (tₙ + dt) u1) from rfl]
    have hconv := hJ.2 (Set.mem_univ uₙ) (Set.mem_univ (u1 + dt • L (tₙ + dt) u1))
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    have hle : J (u1 + dt • L (tₙ + dt) u1) ≤ J uₙ := (hFE (tₙ + dt) u1).trans hu1
    calc
      J ((3 / 4 : ℝ) • uₙ + (1 / 4 : ℝ) • (u1 + dt • L (tₙ + dt) u1))
          ≤ (3 / 4 : ℝ) • J uₙ + (1 / 4 : ℝ) • J (u1 + dt • L (tₙ + dt) u1) := hconv
      _ = (3 / 4 : ℝ) * J uₙ + (1 / 4 : ℝ) * J (u1 + dt • L (tₙ + dt) u1) := rfl
      _ ≤ (3 / 4 : ℝ) * J uₙ + (1 / 4 : ℝ) * J uₙ := by linarith
      _ = J uₙ := by ring
  rw [tvdRK3Step_def]
  have hconv := hJ.2 (Set.mem_univ uₙ) (Set.mem_univ (u2 + dt • L (tₙ + 1 / 2 * dt) u2))
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  have hle : J (u2 + dt • L (tₙ + 1 / 2 * dt) u2) ≤ J uₙ := (hFE (tₙ + 1 / 2 * dt) u2).trans hu2
  calc
    J ((1 / 3 : ℝ) • uₙ + (2 / 3 : ℝ) • (u2 + dt • L (tₙ + 1 / 2 * dt) u2))
        ≤ (1 / 3 : ℝ) • J uₙ + (2 / 3 : ℝ) • J (u2 + dt • L (tₙ + 1 / 2 * dt) u2) := hconv
    _ = (1 / 3 : ℝ) * J uₙ + (2 / 3 : ℝ) * J (u2 + dt • L (tₙ + 1 / 2 * dt) u2) := rfl
    _ ≤ (1 / 3 : ℝ) * J uₙ + (2 / 3 : ℝ) * J uₙ := by linarith
    _ = J uₙ := by ring

/-- Third-order accuracy conditions (`IsOrderThree`) of the TVD RK3 Butcher tableau. -/
theorem tvdRK3_isOrderThree : shuOsherRK3Tableau.IsOrderThree :=
  shuOsherRK3Tableau_isOrderThree

/-- Classical explicit 4-stage, 4th-order Runge–Kutta Butcher tableau matching `rk4Step`. -/
def classicRK4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1

/-- `classicRK4Tableau.explicitStepNonauto` coincides exactly with `rk4Step` on any real module
`E`. -/
theorem rk4Step_eq_classicRK4Tableau (L : ℝ → E → E) (tₙ dt : ℝ) (uₙ : E) :
    rk4Step L dt tₙ uₙ = classicRK4Tableau.explicitStepNonauto L tₙ dt uₙ := by
  have hs0 : classicRK4Tableau.explicitStagesNonauto L tₙ dt uₙ 0 = uₙ :=
    classicRK4Tableau.explicitStagesNonauto_zero L tₙ dt uₙ
  have hs1 : classicRK4Tableau.explicitStagesNonauto L tₙ dt uₙ 1 =
      uₙ + (dt / 2) • rk4Stage1 L tₙ uₙ := by
    rw [ButcherTableau.explicitStagesNonauto_apply, Fin.sum_univ_four]
    have hlt10 : ((0 : Fin 4) : ℕ) < ((1 : Fin 4) : ℕ) := by decide
    have hlt11 : ¬ ((1 : Fin 4) : ℕ) < ((1 : Fin 4) : ℕ) := by decide
    have hlt12 : ¬ ((2 : Fin 4) : ℕ) < ((1 : Fin 4) : ℕ) := by decide
    have hlt13 : ¬ ((3 : Fin 4) : ℕ) < ((1 : Fin 4) : ℕ) := by decide
    simp only [Fin.isValue, hlt10, hlt11, hlt12, hlt13, ↓reduceIte]
    have hm10 : classicRK4Tableau.matrix 1 0 = 1 / 2 := rfl
    have hn0 : classicRK4Tableau.nodes 0 = 0 := rfl
    rw [hm10, hn0, hs0, mul_zero, add_zero, rk4Stage1_apply]
    simp only [add_zero, smul_smul]
    rw [show dt * (1 / 2 : ℝ) = dt / 2 by ring]
  have hs2 : classicRK4Tableau.explicitStagesNonauto L tₙ dt uₙ 2 =
      uₙ + (dt / 2) • rk4Stage2 L dt tₙ uₙ := by
    rw [ButcherTableau.explicitStagesNonauto_apply, Fin.sum_univ_four]
    have hlt20 : ((0 : Fin 4) : ℕ) < ((2 : Fin 4) : ℕ) := by decide
    have hlt21 : ((1 : Fin 4) : ℕ) < ((2 : Fin 4) : ℕ) := by decide
    have hlt22 : ¬ ((2 : Fin 4) : ℕ) < ((2 : Fin 4) : ℕ) := by decide
    have hlt23 : ¬ ((3 : Fin 4) : ℕ) < ((2 : Fin 4) : ℕ) := by decide
    simp only [Fin.isValue, hlt20, hlt21, hlt22, hlt23, ↓reduceIte]
    have hm20 : classicRK4Tableau.matrix 2 0 = 0 := rfl
    have hm21 : classicRK4Tableau.matrix 2 1 = 1 / 2 := rfl
    have hn1 : classicRK4Tableau.nodes 1 = 1 / 2 := rfl
    rw [hm20, hm21, hn1, hs1, zero_smul, zero_add, add_zero, rk4Stage2_apply,
      show tₙ + dt * (1 / 2) = tₙ + dt / 2 by ring, add_zero, smul_smul,
      show dt * (1 / 2 : ℝ) = dt / 2 by ring]
  have hs3 : classicRK4Tableau.explicitStagesNonauto L tₙ dt uₙ 3 =
      uₙ + dt • rk4Stage3 L dt tₙ uₙ := by
    rw [ButcherTableau.explicitStagesNonauto_apply, Fin.sum_univ_four]
    have hlt30 : ((0 : Fin 4) : ℕ) < ((3 : Fin 4) : ℕ) := by decide
    have hlt31 : ((1 : Fin 4) : ℕ) < ((3 : Fin 4) : ℕ) := by decide
    have hlt32 : ((2 : Fin 4) : ℕ) < ((3 : Fin 4) : ℕ) := by decide
    have hlt33 : ¬ ((3 : Fin 4) : ℕ) < ((3 : Fin 4) : ℕ) := by decide
    simp only [Fin.isValue, hlt30, hlt31, hlt32, hlt33, ↓reduceIte]
    have hm30 : classicRK4Tableau.matrix 3 0 = 0 := rfl
    have hm31 : classicRK4Tableau.matrix 3 1 = 0 := rfl
    have hm32 : classicRK4Tableau.matrix 3 2 = 1 := rfl
    have hn2 : classicRK4Tableau.nodes 2 = 1 / 2 := rfl
    rw [hm30, hm31, hm32, hn2, hs2, zero_smul, zero_smul, zero_add, zero_add, add_zero,
      rk4Stage3_apply, show tₙ + dt * (1 / 2) = tₙ + dt / 2 by ring, one_smul]
  rw [ButcherTableau.explicitStepNonauto_eq_add_smul, Fin.sum_univ_four, hs0, hs1, hs2, hs3]
  have hw0 : classicRK4Tableau.weights 0 = 1 / 6 := rfl
  have hw1 : classicRK4Tableau.weights 1 = 1 / 3 := rfl
  have hw2 : classicRK4Tableau.weights 2 = 1 / 3 := rfl
  have hw3 : classicRK4Tableau.weights 3 = 1 / 6 := rfl
  have hn0 : classicRK4Tableau.nodes 0 = 0 := rfl
  have hn1 : classicRK4Tableau.nodes 1 = 1 / 2 := rfl
  have hn2 : classicRK4Tableau.nodes 2 = 1 / 2 := rfl
  have hn3 : classicRK4Tableau.nodes 3 = 1 := rfl
  rw [hw0, hw1, hw2, hw3, hn0, hn1, hn2, hn3, rk4Step_eq_add_div_six_smul,
    rk4Stage4_apply, rk4Stage3_apply, rk4Stage2_apply, rk4Stage1_apply]
  have h12 : tₙ + dt * (1 / 2) = tₙ + dt / 2 := by ring
  rw [mul_zero, add_zero, mul_one, h12]
  module

end TimeDiscretization

/-- Effective time-step constraint
$\Delta t = \min\{\Delta t_{\mathrm{stable}}, \Delta t_{\mathrm{acc}}\}$ balancing stability and
temporal accuracy. -/
def effectiveTimeStep (dtStable dtAcc : ℝ) : ℝ :=
  min dtStable dtAcc

/-- Definitional unfolding of `effectiveTimeStep`. -/
lemma effectiveTimeStep_def (dtStable dtAcc : ℝ) :
    effectiveTimeStep dtStable dtAcc = min dtStable dtAcc := rfl

/-- Superconvergence-matched time step $\Delta t_{\mathrm{acc}} = C\,\Delta x^{(2p+1)/3}$
required for third-order TVD RK3 to match degree-$p$ post-processed spatial accuracy
$\mathcal{O}(\Delta x^{2p+1})$. -/
def rk3MatchedTimeStep (C dx : ℝ) (p : ℕ) : ℝ :=
  C * dx ^ (((2 * p + 1 : ℕ) : ℝ) / 3)

/-- Definitional unfolding of `rk3MatchedTimeStep`. -/
lemma rk3MatchedTimeStep_def (C dx : ℝ) (p : ℕ) :
    rk3MatchedTimeStep C dx p = C * dx ^ (((2 * p + 1 : ℕ) : ℝ) / 3) := rfl

/-- Exact scaling relation $(\Delta t_{\mathrm{acc}})^3 = C^3 \Delta x^{2p+1}$ for
$0 \le \Delta x$. -/
theorem rk3MatchedTimeStep_pow_three {C dx : ℝ} (hdx : 0 ≤ dx) (p : ℕ) :
    (rk3MatchedTimeStep C dx p) ^ (3 : ℕ) = C ^ 3 * dx ^ (2 * p + 1) := by
  rw [rk3MatchedTimeStep_def, mul_pow, ← Real.rpow_natCast (dx ^ (((2 * p + 1 : ℕ) : ℝ) / 3)) 3,
    ← Real.rpow_mul hdx]
  have hexp : ((2 * p + 1 : ℕ) : ℝ) / 3 * (3 : ℕ) = ((2 * p + 1 : ℕ) : ℝ) := by
    norm_num
  rw [hexp, Real.rpow_natCast]

/-- Special case $p = 4$: $\Delta t_{\mathrm{acc}} = C\,\Delta x^3$. -/
theorem rk3MatchedTimeStep_degree_four (C dx : ℝ) :
    rk3MatchedTimeStep C dx 4 = C * dx ^ (3 : ℕ) := by
  rw [rk3MatchedTimeStep_def]
  have hexp : (((2 * 4 + 1 : ℕ) : ℝ) / 3) = (3 : ℕ) := by norm_num
  rw [hexp, Real.rpow_natCast]

/-- For degree $p \ge 2$ and positive constants $C, \mathrm{cfl} > 0$, there exists a threshold
$\Delta x_0 > 0$ such that for all $0 < \Delta x < \Delta x_0$,
$\Delta t_{\mathrm{acc}} = C\,\Delta x^{(2p+1)/3} < \mathrm{cfl}\,\Delta x$ (so accuracy strictly
dominates the linear CFL condition and `effectiveTimeStep` selects `rk3MatchedTimeStep`). -/
theorem exists_rk3MatchedTimeStep_lt_cfl {C cfl : ℝ} (hC : 0 < C) (hcfl : 0 < cfl)
    {p : ℕ} (hp : 2 ≤ p) :
    ∃ dx₀ : ℝ, 0 < dx₀ ∧ ∀ dx : ℝ, 0 < dx → dx < dx₀ →
      rk3MatchedTimeStep C dx p < cfl * dx ∧
        effectiveTimeStep (cfl * dx) (rk3MatchedTimeStep C dx p) =
          rk3MatchedTimeStep C dx p := by
  have hexp_pos : (0 : ℝ) < ((2 * p + 1 : ℕ) : ℝ) / 3 - 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    push_cast
    linarith
  let r : ℝ := ((2 * p + 1 : ℕ) : ℝ) / 3 - 1
  let dx₀ : ℝ := (cfl / C) ^ r⁻¹
  have hdx₀ : 0 < dx₀ := Real.rpow_pos_of_pos (div_pos hcfl hC) r⁻¹
  refine ⟨dx₀, hdx₀, fun dx hdx_pos hdx_lt ↦ ?_⟩
  have hrpow : dx ^ r < cfl / C := by
    have hlt := Real.rpow_lt_rpow hdx_pos.le hdx_lt hexp_pos
    have hsimp : dx₀ ^ r = cfl / C := by
      dsimp only [dx₀]
      rw [← Real.rpow_mul (div_pos hcfl hC).le, inv_mul_cancel₀ hexp_pos.ne', Real.rpow_one]
    exact hlt.trans_eq hsimp
  have hacc_lt : rk3MatchedTimeStep C dx p < cfl * dx := by
    rw [rk3MatchedTimeStep_def]
    have hsplit : dx ^ (((2 * p + 1 : ℕ) : ℝ) / 3) = dx ^ r * dx := by
      calc
        dx ^ (((2 * p + 1 : ℕ) : ℝ) / 3) = dx ^ (r + 1) := by
          congr 1; dsimp only [r]; ring
        _ = dx ^ r * dx ^ (1 : ℝ) := Real.rpow_add hdx_pos _ _
        _ = dx ^ r * dx := by rw [Real.rpow_one]
    rw [hsplit]
    calc
      C * (dx ^ r * dx) = (C * dx ^ r) * dx := by ring
      _ < (C * (cfl / C)) * dx := by gcongr
      _ = cfl * dx := by rw [mul_div_cancel₀ _ hC.ne']
  exact ⟨hacc_lt, min_eq_right hacc_lt.le⟩

end Papers.arxiv_2312_09592
