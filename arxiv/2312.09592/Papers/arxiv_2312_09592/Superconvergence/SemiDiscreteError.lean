module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v1), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_09592.BSplineKernel
public import Papers.arxiv_2312_09592.DiscontinuousGalerkin.Spaces
public import Papers.arxiv_2312_09592.DiscontinuousGalerkin.SpatialRK
public import Papers.arxiv_2312_09592.Superconvergence.Projection
public import Papers.arxiv_2312_09592.Superconvergence.GaussRadau

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Semi-Discrete Linear Advection $O(h^{p+1})$ $L^2$ Error Estimate

This module formalizes and proves unconditionally under standard Lean axioms the exact cellwise
consistency of `dgCellSpatialForm`, explicit modal representation and parametric time
differentiation of Gauss–Radau projections, and the semi-discrete $O(h^{p+1})$ $L^2([a, b])$
error bound (`linearAdvection_dg_l2_error_le`) for periodic linear advection DG solutions
supporting Section 3 of Xiaozhou Li, *Efficient Time Discretization for Exploring Spatial
Superconvergence of Discontinuous Galerkin Methods* (`arXiv:2312.09592v1`).

## Main declarations

- `cell_integral_timeDeriv_eq_dgCellSpatialForm`, `hasDerivAt_cell_integral_shift`,
  `cellPoly_dgGaussRadauProj_eq_explicit`, `dgGaussRadauConst`, `dgAdvectionErrorConst`,
  `linearAdvection_dg_l2_error_le`.

## Source correspondence

- `TimeDG_PP2023.tex` (`arXiv:2312.09592v1`, Section 2
  `\label{eq:weak-s}`, Section 3 `\label{thm:pp}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial Filter Set
open scoped Topology ContDiff Function Interval

namespace Papers.arxiv_2312_09592

/-! ### 5. Parametric Modal Differentiation and Semi-Discrete $O(h^{p+1})$ $L^2$ Error -/

private lemma dgCellLegendrePoly_integral_mul_eq_zero_of_degree_lt {a b : ℝ} (hab : a < b)
    {N p : ℕ} (hN : 0 < N) (j : Fin N) {Q : ℝ[X]} (hQ : Q.degree < (p : WithBot ℕ)) :
    (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (dgCellLegendrePoly a b N j p).eval x * Q.eval x) = 0 := by
  rcases p with _ | m
  · have hQ0 : Q = 0 := by
      rcases eq_or_ne Q 0 with rfl | hne
      · rfl
      · exfalso
        rw [Polynomial.degree_eq_natDegree hne] at hQ
        exact not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le _)) hQ
    simp [hQ0]
  · have hQ_deg : Q ∈ Polynomial.degreeLE ℝ m := by
      rw [Polynomial.mem_degreeLE]
      rcases eq_or_ne Q 0 with rfl | hne
      · simp
      · rw [Polynomial.degree_eq_natDegree hne] at hQ ⊢
        exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hQ))
    obtain ⟨α, hQ_exp, _⟩ := poly_legendre_cell_expansion hab hN hQ_deg j
    have hfn : (fun x ↦ (dgCellLegendrePoly a b N j (m + 1)).eval x * Q.eval x) =
        fun x ↦ ∑ k : Fin (m + 1), α k * ((dgCellLegendrePoly a b N j (m + 1)).eval x *
          (dgCellLegendrePoly a b N j k.1).eval x) := by
      ext x; conv_lhs => rw [hQ_exp]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfn, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      let idx_p := finProdFinEquiv (j, (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)))
      let idx_k := finProdFinEquiv (j, (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : Fin (m + 2)))
      have hp_mem := dgModalBasisFun_mem_periodicDGSpace hab hN idx_p
      have hk_mem := dgModalBasisFun_mem_periodicDGSpace hab hN idx_k
      have h0 := integral_dgModalBasisFun_mul hab hN idx_p idx_k
      have hne : idx_p ≠ idx_k := fun heq ↦ by
        have h2 := congrArg (fun z ↦ (finProdFinEquiv.symm z).2.1) heq
        simp only [idx_p, idx_k, finProdFinEquiv.symm_apply_apply] at h2; omega
      simp only [hne, ↓reduceIte] at h0
      rw [intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN hp_mem.2 hk_mem.2,
        Finset.sum_eq_single j] at h0
      · have hcp1 := cellPoly_dgModalBasisFun hab hN idx_p j
        have hcp2 := cellPoly_dgModalBasisFun hab hN idx_k j
        simp only [idx_p, idx_k, finProdFinEquiv.symm_apply_apply, ↓reduceIte] at hcp1 hcp2
        rw [hcp1, hcp2] at h0
        rw [h0, mul_zero]
      · intro i _ hij
        have hcp1 := cellPoly_dgModalBasisFun hab hN idx_p i
        simp only [idx_p, finProdFinEquiv.symm_apply_apply, hij, ↓reduceIte] at hcp1
        rw [hcp1]; simp
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro k _
      exact (continuous_const.mul ((dgCellLegendrePoly a b N j (m + 1)).continuous.mul
        (dgCellLegendrePoly a b N j k.1).continuous)).intervalIntegrable _ _

private def polyAntideriv (P : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ P.support, Polynomial.C (P.coeff i / ((i : ℝ) + 1)) * Polynomial.X ^ (i + 1)

private lemma polyAntideriv_derivative (P : ℝ[X]) : (polyAntideriv P).derivative = P := by
  rw [polyAntideriv, Polynomial.derivative_sum]
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  have hnz : (i : ℝ) + 1 ≠ 0 := by positivity
  simp only [← mul_assoc, ← Polynomial.C_mul]
  congr 2
  push_cast; field_simp [hnz]

private lemma polyAntideriv_natDegree_le {P : ℝ[X]} {m : ℕ} (hP : P ∈ Polynomial.degreeLE ℝ m) :
    polyAntideriv P ∈ Polynomial.degreeLE ℝ (m + 1) := by
  rw [Polynomial.mem_degreeLE] at hP ⊢
  have hnd : P.natDegree ≤ m := Polynomial.natDegree_le_of_degree_le hP
  rw [polyAntideriv]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ ?_)
  have hi_le : i ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp _ hi
  have hdeg : (Polynomial.C (P.coeff i / ((i : ℝ) + 1)) * Polynomial.X ^ (i + 1)).degree ≤
      ((i + 1 : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_mul_le _ _).trans ?_
    have h1 : (Polynomial.C (P.coeff i / ((i : ℝ) + 1))).degree ≤ 0 := Polynomial.degree_C_le
    have h2 : (Polynomial.X ^ (i + 1) : ℝ[X]).degree ≤ ((i + 1 : ℕ) : WithBot ℕ) :=
      Polynomial.degree_X_pow_le _
    exact (add_le_add h1 h2).trans (by simp)
  have hle_m : i + 1 ≤ m + 1 := Nat.succ_le_succ (hi_le.trans hnd)
  exact hdeg.trans (WithBot.coe_le_coe.mpr hle_m)

lemma deriv_comp_add_right_eq (f : ℝ → ℝ) (d x : ℝ) :
    deriv (fun y ↦ f (y + d)) x = deriv f (x + d) := by
  by_cases hf : DifferentiableAt ℝ f (x + d)
  · simpa [Function.comp_def] using
      (hf.hasDerivAt.comp x ((hasDerivAt_id x).add_const d)).deriv
  · have hnf : ¬ DifferentiableAt ℝ (fun y ↦ f (y + d)) x :=
      mt differentiableAt_comp_add_const.mp hf
    rw [deriv_zero_of_not_differentiableAt hnf, deriv_zero_of_not_differentiableAt hf]

lemma iteratedDeriv_comp_add_right_eq :
    ∀ (m : ℕ) (f : ℝ → ℝ) (d x : ℝ),
      iteratedDeriv m (fun y ↦ f (y + d)) x = iteratedDeriv m f (x + d)
  | 0, _, _, _ => rfl
  | m + 1, f, d, x => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hfun : deriv (fun y ↦ f (y + d)) = fun y ↦ deriv f (y + d) :=
      funext fun y ↦ deriv_comp_add_right_eq f d y
    rw [hfun, iteratedDeriv_comp_add_right_eq m (deriv f) d x]

private lemma iteratedDeriv_comp_sub_right_eq (m : ℕ) (f : ℝ → ℝ) (d x : ℝ) :
    iteratedDeriv m (fun y ↦ f (y - d)) x = iteratedDeriv m f (x - d) := by
  simpa [sub_eq_add_neg] using iteratedDeriv_comp_add_right_eq m f (-d) x

lemma periodic_iteratedDeriv (m : ℕ) {f : ℝ → ℝ} {L : ℝ} (hf : Function.Periodic f L) :
    Function.Periodic (iteratedDeriv m f) L := fun x ↦ by
  rw [← iteratedDeriv_comp_add_right_eq m f L x, show (fun y ↦ f (y + L)) = f from funext hf]

lemma iteratedDeriv_const_mul_eq :
    ∀ (m : ℕ) (r : ℝ) (f : ℝ → ℝ) (x : ℝ),
      iteratedDeriv m (fun y ↦ r * f y) x = r * iteratedDeriv m f x
  | 0, _, _, _ => rfl
  | m + 1, r, f, x => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hfun : deriv (fun y ↦ r * f y) = fun y ↦ r * deriv f y :=
      funext fun y ↦ deriv_const_mul_field r
    rw [hfun, iteratedDeriv_const_mul_eq m r (deriv f) x]

lemma intervalIntegral_periodic_shift_eq {a b : ℝ} {g : ℝ → ℝ}
    (hg_per : Function.Periodic g (b - a)) (d : ℝ) :
    (∫ x in a..b, g (x + d)) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_comp_add_right g d]
  have h1 := hg_per.intervalIntegral_add_eq (a + d) a
  have hb : a + d + (b - a) = b + d := by ring
  have ha : a + (b - a) = b := by ring
  rwa [hb, ha] at h1

/-- Exact cellwise consistency of `dgCellSpatialForm` for any continuously differentiable function
$w$: on cell $I_j$, $\int_{x_j}^{x_{j+1}} (-c w'(x)) v(x)\,dx =
\mathrm{dgCellSpatialForm}(c\cdot\mathrm{id}, |c|, a, b, N, w, v, j)$ for all
$v \in \mathrm{dgSpace}\ a\ b\ N\ p$. -/
theorem cell_integral_timeDeriv_eq_dgCellSpatialForm {c a b : ℝ} (hab : a < b) {N p : ℕ}
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) {v : ℝ → ℝ} (hv : v ∈ dgSpace a b N p) (j : Fin N) :
    (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (-c * deriv w x) * v x) =
      dgCellSpatialForm (fun z ↦ c * z) |c| a b N w v j := by
  let P := cellPoly hv j
  have hw_diff : Differentiable ℝ w := hw.differentiable one_ne_zero
  have hdw_cont : Continuous (deriv w) := by
    have hw1 : ContDiff ℝ ((0 : ℕ) + 1) w := by simpa using hw
    exact (contDiff_succ_iff_deriv (n := 0)).mp hw1 |>.2.2.continuous
  have h1 := intervalIntegral_eq_eval_cellPoly hab hv j (fun x y ↦ (-c * deriv w x) * y)
  have h2 := intervalIntegral_deriv_eq_cellPoly hab hv j (fun x y ↦ c * w x * y)
  rw [h1, dgCellSpatialForm_def, h2,
    leftTrace_of_continuousAt hw.continuous.continuousAt,
    rightTrace_of_continuousAt hw.continuous.continuousAt,
    leftTrace_of_continuousAt hw.continuous.continuousAt,
    rightTrace_of_continuousAt hw.continuous.continuousAt,
    laxFriedrichsFlux_self, laxFriedrichsFlux_self,
    leftTrace_meshNode_succ_eq_cellPoly hab hv j,
    rightTrace_meshNode_eq_cellPoly hab hv j]
  let F : ℝ → ℝ := fun x ↦ c * w x * P.eval x
  have hF_deriv : ∀ x ∈ Set.uIcc (meshNode a b N j.1) (meshNode a b N (j.1 + 1)),
      HasDerivAt F (c * deriv w x * P.eval x + c * w x * P.derivative.eval x) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun y ↦ c * w y) (c * deriv w x) x := (hw_diff x).hasDerivAt.const_mul c
    exact hd1.mul (P.hasDerivAt x)
  have hi1 : IntervalIntegrable (fun x ↦ c * deriv w x * P.eval x) volume
      (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) :=
    ((continuous_const.mul hdw_cont).mul P.continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ c * w x * P.derivative.eval x) volume
      (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) :=
    ((continuous_const.mul hw.continuous).mul P.derivative.continuous).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  have hneg : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (-c * deriv w x) * P.eval x) =
      -∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        c * deriv w x * P.eval x := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext x; ring
  rw [hneg]; dsimp only [F, P] at hftc ⊢; linarith

lemma hasDerivAt_cell_integral_shift {w P : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (hP : Continuous P)
    (α β x₀ x₁ t₀ : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in x₀..x₁, w (x + α * s + β) * P x)
      (∫ x in x₀..x₁, (α * deriv w (x + α * t₀ + β)) * P x) t₀ := by
  have hw_diff : Differentiable ℝ w := hw.differentiable one_ne_zero
  have hdw_cont : Continuous (deriv w) := by
    have hw1 : ContDiff ℝ ((0 : ℕ) + 1) w := by simpa using hw
    exact (contDiff_succ_iff_deriv (n := 0)).mp hw1 |>.2.2.continuous
  let s_nbhd : Set ℝ := Set.Icc (t₀ - 1) (t₀ + 1)
  have hs_mem : s_nbhd ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  let F : ℝ → ℝ → ℝ := fun s x ↦ w (x + α * s + β) * P x
  let F' : ℝ → ℝ → ℝ := fun s x ↦ (α * deriv w (x + α * s + β)) * P x
  have hF'_cont : Continuous (fun q : ℝ × ℝ ↦ ‖F' q.1 q.2‖) := by
    dsimp only [F']; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_uIcc (a := x₀) (b := x₁))).bddAbove_image
    hF'_cont.continuousOn
  let B : ℝ := max M 0
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := x₀) (b := x₁) (bound := fun _ ↦ B) (F := F) (F' := F')
    hs_mem ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · refine Eventually.of_forall fun s ↦ ?_
    have hc : Continuous (F s) := by dsimp only [F]; fun_prop
    exact hc.aestronglyMeasurable.restrict
  · have hc : Continuous (F t₀) := by dsimp only [F]; fun_prop
    exact hc.intervalIntegrable _ _
  · have hc : Continuous (F' t₀) := by dsimp only [F']; fun_prop
    exact hc.aestronglyMeasurable.restrict
  · refine ae_of_all _ fun x hx s hs ↦ ?_
    exact (hM ⟨(s, x), ⟨hs, Set.uIoc_subset_uIcc hx⟩, rfl⟩).trans (le_max_left M 0)
  · refine ae_of_all _ fun x _ s _ ↦ ?_
    have hlin : HasDerivAt (fun r ↦ x + α * r + β) α s := by
      have hm : HasDerivAt (fun r ↦ α * r) α s := by simpa using (hasDerivAt_id s).const_mul α
      simpa using (hm.const_add x).add_const β
    have hcomp := (hw_diff (x + α * s + β)).hasDerivAt.comp s hlin
    simpa [F, F', Function.comp_def, mul_comm] using hcomp.mul_const (P x)

private def cellRadauExplicitPoly {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) (c : ℝ) (w : ℝ → ℝ) (j : Fin N) : ℝ[X] :=
  let P₀ : ℝ[X] := cellPoly (dgL2Proj hab hN p w).2.2 j
  let α : ℝ := if 0 ≤ c then
      (w (meshNode a b N (j.1 + 1)) - P₀.eval (meshNode a b N (j.1 + 1))) /
        Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N)
    else
      (w (meshNode a b N j.1) - P₀.eval (meshNode a b N j.1)) /
        ((-1 : ℝ) ^ p * Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N))
  P₀ + Polynomial.C α * dgCellLegendrePoly a b N j p

private lemma cellPoly_dgGaussRadauProj_eq_explicit {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) (c : ℝ) {w : ℝ → ℝ} (hw : Continuous w) (j : Fin N) :
    cellPoly (dgGaussRadauProj hab hN p c hw).2.2 j =
      cellRadauExplicitPoly hab hN p c w j := by
  let Q_exp := cellRadauExplicitPoly hab hN p c w j
  let P₀ : ℝ[X] := cellPoly (dgL2Proj hab hN p w).2.2 j
  let L_p : ℝ[X] := dgCellLegendrePoly a b N j p
  have hP₀ : P₀ ∈ Polynomial.degreeLE ℝ p := cellPoly_mem_degreeLE _ j
  have hL_deg : L_p ∈ Polynomial.degreeLE ℝ p := by
    let idx := finProdFinEquiv (j, (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)))
    have hcp := cellPoly_dgModalBasisFun hab hN idx j
    simp only [idx, finProdFinEquiv.symm_apply_apply, ↓reduceIte] at hcp
    have hmem := cellPoly_mem_degreeLE (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j
    dsimp only [L_p]; rw [← hcp]; exact hmem
  have hQ_exp_deg : Q_exp ∈ Polynomial.degreeLE ℝ p :=
    Submodule.add_mem _ hP₀
      (by simpa [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ _ hL_deg)
  have hs_pos : 0 < Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N) :=
    Real.sqrt_pos.mpr (by have := meshWidth_pos hab hN; positivity)
  have hL_orth : ∀ R ∈ Polynomial.degreeLE ℝ p,
      (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        L_p.eval x * R.derivative.eval x) = 0 := fun R hR ↦ by
    rcases p with _ | m
    · have hR0 : R.derivative = 0 :=
        Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp hR) ▸ Polynomial.derivative_C
      simp [hR0]
    · have hRd_lt : R.derivative.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
        have hRdeg := Polynomial.mem_degreeLE.mp hR
        rcases eq_or_ne R 0 with rfl | _
        · simp
        · have hnd : R.natDegree ≤ m + 1 := Polynomial.natDegree_le_of_degree_le hRdeg
          have hnd_d : R.derivative.natDegree ≤ m := by
            have hd := Polynomial.natDegree_derivative_le (p := R); omega
          exact (Polynomial.degree_le_natDegree).trans_lt
            (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnd_d))
      exact dgCellLegendrePoly_integral_mul_eq_zero_of_degree_lt hab hN j hRd_lt
  let Q := cellPoly (dgGaussRadauProj hab hN p c hw).2.2 j
  have hQ_deg : Q ∈ Polynomial.degreeLE ℝ p := cellPoly_mem_degreeLE _ j
  have hQ_spec := (exists_cellRadauPoly hab hN p c hw j).choose_spec
  rw [← cellPoly_dgGaussRadauProj hab hN p c hw j] at hQ_spec
  let D : ℝ[X] := Q - Q_exp
  have hD_deg : D ∈ Polynomial.degreeLE ℝ p := Submodule.sub_mem _ hQ_deg hQ_exp_deg
  have hD_orth : ∀ R ∈ Polynomial.degreeLE ℝ p,
      (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        D.eval x * R.derivative.eval x) = 0 := fun R hR ↦ by
    have hRd_deg : R.derivative ∈ Polynomial.degreeLE ℝ p := by
      rw [Polynomial.mem_degreeLE] at hR ⊢; exact Polynomial.degree_derivative_le.trans hR
    have hexp_orth : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        (w x - Q_exp.eval x) * R.derivative.eval x) = 0 := by
      let α_val : ℝ := if 0 ≤ c then
          (w (meshNode a b N (j.1 + 1)) - P₀.eval (meshNode a b N (j.1 + 1))) /
            Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N)
        else
          (w (meshNode a b N j.1) - P₀.eval (meshNode a b N j.1)) /
            ((-1 : ℝ) ^ p * Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N))
      have hQ_exp_eq : Q_exp = P₀ + Polynomial.C α_val * L_p := rfl
      rw [hQ_exp_eq]
      have hfn : (fun x ↦ (w x - (P₀ + Polynomial.C α_val * L_p).eval x) *
            R.derivative.eval x) =
          fun x ↦ (w x - P₀.eval x) * R.derivative.eval x -
            α_val * (L_p.eval x * R.derivative.eval x) := by
        ext x; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
      have hi1 : IntervalIntegrable (fun x ↦ (w x - P₀.eval x) * R.derivative.eval x) volume
          (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) :=
        ((hw.sub P₀.continuous).mul R.derivative.continuous).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x ↦ α_val * (L_p.eval x * R.derivative.eval x)) volume
          (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) :=
        (continuous_const.mul (L_p.continuous.mul R.derivative.continuous)).intervalIntegrable _ _
      rw [hfn, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        hL_orth R hR, mul_zero, sub_zero,
        ← intervalIntegral_eq_eval_cellPoly hab (dgL2Proj hab hN p w).2.2 j
          (fun x y ↦ (w x - y) * R.derivative.eval x)]
      exact cell_integral_sub_dgL2Proj_mul_poly_eq_zero hab hN p
        (hw.intervalIntegrable a b) j hRd_deg
    have hsub_fn : (fun x ↦ D.eval x * R.derivative.eval x) =
        fun x ↦ (w x - Q_exp.eval x) * R.derivative.eval x -
          (w x - Q.eval x) * R.derivative.eval x := by
      ext x; dsimp only [D]; rw [Polynomial.eval_sub]; ring
    have hiA : IntervalIntegrable (fun x ↦ (w x - Q_exp.eval x) * R.derivative.eval x) volume
        (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) :=
      ((hw.sub Q_exp.continuous).mul R.derivative.continuous).intervalIntegrable _ _
    have hiB : IntervalIntegrable (fun x ↦ (w x - Q.eval x) * R.derivative.eval x) volume
        (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) :=
      ((hw.sub Q.continuous).mul R.derivative.continuous).intervalIntegrable _ _
    rw [hsub_fn, intervalIntegral.integral_sub hiA hiB, hexp_orth, hQ_spec.2.1 R hR, sub_self]
  have hD_end : (0 ≤ c → D.eval (meshNode a b N (j.1 + 1)) = 0) ∧
      (c < 0 → D.eval (meshNode a b N j.1) = 0) := by
    constructor
    · intro hc
      rw [Polynomial.eval_sub, hQ_spec.2.2.1 hc]
      dsimp only [Q_exp, cellRadauExplicitPoly]
      simp only [hc, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        eval_dgCellLegendrePoly_succ hab hN j p, div_mul_cancel₀ _ hs_pos.ne']
      ring
    · intro hc
      have hne : (-1 : ℝ) ^ p * Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N) ≠ 0 :=
        mul_ne_zero (pow_ne_zero p (by norm_num)) hs_pos.ne'
      have hnc : ¬ 0 ≤ c := not_le.mpr hc
      rw [Polynomial.eval_sub, hQ_spec.2.2.2.1 hc]
      dsimp only [Q_exp, cellRadauExplicitPoly]
      simp only [hnc, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        eval_dgCellLegendrePoly_self a b N j p, div_mul_cancel₀ _ hne]
      ring
  obtain ⟨γ, hD_exp, hsum_γ⟩ := poly_legendre_cell_expansion hab hN hD_deg j
  have hγ_lt : ∀ k : Fin (p + 1), k.1 < p → γ k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    let L_k := dgCellLegendrePoly a b N j k.1
    have hLk_deg : L_k ∈ Polynomial.degreeLE ℝ m := by
      let idx := finProdFinEquiv (j, (⟨k.1, hk⟩ : Fin (m + 1)))
      have hcp := cellPoly_dgModalBasisFun hab hN idx j
      simp only [idx, finProdFinEquiv.symm_apply_apply, ↓reduceIte] at hcp
      have hm_k := cellPoly_mem_degreeLE (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j
      dsimp only [L_k]; rw [← hcp]; exact hm_k
    let R := polyAntideriv L_k
    have h0 := hD_orth R (polyAntideriv_natDegree_le hLk_deg)
    rw [polyAntideriv_derivative] at h0
    have hfn : (fun x ↦ D.eval x * L_k.eval x) = fun x ↦ ∑ l : Fin (m + 2),
        γ l * ((dgCellLegendrePoly a b N j l.1).eval x * L_k.eval x) := by
      ext x; conv_lhs => rw [hD_exp]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hfn, intervalIntegral.integral_finsetSum] at h0
    · rw [Finset.sum_eq_single k] at h0
      · rw [intervalIntegral.integral_const_mul] at h0
        let idx_k := finProdFinEquiv (j, k)
        have hk_m := dgModalBasisFun_mem_periodicDGSpace hab hN idx_k
        have hid := integral_dgModalBasisFun_mul hab hN idx_k idx_k
        simp only [↓reduceIte] at hid
        rw [intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN hk_m.2 hk_m.2,
          Finset.sum_eq_single j] at hid
        · have hcp := cellPoly_dgModalBasisFun hab hN idx_k j
          simp only [idx_k, finProdFinEquiv.symm_apply_apply, ↓reduceIte] at hcp
          rw [hcp] at hid; rw [hid, mul_one] at h0; exact h0
        · intro i _ hij
          have hcp := cellPoly_dgModalBasisFun hab hN idx_k i
          simp only [idx_k, finProdFinEquiv.symm_apply_apply, hij, ↓reduceIte] at hcp
          rw [hcp]; simp
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro l _ hlk
        rw [intervalIntegral.integral_const_mul]
        let idx_l := finProdFinEquiv (j, l)
        let idx_k := finProdFinEquiv (j, k)
        have hl_m := dgModalBasisFun_mem_periodicDGSpace hab hN idx_l
        have hk_m := dgModalBasisFun_mem_periodicDGSpace hab hN idx_k
        have hne : idx_l ≠ idx_k := fun heq ↦
          hlk (Prod.ext_iff.mp (finProdFinEquiv.injective heq)).2
        have hid := integral_dgModalBasisFun_mul hab hN idx_l idx_k
        simp only [hne, ↓reduceIte] at hid
        rw [intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN hl_m.2 hk_m.2,
          Finset.sum_eq_single j] at hid
        · have hcp1 := cellPoly_dgModalBasisFun hab hN idx_l j
          have hcp2 := cellPoly_dgModalBasisFun hab hN idx_k j
          simp only [idx_l, idx_k, finProdFinEquiv.symm_apply_apply, ↓reduceIte] at hcp1 hcp2
          rw [hcp1, hcp2] at hid; rw [hid, mul_zero]
        · intro i _ hij
          have hcp1 := cellPoly_dgModalBasisFun hab hN idx_l i
          simp only [idx_l, finProdFinEquiv.symm_apply_apply, hij, ↓reduceIte] at hcp1
          rw [hcp1]; simp
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro hk_m; exact absurd (Finset.mem_univ k) hk_m
    · intro l _
      exact (continuous_const.mul ((dgCellLegendrePoly a b N j l.1).continuous.mul
        L_k.continuous)).intervalIntegrable _ _
  let k_top : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  have hD_top : D = Polynomial.C (γ k_top) * dgCellLegendrePoly a b N j p := by
    rw [hD_exp, Finset.sum_eq_single k_top]
    · intro k _ hkne
      have hlt : k.1 < p := lt_of_le_of_ne (Nat.le_of_lt_succ k.2)
        (fun heq ↦ hkne (Fin.ext heq))
      rw [hγ_lt k hlt, Polynomial.C_0, zero_mul]
    · intro hk_m; exact absurd (Finset.mem_univ k_top) hk_m
  have hγ_top : γ k_top = 0 := by
    rcases le_or_gt 0 c with hc | hc
    · have hev := hD_end.1 hc
      rw [hD_top, Polynomial.eval_mul, Polynomial.eval_C,
        eval_dgCellLegendrePoly_succ hab hN j p] at hev
      exact (mul_eq_zero.mp hev).resolve_right hs_pos.ne'
    · have hev := hD_end.2 hc
      rw [hD_top, Polynomial.eval_mul, Polynomial.eval_C,
        eval_dgCellLegendrePoly_self a b N j p] at hev
      exact (mul_eq_zero.mp hev).resolve_right
        (mul_ne_zero (pow_ne_zero p (by norm_num)) hs_pos.ne')
  rw [hγ_top, Polynomial.C_0, zero_mul] at hD_top
  exact sub_eq_zero.mp hD_top

private lemma cellPoly_dgL2Proj_eval_eq_sum {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) {w : ℝ → ℝ} (hw : Continuous w) (j : Fin N) (x₀ : ℝ) :
    (cellPoly (dgL2Proj hab hN p w).2.2 j).eval x₀ =
      ∑ m : Fin (p + 1),
        (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
          w x * (dgCellLegendrePoly a b N j m.1).eval x) *
        (dgCellLegendrePoly a b N j m.1).eval x₀ := by
  let P₀ := cellPoly (dgL2Proj hab hN p w).2.2 j
  have hP₀ : P₀ ∈ Polynomial.degreeLE ℝ p := cellPoly_mem_degreeLE _ j
  obtain ⟨β, hβ_exp, _⟩ := poly_legendre_cell_expansion hab hN hP₀ j
  have hβ_eq : ∀ m : Fin (p + 1), β m =
      ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        w x * (dgCellLegendrePoly a b N j m.1).eval x := fun m ↦ by
    let idx_m := finProdFinEquiv (j, m)
    have hm_deg : dgCellLegendrePoly a b N j m.1 ∈ Polynomial.degreeLE ℝ p := by
      have hcp := cellPoly_dgModalBasisFun hab hN idx_m j
      simp only [idx_m, finProdFinEquiv.symm_apply_apply, ↓reduceIte] at hcp
      rw [← hcp]
      exact cellPoly_mem_degreeLE (dgModalBasisFun_mem_periodicDGSpace hab hN idx_m).2 j
    have horth := cell_integral_sub_dgL2Proj_mul_poly_eq_zero hab hN p
      (hw.intervalIntegrable a b) j hm_deg
    have hcongr := intervalIntegral_eq_eval_cellPoly hab (dgL2Proj hab hN p w).2.2 j
      (fun x y ↦ (w x - y) * (dgCellLegendrePoly a b N j m.1).eval x)
    rw [hcongr] at horth
    have hsub : (fun x ↦ (w x - P₀.eval x) * (dgCellLegendrePoly a b N j m.1).eval x) =
        fun x ↦ w x * (dgCellLegendrePoly a b N j m.1).eval x -
          P₀.eval x * (dgCellLegendrePoly a b N j m.1).eval x := by ext x; ring
    have hi1 : IntervalIntegrable (fun x ↦ w x * (dgCellLegendrePoly a b N j m.1).eval x) volume
        (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) :=
      (hw.mul (dgCellLegendrePoly a b N j m.1).continuous).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ P₀.eval x * (dgCellLegendrePoly a b N j m.1).eval x)
        volume (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) :=
      (P₀.continuous.mul (dgCellLegendrePoly a b N j m.1).continuous).intervalIntegrable _ _
    rw [hsub, intervalIntegral.integral_sub hi1 hi2] at horth
    have hP_int : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        P₀.eval x * (dgCellLegendrePoly a b N j m.1).eval x) = β m := by
      have hfn : (fun x ↦ P₀.eval x * (dgCellLegendrePoly a b N j m.1).eval x) =
          fun x ↦ ∑ l : Fin (p + 1), β l *
            ((dgCellLegendrePoly a b N j l.1).eval x *
              (dgCellLegendrePoly a b N j m.1).eval x) := by
        ext x; conv_lhs => rw [hβ_exp]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hfn, intervalIntegral.integral_finsetSum]
      · rw [Finset.sum_eq_single m]
        · rw [intervalIntegral.integral_const_mul]
          have hm_mem := dgModalBasisFun_mem_periodicDGSpace hab hN idx_m
          have hid := integral_dgModalBasisFun_mul hab hN idx_m idx_m
          simp only [↓reduceIte] at hid
          rw [intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN hm_mem.2 hm_mem.2,
            Finset.sum_eq_single j] at hid
          · have hcp := cellPoly_dgModalBasisFun hab hN idx_m j
            simp only [idx_m, finProdFinEquiv.symm_apply_apply, ↓reduceIte] at hcp
            rw [hcp] at hid; rw [hid, mul_one]
          · intro i _ hij
            have hcp := cellPoly_dgModalBasisFun hab hN idx_m i
            simp only [idx_m, finProdFinEquiv.symm_apply_apply, hij, ↓reduceIte] at hcp
            rw [hcp]; simp
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro l _ hlm
          rw [intervalIntegral.integral_const_mul]
          let idx_l := finProdFinEquiv (j, l)
          have hl_mem := dgModalBasisFun_mem_periodicDGSpace hab hN idx_l
          have hm_mem := dgModalBasisFun_mem_periodicDGSpace hab hN idx_m
          have hne : idx_l ≠ idx_m := fun heq ↦
            hlm (Prod.ext_iff.mp (finProdFinEquiv.injective heq)).2
          have hid := integral_dgModalBasisFun_mul hab hN idx_l idx_m
          simp only [hne, ↓reduceIte] at hid
          rw [intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN hl_mem.2 hm_mem.2,
            Finset.sum_eq_single j] at hid
          · have hcp1 := cellPoly_dgModalBasisFun hab hN idx_l j
            have hcp2 := cellPoly_dgModalBasisFun hab hN idx_m j
            simp only [idx_l, idx_m, finProdFinEquiv.symm_apply_apply, ↓reduceIte] at hcp1 hcp2
            rw [hcp1, hcp2] at hid; rw [hid, mul_zero]
          · intro i _ hij
            have hcp1 := cellPoly_dgModalBasisFun hab hN idx_l i
            simp only [idx_l, finProdFinEquiv.symm_apply_apply, hij, ↓reduceIte] at hcp1
            rw [hcp1]; simp
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro hm_f; exact absurd (Finset.mem_univ m) hm_f
      · intro l _
        exact (continuous_const.mul ((dgCellLegendrePoly a b N j l.1).continuous.mul
          (dgCellLegendrePoly a b N j m.1).continuous)).intervalIntegrable _ _
    linarith
  conv_lhs => rw [show cellPoly (dgL2Proj hab hN p w).2.2 j = P₀ from rfl, hβ_exp]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hβ_eq]

private lemma modal_dgGaussRadauProj_coord_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) (c : ℝ) {w : ℝ → ℝ} (hw : Continuous w) (idx : Fin (N * (p + 1))) :
    ((dgModalEquiv hab hN p).symm (dgGaussRadauProj hab hN p c hw)) idx =
      let jk := finProdFinEquiv.symm idx
      (∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
        w x * (dgCellLegendrePoly a b N jk.1 jk.2.1).eval x) +
      if jk.2.1 = p then
        if 0 ≤ c then
          (w (meshNode a b N (jk.1.1 + 1)) -
              (cellPoly (dgL2Proj hab hN p w).2.2 jk.1).eval (meshNode a b N (jk.1.1 + 1))) /
            Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N)
        else
          (w (meshNode a b N jk.1.1) -
              (cellPoly (dgL2Proj hab hN p w).2.2 jk.1).eval (meshNode a b N jk.1.1)) /
            ((-1 : ℝ) ^ p * Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N))
      else 0 := by
  let jk := finProdFinEquiv.symm idx
  have hmem_gr := (dgGaussRadauProj hab hN p c hw).2
  have hmem_idx := dgModalBasisFun_mem_periodicDGSpace hab hN idx
  change ∫ x in a..b, (dgGaussRadauProj hab hN p c hw : ℝ → ℝ) x *
    dgModalBasisFun a b N p hN idx x = _
  rw [intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN hmem_gr.2 hmem_idx.2,
    Finset.sum_eq_single jk.1]
  · have hcp_idx := cellPoly_dgModalBasisFun hab hN idx jk.1
    simp only [jk, ↓reduceIte] at hcp_idx
    rw [hcp_idx, cellPoly_dgGaussRadauProj_eq_explicit hab hN p c hw jk.1]
    dsimp only [cellRadauExplicitPoly]
    let P₀ := cellPoly (dgL2Proj hab hN p w).2.2 jk.1
    let L_p := dgCellLegendrePoly a b N jk.1 p
    let L_k := dgCellLegendrePoly a b N jk.1 jk.2.1
    let α_val : ℝ := if 0 ≤ c then
        (w (meshNode a b N (jk.1.1 + 1)) - P₀.eval (meshNode a b N (jk.1.1 + 1))) /
          Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N)
      else
        (w (meshNode a b N jk.1.1) - P₀.eval (meshNode a b N jk.1.1)) /
          ((-1 : ℝ) ^ p * Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N))
    have hfn : (fun x ↦ (P₀ + Polynomial.C α_val * L_p).eval x * L_k.eval x) =
        fun x ↦ P₀.eval x * L_k.eval x + α_val * (L_p.eval x * L_k.eval x) := by
      ext x; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
    have hi1 : IntervalIntegrable (fun x ↦ P₀.eval x * L_k.eval x) volume
        (meshNode a b N jk.1.1) (meshNode a b N (jk.1.1 + 1)) :=
      (P₀.continuous.mul L_k.continuous).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ α_val * (L_p.eval x * L_k.eval x)) volume
        (meshNode a b N jk.1.1) (meshNode a b N (jk.1.1 + 1)) :=
      (continuous_const.mul (L_p.continuous.mul L_k.continuous)).intervalIntegrable _ _
    rw [hfn, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
    have hP₀_int : (∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
        P₀.eval x * L_k.eval x) =
        ∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)), w x * L_k.eval x := by
      have hk_deg : L_k ∈ Polynomial.degreeLE ℝ p := by
        dsimp only [L_k]; rw [← hcp_idx]; exact cellPoly_mem_degreeLE hmem_idx.2 jk.1
      have horth := cell_integral_sub_dgL2Proj_mul_poly_eq_zero hab hN p
        (hw.intervalIntegrable a b) jk.1 hk_deg
      rw [intervalIntegral_eq_eval_cellPoly hab (dgL2Proj hab hN p w).2.2 jk.1
        (fun x y ↦ (w x - y) * L_k.eval x)] at horth
      have hsub : (fun x ↦ (w x - P₀.eval x) * L_k.eval x) =
          fun x ↦ w x * L_k.eval x - P₀.eval x * L_k.eval x := by ext x; ring
      have hiw : IntervalIntegrable (fun x ↦ w x * L_k.eval x) volume
          (meshNode a b N jk.1.1) (meshNode a b N (jk.1.1 + 1)) :=
        (hw.mul L_k.continuous).intervalIntegrable _ _
      rw [hsub, intervalIntegral.integral_sub hiw hi1] at horth
      linarith
    have hLp_Lk : (∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
        L_p.eval x * L_k.eval x) = if jk.2.1 = p then 1 else 0 := by
      let idx_p := finProdFinEquiv (jk.1, (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)))
      have hm_p := dgModalBasisFun_mem_periodicDGSpace hab hN idx_p
      have hid := integral_dgModalBasisFun_mul hab hN idx_p idx
      rw [intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN hm_p.2 hmem_idx.2,
        Finset.sum_eq_single jk.1] at hid
      · have hcp_p := cellPoly_dgModalBasisFun hab hN idx_p jk.1
        simp only [idx_p, jk, finProdFinEquiv.symm_apply_apply, ↓reduceIte] at hcp_p
        rw [hcp_p, hcp_idx] at hid
        have hiff : idx_p = idx ↔ jk.2.1 = p := by
          constructor
          · intro heq
            have h2 := congrArg (fun z ↦ (finProdFinEquiv.symm z).2.1) heq
            simpa [idx_p, jk] using h2.symm
          · intro heq
            apply finProdFinEquiv.symm.injective
            ext
            · simp [idx_p, jk]
            · simpa [idx_p, jk] using heq.symm
        change (∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
            (dgCellLegendrePoly a b N jk.1 p).eval x *
              (dgCellLegendrePoly a b N jk.1 jk.2.1).eval x) =
          if idx_p = idx then 1 else 0 at hid
        rw [hid]
        by_cases h1 : idx_p = idx
        · have h2 : jk.2.1 = p := hiff.mp h1
          simp [h1, h2]
        · have h2 : jk.2.1 ≠ p := fun h ↦ h1 (hiff.mpr h)
          simp [h1, h2]
      · intro i _ hij
        have hcp_i := cellPoly_dgModalBasisFun hab hN idx i
        simp only [jk, hij, ↓reduceIte] at hcp_i
        rw [hcp_i]; simp
      · intro hj; exact absurd (Finset.mem_univ jk.1) hj
    rw [hP₀_int, hLp_Lk]
    by_cases hkp : jk.2.1 = p
    · simp only [hkp, ↓reduceIte, mul_one]
      have hkp' : (finProdFinEquiv.symm idx).2.1 = p := hkp
      rcases le_or_gt 0 c with hc | hc
      · simp only [hc, ↓reduceIte]
        dsimp only [jk, L_k, P₀, α_val]
        simp only [hc, hkp', ↓reduceIte]
      · simp only [not_le.mpr hc, ↓reduceIte]
        dsimp only [jk, L_k, P₀, α_val]
        simp only [not_le.mpr hc, hkp', ↓reduceIte]
    · simp only [hkp, ↓reduceIte, mul_zero, add_zero]
      have hkp' : (finProdFinEquiv.symm idx).2.1 ≠ p := hkp
      dsimp only [jk, L_k]
      simp only [hkp', ↓reduceIte, add_zero]
  · intro i _ hij
    have hcp_i := cellPoly_dgModalBasisFun hab hN idx i
    simp only [jk, hij, ↓reduceIte] at hcp_i
    rw [hcp_i]; simp
  · intro hj; exact absurd (Finset.mem_univ jk.1) hj

private lemma hasDerivAt_modal_dgGaussRadauProj_linearAdvectionSol {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 0 < N) (p : ℕ) (c : ℝ) {u₀ : ℝ → ℝ} (hu₀ : ContDiff ℝ ((p + 2 : ℕ)) u₀)
    (t : ℝ) :
    have hu_cont : ∀ s : ℝ, Continuous (fun x ↦ linearAdvectionSol c u₀ x s) :=
      fun _ ↦ hu₀.continuous.comp (continuous_id.sub continuous_const)
    have hut_cont : Continuous (fun x ↦ -c * deriv u₀ (x - c * t)) := by
      have h1 : ContDiff ℝ ((0 : ℕ) + 1) u₀ :=
        hu₀.of_le (by exact_mod_cast (show 1 ≤ p + 2 by omega))
      exact continuous_const.mul
        (((contDiff_succ_iff_deriv (n := 0)).mp h1).2.2.continuous.comp
          (continuous_id.sub continuous_const))
    HasDerivAt
      (fun s ↦ (dgModalEquiv hab hN p).symm (dgGaussRadauProj hab hN p c (hu_cont s)))
      ((dgModalEquiv hab hN p).symm (dgGaussRadauProj hab hN p c hut_cont)) t := by
  intro hu_cont hut_cont
  have hu1 : ContDiff ℝ 1 u₀ := hu₀.of_le (by exact_mod_cast (show 1 ≤ p + 2 by omega))
  have hu_diff : Differentiable ℝ u₀ := hu1.differentiable one_ne_zero
  refine hasDerivAt_euclidean_of_coord fun idx ↦ ?_
  let jk := finProdFinEquiv.symm idx
  have hcoord : (fun s ↦
      ((dgModalEquiv hab hN p).symm (dgGaussRadauProj hab hN p c (hu_cont s))) idx) =
      fun s ↦
        (∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
          linearAdvectionSol c u₀ x s * (dgCellLegendrePoly a b N jk.1 jk.2.1).eval x) +
        if jk.2.1 = p then
          if 0 ≤ c then
            (linearAdvectionSol c u₀ (meshNode a b N (jk.1.1 + 1)) s -
              ∑ m : Fin (p + 1),
                (∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
                  linearAdvectionSol c u₀ x s * (dgCellLegendrePoly a b N jk.1 m.1).eval x) *
                (dgCellLegendrePoly a b N jk.1 m.1).eval (meshNode a b N (jk.1.1 + 1))) /
              Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N)
          else
            (linearAdvectionSol c u₀ (meshNode a b N jk.1.1) s -
              ∑ m : Fin (p + 1),
                (∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
                  linearAdvectionSol c u₀ x s * (dgCellLegendrePoly a b N jk.1 m.1).eval x) *
                (dgCellLegendrePoly a b N jk.1 m.1).eval (meshNode a b N jk.1.1)) /
              ((-1 : ℝ) ^ p * Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N))
        else 0 := by
    ext s
    rw [modal_dgGaussRadauProj_coord_eq hab hN p c (hu_cont s) idx]
    simp only [jk, cellPoly_dgL2Proj_eval_eq_sum hab hN p (hu_cont s) jk.1]
  have htarget := modal_dgGaussRadauProj_coord_eq hab hN p c hut_cont idx
  simp only [jk, cellPoly_dgL2Proj_eval_eq_sum hab hN p hut_cont jk.1] at htarget
  rw [hcoord, htarget]
  have hint_deriv : ∀ k : ℕ,
      HasDerivAt
        (fun s ↦ ∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
          linearAdvectionSol c u₀ x s * (dgCellLegendrePoly a b N jk.1 k).eval x)
        (∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
          (-c * deriv u₀ (x - c * t)) * (dgCellLegendrePoly a b N jk.1 k).eval x) t := fun k ↦ by
    have hd := hasDerivAt_cell_integral_shift hu1 (dgCellLegendrePoly a b N jk.1 k).continuous
      (-c) 0 (meshNode a b N jk.1.1) (meshNode a b N (jk.1.1 + 1)) t
    simpa only [linearAdvectionSol_apply, sub_eq_add_neg, neg_mul, add_zero] using hd
  have hpt_deriv : ∀ x₀ : ℝ,
      HasDerivAt (fun s ↦ linearAdvectionSol c u₀ x₀ s) (-c * deriv u₀ (x₀ - c * t)) t :=
    fun x₀ ↦ by
      have hlin : HasDerivAt (fun s ↦ x₀ - c * s) (-c) t := by
        simpa using ((hasDerivAt_id t).const_mul c).const_sub x₀
      exact ((hu_diff (x₀ - c * t)).hasDerivAt.comp t hlin).congr_deriv (by ring)
  change HasDerivAt
    (fun s ↦
      (∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
        linearAdvectionSol c u₀ x s * (dgCellLegendrePoly a b N jk.1 jk.2.1).eval x) +
      if jk.2.1 = p then
        if 0 ≤ c then
          (linearAdvectionSol c u₀ (meshNode a b N (jk.1.1 + 1)) s -
            ∑ m : Fin (p + 1),
              (∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
                linearAdvectionSol c u₀ x s * (dgCellLegendrePoly a b N jk.1 m.1).eval x) *
              (dgCellLegendrePoly a b N jk.1 m.1).eval (meshNode a b N (jk.1.1 + 1))) /
            Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N)
        else
          (linearAdvectionSol c u₀ (meshNode a b N jk.1.1) s -
            ∑ m : Fin (p + 1),
              (∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
                linearAdvectionSol c u₀ x s * (dgCellLegendrePoly a b N jk.1 m.1).eval x) *
              (dgCellLegendrePoly a b N jk.1 m.1).eval (meshNode a b N jk.1.1)) /
            ((-1 : ℝ) ^ p * Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N))
      else 0)
    ((∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
        (-c * deriv u₀ (x - c * t)) * (dgCellLegendrePoly a b N jk.1 jk.2.1).eval x) +
      if jk.2.1 = p then
        if 0 ≤ c then
          ((-c * deriv u₀ (meshNode a b N (jk.1.1 + 1) - c * t)) -
            ∑ m : Fin (p + 1),
              (∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
                (-c * deriv u₀ (x - c * t)) * (dgCellLegendrePoly a b N jk.1 m.1).eval x) *
              (dgCellLegendrePoly a b N jk.1 m.1).eval (meshNode a b N (jk.1.1 + 1))) /
            Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N)
        else
          ((-c * deriv u₀ (meshNode a b N jk.1.1 - c * t)) -
            ∑ m : Fin (p + 1),
              (∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
                (-c * deriv u₀ (x - c * t)) * (dgCellLegendrePoly a b N jk.1 m.1).eval x) *
              (dgCellLegendrePoly a b N jk.1 m.1).eval (meshNode a b N jk.1.1)) /
            ((-1 : ℝ) ^ p * Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N))
      else 0) t
  by_cases hkp : jk.2.1 = p
  · simp only [hkp, ↓reduceIte]
    rcases le_or_gt 0 c with hc | hc
    · simp only [hc, ↓reduceIte]
      refine (hint_deriv p).add (((hpt_deriv _).sub ?_).div_const _)
      exact HasDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦ (hint_deriv m.1).mul_const _
    · have hnc : ¬ 0 ≤ c := not_le.mpr hc
      simp only [hnc, ↓reduceIte]
      refine (hint_deriv p).add (((hpt_deriv _).sub ?_).div_const _)
      exact HasDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦ (hint_deriv m.1).mul_const _
  · simp only [hkp, ↓reduceIte, add_zero]
    exact hint_deriv jk.2.1

/-- Explicit degree-dependent constant $C_{\mathrm{GR}}(p)$ in
`integral_sub_dgGaussRadauProj_sq_le`. -/
def dgGaussRadauConst (p : ℕ) : ℝ :=
  2 + 8 * (1 + 2 * ((p + 1 : ℕ) : ℝ) ^ 2) * (1 + ((p + 1 : ℕ) : ℝ) ^ 2)

lemma dgGaussRadauConst_nonneg (p : ℕ) : 0 ≤ dgGaussRadauConst p := by
  dsimp only [dgGaussRadauConst]; positivity

/-- Explicit degree-dependent constant for the semi-discrete $O(h^{p+1})$ $L^2$ error bound. -/
def dgAdvectionErrorConst (p : ℕ) : ℝ :=
  10 * (1 + dgGaussRadauConst p)

lemma dgAdvectionErrorConst_nonneg (p : ℕ) : 0 ≤ dgAdvectionErrorConst p := by
  have := dgGaussRadauConst_nonneg p
  dsimp only [dgAdvectionErrorConst]; positivity

/-- Semi-discrete $O(h^{p+1})$ $L^2([a, b])$ error bound for linear advection discontinuous
Galerkin solutions on uniform periodic meshes: for $u_0 \in C^{p+2}(\mathbb{R})$ periodic of period
$b - a$ and any solution $u_h$ of `IsSemiDiscreteLinearDGSolution` on $[0, T]$, every $t \in [0, T]$
satisfies
$\int_a^b (u(x, t) - u_h(x, t))^2\,dx \le C_1(p)\, h^{2p+2} \bigl(\int_a^b (u_0^{(p+1)})^2 +
c^2 T^2 \int_a^b (u_0^{(p+2)})^2\bigr)$. -/
theorem linearAdvection_dg_l2_error_le (c : ℝ) {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) {T : ℝ} {u₀ : ℝ → ℝ} (hu₀_per : Function.Periodic u₀ (b - a))
    (hu₀ : ContDiff ℝ ((p + 2 : ℕ)) u₀) {u_h : ℝ → ℝ → ℝ}
    (hsol : IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ x in a..b, (linearAdvectionSol c u₀ x t - u_h x t) ^ 2) ≤
      dgAdvectionErrorConst p * (meshWidth a b N) ^ (2 * p + 2) *
        ((∫ x in a..b, (iteratedDeriv (p + 1) u₀ x) ^ 2) +
          c ^ 2 * T ^ 2 * ∫ x in a..b, (iteratedDeriv (p + 2) u₀ x) ^ 2) := by
  obtain ⟨cm, hcm0, hu_h_eq, hcm_ode⟩ :=
    exists_modal_trajectory_of_isSemiDiscreteLinearDGSolution hsol
  have hu₀_p1 : ContDiff ℝ ((p + 1 : ℕ)) u₀ :=
    hu₀.of_le (by exact_mod_cast (show p + 1 ≤ p + 2 by omega))
  have hu₀_1 : ContDiff ℝ 1 u₀ :=
    hu₀.of_le (by exact_mod_cast (show 1 ≤ p + 2 by omega))
  have hdu₀_p1 : ContDiff ℝ ((p + 1 : ℕ)) (deriv u₀) := by
    have hs : ContDiff ℝ (((p + 1 : ℕ) + 1 : ℕ)) u₀ := hu₀
    exact ((contDiff_succ_iff_deriv (n := p + 1)).mp (by simpa [Nat.cast_add] using hs)).2.2
  let hu_cont : ∀ s : ℝ, Continuous (fun x ↦ linearAdvectionSol c u₀ x s) :=
    fun _ ↦ hu₀.continuous.comp (continuous_id.sub continuous_const)
  let hut_cont : ∀ s : ℝ, Continuous (fun x ↦ -c * deriv u₀ (x - c * s)) :=
    fun _ ↦ continuous_const.mul (hdu₀_p1.continuous.comp (continuous_id.sub continuous_const))
  let π : ℝ → EuclideanSpace ℝ (Fin (N * (p + 1))) :=
    fun s ↦ (dgModalEquiv hab hN p).symm (dgGaussRadauProj hab hN p c (hu_cont s))
  let π_dot : ℝ → EuclideanSpace ℝ (Fin (N * (p + 1))) :=
    fun s ↦ (dgModalEquiv hab hN p).symm (dgGaussRadauProj hab hN p c (hut_cont s))
  let δ : ℝ → EuclideanSpace ℝ (Fin (N * (p + 1))) := fun s ↦ π s - cm s
  have hδ_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt δ (π_dot s - dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (cm s)) s :=
    fun s hs ↦ (hasDerivAt_modal_dgGaussRadauProj_linearAdvectionSol hab hN p c hu₀ s).sub
      (hcm_ode s hs)
  let J₁ : ℝ := ∫ x in a..b, (iteratedDeriv (p + 1) u₀ x) ^ 2
  let J₂ : ℝ := ∫ x in a..b, (iteratedDeriv (p + 2) u₀ x) ^ 2
  have hJ₁_nn : 0 ≤ J₁ := intervalIntegral.integral_nonneg hab.le fun x _ ↦ sq_nonneg _
  have hJ₂_nn : 0 ≤ J₂ := intervalIntegral.integral_nonneg hab.le fun x _ ↦ sq_nonneg _
  let h : ℝ := meshWidth a b N
  have hh : 0 < h := meshWidth_pos hab hN
  let M_η : ℝ := Real.sqrt (dgGaussRadauConst p * h ^ (2 * p + 2) * (c ^ 2 * J₂))
  have hM_η_nn : 0 ≤ M_η := Real.sqrt_nonneg _
  have hηt_sq : ∀ s : ℝ,
      (∫ x in a..b,
        ((-c * deriv u₀ (x - c * s)) -
          (dgGaussRadauProj hab hN p c (hut_cont s) : ℝ → ℝ) x) ^ 2) ≤ M_η ^ 2 := fun s ↦ by
    have hcd_ut : ContDiff ℝ ((p + 1 : ℕ)) (fun x ↦ -c * deriv u₀ (x - c * s)) :=
      contDiff_const.mul (hdu₀_p1.comp (contDiff_id.sub contDiff_const))
    have hgr := integral_sub_dgGaussRadauProj_sq_le hab hN p c hcd_ut
    have hid_eq : (∫ x in a..b, (iteratedDeriv (p + 1) (fun y ↦ -c * deriv u₀ (y - c * s)) x) ^ 2) =
        c ^ 2 * J₂ := by
      have hfn : (fun x ↦ (iteratedDeriv (p + 1) (fun y ↦ -c * deriv u₀ (y - c * s)) x) ^ 2) =
          fun x ↦ c ^ 2 * ((iteratedDeriv (p + 2) u₀ (x + -(c * s))) ^ 2) := by
        ext x
        rw [iteratedDeriv_const_mul_eq, iteratedDeriv_comp_sub_right_eq]
        have hs1 : iteratedDeriv (p + 1) (deriv u₀) (x - c * s) =
            iteratedDeriv (p + 2) u₀ (x - c * s) :=
          (congrFun (iteratedDeriv_succ' (f := u₀) (n := p + 1)) (x - c * s)).symm
        rw [hs1, sub_eq_add_neg]; ring
      rw [hfn, intervalIntegral.integral_const_mul]
      have hper2 : Function.Periodic (fun z ↦ (iteratedDeriv (p + 2) u₀ z) ^ 2) (b - a) :=
        fun z ↦ by dsimp only; rw [periodic_iteratedDeriv (p + 2) hu₀_per z]
      rw [intervalIntegral_periodic_shift_eq hper2 (-(c * s))]
    have hnn : 0 ≤ dgGaussRadauConst p * h ^ (2 * p + 2) * (c ^ 2 * J₂) := by
      have := dgGaussRadauConst_nonneg p; positivity
    dsimp only [M_η]
    rw [Real.sq_sqrt hnn, ← hid_eq]
    dsimp only [dgGaussRadauConst, h]
    exact hgr
  have hinner_le : ∀ s ∈ Set.Icc 0 T,
      inner ℝ (π_dot s - dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (cm s)) (δ s) ≤
        M_η * ‖δ s‖ := fun s hs ↦ by
    let ξ : ℝ → ℝ := (dgModalEquiv hab hN p (δ s) : ℝ → ℝ)
    have hξ_mem : ξ ∈ periodicDGSpace a b N p := (dgModalEquiv hab hN p (δ s)).2
    let pi_u : ℝ → ℝ := (dgGaussRadauProj hab hN p c (hu_cont s) : ℝ → ℝ)
    let pi_ut : ℝ → ℝ := (dgGaussRadauProj hab hN p c (hut_cont s) : ℝ → ℝ)
    let uh_s : ℝ → ℝ := (dgModalEquiv hab hN p (cm s) : ℝ → ℝ)
    have hpi_u_eq : (dgModalEquiv hab hN p (π s) : ℝ → ℝ) = pi_u :=
      congrArg Subtype.val ((dgModalEquiv hab hN p).apply_symm_apply _)
    have hpi_ut_eq : (dgModalEquiv hab hN p (π_dot s) : ℝ → ℝ) = pi_ut :=
      congrArg Subtype.val ((dgModalEquiv hab hN p).apply_symm_apply _)
    have hξ_eq : ξ = pi_u - uh_s := by
      dsimp only [ξ, δ]; rw [map_sub, Submodule.coe_sub, hpi_u_eq]
    rw [inner_sub_left, ← integral_dgModalEquiv_mul hab hN p (π_dot s) (δ s), hpi_ut_eq,
      inner_dgSpatialOp_eq_sum_dgCellSpatialForm (f := fun w ↦ c * w)
        (continuous_const.mul continuous_id) hab hN p]
    change (∫ x in a..b, pi_ut x * ξ x) -
      (∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N uh_s ξ j) ≤ M_η * ‖δ s‖
    have hu_s_c1 : ContDiff ℝ 1 (fun x ↦ linearAdvectionSol c u₀ x s) :=
      hu₀_1.comp (contDiff_id.sub contDiff_const)
    have hderiv_us : ∀ x : ℝ, -c * deriv (fun y ↦ linearAdvectionSol c u₀ y s) x =
        -c * deriv u₀ (x - c * s) := fun x ↦ by
      rw [show (fun y ↦ linearAdvectionSol c u₀ y s) = fun y ↦ u₀ (y + -(c * s)) by
        ext y; simp only [linearAdvectionSol_apply, sub_eq_add_neg], deriv_comp_add_right_eq,
        ← sub_eq_add_neg]
    have hpde_sum : (∫ x in a..b, (-c * deriv u₀ (x - c * s)) * ξ x) =
        ∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N
          (fun x ↦ linearAdvectionSol c u₀ x s) ξ j := by
      have hi_ut : IntervalIntegrable (fun x ↦ (-c * deriv u₀ (x - c * s)) * ξ x) volume a b :=
        intervalIntegrable_mul_dgSpace hab hN ((hut_cont s).intervalIntegrable a b) hξ_mem.2
      rw [intervalIntegral_add_cells a b hN
        (fun j ↦ intervalIntegrable_on_cell_of_ab hab hN hi_ut j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← hderiv_us]
      exact cell_integral_timeDeriv_eq_dgCellSpatialForm hab hu_s_c1 hξ_mem.2 j
    have hform_diff : (∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N
          (fun x ↦ linearAdvectionSol c u₀ x s) ξ j) -
        (∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N uh_s ξ j) =
        ∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N ξ ξ j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdv := intervalIntegrable_deriv_dgSpace_on_cell hab hξ_mem.2 j
      have htr_u := hasMeshNodeTraces_of_continuous (hu_cont s) (a := a) (b := b) (N := N)
      have htr_pi := hasMeshNodeTraces_of_mem_periodicDGSpace hab hN
        (dgGaussRadauProj hab hN p c (hu_cont s)).2
      have htr_uh := hasMeshNodeTraces_of_mem_periodicDGSpace hab hN
        (dgModalEquiv hab hN p (cm s)).2
      have hi_u : IntervalIntegrable (fun x ↦ c * linearAdvectionSol c u₀ x s * deriv ξ x)
          volume (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (hdv.mul_continuousOn (hu_cont s).continuousOn).const_mul c
      have hi_pi : IntervalIntegrable (fun x ↦ c * pi_u x * deriv ξ x)
          volume (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
        simpa [pi_u, mul_assoc, mul_comm, mul_left_comm] using
          (intervalIntegrable_mul_dgSpace_on_cell hab j hdv
            (dgGaussRadauProj hab hN p c (hu_cont s)).2.2).const_mul c
      have hi_uh : IntervalIntegrable (fun x ↦ c * uh_s x * deriv ξ x)
          volume (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
        simpa [uh_s, mul_assoc, mul_comm, mul_left_comm] using
          (intervalIntegrable_mul_dgSpace_on_cell hab j hdv
            (dgModalEquiv hab hN p (cm s)).2.2).const_mul c
      have hsub_eq := dgCellSpatialForm_linear_sub_left j htr_u htr_uh hi_u hi_uh
      have hsplit : (fun x ↦ linearAdvectionSol c u₀ x s) - uh_s =
          (fun x ↦ linearAdvectionSol c u₀ x s - pi_u x) + ξ := by
        ext x; simp [hξ_eq, Pi.sub_apply, Pi.add_apply]
      have hi_eta : IntervalIntegrable
          (fun x ↦ c * (linearAdvectionSol c u₀ x s - pi_u x) * deriv ξ x)
          volume (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
        have hfn : (fun x ↦ c * (linearAdvectionSol c u₀ x s - pi_u x) * deriv ξ x) =
            fun x ↦ c * linearAdvectionSol c u₀ x s * deriv ξ x - c * pi_u x * deriv ξ x := by
          ext x; ring
        rw [hfn]; exact hi_u.sub hi_pi
      have hi_xi : IntervalIntegrable (fun x ↦ c * ξ x * deriv ξ x)
          volume (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (intervalIntegrable_mul_dgSpace_on_cell hab j hdv hξ_mem.2).const_mul c
      have hzero := dgCellSpatialForm_sub_dgGaussRadauProj_eq_zero (c := c) hab hN p (hu_cont s)
        (periodic_linearAdvectionSol hu₀_per s) hξ_mem.2 j
      change dgCellSpatialForm (fun w ↦ c * w) |c| a b N
        (fun x ↦ linearAdvectionSol c u₀ x s - pi_u x) ξ j = 0 at hzero
      have hadd_eq := dgCellSpatialForm_linear_add_left (c := c) (v := ξ) j
        (hasMeshNodeTraces_sub htr_u htr_pi)
        (hasMeshNodeTraces_of_mem_periodicDGSpace hab hN hξ_mem) hi_eta hi_xi
      have hlhs : dgCellSpatialForm (fun w ↦ c * w) |c| a b N
          ((fun x ↦ linearAdvectionSol c u₀ x s) - uh_s) ξ j =
          dgCellSpatialForm (fun w ↦ c * w) |c| a b N
            ((fun x ↦ linearAdvectionSol c u₀ x s - pi_u x) + ξ) ξ j := by
        rw [hsplit]
      have hadd_eta : dgCellSpatialForm (fun w ↦ c * w) |c| a b N
          ((fun x ↦ linearAdvectionSol c u₀ x s - pi_u x) + ξ) ξ j =
          dgCellSpatialForm (fun w ↦ c * w) |c| a b N
            (fun x ↦ linearAdvectionSol c u₀ x s - pi_u x) ξ j +
          dgCellSpatialForm (fun w ↦ c * w) |c| a b N ξ ξ j := hadd_eq
      exact hsub_eq.symm.trans (hlhs.trans (hadd_eta.trans (by rw [hzero, zero_add])))
    have hint_diff : (∫ x in a..b, pi_ut x * ξ x) -
        (∫ x in a..b, (-c * deriv u₀ (x - c * s)) * ξ x) =
        -(∫ x in a..b, ((-c * deriv u₀ (x - c * s)) - pi_ut x) * ξ x) := by
      have hi1 : IntervalIntegrable (fun x ↦ (-c * deriv u₀ (x - c * s)) * ξ x) volume a b :=
        intervalIntegrable_mul_dgSpace hab hN ((hut_cont s).intervalIntegrable a b) hξ_mem.2
      have hi2 : IntervalIntegrable (fun x ↦ pi_ut x * ξ x) volume a b :=
        intervalIntegrable_dgSpace_mul hab hN
          (dgGaussRadauProj hab hN p c (hut_cont s)).2.2 hξ_mem.2
      have hfn : (fun x ↦ ((-c * deriv u₀ (x - c * s)) - pi_ut x) * ξ x) =
          fun x ↦ (-c * deriv u₀ (x - c * s)) * ξ x - pi_ut x * ξ x := by ext x; ring
      rw [hfn, intervalIntegral.integral_sub hi1 hi2]; ring
    have hdiss := sum_dgCellSpatialForm_linear_self_nonpos (c := c) hab hN hξ_mem
    have hcs : |∫ x in a..b, ((-c * deriv u₀ (x - c * s)) - pi_ut x) * ξ x| ≤ M_η * ‖δ s‖ := by
      have hone_dg : (fun _ : ℝ ↦ (1 : ℝ)) ∈ dgSpace a b N 0 := fun _ ↦
        ⟨1, Polynomial.mem_degreeLE.mpr (by simp), fun _ _ ↦ by simp⟩
      have het : IntervalIntegrable (fun x ↦ (-c * deriv u₀ (x - c * s)) - pi_ut x) volume a b := by
        have hpi_int : IntervalIntegrable pi_ut volume a b := by
          simpa [pi_ut] using intervalIntegrable_dgSpace_mul hab hN
            (dgGaussRadauProj hab hN p c (hut_cont s)).2.2 hone_dg
        exact ((hut_cont s).intervalIntegrable a b).sub hpi_int
      have het_sq : IntervalIntegrable
          (fun x ↦ ((-c * deriv u₀ (x - c * s)) - pi_ut x) ^ 2) volume a b := by
        have h1 : IntervalIntegrable (fun x ↦ (-c * deriv u₀ (x - c * s)) ^ 2) volume a b :=
          (((hut_cont s).pow 2).intervalIntegrable a b)
        have h2 : IntervalIntegrable (fun x ↦ (-c * deriv u₀ (x - c * s)) * pi_ut x) volume a b :=
          intervalIntegrable_mul_dgSpace hab hN ((hut_cont s).intervalIntegrable a b)
            (dgGaussRadauProj hab hN p c (hut_cont s)).2.2
        have h3 : IntervalIntegrable (fun x ↦ (pi_ut x) ^ 2) volume a b := by
          have hsq : (fun x ↦ (pi_ut x) ^ 2) = fun x ↦ pi_ut x * pi_ut x := by ext x; ring
          rw [hsq]
          exact intervalIntegrable_dgSpace_mul hab hN
            (dgGaussRadauProj hab hN p c (hut_cont s)).2.2
            (dgGaussRadauProj hab hN p c (hut_cont s)).2.2
        have hfn : (fun x ↦ ((-c * deriv u₀ (x - c * s)) - pi_ut x) ^ 2) =
            fun x ↦ (-c * deriv u₀ (x - c * s)) ^ 2 -
              2 * ((-c * deriv u₀ (x - c * s)) * pi_ut x) + (pi_ut x) ^ 2 := by ext x; ring
        rw [hfn]; exact (h1.sub (h2.const_mul 2)).add h3
      have hξ_sq : IntervalIntegrable (fun x ↦ (ξ x) ^ 2) volume a b := by
        have hsq : (fun x ↦ (ξ x) ^ 2) = fun x ↦ ξ x * ξ x := by ext x; ring
        rw [hsq]; exact intervalIntegrable_dgSpace_mul hab hN hξ_mem.2 hξ_mem.2
      have h1 := abs_intervalIntegral_mul_le_sqrt hab.le
        (intervalIntegrable_mul_dgSpace hab hN het hξ_mem.2) het_sq hξ_sq
      have h2 : Real.sqrt (∫ x in a..b, (ξ x) ^ 2) = ‖δ s‖ := by
        dsimp only [ξ]; rw [integral_dgModalEquiv_sq hab hN p (δ s), Real.sqrt_sq (norm_nonneg _)]
      have h3 : Real.sqrt (∫ x in a..b, ((-c * deriv u₀ (x - c * s)) - pi_ut x) ^ 2) ≤ M_η := by
        rw [← Real.sqrt_sq hM_η_nn]; exact Real.sqrt_le_sqrt (hηt_sq s)
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    have habs_neg := neg_abs_le (∫ x in a..b, ((-c * deriv u₀ (x - c * s)) - pi_ut x) * ξ x)
    linarith [hpde_sum, hform_diff, hint_diff, hdiss, hcs, habs_neg]
  have hδ_bound : ‖δ t‖ ≤ ‖δ 0‖ + M_η * T := by
    have h_eps : ∀ ε : ℝ, 0 < ε → ‖δ t‖ ≤ ‖δ 0‖ + M_η * t + ε := fun ε hε ↦ by
      let f_ε : ℝ → ℝ := fun s ↦ Real.sqrt (‖δ s‖ ^ 2 + ε ^ 2)
      let B_ε : ℝ → ℝ := fun s ↦ f_ε 0 + M_η * s
      have hpos : ∀ s : ℝ, 0 < ‖δ s‖ ^ 2 + ε ^ 2 := fun s ↦ by positivity
      have hf_deriv : ∀ s ∈ Set.Icc 0 T,
          HasDerivAt f_ε
            (inner ℝ (π_dot s - dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (cm s)) (δ s) /
              f_ε s) s := fun s hs ↦ by
        have hnsq : HasDerivAt (fun r ↦ ‖δ r‖ ^ 2 + ε ^ 2)
            (2 * inner ℝ (π_dot s - dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (cm s)) (δ s))
            s := by
          have hinner_d := ((hδ_deriv s hs).inner ℝ (hδ_deriv s hs)).add_const (ε ^ 2)
          have heq : (fun r ↦ inner ℝ (δ r) (δ r) + ε ^ 2) = fun r ↦ ‖δ r‖ ^ 2 + ε ^ 2 := by
            ext r; rw [real_inner_self_eq_norm_sq]
          rw [heq] at hinner_d
          refine hinner_d.congr_deriv ?_
          rw [real_inner_comm (δ s)]; ring
        refine ((Real.hasDerivAt_sqrt (hpos s).ne').comp s hnsq).congr_deriv ?_
        dsimp only [f_ε]
        ring
      have hB_deriv : ∀ s : ℝ, HasDerivAt B_ε M_η s := fun s ↦ by
        have h1 : HasDerivAt (fun r ↦ f_ε 0 + M_η * r) (M_η * 1) s :=
          ((hasDerivAt_id s).const_mul M_η).const_add (f_ε 0)
        simpa [B_ε] using h1
      have hcomp_le : f_ε t ≤ B_ε t := by
        refine image_le_of_deriv_right_le_deriv_boundary
          (fun s hs ↦ (hf_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hf_deriv s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
          (by simp [B_ε])
          (fun s _ ↦ (hB_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hB_deriv s).hasDerivWithinAt)
          (fun s hs ↦ ?_)
          ht
        have hs_icc := Set.Ico_subset_Icc_self hs
        have hfp : 0 < f_ε s := Real.sqrt_pos.mpr (hpos s)
        rw [div_le_iff₀ hfp]
        have hn_le : ‖δ s‖ ≤ f_ε s := by
          rw [← Real.sqrt_sq (norm_nonneg (δ s))]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        exact (hinner_le s hs_icc).trans (mul_le_mul_of_nonneg_left hn_le hM_η_nn)
      have hnorm_le : ‖δ t‖ ≤ f_ε t := by
        rw [← Real.sqrt_sq (norm_nonneg (δ t))]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      have hf0_le : f_ε 0 ≤ ‖δ 0‖ + ε := by
        dsimp only [f_ε]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖δ 0‖ + ε)]
        exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (δ 0), hε.le])
      dsimp only [B_ε] at hcomp_le
      linarith
    have h1 : ‖δ t‖ ≤ ‖δ 0‖ + M_η * t := le_of_forall_pos_le_add h_eps
    have hMt : M_η * t ≤ M_η * T := mul_le_mul_of_nonneg_left ht.2 hM_η_nn
    linarith
  have hδ0_sq : ‖δ 0‖ ^ 2 ≤ 2 * (1 + dgGaussRadauConst p) * h ^ (2 * p + 2) * J₁ := by
    rw [← integral_dgModalEquiv_sq hab hN p (δ 0)]
    have hfn0 : ∀ x : ℝ, (dgModalEquiv hab hN p (δ 0) : ℝ → ℝ) x =
        (u₀ x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) -
          (u₀ x - (dgGaussRadauProj hab hN p c (hu_cont 0) : ℝ → ℝ) x) := fun x ↦ by
      dsimp only [δ]; rw [map_sub, Submodule.coe_sub, Pi.sub_apply, hcm0]
      have h1 : (dgModalEquiv hab hN p (π 0) : ℝ → ℝ) x =
          (dgGaussRadauProj hab hN p c (hu_cont 0) : ℝ → ℝ) x :=
        congrFun (congrArg Subtype.val ((dgModalEquiv hab hN p).apply_symm_apply _)) x
      have h2 : (dgModalEquiv hab hN p (dgModalAnalysis hN p (dgL2Proj hab hN p u₀)) :
          ℝ → ℝ) x = (dgL2Proj hab hN p u₀ : ℝ → ℝ) x :=
        congrFun (congrArg Subtype.val ((dgModalEquiv hab hN p).right_inv _)) x
      rw [h1, h2]; ring
    have hi_l2 : IntervalIntegrable (fun x ↦ (u₀ x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) ^ 2)
        volume a b := by
      have hu_i : IntervalIntegrable u₀ volume a b := hu₀.continuous.intervalIntegrable a b
      have hp_m := (dgL2Proj hab hN p u₀).2.2
      have h3 : IntervalIntegrable (fun x ↦ ((dgL2Proj hab hN p u₀ : ℝ → ℝ) x) ^ 2) volume a b := by
        have hsq : (fun x ↦ ((dgL2Proj hab hN p u₀ : ℝ → ℝ) x) ^ 2) =
            fun x ↦ (dgL2Proj hab hN p u₀ : ℝ → ℝ) x * (dgL2Proj hab hN p u₀ : ℝ → ℝ) x := by
          ext x; ring
        rw [hsq]; exact intervalIntegrable_dgSpace_mul hab hN hp_m hp_m
      have hfn : (fun x ↦ (u₀ x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) ^ 2) =
          fun x ↦ (u₀ x) ^ 2 - 2 * (u₀ x * (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) +
            ((dgL2Proj hab hN p u₀ : ℝ → ℝ) x) ^ 2 := by ext x; ring
      rw [hfn]
      exact (((hu₀.continuous.pow 2).intervalIntegrable a b).sub
        ((intervalIntegrable_mul_dgSpace hab hN hu_i hp_m).const_mul 2)).add h3
    have hi_gr : IntervalIntegrable
        (fun x ↦ (u₀ x - (dgGaussRadauProj hab hN p c (hu_cont 0) : ℝ → ℝ) x) ^ 2)
        volume a b := by
      have hu_i : IntervalIntegrable u₀ volume a b := hu₀.continuous.intervalIntegrable a b
      have hp_m := (dgGaussRadauProj hab hN p c (hu_cont 0)).2.2
      have h3 : IntervalIntegrable
          (fun x ↦ ((dgGaussRadauProj hab hN p c (hu_cont 0) : ℝ → ℝ) x) ^ 2) volume a b := by
        have hsq : (fun x ↦ ((dgGaussRadauProj hab hN p c (hu_cont 0) : ℝ → ℝ) x) ^ 2) =
            fun x ↦ (dgGaussRadauProj hab hN p c (hu_cont 0) : ℝ → ℝ) x *
              (dgGaussRadauProj hab hN p c (hu_cont 0) : ℝ → ℝ) x := by ext x; ring
        rw [hsq]; exact intervalIntegrable_dgSpace_mul hab hN hp_m hp_m
      have hfn : (fun x ↦ (u₀ x - (dgGaussRadauProj hab hN p c (hu_cont 0) : ℝ → ℝ) x) ^ 2) =
          fun x ↦ (u₀ x) ^ 2 -
            2 * (u₀ x * (dgGaussRadauProj hab hN p c (hu_cont 0) : ℝ → ℝ) x) +
            ((dgGaussRadauProj hab hN p c (hu_cont 0) : ℝ → ℝ) x) ^ 2 := by ext x; ring
      rw [hfn]
      exact (((hu₀.continuous.pow 2).intervalIntegrable a b).sub
        ((intervalIntegrable_mul_dgSpace hab hN hu_i hp_m).const_mul 2)).add h3
    have hi_δ0 : IntervalIntegrable (fun x ↦ ((dgModalEquiv hab hN p (δ 0) : ℝ → ℝ) x) ^ 2)
        volume a b := by
      have hsq : (fun x ↦ ((dgModalEquiv hab hN p (δ 0) : ℝ → ℝ) x) ^ 2) =
          fun x ↦ (dgModalEquiv hab hN p (δ 0) : ℝ → ℝ) x *
            (dgModalEquiv hab hN p (δ 0) : ℝ → ℝ) x := by ext x; ring
      rw [hsq]
      exact intervalIntegrable_dgSpace_mul hab hN
        (dgModalEquiv hab hN p (δ 0)).2.2 (dgModalEquiv hab hN p (δ 0)).2.2
    have hmono := intervalIntegral.integral_mono_on hab.le hi_δ0
      ((hi_l2.const_mul 2).add (hi_gr.const_mul 2)) fun x _ ↦ by
        rw [hfn0 x]
        have hsq : 0 ≤ ((u₀ x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) +
            (u₀ x - (dgGaussRadauProj hab hN p c (hu_cont 0) : ℝ → ℝ) x)) ^ 2 := sq_nonneg _
        linarith
    rw [intervalIntegral.integral_add (hi_l2.const_mul 2) (hi_gr.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hl2_b := integral_sub_dgL2Proj_sq_le_of_contDiff hab hN p hu₀_p1
    have hgr_b := integral_sub_dgGaussRadauProj_sq_le hab hN p c hu₀_p1
    have hgr_0 : (dgGaussRadauProj hab hN p c (hu_cont 0) : ℝ → ℝ) =
        (dgGaussRadauProj hab hN p c hu₀_p1.continuous : ℝ → ℝ) := by
      have heq : (fun x ↦ linearAdvectionSol c u₀ x 0) = u₀ := by
        ext x; simp only [linearAdvectionSol_apply, mul_zero, sub_zero]
      have hgr_mem0 := (dgGaussRadauProj hab hN p c (hu_cont 0)).2
      rw [eq_periodicCellFun_of_mem_periodicDGSpace hab hN hgr_mem0,
        eq_periodicCellFun_of_mem_periodicDGSpace hab hN
          (dgGaussRadauProj hab hN p c hu₀_p1.continuous).2]
      congr 1; funext j
      rw [cellPoly_dgGaussRadauProj_eq_explicit, cellPoly_dgGaussRadauProj_eq_explicit]
      dsimp only [cellRadauExplicitPoly]
      have hnode0 : ∀ y, linearAdvectionSol c u₀ y 0 = u₀ y := fun y ↦ congrFun heq y
      have hp_eq : dgL2Proj hab hN p (fun x ↦ linearAdvectionSol c u₀ x 0) =
          dgL2Proj hab hN p u₀ := congrArg (dgL2Proj hab hN p) heq
      have hpoly0 : cellPoly (dgL2Proj hab hN p (fun x ↦ linearAdvectionSol c u₀ x 0)).2.2 j =
          cellPoly (dgL2Proj hab hN p u₀).2.2 j := by
        rw [hp_eq]
      rw [hpoly0]
      simp only [hnode0]
    have hgr_val : (∫ x in a..b, (u₀ x - (dgGaussRadauProj hab hN p c (hu_cont 0) : ℝ → ℝ) x) ^ 2) =
        ∫ x in a..b, (u₀ x - (dgGaussRadauProj hab hN p c hu₀_p1.continuous : ℝ → ℝ) x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [hgr_0]
    rw [hgr_val] at hmono
    change (∫ x in a..b, (u₀ x - (dgGaussRadauProj hab hN p c hu₀_p1.continuous : ℝ → ℝ) x) ^ 2) ≤
      dgGaussRadauConst p * h ^ (2 * p + 2) * J₁ at hgr_b
    change (∫ x in a..b, (u₀ x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) ^ 2) ≤
      h ^ (2 * p + 2) * J₁ at hl2_b
    linarith
  have hη_t_sq : (∫ x in a..b,
      (linearAdvectionSol c u₀ x t -
        (dgGaussRadauProj hab hN p c (hu_cont t) : ℝ → ℝ) x) ^ 2) ≤
      dgGaussRadauConst p * h ^ (2 * p + 2) * J₁ := by
    have hcd_t : ContDiff ℝ ((p + 1 : ℕ)) (fun x ↦ linearAdvectionSol c u₀ x t) :=
      hu₀_p1.comp (contDiff_id.sub contDiff_const)
    have hgr := integral_sub_dgGaussRadauProj_sq_le hab hN p c hcd_t
    have hid_t : (∫ x in a..b,
        (iteratedDeriv (p + 1) (fun x ↦ linearAdvectionSol c u₀ x t) x) ^ 2) = J₁ := by
      have hfn : (fun x ↦ (iteratedDeriv (p + 1) (fun y ↦ linearAdvectionSol c u₀ y t) x) ^ 2) =
          fun x ↦ (iteratedDeriv (p + 1) u₀ (x + -(c * t))) ^ 2 := by
        ext x
        have hlin : (fun y ↦ linearAdvectionSol c u₀ y t) = fun y ↦ u₀ (y + -(c * t)) := by
          ext y; simp only [linearAdvectionSol_apply, sub_eq_add_neg]
        rw [hlin, iteratedDeriv_comp_add_right_eq]
      rw [hfn]
      have hper1 : Function.Periodic (fun z ↦ (iteratedDeriv (p + 1) u₀ z) ^ 2) (b - a) :=
        fun z ↦ by dsimp only; rw [periodic_iteratedDeriv (p + 1) hu₀_per z]
      exact intervalIntegral_periodic_shift_eq hper1 (-(c * t))
    rw [← hid_t]
    dsimp only [dgGaussRadauConst, h]
    exact hgr
  have hδt_sq : ‖δ t‖ ^ 2 ≤ 2 * ‖δ 0‖ ^ 2 + 2 * (M_η ^ 2 * T ^ 2) := by
    have h1 : ‖δ t‖ ^ 2 ≤ (‖δ 0‖ + M_η * T) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hδ_bound 2
    have h2 : 0 ≤ (‖δ 0‖ - M_η * T) ^ 2 := sq_nonneg _
    nlinarith
  have hM_sq : M_η ^ 2 * T ^ 2 = dgGaussRadauConst p * h ^ (2 * p + 2) * (c ^ 2 * T ^ 2 * J₂) := by
    have hnn : 0 ≤ dgGaussRadauConst p * h ^ (2 * p + 2) * (c ^ 2 * J₂) := by
      have := dgGaussRadauConst_nonneg p; positivity
    dsimp only [M_η]; rw [Real.sq_sqrt hnn]; ring
  have he_decomp : ∀ x : ℝ, linearAdvectionSol c u₀ x t - u_h x t =
      (linearAdvectionSol c u₀ x t - (dgGaussRadauProj hab hN p c (hu_cont t) : ℝ → ℝ) x) +
        (dgModalEquiv hab hN p (δ t) : ℝ → ℝ) x := fun x ↦ by
    rw [hu_h_eq t ht x]; dsimp only [δ]
    rw [map_sub, Submodule.coe_sub, Pi.sub_apply]
    have h1 : (dgModalEquiv hab hN p (π t) : ℝ → ℝ) x =
        (dgGaussRadauProj hab hN p c (hu_cont t) : ℝ → ℝ) x :=
      congrFun (congrArg Subtype.val ((dgModalEquiv hab hN p).apply_symm_apply _)) x
    rw [h1]; ring
  have hi_eta : IntervalIntegrable
      (fun x ↦ (linearAdvectionSol c u₀ x t -
        (dgGaussRadauProj hab hN p c (hu_cont t) : ℝ → ℝ) x) ^ 2) volume a b := by
    have hu_i : IntervalIntegrable (fun x ↦ linearAdvectionSol c u₀ x t) volume a b :=
      (hu_cont t).intervalIntegrable a b
    have hp_m := (dgGaussRadauProj hab hN p c (hu_cont t)).2.2
    have h3 : IntervalIntegrable
        (fun x ↦ ((dgGaussRadauProj hab hN p c (hu_cont t) : ℝ → ℝ) x) ^ 2) volume a b := by
      have hsq : (fun x ↦ ((dgGaussRadauProj hab hN p c (hu_cont t) : ℝ → ℝ) x) ^ 2) =
          fun x ↦ (dgGaussRadauProj hab hN p c (hu_cont t) : ℝ → ℝ) x *
            (dgGaussRadauProj hab hN p c (hu_cont t) : ℝ → ℝ) x := by ext x; ring
      rw [hsq]; exact intervalIntegrable_dgSpace_mul hab hN hp_m hp_m
    have hfn : (fun x ↦ (linearAdvectionSol c u₀ x t -
          (dgGaussRadauProj hab hN p c (hu_cont t) : ℝ → ℝ) x) ^ 2) =
        fun x ↦ (linearAdvectionSol c u₀ x t) ^ 2 -
          2 * (linearAdvectionSol c u₀ x t *
            (dgGaussRadauProj hab hN p c (hu_cont t) : ℝ → ℝ) x) +
          ((dgGaussRadauProj hab hN p c (hu_cont t) : ℝ → ℝ) x) ^ 2 := by ext x; ring
    rw [hfn]
    exact ((((hu_cont t).pow 2).intervalIntegrable a b).sub
      ((intervalIntegrable_mul_dgSpace hab hN hu_i hp_m).const_mul 2)).add h3
  have hi_xi : IntervalIntegrable
      (fun x ↦ ((dgModalEquiv hab hN p (δ t) : ℝ → ℝ) x) ^ 2) volume a b := by
    have hsq : (fun x ↦ ((dgModalEquiv hab hN p (δ t) : ℝ → ℝ) x) ^ 2) =
        fun x ↦ (dgModalEquiv hab hN p (δ t) : ℝ → ℝ) x *
          (dgModalEquiv hab hN p (δ t) : ℝ → ℝ) x := by ext x; ring
    rw [hsq]
    exact intervalIntegrable_dgSpace_mul hab hN
      (dgModalEquiv hab hN p (δ t)).2.2 (dgModalEquiv hab hN p (δ t)).2.2
  have hi_e : IntervalIntegrable (fun x ↦ (linearAdvectionSol c u₀ x t - u_h x t) ^ 2)
      volume a b := by
    have hu_i : IntervalIntegrable (fun x ↦ linearAdvectionSol c u₀ x t) volume a b :=
      (hu_cont t).intervalIntegrable a b
    have hm_t := (dgModalEquiv hab hN p (cm t)).2.2
    have h3 : IntervalIntegrable
        (fun x ↦ ((dgModalEquiv hab hN p (cm t) : ℝ → ℝ) x) ^ 2) volume a b := by
      have hsq : (fun x ↦ ((dgModalEquiv hab hN p (cm t) : ℝ → ℝ) x) ^ 2) =
          fun x ↦ (dgModalEquiv hab hN p (cm t) : ℝ → ℝ) x *
            (dgModalEquiv hab hN p (cm t) : ℝ → ℝ) x := by ext x; ring
      rw [hsq]; exact intervalIntegrable_dgSpace_mul hab hN hm_t hm_t
    have hfn : (fun x ↦ (linearAdvectionSol c u₀ x t - u_h x t) ^ 2) =
        fun x ↦ (linearAdvectionSol c u₀ x t) ^ 2 -
          2 * (linearAdvectionSol c u₀ x t * (dgModalEquiv hab hN p (cm t) : ℝ → ℝ) x) +
          ((dgModalEquiv hab hN p (cm t) : ℝ → ℝ) x) ^ 2 := by
      ext x; rw [hu_h_eq t ht x]; ring
    rw [hfn]
    exact ((((hu_cont t).pow 2).intervalIntegrable a b).sub
      ((intervalIntegrable_mul_dgSpace hab hN hu_i hm_t).const_mul 2)).add h3
  have he_le := intervalIntegral.integral_mono_on hab.le hi_e
    ((hi_eta.const_mul 2).add (hi_xi.const_mul 2)) fun x _ ↦ by
      rw [he_decomp x]
      have hsq : 0 ≤ ((linearAdvectionSol c u₀ x t -
            (dgGaussRadauProj hab hN p c (hu_cont t) : ℝ → ℝ) x) -
          (dgModalEquiv hab hN p (δ t) : ℝ → ℝ) x) ^ 2 := sq_nonneg _
      linarith
  rw [intervalIntegral.integral_add (hi_eta.const_mul 2) (hi_xi.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_dgModalEquiv_sq hab hN p (δ t)] at he_le
  have h1 : 0 ≤ h ^ (2 * p + 2) * J₁ := by positivity
  have h2 : 0 ≤ h ^ (2 * p + 2) * (c ^ 2 * T ^ 2 * J₂) := by positivity
  have hgr_nn := dgGaussRadauConst_nonneg p
  change (∫ x in a..b, (linearAdvectionSol c u₀ x t - u_h x t) ^ 2) ≤
    10 * (1 + dgGaussRadauConst p) * h ^ (2 * p + 2) * (J₁ + c ^ 2 * T ^ 2 * J₂)
  nlinarith

end Papers.arxiv_2312_09592
