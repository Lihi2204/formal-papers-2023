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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_09592.DiscontinuousGalerkin.Spaces
public import Papers.arxiv_2312_09592.DiscontinuousGalerkin.SpatialRK
public import Papers.arxiv_2312_09592.Superconvergence.Projection
public import Papers.arxiv_2312_09592.Superconvergence.SemiDiscreteError

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Semi-Discrete Interface Trace Superconvergence Bounds

This module proves unconditionally under standard Lean axioms the $O(h^{p+1/2})$ squared
interface trace sum bound (`linearAdvection_dg_traces_sq_le`) for periodic linear advection
semi-discrete DG solutions supporting Theorem 3.1 (`\label{thm:pp}`) of Xiaozhou Li,
*Efficient Time Discretization for Exploring Spatial Superconvergence of Discontinuous Galerkin
Methods* (`arXiv:2312.09592v2`).

## Main declarations

- `dgAdvectionTraceConst`, `dgAdvectionTraceConst_nonneg`, `linearAdvection_dg_traces_sq_le`.

## Source correspondence

- `TimeDG_PP2023.tex` (`arXiv:2312.09592v2`, Section 3
  `\label{thm:pp}`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial Filter Set
open scoped Topology ContDiff Function Interval

namespace Papers.arxiv_2312_09592

/-! ### 6. Semi-Discrete $O(h^{p+1/2})$ Interface Trace Bound -/

/-- Explicit degree-dependent constant for the semi-discrete $O(h^{2p+1})$ squared interface trace
sum bound. -/
def dgAdvectionTraceConst (p : ℕ) : ℝ :=
  16 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2) * (1 + ((p + 1 : ℕ) : ℝ) ^ 2 * (1 + dgAdvectionErrorConst p))

lemma dgAdvectionTraceConst_nonneg (p : ℕ) : 0 ≤ dgAdvectionTraceConst p := by
  have := dgAdvectionErrorConst_nonneg p
  dsimp only [dgAdvectionTraceConst]; positivity

/-- $O(h^{2p+1})$ bound on the sum of squared interface traces of the semi-discrete DG error
$e(x, t) = u(x, t) - u_h(x, t)$ across all mesh nodes. -/
theorem linearAdvection_dg_traces_sq_le (c : ℝ) {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) {T : ℝ} {u₀ : ℝ → ℝ} (hu₀_per : Function.Periodic u₀ (b - a))
    (hu₀ : ContDiff ℝ ((p + 2 : ℕ)) u₀) {u_h : ℝ → ℝ → ℝ}
    (hsol : IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∑ j : Fin N,
      ((leftTrace (fun x ↦ linearAdvectionSol c u₀ x t - u_h x t) (meshNode a b N j.1)) ^ 2 +
       (rightTrace (fun x ↦ linearAdvectionSol c u₀ x t - u_h x t) (meshNode a b N j.1)) ^ 2 +
       (leftTrace (fun x ↦ linearAdvectionSol c u₀ x t - u_h x t) (meshNode a b N (j.1 + 1))) ^ 2 +
       (rightTrace (fun x ↦ linearAdvectionSol c u₀ x t - u_h x t)
         (meshNode a b N (j.1 + 1))) ^ 2)) ≤
      dgAdvectionTraceConst p * (meshWidth a b N) ^ (2 * p + 1) *
        ((∫ x in a..b, (iteratedDeriv (p + 1) u₀ x) ^ 2) +
          c ^ 2 * T ^ 2 * ∫ x in a..b, (iteratedDeriv (p + 2) u₀ x) ^ 2) := by
  obtain ⟨cm, _, hu_h_eq, _⟩ := exists_modal_trajectory_of_isSemiDiscreteLinearDGSolution hsol
  let h : ℝ := meshWidth a b N
  have hh : 0 < h := meshWidth_pos hab hN
  let u_t : ℝ → ℝ := fun x ↦ linearAdvectionSol c u₀ x t
  have hu_t_p1 : ContDiff ℝ ((p + 1 : ℕ)) u_t :=
    (hu₀.of_le (by exact_mod_cast (show p + 1 ≤ p + 2 by omega))).comp
      (contDiff_id.sub contDiff_const)
  let uh_t : ℝ → ℝ := (dgModalEquiv hab hN p (cm t) : ℝ → ℝ)
  have huh_mem : uh_t ∈ periodicDGSpace a b N p := (dgModalEquiv hab hN p (cm t)).2
  let e_t : ℝ → ℝ := fun x ↦ linearAdvectionSol c u₀ x t - u_h x t
  have he_eq : e_t = u_t - uh_t := funext fun x ↦ by simp [e_t, u_t, uh_t, hu_h_eq t ht x]
  have he_per : Function.Periodic e_t (b - a) := by
    rw [he_eq]; exact (periodic_linearAdvectionSol hu₀_per t).sub huh_mem.1
  have hsum_L_eq : (∑ j : Fin N, (leftTrace e_t (meshNode a b N j.1)) ^ 2) =
      ∑ j : Fin N, (leftTrace e_t (meshNode a b N (j.1 + 1))) ^ 2 := by
    have htel := Finset.sum_range_sub (fun k ↦ (leftTrace e_t (meshNode a b N k)) ^ 2) N
    have hper_b : leftTrace e_t (meshNode a b N N) = leftTrace e_t (meshNode a b N 0) := by
      rw [meshNode_self a b hN, meshNode_zero,
        show b = a + (b - a) by ring, leftTrace_periodic he_per a]
    rw [hper_b, sub_self, Finset.sum_sub_distrib] at htel
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (leftTrace e_t (meshNode a b N k)) ^ 2) N,
      Fin.sum_univ_eq_sum_range (fun k ↦ (leftTrace e_t (meshNode a b N (k + 1))) ^ 2) N]
    linarith
  have hsum_R_eq : (∑ j : Fin N, (rightTrace e_t (meshNode a b N (j.1 + 1))) ^ 2) =
      ∑ j : Fin N, (rightTrace e_t (meshNode a b N j.1)) ^ 2 := by
    have htel := Finset.sum_range_sub (fun k ↦ (rightTrace e_t (meshNode a b N k)) ^ 2) N
    have hper_b : rightTrace e_t (meshNode a b N N) = rightTrace e_t (meshNode a b N 0) := by
      rw [meshNode_self a b hN, meshNode_zero,
        show b = a + (b - a) by ring, rightTrace_periodic he_per a]
    rw [hper_b, sub_self, Finset.sum_sub_distrib] at htel
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (rightTrace e_t (meshNode a b N (k + 1))) ^ 2) N,
      Fin.sum_univ_eq_sum_range (fun k ↦ (rightTrace e_t (meshNode a b N k)) ^ 2) N]
    linarith
  let pi_l2 : ℝ → ℝ := (dgL2Proj hab hN p u_t : ℝ → ℝ)
  let θ : ℝ → ℝ := pi_l2 - uh_t
  have hθ_mem : θ ∈ periodicDGSpace a b N p :=
    Submodule.sub_mem _ (dgL2Proj hab hN p u_t).2 huh_mem
  have htr_u := hasMeshNodeTraces_of_continuous hu_t_p1.continuous (a := a) (b := b) (N := N)
  have htr_l2 := hasMeshNodeTraces_of_mem_periodicDGSpace hab hN (dgL2Proj hab hN p u_t).2
  have htr_θ := hasMeshNodeTraces_of_mem_periodicDGSpace hab hN hθ_mem
  have he_split : e_t = (u_t - pi_l2) + θ := by
    rw [he_eq]; ext x; simp [θ]
  let J₁ : ℝ := ∫ x in a..b, (iteratedDeriv (p + 1) u₀ x) ^ 2
  let J₂ : ℝ := ∫ x in a..b, (iteratedDeriv (p + 2) u₀ x) ^ 2
  have hJ₁_nn : 0 ≤ J₁ := intervalIntegral.integral_nonneg hab.le fun x _ ↦ sq_nonneg _
  have hJ₂_nn : 0 ≤ J₂ := intervalIntegral.integral_nonneg hab.le fun x _ ↦ sq_nonneg _
  have hid_t : (∫ x in a..b, (iteratedDeriv (p + 1) u_t x) ^ 2) = J₁ := by
    have hfn : (fun x ↦ (iteratedDeriv (p + 1) u_t x) ^ 2) =
        fun x ↦ (iteratedDeriv (p + 1) u₀ (x + -(c * t))) ^ 2 := by
      ext x
      have hut_fn : u_t = fun y ↦ u₀ (y + -(c * t)) := by
        ext y; simp only [u_t, linearAdvectionSol_apply, sub_eq_add_neg]
      rw [hut_fn, iteratedDeriv_comp_add_right_eq]
    rw [hfn]
    have hper1 : Function.Periodic (fun z ↦ (iteratedDeriv (p + 1) u₀ z) ^ 2) (b - a) :=
      fun z ↦ by dsimp only; rw [periodic_iteratedDeriv (p + 1) hu₀_per z]
    exact intervalIntegral_periodic_shift_eq hper1 (-(c * t))
  have hcell_pair : ∀ j : Fin N,
      (rightTrace e_t (meshNode a b N j.1)) ^ 2 +
        (leftTrace e_t (meshNode a b N (j.1 + 1))) ^ 2 ≤
      8 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2) * h ^ (2 * p + 1) *
        (∫ ξ in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
          (iteratedDeriv (p + 1) u_t ξ) ^ 2) +
      4 * (((p + 1 : ℕ) : ℝ) ^ 2 / h) *
        (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (θ x) ^ 2) := fun j ↦ by
    have hj0 : j.1 ≤ N := j.2.le
    have hj1 : j.1 + 1 ≤ N := Nat.succ_le_of_lt j.2
    have hR_eq : rightTrace e_t (meshNode a b N j.1) =
        (u_t (meshNode a b N j.1) - rightTrace pi_l2 (meshNode a b N j.1)) +
          rightTrace θ (meshNode a b N j.1) := by
      have hsm : u_t - pi_l2 = u_t + (-1 : ℝ) • pi_l2 := by ext x; simp [sub_eq_add_neg]
      rw [he_split, rightTrace_add ((hasMeshNodeTraces_sub htr_u htr_l2 j.1 hj0).2)
        (htr_θ j.1 hj0).2, hsm,
        rightTrace_add (htr_u j.1 hj0).2 ((hasMeshNodeTraces_smul (-1) htr_l2 j.1 hj0).2),
        rightTrace_smul (-1) (htr_l2 j.1 hj0).2,
        rightTrace_of_continuousAt hu_t_p1.continuous.continuousAt]
      ring
    have hL_eq : leftTrace e_t (meshNode a b N (j.1 + 1)) =
        (u_t (meshNode a b N (j.1 + 1)) - leftTrace pi_l2 (meshNode a b N (j.1 + 1))) +
          leftTrace θ (meshNode a b N (j.1 + 1)) := by
      have hsm : u_t - pi_l2 = u_t + (-1 : ℝ) • pi_l2 := by ext x; simp [sub_eq_add_neg]
      rw [he_split, leftTrace_add ((hasMeshNodeTraces_sub htr_u htr_l2 (j.1 + 1) hj1).1)
        (htr_θ (j.1 + 1) hj1).1, hsm,
        leftTrace_add (htr_u (j.1 + 1) hj1).1
          ((hasMeshNodeTraces_smul (-1) htr_l2 (j.1 + 1) hj1).1),
        leftTrace_smul (-1) (htr_l2 (j.1 + 1) hj1).1,
        leftTrace_of_continuousAt hu_t_p1.continuous.continuousAt]
      ring
    have htr_l2_b := cell_traces_sub_dgL2Proj_sq_le hab hN p hu_t_p1 j
    have hθ_inv := sq_eval_poly_endpoints_le hab hN (cellPoly_mem_degreeLE hθ_mem.2 j) j
    rw [← rightTrace_meshNode_eq_cellPoly hab hθ_mem.2 j,
      ← leftTrace_meshNode_succ_eq_cellPoly hab hθ_mem.2 j,
      ← intervalIntegral_eq_eval_cellPoly hab hθ_mem.2 j (fun _ y ↦ y ^ 2)] at hθ_inv
    rw [hR_eq, hL_eq]
    have hsq1 : 0 ≤ ((u_t (meshNode a b N j.1) - rightTrace pi_l2 (meshNode a b N j.1)) -
        rightTrace θ (meshNode a b N j.1)) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ ((u_t (meshNode a b N (j.1 + 1)) - leftTrace pi_l2 (meshNode a b N (j.1 + 1))) -
        leftTrace θ (meshNode a b N (j.1 + 1))) ^ 2 := sq_nonneg _
    linarith [htr_l2_b.1, htr_l2_b.2, hθ_inv.1, hθ_inv.2]
  have hsum_pair : (∑ j : Fin N,
      ((rightTrace e_t (meshNode a b N j.1)) ^ 2 +
        (leftTrace e_t (meshNode a b N (j.1 + 1))) ^ 2)) ≤
      8 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2) * h ^ (2 * p + 1) * J₁ +
        4 * (((p + 1 : ℕ) : ℝ) ^ 2 / h) * ∫ x in a..b, (θ x) ^ 2 := by
    have hcd_it : Continuous (fun ξ ↦ (iteratedDeriv (p + 1) u_t ξ) ^ 2) :=
      (hu_t_p1.continuous_iteratedDeriv (p + 1) (by exact_mod_cast le_rfl)).pow 2
    have hθ_cell : ∀ j : Fin N, IntervalIntegrable (fun x ↦ (θ x) ^ 2) volume
        (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := fun j ↦ by
      have hsq : (fun x ↦ (θ x) ^ 2) = fun x ↦ θ x * θ x := by ext x; ring
      rw [hsq]; exact intervalIntegrable_dgSpace_mul_on_cell hab hθ_mem.2 hθ_mem.2 j
    have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcell_pair j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle
    simp_rw [← Finset.mul_sum] at hle
    rw [← intervalIntegral_add_cells a b hN (fun j ↦ hcd_it.intervalIntegrable _ _), hid_t,
      ← intervalIntegral_add_cells a b hN hθ_cell] at hle
    rw [Finset.sum_add_distrib]
    exact hle
  have hθ_int_le : (∫ x in a..b, (θ x) ^ 2) ≤
      2 * (1 + dgAdvectionErrorConst p) * h ^ (2 * p + 2) *
        (J₁ + c ^ 2 * T ^ 2 * J₂) := by
    have hθ_fn : ∀ x : ℝ, θ x = e_t x - (u_t x - pi_l2 x) := fun x ↦ by
      have h1 : e_t x = u_t x - uh_t x := congrFun he_eq x
      change pi_l2 x - uh_t x = e_t x - (u_t x - pi_l2 x)
      linarith
    have hi_θ : IntervalIntegrable (fun x ↦ (θ x) ^ 2) volume a b := by
      have hsq : (fun x ↦ (θ x) ^ 2) = fun x ↦ θ x * θ x := by ext x; ring
      rw [hsq]; exact intervalIntegrable_dgSpace_mul hab hN hθ_mem.2 hθ_mem.2
    have hi_l2 : IntervalIntegrable (fun x ↦ (u_t x - pi_l2 x) ^ 2) volume a b := by
      have hu_i : IntervalIntegrable u_t volume a b := hu_t_p1.continuous.intervalIntegrable a b
      have hp_m := (dgL2Proj hab hN p u_t).2.2
      have h3 : IntervalIntegrable (fun x ↦ (pi_l2 x) ^ 2) volume a b := by
        have hsq_eq : (fun x ↦ (pi_l2 x) ^ 2) = fun x ↦ pi_l2 x * pi_l2 x := by ext x; ring
        rw [hsq_eq]
        exact intervalIntegrable_dgSpace_mul hab hN hp_m hp_m
      have hfn : (fun x ↦ (u_t x - pi_l2 x) ^ 2) =
          fun x ↦ (u_t x) ^ 2 - 2 * (u_t x * pi_l2 x) + (pi_l2 x) ^ 2 := by ext x; ring
      rw [hfn]
      exact (((hu_t_p1.continuous.pow 2).intervalIntegrable a b).sub
        ((intervalIntegrable_mul_dgSpace hab hN hu_i hp_m).const_mul 2)).add h3
    have hi_e : IntervalIntegrable (fun x ↦ (e_t x) ^ 2) volume a b := by
      have hu_i : IntervalIntegrable u_t volume a b := hu_t_p1.continuous.intervalIntegrable a b
      have h3 : IntervalIntegrable (fun x ↦ (uh_t x) ^ 2) volume a b := by
        have hsq_eq : (fun x ↦ (uh_t x) ^ 2) = fun x ↦ uh_t x * uh_t x := by ext x; ring
        rw [hsq_eq]
        exact intervalIntegrable_dgSpace_mul hab hN huh_mem.2 huh_mem.2
      have hfn : (fun x ↦ (e_t x) ^ 2) =
          fun x ↦ (u_t x) ^ 2 - 2 * (u_t x * uh_t x) + (uh_t x) ^ 2 := by
        ext x; rw [he_eq]; dsimp only [Pi.sub_apply]; ring
      rw [hfn]
      exact (((hu_t_p1.continuous.pow 2).intervalIntegrable a b).sub
        ((intervalIntegrable_mul_dgSpace hab hN hu_i huh_mem.2).const_mul 2)).add h3
    have hm := intervalIntegral.integral_mono_on hab.le hi_θ
      ((hi_e.const_mul 2).add (hi_l2.const_mul 2)) fun x _ ↦ by
        rw [hθ_fn x]
        have hsq : 0 ≤ (e_t x + (u_t x - pi_l2 x)) ^ 2 := sq_nonneg _
        linarith
    rw [intervalIntegral.integral_add (hi_e.const_mul 2) (hi_l2.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    have he_b := linearAdvection_dg_l2_error_le c hab hN p hu₀_per hu₀ hsol ht
    have hl2_b := integral_sub_dgL2Proj_sq_le_of_contDiff hab hN p hu_t_p1
    rw [hid_t] at hl2_b
    change (∫ x in a..b, (e_t x) ^ 2) ≤
      dgAdvectionErrorConst p * h ^ (2 * p + 2) * (J₁ + c ^ 2 * T ^ 2 * J₂) at he_b
    change (∫ x in a..b, (u_t x - pi_l2 x) ^ 2) ≤ h ^ (2 * p + 2) * J₁ at hl2_b
    have h2_nn : 0 ≤ h ^ (2 * p + 2) * (c ^ 2 * T ^ 2 * J₂) := by positivity
    linarith
  have hsum_all : (∑ j : Fin N,
      ((leftTrace e_t (meshNode a b N j.1)) ^ 2 +
       (rightTrace e_t (meshNode a b N j.1)) ^ 2 +
       (leftTrace e_t (meshNode a b N (j.1 + 1))) ^ 2 +
       (rightTrace e_t (meshNode a b N (j.1 + 1))) ^ 2)) =
      2 * ∑ j : Fin N,
        ((rightTrace e_t (meshNode a b N j.1)) ^ 2 +
          (leftTrace e_t (meshNode a b N (j.1 + 1))) ^ 2) := by
    simp only [Finset.sum_add_distrib]
    rw [hsum_L_eq, hsum_R_eq]; ring
  change (∑ j : Fin N,
      ((leftTrace e_t (meshNode a b N j.1)) ^ 2 +
       (rightTrace e_t (meshNode a b N j.1)) ^ 2 +
       (leftTrace e_t (meshNode a b N (j.1 + 1))) ^ 2 +
       (rightTrace e_t (meshNode a b N (j.1 + 1))) ^ 2)) ≤ _
  rw [hsum_all]
  have hdiv_pow : (4 * (((p + 1 : ℕ) : ℝ) ^ 2 / h)) *
      (2 * (1 + dgAdvectionErrorConst p) * h ^ (2 * p + 2) * (J₁ + c ^ 2 * T ^ 2 * J₂)) =
      8 * ((p + 1 : ℕ) : ℝ) ^ 2 * (1 + dgAdvectionErrorConst p) * h ^ (2 * p + 1) *
        (J₁ + c ^ 2 * T ^ 2 * J₂) := by
    rw [pow_succ h (2 * p + 1)]; field_simp [hh.ne']; ring
  have hθ_term := mul_le_mul_of_nonneg_left hθ_int_le
    (by positivity : 0 ≤ 4 * (((p + 1 : ℕ) : ℝ) ^ 2 / h))
  rw [hdiv_pow] at hθ_term
  have hJ2_term : 0 ≤ h ^ (2 * p + 1) * (c ^ 2 * T ^ 2 * J₂) := by positivity
  have hJ_sum : 0 ≤ h ^ (2 * p + 1) * (J₁ + c ^ 2 * T ^ 2 * J₂) := by positivity
  have hp_sq : (0 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
  have hc_nn := dgAdvectionErrorConst_nonneg p
  have hpair_b : 2 * ∑ j : Fin N,
      ((rightTrace e_t (meshNode a b N j.1)) ^ 2 +
        (leftTrace e_t (meshNode a b N (j.1 + 1))) ^ 2) ≤
      16 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2) * h ^ (2 * p + 1) * J₁ +
      16 * ((p + 1 : ℕ) : ℝ) ^ 2 * (1 + dgAdvectionErrorConst p) * h ^ (2 * p + 1) *
        (J₁ + c ^ 2 * T ^ 2 * J₂) := by linarith
  have hcomb : 16 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2) * h ^ (2 * p + 1) * J₁ +
      16 * ((p + 1 : ℕ) : ℝ) ^ 2 * (1 + dgAdvectionErrorConst p) * h ^ (2 * p + 1) *
        (J₁ + c ^ 2 * T ^ 2 * J₂) ≤
      dgAdvectionTraceConst p * h ^ (2 * p + 1) * (J₁ + c ^ 2 * T ^ 2 * J₂) := by
    have hJ1_le : h ^ (2 * p + 1) * J₁ ≤ h ^ (2 * p + 1) * (J₁ + c ^ 2 * T ^ 2 * J₂) := by
      linarith
    have hcoeff : 16 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2) +
        16 * ((p + 1 : ℕ) : ℝ) ^ 2 * (1 + dgAdvectionErrorConst p) ≤
        dgAdvectionTraceConst p := by
      have hid : dgAdvectionTraceConst p =
          16 + 16 * ((p + 1 : ℕ) : ℝ) ^ 2 +
          16 * ((p + 1 : ℕ) : ℝ) ^ 2 * (1 + dgAdvectionErrorConst p) +
          16 * ((p + 1 : ℕ) : ℝ) ^ 2 * ((p + 1 : ℕ) : ℝ) ^ 2 * (1 + dgAdvectionErrorConst p) := by
        dsimp only [dgAdvectionTraceConst]; ring
      have hrem : 0 ≤ 16 * ((p + 1 : ℕ) : ℝ) ^ 2 * ((p + 1 : ℕ) : ℝ) ^ 2 *
          (1 + dgAdvectionErrorConst p) := by positivity
      linarith
    calc 16 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2) * h ^ (2 * p + 1) * J₁ +
          16 * ((p + 1 : ℕ) : ℝ) ^ 2 * (1 + dgAdvectionErrorConst p) * h ^ (2 * p + 1) *
            (J₁ + c ^ 2 * T ^ 2 * J₂)
        = 16 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2) * (h ^ (2 * p + 1) * J₁) +
          16 * ((p + 1 : ℕ) : ℝ) ^ 2 * (1 + dgAdvectionErrorConst p) *
            (h ^ (2 * p + 1) * (J₁ + c ^ 2 * T ^ 2 * J₂)) := by ring
      _ ≤ (16 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2) +
            16 * ((p + 1 : ℕ) : ℝ) ^ 2 * (1 + dgAdvectionErrorConst p)) *
              (h ^ (2 * p + 1) * (J₁ + c ^ 2 * T ^ 2 * J₂)) := by
            have h1 : 16 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2) * (h ^ (2 * p + 1) * J₁) ≤
                16 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2) *
                  (h ^ (2 * p + 1) * (J₁ + c ^ 2 * T ^ 2 * J₂)) :=
              mul_le_mul_of_nonneg_left hJ1_le (by positivity)
            linarith
      _ ≤ dgAdvectionTraceConst p * (h ^ (2 * p + 1) * (J₁ + c ^ 2 * T ^ 2 * J₂)) :=
            mul_le_mul_of_nonneg_right hcoeff hJ_sum
      _ = dgAdvectionTraceConst p * h ^ (2 * p + 1) * (J₁ + c ^ 2 * T ^ 2 * J₂) := by ring
  exact hpair_b.trans hcomb

end Papers.arxiv_2312_09592
