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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Polynomial

/-!
# Orthogonal $L^2$ Projection, Polynomial Inverse Bounds, and Semi-Discrete DG Evolution

This module formalizes under standard Lean axioms the cellwise polynomial inverse trace and
Markov $H^1$ inequalities, Taylor $L^2$ approximation, the global and cellwise $L^2$-orthogonal
projection `dgL2Proj` onto `periodicDGSpace`, and the semi-discrete linear advection discontinuous
Galerkin evolution `IsSemiDiscreteLinearDGSolution` (with modal ODE equivalence, global existence
via the Banach-algebra exponential, $L^2$-dissipative uniqueness, and discrete mass conservation)
from Sections 2–3 of Xiaozhou Li, *Efficient Time Discretization for Exploring Spatial
Superconvergence of Discontinuous Galerkin Methods* (`arXiv:2312.09592v1`).

## Main declarations

- `sq_eval_poly_endpoints_le`, `dgL2Proj`, `dgL2Proj_def`, `dgL2Proj_apply`, `dgL2Proj_eq_self`.
- `integral_sub_dgL2Proj_mul_eq_zero`, `cell_integral_sub_dgL2Proj_mul_poly_eq_zero`,
  `integral_dgL2Proj_sq_le`, `integral_sub_dgL2Proj_sq_le_of_contDiff`.
- `IsSemiDiscreteLinearDGSolution`, `isSemiDiscreteLinearDGSolution_def`,
  `isSemiDiscreteLinearDGSolution_iff`,
  `exists_modal_trajectory_of_isSemiDiscreteLinearDGSolution`,
  `isSemiDiscreteLinearDGSolution_of_modal_trajectory`.
- `dgLinearSpatialCLM`, `exists_isSemiDiscreteLinearDGSolution`,
  `isSemiDiscreteLinearDGSolution_unique_on_Icc`, `integral_isSemiDiscreteLinearDGSolution_eq`.

## Source correspondence

- `TimeDG_PP2023.tex` (`arXiv:2312.09592v1`, Sections 2–3,
  `\label{eq:weak-s}`, `\label{eq:system}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial Filter Set
open scoped Topology ContDiff Function Interval

namespace Papers.arxiv_2312_09592

/-! ### 1. Cauchy–Schwarz, Taylor Remainder, and Polynomial Inverse Inequalities -/

lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b)
    (hf2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume a b) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, (f x) ^ 2) * ∫ x in a..b, (g x) ^ 2 := by
  let A : ℝ := ∫ x in a..b, (f x) ^ 2
  let B : ℝ := ∫ x in a..b, (g x) ^ 2
  let C : ℝ := ∫ x in a..b, f x * g x
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg (f x)
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have h_amgm : ∀ ε : ℝ, 0 < ε → |C| ≤ (ε / 2) * B := fun ε hε ↦ by
      have h1 : IntervalIntegrable (fun x ↦ |f x * g x|) volume a b := hfg.abs
      have h2 : IntervalIntegrable
          (fun x ↦ (1 / (2 * ε)) * (f x) ^ 2 + (ε / 2) * (g x) ^ 2) volume a b :=
        (hf2.const_mul _).add (hg2.const_mul _)
      have hle : (∫ x in a..b, |f x * g x|) ≤
          ∫ x in a..b, ((1 / (2 * ε)) * (f x) ^ 2 + (ε / 2) * (g x) ^ 2) := by
        refine intervalIntegral.integral_mono_on hab h1 h2 fun x _ ↦ ?_
        have hsq : 0 ≤ (|f x| - ε * |g x|) ^ 2 := sq_nonneg _
        rw [abs_mul, ← sq_abs (f x), ← sq_abs (g x)]
        have hid : (1 / (2 * ε)) * |f x| ^ 2 + (ε / 2) * |g x| ^ 2 - |f x| * |g x| =
            (|f x| - ε * |g x|) ^ 2 / (2 * ε) := by field_simp [hε.ne']; ring
        linarith [div_nonneg hsq (by positivity : (0 : ℝ) ≤ 2 * ε)]
      rw [intervalIntegral.integral_add (hf2.const_mul _) (hg2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
      change ∫ x in a..b, |f x * g x| ≤ (1 / (2 * ε)) * A + (ε / 2) * B at hle
      rw [← hA_eq, mul_zero, zero_add] at hle
      exact (intervalIntegral.abs_integral_le_integral_abs hab).trans hle
    have hC0 : C = 0 := by
      have hle0 : |C| ≤ 0 := le_of_forall_pos_le_add fun δ hδ ↦ by
        rcases le_or_gt B 0 with hB | hB
        · have h := h_amgm 1 zero_lt_one
          linarith
        · have h := h_amgm (2 * δ / B) (by positivity)
          have hsimp : (2 * δ / B / 2) * B = δ := by field_simp [hB.ne']
          rw [hsimp] at h
          linarith
      exact abs_nonpos_iff.mp hle0
    change C ^ 2 ≤ A * B
    rw [hC0, ← hA_eq]
    simp
  · let t : ℝ := -C / A
    have hfun : (fun x ↦ (t * f x + g x) ^ 2) =
        fun x ↦ t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x) + (g x) ^ 2 := by
      ext x; ring
    have hint1 : IntervalIntegrable
        (fun x ↦ t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x)) volume a b :=
      (hf2.const_mul _).add (hfg.const_mul _)
    have hint : IntervalIntegrable (fun x ↦ (t * f x + g x) ^ 2) volume a b := by
      rw [hfun]; exact hint1.add hg2
    have hnn : 0 ≤ ∫ x in a..b, (t * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg (t * f x + g x)
    rw [hfun, intervalIntegral.integral_add hint1 hg2,
      intervalIntegral.integral_add (hf2.const_mul _) (hfg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    change 0 ≤ t ^ 2 * A + 2 * t * C + B at hnn
    have halg : t ^ 2 * A + 2 * t * C + B = B - C ^ 2 / A := by
      dsimp only [t]; field_simp [hA_pos.ne']; ring
    rw [halg, sub_nonneg, div_le_iff₀ hA_pos] at hnn
    simpa [mul_comm, A, B, C] using hnn

lemma abs_intervalIntegral_mul_le_sqrt {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b)
    (hf2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume a b) :
    |∫ x in a..b, f x * g x| ≤
      Real.sqrt (∫ x in a..b, (f x) ^ 2) * Real.sqrt (∫ x in a..b, (g x) ^ 2) := by
  have h1 := intervalIntegral_mul_sq_le hab hfg hf2 hg2
  have hA : 0 ≤ ∫ x in a..b, (f x) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg (f x)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hA]
  exact Real.sqrt_le_sqrt h1

lemma sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, (f x) ^ 2 := by
  have h := intervalIntegral_mul_sq_le hab (g := fun _ ↦ 1) (by simpa using hf) hf2
    intervalIntegrable_const
  simpa [mul_comm] using h

/-- Cellwise Taylor polynomial of degree `p` of `w` centered at `x₀`. -/
def cellTaylorPoly (p : ℕ) (w : ℝ → ℝ) (x₀ : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (p + 1),
    Polynomial.C (iteratedDeriv k w x₀ / (k.factorial : ℝ)) *
      (Polynomial.X - Polynomial.C x₀) ^ k

lemma cellTaylorPoly_mem_degreeLE (p : ℕ) (w : ℝ → ℝ) (x₀ : ℝ) :
    cellTaylorPoly p w x₀ ∈ Polynomial.degreeLE ℝ p := by
  rw [Polynomial.mem_degreeLE]
  have hnd : (cellTaylorPoly p w x₀).natDegree ≤ p := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have h1 : ((Polynomial.X - Polynomial.C x₀ : ℝ[X]) ^ k).natDegree ≤ k :=
      (Polynomial.natDegree_pow_le).trans (by simp)
    exact h1.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hnd)

lemma cellTaylorPoly_eval_self (p : ℕ) (w : ℝ → ℝ) (x₀ : ℝ) :
    (cellTaylorPoly p w x₀).eval x₀ = w x₀ := by
  simp only [cellTaylorPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, sub_self]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [zero_pow hk0]
  · simp

lemma cellTaylorPoly_derivative_succ (p : ℕ) (w : ℝ → ℝ) (x₀ : ℝ) :
    (cellTaylorPoly (p + 1) w x₀).derivative = cellTaylorPoly p (deriv w) x₀ := by
  dsimp only [cellTaylorPoly]
  rw [Polynomial.derivative_sum, Finset.sum_range_succ']
  have h0 : (Polynomial.C (iteratedDeriv 0 w x₀ / (Nat.factorial 0 : ℝ)) *
      (Polynomial.X - Polynomial.C x₀) ^ 0).derivative = 0 := by simp
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd : ((Polynomial.X - Polynomial.C x₀ : ℝ[X]) ^ (k + 1)).derivative =
      Polynomial.C ((k + 1 : ℕ) : ℝ) * (Polynomial.X - Polynomial.C x₀) ^ k := by
    rw [Polynomial.derivative_pow_succ, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one]
    simp
  rw [Polynomial.derivative_C_mul, hd, ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hk1]

private lemma abs_sub_cellTaylorPoly_le :
    ∀ (p : ℕ) {w : ℝ → ℝ}, ContDiff ℝ ((p + 1 : ℕ)) w →
      ∀ {x₀ h : ℝ} {x : ℝ}, x ∈ Set.Icc x₀ (x₀ + h) →
        |w x - (cellTaylorPoly p w x₀).eval x| ≤
          h ^ p * Real.sqrt h *
            Real.sqrt (∫ ξ in x₀..(x₀ + h), (iteratedDeriv (p + 1) w ξ) ^ 2)
  | 0, w, hw, x₀, h, x, hx => by
    have hh : 0 ≤ h := by linarith [hx.1, hx.2]
    have hev : (cellTaylorPoly 0 w x₀).eval x = w x₀ := by simp [cellTaylorPoly]
    rw [hev, pow_zero, one_mul, iteratedDeriv_one]
    have hw1 : ContDiff ℝ ((0 : ℕ) + 1) w := by simpa using hw
    have hcd : Continuous (deriv w) := (contDiff_succ_iff_deriv (n := 0)).mp hw1 |>.2.2.continuous
    have hd : ∀ y ∈ Set.uIcc x₀ x, HasDerivAt w (deriv w y) y :=
      fun y _ ↦ (hw.differentiable (by norm_num) y).hasDerivAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcd.intervalIntegrable x₀ x)
    rw [← hftc]
    have hsq := sq_intervalIntegral_le hx.1 (hcd.intervalIntegrable x₀ x)
      ((hcd.pow 2).intervalIntegrable x₀ x)
    have hmono : (∫ ξ in x₀..x, (deriv w ξ) ^ 2) ≤ ∫ ξ in x₀..(x₀ + h), (deriv w ξ) ^ 2 := by
      have h1 : IntervalIntegrable (fun ξ ↦ (deriv w ξ) ^ 2) volume x₀ x :=
        (hcd.pow 2).intervalIntegrable x₀ x
      have h2 : IntervalIntegrable (fun ξ ↦ (deriv w ξ) ^ 2) volume x (x₀ + h) :=
        (hcd.pow 2).intervalIntegrable x (x₀ + h)
      have hnn2 : 0 ≤ ∫ ξ in x..(x₀ + h), (deriv w ξ) ^ 2 :=
        intervalIntegral.integral_nonneg hx.2 fun ξ _ ↦ sq_nonneg (deriv w ξ)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      linarith
    have hnn1 : 0 ≤ ∫ ξ in x₀..x, (deriv w ξ) ^ 2 :=
      intervalIntegral.integral_nonneg hx.1 fun ξ _ ↦ sq_nonneg (deriv w ξ)
    have hprod : (∫ ξ in x₀..x, deriv w ξ) ^ 2 ≤
        h * ∫ ξ in x₀..(x₀ + h), (deriv w ξ) ^ 2 := by
      calc (∫ ξ in x₀..x, deriv w ξ) ^ 2
          ≤ (x - x₀) * ∫ ξ in x₀..x, (deriv w ξ) ^ 2 := hsq
        _ ≤ h * ∫ ξ in x₀..(x₀ + h), (deriv w ξ) ^ 2 :=
            mul_le_mul (by linarith [hx.2]) hmono hnn1 hh
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hh]
    exact Real.sqrt_le_sqrt hprod
  | p + 1, w, hw, x₀, h, x, hx => by
    have hh : 0 ≤ h := by linarith [hx.1, hx.2]
    have hw_succ : ContDiff ℝ ((p + 1 : ℕ) + 1) w := by simpa using hw
    have hdw : ContDiff ℝ ((p + 1 : ℕ)) (deriv w) :=
      ((contDiff_succ_iff_deriv (n := p + 1)).mp hw_succ).2.2
    let R : ℝ → ℝ := fun y ↦ w y - (cellTaylorPoly (p + 1) w x₀).eval y
    let r : ℝ → ℝ := fun y ↦ deriv w y - (cellTaylorPoly p (deriv w) x₀).eval y
    have hR0 : R x₀ = 0 := by simp [R, cellTaylorPoly_eval_self]
    have hR_deriv : ∀ y ∈ Set.uIcc x₀ x, HasDerivAt R (r y) y := fun y _ ↦ by
      have h1 : HasDerivAt w (deriv w y) y := (hw.differentiable (by norm_num) y).hasDerivAt
      have h2 : HasDerivAt (fun z ↦ (cellTaylorPoly (p + 1) w x₀).eval z)
          ((cellTaylorPoly p (deriv w) x₀).eval y) y := by
        rw [← cellTaylorPoly_derivative_succ]
        exact (cellTaylorPoly (p + 1) w x₀).hasDerivAt y
      exact h1.sub h2
    have hr_cont : Continuous r :=
      hdw.continuous.sub (cellTaylorPoly p (deriv w) x₀).continuous
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hR_deriv
      (hr_cont.intervalIntegrable x₀ x)
    rw [hR0, sub_zero] at hftc
    change |R x| ≤ _
    rw [← hftc]
    let B : ℝ := h ^ p * Real.sqrt h *
      Real.sqrt (∫ ξ in x₀..(x₀ + h), (iteratedDeriv (p + 1) (deriv w) ξ) ^ 2)
    have hr_le : ∀ y ∈ Set.Icc x₀ x, |r y| ≤ B := fun y hy ↦
      abs_sub_cellTaylorPoly_le p hdw ⟨hy.1, hy.2.trans hx.2⟩
    have habs_int : |∫ y in x₀..x, r y| ≤ (x - x₀) * B := by
      calc |∫ y in x₀..x, r y|
          ≤ ∫ y in x₀..x, |r y| := intervalIntegral.abs_integral_le_integral_abs hx.1
        _ ≤ ∫ _ in x₀..x, B := intervalIntegral.integral_mono_on hx.1
              (hr_cont.abs.intervalIntegrable x₀ x) intervalIntegrable_const hr_le
        _ = (x - x₀) * B := by simp [smul_eq_mul]
    have hB0 : 0 ≤ B := by dsimp only [B]; positivity
    have hiter_eq : ∀ ξ : ℝ, iteratedDeriv (p + 1) (deriv w) ξ =
        iteratedDeriv (p + 2) w ξ := fun ξ ↦
      (congrFun (iteratedDeriv_succ' (f := w) (n := p + 1)) ξ).symm
    calc |∫ y in x₀..x, r y|
        ≤ (x - x₀) * B := habs_int
      _ ≤ h * B := mul_le_mul_of_nonneg_right (by linarith [hx.2]) hB0
      _ = h ^ (p + 1) * Real.sqrt h *
            Real.sqrt (∫ ξ in x₀..(x₀ + h), (iteratedDeriv (p + 2) w ξ) ^ 2) := by
          dsimp only [B]; simp_rw [hiter_eq]; rw [pow_succ']; ring

lemma sq_sub_cellTaylorPoly_le (p : ℕ) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ((p + 1 : ℕ)) w) {x₀ h : ℝ} (hh : 0 ≤ h) {x : ℝ}
    (hx : x ∈ Set.Icc x₀ (x₀ + h)) :
    (w x - (cellTaylorPoly p w x₀).eval x) ^ 2 ≤
      h ^ (2 * p + 1) * ∫ ξ in x₀..(x₀ + h), (iteratedDeriv (p + 1) w ξ) ^ 2 := by
  have habs := abs_sub_cellTaylorPoly_le p hw hx
  have hsq : |w x - (cellTaylorPoly p w x₀).eval x| ^ 2 ≤
      (h ^ p * Real.sqrt h *
        Real.sqrt (∫ ξ in x₀..(x₀ + h), (iteratedDeriv (p + 1) w ξ) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hI0 : 0 ≤ ∫ ξ in x₀..(x₀ + h), (iteratedDeriv (p + 1) w ξ) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun ξ _ ↦ sq_nonneg (iteratedDeriv (p + 1) w ξ)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hh, Real.sq_sqrt hI0] at hsq
  calc (w x - (cellTaylorPoly p w x₀).eval x) ^ 2
      ≤ (h ^ p) ^ 2 * h * ∫ ξ in x₀..(x₀ + h), (iteratedDeriv (p + 1) w ξ) ^ 2 := hsq
    _ = h ^ (2 * p + 1) * ∫ ξ in x₀..(x₀ + h), (iteratedDeriv (p + 1) w ξ) ^ 2 := by
        rw [← pow_mul, mul_comm p 2, ← pow_succ]

lemma integral_sub_cellTaylorPoly_sq_le (p : ℕ) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ((p + 1 : ℕ)) w) {x₀ h : ℝ} (hh : 0 ≤ h) :
    (∫ x in x₀..(x₀ + h), (w x - (cellTaylorPoly p w x₀).eval x) ^ 2) ≤
      h ^ (2 * p + 2) * ∫ ξ in x₀..(x₀ + h), (iteratedDeriv (p + 1) w ξ) ^ 2 := by
  let K : ℝ := h ^ (2 * p + 1) * ∫ ξ in x₀..(x₀ + h), (iteratedDeriv (p + 1) w ξ) ^ 2
  have hcont : Continuous (fun x ↦ (w x - (cellTaylorPoly p w x₀).eval x) ^ 2) :=
    (hw.continuous.sub (cellTaylorPoly p w x₀).continuous).pow 2
  calc (∫ x in x₀..(x₀ + h), (w x - (cellTaylorPoly p w x₀).eval x) ^ 2)
      ≤ ∫ _ in x₀..(x₀ + h), K := intervalIntegral.integral_mono_on (by linarith)
          (hcont.intervalIntegrable _ _) intervalIntegrable_const
          (fun x hx ↦ sq_sub_cellTaylorPoly_le p hw hh hx)
    _ = h * K := by simp [smul_eq_mul]
    _ = h ^ (2 * p + 2) * ∫ ξ in x₀..(x₀ + h), (iteratedDeriv (p + 1) w ξ) ^ 2 := by
        dsimp only [K]; rw [← mul_assoc, ← pow_succ']

private lemma sum_two_mul_add_one (p : ℕ) :
    (∑ k : Fin (p + 1), (2 * (k.1 : ℝ) + 1)) = ((p + 1 : ℕ) : ℝ) ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ 2 * (k : ℝ) + 1) (p + 1)]
  induction p with
  | zero => norm_num
  | succ m ihm => rw [Finset.sum_range_succ, ihm]; push_cast; ring

private lemma dgCellLegendrePoly_eq (a b : ℝ) (N : ℕ) (j : Fin N) (k : ℕ) :
    dgCellLegendrePoly a b N j k =
      Polynomial.C (Real.sqrt ((2 * (k : ℝ) + 1) / meshWidth a b N)) *
        (Polynomial.jacobiPoly ℝ 0 0 k).comp (Polynomial.C (2 / meshWidth a b N) *
          (Polynomial.X - Polynomial.C (meshNode a b N j.1)) - 1) := rfl

private lemma dgModalAnalysis_eq {a b : ℝ} {N : ℕ} (hN : 0 < N) (p : ℕ)
    (v : periodicDGSpace a b N p) (idx : Fin (N * (p + 1))) :
    dgModalAnalysis hN p v idx =
      ∫ x in a..b, (v : ℝ → ℝ) x * dgModalBasisFun a b N p hN idx x := rfl

lemma eval_dgCellLegendrePoly_succ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin N) (k : ℕ) :
    (dgCellLegendrePoly a b N j k).eval (meshNode a b N (j.1 + 1)) =
      Real.sqrt ((2 * (k : ℝ) + 1) / meshWidth a b N) := by
  have hdx : 0 < meshWidth a b N := meshWidth_pos hab hN
  rw [dgCellLegendrePoly_eq]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  rw [meshNode_succ]
  have harg : 2 / meshWidth a b N *
      (meshNode a b N j.1 + meshWidth a b N - meshNode a b N j.1) - 1 = 1 := by
    field_simp [hdx.ne']; ring
  rw [harg, Polynomial.eval_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self,
    Nat.cast_one, mul_one]

lemma eval_dgCellLegendrePoly_self (a b : ℝ) (N : ℕ)
    (j : Fin N) (k : ℕ) :
    (dgCellLegendrePoly a b N j k).eval (meshNode a b N j.1) =
      (-1 : ℝ) ^ k * Real.sqrt ((2 * (k : ℝ) + 1) / meshWidth a b N) := by
  rw [dgCellLegendrePoly_eq]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, mul_zero, zero_sub]
  rw [Polynomial.eval_neg_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self,
    Nat.cast_one, mul_one, mul_comm]

lemma poly_legendre_cell_expansion {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ p) (j : Fin N) :
    ∃ α : Fin (p + 1) → ℝ,
      P = (∑ k : Fin (p + 1), Polynomial.C (α k) * dgCellLegendrePoly a b N j k.1) ∧
      (∑ k : Fin (p + 1), (α k) ^ 2) =
        ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (P.eval x) ^ 2 := by
  let u := periodicCellFun a b hN (fun i ↦ if i = j then P else 0)
  have hu : u ∈ periodicDGSpace a b N p := periodicCellFun_mem_periodicDGSpace hab hN fun i ↦ by
    split_ifs with hi
    · exact hP
    · exact Submodule.zero_mem _
  have hcell_u : ∀ i : Fin N, cellPoly hu.2 i = if i = j then P else 0 := fun i ↦
    cellPoly_unique hab hu.2 i fun x hx ↦
      eqOn_periodicCellFun_meshCellIco hab hN _ i (meshCellOpen_subset_meshCellIco a b N i hx)
  let c := (dgModalEquiv hab hN p).symm ⟨u, hu⟩
  have hu_eq : (dgModalEquiv hab hN p c : ℝ → ℝ) = u :=
    congrArg Subtype.val ((dgModalEquiv hab hN p).apply_symm_apply ⟨u, hu⟩)
  let α : Fin (p + 1) → ℝ := fun k ↦ c (finProdFinEquiv (j, k))
  have hc_zero : ∀ i : Fin N, i ≠ j → ∀ k : Fin (p + 1), c (finProdFinEquiv (i, k)) = 0 := by
    intro i hij k
    change dgModalAnalysis hN p ⟨u, hu⟩ (finProdFinEquiv (i, k)) = 0
    rw [dgModalAnalysis_eq]
    let idx := finProdFinEquiv (i, k)
    have hm := dgModalBasisFun_mem_periodicDGSpace hab hN idx
    rw [intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN hu.2 hm.2, Finset.sum_eq_single i]
    · simp [hcell_u, hij]
    · intro m _ hmi
      have hcp := cellPoly_dgModalBasisFun hab hN idx m
      simp only [idx, finProdFinEquiv.symm_apply_apply, hmi, ↓reduceIte] at hcp
      rw [hcp]; simp
    · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
  refine ⟨α, ?_, ?_⟩
  · have hm_c : (dgModalEquiv hab hN p c : ℝ → ℝ) ∈ dgSpace a b N p :=
      (dgModalEquiv hab hN p c).2.2
    have hm_idx : ∀ idx : Fin (N * (p + 1)),
        dgModalBasisFun a b N p hN idx ∈ dgSpace a b N p :=
      fun idx ↦ (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2
    have hpoly : cellPoly hm_c j =
        ∑ idx : Fin (N * (p + 1)), c idx • cellPoly (hm_idx idx) j := by
      refine cellPoly_unique hab hm_c j fun x hx ↦ ?_
      change (dgModalEquiv hab hN p c : ℝ → ℝ) x =
        (∑ idx : Fin (N * (p + 1)), c idx • cellPoly (hm_idx idx) j).eval x
      rw [Polynomial.eval_finsetSum, dgModalEquiv_apply]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Polynomial.eval_smul, smul_eq_mul, eqOn_cellPoly (hm_idx idx) j hx]
    have h1 : P = cellPoly hu.2 j := by simp [hcell_u]
    have h2 : cellPoly hu.2 j = cellPoly hm_c j :=
      cellPoly_unique hab hu.2 j fun x hx ↦ by rw [← hu_eq, eqOn_cellPoly hm_c j hx]
    rw [h1, h2, hpoly, ← Equiv.sum_comp finProdFinEquiv
      (fun idx ↦ c idx • cellPoly (hm_idx idx) j), Fintype.sum_prod_type,
      Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcp := cellPoly_dgModalBasisFun hab hN (finProdFinEquiv (j, k)) j
      simp only [finProdFinEquiv.symm_apply_apply, ↓reduceIte] at hcp
      rw [hcp, Polynomial.smul_eq_C_mul]
    · intro i _ hij
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hcp := cellPoly_dgModalBasisFun hab hN (finProdFinEquiv (i, k)) j
      simp only [finProdFinEquiv.symm_apply_apply, hij.symm, ↓reduceIte] at hcp
      rw [hcp, smul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · have hiso := integral_dgModalEquiv_sq hab hN p c
    rw [hu_eq] at hiso
    have hsum_cells : (∫ x in a..b, (u x) ^ 2) =
        ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (P.eval x) ^ 2 := by
      simp_rw [sq]
      rw [intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN hu.2 hu.2]
      simp_rw [hcell_u]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hc_norm : ‖c‖ ^ 2 = ∑ k : Fin (p + 1), (α k) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, ← sq]
      rw [← Equiv.sum_comp finProdFinEquiv (fun idx ↦ (c idx) ^ 2), Fintype.sum_prod_type,
        Finset.sum_eq_single j (fun i _ hij ↦ Finset.sum_eq_zero fun k _ ↦ by
          rw [hc_zero i hij k]; simp) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    linarith

/-- Polynomial inverse trace inequality on cell $I_j = [x_j, x_{j+1}]$: for any polynomial
$P \in \mathbb{P}_p$, its squared endpoint values at $x_j$ and $x_{j+1}$ are bounded by
$\frac{(p + 1)^2}{\Delta x} \int_{x_j}^{x_{j+1}} P(x)^2\,dx$. -/
theorem sq_eval_poly_endpoints_le {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ p) (j : Fin N) :
    (P.eval (meshNode a b N j.1)) ^ 2 ≤ (((p + 1 : ℕ) : ℝ) ^ 2 / meshWidth a b N) *
        (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (P.eval x) ^ 2) ∧
      (P.eval (meshNode a b N (j.1 + 1))) ^ 2 ≤ (((p + 1 : ℕ) : ℝ) ^ 2 / meshWidth a b N) *
        (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (P.eval x) ^ 2) := by
  have hdx : 0 < meshWidth a b N := meshWidth_pos hab hN
  obtain ⟨α, hP_exp, hsum_α⟩ := poly_legendre_cell_expansion hab hN hP j
  have hsum_w : (∑ k : Fin (p + 1), (2 * (k.1 : ℝ) + 1) / meshWidth a b N) =
      ((p + 1 : ℕ) : ℝ) ^ 2 / meshWidth a b N := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, sum_two_mul_add_one]
  constructor
  · have hev : P.eval (meshNode a b N j.1) = ∑ k : Fin (p + 1),
        α k * ((-1 : ℝ) ^ k.1 * Real.sqrt ((2 * (k.1 : ℝ) + 1) / meshWidth a b N)) := by
      conv_lhs => rw [hP_exp]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        eval_dgCellLegendrePoly_self a b N j]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α
      (fun k : Fin (p + 1) ↦ (-1 : ℝ) ^ k.1 * Real.sqrt ((2 * (k.1 : ℝ) + 1) / meshWidth a b N))
    have hsq_b : (∑ k : Fin (p + 1),
        ((-1 : ℝ) ^ k.1 * Real.sqrt ((2 * (k.1 : ℝ) + 1) / meshWidth a b N)) ^ 2) =
        ((p + 1 : ℕ) : ℝ) ^ 2 / meshWidth a b N := by
      rw [← hsum_w]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, ← pow_mul, mul_comm k.1 2, pow_mul, neg_one_sq, one_pow, one_mul,
        Real.sq_sqrt (by positivity)]
    rw [hev]; rw [hsq_b, hsum_α, mul_comm] at hcs; exact hcs
  · have hev : P.eval (meshNode a b N (j.1 + 1)) = ∑ k : Fin (p + 1),
        α k * Real.sqrt ((2 * (k.1 : ℝ) + 1) / meshWidth a b N) := by
      conv_lhs => rw [hP_exp]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        eval_dgCellLegendrePoly_succ hab hN j]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α
      (fun k : Fin (p + 1) ↦ Real.sqrt ((2 * (k.1 : ℝ) + 1) / meshWidth a b N))
    have hsq_b : (∑ k : Fin (p + 1),
        (Real.sqrt ((2 * (k.1 : ℝ) + 1) / meshWidth a b N)) ^ 2) =
        ((p + 1 : ℕ) : ℝ) ^ 2 / meshWidth a b N := by
      rw [← hsum_w]; exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (by positivity)
    rw [hev]; rw [hsq_b, hsum_α, mul_comm] at hcs; exact hcs

/-- Degree-dependent constant in the cellwise polynomial $H^1$-Markov inverse inequality. -/
def legendreDerivConst (p : ℕ) : ℝ :=
  ∑ k : Fin (p + 1), 2 * (2 * (k.1 : ℝ) + 1) *
    ∫ s in (-1 : ℝ)..1, ((Polynomial.jacobiPoly ℝ 0 0 k.1).derivative.eval s) ^ 2

lemma legendreDerivConst_nonneg (p : ℕ) : 0 ≤ legendreDerivConst p :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦
      sq_nonneg ((Polynomial.jacobiPoly ℝ 0 0 k.1).derivative.eval s))

lemma integral_poly_derivative_sq_le {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ p) (j : Fin N) :
    (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (P.derivative.eval x) ^ 2) ≤
      (legendreDerivConst p / (meshWidth a b N) ^ 2) *
        ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (P.eval x) ^ 2 := by
  have hdx : 0 < meshWidth a b N := meshWidth_pos hab hN
  have hdx2 : (2 / meshWidth a b N) ≠ 0 := div_ne_zero two_ne_zero hdx.ne'
  obtain ⟨α, hP_exp, hsum_α⟩ := poly_legendre_cell_expansion hab hN hP j
  have hpt : ∀ x : ℝ, (P.derivative.eval x) ^ 2 ≤ (∑ k : Fin (p + 1), (α k) ^ 2) *
      ∑ k : Fin (p + 1), ((dgCellLegendrePoly a b N j k.1).derivative.eval x) ^ 2 := fun x ↦ by
    have hd : P.derivative.eval x = ∑ k : Fin (p + 1),
        α k * (dgCellLegendrePoly a b N j k.1).derivative.eval x := by
      conv_lhs => rw [hP_exp]
      simp only [Polynomial.derivative_sum, Polynomial.derivative_C_mul,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hd]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α
      (fun k ↦ (dgCellLegendrePoly a b N j k.1).derivative.eval x)
  have hcont_rhs : Continuous (fun x ↦ (∑ k : Fin (p + 1), (α k) ^ 2) *
      ∑ k : Fin (p + 1), ((dgCellLegendrePoly a b N j k.1).derivative.eval x) ^ 2) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (meshNode_lt_succ hab hN j.1).le
    ((P.derivative.continuous.pow 2).intervalIntegrable _ _)
    (hcont_rhs.intervalIntegrable _ _) fun x _ ↦ hpt x
  rw [intervalIntegral.integral_const_mul] at hmono
  have hsum_int : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      ∑ k : Fin (p + 1), ((dgCellLegendrePoly a b N j k.1).derivative.eval x) ^ 2) =
      legendreDerivConst p / (meshWidth a b N) ^ 2 := by
    rw [intervalIntegral.integral_finsetSum]
    · simp only [legendreDerivConst, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let γ : ℝ := 2 / meshWidth a b N
      let β : ℝ := -(2 * meshNode a b N j.1 / meshWidth a b N + 1)
      have hderiv_k : ∀ x : ℝ, ((dgCellLegendrePoly a b N j k.1).derivative.eval x) ^ 2 =
          ((2 * (k.1 : ℝ) + 1) / meshWidth a b N * γ ^ 2) *
            ((Polynomial.jacobiPoly ℝ 0 0 k.1).derivative.eval (γ * x + β)) ^ 2 := fun x ↦ by
        have hlin : Polynomial.C (2 / meshWidth a b N) *
            (Polynomial.X - Polynomial.C (meshNode a b N j.1)) - 1 =
            Polynomial.C γ * Polynomial.X + Polynomial.C β := by
          dsimp only [γ, β]; simp only [Polynomial.C_neg, Polynomial.C_add, Polynomial.C_1]
          rw [mul_sub, ← Polynomial.C_mul, show 2 / meshWidth a b N * meshNode a b N j.1 =
            2 * meshNode a b N j.1 / meshWidth a b N by ring]; ring
        have hd_eq : (dgCellLegendrePoly a b N j k.1).derivative =
            Polynomial.C (Real.sqrt ((2 * (k.1 : ℝ) + 1) / meshWidth a b N) * γ) *
              (Polynomial.jacobiPoly ℝ 0 0 k.1).derivative.comp
                (Polynomial.C γ * Polynomial.X + Polynomial.C β) := by
          rw [dgCellLegendrePoly_eq, hlin, Polynomial.derivative_C_mul, Polynomial.derivative_comp,
            Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X,
            Polynomial.derivative_C, add_zero, mul_one, ← mul_assoc, ← Polynomial.C_mul]
        rw [hd_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_C, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      simp_rw [hderiv_k, intervalIntegral.integral_const_mul]
      have hsub := intervalIntegral.integral_comp_mul_add
        (f := fun s ↦ ((Polynomial.jacobiPoly ℝ 0 0 k.1).derivative.eval s) ^ 2)
        (a := meshNode a b N j.1) (b := meshNode a b N (j.1 + 1)) (hc := hdx2) (d := β)
      have ha_map : γ * meshNode a b N j.1 + β = -1 := by
        dsimp only [γ, β]; field_simp [hdx.ne']; ring
      have hb_map : γ * meshNode a b N (j.1 + 1) + β = 1 := by
        dsimp only [γ, β]; rw [meshNode_succ]; field_simp [hdx.ne']; ring
      rw [ha_map, hb_map, smul_eq_mul] at hsub
      rw [hsub]; dsimp only [γ]; field_simp [hdx.ne']
    · intro k _
      exact (((dgCellLegendrePoly a b N j k.1).derivative.continuous).pow 2).intervalIntegrable _ _
  rw [hsum_int, hsum_α, mul_comm] at hmono; exact hmono

/-! ### 2. $L^2$ Orthogonal Projection `dgL2Proj` and Cellwise Approximation -/

lemma intervalIntegrable_on_cell_of_ab {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {u : ℝ → ℝ} (hu : IntervalIntegrable u volume a b) (j : Fin N) :
    IntervalIntegrable u volume (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
  have hmono := (strictMono_meshNode hab hN).monotone
  have ha : a ≤ meshNode a b N j.1 := by simpa [meshNode_zero] using hmono (Nat.zero_le j.1)
  have hb : meshNode a b N (j.1 + 1) ≤ b := by
    simpa [meshNode_self a b hN] using hmono (Nat.succ_le_of_lt j.2)
  have hlt := (meshNode_lt_succ hab hN j.1).le
  refine hu.mono_set ?_
  rw [Set.uIcc_of_le hlt, Set.uIcc_of_le hab.le]
  exact Set.Icc_subset_Icc ha hb

lemma intervalIntegrable_mul_dgSpace_on_cell {a b : ℝ} (hab : a < b) {N p : ℕ}
    (j : Fin N) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u volume (meshNode a b N j.1) (meshNode a b N (j.1 + 1)))
    (hv : v ∈ dgSpace a b N p) :
    IntervalIntegrable (fun x ↦ u x * v x) volume
      (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
  have h1 : IntervalIntegrable (fun x ↦ u x * (cellPoly hv j).eval x) volume
      (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) :=
    hu.mul_continuousOn (cellPoly hv j).continuous.continuousOn
  have hlt := meshNode_lt_succ hab j.pos j.1
  refine h1.congr_uIoo fun x hx ↦ ?_
  rw [Set.uIoo_of_le hlt.le] at hx
  rw [eqOn_cellPoly hv j hx]

lemma intervalIntegrable_mul_dgSpace {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    {u v : ℝ → ℝ} (hu : IntervalIntegrable u volume a b) (hv : v ∈ dgSpace a b N p) :
    IntervalIntegrable (fun x ↦ u x * v x) volume a b := by
  have h := IntervalIntegrable.trans_iterate_Ico (Nat.zero_le N) fun k hk ↦
    intervalIntegrable_mul_dgSpace_on_cell hab ⟨k, hk.2⟩
      (intervalIntegrable_on_cell_of_ab hab hN hu ⟨k, hk.2⟩) hv
  simpa [meshNode_zero, meshNode_self a b hN] using h

/-- Orthogonal $L^2([a, b])$ projection onto `periodicDGSpace a b N p` defined via the orthonormal
Legendre modal basis `dgModalBasisFun`. -/
def dgL2Proj {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ) (u₀ : ℝ → ℝ) :
    periodicDGSpace a b N p :=
  dgModalEquiv hab hN p (WithLp.toLp 2 fun idx ↦
    ∫ x in a..b, u₀ x * dgModalBasisFun a b N p hN idx x)

/-- Definitional unfolding of `dgL2Proj`. -/
lemma dgL2Proj_def {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ) (u₀ : ℝ → ℝ) :
    dgL2Proj hab hN p u₀ = dgModalEquiv hab hN p (WithLp.toLp 2 fun idx ↦
      ∫ x in a..b, u₀ x * dgModalBasisFun a b N p hN idx x) := rfl

/-- Pointwise evaluation of `dgL2Proj`. -/
@[grind =]
theorem dgL2Proj_apply {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ)
    (u₀ : ℝ → ℝ) (x : ℝ) :
    (dgL2Proj hab hN p u₀ : ℝ → ℝ) x =
      ∑ idx : Fin (N * (p + 1)),
        (∫ y in a..b, u₀ y * dgModalBasisFun a b N p hN idx y) *
          dgModalBasisFun a b N p hN idx x := by
  simp [dgL2Proj]

/-- `dgL2Proj` acts as the identity on `periodicDGSpace a b N p`. -/
@[simp]
theorem dgL2Proj_eq_self {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ)
    (v : periodicDGSpace a b N p) :
    dgL2Proj hab hN p (v : ℝ → ℝ) = v :=
  (dgModalEquiv hab hN p).right_inv v

/-- Global $L^2([a, b])$ orthogonality of `u₀ - dgL2Proj hab hN p u₀` to every element of
`periodicDGSpace a b N p`. -/
theorem integral_sub_dgL2Proj_mul_eq_zero {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) {u₀ : ℝ → ℝ} (hu₀ : IntervalIntegrable u₀ volume a b)
    {v : ℝ → ℝ} (hv : v ∈ periodicDGSpace a b N p) :
    (∫ x in a..b, (u₀ x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) * v x) = 0 := by
  let c₀ : EuclideanSpace ℝ (Fin (N * (p + 1))) :=
    WithLp.toLp 2 fun idx ↦ ∫ x in a..b, u₀ x * dgModalBasisFun a b N p hN idx x
  let d : EuclideanSpace ℝ (Fin (N * (p + 1))) := (dgModalEquiv hab hN p).symm ⟨v, hv⟩
  have hv_eq : (dgModalEquiv hab hN p d : ℝ → ℝ) = v :=
    congrArg Subtype.val ((dgModalEquiv hab hN p).apply_symm_apply ⟨v, hv⟩)
  have hint1 : IntervalIntegrable (fun x ↦ u₀ x * v x) volume a b :=
    intervalIntegrable_mul_dgSpace hab hN hu₀ hv.2
  have hint2 : IntervalIntegrable
      (fun x ↦ (dgL2Proj hab hN p u₀ : ℝ → ℝ) x * v x) volume a b :=
    intervalIntegrable_dgSpace_mul hab hN (dgL2Proj hab hN p u₀).2.2 hv.2
  have hsub : (fun x ↦ (u₀ x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) * v x) =
      fun x ↦ u₀ x * v x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x * v x := by ext x; ring
  rw [hsub, intervalIntegral.integral_sub hint1 hint2]
  have hrhs : (∫ x in a..b, (dgL2Proj hab hN p u₀ : ℝ → ℝ) x * v x) = inner ℝ c₀ d := by
    rw [← hv_eq, dgL2Proj_def, integral_dgModalEquiv_mul hab hN p c₀ d]
  have hlhs : (∫ x in a..b, u₀ x * v x) = inner ℝ c₀ d := by
    have hfun : (fun x ↦ u₀ x * v x) = fun x ↦ ∑ idx : Fin (N * (p + 1)),
        d idx * (u₀ x * dgModalBasisFun a b N p hN idx x) := by
      ext x
      rw [← hv_eq, dgModalEquiv_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [c₀, dotProduct]
    · intro idx _
      exact (intervalIntegrable_mul_dgSpace hab hN hu₀
        (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2).const_mul _
  rw [hlhs, hrhs, sub_self]

/-- Cellwise $L^2(I_j)$ orthogonality of `u₀ - dgL2Proj hab hN p u₀` to every polynomial
$Q \in \mathbb{P}_p$. -/
theorem cell_integral_sub_dgL2Proj_mul_poly_eq_zero {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) {u₀ : ℝ → ℝ} (hu₀ : IntervalIntegrable u₀ volume a b) (j : Fin N)
    {Q : ℝ[X]} (hQ : Q ∈ Polynomial.degreeLE ℝ p) :
    (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (u₀ x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) * Q.eval x) = 0 := by
  let v := periodicCellFun a b hN (fun i ↦ if i = j then Q else 0)
  have hv : v ∈ periodicDGSpace a b N p := periodicCellFun_mem_periodicDGSpace hab hN fun i ↦ by
    split_ifs with hi
    · exact hQ
    · exact Submodule.zero_mem _
  have hcell_v : ∀ i : Fin N, cellPoly hv.2 i = if i = j then Q else 0 := fun i ↦
    cellPoly_unique hab hv.2 i fun x hx ↦
      eqOn_periodicCellFun_meshCellIco hab hN _ i (meshCellOpen_subset_meshCellIco a b N i hx)
  have h0 := integral_sub_dgL2Proj_mul_eq_zero hab hN p hu₀ hv
  have hint_diff : IntervalIntegrable (fun x ↦ u₀ x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x)
      volume a b := by
    have h1 := intervalIntegrable_dgSpace_mul hab hN (dgL2Proj hab hN p u₀).2.2
      (show (fun _ : ℝ ↦ (1 : ℝ)) ∈ dgSpace a b N 0 from fun _ ↦
        ⟨1, Polynomial.mem_degreeLE.mpr (by simp), fun _ _ ↦ by simp⟩)
    simpa using hu₀.sub h1
  have hint_prod : IntervalIntegrable
      (fun x ↦ (u₀ x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) * v x) volume a b :=
    intervalIntegrable_mul_dgSpace hab hN hint_diff hv.2
  rw [intervalIntegral_add_cells a b hN
    (fun i ↦ intervalIntegrable_on_cell_of_ab hab hN hint_prod i)] at h0
  rw [Finset.sum_eq_single j] at h0
  · rw [intervalIntegral_eq_eval_cellPoly hab hv.2 j
      (fun x y ↦ (u₀ x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) * y), hcell_v j] at h0
    simpa using h0
  · intro i _ hij
    rw [intervalIntegral_eq_eval_cellPoly hab hv.2 i
      (fun x y ↦ (u₀ x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) * y), hcell_v i]
    simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Global $L^2([a, b])$ contraction of `dgL2Proj`:
$\int_a^b (\Pi_h u_0(x))^2\,dx \le \int_a^b u_0(x)^2\,dx$. -/
theorem integral_dgL2Proj_sq_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ)
    {u₀ : ℝ → ℝ} (hu₀ : IntervalIntegrable u₀ volume a b)
    (hu₀_sq : IntervalIntegrable (fun x ↦ (u₀ x) ^ 2) volume a b) :
    (∫ x in a..b, ((dgL2Proj hab hN p u₀ : ℝ → ℝ) x) ^ 2) ≤ ∫ x in a..b, (u₀ x) ^ 2 := by
  let q : ℝ → ℝ := (dgL2Proj hab hN p u₀ : ℝ → ℝ)
  have hq_mem : q ∈ periodicDGSpace a b N p := (dgL2Proj hab hN p u₀).2
  have hq_sq : IntervalIntegrable (fun x ↦ (q x) ^ 2) volume a b := by
    simpa [sq] using intervalIntegrable_dgSpace_mul hab hN hq_mem.2 hq_mem.2
  have huq : IntervalIntegrable (fun x ↦ u₀ x * q x) volume a b :=
    intervalIntegrable_mul_dgSpace hab hN hu₀ hq_mem.2
  have horth := integral_sub_dgL2Proj_mul_eq_zero hab hN p hu₀ hq_mem
  have hdiff_sq : IntervalIntegrable (fun x ↦ (u₀ x - q x) ^ 2) volume a b := by
    have hfn : (fun x ↦ (u₀ x - q x) ^ 2) =
        fun x ↦ ((u₀ x) ^ 2 - 2 * (u₀ x * q x)) + (q x) ^ 2 := by ext x; ring
    rw [hfn]; exact (hu₀_sq.sub (huq.const_mul 2)).add hq_sq
  have hpyth : (∫ x in a..b, (u₀ x) ^ 2) =
      (∫ x in a..b, (u₀ x - q x) ^ 2) + ∫ x in a..b, (q x) ^ 2 := by
    have hfn : (fun x ↦ (u₀ x) ^ 2) =
        fun x ↦ ((u₀ x - q x) ^ 2 + 2 * ((u₀ x - q x) * q x)) + (q x) ^ 2 := by ext x; ring
    have horth_int : IntervalIntegrable (fun x ↦ (u₀ x - q x) * q x) volume a b := by
      have hf2 : (fun x ↦ (u₀ x - q x) * q x) = fun x ↦ u₀ x * q x - (q x) ^ 2 := by ext x; ring
      rw [hf2]; exact huq.sub hq_sq
    rw [hfn, intervalIntegral.integral_add (hdiff_sq.add (horth_int.const_mul 2)) hq_sq,
      intervalIntegral.integral_add hdiff_sq (horth_int.const_mul 2),
      intervalIntegral.integral_const_mul, horth, mul_zero, add_zero]
  have hnn : 0 ≤ ∫ x in a..b, (u₀ x - q x) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun x _ ↦ sq_nonneg (u₀ x - q x)
  change (∫ x in a..b, (q x) ^ 2) ≤ _; rw [hpyth]; linarith

lemma cell_integral_sub_dgL2Proj_sq_le_poly {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) {u₀ : ℝ → ℝ} (hu₀ : Continuous u₀) (j : Fin N)
    {Q : ℝ[X]} (hQ : Q ∈ Polynomial.degreeLE ℝ p) :
    (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (u₀ x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) ^ 2) ≤
    (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (u₀ x - Q.eval x) ^ 2) ∧
    (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (Q.eval x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) ^ 2) ≤
    (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (u₀ x - Q.eval x) ^ 2) := by
  let P_j : ℝ[X] := cellPoly (dgL2Proj hab hN p u₀).2.2 j
  have hR_deg : Q - P_j ∈ Polynomial.degreeLE ℝ p :=
    Submodule.sub_mem _ hQ (cellPoly_mem_degreeLE _ j)
  have horth := cell_integral_sub_dgL2Proj_mul_poly_eq_zero hab hN p
    (hu₀.intervalIntegrable a b) j hR_deg
  have horth_P : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (u₀ x - P_j.eval x) * (Q.eval x - P_j.eval x)) = 0 := by
    have hcongr := intervalIntegral_eq_eval_cellPoly hab (dgL2Proj hab hN p u₀).2.2 j
      (fun x y ↦ (u₀ x - y) * (Q - P_j).eval x)
    simp only [Polynomial.eval_sub] at hcongr horth; exact hcongr.symm.trans horth
  rw [intervalIntegral_eq_eval_cellPoly hab (dgL2Proj hab hN p u₀).2.2 j
      (fun x y ↦ (u₀ x - y) ^ 2),
    intervalIntegral_eq_eval_cellPoly hab (dgL2Proj hab hN p u₀).2.2 j
      (fun x y ↦ (Q.eval x - y) ^ 2)]
  have hpyth : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (u₀ x - Q.eval x) ^ 2) =
      (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (u₀ x - P_j.eval x) ^ 2) +
      (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (Q.eval x - P_j.eval x) ^ 2) := by
    have hfn : (fun x ↦ (u₀ x - Q.eval x) ^ 2) = fun x ↦
        ((u₀ x - P_j.eval x) ^ 2 - 2 * ((u₀ x - P_j.eval x) * (Q.eval x - P_j.eval x))) +
          (Q.eval x - P_j.eval x) ^ 2 := by ext x; ring
    have hc1 : Continuous (fun x ↦ (u₀ x - P_j.eval x) ^ 2) := (hu₀.sub P_j.continuous).pow 2
    have hc2 : Continuous (fun x ↦ (u₀ x - P_j.eval x) * (Q.eval x - P_j.eval x)) :=
      (hu₀.sub P_j.continuous).mul (Q.continuous.sub P_j.continuous)
    have hc3 : Continuous (fun x ↦ (Q.eval x - P_j.eval x) ^ 2) :=
      (Q.continuous.sub P_j.continuous).pow 2
    rw [hfn, intervalIntegral.integral_add
      ((hc1.intervalIntegrable _ _).sub ((hc2.intervalIntegrable _ _).const_mul 2))
      (hc3.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
        ((hc2.intervalIntegrable _ _).const_mul 2),
      intervalIntegral.integral_const_mul, horth_P, mul_zero, sub_zero]
  have hlt := (meshNode_lt_succ hab hN j.1).le
  have hnn1 : 0 ≤ ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (u₀ x - P_j.eval x) ^ 2 :=
    intervalIntegral.integral_nonneg hlt fun x _ ↦ sq_nonneg (u₀ x - P_j.eval x)
  have hnn2 : 0 ≤ ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (Q.eval x - P_j.eval x) ^ 2 :=
    intervalIntegral.integral_nonneg hlt fun x _ ↦ sq_nonneg (Q.eval x - P_j.eval x)
  exact ⟨by linarith, by linarith⟩

/-- $O(h^{p+1})$ $L^2([a, b])$ approximation bound for `dgL2Proj` on $u_0 \in C^{p+1}(\mathbb{R})$:
$\int_a^b (u_0(x) - \Pi_h u_0(x))^2\,dx \le h^{2p+2} \int_a^b (u_0^{(p+1)}(x))^2\,dx$. -/
theorem integral_sub_dgL2Proj_sq_le_of_contDiff {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) {u₀ : ℝ → ℝ} (hu₀ : ContDiff ℝ ((p + 1 : ℕ)) u₀) :
    (∫ x in a..b, (u₀ x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) ^ 2) ≤
      (meshWidth a b N) ^ (2 * p + 2) * ∫ x in a..b, (iteratedDeriv (p + 1) u₀ x) ^ 2 := by
  have hdx : 0 < meshWidth a b N := meshWidth_pos hab hN
  have hcd_iter : Continuous (fun x ↦ (iteratedDeriv (p + 1) u₀ x) ^ 2) :=
    (hu₀.continuous_iteratedDeriv (p + 1) (by exact_mod_cast le_rfl)).pow 2
  have hint_cell : ∀ j : Fin N, IntervalIntegrable
      (fun x ↦ (u₀ x - (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) ^ 2) volume
      (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := fun j ↦ by
    let P_j := cellPoly (dgL2Proj hab hN p u₀).2.2 j
    have hc : Continuous (fun x ↦ (u₀ x - P_j.eval x) ^ 2) :=
      (hu₀.continuous.sub P_j.continuous).pow 2
    have hlt := meshNode_lt_succ hab hN j.1
    refine (hc.intervalIntegrable _ _).congr_uIoo fun x hx ↦ ?_
    rw [Set.uIoo_of_le hlt.le] at hx; rw [eqOn_cellPoly (dgL2Proj hab hN p u₀).2.2 j hx]
  rw [intervalIntegral_add_cells a b hN hint_cell,
    intervalIntegral_add_cells a b hN (fun j ↦ hcd_iter.intervalIntegrable _ _), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hbest := (cell_integral_sub_dgL2Proj_sq_le_poly hab hN p hu₀.continuous j
    (cellTaylorPoly_mem_degreeLE p u₀ (meshNode a b N j.1))).1
  have htay := integral_sub_cellTaylorPoly_sq_le p hu₀ hdx.le (x₀ := meshNode a b N j.1)
  rw [← meshNode_succ] at htay; exact hbest.trans htay

lemma cell_traces_sub_dgL2Proj_sq_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) {w : ℝ → ℝ} (hw : ContDiff ℝ ((p + 1 : ℕ)) w) (j : Fin N) :
    (w (meshNode a b N j.1) -
        rightTrace (dgL2Proj hab hN p w : ℝ → ℝ) (meshNode a b N j.1)) ^ 2 ≤
      (2 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2)) * (meshWidth a b N) ^ (2 * p + 1) *
        (∫ ξ in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
          (iteratedDeriv (p + 1) w ξ) ^ 2) ∧
    (w (meshNode a b N (j.1 + 1)) -
        leftTrace (dgL2Proj hab hN p w : ℝ → ℝ) (meshNode a b N (j.1 + 1))) ^ 2 ≤
      (2 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2)) * (meshWidth a b N) ^ (2 * p + 1) *
        (∫ ξ in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
          (iteratedDeriv (p + 1) w ξ) ^ 2) := by
  have hdx : 0 < meshWidth a b N := meshWidth_pos hab hN
  let T_j := cellTaylorPoly p w (meshNode a b N j.1)
  let P_j := cellPoly (dgL2Proj hab hN p w).2.2 j
  have hR_deg : T_j - P_j ∈ Polynomial.degreeLE ℝ p :=
    Submodule.sub_mem _ (cellTaylorPoly_mem_degreeLE p w _)
      (cellPoly_mem_degreeLE (dgL2Proj hab hN p w).2.2 j)
  have hinv := sq_eval_poly_endpoints_le hab hN hR_deg j
  have hproj_le := (cell_integral_sub_dgL2Proj_sq_le_poly hab hN p hw.continuous j
    (cellTaylorPoly_mem_degreeLE p w (meshNode a b N j.1))).2
  have htay_int := integral_sub_cellTaylorPoly_sq_le p hw hdx.le (x₀ := meshNode a b N j.1)
  rw [← meshNode_succ] at htay_int
  let J_cell : ℝ := ∫ ξ in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
    (iteratedDeriv (p + 1) w ξ) ^ 2
  have hR_int : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      ((T_j - P_j).eval x) ^ 2) ≤ (meshWidth a b N) ^ (2 * p + 2) * J_cell := by
    have hcongr := intervalIntegral_eq_eval_cellPoly hab (dgL2Proj hab hN p w).2.2 j
      (fun x y ↦ (T_j.eval x - y) ^ 2)
    have h1 : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), ((T_j - P_j).eval x) ^ 2) =
        ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
          (T_j.eval x - (dgL2Proj hab hN p w : ℝ → ℝ) x) ^ 2 := by
      rw [hcongr]
      exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [P_j]; rw [Polynomial.eval_sub]
    rw [h1]; exact hproj_le.trans htay_int
  have hpow_div : (((p + 1 : ℕ) : ℝ) ^ 2 / meshWidth a b N) *
      ((meshWidth a b N) ^ (2 * p + 2) * J_cell) =
      ((p + 1 : ℕ) : ℝ) ^ 2 * (meshWidth a b N) ^ (2 * p + 1) * J_cell := by
    rw [pow_succ (meshWidth a b N) (2 * p + 1)]; field_simp [hdx.ne']
  rw [rightTrace_meshNode_eq_cellPoly hab (dgL2Proj hab hN p w).2.2 j,
    leftTrace_meshNode_succ_eq_cellPoly hab (dgL2Proj hab hN p w).2.2 j]
  constructor
  · have hT0 : T_j.eval (meshNode a b N j.1) = w (meshNode a b N j.1) :=
      cellTaylorPoly_eval_self p w _
    have h1 := hinv.1.trans (mul_le_mul_of_nonneg_left hR_int (by positivity))
    rw [hpow_div, Polynomial.eval_sub, hT0] at h1
    change (w (meshNode a b N j.1) - P_j.eval (meshNode a b N j.1)) ^ 2 ≤ _
    have hJ0 : 0 ≤ J_cell := intervalIntegral.integral_nonneg
      (meshNode_lt_succ hab hN j.1).le fun ξ _ ↦ sq_nonneg (iteratedDeriv (p + 1) w ξ)
    have hnonneg : 0 ≤ (meshWidth a b N) ^ (2 * p + 1) * J_cell := by positivity
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) ^ 2) hnonneg]
  · have htay_pt := sq_sub_cellTaylorPoly_le p hw hdx.le (x₀ := meshNode a b N j.1)
      (x := meshNode a b N (j.1 + 1)) ⟨(meshNode_lt_succ hab hN j.1).le, by rw [meshNode_succ]⟩
    rw [← meshNode_succ] at htay_pt
    have h2 := hinv.2.trans (mul_le_mul_of_nonneg_left hR_int (by positivity))
    rw [hpow_div, Polynomial.eval_sub] at h2
    have hsq : 0 ≤ ((w (meshNode a b N (j.1 + 1)) - T_j.eval (meshNode a b N (j.1 + 1))) -
        (T_j.eval (meshNode a b N (j.1 + 1)) - P_j.eval (meshNode a b N (j.1 + 1)))) ^ 2 :=
      sq_nonneg _
    change (w (meshNode a b N (j.1 + 1)) - P_j.eval (meshNode a b N (j.1 + 1))) ^ 2 ≤
      2 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2) * (meshWidth a b N) ^ (2 * p + 1) * J_cell
    linarith

lemma cell_deriv_sub_dgL2Proj_sq_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) {w : ℝ → ℝ} (hw : ContDiff ℝ ((p + 1 : ℕ)) w) (j : Fin N) :
    (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (deriv w x - (cellPoly (dgL2Proj hab hN p w).2.2 j).derivative.eval x) ^ 2) ≤
      (2 * (1 + legendreDerivConst p)) * (meshWidth a b N) ^ (2 * p) *
        ∫ ξ in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
          (iteratedDeriv (p + 1) w ξ) ^ 2 := by
  have hdx : 0 < meshWidth a b N := meshWidth_pos hab hN
  let T_j := cellTaylorPoly p w (meshNode a b N j.1)
  let P_j := cellPoly (dgL2Proj hab hN p w).2.2 j
  let J_cell : ℝ := ∫ ξ in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
    (iteratedDeriv (p + 1) w ξ) ^ 2
  have hT_deriv_int : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (deriv w x - T_j.derivative.eval x) ^ 2) ≤ (meshWidth a b N) ^ (2 * p) * J_cell := by
    rcases p with _ | m
    · have hT0 : T_j.derivative = 0 := by simp [T_j, cellTaylorPoly]
      simp only [hT0, Polynomial.eval_zero, sub_zero, Nat.mul_zero, pow_zero, one_mul, J_cell,
        zero_add, iteratedDeriv_one]; exact le_rfl
    · have hw_succ : ContDiff ℝ ((m + 1 : ℕ) + 1) w := by simpa using hw
      have hdw : ContDiff ℝ ((m + 1 : ℕ)) (deriv w) :=
        ((contDiff_succ_iff_deriv (n := m + 1)).mp hw_succ).2.2
      rw [cellTaylorPoly_derivative_succ m w (meshNode a b N j.1)]
      have ht := integral_sub_cellTaylorPoly_sq_le m hdw hdx.le (x₀ := meshNode a b N j.1)
      rw [← meshNode_succ, show 2 * m + 2 = 2 * (m + 1) by ring] at ht
      have hiter : ∀ ξ : ℝ, iteratedDeriv (m + 1) (deriv w) ξ = iteratedDeriv (m + 2) w ξ :=
        fun ξ ↦ (congrFun (iteratedDeriv_succ' (f := w) (n := m + 1)) ξ).symm
      simp_rw [hiter] at ht; exact ht
  have hR_deg : T_j - P_j ∈ Polynomial.degreeLE ℝ p :=
    Submodule.sub_mem _ (cellTaylorPoly_mem_degreeLE p w _)
      (cellPoly_mem_degreeLE (dgL2Proj hab hN p w).2.2 j)
  have hmarkov := integral_poly_derivative_sq_le hab hN hR_deg j
  have hproj_le := (cell_integral_sub_dgL2Proj_sq_le_poly hab hN p hw.continuous j
    (cellTaylorPoly_mem_degreeLE p w (meshNode a b N j.1))).2
  have htay_int := integral_sub_cellTaylorPoly_sq_le p hw hdx.le (x₀ := meshNode a b N j.1)
  rw [← meshNode_succ] at htay_int
  have hR_int : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      ((T_j - P_j).eval x) ^ 2) ≤ (meshWidth a b N) ^ (2 * p + 2) * J_cell := by
    have hcongr := intervalIntegral_eq_eval_cellPoly hab (dgL2Proj hab hN p w).2.2 j
      (fun x y ↦ (T_j.eval x - y) ^ 2)
    have h1 : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), ((T_j - P_j).eval x) ^ 2) =
        ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
          (T_j.eval x - (dgL2Proj hab hN p w : ℝ → ℝ) x) ^ 2 := by
      rw [hcongr]
      exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [P_j]; rw [Polynomial.eval_sub]
    rw [h1]; exact hproj_le.trans htay_int
  have hR_deriv_int : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (T_j.derivative.eval x - P_j.derivative.eval x) ^ 2) ≤
      legendreDerivConst p * (meshWidth a b N) ^ (2 * p) * J_cell := by
    have heq : (fun x ↦ (T_j.derivative.eval x - P_j.derivative.eval x) ^ 2) =
        fun x ↦ ((T_j - P_j).derivative.eval x) ^ 2 := by
      ext x; rw [Polynomial.derivative_sub, Polynomial.eval_sub]
    rw [heq]
    have h1 := hmarkov.trans (mul_le_mul_of_nonneg_left hR_int
      (div_nonneg (legendreDerivConst_nonneg p) (sq_nonneg _)))
    have halg : (legendreDerivConst p / (meshWidth a b N) ^ 2) *
        ((meshWidth a b N) ^ (2 * p + 2) * J_cell) =
        legendreDerivConst p * (meshWidth a b N) ^ (2 * p) * J_cell := by
      rw [pow_add (meshWidth a b N) (2 * p) 2]; field_simp [pow_ne_zero 2 hdx.ne']
    rwa [halg] at h1
  have hcd_w : Continuous (deriv w) := by
    have hw1 : ContDiff ℝ ((0 : ℕ) + 1) w :=
      hw.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p))
    exact (contDiff_succ_iff_deriv (n := 0)).mp hw1 |>.2.2.continuous
  have hlt := (meshNode_lt_succ hab hN j.1).le
  have hc_lhs : Continuous (fun x ↦ (deriv w x - P_j.derivative.eval x) ^ 2) :=
    (hcd_w.sub P_j.derivative.continuous).pow 2
  have hc_1 : Continuous (fun x ↦ (deriv w x - T_j.derivative.eval x) ^ 2) :=
    (hcd_w.sub T_j.derivative.continuous).pow 2
  have hc_2 : Continuous (fun x ↦ (T_j.derivative.eval x - P_j.derivative.eval x) ^ 2) :=
    (T_j.derivative.continuous.sub P_j.derivative.continuous).pow 2
  have hmono : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (deriv w x - P_j.derivative.eval x) ^ 2) ≤
      2 * (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        (deriv w x - T_j.derivative.eval x) ^ 2) +
      2 * (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        (T_j.derivative.eval x - P_j.derivative.eval x) ^ 2) := by
    have h2 : IntervalIntegrable (fun x ↦ 2 * (deriv w x - T_j.derivative.eval x) ^ 2 +
        2 * (T_j.derivative.eval x - P_j.derivative.eval x) ^ 2) volume
        (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) :=
      ((hc_1.intervalIntegrable _ _).const_mul 2).add ((hc_2.intervalIntegrable _ _).const_mul 2)
    have hm := intervalIntegral.integral_mono_on (μ := volume) hlt (hc_lhs.intervalIntegrable _ _)
      h2 fun x _ ↦ by
        have hsq : 0 ≤ ((deriv w x - T_j.derivative.eval x) -
            (T_j.derivative.eval x - P_j.derivative.eval x)) ^ 2 := sq_nonneg _
        linarith
    rwa [intervalIntegral.integral_add ((hc_1.intervalIntegrable _ _).const_mul 2)
      ((hc_2.intervalIntegrable _ _).const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  change (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
    (deriv w x - P_j.derivative.eval x) ^ 2) ≤
    2 * (1 + legendreDerivConst p) * (meshWidth a b N) ^ (2 * p) * J_cell
  linarith

/-! ### 3. Semi-Discrete Linear Advection DG Solutions and Modal Trajectory ODE -/

/-- Semi-discrete discontinuous Galerkin solution predicate for the linear advection equation
$u_t + (c u)_x = 0$ on $[a, b] \times [0, T]$ with $(b - a)$-periodic boundary conditions,
Lax–Friedrichs upwind flux $\alpha = |c|$, and $L^2$-projected initial condition
$u_h(\cdot, 0) = \Pi_h u_0$. -/
def IsSemiDiscreteLinearDGSolution (c a b : ℝ) (hab : a < b) (N : ℕ) (hN : 0 < N)
    (p : ℕ) (T : ℝ) (u₀ : ℝ → ℝ) (u_h : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ T ∧ (∀ x : ℝ, u_h x 0 = (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) ∧
  ∃ du_h : ℝ → ℝ → ℝ, ∀ t ∈ Set.Icc 0 T,
    (∀ x : ℝ, HasDerivAt (fun s ↦ u_h x s) (du_h x t) t) ∧
    SatisfiesDGWeakForm (fun w ↦ c * w) |c| a b N p (fun x ↦ u_h x t) (fun x ↦ du_h x t)

/-- Definitional unfolding of `IsSemiDiscreteLinearDGSolution`. -/
lemma isSemiDiscreteLinearDGSolution_def (c a b : ℝ) (hab : a < b) (N : ℕ) (hN : 0 < N)
    (p : ℕ) (T : ℝ) (u₀ : ℝ → ℝ) (u_h : ℝ → ℝ → ℝ) :
    IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h =
      (0 ≤ T ∧ (∀ x : ℝ, u_h x 0 = (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) ∧
        ∃ du_h : ℝ → ℝ → ℝ, ∀ t ∈ Set.Icc 0 T,
          (∀ x : ℝ, HasDerivAt (fun s ↦ u_h x s) (du_h x t) t) ∧
          SatisfiesDGWeakForm (fun w ↦ c * w) |c| a b N p
            (fun x ↦ u_h x t) (fun x ↦ du_h x t)) := rfl

/-- Characterization of `IsSemiDiscreteLinearDGSolution`. -/
@[simp, grind =]
theorem isSemiDiscreteLinearDGSolution_iff {c a b : ℝ} {hab : a < b} {N : ℕ} {hN : 0 < N}
    {p : ℕ} {T : ℝ} {u₀ : ℝ → ℝ} {u_h : ℝ → ℝ → ℝ} :
    IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h ↔
      0 ≤ T ∧ (∀ x : ℝ, u_h x 0 = (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) ∧
      ∃ du_h : ℝ → ℝ → ℝ, ∀ t ∈ Set.Icc 0 T,
        (∀ x : ℝ, HasDerivAt (fun s ↦ u_h x s) (du_h x t) t) ∧
        SatisfiesDGWeakForm (fun w ↦ c * w) |c| a b N p
          (fun x ↦ u_h x t) (fun x ↦ du_h x t) := Iff.rfl

private def modalUnit (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ if j = i then 1 else 0

lemma hasDerivAt_euclidean_coord {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {df : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hf : HasDerivAt f df t) (idx : Fin n) :
    HasDerivAt (fun s ↦ (f s) idx) (df idx) t := by
  have heq : ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ v (modalUnit n idx) = v idx := fun v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [modalUnit, dotProduct]
  simpa [heq] using hf.inner ℝ (hasDerivAt_const t (modalUnit n idx))

lemma hasDerivAt_euclidean_of_coord {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {df : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hf : ∀ idx : Fin n, HasDerivAt (fun s ↦ (f s) idx) (df idx) t) :
    HasDerivAt f df t := by
  have hexp : ∀ v : EuclideanSpace ℝ (Fin n), v = ∑ idx : Fin n, v idx • modalUnit n idx :=
    fun v ↦ by ext j; simp [modalUnit]
  have hsum : HasDerivAt (fun s ↦ ∑ idx : Fin n, (f s) idx • modalUnit n idx)
      (∑ idx : Fin n, df idx • modalUnit n idx) t :=
    HasDerivAt.fun_sum fun idx (_ : idx ∈ Finset.univ) ↦ (hf idx).smul_const (modalUnit n idx)
  simpa [← hexp] using hsum

private def cellSampleNode (a b : ℝ) (N p : ℕ) (j : Fin N) (m : Fin (p + 1)) : ℝ :=
  meshNode a b N j.1 + (((m.1 : ℝ) + 1) / ((p : ℝ) + 2)) * meshWidth a b N

private lemma cellSampleNode_mem_open {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    (j : Fin N) (m : Fin (p + 1)) :
    cellSampleNode a b N p j m ∈ meshCellOpen a b N j := by
  have hdx : 0 < meshWidth a b N := meshWidth_pos hab hN
  have hm_lt : (m.1 : ℝ) + 1 < (p : ℝ) + 2 := by exact_mod_cast Nat.succ_lt_succ m.2
  have hq0 : 0 < ((m.1 : ℝ) + 1) / ((p : ℝ) + 2) := by positivity
  have hq1 : ((m.1 : ℝ) + 1) / ((p : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr hm_lt
  rw [meshCellOpen_def, Set.mem_Ioo, meshNode_succ]; dsimp only [cellSampleNode]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma injOn_cellSampleNode {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N) (j : Fin N) :
    Set.InjOn (cellSampleNode a b N p j) (Finset.univ : Finset (Fin (p + 1))) := by
  have hdx : 0 < meshWidth a b N := meshWidth_pos hab hN
  intro m₁ _ m₂ _ heq; dsimp only [cellSampleNode] at heq
  have h1 := mul_right_cancel₀ hdx.ne' (add_left_cancel heq)
  have h2 := (div_left_inj₀ (by positivity : ((p : ℝ) + 2) ≠ 0)).mp h1
  exact Fin.ext (Nat.cast_injective (by linarith : (m₁.1 : ℝ) = (m₂.1 : ℝ)))

private def sampleToModalWeight (a b : ℝ) (N p : ℕ) (idx : Fin (N * (p + 1)))
    (m : Fin (p + 1)) : ℝ :=
  let jk := finProdFinEquiv.symm idx
  ∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
    (Lagrange.basis Finset.univ (cellSampleNode a b N p jk.1) m).eval x *
      (dgCellLegendrePoly a b N jk.1 jk.2.1).eval x

private lemma sampleToModal_eq_symm {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    {w : ℝ → ℝ} (hw : w ∈ periodicDGSpace a b N p) :
    (WithLp.toLp 2 fun idx : Fin (N * (p + 1)) ↦
      ∑ m : Fin (p + 1), sampleToModalWeight a b N p idx m *
        w (cellSampleNode a b N p (finProdFinEquiv.symm idx).1 m)) =
      (dgModalEquiv hab hN p).symm ⟨w, hw⟩ := by
  ext idx
  change (∑ m : Fin (p + 1), sampleToModalWeight a b N p idx m *
      w (cellSampleNode a b N p (finProdFinEquiv.symm idx).1 m)) =
    dgModalAnalysis hN p ⟨w, hw⟩ idx
  rw [dgModalAnalysis_eq]
  let jk := finProdFinEquiv.symm idx
  let P := cellPoly hw.2 jk.1
  have hP_deg : P.degree < ((Finset.univ : Finset (Fin (p + 1))).card : WithBot ℕ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.mem_degreeLE.mp (cellPoly_mem_degreeLE hw.2 jk.1)).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self p))
  have hlag := Lagrange.eq_interpolate (injOn_cellSampleNode hab hN jk.1) hP_deg
  have hval : ∀ m : Fin (p + 1), P.eval (cellSampleNode a b N p jk.1 m) =
      w (cellSampleNode a b N p jk.1 m) := fun m ↦
    (eqOn_cellPoly hw.2 jk.1 (cellSampleNode_mem_open hab hN jk.1 m)).symm
  have hm_basis := dgModalBasisFun_mem_periodicDGSpace hab hN idx
  rw [intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN hw.2 hm_basis.2,
    Finset.sum_eq_single jk.1]
  · have hcp := cellPoly_dgModalBasisFun hab hN idx jk.1
    simp only [jk, ↓reduceIte] at hcp; rw [hcp]
    change _ = ∫ x in (meshNode a b N jk.1.1)..(meshNode a b N (jk.1.1 + 1)),
      P.eval x * (dgCellLegendrePoly a b N jk.1 jk.2.1).eval x
    have hfn : (fun x ↦ P.eval x * (dgCellLegendrePoly a b N jk.1 jk.2.1).eval x) =
        fun x ↦ ∑ m : Fin (p + 1), w (cellSampleNode a b N p jk.1 m) *
          ((Lagrange.basis Finset.univ (cellSampleNode a b N p jk.1) m).eval x *
            (dgCellLegendrePoly a b N jk.1 jk.2.1).eval x) := by
      ext x; conv_lhs => rw [hlag]
      simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_mul, hval]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hfn, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, mul_comm]; rfl
    · intro m _
      exact (continuous_const.mul ((Lagrange.basis Finset.univ
        (cellSampleNode a b N p jk.1) m).continuous.mul
          (dgCellLegendrePoly a b N jk.1 jk.2.1).continuous)).intervalIntegrable _ _
  · intro i _ hij
    have hcp := cellPoly_dgModalBasisFun hab hN idx i
    simp only [jk, hij, ↓reduceIte] at hcp; rw [hcp]; simp
  · intro hj; exact absurd (Finset.mem_univ jk.1) hj

/-- Any solution of `IsSemiDiscreteLinearDGSolution` admits a differentiable Legendre modal
trajectory `cm : ℝ → EuclideanSpace ℝ (Fin (N * (p + 1)))` satisfying the modal ODE
`HasDerivAt cm (dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (cm t)) t` on `[0, T]`. -/
theorem exists_modal_trajectory_of_isSemiDiscreteLinearDGSolution
    {c a b : ℝ} {hab : a < b} {N : ℕ} {hN : 0 < N} {p : ℕ} {T : ℝ}
    {u₀ : ℝ → ℝ} {u_h : ℝ → ℝ → ℝ}
    (hsol : IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h) :
    ∃ cm : ℝ → EuclideanSpace ℝ (Fin (N * (p + 1))),
      cm 0 = dgModalAnalysis hN p (dgL2Proj hab hN p u₀) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, u_h x t = (dgModalEquiv hab hN p (cm t) : ℝ → ℝ) x) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivAt cm (dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (cm t)) t) := by
  rcases hsol with ⟨hT, hu0, du_h, hweak⟩
  let cm : ℝ → EuclideanSpace ℝ (Fin (N * (p + 1))) := fun s ↦ WithLp.toLp 2 fun idx ↦
    ∑ m : Fin (p + 1), sampleToModalWeight a b N p idx m *
      u_h (cellSampleNode a b N p (finProdFinEquiv.symm idx).1 m) s
  refine ⟨cm, ?_, ?_, ?_⟩
  · have hfun0 : (fun x ↦ u_h x 0) = (dgL2Proj hab hN p u₀ : ℝ → ℝ) := funext hu0
    have hmem0 : (fun x ↦ u_h x 0) ∈ periodicDGSpace a b N p := by
      rw [hfun0]; exact (dgL2Proj hab hN p u₀).2
    have hsub : (⟨fun x ↦ u_h x 0, hmem0⟩ : periodicDGSpace a b N p) = dgL2Proj hab hN p u₀ :=
      Subtype.ext hfun0
    dsimp only [cm]; rw [sampleToModal_eq_symm hab hN hmem0, hsub]; rfl
  · intro t ht x
    have hut : (fun y ↦ u_h y t) ∈ periodicDGSpace a b N p := (hweak t ht).2.1
    dsimp only [cm]; rw [sampleToModal_eq_symm hab hN hut]
    exact (congrFun (congrArg Subtype.val
      ((dgModalEquiv hab hN p).apply_symm_apply ⟨fun y ↦ u_h y t, hut⟩)) x).symm
  · intro t ht
    obtain ⟨hdt, hut_mem, hdut_mem, hwf⟩ := hweak t ht
    have hcmt : cm t = (dgModalEquiv hab hN p).symm ⟨fun y ↦ u_h y t, hut_mem⟩ :=
      sampleToModal_eq_symm hab hN hut_mem
    let dc : EuclideanSpace ℝ (Fin (N * (p + 1))) :=
      (dgModalEquiv hab hN p).symm ⟨fun y ↦ du_h y t, hdut_mem⟩
    have hdct : (WithLp.toLp 2 fun idx ↦ ∑ m : Fin (p + 1), sampleToModalWeight a b N p idx m *
        du_h (cellSampleNode a b N p (finProdFinEquiv.symm idx).1 m) t) = dc :=
      sampleToModal_eq_symm hab hN hdut_mem
    have hcm_deriv : HasDerivAt cm dc t := by
      refine hasDerivAt_euclidean_of_coord fun idx ↦ ?_
      rw [← hdct]; simp only [cm]
      exact HasDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦
        (hdt (cellSampleNode a b N p (finProdFinEquiv.symm idx).1 m)).const_mul
          (sampleToModalWeight a b N p idx m)
    have hu_eq : (dgModalEquiv hab hN p (cm t) : ℝ → ℝ) = fun y ↦ u_h y t := by
      rw [hcmt]; exact congrArg Subtype.val ((dgModalEquiv hab hN p).apply_symm_apply _)
    have hdu_eq : (dgModalEquiv hab hN p dc : ℝ → ℝ) = fun y ↦ du_h y t :=
      congrArg Subtype.val ((dgModalEquiv hab hN p).apply_symm_apply _)
    have hwf_modal : SatisfiesDGWeakForm (fun w ↦ c * w) |c| a b N p
        (dgModalEquiv hab hN p (cm t) : ℝ → ℝ) (dgModalEquiv hab hN p dc : ℝ → ℝ) := by
      rw [hu_eq, hdu_eq]; exact ⟨hut_mem, hdut_mem, hwf⟩
    have hdc_eq : dc = dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (cm t) :=
      (satisfiesDGWeakForm_dgModalEquiv_iff (continuous_const.mul continuous_id) hab hN p
        (cm t) dc).mp hwf_modal
    rwa [← hdc_eq]

/-- Conversely, any modal trajectory `cm : ℝ → EuclideanSpace ℝ (Fin (N * (p + 1)))` solving
`HasDerivAt cm (dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (cm t)) t` on `[0, T]` with
initial data `dgModalAnalysis hN p (dgL2Proj hab hN p u₀)` yields a semi-discrete DG
solution `u_h x s = (dgModalEquiv hab hN p (cm s) : ℝ → ℝ) x`. -/
theorem isSemiDiscreteLinearDGSolution_of_modal_trajectory
    {c a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (u₀ : ℝ → ℝ) {cm : ℝ → EuclideanSpace ℝ (Fin (N * (p + 1)))}
    (hcm0 : cm 0 = dgModalAnalysis hN p (dgL2Proj hab hN p u₀))
    (hcm_ode : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt cm (dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (cm t)) t) :
    IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀
      (fun x s ↦ (dgModalEquiv hab hN p (cm s) : ℝ → ℝ) x) := by
  refine ⟨hT, fun x ↦ ?_, fun x t ↦ (dgModalEquiv hab hN p
    (dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (cm t)) : ℝ → ℝ) x,
    fun t ht ↦ ⟨fun x ↦ ?_, ?_⟩⟩
  · dsimp only; rw [hcm0]
    exact congrFun (congrArg Subtype.val
      ((dgModalEquiv hab hN p).right_inv (dgL2Proj hab hN p u₀))) x
  · dsimp only; simp_rw [dgModalEquiv_apply]
    exact HasDerivAt.fun_sum fun idx (_ : idx ∈ Finset.univ) ↦
      (hasDerivAt_euclidean_coord (hcm_ode t ht) idx).mul_const
        (dgModalBasisFun a b N p hN idx x)
  · exact (satisfiesDGWeakForm_dgModalEquiv_iff (continuous_const.mul continuous_id)
      hab hN p (cm t) _).mpr rfl

/-- Predicate stating that `u` admits both left and right limits at every mesh node
`meshNode a b N k` (`k ≤ N`). -/
def HasMeshNodeTraces (a b : ℝ) (N : ℕ) (u : ℝ → ℝ) : Prop :=
  ∀ k ≤ N,
    Tendsto u (𝓝[<] (meshNode a b N k)) (𝓝 (leftTrace u (meshNode a b N k))) ∧
    Tendsto u (𝓝[>] (meshNode a b N k)) (𝓝 (rightTrace u (meshNode a b N k)))

lemma hasMeshNodeTraces_def (a b : ℝ) (N : ℕ) (u : ℝ → ℝ) :
    HasMeshNodeTraces a b N u = ∀ k ≤ N,
      Tendsto u (𝓝[<] (meshNode a b N k)) (𝓝 (leftTrace u (meshNode a b N k))) ∧
      Tendsto u (𝓝[>] (meshNode a b N k)) (𝓝 (rightTrace u (meshNode a b N k))) := rfl

lemma hasMeshNodeTraces_of_continuous {a b : ℝ} {N : ℕ} {u : ℝ → ℝ}
    (hu : Continuous u) : HasMeshNodeTraces a b N u := fun k _ ↦ by
  rw [leftTrace_of_continuousAt hu.continuousAt, rightTrace_of_continuousAt hu.continuousAt]
  exact ⟨hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

lemma hasMeshNodeTraces_of_mem_periodicDGSpace {a b : ℝ} (hab : a < b) {N p : ℕ}
    (hN : 0 < N) {u : ℝ → ℝ} (hu : u ∈ periodicDGSpace a b N p) :
    HasMeshNodeTraces a b N u := by
  have hleft_succ : ∀ m (hm : m < N),
      Tendsto u (𝓝[<] (meshNode a b N (m + 1))) (𝓝 (leftTrace u (meshNode a b N (m + 1)))) :=
    fun m hm ↦ by
      let j : Fin N := ⟨m, hm⟩
      rw [leftTrace_meshNode_succ_eq_cellPoly hab hu.2 j]
      have hmem : Set.Ioo (meshNode a b N m) (meshNode a b N (m + 1)) ∈
          𝓝[<] (meshNode a b N (m + 1)) :=
        mem_nhdsWithin.mpr ⟨Set.Ioi (meshNode a b N m), isOpen_Ioi, meshNode_lt_succ hab hN m,
          fun x hx ↦ ⟨hx.1, hx.2⟩⟩
      exact ((cellPoly hu.2 j).continuous.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' (Filter.eventuallyEq_of_mem hmem (eqOn_cellPoly hu.2 j).symm)
  have hright_lt : ∀ m (hm : m < N),
      Tendsto u (𝓝[>] (meshNode a b N m)) (𝓝 (rightTrace u (meshNode a b N m))) :=
    fun m hm ↦ by
      let j : Fin N := ⟨m, hm⟩
      rw [rightTrace_meshNode_eq_cellPoly hab hu.2 j]
      have hmem : Set.Ioo (meshNode a b N m) (meshNode a b N (m + 1)) ∈ 𝓝[>] (meshNode a b N m) :=
        mem_nhdsWithin.mpr ⟨Set.Iio (meshNode a b N (m + 1)), isOpen_Iio, meshNode_lt_succ hab hN m,
          fun x hx ↦ ⟨hx.2, hx.1⟩⟩
      exact ((cellPoly hu.2 j).continuous.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' (Filter.eventuallyEq_of_mem hmem (eqOn_cellPoly hu.2 j).symm)
  intro k hk; constructor
  · rcases eq_or_ne k 0 with rfl | hk0
    · rw [meshNode_zero, ← leftTrace_periodicDGSpace_endpoints hu]
      have hb_lim := hleft_succ (N - 1) (Nat.sub_lt hN Nat.one_pos)
      rw [Nat.sub_add_cancel hN, meshNode_self a b hN] at hb_lim
      have hcomp : (fun y ↦ u (y + (b - a))) = u := funext hu.1
      have hadd : Tendsto (fun y : ℝ ↦ y + (b - a)) (𝓝[<] a) (𝓝[<] b) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous (fun y : ℝ ↦ y + (b - a)) := continuous_id.add continuous_const
          simpa [show a + (b - a) = b by ring] using (hc.tendsto a).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y (hy : y < a); change y + (b - a) < b; linarith
      simpa [Function.comp_def, hcomp] using hb_lim.comp hadd
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      exact hleft_succ m (Nat.lt_of_succ_le hk)
  · rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [meshNode_self a b hN, rightTrace_periodicDGSpace_endpoints hu]
      have ha_lim := hright_lt 0 hN
      rw [meshNode_zero] at ha_lim
      have hcomp : (fun y ↦ u (y - (b - a))) = u := funext fun y ↦ by
        simpa [sub_add_cancel] using (hu.1 (y - (b - a))).symm
      have hsub : Tendsto (fun y : ℝ ↦ y - (b - a)) (𝓝[>] b) (𝓝[>] a) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous (fun y : ℝ ↦ y - (b - a)) := continuous_id.sub continuous_const
          simpa [show b - (b - a) = a by ring] using (hc.tendsto b).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y (hy : b < y); change a < y - (b - a); linarith
      simpa [Function.comp_def, hcomp] using ha_lim.comp hsub
    · exact hright_lt k hlt

lemma hasMeshNodeTraces_add {a b : ℝ} {N : ℕ} {u₁ u₂ : ℝ → ℝ}
    (h₁ : HasMeshNodeTraces a b N u₁) (h₂ : HasMeshNodeTraces a b N u₂) :
    HasMeshNodeTraces a b N (u₁ + u₂) := fun k hk ↦ by
  rw [leftTrace_add (h₁ k hk).1 (h₂ k hk).1, rightTrace_add (h₁ k hk).2 (h₂ k hk).2]
  exact ⟨(h₁ k hk).1.add (h₂ k hk).1, (h₁ k hk).2.add (h₂ k hk).2⟩

lemma hasMeshNodeTraces_smul {a b : ℝ} {N : ℕ} (r : ℝ) {u : ℝ → ℝ}
    (hu : HasMeshNodeTraces a b N u) :
    HasMeshNodeTraces a b N (r • u) := fun k hk ↦ by
  rw [leftTrace_smul r (hu k hk).1, rightTrace_smul r (hu k hk).2]
  exact ⟨(hu k hk).1.const_smul r, (hu k hk).2.const_smul r⟩

lemma hasMeshNodeTraces_sub {a b : ℝ} {N : ℕ} {u₁ u₂ : ℝ → ℝ}
    (h₁ : HasMeshNodeTraces a b N u₁) (h₂ : HasMeshNodeTraces a b N u₂) :
    HasMeshNodeTraces a b N (u₁ - u₂) := by
  rw [sub_eq_add_neg, show -u₂ = (-1 : ℝ) • u₂ by ext; simp]
  exact hasMeshNodeTraces_add h₁ (hasMeshNodeTraces_smul (-1) h₂)

lemma dgCellSpatialForm_linear_add_left {c a b : ℝ} {N : ℕ}
    {u₁ u₂ v : ℝ → ℝ} (j : Fin N)
    (h₁ : HasMeshNodeTraces a b N u₁) (h₂ : HasMeshNodeTraces a b N u₂)
    (hi₁ : IntervalIntegrable (fun x ↦ c * u₁ x * deriv v x) volume
      (meshNode a b N j.1) (meshNode a b N (j.1 + 1)))
    (hi₂ : IntervalIntegrable (fun x ↦ c * u₂ x * deriv v x) volume
      (meshNode a b N j.1) (meshNode a b N (j.1 + 1))) :
    dgCellSpatialForm (fun w ↦ c * w) |c| a b N (u₁ + u₂) v j =
      dgCellSpatialForm (fun w ↦ c * w) |c| a b N u₁ v j +
      dgCellSpatialForm (fun w ↦ c * w) |c| a b N u₂ v j := by
  have hj0 : j.1 ≤ N := j.2.le
  have hj1 : j.1 + 1 ≤ N := Nat.succ_le_of_lt j.2
  simp_rw [dgCellSpatialForm_def]
  have hfn : (fun x ↦ c * (u₁ + u₂) x * deriv v x) =
      fun x ↦ c * u₁ x * deriv v x + c * u₂ x * deriv v x := by ext x; simp [Pi.add_apply]; ring
  rw [hfn, intervalIntegral.integral_add hi₁ hi₂,
    leftTrace_add (h₁ _ hj1).1 (h₂ _ hj1).1, rightTrace_add (h₁ _ hj1).2 (h₂ _ hj1).2,
    leftTrace_add (h₁ _ hj0).1 (h₂ _ hj0).1, rightTrace_add (h₁ _ hj0).2 (h₂ _ hj0).2]
  simp_rw [laxFriedrichsFlux_def]; ring

lemma dgCellSpatialForm_linear_smul_left {c a b : ℝ} {N : ℕ} (r : ℝ)
    {u v : ℝ → ℝ} (j : Fin N) (hu : HasMeshNodeTraces a b N u) :
    dgCellSpatialForm (fun w ↦ c * w) |c| a b N (r • u) v j =
      r * dgCellSpatialForm (fun w ↦ c * w) |c| a b N u v j := by
  have hj0 : j.1 ≤ N := j.2.le
  have hj1 : j.1 + 1 ≤ N := Nat.succ_le_of_lt j.2
  simp_rw [dgCellSpatialForm_def]
  have hfn : (fun x ↦ c * (r • u) x * deriv v x) =
      fun x ↦ r * (c * u x * deriv v x) := by ext x; simp [Pi.smul_apply]; ring
  rw [hfn, intervalIntegral.integral_const_mul,
    leftTrace_smul r (hu _ hj1).1, rightTrace_smul r (hu _ hj1).2,
    leftTrace_smul r (hu _ hj0).1, rightTrace_smul r (hu _ hj0).2]
  simp_rw [laxFriedrichsFlux_def]; ring

lemma dgCellSpatialForm_linear_sub_left {c a b : ℝ} {N : ℕ}
    {u₁ u₂ v : ℝ → ℝ} (j : Fin N)
    (h₁ : HasMeshNodeTraces a b N u₁) (h₂ : HasMeshNodeTraces a b N u₂)
    (hi₁ : IntervalIntegrable (fun x ↦ c * u₁ x * deriv v x) volume
      (meshNode a b N j.1) (meshNode a b N (j.1 + 1)))
    (hi₂ : IntervalIntegrable (fun x ↦ c * u₂ x * deriv v x) volume
      (meshNode a b N j.1) (meshNode a b N (j.1 + 1))) :
    dgCellSpatialForm (fun w ↦ c * w) |c| a b N (u₁ - u₂) v j =
      dgCellSpatialForm (fun w ↦ c * w) |c| a b N u₁ v j -
      dgCellSpatialForm (fun w ↦ c * w) |c| a b N u₂ v j := by
  have hsub : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by ext x; simp [sub_eq_add_neg]
  have hi2' : IntervalIntegrable (fun x ↦ c * ((-1 : ℝ) • u₂) x * deriv v x) volume
      (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
    have heq : (fun x ↦ c * ((-1 : ℝ) • u₂) x * deriv v x) =
        fun x ↦ (-1 : ℝ) * (c * u₂ x * deriv v x) := by
      ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]; exact hi₂.const_mul _
  rw [hsub, dgCellSpatialForm_linear_add_left j h₁ (hasMeshNodeTraces_smul (-1) h₂) hi₁ hi2',
    dgCellSpatialForm_linear_smul_left (-1) j h₂]; ring

lemma intervalIntegrable_deriv_dgSpace_on_cell {a b : ℝ} (hab : a < b) {N p : ℕ}
    {v : ℝ → ℝ} (hv : v ∈ dgSpace a b N p) (j : Fin N) :
    IntervalIntegrable (deriv v) volume (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
  have hc := ((cellPoly hv j).derivative.continuous).intervalIntegrable (μ := volume)
    (meshNode a b N j.1) (meshNode a b N (j.1 + 1))
  have hlt := meshNode_lt_succ hab j.pos j.1
  refine hc.congr_uIoo fun x hx ↦ ?_
  rw [Set.uIoo_of_le hlt.le] at hx
  have hev : v =ᶠ[𝓝 x] fun y ↦ (cellPoly hv j).eval y :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) (eqOn_cellPoly hv j)
  rw [hev.deriv_eq, Polynomial.deriv]

/-- Continuous $\mathbb{R}$-linear spatial DG operator $\mathcal{L}_h$ for linear advection
$f(w) = c w$ with Lax–Friedrichs parameter $\alpha = |c|$ on
`EuclideanSpace ℝ (Fin (N * (p + 1)))`. -/
def dgLinearSpatialCLM (c a b : ℝ) (hab : a < b) (N : ℕ) (hN : 0 < N) (p : ℕ) :
    EuclideanSpace ℝ (Fin (N * (p + 1))) →L[ℝ] EuclideanSpace ℝ (Fin (N * (p + 1))) :=
  LinearMap.toContinuousLinearMap
    { toFun := dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p
      map_add' := fun x y ↦ by
        ext idx
        change (∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N
            (dgModalEquiv hab hN p (x + y) : ℝ → ℝ) (dgModalBasisFun a b N p hN idx) j) =
          (∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N
            (dgModalEquiv hab hN p x : ℝ → ℝ) (dgModalBasisFun a b N p hN idx) j) +
          (∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N
            (dgModalEquiv hab hN p y : ℝ → ℝ) (dgModalBasisFun a b N p hN idx) j)
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hadd : (dgModalEquiv hab hN p (x + y) : ℝ → ℝ) =
            (dgModalEquiv hab hN p x : ℝ → ℝ) + (dgModalEquiv hab hN p y : ℝ → ℝ) := by
          rw [map_add]; rfl
        have hdv := intervalIntegrable_deriv_dgSpace_on_cell hab
          (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j
        have hx_i : IntervalIntegrable
            (fun z ↦ c * (dgModalEquiv hab hN p x : ℝ → ℝ) z *
              deriv (dgModalBasisFun a b N p hN idx) z) volume
            (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            (intervalIntegrable_mul_dgSpace_on_cell hab j hdv
              (dgModalEquiv hab hN p x).2.2).const_mul c
        have hy_i : IntervalIntegrable
            (fun z ↦ c * (dgModalEquiv hab hN p y : ℝ → ℝ) z *
              deriv (dgModalBasisFun a b N p hN idx) z) volume
            (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            (intervalIntegrable_mul_dgSpace_on_cell hab j hdv
              (dgModalEquiv hab hN p y).2.2).const_mul c
        rw [hadd]; exact dgCellSpatialForm_linear_add_left j
          (hasMeshNodeTraces_of_mem_periodicDGSpace hab hN (dgModalEquiv hab hN p x).2)
          (hasMeshNodeTraces_of_mem_periodicDGSpace hab hN (dgModalEquiv hab hN p y).2) hx_i hy_i
      map_smul' := fun r x ↦ by
        ext idx
        change (∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N
            (dgModalEquiv hab hN p (r • x) : ℝ → ℝ) (dgModalBasisFun a b N p hN idx) j) =
          r * ∑ j : Fin N, dgCellSpatialForm (fun w ↦ c * w) |c| a b N
            (dgModalEquiv hab hN p x : ℝ → ℝ) (dgModalBasisFun a b N p hN idx) j
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsmul : (dgModalEquiv hab hN p (r • x) : ℝ → ℝ) =
            r • (dgModalEquiv hab hN p x : ℝ → ℝ) := by rw [map_smul]; rfl
        rw [hsmul]; exact dgCellSpatialForm_linear_smul_left r j
          (hasMeshNodeTraces_of_mem_periodicDGSpace hab hN (dgModalEquiv hab hN p x).2) }

/-- `dgLinearSpatialCLM` agrees pointwise with `dgSpatialOp (fun w ↦ c * w) |c|`. -/
@[simp, grind =]
theorem dgLinearSpatialCLM_apply (c a b : ℝ) (hab : a < b) (N : ℕ) (hN : 0 < N) (p : ℕ)
    (v : EuclideanSpace ℝ (Fin (N * (p + 1)))) :
    dgLinearSpatialCLM c a b hab N hN p v =
      dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p v := by simp [dgLinearSpatialCLM]

/-- Global existence of a smooth semi-discrete linear advection DG solution for every
$a < b$, $0 < N$, $p : \mathbb{N}$, $0 \le T$, and initial profile $u_0$. -/
theorem exists_isSemiDiscreteLinearDGSolution (c : ℝ) {a b : ℝ} (hab : a < b) {N : ℕ}
    (hN : 0 < N) (p : ℕ) {T : ℝ} (hT : 0 ≤ T) (u₀ : ℝ → ℝ) :
    ∃ u_h : ℝ → ℝ → ℝ, IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h := by
  let L_clm := dgLinearSpatialCLM c a b hab N hN p
  let c₀ := dgModalAnalysis hN p (dgL2Proj hab hN p u₀)
  let cm : ℝ → EuclideanSpace ℝ (Fin (N * (p + 1))) := fun s ↦ NormedSpace.exp (s • L_clm) c₀
  refine ⟨fun x s ↦ (dgModalEquiv hab hN p (cm s) : ℝ → ℝ) x,
    isSemiDiscreteLinearDGSolution_of_modal_trajectory hab hN p hT u₀ ?_ ?_⟩
  · dsimp only [cm]; simp; rfl
  · intro t _
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L_clm))
        (L_clm * NormedSpace.exp (t • L_clm)) t := hasDerivAt_exp_smul_const' L_clm t
    let ev : (EuclideanSpace ℝ (Fin (N * (p + 1))) →L[ℝ]
        EuclideanSpace ℝ (Fin (N * (p + 1)))) →L[ℝ]
        EuclideanSpace ℝ (Fin (N * (p + 1))) := ContinuousLinearMap.apply ℝ _ c₀
    have hcomp := ev.hasFDerivAt.comp_hasDerivAt t hexp
    change HasDerivAt (fun s ↦ ev (NormedSpace.exp (s • L_clm))) _ t
    simpa [cm, ev, L_clm, Function.comp_def, ContinuousLinearMap.mul_def] using hcomp

/-- Uniqueness on $[0, T]$ of any two solutions of `IsSemiDiscreteLinearDGSolution` sharing the
same initial profile $u_0$. -/
theorem isSemiDiscreteLinearDGSolution_unique_on_Icc {c a b : ℝ} {hab : a < b} {N : ℕ}
    {hN : 0 < N} {p : ℕ} {T : ℝ} {u₀ : ℝ → ℝ} {u_h₁ u_h₂ : ℝ → ℝ → ℝ}
    (h₁ : IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h₁)
    (h₂ : IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    u_h₁ x t = u_h₂ x t := by
  obtain ⟨cm₁, hcm₁0, hu₁, hode₁⟩ := exists_modal_trajectory_of_isSemiDiscreteLinearDGSolution h₁
  obtain ⟨cm₂, hcm₂0, hu₂, hode₂⟩ := exists_modal_trajectory_of_isSemiDiscreteLinearDGSolution h₂
  rw [hu₁ t ht x, hu₂ t ht x]
  let δ : ℝ → EuclideanSpace ℝ (Fin (N * (p + 1))) := fun s ↦ cm₁ s - cm₂ s
  have hδ0 : δ 0 = 0 := by simp [δ, hcm₁0, hcm₂0]
  have hδ_ode : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt δ (dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (δ s)) s := fun s hs ↦ by
    have hd := (hode₁ s hs).sub (hode₂ s hs)
    have hm := (map_sub (dgLinearSpatialCLM c a b hab N hN p) (cm₁ s) (cm₂ s)).symm
    have hlin : dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (cm₁ s) -
        dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (cm₂ s) =
        dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (δ s) := by simpa [δ] using hm
    rwa [hlin] at hd
  let E : ℝ → ℝ := fun s ↦ ‖δ s‖ ^ 2
  have hE_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt E (2 * inner ℝ (dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p (δ s)) (δ s)) s :=
    fun s hs ↦ by
      have heq : E = fun r ↦ inner ℝ (δ r) (δ r) := by
        ext r; exact (real_inner_self_eq_norm_sq (δ r)).symm
      rw [heq]; convert (hδ_ode s hs).inner ℝ (hδ_ode s hs) using 1
      rw [real_inner_comm (δ s) (dgSpatialOp _ _ _ _ _ _ _ _ _)]; ring
  have hle0 : E t ≤ 0 := by
    refine image_le_of_deriv_right_le_deriv_boundary (B := fun _ ↦ 0) (B' := fun _ ↦ 0)
      (fun s hs ↦ (hE_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hE_deriv s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by simp [E, hδ0]) continuousOn_const (fun s _ ↦ hasDerivWithinAt_const s _ 0)
      (fun s _ ↦ ?_) ht
    rw [inner_dgSpatialOp_eq_sum_dgCellSpatialForm (f := fun w ↦ c * w)
      (continuous_const.mul continuous_id) hab hN p]
    linarith [sum_dgCellSpatialForm_linear_self_nonpos (c := c) hab hN
      (dgModalEquiv hab hN p (δ s)).2]
  have hEt0 : E t = 0 := le_antisymm hle0 (sq_nonneg _)
  rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hEt0))]

/-- Discrete global conservation of mass for any solution of `IsSemiDiscreteLinearDGSolution`:
$\int_a^b u_h(x, t)\,dx = \int_a^b u_0(x)\,dx$ for all $t \in [0, T]$. -/
theorem integral_isSemiDiscreteLinearDGSolution_eq {c a b : ℝ} {hab : a < b} {N : ℕ}
    {hN : 0 < N} {p : ℕ} {T : ℝ} {u₀ : ℝ → ℝ} (hu₀ : IntervalIntegrable u₀ volume a b)
    {u_h : ℝ → ℝ → ℝ} (hsol : IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ x in a..b, u_h x t) = ∫ x in a..b, u₀ x := by
  obtain ⟨cm, _, hu_eq, hode⟩ := exists_modal_trajectory_of_isSemiDiscreteLinearDGSolution hsol
  have hone_mem : (fun _ : ℝ ↦ (1 : ℝ)) ∈ periodicDGSpace a b N p :=
    ⟨fun _ ↦ rfl, fun _ ↦ ⟨1, Polynomial.mem_degreeLE.mpr (by simp), fun _ _ ↦ by simp⟩⟩
  let d₁ : EuclideanSpace ℝ (Fin (N * (p + 1))) :=
    (dgModalEquiv hab hN p).symm ⟨fun _ ↦ 1, hone_mem⟩
  have hd₁_eq : (dgModalEquiv hab hN p d₁ : ℝ → ℝ) = fun _ ↦ 1 :=
    congrArg Subtype.val ((dgModalEquiv hab hN p).apply_symm_apply _)
  let M : ℝ → ℝ := fun s ↦ inner ℝ (cm s) d₁
  have hM_eq : ∀ s ∈ Set.Icc 0 T, M s = ∫ x in a..b, u_h x s := fun s hs ↦ by
    dsimp only [M]; rw [← integral_dgModalEquiv_mul hab hN p (cm s) d₁, hd₁_eq]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [mul_one, hu_eq s hs x]
  have hM_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt M 0 s := fun s hs ↦ by
    have hd := (hode s hs).inner ℝ (hasDerivAt_const s d₁)
    rw [inner_zero_right, zero_add,
      inner_dgSpatialOp_eq_sum_dgCellSpatialForm (f := fun w ↦ c * w)
        (continuous_const.mul continuous_id) hab hN p (cm s) d₁,
      hd₁_eq, sum_dgCellSpatialForm_const_one hN (dgModalEquiv hab hN p (cm s)).2] at hd
    exact hd
  have hM_const : M t = M 0 := by
    have hcont : ContinuousOn M (Set.Icc 0 t) :=
      fun s hs ↦ (hM_deriv s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont
      (fun s hs ↦ hM_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      (intervalIntegrable_const (c := (0 : ℝ)))
    rw [intervalIntegral.integral_zero] at hftc; linarith
  rw [← hM_eq t ht, hM_const, hM_eq 0 ⟨le_rfl, hsol.1⟩,
    intervalIntegral.integral_congr fun x _ ↦ hsol.2.1 x]
  have horth := integral_sub_dgL2Proj_mul_eq_zero hab hN p hu₀ hone_mem
  have hint2 : IntervalIntegrable (fun x ↦ (dgL2Proj hab hN p u₀ : ℝ → ℝ) x) volume a b := by
    simpa using intervalIntegrable_dgSpace_mul hab hN (dgL2Proj hab hN p u₀).2.2 hone_mem.2
  simp only [mul_one] at horth; rw [intervalIntegral.integral_sub hu₀ hint2] at horth; linarith

end Papers.arxiv_2312_09592

