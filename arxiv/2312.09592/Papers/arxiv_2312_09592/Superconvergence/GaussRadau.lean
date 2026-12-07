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
public import Papers.arxiv_2312_09592.BSplineKernel
public import Papers.arxiv_2312_09592.DiscontinuousGalerkin.Spaces
public import Papers.arxiv_2312_09592.DiscontinuousGalerkin.SpatialRK
public import Papers.arxiv_2312_09592.Superconvergence.Projection

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Upwind Gauss–Radau Projection and Approximation Bounds

This module formalizes and proves unconditionally under standard Lean axioms the upwind
Gauss–Radau spatial projection `dgGaussRadauProj`, its bilinear annihilation property,
idempotence on continuous DG functions, and its $O(h^{p+1})$ $L^2([a, b])$ approximation bound
supporting Section 3 of Xiaozhou Li, *Efficient Time Discretization for Exploring Spatial
Superconvergence of Discontinuous Galerkin Methods* (`arXiv:2312.09592v2`).

## Main declarations

- `exists_cellRadauPoly`, `dgGaussRadauProj`, `dgGaussRadauProj_def`,
  `cellPoly_dgGaussRadauProj`, `trace_dgGaussRadauProj_eq_of_periodic`,
  `dgCellSpatialForm_sub_dgGaussRadauProj_eq_zero`, `dgGaussRadauProj_eq_self`,
  `integral_sub_dgGaussRadauProj_sq_le`.

## Source correspondence

- `TimeDG_PP2023.tex` (`arXiv:2312.09592v2`, Section 2
  `\label{eq:weak-s}`, Section 3 `\label{thm:pp}`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial Filter Set
open scoped Topology ContDiff Function Interval

namespace Papers.arxiv_2312_09592

/-! ### 4. Upwind Gauss–Radau Projection and $O(h^{p+1})$ $L^2$ Error -/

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

lemma exists_cellRadauPoly {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) (c : ℝ) {w : ℝ → ℝ} (hw : Continuous w) (j : Fin N) :
    ∃ Q ∈ Polynomial.degreeLE ℝ p,
      (∀ R ∈ Polynomial.degreeLE ℝ p,
        (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
          (w x - Q.eval x) * R.derivative.eval x) = 0) ∧
      (0 ≤ c → Q.eval (meshNode a b N (j.1 + 1)) = w (meshNode a b N (j.1 + 1))) ∧
      (c < 0 → Q.eval (meshNode a b N j.1) = w (meshNode a b N j.1)) ∧
      (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (w x - Q.eval x) ^ 2) ≤
        2 * (1 + 2 * ((p + 1 : ℕ) : ℝ) ^ 2) * (meshWidth a b N) *
          (w (meshNode a b N (j.1 + 1)) -
            leftTrace (dgL2Proj hab hN p w : ℝ → ℝ) (meshNode a b N (j.1 + 1))) ^ 2 +
        2 * (1 + 2 * ((p + 1 : ℕ) : ℝ) ^ 2) * (meshWidth a b N) *
          (w (meshNode a b N j.1) -
            rightTrace (dgL2Proj hab hN p w : ℝ → ℝ) (meshNode a b N j.1)) ^ 2 +
        2 * ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
          (w x - (dgL2Proj hab hN p w : ℝ → ℝ) x) ^ 2 := by
  let piw := (dgL2Proj hab hN p w : ℝ → ℝ)
  let P₀ : ℝ[X] := cellPoly (dgL2Proj hab hN p w).2.2 j
  have hP₀ : P₀ ∈ Polynomial.degreeLE ℝ p := cellPoly_mem_degreeLE _ j
  let L_p : ℝ[X] := dgCellLegendrePoly a b N j p
  have hL_deg : L_p ∈ Polynomial.degreeLE ℝ p := by
    let idx := finProdFinEquiv (j, (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)))
    have hcp := cellPoly_dgModalBasisFun hab hN idx j
    simp only [idx, finProdFinEquiv.symm_apply_apply, ↓reduceIte] at hcp
    have hmem := cellPoly_mem_degreeLE (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j
    dsimp only [L_p]; rw [← hcp]; exact hmem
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
            have hd := Polynomial.natDegree_derivative_le (p := R)
            omega
          exact (Polynomial.degree_le_natDegree).trans_lt
            (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnd_d))
      exact dgCellLegendrePoly_integral_mul_eq_zero_of_degree_lt hab hN j hRd_lt
  have hL_norm : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (L_p.eval x) ^ 2) = 1 := by
    let idx := finProdFinEquiv (j, (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)))
    have hm := dgModalBasisFun_mem_periodicDGSpace hab hN idx
    have h0 := integral_dgModalBasisFun_mul hab hN idx idx
    simp only [↓reduceIte] at h0
    rw [intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN hm.2 hm.2,
      Finset.sum_eq_single j] at h0
    · have hcp := cellPoly_dgModalBasisFun hab hN idx j
      simp only [idx, finProdFinEquiv.symm_apply_apply, ↓reduceIte] at hcp
      simpa [L_p, sq, hcp] using h0
    · intro i _ hij
      have hcp := cellPoly_dgModalBasisFun hab hN idx i
      simp only [idx, finProdFinEquiv.symm_apply_apply, hij, ↓reduceIte] at hcp
      rw [hcp]; simp
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdx : 0 < meshWidth a b N := meshWidth_pos hab hN
  have hs_pos : 0 < Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N) :=
    Real.sqrt_pos.mpr (by positivity)
  have hs_sq_ge : 1 / ((2 * (p : ℝ) + 1) / meshWidth a b N) ≤ meshWidth a b N := by
    rw [one_div, inv_div]
    have h1 : 1 ≤ 2 * (p : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
    exact div_le_self hdx.le h1
  let α : ℝ := if 0 ≤ c then
      (w (meshNode a b N (j.1 + 1)) - P₀.eval (meshNode a b N (j.1 + 1))) /
        Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N)
    else
      (w (meshNode a b N j.1) - P₀.eval (meshNode a b N j.1)) /
        ((-1 : ℝ) ^ p * Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N))
  let Q : ℝ[X] := P₀ + Polynomial.C α * L_p
  have hQ : Q ∈ Polynomial.degreeLE ℝ p :=
    Submodule.add_mem _ hP₀
      (by simpa [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ α hL_deg)
  refine ⟨Q, hQ, fun R hR ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_, ?_⟩
  · have hRd_deg : R.derivative ∈ Polynomial.degreeLE ℝ p := by
      rw [Polynomial.mem_degreeLE] at hR ⊢; exact Polynomial.degree_derivative_le.trans hR
    have hfn : (fun x ↦ (w x - Q.eval x) * R.derivative.eval x) =
        fun x ↦ (w x - P₀.eval x) * R.derivative.eval x -
          α * (L_p.eval x * R.derivative.eval x) := by
      ext x; simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
    have hi1 : IntervalIntegrable (fun x ↦ (w x - P₀.eval x) * R.derivative.eval x) volume
        (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) :=
      ((hw.sub P₀.continuous).mul R.derivative.continuous).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ α * (L_p.eval x * R.derivative.eval x)) volume
        (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) :=
      (continuous_const.mul (L_p.continuous.mul
        R.derivative.continuous)).intervalIntegrable _ _
    rw [hfn, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      hL_orth R hR, mul_zero, sub_zero]
    have hcongr := intervalIntegral_eq_eval_cellPoly hab (dgL2Proj hab hN p w).2.2 j
      (fun x y ↦ (w x - y) * R.derivative.eval x)
    rw [← hcongr]
    exact cell_integral_sub_dgL2Proj_mul_poly_eq_zero hab hN p (hw.intervalIntegrable a b) j hRd_deg
  · simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      eval_dgCellLegendrePoly_succ hab hN j p, L_p]
    dsimp only [α]
    split_ifs
    · rw [div_mul_cancel₀ _ hs_pos.ne']; ring
  · have hne : (-1 : ℝ) ^ p * Real.sqrt ((2 * (p : ℝ) + 1) / meshWidth a b N) ≠ 0 :=
      mul_ne_zero (pow_ne_zero p (by norm_num)) hs_pos.ne'
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      eval_dgCellLegendrePoly_self a b N j p, L_p]
    dsimp only [α]
    split_ifs
    · exfalso; linarith
    · rw [div_mul_cancel₀ _ hne]; ring
  · have hfn : (fun x ↦ (w x - Q.eval x) ^ 2) =
        fun x ↦ (w x - P₀.eval x) ^ 2 - 2 * α * ((w x - P₀.eval x) * L_p.eval x) +
          α ^ 2 * (L_p.eval x) ^ 2 := by
      ext x; simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
    have hc1 : Continuous (fun x ↦ (w x - P₀.eval x) ^ 2) := (hw.sub P₀.continuous).pow 2
    have hc2 : Continuous (fun x ↦ 2 * α * ((w x - P₀.eval x) * L_p.eval x)) :=
      continuous_const.mul ((hw.sub P₀.continuous).mul L_p.continuous)
    have hc3 : Continuous (fun x ↦ α ^ 2 * (L_p.eval x) ^ 2) :=
      continuous_const.mul (L_p.continuous.pow 2)
    have horth : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        (w x - P₀.eval x) * L_p.eval x) = 0 := by
      have hcongr := intervalIntegral_eq_eval_cellPoly hab (dgL2Proj hab hN p w).2.2 j
        (fun x y ↦ (w x - y) * L_p.eval x)
      rw [← hcongr]
      exact cell_integral_sub_dgL2Proj_mul_poly_eq_zero hab hN p
        (hw.intervalIntegrable a b) j hL_deg
    have hlt := (meshNode_lt_succ hab hN j.1).le
    have hint_diff : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        (w x - Q.eval x) ^ 2) =
        (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (w x - P₀.eval x) ^ 2) +
          α ^ 2 := by
      rw [hfn, intervalIntegral.integral_add
        ((hc1.intervalIntegrable _ _).sub (hc2.intervalIntegrable _ _))
        (hc3.intervalIntegrable _ _),
        intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, horth, mul_zero, sub_zero,
        intervalIntegral.integral_const_mul, hL_norm, mul_one]
    have hcongr_P0 : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        (w x - P₀.eval x) ^ 2) =
        ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (w x - piw x) ^ 2 :=
      (intervalIntegral_eq_eval_cellPoly hab (dgL2Proj hab hN p w).2.2 j
        (fun x y ↦ (w x - y) ^ 2)).symm
    have hα_sq : α ^ 2 ≤ meshWidth a b N *
        ((w (meshNode a b N (j.1 + 1)) -
            leftTrace (dgL2Proj hab hN p w : ℝ → ℝ) (meshNode a b N (j.1 + 1))) ^ 2 +
          (w (meshNode a b N j.1) -
            rightTrace (dgL2Proj hab hN p w : ℝ → ℝ) (meshNode a b N j.1)) ^ 2) := by
      rw [leftTrace_meshNode_succ_eq_cellPoly hab (dgL2Proj hab hN p w).2.2 j,
        rightTrace_meshNode_eq_cellPoly hab (dgL2Proj hab hN p w).2.2 j]
      dsimp only [α]
      split_ifs
      · rw [div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_comm _ (_⁻¹)]
        have h1 : 0 ≤ (w (meshNode a b N (j.1 + 1)) - P₀.eval (meshNode a b N (j.1 + 1))) ^ 2 :=
          sq_nonneg _
        have h2 : 0 ≤ (w (meshNode a b N j.1) - P₀.eval (meshNode a b N j.1)) ^ 2 := sq_nonneg _
        calc ((2 * (p : ℝ) + 1) / meshWidth a b N)⁻¹ *
              (w (meshNode a b N (j.1 + 1)) - P₀.eval (meshNode a b N (j.1 + 1))) ^ 2
            ≤ meshWidth a b N *
              (w (meshNode a b N (j.1 + 1)) - P₀.eval (meshNode a b N (j.1 + 1))) ^ 2 :=
              mul_le_mul_of_nonneg_right (by simpa [one_div] using hs_sq_ge) h1
          _ ≤ meshWidth a b N *
              ((w (meshNode a b N (j.1 + 1)) - P₀.eval (meshNode a b N (j.1 + 1))) ^ 2 +
              (w (meshNode a b N j.1) - P₀.eval (meshNode a b N j.1)) ^ 2) := by
              nlinarith
      · rw [div_pow, mul_pow, ← pow_mul, mul_comm p 2, pow_mul, neg_one_sq, one_pow, one_mul,
          Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_comm _ (_⁻¹)]
        have h1 : 0 ≤ (w (meshNode a b N (j.1 + 1)) - P₀.eval (meshNode a b N (j.1 + 1))) ^ 2 :=
          sq_nonneg _
        have h2 : 0 ≤ (w (meshNode a b N j.1) - P₀.eval (meshNode a b N j.1)) ^ 2 := sq_nonneg _
        calc ((2 * (p : ℝ) + 1) / meshWidth a b N)⁻¹ *
              (w (meshNode a b N j.1) - P₀.eval (meshNode a b N j.1)) ^ 2
            ≤ meshWidth a b N *
              (w (meshNode a b N j.1) - P₀.eval (meshNode a b N j.1)) ^ 2 :=
              mul_le_mul_of_nonneg_right (by simpa [one_div] using hs_sq_ge) h2
          _ ≤ meshWidth a b N *
              ((w (meshNode a b N (j.1 + 1)) - P₀.eval (meshNode a b N (j.1 + 1))) ^ 2 +
              (w (meshNode a b N j.1) - P₀.eval (meshNode a b N j.1)) ^ 2) := by
              nlinarith
    rw [hint_diff, hcongr_P0]
    have hnn_int : 0 ≤ ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        (w x - piw x) ^ 2 :=
      intervalIntegral.integral_nonneg hlt fun x _ ↦ sq_nonneg _
    have hnn_r : 0 ≤ (w (meshNode a b N (j.1 + 1)) -
        leftTrace (dgL2Proj hab hN p w : ℝ → ℝ) (meshNode a b N (j.1 + 1))) ^ 2 := sq_nonneg _
    have hnn_l : 0 ≤ (w (meshNode a b N j.1) -
        rightTrace (dgL2Proj hab hN p w : ℝ → ℝ) (meshNode a b N j.1)) ^ 2 := sq_nonneg _
    have hc_ge : 1 ≤ 2 * (1 + 2 * ((p + 1 : ℕ) : ℝ) ^ 2) := by
      have hp : (0 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
      linarith
    nlinarith

/-- Upwind Gauss–Radau projection $\mathbb{P}_h^\pm : C_{\mathrm{per}}([a, b]) \to V_h^p$ for
linear advection with speed $c$: $\mathbb{P}_h^-$ when $c \ge 0$ (matching $w(x_{j+1}^-)$) and
$\mathbb{P}_h^+$ when $c < 0$ (matching $w(x_j^+)$), orthogonal to $\mathbb{P}_{p-1}$ on each
cell $I_j$. -/
def dgGaussRadauProj {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ) (c : ℝ)
    {w : ℝ → ℝ} (hw : Continuous w) : periodicDGSpace a b N p :=
  ⟨periodicCellFun a b hN (fun j ↦ (exists_cellRadauPoly hab hN p c hw j).choose),
    periodicCellFun_mem_periodicDGSpace hab hN fun j ↦
      (exists_cellRadauPoly hab hN p c hw j).choose_spec.1⟩

/-- Definitional unfolding of `dgGaussRadauProj`. -/
lemma dgGaussRadauProj_def {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ) (c : ℝ)
    {w : ℝ → ℝ} (hw : Continuous w) :
    (dgGaussRadauProj hab hN p c hw : ℝ → ℝ) =
      periodicCellFun a b hN (fun j ↦ (exists_cellRadauPoly hab hN p c hw j).choose) := rfl

lemma cellPoly_dgGaussRadauProj {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ) (c : ℝ)
    {w : ℝ → ℝ} (hw : Continuous w) (j : Fin N) :
    cellPoly (dgGaussRadauProj hab hN p c hw).2.2 j =
      (exists_cellRadauPoly hab hN p c hw j).choose :=
  cellPoly_unique hab (dgGaussRadauProj hab hN p c hw).2.2 j fun _ hx ↦
    eqOn_periodicCellFun_meshCellIco hab hN
      (fun j ↦ (exists_cellRadauPoly hab hN p c hw j).choose) j
      (meshCellOpen_subset_meshCellIco a b N j hx)

/-- Cellwise orthogonality of `w - dgGaussRadauProj` to $v'(x)$ on $I_j$ for every test function
$v \in \mathrm{dgSpace}\ a\ b\ N\ p$. -/
lemma cell_integral_sub_dgGaussRadauProj_mul_deriv_eq_zero {a b : ℝ} (hab : a < b) {N : ℕ}
    (hN : 0 < N) (p : ℕ) (c : ℝ) {w : ℝ → ℝ} (hw : Continuous w)
    {v : ℝ → ℝ} (hv : v ∈ dgSpace a b N p) (j : Fin N) :
    (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (w x - (dgGaussRadauProj hab hN p c hw : ℝ → ℝ) x) * deriv v x) = 0 := by
  have h1 := intervalIntegral_eq_eval_cellPoly hab (dgGaussRadauProj hab hN p c hw).2.2 j
    (fun x y ↦ (w x - y) * deriv v x)
  have h2 := intervalIntegral_deriv_eq_cellPoly hab hv j
    (fun x y ↦ (w x - (cellPoly (dgGaussRadauProj hab hN p c hw).2.2 j).eval x) * y)
  rw [h1, h2, cellPoly_dgGaussRadauProj]
  exact (exists_cellRadauPoly hab hN p c hw j).choose_spec.2.1 _ (cellPoly_mem_degreeLE hv j)

/-- Exact upwind trace matching at every mesh node for continuous periodic $w$:
when $c \ge 0$, `leftTrace (dgGaussRadauProj w) x_k = w x_k`;
when $c < 0$, `rightTrace (dgGaussRadauProj w) x_k = w x_k`. -/
lemma trace_dgGaussRadauProj_eq_of_periodic {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) (c : ℝ) {w : ℝ → ℝ} (hw : Continuous w) (hw_per : Function.Periodic w (b - a))
    (k : ℕ) (hk : k ≤ N) :
    (0 ≤ c → leftTrace (dgGaussRadauProj hab hN p c hw : ℝ → ℝ) (meshNode a b N k) =
      w (meshNode a b N k)) ∧
    (c < 0 → rightTrace (dgGaussRadauProj hab hN p c hw : ℝ → ℝ) (meshNode a b N k) =
      w (meshNode a b N k)) := by
  have hmem := (dgGaussRadauProj hab hN p c hw).2
  constructor
  · intro hc
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [meshNode_zero, ← leftTrace_periodicDGSpace_endpoints hmem]
      have hL := leftTrace_meshNode_succ_eq_cellPoly hab hmem.2 ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
      have hc0 := (exists_cellRadauPoly hab hN p c hw
        ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩).choose_spec.2.2.1 hc
      have hnode_eq : meshNode a b N ((⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).1 + 1) = b := by
        change meshNode a b N (N - 1 + 1) = b
        rw [Nat.sub_add_cancel hN, meshNode_self a b hN]
      have hL' : leftTrace (dgGaussRadauProj hab hN p c hw : ℝ → ℝ) b =
          (cellPoly hmem.2 ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩).eval b := by
        simpa [hnode_eq] using hL
      have hc0' : (exists_cellRadauPoly hab hN p c hw
          ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩).choose.eval b = w b := by
        simpa [hnode_eq] using hc0
      rw [hL', cellPoly_dgGaussRadauProj, hc0']
      simpa [sub_add_cancel] using hw_per a
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [leftTrace_meshNode_succ_eq_cellPoly hab hmem.2 ⟨m, Nat.lt_of_succ_le hk⟩,
        cellPoly_dgGaussRadauProj,
        (exists_cellRadauPoly hab hN p c hw ⟨m, Nat.lt_of_succ_le hk⟩).choose_spec.2.2.1 hc]
  · intro hc
    rcases eq_or_lt_of_le hk with hk_eq | hlt
    · rw [hk_eq, meshNode_self a b hN, rightTrace_periodicDGSpace_endpoints hmem]
      have h0 : meshNode a b N 0 = a := meshNode_zero a b N
      have hR := rightTrace_meshNode_eq_cellPoly hab hmem.2 ⟨0, hN⟩
      have hc0 := (exists_cellRadauPoly hab hN p c hw ⟨0, hN⟩).choose_spec.2.2.2.1 hc
      have hR' : rightTrace (dgGaussRadauProj hab hN p c hw : ℝ → ℝ) a =
          (cellPoly hmem.2 ⟨0, hN⟩).eval a := by simpa [h0] using hR
      have hc0' : (exists_cellRadauPoly hab hN p c hw ⟨0, hN⟩).choose.eval a = w a := by
        simpa [h0] using hc0
      rw [hR', cellPoly_dgGaussRadauProj, hc0']
      simpa [sub_add_cancel] using (hw_per a).symm
    · rw [rightTrace_meshNode_eq_cellPoly hab hmem.2 ⟨k, hlt⟩, cellPoly_dgGaussRadauProj,
        (exists_cellRadauPoly hab hN p c hw ⟨k, hlt⟩).choose_spec.2.2.2.1 hc]

/-- Key DG bilinear annihilation property of the upwind Gauss–Radau projection:
$\mathrm{dgCellSpatialForm}(c\cdot \mathrm{id}, |c|, a, b, N, w - \mathbb{P}_h^\pm w, v, j) = 0$
for all continuous $(b-a)$-periodic $w$ and all $v \in \mathrm{dgSpace}\ a\ b\ N\ p$. -/
theorem dgCellSpatialForm_sub_dgGaussRadauProj_eq_zero {c a b : ℝ} (hab : a < b) {N : ℕ}
    (hN : 0 < N) (p : ℕ) {w : ℝ → ℝ} (hw : Continuous w) (hw_per : Function.Periodic w (b - a))
    {v : ℝ → ℝ} (hv : v ∈ dgSpace a b N p) (j : Fin N) :
    dgCellSpatialForm (fun z ↦ c * z) |c| a b N
      (fun x ↦ w x - (dgGaussRadauProj hab hN p c hw : ℝ → ℝ) x) v j = 0 := by
  let piw := (dgGaussRadauProj hab hN p c hw : ℝ → ℝ)
  have hmem := (dgGaussRadauProj hab hN p c hw).2
  have htr_w : HasMeshNodeTraces a b N w := hasMeshNodeTraces_of_continuous hw
  have htr_pi : HasMeshNodeTraces a b N piw := hasMeshNodeTraces_of_mem_periodicDGSpace hab hN hmem
  have hj0 : j.1 ≤ N := j.2.le
  have hj1 : j.1 + 1 ≤ N := Nat.succ_le_of_lt j.2
  have hL_sub : ∀ k ≤ N, leftTrace (fun x ↦ w x - piw x) (meshNode a b N k) =
      w (meshNode a b N k) - leftTrace piw (meshNode a b N k) := fun k hk ↦ by
    have hsm : (fun x ↦ w x - piw x) = w + (-1 : ℝ) • piw := by
      ext x; simp [sub_eq_add_neg]
    have ht1 : Tendsto (w + (-1 : ℝ) • piw) (𝓝[<] meshNode a b N k)
        (𝓝 (leftTrace w (meshNode a b N k) + (-1 : ℝ) • leftTrace piw (meshNode a b N k))) :=
      (htr_w k hk).1.add ((htr_pi k hk).1.const_smul (-1))
    change leftTrace (fun x ↦ w x - piw x) (meshNode a b N k) = _
    rw [hsm]
    change (𝓝[<] meshNode a b N k).limUnder (w + (-1 : ℝ) • piw) = _
    rw [ht1.limUnder_eq, leftTrace_of_continuousAt hw.continuousAt]
    simp; ring
  have hR_sub : ∀ k ≤ N, rightTrace (fun x ↦ w x - piw x) (meshNode a b N k) =
      w (meshNode a b N k) - rightTrace piw (meshNode a b N k) := fun k hk ↦ by
    have hsm : (fun x ↦ w x - piw x) = w + (-1 : ℝ) • piw := by
      ext x; simp [sub_eq_add_neg]
    have ht1 : Tendsto (w + (-1 : ℝ) • piw) (𝓝[>] meshNode a b N k)
        (𝓝 (rightTrace w (meshNode a b N k) + (-1 : ℝ) • rightTrace piw (meshNode a b N k))) :=
      (htr_w k hk).2.add ((htr_pi k hk).2.const_smul (-1))
    change rightTrace (fun x ↦ w x - piw x) (meshNode a b N k) = _
    rw [hsm]
    change (𝓝[>] meshNode a b N k).limUnder (w + (-1 : ℝ) • piw) = _
    rw [ht1.limUnder_eq, rightTrace_of_continuousAt hw.continuousAt]
    simp; ring
  rw [dgCellSpatialForm_def]
  have hint : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      c * (w x - piw x) * deriv v x) = 0 := by
    have heq : (fun x ↦ c * (w x - piw x) * deriv v x) =
        fun x ↦ c * ((w x - piw x) * deriv v x) := by ext x; ring
    rw [heq, intervalIntegral.integral_const_mul,
      cell_integral_sub_dgGaussRadauProj_mul_deriv_eq_zero hab hN p c hw hv j, mul_zero]
  rw [hint, zero_sub]
  rcases le_or_gt 0 c with hc | hc
  · rw [laxFriedrichsFlux_linear_nonneg hc, laxFriedrichsFlux_linear_nonneg hc,
      hL_sub (j.1 + 1) hj1, hL_sub j.1 hj0,
      (trace_dgGaussRadauProj_eq_of_periodic hab hN p c hw hw_per (j.1 + 1) hj1).1 hc,
      (trace_dgGaussRadauProj_eq_of_periodic hab hN p c hw hw_per j.1 hj0).1 hc]
    ring
  · rw [laxFriedrichsFlux_linear_nonpos hc.le, laxFriedrichsFlux_linear_nonpos hc.le,
      hR_sub (j.1 + 1) hj1, hR_sub j.1 hj0,
      (trace_dgGaussRadauProj_eq_of_periodic hab hN p c hw hw_per (j.1 + 1) hj1).2 hc,
      (trace_dgGaussRadauProj_eq_of_periodic hab hN p c hw hw_per j.1 hj0).2 hc]
    ring

/-- Idempotence of `dgGaussRadauProj` on continuous elements of `periodicDGSpace`:
if `w ∈ periodicDGSpace a b N p` is continuous, `dgGaussRadauProj w = w`. -/
theorem dgGaussRadauProj_eq_self {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ) (c : ℝ)
    {w : ℝ → ℝ} (hw : Continuous w) (hw_mem : w ∈ periodicDGSpace a b N p) :
    (dgGaussRadauProj hab hN p c hw : ℝ → ℝ) = w := by
  have hmem := (dgGaussRadauProj hab hN p c hw).2
  symm
  conv_lhs => rw [eq_periodicCellFun_of_mem_periodicDGSpace hab hN hw_mem]
  conv_rhs => rw [eq_periodicCellFun_of_mem_periodicDGSpace hab hN hmem]
  congr 1; funext j
  let P_w := cellPoly hw_mem.2 j
  let Q := cellPoly hmem.2 j
  have hQ_deg : Q ∈ Polynomial.degreeLE ℝ p := cellPoly_mem_degreeLE hmem.2 j
  have hP_deg : P_w ∈ Polynomial.degreeLE ℝ p := cellPoly_mem_degreeLE hw_mem.2 j
  have hR_deg : P_w - Q ∈ Polynomial.degreeLE ℝ p := Submodule.sub_mem _ hP_deg hQ_deg
  have hdiff_eval : ∀ R ∈ Polynomial.degreeLE ℝ p,
      (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        (P_w.eval x - Q.eval x) * R.derivative.eval x) = 0 := fun R hR ↦ by
    have hcongr1 := intervalIntegral_eq_eval_cellPoly hab hw_mem.2 j
      (fun x y ↦ (y - Q.eval x) * R.derivative.eval x)
    have h0 := (exists_cellRadauPoly hab hN p c hw j).choose_spec.2.1 R hR
    rw [← cellPoly_dgGaussRadauProj hab hN p c hw j] at h0
    change (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (w x - Q.eval x) * R.derivative.eval x) = 0 at h0
    rw [hcongr1] at h0
    exact h0
  have hR_norm : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      ((P_w - Q).eval x) ^ 2) = 0 := by
    rcases p with _ | m
    · have hconst : P_w - Q = Polynomial.C ((P_w - Q).coeff 0) :=
        Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp hR_deg)
      have h_end : (P_w - Q).eval (meshNode a b N j.1) = 0 ∨
          (P_w - Q).eval (meshNode a b N (j.1 + 1)) = 0 := by
        rcases le_or_gt 0 c with hc | hc
        · right
          have h1 := leftTrace_meshNode_succ_eq_cellPoly hab hw_mem.2 j
          have h2 := leftTrace_meshNode_succ_eq_cellPoly hab hmem.2 j
          have h3 := (trace_dgGaussRadauProj_eq_of_periodic hab hN 0 c hw hw_mem.1 (j.1 + 1)
            (Nat.succ_le_of_lt j.2)).1 hc
          rw [leftTrace_of_continuousAt hw.continuousAt] at h1
          have hq : Q.eval (meshNode a b N (j.1 + 1)) = w (meshNode a b N (j.1 + 1)) := by
            rw [← h2]; exact h3
          rw [Polynomial.eval_sub, ← h1, hq, sub_self]
        · left
          have h1 := rightTrace_meshNode_eq_cellPoly hab hw_mem.2 j
          have h2 := rightTrace_meshNode_eq_cellPoly hab hmem.2 j
          have h3 := (trace_dgGaussRadauProj_eq_of_periodic hab hN 0 c hw hw_mem.1 j.1
            j.2.le).2 hc
          rw [rightTrace_of_continuousAt hw.continuousAt] at h1
          have hq : Q.eval (meshNode a b N j.1) = w (meshNode a b N j.1) := by
            rw [← h2]; exact h3
          rw [Polynomial.eval_sub, ← h1, hq, sub_self]
      rcases h_end with hz | hz
      · rw [hconst, Polynomial.eval_C] at hz
        rw [hconst, hz, Polynomial.C_0]; simp
      · rw [hconst, Polynomial.eval_C] at hz
        rw [hconst, hz, Polynomial.C_0]; simp
    · have hdiff_sub : (P_w - Q) ∈ Polynomial.degreeLE ℝ (m + 1) := hR_deg
      obtain ⟨α, hR_exp, hsum_α⟩ := poly_legendre_cell_expansion hab hN hdiff_sub j
      rw [← hsum_α]
      have hα_zero : ∀ k : Fin (m + 2), k.1 ≤ m → α k = 0 := fun k hk ↦ by
        have hk_lt : k.1 < m + 1 := Nat.lt_succ_of_le hk
        let L_k := dgCellLegendrePoly a b N j k.1
        have hLk_deg : L_k ∈ Polynomial.degreeLE ℝ m := by
          let idx := finProdFinEquiv (j, (⟨k.1, hk_lt⟩ : Fin (m + 1)))
          have hcp := cellPoly_dgModalBasisFun hab hN idx j
          simp only [idx, finProdFinEquiv.symm_apply_apply, ↓reduceIte] at hcp
          have hmem_k := cellPoly_mem_degreeLE
            (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j
          dsimp only [L_k]; rw [← hcp]; exact hmem_k
        let R := polyAntideriv L_k
        have hR_deriv : R.derivative = L_k := polyAntideriv_derivative L_k
        have hR_deg' : R ∈ Polynomial.degreeLE ℝ (m + 1) := polyAntideriv_natDegree_le hLk_deg
        have h0 := hdiff_eval R hR_deg'
        rw [hR_deriv] at h0
        have h_inner : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
            (P_w.eval x - Q.eval x) * L_k.eval x) = α k := by
          have hfn : (fun x ↦ (P_w.eval x - Q.eval x) * L_k.eval x) =
              fun x ↦ ∑ l : Fin (m + 2), α l *
                ((dgCellLegendrePoly a b N j l.1).eval x * L_k.eval x) := by
            ext x; rw [← Polynomial.eval_sub P_w Q]; conv_lhs => rw [hR_exp]
            simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
          rw [hfn, intervalIntegral.integral_finsetSum]
          · rw [Finset.sum_eq_single k]
            · rw [intervalIntegral.integral_const_mul]
              let idx_k := finProdFinEquiv (j, k)
              have hk_mem := dgModalBasisFun_mem_periodicDGSpace hab hN idx_k
              have hid := integral_dgModalBasisFun_mul hab hN idx_k idx_k
              simp only [↓reduceIte] at hid
              rw [intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN hk_mem.2 hk_mem.2,
                Finset.sum_eq_single j] at hid
              · have hcp := cellPoly_dgModalBasisFun hab hN idx_k j
                simp only [idx_k, finProdFinEquiv.symm_apply_apply, ↓reduceIte] at hcp
                rw [hcp] at hid; rw [hid, mul_one]
              · intro i _ hij
                have hcp := cellPoly_dgModalBasisFun hab hN idx_k i
                simp only [idx_k, finProdFinEquiv.symm_apply_apply, hij, ↓reduceIte] at hcp
                rw [hcp]; simp
              · intro hj; exact absurd (Finset.mem_univ j) hj
            · intro l _ hlk
              rw [intervalIntegral.integral_const_mul]
              let idx_l := finProdFinEquiv (j, l)
              let idx_k := finProdFinEquiv (j, k)
              have hl_mem := dgModalBasisFun_mem_periodicDGSpace hab hN idx_l
              have hk_mem := dgModalBasisFun_mem_periodicDGSpace hab hN idx_k
              have hne : idx_l ≠ idx_k := fun heq ↦
                hlk (Prod.ext_iff.mp (finProdFinEquiv.injective heq)).2
              have hid := integral_dgModalBasisFun_mul hab hN idx_l idx_k
              simp only [hne, ↓reduceIte] at hid
              rw [intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN hl_mem.2 hk_mem.2,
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
            · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
          · intro l _
            exact (continuous_const.mul
              ((dgCellLegendrePoly a b N j l.1).continuous.mul
                L_k.continuous)).intervalIntegrable _ _
        linarith
      let k_top : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      have h_top : α k_top = 0 := by
        have hsum_top : P_w - Q =
            Polynomial.C (α k_top) * dgCellLegendrePoly a b N j (m + 1) := by
          rw [hR_exp]
          change (∑ k ∈ (Finset.univ : Finset (Fin (m + 2))),
              Polynomial.C (α k) * dgCellLegendrePoly a b N j k.1) = _
          rw [Finset.sum_eq_single k_top]
          · intro k _ hk_ne
            have hk_le : k.1 ≤ m := by
              have hk2 : k.1 < m + 2 := k.2
              have hnv : k.1 ≠ m + 1 := fun heq ↦ hk_ne (Fin.ext heq)
              omega
            rw [hα_zero k hk_le, Polynomial.C_0, zero_mul]
          · intro hk_mem; exact absurd (Finset.mem_univ k_top) hk_mem
        have hs_pos : 0 < Real.sqrt ((2 * ((m + 1 : ℕ) : ℝ) + 1) / meshWidth a b N) :=
          Real.sqrt_pos.mpr (by have := meshWidth_pos hab hN; positivity)
        rcases le_or_gt 0 c with hc | hc
        · have h1 := leftTrace_meshNode_succ_eq_cellPoly hab hw_mem.2 j
          have h2 := leftTrace_meshNode_succ_eq_cellPoly hab hmem.2 j
          have h3 := (trace_dgGaussRadauProj_eq_of_periodic hab hN (m + 1) c hw hw_mem.1 (j.1 + 1)
            (Nat.succ_le_of_lt j.2)).1 hc
          rw [leftTrace_of_continuousAt hw.continuousAt] at h1
          have hq : Q.eval (meshNode a b N (j.1 + 1)) = w (meshNode a b N (j.1 + 1)) := by
            rw [← h2]; exact h3
          have hev : (P_w - Q).eval (meshNode a b N (j.1 + 1)) = 0 := by
            rw [Polynomial.eval_sub, ← h1, hq, sub_self]
          rw [hsum_top, Polynomial.eval_mul, Polynomial.eval_C,
            eval_dgCellLegendrePoly_succ hab hN j (m + 1)] at hev
          exact (mul_eq_zero.mp hev).resolve_right hs_pos.ne'
        · have h1 := rightTrace_meshNode_eq_cellPoly hab hw_mem.2 j
          have h2 := rightTrace_meshNode_eq_cellPoly hab hmem.2 j
          have h3 := (trace_dgGaussRadauProj_eq_of_periodic hab hN (m + 1) c hw hw_mem.1 j.1
            j.2.le).2 hc
          rw [rightTrace_of_continuousAt hw.continuousAt] at h1
          have hq : Q.eval (meshNode a b N j.1) = w (meshNode a b N j.1) := by
            rw [← h2]; exact h3
          have hev : (P_w - Q).eval (meshNode a b N j.1) = 0 := by
            rw [Polynomial.eval_sub, ← h1, hq, sub_self]
          rw [hsum_top, Polynomial.eval_mul, Polynomial.eval_C,
            eval_dgCellLegendrePoly_self a b N j (m + 1)] at hev
          exact (mul_eq_zero.mp hev).resolve_right
            (mul_ne_zero (pow_ne_zero (m + 1) (by norm_num)) hs_pos.ne')
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkeq : k = k_top
      · rw [hkeq, h_top]; simp
      · have hk_le : k.1 ≤ m := by
          have hk2 : k.1 < m + 2 := k.2
          have hne_val : k.1 ≠ m + 1 := fun heq ↦ hkeq (Fin.ext heq)
          omega
        rw [hα_zero k hk_le]; simp
  have hlt := meshNode_lt_succ hab hN j.1
  have hzero_on : ∀ x ∈ meshCellOpen a b N j, (P_w - Q).eval x = 0 := fun x hx ↦ by
    have hcont : Continuous (fun y ↦ ((P_w - Q).eval y) ^ 2) := (P_w - Q).continuous.pow 2
    rw [intervalIntegral.integral_of_le hlt.le] at hR_norm
    have hint_ioc : IntegrableOn (fun y ↦ ((P_w - Q).eval y) ^ 2)
        (Set.Ioc (meshNode a b N j.1) (meshNode a b N (j.1 + 1))) volume :=
      (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hae := (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun y ↦ sq_nonneg ((P_w - Q).eval y)) hint_ioc).mp hR_norm
    have hIoo_ae : ∀ᵐ y ∂(volume.restrict (meshCellOpen a b N j)),
        ((P_w - Q).eval y) ^ 2 = 0 :=
      MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae
    by_contra hnz
    have hpos : 0 < ((P_w - Q).eval x) ^ 2 := sq_pos_of_ne_zero hnz
    have hopen : IsOpen (meshCellOpen a b N j ∩ {z | 0 < ((P_w - Q).eval z) ^ 2}) :=
      isOpen_Ioo.inter (isOpen_lt continuous_const hcont)
    have hne_empty : (meshCellOpen a b N j ∩ {z | 0 < ((P_w - Q).eval z) ^ 2}).Nonempty :=
      ⟨x, hx, hpos⟩
    have hmeas_pos := hopen.measure_pos volume hne_empty
    have hzero_m : volume (meshCellOpen a b N j ∩ {z | 0 < ((P_w - Q).eval z) ^ 2}) = 0 := by
      rw [MeasureTheory.ae_iff] at hIoo_ae
      have h1 := MeasureTheory.Measure.restrict_apply' (μ := volume)
        (s := meshCellOpen a b N j) (t := {z | ((P_w - Q).eval z) ^ 2 ≠ 0}) measurableSet_Ioo
      have hz_set : (volume.restrict (meshCellOpen a b N j))
          {z | ((P_w - Q).eval z) ^ 2 ≠ 0} = 0 := hIoo_ae
      rw [h1, Set.inter_comm] at hz_set
      have hsub2 : meshCellOpen a b N j ∩ {z | 0 < ((P_w - Q).eval z) ^ 2} ⊆
          meshCellOpen a b N j ∩ {z | ((P_w - Q).eval z) ^ 2 ≠ 0} :=
        fun z hz ↦ ⟨hz.1, hz.2.ne'⟩
      exact measure_mono_null hsub2 hz_set
    exact hmeas_pos.ne' hzero_m
  by_contra hne
  have hnz : P_w - Q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : (meshCellOpen a b N j).Infinite := Set.Ioo_infinite hlt
  exact hinf ((Finset.finite_toSet _).subset fun x hx ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hnz).mpr (hzero_on x hx)))

/-- $O(h^{p+1})$ $L^2([a, b])$ approximation bound for the upwind Gauss–Radau projection
`dgGaussRadauProj`:
$\int_a^b (w(x) - \mathbb{P}_h^\pm w(x))^2\,dx \le
  C_{\mathrm{GR}}(p)\, h^{2p+2} \int_a^b (w^{(p+1)}(x))^2\,dx$. -/
theorem integral_sub_dgGaussRadauProj_sq_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) (c : ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ ((p + 1 : ℕ)) w) :
    (∫ x in a..b, (w x - (dgGaussRadauProj hab hN p c hw.continuous : ℝ → ℝ) x) ^ 2) ≤
      (2 + 8 * (1 + 2 * ((p + 1 : ℕ) : ℝ) ^ 2) * (1 + ((p + 1 : ℕ) : ℝ) ^ 2)) *
        (meshWidth a b N) ^ (2 * p + 2) * ∫ x in a..b, (iteratedDeriv (p + 1) w x) ^ 2 := by
  have hdx : 0 < meshWidth a b N := meshWidth_pos hab hN
  let piw := (dgGaussRadauProj hab hN p c hw.continuous : ℝ → ℝ)
  have hmem := (dgGaussRadauProj hab hN p c hw.continuous).2
  have hcd_iter : Continuous (fun x ↦ (iteratedDeriv (p + 1) w x) ^ 2) :=
    (hw.continuous_iteratedDeriv (p + 1) (by exact_mod_cast le_rfl)).pow 2
  have hint_cell : ∀ j : Fin N, IntervalIntegrable (fun x ↦ (w x - piw x) ^ 2) volume
      (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := fun j ↦ by
    let Q := cellPoly hmem.2 j
    have hc : Continuous (fun x ↦ (w x - Q.eval x) ^ 2) := (hw.continuous.sub Q.continuous).pow 2
    have hlt := meshNode_lt_succ hab hN j.1
    refine (hc.intervalIntegrable _ _).congr_uIoo fun x hx ↦ ?_
    rw [Set.uIoo_of_le hlt.le] at hx
    dsimp only [piw]
    rw [eqOn_cellPoly hmem.2 j hx]
  have hcell_le : ∀ j : Fin N,
      (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), (w x - piw x) ^ 2) ≤
      (2 + 8 * (1 + 2 * ((p + 1 : ℕ) : ℝ) ^ 2) * (1 + ((p + 1 : ℕ) : ℝ) ^ 2)) *
        (meshWidth a b N) ^ (2 * p + 2) *
        ∫ ξ in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
          (iteratedDeriv (p + 1) w ξ) ^ 2 := fun j ↦ by
    have hcongr := intervalIntegral_eq_eval_cellPoly hab hmem.2 j (fun x y ↦ (w x - y) ^ 2)
    rw [hcongr, cellPoly_dgGaussRadauProj]
    have hrad := (exists_cellRadauPoly hab hN p c hw.continuous j).choose_spec.2.2.2.2
    have htr := cell_traces_sub_dgL2Proj_sq_le hab hN p hw j
    have hbest := (cell_integral_sub_dgL2Proj_sq_le_poly hab hN p hw.continuous j
      (cellTaylorPoly_mem_degreeLE p w (meshNode a b N j.1))).1
    have htay := integral_sub_cellTaylorPoly_sq_le p hw hdx.le (x₀ := meshNode a b N j.1)
    rw [← meshNode_succ] at htay
    have hpow : meshWidth a b N * ((meshWidth a b N) ^ (2 * p + 1)) =
        (meshWidth a b N) ^ (2 * p + 2) := by
      rw [← pow_succ']
    let J_cell := ∫ ξ in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (iteratedDeriv (p + 1) w ξ) ^ 2
    have h1 : (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        (w x - (dgL2Proj hab hN p w : ℝ → ℝ) x) ^ 2) ≤
        (meshWidth a b N) ^ (2 * p + 2) * J_cell := hbest.trans htay
    have hK : 0 ≤ 2 * (1 + 2 * ((p + 1 : ℕ) : ℝ) ^ 2) * meshWidth a b N := by positivity
    calc (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
          (w x - (exists_cellRadauPoly hab hN p c hw.continuous j).choose.eval x) ^ 2)
        ≤ 2 * (1 + 2 * ((p + 1 : ℕ) : ℝ) ^ 2) * meshWidth a b N *
            (2 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2) * (meshWidth a b N) ^ (2 * p + 1) * J_cell) +
          2 * (1 + 2 * ((p + 1 : ℕ) : ℝ) ^ 2) * meshWidth a b N *
            (2 * (1 + ((p + 1 : ℕ) : ℝ) ^ 2) * (meshWidth a b N) ^ (2 * p + 1) * J_cell) +
          2 * ((meshWidth a b N) ^ (2 * p + 2) * J_cell) := by
          linarith [mul_le_mul_of_nonneg_left htr.2 hK, mul_le_mul_of_nonneg_left htr.1 hK]
      _ = (2 + 8 * (1 + 2 * ((p + 1 : ℕ) : ℝ) ^ 2) * (1 + ((p + 1 : ℕ) : ℝ) ^ 2)) *
            (meshWidth a b N) ^ (2 * p + 2) * J_cell := by
          rw [← hpow]; ring
  rw [intervalIntegral_add_cells a b hN hint_cell,
    intervalIntegral_add_cells a b hN (fun j ↦ hcd_iter.intervalIntegrable _ _), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ hcell_le j

end Papers.arxiv_2312_09592
