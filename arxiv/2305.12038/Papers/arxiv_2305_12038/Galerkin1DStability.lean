/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v1), https://arxiv.org/abs/2305.12038v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12038.Galerkin1D

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Discrete Energy Uniqueness, Steady-State Oscillation, and Witness for 1D Galerkin

This module formalizes the discrete real-part energy identity, uniqueness and closed-form
characterization of the baseline 1D Galerkin solution, steady-state (`β = 0`) characteristic
roots and nodal formula, the nonphysical oscillation criterion for `|α| > 1`, and a concrete
non-vacuity witness on `[0, L]` with `N ≥ 1` elements (`L > 0`), building on
`Papers.arxiv_2305_12038.Galerkin1D`.

## Main declarations

* Discrete energy identity & uniqueness: `re_galerkinWeakForm1D_star_self`,
  `galerkinWeakForm1D_unique`, `galerkinRootPlus_pow_ne_galerkinRootMinus_pow`,
  `galerkinWeakForm1D_unique_eq_galerkinNodalSol`.
* Steady-state limit, oscillation criterion & witness: `galerkinRoot_pair_steady`,
  `galerkinNodalSol_steady`, `steady_oscillation_neg_base`,
  `steady_oscillation_alternating_sign`, `exists_galerkin_witness_unsteady`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v1`, Section 2.3):
  * : `re_galerkinWeakForm1D_star_self`, `galerkinWeakForm1D_unique`.
  * : `galerkinRootPlus_pow_ne_galerkinRootMinus_pow`,
    `galerkinWeakForm1D_unique_eq_galerkinNodalSol`.
  * Section 2.3 steady-state oscillation analysis: `galerkinRoot_pair_steady`,
    `galerkinNodalSol_steady`, `steady_oscillation_neg_base`,
    `steady_oscillation_alternating_sign`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2305_12038

/-! ### Discrete Energy Identity, Uniqueness, and Non-Degeneracy -/

section EnergyAndUniqueness

private lemma cell_integral_star_p1Eval_mul_p1Deriv {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (e : Fin (N + 1) → ℂ) {k : ℕ} (hk : k < N) :
    ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
      star (p1Eval L N e x) * p1Deriv L N e x =
      ((star (e ⟨k, by omega⟩) + star (e ⟨k + 1, by omega⟩)) *
        (e ⟨k + 1, by omega⟩ - e ⟨k, by omega⟩)) / 2 := by
  have hh : 0 < L / N := by simpa [uniformMeshStep_zero_left] using Real.uniformMeshStep_pos hL hN
  have hle := Real.uniformMeshNode_mono hL.le N (Nat.le_succ k)
  have hdiff : Real.uniformMeshNode 0 L N (k + 1) - Real.uniformMeshNode 0 L N k = L / N := by
    rw [Real.uniformMeshNode_succ_sub 0 L N k, uniformMeshStep_zero_left]
  let d : ℂ := (e ⟨k + 1, by omega⟩ - e ⟨k, by omega⟩) / ((L / N : ℝ) : ℂ)
  let e0 : ℂ := star (e ⟨k, by omega⟩)
  let e1 : ℂ := star (e ⟨k + 1, by omega⟩)
  have hcongr :
      ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
        star (p1Eval L N e x) * p1Deriv L N e x =
        ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
          (e0 * (((Real.uniformMeshNode 0 L N (k + 1) - x) / (L / N) : ℝ) : ℂ) +
            e1 * (((x - Real.uniformMeshNode 0 L N k) / (L / N) : ℝ) : ℂ)) * d := by
    refine intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ ?_
    rw [p1Eval_eq_on_cell hL hN e hk ⟨hx.1.le, hx.2.le⟩, p1Deriv_eq_on_cell hL hN e hk hx]
    simp [e0, e1, d]
  have hint0 : IntervalIntegrable
      (fun x ↦ (((Real.uniformMeshNode 0 L N (k + 1) - x) / (L / N) : ℝ) : ℂ)) volume
      (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) :=
    (Complex.continuous_ofReal.comp (by fun_prop)).intervalIntegrable _ _
  have hint1 : IntervalIntegrable
      (fun x ↦ (((x - Real.uniformMeshNode 0 L N k) / (L / N) : ℝ) : ℂ)) volume
      (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) :=
    (Complex.continuous_ofReal.comp (by fun_prop)).intervalIntegrable _ _
  have hsplit :
      ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
        (e0 * (((Real.uniformMeshNode 0 L N (k + 1) - x) / (L / N) : ℝ) : ℂ) +
          e1 * (((x - Real.uniformMeshNode 0 L N k) / (L / N) : ℝ) : ℂ)) * d =
        (e0 * (∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
          (((Real.uniformMeshNode 0 L N (k + 1) - x) / (L / N) : ℝ) : ℂ)) +
          e1 * (∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
            (((x - Real.uniformMeshNode 0 L N k) / (L / N) : ℝ) : ℂ))) * d := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add (hint0.const_mul e0) (hint1.const_mul e1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hcongr, hsplit, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_sub_right_div hdiff hh, integral_sub_div hdiff hh]
  simp only [e0, e1, d]
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hLC, hNC]

private lemma cell_integral_star_p1Deriv_mul_p1Deriv {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (e : Fin (N + 1) → ℂ) {k : ℕ} (hk : k < N) :
    ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
      star (p1Deriv L N e x) * p1Deriv L N e x =
      ((‖e ⟨k + 1, by omega⟩ - e ⟨k, by omega⟩‖ ^ 2 / (L / N) : ℝ) : ℂ) := by
  have hh : 0 < L / N := by simpa [uniformMeshStep_zero_left] using Real.uniformMeshStep_pos hL hN
  have hle := Real.uniformMeshNode_mono hL.le N (Nat.le_succ k)
  have hdiff : Real.uniformMeshNode 0 L N (k + 1) - Real.uniformMeshNode 0 L N k = L / N := by
    rw [Real.uniformMeshNode_succ_sub 0 L N k, uniformMeshStep_zero_left]
  let d : ℂ := (e ⟨k + 1, by omega⟩ - e ⟨k, by omega⟩) / ((L / N : ℝ) : ℂ)
  have hcongr :
      ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
        star (p1Deriv L N e x) * p1Deriv L N e x =
        ∫ _ in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
          star d * d := by
    refine intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ ?_
    rw [p1Deriv_eq_on_cell hL hN e hk hx]
  rw [hcongr, intervalIntegral.integral_const, Complex.real_smul, hdiff]
  have hnorm : star d * d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul']
    norm_cast
  rw [hnorm, norm_div, Complex.norm_of_nonneg hh.le, div_pow]
  have hhC : ((L / N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  push_cast
  field_simp [hhC]

private lemma re_half_star_add_mul_sub (u v : ℂ) :
    (((star u + star v) * (v - u)) / 2).re = (‖v‖ ^ 2 - ‖u‖ ^ 2) / 2 := by
  have huv : (star u * v - star v * u).re = 0 := by
    have hconj : star (star u * v) = star v * u := by simp [mul_comm]
    rw [Complex.sub_re, ← hconj, Complex.star_def, Complex.conj_re, sub_self]
  have hu : (star u * u).re = ‖u‖ ^ 2 := by
    rw [RCLike.star_def, Complex.conj_mul']
    norm_cast
  have hv : (star v * v).re = ‖v‖ ^ 2 := by
    rw [RCLike.star_def, Complex.conj_mul']
    norm_cast
  have hexp : (star u + star v) * (v - u) =
      (star v * v - star u * u) + (star u * v - star v * u) := by ring
  rw [Complex.div_ofNat_re, hexp, Complex.add_re, Complex.sub_re, hu, hv, huv, add_zero]

/-- Real-part energy identity for real-coefficient 1D Galerkin weak form tested with `star e`:
the unsteady `i ω` term vanishes in real part, the convective `a` term telescopes to boundary
norms, and the diffusive `κ` term yields `κ * ∑ k : Fin N, ‖e_{k + 1} - e_k‖² / h`. -/
theorem re_galerkinWeakForm1D_star_self (a ω κ : ℝ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (e : Fin (N + 1) → ℂ) :
    (galerkinWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N (fun i ↦ star (e i)) e).re =
      (a / 2) * (‖e (Fin.last N)‖ ^ 2 - ‖e 0‖ ^ 2) +
        κ * ∑ k : Fin N, ‖e k.succ - e k.castSucc‖ ^ 2 / (L / N) := by
  have hw_eval : p1Eval L N (fun i ↦ star (e i)) = fun x ↦ star (p1Eval L N e x) := by
    ext x; exact p1Eval_star L N e x
  have hw_deriv : p1Deriv L N (fun i ↦ star (e i)) = fun x ↦ star (p1Deriv L N e x) := by
    ext x; exact p1Deriv_star L N e x
  have h1_re : (inner1D L (p1Eval L N (fun i ↦ star (e i)))
      (fun x ↦ Complex.I * (ω : ℂ) * p1Eval L N e x)).re = 0 := by
    rw [inner1D_def, hw_eval]
    have hconst : (fun x ↦ star (p1Eval L N e x) * (Complex.I * (ω : ℂ) * p1Eval L N e x)) =
        fun x ↦ (Complex.I * (ω : ℂ)) * ((‖p1Eval L N e x‖ ^ 2 : ℝ) : ℂ) := by
      ext x
      have hsq : star (p1Eval L N e x) * p1Eval L N e x = ((‖p1Eval L N e x‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul']; norm_cast
      calc
        star (p1Eval L N e x) * (Complex.I * (ω : ℂ) * p1Eval L N e x)
          = (Complex.I * (ω : ℂ)) * (star (p1Eval L N e x) * p1Eval L N e x) := by ring
        _ = (Complex.I * (ω : ℂ)) * ((‖p1Eval L N e x‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
    rw [hconst, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      mul_assoc, ← Complex.ofReal_mul, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
  have hint_conv : ∀ k : ℕ, k < N →
      IntervalIntegrable (fun x ↦ star (p1Eval L N e x) * p1Deriv L N e x) volume
        (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) := by
    intro k hk
    let d : ℂ := (e ⟨k + 1, by omega⟩ - e ⟨k, by omega⟩) / ((L / N : ℝ) : ℂ)
    have hcont : Continuous (fun x ↦ star (p1Eval L N e x) * d) :=
      (Complex.continuous_conj.comp (continuous_p1Eval L N e)).mul continuous_const
    refine (hcont.intervalIntegrable _ _).congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le (Real.uniformMeshNode_mono hL.le N (Nat.le_succ k))] at hx
    rw [p1Deriv_eq_on_cell hL hN e hk hx]
  have h2_re : (inner1D L (p1Eval L N (fun i ↦ star (e i)))
      (fun x ↦ (a : ℂ) * p1Deriv L N e x)).re =
      (a / 2) * (‖e (Fin.last N)‖ ^ 2 - ‖e 0‖ ^ 2) := by
    rw [inner1D_def, hw_eval]
    have hmul : (fun x ↦ star (p1Eval L N e x) * ((a : ℂ) * p1Deriv L N e x)) =
        fun x ↦ (a : ℂ) * (star (p1Eval L N e x) * p1Deriv L N e x) := by
      ext x; ring
    rw [hmul, intervalIntegral.integral_const_mul,
      sum_intervalIntegral_uniformMesh_cells hN hint_conv, Complex.re_ofReal_mul, Complex.re_sum]
    have hterm : ∑ k ∈ Finset.range N,
        (∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
          star (p1Eval L N e x) * p1Deriv L N e x).re =
        ∑ k ∈ Finset.range N,
          ((fun j ↦ if hj : j < N + 1 then ‖e ⟨j, hj⟩‖ ^ 2 / 2 else 0) (k + 1) -
            (fun j ↦ if hj : j < N + 1 then ‖e ⟨j, hj⟩‖ ^ 2 / 2 else 0) k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k < N := Finset.mem_range.mp hk
      rw [cell_integral_star_p1Eval_mul_p1Deriv hL hN e hkN, re_half_star_add_mul_sub]
      simp only [show k + 1 < N + 1 by omega, show k < N + 1 by omega, dite_true]
      ring
    rw [hterm, Finset.sum_range_sub (fun j ↦ if hj : j < N + 1 then ‖e ⟨j, hj⟩‖ ^ 2 / 2 else 0)]
    simp only [Nat.lt_succ_self, Nat.zero_lt_succ, dite_true]
    have hlast : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N := rfl
    have hzero : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
    rw [hlast, hzero]
    ring
  have hint_diff : ∀ k : ℕ, k < N →
      IntervalIntegrable (fun x ↦ star (p1Deriv L N e x) * p1Deriv L N e x) volume
        (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) := by
    intro k hk
    let d : ℂ := (e ⟨k + 1, by omega⟩ - e ⟨k, by omega⟩) / ((L / N : ℝ) : ℂ)
    refine intervalIntegrable_const (c := star d * d).congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le (Real.uniformMeshNode_mono hL.le N (Nat.le_succ k))] at hx
    rw [p1Deriv_eq_on_cell hL hN e hk hx]
  have h3_re : (inner1D L (p1Deriv L N (fun i ↦ star (e i)))
      (fun x ↦ (κ : ℂ) * p1Deriv L N e x)).re =
      κ * ∑ k : Fin N, ‖e k.succ - e k.castSucc‖ ^ 2 / (L / N) := by
    rw [inner1D_def, hw_deriv]
    have hmul : (fun x ↦ star (p1Deriv L N e x) * ((κ : ℂ) * p1Deriv L N e x)) =
        fun x ↦ (κ : ℂ) * (star (p1Deriv L N e x) * p1Deriv L N e x) := by
      ext x; ring
    rw [hmul, intervalIntegral.integral_const_mul,
      sum_intervalIntegral_uniformMesh_cells hN hint_diff, Complex.re_ofReal_mul, Complex.re_sum,
      ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [cell_integral_star_p1Deriv_mul_p1Deriv hL hN e k.isLt, Complex.ofReal_re]
    rfl
  rw [galerkinWeakForm1D_def, Complex.add_re, Complex.add_re, h1_re, h2_re, h3_re, zero_add]

/-- Uniqueness of the baseline 1D Galerkin solution for real parameters `a ω : ℝ` and `κ > 0`,
`L > 0`, `N ≥ 1`. -/
theorem galerkinWeakForm1D_unique (a ω : ℝ) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) {U₁ U₂ : Fin (N + 1) → ℂ}
    (h0 : U₁ 0 = U₂ 0) (hN_end : U₁ (Fin.last N) = U₂ (Fin.last N))
    (h1 : ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
      galerkinWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N w U₁ = 0)
    (h2 : ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
      galerkinWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N w U₂ = 0) :
    U₁ = U₂ := by
  let e : Fin (N + 1) → ℂ := U₁ - U₂
  have he0 : e 0 = 0 := sub_eq_zero.mpr h0
  have heN : e (Fin.last N) = 0 := sub_eq_zero.mpr hN_end
  let w : Fin (N + 1) → ℂ := fun i ↦ star (e i)
  have hw0 : w 0 = 0 := by simp [w, he0]
  have hwN : w (Fin.last N) = 0 := by simp [w, heN]
  have hdiff_weak : galerkinWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N w e = 0 := by
    have hsub := congrArg₂ (· - ·) (h1 w hw0 hwN) (h2 w hw0 hwN)
    rw [sub_self] at hsub
    have hlin : galerkinWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N w U₁ -
        galerkinWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N w U₂ =
        galerkinWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N w e := by
      rw [galerkinWeakForm1D_eq_sum _ _ _ hL hN w U₁, galerkinWeakForm1D_eq_sum _ _ _ hL hN w U₂,
        galerkinWeakForm1D_eq_sum _ _ _ hL hN w e, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      simp [e, mul_sub]
    rwa [hlin] at hsub
  have hre := congrArg Complex.re hdiff_weak
  rw [re_galerkinWeakForm1D_star_self a ω κ hL hN e, he0, heN, norm_zero, sub_self, mul_zero,
    zero_add, Complex.zero_re, mul_eq_zero, or_iff_right hκ.ne'] at hre
  have hh : 0 < L / N := by simpa [uniformMeshStep_zero_left] using Real.uniformMeshStep_pos hL hN
  have hstep : ∀ k : ℕ, ∀ hk : k < N, e ⟨k + 1, by omega⟩ = e ⟨k, by omega⟩ := by
    intro k hk
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ div_nonneg (sq_nonneg _) hh.le)).mp
      hre ⟨k, hk⟩ (Finset.mem_univ _)
    rwa [div_eq_zero_iff, or_iff_left hh.ne', sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hzero
  have he_all : ∀ k : ℕ, ∀ hk : k < N + 1, e ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero => intro _; exact he0
    | succ k ih => intro hk; rw [hstep k (by omega), ih (by omega)]
  ext i
  exact sub_eq_zero.mp (he_all i.1 i.isLt)

/-- Non-degeneracy of `ρ₁^N - ρ₂^N` for real `a ω : ℝ`, `κ > 0`, `L > 0`, `N ≥ 1`, with
`α ≠ 0 ∨ β ≠ 0` and `1 - α - i β ≠ 0`. -/
theorem galerkinRootPlus_pow_ne_galerkinRootMinus_pow {a ω κ L : ℝ}
    (hκ : 0 < κ) (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (hαβ : elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) ≠ 0 ∨
      elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) ≠ 0)
    (hden : 1 - elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) -
      Complex.I * elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) ≠ 0) :
    galerkinRootPlus (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
        (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)) ^ N ≠
      galerkinRootMinus (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
        (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)) ^ N := by
  let α := elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
  let β := elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
  let αr : ℝ := a * (L / N) / (2 * κ)
  let βr : ℝ := ω * (L / N) ^ 2 / (6 * κ)
  have hα_eq : α = (αr : ℂ) := by simp [α, αr, elemPeclet_def]
  have hβ_eq : β = (βr : ℂ) := by simp [β, βr, elemWomersley_def]
  have hdisc_ne : galerkinDisc α β ≠ 0 := by
    intro h0
    have hdisc_eq : galerkinDisc α β =
        ((αr ^ 2 - 3 * βr ^ 2 : ℝ) : ℂ) + ((6 * βr : ℝ) : ℂ) * Complex.I := by
      rw [galerkinDisc_def, hα_eq, hβ_eq]; push_cast; ring
    rw [hdisc_eq] at h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.zero_im] at him
    have hβr0 : βr = 0 := by linarith
    have hre := congrArg Complex.re h0
    simp only [hβr0, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, Complex.zero_re] at hre
    have hαr0 : αr = 0 := by nlinarith
    rcases hαβ with hα0 | hβ0
    · exact hα0 (show α = 0 by rw [hα_eq, hαr0, Complex.ofReal_zero])
    · exact hβ0 (show β = 0 by rw [hβ_eq, hβr0, Complex.ofReal_zero])
  have hsqrt_ne : (galerkinDisc α β) ^ ((1 / 2 : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hdisc_ne)
  have hroots_ne : galerkinRootPlus α β ≠ galerkinRootMinus α β := by
    intro heq
    have hdiff : galerkinRootPlus α β - galerkinRootMinus α β = 0 := sub_eq_zero.mpr heq
    rw [galerkinRootPlus_def, galerkinRootMinus_def,
      show (1 + 2 * Complex.I * β + galerkinDisc α β ^ (1 / 2 : ℂ)) / (1 - α - Complex.I * β) -
        (1 + 2 * Complex.I * β - galerkinDisc α β ^ (1 / 2 : ℂ)) / (1 - α - Complex.I * β) =
        (2 * galerkinDisc α β ^ (1 / 2 : ℂ)) / (1 - α - Complex.I * β) by ring,
      div_eq_zero_iff] at hdiff
    rcases hdiff with h2s | hden0
    · exact hsqrt_ne (by simpa using h2s)
    · exact hden hden0
  intro hpow
  let d : Fin (N + 1) → ℂ := fun i ↦ galerkinRootPlus α β ^ i.1 - galerkinRootMinus α β ^ i.1
  have hd0 : d 0 = 0 := by simp [d]
  have hdN : d (Fin.last N) = 0 := sub_eq_zero.mpr hpow
  have hd_weak : ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
      galerkinWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N w d = 0 := by
    refine (galerkinWeakForm1D_eq_zero_iff_discreteStencil
      (Complex.ofReal_ne_zero.mpr hκ.ne') hL hN
      (fun k ↦ galerkinRootPlus α β ^ k - galerkinRootMinus α β ^ k)).mpr ?_
    intro A hA1 _
    have h1 := discreteStencil_const_mul_pow (discreteCharPoly_galerkinRootPlus hden) 1 hA1
    have h2 := discreteStencil_const_mul_pow (discreteCharPoly_galerkinRootMinus hden) 1 hA1
    have hcomb := discreteStencil_linear_comb h1 h2 1 (-1)
    have heq : (fun k ↦ 1 * (1 * galerkinRootPlus α β ^ k) +
        (-1) * (1 * galerkinRootMinus α β ^ k)) =
        fun k ↦ galerkinRootPlus α β ^ k - galerkinRootMinus α β ^ k := by ext k; ring
    rwa [heq] at hcomb
  have hzero_weak : ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
      galerkinWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N w 0 = 0 := fun w _ _ ↦ by
    rw [galerkinWeakForm1D_def, inner1D_def, inner1D_def, inner1D_def]
    simp
  have hd1 := congrFun (galerkinWeakForm1D_unique a ω hκ hL hN hd0 hdN hd_weak hzero_weak)
    ⟨1, by omega⟩
  simp only [d, Pi.zero_apply, pow_one, sub_eq_zero] at hd1
  exact hroots_ne hd1

/-- Existence and uniqueness of the closed-form Galerkin solution `galerkinNodalSol` (Eq. `1d-gal`)
for real `a ω : ℝ`, `κ > 0`, `L > 0`, `N ≥ 1` with `α ≠ 0 ∨ β ≠ 0` and `1 - α - i β ≠ 0`. -/
theorem galerkinWeakForm1D_unique_eq_galerkinNodalSol {a ω κ L : ℝ}
    (hκ : 0 < κ) (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (hαβ : elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) ≠ 0 ∨
      elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) ≠ 0)
    (hden : 1 - elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) -
      Complex.I * elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) ≠ 0) :
    let α := elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
    let β := elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
    let U₀ : Fin (N + 1) → ℂ := fun i ↦ galerkinNodalSol α β N i.1
    U₀ 0 = 0 ∧ U₀ (Fin.last N) = 1 ∧
      (∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
        galerkinWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N w U₀ = 0) ∧
      (∀ U : Fin (N + 1) → ℂ, U 0 = 0 → U (Fin.last N) = 1 →
        (∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
          galerkinWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N w U = 0) →
        U = U₀) := by
  let α := elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
  let β := elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
  have hpow := galerkinRootPlus_pow_ne_galerkinRootMinus_pow hκ hL hN hαβ hden
  have hU0 : (fun i : Fin (N + 1) ↦ galerkinNodalSol α β N i.1) 0 = 0 :=
    galerkinNodalSol_zero α β N
  have hUN : (fun i : Fin (N + 1) ↦ galerkinNodalSol α β N i.1) (Fin.last N) = 1 :=
    galerkinNodalSol_self hpow
  have hU_weak : ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
      galerkinWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N w
        (fun i ↦ galerkinNodalSol α β N i.1) = 0 :=
    galerkinWeakForm1D_galerkinNodalSol (Complex.ofReal_ne_zero.mpr hκ.ne') hL hN hden
  exact ⟨hU0, hUN, hU_weak, fun U h0 hN_end hU ↦ galerkinWeakForm1D_unique a ω hκ hL hN
    (h0.trans hU0.symm) (hN_end.trans hUN.symm) hU hU_weak⟩

end EnergyAndUniqueness

/-! ### Steady-State Analysis, Nonphysical Oscillation Criterion, and Non-Vacuity Witness -/

section SteadyStateAndWitness

private lemma cpow_half_sq_ofReal (α : ℝ) :
    (galerkinDisc (α : ℂ) 0) ^ ((1 / 2 : ℂ)) = ((|α| : ℝ) : ℂ) := by
  rw [galerkinDisc_def]
  have hdisc : (α : ℂ) ^ 2 - 3 * (0 : ℂ) ^ 2 + 6 * Complex.I * 0 = ((α ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hdisc, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (sq_nonneg α) (1 / 2 : ℝ), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs]

private lemma steady_roots_explicit {α : ℝ} (hα1 : α ≠ 1) :
    (galerkinRootPlus (α : ℂ) 0 = (((1 + α) / (1 - α) : ℝ) : ℂ) ∧
        galerkinRootMinus (α : ℂ) 0 = 1) ∨
      (galerkinRootPlus (α : ℂ) 0 = 1 ∧
        galerkinRootMinus (α : ℂ) 0 = (((1 + α) / (1 - α) : ℝ) : ℂ)) := by
  have hden : (1 - (α : ℂ)) ≠ 0 := by
    intro h
    apply hα1
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hp : galerkinRootPlus (α : ℂ) 0 = (1 + ((|α| : ℝ) : ℂ)) / (1 - (α : ℂ)) := by
    rw [galerkinRootPlus_def, cpow_half_sq_ofReal]; simp
  have hm : galerkinRootMinus (α : ℂ) 0 = (1 - ((|α| : ℝ) : ℂ)) / (1 - (α : ℂ)) := by
    rw [galerkinRootMinus_def, cpow_half_sq_ofReal]; simp
  rw [hp, hm]
  rcases le_or_gt 0 α with hpos | hneg
  · refine Or.inl ⟨?_, ?_⟩
    · rw [abs_of_nonneg hpos]; push_cast; rfl
    · rw [abs_of_nonneg hpos, div_self hden]
  · refine Or.inr ⟨?_, ?_⟩
    · rw [abs_of_neg hneg, Complex.ofReal_neg, ← sub_eq_add_neg, div_self hden]
    · rw [abs_of_neg hneg]; push_cast; ring

/-- Steady-state characteristic root pair (`β = 0`): for `α : ℝ` with `α ≠ 1`,
`{ρ₁, ρ₂} = {1, (1 + α) / (1 - α)}`. -/
theorem galerkinRoot_pair_steady {α : ℝ} (hα1 : α ≠ 1) :
    ({galerkinRootPlus (α : ℂ) 0, galerkinRootMinus (α : ℂ) 0} : Set ℂ) =
      {(1 : ℂ), (((1 + α) / (1 - α) : ℝ) : ℂ)} := by
  rcases steady_roots_explicit hα1 with ⟨hp, hm⟩ | ⟨hp, hm⟩
  · rw [hp, hm, Set.pair_comm]
  · rw [hp, hm]

/-- Closed-form steady-state nodal solution (`β = 0`): for `α : ℝ` with `α ≠ 1`,
`galerkinNodalSol α 0 N A = (((1 + α) / (1 - α)) ^ A - 1) / (((1 + α) / (1 - α)) ^ N - 1)`. -/
theorem galerkinNodalSol_steady {α : ℝ} (hα1 : α ≠ 1) (N A : ℕ) :
    galerkinNodalSol (α : ℂ) 0 N A =
      (((((1 + α) / (1 - α) : ℝ) : ℂ) ^ A - 1) /
        ((((1 + α) / (1 - α) : ℝ) : ℂ) ^ N - 1)) := by
  rw [galerkinNodalSol_def]
  rcases steady_roots_explicit hα1 with ⟨hp, hm⟩ | ⟨hp, hm⟩
  · rw [hp, hm, one_pow, one_pow]
  · rw [hp, hm, one_pow, one_pow,
      show (1 - (((1 + α) / (1 - α) : ℝ) : ℂ) ^ A) / (1 - (((1 + α) / (1 - α) : ℝ) : ℂ) ^ N) =
        (-((((1 + α) / (1 - α) : ℝ) : ℂ) ^ A - 1)) /
          (-((((1 + α) / (1 - α) : ℝ) : ℂ) ^ N - 1)) by ring,
      neg_div_neg_eq]

/-- Nonphysical oscillation criterion (`|α| > 1`): when `1 < |α|`, the steady root
`r := (1 + α) / (1 - α)` is strictly negative. -/
theorem steady_oscillation_neg_base {α : ℝ} (hα : 1 < |α|) :
    (1 + α) / (1 - α) < 0 := by
  rcases lt_abs.mp hα with hpos | hneg
  · exact div_neg_of_pos_of_neg (by linarith) (by linarith)
  · exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- Alternating-sign oscillation (`|α| > 1`): for every node index `A : ℕ`,
`(-1)^A * ((1 + α) / (1 - α)) ^ A > 0`. -/
theorem steady_oscillation_alternating_sign {α : ℝ} (hα : 1 < |α|) (A : ℕ) :
    0 < (-1 : ℝ) ^ A * ((1 + α) / (1 - α)) ^ A := by
  have hr : (1 + α) / (1 - α) < 0 := steady_oscillation_neg_base hα
  rw [← mul_pow]
  exact pow_pos (by linarith) A

/-- Concrete non-vacuity witness for the 1D time-spectral Galerkin theorem (`a = 2, ω = 1, κ = 1,
L = 2, N = 2`, giving `h = 1, α = 1, β = 1 / 6`): all hypotheses are jointly satisfied,
`ρ₁^2 ≠ ρ₂^2`, `galerkinNodalSol` is the unique Galerkin solution, and its interior nodal value is
`U 1 = -1 / 40 - (3 / 40) * I ≠ 0`. -/
theorem exists_galerkin_witness_unsteady :
    let a : ℝ := 2
    let ω : ℝ := 1
    let κ : ℝ := 1
    let L : ℝ := 2
    let N : ℕ := 2
    let α := elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
    let β := elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
    let U₀ : Fin (N + 1) → ℂ := fun i ↦ galerkinNodalSol α β N i.1
    α = 1 ∧ β = (1 / 6 : ℂ) ∧ 1 - α - Complex.I * β ≠ 0 ∧
      galerkinRootPlus α β ^ N ≠ galerkinRootMinus α β ^ N ∧
      U₀ 0 = 0 ∧ U₀ (Fin.last N) = 1 ∧
      U₀ ⟨1, by omega⟩ = -1 / 40 - (3 / 40 : ℂ) * Complex.I ∧
      U₀ ⟨1, by omega⟩ ≠ 0 ∧
      (∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
        galerkinWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N w U₀ = 0) ∧
      (∀ U : Fin (N + 1) → ℂ, U 0 = 0 → U (Fin.last N) = 1 →
        (∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
          galerkinWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N w U = 0) →
        U = U₀) := by
  dsimp only
  have hα : elemPeclet ((2 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ) = 1 := by
    rw [elemPeclet_def]; norm_num
  have hβ :
      elemWomersley ((1 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ) = 1 / 6 := by
    rw [elemWomersley_def]; norm_num
  have hden :
      1 - elemPeclet ((2 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ) -
        Complex.I *
          elemWomersley ((1 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ) ≠ 0 := by
    rw [hα, hβ]
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hαβ : elemPeclet ((2 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ) ≠ 0 ∨
      elemWomersley ((1 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ) ≠ 0 :=
    Or.inl (by rw [hα]; exact one_ne_zero)
  have hpow := galerkinRootPlus_pow_ne_galerkinRootMinus_pow (a := 2) (ω := 1) (κ := 1) (L := 2)
    (N := 2) zero_lt_one (by norm_num) (by omega) hαβ hden
  obtain ⟨hU0, hUN, hU_weak, hU_uniq⟩ := galerkinWeakForm1D_unique_eq_galerkinNodalSol
    (a := 2) (ω := 1) (κ := 1) (L := 2) (N := 2) zero_lt_one (by norm_num) (by omega) hαβ hden
  have hU1 : galerkinNodalSol (elemPeclet ((2 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ)
      ((1 : ℝ) : ℂ)) (elemWomersley ((1 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ))
      2 1 = -1 / 40 - (3 / 40 : ℂ) * Complex.I := by
    have hsten := discreteStencil_galerkinNodalSol hden 2 (A := 1) le_rfl
    have hpow' : galerkinRootPlus 1 (1 / 6) ^ 2 ≠ galerkinRootMinus 1 (1 / 6) ^ 2 := by
      have hp := hpow
      rw [hα, hβ] at hp
      exact hp
    rw [discreteStencil_def, hα, hβ, show (1 + 1 : ℕ) = 2 by rfl, galerkinNodalSol_zero,
      galerkinNodalSol_self hpow'] at hsten
    have hcoeff : 4 * Complex.I * (1 / 6 : ℂ) + 2 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
    have hcalc : galerkinNodalSol 1 (1 / 6) 2 1 =
        -(Complex.I * (1 / 6 : ℂ)) / (4 * Complex.I * (1 / 6 : ℂ) + 2) :=
      (eq_div_iff hcoeff).mpr (by linear_combination hsten)
    rw [hα, hβ, hcalc]
    apply Complex.ext
    · norm_num [Complex.div_re, Complex.div_im, Complex.normSq]
    · norm_num [Complex.div_re, Complex.div_im, Complex.normSq]
  have hU1_ne : galerkinNodalSol (elemPeclet ((2 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ)
      ((1 : ℝ) : ℂ)) (elemWomersley ((1 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ))
      2 1 ≠ 0 := by
    rw [hU1]
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  exact ⟨hα, hβ, hden, hpow, hU0, hUN, hU1, hU1_ne, hU_weak, hU_uniq⟩

end SteadyStateAndWitness

end Papers.arxiv_2305_12038

end
