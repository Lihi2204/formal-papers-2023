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

public import Papers.arxiv_2305_12038.OneDimExact

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# 1D Time-Spectral Convection-Diffusion BVP Uniqueness and Time-Domain Lift

Formalization of energy-method uniqueness for the one-dimensional time-spectral
convection-diffusion boundary value problem, time-domain reconstruction
$\hat{\phi}(x, t) = \mathrm{Re}(\phi(x) e^{i \omega t})$, PDE lift, and a concrete
non-vacuity witness building on `Papers.arxiv_2305_12038.OneDimExact`.

## Main declarations

- **1D frequency-domain BVP uniqueness**:
  `Papers.arxiv_2305_12038.bvp1D_unique_on`,
  `Papers.arxiv_2305_12038.bvp1D_unique`,
  `Papers.arxiv_2305_12038.eqOn_exactSol1D_of_bvp`.
- **Time-domain correspondence and PDE lift**:
  `Papers.arxiv_2305_12038.timeDomainSol`,
  `Papers.arxiv_2305_12038.timeDomainSol_def`,
  `Papers.arxiv_2305_12038.timeDomainSol_eq_re_cos_sub_im_sin`,
  `Papers.arxiv_2305_12038.complex_norm_eq_sqrt_re_sq_add_im_sq`,
  `Papers.arxiv_2305_12038.complex_tan_arg_eq_im_div_re`,
  `Papers.arxiv_2305_12038.timeDomainSol_eq_norm_mul_cos_add_arg`,
  `Papers.arxiv_2305_12038.hasDerivAt_timeDomainSol_time`,
  `Papers.arxiv_2305_12038.hasDerivAt_timeDomainSol_space`,
  `Papers.arxiv_2305_12038.timeDomainSol_pde_of_fourier`,
  `Papers.arxiv_2305_12038.timeDomainSol_zero_of_eq_zero`,
  `Papers.arxiv_2305_12038.timeDomainSol_L_of_eq_one`,
  `Papers.arxiv_2305_12038.timeDomainSol_solves_time_bvp`,
  `Papers.arxiv_2305_12038.timeDomainSol_exactSol1D_solves`.
- **Non-vacuity witness**:
  `Papers.arxiv_2305_12038.exactSol1D_witness_unit`.

## Source correspondence

`main.tex` (Sections 2.1–2.2, ):
-  and : energy-method BVP uniqueness (`bvp1D_unique_on`,
  `bvp1D_unique`, `eqOn_exactSol1D_of_bvp`).
-  and : `timeDomainSol`, `timeDomainSol_eq_re_cos_sub_im_sin`,
  amplitude/phase relations, `timeDomainSol_eq_norm_mul_cos_add_arg`,
  `timeDomainSol_solves_time_bvp`, `timeDomainSol_exactSol1D_solves`, and concrete non-vacuity
  witness `exactSol1D_witness_unit`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped Topology

namespace Papers.arxiv_2305_12038

/-! ### 1. Energy-Method BVP Uniqueness -/

private lemma eq_zero_on_Ioo_of_continuousOn_nonneg_integral_zero {g : ℝ → ℝ} {L : ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 L))
    (hg_nonneg : ∀ x ∈ Set.Icc 0 L, 0 ≤ g x) (hg_int : ∫ x in (0 : ℝ)..L, g x = 0) :
    ∀ x ∈ Set.Ioo 0 L, g x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < g x := lt_of_le_of_ne (hg_nonneg x (Set.Ioo_subset_Icc_self hx)) (Ne.symm hne)
  have hcontAt : ContinuousAt g x :=
    (hg_cont x (Set.Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hev : ∀ᶠ y in 𝓝 x, y ∈ Set.Ioo 0 L ∧ 0 < g y :=
    Filter.Eventually.and (isOpen_Ioo.mem_nhds hx) (hcontAt.eventually (Ioi_mem_nhds hpos))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hev
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_lt : ε < δ := half_lt_self hδ_pos
  have hmem_a : x - ε ∈ Set.Ioo 0 L :=
    (hball (by rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
      abs_of_pos hε_pos]; exact hε_lt)).1
  have hmem_b : x + ε ∈ Set.Ioo 0 L :=
    (hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos hε_pos]; exact hε_lt)).1
  let c : ℝ := x - ε
  let d : ℝ := x + ε
  have h0c : 0 ≤ c := hmem_a.1.le
  have hcd : c < d := by dsimp [c, d]; linarith
  have hdL : d ≤ L := hmem_b.2.le
  have hint_0c : IntervalIntegrable g MeasureTheory.volume 0 c :=
    (hg_cont.mono (Set.Icc_subset_Icc_right (hcd.le.trans hdL))).intervalIntegrable_of_Icc h0c
  have hint_cd : IntervalIntegrable g MeasureTheory.volume c d :=
    (hg_cont.mono (Set.Icc_subset_Icc h0c hdL)).intervalIntegrable_of_Icc hcd.le
  have hint_dL : IntervalIntegrable g MeasureTheory.volume d L :=
    (hg_cont.mono (Set.Icc_subset_Icc_left (h0c.trans hcd.le))).intervalIntegrable_of_Icc hdL
  have hpos_cd : 0 < ∫ y in c..d, g y := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hint_cd ?_ hcd
    intro y hy
    rcases hy with ⟨hy1, hy2⟩
    dsimp [c, d, ε] at hy1 hy2
    have hy_ball : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact (hball hy_ball).2
  have hnonneg_0c : 0 ≤ ∫ y in (0 : ℝ)..c, g y :=
    intervalIntegral.integral_nonneg h0c fun y hy ↦
      hg_nonneg y ⟨hy.1, hy.2.trans (hcd.le.trans hdL)⟩
  have hnonneg_dL : 0 ≤ ∫ y in d..L, g y :=
    intervalIntegral.integral_nonneg hdL fun y hy ↦
      hg_nonneg y ⟨(h0c.trans hcd.le).trans hy.1, hy.2⟩
  have hsplit :
      ∫ y in (0 : ℝ)..L, g y =
        (∫ y in (0 : ℝ)..c, g y) + (∫ y in c..d, g y) + ∫ y in d..L, g y := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals hint_0c hint_cd).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_0c.trans hint_cd) hint_dL).symm
    rw [h1] at h2
    exact h2
  linarith [hg_int, hsplit]

/-- Energy-method uniqueness for the 1D boundary value problem on `[0, L]` under
`ContinuousOn`/`HasDerivAt` hypotheses: two solutions of $i \omega \phi + a \phi' = \kappa \phi''$
agreeing at $0$ and $L$ coincide on `[0, L]`. -/
theorem bvp1D_unique_on {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) {φ₁ φ₂ : ℝ → ℂ}
    (hφ₁_cont : ContinuousOn φ₁ (Set.Icc 0 L))
    (hφ₂_cont : ContinuousOn φ₂ (Set.Icc 0 L))
    (hφ₁_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt φ₁ (deriv φ₁ x) x)
    (hφ₂_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt φ₂ (deriv φ₂ x) x)
    (hφ₁'_cont : ContinuousOn (deriv φ₁) (Set.Icc 0 L))
    (hφ₂'_cont : ContinuousOn (deriv φ₂) (Set.Icc 0 L))
    (hφ₁'_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt (deriv φ₁) (deriv (deriv φ₁) x) x)
    (hφ₂'_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt (deriv φ₂) (deriv (deriv φ₂) x) x)
    (hφ₁''_cont : ContinuousOn (deriv (deriv φ₁)) (Set.Icc 0 L))
    (hφ₂''_cont : ContinuousOn (deriv (deriv φ₂)) (Set.Icc 0 L))
    (hode₁ : ∀ x ∈ Set.Ioo 0 L,
      Complex.I * (ω : ℂ) * φ₁ x + (a : ℂ) * deriv φ₁ x = (κ : ℂ) * deriv (deriv φ₁) x)
    (hode₂ : ∀ x ∈ Set.Ioo 0 L,
      Complex.I * (ω : ℂ) * φ₂ x + (a : ℂ) * deriv φ₂ x = (κ : ℂ) * deriv (deriv φ₂) x)
    (h0 : φ₁ 0 = φ₂ 0) (hL_bc : φ₁ L = φ₂ L) :
    Set.EqOn φ₁ φ₂ (Set.Icc 0 L) := by
  let u : ℝ → ℂ := fun x ↦ φ₁ x - φ₂ x
  let u' : ℝ → ℂ := fun x ↦ deriv φ₁ x - deriv φ₂ x
  let u'' : ℝ → ℂ := fun x ↦ deriv (deriv φ₁) x - deriv (deriv φ₂) x
  have hu_cont : ContinuousOn u (Set.Icc 0 L) := hφ₁_cont.sub hφ₂_cont
  have hu'_cont : ContinuousOn u' (Set.Icc 0 L) := hφ₁'_cont.sub hφ₂'_cont
  have hu''_cont : ContinuousOn u'' (Set.Icc 0 L) := hφ₁''_cont.sub hφ₂''_cont
  have hu_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (u' x) x :=
    fun x hx ↦ (hφ₁_deriv x hx).sub (hφ₂_deriv x hx)
  have hu'_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u' (u'' x) x :=
    fun x hx ↦ (hφ₁'_deriv x hx).sub (hφ₂'_deriv x hx)
  have hu0 : u 0 = 0 := sub_eq_zero.mpr h0
  have huL : u L = 0 := sub_eq_zero.mpr hL_bc
  have hu_ode : ∀ x ∈ Set.Ioo 0 L,
      Complex.I * (ω : ℂ) * u x + (a : ℂ) * u' x - (κ : ℂ) * u'' x = 0 := by
    intro x hx
    linear_combination hode₁ x hx - hode₂ x hx
  have hstar_cont : ContinuousOn (fun x ↦ star (u x)) (Set.Icc 0 L) :=
    Complex.conjCLE.continuous.comp_continuousOn hu_cont
  have hstar_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun y ↦ star (u y)) (star (u' x)) x :=
    fun x hx ↦ (hu_deriv x hx).star
  have hu''_int : IntervalIntegrable u'' MeasureTheory.volume 0 L :=
    hu''_cont.intervalIntegrable_of_Icc hL.le
  have hstar'_int : IntervalIntegrable (fun x ↦ star (u' x)) MeasureTheory.volume 0 L :=
    (Complex.conjCLE.continuous.comp_continuousOn hu'_cont).intervalIntegrable_of_Icc hL.le
  have hibp :
      ∫ x in (0 : ℝ)..L, u' x * star (u' x) =
        u' L * star (u L) - u' 0 * star (u 0) - ∫ x in (0 : ℝ)..L, u'' x * star (u x) := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := 0) (b := L) (u := u') (v := fun x ↦ star (u x))
      (by simpa [Set.uIcc_of_le hL.le] using hu'_cont)
      (by simpa [Set.uIcc_of_le hL.le] using hstar_cont)
      (by simpa [min_eq_left hL.le, max_eq_right hL.le] using hu'_deriv)
      (by simpa [min_eq_left hL.le, max_eq_right hL.le] using hstar_deriv)
      hu''_int hstar'_int
    exact h1
  have hibp_zero :
      ∫ x in (0 : ℝ)..L, u'' x * star (u x) = -∫ x in (0 : ℝ)..L, u' x * star (u' x) := by
    rw [hu0, huL, star_zero, mul_zero, mul_zero, sub_self, zero_sub] at hibp
    rw [hibp, neg_neg]
  have hconv_deriv : ∀ x ∈ Set.Ioo 0 L,
      HasDerivAt (fun y ↦ (u y * star (u y)).re / 2) (u' x * star (u x)).re x := by
    intro x hx
    have hmul : HasDerivAt (fun y ↦ u y * star (u y))
        (u' x * star (u x) + u x * star (u' x)) x :=
      (hu_deriv x hx).mul (hstar_deriv x hx)
    have hre : HasDerivAt (fun y ↦ (u y * star (u y)).re)
        (u' x * star (u x) + u x * star (u' x)).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hmul
    have hre_eq : (u' x * star (u x) + u x * star (u' x)).re / 2 = (u' x * star (u x)).re := by
      have hconj : (u x * star (u' x)).re = (u' x * star (u x)).re := by
        have hs : star (u' x * star (u x)) = u x * star (u' x) := by simp [mul_comm]
        rw [← hs, Complex.star_def, Complex.conj_re]
      rw [Complex.add_re, hconj]
      ring
    convert hre.div_const 2 using 1
    exact hre_eq.symm
  have hconv_cont : ContinuousOn (fun y ↦ (u y * star (u y)).re / 2) (Set.Icc 0 L) :=
    ((Complex.reCLM.continuous.comp_continuousOn (hu_cont.mul hstar_cont)).div_const 2)
  have hconv_int :
      IntervalIntegrable (fun x ↦ (u' x * star (u x)).re) MeasureTheory.volume 0 L :=
    (Complex.reCLM.continuous.comp_continuousOn
      (hu'_cont.mul hstar_cont)).intervalIntegrable_of_Icc hL.le
  have hconv_zero : ∫ x in (0 : ℝ)..L, (u' x * star (u x)).re = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hconv_cont hconv_deriv hconv_int,
      hu0, huL]
    simp
  have hode_int_zero :
      ∫ x in (0 : ℝ)..L,
        (Complex.I * (ω : ℂ) * u x * star (u x) + (a : ℂ) * (u' x * star (u x)) -
          (κ : ℂ) * (u'' x * star (u x))) =
        0 := by
    have hcongr :
        ∫ x in (0 : ℝ)..L,
          (Complex.I * (ω : ℂ) * u x * star (u x) + (a : ℂ) * (u' x * star (u x)) -
            (κ : ℂ) * (u'' x * star (u x))) =
          ∫ _x in (0 : ℝ)..L, (0 : ℂ) := by
      rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have heq :
          Complex.I * (ω : ℂ) * u x * star (u x) + (a : ℂ) * (u' x * star (u x)) -
              (κ : ℂ) * (u'' x * star (u x)) =
            (Complex.I * (ω : ℂ) * u x + (a : ℂ) * u' x - (κ : ℂ) * u'' x) * star (u x) := by
        ring
      rw [heq, hu_ode x hx, zero_mul]
    exact hcongr.trans intervalIntegral.integral_zero
  have hiω_int :
      IntervalIntegrable (fun x ↦ Complex.I * (ω : ℂ) * u x * star (u x))
        MeasureTheory.volume 0 L :=
    ((continuousOn_const.mul hu_cont).mul hstar_cont).intervalIntegrable_of_Icc hL.le
  have ha_int :
      IntervalIntegrable (fun x ↦ (a : ℂ) * (u' x * star (u x))) MeasureTheory.volume 0 L :=
    (continuousOn_const.mul (hu'_cont.mul hstar_cont)).intervalIntegrable_of_Icc hL.le
  have hκ_int :
      IntervalIntegrable (fun x ↦ (κ : ℂ) * (u'' x * star (u x))) MeasureTheory.volume 0 L :=
    (continuousOn_const.mul (hu''_cont.mul hstar_cont)).intervalIntegrable_of_Icc hL.le
  have hsplit_int :
      (∫ x in (0 : ℝ)..L, Complex.I * (ω : ℂ) * u x * star (u x)) +
          (∫ x in (0 : ℝ)..L, (a : ℂ) * (u' x * star (u x))) -
          (∫ x in (0 : ℝ)..L, (κ : ℂ) * (u'' x * star (u x))) =
        0 := by
    rw [← intervalIntegral.integral_add hiω_int ha_int,
      ← intervalIntegral.integral_sub (hiω_int.add ha_int) hκ_int]
    exact hode_int_zero
  have hre_total :
      (∫ x in (0 : ℝ)..L, Complex.I * (ω : ℂ) * u x * star (u x)).re +
          (∫ x in (0 : ℝ)..L, (a : ℂ) * (u' x * star (u x))).re -
          (∫ x in (0 : ℝ)..L, (κ : ℂ) * (u'' x * star (u x))).re =
        0 := by
    have h := congr_arg Complex.re hsplit_int
    simpa [Complex.add_re, Complex.sub_re, Complex.zero_re] using h
  have hre_ω : (∫ x in (0 : ℝ)..L, Complex.I * (ω : ℂ) * u x * star (u x)).re = 0 := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hiω_int]
    have hfun0 :
        (fun x ↦ Complex.reCLM (Complex.I * (ω : ℂ) * u x * star (u x))) = fun _ ↦ 0 := by
      ext x
      have hmul : u x * star (u x) = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hval :
          Complex.I * (ω : ℂ) * u x * star (u x) = Complex.I * ((ω * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, hmul, mul_assoc, Complex.ofReal_mul]
      rw [Complex.reCLM_apply, hval, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
    rw [hfun0, intervalIntegral.integral_zero]
  have hre_a : (∫ x in (0 : ℝ)..L, (a : ℂ) * (u' x * star (u x))).re = 0 := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm ha_int]
    have hfun : (fun x ↦ Complex.reCLM ((a : ℂ) * (u' x * star (u x)))) =
        fun x ↦ a * (u' x * star (u x)).re := by
      ext x
      simp [Complex.reCLM_apply, Complex.mul_re]
    rw [hfun, intervalIntegral.integral_const_mul, hconv_zero, mul_zero]
  have hnorm_int :
      IntervalIntegrable (fun x ↦ u' x * star (u' x)) MeasureTheory.volume 0 L :=
    (hu'_cont.mul
      (Complex.conjCLE.continuous.comp_continuousOn hu'_cont)).intervalIntegrable_of_Icc hL.le
  have hre_κ :
      (∫ x in (0 : ℝ)..L, (κ : ℂ) * (u'' x * star (u x))).re =
        -(κ * ∫ x in (0 : ℝ)..L, ‖u' x‖ ^ 2) := by
    rw [intervalIntegral.integral_const_mul, hibp_zero, mul_neg, Complex.neg_re,
      ← Complex.reCLM_apply,
      show Complex.reCLM ((κ : ℂ) * ∫ x in (0 : ℝ)..L, u' x * star (u' x)) =
          κ * (∫ x in (0 : ℝ)..L, u' x * star (u' x)).re by simp [Complex.mul_re],
      ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hnorm_int]
    have hfun :
        (fun x ↦ Complex.reCLM (u' x * star (u' x))) = fun x ↦ ‖u' x‖ ^ 2 := by
      ext x
      rw [Complex.reCLM_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    rw [hfun]
  rw [hre_ω, hre_a, hre_κ] at hre_total
  have hint_norm_zero : ∫ x in (0 : ℝ)..L, ‖u' x‖ ^ 2 = 0 := by
    have hκ_mul : κ * ∫ x in (0 : ℝ)..L, ‖u' x‖ ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp hκ_mul).resolve_left hκ.ne'
  have hnorm_cont : ContinuousOn (fun x ↦ ‖u' x‖ ^ 2) (Set.Icc 0 L) :=
    (hu'_cont.norm).pow 2
  have hu'_zero : ∀ x ∈ Set.Ioo 0 L, u' x = 0 := by
    intro x hx
    have hsq0 : ‖u' x‖ ^ 2 = 0 :=
      eq_zero_on_Ioo_of_continuousOn_nonneg_integral_zero hnorm_cont
        (fun _ _ ↦ sq_nonneg _) hint_norm_zero x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · exact h0
  · have hftc : ∫ t in (0 : ℝ)..x, (0 : ℂ) = u x - u 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx_pos.le
        (hu_cont.mono (Set.Icc_subset_Icc_right hx.2)) ?_
        intervalIntegrable_const
      intro t ht
      rw [← hu'_zero t ⟨ht.1, ht.2.trans_le hx.2⟩]
      exact hu_deriv t ⟨ht.1, ht.2.trans_le hx.2⟩
    rw [intervalIntegral.integral_zero, hu0, sub_zero] at hftc
    exact sub_eq_zero.mp hftc.symm

/-- Uniqueness for `C²` solutions of the 1D frequency-domain convection-diffusion BVP
on `[0, L]`. -/
theorem bvp1D_unique {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) {φ₁ φ₂ : ℝ → ℂ}
    (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₂ : ContDiff ℝ 2 φ₂)
    (hode₁ : ∀ x ∈ Set.Icc 0 L,
      Complex.I * (ω : ℂ) * φ₁ x + (a : ℂ) * deriv φ₁ x = (κ : ℂ) * deriv (deriv φ₁) x)
    (hode₂ : ∀ x ∈ Set.Icc 0 L,
      Complex.I * (ω : ℂ) * φ₂ x + (a : ℂ) * deriv φ₂ x = (κ : ℂ) * deriv (deriv φ₂) x)
    (h0 : φ₁ 0 = φ₂ 0) (hL_bc : φ₁ L = φ₂ L) :
    Set.EqOn φ₁ φ₂ (Set.Icc 0 L) := by
  have h1' : ContDiff ℝ 1 (deriv φ₁) := hφ₁.deriv' (n := 1)
  have h2' : ContDiff ℝ 1 (deriv φ₂) := hφ₂.deriv' (n := 1)
  have h1d2 : Differentiable ℝ (deriv φ₁) := h1'.differentiable one_ne_zero
  have h2d2 : Differentiable ℝ (deriv φ₂) := h2'.differentiable one_ne_zero
  exact bvp1D_unique_on hL hκ
    hφ₁.continuous.continuousOn hφ₂.continuous.continuousOn
    (fun x _ ↦ (hφ₁.differentiable (by decide) x).hasDerivAt)
    (fun x _ ↦ (hφ₂.differentiable (by decide) x).hasDerivAt)
    (hφ₁.continuous_deriv (by decide)).continuousOn
    (hφ₂.continuous_deriv (by decide)).continuousOn
    (fun x _ ↦ (h1d2 x).hasDerivAt)
    (fun x _ ↦ (h2d2 x).hasDerivAt)
    (h1'.continuous_deriv le_rfl).continuousOn
    (h2'.continuous_deriv le_rfl).continuousOn
    (fun x hx ↦ hode₁ x (Set.Ioo_subset_Icc_self hx))
    (fun x hx ↦ hode₂ x (Set.Ioo_subset_Icc_self hx))
    h0 hL_bc

/-- Any `C²` solution of the 1D frequency-domain BVP with $\phi(0) = 0$ and $\phi(L) = 1$
agrees with `exactSol1D` on `[0, L]` when `0 < L`, `0 < κ`, and `a ≠ 0 ∨ ω ≠ 0`. -/
theorem eqOn_exactSol1D_of_bvp {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) (h : a ≠ 0 ∨ ω ≠ 0)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hode : ∀ x ∈ Set.Icc 0 L,
      Complex.I * (ω : ℂ) * φ x + (a : ℂ) * deriv φ x = (κ : ℂ) * deriv (deriv φ) x)
    (h0 : φ 0 = 0) (hL_bc : φ L = 1) :
    Set.EqOn φ (exactSol1D a ω L κ) (Set.Icc 0 L) :=
  bvp1D_unique hL hκ hφ (contDiff_exactSol1D a ω L κ) hode
    (fun x _ ↦ exactSol1D_ode hL hκ x) (by rw [h0, exactSol1D_zero])
    (by rw [hL_bc, exactSol1D_L hL hκ h])

/-! ### 2. Time-Domain Correspondence and PDE Lift -/

/-- Time-domain reconstruction $\hat{\phi}(x, t) = \mathrm{Re}(\phi(x) e^{i \omega t})$. -/
def timeDomainSol (φ : ℝ → ℂ) (ω : ℝ) (x t : ℝ) : ℝ :=
  (φ x * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))).re

/-- Unfolding lemma for `timeDomainSol`. -/
lemma timeDomainSol_def (φ : ℝ → ℂ) (ω x t : ℝ) :
    timeDomainSol φ ω x t = (φ x * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))).re := rfl

/-- Real-part expansion $\hat{\phi}(x, t) = \phi_r(x)\cos(\omega t) - \phi_i(x)\sin(\omega t)$. -/
theorem timeDomainSol_eq_re_cos_sub_im_sin (φ : ℝ → ℂ) (ω x t : ℝ) :
    timeDomainSol φ ω x t =
      (φ x).re * Real.cos (ω * t) - (φ x).im * Real.sin (ω * t) := by
  rw [timeDomainSol_def, mul_comm Complex.I _, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Amplitude formula $\|\phi(x)\| = \sqrt{\phi_r(x)^2 + \phi_i(x)^2}$. -/
theorem complex_norm_eq_sqrt_re_sq_add_im_sq (φ : ℝ → ℂ) (x : ℝ) :
    ‖φ x‖ = Real.sqrt ((φ x).re ^ 2 + (φ x).im ^ 2) :=
  Complex.norm_eq_sqrt_sq_add_sq (φ x)

/-- Phase-shift relation $\tan(\arg(\phi(x))) = \phi_i(x) / \phi_r(x)$. -/
theorem complex_tan_arg_eq_im_div_re {φ : ℝ → ℂ} {x : ℝ} :
    Real.tan (Complex.arg (φ x)) = (φ x).im / (φ x).re :=
  Complex.tan_arg (φ x)

/-- Polar representation $\hat{\phi}(x, t) = \|\phi(x)\| \cos(\omega t + \arg(\phi(x)))$. -/
theorem timeDomainSol_eq_norm_mul_cos_add_arg (φ : ℝ → ℂ) (ω x t : ℝ) :
    timeDomainSol φ ω x t = ‖φ x‖ * Real.cos (ω * t + Complex.arg (φ x)) := by
  rw [timeDomainSol_eq_re_cos_sub_im_sin, Real.cos_add]
  have hre : ‖φ x‖ * Real.cos (Complex.arg (φ x)) = (φ x).re := Complex.norm_mul_cos_arg (φ x)
  have him : ‖φ x‖ * Real.sin (Complex.arg (φ x)) = (φ x).im := Complex.norm_mul_sin_arg (φ x)
  rw [← hre, ← him]
  ring

/-- Time derivative of `timeDomainSol φ ω x` at `t`. -/
theorem hasDerivAt_timeDomainSol_time (φ : ℝ → ℂ) (ω x t : ℝ) :
    HasDerivAt (fun s ↦ timeDomainSol φ ω x s)
      (Complex.I * (ω : ℂ) * φ x * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))).re t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((ω * s : ℝ) : ℂ)) (Complex.I * (ω : ℂ)) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul ω
    have hco : HasDerivAt (fun s : ℝ ↦ ((ω * s : ℝ) : ℂ)) (ω : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hmul
    exact hco.const_mul Complex.I
  have hexp :
      HasDerivAt (fun s ↦ φ x * Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ)))
        (Complex.I * (ω : ℂ) * φ x * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) t := by
    convert hlin.cexp.const_mul (φ x) using 1
    ring
  change HasDerivAt (fun s ↦ Complex.reCLM (φ x * Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ))))
    (Complex.reCLM _) t
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hexp

/-- First spatial derivative of `timeDomainSol φ ω · t` at `x` from `HasDerivAt φ φ' x`. -/
theorem hasDerivAt_timeDomainSol_space {φ : ℝ → ℂ} {φ' : ℂ} (ω x t : ℝ)
    (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun y ↦ timeDomainSol φ ω y t)
      (φ' * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))).re x := by
  have hmul := hφ.mul_const (Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)))
  change HasDerivAt (fun y ↦ Complex.reCLM (φ y * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))))
    (Complex.reCLM _) x
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hmul

/-- Pointwise PDE lift: if `φ` satisfies $i \omega \phi + a \phi' = \kappa \phi''$ at `x` with
first-derivative regularity on a neighborhood of `x` and second-derivative regularity at `x`, then
`timeDomainSol φ ω` solves $\hat{\phi}_{,t} + a \hat{\phi}_{,x} = \kappa \hat{\phi}_{,xx}$
at `(x, t)`. -/
theorem timeDomainSol_pde_of_fourier {φ : ℝ → ℂ} {a ω κ x t : ℝ}
    (hφ : ∀ᶠ y in 𝓝 x, HasDerivAt φ (deriv φ y) y)
    (hφ' : HasDerivAt (deriv φ) (deriv (deriv φ) x) x)
    (hode : Complex.I * (ω : ℂ) * φ x + (a : ℂ) * deriv φ x = (κ : ℂ) * deriv (deriv φ) x) :
    deriv (fun s ↦ timeDomainSol φ ω x s) t + a * deriv (fun y ↦ timeDomainSol φ ω y t) x =
      κ * deriv (fun y ↦ deriv (fun z ↦ timeDomainSol φ ω z t) y) x := by
  let e : ℂ := Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))
  have ht : deriv (fun s ↦ timeDomainSol φ ω x s) t = (Complex.I * (ω : ℂ) * φ x * e).re :=
    (hasDerivAt_timeDomainSol_time φ ω x t).deriv
  have hx_ev :
      ∀ᶠ y in 𝓝 x, deriv (fun z ↦ timeDomainSol φ ω z t) y = (deriv φ y * e).re := by
    filter_upwards [hφ] with y hy
    exact (hasDerivAt_timeDomainSol_space ω y t hy).deriv
  have hx : deriv (fun y ↦ timeDomainSol φ ω y t) x = (deriv φ x * e).re := hx_ev.self_of_nhds
  have hxx_aux :
      HasDerivAt (fun y ↦ (deriv φ y * e).re) (deriv (deriv φ) x * e).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hφ'.mul_const e)
  have hxx :
      deriv (fun y ↦ deriv (fun z ↦ timeDomainSol φ ω z t) y) x = (deriv (deriv φ) x * e).re :=
    (hxx_aux.congr_of_eventuallyEq hx_ev).deriv
  rw [ht, hx, hxx]
  have hres :
      (Complex.I * (ω : ℂ) * φ x * e).re + a * (deriv φ x * e).re -
          κ * (deriv (deriv φ) x * e).re =
        ((Complex.I * (ω : ℂ) * φ x + (a : ℂ) * deriv φ x - (κ : ℂ) * deriv (deriv φ) x) *
            e).re := by
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
    ring
  have hzero :
      Complex.I * (ω : ℂ) * φ x + (a : ℂ) * deriv φ x - (κ : ℂ) * deriv (deriv φ) x = 0 :=
    sub_eq_zero.mpr hode
  rw [hzero, zero_mul, Complex.zero_re] at hres
  linarith

/-- Left Dirichlet boundary condition $\hat{\phi}(0, t) = 0$ inherited from $\phi(0) = 0$. -/
@[simp]
theorem timeDomainSol_zero_of_eq_zero {φ : ℝ → ℂ} (ω t : ℝ) (h0 : φ 0 = 0) :
    timeDomainSol φ ω 0 t = 0 := by
  rw [timeDomainSol_def, h0, zero_mul, Complex.zero_re]

/-- Right Dirichlet boundary condition $\hat{\phi}(L, t) = \cos(\omega t)$ inherited from
$\phi(L) = 1$. -/
theorem timeDomainSol_L_of_eq_one {φ : ℝ → ℂ} {L : ℝ} (ω t : ℝ) (hL : φ L = 1) :
    timeDomainSol φ ω L t = Real.cos (ω * t) := by
  rw [timeDomainSol_def, hL, one_mul, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]

/-- Global PDE and boundary-condition lift from the frequency-domain BVP to the time-domain
convection-diffusion problem. -/
theorem timeDomainSol_solves_time_bvp {φ : ℝ → ℂ} {a ω L κ : ℝ}
    (hφ : ∀ x, HasDerivAt φ (deriv φ x) x) (hφ' : ∀ x, HasDerivAt (deriv φ) (deriv (deriv φ) x) x)
    (hode : ∀ x, Complex.I * (ω : ℂ) * φ x + (a : ℂ) * deriv φ x = (κ : ℂ) * deriv (deriv φ) x)
    (h0 : φ 0 = 0) (hL_bc : φ L = 1) :
    (∀ x t,
        deriv (fun s ↦ timeDomainSol φ ω x s) t + a * deriv (fun y ↦ timeDomainSol φ ω y t) x =
          κ * deriv (fun y ↦ deriv (fun z ↦ timeDomainSol φ ω z t) y) x) ∧
      (∀ t, timeDomainSol φ ω 0 t = 0) ∧ (∀ t, timeDomainSol φ ω L t = Real.cos (ω * t)) :=
  ⟨fun x _ ↦ timeDomainSol_pde_of_fourier (Filter.Eventually.of_forall hφ) (hφ' x) (hode x),
    fun t ↦ timeDomainSol_zero_of_eq_zero ω t h0,
    fun t ↦ timeDomainSol_L_of_eq_one ω t hL_bc⟩

/-- `timeDomainSol (exactSol1D a ω L κ) ω` solves the full time-domain convection-diffusion PDE
and boundary conditions whenever `0 < L`, `0 < κ`, and `a ≠ 0 ∨ ω ≠ 0`. -/
theorem timeDomainSol_exactSol1D_solves {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (h : a ≠ 0 ∨ ω ≠ 0) :
    (∀ x t,
        deriv (fun s ↦ timeDomainSol (exactSol1D a ω L κ) ω x s) t +
            a * deriv (fun y ↦ timeDomainSol (exactSol1D a ω L κ) ω y t) x =
          κ * deriv (fun y ↦ deriv (fun z ↦ timeDomainSol (exactSol1D a ω L κ) ω z t) y) x) ∧
      (∀ t, timeDomainSol (exactSol1D a ω L κ) ω 0 t = 0) ∧
      (∀ t, timeDomainSol (exactSol1D a ω L κ) ω L t = Real.cos (ω * t)) :=
  timeDomainSol_solves_time_bvp
    (fun x ↦ (hasDerivAt_exactSol1D a ω L κ x).differentiableAt.hasDerivAt)
    (fun x ↦ (hasDerivAt_deriv_exactSol1D a ω L κ x).differentiableAt.hasDerivAt)
    (exactSol1D_ode hL hκ)
    (exactSol1D_zero a ω L κ)
    (exactSol1D_L hL hκ h)

/-! ### 3. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness at `a = 1`, `ω = 1`, `L = 1`, `κ = 1`: all parameter evaluations,
denominator non-degeneracy, frequency-domain ODE and boundary conditions, and time-domain PDE
and boundary conditions hold jointly. -/
theorem exactSol1D_witness_unit :
    pecletNumber 1 1 1 = 1 / 2 ∧
      womersleySq 1 1 1 = 1 ∧
      womersleyNumber 1 1 1 = 1 ∧
      Complex.exp (charRootPlus 1 1 1 1) - Complex.exp (charRootMinus 1 1 1 1) ≠ 0 ∧
      exactSol1D 1 1 1 1 0 = 0 ∧
      exactSol1D 1 1 1 1 1 = 1 ∧
      (∀ x : ℝ,
        Complex.I * exactSol1D 1 1 1 1 x + deriv (exactSol1D 1 1 1 1) x =
          deriv (deriv (exactSol1D 1 1 1 1)) x) ∧
      ((∀ x t,
          deriv (fun s ↦ timeDomainSol (exactSol1D 1 1 1 1) 1 x s) t +
              deriv (fun y ↦ timeDomainSol (exactSol1D 1 1 1 1) 1 y t) x =
            deriv (fun y ↦ deriv (fun z ↦ timeDomainSol (exactSol1D 1 1 1 1) 1 z t) y) x) ∧
        (∀ t, timeDomainSol (exactSol1D 1 1 1 1) 1 0 t = 0) ∧
        (∀ t, timeDomainSol (exactSol1D 1 1 1 1) 1 1 t = Real.cos t)) := by
  have hL : (0 : ℝ) < 1 := one_pos
  have hκ : (0 : ℝ) < 1 := one_pos
  have hne : (1 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 0 := Or.inl one_ne_zero
  have hP : pecletNumber 1 1 1 = 1 / 2 := by rw [pecletNumber_def]; norm_num
  have hW2 : womersleySq 1 1 1 = 1 := by rw [womersleySq_def]; norm_num
  have hW : womersleyNumber 1 1 1 = 1 := by rw [womersleyNumber_def]; norm_num
  have hden : Complex.exp (charRootPlus 1 1 1 1) - Complex.exp (charRootMinus 1 1 1 1) ≠ 0 :=
    cexp_charRootPlus_sub_cexp_charRootMinus_ne_zero hL hκ hne
  have h0 : exactSol1D 1 1 1 1 0 = 0 := exactSol1D_zero 1 1 1 1
  have h1 : exactSol1D 1 1 1 1 1 = 1 := exactSol1D_L hL hκ hne
  have hode : ∀ x : ℝ,
      Complex.I * exactSol1D 1 1 1 1 x + deriv (exactSol1D 1 1 1 1) x =
        deriv (deriv (exactSol1D 1 1 1 1)) x := by
    intro x
    simpa using exactSol1D_ode (a := 1) (ω := 1) hL hκ x
  have htime := timeDomainSol_exactSol1D_solves (a := 1) (ω := 1) (L := 1) (κ := 1) hL hκ hne
  refine ⟨hP, hW2, hW, hden, h0, h1, hode, ?_⟩
  simpa using htime

end Papers.arxiv_2305_12038
