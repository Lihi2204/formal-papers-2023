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

public import Papers.arxiv_2305_12038.MultiDimStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# High-Frequency Negative Quadratic Energy Witnesses and `cv-asu` Counterexample

This module formalizes concrete intended-domain witnesses on `(0, 1) ⊂ ℝ^1` (`unitIntervalE1`)
showing that the real part of the quadratic form for SUPG and ASU can become strictly negative at
high frequency, together with the sign-discrepancy counterexample for Equation `cv-asu` in
Section 3.1 of Esmaily and Jia (`arXiv:2305.12038v1`),
building on `Papers.arxiv_2305_12038.MultiDimStability`:

1. `supgFormMD_self_neg_witness`: negative SUPG quadratic energy `E_S = 5π² - 160 / 3 < 0` on
   `(0, 1)` at `ω = 20`;
2. `cv_asu_sign_discrepancy_counterexample`: compiling counterexample showing `asuFormMD` evaluated
   at `φ^h = w^h` disagrees with the printed `+ω̂_i ‖w^h‖²` integral in Eq. `cv-asu`;
3. `asuFormMD_self_neg_witness`: negative ASU quadratic energy
   `E_A = -3π + (1 - π) π² / 2 < 0` on `(0, 1)` at `ω = 6π`.

## Main declarations

* `supgFormMD_self_neg_witness`
* `cv_asu_sign_discrepancy_counterexample`
* `asuFormMD_self_neg_witness`

## Source correspondence

* `main.tex` (`arXiv:2305.12038v1`, Section 3.1):
  * : `supgFormMD_self_neg_witness`.
  * : `cv_asu_sign_discrepancy_counterexample`, `asuFormMD_self_neg_witness`.

## Formalization Notes

* Equation `cv-asu` (lines 685–689 of `main.tex`): setting
  $\phi^h = w^h$ in Eq. `asu` (lines 606–610) gives $-(w^h_r, \hat{\omega}_i w^h_r)$ and
  $-(w^h_i, \hat{\omega}_i w^h_i)$, yielding $-\hat{\omega}_i \|w^h\|^2$ in `asuFormMD_self_eq`,
  whereas lines 685–689 print $+\hat{\omega}_i \|w^h\|^2$. Theorem
  `cv_asu_sign_discrepancy_counterexample` proves this discrepancy on `(0, 1) ⊂ ℝ^1`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2305_12038

private lemma volume_preserving_real_e1 :
    MeasurePreserving
      ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)))
      volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

private lemma integral_unitIntervalE1_eq (f : ℝ → ℝ) :
    (∫ x in unitIntervalE1, f (x.ofLp 0)) = ∫ t in (0 : ℝ)..1, f t := by
  let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hpre : e ⁻¹' unitIntervalE1 = Set.Ioo (0 : ℝ) 1 := by
    ext t; simp [e, unitIntervalE1_def]
  have heq := (volume_preserving_real_e1.setIntegral_preimage_emb e.measurableEmbedding
    (fun x ↦ f (x.ofLp 0)) unitIntervalE1).symm
  have hfun : (fun t : ℝ ↦ f ((e t).ofLp 0)) = f := by ext t; simp [e]
  calc
    (∫ x in unitIntervalE1, f (x.ofLp 0)) = ∫ t in e ⁻¹' unitIntervalE1, f ((e t).ofLp 0) := heq
    _ = ∫ t in Set.Ioo (0 : ℝ) 1, f t := by rw [hpre, hfun]
    _ = ∫ t in Set.Ioc (0 : ℝ) 1, f t := setIntegral_congr_set Ioo_ae_eq_Ioc
    _ = ∫ t in (0 : ℝ)..1, f t := (intervalIntegral.integral_of_le zero_le_one).symm

private lemma integrableOn_unitIntervalE1 {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x ↦ f (x.ofLp 0)) unitIntervalE1 := by
  let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  rw [← (volume_preserving_real_e1.integrableOn_comp_preimage e.measurableEmbedding)]
  have hpre : e ⁻¹' unitIntervalE1 = Set.Ioo (0 : ℝ) 1 := by
    ext t; simp [e, unitIntervalE1_def]
  have hfun : ((fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x.ofLp 0)) ∘ e) = f := by
    ext t; simp [e]
  rw [hpre, hfun]
  exact hf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma euclidGrad_oneD_eq {g : ℝ → ℝ} {g' : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hg : HasDerivAt g g' (x.ofLp 0)) :
    euclidGrad (fun y ↦ g (y.ofLp 0)) x = EuclideanSpace.single 0 g' := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) L x := L.hasFDerivAt
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y.ofLp 0)) (g' • L) x :=
    hg.comp_hasFDerivAt x hL
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_euclidGrad_left, hfd.fderiv]
  simp [L, PiLp.inner_apply, mul_comm]

private lemma hasDerivAt_sin_pi_mul (k t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (k * Real.pi * s))
      (k * Real.pi * Real.cos (k * Real.pi * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ k * Real.pi * s) (k * Real.pi * 1) t :=
    (hasDerivAt_id t).const_mul (k * Real.pi)
  have hc := (Real.hasDerivAt_sin (k * Real.pi * t)).comp t h1
  rw [show Real.cos (k * Real.pi * t) * (k * Real.pi * 1) =
      k * Real.pi * Real.cos (k * Real.pi * t) by ring] at hc
  exact hc

private lemma integral_sin_pi_sq : ∫ t in (0 : ℝ)..1, (Real.sin (Real.pi * t)) ^ 2 = 1 / 2 := by
  have hD : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ s / 2 - Real.sin (2 * Real.pi * s) / (4 * Real.pi))
        ((Real.sin (Real.pi * t)) ^ 2) t := by
    intro t _
    have h1 := (hasDerivAt_id t).div_const 2
    have h2 := (hasDerivAt_sin_pi_mul 2 t).div_const (4 * Real.pi)
    have hsub := h1.sub h2
    have hcos : Real.cos (2 * Real.pi * t) = 1 - 2 * (Real.sin (Real.pi * t)) ^ 2 := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : 1 / 2 - 2 * Real.pi * Real.cos (2 * Real.pi * t) / (4 * Real.pi) =
        (Real.sin (Real.pi * t)) ^ 2 := by
      rw [hcos]; field_simp [hpi]; ring
    rw [heq] at hsub
    exact hsub
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    ((by fun_prop : Continuous fun t ↦ (Real.sin (Real.pi * t)) ^ 2).intervalIntegrable 0 1)]
  simp

private lemma integral_pi_cos_pi_sq :
    ∫ t in (0 : ℝ)..1, (Real.pi * Real.cos (Real.pi * t)) ^ 2 = Real.pi ^ 2 / 2 := by
  have hD : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Real.pi ^ 2 * (s / 2 + Real.sin (2 * Real.pi * s) / (4 * Real.pi)))
        ((Real.pi * Real.cos (Real.pi * t)) ^ 2) t := by
    intro t _
    have h1 := (hasDerivAt_id t).div_const 2
    have h2 := (hasDerivAt_sin_pi_mul 2 t).div_const (4 * Real.pi)
    have hm := (h1.add h2).const_mul (Real.pi ^ 2)
    have hcos : Real.cos (2 * Real.pi * t) = 2 * (Real.cos (Real.pi * t)) ^ 2 - 1 := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : Real.pi ^ 2 * (1 / 2 + 2 * Real.pi * Real.cos (2 * Real.pi * t) / (4 * Real.pi)) =
        (Real.pi * Real.cos (Real.pi * t)) ^ 2 := by
      rw [hcos]; field_simp [hpi]; ring
    rw [heq] at hm
    exact hm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    ((by fun_prop : Continuous fun t ↦
      (Real.pi * Real.cos (Real.pi * t)) ^ 2).intervalIntegrable 0 1)]
  simp
  ring

private lemma integral_two_pi_cos_two_pi_sq :
    ∫ t in (0 : ℝ)..1, (2 * Real.pi * Real.cos (2 * Real.pi * t)) ^ 2 = 2 * Real.pi ^ 2 := by
  have hD : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ 4 * Real.pi ^ 2 * (s / 2 + Real.sin (4 * Real.pi * s) / (8 * Real.pi)))
        ((2 * Real.pi * Real.cos (2 * Real.pi * t)) ^ 2) t := by
    intro t _
    have h1 := (hasDerivAt_id t).div_const 2
    have h2 := (hasDerivAt_sin_pi_mul 4 t).div_const (8 * Real.pi)
    have hm := (h1.add h2).const_mul (4 * Real.pi ^ 2)
    have hcos : Real.cos (4 * Real.pi * t) = 2 * (Real.cos (2 * Real.pi * t)) ^ 2 - 1 := by
      rw [show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : 4 * Real.pi ^ 2 *
          (1 / 2 + 4 * Real.pi * Real.cos (4 * Real.pi * t) / (8 * Real.pi)) =
        (2 * Real.pi * Real.cos (2 * Real.pi * t)) ^ 2 := by
      rw [hcos]; field_simp [hpi]; ring
    rw [heq] at hm
    exact hm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    ((by fun_prop : Continuous fun t ↦
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) ^ 2).intervalIntegrable 0 1)]
  have hsin4 : Real.sin (4 * Real.pi * 1) = 0 := by
    rw [show (4 : ℝ) * Real.pi * 1 = ↑(4 : ℤ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi 4
  rw [hsin4]
  simp
  ring

private lemma integral_sin_mul_cos_same (k : ℤ) :
    ∫ t in (0 : ℝ)..1,
      Real.sin ((k : ℝ) * Real.pi * t) * ((k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * t)) =
      0 := by
  have hD : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ (Real.sin ((k : ℝ) * Real.pi * s) *
          Real.sin ((k : ℝ) * Real.pi * s)) / 2)
        (Real.sin ((k : ℝ) * Real.pi * t) *
          ((k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * t))) t := by
    intro t _
    have hs := hasDerivAt_sin_pi_mul (k : ℝ) t
    have hp := (hs.mul hs).div_const 2
    have heq :
        (((k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * t) *
            Real.sin ((k : ℝ) * Real.pi * t) +
          Real.sin ((k : ℝ) * Real.pi * t) *
            ((k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * t))) / 2 : ℝ) =
        Real.sin ((k : ℝ) * Real.pi * t) *
          ((k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * t)) := by ring
    rw [heq] at hp
    exact hp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    ((by fun_prop : Continuous fun t ↦ Real.sin ((k : ℝ) * Real.pi * t) *
      ((k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * t))).intervalIntegrable 0 1)]
  simp [Real.sin_int_mul_pi]

private lemma integral_sin_pi_mul_two_pi_cos_two_pi :
    ∫ t in (0 : ℝ)..1,
      Real.sin (Real.pi * t) * (2 * Real.pi * Real.cos (2 * Real.pi * t)) = -4 / 3 := by
  have hD : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Real.cos (Real.pi * s) - Real.cos (3 * Real.pi * s) / 3)
        (Real.sin (Real.pi * t) * (2 * Real.pi * Real.cos (2 * Real.pi * t))) t := by
    intro t _
    have hc1 : HasDerivAt (fun s ↦ Real.cos (Real.pi * s))
        (-Real.pi * Real.sin (Real.pi * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * s) (Real.pi * 1) t :=
        (hasDerivAt_id t).const_mul Real.pi
      have hc := (Real.hasDerivAt_cos (Real.pi * t)).comp t h1
      rw [show -Real.sin (Real.pi * t) * (Real.pi * 1) =
          -Real.pi * Real.sin (Real.pi * t) by ring] at hc
      exact hc
    have hc3 : HasDerivAt (fun s ↦ Real.cos (3 * Real.pi * s) / 3)
        (-Real.pi * Real.sin (3 * Real.pi * t)) t := by
      have h3 : HasDerivAt (fun s : ℝ ↦ 3 * Real.pi * s) (3 * Real.pi * 1) t :=
        (hasDerivAt_id t).const_mul (3 * Real.pi)
      have hc := ((Real.hasDerivAt_cos (3 * Real.pi * t)).comp t h3).div_const 3
      rw [show (-Real.sin (3 * Real.pi * t) * (3 * Real.pi * 1)) / 3 =
          -Real.pi * Real.sin (3 * Real.pi * t) by ring] at hc
      exact hc
    have hsubD := hc1.sub hc3
    have htrig : Real.sin (3 * Real.pi * t) - Real.sin (Real.pi * t) =
        2 * Real.sin (Real.pi * t) * Real.cos (2 * Real.pi * t) := by
      have hadd := Real.sin_add (2 * Real.pi * t) (Real.pi * t)
      have hsub := Real.sin_sub (2 * Real.pi * t) (Real.pi * t)
      rw [show 2 * Real.pi * t + Real.pi * t = 3 * Real.pi * t by ring] at hadd
      rw [show 2 * Real.pi * t - Real.pi * t = Real.pi * t by ring] at hsub
      linarith
    have heq : -Real.pi * Real.sin (Real.pi * t) - -Real.pi * Real.sin (3 * Real.pi * t) =
        Real.sin (Real.pi * t) * (2 * Real.pi * Real.cos (2 * Real.pi * t)) := by
      calc -Real.pi * Real.sin (Real.pi * t) - -Real.pi * Real.sin (3 * Real.pi * t)
          = Real.pi * (Real.sin (3 * Real.pi * t) - Real.sin (Real.pi * t)) := by ring
        _ = Real.pi * (2 * Real.sin (Real.pi * t) * Real.cos (2 * Real.pi * t)) := by rw [htrig]
        _ = Real.sin (Real.pi * t) * (2 * Real.pi * Real.cos (2 * Real.pi * t)) := by ring
    rw [heq] at hsubD
    exact hsubD
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    ((by fun_prop : Continuous fun t ↦ Real.sin (Real.pi * t) *
      (2 * Real.pi * Real.cos (2 * Real.pi * t))).intervalIntegrable 0 1)]
  simp [show (3 : ℝ) * Real.pi = ↑(3 : ℤ) * Real.pi by norm_num, Real.cos_int_mul_pi]
  norm_num

private lemma integral_sin_two_pi_mul_pi_cos_pi :
    ∫ t in (0 : ℝ)..1,
      Real.sin (2 * Real.pi * t) * (Real.pi * Real.cos (Real.pi * t)) = 4 / 3 := by
  have hD : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Real.sin (Real.pi * s) * Real.sin (2 * Real.pi * s))
        (Real.sin (2 * Real.pi * t) * (Real.pi * Real.cos (Real.pi * t)) +
          Real.sin (Real.pi * t) * (2 * Real.pi * Real.cos (2 * Real.pi * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun s ↦ Real.sin (Real.pi * s)) (Real.pi * Real.cos (Real.pi * t)) t := by
      simpa using hasDerivAt_sin_pi_mul 1 t
    have h2 := hasDerivAt_sin_pi_mul 2 t
    have hm := h1.mul h2
    rw [show Real.pi * Real.cos (Real.pi * t) * Real.sin (2 * Real.pi * t) +
          Real.sin (Real.pi * t) * (2 * Real.pi * Real.cos (2 * Real.pi * t)) =
        Real.sin (2 * Real.pi * t) * (Real.pi * Real.cos (Real.pi * t)) +
          Real.sin (Real.pi * t) * (2 * Real.pi * Real.cos (2 * Real.pi * t)) by ring] at hm
    exact hm
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    ((by fun_prop : Continuous fun t ↦
      Real.sin (2 * Real.pi * t) * (Real.pi * Real.cos (Real.pi * t)) +
        Real.sin (Real.pi * t) *
          (2 * Real.pi * Real.cos (2 * Real.pi * t))).intervalIntegrable 0 1)
  simp only [mul_one, mul_zero, Real.sin_pi, Real.sin_zero, zero_mul, sub_self] at hsum
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    integral_sin_pi_mul_two_pi_cos_two_pi] at hsum
  linarith

/-! ### High-Frequency Negative Quadratic Energy Witnesses and `cv-asu` Counterexample -/

section NegativeWitnesses

/-- Concrete intended-domain witness of negative SUPG quadratic energy (`cv-supg`): on `(0, 1)`,
with `w_r(x) = sin(π x₀)`, `w_i(x) = sin(2π x₀)`, `a = 1`, `κ = 1`, `τ = 1`, and `ω = 20`,
`E_S = 5π² - 160 / 3 < 0`. -/
theorem supgFormMD_self_neg_witness :
    let Ω := unitIntervalE1
    let a : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let κ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let τ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let w_r : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (Real.pi * x.ofLp 0)
    let w_i : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (2 * Real.pi * x.ofLp 0)
    supgFormMD Ω a 20 κ τ w_r w_i w_r w_i = 5 * Real.pi ^ 2 - 160 / 3 ∧
      supgFormMD Ω a 20 κ τ w_r w_i w_r w_i < 0 := by
  intro Ω a κ τ w_r w_i
  have hgr : ∀ x : EuclideanSpace ℝ (Fin 1),
      euclidGrad w_r x = EuclideanSpace.single 0 (Real.pi * Real.cos (Real.pi * x.ofLp 0)) :=
    fun x ↦ euclidGrad_oneD_eq (by simpa using hasDerivAt_sin_pi_mul 1 (x.ofLp 0))
  have hgi : ∀ x : EuclideanSpace ℝ (Fin 1),
      euclidGrad w_i x =
        EuclideanSpace.single 0 (2 * Real.pi * Real.cos (2 * Real.pi * x.ofLp 0)) :=
    fun x ↦ euclidGrad_oneD_eq (by simpa using hasDerivAt_sin_pi_mul 2 (x.ofLp 0))
  have hconv_r : l2Inner Ω w_r (fun x ↦ inner ℝ (a x) (euclidGrad w_r x)) = 0 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ w_r x * inner ℝ (a x) (euclidGrad w_r x)) =
        fun x ↦ Real.sin (Real.pi * x.ofLp 0) * (Real.pi * Real.cos (Real.pi * x.ofLp 0)) := by
      ext x; rw [hgr x]; simp [a, w_r, PiLp.inner_apply]
    rw [l2Inner_def, hfun,
      integral_unitIntervalE1_eq
        (fun t ↦ Real.sin (Real.pi * t) * (Real.pi * Real.cos (Real.pi * t)))]
    simpa using integral_sin_mul_cos_same 1
  have hconv_i : l2Inner Ω w_i (fun x ↦ inner ℝ (a x) (euclidGrad w_i x)) = 0 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ w_i x * inner ℝ (a x) (euclidGrad w_i x)) =
        fun x ↦ Real.sin (2 * Real.pi * x.ofLp 0) *
          (2 * Real.pi * Real.cos (2 * Real.pi * x.ofLp 0)) := by
      ext x; rw [hgi x]; simp [a, w_i, PiLp.inner_apply]
    rw [l2Inner_def, hfun,
      integral_unitIntervalE1_eq
        (fun t ↦ Real.sin (2 * Real.pi * t) * (2 * Real.pi * Real.cos (2 * Real.pi * t)))]
    simpa using integral_sin_mul_cos_same 2
  have hκ_r : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_r x‖ ^ 2) Ω := by
    convert integrableOn_unitIntervalE1 (f := fun t ↦ (Real.pi * Real.cos (Real.pi * t)) ^ 2)
      (by fun_prop) using 1
    ext x; rw [hgr x, EuclideanSpace.norm_sq_eq]; simp [κ]
  have hκ_i : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_i x‖ ^ 2) Ω := by
    convert integrableOn_unitIntervalE1
      (f := fun t ↦ (2 * Real.pi * Real.cos (2 * Real.pi * t)) ^ 2) (by fun_prop) using 1
    ext x; rw [hgi x, EuclideanSpace.norm_sq_eq]; simp [κ]
  have hsupg_r : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_r x)) * resRealLin a 20 w_r w_i x) Ω := by
    convert integrableOn_unitIntervalE1
      (f := fun t ↦ (Real.pi * Real.cos (Real.pi * t)) *
        (-20 * Real.sin (2 * Real.pi * t) + Real.pi * Real.cos (Real.pi * t)))
      (by fun_prop) using 1
    ext x; rw [resRealLin_def, hgr x]; simp [a, τ, w_i, PiLp.inner_apply]
  have hsupg_i : IntegrableOn
      (fun x ↦ (τ x * inner ℝ (a x) (euclidGrad w_i x)) * resImagLin a 20 w_r w_i x) Ω := by
    convert integrableOn_unitIntervalE1
      (f := fun t ↦ (2 * Real.pi * Real.cos (2 * Real.pi * t)) *
        (20 * Real.sin (Real.pi * t) + 2 * Real.pi * Real.cos (2 * Real.pi * t)))
      (by fun_prop) using 1
    ext x; rw [resImagLin_def, hgi x]; simp [a, τ, w_r, PiLp.inner_apply]
  have hraw := supgFormMD_self_eq_raw Ω a 20 κ τ w_r w_i hconv_r hconv_i hκ_r hκ_i hsupg_r hsupg_i
  have hfun_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      κ x * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) +
        τ x * ((inner ℝ (a x) (euclidGrad w_r x)) ^ 2 +
          (inner ℝ (a x) (euclidGrad w_i x)) ^ 2) +
        τ x * 20 * (w_r x * inner ℝ (a x) (euclidGrad w_i x) -
          w_i x * inner ℝ (a x) (euclidGrad w_r x))) =
      fun x ↦ 2 * (Real.pi * Real.cos (Real.pi * x.ofLp 0)) ^ 2 +
        2 * (2 * Real.pi * Real.cos (2 * Real.pi * x.ofLp 0)) ^ 2 +
        20 * (Real.sin (Real.pi * x.ofLp 0) * (2 * Real.pi * Real.cos (2 * Real.pi * x.ofLp 0)) -
          Real.sin (2 * Real.pi * x.ofLp 0) * (Real.pi * Real.cos (Real.pi * x.ofLp 0))) := by
    ext x; rw [hgr x, hgi x, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [a, κ, τ, w_r, w_i, PiLp.inner_apply]; ring
  rw [hfun_eq] at hraw
  have hint_eq :
      (∫ x in Ω, 2 * (Real.pi * Real.cos (Real.pi * x.ofLp 0)) ^ 2 +
        2 * (2 * Real.pi * Real.cos (2 * Real.pi * x.ofLp 0)) ^ 2 +
        20 * (Real.sin (Real.pi * x.ofLp 0) * (2 * Real.pi * Real.cos (2 * Real.pi * x.ofLp 0)) -
          Real.sin (2 * Real.pi * x.ofLp 0) * (Real.pi * Real.cos (Real.pi * x.ofLp 0)))) =
      ∫ t in (0 : ℝ)..1, (2 * (Real.pi * Real.cos (Real.pi * t)) ^ 2 +
        2 * (2 * Real.pi * Real.cos (2 * Real.pi * t)) ^ 2 +
        20 * (Real.sin (Real.pi * t) * (2 * Real.pi * Real.cos (2 * Real.pi * t)) -
          Real.sin (2 * Real.pi * t) * (Real.pi * Real.cos (Real.pi * t)))) :=
    integral_unitIntervalE1_eq (fun t ↦ 2 * (Real.pi * Real.cos (Real.pi * t)) ^ 2 +
      2 * (2 * Real.pi * Real.cos (2 * Real.pi * t)) ^ 2 +
      20 * (Real.sin (Real.pi * t) * (2 * Real.pi * Real.cos (2 * Real.pi * t)) -
        Real.sin (2 * Real.pi * t) * (Real.pi * Real.cos (Real.pi * t))))
  rw [hint_eq, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    integral_pi_cos_pi_sq, integral_two_pi_cos_two_pi_sq,
    integral_sin_pi_mul_two_pi_cos_two_pi, integral_sin_two_pi_mul_pi_cos_pi] at hraw
  have hval : supgFormMD Ω a 20 κ τ w_r w_i w_r w_i = 5 * Real.pi ^ 2 - 160 / 3 := by
    linarith
  refine ⟨hval, ?_⟩
  rw [hval]
  nlinarith [Real.pi_gt_three, Real.pi_lt_d2]

/-- Compiling sign-discrepancy counterexample for Eq. `cv-asu`
(`main.tex` lines 685–689): using the paper's `metricTensor`,
`tauMD`, `omegaHat`, and `kappaASUMD` on `(0, 1) ⊂ ℝ^1` with `h = √(2π)`, `a = 0`, `κ = 1`,
`ω = 1`, `w_r(x) = sin(π x₀)`, `w_i = 0`, we obtain `ω̂_i = 1 / 2 > 0`, and
`asuFormMD ... w_r 0 w_r 0` differs from the printed `+\hat{ω}_i` integral in `cv-asu` by `1 / 2`.
-/
theorem cv_asu_sign_discrepancy_counterexample :
    let Ω := unitIntervalE1
    let h := Real.sqrt (2 * Real.pi)
    let J := Matrix.of (fun (_ _ : Fin 1) ↦ 2 / h)
    let G := metricTensor J
    let a : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    let κ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let τ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ tauMD (0 : EuclideanSpace ℝ (Fin 1)) 1 G
    let ωHat := omegaHat 1 (tauMD (0 : EuclideanSpace ℝ (Fin 1)) 1 G)
    let ωHat_r : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ ωHat.re
    let ωHat_i : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ ωHat.im
    let κ_ASU := kappaASUMD G ωHat
    let κ_r : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ κ_ASU.re
    let κ_i : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ κ_ASU.im
    let w_r : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (Real.pi * x.ofLp 0)
    let w_i : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    (∀ x, τ x = Real.pi / 6) ∧
      (∀ x, ωHat_i x = 1 / 2) ∧
      asuFormMD Ω a κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i w_r w_i =
        -(1 / 4 : ℝ) + (1 - Real.pi / 6) * (Real.pi ^ 2 / 2) ∧
      asuFormMD Ω a κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i w_r w_i ≠
        ∫ x in Ω, (ωHat_i x * (w_r x ^ 2 + w_i x ^ 2) +
          (κ x + κ_r x) * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) +
          τ x * ((inner ℝ (a x) (euclidGrad w_r x)) ^ 2 +
            (inner ℝ (a x) (euclidGrad w_i x)) ^ 2)) := by
  intro Ω h J G a κ τ ωHat ωHat_r ωHat_i κ_ASU κ_r κ_i w_r w_i
  have hh_sq : h ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hτ_val : tauMD (0 : EuclideanSpace ℝ (Fin 1)) 1 G = Real.pi / 6 := by
    rw [show G = metricTensor (Matrix.of (fun (_ _ : Fin 1) ↦ 2 / h)) from rfl, tauMD_oneD]
    rw [show ((0 : EuclideanSpace ℝ (Fin 1)).ofLp 0) = 0 from rfl, hh_sq,
      show (2 * (0 : ℝ) / h) ^ 2 + (12 * (1 : ℝ) / (2 * Real.pi)) ^ 2 = (6 / Real.pi) ^ 2 by ring,
      Real.sqrt_sq (by positivity), inv_div]
  have hω_im : ωHat.im = 1 / 2 := by
    rw [show ωHat = omegaHat 1 (tauMD (0 : EuclideanSpace ℝ (Fin 1)) 1 G) from rfl,
      omegaHat_im, hτ_val, one_mul, one_mul, Real.sin_pi_div_six]
  have hGG : Real.sqrt (frobeniusInner G G) = 2 / Real.pi := by
    rw [show G = metricTensor (Matrix.of (fun (_ _ : Fin 1) ↦ 2 / h)) from rfl,
      metricTensor_oneD, frobeniusInner_def]
    simp only [Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hh_sq]
    rw [show (4 / (2 * Real.pi)) * (4 / (2 * Real.pi)) = (2 / Real.pi) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hκr_val : κ_ASU.re = -Real.pi / 6 := by
    rw [show κ_ASU = kappaASUMD G ωHat from rfl, kappaASUMD_re, hGG, hω_im]
    field_simp; ring
  have hgr : ∀ x : EuclideanSpace ℝ (Fin 1),
      euclidGrad w_r x = EuclideanSpace.single 0 (Real.pi * Real.cos (Real.pi * x.ofLp 0)) :=
    fun x ↦ euclidGrad_oneD_eq (by simpa using hasDerivAt_sin_pi_mul 1 (x.ofLp 0))
  have hgr_sq : ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖euclidGrad w_r x‖ ^ 2 = (Real.pi * Real.cos (Real.pi * x.ofLp 0)) ^ 2 := by
    intro x; rw [hgr x, EuclideanSpace.norm_sq_eq]; simp
  have hω_int : IntegrableOn (fun x ↦ ωHat_i x * w_r x ^ 2) Ω := by
    convert integrableOn_unitIntervalE1 (f := fun t ↦ (1 / 2) * (Real.sin (Real.pi * t)) ^ 2)
      (by fun_prop) using 1
    ext x; simp [ωHat_i, hω_im, w_r]
  have hκ_int : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_r x‖ ^ 2) Ω := by
    convert integrableOn_unitIntervalE1 (f := fun t ↦ (Real.pi * Real.cos (Real.pi * t)) ^ 2)
      (by fun_prop) using 1
    ext x; rw [hgr_sq x]; simp [κ]
  have hκr_int : IntegrableOn (fun x ↦ κ_r x * ‖euclidGrad w_r x‖ ^ 2) Ω := by
    convert integrableOn_unitIntervalE1
      (f := fun t ↦ (-Real.pi / 6) * (Real.pi * Real.cos (Real.pi * t)) ^ 2)
      (by fun_prop) using 1
    ext x; rw [hgr_sq x]; simp [κ_r, hκr_val]
  have hconv_r : l2Inner Ω w_r (fun x ↦ inner ℝ (a x) (euclidGrad w_r x)) = 0 := by
    rw [l2Inner_def]; simp [a]
  have hconv_i : l2Inner Ω w_i (fun x ↦ inner ℝ (a x) (euclidGrad w_i x)) = 0 := by
    rw [l2Inner_def]; simp [w_i]
  have hE := asuFormMD_self_eq Ω a κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i hconv_r hconv_i
    hω_int (by simp [w_i]) hκ_int (by simp [w_i]) hκr_int (by simp [w_i])
    (by simp [a]) (by simp [a])
  have hE_val : asuFormMD Ω a κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i w_r w_i =
      -(1 / 4 : ℝ) + (1 - Real.pi / 6) * (Real.pi ^ 2 / 2) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        -(ωHat_i x) * (w_r x ^ 2 + w_i x ^ 2) +
          (κ x + κ_r x) * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) +
          τ x * ((inner ℝ (a x) (euclidGrad w_r x)) ^ 2 +
            (inner ℝ (a x) (euclidGrad w_i x)) ^ 2)) =
        fun x ↦ -(1 / 2 : ℝ) * (Real.sin (Real.pi * x.ofLp 0)) ^ 2 +
          (1 - Real.pi / 6) * (Real.pi * Real.cos (Real.pi * x.ofLp 0)) ^ 2 := by
      ext x; rw [hgr_sq x]
      simp only [ωHat_i, hω_im, κ, κ_r, hκr_val, a, w_r, w_i, Pi.zero_apply, euclidGrad_zero,
        norm_zero, inner_zero_left]
      ring
    have hint_eq :
        (∫ x in Ω, -(1 / 2 : ℝ) * (Real.sin (Real.pi * x.ofLp 0)) ^ 2 +
          (1 - Real.pi / 6) * (Real.pi * Real.cos (Real.pi * x.ofLp 0)) ^ 2) =
        ∫ t in (0 : ℝ)..1, (-(1 / 2 : ℝ) * (Real.sin (Real.pi * t)) ^ 2 +
          (1 - Real.pi / 6) * (Real.pi * Real.cos (Real.pi * t)) ^ 2) :=
      integral_unitIntervalE1_eq (fun t ↦ -(1 / 2 : ℝ) * (Real.sin (Real.pi * t)) ^ 2 +
        (1 - Real.pi / 6) * (Real.pi * Real.cos (Real.pi * t)) ^ 2)
    rw [hE, hfun, hint_eq,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_pi_sq, integral_pi_cos_pi_sq]
    ring
  have hPrinted_val : (∫ x in Ω, (ωHat_i x * (w_r x ^ 2 + w_i x ^ 2) +
      (κ x + κ_r x) * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) +
      τ x * ((inner ℝ (a x) (euclidGrad w_r x)) ^ 2 +
        (inner ℝ (a x) (euclidGrad w_i x)) ^ 2))) =
      (1 / 4 : ℝ) + (1 - Real.pi / 6) * (Real.pi ^ 2 / 2) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ωHat_i x * (w_r x ^ 2 + w_i x ^ 2) +
          (κ x + κ_r x) * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) +
          τ x * ((inner ℝ (a x) (euclidGrad w_r x)) ^ 2 +
            (inner ℝ (a x) (euclidGrad w_i x)) ^ 2)) =
        fun x ↦ (1 / 2 : ℝ) * (Real.sin (Real.pi * x.ofLp 0)) ^ 2 +
          (1 - Real.pi / 6) * (Real.pi * Real.cos (Real.pi * x.ofLp 0)) ^ 2 := by
      ext x; rw [hgr_sq x]
      simp only [ωHat_i, hω_im, κ, κ_r, hκr_val, a, w_r, w_i, Pi.zero_apply, euclidGrad_zero,
        norm_zero, inner_zero_left]
      ring
    have hint_eq :
        (∫ x in Ω, (1 / 2 : ℝ) * (Real.sin (Real.pi * x.ofLp 0)) ^ 2 +
          (1 - Real.pi / 6) * (Real.pi * Real.cos (Real.pi * x.ofLp 0)) ^ 2) =
        ∫ t in (0 : ℝ)..1, ((1 / 2 : ℝ) * (Real.sin (Real.pi * t)) ^ 2 +
          (1 - Real.pi / 6) * (Real.pi * Real.cos (Real.pi * t)) ^ 2) :=
      integral_unitIntervalE1_eq (fun t ↦ (1 / 2 : ℝ) * (Real.sin (Real.pi * t)) ^ 2 +
        (1 - Real.pi / 6) * (Real.pi * Real.cos (Real.pi * t)) ^ 2)
    rw [hfun, hint_eq,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_pi_sq, integral_pi_cos_pi_sq]
    ring
  refine ⟨fun _ ↦ hτ_val, fun _ ↦ hω_im, hE_val, ?_⟩
  rw [hE_val, hPrinted_val]
  linarith

/-- Concrete intended-domain witness of negative ASU quadratic energy (`E_A < 0`): on `(0, 1)`,
with `h = 1`, `a = 0`, `κ = 1`, `ω = 6π`, `τ = 1 / 12`, `ω̂ = 6π i`, `κ_ASU = -π`, and
`w_r(x) = sin(π x₀)`, `w_i = 0`, `E_A = -3π + (1 - π) π² / 2 < 0`. -/
theorem asuFormMD_self_neg_witness :
    let Ω := unitIntervalE1
    let J := Matrix.of (fun (_ _ : Fin 1) ↦ (2 : ℝ))
    let G := metricTensor J
    let a : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    let κ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let τ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ tauMD (0 : EuclideanSpace ℝ (Fin 1)) 1 G
    let ωHat := omegaHat (6 * Real.pi) (tauMD (0 : EuclideanSpace ℝ (Fin 1)) 1 G)
    let ωHat_r : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ ωHat.re
    let ωHat_i : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ ωHat.im
    let κ_ASU := kappaASUMD G ωHat
    let κ_r : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ κ_ASU.re
    let κ_i : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ κ_ASU.im
    let w_r : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (Real.pi * x.ofLp 0)
    let w_i : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    asuFormMD Ω a κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i w_r w_i =
        -3 * Real.pi + (1 - Real.pi) * (Real.pi ^ 2 / 2) ∧
      asuFormMD Ω a κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i w_r w_i < 0 := by
  intro Ω J G a κ τ ωHat ωHat_r ωHat_i κ_ASU κ_r κ_i w_r w_i
  have hJ1 : J = Matrix.of (fun (_ _ : Fin 1) ↦ (2 : ℝ) / 1) := by
    ext i j; simp [J]
  have hτ_val : tauMD (0 : EuclideanSpace ℝ (Fin 1)) 1 G = 1 / 12 := by
    change tauMD (0 : EuclideanSpace ℝ (Fin 1)) 1 (metricTensor J) = 1 / 12
    rw [hJ1, tauMD_oneD]
    rw [show ((0 : EuclideanSpace ℝ (Fin 1)).ofLp 0) = 0 from rfl,
      show (2 * (0 : ℝ) / 1) ^ 2 + (12 * (1 : ℝ) / 1 ^ 2) ^ 2 = (12 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    norm_num
  have hω_im : ωHat.im = 6 * Real.pi := by
    rw [show ωHat = omegaHat (6 * Real.pi) (tauMD (0 : EuclideanSpace ℝ (Fin 1)) 1 G) from rfl,
      omegaHat_im, hτ_val, show 6 * Real.pi * (1 / 12 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, mul_one]
  have hGG : Real.sqrt (frobeniusInner G G) = 4 := by
    change Real.sqrt (frobeniusInner (metricTensor J) (metricTensor J)) = 4
    rw [hJ1, metricTensor_oneD, frobeniusInner_def]
    simp only [Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [show (4 / (1 : ℝ) ^ 2) * (4 / (1 : ℝ) ^ 2) = (4 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hκr_val : κ_ASU.re = -Real.pi := by
    rw [show κ_ASU = kappaASUMD G ωHat from rfl, kappaASUMD_re, hGG, hω_im]
    ring
  have hgr : ∀ x : EuclideanSpace ℝ (Fin 1),
      euclidGrad w_r x = EuclideanSpace.single 0 (Real.pi * Real.cos (Real.pi * x.ofLp 0)) :=
    fun x ↦ euclidGrad_oneD_eq (by simpa using hasDerivAt_sin_pi_mul 1 (x.ofLp 0))
  have hgr_sq : ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖euclidGrad w_r x‖ ^ 2 = (Real.pi * Real.cos (Real.pi * x.ofLp 0)) ^ 2 := by
    intro x; rw [hgr x, EuclideanSpace.norm_sq_eq]; simp
  have hω_int : IntegrableOn (fun x ↦ ωHat_i x * w_r x ^ 2) Ω := by
    convert integrableOn_unitIntervalE1 (f := fun t ↦ 6 * Real.pi * (Real.sin (Real.pi * t)) ^ 2)
      (by fun_prop) using 1
    ext x; simp [ωHat_i, hω_im, w_r]
  have hκ_int : IntegrableOn (fun x ↦ κ x * ‖euclidGrad w_r x‖ ^ 2) Ω := by
    convert integrableOn_unitIntervalE1 (f := fun t ↦ (Real.pi * Real.cos (Real.pi * t)) ^ 2)
      (by fun_prop) using 1
    ext x; rw [hgr_sq x]; simp [κ]
  have hκr_int : IntegrableOn (fun x ↦ κ_r x * ‖euclidGrad w_r x‖ ^ 2) Ω := by
    convert integrableOn_unitIntervalE1
      (f := fun t ↦ -Real.pi * (Real.pi * Real.cos (Real.pi * t)) ^ 2) (by fun_prop) using 1
    ext x; rw [hgr_sq x]; simp [κ_r, hκr_val]
  have hE := asuFormMD_self_eq Ω a κ τ ωHat_r ωHat_i κ_r κ_i w_r w_i
    (by rw [l2Inner_def]; simp [a]) (by rw [l2Inner_def]; simp [w_i])
    hω_int (by simp [w_i]) hκ_int (by simp [w_i]) hκr_int (by simp [w_i])
    (by simp [a]) (by simp [a])
  have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      -(ωHat_i x) * (w_r x ^ 2 + w_i x ^ 2) +
        (κ x + κ_r x) * (‖euclidGrad w_r x‖ ^ 2 + ‖euclidGrad w_i x‖ ^ 2) +
        τ x * ((inner ℝ (a x) (euclidGrad w_r x)) ^ 2 +
          (inner ℝ (a x) (euclidGrad w_i x)) ^ 2)) =
      fun x ↦ -(6 * Real.pi) * (Real.sin (Real.pi * x.ofLp 0)) ^ 2 +
        (1 - Real.pi) * (Real.pi * Real.cos (Real.pi * x.ofLp 0)) ^ 2 := by
    ext x; rw [hgr_sq x]
    simp only [ωHat_i, hω_im, κ, κ_r, hκr_val, a, w_r, w_i, Pi.zero_apply, euclidGrad_zero,
      norm_zero, inner_zero_left]
    ring
  have hint_eq :
      (∫ x in Ω, -(6 * Real.pi) * (Real.sin (Real.pi * x.ofLp 0)) ^ 2 +
        (1 - Real.pi) * (Real.pi * Real.cos (Real.pi * x.ofLp 0)) ^ 2) =
      ∫ t in (0 : ℝ)..1, (-(6 * Real.pi) * (Real.sin (Real.pi * t)) ^ 2 +
        (1 - Real.pi) * (Real.pi * Real.cos (Real.pi * t)) ^ 2) :=
    integral_unitIntervalE1_eq (fun t ↦ -(6 * Real.pi) * (Real.sin (Real.pi * t)) ^ 2 +
      (1 - Real.pi) * (Real.pi * Real.cos (Real.pi * t)) ^ 2)
  rw [hE, hfun, hint_eq,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_pi_sq, integral_pi_cos_pi_sq]
  have hval : -(6 * Real.pi) * (1 / 2) + (1 - Real.pi) * (Real.pi ^ 2 / 2) =
      -3 * Real.pi + (1 - Real.pi) * (Real.pi ^ 2 / 2) := by ring
  refine ⟨hval, ?_⟩
  rw [hval]
  nlinarith [Real.pi_gt_three]

end NegativeWitnesses

end Papers.arxiv_2305_12038

end
