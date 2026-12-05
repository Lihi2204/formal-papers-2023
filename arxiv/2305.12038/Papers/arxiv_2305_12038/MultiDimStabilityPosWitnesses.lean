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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positive Non-Vacuity and Tangent-Matrix Coercivity Witnesses on `(0, 1)`

This module formalizes concrete intended-domain witnesses on `(0, 1) ⊂ ℝ^1` (`unitIntervalE1`)
for Section 3.1 of
Esmaily and Jia (`arXiv:2305.12038v1`), building on `Papers.arxiv_2305_12038.MultiDimStability`:

1. `galerkinFormMD_tangentMatrix_pos_witness`: strict positive definiteness, nonsingularity, and
   non-symmetry (for `ω ≠ 0`) of the Galerkin tangent matrix `K_G` for `Φ 0 x = sin(π x₀)`;
2. `vmsFormMD_tangentMatrix_pos_witness`: strict positive definiteness and nonsingularity of the
   VMS/GLS tangent matrix `K_V` for `Φ 0 x = sin(π x₀)` whenever `κ₀ > 0` and `τ₀ ≥ 0`.

## Main declarations

* `galerkinFormMD_tangentMatrix_pos_witness`
* `vmsFormMD_tangentMatrix_pos_witness`

## Source correspondence

* `main.tex` (`arXiv:2305.12038v1`, Section 3.1):
  * , , , :
    `galerkinFormMD_tangentMatrix_pos_witness`, `vmsFormMD_tangentMatrix_pos_witness`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2305_12038

private lemma integral_fun_neg' {E : Type*} [MeasurableSpace E] {μ : Measure E} {Ω : Set E}
    {f : E → ℝ} : (∫ x in Ω, -(f x) ∂μ) = -(∫ x in Ω, f x ∂μ) :=
  integral_neg f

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

/-! ### Positive Stability and Non-Vacuity Witnesses on `(0, 1)` -/

section PositiveWitnesses

/-- Concrete non-vacuity witness on `(0, 1) ⊂ ℝ^1` showing the Galerkin tangent matrix `K_G`
for `Φ 0 x = sin(π x₀)` is non-symmetric (for `ω ≠ 0`), strictly positive definite
(`0 < cᵀ K_G c` for `c ≠ 0`), and nonsingular (`IsUnit K_G`). -/
theorem galerkinFormMD_tangentMatrix_pos_witness (a₀ ω κ₀ : ℝ) (hκ₀ : 0 < κ₀) :
    let Ω := unitIntervalE1
    let a : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ EuclideanSpace.single 0 a₀
    let κ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ κ₀
    let Φ : Fin 1 → (EuclideanSpace ℝ (Fin 1) → ℝ) := fun _ x ↦ Real.sin (Real.pi * x.ofLp 0)
    let K := tangentMatrix (galerkinFormMD Ω a ω κ) Φ
    (∀ c : Fin 1 ⊕ Fin 1 → ℝ, c ≠ 0 → 0 < dotProduct c (K *ᵥ c)) ∧ IsUnit K ∧
      (ω ≠ 0 → K (Sum.inl 0) (Sum.inr 0) ≠ K (Sum.inr 0) (Sum.inl 0)) := by
  intro Ω a κ Φ K
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1),
      euclidGrad (Φ 0) x = EuclideanSpace.single 0 (Real.pi * Real.cos (Real.pi * x.ofLp 0)) :=
    fun x ↦ euclidGrad_oneD_eq (by simpa using hasDerivAt_sin_pi_mul 1 (x.ofLp 0))
  have hnorm_sq : ∫ x in Ω, ‖euclidGrad (Φ 0) x‖ ^ 2 = Real.pi ^ 2 / 2 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖euclidGrad (Φ 0) x‖ ^ 2) =
        fun x ↦ (Real.pi * Real.cos (Real.pi * x.ofLp 0)) ^ 2 := by
      ext x; rw [hgrad x, EuclideanSpace.norm_sq_eq]; simp
    rw [hfun]
    exact (integral_unitIntervalE1_eq (fun t ↦ (Real.pi * Real.cos (Real.pi * t)) ^ 2)).trans
      integral_pi_cos_pi_sq
  have hconv0 : l2Inner Ω (Φ 0) (fun x ↦ inner ℝ (a x) (euclidGrad (Φ 0) x)) = 0 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Φ 0 x * inner ℝ (a x) (euclidGrad (Φ 0) x)) =
        fun x ↦ a₀ * (Real.sin (Real.pi * x.ofLp 0) *
          (Real.pi * Real.cos (Real.pi * x.ofLp 0))) := by
      ext x; rw [hgrad x]; simp [a, Φ, PiLp.inner_apply]; ring
    rw [l2Inner_def, hfun,
      integral_unitIntervalE1_eq (fun t ↦ a₀ * (Real.sin (Real.pi * t) *
        (Real.pi * Real.cos (Real.pi * t)))),
      intervalIntegral.integral_const_mul,
      show ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) * (Real.pi * Real.cos (Real.pi * t)) = 0
        from by simpa using integral_sin_mul_cos_same 1, mul_zero]
  have hfreq0 : l2Inner Ω (Φ 0) (fun x ↦ ω * Φ 0 x) = ω / 2 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Φ 0 x * (ω * Φ 0 x)) =
        fun x ↦ ω * (Real.sin (Real.pi * x.ofLp 0)) ^ 2 := by ext x; simp [Φ]; ring
    rw [l2Inner_def, hfun,
      integral_unitIntervalE1_eq (fun t ↦ ω * (Real.sin (Real.pi * t)) ^ 2),
      intervalIntegral.integral_const_mul, integral_sin_pi_sq]; ring
  have hdiff0 : l2VecInner Ω (euclidGrad (Φ 0)) (fun x ↦ κ x • euclidGrad (Φ 0) x) =
      κ₀ * (Real.pi ^ 2 / 2) := by
    rw [l2VecInner_def]
    simp only [inner_smul_right, real_inner_self_eq_norm_sq, κ]
    rw [integral_const_mul, hnorm_sq]
  have hz_r : ∀ f, l2Inner Ω f (fun _ ↦ (0 : ℝ)) = 0 := fun f ↦ l2Inner_zero_right Ω f
  have hz_vl : ∀ G, l2VecInner Ω (euclidGrad 0) G = 0 := by
    intro G; rw [l2VecInner_def]; simp
  have hz_vr : ∀ F, l2VecInner Ω F (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) = 0 :=
    fun F ↦ l2VecInner_zero_right Ω F
  have h11 : galerkinFormMD Ω a ω κ (Φ 0) 0 (Φ 0) 0 = κ₀ * (Real.pi ^ 2 / 2) := by
    rw [galerkinFormMD_def]
    simp only [Pi.zero_apply, mul_zero, smul_zero, l2Inner_zero_left, hz_r, hz_vl,
      euclidGrad_zero, hconv0, hdiff0, neg_zero, add_zero, zero_add]
  have h12 : galerkinFormMD Ω a ω κ (Φ 0) 0 0 (Φ 0) = -(ω / 2) := by
    rw [galerkinFormMD_def]
    simp only [Pi.zero_apply, mul_zero, smul_zero, l2Inner_zero_left, hz_r, hz_vl,
      euclidGrad_zero, inner_zero_right, hz_vr, hfreq0, add_zero]
  have h21 : galerkinFormMD Ω a ω κ 0 (Φ 0) (Φ 0) 0 = ω / 2 := by
    rw [galerkinFormMD_def]
    simp only [Pi.zero_apply, mul_zero, smul_zero, l2Inner_zero_left, hz_r, hz_vl,
      euclidGrad_zero, inner_zero_right, hz_vr, hfreq0, neg_zero, add_zero, zero_add]
  have h22 : galerkinFormMD Ω a ω κ 0 (Φ 0) 0 (Φ 0) = κ₀ * (Real.pi ^ 2 / 2) := by
    rw [galerkinFormMD_def]
    simp only [Pi.zero_apply, mul_zero, smul_zero, l2Inner_zero_left, hz_r, hz_vl,
      euclidGrad_zero, inner_zero_right, hconv0, hdiff0, neg_zero, add_zero, zero_add]
  have hKquad : ∀ c : Fin 1 ⊕ Fin 1 → ℝ,
      dotProduct c (K *ᵥ c) = κ₀ * (c (Sum.inl 0) ^ 2 + c (Sum.inr 0) ^ 2) * (Real.pi ^ 2 / 2) := by
    intro c
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, K, tangentMatrix_def]
    rw [h11, h12, h21, h22]; ring
  have hpos : ∀ c : Fin 1 ⊕ Fin 1 → ℝ, c ≠ 0 → 0 < dotProduct c (K *ᵥ c) := by
    intro c hc
    rw [hKquad c]
    have hnz : 0 < c (Sum.inl 0) ^ 2 + c (Sum.inr 0) ^ 2 := by
      by_contra hle
      have h0 : c (Sum.inl 0) = 0 ∧ c (Sum.inr 0) = 0 := by
        constructor <;> nlinarith [sq_nonneg (c (Sum.inl 0)), sq_nonneg (c (Sum.inr 0))]
      apply hc; ext p; rcases p with i | i <;> fin_cases i <;> simp [h0.1, h0.2]
    exact mul_pos (mul_pos hκ₀ hnz) (by positivity)
  refine ⟨hpos, isUnit_of_dotProduct_mulVec_pos hpos, fun hω ↦ ?_⟩
  simp only [K, tangentMatrix_def]
  rw [h12, h21]; intro heq; apply hω; linarith

/-- Concrete non-vacuity witness on `(0, 1) ⊂ ℝ^1` showing the VMS/GLS tangent matrix `K_V`
for `Φ 0 x = sin(π x₀)` is strictly positive definite and nonsingular (`IsUnit K_V`). -/
theorem vmsFormMD_tangentMatrix_pos_witness (a₀ ω κ₀ τ₀ : ℝ) (hκ₀ : 0 < κ₀) (hτ₀ : 0 ≤ τ₀) :
    let Ω := unitIntervalE1
    let a : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ EuclideanSpace.single 0 a₀
    let κ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ κ₀
    let τ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ τ₀
    let Φ : Fin 1 → (EuclideanSpace ℝ (Fin 1) → ℝ) := fun _ x ↦ Real.sin (Real.pi * x.ofLp 0)
    let K := tangentMatrix (vmsFormMD Ω a ω κ τ) Φ
    (∀ c : Fin 1 ⊕ Fin 1 → ℝ, c ≠ 0 → 0 < dotProduct c (K *ᵥ c)) ∧ IsUnit K := by
  intro Ω a κ τ Φ K
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1),
      euclidGrad (Φ 0) x = EuclideanSpace.single 0 (Real.pi * Real.cos (Real.pi * x.ofLp 0)) :=
    fun x ↦ euclidGrad_oneD_eq (by simpa using hasDerivAt_sin_pi_mul 1 (x.ofLp 0))
  have hnorm_sq : ∫ x in Ω, ‖euclidGrad (Φ 0) x‖ ^ 2 = Real.pi ^ 2 / 2 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖euclidGrad (Φ 0) x‖ ^ 2) =
        fun x ↦ (Real.pi * Real.cos (Real.pi * x.ofLp 0)) ^ 2 := by
      ext x; rw [hgrad x, EuclideanSpace.norm_sq_eq]; simp
    rw [hfun]
    exact (integral_unitIntervalE1_eq (fun t ↦ (Real.pi * Real.cos (Real.pi * t)) ^ 2)).trans
      integral_pi_cos_pi_sq
  have hsin_sq : ∫ x in Ω, (Φ 0 x) ^ 2 = 1 / 2 :=
    (integral_unitIntervalE1_eq (fun t ↦ (Real.sin (Real.pi * t)) ^ 2)).trans integral_sin_pi_sq
  have hconv0 : l2Inner Ω (Φ 0) (fun x ↦ inner ℝ (a x) (euclidGrad (Φ 0) x)) = 0 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Φ 0 x * inner ℝ (a x) (euclidGrad (Φ 0) x)) =
        fun x ↦ a₀ * (Real.sin (Real.pi * x.ofLp 0) *
          (Real.pi * Real.cos (Real.pi * x.ofLp 0))) := by
      ext x; rw [hgrad x]; simp [a, Φ, PiLp.inner_apply]; ring
    rw [l2Inner_def, hfun,
      integral_unitIntervalE1_eq (fun t ↦ a₀ * (Real.sin (Real.pi * t) *
        (Real.pi * Real.cos (Real.pi * t)))),
      intervalIntegral.integral_const_mul,
      show ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) * (Real.pi * Real.cos (Real.pi * t)) = 0
        from by simpa using integral_sin_mul_cos_same 1, mul_zero]
  have hfreq0 : l2Inner Ω (Φ 0) (fun x ↦ ω * Φ 0 x) = ω / 2 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Φ 0 x * (ω * Φ 0 x)) =
        fun x ↦ ω * (Φ 0 x) ^ 2 := by ext x; ring
    rw [l2Inner_def, hfun, integral_const_mul, hsin_sq]; ring
  have hdiff0 : l2VecInner Ω (euclidGrad (Φ 0)) (fun x ↦ κ x • euclidGrad (Φ 0) x) =
      κ₀ * (Real.pi ^ 2 / 2) := by
    rw [l2VecInner_def]
    simp only [inner_smul_right, real_inner_self_eq_norm_sq, κ]
    rw [integral_const_mul, hnorm_sq]
  have hstream : l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad (Φ 0) x))
      (fun x ↦ inner ℝ (a x) (euclidGrad (Φ 0) x)) = τ₀ * a₀ ^ 2 * (Real.pi ^ 2 / 2) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (τ x * inner ℝ (a x) (euclidGrad (Φ 0) x)) * inner ℝ (a x) (euclidGrad (Φ 0) x)) =
        fun x ↦ (τ₀ * a₀ ^ 2) * ‖euclidGrad (Φ 0) x‖ ^ 2 := by
      ext x; rw [hgrad x, EuclideanSpace.norm_sq_eq]; simp [a, τ, PiLp.inner_apply]; ring
    rw [l2Inner_def, hfun, integral_const_mul, hnorm_sq]
  have hmass_ω : l2Inner Ω (fun x ↦ τ x * ω * Φ 0 x) (fun x ↦ ω * Φ 0 x) =
      τ₀ * ω ^ 2 * (1 / 2) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (τ x * ω * Φ 0 x) * (ω * Φ 0 x)) =
        fun x ↦ (τ₀ * ω ^ 2) * (Φ 0 x) ^ 2 := by ext x; simp [τ]; ring
    rw [l2Inner_def, hfun, integral_const_mul, hsin_sq]
  have hcross1 : l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad (Φ 0) x))
      (fun x ↦ -ω * Φ 0 x) = 0 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (τ x * inner ℝ (a x) (euclidGrad (Φ 0) x)) * (-ω * Φ 0 x)) =
        fun x ↦ -(τ₀ * ω) * (Φ 0 x * inner ℝ (a x) (euclidGrad (Φ 0) x)) := by
      ext x; simp [τ]; ring
    rw [l2Inner_def, hfun, integral_const_mul, ← l2Inner_def, hconv0, mul_zero]
  have hcross2 : l2Inner Ω (fun x ↦ τ x * inner ℝ (a x) (euclidGrad (Φ 0) x))
      (fun x ↦ ω * Φ 0 x) = 0 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (τ x * inner ℝ (a x) (euclidGrad (Φ 0) x)) * (ω * Φ 0 x)) =
        fun x ↦ (τ₀ * ω) * (Φ 0 x * inner ℝ (a x) (euclidGrad (Φ 0) x)) := by
      ext x; simp [τ]; ring
    rw [l2Inner_def, hfun, integral_const_mul, ← l2Inner_def, hconv0, mul_zero]
  have hcross3 : l2Inner Ω (fun x ↦ τ x * ω * Φ 0 x)
      (fun x ↦ inner ℝ (a x) (euclidGrad (Φ 0) x)) = 0 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (τ x * ω * Φ 0 x) * inner ℝ (a x) (euclidGrad (Φ 0) x)) =
        fun x ↦ (τ₀ * ω) * (Φ 0 x * inner ℝ (a x) (euclidGrad (Φ 0) x)) := by
      ext x; simp [τ]; ring
    rw [l2Inner_def, hfun, integral_const_mul, ← l2Inner_def, hconv0, mul_zero]
  have hres_r0 : resRealLin a ω (Φ 0) 0 = fun x ↦ inner ℝ (a x) (euclidGrad (Φ 0) x) := by
    ext x; rw [resRealLin_def]; simp
  have hres_i0 : resImagLin a ω (Φ 0) 0 = fun x ↦ ω * Φ 0 x := by
    ext x; rw [resImagLin_def]; simp
  have hres_0r : resRealLin a ω 0 (Φ 0) = fun x ↦ -ω * Φ 0 x := by
    ext x; rw [resRealLin_def]; simp
  have hres_0i : resImagLin a ω 0 (Φ 0) = fun x ↦ inner ℝ (a x) (euclidGrad (Φ 0) x) := by
    ext x; rw [resImagLin_def]; simp
  have hz_l : ∀ g, l2Inner Ω (fun _ ↦ (0 : ℝ)) g = 0 := fun g ↦ l2Inner_zero_left Ω g
  have hz_r : ∀ f, l2Inner Ω f (fun _ ↦ (0 : ℝ)) = 0 := fun f ↦ l2Inner_zero_right Ω f
  have hz_vl : ∀ G, l2VecInner Ω (euclidGrad 0) G = 0 := by
    intro G; rw [l2VecInner_def]; simp
  have hz_vr : ∀ F, l2VecInner Ω F (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) = 0 :=
    fun F ↦ l2VecInner_zero_right Ω F
  have h11 : vmsFormMD Ω a ω κ τ (Φ 0) 0 (Φ 0) 0 =
      (κ₀ + τ₀ * a₀ ^ 2) * (Real.pi ^ 2 / 2) + τ₀ * ω ^ 2 * (1 / 2) := by
    rw [vmsFormMD_def, supgFormMD_def, galerkinFormMD_def, hres_r0, hres_i0]
    simp only [Pi.zero_apply, mul_zero, smul_zero, l2Inner_zero_left, hz_l, hz_r, hz_vl,
      euclidGrad_zero, inner_zero_right, hconv0, hdiff0, hstream, hmass_ω]
    ring
  have h12 : vmsFormMD Ω a ω κ τ (Φ 0) 0 0 (Φ 0) = -(ω / 2) := by
    rw [vmsFormMD_def, supgFormMD_def, galerkinFormMD_def, hres_0r, hres_0i]
    simp only [Pi.zero_apply, mul_zero, smul_zero, l2Inner_zero_left, hz_l, hz_r, hz_vl,
      euclidGrad_zero, inner_zero_right, hz_vr, hfreq0, hcross1, hcross3, add_zero, sub_zero]
  have h21 : vmsFormMD Ω a ω κ τ 0 (Φ 0) (Φ 0) 0 = ω / 2 := by
    rw [vmsFormMD_def, supgFormMD_def, galerkinFormMD_def, hres_r0, hres_i0]
    simp only [Pi.zero_apply, mul_zero, smul_zero, l2Inner_zero_left, hz_l, hz_r, hz_vl,
      euclidGrad_zero, inner_zero_right, hz_vr, hfreq0, hcross2, hcross3, neg_zero, add_zero,
      zero_add, sub_zero]
  have h22 : vmsFormMD Ω a ω κ τ 0 (Φ 0) 0 (Φ 0) =
      (κ₀ + τ₀ * a₀ ^ 2) * (Real.pi ^ 2 / 2) + τ₀ * ω ^ 2 * (1 / 2) := by
    rw [vmsFormMD_def, supgFormMD_def, galerkinFormMD_def, hres_0r, hres_0i]
    have hneg_mass : l2Inner Ω (fun x ↦ τ x * ω * Φ 0 x) (fun x ↦ -ω * Φ 0 x) =
        -(τ₀ * ω ^ 2 * (1 / 2)) := by
      have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (τ x * ω * Φ 0 x) * (-ω * Φ 0 x)) =
          fun x ↦ -((τ x * ω * Φ 0 x) * (ω * Φ 0 x)) := by ext x; ring
      rw [l2Inner_def, hfun, integral_fun_neg', ← l2Inner_def, hmass_ω]
    simp only [Pi.zero_apply, mul_zero, smul_zero, l2Inner_zero_left, hz_l, hz_r, hz_vl,
      euclidGrad_zero, inner_zero_right, hconv0, hdiff0, hstream, hneg_mass]
    ring
  have hKquad : ∀ c : Fin 1 ⊕ Fin 1 → ℝ,
      dotProduct c (K *ᵥ c) =
        (c (Sum.inl 0) ^ 2 + c (Sum.inr 0) ^ 2) *
          ((κ₀ + τ₀ * a₀ ^ 2) * (Real.pi ^ 2 / 2) + τ₀ * ω ^ 2 * (1 / 2)) := by
    intro c
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, K, tangentMatrix_def]
    rw [h11, h12, h21, h22]; ring
  have hpos : ∀ c : Fin 1 ⊕ Fin 1 → ℝ, c ≠ 0 → 0 < dotProduct c (K *ᵥ c) := by
    intro c hc
    rw [hKquad c]
    have hnz : 0 < c (Sum.inl 0) ^ 2 + c (Sum.inr 0) ^ 2 := by
      by_contra hle
      have h0 : c (Sum.inl 0) = 0 ∧ c (Sum.inr 0) = 0 := by
        constructor <;> nlinarith [sq_nonneg (c (Sum.inl 0)), sq_nonneg (c (Sum.inr 0))]
      apply hc; ext p; rcases p with i | i <;> fin_cases i <;> simp [h0.1, h0.2]
    have hdiag_pos : 0 < (κ₀ + τ₀ * a₀ ^ 2) * (Real.pi ^ 2 / 2) + τ₀ * ω ^ 2 * (1 / 2) :=
      add_pos_of_pos_of_nonneg
        (mul_pos (add_pos_of_pos_of_nonneg hκ₀ (mul_nonneg hτ₀ (sq_nonneg a₀))) (by positivity))
        (by positivity)
    exact mul_pos hnz hdiag_pos
  exact ⟨hpos, isUnit_of_dotProduct_mulVec_pos hpos⟩

end PositiveWitnesses

end Papers.arxiv_2305_12038

end
