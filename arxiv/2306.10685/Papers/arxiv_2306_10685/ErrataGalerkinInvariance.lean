module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dixi Wang, Cheng Yu, "Learning operators
   for identifying weak solutions to the Navier-Stokes equations", arXiv:2306.10685,
   https://arxiv.org/abs/2306.10685. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10685.Galerkin

import PaperLib.Analysis.Fourier.PeriodicSobolev.Gradient
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousOn
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Counterexample to 3D 12-Mode Galerkin Invariance (`arXiv:2306.10685`)

This module formalizes the 3D Galerkin non-invariance disproofs documented under
`## Formalization Notes` in `Papers/arxiv-2306.10685/README.md` (`lop83.tex:1243,1268`,
Section 3.5.2 and Remark 3.6):

Even when `u₀` lies in the 12-mode unit-frequency subspace `span{w₀, ..., w₁₁}` (`|k|² = 1`),
the two-mode interaction `u0V3D = (0, cos x₀, cos x₁)` produces a non-vanishing convective forcing
mode `vV3D = (0, 0, sin(x₀ + x₁))` at frequency `(1, 1, 0)` (`|k|² = 2`), which is orthogonal to
`galerkinSubspace 3 _ (2 * π) 12`. Consequently:

* `exists_lowDim_3d_convective_escape`: `b(u₀, u₀, v) ≠ 0` for `u₀ ∈ span{w₀, ..., w₁₁}` and
  `v ⊥ span{w₀, ..., w₁₁}`.
* `disproof_3d_galerkin_12_isWeakNS`: the 12-mode Galerkin solution fails `IsWeakNS 3 ν T`.
* `disproof_3d_galerkin_higher_eq`: the 12-mode Galerkin solution disagrees with some higher-order
  Galerkin solution `m > 12`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real UnitAddTorus

namespace Papers.arxiv_2306_10685

/-! ### 3D Galerkin Invariance Failure on `span{w₀, ..., w₁₁}` (`lop83.tex:1243`) -/

section Erratum4

private def k0Vec : Fin 3 → ℤ := Pi.single 0 1
private def k1Vec : Fin 3 → ℤ := Pi.single 1 1
private def k01Vec : Fin 3 → ℤ := k0Vec + k1Vec

private theorem contDiff_torusLift_mFourier_re (k : Fin 3 → ℤ) :
    ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift fun z ↦ (UnitAddTorus.mFourier k z).re) := by
  have h := Complex.reCLM.contDiff.comp (TauCeti.UnitAddTorus.contDiff_mFourier_coe k)
  convert h using 1
  funext y
  exact TauCeti.UnitAddTorus.torusLift_apply _ y

private theorem contDiff_torusLift_mFourier_im (k : Fin 3 → ℤ) :
    ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift fun z ↦ (UnitAddTorus.mFourier k z).im) := by
  have h := Complex.imCLM.contDiff.comp (TauCeti.UnitAddTorus.contDiff_mFourier_coe k)
  convert h using 1
  funext y
  exact TauCeti.UnitAddTorus.torusLift_apply _ y

private theorem scaledTorusPartDeriv_mFourier_re_im (k : Fin 3 → ℤ) (i : Fin 3)
    (z : UnitAddTorus (Fin 3)) :
    UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi)
        (fun w ↦ (UnitAddTorus.mFourier k w).re) i z =
      -(k i : ℝ) * (UnitAddTorus.mFourier k z).im ∧
    UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi)
        (fun w ↦ (UnitAddTorus.mFourier k w).im) i z =
      (k i : ℝ) * (UnitAddTorus.mFourier k z).re := by
  let α : ℂ := ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * I
  have hfun : (fun s : ℝ ↦ UnitAddTorus.mFourier k (z + Pi.single i (s : UnitAddCircle))) =
      fun s : ℝ ↦ UnitAddTorus.mFourier k z * cexp (α * (s : ℂ)) := funext fun s ↦ by
    have hpt : (Pi.single i (s : UnitAddCircle) : UnitAddTorus (Fin 3)) =
        fun j ↦ (((Pi.single i s : Fin 3 → ℝ) j : ℝ) : UnitAddCircle) :=
      funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
    rw [UnitAddTorus.mFourier_apply_add, hpt, TauCeti.UnitAddTorus.mFourier_coe_apply]
    congr 2; rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp only [Pi.single_eq_same, α]; push_cast; ring
  have hexp : HasDerivAt
      (fun s : ℝ ↦ UnitAddTorus.mFourier k (z + Pi.single i (s : UnitAddCircle)))
      (UnitAddTorus.mFourier k z * α) 0 := hfun ▸ by
    simpa using ((HasDerivAt.cexp (by simpa using
      Complex.ofRealCLM.hasDerivAt.const_mul α)).congr_deriv (by simp)).const_mul
        (UnitAddTorus.mFourier k z)
  rw [UnitAddTorus.scaledTorusPartDeriv_apply, UnitAddTorus.scaledTorusPartDeriv_apply,
    TauCeti.UnitAddTorus.torusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply]
  change (2 * Real.pi)⁻¹ * deriv (Complex.reCLM ∘ _) 0 = _ ∧
    (2 * Real.pi)⁻¹ * deriv (Complex.imCLM ∘ _) 0 = _
  rw [(Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hexp).deriv,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hexp).deriv]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, α]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  constructor <;> field_simp [hpi] <;> ring

private theorem integral_mFourier_re_im_eq_zero {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    (∫ z : UnitAddTorus (Fin 3), (UnitAddTorus.mFourier k z).re
        ∂(UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)) = 0) ∧
    (∫ z : UnitAddTorus (Fin 3), (UnitAddTorus.mFourier k z).im
        ∂(UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)) = 0) := by
  have hint : Integrable (UnitAddTorus.mFourier k) (volume : Measure (UnitAddTorus (Fin 3))) :=
    (UnitAddTorus.mFourier k).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  constructor
  · rw [UnitAddTorus.integral_periodicBoxMeasure_real Real.two_pi_pos.le,
      show (fun z ↦ (UnitAddTorus.mFourier k z).re) = fun z ↦
        Complex.reCLM (UnitAddTorus.mFourier k z) from rfl,
      Complex.reCLM.integral_comp_comm hint, TauCeti.UnitAddTorus.integral_mFourier,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk), map_zero, mul_zero]
  · rw [UnitAddTorus.integral_periodicBoxMeasure_real Real.two_pi_pos.le,
      show (fun z ↦ (UnitAddTorus.mFourier k z).im) = fun z ↦
        Complex.imCLM (UnitAddTorus.mFourier k z) from rfl,
      Complex.imCLM.integral_comp_comm hint, TauCeti.UnitAddTorus.integral_mFourier,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk), map_zero, mul_zero]

private theorem torusCoeff_mFourier_re_eq_zero {k n : Fin 3 → ℤ} (hn1 : n ≠ k) (hn2 : n ≠ -k) :
    UnitAddTorus.torusCosCoeff (fun z ↦ (UnitAddTorus.mFourier k z).re) n = 0 ∧
    UnitAddTorus.torusSinCoeff (fun z ↦ (UnitAddTorus.mFourier k z).re) n = 0 := by
  have hsplit (z : UnitAddTorus (Fin 3)) :
      ((UnitAddTorus.mFourier k z).re : ℂ) =
        (UnitAddTorus.mFourier k z + UnitAddTorus.mFourier (-k) z) / 2 := by
    rw [UnitAddTorus.mFourier_neg]
    exact Complex.ext (by simp) (by simp)
  have hint : Integrable (fun z : UnitAddTorus (Fin 3) ↦
      UnitAddTorus.mFourier (-n) z * ((UnitAddTorus.mFourier k z).re : ℂ)) :=
    ((UnitAddTorus.mFourier (-n)).continuous.mul
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
        (UnitAddTorus.mFourier k).continuous))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have mkI (m : Fin 3 → ℤ) : Integrable (fun z : UnitAddTorus (Fin 3) ↦
      UnitAddTorus.mFourier m z) :=
    (UnitAddTorus.mFourier m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h0 : ∫ z : UnitAddTorus (Fin 3),
      UnitAddTorus.mFourier (-n) z * ((UnitAddTorus.mFourier k z).re : ℂ) = 0 := by
    have heq : (fun z : UnitAddTorus (Fin 3) ↦
        UnitAddTorus.mFourier (-n) z * ((UnitAddTorus.mFourier k z).re : ℂ)) =
        fun z ↦ (UnitAddTorus.mFourier (-n + k) z + UnitAddTorus.mFourier (-n + -k) z) / 2 :=
      funext fun z ↦ by rw [hsplit z, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_add]; ring
    rw [heq, integral_div, integral_add (mkI _) (mkI _),
      TauCeti.UnitAddTorus.integral_mFourier, TauCeti.UnitAddTorus.integral_mFourier]
    have h1 : -n + k ≠ 0 := fun h ↦ hn1 (neg_add_eq_zero.1 h)
    have h2 : -n + -k ≠ 0 := fun h ↦ hn2 (neg_add_eq_zero.1 h)
    simp [h1, h2]
  constructor
  · rw [UnitAddTorus.torusCosCoeff_def]
    simp only [smul_eq_mul]
    have hre : (fun z ↦ (UnitAddTorus.mFourier (-n) z).re * (UnitAddTorus.mFourier k z).re) =
        fun z ↦ Complex.reCLM
          (UnitAddTorus.mFourier (-n) z * ((UnitAddTorus.mFourier k z).re : ℂ)) :=
      funext fun z ↦ by simp [Complex.mul_re]
    rw [hre, Complex.reCLM.integral_comp_comm hint, h0, map_zero]
  · rw [UnitAddTorus.torusSinCoeff_def]
    simp only [smul_eq_mul]
    have him : (fun z ↦ (UnitAddTorus.mFourier (-n) z).im * (UnitAddTorus.mFourier k z).re) =
        fun z ↦ Complex.imCLM
          (UnitAddTorus.mFourier (-n) z * ((UnitAddTorus.mFourier k z).re : ℂ)) :=
      funext fun z ↦ by simp [Complex.mul_im]
    rw [him, Complex.imCLM.integral_comp_comm hint, h0, map_zero]

private def u0Smooth3D (z : UnitAddTorus (Fin 3)) (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then (UnitAddTorus.mFourier k0Vec z).re
  else (UnitAddTorus.mFourier k1Vec z).re

private def vSmooth3D (z : UnitAddTorus (Fin 3)) (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then 0 else (UnitAddTorus.mFourier k01Vec z).im

private theorem isSmooth_u0Smooth3D (i : Fin 3) :
    UnitAddTorus.IsSmoothPeriodicTorus 3 (2 * Real.pi) (fun z ↦ u0Smooth3D z i) := by
  rw [UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift Real.two_pi_pos.ne']
  fin_cases i
  · have hz : TauCeti.UnitAddTorus.torusLift (fun z ↦ u0Smooth3D z ⟨0, by decide⟩) =
        fun _ ↦ (0 : ℝ) := by
      funext y; rw [TauCeti.UnitAddTorus.torusLift_apply]; simp [u0Smooth3D]
    exact hz ▸ contDiff_const
  · simpa [u0Smooth3D] using contDiff_torusLift_mFourier_re k0Vec
  · simpa [u0Smooth3D] using contDiff_torusLift_mFourier_re k1Vec

private theorem isSmooth_vSmooth3D (i : Fin 3) :
    UnitAddTorus.IsSmoothPeriodicTorus 3 (2 * Real.pi) (fun z ↦ vSmooth3D z i) := by
  rw [UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift Real.two_pi_pos.ne']
  fin_cases i
  · have hz : TauCeti.UnitAddTorus.torusLift (fun z ↦ vSmooth3D z ⟨0, by decide⟩) =
        fun _ ↦ (0 : ℝ) := by
      funext y; rw [TauCeti.UnitAddTorus.torusLift_apply]; simp [vSmooth3D]
    exact hz ▸ contDiff_const
  · have hz : TauCeti.UnitAddTorus.torusLift (fun z ↦ vSmooth3D z ⟨1, by decide⟩) =
        fun _ ↦ (0 : ℝ) := by
      funext y; rw [TauCeti.UnitAddTorus.torusLift_apply]; simp [vSmooth3D]
    exact hz ▸ contDiff_const
  · simpa [vSmooth3D] using contDiff_torusLift_mFourier_im k01Vec

private theorem div_u0Smooth3D (z : UnitAddTorus (Fin 3)) :
    UnitAddTorus.smoothPeriodicDiv 3 (2 * Real.pi) u0Smooth3D z = 0 := by
  rw [UnitAddTorus.smoothPeriodicDiv_apply, Fin.sum_univ_three]
  have hf0 : (fun w ↦ u0Smooth3D w 0) = fun _ ↦ (0 : ℝ) := funext fun w ↦ by simp [u0Smooth3D]
  have hf1 : (fun w ↦ u0Smooth3D w 1) = fun w ↦ (UnitAddTorus.mFourier k0Vec w).re :=
    funext fun w ↦ by simp [u0Smooth3D]
  have hf2 : (fun w ↦ u0Smooth3D w 2) = fun w ↦ (UnitAddTorus.mFourier k1Vec w).re :=
    funext fun w ↦ by simp [u0Smooth3D]
  have h0 : UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi) (fun _ ↦ (0 : ℝ)) 0 z = 0 := by
    simp [UnitAddTorus.scaledTorusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply]
  have h1 := (scaledTorusPartDeriv_mFourier_re_im k0Vec 1 z).1
  have h2 := (scaledTorusPartDeriv_mFourier_re_im k1Vec 2 z).1
  have hk01 : k0Vec 1 = 0 := by decide
  have hk12 : k1Vec 2 = 0 := by decide
  rw [hf0, hf1, hf2, h0, h1, h2, hk01, hk12]; simp

private theorem div_vSmooth3D (z : UnitAddTorus (Fin 3)) :
    UnitAddTorus.smoothPeriodicDiv 3 (2 * Real.pi) vSmooth3D z = 0 := by
  rw [UnitAddTorus.smoothPeriodicDiv_apply, Fin.sum_univ_three]
  have hf0 : (fun w ↦ vSmooth3D w 0) = fun _ ↦ (0 : ℝ) := funext fun w ↦ by simp [vSmooth3D]
  have hf1 : (fun w ↦ vSmooth3D w 1) = fun _ ↦ (0 : ℝ) := funext fun w ↦ by simp [vSmooth3D]
  have hf2 : (fun w ↦ vSmooth3D w 2) = fun w ↦ (UnitAddTorus.mFourier k01Vec w).im :=
    funext fun w ↦ by simp [vSmooth3D]
  have h0 (j : Fin 3) :
      UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi) (fun _ ↦ (0 : ℝ)) j z = 0 := by
    simp [UnitAddTorus.scaledTorusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply]
  have h2 := (scaledTorusPartDeriv_mFourier_re_im k01Vec 2 z).2
  have hk012 : k01Vec 2 = 0 := by decide
  rw [hf0, hf1, hf2, h0 0, h0 1, h2, hk012]; simp

private theorem mean_u0Smooth3D (i : Fin 3) :
    ∫ z, u0Smooth3D z i ∂(UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)) = 0 := by
  fin_cases i
  · simp [u0Smooth3D]
  · simp only [u0Smooth3D]
    exact (integral_mFourier_re_im_eq_zero (by decide : k0Vec ≠ 0)).1
  · simp only [u0Smooth3D]
    exact (integral_mFourier_re_im_eq_zero (by decide : k1Vec ≠ 0)).1

private theorem mean_vSmooth3D (i : Fin 3) :
    ∫ z, vSmooth3D z i ∂(UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)) = 0 := by
  fin_cases i
  · simp [vSmooth3D]
  · simp [vSmooth3D]
  · simp only [vSmooth3D]
    exact (integral_mFourier_re_im_eq_zero (by decide : k01Vec ≠ 0)).2

private def u0V3D : V 3 :=
  smoothPeriodicDivFreeToV 3 u0Smooth3D isSmooth_u0Smooth3D div_u0Smooth3D mean_u0Smooth3D

private def vV3D : V 3 :=
  smoothPeriodicDivFreeToV 3 vSmooth3D isSmooth_vSmooth3D div_vSmooth3D mean_vSmooth3D

private theorem u0V3D_mem_galerkin12 :
    u0V3D.toL2 ∈ UnitAddTorus.galerkinSubspace 3 (by norm_num) (2 * Real.pi) 12 := by
  rw [UnitAddTorus.galerkinSubspace_def]
  refine UnitAddTorus.mem_span_first_twelve_of_freq_eq_one (by norm_num) rfl fun i k hk ↦ ?_
  have hae := (UnitAddTorus.ae_periodicBoxMeasure_iff Real.two_pi_pos).1
    (smoothPeriodicDivFreeToV_toL2_comp_ae_eq 3 u0Smooth3D isSmooth_u0Smooth3D div_u0Smooth3D
      mean_u0Smooth3D i)
  dsimp only [u0V3D]
  rw [UnitAddTorus.torusCosCoeff_congr_ae hae, UnitAddTorus.torusSinCoeff_congr_ae hae]
  have hfreq_k0 : UnitAddTorus.periodicFreqSq (2 * Real.pi) k0Vec = 1 := by
    rw [UnitAddTorus.periodicFreqSq_twoPi, Fin.sum_univ_three]
    have h0 : k0Vec 0 = 1 := by decide
    have h1 : k0Vec 1 = 0 := by decide
    have h2 : k0Vec 2 = 0 := by decide
    rw [h0, h1, h2]; norm_num
  have hfreq_k1 : UnitAddTorus.periodicFreqSq (2 * Real.pi) k1Vec = 1 := by
    rw [UnitAddTorus.periodicFreqSq_twoPi, Fin.sum_univ_three]
    have h0 : k1Vec 0 = 0 := by decide
    have h1 : k1Vec 1 = 1 := by decide
    have h2 : k1Vec 2 = 0 := by decide
    rw [h0, h1, h2]; norm_num
  have hfreq_neg (m : Fin 3 → ℤ) :
      UnitAddTorus.periodicFreqSq (2 * Real.pi) (-m) =
        UnitAddTorus.periodicFreqSq (2 * Real.pi) m := by
    simp [UnitAddTorus.periodicFreqSq_twoPi]
  fin_cases i
  · constructor <;> simp [u0Smooth3D, UnitAddTorus.torusCosCoeff_def,
    UnitAddTorus.torusSinCoeff_def]
  · simp only [u0Smooth3D]
    exact torusCoeff_mFourier_re_eq_zero (fun h ↦ hk (h ▸ hfreq_k0))
      (fun h ↦ hk (h ▸ (hfreq_neg k0Vec).trans hfreq_k0))
  · simp only [u0Smooth3D]
    exact torusCoeff_mFourier_re_eq_zero (fun h ↦ hk (h ▸ hfreq_k1))
      (fun h ↦ hk (h ▸ (hfreq_neg k1Vec).trans hfreq_k1))

private theorem inner_vV3D_eq_two_mul_L2 (w : V 3) :
    ⟪vV3D, w⟫_ℝ = 2 * ⟪vV3D.toL2, w.toL2⟫_ℝ := by
  have hpd (j : Fin 3) (g : UnitAddTorus.PeriodicSobolev 3 (2 * Real.pi) 1) :
      UnitAddTorus.periodicPartialDerivL2 3 (2 * Real.pi) j g =
        UnitAddTorus.periodicPartDeriv j g := by
    refine UnitAddTorus.eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [UnitAddTorus.torusCosCoeff_periodicPartialDerivL2,
        UnitAddTorus.torusCosCoeff_periodicPartDeriv]; ring
    · rw [UnitAddTorus.torusSinCoeff_periodicPartialDerivL2,
        UnitAddTorus.torusSinCoeff_periodicPartDeriv]
  have hcomp0 : vV3D.toL2.comp 0 = 0 := by
    have hae : ((vV3D.toL2.comp 0 : _) : UnitAddTorus (Fin 3) → ℝ) =ᵐ[
        UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)] fun z ↦ vSmooth3D z 0 :=
      smoothPeriodicDivFreeToV_toL2_comp_ae_eq 3 vSmooth3D isSmooth_vSmooth3D
        div_vSmooth3D mean_vSmooth3D 0
    have hae0 : (vV3D.toL2.comp 0 : UnitAddTorus (Fin 3) → ℝ) =ᵐ[
        UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)] fun _ ↦ 0 :=
      hae.mono fun z hz ↦ by simpa [vSmooth3D] using hz
    exact Lp.ext (hae0.trans (Lp.coeFn_zero ℝ 2 _).symm)
  have hcomp1 : vV3D.toL2.comp 1 = 0 := by
    have hae : ((vV3D.toL2.comp 1 : _) : UnitAddTorus (Fin 3) → ℝ) =ᵐ[
        UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)] fun z ↦ vSmooth3D z 1 :=
      smoothPeriodicDivFreeToV_toL2_comp_ae_eq 3 vSmooth3D isSmooth_vSmooth3D
        div_vSmooth3D mean_vSmooth3D 1
    have hae1 : (vV3D.toL2.comp 1 : UnitAddTorus (Fin 3) → ℝ) =ᵐ[
        UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)] fun _ ↦ 0 :=
      hae.mono fun z hz ↦ by simpa [vSmooth3D] using hz
    exact Lp.ext (hae1.trans (Lp.coeFn_zero ℝ 2 _).symm)
  have hcomp0H : vV3D.comp 0 = 0 := by
    apply UnitAddTorus.PeriodicSobolev.toL2_injective
    simpa [UnitAddTorus.PeriodicSolenoidalH1.toL2_comp] using hcomp0
  have hcomp1H : vV3D.comp 1 = 0 := by
    apply UnitAddTorus.PeriodicSobolev.toL2_injective
    simpa [UnitAddTorus.PeriodicSolenoidalH1.toL2_comp] using hcomp1
  have hL2 : ⟪vV3D.toL2, w.toL2⟫_ℝ = ⟪vV3D.toL2.comp 2, w.toL2.comp 2⟫_ℝ := by
    rw [UnitAddTorus.PeriodicSolenoidalL2.inner_eq, Fin.sum_univ_three, hcomp0, hcomp1,
      inner_zero_left, inner_zero_left, zero_add, zero_add]
  rw [UnitAddTorus.PeriodicSolenoidalH1.inner_eq_periodicVecGradInner,
    UnitAddTorus.periodicVecGradInner_def, Fin.sum_univ_three]
  simp_rw [← UnitAddTorus.PeriodicSolenoidalH1.comp_def]
  rw [hcomp0H, hcomp1H, hL2]
  have hgrad0 (g : UnitAddTorus.PeriodicSobolev 3 (2 * Real.pi) 1) :
      UnitAddTorus.periodicGradInner 3 (2 * Real.pi) 0 g = 0 := by
    rw [← UnitAddTorus.sum_inner_periodicPartialDerivL2_eq_periodicGradInner]
    simp [map_zero]
  rw [hgrad0, hgrad0, zero_add, zero_add,
    ← UnitAddTorus.sum_inner_periodicPartialDerivL2_eq_periodicGradInner, Fin.sum_univ_three]
  have hae2 : ((vV3D.comp 2).val : UnitAddTorus (Fin 3) → ℝ) =ᵐ[
      UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)]
      fun z ↦ (UnitAddTorus.mFourier k01Vec z).im := by
    have h : ((vV3D.toL2.comp 2 : _) : UnitAddTorus (Fin 3) → ℝ) =ᵐ[
        UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)] fun z ↦ vSmooth3D z 2 :=
      smoothPeriodicDivFreeToV_toL2_comp_ae_eq 3 vSmooth3D isSmooth_vSmooth3D
        div_vSmooth3D mean_vSmooth3D 2
    rw [UnitAddTorus.PeriodicSolenoidalH1.toL2_comp, UnitAddTorus.PeriodicSobolev.toL2_apply] at h
    exact h.mono fun z hz ↦ by simpa [vSmooth3D] using hz
  have hcd_im : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z ↦
      (UnitAddTorus.mFourier k01Vec z).im) :=
    (contDiff_torusLift_mFourier_im k01Vec).of_le (by simp)
  have hcd_re : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z ↦
      (UnitAddTorus.mFourier k01Vec z).re) :=
    (contDiff_torusLift_mFourier_re k01Vec).of_le (by simp)
  have hdj (j : Fin 3) :
      ⟪UnitAddTorus.periodicPartialDerivL2 3 (2 * Real.pi) j (vV3D.comp 2),
        UnitAddTorus.periodicPartialDerivL2 3 (2 * Real.pi) j (w.comp 2)⟫_ℝ =
      ((k01Vec j : ℝ) ^ 2) * ⟪vV3D.toL2.comp 2, w.toL2.comp 2⟫_ℝ := by
    let g_re : UnitAddTorus.PeriodicSobolev 3 (2 * Real.pi) 1 := by
      have hg_cont : Continuous (fun z ↦ (UnitAddTorus.mFourier k01Vec z).re) :=
        Complex.continuous_re.comp (UnitAddTorus.mFourier k01Vec).continuous
      have hg_mem : MemLp (fun z ↦ (UnitAddTorus.mFourier k01Vec z).re) 2
          (UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)) :=
        hg_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
      refine ⟨hg_mem.toLp _, ?_⟩
      rw [UnitAddTorus.memPeriodicSobolev_iff]
      refine summable_of_ne_finset_zero (s := {k01Vec, -k01Vec}) fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hae_re := (UnitAddTorus.ae_periodicBoxMeasure_iff Real.two_pi_pos).1 hg_mem.coeFn_toLp
      rw [UnitAddTorus.torusCosCoeff_congr_ae hae_re, UnitAddTorus.torusSinCoeff_congr_ae hae_re]
      have hz := torusCoeff_mFourier_re_eq_zero hn.1 hn.2
      simp [hz.1, hz.2]
    have hgre_ae : (g_re.val : UnitAddTorus (Fin 3) → ℝ) =ᵐ[
        UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)]
        fun z ↦ (UnitAddTorus.mFourier k01Vec z).re :=
      ((Complex.continuous_re.comp
        (UnitAddTorus.mFourier k01Vec).continuous).memLp_of_hasCompactSupport
          (.of_compactSpace _)).coeFn_toLp
    have hd_eq : UnitAddTorus.periodicPartialDerivL2 3 (2 * Real.pi) j (vV3D.comp 2) =
        (k01Vec j : ℝ) • g_re.toL2 := by
      rw [hpd j]
      refine Lp.ext ?_
      have h1 := UnitAddTorus.periodicPartDeriv_ae_eq_scaledTorusPartDeriv hcd_im (vV3D.comp 2)
        hae2 j
      have h2 := (Lp.coeFn_smul (k01Vec j : ℝ) g_re.toL2).symm
      refine h1.trans (Filter.EventuallyEq.trans (hgre_ae.mono fun z hz ↦ ?_) h2)
      rw [Pi.smul_apply, smul_eq_mul, UnitAddTorus.PeriodicSobolev.toL2_apply, hz,
        (scaledTorusPartDeriv_mFourier_re_im k01Vec j z).2]
    have hd2_eq : UnitAddTorus.periodicPartialDerivL2 3 (2 * Real.pi) j g_re =
        -(k01Vec j : ℝ) • (vV3D.toL2.comp 2) := by
      rw [hpd j]
      refine Lp.ext ?_
      have h1 := UnitAddTorus.periodicPartDeriv_ae_eq_scaledTorusPartDeriv hcd_re g_re hgre_ae j
      have h2 := (Lp.coeFn_smul (-(k01Vec j : ℝ)) (vV3D.toL2.comp 2)).symm
      refine h1.trans (Filter.EventuallyEq.trans (hae2.mono fun z hz ↦ ?_) h2)
      rw [Pi.smul_apply, smul_eq_mul, UnitAddTorus.PeriodicSolenoidalH1.toL2_comp,
        UnitAddTorus.PeriodicSobolev.toL2_apply, hz,
        (scaledTorusPartDeriv_mFourier_re_im k01Vec j z).1]
    rw [hd_eq, inner_smul_left, conj_trivial]
    have hibp := UnitAddTorus.inner_periodicPartialDerivL2_eq_neg j g_re (w.comp 2)
    rw [UnitAddTorus.PeriodicSobolev.toL2_apply, UnitAddTorus.PeriodicSobolev.toL2_apply] at hibp
    have hibp' :
        ⟪g_re.toL2, UnitAddTorus.periodicPartialDerivL2 3 (2 * Real.pi) j (w.comp 2)⟫_ℝ =
          -⟪UnitAddTorus.periodicPartialDerivL2 3 (2 * Real.pi) j g_re, (w.comp 2).val⟫_ℝ := by
      rw [UnitAddTorus.PeriodicSobolev.toL2_apply]
      linarith [hibp]
    rw [hibp', hd2_eq, inner_smul_left, conj_trivial,
      UnitAddTorus.PeriodicSolenoidalH1.toL2_comp, UnitAddTorus.PeriodicSobolev.toL2_apply,
      UnitAddTorus.PeriodicSolenoidalH1.toL2_comp, UnitAddTorus.PeriodicSobolev.toL2_apply]
    ring_nf
  rw [hdj 0, hdj 1, hdj 2]
  have hk0 : k01Vec 0 = 1 := by decide
  have hk1 : k01Vec 1 = 1 := by decide
  have hk2 : k01Vec 2 = 0 := by decide
  rw [hk0, hk1, hk2]; norm_num; ring

private theorem inner_stokesEigenbasis_vV3D_eq_zero_of_ne_two {n : ℕ}
    (hne : UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) n ≠ 2) :
    ⟪UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) n, vV3D.toL2⟫_ℝ = 0 := by
  have h1 := inner_vV3D_eq_two_mul_L2 (UnitAddTorus.stokesEigenbasisH1 3 (by norm_num)
    (2 * Real.pi) n)
  have h2 := UnitAddTorus.inner_stokesEigenbasisH1_right 3 (by norm_num) (2 * Real.pi) vV3D n
  rw [UnitAddTorus.stokesEigenbasisH1_toL2] at h1
  have hmul : (2 - UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) n) *
      ⟪vV3D.toL2, UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) n⟫_ℝ = 0 := by
    linarith
  have hne0 : 2 - UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) n ≠ 0 :=
    sub_ne_zero.2 hne.symm
  rw [real_inner_comm]
  exact (mul_eq_zero.1 hmul).resolve_left hne0

private theorem vV3D_orth_galerkin12 :
    ∀ w ∈ UnitAddTorus.galerkinSubspace 3 (by norm_num) (2 * Real.pi) 12,
      ⟪w, vV3D.toL2⟫_ℝ = 0 := by
  intro w hw
  rw [UnitAddTorus.galerkinSubspace_def] at hw
  refine Submodule.span_induction (p := fun u _ ↦ ⟪u, vV3D.toL2⟫_ℝ = 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨n, hn, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range] at hn
    have hlam : UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) n = 1 :=
      (UnitAddTorus.stokesEigenvalue_two_pi_three_eq_one_iff (by norm_num) n).2 hn
    exact inner_stokesEigenbasis_vV3D_eq_zero_of_ne_two (by linarith)
  · simp
  · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
  · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]

private theorem stokesConvective_u0V3D_vV3D :
    UnitAddTorus.stokesConvective u0V3D u0V3D vV3D = -(2 * Real.pi ^ 3) := by
  have hu_ae (i : Fin 3) : ((u0V3D.comp i).val : UnitAddTorus (Fin 3) → ℝ) =ᵐ[
      UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)] fun z ↦ u0Smooth3D z i := by
    have h := smoothPeriodicDivFreeToV_toL2_comp_ae_eq 3 u0Smooth3D isSmooth_u0Smooth3D
      div_u0Smooth3D mean_u0Smooth3D i
    rwa [UnitAddTorus.PeriodicSolenoidalH1.toL2_comp, UnitAddTorus.PeriodicSobolev.toL2_apply] at h
  have hv_ae (i : Fin 3) : ((vV3D.comp i).val : UnitAddTorus (Fin 3) → ℝ) =ᵐ[
      UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)] fun z ↦ vSmooth3D z i := by
    have h := smoothPeriodicDivFreeToV_toL2_comp_ae_eq 3 vSmooth3D isSmooth_vSmooth3D
      div_vSmooth3D mean_vSmooth3D i
    rwa [UnitAddTorus.PeriodicSolenoidalH1.toL2_comp, UnitAddTorus.PeriodicSobolev.toL2_apply] at h
  have hu_cd (i : Fin 3) :
      ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z ↦ u0Smooth3D z i) :=
    (isSmooth_u0Smooth3D i).contDiff_one_torusLift Real.two_pi_pos.ne'
  rw [UnitAddTorus.stokesConvective_eq_of_smoothRep hu_ae hu_cd hu_ae hv_ae]
  have hv0 : (fun z ↦ vSmooth3D z 0) = fun _ ↦ 0 := funext fun z ↦ by simp [vSmooth3D]
  have hv1 : (fun z ↦ vSmooth3D z 1) = fun _ ↦ 0 := funext fun z ↦ by simp [vSmooth3D]
  have hsum_j (i : Fin 3) :
      ∑ j : Fin 3, ∫ z, u0Smooth3D z i *
          UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi) (fun z' ↦ u0Smooth3D z' j) i z *
          vSmooth3D z j ∂(UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)) =
        ∫ z, u0Smooth3D z i *
          UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi) (fun z' ↦ u0Smooth3D z' 2) i z *
          vSmooth3D z 2 ∂(UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)) := by
    rw [Fin.sum_univ_three]
    simp [vSmooth3D]
  simp_rw [hsum_j, Fin.sum_univ_three]
  have ht0 : ∫ z, u0Smooth3D z 0 *
      UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi) (fun z' ↦ u0Smooth3D z' 2) 0 z *
      vSmooth3D z 2 ∂(UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)) = 0 := by
    simp [u0Smooth3D]
  have ht2 : ∫ z, u0Smooth3D z 2 *
      UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi) (fun z' ↦ u0Smooth3D z' 2) 2 z *
      vSmooth3D z 2 ∂(UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)) = 0 := by
    have hd2 (z : UnitAddTorus (Fin 3)) :
        UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi) (fun z' ↦ u0Smooth3D z' 2) 2 z = 0 := by
      have hu2 : (fun z' ↦ u0Smooth3D z' 2) = fun z' ↦ (UnitAddTorus.mFourier k1Vec z').re :=
        funext fun z' ↦ by simp [u0Smooth3D]
      rw [hu2, (scaledTorusPartDeriv_mFourier_re_im k1Vec 2 z).1]
      have : k1Vec 2 = 0 := by decide
      simp [this]
    simp_rw [hd2]
    simp
  rw [ht0, ht2, zero_add, add_zero,
    UnitAddTorus.integral_periodicBoxMeasure_real Real.two_pi_pos.le]
  have hint_eq : ∫ z : UnitAddTorus (Fin 3),
      u0Smooth3D z 1 *
        UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi) (fun z' ↦ u0Smooth3D z' 2) 1 z *
        vSmooth3D z 2 = -(1 / 4 : ℝ) := by
    have hpt (z : UnitAddTorus (Fin 3)) :
        u0Smooth3D z 1 *
          UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi) (fun z' ↦ u0Smooth3D z' 2) 1 z *
          vSmooth3D z 2 =
        -((UnitAddTorus.mFourier k0Vec z).re * (UnitAddTorus.mFourier k1Vec z).im *
          (UnitAddTorus.mFourier k01Vec z).im) := by
      have hu1 : u0Smooth3D z 1 = (UnitAddTorus.mFourier k0Vec z).re := by simp [u0Smooth3D]
      have hu2 : (fun z' ↦ u0Smooth3D z' 2) = fun z' ↦ (UnitAddTorus.mFourier k1Vec z').re :=
        funext fun z' ↦ by simp [u0Smooth3D]
      have hv2 : vSmooth3D z 2 = (UnitAddTorus.mFourier k01Vec z).im := by simp [vSmooth3D]
      rw [hu1, hu2, hv2, (scaledTorusPartDeriv_mFourier_re_im k1Vec 1 z).1]
      have hk11 : k1Vec 1 = 1 := by decide
      rw [hk11]; simp
    simp_rw [hpt, integral_neg]
    have hC : ∫ z : UnitAddTorus (Fin 3),
        (((UnitAddTorus.mFourier k0Vec z).re * (UnitAddTorus.mFourier k1Vec z).im *
          (UnitAddTorus.mFourier k01Vec z).im : ℝ) : ℂ) = (1 / 4 : ℂ) := by
      have hexp (z : UnitAddTorus (Fin 3)) :
          (((UnitAddTorus.mFourier k0Vec z).re * (UnitAddTorus.mFourier k1Vec z).im *
            (UnitAddTorus.mFourier k01Vec z).im : ℝ) : ℂ) =
          (-(1 / 8 : ℂ)) *
            (UnitAddTorus.mFourier (k0Vec + k1Vec + k01Vec) z -
             UnitAddTorus.mFourier (k0Vec + k1Vec + -k01Vec) z -
             UnitAddTorus.mFourier (k0Vec + -k1Vec + k01Vec) z +
             UnitAddTorus.mFourier (k0Vec + -k1Vec + -k01Vec) z +
             UnitAddTorus.mFourier (-k0Vec + k1Vec + k01Vec) z -
             UnitAddTorus.mFourier (-k0Vec + k1Vec + -k01Vec) z -
             UnitAddTorus.mFourier (-k0Vec + -k1Vec + k01Vec) z +
             UnitAddTorus.mFourier (-k0Vec + -k1Vec + -k01Vec) z) := by
        have hre (k : Fin 3 → ℤ) : ((UnitAddTorus.mFourier k z).re : ℂ) * 2 =
            UnitAddTorus.mFourier k z + UnitAddTorus.mFourier (-k) z := by
          rw [UnitAddTorus.mFourier_neg]
          apply Complex.ext <;> simp; ring
        have him (k : Fin 3 → ℤ) : ((UnitAddTorus.mFourier k z).im : ℂ) * (2 * I) =
            UnitAddTorus.mFourier k z - UnitAddTorus.mFourier (-k) z := by
          rw [UnitAddTorus.mFourier_neg]
          apply Complex.ext <;> simp [Complex.mul_im]; ring
        have hmul : (((UnitAddTorus.mFourier k0Vec z).re * (UnitAddTorus.mFourier k1Vec z).im *
            (UnitAddTorus.mFourier k01Vec z).im : ℝ) : ℂ) * (-8) =
            (UnitAddTorus.mFourier k0Vec z + UnitAddTorus.mFourier (-k0Vec) z) *
            (UnitAddTorus.mFourier k1Vec z - UnitAddTorus.mFourier (-k1Vec) z) *
            (UnitAddTorus.mFourier k01Vec z - UnitAddTorus.mFourier (-k01Vec) z) := by
          rw [← hre k0Vec, ← him k1Vec, ← him k01Vec]
          push_cast
          have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
          linear_combination
            (-8 * ((UnitAddTorus.mFourier k0Vec z).re : ℂ) *
              ((UnitAddTorus.mFourier k1Vec z).im : ℂ) *
              ((UnitAddTorus.mFourier k01Vec z).im : ℂ)) * hI2
        apply mul_right_cancel₀ (by norm_num : (-8 : ℂ) ≠ 0)
        rw [hmul]
        simp only [UnitAddTorus.mFourier_add]
        ring
      simp_rw [hexp, integral_const_mul]
      have mkI (m : Fin 3 → ℤ) :
          Integrable (fun z : UnitAddTorus (Fin 3) ↦ UnitAddTorus.mFourier m z) :=
        (UnitAddTorus.mFourier m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have h12 : Integrable (fun z ↦
          UnitAddTorus.mFourier (k0Vec + k1Vec + k01Vec) z -
          UnitAddTorus.mFourier (k0Vec + k1Vec + -k01Vec) z) := (mkI _).sub (mkI _)
      have h13 : Integrable (fun z ↦
          UnitAddTorus.mFourier (k0Vec + k1Vec + k01Vec) z -
          UnitAddTorus.mFourier (k0Vec + k1Vec + -k01Vec) z -
          UnitAddTorus.mFourier (k0Vec + -k1Vec + k01Vec) z) := h12.sub (mkI _)
      have h14 : Integrable (fun z ↦
          UnitAddTorus.mFourier (k0Vec + k1Vec + k01Vec) z -
          UnitAddTorus.mFourier (k0Vec + k1Vec + -k01Vec) z -
          UnitAddTorus.mFourier (k0Vec + -k1Vec + k01Vec) z +
          UnitAddTorus.mFourier (k0Vec + -k1Vec + -k01Vec) z) := h13.add (mkI _)
      have h15 : Integrable (fun z ↦
          UnitAddTorus.mFourier (k0Vec + k1Vec + k01Vec) z -
          UnitAddTorus.mFourier (k0Vec + k1Vec + -k01Vec) z -
          UnitAddTorus.mFourier (k0Vec + -k1Vec + k01Vec) z +
          UnitAddTorus.mFourier (k0Vec + -k1Vec + -k01Vec) z +
          UnitAddTorus.mFourier (-k0Vec + k1Vec + k01Vec) z) := h14.add (mkI _)
      have h16 : Integrable (fun z ↦
          UnitAddTorus.mFourier (k0Vec + k1Vec + k01Vec) z -
          UnitAddTorus.mFourier (k0Vec + k1Vec + -k01Vec) z -
          UnitAddTorus.mFourier (k0Vec + -k1Vec + k01Vec) z +
          UnitAddTorus.mFourier (k0Vec + -k1Vec + -k01Vec) z +
          UnitAddTorus.mFourier (-k0Vec + k1Vec + k01Vec) z -
          UnitAddTorus.mFourier (-k0Vec + k1Vec + -k01Vec) z) := h15.sub (mkI _)
      have h17 : Integrable (fun z ↦
          UnitAddTorus.mFourier (k0Vec + k1Vec + k01Vec) z -
          UnitAddTorus.mFourier (k0Vec + k1Vec + -k01Vec) z -
          UnitAddTorus.mFourier (k0Vec + -k1Vec + k01Vec) z +
          UnitAddTorus.mFourier (k0Vec + -k1Vec + -k01Vec) z +
          UnitAddTorus.mFourier (-k0Vec + k1Vec + k01Vec) z -
          UnitAddTorus.mFourier (-k0Vec + k1Vec + -k01Vec) z -
          UnitAddTorus.mFourier (-k0Vec + -k1Vec + k01Vec) z) := h16.sub (mkI _)
      rw [integral_add h17 (mkI _), integral_sub h16 (mkI _), integral_sub h15 (mkI _),
        integral_add h14 (mkI _), integral_add h13 (mkI _), integral_sub h12 (mkI _),
        integral_sub (mkI _) (mkI _)]
      have hint_m (m : Fin 3 → ℤ) :
          ∫ z : UnitAddTorus (Fin 3), UnitAddTorus.mFourier m z = if m = 0 then 1 else 0 :=
        TauCeti.UnitAddTorus.integral_mFourier m
      simp_rw [hint_m]
      have h1 : k0Vec + k1Vec + k01Vec ≠ 0 := fun h ↦ by
        have := congrFun h 0; simp [k0Vec, k1Vec, k01Vec] at this
      have h2 : k0Vec + k1Vec + -k01Vec = 0 := by ext i; simp [k01Vec]
      have h3 : k0Vec + -k1Vec + k01Vec ≠ 0 := fun h ↦ by
        have := congrFun h 0; simp [k0Vec, k1Vec, k01Vec] at this
      have h4 : k0Vec + -k1Vec + -k01Vec ≠ 0 := fun h ↦ by
        have := congrFun h 1; simp [k0Vec, k1Vec, k01Vec] at this
      have h5 : -k0Vec + k1Vec + k01Vec ≠ 0 := fun h ↦ by
        have := congrFun h 1; simp [k0Vec, k1Vec, k01Vec] at this
      have h6 : -k0Vec + k1Vec + -k01Vec ≠ 0 := fun h ↦ by
        have := congrFun h 0; simp [k0Vec, k1Vec, k01Vec] at this
      have h7 : -k0Vec + -k1Vec + k01Vec = 0 := by ext i; simp [k01Vec]; ring
      have h8 : -k0Vec + -k1Vec + -k01Vec ≠ 0 := fun h ↦ by
        have := congrFun h 0; simp [k0Vec, k1Vec, k01Vec] at this
      simp [h1, h2, h3, h4, h5, h6, h7, h8]
      norm_num
    have hre_int := congrArg Complex.re hC
    have hint_real : Integrable (fun z : UnitAddTorus (Fin 3) ↦
        (UnitAddTorus.mFourier k0Vec z).re * (UnitAddTorus.mFourier k1Vec z).im *
          (UnitAddTorus.mFourier k01Vec z).im) :=
      (((Complex.continuous_re.comp (UnitAddTorus.mFourier k0Vec).continuous).mul
        (Complex.continuous_im.comp (UnitAddTorus.mFourier k1Vec).continuous)).mul
        (Complex.continuous_im.comp (UnitAddTorus.mFourier k01Vec).continuous)
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hpull : (∫ z : UnitAddTorus (Fin 3),
        (((UnitAddTorus.mFourier k0Vec z).re * (UnitAddTorus.mFourier k1Vec z).im *
          (UnitAddTorus.mFourier k01Vec z).im : ℝ) : ℂ)).re =
        ∫ z : UnitAddTorus (Fin 3),
          (UnitAddTorus.mFourier k0Vec z).re * (UnitAddTorus.mFourier k1Vec z).im *
            (UnitAddTorus.mFourier k01Vec z).im := by
      simp_rw [← Complex.ofRealCLM_apply]
      rw [← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint_real)]
      simp
    rw [hpull] at hre_int
    have h14 : ((1 / 4 : ℂ)).re = 1 / 4 := by norm_num
    rw [hre_int, h14]
  rw [hint_eq]; ring

/-- Erratum 4(a) (`lop83.tex:1243,1268`): there exists `u₀ ∈ V 3` in the 12-mode unit-frequency
Galerkin subspace and `v ∈ V 3` orthogonal to that subspace with `b(u₀, u₀, v) ≠ 0`. -/
theorem exists_lowDim_3d_convective_escape :
    ∃ u₀ : V 3, u₀.toL2 ∈ UnitAddTorus.galerkinSubspace 3 (by norm_num) (2 * Real.pi) 12 ∧
      ∃ v : V 3,
        (∀ w ∈ UnitAddTorus.galerkinSubspace 3 (by norm_num) (2 * Real.pi) 12,
          ⟪w, v.toL2⟫_ℝ = 0) ∧
        UnitAddTorus.stokesConvective u₀ u₀ v ≠ 0 := by
  refine ⟨u0V3D, u0V3D_mem_galerkin12, vV3D, vV3D_orth_galerkin12, ?_⟩
  rw [stokesConvective_u0V3D_vV3D]
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith [pow_pos hpi 3]

/-- Erratum 4(b) (`lop83.tex:1243,1268`): for every `ν > 0, T > 0`, the 12-mode 3D Galerkin
solution starting from `u0V3D ∈ span{w₀, ..., w₁₁}` does NOT satisfy `IsWeakNS 3 ν T`. -/
theorem disproof_3d_galerkin_12_isWeakNS {ν T : ℝ} (_hν : 0 < ν) (hT : 0 < T) :
    ∃ u₀ : V 3, u₀.toL2 ∈ UnitAddTorus.galerkinSubspace 3 (by norm_num) (2 * Real.pi) 12 ∧
      ¬ IsWeakNS 3 ν T u₀.toL2
        (fun t ↦ galerkinBasisSumV 3 (by norm_num) 12
          (galerkinCoeffSol 3 (by norm_num) le_rfl ν T hT.le 12 u₀.toL2 t)) := by
  refine ⟨u0V3D, u0V3D_mem_galerkin12, fun hweak ↦ ?_⟩
  rw [isWeakNS_iff_stokesForm] at hweak
  let c12 : ℝ → EuclideanSpace ℝ (Fin 12) :=
    galerkinCoeffSol 3 (by norm_num) le_rfl ν T hT.le 12 u0V3D.toL2
  let u12 : ℝ → V 3 := fun t ↦ galerkinBasisSumV 3 (by norm_num) 12 (c12 t)
  have hu12_0 : u12 0 = u0V3D := by
    refine UnitAddTorus.PeriodicSolenoidalH1.toL2_injective ?_
    rw [show (u12 0).toL2 = projH 3 (by norm_num) 12 u0V3D.toL2 by
      simp only [u12, c12, galerkinCoeffSol_zero, galerkinBasisSumV_toL2, projH_def]]
    exact (isLowDimInit_iff_projH_eq 3 (by norm_num) 12 u0V3D.toL2).1
      ((isLowDimInit_def 3 (by norm_num) 12 u0V3D.toL2).2 u0V3D_mem_galerkin12)
  have hu12_cont : ContinuousOn u12 (Set.Icc 0 T) := by
    have hc_cont := continuousOn_galerkinCoeffSol 3 (by norm_num) le_rfl ν T hT.le 12 u0V3D.toL2
    simp_rw [u12, galerkinBasisSumV_def]
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 12 ↦ ℝ) i).comp_continuousOn hc_cont).smul
      continuousOn_const
  let g : ℝ → ℝ := fun t ↦ UnitAddTorus.stokesConvective (u12 t) (u12 t) vV3D
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
    obtain ⟨C, hC, hbound⟩ := UnitAddTorus.exists_stokesConvective_norm_bound (d := 3) le_rfl
      (2 * Real.pi)
    have hcont_b : Continuous (fun w : V 3 ↦ UnitAddTorus.stokesConvective w w vV3D) := by
      rw [Metric.continuous_iff]
      intro w ε hε
      let K : ℝ := C * (2 * ‖w‖ + 1) * ‖vV3D‖ + 1
      have hK : 0 < K := by positivity
      refine ⟨min 1 (ε / K), lt_min one_pos (div_pos hε hK), fun w' hw' ↦ ?_⟩
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hw'
      have h1 : ‖w' - w‖ < 1 := lt_of_lt_of_le hw' (min_le_left _ _)
      have hw'_le : ‖w'‖ ≤ ‖w‖ + 1 := by
        have := norm_sub_le (w' - w) (-w); simp at this; linarith
      have hdiff : UnitAddTorus.stokesConvective w' w' vV3D -
          UnitAddTorus.stokesConvective w w vV3D =
          UnitAddTorus.stokesConvective (w' - w) w' vV3D +
            UnitAddTorus.stokesConvective w (w' - w) vV3D := by
        rw [UnitAddTorus.stokesConvective_sub_left le_rfl,
          UnitAddTorus.stokesConvective_sub_mid le_rfl]; ring
      rw [hdiff]
      calc |UnitAddTorus.stokesConvective (w' - w) w' vV3D +
              UnitAddTorus.stokesConvective w (w' - w) vV3D|
          ≤ |UnitAddTorus.stokesConvective (w' - w) w' vV3D| +
              |UnitAddTorus.stokesConvective w (w' - w) vV3D| := abs_add_le _ _
        _ ≤ C * ‖w' - w‖ * ‖w'‖ * ‖vV3D‖ + C * ‖w‖ * ‖w' - w‖ * ‖vV3D‖ :=
            add_le_add (hbound _ _ _) (hbound _ _ _)
        _ ≤ C * ‖w' - w‖ * (‖w‖ + 1) * ‖vV3D‖ + C * ‖w‖ * ‖w' - w‖ * ‖vV3D‖ := by gcongr
        _ = (C * (2 * ‖w‖ + 1) * ‖vV3D‖) * ‖w' - w‖ := by ring
        _ < K * (ε / K) := by
            have hlt : ‖w' - w‖ < ε / K := lt_of_lt_of_le hw' (min_le_right _ _)
            calc (C * (2 * ‖w‖ + 1) * ‖vV3D‖) * ‖w' - w‖
                ≤ K * ‖w' - w‖ :=
                  mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)
              _ < K * (ε / K) := mul_lt_mul_of_pos_left hlt hK
        _ = ε := mul_div_cancel₀ ε hK.ne'
    exact hcont_b.comp_continuousOn hu12_cont
  have hg0 : g 0 < 0 := by
    dsimp [g]; rw [hu12_0, stokesConvective_u0V3D_vV3D]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [pow_pos hpi 3]
  have hmem_nhds : g ⁻¹' Set.Iio 0 ∈ 𝓝[Set.Icc 0 T] 0 :=
    (hg_cont 0 ⟨le_rfl, hT.le⟩).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hg0)
  rw [Metric.mem_nhdsWithin_iff] at hmem_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := hmem_nhds
  let δ : ℝ := min (r / 2) (T / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_T : δ < T := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hg_neg_on : ∀ t ∈ Set.Icc 0 δ, g t < 0 := fun t ht ↦ by
    have hmem : t ∈ Metric.ball 0 r ∩ Set.Icc 0 T := by
      refine ⟨?_, ⟨ht.1, ht.2.trans hδ_lt_T.le⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    exact hr_sub hmem
  let b : ContDiffBump (δ / 2) := ⟨δ / 8, δ / 4, by positivity, by linarith⟩
  let φ : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ := fun t z i ↦ b t * vSmooth3D z i
  have hφ : IsSmoothDivFreeTestField 3 T φ := by
    rw [isSmoothDivFreeTestField_def]
    refine ⟨fun i ↦ ?_, ⟨T - 3 * δ / 4, by linarith, fun t ht z ↦ ?_⟩, fun t z ↦ ?_⟩
    · have h1 : ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) ↦ b p.1) := b.contDiff.comp contDiff_fst
      have h2 : ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) ↦
          vSmooth3D (UnitAddTorus.toScaledTorus 3 (2 * Real.pi) p.2) i) :=
        ((UnitAddTorus.isSmoothPeriodicTorus_iff 3 (2 * Real.pi) _).1
          (isSmooth_vSmooth3D i)).comp contDiff_snd
      exact h1.mul h2
    · funext i
      have hdist : b.rOut ≤ dist t (δ / 2) := by
        rw [Real.dist_eq]
        have : δ / 4 ≤ t - δ / 2 := by linarith
        exact this.trans (le_abs_self _)
      simp [φ, b.zero_of_le_dist hdist]
    · rw [UnitAddTorus.smoothPeriodicDiv_apply, Fin.sum_univ_three]
      have hf0 : (fun w ↦ φ t w 0) = fun _ ↦ b t * (0 : ℝ) :=
        funext fun w ↦ by simp [φ, vSmooth3D]
      have hf1 : (fun w ↦ φ t w 1) = fun _ ↦ b t * (0 : ℝ) :=
        funext fun w ↦ by simp [φ, vSmooth3D]
      have hf2 : (fun w ↦ φ t w 2) = fun w ↦ b t * (UnitAddTorus.mFourier k01Vec w).im :=
        funext fun w ↦ by simp [φ, vSmooth3D]
      have h0 (j : Fin 3) : UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi)
          (fun _ ↦ b t * (0 : ℝ)) j z = 0 := by
        simp [UnitAddTorus.scaledTorusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply]
      have h2 : UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi)
          (fun w ↦ b t * (UnitAddTorus.mFourier k01Vec w).im) 2 z = 0 := by
        have hd := ((TauCeti.UnitAddTorus.hasDerivAt_torus_single
          ((contDiff_torusLift_mFourier_im k01Vec).of_le (by simp)) 2 z 0).const_mul (b t)).deriv
        simp only [QuotientAddGroup.mk_zero, Pi.single_zero, add_zero] at hd
        rw [UnitAddTorus.scaledTorusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply, hd]
        have hpart := (scaledTorusPartDeriv_mFourier_re_im k01Vec 2 z).2
        have hk2 : k01Vec 2 = 0 := by decide
        rw [UnitAddTorus.scaledTorusPartDeriv_apply, hk2, Int.cast_zero, zero_mul] at hpart
        have htd : TauCeti.UnitAddTorus.torusPartDeriv
            (fun w ↦ (UnitAddTorus.mFourier k01Vec w).im) 2 z = 0 :=
          (mul_eq_zero.1 hpart).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
        rw [htd]; ring
      rw [hf0, hf1, hf2, h0 0, h0 1, h2]; ring
  have hfluct (t : ℝ) : hφ.fluctSliceV t = b t • vV3D := by
    refine UnitAddTorus.PeriodicSolenoidalH1.toL2_injective ?_
    have hinner_eq (u₀ : H 3) : ⟪u₀, (hφ.fluctSliceV t).toL2⟫_ℝ = ⟪u₀, (b t • vV3D).toL2⟫_ℝ := by
      rw [hφ.inner_fluctSliceV_L2_eq u₀ t, map_smul, inner_smul_right,
        UnitAddTorus.PeriodicSolenoidalL2.inner_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hv_ae := smoothPeriodicDivFreeToV_toL2_comp_ae_eq 3 vSmooth3D isSmooth_vSmooth3D
        div_vSmooth3D mean_vSmooth3D i
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae (hv_ae.mono fun z hz ↦ ?_)
      simp only [φ, RCLike.inner_apply, conj_trivial]
      dsimp only [vV3D]
      rw [hz]
      ring
    have hself := hinner_eq ((hφ.fluctSliceV t).toL2 - (b t • vV3D).toL2)
    rw [inner_sub_left, inner_sub_left] at hself
    have hnorm_sq : ‖(hφ.fluctSliceV t).toL2 - (b t • vV3D).toL2‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq))
  have hu12_mem (t : ℝ) : (u12 t).toL2 ∈ UnitAddTorus.galerkinSubspace 3 (by norm_num)
      (2 * Real.pi) 12 := by
    rw [UnitAddTorus.galerkinSubspace_def]
    simp only [u12, galerkinBasisSumV_toL2, decoderH_def]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i.1, Finset.mem_coe.2 (Finset.mem_range.2 i.2), rfl⟩)
  have horth_dt (t : ℝ) : ⟪(u12 t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ = 0 := by
    have hdt_eq : ⟪(u12 t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ =
        deriv b t * ⟪(u12 t).toL2, vV3D.toL2⟫_ℝ := by
      rw [hφ.inner_fluctDtSliceV_eq (u12 t) t, UnitAddTorus.PeriodicSolenoidalL2.inner_eq,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hv_ae := smoothPeriodicDivFreeToV_toL2_comp_ae_eq 3 vSmooth3D isSmooth_vSmooth3D
        div_vSmooth3D mean_vSmooth3D i
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae (hv_ae.mono fun z hz ↦ ?_)
      have hderiv_pt : deriv (fun r ↦ φ r z i) t = deriv b t * vSmooth3D z i :=
        ((b.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) t).hasDerivAt.mul_const
          (vSmooth3D z i)).deriv
      simp only [RCLike.inner_apply, conj_trivial]
      dsimp only [vV3D]
      rw [hderiv_pt, hz]
      ring
    rw [hdt_eq, vV3D_orth_galerkin12 _ (hu12_mem t), mul_zero]
  have horth_visc (t : ℝ) : ⟪u12 t, hφ.fluctSliceV t⟫_ℝ = 0 := by
    rw [hfluct t, inner_smul_right, real_inner_comm, inner_vV3D_eq_two_mul_L2, real_inner_comm,
      vV3D_orth_galerkin12 _ (hu12_mem t), mul_zero, mul_zero]
  have horth_init : ⟪u0V3D.toL2, (hφ.fluctSliceV 0).toL2⟫_ℝ = 0 := by
    rw [hfluct 0, map_smul, inner_smul_right, vV3D_orth_galerkin12 _ u0V3D_mem_galerkin12, mul_zero]
  have hwid : -(∫ t in (0 : ℝ)..T, ⟪(u12 t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ) +
      (∫ t in (0 : ℝ)..T, UnitAddTorus.stokesConvective (u12 t) (u12 t) (hφ.fluctSliceV t)) +
      ν * (∫ t in (0 : ℝ)..T, ⟪u12 t, hφ.fluctSliceV t⟫_ℝ) =
      ⟪u0V3D.toL2, (hφ.fluctSliceV 0).toL2⟫_ℝ := hweak.2.2 φ hφ
  simp_rw [horth_dt, horth_visc, horth_init] at hwid
  have hconv_t (t : ℝ) :
      UnitAddTorus.stokesConvective (u12 t) (u12 t) (hφ.fluctSliceV t) = b t * g t := by
    rw [hfluct t, UnitAddTorus.stokesConvective_smul_right]
  simp_rw [hconv_t] at hwid
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero, neg_zero, zero_add,
    mul_zero, add_zero] at hwid
  have hbg_cont : ContinuousOn (fun t ↦ -(b t * g t)) (Set.Icc 0 T) :=
    ((b.continuous.continuousOn).mul hg_cont).neg
  have hbg_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ -(b t * g t) := fun t ht ↦ by
    by_cases htd : t ≤ δ
    · have := hg_neg_on t ⟨ht.1, htd⟩
      have hb0 : 0 ≤ b t := b.nonneg
      nlinarith
    · have hdist : b.rOut ≤ dist t (δ / 2) := by
        rw [Real.dist_eq]
        have : δ / 4 ≤ t - δ / 2 := by linarith
        exact this.trans (le_abs_self _)
      simp [b.zero_of_le_dist hdist]
  have hbg_pos : 0 < -(b (δ / 2) * g (δ / 2)) := by
    have hb1 : b (δ / 2) = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by positivity))
    have hg1 : g (δ / 2) < 0 := hg_neg_on (δ / 2) ⟨by positivity, by linarith⟩
    rw [hb1, one_mul]; linarith
  have hint_pos : 0 < ∫ t in (0 : ℝ)..T, -(b t * g t) :=
    intervalIntegral.integral_pos hT hbg_cont (fun x hx ↦ hbg_nonneg x ⟨hx.1.le, hx.2⟩)
      ⟨δ / 2, ⟨by positivity, by linarith⟩, hbg_pos⟩
  rw [intervalIntegral.integral_neg, hwid, neg_zero] at hint_pos
  exact lt_irrefl 0 hint_pos

/-- Erratum 4(c) (`lop83.tex:1243,1268`): for every `ν > 0, T > 0`, the 12-mode Galerkin solution
from `u0V3D ∈ span{w₀, ..., w₁₁}` disagrees with some higher-order Galerkin solution `m > 12`. -/
theorem disproof_3d_galerkin_higher_eq {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    ∃ u₀ : V 3, u₀.toL2 ∈ UnitAddTorus.galerkinSubspace 3 (by norm_num) (2 * Real.pi) 12 ∧
      ∃ m > 12, ∃ t ∈ Set.Icc 0 T,
        galerkinBasisSumV 3 (by norm_num) m
          (galerkinCoeffSol 3 (by norm_num) le_rfl ν T hT.le m u₀.toL2 t) ≠
        galerkinBasisSumV 3 (by norm_num) 12
          (galerkinCoeffSol 3 (by norm_num) le_rfl ν T hT.le 12 u₀.toL2 t) := by
  have htend := UnitAddTorus.tendsto_stokesEigenvalue_atTop 3 (by norm_num) Real.two_pi_pos
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨N, hN⟩ := htend 3
  let M : ℕ := max N 13
  have hM_gt : 12 < M := lt_of_lt_of_le (by norm_num) (le_max_right N 13)
  have hM_big : ∀ n ≥ M, UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) n ≠ 2 :=
    fun n hn ↦ by
      have hge := hN n (le_trans (le_max_left N 13) hn)
      linarith
  let η : EuclideanSpace ℝ (Fin M) := encoderH 3 (by norm_num) M vV3D.toL2
  have hv_memM : galerkinBasisSumV 3 (by norm_num) M η = vV3D := by
    refine UnitAddTorus.PeriodicSolenoidalH1.toL2_injective ?_
    rw [galerkinBasisSumV_toL2, ← projH_def, projH_eq_galerkinProj, UnitAddTorus.galerkinProj_apply]
    let b := UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi)
    have hzero : ∀ n ∉ Finset.range M, (b.repr vV3D.toL2) n • b n = 0 := fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      rw [b.repr_apply_apply, inner_stokesEigenbasis_vV3D_eq_zero_of_ne_two (hM_big n hn),
        zero_smul]
    have hsum := (hasSum_sum_of_ne_finset_zero hzero).unique (b.hasSum_repr vV3D.toL2)
    simpa only [b, HilbertBasis.repr_apply_apply] using hsum
  have hu0_memM : u0V3D.toL2 ∈ UnitAddTorus.galerkinSubspace 3 (by norm_num) (2 * Real.pi) M := by
    have hsub : UnitAddTorus.galerkinSubspace 3 (by norm_num) (2 * Real.pi) 12 ≤
        UnitAddTorus.galerkinSubspace 3 (by norm_num) (2 * Real.pi) M := by
      rw [UnitAddTorus.galerkinSubspace_def, UnitAddTorus.galerkinSubspace_def]
      refine Submodule.span_mono (Set.image_mono ?_)
      intro n hn
      rw [Finset.mem_coe, Finset.mem_range] at hn ⊢
      omega
    exact hsub u0V3D_mem_galerkin12
  refine ⟨u0V3D, u0V3D_mem_galerkin12, M, hM_gt, ?_⟩
  by_contra hEq
  push Not at hEq
  let cM := galerkinCoeffSol 3 (by norm_num) le_rfl ν T hT.le M u0V3D.toL2
  have hinner_zero : ∀ t ∈ Set.Icc 0 T, ⟪cM t, η⟫_ℝ = 0 := fun t ht ↦ by
    have heq_t : galerkinBasisSumV 3 (by norm_num) M (cM t) =
        galerkinBasisSumV 3 (by norm_num) 12
          (galerkinCoeffSol 3 (by norm_num) le_rfl ν T hT.le 12 u0V3D.toL2 t) := hEq t ht
    have hdec_inner : ⟪cM t, η⟫_ℝ =
        ⟪(galerkinBasisSumV 3 (by norm_num) M (cM t)).toL2, vV3D.toL2⟫_ℝ := by
      rw [← hv_memM, galerkinBasisSumV_toL2, galerkinBasisSumV_toL2]
      have horth := (UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi)).orthonormal
      rw [decoderH_def, decoderH_def, sum_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      have hterm (j : Fin M) :
          ⟪cM t i • UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) i.1,
            η j • UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) j.1⟫_ℝ =
            if i = j then η i * cM t i else 0 := by
        rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.1 horth) i.1 j.1]
        by_cases hij : i = j
        · subst hij; simp [mul_comm]
        · simp [hij, Fin.val_ne_of_ne hij]
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true, RCLike.inner_apply,
        conj_trivial]
    rw [hdec_inner, heq_t]
    refine vV3D_orth_galerkin12 _ ?_
    rw [UnitAddTorus.galerkinSubspace_def, galerkinBasisSumV_toL2, decoderH_def]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i.1, Finset.mem_coe.2 (Finset.mem_range.2 i.2), rfl⟩)
  have hd1 : HasDerivWithinAt (fun t ↦ ⟪cM t, η⟫_ℝ)
      ⟪galerkinCoeffField 3 (by norm_num) ν M (cM 0), η⟫_ℝ (Set.Icc 0 T) 0 := by
    have hc0 := hasDerivWithinAt_galerkinCoeffSol 3 (by norm_num) le_rfl hν.le hT.le M u0V3D.toL2
      ⟨le_rfl, hT.le⟩
    have hc0' : cM 0 = encoderH 3 (by norm_num) M u0V3D.toL2 :=
      galerkinCoeffSol_zero 3 (by norm_num) le_rfl ν T hT.le M u0V3D.toL2
    rw [hc0']
    exact (hc0.inner ℝ (hasDerivWithinAt_const 0 (Set.Icc 0 T) η)).congr_deriv (by simp)
  have hd2 : HasDerivWithinAt (fun t ↦ ⟪cM t, η⟫_ℝ) 0 (Set.Icc 0 T) 0 :=
    (hasDerivWithinAt_const 0 (Set.Icc 0 T) (0 : ℝ)).congr hinner_zero
      (hinner_zero 0 ⟨le_rfl, hT.le⟩)
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 T) 0 :=
    uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩
  have hzero_deriv : ⟪galerkinCoeffField 3 (by norm_num) ν M (cM 0), η⟫_ℝ = 0 := by
    rw [← hd1.derivWithin huniq, hd2.derivWithin huniq]
  rw [inner_galerkinCoeffField 3 (by norm_num) le_rfl ν M (cM 0) η, hv_memM] at hzero_deriv
  have huM0 : galerkinBasisSumV 3 (by norm_num) M (cM 0) = u0V3D := by
    refine UnitAddTorus.PeriodicSolenoidalH1.toL2_injective ?_
    rw [show (galerkinBasisSumV 3 (by norm_num) M (cM 0)).toL2 =
        projH 3 (by norm_num) M u0V3D.toL2 by
      simp only [cM, galerkinCoeffSol_zero, galerkinBasisSumV_toL2, projH_def]]
    exact (isLowDimInit_iff_projH_eq 3 (by norm_num) M u0V3D.toL2).1
      ((isLowDimInit_def 3 (by norm_num) M u0V3D.toL2).2 hu0_memM)
  have horth0 : ⟪u0V3D, vV3D⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_vV3D_eq_two_mul_L2, real_inner_comm,
      vV3D_orth_galerkin12 _ u0V3D_mem_galerkin12, mul_zero]
  rw [huM0, horth0, mul_zero, zero_sub, stokesConvective_u0V3D_vV3D] at hzero_deriv
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith [pow_pos hpi 3]

end Erratum4

end Papers.arxiv_2306_10685
