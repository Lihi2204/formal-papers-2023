module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "HWI
   inequalities in discrete spaces via couplings", arXiv:2312.01368,
   https://arxiv.org/abs/2312.01368, DOI: https://doi.org/10.1214/24-ecp595. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01368.GaussianFlowEntropy

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.InformationTheory.Entropy.Euclidean
import PaperLib.InformationTheory.FisherInformation.GaussianSmoothing
import PaperLib.InformationTheory.KullbackLeibler.WeakLowerSemicontinuity
import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# De Bruijn Entropy Production Identity along the Ornstein–Uhlenbeck Flow

This module proves finiteness of `klDiv ν (stdGaussianMeasure d)` when
`gaussianRelFisherInfo d ν ≠ ⊤` and establishes the de Bruijn entropy production identity
(`arXiv:2312.01368`, Section 2, `main.tex` line 162):
`H(ν | γ) = H(P_t^* ν | γ) + ∫ s in 0..t, I(P_s^* ν | γ)`
unconditionally for every probability measure `ν` on `EuclideanSpace ℝ (Fin d)` with finite
relative Fisher information.

## Main declarations

* `Papers.arxiv_2312_01368.klDiv_ne_top_of_gaussianRelFisherInfo_ne_top`: finiteness of relative
  entropy from finite relative Fisher information.
* `Papers.arxiv_2312_01368.deBruijn_ouFlow`: de Bruijn identity along the Ornstein–Uhlenbeck flow.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Pointwise
  RealInnerProductSpace Topology

namespace Papers.arxiv_2312_01368

/-! ### Part 1: Uniform Bounds, Majorants, and Derivative of Entropy Along Heat Flow -/

private lemma exp_two_mul_sub_one_pos {t : ℝ} (ht : 0 < t) :
    0 < Real.exp (2 * t) - 1 := by
  have := Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * t); linarith

private lemma one_sub_exp_neg_two_mul_pos {t : ℝ} (ht : 0 < t) :
    0 < 1 - Real.exp (-2 * t) := by
  have := Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0); linarith

private lemma integrable_isotropicGaussianPDF_sub {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ InformationTheory.isotropicGaussianPDF t (x - y)) ν := by
  set M : ℝ := (2 * Real.pi * t) ^ (-(d : ℝ) / 2)
  refine (integrable_const M).mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · exact ((InformationTheory.contDiff_isotropicGaussianPDF t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (InformationTheory.isotropicGaussianPDF_nonneg _ _),
      InformationTheory.isotropicGaussianPDF_apply ht, finrank_euclideanSpace_fin]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)))

private lemma exists_log_gaussianSmoothDensity_bound {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧ ∀ ⦃t : ℝ⦄, t ∈ Icc a b →
      ∀ x : EuclideanSpace ℝ (Fin d),
        |Real.log (InformationTheory.gaussianSmoothDensity ν t x) + 1| ≤ A + B * ‖x‖ ^ 2 := by
  have hb : 0 < b := ha.trans_le hab
  have htend : Tendsto (fun n : ℕ ↦ ν (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n))
      atTop (nhds (ν univ)) := by
    rw [← Metric.iUnion_closedBall_nat (0 : EuclideanSpace ℝ (Fin d))]
    exact tendsto_measure_iUnion_atTop fun _ _ hmn ↦
      Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (1 / 2) < ν (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n) := by
    rw [measure_univ] at htend
    exact htend.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨R, hR⟩ := hev.exists
  have hR_real : (1 / 2 : ℝ) ≤ (ν (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)).toReal := by
    rw [← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hR.le
  set c_lo : ℝ := (1 / 2 : ℝ) * (2 * Real.pi * b) ^ (-(d : ℝ) / 2) *
    Real.exp (-((R : ℝ) ^ 2) / a)
  set c_hi : ℝ := (2 * Real.pi * a) ^ (-(d : ℝ) / 2)
  have hc_lo_pos : 0 < c_lo := by positivity
  have hc_hi_pos : 0 < c_hi := by positivity
  refine ⟨|Real.log c_lo| + |Real.log c_hi| + 1, 1 / a, by positivity, by positivity, ?_⟩
  intro t ht x
  have ht_pos : 0 < t := ha.trans_le ht.1
  have hg_pos : 0 < InformationTheory.gaussianSmoothDensity ν t x :=
    InformationTheory.gaussianSmoothDensity_pos ν ht_pos x
  have hup : InformationTheory.gaussianSmoothDensity ν t x ≤ c_hi := by
    rw [InformationTheory.gaussianSmoothDensity_apply ν ht_pos]
    calc ∫ y, InformationTheory.isotropicGaussianPDF t (x - y) ∂ν
        ≤ ∫ _ : EuclideanSpace ℝ (Fin d), c_hi ∂ν := by
          refine integral_mono (integrable_isotropicGaussianPDF_sub ν ht_pos x)
            (integrable_const c_hi) fun y ↦ ?_
          rw [InformationTheory.isotropicGaussianPDF_apply ht_pos, finrank_euclideanSpace_fin]
          have hr : (2 * Real.pi * t) ^ (-(d : ℝ) / 2) ≤ c_hi :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos, ht.1])
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) zero_le_two)
          exact (mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
                (by positivity)))).trans hr
      _ = c_hi := by simp
  have hlo : c_lo * Real.exp (-‖x‖ ^ 2 / a) ≤ InformationTheory.gaussianSmoothDensity ν t x := by
    rw [InformationTheory.gaussianSmoothDensity_apply ν ht_pos]
    set S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
    have hS_meas : MeasurableSet S := measurableSet_closedBall
    have hsub_le : ∀ y ∈ S, c_lo * 2 * Real.exp (-‖x‖ ^ 2 / a) ≤
        InformationTheory.isotropicGaussianPDF t (x - y) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hnorm_sq : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * (R : ℝ) ^ 2 := by
        have htri : ‖x - y‖ ≤ ‖x‖ + (R : ℝ) := (norm_sub_le x y).trans (by gcongr)
        nlinarith [norm_nonneg (x - y), sq_nonneg (‖x‖ - (R : ℝ))]
      have hexp_ge : Real.exp (-(‖x‖ ^ 2 + (R : ℝ) ^ 2) / a) ≤
          Real.exp (-‖x - y‖ ^ 2 / (2 * t)) := by
        rw [Real.exp_le_exp]
        have h1 : ‖x - y‖ ^ 2 / (2 * t) ≤ (2 * ‖x‖ ^ 2 + 2 * (R : ℝ) ^ 2) / (2 * a) :=
          div_le_div₀ (by positivity) hnorm_sq (by positivity) (by linarith [ht.1])
        have h2 : (2 * ‖x‖ ^ 2 + 2 * (R : ℝ) ^ 2) / (2 * a) = (‖x‖ ^ 2 + (R : ℝ) ^ 2) / a := by
          field_simp [ha.ne']
        rw [neg_div, neg_div]
        linarith
      have hrpow_ge : (2 * Real.pi * b) ^ (-(d : ℝ) / 2) ≤
          (2 * Real.pi * t) ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos, ht.2])
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) zero_le_two)
      rw [InformationTheory.isotropicGaussianPDF_apply ht_pos, finrank_euclideanSpace_fin]
      calc c_lo * 2 * Real.exp (-‖x‖ ^ 2 / a)
          = (2 * Real.pi * b) ^ (-(d : ℝ) / 2) *
              (Real.exp (-((R : ℝ) ^ 2) / a) * Real.exp (-‖x‖ ^ 2 / a)) := by
            dsimp [c_lo]; ring
        _ = (2 * Real.pi * b) ^ (-(d : ℝ) / 2) *
              Real.exp (-(‖x‖ ^ 2 + (R : ℝ) ^ 2) / a) := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * t)) :=
            mul_le_mul hrpow_ge hexp_ge (Real.exp_pos _).le (by positivity)
    have hset_ge : (ν.real S) * (c_lo * 2 * Real.exp (-‖x‖ ^ 2 / a)) ≤
        ∫ y in S, InformationTheory.isotropicGaussianPDF t (x - y) ∂ν := by
      have hconst := setIntegral_const (c_lo * 2 * Real.exp (-‖x‖ ^ 2 / a)) (μ := ν) (s := S)
      rw [← smul_eq_mul, ← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top ν S).ne))
        ((integrable_isotropicGaussianPDF_sub ν ht_pos x).integrableOn)
        hS_meas hsub_le
    have hle_full : ∫ y in S, InformationTheory.isotropicGaussianPDF t (x - y) ∂ν ≤
        ∫ y, InformationTheory.isotropicGaussianPDF t (x - y) ∂ν :=
      setIntegral_le_integral (integrable_isotropicGaussianPDF_sub ν ht_pos x)
        (ae_of_all _ fun _ ↦ InformationTheory.isotropicGaussianPDF_nonneg _ _)
    calc c_lo * Real.exp (-‖x‖ ^ 2 / a)
        = (1 / 2 : ℝ) * (c_lo * 2 * Real.exp (-‖x‖ ^ 2 / a)) := by ring
      _ ≤ (ν.real S) * (c_lo * 2 * Real.exp (-‖x‖ ^ 2 / a)) :=
          mul_le_mul_of_nonneg_right hR_real (by positivity)
      _ ≤ ∫ y, InformationTheory.isotropicGaussianPDF t (x - y) ∂ν := hset_ge.trans hle_full
  have hlog_up : Real.log (InformationTheory.gaussianSmoothDensity ν t x) ≤ Real.log c_hi :=
    Real.log_le_log hg_pos hup
  have hlog_lo : Real.log c_lo - ‖x‖ ^ 2 / a ≤
      Real.log (InformationTheory.gaussianSmoothDensity ν t x) := by
    have h := Real.log_le_log (mul_pos hc_lo_pos (Real.exp_pos _)) hlo
    rw [Real.log_mul hc_lo_pos.ne' (Real.exp_pos _).ne', Real.log_exp, neg_div] at h
    linarith
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log c_lo)
    nlinarith [abs_nonneg (Real.log c_hi), show (1 / a) * ‖x‖ ^ 2 = ‖x‖ ^ 2 / a by ring]
  · have := le_abs_self (Real.log c_hi)
    nlinarith [abs_nonneg (Real.log c_lo), sq_nonneg ‖x‖,
      show (0 : ℝ) ≤ (1 / a) * ‖x‖ ^ 2 by positivity]

private lemma integrable_heatKernel_conv_dom {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x ↦ ‖x‖ ^ 2) ν) {b : ℝ} (hb : 0 < b) (CA CB : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ y : EuclideanSpace ℝ (Fin d), (CA + CB * ‖y‖ ^ 2) * TauCeti.heatKernel b (x - y) ∂ν)
      volume := by
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ (CA + CB * ‖p.2‖ ^ 2) * TauCeti.heatKernel b (p.1 - p.2)
  have hF_meas : AEStronglyMeasurable F (volume.prod ν) := by
    refine Continuous.aestronglyMeasurable ?_
    exact (continuous_const.add (continuous_const.mul (continuous_snd.norm.pow 2))).mul
      ((TauCeti.contDiff_heatKernel b (k := 0)).continuous.comp
        (continuous_fst.sub continuous_snd))
  have hF_prod : Integrable F (volume.prod ν) := by
    refine (MeasureTheory.integrable_prod_iff' hF_meas).mpr ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · exact ((TauCeti.integrable_heatKernel hb).comp_sub_right y).const_mul (CA + CB * ‖y‖ ^ 2)
    · have hnorm_int : ∀ y : EuclideanSpace ℝ (Fin d),
          ∫ x, ‖F (x, y)‖ ∂volume = |CA + CB * ‖y‖ ^ 2| := fun y ↦ by
        simp_rw [F, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (TauCeti.heatKernel_pos hb _).le,
          integral_const_mul, integral_sub_right_eq_self (TauCeti.heatKernel b) y,
          TauCeti.integral_heatKernel hb, mul_one]
      simp_rw [hnorm_int]
      exact ((integrable_const CA).add (hν2.const_mul CB)).abs
  exact hF_prod.integral_prod_left

private lemma exists_poly_mul_iteratedFDeriv_gaussianSmoothDensity_dom {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x ↦ ‖x‖ ^ 2) ν)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (m : ℕ) (hm : m ≤ 2) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ dom : EuclideanSpace ℝ (Fin d) → ℝ, Integrable dom volume ∧
      ∀ ⦃t : ℝ⦄, t ∈ Icc a b → ∀ x : EuclideanSpace ℝ (Fin d),
        (A + B * ‖x‖ ^ 2) *
            ‖iteratedFDeriv ℝ m (InformationTheory.gaussianSmoothDensity ν t) x‖ ≤
          dom x := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨C₀, hC₀_pos, hbd₀⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel
      (E := EuclideanSpace ℝ (Fin d)) m
  obtain ⟨C₂, hC₂_pos, hbd₂⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le
      (E := EuclideanSpace ℝ (Fin d)) m (by norm_num : (0 : ℝ) ≤ 2)
  set κ₁ : ℝ := (b / a) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2)
  set κ₂ : ℝ := (b / a) ^ ((d : ℝ) / 2)
  set M₀ : ℝ := C₀ * (a / 2) ^ (-(m : ℝ) / 2) * κ₁
  set M₂ : ℝ := C₂ * ((b / 2) ^ ((2 - (m : ℝ)) / 2) + (a / 2) ^ ((2 - (m : ℝ)) / 2)) * κ₂
  set CA : ℝ := A * M₀ + 2 * B * M₂
  set CB : ℝ := 2 * B * M₀
  refine ⟨fun x ↦ ∫ y, (CA + CB * ‖y‖ ^ 2) * TauCeti.heatKernel (2 * b) (x - y) ∂ν,
    integrable_heatKernel_conv_dom ν hν2 (by positivity) CA CB, ?_⟩
  intro t ht x
  have ht_pos : 0 < t := ha.trans_le ht.1
  have ht2_pos : 0 < t / 2 := half_pos ht_pos
  have hcomp_t_2b : ∀ z : EuclideanSpace ℝ (Fin d),
      TauCeti.heatKernel t z ≤ κ₁ * TauCeti.heatKernel (2 * b) z := fun z ↦ by
    have h1 := TauCeti.heatKernel_le_mul_heatKernel ht_pos ht.2 z
    have h2 := TauCeti.heatKernel_le_mul_heatKernel hb (by linarith : b ≤ 2 * b) z
    have hr1 : (b / t) ^ ((d : ℝ) / 2) ≤ (b / a) ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hb.le ha ht.1) (by positivity)
    have hr2 : (2 * b / b) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) := by
      congr 1; field_simp [hb.ne']
    rw [finrank_euclideanSpace_fin] at h1 h2
    calc TauCeti.heatKernel t z
        ≤ (b / t) ^ ((d : ℝ) / 2) * TauCeti.heatKernel b z := h1
      _ ≤ (b / a) ^ ((d : ℝ) / 2) * TauCeti.heatKernel b z :=
          mul_le_mul_of_nonneg_right hr1 (TauCeti.heatKernel_pos hb z).le
      _ ≤ (b / a) ^ ((d : ℝ) / 2) * ((2 * b / b) ^ ((d : ℝ) / 2) *
            TauCeti.heatKernel (2 * b) z) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = κ₁ * TauCeti.heatKernel (2 * b) z := by rw [hr2]; dsimp [κ₁]; ring
  have hcomp_2t_2b : ∀ z : EuclideanSpace ℝ (Fin d),
      TauCeti.heatKernel (2 * t) z ≤ κ₂ * TauCeti.heatKernel (2 * b) z := fun z ↦ by
    have h1 := TauCeti.heatKernel_le_mul_heatKernel (by positivity : 0 < 2 * t)
      (by linarith [ht.2] : 2 * t ≤ 2 * b) z
    have hr : (2 * b / (2 * t)) ^ ((d : ℝ) / 2) ≤ κ₂ := by
      have heq : 2 * b / (2 * t) = b / t := by field_simp
      rw [heq]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hb.le ha ht.1) (by positivity)
    rw [finrank_euclideanSpace_fin] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hr (TauCeti.heatKernel_pos (by positivity) z).le)
  have hker0 : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ m (InformationTheory.isotropicGaussianPDF t) z‖ ≤
        M₀ * TauCeti.heatKernel (2 * b) z := fun z ↦ by
    have hiso : (InformationTheory.isotropicGaussianPDF t : EuclideanSpace ℝ (Fin d) → ℝ) =
        TauCeti.heatKernel (t / 2) := funext fun w ↦
      InformationTheory.isotropicGaussianPDF_of_pos ht_pos w
    rw [hiso]
    have hb0 := hbd₀ (t / 2) ht2_pos z
    have hpow : (t / 2) ^ (-(m : ℝ) / 2) ≤ (a / 2) ^ (-(m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [ht.1])
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) zero_le_two)
    have hM0_nn : 0 ≤ C₀ * (a / 2) ^ (-(m : ℝ) / 2) :=
      mul_nonneg hC₀_pos.le (Real.rpow_nonneg (by positivity) _)
    calc ‖iteratedFDeriv ℝ m (TauCeti.heatKernel (t / 2)) z‖
        ≤ C₀ * (t / 2) ^ (-(m : ℝ) / 2) * TauCeti.heatKernel (2 * (t / 2)) z := hb0
      _ = C₀ * (t / 2) ^ (-(m : ℝ) / 2) * TauCeti.heatKernel t z := by
          rw [mul_div_cancel₀ _ two_ne_zero]
      _ ≤ C₀ * (a / 2) ^ (-(m : ℝ) / 2) * (κ₁ * TauCeti.heatKernel (2 * b) z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₀_pos.le) (hcomp_t_2b z)
            (TauCeti.heatKernel_pos ht_pos z).le hM0_nn
      _ = M₀ * TauCeti.heatKernel (2 * b) z := by dsimp [M₀]; ring
  have hker2 : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ m (InformationTheory.isotropicGaussianPDF t) z‖ * ‖z‖ ^ 2 ≤
        M₂ * TauCeti.heatKernel (2 * b) z := fun z ↦ by
    have hiso : (InformationTheory.isotropicGaussianPDF t : EuclideanSpace ℝ (Fin d) → ℝ) =
        TauCeti.heatKernel (t / 2) := funext fun w ↦
      InformationTheory.isotropicGaussianPDF_of_pos ht_pos w
    rw [hiso]
    have hb2 := hbd₂ (t / 2) ht2_pos z
    have hm_le : (m : ℝ) ≤ 2 := by exact_mod_cast hm
    have hpow : (t / 2) ^ ((2 - (m : ℝ)) / 2) ≤
        (b / 2) ^ ((2 - (m : ℝ)) / 2) + (a / 2) ^ ((2 - (m : ℝ)) / 2) := by
      have h1 : (t / 2) ^ ((2 - (m : ℝ)) / 2) ≤ (b / 2) ^ ((2 - (m : ℝ)) / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith [ht.2]) (by linarith)
      linarith [Real.rpow_nonneg (by positivity : 0 ≤ a / 2) ((2 - (m : ℝ)) / 2)]
    have hC2_nn : 0 ≤ C₂ * ((b / 2) ^ ((2 - (m : ℝ)) / 2) + (a / 2) ^ ((2 - (m : ℝ)) / 2)) :=
      mul_nonneg hC₂_pos.le (add_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _))
    calc ‖iteratedFDeriv ℝ m (TauCeti.heatKernel (t / 2)) z‖ * ‖z‖ ^ 2
        ≤ C₂ * (t / 2) ^ ((2 - (m : ℝ)) / 2) * TauCeti.heatKernel (4 * (t / 2)) z := by
          simpa using hb2
      _ = C₂ * (t / 2) ^ ((2 - (m : ℝ)) / 2) * TauCeti.heatKernel (2 * t) z := by
          congr 2; ring
      _ ≤ C₂ * ((b / 2) ^ ((2 - (m : ℝ)) / 2) + (a / 2) ^ ((2 - (m : ℝ)) / 2)) *
            (κ₂ * TauCeti.heatKernel (2 * b) z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₂_pos.le) (hcomp_2t_2b z)
            (TauCeti.heatKernel_pos (by positivity) z).le hC2_nn
      _ = M₂ * TauCeti.heatKernel (2 * b) z := by dsimp [M₂]; ring
  rw [InformationTheory.iteratedFDeriv_gaussianSmoothDensity ν ht_pos m x]
  have hnorm_le : ‖∫ y, iteratedFDeriv ℝ m (InformationTheory.isotropicGaussianPDF t)
      (x - y) ∂ν‖ ≤ ∫ y, ‖iteratedFDeriv ℝ m (InformationTheory.isotropicGaussianPDF t)
        (x - y)‖ ∂ν :=
    norm_integral_le_integral_norm _
  set C_hk : ℝ := (4 * Real.pi * (2 * b)) ^ (-(d : ℝ) / 2)
  have hM0_nn : 0 ≤ M₀ := mul_nonneg (mul_nonneg hC₀_pos.le (Real.rpow_nonneg (by positivity) _))
    (by positivity)
  have hM2_nn : 0 ≤ M₂ := mul_nonneg (mul_nonneg hC₂_pos.le (add_nonneg
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))) (by positivity)
  have hhk_bd : ∀ z : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel (2 * b) z ≤ C_hk := fun z ↦ by
    simpa [C_hk, finrank_euclideanSpace_fin] using
      TauCeti.heatKernel_le (by positivity : 0 < 2 * b) z
  have hint_norm : Integrable (fun y ↦
      ‖iteratedFDeriv ℝ m (InformationTheory.isotropicGaussianPDF t) (x - y)‖) ν := by
    refine ((integrable_const (M₀ * C_hk)).mono' ?_ (ae_of_all _ fun y ↦ ?_))
    · have hc : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
          ‖iteratedFDeriv ℝ m (TauCeti.heatKernel (t / 2)) (x - y)‖) :=
        (TauCeti.contDiff_heatKernel (t / 2) (k := m)).continuous_iteratedFDeriv le_rfl
          |>.norm.comp (continuous_const.sub continuous_id)
      refine hc.aestronglyMeasurable.congr (ae_of_all _ fun y ↦ ?_)
      have hiso : (InformationTheory.isotropicGaussianPDF t : EuclideanSpace ℝ (Fin d) → ℝ) =
          TauCeti.heatKernel (t / 2) := funext fun w ↦
        InformationTheory.isotropicGaussianPDF_of_pos ht_pos w
      rw [hiso]
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (hker0 (x - y)).trans (mul_le_mul_of_nonneg_left (hhk_bd (x - y)) hM0_nn)
  have hint_dom : Integrable (fun y ↦
      (CA + CB * ‖y‖ ^ 2) * TauCeti.heatKernel (2 * b) (x - y)) ν := by
    have hCA_nn : 0 ≤ CA := add_nonneg (mul_nonneg hA hM0_nn) (mul_nonneg (by positivity) hM2_nn)
    have hCB_nn : 0 ≤ CB := mul_nonneg (by positivity) hM0_nn
    refine (((integrable_const CA).add (hν2.const_mul CB)).const_mul C_hk).mono' ?_
      (ae_of_all _ fun y ↦ ?_)
    · exact ((continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).mul
        ((TauCeti.contDiff_heatKernel (2 * b) (k := 0)).continuous.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
    · have hhk_nn : 0 ≤ TauCeti.heatKernel (2 * b) (x - y) :=
        (TauCeti.heatKernel_pos (by positivity) _).le
      have hca_nn : 0 ≤ CA + CB * ‖y‖ ^ 2 := add_nonneg hCA_nn (mul_nonneg hCB_nn (sq_nonneg _))
      rw [Real.norm_of_nonneg (mul_nonneg hca_nn hhk_nn)]
      exact (mul_le_mul_of_nonneg_left (hhk_bd (x - y)) hca_nn).trans_eq (mul_comm _ _)
  have hAB_nn : 0 ≤ A + B * ‖x‖ ^ 2 := by positivity
  calc (A + B * ‖x‖ ^ 2) * ‖∫ y, iteratedFDeriv ℝ m
        (InformationTheory.isotropicGaussianPDF t) (x - y) ∂ν‖
      ≤ (A + B * ‖x‖ ^ 2) * ∫ y, ‖iteratedFDeriv ℝ m
          (InformationTheory.isotropicGaussianPDF t) (x - y)‖ ∂ν :=
        mul_le_mul_of_nonneg_left hnorm_le hAB_nn
    _ = ∫ y, (A + B * ‖x‖ ^ 2) * ‖iteratedFDeriv ℝ m
          (InformationTheory.isotropicGaussianPDF t) (x - y)‖ ∂ν :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ y, (CA + CB * ‖y‖ ^ 2) * TauCeti.heatKernel (2 * b) (x - y) ∂ν := by
        refine integral_mono (hint_norm.const_mul _) hint_dom fun y ↦ ?_
        have hxy : ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
          have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
            simpa [sub_add_cancel] using norm_add_le (x - y) y
          nlinarith [norm_nonneg x, norm_nonneg (x - y), norm_nonneg y,
            sq_nonneg (‖x - y‖ - ‖y‖)]
        have hD_nn : 0 ≤ ‖iteratedFDeriv ℝ m
            (InformationTheory.isotropicGaussianPDF t) (x - y)‖ := norm_nonneg _
        calc (A + B * ‖x‖ ^ 2) * ‖iteratedFDeriv ℝ m
              (InformationTheory.isotropicGaussianPDF t) (x - y)‖
            ≤ (A + B * (2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2)) * ‖iteratedFDeriv ℝ m
                (InformationTheory.isotropicGaussianPDF t) (x - y)‖ :=
              mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hxy hB]) hD_nn
          _ = (A + 2 * B * ‖y‖ ^ 2) * ‖iteratedFDeriv ℝ m
                (InformationTheory.isotropicGaussianPDF t) (x - y)‖ +
              2 * B * (‖iteratedFDeriv ℝ m
                (InformationTheory.isotropicGaussianPDF t) (x - y)‖ * ‖x - y‖ ^ 2) := by ring
          _ ≤ (A + 2 * B * ‖y‖ ^ 2) * (M₀ * TauCeti.heatKernel (2 * b) (x - y)) +
              2 * B * (M₂ * TauCeti.heatKernel (2 * b) (x - y)) :=
              add_le_add (mul_le_mul_of_nonneg_left (hker0 (x - y)) (by positivity))
                (mul_le_mul_of_nonneg_left (hker2 (x - y)) (by positivity))
          _ = (CA + CB * ‖y‖ ^ 2) * TauCeti.heatKernel (2 * b) (x - y) := by
              dsimp [CA, CB]; ring

private lemma integrable_mul_log_gaussianSmoothDensity_of_norm_sq {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x ↦ ‖x‖ ^ 2) ν) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun x ↦ InformationTheory.gaussianSmoothDensity ν τ x *
      Real.log (InformationTheory.gaussianSmoothDensity ν τ x)) volume := by
  let s : ℝ := Real.log (τ + 1) / 2
  have hs : 0 < s := by
    have : 0 < Real.log (τ + 1) := Real.log_pos (by linarith)
    dsimp [s]; linarith
  have hτ_eq : Real.exp (2 * s) - 1 = τ := by
    dsimp [s]
    rw [show 2 * (Real.log (τ + 1) / 2) = Real.log (τ + 1) by ring, Real.exp_log (by linarith)]
    ring
  simpa [hτ_eq] using (klDiv_ouFlow_eq_shannonDiffEntropy ν hν2 hs).2.1

private lemma hasDerivAt_neg_shannonDiffEntropy_gaussianSmoothDensity {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x ↦ ‖x‖ ^ 2) ν) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ -InformationTheory.shannonDiffEntropy
        (InformationTheory.gaussianSmoothDensity ν t))
      (-(1 / 2 : ℝ) * InformationTheory.densityFisherInfo
        (InformationTheory.gaussianSmoothDensity ν τ)) τ := by
  let g := InformationTheory.gaussianSmoothDensity ν
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ g t x * Real.log (g t x)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ (Real.log (g t x) + 1) * ((1 / 2 : ℝ) * Δ (g t) x)
  set a : ℝ := τ / 2
  set b : ℝ := 2 * τ
  have ha : 0 < a := half_pos hτ
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hs_nhds : Icc a b ∈ 𝓝 τ := Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  obtain ⟨A, B, hA, hB, hlog_bd⟩ := exists_log_gaussianSmoothDensity_bound ν ha hab
  obtain ⟨dom₂, hdom₂_int, hdom₂_le⟩ :=
    exists_poly_mul_iteratedFDeriv_gaussianSmoothDensity_dom ν hν2 ha hab 2 le_rfl A B hA hB
  have hF_meas : ∀ᶠ t in 𝓝 τ, AEStronglyMeasurable (F t) volume := by
    filter_upwards [hs_nhds] with t ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    have hc : Continuous (g t) :=
      (InformationTheory.contDiff_gaussianSmoothDensity ν ht_pos (k := 0)).continuous
    exact (hc.mul (hc.log fun x ↦
      (InformationTheory.gaussianSmoothDensity_pos ν ht_pos x).ne')).aestronglyMeasurable
  have hF_int : Integrable (F τ) volume :=
    integrable_mul_log_gaussianSmoothDensity_of_norm_sq ν hν2 hτ
  have hF'_meas : AEStronglyMeasurable (F' τ) volume := by
    have hc0 : Continuous (g τ) :=
      (InformationTheory.contDiff_gaussianSmoothDensity ν hτ (k := 0)).continuous
    have hc2 : ContDiff ℝ 2 (g τ) := InformationTheory.contDiff_gaussianSmoothDensity ν hτ
    have hclap : Continuous (Δ (g τ)) := (hc2.laplacian (m := 0) le_rfl).continuous
    exact (((hc0.log fun x ↦ (InformationTheory.gaussianSmoothDensity_pos ν hτ x).ne').add
      continuous_const).mul (continuous_const.mul hclap)).aestronglyMeasurable
  have hbound_int : Integrable (fun x ↦ (1 / 2 : ℝ) * (d : ℝ) * dom₂ x) volume :=
    hdom₂_int.const_mul _
  have h_bound : ∀ᵐ x ∂volume, ∀ t ∈ Icc a b, ‖F' t x‖ ≤ (1 / 2 : ℝ) * (d : ℝ) * dom₂ x := by
    refine ae_of_all _ fun x t ht ↦ ?_
    have hlap : ‖Δ (g t) x‖ ≤ (d : ℝ) * ‖iteratedFDeriv ℝ 2 (g t) x‖ := by
      have h1 := TauCeti.norm_laplacian_le (g t) x
      rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
        LinearIsometryEquiv.norm_map, finrank_euclideanSpace_fin] at h1
      exact h1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc |Real.log (g t x) + 1| * ((1 / 2 : ℝ) * ‖Δ (g t) x‖)
        ≤ (A + B * ‖x‖ ^ 2) * ((1 / 2 : ℝ) * ((d : ℝ) * ‖iteratedFDeriv ℝ 2 (g t) x‖)) := by
          gcongr; exact hlog_bd ht x
      _ = (1 / 2 : ℝ) * (d : ℝ) * ((A + B * ‖x‖ ^ 2) * ‖iteratedFDeriv ℝ 2 (g t) x‖) := by ring
      _ ≤ (1 / 2 : ℝ) * (d : ℝ) * dom₂ x := by gcongr; exact hdom₂_le ht x
  have h_diff : ∀ᵐ x ∂volume, ∀ t ∈ Icc a b, HasDerivAt (F · x) (F' t x) t := by
    refine ae_of_all _ fun x t ht ↦ ?_
    have ht_pos : 0 < t := ha.trans_le ht.1
    have hg_pos : 0 < g t x := InformationTheory.gaussianSmoothDensity_pos ν ht_pos x
    have hd1 : HasDerivAt (fun s ↦ g s x) ((1 / 2 : ℝ) * Δ (g t) x) t :=
      InformationTheory.hasDerivAt_gaussianSmoothDensity ν ht_pos x
    have hd2 : HasDerivAt (fun s ↦ Real.log (g s x)) ((g t x)⁻¹ * ((1 / 2 : ℝ) * Δ (g t) x)) t := by
      convert hd1.log hg_pos.ne' using 1; ring
    convert hd1.mul hd2 using 1
    dsimp [F']
    field_simp [hg_pos.ne']
  have hderiv_param := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff).2
  have hF_eq_neg_ent : (fun t ↦ -InformationTheory.shannonDiffEntropy (g t)) =
      fun t ↦ ∫ x, F t x := by
    funext t; rw [InformationTheory.shannonDiffEntropy_def, neg_neg]
  rw [hF_eq_neg_ent]
  have hint_eval : ∫ x, F' τ x = -(1 / 2 : ℝ) * InformationTheory.densityFisherInfo (g τ) := by
    let b_onb := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
    have hg_c2 : ContDiff ℝ 2 (g τ) := InformationTheory.contDiff_gaussianSmoothDensity ν hτ
    have hg_pos : ∀ x, 0 < g τ x := InformationTheory.gaussianSmoothDensity_pos ν hτ
    have hg_diff : Differentiable ℝ (g τ) := hg_c2.differentiable (by decide)
    have hfg_diff : Differentiable ℝ (fderiv ℝ (g τ)) :=
      ((contDiff_succ_iff_fderiv (n := 1)).mp hg_c2).2.2.differentiable (by decide)
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.log (g τ x)
    have hu_diff : Differentiable ℝ u := fun x ↦ (hg_diff x).log (hg_pos x).ne'
    let v_i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) →
        EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ fderiv ℝ (g τ) x (b_onb i)
    have hv_diff : ∀ i, Differentiable ℝ (v_i i) := fun i x ↦
      (hfg_diff x).clm_apply (differentiableAt_const _)
    have hv_fderiv : ∀ i x, fderiv ℝ (v_i i) x (b_onb i) =
        fderiv ℝ (fderiv ℝ (g τ)) x (b_onb i) (b_onb i) := fun i x ↦ by
      have hf : HasFDerivAt (v_i i)
          ((ContinuousLinearMap.apply ℝ ℝ (b_onb i)).comp (fderiv ℝ (fderiv ℝ (g τ)) x)) x :=
        (ContinuousLinearMap.apply ℝ ℝ (b_onb i)).hasFDerivAt.comp x (hfg_diff x).hasFDerivAt
      rw [hf.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have hlap_sum : ∀ x, Δ (g τ) x = ∑ i, fderiv ℝ (v_i i) x (b_onb i) := fun x ↦ by
      rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
      refine Finset.sum_congr rfl fun i _ ↦ (hv_fderiv i x).symm
    obtain ⟨dom₁_1, hdom₁_1_int, hdom₁_1_le⟩ :=
      exists_poly_mul_iteratedFDeriv_gaussianSmoothDensity_dom ν hν2 ha hab 1 (by decide) 1 0
        zero_le_one le_rfl
    obtain ⟨dom₁_bd, hdom₁_bd_int, hdom₁_bd_le⟩ :=
      exists_poly_mul_iteratedFDeriv_gaussianSmoothDensity_dom ν hν2 ha hab 1 (by decide) (A + 1) B
        (by linarith) hB
    obtain ⟨dom₂_1, hdom₂_1_int, hdom₂_1_le⟩ :=
      exists_poly_mul_iteratedFDeriv_gaussianSmoothDensity_dom ν hν2 ha hab 2 le_rfl 1 0
        zero_le_one le_rfl
    obtain ⟨dom₂_bd, hdom₂_bd_int, hdom₂_bd_le⟩ :=
      exists_poly_mul_iteratedFDeriv_gaussianSmoothDensity_dom ν hν2 ha hab 2 le_rfl (A + 1) B
        (by linarith) hB
    have hτ_mem : τ ∈ Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hv_norm_le : ∀ i x, ‖v_i i x‖ ≤ ‖iteratedFDeriv ℝ 1 (g τ) x‖ := fun i x ↦ by
      dsimp [v_i]
      calc ‖fderiv ℝ (g τ) x (b_onb i)‖
          ≤ ‖fderiv ℝ (g τ) x‖ * ‖b_onb i‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 1 (g τ) x‖ := by
            rw [b_onb.norm_eq_one, mul_one, norm_iteratedFDeriv_one]
    have hfv_norm_le : ∀ i x, ‖fderiv ℝ (v_i i) x (b_onb i)‖ ≤
        ‖iteratedFDeriv ℝ 2 (g τ) x‖ := fun i x ↦ by
      rw [hv_fderiv]
      calc ‖fderiv ℝ (fderiv ℝ (g τ)) x (b_onb i) (b_onb i)‖
          ≤ ‖fderiv ℝ (fderiv ℝ (g τ)) x (b_onb i)‖ * ‖b_onb i‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ (g τ)) x‖ * ‖b_onb i‖ * ‖b_onb i‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 (g τ) x‖ := by
            rw [b_onb.norm_eq_one, mul_one, mul_one,
              ← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
              LinearIsometryEquiv.norm_map]
    have hu_abs_le : ∀ x, |u x| ≤ (A + 1) + B * ‖x‖ ^ 2 := fun x ↦ by
      have := hlog_bd hτ_mem x
      have htri : |u x| ≤ |u x + 1| + 1 := by
        simpa [add_sub_cancel_right] using abs_sub (u x + 1) 1
      linarith
    have hint_vi : ∀ i, Integrable (v_i i) volume := fun i ↦ by
      refine hdom₁_1_int.mono' (hv_diff i).continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      calc ‖v_i i x‖ ≤ ‖iteratedFDeriv ℝ 1 (g τ) x‖ := hv_norm_le i x
        _ = (1 + 0 * ‖x‖ ^ 2) * ‖iteratedFDeriv ℝ 1 (g τ) x‖ := by ring
        _ ≤ dom₁_1 x := hdom₁_1_le hτ_mem x
    have hffg_cont : Continuous (fderiv ℝ (fderiv ℝ (g τ))) :=
      ((contDiff_succ_iff_fderiv (n := 0)).mp
        ((contDiff_succ_iff_fderiv (n := 1)).mp hg_c2).2.2).2.2.continuous
    have hfv_cont : ∀ i, Continuous (fun x ↦ fderiv ℝ (v_i i) x (b_onb i)) := fun i ↦ by
      simp_rw [hv_fderiv i]
      exact (hffg_cont.clm_apply continuous_const).clm_apply continuous_const
    have hint_fvi : ∀ i, Integrable (fun x ↦ fderiv ℝ (v_i i) x (b_onb i)) volume := fun i ↦ by
      refine hdom₂_1_int.mono' (hfv_cont i).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      calc ‖fderiv ℝ (v_i i) x (b_onb i)‖
          ≤ ‖iteratedFDeriv ℝ 2 (g τ) x‖ := hfv_norm_le i x
        _ = (1 + 0 * ‖x‖ ^ 2) * ‖iteratedFDeriv ℝ 2 (g τ) x‖ := by ring
        _ ≤ dom₂_1 x := hdom₂_1_le hτ_mem x
    have hint_uvi : ∀ i, Integrable (fun x ↦ u x * v_i i x) volume := fun i ↦ by
      refine hdom₁_bd_int.mono'
        ((hu_diff.continuous.mul (hv_diff i).continuous).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |u x| * ‖v_i i x‖
          ≤ ((A + 1) + B * ‖x‖ ^ 2) * ‖iteratedFDeriv ℝ 1 (g τ) x‖ :=
            mul_le_mul (hu_abs_le x) (hv_norm_le i x) (norm_nonneg _) (by positivity)
        _ ≤ dom₁_bd x := hdom₁_bd_le hτ_mem x
    have hint_ufvi : ∀ i, Integrable (fun x ↦ u x * fderiv ℝ (v_i i) x (b_onb i)) volume :=
      fun i ↦ by
      refine hdom₂_bd_int.mono'
        ((hu_diff.continuous.mul (hfv_cont i)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |u x| * ‖fderiv ℝ (v_i i) x (b_onb i)‖
          ≤ ((A + 1) + B * ‖x‖ ^ 2) * ‖iteratedFDeriv ℝ 2 (g τ) x‖ :=
            mul_le_mul (hu_abs_le x) (hfv_norm_le i x) (norm_nonneg _) (by positivity)
        _ ≤ dom₂_bd x := hdom₂_bd_le hτ_mem x
    have hscore2 : Integrable (fun x ↦ g τ x * ‖fderiv ℝ u x‖ ^ 2) volume :=
      InformationTheory.integrable_mul_norm_fderiv_log_pow_gaussianSmoothDensity ν hτ 2
    have hfu_vi_eq : ∀ i x, fderiv ℝ u x (b_onb i) * v_i i x =
        g τ x * (fderiv ℝ u x (b_onb i)) ^ 2 := fun i x ↦ by
      have hfd : fderiv ℝ u x = (g τ x)⁻¹ • fderiv ℝ (g τ) x :=
        ((hg_diff x).hasFDerivAt.log (hg_pos x).ne').fderiv
      have hv_eq : v_i i x = g τ x * fderiv ℝ u x (b_onb i) := by
        have := congrFun (congrArg DFunLike.coe hfd) (b_onb i)
        simp only [smul_apply, smul_eq_mul] at this
        dsimp [v_i]
        rw [this, ← mul_assoc, mul_inv_cancel₀ (hg_pos x).ne', one_mul]
      rw [hv_eq]; ring
    have hu_fderiv_cont : Continuous (fderiv ℝ u) := by
      have heq : fderiv ℝ u = fun x ↦ (g τ x)⁻¹ • fderiv ℝ (g τ) x := funext fun x ↦
        ((hg_diff x).hasFDerivAt.log (hg_pos x).ne').fderiv
      rw [heq]
      exact (hg_diff.continuous.inv₀ fun x ↦ (hg_pos x).ne').smul hfg_diff.continuous
    have hint_fuvi : ∀ i, Integrable (fun x ↦ fderiv ℝ u x (b_onb i) * v_i i x) volume :=
      fun i ↦ by
      refine hscore2.mono'
        (((hu_fderiv_cont.clm_apply continuous_const).mul
          (hv_diff i).continuous).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [hfu_vi_eq, Real.norm_of_nonneg (mul_nonneg (hg_pos x).le (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (hg_pos x).le
      have hle : |fderiv ℝ u x (b_onb i)| ≤ ‖fderiv ℝ u x‖ := by
        simpa [b_onb.norm_eq_one] using ContinuousLinearMap.le_opNorm (fderiv ℝ u x) (b_onb i)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    have hlap_zero_i : ∀ i, ∫ x, fderiv ℝ (v_i i) x (b_onb i) = 0 := fun i ↦ by
      have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (f := fun _ ↦ (1 : ℝ)) (g := v_i i) (v := b_onb i)
        (by simp)
        (by simpa using hint_fvi i)
        (by simpa using hint_vi i)
        (fun x _ ↦ differentiableAt_const _)
        (fun x _ ↦ hv_diff i x)
      simpa using hibp
    have hlap_zero : ∫ x, Δ (g τ) x = 0 := by
      simp_rw [hlap_sum]
      rw [integral_finsetSum _ fun i _ ↦ hint_fvi i]
      simp [hlap_zero_i]
    have hlog_lap_i : ∀ i, ∫ x, u x * fderiv ℝ (v_i i) x (b_onb i) =
        -∫ x, g τ x * (fderiv ℝ u x (b_onb i)) ^ 2 := fun i ↦ by
      have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (f := u) (g := v_i i) (v := b_onb i)
        (hint_fuvi i) (hint_ufvi i) (hint_uvi i)
        (fun x _ ↦ hu_diff x) (fun x _ ↦ hv_diff i x)
      rw [hibp]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x ↦ hfu_vi_eq i x)
    have hsum_sq : ∀ x, ∑ i, g τ x * (fderiv ℝ u x (b_onb i)) ^ 2 =
        g τ x * ‖fderiv ℝ u x‖ ^ 2 := fun x ↦ by
      rw [← Finset.mul_sum]
      congr 1
      have hgrad : fderiv ℝ u x = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (∇ u x) := by
        ext w; simp [gradient]
      have hcoord : ∀ i, (fderiv ℝ u x (b_onb i)) ^ 2 = ‖⟪b_onb i, ∇ u x⟫_ℝ‖ ^ 2 := by
        intro i
        rw [hgrad, InnerProductSpace.toDual_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]
      simp_rw [hcoord, b_onb.sum_sq_norm_inner_right]
      rw [gradient, LinearIsometryEquiv.norm_map]
    have hlog_lap : ∫ x, u x * Δ (g τ) x = -InformationTheory.densityFisherInfo (g τ) := by
      have hsum_eq : (fun x ↦ u x * Δ (g τ) x) =
          fun x ↦ ∑ i, u x * fderiv ℝ (v_i i) x (b_onb i) := by
        funext x; rw [hlap_sum, Finset.mul_sum]
      rw [hsum_eq, integral_finsetSum _ fun i _ ↦ hint_ufvi i]
      simp_rw [hlog_lap_i, Finset.sum_neg_distrib]
      congr 1
      have hint_term : ∀ i,
          Integrable (fun x ↦ g τ x * (fderiv ℝ u x (b_onb i)) ^ 2) volume := fun i ↦ by
        simpa [hfu_vi_eq i] using hint_fuvi i
      rw [← integral_finsetSum _ fun i _ ↦ hint_term i]
      simp_rw [hsum_sq]
      dsimp only [u]
      rw [InformationTheory.densityFisherInfo_def]
    have hint_sum_helper : ∀ (s : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))))
        {f : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) →
          EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ i, Integrable (f i) volume) → Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
          exact ((hf i).add ih).congr (ae_of_all _ fun x ↦ by simp [Finset.sum_insert hi])
    have hint_lap : Integrable (Δ (g τ)) volume := by
      rw [show Δ (g τ) = fun x ↦ ∑ i, fderiv ℝ (v_i i) x (b_onb i) from funext hlap_sum]
      exact hint_sum_helper Finset.univ hint_fvi
    have hint_ulog_lap : Integrable (fun x ↦ u x * Δ (g τ) x) volume := by
      have hsum_eq : (fun x ↦ u x * Δ (g τ) x) =
          fun x ↦ ∑ i, u x * fderiv ℝ (v_i i) x (b_onb i) := by
        funext x; rw [hlap_sum, Finset.mul_sum]
      rw [hsum_eq]
      exact hint_sum_helper Finset.univ hint_ufvi
    have hF'_eq : (fun x ↦ F' τ x) =
        fun x ↦ (1 / 2 : ℝ) * (u x * Δ (g τ) x) + (1 / 2 : ℝ) * Δ (g τ) x := by
      funext x; dsimp [F', u]; ring
    rw [hF'_eq, integral_add (hint_ulog_lap.const_mul _) (hint_lap.const_mul _),
      integral_const_mul, integral_const_mul, hlog_lap, hlap_zero]
    ring
  exact hint_eval ▸ hderiv_param

private lemma integral_fderiv_log_apply_self_gaussianSmoothDensity {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x ↦ ‖x‖ ^ 2) ν) {τ : ℝ} (hτ : 0 < τ) :
    ∫ y : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun z ↦ Real.log (InformationTheory.gaussianSmoothDensity ν τ z)) y y *
        InformationTheory.gaussianSmoothDensity ν τ y = -(d : ℝ) := by
  let g := InformationTheory.gaussianSmoothDensity ν τ
  have hg_c2 : ContDiff ℝ 2 g := InformationTheory.contDiff_gaussianSmoothDensity ν hτ
  have hg_diff : Differentiable ℝ g := hg_c2.differentiable (by decide)
  have hg_pos : ∀ y, 0 < g y := InformationTheory.gaussianSmoothDensity_pos ν hτ
  have hg_prob := InformationTheory.isProbabilityDensity_gaussianSmoothDensity ν hτ
  set a : ℝ := τ / 2
  set b : ℝ := 2 * τ
  have ha : 0 < a := half_pos hτ
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hτ_mem : τ ∈ Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  obtain ⟨dom₀, hdom₀_int, hdom₀_le⟩ :=
    exists_poly_mul_iteratedFDeriv_gaussianSmoothDensity_dom ν hν2 ha hab 0 (by decide) 1 1
      zero_le_one zero_le_one
  obtain ⟨dom₁, hdom₁_int, hdom₁_le⟩ :=
    exists_poly_mul_iteratedFDeriv_gaussianSmoothDensity_dom ν hν2 ha hab 1 (by decide) 1 1
      zero_le_one zero_le_one
  let b_onb := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have hnorm_le_one_add : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ 1 + ‖y‖ ^ 2 := fun y ↦ by
    nlinarith [sq_nonneg (‖y‖ - 1)]
  have hint_fg : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
      Integrable (fun y ↦ ⟪b_onb i, y⟫_ℝ * g y) volume := fun i ↦ by
    refine hdom₀_int.mono'
      (((continuous_const.inner continuous_id).mul hg_diff.continuous).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_pos y).le]
    have hinner : |⟪b_onb i, y⟫_ℝ| ≤ ‖y‖ := by
      have := abs_real_inner_le_norm (b_onb i) y
      rwa [b_onb.norm_eq_one, one_mul] at this
    calc |⟪b_onb i, y⟫_ℝ| * g y ≤ (1 + ‖y‖ ^ 2) * g y :=
          mul_le_mul_of_nonneg_right (hinner.trans (hnorm_le_one_add y)) (hg_pos y).le
      _ = (1 + 1 * ‖y‖ ^ 2) * ‖iteratedFDeriv ℝ 0 g y‖ := by
          rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hg_pos y).le]; ring
      _ ≤ dom₀ y := hdom₀_le hτ_mem y
  have hint_fdg : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
      Integrable (fun y ↦ ⟪b_onb i, y⟫_ℝ * fderiv ℝ g y (b_onb i)) volume := fun i ↦ by
    have hfc : Continuous (fderiv ℝ g) :=
      ((contDiff_succ_iff_fderiv (n := 1)).mp hg_c2).2.2.continuous
    refine hdom₁_int.mono'
      (((continuous_const.inner continuous_id).mul
        (hfc.clm_apply continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hinner : |⟪b_onb i, y⟫_ℝ| ≤ ‖y‖ := by
      have := abs_real_inner_le_norm (b_onb i) y
      rwa [b_onb.norm_eq_one, one_mul] at this
    have hfder : |fderiv ℝ g y (b_onb i)| ≤ ‖iteratedFDeriv ℝ 1 g y‖ := by
      rw [← Real.norm_eq_abs, norm_iteratedFDeriv_one]
      simpa [b_onb.norm_eq_one] using ContinuousLinearMap.le_opNorm (fderiv ℝ g y) (b_onb i)
    calc |⟪b_onb i, y⟫_ℝ| * |fderiv ℝ g y (b_onb i)|
        ≤ (1 + ‖y‖ ^ 2) * ‖iteratedFDeriv ℝ 1 g y‖ :=
          mul_le_mul (hinner.trans (hnorm_le_one_add y)) hfder (abs_nonneg _) (by positivity)
      _ = (1 + 1 * ‖y‖ ^ 2) * ‖iteratedFDeriv ℝ 1 g y‖ := by ring
      _ ≤ dom₁ y := hdom₁_le hτ_mem y
  have hibp_i : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
      ∫ y, ⟪b_onb i, y⟫_ℝ * fderiv ℝ g y (b_onb i) = -1 := fun i ↦ by
    have hfd_inner : ∀ y, fderiv ℝ (fun z ↦ ⟪b_onb i, z⟫_ℝ) y (b_onb i) = 1 := fun y ↦ by
      have hd : HasFDerivAt (fun z ↦ ⟪b_onb i, z⟫_ℝ) (innerSL ℝ (b_onb i)) y :=
        (innerSL ℝ (b_onb i)).hasFDerivAt
      rw [hd.fderiv]
      simp [innerSL_apply_apply, b_onb.norm_eq_one]
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun z ↦ ⟪b_onb i, z⟫_ℝ) (g := g) (v := b_onb i)
      (by simpa [hfd_inner] using hg_prob.integrable)
      (hint_fdg i)
      (hint_fg i)
      (fun y _ ↦ (innerSL ℝ (b_onb i)).differentiableAt)
      (fun y _ ↦ hg_diff y)
    have h1 : (fun y ↦ fderiv ℝ (fun z ↦ ⟪b_onb i, z⟫_ℝ) y (b_onb i) * g y) = g :=
      funext fun y ↦ by rw [hfd_inner, one_mul]
    rw [h1, hg_prob.integral_eq_one] at hibp
    exact hibp
  have hsum_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun z ↦ Real.log (g z)) y y * g y) =
      fun y ↦ ∑ i, ⟪b_onb i, y⟫_ℝ * fderiv ℝ g y (b_onb i) := by
    funext y
    have hlog_fd : fderiv ℝ (fun z ↦ Real.log (g z)) y = (g y)⁻¹ • fderiv ℝ g y :=
      ((hg_diff y).hasFDerivAt.log (hg_pos y).ne').fderiv
    nth_rw 2 [← b_onb.sum_repr' y]
    rw [hlog_fd, smul_apply]
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [(hg_pos y).ne']
  rw [hsum_eq, integral_finsetSum _ fun i _ ↦ hint_fdg i]
  simp [hibp_i]

/-! ### Part 2: Derivative of `KL(P_s^* ν | γ)` and Unconditional Finiteness of `KL(ν | γ)` -/

private lemma withDensity_stdGaussianDensity_mul' {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_meas : Measurable ρ) :
    (stdGaussianMeasure d).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (stdGaussianDensity d x * ρ x)) := by
  rw [stdGaussianMeasure_eq_withDensity d]
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_stdGaussianDensity d).ennreal_ofReal
      (hρ_meas.ennreal_ofReal.indicator hs),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · dsimp only [Pi.mul_apply]
    rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (stdGaussianDensity_nonneg d x)]
    exact (Set.indicator_of_mem hx (fun a ↦ ENNReal.ofReal (stdGaussianDensity d a * ρ a))).symm
  · dsimp only [Pi.mul_apply]
    simp only [hx, not_false_eq_true, Set.indicator_of_notMem, mul_zero]

private lemma hasGradientAt_stdGaussianDensity_log' {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ Real.log (stdGaussianDensity d y)) (-u) u := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -‖y‖ ^ 2 / 2)
      (-innerSL ℝ u) u := by
    have h1 := ((hasFDerivAt_id u).norm_sq).const_mul (-1 / 2 : ℝ)
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ -1 / 2 * ‖id y‖ ^ 2) =
        fun y ↦ -‖y‖ ^ 2 / 2 := funext fun y ↦ by simp only [id_eq]; ring
    rw [hfun] at h1
    refine h1.congr_fderiv ?_
    ext v; simp [innerSL_apply_apply]; ring
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log (stdGaussianDensity d y)) =
      fun y ↦ Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2)) + (-‖y‖ ^ 2 / 2) := by
    funext y
    rw [stdGaussianDensity_def, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have hadd := hnorm.const_add (Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2)))
  refine hadd.congr_fderiv ?_
  ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private lemma hasGradientAt_stdGaussianDensity' {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (stdGaussianDensity d) (-(stdGaussianDensity d u) • u) u := by
  have hlog := hasGradientAt_stdGaussianDensity_log' (d := d) u
  have hexp : HasGradientAt (fun y ↦ Real.exp (Real.log (stdGaussianDensity d y)))
      (Real.exp (Real.log (stdGaussianDensity d u)) • (-u)) u := by
    rw [hasGradientAt_iff_hasFDerivAt] at hlog ⊢
    have h := (Real.hasDerivAt_exp _).comp_hasFDerivAt u hlog
    refine h.congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, smul_neg]
  have heq : (fun y ↦ Real.exp (Real.log (stdGaussianDensity d y))) = stdGaussianDensity d :=
    funext fun y ↦ Real.exp_log (stdGaussianDensity_pos d y)
  rw [heq, Real.exp_log (stdGaussianDensity_pos d u)] at hexp
  simpa [smul_neg, neg_smul] using hexp

private lemma toReal_gaussianRelFisherInfo_ouFlow_eq {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x ↦ ‖x‖ ^ 2) ν) {s : ℝ} (hs : 0 < s) :
    (gaussianRelFisherInfo d (ouFlow d s ν)).toReal =
      Real.exp (2 * s) * InformationTheory.densityFisherInfo
        (InformationTheory.gaussianSmoothDensity ν (Real.exp (2 * s) - 1)) -
        (d : ℝ) - Real.exp (-2 * s) * ((d : ℝ) - ∫ x, ‖x‖ ^ 2 ∂ν) := by
  set γ := stdGaussianMeasure d
  set γd := stdGaussianDensity d
  set σ : ℝ := Real.sqrt (1 - Real.exp (-2 * s))
  set τ : ℝ := Real.exp (2 * s) - 1
  set q := PaperLib.ProbabilityTheory.ouSmoothedPDF ν σ
  set g := InformationTheory.gaussianSmoothDensity ν τ
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (one_sub_exp_neg_two_mul_pos hs)
  have hτ_pos : 0 < τ := exp_two_mul_sub_one_pos hs
  have hq_m2 := hasFiniteSecondMoment_ouSmoothedPDF hν2 hs
  have hq_pos : ∀ u, 0 < q u := PaperLib.ProbabilityTheory.ouSmoothedPDF_pos ν hσ_pos
  have hq_eq_dil : q = InformationTheory.dilateDensity (Real.exp s) g :=
    funext (ouSmoothedPDF_eq_dilateDensity_gaussianSmoothDensity ν hs)
  have hg_c2 : ContDiff ℝ 2 g := InformationTheory.contDiff_gaussianSmoothDensity ν hτ_pos
  have hq_diff : Differentiable ℝ q := by
    have hdil : q = fun u ↦ (Real.exp s) ^ d * g (Real.exp s • u) := funext fun u ↦ by
      rw [hq_eq_dil, InformationTheory.dilateDensity_of_pos (Real.exp_pos s),
        finrank_euclideanSpace_fin]
    rw [hdil]
    intro u
    have hc : DifferentiableAt ℝ g (Real.exp s • u) := (hg_c2.differentiable (by decide)) _
    have hsm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp s • y) u :=
      (differentiableAt_id : DifferentiableAt ℝ id u).const_smul (Real.exp s)
    exact (hc.comp u hsm).const_mul ((Real.exp s) ^ d)
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ q u / γd u
  have hρ_pos : ∀ u, 0 < ρ u := fun u ↦ div_pos (hq_pos u) (stdGaussianDensity_pos d u)
  have hρ_nn : ∀ u, 0 ≤ ρ u := fun u ↦ (hρ_pos u).le
  have hρ_diff : Differentiable ℝ ρ := fun u ↦ by
    have hqu : DifferentiableAt ℝ q u := hq_diff u
    have hγu : DifferentiableAt ℝ γd u := (hasGradientAt_stdGaussianDensity' u).differentiableAt
    change DifferentiableAt ℝ (fun y ↦ q y / γd y) u
    fun_prop (disch := exact (stdGaussianDensity_pos d u).ne')
  have hou_eq : ouFlow d s ν = γ.withDensity (fun u ↦ ENNReal.ofReal (ρ u)) := by
    rw [ouFlow_eq_withDensity_ouSmoothedPDF d hs ν]
    dsimp only [γ]
    rw [withDensity_stdGaussianDensity_mul' hρ_diff.continuous.measurable]
    refine congrArg (volume.withDensity) (funext fun u ↦ ?_)
    dsimp only [ρ, γd]
    rw [mul_div_cancel₀ _ (stdGaussianDensity_pos d u).ne']
  have hlog_ρ_fd : ∀ u, fderiv ℝ (fun y ↦ Real.log (ρ y)) u =
      fderiv ℝ (fun y ↦ Real.log (q y)) u + innerSL ℝ u := fun u ↦ by
    have hq_log : HasFDerivAt (fun y ↦ Real.log (q y)) (fderiv ℝ (fun y ↦ Real.log (q y)) u) u :=
      ((hq_diff u).log (hq_pos u).ne').hasFDerivAt
    have hγ_log : HasFDerivAt (fun y ↦ Real.log (γd y)) (-innerSL ℝ u) u := by
      have hgrad := hasGradientAt_stdGaussianDensity_log' (d := d) u
      rw [hasGradientAt_iff_hasFDerivAt] at hgrad
      refine hgrad.congr_fderiv ?_
      ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    have h_eq : (fun y ↦ Real.log (ρ y)) = fun y ↦ Real.log (q y) - Real.log (γd y) := by
      funext y; dsimp [ρ]; exact Real.log_div (hq_pos y).ne' (stdGaussianDensity_pos d y).ne'
    have hsub := hq_log.sub hγ_log
    change HasFDerivAt (fun y ↦ Real.log (q y) - Real.log (γd y)) _ u at hsub
    rw [h_eq, hsub.fderiv, sub_neg_eq_add]
  have hnorm_sq_expand : ∀ u, ‖fderiv ℝ (fun y ↦ Real.log (ρ y)) u‖ ^ 2 =
      ‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ ^ 2 +
        2 * fderiv ℝ (fun y ↦ Real.log (q y)) u u + ‖u‖ ^ 2 := fun u ↦ by
    rw [hlog_ρ_fd u]
    let v : EuclideanSpace ℝ (Fin d) := ∇ (fun y ↦ Real.log (q y)) u
    have hv : fderiv ℝ (fun y ↦ Real.log (q y)) u =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v := by
      ext w; simp [v, gradient]
    have hdual_u : innerSL ℝ u =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u := by
      ext w; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    have hinner_vu : ⟪v, u⟫_ℝ = fderiv ℝ (fun y ↦ Real.log (q y)) u u := by
      rw [hv, InnerProductSpace.toDual_apply_apply]
    rw [hv, hdual_u, ← map_add, LinearIsometryEquiv.norm_map, norm_add_sq_real,
      ← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) v,
      ← hv, hinner_vu]
  have hfd_log_q : ∀ u, fderiv ℝ (fun y ↦ Real.log (q y)) u =
      Real.exp s • fderiv ℝ (fun z ↦ Real.log (g z)) (Real.exp s • u) := fun u ↦ by
    have hcomp_eq : (fun y ↦ Real.log (q y)) =
        fun y ↦ Real.log ((Real.exp s) ^ d) + Real.log (g (Real.exp s • y)) := by
      funext y
      rw [hq_eq_dil, InformationTheory.dilateDensity_of_pos (Real.exp_pos s),
        finrank_euclideanSpace_fin,
        Real.log_mul (pow_pos (Real.exp_pos s) d).ne'
          (InformationTheory.gaussianSmoothDensity_pos ν hτ_pos _).ne']
    have hg_log_diff : DifferentiableAt ℝ (fun z ↦ Real.log (g z)) (Real.exp s • u) :=
      ((hg_c2.differentiable (by decide)) _).log
        (InformationTheory.gaussianSmoothDensity_pos ν hτ_pos _).ne'
    have hsm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp s • y)
        (Real.exp s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) u :=
      (hasFDerivAt_id u).const_smul (Real.exp s)
    have hd := (hg_log_diff.hasFDerivAt.comp u hsm).const_add (Real.log ((Real.exp s) ^ d))
    have hd' : HasFDerivAt (fun y ↦ Real.log ((Real.exp s) ^ d) + Real.log (g (Real.exp s • y)))
        (Real.exp s • fderiv ℝ (fun z ↦ Real.log (g z)) (Real.exp s • u)) u := by
      refine hd.congr_fderiv ?_
      ext w; simp
    rw [hcomp_eq, hd'.fderiv]
  have hg_score2_int : Integrable (fun y ↦ g y * ‖fderiv ℝ (fun z ↦ Real.log (g z)) y‖ ^ 2)
      volume :=
    InformationTheory.integrable_mul_norm_fderiv_log_pow_gaussianSmoothDensity ν hτ_pos 2
  have hq_score2_int : Integrable (fun u ↦ q u * ‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ ^ 2)
      volume := by
    have hrew : (fun u ↦ q u * ‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ ^ 2) =
        fun u ↦ (Real.exp s) ^ 2 * ((Real.exp s) ^ d *
          (g (Real.exp s • u) * ‖fderiv ℝ (fun z ↦ Real.log (g z)) (Real.exp s • u)‖ ^ 2)) := by
      funext u
      have hfd := hfd_log_q u
      have hq_val : q u = (Real.exp s) ^ d * g (Real.exp s • u) := by
        rw [hq_eq_dil, InformationTheory.dilateDensity_of_pos (Real.exp_pos s),
          finrank_euclideanSpace_fin]
      rw [hq_val, hfd, norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le, mul_pow]
      ring
    rw [hrew]
    have hcomp := hg_score2_int.comp_smul (Real.exp_pos s).ne'
    exact (hcomp.const_mul ((Real.exp s) ^ d)).const_mul ((Real.exp s) ^ 2)
  have hq_cross_eq : (fun u ↦ fderiv ℝ (fun y ↦ Real.log (q y)) u u * q u) =
      fun u ↦ (Real.exp s) ^ d *
        (fderiv ℝ (fun z ↦ Real.log (g z)) (Real.exp s • u) (Real.exp s • u) *
          g (Real.exp s • u)) := by
    funext u
    have hfd := hfd_log_q u
    have hq_val : q u = (Real.exp s) ^ d * g (Real.exp s • u) := by
      rw [hq_eq_dil, InformationTheory.dilateDensity_of_pos (Real.exp_pos s),
        finrank_euclideanSpace_fin]
    rw [hq_val, hfd, smul_apply, smul_eq_mul, map_smul]
    ring
  have hq_cross_int : Integrable (fun u ↦ fderiv ℝ (fun y ↦ Real.log (q y)) u u * q u) volume := by
    have hdom : Integrable (fun u ↦ (1 / 2 : ℝ) *
        (q u * ‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ ^ 2 + ‖u‖ ^ 2 * q u)) volume :=
      (hq_score2_int.add hq_m2.1.integrable_norm_sq_mul).const_mul _
    have hfg_cont : Continuous (fderiv ℝ g) :=
      (contDiff_succ_iff_fderiv (n := 1)).mp hg_c2 |>.2.2.continuous
    have hg_cont : Continuous g := hg_c2.continuous
    have hlogg_cont : Continuous (fun z ↦ fderiv ℝ (fun w ↦ Real.log (g w)) z) := by
      have heq : (fun z ↦ fderiv ℝ (fun w ↦ Real.log (g w)) z) =
          fun z ↦ (g z)⁻¹ • fderiv ℝ g z := funext fun z ↦
        (((hg_c2.differentiable (by decide)) z).hasFDerivAt.log
          (InformationTheory.gaussianSmoothDensity_pos ν hτ_pos z).ne').fderiv
      rw [heq]
      exact (hg_cont.inv₀ fun z ↦
        (InformationTheory.gaussianSmoothDensity_pos ν hτ_pos z).ne').smul hfg_cont
    have hcross_cont : Continuous (fun u ↦ fderiv ℝ (fun y ↦ Real.log (q y)) u u * q u) := by
      have heq : (fun u ↦ fderiv ℝ (fun y ↦ Real.log (q y)) u u * q u) =
          fun u ↦ Real.exp s *
            (fderiv ℝ (fun z ↦ Real.log (g z)) (Real.exp s • u) u * q u) := funext fun u ↦ by
        rw [hfd_log_q u, smul_apply, smul_eq_mul]; ring
      rw [heq]
      have hsmul : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp s • u) :=
        continuous_id.const_smul (Real.exp s)
      have h1 : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
          (fderiv ℝ (fun z ↦ Real.log (g z)) (Real.exp s • u)) u) :=
        (hlogg_cont.comp hsmul).clm_apply continuous_id
      exact continuous_const.mul (h1.mul hq_diff.continuous)
    refine hdom.mono' hcross_cont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_pos u).le]
      have hfd_le : |fderiv ℝ (fun y ↦ Real.log (q y)) u u| ≤
          ‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ * ‖u‖ := by
        simpa [Real.norm_eq_abs] using
          ContinuousLinearMap.le_opNorm (fderiv ℝ (fun y ↦ Real.log (q y)) u) u
      have h2ab : 2 * (‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ * ‖u‖) ≤
          ‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ ^ 2 + ‖u‖ ^ 2 := by
        nlinarith [sq_nonneg (‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ - ‖u‖)]
      nlinarith [mul_le_mul_of_nonneg_right hfd_le (hq_pos u).le,
        mul_le_mul_of_nonneg_left h2ab (hq_pos u).le]
  have hρ_int_eq : (fun u ↦ γd u • (‖fderiv ℝ ρ u‖ ^ 2 / ρ u)) =
      fun u ↦ q u * ‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ ^ 2 +
        2 * (fderiv ℝ (fun y ↦ Real.log (q y)) u u * q u) + ‖u‖ ^ 2 * q u := by
    funext u
    have hmul := InformationTheory.mul_norm_fderiv_log_sq_eq_div (hρ_diff u) (hρ_pos u)
    rw [smul_eq_mul, mul_comm, ← hmul, hnorm_sq_expand u]
    have hq_eq : ρ u * γd u = q u := div_mul_cancel₀ _ (stdGaussianDensity_pos d u).ne'
    calc (ρ u * (‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ ^ 2 +
            2 * fderiv ℝ (fun y ↦ Real.log (q y)) u u + ‖u‖ ^ 2)) * γd u
        = (ρ u * γd u) * (‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ ^ 2 +
            2 * fderiv ℝ (fun y ↦ Real.log (q y)) u u + ‖u‖ ^ 2) := by ring
      _ = q u * ‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ ^ 2 +
            2 * (fderiv ℝ (fun y ↦ Real.log (q y)) u u * q u) + ‖u‖ ^ 2 * q u := by
          rw [hq_eq]; ring
  have hρ_int_γ : Integrable (fun u ↦ ‖fderiv ℝ ρ u‖ ^ 2 / ρ u) γ := by
    rw [integrable_mul_stdGaussianDensity_iff, hρ_int_eq]
    exact (hq_score2_int.add (hq_cross_int.const_mul 2)).add hq_m2.1.integrable_norm_sq_mul
  rw [hou_eq, gaussianRelFisherInfo_withDensity hρ_nn hρ_diff hρ_int_γ,
    ENNReal.toReal_ofReal (integral_nonneg fun u ↦ div_nonneg (sq_nonneg _) (hρ_nn u)),
    stdGaussianMeasure_eq_withDensity d,
    integral_withDensity_eq_integral_toReal_smul₀
      (measurable_stdGaussianDensity d).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _]
  have hrew : (∫ u, (ENNReal.ofReal (γd u)).toReal • (‖fderiv ℝ ρ u‖ ^ 2 / ρ u) ∂volume) =
      ∫ u, (q u * ‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ ^ 2 +
        2 * (fderiv ℝ (fun y ↦ Real.log (q y)) u u * q u) + ‖u‖ ^ 2 * q u) ∂volume := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [γd]
    rw [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg d u),
      show stdGaussianDensity d u • (‖fderiv ℝ ρ u‖ ^ 2 / ρ u) =
        γd u • (‖fderiv ℝ ρ u‖ ^ 2 / ρ u) from rfl, congrFun hρ_int_eq u]
  have hcross_val : ∫ u, fderiv ℝ (fun y ↦ Real.log (q y)) u u * q u ∂volume = -(d : ℝ) := by
    simp_rw [hq_cross_eq]
    rw [integral_const_mul,
      Measure.integral_comp_smul volume
        (fun y ↦ fderiv ℝ (fun z ↦ Real.log (g z)) y y * g y) (Real.exp s),
      finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos (Real.exp_pos s) d)),
      smul_eq_mul, mul_inv_cancel_left₀ (pow_pos (Real.exp_pos s) d).ne']
    exact integral_fderiv_log_apply_self_gaussianSmoothDensity ν hν2 hτ_pos
  have hq_fisher_val : InformationTheory.densityFisherInfo q =
      Real.exp (2 * s) * InformationTheory.densityFisherInfo g := by
    rw [hq_eq_dil, InformationTheory.fisherInfo_dilateDensity (Real.exp_pos s)
      (fun y ↦ (InformationTheory.gaussianSmoothDensity_pos ν hτ_pos y).le)
      (InformationTheory.contDiff_gaussianSmoothDensity ν hτ_pos (k := 0)).continuous,
      show Real.exp s ^ 2 = Real.exp (2 * s) by rw [← Real.exp_nat_mul]; simp]
  have hsum_int : ∫ u, (q u * ‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ ^ 2 +
        2 * (fderiv ℝ (fun y ↦ Real.log (q y)) u u * q u) + ‖u‖ ^ 2 * q u) ∂volume =
      (∫ u, q u * ‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ ^ 2 ∂volume) +
        2 * (∫ u, fderiv ℝ (fun y ↦ Real.log (q y)) u u * q u ∂volume) +
        ∫ u, ‖u‖ ^ 2 * q u ∂volume := by
    have h12 : Integrable (fun u ↦ q u * ‖fderiv ℝ (fun y ↦ Real.log (q y)) u‖ ^ 2 +
        2 * (fderiv ℝ (fun y ↦ Real.log (q y)) u u * q u)) volume :=
      hq_score2_int.add (hq_cross_int.const_mul 2)
    rw [integral_add h12 hq_m2.1.integrable_norm_sq_mul,
      integral_add hq_score2_int (hq_cross_int.const_mul 2), integral_const_mul]
  rw [hrew, hsum_int, ← InformationTheory.densityFisherInfo_def, hq_fisher_val, hcross_val,
    ← InformationTheory.densitySecondMoment_def, hq_m2.2]
  ring

private lemma hasDerivAt_toReal_klDiv_ouFlow {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x ↦ ‖x‖ ^ 2) ν) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ (InformationTheory.klDiv (ouFlow d r ν) (stdGaussianMeasure d)).toReal)
      (-(gaussianRelFisherInfo d (ouFlow d s ν)).toReal) s := by
  let γ := stdGaussianMeasure d
  let g := InformationTheory.gaussianSmoothDensity ν
  let M₂ : ℝ := ∫ x, ‖x‖ ^ 2 ∂ν
  let rhs : ℝ → ℝ := fun r ↦
    -InformationTheory.shannonDiffEntropy (g (Real.exp (2 * r) - 1)) +
      (d : ℝ) * r + ((d : ℝ) / 2) * Real.log (2 * Real.pi) +
      (1 / 2 : ℝ) * (Real.exp (-2 * r) * M₂ + (1 - Real.exp (-2 * r)) * (d : ℝ))
  have heq_on : ∀ᶠ r in 𝓝 s,
      (InformationTheory.klDiv (ouFlow d r ν) γ).toReal = rhs r := by
    filter_upwards [lt_mem_nhds hs] with r hr
    have hkl := (klDiv_ouFlow_eq_shannonDiffEntropy ν hν2 hr).2.2.2
    have hm2 := (hasFiniteSecondMoment_ouSmoothedPDF hν2 hr).2
    rw [hkl, hm2]
  have hτ_deriv : HasDerivAt (fun r ↦ Real.exp (2 * r) - 1) (2 * Real.exp (2 * s)) s := by
    have h1 := ((hasDerivAt_id s).const_mul 2).exp.sub_const 1
    simpa [mul_comm] using h1
  have hent_deriv : HasDerivAt
      (fun r ↦ -InformationTheory.shannonDiffEntropy (g (Real.exp (2 * r) - 1)))
      (-(1 / 2 : ℝ) * InformationTheory.densityFisherInfo (g (Real.exp (2 * s) - 1)) *
        (2 * Real.exp (2 * s))) s := by
    let ψ : ℝ → ℝ := fun t ↦ -InformationTheory.shannonDiffEntropy (g t)
    have hψ : HasDerivAt ψ
        (-(1 / 2 : ℝ) * InformationTheory.densityFisherInfo (g (Real.exp (2 * s) - 1)))
        (Real.exp (2 * s) - 1) :=
      hasDerivAt_neg_shannonDiffEntropy_gaussianSmoothDensity ν hν2 (exp_two_mul_sub_one_pos hs)
    have hcomp := hψ.comp s hτ_deriv
    exact hcomp
  have hm2_deriv : HasDerivAt
      (fun r ↦ (1 / 2 : ℝ) * (Real.exp (-2 * r) * M₂ + (1 - Real.exp (-2 * r)) * (d : ℝ)))
      (Real.exp (-2 * s) * ((d : ℝ) - M₂)) s := by
    have he := ((hasDerivAt_id' s).const_mul (-2 : ℝ)).exp
    have h1 := ((he.mul_const M₂).add
      (((hasDerivAt_const s (1 : ℝ)).sub he).mul_const (d : ℝ))).const_mul (1 / 2 : ℝ)
    convert h1 using 1
    ring
  have htot := ((hent_deriv.add ((hasDerivAt_id s).const_mul (d : ℝ))).add_const
    (((d : ℝ) / 2) * Real.log (2 * Real.pi))).add hm2_deriv
  have hderiv_eq : -(1 / 2 : ℝ) * InformationTheory.densityFisherInfo (g (Real.exp (2 * s) - 1)) *
      (2 * Real.exp (2 * s)) + (d : ℝ) * 1 + Real.exp (-2 * s) * ((d : ℝ) - M₂) =
      -(gaussianRelFisherInfo d (ouFlow d s ν)).toReal := by
    rw [toReal_gaussianRelFisherInfo_ouFlow_eq ν hν2 hs]
    ring
  exact (htot.congr_deriv hderiv_eq).congr_of_eventuallyEq heq_on

private lemma tendsto_integral_bcf_ouFlow {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (nhds 0))
    (f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    Tendsto (fun n ↦ ∫ x, f x ∂(ouFlow d (ε n) ν)) atTop (nhds (∫ x, f x ∂ν)) := by
  let γ := stdGaussianMeasure d
  let T : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) :=
    fun n p ↦ Real.exp (-ε n) • p.1 + Real.sqrt (1 - Real.exp (-2 * ε n)) • p.2
  have hT_cont : ∀ n, Continuous (T n) := fun n ↦ by dsimp [T]; fun_prop
  have h_rew : ∀ n, ∫ x, f x ∂(ouFlow d (ε n) ν) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f (T n p) ∂(ν.prod γ) := by
    intro n
    rw [ouFlow_def]
    exact integral_map (hT_cont n).measurable.aemeasurable f.continuous.aestronglyMeasurable
  have h_lim : ∫ x, f x ∂ν =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f p.1 ∂(ν.prod γ) := by
    have hfp1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f p.1)
        (ν.prod γ) :=
      (f.integrable ν).comp_fst (ν := γ)
    rw [integral_prod_symm _ hfp1]
    simp
  simp_rw [h_rew, h_lim]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.comp (hT_cont n)).aestronglyMeasurable)
    (integrable_const ‖f‖)
    (fun n ↦ ae_of_all _ fun p ↦ f.norm_coe_le_norm (T n p))
    (ae_of_all _ fun p ↦ ?_)
  have hT_tend : Tendsto (fun n ↦ T n p) atTop (nhds p.1) := by
    have ha : Tendsto (fun n ↦ Real.exp (-ε n)) atTop (nhds (Real.exp (-0))) :=
      Real.continuous_exp.continuousAt.tendsto.comp hε.neg
    have hb : Tendsto (fun n ↦ Real.sqrt (1 - Real.exp (-2 * ε n))) atTop
        (nhds (Real.sqrt (1 - Real.exp (-2 * 0)))) :=
      (((continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sqrt).continuousAt
        |>.tendsto).comp hε
    simp only [neg_zero, Real.exp_zero, mul_zero, sub_self, Real.sqrt_zero] at ha hb
    simpa [T] using (ha.smul_const p.1).add (hb.smul_const p.2)
  exact f.continuous.continuousAt.tendsto.comp hT_tend

/-! ### Part 3: Unconditional Finiteness of `klDiv` and De Bruijn Identity -/

/-- If `nu` is a probability measure with `gaussianRelFisherInfo d nu ≠ ⊤`, then
`klDiv nu (stdGaussianMeasure d) ≠ ⊤`. -/
theorem klDiv_ne_top_of_gaussianRelFisherInfo_ne_top {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hI : gaussianRelFisherInfo d ν ≠ ⊤) :
    InformationTheory.klDiv ν (stdGaussianMeasure d) ≠ ⊤ := by
  have hν2 : Integrable (fun x ↦ ‖x‖ ^ 2) ν :=
    (integrable_norm_sq_of_gaussianRelFisherInfo_ne_top hI).1
  let γ := stdGaussianMeasure d
  set B : ℝ := (InformationTheory.klDiv (ouFlow d 1 ν) γ).toReal +
    ∫ r in (0 : ℝ)..1, (gaussianRelFisherInfo d (ouFlow d r ν)).toReal
  have hB_nn : 0 ≤ B := add_nonneg ENNReal.toReal_nonneg
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ ENNReal.toReal_nonneg)
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_le1 : ∀ n, ε n ≤ 1 := fun n ↦ by
    dsimp [ε]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hkl_bd : ∀ n, InformationTheory.klDiv (ouFlow d (ε n) ν) γ ≤ ENNReal.ofReal B := by
    intro n
    have hεn := hε_pos n
    have hle1 := hε_le1 n
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ (InformationTheory.klDiv (ouFlow d r ν) γ).toReal)
      (f' := fun r ↦ -(gaussianRelFisherInfo d (ouFlow d r ν)).toReal)
      (fun r hr ↦ by
        rw [Set.uIcc_of_le hle1] at hr
        exact hasDerivAt_toReal_klDiv_ouFlow ν hν2 (hεn.trans_le hr.1))
      ((intervalIntegrable_gaussianRelFisherInfo_ouFlow ν hI hεn.le zero_le_one).neg)
    have hsub_le : ∫ r in ε n..1, (gaussianRelFisherInfo d (ouFlow d r ν)).toReal ≤
        ∫ r in (0 : ℝ)..1, (gaussianRelFisherInfo d (ouFlow d r ν)).toReal := by
      have hsub := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_gaussianRelFisherInfo_ouFlow ν hI le_rfl hεn.le)
        (intervalIntegrable_gaussianRelFisherInfo_ouFlow ν hI hεn.le zero_le_one)
      have h0_nn : 0 ≤ ∫ r in (0 : ℝ)..ε n, (gaussianRelFisherInfo d (ouFlow d r ν)).toReal :=
        intervalIntegral.integral_nonneg hεn.le fun _ _ ↦ ENNReal.toReal_nonneg
      linarith
    have htoReal_le : (InformationTheory.klDiv (ouFlow d (ε n) ν) γ).toReal ≤ B := by
      rw [intervalIntegral.integral_neg] at hftc
      linarith
    have hne : InformationTheory.klDiv (ouFlow d (ε n) ν) γ ≠ ⊤ :=
      (klDiv_ouFlow_eq_shannonDiffEntropy ν hν2 hεn).2.2.1
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal htoReal_le
  have hε_tend : Tendsto ε atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (nhds 0))
  have hkl_ν : InformationTheory.klDiv ν γ ≤ ENNReal.ofReal B :=
    PaperLib.InformationTheory.klDiv_le_of_tendsto_integral_bcf
      (fun n ↦ ouFlow d (ε n) ν) ν γ hB_nn
      (fun f ↦ tendsto_integral_bcf_ouFlow ν hε_tend f) hkl_bd
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_ν

/-- **De Bruijn entropy production identity along the Ornstein–Uhlenbeck flow**
(`arXiv:2312.01368`, Section 2, `main.tex` line 162): unconditionally for every probability
measure `nu` with `gaussianRelFisherInfo d nu ≠ ⊤` and every `t ≥ 0`,
`(klDiv nu γ).toReal = (klDiv (ouFlow d t nu) γ).toReal + ∫ s in 0..t, I(ouFlow d s nu | γ)`. -/
theorem deBruijn_ouFlow {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hI : gaussianRelFisherInfo d ν ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    (InformationTheory.klDiv ν (stdGaussianMeasure d)).toReal =
      (InformationTheory.klDiv (ouFlow d t ν) (stdGaussianMeasure d)).toReal +
        ∫ s in (0 : ℝ)..t, (gaussianRelFisherInfo d (ouFlow d s ν)).toReal := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [ouFlow_zero]
  have hν2 : Integrable (fun x ↦ ‖x‖ ^ 2) ν :=
    (integrable_norm_sq_of_gaussianRelFisherInfo_ne_top hI).1
  let γ := stdGaussianMeasure d
  have hkl_ν_ne : InformationTheory.klDiv ν γ ≠ ⊤ :=
    klDiv_ne_top_of_gaussianRelFisherInfo_ne_top hI
  let L : ℝ := (InformationTheory.klDiv (ouFlow d t ν) γ).toReal +
    ∫ s in (0 : ℝ)..t, (gaussianRelFisherInfo d (ouFlow d s ν)).toReal
  let ε : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 2)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_lt : ∀ n, ε n < t := fun n ↦ by
    dsimp [ε]; exact div_lt_self ht_pos (by linarith)
  have hu_eq : ∀ n, (InformationTheory.klDiv (ouFlow d (ε n) ν) γ).toReal =
      (InformationTheory.klDiv (ouFlow d t ν) γ).toReal +
        ∫ s in ε n..t, (gaussianRelFisherInfo d (ouFlow d s ν)).toReal := fun n ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ (InformationTheory.klDiv (ouFlow d r ν) γ).toReal)
      (f' := fun r ↦ -(gaussianRelFisherInfo d (ouFlow d r ν)).toReal)
      (fun r hr ↦ by
        rw [Set.uIcc_of_le (hε_lt n).le] at hr
        exact hasDerivAt_toReal_klDiv_ouFlow ν hν2 ((hε_pos n).trans_le hr.1))
      ((intervalIntegrable_gaussianRelFisherInfo_ouFlow ν hI (hε_pos n).le ht_pos.le).neg)
    rw [intervalIntegral.integral_neg] at hftc
    linarith
  have hε_tend : Tendsto ε atTop (nhds 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 := h0.comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      push_cast; ring_nf
    simpa [ε, div_eq_mul_inv] using hdiv.const_mul t
  have hu_le_L : ∀ n, (InformationTheory.klDiv (ouFlow d (ε n) ν) γ).toReal ≤ L := fun n ↦ by
    rw [hu_eq n]
    have hsub := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_gaussianRelFisherInfo_ouFlow ν hI le_rfl (hε_pos n).le)
      (intervalIntegrable_gaussianRelFisherInfo_ouFlow ν hI (hε_pos n).le ht_pos.le)
    have h0_nn : 0 ≤ ∫ r in (0 : ℝ)..ε n, (gaussianRelFisherInfo d (ouFlow d r ν)).toReal :=
      intervalIntegral.integral_nonneg (hε_pos n).le fun _ _ ↦ ENNReal.toReal_nonneg
    dsimp [L]; linarith
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg.trans (hu_le_L 0)
  have hkl_le_L : (InformationTheory.klDiv ν γ).toReal ≤ L := by
    have hbd : ∀ n, InformationTheory.klDiv (ouFlow d (ε n) ν) γ ≤ ENNReal.ofReal L := fun n ↦ by
      have hne : InformationTheory.klDiv (ouFlow d (ε n) ν) γ ≠ ⊤ :=
        (klDiv_ouFlow_eq_shannonDiffEntropy ν hν2 (hε_pos n)).2.2.1
      rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal (hu_le_L n)
    have hlsc := PaperLib.InformationTheory.klDiv_le_of_tendsto_integral_bcf
      (fun n ↦ ouFlow d (ε n) ν) ν γ hL_nn
      (fun f ↦ tendsto_integral_bcf_ouFlow ν hε_tend f) hbd
    exact ENNReal.toReal_le_of_le_ofReal hL_nn hlsc
  have hL_le_kl : L ≤ (InformationTheory.klDiv ν γ).toReal := by
    have h_int_tend : Tendsto
        (fun n ↦ ∫ s in ε n..t, (gaussianRelFisherInfo d (ouFlow d s ν)).toReal)
        atTop (nhds (∫ s in (0 : ℝ)..t, (gaussianRelFisherInfo d (ouFlow d s ν)).toReal)) := by
      have hprim : ContinuousOn
          (fun x ↦ ∫ s in (0 : ℝ)..x, (gaussianRelFisherInfo d (ouFlow d s ν)).toReal)
          (Icc 0 t) :=
        Set.uIcc_of_le ht_pos.le ▸ intervalIntegral.continuousOn_primitive_interval'
          (intervalIntegrable_gaussianRelFisherInfo_ouFlow ν hI le_rfl ht_pos.le)
          (Set.left_mem_uIcc)
      have h0_tend : Tendsto
          (fun n ↦ ∫ s in (0 : ℝ)..ε n, (gaussianRelFisherInfo d (ouFlow d s ν)).toReal)
          atTop (nhds 0) := by
        have hcont0 := (hprim.continuousWithinAt ⟨le_rfl, ht_pos.le⟩).tendsto
        have hev : ∀ n, ε n ∈ Icc 0 t := fun n ↦ ⟨(hε_pos n).le, (hε_lt n).le⟩
        have htend0 : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..ε n,
            (gaussianRelFisherInfo d (ouFlow d s ν)).toReal) atTop
            (nhds (∫ s in (0 : ℝ)..0, (gaussianRelFisherInfo d (ouFlow d s ν)).toReal)) :=
          hcont0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_tend
            (Eventually.of_forall hev))
        simpa using htend0
      have hsub_eq : ∀ n, ∫ s in ε n..t, (gaussianRelFisherInfo d (ouFlow d s ν)).toReal =
          (∫ s in (0 : ℝ)..t, (gaussianRelFisherInfo d (ouFlow d s ν)).toReal) -
            ∫ s in (0 : ℝ)..ε n, (gaussianRelFisherInfo d (ouFlow d s ν)).toReal := fun n ↦ by
        have h := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_gaussianRelFisherInfo_ouFlow ν hI le_rfl (hε_pos n).le)
          (intervalIntegrable_gaussianRelFisherInfo_ouFlow ν hI (hε_pos n).le ht_pos.le)
        linarith
      simp_rw [hsub_eq]
      simpa using tendsto_const_nhds.sub h0_tend
    have hu_tend : Tendsto (fun n ↦ (InformationTheory.klDiv (ouFlow d (ε n) ν) γ).toReal)
        atTop (nhds L) := by
      simp_rw [hu_eq]
      exact tendsto_const_nhds.add h_int_tend
    have hu_le_kl : ∀ n, (InformationTheory.klDiv (ouFlow d (ε n) ν) γ).toReal ≤
        (InformationTheory.klDiv ν γ).toReal := fun n ↦
      ENNReal.toReal_mono hkl_ν_ne (klDiv_ouFlow_le_klDiv ν (hε_pos n).le)
    exact le_of_tendsto hu_tend (Eventually.of_forall hu_le_kl)
  exact le_antisymm hkl_le_L hL_le_kl

end Papers.arxiv_2312_01368
