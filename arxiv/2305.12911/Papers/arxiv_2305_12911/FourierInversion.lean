module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anani Kwassi, "Analytical approximations in
   short times of exact operational solutions to reaction diffusion problems on bounded
   intervals", arXiv:2305.12911, https://arxiv.org/abs/2305.12911. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.DiffusionKernels
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_12911.FourierKernelTerms
public import Papers.arxiv_2305_12911.FourierTransform

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Fourier Inversion of the Homogeneous FIT Pieces

Formalization under standard Lean axioms of the Gaussian Fourier inversion of the three
frequency-domain pieces `F₁`, `F₂`, and `F₃` into the single-layer, double-layer, and
initial-condition integrals, together with an explicit `L¹(ℝ)` criterion for vanishing boundary
traces.

## Main declarations

* `Papers.arxiv_2305_12911.unitaryFourierInv_fitHomogPiece1`: integrability and Fourier inversion
  of `F₁(λ, t)` into `fitSingleLayerTerm`.
* `Papers.arxiv_2305_12911.tendsto_gaussianDampedInv_fitHomogPiece2`,
  `Papers.arxiv_2305_12911.unitaryFourierInv_fitHomogPiece2`: Gaussian-damped and `L¹` Fourier
  inversion of `F₂(λ, t)` into `fitDoubleLayerTerm`.
* `Papers.arxiv_2305_12911.unitaryFourierInv_fitHomogPiece3`: integrability and Fourier inversion
  of `F₃(λ, t)` into `fitInitialTerm`.
* `Papers.arxiv_2305_12911.tendsto_gaussianDampedInv_fitHomogSolution`,
  `Papers.arxiv_2305_12911.re_unitaryFourierInv_fitHomogSolution_eq_homogIntegralRep`:
  combined Gaussian-damped and `L¹` inversion of `fitHomogSolution` into `homogIntegralRep`.

## Source correspondence

* Compiled `template.tex`, Section 3 (`\label{sec:3}`, eqs. 14--17),
  `arXiv:2305.12911`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Filter MeasureTheory Set Topology
open scoped FourierTransform Interval

private lemma integrable_unitaryFourierInv_integrand {g : ℝ → ℂ} (hg : Integrable g) (x : ℝ) :
    Integrable (fun lam : ℝ ↦ Complex.exp (Complex.I * lam * x) * g lam) := by
  refine hg.norm.mono'
    ((by fun_prop : Continuous fun lam : ℝ ↦
      Complex.exp (Complex.I * lam * x)).aestronglyMeasurable.mul hg.1) ?_
  filter_upwards with lam
  rw [norm_mul, Complex.norm_exp,
    show (Complex.I * (lam : ℂ) * (x : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]

private lemma cexp_three_mul (w₁ w₂ w₃ : ℂ) :
    Complex.exp w₁ * Complex.exp w₂ * Complex.exp w₃ =
      Complex.exp (w₁ + w₂ + w₃) := by
  rw [← Complex.exp_add, ← Complex.exp_add]

private lemma cexp_four_mul (w₁ w₂ w₃ w₄ : ℂ) :
    Complex.exp w₁ * Complex.exp w₂ * Complex.exp w₃ * Complex.exp w₄ =
      Complex.exp (w₁ + w₂ + w₃ + w₄) := by
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]

private lemma exp_neg_mul_sub_le (b : ℝ) {t eta : ℝ} (h0 : 0 ≤ eta) (ht : eta ≤ t) :
    Real.exp (-b * (t - eta)) ≤ Real.exp (|b| * t) := by
  refine Real.exp_le_exp.mpr ?_
  calc -b * (t - eta) ≤ |-b * (t - eta)| := le_abs_self _
    _ = |b| * (t - eta) := by rw [abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht)]
    _ ≤ |b| * t := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg b)

private lemma exp_neg_sq_mul_sub_le_one (a lam : ℝ) {t eta : ℝ} (ht : eta ≤ t) :
    Real.exp (-a ^ 2 * (t - eta) * lam ^ 2) ≤ 1 := by
  have hsub : 0 ≤ t - eta := sub_nonneg.mpr ht
  rw [show -a ^ 2 * (t - eta) * lam ^ 2 = -(a ^ 2 * (t - eta) * lam ^ 2) by ring]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private lemma singleLayer_fubini_piece {a b t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 t)) (z x : ℝ) :
    let piece : ℝ → ℂ := fun lam ↦
      ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ eta in (0 : ℝ)..t,
          (g eta : ℂ) * Complex.exp (-Complex.I * lam * z) *
            Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))
    Integrable piece ∧
      PaleyWiener.unitaryFourierInv piece x =
        ((∫ eta in (0 : ℝ)..t,
          g (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (z - x) eta : ℝ) : ℂ) := by
  intro piece
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  let H : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (Complex.I * p.1 * x) * (g p.2 : ℂ) * Complex.exp (-Complex.I * p.1 * z) *
      Complex.exp (-((b + a ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * (t - p.2))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hH_meas : AEStronglyMeasurable H (volume.prod μ) := by
    have hg_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (g p.2 : ℂ)) (volume.prod μ) :=
      ((Complex.continuous_ofReal.comp_continuousOn hg).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h12 : Continuous (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * p.1 * x) * Complex.exp (-Complex.I * p.1 * z) *
          Complex.exp (-((b + a ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * (t - p.2))) := by fun_prop
    refine (h12.aestronglyMeasurable.mul hg_meas).congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only [H, Pi.mul_apply]
    ring
  have h_norm : ∀ p : ℝ × ℝ, p.2 ∈ Set.Ioo 0 t →
      ‖H p‖ = |g p.2| * Real.exp (-b * (t - p.2)) * Real.exp (-a ^ 2 * (t - p.2) * p.1 ^ 2) := by
    intro p hp
    dsimp only [H]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp,
      Complex.norm_real, Real.norm_eq_abs]
    have hre1 : (Complex.I * (p.1 : ℂ) * (x : ℂ)).re = 0 := by simp
    have hre2 : (-Complex.I * (p.1 : ℂ) * (z : ℂ)).re = 0 := by simp
    have hre3 : (-((b + a ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * ((t : ℂ) - (p.2 : ℂ))).re =
        -b * (t - p.2) + -a ^ 2 * (t - p.2) * p.1 ^ 2 := by
      simp only [← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      ring
    rw [hre1, hre2, hre3]
    simp only [Real.exp_zero, one_mul, mul_one, Real.exp_add]
    ring
  have hH_prod : Integrable H (volume.prod μ) := by
    rw [integrable_prod_iff' hH_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc, Ioo_ae_eq_Ioc] with eta heta hIoo
      have heta_ioo : eta ∈ Set.Ioo 0 t := hIoo.mpr heta
      have hsub_pos : 0 < a ^ 2 * (t - eta) := mul_pos (sq_pos_of_pos ha) (sub_pos.mpr heta_ioo.2)
      have hgauss_eta : Integrable (fun lam : ℝ ↦
          (|g eta| * Real.exp (-b * (t - eta))) *
            Real.exp (-(a ^ 2 * (t - eta)) * lam ^ 2)) := by
        simpa only [neg_mul] using
          (integrable_exp_neg_mul_sq hsub_pos).const_mul (|g eta| * Real.exp (-b * (t - eta)))
      refine hgauss_eta.mono'
        (by dsimp only [H]; fun_prop : Continuous fun lam : ℝ ↦ H (lam, eta)).aestronglyMeasurable
        (Eventually.of_forall fun lam ↦ ?_)
      rw [h_norm (lam, eta) heta_ioo]
      dsimp only
      rw [show -a ^ 2 * (t - eta) * lam ^ 2 = -(a ^ 2 * (t - eta)) * lam ^ 2 by ring]
    · have hrpow : IntegrableOn (fun eta : ℝ ↦ (t - eta) ^ (-1 / 2 : ℝ)) (Set.Ioc 0 t) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
        simpa only [sub_self, sub_zero] using
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
            (r := -1 / 2) (by norm_num)).comp_sub_left t).symm
      have hM_nonneg : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, ht.le⟩)
      let C : ℝ := M * Real.exp (|b| * t) * (Real.sqrt Real.pi / a)
      have h_eq_of_mem : ∀ eta ∈ Set.Ioo 0 t, (∫ lam : ℝ, ‖H (lam, eta)‖) =
          |g eta| * Real.exp (-b * (t - eta)) * Real.sqrt (Real.pi / (a ^ 2 * (t - eta))) := by
        intro eta heta_ioo
        have h_fn : (fun lam : ℝ ↦ ‖H (lam, eta)‖) = fun lam : ℝ ↦
            (|g eta| * Real.exp (-b * (t - eta))) *
              Real.exp (-(a ^ 2 * (t - eta)) * lam ^ 2) := by
          ext lam
          rw [h_norm (lam, eta) heta_ioo]
          dsimp only
          rw [show -a ^ 2 * (t - eta) * lam ^ 2 = -(a ^ 2 * (t - eta)) * lam ^ 2 by ring]
        rw [h_fn, integral_const_mul, integral_gaussian (a ^ 2 * (t - eta))]
      have h_cont_rhs : ContinuousOn
          (fun eta : ℝ ↦
            |g eta| * Real.exp (-b * (t - eta)) * Real.sqrt (Real.pi / (a ^ 2 * (t - eta))))
          (Set.Ioo 0 t) := by
        have hg_abs : ContinuousOn (fun eta : ℝ ↦ |g eta|) (Set.Ioo 0 t) :=
          (hg.mono Set.Ioo_subset_Icc_self).abs
        have hexp_c : ContinuousOn (fun eta : ℝ ↦ Real.exp (-b * (t - eta))) (Set.Ioo 0 t) := by
          fun_prop
        have hsqrt_c : ContinuousOn
            (fun eta : ℝ ↦ Real.sqrt (Real.pi / (a ^ 2 * (t - eta)))) (Set.Ioo 0 t) := by
          refine ContinuousOn.sqrt ?_
          refine continuousOn_const.div (by fun_prop) fun eta heta ↦ ?_
          exact (mul_pos (sq_pos_of_pos ha) (sub_pos.mpr heta.2)).ne'
        exact (hg_abs.mul hexp_c).mul hsqrt_c
      have h_meas_int : AEStronglyMeasurable (fun eta : ℝ ↦ ∫ lam : ℝ, ‖H (lam, eta)‖) μ := by
        have hμ_eq : μ = volume.restrict (Set.Ioo 0 t) :=
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
        rw [hμ_eq]
        refine (h_cont_rhs.aestronglyMeasurable measurableSet_Ioo).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with eta heta_ioo
        exact (h_eq_of_mem eta heta_ioo).symm
      refine (hrpow.const_mul C).mono' h_meas_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, Ioo_ae_eq_Ioc] with eta heta hIoo
      have heta_ioo : eta ∈ Set.Ioo 0 t := hIoo.mpr heta
      have hsub_pos : 0 < t - eta := sub_pos.mpr heta_ioo.2
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        h_eq_of_mem eta heta_ioo]
      have hg_le : |g eta| ≤ M := hM eta (Set.Ioo_subset_Icc_self heta_ioo)
      have hexp_le := exp_neg_mul_sub_le b heta_ioo.1.le heta_ioo.2.le
      have hsqrt_eq : Real.sqrt (Real.pi / (a ^ 2 * (t - eta))) =
          (Real.sqrt Real.pi / a) * (t - eta) ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (sq_nonneg a) (t - eta),
          Real.sqrt_sq ha.le, Real.sqrt_eq_rpow (t - eta),
          show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hsub_pos.le]
        ring
      rw [hsqrt_eq]
      calc |g eta| * Real.exp (-b * (t - eta)) *
            ((Real.sqrt Real.pi / a) * (t - eta) ^ (-1 / 2 : ℝ))
          ≤ M * Real.exp (|b| * t) * ((Real.sqrt Real.pi / a) * (t - eta) ^ (-1 / 2 : ℝ)) := by
            gcongr
        _ = C * (t - eta) ^ (-1 / 2 : ℝ) := by dsimp [C]; ring
  have hpiece_eq : ∀ lam : ℝ, piece lam =
      ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (-Complex.I * lam * x) *
        ∫ eta : ℝ, H (lam, eta) ∂μ := by
    intro lam
    dsimp only [piece, H, μ]
    rw [intervalIntegral.integral_of_le ht.le, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun eta _ ↦ ?_
    have hexp_cancel : Complex.exp (-Complex.I * (lam : ℂ) * (x : ℂ)) *
        Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (lam : ℂ) * (x : ℂ) +
        Complex.I * (lam : ℂ) * (x : ℂ) = 0 by ring, Complex.exp_zero]
    calc ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ((g eta : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (z : ℂ)) *
            Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * ((t : ℂ) - (eta : ℂ))))
        = ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (lam : ℂ) * (x : ℂ)) *
              Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ))) *
            ((g eta : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (z : ℂ)) *
              Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * ((t : ℂ) - (eta : ℂ)))) := by
            rw [hexp_cancel, mul_one]
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have hint_inner : Integrable (fun lam : ℝ ↦ ∫ eta : ℝ, H (lam, eta) ∂μ) :=
      hH_prod.integral_prod_left
    have h_bdd : Integrable (fun lam : ℝ ↦
        Complex.exp (-Complex.I * lam * x) * ∫ eta : ℝ, H (lam, eta) ∂μ) := by
      refine hint_inner.norm.mono'
        ((by fun_prop : Continuous fun lam : ℝ ↦
          Complex.exp (-Complex.I * lam * x)).aestronglyMeasurable.mul hint_inner.1) ?_
      filter_upwards with lam
      rw [norm_mul, Complex.norm_exp,
        show (-Complex.I * (lam : ℂ) * (x : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
    have h_mul := h_bdd.const_mul ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
    refine h_mul.congr (Eventually.of_forall fun lam ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [hpiece_eq lam]
    ring
  · rw [PaleyWiener.unitaryFourierInv_def]
    have h_integrand : (fun lam : ℝ ↦ Complex.exp (Complex.I * lam * x) * piece lam) =
        fun lam : ℝ ↦
          ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ∫ eta : ℝ, H (lam, eta) ∂μ := by
      ext lam
      rw [hpiece_eq lam]
      have hexp_cancel : Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) *
          Complex.exp (-Complex.I * (lam : ℂ) * (x : ℂ)) = 1 := by
        rw [← Complex.exp_add, show Complex.I * (lam : ℂ) * (x : ℂ) +
          -Complex.I * (lam : ℂ) * (x : ℂ) = 0 by ring, Complex.exp_zero]
      calc Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) *
            (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (lam : ℂ) * (x : ℂ)) * ∫ eta : ℝ, H (lam, eta) ∂μ)
          = ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) *
                Complex.exp (-Complex.I * (lam : ℂ) * (x : ℂ))) *
              ∫ eta : ℝ, H (lam, eta) ∂μ := by ring
        _ = _ := by rw [hexp_cancel, mul_one]
    rw [h_integrand, integral_const_mul, integral_integral_swap hH_prod]
    have h_inner_eval : ∀ eta ∈ Set.Ioo 0 t,
        ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ∫ lam : ℝ, H (lam, eta)) =
          ((g eta * LaplaceTransform.heatSingleLayerKernel a b (z - x) (t - eta) : ℝ) : ℂ) := by
      intro eta heta
      have hsub_pos : 0 < t - eta := sub_pos.mpr heta.2
      have hα : 0 < a ^ 2 * (t - eta) := mul_pos (sq_pos_of_pos ha) hsub_pos
      have h_pull : (∫ lam : ℝ, H (lam, eta)) =
          (g eta : ℂ) * Complex.exp (-((b * (t - eta) : ℝ) : ℂ)) *
            ∫ lam : ℝ,
              Complex.exp (-Complex.I * lam * (z - x) - (a ^ 2 * (t - eta)) * lam ^ 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
        dsimp only [H]
        calc Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) * (g eta : ℂ) *
              Complex.exp (-Complex.I * (lam : ℂ) * (z : ℂ)) *
              Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * ((t : ℂ) - (eta : ℂ)))
            = (g eta : ℂ) * (Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) *
                Complex.exp (-Complex.I * (lam : ℂ) * (z : ℂ)) *
                Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * ((t : ℂ) - (eta : ℂ)))) := by
                ring
          _ = (g eta : ℂ) * Complex.exp (-((b * (t - eta) : ℝ) : ℂ) +
                (-Complex.I * (lam : ℂ) * ((z : ℂ) - (x : ℂ)) -
                  ((a ^ 2 * (t - eta) : ℝ) : ℂ) * (lam : ℂ) ^ 2)) := by
                rw [cexp_three_mul]
                congr 2
                push_cast
                ring
          _ = _ := by
                rw [Complex.exp_add]
                push_cast
                ring
      have hgauss := LaplaceTransform.integral_cexp_neg_I_mul_sub_sq hα (z - x)
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow] at hgauss
      rw [h_pull, hgauss, LaplaceTransform.heatSingleLayerKernel_def]
      push_cast
      have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have ha_ne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      have hsub_ne : (Real.sqrt (t - eta) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hsub_pos).ne'
      have hsq2pi : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) =
          2 * ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.two_pi_pos.le,
          ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
        push_cast
        rfl
      have hsqrt_div : (Real.sqrt (Real.pi / (a ^ 2 * (t - eta))) : ℂ) =
          (Real.sqrt Real.pi : ℂ) / ((a : ℂ) * (Real.sqrt (t - eta) : ℂ)) := by
        rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (sq_nonneg a) (t - eta),
          Real.sqrt_sq ha.le]
        push_cast
        rfl
      have hsqrt_pit : (Real.sqrt (Real.pi * (t - eta)) : ℂ) =
          (Real.sqrt Real.pi : ℂ) * (Real.sqrt (t - eta) : ℂ) := by
        rw [Real.sqrt_mul Real.pi_pos.le]
        push_cast
        rfl
      have hexp_eq : Complex.exp (-((b : ℂ) * ((t : ℂ) - (eta : ℂ)))) *
          Complex.exp (-((z : ℂ) - (x : ℂ)) ^ 2 / (4 * ((a : ℂ) ^ 2 * ((t : ℂ) - (eta : ℂ))))) =
          Complex.exp (-((b : ℂ) * ((t : ℂ) - (eta : ℂ))) -
            ((z : ℂ) - (x : ℂ)) ^ 2 / (4 * (a : ℂ) ^ 2 * ((t : ℂ) - (eta : ℂ)))) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [hsqrt_div, hsqrt_pit]
      calc ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
            (((a : ℂ) ^ 2 / (Real.sqrt (2 * Real.pi) : ℂ)) *
              ((g eta : ℂ) * Complex.exp (-((b : ℂ) * ((t : ℂ) - (eta : ℂ)))) *
                (((Real.sqrt Real.pi : ℂ) / ((a : ℂ) * (Real.sqrt (t - eta) : ℂ))) *
                  Complex.exp (-((z : ℂ) - (x : ℂ)) ^ 2 /
                    (4 * ((a : ℂ) ^ 2 * ((t : ℂ) - (eta : ℂ))))))))
          = ((a : ℂ) ^ 2 / ((Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ))) *
              ((Real.sqrt Real.pi : ℂ) / ((a : ℂ) * (Real.sqrt (t - eta) : ℂ))) *
              (g eta : ℂ) * (Complex.exp (-((b : ℂ) * ((t : ℂ) - (eta : ℂ)))) *
                Complex.exp (-((z : ℂ) - (x : ℂ)) ^ 2 /
                  (4 * ((a : ℂ) ^ 2 * ((t : ℂ) - (eta : ℂ)))))) := by ring
        _ = ((a : ℂ) / (2 * ((Real.sqrt Real.pi : ℂ) * (Real.sqrt (t - eta) : ℂ)))) *
              (g eta : ℂ) * Complex.exp (-((b : ℂ) * ((t : ℂ) - (eta : ℂ))) -
                ((z : ℂ) - (x : ℂ)) ^ 2 / (4 * (a : ℂ) ^ 2 * ((t : ℂ) - (eta : ℂ)))) := by
              rw [hsq2pi, hexp_eq]
              congr 2
              field_simp [hpi_ne, ha_ne, hsub_ne]
        _ = _ := by simp only [neg_mul]; ring
    have h_swap_mul : ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∫ eta : ℝ, (∫ lam : ℝ, H (lam, eta)) ∂μ) =
        ∫ eta in (0 : ℝ)..t,
          ((g eta * LaplaceTransform.heatSingleLayerKernel a b (z - x) (t - eta) : ℝ) : ℂ) := by
      dsimp only [μ]
      rw [← integral_const_mul, ← integral_const_mul, ← intervalIntegral.integral_of_le ht.le]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Ioo_ae_eq_Ioc] with eta hIoo heta
      rw [Set.uIoc_of_le ht.le] at heta
      exact h_inner_eval eta (hIoo.mpr heta)
    rw [h_swap_mul, intervalIntegral.integral_ofReal]
    congr 1
    simpa only [sub_zero, sub_self, sub_sub_cancel] using
      (intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
        (fun s ↦ g s * LaplaceTransform.heatSingleLayerKernel a b (z - x) (t - s)) t).symm

/-- Integrability and Fourier inversion of the first frequency-domain piece `F₁(λ, t)` into
the single-layer integral `fitSingleLayerTerm`. -/
theorem unitaryFourierInv_fitHomogPiece1 {a b l₁ l₂ t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {ux_l1 ux_l2 : ℝ → ℝ}
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 t)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 t))
    (x : ℝ) :
    Integrable (fun lam : ℝ ↦ fitHomogPiece1 a b l₁ l₂ ux_l1 ux_l2 lam t) ∧
      PaleyWiener.unitaryFourierInv
        (fun lam : ℝ ↦ fitHomogPiece1 a b l₁ l₂ ux_l1 ux_l2 lam t) x =
        (fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t : ℂ) := by
  obtain ⟨hint2, hinv2⟩ := singleLayer_fubini_piece (a := a) (b := b) ha ht hux2 l₂ x
  obtain ⟨hint1, hinv1⟩ := singleLayer_fubini_piece (a := a) (b := b) ha ht hux1 l₁ x
  have hpiece_eq : (fun lam : ℝ ↦ fitHomogPiece1 a b l₁ l₂ ux_l1 ux_l2 lam t) =
      (fun lam : ℝ ↦ ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ eta in (0 : ℝ)..t,
          (ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) *
            Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))) -
      (fun lam : ℝ ↦ ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ eta in (0 : ℝ)..t,
          (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁) *
            Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))) := by
    ext lam
    dsimp only [Pi.sub_apply]
    rw [fitHomogPiece1_def]
    let hexp : ℝ → ℂ := fun eta ↦ Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))
    have hexp_cont : Continuous hexp := by fun_prop
    have hi2 : IntervalIntegrable
        (fun eta : ℝ ↦ (ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) * hexp eta)
        volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.le]
      exact (((Complex.continuous_ofReal.comp_continuousOn hux2).mul continuousOn_const).mul
        hexp_cont.continuousOn).integrableOn_Icc
    have hi1 : IntervalIntegrable
        (fun eta : ℝ ↦ (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁) * hexp eta)
        volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.le]
      exact (((Complex.continuous_ofReal.comp_continuousOn hux1).mul continuousOn_const).mul
        hexp_cont.continuousOn).integrableOn_Icc
    have hsub : (∫ eta in (0 : ℝ)..t,
        ((ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
          (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) * hexp eta) =
        (∫ eta in (0 : ℝ)..t,
          (ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) * hexp eta) -
        (∫ eta in (0 : ℝ)..t,
          (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁) * hexp eta) := by
      rw [← intervalIntegral.integral_sub hi2 hi1]
      refine intervalIntegral.integral_congr fun eta _ ↦ ?_
      ring
    change ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        (∫ eta in (0 : ℝ)..t,
          ((ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
            (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) * hexp eta) =
      ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        (∫ eta in (0 : ℝ)..t,
          (ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) * hexp eta) -
      ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        (∫ eta in (0 : ℝ)..t,
          (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁) * hexp eta)
    rw [hsub, mul_sub]
  refine ⟨hpiece_eq ▸ hint2.sub hint1, ?_⟩
  rw [hpiece_eq]
  have hlin_inv : PaleyWiener.unitaryFourierInv
      ((fun lam : ℝ ↦ ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ eta in (0 : ℝ)..t,
          (ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) *
            Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))) -
      (fun lam : ℝ ↦ ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ eta in (0 : ℝ)..t,
          (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁) *
            Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta)))) x =
      PaleyWiener.unitaryFourierInv
        (fun lam : ℝ ↦ ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∫ eta in (0 : ℝ)..t,
            (ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) *
              Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))) x -
      PaleyWiener.unitaryFourierInv
        (fun lam : ℝ ↦ ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∫ eta in (0 : ℝ)..t,
            (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁) *
              Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))) x := by
    simp only [PaleyWiener.unitaryFourierInv_def, Pi.sub_apply]
    let f₂ : ℝ → ℂ := fun lam ↦ Complex.exp (Complex.I * lam * x) *
      (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ eta in (0 : ℝ)..t,
          (ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) *
            Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta)))
    let f₁ : ℝ → ℂ := fun lam ↦ Complex.exp (Complex.I * lam * x) *
      (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ eta in (0 : ℝ)..t,
          (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁) *
            Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta)))
    have hmul_sub : (fun lam : ℝ ↦ Complex.exp (Complex.I * lam * x) *
        ((((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∫ eta in (0 : ℝ)..t,
            (ux_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) *
              Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))) -
        (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∫ eta in (0 : ℝ)..t,
            (ux_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁) *
              Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))))) =
        fun lam : ℝ ↦ f₂ lam - f₁ lam := by
      ext lam
      dsimp only [f₂, f₁]
      ring
    rw [hmul_sub, integral_sub (integrable_unitaryFourierInv_integrand hint2 x)
      (integrable_unitaryFourierInv_integrand hint1 x), mul_sub]
  rw [hlin_inv, hinv2, hinv1, ← Complex.ofReal_sub]
  congr 1
  have hs2 := intervalIntegrable_mul_heatSingleLayerKernel (a := a) (b := b) (c := l₂ - x)
    ha ht.le hux2
  have hs1 := intervalIntegrable_mul_heatSingleLayerKernel (a := a) (b := b) (c := x - l₁)
    ha ht.le hux1
  rw [fitSingleLayerTerm_def, intervalIntegral.integral_sub hs2 hs1]
  congr 1
  refine intervalIntegral.integral_congr fun eta _ ↦ ?_
  rw [LaplaceTransform.heatSingleLayerKernel_def, LaplaceTransform.heatSingleLayerKernel_def,
    show (l₁ - x) ^ 2 = (x - l₁) ^ 2 by ring]

/-- Integrability and Fourier inversion of the third frequency-domain piece `F₃(λ, t)` into
the initial-condition integral `fitInitialTerm`. -/
theorem unitaryFourierInv_fitHomogPiece3 {a b l₁ l₂ t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : l₁ ≤ l₂)
    {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume l₁ l₂) (x : ℝ) :
    Integrable (fun lam : ℝ ↦ fitHomogPiece3 a b l₁ l₂ φ lam t) ∧
      PaleyWiener.unitaryFourierInv (fun lam : ℝ ↦ fitHomogPiece3 a b l₁ l₂ φ lam t) x =
        (fitInitialTerm a b l₁ l₂ φ x t : ℂ) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc l₁ l₂)
  let H : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (Complex.I * p.1 * x) * Complex.exp (-((b + a ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * t) *
      (Complex.exp (-Complex.I * p.1 * p.2) * (φ p.2 : ℂ))
  have hH_meas : AEStronglyMeasurable H (volume.prod μ) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * p.1 * x) * Complex.exp (-((b + a ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * t) *
          Complex.exp (-Complex.I * p.1 * p.2)) := by fun_prop
    have hφC : IntervalIntegrable (fun xi : ℝ ↦ (φ xi : ℂ)) volume l₁ l₂ :=
      ⟨hφ.1.ofReal, hφ.2.ofReal⟩
    have hφ_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (φ p.2 : ℂ)) (volume.prod μ) :=
      hφC.1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    refine (hcont.aestronglyMeasurable.mul hφ_meas).congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only [H, Pi.mul_apply]
    ring
  have hH_prod : Integrable H (volume.prod μ) := by
    have hlam_int : Integrable
        (fun lam : ℝ ↦ Real.exp (-b * t) * Real.exp (-a ^ 2 * t * lam ^ 2)) := by
      simpa only [neg_mul] using
        (integrable_exp_neg_mul_sq (mul_pos (sq_pos_of_pos ha) ht)).const_mul (Real.exp (-b * t))
    have hxi_int : Integrable (fun xi : ℝ ↦ |φ xi|) μ :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mp hφ).norm
    refine (hlam_int.mul_prod hxi_int).mono' hH_meas (Eventually.of_forall fun p ↦ ?_)
    dsimp only [H]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp,
      Complex.norm_real, Real.norm_eq_abs]
    have hre1 : (Complex.I * (p.1 : ℂ) * (x : ℂ)).re = 0 := by simp
    have hre2 : (-((b + a ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * (t : ℂ)).re =
        -b * t + -a ^ 2 * t * p.1 ^ 2 := by
      simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    have hre3 : (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)).re = 0 := by simp
    rw [hre1, hre2, hre3]
    simp only [Real.exp_zero, one_mul, Real.exp_add]
    exact le_of_eq (by ring)
  have hpiece_eq : ∀ lam : ℝ, fitHomogPiece3 a b l₁ l₂ φ lam t =
      ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * Complex.exp (-Complex.I * lam * x) *
        ∫ xi : ℝ, H (lam, xi) ∂μ := by
    intro lam
    dsimp only [H, μ]
    rw [fitHomogPiece3_def, spatialFIT_def, intervalIntegral.integral_of_le hl, mul_assoc,
      ← integral_mul_const, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun xi _ ↦ ?_
    have hexp_cancel : Complex.exp (-Complex.I * (lam : ℂ) * (x : ℂ)) *
        Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (lam : ℂ) * (x : ℂ) +
        Complex.I * (lam : ℂ) * (x : ℂ) = 0 by ring, Complex.exp_zero]
    calc ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          (Complex.exp (-Complex.I * (lam : ℂ) * (xi : ℂ)) * (φ xi : ℂ) *
            Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t : ℂ)))
        = ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
            (Complex.exp (-Complex.I * (lam : ℂ) * (x : ℂ)) *
              Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ))) *
            (Complex.exp (-Complex.I * (lam : ℂ) * (xi : ℂ)) * (φ xi : ℂ)) *
            Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t : ℂ)) := by
            rw [hexp_cancel, mul_one]
            ring
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have hint_inner : Integrable (fun lam : ℝ ↦ ∫ xi : ℝ, H (lam, xi) ∂μ) :=
      hH_prod.integral_prod_left
    have h_bdd : Integrable (fun lam : ℝ ↦
        Complex.exp (-Complex.I * lam * x) * ∫ xi : ℝ, H (lam, xi) ∂μ) := by
      refine hint_inner.norm.mono'
        ((by fun_prop : Continuous fun lam : ℝ ↦
          Complex.exp (-Complex.I * lam * x)).aestronglyMeasurable.mul hint_inner.1) ?_
      filter_upwards with lam
      rw [norm_mul, Complex.norm_exp,
        show (-Complex.I * (lam : ℂ) * (x : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
    refine (h_bdd.const_mul ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹).congr
      (Eventually.of_forall fun lam ↦ ?_)
    dsimp only
    rw [hpiece_eq lam]
    ring
  · rw [PaleyWiener.unitaryFourierInv_def]
    have h_integrand : (fun lam : ℝ ↦
        Complex.exp (Complex.I * lam * x) * fitHomogPiece3 a b l₁ l₂ φ lam t) =
        fun lam : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ xi : ℝ, H (lam, xi) ∂μ := by
      ext lam
      rw [hpiece_eq lam]
      have hexp_cancel : Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) *
          Complex.exp (-Complex.I * (lam : ℂ) * (x : ℂ)) = 1 := by
        rw [← Complex.exp_add, show Complex.I * (lam : ℂ) * (x : ℂ) +
          -Complex.I * (lam : ℂ) * (x : ℂ) = 0 by ring, Complex.exp_zero]
      calc Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) *
            (((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
              Complex.exp (-Complex.I * (lam : ℂ) * (x : ℂ)) * ∫ xi : ℝ, H (lam, xi) ∂μ)
          = ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
              (Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) *
                Complex.exp (-Complex.I * (lam : ℂ) * (x : ℂ))) *
              ∫ xi : ℝ, H (lam, xi) ∂μ := by ring
        _ = _ := by rw [hexp_cancel, mul_one]
    rw [h_integrand, integral_const_mul, integral_integral_swap hH_prod]
    have h_inner_eval : ∀ xi : ℝ,
        ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          (((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ lam : ℝ, H (lam, xi)) =
          (((Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
            (φ xi * Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t))) : ℝ) : ℂ) := by
      intro xi
      have hα : 0 < a ^ 2 * t := mul_pos (sq_pos_of_pos ha) ht
      have h_pull : (∫ lam : ℝ, H (lam, xi)) =
          (φ xi : ℂ) * Complex.exp (-((b * t : ℝ) : ℂ)) *
            ∫ lam : ℝ, Complex.exp (-Complex.I * lam * (xi - x) - (a ^ 2 * t) * lam ^ 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
        dsimp only [H]
        calc Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) *
              Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
              (Complex.exp (-Complex.I * (lam : ℂ) * (xi : ℂ)) * (φ xi : ℂ))
            = (φ xi : ℂ) * (Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) *
                Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
                Complex.exp (-Complex.I * (lam : ℂ) * (xi : ℂ))) := by ring
          _ = (φ xi : ℂ) * Complex.exp (-((b * t : ℝ) : ℂ) +
                (-Complex.I * (lam : ℂ) * ((xi : ℂ) - (x : ℂ)) -
                  ((a ^ 2 * t : ℝ) : ℂ) * (lam : ℂ) ^ 2)) := by
                rw [cexp_three_mul]; congr 2; push_cast; ring
          _ = _ := by rw [Complex.exp_add]; push_cast; ring
      have hgauss := LaplaceTransform.integral_cexp_neg_I_mul_sub_sq hα (xi - x)
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow] at hgauss
      rw [h_pull, hgauss]
      push_cast
      have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have ha_ne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      have ht_ne : (Real.sqrt t : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
      have hsq2pi : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) =
          2 * ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.two_pi_pos.le,
          ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
        push_cast; rfl
      have hsqrt_div : (Real.sqrt (Real.pi / (a ^ 2 * t)) : ℂ) =
          (Real.sqrt Real.pi : ℂ) / ((a : ℂ) * (Real.sqrt t : ℂ)) := by
        rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (sq_nonneg a) t, Real.sqrt_sq ha.le]
        push_cast; rfl
      have hsqrt_pit : (Real.sqrt (Real.pi * t) : ℂ) =
          (Real.sqrt Real.pi : ℂ) * (Real.sqrt t : ℂ) := by
        rw [Real.sqrt_mul Real.pi_pos.le]; push_cast; rfl
      rw [hsqrt_div, hsqrt_pit]
      calc ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
            (((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
              ((φ xi : ℂ) * Complex.exp (-((b : ℂ) * (t : ℂ))) *
                (((Real.sqrt Real.pi : ℂ) / ((a : ℂ) * (Real.sqrt t : ℂ))) *
                  Complex.exp (-((xi : ℂ) - (x : ℂ)) ^ 2 / (4 * ((a : ℂ) ^ 2 * (t : ℂ)))))))
          = (1 / ((Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ))) *
              ((Real.sqrt Real.pi : ℂ) / ((a : ℂ) * (Real.sqrt t : ℂ))) *
              Complex.exp (-((b : ℂ) * (t : ℂ))) *
              ((φ xi : ℂ) *
                Complex.exp (-((xi : ℂ) - (x : ℂ)) ^ 2 / (4 * (a : ℂ) ^ 2 * (t : ℂ)))) := by
              ring_nf
        _ = (Complex.exp (-(b : ℂ) * (t : ℂ)) /
              (2 * (a : ℂ) * ((Real.sqrt Real.pi : ℂ) * (Real.sqrt t : ℂ)))) *
              ((φ xi : ℂ) *
                Complex.exp (-((xi : ℂ) - (x : ℂ)) ^ 2 / (4 * (a : ℂ) ^ 2 * (t : ℂ)))) := by
              rw [hsq2pi]
              congr 1
              field_simp [hpi_ne, ha_ne, ht_ne]
    dsimp only [μ]
    rw [← integral_const_mul, ← integral_const_mul, ← intervalIntegral.integral_of_le hl]
    have hcongr_xi : (∫ xi in l₁..l₂,
        ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          (((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ lam : ℝ, H (lam, xi))) =
        ∫ xi in l₁..l₂,
          (((Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
            (φ xi * Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t))) : ℝ) : ℂ) :=
      intervalIntegral.integral_congr fun xi _ ↦ h_inner_eval xi
    rw [hcongr_xi, intervalIntegral.integral_ofReal, fitInitialTerm_def,
      ← intervalIntegral.integral_const_mul]

/-- Bound `|lam| * exp(-ε lam²)` by a pure Gaussian with rate `ε / 2`. -/
theorem abs_mul_exp_neg_mul_sq_le {ε : ℝ} (hε : 0 < ε) (lam : ℝ) :
    |lam| * Real.exp (-ε * lam ^ 2) ≤
      (2 * Real.sqrt (ε / 2))⁻¹ * Real.exp (-(ε / 2) * lam ^ 2) := by
  let r : ℝ := Real.sqrt (ε / 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (half_pos hε)
  have hsq_nonneg : 0 ≤ (r * |lam| - 1) ^ 2 := sq_nonneg _
  have hr2 : r ^ 2 = ε / 2 := Real.sq_sqrt (half_pos hε).le
  have hlin : 2 * r * |lam| ≤ (ε / 2) * lam ^ 2 + 1 := by
    nlinarith [sq_abs lam]
  have hexp : 2 * r * |lam| ≤ Real.exp ((ε / 2) * lam ^ 2) :=
    hlin.trans (Real.add_one_le_exp _)
  have hlam_le : |lam| ≤ (2 * r)⁻¹ * Real.exp ((ε / 2) * lam ^ 2) := by
    rw [← div_eq_inv_mul, le_div_iff₀' (by positivity)]
    exact hexp
  calc |lam| * Real.exp (-ε * lam ^ 2)
      ≤ ((2 * r)⁻¹ * Real.exp ((ε / 2) * lam ^ 2)) * Real.exp (-ε * lam ^ 2) :=
        mul_le_mul_of_nonneg_right hlam_le (Real.exp_pos _).le
    _ = (2 * r)⁻¹ * (Real.exp ((ε / 2) * lam ^ 2) * Real.exp (-ε * lam ^ 2)) := by ring
    _ = (2 * r)⁻¹ * Real.exp (-(ε / 2) * lam ^ 2) := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma doubleLayer_gaussianDamped_piece {a b t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 t)) (z x : ℝ) (hzx : z ≠ x) :
    let piece : ℝ → ℂ := fun lam ↦
      ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ eta in (0 : ℝ)..t,
          Complex.I * lam * (g eta : ℂ) * Complex.exp (-Complex.I * lam * z) *
            Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))
    Filter.Tendsto
      (fun ε : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        ∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) * piece lam)
      (𝓝[>] 0)
      (𝓝 ((∫ eta in (0 : ℝ)..t,
        g (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (z - x) eta : ℝ) : ℂ)) := by
  intro piece
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM_nonneg : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, ht.le⟩)
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have h_eval_eps : ∀ ε : ℝ, 0 < ε →
      ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        ∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) * piece lam =
        ((Real.exp (b * (ε / a ^ 2)) *
          ∫ eta in Set.Ioc 0 t,
            g eta * LaplaceTransform.heatDoubleLayerKernel a b (z - x) (t + ε / a ^ 2 - eta) :
          ℝ) : ℂ) := by
    intro ε hε
    let δ : ℝ := ε / a ^ 2
    have hδ : 0 < δ := div_pos hε (sq_pos_of_pos ha)
    let H : ℝ × ℝ → ℂ := fun p ↦
      Complex.exp (-ε * p.1 ^ 2) * Complex.exp (Complex.I * p.1 * x) * Complex.I * p.1 *
        (g p.2 : ℂ) * Complex.exp (-Complex.I * p.1 * z) *
        Complex.exp (-((b + a ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * (t - p.2))
    have hH_meas : AEStronglyMeasurable H (volume.prod μ) := by
      have hg_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (g p.2 : ℂ)) (volume.prod μ) :=
        ((Complex.continuous_ofReal.comp_continuousOn hg).mono
          Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
          |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have h12 : Continuous (fun p : ℝ × ℝ ↦
          Complex.exp (-ε * p.1 ^ 2) * Complex.exp (Complex.I * p.1 * x) * Complex.I * p.1 *
            Complex.exp (-Complex.I * p.1 * z) *
            Complex.exp (-((b + a ^ 2 * p.1 ^ 2 : ℝ) : ℂ) * (t - p.2))) := by fun_prop
      refine (h12.aestronglyMeasurable.mul hg_meas).congr (Eventually.of_forall fun p ↦ ?_)
      dsimp only [H, Pi.mul_apply]
      ring
    have hH_prod : Integrable H (volume.prod μ) := by
      let Cε : ℝ := M * Real.exp (|b| * t) * (2 * Real.sqrt (ε / 2))⁻¹
      have hlam_int : Integrable (fun lam : ℝ ↦ Cε * Real.exp (-(ε / 2) * lam ^ 2)) := by
        simpa only [neg_mul] using (integrable_exp_neg_mul_sq (half_pos hε)).const_mul Cε
      have heta_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      refine (hlam_int.mul_prod heta_int).mono' hH_meas ?_
      have hp2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μ), p.2 ∈ Set.Ioc 0 t :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hp2] with p heta
      rcases p with ⟨lam, eta⟩
      dsimp only at heta ⊢
      have hsub_nonneg : 0 ≤ t - eta := sub_nonneg.mpr heta.2
      have h_norm : ‖H (lam, eta)‖ =
          (Real.exp (-ε * lam ^ 2) * |lam|) *
            (|g eta| * Real.exp (-b * (t - eta)) * Real.exp (-a ^ 2 * (t - eta) * lam ^ 2)) := by
        dsimp only [H]
        simp only [norm_mul, Complex.norm_exp, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs]
        have hre1 : (-(ε : ℂ) * (lam : ℂ) ^ 2).re = -ε * lam ^ 2 := by
          simp [← Complex.ofReal_pow]
        have hre2 : (Complex.I * (lam : ℂ) * (x : ℂ)).re = 0 := by simp
        have hre3 : (-Complex.I * (lam : ℂ) * (z : ℂ)).re = 0 := by simp
        have hre4 : (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * ((t : ℂ) - (eta : ℂ))).re =
            -b * (t - eta) + -a ^ 2 * (t - eta) * lam ^ 2 := by
          simp only [← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
            Complex.ofReal_re]
          ring
        rw [hre1, hre2, hre3, hre4]
        simp only [Real.exp_zero, mul_one, Real.exp_add]
        ring
      rw [h_norm]
      have h1 : Real.exp (-ε * lam ^ 2) * |lam| ≤
          (2 * Real.sqrt (ε / 2))⁻¹ * Real.exp (-(ε / 2) * lam ^ 2) := by
        rw [mul_comm]
        exact abs_mul_exp_neg_mul_sq_le hε lam
      have h2 : |g eta| ≤ M := hM eta (Set.Ioc_subset_Icc_self heta)
      have h3 := exp_neg_mul_sub_le b heta.1.le heta.2
      have h4 := exp_neg_sq_mul_sub_le_one a lam heta.2
      calc (Real.exp (-ε * lam ^ 2) * |lam|) *
            (|g eta| * Real.exp (-b * (t - eta)) * Real.exp (-a ^ 2 * (t - eta) * lam ^ 2))
          ≤ ((2 * Real.sqrt (ε / 2))⁻¹ * Real.exp (-(ε / 2) * lam ^ 2)) *
              (M * Real.exp (|b| * t) * 1) := by
            refine mul_le_mul h1 (mul_le_mul (mul_le_mul h2 h3 (Real.exp_pos _).le hM_nonneg)
              h4 (Real.exp_pos _).le (by positivity)) (by positivity) (by positivity)
        _ = Cε * Real.exp (-(ε / 2) * lam ^ 2) * 1 := by dsimp [Cε]; ring
    have h_pull_lam : (∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
        piece lam) = ((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ lam : ℝ, (∫ eta : ℝ, H (lam, eta) ∂μ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
      dsimp only [piece, H, μ]
      rw [intervalIntegral.integral_of_le ht.le, ← integral_const_mul, ← integral_const_mul,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun eta _ ↦ ?_
      ring
    rw [h_pull_lam, integral_integral_swap hH_prod]
    have h_inner : ∀ eta ∈ Set.Ioo 0 t,
        ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ∫ lam : ℝ, H (lam, eta)) =
          ((Real.exp (b * δ) *
            (g eta *
              LaplaceTransform.heatDoubleLayerKernel a b (z - x) (t + δ - eta)) : ℝ) : ℂ) := by
      intro eta heta
      have hs_pos : 0 < t + δ - eta := by linarith [heta.1, heta.2, hδ]
      have hα : 0 < a ^ 2 * (t + δ - eta) := mul_pos (sq_pos_of_pos ha) hs_pos
      have h_pull : (∫ lam : ℝ, H (lam, eta)) =
          (g eta : ℂ) * Complex.exp (((b * δ - b * (t + δ - eta) : ℝ) : ℂ)) *
            ∫ lam : ℝ, Complex.I * lam *
              Complex.exp (-Complex.I * lam * (z - x) - (a ^ 2 * (t + δ - eta)) * lam ^ 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
        dsimp only [H]
        calc Complex.exp (-(ε : ℂ) * (lam : ℂ) ^ 2) *
              Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) * Complex.I * (lam : ℂ) *
              (g eta : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (z : ℂ)) *
              Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * ((t : ℂ) - (eta : ℂ)))
            = (g eta : ℂ) * (Complex.I * (lam : ℂ)) *
                (Complex.exp (-(ε : ℂ) * (lam : ℂ) ^ 2) *
                  Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) *
                  Complex.exp (-Complex.I * (lam : ℂ) * (z : ℂ)) *
                  Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * ((t : ℂ) - (eta : ℂ)))) := by
                ring
          _ = (g eta : ℂ) * (Complex.I * (lam : ℂ)) *
                (Complex.exp (((b * δ - b * (t + δ - eta) : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * (lam : ℂ) * ((z : ℂ) - (x : ℂ)) -
                    ((a ^ 2 * (t + δ - eta) : ℝ) : ℂ) * (lam : ℂ) ^ 2)) := by
                congr 1
                rw [cexp_four_mul, ← Complex.exp_add]
                congr 1
                have hδ_mul : (a : ℂ) ^ 2 * (δ : ℂ) = (ε : ℂ) := by
                  exact_mod_cast mul_div_cancel₀ ε (sq_pos_of_pos ha).ne'
                push_cast
                calc (-(ε : ℂ) * (lam : ℂ) ^ 2) + Complex.I * (lam : ℂ) * (x : ℂ) +
                      (-Complex.I * (lam : ℂ) * (z : ℂ)) +
                      (-((b : ℂ) + (a : ℂ) ^ 2 * (lam : ℂ) ^ 2) * ((t : ℂ) - (eta : ℂ)))
                    = ((b : ℂ) * (δ : ℂ) - (b : ℂ) * ((t : ℂ) + (δ : ℂ) - (eta : ℂ))) +
                        (-Complex.I * (lam : ℂ) * ((z : ℂ) - (x : ℂ)) -
                          ((a : ℂ) ^ 2 * ((t : ℂ) + (δ : ℂ) - (eta : ℂ))) * (lam : ℂ) ^ 2) +
                        (((a : ℂ) ^ 2 * (δ : ℂ)) - (ε : ℂ)) * (lam : ℂ) ^ 2 := by ring
                  _ = _ := by rw [hδ_mul]; ring
          _ = _ := by push_cast; ring
      have hgauss := LaplaceTransform.integral_I_mul_cexp_neg_I_mul_sub_sq hα (z - x)
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add]
        at hgauss
      rw [h_pull, hgauss, LaplaceTransform.heatDoubleLayerKernel_def]
      push_cast
      have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have ha_ne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      have hs_ne : (Real.sqrt (t + δ - eta) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hs_pos).ne'
      have hs_ne2 : ((t : ℂ) + (δ : ℂ) - (eta : ℂ)) ≠ 0 := by exact_mod_cast hs_pos.ne'
      have hs_rpow : (((t + δ - eta) ^ (3 / 2 : ℝ) : ℝ) : ℂ) =
          ((t : ℂ) + (δ : ℂ) - (eta : ℂ)) * (Real.sqrt (t + δ - eta) : ℂ) := by
        have hr : (t + δ - eta) ^ (3 / 2 : ℝ) = (t + δ - eta) * Real.sqrt (t + δ - eta) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
        rw [hr]
        push_cast
        rfl
      have hsq2pi : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) =
          2 * ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.two_pi_pos.le,
          ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
        push_cast
        rfl
      have hsqrt_div : (Real.sqrt (Real.pi / (a ^ 2 * (t + δ - eta))) : ℂ) =
          (Real.sqrt Real.pi : ℂ) / ((a : ℂ) * (Real.sqrt (t + δ - eta) : ℂ)) := by
        rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (sq_nonneg a) (t + δ - eta),
          Real.sqrt_sq ha.le]
        push_cast
        rfl
      have hpref :
          ((a : ℂ) ^ 2 / ((Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ))) *
          (((z : ℂ) - (x : ℂ)) / (2 * ((a : ℂ) ^ 2 * ((t : ℂ) + (δ : ℂ) - (eta : ℂ))))) *
          ((Real.sqrt Real.pi : ℂ) / ((a : ℂ) * (Real.sqrt (t + δ - eta) : ℂ))) =
          ((z : ℂ) - (x : ℂ)) /
            (4 * (a : ℂ) * (Real.sqrt Real.pi : ℂ) *
              (((t : ℂ) + (δ : ℂ) - (eta : ℂ)) * (Real.sqrt (t + δ - eta) : ℂ))) := by
        rw [hsq2pi]
        field_simp [hpi_ne, ha_ne, hs_ne, hs_ne2]
        ring
      have hexp_eq : Complex.exp ((b : ℂ) * (δ : ℂ) - (b : ℂ) * ((t : ℂ) + (δ : ℂ) - (eta : ℂ))) *
          Complex.exp (-((z : ℂ) - (x : ℂ)) ^ 2 /
            (4 * ((a : ℂ) ^ 2 * ((t : ℂ) + (δ : ℂ) - (eta : ℂ))))) =
          Complex.exp ((b : ℂ) * (δ : ℂ)) *
            Complex.exp (-((b : ℂ) * ((t : ℂ) + (δ : ℂ) - (eta : ℂ))) -
              ((z : ℂ) - (x : ℂ)) ^ 2 /
                (4 * (a : ℂ) ^ 2 * ((t : ℂ) + (δ : ℂ) - (eta : ℂ)))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        ring
      rw [hsqrt_div, hs_rpow]
      calc ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
            (((a : ℂ) ^ 2 / (Real.sqrt (2 * Real.pi) : ℂ)) *
              ((g eta : ℂ) * Complex.exp ((b : ℂ) * (δ : ℂ) -
                (b : ℂ) * ((t : ℂ) + (δ : ℂ) - (eta : ℂ))) *
                (((z : ℂ) - (x : ℂ)) / (2 * ((a : ℂ) ^ 2 * ((t : ℂ) + (δ : ℂ) - (eta : ℂ)))) *
                  ((Real.sqrt Real.pi : ℂ) / ((a : ℂ) * (Real.sqrt (t + δ - eta) : ℂ))) *
                  Complex.exp (-((z : ℂ) - (x : ℂ)) ^ 2 /
                    (4 * ((a : ℂ) ^ 2 * ((t : ℂ) + (δ : ℂ) - (eta : ℂ))))))))
          = (((a : ℂ) ^ 2 / ((Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ))) *
              (((z : ℂ) - (x : ℂ)) / (2 * ((a : ℂ) ^ 2 * ((t : ℂ) + (δ : ℂ) - (eta : ℂ))))) *
              ((Real.sqrt Real.pi : ℂ) / ((a : ℂ) * (Real.sqrt (t + δ - eta) : ℂ)))) *
              (g eta : ℂ) *
              (Complex.exp ((b : ℂ) * (δ : ℂ) - (b : ℂ) * ((t : ℂ) + (δ : ℂ) - (eta : ℂ))) *
                Complex.exp (-((z : ℂ) - (x : ℂ)) ^ 2 /
                  (4 * ((a : ℂ) ^ 2 * ((t : ℂ) + (δ : ℂ) - (eta : ℂ)))))) := by ring
        _ = Complex.exp ((b : ℂ) * (δ : ℂ)) *
              ((g eta : ℂ) * (((z : ℂ) - (x : ℂ)) /
                (4 * (a : ℂ) * (Real.sqrt Real.pi : ℂ) *
                  (((t : ℂ) + (δ : ℂ) - (eta : ℂ)) * (Real.sqrt (t + δ - eta) : ℂ))) *
                Complex.exp (-(b : ℂ) * ((t : ℂ) + (δ : ℂ) - (eta : ℂ)) -
                  ((z : ℂ) - (x : ℂ)) ^ 2 /
                    (4 * (a : ℂ) ^ 2 * ((t : ℂ) + (δ : ℂ) - (eta : ℂ)))))) := by
              rw [hpref, hexp_eq]
              simp only [neg_mul]
              ring
    dsimp only [μ]
    rw [← integral_const_mul, ← integral_const_mul]
    have hcongr_eta : (∫ eta in Set.Ioc 0 t,
        ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ∫ lam : ℝ, H (lam, eta))) =
        ∫ eta in Set.Ioc 0 t,
          ((Real.exp (b * δ) *
            (g eta *
              LaplaceTransform.heatDoubleLayerKernel a b (z - x) (t + δ - eta)) : ℝ) : ℂ) := by
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [Ioo_ae_eq_Ioc] with eta hIoo heta
      exact h_inner eta (hIoo.mpr heta)
    rw [hcongr_eta, ← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_ofReal]
    congr 1
    rw [← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_const_mul]
  have h_tendsto_real : Filter.Tendsto
      (fun ε : ℝ ↦ Real.exp (b * (ε / a ^ 2)) *
        ∫ eta in Set.Ioc 0 t,
          g eta * LaplaceTransform.heatDoubleLayerKernel a b (z - x) (t + ε / a ^ 2 - eta))
      (𝓝[>] 0)
      (𝓝 (∫ eta in (0 : ℝ)..t,
        g (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (z - x) eta)) := by
    have hexp_lim : Filter.Tendsto (fun ε : ℝ ↦ Real.exp (b * (ε / a ^ 2))) (𝓝[>] 0) (𝓝 1) := by
      have h0 : ContinuousAt (fun ε : ℝ ↦ Real.exp (b * (ε / a ^ 2))) 0 := by fun_prop
      rw [show (1 : ℝ) = Real.exp (b * ((0 : ℝ) / a ^ 2)) by simp]
      exact h0.continuousWithinAt
    let K : ℝ := M * ((8 * a ^ 2 / (Real.sqrt Real.pi * (z - x) ^ 2)) * Real.exp (|b| * (t + 1)))
    have hint_lim : Filter.Tendsto
        (fun ε : ℝ ↦ ∫ eta in Set.Ioc 0 t,
          g eta * LaplaceTransform.heatDoubleLayerKernel a b (z - x) (t + ε / a ^ 2 - eta))
        (𝓝[>] 0)
        (𝓝 (∫ eta in Set.Ioc 0 t,
          g eta * LaplaceTransform.heatDoubleLayerKernel a b (z - x) (t - eta))) := by
      refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ K) ?_ ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
        have hg_sub : ContinuousOn g (Set.Ioc 0 t) := hg.mono Set.Ioc_subset_Icc_self
        have hk_sub : ContinuousOn
            (fun eta : ℝ ↦
              LaplaceTransform.heatDoubleLayerKernel a b (z - x) (t + ε / a ^ 2 - eta))
            (Set.Ioc 0 t) := by
          refine (continuousOn_heatDoubleLayerKernel ha).comp
            (continuous_const.sub continuous_id).continuousOn fun eta heta ↦ ?_
          rw [Set.mem_Ioi]
          have hδ : 0 < ε / a ^ 2 := div_pos hε_pos (sq_pos_of_pos ha)
          linarith [heta.2]
        exact (hg_sub.mul hk_sub).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsGT (sq_pos_of_pos ha)] with ε hε
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with eta heta
        have hs_pos : 0 < t + ε / a ^ 2 - eta := by
          have hδ : 0 < ε / a ^ 2 := div_pos hε.1 (sq_pos_of_pos ha)
          linarith [heta.2]
        have hs_le : t + ε / a ^ 2 - eta ≤ t + 1 := by
          have hδ1 : ε / a ^ 2 < 1 := (div_lt_one (sq_pos_of_pos ha)).mpr hε.2
          linarith [heta.1]
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |g eta| ≤ M := hM eta (Set.Ioc_subset_Icc_self heta)
        have h2 := abs_heatDoubleLayerKernel_le (a := a) (b := b) (c := z - x)
          ha (sub_ne_zero.mpr hzx) hs_pos hs_le
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc, Ioo_ae_eq_Ioc] with eta heta hIoo
        have heta_ioo : eta ∈ Set.Ioo 0 t := hIoo.mpr heta
        have hsub_pos : 0 < t - eta := sub_pos.mpr heta_ioo.2
        have hk_ca : ContinuousAt (LaplaceTransform.heatDoubleLayerKernel a b (z - x)) (t - eta) :=
          (continuousOn_heatDoubleLayerKernel ha (t - eta) hsub_pos).continuousAt
            (Ioi_mem_nhds hsub_pos)
        have harg : Filter.Tendsto (fun ε : ℝ ↦ t + ε / a ^ 2 - eta) (𝓝[>] 0) (𝓝 (t - eta)) := by
          have h0 : ContinuousAt (fun ε : ℝ ↦ t + ε / a ^ 2 - eta) 0 := by fun_prop
          rw [show t - eta = t + (0 : ℝ) / a ^ 2 - eta by simp]
          exact h0.continuousWithinAt
        exact (hk_ca.tendsto.comp harg).const_mul (g eta)
    have hswap_sub : (∫ eta in Set.Ioc 0 t,
        g eta * LaplaceTransform.heatDoubleLayerKernel a b (z - x) (t - eta)) =
        ∫ eta in (0 : ℝ)..t,
          g (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (z - x) eta := by
      rw [← intervalIntegral.integral_of_le ht.le]
      simpa only [sub_zero, sub_self, sub_sub_cancel] using
        (intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
          (fun s ↦ g s * LaplaceTransform.heatDoubleLayerKernel a b (z - x) (t - s)) t).symm
    rw [hswap_sub] at hint_lim
    simpa only [one_mul] using hexp_lim.mul hint_lim
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h_tendsto_real).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (h_eval_eps ε (Set.mem_Ioi.mp hε)).symm

private lemma continuous_integral_I_mul_cexp {a b t : ℝ} (ht : 0 ≤ t)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 t)) (z : ℝ) :
    Continuous (fun lam : ℝ ↦
      ∫ eta in (0 : ℝ)..t,
        Complex.I * lam * (g eta : ℂ) * Complex.exp (-Complex.I * lam * z) *
          Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))) := by
  simp_rw [intervalIntegral.integral_of_le ht]
  rw [continuous_iff_continuousAt]
  intro lam₀
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM_nonneg : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, ht⟩)
  let F : ℝ → ℝ → ℂ := fun lam eta ↦
    Complex.I * lam * (g eta : ℂ) * Complex.exp (-Complex.I * lam * z) *
      Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))
  let B : ℝ := (‖lam₀‖ + 1) * M * Real.exp (|b| * t)
  refine continuousAt_of_dominated (μ := volume.restrict (Set.Ioc 0 t))
    (bound := fun _ ↦ B) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · refine Eventually.of_forall fun lam ↦ ?_
    have ha1 : ContinuousOn (fun eta : ℝ ↦ Complex.I * lam * (g eta : ℂ)) (Set.Icc 0 t) :=
      continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hg)
    have ha2 : ContinuousOn (fun eta : ℝ ↦ Complex.exp (-Complex.I * lam * z) *
        Complex.exp (-((b : ℂ) + (a : ℂ) ^ 2 * (lam : ℂ) ^ 2) * (t - eta))) (Set.Icc 0 t) := by
      fun_prop
    refine (((ha1.mul ha2).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc).congr (Eventually.of_forall fun eta ↦ ?_)
    dsimp only [Pi.mul_apply, F]
    push_cast
    ring
  · filter_upwards [Metric.ball_mem_nhds lam₀ zero_lt_one] with lam hlam
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with eta heta_ioc
    have heta : eta ∈ Set.Icc 0 t := Set.Ioc_subset_Icc_self heta_ioc
    have hsub_nonneg : 0 ≤ t - eta := sub_nonneg.mpr heta.2
    have hlam_le : |lam| ≤ ‖lam₀‖ + 1 := by
      have h := norm_le_norm_add_norm_sub' lam lam₀
      rw [Real.norm_eq_abs] at h
      linarith [mem_ball_iff_norm.mp hlam]
    change ‖Complex.I * lam * (g eta : ℂ) * Complex.exp (-Complex.I * lam * z) *
        Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))‖ ≤ B
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre1 : (-Complex.I * (lam : ℂ) * (z : ℂ)).re = 0 := by simp
    have hre2 : (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * ((t : ℂ) - (eta : ℂ))).re =
        -b * (t - eta) + -a ^ 2 * (t - eta) * lam ^ 2 := by
      simp only [← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      ring
    rw [hre1, hre2, Real.exp_zero, Real.exp_add]
    have h2 : |g eta| ≤ M := hM eta heta
    have h3 := exp_neg_mul_sub_le b heta.1 heta.2
    have h4 := exp_neg_sq_mul_sub_le_one a lam heta.2
    calc 1 * |lam| * |g eta| * 1 * (Real.exp (-b * (t - eta)) *
          Real.exp (-a ^ 2 * (t - eta) * lam ^ 2))
        ≤ 1 * (‖lam₀‖ + 1) * M * 1 * (Real.exp (|b| * t) * 1) := by gcongr
      _ = B := by dsimp [B]; ring
  · refine Eventually.of_forall fun eta ↦ ?_
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    fun_prop

private lemma integrable_gaussianDamped_doubleLayerPiece {a b t ε x z : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hε : 0 < ε) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 t)) :
    Integrable (fun lam : ℝ ↦
      Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
        (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∫ eta in (0 : ℝ)..t,
            Complex.I * lam * (g eta : ℂ) * Complex.exp (-Complex.I * lam * z) *
              Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta)))) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM_nonneg : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, ht.le⟩)
  let Cε : ℝ := (a ^ 2 / Real.sqrt (2 * Real.pi)) * t * M * Real.exp (|b| * t) *
    (2 * Real.sqrt (ε / 2))⁻¹
  have hdom : Integrable (fun lam : ℝ ↦ Cε * Real.exp (-(ε / 2) * lam ^ 2)) := by
    simpa only [neg_mul] using (integrable_exp_neg_mul_sq (half_pos hε)).const_mul Cε
  refine hdom.mono' ?_ ?_
  · have h1 : Continuous (fun lam : ℝ ↦
        Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x)) := by fun_prop
    exact (h1.mul (continuous_const.mul
      (continuous_integral_I_mul_cexp ht.le hg z))).aestronglyMeasurable
  · filter_upwards with lam
    have h_int_bound : ‖∫ eta in (0 : ℝ)..t,
        Complex.I * lam * (g eta : ℂ) * Complex.exp (-Complex.I * lam * z) *
          Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))‖ ≤
        (|lam| * M * Real.exp (|b| * t)) * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun eta heta_ioc ↦ ?_
      rw [Set.uIoc_of_le ht.le] at heta_ioc
      have heta : eta ∈ Set.Icc 0 t := Set.Ioc_subset_Icc_self heta_ioc
      have hsub_nonneg : 0 ≤ t - eta := sub_nonneg.mpr heta.2
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre1 : (-Complex.I * (lam : ℂ) * (z : ℂ)).re = 0 := by simp
      have hre2 : (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * ((t : ℂ) - (eta : ℂ))).re =
          -b * (t - eta) + -a ^ 2 * (t - eta) * lam ^ 2 := by
        simp only [← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
          Complex.ofReal_re]
        ring
      rw [hre1, hre2, Real.exp_zero, Real.exp_add]
      have h2 : |g eta| ≤ M := hM eta heta
      have h3 := exp_neg_mul_sub_le b heta.1 heta.2
      have h4 := exp_neg_sq_mul_sub_le_one a lam heta.2
      calc 1 * |lam| * |g eta| * 1 * (Real.exp (-b * (t - eta)) *
            Real.exp (-a ^ 2 * (t - eta) * lam ^ 2))
          ≤ 1 * |lam| * M * 1 * (Real.exp (|b| * t) * 1) := by gcongr
        _ = |lam| * M * Real.exp (|b| * t) := by ring
    rw [sub_zero, abs_of_pos ht] at h_int_bound
    simp only [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre1 : (-(ε : ℂ) * (lam : ℂ) ^ 2).re = -ε * lam ^ 2 := by
      simp [← Complex.ofReal_pow]
    have hre2 : (Complex.I * (lam : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [hre1, hre2, Real.exp_zero, mul_one,
      abs_of_pos (div_pos (sq_pos_of_pos ha) (Real.sqrt_pos.mpr Real.two_pi_pos))]
    have h_abslam := abs_mul_exp_neg_mul_sq_le hε lam
    calc Real.exp (-ε * lam ^ 2) *
          ((a ^ 2 / Real.sqrt (2 * Real.pi)) *
            ‖∫ eta in (0 : ℝ)..t,
              Complex.I * lam * (g eta : ℂ) * Complex.exp (-Complex.I * lam * z) *
                Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))‖)
        ≤ Real.exp (-ε * lam ^ 2) *
            ((a ^ 2 / Real.sqrt (2 * Real.pi)) * ((|lam| * M * Real.exp (|b| * t)) * t)) := by
            gcongr
      _ = (a ^ 2 / Real.sqrt (2 * Real.pi)) * t * M * Real.exp (|b| * t) *
            (|lam| * Real.exp (-ε * lam ^ 2)) := by ring
      _ ≤ (a ^ 2 / Real.sqrt (2 * Real.pi)) * t * M * Real.exp (|b| * t) *
            ((2 * Real.sqrt (ε / 2))⁻¹ * Real.exp (-(ε / 2) * lam ^ 2)) := by gcongr
      _ = Cε * Real.exp (-(ε / 2) * lam ^ 2) := by dsimp [Cε]; ring

private lemma gaussianDamped_fitHomogPiece2_eq_sub {a b l₁ l₂ t : ℝ} (ht : 0 ≤ t)
    {u_l1 u_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 t)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 t))
    (ε x lam : ℝ) :
    Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
      fitHomogPiece2 a b l₁ l₂ u_l1 u_l2 lam t =
    Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
      (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ eta in (0 : ℝ)..t,
          Complex.I * lam * (u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) *
            Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))) -
    Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
      (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ eta in (0 : ℝ)..t,
          Complex.I * lam * (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁) *
            Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))) := by
  rw [fitHomogPiece2_def]
  let hexp : ℝ → ℂ := fun eta ↦ Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta))
  have hexp_cont : Continuous hexp := by fun_prop
  have hi2 : IntervalIntegrable
      (fun eta : ℝ ↦ Complex.I * lam * (u_l2 eta : ℂ) *
        Complex.exp (-Complex.I * lam * l₂) * hexp eta) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hu2)).mul
      continuousOn_const).mul hexp_cont.continuousOn).integrableOn_Icc
  have hi1 : IntervalIntegrable
      (fun eta : ℝ ↦ Complex.I * lam * (u_l1 eta : ℂ) *
        Complex.exp (-Complex.I * lam * l₁) * hexp eta) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hu1)).mul
      continuousOn_const).mul hexp_cont.continuousOn).integrableOn_Icc
  have hsub : (∫ eta in (0 : ℝ)..t,
      Complex.I * lam *
        ((u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) -
          (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁)) * hexp eta) =
      (∫ eta in (0 : ℝ)..t,
        Complex.I * lam * (u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) * hexp eta) -
      (∫ eta in (0 : ℝ)..t,
        Complex.I * lam * (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁) * hexp eta) := by
    rw [← intervalIntegral.integral_sub hi2 hi1]
    exact intervalIntegral.integral_congr fun eta _ ↦ by ring
  rw [hsub]
  ring

/-- Gaussian-regularized Fourier inversion of `fitHomogPiece2` into `fitDoubleLayerTerm` as
`ε → 0⁺`. -/
theorem tendsto_gaussianDampedInv_fitHomogPiece2 {a b l₁ l₂ t : ℝ}
    (ha : 0 < a) (ht : 0 < t) {x : ℝ} (hx1 : x ≠ l₁) (hx2 : x ≠ l₂)
    {u_l1 u_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 t)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 t)) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        ∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          fitHomogPiece2 a b l₁ l₂ u_l1 u_l2 lam t)
      (𝓝[>] 0)
      (𝓝 (fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t : ℂ)) := by
  have hlim2 := doubleLayer_gaussianDamped_piece (a := a) (b := b) ha ht hu2 l₂ x hx2.symm
  have hlim1 := doubleLayer_gaussianDamped_piece (a := a) (b := b) ha ht hu1 l₁ x hx1.symm
  have hdiff : Filter.Tendsto
      (fun ε : ℝ ↦
        (((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          ∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
            (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
              ∫ eta in (0 : ℝ)..t,
                Complex.I * lam * (u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) *
                  Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta)))) -
        (((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          ∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
            (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
              ∫ eta in (0 : ℝ)..t,
                Complex.I * lam * (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁) *
                  Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta)))))
      (𝓝[>] 0)
      (𝓝 (fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t : ℂ)) := by
    have hsub := hlim2.sub hlim1
    rw [← Complex.ofReal_sub] at hsub
    convert hsub using 2
    rw [fitDoubleLayerTerm_def]
    congr 1
    have hd2 := intervalIntegrable_mul_heatDoubleLayerKernel (a := a) (b := b) (c := l₂ - x)
      ha (sub_ne_zero.mpr hx2.symm) ht.le hu2
    have hd1' := intervalIntegrable_mul_heatDoubleLayerKernel (a := a) (b := b) (c := l₁ - x)
      ha (sub_ne_zero.mpr hx1.symm) ht.le hu1
    have hsub_int :
        (∫ eta in (0 : ℝ)..t,
          u_l2 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (l₂ - x) eta -
          u_l1 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (l₁ - x) eta) =
        (∫ eta in (0 : ℝ)..t,
          u_l2 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (l₂ - x) eta) -
        (∫ eta in (0 : ℝ)..t,
          u_l1 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (l₁ - x) eta) :=
      intervalIntegral.integral_sub hd2 hd1'
    rw [← hsub_int]
    refine intervalIntegral.integral_congr fun eta _ ↦ ?_
    simp only [LaplaceTransform.heatDoubleLayerKernel_def]
    ring_nf
  refine hdiff.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
  have hsplit : (∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
      fitHomogPiece2 a b l₁ l₂ u_l1 u_l2 lam t) =
      (∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
        (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∫ eta in (0 : ℝ)..t,
            Complex.I * lam * (u_l2 eta : ℂ) * Complex.exp (-Complex.I * lam * l₂) *
              Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta)))) -
      (∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
        (((a ^ 2 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ∫ eta in (0 : ℝ)..t,
            Complex.I * lam * (u_l1 eta : ℂ) * Complex.exp (-Complex.I * lam * l₁) *
              Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - eta)))) := by
    rw [← integral_sub
      (integrable_gaussianDamped_doubleLayerPiece ha ht hε_pos hu2)
      (integrable_gaussianDamped_doubleLayerPiece ha ht hε_pos hu1)]
    exact integral_congr_ae (Eventually.of_forall
      (gaussianDamped_fitHomogPiece2_eq_sub ht.le hu1 hu2 ε x))
  rw [hsplit, mul_sub]

/-- Gaussian-damped Fourier inversion converges to `PaleyWiener.unitaryFourierInv` for `L¹`
functions. -/
theorem tendsto_gaussianDampedInv_of_integrable {g : ℝ → ℂ} (hg : Integrable g) (x : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        ∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) * g lam)
      (𝓝[>] 0)
      (𝓝 (PaleyWiener.unitaryFourierInv g x)) := by
  rw [PaleyWiener.unitaryFourierInv_def]
  refine (tendsto_integral_filter_of_dominated_convergence
    (bound := fun lam : ℝ ↦ ‖g lam‖) ?_ ?_ hg.norm ?_).const_mul _
  · filter_upwards [self_mem_nhdsWithin] with ε _
    exact ((by fun_prop : Continuous fun lam : ℝ ↦
      Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x)).aestronglyMeasurable.mul
      hg.1)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
    filter_upwards with lam
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-(ε : ℂ) * (lam : ℂ) ^ 2).re = -ε * lam ^ 2 := by
      simp [← Complex.ofReal_pow]
    have hre2 : (Complex.I * (lam : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [hre1, hre2, Real.exp_zero, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam]))
  · filter_upwards with lam
    have h0 : ContinuousAt (fun ε : ℝ ↦
        Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) * g lam) 0 := by
      fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ ↦
        Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) * g lam)
        (𝓝[>] 0)
        (𝓝 (Complex.exp (-(0 : ℝ) * lam ^ 2) * Complex.exp (Complex.I * lam * x) * g lam)) :=
      h0.continuousWithinAt
    simpa only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul] using hlim

/-- Fourier inversion of `fitHomogPiece2` into `fitDoubleLayerTerm` when `fitHomogPiece2` is
integrable on `ℝ`. -/
theorem unitaryFourierInv_fitHomogPiece2 {a b l₁ l₂ t : ℝ}
    (ha : 0 < a) (ht : 0 < t) {x : ℝ} (hx1 : x ≠ l₁) (hx2 : x ≠ l₂)
    {u_l1 u_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 t)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 t))
    (hF2_int : Integrable (fun lam : ℝ ↦ fitHomogPiece2 a b l₁ l₂ u_l1 u_l2 lam t)) :
    PaleyWiener.unitaryFourierInv
      (fun lam : ℝ ↦ fitHomogPiece2 a b l₁ l₂ u_l1 u_l2 lam t) x =
      (fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t : ℂ) :=
  tendsto_nhds_unique (tendsto_gaussianDampedInv_of_integrable hF2_int x)
    (tendsto_gaussianDampedInv_fitHomogPiece2 ha ht hx1 hx2 hu1 hu2)

private lemma integrable_gaussianDamped_fitHomogSolution_pieces {a b l₁ l₂ t ε x : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : l₁ ≤ l₂) (hε : 0 < ε)
    {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume l₁ l₂)
    {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 t)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 t))
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 t)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 t)) :
    Integrable (fun lam : ℝ ↦ Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
      fitHomogPiece1 a b l₁ l₂ ux_l1 ux_l2 lam t) ∧
    Integrable (fun lam : ℝ ↦ Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
      fitHomogPiece2 a b l₁ l₂ u_l1 u_l2 lam t) ∧
    Integrable (fun lam : ℝ ↦ Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
      fitHomogPiece3 a b l₁ l₂ φ lam t) := by
  obtain ⟨hF1_int, _⟩ := unitaryFourierInv_fitHomogPiece1 (a := a) (b := b)
    (l₁ := l₁) (l₂ := l₂) ha ht hux1 hux2 x
  obtain ⟨hF3_int, _⟩ := unitaryFourierInv_fitHomogPiece3 (a := a) (b := b)
    (l₁ := l₁) (l₂ := l₂) ha ht hl hφ x
  have hdamp : ∀ {g : ℝ → ℂ}, Integrable g →
      Integrable (fun lam : ℝ ↦
        Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) * g lam) := by
    intro g hg
    refine hg.norm.mono'
      ((by fun_prop : Continuous fun lam : ℝ ↦
        Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x)).aestronglyMeasurable.mul
        hg.1) ?_
    filter_upwards with lam
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-(ε : ℂ) * (lam : ℂ) ^ 2).re = -ε * lam ^ 2 := by
      simp [← Complex.ofReal_pow]
    have hre2 : (Complex.I * (lam : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [hre1, hre2, Real.exp_zero, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam]))
  have hF2_damp : Integrable (fun lam : ℝ ↦
      Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
        fitHomogPiece2 a b l₁ l₂ u_l1 u_l2 lam t) :=
    ((integrable_gaussianDamped_doubleLayerPiece ha ht hε hu2).sub
      (integrable_gaussianDamped_doubleLayerPiece ha ht hε hu1)).congr
      (Eventually.of_forall fun lam ↦
        (gaussianDamped_fitHomogPiece2_eq_sub ht.le hu1 hu2 ε x lam).symm)
  exact ⟨hdamp hF1_int, hF2_damp, hdamp hF3_int⟩

/-- Integrability of the Gaussian-regularized Fourier integrand of `fitHomogSolution` for any
`ε > 0`. -/
theorem integrable_gaussianDamped_fitHomogSolution {a b l₁ l₂ t ε : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : l₁ ≤ l₂) (hε : 0 < ε)
    {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume l₁ l₂)
    {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 t)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 t))
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 t)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 t))
    (x : ℝ) :
    Integrable (fun lam : ℝ ↦
      Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
        fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t) := by
  obtain ⟨hint1, hint2, hint3⟩ :=
    integrable_gaussianDamped_fitHomogSolution_pieces (b := b) (x := x)
      ha ht hl hε hφ hu1 hu2 hux1 hux2
  have hcongr_sum : (fun lam : ℝ ↦
      Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
        fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t) =
      fun lam : ℝ ↦
        (Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          fitHomogPiece1 a b l₁ l₂ ux_l1 ux_l2 lam t +
        Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          fitHomogPiece2 a b l₁ l₂ u_l1 u_l2 lam t) +
        Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          fitHomogPiece3 a b l₁ l₂ φ lam t := by
    ext lam
    rw [fitHomogSolution_eq_add_pieces a b l₁ l₂ ht.le φ hu1 hu2 hux1 hux2 lam]
    ring
  exact ((hint1.add hint2).add hint3).congr
    (Eventually.of_forall fun lam ↦ congrFun hcongr_sum.symm lam)

/-- Gaussian-regularized Fourier inversion of `fitHomogSolution` into `homogIntegralRep` as
`ε → 0⁺`. -/
theorem tendsto_gaussianDampedInv_fitHomogSolution {a b l₁ l₂ t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : l₁ ≤ l₂) {x : ℝ} (hx1 : x ≠ l₁) (hx2 : x ≠ l₂)
    {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume l₁ l₂)
    {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 t)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 t))
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 t)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 t)) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        ∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t)
      (𝓝[>] 0)
      (𝓝 (homogIntegralRep a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 x t : ℂ)) := by
  obtain ⟨hF1_int, hF1_inv⟩ := unitaryFourierInv_fitHomogPiece1 (a := a) (b := b)
    (l₁ := l₁) (l₂ := l₂) ha ht hux1 hux2 x
  obtain ⟨hF3_int, hF3_inv⟩ := unitaryFourierInv_fitHomogPiece3 (a := a) (b := b)
    (l₁ := l₁) (l₂ := l₂) ha ht hl hφ x
  have h1 : Filter.Tendsto
      (fun ε : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        ∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          fitHomogPiece1 a b l₁ l₂ ux_l1 ux_l2 lam t)
      (𝓝[>] 0) (𝓝 (fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t : ℂ)) := by
    convert tendsto_gaussianDampedInv_of_integrable hF1_int x using 2
    exact hF1_inv.symm
  have h2 := tendsto_gaussianDampedInv_fitHomogPiece2 (a := a) (b := b) ha ht hx1 hx2 hu1 hu2
  have h3 : Filter.Tendsto
      (fun ε : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        ∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          fitHomogPiece3 a b l₁ l₂ φ lam t)
      (𝓝[>] 0) (𝓝 (fitInitialTerm a b l₁ l₂ φ x t : ℂ)) := by
    convert tendsto_gaussianDampedInv_of_integrable hF3_int x using 2
    exact hF3_inv.symm
  have hsum := (h1.add h2).add h3
  rw [← Complex.ofReal_add, ← Complex.ofReal_add, ← homogIntegralRep_def] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
  obtain ⟨hint1, hint2, hint3⟩ :=
    integrable_gaussianDamped_fitHomogSolution_pieces (b := b) (x := x)
      ha ht hl hε_pos hφ hu1 hu2 hux1 hux2
  let f₁ : ℝ → ℂ := fun lam ↦
    Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
      fitHomogPiece1 a b l₁ l₂ ux_l1 ux_l2 lam t
  let f₂ : ℝ → ℂ := fun lam ↦
    Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
      fitHomogPiece2 a b l₁ l₂ u_l1 u_l2 lam t
  let f₃ : ℝ → ℂ := fun lam ↦
    Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
      fitHomogPiece3 a b l₁ l₂ φ lam t
  have hcongr_sum : (fun lam : ℝ ↦
      Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
        fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t) =
      fun lam : ℝ ↦ (f₁ lam + f₂ lam) + f₃ lam := by
    ext lam
    dsimp only [f₁, f₂, f₃]
    rw [fitHomogSolution_eq_add_pieces a b l₁ l₂ ht.le φ hu1 hu2 hux1 hux2 lam]
    ring
  have hint12 : Integrable (fun lam : ℝ ↦ f₁ lam + f₂ lam) := hint1.add hint2
  rw [hcongr_sum, integral_add hint12 hint3, integral_add hint1 hint2]
  ring

/-- Real part of `PaleyWiener.unitaryFourierInv` of `fitHomogSolution` equals `homogIntegralRep`
whenever `fitHomogSolution` is integrable in frequency. -/
theorem re_unitaryFourierInv_fitHomogSolution_eq_homogIntegralRep {a b l₁ l₂ t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hl : l₁ ≤ l₂) {x : ℝ} (hx1 : x ≠ l₁) (hx2 : x ≠ l₂)
    {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume l₁ l₂)
    {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 t)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 t))
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 t)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 t))
    (hF_int :
      Integrable (fun lam : ℝ ↦ fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t)) :
    (PaleyWiener.unitaryFourierInv
      (fun lam : ℝ ↦ fitHomogSolution a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 lam t) x).re =
      homogIntegralRep a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 x t := by
  have hinv := tendsto_nhds_unique (tendsto_gaussianDampedInv_of_integrable hF_int x)
    (tendsto_gaussianDampedInv_fitHomogSolution ha ht hl hx1 hx2 hφ hu1 hu2 hux1 hux2)
  rw [hinv, Complex.ofReal_re]

end Papers.arxiv_2305_12911
