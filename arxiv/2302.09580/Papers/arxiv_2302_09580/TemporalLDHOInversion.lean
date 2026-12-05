module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, "Non-Separable
   Covariance Kernels for Spatiotemporal Gaussian Processes Based on a Hybrid Spectral Method
   and the Harmonic Oscillator", arXiv:2302.09580, https://arxiv.org/abs/2302.09580, DOI:
   https://doi.org/10.1109/tit.2023.3321215. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09580.TemporalLDHO
public import Papers.arxiv_2302_09580.SpectralMethod
public import PaperLib.Analysis.Fourier.MaternKernel

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Temporal LDHO Spectral Inversion, Green's ODE, and Matérn Correspondence

Exact Fourier inversion of the rational temporal linear damped harmonic oscillator (LDHO) spectral
density across the underdamped, overdamped, and critically damped regimes, together with strict
positive definiteness, fourth-order Green's function equivalence, the overdamped difference-of-
exponentials admissibility property, the LDHO variance integral identity, and the equivalence of
the critically damped temporal LDHO kernel with the Matérn `ν = 3 / 2` correlation function,
proved under standard Lean axioms.

## Source correspondence

* `IEEE-IT-22-0886-Final_Eprint.tex` (`arXiv:2302.09580`):
  - Section III-B Corollary 1:
    fourth-order Green's function identity across all three temporal LDHO regimes.
  - Section III-C
    and Remark 3 (admissible difference of exponential kernels): exact Fourier inversion,
    strict positive definiteness, and overdamped exponential difference decomposition.
  - Section V Remark (LDHO variance): zero-lag variance `σ² / (2 ω₀² τ_c)` and half-line
    spectral integral `(1 / π) ∫₀^∞ C̃(ω) dω = (1 / 2) σ_η² τ_c / ω₀²`.
  - Section VI ("Connection with other models"): equivalence of the critically damped LDHO
    kernel with the Matérn correlation function of order `ν = 3 / 2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09580

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped FourierTransform InnerProductSpace Real SchwartzMap

/-! ### 1. Exponential Improper Integrals and Even Fourier Splitting Helpers -/

private lemma integrableOn_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-a * τ)) (Ioi (0 : ℝ)) := by
  have h := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ Real.exp (-x)) 0 ha).mpr (by simpa using integrableOn_exp_neg_Ioi (0 : ℝ))
  simpa [neg_mul] using h

private lemma integrableOn_cexp_neg_mul {c : ℂ} (hc : 0 < c.re) :
    IntegrableOn (fun τ : ℝ ↦ Complex.exp (-c * (τ : ℂ))) (Ioi (0 : ℝ)) := by
  refine (integrableOn_exp_neg_mul hc).mono' (by fun_prop) (.of_forall fun τ ↦ ?_)
  simp [Complex.norm_exp, Complex.mul_re]

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun τ : ℝ ↦ Real.exp (-a * τ)) atTop (𝓝 0) :=
  (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).congr fun τ ↦ by
    simp [neg_mul]

private lemma tendsto_mul_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun τ : ℝ ↦ τ * Real.exp (-a * τ)) atTop (𝓝 0) := by
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop ha)).div_const a
  rw [zero_div] at h1
  refine h1.congr fun τ ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [pow_one, mul_div_right_comm, mul_div_cancel_left₀ _ ha.ne', neg_mul]

private lemma integral_Ioi_cexp_neg_mul {c : ℂ} (hc : 0 < c.re) :
    ∫ τ in Ioi (0 : ℝ), Complex.exp (-c * (τ : ℂ)) = c⁻¹ := by
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
  let F : ℝ → ℂ := fun τ ↦ -c⁻¹ * Complex.exp (-c * (τ : ℂ))
  have hderiv : ∀ τ ∈ Ici (0 : ℝ), HasDerivAt F (Complex.exp (-c * (τ : ℂ))) τ := fun τ _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -c * (s : ℂ)) (-c) τ := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-c)
    refine (hlin.cexp.const_mul (-c⁻¹)).congr_deriv ?_
    calc -c⁻¹ * (Complex.exp (-c * (τ : ℂ)) * -c)
        = (c⁻¹ * c) * Complex.exp (-c * (τ : ℂ)) := by ring
      _ = Complex.exp (-c * (τ : ℂ)) := by rw [inv_mul_cancel₀ hc0, one_mul]
  have htend : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h0 : Tendsto (fun τ : ℝ ↦ ‖-c⁻¹‖ * Real.exp (-c.re * τ)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_atTop hc).const_mul ‖-c⁻¹‖
    refine h0.congr fun τ ↦ ?_
    simp [F, Complex.norm_exp, Complex.mul_re]
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    hderiv (integrableOn_cexp_neg_mul hc) htend]
  simp [F]

private lemma integrableOn_mul_cexp_neg_mul {c : ℂ} (hc : 0 < c.re) :
    IntegrableOn (fun τ : ℝ ↦ (τ : ℂ) * Complex.exp (-c * (τ : ℂ))) (Ioi (0 : ℝ)) := by
  have hhalf : 0 < c.re / 2 := half_pos hc
  refine ((integrableOn_exp_neg_mul hhalf).const_mul (2 / c.re)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le, Complex.norm_exp, neg_mul,
    Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hle : (c.re / 2) * τ ≤ Real.exp (c.re / 2 * τ) := by
    linarith [Real.add_one_le_exp (c.re / 2 * τ)]
  have h1 : (c.re / 2) * τ * Real.exp (-c.re * τ) ≤ Real.exp (-(c.re / 2) * τ) := by
    calc (c.re / 2) * τ * Real.exp (-c.re * τ)
        ≤ Real.exp (c.re / 2 * τ) * Real.exp (-c.re * τ) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
      _ = Real.exp (-(c.re / 2) * τ) := by rw [← Real.exp_add]; congr 1; ring
  calc τ * Real.exp (-(c.re * τ))
      = (2 / c.re) * ((c.re / 2) * τ * Real.exp (-c.re * τ)) := by
          field_simp [hc.ne']
    _ ≤ (2 / c.re) * Real.exp (-(c.re / 2) * τ) := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma integral_Ioi_mul_cexp_neg_mul {c : ℂ} (hc : 0 < c.re) :
    ∫ τ in Ioi (0 : ℝ), (τ : ℂ) * Complex.exp (-c * (τ : ℂ)) = c⁻¹ ^ 2 := by
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
  let G : ℝ → ℂ := fun τ ↦ (-c⁻¹ * (τ : ℂ) - c⁻¹ ^ 2) * Complex.exp (-c * (τ : ℂ))
  have hderiv : ∀ τ ∈ Ici (0 : ℝ), HasDerivAt G ((τ : ℂ) * Complex.exp (-c * (τ : ℂ))) τ :=
    fun τ _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -c⁻¹ * (s : ℂ) - c⁻¹ ^ 2) (-c⁻¹) τ := by
        simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (-c⁻¹)).sub_const (c⁻¹ ^ 2)
      have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-c * (s : ℂ)))
          (Complex.exp (-c * (τ : ℂ)) * -c) τ := by
        simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (-c)).cexp
      refine (h1.mul h2).congr_deriv ?_
      have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc0
      calc (-c⁻¹) * Complex.exp (-c * (τ : ℂ)) +
            (-c⁻¹ * (τ : ℂ) - c⁻¹ ^ 2) * (Complex.exp (-c * (τ : ℂ)) * -c)
          = ((c⁻¹ * c - 1) * c⁻¹ + (c⁻¹ * c) * (τ : ℂ)) * Complex.exp (-c * (τ : ℂ)) := by ring
        _ = (τ : ℂ) * Complex.exp (-c * (τ : ℂ)) := by rw [hcc]; ring
  have htend : Tendsto G atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun τ : ℝ ↦
        ‖c⁻¹‖ * (τ * Real.exp (-c.re * τ)) + ‖c⁻¹ ^ 2‖ * Real.exp (-c.re * τ)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_mul_exp_neg_mul_atTop hc).const_mul ‖c⁻¹‖).add
          ((tendsto_exp_neg_mul_atTop hc).const_mul ‖c⁻¹ ^ 2‖)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨0, fun τ hτ ↦ ?_⟩)
    dsimp only [G]
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    calc ‖-c⁻¹ * (τ : ℂ) - c⁻¹ ^ 2‖ * Real.exp (-c.re * τ)
        ≤ (‖-c⁻¹ * (τ : ℂ)‖ + ‖c⁻¹ ^ 2‖) * Real.exp (-c.re * τ) :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_nonneg _)
      _ = ‖c⁻¹‖ * (τ * Real.exp (-c.re * τ)) + ‖c⁻¹ ^ 2‖ * Real.exp (-c.re * τ) := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ]; ring
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    hderiv (integrableOn_mul_cexp_neg_mul hc) htend]
  simp [G]

private lemma integrable_of_even_integrableOn {f : ℝ → ℝ}
    (heven : ∀ τ, f (-τ) = f τ) (hIoi : IntegrableOn f (Ioi 0)) : Integrable f := by
  have hIic : IntegrableOn f (Iic 0) := by
    have hIio : IntegrableOn f (Iio 0) := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ)) (f := f)
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Iio (0 : ℝ) := by ext τ; simp
      rw [hpre] at hmp
      exact (hmp.mpr hIoi).congr_fun (fun τ _ ↦ heven τ) measurableSet_Iio
    exact (integrableOn_Iic_iff_integrableOn_Iio (f := f) (b := 0)).mpr hIio
  exact integrableOn_univ.mp <| (Iic_union_Ioi (a := (0 : ℝ))) ▸ hIic.union hIoi

private lemma fourierPhys_of_even_integrableOn {f : ℝ → ℝ}
    (heven : ∀ τ, f (-τ) = f τ) (hIoi : IntegrableOn f (Ioi 0)) (ω : ℝ) :
    MeasureTheory.fourierPhys (fun τ : ℝ ↦ (f τ : ℂ)) ω =
      (∫ τ in Ioi (0 : ℝ), Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * (f τ : ℂ)) +
        ∫ τ in Ioi (0 : ℝ), Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (f τ : ℂ) := by
  have hf_int : Integrable (fun τ : ℝ ↦ (f τ : ℂ)) :=
    (integrable_of_even_integrableOn heven hIoi).ofReal
  have hint_all :
      Integrable (fun τ : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * (f τ : ℂ)) :=
    Integrable.bdd_mul (c := 1) hf_int (by fun_prop) (.of_forall fun τ ↦ by
      rw [show -Complex.I * (ω : ℂ) * (τ : ℂ) = ((-(ω * τ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  have heq_in :
      (∫ τ : ℝ, Complex.exp (-Complex.I * (⟪τ, ω⟫_ℝ : ℂ)) * (f τ : ℂ)) =
        ∫ τ : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * (f τ : ℂ) :=
    integral_congr_ae (.of_forall fun τ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]; ring_nf)
  have hsplit :
      (∫ τ : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * (f τ : ℂ)) =
        (∫ τ in Ioi (0 : ℝ), Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * (f τ : ℂ)) +
          ∫ τ in Iic (0 : ℝ), Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * (f τ : ℂ) := by
    rw [← integral_add_compl measurableSet_Ioi hint_all, compl_Ioi]
  have hIic :
      (∫ τ in Iic (0 : ℝ), Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * (f τ : ℂ)) =
        ∫ τ in Ioi (0 : ℝ), Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (f τ : ℂ) := by
    let F : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f t : ℂ)
    have hneg_fn :
        (fun τ : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) * (f τ : ℂ)) =
          fun τ : ℝ ↦ F (-τ) := by
      ext τ; dsimp only [F]; rw [heven τ]; push_cast; ring_nf
    rw [hneg_fn, ← neg_zero, integral_comp_neg_Iic]
    simp [F]
  rw [MeasureTheory.fourierPhys_apply, heq_in, hsplit, hIic]

private lemma ldhoDenom_ne {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc) (ξ : ℝ) :
    (((ω₀ ^ 2 - ξ ^ 2 : ℝ) : ℂ) + Complex.I * ((ξ / τc : ℝ) : ℂ)) ≠ 0 := by
  intro hz
  have him : ξ / τc = 0 := by simpa [-Complex.ofReal_pow] using congrArg Complex.im hz
  have hξ : ξ = 0 := (div_eq_zero_iff.mp him).resolve_right hτc.ne'
  subst hξ
  have hre : ω₀ ^ 2 = 0 := by simpa [-Complex.ofReal_pow] using congrArg Complex.re hz
  exact hω₀.ne' (sq_eq_zero_iff.mp hre)

private lemma ofReal_add_I_mul_ofReal_mul (u v x y : ℝ) :
    ((u : ℂ) + Complex.I * (v : ℂ)) * ((x : ℂ) + Complex.I * (y : ℂ)) =
      ((u * x - v * y : ℝ) : ℂ) + Complex.I * ((u * y + v * x : ℝ) : ℂ) := by
  push_cast
  calc ((u : ℂ) + Complex.I * v) * (x + Complex.I * y)
      = u * x + Complex.I * (u * y + v * x) + Complex.I ^ 2 * (v * y) := by ring
    _ = (u * x - v * y) + Complex.I * (u * y + v * x) := by rw [Complex.I_sq]; ring

private lemma ofReal_add_I_mul_ofReal_add (u v x y : ℝ) :
    ((u : ℂ) + Complex.I * (v : ℂ)) + ((x : ℂ) + Complex.I * (y : ℂ)) =
      ((u + x : ℝ) : ℂ) + Complex.I * ((v + y : ℝ) : ℂ) := by
  push_cast; ring

private lemma ldho_spectral_recombine {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc) (σ ω : ℝ) :
    ((σ ^ 2 / (2 * ω₀ ^ 2 * τc) : ℝ) : ℂ) *
        ((((1 / τc : ℝ) : ℂ) + Complex.I * (ω : ℂ)) /
            (((ω₀ ^ 2 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((ω / τc : ℝ) : ℂ)) +
          (((1 / τc : ℝ) : ℂ) + Complex.I * ((-ω : ℝ) : ℂ)) /
            (((ω₀ ^ 2 - (-ω) ^ 2 : ℝ) : ℂ) + Complex.I * (((-ω) / τc : ℝ) : ℂ))) =
      (ldhoSpectral σ ω₀ τc ω : ℂ) := by
  have hd1 := ldhoDenom_ne hω₀ hτc ω
  have hd2 := ldhoDenom_ne hω₀ hτc (-ω)
  rw [div_add_div _ _ hd1 hd2, ldhoSpectral_apply]
  have hden_r : τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 + ω ^ 2 ≠ 0 := (ldhoSpectralDenom_pos hω₀ hτc ω).ne'
  have hden_prod :
      ((((ω₀ ^ 2 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((ω / τc : ℝ) : ℂ)) *
        (((ω₀ ^ 2 - (-ω) ^ 2 : ℝ) : ℂ) + Complex.I * (((-ω) / τc : ℝ) : ℂ))) =
        (((τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 + ω ^ 2) / τc ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_add_I_mul_ofReal_mul]
    have him : (ω₀ ^ 2 - ω ^ 2) * ((-ω) / τc) + (ω / τc) * (ω₀ ^ 2 - (-ω) ^ 2) = 0 := by
      field_simp [hτc.ne']; ring
    have hre : (ω₀ ^ 2 - ω ^ 2) * (ω₀ ^ 2 - (-ω) ^ 2) - (ω / τc) * ((-ω) / τc) =
        (τc ^ 2 * (ω ^ 2 - ω₀ ^ 2) ^ 2 + ω ^ 2) / τc ^ 2 := by
      field_simp [hτc.ne']; ring
    rw [him, hre, Complex.ofReal_zero, mul_zero, add_zero]
  have hnum :
      ((((1 / τc : ℝ) : ℂ) + Complex.I * (ω : ℂ)) *
          (((ω₀ ^ 2 - (-ω) ^ 2 : ℝ) : ℂ) + Complex.I * (((-ω) / τc : ℝ) : ℂ)) +
        (((ω₀ ^ 2 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((ω / τc : ℝ) : ℂ)) *
          (((1 / τc : ℝ) : ℂ) + Complex.I * ((-ω : ℝ) : ℂ))) =
        ((2 * ω₀ ^ 2 / τc : ℝ) : ℂ) := by
    rw [ofReal_add_I_mul_ofReal_mul, ofReal_add_I_mul_ofReal_mul, ofReal_add_I_mul_ofReal_add]
    have him : ((1 / τc) * ((-ω) / τc) + ω * (ω₀ ^ 2 - (-ω) ^ 2)) +
        ((ω₀ ^ 2 - ω ^ 2) * (-ω) + (ω / τc) * (1 / τc)) = 0 := by
      field_simp [hτc.ne']; ring
    have hre : ((1 / τc) * (ω₀ ^ 2 - (-ω) ^ 2) - ω * ((-ω) / τc)) +
        ((ω₀ ^ 2 - ω ^ 2) * (1 / τc) - (ω / τc) * (-ω)) = 2 * ω₀ ^ 2 / τc := by
      field_simp [hτc.ne']; ring
    rw [him, hre, Complex.ofReal_zero, mul_zero, add_zero]
  rw [hden_prod, hnum]
  simp only [← Complex.ofReal_div, ← Complex.ofReal_mul]
  congr 1
  field_simp [hω₀.ne', hτc.ne', hden_r]

private lemma fourierPhys_of_Ioi_ldho {f : ℝ → ℝ} {σ ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (heven : ∀ τ, f (-τ) = f τ) (hint : Integrable f)
    (hIoi : ∀ ξ : ℝ,
      (∫ τ in Ioi (0 : ℝ), Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)) * (f τ : ℂ)) =
        ((σ ^ 2 / (2 * ω₀ ^ 2 * τc) : ℝ) : ℂ) *
          ((((1 / τc : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) /
            (((ω₀ ^ 2 - ξ ^ 2 : ℝ) : ℂ) + Complex.I * ((ξ / τc : ℝ) : ℂ))))
    (ω : ℝ) :
    MeasureTheory.fourierPhys (fun τ : ℝ ↦ (f τ : ℂ)) ω = (ldhoSpectral σ ω₀ τc ω : ℂ) := by
  rw [fourierPhys_of_even_integrableOn heven hint.integrableOn]
  have h2 :
      (∫ τ in Ioi (0 : ℝ), Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (f τ : ℂ)) =
        ∫ τ in Ioi (0 : ℝ),
          Complex.exp (-Complex.I * ((-ω : ℝ) : ℂ) * (τ : ℂ)) * (f τ : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    push_cast; ring_nf
  rw [h2, hIoi ω, hIoi (-ω), ← mul_add]
  exact ldho_spectral_recombine hω₀ hτc σ ω

private lemma fourierPhysInv_ldhoSpectral_of_fourierPhys {f : ℝ → ℝ} {σ ω₀ τc : ℝ}
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (hcont : Continuous f) (hint : Integrable f)
    (hFT : ∀ ω : ℝ, MeasureTheory.fourierPhys (fun τ : ℝ ↦ (f τ : ℂ)) ω =
      (ldhoSpectral σ ω₀ τc ω : ℂ))
    (τ : ℝ) :
    MeasureTheory.fourierPhysInv (fun ω : ℝ ↦ (ldhoSpectral σ ω₀ τc ω : ℂ)) τ = (f τ : ℂ) := by
  have hFf_eq : MeasureTheory.fourierPhys (fun t : ℝ ↦ (f t : ℂ)) =
      fun ω : ℝ ↦ (ldhoSpectral σ ω₀ τc ω : ℂ) := funext hFT
  rw [← hFf_eq]
  exact MeasureTheory.fourierPhysInv_fourierPhys (Complex.continuous_ofReal.comp hcont)
    hint.ofReal (hFf_eq ▸ (integrable_ldhoSpectral σ hω₀ hτc).ofReal) τ

/-! ### 2. Underdamped Temporal LDHO Inversion (`1 / 2 < ω₀ τ_c`) -/

/-- Even symmetry of the underdamped temporal LDHO kernel `ldhoTemporalUnder`. -/
theorem ldhoTemporalUnder_neg (σ ω₀ τc τ : ℝ) :
    ldhoTemporalUnder σ ω₀ τc (-τ) = ldhoTemporalUnder σ ω₀ τc τ := by
  simp [ldhoTemporalUnder_apply]

/-- Continuity of the underdamped temporal LDHO kernel `τ ↦ ldhoTemporalUnder σ ω₀ τc τ`. -/
theorem continuous_ldhoTemporalUnder (σ ω₀ τc : ℝ) :
    Continuous (ldhoTemporalUnder σ ω₀ τc) := by
  rw [ldhoTemporalUnder_def]
  fun_prop

/-- Lebesgue integrability of the underdamped temporal LDHO kernel on `ℝ` for `0 < τ_c`. -/
theorem integrable_ldhoTemporalUnder (σ ω₀ : ℝ) {τc : ℝ} (hτc : 0 < τc) :
    Integrable (ldhoTemporalUnder σ ω₀ τc) := by
  refine integrable_of_even_integrableOn (ldhoTemporalUnder_neg σ ω₀ τc) ?_
  let a : ℝ := 1 / (2 * τc)
  have ha : 0 < a := by positivity
  let M : ℝ := |σ ^ 2 / (2 * ω₀ ^ 2 * τc)| * (1 + |2 * ldhoOmegaD ω₀ τc * τc|⁻¹)
  refine ((integrableOn_exp_neg_mul ha).const_mul M).mono'
    (continuous_ldhoTemporalUnder σ ω₀ τc).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
  rw [ldhoTemporalUnder_apply, abs_of_pos hτ, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), div_eq_mul_inv (Real.sin _)]
  have htri : |Real.cos (ldhoOmegaD ω₀ τc * τ) +
      Real.sin (ldhoOmegaD ω₀ τc * τ) * (2 * ldhoOmegaD ω₀ τc * τc)⁻¹| ≤
      1 + |2 * ldhoOmegaD ω₀ τc * τc|⁻¹ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_inv]
    have hsin := mul_le_mul_of_nonneg_right
      (Real.abs_sin_le_one (ldhoOmegaD ω₀ τc * τ)) (abs_nonneg (2 * ldhoOmegaD ω₀ τc * τc)⁻¹)
    rw [one_mul, abs_inv] at hsin
    linarith [Real.abs_cos_le_one (ldhoOmegaD ω₀ τc * τ), hsin]
  dsimp only [M, a]
  rw [show -τ / (2 * τc) = -(1 / (2 * τc)) * τ by ring]
  calc |σ ^ 2 / (2 * ω₀ ^ 2 * τc)| * Real.exp (-(1 / (2 * τc)) * τ) *
        |Real.cos (ldhoOmegaD ω₀ τc * τ) +
          Real.sin (ldhoOmegaD ω₀ τc * τ) * (2 * ldhoOmegaD ω₀ τc * τc)⁻¹|
      ≤ |σ ^ 2 / (2 * ω₀ ^ 2 * τc)| * Real.exp (-(1 / (2 * τc)) * τ) *
          (1 + |2 * ldhoOmegaD ω₀ τc * τc|⁻¹) := by gcongr
    _ = |σ ^ 2 / (2 * ω₀ ^ 2 * τc)| * (1 + |2 * ldhoOmegaD ω₀ τc * τc|⁻¹) *
          Real.exp (-(1 / (2 * τc)) * τ) := by ring

private lemma integral_Ioi_cexp_mul_ldhoTemporalUnder {ω₀ τc : ℝ} (σ : ℝ)
    (hτc : 0 < τc) (h : 1 / 2 < ω₀ * τc) (ξ : ℝ) :
    (∫ τ in Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)) * (ldhoTemporalUnder σ ω₀ τc τ : ℂ)) =
      ((σ ^ 2 / (2 * ω₀ ^ 2 * τc) : ℝ) : ℂ) *
        ((((1 / τc : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) /
          (((ω₀ ^ 2 - ξ ^ 2 : ℝ) : ℂ) + Complex.I * ((ξ / τc : ℝ) : ℂ))) := by
  have hω₀ : 0 < ω₀ := pos_of_mul_pos_left (by linarith) hτc.le
  set ωd := ldhoOmegaD ω₀ τc
  have hωd_pos : 0 < ωd := ldhoOmegaD_pos_of_underdamped hτc h
  have hωd_sq : ωd ^ 2 = ω₀ ^ 2 - 1 / (4 * τc ^ 2) := ldhoOmegaD_sq_of_underdamped hτc h
  let a : ℝ := 1 / (2 * τc)
  let c₁ : ℂ := (a : ℂ) + Complex.I * ((ξ - ωd : ℝ) : ℂ)
  let c₂ : ℂ := (a : ℂ) + Complex.I * ((ξ + ωd : ℝ) : ℂ)
  have hc₁ : 0 < c₁.re := by
    have hre : c₁.re = a := by simp [c₁]
    rw [hre]; positivity
  have hc₂ : 0 < c₂.re := by
    have hre : c₂.re = a := by simp [c₂]
    rw [hre]; positivity
  let k₁ : ℂ := ((1 / 2 : ℝ) : ℂ) + Complex.I * ((-1 / (4 * ωd * τc) : ℝ) : ℂ)
  let k₂ : ℂ := ((1 / 2 : ℝ) : ℂ) + Complex.I * ((1 / (4 * ωd * τc) : ℝ) : ℂ)
  have hωd_c : (ωd : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωd_pos.ne'
  have hτc_c : (τc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτc.ne'
  have hcongr :
      (∫ τ in Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)) * (ldhoTemporalUnder σ ω₀ τc τ : ℂ)) =
        ∫ τ in Ioi (0 : ℝ), ((σ ^ 2 / (2 * ω₀ ^ 2 * τc) : ℝ) : ℂ) *
          (k₁ * Complex.exp (-c₁ * (τ : ℂ)) + k₂ * Complex.exp (-c₂ * (τ : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    rw [ldhoTemporalUnder_apply, abs_of_pos hτ]
    have htrig : (Real.cos (ωd * τ) : ℂ) +
        (Real.sin (ωd * τ) : ℂ) / (2 * (ωd : ℂ) * (τc : ℂ)) =
        k₁ * Complex.exp (((ωd * τ : ℝ) : ℂ) * Complex.I) +
          k₂ * Complex.exp (((-(ωd * τ) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      dsimp only [k₁, k₂]
      push_cast
      field_simp [hωd_c, hτc_c]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hexp1 : Complex.exp (-c₁ * (τ : ℂ)) =
        Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)) * (Real.exp (-τ / (2 * τc)) : ℂ) *
          Complex.exp (((ωd * τ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; simp only [c₁, a]; push_cast; ring
    have hexp2 : Complex.exp (-c₂ * (τ : ℂ)) =
        Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)) * (Real.exp (-τ / (2 * τc)) : ℂ) *
          Complex.exp (((-(ωd * τ) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; simp only [c₂, a]; push_cast; ring
    rw [hexp1, hexp2]
    have hlhs : Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)) *
          ((σ ^ 2 / (2 * ω₀ ^ 2 * τc) * Real.exp (-τ / (2 * τc)) *
            (Real.cos (ωd * τ) + Real.sin (ωd * τ) / (2 * ωd * τc)) : ℝ) : ℂ) =
        ((σ ^ 2 / (2 * ω₀ ^ 2 * τc) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)) * (Real.exp (-τ / (2 * τc)) : ℂ) *
            ((Real.cos (ωd * τ) : ℂ) +
              (Real.sin (ωd * τ) : ℂ) / (2 * (ωd : ℂ) * (τc : ℂ)))) := by
      push_cast; ring
    change Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)) *
        ((σ ^ 2 / (2 * ω₀ ^ 2 * τc) * Real.exp (-τ / (2 * τc)) *
          (Real.cos (ωd * τ) + Real.sin (ωd * τ) / (2 * ωd * τc)) : ℝ) : ℂ) = _
    rw [hlhs, htrig]
    ring
  rw [hcongr, integral_const_mul, integral_add ((integrableOn_cexp_neg_mul hc₁).const_mul k₁)
      ((integrableOn_cexp_neg_mul hc₂).const_mul k₂), integral_const_mul, integral_const_mul,
    integral_Ioi_cexp_neg_mul hc₁, integral_Ioi_cexp_neg_mul hc₂]
  have hc₁_ne : c₁ ≠ 0 := fun h ↦ by simp [h] at hc₁
  have hc₂_ne : c₂ ≠ 0 := fun h ↦ by simp [h] at hc₂
  have hprod : c₁ * c₂ = (((ω₀ ^ 2 - ξ ^ 2 : ℝ) : ℂ) + Complex.I * ((ξ / τc : ℝ) : ℂ)) := by
    dsimp only [c₁, c₂]
    rw [ofReal_add_I_mul_ofReal_mul]
    have hre : a * a - (ξ - ωd) * (ξ + ωd) = ω₀ ^ 2 - ξ ^ 2 := by
      dsimp only [a]; ring_nf; rw [hωd_sq]; field_simp [hτc.ne']; ring
    have him : a * (ξ + ωd) + (ξ - ωd) * a = ξ / τc := by
      dsimp only [a]; field_simp [hτc.ne']; ring
    rw [hre, him]
  have hnum : k₁ * c₂ + c₁ * k₂ = ((1 / τc : ℝ) : ℂ) + Complex.I * (ξ : ℂ) := by
    dsimp only [k₁, k₂, c₁, c₂]
    rw [ofReal_add_I_mul_ofReal_mul, ofReal_add_I_mul_ofReal_mul, ofReal_add_I_mul_ofReal_add]
    have hre : ((1 / 2) * a - (-1 / (4 * ωd * τc)) * (ξ + ωd)) +
        (a * (1 / 2) - (ξ - ωd) * (1 / (4 * ωd * τc))) = 1 / τc := by
      dsimp only [a]; field_simp [hωd_pos.ne', hτc.ne']; ring
    have him : ((1 / 2) * (ξ + ωd) + (-1 / (4 * ωd * τc)) * a) +
        (a * (1 / (4 * ωd * τc)) + (ξ - ωd) * (1 / 2)) = ξ := by
      dsimp only [a]; field_simp [hωd_pos.ne', hτc.ne']; ring
    rw [hre, him]
  congr 1
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_add_div _ _ hc₁_ne hc₂_ne, hprod, hnum]

/-- Forward physics-normalized Fourier transform of the underdamped temporal LDHO kernel:
`𝓕_phys[C_under](ω) = ldhoSpectral σ ω₀ τ_c ω`. -/
theorem fourierPhys_ldhoTemporalUnder {ω₀ τc : ℝ} (σ : ℝ) (hτc : 0 < τc)
    (h : 1 / 2 < ω₀ * τc) (ω : ℝ) :
    MeasureTheory.fourierPhys (fun τ : ℝ ↦ (ldhoTemporalUnder σ ω₀ τc τ : ℂ)) ω =
      (ldhoSpectral σ ω₀ τc ω : ℂ) :=
  fourierPhys_of_Ioi_ldho (pos_of_mul_pos_left (by linarith) hτc.le) hτc
    (ldhoTemporalUnder_neg σ ω₀ τc) (integrable_ldhoTemporalUnder σ ω₀ hτc)
    (integral_Ioi_cexp_mul_ldhoTemporalUnder σ hτc h) ω

/-- Exact Fourier inversion of `ldhoSpectral` in the underdamped regime (`1 / 2 < ω₀ τ_c`). -/
theorem fourierPhysInv_ldhoSpectral_under {ω₀ τc : ℝ} (σ : ℝ) (hτc : 0 < τc)
    (h : 1 / 2 < ω₀ * τc) (τ : ℝ) :
    MeasureTheory.fourierPhysInv (fun ω : ℝ ↦ (ldhoSpectral σ ω₀ τc ω : ℂ)) τ =
      (ldhoTemporalUnder σ ω₀ τc τ : ℂ) :=
  fourierPhysInv_ldhoSpectral_of_fourierPhys (pos_of_mul_pos_left (by linarith) hτc.le) hτc
    (continuous_ldhoTemporalUnder σ ω₀ τc) (integrable_ldhoTemporalUnder σ ω₀ hτc)
    (fourierPhys_ldhoTemporalUnder σ hτc h) τ

/-! ### 3. Overdamped Temporal LDHO Inversion (`ω₀ τ_c < 1 / 2`) -/

/-- Even symmetry of the overdamped temporal LDHO kernel `ldhoTemporalOver`. -/
theorem ldhoTemporalOver_neg (σ ω₀ τc τ : ℝ) :
    ldhoTemporalOver σ ω₀ τc (-τ) = ldhoTemporalOver σ ω₀ τc τ := by
  simp [ldhoTemporalOver_apply]

/-- Continuity of the overdamped temporal LDHO kernel `τ ↦ ldhoTemporalOver σ ω₀ τc τ`. -/
theorem continuous_ldhoTemporalOver (σ ω₀ τc : ℝ) :
    Continuous (ldhoTemporalOver σ ω₀ τc) := by
  rw [ldhoTemporalOver_def]
  fun_prop

/-- Lebesgue integrability of the overdamped temporal LDHO kernel on `ℝ` for `0 < ω₀`, `0 < τ_c`,
and `ω₀ τ_c < 1 / 2`. -/
theorem integrable_ldhoTemporalOver (σ : ℝ) {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (h : ω₀ * τc < 1 / 2) : Integrable (ldhoTemporalOver σ ω₀ τc) := by
  refine integrable_of_even_integrableOn (ldhoTemporalOver_neg σ ω₀ τc) ?_
  have hs_int := integrableOn_exp_neg_mul (one_div_pos.mpr (ldhoTauSlow_pos hω₀ hτc h))
  have hf_int := integrableOn_exp_neg_mul (one_div_pos.mpr (ldhoTauFast_pos hω₀ hτc h))
  let cs : ℝ := σ ^ 2 / (4 * ω₀ ^ 2 * τc) / (ldhoOmegaD ω₀ τc * ldhoTauFast ω₀ τc)
  let cf : ℝ := σ ^ 2 / (4 * ω₀ ^ 2 * τc) / (ldhoOmegaD ω₀ τc * ldhoTauSlow ω₀ τc)
  refine IntegrableOn.congr_fun ((hs_int.const_mul cs).sub (hf_int.const_mul cf))
    (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi
  have hexps : -(1 / ldhoTauSlow ω₀ τc) * τ = -τ / ldhoTauSlow ω₀ τc := by ring
  have hexpf : -(1 / ldhoTauFast ω₀ τc) * τ = -τ / ldhoTauFast ω₀ τc := by ring
  rw [ldhoTemporalOver_def]
  dsimp only [Pi.sub_apply, cs, cf]
  rw [abs_of_pos hτ, hexps, hexpf]
  ring

private lemma integral_Ioi_cexp_mul_ldhoTemporalOver {ω₀ τc : ℝ} (σ : ℝ)
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (h : ω₀ * τc < 1 / 2) (ξ : ℝ) :
    (∫ τ in Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)) * (ldhoTemporalOver σ ω₀ τc τ : ℂ)) =
      ((σ ^ 2 / (2 * ω₀ ^ 2 * τc) : ℝ) : ℂ) *
        ((((1 / τc : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) /
          (((ω₀ ^ 2 - ξ ^ 2 : ℝ) : ℂ) + Complex.I * ((ξ / τc : ℝ) : ℂ))) := by
  set ωd := ldhoOmegaD ω₀ τc
  set τs := ldhoTauSlow ω₀ τc
  set τf := ldhoTauFast ω₀ τc
  have hωd_pos : 0 < ωd :=
    pos_of_mul_pos_right (two_mul_tauC_mul_ldhoOmegaD_pos hω₀ hτc h) (by positivity)
  have hωd_sq : ωd ^ 2 = 1 / (4 * τc ^ 2) - ω₀ ^ 2 := ldhoOmegaD_sq_of_overdamped hω₀ hτc h
  let cs : ℂ := ((1 / τs : ℝ) : ℂ) + Complex.I * (ξ : ℂ)
  let cf : ℂ := ((1 / τf : ℝ) : ℂ) + Complex.I * (ξ : ℂ)
  have hcs : 0 < cs.re := by
    have hre : cs.re = 1 / τs := by simp [cs]
    rw [hre]; exact one_div_pos.mpr (ldhoTauSlow_pos hω₀ hτc h)
  have hcf : 0 < cf.re := by
    have hre : cf.re = 1 / τf := by simp [cf]
    rw [hre]; exact one_div_pos.mpr (ldhoTauFast_pos hω₀ hτc h)
  let ks : ℂ := ((1 / (ωd * τf) : ℝ) : ℂ)
  let kf : ℂ := ((1 / (ωd * τs) : ℝ) : ℂ)
  have hcongr :
      (∫ τ in Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)) * (ldhoTemporalOver σ ω₀ τc τ : ℂ)) =
        ∫ τ in Ioi (0 : ℝ), ((σ ^ 2 / (4 * ω₀ ^ 2 * τc) : ℝ) : ℂ) *
          (ks * Complex.exp (-cs * (τ : ℂ)) - kf * Complex.exp (-cf * (τ : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    rw [ldhoTemporalOver_def]; dsimp only; rw [abs_of_pos hτ]
    have hes : Complex.exp (-cs * (τ : ℂ)) =
        Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)) * (Real.exp (-τ / τs) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; simp only [cs]; push_cast; ring
    have hef : Complex.exp (-cf * (τ : ℂ)) =
        Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)) * (Real.exp (-τ / τf) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; simp only [cf]; push_cast; ring
    rw [hes, hef]; dsimp only [ks, kf]; push_cast; ring
  rw [hcongr, integral_const_mul, integral_sub ((integrableOn_cexp_neg_mul hcs).const_mul ks)
      ((integrableOn_cexp_neg_mul hcf).const_mul kf), integral_const_mul, integral_const_mul,
    integral_Ioi_cexp_neg_mul hcs, integral_Ioi_cexp_neg_mul hcf]
  have hlt := two_mul_tauC_mul_ldhoOmegaD_lt_one hω₀ hτc h
  have hτs_def : τs = 2 * τc / (1 - 2 * τc * ωd) := ldhoTauSlow_apply ω₀ τc
  have hτf_def : τf = 2 * τc / (1 + 2 * τc * ωd) := ldhoTauFast_apply ω₀ τc
  have hb1 : 1 - 2 * τc * ωd ≠ 0 := by linarith
  have hb2 : 1 + 2 * τc * ωd ≠ 0 := by linarith [mul_pos hτc hωd_pos]
  have hcs_ne : cs ≠ 0 := fun h ↦ by simp [h] at hcs
  have hcf_ne : cf ≠ 0 := fun h ↦ by simp [h] at hcf
  have hτs_inv : 1 / τs = 1 / (2 * τc) - ωd := by
    rw [hτs_def]; field_simp [hτc.ne', hb1]
  have hτf_inv : 1 / τf = 1 / (2 * τc) + ωd := by
    rw [hτf_def]; field_simp [hτc.ne', hb2]
  have hprod : cs * cf = (((ω₀ ^ 2 - ξ ^ 2 : ℝ) : ℂ) + Complex.I * ((ξ / τc : ℝ) : ℂ)) := by
    dsimp only [cs, cf]
    rw [ofReal_add_I_mul_ofReal_mul]
    have hre : (1 / τs) * (1 / τf) - ξ * ξ = ω₀ ^ 2 - ξ ^ 2 := by
      rw [hτs_inv, hτf_inv]; field_simp [hτc.ne']; ring_nf; rw [hωd_sq]; field_simp [hτc.ne']
      ring
    have him : (1 / τs) * ξ + ξ * (1 / τf) = ξ / τc := by
      rw [hτs_inv, hτf_inv]; field_simp [hτc.ne']; ring
    rw [hre, him]
  have hnum : ks * cf - cs * kf = 2 * (((1 / τc : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) := by
    dsimp only [ks, kf, cs, cf]
    have hks_re : (1 / (ωd * τf)) * (1 / τf) - (1 / τs) * (1 / (ωd * τs)) = 2 * (1 / τc) := by
      rw [hτs_inv, hτf_inv, show 1 / (ωd * τf) = (1 / τf) / ωd by ring,
        show 1 / (ωd * τs) = (1 / τs) / ωd by ring, hτs_inv, hτf_inv]
      field_simp [hωd_pos.ne', hτc.ne']; ring
    have hks_im : (1 / (ωd * τf)) * ξ - ξ * (1 / (ωd * τs)) = 2 * ξ := by
      rw [show 1 / (ωd * τf) = (1 / τf) / ωd by ring,
        show 1 / (ωd * τs) = (1 / τs) / ωd by ring, hτs_inv, hτf_inv]
      field_simp [hωd_pos.ne', hτc.ne']; ring
    calc ((1 / (ωd * τf) : ℝ) : ℂ) * (((1 / τf : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) -
          (((1 / τs : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) * ((1 / (ωd * τs) : ℝ) : ℂ)
        = (((1 / (ωd * τf)) * (1 / τf) - (1 / τs) * (1 / (ωd * τs)) : ℝ) : ℂ) +
            Complex.I * (((1 / (ωd * τf)) * ξ - ξ * (1 / (ωd * τs)) : ℝ) : ℂ) := by
          push_cast; ring
      _ = 2 * (((1 / τc : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) := by
          rw [hks_re, hks_im]; push_cast; ring
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_sub_div _ _ hcs_ne hcf_ne, hprod, hnum,
    mul_div_assoc', ← mul_assoc]
  push_cast; ring

/-- Forward physics-normalized Fourier transform of the overdamped temporal LDHO kernel:
`𝓕_phys[C_over](ω) = ldhoSpectral σ ω₀ τ_c ω`. -/
theorem fourierPhys_ldhoTemporalOver {ω₀ τc : ℝ} (σ : ℝ) (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (h : ω₀ * τc < 1 / 2) (ω : ℝ) :
    MeasureTheory.fourierPhys (fun τ : ℝ ↦ (ldhoTemporalOver σ ω₀ τc τ : ℂ)) ω =
      (ldhoSpectral σ ω₀ τc ω : ℂ) :=
  fourierPhys_of_Ioi_ldho hω₀ hτc (ldhoTemporalOver_neg σ ω₀ τc)
    (integrable_ldhoTemporalOver σ hω₀ hτc h)
    (integral_Ioi_cexp_mul_ldhoTemporalOver σ hω₀ hτc h) ω

/-- Exact Fourier inversion of `ldhoSpectral` in the overdamped regime (`ω₀ τ_c < 1 / 2`). -/
theorem fourierPhysInv_ldhoSpectral_over {ω₀ τc : ℝ} (σ : ℝ) (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (h : ω₀ * τc < 1 / 2) (τ : ℝ) :
    MeasureTheory.fourierPhysInv (fun ω : ℝ ↦ (ldhoSpectral σ ω₀ τc ω : ℂ)) τ =
      (ldhoTemporalOver σ ω₀ τc τ : ℂ) :=
  fourierPhysInv_ldhoSpectral_of_fourierPhys hω₀ hτc (continuous_ldhoTemporalOver σ ω₀ τc)
    (integrable_ldhoTemporalOver σ hω₀ hτc h) (fourierPhys_ldhoTemporalOver σ hω₀ hτc h) τ

/-! ### 4. Critically Damped Temporal LDHO Inversion (`ω₀ τ_c = 1 / 2`) -/

/-- Even symmetry of the critically damped temporal LDHO kernel `ldhoTemporalCrit`. -/
theorem ldhoTemporalCrit_neg (σ ω₀ τc τ : ℝ) :
    ldhoTemporalCrit σ ω₀ τc (-τ) = ldhoTemporalCrit σ ω₀ τc τ := by
  simp [ldhoTemporalCrit_apply]

/-- Continuity of the critically damped temporal LDHO kernel `τ ↦ ldhoTemporalCrit σ ω₀ τc τ`. -/
theorem continuous_ldhoTemporalCrit (σ ω₀ τc : ℝ) :
    Continuous (ldhoTemporalCrit σ ω₀ τc) := by
  rw [ldhoTemporalCrit_def]
  fun_prop

/-- Lebesgue integrability of the critically damped temporal LDHO kernel on `ℝ` for `0 < τ_c`. -/
theorem integrable_ldhoTemporalCrit (σ ω₀ : ℝ) {τc : ℝ} (hτc : 0 < τc) :
    Integrable (ldhoTemporalCrit σ ω₀ τc) := by
  refine integrable_of_even_integrableOn (ldhoTemporalCrit_neg σ ω₀ τc) ?_
  let a : ℝ := 1 / (2 * τc)
  have ha : 0 < a := by positivity
  have h1 : IntegrableOn (fun τ : ℝ ↦ τ * Real.exp (-a * τ)) (Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_mul_cexp_neg_mul (c := (a : ℂ)) ha).re
      (fun τ _ ↦ by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
          ← Complex.ofReal_mul]
        exact Complex.ofReal_re _)
      measurableSet_Ioi
  refine IntegrableOn.congr_fun
    (((integrableOn_exp_neg_mul ha).add (h1.const_mul a)).const_mul (σ ^ 2 / (2 * ω₀ ^ 2 * τc)))
    (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi
  have hexp : -a * τ = -τ / (2 * τc) := by dsimp only [a]; ring
  rw [ldhoTemporalCrit_apply, abs_of_pos hτ]
  simp only [Pi.add_apply]
  rw [hexp]
  dsimp only [a]
  ring

private lemma integral_Ioi_cexp_mul_ldhoTemporalCrit {ω₀ τc : ℝ} (σ : ℝ)
    (hτc : 0 < τc) (h : ω₀ * τc = 1 / 2) (ξ : ℝ) :
    (∫ τ in Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)) * (ldhoTemporalCrit σ ω₀ τc τ : ℂ)) =
      ((σ ^ 2 / (2 * ω₀ ^ 2 * τc) : ℝ) : ℂ) *
        ((((1 / τc : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) /
          (((ω₀ ^ 2 - ξ ^ 2 : ℝ) : ℂ) + Complex.I * ((ξ / τc : ℝ) : ℂ))) := by
  have hω₀ : 0 < ω₀ := pos_of_mul_pos_left (by linarith) hτc.le
  have hω₀_eq : ω₀ = 1 / (2 * τc) := by rw [eq_div_iff (by positivity : 2 * τc ≠ 0)]; linarith
  let a : ℝ := 1 / (2 * τc)
  have ha : 0 < a := by positivity
  let c : ℂ := (a : ℂ) + Complex.I * (ξ : ℂ)
  have hc : 0 < c.re := by simpa [c] using ha
  have hcongr :
      (∫ τ in Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)) * (ldhoTemporalCrit σ ω₀ τc τ : ℂ)) =
        ∫ τ in Ioi (0 : ℝ), ((σ ^ 2 / (2 * ω₀ ^ 2 * τc) : ℝ) : ℂ) *
          (Complex.exp (-c * (τ : ℂ)) + (a : ℂ) * ((τ : ℂ) * Complex.exp (-c * (τ : ℂ)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    rw [ldhoTemporalCrit_apply, abs_of_pos hτ]
    have hexp : Complex.exp (-c * (τ : ℂ)) =
        Complex.exp (-Complex.I * (ξ : ℂ) * (τ : ℂ)) * (Real.exp (-τ / (2 * τc)) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; simp only [c, a]; push_cast; ring
    rw [hexp]; dsimp only [a]; push_cast; ring
  rw [hcongr, integral_const_mul, integral_add (integrableOn_cexp_neg_mul hc)
      ((integrableOn_mul_cexp_neg_mul hc).const_mul (a : ℂ)), integral_const_mul,
    integral_Ioi_cexp_neg_mul hc, integral_Ioi_mul_cexp_neg_mul hc]
  have hc_ne : c ≠ 0 := fun hz ↦ by simp [hz] at hc
  have hc_sq : c ^ 2 = (((ω₀ ^ 2 - ξ ^ 2 : ℝ) : ℂ) + Complex.I * ((ξ / τc : ℝ) : ℂ)) := by
    dsimp only [c]
    rw [pow_two, ofReal_add_I_mul_ofReal_mul]
    have hre : a * a - ξ * ξ = ω₀ ^ 2 - ξ ^ 2 := by
      dsimp only [a]; rw [hω₀_eq]; field_simp [hτc.ne']
    have him : a * ξ + ξ * a = ξ / τc := by
      dsimp only [a]; field_simp [hτc.ne']; ring
    rw [hre, him]
  have hc_num : c + (a : ℂ) = ((1 / τc : ℝ) : ℂ) + Complex.I * (ξ : ℂ) := by
    dsimp only [c]
    have ha_sum : (a : ℂ) + (a : ℂ) = ((1 / τc : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add]; congr 1; dsimp only [a]; field_simp [hτc.ne']; ring
    rw [add_right_comm, ha_sum]
  congr 1
  rw [show c⁻¹ + (a : ℂ) * c⁻¹ ^ 2 = (c + (a : ℂ)) / c ^ 2 from by field_simp [hc_ne],
    hc_sq, hc_num]

/-- Forward physics-normalized Fourier transform of the critically damped temporal LDHO kernel:
`𝓕_phys[C_crit](ω) = ldhoSpectral σ ω₀ τ_c ω`. -/
theorem fourierPhys_ldhoTemporalCrit {ω₀ τc : ℝ} (σ : ℝ) (hτc : 0 < τc)
    (h : ω₀ * τc = 1 / 2) (ω : ℝ) :
    MeasureTheory.fourierPhys (fun τ : ℝ ↦ (ldhoTemporalCrit σ ω₀ τc τ : ℂ)) ω =
      (ldhoSpectral σ ω₀ τc ω : ℂ) :=
  fourierPhys_of_Ioi_ldho (pos_of_mul_pos_left (by linarith) hτc.le) hτc
    (ldhoTemporalCrit_neg σ ω₀ τc) (integrable_ldhoTemporalCrit σ ω₀ hτc)
    (integral_Ioi_cexp_mul_ldhoTemporalCrit σ hτc h) ω

/-- Exact Fourier inversion of `ldhoSpectral` at critical damping (`ω₀ τ_c = 1 / 2`). -/
theorem fourierPhysInv_ldhoSpectral_crit {ω₀ τc : ℝ} (σ : ℝ) (hτc : 0 < τc)
    (h : ω₀ * τc = 1 / 2) (τ : ℝ) :
    MeasureTheory.fourierPhysInv (fun ω : ℝ ↦ (ldhoSpectral σ ω₀ τc ω : ℂ)) τ =
      (ldhoTemporalCrit σ ω₀ τc τ : ℂ) :=
  fourierPhysInv_ldhoSpectral_of_fourierPhys (pos_of_mul_pos_left (by linarith) hτc.le) hτc
    (continuous_ldhoTemporalCrit σ ω₀ τc) (integrable_ldhoTemporalCrit σ ω₀ hτc)
    (fourierPhys_ldhoTemporalCrit σ hτc h) τ

/-! ### 5. Positive Definiteness, Green's ODE, Exponential Difference, and Matérn `3/2` -/

private lemma isCovarianceKernel_of_fourierPhysInv {C : ℝ → ℝ} {σ ω₀ τc : ℝ}
    (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (hIFT : ∀ τ : ℝ, MeasureTheory.fourierPhysInv (fun ω : ℝ ↦ (ldhoSpectral σ ω₀ τc ω : ℂ)) τ =
      (C τ : ℂ)) :
    ProbabilityTheory.IsCovarianceKernel (stationaryLagKernel C) := by
  have hpd := (MeasureTheory.isPositiveDefiniteSub_fourierPhysInv_of_nonneg (E := ℝ)
    (ldhoSpectral_nonneg σ ω₀ τc) (integrable_ldhoSpectral σ hω₀ hτc)).re
  simp_rw [hIFT, Complex.ofReal_re] at hpd
  have heven : ∀ τ : ℝ, C (-τ) = C τ := fun τ ↦ by
    have h := hpd.map_neg τ
    rw [Complex.conj_ofReal] at h
    exact Complex.ofReal_injective h
  exact (isNonnegDefinite_iff_isCovarianceKernel (fun a b ↦ by
    rw [stationaryLagKernel_apply, stationaryLagKernel_apply, ← heven (b - a), neg_sub])).mp
    ((isNonnegDefinite_stationaryLagKernel_iff heven).mpr hpd)

private lemma isPosDefinite_of_fourierPhysInv {C : ℝ → ℝ} {σ ω₀ τc : ℝ}
    (hσ : σ ≠ 0) (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (hIFT : ∀ τ : ℝ, MeasureTheory.fourierPhysInv (fun ω : ℝ ↦ (ldhoSpectral σ ω₀ τc ω : ℂ)) τ =
      (C τ : ℂ)) :
    IsPosDefinite (stationaryLagKernel C) := by
  have hspd := (MeasureTheory.isStrictlyPositiveDefiniteSub_fourierPhysInv_of_nonneg (E := ℝ)
    (ldhoSpectral_nonneg σ ω₀ τc) (integrable_ldhoSpectral σ hω₀ hτc)
    (continuous_ldhoSpectral σ hω₀ hτc) ⟨0, ldhoSpectral_pos hσ hω₀ hτc 0⟩).re
  simp_rw [hIFT, Complex.ofReal_re] at hspd
  have heven : ∀ τ : ℝ, C (-τ) = C τ := fun τ ↦ by
    have h := hspd.isPositiveDefiniteSub.map_neg τ
    rw [Complex.conj_ofReal] at h
    exact Complex.ofReal_injective h
  exact (isPosDefinite_stationaryLagKernel_iff heven).mpr hspd

private lemma greens_ode_of_fourierPhysInv {C : ℝ → ℝ} {σ ω₀ τc : ℝ}
    (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (hIFT : ∀ τ : ℝ, MeasureTheory.fourierPhysInv (fun ω : ℝ ↦ (ldhoSpectral σ ω₀ τc ω : ℂ)) τ =
      (C τ : ℂ))
    (φ : 𝓢(ℝ, ℝ)) :
    ∫ τ : ℝ, C τ * evenGenerativeODEOp 2 (ldhoODECoeffs ω₀ τc) φ τ = (σ / τc) ^ 2 * φ 0 := by
  have hpoly_int : Integrable (fun ω : ℝ ↦ (evenCharPoly 2 (ldhoODECoeffs ω₀ τc) ω)⁻¹) := by
    have heq : (fun ω : ℝ ↦ (evenCharPoly 2 (ldhoODECoeffs ω₀ τc) ω)⁻¹) =
        ldhoSpectral τc ω₀ τc := by
      ext ω
      rw [← one_div, ← one_pow 2, ldhoSpectralEta_eq_div_evenCharPoly hτc.ne',
        ldhoSpectralEta_eq_ldhoSpectral, one_mul]
    exact heq ▸ integrable_ldhoSpectral τc hω₀ hτc
  obtain ⟨_, _, hGode⟩ := evenGenerativeODEOp_greens_function 2 (ldhoODECoeffs ω₀ τc)
    (evenCharPoly_ldhoODECoeffs_pos hω₀ hτc) hpoly_int
  have hC_eq : ∀ τ : ℝ, C τ = (σ / τc) ^ 2 *
      (MeasureTheory.fourierPhysInv
        (fun ω : ℝ ↦ (((evenCharPoly 2 (ldhoODECoeffs ω₀ τc) ω)⁻¹ : ℝ) : ℂ)) τ).re := by
    intro τ
    have hspec : (fun ω : ℝ ↦ (ldhoSpectral σ ω₀ τc ω : ℂ)) =
        (((σ / τc) ^ 2 : ℝ) : ℂ) •
          fun ω : ℝ ↦ (((evenCharPoly 2 (ldhoODECoeffs ω₀ τc) ω)⁻¹ : ℝ) : ℂ) := by
      ext ω
      rw [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
      congr 1
      rw [ldhoSpectral_apply, ← tauC_sq_mul_evenCharPoly_ldhoODECoeffs hτc.ne']
      field_simp [hτc.ne']
    have hift := hIFT τ
    rw [hspec, MeasureTheory.fourierPhysInv_smul] at hift
    have hre := congrArg Complex.re hift
    rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hre
    exact hre.symm
  have hpt : (fun τ : ℝ ↦ C τ * evenGenerativeODEOp 2 (ldhoODECoeffs ω₀ τc) φ τ) =
      fun τ : ℝ ↦ (σ / τc) ^ 2 *
        ((MeasureTheory.fourierPhysInv
            (fun ω : ℝ ↦ (((evenCharPoly 2 (ldhoODECoeffs ω₀ τc) ω)⁻¹ : ℝ) : ℂ)) τ).re *
          evenGenerativeODEOp 2 (ldhoODECoeffs ω₀ τc) φ τ) := by
    ext τ; rw [hC_eq τ, mul_assoc]
  rw [hpt, integral_const_mul, hGode φ]

/-- The underdamped temporal LDHO covariance kernel is an admissible stationary covariance kernel.
-/
theorem isCovarianceKernel_ldhoTemporalUnder {ω₀ τc : ℝ} (σ : ℝ) (hτc : 0 < τc)
    (h : 1 / 2 < ω₀ * τc) :
    ProbabilityTheory.IsCovarianceKernel (stationaryLagKernel (ldhoTemporalUnder σ ω₀ τc)) :=
  isCovarianceKernel_of_fourierPhysInv (pos_of_mul_pos_left (by linarith) hτc.le) hτc
    (fourierPhysInv_ldhoSpectral_under σ hτc h)

/-- Strict positive definiteness of the underdamped temporal LDHO kernel for `σ ≠ 0`. -/
theorem isPosDefinite_ldhoTemporalUnder {σ ω₀ τc : ℝ} (hσ : σ ≠ 0) (hτc : 0 < τc)
    (h : 1 / 2 < ω₀ * τc) :
    IsPosDefinite (stationaryLagKernel (ldhoTemporalUnder σ ω₀ τc)) :=
  isPosDefinite_of_fourierPhysInv hσ (pos_of_mul_pos_left (by linarith) hτc.le) hτc
    (fourierPhysInv_ldhoSpectral_under σ hτc h)

/-- Distributional fourth-order Green's ODE for the underdamped temporal LDHO kernel with
white-noise amplitude `σ_η = σ / τ_c`. -/
theorem ldhoTemporalUnder_greens_ode {ω₀ τc : ℝ} (σ : ℝ) (hτc : 0 < τc)
    (h : 1 / 2 < ω₀ * τc) (φ : 𝓢(ℝ, ℝ)) :
    ∫ τ : ℝ, ldhoTemporalUnder σ ω₀ τc τ *
        evenGenerativeODEOp 2 (ldhoODECoeffs ω₀ τc) φ τ =
      (σ / τc) ^ 2 * φ 0 :=
  greens_ode_of_fourierPhysInv (pos_of_mul_pos_left (by linarith) hτc.le) hτc
    (fourierPhysInv_ldhoSpectral_under σ hτc h) φ

/-- The overdamped temporal LDHO covariance kernel is an admissible stationary covariance
kernel. -/
theorem isCovarianceKernel_ldhoTemporalOver {ω₀ τc : ℝ} (σ : ℝ) (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (h : ω₀ * τc < 1 / 2) :
    ProbabilityTheory.IsCovarianceKernel (stationaryLagKernel (ldhoTemporalOver σ ω₀ τc)) :=
  isCovarianceKernel_of_fourierPhysInv hω₀ hτc (fourierPhysInv_ldhoSpectral_over σ hω₀ hτc h)

/-- Strict positive definiteness of the overdamped temporal LDHO kernel for `σ ≠ 0`. -/
theorem isPosDefinite_ldhoTemporalOver {σ ω₀ τc : ℝ} (hσ : σ ≠ 0) (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (h : ω₀ * τc < 1 / 2) :
    IsPosDefinite (stationaryLagKernel (ldhoTemporalOver σ ω₀ τc)) :=
  isPosDefinite_of_fourierPhysInv hσ hω₀ hτc (fourierPhysInv_ldhoSpectral_over σ hω₀ hτc h)

/-- Distributional fourth-order Green's ODE for the overdamped temporal LDHO kernel with
white-noise amplitude `σ_η = σ / τ_c`. -/
theorem ldhoTemporalOver_greens_ode {ω₀ τc : ℝ} (σ : ℝ) (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (h : ω₀ * τc < 1 / 2) (φ : 𝓢(ℝ, ℝ)) :
    ∫ τ : ℝ, ldhoTemporalOver σ ω₀ τc τ *
        evenGenerativeODEOp 2 (ldhoODECoeffs ω₀ τc) φ τ =
      (σ / τc) ^ 2 * φ 0 :=
  greens_ode_of_fourierPhysInv hω₀ hτc (fourierPhysInv_ldhoSpectral_over σ hω₀ hτc h) φ

/-- The critically damped temporal LDHO covariance kernel is an admissible stationary covariance
kernel. -/
theorem isCovarianceKernel_ldhoTemporalCrit {ω₀ τc : ℝ} (σ : ℝ) (hτc : 0 < τc)
    (h : ω₀ * τc = 1 / 2) :
    ProbabilityTheory.IsCovarianceKernel (stationaryLagKernel (ldhoTemporalCrit σ ω₀ τc)) :=
  isCovarianceKernel_of_fourierPhysInv (pos_of_mul_pos_left (by linarith) hτc.le) hτc
    (fourierPhysInv_ldhoSpectral_crit σ hτc h)

/-- Strict positive definiteness of the critically damped temporal LDHO kernel for `σ ≠ 0`. -/
theorem isPosDefinite_ldhoTemporalCrit {σ ω₀ τc : ℝ} (hσ : σ ≠ 0) (hτc : 0 < τc)
    (h : ω₀ * τc = 1 / 2) :
    IsPosDefinite (stationaryLagKernel (ldhoTemporalCrit σ ω₀ τc)) :=
  isPosDefinite_of_fourierPhysInv hσ (pos_of_mul_pos_left (by linarith) hτc.le) hτc
    (fourierPhysInv_ldhoSpectral_crit σ hτc h)

/-- Distributional fourth-order Green's ODE for the critically damped temporal LDHO kernel with
white-noise amplitude `σ_η = σ / τ_c`. -/
theorem ldhoTemporalCrit_greens_ode {ω₀ τc : ℝ} (σ : ℝ) (hτc : 0 < τc)
    (h : ω₀ * τc = 1 / 2) (φ : 𝓢(ℝ, ℝ)) :
    ∫ τ : ℝ, ldhoTemporalCrit σ ω₀ τc τ *
        evenGenerativeODEOp 2 (ldhoODECoeffs ω₀ τc) φ τ =
      (σ / τc) ^ 2 * φ 0 :=
  greens_ode_of_fourierPhysInv (pos_of_mul_pos_left (by linarith) hτc.le) hτc
    (fourierPhysInv_ldhoSpectral_crit σ hτc h) φ

private lemma isPosDefinite_exp_neg_abs {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    IsPosDefinite (stationaryLagKernel fun τ : ℝ ↦ c * Real.exp (-a * |τ|)) := by
  have hm := (Real.isPositiveDefiniteSub_maternCorrelation (E := ℝ) (ν := 1 / 2)
    (by norm_num) ha).isStrictlyPositiveDefiniteSub_of_integrable
    (Complex.continuous_ofReal.comp (Real.continuous_maternCorrelation (by norm_num) ha))
    (Real.integrable_maternCorrelation (E := ℝ) (by norm_num) ha).ofReal ⟨0, by simp⟩
  have hsmul := hm.real_smul_of_pos hc
  have heq : (fun τ : ℝ ↦ c • (Real.maternCorrelation (1 / 2) a τ : ℂ)) =
      fun τ : ℝ ↦ ((c * Real.exp (-a * |τ|) : ℝ) : ℂ) := by
    ext τ
    rw [Real.maternCorrelation_one_half ha τ, Real.norm_eq_abs, Complex.real_smul,
      Complex.ofReal_mul]
  exact (isPosDefinite_stationaryLagKernel_iff fun τ ↦ by simp).mpr (heq ▸ hsmul)

/-- Admissible difference of exponential kernels (Section III-C Remark 3): in the overdamped
regime (`0 < ω₀`, `0 < τ_c`, `ω₀ τ_c < 1 / 2`) with `σ ≠ 0`, `ldhoTemporalOver σ ω₀ τ_c` is the
difference of two strictly positive-definite exponential kernels `c_s exp(-|τ| / τ_s)` and
`c_f exp(-|τ| / τ_f)` with strictly positive amplitudes `c_s, c_f > 0`, yet remains strictly
positive definite. -/
theorem admissible_difference_of_exp_ldhoTemporalOver {σ ω₀ τc : ℝ} (hσ : σ ≠ 0)
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (h : ω₀ * τc < 1 / 2) :
    let ωd := ldhoOmegaD ω₀ τc
    let τs := ldhoTauSlow ω₀ τc
    let τf := ldhoTauFast ω₀ τc
    let cs := σ ^ 2 / (4 * ω₀ ^ 2 * τc * (ωd * τf))
    let cf := σ ^ 2 / (4 * ω₀ ^ 2 * τc * (ωd * τs))
    0 < cs ∧ 0 < cf ∧ 0 < τs ∧ 0 < τf ∧
      (∀ τ : ℝ, ldhoTemporalOver σ ω₀ τc τ =
        cs * Real.exp (-|τ| / τs) - cf * Real.exp (-|τ| / τf)) ∧
      IsPosDefinite (stationaryLagKernel fun τ ↦ cs * Real.exp (-|τ| / τs)) ∧
      IsPosDefinite (stationaryLagKernel fun τ ↦ cf * Real.exp (-|τ| / τf)) ∧
      IsPosDefinite (stationaryLagKernel (ldhoTemporalOver σ ω₀ τc)) := by
  dsimp only
  set ωd := ldhoOmegaD ω₀ τc
  set τs := ldhoTauSlow ω₀ τc
  set τf := ldhoTauFast ω₀ τc
  have hωd : 0 < ωd :=
    pos_of_mul_pos_right (two_mul_tauC_mul_ldhoOmegaD_pos hω₀ hτc h) (by positivity)
  have hτs : 0 < τs := ldhoTauSlow_pos hω₀ hτc h
  have hτf : 0 < τf := ldhoTauFast_pos hω₀ hτc h
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hcs : 0 < σ ^ 2 / (4 * ω₀ ^ 2 * τc * (ωd * τf)) := by positivity
  have hcf : 0 < σ ^ 2 / (4 * ω₀ ^ 2 * τc * (ωd * τs)) := by positivity
  have hdecomp : ∀ τ : ℝ, ldhoTemporalOver σ ω₀ τc τ =
      σ ^ 2 / (4 * ω₀ ^ 2 * τc * (ωd * τf)) * Real.exp (-|τ| / τs) -
        σ ^ 2 / (4 * ω₀ ^ 2 * τc * (ωd * τs)) * Real.exp (-|τ| / τf) := fun τ ↦ by
    rw [ldhoTemporalOver_def]; ring
  have hexps : (fun τ : ℝ ↦ σ ^ 2 / (4 * ω₀ ^ 2 * τc * (ωd * τf)) * Real.exp (-|τ| / τs)) =
      fun τ ↦ σ ^ 2 / (4 * ω₀ ^ 2 * τc * (ωd * τf)) * Real.exp (-(1 / τs) * |τ|) := by
    ext τ; ring_nf
  have hexpf : (fun τ : ℝ ↦ σ ^ 2 / (4 * ω₀ ^ 2 * τc * (ωd * τs)) * Real.exp (-|τ| / τf)) =
      fun τ ↦ σ ^ 2 / (4 * ω₀ ^ 2 * τc * (ωd * τs)) * Real.exp (-(1 / τf) * |τ|) := by
    ext τ; ring_nf
  exact ⟨hcs, hcf, hτs, hτf, hdecomp, hexps ▸ isPosDefinite_exp_neg_abs hcs (one_div_pos.mpr hτs),
    hexpf ▸ isPosDefinite_exp_neg_abs hcf (one_div_pos.mpr hτf),
    isPosDefinite_ldhoTemporalOver hσ hω₀ hτc h⟩

/-- Zero-lag variance `C_under(0) = σ² / (2 ω₀² τ_c)` in the underdamped regime. -/
theorem ldhoTemporalUnder_zero (σ ω₀ τc : ℝ) :
    ldhoTemporalUnder σ ω₀ τc 0 = σ ^ 2 / (2 * ω₀ ^ 2 * τc) := by
  simp [ldhoTemporalUnder_apply]

/-- Zero-lag variance `C_over(0) = σ² / (2 ω₀² τ_c)` in the overdamped regime. -/
theorem ldhoTemporalOver_zero (σ : ℝ) {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (h : ω₀ * τc < 1 / 2) :
    ldhoTemporalOver σ ω₀ τc 0 = σ ^ 2 / (2 * ω₀ ^ 2 * τc) := by
  have hωd : 0 < ldhoOmegaD ω₀ τc :=
    pos_of_mul_pos_right (two_mul_tauC_mul_ldhoOmegaD_pos hω₀ hτc h) (by positivity)
  have hlt := two_mul_tauC_mul_ldhoOmegaD_lt_one hω₀ hτc h
  have hb1 : 1 - 2 * τc * ldhoOmegaD ω₀ τc ≠ 0 := by linarith
  have hb2 : 1 + 2 * τc * ldhoOmegaD ω₀ τc ≠ 0 := by linarith [mul_pos hτc hωd]
  rw [ldhoTemporalOver_apply]
  simp only [abs_zero, neg_zero, zero_div, Real.exp_zero]
  field_simp [hω₀.ne', hτc.ne', hωd.ne', hb1, hb2]
  ring

/-- Zero-lag variance `C_crit(0) = σ² / (2 ω₀² τ_c)` at critical damping. -/
theorem ldhoTemporalCrit_zero (σ ω₀ τc : ℝ) :
    ldhoTemporalCrit σ ω₀ τc 0 = σ ^ 2 / (2 * ω₀ ^ 2 * τc) := by
  simp [ldhoTemporalCrit_apply]

/-- Half-line spectral integral identity for `ldhoSpectral`:
`(1 / π) ∫₀^∞ C̃(ω) dω = σ² / (2 ω₀² τ_c)` for all `0 < ω₀` and `0 < τ_c`. -/
theorem integral_Ioi_ldhoSpectral (σ : ℝ) {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc) :
    (1 / Real.pi) * ∫ ω in Ioi (0 : ℝ), ldhoSpectral σ ω₀ τc ω =
      σ ^ 2 / (2 * ω₀ ^ 2 * τc) := by
  have hint_abs : Integrable (fun ω : ℝ ↦ (ldhoSpectral σ ω₀ τc |ω| : ℂ)) :=
    (integrable_ldhoSpectral σ hω₀ hτc).ofReal.congr (.of_forall fun ω ↦ by
      simp [ldhoSpectral_apply])
  have hrad := MeasureTheory.fourierPhysInv_radial_real
    (g := fun ω : ℝ ↦ (ldhoSpectral σ ω₀ τc ω : ℂ)) hint_abs 0
  have hrad_lhs : MeasureTheory.fourierPhysInv (fun ω : ℝ ↦ (ldhoSpectral σ ω₀ τc ‖ω‖ : ℂ)) 0 =
      MeasureTheory.fourierPhysInv (fun ω : ℝ ↦ (ldhoSpectral σ ω₀ τc ω : ℂ)) 0 := by
    congr 1; ext ω; simp [ldhoSpectral_apply]
  have hrad_rhs :
      (((1 / Real.pi : ℝ) : ℂ) *
          ∫ ω in Ioi (0 : ℝ), (Real.cos (ω * ‖(0 : ℝ)‖) : ℂ) * (ldhoSpectral σ ω₀ τc ω : ℂ)) =
        (((1 / Real.pi) * ∫ ω in Ioi (0 : ℝ), ldhoSpectral σ ω₀ τc ω : ℝ) : ℂ) := by
    simp only [norm_zero, mul_zero, Real.cos_zero, Complex.ofReal_one, one_mul,
      integral_complex_ofReal, Complex.ofReal_mul]
  rw [hrad_lhs, hrad_rhs] at hrad
  have hzero : MeasureTheory.fourierPhysInv (fun ω : ℝ ↦ (ldhoSpectral σ ω₀ τc ω : ℂ)) 0 =
      ((σ ^ 2 / (2 * ω₀ ^ 2 * τc) : ℝ) : ℂ) := by
    rcases lt_trichotomy (ω₀ * τc) (1 / 2) with hlt | heq | hgt
    · rw [fourierPhysInv_ldhoSpectral_over σ hω₀ hτc hlt 0, ldhoTemporalOver_zero σ hω₀ hτc hlt]
    · rw [fourierPhysInv_ldhoSpectral_crit σ hτc heq 0, ldhoTemporalCrit_zero]
    · rw [fourierPhysInv_ldhoSpectral_under σ hτc hgt 0, ldhoTemporalUnder_zero]
  exact Complex.ofReal_injective (hrad.symm.trans hzero)

/-- Remark "LDHO variance":
`(1 / π) ∫₀^∞ ldhoSpectralEta σ_η ω₀ τ_c ω dω = (1 / 2) σ_η² τ_c / ω₀²` for `0 < ω₀`, `0 < τ_c`.
-/
theorem integral_Ioi_ldhoSpectralEta (ση : ℝ) {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc) :
    (1 / Real.pi) * ∫ ω in Ioi (0 : ℝ), ldhoSpectralEta ση ω₀ τc ω =
      (1 / 2) * ση ^ 2 * τc / ω₀ ^ 2 := by
  simp_rw [ldhoSpectralEta_eq_ldhoSpectral]
  rw [integral_Ioi_ldhoSpectral (ση * τc) hω₀ hτc]
  field_simp [hω₀.ne', hτc.ne']

/-- Section VI Matérn `ν = 3 / 2` equivalence: for `0 < τ_c`, the critically damped temporal
LDHO covariance kernel equals
`(σ² / (2 ω₀² τ_c)) * Real.maternCorrelation (3 / 2) (1 / (2 τ_c)) τ`. -/
theorem ldhoTemporalCrit_eq_matern_three_halves {τc : ℝ} (hτc : 0 < τc) (σ ω₀ τ : ℝ) :
    ldhoTemporalCrit σ ω₀ τc τ =
      (σ ^ 2 / (2 * ω₀ ^ 2 * τc)) * Real.maternCorrelation (3 / 2) (1 / (2 * τc)) τ := by
  rw [ldhoTemporalCrit_apply,
    Real.maternCorrelation_three_halves (by positivity : 0 < 1 / (2 * τc)), Real.norm_eq_abs]
  ring_nf

end Papers.arxiv_2302_09580

end
