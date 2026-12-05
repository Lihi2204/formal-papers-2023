module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Lin, Jinhong Yuan, "On Delay-Doppler
   Plane Orthogonal Pulse", arXiv:2301.06721 (v1), https://arxiv.org/abs/2301.06721, DOI:
   https://doi.org/10.1109/GLOBECOM48099.2022.10001406. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.WienerAmalgam
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2301_06721.Basic

import PaperLib.Analysis.Gabor.BalianLow
import PaperLib.Analysis.Gabor.BiorthogonalDensity
import PaperLib.Analysis.Gabor.ZakTransform
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2301_06721.FrequencyTimeOrthogonality
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Weyl-Heisenberg Set Sampling Regimes ($\mathcal{R} = 1$, $\mathcal{R} > 1$, $\mathcal{R} < 1$)

This module formalizes the Weyl-Heisenberg (WH) sampling regimes in Section II of Hai Lin and
Jinhong Yuan, *"On Delay-Doppler Plane Orthogonal Pulse"* (`arXiv:2301.06721v1`), under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.06721».isGloballyOrthogonal_rectPulse_of_mul_eq_one`,
  `Papers.«arxiv-2301.06721».isGaborFrame_rectPulse_of_mul_eq_one`:
  critical-sampling ($\mathcal{R} = 1$) rectangular-pulse WH orthogonality and frame property.
- `Papers.«arxiv-2301.06721».not_memWienerAmalgamCont_of_isGloballyOrthogonal_critical`,
  `Papers.«arxiv-2301.06721».not_memWienerAmalgamCont_and_fourier_of_isGloballyOrthogonal_critical`,
  `Papers.«arxiv-2301.06721».not_integrable_secondMoment_of_isGloballyOrthogonal_critical`,
  `Papers.«arxiv-2301.06721».not_integrable_secondMoment_fun_of_isGloballyOrthogonal_critical`:
  critical-sampling ($\mathcal{R} = 1$) Balian–Low time-frequency localization obstructions
  (Wiener amalgam $W_0(\mathbb{R})$ and second-moment forms).
- `Papers.«arxiv-2301.06721».isGloballyOrthogonal_rectPulse_of_one_lt_mul`,
  `Papers.«arxiv-2301.06721».exists_wellLocalized_isGloballyOrthogonal_of_one_lt_mul`:
  undercritical-sampling ($\mathcal{R} > 1$) rectangular-pulse WH orthogonality and existence of
  a well-localized Schwartz orthogonal pulse with $W_0(\mathbb{R})$ membership and finite second
  moments in both time and frequency.
- `Papers.«arxiv-2301.06721».not_isGloballyBiorthogonal_of_mul_eq_rat_lt`,
  `Papers.«arxiv-2301.06721».not_isGloballyOrthogonal_of_mul_eq_rat_lt`,
  `Papers.«arxiv-2301.06721».not_isGloballyOrthogonal_of_mul_lt_one`,
  `Papers.«arxiv-2301.06721».not_isGloballyBiorthogonal_of_mul_lt_one_of_isGaborBessel`:
  rational ($\mathcal{R} = p/q < 1$) and arbitrary-real ($\mathcal{R} < 1$) overcritical
  impossibility of global WH orthogonality and biorthogonality.

## Source correspondence

- Section II (`\label{gtf}`, `\label{g_ortho}`, `\label{g_biortho}`):
  `isGloballyOrthogonal_rectPulse_of_mul_eq_one`, `isGaborFrame_rectPulse_of_mul_eq_one`,
  `not_memWienerAmalgamCont_of_isGloballyOrthogonal_critical`,
  `not_memWienerAmalgamCont_and_fourier_of_isGloballyOrthogonal_critical`,
  `not_integrable_secondMoment_of_isGloballyOrthogonal_critical`,
  `not_integrable_secondMoment_fun_of_isGloballyOrthogonal_critical`,
  `isGloballyOrthogonal_rectPulse_of_one_lt_mul`,
  `exists_wellLocalized_isGloballyOrthogonal_of_one_lt_mul`,
  `not_isGloballyBiorthogonal_of_mul_eq_rat_lt`, `not_isGloballyOrthogonal_of_mul_eq_rat_lt`,
  `not_isGloballyOrthogonal_of_mul_lt_one`,
  `not_isGloballyBiorthogonal_of_mul_lt_one_of_isGaborBessel`.
-/

public section
noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace Papers.arxiv_2301_06721

/-! ### Section II: Weyl-Heisenberg Set Regimes
($\mathcal{R} = 1$, $\mathcal{R} > 1$, $\mathcal{R} < 1$) -/

private lemma integral_Ico_exp_two_pi_I_scaled_wh {T : ℝ} (hT : 0 < T) (m : ℤ) :
    (∫ x in Set.Ico 0 T,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (T : ℂ))) =
      if m = 0 then (T : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [Real.volume_real_Ico_of_le hT.le, Complex.real_smul]
  · simp only [hm, ↓reduceIte]
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
    let c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) / (T : ℂ)
    have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hm)) (Complex.ofReal_ne_zero.mpr hT.ne')
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c t := by
        have hsmul : HasDerivAt (fun x : ℝ ↦ x • c) ((1 : ℝ) • c) t :=
          (hasDerivAt_id t).smul_const c
        rwa [show (fun x : ℝ ↦ x • c) = fun x : ℝ ↦ c * (x : ℂ) by
          ext x; rw [Complex.real_smul, mul_comm], one_smul] at hsmul
      convert h1.cexp.div_const c using 1
      exact (mul_div_cancel_right₀ _ hc).symm
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) volume 0 T :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [show (∫ x in (0 : ℝ)..T,
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (T : ℂ))) =
        ∫ x in (0 : ℝ)..T, Complex.exp (c * (x : ℂ)) from
        intervalIntegral.integral_congr fun _ _ ↦ by dsimp [c]; ring_nf,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp (c * (T : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I m]; congr 1; dsimp [c]
      have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
      field_simp [hTc]
    rw [hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private lemma ae_eq_zero_of_forall_fourierCoeffOn_eq_zero_integrable_wh {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℂ} (hf : Integrable f (volume.restrict (Set.Ioc 0 T)))
    (h : ∀ n : ℤ, fourierCoeffOn hT f n = 0) :
    f =ᵐ[volume.restrict (Set.Ioc 0 T)] 0 := by
  let _ : Fact (0 < T) := ⟨hT⟩
  have hf_add : MemLp f 1 (volume.restrict (Set.Ioc 0 (0 + T))) := by
    rwa [zero_add, memLp_one_iff_integrable]
  have hlift_int : Integrable (AddCircle.liftIoc T 0 f) AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp hf_add.memLp_liftIoc.haarAddCircle
  have hfc : ∀ n : ℤ, fourierCoeff (AddCircle.liftIoc T 0 f) n = 0 := fun n ↦ by
    rw [fourierCoeff_liftIoc_eq]
    convert h n using 2
    exact zero_add T
  have hae_haar := hlift_int.ae_eq_zero_of_forall_fourierCoeff_eq_zero hfc
  have hae_vol : AddCircle.liftIoc T 0 f =ᵐ[volume] 0 := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    rw [Filter.EventuallyEq, ae_iff] at hae_haar ⊢
    rw [smul_apply, hae_haar, smul_zero]
  have hae_pull :=
    (AddCircle.measurePreserving_mk T 0).quasiMeasurePreserving.ae_eq_comp hae_vol
  have hae_zero : f =ᵐ[volume.restrict (Set.Ioc 0 (0 + T))] 0 := by
    filter_upwards [hae_pull, ae_restrict_mem measurableSet_Ioc] with x hx hmem
    simp only [Function.comp_apply, Pi.zero_apply] at hx ⊢
    rwa [AddCircle.liftIoc_coe_apply hmem] at hx
  simpa only [zero_add] using hae_zero

private lemma crossAmbiguity_rectPulse_nonzero_delay_of_one_le_mul
    {T_res F_res : ℝ} (hT : 0 < T_res) (hF : 0 < F_res) (hR : 1 ≤ T_res * F_res)
    {k : ℤ} (hk : k ≠ 0) (ν : ℝ) :
    crossAmbiguity (rectPulse (1 / F_res)) (rectPulse (1 / F_res)) ((k : ℝ) * T_res) ν = 0 := by
  have hle : 1 / F_res ≤ T_res := (div_le_iff₀ hF).mpr (by linarith)
  rw [crossAmbiguity_def]
  have hs : ({(0 : ℝ), 1 / F_res} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [compl_mem_ae_iff]; exact (Set.toFinite _).measure_zero volume
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hs] with t ht
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
  rcases ht with ⟨ht0, ht1⟩
  dsimp only [Pi.zero_apply]
  by_cases hm1 : t ∈ Set.Icc 0 (1 / F_res)
  · have hlt0 : 0 < t := lt_of_le_of_ne hm1.1 (Ne.symm ht0)
    have hlt1 : t < 1 / F_res := lt_of_le_of_ne hm1.2 ht1
    have hm2 : t - (k : ℝ) * T_res ∉ Set.Icc 0 (1 / F_res) := fun hm2 ↦ by
      rcases lt_or_gt_of_ne hk with hneg | hpos
      · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        have hmul : T_res ≤ -(k : ℝ) * T_res := by nlinarith
        linarith [hm2.2]
      · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
        have hmul : T_res ≤ (k : ℝ) * T_res := by nlinarith
        linarith [hm2.1]
    rw [rectPulse_of_not_mem hm2, map_zero, mul_zero, zero_mul]
  · rw [rectPulse_of_not_mem hm1, zero_mul, zero_mul]

private lemma isGloballyOrthogonal_rectPulse_of_one_le_mul
    {T_res F_res : ℝ} (hT : 0 < T_res) (hF : 0 < F_res) (hR : 1 ≤ T_res * F_res) :
    IsGloballyOrthogonal (rectPulse (1 / F_res)) T_res F_res := by
  rw [isGloballyOrthogonal_def]
  intro m n m' n'
  rw [l2Inner_whShift_self_eq_crossAmbiguity]
  by_cases hm : m' - m = 0
  · rw [hm, Int.cast_zero, zero_mul, crossAmbiguity_rectPulse_zero_delay hF (n' - n),
      kroneckerDelta_sub_comm n n', show m - m' = 0 by omega, kroneckerDelta_zero, one_mul]
    simp
  · rw [crossAmbiguity_rectPulse_nonzero_delay_of_one_le_mul hT hF hR hm, zero_mul,
      kroneckerDelta_of_ne (show m - m' ≠ 0 by omega), zero_mul]

/-- At critical sampling ($\mathcal{T} > 0$, $\mathcal{F} > 0$, $\mathcal{T}\mathcal{F} = 1$), the
rectangular pulse $\Pi_{1/\mathcal{F}}$ generates a globally orthogonal Weyl-Heisenberg set. -/
theorem isGloballyOrthogonal_rectPulse_of_mul_eq_one
    {T_res F_res : ℝ} (hT : 0 < T_res) (hF : 0 < F_res) (hcrit : T_res * F_res = 1) :
    IsGloballyOrthogonal (rectPulse (1 / F_res)) T_res F_res :=
  isGloballyOrthogonal_rectPulse_of_one_le_mul hT hF hcrit.symm.le

/-- At critical sampling ($\mathcal{F} > 0$, $\mathcal{T}\mathcal{F} = 1$), the rectangular pulse
$\Pi_{1/\mathcal{F}}$ generates a Gabor frame in $L^2(\mathbb{R})$. -/
theorem isGaborFrame_rectPulse_of_mul_eq_one
    {T_res F_res : ℝ} (hF : 0 < F_res) (hcrit : T_res * F_res = 1) :
    Gabor.IsGaborFrame (rectPulse (1 / F_res)) T_res F_res := by
  rw [Gabor.isGaborFrame_comp_div_iff hF, hcrit]
  let c : ℂ := ((1 / Real.sqrt (1 / F_res) : ℝ) : ℂ)
  have hc : c ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_pos.mpr (one_div_pos.mpr hF)).ne')
  have hae : (fun x : ℝ ↦ rectPulse (1 / F_res) (x / F_res)) =ᵐ[volume]
      fun x : ℝ ↦ c * Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) x := by
    have hs : ({(0 : ℝ), 1} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
      rw [compl_mem_ae_iff]; exact (Set.toFinite _).measure_zero volume
    filter_upwards [hs] with x hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    rcases hx with ⟨_, hx1⟩
    by_cases hmem : x ∈ Set.Ico (0 : ℝ) 1
    · have hmem_div : x / F_res ∈ Set.Icc 0 (1 / F_res) :=
        ⟨div_nonneg hmem.1 hF.le, (div_le_div_iff_of_pos_right hF).mpr hmem.2.le⟩
      rw [rectPulse_of_mem hmem_div, Set.indicator_of_mem hmem, mul_one]
    · have hnot_div : x / F_res ∉ Set.Icc 0 (1 / F_res) := fun ⟨h0, h1⟩ ↦ by
        have hx_ge : 0 ≤ x := by
          simpa only [zero_mul, div_mul_cancel₀ _ hF.ne'] using mul_nonneg h0 hF.le
        have hx_le : x ≤ 1 := (div_le_div_iff_of_pos_right hF).mp h1
        exact hmem ⟨hx_ge, lt_of_le_of_ne hx_le hx1⟩
      rw [rectPulse_of_not_mem hnot_div, Set.indicator_of_notMem hmem, mul_zero]
  rw [Gabor.isGaborFrame_congr_ae hae, Gabor.isGaborFrame_const_mul_iff hc]
  exact Gabor.isGaborFrame_indicator_Ico_one_one

/-- Wiener amalgam Balian–Low obstruction at critical sampling ($\mathcal{T}\mathcal{F} = 1$):
no globally orthogonal prototype pulse $g \in L^2(\mathbb{R})$ lies in $W_0(\mathbb{R})$. -/
theorem not_memWienerAmalgamCont_of_isGloballyOrthogonal_critical
    {g : ℝ → ℂ} {T_res F_res : ℝ} (hT : 0 < T_res) (hF : 0 < F_res)
    (hcrit : T_res * F_res = 1) (hg : MemLp g 2 (volume : Measure ℝ))
    (horth : IsGloballyOrthogonal g T_res F_res) : ¬ Gabor.MemWienerAmalgamCont g :=
  Gabor.not_memWienerAmalgamCont_of_orthonormal_gaborSystemLp hg hT hF hcrit
    ((isGloballyOrthogonal_iff_orthonormal_gaborSystemLp hg T_res F_res).mp horth)

/-- Symmetric Wiener amalgam Balian–Low obstruction at critical sampling
($\mathcal{T}\mathcal{F} = 1$): for $g \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ generating a
globally orthogonal WH set, neither $g$ nor $\mathcal{F}g$ lies in $W_0(\mathbb{R})$. -/
theorem not_memWienerAmalgamCont_and_fourier_of_isGloballyOrthogonal_critical
    {g : ℝ → ℂ} {T_res F_res : ℝ} (hT : 0 < T_res) (hF : 0 < F_res)
    (hcrit : T_res * F_res = 1) (hg₁ : Integrable g (volume : Measure ℝ))
    (hg₂ : MemLp g 2 (volume : Measure ℝ)) (horth : IsGloballyOrthogonal g T_res F_res) :
    ¬ Gabor.MemWienerAmalgamCont g ∧ ¬ Gabor.MemWienerAmalgamCont (𝓕 g) :=
  Gabor.not_memWienerAmalgamCont_and_fourier_of_isGaborFrame hT hF hcrit hg₁
    (Gabor.isGaborFrame_iff.mpr ⟨hg₂, Gabor.isGaborFrameLp_of_orthonormal_critical hT hF hcrit
      ((isGloballyOrthogonal_iff_orthonormal_gaborSystemLp hg₂ T_res F_res).mp horth)⟩)

/-- Classical second-moment Balian–Low obstruction at critical sampling
($\mathcal{T}\mathcal{F} = 1$): a globally orthogonal prototype $g \in L^2(\mathbb{R})$ and its
$L^2$ Fourier transform cannot both have finite second moment about $(t_0, \xi_0)$. -/
theorem not_integrable_secondMoment_of_isGloballyOrthogonal_critical
    {g : ℝ → ℂ} {T_res F_res : ℝ} (hT : 0 < T_res) (hF : 0 < F_res)
    (hcrit : T_res * F_res = 1) (hg : MemLp g 2 (volume : Measure ℝ)) (t₀ ξ₀ : ℝ)
    (horth : IsGloballyOrthogonal g T_res F_res) :
    ¬ (Integrable (fun t : ℝ ↦ (t - t₀) ^ 2 * ‖g t‖ ^ 2) volume ∧
      Integrable (fun ξ : ℝ ↦
        (ξ - ξ₀) ^ 2 * ‖(Lp.fourierTransformₗᵢ ℝ ℂ (hg.toLp g) : ℝ → ℂ) ξ‖ ^ 2) volume) := by
  rintro ⟨ht, hξ⟩
  have ht' : Integrable (fun t : ℝ ↦ (t - t₀) ^ 2 * ‖(hg.toLp g : ℝ → ℂ) t‖ ^ 2) volume :=
    ht.congr (hg.coeFn_toLp.symm.mono fun t h ↦ by dsimp only; rw [h])
  exact Gabor.not_integrable_secondMoment_of_orthonormal_gaborSystemLp (hg.toLp g) hT hF hcrit
    t₀ ξ₀ ((isGloballyOrthogonal_iff_orthonormal_gaborSystemLp hg T_res F_res).mp horth) ⟨ht', hξ⟩

/-- Function-level second-moment Balian–Low obstruction at critical sampling
($\mathcal{T}\mathcal{F} = 1$) for $g \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem not_integrable_secondMoment_fun_of_isGloballyOrthogonal_critical
    {g : ℝ → ℂ} {T_res F_res : ℝ} (hT : 0 < T_res) (hF : 0 < F_res)
    (hcrit : T_res * F_res = 1) (hg₁ : Integrable g (volume : Measure ℝ))
    (hg₂ : MemLp g 2 (volume : Measure ℝ)) (t₀ ξ₀ : ℝ)
    (horth : IsGloballyOrthogonal g T_res F_res) :
    ¬ (Integrable (fun t : ℝ ↦ (t - t₀) ^ 2 * ‖g t‖ ^ 2) volume ∧
      Integrable (fun ξ : ℝ ↦ (ξ - ξ₀) ^ 2 * ‖𝓕 g ξ‖ ^ 2) volume) :=
  Gabor.not_integrable_secondMoment_fun_of_orthonormal_gaborSystemLp hg₁ hg₂ hT hF hcrit t₀ ξ₀
    ((isGloballyOrthogonal_iff_orthonormal_gaborSystemLp hg₂ T_res F_res).mp horth)

/-- At undercritical sampling ($\mathcal{T} > 0$, $\mathcal{F} > 0$, $\mathcal{T}\mathcal{F} > 1$),
the rectangular pulse $\Pi_{1/\mathcal{F}}$ generates a globally orthogonal Weyl-Heisenberg set. -/
theorem isGloballyOrthogonal_rectPulse_of_one_lt_mul
    {T_res F_res : ℝ} (hT : 0 < T_res) (hF : 0 < F_res) (hunder : 1 < T_res * F_res) :
    IsGloballyOrthogonal (rectPulse (1 / F_res)) T_res F_res :=
  isGloballyOrthogonal_rectPulse_of_one_le_mul hT hF hunder.le

private def meyerFreqWindowReal (T_res β ε ξ : ℝ) : ℝ :=
  Real.sqrt T_res *
    Real.sin (Real.pi / 2 * Real.smoothTransition ((ξ + β / 2 + ε) / (2 * ε))) *
    Real.cos (Real.pi / 2 * Real.smoothTransition ((ξ - β / 2 + ε) / (2 * ε)))

private def meyerFreqWindow (T_res β ε ξ : ℝ) : ℂ :=
  ((meyerFreqWindowReal T_res β ε ξ : ℝ) : ℂ)

private lemma contDiff_meyerFreqWindowReal (T_res β ε : ℝ) :
    ContDiff ℝ ∞ (meyerFreqWindowReal T_res β ε) := by
  have harg1 : ContDiff ℝ ∞ (fun ξ : ℝ ↦
      Real.pi / 2 * Real.smoothTransition ((ξ + β / 2 + ε) / (2 * ε))) :=
    contDiff_const.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_id.add contDiff_const).add contDiff_const).div_const (2 * ε)))
  have harg2 : ContDiff ℝ ∞ (fun ξ : ℝ ↦
      Real.pi / 2 * Real.smoothTransition ((ξ - β / 2 + ε) / (2 * ε))) :=
    contDiff_const.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_id.sub contDiff_const).add contDiff_const).div_const (2 * ε)))
  exact (contDiff_const.mul (Real.contDiff_sin.comp harg1)).mul (Real.contDiff_cos.comp harg2)

private lemma contDiff_meyerFreqWindow (T_res β ε : ℝ) :
    ContDiff ℝ ∞ (meyerFreqWindow T_res β ε) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_meyerFreqWindowReal T_res β ε)

private lemma meyerFreqWindowReal_eq_zero_of_le (T_res β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {ξ : ℝ} (hξ : ξ ≤ -(β / 2 + ε)) : meyerFreqWindowReal T_res β ε ξ = 0 := by
  have hnonpos : (ξ + β / 2 + ε) / (2 * ε) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [meyerFreqWindowReal, Real.smoothTransition.zero_of_nonpos hnonpos]

private lemma meyerFreqWindowReal_eq_zero_of_ge (T_res β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {ξ : ℝ} (hξ : β / 2 + ε ≤ ξ) : meyerFreqWindowReal T_res β ε ξ = 0 := by
  have hone : 1 ≤ (ξ - β / 2 + ε) / (2 * ε) := (one_le_div (by linarith)).mpr (by linarith)
  simp [meyerFreqWindowReal, Real.smoothTransition.one_of_one_le hone]

private lemma meyerFreqWindow_eq_zero_of_not_mem_Ioo (T_res β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {ξ : ℝ} (hξ : ξ ∉ Set.Ioo (-(β / 2 + ε)) (β / 2 + ε)) :
    meyerFreqWindow T_res β ε ξ = 0 := by
  simp only [Set.mem_Ioo, not_and, not_lt] at hξ
  simp only [meyerFreqWindow, Complex.ofReal_eq_zero]
  rcases le_or_gt ξ (-(β / 2 + ε)) with hle | hgt
  · exact meyerFreqWindowReal_eq_zero_of_le T_res β hε hle
  · exact meyerFreqWindowReal_eq_zero_of_ge T_res β hε (hξ hgt)

private lemma hasCompactSupport_meyerFreqWindow (T_res β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (meyerFreqWindow T_res β ε) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(β / 2 + ε)) (b := β / 2 + ε)) fun ξ hξ ↦ ?_
  by_contra hnot
  exact hξ (meyerFreqWindow_eq_zero_of_not_mem_Ioo T_res β hε fun h ↦ hnot ⟨h.1.le, h.2.le⟩)

private lemma meyerFreqWindowReal_fold_sq_sum {T_res β ε : ℝ} (hT : 0 < T_res) (hε : 0 < ε)
    (h2ε : 2 * ε ≤ β / 2) {u : ℝ} (hu : u ∈ Set.Icc (-(β / 2)) (β / 2)) :
    meyerFreqWindowReal T_res β ε (u - β) ^ 2 + meyerFreqWindowReal T_res β ε u ^ 2 +
      meyerFreqWindowReal T_res β ε (u + β) ^ 2 = T_res := by
  have hm : ((u - β) - β / 2 + ε) / (2 * ε) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) (by linarith)
  have hp : 1 ≤ ((u + β) + β / 2 + ε) / (2 * ε) :=
    (one_le_div (by linarith)).mpr (by linarith [hu.1])
  have hleft : meyerFreqWindowReal T_res β ε (u - β) =
      Real.sqrt T_res *
        Real.sin (Real.pi / 2 * Real.smoothTransition ((u - β / 2 + ε) / (2 * ε))) := by
    rw [meyerFreqWindowReal, Real.smoothTransition.zero_of_nonpos hm]
    have harg : (u - β + β / 2 + ε) / (2 * ε) = (u - β / 2 + ε) / (2 * ε) := by ring
    rw [harg]; simp
  have hright : meyerFreqWindowReal T_res β ε (u + β) =
      Real.sqrt T_res *
        Real.cos (Real.pi / 2 * Real.smoothTransition ((u + β / 2 + ε) / (2 * ε))) := by
    rw [meyerFreqWindowReal, Real.smoothTransition.one_of_one_le hp]
    have harg : (u + β - β / 2 + ε) / (2 * ε) = (u + β / 2 + ε) / (2 * ε) := by ring
    rw [harg]; simp
  rw [hleft, hright, meyerFreqWindowReal]
  rcases le_or_gt u 0 with hu0 | hu0
  · have hR : (u - β / 2 + ε) / (2 * ε) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos hR]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add]
    calc (Real.sqrt T_res *
          Real.sin (Real.pi / 2 * Real.smoothTransition ((u + β / 2 + ε) / (2 * ε)))) ^ 2 +
          (Real.sqrt T_res *
            Real.cos (Real.pi / 2 * Real.smoothTransition ((u + β / 2 + ε) / (2 * ε)))) ^ 2
        = Real.sqrt T_res ^ 2 *
            (Real.sin (Real.pi / 2 * Real.smoothTransition ((u + β / 2 + ε) / (2 * ε))) ^ 2 +
             Real.cos (Real.pi / 2 * Real.smoothTransition ((u + β / 2 + ε) / (2 * ε))) ^ 2) := by
          ring
      _ = T_res := by rw [Real.sin_sq_add_cos_sq, mul_one, Real.sq_sqrt hT.le]
  · have hL : 1 ≤ (u + β / 2 + ε) / (2 * ε) := (one_le_div (by linarith)).mpr (by linarith)
    rw [Real.smoothTransition.one_of_one_le hL]
    simp only [mul_one, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    calc (Real.sqrt T_res *
          Real.sin (Real.pi / 2 * Real.smoothTransition ((u - β / 2 + ε) / (2 * ε)))) ^ 2 +
          (Real.sqrt T_res *
            Real.cos (Real.pi / 2 * Real.smoothTransition ((u - β / 2 + ε) / (2 * ε)))) ^ 2
        = Real.sqrt T_res ^ 2 *
            (Real.sin (Real.pi / 2 * Real.smoothTransition ((u - β / 2 + ε) / (2 * ε))) ^ 2 +
             Real.cos (Real.pi / 2 * Real.smoothTransition ((u - β / 2 + ε) / (2 * ε))) ^ 2) := by
          ring
      _ = T_res := by rw [Real.sin_sq_add_cos_sq, mul_one, Real.sq_sqrt hT.le]

private lemma integral_meyerFreqWindow_sq_mul_exp {T_res β ε : ℝ} (hT : 0 < T_res)
    (hcrit : T_res * β = 1) (hε : 0 < ε) (h2ε : 2 * ε ≤ β / 2) (k : ℤ) :
    (∫ η : ℝ, meyerFreqWindow T_res β ε η * starRingEnd ℂ (meyerFreqWindow T_res β ε η) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * T_res * η)) = kroneckerDelta k := by
  have hβ : 0 < β := by linarith
  let G : ℝ → ℂ := fun η ↦
    ((meyerFreqWindowReal T_res β ε η ^ 2 : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * T_res * η)
  have hG_eq : (fun η : ℝ ↦ meyerFreqWindow T_res β ε η *
      starRingEnd ℂ (meyerFreqWindow T_res β ε η) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * T_res * η)) = G := by
    ext η; simp only [G, meyerFreqWindow, Complex.conj_ofReal, ← sq, Complex.ofReal_pow]
  rw [hG_eq]
  have hG_cont : Continuous G :=
    (Complex.continuous_ofReal.comp ((contDiff_meyerFreqWindowReal T_res β ε).continuous.pow 2)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hG_sub_cont : Continuous (fun u : ℝ ↦ G (u - β)) :=
    hG_cont.comp (continuous_id.sub continuous_const)
  have hG_add_cont : Continuous (fun u : ℝ ↦ G (u + β)) :=
    hG_cont.comp (continuous_id.add continuous_const)
  have hG_supp : ∀ η ∉ Set.Icc (-(β / 2 + ε)) (β / 2 + ε), G η = 0 := fun η hη ↦ by
    have hnot : η ∉ Set.Ioo (-(β / 2 + ε)) (β / 2 + ε) := fun h ↦ hη ⟨h.1.le, h.2.le⟩
    have hz := meyerFreqWindow_eq_zero_of_not_mem_Ioo T_res β hε hnot
    simp only [meyerFreqWindow, Complex.ofReal_eq_zero] at hz
    simp [G, hz]
  have hfull : (∫ η : ℝ, G η) = ∫ η in -(β / 2 + ε)..(β / 2 + ε), G η := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hG_supp,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  have hsplit1 : (∫ η in -(β / 2 + ε)..(β / 2), G η) + (∫ η in (β / 2)..(β / 2 + ε), G η) =
      ∫ η in -(β / 2 + ε)..(β / 2 + ε), G η :=
    intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable _ _) (hG_cont.intervalIntegrable _ _)
  have hsplit2 : (∫ η in -(β / 2 + ε)..-(β / 2), G η) + (∫ η in -(β / 2)..(β / 2), G η) =
      ∫ η in -(β / 2 + ε)..(β / 2), G η :=
    intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable _ _) (hG_cont.intervalIntegrable _ _)
  have hsplit : (∫ η in -(β / 2 + ε)..(β / 2 + ε), G η) =
      (∫ η in -(β / 2 + ε)..-(β / 2), G η) + (∫ η in -(β / 2)..(β / 2), G η) +
        (∫ η in (β / 2)..(β / 2 + ε), G η) := by
    rw [← hsplit1, ← hsplit2]
  have hleft_int : (∫ η in -(β / 2 + ε)..-(β / 2), G η) = ∫ u in -(β / 2)..(β / 2), G (u - β) := by
    have hsh : (∫ u in (β / 2 - ε)..(β / 2), G (u - β)) =
        ∫ η in -(β / 2 + ε)..-(β / 2), G η := by
      rw [intervalIntegral.integral_comp_sub_right G β]
      congr 1 <;> ring
    have hzero : (∫ u in -(β / 2)..(β / 2 - ε), G (u - β)) = 0 := by
      refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
      have hu_le : u ≤ β / 2 - ε := by
        rw [Set.uIoc_of_le (by linarith)] at hu; exact hu.2
      have hz := meyerFreqWindowReal_eq_zero_of_le T_res β hε (ξ := u - β) (by linarith)
      simp [G, hz]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hG_sub_cont.intervalIntegrable (μ := volume) (-(β / 2)) (β / 2 - ε))
      (hG_sub_cont.intervalIntegrable (μ := volume) (β / 2 - ε) (β / 2))
    rw [← hsh, ← hadj, hzero, zero_add]
  have hright_int : (∫ η in (β / 2)..(β / 2 + ε), G η) = ∫ u in -(β / 2)..(β / 2), G (u + β) := by
    have hsh : (∫ u in -(β / 2)..(-(β / 2) + ε), G (u + β)) =
        ∫ η in (β / 2)..(β / 2 + ε), G η := by
      rw [intervalIntegral.integral_comp_add_right G β]
      congr 1 <;> ring
    have hzero : (∫ u in (-(β / 2) + ε)..(β / 2), G (u + β)) = 0 := by
      refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
      have hu_ge : -(β / 2) + ε ≤ u := by
        rw [Set.uIoc_of_le (by linarith)] at hu; exact hu.1.le
      have hz := meyerFreqWindowReal_eq_zero_of_ge T_res β hε (ξ := u + β) (by linarith)
      simp [G, hz]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hG_add_cont.intervalIntegrable (μ := volume) (-(β / 2)) (-(β / 2) + ε))
      (hG_add_cont.intervalIntegrable (μ := volume) (-(β / 2) + ε) (β / 2))
    rw [← hsh, ← hadj, hzero, add_zero]
  have hper_sub : ∀ u : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * T_res * ((u : ℂ) - (β : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * T_res * (u : ℂ)) := fun u ↦ by
    have hcritC : (T_res : ℂ) * (β : ℂ) = 1 := by exact_mod_cast hcrit
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (T_res : ℂ) * ((u : ℂ) - (β : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (T_res : ℂ) * (u : ℂ) +
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      calc 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (T_res : ℂ) * ((u : ℂ) - (β : ℂ))
          = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (T_res : ℂ) * (u : ℂ) -
              2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((T_res : ℂ) * (β : ℂ)) := by ring
        _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (T_res : ℂ) * (u : ℂ) +
              -(k : ℂ) * (2 * Real.pi * Complex.I) := by rw [hcritC, mul_one]; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hper_add : ∀ u : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * T_res * ((u : ℂ) + (β : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * T_res * (u : ℂ)) := fun u ↦ by
    have hcritC : (T_res : ℂ) * (β : ℂ) = 1 := by exact_mod_cast hcrit
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (T_res : ℂ) * ((u : ℂ) + (β : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (T_res : ℂ) * (u : ℂ) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
      calc 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (T_res : ℂ) * ((u : ℂ) + (β : ℂ))
          = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (T_res : ℂ) * (u : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((T_res : ℂ) * (β : ℂ)) := by ring
        _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (T_res : ℂ) * (u : ℂ) +
              (k : ℂ) * (2 * Real.pi * Complex.I) := by rw [hcritC, mul_one]; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsum12 := intervalIntegral.integral_add
    (hG_sub_cont.intervalIntegrable (μ := volume) (-(β / 2)) (β / 2))
    (hG_cont.intervalIntegrable (μ := volume) (-(β / 2)) (β / 2))
  have hsum123 := intervalIntegral.integral_add (f := fun u ↦ G (u - β) + G u)
    (g := fun u ↦ G (u + β))
    ((hG_sub_cont.add hG_cont).intervalIntegrable (μ := volume) (-(β / 2)) (β / 2))
    (hG_add_cont.intervalIntegrable (μ := volume) (-(β / 2)) (β / 2))
  rw [hfull, hsplit, hleft_int, hright_int, ← hsum12, ← hsum123]
  have hcongr : (∫ u in -(β / 2)..(β / 2), (G (u - β) + G u + G (u + β))) =
      ∫ u in -(β / 2)..(β / 2),
        (T_res : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * T_res * u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu_mem : u ∈ Set.Icc (-(β / 2)) (β / 2) := by
      rwa [Set.uIcc_of_le (by linarith)] at hu
    dsimp only [G]
    push_cast
    rw [hper_sub u, hper_add u, ← add_mul, ← add_mul]
    congr 1
    norm_cast
    exact meyerFreqWindowReal_fold_sq_sum hT hε h2ε hu_mem
  rw [hcongr]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      intervalIntegral.integral_const, sub_neg_eq_add, add_halves, Complex.real_smul,
      kroneckerDelta_zero]
    exact_mod_cast (mul_comm β T_res).trans hcrit
  · rw [intervalIntegral.integral_const_mul]
    let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ) * (T_res : ℂ)
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hk)) (Complex.ofReal_ne_zero.mpr hT.ne')
    have hderiv : ∀ u ∈ Set.uIcc (-(β / 2)) (β / 2),
        HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (u : ℂ))) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c u := by
        have hsmul : HasDerivAt (fun x : ℝ ↦ x • c) ((1 : ℝ) • c) u :=
          (hasDerivAt_id u).smul_const c
        rwa [show (fun x : ℝ ↦ x • c) = fun x : ℝ ↦ c * (x : ℂ) by
          ext x; rw [Complex.real_smul, mul_comm], one_smul] at hsmul
      convert h1.cexp.div_const c using 1
      exact (mul_div_cancel_right₀ _ hc).symm
    have hint :
        IntervalIntegrable (fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) volume (-(β / 2)) (β / 2) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    have hrewrite :
        (∫ u in -(β / 2)..(β / 2),
          Complex.exp (2 * Real.pi * Complex.I * (k : ℝ) * T_res * u)) =
        ∫ u in -(β / 2)..(β / 2), Complex.exp (c * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [c]; congr 1
    rw [hrewrite, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper_end :
        Complex.exp (c * ((β / 2 : ℝ) : ℂ)) = Complex.exp (c * ((-(β / 2) : ℝ) : ℂ)) := by
      have hcritC : (T_res : ℂ) * (β : ℂ) = 1 := by exact_mod_cast hcrit
      have hdiff : c * ((β / 2 : ℝ) : ℂ) =
          c * ((-(β / 2) : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]; push_cast
        calc 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (T_res : ℂ) * ((β : ℂ) / 2)
            = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (T_res : ℂ) * -((β : ℂ) / 2) +
                2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((T_res : ℂ) * (β : ℂ)) := by ring
          _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (T_res : ℂ) * -((β : ℂ) / 2) +
                (k : ℂ) * (2 * Real.pi * Complex.I) := by rw [hcritC, mul_one]; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper_end, sub_self, mul_zero, kroneckerDelta_of_ne hk]

private lemma integrable_sub_sq_mul_norm_sq_schwartz (f : 𝓢(ℝ, ℂ)) (c : ℝ) :
    Integrable (fun x : ℝ ↦ (x - c) ^ 2 * ‖f x‖ ^ 2) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (x - c) ^ 2 * ‖f x‖ ^ 2) volume :=
    (((continuous_id.sub continuous_const).pow 2).mul
      (f.continuous.norm.pow 2)).aestronglyMeasurable
  let M : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  have hbound : Integrable (fun x : ℝ ↦ (2 * M) * (‖x‖ ^ 2 * ‖f x‖) + (2 * c ^ 2 * M) * ‖f x‖)
      volume :=
    ((f.integrable_pow_mul volume 2).const_mul (2 * M)).add (f.integrable.norm.const_mul _)
  refine hbound.mono' hmeas (.of_forall fun x ↦ ?_)
  have hfx : ‖f x‖ ≤ M := SchwartzMap.norm_le_seminorm ℝ f x
  have hsq : (x - c) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * c ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (x + c)]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), sq (‖f x‖)]
  calc (x - c) ^ 2 * (‖f x‖ * ‖f x‖)
      = (x - c) ^ 2 * ‖f x‖ * ‖f x‖ := by ring
    _ ≤ (2 * ‖x‖ ^ 2 + 2 * c ^ 2) * M * ‖f x‖ := by gcongr
    _ = (2 * M) * (‖x‖ ^ 2 * ‖f x‖) + (2 * c ^ 2 * M) * ‖f x‖ := by ring

/-- At any undercritical sampling density ($\mathcal{T} > 0$, $\mathcal{F} > 0$,
$\mathcal{T}\mathcal{F} > 1$), there exists a Schwartz pulse $\varphi \in \mathcal{S}(\mathbb{R},
\mathbb{C})$ generating a globally orthogonal (and self-biorthogonal) WH set such that both
$\varphi$ and $\mathcal{F}\varphi$ belong to $W_0(\mathbb{R})$ and have finite second moments
around every time and frequency center. -/
theorem exists_wellLocalized_isGloballyOrthogonal_of_one_lt_mul
    {T_res F_res : ℝ} (hT : 0 < T_res) (hF : 0 < F_res) (hunder : 1 < T_res * F_res) :
    ∃ φ : 𝓢(ℝ, ℂ),
      IsGloballyOrthogonal φ T_res F_res ∧
      IsGloballyBiorthogonal φ φ T_res F_res ∧
      Gabor.MemWienerAmalgamCont φ ∧
      Gabor.MemWienerAmalgamCont (𝓕 (φ : ℝ → ℂ)) ∧
      (∀ t₀ : ℝ, Integrable (fun t : ℝ ↦ (t - t₀) ^ 2 * ‖φ t‖ ^ 2) volume) ∧
      (∀ ξ₀ : ℝ, Integrable (fun ξ : ℝ ↦ (ξ - ξ₀) ^ 2 * ‖𝓕 (φ : ℝ → ℂ) ξ‖ ^ 2) volume) := by
  let β : ℝ := 1 / T_res
  have hβ_pos : 0 < β := one_div_pos.mpr hT
  have hcrit : T_res * β = 1 := mul_one_div_cancel hT.ne'
  have hβ_lt : β < F_res := (div_lt_iff₀' hT).mpr hunder
  let ε : ℝ := min β (F_res - β) / 4
  have hε : 0 < ε := div_pos (lt_min hβ_pos (sub_pos.mpr hβ_lt)) (by norm_num)
  have h2ε : 2 * ε ≤ β / 2 := by
    have : ε ≤ β / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hsep : β + 2 * ε < F_res := by
    have : ε ≤ (F_res - β) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  let ψ : 𝓢(ℝ, ℂ) :=
    (hasCompactSupport_meyerFreqWindow T_res β hε).toSchwartzMap
      (contDiff_meyerFreqWindow T_res β ε)
  let φ : 𝓢(ℝ, ℂ) := 𝓕⁻ ψ
  have hFφ_coe : 𝓕 (φ : ℝ → ℂ) = (ψ : ℝ → ℂ) := by
    rw [← SchwartzMap.fourier_coe]
    exact congrArg DFunLike.coe (FourierTransform.fourier_fourierInv_eq ψ)
  have hψ_coe : (ψ : ℝ → ℂ) = meyerFreqWindow T_res β ε := rfl
  have horth : IsGloballyOrthogonal φ T_res F_res := by
    rw [isGloballyOrthogonal_def]
    intro m n m' n'
    have hφ1 : Integrable (φ : ℝ → ℂ) volume := φ.integrable
    have hφ2 : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
    have hψ2 : MemLp (ψ : ℝ → ℂ) 2 volume := ψ.memLp 2 volume
    have hF_toLp : Lp.fourierTransformₗᵢ ℝ ℂ (hφ2.toLp φ) = hψ2.toLp ψ :=
      Lp.ext ((hφ1.coeFn_fourier_toLp hφ2).trans (by rw [hFφ_coe]; exact hψ2.coeFn_toLp.symm))
    have hfour_wh : ∀ a b : ℤ,
        Lp.fourierTransformₗᵢ ℝ ℂ
            ((memLp_whShift hφ2 T_res F_res a b).toLp (whShift φ T_res F_res a b)) =
          Gabor.timeFreqShiftLp (F_res * (b : ℝ)) (-(T_res * (a : ℝ))) (hψ2.toLp ψ) :=
      fun a b ↦ by
        rw [toLp_whShift_eq_smul_gaborSystemLp hφ2 T_res F_res a b, map_smul,
          Gabor.gaborSystemLp_apply, Gabor.fourierTransform_timeFreqShiftLp, hF_toLp, smul_smul,
          ← Complex.exp_add]
        dsimp only
        have harg : -2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (T_res : ℂ)) *
              ((b : ℂ) * (F_res : ℂ)) +
            2 * (Real.pi : ℂ) * Complex.I * ((T_res : ℂ) * (a : ℂ)) *
              ((F_res : ℂ) * (b : ℂ)) = 0 := by ring
        push_cast
        rw [harg, Complex.exp_zero, one_smul, mul_comm F_res (b : ℝ), mul_comm T_res (a : ℝ)]
    rw [l2Inner_eq_inner_toLp (memLp_whShift hφ2 T_res F_res m n)
        (memLp_whShift hφ2 T_res F_res m' n'),
      ← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map, hfour_wh m n, hfour_wh m' n', L2.inner_def]
    have hinner_eq :
        (∫ ξ : ℝ,
          ⟪(Gabor.timeFreqShiftLp (F_res * (n' : ℝ)) (-(T_res * (m' : ℝ))) (hψ2.toLp ψ) :
              ℝ → ℂ) ξ,
            (Gabor.timeFreqShiftLp (F_res * (n : ℝ)) (-(T_res * (m : ℝ))) (hψ2.toLp ψ) :
              ℝ → ℂ) ξ⟫_ℂ) =
        ∫ ξ : ℝ, meyerFreqWindow T_res β ε (ξ - F_res * (n : ℝ)) *
          starRingEnd ℂ (meyerFreqWindow T_res β ε (ξ - F_res * (n' : ℝ))) *
          Complex.exp (2 * Real.pi * Complex.I * ((m' - m : ℤ) : ℝ) * T_res * ξ) := by
      refine integral_congr_ae ?_
      filter_upwards [Gabor.coeFn_timeFreqShiftLp_toLp (F_res * (n : ℝ)) (-(T_res * (m : ℝ))) hψ2,
        Gabor.coeFn_timeFreqShiftLp_toLp (F_res * (n' : ℝ)) (-(T_res * (m' : ℝ))) hψ2]
        with ξ hξ1 hξ2
      rw [RCLike.inner_apply, hξ1, hξ2, Gabor.timeFreqShiftFun_apply, Gabor.timeFreqShiftFun_apply,
        hψ_coe, map_mul, ← Complex.exp_conj]
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_neg]
      rw [mul_comm (Complex.exp _) (meyerFreqWindow _ _ _ _),
        mul_comm (Complex.exp _) (starRingEnd ℂ _), mul_mul_mul_comm, ← Complex.exp_add]
      congr 1; congr 1; push_cast; ring
    rw [hinner_eq]
    by_cases hn : n = n'
    · subst hn
      rw [sub_self, kroneckerDelta_zero, mul_one,
        ← MeasureTheory.integral_add_right_eq_self _ (F_res * (n : ℝ))]
      trans (Complex.exp (2 * Real.pi * Complex.I * ((m' - m : ℤ) : ℝ) * T_res *
          (F_res * (n : ℝ))) *
        ∫ η : ℝ, meyerFreqWindow T_res β ε η * starRingEnd ℂ (meyerFreqWindow T_res β ε η) *
          Complex.exp (2 * Real.pi * Complex.I * ((m' - m : ℤ) : ℝ) * T_res * η))
      · rw [← MeasureTheory.integral_const_mul]
        refine integral_congr_ae (.of_forall fun η ↦ ?_)
        dsimp only
        rw [add_sub_cancel_right]
        have hexp : Complex.exp (2 * Real.pi * Complex.I * ((m' - m : ℤ) : ℝ) * T_res *
              ((η + F_res * (n : ℝ) : ℝ) : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * ((m' - m : ℤ) : ℝ) * T_res *
                (F_res * (n : ℝ))) *
              Complex.exp (2 * Real.pi * Complex.I * ((m' - m : ℤ) : ℝ) * T_res * η) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      · rw [integral_meyerFreqWindow_sq_mul_exp hT hcrit hε h2ε (m' - m),
          kroneckerDelta_sub_comm m m']
        by_cases hm : m' - m = 0
        · simp [hm]
        · simp [kroneckerDelta_of_ne hm]
    · have hzero : ∀ ξ : ℝ,
          meyerFreqWindow T_res β ε (ξ - F_res * (n : ℝ)) *
            starRingEnd ℂ (meyerFreqWindow T_res β ε (ξ - F_res * (n' : ℝ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((m' - m : ℤ) : ℝ) * T_res * ξ) = 0 := by
        intro ξ
        by_cases h1 : ξ - F_res * (n : ℝ) ∈ Set.Ioo (-(β / 2 + ε)) (β / 2 + ε)
        · have h2 : ξ - F_res * (n' : ℝ) ∉ Set.Ioo (-(β / 2 + ε)) (β / 2 + ε) := fun h2 ↦ by
            have hdiff_lt : |F_res * ((n' : ℝ) - (n : ℝ))| < β + 2 * ε := by
              have h1abs : |ξ - F_res * (n : ℝ)| < β / 2 + ε := abs_lt.mpr h1
              have h2abs : |ξ - F_res * (n' : ℝ)| < β / 2 + ε := abs_lt.mpr h2
              have heq : F_res * ((n' : ℝ) - (n : ℝ)) =
                  (ξ - F_res * (n : ℝ)) - (ξ - F_res * (n' : ℝ)) := by ring
              rw [heq]
              exact (abs_sub _ _).trans_lt (by linarith)
            have hdiff_ge : F_res ≤ |F_res * ((n' : ℝ) - (n : ℝ))| := by
              rw [abs_mul, abs_of_pos hF]
              have h1le : (1 : ℝ) ≤ |(n' : ℝ) - (n : ℝ)| := by
                have hne : n' - n ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
                exact_mod_cast Int.one_le_abs hne
              calc F_res = F_res * 1 := (mul_one F_res).symm
                _ ≤ F_res * |(n' : ℝ) - (n : ℝ)| := mul_le_mul_of_nonneg_left h1le hF.le
            linarith
          rw [meyerFreqWindow_eq_zero_of_not_mem_Ioo T_res β hε h2, map_zero, mul_zero, zero_mul]
        · rw [meyerFreqWindow_eq_zero_of_not_mem_Ioo T_res β hε h1, zero_mul, zero_mul]
      simp_rw [hzero, MeasureTheory.integral_zero, kroneckerDelta_of_ne (sub_ne_zero.mpr hn),
        mul_zero]
  refine ⟨φ, horth, (isGloballyOrthogonal_iff_isGloballyBiorthogonal_self φ T_res F_res).mp horth,
    Gabor.memWienerAmalgamCont_schwartz φ, ?_,
    fun t₀ ↦ integrable_sub_sq_mul_norm_sq_schwartz φ t₀, fun ξ₀ ↦ ?_⟩
  · rw [hFφ_coe]; exact Gabor.memWienerAmalgamCont_schwartz ψ
  · rw [hFφ_coe]; exact integrable_sub_sq_mul_norm_sq_schwartz ψ ξ₀

private def ratStripMeasure (p : ℕ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) (1 / (p : ℝ))))

private lemma isFiniteMeasure_Ico_real (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ico a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩

private lemma iUnion_Ico_div_fin {p : ℕ} (hp : 0 < p) :
    (⋃ r : Fin p, Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))) =
      Set.Ico (0 : ℝ) 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  ext y; simp only [Set.mem_iUnion, Set.mem_Ico]; constructor
  · rintro ⟨r, h1, h2⟩
    exact ⟨(div_nonneg (Nat.cast_nonneg _) hp_pos.le).trans h1,
      h2.trans_le ((div_le_one hp_pos).mpr (by exact_mod_cast r.isLt))⟩
  · rintro ⟨hy0, hy1⟩
    have hpy0 : 0 ≤ (p : ℝ) * y := mul_nonneg hp_pos.le hy0
    let k : ℕ := ⌊(p : ℝ) * y⌋₊
    have hk_lt : k < p := (Nat.floor_lt hpy0).mpr (by nlinarith)
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · dsimp only
      rw [div_le_iff₀ hp_pos]
      exact (Nat.floor_le hpy0).trans_eq (mul_comm _ _)
    · dsimp only
      rw [lt_div_iff₀ hp_pos]
      exact (mul_comm _ _).symm.trans_lt (Nat.lt_floor_add_one ((p : ℝ) * y))

private lemma pairwiseDisjoint_Ico_div_fin {p : ℕ} (hp : 0 < p) :
    Pairwise (Function.onFun Disjoint fun r : Fin p ↦
      Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  intro r₁ r₂ hne; rw [Function.onFun, Set.disjoint_left]; intro y ⟨h1, h2⟩ ⟨h3, h4⟩
  have ha' : r₁.val < r₂.val + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hp_pos).mp (h1.trans_lt h4)
  have hb' : r₂.val < r₁.val + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hp_pos).mp (h3.trans_lt h2)
  exact hne (Fin.ext (by omega))

private lemma measurePreserving_add_div_ratStrip {p : ℕ} (hp : 0 < p) (r : Fin p) :
    MeasurePreserving (fun u : ℝ × ℝ ↦ (u.1, u.2 + (r : ℝ) / (p : ℝ))) (ratStripMeasure p)
      ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))))) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpre : (fun x : ℝ ↦ x + (r : ℝ) / (p : ℝ)) ⁻¹'
      Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ)) =
      Set.Ico (0 : ℝ) (1 / (p : ℝ)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ico]
    rw [show (((r : ℕ) + 1 : ℝ) / (p : ℝ)) = 1 / (p : ℝ) + (r : ℝ) / (p : ℝ) by
      field_simp [hpR]; ring]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  exact (MeasurePreserving.id (volume.restrict (Set.Ico (0 : ℝ) 1))).prod
    (hpre ▸ (measurePreserving_add_right volume ((r : ℝ) / (p : ℝ))).restrict_preimage_emb
      (measurableEmbedding_addRight _) _)

private lemma ratStrip_prod_le_unitSquare {p : ℕ} (hp : 0 < p) (r : Fin p) :
    ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))))) ≤
      Gabor.unitSquareMeasure := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hsub : Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ)) ⊆ Set.Ico (0 : ℝ) 1 :=
    fun _ ⟨h1, h2⟩ ↦ ⟨(div_nonneg (Nat.cast_nonneg _) hp_pos.le).trans h1,
      h2.trans_le ((div_le_one hp_pos).mpr (by exact_mod_cast r.isLt))⟩
  rw [Gabor.unitSquareMeasure_def]
  exact Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)

private lemma integral_finset_sum_measure_rat {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) (μ : ι → Measure α)
    {f : α → E} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) ∧ ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a t ha ih =>
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int : Integrable f (μ a) := hf a (Finset.mem_insert_self a t)
    exact ⟨by rw [Finset.sum_insert ha]; exact ha_int.add_measure ht_int,
      by rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure ha_int ht_int, ht_eq]⟩

private lemma integral_unitSquare_eq_sum_ratStrip
    {p : ℕ} (hp : 0 < p) {G : ℝ × ℝ → ℂ} (hG : Integrable G Gabor.unitSquareMeasure) :
    Integrable (fun u : ℝ × ℝ ↦ ∑ r : Fin p, G (u.1, u.2 + (r : ℝ) / (p : ℝ)))
        (ratStripMeasure p) ∧
      ∫ u, G u ∂Gabor.unitSquareMeasure =
        ∫ u, (∑ r : Fin p, G (u.1, u.2 + (r : ℝ) / (p : ℝ))) ∂(ratStripMeasure p) := by
  let ν : Fin p → Measure (ℝ × ℝ) := fun r ↦ (volume.restrict (Set.Ico (0 : ℝ) 1)).prod
    (volume.restrict (Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))))
  have hsum_meas : Gabor.unitSquareMeasure = ∑ r : Fin p, ν r := by
    have hμ : volume.restrict (Set.Ico (0 : ℝ) 1) = Measure.sum fun r : Fin p ↦
        volume.restrict (Set.Ico ((r : ℝ) / (p : ℝ)) (((r : ℕ) + 1 : ℝ) / (p : ℝ))) := by
      rw [← iUnion_Ico_div_fin hp,
        Measure.restrict_iUnion (pairwiseDisjoint_Ico_div_fin hp) (fun _ ↦ measurableSet_Ico)]
    rw [Gabor.unitSquareMeasure_def]
    nth_rw 2 [hμ]
    rw [Measure.prod_sum_right, Measure.sum_fintype]
  have hG_r : ∀ r : Fin p, Integrable G (ν r) := fun r ↦
    hG.mono_measure (ratStrip_prod_le_unitSquare hp r)
  have hemb : ∀ r : Fin p,
      MeasurableEmbedding (fun u : ℝ × ℝ ↦ (u.1, u.2 + (r : ℝ) / (p : ℝ))) := fun r ↦
    ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.addRight ((r : ℝ) / (p : ℝ)))).measurableEmbedding
  have hG_strip : ∀ r : Fin p,
      Integrable (fun u : ℝ × ℝ ↦ G (u.1, u.2 + (r : ℝ) / (p : ℝ))) (ratStripMeasure p) := fun r ↦
    ((measurePreserving_add_div_ratStrip hp r).integrable_comp_emb (hemb r)).mpr (hG_r r)
  refine ⟨integrable_finsetSum Finset.univ fun r _ ↦ hG_strip r, ?_⟩
  rw [integral_finsetSum Finset.univ fun r _ ↦ hG_strip r, hsum_meas,
    (integral_finset_sum_measure_rat Finset.univ ν fun r _ ↦ hG_r r).2]
  exact Finset.sum_congr rfl fun r _ ↦
    ((measurePreserving_add_div_ratStrip hp r).integral_comp (hemb r) G).symm

private lemma ae_eq_zero_ratStripMeasure_of_forall_fourier_eq_zero
    {p : ℕ} (hp : 0 < p) {H : ℝ × ℝ → ℂ} (hH : Integrable H (ratStripMeasure p))
    (hfour : ∀ k l : ℤ,
      ∫ u : ℝ × ℝ,
        Complex.exp (2 * Real.pi * Complex.I *
          ((l : ℂ) * (u.1 : ℂ) - ((p * k : ℤ) : ℂ) * (u.2 : ℂ))) * H u
          ∂(ratStripMeasure p) = 0) :
    H =ᵐ[ratStripMeasure p] 0 := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  let μ₂ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) (1 / (p : ℝ)))
  have _ : IsFiniteMeasure μ₁ := isFiniteMeasure_Ico_real 0 1
  have _ : IsFiniteMeasure μ₂ := isFiniteMeasure_Ico_real 0 (1 / (p : ℝ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp_inv_pos : (0 : ℝ) < 1 / (p : ℝ) := one_div_pos.mpr hp_pos
  let c : ℤ → ℝ → ℂ := fun k t ↦
    ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (p : ℂ) * (k : ℂ) * (x : ℂ)) * H (t, x) ∂μ₂
  have hc_ae : ∀ k : ℤ, c k =ᵐ[μ₁] 0 := fun k ↦ by
    have hprod_int : Integrable (fun u : ℝ × ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (p : ℂ) * (k : ℂ) * (u.2 : ℂ)) * H u)
        (μ₁.prod μ₂) :=
      hH.bdd_mul (c := 1) (by fun_prop : Continuous fun u : ℝ × ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (p : ℂ) * (k : ℂ) * (u.2 : ℂ))).aestronglyMeasurable
        (.of_forall fun u ↦ by
          rw [show -2 * (Real.pi : ℂ) * Complex.I * (p : ℂ) * (k : ℂ) * (u.2 : ℂ) =
            ((-2 * Real.pi * (p : ℝ) * (k : ℝ) * u.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I])
    have hc_int_Ioc : Integrable (c k) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]; exact hprod_int.integral_prod_left
    have hfc : ∀ n : ℤ, fourierCoeffOn zero_lt_one (c k) n = 0 := fun n ↦ by
      rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul,
        intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
      have hprod2 : Integrable (fun u : ℝ × ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I *
            (((-n : ℤ) : ℂ) * (u.1 : ℂ) - ((p * k : ℤ) : ℂ) * (u.2 : ℂ))) * H u)
          (μ₁.prod μ₂) :=
        hH.bdd_mul (c := 1) (by fun_prop : Continuous fun u : ℝ × ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I *
            (((-n : ℤ) : ℂ) * (u.1 : ℂ) - ((p * k : ℤ) : ℂ) * (u.2 : ℂ)))).aestronglyMeasurable
          (.of_forall fun u ↦ by
            rw [show 2 * (Real.pi : ℂ) * Complex.I *
                (((-n : ℤ) : ℂ) * (u.1 : ℂ) - ((p * k : ℤ) : ℂ) * (u.2 : ℂ)) =
              ((2 * Real.pi * ((-n : ℝ) * u.1 - ((p * k : ℤ) : ℝ) * u.2) : ℝ) : ℂ) *
                Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I])
      have h0 := hfour k (-n)
      rw [ratStripMeasure, integral_prod _ hprod2] at h0
      rw [← h0]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [fourier_coe_apply, smul_eq_mul, c, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun _ ↦ by
        dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)
    have hae_Ioc :=
      ae_eq_zero_of_forall_fourierCoeffOn_eq_zero_integrable_wh zero_lt_one hc_int_Ioc hfc
    rwa [← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hae_Ioc
  have hslice_ae : ∀ᵐ t ∂μ₁, ∀ᵐ x ∂μ₂, H (t, x) = 0 := by
    filter_upwards [ae_all_iff.mpr hc_ae, hH.prod_right_ae] with t hct ht_int
    have ht_Ioc : Integrable (fun x : ℝ ↦ H (t, x))
        (volume.restrict (Set.Ioc (0 : ℝ) (1 / (p : ℝ)))) := by
      rwa [← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    have hfc2 : ∀ n : ℤ, fourierCoeffOn hp_inv_pos (fun x : ℝ ↦ H (t, x)) n = 0 := fun n ↦ by
      rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one_div,
        intervalIntegral.integral_of_le hp_inv_pos.le, ← Measure.restrict_congr_set Ico_ae_eq_Ioc,
        Complex.real_smul]
      have heq :
          (∫ x : ℝ, fourier (-n) (x : AddCircle (1 / (p : ℝ))) • H (t, x) ∂μ₂) = c n t := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [fourier_coe_apply, smul_eq_mul]; congr 2
        have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
        push_cast; field_simp [hpC]
      have hcnt : c n t = 0 := hct n
      rw [heq, hcnt, mul_zero]
    have hae_Ioc :=
      ae_eq_zero_of_forall_fourierCoeffOn_eq_zero_integrable_wh hp_inv_pos ht_Ioc hfc2
    rwa [← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hae_Ioc
  obtain ⟨H', hH'_meas, hH'_eq⟩ := hH.aestronglyMeasurable
  have hH'_slice : ∀ᵐ t ∂μ₁, ∀ᵐ x ∂μ₂, H' (t, x) = 0 := by
    filter_upwards [hslice_ae, Measure.ae_ae_of_ae_prod hH'_eq] with t ht1 ht2
    filter_upwards [ht1, ht2] with x hx1 hx2
    exact hx2.symm.trans hx1
  exact hH'_eq.trans ((Measure.ae_prod_iff_ae_ae
    (hH'_meas.measurable (measurableSet_singleton 0))).mpr hH'_slice)

private lemma not_unitSquare_fourier_biorthogonal_of_lt
    {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (ZG ZΓ : Fin q → Lp ℂ 2 Gabor.unitSquareMeasure)
    (hfour : ∀ (s s' : Fin q) (k l : ℤ),
      ∫ u : ℝ × ℝ,
        Complex.exp (2 * Real.pi * Complex.I *
          ((l : ℂ) * (u.1 : ℂ) - ((p * k : ℤ) : ℂ) * (u.2 : ℂ))) *
          (ZG s u * starRingEnd ℂ (ZΓ s' u)) ∂Gabor.unitSquareMeasure =
        if s = s' ∧ k = 0 ∧ l = 0 then 1 else 0) : False := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have _ : IsFiniteMeasure (ratStripMeasure p) := by
    have _ := isFiniteMeasure_Ico_real 0 1
    have _ := isFiniteMeasure_Ico_real 0 (1 / (p : ℝ))
    rw [ratStripMeasure]; infer_instance
  let Φ : Fin q → Fin q → ℝ × ℝ → ℂ := fun s s' u ↦
    ∑ r : Fin p,
      ZG s (u.1, u.2 + (r : ℝ) / (p : ℝ)) *
        starRingEnd ℂ (ZΓ s' (u.1, u.2 + (r : ℝ) / (p : ℝ)))
  have hΦ_ae : ∀ s s' : Fin q,
      ∀ᵐ u ∂(ratStripMeasure p), Φ s s' u = if s = s' then (p : ℂ) else 0 := fun s s' ↦ by
    have hP_int : Integrable (fun u ↦ ZG s u * starRingEnd ℂ (ZΓ s' u))
        Gabor.unitSquareMeasure :=
      (L2.integrable_inner (𝕜 := ℂ) (ZΓ s') (ZG s)).congr
        (.of_forall fun u ↦ by dsimp only; rw [RCLike.inner_apply, mul_comm])
    have hΦ_int : Integrable (Φ s s') (ratStripMeasure p) :=
      (integral_unitSquare_eq_sum_ratStrip hp hP_int).1
    let C_target : ℝ × ℝ → ℂ := fun _ ↦ if s = s' then (p : ℂ) else 0
    have hC_int : Integrable C_target (ratStripMeasure p) := integrable_const _
    have hdiff_four : ∀ k l : ℤ,
        ∫ u : ℝ × ℝ,
          Complex.exp (2 * Real.pi * Complex.I *
            ((l : ℂ) * (u.1 : ℂ) - ((p * k : ℤ) : ℂ) * (u.2 : ℂ))) *
            (Φ s s' u - C_target u) ∂(ratStripMeasure p) = 0 := fun k l ↦ by
      let E_phase : ℝ × ℝ → ℂ := fun u ↦
        Complex.exp (2 * Real.pi * Complex.I *
          ((l : ℂ) * (u.1 : ℂ) - ((p * k : ℤ) : ℂ) * (u.2 : ℂ)))
      have hE_cont : Continuous E_phase := by dsimp [E_phase]; fun_prop
      have hE_norm : ∀ u : ℝ × ℝ, ‖E_phase u‖ ≤ 1 := fun u ↦ by
        dsimp [E_phase]
        rw [show 2 * (Real.pi : ℂ) * Complex.I *
            ((l : ℂ) * (u.1 : ℂ) - ((p * k : ℤ) : ℂ) * (u.2 : ℂ)) =
          ((2 * Real.pi * ((l : ℝ) * u.1 - ((p * k : ℤ) : ℝ) * u.2) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hΦE_int : Integrable (fun u ↦ E_phase u * Φ s s' u) (ratStripMeasure p) :=
        hΦ_int.bdd_mul hE_cont.aestronglyMeasurable (.of_forall hE_norm)
      have hCE_int : Integrable (fun u ↦ E_phase u * C_target u) (ratStripMeasure p) :=
        hC_int.bdd_mul hE_cont.aestronglyMeasurable (.of_forall hE_norm)
      have hsub_eq :
          (∫ u : ℝ × ℝ, E_phase u * (Φ s s' u - C_target u) ∂(ratStripMeasure p)) =
            (∫ u : ℝ × ℝ, E_phase u * Φ s s' u ∂(ratStripMeasure p)) -
              ∫ u : ℝ × ℝ, E_phase u * C_target u ∂(ratStripMeasure p) := by
        simp_rw [mul_sub]; exact integral_sub hΦE_int hCE_int
      rw [hsub_eq, sub_eq_zero]
      have hEP_int : Integrable (fun u ↦ E_phase u * (ZG s u * starRingEnd ℂ (ZΓ s' u)))
          Gabor.unitSquareMeasure :=
        hP_int.bdd_mul hE_cont.aestronglyMeasurable (.of_forall hE_norm)
      have hfold := (integral_unitSquare_eq_sum_ratStrip hp hEP_int).2
      have hper_phase : ∀ (u : ℝ × ℝ) (r : Fin p),
          E_phase (u.1, u.2 + (r : ℝ) / (p : ℝ)) = E_phase u := fun u r ↦ by
        dsimp [E_phase]
        have hsplit :
            2 * (Real.pi : ℂ) * Complex.I *
              ((l : ℂ) * (u.1 : ℂ) -
                ((p * k : ℤ) : ℂ) * ((u.2 + (r : ℝ) / (p : ℝ) : ℝ) : ℂ)) =
            2 * (Real.pi : ℂ) * Complex.I *
              ((l : ℂ) * (u.1 : ℂ) - ((p * k : ℤ) : ℂ) * (u.2 : ℂ)) +
              ((-(k * (r : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
          push_cast; field_simp [hpC]; ring
        rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hlhs :
          (∫ u : ℝ × ℝ, E_phase u * Φ s s' u ∂(ratStripMeasure p)) =
            if s = s' ∧ k = 0 ∧ l = 0 then 1 else 0 := by
        rw [← hfour s s' k l, hfold]
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        dsimp [Φ]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [hper_phase u r]
      have hrhs :
          (∫ u : ℝ × ℝ, E_phase u * C_target u ∂(ratStripMeasure p)) =
            if s = s' ∧ k = 0 ∧ l = 0 then 1 else 0 := by
        by_cases hss' : s = s'
        · subst hss'
          simp only [C_target, ↓reduceIte, true_and]
          rw [ratStripMeasure]
          let f₁ : ℝ → ℂ := fun t ↦
            (p : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ))
          let f₂ : ℝ → ℂ := fun x ↦
            Complex.exp
              (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ) /
                ((1 / (p : ℝ) : ℝ) : ℂ))
          have hsplit :
              (fun u : ℝ × ℝ ↦ E_phase u * (p : ℂ)) = fun u : ℝ × ℝ ↦ f₁ u.1 * f₂ u.2 := by
            ext u; dsimp [E_phase, f₁, f₂]
            have h1 :
                2 * (Real.pi : ℂ) * Complex.I *
                  ((l : ℂ) * (u.1 : ℂ) - ((p * k : ℤ) : ℂ) * (u.2 : ℂ)) =
                2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (u.1 : ℂ) / ((1 : ℝ) : ℂ) +
                  2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (u.2 : ℂ) /
                    ((1 / (p : ℝ) : ℝ) : ℂ) := by
              have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
              push_cast; field_simp [hpC]; ring
            rw [h1, Complex.exp_add]
            simp only [Complex.ofReal_one]
            ring
          rw [hsplit, integral_prod_mul]
          dsimp [f₁, f₂]
          have hI1 := integral_Ico_exp_two_pi_I_scaled_wh zero_lt_one l
          simp only [Complex.ofReal_one] at hI1
          rw [integral_const_mul, hI1,
            integral_Ico_exp_two_pi_I_scaled_wh (one_div_pos.mpr hp_pos) (-k)]
          by_cases hk0 : k = 0 <;> by_cases hl0 : l = 0 <;>
            simp [hk0, hl0, Nat.cast_ne_zero.mpr hp.ne']
        · simp [C_target, hss']
      rw [hlhs, hrhs]
    filter_upwards [ae_eq_zero_ratStripMeasure_of_forall_fourier_eq_zero hp
      (hΦ_int.sub hC_int) hdiff_four] with _ hu
    exact sub_eq_zero.mp hu
  have hall_ae : ∀ᵐ u ∂(ratStripMeasure p), ∀ s s' : Fin q,
      Φ s s' u = if s = s' then (p : ℂ) else 0 :=
    ae_all_iff.mpr fun s ↦ ae_all_iff.mpr fun s' ↦ hΦ_ae s s'
  have hmeas_univ : ratStripMeasure p Set.univ ≠ 0 := by
    rw [ratStripMeasure, ← Set.univ_prod_univ, Measure.prod_prod,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      Real.volume_Ico, Real.volume_Ico, sub_zero, sub_zero, ENNReal.ofReal_one, one_mul]
    exact (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hp_pos)).ne'
  have hex_u : ∃ u₀ : ℝ × ℝ, ∀ s s' : Fin q, Φ s s' u₀ = if s = s' then (p : ℂ) else 0 := by
    by_contra hno
    push Not at hno
    have hempty : ({u : ℝ × ℝ | ∀ s s' : Fin q, Φ s s' u = if s = s' then (p : ℂ) else 0})ᶜ =
        Set.univ := Set.eq_univ_iff_forall.mpr fun u₀ ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall]
      exact hno u₀
    have hzero : ratStripMeasure p
        ({u : ℝ × ℝ | ∀ s s' : Fin q, Φ s s' u = if s = s' then (p : ℂ) else 0})ᶜ = 0 :=
      ae_iff.mp hall_ae
    rw [hempty] at hzero
    exact hmeas_univ hzero
  rcases hex_u with ⟨u₀, hu₀⟩
  let W : Matrix (Fin q) (Fin p) ℂ :=
    Matrix.of fun s r ↦ ZG s (u₀.1, u₀.2 + (r : ℝ) / (p : ℝ))
  let V : Matrix (Fin p) (Fin q) ℂ :=
    Matrix.of fun r s' ↦ ((p : ℂ)⁻¹) * starRingEnd ℂ (ZΓ s' (u₀.1, u₀.2 + (r : ℝ) / (p : ℝ)))
  have hWV : W * V = (1 : Matrix (Fin q) (Fin q) ℂ) := by
    ext s s'
    simp only [Matrix.mul_apply, W, V, Matrix.of_apply, Matrix.one_apply]
    have hsum :
        (∑ r : Fin p,
          ZG s (u₀.1, u₀.2 + (r : ℝ) / (p : ℝ)) *
            ((p : ℂ)⁻¹ * starRingEnd ℂ (ZΓ s' (u₀.1, u₀.2 + (r : ℝ) / (p : ℝ))))) =
        (p : ℂ)⁻¹ * Φ s s' u₀ := by
      dsimp [Φ]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hu₀ s s']
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    split_ifs <;> simp [hpC]
  have hrank_one : (1 : Matrix (Fin q) (Fin q) ℂ).rank = q := by
    simp [Matrix.rank_one]
  have hrank_le : (1 : Matrix (Fin q) (Fin q) ℂ).rank ≤ p := by
    rw [← hWV]; exact (Matrix.rank_mul_le_left W V).trans (Matrix.rank_le_width W)
  omega

/-- At rational overcritical sampling ($\mathcal{T} > 0$, $\mathcal{F} > 0$, $0 < p < q$, and
$\mathcal{T}\mathcal{F} = p / q < 1$), no pair of prototype pulses $g, \gamma \in L^2(\mathbb{R})$
satisfies global biorthogonality. -/
theorem not_isGloballyBiorthogonal_of_mul_eq_rat_lt
    {T_res F_res : ℝ} (hF : 0 < F_res) {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (hrat : T_res * F_res = (p : ℝ) / (q : ℝ)) {g γ : ℝ → ℂ}
    (hg : MemLp g 2 (volume : Measure ℝ)) (hγ : MemLp γ 2 (volume : Measure ℝ)) :
    ¬ IsGloballyBiorthogonal g γ T_res F_res := by
  intro hbiorth
  rw [isGloballyBiorthogonal_def] at hbiorth
  have hq : 0 < q := hp.trans hpq
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hgabor_inner : ∀ m n m' n' : ℤ,
      ⟪Gabor.gaborSystemLp (hγ.toLp γ) T_res F_res (m', n'),
        Gabor.gaborSystemLp (hg.toLp g) T_res F_res (m, n)⟫_ℂ =
        if m' = m ∧ n' = n then 1 else 0 := fun m n m' n' ↦ by
    have hm := hbiorth m n m' n'
    rw [l2Inner_eq_inner_toLp (memLp_whShift hg T_res F_res m n)
          (memLp_whShift hγ T_res F_res m' n'),
        toLp_whShift_eq_smul_gaborSystemLp hg T_res F_res m n,
        toLp_whShift_eq_smul_gaborSystemLp hγ T_res F_res m' n',
        inner_smul_left, inner_smul_right, starRingEnd_apply] at hm
    by_cases heq : m' = m ∧ n' = n
    · rcases heq with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, sub_self, kroneckerDelta_zero, mul_one] at hm ⊢
      have h1 :
          star (Complex.exp
              (-2 * Real.pi * Complex.I * ((m' : ℝ) * T_res) * ((n' : ℝ) * F_res))) *
            Complex.exp (-2 * Real.pi * Complex.I * ((m' : ℝ) * T_res) * ((n' : ℝ) * F_res)) =
          1 := by
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        convert Complex.exp_zero using 2
        simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
      rwa [← mul_assoc, h1, one_mul] at hm
    · simp only [heq, ↓reduceIte]
      have hne : m - m' ≠ 0 ∨ n - n' ≠ 0 := by
        by_contra hcon; push Not at hcon; exact heq ⟨by omega, by omega⟩
      have hdelta : kroneckerDelta (m - m') * kroneckerDelta (n - n') = 0 := by
        rcases hne with hm0 | hn0
        · rw [kroneckerDelta_of_ne hm0, zero_mul]
        · rw [kroneckerDelta_of_ne hn0, mul_zero]
      rw [hdelta, ← mul_assoc, mul_eq_zero, mul_eq_zero] at hm
      exact hm.resolve_left (not_or.mpr ⟨star_ne_zero.mpr (Complex.exp_ne_zero _),
        Complex.exp_ne_zero _⟩)
  have hc : (1 / F_res : ℝ) ≠ 0 := one_div_ne_zero hF.ne'
  let D := Lp.dilateLinearIsometryEquiv ℝ ℂ (1 / F_res) hc
  have hdil_shift : ∀ (f : Lp ℂ 2 (volume : Measure ℝ)) (m n : ℤ),
      D (Gabor.gaborSystemLp f T_res F_res (m, n)) =
        Gabor.timeFreqShiftLp (((p : ℝ) / (q : ℝ)) * (m : ℝ)) (n : ℝ) (D f) := fun f m n ↦ by
    rw [Gabor.gaborSystemLp_apply, Gabor.dilateLinearIsometryEquiv_timeFreqShiftLp hc]
    congr 1
    rw [← hrat]; field_simp [hF.ne']
  let fG : Fin q → Lp ℂ 2 (volume : Measure ℝ) := fun s ↦
    Gabor.translateLp (((p : ℝ) / (q : ℝ)) * (s : ℝ)) (D (hg.toLp g))
  let fΓ : Fin q → Lp ℂ 2 (volume : Measure ℝ) := fun s ↦
    Gabor.translateLp (((p : ℝ) / (q : ℝ)) * (s : ℝ)) (D (hγ.toLp γ))
  refine not_unitSquare_fourier_biorthogonal_of_lt hp hpq
    (fun s ↦ Gabor.zakTransformLp (fG s)) (fun s ↦ Gabor.zakTransformLp (fΓ s))
    fun s s' k l ↦ ?_
  let m : ℤ := (s : ℤ) + (q : ℤ) * k
  have hinner := hgabor_inner m l (s' : ℤ) 0
  rw [← D.inner_map_map, hdil_shift, hdil_shift, Int.cast_zero,
    Gabor.timeFreqShiftLp_apply (((p : ℝ) / (q : ℝ)) * ((s' : ℤ) : ℝ)) 0,
    Gabor.modulateLp_zero, Int.cast_natCast,
    show ((p : ℝ) / (q : ℝ)) * (m : ℝ) =
      ((p * k : ℤ) : ℝ) + ((p : ℝ) / (q : ℝ)) * (s : ℝ) by
      dsimp [m]; push_cast; field_simp [hq_ne]; ring,
    Gabor.timeFreqShiftLp_apply, Gabor.translateLp_add, ← Gabor.timeFreqShiftLp_apply,
    ← Gabor.zakTransformLp.inner_map_map] at hinner
  change ⟪Gabor.zakTransformLp (fΓ s'),
      Gabor.zakTransformLp (Gabor.timeFreqShiftLp ((p * k : ℤ) : ℝ) (l : ℝ) (fG s))⟫_ℂ =
    if (s' : ℤ) = m ∧ 0 = l then 1 else 0 at hinner
  have hcond : ((s' : ℤ) = m ∧ 0 = l) ↔ (s = s' ∧ k = 0 ∧ l = 0) := by
    dsimp [m]; constructor
    · rintro ⟨hm_eq, hl_eq⟩
      have hs_lt := s.isLt; have hs'_lt := s'.isLt
      have hk0 : k = 0 := by
        by_contra hknz
        rcases lt_or_gt_of_ne hknz with hlt | hgt
        · have : (q : ℤ) * k ≤ -(q : ℤ) := by nlinarith
          omega
        · have : (q : ℤ) ≤ (q : ℤ) * k := by nlinarith
          omega
      subst hk0
      exact ⟨Fin.ext (by omega), rfl, hl_eq.symm⟩
    · rintro ⟨rfl, rfl, rfl⟩; simp
  simp only [L2.inner_def, hcond] at hinner
  rw [← hinner]
  refine integral_congr_ae ?_
  filter_upwards [Gabor.coeFn_zakTransformLp_timeFreqShiftLp_int (p * k) l (fG s)] with u hu
  rw [RCLike.inner_apply, hu]; ring

/-- At rational overcritical sampling ($\mathcal{T} > 0$, $\mathcal{F} > 0$, $0 < p < q$, and
$\mathcal{T}\mathcal{F} = p / q < 1$), no prototype pulse $g \in L^2(\mathbb{R})$ satisfies global
orthogonality. -/
theorem not_isGloballyOrthogonal_of_mul_eq_rat_lt
    {T_res F_res : ℝ} (hF : 0 < F_res) {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (hrat : T_res * F_res = (p : ℝ) / (q : ℝ)) {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume : Measure ℝ)) :
    ¬ IsGloballyOrthogonal g T_res F_res := by
  rw [isGloballyOrthogonal_iff_isGloballyBiorthogonal_self]
  exact not_isGloballyBiorthogonal_of_mul_eq_rat_lt hF hp hpq hrat hg hg

/-- At arbitrary real overcritical sampling ($\mathcal{T} > 0$, $\mathcal{F} > 0$,
$\mathcal{T}\mathcal{F} < 1$), no prototype pulse $g \in L^2(\mathbb{R})$ satisfies global
orthogonality. -/
theorem not_isGloballyOrthogonal_of_mul_lt_one
    {T_res F_res : ℝ} (hT : 0 < T_res) (hF : 0 < F_res) (hover : T_res * F_res < 1)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume : Measure ℝ)) :
    ¬ IsGloballyOrthogonal g T_res F_res := fun horth ↦
  Gabor.not_orthonormal_gaborSystemLp_of_mul_lt_one hT.le hF.le hover
    ((isGloballyOrthogonal_iff_orthonormal_gaborSystemLp hg T_res F_res).mp horth)

/-- At arbitrary real overcritical sampling ($\mathcal{T} > 0$, $\mathcal{F} > 0$,
$\mathcal{T}\mathcal{F} < 1$), no pair of Gabor Bessel windows $(g, \gamma)$ satisfies global
biorthogonality. -/
theorem not_isGloballyBiorthogonal_of_mul_lt_one_of_isGaborBessel
    {T_res F_res : ℝ} (hT : 0 < T_res) (hF : 0 < F_res) (hover : T_res * F_res < 1)
    {g γ : ℝ → ℂ} (hg : Gabor.IsGaborBessel g T_res F_res)
    (hγ : Gabor.IsGaborBessel γ T_res F_res) :
    ¬ IsGloballyBiorthogonal g γ T_res F_res := fun hbio ↦
  Gabor.not_isBiorthogonalGabor_of_mul_lt_one hT.le hF.le hover hg hγ
    ((isGloballyBiorthogonal_iff_isBiorthogonalGabor hg.memLp_two hγ.memLp_two T_res F_res).mp
      hbio)

end Papers.arxiv_2301_06721
