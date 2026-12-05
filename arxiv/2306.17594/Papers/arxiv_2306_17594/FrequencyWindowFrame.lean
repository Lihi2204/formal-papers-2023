module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "On numerical realizations of Shannon's sampling theorem", arXiv:2306.17594,
   https://arxiv.org/abs/2306.17594, DOI: https://doi.org/10.1007/s43670-024-00087-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17594.FrequencyWindow

import Mathlib.Analysis.Fourier.AddCircle

/-!
# Frame and Riesz-Sequence Properties of Linear Frequency Window Translates

Formalization of the Bessel-sequence, non-orthonormal, and non-Riesz-sequence remark in
Section 3 (`\label{sec:frequency_window}`, lines 778–803) of Kircheis, Potts, and Tasche,
*On numerical realizations of Shannon's sampling theorem* (`arXiv:2306.17594`), under standard
Lean axioms.

## Main declarations

* `linTimeWindow_memLp`: `L²(ℝ, ℂ)` membership of `(1 / L) ψ_lin(· - k / L)`.
* `linTimeWindow_bessel_sequence`: Bessel-sequence bound `1 / L` on `L²(ℝ, ℂ)`.
* `linTimeWindow_no_lower_riesz_bound`: failure of any positive lower Riesz bound `A > 0` via
  alternating coefficients `c_k = (-1)^k` (`0 ≤ k < M`).
* `linTimeWindow_not_riesz_and_not_orthonormal`: non-Riesz and non-orthonormal characterization in
  `L²(ℝ, ℂ)`.

## Source correspondence (`Shannonsampl.tex`)

* `\label{sec:frequency_window}` Remark (lines 778–803): `linTimeWindow_memLp`,
  `linTimeWindow_bessel_sequence`, `linTimeWindow_no_lower_riesz_bound`,
  `linTimeWindow_not_riesz_and_not_orthonormal`

## Formalization Notes

None in Section 3.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter AddCircle
open scoped Topology FourierTransform InnerProductSpace SchwartzMap

namespace Papers.arxiv_2306_17594

section LinTimeWindowBesselHelpers

private lemma l2_norm_sq_eq_integral_fwf (F : Lp ℂ 2 volume) :
    ‖F‖ ^ 2 = ∫ x : ℝ, ‖(F : ℝ → ℂ) x‖ ^ 2 := by
  rw [← RCLike.ofReal_inj (K := ℂ)]
  have hre := inner_self_eq_norm_sq (𝕜 := ℂ) F
  rw [L2.inner_def] at hre
  have hint_int : Integrable (fun x : ℝ ↦ ‖(F : ℝ → ℂ) x‖ ^ 2) volume := by
    simpa using (Lp.memLp F).integrable_norm_rpow (by norm_num) (by norm_num)
  have hint : ∫ x : ℝ, ⟪(F : ℝ → ℂ) x, (F : ℝ → ℂ) x⟫_ℂ =
      ((∫ x : ℝ, ‖(F : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Complex.ofRealCLM_apply, RCLike.inner_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [← hre, hint]; rfl

private lemma invFourierWindow_eq_integral_Icc_fwf {L : ℝ} (_hL : 0 < L) {ψHat : ℝ → ℝ}
    (heven : Function.Even ψHat) (hint : IntervalIntegrable ψHat volume (-L / 2) (L / 2))
    (t : ℝ) :
    ((invFourierWindow L ψHat t : ℝ) : ℂ) =
      ∫ v in (-L / 2)..(L / 2),
        (ψHat v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) := by
  have hint_real : IntervalIntegrable (fun v : ℝ ↦ (ψHat v : ℂ)) volume (-L / 2) (L / 2) :=
    ⟨hint.1.ofReal, hint.2.ofReal⟩
  have hint_c : IntervalIntegrable
      (fun v : ℝ ↦ (ψHat v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)))
      volume (-L / 2) (L / 2) :=
    hint_real.mul_continuousOn (by fun_prop : Continuous fun v : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ))).continuousOn
  have hsub1 : uIcc (-L / 2) 0 ⊆ uIcc (-L / 2) (L / 2) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc_right (by linarith)
  have hsub2 : uIcc 0 (L / 2) ⊆ uIcc (-L / 2) (L / 2) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc_left (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_c.mono_set hsub1)
    (hint_c.mono_set hsub2)]
  have hneg : ∫ v in (-L / 2)..(0 : ℝ),
      (ψHat v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) =
      ∫ v in (0 : ℝ)..(L / 2),
        (ψHat v : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ))) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun v : ℝ ↦ (ψHat v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)))
      (a := (0 : ℝ)) (b := L / 2)
    simp only [neg_zero] at hcomp; rw [← neg_div] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [heven v]; congr 2; push_cast; ring
  have hint_c2 : IntervalIntegrable
      (fun v : ℝ ↦ (ψHat v : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ))))
      volume 0 (L / 2) :=
    (hint_real.mul_continuousOn (by fun_prop : Continuous fun v : ℝ ↦
      Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)))).continuousOn).mono_set hsub2
  rw [hneg, ← intervalIntegral.integral_add hint_c2 (hint_c.mono_set hsub2),
    invFourierWindow_apply, Complex.ofReal_mul, Complex.ofReal_ofNat,
    ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) +
      Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ))) =
      (2 * Real.cos (2 * Real.pi * v * t) : ℝ) := by
    rw [show 2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ) =
      ((2 * Real.pi * v * t : ℝ) : ℂ) * Complex.I by push_cast; ring, ← neg_mul, ← Complex.two_cos]
    push_cast; ring
  calc (2 : ℂ) * ((ψHat v * Real.cos (2 * Real.pi * v * t) : ℝ) : ℂ)
      = (ψHat v : ℂ) * ((2 * Real.cos (2 * Real.pi * v * t) : ℝ) : ℂ) := by push_cast; ring
    _ = (ψHat v : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ))) +
        (ψHat v : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) := by
      rw [add_comm, ← hexp, mul_add]

private lemma coeFn_fourierInv_toLp_fwf {g : ℝ → ℂ} (hg : Integrable g volume)
    (hg₂ : MemLp g 2 volume) :
    (⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hg₂.toLp g)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hg.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_
  change ((𝓕⁻ (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) φ = _
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hg hg₂.coeFn_toLp φ

private lemma fourierInv_apply_eq_fwf (g : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ g x = ∫ ξ : ℝ, g ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real]
  rw [mul_comm]; congr 2; push_cast; ring

private def linFreqAtom (N L : ℝ) (k : ℤ) (v : ℝ) : ℂ :=
  (((1 / L) * linFreqWindow N L v : ℝ) : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * (v : ℂ))

private lemma linFreqWindow_eq_zero_of_notMem_Icc {N L v : ℝ} (hNL : N < L)
    (hv : v ∉ Icc (-L / 2) (L / 2)) : linFreqWindow N L v = 0 := by
  have hge : L / 2 ≤ |v| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with h1 | h2
    · exact le_of_lt (lt_abs.mpr (Or.inr (by linarith)))
    · exact le_of_lt (lt_abs.mpr (Or.inl (by linarith)))
  exact linFreqWindow_eq_freqWindow N L ▸ freqWindow_eq_zero_of_le_abs hNL hge

private lemma linFreqAtom_integrable_and_memLp {N L : ℝ} (hN : 0 < N) (hNL : N < L) (k : ℤ) :
    Integrable (linFreqAtom N L k) volume ∧ MemLp (linFreqAtom N L k) 2 volume := by
  have hL : 0 < L := lt_trans hN hNL
  have hcont_lin : Continuous (linFreqWindow N L) :=
    linFreqWindow_eq_freqWindow N L ▸ continuous_freqWindow hNL (isFreqWindow_lin hNL)
  have hcont : Continuous (linFreqAtom N L k) := by
    refine (Complex.continuous_ofReal.comp (continuous_const.mul hcont_lin)).mul ?_; fun_prop
  have hint : Integrable (linFreqAtom N L k) volume := by
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -L / 2) (b := L / 2))
        fun v hv ↦ ?_)
    rw [Function.mem_support] at hv; by_contra hmem
    have hz := linFreqWindow_eq_zero_of_notMem_Icc hNL hmem
    apply hv; dsimp only [linFreqAtom]; rw [hz, mul_zero, Complex.ofReal_zero, zero_mul]
  have hmem : MemLp (linFreqAtom N L k) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_
    refine (hint.norm.const_mul (1 / L)).mono'
      (hcont.norm.pow 2).aestronglyMeasurable (.of_forall fun v ↦ ?_)
    have hbd : ‖linFreqAtom N L k v‖ ≤ 1 / L := by
      have hm := linFreqWindow_eq_freqWindow N L ▸ freqWindow_mem_Icc (isFreqWindow_lin hNL) v
      dsimp only [linFreqAtom]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < 1 / L), abs_of_nonneg hm.1,
        show -2 * Real.pi * Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * (v : ℂ) =
          ((-2 * Real.pi * ((k : ℝ) / L) * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_of_le_one_right (by positivity) hm.2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  exact ⟨hint, hmem⟩

private lemma fourierInv_linFreqAtom {N L : ℝ} (hN : 0 < N) (hNL : N < L) (k : ℤ) (t : ℝ) :
    𝓕⁻ (linFreqAtom N L k) t = (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ) := by
  have hL : 0 < L := lt_trans hN hNL
  have hcont_lin : Continuous (linFreqWindow N L) :=
    linFreqWindow_eq_freqWindow N L ▸ continuous_freqWindow hNL (isFreqWindow_lin hNL)
  have heven_lin : Function.Even (linFreqWindow N L) :=
    linFreqWindow_eq_freqWindow N L ▸ freqWindow_even N L _
  rw [fourierInv_apply_eq_fwf]
  have hcut : ∫ v : ℝ, linFreqAtom N L k v *
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) =
      ∫ v in Icc (-L / 2) (L / 2),
        ((1 / L : ℝ) : ℂ) * ((linFreqWindow N L v : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((t - (k : ℝ) / L : ℝ) : ℂ) * (v : ℂ))) := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ Icc (-L / 2) (L / 2)
    · rw [Set.indicator_of_mem hv]; dsimp only [linFreqAtom]
      rw [Complex.ofReal_mul, mul_assoc, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    · rw [Set.indicator_of_notMem hv]
      have hz := linFreqWindow_eq_zero_of_notMem_Icc hNL hv
      dsimp only [linFreqAtom]; rw [hz, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul]
  rw [hcut, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const_mul, ← invFourierWindow_eq_integral_Icc_fwf hL heven_lin
      (hcont_lin.intervalIntegrable _ _) (t - (k : ℝ) / L),
    invFourierWindow_linFreqWindow hN hNL, Complex.ofReal_mul]

private lemma linTimeWindow_lp_rep {N L : ℝ} (hN : 0 < N) (hNL : N < L) (k : ℤ) :
    let ψ : ℝ → ℂ := fun t ↦ (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)
    ∃ hψ : MemLp ψ 2 volume,
      Lp.fourierTransformₗᵢ ℝ ℂ (hψ.toLp ψ) =
        (linFreqAtom_integrable_and_memLp hN hNL k).2.toLp (linFreqAtom N L k) := by
  intro ψ
  obtain ⟨hint, hmem⟩ := linFreqAtom_integrable_and_memLp hN hNL k
  set U : Lp ℂ 2 volume := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hmem.toLp (linFreqAtom N L k))
  have hae : (U : ℝ → ℂ) =ᵐ[volume] ψ := by
    filter_upwards [coeFn_fourierInv_toLp_fwf hint hmem] with t ht
    rw [ht, fourierInv_linFreqAtom hN hNL k t]
  have hψ : MemLp ψ 2 volume := (Lp.memLp U).ae_eq hae
  refine ⟨hψ, ?_⟩
  have hU_eq : hψ.toLp ψ = U := Lp.ext (hψ.coeFn_toLp.trans hae.symm)
  rw [hU_eq, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]

end LinTimeWindowBesselHelpers

/-- Each shifted linear regularization kernel `t ↦ (1 / L) * ψ_lin(t - k / L)` belongs to
`L²(ℝ, ℂ)` (`Remark`, lines 778–783). -/
theorem linTimeWindow_memLp {N L : ℝ} (hN : 0 < N) (hNL : N < L) (k : ℤ) :
    MemLp (fun t : ℝ ↦ (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)) 2 volume :=
  (linTimeWindow_lp_rep hN hNL k).1

/-- **Bessel sequence bound (`Remark`, lines 778–783)**: for `0 < N < L`, the translated linear
window family `{ (1 / L) ψ_lin(· - k / L) }_{k ∈ ℤ}` is a Bessel sequence in `L²(ℝ)` with Bessel
bound `1 / L`. -/
theorem linTimeWindow_bessel_sequence {N L : ℝ} (hN : 0 < N) (hNL : N < L)
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    Summable (fun k : ℤ ↦
      ‖∫ t : ℝ, f t * (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)‖ ^ 2) ∧
      (∑' k : ℤ,
        ‖∫ t : ℝ, f t * (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)‖ ^ 2) ≤
        (1 / L) * ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have hL : 0 < L := lt_trans hN hNL
  have hab : -L / 2 < L / 2 := by linarith
  have hlen : L / 2 - -L / 2 = L := by ring
  set F : Lp ℂ 2 volume := hf.toLp f
  set FHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ F : ℝ → ℂ)
  set H : ℝ → ℂ := fun v ↦ (linFreqWindow N L v : ℂ) * FHat v
  have hinner_eq : ∀ k : ℤ,
      (∫ t : ℝ, f t * (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)) =
        fourierCoeffOn hab H (-k) := by
    intro k
    obtain ⟨hψ, hFψ⟩ := linTimeWindow_lp_rep hN hNL k
    have hmem_k := (linFreqAtom_integrable_and_memLp hN hNL k).2
    have h1 : (∫ t : ℝ, f t * (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)) =
        ⟪hψ.toLp _, F⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hψ.coeFn_toLp, hf.coeFn_toLp] with t ht1 ht2
      rw [ht1, ht2, RCLike.inner_apply', Complex.conj_ofReal, mul_comm]
    have h2 : ⟪hψ.toLp _, F⟫_ℂ =
        ⟪hmem_k.toLp (linFreqAtom N L k), Lp.fourierTransformₗᵢ ℝ ℂ F⟫_ℂ := by
      rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map, hFψ]
    have h3 : ⟪hmem_k.toLp (linFreqAtom N L k), Lp.fourierTransformₗᵢ ℝ ℂ F⟫_ℂ =
        fourierCoeffOn hab H (-k) := by
      rw [L2.inner_def]
      have hae : (fun v : ℝ ↦ ⟪(hmem_k.toLp (linFreqAtom N L k) : ℝ → ℂ) v,
          (Lp.fourierTransformₗᵢ ℝ ℂ F : ℝ → ℂ) v⟫_ℂ) =ᵐ[volume]
          (Icc (-L / 2) (L / 2)).indicator (fun v : ℝ ↦
            ((1 / L : ℝ) : ℂ) * (fourier (- -k) (v : AddCircle (L / 2 - -L / 2)) • H v)) := by
        filter_upwards [hmem_k.coeFn_toLp] with v hv
        by_cases hmem : v ∈ Icc (-L / 2) (L / 2)
        · rw [Set.indicator_of_mem hmem, hv, RCLike.inner_apply', neg_neg, smul_eq_mul,
            fourier_coe_apply, hlen]
          dsimp only [linFreqAtom, H, FHat]
          rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, Complex.ofReal_mul, ← Complex.exp_conj]
          simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        · rw [Set.indicator_of_notMem hmem, hv, RCLike.inner_apply']
          have hz := linFreqWindow_eq_zero_of_notMem_Icc hNL hmem
          dsimp only [linFreqAtom]
          rw [hz, mul_zero, Complex.ofReal_zero, zero_mul, map_zero, zero_mul]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Icc,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_const_mul, fourierCoeffOn_eq_integral, hlen, Complex.real_smul,
        one_div, Complex.ofReal_inv]
    rw [h1, h2, h3]
  have hH_mem : MemLp H 2 (volume.restrict (Ioc (-L / 2) (L / 2))) := by
    have hcont_lin : Continuous (linFreqWindow N L) :=
      linFreqWindow_eq_freqWindow N L ▸ continuous_freqWindow hNL (isFreqWindow_lin hNL)
    have hmeas : AEStronglyMeasurable H (volume.restrict (Ioc (-L / 2) (L / 2))) :=
      (Complex.continuous_ofReal.comp hcont_lin).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable _).mono_measure Measure.restrict_le_self)
    refine ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ F)).restrict (Ioc (-L / 2) (L / 2))).mono
      hmeas (.of_forall fun v ↦ ?_)
    have hm := linFreqWindow_eq_freqWindow N L ▸ freqWindow_mem_Icc (isFreqWindow_lin hNL) v
    dsimp only [H, FHat]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hm.2
  have hparseval := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_sq_fourierCoeffOn hab hH_mem)
  rw [hlen, smul_eq_mul, ← one_div] at hparseval
  have hhas : HasSum (fun k : ℤ ↦
      ‖∫ t : ℝ, f t * (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)‖ ^ 2)
      ((1 / L) * ∫ v in (-L / 2)..(L / 2), ‖H v‖ ^ 2) :=
    hparseval.congr_fun fun k ↦ by simp only [Function.comp_apply, Equiv.neg_apply, hinner_eq k]
  refine ⟨hhas.summable, ?_⟩
  rw [hhas.tsum_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hFHat_sq : Integrable (fun v : ℝ ↦ ‖FHat v‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hint_mono : ∫ v in (-L / 2)..(L / 2), ‖H v‖ ^ 2 ≤
      ∫ v in (-L / 2)..(L / 2), ‖FHat v‖ ^ 2 := by
    have hFHat_int : IntervalIntegrable (fun v : ℝ ↦ ‖FHat v‖ ^ 2) volume (-L / 2) (L / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
      exact hFHat_sq.integrableOn
    have hH_int : IntervalIntegrable (fun v : ℝ ↦ ‖H v‖ ^ 2) volume (-L / 2) (L / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
      exact (memLp_two_iff_integrable_sq_norm hH_mem.aestronglyMeasurable).mp hH_mem
    refine intervalIntegral.integral_mono_on hab.le hH_int hFHat_int fun v _ ↦ ?_
    have hm := linFreqWindow_eq_freqWindow N L ▸ freqWindow_mem_Icc (isFreqWindow_lin hNL) v
    dsimp only [H]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm.1]
    exact pow_le_pow_left₀ (mul_nonneg hm.1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) hm.2) 2
  have hint_full : ∫ v in (-L / 2)..(L / 2), ‖FHat v‖ ^ 2 ≤ ∫ v : ℝ, ‖FHat v‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le]
    exact setIntegral_le_integral hFHat_sq (.of_forall fun _ ↦ sq_nonneg _)
  have hnorm_eq : ∫ v : ℝ, ‖FHat v‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
    rw [← l2_norm_sq_eq_integral_fwf (Lp.fourierTransformₗᵢ ℝ ℂ F), LinearIsometryEquiv.norm_map,
      l2_norm_sq_eq_integral_fwf F]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun t ht ↦ by dsimp only [F]; rw [ht])
  exact hint_mono.trans (hint_full.trans_eq hnorm_eq)

section NonRieszHelpers

private lemma norm_neg_cexp_neg_sub_one (L v : ℝ) :
    ‖-Complex.exp (-((2 * Real.pi * v / L : ℝ) : ℂ) * Complex.I) - 1‖ =
      2 * |Real.cos (Real.pi * v / L)| := by
  have hneg : ‖-Complex.exp (-((2 * Real.pi * v / L : ℝ) : ℂ) * Complex.I) - 1‖ =
      ‖Complex.exp (-((2 * Real.pi * v / L : ℝ) : ℂ) * Complex.I) + 1‖ := by
    rw [← norm_neg]; congr 1; ring
  rw [hneg, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
  have hcos : 2 * Real.pi * v / L = 2 * (Real.pi * v / L) := by ring
  rw [show -((2 * Real.pi * v / L : ℝ) : ℂ) * Complex.I =
      ((-(2 * Real.pi * v / L) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * v / L)
  have hc2 : Real.cos (2 * Real.pi * v / L) = 2 * Real.cos (Real.pi * v / L) ^ 2 - 1 := by
    rw [hcos, Real.cos_two_mul]
  nlinarith [sq_abs (Real.cos (Real.pi * v / L))]

private lemma integral_trig_sum_sq {L : ℝ} (hL : 0 < L) (M : ℕ) :
    ∫ v in Icc (-L / 2) (L / 2),
        ‖∑ n ∈ Finset.range M,
          (-1 : ℂ) ^ n * Complex.exp (-2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) / (L : ℂ) *
            (v : ℂ))‖ ^ 2 =
      (M : ℝ) * L := by
  let e : ℕ → ℝ → ℂ := fun n v ↦
    (-1 : ℂ) ^ n * Complex.exp (-2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) / (L : ℂ) * (v : ℂ))
  have hcont : ∀ n, Continuous (e n) := fun n ↦ by dsimp [e]; fun_prop
  have horth : ∀ j k : ℕ, ∫ v in (-L / 2)..(L / 2), starRingEnd ℂ (e j v) * e k v =
      if j = k then (L : ℂ) else 0 := by
    intro j k
    have hexp : ∀ v : ℝ, starRingEnd ℂ (e j v) * e k v =
        (-1 : ℂ) ^ (j + k) *
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) / (L : ℂ) *
            (v : ℂ)) := fun v ↦ by
      dsimp [e]; rw [map_mul (starRingEnd ℂ), map_pow, map_neg, map_one, ← Complex.exp_conj]
      simp only [map_mul, map_div₀, map_neg, map_ofNat, map_natCast, Complex.conj_ofReal,
        Complex.conj_I]
      rw [mul_mul_mul_comm, ← Complex.exp_add, pow_add]; congr 2; push_cast; ring
    simp_rw [hexp, intervalIntegral.integral_const_mul]
    split_ifs with hjk
    · subst hjk
      simp only [sub_self, Int.cast_zero, mul_zero, zero_div, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, Complex.real_smul, mul_one]
      have : ((L / 2 - -L / 2 : ℝ) : ℂ) = (L : ℂ) := by push_cast; ring
      rw [this]; have h1 : (-1 : ℂ) ^ (2 * j) = 1 := by rw [pow_mul]; simp
      rw [show j + j = 2 * j by omega, h1, one_mul]
    · have hjk_int : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
      have hjk' : (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hjk_int
      have hne : 2 * Real.pi * Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) / (L : ℂ) ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hjk')
          (Complex.ofReal_ne_zero.mpr hL.ne')
      rw [integral_exp_mul_complex hne]
      have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      have harg1 : 2 * Real.pi * Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) / (L : ℂ) *
          ((L / 2 : ℝ) : ℂ) =
          ((((((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [hL']
      have harg2 : 2 * Real.pi * Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) / (L : ℂ) *
          ((-L / 2 : ℝ) : ℂ) =
          ((-(((((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [hL']
      rw [harg1, harg2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg,
        Real.sin_neg, Real.sin_int_mul_pi]
      simp
  have hint_c : ∫ v in Icc (-L / 2) (L / 2), ((‖∑ n ∈ Finset.range M, e n v‖ ^ 2 : ℝ) : ℂ) =
      ((M : ℝ) * L : ℂ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hsum_sq : ∀ v : ℝ, ((‖∑ n ∈ Finset.range M, e n v‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M, starRingEnd ℂ (e j v) * e k v := fun v ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    simp_rw [hsum_sq]
    have h_int_sum : ∀ {s : Finset ℕ} (g : ℕ → ℝ → ℂ), (∀ i ∈ s, Continuous (g i)) →
        (∫ v in (-L / 2)..(L / 2), ∑ i ∈ s, g i v) =
          ∑ i ∈ s, ∫ v in (-L / 2)..(L / 2), g i v := by
      classical
      intro s g hg
      have h_both : IntervalIntegrable (fun v ↦ ∑ i ∈ s, g i v) volume (-L / 2) (L / 2) ∧
          (∫ v in (-L / 2)..(L / 2), ∑ i ∈ s, g i v) =
            ∑ i ∈ s, ∫ v in (-L / 2)..(L / 2), g i v := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have ha_int : IntervalIntegrable (g a) volume (-L / 2) (L / 2) :=
            (hg a (Finset.mem_insert_self a s)).intervalIntegrable _ _
          obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
          refine ⟨?_, ?_⟩
          · simp_rw [Finset.sum_insert ha]; exact ha_int.add hs_int
          · simp only [Finset.sum_insert ha]
            rw [intervalIntegral.integral_add ha_int hs_int, hs_eq]
      exact h_both.2
    rw [h_int_sum _ fun j _ ↦ by
      change Continuous fun v ↦ ∑ k ∈ Finset.range M, starRingEnd ℂ (e j v) * e k v
      fun_prop]
    have hinner_swap : ∀ j ∈ Finset.range M,
        (∫ v in (-L / 2)..(L / 2), ∑ k ∈ Finset.range M, starRingEnd ℂ (e j v) * e k v) =
          ∑ k ∈ Finset.range M, ∫ v in (-L / 2)..(L / 2), starRingEnd ℂ (e j v) * e k v :=
      fun j _ ↦ h_int_sum _ fun k _ ↦ (hcont j).star.mul (hcont k)
    simp_rw [Finset.sum_congr rfl hinner_swap, horth, Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; simp
  rw [← RCLike.ofReal_inj (K := ℂ)]
  have hint_clm : ((∫ v in Icc (-L / 2) (L / 2), ‖∑ n ∈ Finset.range M, e n v‖ ^ 2 : ℝ) : ℂ) =
      ∫ v in Icc (-L / 2) (L / 2), ((‖∑ n ∈ Finset.range M, e n v‖ ^ 2 : ℝ) : ℂ) := by
    change Complex.ofRealCLM
      (∫ v in Icc (-L / 2) (L / 2), ‖∑ n ∈ Finset.range M, e n v‖ ^ 2) = _
    rw [← Complex.ofRealCLM.integral_comp_comm
      ((by fun_prop : Continuous fun v ↦ ‖∑ n ∈ Finset.range M, e n v‖ ^ 2).integrableOn_Icc)]
    rfl
  change ((∫ v in Icc (-L / 2) (L / 2), ‖∑ n ∈ Finset.range M, e n v‖ ^ 2 : ℝ) : ℂ) = _
  rw [hint_clm]; simpa using hint_c

end NonRieszHelpers

/-- **Failure of any lower Riesz bound (`Remark`, lines 785–803)**: for all `0 < N < L` and any
candidate lower bound `A > 0`, choosing `c_k = (-1)^k` on `k ∈ {0, ..., M - 1}` for large `M`
yields `‖∑ c_k (1 / L) ψ_lin(· - k / L)‖_{L²}^2 < A ∑ |c_k|^2`. -/
theorem linTimeWindow_no_lower_riesz_bound {N L : ℝ} (hN : 0 < N) (hNL : N < L)
    {A : ℝ} (hA : 0 < A) :
    ∃ (s : Finset ℤ) (c : ℤ → ℂ), (∑ k ∈ s, ‖c k‖ ^ 2 ≠ 0) ∧
      ∫ t : ℝ, ‖∑ k ∈ s,
        c k * (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)‖ ^ 2 <
        A * ∑ k ∈ s, ‖c k‖ ^ 2 := by
  have hL : 0 < L := lt_trans hN hNL
  have hLN : 0 < L - N := sub_pos.mpr hNL
  set δ : ℝ := ((L - N) / 4) * min 1 (Real.sqrt (A * L))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_quarter : δ ≤ (L - N) / 4 := mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hδ_lt_halfL : δ < L / 2 := by linarith
  have hδ_ratio : (2 * δ / (L - N)) ^ 2 / L ≤ A / 4 := by
    have h1 : 2 * δ / (L - N) ≤ (1 / 2) * Real.sqrt (A * L) := by
      dsimp only [δ]
      have := mul_le_mul_of_nonneg_left (min_le_right 1 (Real.sqrt (A * L)))
        (by positivity : 0 ≤ (L - N) / 4)
      calc 2 * δ / (L - N) ≤ 2 * (((L - N) / 4) * Real.sqrt (A * L)) / (L - N) := by gcongr
        _ = (1 / 2) * Real.sqrt (A * L) := by field_simp [hLN.ne']; norm_num
    have h2 : (2 * δ / (L - N)) ^ 2 ≤ ((1 / 2) * Real.sqrt (A * L)) ^ 2 := by gcongr
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    calc (2 * δ / (L - N)) ^ 2 / L ≤ ((1 / 2) ^ 2 * (A * L)) / L := by gcongr
      _ = A / 4 := by field_simp [hL.ne']; norm_num
  set c₀ : ℝ := 2 * Real.sin (Real.pi * δ / L)
  have hc₀_pos : 0 < c₀ := by
    refine mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    have hlt : Real.pi * δ / L < Real.pi * (L / 2) / L := by gcongr
    have : Real.pi * (L / 2) / L = Real.pi / 2 := by field_simp [hL.ne']
    linarith [Real.pi_pos]
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (L * (2 / (L * c₀)) ^ 2 / (A / 2))
  set M : ℕ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_bound : L * (2 / (L * c₀)) ^ 2 < (A / 2) * (M : ℝ) := by
    have hle : (M₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    rw [div_lt_iff₀ (by positivity)] at hM₀; nlinarith
  refine ⟨Finset.Ico (0 : ℤ) (M : ℤ), fun k ↦ (-1 : ℂ) ^ k.toNat, ?_, ?_⟩
  · have hsum : ∑ k ∈ Finset.Ico (0 : ℤ) (M : ℤ), ‖(-1 : ℂ) ^ k.toNat‖ ^ 2 = (M : ℝ) := by
      simp [Int.card_Ico]
    rw [hsum]; exact hM_pos.ne'
  · have hsum_norm : ∑ k ∈ Finset.Ico (0 : ℤ) (M : ℤ), ‖(-1 : ℂ) ^ k.toNat‖ ^ 2 = (M : ℝ) := by
      simp [Int.card_Ico]
    rw [hsum_norm]
    let ψk : ℤ → ℝ → ℂ := fun k t ↦ (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)
    let P : ℝ → ℂ := fun v ↦ ∑ n ∈ Finset.range M,
      (-1 : ℂ) ^ n * Complex.exp (-2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) / (L : ℂ) * (v : ℂ))
    let G : ℝ → ℂ := fun v ↦ (((1 / L) * linFreqWindow N L v : ℝ) : ℂ) * P v
    have hL2_eq : ∫ t : ℝ, ‖∑ k ∈ Finset.Ico (0 : ℤ) (M : ℤ), (-1 : ℂ) ^ k.toNat * ψk k t‖ ^ 2 =
        ∫ v in Icc (-L / 2) (L / 2), ‖G v‖ ^ 2 := by
      let U : Lp ℂ 2 volume := ∑ k ∈ Finset.Ico (0 : ℤ) (M : ℤ),
        (-1 : ℂ) ^ k.toNat • (linTimeWindow_lp_rep hN hNL k).1.toLp (ψk k)
      have hU_ae : (U : ℝ → ℂ) =ᵐ[volume]
          fun t : ℝ ↦ ∑ k ∈ Finset.Ico (0 : ℤ) (M : ℤ), (-1 : ℂ) ^ k.toNat * ψk k t := by
        have hterm : ∀ k : ℤ, (((-1 : ℂ) ^ k.toNat •
            (linTimeWindow_lp_rep hN hNL k).1.toLp (ψk k) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
            fun t : ℝ ↦ (-1 : ℂ) ^ k.toNat * ψk k t := fun k ↦ by
          filter_upwards [Lp.coeFn_smul ((-1 : ℂ) ^ k.toNat)
            ((linTimeWindow_lp_rep hN hNL k).1.toLp (ψk k)),
            (linTimeWindow_lp_rep hN hNL k).1.coeFn_toLp] with t h1 h2
          rw [h1, Pi.smul_apply, smul_eq_mul, h2]
        have hfin : ∀ s' : Finset ℤ,
            ((∑ k ∈ s', (-1 : ℂ) ^ k.toNat •
              (linTimeWindow_lp_rep hN hNL k).1.toLp (ψk k) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
            fun t : ℝ ↦ ∑ k ∈ s', (-1 : ℂ) ^ k.toNat * ψk k t := by
          classical
          intro s'; induction s' using Finset.induction_on with
          | empty => simpa [Pi.zero_def] using Lp.coeFn_zero ℂ 2 volume
          | insert a s' ha ih =>
            simp only [Finset.sum_insert ha]
            filter_upwards [Lp.coeFn_add ((-1 : ℂ) ^ a.toNat •
              (linTimeWindow_lp_rep hN hNL a).1.toLp (ψk a))
              (∑ k ∈ s', (-1 : ℂ) ^ k.toNat • (linTimeWindow_lp_rep hN hNL k).1.toLp (ψk k)),
              hterm a, ih] with t hadd hta hih
            rw [hadd, Pi.add_apply, hta, hih]
        exact hfin (Finset.Ico (0 : ℤ) (M : ℤ))
      have hFU_ae : (Lp.fourierTransformₗᵢ ℝ ℂ U : ℝ → ℂ) =ᵐ[volume] G := by
        have hmap : Lp.fourierTransformₗᵢ ℝ ℂ U = ∑ k ∈ Finset.Ico (0 : ℤ) (M : ℤ),
            (-1 : ℂ) ^ k.toNat •
              (linFreqAtom_integrable_and_memLp hN hNL k).2.toLp (linFreqAtom N L k) := by
          dsimp only [U]; rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, (linTimeWindow_lp_rep hN hNL k).2]
        rw [hmap]
        have hfin : ∀ s' : Finset ℤ,
            ((∑ k ∈ s', (-1 : ℂ) ^ k.toNat •
              (linFreqAtom_integrable_and_memLp hN hNL k).2.toLp (linFreqAtom N L k) :
              Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
            fun v : ℝ ↦ ∑ k ∈ s', (-1 : ℂ) ^ k.toNat * linFreqAtom N L k v := by
          classical
          intro s'; induction s' using Finset.induction_on with
          | empty => simpa [Pi.zero_def] using Lp.coeFn_zero ℂ 2 volume
          | insert a s' ha ih =>
            simp only [Finset.sum_insert ha]
            filter_upwards [Lp.coeFn_add ((-1 : ℂ) ^ a.toNat •
                (linFreqAtom_integrable_and_memLp hN hNL a).2.toLp (linFreqAtom N L a))
                (∑ k ∈ s', (-1 : ℂ) ^ k.toNat •
                  (linFreqAtom_integrable_and_memLp hN hNL k).2.toLp (linFreqAtom N L k)),
              Lp.coeFn_smul ((-1 : ℂ) ^ a.toNat)
                ((linFreqAtom_integrable_and_memLp hN hNL a).2.toLp (linFreqAtom N L a)),
              (linFreqAtom_integrable_and_memLp hN hNL a).2.coeFn_toLp, ih]
              with v hadd hsmul hto hih
            rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hto, hih]
        filter_upwards [hfin (Finset.Ico (0 : ℤ) (M : ℤ))] with v hv
        rw [hv]; dsimp only [G, P, linFreqAtom]
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k.toNat)
          (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
          (fun n hn ↦ ⟨(n : ℤ), by rw [Finset.mem_Ico]; rw [Finset.mem_range] at hn; omega,
            Int.toNat_natCast n⟩)
          fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have hk_eq : (k : ℝ) = ((k.toNat : ℕ) : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg hk.1).symm
        rw [hk_eq]; push_cast; ring
      have hint_lhs : ∫ t : ℝ, ‖∑ k ∈ Finset.Ico (0 : ℤ) (M : ℤ), (-1 : ℂ) ^ k.toNat * ψk k t‖ ^ 2 =
          ‖U‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral_fwf U]
        exact integral_congr_ae (hU_ae.mono fun t ht ↦ by dsimp only; rw [ht])
      have hint_rhs : ‖Lp.fourierTransformₗᵢ ℝ ℂ U‖ ^ 2 =
          ∫ v in Icc (-L / 2) (L / 2), ‖G v‖ ^ 2 := by
        have hnorm_ae : (fun v : ℝ ↦ ‖(Lp.fourierTransformₗᵢ ℝ ℂ U : ℝ → ℂ) v‖ ^ 2) =ᵐ[volume]
            fun v : ℝ ↦ (Icc (-L / 2) (L / 2)).indicator (fun w ↦ ‖G w‖ ^ 2) v := by
          filter_upwards [hFU_ae] with v hv
          rw [hv]
          by_cases hmem : v ∈ Icc (-L / 2) (L / 2)
          · rw [Set.indicator_of_mem hmem]
          · rw [Set.indicator_of_notMem hmem]
            have hz := linFreqWindow_eq_zero_of_notMem_Icc hNL hmem
            dsimp only [G]
            rw [hz, mul_zero, Complex.ofReal_zero, zero_mul, norm_zero, sq, mul_zero]
        rw [l2_norm_sq_eq_integral_fwf, integral_congr_ae hnorm_ae,
          integral_indicator measurableSet_Icc]
      rw [hint_lhs, ← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map U, hint_rhs]
    let I_in : Set ℝ := Icc (-(L / 2 - δ)) (L / 2 - δ)
    let I_out : Set ℝ := Icc (-L / 2) (L / 2) \ I_in
    have hI_sub : I_in ⊆ Icc (-L / 2) (L / 2) := Icc_subset_Icc (by linarith) (by linarith)
    have hcont_lin : Continuous (linFreqWindow N L) :=
      linFreqWindow_eq_freqWindow N L ▸ continuous_freqWindow hNL (isFreqWindow_lin hNL)
    have hcont_G : Continuous fun v : ℝ ↦ ‖G v‖ ^ 2 := by
      dsimp only [G, P]; fun_prop
    have hG_int : IntegrableOn (fun v : ℝ ↦ ‖G v‖ ^ 2) (Icc (-L / 2) (L / 2)) volume :=
      hcont_G.integrableOn_Icc
    have hsplit : ∫ v in Icc (-L / 2) (L / 2), ‖G v‖ ^ 2 =
        (∫ v in I_in, ‖G v‖ ^ 2) + ∫ v in I_out, ‖G v‖ ^ 2 := by
      have hs := MeasureTheory.setIntegral_sdiff (s := Icc (-L / 2) (L / 2)) (t := I_in)
        measurableSet_Icc hG_int hI_sub
      change ∫ v in I_out, ‖G v‖ ^ 2 = _ at hs
      linarith
    have h_in_bound : ∫ v in I_in, ‖G v‖ ^ 2 ≤ L * (2 / (L * c₀)) ^ 2 := by
      have hpt : ∀ v ∈ I_in, ‖G v‖ ^ 2 ≤ (2 / (L * c₀)) ^ 2 := fun v hv ↦ by
        have hv_abs : |v| ≤ L / 2 - δ := abs_le.mpr hv
        have hcos_ge : c₀ / 2 ≤ |Real.cos (Real.pi * v / L)| := by
          have hcos_even : Real.cos (Real.pi * v / L) = Real.cos (Real.pi * |v| / L) := by
            rcases lt_or_ge v 0 with hv0 | hv0
            · rw [abs_of_neg hv0, show Real.pi * -v / L = -(Real.pi * v / L) by ring, Real.cos_neg]
            · rw [abs_of_nonneg hv0]
          rw [hcos_even, ← Real.sin_pi_div_two_sub]
          have hle1 : Real.pi * δ / L ≤ Real.pi / 2 - Real.pi * |v| / L := by
            have h1 : Real.pi * |v| / L ≤ Real.pi * (L / 2 - δ) / L := by gcongr
            have h2 : Real.pi * (L / 2 - δ) / L = Real.pi / 2 - Real.pi * δ / L := by
              field_simp [hL.ne']
            linarith
          have hmono := Real.strictMonoOn_sin.monotoneOn
          have hm1 : Real.pi * δ / L ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by linarith [Real.pi_pos, show (0 : ℝ) < Real.pi * δ / L by positivity], by
              have hlt : Real.pi * δ / L < Real.pi * (L / 2) / L := by gcongr
              have h2 : Real.pi * (L / 2) / L = Real.pi / 2 := by field_simp [hL.ne']
              linarith⟩
          have hm2 : Real.pi / 2 - Real.pi * |v| / L ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by linarith [hm1.1], by linarith [show 0 ≤ Real.pi * |v| / L by positivity]⟩
          have hsin_le := hmono hm1 hm2 hle1
          have hsin_nn : 0 ≤ Real.sin (Real.pi / 2 - Real.pi * |v| / L) := by linarith
          rw [abs_of_nonneg hsin_nn]; dsimp only [c₀]; linarith
        set z : ℂ := -Complex.exp (-((2 * Real.pi * v / L : ℝ) : ℂ) * Complex.I)
        have hz_norm : ‖z‖ = 1 := by
          dsimp only [z]; rw [norm_neg, show -((2 * Real.pi * v / L : ℝ) : ℂ) * Complex.I =
            ((-(2 * Real.pi * v / L) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have hP_eq : P v = ∑ n ∈ Finset.range M, z ^ n := by
          dsimp only [P]; refine Finset.sum_congr rfl fun n _ ↦ ?_
          symm; dsimp only [z]
          rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
        have hgeom := congrArg norm (geom_sum_mul z M)
        rw [norm_mul, hP_eq.symm, mul_comm ‖P v‖] at hgeom
        have hzm1_ge : c₀ ≤ ‖z - 1‖ := by
          dsimp only [z]; rw [norm_neg_cexp_neg_sub_one]; linarith
        have hzmM_le : ‖z ^ M - 1‖ ≤ 2 :=
          (norm_sub_le (z ^ M) 1).trans (by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num)
        have hP_le : ‖P v‖ ≤ 2 / c₀ := by
          rw [le_div_iff₀ hc₀_pos, mul_comm]
          exact (mul_le_mul_of_nonneg_right hzm1_ge (norm_nonneg _)).trans (hgeom ▸ hzmM_le)
        have hm := linFreqWindow_eq_freqWindow N L ▸ freqWindow_mem_Icc (isFreqWindow_lin hNL) v
        have hG_le : ‖G v‖ ≤ 2 / (L * c₀) := by
          dsimp only [G]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by positivity : 0 < 1 / L), abs_of_nonneg hm.1]
          calc (1 / L) * linFreqWindow N L v * ‖P v‖
              ≤ (1 / L) * 1 * (2 / c₀) := by gcongr; exact hm.2
            _ = 2 / (L * c₀) := by ring
        exact (pow_le_pow_left₀ (norm_nonneg _) hG_le 2)
      calc ∫ v in I_in, ‖G v‖ ^ 2
          ≤ ∫ _ in I_in, (2 / (L * c₀)) ^ 2 :=
            setIntegral_mono_on (hG_int.mono_set hI_sub)
              (integrableOn_const
                (hs := (isCompact_Icc (a := -(L / 2 - δ)) (b := L / 2 - δ)).measure_lt_top.ne))
              measurableSet_Icc hpt
        _ ≤ ∫ _ in Icc (-L / 2) (L / 2), (2 / (L * c₀)) ^ 2 :=
            setIntegral_mono_set
              (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
              (.of_forall fun _ ↦ sq_nonneg _) hI_sub.eventuallySubset
        _ = L * (2 / (L * c₀)) ^ 2 := by
            rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
            ring_nf
    have h_out_bound : ∫ v in I_out, ‖G v‖ ^ 2 ≤ (A / 4) * (M : ℝ) := by
      let C := (2 * δ / (L - N)) / L
      have hC_nn : 0 ≤ C := by positivity
      have hpt : ∀ v ∈ I_out, ‖G v‖ ^ 2 ≤ C ^ 2 * ‖P v‖ ^ 2 := fun v hv ↦ by
        rcases hv with ⟨hvL, hv_not⟩
        have hv_gt : L / 2 - δ < |v| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hv_not
          rcases hv_not with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hv_le : |v| ≤ L / 2 := abs_le.mpr ⟨by linarith [hvL.1], hvL.2⟩
        have hlin_le : linFreqWindow N L v ≤ 2 * δ / (L - N) := by
          rw [linFreqWindow_apply]
          split_ifs with h1 h2
          · exfalso; linarith
          · rw [show 1 - (2 * |v| - N) / (L - N) = (L - 2 * |v|) / (L - N) by
              field_simp [hLN.ne']; ring]
            gcongr; linarith
          · positivity
        have hm := linFreqWindow_eq_freqWindow N L ▸ freqWindow_mem_Icc (isFreqWindow_lin hNL) v
        have hG_le : ‖G v‖ ≤ C * ‖P v‖ := by
          dsimp only [G, C]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by positivity : 0 < 1 / L), abs_of_nonneg hm.1]
          calc (1 / L) * linFreqWindow N L v * ‖P v‖
              ≤ (1 / L) * (2 * δ / (L - N)) * ‖P v‖ := by gcongr
            _ = ((2 * δ / (L - N)) / L) * ‖P v‖ := by ring
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hG_le 2
      have hP_cont : Continuous fun v : ℝ ↦ C ^ 2 * ‖P v‖ ^ 2 := by dsimp only [P]; fun_prop
      calc ∫ v in I_out, ‖G v‖ ^ 2
          ≤ ∫ v in I_out, C ^ 2 * ‖P v‖ ^ 2 :=
            setIntegral_mono_on (hG_int.mono_set sdiff_subset)
              (hP_cont.integrableOn_Icc.mono_set sdiff_subset)
              (measurableSet_Icc.diff measurableSet_Icc) hpt
        _ ≤ ∫ v in Icc (-L / 2) (L / 2), C ^ 2 * ‖P v‖ ^ 2 :=
            setIntegral_mono_set hP_cont.integrableOn_Icc
              (.of_forall fun _ ↦ by positivity) sdiff_subset.eventuallySubset
        _ = C ^ 2 * ∫ v in Icc (-L / 2) (L / 2), ‖P v‖ ^ 2 := by rw [integral_const_mul]
        _ = C ^ 2 * ((M : ℝ) * L) := by rw [integral_trig_sum_sq hL M]
        _ = ((2 * δ / (L - N)) ^ 2 / L) * (M : ℝ) := by
            dsimp only [C]; field_simp [hL.ne', hLN.ne']
        _ ≤ (A / 4) * (M : ℝ) := by gcongr
    rw [hL2_eq, hsplit]
    calc (∫ v in I_in, ‖G v‖ ^ 2) + ∫ v in I_out, ‖G v‖ ^ 2
        ≤ L * (2 / (L * c₀)) ^ 2 + (A / 4) * (M : ℝ) := add_le_add h_in_bound h_out_bound
      _ < (A / 2) * (M : ℝ) + (A / 4) * (M : ℝ) := add_lt_add_of_lt_of_le hM_bound le_rfl
      _ < A * (M : ℝ) := by nlinarith

/-- **Non-Riesz and non-orthonormal property (`Remark`, lines 785–803)**: for `0 < N < L`, the
translated family `{ (1 / L) ψ_lin(· - k / L) }_{k ∈ ℤ}` neither admits a lower Riesz bound nor
forms an orthonormal sequence in `L²(ℝ)`. -/
theorem linTimeWindow_not_riesz_and_not_orthonormal {N L : ℝ} (hN : 0 < N) (hNL : N < L) :
    (¬ ∃ A : ℝ, 0 < A ∧ ∀ (s : Finset ℤ) (c : ℤ → ℂ),
      A * ∑ k ∈ s, ‖c k‖ ^ 2 ≤
        ∫ t : ℝ, ‖∑ k ∈ s,
          c k * (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)‖ ^ 2) ∧
    (¬ Orthonormal ℂ (fun k : ℤ ↦
      (linTimeWindow_memLp hN hNL k).toLp
        (fun t : ℝ ↦ (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA, hbound⟩
    obtain ⟨s, c, _, hlt⟩ := linTimeWindow_no_lower_riesz_bound hN hNL hA
    exact hlt.not_ge (hbound s c)
  · intro h_orth
    let φ : ℤ → Lp ℂ 2 volume := fun k ↦ (linTimeWindow_memLp hN hNL k).toLp
      (fun t : ℝ ↦ (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ))
    obtain ⟨s, c, hs_ne, hlt⟩ := linTimeWindow_no_lower_riesz_bound hN hNL zero_lt_one
    have hU_fin : ∀ s' : Finset ℤ, ((∑ k ∈ s', c k • φ k : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
        fun t : ℝ ↦ ∑ k ∈ s',
          c k * (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ) := by
      classical
      intro s'; induction s' using Finset.induction_on with
      | empty => simpa [Pi.zero_def] using Lp.coeFn_zero ℂ 2 volume
      | insert a s' ha ih =>
        simp only [Finset.sum_insert ha]
        have hta : ((c a • φ a : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
            fun t : ℝ ↦ c a * (((1 / L) * linTimeWindow N L (t - (a : ℝ) / L) : ℝ) : ℂ) := by
          filter_upwards [Lp.coeFn_smul (c a) (φ a),
            (linTimeWindow_memLp hN hNL a).coeFn_toLp] with t h1 h2
          rw [h1, Pi.smul_apply, smul_eq_mul, h2]
        filter_upwards [Lp.coeFn_add (c a • φ a) (∑ k ∈ s', c k • φ k), hta, ih]
          with t hadd ht1 ht2
        rw [hadd, Pi.add_apply, ht1, ht2]
    have hnorm_int : ‖∑ k ∈ s, c k • φ k‖ ^ 2 =
        ∫ t : ℝ, ‖∑ k ∈ s,
          c k * (((1 / L) * linTimeWindow N L (t - (k : ℝ) / L) : ℝ) : ℂ)‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral_fwf]
      exact integral_congr_ae ((hU_fin s).mono fun t ht ↦ by dsimp only; rw [ht])
    have hnorm_orth : ‖∑ k ∈ s, c k • φ k‖ ^ 2 = ∑ k ∈ s, ‖c k‖ ^ 2 := by
      have hrow : ∀ j ∈ s, ⟪c j • φ j, ∑ k ∈ s, c k • φ k⟫_ℂ = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
        intro j hj
        rw [inner_sum]
        have hterm : ∀ k ∈ s, ⟪c j • φ j, c k • φ k⟫_ℂ =
            if k = j then ((‖c j‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro k _
          rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp h_orth) j k]
          by_cases hkj : k = j
          · subst hkj; simp only [↓reduceIte, mul_one]
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · simp [hkj, Ne.symm hkj]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      have hre := (inner_self_eq_norm_sq (𝕜 := ℂ) (∑ k ∈ s, c k • φ k)).symm
      rw [sum_inner, Finset.sum_congr rfl hrow, ← Complex.ofReal_sum] at hre
      simp only [RCLike.re_to_complex, Complex.ofReal_re] at hre
      exact hre
    linarith

end Papers.arxiv_2306_17594
