module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, "Some attempts on $L^{2}$
   boundedness for 1-D wave equations with time variable coeffecients", arXiv:2309.05986v1,
   https://arxiv.org/abs/2309.05986v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Papers.arxiv_2309_05986.WellPosedness

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Primitive Wave Energy Identity and Global `L²` Boundedness Theorems

Formalizes the spatial antiderivative wave equation (2.1)–(2.2), the primitive energy identity
(2.3), Remark 2.1, Theorem 1.1, the sharp repaired Corollary 1.1 together with a compiling
counterexample to the literal unscaled bound when `0 < A₀ < 1`, Corollary 1.2, and the
constant-speed d'Alembert `t^{1/2}` growth witness (1.4) from Ryo Ikehata (`arXiv:2309.05986v1`).

## Main declarations

* `Papers.arxiv_2309_05986.deriv_antiderivWave_space`,
  `Papers.arxiv_2309_05986.totalEnergy_antiderivWave_eq`,
  `Papers.arxiv_2309_05986.tendsto_antiderivWave_atTop_eq_angularFourier_zero`
* `Papers.arxiv_2309_05986.theorem_1_1`
* `Papers.arxiv_2309_05986.corollary_1_1_repaired`,
  `Papers.arxiv_2309_05986.corollary_1_1_unit_inf`,
  `Papers.arxiv_2309_05986.corollary_1_1_unrepaired_false`
* `Papers.arxiv_2309_05986.corollary_1_2`
* `Papers.arxiv_2309_05986.dalembert_unit_speed_growth_of_nonzero_moment`

## Source correspondence

* `main.tex`: Theorem 1.1, Corollary 1.1, Corollary 1.2, d'Alembert
  growth (1.4), and Section 2 ((2.1), (2.2), (2.3), (2.4), (2.5), (2.6), Remark 2.1).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_05986

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval

/-! ### 1. Spatial Antiderivative Wave Equation and Primitive Energy Identity -/

section AntiderivativeMethod

private lemma hasDerivAt_pair_left (t x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : ℝ)) t := by
  have h : HasFDerivAt (fun s : ℝ ↦ (s, x))
      ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  simpa using h.hasDerivAt

private lemma hasDerivAt_time_of_c2 {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t x : ℝ) : HasDerivAt (fun s ↦ u s x) (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t := by
  have h := (hu.differentiable two_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pair_left t x)
  exact h

private lemma continuous_time_deriv_of_c2 {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.2) p.1) := by
  have hu' : ContDiff ℝ ((1 : ℕ) + 1) (Function.uncurry u) := hu
  rw [contDiff_succ_iff_fderiv] at hu'
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.2) p.1) =
      fun p ↦ fderiv ℝ (Function.uncurry u) p (1, 0) from
    funext fun p ↦ (hasDerivAt_time_of_c2 hu p.1 p.2).deriv]
  exact hu'.2.2.continuous.clm_apply
    (continuous_const : Continuous (fun _ : ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ))))

private lemma continuous_snd_time_deriv_of_c2 {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun q ↦ deriv (fun s ↦ u s p.2) q) p.1) := by
  have hu' : ContDiff ℝ ((1 : ℕ) + 1) (Function.uncurry u) := hu
  rw [contDiff_succ_iff_fderiv] at hu'
  let D2 : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (Function.uncurry u))
  have hD2 : Continuous D2 := hu'.2.2.continuous_fderiv one_ne_zero
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun q ↦ deriv (fun s ↦ u s p.2) q) p.1) =
      fun p ↦ D2 p (1, 0) (1, 0) from funext fun p ↦ by
    rw [show (fun q ↦ deriv (fun s ↦ u s p.2) q) =
        fun q ↦ fderiv ℝ (Function.uncurry u) (q, p.2) (1, 0) from
      funext fun q ↦ (hasDerivAt_time_of_c2 hu q p.2).deriv]
    have hf2 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) p :=
      hu'.2.2.differentiable one_ne_zero p
    have hc := (hf2.hasFDerivAt.clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)).comp_hasDerivAt p.1
      (hasDerivAt_pair_left p.1 p.2)
    have hcd := hc.deriv
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      zero_apply, ContinuousLinearMap.flip_apply, map_zero, zero_add] at hcd
    exact hcd]
  have hv1 : Continuous (fun _ : ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ))) := continuous_const
  exact (hD2.clm_apply hv1).clm_apply hv1

private lemma hasDerivAt_snd_time_of_c2 {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t x : ℝ) :
    HasDerivAt (fun q ↦ deriv (fun s ↦ u s x) q)
      (deriv (fun q ↦ deriv (fun s ↦ u s x) q) t) t := by
  have hu' : ContDiff ℝ ((1 : ℕ) + 1) (Function.uncurry u) := hu
  rw [contDiff_succ_iff_fderiv] at hu'
  have hfn : (fun q ↦ deriv (fun s ↦ u s x) q) =
      fun q ↦ fderiv ℝ (Function.uncurry u) (q, x) (1, 0) :=
    funext fun q ↦ (hasDerivAt_time_of_c2 hu q x).deriv
  have hf2 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (t, x) :=
    hu'.2.2.differentiable one_ne_zero (t, x)
  have hc := (hf2.hasFDerivAt.clm_apply
    (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (t, x))).comp_hasDerivAt t
    (hasDerivAt_pair_left t x)
  rw [hfn]; exact hc.deriv ▸ hc

private lemma exists_uniform_support_bound {a : ℝ → ℝ} (ha : WaveSpeedA1 a)
    {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁) (T : ℝ) (hT : 0 ≤ T) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc 0 T, support (waveSol a u₀ u₁ t) ⊆ Icc (-R) R := by
  obtain ⟨L₀, hL₀, hs₀⟩ := hu₀.exists_support_subset_Icc
  obtain ⟨L₁, hL₁, hs₁⟩ := hu₁.exists_support_subset_Icc
  let L := max L₀ L₁
  have hs₀' : support u₀ ⊆ Icc (-L) L := hs₀.trans (Icc_subset_Icc
    (by linarith [le_max_left L₀ L₁]) (le_max_left L₀ L₁))
  have hs₁' : support u₁ ⊆ Icc (-L) L := hs₁.trans (Icc_subset_Icc
    (by linarith [le_max_right L₀ L₁]) (le_max_right L₀ L₁))
  refine ⟨L + waveSpeedSup a * T, by have := (waveSpeedSup_pos ha).le; positivity,
    fun t ht x hx ↦ ?_⟩
  have hsub := support_waveSol_subset ha hu₀ hu₁ hs₀' hs₁' ht.1 hx
  have hsup_nn : 0 ≤ waveSpeedSup a := (waveSpeedSup_pos ha).le
  have hmul : waveSpeedSup a * t ≤ waveSpeedSup a * T := mul_le_mul_of_nonneg_left ht.2 hsup_nn
  exact ⟨by linarith [hsub.1], by linarith [hsub.2]⟩

private lemma exists_support_bound_on_negOne_to {a : ℝ → ℝ} (ha : WaveSpeedA1 a)
    {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁) (T : ℝ) (hT : 0 ≤ T) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc (-1 : ℝ) T, support (waveSol a u₀ u₁ t) ⊆ Icc (-R) R := by
  obtain ⟨R_pos, hR_pos, hsupp_pos⟩ := exists_uniform_support_bound ha hu₀ hu₁ T hT
  obtain ⟨L₀, hL₀, hs₀⟩ := hu₀.exists_support_subset_Icc
  obtain ⟨L₁, hL₁, hs₁⟩ := hu₁.exists_support_subset_Icc
  let L := max L₀ L₁
  have hs₀' : support u₀ ⊆ Icc (-L) L := hs₀.trans (Icc_subset_Icc
    (by linarith [le_max_left L₀ L₁]) (le_max_left L₀ L₁))
  have hs₁_0 : support u₁ ⊆ Icc (-L) L := hs₁.trans (Icc_subset_Icc
    (by linarith [le_max_right L₀ L₁]) (le_max_right L₀ L₁))
  have hs₁' : support (fun y ↦ -u₁ y) ⊆ Icc (-L) L := fun y hy ↦
    hs₁_0 (mem_support.mpr (neg_ne_zero.mp (mem_support.mp hy)))
  have hu₁_neg : IsTestFunction (fun y ↦ -u₁ y) := ⟨hu₁.1.neg, hu₁.2.neg⟩
  let aT := TimeVarWave.extendPosWaveSpeed a
  have haT := TimeVarWave.contDiff_extendPosWaveSpeed ha.1 ha.2.1
  have haT_pos := TimeVarWave.extendPosWaveSpeed_pos ha.2.1
  let a_back : ℝ → ℝ := fun s ↦ aT (-s)
  have ha_back : ContDiffOn ℝ 1 a_back (Ici 0) := (haT.comp contDiff_neg).contDiffOn
  have ha_back_pos : ∀ s ≥ 0, 0 < a_back s := fun s _ ↦ haT_pos (-s)
  have hcl := isClassicalWaveSolution_waveSol ha.1 ha.2.1 hu₀ hu₁
  let u_back : ℝ → ℝ → ℝ := fun s y ↦ waveSol a u₀ u₁ (-s) y
  have hu_back_cl : IsClassicalWaveSolution a_back u₀ (fun y ↦ -u₁ y) u_back := by
    refine ⟨hcl.1.comp (contDiff_fst.neg.prodMk contDiff_snd), fun s _ y ↦ ?_,
      fun y ↦ by simpa [u_back] using hcl.2.2.1 y, fun y ↦ ?_⟩
    · have hd1 (r : ℝ) : deriv (fun q ↦ u_back q y) r =
          -deriv (fun q ↦ waveSol a u₀ u₁ q y) (-r) := by
        have h1 : HasDerivAt (fun q ↦ waveSol a u₀ u₁ q y)
            (deriv (fun q ↦ waveSol a u₀ u₁ q y) (-r)) (-r) :=
          (hasDerivAt_time_of_c2 hcl.1 (-r) y).deriv ▸ hasDerivAt_time_of_c2 hcl.1 (-r) y
        have h1' : HasDerivAt (fun q ↦ waveSol a u₀ u₁ (-q) y)
            (-deriv (fun q ↦ waveSol a u₀ u₁ q y) (-r)) r :=
          (h1.comp r (hasDerivAt_neg r)).congr_deriv (mul_neg_one _)
        exact h1'.deriv
      have hd2 : deriv (fun r ↦ deriv (fun q ↦ u_back q y) r) s =
          deriv (fun r ↦ deriv (fun q ↦ waveSol a u₀ u₁ q y) r) (-s) := by
        rw [funext hd1]
        have h2 : HasDerivAt (fun r ↦ -deriv (fun q ↦ waveSol a u₀ u₁ q y) (-r))
            (deriv (fun r ↦ deriv (fun q ↦ waveSol a u₀ u₁ q y) r) (-s)) s :=
          (((hasDerivAt_snd_time_of_c2 hcl.1 (-s) y).comp s (hasDerivAt_neg s)).neg).congr_deriv
            (by ring)
        exact h2.deriv
      rw [hd2]
      have hpde_neg := TimeVarWave.fourierWaveSynth_wave_pde haT haT_pos
        hu₀.contDiff hu₀.hasCompactSupport hu₁.contDiff hu₁.hasCompactSupport (-s) y
      dsimp only [u_back, a_back]
      simp only [waveSol_def]
      exact hpde_neg
    · have h1 : HasDerivAt (fun q ↦ waveSol a u₀ u₁ q y)
          (deriv (fun q ↦ waveSol a u₀ u₁ q y) (-0)) (-0) := by
        rw [neg_zero]
        exact (hasDerivAt_time_of_c2 hcl.1 0 y).deriv ▸ hasDerivAt_time_of_c2 hcl.1 0 y
      have h2 : HasDerivAt (fun q ↦ waveSol a u₀ u₁ (-q) y) (-u₁ y) (0 : ℝ) :=
        (h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by
          simp only [neg_zero, hcl.2.2.2 y, mul_neg, mul_one])
      exact h2.deriv
  let R_neg := L + ∫ s in (0 : ℝ)..(1 : ℝ), a_back s
  have hR_neg : 0 ≤ R_neg := by
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..(1 : ℝ), a_back s :=
      intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ (ha_back_pos s hs.1).le
    have hL : 0 ≤ L := le_max_of_le_left hL₀
    dsimp only [R_neg]; linarith
  refine ⟨max R_pos R_neg, le_max_of_le_left hR_pos, fun t ht x hx ↦ ?_⟩
  rcases le_or_gt 0 t with ht_nn | ht_neg
  · have hm := hsupp_pos t ⟨ht_nn, ht.2⟩ hx
    exact ⟨by linarith [hm.1, le_max_left R_pos R_neg], by linarith [hm.2, le_max_left R_pos R_neg]⟩
  · have hs_nn : 0 ≤ -t := by linarith
    have hs_le1 : -t ≤ 1 := by linarith [ht.1]
    have habs : |x| ≤ R_neg := by
      by_contra hgt
      have hgt' : R_neg < |x| := not_le.mp hgt
      have hint_le : ∫ s in (0 : ℝ)..(-t), a_back s ≤ ∫ s in (0 : ℝ)..(1 : ℝ), a_back s := by
        rw [intervalIntegral.integral_of_le hs_nn, intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_mono_set
          ((ha_back.continuousOn.mono
            (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0)).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self)
          (Eventually.of_forall fun s ↦ (haT_pos (-s)).le)
          (Ioc_subset_Ioc_right hs_le1).eventuallySubset
      have hgt'' : L + ∫ s in (0 : ℝ)..(-t), a_back s < |x| := by
        dsimp only [R_neg] at hgt'; linarith
      have hz := (waveSol_eq_zero_of_abs_gt ha_back ha_back_pos hu₀ hu₁_neg hs₀' hs₁' hs_nn hgt'').1
      have heq := eq_waveSol_of_isClassicalWaveSolution ha_back ha_back_pos hu₀ hu₁_neg
        hu_back_cl hs_nn x
      dsimp only [u_back] at heq; rw [neg_neg] at heq
      exact mem_support.mp hx (heq.trans hz)
    have habs' := abs_le.mp habs
    exact ⟨by linarith [habs'.1, le_max_right R_pos R_neg],
      by linarith [habs'.2, le_max_right R_pos R_neg]⟩

/-- Spatial derivatives of `v(t, x) := antiderivWave (waveSol a u₀ u₁) t x`:
`∂_x v(t, x) = u(t, x)` and `∂_x² v(t, x) = ∂_x u(t, x)` for all `t ≥ 0` and `x : ℝ`
(Section 2, line 266). -/
theorem deriv_antiderivWave_space {a : ℝ → ℝ} (ha : WaveSpeedA1 a) {u₀ u₁ : ℝ → ℝ}
    (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (antiderivWave (waveSol a u₀ u₁) t) (waveSol a u₀ u₁ t x) x ∧
      deriv (antiderivWave (waveSol a u₀ u₁) t) x = waveSol a u₀ u₁ t x ∧
      deriv (deriv (antiderivWave (waveSol a u₀ u₁) t)) x = deriv (waveSol a u₀ u₁ t) x := by
  obtain ⟨R, _, hsupp⟩ := exists_uniform_support_bound ha hu₀ hu₁ t ht
  have hcomp : HasCompactSupport (waveSol a u₀ u₁ t) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hsupp t ⟨ht, le_rfl⟩)
  have hcont : Continuous (waveSol a u₀ u₁ t) :=
    (contDiff_waveSol_space ha.1 ha.2.1 hu₀ hu₁ t).continuous
  have hint : Integrable (waveSol a u₀ u₁ t) volume := hcont.integrable_of_hasCompactSupport hcomp
  have hd := hasDerivAt_spatialAntideriv hcont hint x
  have hfn : deriv (antiderivWave (waveSol a u₀ u₁) t) = waveSol a u₀ u₁ t :=
    funext fun y ↦ (hasDerivAt_spatialAntideriv hcont hint y).deriv
  exact ⟨hd, hd.deriv, congrFun (congrArg deriv hfn) x⟩

/-- Remark 2.1: For every `t ≥ 0`, `lim_{x → +∞} v(t, x) = ∫ u(t, y) dy` and its complex
embedding equals the zero-frequency Fourier mode `angularFourier (u t) 0`. -/
theorem tendsto_antiderivWave_atTop_eq_angularFourier_zero {a : ℝ → ℝ} (ha : WaveSpeedA1 a)
    {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (antiderivWave (waveSol a u₀ u₁) t) atTop
        (𝓝 (∫ y : ℝ, waveSol a u₀ u₁ t y)) ∧
      ((∫ y : ℝ, waveSol a u₀ u₁ t y : ℝ) : ℂ) =
        TimeVarWave.angularFourier (waveSol a u₀ u₁ t) 0 := by
  obtain ⟨R, _, hsupp⟩ := exists_uniform_support_bound ha hu₀ hu₁ t ht
  have hsub := hsupp t ⟨ht, le_rfl⟩
  have hcomp : HasCompactSupport (waveSol a u₀ u₁ t) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub
  have hint : Integrable (waveSol a u₀ u₁ t) volume :=
    (contDiff_waveSol_space ha.1 ha.2.1 hu₀ hu₁ t).continuous.integrable_of_hasCompactSupport hcomp
  refine ⟨tendsto_atTop_of_eventually_const (i₀ := R + 1) fun x hx ↦ ?_, ?_⟩
  · rw [antiderivWave_def,
      spatialAntideriv_eq_intervalIntegral hint hsub (a := -(R + 1)) (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    by_contra hy0
    have hm := hsub (mem_support.mpr hy0)
    exact hy ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · rw [TimeVarWave.angularFourier_def]
    trans (∫ y : ℝ, ((waveSol a u₀ u₁ t y : ℝ) : ℂ))
    · exact integral_ofReal.symm
    · refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp

private lemma continuous_parametric_antideriv {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (a : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ y in a..p.2, f p.1 y) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, x₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let S := |s₀| + 1
  let K := max (|a| + 1) (|x₀| + 1)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -S) (b := S) |>.prod
    (isCompact_Icc (a := -K) (b := K))).exists_bound_of_continuousOn hf.continuousOn
  let M_b := max B 1
  have hM_pos : 0 < M_b := by positivity
  let g : ℝ → ℝ := fun s ↦ ∫ y in a..x₀, f s y
  have hg_cont : ContinuousAt g s₀ := by
    have hdom_ioc (c d : ℝ) (hcd : c ≤ d) (hKc : -K ≤ c) (hKd : d ≤ K) :
        ContinuousAt (fun s ↦ ∫ y in Ioc c d, f s y) s₀ := by
      have hid_c : Continuous (fun x : ℝ ↦ x) := continuous_id
      exact (continuousOn_of_dominated (bound := fun _ ↦ M_b)
        (fun s _ ↦ (hf.comp ((continuous_const (y := s)).prodMk hid_c)).aestronglyMeasurable)
        (fun s hs ↦ ae_restrict_mem measurableSet_Ioc |>.mono fun y hy ↦
          (hB (s, y) ⟨hs, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩).trans (le_max_left B 1))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (ae_of_all _ fun y ↦
          (hf.comp (hid_c.prodMk (continuous_const (y := y)))).continuousOn)
        |>.continuousAt (Icc_mem_nhds (a := -S) (b := S)
          (by dsimp only [S]; linarith [neg_le_abs s₀])
          (by dsimp only [S]; linarith [le_abs_self s₀])))
    rcases le_total a x₀ with hle | hle
    · have hg_eq : g = fun s ↦ ∫ y in Ioc a x₀, f s y := by
        ext s; exact intervalIntegral.integral_of_le hle
      rw [hg_eq]
      exact hdom_ioc a x₀ hle
        (by dsimp only [K]; linarith [neg_le_abs a, le_max_left (|a| + 1) (|x₀| + 1)])
        (by dsimp only [K]; linarith [le_abs_self x₀, le_max_right (|a| + 1) (|x₀| + 1)])
    · have hg_eq : g = fun s ↦ -∫ y in Ioc x₀ a, f s y := by
        ext s; dsimp only [g]
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hle]
      rw [hg_eq]
      exact (hdom_ioc x₀ a hle
        (by dsimp only [K]; linarith [neg_le_abs x₀, le_max_right (|a| + 1) (|x₀| + 1)])
        (by dsimp only [K]; linarith [le_abs_self a, le_max_left (|a| + 1) (|x₀| + 1)])).neg
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hg_cont (ε / 2) (half_pos hε)
  refine ⟨min (min δ₁ 1) (ε / (2 * M_b)), by positivity, fun {p} hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hp
  have hs_lt : dist p.1 s₀ < min δ₁ 1 := hp.1.trans_le (min_le_left _ _)
  have hx_lt1 : dist p.2 x₀ < 1 :=
    (hp.2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hx_lt2 : dist p.2 x₀ < ε / (2 * M_b) := hp.2.trans_le (min_le_right _ _)
  have h1 : dist (g p.1) (g s₀) < ε / 2 := hδ₁ (hs_lt.trans_le (min_le_left _ _))
  have hsplit : (∫ y in a..p.2, f p.1 y) - (∫ y in a..x₀, f s₀ y) =
      (g p.1 - g s₀) + (∫ y in x₀..p.2, f p.1 y) := by
    have hfp_c : Continuous (fun y : ℝ ↦ f p.1 y) :=
      hf.comp ((continuous_const (y := p.1)).prodMk continuous_id)
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hfp_c.intervalIntegrable a x₀) (hfp_c.intervalIntegrable x₀ p.2)
    dsimp only [g]; linarith
  have h2_bound : ‖∫ y in x₀..p.2, f p.1 y‖ ≤ M_b * |p.2 - x₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    have hs_mem : p.1 ∈ Icc (-S) S := by
      have habs := abs_lt.mp (by simpa [Real.dist_eq] using hs_lt.trans_le (min_le_right _ _))
      exact ⟨by dsimp only [S]; linarith [neg_le_abs s₀, habs.1],
        by dsimp only [S]; linarith [le_abs_self s₀, habs.2]⟩
    have hy_mem : y ∈ Icc (-K) K := by
      have hx_abs := abs_lt.mp (by simpa [Real.dist_eq] using hx_lt1)
      have hy_u : y ∈ uIcc x₀ p.2 := uIoc_subset_uIcc hy
      have hy_cc : y ∈ Icc (min x₀ p.2) (max x₀ p.2) := by rwa [← Icc_min_max] at hy_u
      have hmin : x₀ - 1 ≤ min x₀ p.2 := le_min (by linarith) (by linarith [hx_abs.1])
      have hmax : max x₀ p.2 ≤ x₀ + 1 := max_le (by linarith) (by linarith [hx_abs.2])
      exact ⟨by dsimp only [K]; linarith [hy_cc.1, neg_le_abs x₀,
          le_max_right (|a| + 1) (|x₀| + 1)],
        by dsimp only [K]; linarith [hy_cc.2, le_abs_self x₀,
          le_max_right (|a| + 1) (|x₀| + 1)]⟩
    exact (hB (p.1, y) ⟨hs_mem, hy_mem⟩).trans (le_max_left B 1)
  have h2_lt : ‖∫ y in x₀..p.2, f p.1 y‖ < ε / 2 := by
    calc ‖∫ y in x₀..p.2, f p.1 y‖ ≤ M_b * |p.2 - x₀| := h2_bound
      _ < M_b * (ε / (2 * M_b)) := mul_lt_mul_of_pos_left
          (by simpa [Real.dist_eq] using hx_lt2) hM_pos
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq] at h1 ⊢
  calc |(∫ y in a..p.2, f p.1 y) - (∫ y in a..x₀, f s₀ y)|
      = |(g p.1 - g s₀) + (∫ y in x₀..p.2, f p.1 y)| := by rw [hsplit]
    _ ≤ |g p.1 - g s₀| + ‖∫ y in x₀..p.2, f p.1 y‖ := by
        simpa [Real.norm_eq_abs] using norm_add_le (g p.1 - g s₀) (∫ y in x₀..p.2, f p.1 y)
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2_lt
    _ = ε := add_halves ε

private lemma antiderivWave_time_and_energy_on_Icc {a : ℝ → ℝ} (ha : WaveSpeedA1 a)
    {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁)
    (hv₁ : MemLp (spatialAntideriv u₁) 2 volume) {T : ℝ} (hT : 0 < T) :
    let u := waveSol a u₀ u₁
    let v := antiderivWave u
    (∀ t ∈ Ioo 0 T, ∀ x : ℝ,
      deriv (fun s ↦ deriv (fun r ↦ v r x) s) t - a t ^ 2 * deriv (deriv (v t)) x = 0) ∧
    (∀ t ∈ Ioo 0 T,
      HasDerivAt (totalEnergy a v) (a t * derivWithin a (Ici 0) t * l2NormSq (u t)) t) ∧
    ContinuousOn (totalEnergy a v) (Icc 0 T) := by
  intro u v
  obtain ⟨R, _, hsupp⟩ := exists_support_bound_on_negOne_to ha hu₀ hu₁ (T + 1) (by linarith)
  obtain ⟨L₁, _, hs₁⟩ := hu₁.exists_support_subset_Icc
  let M := max R L₁ + 2
  have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_left R L₁]
  have hRM : R + 1 ≤ M := by dsimp only [M]; linarith [le_max_left R L₁]
  have hLM : L₁ + 1 ≤ M := by dsimp only [M]; linarith [le_max_right R L₁]
  have hcl := isClassicalWaveSolution_waveSol ha.1 ha.2.1 hu₀ hu₁
  have hu_cont : Continuous (Function.uncurry u) := hcl.1.continuous
  have hut_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun r ↦ u r p.2) p.1) :=
    continuous_time_deriv_of_c2 hcl.1
  have hutt_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun q ↦ deriv (fun r ↦ u r p.2) q) p.1) :=
    continuous_snd_time_deriv_of_c2 hcl.1
  let aT := TimeVarWave.extendPosWaveSpeed a
  have haT := TimeVarWave.contDiff_extendPosWaveSpeed ha.1 ha.2.1
  have hvan_ext : ∀ s ∈ Icc (-1 : ℝ) (T + 1), ∀ y : ℝ, R + 1 ≤ |y| →
      u s y = 0 ∧ deriv (fun r ↦ u r y) s = 0 ∧ deriv (u s) y = 0 := by
    intro s hs y hy
    have hz : ∀ r ∈ Icc (-1 : ℝ) (T + 1), u r y = 0 := fun r hr ↦ by
      by_contra hne
      have hm := hsupp r hr (mem_support.mpr hne)
      have habs := abs_le.mpr ⟨hm.1, hm.2⟩
      linarith
    have hut : deriv (fun r ↦ u r y) s = 0 := by
      have hwithin : derivWithin (fun r ↦ u r y) (Icc (-1) (T + 1)) s = 0 := by
        rw [derivWithin_congr (fun r hr ↦ hz r hr) (hz s hs)]
        exact congrFun (derivWithin_const (Icc (-1) (T + 1)) (0 : ℝ)) s
      rw [← hwithin, (hasDerivAt_time_of_c2 hcl.1 s y).deriv]
      exact ((hasDerivAt_time_of_c2 hcl.1 s y).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by linarith) s hs)).symm
    have hux : deriv (u s) y = 0 := by
      have hy_not : y ∉ Icc (-R) R := fun h ↦ by linarith [abs_le.mpr ⟨h.1, h.2⟩]
      have hev : u s =ᶠ[𝓝 y] (fun _ : ℝ ↦ (0 : ℝ)) := Filter.eventually_of_mem
        (isOpen_compl_iff.mpr isClosed_Icc |>.mem_nhds hy_not) fun z hz' ↦ by
          by_contra hne; exact hz' (hsupp s hs (mem_support.mpr hne))
      rw [hev.deriv_eq, deriv_const]
    exact ⟨hz s hs, hut, hux⟩
  have hv_eq_int (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) (T + 1)) (x : ℝ) :
      v s x = ∫ y in (-M)..x, u s y := by
    have hcomp : HasCompactSupport (u s) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hsupp s hs)
    have hint : Integrable (u s) volume :=
      (contDiff_waveSol_space ha.1 ha.2.1 hu₀ hu₁ s).continuous.integrable_of_hasCompactSupport
        hcomp
    exact spatialAntideriv_eq_intervalIntegral hint (hsupp s hs) (a := -M) (by linarith)
  have hv_dt (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) :
      HasDerivAt (fun r ↦ v r x) (∫ y in (-M)..x, deriv (fun q ↦ u q y) s) s := by
    have hs_open : s ∈ Ioo (-1 : ℝ) (T + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := T + 1) |>.prod
      (isCompact_uIcc (a := -M) (b := x))).exists_bound_of_continuousOn hut_cont.continuousOn
    have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds hs_open.1 hs_open.2)
      (Eventually.of_forall fun r ↦
        (hu_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hu_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-M) x)
      (hut_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y hy r hr ↦
        (hB (r, y) ⟨Ioo_subset_Icc_self hr, uIoc_subset_uIcc hy⟩).trans (le_max_left B 0))
      (intervalIntegrable_const (μ := volume) (a := -M) (b := x) (c := max B 0))
      (ae_of_all _ fun y _ r _ ↦ by
        have hd1 := hasDerivAt_time_of_c2 hcl.1 r y
        have hd2 : HasDerivAt (fun q ↦ u q y) (deriv (fun q ↦ u q y) r) r := by
          rw [hd1.deriv]; exact hd1
        exact hd2)).2
    refine hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hs_open.1 hs_open.2) fun r hr ↦ ?_)
    exact hv_eq_int r (Ioo_subset_Icc_self hr) x
  have hv_dtt (s : ℝ) (hs : s ∈ Ioo 0 T) (x : ℝ) :
      HasDerivAt (fun r ↦ deriv (fun q ↦ v q x) r)
        (∫ y in (-M)..x, deriv (fun q ↦ deriv (fun r ↦ u r y) q) s) s := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T) |>.prod
      (isCompact_uIcc (a := -M) (b := x))).exists_bound_of_continuousOn hutt_cont.continuousOn
    have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds hs.1 hs.2)
      (Eventually.of_forall fun r ↦
        (hut_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hut_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-M) x)
      (hutt_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y hy r hr ↦
        (hB (r, y) ⟨Ioo_subset_Icc_self hr, uIoc_subset_uIcc hy⟩).trans (le_max_left B 0))
      (intervalIntegrable_const (μ := volume) (a := -M) (b := x) (c := max B 0))
      (ae_of_all _ fun y _ r _ ↦ hasDerivAt_snd_time_of_c2 hcl.1 r y)).2
    refine hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦ ?_)
    exact (hv_dt r (Ioo_subset_Icc_self hr) x).deriv
  have hpde_v : ∀ t ∈ Ioo 0 T, ∀ x : ℝ,
      deriv (fun s ↦ deriv (fun r ↦ v r x) s) t - a t ^ 2 * deriv (deriv (v t)) x = 0 := by
    intro t ht x
    rw [(hv_dtt t ht x).deriv, (deriv_antiderivWave_space ha hu₀ hu₁ ht.1.le x).2.2]
    have hftc : ∫ y in (-M)..x, a t ^ 2 * deriv (deriv (u t)) y =
        a t ^ 2 * (deriv (u t) x - deriv (u t) (-M)) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hc3 : ContDiff ℝ ((1 : ℕ) + 1 + 1) (u t) :=
        (contDiff_waveSol_space ha.1 ha.2.1 hu₀ hu₁ t).of_le (by decide)
      rw [contDiff_succ_iff_deriv, contDiff_succ_iff_deriv] at hc3
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ (hc3.2.2.1 y).hasDerivAt)
        ((hc3.2.2.2.2.continuous).intervalIntegrable (-M) x)
    have hint_eq : ∫ y in (-M)..x, deriv (fun q ↦ deriv (fun r ↦ u r y) q) t =
        ∫ y in (-M)..x, a t ^ 2 * deriv (deriv (u t)) y :=
      intervalIntegral.integral_congr fun y _ ↦ sub_eq_zero.mp (hcl.2.1 t ht.1 y)
    have hnegM : deriv (u t) (-M) = 0 :=
      (hvan_ext t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (-M) (by
        rw [abs_neg, abs_of_pos hM_pos]; exact hRM)).2.2
    rw [hint_eq, hftc, hnegM, sub_zero, sub_self]
  have hQ_zero : ∀ s ∈ Icc 0 T, ∫ y in (-M)..M, deriv (fun r ↦ u r y) s = 0 := by
    let Q : ℝ → ℝ := fun s ↦ ∫ y in (-M)..M, deriv (fun r ↦ u r y) s
    have hut_cont' : Continuous (Function.uncurry fun s y : ℝ ↦ deriv (fun r ↦ u r y) s) :=
      hut_cont
    have hQ_cont : Continuous Q :=
      (continuous_parametric_antideriv hut_cont' (-M)).comp
        (continuous_id.prodMk (continuous_const (y := M)))
    have hQ_deriv (s : ℝ) (hs : s ∈ Ioo 0 T) :
        HasDerivAt Q (∫ y in (-M)..M, deriv (fun q ↦ deriv (fun r ↦ u r y) q) s) s := by
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T) |>.prod
        (isCompact_uIcc (a := -M) (b := M))).exists_bound_of_continuousOn hutt_cont.continuousOn
      exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Ioo_mem_nhds hs.1 hs.2)
        (Eventually.of_forall fun r ↦
          (hut_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hut_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-M) M)
        (hutt_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun y hy r hr ↦
          (hB (r, y) ⟨Ioo_subset_Icc_self hr, uIoc_subset_uIcc hy⟩).trans (le_max_left B 0))
        (intervalIntegrable_const (μ := volume) (a := -M) (b := M) (c := max B 0))
        (ae_of_all _ fun y _ r _ ↦ hasDerivAt_snd_time_of_c2 hcl.1 r y)).2
    have hQ_d0 (s : ℝ) (hs : s ∈ Ioo 0 T) :
        ∫ y in (-M)..M, deriv (fun q ↦ deriv (fun r ↦ u r y) q) s = 0 := by
      have hint_eq : ∫ y in (-M)..M, deriv (fun q ↦ deriv (fun r ↦ u r y) q) s =
          ∫ y in (-M)..M, a s ^ 2 * deriv (deriv (u s)) y :=
        intervalIntegral.integral_congr fun y _ ↦ sub_eq_zero.mp (hcl.2.1 s hs.1 y)
      have hftc : ∫ y in (-M)..M, a s ^ 2 * deriv (deriv (u s)) y =
          a s ^ 2 * (deriv (u s) M - deriv (u s) (-M)) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hc3 : ContDiff ℝ ((1 : ℕ) + 1 + 1) (u s) :=
          (contDiff_waveSol_space ha.1 ha.2.1 hu₀ hu₁ s).of_le (by decide)
        rw [contDiff_succ_iff_deriv, contDiff_succ_iff_deriv] at hc3
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ ↦ (hc3.2.2.1 y).hasDerivAt)
          ((hc3.2.2.2.2.continuous).intervalIntegrable (-M) M)
      have hposM : deriv (u s) M = 0 :=
        (hvan_ext s ⟨by linarith [hs.1], by linarith [hs.2]⟩ M (by
          rw [abs_of_pos hM_pos]; exact hRM)).2.2
      have hnegM : deriv (u s) (-M) = 0 :=
        (hvan_ext s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (-M) (by
          rw [abs_neg, abs_of_pos hM_pos]; exact hRM)).2.2
      rw [hint_eq, hftc, hposM, hnegM, sub_self, mul_zero]
    have hQ_const : ∀ s ∈ Icc 0 T, Q s = Q 0 := fun s hs ↦ by
      have hd_sub (r : ℝ) (hr : r ∈ Ioo 0 T) : HasDerivAt (fun q ↦ Q q - Q 0) 0 r := by
        simpa [hQ_d0 r hr] using (hQ_deriv r hr).sub_const (Q 0)
      have hd_sub' (r : ℝ) (hr : r ∈ Ioo 0 T) : HasDerivAt (fun q ↦ Q 0 - Q q) 0 r :=
        ((hd_sub r hr).neg.congr_of_eventuallyEq
          (Eventually.of_forall fun q ↦ (neg_sub (Q q) (Q 0)).symm)).congr_deriv neg_zero
      have hle1 := gronwall_of_hasDerivAt_le (K := 0) (hQ_cont.sub continuous_const).continuousOn
        hd_sub (fun _ _ ↦ by simp) hs
      have hle2 := gronwall_of_hasDerivAt_le (K := 0) (continuous_const.sub hQ_cont).continuousOn
        hd_sub' (fun _ _ ↦ by simp) hs
      simp only [Pi.sub_apply, zero_mul, Real.exp_zero, mul_one] at hle1 hle2
      linarith [hle1, hle2]
    have hQ0 : Q 0 = 0 := by
      dsimp only [Q]
      have hcongr : ∫ y in (-M)..M, deriv (fun r ↦ u r y) 0 = ∫ y in (-M)..M, u₁ y :=
        intervalIntegral.integral_congr fun y _ ↦ hcl.2.2.2 y
      rw [hcongr, intervalIntegral.integral_of_le (by linarith)]
      have hfull : ∫ y in Ioc (-M) M, u₁ y = ∫ y : ℝ, u₁ y := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero (f := u₁) fun y hy ↦ ?_
        by_contra hy0
        have hm₁ := hs₁ (mem_support.mpr hy0)
        exact hy ⟨by linarith [hm₁.1, hLM], by linarith [hm₁.2, hLM]⟩
      rw [hfull]
      exact (memLp_spatialAntideriv_iff_integral_eq_zero hu₁).mp hv₁
    intro s hs
    have hQs := hQ_const s hs
    dsimp only [Q] at hQs
    rw [hQs]
    exact hQ0
  have hvt_ext (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) (hx : M ≤ |x|) :
      deriv (fun r ↦ v r x) s = 0 := by
    rw [(hv_dt s hs x).deriv]
    have hs' : s ∈ Icc (-1 : ℝ) (T + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rcases le_or_gt 0 x with hx_nn | hx_neg
    · have hxM : M ≤ x := by rwa [abs_of_nonneg hx_nn] at hx
      have hi1 : IntervalIntegrable (fun y ↦ deriv (fun r ↦ u r y) s) volume (-M) M :=
        (hut_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-M) M
      have hi2 : IntervalIntegrable (fun y ↦ deriv (fun r ↦ u r y) s) volume M x :=
        (hut_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable M x
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        hQ_zero s hs, zero_add,
        intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le hxM] at hy
      exact (hvan_ext s hs' y (by rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.1])).2.1
    · have hxM : x ≤ -M := by rw [abs_of_neg hx_neg] at hx; linarith
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_ge hxM] at hy
      exact (hvan_ext s hs' y (by
        rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2])).2.1
  have hvx_ext (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) (hx : M ≤ |x|) :
      deriv (v s) x = 0 := by
    rw [(deriv_antiderivWave_space ha hu₀ hu₁ hs.1 x).2.1]
    exact (hvan_ext s ⟨by linarith [hs.1], by linarith [hs.2]⟩ x (by linarith)).1
  have hE_int_eq (s : ℝ) (hs : s ∈ Icc 0 T) :
      totalEnergy a v s =
        2⁻¹ * ((∫ x in (-M)..M, deriv (fun r ↦ v r x) s ^ 2) +
          a s ^ 2 * (∫ x in (-M)..M, u s x ^ 2)) := by
    rw [totalEnergy_def, l2NormSq_def, l2NormSq_def]
    have h1 : ∫ x : ℝ, deriv (fun r ↦ v r x) s ^ 2 =
        ∫ x in (-M)..M, deriv (fun r ↦ v r x) s ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      have hx' : M ≤ |x| := by
        by_contra hlt
        have habs := abs_lt.mp (not_le.mp hlt)
        exact hx ⟨habs.1, habs.2.le⟩
      rw [hvt_ext s hs x hx', sq, zero_mul]
    have h2 : ∫ x : ℝ, deriv (v s) x ^ 2 = ∫ x in (-M)..M, u s x ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hcongr : ∫ x in Ioc (-M) M, deriv (v s) x ^ 2 = ∫ x in Ioc (-M) M, u s x ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
          rw [(deriv_antiderivWave_space ha hu₀ hu₁ hs.1 x).2.1]
      rw [← hcongr]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      have hx' : M ≤ |x| := by
        by_contra hlt
        have habs := abs_lt.mp (not_le.mp hlt)
        exact hx ⟨habs.1, habs.2.le⟩
      rw [hvx_ext s hs x hx', sq, zero_mul]
    rw [h1, h2]
  have hut_cont' : Continuous (Function.uncurry fun s y : ℝ ↦ deriv (fun r ↦ u r y) s) :=
    hut_cont
  have hutt_cont' :
      Continuous (Function.uncurry fun s y : ℝ ↦ deriv (fun q ↦ deriv (fun r ↦ u r y) q) s) :=
    hutt_cont
  have hE_cont : ContinuousOn (totalEnergy a v) (Icc 0 T) := by
    have h_term1 :
        ContinuousOn (fun s ↦ ∫ x in (-M)..M, deriv (fun r ↦ v r x) s ^ 2) (Icc 0 T) := by
      have hg1 : Continuous
          (Function.uncurry fun s x : ℝ ↦ (∫ y in (-M)..x, deriv (fun r ↦ u r y) s) ^ 2) :=
        (continuous_parametric_antideriv hut_cont' (-M)).pow 2
      refine ((continuous_parametric_antideriv hg1 (-M)).comp
        (continuous_id.prodMk (continuous_const (y := M)))).continuousOn.congr fun s hs ↦ ?_
      dsimp only [Function.comp_apply, id_eq]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [(hv_dt s hs x).deriv]
    have h_term2 : ContinuousOn (fun s ↦ ∫ x in (-M)..M, u s x ^ 2) (Icc 0 T) := by
      have hg2 : Continuous (Function.uncurry fun s x : ℝ ↦ u s x ^ 2) := hu_cont.pow 2
      exact ((continuous_parametric_antideriv hg2 (-M)).comp
        (continuous_id.prodMk (continuous_const (y := M)))).continuousOn
    exact (continuousOn_const.mul
      (h_term1.add (((ha.1.continuousOn.mono Icc_subset_Ici_self).pow 2).mul h_term2))).congr
      fun s hs ↦ hE_int_eq s hs
  refine ⟨hpde_v, fun s hs ↦ ?_, hE_cont⟩
  have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  have hI1_d : HasDerivAt (fun r ↦ ∫ x in (-M)..M, deriv (fun q ↦ v q x) r ^ 2)
      (∫ x in (-M)..M, 2 * deriv (fun q ↦ v q x) s *
        deriv (fun q ↦ deriv (fun w ↦ v w x) q) s) s := by
    let F1 : ℝ → ℝ → ℝ := fun r x ↦ (∫ y in (-M)..x, deriv (fun q ↦ u q y) r) ^ 2
    let F1' : ℝ → ℝ → ℝ := fun r x ↦
      2 * (∫ y in (-M)..x, deriv (fun q ↦ u q y) r) *
        (∫ y in (-M)..x, deriv (fun q ↦ deriv (fun w ↦ u w y) q) r)
    have hF1_c : Continuous (Function.uncurry F1) :=
      (continuous_parametric_antideriv hut_cont' (-M)).pow 2
    have hF1'_c : Continuous (Function.uncurry F1') :=
      (continuous_const.mul (continuous_parametric_antideriv hut_cont' (-M))).mul
        (continuous_parametric_antideriv hutt_cont' (-M))
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T) |>.prod
      (isCompact_uIcc (a := -M) (b := M))).exists_bound_of_continuousOn hF1'_c.continuousOn
    have hd : HasDerivAt (fun r ↦ ∫ x in (-M)..M, F1 r x) (∫ x in (-M)..M, F1' s x) s :=
      (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := F1) (F' := F1')
        (Ioo_mem_nhds hs.1 hs.2)
        (Eventually.of_forall fun r ↦
          (hF1_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hF1_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-M) M)
        (hF1'_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun x hx r hr ↦
          (hB (r, x) ⟨Ioo_subset_Icc_self hr, uIoc_subset_uIcc hx⟩).trans (le_max_left B 0))
        (intervalIntegrable_const (μ := volume) (a := -M) (b := M) (c := max B 0))
        (ae_of_all _ fun x _ r hr ↦ by
          have hr_cc := Ioo_subset_Icc_self hr
          have h3 := hv_dtt r hr x
          have h4 : HasDerivAt (fun q ↦ F1 q x) (F1' r x) r := by
            have h3' : HasDerivAt ((fun q ↦ deriv (fun w ↦ v w x) q) ^ 2) (F1' r x) r := by
              convert h3.pow 2 using 1
              dsimp only [F1']
              rw [Nat.cast_ofNat, pow_one, (hv_dt r hr_cc x).deriv]
            refine h3'.congr_of_eventuallyEq (f₁ := fun q ↦ F1 q x)
              (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun q hq ↦ ?_)
            dsimp only [Pi.pow_apply, F1]
            rw [(hv_dt q (Ioo_subset_Icc_self hq) x).deriv]
          exact h4)).2
    refine (hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦
        intervalIntegral.integral_congr fun x _ ↦ by
          dsimp only [F1]; rw [(hv_dt r (Ioo_subset_Icc_self hr) x).deriv])).congr_deriv
      (intervalIntegral.integral_congr fun x _ ↦ by
        dsimp only [F1']; rw [(hv_dt s hs_cc x).deriv, (hv_dtt s hs x).deriv])
  have hI2_d : HasDerivAt (fun r ↦ ∫ x in (-M)..M, u r x ^ 2)
      (∫ x in (-M)..M, 2 * u s x * deriv (fun q ↦ u q x) s) s := by
    let F2' : ℝ → ℝ → ℝ := fun r x ↦ 2 * u r x * deriv (fun q ↦ u q x) r
    have hF2'_c : Continuous (Function.uncurry F2') :=
      (continuous_const.mul hu_cont).mul hut_cont
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T) |>.prod
      (isCompact_uIcc (a := -M) (b := M))).exists_bound_of_continuousOn hF2'_c.continuousOn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds hs.1 hs.2)
      (Eventually.of_forall fun r ↦
        ((hu_cont.pow 2).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (((hu_cont.pow 2).comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-M) M)
      (hF2'_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun x hx r hr ↦
        (hB (r, x) ⟨Ioo_subset_Icc_self hr, uIoc_subset_uIcc hx⟩).trans (le_max_left B 0))
      (intervalIntegrable_const (μ := volume) (a := -M) (b := M) (c := max B 0))
      (ae_of_all _ fun x _ r _ ↦ by
        have hd1 : HasDerivAt (fun q ↦ u q x) (deriv (fun q ↦ u q x) r) r :=
          (hasDerivAt_time_of_c2 hcl.1 r x).deriv ▸ hasDerivAt_time_of_c2 hcl.1 r x
        exact (hd1.pow 2).congr_deriv (by
          dsimp only [F2']; rw [Nat.cast_ofNat, pow_one]))).2
  have ha_d : HasDerivAt a (derivWithin a (Ici 0) s) s := by
    have haT_d : HasDerivAt aT (deriv aT s) s := (haT.differentiable one_ne_zero s).hasDerivAt
    have hev : a =ᶠ[𝓝 s] aT := Filter.eventually_of_mem (Ioi_mem_nhds hs.1) fun r hr ↦
      (TimeVarWave.extendPosWaveSpeed_of_nonneg a (le_of_lt hr)).symm
    have ha_aT : HasDerivAt a (deriv aT s) s := haT_d.congr_of_eventuallyEq hev
    have hd_eq : derivWithin a (Ici 0) s = deriv aT s :=
      ha_aT.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s hs.1.le)
    rwa [hd_eq]
  have htot := ((hI1_d.add ((ha_d.pow 2).mul hI2_d)).const_mul (2⁻¹ : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦
      hE_int_eq r (Ioo_subset_Icc_self hr))
  refine htot.congr_deriv ?_
  have hibp : (∫ x in (-M)..M,
      (deriv (fun q ↦ u q x) s * u s x + deriv (fun q ↦ v q x) s * deriv (u s) x)) = 0 := by
    let ψ : ℝ → ℝ := fun x ↦ deriv (fun q ↦ v q x) s * u s x
    have hψ_d (x : ℝ) : HasDerivAt ψ
        (deriv (fun q ↦ u q x) s * u s x + deriv (fun q ↦ v q x) s * deriv (u s) x) x := by
      have h1 : HasDerivAt (fun y ↦ deriv (fun q ↦ v q y) s) (deriv (fun q ↦ u q x) s) x := by
        have h1_c : Continuous (fun y : ℝ ↦ deriv (fun q ↦ u q y) s) :=
          hut_cont.comp ((continuous_const (y := s)).prodMk continuous_id)
        have h1' := intervalIntegral.integral_hasDerivAt_right
          (h1_c.intervalIntegrable (-M) x)
          (h1_c.stronglyMeasurableAtFilter _ _)
          h1_c.continuousAt
        exact h1'.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hv_dt s hs_cc y).deriv)
      have h2 : HasDerivAt (u s) (deriv (u s) x) x :=
        ((contDiff_waveSol_space ha.1 ha.2.1 hu₀ hu₁ s).differentiable (by simp) x).hasDerivAt
      exact h1.mul h2
    have hψ_c : Continuous (fun x ↦
        deriv (fun q ↦ u q x) s * u s x + deriv (fun q ↦ v q x) s * deriv (u s) x) := by
      have h1 : Continuous (fun x ↦ deriv (fun q ↦ u q x) s) :=
        hut_cont.comp (continuous_const.prodMk continuous_id)
      have h2 : Continuous (u s) := (contDiff_waveSol_space ha.1 ha.2.1 hu₀ hu₁ s).continuous
      have hut_cont' : Continuous (Function.uncurry fun s y : ℝ ↦ deriv (fun r ↦ u r y) s) :=
        hut_cont
      have h3 : Continuous (fun x ↦ deriv (fun q ↦ v q x) s) :=
        ((continuous_parametric_antideriv hut_cont' (-M)).comp
          (continuous_const.prodMk continuous_id)).congr fun x ↦ ((hv_dt s hs_cc x).deriv).symm
      have h4 : Continuous (deriv (u s)) :=
        (contDiff_waveSol_space ha.1 ha.2.1 hu₀ hu₁ s).continuous_deriv (by simp)
      exact (h1.mul h2).add (h3.mul h4)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hψ_d x)
      (hψ_c.intervalIntegrable (-M) M)]
    have huM : u s M = 0 :=
      (hvan_ext s ⟨by linarith [hs.1], by linarith [hs.2]⟩ M (by
        rw [abs_of_pos hM_pos]; exact hRM)).1
    have hunegM : u s (-M) = 0 :=
      (hvan_ext s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (-M) (by
        rw [abs_neg, abs_of_pos hM_pos]; exact hRM)).1
    dsimp only [ψ]; rw [huM, hunegM]; ring
  have hcross : (∫ x in (-M)..M, 2 * deriv (fun q ↦ v q x) s *
      deriv (fun q ↦ deriv (fun w ↦ v w x) q) s) +
      a s ^ 2 * (∫ x in (-M)..M, 2 * u s x * deriv (fun q ↦ u q x) s) = 0 := by
    have hc1 : ∫ x in (-M)..M, 2 * deriv (fun q ↦ v q x) s *
        deriv (fun q ↦ deriv (fun w ↦ v w x) q) s =
        (2 * a s ^ 2) * ∫ x in (-M)..M, deriv (fun q ↦ v q x) s * deriv (u s) x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hp := sub_eq_zero.mp (hpde_v s hs x)
      rw [(deriv_antiderivWave_space ha hu₀ hu₁ hs.1.le x).2.2] at hp
      rw [hp]; ring
    have hc2 : a s ^ 2 * (∫ x in (-M)..M, 2 * u s x * deriv (fun q ↦ u q x) s) =
        (2 * a s ^ 2) * ∫ x in (-M)..M, deriv (fun q ↦ u q x) s * u s x := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hhi1 : IntervalIntegrable (fun x ↦ deriv (fun q ↦ v q x) s * deriv (u s) x)
        volume (-M) M := by
      have hut_cont' : Continuous (Function.uncurry fun s y : ℝ ↦ deriv (fun r ↦ u r y) s) :=
        hut_cont
      have h3 : Continuous (fun x ↦ deriv (fun q ↦ v q x) s) :=
        ((continuous_parametric_antideriv hut_cont' (-M)).comp
          (continuous_const.prodMk continuous_id)).congr fun x ↦ ((hv_dt s hs_cc x).deriv).symm
      have h4 : Continuous (deriv (u s)) :=
        (contDiff_waveSol_space ha.1 ha.2.1 hu₀ hu₁ s).continuous_deriv (by simp)
      exact (h3.mul h4).intervalIntegrable (-M) M
    have hhi2 : IntervalIntegrable (fun x ↦ deriv (fun q ↦ u q x) s * u s x) volume (-M) M :=
      ((hut_cont.comp (continuous_const.prodMk continuous_id)).mul
        (contDiff_waveSol_space ha.1 ha.2.1 hu₀ hu₁ s).continuous).intervalIntegrable (-M) M
    have hsum : (∫ x in (-M)..M, deriv (fun q ↦ v q x) s * deriv (u s) x) +
        (∫ x in (-M)..M, deriv (fun q ↦ u q x) s * u s x) = 0 := by
      rw [← intervalIntegral.integral_add hhi1 hhi2]
      simpa only [add_comm] using hibp
    rw [hc1, hc2, ← mul_add, hsum, mul_zero]
  have hl2_u : l2NormSq (u s) = ∫ x in (-M)..M, u s x ^ 2 := by
    rw [l2NormSq_def, intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hx' : M ≤ |x| := by
      by_contra hlt
      have habs := abs_lt.mp (not_le.mp hlt)
      exact hx ⟨habs.1, habs.2.le⟩
    have huz : u s x = 0 :=
      (hvan_ext s ⟨by linarith [hs.1], by linarith [hs.2]⟩ x (by linarith)).1
    rw [huz, sq, zero_mul]
  simp only [Pi.pow_apply]
  rw [Nat.cast_ofNat, pow_one, hl2_u]
  linarith [hcross]

/-- Primitive energy identity (2.3) (Section 2, lines 242–247): for every `t ≥ 0`,
`E_v(t) = E_v(0) + ∫_0^t a(s) a'(s) ‖v_x(s, ·)‖² ds`. -/
theorem totalEnergy_antiderivWave_eq {a : ℝ → ℝ} (ha : WaveSpeedA1 a)
    {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁)
    (hv₁ : MemLp (spatialAntideriv u₁) 2 volume) {t : ℝ} (ht : 0 ≤ t) :
    let u := waveSol a u₀ u₁
    let v := antiderivWave u
    totalEnergy a v t =
      totalEnergy a v 0 + ∫ s in (0 : ℝ)..t, a s * derivWithin a (Ici 0) s * l2NormSq (u s) := by
  intro u v
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · obtain ⟨_, hE_deriv, hE_cont⟩ := antiderivWave_time_and_energy_on_Icc ha hu₀ hu₁ hv₁ ht_pos
    have hint_c :
        ContinuousOn (fun s ↦ a s * derivWithin a (Ici 0) s * l2NormSq (u s)) (Icc 0 t) := by
      have ha_c : ContinuousOn a (Icc 0 t) := ha.1.continuousOn.mono Icc_subset_Ici_self
      have had_c : ContinuousOn (derivWithin a (Ici 0)) (Icc 0 t) :=
        (ha.1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono Icc_subset_Ici_self
      have hl2_c : ContinuousOn (fun s ↦ l2NormSq (u s)) (Icc 0 t) := by
        obtain ⟨R, _, hsupp⟩ := exists_uniform_support_bound ha hu₀ hu₁ t ht_pos.le
        let M := R + 1
        have hcl := isClassicalWaveSolution_waveSol ha.1 ha.2.1 hu₀ hu₁
        have hu_c : Continuous (Function.uncurry fun s x : ℝ ↦ u s x ^ 2) := hcl.1.continuous.pow 2
        refine ((continuous_parametric_antideriv hu_c (-M)).comp
          (continuous_id.prodMk (continuous_const (y := M)))).continuousOn.congr fun s hs ↦ ?_
        dsimp only [Function.comp_apply, id_eq]
        rw [l2NormSq_def, intervalIntegral.integral_of_le (by dsimp only [M]; linarith)]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        have huz : u s x = 0 := by
          by_contra hne
          have hm := hsupp s hs (mem_support.mpr hne)
          exact hx ⟨by dsimp only [M]; linarith [hm.1], by dsimp only [M]; linarith [hm.2]⟩
        rw [huz, sq, zero_mul]
      exact (ha_c.mul had_c).mul hl2_c
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht_pos
      (f := totalEnergy a v)
      (f' := fun s ↦ a s * derivWithin a (Ici 0) s * l2NormSq (u s))
      (fun s hs ↦ hE_deriv s hs)
      (hint_c.intervalIntegrable_of_Icc ht_pos.le)
      ((hE_cont 0 ⟨le_rfl, ht_pos.le⟩).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT ht_pos)))
      ((hE_cont t ⟨ht_pos.le, le_rfl⟩).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT ht_pos)))
    linarith [hftc]

private lemma totalEnergy_antiderivWave_zero {a : ℝ → ℝ} (ha : WaveSpeedA1 a)
    {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁) :
    totalEnergy a (antiderivWave (waveSol a u₀ u₁)) 0 = 2⁻¹ * initialEnergyConst a u₀ u₁ ^ 2 := by
  let u := waveSol a u₀ u₁
  let v := antiderivWave u
  have hcl := isClassicalWaveSolution_waveSol ha.1 ha.2.1 hu₀ hu₁
  have hu_cont : Continuous (Function.uncurry u) := hcl.1.continuous
  have hut_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun r ↦ u r p.2) p.1) :=
    continuous_time_deriv_of_c2 hcl.1
  obtain ⟨R, _, hsupp⟩ := exists_support_bound_on_negOne_to ha hu₀ hu₁ 1 zero_le_one
  obtain ⟨L₁, _, hs₁⟩ := hu₁.exists_support_subset_Icc
  let M := max R L₁ + 2
  have hRM : R + 1 ≤ M := by dsimp only [M]; linarith [le_max_left R L₁]
  have hLM : L₁ + 1 ≤ M := by dsimp only [M]; linarith [le_max_right R L₁]
  have hvt0 (x : ℝ) : deriv (fun r ↦ v r x) 0 = spatialAntideriv u₁ x := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod
      (isCompact_uIcc (a := -M) (b := x))).exists_bound_of_continuousOn hut_cont.continuousOn
    have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
      (Eventually.of_forall fun r ↦
        (hu_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hu_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-M) x)
      (hut_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y hy r hr ↦
        (hB (r, y) ⟨Ioo_subset_Icc_self hr, uIoc_subset_uIcc hy⟩).trans (le_max_left B 0))
      (intervalIntegrable_const (μ := volume) (a := -M) (b := x) (c := max B 0))
      (ae_of_all _ fun y _ r _ ↦ by
        have hd1 := hasDerivAt_time_of_c2 hcl.1 r y
        have hd2 : HasDerivAt (fun s ↦ u s y) (deriv (fun s ↦ u s y) r) r := by
          rw [hd1.deriv]; exact hd1
        exact hd2)).2
    have hd' := hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem
        (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one) fun r hr ↦ by
        have hcomp : HasCompactSupport (u r) :=
          HasCompactSupport.of_support_subset_isCompact isCompact_Icc
            (hsupp r (Ioo_subset_Icc_self hr))
        have hint : Integrable (u r) volume :=
          (contDiff_waveSol_space ha.1 ha.2.1 hu₀ hu₁ r).continuous.integrable_of_hasCompactSupport
            hcomp
        exact spatialAntideriv_eq_intervalIntegral hint (hsupp r (Ioo_subset_Icc_self hr))
          (a := -M) (by linarith))
    dsimp only [v, antiderivWave_def]
    rw [hd'.deriv,
      intervalIntegral.integral_congr (g := u₁) fun y _ ↦ hcl.2.2.2 y,
      ← spatialAntideriv_eq_intervalIntegral hu₁.integrable hs₁ (a := -M) (by linarith)]
  have hvx0 : deriv (v 0) = u₀ := funext fun x ↦
    (deriv_antiderivWave_space ha hu₀ hu₁ le_rfl x).2.1.trans (hcl.2.2.1 x)
  rw [totalEnergy_def, initialEnergyConst_sq]
  have hfn_vt : (fun x ↦ deriv (fun r ↦ v r x) 0) = spatialAntideriv u₁ := funext hvt0
  rw [hfn_vt, hvx0]

private lemma l2NormSq_waveSol_le_totalEnergy {a : ℝ → ℝ} (ha : WaveSpeedA1 a)
    {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁) {t : ℝ} (ht : 0 ≤ t) :
    l2NormSq (waveSol a u₀ u₁ t) ≤
      2 * a t ^ (-2 : ℤ) * totalEnergy a (antiderivWave (waveSol a u₀ u₁)) t := by
  let u := waveSol a u₀ u₁
  let v := antiderivWave u
  have hvx : deriv (v t) = u t := funext fun x ↦
    (deriv_antiderivWave_space ha hu₀ hu₁ ht x).2.1
  have hE : totalEnergy a v t =
      2⁻¹ * (l2NormSq (fun x ↦ deriv (fun r ↦ v r x) t) + a t ^ 2 * l2NormSq (u t)) := by
    rw [totalEnergy_def, hvx]
  have hnn : 0 ≤ l2NormSq (fun x ↦ deriv (fun r ↦ v r x) t) := l2NormSq_nonneg _
  have ha_pos : 0 < a t := ha.2.1 t ht
  have ha2_pos : 0 < a t ^ 2 := sq_pos_of_pos ha_pos
  have h1 : a t ^ 2 * l2NormSq (u t) ≤ 2 * totalEnergy a v t := by linarith [hE]
  calc l2NormSq (u t) = (a t ^ 2)⁻¹ * (a t ^ 2 * l2NormSq (u t)) :=
        (inv_mul_cancel_left₀ ha2_pos.ne' _).symm
    _ = a t ^ (-2 : ℤ) * (a t ^ 2 * l2NormSq (u t)) := by rfl
    _ ≤ a t ^ (-2 : ℤ) * (2 * totalEnergy a v t) :=
        mul_le_mul_of_nonneg_left h1 (zpow_nonneg ha_pos.le _)
    _ = 2 * a t ^ (-2 : ℤ) * totalEnergy a v t := by ring

end AntiderivativeMethod

/-! ### 2. Main Global `L²` Boundedness Theorems and Sharpness Witnesses -/

/-- **Theorem 1.1**: Under **(A.1)**, **(A.2)** (`a'(t) ≥ 0`), `u₀, u₁ ∈ C₀^∞(ℝ)`,
and `v₁ ∈ L²(ℝ)`, the solution `u(t, x)` satisfies `‖u(t, ·)‖² ≤ I₀² a(0)⁻²` for all `t ≥ 0`. -/
theorem theorem_1_1 {a : ℝ → ℝ} (ha : WaveSpeedA1 a) (ha2 : WaveSpeedA2 a)
    {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁)
    (hv₁ : MemLp (spatialAntideriv u₁) 2 volume) {t : ℝ} (ht : 0 ≤ t) :
    l2NormSq (waveSol a u₀ u₁ t) ≤ initialEnergyConst a u₀ u₁ ^ 2 * a 0 ^ (-2 : ℤ) := by
  let u := waveSol a u₀ u₁
  let v := antiderivWave u
  have heq0 : totalEnergy a v 0 = 2⁻¹ * initialEnergyConst a u₀ u₁ ^ 2 :=
    totalEnergy_antiderivWave_zero ha hu₀ hu₁
  have h_energy_ratio :
      totalEnergy a v t * a t ^ (-2 : ℤ) ≤ totalEnergy a v 0 * a 0 ^ (-2 : ℤ) := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact le_rfl
    · obtain ⟨_, hE_deriv, hE_cont⟩ := antiderivWave_time_and_energy_on_Icc ha hu₀ hu₁ hv₁ ht_pos
      let φ : ℝ → ℝ := fun s ↦ totalEnergy a v s * a s ^ (-2 : ℤ)
      let φ' : ℝ → ℝ := fun s ↦
        (a s * derivWithin a (Ici 0) s * l2NormSq (u s) -
          2 * (derivWithin a (Ici 0) s / a s) * totalEnergy a v s) * a s ^ (-2 : ℤ)
      have hφ_cont : ContinuousOn φ (Icc 0 t) :=
        hE_cont.mul ((ha.1.continuousOn.mono Icc_subset_Ici_self).zpow₀ (-2 : ℤ)
          fun s hs ↦ Or.inl (ha.2.1 s hs.1).ne')
      have hφ_deriv (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt φ (φ' s) s := by
        have ha_d : HasDerivAt a (derivWithin a (Ici 0) s) s := by
          let aT := TimeVarWave.extendPosWaveSpeed a
          have haT := TimeVarWave.contDiff_extendPosWaveSpeed ha.1 ha.2.1
          have hev : a =ᶠ[𝓝 s] aT := Filter.eventually_of_mem (Ioi_mem_nhds hs.1) fun r hr ↦
            (TimeVarWave.extendPosWaveSpeed_of_nonneg a (le_of_lt hr)).symm
          have ha_aT : HasDerivAt a (deriv aT s) s :=
            ((haT.differentiable one_ne_zero s).hasDerivAt).congr_of_eventuallyEq hev
          have hd_eq : derivWithin a (Ici 0) s = deriv aT s :=
            ha_aT.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s hs.1.le)
          rwa [hd_eq]
        have ha_ne : a s ≠ 0 := (ha.2.1 s hs.1.le).ne'
        have ha_inv_d : HasDerivAt (fun r ↦ a r ^ (-2 : ℤ))
            ((-2 : ℝ) * a s ^ (-3 : ℤ) * derivWithin a (Ici 0) s) s := by
          have h1 := (ha_d.pow 2).inv (sq_pos_of_pos (ha.2.1 s hs.1.le)).ne'
          have heq : (fun r ↦ (a r ^ 2)⁻¹) = (fun r ↦ a r ^ (-2 : ℤ)) := rfl
          rw [← heq]
          refine h1.congr_deriv ?_
          have hz3 : a s ^ (-3 : ℤ) = (a s ^ 3)⁻¹ := rfl
          rw [hz3]
          simp only [Pi.pow_apply, Nat.add_one_sub_one, pow_one]
          field_simp; ring
        have hmul := (hE_deriv s hs).mul ha_inv_d
        refine hmul.congr_deriv ?_
        dsimp only [φ']
        have hz3 : a s ^ (-3 : ℤ) = a s ^ (-2 : ℤ) * (a s)⁻¹ := by
          rw [show (-3 : ℤ) = -2 + -1 by norm_num, zpow_add₀ ha_ne, zpow_neg_one]
        rw [hz3]; field_simp; ring
      have hφ_nonpos (s : ℝ) (hs : s ∈ Ioo 0 t) : φ' s ≤ 0 * φ s := by
        rw [zero_mul]
        have ha_pos : 0 < a s := ha.2.1 s hs.1.le
        have had_nn : 0 ≤ derivWithin a (Ici 0) s := ha2 s hs.1.le
        have hvx : deriv (v s) = u s := funext fun x ↦
          (deriv_antiderivWave_space ha hu₀ hu₁ hs.1.le x).2.1
        have hE_ge : 2⁻¹ * a s ^ 2 * l2NormSq (u s) ≤ totalEnergy a v s := by
          rw [totalEnergy_def, hvx]
          linarith [l2NormSq_nonneg (fun x ↦ deriv (fun r ↦ v r x) s)]
        have hnum : a s * derivWithin a (Ici 0) s * l2NormSq (u s) ≤
            2 * (derivWithin a (Ici 0) s / a s) * totalEnergy a v s := by
          calc a s * derivWithin a (Ici 0) s * l2NormSq (u s)
              = 2 * (derivWithin a (Ici 0) s / a s) * (2⁻¹ * a s ^ 2 * l2NormSq (u s)) := by
                  field_simp
            _ ≤ 2 * (derivWithin a (Ici 0) s / a s) * totalEnergy a v s :=
                  mul_le_mul_of_nonneg_left hE_ge (by positivity)
        dsimp only [φ']
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hnum) (zpow_nonneg ha_pos.le _)
      have hgr := gronwall_of_hasDerivAt_le hφ_cont hφ_deriv hφ_nonpos ⟨ht_pos.le, le_rfl⟩
      simpa [φ] using hgr
  calc l2NormSq (u t) ≤ 2 * (totalEnergy a v t * a t ^ (-2 : ℤ)) := by
        linarith [l2NormSq_waveSol_le_totalEnergy ha hu₀ hu₁ ht]
    _ ≤ 2 * (totalEnergy a v 0 * a 0 ^ (-2 : ℤ)) := by linarith [h_energy_ratio]
    _ = initialEnergyConst a u₀ u₁ ^ 2 * a 0 ^ (-2 : ℤ) := by rw [heq0]; ring

/-- **Corollary 1.1 (sharp scale-consistent bound)**: Under **(A.1)**, **(A.3)**
(`a'(t) ≤ 0` and `A₀ := inf_{t ≥ 0} a(t) > 0`), `u₀, u₁ ∈ C₀^∞(ℝ)`, and `v₁ ∈ L²(ℝ)`, the
solution satisfies `‖u(t, ·)‖² ≤ I₀² a(t)⁻² ≤ I₀² A₀⁻²` for all `t ≥ 0`. -/
theorem corollary_1_1_repaired {a : ℝ → ℝ} (ha : WaveSpeedA1 a) (ha3 : WaveSpeedA3 a)
    {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁)
    (hv₁ : MemLp (spatialAntideriv u₁) 2 volume) {t : ℝ} (ht : 0 ≤ t) :
    l2NormSq (waveSol a u₀ u₁ t) ≤ initialEnergyConst a u₀ u₁ ^ 2 * waveSpeedInf a ^ (-2 : ℤ) := by
  let u := waveSol a u₀ u₁
  let v := antiderivWave u
  have hE_le : totalEnergy a v t ≤ totalEnergy a v 0 := by
    rw [totalEnergy_antiderivWave_eq ha hu₀ hu₁ hv₁ ht]
    have hneg : 0 ≤ ∫ s in (0 : ℝ)..t, -(a s * derivWithin a (Ici 0) s * l2NormSq (u s)) :=
      intervalIntegral.integral_nonneg ht fun s hs ↦ neg_nonneg.mpr
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (ha.2.1 s hs.1).le (ha3.1 s hs.1))
          (l2NormSq_nonneg _))
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  have hA0_pos : 0 < waveSpeedInf a := ha3.2
  have hA0_le : waveSpeedInf a ≤ a t := waveSpeedInf_le ha.2.1 ht
  have ha_inv : a t ^ (-2 : ℤ) ≤ waveSpeedInf a ^ (-2 : ℤ) :=
    inv_anti₀ (sq_pos_of_pos hA0_pos) (sq_le_sq' (by linarith) hA0_le)
  have heq0 : totalEnergy a v 0 = 2⁻¹ * initialEnergyConst a u₀ u₁ ^ 2 :=
    totalEnergy_antiderivWave_zero ha hu₀ hu₁
  calc l2NormSq (u t) ≤ 2 * a t ^ (-2 : ℤ) * totalEnergy a v t :=
        l2NormSq_waveSol_le_totalEnergy ha hu₀ hu₁ ht
    _ ≤ 2 * waveSpeedInf a ^ (-2 : ℤ) * totalEnergy a v 0 := by
        have h1 : a t ^ (-2 : ℤ) * totalEnergy a v t ≤
            waveSpeedInf a ^ (-2 : ℤ) * totalEnergy a v 0 :=
          mul_le_mul ha_inv hE_le (totalEnergy_nonneg a v t) (zpow_nonneg hA0_pos.le _)
        linarith
    _ = initialEnergyConst a u₀ u₁ ^ 2 * waveSpeedInf a ^ (-2 : ℤ) := by rw [heq0]; ring

/-- Specialization of `corollary_1_1_repaired` to `A₀ = waveSpeedInf a = 1`, recovering the
paper's unscaled inequality `‖u(t, ·)‖² ≤ I₀²`. -/
theorem corollary_1_1_unit_inf {a : ℝ → ℝ} (ha : WaveSpeedA1 a) (ha3 : WaveSpeedA3 a)
    (hA0 : waveSpeedInf a = 1) {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀)
    (hu₁ : IsTestFunction u₁) (hv₁ : MemLp (spatialAntideriv u₁) 2 volume) {t : ℝ} (ht : 0 ≤ t) :
    l2NormSq (waveSol a u₀ u₁ t) ≤ initialEnergyConst a u₀ u₁ ^ 2 := by
  have h := corollary_1_1_repaired ha ha3 hu₀ hu₁ hv₁ ht
  rwa [hA0, one_zpow, mul_one] at h

/-- **Counterexample to literal unscaled Corollary 1.1 when `0 < A₀ < 1`**:
for `a(t) ≡ 1/2`, `u₁ ≡ 0`, and a nonzero smooth compactly supported bump `u₀ ∈ C₀^∞(ℝ)`,
all hypotheses of Corollary 1.1 hold with `A₀ = 1/2`, yet
`‖u(0, ·)‖² = ‖u₀‖² > (1/4) ‖u₀‖² = I₀²`. -/
theorem corollary_1_1_unrepaired_false :
    ∃ (a u₀ u₁ : ℝ → ℝ) (t : ℝ),
      WaveSpeedA1 a ∧ WaveSpeedA3 a ∧ IsTestFunction u₀ ∧ IsTestFunction u₁ ∧
      MemLp (spatialAntideriv u₁) 2 volume ∧ 0 ≤ t ∧
      initialEnergyConst a u₀ u₁ ^ 2 < l2NormSq (waveSol a u₀ u₁ t) := by
  let a : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let φ : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let u₀ : ℝ → ℝ := φ
  let u₁ : ℝ → ℝ := fun _ ↦ (0 : ℝ)
  have ha1 : WaveSpeedA1 a := by
    refine ⟨contDiffOn_const, fun _ _ ↦ by norm_num, ⟨1 / 2, ?_⟩⟩
    rintro _ ⟨s, _, rfl⟩; exact le_rfl
  have hinf : waveSpeedInf a = 1 / 2 := by
    rw [waveSpeedInf_def]
    refine le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨s, _, rfl⟩; norm_num⟩ ⟨0, le_rfl, rfl⟩)
      (le_csInf ⟨1 / 2, ⟨0, le_rfl, rfl⟩⟩ ?_)
    rintro _ ⟨s, _, rfl⟩; exact le_rfl
  have ha3 : WaveSpeedA3 a := by
    refine ⟨fun t ht ↦ ?_, by rw [hinf]; norm_num⟩
    rw [(hasDerivWithinAt_const t (Ici 0) (1 / 2 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have hu₀_test : IsTestFunction u₀ := ⟨φ.contDiff, φ.hasCompactSupport⟩
  have hu₁_test : IsTestFunction u₁ := ⟨contDiff_const, HasCompactSupport.zero⟩
  have hv₁_zero : spatialAntideriv u₁ = fun _ ↦ (0 : ℝ) := by
    ext x; simp [spatialAntideriv_def, u₁]
  have hv₁_lp : MemLp (spatialAntideriv u₁) 2 volume := by
    rw [hv₁_zero]; exact MemLp.zero
  have hu₀_pos : 0 < l2NormSq u₀ := by
    rw [l2NormSq_def]
    have hcont : Continuous (fun x : ℝ ↦ u₀ x ^ 2) := φ.continuous.pow 2
    have hnonneg : ∀ x : ℝ, 0 ≤ u₀ x ^ 2 := fun x ↦ sq_nonneg _
    by_contra hle
    have heq0 : ∫ x : ℝ, u₀ x ^ 2 = 0 := le_antisymm (not_lt.mp hle) (integral_nonneg hnonneg)
    have hint_sq : Integrable (fun x : ℝ ↦ u₀ x ^ 2) volume :=
      hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.comp_left (f := u₀) (g := fun y : ℝ ↦ y ^ 2)
          φ.hasCompactSupport (by norm_num))
    have hae := (integral_eq_zero_iff_of_nonneg hnonneg hint_sq).mp heq0
    have h0 : u₀ 0 ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < u₀ 0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : ℝ)))
        (u₀ 0 ^ 2 / 2) (half_pos hpos)
      have hsub : Ioo (-δ) δ ⊆ {x : ℝ | u₀ x ^ 2 ≠ 0} := by
        intro x hx
        have hd := hδ (x := x) (by simpa [Real.dist_eq] using abs_lt.mpr hx)
        rw [Real.dist_eq, abs_sub_lt_iff] at hd
        intro h0'; rw [h0'] at hd; linarith
      have hpos_m : 0 < volume (Ioo (-δ) δ) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      exact hpos_m.ne' (le_antisymm ((measure_mono hsub).trans (ae_iff.mp hae).le) bot_le)
    have h1 : u₀ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    rw [h1] at h0; norm_num at h0
  refine ⟨a, u₀, u₁, 0, ha1, ha3, hu₀_test, hu₁_test, hv₁_lp, le_rfl, ?_⟩
  have hsol0 : waveSol a u₀ u₁ 0 = u₀ :=
    funext (isClassicalWaveSolution_waveSol ha1.1 ha1.2.1 hu₀_test hu₁_test).2.2.1
  rw [hsol0, initialEnergyConst_sq, hv₁_zero]
  have hl0 : l2NormSq (fun _ : ℝ ↦ (0 : ℝ)) = 0 := by simp [l2NormSq_def]
  rw [hl0]
  dsimp only [a]
  linarith [hu₀_pos]

/-- **Corollary 1.2**: Under **(A.1)** and **(A.4)** (`A₀ > 0` and
`a' ∈ L¹(0, ∞)`), `u₀, u₁ ∈ C₀^∞(ℝ)`, and `v₁ ∈ L²(ℝ)`, the solution satisfies
`‖u(t, ·)‖² ≤ A₀⁻² I₀² exp((2 / A₀) ∫_0^∞ |a'(s)| ds)` for all `t ≥ 0`. -/
theorem corollary_1_2 {a : ℝ → ℝ} (ha : WaveSpeedA1 a) (ha4 : WaveSpeedA4 a)
    {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁)
    (hv₁ : MemLp (spatialAntideriv u₁) 2 volume) {t : ℝ} (ht : 0 ≤ t) :
    l2NormSq (waveSol a u₀ u₁ t) ≤
      (waveSpeedInf a ^ 2)⁻¹ * initialEnergyConst a u₀ u₁ ^ 2 *
        Real.exp ((2 / waveSpeedInf a) * ∫ s in Ioi (0 : ℝ), |derivWithin a (Ici 0) s|) := by
  let u := waveSol a u₀ u₁
  let v := antiderivWave u
  let A₀ := waveSpeedInf a
  have hA₀_pos : 0 < A₀ := ha4.1
  let K := 2 / A₀
  have hK_nn : 0 ≤ K := by positivity
  have had_cont : ContinuousOn (fun s ↦ |derivWithin a (Ici 0) s|) (Ici 0) :=
    (ha.1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).norm
  have hE_bound : totalEnergy a v t ≤
      totalEnergy a v 0 * Real.exp (K * ∫ s in (0 : ℝ)..t, |derivWithin a (Ici 0) s|) := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · obtain ⟨_, hE_deriv, hE_cont⟩ := antiderivWave_time_and_energy_on_Icc ha hu₀ hu₁ hv₁ ht_pos
      let W : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, |derivWithin a (Ici 0) r|
      have hW_deriv (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt W |derivWithin a (Ici 0) s| s :=
        intervalIntegral.integral_hasDerivAt_right
          ((had_cont.mono fun x hx ↦ (uIcc_of_le hs.1.le ▸ hx).1).intervalIntegrable)
          ((had_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs.1)
          (had_cont.continuousAt (Ici_mem_nhds hs.1))
      have hW_cont : ContinuousOn W (Icc 0 t) := by
        let haT := TimeVarWave.contDiff_extendPosWaveSpeed ha.1 ha.2.1
        have hdaT_c : Continuous
            (Function.uncurry fun _ r : ℝ ↦ |deriv (TimeVarWave.extendPosWaveSpeed a) r|) :=
          (haT.continuous_deriv le_rfl).norm.comp continuous_snd
        refine ((continuous_parametric_antideriv hdaT_c 0).comp
          ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).continuousOn.congr
            fun s hs ↦ ?_
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hs.1] at hr
        rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
        · have hev : a =ᶠ[𝓝[Ici 0] 0] TimeVarWave.extendPosWaveSpeed a :=
            Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
              (TimeVarWave.extendPosWaveSpeed_of_nonneg a hy).symm
          rw [hev.derivWithin_eq ((TimeVarWave.extendPosWaveSpeed_of_nonneg a le_rfl).symm),
            (haT.differentiable one_ne_zero 0).hasDerivAt.hasDerivWithinAt.derivWithin
              (uniqueDiffOn_Ici 0 0 le_rfl)]
        · have hev : a =ᶠ[𝓝 r] TimeVarWave.extendPosWaveSpeed a :=
            Filter.eventually_of_mem (Ioi_mem_nhds hr_pos) fun y hy ↦
              (TimeVarWave.extendPosWaveSpeed_of_nonneg a (le_of_lt hy)).symm
          have ha_aT : HasDerivAt a (deriv (TimeVarWave.extendPosWaveSpeed a) r) r :=
            ((haT.differentiable one_ne_zero r).hasDerivAt).congr_of_eventuallyEq hev
          rw [ha_aT.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr_pos.le)]
      let ψ : ℝ → ℝ := fun s ↦ totalEnergy a v s * Real.exp (-K * W s)
      let ψ' : ℝ → ℝ := fun s ↦
        (a s * derivWithin a (Ici 0) s * l2NormSq (u s) -
          K * |derivWithin a (Ici 0) s| * totalEnergy a v s) * Real.exp (-K * W s)
      have hψ_cont : ContinuousOn ψ (Icc 0 t) :=
        hE_cont.mul ((continuousOn_const.mul hW_cont).rexp)
      have hψ_deriv (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt ψ (ψ' s) s := by
        have hexp_d : HasDerivAt (fun r ↦ Real.exp (-K * W r))
            (-K * |derivWithin a (Ici 0) s| * Real.exp (-K * W s)) s := by
          convert (((hW_deriv s hs).const_mul (-K)).exp) using 1
          ring
        exact ((hE_deriv s hs).mul hexp_d).congr_deriv (by dsimp only [ψ']; ring)
      have hψ_nonpos (s : ℝ) (hs : s ∈ Ioo 0 t) : ψ' s ≤ 0 * ψ s := by
        rw [zero_mul]
        have ha_pos : 0 < a s := ha.2.1 s hs.1.le
        have hA₀_le : A₀ ≤ a s := waveSpeedInf_le ha.2.1 hs.1.le
        have hvx : deriv (v s) = u s := funext fun x ↦
          (deriv_antiderivWave_space ha hu₀ hu₁ hs.1.le x).2.1
        have hE_ge : 2⁻¹ * a s ^ 2 * l2NormSq (u s) ≤ totalEnergy a v s := by
          rw [totalEnergy_def, hvx]
          linarith [l2NormSq_nonneg (fun x ↦ deriv (fun r ↦ v r x) s)]
        have h1 : a s * derivWithin a (Ici 0) s * l2NormSq (u s) ≤
            |derivWithin a (Ici 0) s| * (a s * l2NormSq (u s)) := by
          calc a s * derivWithin a (Ici 0) s * l2NormSq (u s)
              = derivWithin a (Ici 0) s * (a s * l2NormSq (u s)) := by ring
            _ ≤ |derivWithin a (Ici 0) s| * (a s * l2NormSq (u s)) :=
                mul_le_mul_of_nonneg_right (le_abs_self _)
                  (mul_nonneg ha_pos.le (l2NormSq_nonneg _))
        have h2 : a s * l2NormSq (u s) ≤ K * totalEnergy a v s := by
          have hAa : A₀ * a s ≤ a s ^ 2 := by nlinarith
          calc a s * l2NormSq (u s)
              = (2 / A₀) * (2⁻¹ * (A₀ * a s) * l2NormSq (u s)) := by field_simp
            _ ≤ (2 / A₀) * (2⁻¹ * a s ^ 2 * l2NormSq (u s)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (by linarith) (l2NormSq_nonneg _)) hK_nn
            _ ≤ K * totalEnergy a v s := mul_le_mul_of_nonneg_left hE_ge hK_nn
        have hnum : a s * derivWithin a (Ici 0) s * l2NormSq (u s) ≤
            K * |derivWithin a (Ici 0) s| * totalEnergy a v s := by
          calc a s * derivWithin a (Ici 0) s * l2NormSq (u s)
              ≤ |derivWithin a (Ici 0) s| * (a s * l2NormSq (u s)) := h1
            _ ≤ |derivWithin a (Ici 0) s| * (K * totalEnergy a v s) :=
                mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
            _ = K * |derivWithin a (Ici 0) s| * totalEnergy a v s := by ring
        dsimp only [ψ']
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hnum) (Real.exp_pos _).le
      have hle := gronwall_of_hasDerivAt_le hψ_cont hψ_deriv hψ_nonpos ⟨ht_pos.le, le_rfl⟩
      dsimp only [ψ, W] at hle
      rw [intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one,
        zero_mul, Real.exp_zero, mul_one] at hle
      calc totalEnergy a v t
          = (totalEnergy a v t * Real.exp (-K * ∫ r in (0 : ℝ)..t, |derivWithin a (Ici 0) r|)) *
              Real.exp (K * ∫ r in (0 : ℝ)..t, |derivWithin a (Ici 0) r|) := by
            rw [mul_assoc, ← Real.exp_add,
              show -K * (∫ r in (0 : ℝ)..t, |derivWithin a (Ici 0) r|) +
                K * (∫ r in (0 : ℝ)..t, |derivWithin a (Ici 0) r|) = 0 by ring,
              Real.exp_zero, mul_one]
        _ ≤ totalEnergy a v 0 * Real.exp (K * ∫ r in (0 : ℝ)..t, |derivWithin a (Ici 0) r|) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hint_le_inf : ∫ s in (0 : ℝ)..t, |derivWithin a (Ici 0) s| ≤
      ∫ s in Ioi (0 : ℝ), |derivWithin a (Ici 0) s| := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set ha4.2.norm
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Ioc_subset_Ioi_self.eventuallySubset)
  have hexp_mono : Real.exp (K * ∫ s in (0 : ℝ)..t, |derivWithin a (Ici 0) s|) ≤
      Real.exp (K * ∫ s in Ioi (0 : ℝ), |derivWithin a (Ici 0) s|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hint_le_inf hK_nn)
  have ha_inv : a t ^ (-2 : ℤ) ≤ (A₀ ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hA₀_pos)
      (sq_le_sq' (by linarith [waveSpeedInf_le ha.2.1 ht]) (waveSpeedInf_le ha.2.1 ht))
  have heq0 : totalEnergy a v 0 = 2⁻¹ * initialEnergyConst a u₀ u₁ ^ 2 :=
    totalEnergy_antiderivWave_zero ha hu₀ hu₁
  calc l2NormSq (u t) ≤ 2 * a t ^ (-2 : ℤ) * totalEnergy a v t :=
        l2NormSq_waveSol_le_totalEnergy ha hu₀ hu₁ ht
    _ ≤ 2 * (A₀ ^ 2)⁻¹ *
          (totalEnergy a v 0 * Real.exp (K * ∫ s in Ioi (0 : ℝ), |derivWithin a (Ici 0) s|)) := by
        have h1 : totalEnergy a v t ≤
            totalEnergy a v 0 * Real.exp (K * ∫ s in Ioi (0 : ℝ), |derivWithin a (Ici 0) s|) :=
          hE_bound.trans (mul_le_mul_of_nonneg_left hexp_mono (totalEnergy_nonneg a v 0))
        have h2 : a t ^ (-2 : ℤ) * totalEnergy a v t ≤
            (A₀ ^ 2)⁻¹ * (totalEnergy a v 0 *
              Real.exp (K * ∫ s in Ioi (0 : ℝ), |derivWithin a (Ici 0) s|)) :=
          mul_le_mul ha_inv h1 (totalEnergy_nonneg a v t) (by positivity)
        linarith
    _ = (A₀ ^ 2)⁻¹ * initialEnergyConst a u₀ u₁ ^ 2 *
          Real.exp (K * ∫ s in Ioi (0 : ℝ), |derivWithin a (Ici 0) s|) := by
        rw [heq0]; ring

/-! ### 3. Constant-Speed d'Alembert Growth Witness for Nonzero Velocity Moment -/

/-- **Constant-speed `t^{1/2}` growth witness (1.4)** (Section 1, lines 117–119):
for `a(t) ≡ 1`, `u₀ ≡ 0`, and any `u₁ ∈ C₀^∞(ℝ)` supported in `[-1, 1]`, the explicit d'Alembert
solution satisfies `‖u(t, ·)‖² ≥ ((∫ u₁(x) dx)² / 2) (t - 1)` for all `t ≥ 1`. -/
theorem dalembert_unit_speed_growth_of_nonzero_moment {u₁ : ℝ → ℝ} (hu₁ : IsTestFunction u₁)
    (hsupp : support u₁ ⊆ Icc (-1) 1) {t : ℝ} (ht : 1 ≤ t) :
    ((∫ x : ℝ, u₁ x) ^ 2 / 2) * (t - 1) ≤
      l2NormSq (waveSol (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) u₁ t) := by
  let a1 : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  let u₀ : ℝ → ℝ := fun _ ↦ (0 : ℝ)
  let V : ℝ → ℝ := spatialAntideriv u₁
  let w : ℝ → ℝ → ℝ := fun s x ↦ 2⁻¹ * (V (x + s) - V (x - s))
  have hV_c : ContDiff ℝ (∞ : ℕ∞ω) V := contDiff_spatialAntideriv hu₁
  have hV_d (z : ℝ) : HasDerivAt V (u₁ z) z :=
    hasDerivAt_spatialAntideriv hu₁.1.continuous hu₁.integrable z
  have hw_c2 : ContDiff ℝ 2 (Function.uncurry w) :=
    (contDiff_const.mul ((hV_c.comp (contDiff_snd.add contDiff_fst)).sub
      (hV_c.comp (contDiff_snd.sub contDiff_fst)))).of_le (by decide : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hw_dt (s x : ℝ) : HasDerivAt (fun r ↦ w r x) (2⁻¹ * (u₁ (x + s) + u₁ (x - s))) s := by
    have h1 : HasDerivAt (fun r ↦ V (x + r)) (u₁ (x + s)) s := by
      simpa only [Function.comp_def, mul_one] using
        (hV_d (x + s)).comp s ((hasDerivAt_id s).const_add x)
    have h2 : HasDerivAt (fun r ↦ V (x - r)) (-u₁ (x - s)) s := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (hV_d (x - s)).comp s ((hasDerivAt_id s).const_sub x)
    exact ((h1.sub h2).const_mul (2⁻¹ : ℝ)).congr_deriv (by ring)
  have hw_dx (s x : ℝ) : HasDerivAt (w s) (2⁻¹ * (u₁ (x + s) - u₁ (x - s))) x := by
    have h1 : HasDerivAt (fun y ↦ V (y + s)) (u₁ (x + s)) x := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hV_d (x + s)).comp x ((hasDerivAt_id x).add_const s)
    have h2 : HasDerivAt (fun y ↦ V (y - s)) (u₁ (x - s)) x := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hV_d (x - s)).comp x ((hasDerivAt_id x).sub_const s)
    exact ((h1.sub h2).const_mul (2⁻¹ : ℝ)).congr_deriv (by ring)
  have hw_cl : IsClassicalWaveSolution a1 u₀ u₁ w := by
    refine ⟨hw_c2, fun s _ x ↦ ?_, fun x ↦ by simp [w, u₀], fun x ↦ ?_⟩
    · have hu1_d (y : ℝ) : HasDerivAt u₁ (deriv u₁ y) y :=
        (hu₁.1.differentiable (by simp) y).hasDerivAt
      have hd_t : HasDerivAt (fun r ↦ deriv (fun q ↦ w q x) r)
          (2⁻¹ * (deriv u₁ (x + s) - deriv u₁ (x - s))) s := by
        rw [funext fun r ↦ (hw_dt r x).deriv]
        have h1 : HasDerivAt (fun r ↦ u₁ (x + r)) (deriv u₁ (x + s)) s := by
          simpa only [Function.comp_def, mul_one] using
            (hu1_d (x + s)).comp s ((hasDerivAt_id s).const_add x)
        have h2 : HasDerivAt (fun r ↦ u₁ (x - r)) (-deriv u₁ (x - s)) s := by
          simpa only [Function.comp_def, mul_neg, mul_one] using
            (hu1_d (x - s)).comp s ((hasDerivAt_id s).const_sub x)
        exact ((h1.add h2).const_mul (2⁻¹ : ℝ)).congr_deriv (by ring)
      have hd_x : HasDerivAt (deriv (w s))
          (2⁻¹ * (deriv u₁ (x + s) - deriv u₁ (x - s))) x := by
        rw [funext fun y ↦ (hw_dx s y).deriv]
        have h1 : HasDerivAt (fun y ↦ u₁ (y + s)) (deriv u₁ (x + s)) x := by
          simpa only [Function.comp_def, id_eq, mul_one] using
            (hu1_d (x + s)).comp x ((hasDerivAt_id x).add_const s)
        have h2 : HasDerivAt (fun y ↦ u₁ (y - s)) (deriv u₁ (x - s)) x := by
          simpa only [Function.comp_def, id_eq, mul_one] using
            (hu1_d (x - s)).comp x ((hasDerivAt_id x).sub_const s)
        exact ((h1.sub h2).const_mul (2⁻¹ : ℝ)).congr_deriv (by ring)
      rw [hd_t.deriv, hd_x.deriv]
      dsimp only [a1]; ring
    · rw [(hw_dt 0 x).deriv, add_zero, sub_zero]; ring
  have hsol_eq : waveSol a1 u₀ u₁ t = w t := funext fun x ↦
    (eq_waveSol_of_isClassicalWaveSolution contDiffOn_const (fun _ _ ↦ zero_lt_one)
      ⟨contDiff_const, HasCompactSupport.zero⟩ hu₁ hw_cl (by linarith) x).symm
  rw [hsol_eq, l2NormSq_def]
  let M := ∫ x : ℝ, u₁ x
  have hw_eq_int (s x : ℝ) : w s x = 2⁻¹ * ∫ y in (x - s)..(x + s), u₁ y := by
    dsimp only [w, V, spatialAntideriv_def]
    rw [← intervalIntegral.integral_Iic_sub_Iic hu₁.integrable.integrableOn
      hu₁.integrable.integrableOn]
  have hw_on_core : ∀ x ∈ Ioo (-(t - 1)) (t - 1), w t x = 2⁻¹ * M := by
    intro x hx
    rw [hw_eq_int]
    dsimp only [M]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    by_contra hy0
    have hm := hsupp (mem_support.mpr hy0)
    exact hy ⟨by linarith [hx.2, hm.1], by linarith [hx.1, hm.2]⟩
  have hint_sq : Integrable (fun x : ℝ ↦ w t x ^ 2) volume := by
    have hsupp_w : support (fun x : ℝ ↦ w t x ^ 2) ⊆ Icc (-(t + 1)) (t + 1) := by
      intro x hx
      have hx' : w t x ≠ 0 := by
        intro h0; exact mem_support.mp hx (by simp [h0])
      by_contra hnot
      have hcases : x < -(t + 1) ∨ t + 1 < x := by
        by_contra h; push Not at h; exact hnot ⟨h.1, h.2⟩
      have hval : w t x = 0 := by
        rw [hw_eq_int, intervalIntegral.integral_of_le (by linarith),
          setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_, mul_zero]
        by_contra hy0
        have hm := hsupp (mem_support.mpr hy0)
        rcases hcases with hlt | hgt <;> linarith [hy.1, hy.2, hm.1, hm.2]
      exact hx' hval
    have hcomp : HasCompactSupport (fun x : ℝ ↦ w t x ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_w
    exact ((hw_c2.comp (contDiff_const.prodMk contDiff_id)).continuous.pow
      2).integrable_of_hasCompactSupport hcomp
  have hmono : ∫ x in Ioo (-(t - 1)) (t - 1), w t x ^ 2 ≤ ∫ x : ℝ, w t x ^ 2 :=
    setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hcore_val : ∫ x in Ioo (-(t - 1)) (t - 1), w t x ^ 2 = (M ^ 2 / 2) * (t - 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [hw_on_core x hx],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  change (M ^ 2 / 2) * (t - 1) ≤ ∫ x : ℝ, w t x ^ 2
  linarith [hmono, hcore_val]

end Papers.arxiv_2309_05986
