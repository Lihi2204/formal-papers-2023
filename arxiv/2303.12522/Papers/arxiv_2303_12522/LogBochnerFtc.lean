module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.LogTrajectory

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Bochner Fundamental Theorem of Calculus for `log θ_n` (`arXiv:2303.12522`)

This module establishes the Bochner fundamental theorem of calculus for `τ_n = log θ_n`:
`W1p.value (τ_n t) = W1p.value (τ_n 0) + ∫ s in 0..t, τ_{n,t}(s)` in `L²(a, b)` for all
`t ∈ [0, T]`, via Steklov finite-difference quotients and quadratic remainder control.

## Main declarations

* `Papers.«arxiv-2303.12522».log_bochner_ftc`: Bochner primitive identity for `log θ_n`.

## Source correspondence

* `main.tex`:
  * Section 4.3, proof of Lemma 4.7 (`\label{logarytmy}`): identification of `∂_t (log θ_n)`
    with `θ_{n,t} / θ_n` in `L²(0, T; L²(a, b))`.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

private lemma isFiniteMeasure_Ioo_lb (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma intervalIntegral_eq_setIntegral_Ioo_lb {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma inner_lp_eq_intervalIntegral_lb {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in a..b, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral_eq_setIntegral_Ioo_lb hab]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma tendsto_steklov_diff_endpoint_lb {τ : ℝ} (hτ : 0 < τ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 τ)) :
    Tendsto (fun h ↦ (1 / h) * ∫ s in Ioo 0 (τ - h), (g (s + h) - g s)) (𝓝[>] 0)
      (𝓝 (g τ - g 0)) := by
  have hR : Tendsto (fun h ↦ (1 / h) * ∫ s in Ioo (τ - h) τ, g s) (𝓝[>] 0) (𝓝 (g τ)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hg τ ⟨hτ.le, le_rfl⟩ (ε / 2) (half_pos hε)
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ_pos hτ)))
      self_mem_nhdsWithin] with h ⟨hh_min, (hh : 0 < h)⟩
    have hhδ : h < δ := lt_of_lt_of_le (mem_Iio.mp hh_min) (min_le_left _ _)
    have hhτ : h < τ := lt_of_lt_of_le (mem_Iio.mp hh_min) (min_le_right _ _)
    have hi_g : IntegrableOn g (Ioo (τ - h) τ) volume :=
      (hg.mono (Icc_subset_Icc (by linarith) le_rfl)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi_c : IntegrableOn (fun _ : ℝ ↦ g τ) (Ioo (τ - h) τ) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
    have hc_eq : (1 / h) * ∫ _ in Ioo (τ - h) τ, g τ = g τ := by
      rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), show τ - (τ - h) = h by ring]
      field_simp [hh.ne']
    rw [Real.dist_eq]
    conv_lhs => rw [← hc_eq, ← mul_sub, ← integral_sub hi_g hi_c]
    rw [abs_mul, abs_of_pos (by positivity)]
    have hint_le : |∫ s in Ioo (τ - h) τ, (g s - g τ)| ≤ h * (ε / 2) := by
      calc |∫ s in Ioo (τ - h) τ, (g s - g τ)|
          ≤ ∫ _ in Ioo (τ - h) τ, (ε / 2) :=
            abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
              (.of_forall fun _ ↦ abs_nonneg _)
              (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
              ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
                have hs_icc : s ∈ Icc 0 τ := ⟨by linarith [hs.1, hhτ], hs.2.le⟩
                have hdist : dist s τ < δ := by
                  rw [Real.dist_eq, abs_lt]
                  exact ⟨by linarith [hs.1, hhδ], by linarith [hs.2]⟩
                exact (hδ s hs_icc hdist).le))
        _ = h * (ε / 2) := by
            rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioo,
              ENNReal.toReal_ofReal (by linarith), show τ - (τ - h) = h by ring]
    calc (1 / h) * |∫ s in Ioo (τ - h) τ, (g s - g τ)|
        ≤ (1 / h) * (h * (ε / 2)) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ε / 2 := by field_simp [hh.ne']
      _ < ε := half_lt_self hε
  have hL : Tendsto (fun h ↦ (1 / h) * ∫ s in Ioo 0 h, g s) (𝓝[>] 0) (𝓝 (g 0)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hg 0 ⟨le_rfl, hτ.le⟩ (ε / 2) (half_pos hε)
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ_pos hτ)))
      self_mem_nhdsWithin] with h ⟨hh_min, (hh : 0 < h)⟩
    have hhδ : h < δ := lt_of_lt_of_le (mem_Iio.mp hh_min) (min_le_left _ _)
    have hhτ : h < τ := lt_of_lt_of_le (mem_Iio.mp hh_min) (min_le_right _ _)
    have hi_g : IntegrableOn g (Ioo 0 h) volume :=
      (hg.mono (Icc_subset_Icc le_rfl hhτ.le)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi_c : IntegrableOn (fun _ : ℝ ↦ g 0) (Ioo 0 h) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
    have hc_eq : (1 / h) * ∫ _ in Ioo 0 h, g 0 = g 0 := by
      rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioo,
        sub_zero, ENNReal.toReal_ofReal hh.le]
      field_simp [hh.ne']
    rw [Real.dist_eq]
    conv_lhs => rw [← hc_eq, ← mul_sub, ← integral_sub hi_g hi_c]
    rw [abs_mul, abs_of_pos (by positivity)]
    have hint_le : |∫ s in Ioo 0 h, (g s - g 0)| ≤ h * (ε / 2) := by
      calc |∫ s in Ioo 0 h, (g s - g 0)|
          ≤ ∫ _ in Ioo 0 h, (ε / 2) :=
            abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
              (.of_forall fun _ ↦ abs_nonneg _)
              (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
              ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
                have hs_icc : s ∈ Icc 0 τ := ⟨hs.1.le, hs.2.le.trans hhτ.le⟩
                have hdist : dist s 0 < δ := by
                  rw [Real.dist_eq, sub_zero, abs_lt]
                  exact ⟨by linarith [hs.1], by linarith [hs.2, hhδ]⟩
                exact (hδ s hs_icc hdist).le))
        _ = h * (ε / 2) := by
            rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioo,
              sub_zero, ENNReal.toReal_ofReal hh.le]
    calc (1 / h) * |∫ s in Ioo 0 h, (g s - g 0)|
        ≤ (1 / h) * (h * (ε / 2)) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ε / 2 := by field_simp [hh.ne']
      _ < ε := half_lt_self hε
  refine (hR.sub hL).congr' ?_
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hτ)))
    self_mem_nhdsWithin] with h ⟨(hhτ2 : h < τ / 2), (hh : 0 < h)⟩
  have hhτ : h < τ - h := by linarith
  have hshift : ∫ s in Ioo 0 (τ - h), g (s + h) = ∫ s in Ioo h τ, g s := by
    let F_sh : ℝ → ℝ := (Ioo h τ).indicator g
    have hF_eq : (fun s ↦ F_sh (s + h)) = (Ioo 0 (τ - h)).indicator (fun s ↦ g (s + h)) := by
      ext s; simp only [F_sh, Set.indicator_apply, mem_Ioo]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · exfalso; exact h1 ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · rfl
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← hF_eq, integral_add_right_eq_self F_sh h]
  have hi1 : IntegrableOn (fun s ↦ g (s + h)) (Ioo 0 (τ - h)) volume :=
    (hg.comp (by fun_prop : Continuous fun s : ℝ ↦ s + h).continuousOn
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hi2 : IntegrableOn g (Ioo 0 (τ - h)) volume :=
    (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mono_set (Ioo_subset_Ioo_right (by linarith))
  have hsplit1 : ∫ s in Ioo h τ, g s =
      (∫ s in Ioo h (τ - h), g s) + ∫ s in Ioo (τ - h) τ, g s := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc
        (hg.integrableOn_Icc.mono_set fun s hs ↦ ⟨hh.le.trans hs.1.le, hs.2.trans (by linarith)⟩)
        (hg.integrableOn_Icc.mono_set fun s hs ↦ ⟨(by linarith : 0 ≤ τ - h).trans hs.1.le, hs.2⟩),
      Ioc_union_Ioc_eq_Ioc hhτ.le (by linarith)]
  have hsplit2 : ∫ s in Ioo 0 (τ - h), g s =
      (∫ s in Ioo 0 h, g s) + ∫ s in Ioo h (τ - h), g s := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc
        (hg.integrableOn_Icc.mono_set fun s hs ↦ ⟨hs.1.le, hs.2.trans (by linarith)⟩)
        (hg.integrableOn_Icc.mono_set fun s hs ↦ ⟨hh.le.trans hs.1.le, hs.2.trans (by linarith)⟩),
      Ioc_union_Ioc_eq_Ioc hh.le hhτ.le]
  rw [integral_sub hi1 hi2, hshift, hsplit1, hsplit2]
  ring

/-- Bochner fundamental theorem of calculus for `τ_n = log θ_n` in `L²(a, b)` along any
uniformly positive `H¹`-continuous trajectory satisfying the Bochner FTC for `θ_n`. -/
theorem log_bochner_ftc {a b T θ_hat : ℝ} (hab : a < b) (hT : 0 < T) (hθ : 0 < θ_hat)
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hθn_cont : ContinuousOn θ_n (Icc 0 T))
    (hθnt_mem : MemLp θ_nt 2 (volume.restrict (Ioo 0 T)))
    (hθ_ftc : ∀ t ∈ Icc 0 T, W1p.value (θ_n t) = W1p.value θ₀ + ∫ s in (0 : ℝ)..t, θ_nt s)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x : Icc a b, θ_hat ≤ W1p.intervalRepresentativeL hab (θ_n t) x)
    (τ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hτ_cont : ContinuousOn τ_n (Icc 0 T))
    (hτ_eq : ∀ (t : ℝ) (ht : t ∈ Icc 0 T), τ_n t = logW1p hab hθ (θ_n t) (hpos t ht))
    (τ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hτnt_mem : MemLp τ_nt 2 (volume.restrict (Ioo 0 T)))
    (hτnt_eq : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      τ_nt t = divRepLp hab hθ (θ_nt t) (θ_n t) (hpos t ht))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    W1p.value (τ_n t) = W1p.value (τ_n 0) + ∫ s in (0 : ℝ)..t, τ_nt s := by
  have := isFiniteMeasure_Ioo_lb a b
  have := isFiniteMeasure_Ioo_lb 0 T
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [intervalIntegral.integral_same, add_zero]
  let B := intervalSineHilbertBasis hab
  apply B.repr.injective
  refine lp.ext (funext fun k ↦ ?_)
  rw [map_add, lp.coeFn_add, Pi.add_apply, B.repr_apply_apply, B.repr_apply_apply,
    B.repr_apply_apply]
  have hi_τnt : IntervalIntegrable τ_nt volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mpr
      ((hτnt_mem.integrable one_le_two).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hcomm := (innerSL ℝ (B k)).intervalIntegral_comp_comm hi_τnt
  simp_rw [innerSL_apply_apply] at hcomm
  rw [real_inner_comm (W1p.value (τ_n t)) (B k), real_inner_comm (W1p.value (τ_n 0)) (B k), ← hcomm]
  let q : ℝ → ℝ := fun s ↦ ⟪W1p.value (τ_n s), B k⟫_ℝ
  have hq_cont : ContinuousOn q (Icc 0 t) :=
    (((innerSLFlip ℝ (B k)).continuous.comp
      ((W1p.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
        (p := 2)).continuous)).comp_continuousOn
      (hτ_cont.mono (Icc_subset_Icc_right ht.2))).congr fun _ _ ↦
        (congrArg (fun z ↦ ⟪z, B k⟫_ℝ) (W1p.valueL_apply _)).symm
  have hlhs_tend := tendsto_steklov_diff_endpoint_lb ht_pos hq_cont
  obtain ⟨φ_k, hφ_cont, hφ_ae⟩ := continuousOn_mode_div_rep hab hθ hθn_cont hpos k
  have hφ_mem : MemLp φ_k 2 (volume.restrict (Ioo 0 T)) := memLp_two_Ioo_of_continuousOn_lt hφ_cont
  have hrhs_tend := steklov_inner_tendsto ht_pos ht.2 hφ_mem hθnt_mem
  have hrhs_eq : ∫ s in Ioo 0 t, ⟪φ_k s, θ_nt s⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪B k, τ_nt s⟫_ℝ := by
    rw [intervalIntegral_eq_setIntegral_Ioo_lb ht_pos.le]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards with s hs
    have hsT : s ∈ Icc 0 T := Ioo_subset_Icc_self ⟨hs.1, hs.2.trans_le ht.2⟩
    rw [hτnt_eq s hsT,
      inner_lp_eq_intervalIntegral_lb hab.le, inner_lp_eq_intervalIntegral_lb hab.le,
      intervalIntegral_eq_setIntegral_Ioo_lb hab.le, intervalIntegral_eq_setIntegral_Ioo_lb hab.le]
    refine integral_congr_ae ?_
    filter_upwards [hφ_ae s hsT, coeFn_divRepLp hab hθ (θ_nt s) (θ_n s) (hpos s hsT),
      coeFn_intervalSineHilbertBasis hab k] with x h1 h2 h3
    rw [h1, h2, h3]; ring
  rw [hrhs_eq] at hrhs_tend
  let M_mode : ℝ := Real.sqrt (2 / (b - a))
  have hM_nn : 0 ≤ M_mode := Real.sqrt_nonneg _
  have hmode_le : ∀ x : ℝ, |intervalSineMode a b k x| ≤ M_mode := fun x ↦ by
    rw [intervalSineMode_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  let K_sq : ℝ := ∫ r in Ioo 0 T, ‖θ_nt r‖ ^ 2
  have hK_nn : 0 ≤ K_sq := integral_nonneg fun _ ↦ sq_nonneg _
  have herr_bound : ∀ h : ℝ, 0 < h → h < t →
      |(1 / h) * (∫ s in Ioo 0 (t - h), (q (s + h) - q s)) -
        (1 / h) * (∫ s in Ioo 0 (t - h), ⟪φ_k (s + h), ∫ r in s..(s + h), θ_nt r⟫_ℝ)| ≤
      (M_mode / θ_hat ^ 2) * K_sq * h := by
    intro h hh hht
    have hadd_cont : Continuous (fun s : ℝ ↦ s + h) := by fun_prop
    have hi_q : IntegrableOn (fun s ↦ q (s + h) - q s) (Ioo 0 (t - h)) volume :=
      ((hq_cont.comp hadd_cont.continuousOn fun s hs ↦
        ⟨by linarith [hs.1], by linarith [hs.2]⟩).sub
        (hq_cont.mono (Icc_subset_Icc_right (by linarith)))).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hi_r : IntegrableOn (fun s ↦ ⟪φ_k (s + h), ∫ r in s..(s + h), θ_nt r⟫_ℝ)
        (Ioo 0 (t - h)) volume := by
      have hφ_sh : ContinuousOn (fun s ↦ φ_k (s + h)) (Icc 0 (t - h)) :=
        hφ_cont.comp hadd_cont.continuousOn fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
      have hprim := TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        (hθnt_mem.integrable one_le_two) ⟨le_rfl, hT.le⟩
      have hdiff_cont : ContinuousOn (fun s ↦ ∫ r in s..(s + h), θ_nt r) (Icc 0 (t - h)) := by
        refine ((hprim.comp hadd_cont.continuousOn fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩).sub
          (hprim.mono (Icc_subset_Icc_right (by linarith [ht.2])))).congr fun s hs ↦ ?_
        have hi1 : IntervalIntegrable θ_nt volume 0 s :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := 0) (b := s) hs.1).mpr
            ((hθnt_mem.integrable one_le_two).mono_measure
              (Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith [hs.2, ht.2])) le_rfl))
        have hi2 : IntervalIntegrable θ_nt volume s (s + h) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := s) (b := s + h) (by linarith)).mpr
            ((hθnt_mem.integrable one_le_two).mono_measure
              (Measure.restrict_mono (Ioo_subset_Ioo hs.1 (by linarith [hs.2, ht.2])) le_rfl))
        dsimp only [Function.comp_def, Pi.sub_apply]
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]
      exact (hφ_sh.inner hdiff_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi_norm : IntegrableOn (fun s ↦ (M_mode / θ_hat ^ 2) *
        ‖∫ r in s..(s + h), θ_nt r‖ ^ 2) (Ioo 0 (t - h)) volume := by
      have hprim := TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        (hθnt_mem.integrable one_le_two) ⟨le_rfl, hT.le⟩
      have hdiff_cont : ContinuousOn (fun s ↦ ∫ r in s..(s + h), θ_nt r) (Icc 0 (t - h)) := by
        refine ((hprim.comp hadd_cont.continuousOn fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩).sub
          (hprim.mono (Icc_subset_Icc_right (by linarith [ht.2])))).congr fun s hs ↦ ?_
        have hi1 : IntervalIntegrable θ_nt volume 0 s :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := 0) (b := s) hs.1).mpr
            ((hθnt_mem.integrable one_le_two).mono_measure
              (Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith [hs.2, ht.2])) le_rfl))
        have hi2 : IntervalIntegrable θ_nt volume s (s + h) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := s) (b := s + h) (by linarith)).mpr
            ((hθnt_mem.integrable one_le_two).mono_measure
              (Measure.restrict_mono (Ioo_subset_Ioo hs.1 (by linarith [hs.2, ht.2])) le_rfl))
        dsimp only [Function.comp_def, Pi.sub_apply]
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]
      exact (continuousOn_const.mul (hdiff_cont.norm.pow 2)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hpt_s : ∀ s ∈ Ioo 0 (t - h),
        |(q (s + h) - q s) - ⟪φ_k (s + h), ∫ r in s..(s + h), θ_nt r⟫_ℝ| ≤
          (M_mode / θ_hat ^ 2) * ‖∫ r in s..(s + h), θ_nt r‖ ^ 2 := by
      intro s hs
      have hs0 : s ∈ Icc 0 T := ⟨hs.1.le, by linarith [hs.2, ht.2]⟩
      have hs1 : s + h ∈ Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
      have hdiff_val : W1p.value (θ_n (s + h)) - W1p.value (θ_n s) =
          ∫ r in s..(s + h), θ_nt r := by
        rw [hθ_ftc (s + h) hs1, hθ_ftc s hs0, add_sub_add_left_eq_sub]
        have hi1 : IntervalIntegrable θ_nt volume 0 s :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := 0) (b := s) hs0.1).mpr
            ((hθnt_mem.integrable one_le_two).mono_measure
              (Measure.restrict_mono (Ioo_subset_Ioo_right hs0.2) le_rfl))
        have hi2 : IntervalIntegrable θ_nt volume s (s + h) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (a := s) (b := s + h) (by linarith)).mpr
            ((hθnt_mem.integrable one_le_two).mono_measure
              (Measure.restrict_mono (Ioo_subset_Ioo hs0.1 hs1.2) le_rfl))
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]
      rw [← hdiff_val]
      have hq_sub : q (s + h) - q s =
          ∫ x in Ioo a b, (Real.log (W1p.intervalRepresentativeL hab (θ_n (s + h))
              (projIcc a b hab.le x)) -
            Real.log (W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x))) *
            intervalSineMode a b k x := by
        dsimp only [q]
        rw [← inner_sub_left, inner_lp_eq_intervalIntegral_lb hab.le,
          intervalIntegral_eq_setIntegral_Ioo_lb hab.le]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (W1p.value (τ_n (s + h))) (W1p.value (τ_n s)),
          hτ_eq (s + h) hs1 ▸ logW1p_value hab hθ (θ_n (s + h)) (hpos (s + h) hs1),
          hτ_eq s hs0 ▸ logW1p_value hab hθ (θ_n s) (hpos s hs0),
          coeFn_intervalSineHilbertBasis hab k] with x h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4]
      have hd_int : ⟪φ_k (s + h), W1p.value (θ_n (s + h)) - W1p.value (θ_n s)⟫_ℝ =
          ∫ x in Ioo a b, ((W1p.intervalRepresentativeL hab (θ_n (s + h)) (projIcc a b hab.le x) -
              W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x)) /
            W1p.intervalRepresentativeL hab (θ_n (s + h)) (projIcc a b hab.le x)) *
            intervalSineMode a b k x := by
        rw [inner_lp_eq_intervalIntegral_lb hab.le, intervalIntegral_eq_setIntegral_Ioo_lb hab.le]
        refine integral_congr_ae ?_
        filter_upwards [hφ_ae (s + h) hs1,
          Lp.coeFn_sub (W1p.value (θ_n (s + h))) (W1p.value (θ_n s)),
          W1p.value_ae_eq_intervalRepresentativeL hab (θ_n (s + h)),
          W1p.value_ae_eq_intervalRepresentativeL hab (θ_n s)] with x h1 h2 h3 h4
        rw [h1, h2, Pi.sub_apply, h3, h4]; ring
      have hiA : Integrable (fun x ↦ (Real.log (W1p.intervalRepresentativeL hab (θ_n (s + h))
            (projIcc a b hab.le x)) -
          Real.log (W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x))) *
          intervalSineMode a b k x) (volume.restrict (Ioo a b)) := by
        have hcont_f : Continuous (fun x ↦ (Real.log (W1p.intervalRepresentativeL hab (θ_n (s + h))
              (projIcc a b hab.le x)) -
            Real.log (W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x))) *
            intervalSineMode a b k x) :=
          (((((W1p.intervalRepresentativeL hab (θ_n (s + h))).continuous.comp
              continuous_projIcc).log fun x ↦
                (hθ.trans_le (hpos (s + h) hs1 (projIcc a b hab.le x))).ne').sub
            (((W1p.intervalRepresentativeL hab (θ_n s)).continuous.comp
              continuous_projIcc).log fun x ↦
                (hθ.trans_le (hpos s hs0 (projIcc a b hab.le x))).ne')).mul
            (contDiff_intervalSineMode a b k).continuous)
        exact (memLp_two_Ioo_of_continuousOn_lt hcont_f.continuousOn).integrable one_le_two
      have hiB : Integrable (fun x ↦ ((W1p.intervalRepresentativeL hab (θ_n (s + h))
            (projIcc a b hab.le x) -
          W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x)) /
          W1p.intervalRepresentativeL hab (θ_n (s + h)) (projIcc a b hab.le x)) *
          intervalSineMode a b k x) (volume.restrict (Ioo a b)) := by
        have hcont_f : Continuous (fun x ↦ ((W1p.intervalRepresentativeL hab (θ_n (s + h))
              (projIcc a b hab.le x) -
            W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x)) /
            W1p.intervalRepresentativeL hab (θ_n (s + h)) (projIcc a b hab.le x)) *
            intervalSineMode a b k x) :=
          (((((W1p.intervalRepresentativeL hab (θ_n (s + h))).continuous.comp
              continuous_projIcc).sub ((W1p.intervalRepresentativeL hab (θ_n s)).continuous.comp
                continuous_projIcc)).div
            ((W1p.intervalRepresentativeL hab (θ_n (s + h))).continuous.comp continuous_projIcc)
            fun x ↦ (hθ.trans_le (hpos (s + h) hs1 (projIcc a b hab.le x))).ne').mul
            (contDiff_intervalSineMode a b k).continuous)
        exact (memLp_two_Ioo_of_continuousOn_lt hcont_f.continuousOn).integrable one_le_two
      have hsub_int : (q (s + h) - q s) -
          ⟪φ_k (s + h), W1p.value (θ_n (s + h)) - W1p.value (θ_n s)⟫_ℝ =
          ∫ x in Ioo a b, ((Real.log (W1p.intervalRepresentativeL hab (θ_n (s + h))
              (projIcc a b hab.le x)) -
            Real.log (W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x))) -
            (W1p.intervalRepresentativeL hab (θ_n (s + h)) (projIcc a b hab.le x) -
              W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x)) /
            W1p.intervalRepresentativeL hab (θ_n (s + h)) (projIcc a b hab.le x)) *
            intervalSineMode a b k x := by
        rw [hq_sub, hd_int, ← integral_sub hiA hiB]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
      have hsq_norm : ‖W1p.value (θ_n (s + h)) - W1p.value (θ_n s)‖ ^ 2 =
          ∫ x in Ioo a b, (W1p.intervalRepresentativeL hab (θ_n (s + h)) (projIcc a b hab.le x) -
            W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x)) ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (W1p.value (θ_n (s + h))) (W1p.value (θ_n s)),
          W1p.value_ae_eq_intervalRepresentativeL hab (θ_n (s + h)),
          W1p.value_ae_eq_intervalRepresentativeL hab (θ_n s)] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs, sq_abs]
      have hi_bd : Integrable (fun x ↦ (M_mode / θ_hat ^ 2) *
          (W1p.intervalRepresentativeL hab (θ_n (s + h)) (projIcc a b hab.le x) -
            W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x)) ^ 2)
          (volume.restrict (Ioo a b)) :=
        (memLp_two_Ioo_of_continuousOn_lt ((continuous_const.mul
          ((((W1p.intervalRepresentativeL hab (θ_n (s + h))).continuous.comp
              continuous_projIcc).sub ((W1p.intervalRepresentativeL hab (θ_n s)).continuous.comp
                continuous_projIcc)).pow 2)).continuousOn)).integrable one_le_two
      rw [hsub_int]
      calc |∫ x in Ioo a b, ((Real.log (W1p.intervalRepresentativeL hab (θ_n (s + h))
                (projIcc a b hab.le x)) -
              Real.log (W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x))) -
              (W1p.intervalRepresentativeL hab (θ_n (s + h)) (projIcc a b hab.le x) -
                W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x)) /
              W1p.intervalRepresentativeL hab (θ_n (s + h)) (projIcc a b hab.le x)) *
              intervalSineMode a b k x|
          ≤ ∫ x in Ioo a b, |((Real.log (W1p.intervalRepresentativeL hab (θ_n (s + h))
                (projIcc a b hab.le x)) -
              Real.log (W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x))) -
              (W1p.intervalRepresentativeL hab (θ_n (s + h)) (projIcc a b hab.le x) -
                W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x)) /
              W1p.intervalRepresentativeL hab (θ_n (s + h)) (projIcc a b hab.le x)) *
              intervalSineMode a b k x| := abs_integral_le_integral_abs
        _ ≤ ∫ x in Ioo a b, (M_mode / θ_hat ^ 2) *
              (W1p.intervalRepresentativeL hab (θ_n (s + h)) (projIcc a b hab.le x) -
                W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x)) ^ 2 := by
            have hi_diff : Integrable (fun x ↦ ((Real.log (W1p.intervalRepresentativeL hab
                  (θ_n (s + h)) (projIcc a b hab.le x)) -
                Real.log (W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x))) -
                (W1p.intervalRepresentativeL hab (θ_n (s + h)) (projIcc a b hab.le x) -
                  W1p.intervalRepresentativeL hab (θ_n s) (projIcc a b hab.le x)) /
                W1p.intervalRepresentativeL hab (θ_n (s + h)) (projIcc a b hab.le x)) *
                intervalSineMode a b k x) (volume.restrict (Ioo a b)) :=
              (hiA.sub hiB).congr (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
            refine integral_mono_ae hi_diff.abs hi_bd (.of_forall fun x ↦ ?_)
            have hbd := log_sub_log_sub_div_bounds_lt hθ (hpos s hs0 (projIcc a b hab.le x))
              (hpos (s + h) hs1 (projIcc a b hab.le x))
            dsimp only
            rw [abs_mul, abs_of_nonneg hbd.1]
            exact (mul_le_mul hbd.2 (hmode_le x) (abs_nonneg _) (by positivity)).trans_eq
              (by ring)
        _ = (M_mode / θ_hat ^ 2) * ‖W1p.value (θ_n (s + h)) - W1p.value (θ_n s)‖ ^ 2 := by
            rw [MeasureTheory.integral_const_mul, hsq_norm]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity), ← integral_sub hi_q hi_r]
    calc (1 / h) * |∫ s in Ioo 0 (t - h), ((q (s + h) - q s) -
            ⟪φ_k (s + h), ∫ r in s..(s + h), θ_nt r⟫_ℝ)|
        ≤ (1 / h) * ∫ s in Ioo 0 (t - h),
            |(q (s + h) - q s) - ⟪φ_k (s + h), ∫ r in s..(s + h), θ_nt r⟫_ℝ| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
      _ ≤ (1 / h) * ∫ s in Ioo 0 (t - h), (M_mode / θ_hat ^ 2) *
            ‖∫ r in s..(s + h), θ_nt r‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (integral_mono_ae (hi_q.sub hi_r).abs hi_norm
              ((ae_restrict_mem measurableSet_Ioo).mono hpt_s)) (by positivity)
      _ = (M_mode / θ_hat ^ 2) * h *
            ∫ s in Ioo 0 (t - h), ‖(1 / h) • ∫ r in s..(s + h), θ_nt r‖ ^ 2 := by
          rw [MeasureTheory.integral_const_mul]
          have hrew : (∫ s in Ioo 0 (t - h), ‖(1 / h) • ∫ r in s..(s + h), θ_nt r‖ ^ 2) =
              (1 / h) ^ 2 * ∫ s in Ioo 0 (t - h), ‖∫ r in s..(s + h), θ_nt r‖ ^ 2 := by
            rw [← MeasureTheory.integral_const_mul]
            refine integral_congr_ae (.of_forall fun s ↦ ?_)
            dsimp only
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
          rw [hrew]; field_simp
      _ ≤ (M_mode / θ_hat ^ 2) * K_sq * h := by
          have hst := steklov_l2_contraction hh hht ht.2 hθnt_mem
          have hmul := mul_le_mul_of_nonneg_left hst
            (show 0 ≤ (M_mode / θ_hat ^ 2) * h by positivity)
          exact hmul.trans_eq (by dsimp only [K_sq]; ring)
  have hdiff_zero : Tendsto (fun h ↦ (1 / h) * (∫ s in Ioo 0 (t - h), (q (s + h) - q s)) -
      (1 / h) * (∫ s in Ioo 0 (t - h), ⟪φ_k (s + h), ∫ r in s..(s + h), θ_nt r⟫_ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun h ↦ (M_mode / θ_hat ^ 2) * K_sq * h) (𝓝[>] 0) (𝓝 0) := by
      have hc := ((continuous_const_mul ((M_mode / θ_hat ^ 2) * K_sq)).continuousWithinAt
        (s := Ioi 0) (x := 0)).tendsto
      rwa [mul_zero] at hc
    refine squeeze_zero_norm' ?_ hlin
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds ht_pos))
      self_mem_nhdsWithin] with h ⟨hh_lt, (hh : 0 < h)⟩
    exact herr_bound h hh hh_lt
  have hlhs_tend2 : Tendsto (fun h ↦ (1 / h) * ∫ s in Ioo 0 (t - h), (q (s + h) - q s))
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..t, ⟪B k, τ_nt s⟫_ℝ)) := by
    simpa only [zero_add, sub_add_cancel] using hdiff_zero.add hrhs_tend
  have hfin := tendsto_nhds_unique hlhs_tend hlhs_tend2
  dsimp only [q] at hfin
  linarith

end Papers.arxiv_2303_12522
