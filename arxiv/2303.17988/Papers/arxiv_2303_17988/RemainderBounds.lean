module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v1), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_17988.IsotonicRates
public import Papers.arxiv_2303_17988.VarianceAndBootstrap

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Empirical-Process Remainder Bounds for the Smoothed Least Squares Estimator

This module establishes the first two almost-sure $o(n^{-2/5})$ remainder bounds used in the
proof of Theorem 1 (`SLSE.tex` Appendix `\ref{section:appendix}`), together with the density,
test-function Lipschitz, and shrinking-window rate helpers reused across the asymptotic analysis.

## Main declarations

- `Papers.arxiv_2303_17988.tendsto_rpow_two_fifths_mul_emp_barPsi_sub_eps_ae`:
  almost-sure $o(n^{-2/5})$ bound on
  $n^{-1} \sum_i (\bar\psi_{t,h_n}(X_i) - \psi_{t,h_n}(X_i)) \varepsilon_i$.
- `Papers.arxiv_2303_17988.tendsto_rpow_two_fifths_mul_emp_psi_sub_integral_ae`:
  almost-sure $o(n^{-2/5})$ bound on
  $n^{-1} \sum_i \psi_{t,h_n}(X_i)(f_0(X_i) - \hat f_n(X_i)) -
  \int_0^1 \psi_{t,h_n}(u)(f_0(u) - \hat f_n(u)) g(u)\,\mathrm{d}u$.

## Source correspondence

From `SLSE.tex` (`arXiv:2303.17988v1`), Section
`\ref{section:appendix}`, Proof of Theorem `\ref{th:limit_SLSE}` (lines 686--738).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2303_17988

open ProbabilityTheory

section Helpers

lemma tendsto_rpow_mul_log_rpow_zero {a b : ℝ} (ha : a < 0) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ a * (Real.log n) ^ b) atTop (𝓝 0) := by
  have hpos : 0 < -a := neg_pos.mpr ha
  by_cases hb0 : b = 0
  · subst hb0
    have h0 := (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    simp [Real.rpow_zero]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    set p : ℝ := (-a) / b
    have hp : 0 < p := div_pos hpos hb_pos
    have hdiv : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ p) atTop (𝓝 0) := by
      have hdom : Tendsto (fun n : ℕ ↦ (p / 2)⁻¹ * (n : ℝ) ^ (-(p / 2))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (half_pos hp)).comp
          tendsto_natCast_atTop_atTop).const_mul (p / 2)⁻¹
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) (Real.rpow_nonneg hn_pos.le _)
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (p / 2) / (p / 2) :=
          Real.log_le_rpow_div hn_pos.le (half_pos hp)
        calc Real.log (n : ℝ) / (n : ℝ) ^ p
            ≤ ((n : ℝ) ^ (p / 2) / (p / 2)) / (n : ℝ) ^ p :=
              div_le_div_of_nonneg_right hlog_le (Real.rpow_nonneg hn_pos.le _)
          _ = (p / 2)⁻¹ * ((n : ℝ) ^ (p / 2) * ((n : ℝ) ^ p)⁻¹) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          _ = (p / 2)⁻¹ * (n : ℝ) ^ (-(p / 2)) := by
              rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
              congr 2; ring
    have hpow := (Real.continuous_rpow_const hb_pos.le).continuousAt.tendsto.comp hdiv
    rw [Real.zero_rpow hb0] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
    have hden_nn : 0 ≤ (n : ℝ) ^ p := Real.rpow_nonneg hn_pos.le _
    rw [Function.comp_apply, Real.div_rpow hlog_nn hden_nn, ← Real.rpow_mul hn_pos.le]
    have hpb : p * b = -a := div_mul_cancel₀ _ hb0
    rw [hpb, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg, mul_comm]

lemma integrable_of_subgaussian_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} {c : ℝ≥0} (hξ : HasSubgaussianMGF ξ c P) :
    Integrable (fun ω ↦ ξ ω ^ 2) P :=
  (hξ.memLp 2).integrable_sq

lemma density_bounds_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u))) :
    ∃ g_min g_max : ℝ, 0 < g_min ∧ 0 < g_max ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, g_min ≤ g u ∧ g u ≤ g_max) ∧
      (∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
        (P.map (X 0)).real (Set.Iic v) - (P.map (X 0)).real (Set.Iic u) = ∫ t in u..v, g t) ∧
      (∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
        g_min * (v - u) ≤ (P.map (X 0)).real (Set.Iic v) - (P.map (X 0)).real (Set.Iic u) ∧
          (P.map (X 0)).real (Set.Iic v) - (P.map (X 0)).real (Set.Iic u) ≤ g_max * (v - u)) ∧
      (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨u_min, hu_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg_cont
  obtain ⟨u_max, hu_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont
  set μX : Measure ℝ :=
    volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u))
  have hμX_int : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) g) volume :=
    hg_cont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hμX_real : ∀ s : Set ℝ, MeasurableSet s →
      μX.real s = ∫ t in s, Set.indicator (Set.Icc (0 : ℝ) 1) g t := fun s hs ↦ by
    rw [Measure.real, withDensity_apply _ hs, integral_eq_lintegral_of_nonneg_ae]
    · exact ae_of_all _ fun t ↦ by
        by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem ht]; exact (hg_pos t ht).le
        · rw [Set.indicator_of_notMem ht]; exact le_rfl
    · exact hμX_int.aestronglyMeasurable.restrict
  have hdiff : ∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
      (P.map (X 0)).real (Set.Iic v) - (P.map (X 0)).real (Set.Iic u) = ∫ t in u..v, g t := by
    intro u v h0 huv hv1
    rw [hX_map 0, hμX_real _ measurableSet_Iic, hμX_real _ measurableSet_Iic,
      ← Set.Iic_union_Ioc_eq_Iic huv,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hμX_int.integrableOn hμX_int.integrableOn,
      add_sub_cancel_left, intervalIntegral.integral_of_le huv]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      Set.indicator_of_mem (⟨h0.trans ht.1.le, ht.2.trans hv1⟩ : t ∈ Set.Icc (0 : ℝ) 1) g
  have hslope : ∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
      g u_min * (v - u) ≤ (P.map (X 0)).real (Set.Iic v) - (P.map (X 0)).real (Set.Iic u) ∧
        (P.map (X 0)).real (Set.Iic v) - (P.map (X 0)).real (Set.Iic u) ≤ g u_max * (v - u) := by
    intro u v h0 huv hv1
    rw [hdiff u v h0 huv hv1]
    have hg_int : IntervalIntegrable g volume u v :=
      (hg_cont.mono (by rw [Set.uIcc_of_le huv]; exact fun t ht ↦
        ⟨h0.trans ht.1, ht.2.trans hv1⟩)).intervalIntegrable
    refine ⟨?_, ?_⟩
    · calc g u_min * (v - u) = ∫ _ in u..v, g u_min := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ t in u..v, g t := intervalIntegral.integral_mono_on huv intervalIntegrable_const
              hg_int fun t ht ↦ hmin ⟨h0.trans ht.1, ht.2.trans hv1⟩
    · calc ∫ t in u..v, g t ≤ ∫ _ in u..v, g u_max :=
              intervalIntegral.integral_mono_on huv hg_int intervalIntegrable_const
                fun t ht ↦ hmax ⟨h0.trans ht.1, ht.2.trans hv1⟩
        _ = g u_max * (v - u) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hae_Icc : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    have hzero : (P.map (X i)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [hX_map i, withDensity_apply _ measurableSet_Icc.compl]
      refine setLIntegral_eq_zero measurableSet_Icc.compl fun t ht ↦ ?_
      rw [Set.indicator_of_notMem ht]; simp
    rw [ae_iff]
    simpa [Set.preimage] using (Measure.map_apply (hX_meas i) measurableSet_Icc.compl).symm.trans
      hzero
  exact ⟨g u_min, g u_max, hg_pos u_min hu_min, hg_pos u_max hu_max,
    fun u hu ↦ ⟨hmin hu, hmax hu⟩, hdiff, hslope, hae_Icc⟩

lemma psi_props_of_density {K g : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (deriv g u) u)
    {M_g' : ℝ} (hM_g' : 0 ≤ M_g') (hg_deriv_bdd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |deriv g u| ≤ M_g') :
    ∃ (B_ψ L_ψ_coef g_min : ℝ), 0 < B_ψ ∧ 0 ≤ L_ψ_coef ∧ 0 < g_min ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, g_min ≤ g u) ∧
      (∀ t h u, 0 < h → u ∈ Set.Icc (0 : ℝ) 1 →
        |scaledKernel K h (t - u) / g u| ≤ B_ψ / h) ∧
      (∀ t h, 0 < h → ∀ v₁ v₂, v₁ ∈ Set.Ioo (0 : ℝ) 1 → v₂ ∈ Set.Ioo (0 : ℝ) 1 →
        |scaledKernel K h (t - v₁) / g v₁ - scaledKernel K h (t - v₂) / g v₂| ≤
          (L_ψ_coef / h ^ 2 + L_ψ_coef / h) * |v₁ - v₂|) := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨u_min, hu_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg_cont
  set g_min : ℝ := g u_min
  have hg_min_pos : 0 < g_min := hg_pos u_min hu_min
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound
  have hM₀_nn : 0 ≤ M₀ := le_trans (abs_nonneg (K 0)) (hM₀ 0)
  obtain ⟨L_K, hL_K⟩ := hK.exists_lipschitzWith
  let B_ψ : ℝ := (M₀ + 1) / g_min
  let L_ψ_coef : ℝ := max ((L_K : ℝ) / g_min) ((M₀ + 1) * M_g' / g_min ^ 2)
  have hB_pos : 0 < B_ψ := div_pos (by linarith [abs_nonneg (K 0), hM₀ 0]) hg_min_pos
  have hL_nn : 0 ≤ L_ψ_coef := le_max_of_le_left (div_nonneg (NNReal.coe_nonneg L_K) hg_min_pos.le)
  refine ⟨B_ψ, L_ψ_coef, g_min, hB_pos, hL_nn, hg_min_pos, hmin, ?_, ?_⟩
  · intro t h u hh hu
    have hgu : g_min ≤ g u := hmin hu
    have hg_pos_u : 0 < g u := hg_min_pos.trans_le hgu
    rw [abs_div, abs_of_pos hg_pos_u, scaledKernel_apply, abs_mul, abs_inv, abs_of_pos hh]
    calc h⁻¹ * |K ((t - u) / h)| / g u
        ≤ h⁻¹ * (M₀ + 1) / g_min :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left ((hM₀ _).trans (by linarith)) (inv_nonneg.mpr hh.le))
            hg_min_pos hgu
      _ = B_ψ / h := by dsimp only [B_ψ]; ring
  · intro t h hh v₁ v₂ hv₁ hv₂
    have hg_lip : |g v₂ - g v₁| ≤ M_g' * |v₁ - v₂| := by
      wlog hv12 : v₁ ≤ v₂ generalizing v₁ v₂
      · calc |g v₂ - g v₁| = |g v₁ - g v₂| := abs_sub_comm (g v₂) (g v₁)
          _ ≤ M_g' * |v₂ - v₁| := this v₂ v₁ hv₂ hv₁ (le_of_not_ge hv12)
          _ = M_g' * |v₁ - v₂| := by rw [abs_sub_comm v₂ v₁]
      rcases eq_or_lt_of_le hv12 with rfl | hlt
      · simp
      · have hsub : Set.Icc v₁ v₂ ⊆ Set.Ioo (0 : ℝ) 1 := fun z hz ↦
          ⟨hv₁.1.trans_le hz.1, hz.2.trans_lt hv₂.2⟩
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
          (fun z hz ↦ (hg_deriv z (hsub hz)).continuousAt.continuousWithinAt)
          (fun z hz ↦ hg_deriv z (hsub (Set.Ioo_subset_Icc_self hz)))
        have heq : g v₂ - g v₁ = deriv g ξ * (v₂ - v₁) := by
          linarith [(eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope]
        rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hv12),
          show |v₁ - v₂| = v₂ - v₁ by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv12)]]
        exact mul_le_mul_of_nonneg_right (hg_deriv_bdd ξ (hsub (Set.Ioo_subset_Icc_self hξ)))
          (sub_nonneg.mpr hv12)
    have hg1 : g_min ≤ g v₁ := hmin ⟨hv₁.1.le, hv₁.2.le⟩
    have hg2 : g_min ≤ g v₂ := hmin ⟨hv₂.1.le, hv₂.2.le⟩
    have hg1_pos : 0 < g v₁ := hg_min_pos.trans_le hg1
    have hg2_pos : 0 < g v₂ := hg_min_pos.trans_le hg2
    have hK_lip : |scaledKernel K h (t - v₁) - scaledKernel K h (t - v₂)| ≤
        ((L_K : ℝ) / h ^ 2) * |v₁ - v₂| := by
      simp only [scaledKernel_apply, ← mul_sub, abs_mul, abs_inv, abs_of_pos hh]
      have hd : |K ((t - v₁) / h) - K ((t - v₂) / h)| ≤
          (L_K : ℝ) * |(t - v₁) / h - (t - v₂) / h| := by
        simpa only [Real.dist_eq] using hL_K.dist_le_mul _ _
      have harg : |(t - v₁) / h - (t - v₂) / h| = h⁻¹ * |v₁ - v₂| := by
        rw [← sub_div, show t - v₁ - (t - v₂) = -(v₁ - v₂) by ring, abs_div, abs_neg,
          abs_of_pos hh, div_eq_inv_mul]
      calc h⁻¹ * |K ((t - v₁) / h) - K ((t - v₂) / h)|
          ≤ h⁻¹ * ((L_K : ℝ) * (h⁻¹ * |v₁ - v₂|)) :=
            mul_le_mul_of_nonneg_left (harg ▸ hd) (inv_nonneg.mpr hh.le)
        _ = ((L_K : ℝ) / h ^ 2) * |v₁ - v₂| := by field_simp [hh.ne']
    have hK2_bd : |scaledKernel K h (t - v₂)| ≤ (M₀ + 1) / h := by
      rw [scaledKernel_apply, abs_mul, abs_inv, abs_of_pos hh]
      calc h⁻¹ * |K ((t - v₂) / h)|
          ≤ h⁻¹ * (M₀ + 1) :=
            mul_le_mul_of_nonneg_left ((hM₀ _).trans (by linarith)) (inv_nonneg.mpr hh.le)
        _ = (M₀ + 1) / h := by ring
    have hsplit : scaledKernel K h (t - v₁) / g v₁ - scaledKernel K h (t - v₂) / g v₂ =
        (scaledKernel K h (t - v₁) - scaledKernel K h (t - v₂)) / g v₁ +
          scaledKernel K h (t - v₂) * (g v₂ - g v₁) / (g v₁ * g v₂) := by
      field_simp [hg1_pos.ne', hg2_pos.ne']; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hg1_pos, abs_div, abs_mul, abs_mul,
      abs_of_pos hg1_pos, abs_of_pos hg2_pos]
    have h1 : |scaledKernel K h (t - v₁) - scaledKernel K h (t - v₂)| / g v₁ ≤
        (L_ψ_coef / h ^ 2) * |v₁ - v₂| := by
      calc |scaledKernel K h (t - v₁) - scaledKernel K h (t - v₂)| / g v₁
          ≤ ((L_K : ℝ) / h ^ 2 * |v₁ - v₂|) / g_min :=
            div_le_div₀ (by positivity) hK_lip hg_min_pos hg1
        _ = ((L_K : ℝ) / g_min) / h ^ 2 * |v₁ - v₂| := by ring
        _ ≤ (L_ψ_coef / h ^ 2) * |v₁ - v₂| := by
            gcongr; exact le_max_left _ _
    have h2 : |scaledKernel K h (t - v₂)| * |g v₂ - g v₁| / (g v₁ * g v₂) ≤
        (L_ψ_coef / h) * |v₁ - v₂| := by
      calc |scaledKernel K h (t - v₂)| * |g v₂ - g v₁| / (g v₁ * g v₂)
          ≤ ((M₀ + 1) / h) * (M_g' * |v₁ - v₂|) / (g_min * g_min) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hK2_bd hg_lip (abs_nonneg _) (by positivity))
              (mul_pos hg_min_pos hg_min_pos) (mul_le_mul hg1 hg2 hg_min_pos.le hg1_pos.le)
        _ = ((M₀ + 1) * M_g' / g_min ^ 2) / h * |v₁ - v₂| := by ring
        _ ≤ (L_ψ_coef / h) * |v₁ - v₂| := by
            gcongr; exact le_max_right _ _
    linarith

lemma eventually_shrinking_window_rate_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X ε : ℕ → Ω → ℝ} {f₀ g : ℝ → ℝ} {c : ℝ≥0}
    (hc : 0 < c)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_indep : iIndepFun X P) (hε_indep : iIndepFun ε P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hε_sub : ∀ i, HasSubgaussianMGF (ε i) c P)
    {t : ℝ} (_ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {a' b' L_f : ℝ} (ha'0 : 0 ≤ a') (ha't : a' < t) (htb' : t < b') (hb'1 : b' ≤ 1)
    (hLf : 0 ≤ L_f)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hf₀_lip : ∀ u ∈ Set.Icc a' b', ∀ v ∈ Set.Icc a' b', |f₀ u - f₀ v| ≤ L_f * |u - v|)
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0)) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      let an : ℝ := t - 2 * h n
      let bn : ℝ := t + 2 * h n
      an ∈ Set.Ioo a' b' ∧ bn ∈ Set.Ioo a' b' ∧
      ∀ u ∈ Set.Icc an bn,
        |isotonicStepFun (fun i : Fin n ↦ X i.val ω)
            (fun i : Fin n ↦ f₀ (X i.val ω) + ε i.val ω) u - f₀ u| ≤
          C * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) := by
  let a0 : ℝ := (a' + t) / 2
  let b0 : ℝ := (t + b') / 2
  have ha0_lt_t : a0 < t := by dsimp [a0]; linarith
  have ht_lt_b0 : t < b0 := by dsimp [b0]; linarith
  have ha'_lt_a0 : a' < a0 := by dsimp [a0]; linarith
  have hb0_lt_b' : b0 < b' := by dsimp [b0]; linarith
  obtain ⟨C, hC, hae⟩ := eventually_sup_isotonicStepFun_sub_le_ae
    ha'0 ha'_lt_a0 (ha0_lt_t.trans ht_lt_b0) hb0_lt_b' hb'1 hLf hc
    hX_meas hε_meas hX_indep hε_indep hXε_indep hg_cont hg_pos hX_map hε_sub hf₀_mono hf₀_lip
  have hmargin : 0 < min (t - a0) (b0 - t) / 2 := by
    have : a0 < t := by dsimp [a0]; linarith
    have : t < b0 := by dsimp [b0]; linarith
    positivity
  have hsmall : ∀ᶠ n : ℕ in atTop, h n < min (t - a0) (b0 - t) / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hh_zero _ hmargin, hh_pos] with n hn hpos
    simpa [Real.dist_eq, abs_of_pos hpos] using hn
  refine ⟨C, hC, ?_⟩
  filter_upwards [hae] with ω hω
  filter_upwards [hω, hsmall, hh_pos] with n hn hlt hpos
  have h1 : a0 < t - 2 * h n := by linarith [min_le_left (t - a0) (b0 - t)]
  have h2 : t + 2 * h n < b0 := by linarith [min_le_right (t - a0) (b0 - t)]
  have ha'_lt_a0 : a' < a0 := by dsimp [a0]; linarith
  have hb0_lt_b' : b0 < b' := by dsimp [b0]; linarith
  refine ⟨⟨ha'_lt_a0.trans h1, by linarith⟩, ⟨by linarith, h2.trans hb0_lt_b'⟩, fun u hu ↦ ?_⟩
  exact hn u ⟨h1.le.trans hu.1, hu.2.trans h2.le⟩

lemma scaledKernel_eq_zero_of_not_mem_window {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {t h w : ℝ} (hh : 0 < h) (hw : w ∉ Set.Icc (t - h) (t + h)) :
    scaledKernel K h (t - w) = 0 := by
  rw [scaledKernel_apply]
  have hgt : 1 < |(t - w) / h| := by
    rw [abs_div, abs_of_pos hh, one_lt_div hh]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with h1 | h2
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  rw [hK.support_subset _ hgt, mul_zero]

/-- Fubini bridge for the `K`-block prefix-sum maximal event over independent `(X, ε)`. -/
lemma measureReal_blockPrefix_bad_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n Kn mmax : ℕ} (hn : 0 < n) (hKn : 0 < Kn) (hmmax : 0 < mmax)
    {X ε : ℕ → Ω → ℝ} {cσ : ℝ≥0} (hcσ : 0 < cσ)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hε_indep : iIndepFun ε P) (hε_sub : ∀ i, HasSubgaussianMGF (ε i) cσ P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    {z : ℕ → ℝ} (hz_mono : ∀ q₁ q₂ : ℕ, q₁ ≤ q₂ → z q₁ ≤ z q₂)
    {M_blk : ℝ} (hM : 0 ≤ M_blk)
    {G : ℝ → ℝ} {a b D : ℝ} (_hab : a ≤ b)
    (hG_slope : ∀ r : Fin Kn, G (z (r.val + 1)) - G (z r.val) + 2 * D ≤ (mmax : ℝ) / (n : ℝ))
    (hza : a ≤ z 0) (hzb : z Kn ≤ b) :
    P.real {ω | (∀ u ∈ Set.Icc a b,
        |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i.val ω ≤ u)).card : ℝ) - G u| ≤ D) ∧
      ∃ r : Fin Kn, ∃ k : Fin n, z r.val < X k.val ω ∧ X k.val ω ≤ z (r.val + 1) ∧
        M_blk < |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
          z r.val < X i.val ω ∧ X i.val ω ≤ X k.val ω), ε i.val ω|} ≤
      2 * (Kn : ℝ) * ((mmax : ℝ) + 1) * Real.exp (-M_blk ^ 2 / (2 * (mmax : ℝ) * (cσ : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hGoodX_card : ∀ x : Fin n → ℝ,
      (∀ u ∈ Set.Icc a b,
        |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card : ℝ) - G u| ≤ D) →
      ∀ r : Fin Kn,
        (Finset.univ.filter (fun i : Fin n ↦ z r.val < x i ∧ x i ≤ z (r.val + 1))).card ≤ mmax := by
    intro x hKS r
    have hzr1 : z r.val ∈ Set.Icc a b :=
      ⟨hza.trans (hz_mono 0 r.val (Nat.zero_le _)),
        (hz_mono r.val Kn (by omega)).trans hzb⟩
    have hzr2 : z (r.val + 1) ∈ Set.Icc a b :=
      ⟨hza.trans (hz_mono 0 (r.val + 1) (Nat.zero_le _)),
        (hz_mono (r.val + 1) Kn (by omega)).trans hzb⟩
    have hle := card_mem_Ioc_le_of_cdf_dist hn (hz_mono r.val (r.val + 1) (Nat.le_succ _))
      (hKS _ hzr1) (hKS _ hzr2)
    have hr_mul : (n : ℝ) * (G (z (r.val + 1)) - G (z r.val) + 2 * D) ≤ (mmax : ℝ) := by
      have := mul_le_mul_of_nonneg_left (hG_slope r) hn_pos.le
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    exact_mod_cast hle.trans hr_mul
  let Xn : Ω → Fin n → ℝ := fun ω i ↦ X i.val ω
  let εn : Ω → Fin n → ℝ := fun ω i ↦ ε i.val ω
  have hXn_meas : Measurable Xn := Measurable.of_eval fun i ↦ hX_meas i.val
  have hεn_meas : Measurable εn := Measurable.of_eval fun i ↦ hε_meas i.val
  have hindep_n : IndepFun Xn εn P :=
    hXε_indep.comp (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.val)
      (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.val)
  let Bset : (Fin n → ℝ) → Fin Kn → Finset (Fin n) := fun x r ↦
    Finset.univ.filter (fun i : Fin n ↦ z r.val < x i ∧ x i ≤ z (r.val + 1))
  let BadPair : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {p | (∀ r : Fin Kn, (Bset p.1 r).card ≤ mmax) ∧
      ∃ r : Fin Kn, ∃ k : Fin n, z r.val < p.1 k ∧ p.1 k ≤ z (r.val + 1) ∧
        M_blk < |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
          z r.val < p.1 i ∧ p.1 i ≤ p.1 k), p.2 i|}
  have hBad_meas : MeasurableSet BadPair := by
    let P_set : (Fin n → ℝ) → Fin Kn → ℕ → Set (Fin n → ℝ) := fun _ _ _ ↦ Set.univ
    have hcard_meas : MeasurableSet {x : Fin n → ℝ | ∀ r : Fin Kn, (Bset x r).card ≤ mmax} := by
      rw [show {x : Fin n → ℝ | ∀ r : Fin Kn, (Bset x r).card ≤ mmax} =
        ⋂ r : Fin Kn, ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ mmax),
          {x : Fin n → ℝ | Bset x r = S} by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
              Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h r; exact ⟨Bset x r, h r, rfl⟩
            · rintro h r; obtain ⟨S, hS, rfl⟩ := h r; exact hS]
      refine MeasurableSet.iInter fun r ↦ MeasurableSet.iUnion fun S ↦
        MeasurableSet.iUnion fun _ ↦ ?_
      have heq_S : {x : Fin n → ℝ | Bset x r = S} =
          (⋂ i ∈ S, {x : Fin n → ℝ | z r.val < x i ∧ x i ≤ z (r.val + 1)}) ∩
          (⋂ i ∈ (Finset.univ \ S),
            {x : Fin n → ℝ | ¬ (z r.val < x i ∧ x i ≤ z (r.val + 1))}) := by
        ext x; simp only [Bset, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff]
        constructor
        · intro h
          refine ⟨fun i hi ↦ (h i).mpr hi, fun i hi hnot ↦ hi ((h i).mp hnot)⟩
        · rintro ⟨h1, h2⟩ i
          constructor
          · intro hi; by_contra hnot; exact h2 i hnot hi
          · exact h1 i
      rw [heq_S]
      refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
          (measurableSet_le (measurable_pi_apply i) measurable_const)).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
          ((measurableSet_lt measurable_const (measurable_pi_apply i)).inter
            (measurableSet_le (measurable_pi_apply i) measurable_const)).compl)
    have hsum_meas : MeasurableSet
        {p : (Fin n → ℝ) × (Fin n → ℝ) | ∃ r : Fin Kn, ∃ k : Fin n,
          z r.val < p.1 k ∧ p.1 k ≤ z (r.val + 1) ∧
          M_blk < |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
            z r.val < p.1 i ∧ p.1 i ≤ p.1 k), p.2 i|} := by
      have heq : {p : (Fin n → ℝ) × (Fin n → ℝ) | ∃ r : Fin Kn, ∃ k : Fin n,
          z r.val < p.1 k ∧ p.1 k ≤ z (r.val + 1) ∧
          M_blk < |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
            z r.val < p.1 i ∧ p.1 i ≤ p.1 k), p.2 i|} =
          ⋃ r : Fin Kn, ⋃ k : Fin n, ⋃ T : Finset (Fin n),
            ({p : (Fin n → ℝ) × (Fin n → ℝ) | z r.val < p.1 k ∧ p.1 k ≤ z (r.val + 1) ∧
              (∀ i ∈ T, z r.val < p.1 i ∧ p.1 i ≤ p.1 k) ∧
              (∀ i ∈ (Finset.univ \ T), ¬ (z r.val < p.1 i ∧ p.1 i ≤ p.1 k))} ∩
              {p : (Fin n → ℝ) × (Fin n → ℝ) | M_blk < |∑ i ∈ T, p.2 i|}) := by
        ext ⟨x, e⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · rintro ⟨r, k, h1, h2, hgt⟩
          let T := Finset.univ.filter (fun i : Fin n ↦ z r.val < x i ∧ x i ≤ x k)
          refine ⟨r, k, T, ⟨h1, h2, fun i hi ↦ (Finset.mem_filter.mp hi).2,
            fun i hi ↦ by
              intro hc
              exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)⟩,
            hgt⟩
        · rintro ⟨r, k, T, ⟨h1, h2, hT1, hT2⟩, hgt⟩
          have hTeq : Finset.univ.filter (fun i : Fin n ↦ z r.val < x i ∧ x i ≤ x k) = T := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hc; by_contra hi; exact hT2 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩) hc
            · exact hT1 i
          exact ⟨r, k, h1, h2, hTeq ▸ hgt⟩
      rw [heq]
      refine MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun k ↦
        MeasurableSet.iUnion fun T ↦ MeasurableSet.inter ?_ ?_
      · have h1 : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | z r.val < p.1 k} :=
          measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_fst)
        have h2 : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 k ≤ z (r.val + 1)} :=
          measurableSet_le ((measurable_pi_apply k).comp measurable_fst) measurable_const
        have h3 : MeasurableSet
            {p : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i ∈ T, z r.val < p.1 i ∧ p.1 i ≤ p.1 k} := by
          rw [show {p : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i ∈ T, z r.val < p.1 i ∧ p.1 i ≤ p.1 k} =
            ⋂ i ∈ T, {p : (Fin n → ℝ) × (Fin n → ℝ) | z r.val < p.1 i ∧ p.1 i ≤ p.1 k} by
              ext p; simp]
          exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
            (measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst)).inter
              (measurableSet_le ((measurable_pi_apply i).comp measurable_fst)
                ((measurable_pi_apply k).comp measurable_fst))
        have h4 : MeasurableSet
            {p : (Fin n → ℝ) × (Fin n → ℝ) |
              ∀ i ∈ Finset.univ \ T, ¬ (z r.val < p.1 i ∧ p.1 i ≤ p.1 k)} := by
          rw [show {p : (Fin n → ℝ) × (Fin n → ℝ) |
              ∀ i ∈ Finset.univ \ T, ¬ (z r.val < p.1 i ∧ p.1 i ≤ p.1 k)} =
            ⋂ i ∈ Finset.univ \ T,
              {p : (Fin n → ℝ) × (Fin n → ℝ) | ¬ (z r.val < p.1 i ∧ p.1 i ≤ p.1 k)} by
                ext p; simp]
          exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
            ((measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst)).inter
              (measurableSet_le ((measurable_pi_apply i).comp measurable_fst)
                ((measurable_pi_apply k).comp measurable_fst))).compl
        exact h1.inter (h2.inter (h3.inter h4))
      · refine measurableSet_lt measurable_const (continuous_abs.measurable.comp ?_)
        exact Finset.measurable_sum T fun i _ ↦ (measurable_pi_apply i).comp measurable_snd
    rw [show BadPair = (Prod.fst ⁻¹' {x : Fin n → ℝ | ∀ r : Fin Kn, (Bset x r).card ≤ mmax}) ∩
      {p : (Fin n → ℝ) × (Fin n → ℝ) | ∃ r : Fin Kn, ∃ k : Fin n,
        z r.val < p.1 k ∧ p.1 k ≤ z (r.val + 1) ∧
        M_blk < |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
          z r.val < p.1 i ∧ p.1 i ≤ p.1 k), p.2 i|} from rfl]
    exact (hcard_meas.preimage measurable_fst).inter hsum_meas
  have hsub_ev : {ω | (∀ u ∈ Set.Icc a b,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i.val ω ≤ u)).card : ℝ) - G u| ≤ D) ∧
      ∃ r : Fin Kn, ∃ k : Fin n, z r.val < X k.val ω ∧ X k.val ω ≤ z (r.val + 1) ∧
        M_blk < |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
          z r.val < X i.val ω ∧ X i.val ω ≤ X k.val ω), ε i.val ω|} ⊆
      (fun ω ↦ (Xn ω, εn ω)) ⁻¹' BadPair := by
    intro ω ⟨hKS, hbad⟩
    exact ⟨hGoodX_card (Xn ω) hKS, hbad⟩
  have : IsProbabilityMeasure (P.map Xn) :=
    (Measure.isProbabilityMeasure_map_iff hXn_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map εn) :=
    (Measure.isProbabilityMeasure_map_iff hεn_meas.aemeasurable).mpr inferInstance
  have hprod := hindep_n.map_prod_eq_prod_map_map hXn_meas.aemeasurable hεn_meas.aemeasurable
  have hslice : ∀ x : Fin n → ℝ,
      (P.map εn) (Prod.mk x ⁻¹' BadPair) ≤
        ENNReal.ofReal (2 * (Kn : ℝ) * ((mmax : ℝ) + 1) *
          Real.exp (-M_blk ^ 2 / (2 * (mmax : ℝ) * (cσ : ℝ)))) := by
    intro x
    by_cases hx_card : ∀ r : Fin Kn, (Bset x r).card ≤ mmax
    · have hsub_union : εn ⁻¹' (Prod.mk x ⁻¹' BadPair) ⊆
          ⋃ r : Fin Kn,
            {ω | ∃ k : Fin n, z r.val < x k ∧ x k ≤ z (r.val + 1) ∧
              M_blk < |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
                z r.val < x i ∧ x i ≤ x k), ε i.val ω|} := by
        intro ω ⟨_, r, k, hk1, hk2, hgt⟩
        exact Set.mem_iUnion.mpr ⟨r, k, hk1, hk2, hgt⟩
      have hbad_r : ∀ r : Fin Kn,
          P.real {ω | ∃ k : Fin n, z r.val < x k ∧ x k ≤ z (r.val + 1) ∧
            M_blk < |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
              z r.val < x i ∧ x i ≤ x k), ε i.val ω|} ≤
          2 * ((mmax : ℝ) + 1) * Real.exp (-M_blk ^ 2 / (2 * (mmax : ℝ) * (cσ : ℝ))) := by
        intro r
        let m : ℕ := (Bset x r).card
        have hm_le : m ≤ mmax := hx_card r
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · have hB_emp : Bset x r = ∅ := Finset.card_eq_zero.mp hm0
          have hemp : {ω | ∃ k : Fin n, z r.val < x k ∧ x k ≤ z (r.val + 1) ∧
              M_blk < |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
                z r.val < x i ∧ x i ≤ x k), ε i.val ω|} = ∅ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
            intro k hk1 hk2
            have hmem : k ∈ Bset x r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hk2⟩
            rw [hB_emp] at hmem; simp at hmem
          rw [hemp, measureReal_empty]; positivity
        · let eB : Fin m ≃ Bset x r := (Fintype.equivFinOfCardEq (Fintype.card_coe (Bset x r))).symm
          let idx0 : Fin m → Fin n := fun j ↦ (eB j).val
          have hidx0_inj : Function.Injective idx0 := Subtype.val_injective.comp eB.injective
          set σr := Tuple.sort (fun j : Fin m ↦ x (idx0 j))
          let idx : Fin m → Fin n := fun j ↦ idx0 (σr j)
          have hidx_inj : Function.Injective idx := hidx0_inj.comp σr.injective
          have hidx_mono : Monotone (fun j : Fin m ↦ x (idx j)) :=
            Tuple.monotone_sort (fun j : Fin m ↦ x (idx0 j))
          have hidx_mem : ∀ j : Fin m, idx j ∈ Bset x r := fun j ↦ (eB (σr j)).property
          have hBad_sub :
              {ω | ∃ k : Fin n, z r.val < x k ∧ x k ≤ z (r.val + 1) ∧
                M_blk < |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
                  z r.val < x i ∧ x i ≤ x k), ε i.val ω|} ⊆
              {ω | M_blk ≤ Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ m⟩, Finset.mem_univ _⟩
                fun q : Fin (m + 1) ↦
                  |∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < q.val),
                    ε (idx j).val ω|} := by
            intro ω ⟨k, hk1, hk2, hgt⟩
            let T : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ x (idx j) ≤ x k)
            have hsum_T : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
                z r.val < x i ∧ x i ≤ x k), ε i.val ω = ∑ j ∈ T, ε (idx j).val ω := by
              symm
              refine Finset.sum_nbij idx ?_ (fun _ _ _ _ heq ↦ hidx_inj heq) ?_ (fun _ _ ↦ rfl)
              · intro j hj
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp (hidx_mem j)).2.1, (Finset.mem_filter.mp hj).2⟩
              · intro i hi
                have hmem := (Finset.mem_filter.mp hi).2
                have hbi : i ∈ Bset x r :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1, hmem.2.trans hk2⟩
                let j : Fin m := σr.symm (eB.symm ⟨i, hbi⟩)
                have hj_eq : idx j = i := by simp [idx, idx0, j]
                exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_eq ▸ hmem.2⟩, hj_eq⟩
            have hbi_k : k ∈ Bset x r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hk2⟩
            have hkT : σr.symm (eB.symm ⟨k, hbi_k⟩) ∈ T := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hidxk : idx (σr.symm (eB.symm ⟨k, hbi_k⟩)) = k := by simp [idx, idx0]
              rw [hidxk]
            let jmax := T.max' ⟨_, hkT⟩
            let q : Fin (m + 1) := ⟨jmax.val + 1, Nat.succ_lt_succ jmax.isLt⟩
            have hT_eq : T = Finset.univ.filter (fun j : Fin m ↦ j.val < q.val) := by
              ext j; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, q]
              exact ⟨fun hj ↦ Nat.lt_succ_of_le
                  (Finset.le_max' T j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)),
                fun hj ↦ (hidx_mono (Fin.le_def.mpr (Nat.lt_succ_iff.mp hj))).trans
                  (Finset.mem_filter.mp (Finset.max'_mem T ⟨_, hkT⟩)).2⟩
            rw [hsum_T, hT_eq] at hgt
            exact hgt.le.trans (Finset.le_sup' (fun q' : Fin (m + 1) ↦
              |∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < q'.val),
                ε (idx j).val ω|) (Finset.mem_univ q))
          have hmax := measureReal_sup_abs_sum_ge_le_of_hasSubgaussianMGF hm_pos
            (hε_indep.precomp (Fin.val_injective.comp hidx_inj))
            (fun j ↦ hε_sub (idx j).val) hcσ hM
          refine ((measureReal_mono hBad_sub (measure_ne_top P _)).trans hmax).trans ?_
          have hm_le_r : (m : ℝ) ≤ (mmax : ℝ) := by exact_mod_cast hm_le
          have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
          have hmmax_pos_r : (0 : ℝ) < mmax := Nat.cast_pos.mpr hmmax
          have hcσ_pos : (0 : ℝ) < cσ := mod_cast hcσ
          have hexp_mono : Real.exp (-M_blk ^ 2 / (2 * (m : ℝ) * (cσ : ℝ))) ≤
              Real.exp (-M_blk ^ 2 / (2 * (mmax : ℝ) * (cσ : ℝ))) := by
            refine Real.exp_le_exp.mpr ?_
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (sq_nonneg M_blk) (by positivity) (by nlinarith)
          exact mul_le_mul (by linarith) hexp_mono (Real.exp_nonneg _) (by positivity)
      have hPre_le : P.real (εn ⁻¹' (Prod.mk x ⁻¹' BadPair)) ≤
          2 * (Kn : ℝ) * ((mmax : ℝ) + 1) *
            Real.exp (-M_blk ^ 2 / (2 * (mmax : ℝ) * (cσ : ℝ))) := by
        calc P.real (εn ⁻¹' (Prod.mk x ⁻¹' BadPair))
            ≤ ∑ r : Fin Kn, P.real {ω | ∃ k : Fin n, z r.val < x k ∧ x k ≤ z (r.val + 1) ∧
                M_blk < |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
                  z r.val < x i ∧ x i ≤ x k), ε i.val ω|} :=
              (measureReal_mono hsub_union (measure_ne_top P _)).trans
                (measureReal_iUnion_fintype_le _)
          _ ≤ ∑ _r : Fin Kn,
                (2 * ((mmax : ℝ) + 1) * Real.exp (-M_blk ^ 2 / (2 * (mmax : ℝ) * (cσ : ℝ)))) :=
              Finset.sum_le_sum fun r _ ↦ hbad_r r
          _ = 2 * (Kn : ℝ) * ((mmax : ℝ) + 1) *
                Real.exp (-M_blk ^ 2 / (2 * (mmax : ℝ) * (cσ : ℝ))) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      rw [Measure.map_apply hεn_meas (hBad_meas.preimage measurable_prodMk_left),
        ← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal hPre_le
    · have hemp : Prod.mk x ⁻¹' BadPair = ∅ := by
        ext e; simp only [Set.mem_preimage, BadPair, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]; exact fun h ↦ absurd h hx_card
      rw [hemp, measure_empty]; exact bot_le
  have hmeas_le : P ((fun ω ↦ (Xn ω, εn ω)) ⁻¹' BadPair) ≤
      ENNReal.ofReal (2 * (Kn : ℝ) * ((mmax : ℝ) + 1) *
        Real.exp (-M_blk ^ 2 / (2 * (mmax : ℝ) * (cσ : ℝ)))) := by
    rw [← Measure.map_apply (hXn_meas.prodMk hεn_meas) hBad_meas,
      hprod, Measure.prod_apply hBad_meas]
    calc ∫⁻ x, (P.map εn) (Prod.mk x ⁻¹' BadPair) ∂(P.map Xn)
        ≤ ∫⁻ _x, ENNReal.ofReal (2 * (Kn : ℝ) * ((mmax : ℝ) + 1) *
              Real.exp (-M_blk ^ 2 / (2 * (mmax : ℝ) * (cσ : ℝ)))) ∂(P.map Xn) :=
            lintegral_mono hslice
      _ = ENNReal.ofReal (2 * (Kn : ℝ) * ((mmax : ℝ) + 1) *
            Real.exp (-M_blk ^ 2 / (2 * (mmax : ℝ) * (cσ : ℝ)))) := by
          rw [lintegral_const, measure_univ, mul_one]
  exact (measureReal_mono hsub_ev (measure_ne_top P _)).trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans
      (ENNReal.toReal_ofReal (by positivity)).le)

private lemma remainder1_rate_tendsto_zero {c L_ψ_coef C_est m_slope cσ g_max : ℝ}
    (hc : 0 < c) (hL_nn : 0 ≤ L_ψ_coef) (hC_est : 0 ≤ C_est)
    (hm_slope : 0 < m_slope) (hcσ_pos : 0 < cσ) (hg_max : 0 < g_max)
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_bounds : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n ∧
      h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ)⁻¹ * (L_ψ_coef / (h n) ^ 2 + L_ψ_coef / h n) *
        (8 * h n + 3 * (Nat.ceil ((n : ℝ) ^ (2 / 15 : ℝ)) : ℝ) *
          ((C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) / m_slope)) *
        √(8 * cσ * (Nat.ceil (4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ)) : ℝ) * Real.log n)))
      atTop (𝓝 0) := by
  let Kn : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (2 / 15 : ℝ))
  let Mmax : ℕ → ℕ := fun n ↦ Nat.ceil (4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ))
  let Mblk : ℕ → ℝ := fun n ↦ √(8 * cσ * (Mmax n : ℝ) * Real.log n)
  let En : ℕ → ℝ := fun n ↦ C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)
  let Ln : ℕ → ℝ := fun n ↦ L_ψ_coef / (h n) ^ 2 + L_ψ_coef / h n
  obtain ⟨C_L, hC_L_eq⟩ : ∃ x : ℝ, x = 4 * L_ψ_coef / c ^ 2 + 2 * L_ψ_coef / c := ⟨_, rfl⟩
  obtain ⟨C_w, hC_w_eq⟩ : ∃ x : ℝ, x = 16 * c + 6 * (C_est / m_slope) := ⟨_, rfl⟩
  obtain ⟨C_M, hC_M_eq⟩ : ∃ x : ℝ, x = √(8 * cσ * (4 * (2 * c * g_max + 1) + 1)) := ⟨_, rfl⟩
  obtain ⟨C_tot, hC_tot_eq⟩ : ∃ x : ℝ, x = C_L * C_w * C_M := ⟨_, rfl⟩
  have hC_L_nn : 0 ≤ C_L := by rw [hC_L_eq]; positivity
  have hC_w_nn : 0 ≤ C_w := by rw [hC_w_eq]; positivity
  have hC_M_nn : 0 ≤ C_M := by rw [hC_M_eq]; exact Real.sqrt_nonneg _
  have hrpow_log := (tendsto_rpow_mul_log_rpow_zero (a := -(1 / 15 : ℝ)) (b := (5 / 6 : ℝ))
    (by norm_num) (by norm_num)).const_mul C_tot
  rw [mul_zero] at hrpow_log
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_log ?_ ?_
  · filter_upwards [hh_pos, eventually_ge_atTop (3 : ℕ)] with n hn_pos hn3
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  · filter_upwards [hh_pos, hh_bounds, eventually_ge_atTop (3 : ℕ)] with n hn_pos ⟨hlb, hub⟩ hn3
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_rpos : (0 : ℝ) < n := by linarith
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h3_le_n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have h_e : Real.exp 1 ≤ (n : ℝ) :=
        Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 3).trans h3_le_n)
      exact (Real.le_log_iff_exp_le hn_rpos).mpr h_e
    have hLn_ub : Ln n ≤ C_L * (n : ℝ) ^ (2 / 5 : ℝ) := by
      have h1 : (h n)⁻¹ ≤ (2 / c) * (n : ℝ) ^ (1 / 5 : ℝ) := by
        calc (h n)⁻¹ ≤ ((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹ :=
              inv_anti₀ (by positivity) hlb
          _ = (2 / c) * ((n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹ := by ring
          _ = (2 / c) * (n : ℝ) ^ (1 / 5 : ℝ) := by
              rw [← Real.rpow_neg hn_rpos.le, neg_neg]
      have h2 : ((h n) ^ 2)⁻¹ ≤ (4 / c ^ 2) * (n : ℝ) ^ (2 / 5 : ℝ) := by
        calc ((h n) ^ 2)⁻¹ = (h n)⁻¹ ^ 2 := (inv_pow _ 2).symm
          _ ≤ ((2 / c) * (n : ℝ) ^ (1 / 5 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (inv_nonneg.mpr hn_pos.le) h1 2
          _ = (4 / c ^ 2) * ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 2 := by ring
          _ = (4 / c ^ 2) * (n : ℝ) ^ (2 / 5 : ℝ) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 5 : ℝ)) 2, ← Real.rpow_mul hn_rpos.le]
              norm_num
      have h1_le_2 : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      rw [hC_L_eq]; dsimp only [Ln]; rw [div_eq_mul_inv, div_eq_mul_inv]
      have heq1 : L_ψ_coef * ((h n) ^ 2)⁻¹ ≤ (4 * L_ψ_coef / c ^ 2) * (n : ℝ) ^ (2 / 5 : ℝ) := by
        calc L_ψ_coef * ((h n) ^ 2)⁻¹ ≤ L_ψ_coef * ((4 / c ^ 2) * (n : ℝ) ^ (2 / 5 : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 hL_nn
          _ = (4 * L_ψ_coef / c ^ 2) * (n : ℝ) ^ (2 / 5 : ℝ) := by ring
      have heq2 : L_ψ_coef * (h n)⁻¹ ≤ (2 * L_ψ_coef / c) * (n : ℝ) ^ (2 / 5 : ℝ) := by
        calc L_ψ_coef * (h n)⁻¹ ≤ L_ψ_coef * ((2 / c) * (n : ℝ) ^ (1 / 5 : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 hL_nn
          _ ≤ L_ψ_coef * ((2 / c) * (n : ℝ) ^ (2 / 5 : ℝ)) := by gcongr
          _ = (2 * L_ψ_coef / c) * (n : ℝ) ^ (2 / 5 : ℝ) := by ring
      linarith
    have hw_ub : 8 * h n + 3 * (Kn n : ℝ) * (En n / m_slope) ≤
        C_w * (n : ℝ) ^ (-(1 / 5 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) := by
      have hKn_ub : (Kn n : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 15 : ℝ) := by
        have h1 := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (2 / 15 : ℝ) by positivity)
        have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 15 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
        linarith
      have hlog13 : (1 : ℝ) ≤ (Real.log n) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow hlog_ge1 (by norm_num)
      have hterm1 : 8 * h n ≤ 16 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) := by
        calc 8 * h n ≤ 8 * (2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) := by linarith
          _ = 16 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) * 1 := by ring
          _ ≤ 16 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) := by gcongr
      have hpow_sum : (n : ℝ) ^ (2 / 15 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) =
          (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
        rw [← Real.rpow_add hn_rpos]; norm_num
      have hterm2 : 3 * (Kn n : ℝ) * (En n / m_slope) ≤
          6 * (C_est / m_slope) * (n : ℝ) ^ (-(1 / 5 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) := by
        calc 3 * (Kn n : ℝ) * (En n / m_slope)
            ≤ 3 * (2 * (n : ℝ) ^ (2 / 15 : ℝ)) * (En n / m_slope) := by gcongr
          _ = 6 * (C_est / m_slope) * ((n : ℝ) ^ (2 / 15 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) *
                (Real.log n) ^ (1 / 3 : ℝ) := by dsimp only [En]; ring
          _ = 6 * (C_est / m_slope) * (n : ℝ) ^ (-(1 / 5 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) := by
              rw [hpow_sum]
      rw [hC_w_eq]; linarith
    have hM_ub : Mblk n ≤ C_M * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ) := by
      have hMmax_ub : (Mmax n : ℝ) ≤ (4 * (2 * c * g_max + 1) + 1) * (n : ℝ) ^ (2 / 3 : ℝ) := by
        have h1 := Nat.ceil_lt_add_one (show 0 ≤ 4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ)
          by positivity)
        have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
        linarith
      have hprod_le : 8 * cσ * (Mmax n : ℝ) * Real.log n ≤
          (C_M * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) ^ 2 := by
        have hCM_sq : C_M ^ 2 = 8 * cσ * (4 * (2 * c * g_max + 1) + 1) := by
          rw [hC_M_eq]; exact Real.sq_sqrt (by positivity)
        have h1 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hn_rpos.le]; norm_num
        have h2 : ((Real.log n) ^ (1 / 2 : ℝ)) ^ 2 = Real.log n := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        calc 8 * cσ * (Mmax n : ℝ) * Real.log n
            ≤ 8 * cσ * ((4 * (2 * c * g_max + 1) + 1) * (n : ℝ) ^ (2 / 3 : ℝ)) *
                Real.log n := by gcongr
          _ = C_M ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * ((Real.log n) ^ (1 / 2 : ℝ)) ^ 2 := by
              rw [hCM_sq, h1, h2]; ring
          _ = (C_M * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) ^ 2 := by ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hprod_le⟩
    have hpow_comb : (n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (2 / 5 : ℝ) *
        (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ)) = (n : ℝ) ^ (-(1 / 15 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_rpos, ← Real.rpow_add hn_rpos,
        ← Real.rpow_add hn_rpos, ← Real.rpow_add hn_rpos]
      congr 1; norm_num
    have hlog_comb : (Real.log n) ^ (1 / 3 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ) =
        (Real.log n) ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_add (by linarith : 0 < Real.log n)]; congr 1; norm_num
    have h1_s : (n : ℝ)⁻¹ * Ln n ≤ (n : ℝ)⁻¹ * (C_L * (n : ℝ) ^ (2 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left hLn_ub (by positivity)
    have hw_nn : 0 ≤ 8 * h n + 3 * (Kn n : ℝ) * (En n / m_slope) := by
      dsimp only [En]; positivity
    have h2_s : (n : ℝ)⁻¹ * Ln n * (8 * h n + 3 * (Kn n : ℝ) * (En n / m_slope)) ≤
        (n : ℝ)⁻¹ * (C_L * (n : ℝ) ^ (2 / 5 : ℝ)) *
          (C_w * (n : ℝ) ^ (-(1 / 5 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) :=
      mul_le_mul h1_s hw_ub hw_nn (by positivity)
    have h3_s : (n : ℝ)⁻¹ * Ln n * (8 * h n + 3 * (Kn n : ℝ) * (En n / m_slope)) * Mblk n ≤
        (n : ℝ)⁻¹ * (C_L * (n : ℝ) ^ (2 / 5 : ℝ)) *
          (C_w * (n : ℝ) ^ (-(1 / 5 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) *
          (C_M * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) :=
      mul_le_mul h2_s hM_ub (Real.sqrt_nonneg _) (by positivity)
    have h_alg (a b c d e f : ℝ) :
        a * (b * (C_L * a) * (C_w * c * e) * (C_M * d * f)) =
          (C_L * C_w * C_M) * (a * (b * a * c * d)) * (e * f) := by ring
    calc (n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ)⁻¹ * Ln n *
          (8 * h n + 3 * (Kn n : ℝ) * (En n / m_slope)) * Mblk n)
        ≤ (n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ)⁻¹ * (C_L * (n : ℝ) ^ (2 / 5 : ℝ)) *
            (C_w * (n : ℝ) ^ (-(1 / 5 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) *
            (C_M * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h3_s (Real.rpow_nonneg hn_rpos.le _)
      _ = C_tot * ((n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (2 / 5 : ℝ) *
            (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ))) *
            ((Real.log n) ^ (1 / 3 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) := by
          rw [hC_tot_eq]
          exact h_alg ((n : ℝ) ^ (2 / 5 : ℝ)) ((n : ℝ)⁻¹) ((n : ℝ) ^ (-(1 / 5 : ℝ)))
            ((n : ℝ) ^ (1 / 3 : ℝ)) ((Real.log n) ^ (1 / 3 : ℝ)) ((Real.log n) ^ (1 / 2 : ℝ))
      _ = C_tot * ((n : ℝ) ^ (-(1 / 15 : ℝ)) * (Real.log n) ^ (5 / 6 : ℝ)) := by
          rw [hpow_comb, hlog_comb, mul_assoc]

end Helpers

/-! ### 1. Almost-Sure $o(n^{-2/5})$ Remainder Bounds for Theorem 1 -/

section SLSEAsymptoticRemainders

/-- **Remainder 1** (`SLSE.tex` Appendix, Proof of Theorem 1): under the model assumptions of
Theorem 1 and $h_n \sim c n^{-1/5}$ ($c > 0$), almost surely
$$n^{2/5} \cdot n^{-1} \sum_{i = 1}^n \bigl(\bar\psi_{t,h_n}(X_i) - \psi_{t,h_n}(X_i)\bigr)
\varepsilon_i \to 0.$$ -/
theorem tendsto_rpow_two_fifths_mul_emp_barPsi_sub_eps_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g f₀ : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X ε : ℕ → Ω → ℝ} {cσ : ℝ≥0} (hcσ : 0 < cσ)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_indep : iIndepFun X P) (hε_indep : iIndepFun ε P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (deriv g u) u)
    {M_g' : ℝ} (hg_deriv_bdd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |deriv g u| ≤ M_g')
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hε_sub : ∀ i, HasSubgaussianMGF (ε i) cσ P)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    {t c : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c)
    {a' b' m_slope L_f : ℝ} (ha'0 : 0 ≤ a') (ha't : a' < t) (htb' : t < b') (hb'1 : b' ≤ 1)
    (hm_slope : 0 < m_slope) (hLf : 0 ≤ L_f)
    (hf₀_cont : ContinuousOn f₀ (Set.Icc a' b'))
    (hf₀_strict : ∀ v₁ v₂, a' ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ b' →
      m_slope * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁)
    (hf₀_lip : ∀ u ∈ Set.Icc a' b', ∀ v ∈ Set.Icc a' b', |f₀ u - f₀ v| ≤ L_f * |u - v|)
    {h : ℕ → ℝ}
    (hh_asymp : Tendsto (fun n : ℕ ↦ h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (barPsi (fun j : Fin n ↦ X j.val ω) (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) f₀
            (fun u ↦ scaledKernel K (h n) (t - u) / g u) (X i.val ω) -
          scaledKernel K (h n) (t - X i.val ω) / g (X i.val ω)) * ε i.val ω))
      atTop (𝓝 0) := by
  have hcσ_pos : (0 : ℝ) < cσ := mod_cast hcσ
  have hM_g'_nn : 0 ≤ M_g' :=
    le_trans (abs_nonneg _) (hg_deriv_bdd (1 / 2) ⟨by norm_num, by norm_num⟩)
  obtain ⟨B_ψ, L_ψ_coef, g_min, hB_pos, hL_nn, hg_min_pos, hg_min_le, hψ_bd, hψ_lip⟩ :=
    psi_props_of_density hK hg_cont hg_pos hg_deriv hM_g'_nn hg_deriv_bdd
  obtain ⟨g_min0, g_max, hg_min0_pos, hg_max, hg_bds, hG_diff, hG_slope, hae_Icc⟩ :=
    density_bounds_Icc hX_meas hg_cont hg_pos hX_map
  have hμX_eq : ∀ i, P.map (X i) = P.map (X 0) := fun i ↦ (hX_map i).trans (hX_map 0).symm
  set μX : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [hh_asymp.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with n hn hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; positivity
    exact (div_pos_iff_of_pos_right hden).mp hn
  have hh_bounds : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n ∧
      h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    filter_upwards [hh_asymp.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)), eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    rw [le_div_iff₀ hden, div_le_iff₀ hden] at hn
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hh_zero : Tendsto h atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * c)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hh_pos.mono fun _ h ↦ h.le) (hh_bounds.mono fun _ h ↦ h.2)
  have hKS_ae := eventually_kolmogorovSmirnov_le_ae hX_meas hX_indep hμX_eq
    (α := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
  have hall_Icc : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hae_Icc
  obtain ⟨C_est, hC_est, hrate_ae⟩ := eventually_shrinking_window_rate_ae hcσ hX_meas hε_meas
    hX_indep hε_indep hXε_indep hg_cont hg_pos hX_map hε_sub ht ha'0 ha't htb' hb'1 hLf
    hf₀_mono hf₀_lip hh_pos hh_zero
  let Kn : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (2 / 15 : ℝ))
  let Mmax : ℕ → ℕ := fun n ↦ Nat.ceil (4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ))
  let Mblk : ℕ → ℝ := fun n ↦ √(8 * (cσ : ℝ) * (Mmax n : ℝ) * Real.log n)
  let En : ℕ → ℝ := fun n ↦ C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)
  let Ln : ℕ → ℝ := fun n ↦ L_ψ_coef / (h n) ^ 2 + L_ψ_coef / h n
  have hwin_ev : ∀ᶠ n : ℕ in atTop,
      0 < h n ∧
      (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n ∧
      h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ∧
      t - 2 * h n ∈ Set.Ioo a' b' ∧ t + 2 * h n ∈ Set.Ioo a' b' ∧
      0 < t - 2 * h n ∧ t + 2 * h n < 1 ∧
      2 * En n < m_slope * h n ∧
      ((n : ℝ) * (g_max * ((4 * h n) / (Kn n : ℝ)) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) ≤
        (Mmax n : ℝ)) := by
    have hratio : Tendsto (fun n : ℕ ↦ En n / h n) atTop (𝓝 0) := by
      have hr := (tendsto_rpow_mul_log_rpow_zero (a := -(2 / 15 : ℝ)) (b := (1 / 3 : ℝ))
        (by norm_num) (by norm_num)).const_mul (C_est / ((1 / 2 : ℝ) * c))
      rw [mul_zero] at hr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr ?_ ?_
      · filter_upwards [hh_pos, eventually_ge_atTop (1 : ℕ)] with n hn h1n
        have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1n)
        dsimp only [En]; positivity
      · filter_upwards [hh_pos, hh_bounds, eventually_ge_atTop (1 : ℕ)] with n hn hhb h1n
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1n)
        have h1 : (n : ℝ) ^ (-(1 / 3 : ℝ)) / (n : ℝ) ^ (-(1 / 5 : ℝ)) =
            (n : ℝ) ^ (-(2 / 15 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; norm_num
        calc En n / h n
            ≤ En n / ((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) := by gcongr; exact hhb.1
          _ = (C_est / ((1 / 2 : ℝ) * c)) *
                ((n : ℝ) ^ (-(2 / 15 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
              dsimp only [En]; rw [← h1]; ring
    have hwin_rad : 0 < min (t - max 0 a') (min 1 b' - t) / 2 := by
      have ha_lt : max 0 a' < t := max_lt ht.1 ha't
      have hb_gt : t < min 1 b' := lt_min ht.2 htb'
      positivity
    filter_upwards [eventually_ge_atTop (8 : ℕ), hh_pos, hh_bounds,
      Metric.tendsto_nhds.mp hh_zero _ hwin_rad,
      hratio.eventually (gt_mem_nhds (div_pos hm_slope (by norm_num : (0 : ℝ) < 4)))] with
      n hn8 hn_pos hhb hsmall hr_lt
    have hn_rpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hrad : h n < min (t - max 0 a') (min 1 b' - t) / 2 := by
      simpa [Real.dist_eq, abs_of_pos hn_pos] using hsmall
    have ha_gt_max : max 0 a' < t - 2 * h n := by
      linarith [lt_of_lt_of_le hrad (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)]
    have hb_lt_min : t + 2 * h n < min 1 b' := by
      linarith [lt_of_lt_of_le hrad (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)]
    have hKn_ge : (n : ℝ) ^ (2 / 15 : ℝ) ≤ (Kn n : ℝ) := Nat.le_ceil _
    have hq_le : (4 * h n) / (Kn n : ℝ) ≤ 8 * c * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      calc (4 * h n) / (Kn n : ℝ)
          ≤ 4 * (2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) / (n : ℝ) ^ (2 / 15 : ℝ) :=
            div_le_div₀ (by positivity) (by linarith [hhb.2]) (by positivity) hKn_ge
        _ = 8 * c * ((n : ℝ) ^ (-(1 / 5 : ℝ)) * ((n : ℝ) ^ (2 / 15 : ℝ))⁻¹) := by ring
        _ = 8 * c * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
            rw [← Real.rpow_neg hn_rpos.le, ← Real.rpow_add hn_rpos]; norm_num
    have hks_le : (n : ℝ) ^ (-(2 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have hm_le : (n : ℝ) * (g_max * ((4 * h n) / (Kn n : ℝ)) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) ≤
        4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 : g_max * ((4 * h n) / (Kn n : ℝ)) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ)) ≤
          4 * (2 * c * g_max + 1) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        nlinarith [Real.rpow_nonneg hn_rpos.le (-(1 / 3 : ℝ))]
      have h2 : (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (2 / 3 : ℝ) := by
        calc (n : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) =
              (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hn_rpos]; norm_num
      calc (n : ℝ) * (g_max * ((4 * h n) / (Kn n : ℝ)) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ)))
          ≤ (n : ℝ) * (4 * (2 * c * g_max + 1) * (n : ℝ) ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hn_rpos.le
        _ = 4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← h2]; ring
    refine ⟨hn_pos, hhb.1, hhb.2,
      ⟨(le_max_right _ _).trans_lt ha_gt_max,
        (by linarith : t - 2 * h n < t + 2 * h n).trans (hb_lt_min.trans_le (min_le_right _ _))⟩,
      ⟨(le_max_right _ _).trans_lt (ha_gt_max.trans (by linarith)),
        hb_lt_min.trans_le (min_le_right _ _)⟩,
      (le_max_left _ _).trans_lt ha_gt_max, hb_lt_min.trans_le (min_le_left _ _), ?_,
      hm_le.trans (Nat.le_ceil _)⟩
    rw [div_lt_iff₀ hn_pos] at hr_lt
    have hpos_mh : 0 < m_slope * h n := mul_pos hm_slope hn_pos
    have h4 : 4 * En n < m_slope * h n := by
      linarith [show (m_slope / 4) * h n * 4 = m_slope * h n by ring]
    linarith [show 0 ≤ En n by dsimp [En]; positivity]
  obtain ⟨N0_raw, hN0_raw⟩ := eventually_atTop.mp hwin_ev
  let N0 : ℕ := max N0_raw 8
  have hwin_all : ∀ n ≥ N0,
      0 < h n ∧
      (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n ∧
      h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ∧
      t - 2 * h n ∈ Set.Ioo a' b' ∧ t + 2 * h n ∈ Set.Ioo a' b' ∧
      0 < t - 2 * h n ∧ t + 2 * h n < 1 ∧
      2 * En n < m_slope * h n ∧
      ((n : ℝ) * (g_max * ((4 * h n) / (Kn n : ℝ)) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) ≤
        (Mmax n : ℝ)) :=
    fun n hn ↦ hN0_raw n (le_trans (le_max_left _ _) hn)
  let Bad : ℕ → Set Ω := fun n ↦
    if n < N0 then ∅ else
      {ω | (∀ u ∈ Set.Icc (0 : ℝ) 1,
          |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i.val ω ≤ u)).card : ℝ) -
            μX.real (Set.Iic u)| ≤ (n : ℝ) ^ (-(2 / 5 : ℝ))) ∧
        let zn : ℕ → ℝ := fun q ↦ (t - 2 * h n) + (q : ℝ) * ((4 * h n) / (Kn n : ℝ))
        ∃ r : Fin (Kn n), ∃ k : Fin n, zn r.val < X k.val ω ∧ X k.val ω ≤ zn (r.val + 1) ∧
          Mblk n < |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
            zn r.val < X i.val ω ∧ X i.val ω ≤ X k.val ω), ε i.val ω|}
  have hBad_bound : ∀ n ≥ N0, P.real (Bad n) ≤
      2 * (Kn n : ℝ) * ((Mmax n : ℝ) + 1) * (n : ℝ) ^ (-4 : ℝ) := by
    intro n hn
    obtain ⟨hn_pos, _, _, _, _, ha0_gt, hb1_lt, _, hmmax_le⟩ := hwin_all n hn
    have hn_pos_nat : 0 < n := by have : 8 ≤ N0 := le_max_right _ _; omega
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by have : 8 ≤ N0 := le_max_right _ _; exact_mod_cast (by omega : 1 < n))
    have hKn_pos : 0 < Kn n := Nat.ceil_pos.mpr (by positivity)
    have hKn_pos_r : (0 : ℝ) < Kn n := Nat.cast_pos.mpr hKn_pos
    have hMmax_pos : 0 < Mmax n := Nat.ceil_pos.mpr (by positivity)
    have hMmax_pos_r : (0 : ℝ) < Mmax n := Nat.cast_pos.mpr hMmax_pos
    let zn : ℕ → ℝ := fun q ↦ (t - 2 * h n) + (q : ℝ) * ((4 * h n) / (Kn n : ℝ))
    have hz_mono : ∀ q₁ q₂ : ℕ, q₁ ≤ q₂ → zn q₁ ≤ zn q₂ := fun q₁ q₂ hq ↦ by
      have : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq
      dsimp only [zn]; nlinarith [div_nonneg (by linarith : 0 ≤ 4 * h n) hKn_pos_r.le]
    have hz0 : (0 : ℝ) ≤ zn 0 := by dsimp [zn]; linarith
    have hzKn : zn (Kn n) ≤ 1 := by
      dsimp only [zn]; rw [mul_div_cancel₀ _ hKn_pos_r.ne']; linarith
    have hG_slope_zn : ∀ r : Fin (Kn n),
        μX.real (Set.Iic (zn (r.val + 1))) - μX.real (Set.Iic (zn r.val)) +
          2 * (n : ℝ) ^ (-(2 / 5 : ℝ)) ≤ (Mmax n : ℝ) / (n : ℝ) := fun r ↦ by
      have hr0 : (0 : ℝ) ≤ zn r.val := hz0.trans (hz_mono 0 r.val (Nat.zero_le _))
      have hr1 : zn r.val ≤ zn (r.val + 1) := hz_mono r.val (r.val + 1) (Nat.le_succ _)
      have hr2 : zn (r.val + 1) ≤ 1 := (hz_mono (r.val + 1) (Kn n) (by omega)).trans hzKn
      have hG := (hG_slope (zn r.val) (zn (r.val + 1)) hr0 hr1 hr2).2
      have hstep : zn (r.val + 1) - zn r.val = (4 * h n) / (Kn n : ℝ) := by
        dsimp only [zn]; push_cast; ring
      rw [hstep] at hG
      rw [le_div_iff₀ hn_rpos, mul_comm]
      calc (n : ℝ) * (μX.real (Set.Iic (zn (r.val + 1))) - μX.real (Set.Iic (zn r.val)) +
            2 * (n : ℝ) ^ (-(2 / 5 : ℝ)))
          ≤ (n : ℝ) * (g_max * ((4 * h n) / (Kn n : ℝ)) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add_left hG (2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) |>.trans_eq (by ring))
              hn_rpos.le
        _ ≤ (Mmax n : ℝ) := hmmax_le
    have hexp_eq : Real.exp (-Mblk n ^ 2 / (2 * (Mmax n : ℝ) * (cσ : ℝ))) = (n : ℝ) ^ (-4 : ℝ) := by
      have hMsq : Mblk n ^ 2 = 8 * (cσ : ℝ) * (Mmax n : ℝ) * Real.log n :=
        Real.sq_sqrt (by positivity)
      rw [hMsq, show -(8 * (cσ : ℝ) * (Mmax n : ℝ) * Real.log n) / (2 * (Mmax n : ℝ) * (cσ : ℝ)) =
          -4 * Real.log n by field_simp [hcσ_pos.ne', hMmax_pos_r.ne']; ring,
        Real.rpow_def_of_pos hn_rpos, mul_comm]
    simp only [Bad, ite_eq_right (by omega : ¬ n < N0)]
    refine (measureReal_blockPrefix_bad_le hn_pos_nat hKn_pos hMmax_pos hcσ hX_meas hε_meas
      hε_indep hε_sub hXε_indep hz_mono (Real.sqrt_nonneg _) (zero_le_one' ℝ) hG_slope_zn
      hz0 hzKn).trans_eq ?_
    rw [hexp_eq]
  have hBad_summable : Summable (fun n : ℕ ↦ P.real (Bad n)) := by
    have hdom_summ : Summable (fun n : ℕ ↦
        4 * (4 * (2 * c * g_max + 1) + 2) * (n : ℝ) ^ (-2 : ℝ)) :=
      (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).mul_left _
    refine Summable.of_norm_bounded_eventually hdom_summ ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N0] with n hn
    have h8 : 8 ≤ N0 := le_max_right _ _
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hKn_ub : (Kn n : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 15 : ℝ) := by
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (2 / 15 : ℝ) by positivity)
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 15 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      linarith
    have hMmax_ub : ((Mmax n : ℝ) + 1) ≤ (4 * (2 * c * g_max + 1) + 2) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ 4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ)
        by positivity)
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      linarith
    have hpow_le : (n : ℝ) ^ (2 / 15 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-4 : ℝ) ≤
        (n : ℝ) ^ (-2 : ℝ) := by
      have hn_pos : (0 : ℝ) < n := by linarith
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    refine (hBad_bound n hn).trans ?_
    calc 2 * (Kn n : ℝ) * ((Mmax n : ℝ) + 1) * (n : ℝ) ^ (-4 : ℝ)
        ≤ 2 * (2 * (n : ℝ) ^ (2 / 15 : ℝ)) *
            ((4 * (2 * c * g_max + 1) + 2) * (n : ℝ) ^ (2 / 3 : ℝ)) * (n : ℝ) ^ (-4 : ℝ) := by
          gcongr
      _ = 4 * (4 * (2 * c * g_max + 1) + 2) *
            ((n : ℝ) ^ (2 / 15 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-4 : ℝ)) := by ring
      _ ≤ 4 * (4 * (2 * c * g_max + 1) + 2) * (n : ℝ) ^ (-2 : ℝ) := by gcongr
  have hBad_ae := MeasureTheory.ae_eventually_notMem
    ((tsum_measure_ne_top_iff_summable_measureReal Bad).mpr hBad_summable)
  have hrate_bound := remainder1_rate_tendsto_zero hc hL_nn hC_est.le hm_slope hcσ_pos hg_max
    hh_pos hh_bounds
  filter_upwards [hKS_ae, hall_Icc, hrate_ae, hBad_ae] with ω hKSω hIccω hrateω hBadω
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate_bound
    (.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hKSω, hrateω, hBadω, eventually_ge_atTop N0] with
    n hKSn hraten hBadn hnN0
  obtain ⟨hn_pos, _, _, ha_win, hb_win, ha0_gt, hb1_lt, hEn_small, _⟩ := hwin_all n hnN0
  have hn_pos_nat : 0 < n := by have : 8 ≤ N0 := le_max_right _ _; omega
  have hKn_pos : 0 < Kn n := Nat.ceil_pos.mpr (by positivity)
  have hBad_not : ¬ (let zn : ℕ → ℝ := fun q ↦ (t - 2 * h n) + (q : ℝ) * ((4 * h n) / (Kn n : ℝ))
      ∃ r : Fin (Kn n), ∃ k : Fin n, zn r.val < X k.val ω ∧ X k.val ω ≤ zn (r.val + 1) ∧
        Mblk n < |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
          zn r.val < X i.val ω ∧ X i.val ω ≤ X k.val ω), ε i.val ω|) := by
    intro hcontra
    apply hBadn
    simp only [Bad, ite_eq_right (by omega : ¬ n < N0), Set.mem_ofPred_eq]
    exact ⟨fun u _ ↦ hKSn u, hcontra⟩
  let a : ℝ := t - 2 * h n
  let b : ℝ := t + 2 * h n
  let tlo : ℝ := t - h n
  let thi : ℝ := t + h n
  let ψn : ℝ → ℝ := fun u ↦ scaledKernel K (h n) (t - u) / g u
  have ha0 : 0 ≤ a := ha0_gt.le
  have hat : a < tlo := by dsimp [a, tlo]; linarith
  have ht_le : tlo ≤ thi := by dsimp [tlo, thi]; linarith
  have htb : thi < b := by dsimp [thi, b]; linarith
  have hb1 : b ≤ 1 := hb1_lt.le
  have hab_sub : Set.Icc a b ⊆ Set.Icc a' b' := fun u hu ↦
    ⟨ha_win.1.le.trans hu.1, hu.2.trans hb_win.2.le⟩
  have hψ_lip_n : ∀ v₁ ∈ Set.Icc a b, ∀ v₂ ∈ Set.Icc a b, |ψn v₁ - ψn v₂| ≤ Ln n * |v₁ - v₂| :=
    fun v₁ hv₁ v₂ hv₂ ↦
      hψ_lip t (h n) hn_pos v₁ v₂ ⟨ha0_gt.trans_le hv₁.1, hv₁.2.trans_lt hb1_lt⟩
        ⟨ha0_gt.trans_le hv₂.1, hv₂.2.trans_lt hb1_lt⟩
  have hψ_supp_n : ∀ w, w ∉ Set.Icc tlo thi → ψn w = 0 := fun w hw ↦ by
    dsimp only [ψn]; rw [scaledKernel_eq_zero_of_not_mem_window hK hn_pos hw, zero_div]
  have hEn_small' : 2 * En n < m_slope * min (tlo - a) (b - thi) := by
    have h1 : tlo - a = h n := by dsimp [tlo, a]; ring
    have h2 : b - thi = h n := by dsimp [b, thi]; ring
    rw [h1, h2, min_self]; exact hEn_small
  have h8 : 8 ≤ N0 := le_max_right _ _
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hEn_nn : 0 ≤ En n := by dsimp [En]; positivity
  have hLn_nn : 0 ≤ Ln n := add_nonneg (div_nonneg hL_nn (sq_nonneg _)) (div_nonneg hL_nn hn_pos.le)
  have hMblk_nn : 0 ≤ Mblk n := Real.sqrt_nonneg _
  have hblk_bound : ∀ r : Fin (Kn n),
      let z : ℕ → ℝ := fun q ↦ a + (q : ℝ) * ((b - a) / (Kn n : ℝ))
      ∀ u : ℝ, z r.val ≤ u → u ≤ z (r.val + 1) →
        |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
          z r.val < X i.val ω ∧ X i.val ω ≤ u), ε i.val ω| ≤ Mblk n := by
    intro r z u hu1 hu2
    let S := Finset.univ.filter (fun i : Fin n ↦ z r.val < X i.val ω ∧ X i.val ω ≤ u)
    change |∑ i ∈ S, ε i.val ω| ≤ Mblk n
    rcases S.eq_empty_or_nonempty with hS | hS
    · rw [hS, Finset.sum_empty, abs_zero]; exact hMblk_nn
    · obtain ⟨k, hk, hkmax⟩ := S.exists_max_image (fun i : Fin n ↦ X i.val ω) hS
      have hSk : S = Finset.univ.filter (fun i : Fin n ↦
          z r.val < X i.val ω ∧ X i.val ω ≤ X k.val ω) := by
        ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hkmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (Finset.mem_filter.mp hk).2.2⟩⟩
      have hkm := (Finset.mem_filter.mp hk).2
      have hba : b - a = 4 * h n := by dsimp [a, b]; ring
      rw [hSk]; by_contra hgt; push Not at hgt
      exact hBad_not ⟨r, k, hba ▸ hkm.1, hba ▸ (hkm.2.trans hu2), hba ▸ hgt⟩
  have hdet := abs_sum_barPsi_sub_mul_le_of_block_max hn_pos_nat hKn_pos
    (fun i : Fin n ↦ X i.val ω) (fun i : Fin n ↦ f₀ (X i.val ω) + ε i.val ω)
    (fun i : Fin n ↦ ε i.val ω) ha0 hat ht_le htb hb1 (hf₀_cont.mono hab_sub) hm_slope
    (fun v₁ v₂ hv₁ hv12 hv₂ ↦ hf₀_strict v₁ v₂ (ha_win.1.le.trans hv₁) hv12
      (hv₂.trans hb_win.2.le))
    hLn_nn hEn_nn hMblk_nn hψ_lip_n hψ_supp_n hraten.2.2 hEn_small' hblk_bound
  have hba_eq : 2 * (b - a) = 8 * h n := by dsimp [a, b]; ring
  rw [hba_eq] at hdet
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (2 / 5 : ℝ))]
  exact mul_le_mul_of_nonneg_left hdet (by positivity)

/-- **Remainder 2** (`SLSE.tex` Appendix, Proof of Theorem 1): under the model assumptions of
Theorem 1 and $h_n \sim c n^{-1/5}$ ($c > 0$), almost surely
$$n^{2/5} \left(n^{-1} \sum_{i=1}^n \psi_{t,h_n}(X_i)(f_0(X_i) - \hat f_n(X_i)) -
\int_0^1 \psi_{t,h_n}(u)(f_0(u) - \hat f_n(u)) g(u)\,\mathrm{d}u\right) \to 0.$$ -/
theorem tendsto_rpow_two_fifths_mul_emp_psi_sub_integral_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g f₀ : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X ε : ℕ → Ω → ℝ} {cσ : ℝ≥0} (hcσ : 0 < cσ)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_indep : iIndepFun X P) (hε_indep : iIndepFun ε P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (deriv g u) u)
    {M_g' : ℝ} (hg_deriv_bdd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |deriv g u| ≤ M_g')
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hε_sub : ∀ i, HasSubgaussianMGF (ε i) cσ P)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    {t c : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c)
    {a' b' L_f : ℝ} (ha'0 : 0 ≤ a') (ha't : a' < t) (htb' : t < b') (hb'1 : b' ≤ 1)
    (hLf : 0 ≤ L_f)
    (hf₀_lip : ∀ u ∈ Set.Icc a' b', ∀ v ∈ Set.Icc a' b', |f₀ u - f₀ v| ≤ L_f * |u - v|)
    {h : ℕ → ℝ}
    (hh_asymp : Tendsto (fun n : ℕ ↦ h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (2 / 5 : ℝ) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (scaledKernel K (h n) (t - X i.val ω) / g (X i.val ω)) *
            (f₀ (X i.val ω) - isotonicStepFun (fun j : Fin n ↦ X j.val ω)
              (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) (X i.val ω)) -
          ∫ u in Set.Icc (0 : ℝ) 1, (scaledKernel K (h n) (t - u) / g u) *
            (f₀ u - isotonicStepFun (fun j : Fin n ↦ X j.val ω)
              (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) u) * g u))
      atTop (𝓝 0) := by
  have hM_g'_nn : 0 ≤ M_g' :=
    le_trans (abs_nonneg _) (hg_deriv_bdd (1 / 2) ⟨by norm_num, by norm_num⟩)
  obtain ⟨B_ψ, L_ψ_coef, g_min, hB_pos, hL_nn, hg_min_pos, _, hψ_bd, hψ_lip⟩ :=
    psi_props_of_density hK hg_cont hg_pos hg_deriv hM_g'_nn hg_deriv_bdd
  obtain ⟨_, g_max, _, hg_max, hg_bds, hG_diff, _, hae_Icc⟩ :=
    density_bounds_Icc hX_meas hg_cont hg_pos hX_map
  have hμX_eq : ∀ i, P.map (X i) = P.map (X 0) := fun i ↦ (hX_map i).trans (hX_map 0).symm
  set μX : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [hh_asymp.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with n hn hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; positivity
    exact (div_pos_iff_of_pos_right hden).mp hn
  have hh_bounds : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n ∧
      h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    filter_upwards [hh_asymp.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)), eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    rw [le_div_iff₀ hden, div_le_iff₀ hden] at hn
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hh_zero : Tendsto h atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * c)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hh_pos.mono fun _ h ↦ h.le) (hh_bounds.mono fun _ h ↦ h.2)
  have hKS_ae := eventually_kolmogorovSmirnov_le_ae hX_meas hX_indep hμX_eq
    (α := (9 / 20 : ℝ)) (by norm_num) (by norm_num)
  have hall_Icc : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hae_Icc
  obtain ⟨C_est, hC_est, hrate_ae⟩ := eventually_shrinking_window_rate_ae hcσ hX_meas hε_meas
    hX_indep hε_indep hXε_indep hg_cont hg_pos hX_map hε_sub ht ha'0 ha't htb' hb'1 hLf
    hf₀_mono hf₀_lip hh_pos hh_zero
  let En : ℕ → ℝ := fun n ↦ C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)
  let Mfn : ℕ → ℝ := fun n ↦ 2 * L_f * h n + En n
  let Bn : ℕ → ℝ := fun n ↦ B_ψ / h n
  let Ln : ℕ → ℝ := fun n ↦ L_ψ_coef / (h n) ^ 2 + L_ψ_coef / h n
  have hrate_bound : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (2 / 5 : ℝ) * (2 * ((n : ℝ) ^ (-(9 / 20 : ℝ)) *
        (6 * Bn n * Mfn n + Mfn n * Ln n * (4 * h n))))) atTop (𝓝 0) := by
    let C_M : ℝ := 4 * L_f * c + C_est
    let C_L : ℝ := 4 * L_ψ_coef / c ^ 2 + 2 * L_ψ_coef / c
    let C_tot : ℝ := 2 * C_M * (12 * B_ψ / c + 8 * c * C_L)
    have hrate := (tendsto_rpow_mul_log_rpow_zero (a := -(1 / 20 : ℝ)) (b := (1 / 3 : ℝ))
      (by norm_num) (by norm_num)).const_mul C_tot
    rw [mul_zero] at hrate
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate ?_ ?_
    · filter_upwards [hh_pos, eventually_ge_atTop (1 : ℕ)] with n hn h1n
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1n)
      dsimp only [Mfn, En, Bn, Ln]; positivity
    · filter_upwards [hh_pos, hh_bounds, eventually_ge_atTop (3 : ℕ)] with n hn hhb h3n
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have h3_le_n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
        exact (Real.le_log_iff_exp_le hn_pos).mpr
          (Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 3).trans h3_le_n))
      have hlog13 : (1 : ℝ) ≤ (Real.log n) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow hlog_ge1 (by norm_num)
      have hMfn_ub : Mfn n ≤ C_M * (n : ℝ) ^ (-(1 / 5 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) := by
        have h13_le_15 : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        dsimp only [Mfn, En, C_M]
        calc 2 * L_f * h n + C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)
            ≤ 2 * L_f * (2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) * (Real.log n) ^ (1 / 3 : ℝ) +
                C_est * (n : ℝ) ^ (-(1 / 5 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) := by
              have h2h : 2 * L_f * h n ≤
                  2 * L_f * (2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) * (Real.log n) ^ (1 / 3 : ℝ) := by
                calc 2 * L_f * h n ≤ 2 * L_f * (2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) := by
                      gcongr; exact hhb.2
                  _ ≤ 2 * L_f * (2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) * (Real.log n) ^ (1 / 3 : ℝ) :=
                      le_mul_of_one_le_right (by positivity) hlog13
              gcongr
          _ = (4 * L_f * c + C_est) * (n : ℝ) ^ (-(1 / 5 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ) := by
              ring
      have hinv_h : (h n)⁻¹ ≤ (2 / c) * (n : ℝ) ^ (1 / 5 : ℝ) := by
        calc (h n)⁻¹ ≤ ((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹ :=
              inv_anti₀ (by positivity) hhb.1
          _ = (2 / c) * ((n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹ := by ring
          _ = (2 / c) * (n : ℝ) ^ (1 / 5 : ℝ) := by
              rw [← Real.rpow_neg hn_pos.le, neg_neg]
      have hBn_ub : Bn n ≤ (2 * B_ψ / c) * (n : ℝ) ^ (1 / 5 : ℝ) := by
        dsimp only [Bn]; rw [div_eq_mul_inv]
        calc B_ψ * (h n)⁻¹ ≤ B_ψ * ((2 / c) * (n : ℝ) ^ (1 / 5 : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv_h hB_pos.le
          _ = (2 * B_ψ / c) * (n : ℝ) ^ (1 / 5 : ℝ) := by ring
      have hLn_ub : Ln n ≤ C_L * (n : ℝ) ^ (2 / 5 : ℝ) := by
        have h1_le_2 : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        have hsq_inv : ((h n) ^ 2)⁻¹ ≤ (4 / c ^ 2) * (n : ℝ) ^ (2 / 5 : ℝ) := by
          calc ((h n) ^ 2)⁻¹ = (h n)⁻¹ ^ 2 := (inv_pow _ 2).symm
            _ ≤ ((2 / c) * (n : ℝ) ^ (1 / 5 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (inv_nonneg.mpr hn.le) hinv_h 2
            _ = (2 / c) ^ 2 * ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 2 := by ring
            _ = (4 / c ^ 2) * (n : ℝ) ^ (2 / 5 : ℝ) := by
                rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 5 : ℝ)) 2,
                  ← Real.rpow_mul hn_pos.le, div_pow]
                norm_num
        dsimp only [Ln, C_L]; rw [div_eq_mul_inv, div_eq_mul_inv]
        calc L_ψ_coef * ((h n) ^ 2)⁻¹ + L_ψ_coef * (h n)⁻¹
            ≤ L_ψ_coef * ((4 / c ^ 2) * (n : ℝ) ^ (2 / 5 : ℝ)) +
                L_ψ_coef * ((2 / c) * (n : ℝ) ^ (2 / 5 : ℝ)) := by
              gcongr; exact hinv_h.trans (by gcongr)
          _ = (4 * L_ψ_coef / c ^ 2 + 2 * L_ψ_coef / c) * (n : ℝ) ^ (2 / 5 : ℝ) := by ring
      have hbracket : 6 * Bn n + Ln n * (4 * h n) ≤
          (12 * B_ψ / c + 8 * c * C_L) * (n : ℝ) ^ (1 / 5 : ℝ) := by
        have hLn_h : Ln n * (4 * h n) ≤ (8 * c * C_L) * (n : ℝ) ^ (1 / 5 : ℝ) := by
          have hpow15 :
              (n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) = (n : ℝ) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          calc Ln n * (4 * h n)
              ≤ (C_L * (n : ℝ) ^ (2 / 5 : ℝ)) * (4 * (2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) := by
                gcongr; exact hhb.2
            _ = (8 * c * C_L) * ((n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ))) := by ring
            _ = (8 * c * C_L) * (n : ℝ) ^ (1 / 5 : ℝ) := by rw [hpow15]
        calc 6 * Bn n + Ln n * (4 * h n)
            ≤ 6 * ((2 * B_ψ / c) * (n : ℝ) ^ (1 / 5 : ℝ)) +
                8 * c * C_L * (n : ℝ) ^ (1 / 5 : ℝ) := by gcongr
          _ = (12 * B_ψ / c + 8 * c * C_L) * (n : ℝ) ^ (1 / 5 : ℝ) := by ring
      have hpow_comb : (n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ) ^ (-(9 / 20 : ℝ)) *
          ((n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ))) = (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1; norm_num
      calc (n : ℝ) ^ (2 / 5 : ℝ) * (2 * ((n : ℝ) ^ (-(9 / 20 : ℝ)) *
            (6 * Bn n * Mfn n + Mfn n * Ln n * (4 * h n))))
          = (n : ℝ) ^ (2 / 5 : ℝ) * (2 * ((n : ℝ) ^ (-(9 / 20 : ℝ)) *
              (Mfn n * (6 * Bn n + Ln n * (4 * h n))))) := by ring
        _ ≤ (n : ℝ) ^ (2 / 5 : ℝ) * (2 * ((n : ℝ) ^ (-(9 / 20 : ℝ)) *
              ((C_M * (n : ℝ) ^ (-(1 / 5 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) *
                ((12 * B_ψ / c + 8 * c * C_L) * (n : ℝ) ^ (1 / 5 : ℝ))))) := by
            gcongr
        _ = C_tot * ((n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ) ^ (-(9 / 20 : ℝ)) *
              ((n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ)))) *
              (Real.log n) ^ (1 / 3 : ℝ) := by dsimp only [C_tot]; ring
        _ = C_tot * ((n : ℝ) ^ (-(1 / 20 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
            rw [hpow_comb]; ring
  have hwin_rad : 0 < min (t - max 0 a') (min 1 b' - t) / 2 := by
    have ha_lt : max 0 a' < t := max_lt ht.1 ha't
    have hb_gt : t < min 1 b' := lt_min ht.2 htb'
    positivity
  have hwin_ev : ∀ᶠ n : ℕ in atTop,
      0 < h n ∧ 0 < t - 2 * h n ∧ t + 2 * h n < 1 ∧
      t - 2 * h n ∈ Set.Icc a' b' ∧ t + 2 * h n ∈ Set.Icc a' b' := by
    filter_upwards [hh_pos, Metric.tendsto_nhds.mp hh_zero _ hwin_rad] with n hn_pos hsmall
    have hrad : h n < min (t - max 0 a') (min 1 b' - t) / 2 := by
      simpa [Real.dist_eq, abs_of_pos hn_pos] using hsmall
    have ha_gt : max 0 a' < t - 2 * h n := by
      linarith [lt_of_lt_of_le hrad (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)]
    have hb_lt : t + 2 * h n < min 1 b' := by
      linarith [lt_of_lt_of_le hrad (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)]
    exact ⟨hn_pos, (le_max_left _ _).trans_lt ha_gt, hb_lt.trans_le (min_le_left _ _),
      ⟨(le_max_right _ _).trans_lt ha_gt |>.le,
        (by linarith : t - 2 * h n ≤ t + 2 * h n).trans (hb_lt.trans_le (min_le_right _ _)).le⟩,
      ⟨((le_max_right _ _).trans_lt ha_gt).le.trans (by linarith),
        (hb_lt.trans_le (min_le_right _ _)).le⟩⟩
  filter_upwards [hKS_ae, hall_Icc, hrate_ae] with ω hKSω hIccω hrateω
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate_bound
    (.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hKSω, hrateω, hwin_ev, eventually_ge_atTop (1 : ℕ)] with
    n hKSn hraten ⟨hn_pos, ha0_gt, hb1_lt, ha_ab', hb_ab'⟩ hn1
  let an : ℝ := t - 2 * h n
  let bn : ℝ := t + 2 * h n
  let ψn : ℝ → ℝ := fun u ↦ scaledKernel K (h n) (t - u) / g u
  let fhat : ℝ → ℝ := isotonicStepFun (fun j : Fin n ↦ X j.val ω)
    (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω)
  have hab : an < bn := by dsimp [an, bn]; linarith
  have hab_sub_01 : Set.Icc an bn ⊆ Set.Icc (0 : ℝ) 1 := fun u hu ↦
    ⟨ha0_gt.le.trans hu.1, hu.2.trans hb1_lt.le⟩
  have hab_sub_ab' : Set.Icc an bn ⊆ Set.Icc a' b' := fun u hu ↦
    ⟨ha_ab'.1.trans hu.1, hu.2.trans hb_ab'.2⟩
  have hψn_zero : ∀ u, u ∉ Set.Icc an bn → ψn u = 0 := fun u hu ↦ by
    have hnot : u ∉ Set.Icc (t - h n) (t + h n) := fun hmem ↦
      hu ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    dsimp only [ψn]; rw [scaledKernel_eq_zero_of_not_mem_window hK hn_pos hnot, zero_div]
  have hψn_a : ψn an = 0 := by
    have hnot : an ∉ Set.Icc (t - h n) (t + h n) := fun hmem ↦ by
      dsimp [an] at hmem; linarith [hmem.1]
    dsimp only [ψn]; rw [scaledKernel_eq_zero_of_not_mem_window hK hn_pos hnot, zero_div]
  have hψn_b : ψn bn = 0 := by
    have hnot : bn ∉ Set.Icc (t - h n) (t + h n) := fun hmem ↦ by
      dsimp [bn] at hmem; linarith [hmem.2]
    dsimp only [ψn]; rw [scaledKernel_eq_zero_of_not_mem_window hK hn_pos hnot, zero_div]
  have hMfn_nn : 0 ≤ Mfn n := by
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    dsimp [Mfn, En]; positivity
  have hf0_sub_bd : ∀ u ∈ Set.Icc an bn, |f₀ u - f₀ t| ≤ Mfn n := fun u hu ↦ by
    have ht_ab' : t ∈ Set.Icc a' b' := ⟨ha't.le, htb'.le⟩
    have hlip := hf₀_lip u (hab_sub_ab' hu) t ht_ab'
    have hdist : |u - t| ≤ 2 * h n := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h1 : L_f * |u - t| ≤ 2 * L_f * h n := by
      calc L_f * |u - t| ≤ L_f * (2 * h n) := mul_le_mul_of_nonneg_left hdist hLf
        _ = 2 * L_f * h n := by ring
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hEn_nn : 0 ≤ En n := by dsimp [En]; positivity
    exact hlip.trans (by dsimp [Mfn]; linarith)
  have hfhat_sub_bd : ∀ u ∈ Set.Icc an bn, |fhat u - f₀ t| ≤ Mfn n := fun u hu ↦ by
    have h1 := hraten.2.2 u hu
    have h2 := hf0_sub_bd u hu
    have h3 : |fhat u - f₀ t| ≤ |fhat u - f₀ u| + |f₀ u - f₀ t| := by
      rw [show fhat u - f₀ t = (fhat u - f₀ u) + (f₀ u - f₀ t) by ring]; exact abs_add_le _ _
    have hlip := hf₀_lip u (hab_sub_ab' hu) t ⟨ha't.le, htb'.le⟩
    have hdist : |u - t| ≤ 2 * h n := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h4 : L_f * |u - t| ≤ 2 * L_f * h n := by
      calc L_f * |u - t| ≤ L_f * (2 * h n) := mul_le_mul_of_nonneg_left hdist hLf
        _ = 2 * L_f * h n := by ring
    dsimp [Mfn]; linarith
  have hψ_bd_ab : ∀ u ∈ Set.Icc an bn, |ψn u| ≤ Bn n := fun u hu ↦
    hψ_bd t (h n) u hn_pos (hab_sub_01 hu)
  have hψ_lip_ab : ∀ v₁ ∈ Set.Icc an bn, ∀ v₂ ∈ Set.Icc an bn, |ψn v₁ - ψn v₂| ≤ Ln n * |v₁ - v₂| :=
    fun v₁ hv₁ v₂ hv₂ ↦
      hψ_lip t (h n) hn_pos v₁ v₂ ⟨ha0_gt.trans_le hv₁.1, hv₁.2.trans_lt hb1_lt⟩
        ⟨ha0_gt.trans_le hv₂.1, hv₂.2.trans_lt hb1_lt⟩
  have hG_eq : ∀ u v, an ≤ u → u ≤ v → v ≤ bn →
      μX.real (Set.Iic v) - μX.real (Set.Iic u) = ∫ x in u..v, g x := fun u v hau huv hvb ↦
    hG_diff u v (ha0_gt.le.trans hau) huv (hvb.trans hb1_lt.le)
  have hf0_mono_ab : MonotoneOn (fun u ↦ f₀ u - f₀ t) (Set.Icc an bn) := fun u hu v hv huv ↦ by
    dsimp only []; linarith [hf₀_mono (hab_sub_01 hu) (hab_sub_01 hv) huv]
  have hfhat_mono_ab : MonotoneOn (fun u ↦ fhat u - f₀ t) (Set.Icc an bn) := fun u _ v _ huv ↦ by
    dsimp only []; linarith [monotone_isotonicStepFun (fun j : Fin n ↦ X j.val ω)
      (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) huv]
  have hb1 := abs_emp_sub_integral_monotone_le hab hMfn_nn (div_nonneg hB_pos.le hn_pos.le)
    (by dsimp [Ln]; positivity) hg_max.le
    (by positivity : 0 ≤ (n : ℝ) ^ (-(9 / 20 : ℝ))) hf0_mono_ab hf0_sub_bd hψn_a hψn_b hψn_zero
    hψ_bd_ab hψ_lip_ab (hg_cont.mono hab_sub_01)
    (fun u hu ↦ (hg_pos u (hab_sub_01 hu)).le) (fun u hu ↦ (hg_bds u (hab_sub_01 hu)).2) hG_eq
    (by omega : 0 < n) (fun i : Fin n ↦ X i.val ω) (fun x _ ↦ hKSn x)
  have hb2 := abs_emp_sub_integral_monotone_le hab hMfn_nn (div_nonneg hB_pos.le hn_pos.le)
    (by dsimp [Ln]; positivity) hg_max.le
    (by positivity : 0 ≤ (n : ℝ) ^ (-(9 / 20 : ℝ))) hfhat_mono_ab hfhat_sub_bd hψn_a hψn_b hψn_zero
    hψ_bd_ab hψ_lip_ab (hg_cont.mono hab_sub_01)
    (fun u hu ↦ (hg_pos u (hab_sub_01 hu)).le) (fun u hu ↦ (hg_bds u (hab_sub_01 hu)).2) hG_eq
    (by omega : 0 < n) (fun i : Fin n ↦ X i.val ω) (fun x _ ↦ hKSn x)
  have hsum_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, ψn (X i.val ω) * (f₀ (X i.val ω) - fhat (X i.val ω)) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ψn (X i.val ω) * (f₀ (X i.val ω) - f₀ t)) -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ψn (X i.val ω) * (fhat (X i.val ω) - f₀ t)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint_01_eq_ab : ∀ F : ℝ → ℝ,
      (∫ u in Set.Icc (0 : ℝ) 1, ψn u * F u * g u) = ∫ u in an..bn, ψn u * F u * g u := by
    intro F
    have hind : (Set.Icc (0 : ℝ) 1).indicator (fun u ↦ ψn u * F u * g u) =
        (Set.Icc an bn).indicator (fun u ↦ ψn u * F u * g u) := by
      ext u
      by_cases hu_ab : u ∈ Set.Icc an bn
      · rw [Set.indicator_of_mem (hab_sub_01 hu_ab), Set.indicator_of_mem hu_ab]
      · rw [Set.indicator_of_notMem hu_ab]
        by_cases hu_01 : u ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hu_01, hψn_zero u hu_ab, zero_mul, zero_mul]
        · rw [Set.indicator_of_notMem hu_01]
    rw [← integral_indicator measurableSet_Icc, hind, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  have hint_diff : (∫ u in Set.Icc (0 : ℝ) 1, ψn u * (f₀ u - fhat u) * g u) =
      (∫ u in an..bn, ψn u * (f₀ u - f₀ t) * g u) -
        (∫ u in an..bn, ψn u * (fhat u - f₀ t) * g u) := by
    rw [hint_01_eq_ab (fun u ↦ f₀ u - fhat u)]
    have hψg_cont : ContinuousOn (fun u ↦ ψn u * g u) (Set.uIcc an bn) := by
      rw [Set.uIcc_of_le hab.le]
      have hψ_cont : ContinuousOn ψn (Set.Icc an bn) := by
        intro x hx; rw [Metric.continuousWithinAt_iff]; intro ε hε
        refine ⟨ε / (Ln n + 1), div_pos hε (by positivity), fun y hy hxy ↦ ?_⟩
        rw [Real.dist_eq] at hxy ⊢
        calc |ψn y - ψn x| ≤ Ln n * |y - x| := hψ_lip_ab y hy x hx
          _ ≤ (Ln n + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (Ln n + 1) * (ε / (Ln n + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
      exact hψ_cont.mul (hg_cont.mono hab_sub_01)
    have hf1_int : IntervalIntegrable (fun u ↦ ψn u * (f₀ u - f₀ t) * g u) volume an bn :=
      ((show MonotoneOn (fun u ↦ f₀ u - f₀ t) (Set.uIcc an bn) by
          rwa [Set.uIcc_of_le hab.le]).intervalIntegrable.mul_continuousOn hψg_cont).congr
        fun u _ ↦ by ring
    have hf2_int : IntervalIntegrable (fun u ↦ ψn u * (fhat u - f₀ t) * g u) volume an bn :=
      ((show MonotoneOn (fun u ↦ fhat u - f₀ t) (Set.uIcc an bn) by
          rwa [Set.uIcc_of_le hab.le]).intervalIntegrable.mul_continuousOn hψg_cont).congr
        fun u _ ↦ by ring
    rw [← intervalIntegral.integral_sub hf1_int hf2_int]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  have hsub_le : |(n : ℝ)⁻¹ * ∑ i : Fin n, ψn (X i.val ω) * (f₀ (X i.val ω) - fhat (X i.val ω)) -
        ∫ u in Set.Icc (0 : ℝ) 1, ψn u * (f₀ u - fhat u) * g u| ≤
      2 * ((n : ℝ) ^ (-(9 / 20 : ℝ)) * (6 * Bn n * Mfn n + Mfn n * Ln n * (4 * h n))) := by
    rw [hsum_eq, hint_diff, show ∀ a₁ a₂ b₁ b₂ : ℝ, (a₁ - a₂) - (b₁ - b₂) = (a₁ - b₁) - (a₂ - b₂)
      by intros; ring]
    refine (abs_sub _ _).trans ?_
    have h4 : bn - an = 4 * h n := by dsimp [an, bn]; ring
    rw [h4] at hb1 hb2
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (2 / 5 : ℝ))]
  exact mul_le_mul_of_nonneg_left hsub_le (by positivity)


end SLSEAsymptoticRemainders

end Papers.arxiv_2303_17988
