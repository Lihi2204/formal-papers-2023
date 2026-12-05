module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexander Domoshnitsky,
   John Ioannis Stavroulakis, "Semicycles and correlated asymptotics of oscillatory solutions to
   second-order delay differential equations", arXiv:2306.13228 (v1),
   https://arxiv.org/abs/2306.13228, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127875. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13228.Ascent
public import Papers.arxiv_2306_13228.WronskianCriteria

import Mathlib.Analysis.Calculus.Deriv.Add
import Papers.arxiv_2306_13228.SharpnessExamples
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Oscillatory Stability, Four-Way Asymptotic Classification, and Optimal Threshold for $p \le 0$

This module establishes boundedness and asymptotic decay of oscillatory solutions to
$x''(t) + p(t) x(t - \tau(t)) = 0$ with nonpositive coefficient $p \le 0$ when
$\tau_m(s) \sqrt{\mathrm{ess\,sup}|p|} \le \gamma$ (and decay to $0$ under strict inequality),
derives the exhaustive and mutually exclusive four-way asymptotic classification of all solutions
under $\int_0^\infty |p(t)|\,dt = \infty$ together with existence of positive monotone-decaying
solutions when $\tau_m(s) \sqrt{\mathrm{ess\,sup}|p|} \le 2 / e$, and formalizes the optimal
negative-coefficient decay threshold $\varkappa \in [\gamma, \pi] \subseteq [\sqrt{2}, \pi]$.

All declarations are proved under standard Lean axioms.

## Main declarations

- `abs_le_max_init_of_nonpos_le_gamma`: unit-normalized zero-anchored bound
  $|x(u)| \le \sup_{[\xi - \tau_m(s) - \vartheta_{\tau_m(s)}, \xi]} |x|$ for $u \ge \xi$.
- `bounded_of_oscillatory_nonpos_of_le_gamma`, `isBounded_of_oscillatory_nonpos_of_le_gamma`,
  `tendsto_zero_of_oscillatory_nonpos_of_lt_gamma`,
  `bounded_of_oscillatory_forall_nonpos_of_le_gamma`,
  `isBounded_of_oscillatory_forall_nonpos_of_le_gamma`,
  `tendsto_zero_of_oscillatory_forall_nonpos_of_lt_gamma`: boundedness under
  $\tau_m(s) \sqrt{\mathrm{ess\,sup}|p|} \le \gamma$ and convergence to $0$ under strict inequality.
- `IsNegCoeffOscillatoryDecay`, `IsNegCoeffMonotoneDecay`, `IsNegCoeffTendstoAtTop`,
  `IsNegCoeffTendstoAtBot`, `negCoeff_asymptotic_classification`,
  `negCoeff_forall_asymptotic_classification`, `exists_negCoeffMonotoneDecay_of_le_two_div_exp`,
  `exists_negCoeffMonotoneDecay_forall_of_le_two_div_exp`: exhaustive and mutually exclusive
  four-way asymptotic classification and $2 / e$ monotone-decay existence.
- `IsNegCoeffDecayThreshold`, `optimalNegCoeffDecayConstant`,
  `isNegCoeffDecayThreshold_criticalDelayGamma`, `not_isNegCoeffDecayThreshold_of_pi_lt`,
  `isGreatest_optimalNegCoeffDecayConstant`, `criticalDelayGamma_le_optimalNegCoeffDecayConstant`,
  `sqrt_two_le_optimalNegCoeffDecayConstant`, `optimalNegCoeffDecayConstant_le_pi`,
  `optimalNegCoeffDecayConstant_bounds`: optimal negative-coefficient decay constant $\varkappa$
  and enclosure $\sqrt{2} \le \gamma \le \varkappa \le \pi$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.13228v1`):

- `\label{Theorem3.14}`, `\label{10.34}`, `\label{9.47}` (`main.tex:1291–1405`):
  `abs_le_max_init_of_nonpos_le_gamma`, `bounded_of_oscillatory_nonpos_of_le_gamma`,
  `isBounded_of_oscillatory_nonpos_of_le_gamma`, `tendsto_zero_of_oscillatory_nonpos_of_lt_gamma`.
- Corollary 22 (`main.tex:1407–1450`): `IsNegCoeffOscillatoryDecay`, `IsNegCoeffMonotoneDecay`,
  `IsNegCoeffTendstoAtTop`, `IsNegCoeffTendstoAtBot`, `negCoeff_asymptotic_classification`,
  `exists_negCoeffMonotoneDecay_of_le_two_div_exp`.
- Problem 26 (`main.tex:1621–1633`): `IsNegCoeffDecayThreshold`, `optimalNegCoeffDecayConstant`,
  `isGreatest_optimalNegCoeffDecayConstant`, `optimalNegCoeffDecayConstant_bounds`.
-/

public section

namespace Papers.arxiv_2306_13228

open Filter Function MeasureTheory Set
open scoped NNReal Topology

/-! ### Private Volterra breakout, scaling, and coefficient-truncation helpers -/

private lemma eq_zero_of_zero_window {p τ x : ℝ → ℝ} {s Δ ξ u : ℝ}
    (hΔ : 0 ≤ Δ) (hx : IsDelayEqSolFrom p τ x s) (hτ : maxDelay τ s ≤ Δ)
    (hξ : s + delayFirstZero Δ ≤ ξ)
    (hzero : ∀ t ∈ Icc (ξ - Δ - delayFirstZero Δ) ξ, x t = 0) (hu : ξ ≤ u) :
    x u = 0 := by
  set θ := delayFirstZero Δ
  have hθ_pos : 0 < θ := (Real.sqrt_pos.mpr (by norm_num)).trans_le (sqrt_two_le_delayFirstZero hΔ)
  have hsξ : s ≤ ξ := by linarith
  have hτs_nn := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s
  have hτξ_nn := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg ξ
  have hτξ_le : maxDelay τ ξ ≤ Δ :=
    (maxDelay_anti hx.memLp_delay hx.delay_nonneg hsξ).trans hτ
  have hs₀_lt_ξ : s - maxDelay τ s < ξ := by linarith
  have hx_ξ : IsDelayEqSolFrom p τ x ξ := hx.mono hsξ
  have h_init : EqOn x (fun _ ↦ 0) (Icc (ξ - maxDelay τ ξ) ξ) := fun t ht ↦
    hzero t ⟨by linarith [ht.1], ht.2⟩
  have hd_two : HasDerivAt x (deriv x ξ) ξ :=
    (hx.derivWithin_eq_deriv_of_gt hs₀_lt_ξ) ▸ hx.hasDerivAt_of_gt hs₀_lt_ξ
  have hd_lt1 : HasDerivWithinAt x (deriv x ξ) (Iio ξ) ξ := hd_two.hasDerivWithinAt
  have hd_lt0 : HasDerivWithinAt x 0 (Iio ξ) ξ :=
    ((hasDerivAt_const ξ (0 : ℝ)).hasDerivWithinAt (s := Iio ξ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith : ξ - θ < ξ)) fun q hq ↦
        hzero q ⟨by linarith [hq.1], hq.2.le⟩)
      (hzero ξ ⟨by linarith, le_rfl⟩)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : ξ ∉ Iio ξ)] at hd_lt1 hd_lt0
  have hdξ0 : deriv x ξ = 0 := tendsto_nhds_unique hd_lt1 hd_lt0
  have hdw_ξ : derivWithin x (Ici (ξ - maxDelay τ ξ)) ξ =
      derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici (ξ - maxDelay τ ξ)) ξ := by
    have h1 := (hd_two.hasDerivWithinAt (s := Ici (ξ - maxDelay τ ξ))).derivWithin
      (uniqueDiffOn_Ici _ ξ (mem_Ici.mpr (sub_le_self ξ hτξ_nn)))
    have h2 := (hasDerivWithinAt_const ξ (Ici (ξ - maxDelay τ ξ)) (0 : ℝ)).derivWithin
      (uniqueDiffOn_Ici _ ξ (mem_Ici.mpr (sub_le_self ξ hτξ_nn)))
    rw [h1, h2, hdξ0]
  exact hx_ξ.eqOn_of_eqOn_init
    (isDelayEqSolFrom_zero hx.memLp_p hx.memLp_delay hx.delay_nonneg ξ) h_init hdw_ξ
    (mem_Ici.mpr ((sub_le_self ξ hτξ_nn).trans hu))

private lemma false_of_pos_semicycle_gt_delay {p τ y : ℝ → ℝ} {s Δ a b w : ℝ}
    (hΔ : 0 ≤ Δ) (hy : IsDelayEqSolFrom p τ y s)
    (hp_np : ∀ᵐ t ∂volume.restrict (Ici s), p t ≤ 0) (hτ : maxDelay τ s ≤ Δ)
    (hsa : s ≤ a) (hw : w ∈ Ioo a b) (hyb : y b = 0)
    (hy_nn : ∀ t ∈ Icc a b, 0 ≤ y t) (hyw_pos : 0 < y w) (hdyw : deriv y w = 0)
    (hΔ_lt : Δ < w - a) : False := by
  have hτs_nn := maxDelay_nonneg hy.memLp_delay hy.delay_nonneg s
  have hτw_nn := maxDelay_nonneg hy.memLp_delay hy.delay_nonneg w
  have hs₀_lt_w : s - maxDelay τ s < w := by linarith [hw.1]
  have hy_w : IsDelayEqSolFrom p τ y w := hy.mono (hsa.trans hw.1.le)
  have hd_two : HasDerivAt y 0 w :=
    hdyw ▸ (hy.derivWithin_eq_deriv_of_gt hs₀_lt_w) ▸ hy.hasDerivAt_of_gt hs₀_lt_w
  have hdw0 : derivWithin y (Ici (w - maxDelay τ w)) w = 0 :=
    (hd_two.hasDerivWithinAt (s := Ici (w - maxDelay τ w))).derivWithin
      (uniqueDiffOn_Ici _ w (mem_Ici.mpr (sub_le_self w hτw_nn)))
  have hvol := hy_w.eq_add_mul_sub_integral hw.2.le
  rw [hyb, hdw0, zero_mul, add_zero] at hvol
  have hae_sub : Icc w b ⊆ Ici s := fun r hr ↦ hsa.trans (hw.1.le.trans hr.1)
  have hae_τ : ∀ᵐ r ∂volume.restrict (Icc w b), τ r ≤ Δ :=
    ae_restrict_of_ae_restrict_of_subset hae_sub
      ((maxDelay_le_iff hy.memLp_delay hy.delay_nonneg hΔ).mp hτ)
  have hae_p : ∀ᵐ r ∂volume.restrict (Icc w b), p r ≤ 0 :=
    ae_restrict_of_ae_restrict_of_subset hae_sub hp_np
  have hint_nn : 0 ≤ ∫ r in w..b, -((b - r) * p r * y (r - τ r)) := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hw.2.le ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_p, hae_τ] with r hr hpr hτr
    have hdel_mem : r - τ r ∈ Icc a b :=
      ⟨by linarith [hr.1], by linarith [hr.2, hy.delay_nonneg r]⟩
    have hprod_np : (b - r) * p r * y (r - τ r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.2) hpr) (hy_nn _ hdel_mem)
    change (0 : ℝ) ≤ -((b - r) * p r * y (r - τ r)); linarith
  rw [intervalIntegral.integral_neg] at hint_nn
  linarith

private lemma abs_le_inv_rho_mul_max_init {p τ x : ℝ → ℝ} {s ρ ξ u : ℝ}
    (hρ : 1 ≤ ρ) (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hp_le : essSup (fun t ↦ |p t|) volume ≤ 1)
    (hp_np : ∀ᵐ t ∂volume.restrict (Ici s), p t ≤ 0)
    (hΨ : maxDelay τ s ≤ ascentPsi ρ (maxDelay τ s))
    (hξ : s + delayFirstZero (maxDelay τ s) ≤ ξ) (hxξ : x ξ = 0) (hu : ξ ≤ u) :
    |x u| ≤ (1 / ρ) *
      sSup ((fun t ↦ |x t|) '' Icc (ξ - maxDelay τ s - delayFirstZero (maxDelay τ s)) ξ) := by
  set Δ := maxDelay τ s
  have hΔ : 0 ≤ Δ := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s
  set θ := delayFirstZero Δ
  have hθ_pos : 0 < θ := (Real.sqrt_pos.mpr (by norm_num)).trans_le (sqrt_two_le_delayFirstZero hΔ)
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hsξ : s ≤ ξ := by linarith
  have hcont_s : ContinuousOn x (Ici s) :=
    hx.continuousOn.mono (Ici_subset_Ici.mpr (sub_le_self s hΔ))
  set I₀ := Icc (ξ - Δ - θ) ξ
  have hI₀_ne : I₀.Nonempty := nonempty_Icc.mpr (by linarith)
  have hI₀_bdd : BddAbove ((fun t ↦ |x t|) '' I₀) :=
    (isCompact_Icc.image_of_continuousOn
      (hx.continuousOn.abs.mono fun t ht ↦ mem_Ici.mpr (by linarith [ht.1]))).bddAbove
  set M₀ := sSup ((fun t ↦ |x t|) '' I₀)
  have hM₀_nn : 0 ≤ M₀ := by
    have : |x ξ| ≤ M₀ := le_csSup hI₀_bdd ⟨ξ, ⟨by linarith, le_rfl⟩, rfl⟩
    simpa [hxξ] using this
  rcases hM₀_nn.eq_or_lt with hM₀_zero | hM₀_pos
  · have hzero : ∀ t ∈ I₀, x t = 0 := fun t ht ↦
      abs_nonpos_iff.mp ((le_csSup hI₀_bdd ⟨t, ht, rfl⟩).trans hM₀_zero.symm.le)
    rw [eq_zero_of_zero_window hΔ hx le_rfl hξ hzero hu, abs_zero, ← hM₀_zero, mul_zero]
  · by_contra! hgt
    have hthr_pos : 0 < (1 / ρ) * M₀ := mul_pos (one_div_pos.mpr hρ_pos) hM₀_pos
    let S := {t ∈ Icc ξ u | (1 / ρ) * M₀ < |x t|}
    have hS_ne : S.Nonempty := ⟨u, ⟨hu, le_rfl⟩, hgt⟩
    have hS_bdd : BddBelow S := ⟨ξ, fun t ht ↦ ht.1.1⟩
    set ψ := sInf S
    have hξψ : ξ ≤ ψ := le_csInf hS_ne fun t ht ↦ ht.1.1
    have hψu : ψ ≤ u := csInf_le hS_bdd ⟨⟨hu, le_rfl⟩, hgt⟩
    have hψ_ge : (1 / ρ) * M₀ ≤ |x ψ| := by
      by_contra! hlt_ψ
      have hcont_ψ : ContinuousAt (fun t ↦ |x t|) ψ :=
        (hx.continuousOn.continuousAt (Ici_mem_nhds (by linarith))).abs
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousAt_iff.mp hcont_ψ ((1 / ρ) * M₀ - |x ψ|) (by linarith)
      obtain ⟨u₁, hu₁S, hu₁_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right ψ hδ_pos)
      have hψ_u₁ : ψ ≤ u₁ := csInf_le hS_bdd hu₁S
      have hdist : dist u₁ ψ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hψ_u₁)]; linarith
      have hd_val := hδ hdist
      rw [Real.dist_eq] at hd_val
      linarith [(abs_lt.mp hd_val).2, hu₁S.2]
    have hxψ_ne : x ψ ≠ 0 := abs_pos.mp (hthr_pos.trans_le hψ_ge)
    have hξ_lt_ψ : ξ < ψ := hξψ.lt_of_ne fun heq ↦ hxψ_ne (heq ▸ hxξ)
    obtain ⟨a, b, hξa, hψ_ioo, hsem⟩ :=
      exists_isSemicycleFrom_of_ne_zero hcont_s hosc hsξ hxξ hξ_lt_ψ hxψ_ne
    obtain ⟨u₁, hu₁S, hu₁_lt_b⟩ := exists_lt_of_csInf_lt hS_ne hψ_ioo.2
    have hu₁_ab : u₁ ∈ Icc a b := ⟨(hψ_ioo.1.trans_le (csInf_le hS_bdd hu₁S)).le, hu₁_lt_b.le⟩
    have hs₀_lt_a : s - Δ < a := by linarith
    have hcont_ab : ContinuousOn x (Icc a b) :=
      hx.continuousOn.mono fun t ht ↦ mem_Ici.mpr (hs₀_lt_a.le.trans ht.1)
    have hdiff_ab : ∀ t ∈ Ioo a b, DifferentiableAt ℝ x t := fun t ht ↦
      (hx.hasDerivAt_of_gt (hs₀_lt_a.trans ht.1)).differentiableAt
    obtain ⟨w, hw_ioo, hw_sup, _, _, hw_deriv⟩ := hsem.exists_first_extremum hcont_ab hdiff_ab
    set M₁ := sSup ((fun t ↦ |x t|) '' Icc a b)
    have hM₁_bdd : BddAbove ((fun t ↦ |x t|) '' Icc a b) :=
      (isCompact_Icc.image_of_continuousOn hcont_ab.abs).bddAbove
    have hM₁_gt : (1 / ρ) * M₀ < M₁ := hu₁S.2.trans_le (le_csSup hM₁_bdd ⟨u₁, hu₁_ab, rfl⟩)
    have hM₁_pos : 0 < M₁ := hthr_pos.trans hM₁_gt
    have hratio_lt : M₀ / M₁ < ρ := by
      rw [div_lt_iff₀ hM₁_pos]
      have hm := mul_lt_mul_of_pos_left hM₁_gt hρ_pos
      rwa [← mul_assoc, mul_one_div_cancel hρ_pos.ne', one_mul] at hm
    have h_hist_a : ∀ t ∈ Icc (a - Δ - θ) a, |x t| ≤ M₀ := fun t ht ↦ by
      rcases le_or_gt t ξ with htξ | hξt
      · exact le_csSup hI₀_bdd ⟨t, ⟨by linarith [ht.1], htξ⟩, rfl⟩
      · have ht_not_S : ¬ (1 / ρ) * M₀ < |x t| := fun hlt_t ↦
          (ht.2.trans_lt hψ_ioo.1).not_ge (csInf_le hS_bdd ⟨⟨hξt.le, ht.2.trans
            (hψ_ioo.1.le.trans hψu)⟩, hlt_t⟩)
        have hinv_le1 : 1 / ρ ≤ 1 := div_le_self zero_le_one hρ
        exact (not_lt.mp ht_not_S).trans (mul_le_of_le_one_left hM₀_pos.le hinv_le1)
    have hΨ_le_wa : ascentPsi (M₀ / M₁) Δ ≤ w - a :=
      ascentPsi_le_sub_of_isSemicycleFrom hΔ hx (hξ.trans hξa) hp_le le_rfl hsem h_hist_a
        (Ioo_subset_Icc_self hw_ioo) hw_sup
    have hΔ_lt_wa : Δ < w - a := by
      rcases hΔ.eq_or_lt with hΔ_zero | hΔ_pos
      · linarith [hw_ioo.1, hΔ_zero]
      · exact (hΨ.trans_lt (strictAntiOn_ascentPsi_rho hΔ_pos (div_pos hM₀_pos hM₁_pos)
          hρ_pos hratio_lt)).trans_le hΨ_le_wa
    rcases hsem.pos_or_neg hcont_ab with hpos | hneg
    · have hx_nn : ∀ t ∈ Icc a b, 0 ≤ x t := fun t ht ↦ by
        rcases ht.1.eq_or_lt with rfl | ha_lt
        · simp [hsem.eq_zero_left]
        · rcases ht.2.eq_or_lt with rfl | hlt_b
          · simp [hsem.eq_zero_right]
          · exact (hpos t ⟨ha_lt, hlt_b⟩).le
      exact false_of_pos_semicycle_gt_delay hΔ hx hp_np le_rfl hsem.le hw_ioo hsem.eq_zero_right
        hx_nn (hpos w hw_ioo) hw_deriv hΔ_lt_wa
    · have hnx_nn : ∀ t ∈ Icc a b, 0 ≤ -x t := fun t ht ↦ by
        rcases ht.1.eq_or_lt with rfl | ha_lt
        · simp [hsem.eq_zero_left]
        · rcases ht.2.eq_or_lt with rfl | hlt_b
          · simp [hsem.eq_zero_right]
          · exact neg_nonneg.mpr (hneg t ⟨ha_lt, hlt_b⟩).le
      have hdnx : deriv (fun t ↦ -x t) w = 0 :=
        ((hdiff_ab w hw_ioo).hasDerivAt.neg.deriv).trans (by simp [hw_deriv])
      exact false_of_pos_semicycle_gt_delay hΔ hx.neg hp_np le_rfl hsem.le hw_ioo
        hsem.neg.eq_zero_right hnx_nn (neg_pos.mpr (hneg w hw_ioo)) hdnx hΔ_lt_wa

private lemma eq_zero_of_oscillatory_essSup_zero {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hP0 : essSup (fun t ↦ |p t|) volume = 0) :
    ∀ t ≥ s, x t = 0 := by
  have hp_ae : ∀ᵐ r ∂volume, p r = 0 := (essSup_abs_eq_zero_iff hx.memLp_p).mp hP0
  set v₀ := derivWithin x (Ici (s - maxDelay τ s)) s
  have hlin : ∀ t ≥ s, x t = x s + v₀ * (t - s) := fun t ht ↦ by
    have hvol := hx.eq_add_mul_sub_integral ht
    have hint0 : (∫ r in s..t, (t - r) * p r * x (r - τ r)) = ∫ _ in s..t, (0 : ℝ) :=
      intervalIntegral.integral_congr_ae (hp_ae.mono fun r hr _ ↦ by simp [hr])
    rw [hint0, intervalIntegral.integral_zero, sub_zero] at hvol
    exact hvol
  obtain ⟨t₁, ht₁, hxt₁⟩ := (isOscillatoryFrom_iff x s).mp hosc s le_rfl
  obtain ⟨t₂, ht₂, hxt₂⟩ := (isOscillatoryFrom_iff x s).mp hosc (t₁ + 1) (by linarith)
  have heq₁ := (hlin t₁ ht₁).symm.trans hxt₁
  have heq₂ := (hlin t₂ (by linarith)).symm.trans hxt₂
  have hv₀_mul : v₀ * (t₂ - t₁) = 0 := by linarith
  have hv₀ : v₀ = 0 := (mul_eq_zero.mp hv₀_mul).resolve_right (by linarith)
  have hxs : x s = 0 := by rw [hv₀, zero_mul, add_zero] at heq₁; exact heq₁
  exact fun t ht ↦ by rw [hlin t ht, hxs, hv₀, zero_mul, add_zero]

private lemma bounded_on_init_of_bounded_from {p τ x : ℝ → ℝ} {s s' C₁ : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hss' : s ≤ s') (hC₁ : ∀ t ≥ s', |x t| ≤ C₁) :
    ∃ C, ∀ t ≥ s - maxDelay τ s, |x t| ≤ C := by
  set s₀ := s - maxDelay τ s
  have hs₀s' : s₀ ≤ s' :=
    (sub_le_self s (maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s)).trans hss'
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs₀s')
    (hx.continuousOn.abs.mono Icc_subset_Ici_self)
  refine ⟨max |x t₀| C₁, fun t ht ↦ ?_⟩
  rcases le_or_gt t s' with hle | hgt
  · exact (hmax ⟨ht, hle⟩).trans (le_max_left _ _)
  · exact (hC₁ t hgt.le).trans (le_max_right _ _)

private lemma ae_scale_nonpos {p : ℝ → ℝ} {s k : ℝ} (hk : 0 < k)
    (hp_np : ∀ᵐ t ∂volume.restrict (Ici s), p t ≤ 0) :
    ∀ᵐ t ∂volume.restrict (Ici (s / k)), k ^ 2 * p (k * t) ≤ 0 := by
  have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ k * t) volume volume := by
    simpa [smul_eq_mul] using Measure.quasiMeasurePreserving_add_smul volume (0 : ℝ) hk.ne'
  have hp_all := hqmp.ae ((ae_restrict_iff' measurableSet_Ici).mp hp_np)
  filter_upwards [ae_restrict_mem measurableSet_Ici,
    ae_restrict_of_ae hp_all] with t ht hpt
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) (hpt ((div_le_iff₀' hk).mp ht))

/-! ### Theorem 5: Oscillatory stability and decay for nonpositive coefficient -/

/-- **Unit-normalized zero-anchored bound**: if $x$ is an oscillatory solution of
$x''(t) + p(t) x(t - \tau(t)) = 0$ from $s$ with
$\mathrm{ess\,sup}_{t \in \mathbb{R}} |p(t)| \le 1$, $p(t) \le 0$ a.e. on $[s, +\infty)$,
$\tau_m(s) \le \gamma$, and $x(\xi) = 0$ at $\xi \ge s + \vartheta_{\tau_m(s)}$, then
$|x(u)| \le \sup_{t \in [\xi - \tau_m(s) - \vartheta_{\tau_m(s)}, \xi]} |x(t)|$ for all
$u \ge \xi$. -/
theorem abs_le_max_init_of_nonpos_le_gamma {p τ x : ℝ → ℝ} {s ξ : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hp_le : essSup (fun t ↦ |p t|) volume ≤ 1)
    (hp_np : ∀ᵐ t ∂volume.restrict (Ici s), p t ≤ 0)
    (hτ : maxDelay τ s ≤ criticalDelayGamma)
    (hξ : s + delayFirstZero (maxDelay τ s) ≤ ξ) (hxξ : x ξ = 0) :
    ∀ u ≥ ξ, |x u| ≤
      sSup ((fun t ↦ |x t|) '' Icc (ξ - maxDelay τ s - delayFirstZero (maxDelay τ s)) ξ) := by
  have hΔ_nn : 0 ≤ maxDelay τ s := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s
  have hΨ : maxDelay τ s ≤ ascentPsi 1 (maxDelay τ s) :=
    hτ.trans (ascentPsi_one_criticalDelayGamma ▸
      antitoneOn_ascentPsi_delay zero_lt_one hΔ_nn criticalDelayGamma_nonneg hτ)
  intro u hu
  simpa using abs_le_inv_rho_mul_max_init le_rfl hx hosc hp_le hp_np hΨ hξ hxξ hu

/-- If $x$ is an oscillatory solution of $x''(t) + p(t) x(t - \tau(t)) = 0$ from $s$ with
$p(t) \le 0$ a.e. on $[s, +\infty)$ and
$\tau_m(s) \sqrt{\mathrm{ess\,sup}_{t \in \mathbb{R}} |p(t)|} \le \gamma$, then $x$ is bounded on
$[s - \tau_m(s), +\infty)$. -/
theorem bounded_of_oscillatory_nonpos_of_le_gamma {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hp_np : ∀ᵐ t ∂volume.restrict (Ici s), p t ≤ 0)
    (hγ : maxDelay τ s * Real.sqrt (essSup (fun t ↦ |p t|) volume) ≤ criticalDelayGamma) :
    ∃ C, ∀ t ≥ s - maxDelay τ s, |x t| ≤ C := by
  set P := essSup (fun t ↦ |p t|) volume
  rcases (essSup_abs_nonneg hx.memLp_p).eq_or_lt with hP0 | hP_pos
  · exact bounded_on_init_of_bounded_from hx le_rfl fun t ht ↦ by
      rw [eq_zero_of_oscillatory_essSup_zero hx hosc hP0.symm t ht, abs_zero]
  · have hrtP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
    set k := 1 / Real.sqrt P
    have hk : 0 < k := one_div_pos.mpr hrtP
    let ps : ℝ → ℝ := fun t ↦ k ^ 2 * p (k * t)
    let τs : ℝ → ℝ := fun t ↦ (1 / k) * τ (k * t)
    let ys : ℝ → ℝ := fun t ↦ x (k * t)
    have hys : IsDelayEqSolFrom ps τs ys (s / k) := hx.comp_mul_left hk
    have hys_osc : IsOscillatoryFrom ys (s / k) := hosc.comp_mul_left hk
    have hps_le : essSup (fun t ↦ |ps t|) volume ≤ 1 := by
      rw [essSup_abs_scale p hk]
      have : k ^ 2 * P = 1 := by
        dsimp [k]; rw [div_pow, one_pow, Real.sq_sqrt hP_pos.le, one_div_mul_cancel hP_pos.ne']
      exact this.le
    have hmax_s : maxDelay τs (s / k) = maxDelay τ s * Real.sqrt P := by
      rw [maxDelay_scale τ hk s]; dsimp [k]; rw [one_div_one_div, mul_comm]
    have hτs_le : maxDelay τs (s / k) ≤ criticalDelayGamma := hmax_s.trans_le hγ
    have hΔs_nn : 0 ≤ maxDelay τs (s / k) :=
      maxDelay_nonneg hys.memLp_delay hys.delay_nonneg (s / k)
    obtain ⟨ξ, hξ_ge, hyξ⟩ := (isOscillatoryFrom_iff ys (s / k)).mp hys_osc
      (s / k + delayFirstZero (maxDelay τs (s / k)))
      (le_add_of_nonneg_right (delayFirstZero_nonneg hΔs_nn))
    have hub := abs_le_max_init_of_nonpos_le_gamma hys hys_osc hps_le
      (ae_scale_nonpos hk hp_np) hτs_le hξ_ge hyξ
    set C₁ := sSup ((fun t ↦ |ys t|) ''
      Icc (ξ - maxDelay τs (s / k) - delayFirstZero (maxDelay τs (s / k))) ξ)
    have hs_kξ : s ≤ k * ξ := by
      have : s / k ≤ ξ :=
        (le_add_of_nonneg_right (delayFirstZero_nonneg hΔs_nn)).trans hξ_ge
      exact (div_le_iff₀' hk).mp this
    refine bounded_on_init_of_bounded_from (C₁ := C₁) hx hs_kξ fun t ht ↦ ?_
    have htk : ξ ≤ t / k := (le_div_iff₀' hk).mpr ht
    simpa [ys, mul_div_cancel₀ _ hk.ne'] using hub (t / k) htk

/-- Metric-boundedness form: under $p(t) \le 0$ a.e. on $[s, +\infty)$ and
$\tau_m(s) \sqrt{\mathrm{ess\,sup}_{t \in \mathbb{R}} |p(t)|} \le \gamma$, the image
$x([s - \tau_m(s), +\infty))$ of any oscillatory solution is bounded. -/
theorem isBounded_of_oscillatory_nonpos_of_le_gamma {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hp_np : ∀ᵐ t ∂volume.restrict (Ici s), p t ≤ 0)
    (hγ : maxDelay τ s * Real.sqrt (essSup (fun t ↦ |p t|) volume) ≤ criticalDelayGamma) :
    Bornology.IsBounded (x '' Ici (s - maxDelay τ s)) := by
  obtain ⟨C, hC⟩ := bounded_of_oscillatory_nonpos_of_le_gamma hx hosc hp_np hγ
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨C, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hC t ht

private lemma tendsto_zero_unit_of_lt_gamma {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hp_le : essSup (fun t ↦ |p t|) volume ≤ 1)
    (hp_np : ∀ᵐ t ∂volume.restrict (Ici s), p t ≤ 0)
    (hτ : maxDelay τ s < criticalDelayGamma) :
    Tendsto x atTop (𝓝 0) := by
  set Δ := maxDelay τ s
  have hΔ_nn : 0 ≤ Δ := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s
  set θ := delayFirstZero Δ
  have hθ_nn : 0 ≤ θ := delayFirstZero_nonneg hΔ_nn
  have hlt_Ψ : Δ < ascentPsi 1 Δ := lt_ascentPsi_one_of_lt_criticalDelayGamma hΔ_nn hτ
  have hcont_1 : ContinuousAt (fun ρ ↦ ascentPsi ρ Δ) 1 :=
    (continuousOn_ascentPsi_rho hΔ_nn).continuousAt (Ioi_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hcont_1 ((ascentPsi 1 Δ - Δ) / 2) (by linarith)
  set ρ := 1 + δ / 2
  have hρ_gt1 : 1 < ρ := by dsimp [ρ]; linarith
  have hΨ_ge : Δ ≤ ascentPsi ρ Δ := by
    have hd : dist ρ 1 < δ := by
      rw [Real.dist_eq]; dsimp [ρ]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith
    have hval := hδ hd; rw [Real.dist_eq] at hval
    linarith [(abs_lt.mp hval).1]
  obtain ⟨ξ₀, hξ₀_ge, hxξ₀⟩ := (isOscillatoryFrom_iff x s).mp hosc (s + θ)
    (le_add_of_nonneg_right hθ_nn)
  set C₀ := sSup ((fun t ↦ |x t|) '' Icc (ξ₀ - Δ - θ) ξ₀)
  have hC₀_nn : 0 ≤ C₀ := by
    have hbdd : BddAbove ((fun t ↦ |x t|) '' Icc (ξ₀ - Δ - θ) ξ₀) :=
      (isCompact_Icc.image_of_continuousOn
        (hx.continuousOn.abs.mono fun t ht ↦ mem_Ici.mpr (by linarith [ht.1, hξ₀_ge]))).bddAbove
    have : |x ξ₀| ≤ C₀ := le_csSup hbdd ⟨ξ₀, ⟨by linarith, le_rfl⟩, rfl⟩
    simpa [hxξ₀] using this
  have hstep : ∀ n : ℕ, ∃ ζ ≥ s + θ, x ζ = 0 ∧ ∀ u ≥ ζ, |x u| ≤ (1 / ρ) ^ n * C₀ := by
    intro n; induction n with
    | zero =>
      refine ⟨ξ₀, hξ₀_ge, hxξ₀, fun u hu ↦ ?_⟩
      simpa using abs_le_max_init_of_nonpos_le_gamma hx hosc hp_le hp_np hτ.le hξ₀_ge hxξ₀ u hu
    | succ n ih =>
      obtain ⟨ζ, hζ_ge, hxζ, hζ_ub⟩ := ih
      obtain ⟨ζ', hζ'_ge, hxζ'⟩ := (isOscillatoryFrom_iff x s).mp hosc (ζ + Δ + θ) (by linarith)
      refine ⟨ζ', by linarith, hxζ', fun u hu ↦ ?_⟩
      have hsup_le : sSup ((fun t ↦ |x t|) '' Icc (ζ' - Δ - θ) ζ') ≤ (1 / ρ) ^ n * C₀ := by
        refine csSup_le ((nonempty_Icc.mpr (by linarith)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        exact hζ_ub t (by linarith [ht.1])
      have h1 := abs_le_inv_rho_mul_max_init hρ_gt1.le hx hosc hp_le hp_np hΨ_ge
        (by linarith) hxζ' hu
      calc
        |x u| ≤ (1 / ρ) * sSup ((fun t ↦ |x t|) '' Icc (ζ' - Δ - θ) ζ') := h1
        _ ≤ (1 / ρ) * ((1 / ρ) ^ n * C₀) :=
          mul_le_mul_of_nonneg_left hsup_le (by positivity)
        _ = (1 / ρ) ^ (n + 1) * C₀ := by rw [pow_succ']; ring
  have hinv_nn : 0 ≤ 1 / ρ := by positivity
  have hinv_lt1 : 1 / ρ < 1 := (div_lt_one (zero_lt_one.trans hρ_gt1)).mpr hρ_gt1
  have htend_pow : Tendsto (fun n : ℕ ↦ (1 / ρ) ^ n * C₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt1).mul_const C₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := (htend_pow.eventually (gt_mem_nhds hε)).exists
  obtain ⟨ζ, _, _, hζ⟩ := hstep n
  refine ⟨ζ, fun u hu ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (hζ u hu).trans_lt hn

/-- If $x$ is an oscillatory solution of $x''(t) + p(t) x(t - \tau(t)) = 0$ from $s$ with
$p(t) \le 0$ a.e. on $[s, +\infty)$ and
$\tau_m(s) \sqrt{\mathrm{ess\,sup}_{t \in \mathbb{R}} |p(t)|} < \gamma$, then
$\lim_{t \to \infty} x(t) = 0$. -/
theorem tendsto_zero_of_oscillatory_nonpos_of_lt_gamma {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hp_np : ∀ᵐ t ∂volume.restrict (Ici s), p t ≤ 0)
    (hγ : maxDelay τ s * Real.sqrt (essSup (fun t ↦ |p t|) volume) < criticalDelayGamma) :
    Tendsto x atTop (𝓝 0) := by
  set P := essSup (fun t ↦ |p t|) volume
  rcases (essSup_abs_nonneg hx.memLp_p).eq_or_lt with hP0 | hP_pos
  · exact tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨s, fun t ht ↦ (eq_zero_of_oscillatory_essSup_zero hx hosc hP0.symm t ht).symm⟩)
  · have hrtP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
    set k := 1 / Real.sqrt P
    have hk : 0 < k := one_div_pos.mpr hrtP
    let ps : ℝ → ℝ := fun t ↦ k ^ 2 * p (k * t)
    let τs : ℝ → ℝ := fun t ↦ (1 / k) * τ (k * t)
    let ys : ℝ → ℝ := fun t ↦ x (k * t)
    have hys : IsDelayEqSolFrom ps τs ys (s / k) := hx.comp_mul_left hk
    have hps_le : essSup (fun t ↦ |ps t|) volume ≤ 1 := by
      rw [essSup_abs_scale p hk]
      have : k ^ 2 * P = 1 := by
        dsimp [k]; rw [div_pow, one_pow, Real.sq_sqrt hP_pos.le, one_div_mul_cancel hP_pos.ne']
      exact this.le
    have hmax_s : maxDelay τs (s / k) = maxDelay τ s * Real.sqrt P := by
      rw [maxDelay_scale τ hk s]; dsimp [k]; rw [one_div_one_div, mul_comm]
    have htend_y := tendsto_zero_unit_of_lt_gamma hys (hosc.comp_mul_left hk) hps_le
      (ae_scale_nonpos hk hp_np) (hmax_s.trans_lt hγ)
    exact (htend_y.comp (tendsto_id.const_mul_atTop' (one_div_pos.mpr hk))).congr fun u ↦ by
      dsimp [ys]; rw [← mul_assoc, mul_one_div_cancel hk.ne', one_mul]

/-- Global-`p ≤ 0` specialization of `bounded_of_oscillatory_nonpos_of_le_gamma`. -/
theorem bounded_of_oscillatory_forall_nonpos_of_le_gamma {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s) (hp_np : ∀ t, p t ≤ 0)
    (hγ : maxDelay τ s * Real.sqrt (essSup (fun t ↦ |p t|) volume) ≤ criticalDelayGamma) :
    ∃ C, ∀ t ≥ s - maxDelay τ s, |x t| ≤ C :=
  bounded_of_oscillatory_nonpos_of_le_gamma hx hosc (.of_forall hp_np) hγ

/-- Global-`p ≤ 0` specialization of `isBounded_of_oscillatory_nonpos_of_le_gamma`. -/
theorem isBounded_of_oscillatory_forall_nonpos_of_le_gamma {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s) (hp_np : ∀ t, p t ≤ 0)
    (hγ : maxDelay τ s * Real.sqrt (essSup (fun t ↦ |p t|) volume) ≤ criticalDelayGamma) :
    Bornology.IsBounded (x '' Ici (s - maxDelay τ s)) :=
  isBounded_of_oscillatory_nonpos_of_le_gamma hx hosc (.of_forall hp_np) hγ

/-- Global-`p ≤ 0` specialization of `tendsto_zero_of_oscillatory_nonpos_of_lt_gamma`. -/
theorem tendsto_zero_of_oscillatory_forall_nonpos_of_lt_gamma {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s) (hp_np : ∀ t, p t ≤ 0)
    (hγ : maxDelay τ s * Real.sqrt (essSup (fun t ↦ |p t|) volume) < criticalDelayGamma) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_oscillatory_nonpos_of_lt_gamma hx hosc (.of_forall hp_np) hγ

/-! ### Corollary 4: Exhaustive and mutually exclusive four-way asymptotic classification -/

/-- Oscillatory decay regime: $x$ is oscillatory from $s$ and $\lim_{t \to \infty} x(t) = 0$. -/
def IsNegCoeffOscillatoryDecay (x : ℝ → ℝ) (s : ℝ) : Prop :=
  IsOscillatoryFrom x s ∧ Tendsto x atTop (𝓝 0)

/-- Explicit definition of `IsNegCoeffOscillatoryDecay`. -/
theorem isNegCoeffOscillatoryDecay_def (x : ℝ → ℝ) (s : ℝ) :
    IsNegCoeffOscillatoryDecay x s = (IsOscillatoryFrom x s ∧ Tendsto x atTop (𝓝 0)) := by rfl

/-- Simp characterization of `IsNegCoeffOscillatoryDecay`. -/
@[simp, grind =]
theorem isNegCoeffOscillatoryDecay_iff (x : ℝ → ℝ) (s : ℝ) :
    IsNegCoeffOscillatoryDecay x s ↔ IsOscillatoryFrom x s ∧ Tendsto x atTop (𝓝 0) := by rfl

/-- Nonoscillatory monotone decay regime: $x$ is nonoscillatory from $s$, eventually of strict
constant sign and monotone toward $0$, with $\lim_{t \to \infty} x(t) = \lim_{t \to \infty} x'(t)
= 0$. -/
def IsNegCoeffMonotoneDecay (x : ℝ → ℝ) (s : ℝ) : Prop :=
  ¬ IsOscillatoryFrom x s ∧
    (∃ T ≥ s, ((∀ t ≥ T, 0 < x t) ∧ AntitoneOn x (Ici T)) ∨
      ((∀ t ≥ T, x t < 0) ∧ MonotoneOn x (Ici T))) ∧
    Tendsto x atTop (𝓝 0) ∧ Tendsto (deriv x) atTop (𝓝 0)

/-- Explicit definition of `IsNegCoeffMonotoneDecay`. -/
theorem isNegCoeffMonotoneDecay_def (x : ℝ → ℝ) (s : ℝ) :
    IsNegCoeffMonotoneDecay x s = (¬ IsOscillatoryFrom x s ∧
      (∃ T ≥ s, ((∀ t ≥ T, 0 < x t) ∧ AntitoneOn x (Ici T)) ∨
        ((∀ t ≥ T, x t < 0) ∧ MonotoneOn x (Ici T))) ∧
      Tendsto x atTop (𝓝 0) ∧ Tendsto (deriv x) atTop (𝓝 0)) := by rfl

/-- Simp characterization of `IsNegCoeffMonotoneDecay`. -/
@[simp, grind =]
theorem isNegCoeffMonotoneDecay_iff (x : ℝ → ℝ) (s : ℝ) :
    IsNegCoeffMonotoneDecay x s ↔ ¬ IsOscillatoryFrom x s ∧
      (∃ T ≥ s, ((∀ t ≥ T, 0 < x t) ∧ AntitoneOn x (Ici T)) ∨
        ((∀ t ≥ T, x t < 0) ∧ MonotoneOn x (Ici T))) ∧
      Tendsto x atTop (𝓝 0) ∧ Tendsto (deriv x) atTop (𝓝 0) := by rfl

/-- Divergent positive growth regime: $\lim_{t \to \infty} x(t) = \lim_{t \to \infty} x'(t) =
+\infty$. -/
def IsNegCoeffTendstoAtTop (x : ℝ → ℝ) : Prop :=
  Tendsto x atTop atTop ∧ Tendsto (deriv x) atTop atTop

/-- Explicit definition of `IsNegCoeffTendstoAtTop`. -/
theorem isNegCoeffTendstoAtTop_def (x : ℝ → ℝ) :
    IsNegCoeffTendstoAtTop x = (Tendsto x atTop atTop ∧ Tendsto (deriv x) atTop atTop) := by rfl

/-- Simp characterization of `IsNegCoeffTendstoAtTop`. -/
@[simp, grind =]
theorem isNegCoeffTendstoAtTop_iff (x : ℝ → ℝ) :
    IsNegCoeffTendstoAtTop x ↔ Tendsto x atTop atTop ∧ Tendsto (deriv x) atTop atTop := by rfl

/-- Divergent negative growth regime: $\lim_{t \to \infty} x(t) = \lim_{t \to \infty} x'(t) =
-\infty$. -/
def IsNegCoeffTendstoAtBot (x : ℝ → ℝ) : Prop :=
  Tendsto x atTop atBot ∧ Tendsto (deriv x) atTop atBot

/-- Explicit definition of `IsNegCoeffTendstoAtBot`. -/
theorem isNegCoeffTendstoAtBot_def (x : ℝ → ℝ) :
    IsNegCoeffTendstoAtBot x = (Tendsto x atTop atBot ∧ Tendsto (deriv x) atTop atBot) := by rfl

/-- Simp characterization of `IsNegCoeffTendstoAtBot`. -/
@[simp, grind =]
theorem isNegCoeffTendstoAtBot_iff (x : ℝ → ℝ) :
    IsNegCoeffTendstoAtBot x ↔ Tendsto x atTop atBot ∧ Tendsto (deriv x) atTop atBot := by rfl

private lemma false_of_tendsto_zero_and_atTop {x : ℝ → ℝ}
    (h0 : Tendsto x atTop (𝓝 0)) (htop : Tendsto x atTop atTop) : False := by
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp h0 1 zero_lt_one
  obtain ⟨T₂, hT₂⟩ := Filter.tendsto_atTop_atTop.mp htop 1
  have hlt : |x (max T₁ T₂)| < 1 := by
    simpa [Real.dist_eq] using hT₁ (max T₁ T₂) (le_max_left T₁ T₂)
  linarith [le_abs_self (x (max T₁ T₂)), hT₂ (max T₁ T₂) (le_max_right T₁ T₂)]

private lemma false_of_tendsto_zero_and_atBot {x : ℝ → ℝ}
    (h0 : Tendsto x atTop (𝓝 0)) (hbot : Tendsto x atTop atBot) : False :=
  false_of_tendsto_zero_and_atTop (x := fun t ↦ -x t)
    (by simpa using h0.neg) (tendsto_neg_atBot_atTop.comp hbot)

private lemma false_of_tendsto_atTop_and_atBot {x : ℝ → ℝ}
    (htop : Tendsto x atTop atTop) (hbot : Tendsto x atTop atBot) : False := by
  obtain ⟨T₁, hT₁⟩ := Filter.tendsto_atTop_atTop.mp htop 1
  obtain ⟨T₂, hT₂⟩ := Filter.tendsto_atTop_atBot.mp hbot 0
  linarith [hT₁ (max T₁ T₂) (le_max_left T₁ T₂), hT₂ (max T₁ T₂) (le_max_right T₁ T₂)]

private lemma min_zero_props {p : ℝ → ℝ} {s : ℝ} (hp : MemLp p ⊤ volume)
    (hp_np : ∀ᵐ t ∂volume.restrict (Ici s), p t ≤ 0) :
    let p_neg := fun t ↦ min (p t) 0
    MemLp p_neg ⊤ volume ∧ (∀ t, p_neg t ≤ 0) ∧
      (∀ᵐ t ∂volume.restrict (Ici s), p_neg t = p t) ∧
      essSup (fun t ↦ |p_neg t|) volume ≤ essSup (fun t ↦ |p t|) volume ∧
      (¬ IntegrableOn (fun t ↦ |p t|) (Ici 0) volume →
        ¬ IntegrableOn (fun t ↦ |p_neg t|) (Ici 0) volume) := by
  intro p_neg
  have habs_le : ∀ t, |p_neg t| ≤ |p t| := fun t ↦ by
    dsimp [p_neg]
    rcases le_total (p t) 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, abs_zero]; exact abs_nonneg (p t)
  have hmeas : AEStronglyMeasurable p_neg volume :=
    hp.aestronglyMeasurable.inf aestronglyMeasurable_const
  have hp_neg_lp : MemLp p_neg ⊤ volume :=
    memLp_top_of_bound hmeas (essSup (fun t ↦ |p t|) volume)
      ((ae_abs_le_essSup hp).mono fun t ht ↦
        (Real.norm_eq_abs _).trans_le ((habs_le t).trans ht))
  have hae_eq : ∀ᵐ t ∂volume.restrict (Ici s), p_neg t = p t :=
    hp_np.mono fun t ht ↦ min_eq_left ht
  have hess_le : essSup (fun t ↦ |p_neg t|) volume ≤ essSup (fun t ↦ |p t|) volume :=
    (essSup_abs_le_iff hp_neg_lp (essSup_abs_nonneg hp)).mpr
      ((ae_abs_le_essSup hp).mono fun t ht ↦ (habs_le t).trans ht)
  refine ⟨hp_neg_lp, fun t ↦ min_le_right (p t) 0, hae_eq, hess_le, fun hdiv h_int ↦ ?_⟩
  have h_int_s : IntegrableOn (fun t ↦ |p_neg t|) (Ici s) volume := by
    by_contra hnot
    exact ((not_integrableOn_abs_Ici_iff hp_neg_lp s).mpr hnot) h_int
  have hp_int_s : IntegrableOn (fun t ↦ |p t|) (Ici s) volume :=
    h_int_s.congr_fun_ae (hae_eq.mono fun t ht ↦ by dsimp only; rw [ht])
  exact ((not_integrableOn_abs_Ici_iff hp s).mp hdiv) hp_int_s

private lemma isDelayEqSolFrom_congr_p_ae {p₁ p₂ τ x : ℝ → ℝ} {s : ℝ}
    (hp₂ : MemLp p₂ ⊤ volume) (hx : IsDelayEqSolFrom p₁ τ x s)
    (hp_eq : ∀ᵐ t ∂volume.restrict (Ici s), p₁ t = p₂ t) :
    IsDelayEqSolFrom p₂ τ x s :=
  (isDelayEqSolFrom_iff p₂ τ x s).mpr
    ⟨hp₂, hx.memLp_delay, hx.delay_nonneg, fun _ hb ↦ ⟨hx.ac hb, hx.ac_deriv hb⟩,
      (hx.ae_hasDerivAt.and hp_eq).mono fun _ ⟨hd, heq⟩ ↦ heq ▸ hd⟩

/-- Under $p(t) \le 0$ a.e. on $[s, +\infty)$, $\int_0^\infty |p(t)|\,dt = \infty$, and
$\tau_m(s) \sqrt{\mathrm{ess\,sup}_{t \in \mathbb{R}} |p(t)|} < \gamma$, every solution $x$ of
$x''(t) + p(t) x(t - \tau(t)) = 0$ from $s$ satisfies an exhaustive and pairwise mutually
exclusive four-way asymptotic classification into `IsNegCoeffOscillatoryDecay`,
`IsNegCoeffMonotoneDecay`, `IsNegCoeffTendstoAtTop`, or `IsNegCoeffTendstoAtBot`. -/
theorem negCoeff_asymptotic_classification {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hp_np : ∀ᵐ t ∂volume.restrict (Ici s), p t ≤ 0)
    (hp_div : ¬ IntegrableOn (fun t ↦ |p t|) (Ici 0) volume)
    (hγ : maxDelay τ s * Real.sqrt (essSup (fun t ↦ |p t|) volume) < criticalDelayGamma) :
    (IsNegCoeffOscillatoryDecay x s ∨ IsNegCoeffMonotoneDecay x s ∨
      IsNegCoeffTendstoAtTop x ∨ IsNegCoeffTendstoAtBot x) ∧
    ¬ (IsNegCoeffOscillatoryDecay x s ∧ IsNegCoeffMonotoneDecay x s) ∧
    ¬ (IsNegCoeffOscillatoryDecay x s ∧ IsNegCoeffTendstoAtTop x) ∧
    ¬ (IsNegCoeffOscillatoryDecay x s ∧ IsNegCoeffTendstoAtBot x) ∧
    ¬ (IsNegCoeffMonotoneDecay x s ∧ IsNegCoeffTendstoAtTop x) ∧
    ¬ (IsNegCoeffMonotoneDecay x s ∧ IsNegCoeffTendstoAtBot x) ∧
    ¬ (IsNegCoeffTendstoAtTop x ∧ IsNegCoeffTendstoAtBot x) := by
  refine ⟨?_,
    fun ⟨h1, h2⟩ ↦ h2.1 h1.1,
    fun ⟨h1, h2⟩ ↦ false_of_tendsto_zero_and_atTop h1.2 h2.1,
    fun ⟨h1, h2⟩ ↦ false_of_tendsto_zero_and_atBot h1.2 h2.1,
    fun ⟨h1, h2⟩ ↦ false_of_tendsto_zero_and_atTop h1.2.2.1 h2.1,
    fun ⟨h1, h2⟩ ↦ false_of_tendsto_zero_and_atBot h1.2.2.1 h2.1,
    fun ⟨h1, h2⟩ ↦ false_of_tendsto_atTop_and_atBot h1.1 h2.1⟩
  by_cases hosc : IsOscillatoryFrom x s
  · exact Or.inl ⟨hosc, tendsto_zero_of_oscillatory_nonpos_of_lt_gamma hx hosc hp_np hγ⟩
  · obtain ⟨hp_neg_lp, hp_neg_all, hae_eq, _, hp_neg_div_imp⟩ := min_zero_props hx.memLp_p hp_np
    have hx_neg : IsDelayEqSolFrom (fun t ↦ min (p t) 0) τ x s :=
      isDelayEqSolFrom_congr_p_ae hp_neg_lp hx (hae_eq.mono fun _ h ↦ h.symm)
    have hp_neg_div := hp_neg_div_imp hp_div
    have hnonosc := hosc; rw [isOscillatoryFrom_iff] at hnonosc; push Not at hnonosc
    obtain ⟨s₁, hs₁, hne⟩ := hnonosc
    have hτs_nn := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s
    have hcont_s₁ : ContinuousOn x (Ici s₁) :=
      hx.continuousOn.mono (Ici_subset_Ici.mpr ((sub_le_self s hτs_nn).trans hs₁))
    set T := s₁ + maxDelay τ s
    have hsT : s ≤ T := by linarith
    have hT_init : s₁ ≤ T - maxDelay τ T := by
      linarith [maxDelay_anti hx.memLp_delay hx.delay_nonneg hsT]
    rcases lt_or_gt_of_ne (hne s₁ le_rfl) with hneg | hpos
    · have hx_neg_s₁ : ∀ t ≥ s₁, x t < 0 := fun t ht ↦ by
        by_contra! hge
        obtain ⟨c, hc, hxc⟩ := intermediate_value_Icc ht (hcont_s₁.mono Icc_subset_Ici_self)
          ⟨hneg.le, (hge.lt_of_ne' (hne t ht)).le⟩
        exact hne c hc.1 hxc
      have hd_neg_eq : (fun t ↦ deriv (fun u ↦ -x u) t) =ᶠ[atTop] fun t ↦ -deriv x t :=
        eventually_atTop.mpr ⟨s + 1, fun t ht ↦ by
          have hdiff : DifferentiableAt ℝ x t :=
            (hx.hasDerivAt_of_gt (by linarith)).differentiableAt
          exact hdiff.hasDerivAt.neg.deriv⟩
      rcases eventually_pos_sol_dichotomy_of_nonpos hx_neg.neg hp_neg_all hp_neg_div hsT
        (fun t ht ↦ neg_pos.mpr (hx_neg_s₁ t (hT_init.trans ht))) with
        ⟨htop_x, htop_dx⟩ | ⟨htend_nx, hanti_nx, _, htend_ndx⟩
      · have htop_dx' : Tendsto (fun t ↦ -deriv x t) atTop atTop :=
          (tendsto_congr' hd_neg_eq).mp htop_dx
        exact Or.inr (Or.inr (Or.inr
          ⟨tendsto_neg_atTop_iff.mp htop_x, tendsto_neg_atTop_iff.mp htop_dx'⟩))
      · have htend_ndx' : Tendsto (fun t ↦ -deriv x t) atTop (𝓝 0) :=
          (tendsto_congr' hd_neg_eq).mp htend_ndx
        refine Or.inr (Or.inl ⟨hosc, ⟨T, hsT, Or.inr ⟨fun t ht ↦ hx_neg_s₁ t (by linarith),
          fun u hu v hv huv ↦ neg_le_neg_iff.mp (hanti_nx hu hv huv)⟩⟩,
          by simpa using htend_nx.neg, by simpa using htend_ndx'.neg⟩)
    · have hx_pos_s₁ : ∀ t ≥ s₁, 0 < x t := fun t ht ↦ by
        by_contra! hle
        obtain ⟨c, hc, hxc⟩ := intermediate_value_Icc' ht (hcont_s₁.mono Icc_subset_Ici_self)
          ⟨(hle.lt_of_ne (hne t ht)).le, hpos.le⟩
        exact hne c hc.1 hxc
      rcases eventually_pos_sol_dichotomy_of_nonpos hx_neg hp_neg_all hp_neg_div hsT
        (fun t ht ↦ hx_pos_s₁ t (hT_init.trans ht)) with
        ⟨htop_x, htop_dx⟩ | ⟨htend_x, hanti_x, _, htend_dx⟩
      · exact Or.inr (Or.inr (Or.inl ⟨htop_x, htop_dx⟩))
      · exact Or.inr (Or.inl ⟨hosc, ⟨T, hsT, Or.inl ⟨fun t ht ↦ hx_pos_s₁ t (by linarith),
          hanti_x⟩⟩, htend_x, htend_dx⟩)

/-- Global-`p ≤ 0` specialization of `negCoeff_asymptotic_classification`. -/
theorem negCoeff_forall_asymptotic_classification {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hp_np : ∀ t, p t ≤ 0)
    (hp_div : ¬ IntegrableOn (fun t ↦ |p t|) (Ici 0) volume)
    (hγ : maxDelay τ s * Real.sqrt (essSup (fun t ↦ |p t|) volume) < criticalDelayGamma) :
    (IsNegCoeffOscillatoryDecay x s ∨ IsNegCoeffMonotoneDecay x s ∨
      IsNegCoeffTendstoAtTop x ∨ IsNegCoeffTendstoAtBot x) ∧
    ¬ (IsNegCoeffOscillatoryDecay x s ∧ IsNegCoeffMonotoneDecay x s) ∧
    ¬ (IsNegCoeffOscillatoryDecay x s ∧ IsNegCoeffTendstoAtTop x) ∧
    ¬ (IsNegCoeffOscillatoryDecay x s ∧ IsNegCoeffTendstoAtBot x) ∧
    ¬ (IsNegCoeffMonotoneDecay x s ∧ IsNegCoeffTendstoAtTop x) ∧
    ¬ (IsNegCoeffMonotoneDecay x s ∧ IsNegCoeffTendstoAtBot x) ∧
    ¬ (IsNegCoeffTendstoAtTop x ∧ IsNegCoeffTendstoAtBot x) :=
  negCoeff_asymptotic_classification hx (.of_forall hp_np) hp_div hγ

/-- If $p, \tau \in L^\infty$, $\tau \ge 0$, $p(t) \le 0$ a.e. on $[s, +\infty)$,
$\int_0^\infty |p(t)|\,dt = \infty$, and
$\tau_m(s) \sqrt{\mathrm{ess\,sup}_{t \in \mathbb{R}} |p(t)|} \le 2 / e$, then there exists a
Carathéodory solution $x$ on $[s, +\infty)$ that is strictly positive and nonincreasing on
$[s - \tau_m(s), +\infty)$ and belongs to `IsNegCoeffMonotoneDecay x s`. -/
theorem exists_negCoeffMonotoneDecay_of_le_two_div_exp {p τ : ℝ → ℝ} {s : ℝ}
    (hp : MemLp p ⊤ volume) (hτ : MemLp τ ⊤ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hp_np : ∀ᵐ t ∂volume.restrict (Ici s), p t ≤ 0)
    (hp_div : ¬ IntegrableOn (fun t ↦ |p t|) (Ici 0) volume)
    (h2e : maxDelay τ s * Real.sqrt (essSup (fun t ↦ |p t|) volume) ≤ 2 / Real.exp 1) :
    ∃ x, IsDelayEqSolFrom p τ x s ∧ (∀ t ≥ s - maxDelay τ s, 0 < x t) ∧
      AntitoneOn x (Ici (s - maxDelay τ s)) ∧ IsNegCoeffMonotoneDecay x s := by
  obtain ⟨hp_neg_lp, hp_neg_all, hae_eq, hess_le, hp_neg_div_imp⟩ := min_zero_props hp hp_np
  have hτm_nn : 0 ≤ maxDelay τ s := maxDelay_nonneg hτ hτ_nn s
  have h2e_neg : maxDelay τ s * Real.sqrt (essSup (fun t ↦ |min (p t) 0|) volume) ≤
      2 / Real.exp 1 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hess_le) hτm_nn).trans h2e
  obtain ⟨x, hx_neg, hx_pos, hx_anti⟩ :=
    exists_pos_antitone_isDelayEqSolFrom_of_le_two_div_exp hp_neg_lp hτ hτ_nn hp_neg_all h2e_neg
  have hx : IsDelayEqSolFrom p τ x s := isDelayEqSolFrom_congr_p_ae hp hx_neg hae_eq
  have hs0s : s - maxDelay τ s ≤ s := sub_le_self s hτm_nn
  have hnot_osc : ¬ IsOscillatoryFrom x s := fun hosc ↦ by
    obtain ⟨t, hts, hxt0⟩ := (isOscillatoryFrom_iff x s).mp hosc s le_rfl
    exact (hx_pos t (hs0s.trans hts)).ne' hxt0
  rcases pos_sol_dichotomy_of_nonpos hx_neg hp_neg_all (hp_neg_div_imp hp_div) hx_pos with
    ⟨htop_x, _⟩ | ⟨htend_x, hanti_s, _, htend_dx⟩
  · obtain ⟨T, hT⟩ := Filter.tendsto_atTop_atTop.mp htop_x (x s + 1)
    have hle : x (max s T) ≤ x s := hx_anti hs0s (hs0s.trans (le_max_left s T)) (le_max_left s T)
    linarith [hT (max s T) (le_max_right s T)]
  · exact ⟨x, hx, hx_pos, hx_anti, hnot_osc,
      ⟨s, le_rfl, Or.inl ⟨fun t ht ↦ hx_pos t (hs0s.trans ht), hanti_s⟩⟩, htend_x, htend_dx⟩

/-- Global-`p ≤ 0` specialization of `exists_negCoeffMonotoneDecay_of_le_two_div_exp`. -/
theorem exists_negCoeffMonotoneDecay_forall_of_le_two_div_exp {p τ : ℝ → ℝ} {s : ℝ}
    (hp : MemLp p ⊤ volume) (hτ : MemLp τ ⊤ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hp_np : ∀ t, p t ≤ 0)
    (hp_div : ¬ IntegrableOn (fun t ↦ |p t|) (Ici 0) volume)
    (h2e : maxDelay τ s * Real.sqrt (essSup (fun t ↦ |p t|) volume) ≤ 2 / Real.exp 1) :
    ∃ x, IsDelayEqSolFrom p τ x s ∧ (∀ t ≥ s - maxDelay τ s, 0 < x t) ∧
      AntitoneOn x (Ici (s - maxDelay τ s)) ∧ IsNegCoeffMonotoneDecay x s :=
  exists_negCoeffMonotoneDecay_of_le_two_div_exp hp hτ hτ_nn (.of_forall hp_np) hp_div h2e

/-! ### Problem 1: Optimal negative-coefficient oscillatory decay constant $\varkappa$ -/

/-- A constant $c \in \mathbb{R}$ is a **negative-coefficient oscillatory decay threshold** if for
every equation $x''(t) + p(t) x(t - \tau(t)) = 0$ with $-1 \le p(t) \le 0$ and $\tau_m(s) < c$,
every oscillatory solution from $s$ satisfies $\lim_{t \to \infty} x(t) = 0$. -/
def IsNegCoeffDecayThreshold (c : ℝ) : Prop :=
  ∀ (p τ x : ℝ → ℝ) (s : ℝ), IsDelayEqSolFrom p τ x s → IsOscillatoryFrom x s →
    (∀ t, -1 ≤ p t ∧ p t ≤ 0) → maxDelay τ s < c → Tendsto x atTop (𝓝 0)

/-- Explicit definition of `IsNegCoeffDecayThreshold`. -/
theorem isNegCoeffDecayThreshold_def (c : ℝ) :
    IsNegCoeffDecayThreshold c =
      (∀ (p τ x : ℝ → ℝ) (s : ℝ), IsDelayEqSolFrom p τ x s → IsOscillatoryFrom x s →
        (∀ t, -1 ≤ p t ∧ p t ≤ 0) → maxDelay τ s < c → Tendsto x atTop (𝓝 0)) := by rfl

/-- Simp characterization of `IsNegCoeffDecayThreshold`. -/
@[simp, grind =]
theorem isNegCoeffDecayThreshold_iff (c : ℝ) :
    IsNegCoeffDecayThreshold c ↔
      ∀ (p τ x : ℝ → ℝ) (s : ℝ), IsDelayEqSolFrom p τ x s → IsOscillatoryFrom x s →
        (∀ t, -1 ≤ p t ∧ p t ≤ 0) → maxDelay τ s < c → Tendsto x atTop (𝓝 0) := by rfl

/-- Optimal positive constant $\varkappa = \sup \{c > 0 \mid \text{`IsNegCoeffDecayThreshold` } c\}$
for negative-coefficient oscillatory decay. -/
noncomputable def optimalNegCoeffDecayConstant : ℝ :=
  sSup {c : ℝ | 0 < c ∧ IsNegCoeffDecayThreshold c}

/-- Explicit definition of `optimalNegCoeffDecayConstant`. -/
theorem optimalNegCoeffDecayConstant_def :
    optimalNegCoeffDecayConstant = sSup {c : ℝ | 0 < c ∧ IsNegCoeffDecayThreshold c} := by rfl

/-- The fixed point $\gamma = \Psi(1, \gamma)$ is a valid negative-coefficient oscillatory decay
threshold. -/
theorem isNegCoeffDecayThreshold_criticalDelayGamma :
    IsNegCoeffDecayThreshold criticalDelayGamma := by
  intro p τ x s hx hosc hp_bds hτ_lt
  have hp_le1 : essSup (fun t ↦ |p t|) volume ≤ 1 :=
    (essSup_abs_le_iff hx.memLp_p zero_le_one).mpr (.of_forall fun t ↦
      abs_le.mpr ⟨(hp_bds t).1, (hp_bds t).2.trans zero_le_one⟩)
  have hrt_le1 : Real.sqrt (essSup (fun t ↦ |p t|) volume) ≤ 1 := Real.sqrt_le_one.mpr hp_le1
  have hτ_nn : 0 ≤ maxDelay τ s := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s
  have hγ : maxDelay τ s * Real.sqrt (essSup (fun t ↦ |p t|) volume) < criticalDelayGamma :=
    (mul_le_of_le_one_right hτ_nn hrt_le1).trans_lt hτ_lt
  exact tendsto_zero_of_oscillatory_forall_nonpos_of_lt_gamma hx hosc (fun t ↦ (hp_bds t).2) hγ

/-- No constant $c > \pi$ is a negative-coefficient oscillatory decay threshold, witnessed by the
periodic solution $y(t) = \sin t$ of $y''(t) - y(t - \pi) = 0$. -/
theorem not_isNegCoeffDecayThreshold_of_pi_lt {c : ℝ} (hc : Real.pi < c) :
    ¬ IsNegCoeffDecayThreshold c := by
  intro hthresh
  obtain ⟨hsol, hmax, hosc, hnot⟩ := sin_neg_one_pi_sharpness
  exact hnot (hthresh (fun _ ↦ -1) (fun _ ↦ Real.pi) Real.sin 0 hsol hosc
    (fun _ ↦ ⟨le_rfl, by norm_num⟩) (by rwa [hmax]))

/-- `optimalNegCoeffDecayConstant` is the greatest element of
$\{c \in \mathbb{R} \mid 0 < c \text{ and } \mathrm{IsNegCoeffDecayThreshold}\,c\}$. -/
theorem isGreatest_optimalNegCoeffDecayConstant :
    IsGreatest {c : ℝ | 0 < c ∧ IsNegCoeffDecayThreshold c} optimalNegCoeffDecayConstant := by
  let S := {c : ℝ | 0 < c ∧ IsNegCoeffDecayThreshold c}
  have hγ_mem : criticalDelayGamma ∈ S :=
    ⟨criticalDelayGamma_pos, isNegCoeffDecayThreshold_criticalDelayGamma⟩
  have hS_ne : S.Nonempty := ⟨criticalDelayGamma, hγ_mem⟩
  have hS_bdd : BddAbove S := ⟨Real.pi, fun c hc ↦ by
    by_contra! hgt
    exact not_isNegCoeffDecayThreshold_of_pi_lt hgt hc.2⟩
  have hκ_pos : 0 < optimalNegCoeffDecayConstant :=
    criticalDelayGamma_pos.trans_le (le_csSup hS_bdd hγ_mem)
  have hκ_thresh : IsNegCoeffDecayThreshold optimalNegCoeffDecayConstant := by
    intro p τ x s hx hosc hp_bds hlt
    obtain ⟨c, hcS, hlt_c⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact hcS.2 p τ x s hx hosc hp_bds hlt_c
  exact ⟨⟨hκ_pos, hκ_thresh⟩, fun c hc ↦ le_csSup hS_bdd hc⟩

/-- Lower bound $\gamma \le \varkappa$ on `optimalNegCoeffDecayConstant`. -/
theorem criticalDelayGamma_le_optimalNegCoeffDecayConstant :
    criticalDelayGamma ≤ optimalNegCoeffDecayConstant :=
  isGreatest_optimalNegCoeffDecayConstant.2
    ⟨criticalDelayGamma_pos, isNegCoeffDecayThreshold_criticalDelayGamma⟩

/-- Lower bound $\sqrt{2} \le \varkappa$ on `optimalNegCoeffDecayConstant`. -/
theorem sqrt_two_le_optimalNegCoeffDecayConstant :
    Real.sqrt 2 ≤ optimalNegCoeffDecayConstant :=
  criticalDelayGamma_mem_Icc.1.trans criticalDelayGamma_le_optimalNegCoeffDecayConstant

/-- Upper bound $\varkappa \le \pi$ on `optimalNegCoeffDecayConstant`. -/
theorem optimalNegCoeffDecayConstant_le_pi :
    optimalNegCoeffDecayConstant ≤ Real.pi := by
  by_contra! hgt
  exact not_isNegCoeffDecayThreshold_of_pi_lt hgt isGreatest_optimalNegCoeffDecayConstant.1.2

/-- Enclosure $\sqrt{2} \le \gamma \le \varkappa \le \pi$ for `criticalDelayGamma` and
`optimalNegCoeffDecayConstant`. -/
theorem optimalNegCoeffDecayConstant_bounds :
    Real.sqrt 2 ≤ criticalDelayGamma ∧
      criticalDelayGamma ≤ optimalNegCoeffDecayConstant ∧
      optimalNegCoeffDecayConstant ≤ Real.pi :=
  ⟨criticalDelayGamma_mem_Icc.1, criticalDelayGamma_le_optimalNegCoeffDecayConstant,
    optimalNegCoeffDecayConstant_le_pi⟩

end Papers.arxiv_2306_13228
