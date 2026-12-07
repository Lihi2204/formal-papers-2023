module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v2), https://arxiv.org/abs/2305.18155v2, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.CorrelatorFourierTransform
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Kummer Integral, Relevance Diagram & Initial-Noise Limits (`arXiv:2305.18155v2`, Sec. 3.2)

Formalization of the thermal-noise Kummer integral, the relevance diagram, and the initial-noise
correlator scaling limits from Section 3 (`sec:reponse-corr`, L505–595) of Henkel and Stoimenov,
*Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model*
(`arXiv:2305.18155v2`, *Nucl. Phys. B* **997**, 116379 (2023)):
1. Kummer evaluation of the thermal-noise integral
   (`integral_exp_mul_rpow_eq_confluentHypergeometric`, `eq:Ctilde`, L510–518) and divergence guard
   (`not_intervalIntegrable_exp_mul_rpow_of_le_neg_one`,
   `not_intervalIntegrable_exp_mul_rpow_below_tc`) for $\digamma \le -1$.
2. Relevance criterion $\alpha < -1 - \digamma$ (`eq:rel-cond`) across all $T \le T_c(d)$
   regimes and exact characterization of the Fig. 2 shaded region (`L523–558`).
3. Low-momentum asymptotic of `initCorrFourier1D` (`eq. (A.5)`) and initial-noise-relevant
   two-time correlator scaling limits in meta-conformal and meta-Schrödinger coordinates
   (`gl:C-ini`, `L560–593`).

All declarations live strictly in `namespace Papers.arxiv_2305_18155`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

section KummerThermalIntegral

private lemma intervalIntegrable_kummerKernel {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : ℝ) :
    IntervalIntegrable
      (fun u : ℝ => Real.exp (x * u) * u ^ (a - 1) * (1 - u) ^ (b - a - 1)) volume 0 1 :=
  ((TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha (sub_pos.mpr hab) (u := 0) (v := 1)
    (by simp) (by simp)).continuousOn_mul (by fun_prop : ContinuousOn
      (fun u : ℝ => Real.exp (x * u)) (Set.uIcc 0 1))).congr fun _ _ => (mul_assoc _ _ _).symm

/-- Kummer evaluation of the thermal-noise integral (`eq:Ctilde`, L510–518):
$\int_0^s e^{2 q_\perp^2 \tau} \tau^\digamma\,d\tau =
(1 + \digamma)^{-1} s^{1+\digamma} \,{}_1\mathrm{F}_1(1+\digamma; 2+\digamma; 2 q_\perp^2 s)$
for $1 + \digamma > 0$ and $s > 0$. -/
theorem integral_exp_mul_rpow_eq_confluentHypergeometric {digamma s : ℝ} (qPerpSq : ℝ)
    (hd : 0 < 1 + digamma) (hs : 0 < s) :
    ∫ τ in (0 : ℝ)..s, Real.exp (2 * qPerpSq * τ) * τ ^ digamma =
      (1 + digamma)⁻¹ * s ^ (1 + digamma) *
        SpecialFunctions.confluentHypergeometric (1 + digamma) (2 + digamma) (2 * qPerpSq * s) := by
  rw [confluentHypergeometric_eq_beta_integral hd (by linarith : 1 + digamma < 2 + digamma)
    (2 * qPerpSq * s), show (2 + digamma) - (1 + digamma) = (1 : ℝ) by ring,
    ProbabilityTheory.beta_one_right hd, one_div, inv_inv]
  have hpref : (1 + digamma)⁻¹ * s ^ (1 + digamma) * ((1 + digamma) *
      ∫ u in (0 : ℝ)..1, Real.exp (2 * qPerpSq * s * u) * u ^ (1 + digamma - 1) *
        (1 - u) ^ ((1 : ℝ) - 1)) =
      s ^ (1 + digamma) * ∫ u in (0 : ℝ)..1, Real.exp (2 * qPerpSq * s * u) *
        u ^ (1 + digamma - 1) * (1 - u) ^ ((1 : ℝ) - 1) := by
    field_simp [hd.ne']
  rw [hpref]
  have hcomp := intervalIntegral.mul_integral_comp_mul_left
    (f := fun τ : ℝ => Real.exp (2 * qPerpSq * τ) * τ ^ digamma) s (a := 0) (b := 1)
  rw [mul_zero, mul_one] at hcomp
  rw [← hcomp]
  have hcongr : ∫ u in (0 : ℝ)..1,
        Real.exp (2 * qPerpSq * s * u) * u ^ (1 + digamma - 1) * (1 - u) ^ ((1 : ℝ) - 1) =
      s ^ (-digamma) * ∫ u in (0 : ℝ)..1, Real.exp (2 * qPerpSq * (s * u)) * (s * u) ^ digamma := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hu
    rw [sub_self, Real.rpow_zero, mul_one, show 1 + digamma - 1 = digamma by ring,
      Real.mul_rpow hs.le hu.1.le, mul_assoc (2 * qPerpSq) s u,
      mul_left_comm (s ^ (-digamma)) (Real.exp (2 * qPerpSq * (s * u))),
      ← mul_assoc (s ^ (-digamma)), ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [hcongr, ← mul_assoc, ← Real.rpow_add hs,
    show 1 + digamma + -digamma = (1 : ℝ) by ring, Real.rpow_one]

/-- Divergence guard for the thermal-noise integral when $\digamma \le -1$ and $s > 0$. -/
theorem not_intervalIntegrable_exp_mul_rpow_of_le_neg_one {digamma s : ℝ} (qPerpSq : ℝ)
    (hd : digamma ≤ -1) (hs : 0 < s) :
    ¬ IntervalIntegrable (fun τ : ℝ => Real.exp (2 * qPerpSq * τ) * τ ^ digamma) volume 0 s := by
  intro h
  have h' : IntervalIntegrable (fun τ : ℝ => τ ^ digamma * Real.exp (-τ)) volume 0 s :=
    (h.mul_continuousOn (by fun_prop : Continuous fun τ : ℝ =>
      Real.exp (-2 * qPerpSq * τ - τ)).continuousOn).congr fun τ _ => by
      rw [mul_assoc, mul_comm (τ ^ digamma), ← mul_assoc, ← Real.exp_add,
        show 2 * qPerpSq * τ + (-2 * qPerpSq * τ - τ) = -τ by ring, mul_comm (Real.exp (-τ))]
  exact TauCeti.not_intervalIntegrable_rpow_mul_exp_neg hd hs h'

/-- Divergence of the thermal-noise integral below $T_c(d)$ whenever $d \ge 2 - \alpha$. -/
theorem not_intervalIntegrable_exp_mul_rpow_below_tc {d α T s : ℝ} (qPerpSq : ℝ)
    (hT : T < criticalTemp d) (hd : 2 - α ≤ d) (hs : 0 < s) :
    ¬ IntervalIntegrable (fun τ : ℝ => Real.exp (2 * qPerpSq * τ) * τ ^ digammaExp d α T)
      volume 0 s := by
  rw [digammaExp_below_tc hT]
  exact not_intervalIntegrable_exp_mul_rpow_of_le_neg_one qPerpSq (by linarith) hs

end KummerThermalIntegral

section RelevanceDiagram

/-- Below $T_c(d)$ with $d > 2$ and $\alpha < 0$, initial correlations are always relevant
(`eq:rel-cond`, case 1, L528–530). -/
theorem isInitialNoiseRelevant_below_tc {d α T : ℝ} (hα : α < 0) (hd : 2 < d)
    (hT : T < criticalTemp d) : isInitialNoiseRelevant α (digammaExp d α T) := by
  rw [isInitialNoiseRelevant_def, digammaExp_below_tc hT]
  linarith

/-- At $T = T_c(d)$ in low dimensions $d < 2 - \alpha$, initial correlations are always relevant
for $\alpha < 0$ (`eq:rel-cond`, case 2, L531–532). -/
theorem isInitialNoiseRelevant_tc_low_dim {d α : ℝ} (hα : α < 0) (hd : d < 2 - α) :
    isInitialNoiseRelevant α (digammaExp d α (criticalTemp d)) := by
  rw [isInitialNoiseRelevant_def, digammaExp_tc_low_dim hd]
  linarith

/-- At $T = T_c(d)$ in intermediate dimensions $2 - \alpha \le d < 4$, initial correlations are
relevant if and only if $\alpha < 1 - d/2$ (`eq:rel-cond`, case 3, L533–538). -/
theorem isInitialNoiseRelevant_tc_mid_dim_iff {d α : ℝ} (hd1 : 2 - α ≤ d) (hd2 : d < 4) :
    isInitialNoiseRelevant α (digammaExp d α (criticalTemp d)) ↔ α < 1 - d / 2 := by
  rw [isInitialNoiseRelevant_def, digammaExp_tc_mid_dim hd1 hd2]
  constructor <;> intro h <;> linarith

/-- At $T = T_c(d)$ in intermediate dimensions $2 - \alpha \le d < 4$, thermal noise is strictly
dominant if and only if $1 - d/2 < \alpha$ (L536–537). -/
theorem isThermalRelevant_tc_mid_dim_iff {d α : ℝ} (hd1 : 2 - α ≤ d) (hd2 : d < 4) :
    -1 - digammaExp d α (criticalTemp d) < α ↔ 1 - d / 2 < α := by
  rw [digammaExp_tc_mid_dim hd1 hd2]
  constructor <;> intro h <;> linarith

/-- At $T = T_c(d)$ above the upper critical dimension $d \ge 4$, initial correlations with
$-1 < \alpha$ are never relevant (`eq:rel-cond`, case 4, L539–541). -/
theorem not_isInitialNoiseRelevant_tc_high_dim {d α : ℝ} (hα : -1 < α) (hd : 4 ≤ d) :
    ¬ isInitialNoiseRelevant α (digammaExp d α (criticalTemp d)) := by
  rw [isInitialNoiseRelevant_def, digammaExp_tc_high_dim hα hd]
  linarith

/-- Exact characterization of the Fig. 2 shaded region via `isInitialNoiseRelevant` at
$T = T_c(d)$ (`L543–558`). -/
theorem mem_fig2ShadedRegion_iff_relevant (p : ℝ × ℝ) :
    p ∈ fig2ShadedRegion ↔
      -1 < p.1 ∧ p.1 < 0 ∧ 2 < p.2 ∧ p.2 < 4 ∧
        isInitialNoiseRelevant p.1 (digammaExp p.2 p.1 (criticalTemp p.2)) := by
  rw [mem_fig2ShadedRegion_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    by_cases hd : p.2 < 2 - p.1
    · exact isInitialNoiseRelevant_tc_low_dim h2 hd
    · exact (isInitialNoiseRelevant_tc_mid_dim_iff (not_lt.mp hd) h4).mpr (by linarith)
  · rintro ⟨h1, h2, h3, h4, hrel⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    by_cases hd : p.2 < 2 - p.1
    · linarith
    · have hlt := (isInitialNoiseRelevant_tc_mid_dim_iff (not_lt.mp hd) h4).mp hrel
      linarith

end RelevanceDiagram

section CorrelatorScalingLimits

private lemma kummerInitCoeff_pos {α : ℝ} (hα1 : -1 < α) : 0 < kummerInitCoeff α := by
  rw [kummerInitCoeff_def]
  exact div_pos (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 2)
    (Real.Gamma_pos_of_pos (by linarith))

/-- Low-momentum asymptotic $\widehat{C}(0, q_1) / (c_\alpha |q_1|^\alpha) \to 1$ as
$q_1 \to 0$ ($q_1 \ne 0$) for $\alpha > -1$ (L507–508, eq. (A.5)). -/
theorem tendsto_initCorrFourier1D_div_smallMom {α : ℝ} (hα1 : -1 < α) :
    Tendsto (fun q₁ : ℝ => initCorrFourier1D α q₁ / initCorrSmallMom α q₁) (𝓝[≠] 0) (𝓝 1) := by
  have hc_pos : 0 < kummerInitCoeff α := kummerInitCoeff_pos hα1
  have hsin_div : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    have hs := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [Real.sin_zero, Real.cos_zero, div_eq_mul_inv, mul_comm] using hs
  have hhalf : Tendsto (fun q₁ : ℝ => |q₁| / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (((continuous_abs : Continuous (abs : ℝ → ℝ)).div_const 2).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q₁ hq₁
      exact div_ne_zero (abs_ne_zero.mpr hq₁) two_ne_zero
  have hlim : Tendsto (fun q₁ : ℝ => (Real.sin (|q₁| / 2) / (|q₁| / 2)) ^ α) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Function.comp_def] using
      ((Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp
        (hsin_div.comp hhalf))
  refine hlim.congr' ?_
  have hball : ∀ᶠ q₁ : ℝ in 𝓝[≠] 0, |q₁| < Real.pi ∧ q₁ ≠ 0 :=
    (Filter.Eventually.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 Real.pi_pos))
      self_mem_nhdsWithin).mono fun q₁ ⟨hb, hq⟩ => ⟨by simpa [Real.dist_eq] using hb, hq⟩
  filter_upwards [hball] with q₁ ⟨hpi, hq0⟩
  have hq_pos : 0 < |q₁| := abs_pos.mpr hq0
  have hsin_pos : 0 < Real.sin (|q₁| / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos hq_pos two_pos) (by linarith [Real.pi_pos])
  rw [initCorrFourier1D_def, initCorrSmallMom_def,
    mul_div_mul_left _ _ hc_pos.ne', ← Real.div_rpow (by positivity) hq_pos.le]
  congr 1; field_simp

private lemma dispOmegaSymm_neg {d : ℕ} (q : Fin d → ℝ) :
    dispOmegaSymm (-q) = dispOmegaSymm q := by
  simp only [dispOmegaSymm_def, Pi.neg_apply, Real.cos_neg]

private lemma twoTimeCorr_exp_preferredBias {d : ℕ} [NeZero d] (v t s : ℝ) (q : Fin d → ℝ) :
    -dispOmega (preferredBias d v) q * (t : ℂ) - dispOmega (preferredBias d v) (-q) * (s : ℂ) =
      -(dispOmegaSymm q : ℂ) * ((t + s : ℝ) : ℂ) -
        2 * Complex.I * ((v * Real.sin (q 0) * (t - s) : ℝ) : ℂ) := by
  rw [dispOmega_preferredBias, dispOmega_preferredBias, dispOmegaSymm_neg, Pi.neg_apply,
    Real.sin_neg]
  push_cast; ring

private lemma tendsto_twoTimeCorr_exp_ratio {d : ℕ} [NeZero d] (v : ℝ) {y : ℝ} (hy : 1 < y)
    {k₀ : ℝ} {q : ℝ → Fin d → ℝ}
    (hq0 : ∀ᶠ s in atTop, q s 0 = (y * s - s)⁻¹ * k₀)
    (hdisp : Tendsto (fun s : ℝ => (dispOmegaSymm (q s) - perpNormSq (q s)) * (y * s + s))
      atTop (𝓝 0)) :
    Tendsto (fun s : ℝ =>
      Complex.exp (-dispOmega (preferredBias d v) (q s) * ((y * s : ℝ) : ℂ) -
          dispOmega (preferredBias d v) (-q s) * (s : ℂ)) /
        Complex.exp (-2 * Complex.I * ((v * q s 0 * (y * s - s) : ℝ) : ℂ) -
          ((perpNormSq (q s) * (y * s + s) : ℝ) : ℂ))) atTop (𝓝 1) := by
  have hsin_diff : Tendsto (fun s : ℝ => (Real.sin (q s 0) - q s 0) * (y * s - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ s : ℝ in atTop,
        ‖(Real.sin (q s 0) - q s 0) * (y * s - s)‖ ≤ |k₀| ^ 3 / 6 * (y * s - s)⁻¹ ^ 2 := by
      filter_upwards [eventually_gt_atTop 0, hq0] with s hs hqs
      have hτ : 0 < y * s - s := by nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hτ]
      refine (mul_le_mul_of_nonneg_right (abs_sin_sub_self_le _) hτ.le).trans_eq ?_
      rw [hqs, abs_mul, abs_of_pos (inv_pos.mpr hτ), mul_pow]
      field_simp [hτ.ne']
    have hτ_lim : Tendsto (fun s : ℝ => y * s - s) atTop atTop :=
      (tendsto_id.const_mul_atTop (by linarith : 0 < y - 1)).congr fun s => by
        dsimp only [id]; ring
    have hlim : Tendsto (fun s : ℝ => |k₀| ^ 3 / 6 * (y * s - s)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp hτ_lim).pow 2).const_mul (|k₀| ^ 3 / 6)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => norm_nonneg _) hbd
  have hexp_diff : Tendsto (fun s : ℝ =>
      (-dispOmega (preferredBias d v) (q s) * ((y * s : ℝ) : ℂ) -
          dispOmega (preferredBias d v) (-q s) * (s : ℂ)) -
        (-2 * Complex.I * ((v * q s 0 * (y * s - s) : ℝ) : ℂ) -
          ((perpNormSq (q s) * (y * s + s) : ℝ) : ℂ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ =>
        -(((dispOmegaSymm (q s) - perpNormSq (q s)) * (y * s + s) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hdisp).neg
    have h2 : Tendsto (fun s : ℝ =>
        2 * Complex.I * ((v * ((Real.sin (q s 0) - q s 0) * (y * s - s)) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hsin_diff.const_mul v)).const_mul (2 * Complex.I)
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    refine hsub.congr fun s => ?_
    rw [twoTimeCorr_exp_preferredBias]; push_cast; ring
  have htot := Complex.continuous_exp.continuousAt.tendsto.comp hexp_diff
  rw [Complex.exp_zero] at htot
  exact htot.congr fun s => by dsimp only [Function.comp_def]; rw [Complex.exp_sub]

private lemma tendsto_g_sqrt_prefactor {g : ℝ → ℝ} {digamma gInf y : ℝ}
    (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf)) (hy : 1 < y) :
    Tendsto (fun s : ℝ =>
      gInf / (Real.sqrt (g (y * s) * g s) * (y * s * s) ^ (-digamma / 2))) atTop (𝓝 1) := by
  have hy0 : 0 < y := by linarith
  have hyt : Tendsto (fun s : ℝ => y * s) atTop atTop := tendsto_id.const_mul_atTop hy0
  have hprod_lim : Tendsto (fun s : ℝ =>
      ((y * s) ^ (-digamma) * g (y * s)) * (s ^ (-digamma) * g s)) atTop (𝓝 (gInf * gInf)) :=
    (hg_lim.comp hyt).mul hg_lim
  have hsqrt_lim : Tendsto (fun s : ℝ =>
      Real.sqrt (g (y * s) * g s) * (y * s * s) ^ (-digamma / 2)) atTop (𝓝 gInf) := by
    have hs_eq : ∀ᶠ s : ℝ in atTop,
        Real.sqrt (g (y * s) * g s) * (y * s * s) ^ (-digamma / 2) =
          Real.sqrt (((y * s) ^ (-digamma) * g (y * s)) * (s ^ (-digamma) * g s)) :=
      (eventually_gt_atTop 0).mono fun s hs => by
        have hys : 0 < y * s := mul_pos hy0 hs
        have hpow : (y * s * s) ^ (-digamma / 2) =
            Real.sqrt ((y * s) ^ (-digamma) * s ^ (-digamma)) := by
          rw [← Real.mul_rpow hys.le hs.le, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          congr 1; ring
        rw [hpow, ← Real.sqrt_mul (mul_pos (hg_pos _ hys.le) (hg_pos _ hs.le)).le]
        congr 1; ring
    have hsq_lim : Tendsto (fun s : ℝ =>
        Real.sqrt (((y * s) ^ (-digamma) * g (y * s)) * (s ^ (-digamma) * g s)))
        atTop (𝓝 gInf) := by
      have hs1 := Real.continuous_sqrt.continuousAt.tendsto.comp hprod_lim
      rwa [Real.sqrt_mul_self hgInf.le] at hs1
    exact hsq_lim.congr' (hs_eq.mono fun _ h => h.symm)
  have hdiv := (tendsto_const_nhds (x := gInf)).div hsqrt_lim hgInf.ne'
  rw [div_self hgInf.ne'] at hdiv
  exact hdiv

private lemma tendsto_rpow_mul_integral_nonneg_zero {α digamma gInf : ℝ} {g : ℝ → ℝ}
    (hα0 : α < 0) (hrel : α < -1 - digamma) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf)) :
    Tendsto (fun s : ℝ => s ^ α * ∫ τ in (0 : ℝ)..s, g τ) atTop (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hg_lim.eventually (Metric.ball_mem_nhds gInf one_pos))
  let R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0 : 0 < R := by linarith
  let C₁ : ℝ := |gInf| + 1
  have hC₁ : 0 < C₁ := by positivity
  let γ : ℝ := max digamma (-1 + (-α) / 2)
  have hγ_dig : digamma ≤ γ := le_max_left _ _
  have hγ_gt : -1 < γ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hαγ_lt : α + (γ + 1) < 0 := by
    dsimp only [γ]
    rcases le_total digamma (-1 + (-α) / 2) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hg_bd : ∀ τ : ℝ, R ≤ τ → g τ ≤ C₁ * τ ^ γ := fun τ hτ => by
    have hτ1 : 1 ≤ τ := hR1.trans hτ
    have hτ0 : 0 < τ := by linarith
    have hdist := hR₀ τ ((le_max_left R₀ 1).trans hτ)
    rw [Real.dist_eq, abs_lt] at hdist
    have hpow : τ ^ (-digamma) * g τ ≤ C₁ := by linarith [le_abs_self gInf]
    have hg_le : g τ ≤ C₁ * τ ^ digamma := by
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hτ0 digamma).le
      rwa [mul_assoc (τ ^ (-digamma)), mul_comm (g τ), ← mul_assoc (τ ^ (-digamma)),
        ← Real.rpow_add hτ0, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
    exact hg_le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hτ1 hγ_dig) hC₁.le)
  let I₀ : ℝ := ∫ τ in (0 : ℝ)..R, g τ
  have hi0R : IntervalIntegrable g volume 0 R :=
    (hg_cont.mono (Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc hR0.le
  have hbd : ∀ᶠ s : ℝ in atTop, 0 ≤ s ^ α * (∫ τ in (0 : ℝ)..s, g τ) ∧
      s ^ α * (∫ τ in (0 : ℝ)..s, g τ) ≤ s ^ α * I₀ + (C₁ / (γ + 1)) * s ^ (α + (γ + 1)) := by
    filter_upwards [eventually_ge_atTop R] with s hs
    have hs0 : 0 < s := lt_of_lt_of_le hR0 hs
    have hi0s : IntervalIntegrable g volume 0 s :=
      (hg_cont.mono (Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc hs0.le
    have hiRs : IntervalIntegrable g volume R s :=
      hi0s.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hR0.le, hs⟩)))
    refine ⟨mul_nonneg (Real.rpow_nonneg hs0.le _) (intervalIntegral.integral_nonneg hs0.le
      fun τ hτ => (hg_pos τ hτ.1).le), ?_⟩
    have hsplit : ∫ τ in (0 : ℝ)..s, g τ = I₀ + ∫ τ in R..s, g τ :=
      (intervalIntegral.integral_add_adjacent_intervals hi0R hiRs).symm
    have hrpow_int : IntervalIntegrable (fun τ : ℝ => C₁ * τ ^ γ) volume R s :=
      (intervalIntegral.intervalIntegrable_rpow' hγ_gt).const_mul C₁
    have hRs_le : ∫ τ in R..s, g τ ≤ (C₁ / (γ + 1)) * s ^ (γ + 1) := by
      have hm := intervalIntegral.integral_mono_on hs hiRs hrpow_int fun τ hτ => hg_bd τ hτ.1
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hγ_gt)] at hm
      have hdiv : C₁ * ((s ^ (γ + 1) - R ^ (γ + 1)) / (γ + 1)) ≤ (C₁ / (γ + 1)) * s ^ (γ + 1) := by
        have hsub : s ^ (γ + 1) - R ^ (γ + 1) ≤ s ^ (γ + 1) :=
          sub_le_self _ (Real.rpow_nonneg hR0.le _)
        have hγ1 : 0 ≤ γ + 1 := by linarith
        calc C₁ * ((s ^ (γ + 1) - R ^ (γ + 1)) / (γ + 1))
          _ ≤ C₁ * (s ^ (γ + 1) / (γ + 1)) := by gcongr
          _ = (C₁ / (γ + 1)) * s ^ (γ + 1) := by ring
      exact hm.trans hdiv
    rw [hsplit, mul_add]
    refine add_le_add le_rfl ?_
    calc s ^ α * ∫ τ in R..s, g τ
      _ ≤ s ^ α * ((C₁ / (γ + 1)) * s ^ (γ + 1)) :=
          mul_le_mul_of_nonneg_left hRs_le (Real.rpow_nonneg hs0.le _)
      _ = (C₁ / (γ + 1)) * (s ^ α * s ^ (γ + 1)) := by ring
      _ = (C₁ / (γ + 1)) * s ^ (α + (γ + 1)) := by rw [← Real.rpow_add hs0]
  have h1 : Tendsto (fun s : ℝ => s ^ α * I₀) atTop (𝓝 0) := by
    simpa [show -(-α) = α by ring] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < -α)).mul_const I₀
  have h2 : Tendsto (fun s : ℝ => (C₁ / (γ + 1)) * s ^ (α + (γ + 1))) atTop (𝓝 0) := by
    simpa [show -( -(α + (γ + 1)) ) = α + (γ + 1) by ring] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < -(α + (γ + 1)))).const_mul (C₁ / (γ + 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using h1.add h2)
    (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)

private lemma tendsto_twoTimeCorr_initRelevant_general {d : ℕ} [NeZero d] {g : ℝ → ℝ}
    {α digamma gInf : ℝ} (v T : ℝ) {y : ℝ} (hy : 1 < y) (hα1 : -1 < α) (hα0 : α < 0)
    (hrel : isInitialNoiseRelevant α digamma) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf)) {k₀ : ℝ}
    (hk0 : k₀ ≠ 0) (q : ℝ → Fin d → ℝ) (hq0 : ∀ᶠ s in atTop, q s 0 = (y * s - s)⁻¹ * k₀)
    (hdisp : Tendsto (fun s : ℝ => (dispOmegaSymm (q s) - perpNormSq (q s)) * (y * s + s))
      atTop (𝓝 0))
    (hM : ∃ M : ℝ, ∀ᶠ s in atTop, 2 * dispOmegaSymm (q s) * s ≤ M) :
    Tendsto (fun s : ℝ =>
      twoTimeCorr (preferredBias d v) T g (fun r => initCorrFourier1D α (r 0)) (y * s) s (q s) /
        corrInitFourier v α (kummerInitCoeff α) gInf digamma (y * s) s (q s 0) (perpNormSq (q s)))
      atTop (𝓝 1) := by
  have hexp := tendsto_twoTimeCorr_exp_ratio v hy hq0 hdisp
  have hsqrt := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_g_sqrt_prefactor hg_pos hgInf hg_lim hy)
  have hq0_lim : Tendsto (fun s : ℝ => q s 0) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hτ : Tendsto (fun s : ℝ => (y * s - s)⁻¹ * k₀) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp ((tendsto_id.const_mul_atTop
          (by linarith : 0 < y - 1)).congr fun s => by dsimp only [id]; ring)).mul_const k₀
      exact hτ.congr' (hq0.mono fun _ h => h.symm)
    · filter_upwards [eventually_gt_atTop 0, hq0] with s hs hqs
      rw [hqs]
      exact mul_ne_zero (inv_ne_zero (by nlinarith)) hk0
  have hinit : Tendsto (fun s : ℝ => initCorrFourier1D α (q s 0) / initCorrSmallMom α (q s 0))
      atTop (𝓝 1) := (tendsto_initCorrFourier1D_div_smallMom hα1).comp hq0_lim
  obtain ⟨M, hMs⟩ := hM
  have hint_zero : Tendsto (fun s : ℝ =>
      (|q s 0| ^ α)⁻¹ * ∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (q s) * τ) * g τ)
      atTop (𝓝 0) := by
    have hker := tendsto_rpow_mul_integral_nonneg_zero hα0
      ((isInitialNoiseRelevant_def _ _).mp hrel) hg_cont hg_pos hg_lim
    let Ck : ℝ := (((y - 1)⁻¹ * |k₀|) ^ α)⁻¹ * Real.exp M
    have hbd : ∀ᶠ s : ℝ in atTop,
        0 ≤ (|q s 0| ^ α)⁻¹ * ∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (q s) * τ) * g τ ∧
        (|q s 0| ^ α)⁻¹ * ∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (q s) * τ) * g τ ≤
          Ck * (s ^ α * ∫ τ in (0 : ℝ)..s, g τ) := by
      filter_upwards [eventually_gt_atTop 0, hq0, hMs] with s hs hqs hMq
      have hqs0 : 0 < |q s 0| := by
        rw [hqs, abs_mul]
        exact mul_pos (abs_pos.mpr (inv_ne_zero (by nlinarith))) (abs_pos.mpr hk0)
      have hpow_inv : (|q s 0| ^ α)⁻¹ = (((y - 1)⁻¹ * |k₀|) ^ α)⁻¹ * s ^ α := by
        have habs : |q s 0| = ((y - 1)⁻¹ * |k₀|) * s⁻¹ := by
          rw [hqs, abs_mul, show y * s - s = (y - 1) * s by ring, mul_inv, abs_mul,
            abs_of_pos (inv_pos.mpr (by linarith : 0 < y - 1)), abs_of_pos (inv_pos.mpr hs)]
          ring
        rw [habs, Real.mul_rpow (by positivity) (inv_pos.mpr hs).le, Real.inv_rpow hs.le,
          mul_inv, inv_inv]
      have hi1 : IntervalIntegrable (fun τ : ℝ => Real.exp (2 * dispOmegaSymm (q s) * τ) * g τ)
          volume 0 s :=
        ((by fun_prop : Continuous fun τ : ℝ =>
          Real.exp (2 * dispOmegaSymm (q s) * τ)).continuousOn.mul
          (hg_cont.mono Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc hs.le
      have hi2 : IntervalIntegrable (fun τ : ℝ => Real.exp M * g τ) volume 0 s :=
        ((hg_cont.mono Set.Icc_subset_Ici_self).const_mul (Real.exp M)).intervalIntegrable_of_Icc
          hs.le
      have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (q s) * τ) * g τ :=
        intervalIntegral.integral_nonneg hs.le fun τ hτ =>
          mul_nonneg (Real.exp_pos _).le (hg_pos τ hτ.1).le
      have hint_le : ∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (q s) * τ) * g τ ≤
          Real.exp M * ∫ τ in (0 : ℝ)..s, g τ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hs.le hi1 hi2 fun τ hτ =>
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
            ((mul_le_mul_of_nonneg_left hτ.2 (mul_nonneg two_pos.le
              (dispOmegaSymm_nonneg _))).trans hMq)) (hg_pos τ hτ.1).le
      refine ⟨mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hqs0.le _)) hint_nn, ?_⟩
      rw [hpow_inv]
      calc (((y - 1)⁻¹ * |k₀|) ^ α)⁻¹ * s ^ α *
            ∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (q s) * τ) * g τ
        _ ≤ (((y - 1)⁻¹ * |k₀|) ^ α)⁻¹ * s ^ α * (Real.exp M * ∫ τ in (0 : ℝ)..s, g τ) := by
            gcongr
        _ = Ck * (s ^ α * ∫ τ in (0 : ℝ)..s, g τ) := by dsimp only [Ck]; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hker.const_mul Ck) (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)
  have hbr : Tendsto (fun s : ℝ =>
      ((initCorrFourier1D α (q s 0) +
          2 * T * ∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (q s) * τ) * g τ) /
        (kummerInitCoeff α * |q s 0| ^ α) : ℝ)) atTop (𝓝 1) := by
    have hsum := hinit.add ((hint_zero.const_mul (2 * T / kummerInitCoeff α)))
    rw [mul_zero, add_zero] at hsum
    refine hsum.congr fun s => ?_
    rw [initCorrSmallMom_def]; ring
  have htot := (hexp.mul hsqrt).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hbr)
  simp only [mul_one, Complex.ofReal_one] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hq0] with s hs hqs
  have hys : 0 < y * s := by positivity
  have hqs0 : |q s 0| ≠ 0 := by
    rw [hqs]; exact abs_ne_zero.mpr (mul_ne_zero (inv_ne_zero (by nlinarith)) hk0)
  have hpow_ne : (y * s * s) ^ (-digamma / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hsq_ne : Real.sqrt (g (y * s) * g s) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (hg_pos _ hys.le) (hg_pos _ hs.le))).ne'
  have hc_ne : kummerInitCoeff α ≠ 0 := (kummerInitCoeff_pos hα1).ne'
  have hrp_ne : |q s 0| ^ α ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr (abs_ne_zero.mp hqs0)) _).ne'
  have hreal : (gInf / (Real.sqrt (g (y * s) * g s) * (y * s * s) ^ (-digamma / 2))) *
      ((initCorrFourier1D α (q s 0) +
        2 * T * ∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (q s) * τ) * g τ) /
        (kummerInitCoeff α * |q s 0| ^ α)) =
      ((initCorrFourier1D α (q s 0) +
        2 * T * ∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (q s) * τ) * g τ) /
        Real.sqrt (g (y * s) * g s)) /
        ((y * s * s) ^ (-digamma / 2) * (kummerInitCoeff α / gInf * |q s 0| ^ α)) := by
    field_simp [hgInf.ne', hpow_ne, hsq_ne, hc_ne, hrp_ne]
  have hreal_c :
      ((gInf / (Real.sqrt (g (y * s) * g s) * (y * s * s) ^ (-digamma / 2)) : ℝ) : ℂ) *
        (((initCorrFourier1D α (q s 0) +
          2 * T * ∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (q s) * τ) * g τ) /
          (kummerInitCoeff α * |q s 0| ^ α) : ℝ) : ℂ) =
      ((((initCorrFourier1D α (q s 0) +
          2 * T * ∫ τ in (0 : ℝ)..s, Real.exp (2 * dispOmegaSymm (q s) * τ) * g τ) /
          Real.sqrt (g (y * s) * g s)) /
          ((y * s * s) ^ (-digamma / 2) * (kummerInitCoeff α / gInf * |q s 0| ^ α)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hreal]
  rw [twoTimeCorr_def, corrInitFourier_def]
  dsimp only [Function.comp_def]
  rw [mul_assoc, hreal_c]
  push_cast
  have hden_ne : ((((y * s * s) ^ (-digamma / 2) *
      (kummerInitCoeff α / gInf * |q s 0| ^ α) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast mul_ne_zero hpow_ne (mul_ne_zero (div_ne_zero hc_ne hgInf.ne') hrp_ne)
  field_simp [Complex.exp_ne_zero, hden_ne,
    (by exact_mod_cast hsq_ne : ((Real.sqrt (g (y * s) * g s) : ℝ) : ℂ) ≠ 0)]

/-- Initial-noise-relevant meta-conformal two-time correlator scaling limit (`gl:C-ini`,
L563–570) with $\tau = y s - s$ and $q = \tau^{-1} k$. -/
theorem tendsto_twoTimeCorr_initRelevant_metaConformal {d : ℕ} [NeZero d] {g : ℝ → ℝ}
    {α digamma gInf : ℝ} (v T : ℝ) {y : ℝ} (hy : 1 < y) (hα1 : -1 < α) (hα0 : α < 0)
    (hrel : isInitialNoiseRelevant α digamma) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf)) {k : Fin d → ℝ}
    (hk0 : k 0 ≠ 0) :
    Tendsto (fun s : ℝ =>
      twoTimeCorr (preferredBias d v) T g (fun r => initCorrFourier1D α (r 0))
          (y * s) s ((y * s - s)⁻¹ • k) /
        corrInitFourier v α (kummerInitCoeff α) gInf digamma (y * s) s
          (((y * s - s)⁻¹ • k) 0) (perpNormSq ((y * s - s)⁻¹ • k))) atTop (𝓝 1) := by
  have hτ : Tendsto (fun s : ℝ => y * s - s) atTop atTop :=
    (tendsto_id.const_mul_atTop (by linarith : 0 < y - 1)).congr fun s => by
      dsimp only [id]; ring
  have hq_lim : Tendsto (fun s : ℝ => (y * s - s) • ((y * s - s)⁻¹ • k)) atTop (𝓝 k) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun s hs => by
      dsimp only; rw [smul_smul, mul_inv_cancel₀ (by nlinarith), one_smul])
  have hdisp_τ := tendsto_dispOmegaSymm_mul_metaConformal hτ hq_lim
  have hdisp_s : Tendsto (fun s : ℝ => dispOmegaSymm ((y * s - s)⁻¹ • k) * s) atTop (𝓝 0) := by
    have hlim := hdisp_τ.mul_const (y - 1)⁻¹
    rw [zero_mul] at hlim
    refine hlim.congr' ((eventually_gt_atTop 0).mono fun s hs => ?_)
    dsimp only
    rw [mul_assoc, show (y * s - s) * (y - 1)⁻¹ = s by
      field_simp [(by linarith : y - 1 ≠ 0)]]
  have hperp_lim : Tendsto (fun s : ℝ => perpNormSq ((y * s - s)⁻¹ • k) * (y * s + s))
      atTop (𝓝 0) := by
    have heq : ∀ᶠ s : ℝ in atTop,
        perpNormSq ((y * s - s)⁻¹ • k) * (y * s + s) =
          perpNormSq k * ((y + 1) / (y - 1)) * (y * s - s)⁻¹ :=
      (eventually_gt_atTop 0).mono fun s hs => by
        rw [perpNormSq_def, perpNormSq_def, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs
        · simp
        · simp only [Pi.smul_apply, smul_eq_mul]; field_simp [(by linarith : y - 1 ≠ 0), hs.ne']
    have hlim := (tendsto_inv_atTop_zero.comp hτ).const_mul (perpNormSq k * ((y + 1) / (y - 1)))
    rw [mul_zero] at hlim
    exact hlim.congr' (heq.mono fun _ h => h.symm)
  have hdisp : Tendsto (fun s : ℝ =>
      (dispOmegaSymm ((y * s - s)⁻¹ • k) - perpNormSq ((y * s - s)⁻¹ • k)) * (y * s + s))
      atTop (𝓝 0) := by
    have hdisp_sum : Tendsto (fun s : ℝ => dispOmegaSymm ((y * s - s)⁻¹ • k) * (y * s + s))
        atTop (𝓝 0) := by
      have h1 := hdisp_s.mul_const (y + 1)
      rw [zero_mul] at h1
      exact h1.congr fun s => by ring
    simpa [sub_mul] using hdisp_sum.sub hperp_lim
  have h2 : Tendsto (fun s : ℝ => 2 * dispOmegaSymm ((y * s - s)⁻¹ • k) * s) atTop (𝓝 0) := by
    simpa [mul_assoc] using hdisp_s.const_mul 2
  exact tendsto_twoTimeCorr_initRelevant_general v T hy hα1 hα0 hrel hg_cont hg_pos hgInf hg_lim
    hk0 (fun s => (y * s - s)⁻¹ • k) (Eventually.of_forall fun _ => rfl) hdisp
    ⟨1, h2 (Iic_mem_nhds one_pos)⟩

/-- Initial-noise-relevant meta-Schrödinger two-time correlator scaling limit (`gl:C-ini`,
L581–593) with $q_0 = \tau^{-1} k_0$ and $q_\perp = \tau^{-1/2} k_\perp$ ($\tau = y s - s$). -/
theorem tendsto_twoTimeCorr_initRelevant_metaSchrodinger {d : ℕ} [NeZero d] {g : ℝ → ℝ}
    {α digamma gInf : ℝ} (v T : ℝ) {y : ℝ} (hy : 1 < y) (hα1 : -1 < α) (hα0 : α < 0)
    (hrel : isInitialNoiseRelevant α digamma) (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf)) {k : Fin d → ℝ}
    (hk0 : k 0 ≠ 0) :
    Tendsto (fun s : ℝ =>
      twoTimeCorr (preferredBias d v) T g (fun r => initCorrFourier1D α (r 0))
          (y * s) s (msScaleQ (y * s - s) k) /
        corrInitFourier v α (kummerInitCoeff α) gInf digamma (y * s) s
          (msScaleQ (y * s - s) k 0) (perpNormSq (msScaleQ (y * s - s) k))) atTop (𝓝 1) := by
  have hτ : Tendsto (fun s : ℝ => y * s - s) atTop atTop :=
    (tendsto_id.const_mul_atTop (by linarith : 0 < y - 1)).congr fun s => by
      dsimp only [id]; ring
  have hdisp_τ := tendsto_dispOmegaSymm_mul_metaSchrodinger hτ k
  have hperp_τ : ∀ᶠ s : ℝ in atTop,
      perpNormSq (msScaleQ (y * s - s) k) * (y * s - s) = perpNormSq k :=
    (eventually_gt_atTop 0).mono fun s hs => by
      have hτ0 : 0 < y * s - s := by nlinarith
      rw [perpNormSq_def, perpNormSq_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [msScaleQ_apply]; split_ifs
      · simp
      · rw [mul_pow, ← Real.rpow_natCast ((y * s - s) ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hτ0.le,
          show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        field_simp [hτ0.ne']
  have hdisp : Tendsto (fun s : ℝ =>
      (dispOmegaSymm (msScaleQ (y * s - s) k) - perpNormSq (msScaleQ (y * s - s) k)) *
        (y * s + s)) atTop (𝓝 0) := by
    have hdiff := (hdisp_τ.sub
      (tendsto_const_nhds.congr' (hperp_τ.mono fun _ h => h.symm))).mul_const ((y + 1) / (y - 1))
    rw [sub_self, zero_mul] at hdiff
    exact hdiff.congr' ((eventually_gt_atTop 0).mono fun s hs => by
      dsimp only; rw [← sub_mul, mul_assoc,
        show (y * s - s) * ((y + 1) / (y - 1)) = y * s + s by
          field_simp [(by linarith : y - 1 ≠ 0)]])
  have hdisp_s : Tendsto (fun s : ℝ => 2 * dispOmegaSymm (msScaleQ (y * s - s) k) * s) atTop
      (𝓝 (2 * perpNormSq k * (y - 1)⁻¹)) := by
    have hlim := (hdisp_τ.const_mul 2).mul_const (y - 1)⁻¹
    refine hlim.congr' ((eventually_gt_atTop 0).mono fun s hs => ?_)
    dsimp only
    rw [mul_assoc 2, mul_assoc (dispOmegaSymm _),
      show (y * s - s) * (y - 1)⁻¹ = s by field_simp [(by linarith : y - 1 ≠ 0)],
      ← mul_assoc 2]
  have hq0 : ∀ᶠ s : ℝ in atTop, msScaleQ (y * s - s) k 0 = (y * s - s)⁻¹ * k 0 :=
    Eventually.of_forall fun s => by rw [msScaleQ_apply]; simp
  exact tendsto_twoTimeCorr_initRelevant_general v T hy hα1 hα0 hrel hg_cont hg_pos hgInf hg_lim
    hk0 (fun s => msScaleQ (y * s - s) k) hq0 hdisp
    ⟨2 * perpNormSq k * (y - 1)⁻¹ + 1, hdisp_s (Iic_mem_nhds (by linarith))⟩

end CorrelatorScalingLimits

end Papers.arxiv_2305_18155

end
