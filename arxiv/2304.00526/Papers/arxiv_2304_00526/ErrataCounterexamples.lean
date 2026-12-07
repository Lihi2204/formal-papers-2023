module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "Stable Densities, Fractional Integrals and the Mittag-Leffler Function",
arXiv:2304.00526v3 (2023), https://arxiv.org/abs/2304.00526v3. Original paper copyright (c) 2023
Nomvelo Karabo Sibisi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_00526.GammaMixture

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2304_00526.LaplaceUniqueness

/-!
# Boundary Behavior, Section 2.2 Counterexamples, and Non-Vacuity Witnesses

This module documents the analytical boundary behavior in Nomvelo Karabo Sibisi, *Stable Densities,
Fractional Integrals and the Mittag-Leffler Function* (`arXiv:2304.00526v3`), together with
concrete intended-domain non-vacuity witnesses under standard Lean axioms:

1. **Boundary trichotomy at $x = 0$ in Theorem 1**: behavior of the
   Gamma-scale mixture $M_{\alpha, \mu}^\nu(x \mid \lambda)$ relative to the Prabhakar kernel
   $\mathcal{E}_{\alpha, \beta + \theta}^{\gamma + \theta / \alpha}(x \mid \lambda) =
   x^{\beta + \theta - 1} E_{\alpha, \beta + \theta}^{\gamma + \theta / \alpha}(-\lambda x^\alpha)$
   under $\nu = \beta - \alpha \gamma \ge 0$, $\mu = \gamma + \theta / \alpha > 0$
   ($\nu + \alpha \mu = \beta + \theta > 0$) across $\beta + \theta > 1$, $\beta + \theta = 1$, and
   $0 < \beta + \theta < 1$.
2. **Section 2.2 boundary counterexamples**:
   - At $\alpha = 0$ in `\label{eq:ML}`, $\sum_{k=0}^\infty x^k / \Gamma(0 \cdot k + 1)$ reduces to
     the geometric series $\sum_{k=0}^\infty x^k$, converging to $(1 - x)^{-1}$ for $|x| < 1$ and
     diverging for all $|x| \ge 1$ (`hasSum_mittagLeffler_zero_alpha_of_abs_lt_one`,
     `not_summable_mittagLeffler_zero_alpha_of_one_le_abs`,
     `not_summable_mittagLeffler_zero_alpha_one`).
   - At $s = 0$ ($\mathrm{Re}(s) = 0$) in `\label{eq:LaplaceML}`, for every $0 < \alpha < 1$ and
     $\lambda \ge 0$, $\int_0^\infty E_\alpha(-\lambda x^\alpha)\,dx = +\infty$ and
     $x \mapsto e^{-0 \cdot x} E_\alpha(-\lambda x^\alpha)$ is not integrable on $(0, \infty)$,
     independent of any $0^{\alpha - 1}$ convention (`lintegral_mittagLefflerOneNeg_Ioi_eq_top`,
     `not_integrableOn_mittagLefflerOneNeg_Ioi`,
     `not_integrableOn_mittagLefflerOneNeg_half_zero_s`).
3. **Intended-domain joint non-vacuity witnesses**: simultaneous satisfiability of all strict
   four-parameter hypotheses in both $\beta + \theta = 1$ and $\beta + \theta > 1$ regimes
   (`intendedDomain_fourParam_witness`, `intendedDomain_fourParam_continuous_witness`).

## Source correspondence

* `MittagLeffler-RL.tex`:
  - `\label{eq:ML}`: boundary $\alpha = 0$ geometric-series reduction and divergence for $|x| \ge 1$
    (`hasSum_mittagLeffler_zero_alpha_of_abs_lt_one`,
    `not_summable_mittagLeffler_zero_alpha_of_one_le_abs`,
    `not_summable_mittagLeffler_zero_alpha_one`).
  - `\label{eq:LaplaceML}`: divergence of $\int_0^\infty e^{-sx} E_\alpha(-\lambda x^\alpha)\,dx$ at
    the boundary $s = 0$ ($\mathrm{Re}(s) = 0$) for $0 < \alpha < 1$, $\lambda \ge 0$
    (`lintegral_mittagLefflerOneNeg_Ioi_eq_top`, `not_integrableOn_mittagLefflerOneNeg_Ioi`,
    `not_integrableOn_mittagLefflerOneNeg_half_zero_s`).
  - `\label{thm:ML4par}`, `\label{eq:MLmixture}`: boundary behavior at $x = 0$ when
    $\beta + \theta \le 1$ versus $\beta + \theta > 1$.
  - `\label{prop:RLstable}`, `\label{cor:ML4parMoments}`:
    `rlMixture_pos`, `intendedDomain_fourParam_witness`,
    `intendedDomain_fourParam_continuous_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2304_00526

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Positivity and Analytic Right-Hand Limits at the Origin -/

/-- At scale $\lambda = 0$ and $x = 1$, the Gamma mixture $M_{\alpha, \mu}^\nu(1 \mid 0)$ equals
$\Gamma(\nu + \alpha \mu)^{-1}$. -/
theorem rlMixture_zero_lam_one {α ν μ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) :
    rlMixture α ν μ 0 1 = (Real.Gamma (ν + α * μ))⁻¹ := by
  rw [rlMixture_def, ← integral_threeParamDensity_eq hα0 hα1 hν hαν hμ]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [unnormGammaDensity_of_pos ht, threeParamDensity_of_pos ht, zero_mul, neg_zero,
    Real.exp_zero, mul_one]
  ring

/-- Strict positivity of $M_{\alpha, \mu}^\nu(x \mid \lambda)$ for all $0 < \alpha \le 1$,
$\nu \ge 0$ (with $\nu > 0$ when $\alpha = 1$), $\mu > 0$, $\lambda \ge 0$, and $x > 0$. -/
theorem rlMixture_pos {α ν μ lam x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) (hlam : 0 ≤ lam) (hx : 0 < x) :
    0 < rlMixture α ν μ lam x := by
  rw [rlMixture_scale_x hα0 hα1 hν hαν hμ hlam hx]
  refine mul_pos (Real.rpow_pos_of_pos hx _) ?_
  set u : ℝ := lam * x ^ α
  have hu : 0 ≤ u := mul_nonneg hlam (Real.rpow_nonneg hx.le α)
  have hnn : 0 ≤ rlMixture α ν μ u 1 := rlMixture_nonneg hα1 hν hαν hμ u 1
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hint := integrableOn_rlStable_mul_unnormGammaDensity hα0 hα1 hν hαν hμ hu one_pos
  have hae_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ rlStable α ν t 1 * unnormGammaDensity μ u t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
      mul_nonneg (rlStable_nonneg hα1 hν hαν ht 1) (unnormGammaDensity_nonneg hμ u t)
  have hae_zero : (fun t ↦ rlStable α ν t 1 * unnormGammaDensity μ u t) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] fun _ ↦ (0 : ℝ) :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nn hint).mp hzero.symm
  have hae_dens : threeParamDensity α ν μ =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_zero] with t (ht : 0 < t) ht0
    have hgam_pos : 0 < unnormGammaDensity μ u t := by
      rw [unnormGammaDensity_of_pos ht]
      have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
      positivity
    have hrl0 : rlStable α ν t 1 = 0 :=
      (mul_eq_zero.mp ht0).resolve_right hgam_pos.ne'
    rw [threeParamDensity_of_pos ht, hrl0, mul_zero, zero_mul]
  have hint_eq : ∫ t in Ioi (0 : ℝ), threeParamDensity α ν μ t = 0 := by
    rw [integral_congr_ae hae_dens, integral_zero]
  rw [integral_threeParamDensity_eq hα0 hα1 hν hαν hμ] at hint_eq
  have hGpos : 0 < (Real.Gamma (ν + α * μ))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (by positivity))
  exact hGpos.ne' hint_eq

private lemma tendsto_rlMixture_scale_one_nhdsGT_zero {α ν μ lam : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) (hlam : 0 ≤ lam) :
    Tendsto (fun x : ℝ ↦ rlMixture α ν μ (lam * x ^ α) 1) (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.Gamma (ν + α * μ))⁻¹)) := by
  have hcont_one : ContinuousWithinAt (fun u ↦ rlMixture α ν μ u 1) (Ici (0 : ℝ)) 0 :=
    (isContinuousCompletelyMonotoneOnIoi_rlMixture_one hα0 hα1 hν hαν hμ).continuousOn 0
      self_mem_Ici
  have harg_cont : Continuous (fun x : ℝ ↦ lam * x ^ α) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le)
  have harg_zero : lam * (0 : ℝ) ^ α = 0 := by rw [Real.zero_rpow hα0.ne', mul_zero]
  have harg : Tendsto (fun x : ℝ ↦ lam * x ^ α) (𝓝[>] (0 : ℝ)) (𝓝[≥] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := (harg_cont.continuousWithinAt :
          ContinuousWithinAt (fun x : ℝ ↦ lam * x ^ α) (Ioi (0 : ℝ)) 0).tendsto
      rwa [harg_zero] at h
    · exact eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦
        mul_nonneg hlam (Real.rpow_nonneg hx.le α)
  simpa only [Function.comp_def, rlMixture_zero_lam_one hα0 hα1 hν hαν hμ] using
    hcont_one.tendsto.comp harg

/-- When $\nu + \alpha \mu > 1$, the Gamma mixture $x \mapsto M_{\alpha, \mu}^\nu(x \mid \lambda)$
is continuous on the closed half-line $[0, \infty)$ (matching its value $0$ at $x = 0$). -/
theorem continuousOn_rlMixture_Ici_of_one_lt {α ν μ lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (hgt : 1 < ν + α * μ) :
    ContinuousOn (rlMixture α ν μ lam) (Ici (0 : ℝ)) := by
  have hcont_one : ContinuousOn (fun u ↦ rlMixture α ν μ u 1) (Ici (0 : ℝ)) :=
    (isContinuousCompletelyMonotoneOnIoi_rlMixture_one hα0 hα1 hν hαν hμ).continuousOn
  have hpow : ContinuousOn (fun x : ℝ ↦ x ^ (ν + α * μ - 1)) (Ici (0 : ℝ)) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
  have harg : ContinuousOn (fun x : ℝ ↦ lam * x ^ α) (Ici (0 : ℝ)) :=
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le)).continuousOn
  have hmaps : MapsTo (fun x : ℝ ↦ lam * x ^ α) (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
    fun x (hx : 0 ≤ x) ↦ mul_nonneg hlam (Real.rpow_nonneg hx α)
  refine (hpow.mul (hcont_one.comp harg hmaps)).congr fun x (hx : 0 ≤ x) ↦ ?_
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [Pi.mul_apply, Function.comp_apply]
    rw [rlMixture_zero hα0 hα1 hν μ lam, Real.zero_rpow (by linarith), zero_mul]
  · exact rlMixture_scale_x hα0 hα1 hν hαν hμ hlam hx_pos

/-- Right-hand limit at $0^+$ in the critical boundary case $\nu + \alpha \mu = 1$: for all
$0 < \alpha \le 1$, $\nu \ge 0$ (with $\nu > 0$ when $\alpha = 1$), $\mu > 0$, and
$\lambda \ge 0$ satisfying $\nu + \alpha \mu = 1$, $\lim_{x \to 0^+}
M_{\alpha, \mu}^\nu(x \mid \lambda) = 1$, independent of any $0^0$ convention. -/
theorem tendsto_rlMixture_nhdsGT_zero_of_eq_one {α ν μ lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (hsum : ν + α * μ = 1) :
    Tendsto (rlMixture α ν μ lam) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hlim := tendsto_rlMixture_scale_one_nhdsGT_zero hα0 hα1 hν hαν hμ hlam
  rw [hsum, Real.Gamma_one, inv_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [rlMixture_scale_x hα0 hα1 hν hαν hμ hlam hx, hsum, sub_self, Real.rpow_zero, one_mul]

/-- Jump discontinuity at $x = 0$ when $\nu + \alpha \mu = 1$: since
$M_{\alpha, \mu}^\nu(0 \mid \lambda) = 0$ whereas $\lim_{x \to 0^+}
M_{\alpha, \mu}^\nu(x \mid \lambda) = 1$, the mixture is not right-continuous at $0$. -/
theorem not_continuousWithinAt_rlMixture_zero_of_eq_one {α ν μ lam : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (hsum : ν + α * μ = 1) :
    ¬ ContinuousWithinAt (rlMixture α ν μ lam) (Ici (0 : ℝ)) 0 := by
  intro hcont
  have hlim0 : Tendsto (rlMixture α ν μ lam) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hcont.mono Ioi_subset_Ici_self).tendsto
    rwa [rlMixture_zero hα0 hα1 hν μ lam] at h
  have hlim1 := tendsto_rlMixture_nhdsGT_zero_of_eq_one hα0 hα1 hν hαν hμ hlam hsum
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hlim1 hlim0
  exact one_ne_zero h10

/-- Divergence to $+\infty$ at $0^+$ in the subcritical case $\nu + \alpha \mu < 1$: for all
$0 < \alpha \le 1$, $\nu \ge 0$ (with $\nu > 0$ when $\alpha = 1$), $\mu > 0$, and
$\lambda \ge 0$ satisfying $\nu + \alpha \mu < 1$, $\lim_{x \to 0^+}
M_{\alpha, \mu}^\nu(x \mid \lambda) = +\infty$. -/
theorem tendsto_rlMixture_nhdsGT_zero_atTop_of_lt_one {α ν μ lam : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (hlt : ν + α * μ < 1) :
    Tendsto (rlMixture α ν μ lam) (𝓝[>] (0 : ℝ)) atTop := by
  have hpow_atTop : Tendsto (fun x : ℝ ↦ x ^ (ν + α * μ - 1)) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  set c : ℝ := (Real.Gamma (ν + α * μ))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.Gamma_pos_of_pos (by positivity))
  have hscale_lim :
      Tendsto (fun x : ℝ ↦ rlMixture α ν μ (lam * x ^ α) 1) (𝓝[>] (0 : ℝ)) (𝓝 c) :=
    tendsto_rlMixture_scale_one_nhdsGT_zero hα0 hα1 hν hαν hμ hlam
  have hev_ge : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      (c / 2) * x ^ (ν + α * μ - 1) ≤ rlMixture α ν μ lam x := by
    have hev_c : ∀ᶠ x in 𝓝[>] (0 : ℝ), c / 2 < rlMixture α ν μ (lam * x ^ α) 1 :=
      hscale_lim.eventually (Ioi_mem_nhds (half_lt_self hc))
    filter_upwards [self_mem_nhdsWithin, hev_c] with x (hx : 0 < x) hxc
    rw [rlMixture_scale_x hα0 hα1 hν hαν hμ hlam hx, mul_comm (x ^ (ν + α * μ - 1))]
    exact mul_le_mul_of_nonneg_right hxc.le (Real.rpow_nonneg hx.le (ν + α * μ - 1))
  exact tendsto_atTop_mono' _ hev_ge (hpow_atTop.const_mul_atTop (half_pos hc))

/-! ### 2. Concrete Boundary Counterexamples at $x = 0$ -/

/-- At $(\alpha, \beta, \gamma, \theta, \lambda) = (1/2, 1, 1, 0, 1)$, all mixture and
stable-density integral expressions vanish identically at $x = 0$. -/
theorem rlMixture_and_densityIntegral_half_zero :
    rlMixture (1 / 2) (1 - (1 / 2) * 1) (1 + 0 / (1 / 2)) 1 0 = 0 ∧
      rlMixture (1 / 2) (1 / 2) 1 1 0 = 0 ∧
      ((0 : ℝ) / (1 / 2)) *
        (∫ t in Ioi (0 : ℝ),
          oneSidedStableDensity (1 / 2) 1 ((0 : ℝ) * t ^ (-(1 / (1 / 2 : ℝ)))) *
            t ^ (-(1 / (1 / 2 : ℝ)) - 1) * Real.exp (-(1 * t))) = 0 ∧
      (∫ t in Ioi (0 : ℝ),
        oneSidedStableDensity (1 / 2) 1 ((0 : ℝ) * t ^ (-(1 / (1 / 2 : ℝ)))) *
          t ^ (-(1 / (1 / 2 : ℝ)) - 1) * Real.exp (-(1 * t))) = 0 := by
  have h1 : rlMixture (1 / 2) (1 / 2) 1 1 0 = 0 :=
    rlMixture_zero (by norm_num) (by norm_num) (by norm_num) 1 1
  have hsub : (1 : ℝ) - (1 / 2) * 1 = 1 / 2 := by norm_num
  have hadd : (1 : ℝ) + 0 / (1 / 2) = 1 := by norm_num
  have hint0 :
      (∫ t in Ioi (0 : ℝ),
        oneSidedStableDensity (1 / 2) 1 ((0 : ℝ) * t ^ (-(1 / (1 / 2 : ℝ)))) *
          t ^ (-(1 / (1 / 2 : ℝ)) - 1) * Real.exp (-(1 * t))) = 0 := by
    have hcongr :
        (∫ t in Ioi (0 : ℝ),
          oneSidedStableDensity (1 / 2) 1 ((0 : ℝ) * t ^ (-(1 / (1 / 2 : ℝ)))) *
            t ^ (-(1 / (1 / 2 : ℝ)) - 1) * Real.exp (-(1 * t))) =
        ∫ _ in Ioi (0 : ℝ), (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [zero_mul, oneSidedStableDensity_zero_right (by norm_num) (by norm_num) 1,
          zero_mul, zero_mul]
    rw [hcongr, integral_zero]
  refine ⟨?_, h1, ?_, hint0⟩
  · rw [hsub, hadd, h1]
  · rw [hint0, mul_zero]

/-- Pointwise boundary discrepancy at $x = 0$ for $(\alpha, \beta, \gamma, \theta, \lambda) =
(1/2, 1, 1, 0, 1)$ (satisfying $0 < \alpha < 1$, $\alpha \gamma \le \beta$,
$-\alpha \gamma < \theta$, $\lambda \ge 0$, and $\beta + \theta = 1$): both
$E_{1/2}(-0^{1/2})$ and $\mathcal{E}_{1/2, 1}^1(0 \mid 1)$ equal $1$, whereas
$M_{1/2, 1}^{1/2}(0 \mid 1) = 0$. -/
theorem rlMixture_half_zero_ne_mittagLefflerOne :
    Real.mittagLefflerOne (1 / 2) (-1 * (0 : ℝ) ^ (1 / 2 : ℝ)) = 1 ∧
      prabhakarKernelNeg (1 / 2) (1 + 0) (1 + 0 / (1 / 2)) 1 0 = 1 ∧
      rlMixture (1 / 2) (1 / 2) 1 1 0 ≠
        Real.mittagLefflerOne (1 / 2) (-1 * (0 : ℝ) ^ (1 / 2 : ℝ)) ∧
      rlMixture (1 / 2) (1 / 2) 1 1 0 ≠ prabhakarKernelNeg (1 / 2) 1 1 1 0 ∧
      rlMixture (1 / 2) (1 - (1 / 2) * 1) (1 + 0 / (1 / 2)) 1 0 ≠
        prabhakarKernelNeg (1 / 2) (1 + 0) (1 + 0 / (1 / 2)) 1 0 := by
  have hml : Real.mittagLefflerOne (1 / 2) (-1 * (0 : ℝ) ^ (1 / 2 : ℝ)) = 1 := by
    rw [Real.zero_rpow (by norm_num), mul_zero, Real.mittagLefflerOne_zero]
  have hpk : prabhakarKernelNeg (1 / 2) 1 1 1 0 = 1 := by
    rw [prabhakarKernelNeg_one_one, hml]
  have hpk_comp : prabhakarKernelNeg (1 / 2) (1 + 0) (1 + 0 / (1 / 2)) 1 0 = 1 := by
    norm_num [hpk]
  have hrl : rlMixture (1 / 2) (1 / 2) 1 1 0 = 0 :=
    rlMixture_and_densityIntegral_half_zero.2.1
  have hrl_comp : rlMixture (1 / 2) (1 - (1 / 2) * 1) (1 + 0 / (1 / 2)) 1 0 = 0 :=
    rlMixture_and_densityIntegral_half_zero.1
  refine ⟨hml, hpk_comp, ?_, ?_, ?_⟩
  · rw [hrl, hml]; exact zero_ne_one
  · rw [hrl, hpk]; exact zero_ne_one
  · rw [hrl_comp, hpk_comp]; exact zero_ne_one

/-- Analytic right-hand limit at $0^+$ of $x \mapsto E_\alpha(-\lambda x^\alpha)$ and
$x \mapsto x^{1 - 1} E_{\alpha, 1}^1(-\lambda x^\alpha)$ for any $\alpha > 0$ and
$\lambda \in \mathbb{R}$, evaluated strictly on $x > 0$ (with no $0^0$ evaluation). -/
theorem tendsto_mittagLefflerOne_rpow_nhdsGT_zero {α : ℝ} (hα0 : 0 < α) (lam : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.mittagLefflerOne α (-lam * x ^ α)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) - 1) * Real.prabhakar α 1 1 (-lam * x ^ α))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcont : Continuous fun x : ℝ ↦ Real.mittagLefflerOne α (-lam * x ^ α) :=
    (Real.contDiff_mittagLefflerOne hα0).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le))
  have hml : Tendsto (fun x : ℝ ↦ Real.mittagLefflerOne α (-lam * x ^ α))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (hcont.continuousWithinAt :
      ContinuousWithinAt (fun x : ℝ ↦ Real.mittagLefflerOne α (-lam * x ^ α))
        (Ioi (0 : ℝ)) 0).tendsto
    rwa [Real.zero_rpow hα0.ne', mul_zero, Real.mittagLefflerOne_zero] at h
  refine ⟨hml, hml.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x (_ : 0 < x)
  rw [sub_self, Real.rpow_zero, one_mul, Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]

/-- Concrete right-hand limit and jump discontinuity at $x = 0$ for
$(\alpha, \nu, \mu, \lambda) = (1/2, 1/2, 1, 1)$ (corresponding to
$\alpha = 1/2, \beta = 1, \gamma = 1, \theta = 0, \lambda = 1$):
$\lim_{x \to 0^+} M_{1/2, 1}^{1/2}(x \mid 1) = 1$ whereas $M_{1/2, 1}^{1/2}(0 \mid 1) = 0$. -/
theorem tendsto_rlMixture_half_nhdsGT_zero :
    Tendsto (rlMixture (1 / 2) (1 / 2) 1 1) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      ¬ ContinuousWithinAt (rlMixture (1 / 2) (1 / 2) 1 1) (Ici (0 : ℝ)) 0 :=
  ⟨tendsto_rlMixture_nhdsGT_zero_of_eq_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    not_continuousWithinAt_rlMixture_zero_of_eq_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete divergence at $0^+$ for $(\alpha, \nu, \mu, \lambda) = (1/2, 0, 1, 1)$
(corresponding to $\alpha = 1/2, \beta = 1/2, \gamma = 1, \theta = 0, \lambda = 1$, where
$\beta - \alpha \gamma = 0$, $\gamma + \theta / \alpha = 1 > 0$, and
$\beta + \theta = 1/2 \in (0, 1)$): $\lim_{x \to 0^+} M_{1/2, 1}^0(x \mid 1) = +\infty$ while
$M_{1/2, 1}^0(0 \mid 1) = 0$. -/
theorem tendsto_rlMixture_half_zero_order_nhdsGT_zero_atTop :
    Tendsto (rlMixture (1 / 2) 0 1 1) (𝓝[>] (0 : ℝ)) atTop ∧
      rlMixture (1 / 2) 0 1 1 0 = 0 :=
  ⟨tendsto_rlMixture_nhdsGT_zero_atTop_of_lt_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    rlMixture_zero (by norm_num) (by norm_num) (by norm_num) 1 1⟩

/-! ### 3. Section 2.2 Boundary Counterexamples (`\label{eq:ML}` and `\label{eq:LaplaceML}`) -/

/-- At the boundary $\alpha = 0$ in `\label{eq:ML}`, the defining Mittag-Leffler series
$\sum_{k=0}^\infty x^k / \Gamma(0 \cdot k + 1)$ reduces to the geometric series
$\sum_{k=0}^\infty x^k$ and converges to $(1 - x)^{-1}$ whenever $|x| < 1$. -/
theorem hasSum_mittagLeffler_zero_alpha_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ x ^ k / Real.Gamma (0 * (k : ℝ) + 1)) (1 - x)⁻¹ := by
  simpa [zero_mul, zero_add, Real.Gamma_one, div_one] using hasSum_geometric_of_abs_lt_one hx

/-- At the boundary $\alpha = 0$ in `\label{eq:ML}`, the defining Mittag-Leffler series
$\sum_{k=0}^\infty x^k / \Gamma(0 \cdot k + 1)$ fails to be summable for every $x \in \mathbb{R}$
with $1 \le |x|$ (in contrast to $\alpha > 0$, where $E_\alpha(x)$ is entire on $\mathbb{R}$). -/
theorem not_summable_mittagLeffler_zero_alpha_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    ¬ Summable (fun k : ℕ ↦ x ^ k / Real.Gamma (0 * (k : ℝ) + 1)) := by
  simp only [zero_mul, zero_add, Real.Gamma_one, div_one, summable_geometric_iff_norm_lt_one,
    Real.norm_eq_abs, not_lt]
  exact hx

/-- Concrete boundary counterexample at $(\alpha, x) = (0, 1)$ in `\label{eq:ML}`:
$\sum_{k=0}^\infty 1^k / \Gamma(0 \cdot k + 1)$ is not summable. -/
theorem not_summable_mittagLeffler_zero_alpha_one :
    ¬ Summable (fun k : ℕ ↦ (1 : ℝ) ^ k / Real.Gamma (0 * (k : ℝ) + 1)) :=
  not_summable_mittagLeffler_zero_alpha_of_one_le_abs (by norm_num)

private lemma mittagLefflerOneNeg_eq_rlMixture_of_pos {α lam x : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hlam : 0 ≤ lam) (hx : 0 < x) :
    Real.mittagLefflerOne α (-lam * x ^ α) = rlMixture α (1 - α) 1 lam x := by
  set s₀ : ℝ := (lam + 1) ^ (1 / α)
  have hlam1 : 0 < lam + 1 := by linarith
  have hs₀ : 0 < s₀ := Real.rpow_pos_of_pos hlam1 _
  have hs₀_pow : s₀ ^ α = lam + 1 := by
    dsimp only [s₀]
    rw [← Real.rpow_mul hlam1.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hlt_of_ge : ∀ {s : ℝ}, s₀ ≤ s → lam < s ^ α := fun {s} hs ↦ by
    have hpow : s₀ ^ α ≤ s ^ α := Real.rpow_le_rpow hs₀.le hs hα0.le
    linarith [hs₀_pow]
  have hν : 0 ≤ 1 - α := by linarith
  have hαν : α = 1 → 0 < 1 - α := fun h1 ↦ absurd h1 hα1.ne
  have hf_cont : ContinuousOn (fun y : ℝ ↦ Real.mittagLefflerOne α (-lam * y ^ α))
      (Ioi (0 : ℝ)) := by
    refine (continuousOn_prabhakarKernelNeg_Ioi hα0 1 1 lam).congr fun y _ ↦ ?_
    exact (prabhakarKernelNeg_one_one α lam y).symm
  have hg_cont : ContinuousOn (rlMixture α (1 - α) 1 lam) (Ioi (0 : ℝ)) :=
    continuousOn_rlMixture_Ioi hα0 hα1.le hν hαν one_pos hlam
  have hf_int : IntegrableOn
      (fun y : ℝ ↦ Real.exp (-(s₀ * y)) * Real.mittagLefflerOne α (-lam * y ^ α))
      (Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_neg_mul_prabhakarKernelNeg_of_lt hα0 one_pos one_pos hlam hs₀
      (hlt_of_ge le_rfl)).congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [prabhakarKernelNeg_one_one]
  have hg_int : IntegrableOn
      (fun y : ℝ ↦ Real.exp (-(s₀ * y)) * rlMixture α (1 - α) 1 lam y)
      (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_neg_mul_rlMixture hα0 hα1.le hν hαν one_pos hlam hs₀
  have hlap : ∀ s ≥ s₀,
      ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * Real.mittagLefflerOne α (-lam * y ^ α) =
        ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * rlMixture α (1 - α) 1 lam y := by
    intro s hs
    have hs_pos : 0 < s := hs₀.trans_le hs
    rw [laplace_mittagLefflerOneNeg_of_lt hα0 hlam hs_pos (hlt_of_ge hs),
      laplace_rlMixture hα0 hα1.le hν hαν one_pos hlam hs_pos, neg_sub, Real.rpow_one]
  exact eqOn_Ioi_of_laplace_eq hs₀ hf_cont hg_cont hf_int hg_int hlap hx

/-- Divergence to $+\infty$ of the improper integral
$\int_0^\infty E_\alpha(-\lambda x^\alpha)\,dx$ for every $0 < \alpha < 1$ and $\lambda \ge 0$,
establishing that the boundary point $s = 0$ ($\mathrm{Re}(s) = 0$) in `\label{eq:LaplaceML}` has
a divergent Laplace integral independent of any $0^{\alpha - 1}$ convention. -/
theorem lintegral_mittagLefflerOneNeg_Ioi_eq_top {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 ≤ lam) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.mittagLefflerOne α (-lam * x ^ α)) = ⊤ := by
  set I : ℝ≥0∞ :=
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.mittagLefflerOne α (-lam * x ^ α))
  have hν : 0 ≤ 1 - α := by linarith
  have hαν : α = 1 → 0 < 1 - α := fun h1 ↦ absurd h1 hα1.ne
  have hle_I : ∀ {s : ℝ}, 0 < s → ENNReal.ofReal (s ^ (α - 1) / (lam + s ^ α)) ≤ I := by
    intro s hs
    have hint := integrableOn_exp_neg_mul_rlMixture hα0 hα1.le hν hαν one_pos hlam hs
    have hlap := laplace_rlMixture hα0 hα1.le hν hαν one_pos hlam hs
    rw [neg_sub, Real.rpow_one] at hlap
    rw [← hlap, ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
        mul_nonneg (Real.exp_pos _).le (rlMixture_nonneg hα1.le hν hαν one_pos lam x))]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_)
    rw [mittagLefflerOneNeg_eq_rlMixture_of_pos hα0 hα1 hlam hx]
    refine ENNReal.ofReal_le_ofReal ?_
    exact mul_le_of_le_one_left (rlMixture_nonneg hα1.le hν hαν one_pos lam x)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hx.le)))
  by_contra hne
  have hI_eq : I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hne).symm
  have hlim : Tendsto (fun s : ℝ ↦ (lam + 1)⁻¹ * s ^ (α - 1)) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : α - 1 < 0)).const_mul_atTop
      (inv_pos.mpr (by linarith : 0 < lam + 1))
  have hmem :
      Ioo (0 : ℝ) 1 ∩ {s : ℝ | I.toReal + 1 ≤ (lam + 1)⁻¹ * s ^ (α - 1)} ∈ 𝓝[>] (0 : ℝ) :=
    Filter.inter_mem (Ioo_mem_nhdsGT one_pos) ((tendsto_atTop.mp hlim) (I.toReal + 1))
  obtain ⟨s, ⟨hs0, hs1⟩, hs_big⟩ := Filter.nonempty_of_mem hmem
  have hs_pow_le : s ^ α ≤ 1 := Real.rpow_le_one hs0.le hs1.le hα0.le
  have hs_div : (lam + 1)⁻¹ * s ^ (α - 1) ≤ s ^ (α - 1) / (lam + s ^ α) := by
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hs0.le _)
      (add_pos_of_nonneg_of_pos hlam (Real.rpow_pos_of_pos hs0 α)) (by linarith)
  have hbound : ENNReal.ofReal (I.toReal + 1) ≤ ENNReal.ofReal I.toReal := by
    calc ENNReal.ofReal (I.toReal + 1)
        ≤ ENNReal.ofReal (s ^ (α - 1) / (lam + s ^ α)) :=
          ENNReal.ofReal_le_ofReal (hs_big.trans hs_div)
      _ ≤ I := hle_I hs0
      _ = ENNReal.ofReal I.toReal := hI_eq
  have hcontra : I.toReal + 1 ≤ I.toReal :=
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hbound
  linarith

/-- Non-integrability on $(0, \infty)$ of the boundary Laplace integrand
$x \mapsto e^{-0 \cdot x} E_\alpha(-\lambda x^\alpha)$ at $s = 0$ ($\mathrm{Re}(s) = 0$) in
`\label{eq:LaplaceML}` for all $0 < \alpha < 1$ and $\lambda \ge 0$. -/
theorem not_integrableOn_mittagLefflerOneNeg_Ioi {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 ≤ lam) :
    ¬ IntegrableOn (fun x : ℝ ↦ Real.exp (-(0 * x)) * Real.mittagLefflerOne α (-lam * x ^ α))
      (Ioi (0 : ℝ)) volume := by
  intro hint
  have hν : 0 ≤ 1 - α := by linarith
  have hαν : α = 1 → 0 < 1 - α := fun h1 ↦ absurd h1 hα1.ne
  have hfin : ∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.mittagLefflerOne α (-lam * x ^ α)) < ⊤ := by
    refine lt_of_eq_of_lt ?_ hint.2
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hnn : 0 ≤ Real.mittagLefflerOne α (-lam * x ^ α) := by
      rw [mittagLefflerOneNeg_eq_rlMixture_of_pos hα0 hα1 hlam hx]
      exact rlMixture_nonneg hα1.le hν hαν one_pos lam x
    dsimp only
    rw [zero_mul, neg_zero, Real.exp_zero, one_mul, Real.eNorm_eq_ofReal hnn]
  exact hfin.ne (lintegral_mittagLefflerOneNeg_Ioi_eq_top hα0 hα1 hlam)

/-- Concrete boundary counterexample at $(\alpha, \lambda, s) = (1/2, 1, 0)$ (satisfying
$0 < \alpha < 1$, $\lambda \ge 0$, and $\mathrm{Re}(s) = 0$ in `\label{eq:LaplaceML}`):
$\int_0^\infty E_{1/2}(-x^{1/2})\,dx = +\infty$ and the Laplace integrand at $s = 0$ is not
integrable on $(0, \infty)$. -/
theorem not_integrableOn_mittagLefflerOneNeg_half_zero_s :
    (∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.mittagLefflerOne (1 / 2) (-1 * x ^ (1 / 2 : ℝ)))) = ⊤ ∧
      ¬ IntegrableOn
        (fun x : ℝ ↦ Real.exp (-(0 * x)) *
          Real.mittagLefflerOne (1 / 2) (-1 * x ^ (1 / 2 : ℝ)))
        (Ioi (0 : ℝ)) volume :=
  ⟨lintegral_mittagLefflerOneNeg_Ioi_eq_top (by norm_num) (by norm_num) (by norm_num),
    not_integrableOn_mittagLefflerOneNeg_Ioi (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### 4. Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Non-degenerate four-parameter witness $(\alpha, \beta, \gamma, \theta, \lambda) =
(1/2, 3/2, 2, -1/2, 1)$ (with $0 < \alpha < 1$, $\theta \ne 0$, $\beta - \alpha \gamma = 1/2 > 0$,
$\gamma + \theta / \alpha = 1 > 0$, $\beta + \theta = 1 > 0$, and $\lambda = 1 > 0$)
simultaneously instantiating the four-parameter scaling, Gamma-mixture positivity, total mass,
Laplace-transform representation, and unilateral Laplace-transform identities on canonical
carriers. -/
theorem intendedDomain_fourParam_witness :
    let α : ℝ := 1 / 2
    let β : ℝ := 3 / 2
    let γ : ℝ := 2
    let θ : ℝ := -1 / 2
    let lam : ℝ := 1
    (0 < α ∧ α < 1 ∧ 0 < γ ∧ θ ≠ 0 ∧
        0 < β - α * γ ∧ 0 < γ + θ / α ∧ 0 < β + θ ∧ 0 < lam) ∧
      0 < rlMixture α (β - α * γ) (γ + θ / α) lam 1 ∧
      (∫ t in Ioi (0 : ℝ), threeParamDensity α (β - α * γ) (γ + θ / α) t) =
        (Real.Gamma (β + θ))⁻¹ ∧
      TauCeti.RepresentsLaplace
        (threeParamMeasureNNReal α (β - α * γ) (γ + θ / α))
        (fun u ↦ rlMixture α (β - α * γ) (γ + θ / α) u 1) ∧
      (∫ x in Ioi (0 : ℝ),
          Real.exp (-(4 * x)) * rlMixture α (β - α * γ) (γ + θ / α) lam x) = 1 / 6 ∧
      (∫ x in Ioi (0 : ℝ),
          Real.exp (-(4 * x)) * prabhakarKernelNeg α (β + θ) (γ + θ / α) lam x) = 1 / 6 := by
  dsimp only
  have hsub : (3 / 2 : ℝ) - 1 / 2 * 2 = 1 / 2 := by norm_num
  have hdiv : (2 : ℝ) + -1 / 2 / (1 / 2) = 1 := by norm_num
  have hsum : (3 / 2 : ℝ) + -1 / 2 = 1 := by norm_num
  have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4neghalf : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), h4half]
    norm_num
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsub, hdiv]
    exact rlMixture_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) one_pos
  · rw [hsub, hdiv, hsum,
      integral_threeParamDensity_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)]
    norm_num
  · rw [hsub, hdiv]
    exact representsLaplace_threeParamMeasureNNReal (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · rw [hsub, hdiv,
      laplace_rlMixture (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num),
      h4neghalf, h4half]
    norm_num
  · rw [hsum, hdiv,
      laplace_prabhakarKernelNeg_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by linarith [h4half])]
    have hexp : (1 / 2 : ℝ) * 1 - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hexp, h4neghalf, h4half]
    norm_num

/-- Non-degenerate four-parameter witness $(\alpha, \beta, \gamma, \theta, \lambda) =
(1/2, 2, 2, -1/2, 1)$ in the continuous-at-origin regime $\beta + \theta = 3/2 > 1$, confirming
simultaneous satisfiability of all strict four-parameter constraints together with continuity of
$x \mapsto M_{\alpha, \gamma + \theta / \alpha}^{\beta - \alpha \gamma}(x \mid \lambda)$ on
$[0, \infty)$ and vanishing of both the mixture and the Prabhakar kernel at $x = 0$. -/
theorem intendedDomain_fourParam_continuous_witness :
    let α : ℝ := 1 / 2
    let β : ℝ := 2
    let γ : ℝ := 2
    let θ : ℝ := -1 / 2
    let lam : ℝ := 1
    (0 < α ∧ α < 1 ∧ 0 < γ ∧ θ ≠ 0 ∧
        0 < β - α * γ ∧ 0 < γ + θ / α ∧ 1 < β + θ ∧ 0 < lam) ∧
      0 < rlMixture α (β - α * γ) (γ + θ / α) lam 1 ∧
      ContinuousOn (rlMixture α (β - α * γ) (γ + θ / α) lam) (Ici (0 : ℝ)) ∧
      rlMixture α (β - α * γ) (γ + θ / α) lam 0 =
        prabhakarKernelNeg α (β + θ) (γ + θ / α) lam 0 := by
  dsimp only
  have hsub : (2 : ℝ) - 1 / 2 * 2 = 1 := by norm_num
  have hdiv : (2 : ℝ) + -1 / 2 / (1 / 2) = 1 := by norm_num
  have hsum : (2 : ℝ) + -1 / 2 = 3 / 2 := by norm_num
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [hsub, hdiv]
    exact rlMixture_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) one_pos
  · rw [hsub, hdiv]
    exact continuousOn_rlMixture_Ici_of_one_lt (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hsub, hdiv, hsum,
      rlMixture_zero (by norm_num) (by norm_num) (by norm_num) 1 1,
      prabhakarKernelNeg_def, Real.prabhakarKernel_zero_of_one_lt (by norm_num)]

end Papers.arxiv_2304_00526
