module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Svante Janson, "On a central limit theorem in renewal theory", arXiv:2305.13229,
https://arxiv.org/abs/2305.13229. Original paper copyright (c) 2023 Svante Janson, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2305.13229/README.md. -/

public import PaperLib.Probability.Renewal.StoppedWalkMoments
public import Papers.arxiv_2305_13229.CentralLimitTheorem

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Independence.InfinitePi

/-!
# Moment Convergence and Self-Normalized CLT (`arXiv:2305.13229`, Section 3)

This module formalizes Section 3 of Svante Janson, *On a central limit theorem in renewal theory*
(`main.tex`, `arXiv:2305.13229v1`).

1. **Theorem 3.1 (`\label{Tmom}`, Uniform integrability and moment convergence)**:
   Under `HasRegenerativeIncrements Z ξ P` with $r \ge 2$, $\mathbb{E}[\xi_0^r] < \infty$, and
   $\mathbb{E}[M_0^r] < \infty$ (0-indexed; paper $T_1, M_1$), the normalized fluctuations
   $$\{|(Z(t) - a t) / \sqrt{t}|^r : t \ge 1\}$$
   are uniformly integrable
   (`HasRegenerativeIncrements.uniformIntegrable_rpow_abs_sub_mul_div_sqrt`), via the stopping time
   $\tau(t) = N(t) + 1$, the decomposition `\eqref{d13}` into a stopped centered sum $Z''(t)$
   (`uniformIntegrable_abs_sum_range_renewalCountNat_succ_div_sqrt_rpow`) and the straddling cycle
   bound $2 Y_{N(t)} / \sqrt{t}$ (`uniformIntegrable_rpow_eval_renewalCountNat_div_sqrt`).
   Consequently, all absolute moments of order $0 \le p \le r$ and all integer moments of order
   $k \le r$ converge to the corresponding moments of $N(0, \sigma^2 / \mu)$
   (`tendsto_integral_abs_rpow_sub_mul_div_sqrt`, `tendsto_integral_pow_sub_mul_div_sqrt`).
2. **Corollary 3.2 (`\label{C2}`, Asymptotic mean, variance, and self-normalized CLT)**:
   When $\mathbb{E}[\xi_0^2] < \infty$ and $\mathbb{E}[M_0^2] < \infty$, every $Z(t)$ belongs to
   $L^2(P)$ (`HasRegenerativeIncrements.memLp_two`), $\mathbb{E}[Z(t)] = a t + o(\sqrt{t})$
   (`tendsto_sub_mul_div_sqrt_integral`, `\eqref{c3}`),
   $\mathrm{Var}[Z(t)] = (\sigma^2/\mu + o(1)) t$ (`tendsto_variance_div`, `\eqref{c4}`), and when
   $\sigma^2 > 0$,
   $$(Z(t) - \mathbb{E}[Z(t)]) / \sqrt{\mathrm{Var}[Z(t)]} \xrightarrow{d} N(0, 1)$$
   (`tendstoInDistribution_sub_integral_div_sqrt_variance`, `\eqref{c2}`).
3. **Non-degenerate witness**: `HasRegenerativeIncrements.exists_moment_convergence_witness`
   verifies all hypotheses of Theorem 3.1 (for every $r \ge 2$) and Corollary 3.2 on a
   unit-interarrival Rademacher jump regenerative process.

## Main declarations

* **Theorem 3.1 (`\label{Tmom}`)**:
  `HasRegenerativeIncrements.uniformIntegrable_rpow_abs_sub_mul_div_sqrt`,
  `HasRegenerativeIncrements.tendsto_integral_abs_rpow_sub_mul_div_sqrt`,
  `HasRegenerativeIncrements.tendsto_integral_pow_sub_mul_div_sqrt`.
* **Corollary 3.2 (`\label{C2}`) and witness**:
  `HasRegenerativeIncrements.memLp_two`,
  `HasRegenerativeIncrements.integrable`,
  `HasRegenerativeIncrements.tendsto_sub_mul_div_sqrt_integral`,
  `HasRegenerativeIncrements.tendsto_variance_div`,
  `HasRegenerativeIncrements.tendstoInDistribution_sub_integral_div_sqrt_variance`,
  `HasRegenerativeIncrements.exists_moment_convergence_witness`.

## Source correspondence

All references point to `main.tex` (`arXiv:2305.13229v1`):
* Theorem `\label{Tmom}`, `\label{tmom1}`, and proof steps `\label{d1}`–`\label{d13}`
  (`main.tex` lines 1172–1238):
  `HasRegenerativeIncrements.uniformIntegrable_rpow_abs_sub_mul_div_sqrt`,
  `HasRegenerativeIncrements.tendsto_integral_abs_rpow_sub_mul_div_sqrt`,
  `HasRegenerativeIncrements.tendsto_integral_pow_sub_mul_div_sqrt`.
* Corollary `\label{C2}`, `\label{c2}`, `\label{c3}`, and `\label{c4}`
  (`main.tex` lines 1240–1269):
  `HasRegenerativeIncrements.memLp_two`, `HasRegenerativeIncrements.integrable`,
  `HasRegenerativeIncrements.tendsto_sub_mul_div_sqrt_integral`,
  `HasRegenerativeIncrements.tendsto_variance_div`,
  `HasRegenerativeIncrements.tendstoInDistribution_sub_integral_div_sqrt_variance`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_13229

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Moment inequalities and pathwise decomposition (`\label{d1}`–`\label{d13}`) -/

section MomentHelpers

private lemma add_rpow_le_mul_add {p u v : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ p ≤ 2 ^ (p - 1) * (u ^ p + v ^ p) := by
  have hc := (convexOn_rpow hp).2 (mem_Ici.mpr hu) (mem_Ici.mpr hv)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * u + 1 / 2 * v = (u + v) / 2 by ring,
    Real.div_rpow (add_nonneg hu hv) zero_le_two] at hc
  have h2p : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos two_pos p
  have hm := mul_le_mul_of_nonneg_left hc h2p.le
  rwa [mul_div_cancel₀ _ h2p.ne', show (2 : ℝ) ^ p * (1 / 2 * u ^ p + 1 / 2 * v ^ p) =
    2 ^ (p - 1) * (u ^ p + v ^ p) by rw [Real.rpow_sub two_pos, Real.rpow_one]; ring] at hm

private lemma integrable_of_nonneg_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    {p r : ℝ} (hp0 : 0 ≤ p) (hpr : p ≤ r)
    (hfr : Integrable (fun ω ↦ (f ω) ^ r) P) :
    Integrable (fun ω ↦ (f ω) ^ p) P := by
  have hnorm_r : Integrable (fun ω ↦ ‖f ω‖ ^ r) P :=
    hfr.congr (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hf_nn ω)])
  exact (integrable_norm_rpow_of_le hf.aestronglyMeasurable hp0 (hp0.trans hpr) hpr hnorm_r).congr
    (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hf_nn ω)])

private lemma integrable_rpow_abs_add_of_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {r : ℝ} (hr : 1 ≤ r)
    (hfr : Integrable (fun ω ↦ |f ω| ^ r) P) (hgr : Integrable (fun ω ↦ |g ω| ^ r) P) :
    Integrable (fun ω ↦ |f ω + g ω| ^ r) P := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hmeas : Measurable (fun ω ↦ |f ω + g ω| ^ r) :=
    (continuous_abs.measurable.comp (hf.add hg)).pow_const r
  refine ((hfr.add hgr).const_mul ((2 : ℝ) ^ (r - 1))).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (f ω) (g ω)) hr0).trans
    (add_rpow_le_mul_add hr (abs_nonneg (f ω)) (abs_nonneg (g ω)))

private lemma integrable_rpow_abs_sub_of_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {r : ℝ} (hr : 1 ≤ r)
    (hfr : Integrable (fun ω ↦ |f ω| ^ r) P) (hgr : Integrable (fun ω ↦ |g ω| ^ r) P) :
    Integrable (fun ω ↦ |f ω - g ω| ^ r) P := by
  have hneg : Measurable (fun ω ↦ -g ω) := hg.neg
  simpa only [sub_eq_add_neg, abs_neg] using
    integrable_rpow_abs_add_of_rpow hf hneg hr hfr
      (hgr.congr (Eventually.of_forall fun ω ↦ by dsimp only; rw [abs_neg]))

private lemma uniformIntegrable_const_mul {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ι → Ω → ℝ} (hg : UniformIntegrable g 1 P) {c : ℝ} (hc : 0 ≤ c) :
    UniformIntegrable (fun i ω ↦ c * g i ω) 1 P := by
  refine ⟨?_, ?_⟩
  · rw [unifIntegrable_iff]
    intro ε hε
    by_cases hc0 : c = 0
    · refine ⟨1, zero_lt_one, fun i s _ ↦ ?_⟩
      have h0 : (fun ω ↦ c * g i ω) = 0 := by ext ω; simp [hc0]
      rw [h0, eLpNorm_zero]
      exact zero_le
    · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have hce_ne_zero : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
      obtain ⟨δ, hδ, hbound⟩ :=
        unifIntegrable_iff.mp hg.1 (ε := ε / ENNReal.ofReal c)
          (ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top)
      refine ⟨δ, hδ, fun i s hPs ↦ ?_⟩
      have hsmul : (fun ω ↦ c * g i ω) = c • g i := rfl
      rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc]
      calc ENNReal.ofReal c * eLpNorm (g i) 1 (P.restrict s)
          ≤ ENNReal.ofReal c * (ε / ENNReal.ofReal c) :=
            mul_le_mul_of_nonneg_left (hbound i s hPs) zero_le
        _ = ε := ENNReal.mul_div_cancel hce_ne_zero ENNReal.ofReal_ne_top
  · calc ⨆ i, eLpNorm (fun ω ↦ c * g i ω) 1 P
        ≤ ENNReal.ofReal c * ⨆ i, eLpNorm (g i) 1 P := iSup_le fun i ↦ by
          have hsmul : (fun ω ↦ c * g i ω) = c • g i := rfl
          rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc]
          exact mul_le_mul_of_nonneg_left (le_iSup (fun j ↦ eLpNorm (g j) 1 P) i) zero_le
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2

private lemma sum_centered_cycle_succ_eq {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0}
    (hZ0 : ∀ ω, Z 0 ω = 0) (a : ℝ) (n : ℕ) (ω : Ω) :
    (∑ k ∈ Finset.range (n + 1), (regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ))) =
      Z (arrival ξ (n + 1) ω) ω - a * (arrival ξ (n + 1) ω : ℝ) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← regenCycleSum_def,
    regenCycleSum_eq ξ (n + 1) (hZ0 ω), arrival_def, NNReal.coe_sum]

private lemma abs_sub_stopped_succ_approx_le {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}
    (hZ : HasRegenerativeIncrements Z ξ P) (a : ℝ) {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival ξ n ω) atTop atTop) (t : ℝ≥0) :
    |(Z t ω - a * (t : ℝ)) / √(t : ℝ) -
      (√(t : ℝ))⁻¹ * ∑ k ∈ Finset.range (renewalCountNat ξ t ω + 1),
        (regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ))| ≤
      2 * ((regenCycleSup Z ξ (renewalCountNat ξ t ω) ω +
        |a| * (ξ (renewalCountNat ξ t ω) ω : ℝ)) / √(t : ℝ)) := by
  let N := renewalCountNat ξ t ω
  rw [sum_centered_cycle_succ_eq hZ.zero_eq a N ω, inv_mul_eq_div, ← sub_div, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg (t : ℝ)), mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg (t : ℝ))
  have hrew : (Z t ω - a * (t : ℝ)) -
      (Z (arrival ξ (N + 1) ω) ω - a * (arrival ξ (N + 1) ω : ℝ)) =
      (Z t ω - Z (arrival ξ (N + 1) ω) ω) +
        a * ((arrival ξ (N + 1) ω : ℝ) - (t : ℝ)) := by ring
  rw [hrew]
  have h1 : |Z t ω - Z (arrival ξ (N + 1) ω) ω| ≤ 2 * regenCycleSup Z ξ N ω :=
    hZ.abs_sub_arrival_renewalCountNat_succ_le hω t
  have ht_ge : (arrival ξ N ω : ℝ) ≤ (t : ℝ) :=
    NNReal.coe_le_coe.mpr (arrival_renewalCountNat_le hω t)
  have ht_le : (t : ℝ) ≤ (arrival ξ N ω : ℝ) + (ξ N ω : ℝ) := by
    have hlt := (lt_arrival_renewalCountNat_succ hω t).le
    rw [arrival_succ] at hlt
    exact_mod_cast hlt
  have hdiff_nn : 0 ≤ (arrival ξ (N + 1) ω : ℝ) - (t : ℝ) := by
    have hlt := (lt_arrival_renewalCountNat_succ hω t).le
    linarith [show (t : ℝ) ≤ (arrival ξ (N + 1) ω : ℝ) by exact_mod_cast hlt]
  have hdiff_le : (arrival ξ (N + 1) ω : ℝ) - (t : ℝ) ≤ (ξ N ω : ℝ) := by
    have harr : (arrival ξ (N + 1) ω : ℝ) = (arrival ξ N ω : ℝ) + (ξ N ω : ℝ) := by
      rw [arrival_succ]; push_cast; rfl
    linarith
  have h2 : |a * ((arrival ξ (N + 1) ω : ℝ) - (t : ℝ))| ≤ |a| * (ξ N ω : ℝ) := by
    rw [abs_mul, abs_of_nonneg hdiff_nn]
    exact mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg a)
  have haξ_nn : 0 ≤ |a| * (ξ N ω : ℝ) := mul_nonneg (abs_nonneg a) (NNReal.coe_nonneg _)
  calc |(Z t ω - Z (arrival ξ (N + 1) ω) ω) + a * ((arrival ξ (N + 1) ω : ℝ) - (t : ℝ))|
      ≤ |Z t ω - Z (arrival ξ (N + 1) ω) ω| + |a * ((arrival ξ (N + 1) ω : ℝ) - (t : ℝ))| :=
        abs_add_le _ _
    _ ≤ 2 * regenCycleSup Z ξ N ω + |a| * (ξ N ω : ℝ) := add_le_add h1 h2
    _ ≤ 2 * (regenCycleSup Z ξ N ω + |a| * (ξ N ω : ℝ)) := by linarith

private lemma abs_sub_mul_div_sqrt_le {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}
    (hZ : HasRegenerativeIncrements Z ξ P) (a : ℝ) {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival ξ n ω) atTop atTop) (t : ℝ≥0) :
    |(Z t ω - a * (t : ℝ)) / √(t : ℝ)| ≤
      |(∑ k ∈ Finset.range (renewalCountNat ξ t ω + 1),
        (regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ))) / √(t : ℝ)| +
      2 * ((regenCycleSup Z ξ (renewalCountNat ξ t ω) ω +
        |a| * (ξ (renewalCountNat ξ t ω) ω : ℝ)) / √(t : ℝ)) := by
  let N := renewalCountNat ξ t ω
  let Z'' : ℝ := (√(t : ℝ))⁻¹ *
    ∑ k ∈ Finset.range (N + 1), (regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ))
  have h1 := abs_sub_stopped_succ_approx_le hZ a hω t
  have htri : |(Z t ω - a * (t : ℝ)) / √(t : ℝ)| ≤
      |Z''| + |(Z t ω - a * (t : ℝ)) / √(t : ℝ) - Z''| := by
    have heq : (Z t ω - a * (t : ℝ)) / √(t : ℝ) =
        Z'' + ((Z t ω - a * (t : ℝ)) / √(t : ℝ) - Z'') := by ring
    conv_lhs => rw [heq]
    exact abs_add_le _ _
  have hZ''_eq : |Z''| =
      |(∑ k ∈ Finset.range (N + 1), (regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ))) / √(t : ℝ)| := by
    dsimp only [Z'']; rw [inv_mul_eq_div]
  linarith

private lemma integrable_ξ_of_rpow {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}
    (hZ : HasRegenerativeIncrements Z ξ P) {r : ℝ} (hr : 1 ≤ r)
    (hT_r : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ r) P) :
    Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P := by
  have := hZ.isProbabilityMeasure
  simpa only [Real.rpow_one] using
    integrable_of_nonneg_rpow (hZ.measurable_ξ 0).coe_nnreal_real
      (fun ω ↦ NNReal.coe_nonneg (ξ 0 ω)) zero_le_one hr hT_r

private lemma integrable_regenCycleSup_of_rpow {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}
    (hZ : HasRegenerativeIncrements Z ξ P) {r : ℝ} (hr : 1 ≤ r)
    (hM_r : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ r) P) :
    Integrable (regenCycleSup Z ξ 0) P := by
  have := hZ.isProbabilityMeasure
  simpa only [Real.rpow_one] using
    integrable_of_nonneg_rpow (hZ.measurable_regenCycleSup 0) (hZ.regenCycleSup_nonneg 0)
      zero_le_one hr hM_r

private lemma integrable_eval_first_of_rpow {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}
    (hZ : HasRegenerativeIncrements Z ξ P) {r : ℝ} (hr : 1 ≤ r)
    (hM_r : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ r) P) :
    Integrable (fun ω ↦ Z (ξ 0 ω) ω) P := by
  have := hZ.isProbabilityMeasure
  have hM1 := integrable_regenCycleSup_of_rpow hZ hr hM_r
  have hZ0_eq : (fun ω ↦ Z (ξ 0 ω) ω) = regenCycleInc Z ξ 0 :=
    funext fun ω ↦ (regenCycleInc_zero ξ (hZ.zero_eq ω)).symm
  refine hM1.mono' (hZ0_eq ▸ (hZ.measurable_regenCycleInc 0).aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact hZ.abs_eval_first_le_regenCycleSup ω

private lemma memLp_two_centered_first_of_rpow {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}
    (hZ : HasRegenerativeIncrements Z ξ P) {r : ℝ} (hr : 2 ≤ r)
    (hT_r : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ r) P)
    (hM_r : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ r) P) :
    MemLp (fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ)) 2 P := by
  have := hZ.isProbabilityMeasure
  let a : ℝ := regenDrift Z ξ P
  have hZ0_eq : (fun ω ↦ Z (ξ 0 ω) ω) = regenCycleInc Z ξ 0 :=
    funext fun ω ↦ (regenCycleInc_zero ξ (hZ.zero_eq ω)).symm
  have hZ0_meas : Measurable (fun ω ↦ Z (ξ 0 ω) ω) := hZ0_eq ▸ hZ.measurable_regenCycleInc 0
  have hX_meas : Measurable (fun ω ↦ Z (ξ 0 ω) ω - a * (ξ 0 ω : ℝ)) :=
    hZ0_meas.sub (measurable_const.mul (hZ.measurable_ξ 0).coe_nnreal_real)
  rw [memLp_two_iff_integrable_sq hX_meas.aestronglyMeasurable]
  have hT2 : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P := by
    simpa only [Real.rpow_ofNat] using
      integrable_of_nonneg_rpow (hZ.measurable_ξ 0).coe_nnreal_real
        (fun ω ↦ NNReal.coe_nonneg (ξ 0 ω)) zero_le_two hr hT_r
  have hM2 : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ 2) P := by
    simpa only [Real.rpow_ofNat] using
      integrable_of_nonneg_rpow (hZ.measurable_regenCycleSup 0) (hZ.regenCycleSup_nonneg 0)
        zero_le_two hr hM_r
  refine ((hM2.add (hT2.const_mul (a ^ 2))).const_mul 2).mono'
    (hX_meas.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have habs : |Z (ξ 0 ω) ω - a * (ξ 0 ω : ℝ)| ≤
      regenCycleSup Z ξ 0 ω + |a| * (ξ 0 ω : ℝ) := by
    calc |Z (ξ 0 ω) ω - a * (ξ 0 ω : ℝ)|
        ≤ |Z (ξ 0 ω) ω| + |a * (ξ 0 ω : ℝ)| := abs_sub _ _
      _ = |Z (ξ 0 ω) ω| + |a| * (ξ 0 ω : ℝ) := by
          rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
      _ ≤ regenCycleSup Z ξ 0 ω + |a| * (ξ 0 ω : ℝ) :=
          add_le_add (hZ.abs_eval_first_le_regenCycleSup ω) le_rfl
  have hsq : (Z (ξ 0 ω) ω - a * (ξ 0 ω : ℝ)) ^ 2 ≤
      (regenCycleSup Z ξ 0 ω + |a| * (ξ 0 ω : ℝ)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have h2sq : (regenCycleSup Z ξ 0 ω + |a| * (ξ 0 ω : ℝ)) ^ 2 ≤
      2 * ((regenCycleSup Z ξ 0 ω) ^ 2 + a ^ 2 * (ξ 0 ω : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (regenCycleSup Z ξ 0 ω - |a| * (ξ 0 ω : ℝ)), sq_abs a]
  dsimp only [Pi.add_apply]
  linarith

end MomentHelpers

/-! ### 2. Theorem 3.1 (`\label{Tmom}`): Uniform Integrability and Moment Convergence -/

namespace HasRegenerativeIncrements

section Theorem3_1

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}

/-- **Theorem 3.1 (`\label{Tmom}`, uniform integrability `\eqref{tmom1}`)**: if `Z` has
regenerative increments over `ξ`, `2 ≤ r`, `Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ r) P`, and
`Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ r) P`, then the family of `r`-th powers
`|(Z t - regenDrift Z ξ P * t) / √t| ^ r` (`t ≥ 1`) is uniformly integrable in `L¹(P)`. -/
theorem uniformIntegrable_rpow_abs_sub_mul_div_sqrt
    (hZ : HasRegenerativeIncrements Z ξ P) {r : ℝ} (hr : 2 ≤ r)
    (hT_r : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ r) P)
    (hM_r : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ r) P) :
    UniformIntegrable
      (fun (t : Ici (1 : ℝ≥0)) ω ↦ |(Z t ω - regenDrift Z ξ P * (t : ℝ)) / √(t : ℝ)| ^ r) 1 P := by
  have := hZ.isProbabilityMeasure
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  let μ : ℝ := regenMean ξ P
  let a : ℝ := regenDrift Z ξ P
  have hT_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P := integrable_ξ_of_rpow hZ hr1 hT_r
  have hZ1_int : Integrable (fun ω ↦ Z (ξ 0 ω) ω) P := integrable_eval_first_of_rpow hZ hr1 hM_r
  have hμ_pos : 0 < μ := hZ.regenMean_pos hT_int
  let X : ℕ → Ω → ℝ := fun k ω ↦ regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦
    (hZ.measurable_regenCycleInc k).sub (measurable_const.mul (hZ.measurable_ξ k).coe_nnreal_real)
  have hφ_X : Measurable (fun p : ℝ≥0 × ℝ ↦ (p.1, p.2 - a * (p.1 : ℝ))) :=
    measurable_fst.prodMk
      (measurable_snd.sub (measurable_const.mul (measurable_coe_nnreal_real.comp measurable_fst)))
  have hX_indep : iIndepFun (fun k ω ↦ (ξ k ω, X k ω)) P :=
    hZ.iIndepFun_pair_inc.comp (fun _ p ↦ (p.1, p.2 - a * (p.1 : ℝ))) (fun _ ↦ hφ_X)
  have hX_id : ∀ k, IdentDistrib (fun ω ↦ (ξ k ω, X k ω)) (fun ω ↦ (ξ 0 ω, X 0 ω)) P P :=
    fun k ↦ (hZ.identDistrib_pair_inc k).comp hφ_X
  have hX0_eq : X 0 = fun ω ↦ Z (ξ 0 ω) ω - a * (ξ 0 ω : ℝ) :=
    funext fun ω ↦ by simp only [X, regenCycleInc_zero ξ (hZ.zero_eq ω)]
  have hX0_mean : ∫ ω, X 0 ω ∂P = 0 := by
    rw [hX0_eq, integral_sub hZ1_int (hT_int.const_mul a), integral_const_mul]
    have ha_mul : a * ∫ ω, (ξ 0 ω : ℝ) ∂P = ∫ ω, Z (ξ 0 ω) ω ∂P := by
      rw [show a = (∫ ω, Z (ξ 0 ω) ω ∂P) / μ from regenDrift_def Z ξ P, ← regenMean_def ξ P,
        div_mul_cancel₀ _ hμ_pos.ne']
    linarith
  have hM_abs_r : Integrable (fun ω ↦ |regenCycleSup Z ξ 0 ω| ^ r) P :=
    hM_r.congr (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [abs_of_nonneg (hZ.regenCycleSup_nonneg 0 ω)])
  have hT_abs_r : Integrable (fun ω ↦ |a * (ξ 0 ω : ℝ)| ^ r) P := by
    have hcongr : (fun ω ↦ |a * (ξ 0 ω : ℝ)| ^ r) = fun ω ↦ |a| ^ r * (ξ 0 ω : ℝ) ^ r := by
      ext ω
      rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _), Real.mul_rpow (abs_nonneg a)
        (NNReal.coe_nonneg _)]
    rw [hcongr]
    exact hT_r.const_mul (|a| ^ r)
  have hT_abs_r' : Integrable (fun ω ↦ |(|a| * (ξ 0 ω : ℝ))| ^ r) P :=
    hT_abs_r.congr (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [abs_mul, abs_mul, abs_abs])
  have hXr_int : Integrable (fun ω ↦ |X 0 ω| ^ r) P := by
    rw [hX0_eq]
    have hZ0_eq : (fun ω ↦ Z (ξ 0 ω) ω) = regenCycleInc Z ξ 0 :=
      funext fun ω ↦ (regenCycleInc_zero ξ (hZ.zero_eq ω)).symm
    have hZ0_meas : Measurable (fun ω ↦ Z (ξ 0 ω) ω) := hZ0_eq ▸ hZ.measurable_regenCycleInc 0
    have hZ0_r : Integrable (fun ω ↦ |Z (ξ 0 ω) ω| ^ r) P :=
      hM_r.mono' ((continuous_abs.measurable.comp hZ0_meas).pow_const r).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hZ.abs_eval_first_le_regenCycleSup ω) hr0)
    exact integrable_rpow_abs_sub_of_rpow hZ0_meas
      ((hZ.measurable_ξ 0).coe_nnreal_real.const_mul a) hr1 hZ0_r hT_abs_r
  have hUI_sum := uniformIntegrable_abs_sum_range_renewalCountNat_succ_div_sqrt_rpow
    hZ.measurable_ξ hX_meas hX_indep hX_id hZ.measure_ξ_zero_lt_one hr hX0_mean hXr_int
  let Y : ℕ → Ω → ℝ := fun k ω ↦ regenCycleSup Z ξ k ω + |a| * (ξ k ω : ℝ)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    (hZ.measurable_regenCycleSup k).add
      (measurable_const.mul (hZ.measurable_ξ k).coe_nnreal_real)
  have hφ_Y : Measurable (fun p : ℝ≥0 × ℝ ↦ (p.1, p.2 + |a| * (p.1 : ℝ))) :=
    measurable_fst.prodMk
      (measurable_snd.add (measurable_const.mul (measurable_coe_nnreal_real.comp measurable_fst)))
  have hY_indep : iIndepFun (fun k ω ↦ (ξ k ω, Y k ω)) P :=
    hZ.iIndepFun_pair_sup.comp (fun _ p ↦ (p.1, p.2 + |a| * (p.1 : ℝ))) (fun _ ↦ hφ_Y)
  have hY_id : ∀ k, IdentDistrib (fun ω ↦ (ξ k ω, Y k ω)) (fun ω ↦ (ξ 0 ω, Y 0 ω)) P P :=
    fun k ↦ (hZ.identDistrib_pair_sup k).comp hφ_Y
  have hYr_int : Integrable (fun ω ↦ |Y 0 ω| ^ r) P :=
    integrable_rpow_abs_add_of_rpow (hZ.measurable_regenCycleSup 0)
      ((hZ.measurable_ξ 0).coe_nnreal_real.const_mul |a|) hr1 hM_abs_r hT_abs_r'
  have hUI_rem := uniformIntegrable_rpow_eval_renewalCountNat_div_sqrt
    hZ.measurable_ξ hY_meas hY_indep hY_id hZ.measure_ξ_zero_lt_one hr hYr_int
  let c₁ : ℝ := 2 ^ (r - 1)
  let c₂ : ℝ := 2 ^ (r - 1) * 2 ^ r
  have hc₁ : 0 ≤ c₁ := Real.rpow_nonneg zero_le_two _
  have hc₂ : 0 ≤ c₂ := mul_nonneg hc₁ (Real.rpow_nonneg zero_le_two _)
  have hUI_g : UniformIntegrable
      (fun (t : Ici (1 : ℝ≥0)) ω ↦
        c₁ * |(∑ k ∈ Finset.range (renewalCountNat ξ t ω + 1), X k ω) / √(t : ℝ)| ^ r) 1 P :=
    uniformIntegrable_const_mul hUI_sum hc₁
  have hUI_h : UniformIntegrable
      (fun (t : Ici (1 : ℝ≥0)) ω ↦
        c₂ * (|Y (renewalCountNat ξ t ω) ω| / √(t : ℝ)) ^ r) 1 P :=
    uniformIntegrable_const_mul hUI_rem hc₂
  refine UniformIntegrable.of_le_add_nonneg
    (fun t ↦ ((continuous_abs.measurable.comp
      (((hZ.measurable_Z t).sub measurable_const).div_const (√(t : ℝ)))).pow_const
      r).aestronglyMeasurable)
    hUI_g hUI_h
    (fun _ ↦ Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
    (fun t ↦ ?_)
  filter_upwards [hZ.ae_tendsto_arrival_atTop] with ω hω
  let N := renewalCountNat ξ t ω
  have hY_nn : 0 ≤ Y N ω :=
    add_nonneg (hZ.regenCycleSup_nonneg N ω) (mul_nonneg (abs_nonneg a) (NNReal.coe_nonneg _))
  have hlin := abs_sub_mul_div_sqrt_le hZ a hω t
  have hpow1 : |(Z t ω - a * (t : ℝ)) / √(t : ℝ)| ^ r ≤
      (|(∑ k ∈ Finset.range (N + 1), X k ω) / √(t : ℝ)| +
        2 * (|Y N ω| / √(t : ℝ))) ^ r := by
    rw [abs_of_nonneg hY_nn]
    exact Real.rpow_le_rpow (abs_nonneg _) hlin hr0
  have hpow2 : (|(∑ k ∈ Finset.range (N + 1), X k ω) / √(t : ℝ)| +
      2 * (|Y N ω| / √(t : ℝ))) ^ r ≤
      c₁ * |(∑ k ∈ Finset.range (N + 1), X k ω) / √(t : ℝ)| ^ r +
        c₂ * (|Y N ω| / √(t : ℝ)) ^ r := by
    have hconv := add_rpow_le_mul_add hr1
      (abs_nonneg ((∑ k ∈ Finset.range (N + 1), X k ω) / √(t : ℝ)))
      (mul_nonneg zero_le_two (div_nonneg (abs_nonneg (Y N ω)) (Real.sqrt_nonneg (t : ℝ))))
    rw [Real.mul_rpow zero_le_two
      (div_nonneg (abs_nonneg (Y N ω)) (Real.sqrt_nonneg (t : ℝ)))] at hconv
    dsimp only [c₁, c₂]
    linarith
  exact hpow1.trans hpow2

/-- **Theorem 3.1 (`\label{Tmom}`, convergence of absolute moments of order `0 ≤ p ≤ r`)**:
under the hypotheses of `uniformIntegrable_rpow_abs_sub_mul_div_sqrt`, for any `0 ≤ p ≤ r` and
limit variable `W` distributed as `gaussianReal 0 (Var[Z (ξ 0) - a * ξ 0; P] / μ).toNNReal`,
`|W| ^ p` is integrable and `∫ |(Z t - a * t) / √t| ^ p ∂P → ∫ |W| ^ p ∂P'` as `t → ∞`. -/
theorem tendsto_integral_abs_rpow_sub_mul_div_sqrt
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZ : HasRegenerativeIncrements Z ξ P) {r p : ℝ} (hr : 2 ≤ r) (hp : 0 ≤ p) (hpr : p ≤ r)
    (hT_r : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ r) P)
    (hM_r : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ r) P)
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (gaussianReal 0
        (Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] / regenMean ξ P).toNNReal)
      P') :
    Integrable (fun ω ↦ |W ω| ^ p) P' ∧
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, |(Z t ω - regenDrift Z ξ P * (t : ℝ)) / √(t : ℝ)| ^ p ∂P)
        atTop (𝓝 (∫ ω, |W ω| ^ p ∂P')) := by
  have := hZ.isProbabilityMeasure
  have hT_int := integrable_ξ_of_rpow hZ (one_le_two.trans hr) hT_r
  have hX_L2 := memLp_two_centered_first_of_rpow hZ hr hT_r hM_r
  exact tendsto_integral_abs_rpow_of_tendstoInDistribution_of_uniformIntegrable hp hpr
    (by linarith) (hZ.tendstoInDistribution_sub_mul_div_sqrt hT_int hX_L2 hW)
    (hZ.uniformIntegrable_rpow_abs_sub_mul_div_sqrt hr hT_r hM_r)

/-- **Theorem 3.1 (`\label{Tmom}`, convergence of integer moments of order `(k : ℝ) ≤ r`)**:
under the hypotheses of `uniformIntegrable_rpow_abs_sub_mul_div_sqrt`, for any `k : ℕ` with
`(k : ℝ) ≤ r` and limit variable `W` distributed as
`gaussianReal 0 (Var[Z (ξ 0) - a * ξ 0; P] / μ).toNNReal`, `W ^ k` is integrable and
`∫ ((Z t - a * t) / √t) ^ k ∂P → ∫ W ^ k ∂P'` as `t → ∞`. -/
theorem tendsto_integral_pow_sub_mul_div_sqrt
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hZ : HasRegenerativeIncrements Z ξ P) {r : ℝ} (hr : 2 ≤ r) {k : ℕ} (hkr : (k : ℝ) ≤ r)
    (hT_r : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ r) P)
    (hM_r : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ r) P)
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (gaussianReal 0
        (Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] / regenMean ξ P).toNNReal)
      P') :
    Integrable (fun ω ↦ W ω ^ k) P' ∧
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, ((Z t ω - regenDrift Z ξ P * (t : ℝ)) / √(t : ℝ)) ^ k ∂P)
        atTop (𝓝 (∫ ω, W ω ^ k ∂P')) := by
  have := hZ.isProbabilityMeasure
  have hT_int := integrable_ξ_of_rpow hZ (one_le_two.trans hr) hT_r
  have hX_L2 := memLp_two_centered_first_of_rpow hZ hr hT_r hM_r
  exact tendsto_integral_pow_of_tendstoInDistribution_of_uniformIntegrable hkr (by linarith)
    (hZ.tendstoInDistribution_sub_mul_div_sqrt hT_int hX_L2 hW)
    (hZ.uniformIntegrable_rpow_abs_sub_mul_div_sqrt hr hT_r hM_r)

end Theorem3_1

/-! ### 3. Corollary 3.2 (`\label{C2}`): Asymptotic Mean, Variance, and Self-Normalized CLT -/

section Corollary3_2

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}

/-- When `ξ 0` and `regenCycleSup Z ξ 0` have finite second moments, every fixed-time marginal
`Z t` belongs to `L²(P)`. -/
theorem memLp_two (hZ : HasRegenerativeIncrements Z ξ P)
    (hT2 : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P)
    (hM2 : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ 2) P) (t : ℝ≥0) :
    MemLp (Z t) 2 P := by
  have := hZ.isProbabilityMeasure
  rw [memLp_two_iff_integrable_sq (hZ.measurable_Z t).aestronglyMeasurable]
  let a : ℝ := regenDrift Z ξ P
  have hT2r : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_ofNat] using hT2
  have hM2r : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_ofNat] using hM2
  have hT1 : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P := integrable_ξ_of_rpow hZ one_le_two hT2r
  have hZ1 : Integrable (fun ω ↦ Z (ξ 0 ω) ω) P := integrable_eval_first_of_rpow hZ one_le_two hM2r
  have hμ_pos : 0 < regenMean ξ P := hZ.regenMean_pos hT1
  let X : ℕ → Ω → ℝ := fun k ω ↦ regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦
    (hZ.measurable_regenCycleInc k).sub (measurable_const.mul (hZ.measurable_ξ k).coe_nnreal_real)
  have hφ_X : Measurable (fun p : ℝ≥0 × ℝ ↦ (p.1, p.2 - a * (p.1 : ℝ))) :=
    measurable_fst.prodMk
      (measurable_snd.sub (measurable_const.mul (measurable_coe_nnreal_real.comp measurable_fst)))
  have hX_indep : iIndepFun (fun k ω ↦ (ξ k ω, X k ω)) P :=
    hZ.iIndepFun_pair_inc.comp (fun _ p ↦ (p.1, p.2 - a * (p.1 : ℝ))) (fun _ ↦ hφ_X)
  have hX_id : ∀ k, IdentDistrib (fun ω ↦ (ξ k ω, X k ω)) (fun ω ↦ (ξ 0 ω, X 0 ω)) P P :=
    fun k ↦ (hZ.identDistrib_pair_inc k).comp hφ_X
  have hX0_eq : X 0 = fun ω ↦ Z (ξ 0 ω) ω - a * (ξ 0 ω : ℝ) :=
    funext fun ω ↦ by simp only [X, regenCycleInc_zero ξ (hZ.zero_eq ω)]
  have hX0_mean : ∫ ω, X 0 ω ∂P = 0 := by
    rw [hX0_eq, integral_sub hZ1 (hT1.const_mul a), integral_const_mul]
    have ha_mul : a * ∫ ω, (ξ 0 ω : ℝ) ∂P = ∫ ω, Z (ξ 0 ω) ω ∂P := by
      rw [show a = (∫ ω, Z (ξ 0 ω) ω ∂P) / regenMean ξ P from regenDrift_def Z ξ P,
        ← regenMean_def ξ P, div_mul_cancel₀ _ hμ_pos.ne']
    linarith
  have hX2_int : Integrable (fun ω ↦ |X 0 ω| ^ (2 : ℝ)) P := by
    have hL2 := memLp_two_centered_first_of_rpow hZ le_rfl hT2r hM2r
    have hL2' : MemLp (X 0) 2 P := by simpa only [hX0_eq] using hL2
    rw [memLp_two_iff_integrable_sq (hX_meas 0).aestronglyMeasurable] at hL2'
    exact hL2'.congr (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Real.rpow_ofNat, sq_abs])
  obtain ⟨_, _, hS_ros⟩ := integral_abs_sum_range_renewalCountNat_succ_rpow_le (r := 2) le_rfl
  obtain ⟨hS2_int, _⟩ := hS_ros hZ.measurable_ξ hX_meas hX_indep hX_id
    hZ.measure_ξ_zero_lt_one hX0_mean hX2_int t
  let Y : ℕ → Ω → ℝ := fun k ω ↦ regenCycleSup Z ξ k ω + |a| * (ξ k ω : ℝ)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    (hZ.measurable_regenCycleSup k).add
      (measurable_const.mul (hZ.measurable_ξ k).coe_nnreal_real)
  have hφ_Y : Measurable (fun p : ℝ≥0 × ℝ ↦ (p.1, p.2 + |a| * (p.1 : ℝ))) :=
    measurable_fst.prodMk
      (measurable_snd.add (measurable_const.mul (measurable_coe_nnreal_real.comp measurable_fst)))
  have hY_indep : iIndepFun (fun k ω ↦ (ξ k ω, Y k ω)) P :=
    hZ.iIndepFun_pair_sup.comp (fun _ p ↦ (p.1, p.2 + |a| * (p.1 : ℝ))) (fun _ ↦ hφ_Y)
  have hY_id : ∀ k, IdentDistrib (fun ω ↦ (ξ k ω, Y k ω)) (fun ω ↦ (ξ 0 ω, Y 0 ω)) P P :=
    fun k ↦ (hZ.identDistrib_pair_sup k).comp hφ_Y
  have hY2_int : Integrable (fun ω ↦ |Y 0 ω| ^ (2 : ℝ)) P := by
    have hM_abs : Integrable (fun ω ↦ |regenCycleSup Z ξ 0 ω| ^ (2 : ℝ)) P :=
      hM2.congr (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [abs_of_nonneg (hZ.regenCycleSup_nonneg 0 ω), Real.rpow_ofNat])
    have hT_abs : Integrable (fun ω ↦ |(|a| * (ξ 0 ω : ℝ))| ^ (2 : ℝ)) P := by
      have hcongr : (fun ω ↦ |(|a| * (ξ 0 ω : ℝ))| ^ (2 : ℝ)) =
          fun ω ↦ a ^ 2 * (ξ 0 ω : ℝ) ^ 2 := by
        ext ω; rw [Real.rpow_ofNat, sq_abs, mul_pow, sq_abs]
      rw [hcongr]; exact hT2.const_mul (a ^ 2)
    exact integrable_rpow_abs_add_of_rpow (hZ.measurable_regenCycleSup 0)
      ((hZ.measurable_ξ 0).coe_nnreal_real.const_mul |a|) one_le_two hM_abs hT_abs
  let μY : ℝ := ∫ ω, Y 0 ω ∂P
  have hY1_int : Integrable (Y 0) P := by
    have h1 : Integrable (fun ω ↦ Y 0 ω ^ (1 : ℝ)) P :=
      integrable_of_nonneg_rpow (hY_meas 0)
        (fun ω ↦ add_nonneg (hZ.regenCycleSup_nonneg 0 ω)
          (mul_nonneg (abs_nonneg a) (NNReal.coe_nonneg _))) zero_le_one one_le_two
        (hY2_int.congr (Eventually.of_forall fun ω ↦ by
          dsimp only [Y]
          rw [abs_of_nonneg (add_nonneg (hZ.regenCycleSup_nonneg 0 ω)
            (mul_nonneg (abs_nonneg a) (NNReal.coe_nonneg _)))]))
    simpa only [Real.rpow_one] using h1
  let Yc : ℕ → Ω → ℝ := fun k ω ↦ Y k ω - μY
  have hYc_meas : ∀ k, Measurable (Yc k) := fun k ↦ (hY_meas k).sub measurable_const
  have hφ_Yc : Measurable (fun p : ℝ≥0 × ℝ ↦ (p.1, p.2 - μY)) :=
    measurable_fst.prodMk (measurable_snd.sub measurable_const)
  have hYc_indep : iIndepFun (fun k ω ↦ (ξ k ω, Yc k ω)) P :=
    hY_indep.comp (fun _ p ↦ (p.1, p.2 - μY)) (fun _ ↦ hφ_Yc)
  have hYc_id : ∀ k, IdentDistrib (fun ω ↦ (ξ k ω, Yc k ω)) (fun ω ↦ (ξ 0 ω, Yc 0 ω)) P P :=
    fun k ↦ (hY_id k).comp hφ_Yc
  have hYc_mean : ∫ ω, Yc 0 ω ∂P = 0 := by
    simp [Yc, integral_sub hY1_int (integrable_const μY), μY]
  have hYc2_int : Integrable (fun ω ↦ |Yc 0 ω| ^ (2 : ℝ)) P :=
    integrable_rpow_abs_sub_of_rpow (hY_meas 0) measurable_const one_le_two hY2_int
      (integrable_const (|μY| ^ (2 : ℝ)))
  obtain ⟨hYc_sum2, _⟩ := hS_ros hZ.measurable_ξ hYc_meas hYc_indep hYc_id
    hZ.measure_ξ_zero_lt_one hYc_mean hYc2_int t
  have hN_int : Integrable (fun ω ↦ (renewalCountNat ξ t ω : ℝ)) P :=
    (integrable_toReal_renewalCount hZ.measurable_ξ hZ.iIndepFun_ξ hZ.identDistrib_ξ
      hZ.measure_ξ_zero_lt_one t).congr
      ((ae_natCast_renewalCountNat hZ.iIndepFun_ξ hZ.identDistrib_ξ
        hZ.measure_ξ_zero_lt_one).mono fun _ hω ↦ by
        dsimp only; rw [← hω t, ENNReal.toReal_natCast])
  have hN_memLp : MemLp (fun ω ↦ ((renewalCountNat ξ t ω + 1 : ℕ) : ℝ)) 2 P := by
    have hm := (memLp_toReal_renewalCount hZ.measurable_ξ hZ.iIndepFun_ξ hZ.identDistrib_ξ
      hZ.measure_ξ_zero_lt_one t (p := 2) ENNReal.ofNat_ne_top).add (memLp_const (1 : ℝ))
    exact hm.ae_eq ((ae_natCast_renewalCountNat hZ.iIndepFun_ξ hZ.identDistrib_ξ
      hZ.measure_ξ_zero_lt_one).mono fun _ hω ↦ by simp [← hω t])
  have hN2_int : Integrable (fun ω ↦ ((renewalCountNat ξ t ω + 1 : ℕ) : ℝ) ^ 2) P := by
    have hmeasN : Measurable (fun ω ↦ ((renewalCountNat ξ t ω + 1 : ℕ) : ℝ)) :=
      Measurable.of_discrete.comp
        ((measurable_renewalCountNat hZ.measurable_ξ t).add measurable_const)
    rwa [memLp_two_iff_integrable_sq hmeasN.aestronglyMeasurable] at hN_memLp
  let dom (ω : Ω) : ℝ :=
    4 * (a ^ 2 * (t : ℝ) ^ 2 +
      |∑ k ∈ Finset.range (renewalCountNat ξ t ω + 1), X k ω| ^ (2 : ℝ) +
      8 * |∑ k ∈ Finset.range (renewalCountNat ξ t ω + 1), Yc k ω| ^ (2 : ℝ) +
      8 * (μY ^ 2 * ((renewalCountNat ξ t ω + 1 : ℕ) : ℝ) ^ 2))
  have hdom_int : Integrable dom P :=
    ((((integrable_const (a ^ 2 * (t : ℝ) ^ 2)).add hS2_int).add
      (hYc_sum2.const_mul 8)).add ((hN2_int.const_mul (μY ^ 2)).const_mul 8)).const_mul 4
  refine hdom_int.mono' ((hZ.measurable_Z t).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hZ.ae_tendsto_arrival_atTop] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  let N := renewalCountNat ξ t ω
  have hY_nn : 0 ≤ Y N ω :=
    add_nonneg (hZ.regenCycleSup_nonneg N ω) (mul_nonneg (abs_nonneg a) (NNReal.coe_nonneg _))
  have hYN_le_sum : Y N ω ≤ ∑ k ∈ Finset.range (N + 1), Y k ω :=
    Finset.single_le_sum (f := fun k ↦ Y k ω)
      (fun k _ ↦ add_nonneg (hZ.regenCycleSup_nonneg k ω)
        (mul_nonneg (abs_nonneg a) (NNReal.coe_nonneg _)))
      (Finset.mem_range.2 (Nat.lt_succ_self N))
  have hsumY_eq : (∑ k ∈ Finset.range (N + 1), Y k ω) =
      (∑ k ∈ Finset.range (N + 1), Yc k ω) + ((N + 1 : ℕ) : ℝ) * μY := by
    simp [Yc, Finset.sum_sub_distrib]
  have hZt_abs : |Z t ω| ≤
      |a| * (t : ℝ) + |∑ k ∈ Finset.range (N + 1), X k ω| + 2 * Y N ω := by
    have hdiff := abs_sub_stopped_succ_approx_le hZ a hω t
    have hmul_sqrt := mul_le_mul_of_nonneg_left hdiff (Real.sqrt_nonneg (t : ℝ))
    by_cases ht0 : t = 0
    · subst ht0
      simp only [hZ.zero_eq ω, abs_zero, NNReal.coe_zero, mul_zero, zero_add]
      have hS0 : 0 ≤ |∑ k ∈ Finset.range (renewalCountNat ξ 0 ω + 1), X k ω| := abs_nonneg _
      linarith
    · have hsq_pos : 0 < √(t : ℝ) :=
        Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0))
      have hmul_eq : √(t : ℝ) *
          |(Z t ω - a * (t : ℝ)) / √(t : ℝ) -
            (√(t : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1),
              (regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ))| =
          |(Z t ω - a * (t : ℝ)) -
            ∑ k ∈ Finset.range (N + 1), (regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ))| := by
        calc √(t : ℝ) *
              |(Z t ω - a * (t : ℝ)) / √(t : ℝ) -
                (√(t : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1),
                  (regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ))|
            = |√(t : ℝ)| *
                |(Z t ω - a * (t : ℝ)) / √(t : ℝ) -
                  (√(t : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1),
                    (regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ))| := by
              rw [abs_of_nonneg hsq_pos.le]
          _ = |√(t : ℝ) * ((Z t ω - a * (t : ℝ)) / √(t : ℝ) -
                (√(t : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1),
                  (regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ)))| := (abs_mul _ _).symm
          _ = |(Z t ω - a * (t : ℝ)) -
                ∑ k ∈ Finset.range (N + 1), (regenCycleInc Z ξ k ω - a * (ξ k ω : ℝ))| := by
              rw [mul_sub, mul_div_cancel₀ _ hsq_pos.ne', mul_inv_cancel_left₀ hsq_pos.ne']
      rw [hmul_eq, mul_left_comm (√(t : ℝ)) 2, mul_div_cancel₀ _ hsq_pos.ne'] at hmul_sqrt
      have htri1 : |Z t ω| ≤ |a * (t : ℝ)| + |Z t ω - a * (t : ℝ)| := by
        have heq : Z t ω = a * (t : ℝ) + (Z t ω - a * (t : ℝ)) := by ring
        conv_lhs => rw [heq]
        exact abs_add_le _ _
      have htri2 : |Z t ω - a * (t : ℝ)| ≤
          |∑ k ∈ Finset.range (N + 1), X k ω| +
            |(Z t ω - a * (t : ℝ)) - ∑ k ∈ Finset.range (N + 1), X k ω| := by
        have heq : Z t ω - a * (t : ℝ) =
            (∑ k ∈ Finset.range (N + 1), X k ω) +
              ((Z t ω - a * (t : ℝ)) - ∑ k ∈ Finset.range (N + 1), X k ω) := by ring
        conv_lhs => rw [heq]
        exact abs_add_le _ _
      rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg t)] at htri1
      linarith
  have hZt_sq : (Z t ω) ^ 2 ≤
      (|a| * (t : ℝ) + |∑ k ∈ Finset.range (N + 1), X k ω| + 2 * Y N ω) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hZt_abs 2
  have h4sq : ∀ u v w : ℝ, (u + v + w) ^ 2 ≤ 4 * (u ^ 2 + v ^ 2 + w ^ 2) := fun u v w ↦ by
    nlinarith [sq_nonneg (u - v), sq_nonneg (u - w), sq_nonneg (v - w)]
  have h2sq : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := fun u v ↦ by
    nlinarith [sq_nonneg (u - v)]
  have hYN_sq : (2 * Y N ω) ^ 2 ≤
      8 * |∑ k ∈ Finset.range (N + 1), Yc k ω| ^ (2 : ℝ) +
        8 * (μY ^ 2 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 : (2 * Y N ω) ^ 2 ≤ 4 * (∑ k ∈ Finset.range (N + 1), Y k ω) ^ 2 := by
      have hle : (Y N ω) ^ 2 ≤ (∑ k ∈ Finset.range (N + 1), Y k ω) ^ 2 :=
        pow_le_pow_left₀ hY_nn hYN_le_sum 2
      linarith
    rw [hsumY_eq] at h1
    have h2 := h2sq (∑ k ∈ Finset.range (N + 1), Yc k ω) (((N + 1 : ℕ) : ℝ) * μY)
    rw [Real.rpow_ofNat, sq_abs]
    nlinarith [show (((N + 1 : ℕ) : ℝ) * μY) ^ 2 = μY ^ 2 * ((N + 1 : ℕ) : ℝ) ^ 2 by ring]
  have hfirst : (|a| * (t : ℝ)) ^ 2 = a ^ 2 * (t : ℝ) ^ 2 := by rw [mul_pow, sq_abs]
  dsimp only [dom, N] at hYN_sq ⊢
  simp only [Real.rpow_ofNat] at hYN_sq ⊢
  have h4 := h4sq (|a| * (t : ℝ)) |∑ k ∈ Finset.range (renewalCountNat ξ t ω + 1), X k ω|
    (2 * Y (renewalCountNat ξ t ω) ω)
  linarith

/-- When `ξ 0` and `regenCycleSup Z ξ 0` have finite second moments, every fixed-time marginal
`Z t` is Bochner integrable. -/
theorem integrable (hZ : HasRegenerativeIncrements Z ξ P)
    (hT2 : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P)
    (hM2 : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ 2) P) (t : ℝ≥0) :
    Integrable (Z t) P := by
  have := hZ.isProbabilityMeasure
  exact (hZ.memLp_two hT2 hM2 t).integrable one_le_two

/-- **Corollary 3.2 (`\label{c3}`, asymptotic expectation)**: under `L²` interarrival and cycle
supremum bounds, `𝔼[Z(t)] = a t + o(√t)`, i.e.
`(∫ ω, Z t ω ∂P - regenDrift Z ξ P * t) / √t → 0` as `t → ∞`. -/
theorem tendsto_sub_mul_div_sqrt_integral
    (hZ : HasRegenerativeIncrements Z ξ P)
    (hT2 : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P)
    (hM2 : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ 2) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)) / √(t : ℝ))
      atTop (𝓝 0) := by
  have := hZ.isProbabilityMeasure
  let v : ℝ≥0 :=
    (Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] / regenMean ξ P).toNNReal
  have hT2r : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_ofNat] using hT2
  have hM2r : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_ofNat] using hM2
  have hm1 := (hZ.tendsto_integral_pow_sub_mul_div_sqrt (r := 2) (k := 1) le_rfl
    (by norm_num) hT2r hM2r (HasLaw.id (μ := gaussianReal 0 v))).2
  simp only [pow_one] at hm1
  have hg1 : ∫ x : ℝ, id x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  rw [hg1] at hm1
  refine hm1.congr fun t ↦ ?_
  rw [integral_div, integral_sub (hZ.integrable hT2 hM2 t) (integrable_const _), integral_const,
    probReal_univ, one_smul]

/-- **Corollary 3.2 (`\label{c4}`, asymptotic variance)**: under `L²` interarrival and cycle
supremum bounds, `Var[Z(t)] / t → Var[Z(ξ 0) - a * ξ 0; P] / regenMean ξ P` as `t → ∞`. -/
theorem tendsto_variance_div
    (hZ : HasRegenerativeIncrements Z ξ P)
    (hT2 : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P)
    (hM2 : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ 2) P) :
    Tendsto (fun t : ℝ≥0 ↦ Var[Z t; P] / (t : ℝ)) atTop
      (𝓝 (Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] / regenMean ξ P)) := by
  have := hZ.isProbabilityMeasure
  let a : ℝ := regenDrift Z ξ P
  let μ : ℝ := regenMean ξ P
  have hT2r : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_ofNat] using hT2
  have hM2r : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_ofNat] using hM2
  have hT1 := integrable_ξ_of_rpow hZ one_le_two hT2r
  have hμ_pos : 0 < μ := hZ.regenMean_pos hT1
  let σ2 : ℝ := Var[fun ω ↦ Z (ξ 0 ω) ω - a * (ξ 0 ω : ℝ); P]
  let v : ℝ≥0 := (σ2 / μ).toNNReal
  have hv_coe : (v : ℝ) = σ2 / μ :=
    Real.coe_toNNReal (σ2 / μ) (div_nonneg (variance_nonneg _ P) hμ_pos.le)
  have hm2 := (hZ.tendsto_integral_pow_sub_mul_div_sqrt (r := 2) (k := 2) le_rfl
    le_rfl hT2r hM2r (HasLaw.id (μ := gaussianReal 0 v))).2
  have hm1 := (hZ.tendsto_integral_pow_sub_mul_div_sqrt (r := 2) (k := 1) le_rfl
    (by norm_num) hT2r hM2r (HasLaw.id (μ := gaussianReal 0 v))).2
  have hg2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = σ2 / μ := by
    have hvar_g := variance_eq_sub
      (memLp_id_gaussianReal' (μ := 0) (v := v) (p := 2) (by norm_num))
    simp only [Pi.pow_apply, id_eq, variance_id_gaussianReal, integral_id_gaussianReal] at hvar_g
    change (v : ℝ) = (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) - 0 ^ 2 at hvar_g
    linarith [hv_coe]
  simp only [pow_one] at hm1
  have hg1 : ∫ x : ℝ, id x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  rw [hg1] at hm1
  simp only [id_eq] at hm2
  rw [hg2] at hm2
  have hsub_lim :
      Tendsto (fun t : ℝ≥0 ↦
        (∫ ω, ((Z t ω - a * (t : ℝ)) / √(t : ℝ)) ^ 2 ∂P) -
          (∫ ω, (Z t ω - a * (t : ℝ)) / √(t : ℝ) ∂P) ^ 2)
        atTop (𝓝 (σ2 / μ)) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using
      hm2.sub (hm1.pow 2)
  refine hsub_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hZt_L2 : MemLp (Z t) 2 P := hZ.memLp_two hT2 hM2 t
  let U : Ω → ℝ := fun ω ↦ (Z t ω - a * (t : ℝ)) / √(t : ℝ)
  have hU_L2 : MemLp U 2 P := by
    have heq : U = (√(t : ℝ))⁻¹ • (Z t - fun _ ↦ a * (t : ℝ)) := by
      ext ω; simp [U, div_eq_inv_mul]
    rw [heq]
    exact (hZt_L2.sub (memLp_const (a * (t : ℝ)))).const_smul (√(t : ℝ))⁻¹
  have hZ_eq_U : Z t = fun ω ↦ √(t : ℝ) * U ω + a * (t : ℝ) := by
    ext ω; dsimp only [U]
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr ht_pos).ne', sub_add_cancel]
  have hvar_Z : Var[Z t; P] = (t : ℝ) * Var[U; P] := by
    rw [hZ_eq_U, variance_add_const (hU_L2.const_mul (√(t : ℝ))).aestronglyMeasurable _,
      variance_const_mul, Real.sq_sqrt ht_pos.le]
  rw [hvar_Z, mul_div_cancel_left₀ _ ht_pos.ne', variance_eq_sub hU_L2]
  rfl

/-- **Corollary 3.2 (`\label{c2}`, self-normalized regenerative CLT)**: if `ξ 0` and
`regenCycleSup Z ξ 0` have finite second moments and `0 < Var[Z (ξ 0) - a * ξ 0; P]`, then
`(Z t - ∫ ω', Z t ω' ∂P) / √(Var[Z t; P])` converges in distribution as `t → ∞` to `N(0, 1)`. -/
theorem tendstoInDistribution_sub_integral_div_sqrt_variance
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [IsProbabilityMeasure P]
    (hZ : HasRegenerativeIncrements Z ξ P)
    (hT2 : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P)
    (hM2 : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ 2) P)
    (hvar_pos : 0 < Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P])
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (t : ℝ≥0) ω ↦ (Z t ω - ∫ ω', Z t ω' ∂P) / √(Var[Z t; P]))
      atTop W (fun _ ↦ P) P' := by
  let a : ℝ := regenDrift Z ξ P
  let μ : ℝ := regenMean ξ P
  have hT2r : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_ofNat] using hT2
  have hM2r : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_ofNat] using hM2
  have hT1 := integrable_ξ_of_rpow hZ one_le_two hT2r
  have hμ_pos : 0 < μ := hZ.regenMean_pos hT1
  let σ2_div_μ : ℝ := Var[fun ω ↦ Z (ξ 0 ω) ω - a * (ξ 0 ω : ℝ); P] / μ
  have hσ2_pos : 0 < σ2_div_μ := div_pos hvar_pos hμ_pos
  let c : ℝ := √σ2_div_μ
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hσ2_pos
  have hc_sq : c ^ 2 = σ2_div_μ := Real.sq_sqrt hσ2_pos.le
  let vc : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩
  have hv_eq : vc = σ2_div_μ.toNNReal :=
    NNReal.coe_injective (hc_sq.trans (Real.coe_toNNReal σ2_div_μ hσ2_pos.le).symm)
  let X₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Z t ω - a * (t : ℝ)) / √(t : ℝ)
  let m : ℝ≥0 → ℝ := fun t ↦ (∫ ω', Z t ω' ∂P - a * (t : ℝ)) / √(t : ℝ)
  let X₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦ X₀ t ω - m t
  let s : ℝ≥0 → Ω → ℝ := fun t _ ↦ √(Var[Z t; P] / (t : ℝ))
  have hX₀_clt : TendstoInDistribution X₀ atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 vc) := by
    rw [hv_eq]
    exact hZ.tendstoInDistribution_sub_mul_div_sqrt hT1
      (memLp_two_centered_first_of_rpow hZ le_rfl hT2r hM2r) HasLaw.id
  have hm_lim : Tendsto m atTop (𝓝 0) := hZ.tendsto_sub_mul_div_sqrt_integral hT2 hM2
  have hX₁_sub_X₀ : TendstoInMeasure P (X₁ - X₀) atTop 0 := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hm_lim.eventually (Metric.ball_mem_nhds 0 hε)] with t ht
    have hset : {ω : Ω | ε ≤ dist ((X₁ - X₀) t ω) (0 : ℝ)} = ∅ := by
      ext ω
      simp only [Pi.sub_apply, X₁, sub_sub_cancel_left, Real.dist_eq, sub_zero, abs_neg,
        mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      simpa only [Real.dist_eq, sub_zero] using ht
    have hmeas_zero : P {ω : Ω | ε ≤ dist ((X₁ - X₀) t ω) (0 : ℝ)} = 0 := by
      rw [hset, measure_empty]
    simpa only [Real.dist_eq, sub_zero, Pi.zero_apply] using hmeas_zero.symm
  have hX₁_aem : ∀ t : ℝ≥0, AEMeasurable (X₁ t) P := fun t ↦
    (((hZ.measurable_Z t).sub measurable_const).div_const _ |>.sub measurable_const).aemeasurable
  have hX₁_clt : TendstoInDistribution X₁ atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 vc) :=
    tendstoInDistribution_of_tendstoInMeasure_sub X₁ (id : ℝ → ℝ) hX₀_clt hX₁_sub_X₀ hX₁_aem
  have hs_lim : Tendsto (fun t : ℝ≥0 ↦ √(Var[Z t; P] / (t : ℝ))) atTop (𝓝 c) :=
    (Real.continuous_sqrt.tendsto σ2_div_μ).comp (hZ.tendsto_variance_div hT2 hM2)
  have hsc (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun t : ℝ≥0 ↦ P.real {ω | ε ≤ |s t ω - c|}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds c hε)] with t ht
    have hset : {ω : Ω | ε ≤ |s t ω - c|} = ∅ := by
      ext ω
      simp only [s, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      simpa only [Real.dist_eq] using ht
    rw [hset, measureReal_empty]
  have hdiv := tendstoInDistribution_div_gaussianReal_std hc_pos hX₁_clt HasLaw.id hW
    (fun _ ↦ aemeasurable_const) hsc
  refine ⟨fun t ↦ (((hZ.measurable_Z t).sub measurable_const).div_const _).aemeasurable,
    hW.aemeasurable, hdiv.tendsto.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  apply ProbabilityMeasure.toMeasure_injective
  change P.map (fun ω ↦ X₁ t ω / s t ω) =
    P.map (fun ω ↦ (Z t ω - ∫ ω', Z t ω' ∂P) / √(Var[Z t; P]))
  congr 1; ext ω
  dsimp only [X₁, X₀, m, s]
  rw [← sub_div, sub_sub_sub_cancel_right, Real.sqrt_div (variance_nonneg _ P),
    div_div_div_cancel_right₀ (Real.sqrt_pos.mpr ht_pos).ne']

end Corollary3_2

/-! ### 4. Non-degenerate intended-domain witness for Theorem 3.1 and Corollary 3.2 -/

section Witness

private def stepSignedJumpCyclePath (x : ℝ) : SkorokhodSpace ℝ :=
  ⟨fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then x else 0, by
    have heq : (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then x else 0) =
        fun t : ℝ≥0 ↦ (fun k : ℕ ↦ if 1 ≤ k then x else 0) ⌊1 * (t : ℝ)⌋₊ := by
      ext t
      by_cases ht : (1 : ℝ≥0) ≤ t
      · have h1 : 1 ≤ ⌊1 * (t : ℝ)⌋₊ := by
          rw [one_mul, Nat.one_le_floor_iff]; exact NNReal.coe_le_coe.mpr ht
        dsimp only
        rw [ite_eq_left ht, ite_eq_left h1]
      · have h1 : ¬ 1 ≤ ⌊1 * (t : ℝ)⌋₊ := by
          rw [one_mul, Nat.one_le_floor_iff]; exact_mod_cast ht
        dsimp only
        rw [ite_eq_right ht, ite_eq_right h1]
    rw [heq]
    exact isCadlag_floor_mul (fun k : ℕ ↦ if 1 ≤ k then x else 0) zero_le_one⟩

private lemma measurable_stepSignedJumpCyclePath : Measurable stepSignedJumpCyclePath := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap stepSignedJumpCyclePath
    (inferInstance : MeasurableSpace (SkorokhodSpace ℝ)) ≤ _
  rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodSpace.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  change Measurable (fun x : ℝ ↦ if (1 : ℝ≥0) ≤ t then x else 0)
  by_cases ht : (1 : ℝ≥0) ≤ t
  · rw [show (fun x : ℝ ↦ if (1 : ℝ≥0) ≤ t then x else 0) = id by ext x; simp [ht]]
    exact measurable_id
  · rw [show (fun x : ℝ ↦ if (1 : ℝ≥0) ≤ t then x else 0) = fun _ ↦ 0 by ext x; simp [ht]]
    exact measurable_const

/-- **Non-degenerate intended-domain witness for Theorem 3.1 and Corollary 3.2**: there exists a
regenerative process `(Z, ξ)` on `(Ω, P)` with `μ = 1`, `a = 0`, `0 < Var[Z (ξ 0) - a * ξ 0; P]`,
and finite `r`-th moments of `ξ 0` and `M 0` for every `r ≥ 2`, so that both uniform
integrability of `|(Z t - a * t) / √t| ^ r` and the self-normalized CLT hold. -/
theorem exists_moment_convergence_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0),
      HasRegenerativeIncrements Z ξ P ∧
      (∀ r : ℝ, 2 ≤ r →
        Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ r) P ∧
        Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ r) P ∧
        UniformIntegrable
          (fun (t : Ici (1 : ℝ≥0)) ω ↦ |(Z t ω - regenDrift Z ξ P * (t : ℝ)) / √(t : ℝ)| ^ r)
          1 P) ∧
      0 < Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] ∧
      TendstoInDistribution
        (fun (t : ℝ≥0) ω ↦ (Z t ω - ∫ ω', Z t ω' ∂P) / √(Var[Z t; P]))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  let μ₀ : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by constructor <;> norm_num⟩
  have hμ₀_prob : IsProbabilityMeasure μ₀ := inferInstance
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let ξ : ℕ → (ℕ → ℝ) → ℝ≥0 := fun _ _ ↦ 1
  let Z : ℝ≥0 → (ℕ → ℝ) → ℝ := fun t ω ↦ ∑ k ∈ Finset.range ⌊(t : ℝ)⌋₊, ω k
  have hZ0 : ∀ ω, Z 0 ω = 0 := fun ω ↦ by simp [Z]
  have hZ_cad : ∀ ω, IsCadlag (fun t ↦ Z t ω) := fun ω ↦ by
    have heq : (fun t : ℝ≥0 ↦ Z t ω) =
        fun t : ℝ≥0 ↦ (fun m : ℕ ↦ ∑ k ∈ Finset.range m, ω k) ⌊1 * (t : ℝ)⌋₊ := by
      ext t; simp [Z]
    rw [heq]
    exact isCadlag_floor_mul (fun m : ℕ ↦ ∑ k ∈ Finset.range m, ω k) zero_le_one
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦
    Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply k
  have hξ_meas : ∀ n, Measurable (ξ n) := fun _ ↦ measurable_const
  have harr : ∀ n ω, arrival ξ n ω = (n : ℝ≥0) := fun n ω ↦ by simp [arrival_def, ξ]
  have hcycle_eq : ∀ n ω,
      (ξ n ω, regenCyclePath Z ξ hZ_cad n ω) =
        (fun x : ℝ ↦ ((1 : ℝ≥0), stepSignedJumpCyclePath x)) (ω n) := by
    intro n ω
    refine Prod.ext rfl (SkorokhodSpace.ext fun t ↦ ?_)
    simp only [regenCyclePath_apply, stepSignedJumpCyclePath, SkorokhodSpace.coe_mk, ξ, harr]
    have hZn : Z (n : ℝ≥0) ω = ∑ k ∈ Finset.range n, ω k := by simp [Z]
    rw [hZn]
    by_cases ht : (1 : ℝ≥0) ≤ t
    · rw [ite_eq_left ht, min_eq_right ht]
      have hfloor : ⌊(((1 : ℝ≥0) + (n : ℝ≥0) : ℝ≥0) : ℝ)⌋₊ = n + 1 := by
        rw [NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast, add_comm, ← Nat.cast_add_one,
          Nat.floor_natCast]
      dsimp only [Z]
      rw [hfloor, Finset.sum_range_succ, add_sub_cancel_left]
    · rw [ite_eq_right ht, min_eq_left (not_le.mp ht).le]
      have hfloor : ⌊((t + (n : ℝ≥0) : ℝ≥0) : ℝ)⌋₊ = n := by
        rw [Nat.floor_eq_iff (NNReal.coe_nonneg _)]
        push_cast
        refine ⟨by linarith [NNReal.coe_nonneg t], ?_⟩
        linarith [show (t : ℝ) < 1 from NNReal.coe_lt_coe.mpr (not_le.mp ht)]
      dsimp only [Z]
      rw [hfloor, sub_self]
  have hpair_meas : Measurable (fun x : ℝ ↦ ((1 : ℝ≥0), stepSignedJumpCyclePath x)) :=
    measurable_const.prodMk measurable_stepSignedJumpCyclePath
  have hregen : HasRegenerativeIncrements Z ξ P :=
    { zero_eq := hZ0
      cadlag := hZ_cad
      measurable_Z := hZ_meas
      measurable_ξ := hξ_meas
      ae_pos_ξ := Eventually.of_forall fun _ ↦ zero_lt_one
      iIndepFun_cycle := by
        have hcomp : (fun n ω ↦ (ξ n ω, regenCyclePath Z ξ hZ_cad n ω)) =
            fun n ω ↦ (fun x : ℝ ↦ ((1 : ℝ≥0), stepSignedJumpCyclePath x)) (ω n) :=
          funext fun n ↦ funext fun ω ↦ hcycle_eq n ω
        rw [hcomp]
        exact (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ₀)).comp _ fun _ ↦ hpair_meas
      identDistrib_cycle := fun n ↦ by
        simp_rw [hcycle_eq]
        exact (μ₀.identDistrib_eval_infinitePi n 0).comp hpair_meas }
  have hmean : regenMean ξ P = 1 := by simp [regenMean_def, ξ]
  have hZξ0 : ∀ ω, Z (ξ 0 ω) ω = ω 0 := fun ω ↦ by simp [Z, ξ]
  have hmp0 : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω 0) P μ₀ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) 0
  have hdrift : regenDrift Z ξ P = 0 := by
    rw [regenDrift_def, hmean, div_one]
    simp_rw [hZξ0]
    have hlaw0 : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) μ₀ P := hmp0.hasLaw
    rw [hlaw0.integral_eq, integral_bernoulliMeasure]
    dsimp [μ₀]; norm_num
  have hM0_eq : ∀ ω, regenCycleSup Z ξ 0 ω = |ω 0| := fun ω ↦ by
    rw [regenCycleSup_eq_skorokhodSupIcc Z ξ hZ_cad 0 ω]
    have hpath : regenCyclePath Z ξ hZ_cad 0 ω = stepSignedJumpCyclePath (ω 0) :=
      congrArg Prod.snd (hcycle_eq 0 ω)
    rw [hpath]
    refine le_antisymm (skorokhodSupIcc_le fun s hs ↦ ?_) ?_
    · dsimp only [stepSignedJumpCyclePath, SkorokhodSpace.coe_mk]
      split_ifs <;> simp [abs_nonneg]
    · have h1 := le_skorokhodSupIcc (le_rfl : (1 : ℝ≥0) ≤ 1) (stepSignedJumpCyclePath (ω 0))
      simpa [stepSignedJumpCyclePath, ξ] using h1
  have hTr : ∀ r : ℝ, Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ r) P := fun r ↦ by
    simp [ξ]
  have hMr : ∀ r : ℝ, Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ r) P := fun r ↦ by
    simp_rw [hM0_eq]
    exact hmp0.integrable_comp_of_integrable (g := fun x : ℝ ↦ |x| ^ r)
      (integrable_bernoulliMeasure _ _ _ _)
  have hvar_pos : 0 < Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] := by
    simp_rw [hZξ0, hdrift, zero_mul, sub_zero]
    have hlaw0 : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) μ₀ P := hmp0.hasLaw
    have hid_L2 : MemLp id 2 μ₀ :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
        (integrable_bernoulliMeasure _ _ _ (fun x : ℝ ↦ x ^ 2))
    rw [hlaw0.variance_eq, variance_eq_sub hid_L2]
    have hsq_int : ∫ x : ℝ, (id ^ 2) x ∂μ₀ = 1 := by
      change ∫ x : ℝ, x ^ 2 ∂μ₀ = 1
      rw [integral_bernoulliMeasure]; dsimp [μ₀]; norm_num
    have hmean_zero : μ₀[id] = 0 := by
      change ∫ x : ℝ, id x ∂μ₀ = 0
      rw [integral_bernoulliMeasure]; dsimp [μ₀]; norm_num
    rw [hsq_int, hmean_zero]
    norm_num
  have hT2 : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P := by simp [ξ]
  have hM2 : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ 2) P := by
    simpa only [Real.rpow_ofNat] using hMr 2
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, Z, ξ, hregen,
    fun r hr ↦ ⟨hTr r, hMr r,
      hregen.uniformIntegrable_rpow_abs_sub_mul_div_sqrt hr (hTr r) (hMr r)⟩,
    hvar_pos,
    hregen.tendstoInDistribution_sub_integral_div_sqrt_variance hT2 hM2 hvar_pos HasLaw.id⟩

end Witness

end HasRegenerativeIncrements

end Papers.arxiv_2305_13229
