module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahad Al Basir, Jahangir Chowdhury, Delfim
   F. M. Torres, "Dynamics of a Double-Impulsive Control Model of Integrated Pest Management
   Using Perturbation Methods and Floquet Theory", arXiv:2304.13548 (v1),
   https://arxiv.org/abs/2304.13548, DOI: https://doi.org/10.3390/axioms12040391. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13548.Floquet
public import Papers.arxiv_2304_13548.WellPosedness

import Mathlib.Tactic.FinCases
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Converse Floquet Instability, Standing-Assumption Counterexamples, and Untreated Baseline

This module establishes under standard Lean axioms time-averaged and spectral instability
theorems for the pest-free periodic orbit `IPMParams.pestFreeOrbit` of the double-impulsive
integrated pest management (IPM) model of Al Basir, Chowdhury, and Torres (`arXiv:2304.13548v1`),
standing-assumption counterexamples on `(0, ∞)^5` to the literal printed stability inequalities
when the carrying-capacity factor `k` is omitted from `c₁ α`, and formal instability of the
untreated baseline parameter regime in the numerical simulation section.

## Main declarations

- `IPMParams.not_tendsto_sub_pestFreeOrbit_of_avg_gt₂`,
  `IPMParams.not_isLocallyStablePestFree_of_avg_gt₂`,
  `IPMParams.not_isLocallyAsymptoticallyStablePestFree_of_avg_gt₂`,
  `IPMParams.not_isGloballyAsymptoticallyStablePestFree_of_avg_gt₂`: susceptible-pest
  time-averaged instability across arbitrary periods `τ₁, τ₂ > 0` whenever
  `λ vᵢ / (γ τ₁) + m₁ sᵢ / (μ τ₂) < c₁ α k - d`.
- `IPMParams.one_lt_floquetMultiplier₂_iff`,
  `IPMParams.not_isLocallyStablePestFree_of_one_lt_floquetMultiplier₂`,
  `IPMParams.not_isLocallyAsymptoticallyStablePestFree_of_one_lt_floquetMultiplier₂`,
  `IPMParams.not_isGloballyAsymptoticallyStablePestFree_of_one_lt_floquetMultiplier₂`: converse
  Floquet instability when `τ₁ = τ₂` and `1 < floquetMultiplier₂`.
- `IPMParams.IsSolutionFrom.infectedPest_ge_mul_exp`,
  `IPMParams.IsSolutionFrom.infectedPest_ge_mul_exp_on_Icc`,
  `IPMParams.IsSolutionFrom.infectedPest_pos_of_pos`: lower integrating-factor comparison bounds
  and strict forward positivity of `infectedPest` for nonnegative trajectories.
- `IPMParams.not_tendsto_sub_pestFreeOrbit_of_avg_gt₃`,
  `IPMParams.not_isLocallyStablePestFree_of_avg_gt₃`,
  `IPMParams.not_isLocallyAsymptoticallyStablePestFree_of_avg_gt₃`,
  `IPMParams.not_isGloballyAsymptoticallyStablePestFree_of_avg_gt₃`,
  `IPMParams.one_lt_floquetMultiplier₃_iff`,
  `IPMParams.not_isLocallyStablePestFree_of_one_lt_floquetMultiplier₃`,
  `IPMParams.not_isLocallyStablePestFree_of_exists_isRoot_charpoly_one_lt_abs`: infected-pest
  time-averaged instability whenever `m₂ sᵢ / (μ τ₂) < c₂ φ k α - (d + δ)` and converse Floquet
  instability whenever `1 < floquetMultiplier₃` or any root of `monodromyMatrix.charpoly` has
  modulus strictly exceeding `1`.
- `Papers.arxiv_2304_13548.counterexampleSamePeriodParams`,
  `Papers.arxiv_2304_13548.counterexampleDiffPeriodParams`,
  `Papers.arxiv_2304_13548.counterexamplePositiveInit`,
  `Papers.arxiv_2304_13548.counterexample_unrepaired_cond1_same_period`,
  `Papers.arxiv_2304_13548.counterexample_unrepaired_cond3_diff_period`: strictly positive
  18-parameter configurations and `(0, ∞)^5` initial data refuting local and global stability under
  the literal printed inequalities without the factor `k` on `c₁ α`.
- `IPMParams.not_isLocallyStablePestFree_of_untreated_d_lt`,
  `Papers.arxiv_2304_13548.fig1UntreatedParams`,
  `Papers.arxiv_2304_13548.fig1UntreatedParams_unstable`: Lyapunov and asymptotic instability of
  the untreated (`vᵢ = 0`, `sᵢ = 0`) baseline regime, explaining mathematically why impulsive
  pesticide intervention is necessary when `d < c₁ α k`.

## Source correspondence

- `\label{subsec3.3}`, `\label{LS0}`: `IPMParams.one_lt_floquetMultiplier₂_iff`,
  `IPMParams.one_lt_floquetMultiplier₃_iff`,
  `IPMParams.not_tendsto_sub_pestFreeOrbit_of_avg_gt₂`,
  `IPMParams.not_isLocallyStablePestFree_of_avg_gt₂`,
  `IPMParams.not_isLocallyStablePestFree_of_one_lt_floquetMultiplier₂`,
  `IPMParams.IsSolutionFrom.infectedPest_ge_mul_exp`,
  `IPMParams.IsSolutionFrom.infectedPest_ge_mul_exp_on_Icc`,
  `IPMParams.IsSolutionFrom.infectedPest_pos_of_pos`,
  `IPMParams.not_tendsto_sub_pestFreeOrbit_of_avg_gt₃`,
  `IPMParams.not_isLocallyStablePestFree_of_avg_gt₃`,
  `IPMParams.not_isLocallyStablePestFree_of_one_lt_floquetMultiplier₃`,
  `IPMParams.not_isLocallyStablePestFree_of_exists_isRoot_charpoly_one_lt_abs`.
- `\label{cond1}`, `\label{cond3}`: `counterexampleSamePeriodParams`,
  `counterexampleDiffPeriodParams`, `counterexamplePositiveInit`,
  `counterexample_unrepaired_cond1_same_period`, `counterexample_unrepaired_cond3_diff_period`.
- `\label{sec4}`, `\label{Fig1}`: `IPMParams.not_isLocallyStablePestFree_of_untreated_d_lt`,
  `fig1UntreatedParams`, `fig1UntreatedParams_unstable`.

## Formalization Notes

- In `\label{cond1}`, and `\label{cond3}` of `arXiv:2304.13548v1` (as well as the
  perturbation step immediately following `\label{LS0}`), the susceptible-pest conversion term at
  the pest-free crop level $x = k$ is written as $c_1 \alpha$ rather than $c_1 \alpha k$, whereas
  the linearized system `\label{mod13}`, the Floquet condition `\label{LS0}`, and the single-agent
  subcases `\label{cond3b}` and `\label{cond4}` retain the carrying-capacity factor $k$. Whenever
  $k > 1$, $c_1 \alpha < d < c_1 \alpha k$ can hold simultaneously with arbitrarily small pesticide
  pulses, making the printed inequalities negative while the susceptible-pest Floquet multiplier
  exceeds $1$ and positive trajectories diverge from `pestFreeOrbit`. The declarations
  `counterexample_unrepaired_cond1_same_period` ($\tau_1 = \tau_2 = 1$) and
  `counterexample_unrepaired_cond3_diff_period` ($\tau_1 = 3 \neq 2 = \tau_2$) verify this
  statement discrepancy on strictly positive 18-parameter configurations with $c_1, c_2, \theta < 1$
  and initial state `counterexamplePositiveInit` in $(0, \infty)^5$. Restoring $c_1 \alpha k$ (or
  using the sharper time-averaged Floquet conditions of `\label{LS0}`) recovers local and global
  asymptotic stability.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2304_13548

/-! ## 1. Converse Floquet and Time-Averaged Instability of the Pest-Free Orbit -/

namespace IPMParams

private theorem coord_bounds_of_norm_sub_pestFreeOrbit_lt {p : IPMParams} {Y : State}
    {s ε : ℝ} (hnorm : ‖Y - p.pestFreeOrbit s‖ < ε) :
    p.k - ε ≤ crop Y ∧ susceptiblePest Y < ε ∧ infectedPest Y < ε ∧
      biopesticide Y ≤ p.vStar s + ε ∧ chemPesticide Y ≤ p.sStar s + ε := by
  have hc : |crop Y - p.k| < ε := by
    simpa [crop_sub, crop_pestFreeOrbit] using
      (abs_crop_le_norm (Y - p.pestFreeOrbit s)).trans_lt hnorm
  have hy : |susceptiblePest Y| < ε := by
    simpa [susceptiblePest_sub, susceptiblePest_pestFreeOrbit] using
      (abs_susceptiblePest_le_norm (Y - p.pestFreeOrbit s)).trans_lt hnorm
  have hz : |infectedPest Y| < ε := by
    simpa [infectedPest_sub, infectedPest_pestFreeOrbit] using
      (abs_infectedPest_le_norm (Y - p.pestFreeOrbit s)).trans_lt hnorm
  have hv : |biopesticide Y - p.vStar s| < ε := by
    simpa [biopesticide_sub, biopesticide_pestFreeOrbit] using
      (abs_biopesticide_le_norm (Y - p.pestFreeOrbit s)).trans_lt hnorm
  have hs : |chemPesticide Y - p.sStar s| < ε := by
    simpa [chemPesticide_sub, chemPesticide_pestFreeOrbit] using
      (abs_chemPesticide_le_norm (Y - p.pestFreeOrbit s)).trans_lt hnorm
  exact ⟨by linarith [(abs_lt.mp hc).1], (le_abs_self _).trans_lt hy,
    (le_abs_self _).trans_lt hz, by linarith [(abs_lt.mp hv).2],
    by linarith [(abs_lt.mp hs).2]⟩

private theorem intervalIntegrable_crop_on_pos {p : IPMParams} {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ crop (X s)) volume a b := by
  have hcont : ContinuousOn (fun s ↦ crop (X s)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun s hs ↦ (hX.continuousAt_crop (ha.trans_le hs.1)).continuousWithinAt
  exact hcont.intervalIntegrable

private theorem intervalIntegrable_biopesticide_on_pos {p : IPMParams}
    (hp : p.HasStandingAssumptions) {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ biopesticide (X s)) volume a b := by
  have hres : ContinuousOn (p.bioResidual X) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun s hs ↦ (hX.continuousAt_bioResidual hp (ha.trans_le hs.1)).continuousWithinAt
  have heq : (fun s ↦ biopesticide (X s)) = fun s ↦ p.bioResidual X s + p.vStar s :=
    funext (p.biopesticide_eq_bioResidual_add X)
  rw [heq]
  exact hres.intervalIntegrable.add (p.intervalIntegrable_vStar hp a b)

private theorem intervalIntegrable_chemPesticide_on_pos {p : IPMParams}
    (hp : p.HasStandingAssumptions) {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ chemPesticide (X s)) volume a b := by
  have hres : ContinuousOn (p.chemResidual X) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun s hs ↦ (hX.continuousAt_chemResidual hp (ha.trans_le hs.1)).continuousWithinAt
  have heq : (fun s ↦ chemPesticide (X s)) = fun s ↦ p.chemResidual X s + p.sStar s :=
    funext (p.chemPesticide_eq_chemResidual_add X)
  rw [heq]
  exact hres.intervalIntegrable.add (p.intervalIntegrable_sStar hp a b)

/-! ### 1.1 Susceptible-Pest Time-Averaged and Converse Floquet Instability -/

private noncomputable def instabilityRadius₂ (p : IPMParams) : ℝ :=
  ((p.c₁ * p.α * p.k - p.d) -
    (p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂))) /
    (2 * (p.c₁ * p.α + p.lmb + p.m₁ + 1))

private theorem instabilityRadius₂_pos {p : IPMParams} (hp : p.HasStandingAssumptions)
    (h₂_gt : p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) <
      p.c₁ * p.α * p.k - p.d) :
    0 < instabilityRadius₂ p := by
  dsimp [instabilityRadius₂]
  refine div_pos (sub_pos.mpr h₂_gt) (mul_pos two_pos ?_)
  have := mul_nonneg hp.c₁_nonneg hp.α_nonneg
  have := hp.lmb_nonneg; have := hp.m₁_nonneg
  linarith

private theorem not_forall_norm_sub_pestFreeOrbit_lt_of_avg_gt₂ {p : IPMParams}
    (hp : p.HasStandingAssumptions)
    (h₂_gt : p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) <
      p.c₁ * p.α * p.k - p.d)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) (hy₀ : 0 < susceptiblePest X₀)
    {T : ℝ} (hT : 0 < T) :
    ¬ ∀ s ≥ T, ‖X s - p.pestFreeOrbit s‖ < instabilityRadius₂ p := by
  let σ : ℝ := (p.c₁ * p.α * p.k - p.d) -
    (p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂))
  have hσ_pos : 0 < σ := sub_pos.mpr h₂_gt
  let L : ℝ := p.c₁ * p.α + p.lmb + p.m₁ + 1
  have hL_pos : 0 < L := by
    dsimp [L]
    have := mul_nonneg hp.c₁_nonneg hp.α_nonneg
    have := hp.lmb_nonneg; have := hp.m₁_nonneg
    linarith
  let ε₀ : ℝ := instabilityRadius₂ p
  have hε₀_pos : 0 < ε₀ := instabilityRadius₂_pos hp h₂_gt
  have hε₀_le : (p.c₁ * p.α + p.lmb + p.m₁) * ε₀ ≤ σ / 2 := by
    have hcoeff : p.c₁ * p.α + p.lmb + p.m₁ ≤ L := by dsimp [L]; linarith
    calc (p.c₁ * p.α + p.lmb + p.m₁) * ε₀
      _ ≤ L * (σ / (2 * L)) := mul_le_mul_of_nonneg_right hcoeff hε₀_pos.le
      _ = σ / 2 := by field_simp [hL_pos.ne']
  intro hall
  change ∀ s ≥ T, ‖X s - p.pestFreeOrbit s‖ < ε₀ at hall
  have hyT_pos : 0 < susceptiblePest (X T) := hX.susceptiblePest_pos_of_pos hp hy₀ hT
  let C₀ : ℝ := p.lmb * (p.vᵢ / p.γ) + p.m₁ * (p.sᵢ / p.μ)
  have hC₀_nonneg : 0 ≤ C₀ := by
    dsimp [C₀]
    have := hp.lmb_nonneg; have := hp.vᵢ_nonneg; have := hp.γ_pos
    have := hp.m₁_nonneg; have := hp.sᵢ_nonneg; have := hp.μ_pos
    positivity
  let t₁ : ℝ := T + (ε₀ / susceptiblePest (X T) + C₀ + 1) / (σ / 2)
  have ht₁_ge : T ≤ t₁ := by
    dsimp [t₁]
    exact le_add_of_nonneg_right (div_nonneg (by positivity) (half_pos hσ_pos).le)
  have hgrow : susceptiblePest (X T) * Real.exp ((σ / 2) * (t₁ - T) - C₀) ≤
      susceptiblePest (X t₁) := by
    rw [hX.susceptiblePest_eq_mul_exp_on_Icc hp hT ht₁_ge]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hyT_pos.le
    let A : ℝ := p.c₁ * p.α * p.k - p.d - (p.c₁ * p.α + p.lmb + p.m₁) * ε₀
    let low : ℝ → ℝ := fun s ↦ A - p.lmb * p.vStar s - p.m₁ * p.sStar s
    let rate : ℝ → ℝ := fun s ↦
      p.c₁ * p.α * crop (X s) - p.lmb * biopesticide (X s) - p.d - p.m₁ * chemPesticide (X s)
    have hlow_int : IntervalIntegrable low volume T t₁ :=
      (intervalIntegrable_const.sub ((p.intervalIntegrable_vStar hp T t₁).const_mul p.lmb)).sub
        ((p.intervalIntegrable_sStar hp T t₁).const_mul p.m₁)
    have hrate_int : IntervalIntegrable rate volume T t₁ :=
      (((intervalIntegrable_crop_on_pos hX hT ht₁_ge).const_mul (p.c₁ * p.α)).sub
        ((intervalIntegrable_biopesticide_on_pos hp hX hT ht₁_ge).const_mul p.lmb)).sub
        intervalIntegrable_const |>.sub
        ((intervalIntegrable_chemPesticide_on_pos hp hX hT ht₁_ge).const_mul p.m₁)
    have hpt : ∀ s ∈ Icc T t₁, low s ≤ rate s := fun s hs ↦ by
      rcases coord_bounds_of_norm_sub_pestFreeOrbit_lt (hall s hs.1) with ⟨hx, _, _, hv, hch⟩
      have h1 : p.c₁ * p.α * (p.k - ε₀) ≤ p.c₁ * p.α * crop (X s) :=
        mul_le_mul_of_nonneg_left hx (mul_nonneg hp.c₁_nonneg hp.α_nonneg)
      have h2 : p.lmb * biopesticide (X s) ≤ p.lmb * (p.vStar s + ε₀) :=
        mul_le_mul_of_nonneg_left hv hp.lmb_nonneg
      have h3 : p.m₁ * chemPesticide (X s) ≤ p.m₁ * (p.sStar s + ε₀) :=
        mul_le_mul_of_nonneg_left hch hp.m₁_nonneg
      dsimp only [low, rate, A]
      linarith
    have hint_mono : ∫ s in T..t₁, low s ≤ ∫ s in T..t₁, rate s :=
      intervalIntegral.integral_mono_on ht₁_ge hlow_int hrate_int hpt
    have hlow_eval : ∫ s in T..t₁, low s =
        A * (t₁ - T) - p.lmb * (∫ s in T..t₁, p.vStar s) -
          p.m₁ * (∫ s in T..t₁, p.sStar s) := by
      dsimp only [low]
      rw [integral_sub
          (intervalIntegrable_const.sub ((p.intervalIntegrable_vStar hp T t₁).const_mul p.lmb))
          ((p.intervalIntegrable_sStar hp T t₁).const_mul p.m₁),
        integral_sub intervalIntegrable_const
          ((p.intervalIntegrable_vStar hp T t₁).const_mul p.lmb),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (t₁ - T),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hv_le := mul_le_mul_of_nonneg_left (p.integral_vStar_le hp ht₁_ge) hp.lmb_nonneg
    have hs_le := mul_le_mul_of_nonneg_left (p.integral_sStar_le hp ht₁_ge) hp.m₁_nonneg
    have hσ_step : (σ / 2) * (t₁ - T) ≤
        (A - p.lmb * (p.vᵢ / (p.γ * p.τ₁)) - p.m₁ * (p.sᵢ / (p.μ * p.τ₂))) * (t₁ - T) := by
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr ht₁_ge)
      rw [mul_div_assoc', mul_div_assoc']
      dsimp only [A, σ] at hε₀_le ⊢
      linarith
    rw [hlow_eval] at hint_mono
    dsimp only [C₀, rate] at hint_mono ⊢
    linarith
  have hexp_arg : (σ / 2) * (t₁ - T) - C₀ = ε₀ / susceptiblePest (X T) + 1 := by
    dsimp only [t₁]
    have hσ2_ne : σ / 2 ≠ 0 := (half_pos hσ_pos).ne'
    field_simp [hσ2_ne]
    ring
  have hgt_ε₀ : ε₀ < susceptiblePest (X t₁) := by
    have hexp_ge := Real.add_one_le_exp (ε₀ / susceptiblePest (X T) + 1)
    rw [hexp_arg] at hgrow
    have hmul := mul_le_mul_of_nonneg_left hexp_ge hyT_pos.le
    have hlin : susceptiblePest (X T) * (ε₀ / susceptiblePest (X T) + 1 + 1) =
        ε₀ + 2 * susceptiblePest (X T) := by
      field_simp [hyT_pos.ne']
      ring
    linarith
  have hlt_ε₀ : susceptiblePest (X t₁) < ε₀ :=
    (coord_bounds_of_norm_sub_pestFreeOrbit_lt (hall t₁ ht₁_ge)).2.1
  exact hgt_ε₀.not_gt hlt_ε₀

/-- Time-averaged susceptible-pest instability: whenever the combined time-averaged biopesticide
and chemical mortality rate `λ vᵢ / (γ τ₁) + m₁ sᵢ / (μ τ₂)` is strictly smaller than the net
crop-supported growth rate `c₁ α k - d`, no solution `X` with `0 < susceptiblePest X₀` can
converge to `pestFreeOrbit` as `t → ∞` (for arbitrary positive periods `τ₁, τ₂`). -/
theorem not_tendsto_sub_pestFreeOrbit_of_avg_gt₂ {p : IPMParams} (hp : p.HasStandingAssumptions)
    (h₂_gt : p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) <
      p.c₁ * p.α * p.k - p.d)
    {X₀ : State} {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) (hy₀ : 0 < susceptiblePest X₀) :
    ¬ Tendsto (fun t ↦ X t - p.pestFreeOrbit t) atTop (𝓝 0) := by
  intro htend
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp htend (instabilityRadius₂ p)
    (instabilityRadius₂_pos hp h₂_gt)
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  refine not_forall_norm_sub_pestFreeOrbit_lt_of_avg_gt₂ hp h₂_gt hX hy₀ hT_pos fun s hs ↦ ?_
  simpa [dist_zero_right] using hT₀ s ((le_max_left T₀ 1).trans hs)

/-- Lyapunov instability of `pestFreeOrbit` whenever
`λ vᵢ / (γ τ₁) + m₁ sᵢ / (μ τ₂) < c₁ α k - d`. -/
theorem not_isLocallyStablePestFree_of_avg_gt₂ {p : IPMParams} (hp : p.HasStandingAssumptions)
    (h₂_gt : p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) <
      p.c₁ * p.α * p.k - p.d) :
    ¬ p.IsLocallyStablePestFree := by
  rw [isLocallyStablePestFree_iff]
  intro hstab
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hstab (instabilityRadius₂ p) (instabilityRadius₂_pos hp h₂_gt)
  let X₀ : State := p.pestFreeInitial + mkState 0 (δ / 2) 0 0 0
  have hX₀_nn : X₀ ∈ ODE.nonnegOrthant (Fin 5) := by
    rw [mem_nonnegOrthant_iff]
    simp only [X₀, crop_add, crop_pestFreeInitial, crop_mkState, add_zero,
      susceptiblePest_add, susceptiblePest_pestFreeInitial, susceptiblePest_mkState, zero_add,
      infectedPest_add, infectedPest_pestFreeInitial, infectedPest_mkState,
      biopesticide_add, biopesticide_pestFreeInitial, biopesticide_mkState,
      chemPesticide_add, chemPesticide_pestFreeInitial, chemPesticide_mkState]
    exact ⟨hp.k_nonneg, (half_pos hδ_pos).le, le_rfl, p.vStarZeroPlus_nonneg hp,
      p.sStarZeroPlus_nonneg hp⟩
  have hX₀_dist : ‖X₀ - p.pestFreeInitial‖ < δ := by
    have hsub : X₀ - p.pestFreeInitial = mkState 0 (δ / 2) 0 0 0 := add_sub_cancel_left _ _
    rw [hsub]
    calc ‖mkState 0 (δ / 2) 0 0 0‖
      _ ≤ |0| + |δ / 2| + |0| + |0| + |0| := norm_mkState_le 0 (δ / 2) 0 0 0
      _ = δ / 2 := by simp [abs_of_pos (half_pos hδ_pos)]
      _ < δ := half_lt_self hδ_pos
  have hy₀ : 0 < susceptiblePest X₀ := by
    simp only [X₀, susceptiblePest_add, susceptiblePest_pestFreeInitial, susceptiblePest_mkState,
      zero_add]
    exact half_pos hδ_pos
  obtain ⟨X, hX⟩ := p.exists_isSolutionFrom hp hX₀_nn
  exact not_forall_norm_sub_pestFreeOrbit_lt_of_avg_gt₂ hp h₂_gt hX hy₀ zero_lt_one fun s hs ↦
    hδ_spec X₀ X hX hX₀_dist s (zero_lt_one.trans_le hs)

/-- Failure of local asymptotic stability of `pestFreeOrbit` whenever
`λ vᵢ / (γ τ₁) + m₁ sᵢ / (μ τ₂) < c₁ α k - d`. -/
theorem not_isLocallyAsymptoticallyStablePestFree_of_avg_gt₂ {p : IPMParams}
    (hp : p.HasStandingAssumptions)
    (h₂_gt : p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) <
      p.c₁ * p.α * p.k - p.d) :
    ¬ p.IsLocallyAsymptoticallyStablePestFree := fun h ↦
  p.not_isLocallyStablePestFree_of_avg_gt₂ hp h₂_gt
    (p.isLocallyAsymptoticallyStablePestFree_iff.mp h).1

/-- Failure of global asymptotic stability of `pestFreeOrbit` whenever
`λ vᵢ / (γ τ₁) + m₁ sᵢ / (μ τ₂) < c₁ α k - d`. -/
theorem not_isGloballyAsymptoticallyStablePestFree_of_avg_gt₂ {p : IPMParams}
    (hp : p.HasStandingAssumptions)
    (h₂_gt : p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) <
      p.c₁ * p.α * p.k - p.d) :
    ¬ p.IsGloballyAsymptoticallyStablePestFree := fun h ↦
  p.not_isLocallyStablePestFree_of_avg_gt₂ hp h₂_gt
    (p.isGloballyAsymptoticallyStablePestFree_iff.mp h).1

/-- Closed-form characterization of `1 < floquetMultiplier₂` under equal impulse periods
`τ₁ = τ₂`. -/
theorem one_lt_floquetMultiplier₂_iff {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hτ : p.τ₁ = p.τ₂) :
    1 < p.floquetMultiplier₂ ↔
      p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) <
        p.c₁ * p.α * p.k - p.d := by
  rw [p.floquetMultiplier₂_eq hp hτ, Real.one_lt_exp_iff, ← hτ]
  have hτ₁_pos := hp.τ₁_pos
  have hdiv : p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₁) =
      (p.lmb * p.vᵢ / p.γ + p.m₁ * p.sᵢ / p.μ) / p.τ₁ := by
    rw [add_div, div_div, div_div]
  rw [hdiv, div_lt_iff₀ hτ₁_pos]
  constructor <;> intro h <;> linarith

/-- Converse Floquet instability for the susceptible-pest mode: when `τ₁ = τ₂` and
`1 < floquetMultiplier₂`, `pestFreeOrbit` is Lyapunov unstable. -/
theorem not_isLocallyStablePestFree_of_one_lt_floquetMultiplier₂ {p : IPMParams}
    (hp : p.HasStandingAssumptions) (hτ : p.τ₁ = p.τ₂) (h₂ : 1 < p.floquetMultiplier₂) :
    ¬ p.IsLocallyStablePestFree :=
  p.not_isLocallyStablePestFree_of_avg_gt₂ hp ((p.one_lt_floquetMultiplier₂_iff hp hτ).mp h₂)

/-- When `τ₁ = τ₂` and `1 < floquetMultiplier₂`, `pestFreeOrbit` is not locally asymptotically
stable. -/
theorem not_isLocallyAsymptoticallyStablePestFree_of_one_lt_floquetMultiplier₂ {p : IPMParams}
    (hp : p.HasStandingAssumptions) (hτ : p.τ₁ = p.τ₂) (h₂ : 1 < p.floquetMultiplier₂) :
    ¬ p.IsLocallyAsymptoticallyStablePestFree :=
  p.not_isLocallyAsymptoticallyStablePestFree_of_avg_gt₂ hp
    ((p.one_lt_floquetMultiplier₂_iff hp hτ).mp h₂)

/-- When `τ₁ = τ₂` and `1 < floquetMultiplier₂`, `pestFreeOrbit` is not globally asymptotically
stable. -/
theorem not_isGloballyAsymptoticallyStablePestFree_of_one_lt_floquetMultiplier₂ {p : IPMParams}
    (hp : p.HasStandingAssumptions) (hτ : p.τ₁ = p.τ₂) (h₂ : 1 < p.floquetMultiplier₂) :
    ¬ p.IsGloballyAsymptoticallyStablePestFree :=
  p.not_isGloballyAsymptoticallyStablePestFree_of_avg_gt₂ hp
    ((p.one_lt_floquetMultiplier₂_iff hp hτ).mp h₂)

/-! ### 1.2 Infected-Pest Lower Comparison, Forward Positivity, and Instability -/

private def infectedPestBaseRate (p : IPMParams) (Y : State) : ℝ :=
  p.c₂ * p.φ * p.α * crop Y - (p.d + p.δ) - p.m₂ * chemPesticide Y

private theorem intervalIntegrable_infectedPestBaseRate {p : IPMParams}
    (hp : p.HasStandingAssumptions) {X₀ : State} {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ infectedPestBaseRate p (X s)) volume a b := by
  let xExt : ℝ → ℝ := fun s ↦ if s = 0 then crop X₀ else crop (X s)
  have hxExt_cont : ContinuousOn xExt (Icc 0 b) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
      have hev : xExt =ᶠ[𝓝[>] 0] fun r ↦ crop (X r) := by
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        simp [xExt, hr.ne']
      change Tendsto xExt (𝓝[>] 0) (𝓝 (xExt 0))
      simp only [xExt, ↓reduceIte]
      exact (tendsto_state_iff.mp hX.tendsto_zero_right).1.congr' hev.symm
    · have hev : xExt =ᶠ[𝓝 s] fun r ↦ crop (X r) := by
        filter_upwards [Ioi_mem_nhds hs_pos] with r (hr : 0 < r)
        simp [xExt, hr.ne']
      exact ((hX.continuousAt_crop hs_pos).congr hev.symm).continuousWithinAt
  have hx_int : IntervalIntegrable (fun s ↦ crop (X s)) volume a b := by
    have hxExt_int : IntervalIntegrable xExt volume a b :=
      (uIcc_of_le hab ▸ hxExt_cont.mono (Icc_subset_Icc_left ha)).intervalIntegrable
    refine hxExt_int.congr fun s hs ↦ ?_
    rw [uIoc_of_le hab] at hs
    simp [xExt, (ha.trans_lt hs.1).ne']
  have hs_int : IntervalIntegrable (fun s ↦ chemPesticide (X s)) volume a b := by
    let sClosed : ℝ → ℝ := fun s ↦
      (chemPesticide X₀ - p.sStarZeroPlus) * Real.exp (-p.μ * s) + p.sStar s
    have hclosed_int : IntervalIntegrable sClosed volume a b :=
      (Continuous.intervalIntegrable (by fun_prop) a b).add
        (p.intervalIntegrable_sStar hp a b)
    refine hclosed_int.congr fun s hs ↦ ?_
    rw [uIoc_of_le hab] at hs
    exact (hX.chemPesticide_eq hp (ha.trans_lt hs.1)).symm
  dsimp [infectedPestBaseRate]
  exact ((hx_int.const_mul (p.c₂ * p.φ * p.α)).sub intervalIntegrable_const).sub
    (hs_int.const_mul p.m₂)

namespace IsSolutionFrom

private noncomputable def infectedPestGauge (p : IPMParams) (X₀ : State) (X : ℝ → State)
    (t : ℝ) : ℝ :=
  (if t = 0 then infectedPest X₀ else infectedPest (X t)) *
    Real.exp (-(∫ s in (0 : ℝ)..t, infectedPestBaseRate p (X s)))

private theorem infectedPestGauge_eq_sliceCurve (p : IPMParams) (X₀ : State) (X : ℝ → State)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc (p.impulseTime k) (p.impulseTime (k + 1)))
    (hpos : ∀ m : ℕ, 0 < m → 0 < p.impulseTime m) :
    infectedPestGauge p X₀ X t =
      infectedPest (p.sliceCurve X₀ X k t) *
        Real.exp (-(∫ s in (0 : ℝ)..t, infectedPestBaseRate p (X s))) := by
  dsimp [infectedPestGauge]
  congr 1
  rcases eq_or_ne t (p.impulseTime k) with rfl | hne
  · cases k with
    | zero => simp
    | succ m =>
      have hm_pos : 0 < p.impulseTime (m + 1) := hpos (m + 1) (Nat.succ_pos m)
      rw [ite_eq_right_iff.mpr fun h0 ↦ (hm_pos.ne' h0).elim, p.sliceCurve_left X₀ X (m + 1)]
      simp
  · rw [p.sliceCurve_eq_of_ne X₀ X k hne]
    have ht_pos : 0 < t := by
      cases k with
      | zero => exact lt_of_le_of_ne (by simpa using ht.1) hne.symm
      | succ m => exact (hpos (m + 1) (Nat.succ_pos m)).trans_le ht.1
    exact ite_eq_right_iff.mpr fun h0 ↦ (ht_pos.ne' h0).elim

private theorem monotoneOn_infectedPestGauge_Icc_slice {p : IPMParams}
    (hp : p.HasStandingAssumptions) {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) (k : ℕ) :
    MonotoneOn (infectedPestGauge p X₀ X) (Icc (p.impulseTime k) (p.impulseTime (k + 1))) := by
  intro u hu v hv huv
  let c := p.sliceCurve X₀ X k
  have hc_cont : ContinuousOn c (Icc u v) :=
    (hX.continuousOn_sliceCurve hp k).mono (Icc_subset_Icc hu.1 hv.2)
  let q : ℝ → ℝ := fun r ↦ -infectedPestBaseRate p (c r)
  have hq_cont : ContinuousOn q (Icc u v) := by
    dsimp [q, infectedPestBaseRate]
    exact (((continuousOn_const.mul (continuous_crop.comp_continuousOn hc_cont)).sub
      continuousOn_const).sub
      (continuousOn_const.mul (continuous_chemPesticide.comp_continuousOn hc_cont))).neg
  have hcmp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg huv
    (continuous_infectedPest.comp_continuousOn hc_cont)
    (hq_cont.mono Ioo_subset_Icc_self)
    (uIcc_of_le huv ▸ hq_cont).intervalIntegrable
    (f' := fun r ↦ infectedPest (p.ipmDrift (c r)))
    (fun r hr ↦ (hasDerivAt_state_iff.mp
      (hX.hasDerivAt_sliceCurve hp k ⟨hu.1.trans_lt hr.1, hr.2.trans_le hv.2⟩)).2.2.1)
    (fun r hr ↦ by
      have hnn := mem_nonnegOrthant_iff.mp
        (hX.sliceCurve_mem_nonnegOrthant hp hX₀ k r
          ⟨(hu.1.trans_lt hr.1).le, (hr.2.trans_le hv.2).le⟩)
      dsimp only [Function.comp_apply, q, infectedPestBaseRate]
      rw [infectedPest_ipmDrift]
      have hlmb : 0 ≤ p.lmb * susceptiblePest (c r) * biopesticide (c r) :=
        mul_nonneg (mul_nonneg hp.lmb_nonneg hnn.2.1) hnn.2.2.2.1
      linarith)
  dsimp only [Function.comp_apply] at hcmp
  have hint_eq : -(∫ r in u..v, q r) = ∫ r in u..v, infectedPestBaseRate p (X r) := by
    dsimp only [q]
    rw [intervalIntegral.integral_neg, neg_neg]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le huv] at hr
    dsimp only [c]
    rw [p.sliceCurve_eq_of_ne X₀ X k (hu.1.trans_lt hr.1).ne']
  rw [hint_eq] at hcmp
  have hu0 : 0 ≤ u := (p.impulseTime_nonneg hp k).trans hu.1
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_infectedPestBaseRate hp hX le_rfl hu0)
    (intervalIntegrable_infectedPestBaseRate hp hX hu0 huv)
  have hmul := mul_le_mul_of_nonneg_right hcmp
    (Real.exp_pos (-(∫ s in (0 : ℝ)..v, infectedPestBaseRate p (X s)))).le
  have hexp_lhs : Real.exp (∫ r in u..v, infectedPestBaseRate p (X r)) *
      Real.exp (-(∫ s in (0 : ℝ)..v, infectedPestBaseRate p (X s))) =
      Real.exp (-(∫ s in (0 : ℝ)..u, infectedPestBaseRate p (X s))) := by
    rw [← Real.exp_add, ← hadj]
    congr 1
    ring
  rw [mul_assoc, hexp_lhs] at hmul
  rwa [infectedPestGauge_eq_sliceCurve p X₀ X k hu fun _ ↦ p.impulseTime_pos_of_pos hp,
    infectedPestGauge_eq_sliceCurve p X₀ X k hv fun _ ↦ p.impulseTime_pos_of_pos hp]

private theorem monotoneOn_infectedPestGauge_Ici_zero {p : IPMParams}
    (hp : p.HasStandingAssumptions) {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) :
    MonotoneOn (infectedPestGauge p X₀ X) (Ici 0) := by
  have hpref : ∀ n : ℕ, MonotoneOn (infectedPestGauge p X₀ X) (Icc 0 (p.impulseTime n)) := by
    intro n
    induction n with
    | zero =>
      intro u hu v hv _
      have hu0 : u = 0 := le_antisymm (by simpa using hu.2) hu.1
      have hv0 : v = 0 := le_antisymm (by simpa using hv.2) hv.1
      rw [hu0, hv0]
    | succ n ih =>
      intro u hu v hv huv
      let m := p.impulseTime n
      have hm0 : 0 ≤ m := p.impulseTime_nonneg hp n
      have hmn1 : m ≤ p.impulseTime (n + 1) :=
        (p.strictMono_impulseTime hp (Nat.lt_succ_self n)).le
      have hslice := monotoneOn_infectedPestGauge_Icc_slice hp hX₀ hX n
      rcases le_total v m with hvm | hmv
      · exact ih ⟨hu.1, huv.trans hvm⟩ ⟨hv.1, hvm⟩ huv
      · rcases le_total m u with hmu | hum
        · exact hslice ⟨hmu, hu.2⟩ ⟨hmv, hv.2⟩ huv
        · exact (ih ⟨hu.1, hum⟩ ⟨hm0, le_rfl⟩ hum).trans
            (hslice ⟨le_rfl, hmn1⟩ ⟨hmv, hv.2⟩ hmv)
  intro a ha b hb hab
  obtain ⟨n, hbn⟩ := ((tendsto_atTop.mp (p.tendsto_impulseTime_atTop hp)) b).exists
  exact hpref n ⟨ha, hab.trans hbn⟩ ⟨hb, hbn⟩ hab

/-- Lower exponential comparison bound for `infectedPest (X t)` from `0` to any `t > 0` along
any nonnegative trajectory `X`. -/
theorem infectedPest_ge_mul_exp {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {t : ℝ} (ht : 0 < t) :
    infectedPest X₀ *
      Real.exp (∫ s in (0 : ℝ)..t,
        (p.c₂ * p.φ * p.α * crop (X s) - (p.d + p.δ) - p.m₂ * chemPesticide (X s))) ≤
      infectedPest (X t) := by
  have hle := monotoneOn_infectedPestGauge_Ici_zero hp hX₀ hX (le_rfl : (0 : ℝ) ∈ Ici 0)
    ht.le ht.le
  dsimp only [infectedPestGauge] at hle
  simp only [↓reduceIte, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one,
    ht.ne'] at hle
  have hmul := mul_le_mul_of_nonneg_right hle
    (Real.exp_pos (∫ s in (0 : ℝ)..t, infectedPestBaseRate p (X s))).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Lower exponential comparison bound relating `infectedPest (X a)` and `infectedPest (X b)` on
any interval `[a, b]` with `0 < a ≤ b` along any nonnegative trajectory `X`. -/
theorem infectedPest_ge_mul_exp_on_Icc {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    infectedPest (X a) *
      Real.exp (∫ s in a..b,
        (p.c₂ * p.φ * p.α * crop (X s) - (p.d + p.δ) - p.m₂ * chemPesticide (X s))) ≤
      infectedPest (X b) := by
  have hb : 0 < b := ha.trans_le hab
  have hle := monotoneOn_infectedPestGauge_Ici_zero hp hX₀ hX ha.le hb.le hab
  dsimp only [infectedPestGauge] at hle
  simp only [ha.ne', hb.ne', ↓reduceIte] at hle
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_infectedPestBaseRate hp hX le_rfl ha.le)
    (intervalIntegrable_infectedPestBaseRate hp hX ha.le hab)
  have hmul := mul_le_mul_of_nonneg_right hle
    (Real.exp_pos (∫ s in (0 : ℝ)..b, infectedPestBaseRate p (X s))).le
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    mul_one, ← hadj, show -(∫ s in (0 : ℝ)..a, infectedPestBaseRate p (X s)) +
      ((∫ s in (0 : ℝ)..a, infectedPestBaseRate p (X s)) +
        ∫ s in a..b, infectedPestBaseRate p (X s)) =
      ∫ s in a..b, infectedPestBaseRate p (X s) by ring] at hmul
  exact hmul

/-- Strict forward positivity of `infectedPest` on `(0, ∞)` whenever
`X₀ ∈ ODE.nonnegOrthant (Fin 5)` and `0 < infectedPest X₀`. -/
theorem infectedPest_pos_of_pos {p : IPMParams} (hp : p.HasStandingAssumptions)
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) (hz₀ : 0 < infectedPest X₀) {t : ℝ} (ht : 0 < t) :
    0 < infectedPest (X t) :=
  (mul_pos hz₀ (Real.exp_pos _)).trans_le (hX.infectedPest_ge_mul_exp hp hX₀ ht)

end IsSolutionFrom

private noncomputable def instabilityRadius₃ (p : IPMParams) : ℝ :=
  ((p.c₂ * p.φ * p.k * p.α - (p.d + p.δ)) - p.m₂ * p.sᵢ / (p.μ * p.τ₂)) /
    (2 * (p.c₂ * p.φ * p.α + p.m₂ + 1))

private theorem instabilityRadius₃_pos {p : IPMParams} (hp : p.HasStandingAssumptions)
    (h₃_gt : p.m₂ * p.sᵢ / (p.μ * p.τ₂) < p.c₂ * p.φ * p.k * p.α - (p.d + p.δ)) :
    0 < instabilityRadius₃ p := by
  dsimp [instabilityRadius₃]
  refine div_pos (sub_pos.mpr h₃_gt) (mul_pos two_pos ?_)
  have := mul_nonneg (mul_nonneg hp.c₂_nonneg hp.φ_nonneg) hp.α_nonneg
  have := hp.m₂_nonneg
  linarith

private theorem not_forall_norm_sub_pestFreeOrbit_lt_of_avg_gt₃ {p : IPMParams}
    (hp : p.HasStandingAssumptions)
    (h₃_gt : p.m₂ * p.sᵢ / (p.μ * p.τ₂) < p.c₂ * p.φ * p.k * p.α - (p.d + p.δ))
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) (hz₀ : 0 < infectedPest X₀) {T : ℝ} (hT : 0 < T) :
    ¬ ∀ s ≥ T, ‖X s - p.pestFreeOrbit s‖ < instabilityRadius₃ p := by
  let σ₃ : ℝ := (p.c₂ * p.φ * p.k * p.α - (p.d + p.δ)) - p.m₂ * p.sᵢ / (p.μ * p.τ₂)
  have hσ₃_pos : 0 < σ₃ := sub_pos.mpr h₃_gt
  let L₃ : ℝ := p.c₂ * p.φ * p.α + p.m₂ + 1
  have hL₃_pos : 0 < L₃ := by
    dsimp [L₃]
    have := mul_nonneg (mul_nonneg hp.c₂_nonneg hp.φ_nonneg) hp.α_nonneg
    have := hp.m₂_nonneg
    linarith
  let ε₃ : ℝ := instabilityRadius₃ p
  have hε₃_pos : 0 < ε₃ := instabilityRadius₃_pos hp h₃_gt
  have hε₃_le : (p.c₂ * p.φ * p.α + p.m₂) * ε₃ ≤ σ₃ / 2 := by
    have hcoeff : p.c₂ * p.φ * p.α + p.m₂ ≤ L₃ := by dsimp [L₃]; linarith
    calc (p.c₂ * p.φ * p.α + p.m₂) * ε₃
      _ ≤ L₃ * (σ₃ / (2 * L₃)) := mul_le_mul_of_nonneg_right hcoeff hε₃_pos.le
      _ = σ₃ / 2 := by field_simp [hL₃_pos.ne']
  intro hall
  change ∀ s ≥ T, ‖X s - p.pestFreeOrbit s‖ < ε₃ at hall
  have hzT_pos : 0 < infectedPest (X T) := hX.infectedPest_pos_of_pos hp hX₀ hz₀ hT
  let C₃ : ℝ := p.m₂ * (p.sᵢ / p.μ)
  have hC₃_nonneg : 0 ≤ C₃ := by
    dsimp [C₃]
    have := hp.m₂_nonneg; have := hp.sᵢ_nonneg; have := hp.μ_pos
    positivity
  let t₁ : ℝ := T + (ε₃ / infectedPest (X T) + C₃ + 1) / (σ₃ / 2)
  have ht₁_ge : T ≤ t₁ := by
    dsimp [t₁]
    exact le_add_of_nonneg_right (div_nonneg (by positivity) (half_pos hσ₃_pos).le)
  have hgrow : infectedPest (X T) * Real.exp ((σ₃ / 2) * (t₁ - T) - C₃) ≤
      infectedPest (X t₁) := by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hzT_pos.le).trans
      (hX.infectedPest_ge_mul_exp_on_Icc hp hX₀ hT ht₁_ge)
    let A₃ : ℝ := p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - (p.c₂ * p.φ * p.α + p.m₂) * ε₃
    let low₃ : ℝ → ℝ := fun s ↦ A₃ - p.m₂ * p.sStar s
    let rate₃ : ℝ → ℝ := fun s ↦
      p.c₂ * p.φ * p.α * crop (X s) - (p.d + p.δ) - p.m₂ * chemPesticide (X s)
    have hlow_int : IntervalIntegrable low₃ volume T t₁ :=
      intervalIntegrable_const.sub ((p.intervalIntegrable_sStar hp T t₁).const_mul p.m₂)
    have hrate_int : IntervalIntegrable rate₃ volume T t₁ :=
      intervalIntegrable_infectedPestBaseRate hp hX hT.le ht₁_ge
    have hpt : ∀ s ∈ Icc T t₁, low₃ s ≤ rate₃ s := fun s hs ↦ by
      rcases coord_bounds_of_norm_sub_pestFreeOrbit_lt (hall s hs.1) with ⟨hx, _, _, _, hch⟩
      have h1 : p.c₂ * p.φ * p.α * (p.k - ε₃) ≤ p.c₂ * p.φ * p.α * crop (X s) :=
        mul_le_mul_of_nonneg_left hx
          (mul_nonneg (mul_nonneg hp.c₂_nonneg hp.φ_nonneg) hp.α_nonneg)
      have h2 : p.m₂ * chemPesticide (X s) ≤ p.m₂ * (p.sStar s + ε₃) :=
        mul_le_mul_of_nonneg_left hch hp.m₂_nonneg
      dsimp only [low₃, rate₃, A₃]
      linarith
    have hint_mono : ∫ s in T..t₁, low₃ s ≤ ∫ s in T..t₁, rate₃ s :=
      intervalIntegral.integral_mono_on ht₁_ge hlow_int hrate_int hpt
    have hlow_eval : ∫ s in T..t₁, low₃ s =
        A₃ * (t₁ - T) - p.m₂ * (∫ s in T..t₁, p.sStar s) := by
      dsimp only [low₃]
      rw [integral_sub intervalIntegrable_const
          ((p.intervalIntegrable_sStar hp T t₁).const_mul p.m₂),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (t₁ - T),
        intervalIntegral.integral_const_mul]
    have hs_le := mul_le_mul_of_nonneg_left (p.integral_sStar_le hp ht₁_ge) hp.m₂_nonneg
    have hσ_step : (σ₃ / 2) * (t₁ - T) ≤
        (A₃ - p.m₂ * (p.sᵢ / (p.μ * p.τ₂))) * (t₁ - T) := by
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr ht₁_ge)
      rw [mul_div_assoc']
      dsimp only [A₃, σ₃] at hε₃_le ⊢
      linarith
    rw [hlow_eval] at hint_mono
    dsimp only [C₃, rate₃] at hint_mono ⊢
    linarith
  have hexp_arg : (σ₃ / 2) * (t₁ - T) - C₃ = ε₃ / infectedPest (X T) + 1 := by
    dsimp only [t₁]
    have hσ3_ne : σ₃ / 2 ≠ 0 := (half_pos hσ₃_pos).ne'
    field_simp [hσ3_ne]
    ring
  have hgt_ε₃ : ε₃ < infectedPest (X t₁) := by
    have hexp_ge := Real.add_one_le_exp (ε₃ / infectedPest (X T) + 1)
    rw [hexp_arg] at hgrow
    have hmul := mul_le_mul_of_nonneg_left hexp_ge hzT_pos.le
    have hlin : infectedPest (X T) * (ε₃ / infectedPest (X T) + 1 + 1) =
        ε₃ + 2 * infectedPest (X T) := by
      field_simp [hzT_pos.ne']
      ring
    linarith
  have hlt_ε₃ : infectedPest (X t₁) < ε₃ :=
    (coord_bounds_of_norm_sub_pestFreeOrbit_lt (hall t₁ ht₁_ge)).2.2.1
  exact hgt_ε₃.not_gt hlt_ε₃

/-- Time-averaged infected-pest instability: whenever the time-averaged chemical mortality rate
`m₂ sᵢ / (μ τ₂)` is strictly smaller than the net crop-supported infected growth rate
`c₂ φ k α - (d + δ)`, no nonnegative trajectory `X` with `0 < infectedPest X₀` can converge to
`pestFreeOrbit` as `t → ∞`. -/
theorem not_tendsto_sub_pestFreeOrbit_of_avg_gt₃ {p : IPMParams} (hp : p.HasStandingAssumptions)
    (h₃_gt : p.m₂ * p.sᵢ / (p.μ * p.τ₂) < p.c₂ * p.φ * p.k * p.α - (p.d + p.δ))
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) (hz₀ : 0 < infectedPest X₀) :
    ¬ Tendsto (fun t ↦ X t - p.pestFreeOrbit t) atTop (𝓝 0) := by
  intro htend
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp htend (instabilityRadius₃ p)
    (instabilityRadius₃_pos hp h₃_gt)
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  refine not_forall_norm_sub_pestFreeOrbit_lt_of_avg_gt₃ hp h₃_gt hX₀ hX hz₀ hT_pos fun s hs ↦ ?_
  simpa [dist_zero_right] using hT₀ s ((le_max_left T₀ 1).trans hs)

/-- Lyapunov instability of `pestFreeOrbit` whenever
`m₂ sᵢ / (μ τ₂) < c₂ φ k α - (d + δ)`. -/
theorem not_isLocallyStablePestFree_of_avg_gt₃ {p : IPMParams} (hp : p.HasStandingAssumptions)
    (h₃_gt : p.m₂ * p.sᵢ / (p.μ * p.τ₂) < p.c₂ * p.φ * p.k * p.α - (p.d + p.δ)) :
    ¬ p.IsLocallyStablePestFree := by
  rw [isLocallyStablePestFree_iff]
  intro hstab
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hstab (instabilityRadius₃ p) (instabilityRadius₃_pos hp h₃_gt)
  let X₀ : State := p.pestFreeInitial + mkState 0 0 (δ / 2) 0 0
  have hX₀_nn : X₀ ∈ ODE.nonnegOrthant (Fin 5) := by
    rw [mem_nonnegOrthant_iff]
    simp only [X₀, crop_add, crop_pestFreeInitial, crop_mkState, add_zero,
      susceptiblePest_add, susceptiblePest_pestFreeInitial, susceptiblePest_mkState,
      infectedPest_add, infectedPest_pestFreeInitial, infectedPest_mkState, zero_add,
      biopesticide_add, biopesticide_pestFreeInitial, biopesticide_mkState,
      chemPesticide_add, chemPesticide_pestFreeInitial, chemPesticide_mkState]
    exact ⟨hp.k_nonneg, le_rfl, (half_pos hδ_pos).le, p.vStarZeroPlus_nonneg hp,
      p.sStarZeroPlus_nonneg hp⟩
  have hX₀_dist : ‖X₀ - p.pestFreeInitial‖ < δ := by
    have hsub : X₀ - p.pestFreeInitial = mkState 0 0 (δ / 2) 0 0 := add_sub_cancel_left _ _
    rw [hsub]
    calc ‖mkState 0 0 (δ / 2) 0 0‖
      _ ≤ |0| + |0| + |δ / 2| + |0| + |0| := norm_mkState_le 0 0 (δ / 2) 0 0
      _ = δ / 2 := by simp [abs_of_pos (half_pos hδ_pos)]
      _ < δ := half_lt_self hδ_pos
  have hz₀ : 0 < infectedPest X₀ := by
    simp only [X₀, infectedPest_add, infectedPest_pestFreeInitial, infectedPest_mkState, zero_add]
    exact half_pos hδ_pos
  obtain ⟨X, hX⟩ := p.exists_isSolutionFrom hp hX₀_nn
  exact not_forall_norm_sub_pestFreeOrbit_lt_of_avg_gt₃ hp h₃_gt hX₀_nn hX hz₀ zero_lt_one
    fun s hs ↦ hδ_spec X₀ X hX hX₀_dist s (zero_lt_one.trans_le hs)

/-- Failure of local asymptotic stability of `pestFreeOrbit` whenever
`m₂ sᵢ / (μ τ₂) < c₂ φ k α - (d + δ)`. -/
theorem not_isLocallyAsymptoticallyStablePestFree_of_avg_gt₃ {p : IPMParams}
    (hp : p.HasStandingAssumptions)
    (h₃_gt : p.m₂ * p.sᵢ / (p.μ * p.τ₂) < p.c₂ * p.φ * p.k * p.α - (p.d + p.δ)) :
    ¬ p.IsLocallyAsymptoticallyStablePestFree := fun h ↦
  p.not_isLocallyStablePestFree_of_avg_gt₃ hp h₃_gt
    (p.isLocallyAsymptoticallyStablePestFree_iff.mp h).1

/-- Failure of global asymptotic stability of `pestFreeOrbit` whenever
`m₂ sᵢ / (μ τ₂) < c₂ φ k α - (d + δ)`. -/
theorem not_isGloballyAsymptoticallyStablePestFree_of_avg_gt₃ {p : IPMParams}
    (hp : p.HasStandingAssumptions)
    (h₃_gt : p.m₂ * p.sᵢ / (p.μ * p.τ₂) < p.c₂ * p.φ * p.k * p.α - (p.d + p.δ)) :
    ¬ p.IsGloballyAsymptoticallyStablePestFree := fun h ↦
  p.not_isLocallyStablePestFree_of_avg_gt₃ hp h₃_gt
    (p.isGloballyAsymptoticallyStablePestFree_iff.mp h).1

/-- Closed-form characterization of `1 < floquetMultiplier₃` under equal impulse periods
`τ₁ = τ₂`. -/
theorem one_lt_floquetMultiplier₃_iff {p : IPMParams} (hp : p.HasStandingAssumptions)
    (hτ : p.τ₁ = p.τ₂) :
    1 < p.floquetMultiplier₃ ↔
      p.m₂ * p.sᵢ / (p.μ * p.τ₂) < p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) := by
  rw [p.floquetMultiplier₃_eq hp hτ, Real.one_lt_exp_iff, ← hτ]
  have hτ₁_pos := hp.τ₁_pos
  rw [← div_div, div_lt_iff₀ hτ₁_pos]
  constructor <;> intro h <;> linarith

/-- Converse Floquet instability for the infected-pest mode: when `τ₁ = τ₂` and
`1 < floquetMultiplier₃`, `pestFreeOrbit` is Lyapunov unstable. -/
theorem not_isLocallyStablePestFree_of_one_lt_floquetMultiplier₃ {p : IPMParams}
    (hp : p.HasStandingAssumptions) (hτ : p.τ₁ = p.τ₂) (h₃ : 1 < p.floquetMultiplier₃) :
    ¬ p.IsLocallyStablePestFree :=
  p.not_isLocallyStablePestFree_of_avg_gt₃ hp ((p.one_lt_floquetMultiplier₃_iff hp hτ).mp h₃)

/-- When `τ₁ = τ₂` and `1 < floquetMultiplier₃`, `pestFreeOrbit` is not locally asymptotically
stable. -/
theorem not_isLocallyAsymptoticallyStablePestFree_of_one_lt_floquetMultiplier₃ {p : IPMParams}
    (hp : p.HasStandingAssumptions) (hτ : p.τ₁ = p.τ₂) (h₃ : 1 < p.floquetMultiplier₃) :
    ¬ p.IsLocallyAsymptoticallyStablePestFree :=
  p.not_isLocallyAsymptoticallyStablePestFree_of_avg_gt₃ hp
    ((p.one_lt_floquetMultiplier₃_iff hp hτ).mp h₃)

/-- When `τ₁ = τ₂` and `1 < floquetMultiplier₃`, `pestFreeOrbit` is not globally asymptotically
stable. -/
theorem not_isGloballyAsymptoticallyStablePestFree_of_one_lt_floquetMultiplier₃ {p : IPMParams}
    (hp : p.HasStandingAssumptions) (hτ : p.τ₁ = p.τ₂) (h₃ : 1 < p.floquetMultiplier₃) :
    ¬ p.IsGloballyAsymptoticallyStablePestFree :=
  p.not_isGloballyAsymptoticallyStablePestFree_of_avg_gt₃ hp
    ((p.one_lt_floquetMultiplier₃_iff hp hτ).mp h₃)

/-- Full five-dimensional converse Floquet theorem under equal impulse periods `τ₁ = τ₂`: if any
characteristic root of `monodromyMatrix.charpoly` has modulus strictly greater than `1`, then
`pestFreeOrbit` is Lyapunov unstable. -/
theorem not_isLocallyStablePestFree_of_exists_isRoot_charpoly_one_lt_abs {p : IPMParams}
    (hp : p.HasStandingAssumptions) (hτ : p.τ₁ = p.τ₂)
    (hroot : ∃ μ : ℝ, p.monodromyMatrix.charpoly.IsRoot μ ∧ 1 < |μ|) :
    ¬ p.IsLocallyStablePestFree := by
  rcases hroot with ⟨μ, hμ_root, hμ_gt⟩
  rcases (p.isRoot_charpoly_monodromyMatrix_iff hp hτ).mp hμ_root with
    rfl | rfl | rfl | rfl | rfl
  · rw [abs_of_pos p.floquetMultiplier₁_pos] at hμ_gt
    exact absurd hμ_gt (p.floquetMultiplier₁_lt_one hp).not_gt
  · rw [abs_of_pos p.floquetMultiplier₂_pos] at hμ_gt
    exact p.not_isLocallyStablePestFree_of_one_lt_floquetMultiplier₂ hp hτ hμ_gt
  · rw [abs_of_pos p.floquetMultiplier₃_pos] at hμ_gt
    exact p.not_isLocallyStablePestFree_of_one_lt_floquetMultiplier₃ hp hτ hμ_gt
  · rw [abs_of_pos p.floquetMultiplier₄_pos] at hμ_gt
    exact absurd hμ_gt (p.floquetMultiplier₄_lt_one hp).not_gt
  · rw [abs_of_pos p.floquetMultiplier₅_pos] at hμ_gt
    exact absurd hμ_gt (p.floquetMultiplier₅_lt_one hp).not_gt

end IPMParams

/-! ## 2. Standing-Assumption Counterexamples on `(0, ∞)^5` to Unrepaired Printed Conditions -/

/-- Strictly positive 18-parameter IPM configuration with equal periods `τ₁ = τ₂ = 1` and
`c₁, c₂, θ < 1` satisfying the literal printed same-period inequalities (with `c₁ α` in place of
`c₁ α k`) while violating Floquet stability (`1 < floquetMultiplier₂`). -/
noncomputable def counterexampleSamePeriodParams : IPMParams where
  r := 1
  k := 6
  α := 1
  φ := 1 / 10
  lmb := 1 / 4
  m₁ := 1 / 4
  m₂ := 1
  c₁ := 1 / 2
  c₂ := 1 / 2
  d := 1
  δ := 1
  θ := 1 / 2
  γ := 1
  μ := 1
  vᵢ := 1 / 4
  sᵢ := 1 / 4
  τ₁ := 1
  τ₂ := 1

theorem counterexampleSamePeriodParams_def :
    counterexampleSamePeriodParams =
      { r := 1, k := 6, α := 1, φ := 1 / 10, lmb := 1 / 4, m₁ := 1 / 4, m₂ := 1,
        c₁ := 1 / 2, c₂ := 1 / 2, d := 1, δ := 1, θ := 1 / 2, γ := 1, μ := 1,
        vᵢ := 1 / 4, sᵢ := 1 / 4, τ₁ := 1, τ₂ := 1 } := rfl

/-- Strictly positive 18-parameter IPM configuration with distinct periods `τ₁ = 3` and `τ₂ = 2`
and `c₁, c₂, θ < 1` satisfying the literal printed different-period inequalities (with `c₁ α` in
place of `c₁ α k`) while violating Lyapunov and asymptotic stability. -/
noncomputable def counterexampleDiffPeriodParams : IPMParams where
  r := 1
  k := 6
  α := 1
  φ := 1 / 10
  lmb := 1 / 4
  m₁ := 1 / 4
  m₂ := 1
  c₁ := 1 / 2
  c₂ := 1 / 2
  d := 1
  δ := 1
  θ := 1 / 2
  γ := 1
  μ := 1
  vᵢ := 1 / 4
  sᵢ := 1 / 4
  τ₁ := 3
  τ₂ := 2

theorem counterexampleDiffPeriodParams_def :
    counterexampleDiffPeriodParams =
      { r := 1, k := 6, α := 1, φ := 1 / 10, lmb := 1 / 4, m₁ := 1 / 4, m₂ := 1,
        c₁ := 1 / 2, c₂ := 1 / 2, d := 1, δ := 1, θ := 1 / 2, γ := 1, μ := 1,
        vᵢ := 1 / 4, sᵢ := 1 / 4, τ₁ := 3, τ₂ := 2 } := rfl

/-- Strictly positive five-compartment initial state `(6, 1, 1, 1, 1) ∈ (0, ∞)^5` used in the
same-period and different-period counterexamples. -/
noncomputable def counterexamplePositiveInit : State := mkState 6 1 1 1 1

theorem counterexamplePositiveInit_def : counterexamplePositiveInit = mkState 6 1 1 1 1 := rfl

@[simp, grind =] theorem crop_counterexamplePositiveInit :
    crop counterexamplePositiveInit = 6 := rfl
@[simp, grind =] theorem susceptiblePest_counterexamplePositiveInit :
    susceptiblePest counterexamplePositiveInit = 1 := rfl
@[simp, grind =] theorem infectedPest_counterexamplePositiveInit :
    infectedPest counterexamplePositiveInit = 1 := rfl
@[simp, grind =] theorem biopesticide_counterexamplePositiveInit :
    biopesticide counterexamplePositiveInit = 1 := rfl
@[simp, grind =] theorem chemPesticide_counterexamplePositiveInit :
    chemPesticide counterexamplePositiveInit = 1 := rfl

/-- Every coordinate of `counterexamplePositiveInit` is strictly positive (`(0, ∞)^5`). -/
theorem counterexamplePositiveInit_pos (i : Fin 5) : 0 < counterexamplePositiveInit i := by
  fin_cases i <;> simp [counterexamplePositiveInit_def]

/-- `counterexamplePositiveInit` belongs to `ODE.nonnegOrthant (Fin 5)`. -/
theorem counterexamplePositiveInit_mem_nonnegOrthant :
    counterexamplePositiveInit ∈ ODE.nonnegOrthant (Fin 5) :=
  ODE.mem_nonnegOrthant_iff.mpr fun i ↦ (counterexamplePositiveInit_pos i).le

/-- All eighteen biological parameters of `counterexampleSamePeriodParams` are strictly positive. -/
theorem counterexampleSamePeriodParams_all_pos :
    let p := counterexampleSamePeriodParams
    0 < p.r ∧ 0 < p.k ∧ 0 < p.α ∧ 0 < p.φ ∧ 0 < p.lmb ∧ 0 < p.m₁ ∧ 0 < p.m₂ ∧
      0 < p.c₁ ∧ 0 < p.c₂ ∧ 0 < p.d ∧ 0 < p.δ ∧ 0 < p.θ ∧ 0 < p.γ ∧ 0 < p.μ ∧
      0 < p.vᵢ ∧ 0 < p.sᵢ ∧ 0 < p.τ₁ ∧ 0 < p.τ₂ := by
  dsimp [counterexampleSamePeriodParams]
  norm_num

/-- All eighteen biological parameters of `counterexampleDiffPeriodParams` are strictly positive. -/
theorem counterexampleDiffPeriodParams_all_pos :
    let p := counterexampleDiffPeriodParams
    0 < p.r ∧ 0 < p.k ∧ 0 < p.α ∧ 0 < p.φ ∧ 0 < p.lmb ∧ 0 < p.m₁ ∧ 0 < p.m₂ ∧
      0 < p.c₁ ∧ 0 < p.c₂ ∧ 0 < p.d ∧ 0 < p.δ ∧ 0 < p.θ ∧ 0 < p.γ ∧ 0 < p.μ ∧
      0 < p.vᵢ ∧ 0 < p.sᵢ ∧ 0 < p.τ₁ ∧ 0 < p.τ₂ := by
  dsimp [counterexampleDiffPeriodParams]
  norm_num

/-- Standing-assumption counterexample in the equal-period regime (`τ₁ = τ₂`):
`counterexampleSamePeriodParams` satisfies `HasStandingAssumptions`, `c₁ < 1`, `c₂ < 1`, `θ < 1`,
and both literal printed same-period inequalities (with `c₁ α` instead of `c₁ α k`) on every
half-open period `(n τ₁, (n + 1) τ₁]`, yet `1 < floquetMultiplier₂`, `pestFreeOrbit` fails local,
local asymptotic, and global asymptotic stability, and the trajectory starting from the strictly
positive state `counterexamplePositiveInit ∈ (0, ∞)^5` does not converge to `pestFreeOrbit`. -/
theorem counterexample_unrepaired_cond1_same_period :
    let p := counterexampleSamePeriodParams
    (p.HasStandingAssumptions ∧ p.c₁ < 1 ∧ p.c₂ < 1 ∧ p.θ < 1) ∧
      p.τ₁ = p.τ₂ ∧
      (∀ n : ℕ, ∀ t ∈ Ioc ((n : ℝ) * p.τ₁) (((n : ℝ) + 1) * p.τ₁),
        p.c₁ * p.α - p.d -
            p.lmb * p.vᵢ * Real.exp (-p.γ * (t - (n : ℝ) * p.τ₁)) /
              (1 - Real.exp (-p.γ * p.τ₁)) -
            p.m₁ * p.sᵢ * Real.exp (-p.μ * (t - (n : ℝ) * p.τ₁)) /
              (1 - Real.exp (-p.μ * p.τ₁)) < 0 ∧
          p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) -
            p.m₂ * p.sᵢ * Real.exp (-p.μ * (t - (n : ℝ) * p.τ₁)) /
              (1 - Real.exp (-p.μ * p.τ₁)) < 0) ∧
      (∀ i : Fin 5, 0 < counterexamplePositiveInit i) ∧
      1 < p.floquetMultiplier₂ ∧
      (¬ p.IsLocallyStablePestFree ∧
        ¬ p.IsLocallyAsymptoticallyStablePestFree ∧
        ¬ p.IsGloballyAsymptoticallyStablePestFree) ∧
      ∃ X : ℝ → State, p.IsSolutionFrom counterexamplePositiveInit X ∧
        ¬ Tendsto (fun t ↦ X t - p.pestFreeOrbit t) atTop (𝓝 0) := by
  intro p
  have hp : p.HasStandingAssumptions := by
    rw [IPMParams.hasStandingAssumptions_iff]
    dsimp [p, counterexampleSamePeriodParams]
    norm_num
  have hsub : p.c₁ < 1 ∧ p.c₂ < 1 ∧ p.θ < 1 := by
    dsimp [p, counterexampleSamePeriodParams]; norm_num
  have hτ : p.τ₁ = p.τ₂ := rfl
  have h₂_gt : p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) <
      p.c₁ * p.α * p.k - p.d := by
    dsimp [p, counterexampleSamePeriodParams]; norm_num
  have hfl₂ : 1 < p.floquetMultiplier₂ :=
    (p.one_lt_floquetMultiplier₂_iff hp hτ).mpr h₂_gt
  refine ⟨⟨hp, hsub.1, hsub.2.1, hsub.2.2⟩, hτ, ?_, counterexamplePositiveInit_pos, hfl₂,
    ⟨p.not_isLocallyStablePestFree_of_one_lt_floquetMultiplier₂ hp hτ hfl₂,
      p.not_isLocallyAsymptoticallyStablePestFree_of_one_lt_floquetMultiplier₂ hp hτ hfl₂,
      p.not_isGloballyAsymptoticallyStablePestFree_of_one_lt_floquetMultiplier₂ hp hτ hfl₂⟩,
    ?_⟩
  · intro n t _
    have hden_γ : 0 < 1 - Real.exp (-p.γ * p.τ₁) := hp.one_sub_exp_neg_γ_τ₁_pos
    have hden_μ : 0 < 1 - Real.exp (-p.μ * p.τ₁) := hτ ▸ hp.one_sub_exp_neg_μ_τ₂_pos
    have hterm1 : 0 ≤ p.lmb * p.vᵢ * Real.exp (-p.γ * (t - (n : ℝ) * p.τ₁)) /
        (1 - Real.exp (-p.γ * p.τ₁)) :=
      div_nonneg (mul_nonneg (mul_nonneg hp.lmb_nonneg hp.vᵢ_nonneg) (Real.exp_pos _).le)
        hden_γ.le
    have hterm2 : 0 ≤ p.m₁ * p.sᵢ * Real.exp (-p.μ * (t - (n : ℝ) * p.τ₁)) /
        (1 - Real.exp (-p.μ * p.τ₁)) :=
      div_nonneg (mul_nonneg (mul_nonneg hp.m₁_nonneg hp.sᵢ_nonneg) (Real.exp_pos _).le)
        hden_μ.le
    have hterm3 : 0 ≤ p.m₂ * p.sᵢ * Real.exp (-p.μ * (t - (n : ℝ) * p.τ₁)) /
        (1 - Real.exp (-p.μ * p.τ₁)) :=
      div_nonneg (mul_nonneg (mul_nonneg hp.m₂_nonneg hp.sᵢ_nonneg) (Real.exp_pos _).le)
        hden_μ.le
    have hbase1 : p.c₁ * p.α - p.d < 0 := by
      dsimp [p, counterexampleSamePeriodParams]; norm_num
    have hbase2 : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < 0 := by
      dsimp [p, counterexampleSamePeriodParams]; norm_num
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨X, hX⟩ := p.exists_isSolutionFrom hp counterexamplePositiveInit_mem_nonnegOrthant
    refine ⟨X, hX, p.not_tendsto_sub_pestFreeOrbit_of_avg_gt₂ hp h₂_gt hX ?_⟩
    simp

/-- Standing-assumption counterexample in the unequal-period regime (`τ₁ ≠ τ₂`):
`counterexampleDiffPeriodParams` satisfies `HasStandingAssumptions`, `c₁ < 1`, `c₂ < 1`, `θ < 1`,
`τ₁ ≠ τ₂`, and all three literal printed different-period inequalities (with `c₁ α` instead of
`c₁ α k`) on every half-open period, yet `pestFreeOrbit` fails local, local asymptotic, and global
asymptotic stability, and the trajectory starting from `counterexamplePositiveInit ∈ (0, ∞)^5` does
not converge to `pestFreeOrbit`. -/
theorem counterexample_unrepaired_cond3_diff_period :
    let p := counterexampleDiffPeriodParams
    (p.HasStandingAssumptions ∧ p.c₁ < 1 ∧ p.c₂ < 1 ∧ p.θ < 1) ∧
      p.τ₁ ≠ p.τ₂ ∧
      ((∀ n : ℕ, ∀ t ∈ Ioc ((n : ℝ) * p.τ₁) (((n : ℝ) + 1) * p.τ₁),
          p.c₁ * p.α - p.d -
            p.lmb * p.vᵢ * Real.exp (-p.γ * (t - (n : ℝ) * p.τ₁)) /
              (1 - Real.exp (-p.γ * p.τ₁)) < 0) ∧
        p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < 0 ∧
        (∀ n : ℕ, ∀ t ∈ Ioc ((n : ℝ) * p.τ₂) (((n : ℝ) + 1) * p.τ₂),
          p.c₁ * p.α - p.d -
            p.m₁ * p.sᵢ * Real.exp (-p.μ * (t - (n : ℝ) * p.τ₂)) /
              (1 - Real.exp (-p.μ * p.τ₂)) < 0)) ∧
      (∀ i : Fin 5, 0 < counterexamplePositiveInit i) ∧
      (¬ p.IsLocallyStablePestFree ∧
        ¬ p.IsLocallyAsymptoticallyStablePestFree ∧
        ¬ p.IsGloballyAsymptoticallyStablePestFree) ∧
      ∃ X : ℝ → State, p.IsSolutionFrom counterexamplePositiveInit X ∧
        ¬ Tendsto (fun t ↦ X t - p.pestFreeOrbit t) atTop (𝓝 0) := by
  intro p
  have hp : p.HasStandingAssumptions := by
    rw [IPMParams.hasStandingAssumptions_iff]
    dsimp [p, counterexampleDiffPeriodParams]
    norm_num
  have hsub : p.c₁ < 1 ∧ p.c₂ < 1 ∧ p.θ < 1 := by
    dsimp [p, counterexampleDiffPeriodParams]; norm_num
  have hτ_ne : p.τ₁ ≠ p.τ₂ := by
    dsimp [p, counterexampleDiffPeriodParams]; norm_num
  have h₂_gt : p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) <
      p.c₁ * p.α * p.k - p.d := by
    dsimp [p, counterexampleDiffPeriodParams]; norm_num
  have hbase1 : p.c₁ * p.α - p.d < 0 := by
    dsimp [p, counterexampleDiffPeriodParams]; norm_num
  have hbase2 : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < 0 := by
    dsimp [p, counterexampleDiffPeriodParams]; norm_num
  refine ⟨⟨hp, hsub.1, hsub.2.1, hsub.2.2⟩, hτ_ne, ⟨?_, hbase2, ?_⟩,
    counterexamplePositiveInit_pos,
    ⟨p.not_isLocallyStablePestFree_of_avg_gt₂ hp h₂_gt,
      p.not_isLocallyAsymptoticallyStablePestFree_of_avg_gt₂ hp h₂_gt,
      p.not_isGloballyAsymptoticallyStablePestFree_of_avg_gt₂ hp h₂_gt⟩,
    ?_⟩
  · intro n t _
    have hterm : 0 ≤ p.lmb * p.vᵢ * Real.exp (-p.γ * (t - (n : ℝ) * p.τ₁)) /
        (1 - Real.exp (-p.γ * p.τ₁)) :=
      div_nonneg (mul_nonneg (mul_nonneg hp.lmb_nonneg hp.vᵢ_nonneg) (Real.exp_pos _).le)
        hp.one_sub_exp_neg_γ_τ₁_pos.le
    linarith
  · intro n t _
    have hterm : 0 ≤ p.m₁ * p.sᵢ * Real.exp (-p.μ * (t - (n : ℝ) * p.τ₂)) /
        (1 - Real.exp (-p.μ * p.τ₂)) :=
      div_nonneg (mul_nonneg (mul_nonneg hp.m₁_nonneg hp.sᵢ_nonneg) (Real.exp_pos _).le)
        hp.one_sub_exp_neg_μ_τ₂_pos.le
    linarith
  · obtain ⟨X, hX⟩ := p.exists_isSolutionFrom hp counterexamplePositiveInit_mem_nonnegOrthant
    refine ⟨X, hX, p.not_tendsto_sub_pestFreeOrbit_of_avg_gt₂ hp h₂_gt hX ?_⟩
    simp

/-! ## 3. Untreated Baseline Instability (`vᵢ = 0`, `sᵢ = 0`) -/

/-- General untreated-baseline instability: whenever no pesticides are applied (`vᵢ = 0` and
`sᵢ = 0`) and crop-supported susceptible pest reproduction exceeds natural mortality
(`d < c₁ α k`), the pest-free equilibrium `(k, 0, 0, 0, 0)` is Lyapunov unstable. -/
theorem IPMParams.not_isLocallyStablePestFree_of_untreated_d_lt {p : IPMParams}
    (hp : p.HasStandingAssumptions) (hv : p.vᵢ = 0) (hs : p.sᵢ = 0)
    (hd : p.d < p.c₁ * p.α * p.k) :
    ¬ p.IsLocallyStablePestFree := by
  refine p.not_isLocallyStablePestFree_of_avg_gt₂ hp ?_
  simp [hv, hs, sub_pos.mpr hd]

/-- Untreated baseline parameter configuration (`vᵢ = 0`, `sᵢ = 0`, `τ₁ = τ₂ = 5`) from the
biopesticide simulation benchmark (`r = 0.1`, `k = 1`, `α = 0.2`, `φ = 0.5`, `λ = 0.35`,
`m₁ = 0.8`, `m₂ = 0.6`, `c₁ = 0.5`, `c₂ = 0.8`, `d = 0.05`, `δ = 0.2`, `θ = 0.5`, `γ = 0.15`,
`μ = 0.1`). -/
noncomputable def fig1UntreatedParams : IPMParams where
  r := 1 / 10
  k := 1
  α := 1 / 5
  φ := 1 / 2
  lmb := 7 / 20
  m₁ := 4 / 5
  m₂ := 3 / 5
  c₁ := 1 / 2
  c₂ := 4 / 5
  d := 1 / 20
  δ := 1 / 5
  θ := 1 / 2
  γ := 3 / 20
  μ := 1 / 10
  vᵢ := 0
  sᵢ := 0
  τ₁ := 5
  τ₂ := 5

theorem fig1UntreatedParams_def :
    fig1UntreatedParams =
      { r := 1 / 10, k := 1, α := 1 / 5, φ := 1 / 2, lmb := 7 / 20, m₁ := 4 / 5, m₂ := 3 / 5,
        c₁ := 1 / 2, c₂ := 4 / 5, d := 1 / 20, δ := 1 / 5, θ := 1 / 2, γ := 3 / 20,
        μ := 1 / 10, vᵢ := 0, sᵢ := 0, τ₁ := 5, τ₂ := 5 } := rfl

@[simp, grind =] theorem vᵢ_fig1UntreatedParams : fig1UntreatedParams.vᵢ = 0 := rfl
@[simp, grind =] theorem sᵢ_fig1UntreatedParams : fig1UntreatedParams.sᵢ = 0 := rfl

/-- Formal instability of the untreated simulation baseline `fig1UntreatedParams`: without
pesticide releases (`vᵢ = 0`, `sᵢ = 0`), the susceptible-pest Floquet multiplier satisfies
`1 < floquetMultiplier₂`, `pestFreeOrbit` fails local, local asymptotic, and global asymptotic
stability, and no solution starting with `0 < susceptiblePest X₀` converges to `pestFreeOrbit`. -/
theorem fig1UntreatedParams_unstable :
    let p := fig1UntreatedParams
    p.HasStandingAssumptions ∧ p.vᵢ = 0 ∧ p.sᵢ = 0 ∧
      1 < p.floquetMultiplier₂ ∧
      ¬ p.IsLocallyStablePestFree ∧
      ¬ p.IsLocallyAsymptoticallyStablePestFree ∧
      ¬ p.IsGloballyAsymptoticallyStablePestFree ∧
      ∀ X₀ : State, ∀ X : ℝ → State, p.IsSolutionFrom X₀ X → 0 < susceptiblePest X₀ →
        ¬ Tendsto (fun t ↦ X t - p.pestFreeOrbit t) atTop (𝓝 0) := by
  intro p
  have hp : p.HasStandingAssumptions := by
    rw [IPMParams.hasStandingAssumptions_iff]
    dsimp [p, fig1UntreatedParams]
    norm_num
  have hτ : p.τ₁ = p.τ₂ := rfl
  have h₂_gt : p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) <
      p.c₁ * p.α * p.k - p.d := by
    dsimp [p, fig1UntreatedParams]; norm_num
  have hfl₂ : 1 < p.floquetMultiplier₂ :=
    (p.one_lt_floquetMultiplier₂_iff hp hτ).mpr h₂_gt
  exact ⟨hp, rfl, rfl, hfl₂,
    p.not_isLocallyStablePestFree_of_one_lt_floquetMultiplier₂ hp hτ hfl₂,
    p.not_isLocallyAsymptoticallyStablePestFree_of_one_lt_floquetMultiplier₂ hp hτ hfl₂,
    p.not_isGloballyAsymptoticallyStablePestFree_of_one_lt_floquetMultiplier₂ hp hτ hfl₂,
    fun _ _ hX hy₀ ↦ p.not_tendsto_sub_pestFreeOrbit_of_avg_gt₂ hp h₂_gt hX hy₀⟩

end Papers.arxiv_2304_13548
