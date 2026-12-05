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

public import Papers.arxiv_2304_13548.Stability

/-!
# Crop-Extinction Boundary Dynamics and Numerical Simulation Parameter Regimes

This module proves under standard Lean axioms the unconditional convergence of every trajectory
with zero initial crop (`crop X₀ = 0`) to `IPMParams.trivialPestFreeOrbit`, and verifies local and
global pest-eradication stability for concrete parameter configurations corresponding to the
equal-interval and double-impulsive regimes of Al Basir, Chowdhury, and Torres
(`arXiv:2304.13548v1`).

In `\label{sec4}`, the caption of `\label{Fig1}` lists `r = 0.1`, `k = 1`, `α = 0.2`,
`β = 0.003`, `m₁ = 0.8`, `m₂ = 0.6`, `c₁ = 0.5`, `c₂ = 0.8`, `γ = 0.15`, `δ = 0.2`, `d = 0.05`,
`κ = 100`, `s = 0.3`, and `λ = 0.35`, leaving `φ`, `θ`, and `μ` implicit while displaying crop
trajectories on `[0, 100]`; in `\label{Fig4}`, lines 738 and 763 specify `τ₁ = 3, τ₂ = 2,
vᵢ = 12, sᵢ = 0.15` (whereas lines 759 and 766 swap `τ₁ = 2, τ₂ = 3` and line 779 prints
`vᵢ = 6`). Below, `fig3SameIntervalParams` (`τ₁ = τ₂ = 5, vᵢ = 6, sᵢ = 0.15`) and
`fig4DoubleImpulseParams` (`τ₁ = 3, τ₂ = 2, vᵢ = 12, sᵢ = 0.15`) share the exact baseline
parameters of `fig1UntreatedParams` (`k = 1`), and `fig4ScaledParams` verifies the `k = 100,
φ = 0.003` carrying-capacity scaling at `τ₁ = 3, τ₂ = 2, vᵢ = 12, sᵢ = 0.15`.

## Main declarations

- `IPMParams.tendsto_sub_trivialPestFreeOrbit_of_crop_eq_zero`: unconditional convergence to
  `trivialPestFreeOrbit` on the `crop X₀ = 0` boundary.
- `Papers.arxiv_2304_13548.fig3SameIntervalParams`,
  `Papers.arxiv_2304_13548.fig3SameIntervalParams_stable`: equal-interval pest-eradication
  regime (`τ₁ = τ₂ = 5`, `vᵢ = 6`, `sᵢ = 0.15`).
- `Papers.arxiv_2304_13548.fig4DoubleImpulseParams`,
  `Papers.arxiv_2304_13548.fig4DoubleImpulseParams_stable`,
  `Papers.arxiv_2304_13548.fig4ScaledParams`,
  `Papers.arxiv_2304_13548.fig4ScaledParams_stable`: distinct-period double-impulsive
  pest-eradication regimes (`τ₁ = 3`, `τ₂ = 2`, `vᵢ = 12`, `sᵢ = 0.15`).

## Source correspondence

- `\label{subsec3.2}` (`x = 0` boundary orbit):
  `IPMParams.tendsto_sub_trivialPestFreeOrbit_of_crop_eq_zero`.
- `\label{sec4}`, `\label{Fig4}`: `fig3SameIntervalParams`,
  `fig3SameIntervalParams_stable`, `fig4DoubleImpulseParams`, `fig4DoubleImpulseParams_stable`,
  `fig4ScaledParams`, `fig4ScaledParams_stable`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2304_13548

namespace IPMParams

/-! ## 1. Unconditional Convergence on the Crop-Extinction Boundary `crop X₀ = 0` -/

/-- When `crop X₀ = 0`, `crop (X t) = 0` identically for all `t > 0`, and every nonnegative
trajectory converges unconditionally to `trivialPestFreeOrbit` under `HasStandingAssumptions`
alone (no pest-suppression thresholds needed because `d > 0`). -/
theorem tendsto_sub_trivialPestFreeOrbit_of_crop_eq_zero {p : IPMParams}
    (hp : p.HasStandingAssumptions) {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    (hx₀ : crop X₀ = 0) {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X) :
    Tendsto (fun t ↦ X t - p.trivialPestFreeOrbit t) atTop (𝓝 0) := by
  have hx_zero : ∀ t > 0, crop (X t) = 0 := fun t ht ↦ hX.crop_eq_zero_of_eq_zero hx₀ ht
  have hx_lim : Tendsto (crop ∘ X) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with t ht using (hx_zero t ht).symm)
  have hy_bound : ∀ t ≥ (1 : ℝ), susceptiblePest (X t) ≤
      susceptiblePest (X 1) * Real.exp (-p.d * (t - 1)) := by
    intro t ht
    rw [hX.susceptiblePest_eq_mul_exp_on_Icc hp zero_lt_one ht]
    have hpt : ∀ s ∈ Icc (1 : ℝ) t,
        p.c₁ * p.α * crop (X s) - p.lmb * biopesticide (X s) - p.d -
          p.m₁ * chemPesticide (X s) ≤ -p.d := by
      intro s hs
      have hs_pos : 0 < s := zero_lt_one.trans_le hs.1
      have hX_mem := mem_nonnegOrthant_iff.mp (hX.mem_nonnegOrthant hp hX₀ hs_pos)
      rw [hx_zero s hs_pos, mul_zero, zero_sub]
      have h1 : 0 ≤ p.lmb * biopesticide (X s) := mul_nonneg hp.lmb_nonneg hX_mem.2.2.2.1
      have h2 : 0 ≤ p.m₁ * chemPesticide (X s) := mul_nonneg hp.m₁_nonneg hX_mem.2.2.2.2
      linarith
    have hint_lhs : IntervalIntegrable (fun s ↦
        p.c₁ * p.α * crop (X s) - p.lmb * biopesticide (X s) - p.d - p.m₁ * chemPesticide (X s))
        volume 1 t := by
      have hc0 : ContinuousOn (fun s ↦ crop (X s)) (Icc 1 t) := fun s hs ↦
        (hX.continuousAt_crop (zero_lt_one.trans_le hs.1)).continuousWithinAt
      have hbio : ContinuousOn (p.bioResidual X) (Icc 1 t) := fun s hs ↦
        (hX.continuousAt_bioResidual hp (zero_lt_one.trans_le hs.1)).continuousWithinAt
      have hchem : ContinuousOn (p.chemResidual X) (Icc 1 t) := fun s hs ↦
        (hX.continuousAt_chemResidual hp (zero_lt_one.trans_le hs.1)).continuousWithinAt
      have hv_int : IntervalIntegrable (fun s ↦ biopesticide (X s)) volume 1 t := by
        have hv_eq : (fun s ↦ biopesticide (X s)) = fun s ↦ p.bioResidual X s + p.vStar s :=
          funext (p.biopesticide_eq_bioResidual_add X)
        rw [hv_eq]
        exact (uIcc_of_le ht ▸ hbio).intervalIntegrable.add (p.intervalIntegrable_vStar hp 1 t)
      have hs_int : IntervalIntegrable (fun s ↦ chemPesticide (X s)) volume 1 t := by
        have hs_eq : (fun s ↦ chemPesticide (X s)) = fun s ↦ p.chemResidual X s + p.sStar s :=
          funext (p.chemPesticide_eq_chemResidual_add X)
        rw [hs_eq]
        exact (uIcc_of_le ht ▸ hchem).intervalIntegrable.add (p.intervalIntegrable_sStar hp 1 t)
      exact ((((uIcc_of_le ht ▸ (continuousOn_const.mul hc0)).intervalIntegrable.sub
        (hv_int.const_mul p.lmb)).sub intervalIntegrable_const)).sub (hs_int.const_mul p.m₁)
    have hint_mono : ∫ s in (1 : ℝ)..t,
        (p.c₁ * p.α * crop (X s) - p.lmb * biopesticide (X s) - p.d -
          p.m₁ * chemPesticide (X s)) ≤ -p.d * (t - 1) := by
      calc ∫ s in (1 : ℝ)..t,
            (p.c₁ * p.α * crop (X s) - p.lmb * biopesticide (X s) - p.d -
              p.m₁ * chemPesticide (X s))
        _ ≤ ∫ _ in (1 : ℝ)..t, (-p.d : ℝ) :=
            intervalIntegral.integral_mono_on ht hint_lhs intervalIntegrable_const hpt
        _ = -p.d * (t - 1) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_mono)
      (hX.susceptiblePest_nonneg hp hX₀ zero_lt_one)
  have hy_lim : Tendsto (susceptiblePest ∘ X) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ susceptiblePest (X 1) * Real.exp (-p.d * (t - 1)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-p.d * (t - 1))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).const_mul_atTop_of_neg
            (neg_neg_of_pos hp.d_pos))
      simpa [mul_zero] using tendsto_const_nhds.mul h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht using
        hX.susceptiblePest_nonneg hp hX₀ (zero_lt_one.trans_le ht)
    · filter_upwards [eventually_ge_atTop 1] with t ht using hy_bound t ht
  obtain ⟨M, _, hM⟩ := p.exists_pos_bound_of_isSolutionFrom hp hX₀ hX
  have hz_src_lim : Tendsto (fun t ↦ p.lmb * susceptiblePest (X t) * biopesticide (X t))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun t ↦ (p.lmb * M) * susceptiblePest (X t)) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul hy_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact mul_nonneg (mul_nonneg hp.lmb_nonneg (hX.susceptiblePest_nonneg hp hX₀ ht))
        (hX.biopesticide_nonneg hp hX₀ ht)
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have h1 : p.lmb * biopesticide (X t) ≤ p.lmb * M :=
        mul_le_mul_of_nonneg_left (hM t ht).2.2.2.1 hp.lmb_nonneg
      have hprod := mul_le_mul_of_nonneg_right h1 (hX.susceptiblePest_nonneg hp hX₀ ht)
      linarith
  have hz_lim : Tendsto (infectedPest ∘ X) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨Tsrc, hTsrc⟩ := Metric.tendsto_atTop.mp hz_src_lim (p.d * (ε / 4))
      (by have := hp.d_pos; positivity)
    let T : ℝ := max 1 Tsrc
    have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
    let f : ℝ → ℝ := fun r ↦ Real.exp (p.d * r) * (infectedPest (X r) - ε / 4)
    have hf_cont : ContinuousOn f (Ici T) := by
      intro s hs
      exact ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousAt.mul
        ((hX.continuousAt_infectedPest (hT_pos.trans_le hs)).sub
          continuousAt_const)).continuousWithinAt
    have hf_anti : AntitoneOn f (Ici T) := by
      refine p.antitoneOn_of_slice_nonpos hp hT_pos.le hf_cont ?_
      intro t ht himp
      have ht_pos : 0 < t := hT_pos.trans ht
      have hz_d := (hasDerivAt_state_iff.mp (hX.hasDerivAt ht_pos himp)).2.2.1
      rw [infectedPest_ipmDrift, hx_zero t ht_pos, mul_zero, zero_mul] at hz_d
      have he_d : HasDerivAt (fun r : ℝ ↦ Real.exp (p.d * r)) (p.d * Real.exp (p.d * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul p.d).exp
      refine ⟨_, he_d.mul (hz_d.sub_const (ε / 4)), ?_⟩
      have hX_mem := mem_nonnegOrthant_iff.mp (hX.mem_nonnegOrthant hp hX₀ ht_pos)
      have h_src : p.lmb * susceptiblePest (X t) * biopesticide (X t) ≤ p.d * (ε / 4) := by
        have hdist := hTsrc t ((le_max_right _ _).trans ht.le)
        rw [Real.dist_eq, sub_zero] at hdist
        exact (le_abs_self _).trans hdist.le
      have h_chem_nn : 0 ≤ p.m₂ * chemPesticide (X t) * infectedPest (X t) :=
        mul_nonneg (mul_nonneg hp.m₂_nonneg hX_mem.2.2.2.2) hX_mem.2.2.1
      have h_δ_nn : 0 ≤ p.δ * infectedPest (X t) := mul_nonneg hp.δ_nonneg hX_mem.2.2.1
      have h_ineq : p.d * (infectedPest (X t) - ε / 4) +
          (0 + p.lmb * susceptiblePest (X t) * biopesticide (X t) -
            (p.d + p.δ) * infectedPest (X t) -
            p.m₂ * chemPesticide (X t) * infectedPest (X t)) ≤ 0 := by linarith
      have hrew : p.d * Real.exp (p.d * t) * (infectedPest (X t) - ε / 4) +
          Real.exp (p.d * t) * (0 + p.lmb * susceptiblePest (X t) * biopesticide (X t) -
            (p.d + p.δ) * infectedPest (X t) - p.m₂ * chemPesticide (X t) * infectedPest (X t)) =
          Real.exp (p.d * t) * (p.d * (infectedPest (X t) - ε / 4) +
            (0 + p.lmb * susceptiblePest (X t) * biopesticide (X t) -
              (p.d + p.δ) * infectedPest (X t) -
              p.m₂ * chemPesticide (X t) * infectedPest (X t))) := by ring
      rw [hrew]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h_ineq
    have hdec : Tendsto (fun t : ℝ ↦ max 0 (infectedPest (X T) - ε / 4) *
        Real.exp (-p.d * (t - T))) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-p.d * (t - T))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop_of_neg
            (neg_neg_of_pos hp.d_pos))
      simpa [mul_zero] using tendsto_const_nhds.mul hexp0
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((tendsto_order.mp hdec).2 (ε / 4) (by positivity))
    refine ⟨max T T₁, fun t ht ↦ ?_⟩
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have htT₁ : T₁ ≤ t := (le_max_right _ _).trans ht
    have hstep := mul_le_mul_of_nonneg_right (hf_anti le_rfl htT htT)
      (Real.exp_pos (-p.d * t)).le
    have hstep' : infectedPest (X t) - ε / 4 ≤
        (infectedPest (X T) - ε / 4) * Real.exp (-p.d * (t - T)) := by
      calc infectedPest (X t) - ε / 4
        _ = (Real.exp (p.d * t) * (infectedPest (X t) - ε / 4)) * Real.exp (-p.d * t) := by
            rw [mul_comm (Real.exp (p.d * t)) _, mul_assoc, ← Real.exp_add,
              show p.d * t + -p.d * t = 0 by ring, Real.exp_zero, mul_one]
        _ ≤ (Real.exp (p.d * T) * (infectedPest (X T) - ε / 4)) * Real.exp (-p.d * t) := hstep
        _ = (infectedPest (X T) - ε / 4) * Real.exp (-p.d * (t - T)) := by
            rw [mul_comm (Real.exp (p.d * T)) _, mul_assoc, ← Real.exp_add]
            congr 2; ring
    have hmax : (infectedPest (X T) - ε / 4) * Real.exp (-p.d * (t - T)) ≤
        max 0 (infectedPest (X T) - ε / 4) * Real.exp (-p.d * (t - T)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    have hz_nn : 0 ≤ infectedPest (X t) :=
      hX.infectedPest_nonneg hp hX₀ (hT_pos.trans_le htT)
    have hsmall := hT₁ t htT₁
    change |(infectedPest ∘ X) t - 0| < ε
    rw [sub_zero, Function.comp_apply, abs_of_nonneg hz_nn]
    linarith
  have hv_lim := hX.tendsto_bioResidual_atTop_of_tendsto_infectedPest_zero hp hz_lim
  have hs_lim := hX.tendsto_chemResidual_atTop hp
  rw [tendsto_state_iff]
  simp only [crop_sub, crop_trivialPestFreeOrbit, sub_zero, crop_zero,
    susceptiblePest_sub, susceptiblePest_trivialPestFreeOrbit, susceptiblePest_zero,
    infectedPest_sub, infectedPest_trivialPestFreeOrbit, infectedPest_zero,
    biopesticide_sub, biopesticide_trivialPestFreeOrbit, biopesticide_zero,
    chemPesticide_sub, chemPesticide_trivialPestFreeOrbit, chemPesticide_zero]
  exact ⟨hx_lim, hy_lim, hz_lim, hv_lim, hs_lim⟩

end IPMParams

/-! ## 2. Verified Pest-Eradication Simulation Parameter Regimes -/

/-- Equal-interval double-impulsive parameter configuration (`τ₁ = τ₂ = 5`, `vᵢ = 6`, `sᵢ = 3 / 20`)
sharing the fourteen biological baseline parameters of `fig1UntreatedParams`. -/
noncomputable def fig3SameIntervalParams : IPMParams where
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
  vᵢ := 6
  sᵢ := 3 / 20
  τ₁ := 5
  τ₂ := 5

theorem fig3SameIntervalParams_def :
    fig3SameIntervalParams =
      { r := 1 / 10, k := 1, α := 1 / 5, φ := 1 / 2, lmb := 7 / 20, m₁ := 4 / 5, m₂ := 3 / 5,
        c₁ := 1 / 2, c₂ := 4 / 5, d := 1 / 20, δ := 1 / 5, θ := 1 / 2, γ := 3 / 20,
        μ := 1 / 10, vᵢ := 6, sᵢ := 3 / 20, τ₁ := 5, τ₂ := 5 } := rfl

/-- Under `fig3SameIntervalParams`, the equal-interval double-impulsive system satisfies standing
assumptions and achieves both local and global asymptotic pest-free stability. -/
theorem fig3SameIntervalParams_stable :
    let p := fig3SameIntervalParams
    p.HasStandingAssumptions ∧ p.τ₁ = p.τ₂ ∧
      p.floquetMultiplier₂ < 1 ∧ p.floquetMultiplier₃ < 1 ∧
      p.IsLocallyAsymptoticallyStablePestFree ∧ p.IsGloballyAsymptoticallyStablePestFree := by
  intro p
  have hp : p.HasStandingAssumptions := by
    rw [IPMParams.hasStandingAssumptions_iff]
    dsimp [p, fig3SameIntervalParams]
    norm_num
  have hτ : p.τ₁ = p.τ₂ := rfl
  have hfl₂ : p.floquetMultiplier₂ < 1 := by
    rw [p.floquetMultiplier₂_lt_one_iff hp hτ]
    dsimp [p, fig3SameIntervalParams]; norm_num
  have hfl₃ : p.floquetMultiplier₃ < 1 := by
    rw [p.floquetMultiplier₃_lt_one_iff hp hτ]
    dsimp [p, fig3SameIntervalParams]; norm_num
  obtain ⟨hloc, hglob⟩ := p.stability_of_floquetMultipliers_lt_one hp hτ hfl₂ hfl₃
  exact ⟨hp, hτ, hfl₂, hfl₃, hloc, hglob⟩

/-- Distinct-period double-impulsive parameter configuration (`τ₁ = 3`, `τ₂ = 2`, `vᵢ = 12`,
`sᵢ = 3 / 20`) sharing the fourteen biological baseline parameters of `fig1UntreatedParams`. -/
noncomputable def fig4DoubleImpulseParams : IPMParams where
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
  vᵢ := 12
  sᵢ := 3 / 20
  τ₁ := 3
  τ₂ := 2

theorem fig4DoubleImpulseParams_def :
    fig4DoubleImpulseParams =
      { r := 1 / 10, k := 1, α := 1 / 5, φ := 1 / 2, lmb := 7 / 20, m₁ := 4 / 5, m₂ := 3 / 5,
        c₁ := 1 / 2, c₂ := 4 / 5, d := 1 / 20, δ := 1 / 5, θ := 1 / 2, γ := 3 / 20,
        μ := 1 / 10, vᵢ := 12, sᵢ := 3 / 20, τ₁ := 3, τ₂ := 2 } := rfl

/-- Under `fig4DoubleImpulseParams`, the distinct-period double-impulsive system satisfies standing
assumptions, `τ₁ ≠ τ₂`, and both local and global asymptotic pest-free stability. -/
theorem fig4DoubleImpulseParams_stable :
    let p := fig4DoubleImpulseParams
    p.HasStandingAssumptions ∧ p.τ₁ ≠ p.τ₂ ∧
      p.IsLocallyAsymptoticallyStablePestFree ∧ p.IsGloballyAsymptoticallyStablePestFree := by
  intro p
  have hp : p.HasStandingAssumptions := by
    rw [IPMParams.hasStandingAssumptions_iff]
    dsimp [p, fig4DoubleImpulseParams]
    norm_num
  have hτ : p.τ₁ ≠ p.τ₂ := by dsimp [p, fig4DoubleImpulseParams]; norm_num
  have h₂ :
      p.c₁ * p.α * p.k - p.d < p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) := by
    dsimp [p, fig4DoubleImpulseParams]; norm_num
  have h₃ : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < p.m₂ * p.sᵢ / (p.μ * p.τ₂) := by
    dsimp [p, fig4DoubleImpulseParams]; norm_num
  exact ⟨hp, hτ, p.isLocallyAsymptoticallyStablePestFree_of_avg hp h₂ h₃,
    p.isGloballyAsymptoticallyStablePestFree_of_avg hp h₂ h₃⟩

/-- Distinct-period double-impulsive parameter configuration with carrying capacity `k = 100` and
infected-pest feeding factor `φ = 3 / 1000` (`τ₁ = 3`, `τ₂ = 2`, `vᵢ = 12`, `sᵢ = 3 / 20`,
`μ = 1 / 20`), where neither biopesticide control alone nor chemical control alone meets the
time-averaged susceptible-pest threshold, yet combined double-impulsive application achieves global
pest eradication. -/
noncomputable def fig4ScaledParams : IPMParams where
  r := 1 / 10
  k := 100
  α := 1 / 5
  φ := 3 / 1000
  lmb := 7 / 20
  m₁ := 4 / 5
  m₂ := 3 / 5
  c₁ := 1 / 2
  c₂ := 4 / 5
  d := 1 / 20
  δ := 1 / 5
  θ := 1 / 2
  γ := 3 / 20
  μ := 1 / 20
  vᵢ := 12
  sᵢ := 3 / 20
  τ₁ := 3
  τ₂ := 2

theorem fig4ScaledParams_def :
    fig4ScaledParams =
      { r := 1 / 10, k := 100, α := 1 / 5, φ := 3 / 1000, lmb := 7 / 20, m₁ := 4 / 5,
        m₂ := 3 / 5, c₁ := 1 / 2, c₂ := 4 / 5, d := 1 / 20, δ := 1 / 5, θ := 1 / 2,
        γ := 3 / 20, μ := 1 / 20, vᵢ := 12, sᵢ := 3 / 20, τ₁ := 3, τ₂ := 2 } := rfl

/-- Under `fig4ScaledParams`, neither biopesticide alone nor chemical pesticide alone meets the
time-averaged susceptible-pest suppression threshold, yet their combined double-impulsive
application achieves both local and global asymptotic pest-free stability. -/
theorem fig4ScaledParams_stable :
    let p := fig4ScaledParams
    p.HasStandingAssumptions ∧ p.τ₁ ≠ p.τ₂ ∧
      p.lmb * p.vᵢ / (p.γ * p.τ₁) < p.c₁ * p.α * p.k - p.d ∧
      p.m₁ * p.sᵢ / (p.μ * p.τ₂) < p.c₁ * p.α * p.k - p.d ∧
      p.IsLocallyAsymptoticallyStablePestFree ∧ p.IsGloballyAsymptoticallyStablePestFree := by
  intro p
  have hp : p.HasStandingAssumptions := by
    rw [IPMParams.hasStandingAssumptions_iff]
    dsimp [p, fig4ScaledParams]
    norm_num
  have hτ : p.τ₁ ≠ p.τ₂ := by dsimp [p, fig4ScaledParams]; norm_num
  have hbio_alone : p.lmb * p.vᵢ / (p.γ * p.τ₁) < p.c₁ * p.α * p.k - p.d := by
    dsimp [p, fig4ScaledParams]; norm_num
  have hchem_alone : p.m₁ * p.sᵢ / (p.μ * p.τ₂) < p.c₁ * p.α * p.k - p.d := by
    dsimp [p, fig4ScaledParams]; norm_num
  have h₂ :
      p.c₁ * p.α * p.k - p.d < p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) := by
    dsimp [p, fig4ScaledParams]; norm_num
  have h₃ : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < p.m₂ * p.sᵢ / (p.μ * p.τ₂) := by
    dsimp [p, fig4ScaledParams]; norm_num
  exact ⟨hp, hτ, hbio_alone, hchem_alone, p.isLocallyAsymptoticallyStablePestFree_of_avg hp h₂ h₃,
    p.isGloballyAsymptoticallyStablePestFree_of_avg hp h₂ h₃⟩

end Papers.arxiv_2304_13548
