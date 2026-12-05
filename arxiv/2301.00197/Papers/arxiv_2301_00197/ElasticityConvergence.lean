module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Bolbot, Dimitrios Mitsotakis,
   Athanasios E. Tzavaras, "Dispersive shocks in diffusive-dispersive approximations of
   elasticity and quantum-hydrodynamics", arXiv:2301.00197, https://arxiv.org/abs/2301.00197.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00197.WeakFrictionEnvelope

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elasticity Traveling-Wave Convergence (`thm:convergence`)

This module completes Section 3.3 (`mod-disp.tex` lines 694–699 and 1180–1205) of
Bolbot–Mitsotakis–Tzavaras (`arXiv:2301.00197`) for the diffusive-dispersive elasticity system
under standard Lean axioms:

* `elasticity_twoShock_midpoint_envelope`, `elasticity_twoShock_midpoint_convergence_of_family`,
  and `elasticity_twoShock_midpoint_convergence`: all-`(ε, δ)` midpoint-normalized traveling
  waves for forward 2-shocks (`s > 0`), uniform two-sided exponential and `L^p_loc` bounds in
  `R_md = min (s (ε / δ)) (1 / (s ε))`, and strong pointwise (`x ≠ s t`) and `L^p_loc`
  convergence to `elShockWave` as `ε, δ → 0` with `δ = o(ε)`, plus `IsWendroffETwoShock`.
* `elasticity_twoShock_firstMax_convergence`: exact weak-friction `firstMax`-normalized version
  for `s ε / √δ < c₀ < c*`, including `oscillatory_tail_travelingWave_twoShock` and
  `δ = o(ε)` strong convergence.
* `elasticity_oneShock_midpoint_convergence`: backward 1-shock (`s < 0`, `uᵣ < uₗ`) counterpart
  via `bistable_rev_midpoint_uniform_envelope`, proving `IsWendroffEOneShock` and `δ = o(ε)`
  strong convergence.
* `sqrtStress_convergence_witness`: concrete benchmark witness `σ(u) = √u`, `uₗ = 4`, `uᵣ = 5`,
  `s = √(√5 - 2)`, `vₗ = 1`, `vᵣ = 1 - s`, `δ(ε) = ε^(3/2)` showing small-`ε` oscillatory tails
  and quantitative/asymptotic convergence for both normalizations as `ε → 0⁺`.

## Source correspondence

* `mod-disp.tex`: Theorem 2 (`\label{thm:convergence}`,
  lines 694–699) and Section 3.3 (`\label{sec:return}`, lines 1180–1205).

## Formalization Notes

* `thm:convergence` (`mod-disp.tex:694–699`) assumes only `(H_L)`, `(H_{sE})`, and `(H_{oE})`,
  whereas the closed-endpoint bounds `\eqref{estim2}`, `\eqref{hypphi2}`, `\eqref{hphi2}`, and line
  1071 require `0 < φ(u_s)` (not implied by `(H_{oE})` alone; refuted in `Errata.lean` via
  `erratum_outer_barrier_endpoint_disproof` on `σ(u) = 4u + u(u-1)(u-2)`). The convergence
  theorems below include `(hpos_s : 0 < twForce ... u_s)` as the sharp endpoint positivity
  hypothesis (automatic under `(H_{gn})` by `shock_hypotheses_of_gn`; see
  `Papers/arxiv_2301_00197/README.md`, `## Formalization Notes` item 3). See
  `ElasticityLinearized.lean` for Section 3.4.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_00197

/-! ### 1. Private Scaling, Rate, and Convergence Helpers -/

section ConvergenceHelpers

private def ShockPtBound (u v : ℝ → ℝ) (uₗ vₗ uᵣ vᵣ s r C kₗ kᵣ R : ℝ) : Prop :=
  ∀ x t : ℝ,
    |u ((x - s * t) / r) - elShockWave uₗ uᵣ s x t| ≤
      (if x < s * t then C * Real.exp (kₗ * R * (x - s * t))
      else C * Real.exp (-kᵣ * R * (x - s * t))) ∧
    |v ((x - s * t) / r) - elShockWave vₗ vᵣ s x t| ≤
      if x < s * t then C * Real.exp (kₗ * R * (x - s * t))
      else C * Real.exp (-kᵣ * R * (x - s * t))

private def ShockLpBound (u v : ℝ → ℝ) (uₗ vₗ uᵣ vᵣ s r C kₗ kᵣ R : ℝ) : Prop :=
  ∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
    ∫ x in a..b, |u ((x - s * t) / r) - elShockWave uₗ uᵣ s x t| ^ p ≤
      C ^ p * (1 / (p * kₗ * R) + 1 / (p * kᵣ * R)) ∧
    ∫ x in a..b, |v ((x - s * t) / r) - elShockWave vₗ vᵣ s x t| ^ p ≤
      C ^ p * (1 / (p * kₗ * R) + 1 / (p * kᵣ * R))

private lemma contDiffOn_twForce {σ : ℝ → ℝ} {U : Set ℝ} {uₗ s : ℝ}
    (hσ : ContDiffOn ℝ 1 σ U) : ContDiffOn ℝ 1 (twForce σ uₗ s) U := by
  rw [twForce_def]
  exact ((hσ.sub contDiffOn_const).sub
    (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))).neg

private lemma bistableCritDamping_twForce {σ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ s : ℝ}
    (hU_open : IsOpen U) (huᵣ : uᵣ ∈ U) (hσ : ContDiffOn ℝ 1 σ U) :
    bistableCritDamping (twForce σ uₗ s) uᵣ = weakFrictionCrit σ uᵣ s := by
  have hdiff : DifferentiableAt ℝ σ uᵣ :=
    (hσ.differentiableOn one_ne_zero uᵣ huᵣ).differentiableAt (hU_open.mem_nhds huᵣ)
  rw [bistableCritDamping_apply, weakFrictionCrit_apply, deriv_twForce hdiff]

private lemma twForce_reflect_eq_of_rh {σ : ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s : ℝ}
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (x : ℝ) :
    twForce σ uᵣ (-s) x = twForce σ uₗ s x := by
  rw [twForce_eq_sub_right_of_rh hrh]; simp [twForce_apply]

private lemma elasticity_moderate_dispersion_rate_ge {α kₗ kᵣ ε δ : ℝ}
    (hα : 0 < α) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ) (hε : 0 < ε) (hδ : 0 < δ) :
    let c := α * ε / Real.sqrt δ
    let r := Real.sqrt δ
    let R_md := min (α * (ε / δ)) (1 / (α * ε))
    0 < R_md ∧
      kᵣ * R_md ≤ (kᵣ * min c (1 / max c 1)) / r ∧
      kₗ * R_md ≤ (kₗ * min 1 (1 / c)) / r := by
  obtain ⟨hR, hkr, hkl⟩ := moderate_dispersion_rate_ge hα one_pos hkₗ hkᵣ hε hδ
  have hR_eq : min (α * (ε / δ)) (1 / (α * ε)) =
      min ((α / 1) * (ε / δ)) ((1 / (α * 1)) * (1 / ε)) := by
    congr 1
    · ring
    · field_simp
  rw [← hR_eq] at hR hkr hkl
  rw [one_mul] at hkr hkl
  exact ⟨hR, hkr, hkl⟩

private lemma shift_uniqueness_of_reference {σ : ℝ → ℝ} {U : Set ℝ}
    {ε δ s uₗ vₗ uᵣ vᵣ : ℝ} {u_e v_e u v : ℝ → ℝ}
    (huniq_e : ∀ u' v' : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u' v' →
      Set.range u' ⊆ U → ∃! τ₀ : ℝ, ∀ τ, u' τ = u_e (τ + τ₀) ∧ v' τ = v_e (τ + τ₀))
    (htw : IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u v) (hu_range : Set.range u ⊆ U) :
    ∀ u' v' : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u' v' →
      Set.range u' ⊆ U → ∃! τ₀ : ℝ, ∀ τ, u' τ = u (τ + τ₀) ∧ v' τ = v (τ + τ₀) := by
  obtain ⟨τ_u, hτu, _⟩ := huniq_e u v htw hu_range
  intro u' v' htw' hu'_range
  obtain ⟨τ_u', hτu', huniq_u'⟩ := huniq_e u' v' htw' hu'_range
  refine ⟨τ_u' - τ_u, fun τ ↦ ?_, fun τ₀' hτ₀' ↦ ?_⟩
  · have h1 := hτu' τ
    have h2 := hτu (τ + (τ_u' - τ_u))
    rw [show τ + (τ_u' - τ_u) + τ_u = τ + τ_u' by ring] at h2
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  · have h3 : τ₀' + τ_u = τ_u' := huniq_u' (τ₀' + τ_u) fun τ ↦ by
      have h1 := hτ₀' τ
      have h2 := hτu (τ + τ₀')
      rw [show τ + τ₀' + τ_u = τ + (τ₀' + τ_u) by ring] at h2
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    linarith

private lemma scaled_pointwise_and_lp_of_envelope {σ : ℝ → ℝ} {u v : ℝ → ℝ}
    {uₗ vₗ uᵣ vᵣ s r C₀ αₗ αᵣ kₗ kᵣ R_md : ℝ}
    (hu_cont : Continuous u) (hv_eq : ∀ τ, v τ = vₗ - s * (u τ - uₗ))
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ) (hR : 0 < R_md)
    (hle_l : kₗ * R_md ≤ αₗ / r) (hle_r : kᵣ * R_md ≤ αᵣ / r)
    (hleft : ∀ τ ≤ 0, |u τ - uₗ| ≤ C₀ * Real.exp (αₗ * τ))
    (hright : ∀ τ ≥ 0, |u τ - uᵣ| ≤ C₀ * Real.exp (-αᵣ * τ)) :
    let C := max C₀ (|s| * C₀)
    (∀ x t : ℝ,
      |u ((x - s * t) / r) - elShockWave uₗ uᵣ s x t| ≤
        if x < s * t then C * Real.exp (kₗ * R_md * (x - s * t))
        else C * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
    (∀ x t : ℝ,
      |v ((x - s * t) / r) - elShockWave vₗ vᵣ s x t| ≤
        if x < s * t then C * Real.exp (kₗ * R_md * (x - s * t))
        else C * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
    (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
      (∫ x in a..b, |u ((x - s * t) / r) - elShockWave uₗ uᵣ s x t| ^ p ≤
        C ^ p * (1 / (p * kₗ * R_md) + 1 / (p * kᵣ * R_md))) ∧
      (∫ x in a..b, |v ((x - s * t) / r) - elShockWave vₗ vᵣ s x t| ^ p ≤
        C ^ p * (1 / (p * kₗ * R_md) + 1 / (p * kᵣ * R_md)))) := by
  intro C
  have hC_nn : 0 ≤ C := le_trans hC₀ (le_max_left _ _)
  have hβₗ : 0 < kₗ * R_md * r := by positivity
  have hβᵣ : 0 < kᵣ * R_md * r := by positivity
  have hβₗ_le : kₗ * R_md * r ≤ αₗ := (le_div_iff₀ hr).mp hle_l
  have hβᵣ_le : kᵣ * R_md * r ≤ αᵣ := (le_div_iff₀ hr).mp hle_r
  have hlu_C : ∀ τ ≤ 0, |u τ - uₗ| ≤ C * Real.exp (kₗ * R_md * r * τ) := fun τ hτ ↦ by
    have h1 : αₗ * τ ≤ kₗ * R_md * r * τ := mul_le_mul_of_nonpos_right hβₗ_le hτ
    calc |u τ - uₗ| ≤ C₀ * Real.exp (αₗ * τ) := hleft τ hτ
      _ ≤ C * Real.exp (kₗ * R_md * r * τ) :=
        mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le hC_nn
  have hru_C : ∀ τ ≥ 0, |u τ - uᵣ| ≤ C * Real.exp (-(kᵣ * R_md * r) * τ) := fun τ hτ ↦ by
    have h1 : -αᵣ * τ ≤ -(kᵣ * R_md * r) * τ := by
      have := mul_le_mul_of_nonneg_right hβᵣ_le hτ
      linarith
    calc |u τ - uᵣ| ≤ C₀ * Real.exp (-αᵣ * τ) := hright τ hτ
      _ ≤ C * Real.exp (-(kᵣ * R_md * r) * τ) :=
        mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le hC_nn
  have hlv_C : ∀ τ ≤ 0, |v τ - vₗ| ≤ C * Real.exp (kₗ * R_md * r * τ) := fun τ hτ ↦ by
    have heq : v τ - vₗ = -s * (u τ - uₗ) := by rw [hv_eq τ]; ring
    have h1 : αₗ * τ ≤ kₗ * R_md * r * τ := mul_le_mul_of_nonpos_right hβₗ_le hτ
    rw [heq, abs_mul, abs_neg]
    calc |s| * |u τ - uₗ| ≤ |s| * (C₀ * Real.exp (αₗ * τ)) :=
          mul_le_mul_of_nonneg_left (hleft τ hτ) (abs_nonneg s)
      _ = (|s| * C₀) * Real.exp (αₗ * τ) := by ring
      _ ≤ C * Real.exp (kₗ * R_md * r * τ) :=
          mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le hC_nn
  have hrv_C : ∀ τ ≥ 0, |v τ - vᵣ| ≤ C * Real.exp (-(kᵣ * R_md * r) * τ) := fun τ hτ ↦ by
    have heq : v τ - vᵣ = -s * (u τ - uᵣ) := by
      rw [hv_eq τ, rh_vel_eq hrh]; ring
    have h1 : -αᵣ * τ ≤ -(kᵣ * R_md * r) * τ := by
      have := mul_le_mul_of_nonneg_right hβᵣ_le hτ
      linarith
    rw [heq, abs_mul, abs_neg]
    calc |s| * |u τ - uᵣ| ≤ |s| * (C₀ * Real.exp (-αᵣ * τ)) :=
          mul_le_mul_of_nonneg_left (hright τ hτ) (abs_nonneg s)
      _ = (|s| * C₀) * Real.exp (-αᵣ * τ) := by ring
      _ ≤ C * Real.exp (-(kᵣ * R_md * r) * τ) :=
          mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le hC_nn
  have hv_cont : Continuous v := by
    rw [show v = fun τ ↦ vₗ - s * (u τ - uₗ) from funext hv_eq]
    exact continuous_const.sub (continuous_const.mul (hu_cont.sub continuous_const))
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, fun {p a b t} hp hab ↦ ?_⟩
  · have hpt := pointwise_rescaled_shock_le (s := s) (x := x) (t := t) hr hlu_C hru_C
    have hl_eq : kₗ * R_md * r * (x - s * t) / r = kₗ * R_md * (x - s * t) := by
      field_simp [hr.ne']
    have hr_eq : -(kᵣ * R_md * r) * (x - s * t) / r = -kᵣ * R_md * (x - s * t) := by
      field_simp [hr.ne']
    rwa [hl_eq, hr_eq] at hpt
  · have hpt := pointwise_rescaled_shock_le (s := s) (x := x) (t := t) hr hlv_C hrv_C
    have hl_eq : kₗ * R_md * r * (x - s * t) / r = kₗ * R_md * (x - s * t) := by
      field_simp [hr.ne']
    have hr_eq : -(kᵣ * R_md * r) * (x - s * t) / r = -kᵣ * R_md * (x - s * t) := by
      field_simp [hr.ne']
    rwa [hl_eq, hr_eq] at hpt
  · have h1 := lp_loc_rescaled_shock_le (s := s) (t := t) hu_cont hr hC_nn hβₗ hβᵣ hp hab
      hlu_C hru_C
    have h2 := lp_loc_rescaled_shock_le (s := s) (t := t) hv_cont hr hC_nn hβₗ hβᵣ hp hab
      hlv_C hrv_C
    have hrate1 : r / (p * (kₗ * R_md * r)) = 1 / (p * kₗ * R_md) := by
      field_simp [hr.ne']
    have hrate2 : r / (p * (kᵣ * R_md * r)) = 1 / (p * kᵣ * R_md) := by
      field_simp [hr.ne']
    rw [hrate1, hrate2] at h1 h2
    exact ⟨h1, h2⟩

private lemma scaled_shock_bounds_of_envelope {σ : ℝ → ℝ} {u v : ℝ → ℝ}
    {uₗ vₗ uᵣ vᵣ s r C₀ αₗ αᵣ kₗ kᵣ R_md : ℝ}
    (hu_cont : Continuous u) (hv_eq : ∀ τ, v τ = vₗ - s * (u τ - uₗ))
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ) (hR : 0 < R_md)
    (hle_l : kₗ * R_md ≤ αₗ / r) (hle_r : kᵣ * R_md ≤ αᵣ / r)
    (hleft : ∀ τ ≤ 0, |u τ - uₗ| ≤ C₀ * Real.exp (αₗ * τ))
    (hright : ∀ τ ≥ 0, |u τ - uᵣ| ≤ C₀ * Real.exp (-αᵣ * τ)) :
    let C := max C₀ (|s| * C₀)
    ShockPtBound u v uₗ vₗ uᵣ vᵣ s r C kₗ kᵣ R_md ∧
      ShockLpBound u v uₗ vₗ uᵣ vᵣ s r C kₗ kᵣ R_md := by
  have hsc := scaled_pointwise_and_lp_of_envelope hu_cont hv_eq hrh hr hC₀ hkₗ hkᵣ hR
    hle_l hle_r hleft hright
  exact ⟨fun x t ↦ ⟨hsc.1 x t, hsc.2.1 x t⟩, fun hp hab ↦ hsc.2.2 hp hab⟩

private lemma tendsto_moderate_dispersion_rate_atTop {ι : Type*} {l : Filter ι}
    {ε δ : ι → ℝ} {α : ℝ} (hα : 0 < α) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hδ_pos : ∀ᶠ i in l, 0 < δ i) (hε_lim : Tendsto ε l (𝓝 0))
    (hδ_o_ε : Tendsto (fun i ↦ δ i / ε i) l (𝓝 0)) :
    Tendsto (fun i ↦ min (α * (ε i / δ i)) (1 / (α * ε i))) l atTop := by
  have h1 : Tendsto (fun i ↦ α * (ε i / δ i)) l atTop := by
    have hquot : Tendsto (fun i ↦ δ i / ε i) l (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hδ_o_ε, (hδ_pos.and hε_pos).mono fun _ h ↦ div_pos h.1 h.2⟩
    have hinv : Tendsto (fun i ↦ ε i / δ i) l atTop :=
      hquot.inv_tendsto_nhdsGT_zero.congr fun i ↦ by simp [inv_div]
    exact hinv.const_mul_atTop hα
  have h2 : Tendsto (fun i ↦ 1 / (α * ε i)) l atTop := by
    have hprod : Tendsto (fun i ↦ α * ε i) l (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using hε_lim.const_mul α, hε_pos.mono fun _ h ↦ mul_pos hα h⟩
    exact hprod.inv_tendsto_nhdsGT_zero.congr fun i ↦ by simp [one_div]
  exact tendsto_atTop.mpr fun b ↦
    ((tendsto_atTop.mp h1 b).and (tendsto_atTop.mp h2 b)).mono fun _ h ↦ le_min h.1 h.2

private lemma R_md_ge_of_lt_eps_delta {α M ε δ : ℝ} (hα : 0 < α) (hM : 0 < M)
    (hε : 0 < ε) (hε_lt : ε < 1 / (α * M)) (hδ : 0 < δ) (hδ_lt : δ < (α / M) * ε) :
    M ≤ min (α * (ε / δ)) (1 / (α * ε)) := by
  refine le_min ?_ ?_
  · rw [← mul_div_assoc, le_div_iff₀ hδ]
    have h1 := mul_lt_mul_of_pos_left hδ_lt hM
    rw [show M * ((α / M) * ε) = α * ε by field_simp [hM.ne']] at h1
    exact h1.le
  · rw [le_div_iff₀ (mul_pos hα hε)]
    have h1 := mul_lt_mul_of_pos_left hε_lt (mul_pos hα hM)
    rw [mul_one_div_cancel (mul_pos hα hM).ne'] at h1
    linarith

private lemma convergence_filter_of_R_md_bounds {ι : Type*} {l : Filter ι}
    {ε δ : ι → ℝ} {u v : ι → ℝ → ℝ} {uₗ vₗ uᵣ vᵣ s α C kₗ kᵣ : ℝ}
    (hα : 0 < α) (hC : 0 < C) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hδ_pos : ∀ᶠ i in l, 0 < δ i)
    (hε_lim : Tendsto ε l (𝓝 0)) (hδ_o_ε : Tendsto (fun i ↦ δ i / ε i) l (𝓝 0))
    (hpt : ∀ᶠ i in l,
      ShockPtBound (u i) (v i) uₗ vₗ uᵣ vᵣ s (Real.sqrt (δ i)) C kₗ kᵣ
        (min (α * (ε i / δ i)) (1 / (α * ε i))))
    (hlp : ∀ᶠ i in l,
      ShockLpBound (u i) (v i) uₗ vₗ uᵣ vᵣ s (Real.sqrt (δ i)) C kₗ kᵣ
        (min (α * (ε i / δ i)) (1 / (α * ε i)))) :
    (∀ x t : ℝ, x ≠ s * t →
      Tendsto (fun i ↦ u i ((x - s * t) / Real.sqrt (δ i))) l (𝓝 (elShockWave uₗ uᵣ s x t)) ∧
      Tendsto (fun i ↦ v i ((x - s * t) / Real.sqrt (δ i))) l (𝓝 (elShockWave vₗ vᵣ s x t))) ∧
    (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
      Tendsto (fun i ↦
        ∫ x in a..b, |u i ((x - s * t) / Real.sqrt (δ i)) - elShockWave uₗ uᵣ s x t| ^ p)
        l (𝓝 0) ∧
      Tendsto (fun i ↦
        ∫ x in a..b, |v i ((x - s * t) / Real.sqrt (δ i)) - elShockWave vₗ vᵣ s x t| ^ p)
        l (𝓝 0)) := by
  have hR_lim := tendsto_moderate_dispersion_rate_atTop hα hε_pos hδ_pos hε_lim hδ_o_ε
  have hR_pos : ∀ᶠ i in l, 0 < min (α * (ε i / δ i)) (1 / (α * ε i)) :=
    (hε_pos.and hδ_pos).mono fun _ ⟨h1, h2⟩ ↦ lt_min (by positivity) (by positivity)
  refine ⟨fun x t hne ↦ ?_, fun {p a b t} hp hab ↦ ?_⟩
  · have hbd : ∀ᶠ i in l,
        ‖u i ((x - s * t) / Real.sqrt (δ i)) - elShockWave uₗ uᵣ s x t‖ ≤
          C * Real.exp (-min kₗ kᵣ * min (α * (ε i / δ i)) (1 / (α * ε i)) * |x - s * t|) ∧
        ‖v i ((x - s * t) / Real.sqrt (δ i)) - elShockWave vₗ vᵣ s x t‖ ≤
          C * Real.exp (-min kₗ kᵣ * min (α * (ε i / δ i)) (1 / (α * ε i)) * |x - s * t|) :=
      (hpt.and hR_pos).mono fun i ⟨hpt_i, hRi⟩ ↦ by
        have hi := hpt_i x t
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp only [hlt, ↓reduceIte] at hi
          have hexp : kₗ * min (α * (ε i / δ i)) (1 / (α * ε i)) * (x - s * t) ≤
              -min kₗ kᵣ * min (α * (ε i / δ i)) (1 / (α * ε i)) * |x - s * t| := by
            rw [abs_of_neg (sub_neg.mpr hlt)]
            have hm := mul_le_mul_of_nonpos_right
              (mul_le_mul_of_nonneg_right (min_le_left kₗ kᵣ) hRi.le) (sub_neg.mpr hlt).le
            linarith
          have hub := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC.le
          exact ⟨by simpa [Real.norm_eq_abs] using hi.1.trans hub,
            by simpa [Real.norm_eq_abs] using hi.2.trans hub⟩
        · simp only [not_lt.mpr hgt.le, ↓reduceIte] at hi
          have hexp : -kᵣ * min (α * (ε i / δ i)) (1 / (α * ε i)) * (x - s * t) ≤
              -min kₗ kᵣ * min (α * (ε i / δ i)) (1 / (α * ε i)) * |x - s * t| := by
            rw [abs_of_pos (sub_pos.mpr hgt)]
            have hm := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_right kₗ kᵣ) hRi.le) (sub_pos.mpr hgt).le
            linarith
          have hub := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC.le
          exact ⟨by simpa [Real.norm_eq_abs] using hi.1.trans hub,
            by simpa [Real.norm_eq_abs] using hi.2.trans hub⟩
    have hexp_lim : Tendsto (fun i ↦
        C * Real.exp (-min kₗ kᵣ * min (α * (ε i / δ i)) (1 / (α * ε i)) * |x - s * t|))
        l (𝓝 0) := by
      have hrate : 0 < min kₗ kᵣ * |x - s * t| :=
        mul_pos (lt_min hkₗ hkᵣ) (abs_pos.mpr (sub_ne_zero.mpr hne))
      have harg : Tendsto (fun i ↦
          -min kₗ kᵣ * min (α * (ε i / δ i)) (1 / (α * ε i)) * |x - s * t|) l atBot :=
        (tendsto_neg_atTop_atBot.comp (hR_lim.const_mul_atTop hrate)).congr
          fun _ ↦ by simp only [Function.comp_def]; ring
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul C
    exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hbd.mono fun _ h ↦ h.1) hexp_lim),
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hbd.mono fun _ h ↦ h.2) hexp_lim)⟩
  · have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hrhs_lim : Tendsto (fun i ↦
        C ^ p * (1 / (p * kₗ * min (α * (ε i / δ i)) (1 / (α * ε i))) +
          1 / (p * kᵣ * min (α * (ε i / δ i)) (1 / (α * ε i))))) l (𝓝 0) := by
      have hl1 : Tendsto (fun i ↦
          1 / (p * kₗ * min (α * (ε i / δ i)) (1 / (α * ε i)))) l (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (hR_lim.const_mul_atTop (mul_pos hp_pos hkₗ))).congr
          fun _ ↦ by simp only [Function.comp_def, one_div]
      have hl2 : Tendsto (fun i ↦
          1 / (p * kᵣ * min (α * (ε i / δ i)) (1 / (α * ε i)))) l (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (hR_lim.const_mul_atTop (mul_pos hp_pos hkᵣ))).congr
          fun _ ↦ by simp only [Function.comp_def, one_div]
      simpa using (hl1.add hl2).const_mul (C ^ p)
    have hnn1 : ∀ᶠ i in l,
        0 ≤ ∫ x in a..b, |u i ((x - s * t) / Real.sqrt (δ i)) - elShockWave uₗ uᵣ s x t| ^ p :=
      Eventually.of_forall fun i ↦
        intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hnn2 : ∀ᶠ i in l,
        0 ≤ ∫ x in a..b, |v i ((x - s * t) / Real.sqrt (δ i)) - elShockWave vₗ vᵣ s x t| ^ p :=
      Eventually.of_forall fun i ↦
        intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    exact ⟨squeeze_zero' hnn1 (hlp.mono fun i hi ↦ (hi hp hab).1) hrhs_lim,
      squeeze_zero' hnn2 (hlp.mono fun i hi ↦ (hi hp hab).2) hrhs_lim⟩

private lemma convergence_eps_theta_of_bounds {u v : ℝ → ℝ → ℝ → ℝ}
    {uₗ vₗ uᵣ vᵣ s α C kₗ kᵣ : ℝ} (P_extra : ℝ → ℝ → Prop)
    (hα : 0 < α) (hC : 0 < C) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    (hpt : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → P_extra ε δ →
      ShockPtBound (u ε δ) (v ε δ) uₗ vₗ uᵣ vᵣ s (Real.sqrt δ) C kₗ kᵣ
        (min (α * (ε / δ)) (1 / (α * ε))))
    (hlp : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → P_extra ε δ →
      ShockLpBound (u ε δ) (v ε δ) uₗ vₗ uᵣ vᵣ s (Real.sqrt δ) C kₗ kᵣ
        (min (α * (ε / δ)) (1 / (α * ε)))) :
    (∀ {ρ η : ℝ}, 0 < ρ → 0 < η → ∃ ε₀ > 0, ∃ θ₀ > 0,
      ∀ {ε δ : ℝ}, 0 < ε → ε < ε₀ → 0 < δ → δ < θ₀ * ε → P_extra ε δ →
        ∀ {x t : ℝ}, ρ ≤ |x - s * t| →
          |u ε δ ((x - s * t) / Real.sqrt δ) - elShockWave uₗ uᵣ s x t| < η ∧
          |v ε δ ((x - s * t) / Real.sqrt δ) - elShockWave vₗ vᵣ s x t| < η) ∧
    (∀ {p η : ℝ}, 1 ≤ p → 0 < η → ∃ ε₀ > 0, ∃ θ₀ > 0,
      ∀ {ε δ : ℝ}, 0 < ε → ε < ε₀ → 0 < δ → δ < θ₀ * ε → P_extra ε δ →
        ∀ {a b t : ℝ}, a ≤ b →
          ∫ x in a..b, |u ε δ ((x - s * t) / Real.sqrt δ) - elShockWave uₗ uᵣ s x t| ^ p < η ∧
          ∫ x in a..b, |v ε δ ((x - s * t) / Real.sqrt δ) - elShockWave vₗ vᵣ s x t| ^ p < η) := by
  refine ⟨fun {ρ η} hρ hη ↦ ?_, fun {p η} hp hη ↦ ?_⟩
  · have hlim : Tendsto (fun M : ℝ ↦ C * Real.exp (-min kₗ kᵣ * M * ρ)) atTop (𝓝 0) := by
      have harg : Tendsto (fun M : ℝ ↦ -min kₗ kᵣ * M * ρ) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop (mul_pos (lt_min hkₗ hkᵣ) hρ))).congr
          fun _ ↦ by simp only [Function.comp_def, id_eq]; ring
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul C
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hη))
    let M : ℝ := max M₀ 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hCM : C * Real.exp (-min kₗ kᵣ * M * ρ) < η := hM₀ M (le_max_left _ _)
    refine ⟨1 / (α * M), by positivity, α / M, by positivity,
      fun {ε δ} hε hε_lt hδ hδ_lt hP {x t} hx ↦ ?_⟩
    have hRM := R_md_ge_of_lt_eps_delta hα hM hε hε_lt hδ hδ_lt
    have hi := hpt hε hδ hP x t
    have hbd : (if x < s * t then C * Real.exp (kₗ * min (α * (ε / δ)) (1 / (α * ε)) * (x - s * t))
        else C * Real.exp (-kᵣ * min (α * (ε / δ)) (1 / (α * ε)) * (x - s * t))) ≤
        C * Real.exp (-min kₗ kᵣ * M * ρ) := by
      have hR_nn : 0 ≤ min (α * (ε / δ)) (1 / (α * ε)) := (hM.trans_le hRM).le
      split_ifs with hlt
      · have hx_le : x - s * t ≤ -ρ := by rw [abs_of_neg (sub_neg.mpr hlt)] at hx; linarith
        have hexp : kₗ * min (α * (ε / δ)) (1 / (α * ε)) * (x - s * t) ≤ -min kₗ kᵣ * M * ρ := by
          have h1 : kₗ * min (α * (ε / δ)) (1 / (α * ε)) * (x - s * t) ≤
              min kₗ kᵣ * M * (x - s * t) :=
            mul_le_mul_of_nonpos_right
              (mul_le_mul (min_le_left _ _) hRM hM.le hkₗ.le) (sub_neg.mpr hlt).le
          have h2 : min kₗ kᵣ * M * (x - s * t) ≤ min kₗ kᵣ * M * (-ρ) :=
            mul_le_mul_of_nonneg_left hx_le (mul_nonneg (lt_min hkₗ hkᵣ).le hM.le)
          linarith
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC.le
      · have hx_ge : ρ ≤ x - s * t := by
          rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))] at hx; exact hx
        have hexp : -kᵣ * min (α * (ε / δ)) (1 / (α * ε)) * (x - s * t) ≤ -min kₗ kᵣ * M * ρ := by
          have h1 : min kₗ kᵣ * M * ρ ≤ kᵣ * min (α * (ε / δ)) (1 / (α * ε)) * (x - s * t) :=
            mul_le_mul (mul_le_mul (min_le_right _ _) hRM hM.le hkᵣ.le) hx_ge hρ.le
              (mul_nonneg hkᵣ.le hR_nn)
          linarith
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC.le
    exact ⟨lt_of_le_of_lt (hi.1.trans hbd) hCM, lt_of_le_of_lt (hi.2.trans hbd) hCM⟩
  · have hp_pos : 0 < p := zero_lt_one.trans_le hp
    let M : ℝ := (C ^ p * (1 / (p * kₗ) + 1 / (p * kᵣ)) + 1) / η
    have hM : 0 < M := by positivity
    refine ⟨1 / (α * M), by positivity, α / M, by positivity,
      fun {ε δ} hε hε_lt hδ hδ_lt hP {a b t} hab ↦ ?_⟩
    have hRM := R_md_ge_of_lt_eps_delta hα hM hε hε_lt hδ hδ_lt
    have hi := hlp hε hδ hP (t := t) hp hab
    have hbd : C ^ p * (1 / (p * kₗ * min (α * (ε / δ)) (1 / (α * ε))) +
        1 / (p * kᵣ * min (α * (ε / δ)) (1 / (α * ε)))) < η := by
      have h1 : 1 / (p * kₗ * min (α * (ε / δ)) (1 / (α * ε))) ≤ 1 / (p * kₗ * M) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hRM (by positivity))
      have h2 : 1 / (p * kᵣ * min (α * (ε / δ)) (1 / (α * ε))) ≤ 1 / (p * kᵣ * M) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hRM (by positivity))
      have h3 : C ^ p * (1 / (p * kₗ * M) + 1 / (p * kᵣ * M)) =
          (C ^ p * (1 / (p * kₗ) + 1 / (p * kᵣ))) / M := by ring
      have h4 : (C ^ p * (1 / (p * kₗ) + 1 / (p * kᵣ))) / M < η := by
        rw [div_lt_iff₀ hM]
        have hM_mul : M * η = C ^ p * (1 / (p * kₗ) + 1 / (p * kᵣ)) + 1 := by
          dsimp [M]; field_simp [hη.ne']
        linarith
      exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.rpow_nonneg hC.le p)).trans_lt
        (h3 ▸ h4)
    exact ⟨lt_of_le_of_lt hi.1 hbd, lt_of_le_of_lt hi.2 hbd⟩

private lemma travelingWave_of_ode_and_Ioo {σ : ℝ → ℝ} {U : Set ℝ}
    {ε δ s uₗ vₗ uᵣ vᵣ a u_s : ℝ} {u : ℝ → ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hU_open : IsOpen U) (hU_sub : Icc a u_s ⊆ U)
    (hσ : ContDiffOn ℝ 1 σ U) (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s)
    (hu_ode : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) (s * ε / Real.sqrt δ) u)
    (hu_Ioo : ∀ τ, u τ ∈ Ioo a u_s)
    (hu_bot : Tendsto u atBot (𝓝 uₗ)) (hu_top : Tendsto u atTop (𝓝 uᵣ))
    (hdu_bot : Tendsto (deriv u) atBot (𝓝 0)) (hdu_top : Tendsto (deriv u) atTop (𝓝 0))
    (hddu_bot : Tendsto (deriv (deriv u)) atBot (𝓝 0))
    (hddu_top : Tendsto (deriv (deriv u)) atTop (𝓝 0)) :
    IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u (fun τ ↦ vₗ - s * (u τ - uₗ)) ∧
      Set.range u ⊆ U := by
  have hrange : Set.range u ⊆ U := by
    rintro _ ⟨τ, rfl⟩; exact hU_sub (Ioo_subset_Icc_self (hu_Ioo τ))
  exact ⟨isElasticityTravelingWave_of_ode hε hδ hu_ode hu_bot hu_top hdu_bot hdu_top hddu_bot
    hddu_top (fun _ ↦ rfl) hrh hU_open hrange hσ, hrange⟩

end ConvergenceHelpers

/-! ### 2. Elasticity Traveling-Wave Convergence (Section 3.3, `thm:convergence`) -/

section ElasticityShockConvergence

/-- **All-`(ε, δ)` midpoint-normalized uniform envelope for forward 2-shocks (`s > 0`)**.
Establishes `IsWendroffETwoShock`, existence and shift uniqueness of midpoint-normalized
traveling waves `(u, v)` for all `ε, δ > 0`, and uniform pointwise and `L^p_loc` error bounds
against `elShockWave` in terms of `R_md = min (s (ε / δ)) (1 / (s ε))` (including the sharp
endpoint positivity hypothesis `hpos_s : 0 < twForce σ uₗ s u_s`; see
`erratum_outer_barrier_endpoint_disproof` in `Errata.lean`). -/
theorem elasticity_twoShock_midpoint_envelope {σ : ℝ → ℝ} {U : Set ℝ}
    {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Icc uₗ u_s ⊆ U)
    (hσ : ContDiffOn ℝ 1 σ U) (hlu : uₗ < uᵣ)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hL : HasLaxTwoShockCond σ uₗ uᵣ s)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hpos_s : 0 < twForce σ uₗ s u_s) :
    IsWendroffETwoShock σ uₗ uᵣ s ∧
    ∃ C kₗ kᵣ : ℝ, 0 < C ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
        ∃ u v : ℝ → ℝ,
          IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u v ∧
          (∀ τ, u τ ∈ Ioo uₗ u_s) ∧
          (∀ τ, v τ = vₗ - s * (u τ - uₗ)) ∧
          u 0 = (uₗ + uᵣ) / 2 ∧ (∀ τ ≤ 0, u τ ≤ (uₗ + uᵣ) / 2) ∧ (∀ τ ≤ 0, 0 < deriv u τ) ∧
          (∀ u' v' : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u' v' →
            Set.range u' ⊆ U →
            ∃! τ₀ : ℝ, ∀ τ, u' τ = u (τ + τ₀) ∧ v' τ = v (τ + τ₀)) ∧
          (let r := Real.sqrt δ
           let R_md := min (s * (ε / δ)) (1 / (s * ε))
           0 < R_md ∧
           (∀ x t : ℝ,
             |u ((x - s * t) / r) - elShockWave uₗ uᵣ s x t| ≤
               if x < s * t then C * Real.exp (kₗ * R_md * (x - s * t))
               else C * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
           (∀ x t : ℝ,
             |v ((x - s * t) / r) - elShockWave vₗ vᵣ s x t| ≤
               if x < s * t then C * Real.exp (kₗ * R_md * (x - s * t))
               else C * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
           (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
             (∫ x in a..b, |u ((x - s * t) / r) - elShockWave uₗ uᵣ s x t| ^ p ≤
               C ^ p * (1 / (p * kₗ * R_md) + 1 / (p * kᵣ * R_md))) ∧
             (∫ x in a..b, |v ((x - s * t) / r) - elShockWave vₗ vᵣ s x t| ^ p ≤
               C ^ p * (1 / (p * kₗ * R_md) + 1 / (p * kᵣ * R_md))))) := by
  have hwE : IsWendroffETwoShock σ uₗ uᵣ s := hsE.wendroffE hL.1 hlu hrh
  have hφ : ContDiffOn ℝ 1 (twForce σ uₗ s) U := contDiffOn_twForce hσ
  have hbf := hasBistableForceHyp_twForce hlu hrh hL hsE hoE hpos_s
  obtain ⟨C₀, kₗ, kᵣ, hC₀, hkₗ, hkᵣ, henv⟩ :=
    bistable_midpoint_uniform_envelope hU_open hU_sub hφ hbf
  let C : ℝ := max C₀ (|s| * C₀)
  have hC : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨hwE, C, kₗ, kᵣ, hC, hkₗ, hkᵣ, fun {ε δ} hε hδ ↦ ?_⟩
  let r : ℝ := Real.sqrt δ
  have hr : 0 < r := Real.sqrt_pos.mpr hδ
  let c : ℝ := s * ε / r
  have hc : 0 < c := div_pos (mul_pos hL.1 hε) hr
  obtain ⟨u, ⟨hu_ode, hu_Ioo, hu_bot, hu_top, hu0, hu_le, hdu_pos⟩, _⟩ :=
    exists_unique_midpoint_bistable_heteroclinic hU_open hU_sub hφ hbf hc
  obtain ⟨_, _, hdu_bot, hdu_top, hddu_bot, hddu_top, _, _⟩ :=
    bistable_heteroclinic_confinement_and_limits hU_open hU_sub hφ hbf hc hu_ode
      (fun τ ↦ Ioo_subset_Icc_self (hu_Ioo τ)) hu_bot hu_top
  let v : ℝ → ℝ := fun τ ↦ vₗ - s * (u τ - uₗ)
  obtain ⟨htw, hrange⟩ := travelingWave_of_ode_and_Ioo hε hδ hU_open hU_sub hσ hrh
    hu_ode hu_Ioo hu_bot hu_top hdu_bot hdu_top hddu_bot hddu_top
  obtain ⟨_, _, _, _, _, huniq_e⟩ := exists_unique_travelingWave_twoShock_of_mem
    hU_open hU_conv hU_sub hσ hε hδ hlu hrh hL hsE hoE
  have huniq := shift_uniqueness_of_reference huniq_e htw hrange
  obtain ⟨hl_bd, hr_bd⟩ := henv hc hu_ode hu_Ioo hu_bot hu_top hu0 hu_le hdu_pos
  obtain ⟨hR_pos, hkr_le, hkl_le⟩ :=
    elasticity_moderate_dispersion_rate_ge hL.1 hkₗ hkᵣ hε hδ
  have hscaled := scaled_pointwise_and_lp_of_envelope hu_ode.continuous (fun _ ↦ rfl) hrh hr hC₀.le
    hkₗ hkᵣ hR_pos hkl_le hkr_le (fun τ hτ ↦ (hl_bd τ hτ).2)
    (fun τ hτ ↦ by simpa only [neg_mul] using hr_bd τ hτ)
  exact ⟨u, v, htw, hu_Ioo, fun _ ↦ rfl, hu0, hu_le, hdu_pos, huniq, hR_pos, hscaled⟩

/-- **Universal family convergence for midpoint-normalized 2-shocks** (`δ = o(ε)`): any family of
midpoint-normalized traveling waves `(u i, v i)` staying in `U` converges pointwise (`x ≠ s t`) and
in `L^p_loc` on `[a, b]` to `elShockWave` (under the sharp endpoint positivity hypothesis
`hpos_s : 0 < twForce σ uₗ s u_s`; see `erratum_outer_barrier_endpoint_disproof`). -/
theorem elasticity_twoShock_midpoint_convergence_of_family {σ : ℝ → ℝ} {U : Set ℝ}
    {uₗ vₗ uᵣ vᵣ u_s s : ℝ} {ι : Type*} {l : Filter ι} {ε δ : ι → ℝ} {u v : ι → ℝ → ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Icc uₗ u_s ⊆ U)
    (hσ : ContDiffOn ℝ 1 σ U) (hlu : uₗ < uᵣ)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hL : HasLaxTwoShockCond σ uₗ uᵣ s)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hpos_s : 0 < twForce σ uₗ s u_s)
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hδ_pos : ∀ᶠ i in l, 0 < δ i)
    (hε_lim : Tendsto ε l (𝓝 0)) (hδ_o_ε : Tendsto (fun i ↦ δ i / ε i) l (𝓝 0))
    (htw : ∀ᶠ i in l, IsElasticityTravelingWave σ (ε i) (δ i) s uₗ vₗ uᵣ vᵣ (u i) (v i))
    (hrange : ∀ᶠ i in l, Set.range (u i) ⊆ U)
    (hmid0 : ∀ᶠ i in l, u i 0 = (uₗ + uᵣ) / 2)
    (hmid_le : ∀ᶠ i in l, ∀ τ ≤ 0, u i τ ≤ (uₗ + uᵣ) / 2)
    (hmid_d : ∀ᶠ i in l, ∀ τ ≤ 0, 0 < deriv (u i) τ) :
    (∀ x t : ℝ, x ≠ s * t →
      Tendsto (fun i ↦ u i ((x - s * t) / Real.sqrt (δ i))) l (𝓝 (elShockWave uₗ uᵣ s x t)) ∧
      Tendsto (fun i ↦ v i ((x - s * t) / Real.sqrt (δ i))) l (𝓝 (elShockWave vₗ vᵣ s x t))) ∧
    (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
      Tendsto (fun i ↦
        ∫ x in a..b, |u i ((x - s * t) / Real.sqrt (δ i)) - elShockWave uₗ uᵣ s x t| ^ p)
        l (𝓝 0) ∧
      Tendsto (fun i ↦
        ∫ x in a..b, |v i ((x - s * t) / Real.sqrt (δ i)) - elShockWave vₗ vᵣ s x t| ^ p)
        l (𝓝 0)) := by
  have hφ : ContDiffOn ℝ 1 (twForce σ uₗ s) U := contDiffOn_twForce hσ
  have hbf := hasBistableForceHyp_twForce hlu hrh hL hsE hoE hpos_s
  obtain ⟨C₀, kₗ, kᵣ, hC₀, hkₗ, hkᵣ, henv⟩ :=
    bistable_midpoint_uniform_envelope hU_open hU_sub hφ hbf
  let C : ℝ := max C₀ (|s| * C₀)
  have hC : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hσₗ : ContinuousAt σ uₗ := (hσ.continuousOn.continuousAt
    (hU_open.mem_nhds (hU_sub (left_mem_Icc.mpr (hlu.trans hoE.1).le))))
  have hσᵣ : ContinuousAt σ uᵣ := (hσ.continuousOn.continuousAt
    (hU_open.mem_nhds (hU_sub ⟨hlu.le, hoE.1.le⟩)))
  have hbounds : ∀ᶠ i in l,
      ShockPtBound (u i) (v i) uₗ vₗ uᵣ vᵣ s (Real.sqrt (δ i)) C kₗ kᵣ
        (min (s * (ε i / δ i)) (1 / (s * ε i))) ∧
      ShockLpBound (u i) (v i) uₗ vₗ uᵣ vᵣ s (Real.sqrt (δ i)) C kₗ kᵣ
        (min (s * (ε i / δ i)) (1 / (s * ε i))) := by
    filter_upwards [hε_pos, hδ_pos, htw, hrange, hmid0, hmid_le, hmid_d] with
      i hεi hδi htwi hri hm0 hmle hmd
    have hri_pos : 0 < Real.sqrt (δ i) := Real.sqrt_pos.mpr hδi
    have hc : 0 < s * ε i / Real.sqrt (δ i) := div_pos (mul_pos hL.1 hεi) hri_pos
    obtain ⟨hv_eq, _, hu_ode⟩ := ode_of_isElasticityTravelingWave htwi hσₗ hσᵣ
    rcases htwi with ⟨_, _, _, hu_bot, hu_top, _⟩
    obtain ⟨hu_Ioo, _⟩ := range_mem_Ioo_of_isDampedSecondOrderSolution hU_open hU_conv hU_sub hσ
      hlu hrh hoE hc hu_ode (fun τ ↦ hri ⟨τ, rfl⟩) hu_bot hu_top
    obtain ⟨hl_bd, hr_bd⟩ := henv hc hu_ode hu_Ioo hu_bot hu_top hm0 hmle hmd
    obtain ⟨hR_pos, hkr_le, hkl_le⟩ :=
      elasticity_moderate_dispersion_rate_ge hL.1 hkₗ hkᵣ hεi hδi
    exact scaled_shock_bounds_of_envelope hu_ode.continuous hv_eq hrh hri_pos hC₀.le hkₗ hkᵣ
      hR_pos hkl_le hkr_le (fun τ hτ ↦ (hl_bd τ hτ).2)
      (fun τ hτ ↦ by simpa only [neg_mul] using hr_bd τ hτ)
  exact convergence_filter_of_R_md_bounds hL.1 hC hkₗ hkᵣ hε_pos hδ_pos hε_lim hδ_o_ε
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- **Theorem 2 (`thm:convergence`, midpoint-normalized forward 2-shock case)**.
Constructs the canonical midpoint-normalized traveling wave family `(u ε δ, v ε δ)` for `ε, δ > 0`
and establishes strong convergence to `elShockWave` as `ε, δ → 0` with `δ = o(ε)`, both in filter
`Tendsto` form (pointwise for `x ≠ s t` and in `L^p_loc` on `[a, b]`) and in quantitative
`(ε₀, θ₀)` form (uniform on `|x - s t| ≥ ρ` and in `L^p_loc` on `[a, b]`), under the sharp
endpoint positivity hypothesis `hpos_s : 0 < twForce σ uₗ s u_s`
(`erratum_outer_barrier_endpoint_disproof`). -/
theorem elasticity_twoShock_midpoint_convergence {σ : ℝ → ℝ} {U : Set ℝ}
    {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Icc uₗ u_s ⊆ U)
    (hσ : ContDiffOn ℝ 1 σ U) (hlu : uₗ < uᵣ)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hL : HasLaxTwoShockCond σ uₗ uᵣ s)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hpos_s : 0 < twForce σ uₗ s u_s) :
    IsWendroffETwoShock σ uₗ uᵣ s ∧
    ∃ u v : ℝ → ℝ → ℝ → ℝ,
      (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
        IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ (u ε δ) (v ε δ) ∧
        (∀ τ, u ε δ τ ∈ Ioo uₗ u_s) ∧ (∀ τ, v ε δ τ = vₗ - s * (u ε δ τ - uₗ)) ∧
        u ε δ 0 = (uₗ + uᵣ) / 2 ∧ (∀ τ ≤ 0, u ε δ τ ≤ (uₗ + uᵣ) / 2) ∧
        (∀ τ ≤ 0, 0 < deriv (u ε δ) τ) ∧
        (∀ u' v' : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u' v' →
          Set.range u' ⊆ U →
          ∃! τ₀ : ℝ, ∀ τ, u' τ = u ε δ (τ + τ₀) ∧ v' τ = v ε δ (τ + τ₀))) ∧
      (∀ {ι : Type*} {l : Filter ι} {ε δ : ι → ℝ},
        (∀ᶠ i in l, 0 < ε i) → (∀ᶠ i in l, 0 < δ i) →
        Tendsto ε l (𝓝 0) → Tendsto (fun i ↦ δ i / ε i) l (𝓝 0) →
        (∀ x t : ℝ, x ≠ s * t →
          Tendsto (fun i ↦ u (ε i) (δ i) ((x - s * t) / Real.sqrt (δ i))) l
            (𝓝 (elShockWave uₗ uᵣ s x t)) ∧
          Tendsto (fun i ↦ v (ε i) (δ i) ((x - s * t) / Real.sqrt (δ i))) l
            (𝓝 (elShockWave vₗ vᵣ s x t))) ∧
        (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
          Tendsto (fun i ↦ ∫ x in a..b,
            |u (ε i) (δ i) ((x - s * t) / Real.sqrt (δ i)) - elShockWave uₗ uᵣ s x t| ^ p)
            l (𝓝 0) ∧
          Tendsto (fun i ↦ ∫ x in a..b,
            |v (ε i) (δ i) ((x - s * t) / Real.sqrt (δ i)) - elShockWave vₗ vᵣ s x t| ^ p)
            l (𝓝 0))) ∧
      (∀ {ρ η : ℝ}, 0 < ρ → 0 < η → ∃ ε₀ > 0, ∃ θ₀ > 0,
        ∀ {ε δ : ℝ}, 0 < ε → ε < ε₀ → 0 < δ → δ < θ₀ * ε → ∀ {x t : ℝ}, ρ ≤ |x - s * t| →
          |u ε δ ((x - s * t) / Real.sqrt δ) - elShockWave uₗ uᵣ s x t| < η ∧
          |v ε δ ((x - s * t) / Real.sqrt δ) - elShockWave vₗ vᵣ s x t| < η) ∧
      (∀ {p η : ℝ}, 1 ≤ p → 0 < η → ∃ ε₀ > 0, ∃ θ₀ > 0,
        ∀ {ε δ : ℝ}, 0 < ε → ε < ε₀ → 0 < δ → δ < θ₀ * ε → ∀ {a b t : ℝ}, a ≤ b →
          ∫ x in a..b, |u ε δ ((x - s * t) / Real.sqrt δ) - elShockWave uₗ uᵣ s x t| ^ p < η ∧
          ∫ x in a..b, |v ε δ ((x - s * t) / Real.sqrt δ) - elShockWave vₗ vᵣ s x t| ^ p < η) := by
  obtain ⟨hwE, C, kₗ, kᵣ, hC, hkₗ, hkᵣ, henv⟩ := elasticity_twoShock_midpoint_envelope
    hU_open hU_conv hU_sub hσ hlu hrh hL hsE hoE hpos_s
  let choosePair (ε δ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
    if h : 0 < ε ∧ 0 < δ then
      let ex := henv h.1 h.2
      (ex.choose, ex.choose_spec.choose)
    else (0, 0)
  let u : ℝ → ℝ → ℝ → ℝ := fun ε δ ↦ (choosePair ε δ).1
  let v : ℝ → ℝ → ℝ → ℝ := fun ε δ ↦ (choosePair ε δ).2
  have hprop : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ (u ε δ) (v ε δ) ∧
      (∀ τ, u ε δ τ ∈ Ioo uₗ u_s) ∧ (∀ τ, v ε δ τ = vₗ - s * (u ε δ τ - uₗ)) ∧
      u ε δ 0 = (uₗ + uᵣ) / 2 ∧ (∀ τ ≤ 0, u ε δ τ ≤ (uₗ + uᵣ) / 2) ∧
      (∀ τ ≤ 0, 0 < deriv (u ε δ) τ) ∧
      (∀ u' v' : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u' v' →
        Set.range u' ⊆ U →
        ∃! τ₀ : ℝ, ∀ τ, u' τ = u ε δ (τ + τ₀) ∧ v' τ = v ε δ (τ + τ₀)) ∧
      ShockPtBound (u ε δ) (v ε δ) uₗ vₗ uᵣ vᵣ s (Real.sqrt δ) C kₗ kᵣ
        (min (s * (ε / δ)) (1 / (s * ε))) ∧
      ShockLpBound (u ε δ) (v ε δ) uₗ vₗ uᵣ vᵣ s (Real.sqrt δ) C kₗ kᵣ
        (min (s * (ε / δ)) (1 / (s * ε))) := fun {ε δ} hε hδ ↦ by
    have hs := (henv hε hδ).choose_spec.choose_spec
    have hch : choosePair ε δ = ((henv hε hδ).choose, (henv hε hδ).choose_spec.choose) := by
      simp only [choosePair, hε, hδ, and_self, ↓reduceDIte]
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    simp only [u, v, hch]
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.1, fun x t ↦ ⟨hs.2.2.2.2.2.2.2.2.1 x t, hs.2.2.2.2.2.2.2.2.2.1 x t⟩,
      fun hp hab ↦ hs.2.2.2.2.2.2.2.2.2.2 hp hab⟩
  have hquant := convergence_eps_theta_of_bounds (u := u) (v := v)
    (uₗ := uₗ) (vₗ := vₗ) (uᵣ := uᵣ) (vᵣ := vᵣ) (s := s)
    (fun _ _ ↦ True) hL.1 hC hkₗ hkᵣ
    (fun hε hδ _ ↦ (hprop hε hδ).2.2.2.2.2.2.2.1)
    (fun hε hδ _ ↦ (hprop hε hδ).2.2.2.2.2.2.2.2)
  refine ⟨hwE, u, v, fun {ε δ} hε hδ ↦ ?_, fun {ι l ε δ} hε_p hδ_p hε_l hδ_o ↦ ?_,
    fun {ρ η} hρ hη ↦ ?_, fun {p η} hp hη ↦ ?_⟩
  · exact ⟨(hprop hε hδ).1, (hprop hε hδ).2.1, (hprop hε hδ).2.2.1, (hprop hε hδ).2.2.2.1,
      (hprop hε hδ).2.2.2.2.1, (hprop hε hδ).2.2.2.2.2.1, (hprop hε hδ).2.2.2.2.2.2.1⟩
  · exact elasticity_twoShock_midpoint_convergence_of_family hU_open hU_conv hU_sub hσ hlu hrh hL
      hsE hoE hpos_s hε_p hδ_p hε_l hδ_o
      (hε_p.and hδ_p |>.mono fun _ ⟨h1, h2⟩ ↦ (hprop h1 h2).1)
      (hε_p.and hδ_p |>.mono fun _ ⟨h1, h2⟩ ↦ by
        rintro _ ⟨τ, rfl⟩; exact hU_sub (Ioo_subset_Icc_self ((hprop h1 h2).2.1 τ)))
      (hε_p.and hδ_p |>.mono fun _ ⟨h1, h2⟩ ↦ (hprop h1 h2).2.2.2.1)
      (hε_p.and hδ_p |>.mono fun _ ⟨h1, h2⟩ ↦ (hprop h1 h2).2.2.2.2.1)
      (hε_p.and hδ_p |>.mono fun _ ⟨h1, h2⟩ ↦ (hprop h1 h2).2.2.2.2.2.1)
  · obtain ⟨ε₀, hε₀, θ₀, hθ₀, hbd⟩ := hquant.1 hρ hη
    refine ⟨ε₀, hε₀, θ₀, hθ₀, ?_⟩
    intro ε δ hε hε_lt hδ hδ_lt x t hx
    exact hbd hε hε_lt hδ hδ_lt trivial hx
  · obtain ⟨ε₀, hε₀, θ₀, hθ₀, hbd⟩ := hquant.2 hp hη
    refine ⟨ε₀, hε₀, θ₀, hθ₀, ?_⟩
    intro ε δ hε hε_lt hδ hδ_lt a b t hab
    exact hbd hε hε_lt hδ hδ_lt trivial hab

/-- **Theorem 2 (`thm:convergence`, weak-friction `firstMax`-normalized forward 2-shock case)**.
For `c₀ ∈ Ioo 0 (weakFrictionCrit σ uᵣ s)` and `s ε / √δ < c₀`, establishes the unique
`firstMax`-normalized oscillatory traveling wave `(u ε δ, v ε δ)`
(`oscillatory_tail_travelingWave_twoShock`), uniform pointwise and `L^p_loc` error bounds in
`R_md = min (s (ε / δ)) (1 / (s ε))`, and strong convergence to `elShockWave` as `ε, δ → 0` with
`0 < s ε / √δ < c₀` and `δ = o(ε)`, under the sharp endpoint positivity hypothesis
`hpos_s : 0 < twForce σ uₗ s u_s` (`erratum_outer_barrier_endpoint_disproof`). -/
theorem elasticity_twoShock_firstMax_convergence {σ : ℝ → ℝ} {U : Set ℝ}
    {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Icc uₗ u_s ⊆ U)
    (hσ : ContDiffOn ℝ 1 σ U) (hlu : uₗ < uᵣ)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hL : HasLaxTwoShockCond σ uₗ uᵣ s)
    (hsE : HasStrictWendroffE σ uₗ uᵣ s) (hoE : HasOuterPotentialBarrier σ uₗ uᵣ u_s s)
    (hpos_s : 0 < twForce σ uₗ s u_s) :
    IsWendroffETwoShock σ uₗ uᵣ s ∧
    ∃ c₀ ∈ Ioo 0 (weakFrictionCrit σ uᵣ s), ∃ C kₗ kᵣ : ℝ, 0 < C ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      ∃ u v : ℝ → ℝ → ℝ → ℝ,
        (∀ {ε δ : ℝ}, 0 < ε → 0 < δ → s * ε / Real.sqrt δ < c₀ →
          IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ (u ε δ) (v ε δ) ∧
          (∀ τ, u ε δ τ ∈ Ioo uₗ u_s) ∧
          (∀ τ, v ε δ τ = vₗ - s * (u ε δ τ - uₗ)) ∧
          deriv (u ε δ) 0 = 0 ∧ u ε δ 0 ∈ Ioo uᵣ u_s ∧ (∀ τ < 0, 0 < deriv (u ε δ) τ) ∧
          (∀ u' v' : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u' v' →
            Set.range u' ⊆ U →
            ∃! τ₀ : ℝ, ∀ τ, u' τ = u ε δ (τ + τ₀) ∧ v' τ = v ε δ (τ + τ₀)) ∧
          (∀ T : ℝ, (∃ τ₁ > T, uᵣ < u ε δ τ₁) ∧ (∃ τ₂ > T, u ε δ τ₂ < uᵣ)) ∧
          (let r := Real.sqrt δ
           let R_md := min (s * (ε / δ)) (1 / (s * ε))
           0 < R_md ∧
           (∀ x t : ℝ,
             |u ε δ ((x - s * t) / r) - elShockWave uₗ uᵣ s x t| ≤
               if x < s * t then C * Real.exp (kₗ * R_md * (x - s * t))
               else C * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
           (∀ x t : ℝ,
             |v ε δ ((x - s * t) / r) - elShockWave vₗ vᵣ s x t| ≤
               if x < s * t then C * Real.exp (kₗ * R_md * (x - s * t))
               else C * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
           (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
             (∫ x in a..b, |u ε δ ((x - s * t) / r) - elShockWave uₗ uᵣ s x t| ^ p ≤
               C ^ p * (1 / (p * kₗ * R_md) + 1 / (p * kᵣ * R_md))) ∧
             (∫ x in a..b, |v ε δ ((x - s * t) / r) - elShockWave vₗ vᵣ s x t| ^ p ≤
               C ^ p * (1 / (p * kₗ * R_md) + 1 / (p * kᵣ * R_md)))))) ∧
        (∀ {ι : Type*} {l : Filter ι} {ε δ : ι → ℝ},
          (∀ᶠ i in l, 0 < ε i) → (∀ᶠ i in l, 0 < δ i) →
          (∀ᶠ i in l, s * ε i / Real.sqrt (δ i) < c₀) →
          Tendsto ε l (𝓝 0) → Tendsto (fun i ↦ δ i / ε i) l (𝓝 0) →
          (∀ x t : ℝ, x ≠ s * t →
            Tendsto (fun i ↦ u (ε i) (δ i) ((x - s * t) / Real.sqrt (δ i))) l
              (𝓝 (elShockWave uₗ uᵣ s x t)) ∧
            Tendsto (fun i ↦ v (ε i) (δ i) ((x - s * t) / Real.sqrt (δ i))) l
              (𝓝 (elShockWave vₗ vᵣ s x t))) ∧
          (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
            Tendsto (fun i ↦ ∫ x in a..b,
              |u (ε i) (δ i) ((x - s * t) / Real.sqrt (δ i)) - elShockWave uₗ uᵣ s x t| ^ p)
              l (𝓝 0) ∧
            Tendsto (fun i ↦ ∫ x in a..b,
              |v (ε i) (δ i) ((x - s * t) / Real.sqrt (δ i)) - elShockWave vₗ vᵣ s x t| ^ p)
              l (𝓝 0))) ∧
        (∀ {ρ η : ℝ}, 0 < ρ → 0 < η → ∃ ε₀ > 0, ∃ θ₀ > 0,
          ∀ {ε δ : ℝ}, 0 < ε → ε < ε₀ → 0 < δ → δ < θ₀ * ε →
            s * ε / Real.sqrt δ < c₀ → ∀ {x t : ℝ}, ρ ≤ |x - s * t| →
            |u ε δ ((x - s * t) / Real.sqrt δ) - elShockWave uₗ uᵣ s x t| < η ∧
            |v ε δ ((x - s * t) / Real.sqrt δ) - elShockWave vₗ vᵣ s x t| < η) ∧
        (∀ {p η : ℝ}, 1 ≤ p → 0 < η → ∃ ε₀ > 0, ∃ θ₀ > 0,
          ∀ {ε δ : ℝ}, 0 < ε → ε < ε₀ → 0 < δ → δ < θ₀ * ε →
            s * ε / Real.sqrt δ < c₀ → ∀ {a b t : ℝ}, a ≤ b →
            ∫ x in a..b, |u ε δ ((x - s * t) / Real.sqrt δ) - elShockWave uₗ uᵣ s x t| ^ p < η ∧
            ∫ x in a..b,
              |v ε δ ((x - s * t) / Real.sqrt δ) - elShockWave vₗ vᵣ s x t| ^ p < η) := by
  have hwE : IsWendroffETwoShock σ uₗ uᵣ s := hsE.wendroffE hL.1 hlu hrh
  have hφ : ContDiffOn ℝ 1 (twForce σ uₗ s) U := contDiffOn_twForce hσ
  have hbf := hasBistableForceHyp_twForce hlu hrh hL hsE hoE hpos_s
  have huₗ_mem : uₗ ∈ U := hU_sub (left_mem_Icc.mpr (hlu.trans hoE.1).le)
  have huᵣ_mem : uᵣ ∈ U := hU_sub ⟨hlu.le, hoE.1.le⟩
  have hcrit_eq : bistableCritDamping (twForce σ uₗ s) uᵣ = weakFrictionCrit σ uᵣ s :=
    bistableCritDamping_twForce hU_open huᵣ_mem hσ
  obtain ⟨c₀, hc₀, _, _, _, _, _, _, C₀, kₗ, kᵣ, _, _, _, _, _, hC₀, hkₗ, hkᵣ, _, hfm⟩ :=
    bistable_propsize_and_firstMax_envelope hU_open hU_sub hφ hbf
  have hc₀_wf : c₀ ∈ Ioo 0 (weakFrictionCrit σ uᵣ s) := hcrit_eq ▸ hc₀
  let C : ℝ := max C₀ (|s| * C₀)
  have hC : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hex_eps : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → s * ε / Real.sqrt δ < c₀ →
      ∃ u v : ℝ → ℝ,
        IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u v ∧
        (∀ τ, u τ ∈ Ioo uₗ u_s) ∧ (∀ τ, v τ = vₗ - s * (u τ - uₗ)) ∧
        deriv u 0 = 0 ∧ u 0 ∈ Ioo uᵣ u_s ∧ (∀ τ < 0, 0 < deriv u τ) ∧
        (∀ u' v' : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u' v' →
          Set.range u' ⊆ U →
          ∃! τ₀ : ℝ, ∀ τ, u' τ = u (τ + τ₀) ∧ v' τ = v (τ + τ₀)) ∧
        (∀ T : ℝ, (∃ τ₁ > T, uᵣ < u τ₁) ∧ (∃ τ₂ > T, u τ₂ < uᵣ)) ∧
        (let r := Real.sqrt δ
         let R_md := min (s * (ε / δ)) (1 / (s * ε))
         0 < R_md ∧
         ShockPtBound u v uₗ vₗ uᵣ vᵣ s r C kₗ kᵣ R_md ∧
         ShockLpBound u v uₗ vₗ uᵣ vᵣ s r C kₗ kᵣ R_md) := by
    intro ε δ hε hδ hcc₀
    let r : ℝ := Real.sqrt δ
    have hr : 0 < r := Real.sqrt_pos.mpr hδ
    let c : ℝ := s * ε / r
    have hc : 0 < c := div_pos (mul_pos hL.1 hε) hr
    have hc_crit : c ∈ Ioo 0 (bistableCritDamping (twForce σ uₗ s) uᵣ) :=
      ⟨hc, hcc₀.trans hc₀.2⟩
    obtain ⟨u, ⟨hu_ode, hu_Ioo, hu_bot, hu_top, hdu0, hu0, hdu_neg⟩, _⟩ :=
      exists_unique_firstMax_bistable_heteroclinic hU_open hU_sub hφ hbf hc_crit
    obtain ⟨_, _, hdu_bot, hdu_top, hddu_bot, hddu_top, _, _⟩ :=
      bistable_heteroclinic_confinement_and_limits hU_open hU_sub hφ hbf hc hu_ode
        (fun τ ↦ Ioo_subset_Icc_self (hu_Ioo τ)) hu_bot hu_top
    let v : ℝ → ℝ := fun τ ↦ vₗ - s * (u τ - uₗ)
    obtain ⟨htw, hrange⟩ := travelingWave_of_ode_and_Ioo hε hδ hU_open hU_sub hσ hrh
      hu_ode hu_Ioo hu_bot hu_top hdu_bot hdu_top hddu_bot hddu_top
    obtain ⟨_, _, _, _, _, huniq_e⟩ := exists_unique_travelingWave_twoShock_of_mem
      hU_open hU_conv hU_sub hσ hε hδ hlu hrh hL hsE hoE
    have huniq := shift_uniqueness_of_reference huniq_e htw hrange
    have hunder : c ^ 2 < 4 * |saddleAlphaRight σ uᵣ s| := by
      have hα_abs : |saddleAlphaRight σ uᵣ s| = s ^ 2 - deriv σ uᵣ := by
        rw [abs_of_neg hL.saddleAlphaRight_neg, saddleAlphaRight_apply]; ring
      have hwf_sq : (weakFrictionCrit σ uᵣ s) ^ 2 = 4 * |saddleAlphaRight σ uᵣ s| := by
        rw [hα_abs]; exact sq_weakFrictionCrit hL.deriv_right_lt_sq.le
      rw [← hwf_sq]
      exact (sq_lt_sq₀ hc.le (weakFrictionCrit_pos hL).le).mpr (hcc₀.trans hc₀_wf.2)
    have hosc :=
      oscillatory_tail_travelingWave_twoShock hU_open huₗ_mem huᵣ_mem hσ hlu hL htw hunder
    obtain ⟨_, _, _, hl_bd, hr_bd⟩ := hfm ⟨hc, hcc₀⟩ hu_ode hu_Ioo hu_bot hu_top hdu0 hu0 hdu_neg
    obtain ⟨hR_pos, hkr_le, hkl_le⟩ :=
      elasticity_moderate_dispersion_rate_ge hL.1 hkₗ hkᵣ hε hδ
    have hkl_le' : kₗ * min (s * (ε / δ)) (1 / (s * ε)) ≤ kₗ / r :=
      hkl_le.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hkₗ.le (min_le_left _ _))
        hr.le)
    have hkr_le' : kᵣ * min (s * (ε / δ)) (1 / (s * ε)) ≤ (kᵣ * c) / r :=
      hkr_le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hkᵣ.le)
        hr.le)
    have hscaled := scaled_shock_bounds_of_envelope hu_ode.continuous (fun _ ↦ rfl) hrh hr hC₀.le
      hkₗ hkᵣ hR_pos hkl_le' hkr_le' (fun τ hτ ↦ (hl_bd τ hτ).2)
      (fun τ hτ ↦ by simpa only [neg_mul] using hr_bd τ hτ)
    exact ⟨u, v, htw, hu_Ioo, fun _ ↦ rfl, hdu0, hu0, hdu_neg, huniq, hosc,
      hR_pos, hscaled.1, hscaled.2⟩
  let choosePair (ε δ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
    if h : 0 < ε ∧ 0 < δ ∧ s * ε / Real.sqrt δ < c₀ then
      let ex := hex_eps h.1 h.2.1 h.2.2
      (ex.choose, ex.choose_spec.choose)
    else (0, 0)
  let u : ℝ → ℝ → ℝ → ℝ := fun ε δ ↦ (choosePair ε δ).1
  let v : ℝ → ℝ → ℝ → ℝ := fun ε δ ↦ (choosePair ε δ).2
  have hprop : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → s * ε / Real.sqrt δ < c₀ →
      IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ (u ε δ) (v ε δ) ∧
      (∀ τ, u ε δ τ ∈ Ioo uₗ u_s) ∧ (∀ τ, v ε δ τ = vₗ - s * (u ε δ τ - uₗ)) ∧
      deriv (u ε δ) 0 = 0 ∧ u ε δ 0 ∈ Ioo uᵣ u_s ∧ (∀ τ < 0, 0 < deriv (u ε δ) τ) ∧
      (∀ u' v' : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u' v' →
        Set.range u' ⊆ U →
        ∃! τ₀ : ℝ, ∀ τ, u' τ = u ε δ (τ + τ₀) ∧ v' τ = v ε δ (τ + τ₀)) ∧
      (∀ T : ℝ, (∃ τ₁ > T, uᵣ < u ε δ τ₁) ∧ (∃ τ₂ > T, u ε δ τ₂ < uᵣ)) ∧
      (0 < min (s * (ε / δ)) (1 / (s * ε))) ∧
      ShockPtBound (u ε δ) (v ε δ) uₗ vₗ uᵣ vᵣ s (Real.sqrt δ) C kₗ kᵣ
        (min (s * (ε / δ)) (1 / (s * ε))) ∧
      ShockLpBound (u ε δ) (v ε δ) uₗ vₗ uᵣ vᵣ s (Real.sqrt δ) C kₗ kᵣ
        (min (s * (ε / δ)) (1 / (s * ε))) := fun {ε δ} hε hδ hcc₀ ↦ by
    have hs := (hex_eps hε hδ hcc₀).choose_spec.choose_spec
    have hch : choosePair ε δ = ((hex_eps hε hδ hcc₀).choose,
        (hex_eps hε hδ hcc₀).choose_spec.choose) := by
      simp only [choosePair, hε, hδ, hcc₀, and_self, ↓reduceDIte]
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    simp only [u, v, hch]
    exact hs
  have hquant := convergence_eps_theta_of_bounds (u := u) (v := v)
    (uₗ := uₗ) (vₗ := vₗ) (uᵣ := uᵣ) (vᵣ := vᵣ) (s := s)
    (fun ε δ ↦ s * ε / Real.sqrt δ < c₀) hL.1 hC hkₗ hkᵣ
    (fun hε hδ hcc₀ ↦ (hprop hε hδ hcc₀).2.2.2.2.2.2.2.2.2.1)
    (fun hε hδ hcc₀ ↦ (hprop hε hδ hcc₀).2.2.2.2.2.2.2.2.2.2)
  refine ⟨hwE, c₀, hc₀_wf, C, kₗ, kᵣ, hC, hkₗ, hkᵣ, u, v, ?_, ?_, hquant.1, hquant.2⟩
  · intro ε δ hε hδ hcc₀
    have hp := hprop hε hδ hcc₀
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
      fun x t ↦ (hp.2.2.2.2.2.2.2.2.2.1 x t).1, fun x t ↦ (hp.2.2.2.2.2.2.2.2.2.1 x t).2,
      fun {p a b t} hp1 hab ↦ hp.2.2.2.2.2.2.2.2.2.2 hp1 hab⟩
  · intro ι l ε δ hε_p hδ_p hcc₀ hε_l hδ_o
    exact convergence_filter_of_R_md_bounds hL.1 hC hkₗ hkᵣ hε_p hδ_p hε_l hδ_o
      ((hε_p.and (hδ_p.and hcc₀)).mono fun _ ⟨h1, h2, h3⟩ ↦
        (hprop h1 h2 h3).2.2.2.2.2.2.2.2.2.1)
      ((hε_p.and (hδ_p.and hcc₀)).mono fun _ ⟨h1, h2, h3⟩ ↦
        (hprop h1 h2 h3).2.2.2.2.2.2.2.2.2.2)

/-- **Theorem 2 (`thm:convergence`, midpoint-normalized backward 1-shock case,
`s < 0`, `uᵣ < uₗ`)**: instantiates `bistable_rev_midpoint_uniform_envelope`, proving
`IsWendroffEOneShock`, existence and shift uniqueness of midpoint-normalized 1-shock waves,
uniform pointwise and `L^p_loc` bounds in `R_md = min ((-s) (ε / δ)) (1 / ((-s) ε))`, and
strong convergence to `elShockWave` as `ε, δ → 0` with `δ = o(ε)`, under the sharp endpoint
positivity hypothesis `hpos_s : 0 < twForce σ uᵣ (-s) u_s`
(`erratum_outer_barrier_endpoint_disproof`). -/
theorem elasticity_oneShock_midpoint_convergence {σ : ℝ → ℝ} {U : Set ℝ}
    {uₗ vₗ uᵣ vᵣ u_s s : ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Icc uᵣ u_s ⊆ U)
    (hσ : ContDiffOn ℝ 1 σ U) (hul : uᵣ < uₗ)
    (hrh : IsRankineHugoniot σ uₗ vₗ uᵣ vᵣ s) (hL : IsLaxOneShock σ uₗ uᵣ s)
    (hsE : HasStrictWendroffE σ uᵣ uₗ (-s)) (hoE : HasOuterPotentialBarrier σ uᵣ uₗ u_s (-s))
    (hpos_s : 0 < twForce σ uᵣ (-s) u_s) :
    IsWendroffEOneShock σ uₗ uᵣ s ∧
    ∃ C kₗ kᵣ : ℝ, 0 < C ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      ∃ u v : ℝ → ℝ → ℝ → ℝ,
        (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
          IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ (u ε δ) (v ε δ) ∧
          (∀ τ, u ε δ τ ∈ Ioo uᵣ u_s) ∧
          (∀ τ, v ε δ τ = vₗ - s * (u ε δ τ - uₗ)) ∧
          u ε δ 0 = (uᵣ + uₗ) / 2 ∧ (∀ τ ≥ 0, u ε δ τ ≤ (uᵣ + uₗ) / 2) ∧
          (∀ τ ≥ 0, deriv (u ε δ) τ < 0) ∧
          (∀ u' v' : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u' v' →
            Set.range u' ⊆ U →
            ∃! τ₀ : ℝ, ∀ τ, u' τ = u ε δ (τ + τ₀) ∧ v' τ = v ε δ (τ + τ₀)) ∧
          (let r := Real.sqrt δ
           let R_md := min ((-s) * (ε / δ)) (1 / ((-s) * ε))
           0 < R_md ∧
           (∀ x t : ℝ,
             |u ε δ ((x - s * t) / r) - elShockWave uₗ uᵣ s x t| ≤
               if x < s * t then C * Real.exp (kₗ * R_md * (x - s * t))
               else C * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
           (∀ x t : ℝ,
             |v ε δ ((x - s * t) / r) - elShockWave vₗ vᵣ s x t| ≤
               if x < s * t then C * Real.exp (kₗ * R_md * (x - s * t))
               else C * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
           (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
             (∫ x in a..b, |u ε δ ((x - s * t) / r) - elShockWave uₗ uᵣ s x t| ^ p ≤
               C ^ p * (1 / (p * kₗ * R_md) + 1 / (p * kᵣ * R_md))) ∧
             (∫ x in a..b, |v ε δ ((x - s * t) / r) - elShockWave vₗ vᵣ s x t| ^ p ≤
               C ^ p * (1 / (p * kₗ * R_md) + 1 / (p * kᵣ * R_md)))))) ∧
        (∀ {ι : Type*} {l : Filter ι} {ε δ : ι → ℝ},
          (∀ᶠ i in l, 0 < ε i) → (∀ᶠ i in l, 0 < δ i) →
          Tendsto ε l (𝓝 0) → Tendsto (fun i ↦ δ i / ε i) l (𝓝 0) →
          (∀ x t : ℝ, x ≠ s * t →
            Tendsto (fun i ↦ u (ε i) (δ i) ((x - s * t) / Real.sqrt (δ i))) l
              (𝓝 (elShockWave uₗ uᵣ s x t)) ∧
            Tendsto (fun i ↦ v (ε i) (δ i) ((x - s * t) / Real.sqrt (δ i))) l
              (𝓝 (elShockWave vₗ vᵣ s x t))) ∧
          (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
            Tendsto (fun i ↦ ∫ x in a..b,
              |u (ε i) (δ i) ((x - s * t) / Real.sqrt (δ i)) - elShockWave uₗ uᵣ s x t| ^ p)
              l (𝓝 0) ∧
            Tendsto (fun i ↦ ∫ x in a..b,
              |v (ε i) (δ i) ((x - s * t) / Real.sqrt (δ i)) - elShockWave vₗ vᵣ s x t| ^ p)
              l (𝓝 0))) ∧
        (∀ {ρ η : ℝ}, 0 < ρ → 0 < η → ∃ ε₀ > 0, ∃ θ₀ > 0,
          ∀ {ε δ : ℝ}, 0 < ε → ε < ε₀ → 0 < δ → δ < θ₀ * ε → ∀ {x t : ℝ}, ρ ≤ |x - s * t| →
            |u ε δ ((x - s * t) / Real.sqrt δ) - elShockWave uₗ uᵣ s x t| < η ∧
            |v ε δ ((x - s * t) / Real.sqrt δ) - elShockWave vₗ vᵣ s x t| < η) ∧
        (∀ {p η : ℝ}, 1 ≤ p → 0 < η → ∃ ε₀ > 0, ∃ θ₀ > 0,
          ∀ {ε δ : ℝ}, 0 < ε → ε < ε₀ → 0 < δ → δ < θ₀ * ε → ∀ {a b t : ℝ}, a ≤ b →
            ∫ x in a..b, |u ε δ ((x - s * t) / Real.sqrt δ) - elShockWave uₗ uᵣ s x t| ^ p < η ∧
            ∫ x in a..b,
              |v ε δ ((x - s * t) / Real.sqrt δ) - elShockWave vₗ vᵣ s x t| ^ p < η) := by
  have hs'_pos : 0 < -s := neg_pos.mpr hL.1
  have hrh' := hrh.symm.neg_speed
  have hL' := (hasLaxTwoShockCond_iff_isLaxTwoShock σ uᵣ uₗ (-s)).mpr
    (isLaxOneShock_iff_twoShock_swap.mp hL)
  have hwE : IsWendroffEOneShock σ uₗ uᵣ s :=
    isWendroffEOneShock_iff_twoShock_swap.mpr (hsE.wendroffE hs'_pos hul hrh')
  have hφ : ContDiffOn ℝ 1 (twForce σ uᵣ (-s)) U := contDiffOn_twForce hσ
  have hbf := hasBistableForceHyp_twForce hul hrh' hL' hsE hoE hpos_s
  obtain ⟨C₀, kᵣ, kₗ, hC₀, hkᵣ, hkₗ, henv⟩ :=
    bistable_rev_midpoint_uniform_envelope hU_open hU_sub hφ hbf
  let C : ℝ := max C₀ (|s| * C₀)
  have hC : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hex_eps : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      ∃ u v : ℝ → ℝ,
        IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u v ∧
        (∀ τ, u τ ∈ Ioo uᵣ u_s) ∧ (∀ τ, v τ = vₗ - s * (u τ - uₗ)) ∧
        u 0 = (uᵣ + uₗ) / 2 ∧ (∀ τ ≥ 0, u τ ≤ (uᵣ + uₗ) / 2) ∧ (∀ τ ≥ 0, deriv u τ < 0) ∧
        (∀ u' v' : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u' v' →
          Set.range u' ⊆ U →
          ∃! τ₀ : ℝ, ∀ τ, u' τ = u (τ + τ₀) ∧ v' τ = v (τ + τ₀)) ∧
        (let r := Real.sqrt δ
         let R_md := min ((-s) * (ε / δ)) (1 / ((-s) * ε))
         0 < R_md ∧
         ShockPtBound u v uₗ vₗ uᵣ vᵣ s r C kₗ kᵣ R_md ∧
         ShockLpBound u v uₗ vₗ uᵣ vᵣ s r C kₗ kᵣ R_md) := by
    intro ε δ hε hδ
    let r : ℝ := Real.sqrt δ
    have hr : 0 < r := Real.sqrt_pos.mpr hδ
    let c : ℝ := (-s) * ε / r
    have hc : 0 < c := div_pos (mul_pos hs'_pos hε) hr
    obtain ⟨y, ⟨hy_ode, hy_Ioo, hy_bot, hy_top, hy0, hy_le, hdy_pos⟩, _⟩ :=
      exists_unique_midpoint_bistable_heteroclinic hU_open hU_sub hφ hbf hc
    obtain ⟨_, _, hdy_bot, hdy_top, hddy_bot, hddy_top, _, _⟩ :=
      bistable_heteroclinic_confinement_and_limits hU_open hU_sub hφ hbf hc hy_ode
        (fun τ ↦ Ioo_subset_Icc_self (hy_Ioo τ)) hy_bot hy_top
    let u : ℝ → ℝ := fun τ ↦ y (-τ)
    have hu_rev_ode : ODE.IsDampedSecondOrderSolution (twForce σ uᵣ (-s)) (-c) u :=
      isDampedSecondOrderSolution_rev_iff.mpr hy_ode
    have hu_ode : ODE.IsDampedSecondOrderSolution (twForce σ uₗ s) (s * ε / r) u := by
      have hneg : s * ε / r = -c := by dsimp [c]; ring
      rw [hneg]
      exact hu_rev_ode.congr_of_mem (S := univ) (fun _ ↦ mem_univ _)
        (fun x _ ↦ twForce_reflect_eq_of_rh hrh x)
    have hdu_eq : deriv u = fun τ ↦ -deriv y (-τ) :=
      deriv_neg_time_eq hy_ode.differentiable
    have hddu_eq : deriv (deriv u) = fun τ ↦ deriv (deriv y) (-τ) := by
      rw [hdu_eq]
      ext τ
      have hd1 : HasDerivAt (fun s ↦ deriv y (-s)) (-deriv (deriv y) (-τ)) τ := by
        simpa [Function.comp_def] using
          ((hy_ode.differentiable_deriv (-τ)).hasDerivAt.comp τ (hasDerivAt_id τ).neg)
      exact hd1.neg.deriv.trans (neg_neg _)
    have hu_bot : Tendsto u atBot (𝓝 uₗ) := hy_top.comp tendsto_neg_atBot_atTop
    have hu_top : Tendsto u atTop (𝓝 uᵣ) := hy_bot.comp tendsto_neg_atTop_atBot
    have hdu_bot : Tendsto (deriv u) atBot (𝓝 0) := by
      rw [hdu_eq]; simpa using (hdy_top.comp tendsto_neg_atBot_atTop).neg
    have hdu_top : Tendsto (deriv u) atTop (𝓝 0) := by
      rw [hdu_eq]; simpa using (hdy_bot.comp tendsto_neg_atTop_atBot).neg
    have hddu_bot : Tendsto (deriv (deriv u)) atBot (𝓝 0) := by
      rw [hddu_eq]; exact hddy_top.comp tendsto_neg_atBot_atTop
    have hddu_top : Tendsto (deriv (deriv u)) atTop (𝓝 0) := by
      rw [hddu_eq]; exact hddy_bot.comp tendsto_neg_atTop_atBot
    have hu_Ioo : ∀ τ, u τ ∈ Ioo uᵣ u_s := fun τ ↦ hy_Ioo (-τ)
    have hu0 : u 0 = (uᵣ + uₗ) / 2 := by simpa [u] using hy0
    have hu_le : ∀ τ ≥ 0, u τ ≤ (uᵣ + uₗ) / 2 := fun τ hτ ↦ hy_le (-τ) (neg_nonpos.mpr hτ)
    have hdu_neg : ∀ τ ≥ 0, deriv u τ < 0 := fun τ hτ ↦ by
      rw [hdu_eq]; linarith [hdy_pos (-τ) (neg_nonpos.mpr hτ)]
    let v : ℝ → ℝ := fun τ ↦ vₗ - s * (u τ - uₗ)
    obtain ⟨htw, hrange⟩ := travelingWave_of_ode_and_Ioo hε hδ hU_open hU_sub hσ hrh
      hu_ode hu_Ioo hu_bot hu_top hdu_bot hdu_top hddu_bot hddu_top
    obtain ⟨_, _, _, _, _, huniq_e⟩ := exists_unique_travelingWave_oneShock_of_mem
      hU_open hU_conv hU_sub hσ hε hδ hul hrh hL hsE hoE
    have huniq := shift_uniqueness_of_reference huniq_e htw hrange
    obtain ⟨hl_bd, hr_bd⟩ := henv hc hu_rev_ode hu_Ioo hu_bot hu_top hu0 hu_le hdu_neg
    obtain ⟨hR_pos, hkl_le, hkr_le⟩ :=
      elasticity_moderate_dispersion_rate_ge hs'_pos hkᵣ hkₗ hε hδ
    have heq_c : -s * ε / Real.sqrt δ = c := rfl
    have hscaled := scaled_shock_bounds_of_envelope hu_ode.continuous (fun _ ↦ rfl) hrh hr hC₀.le
      hkₗ hkᵣ hR_pos hkl_le hkr_le hl_bd
      (fun τ hτ ↦ by rw [heq_c]; simpa only [neg_mul] using (hr_bd τ hτ).2)
    exact ⟨u, v, htw, hu_Ioo, fun _ ↦ rfl, hu0, hu_le, hdu_neg, huniq,
      hR_pos, hscaled.1, hscaled.2⟩
  let choosePair (ε δ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
    if h : 0 < ε ∧ 0 < δ then
      let ex := hex_eps h.1 h.2
      (ex.choose, ex.choose_spec.choose)
    else (0, 0)
  let u : ℝ → ℝ → ℝ → ℝ := fun ε δ ↦ (choosePair ε δ).1
  let v : ℝ → ℝ → ℝ → ℝ := fun ε δ ↦ (choosePair ε δ).2
  have hprop : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ (u ε δ) (v ε δ) ∧
      (∀ τ, u ε δ τ ∈ Ioo uᵣ u_s) ∧ (∀ τ, v ε δ τ = vₗ - s * (u ε δ τ - uₗ)) ∧
      u ε δ 0 = (uᵣ + uₗ) / 2 ∧ (∀ τ ≥ 0, u ε δ τ ≤ (uᵣ + uₗ) / 2) ∧
      (∀ τ ≥ 0, deriv (u ε δ) τ < 0) ∧
      (∀ u' v' : ℝ → ℝ, IsElasticityTravelingWave σ ε δ s uₗ vₗ uᵣ vᵣ u' v' →
        Set.range u' ⊆ U →
        ∃! τ₀ : ℝ, ∀ τ, u' τ = u ε δ (τ + τ₀) ∧ v' τ = v ε δ (τ + τ₀)) ∧
      (0 < min ((-s) * (ε / δ)) (1 / ((-s) * ε))) ∧
      ShockPtBound (u ε δ) (v ε δ) uₗ vₗ uᵣ vᵣ s (Real.sqrt δ) C kₗ kᵣ
        (min ((-s) * (ε / δ)) (1 / ((-s) * ε))) ∧
      ShockLpBound (u ε δ) (v ε δ) uₗ vₗ uᵣ vᵣ s (Real.sqrt δ) C kₗ kᵣ
        (min ((-s) * (ε / δ)) (1 / ((-s) * ε))) := fun {ε δ} hε hδ ↦ by
    have hs := (hex_eps hε hδ).choose_spec.choose_spec
    have hch : choosePair ε δ = ((hex_eps hε hδ).choose,
        (hex_eps hε hδ).choose_spec.choose) := by
      simp only [choosePair, hε, hδ, and_self, ↓reduceDIte]
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    simp only [u, v, hch]
    exact hs
  have hquant := convergence_eps_theta_of_bounds (u := u) (v := v)
    (uₗ := uₗ) (vₗ := vₗ) (uᵣ := uᵣ) (vᵣ := vᵣ) (s := s)
    (fun _ _ ↦ True) hs'_pos hC hkₗ hkᵣ
    (fun hε hδ _ ↦ (hprop hε hδ).2.2.2.2.2.2.2.2.1)
    (fun hε hδ _ ↦ (hprop hε hδ).2.2.2.2.2.2.2.2.2)
  refine ⟨hwE, C, kₗ, kᵣ, hC, hkₗ, hkᵣ, u, v, ?_, ?_, ?_, ?_⟩
  · intro ε δ hε hδ
    have hp := hprop hε hδ
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
      fun x t ↦ (hp.2.2.2.2.2.2.2.2.1 x t).1, fun x t ↦ (hp.2.2.2.2.2.2.2.2.1 x t).2,
      fun {p a b t} hp1 hab ↦ hp.2.2.2.2.2.2.2.2.2 hp1 hab⟩
  · intro ι l ε δ hε_p hδ_p hε_l hδ_o
    exact convergence_filter_of_R_md_bounds hs'_pos hC hkₗ hkᵣ hε_p hδ_p hε_l hδ_o
      ((hε_p.and hδ_p).mono fun _ ⟨h1, h2⟩ ↦ (hprop h1 h2).2.2.2.2.2.2.2.2.1)
      ((hε_p.and hδ_p).mono fun _ ⟨h1, h2⟩ ↦ (hprop h1 h2).2.2.2.2.2.2.2.2.2)
  · intro ρ η hρ hη
    obtain ⟨ε₀, hε₀, θ₀, hθ₀, hbd⟩ := hquant.1 hρ hη
    refine ⟨ε₀, hε₀, θ₀, hθ₀, ?_⟩
    intro ε δ hε hε_lt hδ hδ_lt x t hx
    exact hbd hε hε_lt hδ hδ_lt trivial hx
  · intro p η hp hη
    obtain ⟨ε₀, hε₀, θ₀, hθ₀, hbd⟩ := hquant.2 hp hη
    refine ⟨ε₀, hε₀, θ₀, hθ₀, ?_⟩
    intro ε δ hε hε_lt hδ hδ_lt a b t hab
    exact hbd hε hε_lt hδ hδ_lt trivial hab

/-- **Concrete benchmark witness** for `σ(u) = √u`, `uₗ = 4`, `uᵣ = 5`, `s = √(√5 - 2)`,
`vₗ = 1`, `vᵣ = 1 - s`, and `δ(ε) = ε^(3/2)`: verifies small-`ε` oscillatory tails together with
quantitative and asymptotic convergence (for both midpoint and `firstMax` normalizations) as
`ε → 0⁺`. -/
theorem sqrtStress_convergence_witness :
    let σ : ℝ → ℝ := Real.sqrt
    let uₗ : ℝ := 4
    let uᵣ : ℝ := 5
    let s : ℝ := Real.sqrt (Real.sqrt 5 - 2)
    let vₗ : ℝ := 1
    let vᵣ : ℝ := 1 - s
    let δ : ℝ → ℝ := fun ε ↦ ε ^ (3 / 2 : ℝ)
    IsWendroffETwoShock σ uₗ uᵣ s ∧
    ∃ (ε₀ C kₗ kᵣ : ℝ) (u_mid v_mid u_fm v_fm : ℝ → ℝ → ℝ),
      0 < ε₀ ∧ 0 < C ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      (∀ ε ∈ Ioo 0 ε₀,
        IsElasticityTravelingWave σ ε (δ ε) s uₗ vₗ uᵣ vᵣ (u_mid ε) (v_mid ε) ∧
        IsElasticityTravelingWave σ ε (δ ε) s uₗ vₗ uᵣ vᵣ (u_fm ε) (v_fm ε) ∧
        u_mid ε 0 = (uₗ + uᵣ) / 2 ∧ (∀ τ ≤ 0, 0 < deriv (u_mid ε) τ) ∧
        deriv (u_fm ε) 0 = 0 ∧ uᵣ < u_fm ε 0 ∧ (∀ τ < 0, 0 < deriv (u_fm ε) τ) ∧
        (∀ T : ℝ, (∃ τ₁ > T, uᵣ < u_mid ε τ₁) ∧ (∃ τ₂ > T, u_mid ε τ₂ < uᵣ)) ∧
        (∀ T : ℝ, (∃ τ₁ > T, uᵣ < u_fm ε τ₁) ∧ (∃ τ₂ > T, u_fm ε τ₂ < uᵣ)) ∧
        (let r := Real.sqrt (δ ε)
         let R_md := min (s * (ε / δ ε)) (1 / (s * ε))
         0 < R_md ∧
         (∀ x t : ℝ,
           |u_mid ε ((x - s * t) / r) - elShockWave uₗ uᵣ s x t| ≤
             (if x < s * t then C * Real.exp (kₗ * R_md * (x - s * t))
             else C * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
           |u_fm ε ((x - s * t) / r) - elShockWave uₗ uᵣ s x t| ≤
             (if x < s * t then C * Real.exp (kₗ * R_md * (x - s * t))
             else C * Real.exp (-kᵣ * R_md * (x - s * t)))) ∧
         (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
           ∫ x in a..b, |u_mid ε ((x - s * t) / r) - elShockWave uₗ uᵣ s x t| ^ p ≤
             C ^ p * (1 / (p * kₗ * R_md) + 1 / (p * kᵣ * R_md)) ∧
           ∫ x in a..b, |u_fm ε ((x - s * t) / r) - elShockWave uₗ uᵣ s x t| ^ p ≤
             C ^ p * (1 / (p * kₗ * R_md) + 1 / (p * kᵣ * R_md))))) ∧
      (∀ x t : ℝ, x ≠ s * t →
        Tendsto (fun ε ↦ u_mid ε ((x - s * t) / Real.sqrt (δ ε))) (𝓝[>] 0)
          (𝓝 (elShockWave uₗ uᵣ s x t)) ∧
        Tendsto (fun ε ↦ v_mid ε ((x - s * t) / Real.sqrt (δ ε))) (𝓝[>] 0)
          (𝓝 (elShockWave vₗ vᵣ s x t)) ∧
        Tendsto (fun ε ↦ u_fm ε ((x - s * t) / Real.sqrt (δ ε))) (𝓝[>] 0)
          (𝓝 (elShockWave uₗ uᵣ s x t)) ∧
        Tendsto (fun ε ↦ v_fm ε ((x - s * t) / Real.sqrt (δ ε))) (𝓝[>] 0)
          (𝓝 (elShockWave vₗ vᵣ s x t))) ∧
      (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
        Tendsto (fun ε ↦ ∫ x in a..b,
          |u_mid ε ((x - s * t) / Real.sqrt (δ ε)) - elShockWave uₗ uᵣ s x t| ^ p)
          (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ x in a..b,
          |v_mid ε ((x - s * t) / Real.sqrt (δ ε)) - elShockWave vₗ vᵣ s x t| ^ p)
          (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ x in a..b,
          |u_fm ε ((x - s * t) / Real.sqrt (δ ε)) - elShockWave uₗ uᵣ s x t| ^ p)
          (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ε ↦ ∫ x in a..b,
          |v_fm ε ((x - s * t) / Real.sqrt (δ ε)) - elShockWave vₗ vᵣ s x t| ^ p)
          (𝓝[>] 0) (𝓝 0)) := by
  intro σ uₗ uᵣ s vₗ vᵣ δ
  obtain ⟨_, _, _, hlu, hs_pos, hrh, hLax, hsE, hwE, _, u_s, hoE, hpos_s⟩ := sqrtStress_witness
  have hsub : Icc uₗ u_s ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le (by norm_num [uₗ]) hx.1
  have hσ : ContDiffOn ℝ 1 σ (Ioi 0) := fun x hx ↦
    (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  obtain ⟨_, C_m, kₗ_m, kᵣ_m, hC_m, hkₗ_m, hkᵣ_m, henv_m⟩ := elasticity_twoShock_midpoint_envelope
    isOpen_Ioi (convex_Ioi 0) hsub hσ hlu hrh hLax hsE hoE hpos_s
  obtain ⟨_, c₀, hc₀, C_f, kₗ_f, kᵣ_f, hC_f, hkₗ_f, hkᵣ_f, u_f, v_f, hfm_pt, hfm_lim, _⟩ :=
    elasticity_twoShock_firstMax_convergence isOpen_Ioi (convex_Ioi 0) hsub hσ hlu hrh hLax hsE
      hoE hpos_s
  have hδ_pos : ∀ {ε : ℝ}, 0 < ε → 0 < δ ε := fun hε ↦ Real.rpow_pos_of_pos hε _
  have hratio_eq : ∀ {ε : ℝ}, 0 < ε →
      s * ε / Real.sqrt (δ ε) = s * ε ^ (1 / 4 : ℝ) := fun {ε} hε ↦ by
    dsimp [δ]
    calc s * ε / Real.sqrt (ε ^ (3 / 2 : ℝ))
        = s * (ε ^ (1 : ℝ) / (ε ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_one, mul_div_assoc]
      _ = s * (ε ^ (1 : ℝ) / ε ^ (3 / 4 : ℝ)) := by
            rw [← Real.rpow_mul hε.le]; norm_num
      _ = s * ε ^ ((1 : ℝ) - 3 / 4) := by rw [← Real.rpow_sub hε]
      _ = s * ε ^ (1 / 4 : ℝ) := by norm_num
  have hδ_div_eq : ∀ {ε : ℝ}, 0 < ε → δ ε / ε = ε ^ (1 / 2 : ℝ) := fun {ε} hε ↦ by
    dsimp [δ]
    calc ε ^ (3 / 2 : ℝ) / ε = ε ^ (3 / 2 : ℝ) / ε ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ε ^ ((3 / 2 : ℝ) - 1) := by rw [← Real.rpow_sub hε]
      _ = ε ^ (1 / 2 : ℝ) := by norm_num
  have hε_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hδ_o_ε : Tendsto (fun ε : ℝ ↦ δ ε / ε) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt (x := 0)
      have ht := hc.tendsto
      rw [Real.zero_rpow (by norm_num)] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    exact hpow.congr' (eventually_nhdsWithin_of_forall fun _ hε ↦ (hδ_div_eq hε).symm)
  have hc_lim : Tendsto (fun ε : ℝ ↦ s * ε / Real.sqrt (δ ε)) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun ε : ℝ ↦ s * ε ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt (x := 0)
      have ht := hc.tendsto
      rw [Real.zero_rpow (by norm_num)] at ht
      simpa using (ht.mono_left nhdsWithin_le_nhds).const_mul s
    exact hpow.congr' (eventually_nhdsWithin_of_forall fun _ hε ↦ (hratio_eq hε).symm)
  have hwf_sq : (weakFrictionCrit σ uᵣ s) ^ 2 = 4 * |saddleAlphaRight σ uᵣ s| := by
    have hα_abs : |saddleAlphaRight σ uᵣ s| = s ^ 2 - deriv σ uᵣ := by
      rw [abs_of_neg hLax.saddleAlphaRight_neg, saddleAlphaRight_apply]; ring
    rw [hα_abs]; exact sq_weakFrictionCrit hLax.deriv_right_lt_sq.le
  let c_cap : ℝ := min c₀ (weakFrictionCrit σ uᵣ s)
  have hc_cap : 0 < c_cap := lt_min hc₀.1 (weakFrictionCrit_pos hLax)
  let ε₀ : ℝ := min 1 ((c_cap / (2 * s)) ^ (4 : ℕ))
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (pow_pos (div_pos hc_cap (mul_pos two_pos hs_pos)) 4)
  have hsmall : ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ → s * ε / Real.sqrt (δ ε) < c₀ := fun {ε} hε ↦ by
    have hε_lt : ε < (c_cap / (2 * s)) ^ (4 : ℕ) := hε.2.trans_le (min_le_right _ _)
    have hrt4 : ε ^ (1 / 4 : ℝ) < c_cap / (2 * s) := by
      rw [← Real.rpow_natCast (c_cap / (2 * s)) 4] at hε_lt
      have h1 := Real.rpow_lt_rpow hε.1.le hε_lt (by norm_num : (0 : ℝ) < 1 / 4)
      rw [← Real.rpow_mul (div_pos hc_cap (mul_pos two_pos hs_pos)).le] at h1
      norm_num at h1; exact h1
    rw [hratio_eq hε.1]
    calc s * ε ^ (1 / 4 : ℝ) < s * (c_cap / (2 * s)) := mul_lt_mul_of_pos_left hrt4 hs_pos
      _ = (s / s) * (c_cap / 2) := by ring
      _ = c_cap / 2 := by rw [div_self hs_pos.ne', one_mul]
      _ < c₀ := lt_of_lt_of_le (half_lt_self hc_cap) (min_le_left _ _)
  let chooseM (ε : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
    if h : 0 < ε then
      let ex := henv_m h (hδ_pos h)
      (ex.choose, ex.choose_spec.choose)
    else (0, 0)
  let u_m : ℝ → ℝ → ℝ := fun ε ↦ (chooseM ε).1
  let v_m : ℝ → ℝ → ℝ := fun ε ↦ (chooseM ε).2
  have hm_prop : ∀ {ε : ℝ}, 0 < ε →
      IsElasticityTravelingWave σ ε (δ ε) s uₗ vₗ uᵣ vᵣ (u_m ε) (v_m ε) ∧
      (∀ τ, u_m ε τ ∈ Ioo uₗ u_s) ∧ (∀ τ, v_m ε τ = vₗ - s * (u_m ε τ - uₗ)) ∧
      u_m ε 0 = (uₗ + uᵣ) / 2 ∧ (∀ τ ≤ 0, u_m ε τ ≤ (uₗ + uᵣ) / 2) ∧
      (∀ τ ≤ 0, 0 < deriv (u_m ε) τ) ∧
      (0 < min (s * (ε / δ ε)) (1 / (s * ε))) ∧
      (∀ x t : ℝ,
        |u_m ε ((x - s * t) / Real.sqrt (δ ε)) - elShockWave uₗ uᵣ s x t| ≤
          if x < s * t then C_m * Real.exp (kₗ_m * min (s * (ε / δ ε)) (1 / (s * ε)) * (x - s * t))
          else C_m * Real.exp (-kᵣ_m * min (s * (ε / δ ε)) (1 / (s * ε)) * (x - s * t))) ∧
      (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
        ∫ x in a..b, |u_m ε ((x - s * t) / Real.sqrt (δ ε)) - elShockWave uₗ uᵣ s x t| ^ p ≤
          C_m ^ p * (1 / (p * kₗ_m * min (s * (ε / δ ε)) (1 / (s * ε))) +
            1 / (p * kᵣ_m * min (s * (ε / δ ε)) (1 / (s * ε))))) := fun {ε} hε ↦ by
    have hs := (henv_m hε (hδ_pos hε)).choose_spec.choose_spec
    have hch : chooseM ε =
        ((henv_m hε (hδ_pos hε)).choose, (henv_m hε (hδ_pos hε)).choose_spec.choose) := by
      simp only [chooseM, hε, ↓reduceDIte]
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    simp only [u_m, v_m, hch]
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
      fun {p a b t} hp hab ↦ (hs.2.2.2.2.2.2.2.2.2.2 hp hab).1⟩
  let C : ℝ := max C_m C_f
  let kₗ : ℝ := min kₗ_m kₗ_f
  let kᵣ : ℝ := min kᵣ_m kᵣ_f
  have hC : 0 < C := lt_of_lt_of_le hC_m (le_max_left _ _)
  have hkₗ : 0 < kₗ := lt_min hkₗ_m hkₗ_f
  have hkᵣ : 0 < kᵣ := lt_min hkᵣ_m hkᵣ_f
  have hε_pos_f : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hδ_pos_f : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < δ ε := hε_pos_f.mono fun _ h ↦ hδ_pos h
  have hcc₀_f : ∀ᶠ ε : ℝ in 𝓝[>] 0, s * ε / Real.sqrt (δ ε) < c₀ :=
    hc_lim.eventually (Iio_mem_nhds hc₀.1)
  have hm_lim := elasticity_twoShock_midpoint_convergence_of_family isOpen_Ioi (convex_Ioi 0) hsub
    hσ hlu hrh hLax hsE hoE hpos_s hε_pos_f hδ_pos_f hε_lim hδ_o_ε
    (hε_pos_f.mono fun _ h ↦ (hm_prop h).1)
    (hε_pos_f.mono fun _ h ↦ by
      rintro _ ⟨τ, rfl⟩; exact hsub (Ioo_subset_Icc_self ((hm_prop h).2.1 τ)))
    (hε_pos_f.mono fun _ h ↦ (hm_prop h).2.2.2.1)
    (hε_pos_f.mono fun _ h ↦ (hm_prop h).2.2.2.2.1)
    (hε_pos_f.mono fun _ h ↦ (hm_prop h).2.2.2.2.2.1)
  have hf_lim := hfm_lim hε_pos_f hδ_pos_f hcc₀_f hε_lim hδ_o_ε
  refine ⟨hwE, ε₀, C, kₗ, kᵣ, fun ε ↦ u_m ε, fun ε ↦ v_m ε, fun ε ↦ u_f ε (δ ε),
      fun ε ↦ v_f ε (δ ε), hε₀, hC, hkₗ, hkᵣ, fun ε hε ↦ ?_, fun x t hne ↦ ?_,
      fun {p a b t} hp hab ↦ ?_⟩
  · have hcc₀ := hsmall hε
    have hm := hm_prop hε.1
    have hf := hfm_pt hε.1 (hδ_pos hε.1) hcc₀
    have hunder : (s * ε / Real.sqrt (δ ε)) ^ 2 < 4 * |saddleAlphaRight σ uᵣ s| := by
      rw [← hwf_sq]
      exact (sq_lt_sq₀ (div_pos (mul_pos hs_pos hε.1)
        (Real.sqrt_pos.mpr (hδ_pos hε.1))).le (weakFrictionCrit_pos hLax).le).mpr
        (hcc₀.trans hc₀.2)
    have hosc_m := oscillatory_tail_travelingWave_twoShock isOpen_Ioi (by norm_num [uₗ])
      (by norm_num [uᵣ]) hσ hlu hLax hm.1 hunder
    let hR : ℝ := min (s * (ε / δ ε)) (1 / (s * ε))
    have hR_pos : 0 < hR := hm.2.2.2.2.2.2.1
    have hpt_bd : ∀ x t : ℝ,
        |u_m ε ((x - s * t) / Real.sqrt (δ ε)) - elShockWave uₗ uᵣ s x t| ≤
          (if x < s * t then C * Real.exp (kₗ * hR * (x - s * t))
          else C * Real.exp (-kᵣ * hR * (x - s * t))) ∧
        |u_f ε (δ ε) ((x - s * t) / Real.sqrt (δ ε)) - elShockWave uₗ uᵣ s x t| ≤
          (if x < s * t then C * Real.exp (kₗ * hR * (x - s * t))
          else C * Real.exp (-kᵣ * hR * (x - s * t))) := fun x t ↦ by
      have hm_x := hm.2.2.2.2.2.2.2.1 x t
      have hf_x := hf.2.2.2.2.2.2.2.2.2.1 x t
      split_ifs at hm_x hf_x ⊢ with hlt
      · have hexp_m : kₗ_m * hR * (x - s * t) ≤ kₗ * hR * (x - s * t) := by
          have := mul_le_mul_of_nonpos_right
            (mul_le_mul_of_nonneg_right (min_le_left kₗ_m kₗ_f) hR_pos.le) (sub_neg.mpr hlt).le
          linarith
        have hexp_f : kₗ_f * hR * (x - s * t) ≤ kₗ * hR * (x - s * t) := by
          have := mul_le_mul_of_nonpos_right
            (mul_le_mul_of_nonneg_right (min_le_right kₗ_m kₗ_f) hR_pos.le) (sub_neg.mpr hlt).le
          linarith
        exact ⟨hm_x.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hexp_m)
            (Real.exp_pos _).le hC.le),
          hf_x.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr hexp_f)
            (Real.exp_pos _).le hC.le)⟩
      · have hexp_m : -kᵣ_m * hR * (x - s * t) ≤ -kᵣ * hR * (x - s * t) := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_left kᵣ_m kᵣ_f) hR_pos.le)
            (sub_nonneg.mpr (not_lt.mp hlt))
          linarith
        have hexp_f : -kᵣ_f * hR * (x - s * t) ≤ -kᵣ * hR * (x - s * t) := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_right kᵣ_m kᵣ_f) hR_pos.le)
            (sub_nonneg.mpr (not_lt.mp hlt))
          linarith
        exact ⟨hm_x.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hexp_m)
            (Real.exp_pos _).le hC.le),
          hf_x.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr hexp_f)
            (Real.exp_pos _).le hC.le)⟩
    have hlp_bd : ∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
        ∫ x in a..b, |u_m ε ((x - s * t) / Real.sqrt (δ ε)) - elShockWave uₗ uᵣ s x t| ^ p ≤
          C ^ p * (1 / (p * kₗ * hR) + 1 / (p * kᵣ * hR)) ∧
        ∫ x in a..b, |u_f ε (δ ε) ((x - s * t) / Real.sqrt (δ ε)) - elShockWave uₗ uᵣ s x t| ^ p ≤
          C ^ p * (1 / (p * kₗ * hR) + 1 / (p * kᵣ * hR)) := fun {p a b t} hp hab ↦ by
      have hp_pos : 0 < p := zero_lt_one.trans_le hp
      have hm_lp := hm.2.2.2.2.2.2.2.2 (t := t) hp hab
      have hf_lp := (hf.2.2.2.2.2.2.2.2.2.2.2 (t := t) hp hab).1
      have hrate_m : 1 / (p * kₗ_m * hR) + 1 / (p * kᵣ_m * hR) ≤
          1 / (p * kₗ * hR) + 1 / (p * kᵣ * hR) := add_le_add
        (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hp_pos.le)
            hR_pos.le))
        (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hp_pos.le)
            hR_pos.le))
      have hrate_f : 1 / (p * kₗ_f * hR) + 1 / (p * kᵣ_f * hR) ≤
          1 / (p * kₗ * hR) + 1 / (p * kᵣ * hR) := add_le_add
        (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hp_pos.le)
            hR_pos.le))
        (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hp_pos.le)
            hR_pos.le))
      exact ⟨hm_lp.trans (mul_le_mul (Real.rpow_le_rpow hC_m.le (le_max_left _ _) hp_pos.le)
          hrate_m (by positivity) (Real.rpow_nonneg hC.le p)),
        hf_lp.trans (mul_le_mul (Real.rpow_le_rpow hC_f.le (le_max_right _ _) hp_pos.le)
          hrate_f (by positivity) (Real.rpow_nonneg hC.le p))⟩
    exact ⟨hm.1, hf.1, hm.2.2.2.1, hm.2.2.2.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1.1, hf.2.2.2.2.2.1,
      hosc_m, hf.2.2.2.2.2.2.2.1, hR_pos, hpt_bd, hlp_bd⟩
  · exact ⟨(hm_lim.1 x t hne).1, (hm_lim.1 x t hne).2,
      (hf_lim.1 x t hne).1, (hf_lim.1 x t hne).2⟩
  · exact ⟨(hm_lim.2 hp hab).1, (hm_lim.2 hp hab).2,
      (hf_lim.2 hp hab).1, (hf_lim.2 hp hab).2⟩

end ElasticityShockConvergence

end Papers.arxiv_2301_00197
