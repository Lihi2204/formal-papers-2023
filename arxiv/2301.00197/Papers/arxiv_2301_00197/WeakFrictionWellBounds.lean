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

public import Papers.arxiv_2301_00197.WeakFrictionDecay

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bistable Potential Well Bounds and Continuous-Time Virial Lyapunov Decay

Establishes the convex-well quadratic potential/force bounds and all-`c > 0` continuous-time
virial Lyapunov exponential decay used by the small-energy and Proposition 6 (`propsize`)
envelope estimates in Section 3.2 (`mod-disp.tex` lines 1117–1179):

1. Time-reversal symmetry `isDampedSecondOrderSolution_rev_iff` and energy-drop bounds.
2. Sub-interval potential monotonicity, level sub-intervals, and quadratic upper/lower bounds
   `subinterval_potential_and_force_bounds` on arbitrary `[a, b] ⊆ (uₗ, u_s)`.
3. Continuous-time virial Lyapunov decay `virial_lyapunov_exp_decay` with rate
   `O(min c (1 / max c 1))` for every `c > 0`.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_00197

/-! ### 1. Elementary Calculus, Time-Reversal, and Convex-Subinterval Helpers -/

/-- Time-reversal symmetry `τ ↦ -τ` conjugates `u'' + c u' + φ(u) = 0` to
`w'' - c w' + φ(w) = 0`. -/
theorem isDampedSecondOrderSolution_rev_iff {φ : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ} :
    ODE.IsDampedSecondOrderSolution φ (-c) (fun τ ↦ u (-τ)) ↔
      ODE.IsDampedSecondOrderSolution φ c u := by
  have fwd : ∀ (d : ℝ) (v : ℝ → ℝ), ODE.IsDampedSecondOrderSolution φ d v →
      ODE.IsDampedSecondOrderSolution φ (-d) (fun τ ↦ v (-τ)) := fun d v hv ↦ by
    have hd1 : ∀ τ, HasDerivAt (fun z ↦ v (-z)) (-deriv v (-τ)) τ := fun τ ↦
      ((hv.hasDerivAt (-τ)).comp τ (hasDerivAt_id τ).neg).congr_deriv (by ring)
    have hdeq : deriv (fun z ↦ v (-z)) = fun z ↦ -deriv v (-z) := funext fun z ↦ (hd1 z).deriv
    intro τ; refine ⟨(hd1 τ).congr_deriv (hd1 τ).deriv.symm, ?_⟩
    rw [hdeq]
    exact (((hv.hasDerivAt_deriv (-τ)).comp τ (hasDerivAt_id τ).neg).neg).congr_deriv (by ring)
  exact ⟨fun h ↦ by simpa only [neg_neg] using fwd (-c) (fun τ ↦ u (-τ)) h, fwd c u⟩

/-- Derivative identity under time reversal `τ ↦ -τ`. -/
theorem deriv_neg_time_eq {v : ℝ → ℝ} (hv : Differentiable ℝ v) :
    deriv (fun τ ↦ v (-τ)) = fun τ ↦ -deriv v (-τ) := funext fun τ ↦
  (((hv (-τ)).hasDerivAt.comp τ (hasDerivAt_id τ).neg).congr_deriv (by ring)).deriv

/-- Derivative identity under time translation `τ ↦ τ + a`. -/
theorem deriv_translate_eq_env {v : ℝ → ℝ} (hv : Differentiable ℝ v) (a : ℝ) :
    deriv (fun τ ↦ v (τ + a)) = fun τ ↦ deriv v (τ + a) := funext fun τ ↦ by
  simpa [Function.comp_def] using
    ((hv (τ + a)).hasDerivAt.comp τ ((hasDerivAt_id τ).add_const a)).deriv

/-- Energy dissipation over any compact sub-interval `[a, b] ⊆ (-∞, 0]` along a bistable
heteroclinic solution. -/
theorem bistableEnergy_drop_from_atBot_sub {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c : ℝ}
    {u_c : ℝ → ℝ} (a b : ℝ) (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U)
    (hφ : ContDiffOn ℝ 1 φ U) (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : 0 < c)
    (hu : ODE.IsDampedSecondOrderSolution φ c u_c) (hu_mem : ∀ τ, u_c τ ∈ Ioo uₗ u_s)
    (hbot : Tendsto u_c atBot (𝓝 uₗ)) (htop : Tendsto u_c atTop (𝓝 uᵣ))
    (hab : a ≤ b) (hb0 : b ≤ 0) :
    c * ∫ t in a..b, (deriv u_c t) ^ 2 ≤
      bistableMaxEnergy φ uₗ uᵣ - bistableEnergy φ uᵣ (u_c 0) (deriv u_c 0) := by
  obtain ⟨_, _, _, _, _, _, hE_bot, _⟩ := bistable_heteroclinic_confinement_and_limits
    hU_open hU_sub hφ h hc hu (fun τ ↦ Ioo_subset_Icc_self (hu_mem τ)) hbot htop
  have hlim : Tendsto (fun R ↦ c * ∫ t in (-R)..0, (deriv u_c t) ^ 2) atTop
      (𝓝 (bistableMaxEnergy φ uₗ uᵣ - bistableEnergy φ uᵣ (u_c 0) (deriv u_c 0))) := by
    refine ((hE_bot.comp tendsto_neg_atTop_atBot).sub tendsto_const_nhds).congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun R _ ↦ ?_)
    have hsub := bistableEnergy_sub_eq_on hU_open hU_sub hφ.continuousOn h.lt_mid.le
      h.lt_barrier.le (hu.on (uIcc (-R) 0)) (fun t _ ↦ Ioo_subset_Icc_self (hu_mem t))
    dsimp only [Function.comp_def]; linarith
  have hsq : Continuous (fun t ↦ (deriv u_c t) ^ 2) := hu.continuous_deriv.pow 2
  refine ge_of_tendsto hlim (eventually_ge_atTop (-a) |>.mono fun R hR ↦ ?_)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hsq.intervalIntegrable (μ := volume) (-R) a) (hsq.intervalIntegrable (μ := volume) a b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hsq.intervalIntegrable (μ := volume) (-R) b) (hsq.intervalIntegrable (μ := volume) b 0)
  have hnn1 := intervalIntegral.integral_nonneg (μ := volume) (a := -R) (b := a)
    (by linarith) fun t _ ↦ sq_nonneg (deriv u_c t)
  have hnn2 := intervalIntegral.integral_nonneg (μ := volume) (a := b) (b := 0)
    hb0 fun t _ ↦ sq_nonneg (deriv u_c t)
  have hnn_ab : 0 ≤ ∫ t in a..b, (deriv u_c t) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg (deriv u_c t)
  nlinarith [hc, h1, h2, hnn1, hnn2, hnn_ab]

/-- Cauchy–Schwarz lower bound on `∫_a^b (u')^2` in terms of `(u b - u a)^2 / (b - a)`. -/
theorem integral_sq_deriv_ge_div_sub_env {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (deriv u t) t) (hdu_cont : ContinuousOn (deriv u) (Icc a b)) :
    (u b - u a) ^ 2 / (b - a) ≤ ∫ t in a..b, (deriv u t) ^ 2 := by
  let A := (u b - u a) / (b - a)
  have hdu_u : ContinuousOn (deriv u) (uIcc a b) := by rwa [uIcc_of_le hab.le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hu t (uIcc_of_le hab.le ▸ ht)) hdu_u.intervalIntegrable
  have hnn : 0 ≤ ∫ t in a..b, (deriv u t - A) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun t _ ↦ sq_nonneg (deriv u t - A)
  have hi1 : IntervalIntegrable (fun t ↦ (deriv u t) ^ 2) volume a b :=
    (hdu_u.pow 2).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t ↦ 2 * A * deriv u t) volume a b :=
    (hdu_u.intervalIntegrable (μ := volume)).const_mul (2 * A)
  rw [show (fun t ↦ (deriv u t - A) ^ 2) = fun t ↦ (deriv u t) ^ 2 - 2 * A * deriv u t + A ^ 2 by
      funext _; ring, intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, hftc,
    intervalIntegral.integral_const, smul_eq_mul] at hnn
  have heq : 2 * A * (u b - u a) - (b - a) * A ^ 2 = (u b - u a) ^ 2 / (b - a) := by
    dsimp [A]; field_simp [(sub_pos.mpr hab).ne']; ring
  linarith

/-- Continuity of `bistablePotential φ uᵣ` on `[uₗ, u_s]`. -/
theorem continuousOn_bistablePotential {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hφ : ContinuousOn φ (Icc uₗ u_s)) :
    ContinuousOn (bistablePotential φ uᵣ) (Icc uₗ u_s) := by
  have hσ_cont : ContinuousOn (phiStress φ uₗ uᵣ) (Icc uₗ u_s) := by
    rw [phiStress_def]
    exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub
      (hφ.sub continuousOn_const)
  have hc := continuous_twPotential_of_continuousOn (σ := phiStress φ uₗ uᵣ)
    (uₗ := uₗ) (s := phiSpeed φ uᵣ) (convex_Icc uₗ u_s) ⟨h.lt_mid.le, h.lt_barrier.le⟩ hσ_cont
  exact hc.congr fun x _ ↦ (twPotential_phiStress h.left_zero uᵣ x).symm

/-- Strict antitone monotonicity of `bistablePotential φ uᵣ` on `[uₗ, uᵣ]`. -/
theorem strictAntiOn_bistablePotential_left_env {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hφ : ContinuousOn φ (Icc uₗ u_s)) :
    StrictAntiOn (bistablePotential φ uᵣ) (Icc uₗ uᵣ) := fun x hx y hy hxy ↦ by
  obtain ⟨_, _, hsE, _, _⟩ := h.elasticity_embedding
  have hσ_cont : ContinuousOn (phiStress φ uₗ uᵣ) (Icc uₗ uᵣ) := by
    rw [phiStress_def]
    exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub
      ((hφ.mono (Icc_subset_Icc_right h.lt_barrier.le)).sub continuousOn_const)
  have hst := strictAntiOn_twPotential_left h.lt_mid hsE hσ_cont hx hy hxy
  rwa [twPotential_phiStress h.left_zero, twPotential_phiStress h.left_zero] at hst

/-- Strict monotonicity of `bistablePotential φ uᵣ` on `[uᵣ, u_s]`. -/
theorem strictMonoOn_bistablePotential_right_env {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hφ : ContinuousOn φ (Icc uₗ u_s)) :
    StrictMonoOn (bistablePotential φ uᵣ) (Icc uᵣ u_s) := fun x hx y hy hxy ↦ by
  obtain ⟨hrh, _, _, hoE, _⟩ := h.elasticity_embedding
  have hσ_cont : ContinuousOn (phiStress φ uₗ uᵣ) (Icc uᵣ u_s) := by
    rw [phiStress_def]
    exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub
      ((hφ.mono (Icc_subset_Icc_left h.lt_mid.le)).sub continuousOn_const)
  have hst := strictMonoOn_twPotential_right hoE hrh hσ_cont hx hy hxy
  rwa [twPotential_phiStress h.left_zero, twPotential_phiStress h.left_zero] at hst

/-- Sub-level sets of `bistablePotential φ uᵣ` inside `[uₗ, u_s]` are trapped inside
`[uᵣ - α, uᵣ + β]`. -/
theorem mem_Icc_well_of_bistablePotential_le_env {φ : ℝ → ℝ} {uₗ uᵣ u_s α β E_w u : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hφ : ContinuousOn φ (Icc uₗ u_s))
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hα_lo : uₗ ≤ uᵣ - α) (hβ_hi : uᵣ + β ≤ u_s)
    (hΦα : bistablePotential φ uᵣ (uᵣ - α) = E_w)
    (hΦβ : bistablePotential φ uᵣ (uᵣ + β) = E_w)
    (hu : u ∈ Icc uₗ u_s) (hΦu : bistablePotential φ uᵣ u ≤ E_w) :
    u ∈ Icc (uᵣ - α) (uᵣ + β) := by
  refine ⟨by_contra fun hlt ↦ ?_, by_contra fun hgt ↦ ?_⟩
  · push Not at hlt
    have hlt_r : u < uᵣ := hlt.trans (by linarith [hα_pos])
    have hs := strictAntiOn_bistablePotential_left_env h hφ ⟨hu.1, hlt_r.le⟩
      ⟨hα_lo, by linarith [hα_pos]⟩ hlt
    linarith
  · push Not at hgt
    have hgt_r : uᵣ < u := (by linarith [hβ_pos] : uᵣ < uᵣ + β).trans hgt
    have hs := strictMonoOn_bistablePotential_right_env h hφ ⟨by linarith [hβ_pos], hβ_hi⟩
      ⟨hgt_r.le, hu.2⟩ hgt
    linarith

/-- Any sub-barrier energy level `E_w ∈ (0, E_max)` determines a trapping sub-interval
`[a, b] ⊆ (uₗ, u_s)` enclosing `uᵣ`. -/
theorem exists_level_subinterval_of_energy {φ : ℝ → ℝ} {uₗ uᵣ u_s E_w : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hφ : ContinuousOn φ (Icc uₗ u_s))
    (hEw : E_w ∈ Ioo 0 (bistableMaxEnergy φ uₗ uᵣ)) :
    ∃ a b : ℝ, uₗ < a ∧ a < uᵣ ∧ uᵣ < b ∧ b < u_s ∧
      bistablePotential φ uᵣ a = E_w ∧ bistablePotential φ uᵣ b = E_w ∧
      ∀ u ∈ Icc uₗ u_s, bistablePotential φ uᵣ u ≤ E_w → u ∈ Icc a b := by
  have hΦ_cont := continuousOn_bistablePotential h hφ
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Ioo' h.lt_mid.le
    (hΦ_cont.mono (Icc_subset_Icc_right h.lt_barrier.le))
    (by rw [bistablePotential_right, ← bistableMaxEnergy_apply]; exact hEw)
  obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Ioo h.lt_barrier.le
    (hΦ_cont.mono (Icc_subset_Icc_left h.lt_mid.le))
    (by rw [bistablePotential_right, bistablePotential_barrier_eq h]; exact hEw)
  refine ⟨a, b, ha_mem.1, ha_mem.2, hb_mem.1, hb_mem.2, ha_eq, hb_eq, fun u hu hΦu ↦ ?_⟩
  have hmem := mem_Icc_well_of_bistablePotential_le_env h hφ (α := uᵣ - a) (β := b - uᵣ)
    (sub_pos.mpr ha_mem.2) (sub_pos.mpr hb_mem.1)
    (by linarith [ha_mem.1]) (by linarith [hb_mem.2])
    (by simpa [sub_sub_cancel] using ha_eq) (by simpa [add_sub_cancel] using hb_eq) hu hΦu
  simpa [sub_sub_cancel, add_sub_cancel] using hmem

/-- Mean-value lower bound `m (u - uᵣ)^2 ≤ (u - uᵣ) φ(u)` when `m ≤ φ'` on `[a, b]`. -/
theorem force_mul_ge_on_convex_well {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s a b m : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (ha : uₗ ≤ a) (hau : a ≤ uᵣ) (hub : uᵣ ≤ b)
    (hb : b ≤ u_s) (hderiv : ∀ u ∈ Icc a b, m ≤ deriv φ u) :
    ∀ u ∈ Icc a b, m * (u - uᵣ) ^ 2 ≤ (u - uᵣ) * φ u := fun u hu ↦ by
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    hφ.continuousOn.mono ((Icc_subset_Icc ha hb).trans hU_sub)
  have hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ φ z := fun z hz ↦
    (hφ.differentiableOn one_ne_zero z (hU_sub ⟨ha.trans hz.1, hz.2.trans hb⟩)).differentiableAt
      (hU_open.mem_nhds (hU_sub ⟨ha.trans hz.1, hz.2.trans hb⟩))
  rcases lt_trichotomy u uᵣ with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hlt
      (hφ_cont.mono (Icc_subset_Icc hu.1 hub))
      fun z hz ↦ (hdiff z ⟨hu.1.trans hz.1.le, hz.2.le.trans hub⟩).hasDerivAt
    have hm_le := hderiv ξ ⟨hu.1.trans hξ.1.le, hξ.2.le.trans hub⟩
    have hφ_eq : φ u = deriv φ ξ * (u - uᵣ) := by
      have h1 := (div_eq_iff (sub_pos.mpr hlt).ne').mp hslope.symm
      rw [h.right_zero, zero_sub] at h1
      linarith
    rw [hφ_eq]; nlinarith [sq_nonneg (u - uᵣ)]
  · simp [h.right_zero]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hgt
      (hφ_cont.mono (Icc_subset_Icc hau hu.2))
      fun z hz ↦ (hdiff z ⟨hau.trans hz.1.le, hz.2.le.trans hu.2⟩).hasDerivAt
    have hm_le := hderiv ξ ⟨hau.trans hξ.1.le, hξ.2.le.trans hu.2⟩
    have hφ_eq : φ u = deriv φ ξ * (u - uᵣ) := by
      have h1 := (div_eq_iff (sub_ne_zero.mpr hgt.ne')).mp hslope.symm
      rwa [h.right_zero, sub_zero] at h1
    rw [hφ_eq]; nlinarith [sq_nonneg (u - uᵣ)]

/-- Uniform quadratic potential and restoring-force bounds on any strict sub-interval
`[a, b] ⊆ (uₗ, u_s)` enclosing `uᵣ`. -/
theorem subinterval_potential_and_force_bounds {φ : ℝ → ℝ} {U : Set ℝ}
    {uₗ uᵣ u_s a b : ℝ} (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (ha : uₗ < a) (hau : a < uᵣ) (hub : uᵣ < b)
    (hb : b < u_s) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      (∀ u ∈ Icc a b,
        (m / 2) * (u - uᵣ) ^ 2 ≤ bistablePotential φ uᵣ u ∧
        bistablePotential φ uᵣ u ≤ (M / 2) * (u - uᵣ) ^ 2 ∧
        m * (u - uᵣ) ^ 2 ≤ (u - uᵣ) * φ u) := by
  have hφ_cont : ContinuousOn φ (Icc uₗ u_s) := hφ.continuousOn.mono hU_sub
  obtain ⟨α₀, β₀, _, m₀, M₀, _, _, _, hm₀, _, _, _, _, _, _, hderiv₀, hquad₀⟩ :=
    exists_bistable_convex_well_params hU_open hU_sub hφ h
  let a₁ := max a (uᵣ - α₀); let b₁ := min b (uᵣ + β₀)
  have ha₁ : a₁ < uᵣ := max_lt hau (by linarith)
  have hb₁ : uᵣ < b₁ := lt_min hub (by linarith)
  have hsub₁ : Icc a₁ b₁ ⊆ Icc (uᵣ - α₀) (uᵣ + β₀) :=
    Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  have hforce₁ : ∀ u ∈ Icc a₁ b₁, m₀ * (u - uᵣ) ^ 2 ≤ (u - uᵣ) * φ u :=
    force_mul_ge_on_convex_well hU_open hU_sub hφ h (ha.le.trans (le_max_left _ _))
      ha₁.le hb₁.le ((min_le_left _ _).trans hb.le) fun u hu ↦ (hderiv₀ u (hsub₁ hu)).1
  have hΦ_cont := continuousOn_bistablePotential h hφ_cont
  have hψ_cont : ContinuousOn (fun u ↦ (u - uᵣ) * φ u) (Icc uₗ u_s) :=
    (continuousOn_id.sub continuousOn_const).mul hφ_cont
  have hpos_Φ : ∀ u ∈ Icc uₗ u_s, u ≠ uᵣ → 0 < bistablePotential φ uᵣ u := fun u hu hne ↦ by
    obtain ⟨_, h2, _⟩ := h.eq_zero_iff_and_potential_bounds hφ_cont
    rcases eq_or_lt_of_le hu.1 with rfl | h1
    · have hmax := bistableMaxEnergy_pos h hφ_cont
      rwa [bistableMaxEnergy_apply] at hmax
    · rcases eq_or_lt_of_le hu.2 with rfl | h2'
      · rw [bistablePotential_barrier_eq h]; exact bistableMaxEnergy_pos h hφ_cont
      · exact h2 u ⟨h1, h2'⟩ hne
  have hpos_ψ : ∀ u ∈ Ioo uₗ u_s, u ≠ uᵣ → 0 < (u - uᵣ) * φ u := fun u hu hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (h.neg_on_Ioo u ⟨hu.1, hlt⟩)
    · exact mul_pos (sub_pos.mpr hgt) (h.pos_on_Ioc u ⟨hgt, hu.2.le⟩)
  let R : ℝ := max (uᵣ - a) (b - uᵣ)
  have hR : 0 < R := lt_max_of_lt_left (sub_pos.mpr hau)
  let r₀ : ℝ := min (uᵣ - a₁) (b₁ - uᵣ)
  have hr₀ : 0 < r₀ := lt_min (sub_pos.mpr ha₁) (sub_pos.mpr hb₁)
  have hleft_bds : ∃ mL ML : ℝ, 0 < mL ∧ 0 ≤ ML ∧ ∀ u ∈ Icc a a₁,
      (mL / 2) * (u - uᵣ) ^ 2 ≤ bistablePotential φ uᵣ u ∧
      bistablePotential φ uᵣ u ≤ (ML / 2) * (u - uᵣ) ^ 2 ∧
      mL * (u - uᵣ) ^ 2 ≤ (u - uᵣ) * φ u := by
    obtain ⟨p₁, hp₁, hminΦ⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr (le_max_left a _)⟩
      (hΦ_cont.mono (Icc_subset_Icc ha.le (ha₁.le.trans h.lt_barrier.le)))
    obtain ⟨p₂, _, hmaxΦ⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr (le_max_left a _)⟩
      (hΦ_cont.mono (Icc_subset_Icc ha.le (ha₁.le.trans h.lt_barrier.le)))
    obtain ⟨p₃, hp₃, hminψ⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr (le_max_left a _)⟩
      (hψ_cont.mono (Icc_subset_Icc ha.le (ha₁.le.trans h.lt_barrier.le)))
    have hm1 : 0 < bistablePotential φ uᵣ p₁ :=
      hpos_Φ p₁ ⟨ha.le.trans hp₁.1, hp₁.2.trans (ha₁.le.trans h.lt_barrier.le)⟩
        (hp₁.2.trans_lt ha₁).ne
    have hm3 : 0 < (p₃ - uᵣ) * φ p₃ :=
      hpos_ψ p₃ ⟨ha.trans_le hp₃.1, (hp₃.2.trans_lt ha₁).trans h.lt_barrier⟩
        (hp₃.2.trans_lt ha₁).ne
    let mL := min (2 * bistablePotential φ uᵣ p₁ / R ^ 2) ((p₃ - uᵣ) * φ p₃ / R ^ 2)
    let ML := 2 * max (bistablePotential φ uᵣ p₂) 0 / r₀ ^ 2
    refine ⟨mL, ML, lt_min (by positivity) (by positivity), by positivity, fun u hu ↦ ?_⟩
    have hsq_ub : (u - uᵣ) ^ 2 ≤ R ^ 2 := by
      refine sq_le_sq.mpr ?_; rw [abs_of_pos hR]
      exact abs_le.mpr ⟨by linarith [hu.1, le_max_left (uᵣ - a) (b - uᵣ)],
        by linarith [hu.2, ha₁, hR]⟩
    have hsq_lb : r₀ ^ 2 ≤ (u - uᵣ) ^ 2 := by
      calc r₀ ^ 2 ≤ (uᵣ - u) ^ 2 :=
            sq_le_sq' (by linarith [hr₀, hu.2, ha₁])
              ((min_le_left _ _).trans (sub_le_sub_left hu.2 uᵣ))
        _ = (u - uᵣ) ^ 2 := by ring
    refine ⟨?_, ?_, ?_⟩
    · calc (mL / 2) * (u - uᵣ) ^ 2
          ≤ ((2 * bistablePotential φ uᵣ p₁ / R ^ 2) / 2) * R ^ 2 :=
            mul_le_mul (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two) hsq_ub
              (sq_nonneg _) (by positivity)
        _ = bistablePotential φ uᵣ p₁ := by field_simp [hR.ne']
        _ ≤ bistablePotential φ uᵣ u := hminΦ hu
    · calc bistablePotential φ uᵣ u
          ≤ max (bistablePotential φ uᵣ p₂) 0 := (hmaxΦ hu).trans (le_max_left _ _)
        _ = (ML / 2) * r₀ ^ 2 := by dsimp [ML]; field_simp [hr₀.ne']
        _ ≤ (ML / 2) * (u - uᵣ) ^ 2 := mul_le_mul_of_nonneg_left hsq_lb (by positivity)
    · calc mL * (u - uᵣ) ^ 2
          ≤ ((p₃ - uᵣ) * φ p₃ / R ^ 2) * R ^ 2 :=
            mul_le_mul (min_le_right _ _) hsq_ub (sq_nonneg _) (by positivity)
        _ = (p₃ - uᵣ) * φ p₃ := by field_simp [hR.ne']
        _ ≤ (u - uᵣ) * φ u := hminψ hu
  have hright_bds : ∃ mR MR : ℝ, 0 < mR ∧ 0 ≤ MR ∧ ∀ u ∈ Icc b₁ b,
      (mR / 2) * (u - uᵣ) ^ 2 ≤ bistablePotential φ uᵣ u ∧
      bistablePotential φ uᵣ u ≤ (MR / 2) * (u - uᵣ) ^ 2 ∧
      mR * (u - uᵣ) ^ 2 ≤ (u - uᵣ) * φ u := by
    obtain ⟨q₁, hq₁, hminΦ⟩ := isCompact_Icc.exists_isMinOn ⟨b, right_mem_Icc.mpr (min_le_left b _)⟩
      (hΦ_cont.mono (Icc_subset_Icc (h.lt_mid.le.trans hb₁.le) hb.le))
    obtain ⟨q₂, _, hmaxΦ⟩ := isCompact_Icc.exists_isMaxOn ⟨b, right_mem_Icc.mpr (min_le_left b _)⟩
      (hΦ_cont.mono (Icc_subset_Icc (h.lt_mid.le.trans hb₁.le) hb.le))
    obtain ⟨q₃, hq₃, hminψ⟩ := isCompact_Icc.exists_isMinOn ⟨b, right_mem_Icc.mpr (min_le_left b _)⟩
      (hψ_cont.mono (Icc_subset_Icc (h.lt_mid.le.trans hb₁.le) hb.le))
    have hm1 : 0 < bistablePotential φ uᵣ q₁ :=
      hpos_Φ q₁ ⟨h.lt_mid.le.trans (hb₁.le.trans hq₁.1), hq₁.2.trans hb.le⟩
        (hb₁.trans_le hq₁.1).ne'
    have hm3 : 0 < (q₃ - uᵣ) * φ q₃ :=
      hpos_ψ q₃ ⟨h.lt_mid.le.trans (hb₁.le.trans hq₃.1) |> fun _ ↦
        h.lt_mid.trans (hb₁.trans_le hq₃.1), hq₃.2.trans_lt hb⟩
        (hb₁.trans_le hq₃.1).ne'
    let mR := min (2 * bistablePotential φ uᵣ q₁ / R ^ 2) ((q₃ - uᵣ) * φ q₃ / R ^ 2)
    let MR := 2 * max (bistablePotential φ uᵣ q₂) 0 / r₀ ^ 2
    refine ⟨mR, MR, lt_min (by positivity) (by positivity), by positivity, fun u hu ↦ ?_⟩
    have hsq_ub : (u - uᵣ) ^ 2 ≤ R ^ 2 := by
      refine sq_le_sq.mpr ?_; rw [abs_of_pos hR]
      exact abs_le.mpr ⟨by linarith [hu.1, hb₁, hR],
        by linarith [hu.2, le_max_right (uᵣ - a) (b - uᵣ)]⟩
    have hsq_lb : r₀ ^ 2 ≤ (u - uᵣ) ^ 2 :=
      sq_le_sq' (by linarith [hr₀, hu.1, hb₁]) ((min_le_right _ _).trans (sub_le_sub_right hu.1 uᵣ))
    refine ⟨?_, ?_, ?_⟩
    · calc (mR / 2) * (u - uᵣ) ^ 2
          ≤ ((2 * bistablePotential φ uᵣ q₁ / R ^ 2) / 2) * R ^ 2 :=
            mul_le_mul (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two) hsq_ub
              (sq_nonneg _) (by positivity)
        _ = bistablePotential φ uᵣ q₁ := by field_simp [hR.ne']
        _ ≤ bistablePotential φ uᵣ u := hminΦ hu
    · calc bistablePotential φ uᵣ u
          ≤ max (bistablePotential φ uᵣ q₂) 0 := (hmaxΦ hu).trans (le_max_left _ _)
        _ = (MR / 2) * r₀ ^ 2 := by dsimp [MR]; field_simp [hr₀.ne']
        _ ≤ (MR / 2) * (u - uᵣ) ^ 2 := mul_le_mul_of_nonneg_left hsq_lb (by positivity)
    · calc mR * (u - uᵣ) ^ 2
          ≤ ((q₃ - uᵣ) * φ q₃ / R ^ 2) * R ^ 2 :=
            mul_le_mul (min_le_right _ _) hsq_ub (sq_nonneg _) (by positivity)
        _ = (q₃ - uᵣ) * φ q₃ := by field_simp [hR.ne']
        _ ≤ (u - uᵣ) * φ u := hminψ hu
  obtain ⟨mL, ML, hmL, _, hL⟩ := hleft_bds
  obtain ⟨mR, MR, hmR, _, hR⟩ := hright_bds
  let m := min m₀ (min mL mR)
  let M := max (max M₀ (max ML MR)) m
  refine ⟨m, M, lt_min hm₀ (lt_min hmL hmR), le_max_right _ _, fun u hu ↦ ?_⟩
  have hm_0 : m ≤ m₀ := min_le_left _ _
  have hm_L : m ≤ mL := (min_le_right _ _).trans (min_le_left _ _)
  have hm_R : m ≤ mR := (min_le_right _ _).trans (min_le_right _ _)
  have hM_0 : M₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM_L : ML ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hM_R : MR ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  rcases le_or_gt u a₁ with hua | hau1
  · obtain ⟨h1, h2, h3⟩ := hL u ⟨hu.1, hua⟩
    exact ⟨(mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm_L zero_le_two)
        (sq_nonneg _)).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM_L zero_le_two)
        (sq_nonneg _)),
      (mul_le_mul_of_nonneg_right hm_L (sq_nonneg _)).trans h3⟩
  · rcases le_or_gt b₁ u with hbu | hub1
    · obtain ⟨h1, h2, h3⟩ := hR u ⟨hbu, hu.2⟩
      exact ⟨(mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm_R zero_le_two)
          (sq_nonneg _)).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM_R zero_le_two)
          (sq_nonneg _)),
        (mul_le_mul_of_nonneg_right hm_R (sq_nonneg _)).trans h3⟩
    · have hu₁ : u ∈ Icc a₁ b₁ := ⟨hau1.le, hub1.le⟩
      obtain ⟨h1, h2⟩ := hquad₀ u (hsub₁ hu₁)
      exact ⟨(mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm_0 zero_le_two)
          (sq_nonneg _)).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM_0 zero_le_two)
          (sq_nonneg _)),
        (mul_le_mul_of_nonneg_right hm_0 (sq_nonneg _)).trans (hforce₁ u hu₁)⟩

/-! ### 2. Continuous-Time Virial Lyapunov Exponential Decay (All `c > 0`) -/

/-- Uniform continuous-time virial Lyapunov decay on any trapping sub-interval `[a, b] ⊆
(uₗ, u_s)` containing `uᵣ`, with exponential rate `O(min c (1 / max c 1))` across all `c > 0`. -/
theorem virial_lyapunov_exp_decay {φ : ℝ → ℝ} {U : Set ℝ}
    {uₗ uᵣ u_s a b m M : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hm : 0 < m) (hmM : m ≤ M)
    (ha : uₗ ≤ a) (hb : b ≤ u_s)
    (hquad : ∀ u ∈ Icc a b,
      (m / 2) * (u - uᵣ) ^ 2 ≤ bistablePotential φ uᵣ u ∧
      bistablePotential φ uᵣ u ≤ (M / 2) * (u - uᵣ) ^ 2 ∧
      m * (u - uᵣ) ^ 2 ≤ (u - uᵣ) * φ u) :
    ∃ κ > 0, ∀ {c τ₀ : ℝ} {u : ℝ → ℝ}, 0 < c →
      ODE.IsDampedSecondOrderSolution φ c u → (∀ τ ≥ τ₀, u τ ∈ Icc a b) →
      ∀ τ ≥ τ₀,
        bistableEnergy φ uᵣ (u τ) (deriv u τ) ≤
          3 * bistableEnergy φ uᵣ (u τ₀) (deriv u τ₀) *
            Real.exp (-κ * min c (1 / max c 1) * (τ - τ₀)) ∧
        |u τ - uᵣ| ≤
          Real.sqrt (6 * bistableEnergy φ uᵣ (u τ₀) (deriv u τ₀) / m) *
            Real.exp (-(κ / 2) * min c (1 / max c 1) * (τ - τ₀)) := by
  let α₀ : ℝ := min (1 / 2) (min (Real.sqrt m / 4) (m / 4))
  have hα₀ : 0 < α₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let κ : ℝ := (4 * m / (3 * M)) * α₀
  have hM : 0 < M := hm.trans_le hmM
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ, hκ, fun {c τ₀ u} hc hu hu_mem τ hτ ↦ ?_⟩
  let E : ℝ → ℝ := fun t ↦ bistableEnergy φ uᵣ (u t) (deriv u t)
  let z : ℝ → ℝ := fun t ↦ u t - uᵣ
  let w : ℝ → ℝ := deriv u
  let α : ℝ := min (c / 2) (min (Real.sqrt m / 4) (m / (4 * c)))
  have hα_pos : 0 < α := lt_min (half_pos hc) (lt_min (by positivity) (by positivity))
  have hα_le_c2 : α ≤ c / 2 := min_le_left _ _
  have hα_le_rm : α ≤ Real.sqrt m / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hα_le_mc : α ≤ m / (4 * c) := (min_le_right _ _).trans (min_le_right _ _)
  let V : ℝ → ℝ := fun t ↦ E t + α * (z t * w t + (c / 2) * (z t) ^ 2)
  let V' : ℝ → ℝ := fun t ↦ -c * (w t) ^ 2 + α * ((w t) ^ 2 - z t * φ (u t))
  have hE_nn_all : ∀ t ≥ τ₀, 0 ≤ E t := fun t ht ↦ by
    dsimp [E]; rw [bistableEnergy_apply]
    exact add_nonneg (div_nonneg (sq_nonneg _) zero_le_two)
      (bistablePotential_nonneg_of_mem_Icc h (hφ.continuousOn.mono hU_sub)
        (Icc_subset_Icc ha hb (hu_mem t ht)))
  have hV_bounds : ∀ t ≥ τ₀, (1 / 2) * E t ≤ V t ∧ V t ≤ (3 / 2) * E t := fun t ht ↦ by
    have hqt := hquad (u t) (hu_mem t ht)
    have hE_eq : E t = (w t) ^ 2 / 2 + bistablePotential φ uᵣ (u t) := bistableEnergy_apply _ _ _ _
    have hE_lb : (w t) ^ 2 / 2 + (m / 2) * (z t) ^ 2 ≤ E t := by dsimp [z]; linarith
    have hrm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
    have hzw_am : 2 * (Real.sqrt m * |z t| * |w t|) ≤ m * (z t) ^ 2 + (w t) ^ 2 := by
      have h1 : 0 ≤ (Real.sqrt m * |z t| - |w t|) ^ 2 := sq_nonneg _
      have h2 : (Real.sqrt m * |z t|) ^ 2 = m * (z t) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm.le, sq_abs]
      have h3 : (|w t|) ^ 2 = (w t) ^ 2 := sq_abs (w t)
      nlinarith
    have hzw_le : |z t * w t| ≤ E t / Real.sqrt m := by
      rw [abs_mul, le_div_iff₀ hrm_pos]
      have h_mul : |z t| * |w t| * Real.sqrt m = Real.sqrt m * |z t| * |w t| := by ring
      linarith
    have hcz_le : (c / 2) * (z t) ^ 2 ≤ (c / m) * E t := by
      have h1 : (m / 2) * (z t) ^ 2 ≤ E t := by linarith [sq_nonneg (w t)]
      calc (c / 2) * (z t) ^ 2 = (c / m) * ((m / 2) * (z t) ^ 2) := by field_simp [hm.ne']
        _ ≤ (c / m) * E t := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hE_nn : 0 ≤ E t := hE_nn_all t ht
    have hα_zw : α * |z t * w t| ≤ (1 / 4) * E t := by
      calc α * |z t * w t| ≤ α * (E t / Real.sqrt m) :=
            mul_le_mul_of_nonneg_left hzw_le hα_pos.le
        _ = (α / Real.sqrt m) * E t := by ring
        _ ≤ ((Real.sqrt m / 4) / Real.sqrt m) * E t := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hα_le_rm hrm_pos.le) hE_nn
        _ = (1 / 4) * E t := by field_simp [hrm_pos.ne']
    have hα_cz : α * ((c / 2) * (z t) ^ 2) ≤ (1 / 4) * E t :=
      (mul_le_mul_of_nonneg_left hcz_le hα_pos.le).trans (by
        calc α * ((c / m) * E t) = (α * (c / m)) * E t := by ring
          _ ≤ ((m / (4 * c)) * (c / m)) * E t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_le_mc (by positivity)) hE_nn
          _ = (1 / 4) * E t := by field_simp [hm.ne', hc.ne'])
    have habs_v : α * |z t * w t + (c / 2) * (z t) ^ 2| ≤ (1 / 2) * E t := by
      have htri : |z t * w t + (c / 2) * (z t) ^ 2| ≤ |z t * w t| + (c / 2) * (z t) ^ 2 :=
        (abs_add_le _ _).trans_eq
          (by rw [abs_of_nonneg (by positivity : 0 ≤ (c / 2) * (z t) ^ 2)])
      calc α * |z t * w t + (c / 2) * (z t) ^ 2|
          ≤ α * (|z t * w t| + (c / 2) * (z t) ^ 2) := mul_le_mul_of_nonneg_left htri hα_pos.le
        _ = α * |z t * w t| + α * ((c / 2) * (z t) ^ 2) := by ring
        _ ≤ (1 / 4) * E t + (1 / 4) * E t := add_le_add hα_zw hα_cz
        _ = (1 / 2) * E t := by ring
    rw [← abs_of_pos hα_pos, ← abs_mul] at habs_v
    have hlin_abs := abs_le.mp habs_v
    dsimp [V]; exact ⟨by linarith [hlin_abs.1], by linarith [hlin_abs.2]⟩
  have hV_has : ∀ t ∈ Ici τ₀, HasDerivAt V (V' t) t := fun t ht ↦ by
    have hu_in := Icc_subset_Icc ha hb (hu_mem t ht)
    have hdE := hasDerivAt_bistableEnergy_along_sol hU_open hU_sub hφ.continuousOn h.lt_mid.le
      h.lt_barrier.le (hu.on (Ici τ₀)) ht hu_in
    have hdz : HasDerivAt z (w t) t := (hu.hasDerivAt t).sub_const uᵣ
    have hdw : HasDerivAt w (-c * w t - φ (u t)) t := hu.hasDerivAt_deriv t
    have hvir : HasDerivAt (fun s ↦ z s * w s + (c / 2) * (z s) ^ 2)
        ((w t) ^ 2 - z t * φ (u t)) t :=
      ((hdz.mul hdw).add ((hdz.pow 2).const_mul (c / 2))).congr_deriv (by ring)
    exact hdE.add (hvir.const_mul α)
  have hV_cont : ContinuousOn V (Ici τ₀) := fun t ht ↦
    (hV_has t ht).continuousAt.continuousWithinAt
  have hV_dwithin : ∀ t ∈ Ici τ₀, HasDerivWithinAt V (V' t) (Ici t) t := fun t ht ↦
    (hV_has t ht).hasDerivWithinAt
  let rc := min c (1 / max c 1)
  have hrc_pos : 0 < rc :=
    lt_min hc (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
  have hrc_le_c : rc ≤ c := min_le_left _ _
  have hrc_le_1 : rc ≤ 1 := (min_le_right _ _).trans (div_le_self zero_le_one (le_max_right _ _))
  have hrc_le_inv : rc ≤ 1 / c :=
    (min_le_right _ _).trans (one_div_le_one_div_of_le hc (le_max_left _ _))
  have hα0_1 : α₀ ≤ 1 / 2 := min_le_left _ _
  have hα0_2 : α₀ ≤ Real.sqrt m / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hα0_3 : α₀ ≤ m / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hα_lb : α₀ * rc ≤ α := by
    refine le_min ?_ (le_min ?_ ?_)
    · calc α₀ * rc ≤ (1 / 2) * c := mul_le_mul hα0_1 hrc_le_c hrc_pos.le (by norm_num)
        _ = c / 2 := by ring
    · calc α₀ * rc ≤ (Real.sqrt m / 4) * 1 :=
            mul_le_mul hα0_2 hrc_le_1 hrc_pos.le (by positivity)
        _ = Real.sqrt m / 4 := mul_one _
    · calc α₀ * rc ≤ (m / 4) * (1 / c) :=
            mul_le_mul hα0_3 hrc_le_inv hrc_pos.le (by positivity)
        _ = m / (4 * c) := by ring
  have hV_dec : ∀ t ∈ Ici τ₀, V' t ≤ -(κ * rc) * V t := fun t ht ↦ by
    have hqt := hquad (u t) (hu_mem t ht)
    have hVt := hV_bounds t ht
    have hEt_ub : E t ≤ (w t) ^ 2 / 2 + (M / 2) * (z t) ^ 2 := by
      dsimp [E, z]; rw [bistableEnergy_apply]; linarith [hqt.2.1]
    have hVt_nn : 0 ≤ V t := by linarith [hVt.1, hE_nn_all t ht]
    let μ : ℝ := 2 * α * m / M
    have hμ_pos : 0 < μ := by positivity
    have hμ_le_c : μ ≤ c := by
      have h1 : 2 * α ≤ c := by linarith
      have h2 : m / M ≤ 1 := (div_le_one hM).mpr hmM
      calc μ = (2 * α) * (m / M) := by dsimp [μ]; ring
        _ ≤ c * 1 := mul_le_mul h1 h2 (by positivity) hc.le
        _ = c := mul_one c
    have hVp_E : V' t ≤ -μ * E t := by
      have hcw : α * (w t) ^ 2 ≤ (c / 2) * (w t) ^ 2 :=
        mul_le_mul_of_nonneg_right hα_le_c2 (sq_nonneg _)
      have hzf : α * (m * (z t) ^ 2) ≤ α * (z t * φ (u t)) :=
        mul_le_mul_of_nonneg_left hqt.2.2 hα_pos.le
      have h1 : V' t ≤ -(c / 2) * (w t) ^ 2 - α * (m * (z t) ^ 2) := by
        dsimp [V', z] at *; linarith [hcw, hzf]
      have h2 : μ * E t ≤ (c / 2) * (w t) ^ 2 + α * (m * (z t) ^ 2) := by
        calc μ * E t ≤ μ * ((w t) ^ 2 / 2 + (M / 2) * (z t) ^ 2) :=
              mul_le_mul_of_nonneg_left hEt_ub hμ_pos.le
          _ = (μ / 2) * (w t) ^ 2 + (μ * M / 2) * (z t) ^ 2 := by ring
          _ ≤ (c / 2) * (w t) ^ 2 + α * (m * (z t) ^ 2) := by
              have hw2 : (μ / 2) * (w t) ^ 2 ≤ (c / 2) * (w t) ^ 2 :=
                mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
              have heq : (μ * M / 2) * (z t) ^ 2 = α * (m * (z t) ^ 2) := by
                dsimp [μ]; field_simp [hM.ne']
              linarith
      linarith
    have hrate : κ * rc ≤ (2 / 3) * μ := by
      calc κ * rc = (4 * m / (3 * M)) * (α₀ * rc) := by dsimp [κ]; ring
        _ ≤ (4 * m / (3 * M)) * α := mul_le_mul_of_nonneg_left hα_lb (by positivity)
        _ = (2 / 3) * μ := by dsimp [μ]; ring
    have hkv : (κ * rc) * V t ≤ ((2 / 3) * μ) * ((3 / 2) * E t) :=
      mul_le_mul hrate hVt.2 hVt_nn (by positivity)
    have hmul : ((2 / 3) * μ) * ((3 / 2) * E t) = μ * E t := by ring
    linarith
  have hV_exp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_dwithin hV_dec hτ
  have hE_τ : (1 / 2) * E τ ≤ (3 / 2) * E τ₀ * Real.exp (-κ * rc * (τ - τ₀)) := by
    have h1 := (hV_bounds τ hτ).1
    have h2 := hV_exp.trans (mul_le_mul_of_nonneg_right (hV_bounds τ₀ le_rfl).2 (Real.exp_pos _).le)
    have heq : -(κ * rc) * (τ - τ₀) = -κ * rc * (τ - τ₀) := by ring
    rw [heq] at h2
    exact h1.trans h2
  have hE_decay : E τ ≤ 3 * E τ₀ * Real.exp (-κ * rc * (τ - τ₀)) := by linarith
  refine ⟨hE_decay, ?_⟩
  have hΦ_lb := (hquad (u τ) (hu_mem τ hτ)).1
  have hE_def : E τ = (w τ) ^ 2 / 2 + bistablePotential φ uᵣ (u τ) := bistableEnergy_apply _ _ _ _
  have hz_sq : (u τ - uᵣ) ^ 2 ≤ (6 * E τ₀ / m) * Real.exp (-κ * rc * (τ - τ₀)) := by
    have h1 : (m / 2) * (u τ - uᵣ) ^ 2 ≤ E τ := by linarith [sq_nonneg (w τ)]
    have h2 : (u τ - uᵣ) ^ 2 ≤ 2 * E τ / m := by
      rw [le_div_iff₀ hm]; linarith
    calc (u τ - uᵣ) ^ 2 ≤ 2 * E τ / m := h2
      _ ≤ 2 * (3 * E τ₀ * Real.exp (-κ * rc * (τ - τ₀))) / m :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE_decay zero_le_two) hm.le
      _ = (6 * E τ₀ / m) * Real.exp (-κ * rc * (τ - τ₀)) := by ring
  have hexp_sq : Real.exp (-κ * rc * (τ - τ₀)) =
      (Real.exp (-(κ / 2) * rc * (τ - τ₀))) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hE₀_nn : 0 ≤ E τ₀ := hE_nn_all τ₀ le_rfl
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt ((u τ - uᵣ) ^ 2)
      ≤ Real.sqrt ((6 * E τ₀ / m) * (Real.exp (-(κ / 2) * rc * (τ - τ₀))) ^ 2) :=
        Real.sqrt_le_sqrt (hexp_sq ▸ hz_sq)
    _ = Real.sqrt (6 * E τ₀ / m) * Real.sqrt ((Real.exp (-(κ / 2) * rc * (τ - τ₀))) ^ 2) :=
        Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (6 * E τ₀ / m) * Real.exp (-(κ / 2) * rc * (τ - τ₀)) := by
        rw [Real.sqrt_sq (Real.exp_pos _).le]

end Papers.arxiv_2301_00197
