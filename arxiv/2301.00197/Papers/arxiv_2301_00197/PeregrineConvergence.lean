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
public import Papers.arxiv_2301_00197.PeregrineProfile

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of Dissipative Peregrine–Boussinesq Undular Bores to Shallow-Water Shocks

Completes Section 5 of Bolbot–Mitsotakis–Tzavaras (`arXiv:2301.00197`, lines 1486–1548) on top
of `PeregrineProfile` and `WeakFrictionEnvelope` under standard Lean axioms:

1. `peregrine_twoShock_midpoint_convergence`: all-`ε, δ > 0` existence, uniqueness, uniform
   two-sided pointwise and `L^p_loc` shock-error bounds with moderate-dispersion rate
   `R_md = min ((1 / s) * (ε / δ)) (1 / ε)`, and `δ = o(ε)` strong convergence for right-moving
   waves (`s > 1`) in the reversed coordinate `τ = -(x - s t) / √(s δ)`.
2. `peregrine_twoShock_firstMax_convergence`: weak-friction `firstMax`-normalized
   (`0 < ε / √(s δ) < c₀`) existence, uniqueness, persistent underdamped oscillatory tail,
   uniform pointwise and `L^p_loc` bounds, and `δ = o(ε)` strong convergence.
3. `peregrine_left_convergence`: reflected `s < -1` left-moving convergence to
   `(elShockWave 0 (pbElevPlus (-s)) s x t, elShockWave 0 (-pbVelPlus (-s)) s x t)`.
4. `peregrine_fig_convergence_witness`: concrete Figure 6 (`fig:convergence`) witness at
   `s = 2`, `δ(ε) = ε ^ (3 / 2)` demonstrating underdamped oscillations together with pointwise
   and `L^p_loc` convergence of both midpoint and `firstMax` Peregrine traveling waves.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_00197

/-! ### 1. Reversed-Coordinate Bounds, Elevation Transfer, and `δ = o(ε)` Convergence Helpers -/

private lemma pb_barrier_Icc_subset {s : ℝ} (hs : 1 < s) : Icc 0 (pbBarrier s) ⊆ Iio s :=
  fun _ hu ↦ hu.2.trans_lt (pbBarrier_spec hs).1.2

private lemma pb_solution_confinement {ε δ s : ℝ} {η_p u_p : ℝ → ℝ}
    (hs : 1 < s) (hε : 0 < ε) (hδ : 0 < δ) (htw : IsPeregrineTravelingWave ε δ s η_p u_p) :
    (∀ τ, u_p τ ∈ Ioo 0 (pbBarrier s)) ∧ (∀ τ, η_p τ = -u_p τ / (s - u_p τ)) ∧
      ODE.IsDampedSecondOrderSolution (pbForce s) (ε / Real.sqrt (s * δ)) u_p ∧
      Tendsto u_p atBot (𝓝 0) ∧ Tendsto u_p atTop (𝓝 (pbVelPlus s)) := by
  obtain ⟨_, hη_eq, hode, hu_bot, hu_top⟩ := (isPeregrineTravelingWave_iff_ode hs hε hδ).mp htw
  obtain ⟨_, u₀, _, hu₀_Ioo, _, _, _, huniq⟩ := exists_unique_peregrine_travelingWave hs hε hδ
  obtain ⟨τ₀, hτ₀, _⟩ := huniq η_p u_p htw
  exact ⟨fun τ ↦ (hτ₀ τ).2 ▸ hu₀_Ioo (τ + τ₀), hη_eq, hode, hu_bot, hu_top⟩

private lemma pb_elev_transfer {s u : ℝ} (hs : 1 < s) (hu : u ∈ Ioo 0 (pbBarrier s)) :
    let M_η := s / ((s - pbBarrier s) * (s - pbVelPlus s))
    |u / (s - u) - 0| ≤ M_η * |u - 0| ∧
      |u / (s - u) - pbElevPlus s| ≤ M_η * |u - pbVelPlus s| := by
  intro M_η
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hd : 0 < s - pbBarrier s := sub_pos.mpr (pbBarrier_spec hs).1.2
  have hsu_pos : 0 < s - u := sub_pos.mpr (hu.2.trans (pbBarrier_spec hs).1.2)
  have hsu_ge : s - pbBarrier s ≤ s - u := by linarith only [hu.2]
  have hsup_pos : 0 < s - pbVelPlus s := sub_pos.mpr (pbVelPlus_lt_self s)
  have hup_pos : 0 < pbVelPlus s := pbVelPlus_pos hs
  have hM_ge : (s - pbBarrier s)⁻¹ ≤ M_η := by
    have h1 : (s - pbBarrier s)⁻¹ = (s - pbVelPlus s) / ((s - pbBarrier s) * (s - pbVelPlus s)) :=
      by field_simp [hd.ne', hsup_pos.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith only [hup_pos]) (mul_pos hd hsup_pos).le
  refine ⟨?_, ?_⟩
  · rw [sub_zero, sub_zero, abs_div, abs_of_pos hsu_pos, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right ((inv_anti₀ hd hsu_ge).trans hM_ge) (abs_nonneg u)
  · rw [pbElevPlus_apply]
    have hdiff : u / (s - u) - pbVelPlus s / (s - pbVelPlus s) =
        s * (u - pbVelPlus s) / ((s - u) * (s - pbVelPlus s)) := by
      field_simp [hsu_pos.ne', hsup_pos.ne']; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos hs0, abs_of_pos (mul_pos hsu_pos hsup_pos),
      show s * |u - pbVelPlus s| / ((s - u) * (s - pbVelPlus s)) =
        (s / ((s - u) * (s - pbVelPlus s))) * |u - pbVelPlus s| by ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hs0.le (mul_pos hd hsup_pos)
        (mul_le_mul_of_nonneg_right hsu_ge hsup_pos.le))
      (abs_nonneg _)

private lemma peregrine_rescaled_bounds_of_envelope {s ε δ C_u βₗ βᵣ μₗ μᵣ : ℝ}
    {η_p u_p : ℝ → ℝ} (hs : 1 < s) (hε : 0 < ε) (hδ : 0 < δ)
    (htw : IsPeregrineTravelingWave ε δ s η_p u_p)
    (hCu : 0 < C_u) (hμl : 0 < μₗ) (hμr : 0 < μᵣ)
    (hleft_u : ∀ τ ≤ 0, |u_p τ - 0| ≤ C_u * Real.exp (βₗ * τ))
    (hright_u : ∀ τ ≥ 0, |u_p τ - pbVelPlus s| ≤ C_u * Real.exp (-βᵣ * τ))
    (hμl_le : μₗ * Real.sqrt (s * δ) ≤ βᵣ) (hμr_le : μᵣ * Real.sqrt (s * δ) ≤ βₗ) :
    let C := max C_u (C_u * (s / ((s - pbBarrier s) * (s - pbVelPlus s))))
    let H : ℝ → ℝ → ℝ := fun t x ↦ -η_p (-(x - s * t) / Real.sqrt (s * δ))
    let U : ℝ → ℝ → ℝ := fun t x ↦ u_p (-(x - s * t) / Real.sqrt (s * δ))
    (∀ x t : ℝ,
      |H t x - elShockWave (pbElevPlus s) 0 s x t| ≤
        if x < s * t then C * Real.exp (μₗ * (x - s * t))
        else C * Real.exp (-μᵣ * (x - s * t))) ∧
    (∀ x t : ℝ,
      |U t x - elShockWave (pbVelPlus s) 0 s x t| ≤
        if x < s * t then C * Real.exp (μₗ * (x - s * t))
        else C * Real.exp (-μᵣ * (x - s * t))) ∧
    (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
      ∫ x in a..b, |H t x - elShockWave (pbElevPlus s) 0 s x t| ^ p ≤
        C ^ p * (1 / (p * μₗ) + 1 / (p * μᵣ)) ∧
      ∫ x in a..b, |U t x - elShockWave (pbVelPlus s) 0 s x t| ^ p ≤
        C ^ p * (1 / (p * μₗ) + 1 / (p * μᵣ))) := by
  intro C H U
  obtain ⟨hu_Ioo, hη_eq, hode, _, _⟩ := pb_solution_confinement hs hε hδ htw
  let r : ℝ := Real.sqrt (s * δ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos (zero_lt_one.trans hs) hδ)
  let u_rev : ℝ → ℝ := fun ξ ↦ u_p (-ξ)
  let eta_rev : ℝ → ℝ := fun ξ ↦ -η_p (-ξ)
  have hu_cont : Continuous u_rev := hode.continuous.comp continuous_neg
  have heta_eq_rev : eta_rev = fun ξ ↦ u_rev ξ / (s - u_rev ξ) := funext fun ξ ↦ by
    dsimp [eta_rev, u_rev]; rw [hη_eq (-ξ)]; ring
  have heta_cont : Continuous eta_rev := by
    rw [heta_eq_rev]
    exact hu_cont.div (continuous_const.sub hu_cont) fun ξ ↦
      sub_ne_zero.mpr ((hu_Ioo (-ξ)).2.trans (pbBarrier_spec hs).1.2).ne'
  have hC_pos : 0 < C := lt_of_lt_of_le hCu (le_max_left _ _)
  have hMC_le : s / ((s - pbBarrier s) * (s - pbVelPlus s)) * C_u ≤ C := by
    rw [mul_comm]; exact le_max_right _ _
  have hu_left : ∀ ξ ≤ 0, |u_rev ξ - pbVelPlus s| ≤ C * Real.exp ((μₗ * r) * ξ) := fun ξ hξ ↦ by
    have h1 := hright_u (-ξ) (neg_nonneg.mpr hξ)
    have h2 : -βᵣ * (-ξ) ≤ (μₗ * r) * ξ := by nlinarith only [hμl_le, hξ]
    exact h1.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr h2)
      (Real.exp_pos _).le hC_pos.le)
  have hu_right : ∀ ξ ≥ 0, |u_rev ξ - 0| ≤ C * Real.exp (-(μᵣ * r) * ξ) := fun ξ hξ ↦ by
    have h1 := hleft_u (-ξ) (neg_nonpos.mpr hξ)
    have h2 : βₗ * (-ξ) ≤ -(μᵣ * r) * ξ := by nlinarith only [hμr_le, hξ]
    exact h1.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr h2)
      (Real.exp_pos _).le hC_pos.le)
  have heta_left : ∀ ξ ≤ 0, |eta_rev ξ - pbElevPlus s| ≤ C * Real.exp ((μₗ * r) * ξ) :=
    fun ξ hξ ↦ by
      have htr := (pb_elev_transfer hs (hu_Ioo (-ξ))).2
      have heq : eta_rev ξ = u_p (-ξ) / (s - u_p (-ξ)) := by rw [heta_eq_rev]
      rw [heq]
      have h1 := htr.trans (mul_le_mul_of_nonneg_left (hright_u (-ξ) (neg_nonneg.mpr hξ)) (by
        have := sub_pos.mpr (pbBarrier_spec hs).1.2
        have := sub_pos.mpr (pbVelPlus_lt_self s)
        have := zero_lt_one.trans hs
        positivity))
      have h2 : -βᵣ * (-ξ) ≤ (μₗ * r) * ξ := by nlinarith only [hμl_le, hξ]
      calc |u_p (-ξ) / (s - u_p (-ξ)) - pbElevPlus s|
          ≤ s / ((s - pbBarrier s) * (s - pbVelPlus s)) * (C_u * Real.exp (-βᵣ * (-ξ))) := h1
        _ = (s / ((s - pbBarrier s) * (s - pbVelPlus s)) * C_u) * Real.exp (-βᵣ * (-ξ)) := by ring
        _ ≤ C * Real.exp ((μₗ * r) * ξ) :=
            mul_le_mul hMC_le (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le hC_pos.le
  have heta_right : ∀ ξ ≥ 0, |eta_rev ξ - 0| ≤ C * Real.exp (-(μᵣ * r) * ξ) :=
    fun ξ hξ ↦ by
      have htr := (pb_elev_transfer hs (hu_Ioo (-ξ))).1
      have heq : eta_rev ξ = u_p (-ξ) / (s - u_p (-ξ)) := by rw [heta_eq_rev]
      rw [heq]
      have h1 := htr.trans (mul_le_mul_of_nonneg_left (hleft_u (-ξ) (neg_nonpos.mpr hξ)) (by
        have := sub_pos.mpr (pbBarrier_spec hs).1.2
        have := sub_pos.mpr (pbVelPlus_lt_self s)
        have := zero_lt_one.trans hs
        positivity))
      have h2 : βₗ * (-ξ) ≤ -(μᵣ * r) * ξ := by nlinarith only [hμr_le, hξ]
      calc |u_p (-ξ) / (s - u_p (-ξ)) - 0|
          ≤ s / ((s - pbBarrier s) * (s - pbVelPlus s)) * (C_u * Real.exp (βₗ * (-ξ))) := h1
        _ = (s / ((s - pbBarrier s) * (s - pbVelPlus s)) * C_u) * Real.exp (βₗ * (-ξ)) := by ring
        _ ≤ C * Real.exp (-(μᵣ * r) * ξ) :=
            mul_le_mul hMC_le (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le hC_pos.le
  have hmul_l : ∀ z, μₗ * r * z / r = μₗ * z := fun z ↦ by field_simp [hr_pos.ne']
  have hmul_r : ∀ z, -(μᵣ * r) * z / r = -μᵣ * z := fun z ↦ by field_simp [hr_pos.ne']
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, fun {p a b t} hp hab ↦ ⟨?_, ?_⟩⟩
  · have hpt := pointwise_rescaled_shock_le (s := s) (x := x) (t := t) hr_pos heta_left heta_right
    simpa only [H, eta_rev, neg_div, r, hmul_l, hmul_r] using hpt
  · have hpt := pointwise_rescaled_shock_le (s := s) (x := x) (t := t) hr_pos hu_left hu_right
    simpa only [U, u_rev, neg_div, r, hmul_l, hmul_r] using hpt
  · have hlp := lp_loc_rescaled_shock_le (s := s) (t := t) heta_cont hr_pos hC_pos.le
      (mul_pos hμl hr_pos) (mul_pos hμr hr_pos) hp hab heta_left heta_right
    have heq_den : r / (p * (μₗ * r)) + r / (p * (μᵣ * r)) = 1 / (p * μₗ) + 1 / (p * μᵣ) := by
      field_simp [hr_pos.ne']
    rw [heq_den] at hlp
    simpa only [H, eta_rev, neg_div, r] using hlp
  · have hlp := lp_loc_rescaled_shock_le (s := s) (t := t) hu_cont hr_pos hC_pos.le
      (mul_pos hμl hr_pos) (mul_pos hμr hr_pos) hp hab hu_left hu_right
    have heq_den : r / (p * (μₗ * r)) + r / (p * (μᵣ * r)) = 1 / (p * μₗ) + 1 / (p * μᵣ) := by
      field_simp [hr_pos.ne']
    rw [heq_den] at hlp
    simpa only [U, u_rev, neg_div, r] using hlp

private lemma peregrine_left_rescaled_bounds_of_envelope {s ε δ C_u βₗ βᵣ μₗ μᵣ : ℝ}
    {η_p u_p : ℝ → ℝ} (hs : s < -1) (hε : 0 < ε) (hδ : 0 < δ)
    (htw : IsPeregrineTravelingWave ε δ (-s) η_p (fun ξ ↦ -u_p ξ))
    (hCu : 0 < C_u) (hμl : 0 < μₗ) (hμr : 0 < μᵣ)
    (hleft_u : ∀ τ ≤ 0, |-u_p τ - 0| ≤ C_u * Real.exp (βₗ * τ))
    (hright_u : ∀ τ ≥ 0, |-u_p τ - pbVelPlus (-s)| ≤ C_u * Real.exp (-βᵣ * τ))
    (hμl_le : μₗ * Real.sqrt (-s * δ) ≤ βₗ) (hμr_le : μᵣ * Real.sqrt (-s * δ) ≤ βᵣ) :
    let C := max C_u (C_u * (-s / ((-s - pbBarrier (-s)) * (-s - pbVelPlus (-s)))))
    let H : ℝ → ℝ → ℝ := fun t x ↦ -η_p ((x - s * t) / Real.sqrt (-s * δ))
    let U : ℝ → ℝ → ℝ := fun t x ↦ u_p ((x - s * t) / Real.sqrt (-s * δ))
    (∀ x t : ℝ,
      |H t x - elShockWave 0 (pbElevPlus (-s)) s x t| ≤
        if x < s * t then C * Real.exp (μₗ * (x - s * t))
        else C * Real.exp (-μᵣ * (x - s * t))) ∧
    (∀ x t : ℝ,
      |U t x - elShockWave 0 (-pbVelPlus (-s)) s x t| ≤
        if x < s * t then C * Real.exp (μₗ * (x - s * t))
        else C * Real.exp (-μᵣ * (x - s * t))) ∧
    (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
      ∫ x in a..b, |H t x - elShockWave 0 (pbElevPlus (-s)) s x t| ^ p ≤
        C ^ p * (1 / (p * μₗ) + 1 / (p * μᵣ)) ∧
      ∫ x in a..b, |U t x - elShockWave 0 (-pbVelPlus (-s)) s x t| ^ p ≤
        C ^ p * (1 / (p * μₗ) + 1 / (p * μᵣ))) := by
  intro C H U
  have hs' : 1 < -s := by linarith only [hs]
  let u_r : ℝ → ℝ := fun ξ ↦ -u_p ξ
  obtain ⟨hu_Ioo, hη_eq, hode, _, _⟩ := pb_solution_confinement hs' hε hδ htw
  let r : ℝ := Real.sqrt (-s * δ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos (zero_lt_one.trans hs') hδ)
  let eta_fwd : ℝ → ℝ := fun ξ ↦ -η_p ξ
  have hur_cont : Continuous u_r := hode.continuous
  have hu_cont : Continuous u_p := by
    have heq : u_p = fun ξ ↦ -u_r ξ := funext fun ξ ↦ by dsimp [u_r]; ring
    rw [heq]; exact hur_cont.neg
  have heta_eq_fwd : eta_fwd = fun ξ ↦ u_r ξ / (-s - u_r ξ) := funext fun ξ ↦ by
    dsimp [eta_fwd, u_r]; rw [hη_eq ξ]; ring
  have heta_cont : Continuous eta_fwd := by
    rw [heta_eq_fwd]
    exact hur_cont.div (continuous_const.sub hur_cont) fun ξ ↦
      sub_ne_zero.mpr ((hu_Ioo ξ).2.trans (pbBarrier_spec hs').1.2).ne'
  have hC_pos : 0 < C := lt_of_lt_of_le hCu (le_max_left _ _)
  have hMC_le : -s / ((-s - pbBarrier (-s)) * (-s - pbVelPlus (-s))) * C_u ≤ C := by
    rw [mul_comm]; exact le_max_right _ _
  have hu_left : ∀ ξ ≤ 0, |u_p ξ - 0| ≤ C * Real.exp ((μₗ * r) * ξ) := fun ξ hξ ↦ by
    have h1 : |u_p ξ - 0| = |-u_p ξ - 0| := by rw [sub_zero, sub_zero, abs_neg]
    have h2 : βₗ * ξ ≤ (μₗ * r) * ξ := mul_le_mul_of_nonpos_right hμl_le hξ
    rw [h1]
    exact (hleft_u ξ hξ).trans
      (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le hC_pos.le)
  have hu_right : ∀ ξ ≥ 0, |u_p ξ - (-pbVelPlus (-s))| ≤ C * Real.exp (-(μᵣ * r) * ξ) :=
    fun ξ hξ ↦ by
      have h1 : |u_p ξ - (-pbVelPlus (-s))| = |-u_p ξ - pbVelPlus (-s)| := by
        rw [← abs_neg]; ring_nf
      have h2 : -βᵣ * ξ ≤ -(μᵣ * r) * ξ := by nlinarith only [hμr_le, hξ]
      rw [h1]
      exact (hright_u ξ hξ).trans
        (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le hC_pos.le)
  have heta_left : ∀ ξ ≤ 0, |eta_fwd ξ - 0| ≤ C * Real.exp ((μₗ * r) * ξ) := fun ξ hξ ↦ by
    have htr := (pb_elev_transfer hs' (hu_Ioo ξ)).1
    have heq : eta_fwd ξ = u_r ξ / (-s - u_r ξ) := by rw [heta_eq_fwd]
    rw [heq]
    have h1 := htr.trans (mul_le_mul_of_nonneg_left (hleft_u ξ hξ) (by
      have := sub_pos.mpr (pbBarrier_spec hs').1.2
      have := sub_pos.mpr (pbVelPlus_lt_self (-s))
      have := zero_lt_one.trans hs'
      positivity))
    have h2 : βₗ * ξ ≤ (μₗ * r) * ξ := mul_le_mul_of_nonpos_right hμl_le hξ
    calc |u_r ξ / (-s - u_r ξ) - 0|
        ≤ -s / ((-s - pbBarrier (-s)) * (-s - pbVelPlus (-s))) * (C_u * Real.exp (βₗ * ξ)) := h1
      _ = (-s / ((-s - pbBarrier (-s)) * (-s - pbVelPlus (-s))) * C_u) * Real.exp (βₗ * ξ) :=
          by ring
      _ ≤ C * Real.exp ((μₗ * r) * ξ) :=
          mul_le_mul hMC_le (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le hC_pos.le
  have heta_right : ∀ ξ ≥ 0, |eta_fwd ξ - pbElevPlus (-s)| ≤ C * Real.exp (-(μᵣ * r) * ξ) :=
    fun ξ hξ ↦ by
      have htr := (pb_elev_transfer hs' (hu_Ioo ξ)).2
      have heq : eta_fwd ξ = u_r ξ / (-s - u_r ξ) := by rw [heta_eq_fwd]
      rw [heq]
      have h1 := htr.trans (mul_le_mul_of_nonneg_left (hright_u ξ hξ) (by
        have := sub_pos.mpr (pbBarrier_spec hs').1.2
        have := sub_pos.mpr (pbVelPlus_lt_self (-s))
        have := zero_lt_one.trans hs'
        positivity))
      have h2 : -βᵣ * ξ ≤ -(μᵣ * r) * ξ := by nlinarith only [hμr_le, hξ]
      calc |u_r ξ / (-s - u_r ξ) - pbElevPlus (-s)|
          ≤ -s / ((-s - pbBarrier (-s)) * (-s - pbVelPlus (-s))) * (C_u * Real.exp (-βᵣ * ξ)) :=
            h1
        _ = (-s / ((-s - pbBarrier (-s)) * (-s - pbVelPlus (-s))) * C_u) * Real.exp (-βᵣ * ξ) :=
            by ring
        _ ≤ C * Real.exp (-(μᵣ * r) * ξ) :=
            mul_le_mul hMC_le (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le hC_pos.le
  have hmul_l : ∀ z, μₗ * r * z / r = μₗ * z := fun z ↦ by field_simp [hr_pos.ne']
  have hmul_r : ∀ z, -(μᵣ * r) * z / r = -μᵣ * z := fun z ↦ by field_simp [hr_pos.ne']
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, fun {p a b t} hp hab ↦ ⟨?_, ?_⟩⟩
  · have hpt := pointwise_rescaled_shock_le (s := s) (x := x) (t := t) hr_pos heta_left heta_right
    simpa only [H, eta_fwd, r, hmul_l, hmul_r] using hpt
  · have hpt := pointwise_rescaled_shock_le (s := s) (x := x) (t := t) hr_pos hu_left hu_right
    simpa only [U, r, hmul_l, hmul_r] using hpt
  · have hlp := lp_loc_rescaled_shock_le (s := s) (t := t) heta_cont hr_pos hC_pos.le
      (mul_pos hμl hr_pos) (mul_pos hμr hr_pos) hp hab heta_left heta_right
    have heq_den : r / (p * (μₗ * r)) + r / (p * (μᵣ * r)) = 1 / (p * μₗ) + 1 / (p * μᵣ) := by
      field_simp [hr_pos.ne']
    rw [heq_den] at hlp
    simpa only [H, eta_fwd, r] using hlp
  · have hlp := lp_loc_rescaled_shock_le (s := s) (t := t) hu_cont hr_pos hC_pos.le
      (mul_pos hμl hr_pos) (mul_pos hμr hr_pos) hp hab hu_left hu_right
    have heq_den : r / (p * (μₗ * r)) + r / (p * (μᵣ * r)) = 1 / (p * μₗ) + 1 / (p * μᵣ) := by
      field_simp [hr_pos.ne']
    rw [heq_den] at hlp
    simpa only [U, r] using hlp

private lemma tendsto_pointwise_of_exp_rates {ι : Type*} {l : Filter ι}
    {μₗ μᵣ : ι → ℝ} (F : ι → ℝ → ℝ → ℝ) {C aₗ aᵣ s : ℝ}
    (hμl : Tendsto μₗ l atTop) (hμr : Tendsto μᵣ l atTop)
    (hbd : ∀ x t : ℝ, ∀ᶠ i in l,
      |F i t x - elShockWave aₗ aᵣ s x t| ≤
        if x < s * t then C * Real.exp (μₗ i * (x - s * t))
        else C * Real.exp (-(μᵣ i) * (x - s * t)))
    {x t : ℝ} (hne : x ≠ s * t) :
    Tendsto (fun i ↦ F i t x) l (𝓝 (elShockWave aₗ aᵣ s x t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun _ : ι ↦ (0 : ℝ)) l (𝓝 0) := tendsto_const_nhds
  have h_rhs : Tendsto (fun i ↦ if x < s * t then C * Real.exp (μₗ i * (x - s * t))
      else C * Real.exp (-(μᵣ i) * (x - s * t))) l (𝓝 0) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < -(x - s * t) := by linarith only [hlt]
      have hexp : Tendsto (fun i ↦ C * Real.exp (μₗ i * (x - s * t))) l (𝓝 0) := by
        have hbot : Tendsto (fun i ↦ μₗ i * (x - s * t)) l atBot := by
          have h1 := tendsto_neg_atTop_atBot.comp (hμl.atTop_mul_const hpos)
          exact h1.congr fun i ↦ by dsimp; ring
        simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hbot)
      exact hexp.congr (fun i ↦ by simp only [hlt, ↓reduceIte])
    · have hpos : 0 < x - s * t := by linarith only [hgt]
      have hnl : ¬ x < s * t := not_lt.mpr hgt.le
      have hexp : Tendsto (fun i ↦ C * Real.exp (-(μᵣ i) * (x - s * t))) l (𝓝 0) := by
        have hbot : Tendsto (fun i ↦ -(μᵣ i) * (x - s * t)) l atBot := by
          have h1 := tendsto_neg_atTop_atBot.comp (hμr.atTop_mul_const hpos)
          exact h1.congr fun i ↦ by dsimp; ring
        simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hbot)
      exact hexp.congr (fun i ↦ by simp only [hnl, ↓reduceIte])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero h_rhs
    (Eventually.of_forall fun i ↦ norm_nonneg _) ?_
  filter_upwards [hbd x t] with i hi
  simpa only [Real.norm_eq_abs] using hi

private lemma tendsto_lp_loc_of_rates {ι : Type*} {l : Filter ι}
    {μₗ μᵣ : ι → ℝ} (F : ι → ℝ → ℝ → ℝ) {C aₗ aᵣ s p a b t : ℝ}
    (hp : 1 ≤ p) (hab : a ≤ b) (hμl : Tendsto μₗ l atTop) (hμr : Tendsto μᵣ l atTop)
    (hbd : ∀ᶠ i in l,
      ∫ x in a..b, |F i t x - elShockWave aₗ aᵣ s x t| ^ p ≤
        C ^ p * (1 / (p * μₗ i) + 1 / (p * μᵣ i))) :
    Tendsto (fun i ↦ ∫ x in a..b, |F i t x - elShockWave aₗ aᵣ s x t| ^ p) l (𝓝 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hzero : Tendsto (fun _ : ι ↦ (0 : ℝ)) l (𝓝 0) := tendsto_const_nhds
  have hinv_l : Tendsto (fun i ↦ 1 / (p * μₗ i)) l (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.comp (hμl.const_mul_atTop hp_pos)
    rw [show (fun i ↦ 1 / (p * μₗ i)) = (fun r : ℝ ↦ r⁻¹) ∘ (fun i ↦ p * μₗ i) from
      funext fun i ↦ one_div _]
    exact h1
  have hinv_r : Tendsto (fun i ↦ 1 / (p * μᵣ i)) l (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.comp (hμr.const_mul_atTop hp_pos)
    rw [show (fun i ↦ 1 / (p * μᵣ i)) = (fun r : ℝ ↦ r⁻¹) ∘ (fun i ↦ p * μᵣ i) from
      funext fun i ↦ one_div _]
    exact h1
  have hrhs : Tendsto (fun i ↦ C ^ p * (1 / (p * μₗ i) + 1 / (p * μᵣ i))) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hinv_l.add hinv_r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hrhs
    (Eventually.of_forall fun i ↦ intervalIntegral.integral_nonneg hab fun x _ ↦
      Real.rpow_nonneg (abs_nonneg _) p) hbd

private lemma tendsto_pair_pointwise_and_lp_loc_of_rates {ι : Type*} {l : Filter ι}
    {μₗ μᵣ : ι → ℝ} (H U : ι → ℝ → ℝ → ℝ) {C aₗ₁ aᵣ₁ aₗ₂ aᵣ₂ s : ℝ}
    (hμl : Tendsto μₗ l atTop) (hμr : Tendsto μᵣ l atTop)
    (hbd : ∀ᶠ i in l,
      (∀ x t : ℝ,
        |H i t x - elShockWave aₗ₁ aᵣ₁ s x t| ≤
          if x < s * t then C * Real.exp (μₗ i * (x - s * t))
          else C * Real.exp (-(μᵣ i) * (x - s * t))) ∧
      (∀ x t : ℝ,
        |U i t x - elShockWave aₗ₂ aᵣ₂ s x t| ≤
          if x < s * t then C * Real.exp (μₗ i * (x - s * t))
          else C * Real.exp (-(μᵣ i) * (x - s * t))) ∧
      (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
        ∫ x in a..b, |H i t x - elShockWave aₗ₁ aᵣ₁ s x t| ^ p ≤
          C ^ p * (1 / (p * μₗ i) + 1 / (p * μᵣ i)) ∧
        ∫ x in a..b, |U i t x - elShockWave aₗ₂ aᵣ₂ s x t| ^ p ≤
          C ^ p * (1 / (p * μₗ i) + 1 / (p * μᵣ i)))) :
    (∀ x t : ℝ, x ≠ s * t →
      Tendsto (fun i ↦ H i t x) l (𝓝 (elShockWave aₗ₁ aᵣ₁ s x t)) ∧
      Tendsto (fun i ↦ U i t x) l (𝓝 (elShockWave aₗ₂ aᵣ₂ s x t))) ∧
    (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
      Tendsto (fun i ↦ ∫ x in a..b, |H i t x - elShockWave aₗ₁ aᵣ₁ s x t| ^ p) l (𝓝 0) ∧
      Tendsto (fun i ↦ ∫ x in a..b, |U i t x - elShockWave aₗ₂ aᵣ₂ s x t| ^ p) l (𝓝 0)) := by
  refine ⟨fun x t hne ↦ ⟨?_, ?_⟩, fun {p a b t} hp hab ↦ ⟨?_, ?_⟩⟩
  · exact tendsto_pointwise_of_exp_rates H hμl hμr
      (fun x' t' ↦ hbd.mono fun _ h ↦ h.1 x' t') hne
  · exact tendsto_pointwise_of_exp_rates U hμl hμr
      (fun x' t' ↦ hbd.mono fun _ h ↦ h.2.1 x' t') hne
  · exact tendsto_lp_loc_of_rates H hp hab hμl hμr (hbd.mono fun _ h ↦ (h.2.2 hp hab).1)
  · exact tendsto_lp_loc_of_rates U hp hab hμl hμr (hbd.mono fun _ h ↦ (h.2.2 hp hab).2)

private lemma tendsto_moderate_dispersion_rates {ι : Type*} {l : Filter ι} {ε δ : ι → ℝ}
    {s kₗ kᵣ : ℝ} (hs : 0 < s) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hδ_pos : ∀ᶠ i in l, 0 < δ i)
    (hε_lim : Tendsto ε l (𝓝 0)) (hδ_o : Tendsto (fun i ↦ δ i / ε i) l (𝓝 0)) :
    Tendsto (fun i ↦ min ((1 / s) * (ε i / δ i)) (1 / ε i)) l atTop ∧
      Tendsto (fun i ↦ kᵣ * (ε i / (s * δ i))) l atTop ∧
      Tendsto (fun i ↦ kₗ / Real.sqrt (s * δ i)) l atTop := by
  have hε_gt : Tendsto ε l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hε_lim, hε_pos⟩
  have hinv_ε : Tendsto (fun i ↦ 1 / ε i) l atTop := by
    rw [show (fun i ↦ 1 / ε i) = (fun x : ℝ ↦ x⁻¹) ∘ ε from funext fun i ↦ one_div _]
    exact tendsto_inv_nhdsGT_zero.comp hε_gt
  have hq_pos : ∀ᶠ i in l, 0 < δ i / ε i := by
    filter_upwards [hδ_pos, hε_pos] with i hdi hei; exact div_pos hdi hei
  have hq_gt : Tendsto (fun i ↦ δ i / ε i) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδ_o, hq_pos⟩
  have hε_div_δ : Tendsto (fun i ↦ ε i / δ i) l atTop := by
    rw [show (fun i ↦ ε i / δ i) = (fun x : ℝ ↦ x⁻¹) ∘ (fun i ↦ δ i / ε i) from
      funext fun i ↦ (inv_div _ _).symm]
    exact tendsto_inv_nhdsGT_zero.comp hq_gt
  have h_rmd : Tendsto (fun i ↦ min ((1 / s) * (ε i / δ i)) (1 / ε i)) l atTop :=
    tendsto_atTop.mpr fun b ↦ by
      filter_upwards [(hε_div_δ.const_mul_atTop (one_div_pos.mpr hs)).eventually_ge_atTop b,
        hinv_ε.eventually_ge_atTop b] with i h1 h2
      exact le_min h1 h2
  have h_kr : Tendsto (fun i ↦ kᵣ * (ε i / (s * δ i))) l atTop := by
    have heq : (fun i ↦ kᵣ * (ε i / (s * δ i))) = fun i ↦ (kᵣ / s) * (ε i / δ i) :=
      funext fun i ↦ by ring
    rw [heq]; exact hε_div_δ.const_mul_atTop (div_pos hkᵣ hs)
  have hδ_lim : Tendsto δ l (𝓝 0) := by
    have h0 : Tendsto (fun i ↦ (δ i / ε i) * ε i) l (𝓝 (0 * 0)) := hδ_o.mul hε_lim
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hε_pos] with i hei; exact div_mul_cancel₀ _ hei.ne'
  have hsδ_gt : Tendsto (fun i ↦ Real.sqrt (s * δ i)) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hsd_lim : Tendsto (fun i ↦ s * δ i) l (𝓝 0) := by simpa using hδ_lim.const_mul s
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsd_lim
    · filter_upwards [hδ_pos] with i hdi; exact Real.sqrt_pos.mpr (mul_pos hs hdi)
  have h_kl : Tendsto (fun i ↦ kₗ / Real.sqrt (s * δ i)) l atTop := by
    have h1 := (tendsto_inv_nhdsGT_zero.comp hsδ_gt).const_mul_atTop hkₗ
    rw [show (fun i ↦ kₗ / Real.sqrt (s * δ i)) = fun i ↦ kₗ * (Real.sqrt (s * δ i))⁻¹ from
      funext fun i ↦ div_eq_mul_inv _ _]
    exact h1
  exact ⟨h_rmd, h_kr, h_kl⟩

private lemma isPeregrineLeft_sol_iff {ε δ s : ℝ} {η_p u_p : ℝ → ℝ} :
    IsPeregrineBoussinesqSol ε δ
        (fun t x ↦ -η_p ((x - s * t) / Real.sqrt (-s * δ)))
        (fun t x ↦ u_p ((x - s * t) / Real.sqrt (-s * δ))) ↔
      IsPeregrineBoussinesqSol ε δ
        (fun t x ↦ -η_p (-(x - (-s) * t) / Real.sqrt (-s * δ)))
        (fun t x ↦ -u_p (-(x - (-s) * t) / Real.sqrt (-s * δ))) := by
  let H : ℝ → ℝ → ℝ := fun t x ↦ -η_p (-(x - (-s) * t) / Real.sqrt (-s * δ))
  let U : ℝ → ℝ → ℝ := fun t x ↦ -u_p (-(x - (-s) * t) / Real.sqrt (-s * δ))
  have heq :
      (fun t x ↦ -η_p ((x - s * t) / Real.sqrt (-s * δ))) = (fun t x ↦ H t (-x)) ∧
      (fun t x ↦ u_p ((x - s * t) / Real.sqrt (-s * δ))) = (fun t x ↦ -U t (-x)) := by
    constructor <;> funext t x <;> dsimp [H, U] <;> ring_nf
  rw [heq.1, heq.2]
  exact peregrine_reflection_symmetry

/-! ### 2. Main Convergence Theorems (Right-Moving `s > 1`, Weak-Friction, Left-Moving `s < -1`) -/

/-- **Midpoint-normalized Peregrine–Boussinesq convergence (`s > 1`, all `ε, δ > 0`)**:
existence, shift uniqueness, exact normalized uniqueness, uniform two-sided exponential pointwise
and `L^p_loc` shock-error bounds with moderate-dispersion rate `R_md = min ((1/s)(ε/δ)) (1/ε)`,
and strong pointwise (`x ≠ s t`) and `L^p_loc` (`1 ≤ p`) convergence to
`(elShockWave (pbElevPlus s) 0 s x t, elShockWave (pbVelPlus s) 0 s x t)` as `ε → 0`,
`δ = o(ε)`. -/
theorem peregrine_twoShock_midpoint_convergence {s : ℝ} (hs : 1 < s) :
    ∃ C kₗ kᵣ : ℝ, 0 < C ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
        (∃ η_p u_p : ℝ → ℝ,
          IsPeregrineTravelingWave ε δ s η_p u_p ∧
          (∀ τ, u_p τ ∈ Ioo 0 (pbBarrier s)) ∧
          (∀ τ, η_p τ = -u_p τ / (s - u_p τ)) ∧
          u_p 0 = pbVelPlus s / 2 ∧
          (∀ τ ≤ 0, u_p τ ≤ pbVelPlus s / 2) ∧
          (∀ τ ≤ 0, 0 < deriv u_p τ) ∧
          (∀ η_p' u_p' : ℝ → ℝ, IsPeregrineTravelingWave ε δ s η_p' u_p' →
            ∃! τ₀ : ℝ, ∀ τ, η_p' τ = η_p (τ + τ₀) ∧ u_p' τ = u_p (τ + τ₀)) ∧
          (∀ η_p' u_p' : ℝ → ℝ, IsPeregrineTravelingWave ε δ s η_p' u_p' →
            u_p' 0 = pbVelPlus s / 2 → (∀ τ ≤ 0, u_p' τ ≤ pbVelPlus s / 2) →
            (∀ τ ≤ 0, 0 < deriv u_p' τ) → η_p' = η_p ∧ u_p' = u_p)) ∧
        ∀ {η_p u_p : ℝ → ℝ}, IsPeregrineTravelingWave ε δ s η_p u_p →
          u_p 0 = pbVelPlus s / 2 → (∀ τ ≤ 0, u_p τ ≤ pbVelPlus s / 2) →
          (∀ τ ≤ 0, 0 < deriv u_p τ) →
          let R_md := min ((1 / s) * (ε / δ)) (1 / ε)
          let H : ℝ → ℝ → ℝ := fun t x ↦ -η_p (-(x - s * t) / Real.sqrt (s * δ))
          let U : ℝ → ℝ → ℝ := fun t x ↦ u_p (-(x - s * t) / Real.sqrt (s * δ))
          (∀ x t : ℝ,
            |H t x - elShockWave (pbElevPlus s) 0 s x t| ≤
              if x < s * t then C * Real.exp (kᵣ * R_md * (x - s * t))
              else C * Real.exp (-kₗ * R_md * (x - s * t))) ∧
          (∀ x t : ℝ,
            |U t x - elShockWave (pbVelPlus s) 0 s x t| ≤
              if x < s * t then C * Real.exp (kᵣ * R_md * (x - s * t))
              else C * Real.exp (-kₗ * R_md * (x - s * t))) ∧
          (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
            ∫ x in a..b, |H t x - elShockWave (pbElevPlus s) 0 s x t| ^ p ≤
              C ^ p * (1 / (p * kᵣ * R_md) + 1 / (p * kₗ * R_md)) ∧
            ∫ x in a..b, |U t x - elShockWave (pbVelPlus s) 0 s x t| ^ p ≤
              C ^ p * (1 / (p * kᵣ * R_md) + 1 / (p * kₗ * R_md)))) ∧
      ∀ {ι : Type*} {l : Filter ι} {ε δ : ι → ℝ} {η_f u_f : ι → ℝ → ℝ},
        (∀ᶠ i in l, 0 < ε i ∧ 0 < δ i) →
        Tendsto ε l (𝓝 0) →
        Tendsto (fun i ↦ δ i / ε i) l (𝓝 0) →
        (∀ᶠ i in l, IsPeregrineTravelingWave (ε i) (δ i) s (η_f i) (u_f i) ∧
          u_f i 0 = pbVelPlus s / 2 ∧
          (∀ τ ≤ 0, u_f i τ ≤ pbVelPlus s / 2) ∧
          (∀ τ ≤ 0, 0 < deriv (u_f i) τ)) →
        (∀ x t : ℝ, x ≠ s * t →
          Tendsto (fun i ↦ -η_f i (-(x - s * t) / Real.sqrt (s * δ i))) l
            (𝓝 (elShockWave (pbElevPlus s) 0 s x t)) ∧
          Tendsto (fun i ↦ u_f i (-(x - s * t) / Real.sqrt (s * δ i))) l
            (𝓝 (elShockWave (pbVelPlus s) 0 s x t))) ∧
        (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
          Tendsto (fun i ↦ ∫ x in a..b,
              |-η_f i (-(x - s * t) / Real.sqrt (s * δ i)) -
                elShockWave (pbElevPlus s) 0 s x t| ^ p) l (𝓝 0) ∧
          Tendsto (fun i ↦ ∫ x in a..b,
              |u_f i (-(x - s * t) / Real.sqrt (s * δ i)) -
                elShockWave (pbVelPlus s) 0 s x t| ^ p) l (𝓝 0)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hB := hasBistableForceHyp_pbForce hs
  obtain ⟨C_u, kₗ, kᵣ, hCu, hkₗ, hkᵣ, henv⟩ :=
    bistable_midpoint_uniform_envelope isOpen_Iio (pb_barrier_Icc_subset hs)
      (contDiffOn_pbForce s) hB
  let C : ℝ := max C_u (C_u * (s / ((s - pbBarrier s) * (s - pbVelPlus s))))
  have hC_pos : 0 < C := lt_of_lt_of_le hCu (le_max_left _ _)
  have hbounds_fn : ∀ {ε δ : ℝ} {η_p u_p : ℝ → ℝ}, 0 < ε → 0 < δ →
      IsPeregrineTravelingWave ε δ s η_p u_p → u_p 0 = pbVelPlus s / 2 →
      (∀ τ ≤ 0, u_p τ ≤ pbVelPlus s / 2) → (∀ τ ≤ 0, 0 < deriv u_p τ) →
      let R_md := min ((1 / s) * (ε / δ)) (1 / ε)
      let H : ℝ → ℝ → ℝ := fun t x ↦ -η_p (-(x - s * t) / Real.sqrt (s * δ))
      let U : ℝ → ℝ → ℝ := fun t x ↦ u_p (-(x - s * t) / Real.sqrt (s * δ))
      (∀ x t : ℝ,
        |H t x - elShockWave (pbElevPlus s) 0 s x t| ≤
          if x < s * t then C * Real.exp (kᵣ * R_md * (x - s * t))
          else C * Real.exp (-kₗ * R_md * (x - s * t))) ∧
      (∀ x t : ℝ,
        |U t x - elShockWave (pbVelPlus s) 0 s x t| ≤
          if x < s * t then C * Real.exp (kᵣ * R_md * (x - s * t))
          else C * Real.exp (-kₗ * R_md * (x - s * t))) ∧
      (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
        ∫ x in a..b, |H t x - elShockWave (pbElevPlus s) 0 s x t| ^ p ≤
          C ^ p * (1 / (p * kᵣ * R_md) + 1 / (p * kₗ * R_md)) ∧
        ∫ x in a..b, |U t x - elShockWave (pbVelPlus s) 0 s x t| ^ p ≤
          C ^ p * (1 / (p * kᵣ * R_md) + 1 / (p * kₗ * R_md))) := by
    intro ε δ η_p u_p hε hδ htw hu0 hu_le hdu_pos R_md H U
    obtain ⟨hu_Ioo, _, hode, hu_bot, hu_top⟩ := pb_solution_confinement hs hε hδ htw
    have hc : 0 < ε / Real.sqrt (s * δ) := div_pos hε (Real.sqrt_pos.mpr (mul_pos hs0 hδ))
    obtain ⟨hleft_u, hright_u⟩ := henv hc hode hu_Ioo hu_bot hu_top
      (by simpa [zero_add] using hu0) (by simpa [zero_add] using hu_le) hdu_pos
    have hα_pos : 0 < 1 / Real.sqrt s := one_div_pos.mpr (Real.sqrt_pos.mpr hs0)
    have hβ_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
    obtain ⟨hR_pos, hr_ge, hl_ge⟩ := moderate_dispersion_rate_ge hα_pos hβ_pos hkₗ hkᵣ hε hδ
    have hc_eq : (1 / Real.sqrt s) * ε / Real.sqrt δ = ε / Real.sqrt (s * δ) := by
      rw [Real.sqrt_mul hs0.le]; field_simp [(Real.sqrt_pos.mpr hs0).ne']
    have hr_eq : Real.sqrt s * Real.sqrt δ = Real.sqrt (s * δ) := (Real.sqrt_mul hs0.le δ).symm
    have hRmd_eq : min ((1 / Real.sqrt s / Real.sqrt s) * (ε / δ))
        ((1 / (1 / Real.sqrt s * Real.sqrt s)) * (1 / ε)) = R_md := by
      have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
      have h1 : 1 / Real.sqrt s / Real.sqrt s = 1 / s := by rw [div_div, hsq]
      have h2 : 1 / (1 / Real.sqrt s * Real.sqrt s) = 1 := by
        field_simp [(Real.sqrt_pos.mpr hs0).ne']
      rw [h1, h2, one_mul]
    rw [hRmd_eq] at hR_pos
    rw [hc_eq, hr_eq, hRmd_eq] at hr_ge hl_ge
    have hr_pos : 0 < Real.sqrt (s * δ) := Real.sqrt_pos.mpr (mul_pos hs0 hδ)
    have hμl_le : kᵣ * R_md * Real.sqrt (s * δ) ≤
        kᵣ * min (ε / Real.sqrt (s * δ)) (1 / max (ε / Real.sqrt (s * δ)) 1) :=
      (le_div_iff₀ hr_pos).mp (by simpa [mul_assoc] using hr_ge)
    have hμr_le : kₗ * R_md * Real.sqrt (s * δ) ≤
        kₗ * min 1 (1 / (ε / Real.sqrt (s * δ))) :=
      (le_div_iff₀ hr_pos).mp (by simpa [mul_assoc] using hl_ge)
    have hres := peregrine_rescaled_bounds_of_envelope hs hε hδ htw hCu
      (mul_pos hkᵣ hR_pos) (mul_pos hkₗ hR_pos) (fun τ hτ ↦ (hleft_u τ hτ).2)
      (fun τ hτ ↦ by simpa only [neg_mul] using hright_u τ hτ) hμl_le hμr_le
    refine ⟨?_, ?_, fun {p a b t} hp hab ↦ ?_⟩
    · intro x t; simpa only [C, H, U, neg_mul, mul_assoc] using hres.1 x t
    · intro x t; simpa only [C, H, U, neg_mul, mul_assoc] using hres.2.1 x t
    · simp only [mul_assoc]; exact hres.2.2 hp hab
  refine ⟨C, kₗ, kᵣ, hC_pos, hkₗ, hkᵣ, fun {ε δ} hε hδ ↦ ⟨?_, hbounds_fn hε hδ⟩, ?_⟩
  · have hc : 0 < ε / Real.sqrt (s * δ) := div_pos hε (Real.sqrt_pos.mpr (mul_pos hs0 hδ))
    obtain ⟨u_p, ⟨hu_ode, hu_Ioo, hu_bot, hu_top, hu0, hu_le, hdu_pos⟩, huniq_mid⟩ :=
      exists_unique_midpoint_bistable_heteroclinic isOpen_Iio (pb_barrier_Icc_subset hs)
        (contDiffOn_pbForce s) hB hc
    let η_p : ℝ → ℝ := fun τ ↦ -u_p τ / (s - u_p τ)
    have hu_lt : ∀ τ, u_p τ < s := fun τ ↦ (hu_Ioo τ).2.trans (pbBarrier_spec hs).1.2
    have htw := (isPeregrineTravelingWave_iff_ode hs hε hδ).mpr
      ⟨hu_lt, fun _ ↦ rfl, hu_ode, hu_bot, hu_top⟩
    obtain ⟨_, _, _, _, _, _, _, huniq₀⟩ := exists_unique_peregrine_travelingWave hs hε hδ
    obtain ⟨τ_m, hτ_m, _⟩ := huniq₀ η_p u_p htw
    refine ⟨η_p, u_p, htw, hu_Ioo, fun _ ↦ rfl, by simpa using hu0,
      by simpa using hu_le, hdu_pos, fun η_p' u_p' htw' ↦ ?_,
      fun η_p' u_p' htw' hu'0 hu'_le hdu'_pos ↦ ?_⟩
    · obtain ⟨τ', hτ', huniq'⟩ := huniq₀ η_p' u_p' htw'
      refine ⟨τ' - τ_m, fun τ ↦ ⟨?_, ?_⟩, fun τ₀' hτ₀' ↦ ?_⟩
      · rw [(hτ' τ).1, (hτ_m (τ + (τ' - τ_m))).1]; ring_nf
      · rw [(hτ' τ).2, (hτ_m (τ + (τ' - τ_m))).2]; ring_nf
      · have h1 : τ₀' + τ_m = τ' := huniq' (τ₀' + τ_m) fun τ ↦
          ⟨by rw [(hτ₀' τ).1, (hτ_m (τ + τ₀')).1]; ring_nf,
           by rw [(hτ₀' τ).2, (hτ_m (τ + τ₀')).2]; ring_nf⟩
        linarith only [h1]
    · obtain ⟨hu'_Ioo, hη'_eq, hu'_ode, hu'_bot, hu'_top⟩ :=
        pb_solution_confinement hs hε hδ htw'
      have hu'_eq : u_p' = u_p := huniq_mid u_p'
        ⟨hu'_ode, hu'_Ioo, hu'_bot, hu'_top, by simpa using hu'0,
          by simpa using hu'_le, hdu'_pos⟩
      refine ⟨funext fun τ ↦ ?_, hu'_eq⟩
      rw [hη'_eq τ, hu'_eq]
  · intro ι l ε δ η_f u_f hpos hε_lim hδ_o hfam
    obtain ⟨h_rmd, _, _⟩ := tendsto_moderate_dispersion_rates hs0 hkₗ hkᵣ
      (hpos.mono fun _ h ↦ h.1) (hpos.mono fun _ h ↦ h.2) hε_lim hδ_o
    let μₗ : ι → ℝ := fun i ↦ kᵣ * min ((1 / s) * (ε i / δ i)) (1 / ε i)
    let μᵣ : ι → ℝ := fun i ↦ kₗ * min ((1 / s) * (ε i / δ i)) (1 / ε i)
    have hμl : Tendsto μₗ l atTop := h_rmd.const_mul_atTop hkᵣ
    have hμr : Tendsto μᵣ l atTop := h_rmd.const_mul_atTop hkₗ
    have hpt_all : ∀ᶠ i in l,
        (∀ x t : ℝ,
          |-η_f i (-(x - s * t) / Real.sqrt (s * δ i)) -
            elShockWave (pbElevPlus s) 0 s x t| ≤
          if x < s * t then C * Real.exp (μₗ i * (x - s * t))
          else C * Real.exp (-(μᵣ i) * (x - s * t))) ∧
        (∀ x t : ℝ,
          |u_f i (-(x - s * t) / Real.sqrt (s * δ i)) -
            elShockWave (pbVelPlus s) 0 s x t| ≤
          if x < s * t then C * Real.exp (μₗ i * (x - s * t))
          else C * Real.exp (-(μᵣ i) * (x - s * t))) ∧
        (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
          ∫ x in a..b, |-η_f i (-(x - s * t) / Real.sqrt (s * δ i)) -
            elShockWave (pbElevPlus s) 0 s x t| ^ p ≤
            C ^ p * (1 / (p * μₗ i) + 1 / (p * μᵣ i)) ∧
          ∫ x in a..b, |u_f i (-(x - s * t) / Real.sqrt (s * δ i)) -
            elShockWave (pbVelPlus s) 0 s x t| ^ p ≤
            C ^ p * (1 / (p * μₗ i) + 1 / (p * μᵣ i))) := by
      filter_upwards [hpos, hfam] with i ⟨hεi, hδi⟩ ⟨htwi, hu0i, hlei, hdui⟩
      have hb := hbounds_fn hεi hδi htwi hu0i hlei hdui
      refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, fun {p a b t} hp hab ↦ ?_⟩
      · simpa only [μₗ, μᵣ, neg_mul, mul_assoc] using hb.1 x t
      · simpa only [μₗ, μᵣ, neg_mul, mul_assoc] using hb.2.1 x t
      · simpa only [μₗ, μᵣ, mul_assoc] using hb.2.2 hp hab
    exact tendsto_pair_pointwise_and_lp_loc_of_rates
      (fun i t' x' ↦ -η_f i (-(x' - s * t') / Real.sqrt (s * δ i)))
      (fun i t' x' ↦ u_f i (-(x' - s * t') / Real.sqrt (s * δ i))) hμl hμr hpt_all

/-- **Weak-friction `firstMax`-normalized Peregrine–Boussinesq convergence (`s > 1`,
`0 < ε / √(s δ) < c₀`)**: existence, uniqueness, persistent underdamped oscillatory tail, uniform
two-sided exponential pointwise and `L^p_loc` shock-error bounds, and strong convergence as
`ε → 0`, `δ = o(ε)`. -/
theorem peregrine_twoShock_firstMax_convergence {s : ℝ} (hs : 1 < s) :
    ∃ c₀ ∈ Ioo 0 (bistableCritDamping (pbForce s) (pbVelPlus s)),
      ∃ C kₗ kᵣ : ℝ, 0 < C ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      (∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ε / Real.sqrt (s * δ) < c₀ →
        ε ^ 2 < 4 * δ * s * pbAlpha s ∧
        (∃ η_p u_p : ℝ → ℝ,
          IsPeregrineTravelingWave ε δ s η_p u_p ∧
          (∀ τ, u_p τ ∈ Ioo 0 (pbBarrier s)) ∧
          (∀ τ, η_p τ = -u_p τ / (s - u_p τ)) ∧
          deriv u_p 0 = 0 ∧
          u_p 0 ∈ Ioo (pbVelPlus s) (pbBarrier s) ∧
          (∀ τ < 0, 0 < deriv u_p τ) ∧
          (∀ T : ℝ, (∃ τ₁ > T, pbVelPlus s < u_p τ₁) ∧ (∃ τ₂ > T, u_p τ₂ < pbVelPlus s)) ∧
          (∀ η_p' u_p' : ℝ → ℝ, IsPeregrineTravelingWave ε δ s η_p' u_p' →
            ∃! τ₀ : ℝ, ∀ τ, η_p' τ = η_p (τ + τ₀) ∧ u_p' τ = u_p (τ + τ₀)) ∧
          (∀ η_p' u_p' : ℝ → ℝ, IsPeregrineTravelingWave ε δ s η_p' u_p' →
            deriv u_p' 0 = 0 → u_p' 0 ∈ Ioo (pbVelPlus s) (pbBarrier s) →
            (∀ τ < 0, 0 < deriv u_p' τ) → η_p' = η_p ∧ u_p' = u_p)) ∧
        ∀ {η_p u_p : ℝ → ℝ}, IsPeregrineTravelingWave ε δ s η_p u_p →
          deriv u_p 0 = 0 → u_p 0 ∈ Ioo (pbVelPlus s) (pbBarrier s) →
          (∀ τ < 0, 0 < deriv u_p τ) →
          (∀ T : ℝ, (∃ τ₁ > T, pbVelPlus s < u_p τ₁) ∧ (∃ τ₂ > T, u_p τ₂ < pbVelPlus s)) ∧
          let H : ℝ → ℝ → ℝ := fun t x ↦ -η_p (-(x - s * t) / Real.sqrt (s * δ))
          let U : ℝ → ℝ → ℝ := fun t x ↦ u_p (-(x - s * t) / Real.sqrt (s * δ))
          (∀ x t : ℝ,
            |H t x - elShockWave (pbElevPlus s) 0 s x t| ≤
              if x < s * t then C * Real.exp (kᵣ * (ε / (s * δ)) * (x - s * t))
              else C * Real.exp (-kₗ / Real.sqrt (s * δ) * (x - s * t))) ∧
          (∀ x t : ℝ,
            |U t x - elShockWave (pbVelPlus s) 0 s x t| ≤
              if x < s * t then C * Real.exp (kᵣ * (ε / (s * δ)) * (x - s * t))
              else C * Real.exp (-kₗ / Real.sqrt (s * δ) * (x - s * t))) ∧
          (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
            ∫ x in a..b, |H t x - elShockWave (pbElevPlus s) 0 s x t| ^ p ≤
              C ^ p * ((s * δ) / (p * kᵣ * ε) + Real.sqrt (s * δ) / (p * kₗ)) ∧
            ∫ x in a..b, |U t x - elShockWave (pbVelPlus s) 0 s x t| ^ p ≤
              C ^ p * ((s * δ) / (p * kᵣ * ε) + Real.sqrt (s * δ) / (p * kₗ)))) ∧
      ∀ {ι : Type*} {l : Filter ι} {ε δ : ι → ℝ} {η_f u_f : ι → ℝ → ℝ},
        (∀ᶠ i in l, 0 < ε i ∧ 0 < δ i ∧ ε i / Real.sqrt (s * δ i) < c₀) →
        Tendsto ε l (𝓝 0) →
        Tendsto (fun i ↦ δ i / ε i) l (𝓝 0) →
        (∀ᶠ i in l, IsPeregrineTravelingWave (ε i) (δ i) s (η_f i) (u_f i) ∧
          deriv (u_f i) 0 = 0 ∧
          u_f i 0 ∈ Ioo (pbVelPlus s) (pbBarrier s) ∧
          (∀ τ < 0, 0 < deriv (u_f i) τ)) →
        (∀ x t : ℝ, x ≠ s * t →
          Tendsto (fun i ↦ -η_f i (-(x - s * t) / Real.sqrt (s * δ i))) l
            (𝓝 (elShockWave (pbElevPlus s) 0 s x t)) ∧
          Tendsto (fun i ↦ u_f i (-(x - s * t) / Real.sqrt (s * δ i))) l
            (𝓝 (elShockWave (pbVelPlus s) 0 s x t))) ∧
        (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
          Tendsto (fun i ↦ ∫ x in a..b,
              |-η_f i (-(x - s * t) / Real.sqrt (s * δ i)) -
                elShockWave (pbElevPlus s) 0 s x t| ^ p) l (𝓝 0) ∧
          Tendsto (fun i ↦ ∫ x in a..b,
              |u_f i (-(x - s * t) / Real.sqrt (s * δ i)) -
                elShockWave (pbVelPlus s) 0 s x t| ^ p) l (𝓝 0)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hB := hasBistableForceHyp_pbForce hs
  obtain ⟨c₀, hc₀, _, _, _, _, _, _, C_u, kₗ, kᵣ, _, _, _, _, _, hCu, hkₗ, hkᵣ, _, hfm⟩ :=
    bistable_propsize_and_firstMax_envelope isOpen_Iio (pb_barrier_Icc_subset hs)
      (contDiffOn_pbForce s) hB
  let C : ℝ := max C_u (C_u * (s / ((s - pbBarrier s) * (s - pbVelPlus s))))
  have hC_pos : 0 < C := lt_of_lt_of_le hCu (le_max_left _ _)
  have hbounds_fn : ∀ {ε δ : ℝ} {η_p u_p : ℝ → ℝ},
      0 < ε → 0 < δ → ε / Real.sqrt (s * δ) < c₀ →
      IsPeregrineTravelingWave ε δ s η_p u_p → deriv u_p 0 = 0 →
      u_p 0 ∈ Ioo (pbVelPlus s) (pbBarrier s) → (∀ τ < 0, 0 < deriv u_p τ) →
      (∀ T : ℝ, (∃ τ₁ > T, pbVelPlus s < u_p τ₁) ∧ (∃ τ₂ > T, u_p τ₂ < pbVelPlus s)) ∧
      let H : ℝ → ℝ → ℝ := fun t x ↦ -η_p (-(x - s * t) / Real.sqrt (s * δ))
      let U : ℝ → ℝ → ℝ := fun t x ↦ u_p (-(x - s * t) / Real.sqrt (s * δ))
      (∀ x t : ℝ,
        |H t x - elShockWave (pbElevPlus s) 0 s x t| ≤
          if x < s * t then C * Real.exp (kᵣ * (ε / (s * δ)) * (x - s * t))
          else C * Real.exp (-kₗ / Real.sqrt (s * δ) * (x - s * t))) ∧
      (∀ x t : ℝ,
        |U t x - elShockWave (pbVelPlus s) 0 s x t| ≤
          if x < s * t then C * Real.exp (kᵣ * (ε / (s * δ)) * (x - s * t))
          else C * Real.exp (-kₗ / Real.sqrt (s * δ) * (x - s * t))) ∧
      (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
        ∫ x in a..b, |H t x - elShockWave (pbElevPlus s) 0 s x t| ^ p ≤
          C ^ p * ((s * δ) / (p * kᵣ * ε) + Real.sqrt (s * δ) / (p * kₗ)) ∧
        ∫ x in a..b, |U t x - elShockWave (pbVelPlus s) 0 s x t| ^ p ≤
          C ^ p * ((s * δ) / (p * kᵣ * ε) + Real.sqrt (s * δ) / (p * kₗ))) := by
    intro ε δ η_p u_p hε hδ hc_lt htw hd0 hu0 hdu_pos
    have hsd : 0 < s * δ := mul_pos hs0 hδ
    have hr_pos : 0 < Real.sqrt (s * δ) := Real.sqrt_pos.mpr hsd
    have hc_pos : 0 < ε / Real.sqrt (s * δ) := div_pos hε hr_pos
    have hunder : ε ^ 2 < 4 * δ * s * pbAlpha s :=
      (damping_lt_bistableCritDamping_iff hs hε hδ).mp (hc_lt.trans hc₀.2)
    have hosc := oscillatory_tail_of_peregrine_underdamped hs htw hunder
    obtain ⟨hu_Ioo, _, hode, hu_bot, hu_top⟩ := pb_solution_confinement hs hε hδ htw
    obtain ⟨_, _, _, hleft_u, hright_u⟩ :=
      hfm ⟨hc_pos, hc_lt⟩ hode hu_Ioo hu_bot hu_top hd0 hu0 hdu_pos
    let μₗ : ℝ := kᵣ * (ε / (s * δ))
    let μᵣ : ℝ := kₗ / Real.sqrt (s * δ)
    have hμl_pos : 0 < μₗ := by dsimp [μₗ]; positivity
    have hμr_pos : 0 < μᵣ := by dsimp [μᵣ]; positivity
    have hμl_le : μₗ * Real.sqrt (s * δ) ≤ kᵣ * (ε / Real.sqrt (s * δ)) := by
      dsimp [μₗ]
      have hsq : Real.sqrt (s * δ) * Real.sqrt (s * δ) = s * δ := Real.mul_self_sqrt hsd.le
      calc kᵣ * (ε / (s * δ)) * Real.sqrt (s * δ)
          = kᵣ * (ε * Real.sqrt (s * δ) / (Real.sqrt (s * δ) * Real.sqrt (s * δ))) := by
              rw [hsq]; ring
        _ = kᵣ * (ε / Real.sqrt (s * δ)) := by field_simp [hr_pos.ne']
        _ ≤ kᵣ * (ε / Real.sqrt (s * δ)) := le_rfl
    have hμr_le : μᵣ * Real.sqrt (s * δ) ≤ kₗ := by
      dsimp [μᵣ]; rw [div_mul_cancel₀ _ hr_pos.ne']
    have hres := peregrine_rescaled_bounds_of_envelope hs hε hδ htw hCu hμl_pos hμr_pos
      (fun τ hτ ↦ (hleft_u τ hτ).2) (fun τ hτ ↦ by simpa only [neg_mul] using hright_u τ hτ)
      hμl_le hμr_le
    refine ⟨hosc, ?_, ?_, fun {p a b t} hp hab ↦ ?_⟩
    · intro x t; simpa only [μₗ, μᵣ, neg_div] using hres.1 x t
    · intro x t; simpa only [μₗ, μᵣ, neg_div] using hres.2.1 x t
    · have heq_lp : 1 / (p * μₗ) + 1 / (p * μᵣ) =
          (s * δ) / (p * kᵣ * ε) + Real.sqrt (s * δ) / (p * kₗ) := by
        dsimp [μₗ, μᵣ]; field_simp [hr_pos.ne', hs0.ne', hδ.ne', hε.ne', hkᵣ.ne', hkₗ.ne']
      rw [← heq_lp]
      exact hres.2.2 hp hab
  refine ⟨c₀, hc₀, C, kₗ, kᵣ, hC_pos, hkₗ, hkᵣ,
    fun {ε δ} hε hδ hc_lt ↦ ⟨?_, ?_, hbounds_fn hε hδ hc_lt⟩, ?_⟩
  · exact (damping_lt_bistableCritDamping_iff hs hε hδ).mp (hc_lt.trans hc₀.2)
  · have hc_pos : 0 < ε / Real.sqrt (s * δ) := div_pos hε (Real.sqrt_pos.mpr (mul_pos hs0 hδ))
    obtain ⟨u_p, ⟨hu_ode, hu_Ioo, hu_bot, hu_top, hd0, hu0, hdu_pos⟩, huniq_fm⟩ :=
      exists_unique_firstMax_bistable_heteroclinic isOpen_Iio (pb_barrier_Icc_subset hs)
        (contDiffOn_pbForce s) hB ⟨hc_pos, hc_lt.trans hc₀.2⟩
    let η_p : ℝ → ℝ := fun τ ↦ -u_p τ / (s - u_p τ)
    have hu_lt : ∀ τ, u_p τ < s := fun τ ↦ (hu_Ioo τ).2.trans (pbBarrier_spec hs).1.2
    have htw := (isPeregrineTravelingWave_iff_ode hs hε hδ).mpr
      ⟨hu_lt, fun _ ↦ rfl, hu_ode, hu_bot, hu_top⟩
    have hunder : ε ^ 2 < 4 * δ * s * pbAlpha s :=
      (damping_lt_bistableCritDamping_iff hs hε hδ).mp (hc_lt.trans hc₀.2)
    have hosc := oscillatory_tail_of_peregrine_underdamped hs htw hunder
    obtain ⟨_, _, _, _, _, _, _, huniq₀⟩ := exists_unique_peregrine_travelingWave hs hε hδ
    obtain ⟨τ_m, hτ_m, _⟩ := huniq₀ η_p u_p htw
    refine ⟨η_p, u_p, htw, hu_Ioo, fun _ ↦ rfl, hd0, hu0, hdu_pos, hosc,
      fun η_p' u_p' htw' ↦ ?_, fun η_p' u_p' htw' hd'0 hu'0 hdu'_pos ↦ ?_⟩
    · obtain ⟨τ', hτ', huniq'⟩ := huniq₀ η_p' u_p' htw'
      refine ⟨τ' - τ_m, fun τ ↦ ⟨?_, ?_⟩, fun τ₀' hτ₀' ↦ ?_⟩
      · rw [(hτ' τ).1, (hτ_m (τ + (τ' - τ_m))).1]; ring_nf
      · rw [(hτ' τ).2, (hτ_m (τ + (τ' - τ_m))).2]; ring_nf
      · have h1 : τ₀' + τ_m = τ' := huniq' (τ₀' + τ_m) fun τ ↦
          ⟨by rw [(hτ₀' τ).1, (hτ_m (τ + τ₀')).1]; ring_nf,
           by rw [(hτ₀' τ).2, (hτ_m (τ + τ₀')).2]; ring_nf⟩
        linarith only [h1]
    · obtain ⟨hu'_Ioo, hη'_eq, hu'_ode, hu'_bot, hu'_top⟩ :=
        pb_solution_confinement hs hε hδ htw'
      have hu'_eq : u_p' = u_p := huniq_fm u_p'
        ⟨hu'_ode, hu'_Ioo, hu'_bot, hu'_top, hd'0, hu'0, hdu'_pos⟩
      refine ⟨funext fun τ ↦ ?_, hu'_eq⟩
      rw [hη'_eq τ, hu'_eq]
  · intro ι l ε δ η_f u_f hpos hε_lim hδ_o hfam
    obtain ⟨_, hμl, hμr⟩ := tendsto_moderate_dispersion_rates hs0 hkₗ hkᵣ
      (hpos.mono fun _ h ↦ h.1) (hpos.mono fun _ h ↦ h.2.1) hε_lim hδ_o
    let μₗ : ι → ℝ := fun i ↦ kᵣ * (ε i / (s * δ i))
    let μᵣ : ι → ℝ := fun i ↦ kₗ / Real.sqrt (s * δ i)
    have hpt_all : ∀ᶠ i in l,
        (∀ x t : ℝ,
          |-η_f i (-(x - s * t) / Real.sqrt (s * δ i)) -
            elShockWave (pbElevPlus s) 0 s x t| ≤
          if x < s * t then C * Real.exp (μₗ i * (x - s * t))
          else C * Real.exp (-(μᵣ i) * (x - s * t))) ∧
        (∀ x t : ℝ,
          |u_f i (-(x - s * t) / Real.sqrt (s * δ i)) -
            elShockWave (pbVelPlus s) 0 s x t| ≤
          if x < s * t then C * Real.exp (μₗ i * (x - s * t))
          else C * Real.exp (-(μᵣ i) * (x - s * t))) ∧
        (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
          ∫ x in a..b, |-η_f i (-(x - s * t) / Real.sqrt (s * δ i)) -
            elShockWave (pbElevPlus s) 0 s x t| ^ p ≤
            C ^ p * (1 / (p * μₗ i) + 1 / (p * μᵣ i)) ∧
          ∫ x in a..b, |u_f i (-(x - s * t) / Real.sqrt (s * δ i)) -
            elShockWave (pbVelPlus s) 0 s x t| ^ p ≤
            C ^ p * (1 / (p * μₗ i) + 1 / (p * μᵣ i))) := by
      filter_upwards [hpos, hfam] with i ⟨hεi, hδi, hci⟩ ⟨htwi, hd0i, hu0i, hdui⟩
      have hb := hbounds_fn hεi hδi hci htwi hd0i hu0i hdui
      refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, fun {p a b t} hp hab ↦ ?_⟩
      · simpa only [μₗ, μᵣ, neg_div] using hb.2.1 x t
      · simpa only [μₗ, μᵣ, neg_div] using hb.2.2.1 x t
      · have hlp := hb.2.2.2 (t := t) hp hab
        have hsdi : 0 < s * δ i := mul_pos hs0 hδi
        have hri : 0 < Real.sqrt (s * δ i) := Real.sqrt_pos.mpr hsdi
        have heq_lp : 1 / (p * μₗ i) + 1 / (p * μᵣ i) =
            (s * δ i) / (p * kᵣ * ε i) + Real.sqrt (s * δ i) / (p * kₗ) := by
          dsimp [μₗ, μᵣ]; field_simp [hri.ne', hs0.ne', hδi.ne', hεi.ne', hkᵣ.ne', hkₗ.ne']
        rw [heq_lp]; exact hlp
    exact tendsto_pair_pointwise_and_lp_loc_of_rates
      (fun i t' x' ↦ -η_f i (-(x' - s * t') / Real.sqrt (s * δ i)))
      (fun i t' x' ↦ u_f i (-(x' - s * t') / Real.sqrt (s * δ i))) hμl hμr hpt_all

/-- **Left-moving Peregrine–Boussinesq convergence (`s < -1`, all `ε, δ > 0`)**: reflected via
`peregrine_reflection_symmetry` and `exists_unique_left_peregrine_travelingWave`, giving
existence, uniqueness, uniform pointwise and `L^p_loc` bounds, and strong convergence as
`ε → 0`, `δ = o(ε)` to
`(elShockWave 0 (pbElevPlus (-s)) s x t, elShockWave 0 (-pbVelPlus (-s)) s x t)`. -/
theorem peregrine_left_convergence {s : ℝ} (hs : s < -1) :
    ∃ C kₗ kᵣ : ℝ, 0 < C ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
        (∃ η_p u_p : ℝ → ℝ,
          IsPeregrineBoussinesqSol ε δ
            (fun t x ↦ -η_p ((x - s * t) / Real.sqrt (-s * δ)))
            (fun t x ↦ u_p ((x - s * t) / Real.sqrt (-s * δ))) ∧
          IsPeregrineTravelingWave ε δ (-s) η_p (fun ξ ↦ -u_p ξ) ∧
          (∀ ξ, u_p ξ ∈ Ioo (-pbBarrier (-s)) 0) ∧
          (∀ ξ, η_p ξ = u_p ξ / (-s + u_p ξ)) ∧
          Tendsto η_p atBot (𝓝 0) ∧ Tendsto η_p atTop (𝓝 (-pbElevPlus (-s))) ∧
          Tendsto u_p atBot (𝓝 0) ∧ Tendsto u_p atTop (𝓝 (-pbVelPlus (-s))) ∧
          u_p 0 = -pbVelPlus (-s) / 2 ∧
          (∀ ξ ≤ 0, -pbVelPlus (-s) / 2 ≤ u_p ξ) ∧
          (∀ ξ ≤ 0, deriv u_p ξ < 0) ∧
          (∀ η_p' u_p' : ℝ → ℝ, IsPeregrineTravelingWave ε δ (-s) η_p' (fun ξ ↦ -u_p' ξ) →
            ∃! ξ₀ : ℝ, ∀ ξ, η_p' ξ = η_p (ξ + ξ₀) ∧ u_p' ξ = u_p (ξ + ξ₀)) ∧
          (∀ η_p' u_p' : ℝ → ℝ, IsPeregrineTravelingWave ε δ (-s) η_p' (fun ξ ↦ -u_p' ξ) →
            u_p' 0 = -pbVelPlus (-s) / 2 → (∀ ξ ≤ 0, -pbVelPlus (-s) / 2 ≤ u_p' ξ) →
            (∀ ξ ≤ 0, deriv u_p' ξ < 0) → η_p' = η_p ∧ u_p' = u_p)) ∧
        ∀ {η_p u_p : ℝ → ℝ}, IsPeregrineTravelingWave ε δ (-s) η_p (fun ξ ↦ -u_p ξ) →
          u_p 0 = -pbVelPlus (-s) / 2 → (∀ ξ ≤ 0, -pbVelPlus (-s) / 2 ≤ u_p ξ) →
          (∀ ξ ≤ 0, deriv u_p ξ < 0) →
          let R_md := min ((1 / (-s)) * (ε / δ)) (1 / ε)
          let H : ℝ → ℝ → ℝ := fun t x ↦ -η_p ((x - s * t) / Real.sqrt (-s * δ))
          let U : ℝ → ℝ → ℝ := fun t x ↦ u_p ((x - s * t) / Real.sqrt (-s * δ))
          (∀ x t : ℝ,
            |H t x - elShockWave 0 (pbElevPlus (-s)) s x t| ≤
              if x < s * t then C * Real.exp (kₗ * R_md * (x - s * t))
              else C * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
          (∀ x t : ℝ,
            |U t x - elShockWave 0 (-pbVelPlus (-s)) s x t| ≤
              if x < s * t then C * Real.exp (kₗ * R_md * (x - s * t))
              else C * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
          (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
            ∫ x in a..b, |H t x - elShockWave 0 (pbElevPlus (-s)) s x t| ^ p ≤
              C ^ p * (1 / (p * kₗ * R_md) + 1 / (p * kᵣ * R_md)) ∧
            ∫ x in a..b, |U t x - elShockWave 0 (-pbVelPlus (-s)) s x t| ^ p ≤
              C ^ p * (1 / (p * kₗ * R_md) + 1 / (p * kᵣ * R_md)))) ∧
      ∀ {ι : Type*} {l : Filter ι} {ε δ : ι → ℝ} {η_f u_f : ι → ℝ → ℝ},
        (∀ᶠ i in l, 0 < ε i ∧ 0 < δ i) →
        Tendsto ε l (𝓝 0) →
        Tendsto (fun i ↦ δ i / ε i) l (𝓝 0) →
        (∀ᶠ i in l, IsPeregrineTravelingWave (ε i) (δ i) (-s) (η_f i) (fun ξ ↦ -u_f i ξ) ∧
          u_f i 0 = -pbVelPlus (-s) / 2 ∧
          (∀ ξ ≤ 0, -pbVelPlus (-s) / 2 ≤ u_f i ξ) ∧
          (∀ ξ ≤ 0, deriv (u_f i) ξ < 0)) →
        (∀ x t : ℝ, x ≠ s * t →
          Tendsto (fun i ↦ -η_f i ((x - s * t) / Real.sqrt (-s * δ i))) l
            (𝓝 (elShockWave 0 (pbElevPlus (-s)) s x t)) ∧
          Tendsto (fun i ↦ u_f i ((x - s * t) / Real.sqrt (-s * δ i))) l
            (𝓝 (elShockWave 0 (-pbVelPlus (-s)) s x t))) ∧
        (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
          Tendsto (fun i ↦ ∫ x in a..b,
              |-η_f i ((x - s * t) / Real.sqrt (-s * δ i)) -
                elShockWave 0 (pbElevPlus (-s)) s x t| ^ p) l (𝓝 0) ∧
          Tendsto (fun i ↦ ∫ x in a..b,
              |u_f i ((x - s * t) / Real.sqrt (-s * δ i)) -
                elShockWave 0 (-pbVelPlus (-s)) s x t| ^ p) l (𝓝 0)) := by
  have hs' : 1 < -s := by linarith only [hs]
  have hs'0 : 0 < -s := zero_lt_one.trans hs'
  have hB := hasBistableForceHyp_pbForce hs'
  obtain ⟨C_u, kₗ, kᵣ, hCu, hkₗ, hkᵣ, henv⟩ :=
    bistable_midpoint_uniform_envelope isOpen_Iio (pb_barrier_Icc_subset hs')
      (contDiffOn_pbForce (-s)) hB
  let C : ℝ := max C_u (C_u * (-s / ((-s - pbBarrier (-s)) * (-s - pbVelPlus (-s)))))
  have hC_pos : 0 < C := lt_of_lt_of_le hCu (le_max_left _ _)
  have hbounds_fn : ∀ {ε δ : ℝ} {η_p u_p : ℝ → ℝ}, 0 < ε → 0 < δ →
      IsPeregrineTravelingWave ε δ (-s) η_p (fun ξ ↦ -u_p ξ) →
      u_p 0 = -pbVelPlus (-s) / 2 → (∀ ξ ≤ 0, -pbVelPlus (-s) / 2 ≤ u_p ξ) →
      (∀ ξ ≤ 0, deriv u_p ξ < 0) →
      let R_md := min ((1 / (-s)) * (ε / δ)) (1 / ε)
      let H : ℝ → ℝ → ℝ := fun t x ↦ -η_p ((x - s * t) / Real.sqrt (-s * δ))
      let U : ℝ → ℝ → ℝ := fun t x ↦ u_p ((x - s * t) / Real.sqrt (-s * δ))
      (∀ x t : ℝ,
        |H t x - elShockWave 0 (pbElevPlus (-s)) s x t| ≤
          if x < s * t then C * Real.exp (kₗ * R_md * (x - s * t))
          else C * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
      (∀ x t : ℝ,
        |U t x - elShockWave 0 (-pbVelPlus (-s)) s x t| ≤
          if x < s * t then C * Real.exp (kₗ * R_md * (x - s * t))
          else C * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
      (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
        ∫ x in a..b, |H t x - elShockWave 0 (pbElevPlus (-s)) s x t| ^ p ≤
          C ^ p * (1 / (p * kₗ * R_md) + 1 / (p * kᵣ * R_md)) ∧
        ∫ x in a..b, |U t x - elShockWave 0 (-pbVelPlus (-s)) s x t| ^ p ≤
          C ^ p * (1 / (p * kₗ * R_md) + 1 / (p * kᵣ * R_md))) := by
    intro ε δ η_p u_p hε hδ htw hu0 hu_ge hdu_neg R_md H U
    let u_r : ℝ → ℝ := fun ξ ↦ -u_p ξ
    obtain ⟨hu_Ioo, _, hode, hu_bot, hu_top⟩ := pb_solution_confinement hs' hε hδ htw
    have hdu_pos : ∀ τ ≤ 0, 0 < deriv u_r τ := fun τ hτ ↦ by
      change 0 < deriv (-u_p) τ; rw [deriv.neg]; linarith only [hdu_neg τ hτ]
    have hc : 0 < ε / Real.sqrt (-s * δ) := div_pos hε (Real.sqrt_pos.mpr (mul_pos hs'0 hδ))
    obtain ⟨hleft_u, hright_u⟩ := henv hc hode hu_Ioo hu_bot hu_top
      (by linarith only [hu0])
      (fun τ hτ ↦ by linarith only [hu_ge τ hτ])
      hdu_pos
    have hα_pos : 0 < 1 / Real.sqrt (-s) := one_div_pos.mpr (Real.sqrt_pos.mpr hs'0)
    have hβ_pos : 0 < Real.sqrt (-s) := Real.sqrt_pos.mpr hs'0
    obtain ⟨hR_pos, hr_ge, hl_ge⟩ := moderate_dispersion_rate_ge hα_pos hβ_pos hkₗ hkᵣ hε hδ
    have hc_eq : (1 / Real.sqrt (-s)) * ε / Real.sqrt δ = ε / Real.sqrt (-s * δ) := by
      rw [Real.sqrt_mul hs'0.le]; field_simp [(Real.sqrt_pos.mpr hs'0).ne']
    have hr_eq : Real.sqrt (-s) * Real.sqrt δ = Real.sqrt (-s * δ) := (Real.sqrt_mul hs'0.le δ).symm
    have hRmd_eq : min ((1 / Real.sqrt (-s) / Real.sqrt (-s)) * (ε / δ))
        ((1 / (1 / Real.sqrt (-s) * Real.sqrt (-s))) * (1 / ε)) = R_md := by
      have hsq : Real.sqrt (-s) * Real.sqrt (-s) = -s := Real.mul_self_sqrt hs'0.le
      have h1 : 1 / Real.sqrt (-s) / Real.sqrt (-s) = 1 / (-s) := by rw [div_div, hsq]
      have h2 : 1 / (1 / Real.sqrt (-s) * Real.sqrt (-s)) = 1 := by
        field_simp [(Real.sqrt_pos.mpr hs'0).ne']
      rw [h1, h2, one_mul]
    rw [hRmd_eq] at hR_pos
    rw [hc_eq, hr_eq, hRmd_eq] at hr_ge hl_ge
    have hr_pos : 0 < Real.sqrt (-s * δ) := Real.sqrt_pos.mpr (mul_pos hs'0 hδ)
    have hμl_le : kₗ * R_md * Real.sqrt (-s * δ) ≤
        kₗ * min 1 (1 / (ε / Real.sqrt (-s * δ))) :=
      (le_div_iff₀ hr_pos).mp (by simpa [mul_assoc] using hl_ge)
    have hμr_le : kᵣ * R_md * Real.sqrt (-s * δ) ≤
        kᵣ * min (ε / Real.sqrt (-s * δ)) (1 / max (ε / Real.sqrt (-s * δ)) 1) :=
      (le_div_iff₀ hr_pos).mp (by simpa [mul_assoc] using hr_ge)
    have hres := peregrine_left_rescaled_bounds_of_envelope hs hε hδ htw hCu
      (mul_pos hkₗ hR_pos) (mul_pos hkᵣ hR_pos) (fun τ hτ ↦ (hleft_u τ hτ).2)
      (fun τ hτ ↦ by simpa only [neg_mul] using hright_u τ hτ) hμl_le hμr_le
    refine ⟨?_, ?_, fun {p a b t} hp hab ↦ ?_⟩
    · intro x t; simpa only [C, H, U, neg_mul, mul_assoc] using hres.1 x t
    · intro x t; simpa only [C, H, U, neg_mul, mul_assoc] using hres.2.1 x t
    · simp only [mul_assoc]; exact hres.2.2 hp hab
  refine ⟨C, kₗ, kᵣ, hC_pos, hkₗ, hkᵣ, fun {ε δ} hε hδ ↦ ⟨?_, hbounds_fn hε hδ⟩, ?_⟩
  · have hc : 0 < ε / Real.sqrt (-s * δ) := div_pos hε (Real.sqrt_pos.mpr (mul_pos hs'0 hδ))
    obtain ⟨u_r, ⟨hu_ode, hu_Ioo, hu_bot, hu_top, hur0, hur_le, hdur_pos⟩, huniq_mid⟩ :=
      exists_unique_midpoint_bistable_heteroclinic isOpen_Iio (pb_barrier_Icc_subset hs')
        (contDiffOn_pbForce (-s)) hB hc
    let η_p : ℝ → ℝ := fun ξ ↦ -u_r ξ / (-s - u_r ξ)
    let u_p : ℝ → ℝ := fun ξ ↦ -u_r ξ
    have hur_lt : ∀ ξ, u_r ξ < -s := fun ξ ↦ (hu_Ioo ξ).2.trans (pbBarrier_spec hs').1.2
    have htw_r : IsPeregrineTravelingWave ε δ (-s) η_p (fun ξ ↦ -u_p ξ) := by
      have heq : (fun ξ ↦ -u_p ξ) = u_r := funext fun ξ ↦ by dsimp [u_p]; ring
      rw [heq]
      exact (isPeregrineTravelingWave_iff_ode hs' hε hδ).mpr
        ⟨hur_lt, fun _ ↦ rfl, hu_ode, hu_bot, hu_top⟩
    have htw_r' := isPeregrineTravelingWave_iff.mp htw_r
    have hsol_l : IsPeregrineBoussinesqSol ε δ
        (fun t x ↦ -η_p ((x - s * t) / Real.sqrt (-s * δ)))
        (fun t x ↦ u_p ((x - s * t) / Real.sqrt (-s * δ))) := by
      have h1 := isPeregrineLeft_sol_iff.mpr htw_r'.2.2.1
      simpa only [u_p, neg_neg] using h1
    obtain ⟨_, _, _, _, _, _, _, huniq₀⟩ := exists_unique_peregrine_travelingWave hs' hε hδ
    obtain ⟨ξ_m, hξ_m, _⟩ := huniq₀ η_p (fun ξ ↦ -u_p ξ) htw_r
    refine ⟨η_p, u_p, hsol_l, htw_r,
      fun ξ ↦ ⟨neg_lt_neg (hu_Ioo ξ).2, neg_lt_zero.mpr (hu_Ioo ξ).1⟩,
      fun ξ ↦ by dsimp [η_p, u_p]; ring,
      htw_r'.2.2.2.2.1, htw_r'.2.2.2.2.2.1,
      by simpa [u_p] using hu_bot.neg, by simpa [u_p] using hu_top.neg,
      by dsimp [u_p]; linarith only [hur0],
      fun ξ hξ ↦ by dsimp [u_p]; linarith only [hur_le ξ hξ],
      fun ξ hξ ↦ by
        have heq : deriv (-u_r) ξ = -deriv u_r ξ := deriv.neg
        change deriv (-u_r) ξ < 0; rw [heq]; linarith only [hdur_pos ξ hξ],
      fun η_p' u_p' htw' ↦ ?_, fun η_p' u_p' htw' hu'0 hu'_ge hdu'_neg ↦ ?_⟩
    · obtain ⟨ξ', hξ', huniq'⟩ := huniq₀ η_p' (fun ξ ↦ -u_p' ξ) htw'
      refine ⟨ξ' - ξ_m, fun ξ ↦ ⟨?_, ?_⟩, fun ξ₀' hξ₀' ↦ ?_⟩
      · rw [(hξ' ξ).1, (hξ_m (ξ + (ξ' - ξ_m))).1]; ring_nf
      · have h1 := (hξ' ξ).2
        have h2 := (hξ_m (ξ + (ξ' - ξ_m))).2
        rw [show ξ + ξ' = (ξ + (ξ' - ξ_m)) + ξ_m by ring] at h1
        rw [← h2] at h1; linarith only [h1]
      · have h1 : ξ₀' + ξ_m = ξ' := huniq' (ξ₀' + ξ_m) fun ξ ↦
          ⟨by rw [(hξ₀' ξ).1, (hξ_m (ξ + ξ₀')).1]; ring_nf,
           by have ha := (hξ₀' ξ).2; have hb := (hξ_m (ξ + ξ₀')).2
              rw [show ξ + (ξ₀' + ξ_m) = (ξ + ξ₀') + ξ_m by ring]; linarith only [ha, hb]⟩
        linarith only [h1]
    · obtain ⟨hu'_Ioo, hη'_eq, hu'_ode, hu'_bot, hu'_top⟩ :=
        pb_solution_confinement hs' hε hδ htw'
      have hdu'_pos : ∀ ξ ≤ 0, 0 < deriv (fun z ↦ -u_p' z) ξ := fun ξ hξ ↦ by
        change 0 < deriv (-u_p') ξ; rw [deriv.neg]; linarith only [hdu'_neg ξ hξ]
      have hu'_eq_r : (fun ξ ↦ -u_p' ξ) = u_r := huniq_mid (fun ξ ↦ -u_p' ξ)
        ⟨hu'_ode, hu'_Ioo, hu'_bot, hu'_top, by linarith only [hu'0, hur0],
          fun ξ hξ ↦ by linarith only [hu'_ge ξ hξ], hdu'_pos⟩
      have hu'_eq : u_p' = u_p := funext fun ξ ↦ by
        have h1 := congrFun hu'_eq_r ξ; dsimp [u_p]; linarith only [h1]
      refine ⟨funext fun ξ ↦ ?_, hu'_eq⟩
      rw [hη'_eq ξ, congrFun hu'_eq_r ξ]
  · intro ι l ε δ η_f u_f hpos hε_lim hδ_o hfam
    obtain ⟨h_rmd, _, _⟩ := tendsto_moderate_dispersion_rates hs'0 hkₗ hkᵣ
      (hpos.mono fun _ h ↦ h.1) (hpos.mono fun _ h ↦ h.2) hε_lim hδ_o
    let μₗ : ι → ℝ := fun i ↦ kₗ * min ((1 / (-s)) * (ε i / δ i)) (1 / ε i)
    let μᵣ : ι → ℝ := fun i ↦ kᵣ * min ((1 / (-s)) * (ε i / δ i)) (1 / ε i)
    have hμl : Tendsto μₗ l atTop := h_rmd.const_mul_atTop hkₗ
    have hμr : Tendsto μᵣ l atTop := h_rmd.const_mul_atTop hkᵣ
    have hpt_all : ∀ᶠ i in l,
        (∀ x t : ℝ,
          |-η_f i ((x - s * t) / Real.sqrt (-s * δ i)) -
            elShockWave 0 (pbElevPlus (-s)) s x t| ≤
          if x < s * t then C * Real.exp (μₗ i * (x - s * t))
          else C * Real.exp (-(μᵣ i) * (x - s * t))) ∧
        (∀ x t : ℝ,
          |u_f i ((x - s * t) / Real.sqrt (-s * δ i)) -
            elShockWave 0 (-pbVelPlus (-s)) s x t| ≤
          if x < s * t then C * Real.exp (μₗ i * (x - s * t))
          else C * Real.exp (-(μᵣ i) * (x - s * t))) ∧
        (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
          ∫ x in a..b, |-η_f i ((x - s * t) / Real.sqrt (-s * δ i)) -
            elShockWave 0 (pbElevPlus (-s)) s x t| ^ p ≤
            C ^ p * (1 / (p * μₗ i) + 1 / (p * μᵣ i)) ∧
          ∫ x in a..b, |u_f i ((x - s * t) / Real.sqrt (-s * δ i)) -
            elShockWave 0 (-pbVelPlus (-s)) s x t| ^ p ≤
            C ^ p * (1 / (p * μₗ i) + 1 / (p * μᵣ i))) := by
      filter_upwards [hpos, hfam] with i ⟨hεi, hδi⟩ ⟨htwi, hu0i, hgei, hdui⟩
      have hb := hbounds_fn hεi hδi htwi hu0i hgei hdui
      refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, fun {p a b t} hp hab ↦ ?_⟩
      · simpa only [μₗ, μᵣ, neg_mul, mul_assoc] using hb.1 x t
      · simpa only [μₗ, μᵣ, neg_mul, mul_assoc] using hb.2.1 x t
      · simpa only [μₗ, μᵣ, mul_assoc] using hb.2.2 hp hab
    exact tendsto_pair_pointwise_and_lp_loc_of_rates
      (fun i t' x' ↦ -η_f i ((x' - s * t') / Real.sqrt (-s * δ i)))
      (fun i t' x' ↦ u_f i ((x' - s * t') / Real.sqrt (-s * δ i))) hμl hμr hpt_all

/-! ### 3. Concrete Figure 6 Convergence Witness (`s = 2`, `δ(ε) = ε^{3/2}`) -/

/-- Concrete Figure 6 (`fig:convergence`, `mod-disp.tex` lines 1541–1548) convergence witness:
at `s = 2` and `δ(ε) = ε ^ (3 / 2)`, `pbVelPlus 2 = 3 - √3`, `pbElevPlus 2 = √3`, `pbAlpha 2 = 3`,
oscillations persist in the underdamped regime `ε² < 4 δ(ε) s α(s)` for `0 < ε < 576`, and both
midpoint-normalized and `firstMax`-normalized Peregrine traveling waves converge pointwise
(`x ≠ 2 t`) and in `L^p_loc` (`1 ≤ p`) to
`(elShockWave (Real.sqrt 3) 0 2 x t, elShockWave (3 - Real.sqrt 3) 0 2 x t)`. -/
theorem peregrine_fig_convergence_witness :
    let s : ℝ := 2
    let δ : ℝ → ℝ := fun ε ↦ ε ^ (3 / 2 : ℝ)
    pbVelPlus s = 3 - Real.sqrt 3 ∧ pbElevPlus s = Real.sqrt 3 ∧ pbAlpha s = 3 ∧
      IsShallowWaterRankineHugoniot (Real.sqrt 3) (3 - Real.sqrt 3) 0 0 s ∧
      IsShallowWaterLaxTwoShock (Real.sqrt 3) (3 - Real.sqrt 3) 0 0 s ∧
      Tendsto (fun ε ↦ δ ε / ε) (𝓝[>] 0) (𝓝 0) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 576, ε ^ 2 < 4 * δ ε * s * pbAlpha s) ∧
      ∃ η_md u_md η_fm u_fm : ℝ → ℝ → ℝ,
        (∀ ε > 0,
          IsPeregrineTravelingWave ε (δ ε) s (η_md ε) (u_md ε) ∧
          u_md ε 0 = (3 - Real.sqrt 3) / 2 ∧
          (∀ τ ≤ 0, u_md ε τ ≤ (3 - Real.sqrt 3) / 2) ∧
          (∀ τ ≤ 0, 0 < deriv (u_md ε) τ) ∧
          (ε < 576 → ∀ T : ℝ,
            (∃ τ₁ > T, 3 - Real.sqrt 3 < u_md ε τ₁) ∧
            (∃ τ₂ > T, u_md ε τ₂ < 3 - Real.sqrt 3))) ∧
        (∀ᶠ ε in 𝓝[>] 0,
          IsPeregrineTravelingWave ε (δ ε) s (η_fm ε) (u_fm ε) ∧
          deriv (u_fm ε) 0 = 0 ∧
          u_fm ε 0 ∈ Ioo (3 - Real.sqrt 3) (pbBarrier s) ∧
          (∀ τ < 0, 0 < deriv (u_fm ε) τ) ∧
          (∀ T : ℝ,
            (∃ τ₁ > T, 3 - Real.sqrt 3 < u_fm ε τ₁) ∧
            (∃ τ₂ > T, u_fm ε τ₂ < 3 - Real.sqrt 3))) ∧
        (∀ x t : ℝ, x ≠ s * t →
          Tendsto (fun ε ↦ -η_md ε (-(x - s * t) / Real.sqrt (s * δ ε))) (𝓝[>] 0)
            (𝓝 (elShockWave (Real.sqrt 3) 0 s x t)) ∧
          Tendsto (fun ε ↦ u_md ε (-(x - s * t) / Real.sqrt (s * δ ε))) (𝓝[>] 0)
            (𝓝 (elShockWave (3 - Real.sqrt 3) 0 s x t)) ∧
          Tendsto (fun ε ↦ -η_fm ε (-(x - s * t) / Real.sqrt (s * δ ε))) (𝓝[>] 0)
            (𝓝 (elShockWave (Real.sqrt 3) 0 s x t)) ∧
          Tendsto (fun ε ↦ u_fm ε (-(x - s * t) / Real.sqrt (s * δ ε))) (𝓝[>] 0)
            (𝓝 (elShockWave (3 - Real.sqrt 3) 0 s x t))) ∧
        (∀ {p a b t : ℝ}, 1 ≤ p → a ≤ b →
          Tendsto (fun ε ↦ ∫ x in a..b,
              |-η_md ε (-(x - s * t) / Real.sqrt (s * δ ε)) -
                elShockWave (Real.sqrt 3) 0 s x t| ^ p) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε ↦ ∫ x in a..b,
              |u_md ε (-(x - s * t) / Real.sqrt (s * δ ε)) -
                elShockWave (3 - Real.sqrt 3) 0 s x t| ^ p) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε ↦ ∫ x in a..b,
              |-η_fm ε (-(x - s * t) / Real.sqrt (s * δ ε)) -
                elShockWave (Real.sqrt 3) 0 s x t| ^ p) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε ↦ ∫ x in a..b,
              |u_fm ε (-(x - s * t) / Real.sqrt (s * δ ε)) -
                elShockWave (3 - Real.sqrt 3) 0 s x t| ^ p) (𝓝[>] 0) (𝓝 0)) := by
  intro s δ
  have hs : (1 : ℝ) < s := by norm_num [s]
  obtain ⟨hvel, helev, halpha, hrh, hlax, _⟩ := peregrine_s_eq_two_witness
  have hδ_pos : ∀ {ε : ℝ}, 0 < ε → 0 < δ ε := fun {ε} hε ↦ Real.rpow_pos_of_pos hε _
  have hδ_eq : ∀ {ε : ℝ}, 0 < ε → δ ε = ε * Real.sqrt ε := fun {ε} hε ↦ by
    dsimp [δ]
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hε, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hδ_o : Tendsto (fun ε ↦ δ ε / ε) (𝓝[>] 0) (𝓝 0) := by
    have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hsqrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
    rw [hδ_eq hε, mul_div_cancel_left₀ _ hε.ne']
  have hunder_576 : ∀ ε ∈ Ioo (0 : ℝ) 576, ε ^ 2 < 4 * δ ε * s * pbAlpha s := fun ε hε ↦ by
    have hrt_lt : Real.sqrt ε < 24 := by
      rw [show (24 : ℝ) = Real.sqrt 576 by
        rw [show (576 : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt hε.1.le hε.2
    have hε_lt : ε < 24 * Real.sqrt ε := by
      calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε.1.le).symm
        _ < 24 * Real.sqrt ε := mul_lt_mul_of_pos_right hrt_lt (Real.sqrt_pos.mpr hε.1)
    have h1 : ε ^ 2 < 24 * (ε * Real.sqrt ε) := by
      calc ε ^ 2 = ε * ε := by ring
        _ < ε * (24 * Real.sqrt ε) := mul_lt_mul_of_pos_left hε_lt hε.1
        _ = 24 * (ε * Real.sqrt ε) := by ring
    rw [hδ_eq hε.1, halpha]; dsimp [s]; linarith only [h1]
  have hc_lim : Tendsto (fun ε ↦ ε / Real.sqrt (s * δ ε)) (𝓝[>] 0) (𝓝 0) := by
    have hrt : Tendsto (fun ε ↦ Real.sqrt (Real.sqrt ε / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ Real.sqrt ε / 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((Real.continuous_sqrt.tendsto 0).div_const 2).mono_left nhdsWithin_le_nhds
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h0
    refine hrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
    have hsd : 0 < s * δ ε := mul_pos (by norm_num [s]) (hδ_pos hε)
    have hsq_eq : (Real.sqrt (Real.sqrt ε / 2)) ^ 2 = (ε / Real.sqrt (s * δ ε)) ^ 2 := by
      have hε_sq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
      calc Real.sqrt (Real.sqrt ε / 2) ^ 2
          = Real.sqrt ε / 2 := Real.sq_sqrt (by positivity)
        _ = ε ^ 2 / (2 * (ε * Real.sqrt ε)) := by
            conv_rhs => rw [show ε ^ 2 = (Real.sqrt ε * Real.sqrt ε) * ε by rw [hε_sq, sq]]
            field_simp [hε.ne', (Real.sqrt_pos.mpr hε).ne']
        _ = (ε / Real.sqrt (s * δ ε)) ^ 2 := by
            rw [div_pow, Real.sq_sqrt hsd.le, hδ_eq hε]
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg hε.le (Real.sqrt_nonneg _))).mp hsq_eq
  obtain ⟨_, _, _, _, _, _, hmd_all, hmd_conv⟩ := peregrine_twoShock_midpoint_convergence hs
  obtain ⟨c₀, hc₀, _, _, _, _, _, _, hfm_all, hfm_conv⟩ :=
    peregrine_twoShock_firstMax_convergence hs
  let η_md : ℝ → ℝ → ℝ := fun ε ↦
    if hε : 0 < ε then Classical.choose (hmd_all hε (hδ_pos hε)).1 else fun _ ↦ 0
  let u_md : ℝ → ℝ → ℝ := fun ε ↦
    if hε : 0 < ε then Classical.choose (Classical.choose_spec (hmd_all hε (hδ_pos hε)).1)
    else fun _ ↦ 0
  let η_fm : ℝ → ℝ → ℝ := fun ε ↦
    if h : 0 < ε ∧ ε / Real.sqrt (s * δ ε) < c₀
    then Classical.choose (hfm_all h.1 (hδ_pos h.1) h.2).2.1
    else fun _ ↦ 0
  let u_fm : ℝ → ℝ → ℝ := fun ε ↦
    if h : 0 < ε ∧ ε / Real.sqrt (s * δ ε) < c₀
    then Classical.choose (Classical.choose_spec (hfm_all h.1 (hδ_pos h.1) h.2).2.1)
    else fun _ ↦ 0
  have hmd_spec : ∀ ε > 0, IsPeregrineTravelingWave ε (δ ε) s (η_md ε) (u_md ε) ∧
      u_md ε 0 = (3 - Real.sqrt 3) / 2 ∧
      (∀ τ ≤ 0, u_md ε τ ≤ (3 - Real.sqrt 3) / 2) ∧
      (∀ τ ≤ 0, 0 < deriv (u_md ε) τ) := fun ε hε ↦ by
    have hs1 := Classical.choose_spec (Classical.choose_spec (hmd_all hε (hδ_pos hε)).1)
    have hη_eq : η_md ε = Classical.choose (hmd_all hε (hδ_pos hε)).1 := by
      dsimp [η_md]; simp only [hε, ↓reduceDIte]
    have hu_eq : u_md ε = Classical.choose (Classical.choose_spec (hmd_all hε (hδ_pos hε)).1) :=
      by dsimp [u_md]; simp only [hε, ↓reduceDIte]
    rw [hη_eq, hu_eq, ← hvel]
    exact ⟨hs1.1, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1⟩
  have hfm_dom : ∀ᶠ ε in 𝓝[>] 0, 0 < ε ∧ ε / Real.sqrt (s * δ ε) < c₀ :=
    Filter.Eventually.and self_mem_nhdsWithin (hc_lim.eventually (Iio_mem_nhds hc₀.1))
  have hfm_spec : ∀ᶠ ε in 𝓝[>] 0, IsPeregrineTravelingWave ε (δ ε) s (η_fm ε) (u_fm ε) ∧
      deriv (u_fm ε) 0 = 0 ∧
      u_fm ε 0 ∈ Ioo (3 - Real.sqrt 3) (pbBarrier s) ∧
      (∀ τ < 0, 0 < deriv (u_fm ε) τ) ∧
      (∀ T : ℝ, (∃ τ₁ > T, 3 - Real.sqrt 3 < u_fm ε τ₁) ∧
        (∃ τ₂ > T, u_fm ε τ₂ < 3 - Real.sqrt 3)) := by
    filter_upwards [hfm_dom] with ε h
    have hs1 := Classical.choose_spec (Classical.choose_spec (hfm_all h.1 (hδ_pos h.1) h.2).2.1)
    have hη_eq : η_fm ε = Classical.choose (hfm_all h.1 (hδ_pos h.1) h.2).2.1 := by
      dsimp [η_fm]; simp only [h, and_self, ↓reduceDIte]
    have hu_eq : u_fm ε = Classical.choose
        (Classical.choose_spec (hfm_all h.1 (hδ_pos h.1) h.2).2.1) := by
      dsimp [u_fm]; simp only [h, and_self, ↓reduceDIte]
    rw [hη_eq, hu_eq, ← hvel]
    exact ⟨hs1.1, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2.1⟩
  have hpos_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 0 < δ ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε); exact ⟨hε, hδ_pos hε⟩
  have hε_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hmd_ev : ∀ᶠ ε in 𝓝[>] 0, IsPeregrineTravelingWave ε (δ ε) s (η_md ε) (u_md ε) ∧
      u_md ε 0 = pbVelPlus s / 2 ∧ (∀ τ ≤ 0, u_md ε τ ≤ pbVelPlus s / 2) ∧
      (∀ τ ≤ 0, 0 < deriv (u_md ε) τ) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
    have h1 := hmd_spec ε hε
    rw [hvel]; exact h1
  have hfm_ev_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < ε ∧ 0 < δ ε ∧ ε / Real.sqrt (s * δ ε) < c₀ := by
    filter_upwards [hfm_dom] with ε h; exact ⟨h.1, hδ_pos h.1, h.2⟩
  have hfm_ev : ∀ᶠ ε in 𝓝[>] 0, IsPeregrineTravelingWave ε (δ ε) s (η_fm ε) (u_fm ε) ∧
      deriv (u_fm ε) 0 = 0 ∧ u_fm ε 0 ∈ Ioo (pbVelPlus s) (pbBarrier s) ∧
      (∀ τ < 0, 0 < deriv (u_fm ε) τ) := by
    filter_upwards [hfm_spec] with ε h
    rw [hvel]; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  obtain ⟨hmd_pt, hmd_lp⟩ := hmd_conv hpos_ev hε_lim hδ_o hmd_ev
  obtain ⟨hfm_pt, hfm_lp⟩ := hfm_conv hfm_ev_pos hε_lim hδ_o hfm_ev
  refine ⟨hvel, helev, halpha, hrh, hlax, hδ_o, hunder_576, η_md, u_md, η_fm, u_fm, ?_, hfm_spec,
    ?_, ?_⟩
  · intro ε hε
    have h1 := hmd_spec ε hε
    refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, fun h576 ↦ ?_⟩
    rw [← hvel]
    exact oscillatory_tail_of_peregrine_underdamped hs h1.1 (hunder_576 ε ⟨hε, h576⟩)
  · intro x t hne
    have h1 := hmd_pt x t hne
    have h2 := hfm_pt x t hne
    rw [hvel, helev] at h1 h2
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  · intro p a b t hp hab
    have h1 := hmd_lp (p := p) (a := a) (b := b) (t := t) hp hab
    have h2 := hfm_lp (p := p) (a := a) (b := b) (t := t) hp hab
    rw [hvel, helev] at h1 h2
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩

end Papers.arxiv_2301_00197
