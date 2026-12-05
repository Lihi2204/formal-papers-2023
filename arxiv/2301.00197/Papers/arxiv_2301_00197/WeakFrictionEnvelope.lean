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

public import Papers.arxiv_2301_00197.WeakFrictionPropsize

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
# All-`c > 0` Midpoint, Time-Reversed, Reflected, and Moderate-Dispersion Envelopes

Completes the uniform two-sided exponential envelope theory of Section 3.2 (`mod-disp.tex` lines
1170–1195) on top of `bistable_propsize_and_firstMax_envelope`:

1. `bistable_midpoint_uniform_envelope`: uniform all-`c > 0` envelope for midpoint-normalized
   heteroclinic solutions (`O(min 1 (1/c))` left rate and `O(min c (1 / max c 1))` right rate).
2. `bistable_rev_midpoint_uniform_envelope`: reverse-time `w'' - c w' + φ(w) = 0` corollary for
   1-shocks (`s < 0`).
3. Reflected `HasReflectedBistableForceHyp` existence/uniqueness and uniform envelopes
   (`reflected_bistable_{firstMin,midpoint,rev_midpoint}_uniform_envelope`) for QHD shocks.
4. `moderate_dispersion_rate_ge`: lower bound on effective spatial decay rates in terms of
   `min (ε / δ) (1 / ε)`.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_00197

/-- **All-`c` uniform two-sided exponential envelope** for midpoint-normalized bistable
heteroclinic solutions (`u_c 0 = (uₗ + uᵣ)/2`, `u_c τ ≤ (uₗ + uᵣ)/2` and `0 < deriv u_c τ` on
`(-∞, 0]`): holds uniformly across **every** `c > 0` (small, critical, and overdamped), with
left rate `O(min 1 (1/c))` and right rate `O(min c (1 / max c 1))`. -/
theorem bistable_midpoint_uniform_envelope {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) :
    ∃ C kₗ kᵣ : ℝ, 0 < C ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      ∀ {c : ℝ} {u_c : ℝ → ℝ}, 0 < c →
        ODE.IsDampedSecondOrderSolution φ c u_c → (∀ τ, u_c τ ∈ Ioo uₗ u_s) →
        Tendsto u_c atBot (𝓝 uₗ) → Tendsto u_c atTop (𝓝 uᵣ) →
        u_c 0 = (uₗ + uᵣ) / 2 → (∀ τ ≤ 0, u_c τ ≤ (uₗ + uᵣ) / 2) →
        (∀ τ ≤ 0, 0 < deriv u_c τ) →
        (∀ τ ≤ 0, 0 < u_c τ - uₗ ∧ |u_c τ - uₗ| ≤ C * Real.exp (kₗ * min 1 (1 / c) * τ)) ∧
        (∀ τ ≥ 0, |u_c τ - uᵣ| ≤ C * Real.exp (-kᵣ * min c (1 / max c 1) * τ)) := by
  have hφ_cont : ContinuousOn φ (Icc uₗ u_s) := hφ.continuousOn.mono hU_sub
  have hEmax_pos := bistableMaxEnergy_pos h hφ_cont
  let umid := (uₗ + uᵣ) / 2
  have humid_Ioo : umid ∈ Ioo uₗ uᵣ := ⟨by dsimp [umid]; linarith [h.lt_mid],
    by dsimp [umid]; linarith [h.lt_mid]⟩
  obtain ⟨η, k_L, hη, hkL, _, hleft_tail⟩ :=
    bistable_left_tail_exp_decay hU_sub hφ h humid_Ioo.1 humid_Ioo.2
  obtain ⟨c₀, hc₀, E_m, hEm, L_hi, _, _, _, C_fm, _, kᵣ_fm, T_reach,
    hLhi, _, _, _, hCfm, _, hkr_fm, hTreach, hfm⟩ :=
    bistable_propsize_and_firstMax_envelope hU_open hU_sub hφ h
  have hc₀_pos : 0 < c₀ := hc₀.1
  let a₁ := (3 * uₗ + uᵣ) / 4
  let a₂ := umid
  have ha1_lo : uₗ < a₁ := by dsimp [a₁]; linarith [h.lt_mid]
  have ha12 : a₁ < a₂ := by dsimp [a₁, a₂, umid]; linarith [h.lt_mid]
  have ha2_hi : a₂ < uᵣ := humid_Ioo.2
  obtain ⟨u_min, hu_min, hmin_on⟩ := isCompact_Icc.exists_isMinOn ⟨a₁, left_mem_Icc.mpr ha12.le⟩
    (hφ_cont.neg.mono (Icc_subset_Icc ha1_lo.le (ha2_hi.le.trans h.lt_barrier.le)))
  let m₀ := -φ u_min
  have hm₀ : 0 < m₀ := neg_pos.mpr (h.neg_on_Ioo u_min ⟨ha1_lo.trans_le hu_min.1,
    hu_min.2.trans_lt ha2_hi⟩)
  let Δ : ℝ := a₂ - a₁
  have hΔ : 0 < Δ := sub_pos.mpr ha12
  let M_vel : ℝ := Real.sqrt (2 * bistableMaxEnergy φ uₗ uᵣ)
  have hMvel : 0 < M_vel := Real.sqrt_pos.mpr (by positivity)
  let δ_E : ℝ := c₀ * m₀ * Δ ^ 2 / (M_vel + c₀ * Δ)
  have hδE_pos : 0 < δ_E := by dsimp [δ_E]; positivity
  have hδE_lt : δ_E < bistableMaxEnergy φ uₗ uᵣ := by
    have hi_sub : ∀ x y, uₗ ≤ x → x ≤ y → y ≤ uᵣ →
        IntervalIntegrable (fun z ↦ -φ z) volume x y := fun x y hx hxy hy ↦
      (hφ_cont.neg.mono (by
        rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx (hy.trans h.lt_barrier.le))).intervalIntegrable
    have h1 : m₀ * Δ ≤ bistableMaxEnergy φ uₗ uᵣ := by
      have hi1 := hi_sub a₁ a₂ ha1_lo.le ha12.le ha2_hi.le
      have hsub_int : ∫ z in a₁..a₂, -φ z ≤ ∫ z in uₗ..uᵣ, -φ z := by
        have ha := intervalIntegral.integral_add_adjacent_intervals
          (hi_sub uₗ a₁ le_rfl ha1_lo.le (ha12.le.trans ha2_hi.le)) hi1
        have hb := intervalIntegral.integral_add_adjacent_intervals
          (hi_sub uₗ a₂ le_rfl (ha1_lo.le.trans ha12.le) ha2_hi.le)
          (hi_sub a₂ uᵣ (ha1_lo.le.trans ha12.le) ha2_hi.le le_rfl)
        have hnn1 : 0 ≤ ∫ z in uₗ..a₁, -φ z :=
          intervalIntegral.integral_nonneg ha1_lo.le fun z hz ↦ by
            rcases eq_or_lt_of_le hz.1 with rfl | h1'
            · rw [h.left_zero, neg_zero]
            · exact (neg_pos.mpr (h.neg_on_Ioo z ⟨h1', hz.2.trans_lt (ha12.trans ha2_hi)⟩)).le
        have hnn2 : 0 ≤ ∫ z in a₂..uᵣ, -φ z :=
          intervalIntegral.integral_nonneg ha2_hi.le fun z hz ↦ by
            rcases eq_or_lt_of_le hz.2 with rfl | h2'
            · rw [h.right_zero, neg_zero]
            · exact (neg_pos.mpr (h.neg_on_Ioo z ⟨(ha1_lo.trans ha12).trans_le hz.1, h2'⟩)).le
        linarith
      have hm_mono : m₀ * Δ ≤ ∫ z in a₁..a₂, -φ z := by
        have h2 := intervalIntegral.integral_mono_on (μ := volume) ha12.le
          intervalIntegrable_const hi1 fun z hz ↦ hmin_on hz
        rw [intervalIntegral.integral_const, smul_eq_mul, Pi.neg_apply, mul_comm] at h2
        dsimp [m₀, Δ]; exact h2
      have hEmax_eq : ∫ z in uₗ..uᵣ, -φ z = bistableMaxEnergy φ uₗ uᵣ := by
        rw [bistableMaxEnergy_apply, bistablePotential_apply,
          intervalIntegral.integral_symm uₗ uᵣ, ← intervalIntegral.integral_neg]
      linarith
    have h2 : c₀ * m₀ * Δ ^ 2 ≤ bistableMaxEnergy φ uₗ uᵣ * (c₀ * Δ) := by
      calc c₀ * m₀ * Δ ^ 2 = (c₀ * Δ) * (m₀ * Δ) := by ring
        _ ≤ (c₀ * Δ) * bistableMaxEnergy φ uₗ uᵣ :=
            mul_le_mul_of_nonneg_left h1 (mul_pos hc₀_pos hΔ).le
        _ = bistableMaxEnergy φ uₗ uᵣ * (c₀ * Δ) := by ring
    dsimp [δ_E]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hMvel hEmax_pos]
  let E_lg : ℝ := bistableMaxEnergy φ uₗ uᵣ - δ_E
  have hElg_mem : E_lg ∈ Ioo 0 (bistableMaxEnergy φ uₗ uᵣ) :=
    ⟨sub_pos.mpr hδE_lt, sub_lt_self _ hδE_pos⟩
  obtain ⟨u_lo, u_hi, hu_lo, hu_lo_r, hu_r_hi, hu_hi, _, _, hwell_lg⟩ :=
    exists_level_subinterval_of_energy h hφ_cont hElg_mem
  obtain ⟨m_lg, M_lg, hm_lg, hmM_lg, hquad_lg⟩ :=
    subinterval_potential_and_force_bounds hU_open hU_sub hφ h hu_lo hu_lo_r hu_r_hi hu_hi
  obtain ⟨κ_lg, hκ_lg, hvir_lg⟩ := virial_lyapunov_exp_decay hU_open hU_sub hφ h hm_lg hmM_lg
    hu_lo.le hu_hi.le hquad_lg
  obtain ⟨u_lo_fm, u_hi_fm, hu_lo_fm, hu_lo_fm_r, hu_r_hi_fm, hu_hi_fm, _, _, hwell_fm⟩ :=
    exists_level_subinterval_of_energy h hφ_cont hEm
  obtain ⟨m_fm, M_fm, hm_fm, hmM_fm, hquad_fm⟩ := subinterval_potential_and_force_bounds
    hU_open hU_sub hφ h hu_lo_fm hu_lo_fm_r hu_r_hi_fm hu_hi_fm
  obtain ⟨κ_fm, hκ_fm, hvir_fm⟩ := virial_lyapunov_exp_decay hU_open hU_sub hφ h hm_fm hmM_fm
    hu_lo_fm.le hu_hi_fm.le hquad_fm
  let C_sm' : ℝ := max (Real.sqrt (6 * E_m / m_fm)) (u_s - uₗ) *
    Real.exp ((κ_fm / 2) * (c₀ * T_reach + L_hi))
  let C_lg' : ℝ := Real.sqrt (6 * bistableMaxEnergy φ uₗ uᵣ / m_lg)
  let C : ℝ := max ((uᵣ - uₗ) / 2) (max C_sm' C_lg')
  let kᵣ : ℝ := min (κ_fm / 2) (κ_lg / 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (half_pos (sub_pos.mpr h.lt_mid)) (le_max_left _ _)
  have hkr_pos : 0 < kᵣ := lt_min (half_pos hκ_fm) (half_pos hκ_lg)
  refine ⟨C, k_L, kᵣ, hC_pos, hkL, hkr_pos,
    fun {c u_c} hc hu hu_mem hbot htop hu0 hu_le hd_pos ↦ ?_⟩
  have hleft : ∀ τ ≤ 0,
      0 < u_c τ - uₗ ∧ |u_c τ - uₗ| ≤ C * Real.exp (k_L * min 1 (1 / c) * τ) := fun τ hτ ↦ by
    have hIoc : ∀ s ≤ 0, u_c s ∈ Ioc uₗ umid := fun s hs ↦ ⟨(hu_mem s).1, hu_le s hs⟩
    obtain ⟨_, _, hd_bot, _, _, _, _, _⟩ := bistable_heteroclinic_confinement_and_limits
      hU_open hU_sub hφ h hc hu (fun t ↦ Ioo_subset_Icc_self (hu_mem t)) hbot htop
    obtain ⟨hpos_y, hy_le, _, _, _⟩ := hleft_tail hc hu hIoc hbot hd_bot τ hτ
    rw [abs_of_pos hpos_y]
    rw [hu0, sub_zero] at hy_le
    refine ⟨hpos_y, hy_le.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)⟩
    dsimp [C]
    exact (le_of_eq (by ring : (uₗ + uᵣ) / 2 - uₗ = (uᵣ - uₗ) / 2)).trans (le_max_left _ _)
  have hright : ∀ τ ≥ 0,
      |u_c τ - uᵣ| ≤ C * Real.exp (-kᵣ * min c (1 / max c 1) * τ) := fun τ hτ ↦ by
    let rc := min c (1 / max c 1)
    have hrc_pos : 0 < rc :=
      lt_min hc (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
    rcases lt_or_ge c c₀ with hc_lt | hc_ge
    · obtain ⟨v, ⟨hv_sol, hv_Ioo, hv_bot, hv_top, hdv0, hv0, hdv_neg⟩, _⟩ :=
        exists_unique_firstMax_bistable_heteroclinic hU_open hU_sub hφ h ⟨hc, hc_lt.trans hc₀.2⟩
      obtain ⟨w, _, _, _, _, _, _, _, _, huniq⟩ :=
        exists_unique_bistable_heteroclinic hU_open hU_sub hφ h hc
      obtain ⟨τ_u, hτu, _⟩ := huniq u_c hu (fun t ↦ Ioo_subset_Icc_self (hu_mem t)) hbot htop
      obtain ⟨τ_v, hτv, _⟩ := huniq v hv_sol (fun t ↦ Ioo_subset_Icc_self (hv_Ioo t)) hv_bot hv_top
      let s₀ : ℝ := τ_u - τ_v
      have hs₀ : ∀ τ, u_c τ = v (τ + s₀) := fun τ ↦ by
        rw [hτu τ, hτv (τ + s₀)]; congr 1; dsimp [s₀]; ring
      obtain ⟨hfm_lg, _, ⟨τ_mid, hτm_mem, hτm_eq⟩, _, _⟩ :=
        hfm ⟨hc, hc_lt⟩ hv_sol hv_Ioo hv_bot hv_top hdv0 hv0 hdv_neg
      have hs₀_neg : s₀ < 0 := by
        by_contra hge; push Not at hge
        have h0 : v 0 ≤ (uₗ + uᵣ) / 2 := by
          rw [show (0 : ℝ) = -s₀ + s₀ by ring, ← hs₀ (-s₀)]
          exact hu_le (-s₀) (by linarith only [hge])
        linarith only [hv0.1, h0, h.lt_mid]
      have hs₀_eq : s₀ = τ_mid := by
        have hv_s0 : v s₀ = (uₗ + uᵣ) / 2 := by simpa [hu0] using (hs₀ 0).symm
        rcases lt_trichotomy s₀ τ_mid with hlt | rfl | hgt
        · have hm0 : StrictMonoOn v (Icc s₀ τ_mid) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
            hv_sol.continuous.continuousOn fun t ht ↦
              hdv_neg t ((interior_Icc (a := s₀) (b := τ_mid) ▸ ht).2.trans hτm_mem.2)
          linarith only [hm0 (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt,
            hτm_eq, hv_s0]
        · rfl
        · have hm0 : StrictMonoOn v (Icc τ_mid s₀) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
            hv_sol.continuous.continuousOn fun t ht ↦
              hdv_neg t ((interior_Icc (a := τ_mid) (b := s₀) ▸ ht).2.trans hs₀_neg)
          linarith only [hm0 (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt,
            hτm_eq, hv_s0]
      have hu_eq_v : ∀ t, u_c t = v (t + τ_mid) := fun t ↦ hs₀_eq ▸ hs₀ t
      let τ_shift : ℝ := T_reach + L_hi / c
      have hτ_sh_pos : 0 < τ_shift := by dsimp [τ_shift]; positivity
      have hk_le : kᵣ ≤ κ_fm / 2 := min_le_left _ _
      rcases le_or_gt τ τ_shift with hle_s | hgt_s
      · have hrc_bd : (κ_fm / 2) * rc * τ ≤ (κ_fm / 2) * (c₀ * T_reach + L_hi) := by
          have h1 : rc * τ ≤ c * (T_reach + L_hi / c) :=
            mul_le_mul (min_le_left _ _) hle_s hτ (by positivity)
          have h2 : c * (T_reach + L_hi / c) = c * T_reach + L_hi := by field_simp [hc.ne']
          have h3 : c * T_reach + L_hi ≤ c₀ * T_reach + L_hi := by nlinarith only [hc_lt, hTreach]
          exact by simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_left (h1.trans (h2 ▸ h3)) (half_pos hκ_fm).le
        have h1 : (1 : ℝ) ≤ Real.exp ((κ_fm / 2) * (c₀ * T_reach + L_hi)) *
            Real.exp (-kᵣ * rc * τ) := by
          rw [← Real.exp_add]; refine Real.one_le_exp ?_
          have hkr_rc : kᵣ * rc * τ ≤ (κ_fm / 2) * rc * τ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le hrc_pos.le) hτ
          linarith only [hrc_bd, hkr_rc]
        have habs_u : |u_c τ - uᵣ| ≤ u_s - uₗ :=
          abs_le.mpr ⟨by linarith only [(hu_mem τ).1, h.lt_barrier],
            by linarith only [(hu_mem τ).2, h.lt_mid]⟩
        calc |u_c τ - uᵣ| ≤ u_s - uₗ := habs_u
          _ ≤ max (Real.sqrt (6 * E_m / m_fm)) (u_s - uₗ) := le_max_right _ _
          _ ≤ max (Real.sqrt (6 * E_m / m_fm)) (u_s - uₗ) *
              (Real.exp ((κ_fm / 2) * (c₀ * T_reach + L_hi)) * Real.exp (-kᵣ * rc * τ)) :=
              le_mul_of_one_le_right (by positivity) h1
          _ = C_sm' * Real.exp (-kᵣ * rc * τ) := by dsimp [C_sm']; ring
          _ ≤ C * Real.exp (-kᵣ * rc * τ) := mul_le_mul_of_nonneg_right
              ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
      · have htrap : ∀ s ≥ τ_shift, u_c s ∈ Icc u_lo_fm u_hi_fm := fun s hs ↦ by
          have hs_v : L_hi / c ≤ s + τ_mid := by
            dsimp [τ_shift] at hs; linarith only [hs, hτm_mem.1]
          have hEv := hfm_lg (s + τ_mid) hs_v
          have hdu_eq : deriv u_c s = deriv v (s + τ_mid) := by
            rw [funext hu_eq_v]
            exact congrFun (deriv_translate_eq_env hv_sol.differentiable τ_mid) s
          rw [← hu_eq_v s, ← hdu_eq] at hEv
          have hΦs : bistablePotential φ uᵣ (u_c s) ≤ E_m := by
            rw [bistableEnergy_apply] at hEv; linarith only [hEv, sq_nonneg (deriv u_c s)]
          exact hwell_fm (u_c s) (Ioo_subset_Icc_self (hu_mem s)) hΦs
        have hvir_τ := (hvir_fm hc hu htrap τ hgt_s.le).2
        have hE_sh : bistableEnergy φ uᵣ (u_c τ_shift) (deriv u_c τ_shift) ≤ E_m := by
          have hs_v : L_hi / c ≤ τ_shift + τ_mid := by
            dsimp [τ_shift]; linarith only [hτm_mem.1]
          have hEv := hfm_lg (τ_shift + τ_mid) hs_v
          have hdu_eq : deriv u_c τ_shift = deriv v (τ_shift + τ_mid) := by
            rw [funext hu_eq_v]
            exact congrFun (deriv_translate_eq_env hv_sol.differentiable τ_mid) τ_shift
          rw [← hu_eq_v τ_shift, ← hdu_eq] at hEv
          exact hEv
        have hamp_le : Real.sqrt (6 * bistableEnergy φ uᵣ (u_c τ_shift)
            (deriv u_c τ_shift) / m_fm) ≤ Real.sqrt (6 * E_m / m_fm) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith only [hE_sh]) hm_fm.le)
        have hexp_le : Real.exp (-(κ_fm / 2) * rc * (τ - τ_shift)) ≤
            Real.exp ((κ_fm / 2) * (c₀ * T_reach + L_hi)) * Real.exp (-kᵣ * rc * τ) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have h1 : (κ_fm / 2) * rc * τ_shift ≤ (κ_fm / 2) * (c₀ * T_reach + L_hi) := by
            have ha1 : rc * τ_shift ≤ c * (T_reach + L_hi / c) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hτ_sh_pos.le
            have ha2 : c * (T_reach + L_hi / c) = c * T_reach + L_hi := by field_simp [hc.ne']
            have ha3 : c * T_reach + L_hi ≤ c₀ * T_reach + L_hi := by
              nlinarith only [hc_lt, hTreach]
            exact by simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_left (ha1.trans (ha2 ▸ ha3)) (half_pos hκ_fm).le
          have h2 : kᵣ * rc * τ ≤ (κ_fm / 2) * rc * τ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le hrc_pos.le) hτ
          have hring : -(κ_fm / 2) * rc * (τ - τ_shift) =
              -(κ_fm / 2) * rc * τ + (κ_fm / 2) * rc * τ_shift := by ring
          linarith only [h1, h2, hring]
        calc |u_c τ - uᵣ|
            ≤ Real.sqrt (6 * bistableEnergy φ uᵣ (u_c τ_shift) (deriv u_c τ_shift) / m_fm) *
                Real.exp (-(κ_fm / 2) * rc * (τ - τ_shift)) := hvir_τ
          _ ≤ Real.sqrt (6 * E_m / m_fm) *
                (Real.exp ((κ_fm / 2) * (c₀ * T_reach + L_hi)) * Real.exp (-kᵣ * rc * τ)) :=
              mul_le_mul hamp_le hexp_le (Real.exp_pos _).le (Real.sqrt_nonneg _)
          _ ≤ max (Real.sqrt (6 * E_m / m_fm)) (u_s - uₗ) *
                (Real.exp ((κ_fm / 2) * (c₀ * T_reach + L_hi)) * Real.exp (-kᵣ * rc * τ)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ = C_sm' * Real.exp (-kᵣ * rc * τ) := by dsimp [C_sm']; ring
          _ ≤ C * Real.exp (-kᵣ * rc * τ) := mul_le_mul_of_nonneg_right
              ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
    · obtain ⟨T_lo, hT_lo⟩ := eventually_atBot.mp (hbot.eventually (Iio_mem_nhds ha1_lo))
      let T0 := min T_lo (-1)
      have hT0 : T0 < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      obtain ⟨t₁, ht₁, ht₁_eq⟩ := intermediate_value_Ioo hT0.le hu.continuous.continuousOn
        ⟨hT_lo T0 (min_le_left _ _), hu0.symm ▸ ha12⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ deriv u_c s + c * u_c s)
        (fun s ↦ -φ (u_c s)) ht₁.2
        (hu.continuous_deriv.add (continuous_const.mul hu.continuous)).continuousOn
        fun s _ ↦
          ((hu.hasDerivAt_deriv s).add ((hu.hasDerivAt s).const_mul c)).congr_deriv (by ring)
      have hmono_1 : StrictMonoOn u_c (Icc t₁ 0) := strictMonoOn_of_deriv_pos (convex_Icc t₁ 0)
        hu.continuous.continuousOn fun s hs ↦
          hd_pos s (interior_Icc (a := t₁) (b := 0) ▸ hs).2.le
      have hu0_a2 : u_c 0 = a₂ := hu0
      have huξ_mem : u_c ξ ∈ Icc a₁ a₂ := ⟨ht₁_eq ▸ hmono_1.monotoneOn
        (left_mem_Icc.mpr ht₁.2.le) ⟨hξ.1.le, hξ.2.le⟩ hξ.1.le,
        hu0_a2 ▸ hmono_1.monotoneOn ⟨hξ.1.le, hξ.2.le⟩ (right_mem_Icc.mpr ht₁.2.le) hξ.2.le⟩
      have hm₀_ξ : m₀ ≤ -φ (u_c ξ) := hmin_on huξ_mem
      have hvel_0 : deriv u_c 0 ≤ M_vel := by
        have hE0 := (bistable_heteroclinic_confinement_and_limits hU_open hU_sub hφ h hc hu
          (fun t ↦ Ioo_subset_Icc_self (hu_mem t)) hbot htop).2.1 0
        have hΦ0 := bistablePotential_nonneg_of_mem_Icc h hφ_cont (Ioo_subset_Icc_self (hu_mem 0))
        rw [bistableEnergy_apply] at hE0
        rw [← Real.sqrt_sq (hd_pos 0 le_rfl).le]
        exact Real.sqrt_le_sqrt (by linarith only [hE0, hΦ0])
      have ht₁_ub : 0 - t₁ ≤ (M_vel + c * Δ) / m₀ := by
        have hm_sub : m₀ * (0 - t₁) ≤ M_vel + c * Δ := by
          have hd_t1 := hd_pos t₁ ht₁.2.le
          have hslope_eq : (deriv u_c 0 + c * u_c 0 - (deriv u_c t₁ + c * u_c t₁)) / (0 - t₁) =
              -φ (u_c ξ) := hslope.symm
          have hm1 : m₀ * (0 - t₁) ≤
              deriv u_c 0 - deriv u_c t₁ + c * (u_c 0 - u_c t₁) := by
            have h2 := mul_le_mul_of_nonneg_right hm₀_ξ (sub_pos.mpr ht₁.2).le
            rw [← hslope_eq, div_mul_cancel₀ _ (sub_pos.mpr ht₁.2).ne'] at h2
            linarith only [h2]
          have hdiff_u : u_c 0 - u_c t₁ = Δ := by rw [hu0, ht₁_eq]
          have hm2 : deriv u_c 0 - deriv u_c t₁ + c * (u_c 0 - u_c t₁) ≤ M_vel + c * Δ := by
            rw [hdiff_u]; linarith only [hvel_0, hd_t1]
          linarith only [hm1, hm2]
        exact (le_div_iff₀ hm₀).mpr (by linarith only [hm_sub])
      have hint_ge := integral_sq_deriv_ge_div_sub_env ht₁.2 (fun s _ ↦ hu.hasDerivAt s)
        hu.continuous_deriv.continuousOn
      have hdrop_0 : c * ∫ s in t₁..0, (deriv u_c s) ^ 2 ≤
          bistableMaxEnergy φ uₗ uᵣ - bistableEnergy φ uᵣ (u_c 0) (deriv u_c 0) :=
        bistableEnergy_drop_from_atBot_sub t₁ 0 hU_open hU_sub hφ h hc hu hu_mem hbot htop
          ht₁.2.le le_rfl
      have hfrac_mono : δ_E ≤ c * m₀ * Δ ^ 2 / (M_vel + c * Δ) := by
        dsimp [δ_E]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc c₀ * m₀ * Δ ^ 2 * (M_vel + c * Δ)
            = c₀ * M_vel * (m₀ * Δ ^ 2) + c₀ * c * (m₀ * Δ ^ 3) := by ring
          _ ≤ c * M_vel * (m₀ * Δ ^ 2) + c * c₀ * (m₀ * Δ ^ 3) := add_le_add
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc_ge hMvel.le) (by positivity))
              (le_of_eq (by ring))
          _ = c * m₀ * Δ ^ 2 * (M_vel + c₀ * Δ) := by ring
      have hE0_lg : bistableEnergy φ uᵣ (u_c 0) (deriv u_c 0) ≤ E_lg := by
        have h1 : m₀ * Δ ^ 2 / (M_vel + c * Δ) ≤ (u_c 0 - u_c t₁) ^ 2 / (0 - t₁) := by
          have hden : 0 < M_vel + c * Δ := by positivity
          have hm_sub : m₀ * (0 - t₁) ≤ M_vel + c * Δ := by
            linarith only [(le_div_iff₀ hm₀).mp ht₁_ub]
          rw [hu0, ht₁_eq]; change m₀ * Δ ^ 2 / (M_vel + c * Δ) ≤ Δ ^ 2 / (0 - t₁)
          rw [div_le_div_iff₀ hden (sub_pos.mpr ht₁.2)]
          calc m₀ * Δ ^ 2 * (0 - t₁) = (m₀ * (0 - t₁)) * Δ ^ 2 := by ring
            _ ≤ (M_vel + c * Δ) * Δ ^ 2 := mul_le_mul_of_nonneg_right hm_sub (sq_nonneg _)
            _ = Δ ^ 2 * (M_vel + c * Δ) := by ring
        have hnum_ge : c * m₀ * Δ ^ 2 / (M_vel + c * Δ) ≤
            c * ((u_c 0 - u_c t₁) ^ 2 / (0 - t₁)) := by
          calc c * m₀ * Δ ^ 2 / (M_vel + c * Δ)
              = c * (m₀ * Δ ^ 2 / (M_vel + c * Δ)) := by ring
            _ ≤ c * ((u_c 0 - u_c t₁) ^ 2 / (0 - t₁)) := mul_le_mul_of_nonneg_left h1 hc.le
        have hdrop2 : δ_E ≤ c * ∫ s in t₁..0, (deriv u_c s) ^ 2 :=
          (hfrac_mono.trans hnum_ge).trans (mul_le_mul_of_nonneg_left hint_ge hc.le)
        dsimp [E_lg]; linarith only [hdrop_0, hdrop2]
      have hE_anti : ∀ s ≥ 0, bistableEnergy φ uᵣ (u_c s) (deriv u_c s) ≤ E_lg := fun s hs ↦
        (bistableEnergy_antitone_on hU_open hU_sub hφ.continuousOn h.lt_mid.le h.lt_barrier.le
          hc.le hs (hu.on (Icc 0 s)) fun t _ ↦ Ioo_subset_Icc_self (hu_mem t)).trans hE0_lg
      have htrap_lg : ∀ s ≥ 0, u_c s ∈ Icc u_lo u_hi := fun s hs ↦ by
        have hEs := hE_anti s hs
        have hΦs : bistablePotential φ uᵣ (u_c s) ≤ E_lg := by
          rw [bistableEnergy_apply] at hEs; linarith only [hEs, sq_nonneg (deriv u_c s)]
        exact hwell_lg (u_c s) (Ioo_subset_Icc_self (hu_mem s)) hΦs
      have hvir_τ := (hvir_lg hc hu htrap_lg τ hτ).2
      have hE0_lt := (bistable_heteroclinic_confinement_and_limits hU_open hU_sub hφ h hc hu
        (fun t ↦ Ioo_subset_Icc_self (hu_mem t)) hbot htop).2.1 0
      have hamp_le : Real.sqrt (6 * bistableEnergy φ uᵣ (u_c 0) (deriv u_c 0) / m_lg) ≤ C_lg' :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith only [hE0_lt]) hm_lg.le)
      have hrate_le : kᵣ ≤ κ_lg / 2 := min_le_right _ _
      have hexp_le : Real.exp (-(κ_lg / 2) * rc * (τ - 0)) ≤ Real.exp (-kᵣ * rc * τ) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : kᵣ * (rc * τ) ≤ (κ_lg / 2) * (rc * τ) :=
          mul_le_mul_of_nonneg_right hrate_le (mul_nonneg hrc_pos.le hτ)
        have hr1 : -(κ_lg / 2) * rc * (τ - 0) = -((κ_lg / 2) * (rc * τ)) := by ring
        have hr2 : -kᵣ * rc * τ = -(kᵣ * (rc * τ)) := by ring
        linarith only [h1, hr1, hr2]
      calc |u_c τ - uᵣ|
          ≤ Real.sqrt (6 * bistableEnergy φ uᵣ (u_c 0) (deriv u_c 0) / m_lg) *
              Real.exp (-(κ_lg / 2) * rc * (τ - 0)) := hvir_τ
        _ ≤ C_lg' * Real.exp (-kᵣ * rc * τ) :=
            mul_le_mul hamp_le hexp_le (Real.exp_pos _).le (Real.sqrt_nonneg _)
        _ ≤ C * Real.exp (-kᵣ * rc * τ) := mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
  exact ⟨hleft, hright⟩

/-! ### Time-Reversed, Reflected, and Moderate-Dispersion Corollaries -/

/-- Reverse-time midpoint envelope for solutions of `w'' - c w' + φ(w) = 0` (`c > 0`,
`w(-∞) = uᵣ`, `w(+∞) = uₗ`), matching backward-moving 1-shocks (`s < 0`). -/
theorem bistable_rev_midpoint_uniform_envelope {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) :
    ∃ C kₗ kᵣ : ℝ, 0 < C ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      ∀ {c : ℝ} {w_c : ℝ → ℝ}, 0 < c →
        ODE.IsDampedSecondOrderSolution φ (-c) w_c → (∀ τ, w_c τ ∈ Ioo uₗ u_s) →
        Tendsto w_c atBot (𝓝 uᵣ) → Tendsto w_c atTop (𝓝 uₗ) →
        w_c 0 = (uₗ + uᵣ) / 2 → (∀ τ ≥ 0, w_c τ ≤ (uₗ + uᵣ) / 2) →
        (∀ τ ≥ 0, deriv w_c τ < 0) →
        (∀ τ ≤ 0, |w_c τ - uᵣ| ≤ C * Real.exp (kᵣ * min c (1 / max c 1) * τ)) ∧
        (∀ τ ≥ 0, 0 < w_c τ - uₗ ∧ |w_c τ - uₗ| ≤ C * Real.exp (-kₗ * min 1 (1 / c) * τ)) := by
  obtain ⟨C, kₗ, kᵣ, hC, hkₗ, hkᵣ, hmid⟩ := bistable_midpoint_uniform_envelope hU_open hU_sub hφ h
  refine ⟨C, kₗ, kᵣ, hC, hkₗ, hkᵣ, fun {c w_c} hc hw hw_mem hw_bot hw_top hw0 hw_le hdw_neg ↦ ?_⟩
  let u_c : ℝ → ℝ := fun τ ↦ w_c (-τ)
  have hu_sol : ODE.IsDampedSecondOrderSolution φ c u_c :=
    isDampedSecondOrderSolution_rev_iff.mp (by simpa [u_c] using hw)
  have hdu_pos : ∀ τ ≤ 0, 0 < deriv u_c τ := fun τ hτ ↦ by
    have heq : deriv u_c τ = -deriv w_c (-τ) := congrFun (deriv_neg_time_eq hw.differentiable) τ
    rw [heq]; linarith [hdw_neg (-τ) (neg_nonneg.mpr hτ)]
  have hu0 : u_c 0 = (uₗ + uᵣ) / 2 := by simpa [u_c] using hw0
  obtain ⟨hl, hr⟩ := hmid hc hu_sol (fun τ ↦ hw_mem (-τ))
    (hw_top.comp tendsto_neg_atBot_atTop) (hw_bot.comp tendsto_neg_atTop_atBot) hu0
    (fun τ hτ ↦ hw_le (-τ) (neg_nonneg.mpr hτ)) hdu_pos
  refine ⟨fun τ hτ ↦ by simpa [u_c, neg_neg, mul_neg] using hr (-τ) (neg_nonneg.mpr hτ),
    fun τ hτ ↦ by simpa [u_c, neg_neg, mul_neg] using hl (-τ) (neg_nonpos.mpr hτ)⟩

private lemma reflected_bistable_domain {φ : ℝ → ℝ} {U : Set ℝ} {u_s uᵣ uₗ : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc u_s uₗ ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasReflectedBistableForceHyp φ u_s uᵣ uₗ) :
    IsOpen ((fun z ↦ -z) ⁻¹' U) ∧
    Icc (-uₗ) (-u_s) ⊆ (fun z ↦ -z) ⁻¹' U ∧
    ContDiffOn ℝ 1 (fun z ↦ -φ (-z)) ((fun z ↦ -z) ⁻¹' U) ∧
    HasBistableForceHyp (fun z ↦ -φ (-z)) (-uₗ) (-uᵣ) (-u_s) :=
  ⟨hU_open.preimage continuous_neg, fun _ hz ↦ hU_sub ⟨le_neg.mp hz.2, neg_le.mp hz.1⟩,
    (hφ.comp contDiff_neg.contDiffOn fun _ hz ↦ hz).neg,
    hasReflectedBistableForceHyp_iff_neg.mp h⟩

/-- Reflected `HasReflectedBistableForceHyp` (`u_s < uᵣ < uₗ`) uniform `firstMin` envelope
for `0 < c < c₀`. -/
theorem reflected_bistable_firstMin_uniform_envelope {φ : ℝ → ℝ} {U : Set ℝ} {u_s uᵣ uₗ : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc u_s uₗ ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasReflectedBistableForceHyp φ u_s uᵣ uₗ) :
    ∃ c₀ ∈ Ioo 0 (bistableCritDamping (fun z ↦ -φ (-z)) (-uᵣ)),
      ∃ C kₗ kᵣ : ℝ, 0 < C ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      ∀ {c : ℝ} {u_c : ℝ → ℝ}, c ∈ Ioo 0 c₀ →
        ODE.IsDampedSecondOrderSolution φ c u_c → (∀ τ, u_c τ ∈ Ioo u_s uₗ) →
        Tendsto u_c atBot (𝓝 uₗ) → Tendsto u_c atTop (𝓝 uᵣ) →
        deriv u_c 0 = 0 → u_c 0 ∈ Ioo u_s uᵣ → (∀ τ < 0, deriv u_c τ < 0) →
        (∀ τ ≤ 0, 0 < uₗ - u_c τ ∧ |u_c τ - uₗ| ≤ C * Real.exp (kₗ * τ)) ∧
        (∀ τ ≥ 0, |u_c τ - uᵣ| ≤ C * Real.exp (-kᵣ * c * τ)) := by
  obtain ⟨hV_open, hV_sub, hφV, hneg⟩ := reflected_bistable_domain hU_open hU_sub hφ h
  obtain ⟨c₀, hc₀, _, _, _, _, _, _, C, kₗ, kᵣ, _, _, _, _, _, hC, hkₗ, hkᵣ, _, hfm⟩ :=
    bistable_propsize_and_firstMax_envelope hV_open hV_sub hφV hneg
  refine ⟨c₀, hc₀, C, kₗ, kᵣ, hC, hkₗ, hkᵣ,
    fun {c u_c} hc hu hu_mem hbot htop hd0 hu0 hd_neg ↦ ?_⟩
  let y_c : ℝ → ℝ := fun τ ↦ -u_c τ
  have hy_sol : ODE.IsDampedSecondOrderSolution (fun z ↦ -φ (-z)) c y_c :=
    isDampedSecondOrderSolution_neg_state_iff.mpr hu
  have hdy : deriv y_c = fun τ ↦ -deriv u_c τ := funext fun τ ↦ ((hu.hasDerivAt τ).neg).deriv
  obtain ⟨_, _, _, hl, hr⟩ := hfm hc hy_sol (fun τ ↦ ⟨neg_lt_neg (hu_mem τ).2,
      neg_lt_neg (hu_mem τ).1⟩) hbot.neg htop.neg (by rw [hdy]; simp [hd0])
    ⟨neg_lt_neg hu0.2, neg_lt_neg hu0.1⟩ (fun τ hτ ↦ by rw [hdy]; linarith [hd_neg τ hτ])
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have h1 := hl τ hτ; dsimp [y_c] at h1
    refine ⟨by linarith [h1.1], ?_⟩
    simpa only [show |-u_c τ - -uₗ| = |u_c τ - uₗ| by rw [← abs_neg]; ring_nf] using h1.2
  · have h1 := hr τ hτ; dsimp [y_c] at h1
    simpa only [show |-u_c τ - -uᵣ| = |u_c τ - uᵣ| by rw [← abs_neg]; ring_nf] using h1

/-- Reflected `HasReflectedBistableForceHyp` (`u_s < uᵣ < uₗ`) all-`c > 0` uniform envelope for
midpoint-normalized solutions (`u_c 0 = (uₗ + uᵣ)/2`, `(uₗ + uᵣ)/2 ≤ u_c τ` and `deriv u_c τ < 0`
on `(-∞, 0]`), used for QHD 2-shocks. -/
theorem reflected_bistable_midpoint_uniform_envelope {φ : ℝ → ℝ} {U : Set ℝ} {u_s uᵣ uₗ : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc u_s uₗ ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasReflectedBistableForceHyp φ u_s uᵣ uₗ) :
    ∃ C kₗ kᵣ : ℝ, 0 < C ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      ∀ {c : ℝ} {u_c : ℝ → ℝ}, 0 < c →
        ODE.IsDampedSecondOrderSolution φ c u_c → (∀ τ, u_c τ ∈ Ioo u_s uₗ) →
        Tendsto u_c atBot (𝓝 uₗ) → Tendsto u_c atTop (𝓝 uᵣ) →
        u_c 0 = (uₗ + uᵣ) / 2 → (∀ τ ≤ 0, (uₗ + uᵣ) / 2 ≤ u_c τ) →
        (∀ τ ≤ 0, deriv u_c τ < 0) →
        (∀ τ ≤ 0, 0 < uₗ - u_c τ ∧ |u_c τ - uₗ| ≤ C * Real.exp (kₗ * min 1 (1 / c) * τ)) ∧
        (∀ τ ≥ 0, |u_c τ - uᵣ| ≤ C * Real.exp (-kᵣ * min c (1 / max c 1) * τ)) := by
  obtain ⟨hV_open, hV_sub, hφV, hneg⟩ := reflected_bistable_domain hU_open hU_sub hφ h
  obtain ⟨C, kₗ, kᵣ, hC, hkₗ, hkᵣ, hmid⟩ :=
    bistable_midpoint_uniform_envelope hV_open hV_sub hφV hneg
  refine ⟨C, kₗ, kᵣ, hC, hkₗ, hkᵣ, fun {c u_c} hc hu hu_mem hbot htop hu0 hu_ge hdu_neg ↦ ?_⟩
  let y_c : ℝ → ℝ := fun τ ↦ -u_c τ
  have hy_sol : ODE.IsDampedSecondOrderSolution (fun z ↦ -φ (-z)) c y_c :=
    isDampedSecondOrderSolution_neg_state_iff.mpr hu
  have hdy : deriv y_c = fun τ ↦ -deriv u_c τ := funext fun τ ↦ ((hu.hasDerivAt τ).neg).deriv
  obtain ⟨hl, hr⟩ := hmid hc hy_sol (fun τ ↦ ⟨neg_lt_neg (hu_mem τ).2, neg_lt_neg (hu_mem τ).1⟩)
    hbot.neg htop.neg (by dsimp [y_c]; linarith) (fun τ hτ ↦ by dsimp [y_c]; linarith [hu_ge τ hτ])
    (fun τ hτ ↦ by rw [hdy]; linarith [hdu_neg τ hτ])
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have h1 := hl τ hτ; dsimp [y_c] at h1
    refine ⟨by linarith [h1.1], ?_⟩
    simpa only [show |-u_c τ - -uₗ| = |u_c τ - uₗ| by rw [← abs_neg]; ring_nf] using h1.2
  · have h1 := hr τ hτ; dsimp [y_c] at h1
    simpa only [show |-u_c τ - -uᵣ| = |u_c τ - uᵣ| by rw [← abs_neg]; ring_nf] using h1

/-- Reflected reverse-time midpoint envelope for `w'' - c w' + φ(w) = 0` (`c > 0`) under
`HasReflectedBistableForceHyp φ u_s uᵣ uₗ`, used for QHD 1-shocks (`s < 0`). -/
theorem reflected_bistable_rev_midpoint_uniform_envelope {φ : ℝ → ℝ} {U : Set ℝ} {u_s uᵣ uₗ : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc u_s uₗ ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasReflectedBistableForceHyp φ u_s uᵣ uₗ) :
    ∃ C kₗ kᵣ : ℝ, 0 < C ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      ∀ {c : ℝ} {w_c : ℝ → ℝ}, 0 < c →
        ODE.IsDampedSecondOrderSolution φ (-c) w_c → (∀ τ, w_c τ ∈ Ioo u_s uₗ) →
        Tendsto w_c atBot (𝓝 uᵣ) → Tendsto w_c atTop (𝓝 uₗ) →
        w_c 0 = (uₗ + uᵣ) / 2 → (∀ τ ≥ 0, (uₗ + uᵣ) / 2 ≤ w_c τ) →
        (∀ τ ≥ 0, 0 < deriv w_c τ) →
        (∀ τ ≤ 0, |w_c τ - uᵣ| ≤ C * Real.exp (kᵣ * min c (1 / max c 1) * τ)) ∧
        (∀ τ ≥ 0, 0 < uₗ - w_c τ ∧ |w_c τ - uₗ| ≤ C * Real.exp (-kₗ * min 1 (1 / c) * τ)) := by
  obtain ⟨C, kₗ, kᵣ, hC, hkₗ, hkᵣ, hmid⟩ :=
    reflected_bistable_midpoint_uniform_envelope hU_open hU_sub hφ h
  refine ⟨C, kₗ, kᵣ, hC, hkₗ, hkᵣ, fun {c w_c} hc hw hw_mem hw_bot hw_top hw0 hw_ge hdw_pos ↦ ?_⟩
  let u_c : ℝ → ℝ := fun τ ↦ w_c (-τ)
  have hu_sol : ODE.IsDampedSecondOrderSolution φ c u_c :=
    isDampedSecondOrderSolution_rev_iff.mp (by simpa [u_c] using hw)
  have hdu_neg : ∀ τ ≤ 0, deriv u_c τ < 0 := fun τ hτ ↦ by
    have heq : deriv u_c τ = -deriv w_c (-τ) := congrFun (deriv_neg_time_eq hw.differentiable) τ
    rw [heq]; linarith [hdw_pos (-τ) (neg_nonneg.mpr hτ)]
  have hu0 : u_c 0 = (uₗ + uᵣ) / 2 := by simpa [u_c] using hw0
  obtain ⟨hl, hr⟩ := hmid hc hu_sol (fun τ ↦ hw_mem (-τ))
    (hw_top.comp tendsto_neg_atBot_atTop) (hw_bot.comp tendsto_neg_atTop_atBot) hu0
    (fun τ hτ ↦ hw_ge (-τ) (neg_nonneg.mpr hτ)) hdu_neg
  refine ⟨fun τ hτ ↦ by simpa [u_c, neg_neg, mul_neg] using hr (-τ) (neg_nonneg.mpr hτ),
    fun τ hτ ↦ by simpa [u_c, neg_neg, mul_neg] using hl (-τ) (neg_nonpos.mpr hτ)⟩

/-- **Existence of unique midpoint-normalized solution for `HasReflectedBistableForceHyp`**:
convenience wrapper over `exists_unique_midpoint_bistable_heteroclinic`. -/
theorem exists_unique_midpoint_reflected_bistable_heteroclinic {φ : ℝ → ℝ} {U : Set ℝ}
    {u_s uᵣ uₗ c : ℝ} (hU_open : IsOpen U) (hU_sub : Icc u_s uₗ ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasReflectedBistableForceHyp φ u_s uᵣ uₗ) (hc : 0 < c) :
    ∃! u : ℝ → ℝ, ODE.IsDampedSecondOrderSolution φ c u ∧
      (∀ τ, u τ ∈ Ioo u_s uₗ) ∧ Tendsto u atBot (𝓝 uₗ) ∧ Tendsto u atTop (𝓝 uᵣ) ∧
      u 0 = (uₗ + uᵣ) / 2 ∧ (∀ τ ≤ 0, (uₗ + uᵣ) / 2 ≤ u τ) ∧ (∀ τ ≤ 0, deriv u τ < 0) := by
  obtain ⟨hV_open, hV_sub, hφV, hneg⟩ := reflected_bistable_domain hU_open hU_sub hφ h
  obtain ⟨y, ⟨hy_sol, hy_Ioo, hy_bot, hy_top, hy0, hy_le, hdy_pos⟩, huniq⟩ :=
    exists_unique_midpoint_bistable_heteroclinic hV_open hV_sub hφV hneg hc
  let u : ℝ → ℝ := fun τ ↦ -y τ
  have hdu : deriv u = fun τ ↦ -deriv y τ := funext fun τ ↦ ((hy_sol.hasDerivAt τ).neg).deriv
  refine ⟨u, ⟨isDampedSecondOrderSolution_neg_state_iff.mp (by simpa [u] using hy_sol),
      fun τ ↦ ⟨lt_neg.mp (hy_Ioo τ).2, neg_lt.mp (hy_Ioo τ).1⟩,
      by simpa [u] using hy_bot.neg, by simpa [u] using hy_top.neg,
      by dsimp [u]; linarith, fun τ hτ ↦ by dsimp [u]; linarith [hy_le τ hτ],
      fun τ hτ ↦ by rw [hdu]; linarith [hdy_pos τ hτ]⟩,
    fun w ⟨hw_sol, hw_Ioo, hw_bot, hw_top, hw0, hw_ge, hdw_neg⟩ ↦ ?_⟩
  have hdw_neg_y : ∀ τ ≤ 0, 0 < deriv (fun t ↦ -w t) τ := fun τ hτ ↦ by
    have h1 : deriv (fun t ↦ -w t) = fun t ↦ -deriv w t :=
      funext fun t ↦ ((hw_sol.hasDerivAt t).neg).deriv
    rw [h1]; linarith [hdw_neg τ hτ]
  have hy_eq := huniq (fun τ ↦ -w τ) ⟨isDampedSecondOrderSolution_neg_state_iff.mpr hw_sol,
    fun τ ↦ ⟨neg_lt_neg (hw_Ioo τ).2, neg_lt_neg (hw_Ioo τ).1⟩,
    hw_bot.neg, hw_top.neg, by linarith, fun τ hτ ↦ by linarith [hw_ge τ hτ], hdw_neg_y⟩
  ext τ; have hτ := congrFun hy_eq τ; dsimp [u]; linarith

/-- **Existence of unique `firstMin`-normalized solution for `HasReflectedBistableForceHyp`**
(`0 < c < c*`). -/
theorem exists_unique_firstMin_reflected_bistable_heteroclinic {φ : ℝ → ℝ} {U : Set ℝ}
    {u_s uᵣ uₗ c : ℝ} (hU_open : IsOpen U) (hU_sub : Icc u_s uₗ ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasReflectedBistableForceHyp φ u_s uᵣ uₗ)
    (hc : c ∈ Ioo 0 (bistableCritDamping (fun z ↦ -φ (-z)) (-uᵣ))) :
    ∃! u : ℝ → ℝ, ODE.IsDampedSecondOrderSolution φ c u ∧
      (∀ τ, u τ ∈ Ioo u_s uₗ) ∧ Tendsto u atBot (𝓝 uₗ) ∧ Tendsto u atTop (𝓝 uᵣ) ∧
      deriv u 0 = 0 ∧ u 0 ∈ Ioo u_s uᵣ ∧ (∀ τ < 0, deriv u τ < 0) := by
  obtain ⟨hV_open, hV_sub, hφV, hneg⟩ := reflected_bistable_domain hU_open hU_sub hφ h
  obtain ⟨y, ⟨hy_sol, hy_Ioo, hy_bot, hy_top, hdy0, hy0, hdy_pos⟩, huniq⟩ :=
    exists_unique_firstMax_bistable_heteroclinic hV_open hV_sub hφV hneg hc
  let u : ℝ → ℝ := fun τ ↦ -y τ
  have hdu : deriv u = fun τ ↦ -deriv y τ := funext fun τ ↦ ((hy_sol.hasDerivAt τ).neg).deriv
  refine ⟨u, ⟨isDampedSecondOrderSolution_neg_state_iff.mp (by simpa [u] using hy_sol),
      fun τ ↦ ⟨lt_neg.mp (hy_Ioo τ).2, neg_lt.mp (hy_Ioo τ).1⟩,
      by simpa [u] using hy_bot.neg, by simpa [u] using hy_top.neg,
      by rw [hdu]; simp [hdy0], ⟨lt_neg.mp hy0.2, neg_lt.mp hy0.1⟩,
      fun τ hτ ↦ by rw [hdu]; linarith [hdy_pos τ hτ]⟩,
    fun w ⟨hw_sol, hw_Ioo, hw_bot, hw_top, hdw0, hw0, hdw_neg⟩ ↦ ?_⟩
  have hdw_eq : deriv (fun t ↦ -w t) = fun t ↦ -deriv w t :=
    funext fun t ↦ ((hw_sol.hasDerivAt t).neg).deriv
  have hy_eq := huniq (fun τ ↦ -w τ) ⟨isDampedSecondOrderSolution_neg_state_iff.mpr hw_sol,
    fun τ ↦ ⟨neg_lt_neg (hw_Ioo τ).2, neg_lt_neg (hw_Ioo τ).1⟩,
    hw_bot.neg, hw_top.neg, by rw [hdw_eq]; simp [hdw0], ⟨neg_lt_neg hw0.2, neg_lt_neg hw0.1⟩,
    fun τ hτ ↦ by rw [hdw_eq]; linarith [hdw_neg τ hτ]⟩
  ext τ; have hτ := congrFun hy_eq τ; dsimp [u]; linarith

/-- **Moderate-dispersion effective rate lower bound**: for `c = α ε / √δ` and spatial scale
`r = β √δ` (`α, β > 0`), both the right-tail rate `(kᵣ min c (1 / max c 1)) / r` and the
left-tail rate `(kₗ min 1 (1 / c)) / r` are bounded below by a fixed positive multiple of
`min (ε / δ) (1 / ε)`, which diverges to `+∞` whenever `ε, δ → 0` with `δ = o(ε)`. -/
theorem moderate_dispersion_rate_ge {α β kₗ kᵣ ε δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ) (hε : 0 < ε) (hδ : 0 < δ) :
    let c := α * ε / Real.sqrt δ
    let r := β * Real.sqrt δ
    let R_md := min ((α / β) * (ε / δ)) ((1 / (α * β)) * (1 / ε))
    0 < R_md ∧
      kᵣ * R_md ≤ (kᵣ * min c (1 / max c 1)) / r ∧
      kₗ * R_md ≤ (kₗ * min 1 (1 / c)) / r := by
  intro c r R_md
  have hsqδ : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hrt : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hc : 0 < c := by dsimp [c]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R_md := by dsimp [R_md]; exact lt_min (by positivity) (by positivity)
  have hc_div_r : c / r = (α / β) * (ε / δ) := by
    dsimp [c, r]
    calc (α * ε / Real.sqrt δ) / (β * Real.sqrt δ)
        = (α / β) * (ε / (Real.sqrt δ ^ 2)) := by ring
      _ = (α / β) * (ε / δ) := by rw [hsqδ]
  have hinv_div_r : (1 / c) / r = (1 / (α * β)) * (1 / ε) := by
    dsimp [c, r]; field_simp [hrt.ne', hα.ne', hβ.ne', hε.ne']
  have h1 : R_md ≤ min c (1 / max c 1) / r := by
    rcases le_or_gt c 1 with hc1 | hc1
    · rw [max_eq_right hc1, div_one, min_eq_left hc1, hc_div_r]; exact min_le_left _ _
    · rw [max_eq_left hc1.le, min_eq_right (by
          calc 1 / c ≤ 1 := (div_le_one hc).mpr hc1.le
            _ ≤ c := hc1.le), hinv_div_r]
      exact min_le_right _ _
  have h2 : R_md ≤ min 1 (1 / c) / r := by
    rcases le_or_gt c 1 with hc1 | hc1
    · rw [min_eq_left (by exact (one_le_div hc).mpr hc1)]
      have h_le : (α / β) * (ε / δ) ≤ 1 / r := by
        rw [← hc_div_r]; exact div_le_div_of_nonneg_right hc1 hr.le
      exact (min_le_left _ _).trans h_le
    · rw [min_eq_right ((div_le_one hc).mpr hc1.le), hinv_div_r]
      exact min_le_right _ _
  refine ⟨hR, ?_, ?_⟩
  · calc kᵣ * R_md ≤ kᵣ * (min c (1 / max c 1) / r) := mul_le_mul_of_nonneg_left h1 hkᵣ.le
      _ = (kᵣ * min c (1 / max c 1)) / r := by ring
  · calc kₗ * R_md ≤ kₗ * (min 1 (1 / c) / r) := mul_le_mul_of_nonneg_left h2 hkₗ.le
      _ = (kₗ * min 1 (1 / c)) / r := by ring

end Papers.arxiv_2301_00197
