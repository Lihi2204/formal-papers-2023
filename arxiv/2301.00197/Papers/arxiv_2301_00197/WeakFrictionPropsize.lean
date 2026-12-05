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

public import Papers.arxiv_2301_00197.WeakFrictionSmallEnergy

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
# Saddle Left-Tail Decay and Proposition 6 (`propsize`) Envelope

Formalizes the saddle-tail exponential estimate (`bistable_left_tail_exp_decay`) and
Proposition 6 (`propsize`, `mod-disp.tex` lines 1136–1168) together with the uniform
two-sided exponential envelope for `firstMax`-normalized waves (`0 < c < c₀`):

1. `bistable_left_tail_exp_decay`: left-tail decay rate `r = (-c + √(c^2 + 4 η)) / 2` bounded
   below by `kₗ min 1 (1/c)` for all `c > 0`.
2. `bistable_propsize_and_firstMax_envelope`: two-region `O(1/c)` breakdown at `L_hi / c`,
   small-energy discrete cycle decay, midpoint crossing time bound `τ_mid ∈ [-T_reach, 0)`,
   and uniform two-sided exponential decay on `(-∞, 0]` and `[0, +∞)`.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_00197

/-- Saddle left-tail exponential decay on any tail trapped inside `(uₗ, a]` (`uₗ < a < uᵣ`),
with uniform rate `kₗ * min 1 (1 / c)` bounded below by the exact linearized saddle eigenvalue. -/
theorem bistable_left_tail_exp_decay {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s a : ℝ}
    (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (ha : uₗ < a) (hau : a < uᵣ) :
    ∃ η kₗ : ℝ, 0 < η ∧ 0 < kₗ ∧ (∀ u ∈ Ioc uₗ a, η * (u - uₗ) ≤ -φ u) ∧
      ∀ {c τ₀ : ℝ} {u : ℝ → ℝ}, 0 < c → ODE.IsDampedSecondOrderSolution φ c u →
        (∀ τ ≤ τ₀, u τ ∈ Ioc uₗ a) → Tendsto u atBot (𝓝 uₗ) →
        Tendsto (deriv u) atBot (𝓝 0) →
        ∀ τ ≤ τ₀,
          0 < u τ - uₗ ∧
          u τ - uₗ ≤ (u τ₀ - uₗ) * Real.exp (kₗ * min 1 (1 / c) * (τ - τ₀)) ∧
          u τ - uₗ ≤ (u τ₀ - uₗ) * Real.exp ((-c + Real.sqrt (c ^ 2 + 4 * η)) / 2 * (τ - τ₀)) ∧
          (-c + Real.sqrt (c ^ 2 + 4 * η)) / 2 < Real.sqrt η ∧
          kₗ * min 1 (1 / c) ≤ (-c + Real.sqrt (c ^ 2 + 4 * η)) / 2 := by
  have hφ_cont : ContinuousOn φ (Icc uₗ u_s) := hφ.continuousOn.mono hU_sub
  obtain ⟨_, hL, hsE, _, _⟩ := h.elasticity_embedding
  have hσ_cont : ContinuousOn (phiStress φ uₗ uᵣ) (Icc uₗ uᵣ) := by
    rw [phiStress_def]
    exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub
      ((hφ_cont.mono (Icc_subset_Icc_right h.lt_barrier.le)).sub continuousOn_const)
  obtain ⟨η, _, hη, _, hsec⟩ := exists_twForce_secant_bounds_left hL hsE hσ_cont
    (sub_pos.mpr hau) (by linarith [ha] : uₗ < uᵣ - (uᵣ - a))
  have hη_lb : ∀ u ∈ Ioc uₗ a, η * (u - uₗ) ≤ -φ u := fun u hu ↦ by
    have h1 := (hsec u ⟨hu.1, by linarith [hu.2]⟩).1
    rw [twForce_left, twForce_phiStress h.left_zero, zero_sub] at h1; exact h1.le
  let kₗ : ℝ := η / (1 + Real.sqrt η)
  have hkₗ : 0 < kₗ := by dsimp [kₗ]; positivity
  refine ⟨η, kₗ, hη, hkₗ, hη_lb, fun {c τ₀ u} hc hu hu_mem hbot hd_bot τ hτ ↦ ?_⟩
  let r : ℝ := (-c + Real.sqrt (c ^ 2 + 4 * η)) / 2
  have hr_pos : 0 < r := by
    have h1 : c < Real.sqrt (c ^ 2 + 4 * η) := by
      conv_lhs => rw [← Real.sqrt_sq hc.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    dsimp [r]; linarith
  have hr_lt_sqrt : r < Real.sqrt η := by
    have hsq : c ^ 2 + 4 * η < (c + 2 * Real.sqrt η) ^ 2 := by
      have hrm : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
      nlinarith [Real.sq_sqrt hη.le, mul_pos hc hrm]
    have hlt := (Real.sqrt_lt' (by positivity : 0 < c + 2 * Real.sqrt η)).mpr hsq
    dsimp [r]; linarith
  have hr_poly : r ^ 2 + c * r = η := by
    have hsq : Real.sqrt (c ^ 2 + 4 * η) ^ 2 = c ^ 2 + 4 * η := Real.sq_sqrt (by positivity)
    dsimp [r]; linear_combination hsq / 4
  have hr_lb : kₗ * min 1 (1 / c) ≤ r := by
    have hup_rt : Real.sqrt (c ^ 2 + 4 * η) ≤ c + 2 * Real.sqrt η := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [Real.sq_sqrt hη.le, Real.sqrt_nonneg η, hc]⟩
    have hden_pos : 0 < c + Real.sqrt η := by positivity
    have hprod : (c + Real.sqrt (c ^ 2 + 4 * η)) * r = 2 * η := by
      have hsq : Real.sqrt (c ^ 2 + 4 * η) ^ 2 = c ^ 2 + 4 * η := Real.sq_sqrt (by positivity)
      dsimp [r]; linear_combination hsq / 2
    have hr_ge : η / (c + Real.sqrt η) ≤ r := by
      have h1 : (c + Real.sqrt (c ^ 2 + 4 * η)) ≤ 2 * (c + Real.sqrt η) := by linarith
      have h2 : 2 * η ≤ 2 * (c + Real.sqrt η) * r := by
        linarith [mul_le_mul_of_nonneg_right h1 hr_pos.le]
      rw [div_le_iff₀ hden_pos]; linarith
    have hmin_bd : (c + Real.sqrt η) * min 1 (1 / c) ≤ 1 + Real.sqrt η := by
      rcases le_or_gt c 1 with hc1 | hc1
      · calc (c + Real.sqrt η) * min 1 (1 / c) ≤ (c + Real.sqrt η) * 1 :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) hden_pos.le
          _ ≤ 1 + Real.sqrt η := by linarith
      · calc (c + Real.sqrt η) * min 1 (1 / c) ≤ (c + Real.sqrt η) * (1 / c) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hden_pos.le
          _ = 1 + Real.sqrt η / c := by field_simp [hc.ne']
          _ ≤ 1 + Real.sqrt η := by
              gcongr; exact div_le_self (Real.sqrt_nonneg η) hc1.le
    have hmin_ge : kₗ * min 1 (1 / c) ≤ η / (c + Real.sqrt η) := by
      dsimp [kₗ]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith [mul_le_mul_of_nonneg_left hmin_bd hη.le]
    exact hmin_ge.trans hr_ge
  let y : ℝ → ℝ := fun t ↦ u t - uₗ
  let dy : ℝ → ℝ := deriv u
  let g : ℝ → ℝ := fun t ↦ Real.exp ((c + r) * t) * (dy t - r * y t)
  have hy_d : ∀ t, HasDerivAt y (dy t) t := fun t ↦ (hu.hasDerivAt t).sub_const uₗ
  have hg_d : ∀ t ≤ τ₀, HasDerivAt g (Real.exp ((c + r) * t) * (-φ (u t) - η * y t)) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun s ↦ Real.exp ((c + r) * s))
          ((c + r) * Real.exp ((c + r) * t)) t :=
        (((hasDerivAt_id' t).const_mul (c + r)).exp).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s ↦ dy s - r * y s) (-c * dy t - φ (u t) - r * dy t) t :=
        (hu.hasDerivAt_deriv t).sub ((hy_d t).const_mul r)
      refine (h1.mul h2).congr_deriv ?_
      calc (c + r) * Real.exp ((c + r) * t) * (dy t - r * y t) +
            Real.exp ((c + r) * t) * (-c * dy t - φ (u t) - r * dy t)
          = Real.exp ((c + r) * t) * (-φ (u t) - (r ^ 2 + c * r) * y t) := by ring
        _ = Real.exp ((c + r) * t) * (-φ (u t) - η * y t) := by rw [hr_poly]
  have hg_mono : MonotoneOn g (Iic τ₀) := monotoneOn_of_deriv_nonneg (convex_Iic τ₀)
    (fun t _ ↦ ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hu.continuous_deriv.sub (continuous_const.mul (hu.continuous.sub continuous_const)))
      ).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht' := interior_subset ht
      rw [(hg_d t ht').deriv]
      have hge := hη_lb (u t) (hu_mem t ht')
      exact mul_nonneg (Real.exp_pos _).le (by dsimp [y]; linarith)
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    have hcr : 0 < c + r := by linarith
    have hexp := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hcr)
    have hdiff_lim : Tendsto (fun t ↦ dy t - r * y t) atBot (𝓝 (0 - r * (uₗ - uₗ))) :=
      hd_bot.sub ((hbot.sub tendsto_const_nhds).const_mul r)
    rw [sub_self, mul_zero, sub_zero] at hdiff_lim
    simpa [g] using hexp.mul hdiff_lim
  have hg_nn : ∀ t ≤ τ₀, 0 ≤ g t := fun t ht ↦
    le_of_tendsto hg_bot (eventually_le_atBot t |>.mono fun s hs ↦ hg_mono (hs.trans ht) ht hs)
  have hdy_ge : ∀ t ≤ τ₀, r * y t ≤ dy t := fun t ht ↦ by
    have h1 := nonneg_of_mul_nonneg_right (hg_nn t ht) (Real.exp_pos ((c + r) * t))
    linarith
  let hfn : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * y t
  have hh_mono : MonotoneOn hfn (Iic τ₀) := monotoneOn_of_deriv_nonneg (convex_Iic τ₀)
    (fun t _ ↦ ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hu.continuous.sub continuous_const)).continuousAt.continuousWithinAt)
    (fun t ht ↦ ((((hasDerivAt_id' t).const_mul (-r)).exp).mul
      (hy_d t)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht' := interior_subset ht
      have hhd : HasDerivAt hfn (Real.exp (-r * t) * (dy t - r * y t)) t :=
        ((((hasDerivAt_id' t).const_mul (-r)).exp).mul (hy_d t)).congr_deriv (by ring)
      rw [hhd.deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hdy_ge t ht'])
  have h_le_tau0 : hfn τ ≤ hfn τ₀ := hh_mono hτ le_rfl hτ
  have hy_le_r : y τ ≤ y τ₀ * Real.exp (r * (τ - τ₀)) := by
    have hmul := mul_le_mul_of_nonneg_left h_le_tau0 (Real.exp_pos (r * τ)).le
    have hlhs : Real.exp (r * τ) * hfn τ = y τ := by
      dsimp [hfn]; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    have hrhs : Real.exp (r * τ) * hfn τ₀ = y τ₀ * Real.exp (r * (τ - τ₀)) := by
      dsimp [hfn]
      calc Real.exp (r * τ) * (Real.exp (-r * τ₀) * y τ₀)
          = y τ₀ * (Real.exp (r * τ) * Real.exp (-r * τ₀)) := by ring
        _ = y τ₀ * Real.exp (r * (τ - τ₀)) := by rw [← Real.exp_add]; ring_nf
    linarith
  have hy0_pos : 0 < y τ₀ := sub_pos.mpr (hu_mem τ₀ le_rfl).1
  have hexp_mon : Real.exp (r * (τ - τ₀)) ≤ Real.exp (kₗ * min 1 (1 / c) * (τ - τ₀)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hr_lb (sub_nonpos.mpr hτ))
  refine ⟨sub_pos.mpr (hu_mem τ hτ).1,
    hy_le_r.trans (mul_le_mul_of_nonneg_left hexp_mon hy0_pos.le), hy_le_r, hr_lt_sqrt, hr_lb⟩

/-- **Proposition 6 (`propsize`, `mod-disp.tex` lines 1136–1168) and uniform `firstMax`
two-sided exponential envelope**: for `0 < c < c₀` sufficiently small, the `firstMax`-normalized
heteroclinic `u_c` splits at `L_hi / c` into large-energy (`E ≥ E_m`) and small-energy
(`E ≤ E_m`) `O(1/c)` regions, satisfies discrete cycle decay in the well, and obeys the
uniform two-sided bounds `|u_c τ - uₗ| ≤ C exp(kₗ τ)` (`τ ≤ 0`) and
`|u_c τ - uᵣ| ≤ C exp(-kᵣ c τ)` (`τ ≥ 0`). -/
theorem bistable_propsize_and_firstMax_envelope {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) :
    ∃ c₀ ∈ Ioo 0 (bistableCritDamping φ uᵣ), ∃ E_m ∈ Ioo 0 (bistableMaxEnergy φ uₗ uᵣ),
      ∃ L_hi α_t T_sm K_d C kₗ kᵣ T_reach : ℝ,
        0 < L_hi ∧ 0 < α_t ∧ α_t ≤ T_sm ∧ 0 < K_d ∧ 0 < C ∧ 0 < kₗ ∧ 0 < kᵣ ∧ 0 < T_reach ∧
        ∀ {c : ℝ} {u_c : ℝ → ℝ}, c ∈ Ioo 0 c₀ →
          ODE.IsDampedSecondOrderSolution φ c u_c → (∀ τ, u_c τ ∈ Ioo uₗ u_s) →
          Tendsto u_c atBot (𝓝 uₗ) → Tendsto u_c atTop (𝓝 uᵣ) →
          deriv u_c 0 = 0 → u_c 0 ∈ Ioo uᵣ u_s → (∀ τ < 0, 0 < deriv u_c τ) →
          (∀ τ ≥ L_hi / c, bistableEnergy φ uᵣ (u_c τ) (deriv u_c τ) ≤ E_m) ∧
          (∀ k₀ n : ℕ, bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c k₀))
              (deriv u_c (bistableMaxSeq u_c k₀)) ≤ E_m →
            k₀ ≤ n →
              α_t ≤ bistableMaxSeq u_c (n + 1) - bistableMaxSeq u_c n ∧
              bistableMaxSeq u_c (n + 1) - bistableMaxSeq u_c n ≤ T_sm ∧
              bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c (n + 1)))
                  (deriv u_c (bistableMaxSeq u_c (n + 1))) ≤
                bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c n))
                  (deriv u_c (bistableMaxSeq u_c n)) *
                  (1 - K_d * c * (bistableMaxSeq u_c (n + 1) - bistableMaxSeq u_c n)) ∧
              bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c n))
                  (deriv u_c (bistableMaxSeq u_c n)) ≤
                bistableEnergy φ uᵣ (u_c (bistableMaxSeq u_c k₀))
                  (deriv u_c (bistableMaxSeq u_c k₀)) *
                  Real.exp (-K_d * c * (bistableMaxSeq u_c n - bistableMaxSeq u_c k₀))) ∧
          (∃ τ_mid ∈ Ico (-T_reach) 0, u_c τ_mid = (uₗ + uᵣ) / 2) ∧
          (∀ τ ≤ 0, 0 < u_c τ - uₗ ∧ |u_c τ - uₗ| ≤ C * Real.exp (kₗ * τ)) ∧
          (∀ τ ≥ 0, |u_c τ - uᵣ| ≤ C * Real.exp (-kᵣ * c * τ)) := by
  have hφ_cont : ContinuousOn φ (Icc uₗ u_s) := hφ.continuousOn.mono hU_sub
  have hEmax_pos := bistableMaxEnergy_pos h hφ_cont
  obtain ⟨c_sm, hc_sm, E_m, hEm, α_t, T_sm, K_d, hα_t, hα_T, hKd, hsm⟩ :=
    bistable_small_energy_cycle_decay hU_open hU_sub hφ h
  obtain ⟨c_lg, hc_lg, L_hi, hLhi, hlg⟩ :=
    bistable_large_energy_length_scale hU_open hU_sub hφ h hEm
  obtain ⟨u_lo, u_hi, hu_lo, hu_lo_r, hu_r_hi, hu_hi, _, _, hwell_sub⟩ :=
    exists_level_subinterval_of_energy h hφ_cont hEm
  obtain ⟨m_v, M_v, hm_v, hmM_v, hquad_v⟩ :=
    subinterval_potential_and_force_bounds hU_open hU_sub hφ h hu_lo hu_lo_r hu_r_hi hu_hi
  obtain ⟨κ_v, hκ_v, hvir⟩ := virial_lyapunov_exp_decay hU_open hU_sub hφ h hm_v hmM_v
    hu_lo.le hu_hi.le hquad_v
  let umid := (uₗ + uᵣ) / 2
  have humid_Ioo : umid ∈ Ioo uₗ uᵣ := ⟨by dsimp [umid]; linarith [h.lt_mid],
    by dsimp [umid]; linarith [h.lt_mid]⟩
  obtain ⟨η, k_L, hη, hkL, _, hleft_tail⟩ :=
    bistable_left_tail_exp_decay hU_sub hφ h humid_Ioo.1 humid_Ioo.2
  obtain ⟨α₀_R, β₀_R, _, m_0R, _, hα_0R, hβ_0R, _, hm_0R, _, hα_loR, hβ_hiR,
    _, _, _, hderiv_0R, _⟩ := exists_bistable_convex_well_params hU_open hU_sub hφ h
  have hright_force : ∃ m_Rt > 0, ∀ u ∈ Icc uᵣ u_s, m_Rt * (u - uᵣ) ^ 2 ≤ (u - uᵣ) * φ u := by
    let b_R := uᵣ + β₀_R
    have hbR : uᵣ < b_R := by dsimp [b_R]; linarith
    obtain ⟨u_minR, hu_minR, hmin_onR⟩ := isCompact_Icc.exists_isMinOn
      ⟨b_R, left_mem_Icc.mpr hβ_hiR.le⟩
      (hφ_cont.mono (Icc_subset_Icc (h.lt_mid.le.trans hbR.le) le_rfl))
    have hA_R : 0 < φ u_minR := h.pos_on_Ioc u_minR ⟨by linarith [hu_minR.1, hbR], hu_minR.2⟩
    have hforce_0R := force_mul_ge_on_convex_well hU_open hU_sub hφ h hα_loR.le
      (by linarith : uᵣ - α₀_R ≤ uᵣ) hbR.le hβ_hiR.le fun u hu ↦ (hderiv_0R u hu).1
    let m_Rt := min m_0R (φ u_minR / (u_s - uᵣ))
    have hmRt : 0 < m_Rt := lt_min hm_0R (div_pos hA_R (sub_pos.mpr h.lt_barrier))
    refine ⟨m_Rt, hmRt, fun u hu ↦ ?_⟩
    rcases le_or_gt u b_R with hle | hgt
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (hforce_0R u ⟨by linarith [hu.1], hle⟩)
    · have hφ_ge : φ u_minR ≤ φ u := hmin_onR ⟨hgt.le, hu.2⟩
      have h1 : (φ u_minR / (u_s - uᵣ)) * (u - uᵣ) ≤ φ u := by
        calc (φ u_minR / (u_s - uᵣ)) * (u - uᵣ)
            ≤ (φ u_minR / (u_s - uᵣ)) * (u_s - uᵣ) := mul_le_mul_of_nonneg_left
                (sub_le_sub_right hu.2 uᵣ) (div_pos hA_R (sub_pos.mpr h.lt_barrier)).le
          _ = φ u_minR := by field_simp [(sub_pos.mpr h.lt_barrier).ne']
          _ ≤ φ u := hφ_ge
      calc m_Rt * (u - uᵣ) ^ 2 ≤ (φ u_minR / (u_s - uᵣ)) * (u - uᵣ) ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        _ = (u - uᵣ) * ((φ u_minR / (u_s - uᵣ)) * (u - uᵣ)) := by ring
        _ ≤ (u - uᵣ) * φ u := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu.1)
  obtain ⟨m_Rt, hm_Rt, hforce_Rt⟩ := hright_force
  obtain ⟨δ_mid, hδ_mid_eq⟩ : ∃ x : ℝ,
      x = bistableMaxEnergy φ uₗ uᵣ - bistablePotential φ uᵣ umid := ⟨_, rfl⟩
  have hδ_mid_pos : 0 < δ_mid := by
    rw [hδ_mid_eq, bistableMaxEnergy_apply]
    exact sub_pos.mpr (strictAntiOn_bistablePotential_left_env h hφ_cont
      (left_mem_Icc.mpr h.lt_mid.le) ⟨humid_Ioo.1.le, humid_Ioo.2.le⟩ humid_Ioo.1)
  obtain ⟨M_vel, hM_vel_eq⟩ : ∃ x : ℝ, x = Real.sqrt (2 * bistableMaxEnergy φ uₗ uᵣ) := ⟨_, rfl⟩
  have hMvel : 0 < M_vel := hM_vel_eq ▸ Real.sqrt_pos.mpr (by positivity)
  obtain ⟨c_mid, hc_mid_eq⟩ : ∃ x : ℝ, x = δ_mid / (2 * M_vel * (u_s - uₗ) + 1) := ⟨_, rfl⟩
  have hc_mid : 0 < c_mid :=
    hc_mid_eq ▸ div_pos hδ_mid_pos (by have := sub_pos.mpr h.lt_outer; positivity)
  let c₀ : ℝ := min c_sm (min c_lg c_mid)
  have hc₀_pos : 0 < c₀ := lt_min hc_sm.1 (lt_min hc_lg.1 hc_mid)
  have hc₀_lt : c₀ < bistableCritDamping φ uᵣ := lt_of_le_of_lt (min_le_left _ _) hc_sm.2
  obtain ⟨T_reach, hT_reach_eq⟩ : ∃ x : ℝ,
      x = (uᵣ - uₗ) / (2 * Real.sqrt δ_mid) + Real.pi / (2 * Real.sqrt m_Rt) := ⟨_, rfl⟩
  have hTreach : 0 < T_reach := hT_reach_eq ▸
    add_pos (div_pos (sub_pos.mpr h.lt_mid) (mul_pos two_pos (Real.sqrt_pos.mpr hδ_mid_pos)))
      (div_pos Real.pi_pos (mul_pos two_pos (Real.sqrt_pos.mpr hm_Rt)))
  let kₗ : ℝ := k_L * min 1 (1 / c₀)
  have hkₗ_pos : 0 < kₗ := mul_pos hkL (lt_min zero_lt_one (one_div_pos.mpr hc₀_pos))
  let kᵣ : ℝ := (κ_v / 2) / (max c₀ 1) ^ 2
  have hkᵣ_pos : 0 < kᵣ := div_pos (half_pos hκ_v) (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one
    (le_max_right _ _)))
  let M_L : ℝ := max (Real.sqrt η) k_L
  obtain ⟨C_L, hC_L_eq⟩ : ∃ x : ℝ, x = (u_s - uₗ) * Real.exp (M_L * T_reach) := ⟨_, rfl⟩
  obtain ⟨C_R, hC_R_eq⟩ : ∃ x : ℝ,
      x = max (Real.sqrt (6 * E_m / m_v)) (u_s - uₗ) * Real.exp ((κ_v / 2) * L_hi) := ⟨_, rfl⟩
  obtain ⟨C, hC_eq⟩ : ∃ x : ℝ, x = max C_L C_R := ⟨_, rfl⟩
  have hCL_pos : 0 < C_L := hC_L_eq ▸ mul_pos (sub_pos.mpr h.lt_outer) (Real.exp_pos _)
  have hC_pos : 0 < C := hC_eq ▸ lt_of_lt_of_le hCL_pos (le_max_left _ _)
  have hCL_le : C_L ≤ C := hC_eq ▸ le_max_left _ _
  have hCR_le : C_R ≤ C := hC_eq ▸ le_max_right _ _
  refine ⟨c₀, ⟨hc₀_pos, hc₀_lt⟩, E_m, hEm, L_hi, α_t, T_sm, K_d, C, kₗ, kᵣ, T_reach,
    hLhi, hα_t, hα_T, hKd, hC_pos, hkₗ_pos, hkᵣ_pos, hTreach,
    fun {c u_c} hc_mem hu hu_mem hbot htop hd0 hu0 hd_neg ↦ ?_⟩
  have hc : 0 < c := hc_mem.1
  have hc_sm_mem : c ∈ Ioo 0 c_sm := ⟨hc, hc_mem.2.trans_le (min_le_left _ _)⟩
  have hc_lg_mem : c ∈ Ioo 0 c_lg :=
    ⟨hc, hc_mem.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hc_mid_lt : c < c_mid := hc_mem.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_, _, hdbot, _, _, _, _, _⟩ := bistable_heteroclinic_confinement_and_limits
    hU_open hU_sub hφ h hc hu (fun τ ↦ Ioo_subset_Icc_self (hu_mem τ)) hbot htop
  have hlg_c := hlg hc_lg_mem hu hu_mem hbot htop hd0 hu0 hd_neg
  have hE0_lb : bistableMaxEnergy φ uₗ uᵣ - δ_mid / 2 ≤ bistableEnergy φ uᵣ (u_c 0) 0 := by
    have hdrop : bistableMaxEnergy φ uₗ uᵣ - bistableEnergy φ uᵣ (u_c 0) 0 ≤
        c * M_vel * (u_s - uₗ) := by
      have hbd : ∀ t, 0 ≤ deriv u_c t → deriv u_c t ≤ M_vel := fun t hdt ↦ by
        have hEt := (bistable_heteroclinic_confinement_and_limits hU_open hU_sub hφ h hc hu
          (fun τ ↦ Ioo_subset_Icc_self (hu_mem τ)) hbot htop).2.1 t
        have hΦt := bistablePotential_nonneg_of_mem_Icc h hφ_cont (Ioo_subset_Icc_self (hu_mem t))
        rw [bistableEnergy_apply] at hEt
        rw [← Real.sqrt_sq hdt, hM_vel_eq]; exact Real.sqrt_le_sqrt (by linarith)
      refine le_of_tendsto (bistableEnergy_drop_from_atBot hU_open hU_sub hφ h hc hu
        (fun τ ↦ Ioo_subset_Icc_self (hu_mem τ)) hbot htop hd0)
        (eventually_ge_atTop (0 : ℝ) |>.mono fun R _ ↦ ?_)
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ 0)
        ((hu.continuous_deriv.pow 2).intervalIntegrable (-R) 0)
        ((hu.continuous_deriv.intervalIntegrable (-R) 0).const_mul M_vel) fun t ht ↦ by
          have hdn : 0 ≤ deriv u_c t :=
            (eq_or_lt_of_le ht.2).elim (· ▸ hd0.ge) fun hlt ↦ (hd_neg t hlt).le
          change (deriv u_c t) ^ 2 ≤ M_vel * deriv u_c t; nlinarith [hbd t hdn]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hu.hasDerivAt t) (hu.continuous_deriv.intervalIntegrable (-R) 0)] at hmono
      change ∫ t in (-R)..0, (deriv u_c t) ^ 2 ≤ M_vel * (u_c 0 - u_c (-R)) at hmono
      have hdu0 : u_c 0 - u_c (-R) ≤ u_s - uₗ := by
        linarith only [(hu_mem 0).2, (hu_mem (-R)).1]
      have hdu := mul_le_mul_of_nonneg_left
        (hmono.trans (mul_le_mul_of_nonneg_left hdu0 hMvel.le)) hc.le
      linarith only [hdu]
    have hcm : c * M_vel * (u_s - uₗ) < δ_mid / 2 := by
      have hc1 : c < δ_mid / (2 * M_vel * (u_s - uₗ) + 1) := hc_mid_eq ▸ hc_mid_lt
      rw [lt_div_iff₀ (by have := sub_pos.mpr h.lt_outer; positivity)] at hc1
      nlinarith only [hc1, hc]
    linarith only [hdrop, hcm]
  have hreach_ex : ∃ τ_mid ∈ Ico (-T_reach) 0, u_c τ_mid = umid := by
    obtain ⟨T_lo, hT_lo⟩ := eventually_atBot.mp (hbot.eventually (Iio_mem_nhds humid_Ioo.1))
    let T1 := min T_lo (-1)
    have hT1 : T1 < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨τ_mid, hτm_mem, hτm_eq⟩ := intermediate_value_Ioo hT1.le hu.continuous.continuousOn
      ⟨hT_lo T1 (min_le_left _ _), humid_Ioo.2.trans hu0.1⟩
    obtain ⟨t_r, htr_mem, htr_eq⟩ := intermediate_value_Ioo hτm_mem.2.le hu.continuous.continuousOn
      ⟨hτm_eq.symm ▸ humid_Ioo.2, hu0.1⟩
    have htr_sub : 0 - t_r ≤ Real.pi / (2 * Real.sqrt m_Rt) :=
      arctan_quarter_cycle_after_root hc.le hm_Rt htr_mem.1 htr_mem.2
        (by norm_num : (1 : ℝ) ^ 2 = 1) hu (fun t ht ↦ by simpa using hd_neg t ht.2) htr_eq
        fun t ht ↦ hforce_Rt (u_c t) ⟨by
          have hm0 : StrictMonoOn u_c (Icc t_r 0) := strictMonoOn_of_deriv_pos (convex_Icc t_r 0)
            hu.continuous.continuousOn fun s hs ↦
              hd_neg s (interior_Icc (a := t_r) (b := 0) ▸ hs).2
          exact htr_eq ▸ hm0.monotoneOn (left_mem_Icc.mpr htr_mem.2.le) ht ht.1,
          (hu_mem t).2.le⟩
    refine ⟨τ_mid, ⟨?_, hτm_mem.2⟩, hτm_eq⟩
    have hE_anti : ∀ t₁ t₂, t₁ ≤ t₂ → bistableEnergy φ uᵣ (u_c t₂) (deriv u_c t₂) ≤
        bistableEnergy φ uᵣ (u_c t₁) (deriv u_c t₁) := fun t₁ t₂ h12 ↦
      bistableEnergy_antitone_on hU_open hU_sub hφ.continuousOn h.lt_mid.le h.lt_barrier.le
        hc.le h12 (hu.on (Icc t₁ t₂)) fun t _ ↦ Ioo_subset_Icc_self (hu_mem t)
    have hmono_mid : StrictMonoOn u_c (Icc τ_mid t_r) :=
      strictMonoOn_of_deriv_pos (convex_Icc τ_mid t_r) hu.continuous.continuousOn
        fun s hs ↦ hd_neg s ((interior_Icc (a := τ_mid) (b := t_r) ▸ hs).2.trans htr_mem.2)
    have hvel_lb : ∀ s ∈ Icc τ_mid t_r, Real.sqrt δ_mid ≤ deriv u_c s := fun s hs ↦ by
      have hus_mem : u_c s ∈ Icc umid uᵣ := ⟨hτm_eq ▸ hmono_mid.monotoneOn
        (left_mem_Icc.mpr htr_mem.1.le) hs hs.1,
        htr_eq ▸ hmono_mid.monotoneOn hs (right_mem_Icc.mpr htr_mem.1.le) hs.2⟩
      have hΦs : bistablePotential φ uᵣ (u_c s) ≤ bistablePotential φ uᵣ umid :=
        (strictAntiOn_bistablePotential_left_env h hφ_cont).antitoneOn
          ⟨humid_Ioo.1.le, humid_Ioo.2.le⟩ ⟨(hu_mem s).1.le, hus_mem.2⟩ hus_mem.1
      have hEs := hE_anti s 0 (hs.2.trans htr_mem.2.le)
      rw [bistableEnergy_apply, bistableEnergy_apply, hd0, zero_pow two_ne_zero, zero_div,
        zero_add] at hEs
      have hE0_pot : bistableMaxEnergy φ uₗ uᵣ - δ_mid / 2 ≤ bistablePotential φ uᵣ (u_c 0) := by
        simpa [bistableEnergy_apply] using hE0_lb
      have hds2 : δ_mid ≤ (deriv u_c s) ^ 2 := by
        rw [hδ_mid_eq] at hE0_pot ⊢; linarith only [hEs, hΦs, hE0_pot]
      rw [← Real.sqrt_sq (hd_neg s (hs.2.trans_lt htr_mem.2)).le]
      exact Real.sqrt_le_sqrt hds2
    have hsub_u := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hu.hasDerivAt s) (hu.continuous_deriv.intervalIntegrable τ_mid t_r)
    have hint := intervalIntegral.integral_mono_on (μ := volume) htr_mem.1.le
      intervalIntegrable_const (hu.continuous_deriv.intervalIntegrable τ_mid t_r) hvel_lb
    rw [intervalIntegral.integral_const, smul_eq_mul, hsub_u, htr_eq, hτm_eq] at hint
    have hdt_mid : t_r - τ_mid ≤ (uᵣ - uₗ) / (2 * Real.sqrt δ_mid) := by
      have heq : uᵣ - umid = (uᵣ - uₗ) / 2 := by dsimp [umid]; ring
      rw [heq] at hint
      rw [le_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hδ_mid_pos))]
      have h_eq : (t_r - τ_mid) * (2 * Real.sqrt δ_mid) = 2 * ((t_r - τ_mid) * Real.sqrt δ_mid) :=
        by ring
      linarith only [hint, h_eq]
    rw [hT_reach_eq]; linarith only [htr_sub, hdt_mid]
  obtain ⟨τ_mid, hτm_mem, hτm_eq⟩ := hreach_ex
  have hk_le_inv : kₗ ≤ k_L * min 1 (1 / c) :=
    mul_le_mul_of_nonneg_left (min_le_min le_rfl (one_div_le_one_div_of_le hc hc_mem.2.le)) hkL.le
  have hk_le_ML : kₗ ≤ M_L := by
    calc kₗ ≤ k_L * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hkL.le
      _ = k_L := mul_one _
      _ ≤ M_L := le_max_right _ _
  have hleft_bd : ∀ τ ≤ 0, 0 < u_c τ - uₗ ∧ |u_c τ - uₗ| ≤ C * Real.exp (kₗ * τ) := fun τ hτ ↦ by
    have hpos_lu := sub_pos.mpr (hu_mem τ).1
    rw [abs_of_pos hpos_lu]; refine ⟨hpos_lu, ?_⟩
    rcases le_or_gt τ τ_mid with hle_mid | hgt_mid
    · have hu_Ioc : ∀ s ≤ τ_mid, u_c s ∈ Ioc uₗ umid := fun s hs ↦ by
        refine ⟨(hu_mem s).1, ?_⟩
        rcases eq_or_lt_of_le hs with rfl | hlt
        · exact hτm_eq.le
        · have hm0 : StrictMonoOn u_c (Icc s τ_mid) :=
            strictMonoOn_of_deriv_pos (convex_Icc s τ_mid) hu.continuous.continuousOn
              fun t ht ↦ hd_neg t ((interior_Icc (a := s) (b := τ_mid) ▸ ht).2.trans hτm_mem.2)
          exact hτm_eq ▸ (hm0 (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt).le
      obtain ⟨_, _, hy_r, hr_rt, hk_r⟩ :=
        hleft_tail hc hu hu_Ioc hbot hdbot τ hle_mid
      let r := (-c + Real.sqrt (c ^ 2 + 4 * η)) / 2
      have hkl_r : kₗ ≤ r := hk_le_inv.trans hk_r
      have hexp_split : r * (τ - τ_mid) ≤ kₗ * τ + M_L * T_reach := by
        have h1 : r * τ ≤ kₗ * τ := mul_le_mul_of_nonpos_right hkl_r hτ
        have h2 : r * (-τ_mid) ≤ M_L * T_reach :=
          mul_le_mul (hr_rt.le.trans (le_max_left _ _)) (by linarith only [hτm_mem.1])
            (by linarith only [hτm_mem.2]) (Real.sqrt_nonneg η |>.trans (le_max_left _ _))
        have h3 : r * (τ - τ_mid) = r * τ + r * (-τ_mid) := by ring
        linarith only [h1, h2, h3]
      have hdiff_le : u_c τ_mid - uₗ ≤ u_s - uₗ := by
        rw [hτm_eq]; dsimp [umid]; linarith only [h.lt_mid, h.lt_barrier]
      calc u_c τ - uₗ ≤ (u_c τ_mid - uₗ) * Real.exp (r * (τ - τ_mid)) := hy_r
        _ ≤ (u_s - uₗ) * Real.exp (kₗ * τ + M_L * T_reach) :=
            mul_le_mul hdiff_le (Real.exp_le_exp.mpr hexp_split) (Real.exp_pos _).le
              (sub_pos.mpr h.lt_outer).le
        _ = C_L * Real.exp (kₗ * τ) := by
            rw [hC_L_eq, Real.exp_add]; ring
        _ ≤ C * Real.exp (kₗ * τ) := mul_le_mul_of_nonneg_right hCL_le (Real.exp_pos _).le
    · have hkT : 0 ≤ kₗ * τ + M_L * T_reach := by
        have h1 : kₗ * (-τ) ≤ M_L * T_reach :=
          mul_le_mul hk_le_ML (by linarith only [hτm_mem.1, hgt_mid]) (neg_nonneg.mpr hτ)
            (hkL.le.trans (le_max_right _ _))
        have h2 : kₗ * τ + kₗ * (-τ) = 0 := by ring
        linarith only [h1, h2]
      have h1 : (1 : ℝ) ≤ Real.exp (M_L * T_reach) * Real.exp (kₗ * τ) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith only [hkT])
      calc u_c τ - uₗ ≤ u_s - uₗ := by linarith only [(hu_mem τ).2]
        _ ≤ (u_s - uₗ) * (Real.exp (M_L * T_reach) * Real.exp (kₗ * τ)) :=
            le_mul_of_one_le_right (sub_pos.mpr h.lt_outer).le h1
        _ = C_L * Real.exp (kₗ * τ) := by rw [hC_L_eq]; ring
        _ ≤ C * Real.exp (kₗ * τ) := mul_le_mul_of_nonneg_right hCL_le (Real.exp_pos _).le
  have hright_bd : ∀ τ ≥ 0, |u_c τ - uᵣ| ≤ C * Real.exp (-kᵣ * c * τ) := fun τ hτ ↦ by
    have hk_rc : kᵣ * c ≤ (κ_v / 2) * min c (1 / max c 1) := by
      have h1 : 1 ≤ max c₀ 1 := le_max_right _ _
      have hmax_c : max c 1 ≤ max c₀ 1 := max_le (hc_mem.2.le.trans (le_max_left _ _)) h1
      have hmin1 : c / (max c₀ 1) ^ 2 ≤ c :=
        div_le_self hc.le (by nlinarith only [h1])
      have hmin2 : c / (max c₀ 1) ^ 2 ≤ 1 / max c 1 := by
        have hpos_m : 0 < max c₀ 1 := lt_of_lt_of_le zero_lt_one h1
        calc c / (max c₀ 1) ^ 2 ≤ max c₀ 1 / (max c₀ 1) ^ 2 :=
              div_le_div_of_nonneg_right (hc_mem.2.le.trans (le_max_left _ _)) (sq_nonneg _)
          _ = 1 / max c₀ 1 := by field_simp [hpos_m.ne']
          _ ≤ 1 / max c 1 :=
              one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_c
      calc kᵣ * c = (κ_v / 2) * (c / (max c₀ 1) ^ 2) := by dsimp [kᵣ]; ring
        _ ≤ (κ_v / 2) * min c (1 / max c 1) :=
            mul_le_mul_of_nonneg_left (le_min hmin1 hmin2) (half_pos hκ_v).le
    have hk_Lhi : kᵣ * c * (L_hi / c) ≤ (κ_v / 2) * L_hi := by
      have h1 := mul_le_mul_of_nonneg_right hk_rc (div_pos hLhi hc).le
      calc kᵣ * c * (L_hi / c) ≤ (κ_v / 2) * min c (1 / max c 1) * (L_hi / c) := h1
        _ ≤ (κ_v / 2) * c * (L_hi / c) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (half_pos hκ_v).le) (div_pos hLhi hc).le
        _ = (κ_v / 2) * L_hi := by field_simp [hc.ne']
    rcases le_or_gt τ (L_hi / c) with hle_L | hgt_L
    · have h1 : (1 : ℝ) ≤ Real.exp ((κ_v / 2) * L_hi) * Real.exp (-kᵣ * c * τ) := by
        rw [← Real.exp_add]; refine Real.one_le_exp ?_
        have hkτ : kᵣ * c * τ ≤ kᵣ * c * (L_hi / c) :=
          mul_le_mul_of_nonneg_left hle_L (mul_pos hkᵣ_pos hc).le
        linarith only [hkτ, hk_Lhi]
      have habs_u : |u_c τ - uᵣ| ≤ u_s - uₗ := abs_le.mpr
        ⟨by linarith only [(hu_mem τ).1, h.lt_barrier], by linarith only [(hu_mem τ).2, h.lt_mid]⟩
      calc |u_c τ - uᵣ| ≤ u_s - uₗ := habs_u
        _ ≤ max (Real.sqrt (6 * E_m / m_v)) (u_s - uₗ) := le_max_right _ _
        _ ≤ max (Real.sqrt (6 * E_m / m_v)) (u_s - uₗ) *
            (Real.exp ((κ_v / 2) * L_hi) * Real.exp (-kᵣ * c * τ)) :=
            le_mul_of_one_le_right (by positivity) h1
        _ = C_R * Real.exp (-kᵣ * c * τ) := by rw [hC_R_eq]; ring
        _ ≤ C * Real.exp (-kᵣ * c * τ) := mul_le_mul_of_nonneg_right hCR_le (Real.exp_pos _).le
    · have htrap : ∀ s ≥ L_hi / c, u_c s ∈ Icc u_lo u_hi := fun s hs ↦ by
        have hEs := hlg_c s hs
        have hΦs : bistablePotential φ uᵣ (u_c s) ≤ E_m := by
          rw [bistableEnergy_apply] at hEs; linarith only [hEs, sq_nonneg (deriv u_c s)]
        exact hwell_sub (u_c s) (Ioo_subset_Icc_self (hu_mem s)) hΦs
      have hvir_τ := (hvir hc hu htrap τ hgt_L.le).2
      have hE_L_ub : bistableEnergy φ uᵣ (u_c (L_hi / c)) (deriv u_c (L_hi / c)) ≤ E_m :=
        hlg_c (L_hi / c) le_rfl
      have hamp_le : Real.sqrt (6 * bistableEnergy φ uᵣ (u_c (L_hi / c))
          (deriv u_c (L_hi / c)) / m_v) ≤ Real.sqrt (6 * E_m / m_v) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith only [hE_L_ub]) hm_v.le)
      have hexp_le : Real.exp (-(κ_v / 2) * min c (1 / max c 1) * (τ - L_hi / c)) ≤
          Real.exp ((κ_v / 2) * L_hi) * Real.exp (-kᵣ * c * τ) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hsub_ge : kᵣ * c * (τ - L_hi / c) ≤ (κ_v / 2) * min c (1 / max c 1) * (τ - L_hi / c) :=
          mul_le_mul_of_nonneg_right hk_rc (sub_nonneg.mpr hgt_L.le)
        have hring1 : kᵣ * c * (τ - L_hi / c) = kᵣ * c * τ - kᵣ * c * (L_hi / c) := by ring
        have hring2 : -(κ_v / 2) * min c (1 / max c 1) * (τ - L_hi / c) =
            -((κ_v / 2) * min c (1 / max c 1) * (τ - L_hi / c)) := by ring
        linarith only [hsub_ge, hk_Lhi, hring1, hring2]
      calc |u_c τ - uᵣ|
          ≤ Real.sqrt (6 * bistableEnergy φ uᵣ (u_c (L_hi / c)) (deriv u_c (L_hi / c)) / m_v) *
              Real.exp (-(κ_v / 2) * min c (1 / max c 1) * (τ - L_hi / c)) := hvir_τ
        _ ≤ Real.sqrt (6 * E_m / m_v) *
              (Real.exp ((κ_v / 2) * L_hi) * Real.exp (-kᵣ * c * τ)) :=
            mul_le_mul hamp_le hexp_le (Real.exp_pos _).le (Real.sqrt_nonneg _)
        _ ≤ max (Real.sqrt (6 * E_m / m_v)) (u_s - uₗ) *
              (Real.exp ((κ_v / 2) * L_hi) * Real.exp (-kᵣ * c * τ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = C_R * Real.exp (-kᵣ * c * τ) := by rw [hC_R_eq]; ring
        _ ≤ C * Real.exp (-kᵣ * c * τ) := mul_le_mul_of_nonneg_right hCR_le (Real.exp_pos _).le
  exact ⟨hlg_c, fun k₀ n hEk hkn ↦ ⟨(hsm hc_sm_mem hu hu_mem hbot htop hd0 hu0 k₀ n hEk).1 hkn |>.1,
      (hsm hc_sm_mem hu hu_mem hbot htop hd0 hu0 k₀ n hEk).1 hkn |>.2.1,
      (hsm hc_sm_mem hu hu_mem hbot htop hd0 hu0 k₀ n hEk).1 hkn |>.2.2,
      (hsm hc_sm_mem hu hu_mem hbot htop hd0 hu0 k₀ n hEk).2 hkn⟩,
    ⟨τ_mid, hτm_mem, hτm_eq⟩, hleft_bd, hright_bd⟩

end Papers.arxiv_2301_00197
