module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Determinants of
   successful mitigation in coupled social-climate dynamics", arXiv:2309.08026 (v1),
   https://arxiv.org/abs/2309.08026v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08026.DelayInvariance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Asymptotic Regimes, Hysteresis, Witnesses, and Monotonicity for Coupled Delay Dynamics

Formalizes the asymptotic regime theorems and qualitative dynamics from Section 4 and Figures 7–12
of Shu and Fu (2023), `arXiv:2309.08026v1`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- Exponential collapse `v(t) → 0` under extreme low or extreme high ambient temperature (`Barren`
  and `Brown` regimes, impossibility of `Green` or non-mitigator survival).
- Favorable ambient temperature non-mitigator survival (`T_v ∈ (23 - √50, 23 + √50)`, including
  `T_v ∈ [20, 30]` and quantitative bounds at `T_v = 25`).
- Full mitigation survival (`Green`), dieback prevention at `T_v = 15`, bistable hysteresis at
  `T_v = 33`, concrete interior initial-condition witnesses `(v₀, x₀) ∈ (0, 1)^2` for `Barren`,
  `Brown`, and `Green`, and pointwise monotonicity of vegetation with respect to mitigation.

## Main declarations

- Extreme ambient temperature collapse: `coupledTrajectory_v_exp_decay_of_extreme_Tv`,
  `no_green_or_nonmitigator_survival_of_extreme_Tv`, `extreme_Tv_barren_and_brown_classification`,
  `exists_interior_barren_witness`, `exists_interior_brown_witness`.
- Optimal temperature non-mitigator survival: `optimal_Tv_nonmitigator_survival`,
  `Icc_20_30_nonmitigator_survival`, `Tv_25_nonmitigator_survival_bounds`,
  `exists_interior_nonmitigator_survival_witness`.
- Full mitigation survival, hysteresis, and comparison: `full_mitigation_green_survival`,
  `mitigation_prevents_dieback_at_15`, `hysteresis_bistable_at_33`,
  `exists_interior_green_witness`, `coupledTrajectory_v_mono_x`.

## Source correspondence

- `elsarticle-template-num.tex:345-465` and Figures 7–12 (`barren-*.jpg`, `brown-*.jpg`,
  `green-*.jpg`, `purple-*.jpg`).
-/

public section

namespace Papers.arxiv_2309_08026

open Real Set Filter
open scoped Topology

/-! ### 1. Extreme Ambient Temperature Collapse -/

private theorem extreme_Tv_phi_max {Tv : ℝ}
    (hTv : Tv < 23 - Real.sqrt (500 / 6) ∨ sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1) < 1 / 6) :
    ∃ M : ℝ, 0 ≤ M ∧ M < 1 / 6 ∧ ∀ w ∈ Icc (0 : ℝ) 1, phiUncoupled Tv w ≤ M := by
  obtain ⟨w_max, hw_mem, hw_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ (continuous_phiUncoupled_local Tv).continuousOn
  refine ⟨max 0 (phiUncoupled Tv w_max), le_max_left _ _, max_lt (by norm_num) ?_,
    fun w hw ↦ (hw_max hw).trans (le_max_right _ _)⟩
  rcases hTv with hlow | hpeak
  · exact phiUncoupled_lt_of_lt_low_thresh (c := 1 / 6) (by norm_num)
      (by rwa [show (100 * (1 - (1 / 6 : ℝ))) = 500 / 6 by norm_num]) w_max hw_mem
  · exact phiUncoupled_lt_of_peak_lt hpeak w_max hw_mem

/-- Exponential decay and collapse `v(t) → 0` under extreme low or extreme high ambient
temperature. -/
theorem coupledTrajectory_v_exp_decay_of_extreme_Tv {Tv Tc v₀ x₀ : ℝ}
    (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    {v x : ℝ → ℝ} (h : IsCoupledTrajectory Tv Tc v₀ x₀ v x)
    (hTv : Tv < 23 - Real.sqrt (500 / 6) ∨
      sSup (phiUncoupled Tv '' Set.Icc (0 : ℝ) 1) < 1 / 6) :
    ∃ c > 0, (∀ t ≥ 10, v t ≤ v 10 * Real.exp (-c * (t - 10))) ∧
      Filter.Tendsto v Filter.atTop (nhds 0) := by
  obtain ⟨M, _, hM6, hphi_le⟩ := extreme_Tv_phi_max hTv
  have hinv := coupledTrajectory_invariant_Icc hv₀ hx₀ h
  refine ⟨1 / 5 - (6 / 5 : ℝ) * M, by linarith,
    v_tendsto_zero_of_factor_neg hv₀ hx₀ h (by linarith) fun s hs ↦ ?_⟩
  have hs0 : (0 : ℝ) ≤ s := (by norm_num : (0 : ℝ) ≤ 10).trans hs
  have hphi := hphi_le (v s) (hinv s hs0).1
  rw [coupledForestFactor_eq_phi]
  rcases le_or_gt (phiUncoupled Tv (v s)) 0 with hp | hp <;>
    nlinarith [(hinv s hs0).2.1, (hinv s hs0).2.2]

private theorem extreme_Tv_v_tendsto {Tv Tc v₀ x₀ : ℝ}
    (hv₀ : v₀ ∈ Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    {v x : ℝ → ℝ} (h : IsCoupledTrajectory Tv Tc v₀ x₀ v x)
    (hTv : Tv < 23 - Real.sqrt (500 / 6) ∨ sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1) < 1 / 6) :
    Tendsto v atTop (nhds 0) := by
  obtain ⟨_, _, _, hv⟩ := coupledTrajectory_v_exp_decay_of_extreme_Tv hv₀ hx₀ h hTv; exact hv

/-- Neither green survival nor non-mitigator survival can occur under extreme ambient
temperatures. -/
theorem no_green_or_nonmitigator_survival_of_extreme_Tv {Tv Tc v₀ x₀ : ℝ}
    (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    {v x : ℝ → ℝ} (h : IsCoupledTrajectory Tv Tc v₀ x₀ v x)
    (hTv : Tv < 23 - Real.sqrt (500 / 6) ∨
      sSup (phiUncoupled Tv '' Set.Icc (0 : ℝ) 1) < 1 / 6) :
    ¬ IsGreenOutcome v x ∧ ¬ IsNonMitigatorSurvivalOutcome v x := by
  have hv_tend := extreme_Tv_v_tendsto hv₀ hx₀ h hTv
  refine ⟨fun hg ↦ ?_, fun hn ↦ ?_⟩
  · obtain ⟨⟨_, _, hv_s⟩, _⟩ := isGreenOutcome_iff.mp hg
    linarith [tendsto_nhds_unique hv_tend hv_s]
  · obtain ⟨⟨_, _, hv_s⟩, _⟩ := isNonMitigatorSurvivalOutcome_iff.mp hn
    linarith [tendsto_nhds_unique hv_tend hv_s]

/-- Classification of extreme-temperature trajectories into "Barren" (`x₀ = 0`) and "Brown"
(`x₀ = 1`, or `x₀ ∈ (0, 1]` with `Tc < (1/3) log(3/2)`). -/
theorem extreme_Tv_barren_and_brown_classification {Tv Tc v₀ : ℝ}
    (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1)
    (hTv : Tv < 23 - Real.sqrt (500 / 6) ∨
      sSup (phiUncoupled Tv '' Set.Icc (0 : ℝ) 1) < 1 / 6) :
    (∀ {v x}, IsCoupledTrajectory Tv Tc v₀ 0 v x → IsBarrenOutcome v x) ∧
    (∀ {v x}, IsCoupledTrajectory Tv Tc v₀ 1 v x → IsBrownOutcome v x) ∧
    (Tc < (1 / 3 : ℝ) * Real.log (3 / 2) → ∀ {x₀}, x₀ ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ {v x}, IsCoupledTrajectory Tv Tc v₀ x₀ v x → IsBrownOutcome v x) := by
  refine ⟨fun {v x} h ↦ isBarrenOutcome_iff.mpr ⟨extreme_Tv_v_tendsto hv₀ (by norm_num) h hTv,
      tendsto_nhds_of_eventually_eq ((eventually_ge_atTop (0 : ℝ)).mono
        (coupledTrajectory_x_zero hv₀ h))⟩,
    fun {v x} h ↦ isBrownOutcome_iff.mpr ⟨extreme_Tv_v_tendsto hv₀ (by norm_num) h hTv,
      tendsto_nhds_of_eventually_eq ((eventually_ge_atTop (0 : ℝ)).mono
        (coupledTrajectory_x_one hv₀ h))⟩,
    fun hTc {x₀} hx₀ {v x} h ↦ isBrownOutcome_iff.mpr ?_⟩
  have hv_tend := extreme_Tv_v_tendsto hv₀ ⟨hx₀.1.le, hx₀.2⟩ h hTv
  refine ⟨hv_tend, ?_⟩
  rcases hx₀.2.lt_or_eq with hx_lt1 | rfl
  · have hx_pos := fun t ht ↦ (coupledTrajectory_x_mem_Ioo hv₀ ⟨hx₀.1, hx_lt1⟩ h t ht).1
    have hexp : Real.exp (3 * Tc) < 3 / 2 :=
      (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log (by norm_num))
    let L : ℝ := 5 / (1 + Real.exp (3 * Tc))
    have hL_gt : 2 < L := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    let δ : ℝ := (L - 2) / 2
    have hv_del : Tendsto (fun s ↦ v (s - 10)) atTop (nhds 0) := hv_tend.comp
      (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-10) tendsto_id)
    have harg_t : Tendsto (fun s ↦ -3 * (-(15 / 2 : ℝ) * v s + (15 / 2 : ℝ) * v (s - 10) - Tc))
        atTop (nhds (3 * Tc)) := by
      simpa using (tendsto_const_nhds (x := (-3 : ℝ))).mul
        ((((tendsto_const_nhds (x := -(15 / 2 : ℝ))).mul hv_tend).add
          ((tendsto_const_nhds (x := (15 / 2 : ℝ))).mul hv_del)).sub_const Tc)
    have hf_tend : Tendsto (fun s ↦ 5 / (1 + Real.exp
        (-3 * (-(15 / 2 : ℝ) * v s + (15 / 2 : ℝ) * v (s - 10) - Tc)))) atTop (nhds L) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add ((Real.continuous_exp.tendsto _).comp harg_t))
        (by positivity)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      (hf_tend.eventually (Ici_mem_nhds (a := 2 + δ) (by dsimp [δ]; linarith)))
    exact tendsto_x_one_of_growthFactor_pos hv₀ ⟨hx₀.1.le, hx_lt1.le⟩ h (le_max_left 10 T₀)
      (δ := δ) (by dsimp [δ]; linarith) (hx_pos _ ((by norm_num : (0 : ℝ) ≤ 10).trans
        (le_max_left 10 T₀))) fun s hs ↦ by
        have hxs0 := (hx_pos s ((by norm_num : (0 : ℝ) ≤ 10).trans
          ((le_max_left 10 T₀).trans hs))).le
        have hfs := hT₀ s ((le_max_right 10 T₀).trans hs)
        rw [mitigationGrowthFactor_apply]; dsimp [δ] at hfs ⊢; linarith
  · exact tendsto_nhds_of_eventually_eq
      ((eventually_ge_atTop (0 : ℝ)).mono (coupledTrajectory_x_one hv₀ h))

private theorem extreme_Tv_34_phi_lt : sSup (phiUncoupled 34 '' Icc (0 : ℝ) 1) < 1 / 6 := by
  have hle : ∀ v ∈ Icc (0 : ℝ) 1, phiUncoupled 34 v ≤ 18323 / 125000 := fun v hv ↦ by
    have ht := phiUncoupled_le_tangent (Tv := 34) (by norm_num) (v₀ := 29 / 50) (by norm_num) hv
    rw [show phiUncoupled 34 (29 / 50) = 72219 / 500000 by rw [phiUncoupled_apply]; norm_num,
      show deriv (phiUncoupled 34) (29 / 50) = -(37 / 10000) by
        rw [(hasDerivAt_phiUncoupled 34 (29 / 50)).deriv]; norm_num] at ht
    linarith [hv.1]
  have hne : (phiUncoupled 34 '' Icc (0 : ℝ) 1).Nonempty :=
    ⟨phiUncoupled 34 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  exact (csSup_le hne (by rintro y ⟨v, hv, rfl⟩; exact hle v hv)).trans_lt (by norm_num)

private theorem v_le_of_Tv_34 {Tc v₀ x₀ : ℝ} (hv₀ : v₀ ∈ Ioc (0 : ℝ) (1 / 10))
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) {v x : ℝ → ℝ} (h : IsCoupledTrajectory 34 Tc v₀ x₀ v x) :
    ∀ t ∈ Ici (0 : ℝ), v t ∈ Icc (0 : ℝ) v₀ := by
  have hinv := coupledTrajectory_invariant_Icc ⟨hv₀.1.le, by linarith [hv₀.2]⟩ hx₀ h
  rcases isCoupledTrajectory_iff.mp h with ⟨hv0, _, hv_cont, _, hphase1, hphase2⟩
  have hphi_neg : phiUncoupled 34 v₀ < 0 := by
    rw [phiUncoupled_apply]
    have hsq : (441 / 4 : ℝ) ≤ (34 - 23 - 5 * v₀) ^ 2 := by nlinarith [hv₀.2]
    exact mul_neg_of_pos_of_neg (by linarith [hv₀.2]) (by linarith)
  have h10 : ∀ t ∈ Icc (0 : ℝ) 10, v t ≤ v₀ := le_of_hasDerivWithinAt_at_barrier_neg_Icc
    (hv_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc (hphase1 s (Ico_subset_Icc_self hs)).1 hs)
    (by rw [hv0]) fun s _ hvs ↦ by
      rw [hvs, uncoupledRhs_eq, uncoupledReduced_apply]; nlinarith [hv₀.1]
  have hge10 : ∀ t ∈ Ici (10 : ℝ), v t ≤ v₀ :=
    le_barrier_Ici10 hv_cont (fun s hs ↦ (hphase2 s hs).1)
      (h10 10 ⟨by norm_num, le_rfl⟩) fun s hs hvs ↦ by
        have hxs := (hinv s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)).2
        rw [hvs, coupledVegetationRhs_apply, coupledForestFactor_eq_phi]
        nlinarith [hv₀.1,
          mul_neg_of_pos_of_neg (by linarith [hxs.1] : (0 : ℝ) < 1 / 5 + 2 / 5 * x s) hphi_neg]
  intro t ht; refine ⟨(hinv t ht).1.1, ?_⟩
  rcases le_or_gt t 10 with ht10 | h10t
  · exact h10 t ⟨ht, ht10⟩
  · exact hge10 t h10t.le

/-- Concrete interior initial condition `(v₀, x₀) ∈ (0, 1)^2` with `T_c > 0` yielding a
"Barren" asymptotic outcome. -/
theorem exists_interior_barren_witness :
    ∃ Tv Tc v₀ x₀ : ℝ, 0 < Tc ∧ v₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ v x : ℝ → ℝ, IsCoupledTrajectory Tv Tc v₀ x₀ v x ∧ IsBarrenOutcome v x := by
  obtain ⟨v, x, htraj, hinv, _⟩ :=
    existsUnique_coupledTrajectory 34 2 (v₀ := 1 / 10) (x₀ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨34, 2, 1 / 10, 1 / 2, by norm_num, by norm_num, by norm_num, v, x, htraj,
    isBarrenOutcome_iff.mpr
      ⟨extreme_Tv_v_tendsto (by norm_num) (by norm_num) htraj (Or.inr extreme_Tv_34_phi_lt), ?_⟩⟩
  have hv_bd := v_le_of_Tv_34 (Tc := 2) (by norm_num) (by norm_num) htraj
  rcases isCoupledTrajectory_iff.mp htraj with ⟨_, _, _, hx_cont, hphase1, hphase2⟩
  have hx10 : x 10 = 1 / 2 := (hphase1 10 ⟨by norm_num, le_rfl⟩).2
  have hexp3 : (19 : ℝ) < Real.exp 3 := by
    have hp := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (27 / 10 : ℝ) < Real.exp 1)
      (by norm_num) (by norm_num : 3 ≠ 0)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  have hcost_lt : ∀ s ∈ Ici (10 : ℝ),
      5 / (1 + Real.exp (-3 * (-(15 / 2 : ℝ) * v s + (15 / 2 : ℝ) * v (s - 10) - 2))) < 1 / 4 :=
    fun s hs ↦ by
      have hvs := hv_bd s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)
      have hvd := hv_bd (s - 10) (sub_nonneg.mpr hs)
      have hden : 20 < 1 + Real.exp (-3 * (-(15 / 2 : ℝ) * v s + (15 / 2 : ℝ) * v (s - 10) - 2)) :=
        by linarith [Real.exp_lt_exp.mpr (by linarith [hvs.1, hvd.2] :
          3 < -3 * (-(15 / 2 : ℝ) * v s + (15 / 2 : ℝ) * v (s - 10) - 2))]
      exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hx_ub : ∀ t ∈ Ici (10 : ℝ), x t ≤ 3 / 4 :=
    le_barrier_Ici10 hx_cont (fun s hs ↦ (hphase2 s hs).2) (by rw [hx10]; norm_num)
      fun s hs hxs ↦ by have hc := hcost_lt s hs; rw [hxs, coupledMitigationRhs_apply]; nlinarith
  have hx_decay : ∀ t ≥ 10, x t ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 16 : ℝ) * (t - 10)) := fun t ht ↦
    (ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (a := 10) (lam := 1 / 16)
      (hx_cont.mono (Ici_subset_Ici.mpr (by norm_num)))
      (fun s hs ↦ (hphase2 s hs).2.mono (Ici_subset_Ici.mpr hs))
      (fun s hs ↦ by
        have hxs := (hinv s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)).2
        have hxb := hx_ub s hs; have hc := hcost_lt s hs
        have hprod : (1 - x s) * (2 * x s - 2 + 5 / (1 + Real.exp
            (-3 * (-(15 / 2 : ℝ) * v s + (15 / 2 : ℝ) * v (s - 10) - 2)))) ≤ -(1 / 16) := by
          nlinarith
        rw [coupledMitigationRhs_apply]; nlinarith [hxs.1]) ht).trans_eq (by rw [hx10])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mul_exp_neg_sub_atTop (1 / 2) 10 (by norm_num))
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hinv t ht).2.1)
    (eventually_ge_atTop (10 : ℝ) |>.mono hx_decay)

/-- Concrete interior initial condition `(v₀, x₀) ∈ (0, 1)^2` with `T_c > 0` yielding a
"Brown" asymptotic outcome. -/
theorem exists_interior_brown_witness :
    ∃ Tv Tc v₀ x₀ : ℝ, 0 < Tc ∧ v₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ v x : ℝ → ℝ, IsCoupledTrajectory Tv Tc v₀ x₀ v x ∧ IsBrownOutcome v x := by
  obtain ⟨v, x, htraj, _, _⟩ :=
    existsUnique_coupledTrajectory 34 (1 / 2) (v₀ := 1 / 100) (x₀ := 99 / 100)
      (by norm_num) (by norm_num)
  refine ⟨34, 1 / 2, 1 / 100, 99 / 100, by norm_num, by norm_num, by norm_num, v, x, htraj,
    isBrownOutcome_iff.mpr
      ⟨extreme_Tv_v_tendsto (by norm_num) (by norm_num) htraj (Or.inr extreme_Tv_34_phi_lt), ?_⟩⟩
  have hv_bd := v_le_of_Tv_34 (Tc := 1 / 2) (by norm_num) (by norm_num) htraj
  rcases isCoupledTrajectory_iff.mp htraj with ⟨_, _, _, hx_cont, hphase1, hphase2⟩
  have hx10 : x 10 = 99 / 100 := (hphase1 10 ⟨by norm_num, le_rfl⟩).2
  have hexp2 : Real.exp 2 < 15 / 2 := by
    have hp := pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < (272 / 100 : ℝ))
      (Real.exp_pos 1).le (by norm_num : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  have hcost_gt : ∀ s ∈ Ici (10 : ℝ), (10 / 17 : ℝ) <
      5 / (1 + Real.exp (-3 * (-(15 / 2 : ℝ) * v s + (15 / 2 : ℝ) * v (s - 10) - 1 / 2))) :=
    fun s hs ↦ by
      have hvs := hv_bd s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)
      have hvd := hv_bd (s - 10) (sub_nonneg.mpr hs)
      have hden : 1 + Real.exp (-3 * (-(15 / 2 : ℝ) * v s + (15 / 2 : ℝ) * v (s - 10) - 1 / 2)) <
          17 / 2 := by linarith [Real.exp_lt_exp.mpr (by linarith [hvs.2, hvd.1] :
        -3 * (-(15 / 2 : ℝ) * v s + (15 / 2 : ℝ) * v (s - 10) - 1 / 2) < 2)]
      exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hx_lb : ∀ t ∈ Ici (10 : ℝ), 99 / 100 ≤ x t :=
    ge_barrier_Ici10 hx_cont (fun s hs ↦ (hphase2 s hs).2) (by rw [hx10]) fun s hs hxs ↦ by
      have hc := hcost_gt s hs; rw [hxs, coupledMitigationRhs_apply]; nlinarith
  exact tendsto_x_one_of_growthFactor_pos (by norm_num) (by norm_num) htraj le_rfl (δ := 1 / 2)
    (by norm_num) (by rw [hx10]; norm_num) fun s hs ↦ by
      have hc := hcost_gt s hs; have hx_s := hx_lb s hs
      rw [mitigationGrowthFactor_apply]; linarith

/-! ### 2. Optimal Temperature Non-Mitigator Survival -/

private theorem boundary_survival_converge {Tv Tc v₀ x₀ x_const : ℝ}
    (hv₀ : v₀ ∈ Ioc (0 : ℝ) 1) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    {v x : ℝ → ℝ} (h : IsCoupledTrajectory Tv Tc v₀ x₀ v x)
    (hx_c0 : 0 ≤ x_const) (hx_const : ∀ t ∈ Ici (0 : ℝ), x t = x_const)
    (hphi0 : mitigationThreshold x_const < phiUncoupled Tv 0) :
    ∃ v_star ∈ Ioo (0 : ℝ) 1, coupledVegetationRhs Tv v_star x_const = 0 ∧
      Tendsto v atTop (nhds v_star) := by
  have hmt : 0 < mitigationThreshold x_const := by rw [mitigationThreshold_apply]; positivity
  obtain ⟨v_star, hvs_mem, hvs_eq, hleft, hright, hder⟩ := phiUncoupled_sign_of_gt hmt hphi0
  have hv_tend := boundary_attractor_converge ⟨hv₀.1.le, hv₀.2⟩ hx₀ h hx_const hx_c0 le_rfl
    (coupledTrajectory_v_pos hv₀ hx₀ h 10 (by norm_num)) hvs_mem.1 hvs_mem.2 hvs_eq
    (fun w hw ↦ hleft w ⟨hw.1.le, hw.2⟩) hright hder
  have hcrhs : coupledVegetationRhs Tv v_star x_const = 0 := by
    rw [coupledVegetationRhs_apply, coupledForestFactor_eq_phi, hvs_eq, mitigationThreshold_apply]
    have hne : (2 : ℝ) + 4 * x_const ≠ 0 := by linarith
    field_simp; ring
  exact ⟨v_star, hvs_mem, hcrhs, hv_tend⟩

/-- Under favorable ambient temperature `T_v ∈ (23 - √50, 23 + √50)`, trajectories starting with
`v₀ ∈ (0, 1]` and no mitigators (`x₀ = 0`) remain at `x = 0` and converge to the unique positive
equilibrium `v*(0, T_v) ∈ (0, 1)`. -/
theorem optimal_Tv_nonmitigator_survival {Tv Tc v₀ : ℝ}
    (hTv : Tv ∈ Set.Ioo (23 - Real.sqrt 50) (23 + Real.sqrt 50))
    (hv₀ : v₀ ∈ Set.Ioc (0 : ℝ) 1) {v x : ℝ → ℝ}
    (h : IsCoupledTrajectory Tv Tc v₀ 0 v x) :
    IsNonMitigatorSurvivalOutcome v x ∧
      (∃ v_star ∈ Set.Ioo (0 : ℝ) 1,
        coupledVegetationRhs Tv v_star 0 = 0 ∧
        Filter.Tendsto v Filter.atTop (nhds v_star)) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), x t = 0 := by
  have hx0 := coupledTrajectory_x_zero ⟨hv₀.1.le, hv₀.2⟩ h
  have hphi0 : mitigationThreshold 0 < phiUncoupled Tv 0 := by
    rw [mitigationThreshold_apply, show (1 : ℝ) / (2 + 4 * 0) = 1 / 2 by norm_num,
      phiUncoupled_gt_iff (c := 1 / 2) (by norm_num),
      show (100 * (1 - (1 / 2 : ℝ))) = 50 by norm_num]
    exact hTv
  obtain ⟨v_star, hvs_mem, hcrhs, hv_tend⟩ :=
    boundary_survival_converge hv₀ (by norm_num) h le_rfl hx0 hphi0
  exact ⟨isNonMitigatorSurvivalOutcome_iff.mpr ⟨⟨v_star, hvs_mem.1, hv_tend⟩,
    tendsto_nhds_of_eventually_eq ((eventually_ge_atTop (0 : ℝ)).mono hx0)⟩,
    ⟨v_star, hvs_mem, hcrhs, hv_tend⟩, hx0⟩

/-- On the favorable ambient-temperature band `T_v ∈ [20, 30]` noted in Section 4, trajectories
starting with `v₀ ∈ (0, 1]` and no mitigators (`x₀ = 0`) remain at `x = 0` and converge to the
positive non-mitigator survival equilibrium `v*(0, T_v) ∈ (0, 1)`. -/
theorem Icc_20_30_nonmitigator_survival {Tv Tc v₀ : ℝ}
    (hTv : Tv ∈ Set.Icc (20 : ℝ) 30) (hv₀ : v₀ ∈ Set.Ioc (0 : ℝ) 1) {v x : ℝ → ℝ}
    (h : IsCoupledTrajectory Tv Tc v₀ 0 v x) :
    IsNonMitigatorSurvivalOutcome v x ∧
      (∃ v_star ∈ Set.Ioo (0 : ℝ) 1,
        coupledVegetationRhs Tv v_star 0 = 0 ∧
        Filter.Tendsto v Filter.atTop (nhds v_star)) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), x t = 0 := by
  have hsq50 : (7 : ℝ) < Real.sqrt 50 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  exact optimal_Tv_nonmitigator_survival ⟨by linarith [hTv.1], by linarith [hTv.2]⟩ hv₀ h

/-- At `T_v = 25` with `x₀ = 0` and `v₀ ∈ (0, 1]`, vegetation converges to `v_* ∈ (0.49, 0.5)`. -/
theorem Tv_25_nonmitigator_survival_bounds {Tc v₀ : ℝ} (hv₀ : v₀ ∈ Set.Ioc (0 : ℝ) 1)
    {v x : ℝ → ℝ} (h : IsCoupledTrajectory 25 Tc v₀ 0 v x) :
    ∃ v_star : ℝ, (49 / 100 : ℝ) < v_star ∧ v_star < 1 / 2 ∧
      Filter.Tendsto v Filter.atTop (nhds v_star) := by
  have hsq50 : (2 : ℝ) < Real.sqrt 50 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  obtain ⟨_, ⟨v_star, hvs_mem, hcrhs, hv_tend⟩, _⟩ :=
    optimal_Tv_nonmitigator_survival ⟨by linarith, by linarith⟩ hv₀ h
  have hphi_vs : phiUncoupled 25 v_star = 1 / 2 := by
    rw [coupledVegetationRhs_apply, coupledForestFactor_eq_phi] at hcrhs
    rcases mul_eq_zero.mp hcrhs with rfl | hf
    · exact absurd hvs_mem.1 (lt_irrefl _)
    · linarith
  obtain ⟨v₁, _, _, hleft, hright, _⟩ :=
    phiUncoupled_sign_of_gt (Tv := 25) (c := 1 / 2) (by norm_num)
      (by rw [phiUncoupled_at_zero]; norm_num)
  have hEq : v_star = v₁ := by
    rcases lt_trichotomy v_star v₁ with hlt | rfl | hgt
    · linarith [hleft v_star ⟨hvs_mem.1.le, hlt⟩]
    · rfl
    · linarith [hright v_star ⟨hgt, hvs_mem.2.le⟩]
  subst hEq
  have h49 : (1 / 2 : ℝ) < phiUncoupled 25 (49 / 100) := by rw [phiUncoupled_apply]; norm_num
  have h50 : phiUncoupled 25 (1 / 2) < 1 / 2 := by rw [phiUncoupled_apply]; norm_num
  refine ⟨v_star, ?_, ?_, hv_tend⟩
  · by_contra hle; rcases (not_lt.mp hle).lt_or_eq with hlt | rfl <;>
      [linarith [hright (49 / 100) ⟨hlt, by norm_num⟩]; linarith]
  · by_contra hle; rcases (not_lt.mp hle).lt_or_eq with hlt | heq <;>
      [linarith [hleft (1 / 2) ⟨by norm_num, hlt⟩]; (rw [← heq] at hphi_vs; linarith)]

/-- Concrete interior initial condition `(v₀, x₀) ∈ (0, 1)^2` with `T_c > 0` yielding a
non-mitigator survival asymptotic outcome (`v(t) → v_* > 0`, `x(t) → 0`). -/
theorem exists_interior_nonmitigator_survival_witness :
    ∃ Tv Tc v₀ x₀ : ℝ, 0 < Tc ∧ v₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ v x : ℝ → ℝ, IsCoupledTrajectory Tv Tc v₀ x₀ v x ∧ IsNonMitigatorSurvivalOutcome v x := by
  obtain ⟨v, x, htraj, hinv, _⟩ :=
    existsUnique_coupledTrajectory 25 6 (v₀ := 1 / 2) (x₀ := 1 / 10) (by norm_num) (by norm_num)
  refine ⟨25, 6, 1 / 2, 1 / 10, by norm_num, by norm_num, by norm_num, v, x, htraj,
    isNonMitigatorSurvivalOutcome_iff.mpr ?_⟩
  rcases isCoupledTrajectory_iff.mp htraj with ⟨hv0, _, hv_cont, hx_cont, hphase1, hphase2⟩
  have hx10 : x 10 = 1 / 10 := (hphase1 10 ⟨by norm_num, le_rfl⟩).2
  have hphi_40 : (1 / 2 : ℝ) < phiUncoupled 25 (2 / 5) := by rw [phiUncoupled_apply]; norm_num
  have hphi_91 : phiUncoupled 25 (91 / 100) < 1 / 10 := by rw [phiUncoupled_apply]; norm_num
  have hv10_lb : ∀ t ∈ Icc (0 : ℝ) 10, 2 / 5 ≤ v t :=
    ge_of_hasDerivWithinAt_at_barrier_pos_Icc (hv_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc (hphase1 s (Ico_subset_Icc_self hs)).1 hs)
      (by rw [hv0]; norm_num) fun s _ hvs ↦ by
        rw [hvs, uncoupledRhs_eq, uncoupledReduced_apply]; linarith
  have hv10_ub : ∀ t ∈ Icc (0 : ℝ) 10, v t ≤ 91 / 100 :=
    le_of_hasDerivWithinAt_at_barrier_neg_Icc (hv_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc (hphase1 s (Ico_subset_Icc_self hs)).1 hs)
      (by rw [hv0]; norm_num) fun s _ hvs ↦ by
        rw [hvs, uncoupledRhs_eq, uncoupledReduced_apply]; linarith
  have hv_lb : ∀ t ∈ Ici (10 : ℝ), 2 / 5 ≤ v t :=
    ge_barrier_Ici10 hv_cont (fun s hs ↦ (hphase2 s hs).1)
      (hv10_lb 10 ⟨by norm_num, le_rfl⟩) fun s hs hvs ↦ by
        have hxs := (hinv s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)).2
        rw [hvs, coupledVegetationRhs_apply, coupledForestFactor_eq_phi]; nlinarith [hxs.1, hxs.2]
  have hv_ub : ∀ t ∈ Ici (10 : ℝ), v t ≤ 91 / 100 :=
    le_barrier_Ici10 hv_cont (fun s hs ↦ (hphase2 s hs).1)
      (hv10_ub 10 ⟨by norm_num, le_rfl⟩) fun s hs hvs ↦ by
        have hxs := (hinv s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)).2
        rw [hvs, coupledVegetationRhs_apply, coupledForestFactor_eq_phi]; nlinarith [hxs.1, hxs.2]
  have hv_all : ∀ s ∈ Ici (0 : ℝ), v s ∈ Icc (2 / 5 : ℝ) (91 / 100) := fun s hs ↦ by
    rcases le_or_gt s 10 with hs10 | h10s
    · exact ⟨hv10_lb s ⟨hs, hs10⟩, hv10_ub s ⟨hs, hs10⟩⟩
    · exact ⟨hv_lb s h10s.le, hv_ub s h10s.le⟩
  have hexp6 : (400 : ℝ) < Real.exp 6 := by
    have hp := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2718 / 1000 : ℝ) < Real.exp 1)
      (by norm_num) (by norm_num : 6 ≠ 0)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  have hcost_lt : ∀ s ∈ Ici (10 : ℝ),
      5 / (1 + Real.exp (-3 * (-(15 / 2 : ℝ) * v s + (15 / 2 : ℝ) * v (s - 10) - 6))) < 1 / 40 :=
    fun s hs ↦ by
      have hvs := hv_all s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)
      have hvd := hv_all (s - 10) (sub_nonneg.mpr hs)
      have hden : 400 < 1 + Real.exp (-3 * (-(15 / 2 : ℝ) * v s + (15 / 2 : ℝ) * v (s - 10) - 6)) :=
        by linarith [Real.exp_lt_exp.mpr (by linarith [hvs.1, hvs.2, hvd.1, hvd.2] :
          6 < -3 * (-(15 / 2 : ℝ) * v s + (15 / 2 : ℝ) * v (s - 10) - 6))]
      exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hx_ub : ∀ t ∈ Ici (10 : ℝ), x t ≤ 1 / 10 :=
    le_barrier_Ici10 hx_cont (fun s hs ↦ (hphase2 s hs).2) (by rw [hx10]) fun s hs hxs ↦ by
      have hc := hcost_lt s hs; rw [hxs, coupledMitigationRhs_apply]; nlinarith
  have hx_decay : ∀ t ≥ 10, x t ≤ (1 / 10 : ℝ) * Real.exp (-(3 / 2 : ℝ) * (t - 10)) := fun t ht ↦
    (ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (a := 10) (lam := 3 / 2)
      (hx_cont.mono (Ici_subset_Ici.mpr (by norm_num)))
      (fun s hs ↦ (hphase2 s hs).2.mono (Ici_subset_Ici.mpr hs))
      (fun s hs ↦ by
        have hxs := (hinv s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)).2
        have hxb := hx_ub s hs; have hc := hcost_lt s hs
        have hprod : (1 - x s) * (2 * x s - 2 + 5 / (1 + Real.exp
            (-3 * (-(15 / 2 : ℝ) * v s + (15 / 2 : ℝ) * v (s - 10) - 6)))) ≤ -(3 / 2) := by
          nlinarith
        rw [coupledMitigationRhs_apply]; nlinarith [hxs.1]) ht).trans_eq (by rw [hx10])
  have hx_tend : Tendsto x atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_mul_exp_neg_sub_atTop (1 / 10) 10 (by norm_num))
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hinv t ht).2.1)
      (eventually_ge_atTop (10 : ℝ) |>.mono hx_decay)
  obtain ⟨v_star, hvs_mem, hvs_eq, hleft, hright, hder⟩ :=
    phiUncoupled_sign_of_gt (Tv := 25) (c := 1 / 2) (by norm_num)
      (by rw [phiUncoupled_at_zero]; norm_num)
  have hvs_lo : 2 / 5 ≤ v_star := by
    by_contra hlt; linarith [hright (2 / 5) ⟨not_le.mp hlt, by norm_num⟩]
  have hvs_hi : v_star ≤ 91 / 100 := by
    by_contra hlt; linarith [hleft (91 / 100) ⟨by norm_num, not_le.mp hlt⟩]
  let err : ℝ → ℝ := fun s ↦ (4 / 5 : ℝ) * v s * x s * phiUncoupled 25 (v s)
  have hphi_Icc : ∀ s ≥ (0 : ℝ), phiUncoupled 25 (v s) ∈ Icc (0 : ℝ) 1 := fun s hs ↦ by
    have hvs := (hinv s hs).1; rw [phiUncoupled_apply]
    have hsq : (25 - 23 - 5 * v s) ^ 2 ≤ 9 := by nlinarith [hvs.1, hvs.2]
    exact ⟨mul_nonneg (sub_nonneg.mpr hvs.2) (by linarith), by nlinarith [hvs.1, hvs.2]⟩
  have herr_tend : Tendsto err atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (4 / 5 : ℝ))).mul hx_tend)
      ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ by
        have hvs := (hinv s hs).1; have hxs := (hinv s hs).2
        have hvp : 0 ≤ v s * phiUncoupled 25 (v s) := mul_nonneg hvs.1 (hphi_Icc s hs).1
        dsimp [err]; nlinarith [hxs.1])
      ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ by
        have hvs := (hinv s hs).1; have hxs := (hinv s hs).2; have hphi := hphi_Icc s hs
        have hvp : v s * phiUncoupled 25 (v s) ≤ 1 := by nlinarith [hvs.1, hvs.2, hphi.1, hphi.2]
        dsimp [err]; nlinarith [hxs.1])
  exact ⟨⟨v_star, hvs_mem.1, tendsto_root_of_coupledVegetation_pert (m := 2 / 5)
    (M := 91 / 100) (r := 2 / 5) (by norm_num) hvs_lo hvs_hi (by norm_num) hvs_eq
    (fun w hw ↦ hleft w ⟨by linarith [hw.1], hw.2⟩)
    (fun w hw ↦ hright w ⟨hw.1, by linarith [hw.2]⟩) hder hv_cont
    (fun s hs ↦ ⟨hv_lb s hs, hv_ub s hs⟩)
    (fun s hs ↦ (hphase2 s hs).1.congr_deriv (by
      dsimp [err]; rw [coupledVegetationRhs_apply, coupledForestFactor_eq_phi]; ring))
    herr_tend⟩, hx_tend⟩

/-! ### 3. Full Mitigation Survival, Hysteresis, Witnesses, and Comparison -/

/-- With full mitigation (`x₀ = 1`) and `T_v ∈ (23 - √(500/6), 23 + √(500/6))`, trajectories stay
at `x = 1` and converge to the unique positive equilibrium `v*(1, T_v) ∈ (0, 1)`. -/
theorem full_mitigation_green_survival {Tv Tc v₀ : ℝ}
    (hTv : Tv ∈ Set.Ioo (23 - Real.sqrt (500 / 6)) (23 + Real.sqrt (500 / 6)))
    (hv₀ : v₀ ∈ Set.Ioc (0 : ℝ) 1) {v x : ℝ → ℝ}
    (h : IsCoupledTrajectory Tv Tc v₀ 1 v x) :
    IsGreenOutcome v x ∧
      (∃ v_star ∈ Set.Ioo (0 : ℝ) 1,
        coupledVegetationRhs Tv v_star 1 = 0 ∧
        Filter.Tendsto v Filter.atTop (nhds v_star)) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), x t = 1 := by
  have hx1 := coupledTrajectory_x_one ⟨hv₀.1.le, hv₀.2⟩ h
  have hphi0 : mitigationThreshold 1 < phiUncoupled Tv 0 := by
    rw [mitigationThreshold_apply, show (1 : ℝ) / (2 + 4 * 1) = 1 / 6 by norm_num,
      phiUncoupled_gt_iff (c := 1 / 6) (by norm_num),
      show (100 * (1 - (1 / 6 : ℝ))) = 500 / 6 by norm_num]
    exact hTv
  obtain ⟨v_star, hvs_mem, hcrhs, hv_tend⟩ :=
    boundary_survival_converge hv₀ (by norm_num) h zero_le_one hx1 hphi0
  exact ⟨isGreenOutcome_iff.mpr ⟨⟨v_star, hvs_mem.1, hv_tend⟩,
    tendsto_nhds_of_eventually_eq ((eventually_ge_atTop (0 : ℝ)).mono hx1)⟩,
    ⟨v_star, hvs_mem, hcrhs, hv_tend⟩, hx1⟩

/-- Concrete contrast at `T_v = 15`: non-mitigator trajectories (`x₀ = 0`) suffer dieback
("Barren"), while full-mitigator trajectories (`x₀ = 1`) survive ("Green"). -/
theorem mitigation_prevents_dieback_at_15 {Tc v₀ : ℝ} (hv₀ : v₀ ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ {v x}, IsCoupledTrajectory 15 Tc v₀ 0 v x → IsBarrenOutcome v x) ∧
    (∀ {v x}, IsCoupledTrajectory 15 Tc v₀ 1 v x → IsGreenOutcome v x) := by
  have hv0_icc : v₀ ∈ Icc (0 : ℝ) 1 := ⟨hv₀.1.le, hv₀.2⟩
  refine ⟨fun {v x} h ↦ isBarrenOutcome_iff.mpr ?_, fun {v x} h ↦ ?_⟩
  · have hsq50 : Real.sqrt 50 < 8 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    obtain ⟨w_max, hw_mem, hw_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ (continuous_phiUncoupled_local 15).continuousOn
    have hM := phiUncoupled_lt_of_lt_low_thresh (Tv := 15) (c := 1 / 2) (by norm_num) (by
      rw [show (100 * (1 - (1 / 2 : ℝ))) = 50 by norm_num]; linarith) w_max hw_mem
    have hx0 := coupledTrajectory_x_zero hv0_icc h
    have hinv := coupledTrajectory_invariant_Icc hv0_icc (by norm_num) h
    have hv_tend := (v_tendsto_zero_of_factor_neg hv0_icc (by norm_num) h
      (c := (2 / 5 : ℝ) * (1 / 2 - phiUncoupled 15 w_max)) (by linarith) fun s hs ↦ by
        have hle : phiUncoupled 15 (v s) ≤ phiUncoupled 15 w_max :=
          hw_max (hinv s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)).1
        rw [coupledForestFactor_eq_phi, hx0 s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)]; linarith).2
    exact ⟨hv_tend, tendsto_nhds_of_eventually_eq ((eventually_ge_atTop (0 : ℝ)).mono hx0)⟩
  · have hsq500 : (8 : ℝ) < Real.sqrt (500 / 6) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    exact (full_mitigation_green_survival ⟨by linarith, by linarith⟩ hv₀ h).1

/-- Hysteresis / bistability at `T_v = 33, x₀ = 1`: starting at `v₀ = 0.5` yields "Green"
survival whereas starting at `v₀ = 0.1` collapses to "Brown". -/
theorem hysteresis_bistable_at_33 (Tc : ℝ) :
    (∀ {v x}, IsCoupledTrajectory 33 Tc (1 / 2) 1 v x → IsGreenOutcome v x) ∧
    (∀ {v x}, IsCoupledTrajectory 33 Tc (1 / 10) 1 v x → IsBrownOutcome v x) := by
  refine ⟨fun {v x} h ↦ isGreenOutcome_iff.mpr ?_, fun {v x} h ↦ isBrownOutcome_iff.mpr ?_⟩
  · have hphi_half : phiUncoupled 33 (1 / 2) = 7 / 32 := by rw [phiUncoupled_apply]; norm_num
    have hpeak : (1 / 6 : ℝ) < sSup (phiUncoupled 33 '' Icc (0 : ℝ) 1) :=
      (by norm_num : (1 / 6 : ℝ) < 7 / 32).trans_le (le_csSup (isCompact_Icc.image_of_continuousOn
        (continuous_phiUncoupled_local 33).continuousOn).bddAbove ⟨1 / 2, by norm_num, hphi_half⟩)
    have hlow : 23 + Real.sqrt (100 * (1 - (1 / 6 : ℝ))) < 33 := by
      have hsq : Real.sqrt (100 * (1 - (1 / 6 : ℝ))) < 10 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      linarith
    obtain ⟨v_low, v_high, _, hlt_lh, hhigh_1, hlow_eq, hhigh_eq, _, hleft, hmid, hright, _,
        hder_high⟩ := phiUncoupled_two_roots_of_saddleNode_window hlow (by norm_num) hpeak
      (by norm_num)
    have hvlow_lt : v_low < 1 / 2 := by
      by_contra hle; rcases (not_lt.mp hle).lt_or_eq with hlt | heq <;>
        [linarith [hleft (1 / 2) ⟨by norm_num, hlt⟩];
         (rw [← heq, hphi_half] at hlow_eq; norm_num at hlow_eq)]
    rcases isCoupledTrajectory_iff.mp h with ⟨hv0, _, hv_cont, _, hphase1, _⟩
    have hv_ge_half : ∀ t ∈ Icc (0 : ℝ) 10, 1 / 2 ≤ v t :=
      ge_of_hasDerivWithinAt_at_barrier_pos_Icc (hv_cont.mono Icc_subset_Ici_self)
        (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc (hphase1 s (Ico_subset_Icc_self hs)).1 hs)
        (by rw [hv0]) fun s _ hvs ↦ by
          rw [hvs, uncoupledRhs_eq, uncoupledReduced_apply, hphi_half]; norm_num
    have hx1 := coupledTrajectory_x_one (by norm_num) h
    have hmt1 : mitigationThreshold 1 = 1 / 6 := by rw [mitigationThreshold_apply]; norm_num
    have hv_tend := boundary_attractor_converge (by norm_num) (by norm_num) h hx1 zero_le_one
      (by linarith : 0 ≤ v_low) (hvlow_lt.trans_le (hv_ge_half 10 ⟨by norm_num, le_rfl⟩))
      hlt_lh hhigh_1 (hmt1.symm ▸ hhigh_eq) (fun w hw ↦ hmt1.symm ▸ hmid w hw)
      (fun w hw ↦ hmt1.symm ▸ hright w hw) hder_high
    exact ⟨⟨v_high, by linarith, hv_tend⟩,
      tendsto_nhds_of_eventually_eq ((eventually_ge_atTop (0 : ℝ)).mono hx1)⟩
  · have h33_le : ∀ w ∈ Icc (0 : ℝ) (1 / 10), phiUncoupled 33 w ≤ 351 / 4000 := fun w hw ↦ by
      have ht := phiUncoupled_le_tangent (Tv := 33) (by norm_num) (v₀ := 1 / 10) (by norm_num)
        ⟨hw.1, by linarith [hw.2]⟩
      rw [show phiUncoupled 33 (1 / 10) = 351 / 4000 by rw [phiUncoupled_apply]; norm_num,
        show deriv (phiUncoupled 33) (1 / 10) = 303 / 400 by
          rw [(hasDerivAt_phiUncoupled 33 (1 / 10)).deriv]; norm_num] at ht
      linarith [hw.2]
    have hx1 := coupledTrajectory_x_one (by norm_num) h
    have hinv := coupledTrajectory_invariant_Icc (v₀ := 1 / 10) (by norm_num) (by norm_num) h
    rcases isCoupledTrajectory_iff.mp h with ⟨hv0, _, hv_cont, _, hphase1, hphase2⟩
    have hv_10 : ∀ t ∈ Icc (0 : ℝ) 10, v t ≤ 1 / 10 :=
      le_of_hasDerivWithinAt_at_barrier_neg_Icc (hv_cont.mono Icc_subset_Ici_self)
        (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc (hphase1 s (Ico_subset_Icc_self hs)).1 hs)
        (by rw [hv0]) fun s _ hvs ↦ by
          have hp := h33_le (1 / 10) ⟨by norm_num, le_rfl⟩
          rw [hvs, uncoupledRhs_eq, uncoupledReduced_apply]; linarith
    have hv_ge10 : ∀ t ∈ Ici (10 : ℝ), v t ≤ 1 / 10 :=
      le_barrier_Ici10 hv_cont (fun s hs ↦ (hphase2 s hs).1)
        (hv_10 10 ⟨by norm_num, le_rfl⟩) fun s hs hvs ↦ by
          have hp := h33_le (1 / 10) ⟨by norm_num, le_rfl⟩
          rw [hvs, coupledVegetationRhs_apply, coupledForestFactor_eq_phi,
            hx1 s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)]; linarith
    have hv_tend := (v_tendsto_zero_of_factor_neg (by norm_num) (by norm_num) h
      (c := 947 / 10000) (by norm_num) fun s hs ↦ by
        have hp := h33_le (v s) ⟨(hinv s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)).1.1, hv_ge10 s hs⟩
        rw [coupledForestFactor_eq_phi, hx1 s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)]; linarith).2
    exact ⟨hv_tend, tendsto_nhds_of_eventually_eq ((eventually_ge_atTop (0 : ℝ)).mono hx1)⟩

/-- Concrete interior initial condition `(v₀, x₀) ∈ (0, 1)^2` with `T_c > 0` yielding a
"Green" asymptotic outcome. -/
theorem exists_interior_green_witness :
    ∃ Tv Tc v₀ x₀ : ℝ, 0 < Tc ∧ v₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ v x : ℝ → ℝ, IsCoupledTrajectory Tv Tc v₀ x₀ v x ∧ IsGreenOutcome v x := by
  obtain ⟨v, x, htraj, hinv, _⟩ :=
    existsUnique_coupledTrajectory 25 (1 / 2) (v₀ := 9 / 10) (x₀ := 99 / 100)
      (by norm_num) (by norm_num)
  refine ⟨25, 1 / 2, 9 / 10, 99 / 100, by norm_num, by norm_num, by norm_num, v, x, htraj,
    isGreenOutcome_iff.mpr ?_⟩
  rcases isCoupledTrajectory_iff.mp htraj with ⟨hv0, _, hv_cont, hx_cont, hphase1, hphase2⟩
  have hx10 : x 10 = 99 / 100 := (hphase1 10 ⟨by norm_num, le_rfl⟩).2
  have hphi_80 : (1 / 6 : ℝ) < phiUncoupled 25 (4 / 5) := by rw [phiUncoupled_apply]; norm_num
  have hphi_799 : (193 / 1000 : ℝ) < phiUncoupled 25 (799 / 1000) := by
    rw [phiUncoupled_apply]; norm_num
  have hphi_91 : phiUncoupled 25 (91 / 100) < 1 / 10 := by rw [phiUncoupled_apply]; norm_num
  have hv10_lb : ∀ t ∈ Icc (0 : ℝ) 10, 4 / 5 ≤ v t :=
    ge_of_hasDerivWithinAt_at_barrier_pos_Icc (hv_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc (hphase1 s (Ico_subset_Icc_self hs)).1 hs)
      (by rw [hv0]; norm_num) fun s _ hvs ↦ by
        rw [hvs, uncoupledRhs_eq, uncoupledReduced_apply]; linarith
  have hv10_ub : ∀ t ∈ Icc (0 : ℝ) 10, v t ≤ 91 / 100 :=
    le_of_hasDerivWithinAt_at_barrier_neg_Icc (hv_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc (hphase1 s (Ico_subset_Icc_self hs)).1 hs)
      (by rw [hv0]; norm_num) fun s _ hvs ↦ by
        rw [hvs, uncoupledRhs_eq, uncoupledReduced_apply]; linarith
  have hv_ub : ∀ t ∈ Ici (10 : ℝ), v t ≤ 91 / 100 :=
    le_barrier_Ici10 hv_cont (fun s hs ↦ (hphase2 s hs).1)
      (hv10_ub 10 ⟨by norm_num, le_rfl⟩) fun s hs hvs ↦ by
        have hxs := (hinv s ((by norm_num : (0 : ℝ) ≤ 10).trans hs)).2
        rw [hvs, coupledVegetationRhs_apply, coupledForestFactor_eq_phi]; nlinarith [hxs.1, hxs.2]
  have hv_box_prev : ∀ s ≥ (10 : ℝ), (∀ r ∈ Ico (10 : ℝ) s, 799 / 1000 ≤ v r) →
      v (s - 10) ∈ Icc (799 / 1000 : ℝ) (91 / 100) := fun s hs hr ↦ by
    rcases le_or_gt (s - 10) 10 with hle | hgt
    · exact ⟨by linarith [hv10_lb (s - 10) ⟨sub_nonneg.mpr hs, hle⟩],
        hv10_ub (s - 10) ⟨sub_nonneg.mpr hs, hle⟩⟩
    · exact ⟨hr (s - 10) ⟨hgt.le, by linarith⟩, hv_ub (s - 10) hgt.le⟩
  have hexp4 : Real.exp 4 < 55 := by
    have hp := pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < (272 / 100 : ℝ))
      (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
  have hcost_gt : ∀ w d : ℝ, w ∈ Icc (799 / 1000 : ℝ) (91 / 100) →
      d ∈ Icc (799 / 1000 : ℝ) (91 / 100) → (5 / 56 : ℝ) <
        5 / (1 + Real.exp (-3 * (-(15 / 2 : ℝ) * w + (15 / 2 : ℝ) * d - 1 / 2))) :=
    fun w d hw hd ↦ (lt_div_iff₀ (by positivity)).mpr (by
      linarith [Real.exp_lt_exp.mpr (by linarith [hw.2, hd.1] :
        -3 * (-(15 / 2 : ℝ) * w + (15 / 2 : ℝ) * d - 1 / 2) < 4)])
  have hinv_box : ∀ t ∈ Ici (10 : ℝ), 799 / 1000 ≤ v t ∧ 985 / 1000 ≤ x t := by
    intro t ht; by_contra hnot
    have hlt : v t < 799 / 1000 ∨ x t < 985 / 1000 := by
      rw [not_and_or, not_le, not_le] at hnot; exact hnot
    let S : Set ℝ :=
      (Icc 10 t ∩ v ⁻¹' Iic (799 / 1000)) ∪ (Icc 10 t ∩ x ⁻¹' Iic (985 / 1000))
    have hsub10t : Icc (10 : ℝ) t ⊆ Ici 0 := fun _ hr ↦ (by norm_num : (0 : ℝ) ≤ 10).trans hr.1
    have hS_closed : IsClosed S :=
      ((hv_cont.mono hsub10t).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
        ((hx_cont.mono hsub10t).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    let tstar : ℝ := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem
      ⟨t, hlt.elim (fun h1 ↦ Or.inl ⟨⟨ht, le_rfl⟩, h1.le⟩) (fun h2 ↦ Or.inr ⟨⟨ht, le_rfl⟩, h2.le⟩)⟩
      ⟨10, fun _ hs ↦ by rcases hs with hs | hs <;> exact hs.1.1⟩
    have htstar_ge10 : 10 ≤ tstar := by
      rcases htstar_mem with h1 | h2 <;> [exact h1.1.1; exact h2.1.1]
    have htstar_10 : 10 < tstar := lt_of_le_of_ne htstar_ge10 fun heq ↦ by
      have hv10_gt : (799 / 1000 : ℝ) < v 10 := by linarith [hv10_lb 10 ⟨by norm_num, le_rfl⟩]
      have hx10_gt : (985 / 1000 : ℝ) < x 10 := by rw [hx10]; norm_num
      rw [← heq] at htstar_mem
      rcases htstar_mem with h1 | h2
      · exact absurd h1.2 (not_le_of_gt hv10_gt)
      · exact absurd h2.2 (not_le_of_gt hx10_gt)
    have hbefore : ∀ s ∈ Ico 10 tstar, 799 / 1000 < v s ∧ 985 / 1000 < x s := fun s hs ↦ by
      have hs_t : s ≤ t := hs.2.le.trans
        (by rcases htstar_mem with h1 | h2 <;> [exact h1.1.2; exact h2.1.2])
      have hs_not : s ∉ S := fun hsS ↦ (not_le_of_gt hs.2)
        (csInf_le ⟨10, fun _ hr ↦ by rcases hr with hr | hr <;> exact hr.1.1⟩ hsS)
      exact ⟨not_le.mp fun hle ↦ hs_not (Or.inl ⟨⟨hs.1, hs_t⟩, hle⟩),
        not_le.mp fun hle ↦ hs_not (Or.inr ⟨⟨hs.1, hs_t⟩, hle⟩)⟩
    have hv_ge : 799 / 1000 ≤ v tstar :=
      left_limit_ge_of_Ioo htstar_10 hv_cont fun s hs ↦ (hbefore s ⟨hs.1.le, hs.2⟩).1.le
    have hx_ge : 985 / 1000 ≤ x tstar :=
      left_limit_ge_of_Ioo htstar_10 hx_cont fun s hs ↦ (hbefore s ⟨hs.1.le, hs.2⟩).2.le
    rcases htstar_mem with h1 | h2
    · have hveq : v tstar = 799 / 1000 := le_antisymm h1.2 hv_ge
      have hnp := left_limit_deriv_nonpos htstar_10 (hphase2 tstar htstar_ge10).1
        (fun s hs ↦ (hbefore s ⟨hs.1.le, hs.2⟩).1) hveq
      rw [hveq, coupledVegetationRhs_apply, coupledForestFactor_eq_phi] at hnp; nlinarith [hx_ge]
    · have hxeq : x tstar = 985 / 1000 := le_antisymm h2.2 hx_ge
      have hnp := left_limit_deriv_nonpos htstar_10 (hphase2 tstar htstar_ge10).2
        (fun s hs ↦ (hbefore s ⟨hs.1.le, hs.2⟩).2) hxeq
      have hvd := hv_box_prev tstar htstar_ge10 fun s hs ↦ (hbefore s hs).1.le
      have hc := hcost_gt (v tstar) (v (tstar - 10)) ⟨hv_ge, hv_ub tstar htstar_ge10⟩ hvd
      rw [hxeq, coupledMitigationRhs_apply] at hnp; nlinarith
  have hx_tend : Tendsto x atTop (nhds 1) :=
    tendsto_x_one_of_growthFactor_pos (by norm_num) (by norm_num) htraj le_rfl (δ := 1 / 20)
      (by norm_num) (by rw [hx10]; norm_num) fun s hs ↦ by
        have hc := hcost_gt (v s) (v (s - 10)) ⟨(hinv_box s hs).1, hv_ub s hs⟩
          (hv_box_prev s hs fun r hr ↦ (hinv_box r hr.1).1)
        rw [mitigationGrowthFactor_apply]; linarith [(hinv_box s hs).2]
  obtain ⟨v_star, hvs_mem, hvs_eq, hleft, hright, hder⟩ :=
    phiUncoupled_sign_of_gt (Tv := 25) (c := 1 / 6) (by norm_num)
      (by rw [phiUncoupled_at_zero]; norm_num)
  have hvs_lo : 799 / 1000 ≤ v_star := by
    by_contra hlt; linarith [hright (799 / 1000) ⟨not_le.mp hlt, by norm_num⟩]
  have hvs_hi : v_star ≤ 91 / 100 := by
    by_contra hlt; linarith [hleft (91 / 100) ⟨by norm_num, not_le.mp hlt⟩]
  let err : ℝ → ℝ := fun s ↦ -(4 / 5 : ℝ) * v s * (1 - x s) * phiUncoupled 25 (v s)
  have hphi_Icc : ∀ s ≥ (0 : ℝ), phiUncoupled 25 (v s) ∈ Icc (0 : ℝ) 1 := fun s hs ↦ by
    have hvs := (hinv s hs).1; rw [phiUncoupled_apply]
    have hsq : (25 - 23 - 5 * v s) ^ 2 ≤ 9 := by nlinarith [hvs.1, hvs.2]
    exact ⟨mul_nonneg (sub_nonneg.mpr hvs.2) (by linarith), by nlinarith [hvs.1, hvs.2]⟩
  have herr_tend : Tendsto err atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
        simpa using (tendsto_const_nhds (x := -(4 / 5 : ℝ))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hx_tend))
      tendsto_const_nhds
      ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ by
        have hvs := (hinv s hs).1; have hxs := (hinv s hs).2; have hphi := hphi_Icc s hs
        have hvp : v s * phiUncoupled 25 (v s) ≤ 1 := by nlinarith [hvs.1, hvs.2, hphi.1, hphi.2]
        dsimp [err]; nlinarith [hxs.2])
      ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ by
        have hvs := (hinv s hs).1; have hxs := (hinv s hs).2
        have hvp : 0 ≤ v s * phiUncoupled 25 (v s) := mul_nonneg hvs.1 (hphi_Icc s hs).1
        dsimp [err]; nlinarith [hxs.2])
  exact ⟨⟨v_star, hvs_mem.1, tendsto_root_of_coupledVegetation_pert (m := 799 / 1000)
    (M := 91 / 100) (r := 6 / 5) (by norm_num) hvs_lo hvs_hi (by norm_num) hvs_eq
    (fun w hw ↦ hleft w ⟨by linarith [hw.1], hw.2⟩)
    (fun w hw ↦ hright w ⟨hw.1, by linarith [hw.2]⟩) hder hv_cont
    (fun s hs ↦ ⟨(hinv_box s hs).1, hv_ub s hs⟩)
    (fun s hs ↦ (hphase2 s hs).1.congr_deriv (by
      dsimp [err]; rw [coupledVegetationRhs_apply, coupledForestFactor_eq_phi]; ring))
    herr_tend⟩, hx_tend⟩

/-- Monotonicity with respect to initial mitigation: for `T_v ∈ [18, 33]` and `v₀ ∈ [0, 1]`,
full mitigation (`x₀ = 1`) produces pointwise at least as much vegetation coverage as zero
mitigation (`x₀ = 0`). -/
theorem coupledTrajectory_v_mono_x {Tv Tc v₀ : ℝ}
    (hTv : Tv ∈ Set.Icc (18 : ℝ) 33) (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1)
    {v_low x_low v_high x_high : ℝ → ℝ}
    (h_low : IsCoupledTrajectory Tv Tc v₀ 0 v_low x_low)
    (h_high : IsCoupledTrajectory Tv Tc v₀ 1 v_high x_high) :
    ∀ t ∈ Set.Ici (0 : ℝ), v_low t ≤ v_high t := by
  have hinv_l := coupledTrajectory_invariant_Icc hv₀ (by norm_num) h_low
  have hinv_h := coupledTrajectory_invariant_Icc hv₀ (by norm_num) h_high
  have hxl := coupledTrajectory_x_zero hv₀ h_low
  have hxh := coupledTrajectory_x_one hv₀ h_high
  rcases isCoupledTrajectory_iff.mp h_low with ⟨hvl0, _, hvl_c, _, hpl1, hpl2⟩
  rcases isCoupledTrajectory_iff.mp h_high with ⟨hvh0, _, hvh_c, _, hph1, hph2⟩
  have heq10 : EqOn v_low v_high (Icc 0 10) := eqOn_uncoupled_phase1 hvl0 hvh0
    (hvl_c.mono Icc_subset_Ici_self) (hvh_c.mono Icc_subset_Ici_self)
    (fun t ht ↦ (hinv_l t ht.1).1) (fun t ht ↦ (hinv_h t ht.1).1)
    (fun t ht ↦ (hpl1 t ht).1) (fun t ht ↦ (hph1 t ht).1)
  have hphi_nn : ∀ w ∈ Icc (0 : ℝ) 1, 0 ≤ phiUncoupled Tv w := fun w hw ↦ by
    rw [phiUncoupled_apply]
    have hsq : (Tv - 23 - 5 * w) ^ 2 ≤ 100 := by nlinarith [hTv.1, hTv.2, hw.1, hw.2]
    exact mul_nonneg (sub_nonneg.mpr hw.2) (by linarith)
  obtain ⟨K, _, hLip⟩ := coupledField_lipschitz_Icc Tv Tc
  let y : ℝ → ℝ := fun τ ↦ (v_low (10 + τ) - v_high (10 + τ)) * Real.exp (-K * τ)
  have hy_cont : ContinuousOn y (Ici 0) :=
    (((hvl_c.comp (by fun_prop : Continuous fun τ : ℝ ↦ 10 + τ).continuousOn
        fun _ hτ ↦ add_nonneg (by norm_num) hτ).sub
      (hvh_c.comp (by fun_prop : Continuous fun τ : ℝ ↦ 10 + τ).continuousOn
        fun _ hτ ↦ add_nonneg (by norm_num) hτ)).mul (Continuous.continuousOn (by fun_prop)))
  let y' : ℝ → ℝ := fun τ ↦
    ((coupledVegetationRhs Tv (v_low (10 + τ)) 0 -
      coupledVegetationRhs Tv (v_high (10 + τ)) 1) -
      K * (v_low (10 + τ) - v_high (10 + τ))) * Real.exp (-K * τ)
  have hyd : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' τ) (Ici τ) τ := fun τ hτ ↦ by
    have h10 : 10 ≤ 10 + τ := by linarith [mem_Ici.mp hτ]
    have h0 : 0 ≤ 10 + τ := by linarith [mem_Ici.mp hτ]
    have hdl := hasDerivWithinAt_shift_Ici ((hpl2 (10 + τ) h10).1.mono (Ici_subset_Ici.mpr h10))
    have hdh := hasDerivWithinAt_shift_Ici ((hph2 (10 + τ) h10).1.mono (Ici_subset_Ici.mpr h10))
    rw [hxl (10 + τ) h0] at hdl; rw [hxh (10 + τ) h0] at hdh
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (-K * r)) (-K * Real.exp (-K * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-K)).exp
    convert (hdl.sub hdh).mul he.hasDerivWithinAt using 1; dsimp [y, y']; ring
  have hy0 : y 0 ≤ 0 := by dsimp [y]; rw [add_zero, heq10 ⟨by norm_num, le_rfl⟩]; simp
  have hdec : ∀ τ ∈ Ici (0 : ℝ), 0 < y τ → y' τ ≤ 0 := fun τ hτ hgt ↦ by
    have hexp_pos : 0 < Real.exp (-K * τ) := Real.exp_pos _
    have hv_gt : v_high (10 + τ) < v_low (10 + τ) := by dsimp [y] at hgt; nlinarith
    have h0 : 0 ≤ 10 + τ := by linarith [mem_Ici.mp hτ]
    have hwl := (hinv_l (10 + τ) h0).1; have hwh := (hinv_h (10 + τ) h0).1
    have hmono : coupledVegetationRhs Tv (v_low (10 + τ)) 0 ≤
        coupledVegetationRhs Tv (v_low (10 + τ)) 1 := by
      rw [coupledVegetationRhs_apply, coupledVegetationRhs_apply, coupledForestFactor_eq_phi,
        coupledForestFactor_eq_phi]
      nlinarith [hwl.1, hphi_nn (v_low (10 + τ)) hwl]
    have hlip := (hLip (x₁ := 1) (x₂ := 1) (d := 0) hwl hwh (by norm_num) (by norm_num)
      (by norm_num)).1
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_of_pos (sub_pos.mpr hv_gt)] at hlip
    have hdiff : coupledVegetationRhs Tv (v_low (10 + τ)) 1 -
        coupledVegetationRhs Tv (v_high (10 + τ)) 1 ≤ K * (v_low (10 + τ) - v_high (10 + τ)) :=
      (le_abs_self _).trans hlip
    dsimp [y']; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hexp_pos.le
  intro t ht; rcases le_or_gt t 10 with ht10 | h10t
  · exact (heq10 ⟨ht, ht10⟩).le
  · have hy_le := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hy_cont hyd hy0 hdec (t - 10)
      (sub_nonneg.mpr h10t.le)
    dsimp [y] at hy_le; rw [add_sub_cancel] at hy_le
    nlinarith [Real.exp_pos (-K * (t - 10))]

end Papers.arxiv_2309_08026

end
