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

public import Papers.arxiv_2309_08026.CoupledEquilibria

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled Social-Climate Phase Portraits and Stability Regimes

Formalizes the complete equilibrium count and linear stability phase-portrait classification
across ambient-temperature and critical-temperature regimes (Figures 4 and 6) of Shu and Fu
(2023), `arXiv:2309.08026v1`, under standard Lean axioms.

## Main declarations

- Disappearance regimes: `equilibria_disappearance_low`, `equilibria_le_13`,
  `equilibria_disappearance_high`, `equilibria_ge_34`.
- Monotone nullcline regime (`T_v ∈ (23 - √50, 23 + √50)`): `nullcline_sign_of_mid_Tv`,
  `existsUnique_nullcline_of_mid_Tv`, `nullcline_strictMono_of_mid_Tv`,
  `equilibria_mid_Tv_six`, `equilibria_Icc_18_30`.
- Low-partial regimes: `equilibria_low_partial`, `equilibria_Tv_15_default`,
  `equilibria_low_partial_four`.
- Backward-bifurcation and parabola regimes: `equilibria_Tv_31_default`,
  `equilibria_parabola_seven`, `equilibria_Tv_33_default`, `equilibria_parabola_five_right`,
  `equilibria_Tv_33_Tc_one_fifth`, `equilibria_parabola_six`,
  `equilibria_Tv_32_Tc_one_half`.
-/

public section

namespace Papers.arxiv_2309_08026

open Real Set

/-- Low-temperature disappearance regime (`Tv ≤ 23 - √(500 / 6)`): exact 3 boundary equilibria
`(0, 0)`, `(0, x*)`, `(0, 1)`, where `(0, 0)` is linearly stable, `(0, x*)` is linearly unstable,
and `(0, 1)` has `vegEig ≤ 0` (`IsLinearlyStableCoupledEq` whenever `Tv < 23 - √(500 / 6)`). -/
theorem equilibria_disappearance_low {Tv Tc : ℝ} (hTv : Tv ≤ 23 - Real.sqrt (500 / 6))
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) :
    (∀ v x : ℝ, IsCoupledEquilibrium Tv Tc v x ↔
      v = 0 ∧ (x = 0 ∨ x = steadyMitigatorEq Tc ∨ x = 1)) ∧
    {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 3 ∧
    IsLinearlyStableCoupledEq Tv Tc 0 0 ∧
    IsLinearlyUnstableCoupledEq Tv Tc 0 (steadyMitigatorEq Tc) ∧
    (vegEig Tv 0 1 ≤ 0 ∧ mitEig Tc 1 < 0) ∧
    (Tv < 23 - Real.sqrt (500 / 6) → IsLinearlyStableCoupledEq Tv Tc 0 1) := by
  have h500 : (100 * (1 - (1 / 6 : ℝ))) = 500 / 6 := by norm_num
  have hTv' : Tv ≤ 23 - Real.sqrt (100 * (1 - (1 / 6 : ℝ))) := by rwa [h500]
  have hphi_v := phiUncoupled_lt_of_le_low_thresh (by norm_num) hTv'
  obtain ⟨hiff, hnc⟩ := three_eq_iff_of_phi_lt_sixth hTc fun v hv ↦ hphi_v v ⟨hv.1, hv.2.le⟩
  have hphi0 := phiUncoupled_le_zero_thresh (Tv := Tv) (c := 1 / 6) (by norm_num) hTv'
  refine ⟨hiff, hnc, stable_zero_zero (by linarith) hTc, unstable_zero_steady (Tv := Tv) hTc, ?_,
    fun hlt ↦ stable_zero_one (phiUncoupled_lt_zero_thresh (by norm_num) (by rwa [h500])) hTc⟩
  refine ⟨?_, by rw [mitEig_one]; linarith [steadyMitigatorEq_lt_one Tc]⟩
  rw [vegEig_zero, coupledForestFactor_eq (by norm_num : -(1 / 2 : ℝ) < 1),
    mitigationThreshold_apply]
  nlinarith

/-- Concrete low-temperature corollary for `Tv ≤ 13`: exact 3 equilibria `(0, 0)`, `(0, x*)`,
`(0, 1)`, with `(0, 0)` and `(0, 1)` linearly stable and `(0, x*)` linearly unstable. -/
theorem equilibria_le_13 {Tv Tc : ℝ} (hTv : Tv ≤ 13)
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) :
    (∀ v x : ℝ, IsCoupledEquilibrium Tv Tc v x ↔
      v = 0 ∧ (x = 0 ∨ x = steadyMitigatorEq Tc ∨ x = 1)) ∧
    {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 3 ∧
    IsLinearlyStableCoupledEq Tv Tc 0 0 ∧
    IsLinearlyUnstableCoupledEq Tv Tc 0 (steadyMitigatorEq Tc) ∧
    IsLinearlyStableCoupledEq Tv Tc 0 1 := by
  have hsqrt : Real.sqrt (500 / 6) < 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlt : Tv < 23 - Real.sqrt (500 / 6) := by linarith
  obtain ⟨hiff, hnc, hs0, hu, _, hs1⟩ := equilibria_disappearance_low hlt.le hTc
  exact ⟨hiff, hnc, hs0, hu, hs1 hlt⟩

/-- High-temperature disappearance regime (`sSup (phiUncoupled Tv '' [0, 1]) < 1 / 6`): exact 3
equilibria `(0, 0)`, `(0, x*)`, `(0, 1)`, with `(0, 0)` and `(0, 1)` linearly stable and `(0, x*)`
linearly unstable. -/
theorem equilibria_disappearance_high {Tv Tc : ℝ}
    (hTv : sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1) < 1 / 6)
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) :
    (∀ v x : ℝ, IsCoupledEquilibrium Tv Tc v x ↔
      v = 0 ∧ (x = 0 ∨ x = steadyMitigatorEq Tc ∨ x = 1)) ∧
    {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 3 ∧
    IsLinearlyStableCoupledEq Tv Tc 0 0 ∧
    IsLinearlyUnstableCoupledEq Tv Tc 0 (steadyMitigatorEq Tc) ∧
    IsLinearlyStableCoupledEq Tv Tc 0 1 := by
  have hphi_all := phiUncoupled_lt_of_peak_lt hTv
  obtain ⟨hiff, hnc⟩ := three_eq_iff_of_phi_lt_sixth hTc fun v hv ↦ hphi_all v ⟨hv.1.le, hv.2.le⟩
  exact ⟨hiff, hnc, stable_zero_zero (by linarith [hphi_all 0 ⟨le_rfl, zero_le_one⟩]) hTc,
    unstable_zero_steady (Tv := Tv) hTc,
    stable_zero_one (hphi_all 0 ⟨le_rfl, zero_le_one⟩) hTc⟩

/-- Concrete high-temperature corollary for `34 ≤ Tv`: exact 3 equilibria `(0, 0)`, `(0, x*)`,
`(0, 1)`, with `(0, 0)` and `(0, 1)` linearly stable and `(0, x*)` linearly unstable. -/
theorem equilibria_ge_34 {Tv Tc : ℝ} (hTv : 34 ≤ Tv)
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) :
    (∀ v x : ℝ, IsCoupledEquilibrium Tv Tc v x ↔
      v = 0 ∧ (x = 0 ∨ x = steadyMitigatorEq Tc ∨ x = 1)) ∧
    {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 3 ∧
    IsLinearlyStableCoupledEq Tv Tc 0 0 ∧
    IsLinearlyUnstableCoupledEq Tv Tc 0 (steadyMitigatorEq Tc) ∧
    IsLinearlyStableCoupledEq Tv Tc 0 1 := by
  have hpeak : sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1) < 1 / 6 := by
    rcases lt_or_ge Tv 38 with hlt | hge
    · have hanti := phiUncoupled_sSup_strictAntiOn (by norm_num : (337 / 10 : ℝ) ∈ Icc 28 38)
        ⟨by linarith, hlt.le⟩ (by linarith)
      linarith [phiUncoupled_peak_lt_sixth_337]
    · have hle : sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1) ≤ 0 :=
        csSup_le ⟨phiUncoupled Tv 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
          fun _ ⟨v, hv, hy⟩ ↦ hy ▸ phiUncoupled_nonpos_of_ge_38 hge v hv
      linarith
  exact equilibria_disappearance_high hpeak hTc

/-- Unique positive nullcline `v*(x, T_v) ∈ (0, 1)` with sign below (`h > 0`), sign above
(`h < 0`), and negative `phiUncoupled` derivative for `T_v ∈ (23 - √50, 23 + √50)` and
`x ∈ [0, 1]`. -/
theorem nullcline_sign_of_mid_Tv {Tv x : ℝ}
    (hTv : Tv ∈ Ioo (23 - Real.sqrt 50) (23 + Real.sqrt 50)) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ v_star ∈ Ioo (0 : ℝ) 1,
      coupledForestFactor Tv v_star x = 0 ∧
      (∀ v ∈ Icc (0 : ℝ) 1, coupledForestFactor Tv v x = 0 ↔ v = v_star) ∧
      (∀ v ∈ Ico (0 : ℝ) v_star, 0 < coupledForestFactor Tv v x) ∧
      (∀ v ∈ Ioc v_star 1, coupledForestFactor Tv v x < 0) ∧
      deriv (phiUncoupled Tv) v_star < 0 := by
  have hmt := mitigationThreshold_mem_Icc hx
  have hphi0 : (1 / 2 : ℝ) < phiUncoupled Tv 0 := by
    rw [phiUncoupled_gt_iff (by norm_num), show (100 * (1 - (1 / 2 : ℝ))) = 50 by norm_num]
    exact hTv
  obtain ⟨v_star, hv_Ioo, hv_eq, hleft, hright, hder⟩ :=
    phiUncoupled_sign_of_gt (c := mitigationThreshold x) (by linarith [hmt.1]) (by linarith [hmt.2])
  have hx_gt : -(1 / 2 : ℝ) < x := by linarith [hx.1]
  refine ⟨v_star, hv_Ioo, (coupledForestFactor_eq_zero_iff hx_gt).mpr hv_eq, ?_, ?_, ?_, hder⟩
  · intro v hv
    rw [coupledForestFactor_eq_zero_iff hx_gt]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hv_eq⟩
    rcases lt_trichotomy v v_star with hlt | rfl | hgt
    · exfalso; linarith [hleft v ⟨hv.1, hlt⟩]
    · rfl
    · exfalso; linarith [hright v ⟨hgt, hv.2⟩]
  · intro v hv; rw [coupledForestFactor_eq hx_gt]; nlinarith [hleft v hv, hx.1]
  · intro v hv; rw [coupledForestFactor_eq hx_gt]; nlinarith [hright v hv, hx.1]

/-- Unique positive nullcline branch `v*(x, T_v) ∈ (0, 1)` on `[0, 1]` when
`T_v ∈ (23 - √50, 23 + √50)`. -/
theorem existsUnique_nullcline_of_mid_Tv {Tv x : ℝ}
    (hTv : Tv ∈ Ioo (23 - Real.sqrt 50) (23 + Real.sqrt 50)) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃! v ∈ Ioo (0 : ℝ) 1, coupledForestFactor Tv v x = 0 := by
  obtain ⟨v_star, hv_Ioo, hfac, huniq, _⟩ := nullcline_sign_of_mid_Tv hTv hx
  exact ⟨v_star, ⟨hv_Ioo, hfac⟩, fun w ⟨hw_Ioo, hw_fac⟩ ↦
    (huniq w ⟨hw_Ioo.1.le, hw_Ioo.2.le⟩).mp hw_fac⟩

/-- Strict monotonicity of the positive nullcline branch `x ↦ v*(x, T_v)` on `[0, 1]` for
`T_v ∈ (23 - √50, 23 + √50)`. -/
theorem nullcline_strictMono_of_mid_Tv {Tv x₁ x₂ v₁ v₂ : ℝ}
    (hTv : Tv ∈ Ioo (23 - Real.sqrt 50) (23 + Real.sqrt 50))
    (hx₁ : x₁ ∈ Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Icc (0 : ℝ) 1) (hx : x₁ < x₂)
    (hv₁ : v₁ ∈ Ioo (0 : ℝ) 1) (hv₂ : v₂ ∈ Ioo (0 : ℝ) 1)
    (hfac₁ : coupledForestFactor Tv v₁ x₁ = 0) (hfac₂ : coupledForestFactor Tv v₂ x₂ = 0) :
    v₁ < v₂ := by
  have hphi₁ := (coupledForestFactor_eq_zero_iff (by linarith [hx₁.1])).mp hfac₁
  have hmt_lt := mitigationThreshold_strictAntiOn
    (show -(1 / 4 : ℝ) ≤ x₁ by linarith [hx₁.1])
    (show -(1 / 4 : ℝ) ≤ x₂ by linarith [hx₂.1]) hx
  obtain ⟨v_star, _, hfac_s, huniq, _, hright, _⟩ := nullcline_sign_of_mid_Tv hTv hx₂
  have hphi_s := (coupledForestFactor_eq_zero_iff (by linarith [hx₂.1])).mp hfac_s
  have hv₂_eq : v₂ = v_star := (huniq v₂ ⟨hv₂.1.le, hv₂.2.le⟩).mp hfac₂
  subst hv₂_eq
  by_contra hle
  rcases (not_lt.mp hle).lt_or_eq with hgt | rfl
  · have hneg := hright v₁ ⟨hgt, hv₁.2.le⟩
    rw [coupledForestFactor_eq (by linarith [hx₂.1])] at hneg; nlinarith [hx₂.1]
  · linarith

/-- Monotone nullcline regime (`T_v ∈ (23 - √50, 23 + √50)`, covering `[18, 30]`): exact 6
distinct equilibria, where ONLY `(v*(0), 0)` and `(v*(1), 1)` are linearly stable and the other 4
are linearly unstable. -/
theorem equilibria_mid_Tv_six {Tv Tc : ℝ}
    (hTv : Tv ∈ Ioo (23 - Real.sqrt 50) (23 + Real.sqrt 50))
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) :
    ∃ v0 vx v1 : ℝ, 0 < v0 ∧ v0 < vx ∧ vx < v1 ∧ v1 < 1 ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2} =
        {(0, 0), (0, steadyMitigatorEq Tc), (0, 1),
          (v0, 0), (vx, steadyMitigatorEq Tc), (v1, 1)} ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 6 ∧
      (∀ v x : ℝ, IsLinearlyStableCoupledEq Tv Tc v x ↔
        (v = v0 ∧ x = 0) ∨ (v = v1 ∧ x = 1)) ∧
      IsLinearlyUnstableCoupledEq Tv Tc 0 0 ∧
      IsLinearlyUnstableCoupledEq Tv Tc 0 (steadyMitigatorEq Tc) ∧
      IsLinearlyUnstableCoupledEq Tv Tc 0 1 ∧
      IsLinearlyUnstableCoupledEq Tv Tc vx (steadyMitigatorEq Tc) := by
  have hx_mem : steadyMitigatorEq Tc ∈ Icc (0 : ℝ) 1 := ⟨hTc.1.le, hTc.2.le⟩
  obtain ⟨v0, hv0_Ioo, hfac0, huniq0, _, _, hder0⟩ :=
    nullcline_sign_of_mid_Tv hTv ⟨le_rfl, zero_le_one⟩
  obtain ⟨vx, hvx_Ioo, hfacx, hunix, _, _, _⟩ := nullcline_sign_of_mid_Tv hTv hx_mem
  obtain ⟨v1, hv1_Ioo, hfac1, huniq1, _, _, hder1⟩ :=
    nullcline_sign_of_mid_Tv hTv ⟨zero_le_one, le_rfl⟩
  have h0x := nullcline_strictMono_of_mid_Tv hTv ⟨le_rfl, zero_le_one⟩ hx_mem hTc.1
    hv0_Ioo hvx_Ioo hfac0 hfacx
  have hx1 := nullcline_strictMono_of_mid_Tv hTv hx_mem ⟨zero_le_one, le_rfl⟩ hTc.2
    hvx_Ioo hv1_Ioo hfacx hfac1
  have hm0 : mitigationThreshold (0 : ℝ) = 1 / 2 := by rw [mitigationThreshold_apply]; norm_num
  have hm1 : mitigationThreshold (1 : ℝ) = 1 / 6 := by rw [mitigationThreshold_apply]; norm_num
  have hphi0_mt : phiUncoupled Tv v0 = 1 / 2 :=
    hm0 ▸ (coupledForestFactor_eq_zero_iff (by norm_num)).mp hfac0
  have hphix_mt : phiUncoupled Tv vx = mitigationThreshold (steadyMitigatorEq Tc) :=
    (coupledForestFactor_eq_zero_iff (by linarith [hTc.1])).mp hfacx
  have hphi1_mt : phiUncoupled Tv v1 = 1 / 6 :=
    hm1 ▸ (coupledForestFactor_eq_zero_iff (by norm_num)).mp hfac1
  have hset_iff := eq_set_eq_of_roots (Tv := Tv) hTc
    (P0 := (· = v0)) (Px := (· = vx)) (P1 := (· = v1))
    (fun v hv ↦ by
      rw [← hm0, ← coupledForestFactor_eq_zero_iff (by norm_num)]
      exact huniq0 v ⟨hv.1.le, hv.2.le⟩)
    (fun v hv ↦ by
      rw [← coupledForestFactor_eq_zero_iff (by linarith [hTc.1])]
      exact hunix v ⟨hv.1.le, hv.2.le⟩)
    (fun v hv ↦ by
      rw [← hm1, ← coupledForestFactor_eq_zero_iff (by norm_num)]
      exact huniq1 v ⟨hv.1.le, hv.2.le⟩)
    (fun _ h ↦ h ▸ hv0_Ioo) (fun _ h ↦ h ▸ hvx_Ioo) (fun _ h ↦ h ▸ hv1_Ioo)
  have hset : {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2} =
      {(0, 0), (0, steadyMitigatorEq Tc), (0, 1),
        (v0, 0), (vx, steadyMitigatorEq Tc), (v1, 1)} := by
    ext ⟨v, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      hset_iff]
    tauto
  have hnc : {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 6 := by
    rw [hset]; exact set_six_ncard hTc.1 hTc.2 hv0_Ioo.1 h0x hx1
  have hphi_gt0 : (1 / 2 : ℝ) < phiUncoupled Tv 0 := by
    rw [phiUncoupled_gt_iff (by norm_num), show (100 * (1 - (1 / 2 : ℝ))) = 50 by norm_num]
    exact hTv
  have hu00 := unstable_zero_zero hphi_gt0 hTc
  have hu0x := unstable_zero_steady (Tv := Tv) hTc
  have hu01 := unstable_zero_one (Tv := Tv) (by linarith) hTc
  have huxx := unstable_pos_steady hvx_Ioo hphix_mt hTc
  have hsv0 := stable_pos_zero hv0_Ioo hphi0_mt hder0 hTc
  have hsv1 := stable_pos_one hv1_Ioo hphi1_mt hder1 hTc
  refine ⟨v0, vx, v1, hv0_Ioo.1, h0x, hx1, hv1_Ioo.2, hset, hnc, fun v x ↦ ?_,
    hu00, hu0x, hu01, huxx⟩
  refine ⟨fun hst ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hsv0; exact hsv1]⟩
  have hmem := (Set.ext_iff.mp hset (v, x)).mp (isLinearlyStableCoupledEq_iff.mp hst).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ |
    exact False.elim (not_stable_of_unstable (by assumption) hst)

/-- Concrete 6-equilibrium corollary covering `T_v ∈ [18, 30]`: exact 6 distinct equilibria,
where ONLY `(v*(0), 0)` and `(v*(1), 1)` are linearly stable and the other 4 are linearly
unstable. -/
theorem equilibria_Icc_18_30 {Tv Tc : ℝ} (hTv : Tv ∈ Icc (18 : ℝ) 30)
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) :
    ∃ v0 vx v1 : ℝ, 0 < v0 ∧ v0 < vx ∧ vx < v1 ∧ v1 < 1 ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2} =
        {(0, 0), (0, steadyMitigatorEq Tc), (0, 1),
          (v0, 0), (vx, steadyMitigatorEq Tc), (v1, 1)} ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 6 ∧
      (∀ v x : ℝ, IsLinearlyStableCoupledEq Tv Tc v x ↔
        (v = v0 ∧ x = 0) ∨ (v = v1 ∧ x = 1)) ∧
      IsLinearlyUnstableCoupledEq Tv Tc 0 0 ∧
      IsLinearlyUnstableCoupledEq Tv Tc 0 (steadyMitigatorEq Tc) ∧
      IsLinearlyUnstableCoupledEq Tv Tc 0 1 ∧
      IsLinearlyUnstableCoupledEq Tv Tc vx (steadyMitigatorEq Tc) := by
  have hsqrt50 : 7 < Real.sqrt 50 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact equilibria_mid_Tv_six ⟨by linarith [hTv.1], by linarith [hTv.2]⟩ hTc

private theorem phiUncoupled_lt_zero_val_of_le_23 {Tv c : ℝ} (hTv : Tv ≤ 23) (hc : 0 < c)
    (hphi0 : phiUncoupled Tv 0 ≤ c) : ∀ v ∈ Ioc (0 : ℝ) 1, phiUncoupled Tv v < c := fun v hv ↦ by
  rcases eq_or_lt_of_le hv.2 with rfl | hv_lt1
  · rwa [phiUncoupled_at_one]
  · rw [phiUncoupled_apply]
    have h1v_pos : 0 < 1 - v := sub_pos.mpr hv_lt1
    rcases le_or_gt 0 (1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2) with hnn | hneg
    · have hsq : (Tv - 23) ^ 2 < (Tv - 23 - 5 * v) ^ 2 := by nlinarith [hv.1]
      rw [phiUncoupled_at_zero] at hphi0; nlinarith [hv.1]
    · exact (mul_neg_of_pos_of_neg h1v_pos hneg).trans hc

/-- Low partial regime (`T_v ∈ (23 - √(500 / 6), 23 - √50]`):
- When `nullclineX T_v 0 < x*`, exact 5 equilibria with `(v*(1), 1)` linearly stable and `(0, 0)`
  linearly stable iff `T_v < 23 - √50` (`vegEig ≤ 0` at `T_v = 23 - √50`).
- When `x* ≤ nullclineX T_v 0`, exact 4 equilibria with ONLY `(0, 0)` and `(v*(1), 1)` stable. -/
theorem equilibria_low_partial {Tv Tc : ℝ}
    (hTv : Tv ∈ Ioc (23 - Real.sqrt (500 / 6)) (23 - Real.sqrt 50))
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) :
    (nullclineX Tv 0 < steadyMitigatorEq Tc →
      ∃ vx v1 : ℝ, 0 < vx ∧ vx < v1 ∧ v1 < 1 ∧
        {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2} =
          {(0, 0), (0, steadyMitigatorEq Tc), (0, 1), (vx, steadyMitigatorEq Tc), (v1, 1)} ∧
        {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 5 ∧
        (vegEig Tv 0 0 ≤ 0 ∧ mitEig Tc 0 < 0) ∧
        (∀ v x : ℝ, IsLinearlyStableCoupledEq Tv Tc v x ↔
          (Tv < 23 - Real.sqrt 50 ∧ v = 0 ∧ x = 0) ∨ (v = v1 ∧ x = 1)) ∧
        IsLinearlyUnstableCoupledEq Tv Tc 0 (steadyMitigatorEq Tc) ∧
        IsLinearlyUnstableCoupledEq Tv Tc 0 1 ∧
        IsLinearlyUnstableCoupledEq Tv Tc vx (steadyMitigatorEq Tc)) ∧
    (steadyMitigatorEq Tc ≤ nullclineX Tv 0 →
      ∃ v1 : ℝ, 0 < v1 ∧ v1 < 1 ∧
        {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2} =
          {(0, 0), (0, steadyMitigatorEq Tc), (0, 1), (v1, 1)} ∧
        {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 4 ∧
        (∀ v x : ℝ, IsLinearlyStableCoupledEq Tv Tc v x ↔
          (v = 0 ∧ x = 0) ∨ (v = v1 ∧ x = 1)) ∧
        IsLinearlyUnstableCoupledEq Tv Tc 0 (steadyMitigatorEq Tc) ∧
        IsLinearlyUnstableCoupledEq Tv Tc 0 1) := by
  have h500 : (100 * (1 - (1 / 6 : ℝ))) = 500 / 6 := by norm_num
  have h50 : (100 * (1 - (1 / 2 : ℝ))) = 50 := by norm_num
  have hTv_23 : Tv ≤ 23 := by linarith [hTv.2, Real.sqrt_nonneg 50]
  have hphi0_gt : (1 / 6 : ℝ) < phiUncoupled Tv 0 := by
    rw [phiUncoupled_gt_iff (by norm_num), h500]
    exact ⟨hTv.1, by linarith [hTv.2, Real.sqrt_nonneg 50,
      Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 500 / 6)]⟩
  have hphi0_le : phiUncoupled Tv 0 ≤ 1 / 2 :=
    phiUncoupled_le_zero_thresh (by norm_num) (by rw [h50]; exact hTv.2)
  have hphi0_lt_iff : phiUncoupled Tv 0 < 1 / 2 ↔ Tv < 23 - Real.sqrt 50 := by
    refine ⟨fun hlt ↦ hTv.2.lt_or_eq.elim id fun heq ↦ False.elim ?_,
      fun hlt ↦ phiUncoupled_lt_zero_thresh (by norm_num) (by rw [h50]; exact hlt)⟩
    rw [heq, phiUncoupled_at_zero] at hlt
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 50)]
  have hphi0_pos : 0 < phiUncoupled Tv 0 := by linarith
  have hno0 := phiUncoupled_lt_zero_val_of_le_23 hTv_23 (by norm_num) hphi0_le
  refine ⟨fun hcross ↦ ?_, fun hnocross ↦ ?_⟩
  · obtain ⟨vx, v1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := equilibria_five_upper hTc
      hphi0_le (fun v hv ↦ hno0 v ⟨hv.1, hv.2.le⟩)
      ((mitigationThreshold_lt_iff_nullclineX_lt hphi0_pos (by linarith [hTc.1])).mpr hcross)
    simp only [hphi0_lt_iff] at h7
    exact ⟨vx, v1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · have hnull_pos : 0 < nullclineX Tv 0 := hTc.1.trans_le hnocross
    have hphi0_lt : phiUncoupled Tv 0 < 1 / 2 := by
      rw [nullclineX_apply, lt_sub_iff_add_lt, lt_div_iff₀ (by linarith)] at hnull_pos; linarith
    obtain ⟨v1, hv1_Ioo, hphi1, huniq1, _, _, hder1⟩ :=
      phiUncoupled_sign_uniq_of_gt (Tv := Tv) (c := 1 / 6) (by norm_num) hphi0_gt
    have hphix_ge : phiUncoupled Tv 0 ≤ mitigationThreshold (steadyMitigatorEq Tc) := not_lt.mp
      fun h ↦ by linarith [(mitigationThreshold_lt_iff_nullclineX_lt hphi0_pos
        (by linarith [hTc.1])).mp h]
    have hmtx := mitigationThreshold_mem_Icc ⟨hTc.1.le, hTc.2.le⟩
    have hnox := phiUncoupled_lt_zero_val_of_le_23 hTv_23 (by linarith [hmtx.1]) hphix_ge
    have hset : {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2} =
        {(0, 0), (0, steadyMitigatorEq Tc), (0, 1), (v1, 1)} := by
      ext ⟨v, x⟩
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
        eq_set_eq_of_roots hTc (P0 := fun _ ↦ False) (Px := fun _ ↦ False) (P1 := (· = v1))
          (fun v hv ↦ ⟨fun h ↦ by linarith [hno0 v ⟨hv.1, hv.2.le⟩], False.elim⟩)
          (fun v hv ↦ ⟨fun h ↦ by linarith [hnox v ⟨hv.1, hv.2.le⟩], False.elim⟩)
          huniq1 (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ h ↦ h ▸ hv1_Ioo)]
      tauto
    have hnc : {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 4 := by
      rw [hset]; exact set_four_ncard hTc.1 hTc.2 hv1_Ioo.1
    have hs00 := stable_zero_zero hphi0_lt hTc
    have hu0x := unstable_zero_steady (Tv := Tv) hTc
    have hu01 := unstable_zero_one hphi0_gt hTc
    have hsv1 := stable_pos_one hv1_Ioo hphi1 hder1 hTc
    refine ⟨v1, hv1_Ioo.1, hv1_Ioo.2, hset, hnc, fun v x ↦ ?_, hu0x, hu01⟩
    refine ⟨fun hst ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hs00; exact hsv1]⟩
    have hmem := (Set.ext_iff.mp hset (v, x)).mp (isLinearlyStableCoupledEq_iff.mp hst).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ |
      exact False.elim (not_stable_of_unstable (by assumption) hst)

/-- Concrete 5-equilibrium low-partial witness at `Tv = 15, Tc = tCritDefault` (matching
Figure 6(b)): ONLY `(0, 0)` and `(v*(1), 1)` are linearly stable. -/
theorem equilibria_Tv_15_default :
    ∃ vx v1 : ℝ, 0 < vx ∧ vx < v1 ∧ v1 < 1 ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium 15 tCritDefault p.1 p.2} =
        {(0, 0), (0, steadyMitigatorEq tCritDefault), (0, 1),
          (vx, steadyMitigatorEq tCritDefault), (v1, 1)} ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium 15 tCritDefault p.1 p.2}.ncard = 5 ∧
      (∀ v x : ℝ, IsLinearlyStableCoupledEq 15 tCritDefault v x ↔
        (v = 0 ∧ x = 0) ∨ (v = v1 ∧ x = 1)) ∧
      IsLinearlyUnstableCoupledEq 15 tCritDefault 0 (steadyMitigatorEq tCritDefault) ∧
      IsLinearlyUnstableCoupledEq 15 tCritDefault 0 1 ∧
      IsLinearlyUnstableCoupledEq 15 tCritDefault vx (steadyMitigatorEq tCritDefault) := by
  have hsqrt50 : Real.sqrt 50 < 8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt500 : 8 < Real.sqrt (500 / 6) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hbd := steadyMitigatorEq_tCritDefault_bounds
  have hTv_lt : (15 : ℝ) < 23 - Real.sqrt 50 := by linarith
  obtain ⟨vx, v1, h1, h2, h3, h4, h5, _, h7, h8, h9, h10⟩ :=
    (equilibria_low_partial ⟨by linarith, hTv_lt.le⟩
      ⟨by linarith [hbd.1], by linarith [hbd.2]⟩).1
      (by rw [nullclineX_apply, phiUncoupled_at_zero]; linarith [hbd.1])
  simp only [hTv_lt, true_and] at h7
  exact ⟨vx, v1, h1, h2, h3, h4, h5, h7, h8, h9, h10⟩

private theorem steadyMitigatorEq_one_fifth_bounds :
    steadyMitigatorEq (1 / 5 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      steadyMitigatorEq (1 / 5 : ℝ) < 7 / 36 := by
  have hpos := (steadyMitigatorEq_pos_iff (1 / 5 : ℝ)).mpr
    (by linarith [critTempThreshold_bounds.2])
  have hexp_lt : Real.exp (3 / 5 : ℝ) < 61 / 29 :=
    (Real.exp_bound' (x := (3 / 5 : ℝ)) (by norm_num) (by norm_num) (n := 4)
      (by norm_num)).trans_lt (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
  refine ⟨⟨hpos, steadyMitigatorEq_lt_one _⟩, ?_⟩
  rw [steadyMitigatorEq_apply, show (3 : ℝ) * (1 / 5) = 3 / 5 by norm_num,
    sub_lt_comm, lt_div_iff₀ (by positivity)]
  linarith

/-- Concrete 4-equilibrium low-partial witness at `Tv = 15, Tc = 1 / 5`: exact 4 equilibria,
ONLY `(0, 0)` and `(v*(1), 1)` linearly stable. -/
theorem equilibria_low_partial_four :
    ∃ v1 : ℝ, 0 < v1 ∧ v1 < 1 ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium 15 (1 / 5) p.1 p.2} =
        {(0, 0), (0, steadyMitigatorEq (1 / 5)), (0, 1), (v1, 1)} ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium 15 (1 / 5) p.1 p.2}.ncard = 4 ∧
      (∀ v x : ℝ, IsLinearlyStableCoupledEq 15 (1 / 5) v x ↔
        (v = 0 ∧ x = 0) ∨ (v = v1 ∧ x = 1)) ∧
      IsLinearlyUnstableCoupledEq 15 (1 / 5) 0 (steadyMitigatorEq (1 / 5)) ∧
      IsLinearlyUnstableCoupledEq 15 (1 / 5) 0 1 := by
  have hsqrt50 : Real.sqrt 50 < 8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt500 : 8 < Real.sqrt (500 / 6) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hbd := steadyMitigatorEq_one_fifth_bounds
  exact (equilibria_low_partial ⟨by linarith, by linarith⟩ hbd.1).2
    (by rw [nullclineX_apply, phiUncoupled_at_zero]; linarith [hbd.2])

/-- Concrete 5-equilibrium backward-bifurcation witness at `Tv = 31, Tc = tCritDefault`:
`phiUncoupled 31 0 = 9 / 25 > 1 / 6` while the peak is `< 1 / 2`, yielding exact 5 equilibria
with ONLY `(0, 0)` and `(v*(1), 1)` linearly stable. -/
theorem equilibria_Tv_31_default :
    ∃ vx v1 : ℝ, 0 < vx ∧ vx < v1 ∧ v1 < 1 ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium 31 tCritDefault p.1 p.2} =
        {(0, 0), (0, steadyMitigatorEq tCritDefault), (0, 1),
          (vx, steadyMitigatorEq tCritDefault), (v1, 1)} ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium 31 tCritDefault p.1 p.2}.ncard = 5 ∧
      (∀ v x : ℝ, IsLinearlyStableCoupledEq 31 tCritDefault v x ↔
        (v = 0 ∧ x = 0) ∨ (v = v1 ∧ x = 1)) ∧
      IsLinearlyUnstableCoupledEq 31 tCritDefault 0 (steadyMitigatorEq tCritDefault) ∧
      IsLinearlyUnstableCoupledEq 31 tCritDefault 0 1 ∧
      IsLinearlyUnstableCoupledEq 31 tCritDefault vx (steadyMitigatorEq tCritDefault) := by
  have hbd := steadyMitigatorEq_tCritDefault_bounds
  have hTc : steadyMitigatorEq tCritDefault ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hphi0 : phiUncoupled 31 0 = 9 / 25 := by rw [phiUncoupled_at_zero]; norm_num
  have hmtx_hi : mitigationThreshold (steadyMitigatorEq tCritDefault) < 9 / 25 := by
    rw [mitigationThreshold_apply, div_lt_iff₀ (by linarith [hTc.1])]; linarith [hbd.1]
  have hlt_half : ∀ v ∈ Ioo (0 : ℝ) 1, phiUncoupled 31 v < 1 / 2 := fun v hv ↦
    (phiUncoupled_le_of_tangent_bound (Tv := 31) (v₀ := 1 / 4) (b := 199 / 400)
      (by norm_num) (by norm_num)
      (by rw [phiUncoupled_apply, (hasDerivAt_phiUncoupled _ _).deriv]; norm_num)
      (by rw [phiUncoupled_apply, (hasDerivAt_phiUncoupled _ _).deriv]; norm_num)
      v ⟨hv.1.le, hv.2.le⟩).trans_lt (by norm_num)
  have hphi0_lt : phiUncoupled 31 0 < 1 / 2 := by linarith
  obtain ⟨vx, v1, h1, h2, h3, h4, h5, _, h7, h8, h9, h10⟩ :=
    equilibria_five_upper hTc hphi0_lt.le hlt_half (by linarith)
  simp only [hphi0_lt, true_and] at h7
  exact ⟨vx, v1, h1, h2, h3, h4, h5, h7, h8, h9, h10⟩

private theorem phiUncoupled_peak_le_quarter_33 :
    sSup (phiUncoupled 33 '' Icc (0 : ℝ) 1) ≤ 1 / 4 :=
  phiUncoupled_sSup_le_of_tangent (Tv := 33) (v₀ := 1 / 2) (b := 1 / 4)
    (by norm_num) (by norm_num)
    (by rw [phiUncoupled_apply, (hasDerivAt_phiUncoupled _ _).deriv]; norm_num)
    (by rw [phiUncoupled_apply, (hasDerivAt_phiUncoupled _ _).deriv]; norm_num)

/-- Backward-bifurcation 7-equilibrium parabola regime (`23 + √(500 / 6) < Tv`,
`sSup (phiUncoupled Tv '' [0, 1]) < 1 / 2`, and `mitigationThreshold x* < peak`, i.e., `1 < Tv_sn`
with `x* > x_turn`): exact 7 equilibria `(0, 0)`, `(0, x*)`, `(0, 1)`, `(vx_low, x*)`,
`(vx_high, x*)`, `(v1_low, 1)`, `(v1_high, 1)`, with ONLY `(0, 0)`, `(0, 1)`, and `(v1_high, 1)`
linearly stable and the other 4 linearly unstable. -/
theorem equilibria_parabola_seven {Tv Tc : ℝ}
    (hTv_low : 23 + Real.sqrt (500 / 6) < Tv)
    (hpeak_half : sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1) < 1 / 2)
    (hpeak_x : mitigationThreshold (steadyMitigatorEq Tc) <
      sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1))
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) :
    ∃ vx_low vx_high v1_low v1_high : ℝ,
      0 < v1_low ∧ v1_low < vx_low ∧ vx_low < vx_high ∧ vx_high < v1_high ∧ v1_high < 1 ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2} =
        {(0, 0), (0, steadyMitigatorEq Tc), (0, 1),
          (vx_low, steadyMitigatorEq Tc), (vx_high, steadyMitigatorEq Tc),
          (v1_low, 1), (v1_high, 1)} ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 7 ∧
      (∀ v x : ℝ, IsLinearlyStableCoupledEq Tv Tc v x ↔
        (v = 0 ∧ x = 0) ∨ (v = 0 ∧ x = 1) ∨ (v = v1_high ∧ x = 1)) ∧
      IsLinearlyUnstableCoupledEq Tv Tc 0 (steadyMitigatorEq Tc) ∧
      IsLinearlyUnstableCoupledEq Tv Tc vx_low (steadyMitigatorEq Tc) ∧
      IsLinearlyUnstableCoupledEq Tv Tc vx_high (steadyMitigatorEq Tc) ∧
      IsLinearlyUnstableCoupledEq Tv Tc v1_low 1 := by
  have hsqrt5 : 5 < Real.sqrt (500 / 6) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hphi0_lt : phiUncoupled Tv 0 < 1 / 6 := by
    rw [phiUncoupled_at_zero]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 500 / 6 by norm_num), Real.sqrt_nonneg (500 / 6)]
  have hlt_half : ∀ v ∈ Ioo (0 : ℝ) 1, phiUncoupled Tv v < 1 / 2 := fun v hv ↦
    phiUncoupled_lt_of_peak_lt hpeak_half v ⟨hv.1.le, hv.2.le⟩
  have hmtx_lo : (1 / 6 : ℝ) < mitigationThreshold (steadyMitigatorEq Tc) := by
    rw [mitigationThreshold_apply, lt_div_iff₀ (by linarith [hTc.1])]; linarith [hTc.2]
  have hmtx_hi : mitigationThreshold (steadyMitigatorEq Tc) < 1 / 2 := by
    rw [mitigationThreshold_apply, div_lt_iff₀ (by linarith [hTc.1])]; linarith [hTc.1]
  have hphi0_lt_mt : phiUncoupled Tv 0 < mitigationThreshold (steadyMitigatorEq Tc) :=
    hphi0_lt.trans hmtx_lo
  obtain ⟨vx_low, vx_high, hvx_lo, hvx_lt, hvx_hi, hphix_lo, hphix_hi, hunix, _, _, _, _, _⟩ :=
    phiUncoupled_two_roots_Ioo (Tv := Tv) (c := mitigationThreshold (steadyMitigatorEq Tc))
      (by linarith) (by linarith) (by linarith) hphi0_lt_mt hpeak_x
  obtain ⟨v1_low, v1_high, hv1_lo, hv1_lt, hv1_hi, hphi1_lo, hphi1_hi, huniq1,
      hleft1, _, hright1, hder1_lo, hder1_hi⟩ :=
    phiUncoupled_two_roots_Ioo (Tv := Tv) (c := 1 / 6)
      (by linarith) (by norm_num) (by norm_num) hphi0_lt (hmtx_lo.trans hpeak_x)
  have h1x : v1_low < vx_low := not_le.mp fun hle ↦ by
    rcases hle.lt_or_eq with hgt | rfl <;> [linarith [hleft1 vx_low ⟨hvx_lo.le, hgt⟩]; linarith]
  have hx2 : vx_high < v1_high := not_le.mp fun hle ↦ by
    rcases hle.lt_or_eq with hgt | rfl <;> [linarith [hright1 vx_high ⟨hgt, hvx_hi.le⟩]; linarith]
  have hset : {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2} =
      {(0, 0), (0, steadyMitigatorEq Tc), (0, 1),
        (vx_low, steadyMitigatorEq Tc), (vx_high, steadyMitigatorEq Tc),
        (v1_low, 1), (v1_high, 1)} := by
    ext ⟨v, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      eq_set_eq_of_roots hTc (P0 := fun _ ↦ False)
        (Px := fun v ↦ v = vx_low ∨ v = vx_high) (P1 := fun v ↦ v = v1_low ∨ v = v1_high)
        (fun v hv ↦ ⟨fun h ↦ by linarith [hlt_half v hv], False.elim⟩) hunix huniq1
        (fun _ h ↦ h.elim)
        (by rintro v (rfl | rfl) <;> exact ⟨by linarith, by linarith⟩)
        (by rintro v (rfl | rfl) <;> exact ⟨by linarith, by linarith⟩)]
    tauto
  have hnc : {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 7 := by
    rw [hset]; exact set_seven_ncard hTc.1 hTc.2 hv1_lo h1x hvx_lt hx2
  have hs00 := stable_zero_zero (hphi0_lt.trans (by norm_num)) hTc
  have hu0x := unstable_zero_steady (Tv := Tv) hTc
  have hs01 := stable_zero_one hphi0_lt hTc
  have hux1 := unstable_pos_steady ⟨hvx_lo, hvx_lt.trans hvx_hi⟩ hphix_lo hTc
  have hux2 := unstable_pos_steady ⟨hvx_lo.trans hvx_lt, hvx_hi⟩ hphix_hi hTc
  have hu11 := unstable_pos_one ⟨hv1_lo, hv1_lt.trans hv1_hi⟩ hphi1_lo hder1_lo hTc
  have hs12 := stable_pos_one ⟨hv1_lo.trans hv1_lt, hv1_hi⟩ hphi1_hi hder1_hi hTc
  refine ⟨vx_low, vx_high, v1_low, v1_high, hv1_lo, h1x, hvx_lt, hx2, hv1_hi,
    hset, hnc, fun v x ↦ ?_, hu0x, hux1, hux2, hu11⟩
  refine ⟨fun hst ↦ ?_,
    by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hs00; exact hs01; exact hs12]⟩
  have hmem := (Set.ext_iff.mp hset (v, x)).mp (isLinearlyStableCoupledEq_iff.mp hst).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl⟩) |
    exact Or.inr (Or.inr ⟨rfl, rfl⟩) | exact False.elim (not_stable_of_unstable (by assumption) hst)

/-- Concrete 7-equilibrium backward-bifurcation witness at `Tv = 33, Tc = tCritDefault` (matching
Figure 6(c)): ONLY `(0, 0)`, `(0, 1)`, and `(v_high(1), 1)` are linearly stable, and the other 4
equilibria are linearly unstable. -/
theorem equilibria_Tv_33_default :
    ∃ vx_low vx_high v1_low v1_high : ℝ,
      0 < v1_low ∧ v1_low < vx_low ∧ vx_low < vx_high ∧ vx_high < v1_high ∧ v1_high < 1 ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium 33 tCritDefault p.1 p.2} =
        {(0, 0), (0, steadyMitigatorEq tCritDefault), (0, 1),
          (vx_low, steadyMitigatorEq tCritDefault), (vx_high, steadyMitigatorEq tCritDefault),
          (v1_low, 1), (v1_high, 1)} ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium 33 tCritDefault p.1 p.2}.ncard = 7 ∧
      (∀ v x : ℝ, IsLinearlyStableCoupledEq 33 tCritDefault v x ↔
        (v = 0 ∧ x = 0) ∨ (v = 0 ∧ x = 1) ∨ (v = v1_high ∧ x = 1)) ∧
      IsLinearlyUnstableCoupledEq 33 tCritDefault 0 (steadyMitigatorEq tCritDefault) ∧
      IsLinearlyUnstableCoupledEq 33 tCritDefault vx_low (steadyMitigatorEq tCritDefault) ∧
      IsLinearlyUnstableCoupledEq 33 tCritDefault vx_high (steadyMitigatorEq tCritDefault) ∧
      IsLinearlyUnstableCoupledEq 33 tCritDefault v1_low 1 := by
  have hsqrt500 : Real.sqrt (500 / 6) < 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hbd := steadyMitigatorEq_tCritDefault_bounds
  have hTc : steadyMitigatorEq tCritDefault ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hphi_half : phiUncoupled 33 (1 / 2) = 7 / 32 := by rw [phiUncoupled_apply]; norm_num
  have hpeak_gt := hphi_half ▸ phiUncoupled_peak_ge_val 33 (1 / 2) (by norm_num)
  have hmtx_hi : mitigationThreshold (steadyMitigatorEq tCritDefault) < 7 / 32 := by
    rw [mitigationThreshold_apply, div_lt_iff₀ (by linarith [hTc.1])]; linarith [hbd.1]
  exact equilibria_parabola_seven (by linarith)
    (phiUncoupled_peak_le_quarter_33.trans_lt (by norm_num)) (hmtx_hi.trans_le hpeak_gt) hTc

/-- Right-shifted parabola regime (`23 + √(500 / 6) < Tv` and `1 / 6 < peak < mt(x*)`,
corresponding to `x* < x_turn < 1`): exact 5 equilibria `(0, 0), (0, x*), (0, 1),
(v_low(1), 1), (v_high(1), 1)` with ONLY `(0, 0)`, `(0, 1)`, and `(v_high(1), 1)` stable. -/
theorem equilibria_parabola_five_right {Tv Tc : ℝ}
    (hTv_low : 23 + Real.sqrt (500 / 6) < Tv)
    (hpeak_gt : (1 / 6 : ℝ) < sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1))
    (hpeak_lt : sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1) <
      mitigationThreshold (steadyMitigatorEq Tc))
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) :
    ∃ v1_low v1_high : ℝ, 0 < v1_low ∧ v1_low < v1_high ∧ v1_high < 1 ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2} =
        {(0, 0), (0, steadyMitigatorEq Tc), (0, 1), (v1_low, 1), (v1_high, 1)} ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 5 ∧
      (∀ v x : ℝ, IsLinearlyStableCoupledEq Tv Tc v x ↔
        (v = 0 ∧ x = 0) ∨ (v = 0 ∧ x = 1) ∨ (v = v1_high ∧ x = 1)) ∧
      IsLinearlyUnstableCoupledEq Tv Tc 0 (steadyMitigatorEq Tc) ∧
      IsLinearlyUnstableCoupledEq Tv Tc v1_low 1 := by
  have hsqrt5 : 5 < Real.sqrt (500 / 6) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hphi0_lt : phiUncoupled Tv 0 < 1 / 6 := by
    rw [phiUncoupled_at_zero]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 500 / 6 by norm_num), Real.sqrt_nonneg (500 / 6)]
  have hmtx_lt : mitigationThreshold (steadyMitigatorEq Tc) < 1 / 2 := by
    rw [mitigationThreshold_apply, div_lt_iff₀ (by linarith [hTc.1])]; linarith [hTc.1]
  have hphi_x := phiUncoupled_lt_of_peak_lt hpeak_lt
  obtain ⟨v1_low, v1_high, hv1_lo, hv1_lt, hv1_hi, hphi1_lo, hphi1_hi, huniq1,
      _, _, _, hder1_lo, hder1_hi⟩ :=
    phiUncoupled_two_roots_Ioo (Tv := Tv) (c := 1 / 6)
      (by linarith) (by norm_num) (by norm_num) hphi0_lt hpeak_gt
  have hset : {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2} =
      {(0, 0), (0, steadyMitigatorEq Tc), (0, 1), (v1_low, 1), (v1_high, 1)} := by
    ext ⟨v, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      eq_set_eq_of_roots hTc (P0 := fun _ ↦ False) (Px := fun _ ↦ False)
        (P1 := fun v ↦ v = v1_low ∨ v = v1_high)
        (fun v hv ↦ ⟨fun h ↦ by linarith [hphi_x v ⟨hv.1.le, hv.2.le⟩], False.elim⟩)
        (fun v hv ↦ ⟨fun h ↦ by linarith [hphi_x v ⟨hv.1.le, hv.2.le⟩], False.elim⟩)
        huniq1 (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
        (by rintro v (rfl | rfl) <;> exact ⟨by linarith, by linarith⟩)]
    tauto
  have hnc : {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 5 := by
    rw [hset]; exact set_five_ncard hTc.1 hTc.2 hv1_lo hv1_lt
  have hs00 := stable_zero_zero (Tv := Tv) (by linarith) hTc
  have hu0x := unstable_zero_steady (Tv := Tv) hTc
  have hs01 := stable_zero_one hphi0_lt hTc
  have hu11 := unstable_pos_one ⟨hv1_lo, hv1_lt.trans hv1_hi⟩ hphi1_lo hder1_lo hTc
  have hs12 := stable_pos_one ⟨hv1_lo.trans hv1_lt, hv1_hi⟩ hphi1_hi hder1_hi hTc
  refine ⟨v1_low, v1_high, hv1_lo, hv1_lt, hv1_hi, hset, hnc, fun v x ↦ ?_, hu0x, hu11⟩
  refine ⟨fun hst ↦ ?_,
    by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hs00; exact hs01; exact hs12]⟩
  have hmem := (Set.ext_iff.mp hset (v, x)).mp (isLinearlyStableCoupledEq_iff.mp hst).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl⟩) |
    exact Or.inr (Or.inr ⟨rfl, rfl⟩) | exact False.elim (not_stable_of_unstable (by assumption) hst)

/-- Concrete 5-equilibrium right-shifted parabola witness at `Tv = 33, Tc = 1 / 5`. -/
theorem equilibria_Tv_33_Tc_one_fifth :
    ∃ v1_low v1_high : ℝ, 0 < v1_low ∧ v1_low < v1_high ∧ v1_high < 1 ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium 33 (1 / 5) p.1 p.2} =
        {(0, 0), (0, steadyMitigatorEq (1 / 5)), (0, 1), (v1_low, 1), (v1_high, 1)} ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium 33 (1 / 5) p.1 p.2}.ncard = 5 ∧
      (∀ v x : ℝ, IsLinearlyStableCoupledEq 33 (1 / 5) v x ↔
        (v = 0 ∧ x = 0) ∨ (v = 0 ∧ x = 1) ∨ (v = v1_high ∧ x = 1)) ∧
      IsLinearlyUnstableCoupledEq 33 (1 / 5) 0 (steadyMitigatorEq (1 / 5)) ∧
      IsLinearlyUnstableCoupledEq 33 (1 / 5) v1_low 1 := by
  have hsqrt500 : Real.sqrt (500 / 6) < 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hphi_half : phiUncoupled 33 (1 / 2) = 7 / 32 := by rw [phiUncoupled_apply]; norm_num
  have hpeak_gt : (1 / 6 : ℝ) < sSup (phiUncoupled 33 '' Icc (0 : ℝ) 1) := by
    linarith [phiUncoupled_peak_ge_val 33 (1 / 2) (by norm_num)]
  have hbd := steadyMitigatorEq_one_fifth_bounds
  have hmtx_gt : (1 / 4 : ℝ) < mitigationThreshold (steadyMitigatorEq (1 / 5)) := by
    rw [mitigationThreshold_apply, lt_div_iff₀ (by linarith [hbd.1.1])]; linarith [hbd.2]
  exact equilibria_parabola_five_right (by linarith) hpeak_gt
    (phiUncoupled_peak_le_quarter_33.trans_lt hmtx_gt) hbd.1

/-- Intermediate parabola 6-equilibrium regime (`23 + √50 < Tv < 23 + √(500 / 6)`,
`peak < 1 / 2`, `x* < nullclineX Tv 0`, and `mt(x*) < peak`): exact 6 equilibria with ONLY
`(0, 0)` and `(v*(1), 1)` linearly stable. -/
theorem equilibria_parabola_six {Tv Tc : ℝ}
    (hTv_lo : 23 + Real.sqrt 50 < Tv) (hTv_hi : Tv < 23 + Real.sqrt (500 / 6))
    (hpeak_half : sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1) < 1 / 2)
    (hx_lt : steadyMitigatorEq Tc < nullclineX Tv 0)
    (hpeak_x : mitigationThreshold (steadyMitigatorEq Tc) <
      sSup (phiUncoupled Tv '' Icc (0 : ℝ) 1))
    (hTc : steadyMitigatorEq Tc ∈ Ioo (0 : ℝ) 1) :
    ∃ vx_low vx_high v1 : ℝ, 0 < vx_low ∧ vx_low < vx_high ∧ vx_high < v1 ∧ v1 < 1 ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2} =
        {(0, 0), (0, steadyMitigatorEq Tc), (0, 1),
          (vx_low, steadyMitigatorEq Tc), (vx_high, steadyMitigatorEq Tc), (v1, 1)} ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 6 ∧
      (∀ v x : ℝ, IsLinearlyStableCoupledEq Tv Tc v x ↔
        (v = 0 ∧ x = 0) ∨ (v = v1 ∧ x = 1)) ∧
      IsLinearlyUnstableCoupledEq Tv Tc 0 (steadyMitigatorEq Tc) ∧
      IsLinearlyUnstableCoupledEq Tv Tc 0 1 ∧
      IsLinearlyUnstableCoupledEq Tv Tc vx_low (steadyMitigatorEq Tc) ∧
      IsLinearlyUnstableCoupledEq Tv Tc vx_high (steadyMitigatorEq Tc) := by
  have hsqrt5 : 5 < Real.sqrt 50 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hphi0_gt : (1 / 6 : ℝ) < phiUncoupled Tv 0 := by
    rw [phiUncoupled_gt_iff (by norm_num), show (100 * (1 - (1 / 6 : ℝ))) = 500 / 6 by norm_num]
    exact ⟨by linarith [Real.sqrt_nonneg (500 / 6)], hTv_hi⟩
  have hphi0_lt : phiUncoupled Tv 0 < 1 / 2 := by
    rw [phiUncoupled_at_zero]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 50 by norm_num), Real.sqrt_nonneg 50]
  have hphi0_lt_mt := (lt_mitigationThreshold_iff_lt_nullclineX (by linarith)
    (by linarith [hTc.1])).mpr hx_lt
  have hmtx := mitigationThreshold_mem_Icc ⟨hTc.1.le, hTc.2.le⟩
  have hno0 := phiUncoupled_lt_of_peak_lt hpeak_half
  obtain ⟨vx_low, vx_high, hvx_lo, hvx_lt, hvx_hi, hphix_lo, hphix_hi, hunix, _, _, _, _, _⟩ :=
    phiUncoupled_two_roots_Ioo (Tv := Tv) (c := mitigationThreshold (steadyMitigatorEq Tc))
      (by linarith) (by linarith [hmtx.1]) (by linarith [hmtx.2]) hphi0_lt_mt hpeak_x
  obtain ⟨v1, hv1_Ioo, hphi1, huniq1, _, hright1, hder1⟩ :=
    phiUncoupled_sign_uniq_of_gt (Tv := Tv) (c := 1 / 6) (by norm_num) hphi0_gt
  have hx1 : vx_high < v1 := not_le.mp fun hle ↦ by
    rcases hle.lt_or_eq with hgt | rfl <;> [linarith [hright1 vx_high ⟨hgt, hvx_hi.le⟩]; linarith]
  have hset : {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2} =
      {(0, 0), (0, steadyMitigatorEq Tc), (0, 1),
        (vx_low, steadyMitigatorEq Tc), (vx_high, steadyMitigatorEq Tc), (v1, 1)} := by
    ext ⟨v, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      eq_set_eq_of_roots hTc (P0 := fun _ ↦ False)
        (Px := fun v ↦ v = vx_low ∨ v = vx_high) (P1 := (· = v1))
        (fun v hv ↦ ⟨fun h ↦ by linarith [hno0 v ⟨hv.1.le, hv.2.le⟩], False.elim⟩)
        hunix huniq1 (fun _ h ↦ h.elim)
        (by rintro v (rfl | rfl) <;> exact ⟨by linarith, by linarith⟩) (fun _ h ↦ h ▸ hv1_Ioo)]
    tauto
  have hnc : {p : ℝ × ℝ | IsCoupledEquilibrium Tv Tc p.1 p.2}.ncard = 6 := by
    rw [hset]; exact set_six_ncard hTc.1 hTc.2 hvx_lo hvx_lt hx1
  have hs00 := stable_zero_zero (Tv := Tv) hphi0_lt hTc
  have hu0x := unstable_zero_steady (Tv := Tv) hTc
  have hu01 := unstable_zero_one hphi0_gt hTc
  have hux1 := unstable_pos_steady ⟨hvx_lo, hvx_lt.trans hvx_hi⟩ hphix_lo hTc
  have hux2 := unstable_pos_steady ⟨hvx_lo.trans hvx_lt, hvx_hi⟩ hphix_hi hTc
  have hsv1 := stable_pos_one hv1_Ioo hphi1 hder1 hTc
  refine ⟨vx_low, vx_high, v1, hvx_lo, hvx_lt, hx1, hv1_Ioo.2, hset, hnc, fun v x ↦ ?_,
    hu0x, hu01, hux1, hux2⟩
  refine ⟨fun hst ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hs00; exact hsv1]⟩
  have hmem := (Set.ext_iff.mp hset (v, x)).mp (isLinearlyStableCoupledEq_iff.mp hst).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ |
    exact False.elim (not_stable_of_unstable (by assumption) hst)

private theorem steadyMitigatorEq_one_half_bounds :
    (29 / 54 : ℝ) < steadyMitigatorEq (1 / 2) ∧ steadyMitigatorEq (1 / 2) < (6 / 11 : ℝ) := by
  have hlb_half : (79 / 48 : ℝ) ≤ Real.exp (1 / 2) :=
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num :
      (79 / 48 : ℝ) ≤ ∑ m ∈ Finset.range 4, (1 / 2 : ℝ) ^ m / m.factorial).trans
      (Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 4)
  have hlt_half : Real.exp (1 / 2) < 165 / 100 :=
    (Real.exp_bound' (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)).trans_lt
      (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
  have hexp_gt : (44 / 10 : ℝ) < Real.exp ((3 : ℝ) * (1 / 2)) := by
    rw [show (3 : ℝ) * (1 / 2) = 1 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hexp_lt : Real.exp ((3 : ℝ) * (1 / 2)) < (45 / 10 : ℝ) := by
    rw [show (3 : ℝ) * (1 / 2) = 1 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  rw [steadyMitigatorEq_apply]
  exact ⟨by rw [lt_sub_comm, div_lt_iff₀ (by positivity)]; linarith,
    by rw [sub_lt_comm, lt_div_iff₀ (by positivity)]; linarith⟩

/-- Concrete 6-equilibrium intermediate-parabola witness at `Tv = 32, Tc = 1 / 2`: exact 6
equilibria with ONLY `(0, 0)` and `(v_high(1), 1)` linearly stable. -/
theorem equilibria_Tv_32_Tc_one_half :
    ∃ vx_low vx_high v1 : ℝ, 0 < vx_low ∧ vx_low < vx_high ∧ vx_high < v1 ∧ v1 < 1 ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium 32 (1 / 2) p.1 p.2} =
        {(0, 0), (0, steadyMitigatorEq (1 / 2)), (0, 1),
          (vx_low, steadyMitigatorEq (1 / 2)), (vx_high, steadyMitigatorEq (1 / 2)), (v1, 1)} ∧
      {p : ℝ × ℝ | IsCoupledEquilibrium 32 (1 / 2) p.1 p.2}.ncard = 6 ∧
      (∀ v x : ℝ, IsLinearlyStableCoupledEq 32 (1 / 2) v x ↔
        (v = 0 ∧ x = 0) ∨ (v = v1 ∧ x = 1)) ∧
      IsLinearlyUnstableCoupledEq 32 (1 / 2) 0 (steadyMitigatorEq (1 / 2)) ∧
      IsLinearlyUnstableCoupledEq 32 (1 / 2) 0 1 ∧
      IsLinearlyUnstableCoupledEq 32 (1 / 2) vx_low (steadyMitigatorEq (1 / 2)) ∧
      IsLinearlyUnstableCoupledEq 32 (1 / 2) vx_high (steadyMitigatorEq (1 / 2)) := by
  have hsqrt50 : Real.sqrt 50 < 9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt500 : 9 < Real.sqrt (500 / 6) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpeak_half : sSup (phiUncoupled 32 '' Icc (0 : ℝ) 1) < 1 / 2 :=
    (phiUncoupled_sSup_le_of_tangent (Tv := 32) (v₀ := 2 / 5) (b := 171 / 500)
      (by norm_num) (by norm_num)
      (by rw [phiUncoupled_apply, (hasDerivAt_phiUncoupled _ _).deriv]; norm_num)
      (by rw [phiUncoupled_apply, (hasDerivAt_phiUncoupled _ _).deriv]; norm_num)).trans_lt
      (by norm_num)
  have hbd := steadyMitigatorEq_one_half_bounds
  have hTc : steadyMitigatorEq (1 / 2) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hpeak_x : mitigationThreshold (steadyMitigatorEq (1 / 2)) <
      sSup (phiUncoupled 32 '' Icc (0 : ℝ) 1) := by
    have hmt : mitigationThreshold (steadyMitigatorEq (1 / 2)) < 27 / 112 := by
      rw [mitigationThreshold_apply, div_lt_iff₀ (by linarith [hTc.1])]; linarith [hbd.1]
    have hphi25 : phiUncoupled 32 (2 / 5) = 153 / 500 := by rw [phiUncoupled_apply]; norm_num
    linarith [phiUncoupled_peak_ge_val 32 (2 / 5) (by norm_num)]
  exact equilibria_parabola_six (by linarith) (by linarith) hpeak_half
    (by rw [nullclineX_apply, phiUncoupled_at_zero]; linarith [hbd.2]) hpeak_x hTc

end Papers.arxiv_2309_08026

end
