module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Blom, Stefan Engblom, "Morphological
   stability for in silico models of avascular tumors", arXiv:2309.07889,
   https://arxiv.org/abs/2309.07889, DOI: https://doi.org/10.1007/s11538-024-01297-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07889.DispersionRelation
public import Papers.arxiv_2309_07889.NumericalSchemes

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Morphological Stability Regimes, Growth Phases, and Section 4.1 Witnesses

Formalization of Section 3.3 special morphological stability regimes (Saffman--Taylor limits,
growth phase discriminant, stationary surface tension threshold, and `k = 1` creeping instability)
and Section 4.1 stationary stability witnesses from Erik Blom and Stefan Engblom,
*Morphological stability for in silico models of avascular tumors* (`arXiv:2309.07889`,
`main.tex` lines 1240–1388 and 1478–1598).

## Main declarations

- **Saffman--Taylor (`eq:dispersion_relation_largeDout`, `eq:dispersion_relation_largeD`)**:
  `dispersionRelationLargeDExt`, `tendsto_dispersionRelation_atTop_dExt`,
  `homogeneous_outer_pressure_dispersion`, `homogeneous_outer_pressure_coefficients_exists`,
  `saffmanTaylor_coeff_ge_neg`, `saffmanTaylor_coeff_gt_neg`, `saffmanTaylor_coeff_le`,
  `saffmanTaylor_coeff_strictAntiOn`, `dispersionRelationSmallDExt`,
  `tendsto_dispersionRelation_zero_dExt`, `dispersionRelationSmallDExt_pos`,
  `eventually_dispersionRelation_pos_of_dExt_small`.
- **Growth phases (`eq:angular_discriminant`, `eq:stationary_state_instability`)**:
  `growthPhaseDiscriminant`, `growthPhaseDiscriminant_eq_radialVolumeDeriv_div`,
  `growthPhaseDiscriminant_rn_rq_zero`, `dispersionRelation_rn_rq_zero`,
  `dispersionRelation_rn_rq_zero_pos_iff_dExt_lt_one`,
  `dispersionRelation_rn_rq_zero_neg_iff_one_lt_dExt`, `dispersionRelation_stationary_eq`,
  `dispersionRelation_lt_stationary_bound`, `tendsto_dispersionRelation_sub_stationary_bound`,
  `exists_dispersionRelation_pos_of_sigma_nonpos`.
- **Surface tension (`eq:surface_tension_stable_k`)**: `sigmaStable`,
  `dispersionRelationLargeDExt_stationary_le_zero_iff`, `dispersionRelation_stationary_le_zero_iff`,
  `sigmaStable_le`, `sigmaStable_lt`, `sigmaStable_le_rp_cubed_div_six`,
  `dispersionRelation_neg_of_rp_cubed_div_six_le`,
  `dispersionRelationLargeDExt_neg_of_rp_cubed_div_six_le`.
- **Creeping & Section 4.1 (`eq:creeping_instability`)**: `creepingGrowthRate`,
  `dispersionRelation_one`, `dispersionRelation_one_nonneg`, `dispersionRelation_one_pos`,
  `strictMonoOn_creepingGrowthRate_dExt`, `standardStationaryRadii_rp_cubed_div_six`,
  `standardStationary_all_modes_stable_of_sigma_ge`,
  `standardStationary_mode_two_unstable_and_ge_three_stable`,
  `standardStationary_high_modes_unstable_of_sigma_nonpos`, `standardStationary_creeping_pos`,
  `exists_stationary_table41EffectivePdeParams`.

## Source correspondence & errata

- `main.tex`: `\label{subsec:analysis_stability_relations}`
  (lines 1240–1388) and Section 4.1 (`\label{tab:PDE_parameters_numerical}`, lines 1478–1598).
- Source discrepancies: None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_07889

open Filter Set Topology

/-! ### 1. Saffman--Taylor Regimes (`eq:dispersion_relation_largeDout`,
`eq:dispersion_relation_largeD`) -/

section SaffmanTaylorRegimes

/-- Large-`D_ext` / homogeneous-outer-pressure dispersion (`eq:dispersion_relation_largeDout`). -/
def dispersionRelationLargeDExt (k : ℕ) (muDeath sigma rn rq rp : ℝ) : ℝ :=
  -(radialFrontVel muDeath rn rq rp / rp) * ((k : ℝ) + 1) + 1 -
    innerPerturbationTerm k muDeath rn rq rp - sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3)

theorem dispersionRelationLargeDExt_def (k : ℕ) (muDeath sigma rn rq rp : ℝ) :
    dispersionRelationLargeDExt k muDeath sigma rn rq rp = -(radialFrontVel muDeath rn rq rp / rp)
      * ((k : ℝ) + 1) + 1 - innerPerturbationTerm k muDeath rn rq rp -
      sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3) := rfl

private lemma tendsto_dExt_div_one_add_atTop :
    Tendsto (fun dExt : ℝ ↦ dExt / (1 + dExt)) atTop (𝓝 1) := by
  have hev : (fun dExt : ℝ ↦ dExt / (1 + dExt)) =ᶠ[atTop] fun dExt : ℝ ↦ (dExt⁻¹ + 1)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with dExt hd; field_simp [hd.ne']
  rw [tendsto_congr' hev]
  simpa using (tendsto_inv_atTop_zero.add_const 1).inv₀ (by norm_num : (0 : ℝ) + 1 ≠ 0)

/-- As `D_ext → +∞`, `dispersionRelation` converges to `dispersionRelationLargeDExt`. -/
theorem tendsto_dispersionRelation_atTop_dExt (k : ℕ) (muDeath sigma rn rq rp : ℝ) :
    Tendsto (fun dExt ↦ dispersionRelation k dExt muDeath sigma rn rq rp) atTop
      (𝓝 (dispersionRelationLargeDExt k muDeath sigma rn rq rp)) := by
  have hev : (fun dExt : ℝ ↦ (1 - dExt) / (1 + dExt)) =ᶠ[atTop]
      fun dExt : ℝ ↦ (dExt⁻¹ - 1) * (dExt⁻¹ + 1)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with dExt hd; field_simp [hd.ne']
  have hst : Tendsto (fun dExt : ℝ ↦ (1 - dExt) / (1 + dExt)) atTop (𝓝 (-1)) := by
    rw [tendsto_congr' hev]; simpa using (tendsto_inv_atTop_zero.sub_const 1).mul
      ((tendsto_inv_atTop_zero.add_const 1).inv₀ (by norm_num : (0 : ℝ) + 1 ≠ 0))
  rw [show (fun dExt ↦ dispersionRelation k dExt muDeath sigma rn rq rp) = fun dExt ↦
    (radialFrontVel muDeath rn rq rp / rp) * (((1 - dExt) / (1 + dExt)) * (k : ℝ) - 1) +
      (dExt / (1 + dExt)) * (1 - innerPerturbationTerm k muDeath rn rq rp -
        sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3)) from
    funext fun dExt ↦ dispersionRelation_def k dExt muDeath sigma rn rq rp]
  have h1 := ((hst.mul_const (k : ℝ)).sub_const 1).const_mul (radialFrontVel muDeath rn rq rp / rp)
  have h2 := tendsto_dExt_div_one_add_atTop.mul_const (1 - innerPerturbationTerm k muDeath rn rq rp
    - sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3))
  convert h1.add h2 using 2; rw [dispersionRelationLargeDExt_def]; ring

/-- Outer-boundary reduction under homogeneous outer pressure (`p_ext' = 0`, `c₂^(ext) = 0`),
without outer flux continuity (`main.tex` lines 1263–1275). -/
theorem homogeneous_outer_pressure_dispersion_solve_outer {k : ℕ}
    {muDeath sigma rp : ℝ} (hrp : rp ≠ 0) (rn rq : ℝ) {c1P c2P alphaP innerVal : ℝ}
    (halphaP : alphaP ≠ 0)
    (hwronskian : rp ^ (k + 1) * deriv (planarRadialAmp k c1P c2P) rp -
      (k : ℝ) * rp ^ k * planarRadialAmp k c1P c2P rp = rp ^ (k + 1) * alphaP * innerVal)
    (hyl_rp : planarRadialAmp k c1P c2P rp = (-radialPressureProlifDeriv muDeath rn rq rp +
      sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP) :
    implicitDispersionRelation muDeath rn rq rp alphaP (deriv (planarRadialAmp k c1P c2P) rp) =
      -(radialFrontVel muDeath rn rq rp / rp) * ((k : ℝ) + 1) + 1 - innerVal -
        sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3) := by
  have hwr_div : rp * deriv (planarRadialAmp k c1P c2P) rp -
      (k : ℝ) * planarRadialAmp k c1P c2P rp = rp * alphaP * innerVal := by
    rw [pow_succ] at hwronskian
    exact mul_left_cancel₀ (pow_ne_zero k hrp) (by linear_combination hwronskian)
  rw [hyl_rp, radialPressureProlifDeriv_at_rp_eq, neg_neg] at hwr_div
  have hder_div : deriv (planarRadialAmp k c1P c2P) rp / alphaP = (radialFrontVel muDeath rn rq rp
      / rp) * (k : ℝ) + innerVal + sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3) := by
    refine mul_left_cancel₀ (mul_ne_zero hrp halphaP) ?_
    calc rp * alphaP * (deriv (planarRadialAmp k c1P c2P) rp / alphaP)
        = rp * deriv (planarRadialAmp k c1P c2P) rp := by field_simp [halphaP]
      _ = (k : ℝ) * ((radialFrontVel muDeath rn rq rp + sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) *
            alphaP) + rp * alphaP * innerVal := by linear_combination hwr_div
      _ = _ := by field_simp [hrp]; ring
  rw [implicitDispersionRelation_def, deriv_radialPressureProlifDeriv_eq_frontVel muDeath rn rq hrp,
    hder_div]; ring

/-- **Homogeneous outer pressure dispersion derivation (`main.tex` lines 1263–1275)**: constant
outer pressure (`p_ext' = 0`, `c₂^(ext) = 0`), Young--Laplace jump at `r_p`, and inner oxygen and
pressure perturbation continuity/jumps yield `dispersionRelationLargeDExt` without outer flux
continuity. -/
theorem homogeneous_outer_pressure_dispersion {k : ℕ} (hk : 1 ≤ k)
    {muDeath sigma lam rn rq rp : ℝ} (hlam : lam ≠ 0)
    (hrn : 0 < rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1)
    {a1Ext a2Ext a1P a2P a1Q a2Q a1N alphaP alphaQ alphaN : ℝ} (halphaP : alphaP ≠ 0)
    (hc_outer : planarRadialAmp k a1Ext a2Ext 1 = 0)
    (hc_cont_rp : planarRadialAmp k a1Ext a2Ext rp = planarRadialAmp k a1P a2P rp)
    (hc_cont_rq : planarRadialAmp k a1P a2P rq = planarRadialAmp k a1Q a2Q rq)
    (hc_cont_rn : planarRadialAmp k a1Q a2Q rn = planarRadialAmp k a1N 0 rn)
    (hc_deriv_rp : deriv (planarRadialAmp k a1Ext a2Ext) rp -
      deriv (planarRadialAmp k a1P a2P) rp = lam * alphaP)
    (hc_deriv_rq : deriv (planarRadialAmp k a1P a2P) rq - deriv (planarRadialAmp k a1Q a2Q) rq = 0)
    (hc_deriv_rn : deriv (planarRadialAmp k a1Q a2Q) rn -
      deriv (planarRadialAmp k a1N 0) rn = -lam * alphaN)
    (hc_thresh_rq : alphaQ * radialOxygenAnnulusDeriv lam rn rq + planarRadialAmp k a1Q a2Q rq = 0)
    (hc_thresh_rn : alphaN * radialOxygenAnnulusDeriv lam rn rn + planarRadialAmp k a1Q a2Q rn = 0)
    {c1P c2P c1Q c2Q c1N : ℝ}
    (hp_yl_rp : planarRadialAmp k c1P c2P rp = (-radialPressureProlifDeriv muDeath rn rq rp +
      sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP)
    (hp_cont_rq : planarRadialAmp k c1P c2P rq = planarRadialAmp k c1Q c2Q rq)
    (hp_cont_rn : planarRadialAmp k c1Q c2Q rn = planarRadialAmp k c1N 0 rn)
    (hp_deriv_rq : deriv (planarRadialAmp k c1P c2P) rq - deriv (planarRadialAmp k c1Q c2Q) rq =
      (deriv (radialPressureQuiescentDeriv muDeath rn) rq -
        deriv (radialPressureProlifDeriv muDeath rn rq) rq) * alphaQ)
    (hp_deriv_rn : deriv (planarRadialAmp k c1Q c2Q) rn - deriv (planarRadialAmp k c1N 0) rn =
      (deriv (radialPressureNecroticDeriv muDeath) rn -
        deriv (radialPressureQuiescentDeriv muDeath rn) rn) * alphaN) :
    implicitDispersionRelation muDeath rn rq rp alphaP (deriv (planarRadialAmp k c1P c2P) rp) =
      dispersionRelationLargeDExt k muDeath sigma rn rq rp := by
  have hrq_pos := hrn.trans hrnq; have hrp_pos := hrq_pos.trans hrqp
  obtain ⟨halphaQ, halphaN⟩ := oxygen_perturbation_response hk hlam hrn hrnq hrqp hrp hc_outer
    hc_cont_rp hc_cont_rq hc_cont_rn hc_deriv_rp hc_deriv_rq hc_deriv_rn hc_thresh_rq hc_thresh_rn
  rw [radialPressure_secondDeriv_jump_rq muDeath rn hrq_pos.ne', one_mul] at hp_deriv_rq
  rw [radialPressure_secondDeriv_jump_rn muDeath hrn.ne'] at hp_deriv_rn
  have hwn : rn ^ (k + 1) * deriv (planarRadialAmp k c1N 0) rn -
      (k : ℝ) * rn ^ k * planarRadialAmp k c1N 0 rn = 0 := by
    simpa using planarRadialAmp_wronskian k c1N 0 hrn.ne'
  have hwq_rn : rn ^ (k + 1) * deriv (planarRadialAmp k c1Q c2Q) rn -
      (k : ℝ) * rn ^ k * planarRadialAmp k c1Q c2Q rn = muDeath * rn ^ (k + 1) * alphaN := by
    linear_combination hwn + rn ^ (k + 1) * hp_deriv_rn - (k : ℝ) * rn ^ k * hp_cont_rn
  have hwp_rq : rq ^ (k + 1) * deriv (planarRadialAmp k c1P c2P) rq -
      (k : ℝ) * rq ^ k * planarRadialAmp k c1P c2P rq =
      muDeath * rn ^ (k + 1) * alphaN + rq ^ (k + 1) * alphaQ := by
    linear_combination planarRadialAmp_wronskian_eq k c1Q c2Q hrq_pos.ne' hrn.ne' + hwq_rn +
      rq ^ (k + 1) * hp_deriv_rq - (k : ℝ) * rq ^ k * hp_cont_rq
  have hwp_rp : rp ^ (k + 1) * deriv (planarRadialAmp k c1P c2P) rp -
      (k : ℝ) * rp ^ k * planarRadialAmp k c1P c2P rp =
      rp ^ (k + 1) * alphaP * innerPerturbationTerm k muDeath rn rq rp := by
    have hpow_id : rp ^ (k + 1) * rp ^ (-((k : ℤ) + 1)) = 1 := by
      rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        mul_inv_cancel₀ (pow_ne_zero (k + 1) hrp_pos.ne')]
    rw [planarRadialAmp_wronskian_eq k c1P c2P hrp_pos.ne' hrq_pos.ne', hwp_rq, halphaN, halphaQ,
      innerPerturbationTerm_def]
    calc muDeath * rn ^ (k + 1) * (alphaNRatio k rn rp * alphaP) + rq ^ (k + 1) *
          (alphaQRatio k rn rq rp * alphaP) = (rp ^ (k + 1) * rp ^ (-((k : ℤ) + 1))) * alphaP *
            (muDeath * rn ^ (k + 1) * alphaNRatio k rn rp +
              rq ^ (k + 1) * alphaQRatio k rn rq rp) := by rw [hpow_id]; ring
      _ = _ := by ring
  simpa [dispersionRelationLargeDExt_def] using
    homogeneous_outer_pressure_dispersion_solve_outer hrp_pos.ne' rn rq halphaP hwp_rp hp_yl_rp

/-- Constructive joint non-vacuity for `homogeneous_outer_pressure_dispersion`. -/
theorem homogeneous_outer_pressure_coefficients_exists {k : ℕ} (hk : 1 ≤ k)
    {muDeath sigma lam rn rq rp : ℝ} (hlam : lam ≠ 0)
    (hrn : 0 < rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1)
    {alphaP : ℝ} (halphaP : alphaP ≠ 0) :
    ∃ a1Ext a2Ext a1P a2P a1Q a2Q a1N alphaQ alphaN c1P c2P c1Q c2Q c1N : ℝ,
      planarRadialAmp k a1Ext a2Ext 1 = 0 ∧
      planarRadialAmp k a1Ext a2Ext rp = planarRadialAmp k a1P a2P rp ∧
      planarRadialAmp k a1P a2P rq = planarRadialAmp k a1Q a2Q rq ∧
      planarRadialAmp k a1Q a2Q rn = planarRadialAmp k a1N 0 rn ∧
      deriv (planarRadialAmp k a1Ext a2Ext) rp - deriv (planarRadialAmp k a1P a2P) rp =
        lam * alphaP ∧
      deriv (planarRadialAmp k a1P a2P) rq - deriv (planarRadialAmp k a1Q a2Q) rq = 0 ∧
      deriv (planarRadialAmp k a1Q a2Q) rn - deriv (planarRadialAmp k a1N 0) rn = -lam * alphaN ∧
      alphaQ * radialOxygenAnnulusDeriv lam rn rq + planarRadialAmp k a1Q a2Q rq = 0 ∧
      alphaN * radialOxygenAnnulusDeriv lam rn rn + planarRadialAmp k a1Q a2Q rn = 0 ∧
      planarRadialAmp k c1P c2P rp = (-radialPressureProlifDeriv muDeath rn rq rp +
        sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP ∧
      planarRadialAmp k c1P c2P rq = planarRadialAmp k c1Q c2Q rq ∧
      planarRadialAmp k c1Q c2Q rn = planarRadialAmp k c1N 0 rn ∧
      deriv (planarRadialAmp k c1P c2P) rq - deriv (planarRadialAmp k c1Q c2Q) rq =
        (deriv (radialPressureQuiescentDeriv muDeath rn) rq -
          deriv (radialPressureProlifDeriv muDeath rn rq) rq) * alphaQ ∧
      deriv (planarRadialAmp k c1Q c2Q) rn - deriv (planarRadialAmp k c1N 0) rn =
        (deriv (radialPressureNecroticDeriv muDeath) rn -
          deriv (radialPressureQuiescentDeriv muDeath rn) rn) * alphaN ∧
      implicitDispersionRelation muDeath rn rq rp alphaP (deriv (planarRadialAmp k c1P c2P) rp) =
        dispersionRelationLargeDExt k muDeath sigma rn rq rp := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrq_pos := hrn.trans hrnq; have hrp_pos := hrq_pos.trans hrqp
  obtain ⟨a1Ext, a2Ext, a1P, a2P, a1Q, a2Q, a1N, alphaQ, alphaN,
    ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, _, _⟩ :=
    oxygen_perturbation_coefficients_exists hk hlam hrn hrnq hrqp hrp alphaP
  let J := -radialPressureProlifDeriv muDeath rn rq rp + sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)
  let c2Q := -(muDeath * alphaN * rn ^ (k + 1)) / (2 * (k : ℝ))
  let c2P := c2Q - (alphaQ * rq ^ (k + 1)) / (2 * (k : ℝ))
  let c1P := (J * alphaP - c2P / rp ^ k) / rp ^ k
  let c1Q := c1P - alphaQ / (2 * (k : ℝ) * rq ^ (k - 1))
  let c1N := c1Q - muDeath * alphaN / (2 * (k : ℝ) * rn ^ (k - 1))
  have hq1 : rq ^ (k + 1) = rq ^ 2 * rq ^ (k - 1) := by rw [← pow_add]; congr 1; omega
  have hq2 : rq ^ k = rq * rq ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have hn1 : rn ^ (k + 1) = rn ^ 2 * rn ^ (k - 1) := by rw [← pow_add]; congr 1; omega
  have hn2 : rn ^ k = rn * rn ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have hp1 : planarRadialAmp k c1P c2P rp = J * alphaP := by
    rw [planarRadialAmp_def]; dsimp only [c1P]; field_simp [hrp_pos.ne']; ring
  have hp2 : planarRadialAmp k c1P c2P rq = planarRadialAmp k c1Q c2Q rq := by
    rw [planarRadialAmp_def, planarRadialAmp_def]; dsimp only [c1Q, c2P]; rw [hq1, hq2]
    field_simp [hk_ne, hrq_pos.ne']; ring
  have hp3 : planarRadialAmp k c1Q c2Q rn = planarRadialAmp k c1N 0 rn := by
    rw [planarRadialAmp_def, planarRadialAmp_zero_second]; dsimp only [c1N, c2Q]; rw [hn1, hn2]
    field_simp [hk_ne, hrn.ne']; ring
  have hp4 : deriv (planarRadialAmp k c1P c2P) rq - deriv (planarRadialAmp k c1Q c2Q) rq =
      (deriv (radialPressureQuiescentDeriv muDeath rn) rq -
        deriv (radialPressureProlifDeriv muDeath rn rq) rq) * alphaQ := by
    rw [radialPressure_secondDeriv_jump_rq muDeath rn hrq_pos.ne', one_mul, deriv_planarRadialAmp k
      c1P c2P hrq_pos.ne', deriv_planarRadialAmp k c1Q c2Q hrq_pos.ne']
    dsimp only [c1Q, c2P]; rw [hq1]; field_simp [hk_ne, hrq_pos.ne']; ring
  have hp5 : deriv (planarRadialAmp k c1Q c2Q) rn - deriv (planarRadialAmp k c1N 0) rn =
      (deriv (radialPressureNecroticDeriv muDeath) rn -
        deriv (radialPressureQuiescentDeriv muDeath rn) rn) * alphaN := by
    rw [radialPressure_secondDeriv_jump_rn muDeath hrn.ne', deriv_planarRadialAmp k c1Q c2Q hrn.ne',
      deriv_planarRadialAmp k c1N 0 hrn.ne']
    dsimp only [c1N, c2Q]; rw [hn1]; field_simp [hk_ne, hrn.ne']; ring
  exact ⟨a1Ext, a2Ext, a1P, a2P, a1Q, a2Q, a1N, alphaQ, alphaN, c1P, c2P, c1Q, c2Q, c1N,
    ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, hp1, hp2, hp3, hp4, hp5,
    homogeneous_outer_pressure_dispersion hk hlam hrn hrnq hrqp hrp halphaP
      ho1 ho2 ho3 ho4 ho5 ho6 ho7 ho8 ho9 hp1 hp2 hp3 hp4 hp5⟩

/-- Lower bound `-(k : ℝ) ≤ ((1 - D_ext) / (1 + D_ext)) * k` (`0 ≤ D_ext`, line 1277). -/
theorem saffmanTaylor_coeff_ge_neg (k : ℕ) {dExt : ℝ} (hd : 0 ≤ dExt) :
    -(k : ℝ) ≤ ((1 - dExt) / (1 + dExt)) * (k : ℝ) := by
  rw [← sub_nonneg, show ((1 - dExt) / (1 + dExt)) * (k : ℝ) - -(k : ℝ) = (2 * (k : ℝ)) /
    (1 + dExt) by field_simp [(by linarith : (0 : ℝ) < 1 + dExt).ne']; ring]; positivity

/-- Strict lower bound `-(k : ℝ) < ((1 - D_ext) / (1 + D_ext)) * k` (`0 < k`, `0 ≤ D_ext`). -/
theorem saffmanTaylor_coeff_gt_neg {k : ℕ} (hk : 0 < k) {dExt : ℝ} (hd : 0 ≤ dExt) :
    -(k : ℝ) < ((1 - dExt) / (1 + dExt)) * (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [← sub_pos, show ((1 - dExt) / (1 + dExt)) * (k : ℝ) - -(k : ℝ) = (2 * (k : ℝ)) /
    (1 + dExt) by field_simp [(by linarith : (0 : ℝ) < 1 + dExt).ne']; ring]; positivity

/-- Upper bound `((1 - D_ext) / (1 + D_ext)) * k ≤ k` (`0 ≤ D_ext`). -/
theorem saffmanTaylor_coeff_le (k : ℕ) {dExt : ℝ} (hd : 0 ≤ dExt) :
    ((1 - dExt) / (1 + dExt)) * (k : ℝ) ≤ (k : ℝ) := by
  rw [← sub_nonneg, show (k : ℝ) - ((1 - dExt) / (1 + dExt)) * (k : ℝ) =
    (2 * dExt * (k : ℝ)) / (1 + dExt) by
    field_simp [(by linarith : (0 : ℝ) < 1 + dExt).ne']; ring]; positivity

/-- For `0 < k`, `D_ext ↦ ((1 - D_ext) / (1 + D_ext)) * k` is strictly decreasing on `[0, ∞)`. -/
theorem saffmanTaylor_coeff_strictAntiOn {k : ℕ} (hk : 0 < k) :
    StrictAntiOn (fun dExt : ℝ ↦ ((1 - dExt) / (1 + dExt)) * (k : ℝ)) (Ici 0) := by
  intro d1 hd1 d2 hd2 hlt
  have h1d1 : (0 : ℝ) < 1 + d1 := by linarith [mem_Ici.mp hd1]
  have h1d2 : (0 : ℝ) < 1 + d2 := by linarith [mem_Ici.mp hd2]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have hdiff : 0 < d2 - d1 := sub_pos.mpr hlt
  rw [← sub_pos, show ((1 - d1) / (1 + d1)) * (k : ℝ) - ((1 - d2) / (1 + d2)) * (k : ℝ) =
    (2 * (d2 - d1) * (k : ℝ)) / ((1 + d1) * (1 + d2)) by field_simp [h1d1.ne', h1d2.ne']; ring]
  positivity

/-- Small-`D_ext` dispersion limit `Λ(k) = (r_p' / r_p) (k - 1)` (`eq:dispersion_relation_largeD`).
-/
def dispersionRelationSmallDExt (k : ℕ) (muDeath rn rq rp : ℝ) : ℝ :=
  (radialFrontVel muDeath rn rq rp / rp) * ((k : ℝ) - 1)

theorem dispersionRelationSmallDExt_def (k : ℕ) (muDeath rn rq rp : ℝ) :
    dispersionRelationSmallDExt k muDeath rn rq rp =
      (radialFrontVel muDeath rn rq rp / rp) * ((k : ℝ) - 1) := rfl

/-- As `D_ext → 0`, `dispersionRelation` converges to `dispersionRelationSmallDExt`. -/
theorem tendsto_dispersionRelation_zero_dExt (k : ℕ) (muDeath sigma rn rq rp : ℝ) :
    Tendsto (fun dExt ↦ dispersionRelation k dExt muDeath sigma rn rq rp) (𝓝 0)
      (𝓝 (dispersionRelationSmallDExt k muDeath rn rq rp)) := by
  rw [show (fun dExt ↦ dispersionRelation k dExt muDeath sigma rn rq rp) = fun dExt ↦
    (radialFrontVel muDeath rn rq rp / rp) * (((1 - dExt) / (1 + dExt)) * (k : ℝ) - 1) +
      (dExt / (1 + dExt)) * (1 - innerPerturbationTerm k muDeath rn rq rp -
        sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3)) from
    funext fun dExt ↦ dispersionRelation_def k dExt muDeath sigma rn rq rp]
  have hc1 : ContinuousAt (fun dExt : ℝ ↦ (1 - dExt) / (1 + dExt)) 0 :=
    (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
      (by norm_num)
  have hc2 : ContinuousAt (fun dExt : ℝ ↦ dExt / (1 + dExt)) 0 :=
    continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
  have h1 := ((hc1.tendsto.mul_const (k : ℝ)).sub_const 1).const_mul
    (radialFrontVel muDeath rn rq rp / rp)
  have h2 := hc2.tendsto.mul_const (1 - innerPerturbationTerm k muDeath rn rq rp -
    sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3))
  convert h1.add h2 using 2; rw [dispersionRelationSmallDExt_def]; simp

/-- Right-hand limit `D_ext → 0⁺` of `dispersionRelation`. -/
theorem tendsto_dispersionRelation_nhdsGT_zero_dExt (k : ℕ) (muDeath sigma rn rq rp : ℝ) :
    Tendsto (fun dExt ↦ dispersionRelation k dExt muDeath sigma rn rq rp) (𝓝[>] 0)
      (𝓝 (dispersionRelationSmallDExt k muDeath rn rq rp)) :=
  (tendsto_dispersionRelation_zero_dExt k muDeath sigma rn rq rp).mono_left nhdsWithin_le_nhds

/-- During growth (`0 < r_p' / r_p`), every mode `k ≥ 2` is unstable in `D_ext → 0`. -/
theorem dispersionRelationSmallDExt_pos {k : ℕ} (hk : 2 ≤ k) {muDeath rn rq rp : ℝ}
    (hpos : 0 < radialFrontVel muDeath rn rq rp / rp) :
    0 < dispersionRelationSmallDExt k muDeath rn rq rp := by
  rw [dispersionRelationSmallDExt_def]
  exact mul_pos hpos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < k)))

/-- For `k ≥ 2` and `0 < r_p' / r_p`, `dispersionRelation` is positive for small `D_ext > 0`. -/
theorem eventually_dispersionRelation_pos_of_dExt_small {k : ℕ} (hk : 2 ≤ k)
    {muDeath sigma rn rq rp : ℝ} (hpos : 0 < radialFrontVel muDeath rn rq rp / rp) :
    ∀ᶠ dExt in 𝓝[>] 0, 0 < dispersionRelation k dExt muDeath sigma rn rq rp :=
  (tendsto_dispersionRelation_nhdsGT_zero_dExt k muDeath sigma rn rq rp).eventually
    (isOpen_Ioi.mem_nhds (dispersionRelationSmallDExt_pos hk hpos))

end SaffmanTaylorRegimes

/-! ### 2. Growth Phases and Discriminant (`eq:angular_discriminant`,
`eq:stationary_state_instability`) -/

section GrowthPhases

/-- Growth phase discriminant `Δ_θ = r_p' / r_p` (`eq:angular_discriminant`). -/
def growthPhaseDiscriminant (muDeath rn rq rp : ℝ) : ℝ := radialFrontVel muDeath rn rq rp / rp

theorem growthPhaseDiscriminant_def (muDeath rn rq rp : ℝ) :
    growthPhaseDiscriminant muDeath rn rq rp = radialFrontVel muDeath rn rq rp / rp := rfl

/-- `Δ_θ = radialVolumeDeriv μ_death r_n r_q r_p / (2 r_p²)`. -/
theorem growthPhaseDiscriminant_eq_radialVolumeDeriv_div (muDeath rn rq rp : ℝ) :
    growthPhaseDiscriminant muDeath rn rq rp = radialVolumeDeriv muDeath rn rq rp / (2 * rp ^ 2) :=
  by rw [growthPhaseDiscriminant_def, radialFrontVel_eq_radialVolumeDeriv_div]; ring

/-- At a stationary state (`radialVolumeDeriv = 0`), `Δ_θ = 0`. -/
theorem growthPhaseDiscriminant_stationary {muDeath rn rq rp : ℝ}
    (hstat : radialVolumeDeriv muDeath rn rq rp = 0) :
    growthPhaseDiscriminant muDeath rn rq rp = 0 := by
  rw [growthPhaseDiscriminant_def, radialFrontVel_stationary hstat, zero_div]

/-- In initial exponential growth (`r_n = r_q = 0`, `r_p ≠ 0`), `Δ_θ = 1 / 2`. -/
theorem growthPhaseDiscriminant_rn_rq_zero (muDeath : ℝ) {rp : ℝ} (hrp : rp ≠ 0) :
    growthPhaseDiscriminant muDeath 0 0 rp = 1 / 2 := by
  rw [growthPhaseDiscriminant_eq_radialVolumeDeriv_div, radialVolumeDeriv_def]; field_simp [hrp]
  ring

/-- Initial-growth dispersion relation (`r_n = r_q = 0`, `r_p ≠ 0`, `D_ext ≠ -1`, line 1316). -/
theorem dispersionRelation_rn_rq_zero (k : ℕ) {dExt : ℝ} (hdExt : dExt ≠ -1)
    (muDeath sigma : ℝ) {rp : ℝ} (hrp : rp ≠ 0) :
    dispersionRelation k dExt muDeath sigma 0 0 rp = ((1 - dExt) / (2 * (1 + dExt))) *
      ((k : ℝ) - 1) - (dExt / (1 + dExt)) * sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3) := by
  have h1d : 1 + dExt ≠ 0 := fun h ↦ hdExt (by linarith)
  have hvel : radialFrontVel muDeath 0 0 rp / rp = 1 / 2 := by
    rw [← growthPhaseDiscriminant_def, growthPhaseDiscriminant_rn_rq_zero muDeath hrp]
  rw [dispersionRelation_def, hvel, innerPerturbationTerm_rn_rq_zero]; field_simp [h1d]; ring

/-- Zero-surface-tension initial-growth instability (`k ≥ 2`, `D_ext > 0`): `0 < Λ(k) ↔ D_ext < 1`.
-/
theorem dispersionRelation_rn_rq_zero_pos_iff_dExt_lt_one {k : ℕ} (hk : 2 ≤ k) {dExt : ℝ}
    (hdExt : 0 < dExt) (muDeath : ℝ) {rp : ℝ} (hrp : rp ≠ 0) :
    0 < dispersionRelation k dExt muDeath 0 0 0 rp ↔ dExt < 1 := by
  have hk1 : 0 < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
  rw [dispersionRelation_rn_rq_zero k (by linarith) muDeath 0 hrp, mul_zero, zero_mul, sub_zero,
    mul_pos_iff_of_pos_right hk1, div_pos_iff_of_pos_right (by linarith : 0 < 2 * (1 + dExt)),
    sub_pos]

/-- Zero-surface-tension initial-growth stability (`k ≥ 2`, `D_ext > 0`): `Λ(k) < 0 ↔ 1 < D_ext`. -/
theorem dispersionRelation_rn_rq_zero_neg_iff_one_lt_dExt {k : ℕ} (hk : 2 ≤ k) {dExt : ℝ}
    (hdExt : 0 < dExt) (muDeath : ℝ) {rp : ℝ} (hrp : rp ≠ 0) :
    dispersionRelation k dExt muDeath 0 0 0 rp < 0 ↔ 1 < dExt := by
  have hk1 : 0 < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
  rw [dispersionRelation_rn_rq_zero k (by linarith) muDeath 0 hrp, mul_zero, zero_mul, sub_zero,
    mul_neg_iff]
  constructor
  · rintro (⟨-, hkneg⟩ | ⟨hneg, -⟩)
    · linarith
    · rw [div_neg_iff] at hneg; rcases hneg with ⟨-, hden⟩ | ⟨hnum, -⟩ <;> linarith
  · intro hgt; right; exact ⟨div_neg_of_neg_of_pos (sub_neg.mpr hgt) (by linarith), hk1⟩

/-- Stationary explicit dispersion relation (`radialVolumeDeriv μ_death r_n r_q r_p = 0`). -/
theorem dispersionRelation_stationary_eq (k : ℕ) (dExt muDeath sigma rn rq rp : ℝ)
    (hstat : radialVolumeDeriv muDeath rn rq rp = 0) :
    dispersionRelation k dExt muDeath sigma rn rq rp = (dExt / (1 + dExt)) *
      (1 - innerPerturbationTerm k muDeath rn rq rp -
        sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3)) := by
  rw [dispersionRelation_def, radialFrontVel_stationary hstat, zero_div, zero_mul, zero_add]

/-- Stationary large-`D_ext` explicit dispersion relation. -/
theorem dispersionRelationLargeDExt_stationary_eq (k : ℕ) (muDeath sigma rn rq rp : ℝ)
    (hstat : radialVolumeDeriv muDeath rn rq rp = 0) :
    dispersionRelationLargeDExt k muDeath sigma rn rq rp = 1 - innerPerturbationTerm k muDeath rn
      rq rp - sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3) := by
  rw [dispersionRelationLargeDExt_def, radialFrontVel_stationary hstat, zero_div, neg_zero,
    zero_mul, zero_add]

private lemma saffmanTaylor_term_nonpos {k : ℕ} {dExt muDeath rn rq rp : ℝ} (hrp : 0 < rp)
    (hregime : radialVolumeDeriv muDeath rn rq rp = 0 ∨
      (0 ≤ radialFrontVel muDeath rn rq rp ∧ 1 ≤ dExt)) :
    (radialFrontVel muDeath rn rq rp / rp) * (((1 - dExt) / (1 + dExt)) * (k : ℝ) - 1) ≤ 0 := by
  rcases hregime with hstat | ⟨hvel, hd⟩
  · rw [radialFrontVel_stationary hstat, zero_div, zero_mul]
  · have hcoeff : (1 - dExt) / (1 + dExt) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hvel hrp.le)
      (by linarith [mul_nonpos_of_nonpos_of_nonneg hcoeff (Nat.cast_nonneg k)])

/-- **Stationary / near-stationary upper bound (`eq:stationary_state_instability`)**. -/
theorem dispersionRelation_lt_stationary_bound {k : ℕ} (hk : 1 ≤ k)
    {dExt muDeath sigma rn rq rp : ℝ} (hdExt : 0 < dExt) (hmu : 0 ≤ muDeath)
    (hrn : 0 ≤ rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1)
    (hregime : radialVolumeDeriv muDeath rn rq rp = 0 ∨
      (0 ≤ radialFrontVel muDeath rn rq rp ∧ 1 ≤ dExt)) :
    dispersionRelation k dExt muDeath sigma rn rq rp <
      (dExt / (1 + dExt)) * (1 - sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3)) := by
  have hst := saffmanTaylor_term_nonpos (k := k) (hrn.trans_lt (hrnq.trans hrqp)) hregime
  have hinner := innerPerturbationTerm_pos hk hmu hrn hrnq hrqp hrp
  have hd_frac : 0 < dExt / (1 + dExt) := div_pos hdExt (by linarith)
  rw [dispersionRelation_def]; nlinarith

/-- Large-`D_ext` counterpart of `eq:stationary_state_instability` for `0 ≤ r_p'`. -/
theorem dispersionRelationLargeDExt_lt_stationary_bound {k : ℕ} (hk : 1 ≤ k)
    {muDeath sigma rn rq rp : ℝ} (hmu : 0 ≤ muDeath) (hrn : 0 ≤ rn) (hrnq : rn < rq)
    (hrqp : rq < rp) (hrp : rp < 1) (hvel : 0 ≤ radialFrontVel muDeath rn rq rp) :
    dispersionRelationLargeDExt k muDeath sigma rn rq rp <
      1 - sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3) := by
  have h1 := mul_nonneg (div_nonneg hvel (hrn.trans_lt (hrnq.trans hrqp)).le)
    (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
  have hinner := innerPerturbationTerm_pos hk hmu hrn hrnq hrqp hrp
  rw [dispersionRelationLargeDExt_def]; linarith

/-- At stationarity, the difference from `eq:stationary_state_instability` vanishes as `k → ∞`. -/
theorem tendsto_dispersionRelation_sub_stationary_bound (dExt : ℝ) {muDeath : ℝ}
    (hmu : 0 ≤ muDeath) (sigma : ℝ) {rn rq rp : ℝ} (hrn : 0 ≤ rn) (hrnq : rn < rq)
    (hrqp : rq < rp) (hrp : rp < 1) (hstat : radialVolumeDeriv muDeath rn rq rp = 0) :
    Tendsto (fun k ↦ dispersionRelation k dExt muDeath sigma rn rq rp -
        (dExt / (1 + dExt)) * (1 - sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3)))
      atTop (𝓝 0) := by
  have heq : (fun k ↦ dispersionRelation k dExt muDeath sigma rn rq rp - (dExt / (1 + dExt)) *
      (1 - sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3))) =
      fun k ↦ -(dExt / (1 + dExt)) * innerPerturbationTerm k muDeath rn rq rp := by
    ext k; rw [dispersionRelation_stationary_eq k dExt muDeath sigma rn rq rp hstat]; ring
  rw [heq]; simpa using (tendsto_innerPerturbationTerm_atTop hmu hrn hrnq hrqp hrp).const_mul
    (-(dExt / (1 + dExt)))

/-- Large-`D_ext` necessity of positive surface tension at stationarity (`σ ≤ 0`). -/
theorem exists_dispersionRelationLargeDExt_pos_of_sigma_nonpos {muDeath sigma rn rq rp : ℝ}
    (hmu : 0 ≤ muDeath) (hrn : 0 ≤ rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1)
    (hstat : radialVolumeDeriv muDeath rn rq rp = 0) (hsigma : sigma ≤ 0) :
    ∃ K : ℕ, ∀ k ≥ K, 0 < dispersionRelationLargeDExt k muDeath sigma rn rq rp := by
  have hev := (tendsto_innerPerturbationTerm_atTop hmu hrn hrnq hrqp hrp).eventually
    (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1))
  rcases eventually_atTop.mp (hev.and (eventually_ge_atTop 1)) with ⟨K, hK⟩
  refine ⟨K, fun k hk ↦ ?_⟩; rcases hK k hk with ⟨hinner_lt, hk1⟩
  have hk_sq : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have hst := mul_nonneg (neg_nonneg.mpr hsigma) (div_nonneg (mul_nonneg (Nat.cast_nonneg k)
    hk_sq) (pow_pos (hrn.trans_lt (hrnq.trans hrqp)) 3).le)
  rw [dispersionRelationLargeDExt_stationary_eq k muDeath sigma rn rq rp hstat]; linarith

/-- **Necessity of positive surface tension at stationarity**: if `σ ≤ 0` and `0 < D_ext`, all
sufficiently high modes `k` satisfy `0 < Λ(k)`. -/
theorem exists_dispersionRelation_pos_of_sigma_nonpos {dExt muDeath sigma rn rq rp : ℝ}
    (hdExt : 0 < dExt) (hmu : 0 ≤ muDeath) (hrn : 0 ≤ rn) (hrnq : rn < rq) (hrqp : rq < rp)
    (hrp : rp < 1) (hstat : radialVolumeDeriv muDeath rn rq rp = 0) (hsigma : sigma ≤ 0) :
    ∃ K : ℕ, ∀ k ≥ K, 0 < dispersionRelation k dExt muDeath sigma rn rq rp := by
  obtain ⟨K, hK⟩ := exists_dispersionRelationLargeDExt_pos_of_sigma_nonpos
    hmu hrn hrnq hrqp hrp hstat hsigma
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [dispersionRelation_stationary_eq k dExt muDeath sigma rn rq rp hstat,
    ← dispersionRelationLargeDExt_stationary_eq k muDeath sigma rn rq rp hstat]
  exact mul_pos (div_pos hdExt (by linarith)) (hK k hk)

end GrowthPhases

/-! ### 3. Surface Tension and Stationarity (`eq:surface_tension_stable_k`) -/

section SurfaceTensionStationarity

/-- Stationary stabilization surface-tension threshold `σ_{stable, k}`
(`eq:surface_tension_stable_k`). -/
def sigmaStable (k : ℕ) (muDeath rn rq rp : ℝ) : ℝ :=
  (rp ^ 3 / ((k : ℝ) * ((k : ℝ) ^ 2 - 1))) * (1 - innerPerturbationTerm k muDeath rn rq rp)

theorem sigmaStable_def (k : ℕ) (muDeath rn rq rp : ℝ) :
    sigmaStable k muDeath rn rq rp =
      (rp ^ 3 / ((k : ℝ) * ((k : ℝ) ^ 2 - 1))) * (1 - innerPerturbationTerm k muDeath rn rq rp) :=
  rfl

private lemma mode_cubic_ge_six {k : ℕ} (hk : 2 ≤ k) : (6 : ℝ) ≤ (k : ℝ) * ((k : ℝ) ^ 2 - 1) := by
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hprod : 0 ≤ (k - 2 : ℝ) * ((k : ℝ) ^ 2 + 2 * (k : ℝ) + 3) := by positivity
  linarith

private lemma one_le_sigma_mul_cubic {k : ℕ} (hk : 2 ≤ k) {rp sigma : ℝ} (hrp : 0 < rp)
    (hsigma : rp ^ 3 / 6 ≤ sigma) : 1 ≤ sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3) := by
  have h1 := (div_le_div_of_nonneg_left (pow_pos hrp 3).le (by norm_num)
    (mode_cubic_ge_six hk)).trans hsigma
  have hc_pos := div_pos
    (by linarith [mode_cubic_ge_six hk] : (0 : ℝ) < (k : ℝ) * ((k : ℝ) ^ 2 - 1)) (pow_pos hrp 3)
  rw [← div_le_iff₀ hc_pos, one_div, inv_div]; exact h1

/-- At stationarity (`2 ≤ k`, `0 < r_p`), `dispersionRelationLargeDExt ≤ 0 ↔ σ_{stable, k} ≤ σ`. -/
theorem dispersionRelationLargeDExt_stationary_le_zero_iff {k : ℕ} (hk : 2 ≤ k)
    (muDeath sigma rn rq : ℝ) {rp : ℝ} (hrp : 0 < rp)
    (hstat : radialVolumeDeriv muDeath rn rq rp = 0) :
    dispersionRelationLargeDExt k muDeath sigma rn rq rp ≤ 0 ↔
      sigmaStable k muDeath rn rq rp ≤ sigma := by
  have hc_pos : 0 < (k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3 :=
    div_pos (by linarith [mode_cubic_ge_six hk]) (pow_pos hrp 3)
  rw [dispersionRelationLargeDExt_stationary_eq k muDeath sigma rn rq rp hstat, sigmaStable_def,
    sub_nonpos, ← div_le_iff₀ hc_pos, div_eq_mul_inv, inv_div, mul_comm]

/-- At stationarity (`2 ≤ k`, `0 < r_p`), `dispersionRelationLargeDExt < 0 ↔ σ_{stable, k} < σ`. -/
theorem dispersionRelationLargeDExt_stationary_lt_zero_iff {k : ℕ} (hk : 2 ≤ k)
    (muDeath sigma rn rq : ℝ) {rp : ℝ} (hrp : 0 < rp)
    (hstat : radialVolumeDeriv muDeath rn rq rp = 0) :
    dispersionRelationLargeDExt k muDeath sigma rn rq rp < 0 ↔
      sigmaStable k muDeath rn rq rp < sigma := by
  have hc_pos : 0 < (k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3 :=
    div_pos (by linarith [mode_cubic_ge_six hk]) (pow_pos hrp 3)
  rw [dispersionRelationLargeDExt_stationary_eq k muDeath sigma rn rq rp hstat, sigmaStable_def,
    sub_lt_zero, ← div_lt_iff₀ hc_pos, div_eq_mul_inv, inv_div, mul_comm]

/-- At stationarity (`2 ≤ k`, `0 < D_ext`, `0 < r_p`), `dispersionRelation ≤ 0 ↔ σ_{stable, k} ≤ σ`.
-/
theorem dispersionRelation_stationary_le_zero_iff {k : ℕ} (hk : 2 ≤ k) {dExt : ℝ}
    (hdExt : 0 < dExt) (muDeath sigma rn rq : ℝ) {rp : ℝ} (hrp : 0 < rp)
    (hstat : radialVolumeDeriv muDeath rn rq rp = 0) :
    dispersionRelation k dExt muDeath sigma rn rq rp ≤ 0 ↔
      sigmaStable k muDeath rn rq rp ≤ sigma := by
  have hd_frac : 0 < dExt / (1 + dExt) := div_pos hdExt (by linarith)
  rw [dispersionRelation_stationary_eq k dExt muDeath sigma rn rq rp hstat,
    ← dispersionRelationLargeDExt_stationary_eq k muDeath sigma rn rq rp hstat,
    ← dispersionRelationLargeDExt_stationary_le_zero_iff hk muDeath sigma rn rq hrp hstat]
  exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hd_frac, mul_nonpos_of_nonneg_of_nonpos hd_frac.le⟩

/-- At stationarity (`2 ≤ k`, `0 < D_ext`, `0 < r_p`), `dispersionRelation < 0 ↔ σ_{stable, k} < σ`.
-/
theorem dispersionRelation_stationary_lt_zero_iff {k : ℕ} (hk : 2 ≤ k) {dExt : ℝ}
    (hdExt : 0 < dExt) (muDeath sigma rn rq : ℝ) {rp : ℝ} (hrp : 0 < rp)
    (hstat : radialVolumeDeriv muDeath rn rq rp = 0) :
    dispersionRelation k dExt muDeath sigma rn rq rp < 0 ↔
      sigmaStable k muDeath rn rq rp < sigma := by
  have hd_frac : 0 < dExt / (1 + dExt) := div_pos hdExt (by linarith)
  rw [dispersionRelation_stationary_eq k dExt muDeath sigma rn rq rp hstat,
    ← dispersionRelationLargeDExt_stationary_eq k muDeath sigma rn rq rp hstat,
    ← dispersionRelationLargeDExt_stationary_lt_zero_iff hk muDeath sigma rn rq hrp hstat]
  exact ⟨fun h ↦ by nlinarith, mul_neg_of_pos_of_neg hd_frac⟩

/-- In `D_ext → +∞` during growth (`0 ≤ r_p'`), the stationary state `Δ_θ = 0` is least stable. -/
theorem dispersionRelationLargeDExt_le_stationary (k : ℕ) (muDeath sigma rn rq : ℝ)
    {rp : ℝ} (hrp : 0 < rp) (hvel : 0 ≤ radialFrontVel muDeath rn rq rp) :
    dispersionRelationLargeDExt k muDeath sigma rn rq rp ≤ 1 - innerPerturbationTerm k muDeath rn rq
      rp - sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3) := by
  have h1 := mul_nonneg (div_nonneg hvel hrp.le) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
  rw [dispersionRelationLargeDExt_def]; linarith

/-- Surface tension bound `σ_{stable, k} ≤ r_p³ / (k (k² - 1))` (`eq:surface_tension_stable_k`). -/
theorem sigmaStable_le (k : ℕ) {muDeath rn rq rp : ℝ} (hmu : 0 ≤ muDeath)
    (hrn : 0 ≤ rn) (hrnq : rn ≤ rq) (hrqp : rq ≤ rp) (hrp : rp < 1) :
    sigmaStable k muDeath rn rq rp ≤ rp ^ 3 / ((k : ℝ) * ((k : ℝ) ^ 2 - 1)) := by
  have hk_nn : 0 ≤ (k : ℝ) * ((k : ℝ) ^ 2 - 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact mul_nonneg (Nat.cast_nonneg k) (by nlinarith)
  have hcoeff_nn := div_nonneg (pow_nonneg (hrn.trans (hrnq.trans hrqp)) 3) hk_nn
  have hinner := innerPerturbationTerm_nonneg k hmu hrn hrnq hrqp hrp; rw [sigmaStable_def]
  exact mul_le_of_le_one_right hcoeff_nn (by linarith)

/-- Strict surface tension bound `σ_{stable, k} < r_p³ / (k (k² - 1))`. -/
theorem sigmaStable_lt {k : ℕ} (hk : 2 ≤ k) {muDeath rn rq rp : ℝ} (hmu : 0 ≤ muDeath)
    (hrn : 0 ≤ rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1) :
    sigmaStable k muDeath rn rq rp < rp ^ 3 / ((k : ℝ) * ((k : ℝ) ^ 2 - 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) ^ 2 - 1) := by linarith [mode_cubic_ge_six hk]
  have hcoeff_pos := div_pos (pow_pos (hrn.trans_lt (hrnq.trans hrqp)) 3) hk_pos
  have hinner := innerPerturbationTerm_pos (Nat.le_of_lt hk) hmu hrn hrnq hrqp hrp
  rw [sigmaStable_def]; exact mul_lt_of_lt_one_right hcoeff_pos (by linarith)

/-- Uniform bound `σ_{stable, k} ≤ r_p³ / 6` across all modes `k ≥ 2`. -/
theorem sigmaStable_le_rp_cubed_div_six {k : ℕ} (hk : 2 ≤ k) {muDeath rn rq rp : ℝ}
    (hmu : 0 ≤ muDeath) (hrn : 0 ≤ rn) (hrnq : rn ≤ rq) (hrqp : rq ≤ rp) (hrp : rp < 1) :
    sigmaStable k muDeath rn rq rp ≤ rp ^ 3 / 6 :=
  (sigmaStable_le k hmu hrn hrnq hrqp hrp).trans (div_le_div_of_nonneg_left
    (pow_nonneg (hrn.trans (hrnq.trans hrqp)) 3) (by norm_num) (mode_cubic_ge_six hk))

/-- Strict uniform bound `σ_{stable, k} < r_p³ / 6` across all modes `k ≥ 2`. -/
theorem sigmaStable_lt_rp_cubed_div_six {k : ℕ} (hk : 2 ≤ k) {muDeath rn rq rp : ℝ}
    (hmu : 0 ≤ muDeath) (hrn : 0 ≤ rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1) :
    sigmaStable k muDeath rn rq rp < rp ^ 3 / 6 :=
  (sigmaStable_lt hk hmu hrn hrnq hrqp hrp).trans_le (div_le_div_of_nonneg_left
    (pow_nonneg (hrn.trans (hrnq.trans hrqp).le) 3) (by norm_num) (mode_cubic_ge_six hk))

/-- Ratio `σ_{stable, k} / (r_p³ / (k (k² - 1))) → 1` as `k → ∞` (`main.tex` lines 1363–1365). -/
theorem tendsto_sigmaStable_div_upper {muDeath rn rq rp : ℝ} (hmu : 0 ≤ muDeath)
    (hrn : 0 ≤ rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1) :
    Tendsto (fun k ↦ sigmaStable k muDeath rn rq rp / (rp ^ 3 / ((k : ℝ) * ((k : ℝ) ^ 2 - 1))))
      atTop (𝓝 1) := by
  have hrp_pos := hrn.trans_lt (hrnq.trans hrqp)
  have hev : (fun k ↦ sigmaStable k muDeath rn rq rp / (rp ^ 3 / ((k : ℝ) * ((k : ℝ) ^ 2 - 1))))
      =ᶠ[atTop] fun k ↦ 1 - innerPerturbationTerm k muDeath rn rq rp := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_cub : (k : ℝ) * ((k : ℝ) ^ 2 - 1) ≠ 0 := by linarith [mode_cubic_ge_six hk]
    rw [sigmaStable_def]; field_simp [hrp_pos.ne', right_ne_zero_of_mul hk_cub]
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.sub (tendsto_innerPerturbationTerm_atTop hmu hrn hrnq hrqp hrp)

/-- **Universal mode stabilization above `r_p³ / 6`** (`k ≥ 2`, `0 < D_ext`). -/
theorem dispersionRelation_neg_of_rp_cubed_div_six_le {k : ℕ} (hk : 2 ≤ k)
    {dExt muDeath sigma rn rq rp : ℝ} (hdExt : 0 < dExt) (hmu : 0 ≤ muDeath)
    (hrn : 0 ≤ rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1)
    (hregime : radialVolumeDeriv muDeath rn rq rp = 0 ∨
      (0 ≤ radialFrontVel muDeath rn rq rp ∧ 1 ≤ dExt)) (hsigma : rp ^ 3 / 6 ≤ sigma) :
    dispersionRelation k dExt muDeath sigma rn rq rp < 0 := by
  have hbd := dispersionRelation_lt_stationary_bound (k := k) (Nat.le_of_lt hk) (sigma := sigma)
    hdExt hmu hrn hrnq hrqp hrp hregime
  have hcub := one_le_sigma_mul_cubic hk (hrn.trans_lt (hrnq.trans hrqp)) hsigma
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (div_pos hdExt (by linarith : 0 < 1 + dExt)).le
    (by linarith : 1 - sigma * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3) ≤ 0)
  linarith

/-- Large-`D_ext` universal mode stabilization above `r_p³ / 6` for `k ≥ 2`, `0 ≤ r_p'`. -/
theorem dispersionRelationLargeDExt_neg_of_rp_cubed_div_six_le {k : ℕ} (hk : 2 ≤ k)
    {muDeath sigma rn rq rp : ℝ} (hmu : 0 ≤ muDeath) (hrn : 0 ≤ rn) (hrnq : rn < rq)
    (hrqp : rq < rp) (hrp : rp < 1) (hvel : 0 ≤ radialFrontVel muDeath rn rq rp)
    (hsigma : rp ^ 3 / 6 ≤ sigma) : dispersionRelationLargeDExt k muDeath sigma rn rq rp < 0 := by
  have hbd := dispersionRelationLargeDExt_lt_stationary_bound (k := k) (Nat.le_of_lt hk)
    (sigma := sigma) hmu hrn hrnq hrqp hrp hvel
  have hcub := one_le_sigma_mul_cubic hk (hrn.trans_lt (hrnq.trans hrqp)) hsigma; linarith

end SurfaceTensionStationarity

/-! ### 4. Creeping Instability (`k = 1`, `eq:creeping_instability`) -/

section CreepingInstability

/-- Mode `k = 1` creeping growth rate (`eq:creeping_instability`). -/
def creepingGrowthRate (dExt muDeath rn rq rp : ℝ) : ℝ :=
  (dExt / (1 + dExt)) * ((muDeath * rn ^ 2 + rq ^ 2) / rp ^ 2) *
    ((rp ^ 2 - rn ^ 2) / (1 - rn ^ 2))

theorem creepingGrowthRate_def (dExt muDeath rn rq rp : ℝ) :
    creepingGrowthRate dExt muDeath rn rq rp =
      (dExt / (1 + dExt)) * ((muDeath * rn ^ 2 + rq ^ 2) / rp ^ 2) *
        ((rp ^ 2 - rn ^ 2) / (1 - rn ^ 2)) := rfl

/-- Exact mode `k = 1` dispersion identity (`eq:creeping_instability`), independent of `σ`. -/
theorem dispersionRelation_one {dExt : ℝ} (hdExt : dExt ≠ -1) (muDeath sigma : ℝ)
    {rn rq rp : ℝ} (hrp : 0 < rp) (hrn1 : rn ^ 2 ≠ 1) (hrnq : rn ^ 2 ≠ rq ^ 2) :
    dispersionRelation 1 dExt muDeath sigma rn rq rp =
      creepingGrowthRate dExt muDeath rn rq rp := by
  have h1d : 1 + dExt ≠ 0 := fun h ↦ hdExt (by linarith)
  have h1rn : 1 - rn ^ 2 ≠ 0 := sub_ne_zero.mpr hrn1.symm
  rw [dispersionRelation_def, radialFrontVel_def, innerPerturbationTerm_one muDeath hrnq,
    creepingGrowthRate_def]
  simp only [Nat.cast_one, one_pow, sub_self, zero_div, mul_zero, sub_zero, mul_one]
  field_simp [h1d, hrp.ne', h1rn]; ring

/-- Large-`D_ext` limit of mode `k = 1` creeping growth rate (`main.tex` line 1378). -/
theorem dispersionRelationLargeDExt_one (muDeath sigma : ℝ) {rn rq rp : ℝ}
    (hrp : 0 < rp) (hrn1 : rn ^ 2 ≠ 1) (hrnq : rn ^ 2 ≠ rq ^ 2) :
    dispersionRelationLargeDExt 1 muDeath sigma rn rq rp =
      ((muDeath * rn ^ 2 + rq ^ 2) / rp ^ 2) * ((rp ^ 2 - rn ^ 2) / (1 - rn ^ 2)) := by
  have h1rn : 1 - rn ^ 2 ≠ 0 := sub_ne_zero.mpr hrn1.symm
  rw [dispersionRelationLargeDExt_def, radialFrontVel_def, innerPerturbationTerm_one muDeath hrnq]
  simp only [Nat.cast_one, one_pow, sub_self, zero_div, mul_zero, sub_zero]
  field_simp [hrp.ne', h1rn]; ring

/-- Nonnegativity of mode `k = 1` creeping growth rate (`0 ≤ D_ext`, `0 ≤ r_n < r_q ≤ r_p < 1`). -/
theorem dispersionRelation_one_nonneg {dExt muDeath : ℝ} (hdExt : 0 ≤ dExt) (hmu : 0 ≤ muDeath)
    (sigma : ℝ) {rn rq rp : ℝ} (hrn : 0 ≤ rn) (hrnq : rn < rq) (hrqp : rq ≤ rp) (hrp : rp < 1) :
    0 ≤ dispersionRelation 1 dExt muDeath sigma rn rq rp := by
  have hrp_pos := hrn.trans_lt (hrnq.trans_le hrqp); have hrn_lt1 := hrnq.trans (hrqp.trans_lt hrp)
  rw [dispersionRelation_one (by linarith) muDeath sigma hrp_pos (by nlinarith) (by nlinarith),
    creepingGrowthRate_def]
  exact mul_nonneg (mul_nonneg (div_nonneg hdExt (by linarith)) (div_nonneg (by positivity)
    (sq_nonneg rp))) (div_nonneg (by nlinarith) (by nlinarith))

/-- Strict positivity of mode `k = 1` creeping growth rate (`0 < D_ext`, `0 ≤ r_n < r_q < r_p < 1`).
-/
theorem dispersionRelation_one_pos {dExt muDeath : ℝ} (hdExt : 0 < dExt) (hmu : 0 ≤ muDeath)
    (sigma : ℝ) {rn rq rp : ℝ} (hrn : 0 ≤ rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1) :
    0 < dispersionRelation 1 dExt muDeath sigma rn rq rp := by
  have hrq_pos := hrn.trans_lt hrnq; have hrp_pos := hrq_pos.trans hrqp
  have hrn_lt1 := hrnq.trans (hrqp.trans hrp)
  rw [dispersionRelation_one (by linarith) muDeath sigma hrp_pos (by nlinarith) (by nlinarith),
    creepingGrowthRate_def]
  have hnum : 0 < muDeath * rn ^ 2 + rq ^ 2 := by
    have : 0 ≤ muDeath * rn ^ 2 := by positivity
    linarith [sq_pos_of_pos hrq_pos]
  exact mul_pos (mul_pos (div_pos hdExt (by linarith)) (div_pos hnum (sq_pos_of_pos hrp_pos)))
    (div_pos (by nlinarith) (by nlinarith))

/-- Increasing `D_ext` strictly increases `creepingGrowthRate` on `Ioi 0`, contrasting with
`saffmanTaylor_coeff_strictAntiOn` (`main.tex` lines 1384–1388). -/
theorem strictMonoOn_creepingGrowthRate_dExt {muDeath rn rq rp : ℝ}
    (hnum : 0 < muDeath * rn ^ 2 + rq ^ 2) (hrn : 0 ≤ rn) (hrnp : rn < rp) (hrp : rp < 1) :
    StrictMonoOn (fun dExt ↦ creepingGrowthRate dExt muDeath rn rq rp) (Ioi 0) := by
  have hrp_pos := hrn.trans_lt hrnp; have hrn_lt1 := hrnp.trans hrp
  have hconst_pos := mul_pos (div_pos hnum (sq_pos_of_pos hrp_pos))
    (div_pos (by nlinarith : 0 < rp ^ 2 - rn ^ 2) (by nlinarith : 0 < 1 - rn ^ 2))
  intro d1 hd1 d2 hd2 hlt
  have h1d1 : 0 < 1 + d1 := by linarith [mem_Ioi.mp hd1]
  have h1d2 : 0 < 1 + d2 := by linarith [mem_Ioi.mp hd2]
  have hfrac_lt : d1 / (1 + d1) < d2 / (1 + d2) := by
    rw [← sub_pos, show d2 / (1 + d2) - d1 / (1 + d1) = (d2 - d1) / ((1 + d1) * (1 + d2)) by
      field_simp [h1d1.ne', h1d2.ne']; ring]; exact div_pos (sub_pos.mpr hlt) (mul_pos h1d1 h1d2)
  dsimp only; rw [creepingGrowthRate_def, creepingGrowthRate_def, mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_right hfrac_lt hconst_pos

/-- As `D_ext → +∞`, `creepingGrowthRate` approaches the limiting creeping rate. -/
theorem tendsto_creepingGrowthRate_atTop_dExt (muDeath rn rq rp : ℝ) :
    Tendsto (fun dExt ↦ creepingGrowthRate dExt muDeath rn rq rp) atTop
      (𝓝 (((muDeath * rn ^ 2 + rq ^ 2) / rp ^ 2) * ((rp ^ 2 - rn ^ 2) / (1 - rn ^ 2)))) := by
  rw [show (fun dExt ↦ creepingGrowthRate dExt muDeath rn rq rp) = fun dExt ↦ (dExt / (1 + dExt)) *
    (((muDeath * rn ^ 2 + rq ^ 2) / rp ^ 2) * ((rp ^ 2 - rn ^ 2) / (1 - rn ^ 2))) from
    funext fun dExt ↦ by rw [creepingGrowthRate_def, mul_assoc]]
  simpa using tendsto_dExt_div_one_add_atTop.mul_const
    (((muDeath * rn ^ 2 + rq ^ 2) / rp ^ 2) * ((rp ^ 2 - rn ^ 2) / (1 - rn ^ 2)))

/-- As `D_ext → 0`, `creepingGrowthRate` vanishes. -/
theorem tendsto_creepingGrowthRate_zero_dExt (muDeath rn rq rp : ℝ) :
    Tendsto (fun dExt ↦ creepingGrowthRate dExt muDeath rn rq rp) (𝓝 0) (𝓝 0) := by
  have hc : ContinuousAt (fun dExt : ℝ ↦ dExt / (1 + dExt)) 0 :=
    continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
  rw [show (fun dExt ↦ creepingGrowthRate dExt muDeath rn rq rp) = fun dExt ↦ (dExt / (1 + dExt)) *
    (((muDeath * rn ^ 2 + rq ^ 2) / rp ^ 2) * ((rp ^ 2 - rn ^ 2) / (1 - rn ^ 2))) from
    funext fun dExt ↦ by rw [creepingGrowthRate_def, mul_assoc]]
  simpa using hc.tendsto.mul_const
    (((muDeath * rn ^ 2 + rq ^ 2) / rp ^ 2) * ((rp ^ 2 - rn ^ 2) / (1 - rn ^ 2)))

end CreepingInstability

/-! ### 5. Section 4.1 Stability Threshold Witnesses -/

section Section41Witnesses

/-- At `standardStationaryRadii = (1/8, 1/4, 1/3)`, `r_p³ / 6 = 1 / 162`. -/
theorem standardStationaryRadii_rp_cubed_div_six :
    standardStationaryRadii.2.2 ^ 3 / 6 = (1 / 162 : ℝ) := by
  rw [standardStationaryRadii_def]; norm_num

/-- At `standardStationaryRadii` (`μ_death = 28/9`), `σ ≥ 1 / 162` stabilizes all modes `k ≥ 2`. -/
theorem standardStationary_all_modes_stable_of_sigma_ge {dExt sigma : ℝ} (hdExt : 0 < dExt)
    (hsigma : 1 / 162 ≤ sigma) {k : ℕ} (hk : 2 ≤ k) :
    dispersionRelation k dExt standardStationaryParams.muDeath sigma
        standardStationaryRadii.1 standardStationaryRadii.2.1 standardStationaryRadii.2.2 < 0 ∧
      dispersionRelationLargeDExt k standardStationaryParams.muDeath sigma
        standardStationaryRadii.1 standardStationaryRadii.2.1 standardStationaryRadii.2.2 < 0 := by
  have hstat := standardStationaryRadii_stationary
  have hmu := standardStationaryParams_isPositive.muDeath_nonneg
  have hrad : (0 : ℝ) ≤ standardStationaryRadii.1 ∧
      standardStationaryRadii.1 < standardStationaryRadii.2.1 ∧
      standardStationaryRadii.2.1 < standardStationaryRadii.2.2 ∧
      standardStationaryRadii.2.2 < 1 := by rw [standardStationaryRadii_def]; norm_num
  have hsig : standardStationaryRadii.2.2 ^ 3 / 6 ≤ sigma := by
    rw [standardStationaryRadii_rp_cubed_div_six]; exact hsigma
  exact ⟨dispersionRelation_neg_of_rp_cubed_div_six_le hk hdExt hmu hrad.1 hrad.2.1 hrad.2.2.1
      hrad.2.2.2 (Or.inl hstat) hsig,
    dispersionRelationLargeDExt_neg_of_rp_cubed_div_six_le hk hmu hrad.1 hrad.2.1 hrad.2.2.1
      hrad.2.2.2 (radialFrontVel_stationary hstat).ge hsig⟩

/-- At `standardStationaryParams` (`σ = 1/500`, `D_ext = 1`, `μ_death = 28/9`), mode `k = 2` is
unstable while every mode `k ≥ 3` is strictly stabilized. -/
theorem standardStationary_mode_two_unstable_and_ge_three_stable :
    (0 < dispersionRelation 2 standardStationaryParams.dExt standardStationaryParams.muDeath
        standardStationaryParams.sigma standardStationaryRadii.1
        standardStationaryRadii.2.1 standardStationaryRadii.2.2 ∧
      0 < dispersionRelationLargeDExt 2 standardStationaryParams.muDeath
        standardStationaryParams.sigma standardStationaryRadii.1
        standardStationaryRadii.2.1 standardStationaryRadii.2.2) ∧
    (∀ k ≥ 3, dispersionRelation k standardStationaryParams.dExt standardStationaryParams.muDeath
        standardStationaryParams.sigma standardStationaryRadii.1
        standardStationaryRadii.2.1 standardStationaryRadii.2.2 < 0 ∧
      dispersionRelationLargeDExt k standardStationaryParams.muDeath
        standardStationaryParams.sigma standardStationaryRadii.1
        standardStationaryRadii.2.1 standardStationaryRadii.2.2 < 0) := by
  have hstat := standardStationaryRadii_stationary
  have hmu := standardStationaryParams_isPositive.muDeath_nonneg
  have hd := standardStationaryParams_dExt; have hs := standardStationaryParams_sigma
  have hmud := standardStationaryParams_muDeath; have hr := standardStationaryRadii_def
  have hinner2 : innerPerturbationTerm 2 (28 / 9) (1 / 8) (1 / 4) (1 / 3) ≤ 387 / 1024 := by
    have hbd := innerPerturbationTerm_le_upper (k := 2) (by decide) (muDeath := 28 / 9)
      (rn := 1 / 8) (rq := 1 / 4) (rp := 1 / 3) (thetaN := 9 / 64) (thetaQ := 9 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    linarith
  have hlt0_ge3 : ∀ k : ℕ, 3 ≤ k → 1 - standardStationaryParams.sigma *
      ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / standardStationaryRadii.2.2 ^ 3) < 0 := fun k hk ↦ by
    have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hp : 0 ≤ ((k : ℝ) - 3) * ((k : ℝ) ^ 2 + 3 * (k : ℝ) + 8) := by positivity
    rw [hr, hs]; dsimp only
    have h1 : (1 / 500 : ℝ) * (24 / (1 / 3 : ℝ) ^ 3) ≤ (1 / 500 : ℝ) *
      ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / (1 / 3 : ℝ) ^ 3) := by gcongr; linarith
    have h2 : (1 : ℝ) < (1 / 500 : ℝ) * (24 / (1 / 3 : ℝ) ^ 3) := by norm_num
    linarith
  refine ⟨⟨?_, ?_⟩, fun k hk ↦ ⟨?_, ?_⟩⟩
  · rw [dispersionRelation_stationary_eq 2 _ _ _ _ _ _ hstat, hr, hd, hs, hmud]; norm_num at *
    linarith
  · rw [dispersionRelationLargeDExt_stationary_eq 2 _ _ _ _ _ hstat, hr, hs, hmud]; norm_num at *
    linarith
  · have hbd := dispersionRelation_lt_stationary_bound (k := k) (by omega)
      (dExt := standardStationaryParams.dExt) (sigma := standardStationaryParams.sigma)
      standardStationaryParams_isPositive.dExt_pos hmu (by rw [hr]; norm_num)
      (by rw [hr]; norm_num) (by rw [hr]; norm_num) (by rw [hr]; norm_num) (Or.inl hstat)
    exact hbd.trans (mul_neg_of_pos_of_neg (by rw [hd]; norm_num) (hlt0_ge3 k hk))
  · exact (dispersionRelationLargeDExt_lt_stationary_bound (k := k) (by omega)
      (sigma := standardStationaryParams.sigma) hmu (by rw [hr]; norm_num) (by rw [hr]; norm_num)
      (by rw [hr]; norm_num) (by rw [hr]; norm_num)
      (radialFrontVel_stationary hstat).ge).trans (hlt0_ge3 k hk)

/-- At `standardStationaryRadii`, when `σ ≤ 0` (e.g. `σ = 0`), high modes become unstable. -/
theorem standardStationary_high_modes_unstable_of_sigma_nonpos {dExt sigma : ℝ}
    (hdExt : 0 < dExt) (hsigma : sigma ≤ 0) :
    ∃ K : ℕ, ∀ k ≥ K,
      0 < dispersionRelation k dExt standardStationaryParams.muDeath sigma
        standardStationaryRadii.1 standardStationaryRadii.2.1 standardStationaryRadii.2.2 ∧
      0 < dispersionRelationLargeDExt k standardStationaryParams.muDeath sigma
        standardStationaryRadii.1 standardStationaryRadii.2.1 standardStationaryRadii.2.2 := by
  have hstat := standardStationaryRadii_stationary; have hr := standardStationaryRadii_def
  obtain ⟨K, hK⟩ := exists_dispersionRelationLargeDExt_pos_of_sigma_nonpos
    standardStationaryParams_isPositive.muDeath_nonneg (by rw [hr]; norm_num)
    (by rw [hr]; norm_num) (by rw [hr]; norm_num) (by rw [hr]; norm_num) hstat hsigma
  refine ⟨K, fun k hk ↦ ⟨?_, hK k hk⟩⟩
  rw [dispersionRelation_stationary_eq k dExt _ sigma _ _ _ hstat,
    ← dispersionRelationLargeDExt_stationary_eq k _ sigma _ _ _ hstat]
  exact mul_pos (div_pos hdExt (by linarith)) (hK k hk)

/-- At `standardStationaryRadii`, mode `k = 1` has positive creeping growth rate for `D_ext > 0`. -/
theorem standardStationary_creeping_pos {dExt : ℝ} (hdExt : 0 < dExt) (sigma : ℝ) :
    dispersionRelation 1 dExt standardStationaryParams.muDeath sigma
        standardStationaryRadii.1 standardStationaryRadii.2.1 standardStationaryRadii.2.2 =
      (dExt / (1 + dExt)) * (55 / 567) ∧
    0 < dispersionRelation 1 dExt standardStationaryParams.muDeath sigma
        standardStationaryRadii.1 standardStationaryRadii.2.1 standardStationaryRadii.2.2 := by
  have hr := standardStationaryRadii_def; have hmud := standardStationaryParams_muDeath
  have hpos : 0 < dispersionRelation 1 dExt standardStationaryParams.muDeath sigma
      standardStationaryRadii.1 standardStationaryRadii.2.1 standardStationaryRadii.2.2 := by
    rw [hr]; exact dispersionRelation_one_pos hdExt
      standardStationaryParams_isPositive.muDeath_nonneg sigma
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : dispersionRelation 1 dExt standardStationaryParams.muDeath sigma
      standardStationaryRadii.1 standardStationaryRadii.2.1 standardStationaryRadii.2.2 =
      (dExt / (1 + dExt)) * (55 / 567) := by
    rw [dispersionRelation_one (by linarith) _ sigma (by rw [hr]; norm_num) (by rw [hr]; norm_num)
      (by rw [hr]; norm_num), creepingGrowthRate_def, hr, hmud]; ring
  exact ⟨heq, hpos⟩

private def t41G (u : ℝ) : ℝ := u - 1 - Real.log u
private def t41RnSq (u : ℝ) : ℝ := (4 / 115 : ℝ) / t41G u
private def t41RpSq (u : ℝ) : ℝ := (u + 27 / 20) * t41RnSq u
private def t41Phi (u : ℝ) : ℝ := -t41RpSq u * Real.log (t41RpSq u) +
  t41RnSq u * Real.log (t41RnSq u) - t41RnSq u + t41RpSq u - 28 / 115

private lemma log_div_bounds {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    Real.log q + (1 - q / x) ≤ Real.log x ∧ Real.log x ≤ Real.log q + (x / q - 1) :=
  ⟨by have h := Real.log_le_sub_one_of_pos (div_pos hq hx); rw [Real.log_div hq.ne' hx.ne'] at h
      linarith,
   by have h := Real.log_le_sub_one_of_pos (div_pos hx hq); rw [Real.log_div hx.ne' hq.ne'] at h
      linarith⟩

private lemma t41G_pos {u : ℝ} (hu : 1 < u) : 0 < t41G u := by
  have hlt := Real.log_lt_sub_one_of_pos (zero_lt_one.trans hu) hu.ne'; dsimp only [t41G]; linarith

private lemma t41_125_27 : t41RpSq (125 / 27) < 0.099177 ∧ 0 < t41Phi (125 / 27) := by
  have hl2_lo := Real.log_two_gt_d9; have hl2_hi := Real.log_two_lt_d9
  have hl3_lo := Real.log_three_gt_d9; have hl3_hi := Real.log_three_lt_d9
  have hl5_lo := Real.log_five_gt_d9; have hl5_hi := Real.log_five_lt_d9
  have hlu : Real.log (125 / 27 : ℝ) = 3 * Real.log 5 - 3 * Real.log 3 := by
    rw [show (125 / 27 : ℝ) = (5 : ℝ) ^ 3 / (3 : ℝ) ^ 3 by norm_num, Real.log_div (by norm_num)
      (by norm_num), Real.log_pow, Real.log_pow]; ring
  have hg_lo : (2.0971527 : ℝ) < t41G (125 / 27) := by dsimp only [t41G]; rw [hlu]; linarith
  have hg_hi : t41G (125 / 27) < 2.0971528 := by dsimp only [t41G]; rw [hlu]; linarith
  have hrn_lo : (0.0165856 : ℝ) < t41RnSq (125 / 27) := by
    dsimp only [t41RnSq]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hrn_hi : t41RnSq (125 / 27) < 0.0165857 := by
    dsimp only [t41RnSq]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hrp_lo : (0.099175 : ℝ) < t41RpSq (125 / 27) := by
    dsimp only [t41RpSq]; nlinarith only [hrn_lo]
  have hrp_hi : t41RpSq (125 / 27) < 0.099177 := by
    dsimp only [t41RpSq]; nlinarith only [hrn_hi]
  have hq_rn : Real.log (1 / 60 : ℝ) = -(2 * Real.log 2 + Real.log 3 + Real.log 5) := by
    rw [one_div, Real.log_inv, show (60 : ℝ) = 2 ^ 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num)
      (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
  have hq_rp : Real.log (1 / 10 : ℝ) = -(Real.log 2 + Real.log 5) := by
    rw [one_div, Real.log_inv, show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num)
      (by norm_num)]
  have hbd_rn := (log_div_bounds (by linarith : 0 < t41RnSq (125 / 27))
    (by norm_num : (0 : ℝ) < 1 / 60)).1
  have hbd_rp := (log_div_bounds (by linarith : 0 < t41RpSq (125 / 27))
    (by norm_num : (0 : ℝ) < 1 / 10)).2
  have h1_60 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1 / 60) (by norm_num) hrn_lo
  have lrn_lo : -(4.10 : ℝ) < Real.log (t41RnSq (125 / 27)) := by rw [hq_rn] at hbd_rn; linarith
  have lrp_hi : Real.log (t41RpSq (125 / 27)) < -(2.310 : ℝ) := by rw [hq_rp] at hbd_rp; linarith
  have h1 := mul_lt_mul' hrp_lo.le (by linarith : 1 - -(2.310 : ℝ) <
    1 - Real.log (t41RpSq (125 / 27))) (by norm_num) (by linarith)
  have ha : (0.0165857 : ℝ) * (-(4.10 : ℝ) - 1) < t41RnSq (125 / 27) * (-(4.10 : ℝ) - 1) := by
    nlinarith only [hrn_hi]
  have hb := mul_lt_mul_of_pos_left (by linarith : -(4.10 : ℝ) - 1 <
    Real.log (t41RnSq (125 / 27)) - 1) (by linarith : 0 < t41RnSq (125 / 27))
  exact ⟨hrp_hi, by dsimp only [t41Phi]; linarith⟩

private lemma t41_24_5 : (0.095864 : ℝ) < t41RpSq (24 / 5) ∧ t41Phi (24 / 5) < 0 := by
  have hl2_lo := Real.log_two_gt_d9; have hl2_hi := Real.log_two_lt_d9
  have hl3_lo := Real.log_three_gt_d9; have hl3_hi := Real.log_three_lt_d9
  have hl5_lo := Real.log_five_gt_d9; have hl5_hi := Real.log_five_lt_d9
  have hlu : Real.log (24 / 5 : ℝ) = 3 * Real.log 2 + Real.log 3 - Real.log 5 := by
    rw [show (24 / 5 : ℝ) = ((2 : ℝ) ^ 3 * 3) / 5 by norm_num, Real.log_div (by norm_num)
      (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
  have hg_lo : (2.231384 : ℝ) < t41G (24 / 5) := by dsimp only [t41G]; rw [hlu]; linarith
  have hg_hi : t41G (24 / 5) < 2.2313842 := by dsimp only [t41G]; rw [hlu]; linarith
  have hrn_lo : (0.0155878 : ℝ) < t41RnSq (24 / 5) := by
    dsimp only [t41RnSq]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hrn_hi : t41RnSq (24 / 5) < 0.0155880 := by
    dsimp only [t41RnSq]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hrp_lo : (0.095864 : ℝ) < t41RpSq (24 / 5) := by
    dsimp only [t41RpSq]; nlinarith only [hrn_lo]
  have hrp_hi : t41RpSq (24 / 5) < 0.095867 := by
    dsimp only [t41RpSq]; nlinarith only [hrn_hi]
  have hq_rn : Real.log (1 / 64 : ℝ) = -(6 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; ring
  have hq_rp : Real.log (12 / 125 : ℝ) = 2 * Real.log 2 + Real.log 3 - 3 * Real.log 5 := by
    rw [show (12 / 125 : ℝ) = ((2 : ℝ) ^ 2 * 3) / 5 ^ 3 by norm_num, Real.log_div (by norm_num)
      (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
  have hbd_rn := (log_div_bounds (by linarith : 0 < t41RnSq (24 / 5))
    (by norm_num : (0 : ℝ) < 1 / 64)).2
  have hbd_rp := (log_div_bounds (by linarith : 0 < t41RpSq (24 / 5))
    (by norm_num : (0 : ℝ) < 12 / 125)).1
  have h12_125 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 12 / 125) (by norm_num) hrp_lo
  have lrn_hi : Real.log (t41RnSq (24 / 5)) < -(4.16 : ℝ) := by rw [hq_rn] at hbd_rn; linarith
  have lrp_lo : -(2.345 : ℝ) < Real.log (t41RpSq (24 / 5)) := by rw [hq_rp] at hbd_rp; linarith
  have lrp_neg := Real.log_neg (by linarith : 0 < t41RpSq (24 / 5)) (by linarith)
  have h1 := mul_lt_mul'' hrp_hi (by linarith : 1 - Real.log (t41RpSq (24 / 5)) <
    1 - -(2.345 : ℝ)) (by linarith) (by linarith)
  have ha := mul_lt_mul_of_pos_left (by linarith : Real.log (t41RnSq (24 / 5)) - 1 <
    -(4.16 : ℝ) - 1) (by linarith : 0 < t41RnSq (24 / 5))
  have hb : t41RnSq (24 / 5) * (-(4.16 : ℝ) - 1) < (0.0155878 : ℝ) * (-(4.16 : ℝ) - 1) := by
    nlinarith only [hrn_lo]
  exact ⟨hrp_lo, by dsimp only [t41Phi]; linarith⟩

private lemma hasDerivAt_t41RpSq {x : ℝ} (hx : 1 < x) :
    HasDerivAt t41RpSq ((4 / 115 : ℝ) * ((1 * t41G x - (x + 27 / 20) * (1 - x⁻¹)) / t41G x ^ 2))
      x := by
  have hg_d : HasDerivAt t41G (1 - x⁻¹) x := (((hasDerivAt_id' x).sub_const 1).fun_sub
    (Real.hasDerivAt_log (by linarith))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  exact ((((hasDerivAt_id' x).add_const (27 / 20 : ℝ)).fun_div hg_d
    (t41G_pos hx).ne').const_mul (4 / 115 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by dsimp only [t41RpSq, t41RnSq]; ring)

private lemma t41G_continuousOn : ContinuousOn t41G (Icc (125 / 27 : ℝ) (24 / 5)) :=
  (continuousOn_id.sub continuousOn_const).sub (Real.continuousOn_log.mono fun _ hu ↦ by
    simp only [mem_compl_iff, mem_singleton_iff]; linarith [hu.1])

private lemma antitoneOn_t41RpSq : AntitoneOn t41RpSq (Icc (125 / 27 : ℝ) (24 / 5)) := by
  have hcont : ContinuousOn t41RpSq (Icc (125 / 27 : ℝ) (24 / 5)) :=
    (continuousOn_id.add continuousOn_const).mul
      (continuousOn_const.div t41G_continuousOn fun u hu ↦ (t41G_pos (by linarith [hu.1])).ne')
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont (fun x hx ↦
    (hasDerivAt_t41RpSq (by
      linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  have hx1 : 1 < x := by linarith [(interior_subset hx).1]
  rw [(hasDerivAt_t41RpSq hx1).deriv]
  have hlog_pos := Real.log_pos hx1; have h1 : x * (1 - x⁻¹) = x - 1 := by field_simp [hx1.ne']
  have h2 := mul_pos (by norm_num : (0 : ℝ) < 27 / 20) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hx1))
  have hnum_neg : 1 * t41G x - (x + 27 / 20) * (1 - x⁻¹) ≤ 0 := by dsimp only [t41G]; linarith
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (div_nonpos_of_nonpos_of_nonneg hnum_neg (sq_nonneg _))

private lemma t41_inner2_bounds {u rn rq rp : ℝ} (hu : u ∈ Icc (125 / 27 : ℝ) (24 / 5))
    (hrn_sq : rn ^ 2 = t41RnSq u) (hrq_sq : rq ^ 2 = u * t41RnSq u)
    (hrp_sq : rp ^ 2 = t41RpSq u) (hrp_pos : 0 < rp) (hrp_sq_hi : rp ^ 2 < 0.099177) :
    (0.396 : ℝ) < innerPerturbationTerm 2 table41EffectivePdeParams.muDeath rn rq rp ∧
      innerPerturbationTerm 2 table41EffectivePdeParams.muDeath rn rq rp < 0.408 := by
  have hrnSq_pos : 0 < t41RnSq u := div_pos (by norm_num) (t41G_pos (by linarith [hu.1]))
  have hu27 : u + 27 / 20 ≠ 0 := by linarith [hu.1]
  let tn : ℝ := (rn / rp) ^ 2; let tq : ℝ := (rq / rp) ^ 2
  have htn_eq : tn = 1 / (u + 27 / 20) := by
    dsimp only [tn]; rw [div_pow, hrn_sq, hrp_sq]; dsimp only [t41RpSq]
    field_simp [hrnSq_pos.ne', hu27]
  have htq_eq : tq = 1 - (27 / 20 : ℝ) * tn := by
    have hq_u : tq = u / (u + 27 / 20) := by
      dsimp only [tq]; rw [div_pow, hrq_sq, hrp_sq]; dsimp only [t41RpSq]
      field_simp [hrnSq_pos.ne', hu27]
    rw [hq_u, htn_eq]
    calc u / (u + 27 / 20) = ((u + 27 / 20) - 27 / 20) / (u + 27 / 20) := by ring
      _ = 1 - (27 / 20 : ℝ) * (1 / (u + 27 / 20)) := by rw [sub_div, div_self hu27]; ring
  have htn_lo : (20 / 123 : ℝ) ≤ tn := by
    rw [htn_eq, show (20 / 123 : ℝ) = 1 / (24 / 5 + 27 / 20) by norm_num]
    exact one_div_le_one_div_of_le (by linarith [hu.1]) (by linarith [hu.2])
  have htn_hi : tn ≤ 540 / 3229 := by
    rw [htn_eq, show (540 / 3229 : ℝ) = 1 / (125 / 27 + 27 / 20) by norm_num]
    exact one_div_le_one_div_of_le (by linarith [hu.1]) (by linarith [hu.1])
  have hinner_eq : innerPerturbationTerm 2 table41EffectivePdeParams.muDeath rn rq rp =
      ((1 - rp ^ 4) / (1 - tn ^ 2 * rp ^ 4)) *
        ((1 / 2 : ℝ) - (17 / 20) * tn + (1269 / 800) * tn ^ 2) := by
    have hsim := innerPerturbationTerm_eq_simplified (k := 2) (by decide)
      table41EffectivePdeParams.muDeath (thetaN := tn) (thetaQ := tq) hrp_pos
      (by dsimp only [tn]; field_simp [hrp_pos.ne'])
      (by dsimp only [tq]; field_simp [hrp_pos.ne']) (by rw [htq_eq]; intro h; linarith)
    rw [hsim, innerPerturbationSimplified_def, table41EffectivePdeParams_muDeath, htq_eq]
    have hne : 1 - (27 / 20 : ℝ) * tn - tn ≠ 0 := by linarith
    rw [show (2 * 2 : ℕ) = 4 by norm_num,
      show ((1 - (27 / 20 : ℝ) * tn) ^ 2 - tn ^ 2) / (1 - (27 / 20 : ℝ) * tn - tn) =
        1 - (27 / 20 : ℝ) * tn + tn by rw [sq_sub_sq, mul_div_cancel_right₀ _ hne]]
    push_cast; ring
  have hrp4_hi : rp ^ 4 < 0.01 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]; nlinarith only [hrp_sq_hi, sq_nonneg rp]
  have htn2_hi : tn ^ 2 < 0.03 := by nlinarith only [htn_lo, htn_hi]
  have hpoly_lo : (0.4005 : ℝ) < (1 / 2 : ℝ) - (17 / 20) * tn + (1269 / 800) * tn ^ 2 := by
    nlinarith only [htn_lo, htn_hi]
  have hpoly_hi : (1 / 2 : ℝ) - (17 / 20) * tn + (1269 / 800) * tn ^ 2 < 0.404 := by
    nlinarith only [htn_lo, htn_hi]
  have hden_pos : (0.995 : ℝ) < 1 - tn ^ 2 * rp ^ 4 := by
    have hprod := mul_lt_mul'' htn2_hi hrp4_hi (sq_nonneg tn) (by positivity); linarith
  have hden_le : 1 - tn ^ 2 * rp ^ 4 ≤ 1 := by
    have : 0 ≤ tn ^ 2 * rp ^ 4 := mul_nonneg (sq_nonneg tn) (by positivity); linarith
  refine ⟨?_, ?_⟩
  · have hfac := lt_of_lt_of_le (by linarith : (0.99 : ℝ) < 1 - rp ^ 4)
      (le_div_self (by linarith) (by linarith) hden_le)
    rw [hinner_eq]; nlinarith only [hfac, hpoly_lo]
  · have hrp4_nn : 0 ≤ rp ^ 4 := by positivity
    have hfac : (1 - rp ^ 4) / (1 - tn ^ 2 * rp ^ 4) ≤ 1 / 0.995 :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) hden_pos.le
    have hm := mul_le_mul hfac hpoly_hi.le (by linarith) (by norm_num); rw [hinner_eq]; linarith

/-- **Section 4.1 Table 4.1 stationary stability witness (`table41EffectivePdeParams`, `main.tex`
lines 1478–1598)**: existence of stationary radii `0 < r_n < r_q < r_p < 1` with
`σ_{stable, 2} ∈ (1/500, 4/1250)`, mode-2 instability at `σ = 1/500`, stabilization of all `k ≥ 2`
at `σ = 4/1250`, and creeping instability at `k = 1`. -/
theorem exists_stationary_table41EffectivePdeParams :
    ∃ rn rq rp : ℝ,
      0 < rn ∧ rn < rq ∧ rq < rp ∧ rp < 1 ∧
      HasRadialOxygenEqs table41EffectivePdeParams rn rq rp ∧
      radialVolumeDeriv table41EffectivePdeParams.muDeath rn rq rp = 0 ∧
      (1 / 500 : ℝ) < sigmaStable 2 table41EffectivePdeParams.muDeath rn rq rp ∧
      sigmaStable 2 table41EffectivePdeParams.muDeath rn rq rp < 4 / 1250 ∧
      0 < dispersionRelationLargeDExt 2 table41EffectivePdeParams.muDeath
        table41EffectivePdeParams.sigma rn rq rp ∧
      (∀ k ≥ 2, ∀ {dExt : ℝ}, 0 < dExt →
        dispersionRelation k dExt table41EffectivePdeParams.muDeath (4 / 1250) rn rq rp < 0 ∧
        dispersionRelationLargeDExt k table41EffectivePdeParams.muDeath (4 / 1250) rn rq rp < 0) ∧
      (∀ {dExt : ℝ}, 0 < dExt →
        0 < dispersionRelation 1 dExt table41EffectivePdeParams.muDeath (4 / 1250) rn rq rp ∧
        0 < dispersionRelationLargeDExt 1 table41EffectivePdeParams.muDeath
          (4 / 1250) rn rq rp) := by
  have hg_pos : ∀ u ∈ Icc (125 / 27 : ℝ) (24 / 5), 0 < t41G u :=
    fun _ hu ↦ t41G_pos (by linarith [hu.1])
  have hrnSq_pos : ∀ u ∈ Icc (125 / 27 : ℝ) (24 / 5), 0 < t41RnSq u :=
    fun u hu ↦ div_pos (by norm_num) (hg_pos u hu)
  have hrpSq_pos : ∀ u ∈ Icc (125 / 27 : ℝ) (24 / 5), 0 < t41RpSq u :=
    fun u hu ↦ mul_pos (by linarith [hu.1]) (hrnSq_pos u hu)
  have hcont_phi : ContinuousOn t41Phi (Icc (125 / 27 : ℝ) (24 / 5)) := by
    have hcont_rn : ContinuousOn t41RnSq (Icc (125 / 27 : ℝ) (24 / 5)) :=
      continuousOn_const.div t41G_continuousOn fun u hu ↦ (hg_pos u hu).ne'
    have hcont_rp : ContinuousOn t41RpSq (Icc (125 / 27 : ℝ) (24 / 5)) :=
      (continuousOn_id.add continuousOn_const).mul hcont_rn
    have hlog_rp := Real.continuousOn_log.comp hcont_rp fun u hu h0 ↦ (hrpSq_pos u hu).ne' h0
    have hlog_rn := Real.continuousOn_log.comp hcont_rn fun u hu h0 ↦ (hrnSq_pos u hu).ne' h0
    exact ((((hcont_rp.neg.mul hlog_rp).add (hcont_rn.mul hlog_rn)).sub hcont_rn).add
      hcont_rp).sub continuousOn_const
  obtain ⟨u, hu, hphi_u⟩ := intermediate_value_Icc' (by norm_num : (125 / 27 : ℝ) ≤ 24 / 5)
    hcont_phi ⟨t41_24_5.2.le, t41_125_27.2.le⟩
  have hrpSq_hi := (antitoneOn_t41RpSq ⟨by norm_num, by norm_num⟩ hu hu.1).trans_lt t41_125_27.1
  have hrpSq_lo := t41_24_5.1.trans_le (antitoneOn_t41RpSq hu ⟨by norm_num, by norm_num⟩ hu.2)
  let rn := Real.sqrt (t41RnSq u); let rq := Real.sqrt (u * t41RnSq u)
  let rp := Real.sqrt (t41RpSq u)
  have hrn_sq : rn ^ 2 = t41RnSq u := Real.sq_sqrt (hrnSq_pos u hu).le
  have hrq_sq : rq ^ 2 = u * t41RnSq u :=
    Real.sq_sqrt (mul_nonneg (by linarith [hu.1]) (hrnSq_pos u hu).le)
  have hrp_sq : rp ^ 2 = t41RpSq u := Real.sq_sqrt (hrpSq_pos u hu).le
  have hrn_pos := Real.sqrt_pos.mpr (hrnSq_pos u hu)
  have hrn_lt_rq : rn < rq := by
    rw [← sq_lt_sq₀ hrn_pos.le (Real.sqrt_nonneg _), hrn_sq, hrq_sq]
    exact lt_mul_of_one_lt_left (hrnSq_pos u hu) (by linarith [hu.1])
  have hrq_lt_rp : rq < rp := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hrq_sq, hrp_sq]
    dsimp only [t41RpSq]; nlinarith only [hu.1, hrnSq_pos u hu]
  have hrp_pos := hrn_pos.trans (hrn_lt_rq.trans hrq_lt_rp)
  have hrp_lt1 : rp < 1 := by rw [← sq_lt_sq₀ hrp_pos.le zero_le_one, hrp_sq, one_pow]; linarith
  have hstat : radialVolumeDeriv table41EffectivePdeParams.muDeath rn rq rp = 0 := by
    rw [radialVolumeDeriv_def, table41EffectivePdeParams_muDeath, hrn_sq, hrq_sq, hrp_sq]
    dsimp only [t41RpSq]; ring
  have heqs : HasRadialOxygenEqs table41EffectivePdeParams rn rq rp := by
    have hKd : radialThresholdRHS rn rn rp = kDeath table41EffectivePdeParams := by
      rw [radialThresholdRHS_def, kDeath_def, table41EffectivePdeParams_kappaDeath,
        table41EffectivePdeParams_lam, hrn_sq, hrp_sq]; dsimp only [t41Phi] at hphi_u
      norm_num; linarith
    have hKp : radialThresholdRHS rn rq rp = kProl table41EffectivePdeParams := by
      have hdiff : radialThresholdRHS rn rq rp - radialThresholdRHS rn rn rp = -(4 / 115 : ℝ) := by
        rw [radialThresholdRHS_def, radialThresholdRHS_def, hrn_sq, hrq_sq, Real.log_mul
          (by linarith [hu.1]) (hrnSq_pos u hu).ne']
        have hmul : t41RnSq u * t41G u = 4 / 115 := by
          dsimp only [t41RnSq]; field_simp [(hg_pos u hu).ne']
        dsimp only [t41G] at hmul; linarith
      rw [kProl_def, table41EffectivePdeParams_kappaProl, table41EffectivePdeParams_lam]
      rw [kDeath_def, table41EffectivePdeParams_kappaDeath, table41EffectivePdeParams_lam] at hKd
      linarith
    rw [hasRadialOxygenEqs_iff]; exact ⟨hKp.symm, hKd.symm⟩
  have hrp_lo : (0.3096 : ℝ) < rp := by rw [← sq_lt_sq₀ (by norm_num) hrp_pos.le, hrp_sq]; linarith
  have hrp_hi : rp < 0.315 := by rw [← sq_lt_sq₀ hrp_pos.le (by norm_num), hrp_sq]; linarith
  have hrp_cub_lo := lt_trans (by norm_num : (0.02967 : ℝ) < 0.3096 ^ 3)
    (pow_lt_pow_left₀ hrp_lo (by norm_num) (by norm_num))
  have hrp_cub_hi := lt_trans (pow_lt_pow_left₀ hrp_hi hrp_pos.le (by norm_num))
    (by norm_num : (0.315 : ℝ) ^ 3 < 0.03126)
  obtain ⟨hinner_lo, hinner_hi⟩ := t41_inner2_bounds hu hrn_sq hrq_sq hrp_sq hrp_pos
    (by rw [hrp_sq]; exact hrpSq_hi)
  rw [table41EffectivePdeParams_muDeath] at hinner_lo hinner_hi
  have hsig_lo : (1 / 500 : ℝ) < sigmaStable 2 table41EffectivePdeParams.muDeath rn rq rp := by
    rw [sigmaStable_def, table41EffectivePdeParams_muDeath]; push_cast; norm_num
    have h1 := mul_lt_mul' (div_le_div_of_nonneg_right hrp_cub_lo.le (by norm_num : (0 : ℝ) ≤ 6))
      (by linarith : 1 - 0.408 < 1 - innerPerturbationTerm 2 (27 / 20) rn rq rp)
      (by norm_num) (by positivity)
    linarith
  have hsig_hi : sigmaStable 2 table41EffectivePdeParams.muDeath rn rq rp < 4 / 1250 := by
    rw [sigmaStable_def, table41EffectivePdeParams_muDeath]; push_cast; norm_num
    have hpos_i := innerPerturbationTerm_pos (k := 2) (by decide)
      table41EffectivePdeParams_isPositive.muDeath_nonneg hrn_pos.le hrn_lt_rq hrq_lt_rp hrp_lt1
    rw [table41EffectivePdeParams_muDeath] at hpos_i
    have h1 := mul_lt_mul'' (div_lt_div_of_pos_right hrp_cub_hi (by norm_num : (0 : ℝ) < 6))
      (by linarith : 1 - innerPerturbationTerm 2 (27 / 20) rn rq rp < 1 - 0.396)
      (by positivity) (by linarith)
    linarith
  refine ⟨rn, rq, rp, hrn_pos, hrn_lt_rq, hrq_lt_rp, hrp_lt1, heqs, hstat, hsig_lo, hsig_hi,
    ?_, ?_, ?_⟩
  · have hnot := (dispersionRelationLargeDExt_stationary_le_zero_iff (k := 2) le_rfl
      table41EffectivePdeParams.muDeath (1 / 500) rn rq hrp_pos hstat).not.mpr
      (not_le.mpr hsig_lo)
    rw [table41EffectivePdeParams_sigma]; exact lt_of_not_ge hnot
  · intro k hk dExt hdExt
    rcases eq_or_lt_of_le hk with rfl | hk3
    · exact ⟨(dispersionRelation_stationary_lt_zero_iff (k := 2) le_rfl hdExt _ _ _ _
          hrp_pos hstat).mpr hsig_hi,
        (dispersionRelationLargeDExt_stationary_lt_zero_iff (k := 2) le_rfl _ _ _ _
          hrp_pos hstat).mpr hsig_hi⟩
    · have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      have hcub : (24 : ℝ) ≤ (k : ℝ) * ((k : ℝ) ^ 2 - 1) := by
        have hp : 0 ≤ ((k : ℝ) - 3) * ((k : ℝ) ^ 2 + 3 * (k : ℝ) + 8) := by positivity
        linarith
      have hlt0 : 1 - (4 / 1250 : ℝ) * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3) < 0 := by
        have h1 : (4 / 1250 : ℝ) * (24 / 0.03126) ≤
            (4 / 1250 : ℝ) * ((k : ℝ) * ((k : ℝ) ^ 2 - 1) / rp ^ 3) := by gcongr
        norm_num at h1; linarith
      exact ⟨(dispersionRelation_lt_stationary_bound (k := k) (Nat.le_of_lt hk) (sigma := 4 / 1250)
          hdExt table41EffectivePdeParams_isPositive.muDeath_nonneg hrn_pos.le hrn_lt_rq hrq_lt_rp
          hrp_lt1 (Or.inl hstat)).trans (mul_neg_of_pos_of_neg (div_pos hdExt (by linarith)) hlt0),
        (dispersionRelationLargeDExt_lt_stationary_bound (k := k) (Nat.le_of_lt hk)
          (sigma := 4 / 1250) table41EffectivePdeParams_isPositive.muDeath_nonneg hrn_pos.le
          hrn_lt_rq hrq_lt_rp hrp_lt1 (radialFrontVel_stationary hstat).ge).trans hlt0⟩
  · intro dExt hdExt
    have hpos1 := dispersionRelation_one_pos hdExt
      table41EffectivePdeParams_isPositive.muDeath_nonneg (4 / 1250)
      hrn_pos.le hrn_lt_rq hrq_lt_rp hrp_lt1
    have hrn_lt1 := hrn_lt_rq.trans (hrq_lt_rp.trans hrp_lt1)
    refine ⟨hpos1, ?_⟩
    rw [dispersionRelationLargeDExt_one _ _ hrp_pos (by nlinarith) (by nlinarith)]
    have hnum : 0 < table41EffectivePdeParams.muDeath * rn ^ 2 + rq ^ 2 := by
      have : 0 ≤ table41EffectivePdeParams.muDeath * rn ^ 2 :=
        mul_nonneg table41EffectivePdeParams_isPositive.muDeath_nonneg (sq_nonneg rn)
      linarith [sq_pos_of_pos (hrn_pos.trans hrn_lt_rq)]
    have hsub1 : 0 < rp ^ 2 - rn ^ 2 := by nlinarith
    have hsub2 : 0 < 1 - rn ^ 2 := by nlinarith
    positivity

end Section41Witnesses

end Papers.arxiv_2309_07889

end
