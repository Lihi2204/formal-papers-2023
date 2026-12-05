module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Pourghorban, Dipankar Maity, "Target
   Defense against Periodically Arriving Intruders", arXiv:2303.05577v1,
   https://arxiv.org/abs/2303.05577v1. Original paper copyright (c) 2023 Arman Pourghorban and
   Dipankar Maity, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05577.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Target Defense against Periodically Arriving Intruders: Planar Geometry

Formalization of the Apollonius circle dominance characterization, engagement surface invariants,
capture circle containment, maximum angular separation, rotational symmetry of the capturable set,
radial center capturability, full-information capture duration, and concrete discrepancy witnesses
for `arXiv:2303.05577` under standard Lean axioms.

## Main declarations

* `GameParams.mem_apolloniusDisk_iff`, `GameParams.mem_apolloniusCircle_iff`,
  `GameParams.mem_openBall_apollonius_iff`: exact Apollonius circle characterization (`eq:AC`).
* `GameParams.apolloniusCenter_engagementPoint`, `GameParams.apolloniusRadius_engagementPoint`,
  `GameParams.captureLocation_eq_smul_unitDir`: Apollonius parameters at engagement.
* `GameParams.onEngagementSurface_range_iff`, `GameParams.tauEng_le_of_onEngagementSurface`,
  `GameParams.tauEng_lt_add_of_onEngagementSurface`: engagement surface feasibility and Remark 2.
* `GameParams.norm_apolloniusCenter_eq_of_onEngagementSurface`,
  `GameParams.captureLocation_mem_captureCircle`,
  `GameParams.openBall_apollonius_subset_targetSensingRegion`,
  `GameParams.capture_on_engagementSurface_guarantees_nonEscape`: capture circle and non-escape
  guarantees (`eq:engagementSurface`, `eq:captureLocation`, `lem:arXiv`).
* `GameParams.norm_engagementPoint_eq_engRadius`, `GameParams.nonneg_engX_of_onEngagementSurface`,
  `GameParams.dist_polarPoint_engagementPoint_le_iff`,
  `GameParams.angularDist_le_thetaMax_of_dist_le`, `maxanglesep_leftHalfPlane_witness`:
  `Maxanglesep` reachability and domain boundary.
* `GameParams.mem_capturableSet_iff_sub`, `GameParams.mem_capturableSet_symm_about`: rotational
  symmetry (`rem:OmegaD`).
* `GameParams.firstIntruder_engagement_and_capture`,
  `GameParams.exists_onEngagementSurface_reachable_of_norm_le`: center and near-center
  capturability (`[Lemma 2]{arman}`, `main.tex:489, 518, 822`).
* `GameParams.dist_captureLocation_engagementPoint_eq`,
  `GameParams.captureDurationExact_le_rhoA_div_one_sub_nu`,
  `captureDurationExact_ne_paperFormula_witness`, `firstCaptureTime_ne_printed_T1_witness`:
  capture duration formula and concrete witnesses on `stdSimParams`.

## Source correspondence

* `arXiv:2303.05577` (`main.tex`), Sections II–IV (`eq:AC`,
  `lem:arXiv`, `eq:engagementSurface`, `Maxanglesep`, `rem:OmegaD`, Section III Remark 2,
  `eq:thetaC`, `eq:captureLocation`, Section IV Remark 2) and Section V
  (`T_1`, `main.tex:815, 822`).

## Formalization notes

* Section IV Remark 1 (`main.tex`, line 523) prints `+ 2\nu\cos(\theta_{\rm eng}-\theta_{\rm C})`
  inside `t_{\rm cap}`; exact `‖x_p - x_D‖` has `- 2\nu\cos(\theta_{\rm eng}-\theta_{\rm C})`
  (`captureDurationExact_ne_paperFormula_witness`).
* Section V (`main.tex`, line 822) sets `T_1 = ρ_T/ν - ρ_A/(1+ν)` (first engagement time) rather
  than first capture time `ρ_T/ν + 2γ ρ_A` from Section IV (`main.tex`, line 489;
  `firstCaptureTime_ne_printed_T1_witness`).
* Eq. `Maxanglesep` (`main.tex`, lines 370–377) omits the right-half-plane domain assumption
  `0 ≤ r_A - τ_eng ν + ρ_A cos θ_eng` (implied on `OnEngagementSurface` by `ρ_A/(1+ν) ≤ r_T`;
  `maxanglesep_leftHalfPlane_witness`). See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2303_05577

open EuclideanGeometry
open scoped InnerProductSpace

public section

private lemma inner_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin_two]
  ring

private lemma planar_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma norm_sq_polarPoint (r θ : ℝ) : ‖polarPoint r θ‖ ^ 2 = r ^ 2 := by
  rw [polarPoint_def, norm_smul, Real.norm_eq_abs, norm_unitDir, mul_one, sq_abs]

private lemma cos_eq_one_sub_two_sin_sq_half (x : ℝ) :
    Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  have hx : x = 2 * (x / 2) := by ring
  conv_lhs => rw [hx, Real.cos_two_mul]
  linarith [Real.cos_sq_add_sin_sq (x / 2)]

namespace GameParams

/-! ### Apollonius Circle Characterization (`eq:AC`, `lem:arXiv`, `sec:fullInfo`) -/

private lemma apollonius_norm_sq_identity (p : GameParams)
    (xA xD z : EuclideanSpace ℝ (Fin 2)) :
    ‖z - p.apolloniusCenter xA xD‖ ^ 2 - p.apolloniusRadius xA xD ^ 2 =
      p.alpha * (‖z - xA‖ ^ 2 - p.nu ^ 2 * ‖z - xD‖ ^ 2) := by
  rw [apolloniusCenter_def, apolloniusRadius_def, mul_pow, norm_sub_sq_real, norm_sub_sq_real,
    norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg p.alpha_pos.le, Real.norm_of_nonneg p.beta_pos.le]
  rw [beta_def, gamma_def, alpha_def]
  have hnu : 1 - p.nu ^ 2 ≠ 0 := p.one_sub_nu_sq_pos.ne'
  field_simp [hnu]
  ring

/-- Exact Apollonius disk characterization: `z` lies in `p.apolloniusDisk xA xD` if and only if
`dist z xA ≤ ν * dist z xD`. -/
theorem mem_apolloniusDisk_iff (p : GameParams) (xA xD z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ p.apolloniusDisk xA xD ↔ dist z xA ≤ p.nu * dist z xD := by
  rw [mem_apolloniusDisk_iff_dist, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (p.apolloniusRadius_nonneg xA xD),
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg p.nu_pos.le (norm_nonneg _)),
    ← sub_nonpos, ← sub_nonpos (a := ‖z - xA‖ ^ 2), mul_pow,
    apollonius_norm_sq_identity, mul_nonpos_iff]
  exact ⟨fun h ↦ h.elim And.right fun hα ↦ absurd hα.1 p.alpha_pos.not_ge,
    fun h ↦ Or.inl ⟨p.alpha_pos.le, h⟩⟩

/-- Travel-time form of `mem_apolloniusDisk_iff`: `dist z xA / ν ≤ dist z xD`. -/
theorem mem_apolloniusDisk_iff_travelTime (p : GameParams) (xA xD z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ p.apolloniusDisk xA xD ↔ dist z xA / p.nu ≤ dist z xD := by
  rw [p.mem_apolloniusDisk_iff, div_le_iff₀ p.nu_pos, mul_comm]

/-- Exact Apollonius circle characterization: `z ∈ p.apolloniusCircle xA xD` if and only if
`dist z xA = ν * dist z xD`. -/
theorem mem_apolloniusCircle_iff (p : GameParams) (xA xD z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ p.apolloniusCircle xA xD ↔ dist z xA = p.nu * dist z xD := by
  rw [mem_apolloniusCircle_iff_dist, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    ← sq_eq_sq₀ (norm_nonneg _) (p.apolloniusRadius_nonneg xA xD),
    ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg p.nu_pos.le (norm_nonneg _)),
    ← sub_eq_zero, ← sub_eq_zero (a := ‖z - xA‖ ^ 2), mul_pow,
    apollonius_norm_sq_identity, mul_eq_zero]
  exact ⟨fun h ↦ h.elim (fun hα ↦ absurd hα p.alpha_pos.ne') id, Or.inr⟩

/-- Strict dominance region: the open Apollonius ball consists of all points reachable strictly
earlier by the intruder (`dist z xA < ν * dist z xD`). -/
theorem mem_openBall_apollonius_iff (p : GameParams) (xA xD z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ Metric.ball (p.apolloniusCenter xA xD) (p.apolloniusRadius xA xD) ↔
      dist z xA < p.nu * dist z xD := by
  rw [Metric.mem_ball, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    ← sq_lt_sq₀ (norm_nonneg _) (p.apolloniusRadius_nonneg xA xD),
    ← sq_lt_sq₀ (norm_nonneg _) (mul_nonneg p.nu_pos.le (norm_nonneg _)),
    ← sub_neg, ← sub_neg (a := ‖z - xA‖ ^ 2), mul_pow,
    apollonius_norm_sq_identity, mul_neg_iff]
  exact ⟨fun h ↦ h.elim And.right fun hα ↦ absurd hα.1 p.alpha_pos.not_gt,
    fun h ↦ Or.inl ⟨p.alpha_pos, h⟩⟩

/-- Apollonius center when the defender engages on the intruder's sensing circle:
`x_C = x_A - β ρ_A u(θ_eng)`. -/
theorem apolloniusCenter_add_rhoA_smul_unitDir (p : GameParams) (xA : EuclideanSpace ℝ (Fin 2))
    (θEng : ℝ) :
    p.apolloniusCenter xA (xA + p.rhoA • unitDir θEng) = xA - (p.beta * p.rhoA) • unitDir θEng := by
  rw [apolloniusCenter_def, smul_add, sub_add_eq_sub_sub, ← sub_smul, p.alpha_sub_beta, one_smul,
    smul_smul]

/-- Apollonius radius when the defender engages on the intruder's sensing circle:
`r_C = γ ρ_A`. -/
theorem apolloniusRadius_add_rhoA_smul_unitDir (p : GameParams) (xA : EuclideanSpace ℝ (Fin 2))
    (θEng : ℝ) :
    p.apolloniusRadius xA (xA + p.rhoA • unitDir θEng) = p.gamma * p.rhoA := by
  rw [apolloniusRadius_def, sub_add_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg p.rhoA_pos.le, norm_unitDir, mul_one]

/-- Specialization of `apolloniusCenter_add_rhoA_smul_unitDir` to `(radialIntruderPos,
engagementPoint)`. -/
theorem apolloniusCenter_engagementPoint (p : GameParams) (rA θA τEng θEng : ℝ) :
    p.apolloniusCenter (p.radialIntruderPos rA θA τEng) (p.engagementPoint rA θA τEng θEng) =
      p.radialIntruderPos rA θA τEng - (p.beta * p.rhoA) • unitDir θEng := by
  rw [engagementPoint_def]
  exact p.apolloniusCenter_add_rhoA_smul_unitDir _ _

/-- Specialization of `apolloniusRadius_add_rhoA_smul_unitDir` to `(radialIntruderPos,
engagementPoint)`. -/
theorem apolloniusRadius_engagementPoint (p : GameParams) (rA θA τEng θEng : ℝ) :
    p.apolloniusRadius (p.radialIntruderPos rA θA τEng) (p.engagementPoint rA θA τEng θEng) =
      p.gamma * p.rhoA := by
  rw [engagementPoint_def]
  exact p.apolloniusRadius_add_rhoA_smul_unitDir _ _

/-- Exact polar recovery of `r u(θ_A) - β ρ_A u(θ_eng)` via
`apolloniusCenterAngle` (`eq:thetaC`). -/
theorem polarPoint_sub_smul_unitDir_eq_norm_smul_apolloniusCenterAngle (p : GameParams)
    (r θA θEng : ℝ) :
    polarPoint r θA - (p.beta * p.rhoA) • unitDir θEng =
      ‖polarPoint r θA - (p.beta * p.rhoA) • unitDir θEng‖ •
        unitDir (p.apolloniusCenterAngle r θA θEng) := by
  set xC : EuclideanSpace ℝ (Fin 2) := polarPoint r θA - (p.beta * p.rhoA) • unitDir θEng
  have hx0 : xC 0 = r * Real.cos θA - p.beta * p.rhoA * Real.cos θEng := by
    simp [xC, polarPoint_def]
  have hx1 : xC 1 = r * Real.sin θA - p.beta * p.rhoA * Real.sin θEng := by
    simp [xC, polarPoint_def]
  have hnorm : ‖xC‖ = Real.sqrt (xC 0 ^ 2 + xC 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg xC), norm_sq_fin_two]
  apply planar_ext
  · rw [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, hnorm, apolloniusCenterAngle_def,
      ← hx0, ← hx1, Real.norm_mul_cos_arctan2]
  · rw [PiLp.smul_apply, smul_eq_mul, unitDir_apply_one, hnorm, apolloniusCenterAngle_def,
      ← hx0, ← hx1, Real.norm_mul_sin_arctan2]

/-- Polar form of `apolloniusCenter` at an engagement point. -/
theorem apolloniusCenter_engagementPoint_polar (p : GameParams) (rA θA τEng θEng : ℝ) :
    p.apolloniusCenter (p.radialIntruderPos rA θA τEng) (p.engagementPoint rA θA τEng θEng) =
      ‖p.apolloniusCenter (p.radialIntruderPos rA θA τEng) (p.engagementPoint rA θA τEng θEng)‖ •
        unitDir (p.apolloniusCenterAngle (rA - τEng * p.nu) θA θEng) := by
  rw [apolloniusCenter_engagementPoint, radialIntruderPos_def, mul_comm p.nu τEng]
  exact p.polarPoint_sub_smul_unitDir_eq_norm_smul_apolloniusCenterAngle _ _ _

/-- `captureLocation` points radially along `unitDir θ_C` at radius `‖x_C‖ + γ ρ_A`. -/
theorem captureLocation_eq_smul_unitDir (p : GameParams) (rA θA τEng θEng : ℝ) :
    p.captureLocation rA θA τEng θEng =
      (‖p.apolloniusCenter (p.radialIntruderPos rA θA τEng) (p.engagementPoint rA θA τEng θEng)‖ +
        p.gamma * p.rhoA) •
        unitDir (p.apolloniusCenterAngle (rA - τEng * p.nu) θA θEng) := by
  rw [captureLocation_def]
  conv_lhs =>
    arg 1
    rw [p.apolloniusCenter_engagementPoint_polar rA θA τEng θEng]
  rw [add_smul]

/-- Unconditional norm formula `‖x_p‖ = ‖x_C‖ + γ ρ_A`. -/
theorem norm_captureLocation_eq (p : GameParams) (rA θA τEng θEng : ℝ) :
    ‖p.captureLocation rA θA τEng θEng‖ =
      ‖p.apolloniusCenter (p.radialIntruderPos rA θA τEng) (p.engagementPoint rA θA τEng θEng)‖ +
        p.gamma * p.rhoA := by
  rw [captureLocation_eq_smul_unitDir, norm_smul, norm_unitDir, mul_one, Real.norm_of_nonneg]
  exact add_nonneg (norm_nonneg _) (mul_nonneg p.gamma_pos.le p.rhoA_pos.le)

/-! ### Engagement Surface Invariants, Capture Circle & Guaranteed Capture -/

private lemma norm_sq_polarPoint_sub_smul_unitDir (p : GameParams) (r θA θEng : ℝ) :
    ‖polarPoint r θA - (p.beta * p.rhoA) • unitDir θEng‖ ^ 2 =
      (r - p.beta * p.rhoA) ^ 2 +
        4 * r * p.beta * p.rhoA * Real.sin ((θEng - θA) / 2) ^ 2 := by
  rw [norm_sub_sq_real, norm_sq_polarPoint, norm_smul,
    Real.norm_of_nonneg (mul_nonneg p.beta_pos.le p.rhoA_pos.le), norm_unitDir, mul_one,
    polarPoint_def, real_inner_smul_left, real_inner_smul_right, inner_unitDir_unitDir,
    show θA - θEng = -(θEng - θA) by ring, Real.cos_neg, cos_eq_one_sub_two_sin_sq_half]
  ring

private lemma gamma_add_beta_eq (p : GameParams) :
    p.gamma + p.beta = p.nu / (1 - p.nu) := by
  rw [p.beta_def, p.gamma_def, p.alpha_def]
  field_simp [p.one_sub_nu_sq_pos.ne', p.one_sub_nu_pos.ne']
  ring

private noncomputable def engCurveRhs (p : GameParams) (r : ℝ) : ℝ :=
  ((p.rT + p.gamma * p.rhoA) ^ 2 - (r - p.beta * p.rhoA) ^ 2) / (4 * p.beta * p.rhoA * r)

private lemma engCurveRhs_mem_Icc (p : GameParams) {r : ℝ}
    (hlo : p.rT + (p.gamma - p.beta) * p.rhoA ≤ r)
    (hhi : r ≤ p.rT + (p.gamma + p.beta) * p.rhoA) :
    0 < r ∧ 0 ≤ p.engCurveRhs r ∧ p.engCurveRhs r ≤ 1 := by
  have hr0 : 0 < r := by
    have := p.rT_pos; have := sub_pos.mpr p.beta_lt_gamma; have := p.rhoA_pos; nlinarith
  have hden : 0 < 4 * p.beta * p.rhoA * r :=
    mul_pos (mul_pos (mul_pos (by norm_num) p.beta_pos) p.rhoA_pos) hr0
  have hnn : 0 ≤ p.engCurveRhs r := by
    refine div_nonneg ?_ hden.le
    have h1 : r - p.beta * p.rhoA ≤ p.rT + p.gamma * p.rhoA := by linarith
    have h2 : -(p.rT + p.gamma * p.rhoA) ≤ r - p.beta * p.rhoA := by
      nlinarith [p.rT_pos, p.gamma_pos, p.beta_pos, p.beta_lt_gamma, p.rhoA_pos]
    nlinarith
  have hle : p.engCurveRhs r ≤ 1 := by
    rw [engCurveRhs, div_le_iff₀ hden, one_mul]
    have h1 : p.rT + p.gamma * p.rhoA ≤ r + p.beta * p.rhoA := by linarith
    have h2 : 0 ≤ p.rT + p.gamma * p.rhoA := by
      have := p.rT_pos; have := p.gamma_pos; have := p.rhoA_pos; positivity
    nlinarith
  exact ⟨hr0, hnn, hle⟩

private lemma engCurveRhs_pos_and_lt_one (p : GameParams) {r : ℝ}
    (hlo : p.rT + (p.gamma - p.beta) * p.rhoA < r)
    (hhi : r < p.rT + (p.gamma + p.beta) * p.rhoA) :
    0 < p.engCurveRhs r ∧ p.engCurveRhs r < 1 := by
  have hr0 : 0 < r := by
    have := p.rT_pos; have := sub_pos.mpr p.beta_lt_gamma; have := p.rhoA_pos; nlinarith
  have hden : 0 < 4 * p.beta * p.rhoA * r :=
    mul_pos (mul_pos (mul_pos (by norm_num) p.beta_pos) p.rhoA_pos) hr0
  have hpos : 0 < p.engCurveRhs r := by
    refine div_pos ?_ hden
    have h1 : r - p.beta * p.rhoA < p.rT + p.gamma * p.rhoA := by linarith
    have h2 : -(p.rT + p.gamma * p.rhoA) < r - p.beta * p.rhoA := by
      nlinarith [p.rT_pos, p.gamma_pos, p.beta_pos, p.beta_lt_gamma, p.rhoA_pos]
    nlinarith
  have hlt : p.engCurveRhs r < 1 := by
    rw [engCurveRhs, div_lt_one hden]
    have h1 : p.rT + p.gamma * p.rhoA < r + p.beta * p.rhoA := by linarith
    have h2 : 0 < p.rT + p.gamma * p.rhoA := by
      have := p.rT_pos; have := p.gamma_pos; have := p.rhoA_pos; positivity
    nlinarith
  exact ⟨hpos, hlt⟩

private lemma onEngagementSurface_engCurveRhs (p : GameParams) {rA θA τEng r : ℝ}
    (hτ : 0 ≤ τEng) (hr_eq : rA - τEng * p.nu = r) (hrT : p.rT < r)
    (hnn : 0 ≤ p.engCurveRhs r) (hle : p.engCurveRhs r ≤ 1) :
    p.OnEngagementSurface rA θA τEng
      (θA + 2 * Real.arcsin (Real.sqrt (p.engCurveRhs r))) := by
  rw [onEngagementSurface_iff, hr_eq]
  refine ⟨hτ, hrT, ?_⟩
  rw [show (θA + 2 * Real.arcsin (Real.sqrt (p.engCurveRhs r)) - θA) / 2 =
    Real.arcsin (Real.sqrt (p.engCurveRhs r)) by ring,
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg (p.engCurveRhs r)])
      (Real.sqrt_le_one.mpr hle),
    Real.sq_sqrt hnn, engCurveRhs]

/-- Feasibility interval characterization for `OnEngagementSurface` (`eq:engagementSurface`):
a matching engagement angle `θ_eng` exists if and only if the intruder radial distance
`r = r_A - τ_eng ν` lies in `[r_T + ν ρ_A / (1 + ν), r_T + ν ρ_A / (1 - ν)]`. -/
theorem onEngagementSurface_range_iff (p : GameParams) (rA θA τEng : ℝ) :
    (∃ θEng, p.OnEngagementSurface rA θA τEng θEng) ↔
      0 ≤ τEng ∧ p.rT + p.nu / (1 + p.nu) * p.rhoA ≤ rA - τEng * p.nu ∧
        rA - τEng * p.nu ≤ p.rT + p.nu / (1 - p.nu) * p.rhoA := by
  set r := rA - τEng * p.nu
  constructor
  · rintro ⟨θEng, hτ, hrT, hsin⟩
    have hr0 : 0 < r := p.rT_pos.trans hrT
    have hden : 0 < 4 * p.beta * p.rhoA * r :=
      mul_pos (mul_pos (mul_pos (by norm_num) p.beta_pos) p.rhoA_pos) hr0
    have h0 : 0 ≤ Real.sin ((θEng - θA) / 2) ^ 2 := sq_nonneg _
    have h1 : Real.sin ((θEng - θA) / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    rw [hsin, le_div_iff₀ hden, zero_mul] at h0
    rw [hsin, div_le_iff₀ hden, one_mul] at h1
    have hsum1 : 0 < p.rT + p.gamma * p.rhoA + (r - p.beta * p.rhoA) := by
      nlinarith [p.rT_pos, p.gamma_pos, p.beta_pos, p.beta_lt_gamma, p.rhoA_pos]
    have hdiff1 : 0 ≤ p.rT + p.gamma * p.rhoA - (r - p.beta * p.rhoA) := by
      nlinarith [show (p.rT + p.gamma * p.rhoA) ^ 2 - (r - p.beta * p.rhoA) ^ 2 =
        (p.rT + p.gamma * p.rhoA + (r - p.beta * p.rhoA)) *
          (p.rT + p.gamma * p.rhoA - (r - p.beta * p.rhoA)) by ring]
    have hle : p.rT + p.gamma * p.rhoA ≤ r + p.beta * p.rhoA :=
      le_of_sq_le_sq (by linarith) (by have := p.beta_pos; have := p.rhoA_pos; positivity)
    exact ⟨hτ, by rw [← p.gamma_sub_beta_eq]; linarith, by rw [← p.gamma_add_beta_eq]; linarith⟩
  · rintro ⟨hτ, hlo, hhi⟩
    have hnu_pos : 0 < p.nu / (1 + p.nu) := div_pos p.nu_pos p.one_add_nu_pos
    have hrT : p.rT < r := by nlinarith [p.rhoA_pos]
    rw [← p.gamma_sub_beta_eq] at hlo
    rw [← p.gamma_add_beta_eq] at hhi
    rcases p.engCurveRhs_mem_Icc hlo hhi with ⟨_, hrhs_nn, hrhs_le⟩
    exact ⟨_, p.onEngagementSurface_engCurveRhs hτ rfl hrT hrhs_nn hrhs_le⟩

/-- Any pair `(τ_eng, θ_eng)` on `OnEngagementSurface` satisfies the sharp engagement-time bound
`τ_eng ≤ (r_A - r_T) / ν - ρ_A / (1 + ν)`. -/
theorem tauEng_le_of_onEngagementSurface (p : GameParams) {rA θA τEng θEng : ℝ}
    (h : p.OnEngagementSurface rA θA τEng θEng) :
    τEng ≤ (rA - p.rT) / p.nu - p.rhoA / (1 + p.nu) := by
  have hlo := ((p.onEngagementSurface_range_iff rA θA τEng).mp ⟨θEng, h⟩).2.1
  rw [le_sub_iff_add_le, le_div_iff₀ p.nu_pos]
  have h1 : p.nu / (1 + p.nu) * p.rhoA = p.rhoA / (1 + p.nu) * p.nu := by ring
  linarith

/-- Section III Remark 2 (`main.tex:429`): any `(τ_eng, θ_eng)` on `OnEngagementSurface` satisfies
`τ_eng < ρ_A / (1 + ν) + (r_A - r_T) / ν`. -/
theorem tauEng_lt_add_of_onEngagementSurface (p : GameParams) {rA θA τEng θEng : ℝ}
    (h : p.OnEngagementSurface rA θA τEng θEng) :
    τEng < p.rhoA / (1 + p.nu) + (rA - p.rT) / p.nu := by
  have hle := p.tauEng_le_of_onEngagementSurface h
  have hpos : 0 < p.rhoA / (1 + p.nu) := div_pos p.rhoA_pos p.one_add_nu_pos
  linarith

/-- On `OnEngagementSurface`, the Apollonius circle center lies at distance `r_T + γ ρ_A` from
the target center. -/
theorem norm_apolloniusCenter_eq_of_onEngagementSurface (p : GameParams)
    {rA θA τEng θEng : ℝ} (h : p.OnEngagementSurface rA θA τEng θEng) :
    ‖p.apolloniusCenter (p.radialIntruderPos rA θA τEng) (p.engagementPoint rA θA τEng θEng)‖ =
      p.rT + p.gamma * p.rhoA := by
  rw [apolloniusCenter_engagementPoint, radialIntruderPos_def, mul_comm p.nu τEng]
  have hpos : 0 < p.rT + p.gamma * p.rhoA := by
    have := p.rT_pos; have := p.gamma_pos; have := p.rhoA_pos; positivity
  have hr : 0 < rA - τEng * p.nu := p.rT_pos.trans h.2.1
  have hsq : ‖polarPoint (rA - τEng * p.nu) θA - (p.beta * p.rhoA) • unitDir θEng‖ ^ 2 =
      (p.rT + p.gamma * p.rhoA) ^ 2 := by
    rw [p.norm_sq_polarPoint_sub_smul_unitDir, h.2.2]
    field_simp [p.beta_pos.ne', p.rhoA_pos.ne', hr.ne']; ring
  exact (sq_eq_sq₀ (norm_nonneg _) hpos.le).mp hsq

/-- On `OnEngagementSurface`, the Apollonius circle center is nonzero. -/
theorem apolloniusCenter_ne_zero_of_onEngagementSurface (p : GameParams)
    {rA θA τEng θEng : ℝ} (h : p.OnEngagementSurface rA θA τEng θEng) :
    p.apolloniusCenter (p.radialIntruderPos rA θA τEng)
      (p.engagementPoint rA θA τEng θEng) ≠ 0 := by
  intro hz
  have hn := p.norm_apolloniusCenter_eq_of_onEngagementSurface h
  rw [hz, norm_zero] at hn
  have := p.rT_pos; have := p.gamma_pos; have := p.rhoA_pos; nlinarith

/-- On `OnEngagementSurface`, `captureLocation` has polar form `(r_T + 2γ ρ_A) • unitDir θ_C`. -/
theorem captureLocation_eq_captureRadius_smul_of_onEngagementSurface (p : GameParams)
    {rA θA τEng θEng : ℝ} (h : p.OnEngagementSurface rA θA τEng θEng) :
    p.captureLocation rA θA τEng θEng =
      p.captureRadius • unitDir (p.apolloniusCenterAngle (rA - τEng * p.nu) θA θEng) := by
  rw [p.captureLocation_eq_smul_unitDir, p.norm_apolloniusCenter_eq_of_onEngagementSurface h,
    captureRadius_def]; ring_nf

/-- On `OnEngagementSurface`, `‖captureLocation‖ = r_T + 2γ ρ_A = captureRadius`. -/
theorem norm_captureLocation_eq_captureRadius (p : GameParams) {rA θA τEng θEng : ℝ}
    (h : p.OnEngagementSurface rA θA τEng θEng) :
    ‖p.captureLocation rA θA τEng θEng‖ = p.captureRadius := by
  rw [p.norm_captureLocation_eq, p.norm_apolloniusCenter_eq_of_onEngagementSurface h,
    captureRadius_def]; ring

/-- On `OnEngagementSurface`, `captureLocation` lies on `p.captureCircle`. -/
theorem captureLocation_mem_captureCircle (p : GameParams) {rA θA τEng θEng : ℝ}
    (h : p.OnEngagementSurface rA θA τEng θEng) :
    p.captureLocation rA θA τEng θEng ∈ p.captureCircle := by
  rw [mem_captureCircle_iff]; exact p.norm_captureLocation_eq_captureRadius h

/-- `captureLocation` always lies on the engagement Apollonius circle. -/
theorem captureLocation_mem_apolloniusCircle (p : GameParams) (rA θA τEng θEng : ℝ) :
    p.captureLocation rA θA τEng θEng ∈
      p.apolloniusCircle (p.radialIntruderPos rA θA τEng) (p.engagementPoint rA θA τEng θEng) := by
  rw [mem_apolloniusCircle_iff_dist, captureLocation_def, dist_eq_norm, add_sub_cancel_left,
    p.apolloniusRadius_engagementPoint, norm_smul,
    Real.norm_of_nonneg (mul_nonneg p.gamma_pos.le p.rhoA_pos.le), norm_unitDir, mul_one]

/-- Every point `z` in the engagement Apollonius disk has `r_T ≤ ‖z‖` (never enters the open
target disk `Metric.ball 0 r_T`). -/
theorem rT_le_norm_of_mem_apolloniusDisk_onEngagementSurface (p : GameParams)
    {rA θA τEng θEng : ℝ} (h : p.OnEngagementSurface rA θA τEng θEng)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ p.apolloniusDisk (p.radialIntruderPos rA θA τEng)
      (p.engagementPoint rA θA τEng θEng)) :
    p.rT ≤ ‖z‖ := by
  rw [mem_apolloniusDisk_iff_dist, p.apolloniusRadius_engagementPoint] at hz
  have hc := p.norm_apolloniusCenter_eq_of_onEngagementSurface h
  set xC := p.apolloniusCenter (p.radialIntruderPos rA θA τEng) (p.engagementPoint rA θA τEng θEng)
  have htri : ‖xC‖ ≤ ‖z‖ + dist z xC := by
    rw [dist_comm, dist_eq_norm]; simpa [sub_add_cancel] using norm_add_le z (xC - z)
  linarith

/-- Every point `z` in the engagement Apollonius disk satisfies `‖z‖ ≤ captureRadius`. -/
theorem norm_le_captureRadius_of_mem_apolloniusDisk_onEngagementSurface (p : GameParams)
    {rA θA τEng θEng : ℝ} (h : p.OnEngagementSurface rA θA τEng θEng)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ p.apolloniusDisk (p.radialIntruderPos rA θA τEng)
      (p.engagementPoint rA θA τEng θEng)) :
    ‖z‖ ≤ p.captureRadius := by
  rw [mem_apolloniusDisk_iff_dist, p.apolloniusRadius_engagementPoint] at hz
  have hc := p.norm_apolloniusCenter_eq_of_onEngagementSurface h
  set xC := p.apolloniusCenter (p.radialIntruderPos rA θA τEng) (p.engagementPoint rA θA τEng θEng)
  have htri : ‖z‖ ≤ ‖xC‖ + dist z xC := by
    rw [dist_eq_norm]; simpa [add_sub_cancel] using norm_add_le xC (z - xC)
  rw [captureRadius_def]; linarith

/-- Under `StandingAssumptions`, every point of the engagement Apollonius disk lies strictly inside
the TSR outer boundary (`‖z‖ < r_T + ρ_T`). -/
theorem norm_lt_tsrOuterRadius_of_mem_apolloniusDisk (p : GameParams)
    (hAsm : p.StandingAssumptions) {rA θA τEng θEng : ℝ}
    (h : p.OnEngagementSurface rA θA τEng θEng) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ p.apolloniusDisk (p.radialIntruderPos rA θA τEng)
      (p.engagementPoint rA θA τEng θEng)) :
    ‖z‖ < p.tsrOuterRadius :=
  (p.norm_le_captureRadius_of_mem_apolloniusDisk_onEngagementSurface h hz).trans_lt
    hAsm.captureRadius_lt_tsrOuterRadius

/-- Under `StandingAssumptions`, the open Apollonius ball from an engagement-surface configuration
is entirely contained in the Target Sensing Region. -/
theorem openBall_apollonius_subset_targetSensingRegion (p : GameParams)
    (hAsm : p.StandingAssumptions) {rA θA τEng θEng : ℝ}
    (h : p.OnEngagementSurface rA θA τEng θEng) :
    Metric.ball (p.apolloniusCenter (p.radialIntruderPos rA θA τEng)
      (p.engagementPoint rA θA τEng θEng))
      (p.apolloniusRadius (p.radialIntruderPos rA θA τEng)
        (p.engagementPoint rA θA τEng θEng)) ⊆ p.targetSensingRegion := by
  intro z hz
  rw [Metric.mem_ball, p.apolloniusRadius_engagementPoint] at hz
  set xC := p.apolloniusCenter (p.radialIntruderPos rA θA τEng) (p.engagementPoint rA θA τEng θEng)
  have hc := p.norm_apolloniusCenter_eq_of_onEngagementSurface h
  have htri : ‖xC‖ ≤ ‖z‖ + dist z xC := by
    rw [dist_comm, dist_eq_norm]; simpa [sub_add_cancel] using norm_add_le z (xC - z)
  have hdisk : z ∈ p.apolloniusDisk (p.radialIntruderPos rA θA τEng)
      (p.engagementPoint rA θA τEng θEng) := by
    rw [mem_apolloniusDisk_iff_dist, p.apolloniusRadius_engagementPoint]; exact hz.le
  exact ⟨by linarith, (p.norm_lt_tsrOuterRadius_of_mem_apolloniusDisk hAsm h hdisk).le⟩

/-- On the engagement Apollonius disk, `captureLocation` is the unique point at maximum norm
`captureRadius`. -/
theorem norm_eq_captureRadius_iff_eq_captureLocation_of_mem_apolloniusDisk (p : GameParams)
    {rA θA τEng θEng : ℝ} (h : p.OnEngagementSurface rA θA τEng θEng)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ p.apolloniusDisk (p.radialIntruderPos rA θA τEng)
      (p.engagementPoint rA θA τEng θEng)) :
    ‖z‖ = p.captureRadius ↔ z = p.captureLocation rA θA τEng θEng := by
  let xC := p.apolloniusCenter (p.radialIntruderPos rA θA τEng) (p.engagementPoint rA θA τEng θEng)
  let θC := p.apolloniusCenterAngle (rA - τEng * p.nu) θA θEng
  have hc : ‖xC‖ = p.rT + p.gamma * p.rhoA := p.norm_apolloniusCenter_eq_of_onEngagementSurface h
  have hxp : p.captureLocation rA θA τEng θEng = p.captureRadius • unitDir θC :=
    p.captureLocation_eq_captureRadius_smul_of_onEngagementSurface h
  constructor
  · intro hzn
    rw [mem_apolloniusDisk_iff_dist, p.apolloniusRadius_engagementPoint, dist_eq_norm] at hz
    have hxC_pol : xC = (p.rT + p.gamma * p.rhoA) • unitDir θC := by
      dsimp [xC, θC]; rw [p.apolloniusCenter_engagementPoint_polar rA θA τEng θEng, hc]
    have hin : ⟪z, unitDir θC⟫_ℝ ≤ p.captureRadius := by
      simpa [norm_unitDir, mul_one, hzn] using real_inner_le_norm z (unitDir θC)
    have hc_pos : 0 < p.rT + p.gamma * p.rhoA := by
      have := p.rT_pos; have := p.gamma_pos; have := p.rhoA_pos; positivity
    have hnorm_zxC : ‖z - xC‖ ^ 2 = p.captureRadius ^ 2 -
        2 * (p.rT + p.gamma * p.rhoA) * ⟪z, unitDir θC⟫_ℝ + (p.rT + p.gamma * p.rhoA) ^ 2 := by
      rw [norm_sub_sq_real, hzn, hxC_pol, norm_smul, Real.norm_of_nonneg hc_pos.le,
        norm_unitDir, mul_one, real_inner_smul_right]; ring
    have hz_sq : ‖z - xC‖ ^ 2 ≤ (p.gamma * p.rhoA) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg p.gamma_pos.le p.rhoA_pos.le)).mpr hz
    have hin_ge : p.captureRadius ≤ ⟪z, unitDir θC⟫_ℝ := by
      rw [captureRadius_def] at hnorm_zxC ⊢; nlinarith
    have hdiff_sq : ‖z - p.captureRadius • unitDir θC‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hzn, norm_smul, Real.norm_of_nonneg p.captureRadius_pos.le,
        norm_unitDir, mul_one, real_inner_smul_right, le_antisymm hin hin_ge]; ring
    rw [hxp]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  · intro hz_eq; rw [hz_eq]; exact p.norm_captureLocation_eq_captureRadius h

/-- Under `StandingAssumptions`, a positive non-escape tolerance margin `ρ_T - 2γ ρ_A > 0`
always exists. -/
theorem exists_nonEscape_eps (p : GameParams) (hAsm : p.StandingAssumptions) :
    ∃ ε : ℝ, 0 < ε ∧ ε < p.rhoT - 2 * p.gamma * p.rhoA := by
  have hgap : 0 < p.rhoT - 2 * p.gamma * p.rhoA := sub_pos.mpr hAsm.two_gamma_mul_rhoA_lt_rhoT
  exact ⟨(p.rhoT - 2 * p.gamma * p.rhoA) / 2, by linarith, by linarith⟩

/-- Applying `ApolloniusCaptureProperty` (`lem:arXiv`) from any point on `OnEngagementSurface`
with `0 < ε < ρ_T - 2γ ρ_A` yields a non-anticipative feedback strategy capturing every `ν`-speed
intruder trajectory strictly inside `Metric.ball 0 p.tsrOuterRadius` and within `ε` of
non-breach. -/
theorem capture_on_engagementSurface_guarantees_nonEscape (p : GameParams)
    {rA θA τEng θEng ε : ℝ} (hSurf : p.OnEngagementSurface rA θA τEng θEng)
    (hProp : ApolloniusCaptureProperty)
    (hε_pos : 0 < ε) (hε_lt : ε < p.rhoT - 2 * p.gamma * p.rhoA) :
    ∃ strat : (ℝ → EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2),
      NonAnticipative strat ∧
      ∀ (xA : ℝ → EuclideanSpace ℝ (Fin 2)),
        Continuous xA → xA 0 = p.radialIntruderPos rA θA τEng →
        (∀ s t, 0 ≤ s → s ≤ t → dist (xA t) (xA s) ≤ p.nu * (t - s)) →
        strat xA 0 = p.engagementPoint rA θA τEng θEng ∧
        (∀ s t, 0 ≤ s → s ≤ t → dist (strat xA t) (strat xA s) ≤ t - s) ∧
        ∃ tCap : ℝ, 0 ≤ tCap ∧ strat xA tCap = xA tCap ∧
          p.rT - ε ≤ ‖xA tCap‖ ∧ ‖xA tCap‖ < p.tsrOuterRadius := by
  obtain ⟨strat, hnonant, hstrat⟩ := hProp p (p.radialIntruderPos rA θA τEng)
    (p.engagementPoint rA θA τEng θEng) ε hε_pos
  refine ⟨strat, hnonant, fun xA hcont hx0 hspeed ↦ ?_⟩
  rcases hstrat xA hcont hx0 hspeed with ⟨hs0, hsd, tCap, ht0, hcap, hdist⟩
  rw [p.apolloniusRadius_engagementPoint] at hdist
  have hc := p.norm_apolloniusCenter_eq_of_onEngagementSurface hSurf
  set xC := p.apolloniusCenter (p.radialIntruderPos rA θA τEng) (p.engagementPoint rA θA τEng θEng)
  have htri_lo : ‖xC‖ ≤ ‖xA tCap‖ + dist (xA tCap) xC := by
    rw [dist_comm, dist_eq_norm]; simpa [sub_add_cancel] using norm_add_le (xA tCap) (xC - xA tCap)
  have htri_hi : ‖xA tCap‖ ≤ ‖xC‖ + dist (xA tCap) xC := by
    rw [dist_eq_norm]; simpa [add_sub_cancel] using norm_add_le xC (xA tCap - xC)
  exact ⟨hs0, hsd, tCap, ht0, hcap, by linarith, by rw [tsrOuterRadius_def]; linarith⟩

/-! ### Maximum Angular Separation, Capturability & Rotational Symmetry -/

/-- Nonnegativity of `engRadius`. -/
lemma engRadius_nonneg (p : GameParams) (rA τEng θEng : ℝ) :
    0 ≤ p.engRadius rA τEng θEng := by
  rw [engRadius_def]
  exact Real.sqrt_nonneg _

/-- Squared formula for `engRadius`. -/
lemma engRadius_sq (p : GameParams) (rA τEng θEng : ℝ) :
    p.engRadius rA τEng θEng ^ 2 =
      (rA - τEng * p.nu) ^ 2 + p.rhoA ^ 2 + 2 * (rA - τEng * p.nu) * p.rhoA * Real.cos θEng := by
  rw [engRadius_def, Real.sq_sqrt]
  nlinarith [sq_nonneg ((rA - τEng * p.nu) + p.rhoA * Real.cos θEng),
    Real.cos_sq_add_sin_sq θEng, sq_nonneg (p.rhoA * Real.sin θEng)]

/-- Distance from origin to `p.engagementPoint rA θA τEng (θA + δ)` equals
`p.engRadius rA τEng δ`. -/
theorem norm_engagementPoint_eq_engRadius (p : GameParams) (rA θA τEng δ : ℝ) :
    ‖p.engagementPoint rA θA τEng (θA + δ)‖ = p.engRadius rA τEng δ := by
  have hsq : ‖p.engagementPoint rA θA τEng (θA + δ)‖ ^ 2 = p.engRadius rA τEng δ ^ 2 := by
    rw [engagementPoint_def, radialIntruderPos_def, mul_comm p.nu τEng, norm_add_sq_real,
      norm_sq_polarPoint, norm_smul, Real.norm_of_nonneg p.rhoA_pos.le, norm_unitDir, mul_one,
      polarPoint_def, real_inner_smul_left, real_inner_smul_right, inner_unitDir_unitDir,
      show θA - (θA + δ) = -δ by ring, Real.cos_neg, engRadius_sq]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (p.engRadius_nonneg rA τEng δ)).mp hsq

/-- Specialization of `norm_engagementPoint_eq_engRadius` at `θA = 0` (`Maxanglesep`). -/
theorem norm_engagementPoint_zero_eq_engRadius (p : GameParams) (rA τEng θEng : ℝ) :
    ‖p.engagementPoint rA 0 τEng θEng‖ = p.engRadius rA τEng θEng := by
  simpa using p.norm_engagementPoint_eq_engRadius rA 0 τEng θEng

/-- Sufficient target-radius condition `ρ_A / (1 + ν) ≤ r_T` ensuring every engagement point on
`OnEngagementSurface` lies in the intruder-relative right half-plane
`0 ≤ r_A - τ_eng ν + ρ_A cos(θ_eng - θ_A)`. -/
theorem nonneg_engX_of_onEngagementSurface (p : GameParams) {rA θA τEng θEng : ℝ}
    (hSurf : p.OnEngagementSurface rA θA τEng θEng)
    (hrT : p.rhoA / (1 + p.nu) ≤ p.rT) :
    0 ≤ rA - τEng * p.nu + p.rhoA * Real.cos (θEng - θA) := by
  set r := rA - τEng * p.nu
  set rMin := p.rT + (p.gamma - p.beta) * p.rhoA
  have hlo : rMin ≤ r := by
    have h1 := ((p.onEngagementSurface_range_iff rA θA τEng).mp ⟨θEng, hSurf⟩).2.1
    rwa [← p.gamma_sub_beta_eq] at h1
  have hrMin_pos : 0 < rMin := by
    have := p.rT_pos; have := sub_pos.mpr p.beta_lt_gamma; have := p.rhoA_pos; positivity
  have hr_pos : 0 < r := p.rT_pos.trans hSurf.2.1
  have hSurf_r : Real.sin ((θEng - θA) / 2) ^ 2 =
      ((p.rT + p.gamma * p.rhoA) ^ 2 - (r - p.beta * p.rhoA) ^ 2) /
        (4 * p.beta * p.rhoA * r) := hSurf.2.2
  have halg : 2 * p.beta * r * (r + p.rhoA * Real.cos (θEng - θA)) =
      (1 + 2 * p.beta) * r ^ 2 + p.beta ^ 2 * p.rhoA ^ 2 -
        (p.rT + p.gamma * p.rhoA) ^ 2 := by
    rw [cos_eq_one_sub_two_sin_sq_half, hSurf_r]
    field_simp [p.beta_pos.ne', p.rhoA_pos.ne', hr_pos.ne']
    ring
  have hrMin_id : (1 + 2 * p.beta) * rMin ^ 2 + p.beta ^ 2 * p.rhoA ^ 2 -
      (p.rT + p.gamma * p.rhoA) ^ 2 =
      2 * p.beta * rMin * (p.rT - p.rhoA / (1 + p.nu)) := by
    dsimp [rMin]
    rw [p.gamma_sub_beta_eq, p.beta_def, p.gamma_def, p.alpha_def]
    field_simp [p.one_sub_nu_sq_pos.ne', p.one_add_nu_pos.ne']
    ring
  have hnonneg_base : 0 ≤ 2 * p.beta * rMin * (p.rT - p.rhoA / (1 + p.nu)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.beta_pos.le) hrMin_pos.le)
      (sub_nonneg.mpr hrT)
  have hquad : (1 + 2 * p.beta) * rMin ^ 2 ≤ (1 + 2 * p.beta) * r ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hlo) (by linarith [p.beta_pos])
  have hprod : 0 ≤ 2 * p.beta * r * (r + p.rhoA * Real.cos (θEng - θA)) := by linarith
  have hbr : 0 < 2 * p.beta * r := mul_pos (mul_pos (by norm_num) p.beta_pos) hr_pos
  exact nonneg_of_mul_nonneg_right hprod hbr

/-- Polar recovery of `engagementPoint rA 0 τEng θEng` as `engRadius • unitDir engPhi` in the right
half-plane `0 ≤ r_A - τ_eng ν + ρ_A cos θ_eng` with `0 < engRadius`. -/
theorem engagementPoint_eq_engRadius_smul_unitDir_engPhi (p : GameParams) {rA τEng θEng : ℝ}
    (hpos : 0 < p.engRadius rA τEng θEng)
    (hx : 0 ≤ rA - τEng * p.nu + p.rhoA * Real.cos θEng) :
    p.engagementPoint rA 0 τEng θEng =
      p.engRadius rA τEng θEng • unitDir (p.engPhi rA τEng θEng) := by
  set rE := p.engRadius rA τEng θEng
  set x0 := rA - τEng * p.nu + p.rhoA * Real.cos θEng
  set y0 := p.rhoA * Real.sin θEng
  have hnorm_sq : x0 ^ 2 + y0 ^ 2 = rE ^ 2 := by
    dsimp [x0, y0, rE]
    rw [p.engRadius_sq]
    nlinarith [Real.cos_sq_add_sin_sq θEng]
  have hy_le : |y0 / rE| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    have hsq : y0 ^ 2 ≤ rE ^ 2 := by nlinarith [sq_nonneg x0]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hpos.le)
  have hsin : Real.sin (p.engPhi rA τEng θEng) = y0 / rE := by
    rw [engPhi_def]
    exact Real.sin_arcsin (abs_le.mp hy_le).1 (abs_le.mp hy_le).2
  have hcos : Real.cos (p.engPhi rA τEng θEng) = x0 / rE := by
    rw [engPhi_def, Real.cos_arcsin]
    have h1 : 1 - (y0 / rE) ^ 2 = (x0 / rE) ^ 2 := by
      field_simp [hpos.ne']
      linarith
    rw [h1, Real.sqrt_sq (div_nonneg hx hpos.le)]
  apply planar_ext
  · simp only [engagementPoint_def, radialIntruderPos_def, polarPoint_def, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, Real.cos_zero, mul_one, mul_comm p.nu τEng]
    rw [hcos, mul_div_cancel₀ _ hpos.ne']
  · simp only [engagementPoint_def, radialIntruderPos_def, polarPoint_def, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, unitDir_apply_one, Real.sin_zero, mul_zero, zero_add]
    rw [hsin, mul_div_cancel₀ _ hpos.ne']

end GameParams

/-- Geodesic angular separation equals `Real.arccos (Real.cos (θ₁ - θ₂))`. -/
theorem angularDist_eq_arccos_cos (θ₁ θ₂ : ℝ) :
    angularDist θ₁ θ₂ = Real.arccos (Real.cos (θ₁ - θ₂)) := by
  rw [angularDist_def]
  set δ := Real.arctan2 (Real.sin (θ₁ - θ₂)) (Real.cos (θ₁ - θ₂))
  have hcos : Real.cos |δ| = Real.cos (θ₁ - θ₂) := by
    rw [Real.cos_abs]
    have hnorm : Real.sqrt (Real.cos (θ₁ - θ₂) ^ 2 + Real.sin (θ₁ - θ₂) ^ 2) = 1 := by
      rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
    simpa [hnorm] using Real.norm_mul_cos_arctan2 (Real.sin (θ₁ - θ₂)) (Real.cos (θ₁ - θ₂))
  have hm := Real.arctan2_mem_Ioc (Real.sin (θ₁ - θ₂)) (Real.cos (θ₁ - θ₂))
  rw [← hcos, Real.arccos_cos (abs_nonneg _) (abs_le.mpr ⟨hm.1.le, hm.2⟩)]

/-- Symmetry of geodesic angular separation `angularDist`. -/
theorem angularDist_symm (θ₁ θ₂ : ℝ) : angularDist θ₁ θ₂ = angularDist θ₂ θ₁ := by
  rw [angularDist_eq_arccos_cos, angularDist_eq_arccos_cos,
    show θ₁ - θ₂ = -(θ₂ - θ₁) by ring, Real.cos_neg]

/-- Reflection identity `angularDist (-θ) 0 = angularDist θ 0`. -/
theorem angularDist_neg_zero (θ : ℝ) : angularDist (-θ) 0 = angularDist θ 0 := by
  rw [angularDist_eq_arccos_cos, angularDist_eq_arccos_cos, sub_zero, sub_zero, Real.cos_neg]

/-- Translation invariance `angularDist (θ₁ - α) (θ₂ - α) = angularDist θ₁ θ₂`. -/
theorem angularDist_sub_right (θ₁ θ₂ α : ℝ) :
    angularDist (θ₁ - α) (θ₂ - α) = angularDist θ₁ θ₂ := by
  simp [angularDist_def]

/-- Upper bound `angularDist θ₁ θ₂ ≤ π`. -/
theorem angularDist_le_pi (θ₁ θ₂ : ℝ) : angularDist θ₁ θ₂ ≤ Real.pi := by
  rw [angularDist_eq_arccos_cos]
  exact Real.arccos_le_pi _

/-- Cosine comparison equivalence: `angularDist θ₁ θ₂ ≤ α ↔ Real.cos α ≤ Real.cos (θ₁ - θ₂)`
for `α ∈ [0, π]`. -/
theorem angularDist_le_iff_cos_le {θ₁ θ₂ α : ℝ} (h0 : 0 ≤ α) (hpi : α ≤ Real.pi) :
    angularDist θ₁ θ₂ ≤ α ↔ Real.cos α ≤ Real.cos (θ₁ - θ₂) := by
  rw [angularDist_eq_arccos_cos]
  conv_lhs => rhs; rw [← Real.arccos_cos h0 hpi]
  exact Real.strictAntiOn_arccos.le_iff_ge
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- Triangle inequality for `angularDist`. -/
theorem angularDist_triangle (θ₁ θ₂ θ₃ : ℝ) :
    angularDist θ₁ θ₃ ≤ angularDist θ₁ θ₂ + angularDist θ₂ θ₃ := by
  set δ₁ := Real.arctan2 (Real.sin (θ₁ - θ₂)) (Real.cos (θ₁ - θ₂))
  set δ₂ := Real.arctan2 (Real.sin (θ₂ - θ₃)) (Real.cos (θ₂ - θ₃))
  by_cases hsum : Real.pi ≤ |δ₁| + |δ₂|
  · exact (angularDist_le_pi θ₁ θ₃).trans hsum
  · push Not at hsum
    have hnorm1 : Real.sqrt (Real.cos (θ₁ - θ₂) ^ 2 + Real.sin (θ₁ - θ₂) ^ 2) = 1 := by
      rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
    have hnorm2 : Real.sqrt (Real.cos (θ₂ - θ₃) ^ 2 + Real.sin (θ₂ - θ₃) ^ 2) = 1 := by
      rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
    have hcos1 : Real.cos δ₁ = Real.cos (θ₁ - θ₂) := by
      simpa [hnorm1] using Real.norm_mul_cos_arctan2 (Real.sin (θ₁ - θ₂)) (Real.cos (θ₁ - θ₂))
    have hsin1 : Real.sin δ₁ = Real.sin (θ₁ - θ₂) := by
      simpa [hnorm1] using Real.norm_mul_sin_arctan2 (Real.sin (θ₁ - θ₂)) (Real.cos (θ₁ - θ₂))
    have hcos2 : Real.cos δ₂ = Real.cos (θ₂ - θ₃) := by
      simpa [hnorm2] using Real.norm_mul_cos_arctan2 (Real.sin (θ₂ - θ₃)) (Real.cos (θ₂ - θ₃))
    have hsin2 : Real.sin δ₂ = Real.sin (θ₂ - θ₃) := by
      simpa [hnorm2] using Real.norm_mul_sin_arctan2 (Real.sin (θ₂ - θ₃)) (Real.cos (θ₂ - θ₃))
    have h13 : θ₁ - θ₃ = (θ₁ - θ₂) + (θ₂ - θ₃) := by ring
    have hsin_eq : Real.sin (θ₁ - θ₃) = Real.sin (δ₁ + δ₂) := by
      rw [h13, Real.sin_add, Real.sin_add, hsin1, hsin2, hcos1, hcos2]
    have hcos_eq : Real.cos (θ₁ - θ₃) = Real.cos (δ₁ + δ₂) := by
      rw [h13, Real.cos_add, Real.cos_add, hsin1, hsin2, hcos1, hcos2]
    have hm1 : |δ₁ + δ₂| ≤ |δ₁| + |δ₂| := abs_add_le δ₁ δ₂
    have hmem : δ₁ + δ₂ ∈ Set.Ioc (-Real.pi) Real.pi := by
      rcases abs_lt.mp (hm1.trans_lt hsum) with ⟨hlo, hhi⟩
      exact ⟨hlo, hhi.le⟩
    change |Real.arctan2 (Real.sin (θ₁ - θ₃)) (Real.cos (θ₁ - θ₃))| ≤ |δ₁| + |δ₂|
    rw [hsin_eq, hcos_eq, Real.arctan2_sin_cos hmem]
    exact hm1

namespace GameParams

/-- Exact law-of-cosines reachability equivalence in the right half-plane
`0 ≤ r_A - τ_eng ν + ρ_A cos δ`. -/
theorem dist_polarPoint_engagementPoint_le_iff (p : GameParams) {rA θA τEng δ r θD : ℝ}
    (hr : 0 < r) (hrE : 0 < p.engRadius rA τEng δ) (hτ : 0 ≤ τEng)
    (hx : 0 ≤ rA - τEng * p.nu + p.rhoA * Real.cos δ) :
    dist (polarPoint r θD) (p.engagementPoint rA θA τEng (θA + δ)) ≤ τEng ↔
      |p.engRadius rA τEng δ - r| ≤ τEng ∧
        angularDist θD (θA + p.engPhi rA τEng δ) ≤
          Real.arccos ((p.engRadius rA τEng δ ^ 2 + r ^ 2 - τEng ^ 2) /
            (2 * p.engRadius rA τEng δ * r)) := by
  set rE := p.engRadius rA τEng δ
  set φE := p.engPhi rA τEng δ
  have hrot_eng : p.engagementPoint rA θA τEng (θA + δ) =
      planarRot θA (p.engagementPoint rA 0 τEng δ) := by
    rw [engagementPoint_def, engagementPoint_def, radialIntruderPos_def, radialIntruderPos_def,
      polarPoint_def, polarPoint_def, map_add, map_smul, map_smul, planarRot_unitDir,
      planarRot_unitDir, add_zero]
  have hrot_D : polarPoint r θD = planarRot θA (polarPoint r (θD - θA)) := by
    rw [polarPoint_def, polarPoint_def, map_smul, planarRot_unitDir, add_sub_cancel]
  rw [hrot_D, hrot_eng, (planarRot θA).isometry.dist_eq,
    p.engagementPoint_eq_engRadius_smul_unitDir_engPhi hrE hx]
  have hnorm_diff : dist (polarPoint r (θD - θA)) (rE • unitDir φE) ^ 2 =
      r ^ 2 + rE ^ 2 - 2 * rE * r * Real.cos (θD - (θA + φE)) := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_sq_polarPoint, norm_smul, Real.norm_of_nonneg hrE.le,
      norm_unitDir, mul_one, polarPoint_def, real_inner_smul_left, real_inner_smul_right,
      inner_unitDir_unitDir, show θD - θA - φE = θD - (θA + φE) by ring]
    ring
  have hden : 0 < 2 * rE * r := mul_pos (mul_pos (by norm_num) hrE) hr
  have hsq : dist (polarPoint r (θD - θA)) (rE • unitDir φE) ≤ τEng ↔
      (rE ^ 2 + r ^ 2 - τEng ^ 2) / (2 * rE * r) ≤ Real.cos (θD - (θA + φE)) := by
    rw [← sq_le_sq₀ dist_nonneg hτ, hnorm_diff, div_le_iff₀ hden]
    constructor <;> intro h <;> linarith
  have htri : |rE - r| ≤ τEng ↔ (rE ^ 2 + r ^ 2 - τEng ^ 2) / (2 * rE * r) ≤ 1 := by
    rw [div_le_iff₀ hden, one_mul, ← sq_le_sq₀ (abs_nonneg (rE - r)) hτ, sq_abs]
    constructor <;> intro h <;> linarith
  rw [hsq, htri]
  set q := (rE ^ 2 + r ^ 2 - τEng ^ 2) / (2 * rE * r)
  constructor
  · intro hcos
    have hle1 : q ≤ 1 := hcos.trans (Real.cos_le_one _)
    refine ⟨hle1, ?_⟩
    rw [angularDist_le_iff_cos_le (Real.arccos_nonneg _) (Real.arccos_le_pi _)]
    by_cases hm1 : -1 ≤ q
    · rwa [Real.cos_arccos hm1 hle1]
    · rw [Real.arccos_of_le_neg_one (not_le.mp hm1).le, Real.cos_pi]
      exact Real.neg_one_le_cos _
  · rintro ⟨hle1, hang⟩
    rw [angularDist_le_iff_cos_le (Real.arccos_nonneg _) (Real.arccos_le_pi _)] at hang
    by_cases hm1 : -1 ≤ q
    · rwa [Real.cos_arccos hm1 hle1] at hang
    · exact (not_le.mp hm1).le.trans (Real.neg_one_le_cos _)

/-- Under the right-half-plane condition `0 ≤ r_A - τ_eng ν + ρ_A cos δ` and `0 ≤ sin δ`,
reachability of `engagementPoint rA θA τEng (θA + δ)` implies `angularDist θD θA ≤ thetaMax`. -/
theorem angularDist_le_thetaMax_of_dist_le (p : GameParams) {rA θA τEng δ r θD : ℝ}
    (hr : 0 < r) (hrE : 0 < p.engRadius rA τEng δ) (hτ : 0 ≤ τEng)
    (hx : 0 ≤ rA - τEng * p.nu + p.rhoA * Real.cos δ) (hsin : 0 ≤ Real.sin δ)
    (hreach : dist (polarPoint r θD) (p.engagementPoint rA θA τEng (θA + δ)) ≤ τEng) :
    angularDist θD θA ≤ p.thetaMax rA τEng δ r := by
  have hiff := (p.dist_polarPoint_engagementPoint_le_iff hr hrE hτ hx).mp hreach
  have htri : angularDist θD θA ≤
      angularDist θD (θA + p.engPhi rA τEng δ) + angularDist (θA + p.engPhi rA τEng δ) θA :=
    angularDist_triangle _ _ _
  have hphi_nn : 0 ≤ p.engPhi rA τEng δ := by
    rw [engPhi_def]
    exact Real.arcsin_nonneg.mpr (div_nonneg (mul_nonneg p.rhoA_pos.le hsin) hrE.le)
  have hphi_le : p.engPhi rA τEng δ ≤ Real.pi / 2 := by
    rw [engPhi_def]
    exact Real.arcsin_le_pi_div_two _
  have hang_phi : angularDist (θA + p.engPhi rA τEng δ) θA = p.engPhi rA τEng δ := by
    rw [angularDist_def, show θA + p.engPhi rA τEng δ - θA = p.engPhi rA τEng δ by ring,
      Real.arctan2_sin_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      abs_of_nonneg hphi_nn]
  rw [thetaMax_def]
  linarith [hiff.2]

/-! ### Rotational Symmetry (`rem:OmegaD`) -/

/-- Rotational shift of `capturableSet` to `θ_D = 0` (`rem:OmegaD`). -/
theorem mem_capturableSet_iff_sub (p : GameParams) (thetaMaxOpt : ℝ → ℝ → ℝ)
    (r θD rA θA : ℝ) :
    (rA, θA) ∈ p.capturableSet thetaMaxOpt r θD ↔
      (rA, θA - θD) ∈ p.capturableSet thetaMaxOpt r 0 := by
  rw [mem_capturableSet_iff, mem_capturableSet_iff, ← angularDist_sub_right θA θD θD, sub_self]

/-- Circular rotation invariance of `capturableSet` (`rem:OmegaD`). -/
theorem mem_capturableSet_add_iff (p : GameParams) (thetaMaxOpt : ℝ → ℝ → ℝ)
    (r θD rA θA α : ℝ) :
    (rA, θA + α) ∈ p.capturableSet thetaMaxOpt r (θD + α) ↔
      (rA, θA) ∈ p.capturableSet thetaMaxOpt r θD := by
  simp [mem_capturableSet_iff, angularDist_add_right]

/-- Reflection symmetry of `capturableSet` about `θ_D` (`rem:OmegaD`). -/
theorem mem_capturableSet_symm_about (p : GameParams) (thetaMaxOpt : ℝ → ℝ → ℝ)
    (r θD rA δ : ℝ) :
    (rA, θD + δ) ∈ p.capturableSet thetaMaxOpt r θD ↔
      (rA, θD - δ) ∈ p.capturableSet thetaMaxOpt r θD := by
  have h1 : angularDist (θD + δ) θD = angularDist δ 0 := by simp [angularDist_def]
  have h2 : angularDist (θD - δ) θD = angularDist (-δ) 0 := by
    simp only [angularDist_def, sub_zero]
    ring_nf
  rw [mem_capturableSet_iff, mem_capturableSet_iff, h1, h2, angularDist_neg_zero]

/-- Planar rotation `planarRot θ_D` maps `polarPoint r_A (θ_A - θ_D)` to `polarPoint r_A θ_A`. -/
theorem polarPoint_eq_planarRot (rA θA θD : ℝ) :
    polarPoint rA θA = planarRot θD (polarPoint rA (θA - θD)) := by
  rw [polarPoint_def, polarPoint_def, map_smul, planarRot_unitDir, add_sub_cancel]

/-! ### Center & Near-Center Capturability (`main.tex:234, 489, 518, 822`) -/

private lemma two_rhoA_div_one_add_nu_lt_rhoT_div_nu (p : GameParams)
    (hAsm : p.StandingAssumptions) :
    2 * p.rhoA / (1 + p.nu) < p.rhoT / p.nu := by
  have h1 := hAsm.one_add_two_gamma_mul_rhoA_le
  have hlt : 2 * p.nu / (1 + p.nu) < 1 + 2 * p.gamma := by
    rw [p.two_gamma_eq]
    have hsq : 1 - p.nu ^ 2 = (1 - p.nu) * (1 + p.nu) := by ring
    have hcmp : 2 * p.nu / (1 + p.nu) ≤ 2 * p.nu / (1 - p.nu ^ 2) := by
      rw [hsq]
      have hden : (1 - p.nu) * (1 + p.nu) ≤ 1 + p.nu := by nlinarith [p.nu_pos, p.one_add_nu_pos]
      have hpos_sq : 0 < (1 - p.nu) * (1 + p.nu) := by rw [← hsq]; exact p.one_sub_nu_sq_pos
      exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) p.nu_pos.le) hpos_sq hden
    linarith
  have hmul : 2 * p.nu / (1 + p.nu) * p.rhoA < p.rhoT := by nlinarith [p.rhoA_pos]
  rw [div_lt_div_iff₀ p.one_add_nu_pos p.nu_pos]
  rw [div_mul_eq_mul_div, div_lt_iff₀ p.one_add_nu_pos] at hmul
  linarith

private lemma firstIntruder_radial_and_engPoint_pi (p : GameParams) (θA : ℝ) :
    let τ₁ := p.rhoT / p.nu - p.rhoA / (1 + p.nu)
    p.tsrOuterRadius - τ₁ * p.nu = p.rT + (p.gamma - p.beta) * p.rhoA ∧
      p.engagementPoint p.tsrOuterRadius θA τ₁ (θA + Real.pi) =
        (p.rT - p.rhoA / (1 + p.nu)) • unitDir θA := by
  intro τ₁
  have hr_eq : p.tsrOuterRadius - τ₁ * p.nu = p.rT + (p.gamma - p.beta) * p.rhoA := by
    dsimp [τ₁]
    rw [tsrOuterRadius_def, p.gamma_sub_beta_eq]
    field_simp [p.nu_pos.ne', p.one_add_nu_pos.ne']
    ring
  have hu_pi : unitDir (θA + Real.pi) = -unitDir θA := by
    apply planar_ext <;> simp [Real.cos_add_pi, Real.sin_add_pi]
  have heng_eq : p.engagementPoint p.tsrOuterRadius θA τ₁ (θA + Real.pi) =
      (p.rT - p.rhoA / (1 + p.nu)) • unitDir θA := by
    rw [engagementPoint_def, radialIntruderPos_def, mul_comm p.nu τ₁, hr_eq, polarPoint_def,
      hu_pi, smul_neg, ← sub_eq_add_neg, ← sub_smul, p.gamma_sub_beta_eq]
    congr 1
    field_simp [p.one_add_nu_pos.ne']
    ring
  exact ⟨hr_eq, heng_eq⟩

/-- First-intruder engagement from the origin (`main.tex:234, 489, 822`): at
`τ₁ = ρ_T / ν - ρ_A / (1 + ν)` and `θ_eng = θ_A + π`, the defender engages on
`OnEngagementSurface`, captures at `captureRadius • unitDir θ_A` with full-information capture
duration `ρ_A / (1 - ν)`, and completes capture at `t = ρ_T / ν + 2γ ρ_A`. -/
theorem firstIntruder_engagement_and_capture (p : GameParams)
    (hAsm : p.StandingAssumptions) (θA : ℝ) :
    let τ₁ := p.rhoT / p.nu - p.rhoA / (1 + p.nu)
    0 < τ₁ ∧
      p.OnEngagementSurface p.tsrOuterRadius θA τ₁ (θA + Real.pi) ∧
      dist (p.engagementPoint p.tsrOuterRadius θA τ₁ (θA + Real.pi)) 0 ≤ τ₁ ∧
      p.apolloniusCenter (p.radialIntruderPos p.tsrOuterRadius θA τ₁)
        (p.engagementPoint p.tsrOuterRadius θA τ₁ (θA + Real.pi)) =
        (p.rT + p.gamma * p.rhoA) • unitDir θA ∧
      p.captureLocation p.tsrOuterRadius θA τ₁ (θA + Real.pi) = p.captureRadius • unitDir θA ∧
      p.captureDurationExact (θA + Real.pi)
        (p.apolloniusCenterAngle (p.tsrOuterRadius - τ₁ * p.nu) θA (θA + Real.pi)) =
        p.rhoA / (1 - p.nu) ∧
      τ₁ + p.captureDurationExact (θA + Real.pi)
        (p.apolloniusCenterAngle (p.tsrOuterRadius - τ₁ * p.nu) θA (θA + Real.pi)) =
        p.rhoT / p.nu + 2 * p.gamma * p.rhoA ∧
      (p.rhoT / p.nu + 2 * p.gamma * p.rhoA) - τ₁ = p.rhoA / (1 - p.nu) := by
  intro τ₁
  have h2 := p.two_rhoA_div_one_add_nu_lt_rhoT_div_nu hAsm
  have hpos_frac : 0 < p.rhoA / (1 + p.nu) := div_pos p.rhoA_pos p.one_add_nu_pos
  have hfrac2 : 2 * p.rhoA / (1 + p.nu) = 2 * (p.rhoA / (1 + p.nu)) := by ring
  have hτ_pos : 0 < τ₁ := by dsimp [τ₁]; linarith
  obtain ⟨hr_eq, heng_eq⟩ := p.firstIntruder_radial_and_engPoint_pi θA
  have hSurf : p.OnEngagementSurface p.tsrOuterRadius θA τ₁ (θA + Real.pi) := by
    rw [onEngagementSurface_iff, hr_eq, show (θA + Real.pi - θA) / 2 = Real.pi / 2 by ring,
      Real.sin_pi_div_two, one_pow]
    refine ⟨hτ_pos.le, by
      have : 0 < (p.gamma - p.beta) * p.rhoA := mul_pos (sub_pos.mpr p.beta_lt_gamma) p.rhoA_pos
      linarith, ?_⟩
    have hden : 4 * p.beta * p.rhoA * (p.rT + (p.gamma - p.beta) * p.rhoA) ≠ 0 := by
      have := p.rT_pos; have := p.beta_pos
      have := sub_pos.mpr p.beta_lt_gamma; have := p.rhoA_pos; positivity
    rw [eq_div_iff hden]; ring
  have hu_pi : unitDir (θA + Real.pi) = -unitDir θA := by
    apply planar_ext <;> simp [Real.cos_add_pi, Real.sin_add_pi]
  have hreach : dist (p.engagementPoint p.tsrOuterRadius θA τ₁ (θA + Real.pi)) 0 ≤ τ₁ := by
    rw [dist_zero_right, heng_eq, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by dsimp [τ₁]; linarith [p.rT_pos],
      by dsimp [τ₁]; linarith [hAsm.rT_le_rhoT_div_nu]⟩
  have hxC : p.apolloniusCenter (p.radialIntruderPos p.tsrOuterRadius θA τ₁)
      (p.engagementPoint p.tsrOuterRadius θA τ₁ (θA + Real.pi)) =
      (p.rT + p.gamma * p.rhoA) • unitDir θA := by
    rw [apolloniusCenter_engagementPoint, radialIntruderPos_def, mul_comm p.nu τ₁, hr_eq,
      polarPoint_def, hu_pi, smul_neg, sub_neg_eq_add, ← add_smul]
    congr 1; ring
  have hθC_dir : unitDir (p.apolloniusCenterAngle (p.tsrOuterRadius - τ₁ * p.nu) θA
      (θA + Real.pi)) = unitDir θA := by
    have hposC : 0 < p.rT + p.gamma * p.rhoA := by
      have := p.rT_pos; have := p.gamma_pos; have := p.rhoA_pos; positivity
    have hnormC : ‖(p.rT + p.gamma * p.rhoA) • unitDir θA‖ = p.rT + p.gamma * p.rhoA := by
      rw [norm_smul, Real.norm_of_nonneg hposC.le, norm_unitDir, mul_one]
    have hpol := p.apolloniusCenter_engagementPoint_polar p.tsrOuterRadius θA τ₁ (θA + Real.pi)
    rw [hxC, hnormC] at hpol
    exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) hposC.ne' hpol.symm
  have hxp : p.captureLocation p.tsrOuterRadius θA τ₁ (θA + Real.pi) =
      p.captureRadius • unitDir θA := by
    rw [captureLocation_def, hxC, hθC_dir, ← add_smul, captureRadius_def]; congr 1; ring
  have hcos_eq : Real.cos (θA + Real.pi -
      p.apolloniusCenterAngle (p.tsrOuterRadius - τ₁ * p.nu) θA (θA + Real.pi)) = -1 := by
    have hinner := inner_unitDir_unitDir (θA + Real.pi)
      (p.apolloniusCenterAngle (p.tsrOuterRadius - τ₁ * p.nu) θA (θA + Real.pi))
    rw [← hinner, hθC_dir, hu_pi, inner_neg_left, real_inner_self_eq_norm_sq, norm_unitDir,
      one_pow]
  have hdur : p.captureDurationExact (θA + Real.pi)
      (p.apolloniusCenterAngle (p.tsrOuterRadius - τ₁ * p.nu) θA (θA + Real.pi)) =
      p.rhoA / (1 - p.nu) := by
    rw [captureDurationExact_def, hcos_eq,
      show 1 + p.nu ^ 2 - 2 * p.nu * (-1) = (1 + p.nu) ^ 2 by ring,
      Real.sqrt_sq p.one_add_nu_pos.le, mul_right_comm, p.alpha_mul_one_add_nu, div_eq_inv_mul]
  have hsum : τ₁ + p.captureDurationExact (θA + Real.pi)
      (p.apolloniusCenterAngle (p.tsrOuterRadius - τ₁ * p.nu) θA (θA + Real.pi)) =
      p.rhoT / p.nu + 2 * p.gamma * p.rhoA := by
    rw [hdur]; dsimp [τ₁]; rw [p.two_gamma_eq]
    field_simp [p.one_sub_nu_pos.ne', p.one_add_nu_pos.ne',
      p.one_sub_nu_sq_pos.ne', p.nu_pos.ne']
    ring
  exact ⟨hτ_pos, hSurf, hreach, hxC, hxp, hdur, hsum, by linarith [hdur, hsum]⟩

private lemma engCurve_norm_sq (p : GameParams) {r : ℝ} (hr0 : 0 < r)
    (hrhs_nn : 0 ≤ p.engCurveRhs r) (hrhs_le : p.engCurveRhs r ≤ 1) :
    ‖polarPoint r 0 + p.rhoA • unitDir (2 * Real.arcsin (Real.sqrt (p.engCurveRhs r)))‖ ^ 2 =
      (r / p.nu) ^ 2 - (p.rT ^ 2 + 2 * p.rT * p.gamma * p.rhoA) / p.beta := by
  set th := 2 * Real.arcsin (Real.sqrt (p.engCurveRhs r))
  have hcos : Real.cos th = 1 - 2 * p.engCurveRhs r := by
    dsimp [th]
    rw [cos_eq_one_sub_two_sin_sq_half, mul_div_cancel_left₀ _ two_ne_zero,
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg (p.engCurveRhs r)])
        (Real.sqrt_le_one.mpr hrhs_le), Real.sq_sqrt hrhs_nn]
  have hsq : ‖polarPoint r 0 + p.rhoA • unitDir th‖ ^ 2 =
      r ^ 2 + p.rhoA ^ 2 + 2 * r * p.rhoA * Real.cos th := by
    rw [norm_add_sq_real, norm_sq_polarPoint, norm_smul, Real.norm_of_nonneg p.rhoA_pos.le,
      norm_unitDir, mul_one, polarPoint_def, real_inner_smul_left, real_inner_smul_right,
      inner_unitDir_unitDir, zero_sub, Real.cos_neg]; ring
  rw [hsq, hcos, engCurveRhs, p.beta_def, p.gamma_def, p.alpha_def]
  field_simp [p.one_sub_nu_sq_pos.ne', p.nu_pos.ne', hr0.ne', p.rhoA_pos.ne']; ring

private lemma engCurve_dist_bound (p : GameParams) (hAsm : p.StandingAssumptions)
    (hrT : p.rT < p.rhoA / (1 + p.nu)) {r rD : ℝ}
    (hr : r ∈ Set.Icc (p.rT + (p.gamma - p.beta) * p.rhoA)
      (p.rT + (p.gamma + p.beta) * p.rhoA))
    (hr0 : 0 < r) (hrhs_nn : 0 ≤ p.engCurveRhs r) (hrhs_le : p.engCurveRhs r ≤ 1)
    (hy_lo : p.rhoT / p.nu - 2 * p.rhoA / (1 + p.nu) + p.rT < rD)
    (hy_hi : rD ≤ p.rhoT / p.nu - p.rT) :
    |‖polarPoint r 0 + p.rhoA • unitDir (2 * Real.arcsin (Real.sqrt (p.engCurveRhs r)))‖ - rD| ≤
      (p.tsrOuterRadius - r) / p.nu := by
  set c := polarPoint r 0 + p.rhoA • unitDir (2 * Real.arcsin (Real.sqrt (p.engCurveRhs r)))
  set rMin := p.rT + (p.gamma - p.beta) * p.rhoA
  set τ := (p.tsrOuterRadius - r) / p.nu
  have hcsq := p.engCurve_norm_sq hr0 hrhs_nn hrhs_le
  have hlo_bound : rD - ‖c‖ ≤ τ := by
    by_cases hsub : r - (1 + p.nu) * p.rT ≤ 0
    · have hτ_ge : p.rhoT / p.nu - p.rT ≤ τ := by
        dsimp [τ]; rw [tsrOuterRadius_def, le_div_iff₀ p.nu_pos, sub_mul,
          div_mul_cancel₀ _ p.nu_pos.ne']; nlinarith [p.nu_pos]
      linarith [norm_nonneg c]
    · push Not at hsub
      have hpos_lin : 0 < (r - (1 + p.nu) * p.rT) / p.nu := div_pos hsub p.nu_pos
      have hdiff : ‖c‖ ^ 2 - ((r - (1 + p.nu) * p.rT) / p.nu) ^ 2 =
          2 * (1 + p.nu) * p.rT / p.nu ^ 2 * (r - rMin) := by
        rw [hcsq]; dsimp [rMin]; rw [p.gamma_sub_beta_eq, p.beta_def, p.gamma_def, p.alpha_def]
        field_simp [p.nu_pos.ne', p.one_add_nu_pos.ne', p.one_sub_nu_sq_pos.ne']; ring
      have hpos_c : 0 ≤ 2 * (1 + p.nu) * p.rT / p.nu ^ 2 := by
        have := p.one_add_nu_pos; have := p.rT_pos; have := p.nu_pos; positivity
      have hlin : (r - (1 + p.nu) * p.rT) / p.nu ≤ ‖c‖ :=
        (sq_le_sq₀ hpos_lin.le (norm_nonneg _)).mp
          (by linarith [mul_nonneg hpos_c (sub_nonneg.mpr hr.1)])
      have hτ_eq : p.rhoT / p.nu - p.rT - (r - (1 + p.nu) * p.rT) / p.nu = τ := by
        dsimp [τ]; rw [tsrOuterRadius_def]; field_simp [p.nu_pos.ne']; ring
      linarith
  have hhi_bound : ‖c‖ - rD ≤ τ := by
    have hextra : 0 < (p.rT ^ 2 + 2 * p.rT * p.gamma * p.rhoA) / p.beta := by
      have := p.rT_pos; have := p.gamma_pos; have := p.rhoA_pos; have := p.beta_pos; positivity
    have hcr_le : ‖c‖ ≤ r / p.nu :=
      (sq_le_sq₀ (norm_nonneg _) (div_nonneg hr0.le p.nu_pos.le)).mp (by linarith)
    have h1 : 2 * r + 2 * p.nu * p.rhoA / (1 + p.nu) ≤ 2 * p.rhoT + (1 + p.nu) * p.rT := by
      have hr2 := hr.2; rw [p.gamma_add_beta_eq] at hr2
      have hcomb : 2 * (p.nu / (1 - p.nu) * p.rhoA) + 2 * p.nu * p.rhoA / (1 + p.nu) =
          4 * p.gamma * p.rhoA := by
        rw [p.gamma_def, p.alpha_def]
        field_simp [p.one_sub_nu_pos.ne', p.one_add_nu_pos.ne', p.one_sub_nu_sq_pos.ne']; ring
      have hsub : (1 - p.nu) * (p.rhoA / (1 + p.nu)) < p.rhoA := by
        rw [mul_div_assoc', div_lt_iff₀ p.one_add_nu_pos]; nlinarith [p.nu_pos, p.rhoA_pos]
      have hmul : (1 - p.nu) * p.rT < p.rhoA := by nlinarith [p.one_sub_nu_pos]
      have hnu_rT : p.nu * p.rT < p.rT := by nlinarith [p.rT_pos, p.nu_lt_one]
      have hsum_rT : (1 + p.nu) * p.rT = p.rT + p.nu * p.rT := by ring
      have hasm := hAsm.one_add_two_gamma_mul_rhoA_le
      linarith
    have hnum : r / p.nu - (p.rhoT / p.nu - 2 * p.rhoA / (1 + p.nu) + p.rT) ≤ τ := by
      dsimp [τ]; rw [tsrOuterRadius_def, ← sub_nonneg]
      rw [show (p.rT + p.rhoT - r) / p.nu -
          (r / p.nu - (p.rhoT / p.nu - 2 * p.rhoA / (1 + p.nu) + p.rT)) =
          (2 * p.rhoT + (1 + p.nu) * p.rT - (2 * r + 2 * p.nu * p.rhoA / (1 + p.nu))) /
            p.nu by field_simp [p.nu_pos.ne', p.one_add_nu_pos.ne']; ring]
      exact div_nonneg (sub_nonneg.mpr h1) p.nu_pos.le
    linarith
  exact abs_le.mpr ⟨by linarith, hhi_bound⟩

private lemma exists_onEngagementSurface_reachable_zero_upperHalf (p : GameParams)
    (hAsm : p.StandingAssumptions) (hrT : p.rT < p.rhoA / (1 + p.nu))
    {yD : EuclideanSpace ℝ (Fin 2)} (hy_lo : p.rhoT / p.nu - 2 * p.rhoA / (1 + p.nu) + p.rT < ‖yD‖)
    (hy_hi : ‖yD‖ ≤ p.rhoT / p.nu - p.rT) (hy1 : 0 ≤ yD 1) :
    ∃ τEng θEng, p.OnEngagementSurface p.tsrOuterRadius 0 τEng θEng ∧
      dist (p.engagementPoint p.tsrOuterRadius 0 τEng θEng) yD ≤ τEng := by
  set rMin := p.rT + (p.gamma - p.beta) * p.rhoA
  set rMax := p.rT + (p.gamma + p.beta) * p.rhoA
  have hrMin_lt_rMax : rMin < rMax := by
    dsimp [rMin, rMax]; nlinarith [p.beta_pos, p.rhoA_pos]
  let th : ℝ → ℝ := fun r ↦ 2 * Real.arcsin (Real.sqrt (p.engCurveRhs r))
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ polarPoint r 0 + p.rhoA • unitDir (th r)
  have hr_bounds : ∀ r ∈ Set.Icc rMin rMax,
      0 < r ∧ 0 ≤ p.engCurveRhs r ∧ p.engCurveRhs r ≤ 1 ∧
        p.OnEngagementSurface p.tsrOuterRadius 0 ((p.tsrOuterRadius - r) / p.nu) (th r) ∧
        p.engagementPoint p.tsrOuterRadius 0 ((p.tsrOuterRadius - r) / p.nu) (th r) = c r := by
    intro r hr
    rcases p.engCurveRhs_mem_Icc hr.1 hr.2 with ⟨hr0, hrhs_nn, hrhs_le⟩
    have hτ_nn : 0 ≤ (p.tsrOuterRadius - r) / p.nu := by
      refine div_nonneg ?_ p.nu_pos.le
      have h1 := hAsm.one_add_two_gamma_mul_rhoA_le
      have hcmp : p.nu / (1 - p.nu) ≤ 1 + 2 * p.gamma := by
        rw [p.two_gamma_eq, div_le_iff₀ p.one_sub_nu_pos, ← sub_nonneg]
        have heq : (1 + 2 * p.nu / (1 - p.nu ^ 2)) * (1 - p.nu) - p.nu =
            (1 - p.nu ^ 2 + 2 * p.nu - p.nu * (1 + p.nu)) / (1 + p.nu) := by
          field_simp [p.one_sub_nu_pos.ne', p.one_add_nu_pos.ne', p.one_sub_nu_sq_pos.ne']; ring
        rw [heq]
        exact div_nonneg (by nlinarith [p.nu_pos, p.nu_lt_one]) p.one_add_nu_pos.le
      have hr2 := hr.2
      dsimp [rMax] at hr2
      rw [p.gamma_add_beta_eq] at hr2
      rw [tsrOuterRadius_def]
      nlinarith [p.rhoA_pos]
    have hr_sub : p.tsrOuterRadius - (p.tsrOuterRadius - r) / p.nu * p.nu = r := by
      field_simp [p.nu_pos.ne']; ring
    have hrT_r : p.rT < r := by
      have : 0 < (p.gamma - p.beta) * p.rhoA := mul_pos (sub_pos.mpr p.beta_lt_gamma) p.rhoA_pos
      dsimp [rMin] at hr; linarith [hr.1]
    have hSurf := p.onEngagementSurface_engCurveRhs (θA := 0) hτ_nn hr_sub hrT_r hrhs_nn hrhs_le
    rw [zero_add] at hSurf
    have heng : p.engagementPoint p.tsrOuterRadius 0 ((p.tsrOuterRadius - r) / p.nu) (th r) =
        c r := by
      rw [engagementPoint_def, radialIntruderPos_def, mul_comm p.nu, hr_sub]
    exact ⟨hr0, hrhs_nn, hrhs_le, hSurf, heng⟩
  have hcMin_eq : c rMin = (p.rT - p.rhoA / (1 + p.nu)) • unitDir 0 := by
    have hrhs1 : p.engCurveRhs rMin = 1 := by
      dsimp [engCurveRhs, rMin]
      have hden : 4 * p.beta * p.rhoA * (p.rT + (p.gamma - p.beta) * p.rhoA) ≠ 0 := by
        have := p.beta_pos; have := p.rhoA_pos
        have := p.rT_pos; have := sub_pos.mpr p.beta_lt_gamma; positivity
      rw [div_eq_iff hden, one_mul]; ring
    have hth1 : th rMin = Real.pi := by
      dsimp [th]; rw [hrhs1, Real.sqrt_one, Real.arcsin_one]; ring
    dsimp [c, rMin]
    rw [hth1, unitDir_pi, polarPoint_def, unitDir_zero, p.gamma_sub_beta_eq]
    apply planar_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPoint_apply_zero]
      field_simp [p.one_add_nu_pos.ne']; ring
    · simp
  have hcMax_eq : c rMax = (rMax + p.rhoA) • unitDir 0 := by
    have hrhs0 : p.engCurveRhs rMax = 0 := by
      dsimp [engCurveRhs, rMax]
      rw [show (p.rT + p.gamma * p.rhoA) ^ 2 -
        (p.rT + (p.gamma + p.beta) * p.rhoA - p.beta * p.rhoA) ^ 2 = 0 by ring, zero_div]
    dsimp [c, th]; rw [hrhs0, Real.sqrt_zero, Real.arcsin_zero, mul_zero, polarPoint_def,
      ← add_smul]
  have dist_collinear : ∀ (r a b : ℝ), 0 ≤ a → 0 ≤ b →
      a • c r = b • yD → a ≠ 0 → dist (c r) yD = |‖c r‖ - ‖yD‖| := by
    intro r a b ha hb hcol ha0
    have hdiv : c r = (b / a) • yD := by
      have := congrArg (fun v ↦ a⁻¹ • v) hcol
      simpa [smul_smul, ha0, div_eq_mul_inv, mul_comm] using this
    rw [dist_eq_norm, show c r - yD = (b / a - 1) • yD by rw [hdiv, sub_smul, one_smul], hdiv,
      norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hb ha), Real.norm_eq_abs]
    conv_lhs => rw [← abs_of_nonneg (norm_nonneg yD), ← abs_mul, sub_one_mul]
  by_cases hy_axis : yD 1 = 0
  · by_cases hy0 : 0 ≤ yD 0
    · have hy_eq : yD = ‖yD‖ • unitDir 0 := by
        apply planar_ext
        · have : ‖yD‖ ^ 2 = yD 0 ^ 2 := by rw [norm_sq_fin_two, hy_axis]; ring
          simp [(sq_eq_sq₀ (norm_nonneg _) hy0).mp this]
        · simp [hy_axis]
      have hmem : rMax ∈ Set.Icc rMin rMax := ⟨hrMin_lt_rMax.le, le_rfl⟩
      rcases hr_bounds rMax hmem with ⟨hr0, hrhs_nn, hrhs_le, hSurf, heng⟩
      have hposMax : 0 < rMax + p.rhoA := by
        dsimp [rMax]; have := p.rT_pos; have := p.gamma_pos; have := p.beta_pos
        have := p.rhoA_pos; positivity
      have hnormMax : ‖c rMax‖ = rMax + p.rhoA := by
        rw [hcMax_eq, norm_smul, norm_unitDir, mul_one, Real.norm_of_nonneg hposMax.le]
      have hdist : dist (c rMax) yD = |‖c rMax‖ - ‖yD‖| := by
        rw [hnormMax, dist_eq_norm]; conv_lhs => rw [hcMax_eq, hy_eq]
        rw [← sub_smul, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs]
      refine ⟨(p.tsrOuterRadius - rMax) / p.nu, th rMax, hSurf, ?_⟩
      rw [heng, hdist]
      exact p.engCurve_dist_bound hAsm hrT hmem hr0 hrhs_nn hrhs_le hy_lo hy_hi
    · push Not at hy0
      have hy_eq : yD = (-‖yD‖) • unitDir 0 := by
        apply planar_ext
        · have : ‖yD‖ ^ 2 = (-yD 0) ^ 2 := by rw [norm_sq_fin_two, hy_axis]; ring
          simp [(sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp this]
        · simp [hy_axis]
      have hmem : rMin ∈ Set.Icc rMin rMax := ⟨le_rfl, hrMin_lt_rMax.le⟩
      rcases hr_bounds rMin hmem with ⟨hr0, hrhs_nn, hrhs_le, hSurf, heng⟩
      have hnormMin : ‖c rMin‖ = p.rhoA / (1 + p.nu) - p.rT := by
        rw [hcMin_eq, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs,
          abs_of_neg (sub_neg.mpr hrT)]; ring
      have hdist : dist (c rMin) yD = |‖c rMin‖ - ‖yD‖| := by
        rw [hnormMin, dist_eq_norm]; conv_lhs => rw [hcMin_eq, hy_eq]
        rw [← sub_smul, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs,
          show p.rT - p.rhoA / (1 + p.nu) - -‖yD‖ =
            -(p.rhoA / (1 + p.nu) - p.rT - ‖yD‖) by ring, abs_neg]
      refine ⟨(p.tsrOuterRadius - rMin) / p.nu, th rMin, hSurf, ?_⟩
      rw [heng, hdist]
      exact p.engCurve_dist_bound hAsm hrT hmem hr0 hrhs_nn hrhs_le hy_lo hy_hi
  · have hy1_pos : 0 < yD 1 := lt_of_le_of_ne hy1 (Ne.symm hy_axis)
    let g : ℝ → ℝ := fun r ↦ c r 1 * yD 0 - c r 0 * yD 1
    have hg_cont : ContinuousOn g (Set.Icc rMin rMax) := by
      have hc_cont : ContinuousOn (fun r ↦ p.engCurveRhs r) (Set.Icc rMin rMax) :=
        ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ by
          have hr0 := (hr_bounds r hr).1; have := p.beta_pos; have := p.rhoA_pos; positivity
      have hth_cont : ContinuousOn th (Set.Icc rMin rMax) :=
        continuousOn_const.mul (Real.continuous_arcsin.comp_continuousOn hc_cont.sqrt)
      have hc0_cont : ContinuousOn (fun r ↦ c r 0) (Set.Icc rMin rMax) := by
        rw [show (fun r ↦ c r 0) = fun r ↦ r + p.rhoA * Real.cos (th r) by
          ext r; simp [c, polarPoint_def]]
        exact continuousOn_id.add
          (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hth_cont))
      have hc1_cont : ContinuousOn (fun r ↦ c r 1) (Set.Icc rMin rMax) := by
        rw [show (fun r ↦ c r 1) = fun r ↦ p.rhoA * Real.sin (th r) by
          ext r; simp [c, polarPoint_def]]
        exact continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hth_cont)
      exact (hc1_cont.mul continuousOn_const).sub (hc0_cont.mul continuousOn_const)
    have hg_max : g rMax < 0 := by
      have hposMax : 0 < rMax + p.rhoA := by
        dsimp [rMax]; have := p.rT_pos; have := p.gamma_pos; have := p.beta_pos
        have := p.rhoA_pos; positivity
      dsimp [g]; rw [show c rMax 0 = rMax + p.rhoA by simp [hcMax_eq],
        show c rMax 1 = 0 by simp [hcMax_eq]]; nlinarith
    have hg_min : 0 < g rMin := by
      dsimp [g]; rw [show c rMin 0 = p.rT - p.rhoA / (1 + p.nu) by simp [hcMin_eq],
        show c rMin 1 = 0 by simp [hcMin_eq]]; nlinarith [sub_neg.mpr hrT]
    obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' hrMin_lt_rMax.le hg_cont
      ⟨hg_max.le, hg_min.le⟩
    have hr_lt_max : r < rMax := lt_of_le_of_ne hr.2 fun heq ↦ by rw [heq] at hgr; linarith
    have hrMin_lt : rMin < r := lt_of_le_of_ne hr.1 fun heq ↦ by rw [← heq] at hgr; linarith
    rcases hr_bounds r hr with ⟨hr0, hrhs_nn, hrhs_le, hSurf, heng⟩
    have hcr1_pos : 0 < c r 1 := by
      obtain ⟨hrhs_pos, hrhs_lt⟩ := p.engCurveRhs_pos_and_lt_one hrMin_lt hr_lt_max
      have harc_pos : 0 < Real.arcsin (Real.sqrt (p.engCurveRhs r)) :=
        Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hrhs_pos)
      have harc_lt : Real.arcsin (Real.sqrt (p.engCurveRhs r)) < Real.pi / 2 :=
        Real.arcsin_lt_pi_div_two.mpr (by simpa using Real.sqrt_lt_sqrt hrhs_nn hrhs_lt)
      rw [show c r 1 = p.rhoA * Real.sin (th r) by simp [c, polarPoint_def]]
      exact mul_pos p.rhoA_pos
        (Real.sin_pos_of_pos_of_lt_pi (by dsimp [th]; linarith) (by dsimp [th]; linarith))
    have hcol : yD 1 • c r = c r 1 • yD := by
      apply planar_ext
      · simp only [PiLp.smul_apply, smul_eq_mul]; dsimp [g] at hgr; linarith
      · simp only [PiLp.smul_apply, smul_eq_mul, mul_comm]
    refine ⟨(p.tsrOuterRadius - r) / p.nu, th r, hSurf, ?_⟩
    rw [heng, dist_collinear r (yD 1) (c r 1) hy1_pos.le hcr1_pos.le hcol hy1_pos.ne']
    exact p.engCurve_dist_bound hAsm hrT hr hr0 hrhs_nn hrhs_le hy_lo hy_hi

/-- `[Lemma 2]{arman}` (`main.tex:518`): any defender within distance `ρ_T / ν - r_T` of the target
center can reach an engagement point on `OnEngagementSurface` for an arbitrary intruder arriving on
`tsrBoundary`. -/
theorem exists_onEngagementSurface_reachable_of_norm_le (p : GameParams)
    (hAsm : p.StandingAssumptions) {xD : EuclideanSpace ℝ (Fin 2)}
    (hxD : ‖xD‖ ≤ p.rhoT / p.nu - p.rT) (θA : ℝ) :
    ∃ τEng θEng, p.OnEngagementSurface p.tsrOuterRadius θA τEng θEng ∧
      dist (p.engagementPoint p.tsrOuterRadius θA τEng θEng) xD ≤ τEng := by
  by_cases hx_small : ‖xD‖ ≤ p.rhoT / p.nu - 2 * p.rhoA / (1 + p.nu) + p.rT ∨
      p.rhoA / (1 + p.nu) ≤ p.rT
  · obtain ⟨_, hSurf, _, _, _, _, _, _⟩ := p.firstIntruder_engagement_and_capture hAsm θA
    set τEng := p.rhoT / p.nu - p.rhoA / (1 + p.nu)
    have hnorm_eng : ‖p.engagementPoint p.tsrOuterRadius θA τEng (θA + Real.pi)‖ =
        |p.rT - p.rhoA / (1 + p.nu)| := by
      rw [(p.firstIntruder_radial_and_engPoint_pi θA).2, norm_smul, norm_unitDir, mul_one,
        Real.norm_eq_abs]
    have htri : dist (p.engagementPoint p.tsrOuterRadius θA τEng (θA + Real.pi)) xD ≤
        ‖p.engagementPoint p.tsrOuterRadius θA τEng (θA + Real.pi)‖ + ‖xD‖ := by
      rw [dist_eq_norm]
      simpa using norm_sub_le (p.engagementPoint p.tsrOuterRadius θA τEng (θA + Real.pi)) xD
    refine ⟨τEng, θA + Real.pi, hSurf, ?_⟩
    rcases hx_small with hx_le | hrT
    · rcases abs_cases (p.rT - p.rhoA / (1 + p.nu)) with ⟨habs, _⟩ | ⟨habs, _⟩
      · dsimp [τEng] at htri ⊢; linarith
      · have h2 : 2 * p.rhoA / (1 + p.nu) = 2 * (p.rhoA / (1 + p.nu)) := by ring
        dsimp [τEng] at htri ⊢; linarith
    · have := abs_of_nonneg (sub_nonneg.mpr hrT); dsimp [τEng] at htri ⊢; linarith
  · push Not at hx_small
    rcases hx_small with ⟨hx_lo, hrT⟩
    set yD := planarRot (-θA) xD
    have hy_norm : ‖yD‖ = ‖xD‖ := (planarRot (-θA)).norm_map xD
    have hrot_eng : ∀ τ δ, p.engagementPoint p.tsrOuterRadius θA τ (θA + δ) =
        planarRot θA (p.engagementPoint p.tsrOuterRadius 0 τ δ) := fun τ δ ↦ by
      rw [engagementPoint_def, engagementPoint_def, radialIntruderPos_def, radialIntruderPos_def,
        polarPoint_def, polarPoint_def, map_add, map_smul, map_smul, planarRot_unitDir,
        planarRot_unitDir, add_zero]
    have hrot_yD : xD = planarRot θA yD := by
      dsimp [yD]; rw [← planarRot_symm, (planarRot θA).apply_symm_apply]
    by_cases hy1 : 0 ≤ yD 1
    · obtain ⟨τEng, δ, hSurf0, hdist0⟩ := p.exists_onEngagementSurface_reachable_zero_upperHalf
        hAsm hrT (by rwa [hy_norm]) (by rwa [hy_norm]) hy1
      refine ⟨τEng, θA + δ,
        by simpa [onEngagementSurface_iff, sub_zero, add_sub_cancel_left] using hSurf0, ?_⟩
      rwa [hrot_eng, hrot_yD, (planarRot θA).isometry.dist_eq]
    · push Not at hy1
      set yD' : EuclideanSpace ℝ (Fin 2) := planarPoint (yD 0) (-yD 1)
      have hy'_norm : ‖yD'‖ = ‖xD‖ := by
        rw [← hy_norm]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          (by rw [norm_sq_fin_two, norm_sq_fin_two]; simp [yD'])
      obtain ⟨τEng, δ, hSurf0, hdist0⟩ := p.exists_onEngagementSurface_reachable_zero_upperHalf
        hAsm hrT (by rwa [hy'_norm]) (by rwa [hy'_norm]) (by simp [yD']; linarith)
      have hSurf : p.OnEngagementSurface p.tsrOuterRadius θA τEng (θA + (-δ)) := by
        rcases (p.onEngagementSurface_iff p.tsrOuterRadius 0 τEng δ).mp hSurf0 with ⟨hτ, hr, hsin⟩
        rw [onEngagementSurface_iff]
        refine ⟨hτ, hr, ?_⟩
        rw [add_sub_cancel_left, show (-δ) / 2 = -(δ / 2) by ring, Real.sin_neg, neg_sq]
        simpa [sub_zero] using hsin
      have hdist_refl : dist (p.engagementPoint p.tsrOuterRadius 0 τEng (-δ)) yD =
          dist (p.engagementPoint p.tsrOuterRadius 0 τEng δ) yD' :=
        (sq_eq_sq₀ dist_nonneg dist_nonneg).mp <| by
          rw [dist_eq_norm, dist_eq_norm, norm_sq_fin_two, norm_sq_fin_two]
          simp only [PiLp.sub_apply, engagementPoint_def, radialIntruderPos_def, polarPoint_def,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, unitDir_apply_one,
            Real.cos_zero, Real.sin_zero, mul_one, mul_zero, Real.cos_neg, Real.sin_neg,
            yD', planarPoint_apply_zero, planarPoint_apply_one]
          ring
      refine ⟨τEng, θA + (-δ), hSurf, ?_⟩
      rwa [hrot_eng, hrot_yD, (planarRot θA).isometry.dist_eq, hdist_refl]

/-! ### Capture Duration Formula & Discrepancy Witnesses -/

/-- Exact Euclidean norm identity for full-information capture duration (`main.tex`, Section IV
Remark 2): `dist x_p x_D = α ρ_A √(1 + ν² - 2ν cos(θ_eng - θ_C))`. -/
theorem dist_captureLocation_engagementPoint_eq (p : GameParams) (rA θA τEng θEng : ℝ) :
    dist (p.captureLocation rA θA τEng θEng) (p.engagementPoint rA θA τEng θEng) =
      p.captureDurationExact θEng (p.apolloniusCenterAngle (rA - τEng * p.nu) θA θEng) := by
  set θC := p.apolloniusCenterAngle (rA - τEng * p.nu) θA θEng
  have hvec : p.captureLocation rA θA τEng θEng - p.engagementPoint rA θA τEng θEng =
      (p.alpha * p.rhoA) • (p.nu • unitDir θC - unitDir θEng) := by
    rw [captureLocation_def, p.apolloniusCenter_engagementPoint, engagementPoint_def,
      p.gamma_def, p.alpha_eq_one_add_beta]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hrad_nn : 0 ≤ 1 + p.nu ^ 2 - 2 * p.nu * Real.cos (θEng - θC) := by
    nlinarith [sq_nonneg (p.nu - Real.cos (θEng - θC)), Real.cos_sq_add_sin_sq (θEng - θC)]
  have hnorm_sq : ‖p.nu • unitDir θC - unitDir θEng‖ ^ 2 =
      1 + p.nu ^ 2 - 2 * p.nu * Real.cos (θEng - θC) := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg p.nu_pos.le, norm_unitDir, mul_one,
      norm_unitDir, real_inner_smul_left, inner_unitDir_unitDir,
      show θC - θEng = -(θEng - θC) by ring, Real.cos_neg]
    ring
  have hnorm : ‖p.nu • unitDir θC - unitDir θEng‖ =
      Real.sqrt (1 + p.nu ^ 2 - 2 * p.nu * Real.cos (θEng - θC)) :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [hnorm_sq, Real.sq_sqrt hrad_nn])
  rw [dist_eq_norm, hvec, norm_smul, Real.norm_of_nonneg (mul_nonneg p.alpha_pos.le p.rhoA_pos.le),
    hnorm, captureDurationExact_def]

/-- Lower bound `ρ_A / (1 + ν) ≤ captureDurationExact θ_eng θ_C`. -/
theorem rhoA_div_one_add_nu_le_captureDurationExact (p : GameParams) (θEng θC : ℝ) :
    p.rhoA / (1 + p.nu) ≤ p.captureDurationExact θEng θC := by
  rw [captureDurationExact_def]
  have hrad : (1 - p.nu) ^ 2 ≤ 1 + p.nu ^ 2 - 2 * p.nu * Real.cos (θEng - θC) := by
    nlinarith [Real.cos_le_one (θEng - θC), p.nu_pos]
  have hsqrt : 1 - p.nu ≤ Real.sqrt (1 + p.nu ^ 2 - 2 * p.nu * Real.cos (θEng - θC)) := by
    simpa [Real.sqrt_sq p.one_sub_nu_pos.le] using Real.sqrt_le_sqrt hrad
  have hmul := mul_le_mul_of_nonneg_left hsqrt (mul_nonneg p.alpha_pos.le p.rhoA_pos.le)
  have heq : p.alpha * p.rhoA * (1 - p.nu) = p.rhoA / (1 + p.nu) := by
    rw [mul_right_comm, p.alpha_mul_one_sub_nu, div_eq_inv_mul]
  linarith

/-- Upper bound `captureDurationExact θ_eng θ_C ≤ ρ_A / (1 - ν)` (`main.tex`, line 815). -/
theorem captureDurationExact_le_rhoA_div_one_sub_nu (p : GameParams) (θEng θC : ℝ) :
    p.captureDurationExact θEng θC ≤ p.rhoA / (1 - p.nu) := by
  rw [captureDurationExact_def]
  have hrad : 1 + p.nu ^ 2 - 2 * p.nu * Real.cos (θEng - θC) ≤ (1 + p.nu) ^ 2 := by
    nlinarith [Real.neg_one_le_cos (θEng - θC), p.nu_pos]
  have hsqrt : Real.sqrt (1 + p.nu ^ 2 - 2 * p.nu * Real.cos (θEng - θC)) ≤ 1 + p.nu := by
    simpa [Real.sqrt_sq p.one_add_nu_pos.le] using Real.sqrt_le_sqrt hrad
  have hmul := mul_le_mul_of_nonneg_left hsqrt (mul_nonneg p.alpha_pos.le p.rhoA_pos.le)
  have heq : p.alpha * p.rhoA * (1 + p.nu) = p.rhoA / (1 - p.nu) := by
    rw [mul_right_comm, p.alpha_mul_one_add_nu, div_eq_inv_mul]
  linarith

end GameParams

/-- Concrete discrepancy witness on `stdSimParams` for Section IV Remark 1 (`main.tex`, line 523):
at the genuine engagement-surface configuration `(r_A = 9, θ_A = 0, τ_eng = 8/3, θ_eng = 0)`,
`θ_C = 0` and the exact duration `‖x_p - x_D‖ = captureDurationExact 0 0 = 4/7`, whereas the
printed formula `captureDurationPaperFormula 0 0` evaluates to `4 ≠ 4/7`. -/
theorem captureDurationExact_ne_paperFormula_witness :
    stdSimParams.OnEngagementSurface stdSimParams.tsrOuterRadius 0 (8 / 3) 0 ∧
      stdSimParams.apolloniusCenterAngle
        (stdSimParams.tsrOuterRadius - (8 / 3) * stdSimParams.nu) 0 0 = 0 ∧
      dist (stdSimParams.captureLocation stdSimParams.tsrOuterRadius 0 (8 / 3) 0)
        (stdSimParams.engagementPoint stdSimParams.tsrOuterRadius 0 (8 / 3) 0) = 4 / 7 ∧
      stdSimParams.captureDurationExact 0 0 = 4 / 7 ∧
      stdSimParams.captureDurationPaperFormula 0 0 = 4 ∧
      stdSimParams.captureDurationExact 0 0 ≠ stdSimParams.captureDurationPaperFormula 0 0 := by
  have hrT : stdSimParams.rT = 4 := rfl
  have hρA : stdSimParams.rhoA = 1 := rfl
  have hρT : stdSimParams.rhoT = 5 := rfl
  have hν : stdSimParams.nu = 3 / 4 := rfl
  have hα : stdSimParams.alpha = 16 / 7 := by
    rw [GameParams.alpha_def, hν]; norm_num
  have hγ : stdSimParams.gamma = 12 / 7 := by
    rw [GameParams.gamma_def, hα, hν]; norm_num
  have hβ : stdSimParams.beta = 9 / 7 := by
    rw [GameParams.beta_def, hγ, hν]; norm_num
  have hSurf : stdSimParams.OnEngagementSurface stdSimParams.tsrOuterRadius 0 (8 / 3) 0 := by
    rw [GameParams.onEngagementSurface_iff, GameParams.tsrOuterRadius_def,
      hrT, hρA, hρT, hν, hγ, hβ]; norm_num
  have hθC : stdSimParams.apolloniusCenterAngle
      (stdSimParams.tsrOuterRadius - (8 / 3) * stdSimParams.nu) 0 0 = 0 := by
    rw [GameParams.apolloniusCenterAngle_def, GameParams.tsrOuterRadius_def,
      hrT, hρA, hρT, hν, hβ]
    simp only [Real.sin_zero, mul_zero, sub_self, Real.cos_zero, mul_one]
    rw [Real.arctan2_eq_zero_iff]; norm_num
  have hex : stdSimParams.captureDurationExact 0 0 = 4 / 7 := by
    rw [GameParams.captureDurationExact_def, hα, hρA, hν]
    rw [show 1 + (3 / 4 : ℝ) ^ 2 - 2 * (3 / 4) * Real.cos (0 - 0) = (1 / 4) ^ 2 by
      simp; norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hpap : stdSimParams.captureDurationPaperFormula 0 0 = 4 := by
    rw [GameParams.captureDurationPaperFormula_def, hα, hρA, hν]
    rw [show 1 + (3 / 4 : ℝ) ^ 2 + 2 * (3 / 4) * Real.cos (0 - 0) = (7 / 4) ^ 2 by
      simp; norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hdist : dist (stdSimParams.captureLocation stdSimParams.tsrOuterRadius 0 (8 / 3) 0)
      (stdSimParams.engagementPoint stdSimParams.tsrOuterRadius 0 (8 / 3) 0) = 4 / 7 := by
    rw [stdSimParams.dist_captureLocation_engagementPoint_eq, hθC, hex]
  exact ⟨hSurf, hθC, hdist, hex, hpap, by rw [hex, hpap]; norm_num⟩

/-- Concrete witness on `stdSimParams` showing the discrepancy between the printed `T_1` in
Section V (`main.tex`, line 822: `ρ_T / ν - ρ_A / (1 + ν) = 128/21`, the first engagement time) and
the full first capture time `ρ_T / ν + 2γ ρ_A = 212/21` from Section IV (`main.tex`, line 489),
differing by `ρ_A / (1 - ν) = 4`. -/
theorem firstCaptureTime_ne_printed_T1_witness :
    stdSimParams.rhoT / stdSimParams.nu - stdSimParams.rhoA / (1 + stdSimParams.nu) = 128 / 21 ∧
      stdSimParams.rhoA / (1 - stdSimParams.nu) = 4 ∧
      stdSimParams.rhoT / stdSimParams.nu + 2 * stdSimParams.gamma * stdSimParams.rhoA =
        212 / 21 ∧
      stdSimParams.rhoT / stdSimParams.nu - stdSimParams.rhoA / (1 + stdSimParams.nu) ≠
        stdSimParams.rhoT / stdSimParams.nu + 2 * stdSimParams.gamma * stdSimParams.rhoA := by
  have hρA : stdSimParams.rhoA = 1 := rfl
  have hρT : stdSimParams.rhoT = 5 := rfl
  have hν : stdSimParams.nu = 3 / 4 := rfl
  have hα : stdSimParams.alpha = 16 / 7 := by rw [GameParams.alpha_def, hν]; norm_num
  have hγ : stdSimParams.gamma = 12 / 7 := by rw [GameParams.gamma_def, hα, hν]; norm_num
  rw [hρA, hρT, hν, hγ]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Concrete sharpness witness showing `Maxanglesep` (`main.tex`, lines 370–377) requires the
right-half-plane condition `0 ≤ r_A - τ_eng ν + ρ_A cos θ_eng` (which fails when `r_T < ρ_A/(1+ν)`):
for `r_T = 1/10, ρ_A = 1, ρ_T = 12/5, ν = 1/2`, `StandingAssumptions` holds, `(τ_eng = 62/15,
θ_eng = π)` lies on `OnEngagementSurface` from `r_A = 5/2, θ_A = 0`, and a defender at
`(r = 23/5, θ_D = π)` satisfies `dist (polarPoint r θ_D) (engagementPoint ...) ≤ τ_eng` while
`thetaMax < angularDist θ_D 0`. -/
theorem maxanglesep_leftHalfPlane_witness :
    ∃ (p : GameParams) (rA τEng θEng r θD : ℝ),
      p.StandingAssumptions ∧
      p.OnEngagementSurface rA 0 τEng θEng ∧
      rA - τEng * p.nu + p.rhoA * Real.cos θEng < 0 ∧
      dist (polarPoint r θD) (p.engagementPoint rA 0 τEng θEng) ≤ τEng ∧
      p.thetaMax rA τEng θEng r < angularDist θD 0 := by
  let p : GameParams :=
    { rT := 1 / 10, rhoA := 1, rhoT := 12 / 5, nu := 1 / 2, T := 1
      rT_pos := by norm_num, rhoA_pos := by norm_num, rhoT_pos := by norm_num
      nu_pos := by norm_num, nu_lt_one := by norm_num, T_pos := by norm_num }
  have hp_asm : p.StandingAssumptions := by
    rw [GameParams.standingAssumptions_iff]; dsimp [p]; norm_num
  have hα : p.alpha = 4 / 3 := by rw [GameParams.alpha_def]; dsimp [p]; norm_num
  have hγ : p.gamma = 2 / 3 := by rw [GameParams.gamma_def, hα]; dsimp [p]; norm_num
  have hβ : p.beta = 1 / 3 := by rw [GameParams.beta_def, hγ]; dsimp [p]; norm_num
  have hSurf : p.OnEngagementSurface (5 / 2) 0 (62 / 15) Real.pi := by
    rw [GameParams.onEngagementSurface_iff, hγ, hβ]; dsimp [p]
    rw [sub_zero, Real.sin_pi_div_two]; norm_num
  have hx_neg : (5 / 2 : ℝ) - (62 / 15) * p.nu + p.rhoA * Real.cos Real.pi < 0 := by
    dsimp [p]; rw [Real.cos_pi]; norm_num
  have hdist : dist (polarPoint (23 / 5) Real.pi)
      (p.engagementPoint (5 / 2) 0 (62 / 15) Real.pi) ≤ 62 / 15 := by
    have heng : p.engagementPoint (5 / 2) 0 (62 / 15) Real.pi = (-17 / 30 : ℝ) • unitDir 0 := by
      rw [GameParams.engagementPoint_def, GameParams.radialIntruderPos_def, polarPoint_def,
        unitDir_pi, unitDir_zero]; dsimp [p]; apply planar_ext
      · simp; norm_num
      · simp
    have hpol : polarPoint (23 / 5) Real.pi = (-(23 / 5) : ℝ) • unitDir 0 := by
      rw [polarPoint_def, unitDir_pi, unitDir_zero]; apply planar_ext <;> simp
    rw [hpol, heng, dist_eq_norm, ← sub_smul, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs]
    norm_num
  have hrE : p.engRadius (5 / 2) (62 / 15) Real.pi = 17 / 30 := by
    rw [GameParams.engRadius_def, Real.cos_pi]; dsimp [p]
    rw [show ((5 / 2 : ℝ) - 62 / 15 * (1 / 2)) ^ 2 + 1 ^ 2 +
      2 * (5 / 2 - 62 / 15 * (1 / 2)) * 1 * (-1) = (17 / 30) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hphi : p.engPhi (5 / 2) (62 / 15) Real.pi = 0 := by
    rw [GameParams.engPhi_def, Real.sin_pi, mul_zero, zero_div, Real.arcsin_zero]
  have htheta : p.thetaMax (5 / 2) (62 / 15) Real.pi (23 / 5) < angularDist Real.pi 0 := by
    rw [GameParams.thetaMax_def, hrE, hphi, add_zero]
    have harc := Real.arccos_lt_pi_div_two.mpr (by norm_num :
      0 < ((17 / 30 : ℝ) ^ 2 + (23 / 5) ^ 2 - (62 / 15) ^ 2) / (2 * (17 / 30) * (23 / 5)))
    have hang : angularDist Real.pi 0 = Real.pi := by
      rw [angularDist_def, sub_zero, Real.sin_pi, Real.cos_pi,
        Real.arctan2_eq_pi_iff.mpr ⟨by norm_num, rfl⟩, abs_of_pos Real.pi_pos]
    linarith [Real.pi_pos]
  exact ⟨p, 5 / 2, 62 / 15, Real.pi, 23 / 5, Real.pi, hp_asm, hSurf, hx_neg, hdist, htheta⟩

end

end Papers.arxiv_2303_05577
