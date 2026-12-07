module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Fu, Weidong Mei, Rui Zhang,
   "Multi-Active/Passive-IRS Enabled Wireless Information and Power Transfer: Active IRS
   Deployment and Performance Analysis", arXiv:2301.05469 (v2),
   https://arxiv.org/abs/2301.05469v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05469.AllPassiveBenchmark
public import Papers.arxiv_2301_05469.WitOptimization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wireless Information Transfer (WIT) Performance Comparisons

This module formalizes the analytical WIT performance comparisons between the optimal active-IRS
deployment `γ_A⋆` and the two baseline schemes of `arXiv:2301.05469v2` under standard Lean axioms:
1. Scheme 1: middle-IRS deployment `γ_A^{mid} = γ((J + 1)/2)` (Equations 19--21 and Section III.D.1
   monotonicity remarks).
2. Scheme 2: all-passive-IRS benchmark `γ_P` (Equation 23 and Section III.D.2 monotonicity remark).

## Main declarations

* **Scheme 1 (Middle-IRS Deployment Comparison)**: `gammaOptimalAirs`, `gammaOptimalAirs_def`,
  `gammaMidAirs`, `gammaMidAirs_def`, `gammaMidAirs_eq`, `gammaOptimalAirs_div_gammaMidAirs_eq`,
  `witMidHighSnrBound`, `witMidHighSnrBound_def`, `gammaOptimalAirs_div_gammaMidAirs_ge`,
  `witMidHighSnrBoundLimit`, `witMidHighSnrBoundLimit_def`, `witMidHighSnrBoundLimit_eq_rpow`,
  `tendsto_gammaOptimalAirs_mid_highSnrBound`, `witMidHighSnrBoundLimit_strictMono_Ct`,
  `witMidHighSnrBoundLimit_strictAnti_Ca`.
* **Scheme 2 (All-Passive-IRS Benchmark Comparison)**: `gammaOptimalAirs_div_gammaPassive_eq`,
  `witPassiveLowerBound`, `witPassiveLowerBound_def`, `gammaOptimalAirs_div_gammaPassive_ge`,
  `witPassiveLowerBound_strictAnti_Np`, `gammaPassive_lt_gammaOptimalAirs_of_one_lt_bound`.

## Source correspondence

Corresponds to Section III.D (`\label{subsection:WIT}`, lines 319--361) of
`Deployment_CL_final.tex` (`arXiv:2301.05469v2`):
* Equation (19): `gammaOptimalAirs`, `gammaOptimalAirs_def`.
* Equation (20): `gammaMidAirs`, `gammaMidAirs_def`, `gammaMidAirs_eq`.
* Equation (21): `gammaOptimalAirs_div_gammaMidAirs_eq`,
  `witMidHighSnrBound`, `gammaOptimalAirs_div_gammaMidAirs_ge`, `witMidHighSnrBoundLimit`,
  `witMidHighSnrBoundLimit_eq_rpow`, `tendsto_gammaOptimalAirs_mid_highSnrBound`.
* Section III.D.1 monotonicity remark (line 343): `witMidHighSnrBoundLimit_strictMono_Ct`,
  `witMidHighSnrBoundLimit_strictAnti_Ca`.
* Equation (23): `gammaOptimalAirs_div_gammaPassive_eq`,
  `witPassiveLowerBound`, `gammaOptimalAirs_div_gammaPassive_ge`.
* Section III.D.2 remark (line 359): `witPassiveLowerBound_strictAnti_Np`,
  `gammaPassive_lt_gammaOptimalAirs_of_one_lt_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05469

open Filter Topology
open scoped BigOperators

/-! ### Private Algebraic Helpers -/

section PrivateHelpers

private lemma prod_Np_kappaI_pos {κI : ℝ} {Np : ℕ} (hκI : 0 < κI) (hNp : 1 ≤ Np) :
    0 < (Np : ℝ) * κI :=
  mul_pos (Nat.cast_pos.mpr hNp) hκI

private lemma gammaPassive_pos {Pt Pa σSq κB κI κU : ℝ}
    (hPt : 0 < Pt) (hPa : 0 ≤ Pa) (hσ : 0 < σSq) (hκB : κB ≠ 0) (hκI : 0 < κI) (hκU : κU ≠ 0)
    {M Na Np : ℕ} (hM : 1 ≤ M) (hNp : 1 ≤ Np) (J : ℕ) :
    0 < gammaPassive Pt Pa σSq κB κI κU M Na Np J := by
  rw [gammaPassive_def]
  have hκB2 : 0 < κB ^ 2 := sq_pos_of_ne_zero hκB
  have hκU2 : 0 < κU ^ 2 := sq_pos_of_ne_zero hκU
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hNp_pos : (0 : ℝ) < Np := Nat.cast_pos.mpr hNp
  have hP : 0 < Pt + (Na : ℝ) * Pa := by positivity
  positivity

end PrivateHelpers

/-! ### 1. Comparison with Scheme 1 (Middle-IRS Deployment) -/

section Scheme1Comparison

/-- Maximum received WIT SNR `γ_A⋆` achieved by the optimal AIRS deployment index `l₁⋆`
(Equation 19). -/
noncomputable def gammaOptimalAirs (Ca Ct σSq κI : ℝ) (Na Np J : ℕ) : ℝ :=
  gammaOpt Ca Ct σSq κI Na Np J (witOptimalIndex Ca Ct σSq κI Na Np J)

/-- Definitional unfolding of `gammaOptimalAirs`. -/
theorem gammaOptimalAirs_def (Ca Ct σSq κI : ℝ) (Na Np J : ℕ) :
    gammaOptimalAirs Ca Ct σSq κI Na Np J =
      gammaOpt Ca Ct σSq κI Na Np J (witOptimalIndex Ca Ct σSq κI Na Np J) := by rfl

/-- Received WIT SNR `γ_A^{mid}` in Scheme 1 with the AIRS deployed at `(J + 1) / 2`
(Equation 20). -/
noncomputable def gammaMidAirs (Ca Ct σSq κI : ℝ) (Na Np J : ℕ) : ℝ :=
  gammaOpt Ca Ct σSq κI Na Np J ((J + 1) / 2)

/-- Definitional unfolding of `gammaMidAirs`. -/
theorem gammaMidAirs_def (Ca Ct σSq κI : ℝ) (Na Np J : ℕ) :
    gammaMidAirs Ca Ct σSq κI Na Np J =
      gammaOpt Ca Ct σSq κI Na Np J ((J + 1) / 2) := by rfl

/-- Closed-form expression for `gammaMidAirs` when `J = 2 * m + 1` is odd (Equation 20). -/
theorem gammaMidAirs_eq (Ca Ct σSq κI : ℝ) (Na Np m : ℕ) :
    gammaMidAirs Ca Ct σSq κI Na Np (2 * m + 1) =
      (Ca * Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (2 * m + 1 - 1))) /
        (σSq * Ca * ((Np : ℝ) * κI) ^ (2 * m + 1 - 1) +
          σSq * Ct * ((Np : ℝ) * κI) ^ (2 * m + 1 - 1) + σSq ^ 2) := by
  rw [gammaMidAirs_def, gammaOpt_def]
  have hexp1 : 2 * (2 * m + 1 - (2 * m + 1 + 1) / 2) = 2 * m + 1 - 1 := by omega
  have hexp2 : 2 * ((2 * m + 1 + 1) / 2 - 1) = 2 * m + 1 - 1 := by omega
  rw [hexp1, hexp2]
  ring_nf

private lemma gammaMidAirs_pos {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np : ℕ} (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (m : ℕ) :
    0 < gammaMidAirs Ca Ct σSq κI Na Np (2 * m + 1) := by
  rw [gammaMidAirs_eq]
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hNa_pos : (0 : ℝ) < Na := Nat.cast_pos.mpr hNa
  positivity

/-- Exact ratio `γ_A⋆ / γ_A^{mid}` for odd `J = 2 * m + 1` (first equality of Equation 21). -/
theorem gammaOptimalAirs_div_gammaMidAirs_eq {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np : ℕ} (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (m : ℕ) :
    let J := 2 * m + 1
    let lOpt := witOptimalIndex Ca Ct σSq κI Na Np J
    gammaOptimalAirs Ca Ct σSq κI Na Np J / gammaMidAirs Ca Ct σSq κI Na Np J =
      (Ca * ((Np : ℝ) * κI) ^ (J - 1) + Ct * ((Np : ℝ) * κI) ^ (J - 1) + σSq) /
        (Ca * ((Np : ℝ) * κI) ^ (2 * (J - lOpt)) +
          Ct * ((Np : ℝ) * κI) ^ (2 * (lOpt - 1)) + σSq) := by
  dsimp only
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hNa_pos : (0 : ℝ) < Na := Nat.cast_pos.mpr hNa
  have hd_opt :
      0 < Ca * ((Np : ℝ) * κI) ^ (2 * (2 * m + 1 -
          witOptimalIndex Ca Ct σSq κI Na Np (2 * m + 1))) +
        Ct * ((Np : ℝ) * κI) ^ (2 * (witOptimalIndex Ca Ct σSq κI Na Np (2 * m + 1) - 1)) +
        σSq := by positivity
  have hd_mid :
      0 < Ca * ((Np : ℝ) * κI) ^ (2 * m + 1 - 1) +
        Ct * ((Np : ℝ) * κI) ^ (2 * m + 1 - 1) + σSq := by positivity
  rw [gammaOptimalAirs_def, gammaOpt_def, gammaMidAirs_eq]
  field_simp [hCa.ne', hCt.ne', hσ.ne', hNa_pos.ne', hb.ne', hd_opt.ne', hd_mid.ne']
  ring

/-- Lower bound expression for `γ_A⋆ / γ_A^{mid}` obtained from `γ_A⋆ ≥ γ(J)` (RHS of the
inequality in Equation 21). -/
noncomputable def witMidHighSnrBound (Ca Ct σSq κI : ℝ) (Np J : ℕ) : ℝ :=
  (Ca + Ct + σSq * (((Np : ℝ) * κI) ^ (J - 1))⁻¹) /
    (Ca * (((Np : ℝ) * κI) ^ (J - 1))⁻¹ + Ct * ((Np : ℝ) * κI) ^ (J - 1) +
      σSq * (((Np : ℝ) * κI) ^ (J - 1))⁻¹)

/-- Definitional unfolding of `witMidHighSnrBound`. -/
theorem witMidHighSnrBound_def (Ca Ct σSq κI : ℝ) (Np J : ℕ) :
    witMidHighSnrBound Ca Ct σSq κI Np J =
      (Ca + Ct + σSq * (((Np : ℝ) * κI) ^ (J - 1))⁻¹) /
        (Ca * (((Np : ℝ) * κI) ^ (J - 1))⁻¹ + Ct * ((Np : ℝ) * κI) ^ (J - 1) +
          σSq * (((Np : ℝ) * κI) ^ (J - 1))⁻¹) := by rfl

/-- Performance-gain lower bound `witMidHighSnrBound ≤ γ_A⋆ / γ_A^{mid}` for odd `J = 2 * m + 1`
(inequality in Equation 21). -/
theorem gammaOptimalAirs_div_gammaMidAirs_ge {Ca Ct σSq κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hσ : 0 < σSq) (hκI : 0 < κI)
    {Na Np : ℕ} (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hlt : (Np : ℝ) * κI < 1) (m : ℕ) :
    witMidHighSnrBound Ca Ct σSq κI Np (2 * m + 1) ≤
      gammaOptimalAirs Ca Ct σSq κI Na Np (2 * m + 1) /
        gammaMidAirs Ca Ct σSq κI Na Np (2 * m + 1) := by
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hNa_pos : (0 : ℝ) < Na := Nat.cast_pos.mpr hNa
  have hmid_pos : 0 < gammaMidAirs Ca Ct σSq κI Na Np (2 * m + 1) :=
    gammaMidAirs_pos hCa hCt hσ hκI hNa hNp m
  have hopt_ge :
      gammaOpt Ca Ct σSq κI Na Np (2 * m + 1) (2 * m + 1) ≤
        gammaOptimalAirs Ca Ct σSq κI Na Np (2 * m + 1) :=
    witOptimalIndex_global_max hCa hCt hσ hκI hNa hNp hlt (by omega) le_rfl
  have hdiv_le :
      gammaOpt Ca Ct σSq κI Na Np (2 * m + 1) (2 * m + 1) /
          gammaMidAirs Ca Ct σSq κI Na Np (2 * m + 1) ≤
        gammaOptimalAirs Ca Ct σSq κI Na Np (2 * m + 1) /
          gammaMidAirs Ca Ct σSq κI Na Np (2 * m + 1) :=
    div_le_div_of_nonneg_right hopt_ge hmid_pos.le
  refine le_trans ?_ hdiv_le
  have hpow_sq : ((Np : ℝ) * κI) ^ (2 * (2 * m + 1 - 1)) =
      (((Np : ℝ) * κI) ^ (2 * m + 1 - 1)) ^ 2 := by
    rw [mul_comm 2 (2 * m + 1 - 1), pow_mul]
  have hq : 0 < ((Np : ℝ) * κI) ^ (2 * m + 1 - 1) := pow_pos hb _
  have hd_J :
      0 < Ca + Ct * ((Np : ℝ) * κI) ^ (2 * (2 * m + 1 - 1)) + σSq := by positivity
  have hd_bnd :
      0 < Ca * (((Np : ℝ) * κI) ^ (2 * m + 1 - 1))⁻¹ +
        Ct * ((Np : ℝ) * κI) ^ (2 * m + 1 - 1) +
        σSq * (((Np : ℝ) * κI) ^ (2 * m + 1 - 1))⁻¹ := by positivity
  rw [witMidHighSnrBound_def, gammaOpt_def, gammaMidAirs_eq, Nat.sub_self, mul_zero, pow_zero,
    mul_one]
  refine Eq.le ?_
  field_simp [hCa.ne', hCt.ne', hσ.ne', hNa_pos.ne', hb.ne', hq.ne', hd_J.ne', hd_bnd.ne']
  rw [hpow_sq]
  ring

/-- High-SNR (`σ² → 0⁺`) limit of the Scheme 1 lower bound `witMidHighSnrBound` (third line of
Equation 21). -/
noncomputable def witMidHighSnrBoundLimit (Ca Ct κI : ℝ) (Np J : ℕ) : ℝ :=
  (((Np : ℝ) * κI) ^ (J - 1))⁻¹ *
    (1 + (Ca - Ca * (((Np : ℝ) * κI) ^ (2 * (J - 1)))⁻¹) /
      (Ca * (((Np : ℝ) * κI) ^ (2 * (J - 1)))⁻¹ + Ct))

/-- Definitional unfolding of `witMidHighSnrBoundLimit`. -/
theorem witMidHighSnrBoundLimit_def (Ca Ct κI : ℝ) (Np J : ℕ) :
    witMidHighSnrBoundLimit Ca Ct κI Np J =
      (((Np : ℝ) * κI) ^ (J - 1))⁻¹ *
        (1 + (Ca - Ca * (((Np : ℝ) * κI) ^ (2 * (J - 1)))⁻¹) /
          (Ca * (((Np : ℝ) * κI) ^ (2 * (J - 1)))⁻¹ + Ct)) := by rfl

/-- Real-power (`rpow`) expression for `witMidHighSnrBoundLimit` matching Equation 21 when
`0 < κI`, `1 ≤ Np`, and `1 ≤ J`. -/
theorem witMidHighSnrBoundLimit_eq_rpow {Ca Ct κI : ℝ} (hκI : 0 < κI) {Np J : ℕ}
    (hNp : 1 ≤ Np) (hJ : 1 ≤ J) :
    witMidHighSnrBoundLimit Ca Ct κI Np J =
      ((Np : ℝ) * κI) ^ (1 - (J : ℝ)) *
        (1 + (Ca - Ca * ((Np : ℝ) * κI) ^ (2 * (1 - (J : ℝ)))) /
          (Ca * ((Np : ℝ) * κI) ^ (2 * (1 - (J : ℝ))) + Ct)) := by
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have h1 : (((Np : ℝ) * κI) ^ (J - 1))⁻¹ = ((Np : ℝ) * κI) ^ (1 - (J : ℝ)) := by
    have hexp : (1 : ℝ) - (J : ℝ) = -(((J - 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hJ, Nat.cast_one]; ring
    rw [hexp, Real.rpow_neg hb.le, Real.rpow_natCast]
  have h2 : (((Np : ℝ) * κI) ^ (2 * (J - 1)))⁻¹ = ((Np : ℝ) * κI) ^ (2 * (1 - (J : ℝ))) := by
    have hexp : 2 * ((1 : ℝ) - (J : ℝ)) = -(((2 * (J - 1) : ℕ) : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hJ]; push_cast; ring
    rw [hexp, Real.rpow_neg hb.le, Real.rpow_natCast]
  rw [witMidHighSnrBoundLimit_def, h1, h2]

private lemma witMidHighSnrBoundLimit_eq_div {Ca Ct κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hκI : 0 < κI) {Np : ℕ} (hNp : 1 ≤ Np) (J : ℕ) :
    witMidHighSnrBoundLimit Ca Ct κI Np J =
      (Ca + Ct) /
        (Ca * (((Np : ℝ) * κI) ^ (J - 1))⁻¹ + Ct * ((Np : ℝ) * κI) ^ (J - 1)) := by
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hq : 0 < ((Np : ℝ) * κI) ^ (J - 1) := pow_pos hb _
  have hpow_sq : ((Np : ℝ) * κI) ^ (2 * (J - 1)) =
      (((Np : ℝ) * κI) ^ (J - 1)) ^ 2 := by
    rw [mul_comm 2 (J - 1), pow_mul]
  have hd1 : 0 < Ca * (((Np : ℝ) * κI) ^ (2 * (J - 1)))⁻¹ + Ct := by positivity
  have hd2 :
      0 < Ca * (((Np : ℝ) * κI) ^ (J - 1))⁻¹ + Ct * ((Np : ℝ) * κI) ^ (J - 1) := by positivity
  rw [witMidHighSnrBoundLimit_def]
  field_simp [hq.ne', hd1.ne', hd2.ne']
  rw [hpow_sq]
  ring

/-- High-SNR (`σ² → 0⁺`) limit of `witMidHighSnrBound` (Equation 21). -/
theorem tendsto_gammaOptimalAirs_mid_highSnrBound {Ca Ct κI : ℝ}
    (hCa : 0 < Ca) (hCt : 0 < Ct) (hκI : 0 < κI) {Np : ℕ} (hNp : 1 ≤ Np) (J : ℕ) :
    Tendsto (fun σSq : ℝ ↦ witMidHighSnrBound Ca Ct σSq κI Np J) (𝓝[>] 0)
      (𝓝 (witMidHighSnrBoundLimit Ca Ct κI Np J)) := by
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hden_pos :
      Ca * (((Np : ℝ) * κI) ^ (J - 1))⁻¹ + Ct * ((Np : ℝ) * κI) ^ (J - 1) +
        (0 : ℝ) * (((Np : ℝ) * κI) ^ (J - 1))⁻¹ ≠ 0 := by
    rw [zero_mul, add_zero]
    positivity
  have hcont :
      ContinuousAt (fun σSq : ℝ ↦ witMidHighSnrBound Ca Ct σSq κI Np J) 0 := by
    unfold witMidHighSnrBound
    refine ContinuousAt.div ?_ ?_ hden_pos
    · exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    · exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hval :
      witMidHighSnrBound Ca Ct 0 κI Np J = witMidHighSnrBoundLimit Ca Ct κI Np J := by
    rw [witMidHighSnrBound_def, zero_mul, add_zero, add_zero,
      witMidHighSnrBoundLimit_eq_div hCa hCt hκI hNp J]
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Section III.D.1 Remark: for `J ≥ 2` and `N_p κ_I < 1`, the high-SNR gain lower bound
`witMidHighSnrBoundLimit` is strictly increasing in `C_t`. -/
theorem witMidHighSnrBoundLimit_strictMono_Ct {Ca κI : ℝ}
    (hCa : 0 < Ca) (hκI : 0 < κI) {Np J : ℕ} (hNp : 1 ≤ Np) (hJ : 2 ≤ J)
    (hlt : (Np : ℝ) * κI < 1) {Ct₁ Ct₂ : ℝ} (hCt₁ : 0 < Ct₁) (h12 : Ct₁ < Ct₂) :
    witMidHighSnrBoundLimit Ca Ct₁ κI Np J < witMidHighSnrBoundLimit Ca Ct₂ κI Np J := by
  have hCt₂ : 0 < Ct₂ := hCt₁.trans h12
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hq_pos : 0 < ((Np : ℝ) * κI) ^ (J - 1) := pow_pos hb _
  have hq_lt1 : ((Np : ℝ) * κI) ^ (J - 1) < 1 := pow_lt_one₀ hb.le hlt (by omega)
  have hq_lt_inv : ((Np : ℝ) * κI) ^ (J - 1) < (((Np : ℝ) * κI) ^ (J - 1))⁻¹ :=
    hq_lt1.trans (one_lt_inv₀ hq_pos |>.mpr hq_lt1)
  have hd1 :
      0 < Ca * (((Np : ℝ) * κI) ^ (J - 1))⁻¹ + Ct₁ * ((Np : ℝ) * κI) ^ (J - 1) := by positivity
  have hd2 :
      0 < Ca * (((Np : ℝ) * κI) ^ (J - 1))⁻¹ + Ct₂ * ((Np : ℝ) * κI) ^ (J - 1) := by positivity
  rw [witMidHighSnrBoundLimit_eq_div hCa hCt₁ hκI hNp J,
    witMidHighSnrBoundLimit_eq_div hCa hCt₂ hκI hNp J, div_lt_div_iff₀ hd1 hd2]
  have hdiff :
      (Ca + Ct₂) * (Ca * (((Np : ℝ) * κI) ^ (J - 1))⁻¹ + Ct₁ * ((Np : ℝ) * κI) ^ (J - 1)) -
        (Ca + Ct₁) * (Ca * (((Np : ℝ) * κI) ^ (J - 1))⁻¹ + Ct₂ * ((Np : ℝ) * κI) ^ (J - 1)) =
      (Ct₂ - Ct₁) * Ca * ((((Np : ℝ) * κI) ^ (J - 1))⁻¹ - ((Np : ℝ) * κI) ^ (J - 1)) := by
    ring
  have hpos :
      0 < (Ct₂ - Ct₁) * Ca * ((((Np : ℝ) * κI) ^ (J - 1))⁻¹ - ((Np : ℝ) * κI) ^ (J - 1)) :=
    mul_pos (mul_pos (sub_pos.mpr h12) hCa) (sub_pos.mpr hq_lt_inv)
  linarith

/-- Section III.D.1 Remark: for `J ≥ 2` and `N_p κ_I < 1`, the high-SNR gain lower bound
`witMidHighSnrBoundLimit` is strictly decreasing in `C_a`. -/
theorem witMidHighSnrBoundLimit_strictAnti_Ca {Ct κI : ℝ}
    (hCt : 0 < Ct) (hκI : 0 < κI) {Np J : ℕ} (hNp : 1 ≤ Np) (hJ : 2 ≤ J)
    (hlt : (Np : ℝ) * κI < 1) {Ca₁ Ca₂ : ℝ} (hCa₁ : 0 < Ca₁) (h12 : Ca₁ < Ca₂) :
    witMidHighSnrBoundLimit Ca₂ Ct κI Np J < witMidHighSnrBoundLimit Ca₁ Ct κI Np J := by
  have hCa₂ : 0 < Ca₂ := hCa₁.trans h12
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hq_pos : 0 < ((Np : ℝ) * κI) ^ (J - 1) := pow_pos hb _
  have hq_lt1 : ((Np : ℝ) * κI) ^ (J - 1) < 1 := pow_lt_one₀ hb.le hlt (by omega)
  have hq_lt_inv : ((Np : ℝ) * κI) ^ (J - 1) < (((Np : ℝ) * κI) ^ (J - 1))⁻¹ :=
    hq_lt1.trans (one_lt_inv₀ hq_pos |>.mpr hq_lt1)
  have hd1 :
      0 < Ca₁ * (((Np : ℝ) * κI) ^ (J - 1))⁻¹ + Ct * ((Np : ℝ) * κI) ^ (J - 1) := by positivity
  have hd2 :
      0 < Ca₂ * (((Np : ℝ) * κI) ^ (J - 1))⁻¹ + Ct * ((Np : ℝ) * κI) ^ (J - 1) := by positivity
  rw [witMidHighSnrBoundLimit_eq_div hCa₂ hCt hκI hNp J,
    witMidHighSnrBoundLimit_eq_div hCa₁ hCt hκI hNp J, div_lt_div_iff₀ hd2 hd1]
  have hdiff :
      (Ca₁ + Ct) * (Ca₂ * (((Np : ℝ) * κI) ^ (J - 1))⁻¹ + Ct * ((Np : ℝ) * κI) ^ (J - 1)) -
        (Ca₂ + Ct) * (Ca₁ * (((Np : ℝ) * κI) ^ (J - 1))⁻¹ + Ct * ((Np : ℝ) * κI) ^ (J - 1)) =
      (Ca₂ - Ca₁) * Ct * ((((Np : ℝ) * κI) ^ (J - 1))⁻¹ - ((Np : ℝ) * κI) ^ (J - 1)) := by
    ring
  have hpos :
      0 < (Ca₂ - Ca₁) * Ct * ((((Np : ℝ) * κI) ^ (J - 1))⁻¹ - ((Np : ℝ) * κI) ^ (J - 1)) :=
    mul_pos (mul_pos (sub_pos.mpr h12) hCt) (sub_pos.mpr hq_lt_inv)
  linarith

end Scheme1Comparison

/-! ### 2. Comparison with Scheme 2 (All-Passive-IRS Benchmark) -/

section Scheme2Comparison

private lemma gammaOpt_div_gammaPassive_eq {Pt Pa σSq κB κI κU : ℝ}
    (hPt : 0 < Pt) (hPa : 0 < Pa) (hσ : 0 < σSq) (hκB : κB ≠ 0) (hκI : 0 < κI) (hκU : κU ≠ 0)
    {M Na Np J : ℕ} (hM : 1 ≤ M) (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hJ : 1 ≤ J) (l : ℕ) :
    let Ca := channelConstCa Pa Na κU
    let Ct := channelConstCt Pt M κB
    gammaOpt Ca Ct σSq κI Na Np J l / gammaPassive Pt Pa σSq κB κI κU M Na Np J =
      ((Na : ℝ) ^ 2 * Pt * Pa) /
        ((Pt + (Na : ℝ) * Pa) * (Np : ℝ) ^ 2 *
          (Ca * ((Np : ℝ) * κI) ^ (2 * (J - l)) +
            Ct * ((Np : ℝ) * κI) ^ (2 * (l - 1)) + σSq)) := by
  dsimp only
  have hCa : 0 < channelConstCa Pa Na κU := channelConstCa_pos hPa hNa hκU
  have hCt : 0 < channelConstCt Pt M κB := channelConstCt_pos hPt hM hκB
  have hb : 0 < (Np : ℝ) * κI := prod_Np_kappaI_pos hκI hNp
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hNa_pos : (0 : ℝ) < Na := Nat.cast_pos.mpr hNa
  have hNp_pos : (0 : ℝ) < Np := Nat.cast_pos.mpr hNp
  have hP_pos : 0 < Pt + (Na : ℝ) * Pa := by positivity
  have hd :
      0 < channelConstCa Pa Na κU * ((Np : ℝ) * κI) ^ (2 * (J - l)) +
        channelConstCt Pt M κB * ((Np : ℝ) * κI) ^ (2 * (l - 1)) + σSq := by positivity
  have hpow_J : (Np : ℝ) ^ (2 * J) = (Np : ℝ) ^ 2 * (Np : ℝ) ^ (2 * (J - 1)) := by
    rw [show 2 * J = 2 + 2 * (J - 1) by omega, pow_add]
  rw [channelConstCa_def, channelConstCt_def] at hd
  rw [gammaOpt_def, gammaPassive_def, channelConstCa_def, channelConstCt_def]
  rw [hpow_J]
  field_simp [hPt.ne', hPa.ne', hσ.ne', hκB, hκI.ne', hκU, hM_pos.ne', hNa_pos.ne', hNp_pos.ne',
    hP_pos.ne', hd.ne']
  rw [mul_pow]
  ring

/-- Exact ratio `γ_A⋆ / γ_P` between the optimal active-IRS WIT SNR and the all-passive-IRS
benchmark (first equality of Equation 23). -/
theorem gammaOptimalAirs_div_gammaPassive_eq {Pt Pa σSq κB κI κU : ℝ}
    (hPt : 0 < Pt) (hPa : 0 < Pa) (hσ : 0 < σSq) (hκB : κB ≠ 0) (hκI : 0 < κI) (hκU : κU ≠ 0)
    {M Na Np J : ℕ} (hM : 1 ≤ M) (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hJ : 1 ≤ J) :
    let Ca := channelConstCa Pa Na κU
    let Ct := channelConstCt Pt M κB
    let lOpt := witOptimalIndex Ca Ct σSq κI Na Np J
    gammaOptimalAirs Ca Ct σSq κI Na Np J / gammaPassive Pt Pa σSq κB κI κU M Na Np J =
      ((Na : ℝ) ^ 2 * Pt * Pa) /
        ((Pt + (Na : ℝ) * Pa) * (Np : ℝ) ^ 2 *
          (Ca * ((Np : ℝ) * κI) ^ (2 * (J - lOpt)) +
            Ct * ((Np : ℝ) * κI) ^ (2 * (lOpt - 1)) + σSq)) :=
  gammaOpt_div_gammaPassive_eq hPt hPa hσ hκB hκI hκU hM hNa hNp hJ _

/-- Lower bound expression for `γ_A⋆ / γ_P` obtained from `γ_A⋆ ≥ γ(J)` (RHS of Equation 23). -/
noncomputable def witPassiveLowerBound (Pt Pa σSq κB κI κU : ℝ) (M Na Np J : ℕ) : ℝ :=
  ((Na : ℝ) ^ 2 * Pt * Pa) /
    ((Pt + (Na : ℝ) * Pa) * (Np : ℝ) ^ 2 *
      (channelConstCa Pa Na κU +
        channelConstCt Pt M κB * ((Np : ℝ) * κI) ^ (2 * (J - 1)) + σSq))

/-- Definitional unfolding of `witPassiveLowerBound`. -/
theorem witPassiveLowerBound_def (Pt Pa σSq κB κI κU : ℝ) (M Na Np J : ℕ) :
    witPassiveLowerBound Pt Pa σSq κB κI κU M Na Np J =
      ((Na : ℝ) ^ 2 * Pt * Pa) /
        ((Pt + (Na : ℝ) * Pa) * (Np : ℝ) ^ 2 *
          (channelConstCa Pa Na κU +
            channelConstCt Pt M κB * ((Np : ℝ) * κI) ^ (2 * (J - 1)) + σSq)) := by rfl

/-- Performance-gain lower bound `witPassiveLowerBound ≤ γ_A⋆ / γ_P` (inequality of
Equation 23). -/
theorem gammaOptimalAirs_div_gammaPassive_ge {Pt Pa σSq κB κI κU : ℝ}
    (hPt : 0 < Pt) (hPa : 0 < Pa) (hσ : 0 < σSq) (hκB : κB ≠ 0) (hκI : 0 < κI) (hκU : κU ≠ 0)
    {M Na Np J : ℕ} (hM : 1 ≤ M) (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hJ : 1 ≤ J)
    (hlt : (Np : ℝ) * κI < 1) :
    witPassiveLowerBound Pt Pa σSq κB κI κU M Na Np J ≤
      gammaOptimalAirs (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J /
        gammaPassive Pt Pa σSq κB κI κU M Na Np J := by
  have hCa : 0 < channelConstCa Pa Na κU := channelConstCa_pos hPa hNa hκU
  have hCt : 0 < channelConstCt Pt M κB := channelConstCt_pos hPt hM hκB
  have hgp_pos : 0 < gammaPassive Pt Pa σSq κB κI κU M Na Np J :=
    gammaPassive_pos hPt hPa.le hσ hκB hκI hκU hM hNp J
  have hopt_ge :
      gammaOpt (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J J ≤
        gammaOptimalAirs (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J :=
    witOptimalIndex_global_max hCa hCt hσ hκI hNa hNp hlt hJ le_rfl
  have hdiv_le := div_le_div_of_nonneg_right hopt_ge hgp_pos.le
  refine le_trans ?_ hdiv_le
  rw [witPassiveLowerBound_def,
    gammaOpt_div_gammaPassive_eq hPt hPa hσ hκB hκI hκU hM hNa hNp hJ J,
    Nat.sub_self, mul_zero, pow_zero, mul_one]

/-- Section III.D.2 Remark: `witPassiveLowerBound` is strictly decreasing in `N_p`. -/
theorem witPassiveLowerBound_strictAnti_Np {Pt Pa σSq κB κI κU : ℝ}
    (hPt : 0 < Pt) (hPa : 0 < Pa) (hσ : 0 ≤ σSq) (hκB : κB ≠ 0) (hκI : 0 < κI) (hκU : κU ≠ 0)
    {M Na J Np₁ Np₂ : ℕ} (hM : 1 ≤ M) (hNa : 1 ≤ Na)
    (hNp₁ : 1 ≤ Np₁) (h12 : Np₁ < Np₂) :
    witPassiveLowerBound Pt Pa σSq κB κI κU M Na Np₂ J <
      witPassiveLowerBound Pt Pa σSq κB κI κU M Na Np₁ J := by
  have hCa : 0 < channelConstCa Pa Na κU := channelConstCa_pos hPa hNa hκU
  have hCt : 0 < channelConstCt Pt M κB := channelConstCt_pos hPt hM hκB
  have hNp_lt : (Np₁ : ℝ) < (Np₂ : ℝ) := Nat.cast_lt.mpr h12
  have hNp_sq_lt : (Np₁ : ℝ) ^ 2 < (Np₂ : ℝ) ^ 2 := by nlinarith
  have hpow_le :
      ((Np₁ : ℝ) * κI) ^ (2 * (J - 1)) ≤ ((Np₂ : ℝ) * κI) ^ (2 * (J - 1)) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact mul_le_mul_of_nonneg_right hNp_lt.le hκI.le
  have hterm₁_pos :
      0 < channelConstCa Pa Na κU +
        channelConstCt Pt M κB * ((Np₁ : ℝ) * κI) ^ (2 * (J - 1)) + σSq := by positivity
  have hterm_le :
      channelConstCa Pa Na κU +
          channelConstCt Pt M κB * ((Np₁ : ℝ) * κI) ^ (2 * (J - 1)) + σSq ≤
        channelConstCa Pa Na κU +
          channelConstCt Pt M κB * ((Np₂ : ℝ) * κI) ^ (2 * (J - 1)) + σSq := by
    gcongr
  have hmul_lt :
      (Np₁ : ℝ) ^ 2 *
          (channelConstCa Pa Na κU +
            channelConstCt Pt M κB * ((Np₁ : ℝ) * κI) ^ (2 * (J - 1)) + σSq) <
        (Np₂ : ℝ) ^ 2 *
          (channelConstCa Pa Na κU +
            channelConstCt Pt M κB * ((Np₂ : ℝ) * κI) ^ (2 * (J - 1)) + σSq) :=
    mul_lt_mul_of_nonneg_of_pos hNp_sq_lt hterm_le (by positivity) (hterm₁_pos.trans_le hterm_le)
  have hP_pos : 0 < Pt + (Na : ℝ) * Pa := by positivity
  have hd1 :
      0 < (Pt + (Na : ℝ) * Pa) * (Np₁ : ℝ) ^ 2 *
        (channelConstCa Pa Na κU +
          channelConstCt Pt M κB * ((Np₁ : ℝ) * κI) ^ (2 * (J - 1)) + σSq) := by positivity
  have hden_lt :
      (Pt + (Na : ℝ) * Pa) * (Np₁ : ℝ) ^ 2 *
          (channelConstCa Pa Na κU +
            channelConstCt Pt M κB * ((Np₁ : ℝ) * κI) ^ (2 * (J - 1)) + σSq) <
        (Pt + (Na : ℝ) * Pa) * (Np₂ : ℝ) ^ 2 *
          (channelConstCa Pa Na κU +
            channelConstCt Pt M κB * ((Np₂ : ℝ) * κI) ^ (2 * (J - 1)) + σSq) := by
    calc
      (Pt + (Na : ℝ) * Pa) * (Np₁ : ℝ) ^ 2 * _
          = (Pt + (Na : ℝ) * Pa) * ((Np₁ : ℝ) ^ 2 * _) := by ring
      _ < (Pt + (Na : ℝ) * Pa) * ((Np₂ : ℝ) ^ 2 * _) := mul_lt_mul_of_pos_left hmul_lt hP_pos
      _ = (Pt + (Na : ℝ) * Pa) * (Np₂ : ℝ) ^ 2 * _ := by ring
  have hnum_pos : 0 < (Na : ℝ) ^ 2 * Pt * Pa := by positivity
  rw [witPassiveLowerBound_def, witPassiveLowerBound_def]
  exact div_lt_div_of_pos_left hnum_pos hd1 hden_lt

/-- When `1 < witPassiveLowerBound`, the optimal active/passive-IRS system strictly outperforms
the all-PIRS benchmark (`γ_P < γ_A⋆`). -/
theorem gammaPassive_lt_gammaOptimalAirs_of_one_lt_bound {Pt Pa σSq κB κI κU : ℝ}
    (hPt : 0 < Pt) (hPa : 0 < Pa) (hσ : 0 < σSq) (hκB : κB ≠ 0) (hκI : 0 < κI) (hκU : κU ≠ 0)
    {M Na Np J : ℕ} (hM : 1 ≤ M) (hNa : 1 ≤ Na) (hNp : 1 ≤ Np) (hJ : 1 ≤ J)
    (hlt : (Np : ℝ) * κI < 1)
    (hbound : 1 < witPassiveLowerBound Pt Pa σSq κB κI κU M Na Np J) :
    gammaPassive Pt Pa σSq κB κI κU M Na Np J <
      gammaOptimalAirs (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J := by
  have hgp_pos : 0 < gammaPassive Pt Pa σSq κB κI κU M Na Np J :=
    gammaPassive_pos hPt hPa.le hσ hκB hκI hκU hM hNp J
  have hgt1 :
      1 < gammaOptimalAirs (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J /
        gammaPassive Pt Pa σSq κB κI κU M Na Np J :=
    hbound.trans_le (gammaOptimalAirs_div_gammaPassive_ge hPt hPa hσ hκB hκI hκU hM hNa hNp hJ hlt)
  exact (one_lt_div hgp_pos).mp hgt1

end Scheme2Comparison

end Papers.arxiv_2301_05469
