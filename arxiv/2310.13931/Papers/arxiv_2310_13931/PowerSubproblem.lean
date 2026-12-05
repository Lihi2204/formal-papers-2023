module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hongjiang Lei, Jiacheng Jiang, Haosi Yang, Ki-Hong Park, Imran Shafique Ansari, Gaofeng Pan, and
Mohamed-Slim Alouini, "Trajectory and Power Design for Aerial CRNs with Colluding Eavesdroppers",
arXiv:2310.13931 (v1), https://arxiv.org/abs/2310.13931v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2310_13931.NetworkModel
import Papers.arxiv_2310_13931.ConvexityAndJensen

/-!
# Problem P1 Formulation and Transmit Power Subproblem (P1.1 and P1.2)

This module formalizes the joint problem `\mathcal{P}_1` (`\label{P1a}`–`\label{P1f}`), the
`[x]^+` non-smoothness elimination by zeroing negative-rate slots, and the transmit power
subproblems `\mathcal{P}_{1.1}` (`\label{P11a}`–`\label{P11b00}`) and `\mathcal{P}_{1.2}`
(`\label{RSEC2}`, `\label{019a}`–`\label{019c}`) from Sections III and IV-A of `arXiv:2310.13931v1`.

## Main declarations

- `AerialCRN.IsTrajectoryFeasible` and `AerialCRN.IsP1Feasible`: feasibility predicates for
  `\mathcal{P}_1` (`\label{P1b}`–`\label{P1f}`, using the repaired terminal boundary condition
  `q_S(N) = q_S^F`).
- `AerialCRN.powerSubSecrecyRate` and `AerialCRN.IsP11Feasible`: fixed-trajectory secrecy rate
  `R_{sec}^1(n)` without `[x]^+` and feasibility for `\mathcal{P}_{1.1}`.
- `AerialCRN.zeroNegSlots` and `AerialCRN.p1_plus_removal_equiv`: exact equivalence between
  `\mathcal{P}_1` and `\mathcal{P}_{1.1}` by setting `P_S(n) = 0` on slots where
  `R_S^L(n) - R_E(n) < 0`.
- `AerialCRN.powerSubTaylorRate` and `AerialCRN.IsP12Feasible`: first-order Taylor lower bound
  `R_{sec}^2(n)` and feasibility for `\mathcal{P}_{1.2}`.
- `AerialCRN.powerSubTaylorRate_le`, `AerialCRN.isP12Feasible_self`, and
  `AerialCRN.isP11Feasible_of_isP12Feasible`: lower-bound validity, iterate consistency, and
  feasibility preservation from `\mathcal{P}_{1.2}` to `\mathcal{P}_{1.1}`.
- `AerialCRN.concaveOn_powerSubTaylorRate_sum` and `AerialCRN.convex_p12FeasibleSet`:
  concavity of the objective and convexity of the feasible set of `\mathcal{P}_{1.2}`.
-/

@[expose] public section

open Finset Real Set
open scoped BigOperators

namespace AerialCRN

/-- Trajectory feasibility constraints `\label{P1e}`–`\label{P1f}`: initial waypoint `q_S^I`,
terminal waypoint `q_S^F` at slot `N`, and maximum slot displacement `V_S^{max} δ_t`. -/
def IsTrajectoryFeasible {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (q : Trajectory N) : Prop :=
  q.pos 0 = cfg.initPos ∧
  q.pos (Fin.last N) = cfg.finalPos ∧
  ∀ n : Fin N, dist (q.pos n.succ) (q.pos n.castSucc) ≤ cfg.maxUavSpeed * cfg.slotDuration

/-- Joint feasibility for problem `\mathcal{P}_1` (`\label{P1b}`–`\label{P1f}`). -/
def IsP1Feasible {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) : Prop :=
  cfg.seeThreshold ≤ secrecyEnergyEfficiency cfg P q ∧
  (∀ n : Fin N, 0 ≤ P.power n ∧ P.power n ≤ cfg.maxUavPower) ∧
  (∀ r : Fin R,
    (∑ n : Fin N, worstPrimInterference cfg P q n r) / (N : ℝ) ≤ cfg.itThreshold r) ∧
  IsTrajectoryFeasible cfg q

/-- Effective legitimate channel-to-interference-plus-noise coefficient `A_n` in slot `n` for
given trajectory `q`. -/
noncomputable def powerGainCoeff {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (q : Trajectory N) (n : Fin N) : ℝ :=
  ∑ k : Fin K,
    losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k)) /
      (cfg.refGain * cfg.eavesPower *
          ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
        cfg.noisePower)

/-- Effective colluding eavesdropper channel-to-noise coefficient `B_n` in slot `n` for given
trajectory `q`. -/
noncomputable def eavesGainCoeff {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (q : Trajectory N) (n : Fin N) : ℝ :=
  ∑ m : Fin M, worstUavEavesGain cfg q n m / cfg.noisePower

/-- Smooth fixed-trajectory secrecy rate
`R_{sec}^1(n) = log_2(1 + A_n P_S(n)) - log_2(1 + B_n P_S(n))` without `[x]^+`. -/
noncomputable def powerSubSecrecyRate {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) : ℝ :=
  Real.logb 2 (1 + powerGainCoeff cfg q n * P.power n) -
    Real.logb 2 (1 + eavesGainCoeff cfg q n * P.power n)

/-- Feasibility predicate for fixed-trajectory power subproblem `\mathcal{P}_{1.1}`. -/
def IsP11Feasible {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (q : Trajectory N) (P : PowerAllocation N) : Prop :=
  cfg.seeThreshold ≤ (∑ n : Fin N, powerSubSecrecyRate cfg P q n) / (∑ n : Fin N, P.power n) ∧
  (∀ n : Fin N, 0 ≤ P.power n ∧ P.power n ≤ cfg.maxUavPower) ∧
  (∀ r : Fin R,
    (∑ n : Fin N, worstPrimInterference cfg P q n r) / (N : ℝ) ≤ cfg.itThreshold r)

/-- First-order Taylor lower-bound surrogate `R_{sec}^2(n)` at iterate `PPrev`. -/
noncomputable def powerSubTaylorRate {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (q : Trajectory N) (PPrev P : PowerAllocation N) (n : Fin N) : ℝ :=
  Real.logb 2 (1 + powerGainCoeff cfg q n * P.power n) -
    Real.logb 2 (1 + eavesGainCoeff cfg q n * PPrev.power n) -
    eavesGainCoeff cfg q n /
      (Real.log 2 * (1 + eavesGainCoeff cfg q n * PPrev.power n)) *
      (P.power n - PPrev.power n)

/-- Feasibility predicate for convexified power subproblem `\mathcal{P}_{1.2}`
(`\label{019b}`–`\label{019c}`). -/
def IsP12Feasible {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (q : Trajectory N) (PPrev P : PowerAllocation N) : Prop :=
  cfg.seeThreshold * (∑ n : Fin N, P.power n) ≤
    ∑ n : Fin N, powerSubTaylorRate cfg q PPrev P n ∧
  (∀ n : Fin N, 0 ≤ P.power n ∧ P.power n ≤ cfg.maxUavPower) ∧
  (∀ r : Fin R,
    (∑ n : Fin N, worstPrimInterference cfg P q n r) / (N : ℝ) ≤ cfg.itThreshold r)

/-- Power allocation obtained from `P` by zeroing transmit power on slots where
`R_{sec}^1(n) < 0`. -/
noncomputable def zeroNegSlots {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) : PowerAllocation N where
  power n := if 0 ≤ powerSubSecrecyRate cfg P q n then P.power n else 0

theorem isTrajectoryFeasible_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (q : Trajectory N) :
    IsTrajectoryFeasible cfg q ↔
      q.pos 0 = cfg.initPos ∧
      q.pos (Fin.last N) = cfg.finalPos ∧
      ∀ n : Fin N,
        dist (q.pos n.succ) (q.pos n.castSucc) ≤ cfg.maxUavSpeed * cfg.slotDuration :=
  Iff.rfl

theorem isP1Feasible_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) :
    IsP1Feasible cfg P q ↔
      cfg.seeThreshold ≤ secrecyEnergyEfficiency cfg P q ∧
      (∀ n : Fin N, 0 ≤ P.power n ∧ P.power n ≤ cfg.maxUavPower) ∧
      (∀ r : Fin R,
        (∑ n : Fin N, worstPrimInterference cfg P q n r) / (N : ℝ) ≤ cfg.itThreshold r) ∧
      IsTrajectoryFeasible cfg q :=
  Iff.rfl

theorem powerGainCoeff_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (q : Trajectory N) (n : Fin N) :
    powerGainCoeff cfg q n =
      ∑ k : Fin K,
        losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k)) /
          (cfg.refGain * cfg.eavesPower *
              ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
            cfg.noisePower) := rfl

theorem eavesGainCoeff_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (q : Trajectory N) (n : Fin N) :
    eavesGainCoeff cfg q n = ∑ m : Fin M, worstUavEavesGain cfg q n m / cfg.noisePower := rfl

theorem powerSubSecrecyRate_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) :
    powerSubSecrecyRate cfg P q n =
      Real.logb 2 (1 + powerGainCoeff cfg q n * P.power n) -
        Real.logb 2 (1 + eavesGainCoeff cfg q n * P.power n) := rfl

theorem isP11Feasible_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (q : Trajectory N) (P : PowerAllocation N) :
    IsP11Feasible cfg q P ↔
      cfg.seeThreshold ≤ (∑ n : Fin N, powerSubSecrecyRate cfg P q n) / (∑ n : Fin N, P.power n) ∧
      (∀ n : Fin N, 0 ≤ P.power n ∧ P.power n ≤ cfg.maxUavPower) ∧
      (∀ r : Fin R,
        (∑ n : Fin N, worstPrimInterference cfg P q n r) / (N : ℝ) ≤ cfg.itThreshold r) :=
  Iff.rfl

theorem powerSubTaylorRate_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (q : Trajectory N) (PPrev P : PowerAllocation N) (n : Fin N) :
    powerSubTaylorRate cfg q PPrev P n =
      Real.logb 2 (1 + powerGainCoeff cfg q n * P.power n) -
        Real.logb 2 (1 + eavesGainCoeff cfg q n * PPrev.power n) -
        eavesGainCoeff cfg q n /
          (Real.log 2 * (1 + eavesGainCoeff cfg q n * PPrev.power n)) *
          (P.power n - PPrev.power n) := rfl

theorem isP12Feasible_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (q : Trajectory N) (PPrev P : PowerAllocation N) :
    IsP12Feasible cfg q PPrev P ↔
      cfg.seeThreshold * (∑ n : Fin N, P.power n) ≤
        ∑ n : Fin N, powerSubTaylorRate cfg q PPrev P n ∧
      (∀ n : Fin N, 0 ≤ P.power n ∧ P.power n ≤ cfg.maxUavPower) ∧
      (∀ r : Fin R,
        (∑ n : Fin N, worstPrimInterference cfg P q n r) / (N : ℝ) ≤ cfg.itThreshold r) :=
  Iff.rfl

@[simp]
theorem zeroNegSlots_apply {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) :
    (zeroNegSlots cfg P q).power n =
      if 0 ≤ powerSubSecrecyRate cfg P q n then P.power n else 0 := rfl

/-- Nonnegativity of `powerGainCoeff cfg q n` under `NetworkAssumptions`. -/
theorem powerGainCoeff_nonneg {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (q : Trajectory N) (n : Fin N) :
    0 ≤ powerGainCoeff cfg q n := by
  rw [powerGainCoeff_def]
  refine sum_nonneg fun k _ ↦ ?_
  have hnum : 0 ≤ losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k)) :=
    (losChannelGain_pos hcfg.refGain_pos hcfg.altitude_pos).le
  have hA : 0 ≤ cfg.refGain * cfg.eavesPower *
      ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) :=
    mul_nonneg (mul_nonneg hcfg.refGain_pos.le hcfg.eavesPower_nonneg)
      (sum_nonneg fun m _ ↦ Real.rpow_nonneg (worstCogEavesDist_pos hcfg k m).le _)
  exact div_nonneg hnum (by linarith [hcfg.noisePower_pos])

/-- Nonnegativity of `eavesGainCoeff cfg q n` under `NetworkAssumptions`. -/
theorem eavesGainCoeff_nonneg {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (q : Trajectory N) (n : Fin N) :
    0 ≤ eavesGainCoeff cfg q n := by
  rw [eavesGainCoeff_def]
  refine sum_nonneg fun m _ ↦ ?_
  rw [worstUavEavesGain_def]
  exact div_nonneg (losChannelGain_pos hcfg.refGain_pos hcfg.altitude_pos).le
    hcfg.noisePower_pos.le

/-- Algebraic equivalence
`powerSubSecrecyRate cfg P q n = legitRateLower cfg P q n - eavesRate cfg P q n`. -/
theorem powerSubSecrecyRate_eq {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) :
    powerSubSecrecyRate cfg P q n = legitRateLower cfg P q n - eavesRate cfg P q n := by
  rw [powerSubSecrecyRate_def, powerGainCoeff_def, eavesGainCoeff_def,
    legitRateLower_def, eavesRate_def]
  have h1 : (∑ k : Fin K,
      losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k)) /
        (cfg.refGain * cfg.eavesPower *
            ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
          cfg.noisePower)) * P.power n =
      ∑ k : Fin K,
        (P.power n * losChannelGain cfg.refGain cfg.altitude
            (uavNodeDist q n (cfg.cogUserPos k))) /
          (cfg.refGain * cfg.eavesPower *
              ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
            cfg.noisePower) := by
    rw [sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  have h2 : (∑ m : Fin M, worstUavEavesGain cfg q n m / cfg.noisePower) * P.power n =
      ∑ m : Fin M, eavesSinr cfg P q n m := by
    rw [sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [eavesSinr_def]
    ring
  rw [h1, h2]

/-- `powerSubSecrecyRate` vanishes when `P_S(n) = 0`. -/
@[simp]
theorem powerSubSecrecyRate_zero_power {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) (hP : P.power n = 0) :
    powerSubSecrecyRate cfg P q n = 0 := by
  rw [powerSubSecrecyRate_def, hP, mul_zero, mul_zero, add_zero, Real.logb_one, sub_self]

/-- Zeroing negative-rate slots makes `R_{sec}^1(n)` everywhere nonnegative and equal to
`secrecyRate cfg P q n`. -/
theorem powerSubSecrecyRate_zeroNegSlots_eq_secrecyRate {K M R N : ℕ}
    (cfg : NetworkConfig K M R) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) :
    powerSubSecrecyRate cfg (zeroNegSlots cfg P q) q n = secrecyRate cfg P q n := by
  rw [secrecyRate_def, ← powerSubSecrecyRate_eq cfg P q n]
  by_cases h : 0 ≤ powerSubSecrecyRate cfg P q n
  · have hpow : (zeroNegSlots cfg P q).power n = P.power n := by simp [h]
    have hrate : powerSubSecrecyRate cfg (zeroNegSlots cfg P q) q n =
        powerSubSecrecyRate cfg P q n := by
      rw [powerSubSecrecyRate_def, powerSubSecrecyRate_def, hpow]
    rw [hrate, max_eq_right h]
  · have hpow : (zeroNegSlots cfg P q).power n = 0 := by simp [h]
    rw [powerSubSecrecyRate_zero_power cfg (zeroNegSlots cfg P q) q n hpow,
      max_eq_left (le_of_not_ge h)]

/-- `zeroNegSlots cfg P q` preserves `secrecyRate` at every slot. -/
theorem secrecyRate_zeroNegSlots_eq {K M R N : ℕ}
    (cfg : NetworkConfig K M R) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) :
    secrecyRate cfg (zeroNegSlots cfg P q) q n = secrecyRate cfg P q n := by
  rw [secrecyRate_def, ← powerSubSecrecyRate_eq cfg (zeroNegSlots cfg P q) q n,
    powerSubSecrecyRate_zeroNegSlots_eq_secrecyRate,
    max_eq_right (secrecyRate_nonneg cfg P q n)]

/-- If `(P, q)` is feasible for `\mathcal{P}_1`, then `zeroNegSlots cfg P q` is feasible for both
`\mathcal{P}_{1.1}` and `\mathcal{P}_1` and achieves the exact same time-averaged secrecy rate. -/
theorem isP11Feasible_zeroNegSlots {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {P : PowerAllocation N} {q : Trajectory N}
    (hfeas : IsP1Feasible cfg P q) :
    IsP11Feasible cfg q (zeroNegSlots cfg P q) ∧
      IsP1Feasible cfg (zeroNegSlots cfg P q) q ∧
      (∑ n : Fin N, powerSubSecrecyRate cfg (zeroNegSlots cfg P q) q n) / (N : ℝ) =
        avgSecrecyRate cfg P q := by
  rcases hfeas with ⟨hsee, hpow, hit, htraj⟩
  set P' : PowerAllocation N := zeroNegSlots cfg P q
  have hP'_bounds : ∀ n : Fin N, 0 ≤ P'.power n ∧ P'.power n ≤ cfg.maxUavPower := by
    intro n
    by_cases h : 0 ≤ powerSubSecrecyRate cfg P q n
    · have hp : P'.power n = P.power n := by simp [P', h]
      rw [hp]
      exact hpow n
    · have hp : P'.power n = 0 := by simp [P', h]
      rw [hp]
      exact ⟨le_rfl, hcfg.maxUavPower_pos.le⟩
  have hP'_le : ∀ n : Fin N, P'.power n ≤ P.power n := by
    intro n
    by_cases h : 0 ≤ powerSubSecrecyRate cfg P q n
    · have hp : P'.power n = P.power n := by simp [P', h]
      rw [hp]
    · have hp : P'.power n = 0 := by simp [P', h]
      rw [hp]
      exact (hpow n).1
  have hit' : ∀ r : Fin R,
      (∑ n : Fin N, worstPrimInterference cfg P' q n r) / (N : ℝ) ≤ cfg.itThreshold r := by
    intro r
    have hslot : ∀ n : Fin N,
        worstPrimInterference cfg P' q n r ≤ worstPrimInterference cfg P q n r := by
      intro n
      rw [worstPrimInterference_def, worstPrimInterference_def]
      refine add_le_add ?_ le_rfl
      exact mul_le_mul_of_nonneg_right (hP'_le n)
        (losChannelGain_pos hcfg.refGain_pos hcfg.altitude_pos).le
    have hsum : (∑ n : Fin N, worstPrimInterference cfg P' q n r) / (N : ℝ) ≤
        (∑ n : Fin N, worstPrimInterference cfg P q n r) / (N : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun n _ ↦ hslot n) (Nat.cast_nonneg N)
    linarith [hit r]
  have hnum_eq : (∑ n : Fin N, powerSubSecrecyRate cfg P' q n) =
      ∑ n : Fin N, secrecyRate cfg P q n :=
    sum_congr rfl fun n _ ↦ powerSubSecrecyRate_zeroNegSlots_eq_secrecyRate cfg P q n
  have hsec_eq : (∑ n : Fin N, secrecyRate cfg P' q n) =
      ∑ n : Fin N, secrecyRate cfg P q n :=
    sum_congr rfl fun n _ ↦ secrecyRate_zeroNegSlots_eq cfg P q n
  have hsee' : cfg.seeThreshold ≤
      (∑ n : Fin N, powerSubSecrecyRate cfg P' q n) / (∑ n : Fin N, P'.power n) := by
    rw [hnum_eq]
    by_cases hsumP' : ∑ n : Fin N, P'.power n = 0
    · have hzero' : ∀ n : Fin N, P'.power n = 0 := fun n ↦
        (sum_eq_zero_iff_of_nonneg fun k _ ↦ (hP'_bounds k).1).mp hsumP' n (mem_univ n)
      have hsec_zero : ∀ n : Fin N, secrecyRate cfg P q n = 0 := by
        intro n
        rw [← secrecyRate_zeroNegSlots_eq cfg P q n]
        exact secrecyRate_zero_power cfg P' q n (hzero' n)
      have hnum0 : ∑ n : Fin N, secrecyRate cfg P q n = 0 :=
        sum_eq_zero fun n _ ↦ hsec_zero n
      have hsee0 : secrecyEnergyEfficiency cfg P q = 0 := by
        rw [secrecyEnergyEfficiency_def, hnum0, zero_div]
      rw [hsee0] at hsee
      rw [hsumP', div_zero]
      exact hsee
    · have hpos' : 0 < ∑ n : Fin N, P'.power n :=
        lt_of_le_of_ne (sum_nonneg fun n _ ↦ (hP'_bounds n).1) (Ne.symm hsumP')
      have hden_le : ∑ n : Fin N, P'.power n ≤ ∑ n : Fin N, P.power n :=
        sum_le_sum fun n _ ↦ hP'_le n
      have hnum_nonneg : 0 ≤ ∑ n : Fin N, secrecyRate cfg P q n :=
        sum_nonneg fun n _ ↦ secrecyRate_nonneg cfg P q n
      rw [secrecyEnergyEfficiency_def] at hsee
      have hdiv_le : (∑ n : Fin N, secrecyRate cfg P q n) / (∑ n : Fin N, P.power n) ≤
          (∑ n : Fin N, secrecyRate cfg P q n) / (∑ n : Fin N, P'.power n) :=
        div_le_div_of_nonneg_left hnum_nonneg hpos' hden_le
      linarith
  have hsee_p1 : cfg.seeThreshold ≤ secrecyEnergyEfficiency cfg P' q := by
    rw [secrecyEnergyEfficiency_def, hsec_eq, ← hnum_eq]
    exact hsee'
  have hobj_eq : (∑ n : Fin N, powerSubSecrecyRate cfg P' q n) / (N : ℝ) =
      avgSecrecyRate cfg P q := by
    rw [avgSecrecyRate_def, hnum_eq]
  exact ⟨⟨hsee', hP'_bounds, hit'⟩, ⟨hsee_p1, hP'_bounds, hit', htraj⟩, hobj_eq⟩

/-- Equivalence between `\mathcal{P}_1` (with `[x]^+`) and `\mathcal{P}_{1.1}` (without
`[x]^+`) for fixed trajectory `q`: every `\mathcal{P}_{1.1}`-feasible power allocation is
`\mathcal{P}_1`-feasible with at least as high objective, and every `\mathcal{P}_1`-feasible power
allocation maps via `zeroNegSlots` to a `\mathcal{P}_{1.1}`-feasible one with equal objective. -/
theorem p1_plus_removal_equiv {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {q : Trajectory N} (htraj : IsTrajectoryFeasible cfg q) :
    (∀ P : PowerAllocation N, IsP11Feasible cfg q P →
      IsP1Feasible cfg P q ∧
        (∑ n : Fin N, powerSubSecrecyRate cfg P q n) / (N : ℝ) ≤ avgSecrecyRate cfg P q) ∧
    (∀ P : PowerAllocation N, IsP1Feasible cfg P q →
      ∃ P' : PowerAllocation N, IsP11Feasible cfg q P' ∧
        (∑ n : Fin N, powerSubSecrecyRate cfg P' q n) / (N : ℝ) = avgSecrecyRate cfg P q) := by
  refine ⟨?_, ?_⟩
  · intro P ⟨hsee, hpow, hit⟩
    have hslot_le : ∀ n : Fin N, powerSubSecrecyRate cfg P q n ≤ secrecyRate cfg P q n := by
      intro n
      rw [secrecyRate_def, ← powerSubSecrecyRate_eq cfg P q n]
      exact le_max_right _ _
    have hsum_le : ∑ n : Fin N, powerSubSecrecyRate cfg P q n ≤
        ∑ n : Fin N, secrecyRate cfg P q n := sum_le_sum fun n _ ↦ hslot_le n
    have hsee_p1 : cfg.seeThreshold ≤ secrecyEnergyEfficiency cfg P q := by
      rw [secrecyEnergyEfficiency_def]
      have hden_nonneg : 0 ≤ ∑ n : Fin N, P.power n := sum_nonneg fun n _ ↦ (hpow n).1
      exact hsee.trans (div_le_div_of_nonneg_right hsum_le hden_nonneg)
    have hobj_le : (∑ n : Fin N, powerSubSecrecyRate cfg P q n) / (N : ℝ) ≤
        avgSecrecyRate cfg P q := by
      rw [avgSecrecyRate_def]
      exact div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg N)
    exact ⟨⟨hsee_p1, hpow, hit, htraj⟩, hobj_le⟩
  · intro P hfeas
    obtain ⟨h11, _, hobj⟩ := isP11Feasible_zeroNegSlots hcfg hfeas
    exact ⟨zeroNegSlots cfg P q, h11, hobj⟩

/-- First-order Taylor lower bound `\label{RSEC2}`:
`powerSubTaylorRate cfg q PPrev P n ≤ powerSubSecrecyRate cfg P q n` for nonnegative inputs. -/
theorem powerSubTaylorRate_le {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (q : Trajectory N) (PPrev P : PowerAllocation N) (n : Fin N)
    (hP : 0 ≤ P.power n) (hPPrev : 0 ≤ PPrev.power n) :
    powerSubTaylorRate cfg q PPrev P n ≤ powerSubSecrecyRate cfg P q n := by
  rw [powerSubTaylorRate_def, powerSubSecrecyRate_def]
  have htay := logb_one_add_mul_le_taylor (eavesGainCoeff_nonneg hcfg q n) hP hPPrev
  linarith

/-- Exact agreement of `powerSubTaylorRate` and `powerSubSecrecyRate` at `P = PPrev`. -/
@[simp]
theorem powerSubTaylorRate_self {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (q : Trajectory N) (PPrev : PowerAllocation N) (n : Fin N) :
    powerSubTaylorRate cfg q PPrev PPrev n = powerSubSecrecyRate cfg PPrev q n := by
  rw [powerSubTaylorRate_def, powerSubSecrecyRate_def, sub_self, mul_zero, sub_zero]

/-- At `P_S(n) = 0`, the Taylor surrogate `powerSubTaylorRate cfg q PPrev P n` is nonpositive
for any `PPrev.power n ≥ 0`. -/
theorem powerSubTaylorRate_zero_nonpos {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (q : Trajectory N) (PPrev P : PowerAllocation N) (n : Fin N)
    (hP0 : P.power n = 0) (hPPrev : 0 ≤ PPrev.power n) :
    powerSubTaylorRate cfg q PPrev P n ≤ 0 := by
  have hle := powerSubTaylorRate_le hcfg q PPrev P n (by rw [hP0]) hPPrev
  rw [powerSubSecrecyRate_zero_power cfg P q n hP0] at hle
  exact hle

/-- If `PPrev` is feasible for `\mathcal{P}_{1.1}`, then `PPrev` is also feasible for
`\mathcal{P}_{1.2}` at expansion point `PPrev`. -/
theorem isP12Feasible_self {K M R N : ℕ} {cfg : NetworkConfig K M R}
    {q : Trajectory N} {PPrev : PowerAllocation N} (hfeas : IsP11Feasible cfg q PPrev) :
    IsP12Feasible cfg q PPrev PPrev := by
  rcases hfeas with ⟨hsee, hpow, hit⟩
  refine ⟨?_, hpow, hit⟩
  have hsum_eq : ∑ n : Fin N, powerSubTaylorRate cfg q PPrev PPrev n =
      ∑ n : Fin N, powerSubSecrecyRate cfg PPrev q n :=
    sum_congr rfl fun n _ ↦ powerSubTaylorRate_self cfg q PPrev n
  rw [hsum_eq]
  by_cases hsumP : ∑ n : Fin N, PPrev.power n = 0
  · rw [hsumP, mul_zero]
    have hzero : ∀ n : Fin N, PPrev.power n = 0 := fun n ↦
      (sum_eq_zero_iff_of_nonneg fun k _ ↦ (hpow k).1).mp hsumP n (mem_univ n)
    have hnum0 : ∑ n : Fin N, powerSubSecrecyRate cfg PPrev q n = 0 :=
      sum_eq_zero fun n _ ↦ powerSubSecrecyRate_zero_power cfg PPrev q n (hzero n)
    rw [hnum0]
  · have hpos : 0 < ∑ n : Fin N, PPrev.power n :=
      lt_of_le_of_ne (sum_nonneg fun n _ ↦ (hpow n).1) (Ne.symm hsumP)
    exact (le_div_iff₀ hpos).mp hsee

/-- Any `\mathcal{P}_{1.2}`-feasible power allocation `P` with positive total power (or `Ψ = 0`)
is feasible for `\mathcal{P}_{1.1}`. -/
theorem isP11Feasible_of_isP12Feasible_of_pos_power {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {q : Trajectory N} {PPrev P : PowerAllocation N}
    (hPPrev : ∀ n : Fin N, 0 ≤ PPrev.power n) (hfeas : IsP12Feasible cfg q PPrev P)
    (hpos : 0 < ∑ n : Fin N, P.power n ∨ cfg.seeThreshold = 0) :
    IsP11Feasible cfg q P := by
  rcases hfeas with ⟨hsee12, hpow, hit⟩
  refine ⟨?_, hpow, hit⟩
  have hrate_le : ∑ n : Fin N, powerSubTaylorRate cfg q PPrev P n ≤
      ∑ n : Fin N, powerSubSecrecyRate cfg P q n :=
    sum_le_sum fun n _ ↦ powerSubTaylorRate_le hcfg q PPrev P n (hpow n).1 (hPPrev n)
  rcases hpos with hPpos | hΨ0
  · exact (le_div_iff₀ hPpos).mpr (hsee12.trans hrate_le)
  · rw [hΨ0]
    by_cases hsumP : ∑ n : Fin N, P.power n = 0
    · rw [hsumP, div_zero]
    · have hPpos : 0 < ∑ n : Fin N, P.power n :=
        lt_of_le_of_ne (sum_nonneg fun n _ ↦ (hpow n).1) (Ne.symm hsumP)
      rw [hΨ0, zero_mul] at hsee12
      exact div_nonneg (hsee12.trans hrate_le) hPpos.le

/-- Any `\mathcal{P}_{1.2}`-feasible power allocation `P` achieving strictly positive Taylor
objective `∑ n, R_{sec}^2(n) > 0` automatically has positive total power and is feasible for
`\mathcal{P}_{1.1}`. -/
theorem isP11Feasible_of_isP12Feasible_of_pos_obj {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {q : Trajectory N} {PPrev P : PowerAllocation N}
    (hPPrev : ∀ n : Fin N, 0 ≤ PPrev.power n) (hfeas : IsP12Feasible cfg q PPrev P)
    (hobj : 0 < ∑ n : Fin N, powerSubTaylorRate cfg q PPrev P n) :
    IsP11Feasible cfg q P := by
  refine isP11Feasible_of_isP12Feasible_of_pos_power hcfg hPPrev hfeas (Or.inl ?_)
  by_contra hnot
  have hsum0 : ∑ n : Fin N, P.power n = 0 :=
    le_antisymm (le_of_not_gt hnot) (sum_nonneg fun n _ ↦ (hfeas.2.1 n).1)
  have hzero : ∀ n : Fin N, P.power n = 0 := fun n ↦
    (sum_eq_zero_iff_of_nonneg fun k _ ↦ (hfeas.2.1 k).1).mp hsum0 n (mem_univ n)
  have hle0 : ∑ n : Fin N, powerSubTaylorRate cfg q PPrev P n ≤ 0 :=
    sum_nonpos fun n _ ↦ powerSubTaylorRate_zero_nonpos hcfg q PPrev P n (hzero n) (hPPrev n)
  linarith

/-- Concavity of the `\mathcal{P}_{1.2}` objective `p ↦ ∑ n, powerSubTaylorRate cfg q PPrev ⟨p⟩ n`
on the nonnegative orthant `{p : Fin N → ℝ | ∀ n, 0 ≤ p n}`. -/
theorem concaveOn_powerSubTaylorRate_sum {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (q : Trajectory N) (PPrev : PowerAllocation N) :
    ConcaveOn ℝ {p : Fin N → ℝ | ∀ n, 0 ≤ p n}
      (fun p ↦ ∑ n : Fin N, powerSubTaylorRate cfg q PPrev ⟨p⟩ n) := by
  have hconv : Convex ℝ {p : Fin N → ℝ | ∀ n, 0 ≤ p n} :=
    fun x hx y hy a b ha hb _ n ↦ add_nonneg (mul_nonneg ha (hx n)) (mul_nonneg hb (hy n))
  refine ⟨hconv, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hterm : ∀ n : Fin N,
      a * powerSubTaylorRate cfg q PPrev ⟨x⟩ n + b * powerSubTaylorRate cfg q PPrev ⟨y⟩ n ≤
        powerSubTaylorRate cfg q PPrev ⟨fun k ↦ a * x k + b * y k⟩ n := by
    intro n
    rw [powerSubTaylorRate_def, powerSubTaylorRate_def, powerSubTaylorRate_def]
    have hlog := (concaveOn_logb_one_add_mul (powerGainCoeff_nonneg hcfg q n)).2
      (hx n) (hy n) ha hb hab
    simp only [smul_eq_mul] at hlog
    set c : ℝ := Real.logb 2 (1 + eavesGainCoeff cfg q n * PPrev.power n)
    set s : ℝ := eavesGainCoeff cfg q n /
      (Real.log 2 * (1 + eavesGainCoeff cfg q n * PPrev.power n))
    have haff : a * (c + s * (x n - PPrev.power n)) + b * (c + s * (y n - PPrev.power n)) =
        c + s * ((a * x n + b * y n) - PPrev.power n) := by
      calc
        a * (c + s * (x n - PPrev.power n)) + b * (c + s * (y n - PPrev.power n))
          = (a + b) * c + s * ((a * x n + b * y n) - (a + b) * PPrev.power n) := by ring
        _ = c + s * ((a * x n + b * y n) - PPrev.power n) := by rw [hab, one_mul, one_mul]
    linarith
  calc
    a * (∑ n : Fin N, powerSubTaylorRate cfg q PPrev ⟨x⟩ n) +
        b * (∑ n : Fin N, powerSubTaylorRate cfg q PPrev ⟨y⟩ n)
      = ∑ n : Fin N,
          (a * powerSubTaylorRate cfg q PPrev ⟨x⟩ n +
            b * powerSubTaylorRate cfg q PPrev ⟨y⟩ n) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
    _ ≤ ∑ n : Fin N, powerSubTaylorRate cfg q PPrev ⟨fun k ↦ a * x k + b * y k⟩ n :=
        sum_le_sum fun n _ ↦ hterm n

/-- Convexity of the feasible set of `\mathcal{P}_{1.2}` (`\label{019a}`–`\label{019c}`). -/
theorem convex_p12FeasibleSet {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (q : Trajectory N) (PPrev : PowerAllocation N) :
    Convex ℝ {p : Fin N → ℝ | IsP12Feasible cfg q PPrev ⟨p⟩} := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hseeX, hpowX, hitX⟩
  rcases hy with ⟨hseeY, hpowY, hitY⟩
  set z : Fin N → ℝ := a • x + b • y
  have hz_pow : ∀ n : Fin N, 0 ≤ z n ∧ z n ≤ cfg.maxUavPower := by
    intro n
    have hz_eq : z n = a * x n + b * y n := by simp [z]
    rw [hz_eq]
    refine ⟨add_nonneg (mul_nonneg ha (hpowX n).1) (mul_nonneg hb (hpowY n).1), ?_⟩
    calc
      a * x n + b * y n ≤ a * cfg.maxUavPower + b * cfg.maxUavPower :=
        add_le_add (mul_le_mul_of_nonneg_left (hpowX n).2 ha)
          (mul_le_mul_of_nonneg_left (hpowY n).2 hb)
      _ = (a + b) * cfg.maxUavPower := by ring
      _ = cfg.maxUavPower := by rw [hab, one_mul]
  have hz_see : cfg.seeThreshold * (∑ n : Fin N, z n) ≤
      ∑ n : Fin N, powerSubTaylorRate cfg q PPrev ⟨z⟩ n := by
    have hconc := (concaveOn_powerSubTaylorRate_sum hcfg q PPrev).2
      (fun n ↦ (hpowX n).1) (fun n ↦ (hpowY n).1) ha hb hab
    simp only [smul_eq_mul] at hconc
    have hsum_z : ∑ n : Fin N, z n = a * (∑ n : Fin N, x n) + b * (∑ n : Fin N, y n) := by
      simp [z, mul_sum, sum_add_distrib]
    calc
      cfg.seeThreshold * (∑ n : Fin N, z n)
        = a * (cfg.seeThreshold * (∑ n : Fin N, x n)) +
            b * (cfg.seeThreshold * (∑ n : Fin N, y n)) := by
          rw [hsum_z]
          ring
      _ ≤ a * (∑ n : Fin N, powerSubTaylorRate cfg q PPrev ⟨x⟩ n) +
            b * (∑ n : Fin N, powerSubTaylorRate cfg q PPrev ⟨y⟩ n) :=
          add_le_add (mul_le_mul_of_nonneg_left hseeX ha)
            (mul_le_mul_of_nonneg_left hseeY hb)
      _ ≤ ∑ n : Fin N, powerSubTaylorRate cfg q PPrev ⟨z⟩ n := hconc
  have hz_it : ∀ r : Fin R,
      (∑ n : Fin N, worstPrimInterference cfg ⟨z⟩ q n r) / (N : ℝ) ≤ cfg.itThreshold r := by
    intro r
    have hslot : ∀ n : Fin N, worstPrimInterference cfg ⟨z⟩ q n r =
        a * worstPrimInterference cfg ⟨x⟩ q n r + b * worstPrimInterference cfg ⟨y⟩ q n r := by
      intro n
      rw [worstPrimInterference_def, worstPrimInterference_def, worstPrimInterference_def]
      dsimp only
      have hz_eq : z n = a * x n + b * y n := by simp [z]
      rw [hz_eq]
      set G : ℝ := cfg.eavesPower *
        ∑ m : Fin M, cfg.refGain / (worstPrimEavesDist cfg r m) ^ cfg.pathLossExp
      set hU : ℝ := losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.primUserPos r))
      calc
        (a * x n + b * y n) * hU + G
          = a * (x n * hU + G) + b * (y n * hU + G) - (a + b - 1) * G := by ring
        _ = a * (x n * hU + G) + b * (y n * hU + G) := by
            rw [hab, sub_self, zero_mul, sub_zero]
    have havg : (∑ n : Fin N, worstPrimInterference cfg ⟨z⟩ q n r) / (N : ℝ) =
        a * ((∑ n : Fin N, worstPrimInterference cfg ⟨x⟩ q n r) / (N : ℝ)) +
          b * ((∑ n : Fin N, worstPrimInterference cfg ⟨y⟩ q n r) / (N : ℝ)) := by
      simp_rw [hslot, sum_add_distrib, ← mul_sum]
      ring
    rw [havg]
    calc
      a * ((∑ n : Fin N, worstPrimInterference cfg ⟨x⟩ q n r) / (N : ℝ)) +
          b * ((∑ n : Fin N, worstPrimInterference cfg ⟨y⟩ q n r) / (N : ℝ))
        ≤ a * cfg.itThreshold r + b * cfg.itThreshold r :=
          add_le_add (mul_le_mul_of_nonneg_left (hitX r) ha)
            (mul_le_mul_of_nonneg_left (hitY r) hb)
      _ = (a + b) * cfg.itThreshold r := by ring
      _ = cfg.itThreshold r := by rw [hab, one_mul]
  exact ⟨hz_see, hz_pow, hz_it⟩

end AerialCRN
