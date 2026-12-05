module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hongjiang Lei, Jiacheng Jiang, Haosi Yang, Ki-Hong Park, Imran Shafique Ansari, Gaofeng Pan, and
Mohamed-Slim Alouini, "Trajectory and Power Design for Aerial CRNs with Colluding Eavesdroppers",
arXiv:2310.13931 (v1), https://arxiv.org/abs/2310.13931v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2310_13931.TrajectorySubproblem
import Mathlib.Topology.Algebra.Order.Field

/-!
# Convergence, Complexity, and Benchmark Domination of Algorithm 1

This module formalizes the alternating block coordinate descent (BCD) and successive convex
approximation (SCA) iteration (Algorithm 1), its monotonic improvement, boundedness, sequence
convergence, finite-step `ε`-stopping termination, per-iteration dimension counts, and benchmark
domination hierarchy (FPFT, FPOT, OPFT, and Joint Optimization) from Sections IV-C and V
(`arXiv:2310.13931v1`).

## Main declarations

- `AerialCRN.IsPowerUpdateStep`, `AerialCRN.IsTrajectoryUpdateStep`, and
  `AerialCRN.IsAlgorithm1Step`: one BCD+SCA alternating power and trajectory update of Algorithm 1.
- `AerialCRN.powerUpdateStep_mono`, `AerialCRN.trajectoryUpdateStep_mono`, and
  `AerialCRN.algorithm1Step_mono`: slot-eliminated and `[x]^+` monotone improvement inequalities
  `\label{63}` across Step 1, Step 2, and full Algorithm 1 iterations.
- `AerialCRN.algorithm1_monotone`, `AerialCRN.algorithm1_bddAbove`,
  `AerialCRN.algorithm1_converges`, and `AerialCRN.algorithm1_terminates`: monotonic convergence
  of the objective sequence and finite-step termination of the `ε`-tolerance `while` loop.
- `AerialCRN.powerSubproblemDim` and `AerialCRN.trajSubproblemDim`: interior-point variable and
  constraint dimensions `φ = 2N + R + 1` and `ψ = NK + NM + NR + N + R + 5`.
- `AerialCRN.jointOptimalRate`, `AerialCRN.fpotOptimalRate`, `AerialCRN.opftOptimalRate`, and
  `AerialCRN.benchmark_domination`: ordering between FPFT, FPOT, OPFT, Algorithm 1 iterates, and
  joint `\mathcal{P}_1` optimality.
-/

@[expose] public section

open Filter Finset Metric Real Set
open scoped BigOperators Topology

namespace AerialCRN

/-- Step 1 of Algorithm 1: given current iterate `(PPrev, qPrev)`, let `PZero = zeroNegSlots cfg
PPrev qPrev`; `PMid` solves `\mathcal{P}_{1.2}` with objective at least that of `PZero`, and
`PNext = zeroNegSlots cfg PMid qPrev`. -/
def IsPowerUpdateStep {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (PPrev : PowerAllocation N) (qPrev : Trajectory N) (PNext : PowerAllocation N) : Prop :=
  ∃ PMid : PowerAllocation N,
    let PZero := zeroNegSlots cfg PPrev qPrev
    IsP12Feasible cfg qPrev PZero PMid ∧
    (∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PZero n ≤
      ∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PMid n) ∧
    PNext = zeroNegSlots cfg PMid qPrev

/-- Step 2 of Algorithm 1: given `PNext` and `qPrev`, `(qNext, ζTilde, ξTilde, dTilde)` solves
repaired `\mathcal{P}_{2.2}` with objective at least that of `qPrev` at its exact slacks. -/
def IsTrajectoryUpdateStep {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (PNext : PowerAllocation N) (qPrev qNext : Trajectory N) : Prop :=
  ∃ (ζTilde : Fin N → Fin K → ℝ) (ξTilde : Fin N → Fin M → ℝ) (dTilde : Fin N → Fin R → ℝ),
    IsP22Feasible cfg PNext qPrev qNext ζTilde ξTilde dTilde ∧
    (∑ n : Fin N, trajSubTaylorRate cfg PNext qPrev
      (fun n' k ↦ trajCogSlackPoint cfg qPrev n' k)
      (fun n' m ↦ (uavEavesEstDist cfg qPrev n' m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2)
      n ≤ ∑ n : Fin N, trajSubTaylorRate cfg PNext qPrev ζTilde ξTilde n)

/-- One complete iteration `(PPrev, qPrev) ↦ (PNext, qNext)` of Algorithm 1 combining Step 1
(power update) and Step 2 (trajectory update). -/
def IsAlgorithm1Step {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (PPrev : PowerAllocation N) (qPrev : Trajectory N)
    (PNext : PowerAllocation N) (qNext : Trajectory N) : Prop :=
  IsPowerUpdateStep cfg PPrev qPrev PNext ∧ IsTrajectoryUpdateStep cfg PNext qPrev qNext

/-- Interior-point variable/constraint dimension `φ = 2N + R + 1` for `\mathcal{P}_{1.2}`. -/
def powerSubproblemDim (N R : ℕ) : ℕ :=
  2 * N + R + 1

/-- Interior-point variable/constraint dimension `ψ = NK + NM + NR + N + R + 5` for
`\mathcal{P}_{2.2}`. -/
def trajSubproblemDim (K M N R : ℕ) : ℕ :=
  N * K + N * M + N * R + N + R + 5

/-- Uniform upper bound `log_2(1 + K * P_S^{max} * β₀ / (σ² * H²))` on average secrecy rate. -/
noncomputable def secrecyRateUpper (K : ℕ) {M R : ℕ} (cfg : NetworkConfig K M R) : ℝ :=
  Real.logb 2
    (1 + (K : ℝ) * cfg.maxUavPower * cfg.refGain / (cfg.noisePower * cfg.altitude ^ 2))

/-- Optimal objective value of joint problem `\mathcal{P}_1`. -/
noncomputable def jointOptimalRate {K M R : ℕ} (N : ℕ) (cfg : NetworkConfig K M R) : ℝ :=
  sSup ((fun p : PowerAllocation N × Trajectory N ↦ avgSecrecyRate cfg p.1 p.2) ''
    {p | IsP1Feasible cfg p.1 p.2})

/-- Optimal objective value of the fixed-power, optimized-trajectory benchmark (FPOT). -/
noncomputable def fpotOptimalRate {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P₀ : PowerAllocation N) : ℝ :=
  sSup ((fun q : Trajectory N ↦ avgSecrecyRate cfg P₀ q) '' {q | IsP1Feasible cfg P₀ q})

/-- Optimal objective value of the optimized-power, fixed-trajectory benchmark (OPFT). -/
noncomputable def opftOptimalRate {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (q₀ : Trajectory N) : ℝ :=
  sSup ((fun P : PowerAllocation N ↦ avgSecrecyRate cfg P q₀) '' {P | IsP1Feasible cfg P q₀})

theorem isPowerUpdateStep_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (PPrev : PowerAllocation N) (qPrev : Trajectory N) (PNext : PowerAllocation N) :
    IsPowerUpdateStep cfg PPrev qPrev PNext ↔
      ∃ PMid : PowerAllocation N,
        let PZero := zeroNegSlots cfg PPrev qPrev
        IsP12Feasible cfg qPrev PZero PMid ∧
        (∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PZero n ≤
          ∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PMid n) ∧
        PNext = zeroNegSlots cfg PMid qPrev :=
  Iff.rfl

theorem isTrajectoryUpdateStep_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (PNext : PowerAllocation N) (qPrev qNext : Trajectory N) :
    IsTrajectoryUpdateStep cfg PNext qPrev qNext ↔
      ∃ (ζTilde : Fin N → Fin K → ℝ) (ξTilde : Fin N → Fin M → ℝ)
        (dTilde : Fin N → Fin R → ℝ),
        IsP22Feasible cfg PNext qPrev qNext ζTilde ξTilde dTilde ∧
        (∑ n : Fin N, trajSubTaylorRate cfg PNext qPrev
          (fun n' k ↦ trajCogSlackPoint cfg qPrev n' k)
          (fun n' m ↦
            (uavEavesEstDist cfg qPrev n' m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2)
          n ≤ ∑ n : Fin N, trajSubTaylorRate cfg PNext qPrev ζTilde ξTilde n) :=
  Iff.rfl

theorem isAlgorithm1Step_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (PPrev : PowerAllocation N) (qPrev : Trajectory N)
    (PNext : PowerAllocation N) (qNext : Trajectory N) :
    IsAlgorithm1Step cfg PPrev qPrev PNext qNext ↔
      IsPowerUpdateStep cfg PPrev qPrev PNext ∧ IsTrajectoryUpdateStep cfg PNext qPrev qNext :=
  Iff.rfl

theorem powerSubproblemDim_def (N R : ℕ) :
    powerSubproblemDim N R = 2 * N + R + 1 := rfl

theorem trajSubproblemDim_def (K M N R : ℕ) :
    trajSubproblemDim K M N R = N * K + N * M + N * R + N + R + 5 := rfl

theorem secrecyRateUpper_def (K : ℕ) {M R : ℕ} (cfg : NetworkConfig K M R) :
    secrecyRateUpper K cfg =
      Real.logb 2
        (1 + (K : ℝ) * cfg.maxUavPower * cfg.refGain / (cfg.noisePower * cfg.altitude ^ 2)) := rfl

theorem jointOptimalRate_def {K M R : ℕ} (N : ℕ) (cfg : NetworkConfig K M R) :
    jointOptimalRate N cfg =
      sSup ((fun p : PowerAllocation N × Trajectory N ↦ avgSecrecyRate cfg p.1 p.2) ''
        {p | IsP1Feasible cfg p.1 p.2}) := rfl

theorem fpotOptimalRate_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P₀ : PowerAllocation N) :
    fpotOptimalRate cfg P₀ =
      sSup ((fun q : Trajectory N ↦ avgSecrecyRate cfg P₀ q) '' {q | IsP1Feasible cfg P₀ q}) :=
  rfl

theorem opftOptimalRate_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (q₀ : Trajectory N) :
    opftOptimalRate cfg q₀ =
      sSup ((fun P : PowerAllocation N ↦ avgSecrecyRate cfg P q₀) '' {P | IsP1Feasible cfg P q₀}) :=
  rfl

/-- Positivity of the per-iteration complexity dimensions `φ` and `ψ`. -/
theorem subproblemDim_pos (K M N R : ℕ) :
    0 < powerSubproblemDim N R ∧ 0 < trajSubproblemDim K M N R := by
  rw [powerSubproblemDim_def, trajSubproblemDim_def]
  omega

/-- Step 1 power update yields nonnegative unclipped secrecy rate `trajSubSecrecyRate` in every
slot because negative-rate slots are zeroed. -/
theorem powerUpdateStep_slot_nonneg {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {PPrev : PowerAllocation N} {qPrev : Trajectory N}
    {PNext : PowerAllocation N} (hstep : IsPowerUpdateStep cfg PPrev qPrev PNext) :
    ∀ n : Fin N, 0 ≤ trajSubSecrecyRate cfg PNext qPrev n := by
  rcases hstep with ⟨PMid, _, _, rfl⟩
  intro n
  rw [trajSubSecrecyRate_eq hcfg, ← powerSubSecrecyRate_eq,
    powerSubSecrecyRate_zeroNegSlots_eq_secrecyRate]
  exact secrecyRate_nonneg cfg PMid qPrev n

/-- Monotone improvement and feasibility preservation across Step 1 (power update `\label{63}`). -/
theorem powerUpdateStep_mono {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {PPrev : PowerAllocation N} {qPrev : Trajectory N}
    {PNext : PowerAllocation N}
    (hfeas : IsP1Feasible cfg PPrev qPrev)
    (hstep : IsPowerUpdateStep cfg PPrev qPrev PNext) :
    avgSecrecyRate cfg PPrev qPrev ≤ avgSecrecyRate cfg PNext qPrev ∧
      IsP1Feasible cfg PNext qPrev ∧
      IsP21Feasible cfg PNext qPrev := by
  rcases hstep with ⟨PMid, h12, hobj, rfl⟩
  obtain ⟨_, hp1Zero, hrateZero⟩ := isP11Feasible_zeroNegSlots hcfg hfeas
  set PZero := zeroNegSlots cfg PPrev qPrev
  have hPZero_nonneg : ∀ n : Fin N, 0 ≤ PZero.power n := fun n ↦ (hp1Zero.2.1 n).1
  have hPMid_nonneg : ∀ n : Fin N, 0 ≤ PMid.power n := fun n ↦ (h12.2.1 n).1
  have hsum_zero_nonneg : 0 ≤ ∑ n : Fin N, powerSubSecrecyRate cfg PZero qPrev n := by
    refine sum_nonneg fun n _ ↦ ?_
    rw [powerSubSecrecyRate_zeroNegSlots_eq_secrecyRate]
    exact secrecyRate_nonneg cfg PPrev qPrev n
  have hself_eq : ∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PZero n =
      ∑ n : Fin N, powerSubSecrecyRate cfg PZero qPrev n :=
    sum_congr rfl fun n _ ↦ powerSubTaylorRate_self cfg qPrev PZero n
  have hmid_le : ∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PMid n ≤
      ∑ n : Fin N, powerSubSecrecyRate cfg PMid qPrev n :=
    sum_le_sum fun n _ ↦ powerSubTaylorRate_le hcfg qPrev PZero PMid n
      (hPMid_nonneg n) (hPZero_nonneg n)
  have h11Mid : IsP11Feasible cfg qPrev PMid := by
    by_cases hpos : 0 < ∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PMid n
    · exact isP11Feasible_of_isP12Feasible_of_pos_obj hcfg hPZero_nonneg h12 hpos
    · have hle0 : ∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PMid n ≤ 0 := le_of_not_gt hpos
      have hzero_eq : ∑ n : Fin N, powerSubSecrecyRate cfg PZero qPrev n = 0 := by linarith
      have hsee0 : cfg.seeThreshold = 0 := by
        have h1 := hp1Zero.1
        rw [secrecyEnergyEfficiency_def] at h1
        have hsec0 : ∑ n : Fin N, secrecyRate cfg PZero qPrev n = 0 := by
          calc
            ∑ n : Fin N, secrecyRate cfg PZero qPrev n
              = ∑ n : Fin N, secrecyRate cfg PPrev qPrev n :=
                  sum_congr rfl fun n _ ↦ secrecyRate_zeroNegSlots_eq cfg PPrev qPrev n
            _ = ∑ n : Fin N, powerSubSecrecyRate cfg PZero qPrev n := by
                  refine sum_congr rfl fun n _ ↦ ?_
                  exact (powerSubSecrecyRate_zeroNegSlots_eq_secrecyRate cfg PPrev qPrev n).symm
            _ = 0 := hzero_eq
        rw [hsec0, zero_div] at h1
        exact le_antisymm h1 hcfg.seeThreshold_nonneg
      exact isP11Feasible_of_isP12Feasible_of_pos_power hcfg hPZero_nonneg h12 (Or.inr hsee0)
  obtain ⟨hp1Mid, _⟩ := (p1_plus_removal_equiv hcfg hfeas.2.2.2).1 PMid h11Mid
  obtain ⟨h11Next, hp1Next, hrateNext⟩ := isP11Feasible_zeroNegSlots hcfg hp1Mid
  have havg_next :
      avgSecrecyRate cfg (zeroNegSlots cfg PMid qPrev) qPrev = avgSecrecyRate cfg PMid qPrev := by
    rw [avgSecrecyRate_def, avgSecrecyRate_def]
    congr 1
    exact sum_congr rfl fun n _ ↦ secrecyRate_zeroNegSlots_eq cfg PMid qPrev n
  have havg_le :
      avgSecrecyRate cfg PPrev qPrev ≤ avgSecrecyRate cfg (zeroNegSlots cfg PMid qPrev) qPrev := by
    rw [← hrateZero, havg_next, ← hrateNext]
    have hsum_le : ∑ n : Fin N, powerSubSecrecyRate cfg PZero qPrev n ≤
        ∑ n : Fin N, powerSubSecrecyRate cfg (zeroNegSlots cfg PMid qPrev) qPrev n := by
      calc
        ∑ n : Fin N, powerSubSecrecyRate cfg PZero qPrev n
          = ∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PZero n := hself_eq.symm
        _ ≤ ∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PMid n := hobj
        _ ≤ ∑ n : Fin N, powerSubSecrecyRate cfg PMid qPrev n := hmid_le
        _ ≤ ∑ n : Fin N, secrecyRate cfg PMid qPrev n := by
            refine sum_le_sum fun n _ ↦ ?_
            rw [secrecyRate_def, ← powerSubSecrecyRate_eq cfg PMid qPrev n]
            exact le_max_right _ _
        _ = ∑ n : Fin N, powerSubSecrecyRate cfg (zeroNegSlots cfg PMid qPrev) qPrev n := by
            refine sum_congr rfl fun n _ ↦ ?_
            exact (powerSubSecrecyRate_zeroNegSlots_eq_secrecyRate cfg PMid qPrev n).symm
    exact div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg N)
  have h21Next : IsP21Feasible cfg (zeroNegSlots cfg PMid qPrev) qPrev := by
    rcases h11Next with ⟨hsee11, _, hit11⟩
    have htraj_eq : (∑ n : Fin N, trajSubSecrecyRate cfg (zeroNegSlots cfg PMid qPrev) qPrev n) =
        ∑ n : Fin N, powerSubSecrecyRate cfg (zeroNegSlots cfg PMid qPrev) qPrev n := by
      refine sum_congr rfl fun n _ ↦ ?_
      rw [trajSubSecrecyRate_eq hcfg, powerSubSecrecyRate_eq]
    refine ⟨?_, hit11, hfeas.2.2.2⟩
    rw [htraj_eq]
    exact hsee11
  exact ⟨havg_le, hp1Next, h21Next⟩

/-- Two-step Taylor sandwich inequality `\label{63}` (first display) for Step 1 of Algorithm 1. -/
theorem powerUpdateStep_sandwich {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {PPrev : PowerAllocation N} {qPrev : Trajectory N}
    {PNext : PowerAllocation N}
    (hfeas : IsP1Feasible cfg PPrev qPrev)
    (hstep : IsPowerUpdateStep cfg PPrev qPrev PNext) :
    ∃ PMid : PowerAllocation N,
      let PZero := zeroNegSlots cfg PPrev qPrev
      IsP12Feasible cfg qPrev PZero PMid ∧
      avgSecrecyRate cfg PPrev qPrev ≤
        (∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PMid n) / (N : ℝ) ∧
      (∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PMid n) / (N : ℝ) ≤
        avgSecrecyRate cfg PNext qPrev := by
  rcases hstep with ⟨PMid, h12, hobj, rfl⟩
  obtain ⟨_, hp1Zero, hrateZero⟩ := isP11Feasible_zeroNegSlots hcfg hfeas
  set PZero := zeroNegSlots cfg PPrev qPrev
  have hPZero_nonneg : ∀ n : Fin N, 0 ≤ PZero.power n := fun n ↦ (hp1Zero.2.1 n).1
  have hPMid_nonneg : ∀ n : Fin N, 0 ≤ PMid.power n := fun n ↦ (h12.2.1 n).1
  have hself_eq : ∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PZero n =
      ∑ n : Fin N, powerSubSecrecyRate cfg PZero qPrev n :=
    sum_congr rfl fun n _ ↦ powerSubTaylorRate_self cfg qPrev PZero n
  have h1 : avgSecrecyRate cfg PPrev qPrev ≤
      (∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PMid n) / (N : ℝ) := by
    rw [← hrateZero, ← hself_eq]
    exact div_le_div_of_nonneg_right hobj (Nat.cast_nonneg N)
  have h2 : (∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PMid n) / (N : ℝ) ≤
      avgSecrecyRate cfg (zeroNegSlots cfg PMid qPrev) qPrev := by
    rw [avgSecrecyRate_def]
    have hsum : ∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PMid n ≤
        ∑ n : Fin N, secrecyRate cfg (zeroNegSlots cfg PMid qPrev) qPrev n := by
      calc
        ∑ n : Fin N, powerSubTaylorRate cfg qPrev PZero PMid n
          ≤ ∑ n : Fin N, powerSubSecrecyRate cfg PMid qPrev n :=
              sum_le_sum fun n _ ↦ powerSubTaylorRate_le hcfg qPrev PZero PMid n
                (hPMid_nonneg n) (hPZero_nonneg n)
        _ ≤ ∑ n : Fin N, secrecyRate cfg PMid qPrev n := by
              refine sum_le_sum fun n _ ↦ ?_
              rw [secrecyRate_def, ← powerSubSecrecyRate_eq cfg PMid qPrev n]
              exact le_max_right _ _
        _ = ∑ n : Fin N, secrecyRate cfg (zeroNegSlots cfg PMid qPrev) qPrev n := by
              refine sum_congr rfl fun n _ ↦ ?_
              exact (secrecyRate_zeroNegSlots_eq cfg PMid qPrev n).symm
    exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg N)
  exact ⟨PMid, h12, h1, h2⟩

/-- Monotone improvement and feasibility preservation across Step 2
(trajectory update `\label{63}`). -/
theorem trajectoryUpdateStep_mono {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {PNext : PowerAllocation N} {qPrev qNext : Trajectory N}
    (hpow : ∀ n : Fin N, 0 ≤ PNext.power n ∧ PNext.power n ≤ cfg.maxUavPower)
    (hnonneg : ∀ n : Fin N, 0 ≤ trajSubSecrecyRate cfg PNext qPrev n)
    (hfeas21 : IsP21Feasible cfg PNext qPrev)
    (hstep : IsTrajectoryUpdateStep cfg PNext qPrev qNext) :
    avgSecrecyRate cfg PNext qPrev ≤ avgSecrecyRate cfg PNext qNext ∧
      IsP1Feasible cfg PNext qNext := by
  rcases hstep with ⟨ζTilde, ξTilde, dTilde, h22, hobj⟩
  have hP_nonneg : ∀ n : Fin N, 0 ≤ PNext.power n := fun n ↦ (hpow n).1
  have hself_eq : (∑ n : Fin N, trajSubTaylorRate cfg PNext qPrev
      (fun n' k ↦ trajCogSlackPoint cfg qPrev n' k)
      (fun n' m ↦ (uavEavesEstDist cfg qPrev n' m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2)
      n) = ∑ n : Fin N, trajSubSecrecyRate cfg PNext qPrev n :=
    sum_congr rfl fun n _ ↦ trajSubTaylorRate_self cfg PNext qPrev n
  have hnext_le : ∑ n : Fin N, trajSubTaylorRate cfg PNext qPrev ζTilde ξTilde n ≤
      ∑ n : Fin N, trajSubSecrecyRate cfg PNext qNext n :=
    sum_le_sum fun n _ ↦ trajSubTaylorRate_le hcfg PNext qPrev qNext ζTilde ξTilde n
      (hP_nonneg n) (h22.2.2.1 n) (fun m ↦ (h22.2.2.2.1 n m).1)
      (fun m ↦ (h22.2.2.2.1 n m).2)
  have h21Next : IsP21Feasible cfg PNext qNext := by
    by_cases hpos : 0 < ∑ n : Fin N, PNext.power n
    · exact isP21Feasible_of_isP22Feasible hcfg hP_nonneg h22 (Or.inl hpos)
    · have hsum0 : ∑ n : Fin N, PNext.power n = 0 :=
        le_antisymm (le_of_not_gt hpos) (sum_nonneg fun n _ ↦ hP_nonneg n)
      have hzero : ∀ n : Fin N, PNext.power n = 0 := fun n ↦
        (sum_eq_zero_iff_of_nonneg fun k _ ↦ hP_nonneg k).mp hsum0 n (mem_univ n)
      have hprev0 : ∑ n : Fin N, trajSubSecrecyRate cfg PNext qPrev n = 0 := by
        refine sum_eq_zero fun n _ ↦ ?_
        rw [trajSubSecrecyRate_eq hcfg, legitRateLower_def, eavesRate_def]
        simp [eavesSinr_def, hzero n]
      have hsee0 : cfg.seeThreshold = 0 := by
        have h1 := hfeas21.1
        rw [hprev0, zero_div] at h1
        exact le_antisymm h1 hcfg.seeThreshold_nonneg
      exact isP21Feasible_of_isP22Feasible hcfg hP_nonneg h22 (Or.inr hsee0)
  have hprev_sec : ∑ n : Fin N, secrecyRate cfg PNext qPrev n =
      ∑ n : Fin N, trajSubSecrecyRate cfg PNext qPrev n := by
    refine sum_congr rfl fun n _ ↦ ?_
    rw [secrecyRate_def, ← trajSubSecrecyRate_eq hcfg, max_eq_right (hnonneg n)]
  have hnext_sec : ∑ n : Fin N, trajSubSecrecyRate cfg PNext qNext n ≤
      ∑ n : Fin N, secrecyRate cfg PNext qNext n := by
    refine sum_le_sum fun n _ ↦ ?_
    rw [secrecyRate_def, ← trajSubSecrecyRate_eq hcfg]
    exact le_max_right _ _
  have havg_le : avgSecrecyRate cfg PNext qPrev ≤ avgSecrecyRate cfg PNext qNext := by
    rw [avgSecrecyRate_def, avgSecrecyRate_def, hprev_sec]
    have hsum_le : ∑ n : Fin N, trajSubSecrecyRate cfg PNext qPrev n ≤
        ∑ n : Fin N, secrecyRate cfg PNext qNext n := by linarith
    exact div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg N)
  have hp1Next : IsP1Feasible cfg PNext qNext := by
    rcases h21Next with ⟨hsee21, hit21, htraj21⟩
    have hsee1 : cfg.seeThreshold ≤ secrecyEnergyEfficiency cfg PNext qNext := by
      rw [secrecyEnergyEfficiency_def]
      exact hsee21.trans (div_le_div_of_nonneg_right hnext_sec (sum_nonneg fun n _ ↦ hP_nonneg n))
    exact ⟨hsee1, hpow, hit21, htraj21⟩
  exact ⟨havg_le, hp1Next⟩

/-- Two-step Taylor sandwich inequality `\label{63}` (second display) for Step 2 of Algorithm 1. -/
theorem trajectoryUpdateStep_sandwich {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {PNext : PowerAllocation N} {qPrev qNext : Trajectory N}
    (hpow : ∀ n : Fin N, 0 ≤ PNext.power n ∧ PNext.power n ≤ cfg.maxUavPower)
    (hnonneg : ∀ n : Fin N, 0 ≤ trajSubSecrecyRate cfg PNext qPrev n)
    (hstep : IsTrajectoryUpdateStep cfg PNext qPrev qNext) :
    ∃ (ζTilde : Fin N → Fin K → ℝ) (ξTilde : Fin N → Fin M → ℝ)
      (dTilde : Fin N → Fin R → ℝ),
      IsP22Feasible cfg PNext qPrev qNext ζTilde ξTilde dTilde ∧
      avgSecrecyRate cfg PNext qPrev ≤
        (∑ n : Fin N, trajSubTaylorRate cfg PNext qPrev ζTilde ξTilde n) / (N : ℝ) ∧
      (∑ n : Fin N, trajSubTaylorRate cfg PNext qPrev ζTilde ξTilde n) / (N : ℝ) ≤
        avgSecrecyRate cfg PNext qNext := by
  rcases hstep with ⟨ζTilde, ξTilde, dTilde, h22, hobj⟩
  have hP_nonneg : ∀ n : Fin N, 0 ≤ PNext.power n := fun n ↦ (hpow n).1
  have hself_eq : (∑ n : Fin N, trajSubTaylorRate cfg PNext qPrev
      (fun n' k ↦ trajCogSlackPoint cfg qPrev n' k)
      (fun n' m ↦ (uavEavesEstDist cfg qPrev n' m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2)
      n) = ∑ n : Fin N, trajSubSecrecyRate cfg PNext qPrev n :=
    sum_congr rfl fun n _ ↦ trajSubTaylorRate_self cfg PNext qPrev n
  have hprev_sec : ∑ n : Fin N, secrecyRate cfg PNext qPrev n =
      ∑ n : Fin N, trajSubSecrecyRate cfg PNext qPrev n := by
    refine sum_congr rfl fun n _ ↦ ?_
    rw [secrecyRate_def, ← trajSubSecrecyRate_eq hcfg, max_eq_right (hnonneg n)]
  have h1 : avgSecrecyRate cfg PNext qPrev ≤
      (∑ n : Fin N, trajSubTaylorRate cfg PNext qPrev ζTilde ξTilde n) / (N : ℝ) := by
    rw [avgSecrecyRate_def, hprev_sec, ← hself_eq]
    exact div_le_div_of_nonneg_right hobj (Nat.cast_nonneg N)
  have h2 : (∑ n : Fin N, trajSubTaylorRate cfg PNext qPrev ζTilde ξTilde n) / (N : ℝ) ≤
      avgSecrecyRate cfg PNext qNext := by
    rw [avgSecrecyRate_def]
    have hsum : ∑ n : Fin N, trajSubTaylorRate cfg PNext qPrev ζTilde ξTilde n ≤
        ∑ n : Fin N, secrecyRate cfg PNext qNext n := by
      calc
        ∑ n : Fin N, trajSubTaylorRate cfg PNext qPrev ζTilde ξTilde n
          ≤ ∑ n : Fin N, trajSubSecrecyRate cfg PNext qNext n :=
              sum_le_sum fun n _ ↦ trajSubTaylorRate_le hcfg PNext qPrev qNext ζTilde ξTilde n
                (hP_nonneg n) (h22.2.2.1 n) (fun m ↦ (h22.2.2.2.1 n m).1)
                (fun m ↦ (h22.2.2.2.1 n m).2)
        _ ≤ ∑ n : Fin N, secrecyRate cfg PNext qNext n := by
              refine sum_le_sum fun n _ ↦ ?_
              rw [secrecyRate_def, ← trajSubSecrecyRate_eq hcfg]
              exact le_max_right _ _
    exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg N)
  exact ⟨ζTilde, ξTilde, dTilde, h22, h1, h2⟩

/-- Monotone improvement and `\mathcal{P}_1`-feasibility preservation across one full iteration of
Algorithm 1. -/
theorem algorithm1Step_mono {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {PPrev : PowerAllocation N} {qPrev : Trajectory N}
    {PNext : PowerAllocation N} {qNext : Trajectory N}
    (hfeas : IsP1Feasible cfg PPrev qPrev)
    (hstep : IsAlgorithm1Step cfg PPrev qPrev PNext qNext) :
    avgSecrecyRate cfg PPrev qPrev ≤ avgSecrecyRate cfg PNext qNext ∧
      IsP1Feasible cfg PNext qNext := by
  obtain ⟨havg1, hp1Mid, h21Mid⟩ := powerUpdateStep_mono hcfg hfeas hstep.1
  have hnonneg := powerUpdateStep_slot_nonneg hcfg hstep.1
  obtain ⟨havg2, hp1Next⟩ :=
    trajectoryUpdateStep_mono hcfg hp1Mid.2.1 hnonneg h21Mid hstep.2
  exact ⟨havg1.trans havg2, hp1Next⟩

/-- Every iterate generated by Algorithm 1 from a `\mathcal{P}_1`-feasible initial pair remains
`\mathcal{P}_1`-feasible. -/
theorem algorithm1_feasible {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg)
    (PSeq : ℕ → PowerAllocation N) (qSeq : ℕ → Trajectory N)
    (hinit : IsP1Feasible cfg (PSeq 0) (qSeq 0))
    (hiter : ∀ l : ℕ, IsAlgorithm1Step cfg (PSeq l) (qSeq l) (PSeq (l + 1)) (qSeq (l + 1))) :
    ∀ l : ℕ, IsP1Feasible cfg (PSeq l) (qSeq l) := by
  intro l
  induction l with
  | zero => exact hinit
  | succ k ih => exact (algorithm1Step_mono hcfg ih (hiter k)).2

/-- Monotonicity of the time-averaged secrecy rate sequence produced by Algorithm 1. -/
theorem algorithm1_monotone {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg)
    (PSeq : ℕ → PowerAllocation N) (qSeq : ℕ → Trajectory N)
    (hinit : IsP1Feasible cfg (PSeq 0) (qSeq 0))
    (hiter : ∀ l : ℕ, IsAlgorithm1Step cfg (PSeq l) (qSeq l) (PSeq (l + 1)) (qSeq (l + 1))) :
    Monotone (fun l : ℕ ↦ avgSecrecyRate cfg (PSeq l) (qSeq l)) := by
  refine monotone_nat_of_le_succ fun l ↦ ?_
  have hfeas := algorithm1_feasible hcfg PSeq qSeq hinit hiter l
  exact (algorithm1Step_mono hcfg hfeas (hiter l)).1

/-- Uniform upper bound `avgSecrecyRate cfg P q ≤ secrecyRateUpper K cfg` for all `N : ℕ` when
`0 ≤ P_S(n) ≤ P_S^{max}`. -/
theorem avgSecrecyRate_le_upper {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P : PowerAllocation N) (q : Trajectory N)
    (hP : ∀ n : Fin N, 0 ≤ P.power n ∧ P.power n ≤ cfg.maxUavPower) :
    avgSecrecyRate cfg P q ≤ secrecyRateUpper K cfg := by
  rw [secrecyRateUpper_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [avgSecrecyRate_def, CharP.cast_eq_zero, div_zero]
    refine Real.logb_nonneg (by norm_num) ?_
    have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    have hPmax : 0 < cfg.maxUavPower := hcfg.maxUavPower_pos
    have hβ : 0 < cfg.refGain := hcfg.refGain_pos
    have hσ : 0 < cfg.noisePower := hcfg.noisePower_pos
    have hH : 0 < cfg.altitude := hcfg.altitude_pos
    have hnonneg :
        0 ≤ (K : ℝ) * cfg.maxUavPower * cfg.refGain / (cfg.noisePower * cfg.altitude ^ 2) := by
      positivity
    linarith
  · exact avgSecrecyRate_le_max hcfg hN P q hP

/-- Boundedness from above of the Algorithm 1 objective sequence. -/
theorem algorithm1_bddAbove {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg)
    (PSeq : ℕ → PowerAllocation N) (qSeq : ℕ → Trajectory N)
    (hinit : IsP1Feasible cfg (PSeq 0) (qSeq 0))
    (hiter : ∀ l : ℕ, IsAlgorithm1Step cfg (PSeq l) (qSeq l) (PSeq (l + 1)) (qSeq (l + 1))) :
    BddAbove (Set.range (fun l : ℕ ↦ avgSecrecyRate cfg (PSeq l) (qSeq l))) := by
  refine ⟨secrecyRateUpper K cfg, ?_⟩
  rintro _ ⟨l, rfl⟩
  exact avgSecrecyRate_le_upper hcfg (PSeq l) (qSeq l)
    (algorithm1_feasible hcfg PSeq qSeq hinit hiter l).2.1

/-- Convergence of Algorithm 1: the monotone bounded sequence
`l ↦ avgSecrecyRate cfg (PSeq l) (qSeq l)` converges to its supremum. -/
theorem algorithm1_converges {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg)
    (PSeq : ℕ → PowerAllocation N) (qSeq : ℕ → Trajectory N)
    (hinit : IsP1Feasible cfg (PSeq 0) (qSeq 0))
    (hiter : ∀ l : ℕ, IsAlgorithm1Step cfg (PSeq l) (qSeq l) (PSeq (l + 1)) (qSeq (l + 1))) :
    Tendsto (fun l : ℕ ↦ avgSecrecyRate cfg (PSeq l) (qSeq l)) atTop
      (𝓝 (sSup (Set.range (fun l : ℕ ↦ avgSecrecyRate cfg (PSeq l) (qSeq l))))) := by
  change Tendsto (fun l : ℕ ↦ avgSecrecyRate cfg (PSeq l) (qSeq l)) atTop
    (𝓝 (⨆ l : ℕ, avgSecrecyRate cfg (PSeq l) (qSeq l)))
  exact tendsto_atTop_ciSup
    (algorithm1_monotone hcfg PSeq qSeq hinit hiter)
    (algorithm1_bddAbove hcfg PSeq qSeq hinit hiter)

/-- Finite-step `ε`-stopping of Algorithm 1: for any tolerance `ε > 0`, there exists an iteration
index `l` where the increment `R_{sec}(P^{(l+1)}, Q^{(l+1)}) - R_{sec}(P^{(l)}, Q^{(l)}) < ε`,
exiting the `while` loop of Algorithm 1. -/
theorem algorithm1_terminates {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg)
    (PSeq : ℕ → PowerAllocation N) (qSeq : ℕ → Trajectory N)
    (hinit : IsP1Feasible cfg (PSeq 0) (qSeq 0))
    (hiter : ∀ l : ℕ, IsAlgorithm1Step cfg (PSeq l) (qSeq l) (PSeq (l + 1)) (qSeq (l + 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, avgSecrecyRate cfg (PSeq (l + 1)) (qSeq (l + 1)) -
      avgSecrecyRate cfg (PSeq l) (qSeq l) < ε := by
  have hconv := algorithm1_converges hcfg PSeq qSeq hinit hiter
  have hmono := algorithm1_monotone hcfg PSeq qSeq hinit hiter
  obtain ⟨l, hl⟩ := Metric.tendsto_atTop.mp hconv (ε / 2) (half_pos hε)
  refine ⟨l, ?_⟩
  have h1 := hl (l + 1) (Nat.le_succ l)
  have h2 := hl l le_rfl
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hinc : 0 ≤ avgSecrecyRate cfg (PSeq (l + 1)) (qSeq (l + 1)) -
      avgSecrecyRate cfg (PSeq l) (qSeq l) := sub_nonneg.mpr (hmono (Nat.le_succ l))
  linarith

/-- Iteration count bound for Algorithm 1: while each step improves the objective by at least `ε`,
`l * ε ≤ R_{sec}(P^{(l)}, Q^{(l)}) - R_{sec}(P^{(0)}, Q^{(0)}) ≤ secrecyRateUpper K cfg`. -/
theorem algorithm1_step_count_bound {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg)
    (PSeq : ℕ → PowerAllocation N) (qSeq : ℕ → Trajectory N)
    (hinit : IsP1Feasible cfg (PSeq 0) (qSeq 0))
    (hiter : ∀ l : ℕ, IsAlgorithm1Step cfg (PSeq l) (qSeq l) (PSeq (l + 1)) (qSeq (l + 1)))
    (ε : ℝ) (l : ℕ)
    (hstep_eps : ∀ j : ℕ, j < l →
      ε ≤ avgSecrecyRate cfg (PSeq (j + 1)) (qSeq (j + 1)) -
        avgSecrecyRate cfg (PSeq j) (qSeq j)) :
    (l : ℝ) * ε ≤ avgSecrecyRate cfg (PSeq l) (qSeq l) - avgSecrecyRate cfg (PSeq 0) (qSeq 0) ∧
      (l : ℝ) * ε ≤ secrecyRateUpper K cfg := by
  have htel : (l : ℝ) * ε ≤
      avgSecrecyRate cfg (PSeq l) (qSeq l) - avgSecrecyRate cfg (PSeq 0) (qSeq 0) := by
    induction l with
    | zero => simp
    | succ k ih =>
        have ih' := ih fun j hj ↦ hstep_eps j (Nat.lt_succ_of_lt hj)
        have hk := hstep_eps k (Nat.lt_succ_self k)
        push_cast
        linarith
  have hup := avgSecrecyRate_le_upper hcfg (PSeq l) (qSeq l)
    (algorithm1_feasible hcfg PSeq qSeq hinit hiter l).2.1
  have h0 : 0 ≤ avgSecrecyRate cfg (PSeq 0) (qSeq 0) := by
    rw [avgSecrecyRate_def]
    exact div_nonneg (sum_nonneg fun n _ ↦ secrecyRate_nonneg cfg (PSeq 0) (qSeq 0) n)
      (Nat.cast_nonneg N)
  exact ⟨htel, by linarith⟩

/-- Boundedness from above of the feasible objective image for `\mathcal{P}_1`. -/
theorem jointOptimalRate_bddAbove {K M R : ℕ} (N : ℕ) {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) :
    BddAbove ((fun p : PowerAllocation N × Trajectory N ↦ avgSecrecyRate cfg p.1 p.2) ''
      {p | IsP1Feasible cfg p.1 p.2}) := by
  refine ⟨secrecyRateUpper K cfg, ?_⟩
  rintro _ ⟨⟨P, q⟩, hfeas, rfl⟩
  exact avgSecrecyRate_le_upper hcfg P q hfeas.2.1

/-- Boundedness from above of the feasible objective image for FPOT. -/
theorem fpotOptimalRate_bddAbove {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P₀ : PowerAllocation N) :
    BddAbove ((fun q : Trajectory N ↦ avgSecrecyRate cfg P₀ q) '' {q | IsP1Feasible cfg P₀ q}) := by
  refine ⟨secrecyRateUpper K cfg, ?_⟩
  rintro _ ⟨q, hfeas, rfl⟩
  exact avgSecrecyRate_le_upper hcfg P₀ q hfeas.2.1

/-- Boundedness from above of the feasible objective image for OPFT. -/
theorem opftOptimalRate_bddAbove {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (q₀ : Trajectory N) :
    BddAbove ((fun P : PowerAllocation N ↦ avgSecrecyRate cfg P q₀) ''
      {P | IsP1Feasible cfg P q₀}) := by
  refine ⟨secrecyRateUpper K cfg, ?_⟩
  rintro _ ⟨P, hfeas, rfl⟩
  exact avgSecrecyRate_le_upper hcfg P q₀ hfeas.2.1

/-- Any `\mathcal{P}_1`-feasible pair `(P, q)` achieves at most `jointOptimalRate N cfg`. -/
theorem avgSecrecyRate_le_jointOptimalRate {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {P : PowerAllocation N} {q : Trajectory N}
    (hfeas : IsP1Feasible cfg P q) :
    avgSecrecyRate cfg P q ≤ jointOptimalRate N cfg := by
  rw [jointOptimalRate_def]
  exact le_csSup (jointOptimalRate_bddAbove N hcfg) ⟨(P, q), hfeas, rfl⟩

/-- FPFT objective is bounded above by FPOT optimal rate `fpotOptimalRate cfg P₀`. -/
theorem fpft_le_fpot {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {P₀ : PowerAllocation N} {q₀ : Trajectory N}
    (hfeas : IsP1Feasible cfg P₀ q₀) :
    avgSecrecyRate cfg P₀ q₀ ≤ fpotOptimalRate cfg P₀ := by
  rw [fpotOptimalRate_def]
  exact le_csSup (fpotOptimalRate_bddAbove hcfg P₀) ⟨q₀, hfeas, rfl⟩

/-- FPFT objective is bounded above by OPFT optimal rate `opftOptimalRate cfg q₀`. -/
theorem fpft_le_opft {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {P₀ : PowerAllocation N} {q₀ : Trajectory N}
    (hfeas : IsP1Feasible cfg P₀ q₀) :
    avgSecrecyRate cfg P₀ q₀ ≤ opftOptimalRate cfg q₀ := by
  rw [opftOptimalRate_def]
  exact le_csSup (opftOptimalRate_bddAbove hcfg q₀) ⟨P₀, hfeas, rfl⟩

/-- FPOT optimal rate is bounded above by joint optimal rate `jointOptimalRate N cfg`. -/
theorem fpot_le_joint {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {P₀ : PowerAllocation N} {q₀ : Trajectory N}
    (hfeas : IsP1Feasible cfg P₀ q₀) :
    fpotOptimalRate cfg P₀ ≤ jointOptimalRate N cfg := by
  rw [fpotOptimalRate_def, jointOptimalRate_def]
  refine csSup_le ⟨avgSecrecyRate cfg P₀ q₀, q₀, hfeas, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact le_csSup (jointOptimalRate_bddAbove N hcfg) ⟨(P₀, q), hq, rfl⟩

/-- OPFT optimal rate is bounded above by joint optimal rate `jointOptimalRate N cfg`. -/
theorem opft_le_joint {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {P₀ : PowerAllocation N} {q₀ : Trajectory N}
    (hfeas : IsP1Feasible cfg P₀ q₀) :
    opftOptimalRate cfg q₀ ≤ jointOptimalRate N cfg := by
  rw [opftOptimalRate_def, jointOptimalRate_def]
  refine csSup_le ⟨avgSecrecyRate cfg P₀ q₀, P₀, hfeas, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  exact le_csSup (jointOptimalRate_bddAbove N hcfg) ⟨(P, q₀), hP, rfl⟩

/-- Benchmark domination hierarchy (Section V): for any feasible initial pair `(P₀, q₀)`,
`FPFT ≤ FPOT ≤ Joint` and `FPFT ≤ OPFT ≤ Joint`, and every Algorithm 1 iterate satisfies
`FPFT ≤ Algorithm 1(l) ≤ Joint`. -/
theorem benchmark_domination {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg)
    (PSeq : ℕ → PowerAllocation N) (qSeq : ℕ → Trajectory N)
    (hinit : IsP1Feasible cfg (PSeq 0) (qSeq 0))
    (hiter : ∀ l : ℕ, IsAlgorithm1Step cfg (PSeq l) (qSeq l) (PSeq (l + 1)) (qSeq (l + 1))) :
    (avgSecrecyRate cfg (PSeq 0) (qSeq 0) ≤ fpotOptimalRate cfg (PSeq 0) ∧
      fpotOptimalRate cfg (PSeq 0) ≤ jointOptimalRate N cfg) ∧
    (avgSecrecyRate cfg (PSeq 0) (qSeq 0) ≤ opftOptimalRate cfg (qSeq 0) ∧
      opftOptimalRate cfg (qSeq 0) ≤ jointOptimalRate N cfg) ∧
    (∀ l : ℕ,
      avgSecrecyRate cfg (PSeq 0) (qSeq 0) ≤ avgSecrecyRate cfg (PSeq l) (qSeq l) ∧
      avgSecrecyRate cfg (PSeq l) (qSeq l) ≤ jointOptimalRate N cfg) := by
  refine ⟨⟨fpft_le_fpot hcfg hinit, fpot_le_joint hcfg hinit⟩,
    ⟨fpft_le_opft hcfg hinit, opft_le_joint hcfg hinit⟩, fun l ↦ ?_⟩
  have hmono := algorithm1_monotone hcfg PSeq qSeq hinit hiter (Nat.zero_le l)
  have hfeas := algorithm1_feasible hcfg PSeq qSeq hinit hiter l
  exact ⟨hmono, avgSecrecyRate_le_jointOptimalRate hcfg hfeas⟩

end AerialCRN
