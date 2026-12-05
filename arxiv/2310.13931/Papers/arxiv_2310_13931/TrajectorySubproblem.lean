module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hongjiang Lei, Jiacheng Jiang, Haosi Yang, Ki-Hong Park, Imran Shafique Ansari, Gaofeng Pan, and
Mohamed-Slim Alouini, "Trajectory and Power Design for Aerial CRNs with Colluding Eavesdroppers",
arXiv:2310.13931 (v1), https://arxiv.org/abs/2310.13931v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2310_13931.PowerSubproblem
import Papers.arxiv_2310_13931.ConvexityAndJensen

/-!
# UAV Trajectory Optimization Subproblem (P2.1 and P2.2)

This module formalizes the fixed-power UAV trajectory subproblem `\mathcal{P}_{2.1}`
(`\label{P20a}`–`\label{P20d}`) and its repaired successive convex approximation (SCA)
surrogate `\mathcal{P}_{2.2}` (Section IV-B of `arXiv:2310.13931v1`).

In the source manuscript, the quadratic Taylor lower bounds in Eqs. (24), (26), (27e), and (27f)
inadvertently evaluated the inner-product gradient at `q_S(n)` rather than `q_S^{(l)}(n)` (and
used `\mathbf{w}_{E_m}` rather than `\hat{\mathbf{w}}_{E_m}` without strict positivity guards
on the slack denominators). Here we formalize the repaired convex surrogate using the exact
expansion point `q_S^{(l)}(n)`, estimated positions `\hat{\mathbf{w}}_{E_m}`, and positive
denominator guards `0 < \tilde{\xi}_m(n)` and `0 < \tilde{d}_{SU_r}(n) + H^2`, proving global
rate lower-bounding, feasibility preservation into `\mathcal{P}_{2.1}`, iterate consistency, and
joint convexity of `\mathcal{P}_{2.2}`.

## Main declarations

- `AerialCRN.trajSubCogWeight`, `AerialCRN.trajSubEavesWeight`, and
  `AerialCRN.trajSubSecrecyRate`: fixed-power trajectory secrecy rate `R_{sec}^3(n)` and its
  equivalence `trajSubSecrecyRate_eq` with `R_S^L(n) - R_E(n)`.
- `AerialCRN.IsP21Feasible`: feasibility predicate for `\mathcal{P}_{2.1}`.
- `AerialCRN.trajCogSlackPoint`, `AerialCRN.trajSubTaylorRate`,
  `AerialCRN.eavesSlackSurrogate`, `AerialCRN.primSlackSurrogate`, and
  `AerialCRN.IsP22Feasible`: repaired SCA surrogate `R_{sec}^{3,L}(n)` and feasibility for
  `\mathcal{P}_{2.2}`.
- `AerialCRN.trajSubTaylorRate_le`, `AerialCRN.trajSubTaylorRate_self`,
  `AerialCRN.isP22Feasible_self`, and `AerialCRN.isP21Feasible_of_isP22Feasible`: Taylor lower
  bound, previous-iterate equality/feasibility, and feasibility transfer to `\mathcal{P}_{2.1}`.
- `AerialCRN.convex_p22FeasibleSet`: joint convexity of the repaired `\mathcal{P}_{2.2}`
  feasible set.
-/

@[expose] public section

open Finset Real Set
open scoped BigOperators

namespace AerialCRN

/-- Fixed-power legitimate weight coefficient `f_{1,k}` in slot `n`. -/
noncomputable def trajSubCogWeight {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (n : Fin N) (k : Fin K) : ℝ :=
  P.power n /
    (cfg.eavesPower * (∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp)) +
      cfg.noisePower / cfg.refGain)

/-- Fixed-power eavesdropper weight coefficient `f_2 = ρ₀ P_S(n)` in slot `n`. -/
noncomputable def trajSubEavesWeight {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (n : Fin N) : ℝ :=
  (cfg.refGain / cfg.noisePower) * P.power n

/-- Fixed-power trajectory secrecy rate `R_{sec}^3(n)` without `[x]^+`. -/
noncomputable def trajSubSecrecyRate {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) : ℝ :=
  Real.logb 2 (1 + ∑ k : Fin K,
    trajSubCogWeight cfg P n k /
      ((uavNodeDist q n (cfg.cogUserPos k)) ^ 2 + cfg.altitude ^ 2)) -
  Real.logb 2 (1 + ∑ m : Fin M,
    trajSubEavesWeight cfg P n /
      ((uavEavesEstDist cfg q n m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2))

/-- Feasibility predicate for fixed-power trajectory subproblem `\mathcal{P}_{2.1}`
(`\label{P20b}`–`\label{P20d}`). -/
def IsP21Feasible {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) : Prop :=
  cfg.seeThreshold ≤ (∑ n : Fin N, trajSubSecrecyRate cfg P q n) / (∑ n : Fin N, P.power n) ∧
  (∀ r : Fin R,
    (∑ n : Fin N, worstPrimInterference cfg P q n r) / (N : ℝ) ≤ cfg.itThreshold r) ∧
  IsTrajectoryFeasible cfg q

/-- Expansion point `\tilde{\zeta}_k^{(l)}(n) = ‖q_S^{(l)}(n) - w_{D_k}‖^2 + H^2` for cognitive
distance-squared slack linearization. -/
noncomputable def trajCogSlackPoint {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (qPrev : Trajectory N) (n : Fin N) (k : Fin K) : ℝ :=
  (uavNodeDist qPrev n (cfg.cogUserPos k)) ^ 2 + cfg.altitude ^ 2

/-- First-order Taylor lower-bound secrecy rate `R_{sec}^{3,L}(n)` in `\mathcal{P}_{2.2}`. -/
noncomputable def trajSubTaylorRate {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (qPrev : Trajectory N)
    (ζTilde : Fin N → Fin K → ℝ) (ξTilde : Fin N → Fin M → ℝ) (n : Fin N) : ℝ :=
  Real.logb 2 (1 + ∑ k : Fin K,
    trajSubCogWeight cfg P n k / trajCogSlackPoint cfg qPrev n k) -
  Real.logb 2 (1 + ∑ m : Fin M,
    trajSubEavesWeight cfg P n / ξTilde n m) -
  (∑ k : Fin K,
    (trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2) *
      (ζTilde n k - trajCogSlackPoint cfg qPrev n k)) /
    (Real.log 2 * (1 + ∑ k : Fin K,
      trajSubCogWeight cfg P n k / trajCogSlackPoint cfg qPrev n k))

/-- Repaired concave quadratic lower-bound surrogate for the eavesdropper uncertainty-ball squared
distance `(\hat{d}_{SE_m}(n) - r_{E_m})^2 + H^2` at expansion trajectory `qPrev`. -/
noncomputable def eavesSlackSurrogate {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (qPrev q : Trajectory N) (n : Fin N) (m : Fin M) : ℝ :=
  cfg.altitude ^ 2 - 2 * cfg.eavesRadius m * uavEavesEstDist cfg q n m +
    cfg.eavesRadius m ^ 2 +
    2 * inner ℝ (qPrev.pos n.succ - cfg.eavesEstPos m) (q.pos n.succ - qPrev.pos n.succ) +
    (uavEavesEstDist cfg qPrev n m) ^ 2

/-- Repaired affine quadratic lower-bound surrogate for the primary-user horizontal distance
squared `d_{SU_r}^2(n)` at expansion trajectory `qPrev`. -/
noncomputable def primSlackSurrogate {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (qPrev q : Trajectory N) (n : Fin N) (r : Fin R) : ℝ :=
  (uavNodeDist qPrev n (cfg.primUserPos r)) ^ 2 +
    2 * inner ℝ (qPrev.pos n.succ - cfg.primUserPos r) (q.pos n.succ - qPrev.pos n.succ)

/-- Feasibility predicate for the repaired convex trajectory subproblem `\mathcal{P}_{2.2}` at
expansion trajectory `qPrev`. -/
def IsP22Feasible {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (qPrev q : Trajectory N)
    (ζTilde : Fin N → Fin K → ℝ) (ξTilde : Fin N → Fin M → ℝ)
    (dTilde : Fin N → Fin R → ℝ) : Prop :=
  cfg.seeThreshold * (∑ n : Fin N, P.power n) ≤
    ∑ n : Fin N, trajSubTaylorRate cfg P qPrev ζTilde ξTilde n ∧
  (∀ r : Fin R,
    (∑ n : Fin N,
      (cfg.refGain * P.power n / (dTilde n r + cfg.altitude ^ 2) +
        cfg.eavesPower *
          ∑ m : Fin M, cfg.refGain / (worstPrimEavesDist cfg r m) ^ cfg.pathLossExp)) /
      (N : ℝ) ≤ cfg.itThreshold r) ∧
  (∀ n : Fin N, ∀ k : Fin K,
    (uavNodeDist q n (cfg.cogUserPos k)) ^ 2 + cfg.altitude ^ 2 ≤ ζTilde n k) ∧
  (∀ n : Fin N, ∀ m : Fin M,
    0 < ξTilde n m ∧ ξTilde n m ≤ eavesSlackSurrogate cfg qPrev q n m) ∧
  (∀ n : Fin N, ∀ r : Fin R,
    0 < dTilde n r + cfg.altitude ^ 2 ∧ dTilde n r ≤ primSlackSurrogate cfg qPrev q n r) ∧
  IsTrajectoryFeasible cfg q

theorem trajSubCogWeight_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (n : Fin N) (k : Fin K) :
    trajSubCogWeight cfg P n k =
      P.power n /
        (cfg.eavesPower * (∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp)) +
          cfg.noisePower / cfg.refGain) := rfl

theorem trajSubEavesWeight_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (n : Fin N) :
    trajSubEavesWeight cfg P n = (cfg.refGain / cfg.noisePower) * P.power n := rfl

theorem trajSubSecrecyRate_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) :
    trajSubSecrecyRate cfg P q n =
      Real.logb 2 (1 + ∑ k : Fin K,
        trajSubCogWeight cfg P n k /
          ((uavNodeDist q n (cfg.cogUserPos k)) ^ 2 + cfg.altitude ^ 2)) -
      Real.logb 2 (1 + ∑ m : Fin M,
        trajSubEavesWeight cfg P n /
          ((uavEavesEstDist cfg q n m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2)) := rfl

theorem isP21Feasible_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) :
    IsP21Feasible cfg P q ↔
      cfg.seeThreshold ≤ (∑ n : Fin N, trajSubSecrecyRate cfg P q n) / (∑ n : Fin N, P.power n) ∧
      (∀ r : Fin R,
        (∑ n : Fin N, worstPrimInterference cfg P q n r) / (N : ℝ) ≤ cfg.itThreshold r) ∧
      IsTrajectoryFeasible cfg q :=
  Iff.rfl

theorem trajCogSlackPoint_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (qPrev : Trajectory N) (n : Fin N) (k : Fin K) :
    trajCogSlackPoint cfg qPrev n k =
      (uavNodeDist qPrev n (cfg.cogUserPos k)) ^ 2 + cfg.altitude ^ 2 := rfl

theorem trajSubTaylorRate_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (qPrev : Trajectory N)
    (ζTilde : Fin N → Fin K → ℝ) (ξTilde : Fin N → Fin M → ℝ) (n : Fin N) :
    trajSubTaylorRate cfg P qPrev ζTilde ξTilde n =
      Real.logb 2 (1 + ∑ k : Fin K,
        trajSubCogWeight cfg P n k / trajCogSlackPoint cfg qPrev n k) -
      Real.logb 2 (1 + ∑ m : Fin M,
        trajSubEavesWeight cfg P n / ξTilde n m) -
      (∑ k : Fin K,
        (trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2) *
          (ζTilde n k - trajCogSlackPoint cfg qPrev n k)) /
        (Real.log 2 * (1 + ∑ k : Fin K,
          trajSubCogWeight cfg P n k / trajCogSlackPoint cfg qPrev n k)) := rfl

theorem eavesSlackSurrogate_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (qPrev q : Trajectory N) (n : Fin N) (m : Fin M) :
    eavesSlackSurrogate cfg qPrev q n m =
      cfg.altitude ^ 2 - 2 * cfg.eavesRadius m * uavEavesEstDist cfg q n m +
        cfg.eavesRadius m ^ 2 +
        2 * inner ℝ (qPrev.pos n.succ - cfg.eavesEstPos m) (q.pos n.succ - qPrev.pos n.succ) +
        (uavEavesEstDist cfg qPrev n m) ^ 2 := rfl

theorem primSlackSurrogate_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (qPrev q : Trajectory N) (n : Fin N) (r : Fin R) :
    primSlackSurrogate cfg qPrev q n r =
      (uavNodeDist qPrev n (cfg.primUserPos r)) ^ 2 +
        2 * inner ℝ (qPrev.pos n.succ - cfg.primUserPos r) (q.pos n.succ - qPrev.pos n.succ) :=
  rfl

theorem isP22Feasible_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (qPrev q : Trajectory N)
    (ζTilde : Fin N → Fin K → ℝ) (ξTilde : Fin N → Fin M → ℝ)
    (dTilde : Fin N → Fin R → ℝ) :
    IsP22Feasible cfg P qPrev q ζTilde ξTilde dTilde ↔
      cfg.seeThreshold * (∑ n : Fin N, P.power n) ≤
        ∑ n : Fin N, trajSubTaylorRate cfg P qPrev ζTilde ξTilde n ∧
      (∀ r : Fin R,
        (∑ n : Fin N,
          (cfg.refGain * P.power n / (dTilde n r + cfg.altitude ^ 2) +
            cfg.eavesPower *
              ∑ m : Fin M, cfg.refGain / (worstPrimEavesDist cfg r m) ^ cfg.pathLossExp)) /
          (N : ℝ) ≤ cfg.itThreshold r) ∧
      (∀ n : Fin N, ∀ k : Fin K,
        (uavNodeDist q n (cfg.cogUserPos k)) ^ 2 + cfg.altitude ^ 2 ≤ ζTilde n k) ∧
      (∀ n : Fin N, ∀ m : Fin M,
        0 < ξTilde n m ∧ ξTilde n m ≤ eavesSlackSurrogate cfg qPrev q n m) ∧
      (∀ n : Fin N, ∀ r : Fin R,
        0 < dTilde n r + cfg.altitude ^ 2 ∧ dTilde n r ≤ primSlackSurrogate cfg qPrev q n r) ∧
      IsTrajectoryFeasible cfg q :=
  Iff.rfl

/-- Nonnegativity of `trajSubCogWeight cfg P n k` when `0 ≤ P.power n` under
`NetworkAssumptions`. -/
theorem trajSubCogWeight_nonneg {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P : PowerAllocation N) (n : Fin N) (k : Fin K)
    (hP : 0 ≤ P.power n) :
    0 ≤ trajSubCogWeight cfg P n k := by
  rw [trajSubCogWeight_def]
  have h1 : 0 ≤ cfg.eavesPower *
      ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) :=
    mul_nonneg hcfg.eavesPower_nonneg
      (sum_nonneg fun m _ ↦ Real.rpow_nonneg (worstCogEavesDist_pos hcfg k m).le _)
  have h2 : 0 < cfg.noisePower / cfg.refGain := div_pos hcfg.noisePower_pos hcfg.refGain_pos
  exact div_nonneg hP (by linarith)

/-- Nonnegativity of `trajSubEavesWeight cfg P n` when `0 ≤ P.power n` under
`NetworkAssumptions`. -/
theorem trajSubEavesWeight_nonneg {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P : PowerAllocation N) (n : Fin N)
    (hP : 0 ≤ P.power n) :
    0 ≤ trajSubEavesWeight cfg P n := by
  rw [trajSubEavesWeight_def]
  exact mul_nonneg (div_nonneg hcfg.refGain_pos.le hcfg.noisePower_pos.le) hP

/-- Positivity of `trajCogSlackPoint cfg qPrev n k` under `NetworkAssumptions`. -/
theorem trajCogSlackPoint_pos {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (qPrev : Trajectory N) (n : Fin N) (k : Fin K) :
    0 < trajCogSlackPoint cfg qPrev n k := by
  rw [trajCogSlackPoint_def]
  have hH : 0 < cfg.altitude ^ 2 := sq_pos_of_pos hcfg.altitude_pos
  linarith [sq_nonneg (uavNodeDist qPrev n (cfg.cogUserPos k))]

/-- Algebraic equivalence
`trajSubSecrecyRate cfg P q n = legitRateLower cfg P q n - eavesRate cfg P q n`
under `NetworkAssumptions`. -/
theorem trajSubSecrecyRate_eq {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) :
    trajSubSecrecyRate cfg P q n = legitRateLower cfg P q n - eavesRate cfg P q n := by
  rw [trajSubSecrecyRate_def, legitRateLower_def, eavesRate_def]
  have hβ : cfg.refGain ≠ 0 := hcfg.refGain_pos.ne'
  have hσ : cfg.noisePower ≠ 0 := hcfg.noisePower_pos.ne'
  have hcog : (∑ k : Fin K,
      trajSubCogWeight cfg P n k /
        ((uavNodeDist q n (cfg.cogUserPos k)) ^ 2 + cfg.altitude ^ 2)) =
      ∑ k : Fin K,
        (P.power n * losChannelGain cfg.refGain cfg.altitude
            (uavNodeDist q n (cfg.cogUserPos k))) /
          (cfg.refGain * cfg.eavesPower *
              ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
            cfg.noisePower) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [trajSubCogWeight_def, losChannelGain_def]
    field_simp [hβ]
  have heaves : (∑ m : Fin M,
      trajSubEavesWeight cfg P n /
        ((uavEavesEstDist cfg q n m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2)) =
      ∑ m : Fin M, eavesSinr cfg P q n m := by
    refine sum_congr rfl fun m _ ↦ ?_
    rw [trajSubEavesWeight_def, eavesSinr_def, worstUavEavesGain_def, losChannelGain_def]
    field_simp [hσ]
  rw [hcog, heaves]

/-- First-order quadratic lower bound for the eavesdropper uncertainty-ball squared distance:
`eavesSlackSurrogate cfg qPrev q n m ≤
(uavEavesEstDist cfg q n m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2`. -/
theorem eavesSlackSurrogate_le {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (qPrev q : Trajectory N) (n : Fin N) (m : Fin M) :
    eavesSlackSurrogate cfg qPrev q n m ≤
      (uavEavesEstDist cfg q n m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2 := by
  rw [eavesSlackSurrogate_def, uavEavesEstDist_def, uavEavesEstDist_def,
    dist_eq_norm, dist_eq_norm]
  exact eavesdropper_ball_sq_taylor_le (q.pos n.succ) (qPrev.pos n.succ) (cfg.eavesEstPos m)
    (cfg.eavesRadius m) cfg.altitude

/-- Exact agreement of `eavesSlackSurrogate` with the true uncertainty-ball squared distance at
`q = qPrev`. -/
@[simp]
theorem eavesSlackSurrogate_self {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (qPrev : Trajectory N) (n : Fin N) (m : Fin M) :
    eavesSlackSurrogate cfg qPrev qPrev n m =
      (uavEavesEstDist cfg qPrev n m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2 := by
  rw [eavesSlackSurrogate_def, sub_self, inner_zero_right, mul_zero, add_zero]
  ring

/-- First-order quadratic lower bound for primary-user squared horizontal distance:
`primSlackSurrogate cfg qPrev q n r ≤ (uavNodeDist q n (cfg.primUserPos r)) ^ 2`. -/
theorem primSlackSurrogate_le {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (qPrev q : Trajectory N) (n : Fin N) (r : Fin R) :
    primSlackSurrogate cfg qPrev q n r ≤ (uavNodeDist q n (cfg.primUserPos r)) ^ 2 := by
  rw [primSlackSurrogate_def, uavNodeDist_def, uavNodeDist_def, dist_eq_norm, dist_eq_norm]
  have h := norm_sq_taylor_le (q.pos n.succ - cfg.primUserPos r)
    (qPrev.pos n.succ - cfg.primUserPos r)
  have hsub : (q.pos n.succ - cfg.primUserPos r) - (qPrev.pos n.succ - cfg.primUserPos r) =
      q.pos n.succ - qPrev.pos n.succ := by abel
  rwa [hsub] at h

/-- Exact agreement of `primSlackSurrogate` with `(uavNodeDist qPrev n (cfg.primUserPos r)) ^ 2`
at `q = qPrev`. -/
@[simp]
theorem primSlackSurrogate_self {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (qPrev : Trajectory N) (n : Fin N) (r : Fin R) :
    primSlackSurrogate cfg qPrev qPrev n r = (uavNodeDist qPrev n (cfg.primUserPos r)) ^ 2 := by
  rw [primSlackSurrogate_def, sub_self, inner_zero_right, mul_zero, add_zero]

/-- Trajectory Taylor surrogate lower bound: for any slack variables `(ζTilde, ξTilde)` satisfying
the repaired `\mathcal{P}_{2.2}` slack constraints at `q`,
`trajSubTaylorRate cfg P qPrev ζTilde ξTilde n ≤ trajSubSecrecyRate cfg P q n`. -/
theorem trajSubTaylorRate_le {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P : PowerAllocation N) (qPrev q : Trajectory N)
    (ζTilde : Fin N → Fin K → ℝ) (ξTilde : Fin N → Fin M → ℝ) (n : Fin N)
    (hP : 0 ≤ P.power n)
    (hζ : ∀ k : Fin K, (uavNodeDist q n (cfg.cogUserPos k)) ^ 2 + cfg.altitude ^ 2 ≤ ζTilde n k)
    (hξ_pos : ∀ m : Fin M, 0 < ξTilde n m)
    (hξ_le : ∀ m : Fin M, ξTilde n m ≤ eavesSlackSurrogate cfg qPrev q n m) :
    trajSubTaylorRate cfg P qPrev ζTilde ξTilde n ≤ trajSubSecrecyRate cfg P q n := by
  rw [trajSubTaylorRate_def, trajSubSecrecyRate_def]
  have hf1 : ∀ k : Fin K, 0 ≤ trajSubCogWeight cfg P n k :=
    fun k ↦ trajSubCogWeight_nonneg hcfg P n k hP
  have hf2 : 0 ≤ trajSubEavesWeight cfg P n := trajSubEavesWeight_nonneg hcfg P n hP
  have hζ0 : ∀ k : Fin K, 0 < trajCogSlackPoint cfg qPrev n k :=
    fun k ↦ trajCogSlackPoint_pos hcfg qPrev n k
  have hdCog_pos : ∀ k : Fin K,
      0 < (uavNodeDist q n (cfg.cogUserPos k)) ^ 2 + cfg.altitude ^ 2 := by
    intro k
    have hH : 0 < cfg.altitude ^ 2 := sq_pos_of_pos hcfg.altitude_pos
    linarith [sq_nonneg (uavNodeDist q n (cfg.cogUserPos k))]
  have hζ_pos : ∀ k : Fin K, 0 < ζTilde n k := fun k ↦ (hdCog_pos k).trans_le (hζ k)
  have htay : Real.logb 2 (1 + ∑ k : Fin K,
        trajSubCogWeight cfg P n k / trajCogSlackPoint cfg qPrev n k) -
      (∑ k : Fin K,
        (trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2) *
          (ζTilde n k - trajCogSlackPoint cfg qPrev n k)) /
        (Real.log 2 * (1 + ∑ k : Fin K,
          trajSubCogWeight cfg P n k / trajCogSlackPoint cfg qPrev n k)) ≤
      Real.logb 2 (1 + ∑ k : Fin K, trajSubCogWeight cfg P n k / ζTilde n k) :=
    logb_one_add_sum_div_taylor_le hf1 hζ_pos hζ0
  have hcog_mono : Real.logb 2 (1 + ∑ k : Fin K, trajSubCogWeight cfg P n k / ζTilde n k) ≤
      Real.logb 2 (1 + ∑ k : Fin K,
        trajSubCogWeight cfg P n k /
          ((uavNodeDist q n (cfg.cogUserPos k)) ^ 2 + cfg.altitude ^ 2)) := by
    have h1 : 0 < 1 + ∑ k : Fin K, trajSubCogWeight cfg P n k / ζTilde n k := by
      have hs : 0 ≤ ∑ k : Fin K, trajSubCogWeight cfg P n k / ζTilde n k :=
        sum_nonneg fun k _ ↦ div_nonneg (hf1 k) (hζ_pos k).le
      linarith
    have h2 : 0 < 1 + ∑ k : Fin K,
        trajSubCogWeight cfg P n k /
          ((uavNodeDist q n (cfg.cogUserPos k)) ^ 2 + cfg.altitude ^ 2) := by
      have hs : 0 ≤ ∑ k : Fin K,
          trajSubCogWeight cfg P n k /
            ((uavNodeDist q n (cfg.cogUserPos k)) ^ 2 + cfg.altitude ^ 2) :=
        sum_nonneg fun k _ ↦ div_nonneg (hf1 k) (hdCog_pos k).le
      linarith
    refine (Real.logb_le_logb (by norm_num) h1 h2).mpr
      (add_le_add_right (sum_le_sum fun k _ ↦ ?_) 1)
    exact div_le_div_of_nonneg_left (hf1 k) (hdCog_pos k) (hζ k)
  have heaves_mono : Real.logb 2 (1 + ∑ m : Fin M,
        trajSubEavesWeight cfg P n /
          ((uavEavesEstDist cfg q n m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2)) ≤
      Real.logb 2 (1 + ∑ m : Fin M, trajSubEavesWeight cfg P n / ξTilde n m) := by
    have hdE_pos : ∀ m : Fin M,
        0 < (uavEavesEstDist cfg q n m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2 := by
      intro m
      have hH : 0 < cfg.altitude ^ 2 := sq_pos_of_pos hcfg.altitude_pos
      linarith [sq_nonneg (uavEavesEstDist cfg q n m - cfg.eavesRadius m)]
    have h1 : 0 < 1 + ∑ m : Fin M,
        trajSubEavesWeight cfg P n /
          ((uavEavesEstDist cfg q n m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2) := by
      have hs : 0 ≤ ∑ m : Fin M,
          trajSubEavesWeight cfg P n /
            ((uavEavesEstDist cfg q n m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2) :=
        sum_nonneg fun m _ ↦ div_nonneg hf2 (hdE_pos m).le
      linarith
    have h2 : 0 < 1 + ∑ m : Fin M, trajSubEavesWeight cfg P n / ξTilde n m := by
      have hs : 0 ≤ ∑ m : Fin M, trajSubEavesWeight cfg P n / ξTilde n m :=
        sum_nonneg fun m _ ↦ div_nonneg hf2 (hξ_pos m).le
      linarith
    refine (Real.logb_le_logb (by norm_num) h1 h2).mpr
      (add_le_add_right (sum_le_sum fun m _ ↦ ?_) 1)
    have hden_le : ξTilde n m ≤
        (uavEavesEstDist cfg q n m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2 :=
      (hξ_le m).trans (eavesSlackSurrogate_le cfg qPrev q n m)
    exact div_le_div_of_nonneg_left hf2 (hξ_pos m) hden_le
  linarith

/-- Exact agreement of `trajSubTaylorRate` and `trajSubSecrecyRate` when evaluated at the
canonical slack values of `qPrev`. -/
@[simp]
theorem trajSubTaylorRate_self {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (qPrev : Trajectory N) (n : Fin N) :
    trajSubTaylorRate cfg P qPrev
      (fun n' k ↦ trajCogSlackPoint cfg qPrev n' k)
      (fun n' m ↦ (uavEavesEstDist cfg qPrev n' m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2)
      n = trajSubSecrecyRate cfg P qPrev n := by
  rw [trajSubTaylorRate_def, trajSubSecrecyRate_def]
  have hsum0 : (∑ k : Fin K,
      (trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2) *
        (trajCogSlackPoint cfg qPrev n k - trajCogSlackPoint cfg qPrev n k)) = 0 :=
    sum_eq_zero fun k _ ↦ by rw [sub_self, mul_zero]
  rw [hsum0, zero_div, sub_zero]
  refine congrArg₂ (· - ·) ?_ rfl
  simp_rw [trajCogSlackPoint_def]

/-- If `qPrev` is feasible for `\mathcal{P}_{2.1}`, then `qPrev` together with its exact distance
slacks is feasible for repaired `\mathcal{P}_{2.2}` and achieves the exact same objective sum. -/
theorem isP22Feasible_self {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {P : PowerAllocation N} {qPrev : Trajectory N}
    (hP : ∀ n : Fin N, 0 ≤ P.power n) (hfeas : IsP21Feasible cfg P qPrev) :
    IsP22Feasible cfg P qPrev qPrev
      (fun n k ↦ trajCogSlackPoint cfg qPrev n k)
      (fun n m ↦ (uavEavesEstDist cfg qPrev n m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2)
      (fun n r ↦ (uavNodeDist qPrev n (cfg.primUserPos r)) ^ 2) ∧
    (∑ n : Fin N, trajSubTaylorRate cfg P qPrev
      (fun n' k ↦ trajCogSlackPoint cfg qPrev n' k)
      (fun n' m ↦ (uavEavesEstDist cfg qPrev n' m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2)
      n) = ∑ n : Fin N, trajSubSecrecyRate cfg P qPrev n := by
  rcases hfeas with ⟨hsee, hit, htraj⟩
  set ζ₀ : Fin N → Fin K → ℝ := fun n k ↦ trajCogSlackPoint cfg qPrev n k
  set ξ₀ : Fin N → Fin M → ℝ := fun n m ↦
    (uavEavesEstDist cfg qPrev n m - cfg.eavesRadius m) ^ 2 + cfg.altitude ^ 2
  set d₀ : Fin N → Fin R → ℝ := fun n r ↦ (uavNodeDist qPrev n (cfg.primUserPos r)) ^ 2
  have hobj : (∑ n : Fin N, trajSubTaylorRate cfg P qPrev ζ₀ ξ₀ n) =
      ∑ n : Fin N, trajSubSecrecyRate cfg P qPrev n :=
    sum_congr rfl fun n _ ↦ trajSubTaylorRate_self cfg P qPrev n
  have hsee22 : cfg.seeThreshold * (∑ n : Fin N, P.power n) ≤
      ∑ n : Fin N, trajSubTaylorRate cfg P qPrev ζ₀ ξ₀ n := by
    rw [hobj]
    by_cases hsumP : ∑ n : Fin N, P.power n = 0
    · rw [hsumP, mul_zero]
      have hzero : ∀ n : Fin N, P.power n = 0 := fun n ↦
        (sum_eq_zero_iff_of_nonneg fun k _ ↦ hP k).mp hsumP n (mem_univ n)
      have hsum0 : ∑ n : Fin N, trajSubSecrecyRate cfg P qPrev n = 0 := by
        refine sum_eq_zero fun n _ ↦ ?_
        rw [trajSubSecrecyRate_eq hcfg P qPrev n,
          legitRateLower_def, eavesRate_def]
        simp [eavesSinr_def, hzero n]
      rw [hsum0]
    · have hPpos : 0 < ∑ n : Fin N, P.power n :=
        lt_of_le_of_ne (sum_nonneg fun n _ ↦ hP n) (Ne.symm hsumP)
      exact (le_div_iff₀ hPpos).mp hsee
  have hit22 : ∀ r : Fin R,
      (∑ n : Fin N,
        (cfg.refGain * P.power n / (d₀ n r + cfg.altitude ^ 2) +
          cfg.eavesPower *
            ∑ m : Fin M, cfg.refGain / (worstPrimEavesDist cfg r m) ^ cfg.pathLossExp)) /
        (N : ℝ) ≤ cfg.itThreshold r := by
    intro r
    have hslot : ∀ n : Fin N,
        cfg.refGain * P.power n / (d₀ n r + cfg.altitude ^ 2) +
            cfg.eavesPower *
              ∑ m : Fin M, cfg.refGain / (worstPrimEavesDist cfg r m) ^ cfg.pathLossExp =
          worstPrimInterference cfg P qPrev n r := by
      intro n
      rw [worstPrimInterference_def, losChannelGain_def]
      dsimp [d₀]
      ring
    simp_rw [hslot]
    exact hit r
  have hζ22 : ∀ n : Fin N, ∀ k : Fin K,
      (uavNodeDist qPrev n (cfg.cogUserPos k)) ^ 2 + cfg.altitude ^ 2 ≤ ζ₀ n k := by
    intro n k
    dsimp [ζ₀]
    rw [trajCogSlackPoint_def]
  have hξ22 : ∀ n : Fin N, ∀ m : Fin M,
      0 < ξ₀ n m ∧ ξ₀ n m ≤ eavesSlackSurrogate cfg qPrev qPrev n m := by
    intro n m
    have hH : 0 < cfg.altitude ^ 2 := sq_pos_of_pos hcfg.altitude_pos
    have hpos : 0 < ξ₀ n m := by
      dsimp [ξ₀]
      linarith [sq_nonneg (uavEavesEstDist cfg qPrev n m - cfg.eavesRadius m)]
    exact ⟨hpos, by rw [eavesSlackSurrogate_self]⟩
  have hd22 : ∀ n : Fin N, ∀ r : Fin R,
      0 < d₀ n r + cfg.altitude ^ 2 ∧ d₀ n r ≤ primSlackSurrogate cfg qPrev qPrev n r := by
    intro n r
    have hH : 0 < cfg.altitude ^ 2 := sq_pos_of_pos hcfg.altitude_pos
    have hpos : 0 < d₀ n r + cfg.altitude ^ 2 := by
      dsimp [d₀]
      linarith [sq_nonneg (uavNodeDist qPrev n (cfg.primUserPos r))]
    exact ⟨hpos, by rw [primSlackSurrogate_self]⟩
  exact ⟨⟨hsee22, hit22, hζ22, hξ22, hd22, htraj⟩, hobj⟩

/-- Any trajectory `q` feasible for repaired `\mathcal{P}_{2.2}` (with `0 < ∑ P` or `Ψ = 0`) is
feasible for `\mathcal{P}_{2.1}`. -/
theorem isP21Feasible_of_isP22Feasible {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) {P : PowerAllocation N} {qPrev q : Trajectory N}
    {ζTilde : Fin N → Fin K → ℝ} {ξTilde : Fin N → Fin M → ℝ}
    {dTilde : Fin N → Fin R → ℝ}
    (hP : ∀ n : Fin N, 0 ≤ P.power n)
    (hfeas : IsP22Feasible cfg P qPrev q ζTilde ξTilde dTilde)
    (hpos : 0 < ∑ n : Fin N, P.power n ∨ cfg.seeThreshold = 0) :
    IsP21Feasible cfg P q := by
  rcases hfeas with ⟨hsee22, hit22, hζ22, hξ22, hd22, htraj⟩
  have hrate_le : ∑ n : Fin N, trajSubTaylorRate cfg P qPrev ζTilde ξTilde n ≤
      ∑ n : Fin N, trajSubSecrecyRate cfg P q n :=
    sum_le_sum fun n _ ↦ trajSubTaylorRate_le hcfg P qPrev q ζTilde ξTilde n (hP n)
      (hζ22 n) (fun m ↦ (hξ22 n m).1) (fun m ↦ (hξ22 n m).2)
  have hsee21 : cfg.seeThreshold ≤
      (∑ n : Fin N, trajSubSecrecyRate cfg P q n) / (∑ n : Fin N, P.power n) := by
    rcases hpos with hPpos | hΨ0
    · exact (le_div_iff₀ hPpos).mpr (hsee22.trans hrate_le)
    · rw [hΨ0]
      by_cases hsumP : ∑ n : Fin N, P.power n = 0
      · rw [hsumP, div_zero]
      · have hPpos : 0 < ∑ n : Fin N, P.power n :=
          lt_of_le_of_ne (sum_nonneg fun n _ ↦ hP n) (Ne.symm hsumP)
        rw [hΨ0, zero_mul] at hsee22
        exact div_nonneg (hsee22.trans hrate_le) hPpos.le
  have hit21 : ∀ r : Fin R,
      (∑ n : Fin N, worstPrimInterference cfg P q n r) / (N : ℝ) ≤ cfg.itThreshold r := by
    intro r
    have hslot : ∀ n : Fin N,
        worstPrimInterference cfg P q n r ≤
          cfg.refGain * P.power n / (dTilde n r + cfg.altitude ^ 2) +
            cfg.eavesPower *
              ∑ m : Fin M, cfg.refGain / (worstPrimEavesDist cfg r m) ^ cfg.pathLossExp := by
      intro n
      rw [worstPrimInterference_def, losChannelGain_def]
      have hnum : 0 ≤ cfg.refGain * P.power n := mul_nonneg hcfg.refGain_pos.le (hP n)
      have hden_le : dTilde n r + cfg.altitude ^ 2 ≤
          (uavNodeDist q n (cfg.primUserPos r)) ^ 2 + cfg.altitude ^ 2 :=
        add_le_add ((hd22 n r).2.trans (primSlackSurrogate_le cfg qPrev q n r)) le_rfl
      have hdiv := div_le_div_of_nonneg_left hnum (hd22 n r).1 hden_le
      have hmul : P.power n *
          (cfg.refGain / ((uavNodeDist q n (cfg.primUserPos r)) ^ 2 + cfg.altitude ^ 2)) ≤
          cfg.refGain * P.power n / (dTilde n r + cfg.altitude ^ 2) := by
        calc
          P.power n *
              (cfg.refGain / ((uavNodeDist q n (cfg.primUserPos r)) ^ 2 + cfg.altitude ^ 2))
            = cfg.refGain * P.power n /
                ((uavNodeDist q n (cfg.primUserPos r)) ^ 2 + cfg.altitude ^ 2) := by ring
          _ ≤ cfg.refGain * P.power n / (dTilde n r + cfg.altitude ^ 2) := hdiv
      exact add_le_add hmul le_rfl
    have havg : (∑ n : Fin N, worstPrimInterference cfg P q n r) / (N : ℝ) ≤
        (∑ n : Fin N,
          (cfg.refGain * P.power n / (dTilde n r + cfg.altitude ^ 2) +
            cfg.eavesPower *
              ∑ m : Fin M, cfg.refGain / (worstPrimEavesDist cfg r m) ^ cfg.pathLossExp)) /
          (N : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun n _ ↦ hslot n) (Nat.cast_nonneg N)
    exact havg.trans (hit22 r)
  exact ⟨hsee21, hit21, htraj⟩

private lemma norm_smul_add_smul_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 -
      ((a * ‖u‖) ^ 2 + 2 * (a * (b * inner ℝ u v)) + (b * ‖v‖) ^ 2) =
      a * b * (‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2) := by
    calc
      a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 -
          ((a * ‖u‖) ^ 2 + 2 * (a * (b * inner ℝ u v)) + (b * ‖v‖) ^ 2)
        = (a - a ^ 2) * ‖u‖ ^ 2 - 2 * a * b * inner ℝ u v + (b - b ^ 2) * ‖v‖ ^ 2 := by ring
      _ = (a * (a + b) - a ^ 2) * ‖u‖ ^ 2 - 2 * a * b * inner ℝ u v +
            ((a + b) * b - b ^ 2) * ‖v‖ ^ 2 := by rw [hab, one_mul, mul_one]
      _ = a * b * (‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2) := by ring
  have hsub_sq : 0 ≤ a * b * (‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2) := by
    rw [← norm_sub_sq_real u v]
    exact mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private lemma div_convex_comb_le {c u v a b : ℝ} (hc : 0 ≤ c) (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    c / (a * u + b * v) ≤ a * (c / u) + b * (c / v) := by
  have huv_pos : 0 < a * u + b * v := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]
      exact hv
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hu) (mul_nonneg hb hv.le)
  rw [div_le_iff₀ huv_pos]
  have hid : (a * (c / u) + b * (c / v)) * (a * u + b * v) - c =
      c * (a * b * (u - v) ^ 2) / (u * v) := by
    have h1 : c = (a + b) ^ 2 * c := by rw [hab, one_pow, one_mul]
    conv_lhs => rhs; rw [h1]
    field_simp [hu.ne', hv.ne']
    ring
  have hnonneg : 0 ≤ c * (a * b * (u - v) ^ 2) / (u * v) :=
    div_nonneg (mul_nonneg hc (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)))
      (mul_pos hu hv).le
  linarith

private lemma trajSubTaylorRate_concave_step {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P : PowerAllocation N) (qPrev : Trajectory N)
    {ζx ζy : Fin N → Fin K → ℝ} {ξx ξy : Fin N → Fin M → ℝ}
    (hξx : ∀ n m, 0 < ξx n m) (hξy : ∀ n m, 0 < ξy n m)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (n : Fin N) (hP : 0 ≤ P.power n) :
    a * trajSubTaylorRate cfg P qPrev ζx ξx n +
        b * trajSubTaylorRate cfg P qPrev ζy ξy n ≤
      trajSubTaylorRate cfg P qPrev (a • ζx + b • ζy) (a • ξx + b • ξy) n := by
  rw [trajSubTaylorRate_def, trajSubTaylorRate_def, trajSubTaylorRate_def]
  have hf2 : ∀ _ : Fin M, 0 ≤ trajSubEavesWeight cfg P n :=
    fun _ ↦ trajSubEavesWeight_nonneg hcfg P n hP
  have hconv := (convexOn_logb_one_add_sum_div hf2).2 (hξx n) (hξy n) ha hb hab
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at hconv ⊢
  set L₀ : ℝ := Real.logb 2 (1 + ∑ k : Fin K,
    trajSubCogWeight cfg P n k / trajCogSlackPoint cfg qPrev n k)
  set D₀ : ℝ := Real.log 2 * (1 + ∑ k : Fin K,
    trajSubCogWeight cfg P n k / trajCogSlackPoint cfg qPrev n k)
  have hlin_eq :
      a * (L₀ - (∑ k : Fin K,
          (trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2) *
            (ζx n k - trajCogSlackPoint cfg qPrev n k)) / D₀) +
        b * (L₀ - (∑ k : Fin K,
          (trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2) *
            (ζy n k - trajCogSlackPoint cfg qPrev n k)) / D₀) =
      L₀ - (∑ k : Fin K,
          (trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2) *
            ((a * ζx n k + b * ζy n k) - trajCogSlackPoint cfg qPrev n k)) / D₀ := by
    have hsum_lin :
        a * (∑ k : Fin K,
            (trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2) *
              (ζx n k - trajCogSlackPoint cfg qPrev n k)) +
          b * (∑ k : Fin K,
            (trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2) *
              (ζy n k - trajCogSlackPoint cfg qPrev n k)) =
        ∑ k : Fin K,
          (trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2) *
            ((a * ζx n k + b * ζy n k) - trajCogSlackPoint cfg qPrev n k) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      set w : ℝ := trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2
      set z₀ : ℝ := trajCogSlackPoint cfg qPrev n k
      calc
        a * (w * (ζx n k - z₀)) + b * (w * (ζy n k - z₀))
          = w * ((a * ζx n k + b * ζy n k) - (a + b) * z₀) := by ring
        _ = w * ((a * ζx n k + b * ζy n k) - z₀) := by rw [hab, one_mul]
    calc
      a * (L₀ - (∑ k : Fin K,
            (trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2) *
              (ζx n k - trajCogSlackPoint cfg qPrev n k)) / D₀) +
          b * (L₀ - (∑ k : Fin K,
            (trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2) *
              (ζy n k - trajCogSlackPoint cfg qPrev n k)) / D₀)
        = (a + b) * L₀ -
            (a * (∑ k : Fin K,
                (trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2) *
                  (ζx n k - trajCogSlackPoint cfg qPrev n k)) +
              b * (∑ k : Fin K,
                (trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2) *
                  (ζy n k - trajCogSlackPoint cfg qPrev n k))) / D₀ := by ring
      _ = L₀ - (∑ k : Fin K,
            (trajSubCogWeight cfg P n k / (trajCogSlackPoint cfg qPrev n k) ^ 2) *
              ((a * ζx n k + b * ζy n k) - trajCogSlackPoint cfg qPrev n k)) / D₀ := by
          rw [hab, one_mul, hsum_lin]
  linarith

/-- Joint convexity of the repaired `\mathcal{P}_{2.2}` feasible set in
`(q, ζTilde, ξTilde, dTilde)`. -/
theorem convex_p22FeasibleSet {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P : PowerAllocation N) (qPrev : Trajectory N)
    (hP : ∀ n : Fin N, 0 ≤ P.power n) :
    Convex ℝ
      {x : (Fin (N + 1) → PlanarPoint) × (Fin N → Fin K → ℝ) ×
          (Fin N → Fin M → ℝ) × (Fin N → Fin R → ℝ) |
        IsP22Feasible cfg P qPrev ⟨x.1⟩ x.2.1 x.2.2.1 x.2.2.2} := by
  rintro ⟨qx, ζx, ξx, dx⟩ hx ⟨qy, ζy, ξy, dy⟩ hy a b ha hb hab
  rcases hx with ⟨hseeX, hitX, hζX, hξX, hdX, hinitX, hfinX, hspdX⟩
  rcases hy with ⟨hseeY, hitY, hζY, hξY, hdY, hinitY, hfinY, hspdY⟩
  change IsP22Feasible cfg P qPrev ⟨a • qx + b • qy⟩
    (a • ζx + b • ζy) (a • ξx + b • ξy) (a • dx + b • dy)
  set qz : Fin (N + 1) → PlanarPoint := a • qx + b • qy
  set ζz : Fin N → Fin K → ℝ := a • ζx + b • ζy
  set ξz : Fin N → Fin M → ℝ := a • ξx + b • ξy
  set dz : Fin N → Fin R → ℝ := a • dx + b • dy
  have hz_see : cfg.seeThreshold * (∑ n : Fin N, P.power n) ≤
      ∑ n : Fin N, trajSubTaylorRate cfg P qPrev ζz ξz n := by
    have hstep : ∀ n : Fin N,
        a * trajSubTaylorRate cfg P qPrev ζx ξx n +
            b * trajSubTaylorRate cfg P qPrev ζy ξy n ≤
          trajSubTaylorRate cfg P qPrev ζz ξz n := fun n ↦
      trajSubTaylorRate_concave_step hcfg P qPrev
        (fun n' m ↦ (hξX n' m).1) (fun n' m ↦ (hξY n' m).1) ha hb hab n (hP n)
    calc
      cfg.seeThreshold * (∑ n : Fin N, P.power n)
        = (a + b) * (cfg.seeThreshold * (∑ n : Fin N, P.power n)) := by rw [hab, one_mul]
      _ = a * (cfg.seeThreshold * (∑ n : Fin N, P.power n)) +
            b * (cfg.seeThreshold * (∑ n : Fin N, P.power n)) := by ring
      _ ≤ a * (∑ n : Fin N, trajSubTaylorRate cfg P qPrev ζx ξx n) +
            b * (∑ n : Fin N, trajSubTaylorRate cfg P qPrev ζy ξy n) :=
          add_le_add (mul_le_mul_of_nonneg_left hseeX ha)
            (mul_le_mul_of_nonneg_left hseeY hb)
      _ = ∑ n : Fin N,
            (a * trajSubTaylorRate cfg P qPrev ζx ξx n +
              b * trajSubTaylorRate cfg P qPrev ζy ξy n) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
      _ ≤ ∑ n : Fin N, trajSubTaylorRate cfg P qPrev ζz ξz n :=
          sum_le_sum fun n _ ↦ hstep n
  have hz_it : ∀ r : Fin R,
      (∑ n : Fin N,
        (cfg.refGain * P.power n / (dz n r + cfg.altitude ^ 2) +
          cfg.eavesPower *
            ∑ m : Fin M, cfg.refGain / (worstPrimEavesDist cfg r m) ^ cfg.pathLossExp)) /
        (N : ℝ) ≤ cfg.itThreshold r := by
    intro r
    set G : ℝ := cfg.eavesPower *
      ∑ m : Fin M, cfg.refGain / (worstPrimEavesDist cfg r m) ^ cfg.pathLossExp
    have hslot : ∀ n : Fin N,
        cfg.refGain * P.power n / (dz n r + cfg.altitude ^ 2) + G ≤
          a * (cfg.refGain * P.power n / (dx n r + cfg.altitude ^ 2) + G) +
            b * (cfg.refGain * P.power n / (dy n r + cfg.altitude ^ 2) + G) := by
      intro n
      have hdz_eq : dz n r + cfg.altitude ^ 2 =
          a * (dx n r + cfg.altitude ^ 2) + b * (dy n r + cfg.altitude ^ 2) := by
        have hdz : dz n r = a * dx n r + b * dy n r := by simp [dz]
        calc
          dz n r + cfg.altitude ^ 2
            = a * dx n r + b * dy n r + (a + b) * cfg.altitude ^ 2 := by
              rw [hdz, hab, one_mul]
          _ = a * (dx n r + cfg.altitude ^ 2) + b * (dy n r + cfg.altitude ^ 2) := by ring
      have hdiv := div_convex_comb_le (mul_nonneg hcfg.refGain_pos.le (hP n))
        (hdX n r).1 (hdY n r).1 ha hb hab
      rw [← hdz_eq] at hdiv
      have hG : (a + b) * G = G := by rw [hab, one_mul]
      linarith
    have havg : (∑ n : Fin N, (cfg.refGain * P.power n / (dz n r + cfg.altitude ^ 2) + G)) /
          (N : ℝ) ≤
        a * ((∑ n : Fin N, (cfg.refGain * P.power n / (dx n r + cfg.altitude ^ 2) + G)) /
          (N : ℝ)) +
        b * ((∑ n : Fin N, (cfg.refGain * P.power n / (dy n r + cfg.altitude ^ 2) + G)) /
          (N : ℝ)) := by
      have hsum : (∑ n : Fin N, (cfg.refGain * P.power n / (dz n r + cfg.altitude ^ 2) + G)) ≤
          a * (∑ n : Fin N, (cfg.refGain * P.power n / (dx n r + cfg.altitude ^ 2) + G)) +
          b * (∑ n : Fin N, (cfg.refGain * P.power n / (dy n r + cfg.altitude ^ 2) + G)) := by
        calc
          (∑ n : Fin N, (cfg.refGain * P.power n / (dz n r + cfg.altitude ^ 2) + G))
            ≤ ∑ n : Fin N,
                (a * (cfg.refGain * P.power n / (dx n r + cfg.altitude ^ 2) + G) +
                  b * (cfg.refGain * P.power n / (dy n r + cfg.altitude ^ 2) + G)) :=
              sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hslot n
          _ = a * (∑ n : Fin N, (cfg.refGain * P.power n / (dx n r + cfg.altitude ^ 2) + G)) +
                b * (∑ n : Fin N,
                  (cfg.refGain * P.power n / (dy n r + cfg.altitude ^ 2) + G)) := by
              rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg N)
      have hrhs : (a * ∑ n : Fin N, (cfg.refGain * P.power n / (dx n r + cfg.altitude ^ 2) + G) +
            b * ∑ n : Fin N, (cfg.refGain * P.power n / (dy n r + cfg.altitude ^ 2) + G)) /
            (N : ℝ) =
          a * ((∑ n : Fin N, (cfg.refGain * P.power n / (dx n r + cfg.altitude ^ 2) + G)) /
            (N : ℝ)) +
          b * ((∑ n : Fin N, (cfg.refGain * P.power n / (dy n r + cfg.altitude ^ 2) + G)) /
            (N : ℝ)) := by ring
      linarith
    have hbound : a * ((∑ n : Fin N, (cfg.refGain * P.power n / (dx n r + cfg.altitude ^ 2) + G)) /
          (N : ℝ)) +
        b * ((∑ n : Fin N, (cfg.refGain * P.power n / (dy n r + cfg.altitude ^ 2) + G)) /
          (N : ℝ)) ≤ cfg.itThreshold r := by
      calc
        a * ((∑ n : Fin N, (cfg.refGain * P.power n / (dx n r + cfg.altitude ^ 2) + G)) /
              (N : ℝ)) +
            b * ((∑ n : Fin N, (cfg.refGain * P.power n / (dy n r + cfg.altitude ^ 2) + G)) /
              (N : ℝ))
          ≤ a * cfg.itThreshold r + b * cfg.itThreshold r :=
            add_le_add (mul_le_mul_of_nonneg_left (hitX r) ha)
              (mul_le_mul_of_nonneg_left (hitY r) hb)
        _ = (a + b) * cfg.itThreshold r := by ring
        _ = cfg.itThreshold r := by rw [hab, one_mul]
    exact havg.trans hbound
  have hz_ζ : ∀ n : Fin N, ∀ k : Fin K,
      (uavNodeDist ⟨qz⟩ n (cfg.cogUserPos k)) ^ 2 + cfg.altitude ^ 2 ≤ ζz n k := by
    intro n k
    rw [uavNodeDist_def, dist_eq_norm]
    have hsplit : qz n.succ - cfg.cogUserPos k =
        a • (qx n.succ - cfg.cogUserPos k) + b • (qy n.succ - cfg.cogUserPos k) := by
      have hqz : qz n.succ = a • qx n.succ + b • qy n.succ := by simp [qz]
      calc
        qz n.succ - cfg.cogUserPos k
          = (a • qx n.succ + b • qy n.succ) - (a + b) • cfg.cogUserPos k := by
            rw [hqz, hab, one_smul]
        _ = a • (qx n.succ - cfg.cogUserPos k) + b • (qy n.succ - cfg.cogUserPos k) := by
            simp only [add_smul, smul_sub]
            abel
    rw [hsplit]
    have hnorm := norm_smul_add_smul_sq_le
      (qx n.succ - cfg.cogUserPos k) (qy n.succ - cfg.cogUserPos k) ha hb hab
    have hx_le := hζX n k
    have hy_le := hζY n k
    rw [uavNodeDist_def, dist_eq_norm] at hx_le hy_le
    have hζ_eq : ζz n k = a * ζx n k + b * ζy n k := by simp [ζz]
    have hH : (a + b) * cfg.altitude ^ 2 = cfg.altitude ^ 2 := by rw [hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left hx_le ha, mul_le_mul_of_nonneg_left hy_le hb]
  have hz_ξ : ∀ n : Fin N, ∀ m : Fin M,
      0 < ξz n m ∧ ξz n m ≤ eavesSlackSurrogate cfg qPrev ⟨qz⟩ n m := by
    intro n m
    have hξ_eq : ξz n m = a * ξx n m + b * ξy n m := by simp [ξz]
    have hpos : 0 < ξz n m := by
      rw [hξ_eq]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1, zero_mul, zero_add, one_mul]
        exact (hξY n m).1
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hξX n m).1)
          (mul_nonneg hb (hξY n m).1.le)
    have hconc := (concaveOn_eavesdropper_ball_surrogate (qPrev.pos n.succ) (cfg.eavesEstPos m)
      (cfg.eavesRadius m) cfg.altitude (hcfg.eavesRadius_nonneg m)).2
      (mem_univ (qx n.succ)) (mem_univ (qy n.succ)) ha hb hab
    simp only [smul_eq_mul] at hconc
    have hsurr : a * eavesSlackSurrogate cfg qPrev ⟨qx⟩ n m +
          b * eavesSlackSurrogate cfg qPrev ⟨qy⟩ n m ≤
        eavesSlackSurrogate cfg qPrev ⟨qz⟩ n m := by
      simpa [eavesSlackSurrogate_def, uavEavesEstDist_def, dist_eq_norm, qz] using hconc
    have hle : ξz n m ≤ eavesSlackSurrogate cfg qPrev ⟨qz⟩ n m := by
      rw [hξ_eq]
      linarith [mul_le_mul_of_nonneg_left (hξX n m).2 ha,
        mul_le_mul_of_nonneg_left (hξY n m).2 hb]
    exact ⟨hpos, hle⟩
  have hz_d : ∀ n : Fin N, ∀ r : Fin R,
      0 < dz n r + cfg.altitude ^ 2 ∧ dz n r ≤ primSlackSurrogate cfg qPrev ⟨qz⟩ n r := by
    intro n r
    have hdz_eq : dz n r = a * dx n r + b * dy n r := by simp [dz]
    have hpos : 0 < dz n r + cfg.altitude ^ 2 := by
      have hsplit : dz n r + cfg.altitude ^ 2 =
          a * (dx n r + cfg.altitude ^ 2) + b * (dy n r + cfg.altitude ^ 2) := by
        calc
          dz n r + cfg.altitude ^ 2
            = a * dx n r + b * dy n r + (a + b) * cfg.altitude ^ 2 := by
              rw [hdz_eq, hab, one_mul]
          _ = a * (dx n r + cfg.altitude ^ 2) + b * (dy n r + cfg.altitude ^ 2) := by ring
      rw [hsplit]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1, zero_mul, zero_add, one_mul]
        exact (hdY n r).1
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hdX n r).1)
          (mul_nonneg hb (hdY n r).1.le)
    have hsurr_eq : primSlackSurrogate cfg qPrev ⟨qz⟩ n r =
        a * primSlackSurrogate cfg qPrev ⟨qx⟩ n r + b * primSlackSurrogate cfg qPrev ⟨qy⟩ n r := by
      rw [primSlackSurrogate_def, primSlackSurrogate_def, primSlackSurrogate_def]
      have hsplit : qz n.succ - qPrev.pos n.succ =
          a • (qx n.succ - qPrev.pos n.succ) + b • (qy n.succ - qPrev.pos n.succ) := by
        have hqz : qz n.succ = a • qx n.succ + b • qy n.succ := by simp [qz]
        calc
          qz n.succ - qPrev.pos n.succ
            = (a • qx n.succ + b • qy n.succ) - (a + b) • qPrev.pos n.succ := by
              rw [hqz, hab, one_smul]
          _ = a • (qx n.succ - qPrev.pos n.succ) + b • (qy n.succ - qPrev.pos n.succ) := by
              simp only [add_smul, smul_sub]
              abel
      rw [hsplit, inner_add_right, inner_smul_right, inner_smul_right]
      set d₀ : ℝ := (uavNodeDist qPrev n (cfg.primUserPos r)) ^ 2
      set ix : ℝ := inner ℝ (qPrev.pos n.succ - cfg.primUserPos r) (qx n.succ - qPrev.pos n.succ)
      set iy : ℝ := inner ℝ (qPrev.pos n.succ - cfg.primUserPos r) (qy n.succ - qPrev.pos n.succ)
      calc
        d₀ + 2 * (a * ix + b * iy)
          = (a + b) * d₀ + 2 * (a * ix + b * iy) := by rw [hab, one_mul]
        _ = a * (d₀ + 2 * ix) + b * (d₀ + 2 * iy) := by ring
    have hle : dz n r ≤ primSlackSurrogate cfg qPrev ⟨qz⟩ n r := by
      rw [hdz_eq, hsurr_eq]
      linarith [mul_le_mul_of_nonneg_left (hdX n r).2 ha,
        mul_le_mul_of_nonneg_left (hdY n r).2 hb]
    exact ⟨hpos, hle⟩
  have hz_traj : IsTrajectoryFeasible cfg ⟨qz⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · change qz 0 = cfg.initPos
      have h0 : qz 0 = a • qx 0 + b • qy 0 := by simp [qz]
      have hx0 : qx 0 = cfg.initPos := hinitX
      have hy0 : qy 0 = cfg.initPos := hinitY
      rw [h0, hx0, hy0, ← add_smul, hab, one_smul]
    · change qz (Fin.last N) = cfg.finalPos
      have hN : qz (Fin.last N) = a • qx (Fin.last N) + b • qy (Fin.last N) := by simp [qz]
      have hxN : qx (Fin.last N) = cfg.finalPos := hfinX
      have hyN : qy (Fin.last N) = cfg.finalPos := hfinY
      rw [hN, hxN, hyN, ← add_smul, hab, one_smul]
    · intro n
      rw [dist_eq_norm]
      have hsplit : qz n.succ - qz n.castSucc =
          a • (qx n.succ - qx n.castSucc) + b • (qy n.succ - qy n.castSucc) := by
        have hs : qz n.succ = a • qx n.succ + b • qy n.succ := by simp [qz]
        have hc : qz n.castSucc = a • qx n.castSucc + b • qy n.castSucc := by simp [qz]
        rw [hs, hc]
        simp only [smul_sub]
        abel
      rw [hsplit]
      have hx_s : ‖qx n.succ - qx n.castSucc‖ ≤ cfg.maxUavSpeed * cfg.slotDuration := by
        simpa [dist_eq_norm] using hspdX n
      have hy_s : ‖qy n.succ - qy n.castSucc‖ ≤ cfg.maxUavSpeed * cfg.slotDuration := by
        simpa [dist_eq_norm] using hspdY n
      calc
        ‖a • (qx n.succ - qx n.castSucc) + b • (qy n.succ - qy n.castSucc)‖
          ≤ ‖a • (qx n.succ - qx n.castSucc)‖ + ‖b • (qy n.succ - qy n.castSucc)‖ :=
            norm_add_le _ _
        _ = a * ‖qx n.succ - qx n.castSucc‖ + b * ‖qy n.succ - qy n.castSucc‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * (cfg.maxUavSpeed * cfg.slotDuration) + b * (cfg.maxUavSpeed * cfg.slotDuration) :=
            add_le_add (mul_le_mul_of_nonneg_left hx_s ha) (mul_le_mul_of_nonneg_left hy_s hb)
        _ = (a + b) * (cfg.maxUavSpeed * cfg.slotDuration) := by ring
        _ = cfg.maxUavSpeed * cfg.slotDuration := by rw [hab, one_mul]
  exact ⟨hz_see, hz_it, hz_ζ, hz_ξ, hz_d, hz_traj⟩

end AerialCRN
