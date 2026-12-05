module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjiang Lei, Jiacheng Jiang, Imran
   Shafique Ansari, Gaofeng Pan, Mohamed-Slim Alouini, "Trajectory and Power Design for Aerial
   Multi-User Covert Communications", arXiv:2310.13932 (v1), https://arxiv.org/abs/2310.13932v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual-UAV Multi-User Covert Communication System Model and Problem Formulation

System geometry, line-of-sight (LoS) air-to-ground (A2G) channels, multi-antenna warden channel
vectors, circular warden location uncertainty sets, achievable user covert rates, detection error
probability (DEP) and SINR threshold constraints for problem $\mathcal{P}_1$, straight-line
trajectory plans, and benchmark parameter configurations.

## Main definitions

- Parameters & geometry: `AerialCovertParams`, `AerialCovertParams.Admissible`, `deltaT`,
  `euclideanTwo_vec2`, `wardenUncertaintyDisk`.
- LoS A2G channels: `losLinkGain`, `losChannelPower`, `hSU`, `hSW`, `hJU`, `hJW`, `hSWVec`,
  `hJWVec`.
- Control plans, rates & SINRs: `UavControlPlan`, `userSnr`, `slotCovertRate`, `avgCovertRate`,
  `minAvgCovertRate`, `singleAntennaWardenSinr`, `multiAntennaWardenSinr`.
- Problem $\mathcal{P}_1$ feasibility & benchmarks: `TrajectoryAndPowerValid`,
  `FeasibleExactDepP1`, `FeasibleThresholdP1`, `straightLinePlan`, `table1Scenario1Params`,
  `table1Scenario2Params`.

## Main results

- Coordinates & LoS channels: `deltaT_pos`, `norm_sq_euclideanTwo`, `norm_sq_euclideanTwo_sub`,
  `inner_euclideanTwo`, `losLinkGain_sq`, `losLinkGain_pos`, `losChannelPower_pos`,
  `losChannelPower_le_div_sq`, `sum_sq_hSWVec`, `sum_sq_hJWVec`.
- Uncertainty disks & worst-case channel bounds: `mem_wardenUncertaintyDisk_iff_exists_offset`,
  `center_mem_wardenUncertaintyDisk`, `convex_wardenUncertaintyDisk`,
  `isCompact_wardenUncertaintyDisk`, `norm_sub_le_add_radius`, `sub_radius_le_norm`,
  `losChannelPower_ge_of_mem_disk`, `losChannelPower_le_of_mem_disk`.
- Rates, SINRs & feasibility transfer: `minAvgCovertRate_le`, `le_minAvgCovertRate_iff`,
  `slotCovertRate_nonneg`, `avgCovertRate_nonneg`, `minAvgCovertRate_nonneg`,
  `multiAntennaWardenSinr_eq`, `multiAntennaWardenSinr_eq_of_pj_eq_zero`,
  `singleAntennaWardenSinr_le_multiAntennaWardenSinr`, `multiAntennaWardenSinr_le_K_mul_single`,
  `singleAntennaWardenSinr_le_worstCase`, `multiAntennaWardenSinr_le_worstCase`,
  `feasibleExactDepP1_of_feasibleThresholdP1`.
- Straight-line plans & Table I witnesses: `trajectoryAndPowerValid_straightLinePlan`,
  `feasibleThresholdP1_straightLinePlan_zeroPower`, `table1Scenario1Params_admissible`,
  `table1Scenario2Params_admissible`, `exists_feasibleThresholdP1_table1Scenario1`,
  `exists_feasibleThresholdP1_table1Scenario2`.

## Source correspondence

Anchored to `arXiv:2310.13932v1`:
- Section II-A (, Eqs. (1)–(6)):
  `AerialCovertParams`, `deltaT`, `losLinkGain`, `losChannelPower`, `hSU`, `hSW`, `hJU`, `hJW`,
  `wardenUncertaintyDisk`, `norm_sub_le_add_radius`, `sub_radius_le_norm`.
- Section II-B & Section II-C (Eqs. (7), (18)–(20g)): `UavControlPlan`, `userSnr`,
  `slotCovertRate`, `avgCovertRate`, `minAvgCovertRate`, `TrajectoryAndPowerValid`,
  `FeasibleExactDepP1`, `FeasibleThresholdP1`.
- Section III-A & Section III-B (Eqs. (24), (37)–(38)): `singleAntennaWardenSinr`,
  `losChannelPower_ge_of_mem_disk`, `losChannelPower_le_of_mem_disk`,
  `singleAntennaWardenSinr_le_worstCase`.
- Section IV (Eqs. (43)–(44), (57)–(58)): `hSWVec`, `hJWVec`, `sum_sq_hSWVec`, `sum_sq_hJWVec`,
  `multiAntennaWardenSinr`, `multiAntennaWardenSinr_eq`, `multiAntennaWardenSinr_le_worstCase`.
- Section V, Table I & Benchmark 1: `straightLinePlan`, `table1Scenario1Params`,
  `table1Scenario2Params`, and non-vacuity witnesses.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2310_13932

/-! ### System Parameters and Planar Coordinates -/

/-- System parameters for the dual-UAV multi-user covert communication network. -/
structure AerialCovertParams where
  /-- Number of legitimate terrestrial users. -/
  NU : ℕ
  /-- Number of terrestrial wardens. -/
  NW : ℕ
  /-- Number of discrete flight time slots. -/
  Nt : ℕ
  /-- Number of antennas at each warden. -/
  K : ℕ
  /-- Number of signal observations per slot at each warden. -/
  I : ℕ
  /-- Total flight period (in seconds). -/
  T0 : ℝ
  /-- Fixed flight altitude of the source UAV (in meters). -/
  HS : ℝ
  /-- Fixed flight altitude of the jammer UAV (in meters). -/
  HJ : ℝ
  /-- Reference channel power gain at one meter distance. -/
  rho0 : ℝ
  /-- Additive white Gaussian noise power at each receiver (in watts). -/
  sigmaSq : ℝ
  /-- Peak transmit power budget of the source UAV (in watts). -/
  Pmax : ℝ
  /-- Constant jamming transmit power of the jammer UAV (in watts). -/
  PJ : ℝ
  /-- Maximum horizontal speed of the source UAV (in meters per second). -/
  VSmax : ℝ
  /-- Maximum horizontal speed of the jammer UAV (in meters per second). -/
  VJmax : ℝ
  /-- Covertness tolerance threshold in `[0, 1]`. -/
  eps : ℝ
  /-- Horizontal planar coordinates of the legitimate ground users. -/
  qU : Fin NU → EuclideanSpace ℝ (Fin 2)
  /-- Nominal estimated horizontal coordinates of the wardens. -/
  qWHat : Fin NW → EuclideanSpace ℝ (Fin 2)
  /-- Radius of the circular position uncertainty region for each warden. -/
  rW : Fin NW → ℝ
  /-- Initial (take-off) horizontal coordinate of the source UAV. -/
  qSI : EuclideanSpace ℝ (Fin 2)
  /-- Final (landing) horizontal coordinate of the source UAV. -/
  qSF : EuclideanSpace ℝ (Fin 2)
  /-- Initial (take-off) horizontal coordinate of the jammer UAV. -/
  qJI : EuclideanSpace ℝ (Fin 2)
  /-- Final (landing) horizontal coordinate of the jammer UAV. -/
  qJF : EuclideanSpace ℝ (Fin 2)

/-- Physical and dimensional admissibility conditions for `AerialCovertParams`. -/
def AerialCovertParams.Admissible (p : AerialCovertParams) : Prop :=
  0 < p.NU ∧ 0 < p.NW ∧ 2 ≤ p.Nt ∧ 1 ≤ p.K ∧ 1 ≤ p.I ∧
  0 < p.T0 ∧ 0 < p.HS ∧ 0 < p.HJ ∧ 0 < p.rho0 ∧ 0 < p.sigmaSq ∧ 0 < p.Pmax ∧
  0 ≤ p.PJ ∧ 0 ≤ p.VSmax ∧ 0 ≤ p.VJmax ∧ 0 ≤ p.eps ∧ p.eps ≤ 1 ∧ ∀ m, 0 ≤ p.rW m

lemma admissible_def (p : AerialCovertParams) :
    p.Admissible ↔
      0 < p.NU ∧ 0 < p.NW ∧ 2 ≤ p.Nt ∧ 1 ≤ p.K ∧ 1 ≤ p.I ∧
      0 < p.T0 ∧ 0 < p.HS ∧ 0 < p.HJ ∧ 0 < p.rho0 ∧ 0 < p.sigmaSq ∧ 0 < p.Pmax ∧
      0 ≤ p.PJ ∧ 0 ≤ p.VSmax ∧ 0 ≤ p.VJmax ∧ 0 ≤ p.eps ∧ p.eps ≤ 1 ∧ ∀ m, 0 ≤ p.rW m := Iff.rfl

namespace AerialCovertParams.Admissible

variable {p : AerialCovertParams}

lemma nu_pos (hp : p.Admissible) : 0 < p.NU := hp.1
lemma nw_pos (hp : p.Admissible) : 0 < p.NW := hp.2.1
lemma two_le_nt (hp : p.Admissible) : 2 ≤ p.Nt := hp.2.2.1
lemma nt_pos (hp : p.Admissible) : 0 < p.Nt := lt_of_lt_of_le zero_lt_two hp.two_le_nt
lemma one_le_k (hp : p.Admissible) : 1 ≤ p.K := hp.2.2.2.1
lemma one_le_i (hp : p.Admissible) : 1 ≤ p.I := hp.2.2.2.2.1
lemma t0_pos (hp : p.Admissible) : 0 < p.T0 := hp.2.2.2.2.2.1
lemma hs_pos (hp : p.Admissible) : 0 < p.HS := hp.2.2.2.2.2.2.1
lemma hj_pos (hp : p.Admissible) : 0 < p.HJ := hp.2.2.2.2.2.2.2.1
lemma rho0_pos (hp : p.Admissible) : 0 < p.rho0 := hp.2.2.2.2.2.2.2.2.1
lemma sigmaSq_pos (hp : p.Admissible) : 0 < p.sigmaSq := hp.2.2.2.2.2.2.2.2.2.1
lemma pmax_pos (hp : p.Admissible) : 0 < p.Pmax := hp.2.2.2.2.2.2.2.2.2.2.1
lemma pj_nonneg (hp : p.Admissible) : 0 ≤ p.PJ := hp.2.2.2.2.2.2.2.2.2.2.2.1
lemma vsmax_nonneg (hp : p.Admissible) : 0 ≤ p.VSmax := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma vjmax_nonneg (hp : p.Admissible) : 0 ≤ p.VJmax := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma eps_nonneg (hp : p.Admissible) : 0 ≤ p.eps := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma eps_le_one (hp : p.Admissible) : p.eps ≤ 1 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma rW_nonneg (hp : p.Admissible) (m : Fin p.NW) : 0 ≤ p.rW m :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 m

end AerialCovertParams.Admissible

/-- Duration of each discrete time slot, $\delta_t = T_0 / N_t$. -/
noncomputable def deltaT (p : AerialCovertParams) : ℝ := p.T0 / p.Nt
lemma deltaT_def (p : AerialCovertParams) : deltaT p = p.T0 / p.Nt := rfl

/-- Positivity of the slot duration $\delta_t$ under parameter admissibility. -/
theorem deltaT_pos {p : AerialCovertParams} (hp : p.Admissible) : 0 < deltaT p :=
  div_pos hp.t0_pos (Nat.cast_pos.mpr hp.nt_pos)

/-- Constructs a planar point in `EuclideanSpace ℝ (Fin 2)` from Cartesian coordinates `(x, y)`. -/
def euclideanTwo_vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
lemma euclideanTwo_vec2_def (x y : ℝ) : euclideanTwo_vec2 x y = WithLp.toLp 2 ![x, y] := rfl

@[simp, grind =]
lemma euclideanTwo_vec2_apply_zero (x y : ℝ) : euclideanTwo_vec2 x y 0 = x := rfl
@[simp, grind =]
lemma euclideanTwo_vec2_apply_one (x y : ℝ) : euclideanTwo_vec2 x y 1 = y := rfl

/-- Squared Euclidean norm in `EuclideanSpace ℝ (Fin 2)` in terms of Cartesian coordinates. -/
theorem norm_sq_euclideanTwo (q : EuclideanSpace ℝ (Fin 2)) :
    ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean distance in `EuclideanSpace ℝ (Fin 2)` in terms of coordinates. -/
theorem norm_sq_euclideanTwo_sub (q₁ q₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖q₁ - q₂‖ ^ 2 = (q₁ 0 - q₂ 0) ^ 2 + (q₁ 1 - q₂ 1) ^ 2 := by
  rw [norm_sq_euclideanTwo]; rfl

/-- Real inner product in `EuclideanSpace ℝ (Fin 2)` in terms of Cartesian coordinates. -/
theorem inner_euclideanTwo (q₁ q₂ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ q₁ q₂ = q₁ 0 * q₂ 0 + q₁ 1 * q₂ 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-! ### Line-of-Sight A2G Channels and Multi-Antenna Vectors -/

/-- Free-space LoS air-to-ground channel amplitude coefficient
$\sqrt{\rho_0 / (\|q_{\mathrm{UAV}} - q_{\mathrm{Node}}\|^2 + H^2)}$. -/
noncomputable def losLinkGain (rho0 H : ℝ) (qUAV qNode : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (rho0 / (‖qUAV - qNode‖ ^ 2 + H ^ 2))
lemma losLinkGain_def (rho0 H : ℝ) (qUAV qNode : EuclideanSpace ℝ (Fin 2)) :
    losLinkGain rho0 H qUAV qNode = Real.sqrt (rho0 / (‖qUAV - qNode‖ ^ 2 + H ^ 2)) := rfl

/-- Free-space LoS air-to-ground channel power gain
$\rho_0 / (\|q_{\mathrm{UAV}} - q_{\mathrm{Node}}\|^2 + H^2)$. -/
noncomputable def losChannelPower (rho0 H : ℝ) (qUAV qNode : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  rho0 / (‖qUAV - qNode‖ ^ 2 + H ^ 2)
lemma losChannelPower_def (rho0 H : ℝ) (qUAV qNode : EuclideanSpace ℝ (Fin 2)) :
    losChannelPower rho0 H qUAV qNode = rho0 / (‖qUAV - qNode‖ ^ 2 + H ^ 2) := rfl

/-- Squaring `losLinkGain` recovers `losChannelPower` whenever `0 ≤ rho0`. -/
theorem losLinkGain_sq {rho0 : ℝ} (hrho : 0 ≤ rho0) (H : ℝ)
    (qUAV qNode : EuclideanSpace ℝ (Fin 2)) :
    (losLinkGain rho0 H qUAV qNode) ^ 2 = losChannelPower rho0 H qUAV qNode := by
  rw [losLinkGain_def, losChannelPower_def, Real.sq_sqrt]; positivity

/-- Strict positivity of `losChannelPower` for positive reference gain and nonzero altitude. -/
theorem losChannelPower_pos {rho0 H : ℝ} (hrho : 0 < rho0) (hH : H ≠ 0)
    (qUAV qNode : EuclideanSpace ℝ (Fin 2)) :
    0 < losChannelPower rho0 H qUAV qNode := by
  rw [losChannelPower_def]
  have hden : 0 < ‖qUAV - qNode‖ ^ 2 + H ^ 2 := by
    have hH2 : 0 < H ^ 2 := sq_pos_of_ne_zero hH; linarith [sq_nonneg ‖qUAV - qNode‖]
  exact div_pos hrho hden

/-- Strict positivity of `losLinkGain` for positive reference gain and nonzero altitude. -/
theorem losLinkGain_pos {rho0 H : ℝ} (hrho : 0 < rho0) (hH : H ≠ 0)
    (qUAV qNode : EuclideanSpace ℝ (Fin 2)) :
    0 < losLinkGain rho0 H qUAV qNode := by
  rw [losLinkGain_def]
  exact Real.sqrt_pos.mpr (losChannelPower_pos hrho hH qUAV qNode)

/-- Overhead altitude upper bound `losChannelPower ≤ rho0 / H ^ 2`. -/
theorem losChannelPower_le_div_sq {rho0 H : ℝ} (hrho : 0 ≤ rho0) (hH : H ≠ 0)
    (qUAV qNode : EuclideanSpace ℝ (Fin 2)) :
    losChannelPower rho0 H qUAV qNode ≤ rho0 / H ^ 2 := by
  rw [losChannelPower_def]
  exact div_le_div_of_nonneg_left hrho (sq_pos_of_ne_zero hH)
    (le_add_of_nonneg_left (sq_nonneg ‖qUAV - qNode‖))

/-- LoS channel coefficient from source UAV `S` at `qS` to legitimate user `k`. -/
noncomputable def hSU (p : AerialCovertParams) (k : Fin p.NU)
    (qS : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  losLinkGain p.rho0 p.HS qS (p.qU k)
lemma hSU_def (p : AerialCovertParams) (k : Fin p.NU) (qS : EuclideanSpace ℝ (Fin 2)) :
    hSU p k qS = losLinkGain p.rho0 p.HS qS (p.qU k) := rfl

/-- LoS channel coefficient from source UAV `S` at `qS` to a warden at `qW`. -/
noncomputable def hSW (p : AerialCovertParams) (qW qS : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  losLinkGain p.rho0 p.HS qS qW
lemma hSW_def (p : AerialCovertParams) (qW qS : EuclideanSpace ℝ (Fin 2)) :
    hSW p qW qS = losLinkGain p.rho0 p.HS qS qW := rfl

/-- LoS channel coefficient from jammer UAV `J` at `qJ` to legitimate user `k`. -/
noncomputable def hJU (p : AerialCovertParams) (k : Fin p.NU)
    (qJ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  losLinkGain p.rho0 p.HJ qJ (p.qU k)
lemma hJU_def (p : AerialCovertParams) (k : Fin p.NU) (qJ : EuclideanSpace ℝ (Fin 2)) :
    hJU p k qJ = losLinkGain p.rho0 p.HJ qJ (p.qU k) := rfl

/-- LoS channel coefficient from jammer UAV `J` at `qJ` to a warden at `qW`. -/
noncomputable def hJW (p : AerialCovertParams) (qW qJ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  losLinkGain p.rho0 p.HJ qJ qW
lemma hJW_def (p : AerialCovertParams) (qW qJ : EuclideanSpace ℝ (Fin 2)) :
    hJW p qW qJ = losLinkGain p.rho0 p.HJ qJ qW := rfl

/-- Squared source-to-user LoS link gain equals `losChannelPower`. -/
theorem hSU_sq {p : AerialCovertParams} (hp : p.Admissible) (k : Fin p.NU)
    (qS : EuclideanSpace ℝ (Fin 2)) : (hSU p k qS) ^ 2 = losChannelPower p.rho0 p.HS qS (p.qU k) :=
  losLinkGain_sq hp.rho0_pos.le p.HS qS (p.qU k)
/-- Squared source-to-warden LoS link gain equals `losChannelPower`. -/
theorem hSW_sq {p : AerialCovertParams} (hp : p.Admissible) (qW qS : EuclideanSpace ℝ (Fin 2)) :
    (hSW p qW qS) ^ 2 = losChannelPower p.rho0 p.HS qS qW :=
  losLinkGain_sq hp.rho0_pos.le p.HS qS qW
/-- Squared jammer-to-user LoS link gain equals `losChannelPower`. -/
theorem hJU_sq {p : AerialCovertParams} (hp : p.Admissible) (k : Fin p.NU)
    (qJ : EuclideanSpace ℝ (Fin 2)) : (hJU p k qJ) ^ 2 = losChannelPower p.rho0 p.HJ qJ (p.qU k) :=
  losLinkGain_sq hp.rho0_pos.le p.HJ qJ (p.qU k)
/-- Squared jammer-to-warden LoS link gain equals `losChannelPower`. -/
theorem hJW_sq {p : AerialCovertParams} (hp : p.Admissible) (qW qJ : EuclideanSpace ℝ (Fin 2)) :
    (hJW p qW qJ) ^ 2 = losChannelPower p.rho0 p.HJ qJ qW :=
  losLinkGain_sq hp.rho0_pos.le p.HJ qJ qW

/-- Strict positivity of `hSU` under parameter admissibility. -/
theorem hSU_pos {p : AerialCovertParams} (hp : p.Admissible) (k : Fin p.NU)
    (qS : EuclideanSpace ℝ (Fin 2)) : 0 < hSU p k qS :=
  losLinkGain_pos hp.rho0_pos hp.hs_pos.ne' qS (p.qU k)
/-- Strict positivity of `hSW` under parameter admissibility. -/
theorem hSW_pos {p : AerialCovertParams} (hp : p.Admissible) (qW qS : EuclideanSpace ℝ (Fin 2)) :
    0 < hSW p qW qS :=
  losLinkGain_pos hp.rho0_pos hp.hs_pos.ne' qS qW
/-- Strict positivity of `hJU` under parameter admissibility. -/
theorem hJU_pos {p : AerialCovertParams} (hp : p.Admissible) (k : Fin p.NU)
    (qJ : EuclideanSpace ℝ (Fin 2)) : 0 < hJU p k qJ :=
  losLinkGain_pos hp.rho0_pos hp.hj_pos.ne' qJ (p.qU k)
/-- Strict positivity of `hJW` under parameter admissibility. -/
theorem hJW_pos {p : AerialCovertParams} (hp : p.Admissible) (qW qJ : EuclideanSpace ℝ (Fin 2)) :
    0 < hJW p qW qJ :=
  losLinkGain_pos hp.rho0_pos hp.hj_pos.ne' qJ qW

/-- $K$-antenna LoS channel vector from source UAV `S` at `qS` to a warden at `qW`. -/
noncomputable def hSWVec (p : AerialCovertParams) (qW qS : EuclideanSpace ℝ (Fin 2)) :
    Fin p.K → ℝ :=
  fun _ ↦ hSW p qW qS
lemma hSWVec_def (p : AerialCovertParams) (qW qS : EuclideanSpace ℝ (Fin 2)) :
    hSWVec p qW qS = fun _ ↦ hSW p qW qS := rfl
@[simp, grind =]
lemma hSWVec_apply (p : AerialCovertParams) (qW qS : EuclideanSpace ℝ (Fin 2)) (i : Fin p.K) :
    hSWVec p qW qS i = hSW p qW qS := rfl

/-- $K$-antenna LoS channel vector from jammer UAV `J` at `qJ` to a warden at `qW`. -/
noncomputable def hJWVec (p : AerialCovertParams) (qW qJ : EuclideanSpace ℝ (Fin 2)) :
    Fin p.K → ℝ :=
  fun _ ↦ hJW p qW qJ
lemma hJWVec_def (p : AerialCovertParams) (qW qJ : EuclideanSpace ℝ (Fin 2)) :
    hJWVec p qW qJ = fun _ ↦ hJW p qW qJ := rfl
@[simp, grind =]
lemma hJWVec_apply (p : AerialCovertParams) (qW qJ : EuclideanSpace ℝ (Fin 2)) (i : Fin p.K) :
    hJWVec p qW qJ i = hJW p qW qJ := rfl

/-- Squared Euclidean norm identity for the $K$-antenna source-to-warden LoS vector. -/
theorem sum_sq_hSWVec (p : AerialCovertParams) (qW qS : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin p.K, (hSWVec p qW qS i) ^ 2 = (p.K : ℝ) * (hSW p qW qS) ^ 2 := by
  simp [hSWVec_apply]
/-- Squared Euclidean norm identity for the $K$-antenna jammer-to-warden LoS vector. -/
theorem sum_sq_hJWVec (p : AerialCovertParams) (qW qJ : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin p.K, (hJWVec p qW qJ i) ^ 2 = (p.K : ℝ) * (hJW p qW qJ) ^ 2 := by
  simp [hJWVec_apply]

/-! ### Warden Location Uncertainty Disks and Worst-Case Channel Bounds -/

/-- Closed planar disk of radius `r` centered at `qHat` capturing warden location uncertainty. -/
def wardenUncertaintyDisk (qHat : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | ‖q - qHat‖ ^ 2 ≤ r ^ 2}
lemma wardenUncertaintyDisk_def (qHat : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    wardenUncertaintyDisk qHat r = {q | ‖q - qHat‖ ^ 2 ≤ r ^ 2} := rfl
@[simp, grind =]
lemma mem_wardenUncertaintyDisk_iff (qHat q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    q ∈ wardenUncertaintyDisk qHat r ↔ ‖q - qHat‖ ^ 2 ≤ r ^ 2 := Iff.rfl

/-- Additive offset characterization `q = qHat + dq` with `‖dq‖ ^ 2 ≤ r ^ 2` for disk membership. -/
theorem mem_wardenUncertaintyDisk_iff_exists_offset (qHat q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    q ∈ wardenUncertaintyDisk qHat r ↔ ∃ dq, q = qHat + dq ∧ ‖dq‖ ^ 2 ≤ r ^ 2 := by
  constructor
  · intro hq; exact ⟨q - qHat, (add_sub_cancel qHat q).symm, hq⟩
  · rintro ⟨dq, rfl, hdq⟩; simpa [wardenUncertaintyDisk_def] using hdq

/-- The nominal center belongs to `wardenUncertaintyDisk qHat r` whenever `0 ≤ r`. -/
theorem center_mem_wardenUncertaintyDisk (qHat : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    qHat ∈ wardenUncertaintyDisk qHat r := by
  rw [mem_wardenUncertaintyDisk_iff]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using hr) 2

/-- For nonnegative `r`, `wardenUncertaintyDisk qHat r` coincides with `Metric.closedBall`. -/
theorem wardenUncertaintyDisk_eq_closedBall (qHat : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) :
    wardenUncertaintyDisk qHat r = Metric.closedBall qHat r := by
  ext q
  simp only [mem_wardenUncertaintyDisk_iff, Metric.mem_closedBall, dist_eq_norm]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (q - qHat)],
    fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2⟩

private lemma wardenUncertaintyDisk_eq_closedBall_abs (qHat : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    wardenUncertaintyDisk qHat r = Metric.closedBall qHat |r| := by
  ext q
  simp only [mem_wardenUncertaintyDisk_iff, Metric.mem_closedBall, dist_eq_norm, sq_le_sq, abs_norm]

/-- Every warden location uncertainty disk is convex over `ℝ`. -/
theorem convex_wardenUncertaintyDisk (qHat : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Convex ℝ (wardenUncertaintyDisk qHat r) := by
  rw [wardenUncertaintyDisk_eq_closedBall_abs]; exact convex_closedBall qHat |r|
/-- Every warden location uncertainty disk is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_wardenUncertaintyDisk (qHat : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    IsCompact (wardenUncertaintyDisk qHat r) := by
  rw [wardenUncertaintyDisk_eq_closedBall_abs]; exact isCompact_closedBall (x := qHat) (r := |r|)

private lemma norm_sub_center_le_of_mem_disk {p : AerialCovertParams} {m : Fin p.NW}
    (hr : 0 ≤ p.rW m) {qW : EuclideanSpace ℝ (Fin 2)}
    (hqW : qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m)) :
    ‖qW - p.qWHat m‖ ≤ p.rW m := by
  rw [wardenUncertaintyDisk_eq_closedBall (p.qWHat m) hr,
    Metric.mem_closedBall, dist_eq_norm] at hqW
  exact hqW

/-- Triangle-inequality upper bound on jammer-to-warden distance over the uncertainty disk. -/
theorem norm_sub_le_add_radius {p : AerialCovertParams} {m : Fin p.NW}
    (hr : 0 ≤ p.rW m) {qJ qW : EuclideanSpace ℝ (Fin 2)}
    (hqW : qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m)) :
    ‖qJ - qW‖ ≤ ‖qJ - p.qWHat m‖ + p.rW m := by
  have herr : ‖qW - p.qWHat m‖ ≤ p.rW m := norm_sub_center_le_of_mem_disk hr hqW
  calc
    ‖qJ - qW‖ = ‖(qJ - p.qWHat m) - (qW - p.qWHat m)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖qJ - p.qWHat m‖ + ‖qW - p.qWHat m‖ := norm_sub_le _ _
    _ ≤ ‖qJ - p.qWHat m‖ + p.rW m := by linarith

/-- Reverse-triangle lower bound on source-to-warden distance over the uncertainty disk. -/
theorem sub_radius_le_norm {p : AerialCovertParams} {m : Fin p.NW}
    (hr : 0 ≤ p.rW m) {qS qW : EuclideanSpace ℝ (Fin 2)}
    (hqW : qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m)) :
    max 0 (‖qS - p.qWHat m‖ - p.rW m) ≤ ‖qS - qW‖ := by
  refine max_le (norm_nonneg _) ?_
  have herr : ‖qW - p.qWHat m‖ ≤ p.rW m := norm_sub_center_le_of_mem_disk hr hqW
  have htri : ‖qS - p.qWHat m‖ ≤ ‖qS - qW‖ + ‖qW - p.qWHat m‖ := by
    calc
      ‖qS - p.qWHat m‖ = ‖(qS - qW) + (qW - p.qWHat m)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖qS - qW‖ + ‖qW - p.qWHat m‖ := norm_add_le _ _
  linarith

private lemma losChannelPower_antitone_dist {rho0 H d₁ d₂ : ℝ} (hrho : 0 ≤ rho0) (hH : 0 < H)
    (hd₁ : 0 ≤ d₁) (hd : d₁ ≤ d₂) :
    rho0 / (d₂ ^ 2 + H ^ 2) ≤ rho0 / (d₁ ^ 2 + H ^ 2) := by
  have hsq : d₁ ^ 2 ≤ d₂ ^ 2 := pow_le_pow_left₀ hd₁ hd 2
  have hden_pos : 0 < d₁ ^ 2 + H ^ 2 := by linarith [sq_pos_of_pos hH, sq_nonneg d₁]
  exact div_le_div_of_nonneg_left hrho hden_pos (by linarith)

/-- Worst-case lower bound on jammer-to-warden channel power gain over the uncertainty disk. -/
theorem losChannelPower_ge_of_mem_disk {p : AerialCovertParams} (hp : p.Admissible)
    {m : Fin p.NW} {qJ qW : EuclideanSpace ℝ (Fin 2)}
    (hqW : qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m)) :
    p.rho0 / ((‖qJ - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2) ≤ (hJW p qW qJ) ^ 2 := by
  rw [hJW_sq hp, losChannelPower_def]
  exact losChannelPower_antitone_dist hp.rho0_pos.le hp.hj_pos (norm_nonneg _)
    (norm_sub_le_add_radius (hp.rW_nonneg m) hqW)

/-- Worst-case upper bound on source-to-warden channel power gain over the uncertainty disk. -/
theorem losChannelPower_le_of_mem_disk {p : AerialCovertParams} (hp : p.Admissible)
    {m : Fin p.NW} {qS qW : EuclideanSpace ℝ (Fin 2)}
    (hqW : qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m)) :
    (hSW p qW qS) ^ 2 ≤
      p.rho0 / ((max 0 (‖qS - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2) := by
  rw [hSW_sq hp, losChannelPower_def]
  exact losChannelPower_antitone_dist hp.rho0_pos.le hp.hs_pos (le_max_left _ _)
    (sub_radius_le_norm (hp.rW_nonneg m) hqW)

/-! ### Control Plans, Covert Rates, Warden SINRs, and Problem Formulation -/

/-- Joint transmit power and dual-UAV trajectory schedule across `Nt` discrete time slots. -/
@[ext]
structure UavControlPlan (p : AerialCovertParams) where
  /-- Source UAV transmit power allocation across slots (in watts). -/
  PS : Fin p.Nt → ℝ
  /-- Source UAV horizontal trajectory waypoints across slots. -/
  qS : Fin p.Nt → EuclideanSpace ℝ (Fin 2)
  /-- Jammer UAV horizontal trajectory waypoints across slots. -/
  qJ : Fin p.Nt → EuclideanSpace ℝ (Fin 2)

/-- Effective SNR at legitimate user `k` in slot `n` after jamming cancellation. -/
noncomputable def userSnr (p : AerialCovertParams) (plan : UavControlPlan p)
    (k : Fin p.NU) (n : Fin p.Nt) : ℝ :=
  (plan.PS n / p.sigmaSq) * (hSU p k (plan.qS n)) ^ 2
lemma userSnr_def (p : AerialCovertParams) (plan : UavControlPlan p)
    (k : Fin p.NU) (n : Fin p.Nt) :
    userSnr p plan k n = (plan.PS n / p.sigmaSq) * (hSU p k (plan.qS n)) ^ 2 := rfl

/-- Achievable covert communication rate (in bps/Hz) for user `k` in slot `n`. -/
noncomputable def slotCovertRate (p : AerialCovertParams) (plan : UavControlPlan p)
    (k : Fin p.NU) (n : Fin p.Nt) : ℝ :=
  Real.logb 2 (1 + userSnr p plan k n)
lemma slotCovertRate_def (p : AerialCovertParams) (plan : UavControlPlan p)
    (k : Fin p.NU) (n : Fin p.Nt) :
    slotCovertRate p plan k n = Real.logb 2 (1 + userSnr p plan k n) := rfl
/-- Time-averaged achievable covert rate of user `k` over all `Nt` slots. -/
noncomputable def avgCovertRate (p : AerialCovertParams) (plan : UavControlPlan p)
    (k : Fin p.NU) : ℝ :=
  (1 / (p.Nt : ℝ)) * ∑ n : Fin p.Nt, slotCovertRate p plan k n
lemma avgCovertRate_def (p : AerialCovertParams) (plan : UavControlPlan p) (k : Fin p.NU) :
    avgCovertRate p plan k = (1 / (p.Nt : ℝ)) * ∑ n : Fin p.Nt, slotCovertRate p plan k n := rfl
/-- Minimum time-averaged covert rate across all legitimate ground users. -/
noncomputable def minAvgCovertRate (p : AerialCovertParams) (hNU : 0 < p.NU)
    (plan : UavControlPlan p) : ℝ :=
  Finset.inf' Finset.univ ⟨⟨0, hNU⟩, Finset.mem_univ _⟩ (avgCovertRate p plan)
lemma minAvgCovertRate_def (p : AerialCovertParams) (hNU : 0 < p.NU) (plan : UavControlPlan p) :
    minAvgCovertRate p hNU plan =
      Finset.inf' Finset.univ ⟨⟨0, hNU⟩, Finset.mem_univ _⟩ (avgCovertRate p plan) := rfl

/-- The minimum average covert rate is bounded above by every user's average covert rate. -/
theorem minAvgCovertRate_le (p : AerialCovertParams) (hNU : 0 < p.NU)
    (plan : UavControlPlan p) (k : Fin p.NU) :
    minAvgCovertRate p hNU plan ≤ avgCovertRate p plan k :=
  Finset.inf'_le (f := avgCovertRate p plan) (Finset.mem_univ k)
/-- Universal lower-bound characterization for `minAvgCovertRate`. -/
theorem le_minAvgCovertRate_iff (p : AerialCovertParams) (hNU : 0 < p.NU)
    (plan : UavControlPlan p) (r : ℝ) :
    r ≤ minAvgCovertRate p hNU plan ↔ ∀ k : Fin p.NU, r ≤ avgCovertRate p plan k := by
  rw [minAvgCovertRate_def]
  exact ⟨fun h k ↦ (Finset.inf'_le (f := avgCovertRate p plan) (Finset.mem_univ k)).trans' h,
    fun h ↦ Finset.le_inf' _ _ fun k _ ↦ h k⟩

/-- Nonnegativity of `slotCovertRate` for nonnegative transmit power under admissibility. -/
theorem slotCovertRate_nonneg {p : AerialCovertParams} (hp : p.Admissible)
    {plan : UavControlPlan p} {n : Fin p.Nt} (hPS : 0 ≤ plan.PS n) (k : Fin p.NU) :
    0 ≤ slotCovertRate p plan k n := by
  rw [slotCovertRate_def, userSnr_def]
  refine Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ?_
  have hsnr : 0 ≤ (plan.PS n / p.sigmaSq) * (hSU p k (plan.qS n)) ^ 2 :=
    mul_nonneg (div_nonneg hPS hp.sigmaSq_pos.le) (sq_nonneg _)
  linarith
/-- Nonnegativity of `avgCovertRate` for nonnegative transmit power schedules. -/
theorem avgCovertRate_nonneg {p : AerialCovertParams} (hp : p.Admissible)
    {plan : UavControlPlan p} (hPS : ∀ n, 0 ≤ plan.PS n) (k : Fin p.NU) :
    0 ≤ avgCovertRate p plan k := by
  rw [avgCovertRate_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ slotCovertRate_nonneg hp (hPS n) k)
/-- Nonnegativity of `minAvgCovertRate` for nonnegative transmit power schedules. -/
theorem minAvgCovertRate_nonneg {p : AerialCovertParams} (hp : p.Admissible)
    {plan : UavControlPlan p} (hPS : ∀ n, 0 ≤ plan.PS n) :
    0 ≤ minAvgCovertRate p hp.nu_pos plan :=
  (le_minAvgCovertRate_iff p hp.nu_pos plan 0).mpr fun k ↦ avgCovertRate_nonneg hp hPS k

/-- Received SINR at a single-antenna warden located at `qW` in slot `n`. -/
noncomputable def singleAntennaWardenSinr (p : AerialCovertParams) (plan : UavControlPlan p)
    (qW : EuclideanSpace ℝ (Fin 2)) (n : Fin p.Nt) : ℝ :=
  (plan.PS n * (hSW p qW (plan.qS n)) ^ 2) / (p.PJ * (hJW p qW (plan.qJ n)) ^ 2 + p.sigmaSq)
lemma singleAntennaWardenSinr_def (p : AerialCovertParams) (plan : UavControlPlan p)
    (qW : EuclideanSpace ℝ (Fin 2)) (n : Fin p.Nt) :
    singleAntennaWardenSinr p plan qW n =
      (plan.PS n * (hSW p qW (plan.qS n)) ^ 2) /
        (p.PJ * (hJW p qW (plan.qJ n)) ^ 2 + p.sigmaSq) := rfl
/-- Effective SINR parameter $\gamma_{m,2}(n)$ for a $K$-antenna warden located at `qW`. -/
noncomputable def multiAntennaWardenSinr (p : AerialCovertParams) (plan : UavControlPlan p)
    (qW : EuclideanSpace ℝ (Fin 2)) (n : Fin p.Nt) : ℝ :=
  (plan.PS n * ∑ i : Fin p.K, (hSWVec p qW (plan.qS n) i) ^ 2) /
    (p.sigmaSq + p.PJ * ∑ i : Fin p.K, (hJWVec p qW (plan.qJ n) i) ^ 2)
lemma multiAntennaWardenSinr_def (p : AerialCovertParams) (plan : UavControlPlan p)
    (qW : EuclideanSpace ℝ (Fin 2)) (n : Fin p.Nt) :
    multiAntennaWardenSinr p plan qW n =
      (plan.PS n * ∑ i : Fin p.K, (hSWVec p qW (plan.qS n) i) ^ 2) /
        (p.sigmaSq + p.PJ * ∑ i : Fin p.K, (hJWVec p qW (plan.qJ n) i) ^ 2) := rfl

/-- Exact scalar reduction of `multiAntennaWardenSinr` using the $K$-antenna array gain. -/
theorem multiAntennaWardenSinr_eq (p : AerialCovertParams) (plan : UavControlPlan p)
    (qW : EuclideanSpace ℝ (Fin 2)) (n : Fin p.Nt) :
    multiAntennaWardenSinr p plan qW n =
      ((p.K : ℝ) * plan.PS n * (hSW p qW (plan.qS n)) ^ 2) /
        (p.sigmaSq + (p.K : ℝ) * p.PJ * (hJW p qW (plan.qJ n)) ^ 2) := by
  rw [multiAntennaWardenSinr_def, sum_sq_hSWVec, sum_sq_hJWVec]; ring_nf

/-- When jamming power vanishes (`p.PJ = 0`), `multiAntennaWardenSinr` equals `K` times
`singleAntennaWardenSinr`. -/
theorem multiAntennaWardenSinr_eq_of_pj_eq_zero {p : AerialCovertParams} (hPJ : p.PJ = 0)
    (plan : UavControlPlan p) (qW : EuclideanSpace ℝ (Fin 2)) (n : Fin p.Nt) :
    multiAntennaWardenSinr p plan qW n = (p.K : ℝ) * singleAntennaWardenSinr p plan qW n := by
  rw [multiAntennaWardenSinr_eq, singleAntennaWardenSinr_def, hPJ]; ring

private lemma single_warden_denom_pos {p : AerialCovertParams} (hp : p.Admissible) (x : ℝ) :
    0 < p.PJ * x ^ 2 + p.sigmaSq := by
  have h1 : 0 ≤ p.PJ * x ^ 2 := mul_nonneg hp.pj_nonneg (sq_nonneg x)
  linarith [hp.sigmaSq_pos]

/-- Multi-antenna warden SINR dominates single-antenna warden SINR when `1 ≤ K`. -/
theorem singleAntennaWardenSinr_le_multiAntennaWardenSinr {p : AerialCovertParams}
    (hp : p.Admissible) {plan : UavControlPlan p} {n : Fin p.Nt} (hPS : 0 ≤ plan.PS n)
    (qW : EuclideanSpace ℝ (Fin 2)) :
    singleAntennaWardenSinr p plan qW n ≤ multiAntennaWardenSinr p plan qW n := by
  rw [singleAntennaWardenSinr_def, multiAntennaWardenSinr_eq]
  have hK : (1 : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast hp.one_le_k
  have hd1 := single_warden_denom_pos hp (hJW p qW (plan.qJ n))
  have hd2 : 0 < p.sigmaSq + (p.K : ℝ) * p.PJ * (hJW p qW (plan.qJ n)) ^ 2 := by
    have h1 : 0 ≤ (p.K : ℝ) * p.PJ * (hJW p qW (plan.qJ n)) ^ 2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.pj_nonneg) (sq_nonneg _)
    linarith [hp.sigmaSq_pos]
  rw [div_le_div_iff₀ hd1 hd2]
  have hnum : 0 ≤ plan.PS n * (hSW p qW (plan.qS n)) ^ 2 * p.sigmaSq :=
    mul_nonneg (mul_nonneg hPS (sq_nonneg _)) hp.sigmaSq_pos.le
  nlinarith

/-- Multi-antenna warden SINR is bounded above by `K` times single-antenna warden SINR. -/
theorem multiAntennaWardenSinr_le_K_mul_single {p : AerialCovertParams}
    (hp : p.Admissible) {plan : UavControlPlan p} {n : Fin p.Nt} (hPS : 0 ≤ plan.PS n)
    (qW : EuclideanSpace ℝ (Fin 2)) :
    multiAntennaWardenSinr p plan qW n ≤ (p.K : ℝ) * singleAntennaWardenSinr p plan qW n := by
  rw [multiAntennaWardenSinr_eq, singleAntennaWardenSinr_def, mul_div_assoc']
  have hK : (1 : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast hp.one_le_k
  have hnum : 0 ≤ (p.K : ℝ) * plan.PS n * (hSW p qW (plan.qS n)) ^ 2 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hPS) (sq_nonneg _)
  have hle : p.PJ * (hJW p qW (plan.qJ n)) ^ 2 + p.sigmaSq ≤
      p.sigmaSq + (p.K : ℝ) * p.PJ * (hJW p qW (plan.qJ n)) ^ 2 := by
    have h1 : 0 ≤ p.PJ * (hJW p qW (plan.qJ n)) ^ 2 := mul_nonneg hp.pj_nonneg (sq_nonneg _)
    nlinarith
  have heq : (p.K : ℝ) * (plan.PS n * (hSW p qW (plan.qS n)) ^ 2) =
      (p.K : ℝ) * plan.PS n * (hSW p qW (plan.qS n)) ^ 2 := by ring
  rw [heq]
  exact div_le_div_of_nonneg_left hnum (single_warden_denom_pos hp _) hle

private lemma div_channel_le_div_channel {a b c x x' y y' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hx0 : 0 ≤ x') (hy0 : 0 ≤ y')
    (hx : x ≤ x') (hy : y' ≤ y) :
    (a * x) / (b * y + c) ≤ (a * x') / (b * y' + c) := by
  have hden_pos : 0 < b * y' + c := by linarith [mul_nonneg hb hy0]
  have hden_le : b * y' + c ≤ b * y + c := by linarith [mul_le_mul_of_nonneg_left hy hb]
  exact div_le_div₀ (mul_nonneg ha hx0) (mul_le_mul_of_nonneg_left hx ha) hden_pos hden_le

/-- Worst-case upper bound on `singleAntennaWardenSinr` over warden `m`'s uncertainty disk. -/
theorem singleAntennaWardenSinr_le_worstCase {p : AerialCovertParams} (hp : p.Admissible)
    {plan : UavControlPlan p} {n : Fin p.Nt} (hPS : 0 ≤ plan.PS n) {m : Fin p.NW}
    {qW : EuclideanSpace ℝ (Fin 2)} (hqW : qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m)) :
    singleAntennaWardenSinr p plan qW n ≤
      (plan.PS n * (p.rho0 / ((max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2))) /
        (p.PJ * (p.rho0 / ((‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2)) + p.sigmaSq) := by
  rw [singleAntennaWardenSinr_def]
  exact div_channel_le_div_channel hPS hp.pj_nonneg hp.sigmaSq_pos
    (div_nonneg hp.rho0_pos.le (by positivity)) (div_nonneg hp.rho0_pos.le (by positivity))
    (losChannelPower_le_of_mem_disk hp hqW)
    (losChannelPower_ge_of_mem_disk hp (qJ := plan.qJ n) hqW)

/-- Worst-case upper bound on `multiAntennaWardenSinr` over warden `m`'s uncertainty disk. -/
theorem multiAntennaWardenSinr_le_worstCase {p : AerialCovertParams} (hp : p.Admissible)
    {plan : UavControlPlan p} {n : Fin p.Nt} (hPS : 0 ≤ plan.PS n) {m : Fin p.NW}
    {qW : EuclideanSpace ℝ (Fin 2)} (hqW : qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m)) :
    multiAntennaWardenSinr p plan qW n ≤
      ((p.K : ℝ) * plan.PS n *
          (p.rho0 / ((max 0 (‖plan.qS n - p.qWHat m‖ - p.rW m)) ^ 2 + p.HS ^ 2))) /
        (p.sigmaSq + (p.K : ℝ) * p.PJ *
          (p.rho0 / ((‖plan.qJ n - p.qWHat m‖ + p.rW m) ^ 2 + p.HJ ^ 2))) := by
  rw [multiAntennaWardenSinr_eq, add_comm p.sigmaSq, add_comm p.sigmaSq]
  exact div_channel_le_div_channel (mul_nonneg (Nat.cast_nonneg _) hPS)
    (mul_nonneg (Nat.cast_nonneg _) hp.pj_nonneg) hp.sigmaSq_pos
    (div_nonneg hp.rho0_pos.le (by positivity)) (div_nonneg hp.rho0_pos.le (by positivity))
    (losChannelPower_le_of_mem_disk hp hqW)
    (losChannelPower_ge_of_mem_disk hp (qJ := plan.qJ n) hqW)

/-- Transmit power budget, boundary waypoint, and maximum slot-velocity constraints for `plan`. -/
def TrajectoryAndPowerValid (p : AerialCovertParams) (plan : UavControlPlan p) : Prop :=
  (∀ n, 0 ≤ plan.PS n ∧ plan.PS n ≤ p.Pmax) ∧
  (∀ hNt : 0 < p.Nt, plan.qS ⟨0, hNt⟩ = p.qSI ∧
    plan.qS ⟨p.Nt - 1, Nat.sub_lt hNt zero_lt_one⟩ = p.qSF) ∧
  (∀ hNt : 0 < p.Nt, plan.qJ ⟨0, hNt⟩ = p.qJI ∧
    plan.qJ ⟨p.Nt - 1, Nat.sub_lt hNt zero_lt_one⟩ = p.qJF) ∧
  (∀ (n : ℕ) (hn : n + 1 < p.Nt),
    ‖plan.qS ⟨n + 1, hn⟩ - plan.qS ⟨n, Nat.lt_of_succ_lt hn⟩‖ ≤ p.VSmax * deltaT p) ∧
  (∀ (n : ℕ) (hn : n + 1 < p.Nt),
    ‖plan.qJ ⟨n + 1, hn⟩ - plan.qJ ⟨n, Nat.lt_of_succ_lt hn⟩‖ ≤ p.VJmax * deltaT p)
lemma trajectoryAndPowerValid_def (p : AerialCovertParams) (plan : UavControlPlan p) :
    TrajectoryAndPowerValid p plan ↔
      (∀ n, 0 ≤ plan.PS n ∧ plan.PS n ≤ p.Pmax) ∧
      (∀ hNt : 0 < p.Nt, plan.qS ⟨0, hNt⟩ = p.qSI ∧
        plan.qS ⟨p.Nt - 1, Nat.sub_lt hNt zero_lt_one⟩ = p.qSF) ∧
      (∀ hNt : 0 < p.Nt, plan.qJ ⟨0, hNt⟩ = p.qJI ∧
        plan.qJ ⟨p.Nt - 1, Nat.sub_lt hNt zero_lt_one⟩ = p.qJF) ∧
      (∀ (n : ℕ) (hn : n + 1 < p.Nt),
        ‖plan.qS ⟨n + 1, hn⟩ - plan.qS ⟨n, Nat.lt_of_succ_lt hn⟩‖ ≤ p.VSmax * deltaT p) ∧
      (∀ (n : ℕ) (hn : n + 1 < p.Nt),
        ‖plan.qJ ⟨n + 1, hn⟩ - plan.qJ ⟨n, Nat.lt_of_succ_lt hn⟩‖ ≤ p.VJmax * deltaT p) := Iff.rfl

/-- Feasibility of `plan` under an exact worst-case DEP lower bound `1 - ε`. -/
def FeasibleExactDepP1 (p : AerialCovertParams)
    (dep : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ)
    (plan : UavControlPlan p) : Prop :=
  TrajectoryAndPowerValid p plan ∧
  ∀ (m : Fin p.NW) (n : Fin p.Nt) (qW : EuclideanSpace ℝ (Fin 2)),
    qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m) → 1 - p.eps ≤ dep plan qW n
lemma feasibleExactDepP1_def (p : AerialCovertParams)
    (dep : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ)
    (plan : UavControlPlan p) :
    FeasibleExactDepP1 p dep plan ↔
      TrajectoryAndPowerValid p plan ∧
      ∀ (m : Fin p.NW) (n : Fin p.Nt) (qW : EuclideanSpace ℝ (Fin 2)),
        qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m) → 1 - p.eps ≤ dep plan qW n := Iff.rfl

/-- Feasibility of `plan` under a worst-case warden SINR upper threshold `gammaMax`. -/
def FeasibleThresholdP1 (p : AerialCovertParams)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ)
    (gammaMax : ℝ) (plan : UavControlPlan p) : Prop :=
  TrajectoryAndPowerValid p plan ∧
  ∀ (m : Fin p.NW) (n : Fin p.Nt) (qW : EuclideanSpace ℝ (Fin 2)),
    qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m) → sinr plan qW n ≤ gammaMax
lemma feasibleThresholdP1_def (p : AerialCovertParams)
    (sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ)
    (gammaMax : ℝ) (plan : UavControlPlan p) :
    FeasibleThresholdP1 p sinr gammaMax plan ↔
      TrajectoryAndPowerValid p plan ∧
      ∀ (m : Fin p.NW) (n : Fin p.Nt) (qW : EuclideanSpace ℝ (Fin 2)),
        qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m) → sinr plan qW n ≤ gammaMax := Iff.rfl

/-- Transfer of SINR-threshold feasibility to exact DEP feasibility when `sinr ≤ gammaMax` implies
`1 - ε ≤ dep` across all uncertainty disks. -/
theorem feasibleExactDepP1_of_feasibleThresholdP1 {p : AerialCovertParams}
    {dep sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ}
    {gammaMax : ℝ} {plan : UavControlPlan p}
    (hThresh : FeasibleThresholdP1 p sinr gammaMax plan)
    (hImp : ∀ (m : Fin p.NW) (n : Fin p.Nt) (qW : EuclideanSpace ℝ (Fin 2)),
      qW ∈ wardenUncertaintyDisk (p.qWHat m) (p.rW m) →
      sinr plan qW n ≤ gammaMax → 1 - p.eps ≤ dep plan qW n) :
    FeasibleExactDepP1 p dep plan :=
  ⟨hThresh.1, fun m n qW hqW ↦ hImp m n qW hqW (hThresh.2 m n qW hqW)⟩

/-! ### Straight-Line Trajectory Constructor and Benchmark Parameters -/

private noncomputable def lerpWaypoint (qI qF : EuclideanSpace ℝ (Fin 2)) (Nt : ℕ)
    (n : Fin Nt) : EuclideanSpace ℝ (Fin 2) :=
  qI + ((n : ℝ) / ((Nt : ℝ) - 1)) • (qF - qI)
private lemma lerpWaypoint_zero (qI qF : EuclideanSpace ℝ (Fin 2)) {Nt : ℕ} (hNt : 0 < Nt) :
    lerpWaypoint qI qF Nt ⟨0, hNt⟩ = qI := by simp [lerpWaypoint]
private lemma lerpWaypoint_last (qI qF : EuclideanSpace ℝ (Fin 2)) {Nt : ℕ} (h2 : 2 ≤ Nt) :
    lerpWaypoint qI qF Nt ⟨Nt - 1, Nat.sub_lt (lt_of_lt_of_le zero_lt_two h2) zero_lt_one⟩ =
      qF := by
  unfold lerpWaypoint
  have h1 : 1 ≤ Nt := le_trans one_le_two h2
  have h2R : (2 : ℝ) ≤ (Nt : ℝ) := by exact_mod_cast h2
  have hne : (Nt : ℝ) - 1 ≠ 0 := by linarith
  simp [Nat.cast_sub h1, div_self hne]
private lemma lerpWaypoint_step_norm (qI qF : EuclideanSpace ℝ (Fin 2)) {Nt : ℕ} (h2 : 2 ≤ Nt)
    (n : ℕ) (hn : n + 1 < Nt) :
    ‖lerpWaypoint qI qF Nt ⟨n + 1, hn⟩ - lerpWaypoint qI qF Nt ⟨n, Nat.lt_of_succ_lt hn⟩‖ =
      ‖qF - qI‖ / ((Nt : ℝ) - 1) := by
  unfold lerpWaypoint
  have h2R : (2 : ℝ) ≤ (Nt : ℝ) := by exact_mod_cast h2
  have hpos : 0 < (Nt : ℝ) - 1 := by linarith
  have hdiff : ((qI + (((n + 1 : ℕ) : ℝ) / ((Nt : ℝ) - 1)) • (qF - qI)) -
      (qI + ((n : ℝ) / ((Nt : ℝ) - 1)) • (qF - qI))) = (1 / ((Nt : ℝ) - 1)) • (qF - qI) := by
    rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; field_simp [hpos.ne']; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos), one_div_mul_eq_div]

/-- Uniform-speed straight-line trajectory plan connecting take-off and landing waypoints for both
UAVs with transmit power schedule `power`. -/
noncomputable def straightLinePlan (p : AerialCovertParams) (power : Fin p.Nt → ℝ) :
    UavControlPlan p where
  PS := power
  qS := fun n ↦ p.qSI + ((n : ℝ) / ((p.Nt : ℝ) - 1)) • (p.qSF - p.qSI)
  qJ := fun n ↦ p.qJI + ((n : ℝ) / ((p.Nt : ℝ) - 1)) • (p.qJF - p.qJI)

@[simp, grind =]
lemma straightLinePlan_ps (p : AerialCovertParams) (power : Fin p.Nt → ℝ) (n : Fin p.Nt) :
    (straightLinePlan p power).PS n = power n := rfl
@[simp, grind =]
lemma straightLinePlan_qS (p : AerialCovertParams) (power : Fin p.Nt → ℝ) (n : Fin p.Nt) :
    (straightLinePlan p power).qS n = p.qSI + ((n : ℝ) / ((p.Nt : ℝ) - 1)) • (p.qSF - p.qSI) :=
  rfl
@[simp, grind =]
lemma straightLinePlan_qJ (p : AerialCovertParams) (power : Fin p.Nt → ℝ) (n : Fin p.Nt) :
    (straightLinePlan p power).qJ n = p.qJI + ((n : ℝ) / ((p.Nt : ℝ) - 1)) • (p.qJF - p.qJI) :=
  rfl

/-- Kinematic and power validity of `straightLinePlan` whenever the total endpoint displacements
are within the straight-line speed budgets. -/
theorem trajectoryAndPowerValid_straightLinePlan {p : AerialCovertParams} (hp : p.Admissible)
    {power : Fin p.Nt → ℝ} (hPow : ∀ n, 0 ≤ power n ∧ power n ≤ p.Pmax)
    (hDistS : ‖p.qSF - p.qSI‖ ≤ ((p.Nt : ℝ) - 1) * p.VSmax * deltaT p)
    (hDistJ : ‖p.qJF - p.qJI‖ ≤ ((p.Nt : ℝ) - 1) * p.VJmax * deltaT p) :
    TrajectoryAndPowerValid p (straightLinePlan p power) := by
  have h2 : 2 ≤ p.Nt := hp.two_le_nt
  have h2R : (2 : ℝ) ≤ (p.Nt : ℝ) := by exact_mod_cast h2
  have hden : 0 < (p.Nt : ℝ) - 1 := by linarith
  refine ⟨hPow, fun hNt ↦ ⟨lerpWaypoint_zero p.qSI p.qSF hNt, lerpWaypoint_last p.qSI p.qSF h2⟩,
    fun hNt ↦ ⟨lerpWaypoint_zero p.qJI p.qJF hNt, lerpWaypoint_last p.qJI p.qJF h2⟩, ?_, ?_⟩
  · intro n hn
    change ‖lerpWaypoint p.qSI p.qSF p.Nt ⟨n + 1, hn⟩ -
      lerpWaypoint p.qSI p.qSF p.Nt ⟨n, Nat.lt_of_succ_lt hn⟩‖ ≤ p.VSmax * deltaT p
    rw [lerpWaypoint_step_norm p.qSI p.qSF h2 n hn, div_le_iff₀ hden]; linarith
  · intro n hn
    change ‖lerpWaypoint p.qJI p.qJF p.Nt ⟨n + 1, hn⟩ -
      lerpWaypoint p.qJI p.qJF p.Nt ⟨n, Nat.lt_of_succ_lt hn⟩‖ ≤ p.VJmax * deltaT p
    rw [lerpWaypoint_step_norm p.qJI p.qJF h2 n hn, div_le_iff₀ hden]; linarith

/-- Any straight-line trajectory plan with zero transmit power satisfies `FeasibleThresholdP1`
for any `0 ≤ gammaMax` whenever `sinr` vanishes at zero power. -/
theorem feasibleThresholdP1_straightLinePlan_zeroPower {p : AerialCovertParams} (hp : p.Admissible)
    (hDistS : ‖p.qSF - p.qSI‖ ≤ ((p.Nt : ℝ) - 1) * p.VSmax * deltaT p)
    (hDistJ : ‖p.qJF - p.qJI‖ ≤ ((p.Nt : ℝ) - 1) * p.VJmax * deltaT p)
    {sinr : UavControlPlan p → EuclideanSpace ℝ (Fin 2) → Fin p.Nt → ℝ}
    (hZero : ∀ qW n, sinr (straightLinePlan p (fun _ ↦ 0)) qW n ≤ 0)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) :
    FeasibleThresholdP1 p sinr gammaMax (straightLinePlan p (fun _ ↦ 0)) := by
  refine ⟨trajectoryAndPowerValid_straightLinePlan hp
    (fun _ ↦ ⟨le_refl 0, hp.pmax_pos.le⟩) hDistS hDistJ, ?_⟩
  intro _ n qW _; exact (hZero qW n).trans hGamma

/-- Zero-power straight-line plan is `FeasibleThresholdP1` for `singleAntennaWardenSinr`. -/
theorem feasibleThresholdP1_singleAntenna_straightLinePlan_zeroPower {p : AerialCovertParams}
    (hp : p.Admissible) (hDistS : ‖p.qSF - p.qSI‖ ≤ ((p.Nt : ℝ) - 1) * p.VSmax * deltaT p)
    (hDistJ : ‖p.qJF - p.qJI‖ ≤ ((p.Nt : ℝ) - 1) * p.VJmax * deltaT p)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) :
    FeasibleThresholdP1 p (singleAntennaWardenSinr p) gammaMax (straightLinePlan p (fun _ ↦ 0)) :=
  feasibleThresholdP1_straightLinePlan_zeroPower hp hDistS hDistJ
    (fun qW n ↦ by simp [singleAntennaWardenSinr_def]) hGamma
/-- Zero-power straight-line plan is `FeasibleThresholdP1` for `multiAntennaWardenSinr`. -/
theorem feasibleThresholdP1_multiAntenna_straightLinePlan_zeroPower {p : AerialCovertParams}
    (hp : p.Admissible) (hDistS : ‖p.qSF - p.qSI‖ ≤ ((p.Nt : ℝ) - 1) * p.VSmax * deltaT p)
    (hDistJ : ‖p.qJF - p.qJI‖ ≤ ((p.Nt : ℝ) - 1) * p.VJmax * deltaT p)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) :
    FeasibleThresholdP1 p (multiAntennaWardenSinr p) gammaMax (straightLinePlan p (fun _ ↦ 0)) :=
  feasibleThresholdP1_straightLinePlan_zeroPower hp hDistS hDistJ
    (fun qW n ↦ by simp [multiAntennaWardenSinr_def]) hGamma

/-- Benchmark simulation parameters for Scenario 1 with `K` warden antennas and jammer endpoints
`qJI`, `qJF`. -/
def table1Scenario1Params (K : ℕ) (qJI qJF : EuclideanSpace ℝ (Fin 2)) : AerialCovertParams where
  NU := 3; NW := 3; Nt := 50; K := K; I := 30
  T0 := 100; HS := 100; HJ := 70
  rho0 := 1e-3; sigmaSq := 1e-15
  Pmax := 0.2; PJ := 0.1
  VSmax := 20; VJmax := 10; eps := 0.05
  qU := ![euclideanTwo_vec2 100 200, euclideanTwo_vec2 300 300, euclideanTwo_vec2 500 200]
  qWHat := ![euclideanTwo_vec2 100 0, euclideanTwo_vec2 300 100, euclideanTwo_vec2 500 0]
  rW := ![15, 30, 15]
  qSI := euclideanTwo_vec2 (-100) 100; qSF := euclideanTwo_vec2 700 100
  qJI := qJI; qJF := qJF

/-- Benchmark simulation parameters for Scenario 2 with `K` warden antennas and jammer endpoints
`qJI`, `qJF`. -/
def table1Scenario2Params (K : ℕ) (qJI qJF : EuclideanSpace ℝ (Fin 2)) : AerialCovertParams :=
  { table1Scenario1Params K qJI qJF with
    qWHat := ![euclideanTwo_vec2 100 100, euclideanTwo_vec2 300 0, euclideanTwo_vec2 500 100] }

private lemma table1_rW_nonneg (m : Fin 3) : 0 ≤ (![15, 30, 15] : Fin 3 → ℝ) m := by
  fin_cases m <;> norm_num

/-- Admissibility of Scenario 1 benchmark parameters whenever `1 ≤ K`. -/
theorem table1Scenario1Params_admissible {K : ℕ} (hK : 1 ≤ K)
    (qJI qJF : EuclideanSpace ℝ (Fin 2)) :
    (table1Scenario1Params K qJI qJF).Admissible := by
  dsimp [AerialCovertParams.Admissible, table1Scenario1Params]
  exact ⟨by norm_num, by norm_num, by norm_num, hK, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, table1_rW_nonneg⟩
/-- Admissibility of Scenario 2 benchmark parameters whenever `1 ≤ K`. -/
theorem table1Scenario2Params_admissible {K : ℕ} (hK : 1 ≤ K)
    (qJI qJF : EuclideanSpace ℝ (Fin 2)) :
    (table1Scenario2Params K qJI qJF).Admissible :=
  table1Scenario1Params_admissible hK qJI qJF

private lemma norm_sub_vec2_le_of_sq {x₁ y₁ x₂ y₂ B : ℝ} (hB : 0 ≤ B)
    (hsq : (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 ≤ B ^ 2) :
    ‖euclideanTwo_vec2 x₂ y₂ - euclideanTwo_vec2 x₁ y₁‖ ≤ B := by
  have h1 : ‖euclideanTwo_vec2 x₂ y₂ - euclideanTwo_vec2 x₁ y₁‖ ^ 2 ≤ B ^ 2 := by
    rw [norm_sq_euclideanTwo_sub]
    simpa [euclideanTwo_vec2_apply_zero, euclideanTwo_vec2_apply_one] using hsq
  nlinarith [norm_nonneg (euclideanTwo_vec2 x₂ y₂ - euclideanTwo_vec2 x₁ y₁)]
private lemma exists_feasibleThresholdP1_table1 {p : AerialCovertParams} (hp : p.Admissible)
    (hNt : p.Nt = 50) (hT0 : p.T0 = 100) (hVS : p.VSmax = 20) (hVJ : p.VJmax = 10)
    (hqSI : p.qSI = euclideanTwo_vec2 (-100) 100) (hqSF : p.qSF = euclideanTwo_vec2 700 100)
    (hDistJ : ‖p.qJF - p.qJI‖ ≤ ((50 : ℝ) - 1) * 10 * (100 / 50))
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) :
    (∃ plan, FeasibleThresholdP1 p (singleAntennaWardenSinr p) gammaMax plan) ∧
    (∃ plan, FeasibleThresholdP1 p (multiAntennaWardenSinr p) gammaMax plan) := by
  have hdt : deltaT p = 100 / 50 := by rw [deltaT_def, hT0, hNt]; norm_num
  have hDistS : ‖p.qSF - p.qSI‖ ≤ ((p.Nt : ℝ) - 1) * p.VSmax * deltaT p := by
    rw [hqSF, hqSI, hNt, hVS, hdt]
    exact norm_sub_vec2_le_of_sq (by norm_num) (by norm_num)
  have hDistJ' : ‖p.qJF - p.qJI‖ ≤ ((p.Nt : ℝ) - 1) * p.VJmax * deltaT p := by
    rw [hNt, hVJ, hdt]; exact hDistJ
  exact ⟨⟨_, feasibleThresholdP1_singleAntenna_straightLinePlan_zeroPower hp hDistS hDistJ' hGamma⟩,
    ⟨_, feasibleThresholdP1_multiAntenna_straightLinePlan_zeroPower hp hDistS hDistJ' hGamma⟩⟩

/-- Non-vacuity of `FeasibleThresholdP1` on Scenario 1 with standard jammer endpoints
`[-100, 50]` to `[700, 50]` for both single- and multi-antenna warden SINRs. -/
theorem exists_feasibleThresholdP1_table1Scenario1 {K : ℕ} (hK : 1 ≤ K)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) :
    let p := table1Scenario1Params K (euclideanTwo_vec2 (-100) 50) (euclideanTwo_vec2 700 50)
    (∃ plan, FeasibleThresholdP1 p (singleAntennaWardenSinr p) gammaMax plan) ∧
    (∃ plan, FeasibleThresholdP1 p (multiAntennaWardenSinr p) gammaMax plan) :=
  exists_feasibleThresholdP1_table1 (table1Scenario1Params_admissible hK _ _)
    rfl rfl rfl rfl rfl rfl (norm_sub_vec2_le_of_sq (by norm_num) (by norm_num)) hGamma
/-- Non-vacuity of `FeasibleThresholdP1` on Scenario 2 with standard jammer endpoints
`[-100, -50]` to `[700, -50]` for both single- and multi-antenna warden SINRs. -/
theorem exists_feasibleThresholdP1_table1Scenario2 {K : ℕ} (hK : 1 ≤ K)
    {gammaMax : ℝ} (hGamma : 0 ≤ gammaMax) :
    let p := table1Scenario2Params K (euclideanTwo_vec2 (-100) (-50)) (euclideanTwo_vec2 700 (-50))
    (∃ plan, FeasibleThresholdP1 p (singleAntennaWardenSinr p) gammaMax plan) ∧
    (∃ plan, FeasibleThresholdP1 p (multiAntennaWardenSinr p) gammaMax plan) :=
  exists_feasibleThresholdP1_table1 (table1Scenario2Params_admissible hK _ _)
    rfl rfl rfl rfl rfl rfl (norm_sub_vec2_le_of_sq (by norm_num) (by norm_num)) hGamma

end Papers.arxiv_2310_13932
