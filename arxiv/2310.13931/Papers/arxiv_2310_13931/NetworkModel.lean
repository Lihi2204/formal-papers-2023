module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hongjiang Lei, Jiacheng Jiang, Haosi Yang, Ki-Hong Park, Imran Shafique Ansari, Gaofeng Pan, and
Mohamed-Slim Alouini, "Trajectory and Power Design for Aerial CRNs with Colluding Eavesdroppers",
arXiv:2310.13931 (v1), https://arxiv.org/abs/2310.13931v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Aerial Cognitive Radio Network Model and Channel Definitions

This module formalizes the planar coordinates, air-to-ground line-of-sight (LoS) channels,
ground-to-ground Rayleigh fading channels, location-uncertainty worst-case distance bounds,
signal-to-interference-plus-noise ratios (SINRs), achievable secrecy rates, secrecy energy
efficiency (SEE), and primary-user interference from Section II (`\label{sec:SystemModel}`,
Eqs. `\label{hSE}`–`\label{IRconstraint}`) of `arXiv:2310.13931v1`.

## Main declarations

- `AerialCRN.PlanarPoint`: horizontal coordinate space `EuclideanSpace ℝ (Fin 2)`.
- `AerialCRN.NetworkConfig` and `AerialCRN.NetworkAssumptions`: network geometry, physical
  channel parameters, and standing positivity/uncertainty assumptions.
- `AerialCRN.Trajectory` and `AerialCRN.PowerAllocation`: discrete-time UAV horizontal
  trajectory and slot transmit power schedules.
- `AerialCRN.losChannelGain`, `AerialCRN.rayleighChannelGain`, `AerialCRN.worstUavEavesGain`,
  and `AerialCRN.worstCogEavesGain`: A2G LoS and G2G Rayleigh channel models.
- `AerialCRN.expectedLegitRate`, `AerialCRN.legitRateLower`, `AerialCRN.eavesRate`,
  `AerialCRN.secrecyRate`, `AerialCRN.avgSecrecyRate`, `AerialCRN.secrecyEnergyEfficiency`, and
  `AerialCRN.worstPrimInterference`: achievable rate, secrecy rate, SEE, and primary-user
  interference definitions with positivity, monotonicity, and boundedness properties.
-/

@[expose] public section

open Finset MeasureTheory Real
open scoped BigOperators

namespace AerialCRN

/-- Horizontal two-dimensional Euclidean coordinate space for UAV and terrestrial nodes. -/
abbrev PlanarPoint := EuclideanSpace ℝ (Fin 2)

/-- Physical, geometric, and threshold parameters of an aerial underlay cognitive radio network
with `K` cognitive users, `M` full-duplex colluding eavesdroppers, and `R` primary users. -/
@[ext]
structure NetworkConfig (K M R : ℕ) where
  /-- Constant UAV flight altitude `H`. -/
  altitude : ℝ
  /-- Reference channel power gain `β₀` at unit distance. -/
  refGain : ℝ
  /-- Additive white Gaussian noise variance `σ²`. -/
  noisePower : ℝ
  /-- Ground-to-ground path-loss exponent `α`. -/
  pathLossExp : ℝ
  /-- Peak UAV transmit power `P_S^{max}`. -/
  maxUavPower : ℝ
  /-- Constant eavesdropper jamming transmit power `P_E`. -/
  eavesPower : ℝ
  /-- Maximum UAV horizontal flight speed `V_S^{max}`. -/
  maxUavSpeed : ℝ
  /-- Duration `δ_t` of each time slot. -/
  slotDuration : ℝ
  /-- Minimum secrecy energy efficiency threshold `Ψ`. -/
  seeThreshold : ℝ
  /-- Initial horizontal location `q_S^I` of the UAV. -/
  initPos : PlanarPoint
  /-- Final horizontal location `q_S^F` of the UAV. -/
  finalPos : PlanarPoint
  /-- Horizontal locations `w_{D_k}` of the `K` cognitive users. -/
  cogUserPos : Fin K → PlanarPoint
  /-- Horizontal locations `w_{U_r}` of the `R` primary users. -/
  primUserPos : Fin R → PlanarPoint
  /-- Estimated horizontal locations `\hat{w}_{E_m}` of the `M` eavesdroppers. -/
  eavesEstPos : Fin M → PlanarPoint
  /-- Location estimation uncertainty radii `r_{E_m}` of the `M` eavesdroppers. -/
  eavesRadius : Fin M → ℝ
  /-- Average interference temperature thresholds `Γ_r` of the `R` primary users. -/
  itThreshold : Fin R → ℝ

/-- Standing physical positivity and location-uncertainty separation assumptions for
`NetworkConfig`. -/
structure NetworkAssumptions {K M R : ℕ} (cfg : NetworkConfig K M R) : Prop where
  /-- The UAV altitude `H` is strictly positive. -/
  altitude_pos : 0 < cfg.altitude
  /-- The reference channel gain `β₀` is strictly positive. -/
  refGain_pos : 0 < cfg.refGain
  /-- The AWGN variance `σ²` is strictly positive. -/
  noisePower_pos : 0 < cfg.noisePower
  /-- The G2G path-loss exponent satisfies `α > 2`. -/
  pathLossExp_gt_two : 2 < cfg.pathLossExp
  /-- The peak UAV transmit power `P_S^{max}` is strictly positive. -/
  maxUavPower_pos : 0 < cfg.maxUavPower
  /-- The eavesdropper jamming power `P_E` is nonnegative. -/
  eavesPower_nonneg : 0 ≤ cfg.eavesPower
  /-- The maximum UAV speed `V_S^{max}` is nonnegative. -/
  maxUavSpeed_nonneg : 0 ≤ cfg.maxUavSpeed
  /-- The slot duration `δ_t` is strictly positive. -/
  slotDuration_pos : 0 < cfg.slotDuration
  /-- The SEE threshold `Ψ` is nonnegative. -/
  seeThreshold_nonneg : 0 ≤ cfg.seeThreshold
  /-- Each eavesdropper uncertainty radius `r_{E_m}` is nonnegative. -/
  eavesRadius_nonneg : ∀ m, 0 ≤ cfg.eavesRadius m
  /-- Each primary-user interference threshold `Γ_r` is strictly positive. -/
  itThreshold_pos : ∀ r, 0 < cfg.itThreshold r
  /-- Estimated cognitive-to-eavesdropper distances strictly exceed the uncertainty radii so
  worst-case G2G distances `A_{k,m}` remain strictly positive. -/
  cogEavesDist_gt_radius : ∀ k m, cfg.eavesRadius m < dist (cfg.cogUserPos k) (cfg.eavesEstPos m)
  /-- Estimated primary-to-eavesdropper distances strictly exceed the uncertainty radii so
  worst-case G2G distances `d_{E_m U_r}` remain strictly positive. -/
  primEavesDist_gt_radius : ∀ r m, cfg.eavesRadius m < dist (cfg.primUserPos r) (cfg.eavesEstPos m)

/-- Discrete-time UAV horizontal trajectory over `N` flight slots (`N + 1` waypoints). -/
@[ext]
structure Trajectory (N : ℕ) where
  /-- Horizontal waypoint `q_S(n)` for `n ∈ {0, ..., N}`. -/
  pos : Fin (N + 1) → PlanarPoint

/-- Discrete-time UAV transmit power allocation across `N` flight slots. -/
@[ext]
structure PowerAllocation (N : ℕ) where
  /-- Transmit power `P_S(n)` in slot `n`. -/
  power : Fin N → ℝ

/-- Line-of-sight air-to-ground channel power gain `h = β₀ / (d² + H²)`. -/
noncomputable def losChannelGain (β₀ H d : ℝ) : ℝ :=
  β₀ / (d ^ 2 + H ^ 2)

/-- Quasi-static Rayleigh ground-to-ground channel power gain `h = (β₀ / d^α) * ξ`. -/
noncomputable def rayleighChannelGain (β₀ α d ξ : ℝ) : ℝ :=
  (β₀ / d ^ α) * ξ

/-- Horizontal Euclidean distance `d_{Si}(n) = ‖q_S(n) - w_i‖` in slot `n`. -/
noncomputable def uavNodeDist {N : ℕ} (q : Trajectory N) (n : Fin N) (w : PlanarPoint) : ℝ :=
  dist (q.pos n.succ) w

/-- Estimated horizontal distance `\hat{d}_{SE_m}(n) = ‖q_S(n) - \hat{w}_{E_m}‖` in slot `n`. -/
noncomputable def uavEavesEstDist {K M R N : ℕ} (cfg : NetworkConfig K M R) (q : Trajectory N)
    (n : Fin N) (m : Fin M) : ℝ :=
  dist (q.pos n.succ) (cfg.eavesEstPos m)

/-- Estimated horizontal distance `\hat{d}_{D_k E_m} = ‖w_{D_k} - \hat{w}_{E_m}‖`. -/
noncomputable def cogEavesEstDist {K M R : ℕ} (cfg : NetworkConfig K M R) (k : Fin K)
    (m : Fin M) : ℝ :=
  dist (cfg.cogUserPos k) (cfg.eavesEstPos m)

/-- Worst-case horizontal distance `A_{k,m} = |\hat{d}_{D_k E_m} - r_{E_m}|`. -/
noncomputable def worstCogEavesDist {K M R : ℕ} (cfg : NetworkConfig K M R) (k : Fin K)
    (m : Fin M) : ℝ :=
  |cogEavesEstDist cfg k m - cfg.eavesRadius m|

/-- Estimated horizontal distance `\hat{d}_{E_m U_r} = ‖w_{U_r} - \hat{w}_{E_m}‖`. -/
noncomputable def primEavesEstDist {K M R : ℕ} (cfg : NetworkConfig K M R) (r : Fin R)
    (m : Fin M) : ℝ :=
  dist (cfg.primUserPos r) (cfg.eavesEstPos m)

/-- Worst-case horizontal distance `d_{E_m U_r} = |\hat{d}_{E_m U_r} - r_{E_m}|`. -/
noncomputable def worstPrimEavesDist {K M R : ℕ} (cfg : NetworkConfig K M R) (r : Fin R)
    (m : Fin M) : ℝ :=
  |primEavesEstDist cfg r m - cfg.eavesRadius m|

/-- Worst-case A2G LoS channel gain
`\hat{h}_{SE_m}(n) = β₀ / ((\hat{d}_{SE_m}(n) - r_{E_m})² + H²)`. -/
noncomputable def worstUavEavesGain {K M R N : ℕ} (cfg : NetworkConfig K M R) (q : Trajectory N)
    (n : Fin N) (m : Fin M) : ℝ :=
  losChannelGain cfg.refGain cfg.altitude (uavEavesEstDist cfg q n m - cfg.eavesRadius m)

/-- Worst-case G2G Rayleigh channel gain `\hat{h}_{D_k E_m} = (β₀ / A_{k,m}^α) * ξ`. -/
noncomputable def worstCogEavesGain {K M R : ℕ} (cfg : NetworkConfig K M R) (k : Fin K) (m : Fin M)
    (ξ : ℝ) : ℝ :=
  rayleighChannelGain cfg.refGain cfg.pathLossExp (worstCogEavesDist cfg k m) ξ

/-- Instantaneous SINR `γ_{D_k}(n)` at cognitive user `D_k` in slot `n` for realization `ξ`. -/
noncomputable def cogSinr {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (ξ : Fin K → Fin M → ℝ) (k : Fin K) : ℝ :=
  (P.power n * losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k))) /
    (∑ m : Fin M, cfg.eavesPower * worstCogEavesGain cfg k m (ξ k m) + cfg.noisePower)

/-- Expected achievable legitimate rate `R_S(n)` under CoMP maximal ratio combining in slot `n`. -/
noncomputable def expectedLegitRate {K M R N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (cfg : NetworkConfig K M R) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (μ : Measure Ω) (ξ : Fin K → Fin M → Ω → ℝ) : ℝ :=
  ∫ ω, Real.logb 2 (1 + ∑ k : Fin K, cogSinr cfg P q n (fun k' m' ↦ ξ k' m' ω) k) ∂μ

/-- Jensen lower bound `R_S^L(n)` on the legitimate achievable rate in slot `n`. -/
noncomputable def legitRateLower {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) : ℝ :=
  Real.logb 2
    (1 + ∑ k : Fin K,
      (P.power n * losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k))) /
        (cfg.refGain * cfg.eavesPower *
            ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
          cfg.noisePower))

/-- Instantaneous eavesdropper SINR `γ_{SE_m}(n)` before inter-eavesdropper interference
cancellation. -/
noncomputable def eavesSinrWithInterference {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (hEE : Fin M → Fin M → ℝ) (m : Fin M) : ℝ :=
  (P.power n * worstUavEavesGain cfg q n m) /
    (cfg.eavesPower * (∑ j ∈ Finset.univ.erase m, hEE j m) + cfg.noisePower)

/-- Worst-case eavesdropper SINR after perfect cancellation of inter-eavesdropper interference. -/
noncomputable def eavesSinr {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) (m : Fin M) : ℝ :=
  (P.power n * worstUavEavesGain cfg q n m) / cfg.noisePower

/-- Colluding eavesdropper rate with uncancelled inter-eavesdropper interference. -/
noncomputable def eavesRateWithInterference {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (hEE : Fin M → Fin M → ℝ) : ℝ :=
  Real.logb 2 (1 + ∑ m : Fin M, eavesSinrWithInterference cfg P q n hEE m)

/-- Worst-case colluding full-duplex eavesdropper rate `R_E(n)` in slot `n`. -/
noncomputable def eavesRate {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) : ℝ :=
  Real.logb 2 (1 + ∑ m : Fin M, eavesSinr cfg P q n m)

/-- Worst-case achievable secrecy rate `R_{sec}(n) = [R_S^L(n) - R_E(n)]^+` in slot `n`. -/
noncomputable def secrecyRate {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) : ℝ :=
  max 0 (legitRateLower cfg P q n - eavesRate cfg P q n)

/-- Time-averaged secrecy rate `(1 / N) ∑_{n=1}^N R_{sec}(n)`. -/
noncomputable def avgSecrecyRate {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) : ℝ :=
  (∑ n : Fin N, secrecyRate cfg P q n) / (N : ℝ)

/-- Secrecy energy efficiency `μ = (∑_{n=1}^N R_{sec}(n)) / (∑_{n=1}^N P_S(n))`. -/
noncomputable def secrecyEnergyEfficiency {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) : ℝ :=
  (∑ n : Fin N, secrecyRate cfg P q n) / (∑ n : Fin N, P.power n)

/-- Expected interference `\hat{I}_r(n)` at primary user `U_r` in slot `n` for exact eavesdropper
locations `wE` and Rayleigh fading variables `ξ`. -/
noncomputable def expectedPrimInterference {K M R N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (cfg : NetworkConfig K M R) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (wE : Fin M → PlanarPoint) (μ : Measure Ω) (ξ : Fin M → Ω → ℝ) (r : Fin R) : ℝ :=
  P.power n * losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.primUserPos r)) +
    cfg.eavesPower * ∑ m : Fin M,
      ∫ ω, rayleighChannelGain cfg.refGain cfg.pathLossExp
        (dist (cfg.primUserPos r) (wE m)) (ξ m ω) ∂μ

/-- Worst-case primary-user interference upper bound `I_r(n)` at `U_r` in slot `n`. -/
noncomputable def worstPrimInterference {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) (r : Fin R) : ℝ :=
  P.power n * losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.primUserPos r)) +
    cfg.eavesPower * ∑ m : Fin M, cfg.refGain / (worstPrimEavesDist cfg r m) ^ cfg.pathLossExp

/-! ### Definitional equations and basic channel/rate properties -/

theorem losChannelGain_def (β₀ H d : ℝ) :
    losChannelGain β₀ H d = β₀ / (d ^ 2 + H ^ 2) := rfl

theorem rayleighChannelGain_def (β₀ α d ξ : ℝ) :
    rayleighChannelGain β₀ α d ξ = (β₀ / d ^ α) * ξ := rfl

theorem uavNodeDist_def {N : ℕ} (q : Trajectory N) (n : Fin N) (w : PlanarPoint) :
    uavNodeDist q n w = dist (q.pos n.succ) w := rfl

theorem uavEavesEstDist_def {K M R N : ℕ} (cfg : NetworkConfig K M R) (q : Trajectory N)
    (n : Fin N) (m : Fin M) :
    uavEavesEstDist cfg q n m = dist (q.pos n.succ) (cfg.eavesEstPos m) := rfl

theorem cogEavesEstDist_def {K M R : ℕ} (cfg : NetworkConfig K M R) (k : Fin K) (m : Fin M) :
    cogEavesEstDist cfg k m = dist (cfg.cogUserPos k) (cfg.eavesEstPos m) := rfl

theorem worstCogEavesDist_def {K M R : ℕ} (cfg : NetworkConfig K M R) (k : Fin K) (m : Fin M) :
    worstCogEavesDist cfg k m = |cogEavesEstDist cfg k m - cfg.eavesRadius m| := rfl

theorem primEavesEstDist_def {K M R : ℕ} (cfg : NetworkConfig K M R) (r : Fin R) (m : Fin M) :
    primEavesEstDist cfg r m = dist (cfg.primUserPos r) (cfg.eavesEstPos m) := rfl

theorem worstPrimEavesDist_def {K M R : ℕ} (cfg : NetworkConfig K M R) (r : Fin R) (m : Fin M) :
    worstPrimEavesDist cfg r m = |primEavesEstDist cfg r m - cfg.eavesRadius m| := rfl

theorem worstUavEavesGain_def {K M R N : ℕ} (cfg : NetworkConfig K M R) (q : Trajectory N)
    (n : Fin N) (m : Fin M) :
    worstUavEavesGain cfg q n m =
      losChannelGain cfg.refGain cfg.altitude (uavEavesEstDist cfg q n m - cfg.eavesRadius m) := rfl

theorem worstCogEavesGain_def {K M R : ℕ} (cfg : NetworkConfig K M R) (k : Fin K) (m : Fin M)
    (ξ : ℝ) :
    worstCogEavesGain cfg k m ξ =
      rayleighChannelGain cfg.refGain cfg.pathLossExp (worstCogEavesDist cfg k m) ξ := rfl

theorem cogSinr_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (ξ : Fin K → Fin M → ℝ) (k : Fin K) :
    cogSinr cfg P q n ξ k =
      (P.power n * losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k))) /
        (∑ m : Fin M, cfg.eavesPower * worstCogEavesGain cfg k m (ξ k m) + cfg.noisePower) := rfl

theorem expectedLegitRate_def {K M R N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (cfg : NetworkConfig K M R) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (μ : Measure Ω) (ξ : Fin K → Fin M → Ω → ℝ) :
    expectedLegitRate cfg P q n μ ξ =
      ∫ ω, Real.logb 2 (1 + ∑ k : Fin K, cogSinr cfg P q n (fun k' m' ↦ ξ k' m' ω) k) ∂μ := rfl

theorem legitRateLower_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) :
    legitRateLower cfg P q n =
      Real.logb 2
        (1 + ∑ k : Fin K,
          (P.power n * losChannelGain cfg.refGain cfg.altitude
              (uavNodeDist q n (cfg.cogUserPos k))) /
            (cfg.refGain * cfg.eavesPower *
                ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
              cfg.noisePower)) := rfl

theorem eavesSinrWithInterference_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (hEE : Fin M → Fin M → ℝ) (m : Fin M) :
    eavesSinrWithInterference cfg P q n hEE m =
      (P.power n * worstUavEavesGain cfg q n m) /
        (cfg.eavesPower * (∑ j ∈ Finset.univ.erase m, hEE j m) + cfg.noisePower) := rfl

theorem eavesSinr_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) (m : Fin M) :
    eavesSinr cfg P q n m =
      (P.power n * worstUavEavesGain cfg q n m) / cfg.noisePower := rfl

theorem eavesRateWithInterference_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (hEE : Fin M → Fin M → ℝ) :
    eavesRateWithInterference cfg P q n hEE =
      Real.logb 2 (1 + ∑ m : Fin M, eavesSinrWithInterference cfg P q n hEE m) := rfl

theorem eavesRate_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) :
    eavesRate cfg P q n = Real.logb 2 (1 + ∑ m : Fin M, eavesSinr cfg P q n m) := rfl

theorem secrecyRate_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) :
    secrecyRate cfg P q n = max 0 (legitRateLower cfg P q n - eavesRate cfg P q n) := rfl

theorem avgSecrecyRate_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) :
    avgSecrecyRate cfg P q = (∑ n : Fin N, secrecyRate cfg P q n) / (N : ℝ) := rfl

theorem secrecyEnergyEfficiency_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) :
    secrecyEnergyEfficiency cfg P q =
      (∑ n : Fin N, secrecyRate cfg P q n) / (∑ n : Fin N, P.power n) := rfl

theorem expectedPrimInterference_def {K M R N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (cfg : NetworkConfig K M R) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (wE : Fin M → PlanarPoint) (μ : Measure Ω) (ξ : Fin M → Ω → ℝ) (r : Fin R) :
    expectedPrimInterference cfg P q n wE μ ξ r =
      P.power n * losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.primUserPos r)) +
        cfg.eavesPower * ∑ m : Fin M,
          ∫ ω, rayleighChannelGain cfg.refGain cfg.pathLossExp
            (dist (cfg.primUserPos r) (wE m)) (ξ m ω) ∂μ := rfl

theorem worstPrimInterference_def {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) (r : Fin R) :
    worstPrimInterference cfg P q n r =
      P.power n * losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.primUserPos r)) +
        cfg.eavesPower * ∑ m : Fin M,
          cfg.refGain / (worstPrimEavesDist cfg r m) ^ cfg.pathLossExp := rfl

/-- Reverse triangle inequality bound for uncertain node locations: if `dist wEst wTrue ≤ r`,
then `dist u wEst - r ≤ dist u wTrue`. -/
theorem dist_ge_sub_radius_of_le {u wEst wTrue : PlanarPoint} {r : ℝ}
    (herr : dist wEst wTrue ≤ r) :
    dist u wEst - r ≤ dist u wTrue := by
  have htri : dist u wEst ≤ dist u wTrue + dist wTrue wEst := dist_triangle u wTrue wEst
  rw [dist_comm wTrue wEst] at htri
  linarith [htri, herr]

/-- Worst-case cognitive-to-eavesdropper distance `A_{k,m}` equals
`cogEavesEstDist cfg k m - cfg.eavesRadius m` under `NetworkAssumptions`. -/
theorem worstCogEavesDist_eq_sub {K M R : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (k : Fin K) (m : Fin M) :
    worstCogEavesDist cfg k m = cogEavesEstDist cfg k m - cfg.eavesRadius m := by
  rw [worstCogEavesDist_def, cogEavesEstDist_def,
    abs_of_pos (sub_pos.mpr (hcfg.cogEavesDist_gt_radius k m))]

/-- Positivity of the worst-case cognitive-to-eavesdropper distance `A_{k,m}`. -/
theorem worstCogEavesDist_pos {K M R : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (k : Fin K) (m : Fin M) :
    0 < worstCogEavesDist cfg k m := by
  rw [worstCogEavesDist_eq_sub hcfg k m, cogEavesEstDist_def]
  exact sub_pos.mpr (hcfg.cogEavesDist_gt_radius k m)

/-- Worst-case primary-to-eavesdropper distance `d_{E_m U_r}` equals
`primEavesEstDist cfg r m - cfg.eavesRadius m` under `NetworkAssumptions`. -/
theorem worstPrimEavesDist_eq_sub {K M R : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (r : Fin R) (m : Fin M) :
    worstPrimEavesDist cfg r m = primEavesEstDist cfg r m - cfg.eavesRadius m := by
  rw [worstPrimEavesDist_def, primEavesEstDist_def,
    abs_of_pos (sub_pos.mpr (hcfg.primEavesDist_gt_radius r m))]

/-- Positivity of the worst-case primary-to-eavesdropper distance `d_{E_m U_r}`. -/
theorem worstPrimEavesDist_pos {K M R : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (r : Fin R) (m : Fin M) :
    0 < worstPrimEavesDist cfg r m := by
  rw [worstPrimEavesDist_eq_sub hcfg r m, primEavesEstDist_def]
  exact sub_pos.mpr (hcfg.primEavesDist_gt_radius r m)

/-- Positivity of the A2G LoS channel power gain for `β₀ > 0` and `H > 0`. -/
theorem losChannelGain_pos {β₀ H d : ℝ} (hβ : 0 < β₀) (hH : 0 < H) :
    0 < losChannelGain β₀ H d := by
  rw [losChannelGain_def]
  positivity

/-- Uniform upper bound `losChannelGain β₀ H d ≤ β₀ / H ^ 2` for `β₀ > 0` and `H > 0`. -/
theorem losChannelGain_le_div_sq {β₀ H d : ℝ} (hβ : 0 < β₀) (hH : 0 < H) :
    losChannelGain β₀ H d ≤ β₀ / H ^ 2 := by
  rw [losChannelGain_def]
  exact div_le_div_of_nonneg_left hβ.le (sq_pos_of_pos hH) (le_add_of_nonneg_left (sq_nonneg d))

/-- Antitonicity of A2G LoS channel power gain with respect to nonnegative horizontal distance. -/
theorem losChannelGain_anti {β₀ H d₁ d₂ : ℝ} (hβ : 0 ≤ β₀) (hH : 0 < H)
    (hd₁ : 0 ≤ d₁) (hd : d₁ ≤ d₂) :
    losChannelGain β₀ H d₂ ≤ losChannelGain β₀ H d₁ := by
  rw [losChannelGain_def, losChannelGain_def]
  have hden : 0 < d₁ ^ 2 + H ^ 2 := by positivity
  have hsq : d₁ ^ 2 ≤ d₂ ^ 2 := sq_le_sq' (by linarith) hd
  exact div_le_div_of_nonneg_left hβ hden (add_le_add hsq le_rfl)

/-- Worst-case A2G eavesdropper channel upper bound `h_{SE_m}(n) ≤ \hat{h}_{SE_m}(n)` when the true
eavesdropper lies within radius `r_{E_m}` of `\hat{w}_{E_m}` and `\hat{d}_{SE_m}(n) ≥ r_{E_m}`. -/
theorem uavEavesGain_le_worst {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (q : Trajectory N) (n : Fin N) (m : Fin M)
    {wTrue : PlanarPoint} (herr : dist (cfg.eavesEstPos m) wTrue ≤ cfg.eavesRadius m)
    (hsep : cfg.eavesRadius m ≤ uavEavesEstDist cfg q n m) :
    losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n wTrue) ≤
      worstUavEavesGain cfg q n m := by
  rw [worstUavEavesGain_def]
  refine losChannelGain_anti hcfg.refGain_pos.le hcfg.altitude_pos (sub_nonneg.mpr hsep) ?_
  exact dist_ge_sub_radius_of_le herr

/-- Worst-case G2G eavesdropper channel upper bound `h_{D_k E_m} ≤ \hat{h}_{D_k E_m}` for
nonnegative fading `ξ ≥ 0` under `NetworkAssumptions`. -/
theorem cogEavesGain_le_worst {K M R : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (k : Fin K) (m : Fin M)
    {wTrue : PlanarPoint} (herr : dist (cfg.eavesEstPos m) wTrue ≤ cfg.eavesRadius m)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    rayleighChannelGain cfg.refGain cfg.pathLossExp (dist (cfg.cogUserPos k) wTrue) ξ ≤
      worstCogEavesGain cfg k m ξ := by
  rw [worstCogEavesGain_def, rayleighChannelGain_def, rayleighChannelGain_def]
  have hApos : 0 < worstCogEavesDist cfg k m := worstCogEavesDist_pos hcfg k m
  have hAeq : worstCogEavesDist cfg k m = cogEavesEstDist cfg k m - cfg.eavesRadius m :=
    worstCogEavesDist_eq_sub hcfg k m
  have hdle : worstCogEavesDist cfg k m ≤ dist (cfg.cogUserPos k) wTrue := by
    rw [hAeq]
    exact dist_ge_sub_radius_of_le herr
  have hα : 0 ≤ cfg.pathLossExp := by linarith [hcfg.pathLossExp_gt_two]
  have hrpow : (worstCogEavesDist cfg k m) ^ cfg.pathLossExp ≤
      (dist (cfg.cogUserPos k) wTrue) ^ cfg.pathLossExp :=
    Real.rpow_le_rpow hApos.le hdle hα
  have hdiv : cfg.refGain / (dist (cfg.cogUserPos k) wTrue) ^ cfg.pathLossExp ≤
      cfg.refGain / (worstCogEavesDist cfg k m) ^ cfg.pathLossExp :=
    div_le_div_of_nonneg_left hcfg.refGain_pos.le (Real.rpow_pos_of_pos hApos _) hrpow
  exact mul_le_mul_of_nonneg_right hdiv hξ

/-- Nonnegativity of the Jensen legitimate rate lower bound `R_S^L(n)` when `P_S(n) ≥ 0`. -/
theorem legitRateLower_nonneg {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (hP : 0 ≤ P.power n) :
    0 ≤ legitRateLower cfg P q n := by
  rw [legitRateLower_def]
  refine Real.logb_nonneg (by norm_num) ?_
  have hsum : 0 ≤ ∑ k : Fin K,
      (P.power n * losChannelGain cfg.refGain cfg.altitude
          (uavNodeDist q n (cfg.cogUserPos k))) /
        (cfg.refGain * cfg.eavesPower *
            ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
          cfg.noisePower) := by
    refine sum_nonneg fun k _ ↦ ?_
    have hnum : 0 ≤ P.power n *
        losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k)) :=
      mul_nonneg hP (losChannelGain_pos hcfg.refGain_pos hcfg.altitude_pos).le
    have hA : 0 ≤ cfg.refGain * cfg.eavesPower *
        ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) := by
      refine mul_nonneg (mul_nonneg hcfg.refGain_pos.le hcfg.eavesPower_nonneg) ?_
      exact sum_nonneg fun m _ ↦ Real.rpow_nonneg (worstCogEavesDist_pos hcfg k m).le _
    have hden : 0 < cfg.refGain * cfg.eavesPower *
        ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) + cfg.noisePower := by
      linarith [hcfg.noisePower_pos]
    exact div_nonneg hnum hden.le
  linarith

/-- Uniform upper bound `R_S^L(n) ≤ Real.logb 2 (1 + K * P_S^{max} * β₀ / (σ² * H²))` when
`0 ≤ P_S(n) ≤ P_S^{max}`. -/
theorem legitRateLower_le_max {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (hP0 : 0 ≤ P.power n) (hPmax : P.power n ≤ cfg.maxUavPower) :
    legitRateLower cfg P q n ≤
      Real.logb 2 (1 + (K : ℝ) * cfg.maxUavPower * cfg.refGain /
        (cfg.noisePower * cfg.altitude ^ 2)) := by
  rw [legitRateLower_def]
  have hsum_nonneg : 0 ≤ ∑ k : Fin K,
      (P.power n * losChannelGain cfg.refGain cfg.altitude
          (uavNodeDist q n (cfg.cogUserPos k))) /
        (cfg.refGain * cfg.eavesPower *
            ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
          cfg.noisePower) := by
    refine sum_nonneg fun k _ ↦ ?_
    have hnum : 0 ≤ P.power n *
        losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k)) :=
      mul_nonneg hP0 (losChannelGain_pos hcfg.refGain_pos hcfg.altitude_pos).le
    have hA : 0 ≤ cfg.refGain * cfg.eavesPower *
        ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) :=
      mul_nonneg (mul_nonneg hcfg.refGain_pos.le hcfg.eavesPower_nonneg)
        (sum_nonneg fun m _ ↦ Real.rpow_nonneg (worstCogEavesDist_pos hcfg k m).le _)
    exact div_nonneg hnum (by linarith [hcfg.noisePower_pos])
  have hterm : ∀ k : Fin K,
      (P.power n * losChannelGain cfg.refGain cfg.altitude
          (uavNodeDist q n (cfg.cogUserPos k))) /
        (cfg.refGain * cfg.eavesPower *
            ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
          cfg.noisePower) ≤
      cfg.maxUavPower * cfg.refGain / (cfg.noisePower * cfg.altitude ^ 2) := by
    intro k
    have hgain : losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k)) ≤
        cfg.refGain / cfg.altitude ^ 2 :=
      losChannelGain_le_div_sq hcfg.refGain_pos hcfg.altitude_pos
    have hnum : P.power n *
        losChannelGain cfg.refGain cfg.altitude (uavNodeDist q n (cfg.cogUserPos k)) ≤
        cfg.maxUavPower * (cfg.refGain / cfg.altitude ^ 2) :=
      mul_le_mul hPmax hgain (losChannelGain_pos hcfg.refGain_pos hcfg.altitude_pos).le
        hcfg.maxUavPower_pos.le
    have hA : 0 ≤ cfg.refGain * cfg.eavesPower *
        ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) :=
      mul_nonneg (mul_nonneg hcfg.refGain_pos.le hcfg.eavesPower_nonneg)
        (sum_nonneg fun m _ ↦ Real.rpow_nonneg (worstCogEavesDist_pos hcfg k m).le _)
    have hden : cfg.noisePower ≤
        cfg.refGain * cfg.eavesPower *
            ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
          cfg.noisePower := le_add_of_nonneg_left hA
    have htop : 0 ≤ cfg.maxUavPower * (cfg.refGain / cfg.altitude ^ 2) :=
      mul_nonneg hcfg.maxUavPower_pos.le
        (div_nonneg hcfg.refGain_pos.le (sq_nonneg cfg.altitude))
    calc
      (P.power n * losChannelGain cfg.refGain cfg.altitude
            (uavNodeDist q n (cfg.cogUserPos k))) /
          (cfg.refGain * cfg.eavesPower *
              ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
            cfg.noisePower)
        ≤ (cfg.maxUavPower * (cfg.refGain / cfg.altitude ^ 2)) / cfg.noisePower :=
          div_le_div₀ htop hnum hcfg.noisePower_pos hden
      _ = cfg.maxUavPower * cfg.refGain / (cfg.noisePower * cfg.altitude ^ 2) := by ring
  have hsum_le : (∑ k : Fin K,
      (P.power n * losChannelGain cfg.refGain cfg.altitude
          (uavNodeDist q n (cfg.cogUserPos k))) /
        (cfg.refGain * cfg.eavesPower *
            ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
          cfg.noisePower)) ≤
      (K : ℝ) * cfg.maxUavPower * cfg.refGain / (cfg.noisePower * cfg.altitude ^ 2) := by
    calc
      (∑ k : Fin K,
          (P.power n * losChannelGain cfg.refGain cfg.altitude
              (uavNodeDist q n (cfg.cogUserPos k))) /
            (cfg.refGain * cfg.eavesPower *
                ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
              cfg.noisePower))
        ≤ ∑ _k : Fin K, cfg.maxUavPower * cfg.refGain / (cfg.noisePower * cfg.altitude ^ 2) :=
          sum_le_sum fun k _ ↦ hterm k
      _ = (K : ℝ) * (cfg.maxUavPower * cfg.refGain / (cfg.noisePower * cfg.altitude ^ 2)) := by
          simp
      _ = (K : ℝ) * cfg.maxUavPower * cfg.refGain / (cfg.noisePower * cfg.altitude ^ 2) := by ring
  have hlhs : 0 < 1 + ∑ k : Fin K,
      (P.power n * losChannelGain cfg.refGain cfg.altitude
          (uavNodeDist q n (cfg.cogUserPos k))) /
        (cfg.refGain * cfg.eavesPower *
            ∑ m : Fin M, (worstCogEavesDist cfg k m) ^ (-cfg.pathLossExp) +
          cfg.noisePower) := by linarith
  have hrhs : 0 < 1 + (K : ℝ) * cfg.maxUavPower * cfg.refGain /
      (cfg.noisePower * cfg.altitude ^ 2) := by linarith
  exact (Real.logb_le_logb (by norm_num) hlhs hrhs).mpr (by linarith)

/-- Nonnegativity of the colluding eavesdropper rate `R_E(n)` when `P_S(n) ≥ 0`. -/
theorem eavesRate_nonneg {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (hP : 0 ≤ P.power n) :
    0 ≤ eavesRate cfg P q n := by
  rw [eavesRate_def]
  refine Real.logb_nonneg (by norm_num) ?_
  have hsum : 0 ≤ ∑ m : Fin M, eavesSinr cfg P q n m := by
    refine sum_nonneg fun m _ ↦ ?_
    rw [eavesSinr_def, worstUavEavesGain_def]
    exact div_nonneg (mul_nonneg hP (losChannelGain_pos hcfg.refGain_pos hcfg.altitude_pos).le)
      hcfg.noisePower_pos.le
  linarith

/-- Nonnegativity of `secrecyRate cfg P q n`. -/
@[simp]
theorem secrecyRate_nonneg {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) :
    0 ≤ secrecyRate cfg P q n := by
  rw [secrecyRate_def]
  exact le_max_left _ _

/-- Secrecy rate vanishes when `P_S(n) = 0`. -/
@[simp]
theorem secrecyRate_zero_power {K M R N : ℕ} (cfg : NetworkConfig K M R)
    (P : PowerAllocation N) (q : Trajectory N) (n : Fin N) (hP : P.power n = 0) :
    secrecyRate cfg P q n = 0 := by
  rw [secrecyRate_def, legitRateLower_def, eavesRate_def]
  simp [eavesSinr_def, hP]

/-- Uniform upper bound on `secrecyRate cfg P q n` when `0 ≤ P_S(n) ≤ P_S^{max}`. -/
theorem secrecyRate_le_max {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (P : PowerAllocation N) (q : Trajectory N) (n : Fin N)
    (hP0 : 0 ≤ P.power n) (hPmax : P.power n ≤ cfg.maxUavPower) :
    secrecyRate cfg P q n ≤
      Real.logb 2 (1 + (K : ℝ) * cfg.maxUavPower * cfg.refGain /
        (cfg.noisePower * cfg.altitude ^ 2)) := by
  rw [secrecyRate_def]
  refine max_le ?_ ?_
  · refine Real.logb_nonneg (by norm_num) ?_
    have : 0 ≤ (K : ℝ) * cfg.maxUavPower * cfg.refGain / (cfg.noisePower * cfg.altitude ^ 2) := by
      have h1 : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
      have h2 : 0 < cfg.maxUavPower := hcfg.maxUavPower_pos
      have h3 : 0 < cfg.refGain := hcfg.refGain_pos
      have h4 : 0 < cfg.noisePower := hcfg.noisePower_pos
      have h5 : 0 < cfg.altitude := hcfg.altitude_pos
      positivity
    linarith
  · have hRS := legitRateLower_le_max hcfg P q n hP0 hPmax
    have hRE := eavesRate_nonneg hcfg P q n hP0
    linarith

/-- Uniform upper bound on `avgSecrecyRate cfg P q` for `0 < N` and `0 ≤ P_S(n) ≤ P_S^{max}`. -/
theorem avgSecrecyRate_le_max {K M R N : ℕ} {cfg : NetworkConfig K M R}
    (hcfg : NetworkAssumptions cfg) (hN : 0 < N) (P : PowerAllocation N) (q : Trajectory N)
    (hP : ∀ n, 0 ≤ P.power n ∧ P.power n ≤ cfg.maxUavPower) :
    avgSecrecyRate cfg P q ≤
      Real.logb 2 (1 + (K : ℝ) * cfg.maxUavPower * cfg.refGain /
        (cfg.noisePower * cfg.altitude ^ 2)) := by
  rw [avgSecrecyRate_def]
  set U : ℝ := Real.logb 2 (1 + (K : ℝ) * cfg.maxUavPower * cfg.refGain /
    (cfg.noisePower * cfg.altitude ^ 2))
  have hsum : (∑ n : Fin N, secrecyRate cfg P q n) ≤ (N : ℝ) * U := by
    calc
      (∑ n : Fin N, secrecyRate cfg P q n)
        ≤ ∑ _n : Fin N, U := sum_le_sum fun n _ ↦ secrecyRate_le_max hcfg P q n (hP n).1 (hP n).2
      _ = (N : ℝ) * U := by simp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_le_iff₀ hNpos, mul_comm]
  exact hsum

end AerialCRN
