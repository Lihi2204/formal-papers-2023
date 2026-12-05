module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weihao Mao, Ke Xiong, Yang Lu, Pingyi Fan,
   Zhiguo Ding, "Energy Consumption Minimization in Secure Multi-antenna UAV-assisted MEC
   Networks with Channel Uncertainty", arXiv:2302.09547 (v1), https://arxiv.org/abs/2302.09547v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# System Model and Energy Minimization Problem $\mathbf{P}_1$

This module formalizes Section II (and the fixed time-slot benchmark of Section IV) of Weihao Mao,
Ke Xiong, Yang Lu, Pingyi Fan, and Zhiguo Ding, *"Energy Consumption Minimization in Secure
Multi-antenna UAV-assisted MEC Networks with Channel Uncertainty"*, `arXiv:2302.09547v1`, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_09547.PlaneCoord`, `Papers.arxiv_2302_09547.AntennaIdx`: canonical
  horizontal plane `EuclideanSpace ℝ (Fin 2)` and uniform planar array (UPA) antenna index
  `Fin Nx × Fin Ny`.
- `Papers.arxiv_2302_09547.Network`, `Papers.arxiv_2302_09547.Network.IsPhysical`: physical and
  network constants of the dual-function multi-antenna UAV-assisted MEC network.
- `Papers.arxiv_2302_09547.IsTrajectoryBoundary`,
  `Papers.arxiv_2302_09547.uavVelocity`, `Papers.arxiv_2302_09547.propulsionPower`: discrete
  trajectory boundary conditions, slot velocity, and rotary-wing propulsion power.
- `Papers.arxiv_2302_09547.channelEllipsoid`, `Papers.arxiv_2302_09547.dist3D`,
  `Papers.arxiv_2302_09547.verticalAoD`, `Papers.arxiv_2302_09547.horizontalAoD`,
  `Papers.arxiv_2302_09547.upaSteeringVec`, `Papers.arxiv_2302_09547.losChannel`: bounded
  ellipsoidal channel-error sets, 3D link distances, vertical and horizontal angles of departure,
  Kronecker-factored UPA steering vectors (with exact norm-squared identity `Nx * Ny`), and LoS
  channel estimates.
- `Papers.arxiv_2302_09547.localBits`, `Papers.arxiv_2302_09547.localEnergy`,
  `Papers.arxiv_2302_09547.offloadBitsGU`, `Papers.arxiv_2302_09547.offloadEnergyGU`,
  `Papers.arxiv_2302_09547.uavComputeBits`, `Papers.arxiv_2302_09547.uavComputeEnergy`,
  `Papers.arxiv_2302_09547.offloadBitsUAV`, `Papers.arxiv_2302_09547.offloadEnergyUAV`:
  computation bit budgets and energy consumptions across ground users, aerial MEC, and aerial
  relay offloading.
- `Papers.arxiv_2302_09547.sinrGU`, `Papers.arxiv_2302_09547.sinrEve`,
  `Papers.arxiv_2302_09547.downloadEnergy`, `Papers.arxiv_2302_09547.energyGU`,
  `Papers.arxiv_2302_09547.energyUAV`: multicast download SINRs with artificial noise and
  per-slot ground-user and UAV energy totals.
- `Papers.arxiv_2302_09547.ScheduleP1`, `Papers.arxiv_2302_09547.objectiveP1`,
  `Papers.arxiv_2302_09547.IsFeasibleP1`,
  `Papers.arxiv_2302_09547.exists_remaining_trajectory_of_rem_dist_le`,
  `Papers.arxiv_2302_09547.isTrajectory_step_le_of_feasibleP1_slots`,
  `Papers.arxiv_2302_09547.IsFixedTimeSlotP1`,
  `Papers.arxiv_2302_09547.sInf_objectiveP1_le_fixedTimeSlot`: Problem $\mathbf{P}_1$,
  reachability and multi-slot trajectory stitching, and dominance over the fixed time-slot
  scheduling benchmark.

## Source correspondence

Compiled source `UAV_MEC_save.tex` (`arXiv:2302.09547v1`):
- Eq.  (line 142) & velocity/propulsion lines 146–155:
  `IsTrajectoryBoundary`, `uavVelocity`, `propulsionPower`.
- Imperfect CSI & bounded channel-error ellipsoids (lines 161–174):
  `channelVec`, `channelEllipsoid`.
- LoS channel vectors & UPA Kronecker steering vectors –,
  – (lines 176–220):
  `dist3D`, `verticalAoD`, `horizontalAoD`, `upaRowVec`, `upaColVec`, `upaSteeringVec`,
  `upaSteeringAt`, `losChannel`.
- Time-slot division  & local/offloading/UAV computing , ,
   (lines 234–300):
  `hatDeltaT`, `slotTaskBits`, `localBits`, `localEnergy`, `offloadBitsGU`, `offloadEnergyGU`,
  `uavComputeBits`, `uavComputeEnergy`, `offloadBitsUAV`, `offloadEnergyUAV`.
- Download SINRs ,  & energy – (lines 305–375):
  `sinrGU`, `sinrEve`, `downloadEnergy`, `energyGU`, `energyUAV`, `ScheduleP1`, `objectiveP1`,
  `IsFeasibleP1`, `exists_remaining_trajectory_of_rem_dist_le`,
  `isTrajectory_step_le_of_feasibleP1_slots`.
- Fixed time-slot benchmark comparison (Section IV, line 1015):
  `IsFixedTimeSlotP1`, `isFeasibleP1_of_isFixedTimeSlotP1`, `sInf_objectiveP1_le_fixedTimeSlot`.

## Formalization Notes

None in Section II. See `README.md#formalization-notes` for Section III items.
-/

@[expose] public section

namespace Papers.arxiv_2302_09547

open Matrix
open scoped ComplexOrder RealInnerProductSpace

/-! ### Spatial and UPA Antenna Carriers -/

/-- Horizontal 2D coordinate vector in `EuclideanSpace ℝ (Fin 2)`. -/
abbrev PlaneCoord : Type := EuclideanSpace ℝ (Fin 2)

/-- First horizontal coordinate of a planar point. -/
def xCoord (p : PlaneCoord) : ℝ := p.ofLp 0

/-- Second horizontal coordinate of a planar point. -/
def yCoord (p : PlaneCoord) : ℝ := p.ofLp 1

/-- Construct a horizontal 2D coordinate `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mkCoord (x y : ℝ) : PlaneCoord :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp]
theorem xCoord_mkCoord (x y : ℝ) : xCoord (mkCoord x y) = x := rfl

@[simp]
theorem yCoord_mkCoord (x y : ℝ) : yCoord (mkCoord x y) = y := rfl

/-- Squared Euclidean distance between planar points constructed via `mkCoord`. -/
theorem norm_sq_mkCoord_sub (x₁ y₁ x₂ y₂ : ℝ) :
    ‖mkCoord x₁ y₁ - mkCoord x₂ y₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [mkCoord, Fin.sum_univ_two]

/-- Antenna element index `(n_x, n_y)` of an `Nx × Ny` uniform planar array (UPA). -/
abbrev AntennaIdx (Nx Ny : ℕ) : Type := Fin Nx × Fin Ny

/-- Total number of UPA transmit antennas `N_T = Nx * Ny`. -/
def numAntennas (Nx Ny : ℕ) : ℕ := Nx * Ny

/-- Cardinality of `AntennaIdx Nx Ny` equals `numAntennas Nx Ny = Nx * Ny`. -/
theorem card_antennaIdx (Nx Ny : ℕ) :
    Fintype.card (AntennaIdx Nx Ny) = numAntennas Nx Ny := by
  simp [AntennaIdx, numAntennas]

/-- Squared Euclidean norm `(star v ⬝ᵥ v).re = ∑ i, Complex.normSq (v i)` of a complex vector. -/
def complexVecNormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i : ι, Complex.normSq (v i)

/-- Equivalence between `complexVecNormSq v` and the real part of the Hermitian inner product
`star v ⬝ᵥ v`. -/
theorem complexVecNormSq_eq_re_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    complexVecNormSq v = (star v ⬝ᵥ v).re := by
  simp only [complexVecNormSq, dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]

/-- Nonnegativity of the squared Euclidean norm of a complex vector. -/
theorem complexVecNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    0 ≤ complexVecNormSq v :=
  Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (v i)

/-! ### Multi-Antenna UAV-MEC Network Constants -/

/-- Physical, geometric, channel-uncertainty, and resource constants for a dual-function
multi-antenna UAV-assisted MEC network with `K` ground users, `M` eavesdroppers, `N` discrete time
slots, and an `Nx × Ny` UPA on the UAV. -/
@[ext]
structure Network (K M N Nx Ny : ℕ) where
  /-- Horizontal locations of the `K` ground users. -/
  u_gu : Fin K → PlaneCoord
  /-- Horizontal locations of the `M` eavesdroppers. -/
  u_eve : Fin M → PlaneCoord
  /-- Horizontal location of the ground MEC server. -/
  u_a : PlaneCoord
  /-- Initial horizontal location of the UAV. -/
  q_I : PlaneCoord
  /-- Final horizontal location of the UAV. -/
  q_F : PlaneCoord
  /-- Total UAV flight period `T`. -/
  T_period : ℝ
  /-- Constant UAV flight altitude `H`. -/
  H : ℝ
  /-- Duration `Δ_T` of each discrete time slot. -/
  deltaT : ℝ
  /-- Result gathering and multicast downloading duration `t_d` within each slot. -/
  t_d : ℝ
  /-- Blade profile power `P_0`. -/
  P_0 : ℝ
  /-- Induced hover power `P_H`. -/
  P_H : ℝ
  /-- Rotor blade tip speed `U_tip`. -/
  U_tip : ℝ
  /-- Air density `ρ_0`. -/
  rho_0 : ℝ
  /-- Rotor disc area `A`. -/
  A_disc : ℝ
  /-- Fuselage drag ratio `d_0`. -/
  d_0 : ℝ
  /-- Rotor solidity `s`. -/
  s_rot : ℝ
  /-- Mean rotor induced velocity in hover `v_0`. -/
  v_0 : ℝ
  /-- Carrier wavelength `λ_c`. -/
  lambda_c : ℝ
  /-- Inter-antenna spacing `b`. -/
  b_ant : ℝ
  /-- Speed of light `c`. -/
  c_light : ℝ
  /-- Carrier center frequency `f_c`. -/
  f_c : ℝ
  /-- Channel-error ellipsoid shaping matrices `C_k[n]` for the `K` ground users. -/
  C_gu : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ
  /-- Channel-error ellipsoid shaping matrices `C_{Eve,m}[n]` for the `M` eavesdroppers. -/
  C_eve : Fin M → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ
  /-- Channel-error ellipsoid shaping matrix `C_a[n]` for the ground MEC link. -/
  C_a : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ
  /-- System wireless bandwidth `B`. -/
  B : ℝ
  /-- Total computation task input bits `I_k` of ground user `k` over flight period `T`. -/
  I_bits : Fin K → ℝ
  /-- CPU cycles `D_k` required per task bit of ground user `k`. -/
  D_cyc : Fin K → ℝ
  /-- Effective switched capacitance coefficient `v_l` of each ground user's processor. -/
  v_l : ℝ
  /-- Effective switched capacitance coefficient `v_u` of the UAV MEC processor. -/
  v_u : ℝ
  /-- AWGN variance `σ_k²[n]` at ground user `k` and at the UAV uplink receiver. -/
  sigma_gu_sq : Fin K → ℝ
  /-- AWGN variance `σ_{Eve,m}²[n]` at eavesdropper `m`. -/
  sigma_eve_sq : Fin M → ℝ
  /-- AWGN variance `σ_a²[n]` at the ground MEC receiver. -/
  sigma_a_sq : ℝ
  /-- Maximum CPU frequency `f_{l,max}` of each ground user. -/
  f_l_max : ℝ
  /-- Maximum total CPU frequency `f_{u,max}` of the UAV MEC server. -/
  f_u_max : ℝ
  /-- Maximum transmit power `p_{l,max}` of each ground user. -/
  p_l_max : ℝ
  /-- Maximum transmit power `p_{u,max}` of the UAV. -/
  p_u_max : ℝ
  /-- Minimum download SINR threshold `Γ_req` required at each ground user. -/
  Gamma_req : ℝ
  /-- Maximum tolerable eavesdropper SINR threshold `Γ_seq` for information security. -/
  Gamma_seq : ℝ
  /-- Maximum horizontal speed `V_max` of the UAV. -/
  V_max : ℝ
  /-- Weighting factor `η` balancing ground-user energy and UAV energy. -/
  eta : ℝ

/-- Standing physical well-posedness assumptions on a `Network`: positive slot count `N > 0`,
positive flight altitude, slot durations with `t_d < Δ_T`, positive rotorcraft/carrier/noise/
task-cycle parameters, and positive definite Hermitian channel-error ellipsoid matrices. -/
structure Network.IsPhysical {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny) : Prop where
  /-- Strictly positive number of time slots `N > 0`. -/
  N_pos : 0 < N
  /-- Flight period equals `N * Δ_T`. -/
  period_eq : net.T_period = (N : ℝ) * net.deltaT
  /-- Strictly positive UAV altitude `H > 0`. -/
  H_pos : 0 < net.H
  /-- Strictly positive time-slot duration `Δ_T > 0`. -/
  deltaT_pos : 0 < net.deltaT
  /-- Nonnegative downloading sub-slot duration `0 ≤ t_d`. -/
  t_d_nonneg : 0 ≤ net.t_d
  /-- Downloading duration fits strictly inside the time slot (`t_d < Δ_T`). -/
  t_d_lt_deltaT : net.t_d < net.deltaT
  /-- Strictly positive blade profile power `P_0 > 0`. -/
  P_0_pos : 0 < net.P_0
  /-- Strictly positive induced hover power `P_H > 0`. -/
  P_H_pos : 0 < net.P_H
  /-- Strictly positive blade tip speed `U_tip > 0`. -/
  U_tip_pos : 0 < net.U_tip
  /-- Nonnegative air density `0 ≤ ρ_0`. -/
  rho_0_nonneg : 0 ≤ net.rho_0
  /-- Nonnegative rotor disc area `0 ≤ A`. -/
  A_disc_nonneg : 0 ≤ net.A_disc
  /-- Nonnegative fuselage drag ratio `0 ≤ d_0`. -/
  d_0_nonneg : 0 ≤ net.d_0
  /-- Nonnegative rotor solidity `0 ≤ s`. -/
  s_rot_nonneg : 0 ≤ net.s_rot
  /-- Strictly positive mean hover induced velocity `v_0 > 0`. -/
  v_0_pos : 0 < net.v_0
  /-- Strictly positive carrier wavelength `λ_c > 0`. -/
  lambda_c_pos : 0 < net.lambda_c
  /-- Strictly positive speed of light `c > 0`. -/
  c_light_pos : 0 < net.c_light
  /-- Strictly positive wireless bandwidth `B > 0`. -/
  B_pos : 0 < net.B
  /-- Nonnegative total task bits `0 ≤ I_k`. -/
  I_bits_nonneg : ∀ k, 0 ≤ net.I_bits k
  /-- Strictly positive CPU cycles per bit `D_k > 0`. -/
  D_cyc_pos : ∀ k, 0 < net.D_cyc k
  /-- Nonnegative ground-user chip capacitance `0 ≤ v_l`. -/
  v_l_nonneg : 0 ≤ net.v_l
  /-- Nonnegative UAV chip capacitance `0 ≤ v_u`. -/
  v_u_nonneg : 0 ≤ net.v_u
  /-- Strictly positive ground-user/UAV noise variances `σ_k² > 0`. -/
  sigma_gu_sq_pos : ∀ k, 0 < net.sigma_gu_sq k
  /-- Strictly positive eavesdropper noise variances `σ_{Eve,m}² > 0`. -/
  sigma_eve_sq_pos : ∀ m, 0 < net.sigma_eve_sq m
  /-- Strictly positive ground-MEC noise variance `σ_a² > 0`. -/
  sigma_a_sq_pos : 0 < net.sigma_a_sq
  /-- Positive definite Hermitian error ellipsoid matrices `C_k ≻ 0`. -/
  C_gu_posDef : ∀ k, (net.C_gu k).PosDef
  /-- Positive definite Hermitian error ellipsoid matrices `C_{Eve,m} ≻ 0`. -/
  C_eve_posDef : ∀ m, (net.C_eve m).PosDef
  /-- Positive definite Hermitian error ellipsoid matrix `C_a ≻ 0`. -/
  C_a_posDef : net.C_a.PosDef
  /-- Nonnegative ground-user maximum CPU frequency `0 ≤ f_{l,max}`. -/
  f_l_max_nonneg : 0 ≤ net.f_l_max
  /-- Strictly positive UAV maximum CPU frequency `f_{u,max} > 0`. -/
  f_u_max_pos : 0 < net.f_u_max
  /-- Strictly positive ground-user maximum transmit power `p_{l,max} > 0`. -/
  p_l_max_pos : 0 < net.p_l_max
  /-- Strictly positive UAV maximum transmit power `p_{u,max} > 0`. -/
  p_u_max_pos : 0 < net.p_u_max
  /-- Strictly positive required download SINR `Γ_req > 0`. -/
  Gamma_req_pos : 0 < net.Gamma_req
  /-- Strictly positive secrecy SINR threshold `Γ_seq > 0`. -/
  Gamma_seq_pos : 0 < net.Gamma_seq
  /-- Nonnegative maximum UAV speed `0 ≤ V_max`. -/
  V_max_nonneg : 0 ≤ net.V_max
  /-- Strictly positive UAV energy weight `η > 0`. -/
  eta_pos : 0 < net.eta

/-- Reference path-loss constant `ρ = (λ_c / (4π))²`. -/
noncomputable def Network.rho {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny) : ℝ :=
  (net.lambda_c / (4 * Real.pi)) ^ 2

/-- Effective offloading/computing sub-slot duration `Δ̂_T = Δ_T - t_d`. -/
def Network.hatDeltaT {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny) : ℝ :=
  net.deltaT - net.t_d

/-- Per-slot task bit requirement `Q_k = I_k / N` for ground user `k`. -/
noncomputable def Network.slotTaskBits {K M N Nx Ny : ℕ}
    (net : Network K M N Nx Ny) (k : Fin K) : ℝ :=
  net.I_bits k / (N : ℝ)

/-- Nonnegativity of the reference path-loss constant `ρ`. -/
theorem Network.rho_nonneg {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny) :
    0 ≤ net.rho :=
  sq_nonneg _

/-- Strict positivity of `ρ` under physical network assumptions. -/
theorem Network.IsPhysical.rho_pos {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) : 0 < net.rho := by
  unfold Network.rho
  positivity [hnet.lambda_c_pos, Real.pi_pos]

/-- Strict positivity of the offloading/computing duration `Δ̂_T = Δ_T - t_d`. -/
theorem Network.IsPhysical.hatDeltaT_pos {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) : 0 < net.hatDeltaT :=
  sub_pos.mpr hnet.t_d_lt_deltaT

/-! ### UAV Trajectory and Propulsion Power Model -/

/-- Discrete UAV trajectory endpoint condition `q 0 = q_I ∧ q (N + 1) = q_F` over
`Fin (N + 2) → PlaneCoord`. -/
def IsTrajectoryBoundary {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_traj : Fin (N + 2) → PlaneCoord) : Prop :=
  q_traj 0 = net.q_I ∧ q_traj (Fin.last (N + 1)) = net.q_F

/-- Horizontal velocity vector `v = (q - q_prev) / Δ_T` during a time slot. -/
noncomputable def uavVelocity {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q : PlaneCoord) : PlaneCoord :=
  net.deltaT⁻¹ • (q - q_prev)

/-- Norm of the slot velocity vector `‖(q - q_prev) / Δ_T‖` for `Δ_T > 0`. -/
theorem norm_uavVelocity {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hΔ : 0 < net.deltaT) (q_prev q : PlaneCoord) :
    ‖uavVelocity net q_prev q‖ = ‖q - q_prev‖ / net.deltaT := by
  rw [uavVelocity, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΔ.le), div_eq_inv_mul]

/-- Rotary-wing UAV propulsion power `P(s)` as a function of horizontal speed `s = ‖v[n]‖`:
`P_0 (1 + 3 s² / U_tip²) + (1/2) d_0 ρ_0 s_rot A s³ + P_H √(√(1 + s⁴ / (4 v_0⁴)) - s² / (2 v_0²))`.
-/
noncomputable def propulsionPower {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny) (s : ℝ) : ℝ :=
  net.P_0 * (1 + 3 * s ^ 2 / net.U_tip ^ 2) +
    (1 / 2 : ℝ) * net.d_0 * net.rho_0 * net.s_rot * net.A_disc * s ^ 3 +
    net.P_H * Real.sqrt (Real.sqrt (1 + s ^ 4 / (4 * net.v_0 ^ 4)) - s ^ 2 / (2 * net.v_0 ^ 2))

/-- Strict positivity of the induced-power radicand `√(1 + s⁴ / (4 v_0⁴)) - s² / (2 v_0²)` for any
nonzero hover velocity `v_0 ≠ 0`. -/
theorem inducedRadicand_pos {v_0 : ℝ} (hv₀ : v_0 ≠ 0) (s : ℝ) :
    0 < Real.sqrt (1 + s ^ 4 / (4 * v_0 ^ 4)) - s ^ 2 / (2 * v_0 ^ 2) := by
  have hden : 0 < 2 * v_0 ^ 2 := by positivity
  have hlt : s ^ 2 / (2 * v_0 ^ 2) < Real.sqrt (1 + s ^ 4 / (4 * v_0 ^ 4)) := by
    have hnonneg : 0 ≤ s ^ 2 / (2 * v_0 ^ 2) := by positivity
    rw [← Real.sqrt_sq hnonneg]
    apply Real.sqrt_lt_sqrt (sq_nonneg _)
    have hsq : (s ^ 2 / (2 * v_0 ^ 2)) ^ 2 = s ^ 4 / (4 * v_0 ^ 4) := by ring
    linarith
  linarith

/-- Nonnegativity of UAV propulsion power `P(s)` for nonnegative speed `s ≥ 0`. -/
theorem propulsionPower_nonneg {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ propulsionPower net s := by
  unfold propulsionPower
  have h1 : 0 ≤ net.P_0 * (1 + 3 * s ^ 2 / net.U_tip ^ 2) := by
    positivity [hnet.P_0_pos, hnet.U_tip_pos]
  have h2 : 0 ≤ (1 / 2 : ℝ) * net.d_0 * net.rho_0 * net.s_rot * net.A_disc * s ^ 3 := by
    have := hnet.d_0_nonneg
    have := hnet.rho_0_nonneg
    have := hnet.s_rot_nonneg
    have := hnet.A_disc_nonneg
    positivity
  have h3 : 0 ≤ net.P_H * Real.sqrt
      (Real.sqrt (1 + s ^ 4 / (4 * net.v_0 ^ 4)) - s ^ 2 / (2 * net.v_0 ^ 2)) :=
    mul_nonneg hnet.P_H_pos.le (Real.sqrt_nonneg _)
  linarith

/-! ### Bounded Imperfect CSI Model and UPA LoS Channel Model -/

/-- Bounded channel-error ellipsoid `{e | Re(eᴴ C e) ≤ 1}` shaped by `C`. -/
def channelEllipsoid {ι : Type*} [Fintype ι] (C : Matrix ι ι ℂ) : Set (ι → ℂ) :=
  {e | (star e ⬝ᵥ C *ᵥ e).re ≤ 1}

@[simp]
theorem mem_channelEllipsoid_iff {ι : Type*} [Fintype ι] (C : Matrix ι ι ℂ) (e : ι → ℂ) :
    e ∈ channelEllipsoid C ↔ (star e ⬝ᵥ C *ᵥ e).re ≤ 1 := Iff.rfl

/-- The zero channel-error vector always belongs to `channelEllipsoid C`. -/
theorem zero_mem_channelEllipsoid {ι : Type*} [Fintype ι] (C : Matrix ι ι ℂ) :
    (0 : ι → ℂ) ∈ channelEllipsoid C := by
  simp [channelEllipsoid]

/-- Realized channel vector `h = h̄ + e` combining channel estimate `h_bar` and error `e`. -/
def channelVec {ι : Type*} (h_bar e : ι → ℂ) : ι → ℂ := h_bar + e

@[simp]
theorem channelVec_apply {ι : Type*} (h_bar e : ι → ℂ) (i : ι) :
    channelVec h_bar e i = h_bar i + e i := rfl

/-- Three-dimensional Euclidean link distance `d(q, u) = √(‖q - u‖² + H²)` between a UAV at
horizontal coordinate `q` and altitude `H` and a ground node at `(u, 0)`. -/
noncomputable def dist3D (H : ℝ) (q u : PlaneCoord) : ℝ :=
  Real.sqrt (‖q - u‖ ^ 2 + H ^ 2)

/-- Squared 3D link distance identity `dist3D H q u ^ 2 = ‖q - u‖ ^ 2 + H ^ 2`. -/
theorem dist3D_sq (H : ℝ) (q u : PlaneCoord) :
    dist3D H q u ^ 2 = ‖q - u‖ ^ 2 + H ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Strict positivity of `dist3D H q u` whenever the altitude `H` is nonzero. -/
theorem dist3D_pos {H : ℝ} (hH : H ≠ 0) (q u : PlaneCoord) :
    0 < dist3D H q u :=
  Real.sqrt_pos.mpr (by positivity [sq_pos_of_ne_zero hH])

/-- Vertical angle of departure `ϖ = arcsin(H / √(H² + ‖q - u‖²))`. -/
noncomputable def verticalAoD (H : ℝ) (q u : PlaneCoord) : ℝ :=
  Real.arcsin (H / Real.sqrt (H ^ 2 + ‖q - u‖ ^ 2))

/-- Horizontal angle of departure `ϕ = arccos((y_q - y_u) / ‖q - u‖)`. -/
noncomputable def horizontalAoD (q u : PlaneCoord) : ℝ :=
  Real.arccos ((yCoord q - yCoord u) / ‖q - u‖)

/-- Row factor `(1, …, exp(-j (2π b f_c / c) sin ϖ (n_x - 1) cos ϕ))` of the UPA steering vector. -/
noncomputable def upaRowVec {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (varpi phi : ℝ) (ix : Fin Nx) : ℂ :=
  Complex.exp (-Complex.I *
    ((2 * Real.pi * net.b_ant * net.f_c / net.c_light *
      Real.sin varpi * (ix.1 : ℝ) * Real.cos phi : ℝ) : ℂ))

/-- Column factor `(1, …, exp(-j (2π b f_c / c) sin ϖ (n_y - 1) sin ϕ))` of the UPA steering
vector. -/
noncomputable def upaColVec {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (varpi phi : ℝ) (iy : Fin Ny) : ℂ :=
  Complex.exp (-Complex.I *
    ((2 * Real.pi * net.b_ant * net.f_c / net.c_light *
      Real.sin varpi * (iy.1 : ℝ) * Real.sin phi : ℝ) : ℂ))

/-- Kronecker-product UPA steering vector `a = a_row ⊗ a_col` indexed by `AntennaIdx Nx Ny`. -/
noncomputable def upaSteeringVec {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (varpi phi : ℝ) (idx : AntennaIdx Nx Ny) : ℂ :=
  upaRowVec net varpi phi idx.1 * upaColVec net varpi phi idx.2

@[simp]
theorem norm_upaSteeringVec {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (varpi phi : ℝ) (idx : AntennaIdx Nx Ny) :
    ‖upaSteeringVec net varpi phi idx‖ = 1 := by
  unfold upaSteeringVec upaRowVec upaColVec
  have hexp (θ : ℝ) : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
    have hrew : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hexp, hexp, mul_one]

@[simp]
theorem normSq_upaSteeringVec {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (varpi phi : ℝ) (idx : AntennaIdx Nx Ny) :
    Complex.normSq (upaSteeringVec net varpi phi idx) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_upaSteeringVec, one_pow]

/-- Every UPA steering vector has squared Euclidean norm equal to the antenna count `Nx * Ny`. -/
@[simp]
theorem complexVecNormSq_upaSteeringVec {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (varpi phi : ℝ) :
    complexVecNormSq (upaSteeringVec net varpi phi) = (numAntennas Nx Ny : ℝ) := by
  simp [complexVecNormSq, numAntennas]

/-- UPA steering vector toward ground coordinate `u` evaluated at AoDs from reference UAV position
`q_ref` (equal to `q[n-1]` under the small-slot AoD approximation). -/
noncomputable def upaSteeringAt {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_ref u : PlaneCoord) : AntennaIdx Nx Ny → ℂ :=
  upaSteeringVec net (verticalAoD net.H q_ref u) (horizontalAoD q_ref u)

@[simp]
theorem complexVecNormSq_upaSteeringAt {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_ref u : PlaneCoord) :
    complexVecNormSq (upaSteeringAt net q_ref u) = (numAntennas Nx Ny : ℝ) :=
  complexVecNormSq_upaSteeringVec net _ _

/-- Line-of-sight channel estimate `h̄(q, u) = (√ρ / √(‖q - u‖² + H²)) • a` for a UAV at horizontal
position `q` and steering vector `a`. -/
noncomputable def losChannel {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q u : PlaneCoord) (a : AntennaIdx Nx Ny → ℂ) : AntennaIdx Nx Ny → ℂ :=
  ((Real.sqrt net.rho / dist3D net.H q u : ℝ) : ℂ) • a

/-! ### Computation, Offloading, Multicast Downloading SINR, and Energy Model -/

/-- Local computation task bits `l_{l,k} = (f_{l,k} / D_k) Δ̂_T` finished at ground user `k`. -/
noncomputable def localBits {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (k : Fin K) (f_lk : ℝ) : ℝ :=
  (f_lk / net.D_cyc k) * net.hatDeltaT

/-- Local computing energy consumption `E_{l,k} = v_l f_{l,k}³ Δ̂_T` at ground user `k`. -/
def localEnergy {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny) (f_lk : ℝ) : ℝ :=
  net.v_l * f_lk ^ 3 * net.hatDeltaT

/-- Task bits `l_{o,k} = θ_k Δ̂_T B log₂(1 + p_k ‖h_k‖² / σ_k²)` offloaded from ground user `k` to
the UAV under channel vector `h_k`. -/
noncomputable def offloadBitsGU {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (k : Fin K) (theta_k p_k : ℝ) (h_k : AntennaIdx Nx Ny → ℂ) : ℝ :=
  theta_k * net.hatDeltaT * net.B *
    Real.logb 2 (1 + p_k * complexVecNormSq h_k / net.sigma_gu_sq k)

/-- Offloading transmit energy consumption `E_{o,k} = θ_k Δ̂_T p_k` of ground user `k`. -/
def offloadEnergyGU {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny) (theta_k p_k : ℝ) : ℝ :=
  theta_k * net.hatDeltaT * p_k

/-- Task bits `l_{u,k} = (f_{u,k} / D_k) θ_a Δ̂_T` of ground user `k` computed at the UAV MEC. -/
noncomputable def uavComputeBits {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (k : Fin K) (theta_a f_uk : ℝ) : ℝ :=
  (f_uk / net.D_cyc k) * theta_a * net.hatDeltaT

/-- Computing energy `E_{u,k} = v_u f_{u,k}³ θ_a Δ̂_T` at the UAV MEC for ground user `k`. -/
def uavComputeEnergy {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (theta_a f_uk : ℝ) : ℝ :=
  net.v_u * f_uk ^ 3 * theta_a * net.hatDeltaT

/-- Task bits `l_{o,u} = θ_a Δ̂_T B log₂(1 + |h_aᴴ w_a|² / σ_a²)` offloaded from the UAV relay to
the ground MEC server. -/
noncomputable def offloadBitsUAV {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (theta_a : ℝ) (w_a h_a : AntennaIdx Nx Ny → ℂ) : ℝ :=
  theta_a * net.hatDeltaT * net.B *
    Real.logb 2 (1 + Complex.normSq (star h_a ⬝ᵥ w_a) / net.sigma_a_sq)

/-- Offloading energy consumption `E_{o,u} = θ_a Δ̂_T w_aᴴ w_a` of the UAV relay. -/
def offloadEnergyUAV {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (theta_a : ℝ) (w_a : AntennaIdx Nx Ny → ℂ) : ℝ :=
  theta_a * net.hatDeltaT * complexVecNormSq w_a

/-- Download SINR `Γ_k` at ground user `k` under channel `h_k`, multicast beamformers `w`, and
artificial noise covariance `Z`. -/
noncomputable def sinrGU {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (k : Fin K) (w : Fin K → AntennaIdx Nx Ny → ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (h_k : AntennaIdx Nx Ny → ℂ) : ℝ :=
  Complex.normSq (star h_k ⬝ᵥ w k) /
    (net.sigma_gu_sq k +
      (∑ j ∈ Finset.univ.erase k, Complex.normSq (star h_k ⬝ᵥ w j)) +
      (star h_k ⬝ᵥ Z *ᵥ h_k).re)

/-- Download SINR `Γ_{m,k}` at eavesdropper `m` for intercepting ground user `k`'s computation
result under channel `h_eve`, multicast beamformers `w`, and artificial noise covariance `Z`. -/
noncomputable def sinrEve {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (m : Fin M) (k : Fin K) (w : Fin K → AntennaIdx Nx Ny → ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (h_eve : AntennaIdx Nx Ny → ℂ) : ℝ :=
  Complex.normSq (star h_eve ⬝ᵥ w k) /
    (net.sigma_eve_sq m +
      (∑ j ∈ Finset.univ.erase k, Complex.normSq (star h_eve ⬝ᵥ w j)) +
      (star h_eve ⬝ᵥ Z *ᵥ h_eve).re)

/-- Strict positivity of the download SINR denominator at ground user `k` whenever `σ_k² > 0` and
`Z ⪰ 0`. -/
theorem sinrGU_denom_pos {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny} {k : Fin K}
    (hσ : 0 < net.sigma_gu_sq k) (w : Fin K → AntennaIdx Nx Ny → ℂ)
    {Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ} (hZ : Z.PosSemidef)
    (h_k : AntennaIdx Nx Ny → ℂ) :
    0 < net.sigma_gu_sq k +
      (∑ j ∈ Finset.univ.erase k, Complex.normSq (star h_k ⬝ᵥ w j)) +
      (star h_k ⬝ᵥ Z *ᵥ h_k).re := by
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, Complex.normSq (star h_k ⬝ᵥ w j) :=
    Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
  have hZre : 0 ≤ (star h_k ⬝ᵥ Z *ᵥ h_k).re := hZ.re_dotProduct_nonneg h_k
  linarith

/-- Strict positivity of the download SINR denominator at eavesdropper `m` whenever
`σ_{Eve,m}² > 0` and `Z ⪰ 0`. -/
theorem sinrEve_denom_pos {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    {m : Fin M} (k : Fin K) (hσ : 0 < net.sigma_eve_sq m)
    (w : Fin K → AntennaIdx Nx Ny → ℂ)
    {Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ} (hZ : Z.PosSemidef)
    (h_eve : AntennaIdx Nx Ny → ℂ) :
    0 < net.sigma_eve_sq m +
      (∑ j ∈ Finset.univ.erase k, Complex.normSq (star h_eve ⬝ᵥ w j)) +
      (star h_eve ⬝ᵥ Z *ᵥ h_eve).re := by
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, Complex.normSq (star h_eve ⬝ᵥ w j) :=
    Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
  have hZre : 0 ≤ (star h_eve ⬝ᵥ Z *ᵥ h_eve).re := hZ.re_dotProduct_nonneg h_eve
  linarith

/-- Multicast result downloading energy `E_d = t_d (∑_k w_kᴴ w_k + Re(Tr(Z)))`. -/
def downloadEnergy {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (w : Fin K → AntennaIdx Nx Ny → ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) : ℝ :=
  net.t_d * ((∑ k : Fin K, complexVecNormSq (w k)) + (Matrix.trace Z).re)

/-- Total energy consumption `E_I = ∑_k (E_{l,k} + E_{o,k})` of all ground users in one slot. -/
def energyGU {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (f_l theta p : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (localEnergy net (f_l k) + offloadEnergyGU net (theta k) (p k))

/-- Total energy consumption `E_U = ∑_k E_{u,k} + E_{o,u} + E_d + P(‖v‖) Δ_T` of the UAV in one
slot. -/
noncomputable def energyUAV {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q : PlaneCoord) (theta_a : ℝ) (f_u : Fin K → ℝ)
    (w_a : AntennaIdx Nx Ny → ℂ) (w : Fin K → AntennaIdx Nx Ny → ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) : ℝ :=
  (∑ k : Fin K, uavComputeEnergy net theta_a (f_u k)) +
    offloadEnergyUAV net theta_a w_a +
    downloadEnergy net w Z +
    propulsionPower net ‖uavVelocity net q_prev q‖ * net.deltaT

/-! ### Problem $\mathbf{P}_1$: Joint Resource, Beamforming, AN, and Trajectory Optimization -/

/-- Single-slot decision variables `(F, Θ, P, W, q[n])` of Problem $\mathbf{P}_1$. -/
@[ext]
structure ScheduleP1 (K Nx Ny : ℕ) where
  /-- Ground-user local CPU frequencies `f_{l,k}[n]`. -/
  f_l : Fin K → ℝ
  /-- UAV MEC CPU frequencies `f_{u,k}[n]` allocated to each ground user. -/
  f_u : Fin K → ℝ
  /-- Ground-user offloading time-sharing ratios `θ_k[n]`. -/
  theta : Fin K → ℝ
  /-- UAV computing/offloading time-sharing ratio `θ_a[n]`. -/
  theta_a : ℝ
  /-- Ground-user offloading transmit powers `p_k[n]`. -/
  p : Fin K → ℝ
  /-- Multicast download beamforming vectors `w_k[n]` from UAV to ground users. -/
  w : Fin K → AntennaIdx Nx Ny → ℂ
  /-- Relay offloading beamforming vector `w_a[n]` from UAV to ground MEC. -/
  w_a : AntennaIdx Nx Ny → ℂ
  /-- Artificial noise covariance matrix `Z[n]`. -/
  Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ
  /-- Horizontal UAV coordinate `q[n]` in slot `n`. -/
  q : PlaneCoord

/-- Weighted total slot energy consumption `E_I[n] + η E_U[n]` minimized by Problem $\mathbf{P}_1$.
-/
noncomputable def objectiveP1 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (S : ScheduleP1 K Nx Ny) : ℝ :=
  energyGU net S.f_l S.theta S.p +
    net.eta * energyUAV net q_prev S.q S.theta_a S.f_u S.w_a S.w S.Z

/-- Feasibility predicate of Problem $\mathbf{P}_1$ in time slot `n` (`1 ≤ n ≤ N`) given the
preceding UAV horizontal position `q_prev = q[n - 1]` (using the slot-initial AoD steering vectors
`upaSteeringAt net q_prev` from the small-slot AoD model). -/
structure IsFeasibleP1 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (slotIdx : ℕ) (q_prev : PlaneCoord) (S : ScheduleP1 K Nx Ny) : Prop where
  /-- Time-slot index belongs to `{1, ..., N}`. -/
  slot_bounds : 1 ≤ slotIdx ∧ slotIdx ≤ N
  /-- Ground-user local CPU frequency bounds `0 ≤ f_{l,k} ≤ f_{l,max}`. -/
  f_l_bounds : ∀ k, 0 ≤ S.f_l k ∧ S.f_l k ≤ net.f_l_max
  /-- UAV total CPU frequency budget `∑_k f_{u,k} ≤ f_{u,max}`. -/
  f_u_sum_le : (∑ k : Fin K, S.f_u k) ≤ net.f_u_max
  /-- Ground-user transmit power bounds `0 ≤ p_k ≤ p_{l,max}`. -/
  p_bounds : ∀ k, 0 ≤ S.p k ∧ S.p k ≤ net.p_l_max
  /-- UAV relay beamforming power budget `w_aᴴ w_a ≤ p_{u,max}`. -/
  w_a_power_le : complexVecNormSq S.w_a ≤ net.p_u_max
  /-- UAV multicast + AN transmit power budget `∑_k w_kᴴ w_k + Re(Tr(Z)) ≤ p_{u,max}`. -/
  down_power_le : (∑ k : Fin K, complexVecNormSq (S.w k)) + (Matrix.trace S.Z).re ≤ net.p_u_max
  /-- Worst-case download SINR QoS requirement `Γ_k[n] ≥ Γ_req` across `e_k ∈ E_k[n]`. -/
  sinr_gu_ge : ∀ k e_k, e_k ∈ channelEllipsoid (net.C_gu k) →
    net.Gamma_req ≤ sinrGU net k S.w S.Z
      (channelVec (losChannel net S.q (net.u_gu k) (upaSteeringAt net q_prev (net.u_gu k))) e_k)
  /-- Worst-case download secrecy requirement `Γ_{m,k}[n] ≤ Γ_seq` across `e_{Eve,m} ∈ E_{Eve,m}`.
  -/
  sinr_eve_le : ∀ m k e_m, e_m ∈ channelEllipsoid (net.C_eve m) →
    sinrEve net m k S.w S.Z
      (channelVec (losChannel net S.q (net.u_eve m) (upaSteeringAt net q_prev (net.u_eve m))) e_m)
      ≤ net.Gamma_seq
  /-- Per-slot UAV displacement bound `‖q[n] - q[n - 1]‖ ≤ V_max Δ_T`. -/
  step_dist_le : ‖S.q - q_prev‖ ≤ net.V_max * net.deltaT
  /-- Remaining-horizon reachability bound `‖q[n] - q_F‖ ≤ (N - n + 1) V_max Δ_T`. -/
  rem_dist_le : ‖S.q - net.q_F‖ ≤ ((N : ℝ) - (slotIdx : ℝ) + 1) * net.V_max * net.deltaT
  /-- Nonnegativity of time-sharing ratios and UAV CPU frequencies. -/
  nonneg_vars : (∀ k, 0 ≤ S.theta k) ∧ 0 ≤ S.theta_a ∧ ∀ k, 0 ≤ S.f_u k
  /-- Positive semidefiniteness `Z ⪰ 0` of the artificial noise covariance matrix. -/
  Z_posSemidef : S.Z.PosSemidef
  /-- Time-division simplex constraint `∑_k θ_k + θ_a ≤ 1`. -/
  time_sum_le : (∑ k : Fin K, S.theta k) + S.theta_a ≤ 1
  /-- Worst-case ground-user offloading QoS `l_{o,k} ≥ Q_k - l_{l,k}` across `e_k ∈ E_k[n]`. -/
  offload_gu_ge : ∀ k e_k, e_k ∈ channelEllipsoid (net.C_gu k) →
    net.slotTaskBits k - localBits net k (S.f_l k) ≤
      offloadBitsGU net k (S.theta k) (S.p k)
        (channelVec (losChannel net S.q (net.u_gu k) (upaSteeringAt net q_prev (net.u_gu k))) e_k)
  /-- Worst-case UAV relay offloading `l_{o,u} ≥ ∑_k (Q_k - l_{l,k} - l_{u,k})` across `e_a ∈ E_a`.
  -/
  offload_uav_ge : ∀ e_a, e_a ∈ channelEllipsoid net.C_a →
    (∑ k : Fin K, (net.slotTaskBits k - localBits net k (S.f_l k) -
        uavComputeBits net k S.theta_a (S.f_u k))) ≤
      offloadBitsUAV net S.theta_a S.w_a
        (channelVec (losChannel net S.q net.u_a (upaSteeringAt net q_prev net.u_a)) e_a)
  /-- Nonnegativity of residual relay task bits `Q_k ≥ l_{l,k} + l_{u,k}`. -/
  task_split_le : ∀ k,
    localBits net k (S.f_l k) + uavComputeBits net k S.theta_a (S.f_u k) ≤ net.slotTaskBits k

/-- Nonnegativity of the weighted slot energy `objectiveP1` for every feasible schedule of
Problem $\mathbf{P}_1$. -/
theorem objectiveP1_nonneg {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) {slotIdx : ℕ} {q_prev : PlaneCoord} {S : ScheduleP1 K Nx Ny}
    (hS : IsFeasibleP1 net slotIdx q_prev S) :
    0 ≤ objectiveP1 net q_prev S := by
  unfold objectiveP1 energyGU energyUAV localEnergy offloadEnergyGU
    uavComputeEnergy offloadEnergyUAV downloadEnergy
  have hhat : 0 ≤ net.hatDeltaT := hnet.hatDeltaT_pos.le
  have hgu : 0 ≤ ∑ k : Fin K,
      (net.v_l * S.f_l k ^ 3 * net.hatDeltaT + S.theta k * net.hatDeltaT * S.p k) := by
    refine Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_
    · exact mul_nonneg (mul_nonneg hnet.v_l_nonneg (pow_nonneg (hS.f_l_bounds k).1 3)) hhat
    · exact mul_nonneg (mul_nonneg (hS.nonneg_vars.1 k) hhat) (hS.p_bounds k).1
  have hu_comp : 0 ≤ ∑ k : Fin K, net.v_u * S.f_u k ^ 3 * S.theta_a * net.hatDeltaT := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    exact mul_nonneg (mul_nonneg
      (mul_nonneg hnet.v_u_nonneg (pow_nonneg (hS.nonneg_vars.2.2 k) 3)) hS.nonneg_vars.2.1) hhat
  have hu_off : 0 ≤ S.theta_a * net.hatDeltaT * complexVecNormSq S.w_a :=
    mul_nonneg (mul_nonneg hS.nonneg_vars.2.1 hhat) (complexVecNormSq_nonneg _)
  have hu_down : 0 ≤ net.t_d * ((∑ k : Fin K, complexVecNormSq (S.w k)) +
      (Matrix.trace S.Z).re) := by
    refine mul_nonneg hnet.t_d_nonneg (add_nonneg ?_ ?_)
    · exact Finset.sum_nonneg fun k _ ↦ complexVecNormSq_nonneg _
    · have htr := hS.Z_posSemidef.trace_nonneg
      exact (Complex.nonneg_iff.mp htr).1
  have hu_prop : 0 ≤ propulsionPower net ‖uavVelocity net q_prev S.q‖ * net.deltaT :=
    mul_nonneg (propulsionPower_nonneg hnet (norm_nonneg _)) hnet.deltaT_pos.le
  have hu : 0 ≤ net.eta * ((∑ k : Fin K, net.v_u * S.f_u k ^ 3 * S.theta_a * net.hatDeltaT) +
      S.theta_a * net.hatDeltaT * complexVecNormSq S.w_a +
      net.t_d * ((∑ k : Fin K, complexVecNormSq (S.w k)) + (Matrix.trace S.Z).re) +
      propulsionPower net ‖uavVelocity net q_prev S.q‖ * net.deltaT) :=
    mul_nonneg hnet.eta_pos.le (by linarith)
  linarith

/-- Reachability guarantee of constraint `(\ref{23j})`: from any slot `slotIdx ∈ {1, ..., N}` and
horizontal coordinate `q` satisfying `‖q - q_F‖ ≤ (N - slotIdx + 1) V_max Δ_T`, there exists a
discrete remaining path `p : Fin (N - slotIdx + 2) → PlaneCoord` from `q` to `q_F` whose every step
satisfies the maximum displacement bound `V_max Δ_T`. -/
theorem exists_remaining_trajectory_of_rem_dist_le {K M N Nx Ny : ℕ}
    {net : Network K M N Nx Ny} {slotIdx : ℕ} (hslot : 1 ≤ slotIdx ∧ slotIdx ≤ N)
    {q : PlaneCoord}
    (hrem : ‖q - net.q_F‖ ≤ ((N : ℝ) - (slotIdx : ℝ) + 1) * net.V_max * net.deltaT) :
    ∃ p : Fin (N - slotIdx + 2) → PlaneCoord,
      p 0 = q ∧ p (Fin.last (N - slotIdx + 1)) = net.q_F ∧
      ∀ i : Fin (N - slotIdx + 1), ‖p i.succ - p i.castSucc‖ ≤ net.V_max * net.deltaT := by
  let m : ℕ := N - slotIdx + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_cast : (m : ℝ) = (N : ℝ) - (slotIdx : ℝ) + 1 := by
    simp only [m, Nat.cast_add, Nat.cast_sub hslot.2, Nat.cast_one]
  let p : Fin (m + 1) → PlaneCoord :=
    fun j ↦ q + (((j.1 : ℝ) / (m : ℝ)) : ℝ) • (net.q_F - q)
  refine ⟨p, ?_, ?_, fun i ↦ ?_⟩
  · simp [p]
  · change q + ((m : ℝ) / (m : ℝ)) • (net.q_F - q) = net.q_F
    rw [div_self hm_pos.ne', one_smul, add_sub_cancel]
  · have hdiff : p i.succ - p i.castSucc = ((1 / (m : ℝ)) : ℝ) • (net.q_F - q) := by
      dsimp only [p, Fin.val_succ, Fin.val_castSucc]
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev, one_div,
      inv_mul_le_iff₀ hm_pos, hm_cast, ← mul_assoc]
    exact hrem

/-- Multi-slot trajectory stitching: solving Problem $\mathbf{P}_1$ sequentially across slots
`n = 1, ..., N` along a trajectory `q_traj` with endpoints `q_I` and `q_F` ensures that every
consecutive displacement `‖q_traj[i + 1] - q_traj[i]‖` (including the final step to `q_F`) obeys
the maximum speed bound `V_max Δ_T`. -/
theorem isTrajectory_step_le_of_feasibleP1_slots {K M N Nx Ny : ℕ}
    {net : Network K M N Nx Ny} (hN : 0 < N)
    {q_traj : Fin (N + 2) → PlaneCoord} (hbdy : IsTrajectoryBoundary net q_traj)
    {S : Fin N → ScheduleP1 K Nx Ny}
    (hS : ∀ n : Fin N,
      IsFeasibleP1 net (n.1 + 1) (q_traj n.castSucc.castSucc) (S n) ∧
        q_traj n.succ.castSucc = (S n).q) :
    ∀ i : Fin (N + 1), ‖q_traj i.succ - q_traj i.castSucc‖ ≤ net.V_max * net.deltaT := by
  intro i
  by_cases hi : i.1 < N
  · let n : Fin N := ⟨i.1, hi⟩
    have hi_cast : i.castSucc = n.castSucc.castSucc := Fin.ext rfl
    have hi_succ : i.succ = n.succ.castSucc := Fin.ext rfl
    rw [hi_cast, hi_succ, (hS n).2]
    exact (hS n).1.step_dist_le
  · have hi_eq : i.1 = N := by omega
    let n : Fin N := ⟨N - 1, by omega⟩
    have hn_succ : i.castSucc = n.succ.castSucc := Fin.ext (by simp [n]; omega)
    have hi_last : i.succ = Fin.last (N + 1) := Fin.ext (by simp; omega)
    rw [hi_last, hbdy.2, hn_succ, (hS n).2, norm_sub_rev]
    have hrem := (hS n).1.rem_dist_le
    have hcoeff : ((N : ℝ) - ((n.1 + 1 : ℕ) : ℝ) + 1) = 1 := by
      have : n.1 + 1 = N := by simp [n]; omega
      rw [this]; ring
    rw [hcoeff, one_mul] at hrem
    exact hrem

/-! ### Fixed Time-Slot Benchmark Restriction -/

/-- Fixed time-slot benchmark restriction (`θ_a = 1/2` and `θ_k = 1 / (2 K)`) compared against
joint time-slot optimization. -/
def IsFixedTimeSlotP1 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (slotIdx : ℕ) (q_prev : PlaneCoord) (S : ScheduleP1 K Nx Ny) : Prop :=
  IsFeasibleP1 net slotIdx q_prev S ∧
    S.theta_a = (1 / 2 : ℝ) ∧ ∀ k : Fin K, S.theta k = 1 / (2 * (K : ℝ))

/-- Every feasible fixed time-slot schedule is feasible for Problem $\mathbf{P}_1`. -/
theorem isFeasibleP1_of_isFixedTimeSlotP1 {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    {slotIdx : ℕ} {q_prev : PlaneCoord} {S : ScheduleP1 K Nx Ny}
    (hS : IsFixedTimeSlotP1 net slotIdx q_prev S) :
    IsFeasibleP1 net slotIdx q_prev S :=
  hS.1

/-- Optimal energy consumption under joint time-slot scheduling (`IsFeasibleP1`) is never larger
than under the fixed time-slot benchmark (`IsFixedTimeSlotP1`), whenever the fixed-slot benchmark is
feasible and physical parameters hold. -/
theorem sInf_objectiveP1_le_fixedTimeSlot {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) {slotIdx : ℕ} {q_prev : PlaneCoord}
    (hne : (objectiveP1 net q_prev '' {S | IsFixedTimeSlotP1 net slotIdx q_prev S}).Nonempty) :
    sInf (objectiveP1 net q_prev '' {S | IsFeasibleP1 net slotIdx q_prev S}) ≤
      sInf (objectiveP1 net q_prev '' {S | IsFixedTimeSlotP1 net slotIdx q_prev S}) := by
  refine csInf_le_csInf ?_ hne (Set.image_mono fun S hS ↦ hS.1)
  refine ⟨0, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  exact objectiveP1_nonneg hnet hS

end Papers.arxiv_2302_09547
