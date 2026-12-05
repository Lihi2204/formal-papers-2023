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

public import PaperLib.Optimization.Conic.ComplexSLemma
public import Papers.arxiv_2302_09547.SystemModel

/-!
# Reformulated Optimization Stages $\mathbf{P}_2$–$\mathbf{P}_7$

This module defines the decision carriers, intermediate matrices and objectives, first-order Taylor
surrogate functions, and feasibility predicates for Problems $\mathbf{P}_2$, $\mathbf{P}_3$,
$\mathbf{P}_4$, $\mathbf{P}_5$, $\mathbf{P}_6$, and $\mathbf{P}_7$ in Section III of Weihao Mao,
Ke Xiong, Yang Lu, Pingyi Fan, and Zhiguo Ding, *"Energy Consumption Minimization in Secure
Multi-antenna UAV-assisted MEC Networks with Channel Uncertainty"*, `arXiv:2302.09547v1`, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_09547.rankOneBeam`: rank-one beamforming covariance `w wᴴ`.
- `Papers.arxiv_2302_09547.X_req`, `Papers.arxiv_2302_09547.X_seq`: SINR-difference Hermitian
  matrices `Z + ∑_{j ≠ k} W_j - W_k / Γ_req` and `Z + ∑_{j ≠ k} W_j - W_k / Γ_seq`.
- `Papers.arxiv_2302_09547.ScheduleP2`, `Papers.arxiv_2302_09547.tau1`,
  `Papers.arxiv_2302_09547.IsFeasibleP2`: semidefinite relaxation Problem $\mathbf{P}_2$.
- `Papers.arxiv_2302_09547.lmiBlockGUOffload`, `Papers.arxiv_2302_09547.lmiBlockGUDown`,
  `Papers.arxiv_2302_09547.lmiBlockEveSecrecy`, `Papers.arxiv_2302_09547.lmiBlockUAVOffload`,
  `Papers.arxiv_2302_09547.ScheduleP3`, `Papers.arxiv_2302_09547.IsFeasibleP3`: S-procedure
  and decoupled block-LMI Problem $\mathbf{P}_3$.
- `Papers.arxiv_2302_09547.ScheduleP4`, `Papers.arxiv_2302_09547.tau2`,
  `Papers.arxiv_2302_09547.IsFeasibleP4`: exponential variable substitution Problem
  $\mathbf{P}_4$.
- `Papers.arxiv_2302_09547.ScheduleP5`, `Papers.arxiv_2302_09547.IsFeasibleP5`,
  `Papers.arxiv_2302_09547.IsFeasibleP5RawTypo`: auxiliary-variable Problem $\mathbf{P}_5$ (both
  the repaired secrecy-LMI formulation and the literal source cross-reference variant).
- `Papers.arxiv_2302_09547.ScheduleP6`, `Papers.arxiv_2302_09547.tau3`,
  `Papers.arxiv_2302_09547.IsFeasibleP6`,
  `Papers.arxiv_2302_09547.IsFeasibleP6UnconstrainedV2`: induced-power epigraph Problem
  $\mathbf{P}_6$.
- `Papers.arxiv_2302_09547.expLinearApprox`, `Papers.arxiv_2302_09547.chi1`,
  `Papers.arxiv_2302_09547.chi2`, `Papers.arxiv_2302_09547.chi3`,
  `Papers.arxiv_2302_09547.chi4`, `Papers.arxiv_2302_09547.chi5`,
  `Papers.arxiv_2302_09547.IsFeasibleP7`,
  `Papers.arxiv_2302_09547.IsFeasibleP7UnconstrainedV2`: first-order Taylor surrogates and convex
  inner-approximation subproblem $\mathbf{P}_7$.

## Source correspondence

Compiled source `UAV_MEC_save.tex` (`arXiv:2302.09547v1`):
- Eqs. , , , , –,
  , , ,  (lines 388–451):
  `rankOneBeam`, `X_req`, `X_seq`, `ScheduleP2`, `tau1`, `IsFeasibleP2`.
- Eqs. –, –, –,
  –, ,  (lines 452–624):
  `rescaledEllipsoid`, `lmiBlockGUOffload`, `lmiBlockGUDown`, `lmiBlockEveSecrecy`,
  `lmiBlockUAVOffload`, `ScheduleP3`, `IsFeasibleP3`.
- Eqs. –, ,  (lines 627–667):
  `ScheduleP4`, `tau2`, `IsFeasibleP4`.
- Eqs. , –, , ,
  (lines 668–731): `ScheduleP5`, `IsFeasibleP5`, `IsFeasibleP5RawTypo`.
- Eqs. –, , ,  (lines 732–776):
  `ScheduleP6`, `tau3`, `IsFeasibleP6`, `IsFeasibleP6UnconstrainedV2`.
- Eqs. , ,  (lines 777–844):
  `expLinearApprox`, `chi1`, `chi2`, `chi3`, `chi4`, `chi5`, `IsFeasibleP7`,
  `IsFeasibleP7UnconstrainedV2`.

## Formalization Notes

- In Problem $\mathbf{P}_5$ (`UAV_MEC_save.tex:726`), the constraint list cites `(\ref{31c})` a
  second time alongside `(\ref{40c})` instead of the secrecy LMI `(\ref{32c})` (which is present in
  $\mathbf{P}_4$, $\mathbf{P}_6$, and $\mathbf{P}_7$). `IsFeasibleP5` restores `(\ref{32c})`, while
  `IsFeasibleP5RawTypo` records the literal list for counterexample verification.
- In Problem $\mathbf{P}_6$ and Problem $\mathbf{P}_7$ (`UAV_MEC_save.tex:743, 810`), squaring the
  positive induced-power factor into `v_2² + ‖v‖² / v_0² ≥ 1 / v_2²` omits `0 < v_2`.
  `IsFeasibleP6` and `IsFeasibleP7` include `0 < v_2`, while `IsFeasibleP6UnconstrainedV2` and
  `IsFeasibleP7UnconstrainedV2` record the unconstrained variants for counterexample verification.
  See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_09547

open Matrix
open scoped ComplexOrder MatrixOrder RealInnerProductSpace

/-! ### Rank-One Beamforming Matrices and SINR Difference Matrices -/

/-- Rank-one Hermitian outer product `w wᴴ` (`vecMulVec w (star w)`) of a complex beamforming
vector `w`. -/
def rankOneBeam {ι : Type*} (w : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec w (star w)

@[simp]
theorem rankOneBeam_apply {ι : Type*} (w : ι → ℂ) (i j : ι) :
    rankOneBeam w i j = w i * star (w j) := rfl

/-- Hermitian SINR-QoS matrix `X_{k,req} = Z + ∑_{j ≠ k} W_j - (1 / Γ_req) • W_k`. -/
noncomputable def X_req {K Nx Ny : ℕ} (Gamma_req : ℝ) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) :
    Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ :=
  Z + (∑ j ∈ Finset.univ.erase k, W j) - (Gamma_req⁻¹ : ℝ) • W k

/-- Hermitian SINR-secrecy matrix `X_{k,seq} = Z + ∑_{j ≠ k} W_j - (1 / Γ_seq) • W_k`. -/
noncomputable def X_seq {K Nx Ny : ℕ} (Gamma_seq : ℝ) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) :
    Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ :=
  Z + (∑ j ∈ Finset.univ.erase k, W j) - (Gamma_seq⁻¹ : ℝ) • W k

/-! ### Problem $\mathbf{P}_2$: Semidefinite Relaxation (SDR) -/

/-- Decision variables `L_1` of the semidefinite relaxation Problem $\mathbf{P}_2$. -/
@[ext]
structure ScheduleP2 (K Nx Ny : ℕ) where
  /-- Ground-user local CPU frequencies `f_{l,k}`. -/
  f_l : Fin K → ℝ
  /-- UAV MEC CPU frequencies `f_{u,k}`. -/
  f_u : Fin K → ℝ
  /-- Ground-user offloading time-sharing ratios `θ_k`. -/
  theta : Fin K → ℝ
  /-- UAV computing/offloading time-sharing ratio `θ_a`. -/
  theta_a : ℝ
  /-- Ground-user offloading transmit powers `p_k`. -/
  p : Fin K → ℝ
  /-- Horizontal UAV coordinate `q[n]`. -/
  q : PlaneCoord
  /-- Worst-case scaled channel gain lower bounds `α_k` for ground-user offloading. -/
  alpha : Fin K → ℝ
  /-- Worst-case effective channel gain lower bound `α_a` for UAV relay offloading. -/
  alpha_a : ℝ
  /-- Relaxed multicast download beamforming covariance matrices `W_k`. -/
  W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ
  /-- Relaxed UAV relay beamforming covariance matrix `W_a`. -/
  W_a : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ
  /-- Artificial noise covariance matrix `Z`. -/
  Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ

/-- Objective function `τ_1(L_1)` of Problems $\mathbf{P}_2$ and $\mathbf{P}_3$. -/
noncomputable def tau1 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (L : ScheduleP2 K Nx Ny) : ℝ :=
  energyGU net L.f_l L.theta L.p +
    net.eta *
      ((∑ k : Fin K, uavComputeEnergy net L.theta_a (L.f_u k)) +
        L.theta_a * net.hatDeltaT * (Matrix.trace L.W_a).re +
        net.t_d * ((∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re) +
        propulsionPower net ‖uavVelocity net q_prev L.q‖ * net.deltaT)

/-- Quadratic worst-case GU offloading channel-gain expression in Problem $\mathbf{P}_2$. -/
noncomputable def guOffloadQuadRhs {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q : PlaneCoord) (k : Fin K) (p_k : ℝ)
    (e_k : AntennaIdx Nx Ny → ℂ) : ℝ :=
  let d_k := dist3D net.H q (net.u_gu k)
  let a_k := upaSteeringAt net q_prev (net.u_gu k)
  p_k * (net.rho * (numAntennas Nx Ny : ℝ) / d_k ^ 2 +
    2 * (star e_k ⬝ᵥ (((Real.sqrt net.rho / d_k : ℝ) : ℂ) • a_k)).re +
    (star e_k ⬝ᵥ e_k).re)

/-- Quadratic worst-case UAV relay offloading channel-gain expression in Problem $\mathbf{P}_2$. -/
noncomputable def uavOffloadQuadRhs {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q : PlaneCoord)
    (W_a : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (e_a : AntennaIdx Nx Ny → ℂ) : ℝ :=
  let d_a := dist3D net.H q net.u_a
  let a_a := upaSteeringAt net q_prev net.u_a
  net.rho * (star a_a ⬝ᵥ W_a *ᵥ a_a).re / d_a ^ 2 +
    2 * (star e_a ⬝ᵥ (((Real.sqrt net.rho / d_a : ℝ) : ℂ) • (W_a *ᵥ a_a))).re +
    (star e_a ⬝ᵥ W_a *ᵥ e_a).re

/-- Quadratic download SINR-QoS expression in Problem $\mathbf{P}_2$ (required `≤ 0`). -/
noncomputable def guSinrQuadLhs {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q : PlaneCoord) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (e_k : AntennaIdx Nx Ny → ℂ) : ℝ :=
  let d_k := dist3D net.H q (net.u_gu k)
  let a_k := upaSteeringAt net q_prev (net.u_gu k)
  let Xreq := X_req net.Gamma_req k W Z
  net.sigma_gu_sq k * d_k ^ 2 + net.rho * (star a_k ⬝ᵥ Xreq *ᵥ a_k).re +
    2 * (star e_k ⬝ᵥ (((d_k * Real.sqrt net.rho : ℝ) : ℂ) • (Xreq *ᵥ a_k))).re +
    d_k ^ 2 * (star e_k ⬝ᵥ Xreq *ᵥ e_k).re

/-- Quadratic download secrecy expression in Problem $\mathbf{P}_2$ (required `≥ 0`). -/
noncomputable def eveSecrecyQuadLhs {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q : PlaneCoord) (m : Fin M) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (e_m : AntennaIdx Nx Ny → ℂ) : ℝ :=
  let d_m := dist3D net.H q (net.u_eve m)
  let a_m := upaSteeringAt net q_prev (net.u_eve m)
  let Xseq := X_seq net.Gamma_seq k W Z
  net.sigma_eve_sq m * d_m ^ 2 + net.rho * (star a_m ⬝ᵥ Xseq *ᵥ a_m).re +
    2 * (star e_m ⬝ᵥ (((d_m * Real.sqrt net.rho : ℝ) : ℂ) • (Xseq *ᵥ a_m))).re +
    d_m ^ 2 * (star e_m ⬝ᵥ Xseq *ᵥ e_m).re

/-- Feasibility predicate of the semidefinite relaxation Problem $\mathbf{P}_2$. -/
structure IsFeasibleP2 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (slotIdx : ℕ) (q_prev : PlaneCoord) (L : ScheduleP2 K Nx Ny) : Prop where
  /-- Time-slot index belongs to `{1, ..., N}`. -/
  slot_bounds : 1 ≤ slotIdx ∧ slotIdx ≤ N
  /-- Positive semidefiniteness `W_a ⪰ 0`. -/
  W_a_posSemidef : L.W_a.PosSemidef
  /-- Positive semidefiniteness `W_k ⪰ 0` for all ground users `k`. -/
  W_posSemidef : ∀ k, (L.W k).PosSemidef
  /-- Positive semidefiniteness `Z ⪰ 0`. -/
  Z_posSemidef : L.Z.PosSemidef
  /-- Ground-user local CPU frequency bounds `0 ≤ f_{l,k} ≤ f_{l,max}`. -/
  f_l_bounds : ∀ k, 0 ≤ L.f_l k ∧ L.f_l k ≤ net.f_l_max
  /-- UAV total CPU frequency budget `∑_k f_{u,k} ≤ f_{u,max}`. -/
  f_u_sum_le : (∑ k : Fin K, L.f_u k) ≤ net.f_u_max
  /-- Ground-user transmit power bounds `0 ≤ p_k ≤ p_{l,max}`. -/
  p_bounds : ∀ k, 0 ≤ L.p k ∧ L.p k ≤ net.p_l_max
  /-- Per-slot UAV displacement bound `‖q - q_prev‖ ≤ V_max Δ_T`. -/
  step_dist_le : ‖L.q - q_prev‖ ≤ net.V_max * net.deltaT
  /-- Remaining-horizon reachability bound `‖q - q_F‖ ≤ (N - n + 1) V_max Δ_T`. -/
  rem_dist_le : ‖L.q - net.q_F‖ ≤ ((N : ℝ) - (slotIdx : ℝ) + 1) * net.V_max * net.deltaT
  /-- Nonnegativity of `θ_k`, `θ_a`, and `f_{u,k}`. -/
  nonneg_vars : (∀ k, 0 ≤ L.theta k) ∧ 0 ≤ L.theta_a ∧ ∀ k, 0 ≤ L.f_u k
  /-- Time-division simplex bound `∑_k θ_k + θ_a ≤ 1`. -/
  time_sum_le : (∑ k : Fin K, L.theta k) + L.theta_a ≤ 1
  /-- Residual task split bound `l_{l,k} + l_{u,k} ≤ Q_k`. -/
  task_split_le : ∀ k,
    localBits net k (L.f_l k) + uavComputeBits net k L.theta_a (L.f_u k) ≤ net.slotTaskBits k
  /-- Relaxed UAV relay power bound `Re(Tr(W_a)) ≤ p_{u,max}`. -/
  W_a_trace_le : (Matrix.trace L.W_a).re ≤ net.p_u_max
  /-- Relaxed download power bound `∑_k Re(Tr(W_k)) + Re(Tr(Z)) ≤ p_{u,max}`. -/
  down_trace_le : (∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re ≤ net.p_u_max
  /-- Domain positivity `0 < 1 + α_k / σ_k²` of the logarithmic GU offloading rate. -/
  alpha_dom_pos : ∀ k, 0 < 1 + L.alpha k / net.sigma_gu_sq k
  /-- Domain positivity `0 < 1 + α_a / σ_a²` of the logarithmic UAV relay offloading rate. -/
  alpha_a_dom_pos : 0 < 1 + L.alpha_a / net.sigma_a_sq
  /-- GU offloading rate bound `θ_k Δ̂_T B log₂(1 + α_k / σ_k²) ≥ Q_k - l_{l,k}`. -/
  offload_gu_rate_ge : ∀ k,
    net.slotTaskBits k - localBits net k (L.f_l k) ≤
      L.theta k * net.hatDeltaT * net.B * Real.logb 2 (1 + L.alpha k / net.sigma_gu_sq k)
  /-- UAV relay offloading rate bound
  `θ_a Δ̂_T B log₂(1 + α_a / σ_a²) ≥ ∑_k (Q_k - l_{l,k} - l_{u,k})`. -/
  offload_uav_rate_ge :
    (∑ k : Fin K, (net.slotTaskBits k - localBits net k (L.f_l k) -
        uavComputeBits net k L.theta_a (L.f_u k))) ≤
      L.theta_a * net.hatDeltaT * net.B * Real.logb 2 (1 + L.alpha_a / net.sigma_a_sq)
  /-- Worst-case GU channel-gain inequality `α_k ≤ p_k ‖h_k‖²` across `e_k ∈ E_k`. -/
  alpha_le_quad : ∀ k e_k, e_k ∈ channelEllipsoid (net.C_gu k) →
    L.alpha k ≤ guOffloadQuadRhs net q_prev L.q k (L.p k) e_k
  /-- Worst-case UAV relay channel-gain inequality `α_a ≤ h_aᴴ W_a h_a` across `e_a ∈ E_a`. -/
  alpha_a_le_quad : ∀ e_a, e_a ∈ channelEllipsoid net.C_a →
    L.alpha_a ≤ uavOffloadQuadRhs net q_prev L.q L.W_a e_a
  /-- Worst-case download SINR-QoS quadratic inequality across `e_k ∈ E_k`. -/
  sinr_gu_quad_nonpos : ∀ k e_k, e_k ∈ channelEllipsoid (net.C_gu k) →
    guSinrQuadLhs net q_prev L.q k L.W L.Z e_k ≤ 0
  /-- Worst-case download secrecy quadratic inequality across `e_{Eve,m} ∈ E_{Eve,m}`. -/
  sinr_eve_quad_nonneg : ∀ m k e_m, e_m ∈ channelEllipsoid (net.C_eve m) →
    0 ≤ eveSecrecyQuadLhs net q_prev L.q m k L.W L.Z e_m

/-! ### Rescaled Error Ellipsoids, Homogenized LMI Blocks, and Problem $\mathbf{P}_3$ -/

/-- Rescaled channel-error ellipsoid `{ē | Re(ēᴴ C ē) ≤ d²}` with radius scale `d`. -/
def rescaledEllipsoid {ι : Type*} [Fintype ι] (C : Matrix ι ι ℂ) (d : ℝ) : Set (ι → ℂ) :=
  {ebar | (star ebar ⬝ᵥ C *ᵥ ebar).re ≤ d ^ 2}

@[simp]
theorem mem_rescaledEllipsoid_iff {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℂ) (d : ℝ) (ebar : ι → ℂ) :
    ebar ∈ rescaledEllipsoid C d ↔ (star ebar ⬝ᵥ C *ᵥ ebar).re ≤ d ^ 2 := Iff.rfl

/-- Homogenized `(AntennaIdx Nx Ny ⊕ Unit)` Hermitian block matrix for GU offloading LMI:
`[[λ_k C_k + p_k I, p_k √ρ a_k], [p_k √ρ a_kᴴ, p_k ρ N_T - β_k]]`. -/
noncomputable def lmiBlockGUOffload {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (k : Fin K) (lam_k p_k beta_k : ℝ) :
    Matrix (AntennaIdx Nx Ny ⊕ Unit) (AntennaIdx Nx Ny ⊕ Unit) ℂ :=
  let a_k := upaSteeringAt net q_prev (net.u_gu k)
  Matrix.complexHomogQuadMatrix
    (lam_k • net.C_gu k + (p_k : ℂ) • (1 : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ))
    (((p_k * Real.sqrt net.rho : ℝ) : ℂ) • a_k)
    (p_k * net.rho * (numAntennas Nx Ny : ℝ) - beta_k)

/-- Homogenized Hermitian block matrix for GU download SINR LMI:
`[[λ_k^u C_k - X_{k,req}, -√ρ X_{k,req} a_k], [-√ρ a_kᴴ X_{k,req}, -β_k^u - ρ a_kᴴ X_{k,req} a_k]]`.
-/
noncomputable def lmiBlockGUDown {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (lam_ku beta_ku : ℝ) :
    Matrix (AntennaIdx Nx Ny ⊕ Unit) (AntennaIdx Nx Ny ⊕ Unit) ℂ :=
  let a_k := upaSteeringAt net q_prev (net.u_gu k)
  let Xreq := X_req net.Gamma_req k W Z
  Matrix.complexHomogQuadMatrix
    (lam_ku • net.C_gu k - Xreq)
    (((-Real.sqrt net.rho : ℝ) : ℂ) • (Xreq *ᵥ a_k))
    (-beta_ku - net.rho * (star a_k ⬝ᵥ Xreq *ᵥ a_k).re)

/-- Homogenized Hermitian block matrix for eavesdropper secrecy LMI:
`[[λ_{m,k}^u C_{Eve,m} + X_{k,seq}, √ρ X_{k,seq} a_{Eve,m}],
  [√ρ a_{Eve,m}ᴴ X_{k,seq}, β_{m,k}^u + ρ a_{Eve,m}ᴴ X_{k,seq} a_{Eve,m}]]`. -/
noncomputable def lmiBlockEveSecrecy {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (m : Fin M) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (lam_mku beta_mku : ℝ) :
    Matrix (AntennaIdx Nx Ny ⊕ Unit) (AntennaIdx Nx Ny ⊕ Unit) ℂ :=
  let a_m := upaSteeringAt net q_prev (net.u_eve m)
  let Xseq := X_seq net.Gamma_seq k W Z
  Matrix.complexHomogQuadMatrix
    (lam_mku • net.C_eve m + Xseq)
    (((Real.sqrt net.rho : ℝ) : ℂ) • (Xseq *ᵥ a_m))
    (beta_mku + net.rho * (star a_m ⬝ᵥ Xseq *ᵥ a_m).re)

/-- Homogenized Hermitian block matrix for UAV relay offloading LMI:
`[[λ_a C_a + W_a, √ρ W_a a_a], [√ρ a_aᴴ W_a, ρ a_aᴴ W_a a_a - β_a]]`. -/
noncomputable def lmiBlockUAVOffload {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord)
    (W_a : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (lam_a beta_a : ℝ) :
    Matrix (AntennaIdx Nx Ny ⊕ Unit) (AntennaIdx Nx Ny ⊕ Unit) ℂ :=
  let a_a := upaSteeringAt net q_prev net.u_a
  Matrix.complexHomogQuadMatrix
    (lam_a • net.C_a + W_a)
    (((Real.sqrt net.rho : ℝ) : ℂ) • (W_a *ᵥ a_a))
    (net.rho * (star a_a ⬝ᵥ W_a *ᵥ a_a).re - beta_a)

/-- Decision variables `L_2` of Problem $\mathbf{P}_3`, extending `ScheduleP2` with S-procedure
multipliers `(λ_k, λ_a, λ_k^u, λ_{m,k}^u)` and decoupling bounds `(β_k, β_a, β_k^u, β_{m,k}^u)`. -/
@[ext]
structure ScheduleP3 (K M Nx Ny : ℕ) extends ScheduleP2 K Nx Ny where
  /-- S-procedure multipliers `λ_k` for GU offloading ellipsoids. -/
  lam : Fin K → ℝ
  /-- S-procedure multiplier `λ_a` for the UAV relay offloading ellipsoid. -/
  lam_a : ℝ
  /-- S-procedure multipliers `λ_k^u` for GU download SINR ellipsoids. -/
  lam_u : Fin K → ℝ
  /-- S-procedure multipliers `λ_{m,k}^u` for eavesdropper secrecy ellipsoids. -/
  lam_eve : Fin M → Fin K → ℝ
  /-- Decoupling upper bounds `β_k ≥ (α_k + λ_k) d_k²`. -/
  beta : Fin K → ℝ
  /-- Decoupling upper bound `β_a ≥ (α_a + λ_a) d_a²`. -/
  beta_a : ℝ
  /-- Decoupling upper bounds `β_k^u ≥ (λ_k^u + σ_k²) d_k²`. -/
  beta_u : Fin K → ℝ
  /-- Decoupling lower bounds `β_{m,k}^u ≤ (σ_{Eve,m}² - λ_{m,k}^u) d_{Eve,m}²`. -/
  beta_eve : Fin M → Fin K → ℝ

/-- Feasibility predicate of Problem $\mathbf{P}_3$. -/
structure IsFeasibleP3 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (slotIdx : ℕ) (q_prev : PlaneCoord) (L : ScheduleP3 K M Nx Ny) : Prop where
  /-- Time-slot index belongs to `{1, ..., N}`. -/
  slot_bounds : 1 ≤ slotIdx ∧ slotIdx ≤ N
  /-- Nonnegativity of S-procedure multipliers `λ_k, λ_a, λ_k^u, λ_{m,k}^u ≥ 0`. -/
  lam_nonneg : (∀ k, 0 ≤ L.lam k) ∧ 0 ≤ L.lam_a ∧ (∀ k, 0 ≤ L.lam_u k) ∧
    ∀ m k, 0 ≤ L.lam_eve m k
  /-- Positive semidefiniteness `W_a ⪰ 0`, `W_k ⪰ 0`, `Z ⪰ 0`. -/
  psd_matrices : L.W_a.PosSemidef ∧ (∀ k, (L.W k).PosSemidef) ∧ L.Z.PosSemidef
  /-- Ground-user local CPU frequency bounds `0 ≤ f_{l,k} ≤ f_{l,max}`. -/
  f_l_bounds : ∀ k, 0 ≤ L.f_l k ∧ L.f_l k ≤ net.f_l_max
  /-- UAV total CPU frequency budget `∑_k f_{u,k} ≤ f_{u,max}`. -/
  f_u_sum_le : (∑ k : Fin K, L.f_u k) ≤ net.f_u_max
  /-- Ground-user transmit power bounds `0 ≤ p_k ≤ p_{l,max}`. -/
  p_bounds : ∀ k, 0 ≤ L.p k ∧ L.p k ≤ net.p_l_max
  /-- Per-slot UAV displacement bound `‖q - q_prev‖ ≤ V_max Δ_T`. -/
  step_dist_le : ‖L.q - q_prev‖ ≤ net.V_max * net.deltaT
  /-- Remaining-horizon reachability bound `‖q - q_F‖ ≤ (N - n + 1) V_max Δ_T`. -/
  rem_dist_le : ‖L.q - net.q_F‖ ≤ ((N : ℝ) - (slotIdx : ℝ) + 1) * net.V_max * net.deltaT
  /-- Nonnegativity of `θ_k`, `θ_a`, and `f_{u,k}`. -/
  nonneg_vars : (∀ k, 0 ≤ L.theta k) ∧ 0 ≤ L.theta_a ∧ ∀ k, 0 ≤ L.f_u k
  /-- Time-division simplex bound `∑_k θ_k + θ_a ≤ 1`. -/
  time_sum_le : (∑ k : Fin K, L.theta k) + L.theta_a ≤ 1
  /-- Residual task split bound `l_{l,k} + l_{u,k} ≤ Q_k`. -/
  task_split_le : ∀ k,
    localBits net k (L.f_l k) + uavComputeBits net k L.theta_a (L.f_u k) ≤ net.slotTaskBits k
  /-- Power trace bounds on `W_a`, `W_k`, and `Z`. -/
  trace_bounds : (Matrix.trace L.W_a).re ≤ net.p_u_max ∧
    (∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re ≤ net.p_u_max
  /-- Domain positivity of `1 + α_k / σ_k²` and `1 + α_a / σ_a²`. -/
  alpha_dom_pos : (∀ k, 0 < 1 + L.alpha k / net.sigma_gu_sq k) ∧
    0 < 1 + L.alpha_a / net.sigma_a_sq
  /-- GU offloading rate bound `θ_k Δ̂_T B log₂(1 + α_k / σ_k²) ≥ Q_k - l_{l,k}`. -/
  offload_gu_rate_ge : ∀ k,
    net.slotTaskBits k - localBits net k (L.f_l k) ≤
      L.theta k * net.hatDeltaT * net.B * Real.logb 2 (1 + L.alpha k / net.sigma_gu_sq k)
  /-- UAV relay offloading rate bound
  `θ_a Δ̂_T B log₂(1 + α_a / σ_a²) ≥ ∑_k (Q_k - l_{l,k} - l_{u,k})`. -/
  offload_uav_rate_ge :
    (∑ k : Fin K, (net.slotTaskBits k - localBits net k (L.f_l k) -
        uavComputeBits net k L.theta_a (L.f_u k))) ≤
      L.theta_a * net.hatDeltaT * net.B * Real.logb 2 (1 + L.alpha_a / net.sigma_a_sq)
  /-- Decoupling bound `β_k ≥ (α_k + λ_k) d_k²`. -/
  beta_ge : ∀ k, (L.alpha k + L.lam k) * dist3D net.H L.q (net.u_gu k) ^ 2 ≤ L.beta k
  /-- Decoupling bound `β_a ≥ (α_a + λ_a) d_a²`. -/
  beta_a_ge : (L.alpha_a + L.lam_a) * dist3D net.H L.q net.u_a ^ 2 ≤ L.beta_a
  /-- Decoupling bound `β_k^u ≥ (λ_k^u + σ_k²) d_k²`. -/
  beta_u_ge : ∀ k, (L.lam_u k + net.sigma_gu_sq k) * dist3D net.H L.q (net.u_gu k) ^ 2 ≤ L.beta_u k
  /-- Decoupling bound `β_{m,k}^u ≤ (σ_{Eve,m}² - λ_{m,k}^u) d_{Eve,m}²`. -/
  beta_eve_le : ∀ m k,
    L.beta_eve m k ≤ (net.sigma_eve_sq m - L.lam_eve m k) * dist3D net.H L.q (net.u_eve m) ^ 2
  /-- Decoupled GU offloading LMI `lmiBlockGUOffload ⪰ 0`. -/
  lmi_gu_offload : ∀ k, (lmiBlockGUOffload net q_prev k (L.lam k) (L.p k) (L.beta k)).PosSemidef
  /-- Decoupled GU download SINR LMI `lmiBlockGUDown ⪰ 0`. -/
  lmi_gu_down : ∀ k, (lmiBlockGUDown net q_prev k L.W L.Z (L.lam_u k) (L.beta_u k)).PosSemidef
  /-- Decoupled eavesdropper secrecy LMI `lmiBlockEveSecrecy ⪰ 0`. -/
  lmi_eve_secrecy : ∀ m k,
    (lmiBlockEveSecrecy net q_prev m k L.W L.Z (L.lam_eve m k) (L.beta_eve m k)).PosSemidef
  /-- Decoupled UAV relay offloading LMI `lmiBlockUAVOffload ⪰ 0`. -/
  lmi_uav_offload : (lmiBlockUAVOffload net q_prev L.W_a L.lam_a L.beta_a).PosSemidef

/-! ### Problem $\mathbf{P}_4$: Exponential Substitution `θ_k = e^{t_k}`, `θ_a = e^{t_a}`,
`f_{u,k} = e^{g_k}` -/

/-- Decision variables `L_3` of Problem $\mathbf{P}_4`, replacing `(θ_k, θ_a, f_{u,k})` by
logarithmic variables `(t_k, t_a, g_k)`. -/
@[ext]
structure ScheduleP4 (K M Nx Ny : ℕ) where
  /-- Ground-user local CPU frequencies `f_{l,k}`. -/
  f_l : Fin K → ℝ
  /-- Logarithmic GU time-sharing variables `t_k` (`θ_k = exp(t_k)`). -/
  t : Fin K → ℝ
  /-- Logarithmic UAV time-sharing variable `t_a` (`θ_a = exp(t_a)`). -/
  t_a : ℝ
  /-- Logarithmic UAV CPU frequency variables `g_k` (`f_{u,k} = exp(g_k)`). -/
  g : Fin K → ℝ
  /-- Ground-user offloading transmit powers `p_k`. -/
  p : Fin K → ℝ
  /-- Horizontal UAV coordinate `q[n]`. -/
  q : PlaneCoord
  /-- Worst-case GU channel gain lower bounds `α_k`. -/
  alpha : Fin K → ℝ
  /-- Worst-case UAV relay channel gain lower bound `α_a`. -/
  alpha_a : ℝ
  /-- Relaxed multicast download beamforming covariance matrices `W_k`. -/
  W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ
  /-- Relaxed UAV relay beamforming covariance matrix `W_a`. -/
  W_a : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ
  /-- Artificial noise covariance matrix `Z`. -/
  Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ
  /-- S-procedure multipliers `λ_k`. -/
  lam : Fin K → ℝ
  /-- S-procedure multiplier `λ_a`. -/
  lam_a : ℝ
  /-- S-procedure multipliers `λ_k^u`. -/
  lam_u : Fin K → ℝ
  /-- S-procedure multipliers `λ_{m,k}^u`. -/
  lam_eve : Fin M → Fin K → ℝ
  /-- Decoupling variables `β_k`. -/
  beta : Fin K → ℝ
  /-- Decoupling variable `β_a`. -/
  beta_a : ℝ
  /-- Decoupling variables `β_k^u`. -/
  beta_u : Fin K → ℝ
  /-- Decoupling variables `β_{m,k}^u`. -/
  beta_eve : Fin M → Fin K → ℝ

/-- Canonical map `L_3 ↦ L_2` setting `θ_k = exp(t_k)`, `θ_a = exp(t_a)`, `f_{u,k} = exp(g_k)`. -/
noncomputable def ScheduleP4.toScheduleP3 {K M Nx Ny : ℕ}
    (L : ScheduleP4 K M Nx Ny) : ScheduleP3 K M Nx Ny where
  f_l := L.f_l
  f_u := fun k ↦ Real.exp (L.g k)
  theta := fun k ↦ Real.exp (L.t k)
  theta_a := Real.exp L.t_a
  p := L.p
  q := L.q
  alpha := L.alpha
  alpha_a := L.alpha_a
  W := L.W
  W_a := L.W_a
  Z := L.Z
  lam := L.lam
  lam_a := L.lam_a
  lam_u := L.lam_u
  lam_eve := L.lam_eve
  beta := L.beta
  beta_a := L.beta_a
  beta_u := L.beta_u
  beta_eve := L.beta_eve

/-- Objective function `τ_2(L_3)` of Problems $\mathbf{P}_4$ and $\mathbf{P}_5$. -/
noncomputable def tau2 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (L : ScheduleP4 K M Nx Ny) : ℝ :=
  net.eta *
    ((∑ k : Fin K, net.v_u * Real.exp (3 * L.g k + L.t_a) * net.hatDeltaT) +
      Real.exp L.t_a * net.hatDeltaT * (Matrix.trace L.W_a).re +
      net.t_d * ((∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re) +
      propulsionPower net ‖uavVelocity net q_prev L.q‖ * net.deltaT) +
    ∑ k : Fin K,
      (net.v_l * L.f_l k ^ 3 * net.hatDeltaT + Real.exp (L.t k) * net.hatDeltaT * L.p k)

/-- Core convex/LMI constraints on `ScheduleP4` preserved verbatim across Problems
$\mathbf{P}_4$–$\mathbf{P}_7$. -/
structure IsCommonP4Core {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (slotIdx : ℕ) (q_prev : PlaneCoord) (L : ScheduleP4 K M Nx Ny) : Prop where
  /-- Time-slot index belongs to `{1, ..., N}`. -/
  slot_bounds : 1 ≤ slotIdx ∧ slotIdx ≤ N
  /-- Nonnegativity of S-procedure multipliers. -/
  lam_nonneg : (∀ k, 0 ≤ L.lam k) ∧ 0 ≤ L.lam_a ∧ (∀ k, 0 ≤ L.lam_u k) ∧
    ∀ m k, 0 ≤ L.lam_eve m k
  /-- Positive semidefiniteness `W_a ⪰ 0`, `W_k ⪰ 0`, `Z ⪰ 0`. -/
  psd_matrices : L.W_a.PosSemidef ∧ (∀ k, (L.W k).PosSemidef) ∧ L.Z.PosSemidef
  /-- Ground-user local CPU frequency bounds `0 ≤ f_{l,k} ≤ f_{l,max}`. -/
  f_l_bounds : ∀ k, 0 ≤ L.f_l k ∧ L.f_l k ≤ net.f_l_max
  /-- Ground-user transmit power bounds `0 ≤ p_k ≤ p_{l,max}`. -/
  p_bounds : ∀ k, 0 ≤ L.p k ∧ L.p k ≤ net.p_l_max
  /-- Per-slot UAV displacement bound `‖q - q_prev‖ ≤ V_max Δ_T`. -/
  step_dist_le : ‖L.q - q_prev‖ ≤ net.V_max * net.deltaT
  /-- Remaining-horizon reachability bound `‖q - q_F‖ ≤ (N - n + 1) V_max Δ_T`. -/
  rem_dist_le : ‖L.q - net.q_F‖ ≤ ((N : ℝ) - (slotIdx : ℝ) + 1) * net.V_max * net.deltaT
  /-- Power trace bounds on `W_a`, `W_k`, and `Z`. -/
  trace_bounds : (Matrix.trace L.W_a).re ≤ net.p_u_max ∧
    (∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re ≤ net.p_u_max
  /-- Exponential time-division simplex bound `∑_k exp(t_k) + exp(t_a) ≤ 1`. -/
  exp_time_sum_le : (∑ k : Fin K, Real.exp (L.t k)) + Real.exp L.t_a ≤ 1
  /-- Exponential task split bound `(f_{l,k} / D_k) Δ̂_T + (exp(g_k) / D_k) exp(t_a) Δ̂_T ≤ Q_k`. -/
  exp_task_split_le : ∀ k,
    (L.f_l k / net.D_cyc k) * net.hatDeltaT +
      (Real.exp (L.g k) / net.D_cyc k) * Real.exp L.t_a * net.hatDeltaT ≤ net.slotTaskBits k
  /-- Exponential UAV CPU frequency budget `∑_k exp(g_k) ≤ f_{u,max}`. -/
  exp_f_u_sum_le : (∑ k : Fin K, Real.exp (L.g k)) ≤ net.f_u_max
  /-- Domain positivity of `1 + α_k / σ_k²` and `1 + α_a / σ_a²`. -/
  alpha_dom_pos : (∀ k, 0 < 1 + L.alpha k / net.sigma_gu_sq k) ∧
    0 < 1 + L.alpha_a / net.sigma_a_sq
  /-- Decoupled GU offloading LMI. -/
  lmi_gu_offload : ∀ k, (lmiBlockGUOffload net q_prev k (L.lam k) (L.p k) (L.beta k)).PosSemidef
  /-- Decoupled GU download SINR LMI. -/
  lmi_gu_down : ∀ k, (lmiBlockGUDown net q_prev k L.W L.Z (L.lam_u k) (L.beta_u k)).PosSemidef
  /-- Decoupled UAV relay offloading LMI. -/
  lmi_uav_offload : (lmiBlockUAVOffload net q_prev L.W_a L.lam_a L.beta_a).PosSemidef

/-- Feasibility predicate of Problem $\mathbf{P}_4$. -/
structure IsFeasibleP4 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (slotIdx : ℕ) (q_prev : PlaneCoord) (L : ScheduleP4 K M Nx Ny) : Prop
    extends IsCommonP4Core net slotIdx q_prev L where
  /-- Exponential GU offloading rate bound
  `exp(t_k) Δ̂_T B log₂(1 + α_k / σ_k²) ≥ Q_k - (f_{l,k} / D_k) Δ̂_T`. -/
  exp_offload_gu_ge : ∀ k,
    net.slotTaskBits k - (L.f_l k / net.D_cyc k) * net.hatDeltaT ≤
      Real.exp (L.t k) * net.hatDeltaT * net.B * Real.logb 2 (1 + L.alpha k / net.sigma_gu_sq k)
  /-- Exponential UAV relay offloading rate bound
  `exp(t_a) B log₂(1 + α_a / σ_a²) ≥ ∑_k (Q_k / Δ̂_T - f_{l,k} / D_k - exp(g_k + t_a) / D_k)`. -/
  exp_offload_uav_ge :
    (∑ k : Fin K, (net.slotTaskBits k / net.hatDeltaT - L.f_l k / net.D_cyc k -
        Real.exp (L.g k + L.t_a) / net.D_cyc k)) ≤
      Real.exp L.t_a * net.B * Real.logb 2 (1 + L.alpha_a / net.sigma_a_sq)
  /-- Decoupling bound `β_k ≥ (α_k + λ_k) d_k²`. -/
  beta_ge : ∀ k, (L.alpha k + L.lam k) * dist3D net.H L.q (net.u_gu k) ^ 2 ≤ L.beta k
  /-- Decoupling bound `β_a ≥ (α_a + λ_a) d_a²`. -/
  beta_a_ge : (L.alpha_a + L.lam_a) * dist3D net.H L.q net.u_a ^ 2 ≤ L.beta_a
  /-- Decoupling bound `β_k^u ≥ (λ_k^u + σ_k²) d_k²`. -/
  beta_u_ge : ∀ k, (L.lam_u k + net.sigma_gu_sq k) * dist3D net.H L.q (net.u_gu k) ^ 2 ≤ L.beta_u k
  /-- Decoupling bound `β_{m,k}^u ≤ (σ_{Eve,m}² - λ_{m,k}^u) d_{Eve,m}²`. -/
  beta_eve_le : ∀ m k,
    L.beta_eve m k ≤ (net.sigma_eve_sq m - L.lam_eve m k) * dist3D net.H L.q (net.u_eve m) ^ 2
  /-- Decoupled eavesdropper secrecy LMI. -/
  lmi_eve_secrecy : ∀ m k,
    (lmiBlockEveSecrecy net q_prev m k L.W L.Z (L.lam_eve m k) (L.beta_eve m k)).PosSemidef

/-! ### Problem $\mathbf{P}_5$: Decoupling Auxiliary Variables `r, γ, s` -/

/-- Decision variables `L_4` of Problem $\mathbf{P}_5`, extending `ScheduleP4` with logarithmic rate
and distance-product variables `(r_k, r_a, γ_k, γ_a, γ_k^u, γ_{m,k}^u, s_k, s_{Eve,m}, s_a)`. -/
@[ext]
structure ScheduleP5 (K M Nx Ny : ℕ) extends ScheduleP4 K M Nx Ny where
  /-- Logarithmic GU rate lower bounds `r_k` (`exp(r_k) ≤ log₂(1 + α_k / σ_k²)`). -/
  r : Fin K → ℝ
  /-- Logarithmic UAV relay rate lower bound `r_a` (`exp(r_a) ≤ log₂(1 + α_a / σ_a²)`). -/
  r_a : ℝ
  /-- Logarithmic bounds `γ_k` (`α_k + λ_k ≤ exp(γ_k)`). -/
  gamma : Fin K → ℝ
  /-- Logarithmic bound `γ_a` (`α_a + λ_a ≤ exp(γ_a)`). -/
  gamma_a : ℝ
  /-- Logarithmic bounds `γ_k^u` (`λ_k^u ≤ exp(γ_k^u)`). -/
  gamma_u : Fin K → ℝ
  /-- Logarithmic bounds `γ_{m,k}^u` (`λ_{m,k}^u ≤ exp(γ_{m,k}^u)`). -/
  gamma_eve : Fin M → Fin K → ℝ
  /-- Logarithmic squared-distance bounds `s_k` (`‖q - u_k‖² + H² ≤ exp(s_k)`). -/
  s : Fin K → ℝ
  /-- Logarithmic squared-distance bounds `s_{Eve,m}` (`‖q - u_{Eve,m}‖² + H² ≤ exp(s_{Eve,m})`). -/
  s_eve : Fin M → ℝ
  /-- Logarithmic squared-distance bound `s_a` (`‖q - u_a‖² + H² ≤ exp(s_a)`). -/
  s_a : ℝ

/-- Common non-secrecy-LMI constraints of Problem $\mathbf{P}_5$, shared between `IsFeasibleP5` and
`IsFeasibleP5RawTypo`. -/
structure IsFeasibleP5Base {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (slotIdx : ℕ) (q_prev : PlaneCoord) (L : ScheduleP5 K M Nx Ny) : Prop
    extends IsCommonP4Core net slotIdx q_prev L.toScheduleP4 where
  /-- Auxiliary `γ` upper bounds on `α_k + λ_k`, `α_a + λ_a`, `λ_k^u`, and `λ_{m,k}^u`. -/
  gamma_bounds : (∀ k, L.alpha k + L.lam k ≤ Real.exp (L.gamma k)) ∧
    L.alpha_a + L.lam_a ≤ Real.exp L.gamma_a ∧
    (∀ k, L.lam_u k ≤ Real.exp (L.gamma_u k)) ∧
    ∀ m k, L.lam_eve m k ≤ Real.exp (L.gamma_eve m k)
  /-- Auxiliary `s` upper bounds on squared 3D distances. -/
  s_bounds : (∀ k, ‖L.q - net.u_gu k‖ ^ 2 + net.H ^ 2 ≤ Real.exp (L.s k)) ∧
    (∀ m, ‖L.q - net.u_eve m‖ ^ 2 + net.H ^ 2 ≤ Real.exp (L.s_eve m)) ∧
    ‖L.q - net.u_a‖ ^ 2 + net.H ^ 2 ≤ Real.exp L.s_a
  /-- Exponential `β` bounds `β_k ≥ exp(γ_k + s_k)` and `β_a ≥ exp(γ_a + s_a)`. -/
  exp_beta_ge : (∀ k, Real.exp (L.gamma k + L.s k) ≤ L.beta k) ∧
    Real.exp (L.gamma_a + L.s_a) ≤ L.beta_a
  /-- Exponential `β_k^u` bound `β_k^u ≥ exp(γ_k^u + s_k) + σ_k² (‖q - u_k‖² + H²)`. -/
  exp_beta_u_ge : ∀ k,
    Real.exp (L.gamma_u k + L.s k) + net.sigma_gu_sq k * (‖L.q - net.u_gu k‖ ^ 2 + net.H ^ 2) ≤
      L.beta_u k
  /-- Exponential `β_{m,k}^u` bound
  `β_{m,k}^u + exp(γ_{m,k}^u + s_{Eve,m}) ≤ σ_{Eve,m}² (‖q - u_{Eve,m}‖² + H²)`. -/
  exp_beta_eve_le : ∀ m k,
    L.beta_eve m k + Real.exp (L.gamma_eve m k + L.s_eve m) ≤
      net.sigma_eve_sq m * (‖L.q - net.u_eve m‖ ^ 2 + net.H ^ 2)
  /-- Auxiliary `r` bounds `exp(r_k) ≤ log₂(1 + α_k / σ_k²)` and `exp(r_a) ≤ log₂(1 + α_a / σ_a²)`.
  -/
  r_bounds : (∀ k, Real.exp (L.r k) ≤ Real.logb 2 (1 + L.alpha k / net.sigma_gu_sq k)) ∧
    Real.exp L.r_a ≤ Real.logb 2 (1 + L.alpha_a / net.sigma_a_sq)
  /-- Decoupled GU offloading rate constraint
  `exp(t_k + r_k) Δ̂_T B ≥ Q_k - (f_{l,k} / D_k) Δ̂_T`. -/
  exp_rate_gu_ge : ∀ k,
    net.slotTaskBits k - (L.f_l k / net.D_cyc k) * net.hatDeltaT ≤
      Real.exp (L.t k + L.r k) * net.hatDeltaT * net.B
  /-- Decoupled UAV relay offloading rate constraint
  `exp(t_a + r_a) B + ∑_k exp(g_k + t_a) / D_k ≥ ∑_k (Q_k / Δ̂_T - f_{l,k} / D_k)`. -/
  exp_rate_uav_ge :
    (∑ k : Fin K, (net.slotTaskBits k / net.hatDeltaT - L.f_l k / net.D_cyc k)) ≤
      Real.exp (L.t_a + L.r_a) * net.B +
        ∑ k : Fin K, Real.exp (L.g k + L.t_a) / net.D_cyc k

/-- Feasibility predicate of Problem $\mathbf{P}_5$ (including the eavesdropper secrecy LMI
`lmiBlockEveSecrecy ⪰ 0`). -/
structure IsFeasibleP5 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (slotIdx : ℕ) (q_prev : PlaneCoord) (L : ScheduleP5 K M Nx Ny) : Prop
    extends IsFeasibleP5Base net slotIdx q_prev L where
  /-- Decoupled eavesdropper secrecy LMI `lmiBlockEveSecrecy ⪰ 0`. -/
  lmi_eve_secrecy : ∀ m k,
    (lmiBlockEveSecrecy net q_prev m k L.W L.Z (L.lam_eve m k) (L.beta_eve m k)).PosSemidef

/-- Literal printed constraint list for Problem $\mathbf{P}_5$, which duplicates the superseded
scalar bound `(λ_k^u + σ_k²) d_k² ≤ β_k^u` in place of `lmiBlockEveSecrecy ⪰ 0`. -/
def IsFeasibleP5RawTypo {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (slotIdx : ℕ) (q_prev : PlaneCoord) (L : ScheduleP5 K M Nx Ny) : Prop :=
  IsFeasibleP5Base net slotIdx q_prev L ∧
    ∀ k, (L.lam_u k + net.sigma_gu_sq k) * dist3D net.H L.q (net.u_gu k) ^ 2 ≤ L.beta_u k

/-! ### Problem $\mathbf{P}_6$: Epigraph Reformulation of Objective and Induced Power -/

/-- Decision variables `L_5` of Problems $\mathbf{P}_6$ and $\mathbf{P}_7`, extending `ScheduleP5`
with power-epigraph variables `(ζ_k, ζ_a)` and velocity/induced-power variables `(v_1, v_2)`. -/
@[ext]
structure ScheduleP6 (K M Nx Ny : ℕ) extends ScheduleP5 K M Nx Ny where
  /-- Logarithmic GU transmit-power epigraph variables `ζ_k` (`exp(ζ_k) ≥ p_k`). -/
  zeta : Fin K → ℝ
  /-- Logarithmic UAV relay-power epigraph variable `ζ_a` (`exp(ζ_a) ≥ Re(Tr(W_a))`). -/
  zeta_a : ℝ
  /-- Horizontal speed upper-bound variable `v_1 ≥ ‖q - q_prev‖ / Δ_T`. -/
  v1 : ℝ
  /-- Induced-power factor variable `v_2 > 0` satisfying
  `v_2² + ‖q - q_prev‖² / (v_0² Δ_T²) ≥ 1 / v_2²`. -/
  v2 : ℝ

/-- Convex objective function `τ_3(L_5)` of Problems $\mathbf{P}_6$ and $\mathbf{P}_7$. -/
noncomputable def tau3 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (L : ScheduleP6 K M Nx Ny) : ℝ :=
  net.eta *
    ((∑ k : Fin K, net.v_u * Real.exp (3 * L.g k + L.t_a) * net.hatDeltaT) +
      Real.exp (L.t_a + L.zeta_a) * net.hatDeltaT +
      net.t_d * ((∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re) +
      (net.P_0 * (1 + 3 * L.v1 ^ 2 / net.U_tip ^ 2) +
        (1 / 2 : ℝ) * net.d_0 * net.rho_0 * net.s_rot * net.A_disc * L.v1 ^ 3 +
        net.P_H * L.v2) * net.deltaT) +
    ∑ k : Fin K,
      (net.v_l * L.f_l k ^ 3 * net.hatDeltaT + Real.exp (L.t k + L.zeta k) * net.hatDeltaT)

/-- Unconstrained-`v_2` feasibility predicate of Problem $\mathbf{P}_6$ (recording `v_2 ≠ 0`
without `0 < v_2` to exhibit negative-branch counterexamples when `0 < v_2` is omitted). -/
structure IsFeasibleP6UnconstrainedV2 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (slotIdx : ℕ) (q_prev : PlaneCoord) (L : ScheduleP6 K M Nx Ny) : Prop
    extends IsFeasibleP5 net slotIdx q_prev L.toScheduleP5 where
  /-- Epigraph bound `p_k ≤ exp(ζ_k)`. -/
  zeta_ge : ∀ k, L.p k ≤ Real.exp (L.zeta k)
  /-- Epigraph bound `Re(Tr(W_a)) ≤ exp(ζ_a)`. -/
  zeta_a_ge : (Matrix.trace L.W_a).re ≤ Real.exp L.zeta_a
  /-- Speed upper bound `‖q - q_prev‖ / Δ_T ≤ v_1`. -/
  v1_ge : ‖L.q - q_prev‖ / net.deltaT ≤ L.v1
  /-- Nonzero denominator guard `v_2 ≠ 0` for `1 / v_2²`. -/
  v2_ne_zero : L.v2 ≠ 0
  /-- Induced-velocity inequality `1 / v_2² ≤ v_2² + ‖q - q_prev‖² / (v_0² Δ_T²)`. -/
  v2_inv_sq_le : 1 / L.v2 ^ 2 ≤
    L.v2 ^ 2 + ‖L.q - q_prev‖ ^ 2 / (net.v_0 ^ 2 * net.deltaT ^ 2)

/-- Feasibility predicate of Problem $\mathbf{P}_6$ (including `0 < v_2` on the positive branch of
the induced-power square root). -/
structure IsFeasibleP6 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (slotIdx : ℕ) (q_prev : PlaneCoord) (L : ScheduleP6 K M Nx Ny) : Prop
    extends IsFeasibleP6UnconstrainedV2 net slotIdx q_prev L where
  /-- Positivity `0 < v_2` selecting the positive square-root branch of induced hover power. -/
  v2_pos : 0 < L.v2

/-! ### Problem $\mathbf{P}_7$: First-Order Taylor Surrogates and Convex SCA Subproblem -/

/-- First-order Taylor lower bound `exp(x̄) + exp(x̄) (x - x̄)` of `Real.exp` at `x_bar`. -/
noncomputable def expLinearApprox (x_bar x : ℝ) : ℝ :=
  Real.exp x_bar + Real.exp x_bar * (x - x_bar)

/-- Surrogate `χ_1(s_{Eve,m}) = exp(s̄_{Eve,m}) + exp(s̄_{Eve,m})(s_{Eve,m} - s̄_{Eve,m})`. -/
noncomputable def chi1 (s_eve_bar s_eve : ℝ) : ℝ :=
  expLinearApprox s_eve_bar s_eve

/-- Surrogate `χ_2(t_k, r_k) = exp(t̄_k + r̄_k) + exp(t̄_k + r̄_k)(t_k + r_k - t̄_k - r̄_k)`. -/
noncomputable def chi2 (t_bar r_bar t_k r_k : ℝ) : ℝ :=
  expLinearApprox (t_bar + r_bar) (t_k + r_k)

/-- Surrogate function `χ_3(t_a, r_a, g)` linearizing `exp(t_a + r_a) B + ∑_k exp(g_k + t_a) / D_k`
around `(t̄_a, r̄_a, ḡ)`. -/
noncomputable def chi3 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (t_a_bar r_a_bar : ℝ) (g_bar : Fin K → ℝ)
    (t_a r_a : ℝ) (g : Fin K → ℝ) : ℝ :=
  expLinearApprox (t_a_bar + r_a_bar) (t_a + r_a) * net.B +
    ∑ k : Fin K, expLinearApprox (g_bar k + t_a_bar) (g k + t_a) / net.D_cyc k

/-- Surrogate function `χ_4^m(q) = ‖q̄ - u_{Eve,m}‖² + H² + 2 ⟪q̄ - u_{Eve,m}, q - q̄⟫` linearizing
the squared 3D distance to eavesdropper `m` around `q_bar`. -/
noncomputable def chi4 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (m : Fin M) (q_bar q : PlaneCoord) : ℝ :=
  ‖q_bar - net.u_eve m‖ ^ 2 + net.H ^ 2 + 2 * inner ℝ (q_bar - net.u_eve m) (q - q_bar)

/-- Surrogate function `χ_5(q, v_2)` linearizing `v_2² + ‖q - q_prev‖² / (v_0² Δ_T²)` around
`(q_bar, v2_bar)`. -/
noncomputable def chi5 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q_bar : PlaneCoord) (v2_bar : ℝ) (q : PlaneCoord) (v2 : ℝ) : ℝ :=
  v2_bar ^ 2 + ‖q_bar - q_prev‖ ^ 2 / (net.v_0 ^ 2 * net.deltaT ^ 2) +
    2 * v2_bar * (v2 - v2_bar) +
    2 * inner ℝ (q_bar - q_prev) (q - q_bar) / (net.v_0 ^ 2 * net.deltaT ^ 2)

/-- Unconstrained-`v_2` variant of Problem $\mathbf{P}_7$ around expansion point `Lbar` (omitting
`0 < v_2`, used solely to exhibit negative-branch counterexamples). -/
structure IsFeasibleP7UnconstrainedV2 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (slotIdx : ℕ) (q_prev : PlaneCoord)
    (Lbar L : ScheduleP6 K M Nx Ny) : Prop
    extends IsCommonP4Core net slotIdx q_prev L.toScheduleP4 where
  /-- Exponential `β` bounds `β_k ≥ exp(γ_k + s_k)` and `β_a ≥ exp(γ_a + s_a)`. -/
  exp_beta_ge : (∀ k, Real.exp (L.gamma k + L.s k) ≤ L.beta k) ∧
    Real.exp (L.gamma_a + L.s_a) ≤ L.beta_a
  /-- Exponential `β_k^u` bound `β_k^u ≥ exp(γ_k^u + s_k) + σ_k² (‖q - u_k‖² + H²)`. -/
  exp_beta_u_ge : ∀ k,
    Real.exp (L.gamma_u k + L.s k) + net.sigma_gu_sq k * (‖L.q - net.u_gu k‖ ^ 2 + net.H ^ 2) ≤
      L.beta_u k
  /-- Auxiliary `r` bounds `exp(r_k) ≤ log₂(1 + α_k / σ_k²)` and `exp(r_a) ≤ log₂(1 + α_a / σ_a²)`.
  -/
  r_bounds : (∀ k, Real.exp (L.r k) ≤ Real.logb 2 (1 + L.alpha k / net.sigma_gu_sq k)) ∧
    Real.exp L.r_a ≤ Real.logb 2 (1 + L.alpha_a / net.sigma_a_sq)
  /-- Speed upper bound `‖q - q_prev‖ / Δ_T ≤ v_1`. -/
  v1_ge : ‖L.q - q_prev‖ / net.deltaT ≤ L.v1
  /-- Decoupled eavesdropper secrecy LMI. -/
  lmi_eve_secrecy : ∀ m k,
    (lmiBlockEveSecrecy net q_prev m k L.W L.Z (L.lam_eve m k) (L.beta_eve m k)).PosSemidef
  /-- Linearized `γ` bounds around `(γ̄_k, γ̄_a, γ̄_k^u, γ̄_{m,k}^u)`. -/
  lin_gamma_bounds :
    (∀ k, L.alpha k + L.lam k ≤ expLinearApprox (Lbar.gamma k) (L.gamma k)) ∧
    L.alpha_a + L.lam_a ≤ expLinearApprox Lbar.gamma_a L.gamma_a ∧
    (∀ k, L.lam_u k ≤ expLinearApprox (Lbar.gamma_u k) (L.gamma_u k)) ∧
    ∀ m k, L.lam_eve m k ≤ expLinearApprox (Lbar.gamma_eve m k) (L.gamma_eve m k)
  /-- Linearized squared-distance `s` bounds around `(s̄_k, s̄_{Eve,m}, s̄_a)`. -/
  lin_s_bounds :
    (∀ k, ‖L.q - net.u_gu k‖ ^ 2 + net.H ^ 2 ≤ expLinearApprox (Lbar.s k) (L.s k)) ∧
    (∀ m, ‖L.q - net.u_eve m‖ ^ 2 + net.H ^ 2 ≤ chi1 (Lbar.s_eve m) (L.s_eve m)) ∧
    ‖L.q - net.u_a‖ ^ 2 + net.H ^ 2 ≤ expLinearApprox Lbar.s_a L.s_a
  /-- Linearized GU offloading rate bound using `χ_2`. -/
  lin_rate_gu_ge : ∀ k,
    net.slotTaskBits k - (L.f_l k / net.D_cyc k) * net.hatDeltaT ≤
      chi2 (Lbar.t k) (Lbar.r k) (L.t k) (L.r k) * net.hatDeltaT * net.B
  /-- Linearized UAV relay offloading rate bound using `χ_3`. -/
  lin_rate_uav_ge :
    (∑ k : Fin K, (net.slotTaskBits k / net.hatDeltaT - L.f_l k / net.D_cyc k)) ≤
      chi3 net Lbar.t_a Lbar.r_a Lbar.g L.t_a L.r_a L.g
  /-- Linearized eavesdropper `β_{m,k}^u` bound using `χ_4^m`. -/
  lin_beta_eve_le : ∀ m k,
    L.beta_eve m k + Real.exp (L.gamma_eve m k + L.s_eve m) ≤
      net.sigma_eve_sq m * chi4 net m Lbar.q L.q
  /-- Linearized transmit-power bounds around `(ζ̄_k, ζ̄_a)`. -/
  lin_zeta_bounds :
    (∀ k, L.p k ≤ expLinearApprox (Lbar.zeta k) (L.zeta k)) ∧
    (Matrix.trace L.W_a).re ≤ expLinearApprox Lbar.zeta_a L.zeta_a
  /-- Nonzero denominator guard `v_2 ≠ 0`. -/
  v2_ne_zero : L.v2 ≠ 0
  /-- Linearized induced-velocity bound `1 / v_2² ≤ χ_5(q, v_2)`. -/
  lin_v2_inv_sq_le : 1 / L.v2 ^ 2 ≤ chi5 net q_prev Lbar.q Lbar.v2 L.q L.v2

/-- Feasibility predicate of the convex SCA subproblem $\mathbf{P}_7$ around expansion point `Lbar`
(including `0 < v_2` on the convex domain `(0, ∞)` of `v_2 ↦ 1 / v_2²`). -/
structure IsFeasibleP7 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (slotIdx : ℕ) (q_prev : PlaneCoord)
    (Lbar L : ScheduleP6 K M Nx Ny) : Prop
    extends IsFeasibleP7UnconstrainedV2 net slotIdx q_prev Lbar L where
  /-- Positivity `0 < v_2` restricting `1 / v_2²` to its convex positive branch `(0, ∞)`. -/
  v2_pos : 0 < L.v2

end Papers.arxiv_2302_09547
