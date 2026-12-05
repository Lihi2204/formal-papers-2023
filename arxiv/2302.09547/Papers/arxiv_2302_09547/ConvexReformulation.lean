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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2302_09547.ProblemStages
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Convex Reformulations and Inner Approximations $\mathbf{P}_3$–$\mathbf{P}_7$

This module formalizes the reformulation chain from Problem $\mathbf{P}_3$ through Problem
$\mathbf{P}_7$ in Section III.2 of Weihao Mao, Ke Xiong, Yang Lu, Pingyi Fan, and Zhiguo Ding,
*"Energy Consumption Minimization in Secure Multi-antenna UAV-assisted MEC Networks with Channel
Uncertainty"*, `arXiv:2302.09547v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_09547.tau1_toScheduleP3`,
  `Papers.arxiv_2302_09547.isFeasibleP3_toScheduleP3_iff`,
  `Papers.arxiv_2302_09547.exists_isFeasibleP4_of_isFeasibleP3_pos`: exponential variable
  substitution between Problems $\mathbf{P}_3$ and $\mathbf{P}_4$.
- `Papers.arxiv_2302_09547.isFeasibleP4_of_isFeasibleP5`,
  `Papers.arxiv_2302_09547.exists_isFeasibleP5_of_isFeasibleP4_pos`,
  `Papers.arxiv_2302_09547.exists_isFeasibleP5RawTypo_not_isFeasibleP4`: auxiliary decoupling
  equivalence between Problems $\mathbf{P}_4$ and $\mathbf{P}_5$, plus a physical 4-antenna
  counterexample to the literal printed constraint list of $\mathbf{P}_5$.
- `Papers.arxiv_2302_09547.induced_vel_sq_iff`,
  `Papers.arxiv_2302_09547.induced_vel_sqrt_le_of_inv_sq_le`,
  `Papers.arxiv_2302_09547.tau2_le_tau3_of_isFeasibleP6`,
  `Papers.arxiv_2302_09547.exists_isFeasibleP6_of_isFeasibleP5_pos`,
  `Papers.arxiv_2302_09547.exists_isFeasibleP6_lt_add_eps_of_isFeasibleP5`,
  `Papers.arxiv_2302_09547.sInf_tau3_isFeasibleP6_eq_sInf_tau2_isFeasibleP5`,
  `Papers.arxiv_2302_09547.exists_isFeasibleP6UnconstrainedV2_tau3_neg`: epigraph and
  induced-velocity reformulation $\mathbf{P}_5 \leftrightarrow \mathbf{P}_6$, infimum preservation,
  and negative-branch counterexample when `0 < v_2` is omitted.
- `Papers.arxiv_2302_09547.expLinearApprox_le_exp`,
  `Papers.arxiv_2302_09547.chi1_le_exp`, `Papers.arxiv_2302_09547.chi2_le_exp`,
  `Papers.arxiv_2302_09547.chi3_le`, `Papers.arxiv_2302_09547.chi4_le_dist_sq`,
  `Papers.arxiv_2302_09547.chi5_le_vel_sq`,
  `Papers.arxiv_2302_09547.isFeasibleP6_of_isFeasibleP7`,
  `Papers.arxiv_2302_09547.isFeasibleP7_self_iff_isFeasibleP6`: global first-order Taylor bounds,
  inner-approximation soundness, and expansion-point tightness of Problem $\mathbf{P}_7$
  (convexity is proved in `ConvexityP7`).

## Source correspondence

Compiled source `UAV_MEC_save.tex` (`arXiv:2302.09547v1`):
- Eqs. –, ,  (lines 627–667):
  `tau1_toScheduleP3`, `isFeasibleP3_toScheduleP3_iff`,
  `exists_isFeasibleP4_of_isFeasibleP3_pos`.
- Eqs. , –, , ,
  (lines 668–731): `isFeasibleP4_of_isFeasibleP5`, `exists_isFeasibleP5_of_isFeasibleP4_pos`,
  `exists_isFeasibleP5RawTypo_not_isFeasibleP4`.
- Eqs. –, , ,  (lines 731–776):
  `induced_vel_sq_iff`, `induced_vel_sqrt_le_of_inv_sq_le`, `tau2_le_tau3_of_isFeasibleP6`,
  `exists_isFeasibleP6_of_isFeasibleP5_pos`, `exists_isFeasibleP6_lt_add_eps_of_isFeasibleP5`,
  `sInf_tau3_isFeasibleP6_eq_sInf_tau2_isFeasibleP5`,
  `exists_isFeasibleP6UnconstrainedV2_tau3_neg`.
- Eqs. , ,  (lines 777–845):
  `expLinearApprox_le_exp`, `expLinearApprox_self`, `chi1_le_exp`, `chi1_self`, `chi2_le_exp`,
  `chi2_self`, `chi3_le`, `chi3_self`, `chi4_le_dist_sq`, `chi4_self`, `chi5_le_vel_sq`,
  `chi5_self`, `isFeasibleP6_of_isFeasibleP7`, `isFeasibleP7_self_iff_isFeasibleP6`.

## Formalization Notes

- In Problem $\mathbf{P}_5$ (`UAV_MEC_save.tex:726`), the constraint list cites `(\ref{31c})` a
  second time alongside `(\ref{40c})` in place of the eavesdropper secrecy LMI `(\ref{32c})`.
  `exists_isFeasibleP5RawTypo_not_isFeasibleP4` exhibits a physical 4-antenna, 2-user,
  2-eavesdropper network and a schedule satisfying `IsFeasibleP5RawTypo` whose projection violates
  `IsFeasibleP4`.
- In Eq. `(43)` and Problems $\mathbf{P}_6$ and $\mathbf{P}_7$ (`UAV_MEC_save.tex:743, 810`),
  re-expressing the induced-velocity bound `(42d)` as `v_2² + ‖q[n] - q[n - 1]‖² / (v_0² Δ_T²) ≥
  1 / v_2²` omits `0 < v_2`. `exists_isFeasibleP6UnconstrainedV2_tau3_neg` exhibits a physical
  4-antenna network and schedule satisfying `IsFeasibleP6UnconstrainedV2` with `tau3 net L < 0`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_09547

open Matrix
open scoped ComplexOrder MatrixOrder RealInnerProductSpace

/-! ### Local Definitional Equation Helpers -/

private lemma numAntennas_apply (Nx Ny : ℕ) : numAntennas Nx Ny = Nx * Ny := rfl
private lemma complexVecNormSq_apply {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    complexVecNormSq v = ∑ i : ι, Complex.normSq (v i) := rfl
private lemma rho_apply {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny) :
    net.rho = (net.lambda_c / (4 * Real.pi)) ^ 2 := rfl
private lemma hatDeltaT_apply {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny) :
    net.hatDeltaT = net.deltaT - net.t_d := rfl
private lemma slotTaskBits_apply {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny) (k : Fin K) :
    net.slotTaskBits k = net.I_bits k / (N : ℝ) := rfl

private lemma propulsionPower_apply {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny) (s : ℝ) :
    propulsionPower net s =
      net.P_0 * (1 + 3 * s ^ 2 / net.U_tip ^ 2) +
        (1 / 2 : ℝ) * net.d_0 * net.rho_0 * net.s_rot * net.A_disc * s ^ 3 +
        net.P_H * Real.sqrt
          (Real.sqrt (1 + s ^ 4 / (4 * net.v_0 ^ 4)) - s ^ 2 / (2 * net.v_0 ^ 2)) := rfl

private lemma localBits_apply {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (k : Fin K) (f_lk : ℝ) : localBits net k f_lk = (f_lk / net.D_cyc k) * net.hatDeltaT := rfl

private lemma uavComputeBits_apply {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (k : Fin K) (theta_a f_uk : ℝ) :
    uavComputeBits net k theta_a f_uk = (f_uk / net.D_cyc k) * theta_a * net.hatDeltaT := rfl

private lemma X_req_apply {K Nx Ny : ℕ} (Gamma_req : ℝ) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) :
    X_req Gamma_req k W Z = Z + (∑ j ∈ Finset.univ.erase k, W j) - Gamma_req⁻¹ • W k := rfl

private lemma X_seq_apply {K Nx Ny : ℕ} (Gamma_seq : ℝ) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) :
    X_seq Gamma_seq k W Z = Z + (∑ j ∈ Finset.univ.erase k, W j) - Gamma_seq⁻¹ • W k := rfl

private lemma tau1_toScheduleP3_lhs {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (L : ScheduleP4 K M Nx Ny) :
    tau1 net q_prev L.toScheduleP3.toScheduleP2 =
      (∑ k : Fin K, (net.v_l * L.f_l k ^ 3 * net.hatDeltaT +
          Real.exp (L.t k) * net.hatDeltaT * L.p k)) +
        net.eta *
          ((∑ k : Fin K, net.v_u * Real.exp (L.g k) ^ 3 * Real.exp L.t_a * net.hatDeltaT) +
            Real.exp L.t_a * net.hatDeltaT * (Matrix.trace L.W_a).re +
            net.t_d * ((∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re) +
            propulsionPower net ‖uavVelocity net q_prev L.q‖ * net.deltaT) := rfl

private lemma tau2_apply {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (L : ScheduleP4 K M Nx Ny) :
    tau2 net q_prev L =
      net.eta *
        ((∑ k : Fin K, net.v_u * Real.exp (3 * L.g k + L.t_a) * net.hatDeltaT) +
          Real.exp L.t_a * net.hatDeltaT * (Matrix.trace L.W_a).re +
          net.t_d * ((∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re) +
          propulsionPower net ‖uavVelocity net q_prev L.q‖ * net.deltaT) +
        ∑ k : Fin K,
          (net.v_l * L.f_l k ^ 3 * net.hatDeltaT + Real.exp (L.t k) * net.hatDeltaT * L.p k) := rfl

private lemma tau3_apply {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (L : ScheduleP6 K M Nx Ny) :
    tau3 net L =
      net.eta *
        ((∑ k : Fin K, net.v_u * Real.exp (3 * L.g k + L.t_a) * net.hatDeltaT) +
          Real.exp (L.t_a + L.zeta_a) * net.hatDeltaT +
          net.t_d * ((∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re) +
          (net.P_0 * (1 + 3 * L.v1 ^ 2 / net.U_tip ^ 2) +
            (1 / 2 : ℝ) * net.d_0 * net.rho_0 * net.s_rot * net.A_disc * L.v1 ^ 3 +
            net.P_H * L.v2) * net.deltaT) +
        ∑ k : Fin K,
          (net.v_l * L.f_l k ^ 3 * net.hatDeltaT +
            Real.exp (L.t k + L.zeta k) * net.hatDeltaT) := rfl

private lemma lmiBlockGUOffload_apply {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (k : Fin K) (lam_k p_k beta_k : ℝ) :
    lmiBlockGUOffload net q_prev k lam_k p_k beta_k =
      Matrix.complexHomogQuadMatrix
        (lam_k • net.C_gu k + (p_k : ℂ) • (1 : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ))
        (((p_k * Real.sqrt net.rho : ℝ) : ℂ) • upaSteeringAt net q_prev (net.u_gu k))
        (p_k * net.rho * (numAntennas Nx Ny : ℝ) - beta_k) := rfl

private lemma lmiBlockGUDown_apply {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) (lam_ku beta_ku : ℝ) :
    lmiBlockGUDown net q_prev k W Z lam_ku beta_ku =
      let a_k := upaSteeringAt net q_prev (net.u_gu k)
      let Xreq := X_req net.Gamma_req k W Z
      Matrix.complexHomogQuadMatrix (lam_ku • net.C_gu k - Xreq)
        (((-Real.sqrt net.rho : ℝ) : ℂ) • (Xreq *ᵥ a_k))
        (-beta_ku - net.rho * (star a_k ⬝ᵥ Xreq *ᵥ a_k).re) := rfl

private lemma lmiBlockEveSecrecy_apply {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (m : Fin M) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) (lam_mku beta_mku : ℝ) :
    lmiBlockEveSecrecy net q_prev m k W Z lam_mku beta_mku =
      let a_m := upaSteeringAt net q_prev (net.u_eve m)
      let Xseq := X_seq net.Gamma_seq k W Z
      Matrix.complexHomogQuadMatrix (lam_mku • net.C_eve m + Xseq)
        (((Real.sqrt net.rho : ℝ) : ℂ) • (Xseq *ᵥ a_m))
        (beta_mku + net.rho * (star a_m ⬝ᵥ Xseq *ᵥ a_m).re) := rfl

private lemma lmiBlockUAVOffload_apply {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (W_a : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (lam_a beta_a : ℝ) :
    lmiBlockUAVOffload net q_prev W_a lam_a beta_a =
      let a_a := upaSteeringAt net q_prev net.u_a
      Matrix.complexHomogQuadMatrix (lam_a • net.C_a + W_a)
        (((Real.sqrt net.rho : ℝ) : ℂ) • (W_a *ᵥ a_a))
        (net.rho * (star a_a ⬝ᵥ W_a *ᵥ a_a).re - beta_a) := rfl

/-! ### Exponential Variable Substitution $\mathbf{P}_3 \leftrightarrow \mathbf{P}_4$ -/

/-- Objective identity `τ_1(L_3.toScheduleP3.toScheduleP2) = τ_2(L_3)` under the exponential
substitution `θ_k = exp(t_k)`, `θ_a = exp(t_a)`, `f_{u,k} = exp(g_k)`. -/
theorem tau1_toScheduleP3 {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (L : ScheduleP4 K M Nx Ny) :
    tau1 net q_prev L.toScheduleP3.toScheduleP2 = tau2 net q_prev L := by
  rw [tau1_toScheduleP3_lhs, tau2_apply]
  have hcomp : (∑ k : Fin K, net.v_u * Real.exp (L.g k) ^ 3 * Real.exp L.t_a * net.hatDeltaT) =
      ∑ k : Fin K, net.v_u * Real.exp (3 * L.g k + L.t_a) * net.hatDeltaT := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : Real.exp (L.g k) ^ 3 = Real.exp (3 * L.g k) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_add, ← hpow]; ring
  rw [hcomp, add_comm]

/-- Equivalence between `IsFeasibleP3` on `L.toScheduleP3` and `IsFeasibleP4` on `L` under
standing physical network parameters. -/
theorem isFeasibleP3_toScheduleP3_iff {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) {slotIdx : ℕ} {q_prev : PlaneCoord}
    (L : ScheduleP4 K M Nx Ny) :
    IsFeasibleP3 net slotIdx q_prev L.toScheduleP3 ↔ IsFeasibleP4 net slotIdx q_prev L := by
  have hhat : 0 < net.hatDeltaT := hnet.hatDeltaT_pos
  have huav_iff :
      ((∑ k : Fin K, (net.slotTaskBits k - localBits net k (L.f_l k) -
          uavComputeBits net k (Real.exp L.t_a) (Real.exp (L.g k)))) ≤
        Real.exp L.t_a * net.hatDeltaT * net.B *
          Real.logb 2 (1 + L.alpha_a / net.sigma_a_sq)) ↔
      ((∑ k : Fin K, (net.slotTaskBits k / net.hatDeltaT - L.f_l k / net.D_cyc k -
          Real.exp (L.g k + L.t_a) / net.D_cyc k)) ≤
        Real.exp L.t_a * net.B * Real.logb 2 (1 + L.alpha_a / net.sigma_a_sq)) := by
    have hsum_eq :
        (∑ k : Fin K, (net.slotTaskBits k / net.hatDeltaT - L.f_l k / net.D_cyc k -
            Real.exp (L.g k + L.t_a) / net.D_cyc k)) * net.hatDeltaT =
          ∑ k : Fin K, (net.slotTaskBits k - localBits net k (L.f_l k) -
            uavComputeBits net k (Real.exp L.t_a) (Real.exp (L.g k))) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [localBits_apply, uavComputeBits_apply, Real.exp_add]; field_simp [hhat.ne']
    have hrhs_eq :
        (Real.exp L.t_a * net.B * Real.logb 2 (1 + L.alpha_a / net.sigma_a_sq)) * net.hatDeltaT =
          Real.exp L.t_a * net.hatDeltaT * net.B *
            Real.logb 2 (1 + L.alpha_a / net.sigma_a_sq) := by ring
    rw [← hsum_eq, ← hrhs_eq, mul_le_mul_iff_left₀ hhat]
  constructor
  · intro h
    exact
      { slot_bounds := h.slot_bounds, lam_nonneg := h.lam_nonneg, psd_matrices := h.psd_matrices
        f_l_bounds := h.f_l_bounds, p_bounds := h.p_bounds, step_dist_le := h.step_dist_le
        rem_dist_le := h.rem_dist_le, trace_bounds := h.trace_bounds
        exp_time_sum_le := h.time_sum_le, exp_task_split_le := h.task_split_le
        exp_f_u_sum_le := h.f_u_sum_le, alpha_dom_pos := h.alpha_dom_pos
        lmi_gu_offload := h.lmi_gu_offload, lmi_gu_down := h.lmi_gu_down
        lmi_uav_offload := h.lmi_uav_offload, exp_offload_gu_ge := h.offload_gu_rate_ge
        exp_offload_uav_ge := huav_iff.mp h.offload_uav_rate_ge, beta_ge := h.beta_ge
        beta_a_ge := h.beta_a_ge, beta_u_ge := h.beta_u_ge, beta_eve_le := h.beta_eve_le
        lmi_eve_secrecy := h.lmi_eve_secrecy }
  · intro h
    exact
      { slot_bounds := h.slot_bounds, lam_nonneg := h.lam_nonneg, psd_matrices := h.psd_matrices
        f_l_bounds := h.f_l_bounds, f_u_sum_le := h.exp_f_u_sum_le, p_bounds := h.p_bounds
        step_dist_le := h.step_dist_le, rem_dist_le := h.rem_dist_le
        nonneg_vars := ⟨fun _ ↦ Real.exp_nonneg _, Real.exp_nonneg _, fun _ ↦ Real.exp_nonneg _⟩
        time_sum_le := h.exp_time_sum_le, task_split_le := h.exp_task_split_le
        trace_bounds := h.trace_bounds, alpha_dom_pos := h.alpha_dom_pos
        offload_gu_rate_ge := h.exp_offload_gu_ge
        offload_uav_rate_ge := huav_iff.mpr h.exp_offload_uav_ge
        beta_ge := h.beta_ge, beta_a_ge := h.beta_a_ge, beta_u_ge := h.beta_u_ge
        beta_eve_le := h.beta_eve_le, lmi_gu_offload := h.lmi_gu_offload
        lmi_gu_down := h.lmi_gu_down, lmi_eve_secrecy := h.lmi_eve_secrecy
        lmi_uav_offload := h.lmi_uav_offload }

/-- Any feasible schedule of Problem $\mathbf{P}_3$ with strictly positive time-sharing ratios and
UAV CPU frequencies lifts via logarithms to a feasible schedule of Problem $\mathbf{P}_4$ with
identical objective value. -/
theorem exists_isFeasibleP4_of_isFeasibleP3_pos {K M N Nx Ny : ℕ}
    {net : Network K M N Nx Ny} (hnet : net.IsPhysical)
    {slotIdx : ℕ} {q_prev : PlaneCoord} {L : ScheduleP3 K M Nx Ny}
    (hL : IsFeasibleP3 net slotIdx q_prev L)
    (hpos : (∀ k, 0 < L.theta k) ∧ 0 < L.theta_a ∧ ∀ k, 0 < L.f_u k) :
    ∃ L4 : ScheduleP4 K M Nx Ny,
      L4.toScheduleP3 = L ∧ IsFeasibleP4 net slotIdx q_prev L4 ∧
      tau2 net q_prev L4 = tau1 net q_prev L.toScheduleP2 := by
  let L4 : ScheduleP4 K M Nx Ny :=
    { f_l := L.f_l, t := fun k ↦ Real.log (L.theta k), t_a := Real.log L.theta_a
      g := fun k ↦ Real.log (L.f_u k), p := L.p, q := L.q, alpha := L.alpha, alpha_a := L.alpha_a
      W := L.W, W_a := L.W_a, Z := L.Z, lam := L.lam, lam_a := L.lam_a, lam_u := L.lam_u
      lam_eve := L.lam_eve, beta := L.beta, beta_a := L.beta_a, beta_u := L.beta_u
      beta_eve := L.beta_eve }
  have hto : L4.toScheduleP3 = L := by
    ext k
    · rfl
    · exact Real.exp_log (hpos.2.2 k)
    · exact Real.exp_log (hpos.1 k)
    · exact Real.exp_log hpos.2.1
    all_goals rfl
  exact ⟨L4, hto, (isFeasibleP3_toScheduleP3_iff hnet L4).mp (hto.symm ▸ hL), by
    rw [← tau1_toScheduleP3, hto]⟩

/-! ### Auxiliary Decoupling Variables $\mathbf{P}_4 \leftrightarrow \mathbf{P}_5$ -/

private lemma mul_le_exp_add_of_le_exp {a b x y : ℝ}
    (ha : a ≤ Real.exp x) (hb0 : 0 ≤ b) (hb : b ≤ Real.exp y) :
    a * b ≤ Real.exp (x + y) := by
  calc
    a * b ≤ Real.exp x * b := mul_le_mul_of_nonneg_right ha hb0
    _ ≤ Real.exp x * Real.exp y := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg x)
    _ = Real.exp (x + y) := (Real.exp_add x y).symm

/-- Every feasible schedule of Problem $\mathbf{P}_5$ projects to a feasible schedule of Problem
$\mathbf{P}_4$ with the same `tau2` objective value. -/
theorem isFeasibleP4_of_isFeasibleP5 {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) {slotIdx : ℕ} {q_prev : PlaneCoord}
    {L : ScheduleP5 K M Nx Ny} (hL : IsFeasibleP5 net slotIdx q_prev L) :
    IsFeasibleP4 net slotIdx q_prev L.toScheduleP4 := by
  have hhat : 0 ≤ net.hatDeltaT := hnet.hatDeltaT_pos.le
  have hB : 0 ≤ net.B := hnet.B_pos.le
  refine
    { toIsCommonP4Core := hL.toIsCommonP4Core
      exp_offload_gu_ge := fun k ↦ ?_, exp_offload_uav_ge := ?_
      beta_ge := fun k ↦ ?_, beta_a_ge := ?_, beta_u_ge := fun k ↦ ?_
      beta_eve_le := fun m k ↦ ?_, lmi_eve_secrecy := hL.lmi_eve_secrecy }
  · calc
      net.slotTaskBits k - (L.f_l k / net.D_cyc k) * net.hatDeltaT
        ≤ Real.exp (L.t k + L.r k) * net.hatDeltaT * net.B := hL.exp_rate_gu_ge k
      _ = (Real.exp (L.t k) * net.hatDeltaT * net.B) * Real.exp (L.r k) := by
        rw [Real.exp_add]; ring
      _ ≤ (Real.exp (L.t k) * net.hatDeltaT * net.B) *
            Real.logb 2 (1 + L.alpha k / net.sigma_gu_sq k) :=
        mul_le_mul_of_nonneg_left (hL.r_bounds.1 k)
          (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hhat) hB)
  · have hsub : (∑ k : Fin K, (net.slotTaskBits k / net.hatDeltaT - L.f_l k / net.D_cyc k -
          Real.exp (L.g k + L.t_a) / net.D_cyc k)) ≤ Real.exp (L.t_a + L.r_a) * net.B := by
      rw [Finset.sum_sub_distrib]; linarith [hL.exp_rate_uav_ge]
    calc
      (∑ k : Fin K, (net.slotTaskBits k / net.hatDeltaT - L.f_l k / net.D_cyc k -
          Real.exp (L.g k + L.t_a) / net.D_cyc k))
        ≤ Real.exp (L.t_a + L.r_a) * net.B := hsub
      _ = (Real.exp L.t_a * net.B) * Real.exp L.r_a := by rw [Real.exp_add]; ring
      _ ≤ (Real.exp L.t_a * net.B) * Real.logb 2 (1 + L.alpha_a / net.sigma_a_sq) :=
        mul_le_mul_of_nonneg_left hL.r_bounds.2 (mul_nonneg (Real.exp_nonneg _) hB)
  · rw [dist3D_sq]
    exact (mul_le_exp_add_of_le_exp (hL.gamma_bounds.1 k) (by positivity)
      (hL.s_bounds.1 k)).trans (hL.exp_beta_ge.1 k)
  · rw [dist3D_sq]
    exact (mul_le_exp_add_of_le_exp hL.gamma_bounds.2.1 (by positivity)
      hL.s_bounds.2.2).trans hL.exp_beta_ge.2
  · rw [dist3D_sq, add_mul]
    linarith [mul_le_exp_add_of_le_exp (hL.gamma_bounds.2.2.1 k) (by positivity) (hL.s_bounds.1 k),
      hL.exp_beta_u_ge k]
  · rw [dist3D_sq]
    linarith [mul_le_exp_add_of_le_exp (hL.gamma_bounds.2.2.2 m k) (by positivity)
      (hL.s_bounds.2.1 m), hL.exp_beta_eve_le m k]

/-- Any feasible schedule of Problem $\mathbf{P}_4$ with strictly positive `(α_k, α_a, λ_k^u,
λ_{m,k}^u)` lifts to a feasible schedule of Problem $\mathbf{P}_5$. -/
theorem exists_isFeasibleP5_of_isFeasibleP4_pos {K M N Nx Ny : ℕ}
    {net : Network K M N Nx Ny} (hnet : net.IsPhysical)
    {slotIdx : ℕ} {q_prev : PlaneCoord} {L : ScheduleP4 K M Nx Ny}
    (hL : IsFeasibleP4 net slotIdx q_prev L)
    (hpos : (∀ k, 0 < L.alpha k) ∧ 0 < L.alpha_a ∧ (∀ k, 0 < L.lam_u k) ∧
      ∀ m k, 0 < L.lam_eve m k) :
    ∃ L5 : ScheduleP5 K M Nx Ny,
      L5.toScheduleP4 = L ∧ IsFeasibleP5 net slotIdx q_prev L5 := by
  let L5 : ScheduleP5 K M Nx Ny :=
    { toScheduleP4 := L, r := fun k ↦ Real.log (Real.logb 2 (1 + L.alpha k / net.sigma_gu_sq k))
      r_a := Real.log (Real.logb 2 (1 + L.alpha_a / net.sigma_a_sq))
      gamma := fun k ↦ Real.log (L.alpha k + L.lam k), gamma_a := Real.log (L.alpha_a + L.lam_a)
      gamma_u := fun k ↦ Real.log (L.lam_u k), gamma_eve := fun m k ↦ Real.log (L.lam_eve m k)
      s := fun k ↦ Real.log (‖L.q - net.u_gu k‖ ^ 2 + net.H ^ 2)
      s_eve := fun m ↦ Real.log (‖L.q - net.u_eve m‖ ^ 2 + net.H ^ 2)
      s_a := Real.log (‖L.q - net.u_a‖ ^ 2 + net.H ^ 2) }
  have hH_pos : 0 < net.H ^ 2 := sq_pos_of_pos hnet.H_pos
  have hd_gu_pos : ∀ k, 0 < ‖L.q - net.u_gu k‖ ^ 2 + net.H ^ 2 := fun _ ↦ by positivity
  have hd_eve_pos : ∀ m, 0 < ‖L.q - net.u_eve m‖ ^ 2 + net.H ^ 2 := fun _ ↦ by positivity
  have hd_a_pos : 0 < ‖L.q - net.u_a‖ ^ 2 + net.H ^ 2 := by positivity
  have hlog_gu_pos : ∀ k, 0 < Real.logb 2 (1 + L.alpha k / net.sigma_gu_sq k) := fun k ↦
    Real.logb_pos (by norm_num) (by linarith [div_pos (hpos.1 k) (hnet.sigma_gu_sq_pos k)])
  have hlog_a_pos : 0 < Real.logb 2 (1 + L.alpha_a / net.sigma_a_sq) :=
    Real.logb_pos (by norm_num) (by linarith [div_pos hpos.2.1 hnet.sigma_a_sq_pos])
  refine ⟨L5, rfl,
    { toIsCommonP4Core := hL.toIsCommonP4Core
      gamma_bounds := ⟨fun k ↦ (Real.exp_log
          (add_pos_of_pos_of_nonneg (hpos.1 k) (hL.lam_nonneg.1 k))).ge,
        (Real.exp_log (add_pos_of_pos_of_nonneg hpos.2.1 hL.lam_nonneg.2.1)).ge,
        fun k ↦ (Real.exp_log (hpos.2.2.1 k)).ge,
        fun m k ↦ (Real.exp_log (hpos.2.2.2 m k)).ge⟩
      s_bounds := ⟨fun k ↦ (Real.exp_log (hd_gu_pos k)).ge,
        fun m ↦ (Real.exp_log (hd_eve_pos m)).ge, (Real.exp_log hd_a_pos).ge⟩
      exp_beta_ge := ⟨fun k ↦ ?_, ?_⟩, exp_beta_u_ge := fun k ↦ ?_
      exp_beta_eve_le := fun m k ↦ ?_
      r_bounds := ⟨fun k ↦ (Real.exp_log (hlog_gu_pos k)).le, (Real.exp_log hlog_a_pos).le⟩
      exp_rate_gu_ge := fun k ↦ ?_, exp_rate_uav_ge := ?_
      lmi_eve_secrecy := hL.lmi_eve_secrecy }⟩
  · dsimp [L5]
    rw [Real.exp_add, Real.exp_log (add_pos_of_pos_of_nonneg (hpos.1 k) (hL.lam_nonneg.1 k)),
      Real.exp_log (hd_gu_pos k), ← dist3D_sq]
    exact hL.beta_ge k
  · dsimp [L5]
    rw [Real.exp_add, Real.exp_log (add_pos_of_pos_of_nonneg hpos.2.1 hL.lam_nonneg.2.1),
      Real.exp_log hd_a_pos, ← dist3D_sq]
    exact hL.beta_a_ge
  · dsimp [L5]; rw [Real.exp_add, Real.exp_log (hpos.2.2.1 k), Real.exp_log (hd_gu_pos k)]
    have hb := hL.beta_u_ge k; rw [dist3D_sq] at hb; linarith
  · dsimp [L5]; rw [Real.exp_add, Real.exp_log (hpos.2.2.2 m k), Real.exp_log (hd_eve_pos m)]
    have hb := hL.beta_eve_le m k; rw [dist3D_sq] at hb; linarith
  · dsimp [L5]; rw [Real.exp_add, Real.exp_log (hlog_gu_pos k)]; linarith [hL.exp_offload_gu_ge k]
  · dsimp [L5]; rw [Real.exp_add, Real.exp_log hlog_a_pos]
    have huav := hL.exp_offload_uav_ge; rw [Finset.sum_sub_distrib] at huav; linarith

/-! ### Physical 4-Antenna Witness Network and Errata Counterexamples -/

private lemma exp_bounds_elementary :
    (1 / 16 : ℝ) ≤ Real.exp (-2) ∧ Real.exp (-2) ≤ (1 / 4 : ℝ) ∧
      Real.exp 1 ≤ 4 ∧ Real.exp 2 ≤ 16 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
  have h2 : (1 / 16 : ℝ) ≤ Real.exp (-2) := by
    have hp := pow_le_pow_left₀ (by norm_num) h1 4; rw [← Real.exp_nat_mul] at hp; norm_num at hp
    exact hp
  have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have hp := pow_le_pow_left₀ (by norm_num) h3 2; rw [← Real.exp_nat_mul] at hp; norm_num at hp
    exact hp
  have h5 : Real.exp (-2) ≤ (1 / 4 : ℝ) := by
    have hinv := (inv_le_inv₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 4)).mpr h4
    rw [← Real.exp_neg] at hinv; linarith
  have h6 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hp := pow_le_pow_left₀ (by norm_num) h1 2; rw [← Real.exp_nat_mul] at hp; norm_num at hp
    exact hp
  have h7 : Real.exp 1 ≤ 4 := by
    have hinv := (inv_le_inv₀ (Real.exp_pos (-1)) (by norm_num : (0 : ℝ) < 1 / 4)).mpr h6
    rw [Real.exp_neg, inv_inv] at hinv; linarith
  have h8 : Real.exp 2 ≤ 16 := by
    have hp := pow_le_pow_left₀ (Real.exp_nonneg 1) h7 2
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
  exact ⟨h2, h5, h7, h8⟩

private lemma posSemidef_complexHomogQuadMatrix_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℝ} (hm : 0 < m) (b : ι → ℂ) {c : ℝ} (hc : complexVecNormSq b / m ≤ c) :
    (Matrix.complexHomogQuadMatrix (m • (1 : Matrix ι ι ℂ)) b c).PosSemidef := by
  rw [Matrix.complexHomogQuadMatrix_posSemidef_iff]
  refine ⟨(Matrix.PosSemidef.one.smul hm.le).isHermitian, fun x ↦ ?_⟩
  rw [Matrix.complexInhomogQuad_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← complexVecNormSq_eq_re_dotProduct]
  have hquad : m * complexVecNormSq x + 2 * (star b ⬝ᵥ x).re =
      (∑ i : ι, m * Complex.normSq (x i + ((m⁻¹ : ℝ) : ℂ) * b i)) -
        complexVecNormSq b / m := by
    simp only [complexVecNormSq_apply, dotProduct, Pi.star_apply, Complex.star_def,
      Complex.re_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hm.ne']; ring
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    mul_nonneg hm.le (Complex.normSq_nonneg (x i + ((m⁻¹ : ℝ) : ℂ) * b i))]

private noncomputable def sampleNetwork : Network 2 2 2 2 2 where
  u_gu := ![mkCoord 1 0, mkCoord 0 1]; u_eve := ![mkCoord (-1) 0, mkCoord 0 (-1)]
  u_a := mkCoord 1 0; q_I := mkCoord 0 0; q_F := mkCoord 0 0
  T_period := 2; H := 1; deltaT := 1; t_d := 1 / 2
  P_0 := 1; P_H := 1; U_tip := 1; rho_0 := 1; A_disc := 1; d_0 := 1; s_rot := 1; v_0 := 1
  lambda_c := 4 * Real.pi; b_ant := 1 / 2; c_light := 1; f_c := 1
  C_gu := fun _ ↦ (1000 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ)
  C_eve := fun _ ↦ (1000 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ)
  C_a := (1000 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ)
  B := 100; I_bits := fun _ ↦ 1; D_cyc := fun _ ↦ 1; v_l := 1; v_u := 1
  sigma_gu_sq := fun _ ↦ 1; sigma_eve_sq := fun _ ↦ 100; sigma_a_sq := 1
  f_l_max := 10; f_u_max := 10; p_l_max := 100; p_u_max := 1000
  Gamma_req := 1 / 2; Gamma_seq := 1 / 4; V_max := 10; eta := 1

private lemma sampleNetwork_isPhysical : sampleNetwork.IsPhysical := by
  have hpd : ((1000 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one (by norm_num : (0 : ℝ) < 1000)
  refine
    { N_pos := ?_, period_eq := ?_, H_pos := ?_, deltaT_pos := ?_, t_d_nonneg := ?_
      t_d_lt_deltaT := ?_, P_0_pos := ?_, P_H_pos := ?_, U_tip_pos := ?_, rho_0_nonneg := ?_
      A_disc_nonneg := ?_, d_0_nonneg := ?_, s_rot_nonneg := ?_, v_0_pos := ?_
      c_light_pos := ?_, B_pos := ?_, v_l_nonneg := ?_, v_u_nonneg := ?_, sigma_a_sq_pos := ?_
      f_l_max_nonneg := ?_, f_u_max_pos := ?_, p_l_max_pos := ?_, p_u_max_pos := ?_
      Gamma_req_pos := ?_, Gamma_seq_pos := ?_, V_max_nonneg := ?_, eta_pos := ?_
      lambda_c_pos := by dsimp [sampleNetwork]; positivity [Real.pi_pos]
      I_bits_nonneg := fun _ ↦ by norm_num [sampleNetwork]
      D_cyc_pos := fun _ ↦ by norm_num [sampleNetwork]
      sigma_gu_sq_pos := fun _ ↦ by norm_num [sampleNetwork]
      sigma_eve_sq_pos := fun _ ↦ by norm_num [sampleNetwork]
      C_gu_posDef := fun _ ↦ hpd, C_eve_posDef := fun _ ↦ hpd, C_a_posDef := hpd } <;>
    norm_num [sampleNetwork]

private lemma sampleNetwork_rho : sampleNetwork.rho = 1 := by
  simp [rho_apply, sampleNetwork, Real.pi_ne_zero]
private lemma sampleNetwork_dist_gu (k : Fin 2) :
    ‖sampleNetwork.q_I - sampleNetwork.u_gu k‖ ^ 2 + sampleNetwork.H ^ 2 = 2 := by
  fin_cases k <;> simp [sampleNetwork, norm_sq_mkCoord_sub] <;> norm_num
private lemma sampleNetwork_dist_eve (m : Fin 2) :
    ‖sampleNetwork.q_I - sampleNetwork.u_eve m‖ ^ 2 + sampleNetwork.H ^ 2 = 2 := by
  fin_cases m <;> simp [sampleNetwork, norm_sq_mkCoord_sub] <;> norm_num
private lemma sampleNetwork_dist_a :
    ‖sampleNetwork.q_I - sampleNetwork.u_a‖ ^ 2 + sampleNetwork.H ^ 2 = 2 := by
  simp [sampleNetwork, norm_sq_mkCoord_sub]; norm_num

private noncomputable def sampleScheduleP5 (beta_eve_val : ℝ) : ScheduleP5 2 2 2 2 where
  f_l := fun _ ↦ 1 / 2; t := fun _ ↦ -2; t_a := -2; g := fun _ ↦ -2
  p := fun _ ↦ 10; q := sampleNetwork.q_I; alpha := fun _ ↦ 1; alpha_a := 1
  W := fun _ ↦ (10 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ)
  W_a := (10 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ); Z := 0
  lam := fun _ ↦ 1; lam_a := 1; lam_u := fun _ ↦ 1; lam_eve := fun _ _ ↦ 1
  beta := fun _ ↦ 16; beta_a := 16; beta_u := fun _ ↦ 6; beta_eve := fun _ _ ↦ beta_eve_val
  r := fun _ ↦ 0; r_a := 0; gamma := fun _ ↦ 1; gamma_a := 1
  gamma_u := fun _ ↦ 0; gamma_eve := fun _ _ ↦ 0; s := fun _ ↦ 1; s_eve := fun _ ↦ 1; s_a := 1

private lemma complexVecNormSq_smul_real {ι : Type*} [Fintype ι] (r : ℝ) (v : ι → ℂ) :
    complexVecNormSq (((r : ℝ) : ℂ) • v) = r ^ 2 * complexVecNormSq v := by
  simp only [complexVecNormSq_apply, Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma re_star_dotProduct_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (v : ι → ℂ) :
    (star v ⬝ᵥ (r • (1 : Matrix ι ι ℂ)) *ᵥ v).re = r * complexVecNormSq v := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← complexVecNormSq_eq_re_dotProduct]

private lemma sample_X_req (k : Fin 2) :
    X_req sampleNetwork.Gamma_req k
      (fun _ ↦ (10 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ)) 0 =
      (-10 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ) := by
  fin_cases k <;> · ext i j; simp [X_req_apply, sampleNetwork]; ring

private lemma sample_X_seq (k : Fin 2) :
    X_seq sampleNetwork.Gamma_seq k
      (fun _ ↦ (10 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ)) 0 =
      (-30 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ) := by
  fin_cases k <;> · ext i j; simp [X_seq_apply, sampleNetwork]; ring

private lemma sampleScheduleP5_base {beta_eve_val : ℝ} (hb_eve : beta_eve_val ≤ 196) :
    IsFeasibleP5Base sampleNetwork 1 sampleNetwork.q_I (sampleScheduleP5 beta_eve_val) := by
  obtain ⟨hexp_m2_ge, hexp_m2_le, hexp1_le, hexp2_le⟩ := exp_bounds_elementary
  have h10_psd : ((10 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 10)
  have htr10 : (Matrix.trace
      ((10 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ))).re = 40 := by
    simp [Matrix.trace]; norm_num
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hexp1_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine
    { slot_bounds := by decide
      lam_nonneg := ⟨fun _ ↦ by norm_num [sampleScheduleP5], by norm_num [sampleScheduleP5],
        fun _ ↦ by norm_num [sampleScheduleP5], fun _ _ ↦ by norm_num [sampleScheduleP5]⟩
      psd_matrices := ⟨h10_psd, fun _ ↦ h10_psd, Matrix.PosSemidef.zero⟩
      f_l_bounds := fun _ ↦ by norm_num [sampleScheduleP5, sampleNetwork]
      p_bounds := fun _ ↦ by norm_num [sampleScheduleP5, sampleNetwork]
      step_dist_le := by simp [sampleScheduleP5, sampleNetwork]
      rem_dist_le := by simp [sampleScheduleP5, sampleNetwork]
      trace_bounds := by
        dsimp [sampleScheduleP5]; rw [Fin.sum_univ_two, htr10]; norm_num [sampleNetwork]
      exp_time_sum_le := by simp only [sampleScheduleP5, Fin.sum_univ_two]; linarith
      exp_task_split_le := fun _ ↦ by
        simp only [sampleScheduleP5, sampleNetwork, slotTaskBits_apply, hatDeltaT_apply]
        linarith [mul_le_mul hexp_m2_le hexp_m2_le (Real.exp_nonneg _) (by norm_num)]
      exp_f_u_sum_le := by simp only [sampleScheduleP5, sampleNetwork, Fin.sum_univ_two]; linarith
      alpha_dom_pos := ⟨fun _ ↦ by norm_num [sampleScheduleP5, sampleNetwork],
        by norm_num [sampleScheduleP5, sampleNetwork]⟩
      lmi_gu_offload := fun k ↦ ?_, lmi_gu_down := fun k ↦ ?_, lmi_uav_offload := ?_
      gamma_bounds := ⟨fun _ ↦ by dsimp [sampleScheduleP5]; linarith,
        by dsimp [sampleScheduleP5]; linarith, fun _ ↦ by simp [sampleScheduleP5],
        fun _ _ ↦ by simp [sampleScheduleP5]⟩
      s_bounds := ⟨fun k ↦ by dsimp [sampleScheduleP5]; rw [sampleNetwork_dist_gu]; linarith,
        fun m ↦ by dsimp [sampleScheduleP5]; rw [sampleNetwork_dist_eve]; linarith,
        by dsimp [sampleScheduleP5]; rw [sampleNetwork_dist_a]; linarith⟩
      exp_beta_ge := ⟨fun _ ↦ by dsimp [sampleScheduleP5]; norm_num; exact hexp2_le,
        by dsimp [sampleScheduleP5]; norm_num; exact hexp2_le⟩
      exp_beta_u_ge := fun k ↦ by
        dsimp [sampleScheduleP5]; rw [sampleNetwork_dist_gu]; norm_num [sampleNetwork]; linarith
      exp_beta_eve_le := fun m _ ↦ by
        dsimp [sampleScheduleP5]; rw [sampleNetwork_dist_eve]; norm_num [sampleNetwork]; linarith
      r_bounds := ⟨fun _ ↦ by dsimp [sampleScheduleP5, sampleNetwork]; norm_num [hlog2],
        by dsimp [sampleScheduleP5, sampleNetwork]; norm_num [hlog2]⟩
      exp_rate_gu_ge := fun _ ↦ by
        simp only [sampleScheduleP5, sampleNetwork, slotTaskBits_apply, hatDeltaT_apply]
        norm_num; linarith
      exp_rate_uav_ge := by
        simp only [sampleScheduleP5, sampleNetwork, slotTaskBits_apply, hatDeltaT_apply,
          Fin.sum_univ_two]
        norm_num; linarith [Real.exp_nonneg (-4)] }
  · rw [lmiBlockGUOffload_apply]; dsimp [sampleScheduleP5]; rw [sampleNetwork_rho, Real.sqrt_one]
    convert posSemidef_complexHomogQuadMatrix_smul_one (by norm_num : (0 : ℝ) < 1010)
      (((10 : ℝ) : ℂ) • upaSteeringAt sampleNetwork sampleNetwork.q_I (sampleNetwork.u_gu k))
      (c := 10 * 1 * (numAntennas 2 2 : ℝ) - 16) ?_ using 2
    · ext i j; simp [sampleNetwork, Complex.real_smul]; ring
    · ext i; simp
    · rw [complexVecNormSq_smul_real, complexVecNormSq_upaSteeringAt]; norm_num [numAntennas_apply]
  · rw [lmiBlockGUDown_apply]; dsimp [sampleScheduleP5]
    rw [sampleNetwork_rho, Real.sqrt_one, sample_X_req k, re_star_dotProduct_smul_one,
      complexVecNormSq_upaSteeringAt]
    convert posSemidef_complexHomogQuadMatrix_smul_one (by norm_num : (0 : ℝ) < 1010)
      (((10 : ℝ) : ℂ) • upaSteeringAt sampleNetwork sampleNetwork.q_I (sampleNetwork.u_gu k))
      (c := -6 - 1 * (-10 * (numAntennas 2 2 : ℝ))) ?_ using 2
    · ext i j; simp [sampleNetwork, Complex.real_smul]; ring
    · rw [Matrix.smul_mulVec, Matrix.one_mulVec]; ext i; simp [Complex.real_smul]
    · rw [complexVecNormSq_smul_real, complexVecNormSq_upaSteeringAt]; norm_num [numAntennas_apply]
  · rw [lmiBlockUAVOffload_apply]; dsimp [sampleScheduleP5]
    rw [sampleNetwork_rho, Real.sqrt_one, re_star_dotProduct_smul_one,
      complexVecNormSq_upaSteeringAt]
    convert posSemidef_complexHomogQuadMatrix_smul_one (by norm_num : (0 : ℝ) < 1010)
      (((10 : ℝ) : ℂ) • upaSteeringAt sampleNetwork sampleNetwork.q_I sampleNetwork.u_a)
      (c := 1 * (10 * (numAntennas 2 2 : ℝ)) - 16) ?_ using 2
    · ext i j; simp [sampleNetwork, Complex.real_smul]; ring
    · rw [Matrix.smul_mulVec, Matrix.one_mulVec]; ext i; simp [Complex.real_smul]
    · rw [complexVecNormSq_smul_real, complexVecNormSq_upaSteeringAt]; norm_num [numAntennas_apply]

/-- Counterexample to the literal printed constraint list of Problem $\mathbf{P}_5$
(`UAV_MEC_save.tex:726`), where `(\ref{31c})` is cited a second time in place of the eavesdropper
secrecy LMI `(\ref{32c})`: on a physical 4-antenna, 2-user, 2-eavesdropper network with positive
task bits, there exists `L` satisfying `IsFeasibleP5RawTypo` whose projection violates
`IsFeasibleP4`. -/
theorem exists_isFeasibleP5RawTypo_not_isFeasibleP4 :
    ∃ (net : Network 2 2 2 2 2) (L : ScheduleP5 2 2 2 2),
      net.IsPhysical ∧ (∀ k, 0 < net.I_bits k) ∧
      IsFeasibleP5RawTypo net 1 net.q_I L ∧ ¬ IsFeasibleP4 net 1 net.q_I L.toScheduleP4 := by
  refine ⟨sampleNetwork, sampleScheduleP5 0, sampleNetwork_isPhysical,
    fun _ ↦ by norm_num [sampleNetwork], ⟨sampleScheduleP5_base (by norm_num), ?_⟩, ?_⟩
  · intro k; rw [dist3D_sq]; dsimp [sampleScheduleP5]; rw [sampleNetwork_dist_gu]
    norm_num [sampleNetwork]
  · intro hP4
    have hpsd := hP4.lmi_eve_secrecy (0 : Fin 2) (0 : Fin 2)
    rw [lmiBlockEveSecrecy_apply] at hpsd; dsimp [sampleScheduleP5] at hpsd
    rw [Matrix.complexHomogQuadMatrix_posSemidef_iff] at hpsd
    have h0 := hpsd.2 0
    rw [Matrix.complexInhomogQuad_zero, sample_X_seq (0 : Fin 2), sampleNetwork_rho,
      re_star_dotProduct_smul_one, complexVecNormSq_upaSteeringAt] at h0
    norm_num [numAntennas_apply] at h0

/-! ### Epigraph & Induced-Velocity Reformulation $\mathbf{P}_5 \leftrightarrow \mathbf{P}_6$ -/

/-- Equivalence between the induced-velocity inequality `(42d)` and its rationalized form `(43)` on
the positive branch `0 < v2`. -/
theorem induced_vel_sq_iff {v_0 deltaT v2 : ℝ} (hv0 : 0 < v_0) (hΔ : 0 < deltaT) (hv2 : 0 < v2)
    (q_prev q : PlaneCoord) :
    Real.sqrt (1 + ‖q - q_prev‖ ^ 4 / (4 * v_0 ^ 4 * deltaT ^ 4)) -
        ‖q - q_prev‖ ^ 2 / (2 * v_0 ^ 2 * deltaT ^ 2) ≤ v2 ^ 2 ↔
      1 / v2 ^ 2 ≤ v2 ^ 2 + ‖q - q_prev‖ ^ 2 / (v_0 ^ 2 * deltaT ^ 2) := by
  set a : ℝ := ‖q - q_prev‖ ^ 2 / (2 * v_0 ^ 2 * deltaT ^ 2)
  have ha : 0 ≤ a := by positivity
  have h1 : 1 + ‖q - q_prev‖ ^ 4 / (4 * v_0 ^ 4 * deltaT ^ 4) = 1 + a ^ 2 := by
    dsimp [a]; field_simp [hv0.ne', hΔ.ne']; ring
  have h2 : ‖q - q_prev‖ ^ 2 / (v_0 ^ 2 * deltaT ^ 2) = 2 * a := by
    dsimp [a]; field_simp [hv0.ne', hΔ.ne']
  rw [h1, h2, sub_le_iff_le_add, Real.sqrt_le_iff, div_le_iff₀ (sq_pos_of_pos hv2)]
  exact ⟨fun ⟨_, hsq⟩ ↦ by nlinarith, fun hmul ↦ ⟨by positivity, by nlinarith⟩⟩

/-- Bounding the outer induced-power square root by `v2 > 0` from `1 / v2² ≤ v2² + ‖v‖² / v_0²`. -/
theorem induced_vel_sqrt_le_of_inv_sq_le {v_0 deltaT v2 : ℝ}
    (hv0 : 0 < v_0) (hΔ : 0 < deltaT) (hv2 : 0 < v2) {q_prev q : PlaneCoord}
    (h : 1 / v2 ^ 2 ≤ v2 ^ 2 + ‖q - q_prev‖ ^ 2 / (v_0 ^ 2 * deltaT ^ 2)) :
    Real.sqrt (Real.sqrt (1 + ‖q - q_prev‖ ^ 4 / (4 * v_0 ^ 4 * deltaT ^ 4)) -
        ‖q - q_prev‖ ^ 2 / (2 * v_0 ^ 2 * deltaT ^ 2)) ≤ v2 := by
  rw [Real.sqrt_le_iff]; exact ⟨hv2.le, (induced_vel_sq_iff hv0 hΔ hv2 q_prev q).mpr h⟩

/-- Epigraph dominance `τ_2(L.toScheduleP4) ≤ τ_3(L)` for every feasible point of Problem
$\mathbf{P}_6$. -/
theorem tau2_le_tau3_of_isFeasibleP6 {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) {slotIdx : ℕ} {q_prev : PlaneCoord}
    {L : ScheduleP6 K M Nx Ny} (hL : IsFeasibleP6 net slotIdx q_prev L) :
    tau2 net q_prev L.toScheduleP4 ≤ tau3 net L := by
  have hhat : 0 ≤ net.hatDeltaT := hnet.hatDeltaT_pos.le
  have hwa : Real.exp L.t_a * net.hatDeltaT * (Matrix.trace L.W_a).re ≤
      Real.exp (L.t_a + L.zeta_a) * net.hatDeltaT := by
    calc
      Real.exp L.t_a * net.hatDeltaT * (Matrix.trace L.W_a).re
        ≤ Real.exp L.t_a * net.hatDeltaT * Real.exp L.zeta_a :=
          mul_le_mul_of_nonneg_left hL.zeta_a_ge (mul_nonneg (Real.exp_nonneg _) hhat)
      _ = Real.exp (L.t_a + L.zeta_a) * net.hatDeltaT := by rw [Real.exp_add]; ring
  have hgu : (∑ k : Fin K, (net.v_l * L.f_l k ^ 3 * net.hatDeltaT +
        Real.exp (L.t k) * net.hatDeltaT * L.p k)) ≤
      ∑ k : Fin K, (net.v_l * L.f_l k ^ 3 * net.hatDeltaT +
        Real.exp (L.t k + L.zeta k) * net.hatDeltaT) := by
    refine Finset.sum_le_sum fun k _ ↦ add_le_add_right ?_ _
    calc
      Real.exp (L.t k) * net.hatDeltaT * L.p k
        ≤ Real.exp (L.t k) * net.hatDeltaT * Real.exp (L.zeta k) :=
          mul_le_mul_of_nonneg_left (hL.zeta_ge k) (mul_nonneg (Real.exp_nonneg _) hhat)
      _ = Real.exp (L.t k + L.zeta k) * net.hatDeltaT := by rw [Real.exp_add]; ring
  set s : ℝ := ‖L.q - q_prev‖ / net.deltaT
  have hs0 : 0 ≤ s := div_nonneg (norm_nonneg _) hnet.deltaT_pos.le
  have hs2 : s ^ 2 ≤ L.v1 ^ 2 := pow_le_pow_left₀ hs0 hL.v1_ge 2
  have hs3 : s ^ 3 ≤ L.v1 ^ 3 := pow_le_pow_left₀ hs0 hL.v1_ge 3
  have hind : Real.sqrt (Real.sqrt (1 + s ^ 4 / (4 * net.v_0 ^ 4)) -
      s ^ 2 / (2 * net.v_0 ^ 2)) ≤ L.v2 := by
    have hrew1 : s ^ 4 / (4 * net.v_0 ^ 4) =
        ‖L.q - q_prev‖ ^ 4 / (4 * net.v_0 ^ 4 * net.deltaT ^ 4) := by
      dsimp [s]; field_simp [hnet.v_0_pos.ne', hnet.deltaT_pos.ne']
    have hrew2 : s ^ 2 / (2 * net.v_0 ^ 2) =
        ‖L.q - q_prev‖ ^ 2 / (2 * net.v_0 ^ 2 * net.deltaT ^ 2) := by
      dsimp [s]; field_simp [hnet.v_0_pos.ne', hnet.deltaT_pos.ne']
    rw [hrew1, hrew2]
    exact induced_vel_sqrt_le_of_inv_sq_le hnet.v_0_pos hnet.deltaT_pos hL.v2_pos hL.v2_inv_sq_le
  have hprop : propulsionPower net ‖uavVelocity net q_prev L.q‖ ≤
      net.P_0 * (1 + 3 * L.v1 ^ 2 / net.U_tip ^ 2) +
        (1 / 2 : ℝ) * net.d_0 * net.rho_0 * net.s_rot * net.A_disc * L.v1 ^ 3 +
        net.P_H * L.v2 := by
    rw [norm_uavVelocity hnet.deltaT_pos q_prev L.q, propulsionPower_apply]
    have hterm1 : net.P_0 * (1 + 3 * s ^ 2 / net.U_tip ^ 2) ≤
        net.P_0 * (1 + 3 * L.v1 ^ 2 / net.U_tip ^ 2) := by
      have hdiv : 3 * s ^ 2 / net.U_tip ^ 2 ≤ 3 * L.v1 ^ 2 / net.U_tip ^ 2 :=
        div_le_div_of_nonneg_right (by linarith : 3 * s ^ 2 ≤ 3 * L.v1 ^ 2) (sq_nonneg net.U_tip)
      exact mul_le_mul_of_nonneg_left (by linarith) hnet.P_0_pos.le
    have hcoef2 : 0 ≤ (1 / 2 : ℝ) * net.d_0 * net.rho_0 * net.s_rot * net.A_disc := by
      have := hnet.d_0_nonneg; have := hnet.rho_0_nonneg
      have := hnet.s_rot_nonneg; have := hnet.A_disc_nonneg; positivity
    linarith [mul_le_mul_of_nonneg_left hs3 hcoef2, mul_le_mul_of_nonneg_left hind hnet.P_H_pos.le]
  have hprop_dt := mul_le_mul_of_nonneg_right hprop hnet.deltaT_pos.le
  rw [tau2_apply, tau3_apply]
  have hinner :
      (∑ k : Fin K, net.v_u * Real.exp (3 * L.g k + L.t_a) * net.hatDeltaT) +
        Real.exp L.t_a * net.hatDeltaT * (Matrix.trace L.W_a).re +
        net.t_d * ((∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re) +
        propulsionPower net ‖uavVelocity net q_prev L.q‖ * net.deltaT ≤
      (∑ k : Fin K, net.v_u * Real.exp (3 * L.g k + L.t_a) * net.hatDeltaT) +
        Real.exp (L.t_a + L.zeta_a) * net.hatDeltaT +
        net.t_d * ((∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re) +
        (net.P_0 * (1 + 3 * L.v1 ^ 2 / net.U_tip ^ 2) +
          (1 / 2 : ℝ) * net.d_0 * net.rho_0 * net.s_rot * net.A_disc * L.v1 ^ 3 +
          net.P_H * L.v2) * net.deltaT := by linarith
  linarith [mul_le_mul_of_nonneg_left hinner hnet.eta_pos.le]

private lemma induced_v2_optimal_bounds {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) (q_prev q : PlaneCoord) :
    let s := ‖q - q_prev‖ / net.deltaT
    let v2 := Real.sqrt (Real.sqrt (1 + s ^ 4 / (4 * net.v_0 ^ 4)) - s ^ 2 / (2 * net.v_0 ^ 2))
    0 < v2 ∧ 1 / v2 ^ 2 ≤ v2 ^ 2 + ‖q - q_prev‖ ^ 2 / (net.v_0 ^ 2 * net.deltaT ^ 2) := by
  intro s v2
  have hrad_pos : 0 < Real.sqrt (1 + s ^ 4 / (4 * net.v_0 ^ 4)) - s ^ 2 / (2 * net.v_0 ^ 2) :=
    inducedRadicand_pos hnet.v_0_pos.ne' s
  have hv2_pos : 0 < v2 := Real.sqrt_pos.mpr hrad_pos
  refine ⟨hv2_pos, ?_⟩
  rw [← induced_vel_sq_iff hnet.v_0_pos hnet.deltaT_pos hv2_pos q_prev q,
    Real.sq_sqrt hrad_pos.le]
  have h1 : s ^ 4 / (4 * net.v_0 ^ 4) =
      ‖q - q_prev‖ ^ 4 / (4 * net.v_0 ^ 4 * net.deltaT ^ 4) := by
    dsimp [s]; field_simp [hnet.v_0_pos.ne', hnet.deltaT_pos.ne']
  have h2 : s ^ 2 / (2 * net.v_0 ^ 2) =
      ‖q - q_prev‖ ^ 2 / (2 * net.v_0 ^ 2 * net.deltaT ^ 2) := by
    dsimp [s]; field_simp [hnet.v_0_pos.ne', hnet.deltaT_pos.ne']
  rw [← h1, ← h2]

/-- Exact epigraph lift from Problem $\mathbf{P}_5$ to Problem $\mathbf{P}_6$ whenever `0 < p_k` and
`0 < Re(Tr(W_a))`. -/
theorem exists_isFeasibleP6_of_isFeasibleP5_pos {K M N Nx Ny : ℕ}
    {net : Network K M N Nx Ny} (hnet : net.IsPhysical)
    {slotIdx : ℕ} {q_prev : PlaneCoord} {L : ScheduleP5 K M Nx Ny}
    (hL : IsFeasibleP5 net slotIdx q_prev L)
    (hpos : (∀ k, 0 < L.p k) ∧ 0 < (Matrix.trace L.W_a).re) :
    ∃ L6 : ScheduleP6 K M Nx Ny,
      L6.toScheduleP5 = L ∧ IsFeasibleP6 net slotIdx q_prev L6 ∧
      tau3 net L6 = tau2 net q_prev L.toScheduleP4 := by
  let s : ℝ := ‖L.q - q_prev‖ / net.deltaT
  let v2_opt := Real.sqrt (Real.sqrt (1 + s ^ 4 / (4 * net.v_0 ^ 4)) - s ^ 2 / (2 * net.v_0 ^ 2))
  obtain ⟨hv2_pos, hv2_inv⟩ := induced_v2_optimal_bounds hnet q_prev L.q
  let L6 : ScheduleP6 K M Nx Ny :=
    { toScheduleP5 := L, zeta := fun k ↦ Real.log (L.p k)
      zeta_a := Real.log (Matrix.trace L.W_a).re, v1 := s, v2 := v2_opt }
  refine ⟨L6, rfl,
    { toIsFeasibleP5 := hL, zeta_ge := fun k ↦ (Real.exp_log (hpos.1 k)).ge
      zeta_a_ge := (Real.exp_log hpos.2).ge, v1_ge := le_rfl, v2_ne_zero := hv2_pos.ne'
      v2_inv_sq_le := hv2_inv, v2_pos := hv2_pos }, ?_⟩
  simp only [tau3_apply, tau2_apply, L6, v2_opt, s, propulsionPower_apply,
    norm_uavVelocity hnet.deltaT_pos q_prev L.q]
  have hwa : Real.exp (L.t_a + Real.log (Matrix.trace L.W_a).re) * net.hatDeltaT =
      Real.exp L.t_a * net.hatDeltaT * (Matrix.trace L.W_a).re := by
    rw [Real.exp_add, Real.exp_log hpos.2]; ring
  have hgu : (∑ k : Fin K, (net.v_l * L.f_l k ^ 3 * net.hatDeltaT +
        Real.exp (L.t k + Real.log (L.p k)) * net.hatDeltaT)) =
      ∑ k : Fin K, (net.v_l * L.f_l k ^ 3 * net.hatDeltaT +
        Real.exp (L.t k) * net.hatDeltaT * L.p k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.exp_add, Real.exp_log (hpos.1 k)]; ring
  rw [hwa, hgu]

/-- Unconditional `ε`-approximate epigraph lift from Problem $\mathbf{P}_5$ to Problem
$\mathbf{P}_6$ (handling zero transmit powers `p_k = 0` or `Re(Tr(W_a)) = 0` by negative `ζ`). -/
theorem exists_isFeasibleP6_lt_add_eps_of_isFeasibleP5 {K M N Nx Ny : ℕ}
    {net : Network K M N Nx Ny} (hnet : net.IsPhysical)
    {slotIdx : ℕ} {q_prev : PlaneCoord} {L : ScheduleP5 K M Nx Ny}
    (hL : IsFeasibleP5 net slotIdx q_prev L) {eps : ℝ} (heps : 0 < eps) :
    ∃ L6 : ScheduleP6 K M Nx Ny,
      L6.toScheduleP5 = L ∧ IsFeasibleP6 net slotIdx q_prev L6 ∧
      tau3 net L6 < tau2 net q_prev L.toScheduleP4 + eps := by
  let M_scale : ℝ := 1 + net.eta * Real.exp L.t_a * net.hatDeltaT +
    ∑ k : Fin K, Real.exp (L.t k) * net.hatDeltaT
  have hhat_pos : 0 < net.hatDeltaT := hnet.hatDeltaT_pos
  have hM_pos : 0 < M_scale := by
    have h1 : 0 ≤ net.eta * Real.exp L.t_a * net.hatDeltaT := by positivity [hnet.eta_pos, hhat_pos]
    have h2 : 0 ≤ ∑ k : Fin K, Real.exp (L.t k) * net.hatDeltaT :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) hhat_pos.le
    dsimp [M_scale]; linarith
  let δ : ℝ := eps / (2 * M_scale)
  have hδ : 0 < δ := div_pos heps (by positivity)
  let s : ℝ := ‖L.q - q_prev‖ / net.deltaT
  let v2_opt := Real.sqrt (Real.sqrt (1 + s ^ 4 / (4 * net.v_0 ^ 4)) - s ^ 2 / (2 * net.v_0 ^ 2))
  obtain ⟨hv2_pos, hv2_inv⟩ := induced_v2_optimal_bounds hnet q_prev L.q
  let L6 : ScheduleP6 K M Nx Ny :=
    { toScheduleP5 := L, zeta := fun k ↦ Real.log (max (L.p k) δ)
      zeta_a := Real.log (max (Matrix.trace L.W_a).re δ), v1 := s, v2 := v2_opt }
  have hp_pos : ∀ k, 0 < max (L.p k) δ := fun _ ↦ lt_max_of_lt_right hδ
  have hwa_pos : 0 < max (Matrix.trace L.W_a).re δ := lt_max_of_lt_right hδ
  refine ⟨L6, rfl,
    { toIsFeasibleP5 := hL
      zeta_ge := fun k ↦ by dsimp [L6]; rw [Real.exp_log (hp_pos k)]; exact le_max_left _ _
      zeta_a_ge := by dsimp [L6]; rw [Real.exp_log hwa_pos]; exact le_max_left _ _
      v1_ge := le_rfl, v2_ne_zero := hv2_pos.ne', v2_inv_sq_le := hv2_inv, v2_pos := hv2_pos }, ?_⟩
  have htr_wa_nonneg : 0 ≤ (Matrix.trace L.W_a).re :=
    (Complex.nonneg_iff.mp hL.psd_matrices.1.trace_nonneg).1
  have hmax_wa : max (Matrix.trace L.W_a).re δ ≤ (Matrix.trace L.W_a).re + δ :=
    max_le (by linarith) (by linarith)
  have hmax_p : ∀ k, max (L.p k) δ ≤ L.p k + δ := fun k ↦
    max_le (by linarith) (by linarith [(hL.p_bounds k).1])
  have hdiff : tau3 net L6 - tau2 net q_prev L.toScheduleP4 ≤
      (net.eta * Real.exp L.t_a * net.hatDeltaT +
        ∑ k : Fin K, Real.exp (L.t k) * net.hatDeltaT) * δ := by
    simp only [tau3_apply, tau2_apply, L6, v2_opt, s, propulsionPower_apply,
      norm_uavVelocity hnet.deltaT_pos q_prev L.q]
    have hwa_le : Real.exp (L.t_a + Real.log (max (Matrix.trace L.W_a).re δ)) * net.hatDeltaT ≤
        Real.exp L.t_a * net.hatDeltaT * (Matrix.trace L.W_a).re +
          Real.exp L.t_a * net.hatDeltaT * δ := by
      rw [Real.exp_add, Real.exp_log hwa_pos]
      linarith [mul_le_mul_of_nonneg_left hmax_wa (mul_nonneg (Real.exp_nonneg L.t_a) hhat_pos.le)]
    have hgu_le : (∑ k : Fin K, (net.v_l * L.f_l k ^ 3 * net.hatDeltaT +
          Real.exp (L.t k + Real.log (max (L.p k) δ)) * net.hatDeltaT)) ≤
        (∑ k : Fin K, (net.v_l * L.f_l k ^ 3 * net.hatDeltaT +
          Real.exp (L.t k) * net.hatDeltaT * L.p k)) +
          (∑ k : Fin K, Real.exp (L.t k) * net.hatDeltaT) * δ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Real.exp_add, Real.exp_log (hp_pos k)]
      linarith [mul_le_mul_of_nonneg_left (hmax_p k)
        (mul_nonneg (Real.exp_nonneg (L.t k)) hhat_pos.le)]
    linarith [mul_le_mul_of_nonneg_left hwa_le hnet.eta_pos.le]
  have hlt : (net.eta * Real.exp L.t_a * net.hatDeltaT +
      ∑ k : Fin K, Real.exp (L.t k) * net.hatDeltaT) * δ < eps := by
    have hlt_M : net.eta * Real.exp L.t_a * net.hatDeltaT +
        (∑ k : Fin K, Real.exp (L.t k) * net.hatDeltaT) < M_scale := by dsimp [M_scale]; linarith
    calc
      (net.eta * Real.exp L.t_a * net.hatDeltaT +
          ∑ k : Fin K, Real.exp (L.t k) * net.hatDeltaT) * δ
        < M_scale * δ := mul_lt_mul_of_pos_right hlt_M hδ
      _ = eps / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
      _ < eps := half_lt_self heps
  linarith

private lemma tau2_nonneg_of_commonP4Core {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) {slotIdx : ℕ} {q_prev : PlaneCoord}
    {L : ScheduleP4 K M Nx Ny} (hL : IsCommonP4Core net slotIdx q_prev L) :
    0 ≤ tau2 net q_prev L := by
  rw [tau2_apply]
  have hhat : 0 ≤ net.hatDeltaT := hnet.hatDeltaT_pos.le
  have h1 : 0 ≤ ∑ k : Fin K, net.v_u * Real.exp (3 * L.g k + L.t_a) * net.hatDeltaT :=
    Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg hnet.v_u_nonneg (Real.exp_nonneg _)) hhat
  have h2 : 0 ≤ Real.exp L.t_a * net.hatDeltaT * (Matrix.trace L.W_a).re :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) hhat)
      (Complex.nonneg_iff.mp hL.psd_matrices.1.trace_nonneg).1
  have h3 : 0 ≤ net.t_d * ((∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re) :=
    mul_nonneg hnet.t_d_nonneg (add_nonneg
      (Finset.sum_nonneg fun k _ ↦ (Complex.nonneg_iff.mp (hL.psd_matrices.2.1 k).trace_nonneg).1)
      (Complex.nonneg_iff.mp hL.psd_matrices.2.2.trace_nonneg).1)
  have h4 : 0 ≤ propulsionPower net ‖uavVelocity net q_prev L.q‖ * net.deltaT :=
    mul_nonneg (propulsionPower_nonneg hnet (norm_nonneg _)) hnet.deltaT_pos.le
  have h5 : 0 ≤ ∑ k : Fin K,
      (net.v_l * L.f_l k ^ 3 * net.hatDeltaT + Real.exp (L.t k) * net.hatDeltaT * L.p k) :=
    Finset.sum_nonneg fun k _ ↦ add_nonneg
      (mul_nonneg (mul_nonneg hnet.v_l_nonneg (pow_nonneg (hL.f_l_bounds k).1 3)) hhat)
      (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hhat) (hL.p_bounds k).1)
  have heta := mul_nonneg hnet.eta_pos.le (show 0 ≤
    (∑ k : Fin K, net.v_u * Real.exp (3 * L.g k + L.t_a) * net.hatDeltaT) +
      Real.exp L.t_a * net.hatDeltaT * (Matrix.trace L.W_a).re +
      net.t_d * ((∑ k : Fin K, (Matrix.trace (L.W k)).re) + (Matrix.trace L.Z).re) +
      propulsionPower net ‖uavVelocity net q_prev L.q‖ * net.deltaT by linarith)
  linarith

/-- Optimal-value equivalence `inf P_6 = inf P_5` whenever Problem $\mathbf{P}_5$ is feasible. -/
theorem sInf_tau3_isFeasibleP6_eq_sInf_tau2_isFeasibleP5 {K M N Nx Ny : ℕ}
    {net : Network K M N Nx Ny} (hnet : net.IsPhysical)
    {slotIdx : ℕ} {q_prev : PlaneCoord}
    (hne : {L : ScheduleP5 K M Nx Ny | IsFeasibleP5 net slotIdx q_prev L}.Nonempty) :
    sInf (tau3 net '' {L | IsFeasibleP6 net slotIdx q_prev L}) =
      sInf ((fun L : ScheduleP5 K M Nx Ny ↦ tau2 net q_prev L.toScheduleP4) ''
        {L | IsFeasibleP5 net slotIdx q_prev L}) := by
  let S6 := tau3 net '' {L : ScheduleP6 K M Nx Ny | IsFeasibleP6 net slotIdx q_prev L}
  let S5 := (fun L : ScheduleP5 K M Nx Ny ↦ tau2 net q_prev L.toScheduleP4) ''
    {L | IsFeasibleP5 net slotIdx q_prev L}
  obtain ⟨L0, hL0⟩ := hne
  obtain ⟨L6_0, _, hL6_0, _⟩ := exists_isFeasibleP6_lt_add_eps_of_isFeasibleP5 hnet hL0 zero_lt_one
  have hS5_ne : S5.Nonempty := ⟨_, L0, hL0, rfl⟩
  have hS6_ne : S6.Nonempty := ⟨_, L6_0, hL6_0, rfl⟩
  have hS5_bdd : BddBelow S5 := by
    refine ⟨0, ?_⟩; rintro _ ⟨L, hL, rfl⟩
    exact tau2_nonneg_of_commonP4Core hnet hL.toIsCommonP4Core
  have hS6_bdd : BddBelow S6 := by
    refine ⟨0, ?_⟩; rintro _ ⟨L, hL, rfl⟩
    exact (tau2_nonneg_of_commonP4Core hnet hL.toIsCommonP4Core).trans
      (tau2_le_tau3_of_isFeasibleP6 hnet hL)
  apply le_antisymm
  · apply le_of_forall_pos_lt_add; intro eps heps
    have hex : ∃ y ∈ S5, y < sInf S5 + eps / 2 :=
      exists_lt_of_csInf_lt hS5_ne (by linarith [half_pos heps])
    rcases hex with ⟨_, ⟨L5, hL5, rfl⟩, hlt5⟩
    obtain ⟨L6, _, hL6, hlt6⟩ :=
      exists_isFeasibleP6_lt_add_eps_of_isFeasibleP5 hnet hL5 (half_pos heps)
    linarith [csInf_le hS6_bdd ⟨L6, hL6, rfl⟩]
  · refine le_csInf hS6_ne ?_; rintro _ ⟨L6, hL6, rfl⟩
    exact (csInf_le hS5_bdd ⟨L6.toScheduleP5, hL6.toIsFeasibleP5, rfl⟩).trans
      (tau2_le_tau3_of_isFeasibleP6 hnet hL6)

/-- Counterexample when `0 < v_2` is omitted in Eq. `(43)` / Problem $\mathbf{P}_6$
(`UAV_MEC_save.tex:743`): on a physical 4-antenna network with positive task bits, a negative
induced-velocity variable `v_2 < 0` satisfies `IsFeasibleP6UnconstrainedV2` while driving the
objective `tau3` strictly negative. -/
theorem exists_isFeasibleP6UnconstrainedV2_tau3_neg :
    ∃ (net : Network 2 2 2 2 2) (L : ScheduleP6 2 2 2 2),
      net.IsPhysical ∧ (∀ k, 0 < net.I_bits k) ∧
      IsFeasibleP6UnconstrainedV2 net 1 net.q_I L ∧ tau3 net L < 0 := by
  obtain ⟨_, hexp_m2_le, _, hexp2_le⟩ := exp_bounds_elementary
  let L5 := sampleScheduleP5 150
  have hP5 : IsFeasibleP5 sampleNetwork 1 sampleNetwork.q_I L5 := by
    refine { toIsFeasibleP5Base := sampleScheduleP5_base (by norm_num)
             lmi_eve_secrecy := fun m k ↦ ?_ }
    rw [lmiBlockEveSecrecy_apply]; dsimp [L5, sampleScheduleP5]
    rw [sampleNetwork_rho, Real.sqrt_one, sample_X_seq k, re_star_dotProduct_smul_one,
      complexVecNormSq_upaSteeringAt]
    convert posSemidef_complexHomogQuadMatrix_smul_one (by norm_num : (0 : ℝ) < 970)
      (((-30 : ℝ) : ℂ) • upaSteeringAt sampleNetwork sampleNetwork.q_I (sampleNetwork.u_eve m))
      (c := 150 + 1 * (-30 * (numAntennas 2 2 : ℝ))) ?_ using 2
    · ext i j; simp [sampleNetwork, Complex.real_smul]; ring
    · rw [Matrix.smul_mulVec, Matrix.one_mulVec]; ext i; simp [Complex.real_smul]
    · rw [complexVecNormSq_smul_real, complexVecNormSq_upaSteeringAt]; norm_num [numAntennas_apply]
  let L6 : ScheduleP6 2 2 2 2 :=
    { toScheduleP5 := L5, zeta := fun _ ↦ 4, zeta_a := 6, v1 := 0, v2 := -10000 }
  have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hexp4_ge : (16 : ℝ) ≤ Real.exp 4 := by
    have hp := pow_le_pow_left₀ (by norm_num) h3 4; rw [← Real.exp_nat_mul] at hp; norm_num at hp
    exact hp
  have hexp6_ge : (64 : ℝ) ≤ Real.exp 6 := by
    have hp := pow_le_pow_left₀ (by norm_num) h3 6; rw [← Real.exp_nat_mul] at hp; norm_num at hp
    exact hp
  have hexp4_le : Real.exp 4 ≤ 256 := by
    have hp := pow_le_pow_left₀ (Real.exp_nonneg 2) hexp2_le 2
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
  have htr10 : (Matrix.trace
      ((10 : ℝ) • (1 : Matrix (AntennaIdx 2 2) (AntennaIdx 2 2) ℂ))).re = 40 := by
    simp [Matrix.trace]; norm_num
  refine ⟨sampleNetwork, L6, sampleNetwork_isPhysical, fun _ ↦ by norm_num [sampleNetwork],
    { toIsFeasibleP5 := hP5
      zeta_ge := fun _ ↦ by dsimp [L6, L5, sampleScheduleP5]; linarith
      zeta_a_ge := by dsimp [L6, L5, sampleScheduleP5]; rw [htr10]; linarith
      v1_ge := by simp [L6, L5, sampleScheduleP5], v2_ne_zero := by norm_num [L6]
      v2_inv_sq_le := by simp [L6, L5, sampleScheduleP5]; norm_num }, ?_⟩
  simp only [tau3_apply, L6, L5, sampleScheduleP5, sampleNetwork, hatDeltaT_apply,
    Fin.sum_univ_two]
  rw [htr10]; norm_num; linarith [Real.exp_le_one_iff.mpr (by norm_num : (-8 : ℝ) ≤ 0)]

/-! ### First-Order Taylor Surrogates and Inner Approximation $\mathbf{P}_7 \to \mathbf{P}_6$ -/

private lemma expLinearApprox_apply (x_bar x : ℝ) :
    expLinearApprox x_bar x = Real.exp x_bar + Real.exp x_bar * (x - x_bar) := rfl
private lemma chi1_apply (s_eve_bar s_eve : ℝ) :
    chi1 s_eve_bar s_eve = expLinearApprox s_eve_bar s_eve := rfl
private lemma chi2_apply (t_bar r_bar t_k r_k : ℝ) :
    chi2 t_bar r_bar t_k r_k = expLinearApprox (t_bar + r_bar) (t_k + r_k) := rfl
private lemma chi3_apply {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (t_a_bar r_a_bar : ℝ) (g_bar : Fin K → ℝ) (t_a r_a : ℝ) (g : Fin K → ℝ) :
    chi3 net t_a_bar r_a_bar g_bar t_a r_a g =
      expLinearApprox (t_a_bar + r_a_bar) (t_a + r_a) * net.B +
        ∑ k : Fin K, expLinearApprox (g_bar k + t_a_bar) (g k + t_a) / net.D_cyc k := rfl
private lemma chi4_apply {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (m : Fin M) (q_bar q : PlaneCoord) :
    chi4 net m q_bar q =
      ‖q_bar - net.u_eve m‖ ^ 2 + net.H ^ 2 + 2 * inner ℝ (q_bar - net.u_eve m) (q - q_bar) := rfl
private lemma chi5_apply {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q_bar : PlaneCoord) (v2_bar : ℝ) (q : PlaneCoord) (v2 : ℝ) :
    chi5 net q_prev q_bar v2_bar q v2 =
      v2_bar ^ 2 + ‖q_bar - q_prev‖ ^ 2 / (net.v_0 ^ 2 * net.deltaT ^ 2) +
        2 * v2_bar * (v2 - v2_bar) +
        2 * inner ℝ (q_bar - q_prev) (q - q_bar) / (net.v_0 ^ 2 * net.deltaT ^ 2) := rfl

/-- Global first-order convexity lower bound `exp(x̄) + exp(x̄)(x - x̄) ≤ exp(x)`. -/
theorem expLinearApprox_le_exp (x_bar x : ℝ) : expLinearApprox x_bar x ≤ Real.exp x := by
  rw [expLinearApprox_apply]
  have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - x_bar)) (Real.exp_nonneg x_bar)
  have hadd : Real.exp x_bar * Real.exp (x - x_bar) = Real.exp x := by rw [← Real.exp_add]; ring_nf
  linarith

@[simp]
theorem expLinearApprox_self (x_bar : ℝ) : expLinearApprox x_bar x_bar = Real.exp x_bar := by
  rw [expLinearApprox_apply]; ring

/-- Global Taylor lower bound `χ_1(s̄_{Eve,m}, s_{Eve,m}) ≤ exp(s_{Eve,m})`. -/
theorem chi1_le_exp (s_eve_bar s_eve : ℝ) : chi1 s_eve_bar s_eve ≤ Real.exp s_eve := by
  rw [chi1_apply]; exact expLinearApprox_le_exp s_eve_bar s_eve

@[simp]
theorem chi1_self (s_eve_bar : ℝ) : chi1 s_eve_bar s_eve_bar = Real.exp s_eve_bar := by
  rw [chi1_apply, expLinearApprox_self]

/-- Global Taylor lower bound `χ_2(t̄_k, r̄_k, t_k, r_k) ≤ exp(t_k + r_k)`. -/
theorem chi2_le_exp (t_bar r_bar t_k r_k : ℝ) :
    chi2 t_bar r_bar t_k r_k ≤ Real.exp (t_k + r_k) := by
  rw [chi2_apply]; exact expLinearApprox_le_exp (t_bar + r_bar) (t_k + r_k)

@[simp]
theorem chi2_self (t_bar r_bar : ℝ) : chi2 t_bar r_bar t_bar r_bar = Real.exp (t_bar + r_bar) := by
  rw [chi2_apply, expLinearApprox_self]

/-- Global Taylor lower bound for `χ_3` when `0 ≤ B` and `0 < D_k`. -/
theorem chi3_le {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hB : 0 ≤ net.B) (hD : ∀ k, 0 < net.D_cyc k)
    (t_a_bar r_a_bar : ℝ) (g_bar : Fin K → ℝ) (t_a r_a : ℝ) (g : Fin K → ℝ) :
    chi3 net t_a_bar r_a_bar g_bar t_a r_a g ≤
      Real.exp (t_a + r_a) * net.B + ∑ k : Fin K, Real.exp (g k + t_a) / net.D_cyc k := by
  rw [chi3_apply]
  exact add_le_add (mul_le_mul_of_nonneg_right (expLinearApprox_le_exp _ _) hB)
    (Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right (expLinearApprox_le_exp _ _) (hD k).le)

@[simp]
theorem chi3_self {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (t_a_bar r_a_bar : ℝ) (g_bar : Fin K → ℝ) :
    chi3 net t_a_bar r_a_bar g_bar t_a_bar r_a_bar g_bar =
      Real.exp (t_a_bar + r_a_bar) * net.B +
        ∑ k : Fin K, Real.exp (g_bar k + t_a_bar) / net.D_cyc k := by rw [chi3_apply]; simp

/-- Global Taylor lower bound `χ_4^m(q̄, q) ≤ ‖q - u_{Eve,m}‖² + H²`. -/
theorem chi4_le_dist_sq {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (m : Fin M) (q_bar q : PlaneCoord) :
    chi4 net m q_bar q ≤ ‖q - net.u_eve m‖ ^ 2 + net.H ^ 2 := by
  rw [chi4_apply]
  have hsplit : q - net.u_eve m = (q_bar - net.u_eve m) + (q - q_bar) := by abel
  have hnorm := norm_add_sq_real (q_bar - net.u_eve m) (q - q_bar)
  rw [← hsplit] at hnorm; linarith [sq_nonneg ‖q - q_bar‖]

@[simp]
theorem chi4_self {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (m : Fin M) (q_bar : PlaneCoord) :
    chi4 net m q_bar q_bar = ‖q_bar - net.u_eve m‖ ^ 2 + net.H ^ 2 := by rw [chi4_apply]; simp

/-- Global Taylor lower bound `χ_5(q̄, v̄_2, q, v_2) ≤ v_2² + ‖q - q_prev‖² / (v_0² Δ_T²)`. -/
theorem chi5_le_vel_sq {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hv0 : net.v_0 ≠ 0) (hΔ : net.deltaT ≠ 0)
    (q_prev q_bar : PlaneCoord) (v2_bar : ℝ) (q : PlaneCoord) (v2 : ℝ) :
    chi5 net q_prev q_bar v2_bar q v2 ≤
      v2 ^ 2 + ‖q - q_prev‖ ^ 2 / (net.v_0 ^ 2 * net.deltaT ^ 2) := by
  rw [chi5_apply]
  have hden : 0 < net.v_0 ^ 2 * net.deltaT ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hv0) (sq_pos_of_ne_zero hΔ)
  have hsplit : q - q_prev = (q_bar - q_prev) + (q - q_bar) := by abel
  have hnorm := norm_add_sq_real (q_bar - q_prev) (q - q_bar)
  rw [← hsplit] at hnorm
  have hdiv := div_le_div_of_nonneg_right
    (show ‖q_bar - q_prev‖ ^ 2 + 2 * inner ℝ (q_bar - q_prev) (q - q_bar) ≤ ‖q - q_prev‖ ^ 2 by
      linarith [sq_nonneg ‖q - q_bar‖]) hden.le
  rw [add_div] at hdiv; nlinarith [sq_nonneg (v2 - v2_bar)]

@[simp]
theorem chi5_self {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q_bar : PlaneCoord) (v2_bar : ℝ) :
    chi5 net q_prev q_bar v2_bar q_bar v2_bar =
      v2_bar ^ 2 + ‖q_bar - q_prev‖ ^ 2 / (net.v_0 ^ 2 * net.deltaT ^ 2) := by rw [chi5_apply]; simp

/-- Inner-approximation soundness: every feasible solution of Problem $\mathbf{P}_7$ around any
expansion point `Lbar` is feasible for Problem $\mathbf{P}_6`. -/
theorem isFeasibleP6_of_isFeasibleP7 {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) {slotIdx : ℕ} {q_prev : PlaneCoord}
    {Lbar L : ScheduleP6 K M Nx Ny} (hL : IsFeasibleP7 net slotIdx q_prev Lbar L) :
    IsFeasibleP6 net slotIdx q_prev L := by
  have hhatB : 0 ≤ net.hatDeltaT * net.B := mul_nonneg hnet.hatDeltaT_pos.le hnet.B_pos.le
  exact
    { toIsCommonP4Core := hL.toIsCommonP4Core
      gamma_bounds := ⟨fun k ↦ (hL.lin_gamma_bounds.1 k).trans (expLinearApprox_le_exp _ _),
        hL.lin_gamma_bounds.2.1.trans (expLinearApprox_le_exp _ _),
        fun k ↦ (hL.lin_gamma_bounds.2.2.1 k).trans (expLinearApprox_le_exp _ _),
        fun m k ↦ (hL.lin_gamma_bounds.2.2.2 m k).trans (expLinearApprox_le_exp _ _)⟩
      s_bounds := ⟨fun k ↦ (hL.lin_s_bounds.1 k).trans (expLinearApprox_le_exp _ _),
        fun m ↦ (hL.lin_s_bounds.2.1 m).trans (chi1_le_exp _ _),
        hL.lin_s_bounds.2.2.trans (expLinearApprox_le_exp _ _)⟩
      exp_beta_ge := hL.exp_beta_ge, exp_beta_u_ge := hL.exp_beta_u_ge, r_bounds := hL.r_bounds
      exp_beta_eve_le := fun m k ↦ (hL.lin_beta_eve_le m k).trans
        (mul_le_mul_of_nonneg_left (chi4_le_dist_sq net m Lbar.q L.q) (hnet.sigma_eve_sq_pos m).le)
      exp_rate_gu_ge := fun k ↦ (hL.lin_rate_gu_ge k).trans <| by
        linarith [mul_le_mul_of_nonneg_right (chi2_le_exp (Lbar.t k) (Lbar.r k) (L.t k) (L.r k))
          hhatB]
      exp_rate_uav_ge := hL.lin_rate_uav_ge.trans
        (chi3_le hnet.B_pos.le hnet.D_cyc_pos Lbar.t_a Lbar.r_a Lbar.g L.t_a L.r_a L.g)
      lmi_eve_secrecy := hL.lmi_eve_secrecy
      zeta_ge := fun k ↦ (hL.lin_zeta_bounds.1 k).trans (expLinearApprox_le_exp _ _)
      zeta_a_ge := hL.lin_zeta_bounds.2.trans (expLinearApprox_le_exp _ _)
      v1_ge := hL.v1_ge, v2_ne_zero := hL.v2_ne_zero, v2_pos := hL.v2_pos
      v2_inv_sq_le := hL.lin_v2_inv_sq_le.trans
        (chi5_le_vel_sq hnet.v_0_pos.ne' hnet.deltaT_pos.ne' q_prev Lbar.q Lbar.v2 L.q L.v2) }

/-- Exact tightness at the expansion point: `Lbar` is feasible for $\mathbf{P}_7$ around `Lbar` if
and only if `Lbar` is feasible for $\mathbf{P}_6$. -/
theorem isFeasibleP7_self_iff_isFeasibleP6 {K M N Nx Ny : ℕ}
    (net : Network K M N Nx Ny) (slotIdx : ℕ) (q_prev : PlaneCoord)
    (Lbar : ScheduleP6 K M Nx Ny) :
    IsFeasibleP7 net slotIdx q_prev Lbar Lbar ↔ IsFeasibleP6 net slotIdx q_prev Lbar := by
  constructor
  · intro h
    exact { toIsCommonP4Core := h.toIsCommonP4Core, exp_beta_ge := h.exp_beta_ge
            exp_beta_u_ge := h.exp_beta_u_ge, r_bounds := h.r_bounds, v1_ge := h.v1_ge
            lmi_eve_secrecy := h.lmi_eve_secrecy, v2_ne_zero := h.v2_ne_zero, v2_pos := h.v2_pos
            gamma_bounds := by simpa using h.lin_gamma_bounds
            s_bounds := by simpa using h.lin_s_bounds
            exp_beta_eve_le := fun m k ↦ by simpa using h.lin_beta_eve_le m k
            exp_rate_gu_ge := fun k ↦ by simpa using h.lin_rate_gu_ge k
            exp_rate_uav_ge := by simpa using h.lin_rate_uav_ge
            zeta_ge := fun k ↦ by simpa using h.lin_zeta_bounds.1 k
            zeta_a_ge := by simpa using h.lin_zeta_bounds.2
            v2_inv_sq_le := by simpa using h.lin_v2_inv_sq_le }
  · intro h
    exact { toIsCommonP4Core := h.toIsCommonP4Core, exp_beta_ge := h.exp_beta_ge
            exp_beta_u_ge := h.exp_beta_u_ge, r_bounds := h.r_bounds, v1_ge := h.v1_ge
            lmi_eve_secrecy := h.lmi_eve_secrecy, v2_ne_zero := h.v2_ne_zero, v2_pos := h.v2_pos
            lin_gamma_bounds := by simpa using h.gamma_bounds
            lin_s_bounds := by simpa using h.s_bounds
            lin_rate_gu_ge := fun k ↦ by simpa using h.exp_rate_gu_ge k
            lin_rate_uav_ge := by simpa using h.exp_rate_uav_ge
            lin_beta_eve_le := fun m k ↦ by simpa using h.exp_beta_eve_le m k
            lin_zeta_bounds := ⟨fun k ↦ by simpa using h.zeta_ge k, by simpa using h.zeta_a_ge⟩
            lin_v2_inv_sq_le := by simpa using h.v2_inv_sq_le }


end Papers.arxiv_2302_09547
