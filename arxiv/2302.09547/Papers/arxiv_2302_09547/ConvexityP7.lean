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
# Vector Space Structure and Convexity of SCA Subproblem $\mathbf{P}_7$

This module equips `ScheduleP6` with its real vector-space structure and proves convexity of both
the feasible set and the objective function `tau3` of the SCA subproblem $\mathbf{P}_7$ in
Section III.2 of Weihao Mao, Ke Xiong, Yang Lu, Pingyi Fan, and Zhiguo Ding, *"Energy Consumption
Minimization in Secure Multi-antenna UAV-assisted MEC Networks with Channel Uncertainty"*,
`arXiv:2302.09547v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_09547.instAddCommGroupScheduleP6`,
  `Papers.arxiv_2302_09547.instModuleRealScheduleP6`: real vector-space structure on `ScheduleP6`.
- `Papers.arxiv_2302_09547.convex_isFeasibleP7`: convexity of the $\mathbf{P}_7$ feasible set.
- `Papers.arxiv_2302_09547.convexOn_tau3_isFeasibleP7`: convexity of `tau3 net` on the
  $\mathbf{P}_7$ feasible set.

## Source correspondence

Compiled source `UAV_MEC_save.tex` (`arXiv:2302.09547v1`):
- Convexity of Problem $\mathbf{P}_7$ (, lines 777–845):
  `convex_isFeasibleP7`, `convexOn_tau3_isFeasibleP7`.

## Formalization Notes

See `README.md#formalization-notes` for the `0 < v_2` positive-branch guard required on
Eq. `(43)` and Problem $\mathbf{P}_7$ for convexity of `1 / v_2²`.
-/

public section

namespace Papers.arxiv_2302_09547

open Matrix
open scoped ComplexOrder MatrixOrder RealInnerProductSpace

private lemma X_req_apply {K Nx Ny : ℕ} (Gamma_req : ℝ) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) :
    X_req Gamma_req k W Z = Z + (∑ j ∈ Finset.univ.erase k, W j) - Gamma_req⁻¹ • W k := rfl

private lemma X_seq_apply {K Nx Ny : ℕ} (Gamma_seq : ℝ) (k : Fin K)
    (W : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) :
    X_seq Gamma_seq k W Z = Z + (∑ j ∈ Finset.univ.erase k, W j) - Gamma_seq⁻¹ • W k := rfl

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


/-! ### Vector Space Structure on `ScheduleP6` and Convexity of Problem $\mathbf{P}_7$ -/

/-- Zero element on `ScheduleP6 K M Nx Ny`. -/
noncomputable instance instZeroScheduleP6 {K M Nx Ny : ℕ} : Zero (ScheduleP6 K M Nx Ny) where
  zero :=
    { f_l := 0, t := 0, t_a := 0, g := 0, p := 0, q := 0, alpha := 0, alpha_a := 0
      W := 0, W_a := 0, Z := 0, lam := 0, lam_a := 0, lam_u := 0, lam_eve := 0
      beta := 0, beta_a := 0, beta_u := 0, beta_eve := 0, r := 0, r_a := 0
      gamma := 0, gamma_a := 0, gamma_u := 0, gamma_eve := 0, s := 0, s_eve := 0, s_a := 0
      zeta := 0, zeta_a := 0, v1 := 0, v2 := 0 }

/-- Fieldwise addition on `ScheduleP6 K M Nx Ny`. -/
noncomputable instance instAddScheduleP6 {K M Nx Ny : ℕ} : Add (ScheduleP6 K M Nx Ny) where
  add x y :=
    { f_l := x.f_l + y.f_l, t := x.t + y.t, t_a := x.t_a + y.t_a, g := x.g + y.g
      p := x.p + y.p, q := x.q + y.q, alpha := x.alpha + y.alpha, alpha_a := x.alpha_a + y.alpha_a
      W := x.W + y.W, W_a := x.W_a + y.W_a, Z := x.Z + y.Z
      lam := x.lam + y.lam, lam_a := x.lam_a + y.lam_a, lam_u := x.lam_u + y.lam_u
      lam_eve := x.lam_eve + y.lam_eve, beta := x.beta + y.beta, beta_a := x.beta_a + y.beta_a
      beta_u := x.beta_u + y.beta_u, beta_eve := x.beta_eve + y.beta_eve
      r := x.r + y.r, r_a := x.r_a + y.r_a, gamma := x.gamma + y.gamma
      gamma_a := x.gamma_a + y.gamma_a, gamma_u := x.gamma_u + y.gamma_u
      gamma_eve := x.gamma_eve + y.gamma_eve, s := x.s + y.s, s_eve := x.s_eve + y.s_eve
      s_a := x.s_a + y.s_a, zeta := x.zeta + y.zeta, zeta_a := x.zeta_a + y.zeta_a
      v1 := x.v1 + y.v1, v2 := x.v2 + y.v2 }

/-- Fieldwise negation on `ScheduleP6 K M Nx Ny`. -/
noncomputable instance instNegScheduleP6 {K M Nx Ny : ℕ} : Neg (ScheduleP6 K M Nx Ny) where
  neg x :=
    { f_l := -x.f_l, t := -x.t, t_a := -x.t_a, g := -x.g, p := -x.p, q := -x.q
      alpha := -x.alpha, alpha_a := -x.alpha_a, W := -x.W, W_a := -x.W_a, Z := -x.Z
      lam := -x.lam, lam_a := -x.lam_a, lam_u := -x.lam_u, lam_eve := -x.lam_eve
      beta := -x.beta, beta_a := -x.beta_a, beta_u := -x.beta_u, beta_eve := -x.beta_eve
      r := -x.r, r_a := -x.r_a, gamma := -x.gamma, gamma_a := -x.gamma_a
      gamma_u := -x.gamma_u, gamma_eve := -x.gamma_eve, s := -x.s, s_eve := -x.s_eve, s_a := -x.s_a
      zeta := -x.zeta, zeta_a := -x.zeta_a, v1 := -x.v1, v2 := -x.v2 }

/-- Fieldwise subtraction on `ScheduleP6 K M Nx Ny`. -/
noncomputable instance instSubScheduleP6 {K M Nx Ny : ℕ} : Sub (ScheduleP6 K M Nx Ny) where
  sub x y :=
    { f_l := x.f_l - y.f_l, t := x.t - y.t, t_a := x.t_a - y.t_a, g := x.g - y.g
      p := x.p - y.p, q := x.q - y.q, alpha := x.alpha - y.alpha, alpha_a := x.alpha_a - y.alpha_a
      W := x.W - y.W, W_a := x.W_a - y.W_a, Z := x.Z - y.Z
      lam := x.lam - y.lam, lam_a := x.lam_a - y.lam_a, lam_u := x.lam_u - y.lam_u
      lam_eve := x.lam_eve - y.lam_eve, beta := x.beta - y.beta, beta_a := x.beta_a - y.beta_a
      beta_u := x.beta_u - y.beta_u, beta_eve := x.beta_eve - y.beta_eve
      r := x.r - y.r, r_a := x.r_a - y.r_a, gamma := x.gamma - y.gamma
      gamma_a := x.gamma_a - y.gamma_a, gamma_u := x.gamma_u - y.gamma_u
      gamma_eve := x.gamma_eve - y.gamma_eve, s := x.s - y.s, s_eve := x.s_eve - y.s_eve
      s_a := x.s_a - y.s_a, zeta := x.zeta - y.zeta, zeta_a := x.zeta_a - y.zeta_a
      v1 := x.v1 - y.v1, v2 := x.v2 - y.v2 }

/-- Fieldwise real scalar multiplication on `ScheduleP6 K M Nx Ny`. -/
noncomputable instance instSMulRealScheduleP6 {K M Nx Ny : ℕ} :
    SMul ℝ (ScheduleP6 K M Nx Ny) where
  smul c x :=
    { f_l := c • x.f_l, t := c • x.t, t_a := c • x.t_a, g := c • x.g
      p := c • x.p, q := c • x.q, alpha := c • x.alpha, alpha_a := c • x.alpha_a
      W := c • x.W, W_a := c • x.W_a, Z := c • x.Z
      lam := c • x.lam, lam_a := c • x.lam_a, lam_u := c • x.lam_u, lam_eve := c • x.lam_eve
      beta := c • x.beta, beta_a := c • x.beta_a, beta_u := c • x.beta_u, beta_eve := c • x.beta_eve
      r := c • x.r, r_a := c • x.r_a, gamma := c • x.gamma, gamma_a := c • x.gamma_a
      gamma_u := c • x.gamma_u, gamma_eve := c • x.gamma_eve, s := c • x.s, s_eve := c • x.s_eve
      s_a := c • x.s_a, zeta := c • x.zeta, zeta_a := c • x.zeta_a
      v1 := c • x.v1, v2 := c • x.v2 }

private def scheduleP6Tuple {K M Nx Ny : ℕ} (x : ScheduleP6 K M Nx Ny) :=
  ((x.f_l, x.t, x.t_a, x.g, x.p, x.q, x.alpha, x.alpha_a),
    (x.W, x.W_a, x.Z, x.lam, x.lam_a, x.lam_u, x.lam_eve, x.beta),
    (x.beta_a, x.beta_u, x.beta_eve, x.r, x.r_a, x.gamma, x.gamma_a, x.gamma_u),
    (x.gamma_eve, x.s, x.s_eve, x.s_a, x.zeta, x.zeta_a, x.v1, x.v2))

private lemma scheduleP6Tuple_injective {K M Nx Ny : ℕ} :
    Function.Injective (@scheduleP6Tuple K M Nx Ny) := by
  rintro ⟨⟨⟨⟩, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    ⟨⟨⟨⟩, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩ h
  simp only [scheduleP6Tuple, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  rfl

private lemma scheduleP6Tuple_zero {K M Nx Ny : ℕ} :
    scheduleP6Tuple (0 : ScheduleP6 K M Nx Ny) = 0 := rfl
private lemma scheduleP6Tuple_add {K M Nx Ny : ℕ} (x y : ScheduleP6 K M Nx Ny) :
    scheduleP6Tuple (x + y) = scheduleP6Tuple x + scheduleP6Tuple y := rfl
private lemma scheduleP6Tuple_neg {K M Nx Ny : ℕ} (x : ScheduleP6 K M Nx Ny) :
    scheduleP6Tuple (-x) = -scheduleP6Tuple x := rfl
private lemma scheduleP6Tuple_sub {K M Nx Ny : ℕ} (x y : ScheduleP6 K M Nx Ny) :
    scheduleP6Tuple (x - y) = scheduleP6Tuple x - scheduleP6Tuple y := rfl
private lemma scheduleP6Tuple_smul {K M Nx Ny : ℕ} (c : ℝ) (x : ScheduleP6 K M Nx Ny) :
    scheduleP6Tuple (c • x) = c • scheduleP6Tuple x := rfl

/-- Additive commutative group structure on `ScheduleP6 K M Nx Ny`. -/
noncomputable instance instAddCommGroupScheduleP6 {K M Nx Ny : ℕ} :
    AddCommGroup (ScheduleP6 K M Nx Ny) where
  add_assoc a b c := by
    exact scheduleP6Tuple_injective <| by simp only [scheduleP6Tuple_add, add_assoc]
  zero_add a := by
    exact scheduleP6Tuple_injective <| by
      simp only [scheduleP6Tuple_add, scheduleP6Tuple_zero, zero_add]
  add_zero a := by
    exact scheduleP6Tuple_injective <| by
      simp only [scheduleP6Tuple_add, scheduleP6Tuple_zero, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by
    exact scheduleP6Tuple_injective <| by
      simp only [scheduleP6Tuple_sub, scheduleP6Tuple_add, scheduleP6Tuple_neg, sub_eq_add_neg]
  neg_add_cancel a := by
    exact scheduleP6Tuple_injective <| by
      simp only [scheduleP6Tuple_add, scheduleP6Tuple_neg, scheduleP6Tuple_zero, neg_add_cancel]
  add_comm a b := by
    exact scheduleP6Tuple_injective <| by simp only [scheduleP6Tuple_add, add_comm]

/-- Real vector space structure on `ScheduleP6 K M Nx Ny`. -/
noncomputable instance instModuleRealScheduleP6 {K M Nx Ny : ℕ} :
    Module ℝ (ScheduleP6 K M Nx Ny) where
  one_smul a := by
    exact scheduleP6Tuple_injective <| by simp only [scheduleP6Tuple_smul, one_smul]
  mul_smul r s a := by
    exact scheduleP6Tuple_injective <| by simp only [scheduleP6Tuple_smul, mul_smul]
  smul_zero r := by
    exact scheduleP6Tuple_injective <| by
      simp only [scheduleP6Tuple_smul, scheduleP6Tuple_zero, smul_zero]
  smul_add r a b := by
    exact scheduleP6Tuple_injective <| by
      simp only [scheduleP6Tuple_smul, scheduleP6Tuple_add, smul_add]
  add_smul r s a := by
    exact scheduleP6Tuple_injective <| by
      simp only [scheduleP6Tuple_smul, scheduleP6Tuple_add, add_smul]
  zero_smul a := by
    exact scheduleP6Tuple_injective <| by
      simp only [scheduleP6Tuple_smul, scheduleP6Tuple_zero, zero_smul]

private lemma combo_eq {K M Nx Ny : ℕ} (a b : ℝ) (x y : ScheduleP6 K M Nx Ny) :
    a • x + b • y =
      { f_l := fun k ↦ a * x.f_l k + b * y.f_l k, t := fun k ↦ a * x.t k + b * y.t k
        t_a := a * x.t_a + b * y.t_a, g := fun k ↦ a * x.g k + b * y.g k
        p := fun k ↦ a * x.p k + b * y.p k, q := a • x.q + b • y.q
        alpha := fun k ↦ a * x.alpha k + b * y.alpha k, alpha_a := a * x.alpha_a + b * y.alpha_a
        W := a • x.W + b • y.W, W_a := a • x.W_a + b • y.W_a, Z := a • x.Z + b • y.Z
        lam := fun k ↦ a * x.lam k + b * y.lam k, lam_a := a * x.lam_a + b * y.lam_a
        lam_u := fun k ↦ a * x.lam_u k + b * y.lam_u k
        lam_eve := fun m k ↦ a * x.lam_eve m k + b * y.lam_eve m k
        beta := fun k ↦ a * x.beta k + b * y.beta k, beta_a := a * x.beta_a + b * y.beta_a
        beta_u := fun k ↦ a * x.beta_u k + b * y.beta_u k
        beta_eve := fun m k ↦ a * x.beta_eve m k + b * y.beta_eve m k
        r := fun k ↦ a * x.r k + b * y.r k, r_a := a * x.r_a + b * y.r_a
        gamma := fun k ↦ a * x.gamma k + b * y.gamma k, gamma_a := a * x.gamma_a + b * y.gamma_a
        gamma_u := fun k ↦ a * x.gamma_u k + b * y.gamma_u k
        gamma_eve := fun m k ↦ a * x.gamma_eve m k + b * y.gamma_eve m k
        s := fun k ↦ a * x.s k + b * y.s k, s_eve := fun m ↦ a * x.s_eve m + b * y.s_eve m
        s_a := a * x.s_a + b * y.s_a
        zeta := fun k ↦ a * x.zeta k + b * y.zeta k, zeta_a := a * x.zeta_a + b * y.zeta_a
        v1 := a * x.v1 + b * y.v1, v2 := a * x.v2 + b * y.v2 } := rfl

private lemma combo_le_combo {x₁ y₁ x₂ y₂ a b : ℝ} (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : a * x₁ + b * x₂ ≤ a * y₁ + b * y₂ :=
  add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

private lemma combo_le_of_le {x y M a b : ℝ} (hx : x ≤ M) (hy : y ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a * x + b * y ≤ M :=
  (combo_le_combo hx hy ha hb).trans_eq (by linear_combination M * hab)

private lemma add_combo_le {x y x₁ x₂ y₁ y₂ a b : ℝ}
    (hx : x ≤ a * x₁ + b * x₂) (hy : y ≤ a * y₁ + b * y₂) :
    x + y ≤ a * (x₁ + y₁) + b * (x₂ + y₂) := (add_le_add hx hy).trans_eq (by ring)

private lemma mul_combo_le {c x₁ x₂ x : ℝ} (hc : 0 ≤ c) {a b : ℝ}
    (hx : x ≤ a * x₁ + b * x₂) : c * x ≤ a * (c * x₁) + b * (c * x₂) :=
  (mul_le_mul_of_nonneg_left hx hc).trans_eq (by ring)

private lemma combo_mul_le {c x₁ x₂ x : ℝ} (hc : 0 ≤ c) {a b : ℝ}
    (hx : x ≤ a * x₁ + b * x₂) : x * c ≤ a * (x₁ * c) + b * (x₂ * c) :=
  (mul_le_mul_of_nonneg_right hx hc).trans_eq (by ring)

private lemma combo_div_le {c x₁ x₂ x : ℝ} (hc : 0 ≤ c) {a b : ℝ}
    (hx : x ≤ a * x₁ + b * x₂) : x / c ≤ a * (x₁ / c) + b * (x₂ / c) :=
  (div_le_div_of_nonneg_right hx hc).trans_eq (by ring)

private lemma one_add_div_combo (x y s a b : ℝ) (hab : a + b = 1) :
    1 + (a * x + b * y) / s = a * (1 + x / s) + b * (1 + y / s) := by linear_combination -hab

private lemma pos_combo_pos {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : 0 < a * u + b * v := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp_all
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hu) (mul_nonneg hb hv.le)

private lemma exp_combo_le (x y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.exp (a * x + b * y) ≤ a * Real.exp x + b * Real.exp y := by
  simpa [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

private lemma sum_exp_combo_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (∑ i ∈ s, Real.exp (a * f i + b * g i)) ≤
      a * (∑ i ∈ s, Real.exp (f i)) + b * (∑ i ∈ s, Real.exp (g i)) := by
  simpa only [Finset.sum_add_distrib, Finset.mul_sum] using
    Finset.sum_le_sum fun i (_ : i ∈ s) ↦ exp_combo_le (f i) (g i) ha hb hab

private lemma logb_two_combo_ge {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.logb 2 x + b * Real.logb 2 y ≤ Real.logb 2 (a * x + b * y) := by
  have hlog : a * Real.log x + b * Real.log y ≤ Real.log (a * x + b * y) := by
    simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  rw [← Real.log_div_log, ← Real.log_div_log, ← Real.log_div_log]
  have hdiv := div_le_div_of_nonneg_right hlog (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  linarith [mul_div_assoc a (Real.log x) (Real.log 2), mul_div_assoc b (Real.log y) (Real.log 2),
    add_div (a * Real.log x) (b * Real.log y) (Real.log 2)]

private lemma sq_combo_le (x y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
      a * b * (x - y) ^ 2 + (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) := by ring
  rw [hab, sub_self, zero_mul, add_zero] at hid
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

private lemma cube_combo_le {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 3 ≤ a * x ^ 3 + b * y ^ 3 := by
  have hid : a * x ^ 3 + (1 - a) * y ^ 3 - (a * x + (1 - a) * y) ^ 3 =
      a * (1 - a) * (x - y) ^ 2 * ((1 + a) * x + (2 - a) * y) := by ring
  have hb_eq : b = 1 - a := by linarith
  rw [← hb_eq] at hid
  have h2a : 0 ≤ 2 - a := by linarith
  linarith [mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y)))
    (by positivity : 0 ≤ (1 + a) * x + (2 - a) * y)]

private lemma inv_sq_combo_le {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    1 / (a * u + b * v) ^ 2 ≤ a * (1 / u ^ 2) + b * (1 / v ^ 2) := by
  have huv : 0 < a * u + b * v := pos_combo_pos hu hv ha hb hab
  have h1 : 1 / (a * u + b * v) ≤ a * (1 / u) + b * (1 / v) := by
    rw [div_le_iff₀ huv]
    have hid : (a * (1 / u) + b * (1 / v)) * (a * u + b * v) - (a + b) ^ 2 =
        a * b * (u - v) ^ 2 / (u * v) := by field_simp [hu.ne', hv.ne']; ring
    rw [hab, one_pow] at hid
    linarith [div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))) (mul_pos hu hv).le]
  calc 1 / (a * u + b * v) ^ 2 = (1 / (a * u + b * v)) ^ 2 := by rw [div_pow, one_pow]
    _ ≤ (a * (1 / u) + b * (1 / v)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ ≤ a * (1 / u) ^ 2 + b * (1 / v) ^ 2 := sq_combo_le (1 / u) (1 / v) ha hb hab
    _ = a * (1 / u ^ 2) + b * (1 / v ^ 2) := by simp only [div_pow, one_pow]

private lemma combo_sub_eq (q₁ q₂ u : PlaneCoord) {a b : ℝ} (hab : a + b = 1) :
    (a • q₁ + b • q₂) - u = a • (q₁ - u) + b • (q₂ - u) := by
  calc (a • q₁ + b • q₂) - u = (a • q₁ + b • q₂) - (a + b) • u := by rw [hab, one_smul]
    _ = a • (q₁ - u) + b • (q₂ - u) := by rw [add_smul, smul_sub, smul_sub]; abel

private lemma norm_combo_sub_le (q₁ q₂ u : PlaneCoord) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖(a • q₁ + b • q₂) - u‖ ≤ a * ‖q₁ - u‖ + b * ‖q₂ - u‖ := by
  rw [combo_sub_eq q₁ q₂ u hab]
  exact (norm_add_le _ _).trans <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private lemma dist_sq_combo_le (q₁ q₂ u : PlaneCoord) (H : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖(a • q₁ + b • q₂) - u‖ ^ 2 + H ^ 2 ≤
      a * (‖q₁ - u‖ ^ 2 + H ^ 2) + b * (‖q₂ - u‖ ^ 2 + H ^ 2) := by
  have hsq : ‖(a • q₁ + b • q₂) - u‖ ^ 2 ≤ a * ‖q₁ - u‖ ^ 2 + b * ‖q₂ - u‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_combo_sub_le q₁ q₂ u ha hb hab) 2).trans
      (sq_combo_le ‖q₁ - u‖ ‖q₂ - u‖ ha hb hab)
  exact (add_le_add_left hsq (H ^ 2)).trans_eq (by linear_combination -H ^ 2 * hab)

private lemma expLinearApprox_combo (x_bar x y : ℝ) {a b : ℝ} (hab : a + b = 1) :
    expLinearApprox x_bar (a * x + b * y) =
      a * expLinearApprox x_bar x + b * expLinearApprox x_bar y := by
  have hb : b = 1 - a := by linarith
  subst hb; simp only [expLinearApprox_apply]; ring

private lemma inner_combo_sub (w q_bar q₁ q₂ : PlaneCoord) {a b : ℝ} (hab : a + b = 1) :
    inner ℝ w ((a • q₁ + b • q₂) - q_bar) =
      a * inner ℝ w (q₁ - q_bar) + b * inner ℝ w (q₂ - q_bar) := by
  rw [combo_sub_eq q₁ q₂ q_bar hab, inner_add_right, real_inner_smul_right, real_inner_smul_right]

private lemma chi4_combo {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (m : Fin M) (q_bar q₁ q₂ : PlaneCoord) {a b : ℝ} (hab : a + b = 1) :
    chi4 net m q_bar (a • q₁ + b • q₂) =
      a * chi4 net m q_bar q₁ + b * chi4 net m q_bar q₂ := by
  rw [chi4_apply, chi4_apply, chi4_apply, inner_combo_sub _ _ _ _ hab]
  have hb : b = 1 - a := by linarith
  subst hb; ring

private lemma chi5_combo {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev q_bar : PlaneCoord) (v2_bar : ℝ) (q₁ q₂ : PlaneCoord) (v₁ v₂ : ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    chi5 net q_prev q_bar v2_bar (a • q₁ + b • q₂) (a * v₁ + b * v₂) =
      a * chi5 net q_prev q_bar v2_bar q₁ v₁ + b * chi5 net q_prev q_bar v2_bar q₂ v₂ := by
  rw [chi5_apply, chi5_apply, chi5_apply, inner_combo_sub _ _ _ _ hab]
  have hb : b = 1 - a := by linarith
  subst hb; ring

private lemma re_trace_combo {ι : Type*} [Fintype ι] (a b : ℝ) (A B : Matrix ι ι ℂ) :
    (Matrix.trace (a • A + b • B)).re = a * (Matrix.trace A).re + b * (Matrix.trace B).re := by
  simp [Matrix.trace, Complex.real_smul, Finset.mul_sum, ← Finset.sum_add_distrib]

private lemma re_quad_combo {ι : Type*} [Fintype ι] (a b : ℝ)
    (M₁ M₂ : Matrix ι ι ℂ) (v : ι → ℂ) :
    (star v ⬝ᵥ (a • M₁ + b • M₂) *ᵥ v).re =
      a * (star v ⬝ᵥ M₁ *ᵥ v).re + b * (star v ⬝ᵥ M₂ *ᵥ v).re := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul]
  simp [Complex.real_smul]

private lemma complexHomogQuadMatrix_combo {n : Type*} (a b : ℝ)
    (A₁ A₂ : Matrix n n ℂ) (b₁ b₂ : n → ℂ) (c₁ c₂ : ℝ) :
    Matrix.complexHomogQuadMatrix (a • A₁ + b • A₂) (a • b₁ + b • b₂) (a * c₁ + b * c₂) =
      a • Matrix.complexHomogQuadMatrix A₁ b₁ c₁ +
        b • Matrix.complexHomogQuadMatrix A₂ b₂ c₂ := by
  rw [Matrix.complexHomogQuadMatrix_add, Matrix.complexHomogQuadMatrix_smul,
    Matrix.complexHomogQuadMatrix_smul]

private lemma X_req_combo {K Nx Ny : ℕ} (Gamma : ℝ) (k : Fin K) (a b : ℝ)
    (W₁ W₂ : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z₁ Z₂ : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) :
    X_req Gamma k (a • W₁ + b • W₂) (a • Z₁ + b • Z₂) =
      a • X_req Gamma k W₁ Z₁ + b • X_req Gamma k W₂ Z₂ := by
  simp only [X_req_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
    ← Finset.smul_sum, smul_add, smul_sub, smul_comm Gamma⁻¹ a, smul_comm Gamma⁻¹ b]
  abel

private lemma X_seq_combo {K Nx Ny : ℕ} (Gamma : ℝ) (k : Fin K) (a b : ℝ)
    (W₁ W₂ : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z₁ Z₂ : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) :
    X_seq Gamma k (a • W₁ + b • W₂) (a • Z₁ + b • Z₂) =
      a • X_seq Gamma k W₁ Z₁ + b • X_seq Gamma k W₂ Z₂ := by
  simp only [X_seq_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
    ← Finset.smul_sum, smul_add, smul_sub, smul_comm Gamma⁻¹ a, smul_comm Gamma⁻¹ b]
  abel

private lemma lmiBlockGUOffload_combo {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (k : Fin K) (a b lam₁ lam₂ p₁ p₂ beta₁ beta₂ : ℝ) :
    lmiBlockGUOffload net q_prev k (a * lam₁ + b * lam₂) (a * p₁ + b * p₂)
        (a * beta₁ + b * beta₂) =
      a • lmiBlockGUOffload net q_prev k lam₁ p₁ beta₁ +
        b • lmiBlockGUOffload net q_prev k lam₂ p₂ beta₂ := by
  simp only [lmiBlockGUOffload_apply, ← complexHomogQuadMatrix_combo]; congr 1
  · ext i j; simp [Complex.real_smul]; ring
  · ext i; simp [Complex.real_smul]; ring
  · ring

private lemma lmiBlockGUDown_combo {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (k : Fin K) (a b : ℝ)
    (W₁ W₂ : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z₁ Z₂ : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) (lam₁ lam₂ beta₁ beta₂ : ℝ) :
    lmiBlockGUDown net q_prev k (a • W₁ + b • W₂) (a • Z₁ + b • Z₂)
        (a * lam₁ + b * lam₂) (a * beta₁ + b * beta₂) =
      a • lmiBlockGUDown net q_prev k W₁ Z₁ lam₁ beta₁ +
        b • lmiBlockGUDown net q_prev k W₂ Z₂ lam₂ beta₂ := by
  simp only [lmiBlockGUDown_apply, X_req_combo, ← complexHomogQuadMatrix_combo]; congr 1
  · rw [add_smul, smul_sub, smul_sub, mul_smul, mul_smul]; abel
  · ext i; simp [Matrix.add_mulVec, Matrix.smul_mulVec, Complex.real_smul]; ring
  · rw [re_quad_combo]; ring

private lemma lmiBlockEveSecrecy_combo {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (m : Fin M) (k : Fin K) (a b : ℝ)
    (W₁ W₂ : Fin K → Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ)
    (Z₁ Z₂ : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) (lam₁ lam₂ beta₁ beta₂ : ℝ) :
    lmiBlockEveSecrecy net q_prev m k (a • W₁ + b • W₂) (a • Z₁ + b • Z₂)
        (a * lam₁ + b * lam₂) (a * beta₁ + b * beta₂) =
      a • lmiBlockEveSecrecy net q_prev m k W₁ Z₁ lam₁ beta₁ +
        b • lmiBlockEveSecrecy net q_prev m k W₂ Z₂ lam₂ beta₂ := by
  simp only [lmiBlockEveSecrecy_apply, X_seq_combo, ← complexHomogQuadMatrix_combo]; congr 1
  · rw [add_smul, smul_add, smul_add, mul_smul, mul_smul]; abel
  · ext i; simp [Matrix.add_mulVec, Matrix.smul_mulVec, Complex.real_smul]; ring
  · rw [re_quad_combo]; ring

private lemma lmiBlockUAVOffload_combo {K M N Nx Ny : ℕ} (net : Network K M N Nx Ny)
    (q_prev : PlaneCoord) (a b : ℝ)
    (W₁ W₂ : Matrix (AntennaIdx Nx Ny) (AntennaIdx Nx Ny) ℂ) (lam₁ lam₂ beta₁ beta₂ : ℝ) :
    lmiBlockUAVOffload net q_prev (a • W₁ + b • W₂) (a * lam₁ + b * lam₂)
        (a * beta₁ + b * beta₂) =
      a • lmiBlockUAVOffload net q_prev W₁ lam₁ beta₁ +
        b • lmiBlockUAVOffload net q_prev W₂ lam₂ beta₂ := by
  simp only [lmiBlockUAVOffload_apply, ← complexHomogQuadMatrix_combo]; congr 1
  · rw [add_smul, smul_add, smul_add, mul_smul, mul_smul]; abel
  · ext i; simp [Matrix.add_mulVec, Matrix.smul_mulVec, Complex.real_smul]; ring
  · rw [re_quad_combo]; ring

/-- Convexity of the feasible set of the SCA subproblem $\mathbf{P}_7$ around any expansion point
`Lbar` under standing physical network parameters. -/
theorem convex_isFeasibleP7 {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) {slotIdx : ℕ} {q_prev : PlaneCoord}
    {Lbar : ScheduleP6 K M Nx Ny} :
    Convex ℝ {L : ScheduleP6 K M Nx Ny | IsFeasibleP7 net slotIdx q_prev Lbar L} := by
  rw [convex_iff_add_mem]
  intro L₁ (h₁ : IsFeasibleP7 net slotIdx q_prev Lbar L₁) L₂
    (h₂ : IsFeasibleP7 net slotIdx q_prev Lbar L₂) a b ha hb hab
  change IsFeasibleP7 net slotIdx q_prev Lbar (a • L₁ + b • L₂); rw [combo_eq]
  have hv2_pos : 0 < a * L₁.v2 + b * L₂.v2 := pos_combo_pos h₁.v2_pos h₂.v2_pos ha hb hab
  refine
    { slot_bounds := h₁.slot_bounds
      lam_nonneg := ⟨fun k ↦ add_nonneg (mul_nonneg ha (h₁.lam_nonneg.1 k))
          (mul_nonneg hb (h₂.lam_nonneg.1 k)),
        add_nonneg (mul_nonneg ha h₁.lam_nonneg.2.1) (mul_nonneg hb h₂.lam_nonneg.2.1),
        fun k ↦ add_nonneg (mul_nonneg ha (h₁.lam_nonneg.2.2.1 k))
          (mul_nonneg hb (h₂.lam_nonneg.2.2.1 k)),
        fun m k ↦ add_nonneg (mul_nonneg ha (h₁.lam_nonneg.2.2.2 m k))
          (mul_nonneg hb (h₂.lam_nonneg.2.2.2 m k))⟩
      psd_matrices := ⟨(h₁.psd_matrices.1.smul ha).add (h₂.psd_matrices.1.smul hb),
        fun k ↦ ((h₁.psd_matrices.2.1 k).smul ha).add ((h₂.psd_matrices.2.1 k).smul hb),
        (h₁.psd_matrices.2.2.smul ha).add (h₂.psd_matrices.2.2.smul hb)⟩
      f_l_bounds := fun k ↦ ⟨add_nonneg (mul_nonneg ha (h₁.f_l_bounds k).1)
          (mul_nonneg hb (h₂.f_l_bounds k).1),
        combo_le_of_le (h₁.f_l_bounds k).2 (h₂.f_l_bounds k).2 ha hb hab⟩
      p_bounds := fun k ↦ ⟨add_nonneg (mul_nonneg ha (h₁.p_bounds k).1)
          (mul_nonneg hb (h₂.p_bounds k).1),
        combo_le_of_le (h₁.p_bounds k).2 (h₂.p_bounds k).2 ha hb hab⟩
      step_dist_le := (norm_combo_sub_le L₁.q L₂.q q_prev ha hb hab).trans
        (combo_le_of_le h₁.step_dist_le h₂.step_dist_le ha hb hab)
      rem_dist_le := (norm_combo_sub_le L₁.q L₂.q net.q_F ha hb hab).trans
        (combo_le_of_le h₁.rem_dist_le h₂.rem_dist_le ha hb hab)
      trace_bounds := ⟨by
          rw [re_trace_combo]; exact combo_le_of_le h₁.trace_bounds.1 h₂.trace_bounds.1 ha hb hab,
        by
          simp only [Pi.add_apply, Pi.smul_apply, re_trace_combo, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          linarith [combo_le_of_le h₁.trace_bounds.2 h₂.trace_bounds.2 ha hb hab]⟩
      exp_time_sum_le := (add_combo_le (sum_exp_combo_le Finset.univ L₁.t L₂.t ha hb hab)
        (exp_combo_le L₁.t_a L₂.t_a ha hb hab)).trans
        (combo_le_of_le h₁.exp_time_sum_le h₂.exp_time_sum_le ha hb hab)
      exp_task_split_le := fun k ↦ by
        dsimp only
        have hrew (gk ta : ℝ) : (Real.exp gk / net.D_cyc k) * Real.exp ta * net.hatDeltaT =
            Real.exp (gk + ta) * (net.hatDeltaT / net.D_cyc k) := by rw [Real.exp_add]; ring
        have h1k := h₁.exp_task_split_le k; have h2k := h₂.exp_task_split_le k
        rw [hrew] at h1k h2k ⊢
        rw [show (a * L₁.g k + b * L₂.g k) + (a * L₁.t_a + b * L₂.t_a) =
            a * (L₁.g k + L₁.t_a) + b * (L₂.g k + L₂.t_a) by ring]
        exact (add_combo_le (le_of_eq (by ring))
          (combo_mul_le (div_nonneg hnet.hatDeltaT_pos.le (hnet.D_cyc_pos k).le)
            (exp_combo_le (L₁.g k + L₁.t_a) (L₂.g k + L₂.t_a) ha hb hab))).trans
          (combo_le_of_le h1k h2k ha hb hab)
      exp_f_u_sum_le := (sum_exp_combo_le Finset.univ L₁.g L₂.g ha hb hab).trans
        (combo_le_of_le h₁.exp_f_u_sum_le h₂.exp_f_u_sum_le ha hb hab)
      alpha_dom_pos := ⟨fun k ↦ by
          rw [one_add_div_combo _ _ _ a b hab]
          exact pos_combo_pos (h₁.alpha_dom_pos.1 k) (h₂.alpha_dom_pos.1 k) ha hb hab, by
          rw [one_add_div_combo _ _ _ a b hab]
          exact pos_combo_pos h₁.alpha_dom_pos.2 h₂.alpha_dom_pos.2 ha hb hab⟩
      lmi_gu_offload := fun k ↦ by
        dsimp only; rw [lmiBlockGUOffload_combo]
        exact ((h₁.lmi_gu_offload k).smul ha).add ((h₂.lmi_gu_offload k).smul hb)
      lmi_gu_down := fun k ↦ by
        dsimp only; rw [lmiBlockGUDown_combo]
        exact ((h₁.lmi_gu_down k).smul ha).add ((h₂.lmi_gu_down k).smul hb)
      lmi_uav_offload := by
        dsimp only; rw [lmiBlockUAVOffload_combo]
        exact (h₁.lmi_uav_offload.smul ha).add (h₂.lmi_uav_offload.smul hb)
      exp_beta_ge := ⟨fun k ↦ by
          dsimp only; rw [show (a * L₁.gamma k + b * L₂.gamma k) + (a * L₁.s k + b * L₂.s k) =
            a * (L₁.gamma k + L₁.s k) + b * (L₂.gamma k + L₂.s k) by ring]
          exact (exp_combo_le _ _ ha hb hab).trans
            (combo_le_combo (h₁.exp_beta_ge.1 k) (h₂.exp_beta_ge.1 k) ha hb), by
          dsimp only; rw [show (a * L₁.gamma_a + b * L₂.gamma_a) + (a * L₁.s_a + b * L₂.s_a) =
            a * (L₁.gamma_a + L₁.s_a) + b * (L₂.gamma_a + L₂.s_a) by ring]
          exact (exp_combo_le _ _ ha hb hab).trans
            (combo_le_combo h₁.exp_beta_ge.2 h₂.exp_beta_ge.2 ha hb)⟩
      exp_beta_u_ge := fun k ↦ by
        dsimp only; rw [show (a * L₁.gamma_u k + b * L₂.gamma_u k) + (a * L₁.s k + b * L₂.s k) =
          a * (L₁.gamma_u k + L₁.s k) + b * (L₂.gamma_u k + L₂.s k) by ring]
        exact (add_combo_le (exp_combo_le _ _ ha hb hab)
          (mul_combo_le (hnet.sigma_gu_sq_pos k).le
            (dist_sq_combo_le L₁.q L₂.q (net.u_gu k) net.H ha hb hab))).trans
          (combo_le_combo (h₁.exp_beta_u_ge k) (h₂.exp_beta_u_ge k) ha hb)
      r_bounds := ⟨fun k ↦ by
          dsimp only; rw [one_add_div_combo _ _ _ a b hab]
          exact ((exp_combo_le _ _ ha hb hab).trans
            (combo_le_combo (h₁.r_bounds.1 k) (h₂.r_bounds.1 k) ha hb)).trans
            (logb_two_combo_ge (h₁.alpha_dom_pos.1 k) (h₂.alpha_dom_pos.1 k) ha hb hab), by
          dsimp only; rw [one_add_div_combo _ _ _ a b hab]
          exact ((exp_combo_le _ _ ha hb hab).trans
            (combo_le_combo h₁.r_bounds.2 h₂.r_bounds.2 ha hb)).trans
            (logb_two_combo_ge h₁.alpha_dom_pos.2 h₂.alpha_dom_pos.2 ha hb hab)⟩
      v1_ge := by
        dsimp only
        exact (combo_div_le hnet.deltaT_pos.le
          (norm_combo_sub_le L₁.q L₂.q q_prev ha hb hab)).trans
          (combo_le_combo h₁.v1_ge h₂.v1_ge ha hb)
      lmi_eve_secrecy := fun m k ↦ by
        dsimp only; rw [lmiBlockEveSecrecy_combo]
        exact ((h₁.lmi_eve_secrecy m k).smul ha).add ((h₂.lmi_eve_secrecy m k).smul hb)
      lin_gamma_bounds := ⟨fun k ↦ by
          dsimp only; rw [expLinearApprox_combo _ _ _ hab]
          linarith [combo_le_combo (h₁.lin_gamma_bounds.1 k) (h₂.lin_gamma_bounds.1 k) ha hb],
        by
          dsimp only; rw [expLinearApprox_combo _ _ _ hab]
          linarith [combo_le_combo h₁.lin_gamma_bounds.2.1 h₂.lin_gamma_bounds.2.1 ha hb],
        fun k ↦ by
          dsimp only; rw [expLinearApprox_combo _ _ _ hab]
          exact combo_le_combo (h₁.lin_gamma_bounds.2.2.1 k) (h₂.lin_gamma_bounds.2.2.1 k) ha hb,
        fun m k ↦ by
          dsimp only; rw [expLinearApprox_combo _ _ _ hab]
          exact combo_le_combo (h₁.lin_gamma_bounds.2.2.2 m k) (h₂.lin_gamma_bounds.2.2.2 m k)
            ha hb⟩
      lin_s_bounds := ⟨fun k ↦ by
          dsimp only; rw [expLinearApprox_combo _ _ _ hab]
          exact (dist_sq_combo_le L₁.q L₂.q (net.u_gu k) net.H ha hb hab).trans
            (combo_le_combo (h₁.lin_s_bounds.1 k) (h₂.lin_s_bounds.1 k) ha hb),
        fun m ↦ by
          dsimp only; rw [chi1_apply, expLinearApprox_combo _ _ _ hab, ← chi1_apply, ← chi1_apply]
          exact (dist_sq_combo_le L₁.q L₂.q (net.u_eve m) net.H ha hb hab).trans
            (combo_le_combo (h₁.lin_s_bounds.2.1 m) (h₂.lin_s_bounds.2.1 m) ha hb),
        by
          dsimp only; rw [expLinearApprox_combo _ _ _ hab]
          exact (dist_sq_combo_le L₁.q L₂.q net.u_a net.H ha hb hab).trans
            (combo_le_combo h₁.lin_s_bounds.2.2 h₂.lin_s_bounds.2.2 ha hb)⟩
      lin_rate_gu_ge := fun k ↦ by
        dsimp only
        have hlhs : net.slotTaskBits k -
            ((a * L₁.f_l k + b * L₂.f_l k) / net.D_cyc k) * net.hatDeltaT =
            a * (net.slotTaskBits k - (L₁.f_l k / net.D_cyc k) * net.hatDeltaT) +
              b * (net.slotTaskBits k - (L₂.f_l k / net.D_cyc k) * net.hatDeltaT) := by
          linear_combination -net.slotTaskBits k * hab
        have hrhs : chi2 (Lbar.t k) (Lbar.r k) (a * L₁.t k + b * L₂.t k)
              (a * L₁.r k + b * L₂.r k) * net.hatDeltaT * net.B =
            a * (chi2 (Lbar.t k) (Lbar.r k) (L₁.t k) (L₁.r k) * net.hatDeltaT * net.B) +
              b * (chi2 (Lbar.t k) (Lbar.r k) (L₂.t k) (L₂.r k) * net.hatDeltaT * net.B) := by
          simp only [chi2_apply]
          rw [show (a * L₁.t k + b * L₂.t k) + (a * L₁.r k + b * L₂.r k) =
            a * (L₁.t k + L₁.r k) + b * (L₂.t k + L₂.r k) by ring, expLinearApprox_combo _ _ _ hab]
          ring
        rw [hlhs, hrhs]; exact combo_le_combo (h₁.lin_rate_gu_ge k) (h₂.lin_rate_gu_ge k) ha hb
      lin_rate_uav_ge := by
        dsimp only
        have hlhs : (∑ k : Fin K, (net.slotTaskBits k / net.hatDeltaT -
              (a * L₁.f_l k + b * L₂.f_l k) / net.D_cyc k)) =
            a * (∑ k : Fin K, (net.slotTaskBits k / net.hatDeltaT - L₁.f_l k / net.D_cyc k)) +
              b * (∑ k : Fin K, (net.slotTaskBits k / net.hatDeltaT - L₂.f_l k / net.D_cyc k)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by
            linear_combination -(net.slotTaskBits k / net.hatDeltaT) * hab
        have hrhs : chi3 net Lbar.t_a Lbar.r_a Lbar.g (a * L₁.t_a + b * L₂.t_a)
            (a * L₁.r_a + b * L₂.r_a) (fun k ↦ a * L₁.g k + b * L₂.g k) =
            a * chi3 net Lbar.t_a Lbar.r_a Lbar.g L₁.t_a L₁.r_a L₁.g +
              b * chi3 net Lbar.t_a Lbar.r_a Lbar.g L₂.t_a L₂.r_a L₂.g := by
          simp only [chi3_apply]
          rw [show (a * L₁.t_a + b * L₂.t_a) + (a * L₁.r_a + b * L₂.r_a) =
            a * (L₁.t_a + L₁.r_a) + b * (L₂.t_a + L₂.r_a) by ring, expLinearApprox_combo _ _ _ hab]
          have hsum : (∑ k : Fin K, expLinearApprox (Lbar.g k + Lbar.t_a)
                ((a * L₁.g k + b * L₂.g k) + (a * L₁.t_a + b * L₂.t_a)) / net.D_cyc k) =
              a * (∑ k : Fin K, expLinearApprox (Lbar.g k + Lbar.t_a)
                (L₁.g k + L₁.t_a) / net.D_cyc k) +
              b * (∑ k : Fin K, expLinearApprox (Lbar.g k + Lbar.t_a)
                (L₂.g k + L₂.t_a) / net.D_cyc k) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [show (a * L₁.g k + b * L₂.g k) + (a * L₁.t_a + b * L₂.t_a) =
              a * (L₁.g k + L₁.t_a) + b * (L₂.g k + L₂.t_a) by ring,
              expLinearApprox_combo _ _ _ hab]
            ring
          rw [hsum]; ring
        rw [hlhs, hrhs]; exact combo_le_combo h₁.lin_rate_uav_ge h₂.lin_rate_uav_ge ha hb
      lin_beta_eve_le := fun m k ↦ by
        dsimp only; rw [chi4_combo _ _ _ _ _ hab,
          show (a * L₁.gamma_eve m k + b * L₂.gamma_eve m k) + (a * L₁.s_eve m + b * L₂.s_eve m) =
            a * (L₁.gamma_eve m k + L₁.s_eve m) + b * (L₂.gamma_eve m k + L₂.s_eve m) by ring]
        exact ((add_combo_le (le_rfl) (exp_combo_le _ _ ha hb hab)).trans
          (combo_le_combo (h₁.lin_beta_eve_le m k) (h₂.lin_beta_eve_le m k) ha hb)).trans_eq
          (by ring)
      lin_zeta_bounds := ⟨fun k ↦ by
          dsimp only; rw [expLinearApprox_combo _ _ _ hab]
          exact combo_le_combo (h₁.lin_zeta_bounds.1 k) (h₂.lin_zeta_bounds.1 k) ha hb, by
          dsimp only; rw [re_trace_combo, expLinearApprox_combo _ _ _ hab]
          exact combo_le_combo h₁.lin_zeta_bounds.2 h₂.lin_zeta_bounds.2 ha hb⟩
      v2_ne_zero := hv2_pos.ne'
      lin_v2_inv_sq_le := by
        dsimp only; rw [chi5_combo _ _ _ _ _ _ _ _ hab]
        exact (inv_sq_combo_le h₁.v2_pos h₂.v2_pos ha hb hab).trans
          (combo_le_combo h₁.lin_v2_inv_sq_le h₂.lin_v2_inv_sq_le ha hb)
      v2_pos := hv2_pos }

private lemma distrib_tau3 (eta a b A₁ B₁ C₁ D₁ E₁ A₂ B₂ C₂ D₂ E₂ : ℝ) :
    a * (eta * (A₁ + B₁ + C₁ + D₁) + E₁) + b * (eta * (A₂ + B₂ + C₂ + D₂) + E₂) =
      eta * ((a * A₁ + b * A₂) + (a * B₁ + b * B₂) + (a * C₁ + b * C₂) + (a * D₁ + b * D₂)) +
        (a * E₁ + b * E₂) := by ring

/-- Convexity of the objective function `tau3 net` on the feasible set of Problem $\mathbf{P}_7$
under standing physical network parameters. -/
theorem convexOn_tau3_isFeasibleP7 {K M N Nx Ny : ℕ} {net : Network K M N Nx Ny}
    (hnet : net.IsPhysical) {slotIdx : ℕ} {q_prev : PlaneCoord}
    {Lbar : ScheduleP6 K M Nx Ny} :
    ConvexOn ℝ {L : ScheduleP6 K M Nx Ny | IsFeasibleP7 net slotIdx q_prev Lbar L} (tau3 net) := by
  refine ⟨convex_isFeasibleP7 hnet, fun L₁ (h₁ : IsFeasibleP7 net slotIdx q_prev Lbar L₁) L₂
      (h₂ : IsFeasibleP7 net slotIdx q_prev Lbar L₂) a b ha hb hab ↦ ?_⟩
  rw [combo_eq, smul_eq_mul, smul_eq_mul, tau3_apply, tau3_apply, tau3_apply, distrib_tau3]
  dsimp only
  have hhat : 0 ≤ net.hatDeltaT := hnet.hatDeltaT_pos.le
  refine add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) hnet.eta_pos.le) ?_
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [show 3 * (a * L₁.g k + b * L₂.g k) + (a * L₁.t_a + b * L₂.t_a) =
      a * (3 * L₁.g k + L₁.t_a) + b * (3 * L₂.g k + L₂.t_a) by ring]
    exact combo_mul_le hhat (mul_combo_le hnet.v_u_nonneg (exp_combo_le _ _ ha hb hab))
  · rw [show (a * L₁.t_a + b * L₂.t_a) + (a * L₁.zeta_a + b * L₂.zeta_a) =
      a * (L₁.t_a + L₁.zeta_a) + b * (L₂.t_a + L₂.zeta_a) by ring]
    exact combo_mul_le hhat (exp_combo_le _ _ ha hb hab)
  · simp only [Pi.add_apply, Pi.smul_apply, re_trace_combo, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    exact le_of_eq (by ring)
  · refine combo_mul_le hnet.deltaT_pos.le (add_combo_le (add_combo_le ?_ ?_) (le_of_eq (by ring)))
    · refine mul_combo_le hnet.P_0_pos.le ?_
      exact (add_le_add_right (combo_div_le (sq_nonneg net.U_tip)
        (mul_combo_le (by norm_num : (0 : ℝ) ≤ 3) (sq_combo_le L₁.v1 L₂.v1 ha hb hab))) 1).trans_eq
        (by linear_combination -hab)
    · have hcoef2 : 0 ≤ (1 / 2 : ℝ) * net.d_0 * net.rho_0 * net.s_rot * net.A_disc := by
        have := hnet.d_0_nonneg; have := hnet.rho_0_nonneg
        have := hnet.s_rot_nonneg; have := hnet.A_disc_nonneg; positivity
      exact mul_combo_le hcoef2 (cube_combo_le
        ((div_nonneg (norm_nonneg _) hnet.deltaT_pos.le).trans h₁.v1_ge)
        ((div_nonneg (norm_nonneg _) hnet.deltaT_pos.le).trans h₂.v1_ge) ha hb hab)
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ add_combo_le ?_ ?_
    · exact combo_mul_le hhat (mul_combo_le hnet.v_l_nonneg
        (cube_combo_le (h₁.f_l_bounds k).1 (h₂.f_l_bounds k).1 ha hb hab))
    · rw [show (a * L₁.t k + b * L₂.t k) + (a * L₁.zeta k + b * L₂.zeta k) =
        a * (L₁.t k + L₁.zeta k) + b * (L₂.t k + L₂.zeta k) by ring]
      exact combo_mul_le hhat (exp_combo_le _ _ ha hb hab)

end Papers.arxiv_2302_09547
