module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang, Cosmin G. Petra, "Local
   convergence of a sequential quadratic programming method for a class of nonsmooth nonconvex
   objectives", arXiv:2310.19286, https://arxiv.org/abs/2310.19286. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19286.PotentialTrajectory

/-!
# Local Convergence Analysis for Nonlinear Constraints (`arXiv:2310.19286`)

Formalizes Section 5.2 (`Algorithm_local.tex:667-847`):
- Eventual quadratic merit decrease and unit-step acceptance under `AsspBkC`
  (`step_size_exists_eta`, `step_size`);
- Potential descent along `potentialTraj S σ` for `C¹` Lipschitz-gradient constraints
  (`lag_decrease`, `lag_decrease_of_ge`);
- Accumulation-set properties (`aux_bound_nonlinear`) and relative limiting-subgradient bound
  under `AsspKL` (`lag_subgradient_nonlinear`);
- Full iterate convergence to nonsmooth KKT points (`local_KL`,
  `local_KL_of_hysteresisPenaltyUpdate`) and R-linear convergence under Łojasiewicz exponent
  `α ∈ (0, 1 / 2]` (`local_rate_2`, `local_rate_2_of_hysteresisPenaltyUpdate`).
-/

namespace Papers.arxiv_2310_19286

@[expose] public section

open Filter Set Optimization VariationalAnalysis
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

section NonlinearLineSearch

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Quadratic merit decrease (`eqn:sqp-step-size-pf-3`) and existence of an Armijo parameter
`η ∈ (0, 1)` accepting unit steps `α = 1` for all `k ≥ hBkC.k_stabilize` (`lem:step-size`,
`Algorithm_local.tex:684-714`). -/
theorem step_size_exists_eta {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) {thetaBar : ℝ}
    (hBkC : AsspBkC P D S hc hb thetaBar) (hρb : hobj.rho ≤ hb.b) :
    (∀ k ≥ hBkC.k_stabilize,
      (1 / 2 : ℝ) * (1 - hBkC.c_b) * ⟪S.d k, S.B k (S.d k)⟫_ℝ ≤
        meritFun P (S.x k) thetaBar - meritFun P (S.x k + S.d k) thetaBar) ∧
    (∀ η : ℝ, η ≤ 1 - hBkC.c_b →
      ∀ k ≥ hBkC.k_stabilize, LineSearchCondAt P S.B S.theta S.x S.d η k 1) ∧
    ∃ η ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k ≥ hBkC.k_stabilize, LineSearchCondAt P S.B S.theta S.x S.d η k 1 := by
  let c_h : ℝ := ((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H
  have hmerit : ∀ k ≥ hBkC.k_stabilize,
      (1 / 2 : ℝ) * (1 - hBkC.c_b) * ⟪S.d k, S.B k (S.d k)⟫_ℝ ≤
        meritFun P (S.x k) thetaBar - meritFun P (S.x k + S.d k) thetaBar := fun k hk ↦ by
    have hθk := hBkC.theta_eq k hk
    have hθ_pos : 0 < thetaBar := hθk ▸ S.theta_pos k
    have hls := line_search_merit hobj hc rfl (hb.B_symm k) hθ_pos (S.g_mem k)
      (hθk ▸ S.kkt k) ⟨zero_le_one, le_rfl⟩ (hb.x_mem k)
      (by simpa only [one_smul] using hb.x_add_d_mem k)
    rw [one_smul, neg_one_mul, one_pow, mul_one] at hls
    have hcoerc := hb.B_coercive k (S.d k)
    have hsum_coef : hobj.rho + thetaBar * c_h ≤ (1 + hBkC.c_b) * hb.b := by
      have hcb : thetaBar * c_h ≤ hBkC.c_b * hb.b := hBkC.c_b_bound
      linarith
    have hquad_le : ((hobj.rho + thetaBar * c_h) / 2) * ‖S.d k‖ ^ 2 ≤
        ((1 + hBkC.c_b) / 2) * ⟪S.d k, S.B k (S.d k)⟫_ℝ := by
      have h1 : (hobj.rho + thetaBar * c_h) * ‖S.d k‖ ^ 2 ≤
          (1 + hBkC.c_b) * (hb.b * ‖S.d k‖ ^ 2) :=
        (mul_le_mul_of_nonneg_right hsum_coef (sq_nonneg _)).trans_eq (by ring)
      have h2 : (1 + hBkC.c_b) * (hb.b * ‖S.d k‖ ^ 2) ≤
          (1 + hBkC.c_b) * ⟪S.d k, S.B k (S.d k)⟫_ℝ :=
        mul_le_mul_of_nonneg_left hcoerc (by linarith [hBkC.c_b_mem.1])
      linarith
    linarith
  have hcond : ∀ η : ℝ, η ≤ 1 - hBkC.c_b →
      ∀ k ≥ hBkC.k_stabilize, LineSearchCondAt P S.B S.theta S.x S.d η k 1 :=
    fun η hη k hk ↦ by
      rw [lineSearchCondAt_def, hBkC.theta_eq k hk, one_smul]
      have hBnn : 0 ≤ ⟪S.d k, S.B k (S.d k)⟫_ℝ :=
        (mul_nonneg hb.b_pos.le (sq_nonneg _)).trans (hb.B_coercive k (S.d k))
      have hle : η * 1 * (1 / 2) * ⟪S.d k, S.B k (S.d k)⟫_ℝ ≤
          (1 / 2 : ℝ) * (1 - hBkC.c_b) * ⟪S.d k, S.B k (S.d k)⟫_ℝ := by nlinarith
      exact hle.trans (hmerit k hk)
  refine ⟨hmerit, hcond, (1 - hBkC.c_b) / 2,
    ⟨by linarith [hBkC.c_b_mem.2], by linarith [hBkC.c_b_mem.1]⟩,
    hcond _ (by linarith [hBkC.c_b_mem.2])⟩

/-- Unit step size acceptance under nonlinear constraints (`lem:step-size`,
`Algorithm_local.tex:684-714`): when `hobj.rho ≤ hb.b` and `S.eta ≤ 1 - hBkC.c_b`, step size `1`
satisfies the Armijo condition and `S.alpha k = 1` for all `k ≥ hBkC.k_stabilize`. -/
theorem step_size {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) {thetaBar : ℝ}
    (hBkC : AsspBkC P D S hc hb thetaBar) (hρb : hobj.rho ≤ hb.b)
    (heta : S.eta ≤ 1 - hBkC.c_b) {k : ℕ} (hk : hBkC.k_stabilize ≤ k) :
    LineSearchCondAt P S.B S.theta S.x S.d S.eta k 1 ∧ S.alpha k = 1 := by
  have hls := (step_size_exists_eta hobj hc hb hBkC hρb).2.1 S.eta heta k hk
  exact ⟨hls, S.alpha_eq_one_of_lineSearch hls⟩

end NonlinearLineSearch

section NonlinearDescent

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Potential descent along `potentialTraj S σ` under nonlinear constraints (`lem:lag-decrease`,
`Algorithm_local.tex:716-755`). -/
theorem lag_decrease {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) {thetaBar : ℝ}
    (hBkC : AsspBkC P D S hc hb thetaBar)
    {σ l : ℝ} (h2b : σ + l ≤ 2 * hb.b) (hρσ : hobj.rho ≤ σ) (hl : hBkC.c_b * hb.b < l)
    {k : ℕ} (hθk1 : S.theta (k + 1) ≤ thetaBar)
    (hvk : S.v k = 0) (hwk : S.w k = 0) (htk : S.t k = 0) (hαk : S.alpha k = 1)
    (hvk1 : S.v (k + 1) = 0) (hwk1 : S.w (k + 1) = 0) (htk1 : S.t (k + 1) = 0)
    (hαk1 : S.alpha (k + 1) = 1) :
    let L := upperC2Potential P D σ l
    let Z := potentialTraj S σ
    let c_h := ((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H
    let c_d := l + σ - hobj.rho - thetaBar * c_h
    0 < c_d ∧
      ((1 / 2 : ℝ) * c_d * ‖S.d k‖ ^ 2 : EReal) ≤ L (Z k) - L (Z (k + 1)) ∧
      (1 / 2 : ℝ) * c_d * ‖S.d k‖ ^ 2 ≤ (L (Z k)).toReal - (L (Z (k + 1))).toReal := by
  let c_h : ℝ := ((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H
  let c_d : ℝ := l + σ - hobj.rho - thetaBar * c_h
  have hval_k := upperC2Potential_traj_toReal hobj S (l := l) hρσ (hb.x_mem k)
    (mem_linearApproxSet_of_slacks_zero_of_alpha_one S hvk hwk htk hαk) hαk
  have hval_k1 := upperC2Potential_traj_toReal hobj S (l := l) hρσ (hb.x_mem (k + 1))
    (mem_linearApproxSet_of_slacks_zero_of_alpha_one S hvk1 hwk1 htk1 hαk1) hαk1
  have hx_succ1 : S.x (k + 1) = S.x k + (1 : ℝ) • S.d k := by rw [S.x_succ k, hαk]
  have hx_succ : S.x (k + 1) = S.x k + S.d k := by rw [hx_succ1, one_smul]
  have hf_bound : P.obj (S.x (k + 1)) - P.obj (S.x k) - ⟪S.g k, S.d k⟫_ℝ ≤
      (hobj.rho / 2) * ‖S.d k‖ ^ 2 := by
    have hsub := hobj.subgradient_bound (hb.x_mem k) (hb.x_add_d_mem k) (S.g_mem k)
    rw [add_sub_cancel_left] at hsub; rw [hx_succ]; linarith
  have hθ_nn : 0 ≤ thetaBar := (S.theta_pos (k + 1)).le.trans hθk1
  have hprop_k1 := lambda_sqp_prop (S.theta_pos (k + 1)) (S.kkt (k + 1))
  have heq_next : ∀ i : ιEq, |P.eqCon i (S.x (k + 1))| ≤ (hc.H / 2) * ‖S.d k‖ ^ 2 := fun i ↦ by
    have hi := (S.kkt k).2.1 i; rw [hvk, hwk] at hi
    simp only [Pi.zero_apply, sub_zero, add_zero] at hi
    have htay := hc.eqCon_taylor_bound i (S.x k) (S.d k) zero_le_one
    rw [← hx_succ1, one_mul, one_pow, mul_one] at htay
    have hid : P.eqCon i (S.x (k + 1)) =
        P.eqCon i (S.x (k + 1)) - P.eqCon i (S.x k) - ⟪∇ (P.eqCon i) (S.x k), S.d k⟫_ℝ := by
      linarith
    rwa [← hid] at htay
  have hineq_next : ∀ j : ιIneq, -P.ineqCon j (S.x (k + 1)) ≤ (hc.H / 2) * ‖S.d k‖ ^ 2 :=
    fun j ↦ by
      have hj := ((S.kkt k).2.2.2.1 j).2; rw [htk] at hj
      simp only [Pi.zero_apply, add_zero] at hj
      have htay := (abs_le.1 (hc.ineqCon_taylor_bound j (S.x k) (S.d k) zero_le_one)).1
      rw [← hx_succ1, one_mul, one_pow, mul_one] at htay
      linarith
  have hstat_k1 : -⟪S.g (k + 1), S.d (k + 1)⟫_ℝ = ⟪S.d (k + 1), S.B (k + 1) (S.d (k + 1))⟫_ℝ -
      (∑ i : ιEq, S.lamEq (k + 1) i * ⟪∇ (P.eqCon i) (S.x (k + 1)), S.d (k + 1)⟫_ℝ) -
      (∑ j : ιIneq, S.lamIneq (k + 1) j * ⟪∇ (P.ineqCon j) (S.x (k + 1)), S.d (k + 1)⟫_ℝ) := by
    have hs := (S.kkt (k + 1)).1; rw [sub_sub] at hs; have h0 := sub_eq_zero.1 hs
    have heq : -S.g (k + 1) = S.B (k + 1) (S.d (k + 1)) -
        ((∑ i, S.lamEq (k + 1) i • ∇ (P.eqCon i) (S.x (k + 1))) +
          (∑ j, S.lamIneq (k + 1) j • ∇ (P.ineqCon j) (S.x (k + 1)))) := by
      calc -S.g (k + 1) = S.B (k + 1) (S.d (k + 1)) - (S.g (k + 1) + S.B (k + 1) (S.d (k + 1))) :=
            by abel
        _ = _ := by rw [h0]
    rw [← inner_neg_left, heq, inner_sub_left, inner_add_left, hb.B_symm (k + 1), sum_inner,
      sum_inner]
    simp only [real_inner_smul_left]; ring
  have heq_sum_le :
      ∑ i : ιEq, S.lamEq (k + 1) i * ⟪∇ (P.eqCon i) (S.x (k + 1)), S.d (k + 1)⟫_ℝ ≤
        (Fintype.card ιEq : ℝ) * (thetaBar * ((hc.H / 2) * ‖S.d k‖ ^ 2)) := by
    calc ∑ i : ιEq, S.lamEq (k + 1) i * ⟪∇ (P.eqCon i) (S.x (k + 1)), S.d (k + 1)⟫_ℝ
        ≤ ∑ _i : ιEq, thetaBar * ((hc.H / 2) * ‖S.d k‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ by
          have hi := (S.kkt (k + 1)).2.1 i; rw [hvk1, hwk1] at hi
          simp only [Pi.zero_apply, sub_zero, add_zero] at hi
          have hgrad : ⟪∇ (P.eqCon i) (S.x (k + 1)), S.d (k + 1)⟫_ℝ =
              -P.eqCon i (S.x (k + 1)) := by linarith
          rw [hgrad, mul_neg]
          refine (neg_le_abs _).trans ?_
          rw [abs_mul]
          exact mul_le_mul ((hprop_k1.1 i).trans hθk1) (heq_next i) (abs_nonneg _) hθ_nn
      _ = (Fintype.card ιEq : ℝ) * (thetaBar * ((hc.H / 2) * ‖S.d k‖ ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hineq_sum_le :
      ∑ j : ιIneq, S.lamIneq (k + 1) j * ⟪∇ (P.ineqCon j) (S.x (k + 1)), S.d (k + 1)⟫_ℝ ≤
        (Fintype.card ιIneq : ℝ) * (thetaBar * ((hc.H / 2) * ‖S.d k‖ ^ 2)) := by
    calc ∑ j : ιIneq, S.lamIneq (k + 1) j * ⟪∇ (P.ineqCon j) (S.x (k + 1)), S.d (k + 1)⟫_ℝ
        ≤ ∑ _j : ιIneq, thetaBar * ((hc.H / 2) * ‖S.d k‖ ^ 2) := Finset.sum_le_sum fun j _ ↦ by
          have hcomp := (S.kkt (k + 1)).2.2.1 j; rw [htk1] at hcomp
          simp only [Pi.zero_apply, add_zero] at hcomp
          have hprod : S.lamIneq (k + 1) j * ⟪∇ (P.ineqCon j) (S.x (k + 1)), S.d (k + 1)⟫_ℝ =
              S.lamIneq (k + 1) j * (-P.ineqCon j (S.x (k + 1))) := by linarith
          have hHnn : 0 ≤ (hc.H / 2) * ‖S.d k‖ ^ 2 :=
            mul_nonneg (div_nonneg hc.H_nonneg zero_le_two) (sq_nonneg _)
          rw [hprod]
          exact (mul_le_mul_of_nonneg_left (hineq_next j) (hprop_k1.2.1 j).1).trans
            (mul_le_mul_of_nonneg_right ((hprop_k1.2.1 j).2.trans hθk1) hHnn)
      _ = (Fintype.card ιIneq : ℝ) * (thetaBar * ((hc.H / 2) * ‖S.d k‖ ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hgd1_ge : hb.b * ‖S.d (k + 1)‖ ^ 2 - (1 / 2 : ℝ) * (thetaBar * c_h) * ‖S.d k‖ ^ 2 ≤
      -⟪S.g (k + 1), S.d (k + 1)⟫_ℝ := by
    have hcard : (Fintype.card ιEq : ℝ) * (thetaBar * ((hc.H / 2) * ‖S.d k‖ ^ 2)) +
        (Fintype.card ιIneq : ℝ) * (thetaBar * ((hc.H / 2) * ‖S.d k‖ ^ 2)) =
        (1 / 2 : ℝ) * (thetaBar * c_h) * ‖S.d k‖ ^ 2 := by
      dsimp [c_h]; push_cast; ring
    linarith [hb.B_coercive (k + 1) (S.d (k + 1)), hstat_k1, heq_sum_le, hineq_sum_le]
  have hc_d_pos : 0 < c_d := by
    have hcb : thetaBar * c_h ≤ hBkC.c_b * hb.b := hBkC.c_b_bound
    dsimp [c_d]; linarith
  have hreal : (1 / 2 : ℝ) * c_d * ‖S.d k‖ ^ 2 ≤
      (upperC2Potential P D σ l (potentialTraj S σ k)).toReal -
        (upperC2Potential P D σ l (potentialTraj S σ (k + 1))).toReal := by
    rw [hval_k, hval_k1, EReal.toReal_coe, EReal.toReal_coe]
    have hnext_nn : 0 ≤ (hb.b - (l + σ) / 2) * ‖S.d (k + 1)‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    dsimp [c_d]; linarith
  refine ⟨hc_d_pos, ?_, hreal⟩
  rw [hval_k, hval_k1, EReal.toReal_coe, EReal.toReal_coe] at hreal
  rw [hval_k, hval_k1, ← EReal.coe_sub]; exact EReal.coe_le_coe_iff.2 hreal

/-- Shifted version of `lag_decrease` for `k > max k₀ hBkC.k_stabilize` matching `eqn:lag-0`
(`Z (k - 1)` vs `Z k`). -/
theorem lag_decrease_of_ge {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) {thetaBar : ℝ}
    (hBkC : AsspBkC P D S hc hb thetaBar)
    {σ l : ℝ} (h2b : σ + l ≤ 2 * hb.b) (hl : hBkC.c_b * hb.b < l)
    (hbσ : σ ≤ hb.b) (hρσ : hobj.rho ≤ σ) (heta : S.eta ≤ 1 - hBkC.c_b)
    {k₀ : ℕ} (hslacks : ∀ m ≥ k₀, S.v m = 0 ∧ S.w m = 0 ∧ S.t m = 0)
    {k : ℕ} (hk : max k₀ hBkC.k_stabilize < k) :
    let L := upperC2Potential P D σ l
    let Z := potentialTraj S σ
    let c_h := ((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H
    let c_d := l + σ - hobj.rho - thetaBar * c_h
    0 < c_d ∧
      ((1 / 2 : ℝ) * c_d * ‖S.d (k - 1)‖ ^ 2 : EReal) ≤ L (Z (k - 1)) - L (Z k) ∧
      (1 / 2 : ℝ) * c_d * ‖S.d (k - 1)‖ ^ 2 ≤ (L (Z (k - 1))).toReal - (L (Z k)).toReal := by
  have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_of_lt hk)
  have hk_max : max k₀ hBkC.k_stabilize ≤ k - 1 := Nat.le_sub_one_of_lt hk
  have h1 := hslacks (k - 1) ((le_max_left _ _).trans hk_max)
  have h2 := hslacks k ((le_max_left _ _).trans hk.le)
  have hα1 := (step_size hobj hc hb hBkC (hρσ.trans hbσ) heta ((le_max_right _ _).trans hk_max)).2
  have hα2 := (step_size hobj hc hb hBkC (hρσ.trans hbσ) heta ((le_max_right _ _).trans hk.le)).2
  have hθ2 : S.theta k ≤ thetaBar := (hBkC.theta_eq k ((le_max_right _ _).trans hk.le)).le
  rw [← hk_succ] at h2 hα2 hθ2 ⊢
  exact lag_decrease hobj hc hb hBkC h2b hρσ hl hθ2 h1.1 h1.2.1 h1.2.2 hα1
    h2.1 h2.2.1 h2.2.2 hα2

end NonlinearDescent

section NonlinearAccumulationAndSubgrad

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Nonlinear-constraint specialization of `aux_bound_1_of_antitone`
(`Algorithm_local.tex:682, 756`). -/
theorem aux_bound_nonlinear [ProperSpace E]
    {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) {thetaBar : ℝ}
    (hBkC : AsspBkC P D S hc hb thetaBar)
    {σ l : ℝ} (h2b : σ + l ≤ 2 * hb.b) (hl : hBkC.c_b * hb.b < l)
    (hbσ : σ ≤ hb.b) (hρσ : hobj.rho ≤ σ) (heta : S.eta ≤ 1 - hBkC.c_b)
    {k₀ : ℕ} (htail : ∀ k ≥ k₀, S.theta k = thetaBar ∧ S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0) :
    let L := upperC2Potential P D σ l
    let Z := potentialTraj S σ
    let U := {zBar : PotentialSpace E | MapClusterPt zBar atTop Z}
    let k₁ := max k₀ hBkC.k_stabilize
    U.Nonempty ∧ IsCompact U ∧
      Tendsto (fun k ↦ Metric.infDist (Z k) U) atTop (𝓝 0) ∧
      (∃ L_bar : ℝ, Tendsto (fun k ↦ (L (Z k)).toReal) atTop (𝓝 L_bar) ∧
        (∀ k ≥ k₁, L_bar ≤ (L (Z k)).toReal) ∧
        (∀ zBar ∈ U, L zBar = (L_bar : EReal))) ∧
      (∀ c_L : ℝ,
        (∀ k ≥ k₁, ∃ ξ ∈ limitingSubdiff L (Z k), ‖ξ‖ ≤ c_L * ‖S.d k‖) →
        ∀ zBar ∈ U, (0 : PotentialSpace E →L[ℝ] ℝ) ∈ limitingSubdiff L zBar) := by
  let k₁ := max k₀ hBkC.k_stabilize
  have hd_lim := (tendsto_d_zero_of_theta_eventually_const hobj hc hb hBkC.theta_eq).2
  have hα : ∀ k ≥ k₁, S.alpha k = 1 := fun k hk ↦
    (step_size hobj hc hb hBkC (hρσ.trans hbσ) heta ((le_max_right _ _).trans hk)).2
  have hsl : ∀ k ≥ k₁, S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0 := fun k hk ↦
    (htail k ((le_max_left _ _).trans hk)).2
  have hlin : ∀ k ≥ k₁, WithLp.toLp 2 (S.x (k + 1), S.x k) ∈ linearApproxSet P := fun k hk ↦
    mem_linearApproxSet_of_slacks_zero_of_alpha_one S
      (hsl k hk).1 (hsl k hk).2.1 (hsl k hk).2.2 (hα k hk)
  refine aux_bound_1_of_antitone hobj hc hb hρσ hd_lim hα hlin
    (fun k _ ↦ upperC2Potential_ne_bot P D σ l (hb.x_mem k) _)
    (fun k hk ↦ by
      rw [upperC2Potential_traj_toReal hobj S hρσ (hb.x_mem k) (hlin k hk) (hα k hk)]
      exact EReal.coe_ne_top _)
    fun k hk ↦ by
      have hk1 := hk.trans (Nat.le_succ k)
      have hθ1 := (htail (k + 1) ((le_max_left _ _).trans hk1)).1.le
      have hdec := lag_decrease hobj hc hb hBkC h2b hρσ hl hθ1
        (hsl k hk).1 (hsl k hk).2.1 (hsl k hk).2.2 (hα k hk)
        (hsl (k + 1) hk1).1 (hsl (k + 1) hk1).2.1 (hsl (k + 1) hk1).2.2 (hα (k + 1) hk1)
      have hsq : 0 ≤ (1 / 2 : ℝ) *
          (l + σ - hobj.rho -
            thetaBar * (((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H)) *
          ‖S.d k‖ ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hdec.1.le) (sq_nonneg _)
      linarith [hdec.2.2]

/-- Nonlinear-constraint relative limiting-subgradient bound under `AsspKL`
(`Algorithm_local.tex:756`). -/
theorem lag_subgradient_nonlinear {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    {σ l M_θ : ℝ} (hKL : AsspKL P D σ l) (hρσ : hobj.rho ≤ σ) :
    ∃ c_L > (0 : ℝ), ∀ k : ℕ,
      S.theta k ≤ M_θ → S.v k = 0 → S.w k = 0 → S.t k = 0 → S.alpha k = 1 →
      ∃ ξ ∈ limitingSubdiff (upperC2Potential P D σ l) (potentialTraj S σ k),
        ‖ξ‖ ≤ c_L * ‖S.d k‖ :=
  lag_subgradient_of_contDiff_two hobj hb hKL.eqCon_c2 hKL.ineqCon_c2 hρσ

end NonlinearAccumulationAndSubgrad

section LocalNonlinearConvergence

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

private lemma nonlinear_tail_data {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    {σ l : ℝ} (hKL : AsspKL P D σ l) {thetaBar : ℝ}
    (hBkC : AsspBkC P D S hc hb thetaBar)
    (h2b : σ + l ≤ 2 * hb.b) (hlb : hb.b < l / hBkC.c_b)
    (hbσ : σ ≤ hb.b) (hρσ : hobj.rho ≤ σ) (heta : S.eta ≤ 1 - hBkC.c_b)
    {k₀ : ℕ} (htail : ∀ k ≥ k₀, S.theta k = thetaBar ∧ S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0) :
    let k₁ := max k₀ hBkC.k_stabilize
    let c_h := ((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H
    let c_d := l + σ - hobj.rho - thetaBar * c_h
    (∀ k ≥ k₁, S.theta k = thetaBar ∧ S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0) ∧
    (∀ k ≥ k₁, S.alpha k = 1) ∧
    (∃ c_L > (0 : ℝ), ∀ k ≥ k₁, ∃ ξ ∈ limitingSubdiff (upperC2Potential P D σ l)
      (potentialTraj S σ k), ‖ξ‖ ≤ c_L * ‖S.d k‖) ∧
    0 < c_d ∧
    (∀ k ≥ k₁, (1 / 2 : ℝ) * c_d * ‖S.d k‖ ^ 2 ≤
      (upperC2Potential P D σ l (potentialTraj S σ k)).toReal -
        (upperC2Potential P D σ l (potentialTraj S σ (k + 1))).toReal) := by
  let k₁ := max k₀ hBkC.k_stabilize
  let c_h : ℝ := ((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H
  let c_d : ℝ := l + σ - hobj.rho - thetaBar * c_h
  have hl : hBkC.c_b * hb.b < l := by
    have hmul := (lt_div_iff₀ hBkC.c_b_mem.1).1 hlb
    linarith
  have htail₁ : ∀ k ≥ k₁, S.theta k = thetaBar ∧ S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0 :=
    fun k hk ↦ htail k ((le_max_left _ _).trans hk)
  have hα : ∀ k ≥ k₁, S.alpha k = 1 := fun k hk ↦
    (step_size hobj hc hb hBkC (hρσ.trans hbσ) heta ((le_max_right _ _).trans hk)).2
  obtain ⟨c_L, hc_L_pos, hlag⟩ := lag_subgradient_nonlinear hobj hb (l := l) (M_θ := thetaBar)
    hKL hρσ
  have hc_d_pos : 0 < c_d := by
    have hcb : thetaBar * c_h ≤ hBkC.c_b * hb.b := hBkC.c_b_bound
    dsimp [c_d]; linarith
  refine ⟨htail₁, hα, ⟨c_L, hc_L_pos, fun k hk ↦
      hlag k (htail₁ k hk).1.le (htail₁ k hk).2.1 (htail₁ k hk).2.2.1 (htail₁ k hk).2.2.2
        (hα k hk)⟩,
    hc_d_pos, fun k hk ↦ ?_⟩
  have hk1 := hk.trans (Nat.le_succ k)
  exact (lag_decrease hobj hc hb hBkC h2b hρσ hl (htail₁ (k + 1) hk1).1.le
    (htail₁ k hk).2.1 (htail₁ k hk).2.2.1 (htail₁ k hk).2.2.2 (hα k hk)
    (htail₁ (k + 1) hk1).2.1 (htail₁ (k + 1) hk1).2.2.1 (htail₁ (k + 1) hk1).2.2.2
    (hα (k + 1) hk1)).2.2

/-- Full sequence convergence to a nonsmooth KKT point under `AsspKL` and `AsspBkC`
(`thm:local-KL`, `Algorithm_local.tex:758-761`). -/
theorem local_KL [ProperSpace E]
    {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    {σ l : ℝ} (hKL : AsspKL P D σ l) {thetaBar : ℝ}
    (hBkC : AsspBkC P D S hc hb thetaBar)
    (h2b : σ + l ≤ 2 * hb.b) (hlb : hb.b < l / hBkC.c_b)
    (hbσ : σ ≤ hb.b) (hρσ : hobj.rho ≤ σ) (heta : S.eta ≤ 1 - hBkC.c_b)
    {k₀ : ℕ} (htail : ∀ k ≥ k₀, S.theta k = thetaBar ∧ S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0) :
    ∃ (xBar : E) (lamEqBar : ιEq → ℝ) (lamIneqBar : ιIneq → ℝ),
      Tendsto S.x atTop (𝓝 xBar) ∧ IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar := by
  rcases nonlinear_tail_data hobj hc hb hKL hBkC h2b hlb hbσ hρσ heta htail with
    ⟨htail₁, hα, ⟨c_L, hc_L_pos, hsub⟩, hc_d_pos, hdec⟩
  exact local_KL_of_potential_descent hobj hc hb hρσ hKL.potential_KL htail₁ hα hc_d_pos hc_L_pos
    hsub hdec

/-- Corollary of `local_KL` combining `prop_large_k` (`HasHysteresisPenaltyUpdate`,
accumulation-point feasibility, and MFCQ) with the eventual curvature-balance condition
`S.theta k * c_h ≤ c_b * hb.b`. -/
theorem local_KL_of_hysteresisPenaltyUpdate [ProperSpace E]
    {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) (hupd : HasHysteresisPenaltyUpdate S)
    (hAccumFeas : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.IsFeasible xBar)
    (hMFCQ : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.HasMFCQ xBar)
    {σ l : ℝ} (hKL : AsspKL P D σ l)
    {c_b : ℝ} (hc_b : c_b ∈ Set.Ioo (0 : ℝ) 1)
    (hc_b_bound : ∀ᶠ k in atTop,
      S.theta k * (((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H) ≤ c_b * hb.b)
    (h2b : σ + l ≤ 2 * hb.b) (hlb : hb.b < l / c_b)
    (hbσ : σ ≤ hb.b) (hρσ : hobj.rho ≤ σ) (heta : S.eta ≤ 1 - c_b) :
    ∃ (xBar : E) (lamEqBar : ιEq → ℝ) (lamIneqBar : ιIneq → ℝ),
      Tendsto S.x atTop (𝓝 xBar) ∧ IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar := by
  obtain ⟨k₀, _, thetaBar, _, htail⟩ := prop_large_k hobj hc hb hupd hAccumFeas hMFCQ
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc_b_bound
  have hθ_bd : thetaBar * (((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H) ≤
      c_b * hb.b := by
    have h := hN (max k₀ N) (le_max_right _ _)
    rwa [(htail (max k₀ N) (le_max_left _ _)).1] at h
  let hBkC : AsspBkC P D S hc hb thetaBar :=
    { c_b := c_b, c_b_mem := hc_b, k_stabilize := k₀,
      theta_eq := fun k hk ↦ (htail k hk).1, c_b_bound := hθ_bd }
  exact local_KL hobj hc hb hKL hBkC h2b hlb hbσ hρσ heta htail

/-- R-linear convergence rate under `AsspKL`, `AsspBkC`, and Łojasiewicz exponent
`α ∈ (0, 1 / 2]` (`thm:local-rate-2`, `Algorithm_local.tex:841-846`). -/
theorem local_rate_2 [ProperSpace E]
    {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    {σ l : ℝ} (hKL : AsspKL P D σ l) {thetaBar : ℝ}
    (hBkC : AsspBkC P D S hc hb thetaBar)
    (h2b : σ + l ≤ 2 * hb.b) (hlb : hb.b < l / hBkC.c_b)
    (hbσ : σ ≤ hb.b) (hρσ : hobj.rho ≤ σ) (heta : S.eta ≤ 1 - hBkC.c_b)
    {k₀ : ℕ} (htail : ∀ k ≥ k₀, S.theta k = thetaBar ∧ S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0)
    {α : ℝ} (hα_mem : α ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hloj : ∀ zBar : PotentialSpace E, MapClusterPt zBar atTop (potentialTraj S σ) →
      HasSubdiffLojasiewiczAt (upperC2Potential P D σ l) zBar α) :
    ∃ (xBar : E) (lamEqBar : ιEq → ℝ) (lamIneqBar : ιIneq → ℝ),
      IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar ∧
        Optimization.ConvergesRLinearlyTo S.x xBar := by
  rcases nonlinear_tail_data hobj hc hb hKL hBkC h2b hlb hbσ hρσ heta htail with
    ⟨htail₁, hα, ⟨c_L, hc_L_pos, hsub⟩, hc_d_pos, hdec⟩
  exact local_rate_2_of_potential_descent hobj hc hb hρσ hKL.potential_KL htail₁ hα hc_d_pos
    hc_L_pos hsub hdec hα_mem hloj

/-- Corollary of `local_rate_2` under `HasHysteresisPenaltyUpdate`, accumulation-point feasibility,
MFCQ, and eventual curvature balance `S.theta k * c_h ≤ c_b * hb.b`. -/
theorem local_rate_2_of_hysteresisPenaltyUpdate [ProperSpace E]
    {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) (hupd : HasHysteresisPenaltyUpdate S)
    (hAccumFeas : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.IsFeasible xBar)
    (hMFCQ : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.HasMFCQ xBar)
    {σ l : ℝ} (hKL : AsspKL P D σ l)
    {c_b : ℝ} (hc_b : c_b ∈ Set.Ioo (0 : ℝ) 1)
    (hc_b_bound : ∀ᶠ k in atTop,
      S.theta k * (((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H) ≤ c_b * hb.b)
    (h2b : σ + l ≤ 2 * hb.b) (hlb : hb.b < l / c_b)
    (hbσ : σ ≤ hb.b) (hρσ : hobj.rho ≤ σ) (heta : S.eta ≤ 1 - c_b)
    {α : ℝ} (hα_mem : α ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hloj : ∀ zBar : PotentialSpace E, MapClusterPt zBar atTop (potentialTraj S σ) →
      HasSubdiffLojasiewiczAt (upperC2Potential P D σ l) zBar α) :
    ∃ (xBar : E) (lamEqBar : ιEq → ℝ) (lamIneqBar : ιIneq → ℝ),
      IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar ∧
        Optimization.ConvergesRLinearlyTo S.x xBar := by
  obtain ⟨k₀, _, thetaBar, _, htail⟩ := prop_large_k hobj hc hb hupd hAccumFeas hMFCQ
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc_b_bound
  have hθ_bd : thetaBar * (((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H) ≤
      c_b * hb.b := by
    have h := hN (max k₀ N) (le_max_right _ _)
    rwa [(htail (max k₀ N) (le_max_left _ _)).1] at h
  let hBkC : AsspBkC P D S hc hb thetaBar :=
    { c_b := c_b, c_b_mem := hc_b, k_stabilize := k₀,
      theta_eq := fun k hk ↦ (htail k hk).1, c_b_bound := hθ_bd }
  exact local_rate_2 hobj hc hb hKL hBkC h2b hlb hbσ hρσ heta htail hα_mem hloj

end LocalNonlinearConvergence

end

end Papers.arxiv_2310_19286
