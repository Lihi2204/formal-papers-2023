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

public import Papers.arxiv_2310_19286.GlobalConvergence
public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Potential-Space Trajectory, Subgradient Bound, and Abstract KL Convergence (`arXiv:2310.19286`)

Shared potential-space trajectory and Kurdyka–Łojasiewicz convergence infrastructure for both
Section 5.1 (affine constraints) and Section 5.2 (nonlinear constraints) of `arXiv:2310.19286`:

- Eventual penalty stabilization and vanishing relaxation slacks (`prop_large_k`,
  `tendsto_d_zero_of_theta_eventually_const`, `isNonsmoothKKTPoint_of_clusterPt_of_theta_const`);
- Potential trajectory `potentialTraj`, linearized feasibility
  `mem_linearApproxSet_of_slacks_zero_of_alpha_one`, and exact value
  `upperC2Potential_traj_toReal`;
- Compact accumulation-set characterization (`aux_bound_1_of_antitone`);
- General limiting-subgradient norm bounds for `C²` constraints (`lag_subgradient_general`,
  `lag_subgradient_of_contDiff_two`);
- Compact-uniform Łojasiewicz inequality (`exists_uniform_lojasiewicz_of_isCompact`) and general
  iterate/rate convergence under potential descent (`local_KL_of_potential_descent`,
  `local_rate_2_of_potential_descent`).
-/

namespace Papers.arxiv_2310_19286

@[expose] public section

open Filter Set Optimization VariationalAnalysis
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

private lemma tendsto_finset_sum' {α β ι : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) (f : ι → α → β) (g : ι → β)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Penalty Stabilization, Vanishing Slacks, and Tail Asymptotics (`prop:large-k`) -/

section LargeK

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

private lemma slacks_zero_of_multSupNorm_add_gamma_le_theta {P : NonlinearProgram E ιEq ιIneq}
    {S : SQPIteration P} {k : ℕ}
    (hle : multSupNorm (S.lamEq k) (S.lamIneq k) + S.gamma ≤ S.theta k) :
    S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0 := by
  rcases S.kkt k with ⟨_, _, _, _, hpq, hr_eq, hcomp_eq, hcomp_t, _, _⟩
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · have h := abs_lamEq_le_multSupNorm (S.lamEq k) (S.lamIneq k) i
    exact (mul_eq_zero.1 (hcomp_eq i).1).resolve_left
      (by linarith [(hpq i).1, (abs_le.1 h).1, S.gamma_pos])
  · have h := abs_lamEq_le_multSupNorm (S.lamEq k) (S.lamIneq k) i
    exact (mul_eq_zero.1 (hcomp_eq i).2).resolve_left
      (by linarith [(hpq i).2, (abs_le.1 h).2, S.gamma_pos])
  · have h := abs_lamIneq_le_multSupNorm (S.lamEq k) (S.lamIneq k) j
    exact (mul_eq_zero.1 (hcomp_t j)).resolve_left
      (by linarith [hr_eq j, (abs_le.1 h).2, S.gamma_pos])

/-- If `{θ_k}` is constant from `k₀` onward under `HasPaperPenaltyUpdate`, then all QP slacks
vanish for `k ≥ k₀`. -/
theorem slacks_zero_of_theta_const_paperPenaltyUpdate {P : NonlinearProgram E ιEq ιIneq}
    {S : SQPIteration P} (hupd : HasPaperPenaltyUpdate S) {k₀ : ℕ} {thetaBar : ℝ}
    (hθ : ∀ k ≥ k₀, S.theta k = thetaBar) :
    ∀ k ≥ k₀, S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0 := fun k hk ↦ by
  have hk_eq : S.theta (k + 1) = S.theta k := by
    rw [hθ (k + 1) (hk.trans (Nat.le_succ k)), hθ k hk]
  exact slacks_zero_of_multSupNorm_add_gamma_le_theta
    (by rw [← hk_eq, hupd k]; exact le_max_right _ _)

/-- If `{θ_k}` is constant from `k₀` onward under `HasHysteresisPenaltyUpdate`, then all QP slacks
vanish for `k ≥ k₀`. -/
theorem slacks_zero_of_theta_const_hysteresisPenaltyUpdate {P : NonlinearProgram E ιEq ιIneq}
    {S : SQPIteration P} (hupd : HasHysteresisPenaltyUpdate S) {k₀ : ℕ} {thetaBar : ℝ}
    (hθ : ∀ k ≥ k₀, S.theta k = thetaBar) :
    ∀ k ≥ k₀, S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0 := fun k hk ↦ by
  have hk_eq : S.theta (k + 1) = S.theta k := by
    rw [hθ (k + 1) (hk.trans (Nat.le_succ k)), hθ k hk]
  refine slacks_zero_of_multSupNorm_add_gamma_le_theta ?_
  by_contra! hlt
  have hstep := hupd k; simp only [hlt, ↓reduceIte] at hstep; linarith [S.gamma_pos]

/-- Eventual penalty stabilization and slack vanishing (`prop:large-k`, `Algorithm_local.tex:132`):
under `HasHysteresisPenaltyUpdate`, accumulation-point feasibility, and MFCQ, there exist `k₀ > 0`
and `θ̄ > 0` such that `θ_k = θ̄` and `v^k = w^k = t^k = 0` for all `k ≥ k₀`. -/
theorem prop_large_k {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    (hupd : HasHysteresisPenaltyUpdate S)
    (hAccumFeas : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.IsFeasible xBar)
    (hMFCQ : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.HasMFCQ xBar) :
    ∃ k₀ > (0 : ℕ), ∃ thetaBar > (0 : ℝ),
      ∀ k ≥ k₀, S.theta k = thetaBar ∧ S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0 := by
  obtain ⟨_, _, hlam_bd⟩ := exists_multSupNorm_bound_of_hasMFCQ hobj hc hb hAccumFeas hMFCQ
  obtain ⟨_, k₀', thetaBar, hθBar_pos, _, _, _, hθ_eq⟩ :=
    theta_stabilizes_of_hysteresisPenaltyUpdate hupd hlam_bd
  refine ⟨max k₀' 1, Nat.zero_lt_one.trans_le (le_max_right _ _), thetaBar, hθBar_pos,
    fun k hk ↦ ?_⟩
  have hk' := (le_max_left k₀' 1).trans hk
  exact ⟨hθ_eq k hk', slacks_zero_of_theta_const_hysteresisPenaltyUpdate hupd hθ_eq k hk'⟩

/-- If `S.theta k = thetaBar` for all `k ≥ k₀`, then `∑ ‖S.d k‖²` is summable and `S.d k → 0`. -/
theorem tendsto_d_zero_of_theta_eventually_const {P : NonlinearProgram E ιEq ιIneq}
    {O D : Set E} (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) {k₀ : ℕ} {thetaBar : ℝ}
    (hθ : ∀ k ≥ k₀, S.theta k = thetaBar) :
    Summable (fun k ↦ ‖S.d k‖ ^ 2) ∧ Tendsto S.d atTop (𝓝 0) := by
  let S_init : Finset ℕ := Finset.range (k₀ + 1)
  have hS_ne : S_init.Nonempty := ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ k₀)⟩
  let M_θ : ℝ := max thetaBar (S_init.sup' hS_ne S.theta)
  have hM_pos : 0 < M_θ := lt_of_lt_of_le (hθ k₀ le_rfl ▸ S.theta_pos k₀) (le_max_left _ _)
  have hθ_bd : ∀ k, S.theta k ≤ M_θ := fun k ↦ by
    by_cases hk : k ≤ k₀
    · exact (Finset.le_sup' S.theta (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).trans
        (le_max_right _ _)
    · rw [hθ k (Nat.le_of_not_ge hk)]; exact le_max_left _ _
  obtain ⟨c_phi, hc_phi_pos, hdec⟩ := merit_decrease_of_theta_bddAbove hobj hc hb hM_pos hθ_bd
  have hv_cont : Continuous (constraintViolation P) := by
    rw [show constraintViolation P = fun x ↦
        (∑ i : ιEq, |P.eqCon i x|) + ∑ j : ιIneq, max 0 (-P.ineqCon j x) from
      funext (constraintViolation_def P), continuous_iff_continuousAt]
    exact fun x ↦ (tendsto_finset_sum' _ _ _ fun i _ ↦
      (hc.eqCon_c1 i).continuous.continuousAt.abs).add
      (tendsto_finset_sum' _ _ _ fun j _ ↦
        tendsto_const_nhds.max (hc.ineqCon_c1 j).continuous.continuousAt.neg)
  have hmerit_cont : ContinuousOn (fun x ↦ meritFun P x thetaBar) D := fun x hx ↦ by
    rw [show (fun y ↦ meritFun P y thetaBar) = fun y ↦ P.obj y + thetaBar * constraintViolation P y
      from funext fun y ↦ meritFun_def P y thetaBar]
    exact (hobj.locallyLipschitz_obj x (hobj.D_subset_O hx)).continuousAt.continuousWithinAt.add
      (continuous_const.mul hv_cont).continuousWithinAt
  obtain ⟨x_min, _, hx_min⟩ := hobj.isCompact_D.exists_isMinOn hobj.nonempty_D hmerit_cont
  have hsum_le : ∀ N : ℕ, ∑ j ∈ Finset.range N, ‖S.d (k₀ + j)‖ ^ 2 ≤
      (meritFun P (S.x k₀) thetaBar - meritFun P x_min thetaBar) / ((1 / 2 : ℝ) * c_phi) :=
    fun N ↦ by
      have h1 : (1 / 2 : ℝ) * c_phi * ∑ j ∈ Finset.range N, ‖S.d (k₀ + j)‖ ^ 2 ≤
          ∑ j ∈ Finset.range N,
            (meritFun P (S.x (k₀ + j)) thetaBar - meritFun P (S.x (k₀ + (j + 1))) thetaBar) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ by
          simpa [hθ (k₀ + j) (Nat.le_add_right k₀ j), Nat.add_assoc] using hdec (k₀ + j)
      rw [Finset.sum_range_sub' (fun j ↦ meritFun P (S.x (k₀ + j)) thetaBar) N, add_zero] at h1
      have hle_min : meritFun P x_min thetaBar ≤ meritFun P (S.x (k₀ + N)) thetaBar :=
        hx_min (hb.x_mem (k₀ + N))
      exact (le_div_iff₀ (by positivity)).2 (by rw [mul_comm]; linarith)
  have hsumm : Summable (fun k ↦ ‖S.d k‖ ^ 2) := (summable_nat_add_iff k₀).1
    (by simpa [add_comm] using summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_le)
  have hnorm_lim : Tendsto (fun k ↦ ‖S.d k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsumm.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨hsumm, tendsto_zero_iff_norm_tendsto_zero.2 hnorm_lim⟩

/-- Any cluster point `xBar` of `S.x` when `θ_k = θ̄`, slacks vanish from `k₀`, and `d_k → 0`
admits limiting multipliers forming an `IsNonsmoothKKTPoint` of `P`. -/
theorem isNonsmoothKKTPoint_of_clusterPt_of_theta_const {P : NonlinearProgram E ιEq ιIneq}
    {O D : Set E} (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) {k₀ : ℕ} {thetaBar : ℝ}
    (htail : ∀ k ≥ k₀, S.theta k = thetaBar ∧ S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0)
    (hd_lim : Tendsto S.d atTop (𝓝 0)) {xBar : E} (hclus : MapClusterPt xBar atTop S.x) :
    ∃ (lamEqBar : ιEq → ℝ) (lamIneqBar : ιIneq → ℝ),
      IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar := by
  obtain ⟨φ₀, hφ₀_strict, hx_φ₀⟩ := hclus.tendsto_subseq
  let φ_shift : ℕ → ℕ := fun n ↦ φ₀ (n + k₀)
  have hx_shift := hx_φ₀.comp (tendsto_add_atTop_nat k₀)
  have hge_shift : ∀ n, k₀ ≤ φ_shift n := fun n ↦
    (Nat.le_add_left k₀ n).trans (hφ₀_strict.id_le (n + k₀))
  have hxBar_D : xBar ∈ D := hobj.isCompact_D.isClosed.mem_of_tendsto hx_shift
    (Eventually.of_forall fun n ↦ hb.x_mem (φ_shift n))
  have hlamEq_mem : ∀ n, S.lamEq (φ_shift n) ∈ Set.pi Set.univ fun _ ↦ Icc (-thetaBar) thetaBar :=
    fun n i _ ↦ by
      have hp := lambda_sqp_prop (S.theta_pos (φ_shift n)) (S.kkt (φ_shift n))
      rw [(htail _ (hge_shift n)).1] at hp; exact abs_le.1 (hp.1 i)
  have hlamIneq_mem : ∀ n, S.lamIneq (φ_shift n) ∈ Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) thetaBar :=
    fun n j _ ↦ by
      have hp := lambda_sqp_prop (S.theta_pos (φ_shift n)) (S.kkt (φ_shift n))
      rw [(htail _ (hge_shift n)).1] at hp; exact hp.2.1 j
  obtain ⟨lamEqBar, _, φ₁, hφ₁_strict, hlamEq_lim⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).isSeqCompact hlamEq_mem
  obtain ⟨lamIneqBar, hlamIneqBar_mem, φ₂, hφ₂_strict, hlamIneq_lim⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).isSeqCompact (fun n ↦ hlamIneq_mem (φ₁ n))
  let φ : ℕ → ℕ := φ_shift ∘ φ₁ ∘ φ₂
  have hφ_strict : StrictMono φ :=
    (hφ₀_strict.comp (strictMono_nat_of_lt_succ fun _ ↦ by omega)).comp
      (hφ₁_strict.comp hφ₂_strict)
  have hx_φ : Tendsto (fun n ↦ S.x (φ n)) atTop (𝓝 xBar) :=
    hx_shift.comp (hφ₁_strict.comp hφ₂_strict).tendsto_atTop
  have hd_φ : Tendsto (fun n ↦ S.d (φ n)) atTop (𝓝 0) := hd_lim.comp hφ_strict.tendsto_atTop
  have hgrad_eq (i : ιEq) :
      Tendsto (fun n ↦ ∇ (P.eqCon i) (S.x (φ n))) atTop (𝓝 (∇ (P.eqCon i) xBar)) :=
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hc.eqCon_c1 i).continuous_fderiv one_ne_zero)).continuousAt.tendsto.comp hx_φ
  have hgrad_ineq (j : ιIneq) :
      Tendsto (fun n ↦ ∇ (P.ineqCon j) (S.x (φ n))) atTop (𝓝 (∇ (P.ineqCon j) xBar)) :=
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hc.ineqCon_c1 j).continuous_fderiv one_ne_zero)).continuousAt.tendsto.comp hx_φ
  let gBar : E := (∑ i : ιEq, lamEqBar i • ∇ (P.eqCon i) xBar) +
    (∑ j : ιIneq, lamIneqBar j • ∇ (P.ineqCon j) xBar)
  have hBd_lim : Tendsto (fun n ↦ S.B (φ n) (S.d (φ n))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ ((S.B (φ n)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb.B_bounded (φ n)) (norm_nonneg _)))
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hd_φ).const_mul hb.M_B)
  have hg_lim : Tendsto (fun n ↦ S.g (φ n)) atTop (𝓝 gBar) := by
    have hsum1 := tendsto_finset_sum' Finset.univ
      (fun i n ↦ S.lamEq (φ n) i • ∇ (P.eqCon i) (S.x (φ n)))
      (fun i ↦ lamEqBar i • ∇ (P.eqCon i) xBar) fun i _ ↦
        ((continuous_apply i).tendsto lamEqBar |>.comp
          (hlamEq_lim.comp hφ₂_strict.tendsto_atTop)).smul (hgrad_eq i)
    have hsum2 := tendsto_finset_sum' Finset.univ
      (fun j n ↦ S.lamIneq (φ n) j • ∇ (P.ineqCon j) (S.x (φ n)))
      (fun j ↦ lamIneqBar j • ∇ (P.ineqCon j) xBar) fun j _ ↦
        ((continuous_apply j).tendsto lamIneqBar |>.comp hlamIneq_lim).smul (hgrad_ineq j)
    have hsum := hBd_lim.neg.add (hsum1.add hsum2)
    rw [neg_zero, zero_add] at hsum
    refine hsum.congr fun n ↦ ?_
    have hs := (S.kkt (φ n)).1; rw [sub_sub] at hs; have h0 := sub_eq_zero.1 hs
    rw [← h0]; abel
  have hgBar_mem : gBar ∈ clarkeGradSubdiff P.obj xBar :=
    mem_clarkeGradSubdiff_of_tendsto (hobj.locallyLipschitz_obj xBar (hobj.D_subset_O hxBar_D))
      hx_φ hg_lim (Eventually.of_forall fun n ↦ S.g_mem (φ n))
  have hslacks_φ : ∀ n, S.v (φ n) = 0 ∧ S.w (φ n) = 0 ∧ S.t (φ n) = 0 := fun n ↦
    (htail (φ n) (hge_shift (φ₁ (φ₂ n)))).2
  have hxBar_feas : P.IsFeasible xBar := ⟨fun i ↦ by
    have hcont : Tendsto (fun n ↦ P.eqCon i (S.x (φ n)) +
        ⟪∇ (P.eqCon i) (S.x (φ n)), S.d (φ n)⟫_ℝ) atTop (𝓝 (P.eqCon i xBar)) := by
      simpa only [Function.comp_apply, inner_zero_right, add_zero] using
        ((hc.eqCon_c1 i).continuous.continuousAt.tendsto.comp hx_φ).add ((hgrad_eq i).inner hd_φ)
    exact tendsto_nhds_unique hcont (tendsto_const_nhds.congr fun n ↦ by
      have hi := (S.kkt (φ n)).2.1 i; rw [(hslacks_φ n).1, (hslacks_φ n).2.1] at hi
      simp only [Pi.zero_apply, sub_zero, add_zero] at hi; exact hi.symm),
    fun j ↦ by
      have hcont : Tendsto (fun n ↦ P.ineqCon j (S.x (φ n)) +
          ⟪∇ (P.ineqCon j) (S.x (φ n)), S.d (φ n)⟫_ℝ) atTop (𝓝 (P.ineqCon j xBar)) := by
        simpa only [Function.comp_apply, inner_zero_right, add_zero] using
          ((hc.ineqCon_c1 j).continuous.continuousAt.tendsto.comp hx_φ).add
            ((hgrad_ineq j).inner hd_φ)
      exact ge_of_tendsto hcont (Eventually.of_forall fun n ↦ by
        have hj := ((S.kkt (φ n)).2.2.2.1 j).2; rw [(hslacks_φ n).2.2] at hj
        simp only [Pi.zero_apply, add_zero] at hj; exact hj)⟩
  have hcomp_ineq : ∀ j : ιIneq, lamIneqBar j * P.ineqCon j xBar = 0 := fun j ↦ by
    have hcont : Tendsto (fun n ↦ S.lamIneq (φ n) j * (P.ineqCon j (S.x (φ n)) +
        ⟪∇ (P.ineqCon j) (S.x (φ n)), S.d (φ n)⟫_ℝ)) atTop
        (𝓝 (lamIneqBar j * P.ineqCon j xBar)) := by
      have hlamIneq_φ : Tendsto (fun n ↦ S.lamIneq (φ n)) atTop (𝓝 lamIneqBar) := hlamIneq_lim
      simpa only [Function.comp_apply, inner_zero_right, add_zero] using
        ((continuous_apply j).tendsto lamIneqBar |>.comp hlamIneq_φ).mul
          (((hc.ineqCon_c1 j).continuous.continuousAt.tendsto.comp hx_φ).add
            ((hgrad_ineq j).inner hd_φ))
    exact tendsto_nhds_unique hcont (tendsto_const_nhds.congr fun n ↦ by
      have hj := (S.kkt (φ n)).2.2.1 j; rw [(hslacks_φ n).2.2] at hj
      simp only [Pi.zero_apply, add_zero] at hj; exact hj.symm)
  refine ⟨lamEqBar, lamIneqBar, ⟨gBar, hgBar_mem, ?_⟩, hxBar_feas, hcomp_ineq,
    fun j ↦ (hlamIneqBar_mem j trivial).1⟩
  dsimp [gBar]; abel

end LargeK

/-! ### 3. Trajectory Potential Evaluation and Potential Descent (`lem:affine-lag-decrease`) -/

section PotentialTrajectory

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Potential-space trajectory `Z_k = (x_{k+1}, -g_k + σ x_k, x_k)`. -/
noncomputable def potentialTraj {P : NonlinearProgram E ιEq ιIneq}
    (S : SQPIteration P) (σ : ℝ) (k : ℕ) : PotentialSpace E :=
  mkPotential (S.x (k + 1)) (-S.g k + σ • S.x k) (S.x k)

lemma potentialTraj_def {P : NonlinearProgram E ιEq ιIneq}
    (S : SQPIteration P) (σ : ℝ) (k : ℕ) :
    potentialTraj S σ k = mkPotential (S.x (k + 1)) (-S.g k + σ • S.x k) (S.x k) := rfl

/-- Whenever slacks vanish at `k` and `S.alpha k = 1`, `(x_{k+1}, x_k)` lies in
`linearApproxSet P` (valid for general `C¹` constraints). -/
theorem mem_linearApproxSet_of_slacks_zero_of_alpha_one {P : NonlinearProgram E ιEq ιIneq}
    (S : SQPIteration P) {k : ℕ} (hv : S.v k = 0) (hw : S.w k = 0) (ht : S.t k = 0)
    (hα : S.alpha k = 1) :
    WithLp.toLp 2 (S.x (k + 1), S.x k) ∈ linearApproxSet P := by
  have hdiff : S.x (k + 1) - S.x k = S.d k := by
    rw [S.x_succ k, hα, one_smul, add_sub_cancel_left]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi := (S.kkt k).2.1 i; rw [hv, hw] at hi
    simp only [Pi.zero_apply, sub_zero, add_zero] at hi
    change P.eqCon i (S.x k) + ⟪∇ (P.eqCon i) (S.x k), S.x (k + 1) - S.x k⟫_ℝ = 0
    rwa [hdiff]
  · have hj := ((S.kkt k).2.2.2.1 j).2; rw [ht] at hj
    simp only [Pi.zero_apply, add_zero] at hj
    change 0 ≤ P.ineqCon j (S.x k) + ⟪∇ (P.ineqCon j) (S.x k), S.x (k + 1) - S.x k⟫_ℝ
    rwa [hdiff]

private lemma ereal_coe_add_eq_coe_add_sub {a c : ℝ} {b : EReal}
    (h : ((a : ℝ) : EReal) + b = (c : EReal)) : b = ((c - a : ℝ) : EReal) := by
  cases b with
  | bot => simp at h
  | top =>
    rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot a)] at h; exact absurd h (EReal.top_ne_coe c)
  | coe s => rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at h; rw [EReal.coe_eq_coe_iff]; linarith

/-- Exact finite evaluation of `upperC2Potential` along `potentialTraj S σ k` when `ρ ≤ σ`,
`x_k ∈ D`, `(x_{k+1}, x_k) ∈ C̄`, and `α_k = 1`. -/
theorem upperC2Potential_traj_toReal {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (S : SQPIteration P) {σ l : ℝ} (hρσ : hobj.rho ≤ σ)
    {k : ℕ} (hxk : S.x k ∈ D)
    (hlin : WithLp.toLp 2 (S.x (k + 1), S.x k) ∈ linearApproxSet P)
    (hα : S.alpha k = 1) :
    upperC2Potential P D σ l (potentialTraj S σ k) =
      ((P.obj (S.x k) + ⟪S.g k, S.d k⟫_ℝ + ((l + σ) / 2) * ‖S.d k‖ ^ 2 : ℝ) : EReal) := by
  set z_k : E := -S.g k + σ • S.x k
  have hfy := upperC2ConvReg_fenchelConjugate_add_eq hobj.isOpen_U hobj.isConvex_U
    hobj.D_subset_U (fun z hz ↦ hobj.locallyLipschitz_obj z (hobj.U_subset_O hz))
    hobj.convexOn_reg hρσ hxk (S.g_mem k)
  rw [upperC2ConvReg_of_mem hxk] at hfy
  have hFstar := ereal_coe_add_eq_coe_add_sub hfy
  have hx_succ : S.x (k + 1) = S.x k + S.d k := by rw [S.x_succ k, hα, one_smul]
  have hdiff : S.x (k + 1) - S.x k = S.d k := by rw [hx_succ, add_sub_cancel_left]
  rw [potentialTraj_def, upperC2Potential_def]
  simp only [mkPotential_fst, mkPotential_snd_fst, mkPotential_snd_snd,
    charIndicator_of_mem hlin, add_zero]
  change _ + TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg P.obj D σ) z_k = _
  rw [hFstar, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  have hnorm_succ : ‖S.x (k + 1)‖ ^ 2 = ‖S.x k‖ ^ 2 + 2 * ⟪S.x k, S.d k⟫_ℝ + ‖S.d k‖ ^ 2 := by
    rw [hx_succ]; exact norm_add_sq_real (S.x k) (S.d k)
  have hinner1 : ⟪z_k, S.x (k + 1)⟫_ℝ = ⟪z_k, S.x k⟫_ℝ + ⟪z_k, S.d k⟫_ℝ := by
    rw [hx_succ, inner_add_right]
  have hinner2 : ⟪z_k, S.d k⟫_ℝ = -⟪S.g k, S.d k⟫_ℝ + σ * ⟪S.x k, S.d k⟫_ℝ := by
    dsimp [z_k]; rw [inner_add_left, inner_neg_left, real_inner_smul_left]
  rw [hdiff, hnorm_succ, hinner1, hinner2, real_inner_comm (S.x k) z_k]; ring


end PotentialTrajectory

/-! ### 4. Accumulation Set Properties of `Z_k` (`lem:aux-bound-1`) -/

section AccumulationSet

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- General accumulation-set lemma for any antitone potential trajectory `Z k = potentialTraj S σ k`
with `S.d k → 0`, unit steps, and linearized feasibility (`lem:aux-bound-1`). -/
theorem aux_bound_1_of_antitone [ProperSpace E]
    {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    {σ l : ℝ} (hρσ : hobj.rho ≤ σ) (hd_lim : Tendsto S.d atTop (𝓝 0))
    {k₀ : ℕ} (hα : ∀ k ≥ k₀, S.alpha k = 1)
    (hlin : ∀ k ≥ k₀, WithLp.toLp 2 (S.x (k + 1), S.x k) ∈ linearApproxSet P)
    (hbot : ∀ k ≥ k₀, upperC2Potential P D σ l (potentialTraj S σ k) ≠ ⊥)
    (htop : ∀ k ≥ k₀, upperC2Potential P D σ l (potentialTraj S σ k) ≠ ⊤)
    (hanti : ∀ k ≥ k₀, (upperC2Potential P D σ l (potentialTraj S σ (k + 1))).toReal ≤
      (upperC2Potential P D σ l (potentialTraj S σ k)).toReal) :
    let L := upperC2Potential P D σ l
    let Z := potentialTraj S σ
    let U := {zBar : PotentialSpace E | MapClusterPt zBar atTop Z}
    U.Nonempty ∧ IsCompact U ∧
      Tendsto (fun k ↦ Metric.infDist (Z k) U) atTop (𝓝 0) ∧
      (∃ L_bar : ℝ, Tendsto (fun k ↦ (L (Z k)).toReal) atTop (𝓝 L_bar) ∧
        (∀ k ≥ k₀, L_bar ≤ (L (Z k)).toReal) ∧
        (∀ zBar ∈ U, L zBar = (L_bar : EReal))) ∧
      (∀ c_L : ℝ,
        (∀ k ≥ k₀, ∃ ξ ∈ limitingSubdiff L (Z k), ‖ξ‖ ≤ c_L * ‖S.d k‖) →
        ∀ zBar ∈ U, (0 : PotentialSpace E →L[ℝ] ℝ) ∈ limitingSubdiff L zBar) := by
  let L := upperC2Potential P D σ l
  let Z := potentialTraj S σ
  let U : Set (PotentialSpace E) := {zBar | MapClusterPt zBar atTop Z}
  obtain ⟨K_g, _, hK_g⟩ := hobj.exists_subgradient_bound
  let e₁ := WithLp.prodContinuousLinearEquiv 2 ℝ E (WithLp 2 (E × E))
  let e₂ := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  let embed : E × E × E → PotentialSpace E := fun p ↦ mkPotential p.1 (-p.2.2 + σ • p.2.1) p.2.1
  have hembed_cont : Continuous embed :=
    e₁.symm.continuous.comp (continuous_fst.prodMk (e₂.symm.continuous.comp
      (((continuous_snd.comp continuous_snd).neg.add
        (continuous_const.smul (continuous_fst.comp continuous_snd))).prodMk
        (continuous_fst.comp continuous_snd))))
  let K_Z : Set (PotentialSpace E) := embed '' (D ×ˢ (D ×ˢ Metric.closedBall (0 : E) K_g))
  have hK_Z_comp : IsCompact K_Z :=
    (hobj.isCompact_D.prod (hobj.isCompact_D.prod (isCompact_closedBall 0 K_g))).image hembed_cont
  have hZ_mem : ∀ k, Z k ∈ K_Z := fun k ↦
    ⟨(S.x (k + 1), S.x k, S.g k), ⟨hb.x_mem (k + 1), hb.x_mem k, by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hK_g (S.x k) (hb.x_mem k) (S.g k) (S.g_mem k)⟩, rfl⟩
  have hU_ne : U.Nonempty := by
    obtain ⟨z₀, _, φ, hφ_strict, hz_lim⟩ := hK_Z_comp.isSeqCompact hZ_mem
    exact ⟨z₀, mapClusterPt_of_tendsto_strictMono hφ_strict hz_lim⟩
  have hU_closed : IsClosed U := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨V, hV, W, hW, hVW⟩ := by
      have hnot : ¬ ClusterPt z (Filter.map Z atTop) := hz
      rw [clusterPt_iff_nonempty] at hnot; push Not at hnot; exact hnot
    obtain ⟨N, hN⟩ := eventually_atTop.1 hW
    refine ⟨interior V, fun w hw hwU ↦ ?_, isOpen_interior, mem_interior_iff_mem_nhds.2 hV⟩
    obtain ⟨_, hy1, k, hk, rfl⟩ := (clusterPt_iff_nonempty.1 hwU)
      (isOpen_interior.mem_nhds hw)
      (Filter.mem_map.2 (mem_of_superset (Ici_mem_atTop N) (Set.subset_preimage_image Z _)))
    exact Set.notMem_empty (Z k) (hVW ▸ ⟨interior_subset hy1, hN k hk⟩)
  have hU_comp : IsCompact U := hK_Z_comp.of_isClosed_subset hU_closed fun _ hz ↦ by
    obtain ⟨φ, _, hz_lim⟩ := hz.tendsto_subseq
    exact hK_Z_comp.isClosed.mem_of_tendsto hz_lim (Eventually.of_forall fun n ↦ hZ_mem (φ n))
  have hinfDist_lim : Tendsto (fun k ↦ Metric.infDist (Z k) U) atTop (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hex : ∀ N : ℕ, ∃ k ≥ N, ε ≤ Metric.infDist (Z k) U := fun N ↦ by
      obtain ⟨k, hk, hge⟩ := hfreq N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hge; exact ⟨k, hk, hge⟩
    choose step hstep_ge hstep_val using hex
    let φ : ℕ → ℕ := Nat.rec (step 0) (fun _ prev ↦ step (prev + 1))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (hstep_ge (φ n + 1))
    have hφ_ge : ∀ n, ε ≤ Metric.infDist (Z (φ n)) U := fun n ↦ by
      cases n with | zero => exact hstep_val 0 | succ m => exact hstep_val (φ m + 1)
    obtain ⟨zBar, _, ψ, hψ_strict, hz_lim⟩ := hK_Z_comp.isSeqCompact (fun n ↦ hZ_mem (φ n))
    have hzBar_U : zBar ∈ U :=
      mapClusterPt_of_tendsto_strictMono (hφ_strict.comp hψ_strict) hz_lim
    have hdist_lim : Tendsto (fun n ↦ Metric.infDist (Z (φ (ψ n))) U) atTop (𝓝 0) := by
      have h := (Metric.continuous_infDist_pt U).continuousAt.tendsto.comp hz_lim
      rwa [Metric.infDist_zero_of_mem hzBar_U] at h
    linarith [ge_of_tendsto hdist_lim (Eventually.of_forall fun n ↦ hφ_ge (ψ n))]
  obtain ⟨x_min, _, hx_min⟩ := hobj.isCompact_D.exists_isMinOn hobj.nonempty_D fun x hx ↦
    (hobj.locallyLipschitz_obj x (hobj.D_subset_O hx)).continuousAt.continuousWithinAt
  obtain ⟨R_D, hR_D⟩ := hobj.isCompact_D.isBounded.subset_closedBall (0 : E)
  have hnorm_D : ∀ x ∈ D, ‖x‖ ≤ R_D := fun x hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR_D hx
  let M_lb : ℝ := P.obj x_min - |l / 2| * (2 * R_D) ^ 2
  have hL_lb : ∀ k ≥ k₀, M_lb ≤ (L (Z k)).toReal := fun k hk ↦ by
    have hreal : P.obj (S.x (k + 1)) + (l / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 ≤ (L (Z k)).toReal := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (htop k hk) (hbot k hk)]
      exact upperC2Potential_ge P (hb.x_mem (k + 1)) (hlin k hk)
    have hf_le : P.obj x_min ≤ P.obj (S.x (k + 1)) := hx_min (hb.x_mem (k + 1))
    have hdiff_bd : ‖S.x (k + 1) - S.x k‖ ≤ 2 * R_D :=
      (norm_sub_le _ _).trans (by linarith [hnorm_D _ (hb.x_mem (k + 1)), hnorm_D _ (hb.x_mem k)])
    have h1 : |(l / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2| ≤ |l / 2| * (2 * R_D) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖S.x (k + 1) - S.x k‖)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff_bd 2) (abs_nonneg _)
    dsimp [M_lb]; linarith [(abs_le.1 h1).1]
  let a : ℕ → ℝ := fun j ↦ (L (Z (k₀ + j))).toReal
  have ha_anti : Antitone a := antitone_nat_of_succ_le fun j ↦ by
    simpa [a, Nat.add_assoc] using hanti (k₀ + j) (Nat.le_add_right k₀ j)
  have ha_bdd : BddBelow (Set.range a) :=
    ⟨M_lb, by rintro _ ⟨j, rfl⟩; exact hL_lb _ (Nat.le_add_right k₀ j)⟩
  let L_bar : ℝ := ⨅ j, a j
  have hL_lim : Tendsto (fun k ↦ (L (Z k)).toReal) atTop (𝓝 L_bar) := by
    rw [← tendsto_add_atTop_iff_nat k₀,
      show (fun j ↦ (L (Z (j + k₀))).toReal) = a from funext fun j ↦ by simp [a, add_comm]]
    exact tendsto_atTop_ciInf ha_anti ha_bdd
  have hL_ge : ∀ k ≥ k₀, L_bar ≤ (L (Z k)).toReal := fun k hk ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk; exact ciInf_le ha_bdd j
  have hfst : Continuous (fun z : PotentialSpace E ↦ z.fst) := continuous_fst.comp e₁.continuous
  have hsnd₂ : Continuous (fun z : PotentialSpace E ↦ z.snd.snd) :=
    (continuous_snd.comp e₂.continuous).comp (continuous_snd.comp e₁.continuous)
  have hL_const : ∀ zBar ∈ U, L zBar = (L_bar : EReal) := fun zBar hzBar ↦ by
    obtain ⟨φ₀, hφ₀_strict, hz_lim⟩ := hzBar.tendsto_subseq
    let φ : ℕ → ℕ := fun n ↦ φ₀ (n + k₀)
    have hφ_strict : StrictMono φ := hφ₀_strict.comp (strictMono_nat_of_lt_succ fun _ ↦ by omega)
    have hz_φ := hz_lim.comp (tendsto_add_atTop_nat k₀)
    have hφ_ge : ∀ n, k₀ ≤ φ n := fun n ↦ (Nat.le_add_left k₀ n).trans (hφ₀_strict.id_le (n + k₀))
    have hx_φ : Tendsto (fun n ↦ S.x (φ n)) atTop (𝓝 zBar.snd.snd) :=
      (hsnd₂.tendsto zBar).comp hz_φ
    have hdiff_φ : Tendsto (fun n ↦ (Z (φ n)).fst - (Z (φ n)).snd.snd) atTop
        (𝓝 (zBar.fst - zBar.snd.snd)) :=
      ((hfst.tendsto zBar).comp hz_φ).sub ((hsnd₂.tendsto zBar).comp hz_φ)
    have hdiff_d : (fun n ↦ (Z (φ n)).fst - (Z (φ n)).snd.snd) = fun n ↦ S.d (φ n) :=
      funext fun n ↦ by
        change S.x (φ n + 1) - S.x (φ n) = S.d (φ n)
        rw [S.x_succ (φ n), hα (φ n) (hφ_ge n), one_smul, add_sub_cancel_left]
    have hfst_eq : zBar.fst = zBar.snd.snd := sub_eq_zero.1 <|
      tendsto_nhds_unique (hdiff_φ.congr (congr_fun hdiff_d)) (hd_lim.comp hφ_strict.tendsto_atTop)
    have hz_D : zBar.fst ∈ D := hfst_eq ▸ hobj.isCompact_D.isClosed.mem_of_tendsto hx_φ
      (Eventually.of_forall fun n ↦ hb.x_mem (φ n))
    have hz_lin : WithLp.toLp 2 (zBar.fst, zBar.snd.snd) ∈ linearApproxSet P :=
      (isClosed_linearApproxSet hc.eqCon_c1 hc.ineqCon_c1).mem_of_tendsto
        ((e₂.symm.continuous.comp (hfst.prodMk hsnd₂) |>.tendsto zBar).comp hz_φ)
        (Eventually.of_forall fun n ↦ hlin (φ n) (hφ_ge n))
    have hL_eval : Tendsto (fun n ↦ (L (Z (φ n))).toReal) atTop (𝓝 (P.obj zBar.snd.snd)) := by
      have hcongr : (fun n ↦ (L (Z (φ n))).toReal) = fun n ↦
          P.obj (S.x (φ n)) + ⟪S.g (φ n), S.d (φ n)⟫_ℝ + ((l + σ) / 2) * ‖S.d (φ n)‖ ^ 2 :=
        funext fun n ↦ by
          dsimp only [L, Z]
          rw [upperC2Potential_traj_toReal hobj S (l := l) hρσ (hb.x_mem (φ n))
            (hlin (φ n) (hφ_ge n)) (hα (φ n) (hφ_ge n)), EReal.toReal_coe]
      rw [hcongr]
      have hf_lim : Tendsto (fun n ↦ P.obj (S.x (φ n))) atTop (𝓝 (P.obj zBar.snd.snd)) :=
        (hobj.locallyLipschitz_obj zBar.snd.snd
          (hobj.D_subset_O (hfst_eq ▸ hz_D))).continuousAt.tendsto.comp hx_φ
      have hgd_bd : ∀ n, ‖⟪S.g (φ n), S.d (φ n)⟫_ℝ‖ ≤ K_g * ‖S.d (φ n)‖ := fun n ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (hK_g _ (hb.x_mem (φ n)) _ (S.g_mem (φ n))) (norm_nonneg _))
      have hgd_lim : Tendsto (fun n ↦ ⟪S.g (φ n), S.d (φ n)⟫_ℝ) atTop (𝓝 0) :=
        squeeze_zero_norm hgd_bd
          (by simpa using (tendsto_zero_iff_norm_tendsto_zero.1
            (hd_lim.comp hφ_strict.tendsto_atTop)).const_mul K_g)
      have hsq_lim : Tendsto (fun n ↦ ((l + σ) / 2) * ‖S.d (φ n)‖ ^ 2) atTop (𝓝 0) := by
        simpa using ((tendsto_zero_iff_norm_tendsto_zero.1
          (hd_lim.comp hφ_strict.tendsto_atTop)).pow 2).const_mul ((l + σ) / 2)
      simpa using (hf_lim.add hgd_lim).add hsq_lim
    have hLbar_eq := tendsto_nhds_unique (hL_lim.comp hφ_strict.tendsto_atTop) hL_eval
    have hle_z : (L_bar : EReal) ≤ L zBar := by
      have hge := upperC2Potential_ge P (σ := σ) (l := l) (y := zBar.snd.fst) hz_D hz_lin
      have hmk : mkPotential zBar.fst zBar.snd.fst zBar.snd.snd = zBar := rfl
      rwa [hmk, hfst_eq, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero, ← hLbar_eq] at hge
    have hz_le : L zBar ≤ (L_bar : EReal) := by
      by_contra! hlt
      have hlsc := lowerSemicontinuous_upperC2Potential P D hobj.nonempty_D σ l
        hc.eqCon_c1 hc.ineqCon_c1
      obtain ⟨y, hy1, hy2⟩ := EReal.exists_between_coe_real hlt
      obtain ⟨n, hn1, hn2⟩ := ((hz_φ.eventually ((hlsc.isOpen_preimage y).mem_nhds hy2)).and
        ((hL_lim.comp hφ_strict.tendsto_atTop).eventually
          (Iio_mem_nhds (EReal.coe_lt_coe_iff.1 hy1)))).exists
      have hn1' : (y : EReal) < ((L (Z (φ n))).toReal : EReal) := by
        rwa [EReal.coe_toReal (htop (φ n) (hφ_ge n)) (hbot (φ n) (hφ_ge n))]
      have hn2' : (L (Z (φ n))).toReal < y := hn2
      linarith [EReal.coe_lt_coe_iff.1 hn1', hn2']
    exact le_antisymm hz_le hle_z
  have hzero_mem : ∀ c_L : ℝ,
      (∀ k ≥ k₀, ∃ ξ ∈ limitingSubdiff L (Z k), ‖ξ‖ ≤ c_L * ‖S.d k‖) →
      ∀ zBar ∈ U, (0 : PotentialSpace E →L[ℝ] ℝ) ∈ limitingSubdiff L zBar := by
    intro c_L hsub zBar hzBar
    obtain ⟨φ₀, hφ₀_strict, hz_lim⟩ := hzBar.tendsto_subseq
    let φ : ℕ → ℕ := fun n ↦ φ₀ (n + k₀)
    have hφ_strict : StrictMono φ := hφ₀_strict.comp (strictMono_nat_of_lt_succ fun _ ↦ by omega)
    have hφ_ge : ∀ n, k₀ ≤ φ n := fun n ↦ (Nat.le_add_left k₀ n).trans (hφ₀_strict.id_le (n + k₀))
    choose ξ hξ_mem hξ_norm using fun n ↦ hsub (φ n) (hφ_ge n)
    have hξ_lim : Tendsto ξ atTop (𝓝 (0 : PotentialSpace E →L[ℝ] ℝ)) :=
      squeeze_zero_norm hξ_norm
        (by simpa using (tendsto_zero_iff_norm_tendsto_zero.1
          (hd_lim.comp hφ_strict.tendsto_atTop)).const_mul c_L)
    have hz_eq := hL_const zBar hzBar
    have hval_lim : Tendsto (fun n ↦ (L (Z (φ n))).toReal) atTop (𝓝 (L zBar).toReal) := by
      rw [hz_eq, EReal.toReal_coe]; exact hL_lim.comp hφ_strict.tendsto_atTop
    exact mem_limitingSubdiff_of_tendsto (hz_eq ▸ EReal.coe_ne_bot _)
      (hz_eq ▸ EReal.coe_ne_top _) hξ_mem (hz_lim.comp (tendsto_add_atTop_nat k₀)) hval_lim hξ_lim
  exact ⟨hU_ne, hU_comp, hinfDist_lim, ⟨L_bar, hL_lim, hL_ge, hL_const⟩, hzero_mem⟩


end AccumulationSet

/-! ### 5. Relative Limiting Subgradient Bound (`lem:lag-subgradient-1`) -/

section SubgradientHelpers

private noncomputable def swapPotentialEquiv (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : PotentialSpace E ≃L[ℝ] E × WithLp 2 (E × E) :=
  let e₁ := WithLp.prodContinuousLinearEquiv 2 ℝ E (WithLp 2 (E × E))
  let e₂ := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  { toFun := fun z ↦ (z.snd.fst, WithLp.toLp 2 (z.fst, z.snd.snd))
    invFun := fun p ↦ mkPotential p.2.fst p.1 p.2.snd
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    continuous_toFun := ((continuous_fst.comp e₂.continuous).comp
      (continuous_snd.comp e₁.continuous)).prodMk (e₂.symm.continuous.comp
      ((continuous_fst.comp e₁.continuous).prodMk ((continuous_snd.comp e₂.continuous).comp
        (continuous_snd.comp e₁.continuous))))
    continuous_invFun := e₁.symm.continuous.comp ((continuous_fst.comp
      (e₂.continuous.comp continuous_snd)).prodMk (e₂.symm.continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp (e₂.continuous.comp continuous_snd))))) }

private noncomputable def toDualSymmCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : StrongDual ℝ E →L[ℝ] E :=
  { toFun := (InnerProductSpace.toDual ℝ E).symm, map_add' := map_add _,
    map_smul' := fun _ _ ↦ by simp, cont := (InnerProductSpace.toDual ℝ E).symm.continuous }

private noncomputable def lpFst (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (E × E) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap

private noncomputable def lpSnd (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (E × E) →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap

private noncomputable def potFst (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    PotentialSpace E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E (WithLp 2 (E × E))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E (WithLp 2 (E × E))).toContinuousLinearMap

private noncomputable def potSnd1 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    PotentialSpace E →L[ℝ] E :=
  (lpFst E).comp ((ContinuousLinearMap.snd ℝ E (WithLp 2 (E × E))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E (WithLp 2 (E × E))).toContinuousLinearMap)

private noncomputable def potSnd2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    PotentialSpace E →L[ℝ] E :=
  (lpSnd E).comp ((ContinuousLinearMap.snd ℝ E (WithLp 2 (E × E))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E (WithLp 2 (E × E))).toContinuousLinearMap)

private noncomputable def linConHess {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : E → ℝ) (x : E) : E →L[ℝ] E :=
  (toDualSymmCLM E).comp (fderiv ℝ (fderiv ℝ c) x)

private noncomputable def linConFDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : E → ℝ) (x d : E) : WithLp 2 (E × E) →L[ℝ] ℝ :=
  (innerSL ℝ (∇ c x)).comp (lpFst E) + (innerSL ℝ d).comp ((linConHess c x).comp (lpSnd E))

end SubgradientHelpers

section SubgradientBound

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

private lemma ereal_coe_add_add_comm {a : ℝ} {b c : EReal} (hb : b ≠ ⊥) (hc : c ≠ ⊥) :
    ((a : ℝ) : EReal) + b + c = (b + c) + ((a : ℝ) : EReal) := by
  cases b <;> cases c <;>
    simp_all [EReal.coe_ne_bot, EReal.add_top_of_ne_bot, ← EReal.coe_add, add_comm, add_left_comm]

private lemma abs_add5_le (a b c d e : ℝ) :
    |a + b + (c + d + e)| ≤ |a| + |b| + (|c| + |d| + |e|) :=
  (abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))

private lemma hasFDerivAt_linearApproxCon {c : E → ℝ} (hc : ContDiff ℝ 2 c)
    (p₀ : WithLp 2 (E × E)) :
    HasFDerivAt (fun p : WithLp 2 (E × E) ↦ linearApproxCon c p.fst p.snd)
      (linConFDeriv c p₀.snd (p₀.fst - p₀.snd)) p₀ := by
  have hgrad : HasFDerivAt (fun w : E ↦ ∇ c w) (linConHess c p₀.snd) p₀.snd :=
    (toDualSymmCLM E).hasFDerivAt.comp p₀.snd
      (((hc.fderiv_right (by norm_num)).differentiable one_ne_zero p₀.snd).hasFDerivAt)
  have hc_fd : HasFDerivAt (fun p : WithLp 2 (E × E) ↦ c p.snd)
      ((innerSL ℝ (∇ c p₀.snd)).comp (lpSnd E)) p₀ := by
    have hinner : fderiv ℝ c p₀.snd = innerSL ℝ (∇ c p₀.snd) := by
      ext v; change fderiv ℝ c p₀.snd v = (InnerProductSpace.toDual ℝ E) (∇ c p₀.snd) v
      rw [gradient, LinearIsometryEquiv.apply_symm_apply]
    exact (hinner ▸ (hc.differentiable (by norm_num) p₀.snd).hasFDerivAt).comp p₀
      (lpSnd E).hasFDerivAt
  refine (hc_fd.add ((hgrad.comp p₀ (lpSnd E).hasFDerivAt).inner ℝ
    ((lpFst E).hasFDerivAt.sub (lpSnd E).hasFDerivAt))).congr_fderiv ?_
  ext h; simp only [linConFDeriv, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, innerSL_apply_apply]
  change ⟪∇ c p₀.snd, lpSnd E h⟫_ℝ + (⟪∇ c p₀.snd, lpFst E h - lpSnd E h⟫_ℝ +
      ⟪linConHess c p₀.snd (lpSnd E h), p₀.fst - p₀.snd⟫_ℝ) = _
  rw [inner_sub_right, real_inner_comm (linConHess c p₀.snd (lpSnd E h))]; ring

private lemma abs_sum_linHess_inner_le {ι : Type*} [Fintype ι] {c : ι → E → ℝ}
    {lam : ι → ℝ} {x d w : E} {M_lam M_2 : ℝ} (hlam : ∀ i, |lam i| ≤ max M_lam 0)
    (h2 : ∀ i, ‖fderiv ℝ (fderiv ℝ (c i)) x‖ ≤ M_2) :
    |∑ i : ι, (-lam i) * ⟪d, linConHess (c i) x w⟫_ℝ| ≤
      (Fintype.card ι : ℝ) * max M_lam 0 * max M_2 0 * ‖d‖ * ‖w‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : ι, |(-lam i) * ⟪d, linConHess (c i) x w⟫_ℝ|
      ≤ ∑ _i : ι, max M_lam 0 * max M_2 0 * ‖d‖ * ‖w‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_neg]
        have hLw : ‖linConHess (c i) x w‖ ≤ max M_2 0 * ‖w‖ := by
          change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ (c i)) x w)‖ ≤ _
          rw [LinearIsometryEquiv.norm_map]
          exact (fderiv ℝ (fderiv ℝ (c i)) x).le_opNorm w |>.trans
            (mul_le_mul_of_nonneg_right ((h2 i).trans (le_max_left _ _)) (norm_nonneg w))
        have h1 := (abs_real_inner_le_norm d _).trans
          (mul_le_mul_of_nonneg_left hLw (norm_nonneg d))
        exact (mul_le_mul (hlam i) h1 (abs_nonneg _) (le_max_right _ _)).trans_eq (by ring)
    _ = (Fintype.card ι : ℝ) * max M_lam 0 * max M_2 0 * ‖d‖ * ‖w‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- General limiting-subgradient bound for `upperC2Potential` at `potentialTraj S σ k` for
arbitrary `ContDiff ℝ 2` constraints (`lem:lag-subgradient-1` generalized to Section 5.2). -/
theorem lag_subgradient_general {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    (hEq2 : ∀ i : ιEq, ContDiff ℝ 2 (P.eqCon i))
    (hIneq2 : ∀ j : ιIneq, ContDiff ℝ 2 (P.ineqCon j)) {σ l M_lam M_2 : ℝ} (hρσ : hobj.rho ≤ σ)
    (hM2_eq : ∀ i : ιEq, ∀ x ∈ D, ‖fderiv ℝ (fderiv ℝ (P.eqCon i)) x‖ ≤ M_2)
    (hM2_ineq : ∀ j : ιIneq, ∀ x ∈ D, ‖fderiv ℝ (fderiv ℝ (P.ineqCon j)) x‖ ≤ M_2) :
    ∃ c_L > (0 : ℝ), ∀ k : ℕ,
      S.v k = 0 → S.w k = 0 → S.t k = 0 → S.alpha k = 1 →
      multSupNorm (S.lamEq k) (S.lamIneq k) ≤ M_lam →
      ∃ ξ ∈ limitingSubdiff (upperC2Potential P D σ l) (potentialTraj S σ k),
        ‖ξ‖ ≤ c_L * ‖S.d k‖ := by
  let c_L : ℝ := hb.M_B + |σ + l| + 1 + |l| +
    ((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * max M_lam 0 * max M_2 0
  have hc_L_pos : 0 < c_L := by
    have h1 := hb.M_B_nonneg
    have h2 : 0 ≤ ((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * max M_lam 0 * max M_2 0 := by
      positivity
    linarith [abs_nonneg (σ + l), abs_nonneg l]
  refine ⟨c_L, hc_L_pos, fun k hvk hwk htk hαk hlamk ↦ ?_⟩
  let z := potentialTraj S σ k
  let p₁ := potFst E; let p₂ := potSnd1 E; let p₃ := potSnd2 E
  let q : PotentialSpace E → ℝ := fun w ↦
    -⟪p₂ w, p₁ w⟫_ℝ + (σ / 2) * ⟪p₁ w, p₁ w⟫_ℝ + (l / 2) * ⟪p₁ w - p₃ w, p₁ w - p₃ w⟫_ℝ
  have hq_cd : ContDiffAt ℝ 1 q z :=
    (((p₂.contDiff.inner ℝ p₁.contDiff).neg.add
      (contDiff_const.mul (p₁.contDiff.inner ℝ p₁.contDiff))).add
      (contDiff_const.mul ((p₁ - p₃).contDiff.inner ℝ (p₁ - p₃).contDiff))).contDiffAt
  have hq_fd : HasFDerivAt q
      ((innerSL ℝ (-z.snd.fst + σ • z.fst + l • (z.fst - z.snd.snd))).comp p₁ +
        (innerSL ℝ (-z.fst)).comp p₂ + (innerSL ℝ (-l • (z.fst - z.snd.snd))).comp p₃) z := by
    refine ((((p₂.hasFDerivAt.inner ℝ p₁.hasFDerivAt).neg.add
      ((p₁.hasFDerivAt.inner ℝ p₁.hasFDerivAt).const_mul (σ / 2))).add
      (((p₁.hasFDerivAt.sub p₃.hasFDerivAt).inner ℝ
        (p₁.hasFDerivAt.sub p₃.hasFDerivAt)).const_mul (l / 2)))).congr_fderiv ?_
    ext v; have hp1 : p₁ z = z.fst := rfl; have hp2 : p₂ z = z.snd.fst := rfl
    simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul,
      hp1, hp2, show (⇑p₁ - ⇑p₃) z = z.fst - z.snd.snd from rfl]
    simp only [inner_add_right, inner_neg_right, real_inner_smul_right, inner_sub_left,
      inner_sub_right, real_inner_comm (p₁ v), real_inner_comm (p₂ v), real_inner_comm (p₃ v)]
    ring
  let φ₀ : PotentialSpace E → EReal := fun w ↦
    TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg P.obj D σ) w.snd.fst +
      charIndicator (linearApproxSet P) (WithLp.toLp 2 (w.fst, w.snd.snd))
  have hL_eq : upperC2Potential P D σ l = fun w ↦ φ₀ w + (q w : EReal) := by
    ext w
    rw [upperC2Potential_def, show (-⟪w.snd.fst, w.fst⟫_ℝ + (σ / 2) * ‖w.fst‖ ^ 2 +
        (l / 2) * ‖w.fst - w.snd.snd‖ ^ 2) = q w by simp only [q, real_inner_self_eq_norm_sq]; rfl]
    exact ereal_coe_add_add_comm (TauCeti.fenchelConjugate_ne_bot (innerₗ E)
      (by rw [upperC2ConvReg_of_mem hobj.nonempty_D.some_mem]; exact EReal.coe_ne_top _) _)
      (charIndicator_ne_bot _ _)
  let ξ₁ : E →L[ℝ] ℝ := innerSL ℝ (S.x k)
  have hξ₁_mem : ξ₁ ∈ limitingSubdiff
      (TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg P.obj D σ)) z.snd.fst := by
    change InnerProductSpace.toDual ℝ E (S.x k) ∈ limitingSubdiff _ (-S.g k + σ • S.x k)
    rw [toDual_mem_limitingSubdiff_iff_mem_subdifferential
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) _)]
    have hmem_F := neg_add_smul_mem_subdifferential_upperC2ConvReg hobj.isOpen_U hobj.isConvex_U
      hobj.D_subset_U (fun u hu ↦ hobj.locallyLipschitz_obj u (hobj.U_subset_O hu))
      hobj.convexOn_reg hρσ (hb.x_mem k) (S.g_mem k)
    have hflip : (innerₗ E).flip = innerₗ E := by ext u v; exact real_inner_comm u v
    simpa [hflip] using
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ E) hmem_F
  let p₀ : WithLp 2 (E × E) := WithLp.toLp 2 (S.x (k + 1), S.x k)
  have hp₀_mem := mem_linearApproxSet_of_slacks_zero_of_alpha_one S hvk hwk htk hαk
  have hp₀_diff : p₀.fst - p₀.snd = S.d k := by
    change S.x (k + 1) - S.x k = S.d k; rw [S.x_succ k, hαk, one_smul, add_sub_cancel_left]
  let ξ₂ : WithLp 2 (E × E) →L[ℝ] ℝ :=
    (∑ i : ιEq, (-S.lamEq k i) • linConFDeriv (P.eqCon i) (S.x k) (S.d k)) +
      (∑ j : ιIneq, (-S.lamIneq k j) • linConFDeriv (P.ineqCon j) (S.x k) (S.d k))
  let φ_lin : WithLp 2 (E × E) → ℝ := fun p ↦
    (∑ i : ιEq, (-S.lamEq k i) * linearApproxCon (P.eqCon i) p.fst p.snd) +
      (∑ j : ιIneq, (-S.lamIneq k j) * linearApproxCon (P.ineqCon j) p.fst p.snd)
  have hφ_lin_fd : HasFDerivAt φ_lin ξ₂ p₀ := by
    refine ((HasFDerivAt.fun_sum fun i _ ↦
        (hasFDerivAt_linearApproxCon (hEq2 i) p₀).const_mul (-S.lamEq k i)).add
      (HasFDerivAt.fun_sum fun j _ ↦
        (hasFDerivAt_linearApproxCon (hIneq2 j) p₀).const_mul (-S.lamIneq k j))).congr_fderiv ?_
    ext h; simp only [ξ₂, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [hp₀_diff]; rfl
  have hφ_lin_p₀ : φ_lin p₀ = 0 := by
    have hs1 : ∑ i : ιEq, (-S.lamEq k i) * linearApproxCon (P.eqCon i) p₀.fst p₀.snd = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [(mem_linearApproxSet_iff.1 hp₀_mem).1 i, mul_zero]
    have hs2 : ∑ j : ιIneq, (-S.lamIneq k j) * linearApproxCon (P.ineqCon j) p₀.fst p₀.snd = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hc := (S.kkt k).2.2.1 j; rw [htk] at hc
        rw [linearApproxCon_apply, hp₀_diff, show p₀.snd = S.x k from rfl]
        have hc' : S.lamIneq k j * (P.ineqCon j (S.x k) + ⟪∇ (P.ineqCon j) (S.x k), S.d k⟫_ℝ) =
          0 := by simpa using hc
        linarith
    change _ + _ = 0; rw [hs1, hs2, add_zero]
  have hmin_lin : IsLocalMinOn (fun p ↦ -φ_lin p) (linearApproxSet P) p₀ :=
    eventually_nhdsWithin_of_forall fun p hp ↦ by
      change -φ_lin p₀ ≤ -φ_lin p; rw [hφ_lin_p₀, neg_zero, neg_nonneg]
      exact add_nonpos
        (Finset.sum_eq_zero fun i _ ↦ by rw [(mem_linearApproxSet_iff.1 hp).1 i, mul_zero]).le
        (Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.2 ((S.kkt k).2.2.2.1 j).1) ((mem_linearApproxSet_iff.1 hp).2 j))
  have hξ₂_mem : ξ₂ ∈ limitingSubdiff (charIndicator (linearApproxSet P)) p₀ := by
    rw [mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hp₀_mem]
    exact frechetNormalCone_subset_limitingNormalCone _ _ <| by
      simpa only [neg_neg] using
        neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hp₀_mem hmin_lin hφ_lin_fd.neg
  let eSwap := swapPotentialEquiv E
  let ξ₀ : PotentialSpace E →L[ℝ] ℝ :=
    (ξ₁.comp (ContinuousLinearMap.fst ℝ E (WithLp 2 (E × E))) +
      ξ₂.comp (ContinuousLinearMap.snd ℝ E (WithLp 2 (E × E)))).comp
        (eSwap : PotentialSpace E →L[ℝ] _)
  let ξ := ξ₀ + fderiv ℝ q z
  have hξ_mem : ξ ∈ limitingSubdiff (upperC2Potential P D σ l) z := by
    rw [hL_eq, mem_limitingSubdiff_add_coe_iff_of_contDiffAt hq_cd,
      show ξ - fderiv ℝ q z = ξ₀ from add_sub_cancel_right _ _]
    exact (mem_limitingSubdiff_comp_continuousLinearEquiv eSwap).2
      (mem_limitingSubdiff_add_prod hξ₁_mem hξ₂_mem)
  have hξ_apply : ∀ v : PotentialSpace E,
      ξ v = ⟪-S.B k (S.d k) + (σ + l) • S.d k, p₁ v⟫_ℝ + ⟪-S.d k, p₂ v⟫_ℝ +
        (⟪-l • S.d k, p₃ v⟫_ℝ +
          (∑ i : ιEq, (-S.lamEq k i) * ⟪S.d k, linConHess (P.eqCon i) (S.x k) (p₃ v)⟫_ℝ) +
          (∑ j : ιIneq,
            (-S.lamIneq k j) * ⟪S.d k, linConHess (P.ineqCon j) (S.x k) (p₃ v)⟫_ℝ)) := fun v ↦ by
    have hzx : z.fst = S.x k + S.d k := by change S.x (k + 1) = _; rw [S.x_succ k, hαk, one_smul]
    have hzd : z.fst - z.snd.snd = S.d k := by rw [hzx]; exact add_sub_cancel_left (S.x k) (S.d k)
    have hstat : S.g k - (∑ i, S.lamEq k i • ∇ (P.eqCon i) (S.x k)) -
        (∑ j, S.lamIneq k j • ∇ (P.ineqCon j) (S.x k)) = -S.B k (S.d k) :=
      eq_neg_of_add_eq_zero_left (by rw [← (S.kkt k).1]; abel)
    have hq_val : fderiv ℝ q z v =
        ⟪S.g k + (σ + l) • S.d k, p₁ v⟫_ℝ + ⟪-(S.x k + S.d k), p₂ v⟫_ℝ +
          ⟪-l • S.d k, p₃ v⟫_ℝ := by
      have hfst_vec : -z.snd.fst + σ • z.fst + l • (z.fst - z.snd.snd) =
          S.g k + (σ + l) • S.d k := by
        have hzy : z.snd.fst = -S.g k + σ • S.x k := rfl; rw [hzy, hzd, hzx]; module
      rw [hq_fd.fderiv]; simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [hfst_vec, hzd, hzx]
    have hξ0_val : ξ₀ v = ⟪S.x k, p₂ v⟫_ℝ +
        ((∑ i : ιEq, (-S.lamEq k i) *
          (⟪∇ (P.eqCon i) (S.x k), p₁ v⟫_ℝ + ⟪S.d k, linConHess (P.eqCon i) (S.x k) (p₃ v)⟫_ℝ)) +
        (∑ j : ιIneq, (-S.lamIneq k j) * (⟪∇ (P.ineqCon j) (S.x k), p₁ v⟫_ℝ +
            ⟪S.d k, linConHess (P.ineqCon j) (S.x k) (p₃ v)⟫_ℝ))) := by
      change ξ₁ (eSwap v).1 + ξ₂ (eSwap v).2 = _
      simp only [ξ₁, ξ₂, linConFDeriv, add_apply, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]; rfl
    have hinner_stat : ⟪S.g k + (σ + l) • S.d k, p₁ v⟫_ℝ +
          (∑ i : ιEq, (-S.lamEq k i) * ⟪∇ (P.eqCon i) (S.x k), p₁ v⟫_ℝ) +
          (∑ j : ιIneq, (-S.lamIneq k j) * ⟪∇ (P.ineqCon j) (S.x k), p₁ v⟫_ℝ) =
        ⟪-S.B k (S.d k) + (σ + l) • S.d k, p₁ v⟫_ℝ := by
      rw [show -S.B k (S.d k) + (σ + l) • S.d k = (S.g k + (σ + l) • S.d k) -
          (∑ i, S.lamEq k i • ∇ (P.eqCon i) (S.x k)) -
            (∑ j, S.lamIneq k j • ∇ (P.ineqCon j) (S.x k)) by rw [← hstat]; abel,
        inner_sub_left, inner_sub_left, sum_inner, sum_inner]
      simp only [real_inner_smul_left, neg_mul, Finset.sum_neg_distrib]; ring
    have hinner_y : ⟪S.x k, p₂ v⟫_ℝ + ⟪-(S.x k + S.d k), p₂ v⟫_ℝ = ⟪-S.d k, p₂ v⟫_ℝ := by
      rw [← inner_add_left]; congr 1; abel
    change ξ₀ v + fderiv ℝ q z v = _; rw [hξ0_val, hq_val]
    simp only [mul_add, Finset.sum_add_distrib]; linarith
  have hnorm_le : ‖ξ‖ ≤ c_L * ‖S.d k‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc_L_pos.le (norm_nonneg _)) fun v ↦ ?_
    have hp₁_le : ‖p₁ v‖ ≤ ‖v‖ := v.norm_fst_le
    have hp₂_le : ‖p₂ v‖ ≤ ‖v‖ := v.snd.norm_fst_le.trans v.norm_snd_le
    have hp₃_le : ‖p₃ v‖ ≤ ‖v‖ := v.snd.norm_snd_le.trans v.norm_snd_le
    have hB_bd : ‖-S.B k (S.d k) + (σ + l) • S.d k‖ ≤ (hb.M_B + |σ + l|) * ‖S.d k‖ :=
      (norm_add_le _ _).trans <| by
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
        linarith [(S.B k).le_opNorm (S.d k) |>.trans
          (mul_le_mul_of_nonneg_right (hb.B_bounded k) (norm_nonneg _))]
    have hterm1 := (abs_real_inner_le_norm (-S.B k (S.d k) + (σ + l) • S.d k) (p₁ v)).trans
      (mul_le_mul hB_bd hp₁_le (norm_nonneg _)
        (mul_nonneg (add_nonneg hb.M_B_nonneg (abs_nonneg (σ + l))) (norm_nonneg _)))
    have hterm2 : |⟪-S.d k, p₂ v⟫_ℝ| ≤ 1 * ‖S.d k‖ * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans <| by
        rw [norm_neg]; linarith [mul_le_mul_of_nonneg_left hp₂_le (norm_nonneg (S.d k))]
    have hterm3a : |⟪-l • S.d k, p₃ v⟫_ℝ| ≤ |l| * ‖S.d k‖ * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans <| by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        exact mul_le_mul_of_nonneg_left hp₃_le (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    have hterm_eq := (abs_sum_linHess_inner_le (c := P.eqCon) (x := S.x k) (d := S.d k)
        (w := p₃ v) (fun i ↦ ((abs_lamEq_le_multSupNorm _ _ i).trans hlamk).trans (le_max_left _ _))
        fun i ↦ hM2_eq i _ (hb.x_mem k)).trans (mul_le_mul_of_nonneg_left hp₃_le (by positivity))
    have hterm_ineq := (abs_sum_linHess_inner_le (c := P.ineqCon) (x := S.x k) (d := S.d k)
        (w := p₃ v)
        (fun j ↦ ((abs_lamIneq_le_multSupNorm _ _ j).trans hlamk).trans (le_max_left _ _))
        fun j ↦ hM2_ineq j _ (hb.x_mem k)).trans (mul_le_mul_of_nonneg_left hp₃_le (by positivity))
    rw [Real.norm_eq_abs, hξ_apply v]
    have habs_all := abs_add5_le ⟪-S.B k (S.d k) + (σ + l) • S.d k, p₁ v⟫_ℝ ⟪-S.d k, p₂ v⟫_ℝ
      ⟪-l • S.d k, p₃ v⟫_ℝ
      (∑ i : ιEq, (-S.lamEq k i) * ⟪S.d k, linConHess (P.eqCon i) (S.x k) (p₃ v)⟫_ℝ)
      (∑ j : ιIneq, (-S.lamIneq k j) * ⟪S.d k, linConHess (P.ineqCon j) (S.x k) (p₃ v)⟫_ℝ)
    have hsum_bd : (hb.M_B + |σ + l|) * ‖S.d k‖ * ‖v‖ + 1 * ‖S.d k‖ * ‖v‖ +
          (|l| * ‖S.d k‖ * ‖v‖ +
            (Fintype.card ιEq : ℝ) * max M_lam 0 * max M_2 0 * ‖S.d k‖ * ‖v‖ +
            (Fintype.card ιIneq : ℝ) * max M_lam 0 * max M_2 0 * ‖S.d k‖ * ‖v‖) =
        c_L * ‖S.d k‖ * ‖v‖ := by dsimp [c_L]; push_cast; ring
    linarith [habs_all, hterm1, hterm2, hterm3a, hterm_eq, hterm_ineq]
  exact ⟨ξ, hξ_mem, hnorm_le⟩


/-- Limiting-subgradient bound on compact `D` for arbitrary `ContDiff ℝ 2` constraints
(`Algorithm_local.tex:403-501`, `Algorithm_local.tex:756`). -/
theorem lag_subgradient_of_contDiff_two {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    (hEq2 : ∀ i : ιEq, ContDiff ℝ 2 (P.eqCon i))
    (hIneq2 : ∀ j : ιIneq, ContDiff ℝ 2 (P.ineqCon j)) {σ l M_θ : ℝ} (hρσ : hobj.rho ≤ σ) :
    ∃ c_L > (0 : ℝ), ∀ k : ℕ,
      S.theta k ≤ M_θ → S.v k = 0 → S.w k = 0 → S.t k = 0 → S.alpha k = 1 →
      ∃ ξ ∈ limitingSubdiff (upperC2Potential P D σ l) (potentialTraj S σ k),
        ‖ξ‖ ≤ c_L * ‖S.d k‖ := by
  have hex_eq (i : ιEq) : ∃ M : ℝ, ∀ x ∈ D, ‖fderiv ℝ (fderiv ℝ (P.eqCon i)) x‖ ≤ M :=
    hobj.isCompact_D.exists_bound_of_continuousOn
      (((hEq2 i).fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).continuousOn
  have hex_ineq (j : ιIneq) : ∃ M : ℝ, ∀ x ∈ D, ‖fderiv ℝ (fderiv ℝ (P.ineqCon j)) x‖ ≤ M :=
    hobj.isCompact_D.exists_bound_of_continuousOn
      (((hIneq2 j).fderiv_right (m := 1) (by norm_num)).continuous_fderiv
        one_ne_zero).continuousOn
  choose Meq hMeq using hex_eq
  choose Mineq hMineq using hex_ineq
  let boundFn : Unit ⊕ (ιEq ⊕ ιIneq) → ℝ := fun
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl i) => Meq i
    | Sum.inr (Sum.inr j) => Mineq j
  let M_2 : ℝ := Finset.univ.sup' ⟨Sum.inl (), Finset.mem_univ _⟩ boundFn
  have hM2_eq (i : ιEq) (x : E) (hx : x ∈ D) : ‖fderiv ℝ (fderiv ℝ (P.eqCon i)) x‖ ≤ M_2 :=
    (hMeq i x hx).trans (Finset.le_sup' boundFn (Finset.mem_univ (Sum.inr (Sum.inl i))))
  have hM2_ineq (j : ιIneq) (x : E) (hx : x ∈ D) : ‖fderiv ℝ (fderiv ℝ (P.ineqCon j)) x‖ ≤ M_2 :=
    (hMineq j x hx).trans (Finset.le_sup' boundFn (Finset.mem_univ (Sum.inr (Sum.inr j))))
  obtain ⟨c_L, hc_L_pos, hgen⟩ :=
    lag_subgradient_general hobj hb hEq2 hIneq2 (M_lam := M_θ) (M_2 := M_2) hρσ hM2_eq hM2_ineq
  exact ⟨c_L, hc_L_pos, fun k hθ hv hw ht hα ↦
    hgen k hv hw ht hα ((lambda_sqp_prop (S.theta_pos k) (S.kkt k)).2.2.1.trans hθ)⟩

end SubgradientBound

/-! ### 6. Abstract KL and Łojasiewicz Convergence along `potentialTraj` -/

section AbstractKLConvergence

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

private lemma step_norm_le_of_kl_descent {c_d c_L η yk yk1 nd : ℝ} {ψ : ℝ → ℝ}
    (hc_d : 0 < c_d) (hc_L : 0 < c_L) (hnd_nn : 0 ≤ nd)
    (hyk1_nn : 0 ≤ yk1) (hy_anti : yk1 ≤ yk) (hyk_lt : yk < η)
    (hdes : TauCeti.IsDesingularizingOn η ψ) (hdec : (1 / 2 : ℝ) * c_d * nd ^ 2 ≤ yk - yk1)
    (hzero : yk = 0 → nd = 0) (hkl : 0 < yk → 0 < nd → 1 ≤ deriv ψ yk * (c_L * nd)) :
    nd ≤ (2 * c_L / c_d) * (ψ yk - ψ yk1) := by
  rcases eq_or_lt_of_le hnd_nn with hnd0 | hnd_pos
  · have hpsi : 0 ≤ ψ yk - ψ yk1 := by
      rcases eq_or_lt_of_le (hyk1_nn.trans hy_anti) with hy0 | hy_pos
      · rw [← hy0, le_antisymm (hy0 ▸ hy_anti) hyk1_nn, sub_self]
      · exact (mul_nonneg (hdes.deriv_pos ⟨hy_pos, hyk_lt⟩).le (sub_nonneg.2 hy_anti)).trans
          (hdes.mul_sub_le_sub hyk1_nn hy_anti hyk_lt hy_pos)
    rw [← hnd0]; exact mul_nonneg (div_pos (mul_pos two_pos hc_L) hc_d).le hpsi
  · have hy_pos := lt_of_le_of_ne (hyk1_nn.trans hy_anti) fun h ↦ hnd_pos.ne' (hzero h.symm)
    have h3 : (1 / 2 : ℝ) * c_d * nd ^ 2 ≤ c_L * nd * (ψ yk - ψ yk1) :=
      ((hdec.trans (le_mul_of_one_le_left (sub_nonneg.2 hy_anti) (hkl hy_pos hnd_pos))).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_left
          (hdes.mul_sub_le_sub hyk1_nn hy_anti hyk_lt hy_pos) (mul_nonneg hc_L.le hnd_pos.le))
    have h5 : (1 / 2 : ℝ) * c_d * nd ≤ c_L * (ψ yk - ψ yk1) :=
      le_of_mul_le_mul_left (by linarith) hnd_pos
    rw [show (2 * c_L / c_d) * (ψ yk - ψ yk1) = (c_L * (ψ yk - ψ yk1)) / ((1 / 2 : ℝ) * c_d) by
      field_simp [hc_d.ne']]
    exact (le_div_iff₀ (by positivity)).2 (by linarith)

/-- Reusable compact-uniform Łojasiewicz lemma: if `Ω` is nonempty compact, `φ` equals
`(c_star : EReal)` on `Ω`, and `HasSubdiffLojasiewiczAt φ x α` holds at every `x ∈ Ω`, then
there exist `ε > 0`, `η > 0`, and `c > 0` such that `SatisfiesSubdiffKLOn` holds on
`{x | Metric.infDist x Ω < ε}` with profile `TauCeti.lojasiewiczProfile c α`. -/
theorem exists_uniform_lojasiewicz_of_isCompact {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : F → EReal} {Ω : Set F} {c_star α : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hconst : ∀ x ∈ Ω, φ x = (c_star : EReal))
    (hloj : ∀ x ∈ Ω, HasSubdiffLojasiewiczAt φ x α) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
      SatisfiesSubdiffKLOn φ {x : F | Metric.infDist x Ω < ε} c_star η
        (TauCeti.lojasiewiczProfile c α) := by
  have hα := (hloj hΩ_ne.some hΩ_ne.some_mem).1
  have hex : ∀ x : Ω, ∃ (r η c : ℝ), 0 < r ∧ 0 < η ∧ 0 < c ∧
      SatisfiesSubdiffKLOn φ (Metric.ball x.1 r) c_star η (TauCeti.lojasiewiczProfile c α) := by
    intro x; obtain ⟨_, _, _, U, hU, η, c, hc, hsat⟩ := hloj x.1 x.2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    rw [show (φ x.1).toReal = c_star by rw [hconst x.1 x.2, EReal.toReal_coe]] at hsat
    exact ⟨r, η, c, hr, hsat.1.eta_pos, hc, hsat.mono_set hball⟩
  choose r η c hr_pos hη_pos hc_pos hsat using hex
  obtain ⟨s, hs_cov⟩ := hΩ_comp.elim_finite_subcover
    (fun x : Ω ↦ Metric.ball x.1 (r x / 2)) (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
      Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩
  have hs_ne : s.Nonempty :=
    let ⟨_, hw⟩ := hΩ_ne; let ⟨x, hx, _⟩ := Set.mem_iUnion₂.1 (hs_cov hw); ⟨x, hx⟩
  let ε := s.inf' hs_ne fun x ↦ r x / 2; let η₀ := s.inf' hs_ne η; let c₀ := s.sup' hs_ne c
  have hε : 0 < ε := (Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ half_pos (hr_pos x)
  have hη₀ : 0 < η₀ := (Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ hη_pos x
  have hc₀ : 0 < c₀ := lt_of_lt_of_le (hc_pos hs_ne.choose) (Finset.le_sup' c hs_ne.choose_spec)
  refine ⟨ε, hε, η₀, hη₀, c₀, hc₀,
    TauCeti.isDesingularizingOn_lojasiewiczProfile hη₀ hc₀ ⟨hα.1.le, hα.2⟩,
    fun y hy hbot htop hval ξ hξ ↦ ?_⟩
  obtain ⟨w, hwΩ, hyw⟩ := (Metric.infDist_lt_iff hΩ_ne).1 hy
  obtain ⟨x, hxs, hwx⟩ := Set.mem_iUnion₂.1 (hs_cov hwΩ)
  have hyx : y ∈ Metric.ball x.1 (r x) := by
    rw [Metric.mem_ball] at hwx ⊢
    linarith [dist_triangle y w x.1, (Finset.inf'_le (f := fun z ↦ r z / 2) hxs : ε ≤ r x / 2)]
  have h1 := (hsat x).2 y hyx hbot htop
    ⟨hval.1, by linarith [hval.2, (Finset.inf'_le (f := fun z ↦ η z) hxs : η₀ ≤ η x)]⟩ ξ hξ
  have ht_pos : 0 < (φ y).toReal - c_star := sub_pos.2 hval.1
  rw [TauCeti.deriv_lojasiewiczProfile hα.2 ht_pos] at h1 ⊢
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.le_sup' c hxs) (Real.rpow_nonneg ht_pos.le (-α))) (norm_nonneg ξ))


/-- General iterate convergence to a nonsmooth KKT point from eventual unit steps, quadratic
potential descent, and relative limiting-subgradient bounds on `upperC2Potential`. -/
theorem local_KL_of_potential_descent [ProperSpace E]
    {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    {σ l : ℝ} (hρσ : hobj.rho ≤ σ) (hKL : IsSubdiffKLFun (upperC2Potential P D σ l))
    {k₀ : ℕ} {thetaBar c_d c_L : ℝ}
    (htail : ∀ k ≥ k₀, S.theta k = thetaBar ∧ S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0)
    (hα : ∀ k ≥ k₀, S.alpha k = 1) (hc_d_pos : 0 < c_d) (hc_L_pos : 0 < c_L)
    (hsub : ∀ k ≥ k₀, ∃ ξ ∈ limitingSubdiff (upperC2Potential P D σ l) (potentialTraj S σ k),
      ‖ξ‖ ≤ c_L * ‖S.d k‖)
    (hdec : ∀ k ≥ k₀, (1 / 2 : ℝ) * c_d * ‖S.d k‖ ^ 2 ≤
      (upperC2Potential P D σ l (potentialTraj S σ k)).toReal -
        (upperC2Potential P D σ l (potentialTraj S σ (k + 1))).toReal) :
    ∃ (xBar : E) (lamEqBar : ιEq → ℝ) (lamIneqBar : ιIneq → ℝ),
      Tendsto S.x atTop (𝓝 xBar) ∧ IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar := by
  let L := upperC2Potential P D σ l; let Z := potentialTraj S σ
  have hd_lim := (tendsto_d_zero_of_theta_eventually_const hobj hc hb fun k hk ↦ (htail k hk).1).2
  have hlin k (hk : k₀ ≤ k) : WithLp.toLp 2 (S.x (k + 1), S.x k) ∈ linearApproxSet P :=
    mem_linearApproxSet_of_slacks_zero_of_alpha_one S
      (htail k hk).2.1 (htail k hk).2.2.1 (htail k hk).2.2.2 (hα k hk)
  have htop_all k (hk : k₀ ≤ k) : L (Z k) ≠ ⊤ := by
    dsimp only [L, Z]
    rw [upperC2Potential_traj_toReal hobj S hρσ (hb.x_mem k) (hlin k hk) (hα k hk)]
    exact EReal.coe_ne_top _
  have hanti k (hk : k₀ ≤ k) : (L (Z (k + 1))).toReal ≤ (L (Z k)).toReal := by
    have hsq : 0 ≤ (1 / 2 : ℝ) * c_d * ‖S.d k‖ ^ 2 := by positivity
    linarith [hdec k hk]
  rcases aux_bound_1_of_antitone hobj hc hb hρσ hd_lim hα hlin
      (fun k _ ↦ upperC2Potential_ne_bot P D σ l (hb.x_mem k) _) htop_all hanti with
    ⟨hU_ne, hU_comp, hinfDist_lim, ⟨L_bar, hL_lim, hL_ge, hL_const⟩, hzero_mem⟩
  by_cases hhit : ∃ m ≥ k₀, (L (Z m)).toReal = L_bar
  · obtain ⟨m, hm, hLm⟩ := hhit
    have hconst_L k (hk : m ≤ k) : (L (Z k)).toReal = L_bar := by
      induction k, hk using Nat.le_induction with
      | base => exact hLm
      | succ k hk ih =>
        have hanti := hdec k (hm.trans hk); have hsq : 0 ≤ (1 / 2 : ℝ) * c_d * ‖S.d k‖ ^ 2 := by
          positivity
        exact le_antisymm (by linarith) (hL_ge _ (hm.trans (hk.trans (Nat.le_succ k))))
    have hd0 k (hk : m ≤ k) : S.d k = 0 := by
      have h1 := hdec k (hm.trans hk)
      rw [hconst_L k hk, hconst_L (k + 1) (hk.trans (Nat.le_succ k)), sub_self] at h1
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖S.d k‖]))
    have hx_const k (hk : m ≤ k) : S.x k = S.x m := by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih => rw [S.x_succ k, hd0 k hk, smul_zero, add_zero, ih]
    exact ⟨S.x m, S.lamEq m, S.lamIneq m,
      tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun k hk ↦ (hx_const k hk).symm),
      finite_termination_isNonsmoothKKTPoint S (hd0 m le_rfl)
        (htail m hm).2.1 (htail m hm).2.2.1 (htail m hm).2.2.2⟩
  · push Not at hhit
    have hL_gt k (hk : k₀ ≤ k) : L_bar < (L (Z k)).toReal :=
      lt_of_le_of_ne (hL_ge k hk) (Ne.symm (hhit k hk))
    obtain ⟨ε, hε_pos, η, ψ, hdes, hkl⟩ := exists_uniform_subdiffKL_of_isCompact hU_comp hU_ne
      hL_const fun zBar hzBar ↦ hKL zBar ⟨0, hzero_mem c_L hsub zBar hzBar⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hinfDist_lim (Iio_mem_nhds hε_pos))
    obtain ⟨N₂, hN₂⟩ :=
      eventually_atTop.1 (hL_lim (Iio_mem_nhds (lt_add_of_pos_right L_bar hdes.eta_pos)))
    let N := max k₀ (max N₁ N₂); let y := fun k ↦ (L (Z k)).toReal - L_bar; let c_y := 2 * c_L / c_d
    have hk₀N : k₀ ≤ N := le_max_left _ _
    have hN₁N : N₁ ≤ N := (le_max_left N₁ N₂).trans (le_max_right _ _)
    have hN₂N : N₂ ≤ N := (le_max_right N₁ N₂).trans (le_max_right _ _)
    have hstep_norm k (hk : N ≤ k) : ‖S.x (k + 1) - S.x k‖ ≤ c_y * (ψ (y k) - ψ (y (k + 1))) := by
      have hk0 := hk₀N.trans hk
      have hdiff_eq : S.x (k + 1) - S.x k = S.d k := by
        rw [S.x_succ k, hα k hk0, one_smul, add_sub_cancel_left]
      have hlt := Set.mem_Iio.1 (hN₂ k (hN₂N.trans hk)); have hdec_k := hdec k hk0
      refine step_norm_le_of_kl_descent hc_d_pos hc_L_pos (norm_nonneg _)
        (sub_nonneg.2 (hL_ge (k + 1) (hk0.trans (Nat.le_succ k))))
        (by dsimp [y]; linarith [show 0 ≤ (1 / 2 : ℝ) * c_d * ‖S.d k‖ ^ 2 by positivity])
        (by dsimp [y]; linarith) hdes (by rw [hdiff_eq]; dsimp [y]; linarith)
        (fun h ↦ absurd h (sub_pos.2 (hL_gt k hk0)).ne') fun hy_pos _ ↦ ?_
      obtain ⟨ξ, hξ_mem, hξ_norm⟩ := hsub k hk0
      have hinf : Metric.infDist (Z k) {zBar | MapClusterPt zBar atTop Z} < ε := by
        simpa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using
          hN₁ k (hN₁N.trans hk)
      have hkl_k := hkl (Z k) hinf (upperC2Potential_ne_bot P D σ l (hb.x_mem k) _)
        (htop_all k hk0) ⟨hL_gt k hk0, hlt⟩ ξ hξ_mem
      rw [hdiff_eq]; exact hkl_k.trans (mul_le_mul_of_nonneg_left hξ_norm
        (hdes.deriv_pos ⟨hy_pos, by dsimp [y]; linarith⟩).le)
    have hsum_le (M : ℕ) : ∑ j ∈ Finset.range M, ‖S.x (N + j + 1) - S.x (N + j)‖ ≤
        c_y * ψ (y N) := by
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range M) ↦ by
        simpa [Nat.add_assoc] using hstep_norm (N + j) (Nat.le_add_right N j)
      have h2 : ∑ j ∈ Finset.range M, c_y * (ψ (y (N + j)) - ψ (y (N + (j + 1)))) =
          c_y * (ψ (y N) - ψ (y (N + M))) := by
        rw [← Finset.mul_sum]; congr 1; simpa using Finset.sum_range_sub' (fun j ↦ ψ (y (N + j))) M
      have hψM : 0 ≤ ψ (y (N + M)) := hdes.nonneg
        ⟨sub_nonneg.2 (hL_ge _ (hk₀N.trans (Nat.le_add_right N M))),
          by have hlt := Set.mem_Iio.1 (hN₂ (N + M) (hN₂N.trans (Nat.le_add_right N M)))
             dsimp [y]; linarith⟩
      exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    obtain ⟨xBar, hxBar⟩ := cauchySeq_tendsto_of_complete <|
      cauchySeq_of_summable_dist (f := fun j ↦ S.x (N + j)) <|
      summable_of_sum_range_le (fun _ ↦ dist_nonneg) fun M ↦
        (Finset.sum_le_sum fun j _ ↦ by
          rw [dist_eq_norm, norm_sub_rev, Nat.succ_eq_add_one, Nat.add_assoc]).trans (hsum_le M)
    have hx_lim : Tendsto S.x atTop (𝓝 xBar) :=
      (tendsto_add_atTop_iff_nat N).1 (by simpa [add_comm] using hxBar)
    obtain ⟨lamEqBar, lamIneqBar, hkkt⟩ := isNonsmoothKKTPoint_of_clusterPt_of_theta_const
      hobj hc hb htail hd_lim (mapClusterPt_of_tendsto_strictMono strictMono_id hx_lim)
    exact ⟨xBar, lamEqBar, lamIneqBar, hx_lim, hkkt⟩

/-- General R-linear convergence rate under Łojasiewicz exponent `α ∈ (0, 1 / 2]` from eventual
unit steps, quadratic potential descent, and relative limiting-subgradient bounds. -/
theorem local_rate_2_of_potential_descent [ProperSpace E]
    {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    {σ l : ℝ} (hρσ : hobj.rho ≤ σ) (hKL : IsSubdiffKLFun (upperC2Potential P D σ l))
    {k₀ : ℕ} {thetaBar c_d c_L : ℝ}
    (htail : ∀ k ≥ k₀, S.theta k = thetaBar ∧ S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0)
    (hα_step : ∀ k ≥ k₀, S.alpha k = 1) (hc_d_pos : 0 < c_d) (hc_L_pos : 0 < c_L)
    (hsub : ∀ k ≥ k₀, ∃ ξ ∈ limitingSubdiff (upperC2Potential P D σ l) (potentialTraj S σ k),
      ‖ξ‖ ≤ c_L * ‖S.d k‖)
    (hdec : ∀ k ≥ k₀, (1 / 2 : ℝ) * c_d * ‖S.d k‖ ^ 2 ≤
      (upperC2Potential P D σ l (potentialTraj S σ k)).toReal -
        (upperC2Potential P D σ l (potentialTraj S σ (k + 1))).toReal)
    {α : ℝ} (hα_mem : α ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hloj : ∀ zBar : PotentialSpace E, MapClusterPt zBar atTop (potentialTraj S σ) →
      HasSubdiffLojasiewiczAt (upperC2Potential P D σ l) zBar α) :
    ∃ (xBar : E) (lamEqBar : ιEq → ℝ) (lamIneqBar : ιIneq → ℝ),
      IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar ∧
        Optimization.ConvergesRLinearlyTo S.x xBar := by
  obtain ⟨xBar, lamEqBar, lamIneqBar, hx_lim, hkkt⟩ :=
    local_KL_of_potential_descent hobj hc hb hρσ hKL htail hα_step hc_d_pos hc_L_pos hsub hdec
  let L := upperC2Potential P D σ l; let Z := potentialTraj S σ
  have hd_lim := (tendsto_d_zero_of_theta_eventually_const hobj hc hb fun k hk ↦ (htail k hk).1).2
  have hlin k (hk : k₀ ≤ k) : WithLp.toLp 2 (S.x (k + 1), S.x k) ∈ linearApproxSet P :=
    mem_linearApproxSet_of_slacks_zero_of_alpha_one S
      (htail k hk).2.1 (htail k hk).2.2.1 (htail k hk).2.2.2 (hα_step k hk)
  have htop_all k (hk : k₀ ≤ k) : L (Z k) ≠ ⊤ := by
    dsimp only [L, Z]
    rw [upperC2Potential_traj_toReal hobj S hρσ (hb.x_mem k) (hlin k hk) (hα_step k hk)]
    exact EReal.coe_ne_top _
  have hanti k (hk : k₀ ≤ k) : (L (Z (k + 1))).toReal ≤ (L (Z k)).toReal := by
    have hsq : 0 ≤ (1 / 2 : ℝ) * c_d * ‖S.d k‖ ^ 2 := by positivity
    linarith [hdec k hk]
  rcases aux_bound_1_of_antitone hobj hc hb hρσ hd_lim hα_step hlin
      (fun k _ ↦ upperC2Potential_ne_bot P D σ l (hb.x_mem k) _) htop_all hanti with
    ⟨hU_ne, hU_comp, hinfDist_lim, ⟨L_bar, hL_lim, hL_ge, hL_const⟩, _⟩
  obtain ⟨ε, hε_pos, η, hη_pos, c, hc_pos, hdes, hkl⟩ :=
    exists_uniform_lojasiewicz_of_isCompact hU_comp hU_ne hL_const hloj
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hinfDist_lim (Iio_mem_nhds hε_pos))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.1 (hL_lim (Iio_mem_nhds (lt_add_of_pos_right L_bar hη_pos)))
  let N := max k₀ (max N₁ N₂); let E_seq := fun k ↦ (L (Z k)).toReal - L_bar
  have hk₀N : k₀ ≤ N := le_max_left _ _
  have hN₁N : N₁ ≤ N := (le_max_left N₁ N₂).trans (le_max_right _ _)
  have hN₂N : N₂ ≤ N := (le_max_right N₁ N₂).trans (le_max_right _ _)
  have hE_nn k (hk : N ≤ k) : 0 ≤ E_seq k := sub_nonneg.2 (hL_ge k (hk₀N.trans hk))
  have hE_anti k (hk : N ≤ k) : E_seq (k + 1) ≤ E_seq k := by
    have hd := hdec k (hk₀N.trans hk); have hsq : 0 ≤ (1 / 2 : ℝ) * c_d * ‖S.d k‖ ^ 2 := by
      positivity
    dsimp [E_seq]; linarith
  have hE_lim : Tendsto E_seq atTop (𝓝 0) := by simpa [E_seq] using hL_lim.sub_const L_bar
  have hzero k (hk : N ≤ k) (h0 : E_seq k = 0) : S.x (k + 1) = S.x k := by
    have hk0 := hk₀N.trans hk
    have h1 : E_seq (k + 1) = 0 :=
      le_antisymm (h0 ▸ hE_anti k hk) (hE_nn (k + 1) (hk.trans (Nat.le_succ k)))
    have hdec_k := hdec k hk0
    have hd0 : S.d k = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by
      have hdiff0 : (L (Z k)).toReal - (L (Z (k + 1))).toReal = 0 := by
        dsimp [E_seq] at h0 h1; linarith
      nlinarith [sq_nonneg ‖S.d k‖]))
    rw [S.x_succ k, hα_step k hk0, one_smul, hd0, add_zero]
  have hα_lt1 : α < 1 := lt_of_le_of_lt hα_mem.2 (by norm_num)
  have h1α_pos : 0 < 1 - α := sub_pos.2 hα_lt1; let M := c / (1 - α)
  have hkl_step k (hk : N ≤ k) (hEk_pos : 0 < E_seq k) :
      1 ≤ M * (1 - α) * E_seq k ^ (-α) * (c_L * ‖S.x (k + 1) - S.x k‖) := by
    have hk0 := hk₀N.trans hk
    have hdiff_eq : S.x (k + 1) - S.x k = S.d k := by
      rw [S.x_succ k, hα_step k hk0, one_smul, add_sub_cancel_left]
    obtain ⟨ξ, hξ_mem, hξ_norm⟩ := hsub k hk0
    have hinf : Metric.infDist (Z k) {zBar | MapClusterPt zBar atTop Z} < ε := by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using
        hN₁ k (hN₁N.trans hk)
    have hkl_k := hkl (Z k) hinf (upperC2Potential_ne_bot P D σ l (hb.x_mem k) _)
      (htop_all k hk0)
      ⟨by dsimp [E_seq] at hEk_pos; linarith, Set.mem_Iio.1 (hN₂ k (hN₂N.trans hk))⟩ ξ hξ_mem
    rw [TauCeti.deriv_lojasiewiczProfile hα_lt1 hEk_pos] at hkl_k
    rw [hdiff_eq, show M * (1 - α) = c from div_mul_cancel₀ c h1α_pos.ne']
    exact hkl_k.trans (mul_le_mul_of_nonneg_left hξ_norm
      (mul_nonneg hc_pos.le (Real.rpow_nonneg hEk_pos.le (-α))))
  have hdesc_step k (hk : N ≤ k) : ‖S.x (k + 1) - S.x k‖ ≤
      (2 * c_L / c_d) * (M * E_seq k ^ (1 - α) - M * E_seq (k + 1) ^ (1 - α)) := by
    have hk0 := hk₀N.trans hk
    have hdiff_eq : S.x (k + 1) - S.x k = S.d k := by
      rw [S.x_succ k, hα_step k hk0, one_smul, add_sub_cancel_left]
    have hlt := Set.mem_Iio.1 (hN₂ k (hN₂N.trans hk))
    have h1 : ‖S.x (k + 1) - S.x k‖ ≤ (2 * c_L / c_d) *
        (TauCeti.lojasiewiczProfile c α (E_seq k) -
          TauCeti.lojasiewiczProfile c α (E_seq (k + 1))) :=
      step_norm_le_of_kl_descent hc_d_pos hc_L_pos (norm_nonneg _)
        (hE_nn (k + 1) (hk.trans (Nat.le_succ k))) (hE_anti k hk) (by dsimp [E_seq]; linarith)
        hdes (by rw [hdiff_eq]; have := hdec k hk0; dsimp [E_seq]; linarith)
        (fun h ↦ by rw [hzero k hk h, sub_self, norm_zero]) fun hEk_pos _ ↦ by
          rw [TauCeti.deriv_lojasiewiczProfile hα_lt1 hEk_pos]
          simpa only [M, div_mul_cancel₀ c h1α_pos.ne'] using hkl_step k hk hEk_pos
    rwa [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hα_lt1 (hE_nn k hk),
      TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hα_lt1
        (hE_nn (k + 1) (hk.trans (Nat.le_succ k)))] at h1
  have htrich := discrete_lojasiewicz_rate_trichotomy (div_pos hc_pos h1α_pos)
    ⟨hα_mem.1.le, hα_lt1⟩ (div_pos (mul_pos two_pos hc_L_pos) hc_d_pos) hc_L_pos hx_lim
    hE_nn hE_anti hE_lim hzero hdesc_step hkl_step
  exact ⟨xBar, lamEqBar, lamIneqBar, hkkt, htrich.2.1 hα_mem⟩

end AbstractKLConvergence

end

end Papers.arxiv_2310_19286
