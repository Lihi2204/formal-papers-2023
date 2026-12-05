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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local Convergence Analysis for Affine Constraints (`arXiv:2310.19286`)

Formalizes Section 5.1 (`Algorithm_local.tex:131-666`):
- Exact affine constraint line-search inequalities and unit-step acceptance
  (`line_search_affine_eqcons_at`, `line_search_affine_eqcons`, `line_search_affine_ineqcons_at`,
  `line_search_affine_ineqcons`, `affine_step_size`);
- Potential descent (`affine_lag_decrease`, `affine_lag_decrease_of_ge`), accumulation-set
  properties (`aux_bound_1`), and relative limiting-subgradient bound (`lag_subgradient_1`);
- Full iterate convergence to nonsmooth KKT points (`local_affine_KL`,
  `local_affine_KL_of_hysteresisPenaltyUpdate`) and R-linear convergence under Łojasiewicz exponent
  `α ∈ (0, 1 / 2]` (`local_affine_KL_2`, `local_affine_KL_2_of_hysteresisPenaltyUpdate`).
-/

namespace Papers.arxiv_2310_19286

@[expose] public section

open Filter Set Optimization VariationalAnalysis
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

section AffineCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasFDerivAt_of_affine {c : E → ℝ} {a : E} {β : ℝ}
    (hc : ∀ x : E, c x = ⟪a, x⟫_ℝ + β) (x : E) : HasFDerivAt c (innerSL ℝ a) x := by
  rw [show c = fun y ↦ ⟪a, y⟫_ℝ + β from funext hc]
  exact (innerSL ℝ a).hasFDerivAt.add_const β

private lemma fderiv_of_affine {c : E → ℝ} {a : E} {β : ℝ}
    (hc : ∀ x : E, c x = ⟪a, x⟫_ℝ + β) (x : E) : fderiv ℝ c x = innerSL ℝ a :=
  (hasFDerivAt_of_affine hc x).fderiv

private lemma gradient_of_affine [CompleteSpace E] {c : E → ℝ} {a : E} {β : ℝ}
    (hc : ∀ x : E, c x = ⟪a, x⟫_ℝ + β) (x : E) : ∇ c x = a := by
  have hdual : (InnerProductSpace.toDual ℝ E) a = innerSL ℝ a := by ext v; rfl
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ c x) = a
  rw [fderiv_of_affine hc x, ← hdual, LinearIsometryEquiv.symm_apply_apply]

private lemma apply_add_smul_of_affine [CompleteSpace E] {c : E → ℝ} {a : E} {β : ℝ}
    (hc : ∀ x : E, c x = ⟪a, x⟫_ℝ + β) (x d : E) (α : ℝ) :
    c (x + α • d) = c x + α * ⟪∇ c x, d⟫_ℝ := by
  rw [gradient_of_affine hc x, hc (x + α • d), hc x, inner_add_right, real_inner_smul_right]; ring

private lemma contDiff_of_affine {c : E → ℝ} {a : E} {β : ℝ}
    (hc : ∀ x : E, c x = ⟪a, x⟫_ℝ + β) {n : WithTop ℕ∞} : ContDiff ℝ n c := by
  rw [show c = fun y ↦ (innerSL ℝ a) y + β from funext hc]
  exact (innerSL ℝ a).contDiff.add contDiff_const

private lemma fderiv_fderiv_of_affine {c : E → ℝ} {a : E} {β : ℝ}
    (hc : ∀ x : E, c x = ⟪a, x⟫_ℝ + β) (x : E) : fderiv ℝ (fderiv ℝ c) x = 0 := by
  rw [show fderiv ℝ c = fun _ ↦ innerSL ℝ a from funext (fderiv_of_affine hc)]
  exact (hasFDerivAt_const (innerSL ℝ a) x).fderiv

end AffineCalculus

section AffineLineSearch

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Affine equality-constraint line-search inequality at candidate step `α ∈ [0, 1]` whenever
the equality relaxation slacks vanish (`lem:line-search-affine-eqcons`). -/
theorem line_search_affine_eqcons_at {P : NonlinearProgram E ιEq ιIneq}
    (heqAff : ∀ i : ιEq, ∃ (a : E) (β : ℝ), ∀ x : E, P.eqCon i x = ⟪a, x⟫_ℝ + β)
    (S : SQPIteration P) {k : ℕ} (hv : S.v k = 0) (hw : S.w k = 0)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    0 ≤ S.theta k * (∑ i : ιEq, |P.eqCon i (S.x k)|) -
      S.theta k * (∑ i : ιEq, |P.eqCon i (S.x k + α • S.d k)|) -
      α * ∑ i : ιEq, S.lamEq k i * ⟪∇ (P.eqCon i) (S.x k), S.d k⟫_ℝ := by
  have hprop := lambda_sqp_prop (S.theta_pos k) (S.kkt k)
  have hsum : 0 ≤ ∑ i : ιEq, (S.theta k * |P.eqCon i (S.x k)| -
      S.theta k * |P.eqCon i (S.x k + α • S.d k)| -
      α * (S.lamEq k i * ⟪∇ (P.eqCon i) (S.x k), S.d k⟫_ℝ)) := Finset.sum_nonneg fun i _ ↦ by
    obtain ⟨_, _, hc⟩ := heqAff i
    have heqi := (S.kkt k).2.1 i; rw [hv, hw] at heqi
    simp only [Pi.zero_apply, sub_zero, add_zero] at heqi
    have hgrad : ⟪∇ (P.eqCon i) (S.x k), S.d k⟫_ℝ = -P.eqCon i (S.x k) := by linarith
    have habs : |P.eqCon i (S.x k + α • S.d k)| = (1 - α) * |P.eqCon i (S.x k)| := by
      rw [apply_add_smul_of_affine hc, hgrad,
        show P.eqCon i (S.x k) + α * -P.eqCon i (S.x k) = (1 - α) * P.eqCon i (S.x k) by ring,
        abs_mul, abs_of_nonneg (sub_nonneg.2 hα.2)]
    have hmul : S.lamEq k i * ⟪∇ (P.eqCon i) (S.x k), S.d k⟫_ℝ ≤
        S.theta k * |P.eqCon i (S.x k)| := by
      rw [hgrad]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right (hprop.1 i) (abs_nonneg _)
    have hmul_α := mul_le_mul_of_nonneg_left hmul hα.1
    rw [habs]; linarith
  simpa only [Finset.mul_sum, Finset.sum_sub_distrib] using hsum

/-- Specialization of `line_search_affine_eqcons_at` to `α = S.alpha k`
(`lem:line-search-affine-eqcons`, `Algorithm_local.tex:161-169`). -/
theorem line_search_affine_eqcons {P : NonlinearProgram E ιEq ιIneq}
    (heqAff : ∀ i : ιEq, ∃ (a : E) (β : ℝ), ∀ x : E, P.eqCon i x = ⟪a, x⟫_ℝ + β)
    (S : SQPIteration P) {k : ℕ} (hv : S.v k = 0) (hw : S.w k = 0) :
    0 ≤ S.theta k * (∑ i : ιEq, |P.eqCon i (S.x k)|) -
      S.theta k * (∑ i : ιEq, |P.eqCon i (S.x (k + 1))|) -
      S.alpha k * ∑ i : ιEq, S.lamEq k i * ⟪∇ (P.eqCon i) (S.x k), S.d k⟫_ℝ := by
  rw [S.x_succ k]
  exact line_search_affine_eqcons_at heqAff S hv hw ⟨(S.alpha_pos k).le, S.alpha_le_one k⟩

/-- Affine inequality-constraint line-search inequality at candidate step `α ∈ [0, 1]` whenever
the inequality relaxation slacks vanish (`lem:line-search-affine-ineqcons`). -/
theorem line_search_affine_ineqcons_at {P : NonlinearProgram E ιEq ιIneq}
    (hineqAff : ∀ j : ιIneq, ∃ (a : E) (β : ℝ), ∀ x : E, P.ineqCon j x = ⟪a, x⟫_ℝ + β)
    (S : SQPIteration P) {k : ℕ} (ht : S.t k = 0) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    0 ≤ S.theta k * (∑ j : ιIneq, max 0 (-P.ineqCon j (S.x k))) -
      S.theta k * (∑ j : ιIneq, max 0 (-P.ineqCon j (S.x k + α • S.d k))) -
      α * ∑ j : ιIneq, S.lamIneq k j * ⟪∇ (P.ineqCon j) (S.x k), S.d k⟫_ℝ := by
  have hθ := S.theta_pos k
  have hprop := lambda_sqp_prop hθ (S.kkt k)
  have hsum : 0 ≤ ∑ j : ιIneq, (S.theta k * max 0 (-P.ineqCon j (S.x k)) -
      S.theta k * max 0 (-P.ineqCon j (S.x k + α • S.d k)) -
      α * (S.lamIneq k j * ⟪∇ (P.ineqCon j) (S.x k), S.d k⟫_ℝ)) := Finset.sum_nonneg fun j _ ↦ by
    obtain ⟨_, _, hc⟩ := hineqAff j
    have hj_nn := ((S.kkt k).2.2.2.1 j).2; have hj_comp := (S.kkt k).2.2.1 j
    rw [ht] at hj_nn hj_comp; simp only [Pi.zero_apply, add_zero] at hj_nn hj_comp
    have hlam_nn := (hprop.2.1 j).1; have hlam_le := (hprop.2.1 j).2
    rw [apply_add_smul_of_affine hc]
    rcases eq_or_lt_of_le hj_nn with heq0 | hpos
    · have hgrad : ⟪∇ (P.ineqCon j) (S.x k), S.d k⟫_ℝ = -P.ineqCon j (S.x k) := by linarith
      have hmax : max 0 (-(P.ineqCon j (S.x k) + α * ⟪∇ (P.ineqCon j) (S.x k), S.d k⟫_ℝ)) =
          (1 - α) * max 0 (-P.ineqCon j (S.x k)) := by
        rw [hgrad, show -(P.ineqCon j (S.x k) + α * -P.ineqCon j (S.x k)) =
          (1 - α) * (-P.ineqCon j (S.x k)) by ring]
        rcases le_total 0 (-P.ineqCon j (S.x k)) with h | h
        · rw [max_eq_right h, max_eq_right (mul_nonneg (sub_nonneg.2 hα.2) h)]
        · rw [max_eq_left h, mul_zero,
            max_eq_left (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hα.2) h)]
      have hinner_nn : 0 ≤ S.theta k * max 0 (-P.ineqCon j (S.x k)) +
          S.lamIneq k j * P.ineqCon j (S.x k) := by
        rcases le_total 0 (P.ineqCon j (S.x k)) with hc_pos | hc_neg
        · rw [max_eq_left (neg_nonpos.2 hc_pos), mul_zero, zero_add]
          exact mul_nonneg hlam_nn hc_pos
        · rw [max_eq_right (neg_nonneg.2 hc_neg)]; nlinarith
      rw [hmax, hgrad, show S.theta k * max 0 (-P.ineqCon j (S.x k)) -
          S.theta k * ((1 - α) * max 0 (-P.ineqCon j (S.x k))) -
          α * (S.lamIneq k j * -P.ineqCon j (S.x k)) =
        α * (S.theta k * max 0 (-P.ineqCon j (S.x k)) +
          S.lamIneq k j * P.ineqCon j (S.x k)) by ring]
      exact mul_nonneg hα.1 hinner_nn
    · have hlam0 : S.lamIneq k j = 0 := (mul_eq_zero.1 hj_comp).resolve_right hpos.ne'
      have hle_neg : -(P.ineqCon j (S.x k) + α * ⟪∇ (P.ineqCon j) (S.x k), S.d k⟫_ℝ) ≤
          (1 - α) * (-P.ineqCon j (S.x k)) := by nlinarith [mul_nonneg hα.1 hpos.le]
      have hmax_le : max 0 (-(P.ineqCon j (S.x k) + α * ⟪∇ (P.ineqCon j) (S.x k), S.d k⟫_ℝ)) ≤
          max 0 (-P.ineqCon j (S.x k)) := max_le (le_max_left 0 _) <| hle_neg.trans <|
        (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.2 hα.2)).trans <| by
          simpa using mul_le_mul_of_nonneg_right (by linarith [hα.1] : 1 - α ≤ 1) (le_max_left 0 _)
      rw [hlam0, zero_mul, mul_zero, sub_zero]
      exact sub_nonneg.2 (mul_le_mul_of_nonneg_left hmax_le hθ.le)
  simpa only [Finset.mul_sum, Finset.sum_sub_distrib] using hsum

/-- Specialization of `line_search_affine_ineqcons_at` to `α = S.alpha k`
(`lem:line-search-affine-ineqcons`, `Algorithm_local.tex:217-227`). -/
theorem line_search_affine_ineqcons {P : NonlinearProgram E ιEq ιIneq}
    (hineqAff : ∀ j : ιIneq, ∃ (a : E) (β : ℝ), ∀ x : E, P.ineqCon j x = ⟪a, x⟫_ℝ + β)
    (S : SQPIteration P) {k : ℕ} (ht : S.t k = 0) :
    0 ≤ S.theta k * (∑ j : ιIneq, max 0 (-P.ineqCon j (S.x k))) -
      S.theta k * (∑ j : ιIneq, max 0 (-P.ineqCon j (S.x (k + 1)))) -
      S.alpha k * ∑ j : ιIneq, S.lamIneq k j * ⟪∇ (P.ineqCon j) (S.x k), S.d k⟫_ℝ := by
  rw [S.x_succ k]
  exact line_search_affine_ineqcons_at hineqAff S ht ⟨(S.alpha_pos k).le, S.alpha_le_one k⟩

/-- Unit step size acceptance under affine constraints (`lem:affine-step-size`,
`Algorithm_local.tex:286-301`): when `hobj.rho ≤ hb.b` and slacks vanish at `k`, step size `1`
satisfies the Armijo condition and `S.alpha k = 1`. -/
theorem affine_step_size {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) {S : SQPIteration P}
    (hb : HasBoundedSQPIterates P D S)
    (heqAff : ∀ i : ιEq, ∃ (a : E) (β : ℝ), ∀ x : E, P.eqCon i x = ⟪a, x⟫_ℝ + β)
    (hineqAff : ∀ j : ιIneq, ∃ (a : E) (β : ℝ), ∀ x : E, P.ineqCon j x = ⟪a, x⟫_ℝ + β)
    (hρb : hobj.rho ≤ hb.b) {k : ℕ} (hv : S.v k = 0) (hw : S.w k = 0) (ht : S.t k = 0) :
    LineSearchCondAt P S.B S.theta S.x S.d S.eta k 1 ∧ S.alpha k = 1 := by
  have hf : P.obj (S.x k + (1 : ℝ) • S.d k) - P.obj (S.x k) ≤
      ⟪S.g k, S.d k⟫_ℝ + (hobj.rho / 2) * ‖S.d k‖ ^ 2 := by
    have hsub := hobj.subgradient_bound (hb.x_mem k) (hb.x_add_d_mem k) (S.g_mem k)
    rw [add_sub_cancel_left] at hsub; rw [one_smul]; linarith
  have hstat : ⟪S.g k, S.d k⟫_ℝ = -⟪S.d k, S.B k (S.d k)⟫_ℝ +
      (∑ i : ιEq, S.lamEq k i * ⟪∇ (P.eqCon i) (S.x k), S.d k⟫_ℝ) +
      (∑ j : ιIneq, S.lamIneq k j * ⟪∇ (P.ineqCon j) (S.x k), S.d k⟫_ℝ) := by
    have hs := (S.kkt k).1; rw [sub_sub] at hs; have h0 := sub_eq_zero.1 hs
    have heq : S.g k = -S.B k (S.d k) +
        ((∑ i, S.lamEq k i • ∇ (P.eqCon i) (S.x k)) +
          (∑ j, S.lamIneq k j • ∇ (P.ineqCon j) (S.x k))) := by rw [← h0]; abel
    rw [heq, inner_add_left, inner_add_left, inner_neg_left, hb.B_symm k, sum_inner, sum_inner]
    simp only [real_inner_smul_left]; ring
  have heq_ls := line_search_affine_eqcons_at heqAff S hv hw ⟨zero_le_one, le_rfl⟩
  have hineq_ls := line_search_affine_ineqcons_at hineqAff S ht ⟨zero_le_one, le_rfl⟩
  simp only [one_mul] at heq_ls hineq_ls
  have hcoerc := hb.B_coercive k (S.d k)
  have hρd : hobj.rho * ‖S.d k‖ ^ 2 ≤ ⟪S.d k, S.B k (S.d k)⟫_ℝ :=
    (mul_le_mul_of_nonneg_right hρb (sq_nonneg _)).trans hcoerc
  have hBnn : 0 ≤ ⟪S.d k, S.B k (S.d k)⟫_ℝ := (mul_nonneg hb.b_pos.le (sq_nonneg _)).trans hcoerc
  have hls : LineSearchCondAt P S.B S.theta S.x S.d S.eta k 1 := by
    rw [lineSearchCondAt_def, meritFun_def, meritFun_def, constraintViolation_def,
      constraintViolation_def]
    have hhalf : S.eta * 1 * (1 / 2) * ⟪S.d k, S.B k (S.d k)⟫_ℝ ≤
        (1 / 2) * ⟪S.d k, S.B k (S.d k)⟫_ℝ := by nlinarith [S.eta_mem.2, hBnn]
    linarith
  exact ⟨hls, S.alpha_eq_one_of_lineSearch hls⟩

end AffineLineSearch

section AffineDescent

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]


/-- Potential descent along `potentialTraj S σ` under affine constraints
(`lem:affine-lag-decrease`, `Algorithm_local.tex:307-362`). -/
theorem affine_lag_decrease {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    (heqAff : ∀ i : ιEq, ∃ (a : E) (β : ℝ), ∀ x : E, P.eqCon i x = ⟪a, x⟫_ℝ + β)
    (hineqAff : ∀ j : ιIneq, ∃ (a : E) (β : ℝ), ∀ x : E, P.ineqCon j x = ⟪a, x⟫_ℝ + β)
    {σ l : ℝ} (hl : 0 < l) (h2b : σ + l ≤ 2 * hb.b) (hρσ : hobj.rho ≤ σ) {k : ℕ}
    (hvk : S.v k = 0) (hwk : S.w k = 0) (htk : S.t k = 0) (hαk : S.alpha k = 1)
    (hvk1 : S.v (k + 1) = 0) (hwk1 : S.w (k + 1) = 0) (htk1 : S.t (k + 1) = 0)
    (hαk1 : S.alpha (k + 1) = 1) :
    let L := upperC2Potential P D σ l
    let Z := potentialTraj S σ
    let c_d := l + σ - hobj.rho
    0 < c_d ∧
      ((1 / 2 : ℝ) * c_d * ‖S.d k‖ ^ 2 : EReal) ≤ L (Z k) - L (Z (k + 1)) ∧
      (1 / 2 : ℝ) * c_d * ‖S.d k‖ ^ 2 ≤ (L (Z k)).toReal - (L (Z (k + 1))).toReal := by
  have hval_k := upperC2Potential_traj_toReal hobj S (l := l) hρσ (hb.x_mem k)
    (mem_linearApproxSet_of_slacks_zero_of_alpha_one S hvk hwk htk hαk) hαk
  have hval_k1 := upperC2Potential_traj_toReal hobj S (l := l) hρσ (hb.x_mem (k + 1))
    (mem_linearApproxSet_of_slacks_zero_of_alpha_one S hvk1 hwk1 htk1 hαk1) hαk1
  have hx_succ : S.x (k + 1) = S.x k + S.d k := by rw [S.x_succ k, hαk, one_smul]
  have hf_bound : P.obj (S.x (k + 1)) - P.obj (S.x k) - ⟪S.g k, S.d k⟫_ℝ ≤
      (hobj.rho / 2) * ‖S.d k‖ ^ 2 := by
    have hsub := hobj.subgradient_bound (hb.x_mem k) (hb.x_add_d_mem k) (S.g_mem k)
    rw [add_sub_cancel_left] at hsub; rw [hx_succ]; linarith
  have heq_next : ∀ i : ιEq, P.eqCon i (S.x (k + 1)) = 0 := fun i ↦ by
    obtain ⟨_, _, hc⟩ := heqAff i
    rw [hx_succ, ← one_smul ℝ (S.d k), apply_add_smul_of_affine hc, one_mul]
    have hi := (S.kkt k).2.1 i; rw [hvk, hwk] at hi
    simp only [Pi.zero_apply, sub_zero, add_zero] at hi; exact hi
  have hineq_next : ∀ j : ιIneq, 0 ≤ P.ineqCon j (S.x (k + 1)) := fun j ↦ by
    obtain ⟨_, _, hc⟩ := hineqAff j
    rw [hx_succ, ← one_smul ℝ (S.d k), apply_add_smul_of_affine hc, one_mul]
    have hj := ((S.kkt k).2.2.2.1 j).2; rw [htk] at hj
    simp only [Pi.zero_apply, add_zero] at hj; exact hj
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
  have heq_sum0 : ∑ i : ιEq, S.lamEq (k + 1) i * ⟪∇ (P.eqCon i) (S.x (k + 1)), S.d (k + 1)⟫_ℝ =
      0 := Finset.sum_eq_zero fun i _ ↦ by
    have hi := (S.kkt (k + 1)).2.1 i; rw [hvk1, hwk1, heq_next i] at hi
    simp only [Pi.zero_apply, sub_zero, add_zero, zero_add] at hi; rw [hi, mul_zero]
  have hineq_sum_le :
      ∑ j : ιIneq, S.lamIneq (k + 1) j * ⟪∇ (P.ineqCon j) (S.x (k + 1)), S.d (k + 1)⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ by
      have hcomp := (S.kkt (k + 1)).2.2.1 j; rw [htk1] at hcomp
      have hprod_nn := mul_nonneg ((S.kkt (k + 1)).2.2.2.1 j).1 (hineq_next j)
      simp only [Pi.zero_apply, add_zero] at hcomp; linarith
  have hgd1_ge : hb.b * ‖S.d (k + 1)‖ ^ 2 ≤ -⟪S.g (k + 1), S.d (k + 1)⟫_ℝ := by
    linarith [hb.B_coercive (k + 1) (S.d (k + 1)), hstat_k1, heq_sum0, hineq_sum_le]
  have hreal : (1 / 2 : ℝ) * (l + σ - hobj.rho) * ‖S.d k‖ ^ 2 ≤
      (upperC2Potential P D σ l (potentialTraj S σ k)).toReal -
        (upperC2Potential P D σ l (potentialTraj S σ (k + 1))).toReal := by
    rw [hval_k, hval_k1, EReal.toReal_coe, EReal.toReal_coe]
    have hnext_nn : 0 ≤ (hb.b - (l + σ) / 2) * ‖S.d (k + 1)‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  refine ⟨by linarith, ?_, hreal⟩
  rw [hval_k, hval_k1, EReal.toReal_coe, EReal.toReal_coe] at hreal
  rw [hval_k, hval_k1, ← EReal.coe_sub]; exact EReal.coe_le_coe_iff.2 hreal

/-- Shifted version of `affine_lag_decrease` for `k > k₀` matching `eqn:affine-lag-0`
(`Z (k - 1)` vs `Z k`). -/
theorem affine_lag_decrease_of_ge {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    (heqAff : ∀ i : ιEq, ∃ (a : E) (β : ℝ), ∀ x : E, P.eqCon i x = ⟪a, x⟫_ℝ + β)
    (hineqAff : ∀ j : ιIneq, ∃ (a : E) (β : ℝ), ∀ x : E, P.ineqCon j x = ⟪a, x⟫_ℝ + β)
    {σ l : ℝ} (hl : 0 < l) (h2b : σ + l ≤ 2 * hb.b) (hbσ : σ ≤ hb.b) (hρσ : hobj.rho ≤ σ)
    {k₀ : ℕ} (hslacks : ∀ m ≥ k₀, S.v m = 0 ∧ S.w m = 0 ∧ S.t m = 0) {k : ℕ} (hk : k₀ < k) :
    let L := upperC2Potential P D σ l
    let Z := potentialTraj S σ
    let c_d := l + σ - hobj.rho
    0 < c_d ∧
      ((1 / 2 : ℝ) * c_d * ‖S.d (k - 1)‖ ^ 2 : EReal) ≤ L (Z (k - 1)) - L (Z k) ∧
      (1 / 2 : ℝ) * c_d * ‖S.d (k - 1)‖ ^ 2 ≤ (L (Z (k - 1))).toReal - (L (Z k)).toReal := by
  have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_of_lt hk)
  have h1 := hslacks (k - 1) (Nat.le_sub_one_of_lt hk); have h2 := hslacks k hk.le
  have hα1 := (affine_step_size hobj hb heqAff hineqAff (hρσ.trans hbσ) h1.1 h1.2.1 h1.2.2).2
  have hα2 := (affine_step_size hobj hb heqAff hineqAff (hρσ.trans hbσ) h2.1 h2.2.1 h2.2.2).2
  rw [← hk_succ] at h2 hα2 ⊢
  exact affine_lag_decrease hobj hb heqAff hineqAff hl h2b hρσ h1.1 h1.2.1 h1.2.2 hα1
    h2.1 h2.2.1 h2.2.2 hα2


end AffineDescent

section AffineAccumulationAndSubgrad

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Affine-constraint specialization of `aux_bound_1_of_antitone` (`lem:aux-bound-1`). -/
theorem aux_bound_1 [ProperSpace E]
    {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    (heqAff : ∀ i : ιEq, ∃ (a : E) (β : ℝ), ∀ x : E, P.eqCon i x = ⟪a, x⟫_ℝ + β)
    (hineqAff : ∀ j : ιIneq, ∃ (a : E) (β : ℝ), ∀ x : E, P.ineqCon j x = ⟪a, x⟫_ℝ + β)
    {σ l : ℝ} (hl : 0 < l) (h2b : σ + l ≤ 2 * hb.b) (hbσ : σ ≤ hb.b) (hρσ : hobj.rho ≤ σ)
    {k₀ : ℕ} {thetaBar : ℝ}
    (htail : ∀ k ≥ k₀, S.theta k = thetaBar ∧ S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0) :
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
  have hd_lim := (tendsto_d_zero_of_theta_eventually_const hobj hc hb fun k hk ↦ (htail k hk).1).2
  have hα : ∀ k ≥ k₀, S.alpha k = 1 := fun k hk ↦
    (affine_step_size hobj hb heqAff hineqAff (hρσ.trans hbσ)
      (htail k hk).2.1 (htail k hk).2.2.1 (htail k hk).2.2.2).2
  have hlin : ∀ k ≥ k₀, WithLp.toLp 2 (S.x (k + 1), S.x k) ∈ linearApproxSet P := fun k hk ↦
    mem_linearApproxSet_of_slacks_zero_of_alpha_one S
      (htail k hk).2.1 (htail k hk).2.2.1 (htail k hk).2.2.2 (hα k hk)
  refine aux_bound_1_of_antitone hobj hc hb hρσ hd_lim hα hlin
    (fun k _ ↦ upperC2Potential_ne_bot P D σ l (hb.x_mem k) _)
    (fun k hk ↦ by
      rw [upperC2Potential_traj_toReal hobj S hρσ (hb.x_mem k) (hlin k hk) (hα k hk)]
      exact EReal.coe_ne_top _)
    fun k hk ↦ by
      have hk1 := hk.trans (Nat.le_succ k)
      have hdec := affine_lag_decrease hobj hb heqAff hineqAff hl h2b hρσ
        (htail k hk).2.1 (htail k hk).2.2.1 (htail k hk).2.2.2 (hα k hk)
        (htail (k + 1) hk1).2.1 (htail (k + 1) hk1).2.2.1 (htail (k + 1) hk1).2.2.2
        (hα (k + 1) hk1)
      have hsq : 0 ≤ (1 / 2 : ℝ) * (l + σ - hobj.rho) * ‖S.d k‖ ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hdec.1.le) (sq_nonneg _)
      linarith [hdec.2.2]


/-- Affine-constraint specialization of `lag_subgradient_general` (`lem:lag-subgradient-1`,
`Algorithm_local.tex:403-501`). -/
theorem lag_subgradient_1 {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    (heqAff : ∀ i : ιEq, ∃ (a : E) (β : ℝ), ∀ x : E, P.eqCon i x = ⟪a, x⟫_ℝ + β)
    (hineqAff : ∀ j : ιIneq, ∃ (a : E) (β : ℝ), ∀ x : E, P.ineqCon j x = ⟪a, x⟫_ℝ + β)
    {σ l M_θ : ℝ} (hρσ : hobj.rho ≤ σ) :
    ∃ c_L > (0 : ℝ), ∀ k : ℕ,
      S.theta k ≤ M_θ → S.v k = 0 → S.w k = 0 → S.t k = 0 → S.alpha k = 1 →
      ∃ ξ ∈ limitingSubdiff (upperC2Potential P D σ l) (potentialTraj S σ k),
        ‖ξ‖ ≤ c_L * ‖S.d k‖ := by
  obtain ⟨c_L, hc_L_pos, hgen⟩ := lag_subgradient_general hobj hb
    (fun i ↦ by obtain ⟨_, _, hc⟩ := heqAff i; exact contDiff_of_affine hc)
    (fun j ↦ by obtain ⟨_, _, hc⟩ := hineqAff j; exact contDiff_of_affine hc)
    (M_lam := M_θ) (M_2 := 0) hρσ
    (fun i x _ ↦ by
      obtain ⟨_, _, hc⟩ := heqAff i; rw [fderiv_fderiv_of_affine hc x]
      exact ContinuousLinearMap.opNorm_le_bound _ le_rfl fun _ ↦
        (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun _ ↦ by simp).trans (by simp))
    (fun j x _ ↦ by
      obtain ⟨_, _, hc⟩ := hineqAff j; rw [fderiv_fderiv_of_affine hc x]
      exact ContinuousLinearMap.opNorm_le_bound _ le_rfl fun _ ↦
        (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun _ ↦ by simp).trans (by simp))
  exact ⟨c_L, hc_L_pos, fun k hθ hv hw ht hα ↦
    hgen k hv hw ht hα ((lambda_sqp_prop (S.theta_pos k) (S.kkt k)).2.2.1.trans hθ)⟩


end AffineAccumulationAndSubgrad

section LocalAffineConvergence

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

private lemma affine_tail_data {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    (heqAff : ∀ i : ιEq, ∃ (a : E) (β : ℝ), ∀ x : E, P.eqCon i x = ⟪a, x⟫_ℝ + β)
    (hineqAff : ∀ j : ιIneq, ∃ (a : E) (β : ℝ), ∀ x : E, P.ineqCon j x = ⟪a, x⟫_ℝ + β)
    {σ l : ℝ} (hl : 0 < l) (h2b : σ + l ≤ 2 * hb.b) (hbσ : σ ≤ hb.b) (hρσ : hobj.rho ≤ σ)
    {k₀ : ℕ} {thetaBar : ℝ}
    (htail : ∀ k ≥ k₀, S.theta k = thetaBar ∧ S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0) :
    (∀ k ≥ k₀, S.alpha k = 1) ∧
    (∃ c_L > (0 : ℝ), ∀ k ≥ k₀, ∃ ξ ∈ limitingSubdiff (upperC2Potential P D σ l)
      (potentialTraj S σ k), ‖ξ‖ ≤ c_L * ‖S.d k‖) ∧
    0 < l + σ - hobj.rho ∧
    (∀ k ≥ k₀, (1 / 2 : ℝ) * (l + σ - hobj.rho) * ‖S.d k‖ ^ 2 ≤
      (upperC2Potential P D σ l (potentialTraj S σ k)).toReal -
        (upperC2Potential P D σ l (potentialTraj S σ (k + 1))).toReal) ∧
    (∀ k ≥ k₀, upperC2Potential P D σ l (potentialTraj S σ k) ≠ ⊤) := by
  have hα k hk := (affine_step_size hobj hb heqAff hineqAff
    (hρσ.trans hbσ) (htail k hk).2.1 (htail k hk).2.2.1 (htail k hk).2.2.2).2
  obtain ⟨c_L, hc_L_pos, hlag⟩ := lag_subgradient_1 hobj hb heqAff hineqAff (M_θ := thetaBar) hρσ
  refine ⟨hα, ⟨c_L, hc_L_pos, fun k hk ↦
      hlag k (htail k hk).1.le (htail k hk).2.1 (htail k hk).2.2.1 (htail k hk).2.2.2 (hα k hk)⟩,
    by linarith, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk1 := hk.trans (Nat.le_succ k)
    exact (affine_lag_decrease hobj hb heqAff hineqAff hl h2b hρσ (htail k hk).2.1
      (htail k hk).2.2.1 (htail k hk).2.2.2 (hα k hk) (htail (k + 1) hk1).2.1
      (htail (k + 1) hk1).2.2.1 (htail (k + 1) hk1).2.2.2 (hα (k + 1) hk1)).2.2
  · rw [upperC2Potential_traj_toReal hobj S hρσ (hb.x_mem k)
      (mem_linearApproxSet_of_slacks_zero_of_alpha_one S
        (htail k hk).2.1 (htail k hk).2.2.1 (htail k hk).2.2.2 (hα k hk)) (hα k hk)]
    exact EReal.coe_ne_top _

/-- Full sequence convergence to a nonsmooth KKT point under `AsspAffine` (`thm:local-affine-KL`,
`Algorithm_local.tex:503-579`). -/
theorem local_affine_KL [ProperSpace E]
    {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    {σ l : ℝ} (hl : 0 < l) (h2b : σ + l ≤ 2 * hb.b) (hbσ : σ ≤ hb.b) (hρσ : hobj.rho ≤ σ)
    (haff : AsspAffine P D σ l) {k₀ : ℕ} {thetaBar : ℝ}
    (htail : ∀ k ≥ k₀, S.theta k = thetaBar ∧ S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0) :
    ∃ (xBar : E) (lamEqBar : ιEq → ℝ) (lamIneqBar : ιIneq → ℝ),
      Tendsto S.x atTop (𝓝 xBar) ∧ IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar := by
  rcases affine_tail_data hobj hb haff.eqCon_affine haff.ineqCon_affine hl h2b hbσ hρσ htail with
    ⟨hα, ⟨c_L, hc_L_pos, hsub⟩, hc_d_pos, hdec, _⟩
  exact local_KL_of_potential_descent hobj hc hb hρσ haff.potential_KL htail hα hc_d_pos hc_L_pos
    hsub hdec

/-- Corollary of `local_affine_KL` using `HasHysteresisPenaltyUpdate`, accumulation-point
feasibility, and MFCQ (`prop_large_k` + `local_affine_KL`). -/
theorem local_affine_KL_of_hysteresisPenaltyUpdate [ProperSpace E]
    {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) (hupd : HasHysteresisPenaltyUpdate S)
    (hAccumFeas : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.IsFeasible xBar)
    (hMFCQ : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.HasMFCQ xBar)
    {σ l : ℝ} (hl : 0 < l) (h2b : σ + l ≤ 2 * hb.b) (hbσ : σ ≤ hb.b) (hρσ : hobj.rho ≤ σ)
    (haff : AsspAffine P D σ l) :
    ∃ (xBar : E) (lamEqBar : ιEq → ℝ) (lamIneqBar : ιIneq → ℝ),
      Tendsto S.x atTop (𝓝 xBar) ∧ IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar := by
  obtain ⟨k₀, _, thetaBar, _, htail⟩ := prop_large_k hobj hc hb hupd hAccumFeas hMFCQ
  exact local_affine_KL hobj hc hb hl h2b hbσ hρσ haff htail

/-- R-linear convergence rate under `AsspAffine` and the Łojasiewicz exponent `α ∈ (0, 1 / 2]`
(`thm:local-affine-KL-2`, `Algorithm_local.tex:581-663`). -/
theorem local_affine_KL_2 [ProperSpace E]
    {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    {σ l : ℝ} (hl : 0 < l) (h2b : σ + l ≤ 2 * hb.b) (hbσ : σ ≤ hb.b) (hρσ : hobj.rho ≤ σ)
    (haff : AsspAffine P D σ l) {k₀ : ℕ} {thetaBar : ℝ}
    (htail : ∀ k ≥ k₀, S.theta k = thetaBar ∧ S.v k = 0 ∧ S.w k = 0 ∧ S.t k = 0)
    {α : ℝ} (hα_mem : α ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hloj : ∀ zBar : PotentialSpace E, MapClusterPt zBar atTop (potentialTraj S σ) →
      HasSubdiffLojasiewiczAt (upperC2Potential P D σ l) zBar α) :
    ∃ (xBar : E) (lamEqBar : ιEq → ℝ) (lamIneqBar : ιIneq → ℝ),
      IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar ∧
        Optimization.ConvergesRLinearlyTo S.x xBar := by
  rcases affine_tail_data hobj hb haff.eqCon_affine haff.ineqCon_affine hl h2b hbσ hρσ htail with
    ⟨hα, ⟨c_L, hc_L_pos, hsub⟩, hc_d_pos, hdec, _⟩
  exact local_rate_2_of_potential_descent hobj hc hb hρσ haff.potential_KL htail hα hc_d_pos
    hc_L_pos hsub hdec hα_mem hloj

/-- Corollary of `local_affine_KL_2` under `HasHysteresisPenaltyUpdate`, accumulation-point
feasibility, and MFCQ. -/
theorem local_affine_KL_2_of_hysteresisPenaltyUpdate [ProperSpace E]
    {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) (hupd : HasHysteresisPenaltyUpdate S)
    (hAccumFeas : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.IsFeasible xBar)
    (hMFCQ : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.HasMFCQ xBar)
    {σ l : ℝ} (hl : 0 < l) (h2b : σ + l ≤ 2 * hb.b) (hbσ : σ ≤ hb.b) (hρσ : hobj.rho ≤ σ)
    (haff : AsspAffine P D σ l) {α : ℝ} (hα_mem : α ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hloj : ∀ zBar : PotentialSpace E, MapClusterPt zBar atTop (potentialTraj S σ) →
      HasSubdiffLojasiewiczAt (upperC2Potential P D σ l) zBar α) :
    ∃ (xBar : E) (lamEqBar : ιEq → ℝ) (lamIneqBar : ιIneq → ℝ),
      IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar ∧
        Optimization.ConvergesRLinearlyTo S.x xBar := by
  obtain ⟨k₀, _, thetaBar, _, htail⟩ := prop_large_k hobj hc hb hupd hAccumFeas hMFCQ
  exact local_affine_KL_2 hobj hc hb hl h2b hbσ hρσ haff htail hα_mem hloj

end LocalAffineConvergence

end

end Papers.arxiv_2310_19286
