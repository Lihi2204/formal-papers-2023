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

public import Papers.arxiv_2310_19286.Defs

/-!
# Finite Termination, Dual Multiplier Bounds, and Line-Search Descent (`arXiv:2310.19286`)

Formalizes the subproblem optimality and line-search descent lemmas of Section 3 (`Algorithm2.tex`):
- Finite termination at a nonsmooth KKT point when `(d_k, v_k, w_k, t_k) = 0` or `d_k = 0`,
  `v(x_k) = 0`;
- Dual multiplier bounds and exact boundary values on inconsistent constraints (`lambda_sqp_prop`);
- Linearized-step bounds for equalities (`line_search_eqcons`), inequalities
  (`line_search_ineqcons`), and exact `ℓ₁` merit descent with Armijo step acceptance
  (`line_search_merit`, `lineSearchCondAt_of_le`, `exists_lineSearchCondAt_pow`).
-/

namespace Papers.arxiv_2310_19286

@[expose] public section

open Filter Set Optimization VariationalAnalysis
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

section LineSearchLemmas

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Finite termination at a nonsmooth KKT point (`alg:sqp` line 5): if a KKT tuple of the relaxed
QP has `(d, v, w, t) = 0` with `g ∈ clarkeGradSubdiff P.obj x`, then `(x, lamEq, lamIneq)` is an
`IsNonsmoothKKTPoint` of `P`. -/
theorem isNonsmoothKKTPoint_of_isRelaxedQPKKT_zero {P : NonlinearProgram E ιEq ιIneq}
    {x g : E} {B : E →L[ℝ] E} {theta : ℝ} {lamEq : ιEq → ℝ} {lamIneq : ιIneq → ℝ}
    {p q : ιEq → ℝ} {r : ιIneq → ℝ} (hg : g ∈ clarkeGradSubdiff P.obj x)
    (hkkt : IsRelaxedQPKKT P x g B theta 0 0 0 0 lamEq lamIneq p q r) :
    IsNonsmoothKKTPoint P x lamEq lamIneq := by
  rcases hkkt with ⟨hstat, heq, hcomp_ineq, hnn_ineq, _, _, _, _, _, _⟩
  refine ⟨⟨g, hg, ?_⟩, ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun j ↦ ?_, fun j ↦ (hnn_ineq j).1⟩
  · simpa only [map_zero, add_zero] using hstat
  · simpa only [inner_zero_right, add_zero, Pi.zero_apply, sub_zero] using heq i
  · simpa only [inner_zero_right, add_zero, Pi.zero_apply] using (hnn_ineq j).2
  · simpa only [inner_zero_right, add_zero, Pi.zero_apply] using hcomp_ineq j

/-- Corollary for `SQPIteration`: when step `k` yields `(d_k, v_k, w_k, t_k) = 0`, `x_k` is a
nonsmooth KKT point of `P`. -/
theorem finite_termination_isNonsmoothKKTPoint {P : NonlinearProgram E ιEq ιIneq}
    (S : SQPIteration P) {k : ℕ} (hd : S.d k = 0) (hv : S.v k = 0) (hw : S.w k = 0)
    (ht : S.t k = 0) :
    IsNonsmoothKKTPoint P (S.x k) (S.lamEq k) (S.lamIneq k) := by
  refine isNonsmoothKKTPoint_of_isRelaxedQPKKT_zero (B := S.B k) (theta := S.theta k)
    (p := S.p k) (q := S.q k) (r := S.r k) (S.g_mem k) ?_
  have hkkt := S.kkt k
  rwa [hd, hv, hw, ht] at hkkt

/-- Finite termination when `d_k = 0` and `v(x_k) = 0` (`alg:sqp` line 5 with `ε = ε_c = 0`):
feasibility plus `d_k = 0` forces `v_k = w_k = 0` and `t_k = 0`, yielding a nonsmooth KKT point.
-/
theorem finite_termination_of_constraintViolation_zero {P : NonlinearProgram E ιEq ιIneq}
    (S : SQPIteration P) {k : ℕ} (hd : S.d k = 0)
    (hv0 : constraintViolation P (S.x k) = 0) :
    IsNonsmoothKKTPoint P (S.x k) (S.lamEq k) (S.lamIneq k) := by
  have hfeas : P.IsFeasible (S.x k) := (constraintViolation_eq_zero_iff P (S.x k)).1 hv0
  have hθ := S.theta_pos k
  rcases S.kkt k with ⟨_, heq, hcomp_ineq, _, hpq, hr_eq, hcomp_eq, hcomp_t, _, hnn_t⟩
  have hv_zero : S.v k = 0 := by
    ext i
    have hvw : S.v k i = S.w k i := by
      have hi := heq i
      rw [hfeas.1 i, hd, inner_zero_right, zero_add] at hi
      linarith
    by_contra hne
    have hp0 : S.p k i = 0 := (mul_eq_zero.1 (hcomp_eq i).1).resolve_right hne
    have hq0 : S.q k i = 0 := (mul_eq_zero.1 (hcomp_eq i).2).resolve_right (hvw ▸ hne)
    linarith [(hpq i).1, (hpq i).2]
  have hw_zero : S.w k = 0 := by
    ext i
    have hi := heq i
    rw [hfeas.1 i, hd, inner_zero_right, zero_add, hv_zero, Pi.zero_apply, sub_zero] at hi
    exact neg_eq_zero.1 (by linarith)
  have ht_zero : S.t k = 0 := by
    ext j
    by_contra hne
    have hr0 : S.r k j = 0 := (mul_eq_zero.1 (hcomp_t j)).resolve_right hne
    have hlam : S.lamIneq k j = S.theta k := by linarith [hr_eq j]
    have hc := hcomp_ineq j
    rw [hlam, hd, inner_zero_right, add_zero] at hc
    have hsum : P.ineqCon j (S.x k) + S.t k j = 0 := (mul_eq_zero.1 hc).resolve_left hθ.ne'
    have ht_pos : 0 < S.t k j := lt_of_le_of_ne (hnn_t j).1 (Ne.symm hne)
    linarith [hfeas.2 j]
  exact finite_termination_isNonsmoothKKTPoint S hd hv_zero hw_zero ht_zero

/-- Dual multiplier bounds and exact values on inconsistent constraints (`lem:lambda-sqp-prop`). -/
theorem lambda_sqp_prop {P : NonlinearProgram E ιEq ιIneq} {x g : E} {B : E →L[ℝ] E}
    {theta : ℝ} (htheta : 0 < theta) {d : E} {v w : ιEq → ℝ} {t : ιIneq → ℝ}
    {lamEq : ιEq → ℝ} {lamIneq : ιIneq → ℝ} {p q : ιEq → ℝ} {r : ιIneq → ℝ}
    (hkkt : IsRelaxedQPKKT P x g B theta d v w t lamEq lamIneq p q r) :
    (∀ i : ιEq, |lamEq i| ≤ theta) ∧
    (∀ j : ιIneq, 0 ≤ lamIneq j ∧ lamIneq j ≤ theta) ∧
    multSupNorm lamEq lamIneq ≤ theta ∧
    (∀ i ∈ inconsistentEq v w, v i * w i = 0 ∧ lamEq i = -eqConstraintSign P x i d * theta) ∧
    (∀ j ∈ inconsistentIneq t, lamIneq j = theta) := by
  rcases hkkt with ⟨_, heq, _, hnn_ineq, hpq, hr_eq, hcomp_eq, hcomp_t, hnn_eq, hnn_t⟩
  have hlamEq_bd : ∀ i : ιEq, |lamEq i| ≤ theta := fun i ↦
    abs_le.2 ⟨by linarith [(hpq i).1, (hnn_eq i).2.2.1],
      by linarith [(hpq i).2, (hnn_eq i).2.2.2]⟩
  have hlamIneq_bd : ∀ j : ιIneq, 0 ≤ lamIneq j ∧ lamIneq j ≤ theta := fun j ↦
    ⟨(hnn_ineq j).1, by linarith [hr_eq j, (hnn_t j).2]⟩
  have hsup_le : multSupNorm lamEq lamIneq ≤ theta := by
    refine max_le ?_ ?_
    · have hle : Finset.univ.sup (fun i ↦ ‖lamEq i‖₊) ≤ ⟨theta, htheta.le⟩ :=
        Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.1 (by
          change ‖lamEq i‖ ≤ theta
          simpa using hlamEq_bd i)
      exact_mod_cast hle
    · have hle : Finset.univ.sup (fun j ↦ ‖lamIneq j‖₊) ≤ ⟨theta, htheta.le⟩ :=
        Finset.sup_le fun j _ ↦ NNReal.coe_le_coe.1 (by
          change ‖lamIneq j‖ ≤ theta
          rw [Real.norm_of_nonneg (hlamIneq_bd j).1]
          exact (hlamIneq_bd j).2)
      exact_mod_cast hle
  have hincEq : ∀ i ∈ inconsistentEq v w,
      v i * w i = 0 ∧ lamEq i = -eqConstraintSign P x i d * theta := by
    intro i hi
    rw [mem_inconsistentEq] at hi
    have hvi_nn := (hnn_eq i).1
    have hwi_nn := (hnn_eq i).2.1
    have hp_i := (hpq i).1
    have hq_i := (hpq i).2
    have hcp := (hcomp_eq i).1
    have hcq := (hcomp_eq i).2
    have heqi := heq i
    rcases hi with hv_ne | hw_ne
    · have hv_pos : 0 < v i := lt_of_le_of_ne hvi_nn (Ne.symm hv_ne)
      have hp0 : p i = 0 := (mul_eq_zero.1 hcp).resolve_right hv_ne
      have hlam : lamEq i = -theta := by linarith
      have hq_pos : 0 < q i := by linarith
      have hw0 : w i = 0 := (mul_eq_zero.1 hcq).resolve_left hq_pos.ne'
      have hlin_pos : 0 < P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ := by linarith
      have hsign : eqConstraintSign P x i d = 1 := eqConstraintSign_eq_one_iff.2 hlin_pos
      refine ⟨by rw [hw0, mul_zero], ?_⟩
      rw [hsign, hlam]; ring
    · have hw_pos : 0 < w i := lt_of_le_of_ne hwi_nn (Ne.symm hw_ne)
      have hq0 : q i = 0 := (mul_eq_zero.1 hcq).resolve_right hw_ne
      have hlam : lamEq i = theta := by linarith
      have hp_pos : 0 < p i := by linarith
      have hv0 : v i = 0 := (mul_eq_zero.1 hcp).resolve_left hp_pos.ne'
      have hlin_neg : P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ < 0 := by linarith
      have hsign : eqConstraintSign P x i d = -1 := eqConstraintSign_eq_neg_one_iff.2 hlin_neg
      refine ⟨by rw [hv0, zero_mul], ?_⟩
      rw [hsign, hlam]; ring
  have hincIneq : ∀ j ∈ inconsistentIneq t, lamIneq j = theta := by
    intro j hj
    rw [mem_inconsistentIneq] at hj
    have hr0 : r j = 0 := (mul_eq_zero.1 (hcomp_t j)).resolve_right hj.ne'
    linarith [hr_eq j]
  exact ⟨hlamEq_bd, hlamIneq_bd, hsup_le, hincEq, hincIneq⟩

private lemma abs_eqCon_lin_eq_add_slack {P : NonlinearProgram E ιEq ιIneq} {x g : E}
    {B : E →L[ℝ] E} {theta : ℝ} (htheta : 0 < theta) {d : E} {v w : ιEq → ℝ} {t : ιIneq → ℝ}
    {lamEq : ιEq → ℝ} {lamIneq : ιIneq → ℝ} {p q : ιEq → ℝ} {r : ιIneq → ℝ}
    (hkkt : IsRelaxedQPKKT P x g B theta d v w t lamEq lamIneq p q r) (i : ιEq) :
    |P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ| = v i + w i := by
  have heqi : P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ = v i - w i := by linarith [hkkt.2.1 i]
  have hnn := hkkt.2.2.2.2.2.2.2.2.1 i
  rw [heqi]
  by_cases hi : i ∈ inconsistentEq v w
  · have hvw := ((lambda_sqp_prop htheta hkkt).2.2.2.1 i hi).1
    rcases mul_eq_zero.1 hvw with hv0 | hw0
    · rw [hv0, zero_sub, zero_add, abs_neg, abs_of_nonneg hnn.2.1]
    · rw [hw0, sub_zero, add_zero, abs_of_nonneg hnn.1]
  · simp only [mem_inconsistentEq, not_or, not_ne_iff] at hi
    rw [hi.1, hi.2]; simp

/-- Slack-form equality constraint decrease along a step `α ∈ [0, 1]` (`eqn:sqp-c-ls-pf-2`). -/
theorem line_search_eqcons_slack {P : NonlinearProgram E ιEq ιIneq}
    (hc : HasLipschitzConstraintGradients P) {x g : E} {B : E →L[ℝ] E} {theta : ℝ}
    (htheta : 0 < theta) {d : E} {v w : ιEq → ℝ} {t : ιIneq → ℝ}
    {lamEq : ιEq → ℝ} {lamIneq : ιIneq → ℝ} {p q : ιEq → ℝ} {r : ιIneq → ℝ}
    (hkkt : IsRelaxedQPKKT P x g B theta d v w t lamEq lamIneq p q r)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ∑ i : ιEq, |P.eqCon i (x + α • d)| ≤
      (1 - α) * (∑ i : ιEq, |P.eqCon i x|) + α * (∑ i : ιEq, (v i + w i)) +
        (((Fintype.card ιEq : ℝ) * hc.H) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  have hterm : ∀ i : ιEq, |P.eqCon i (x + α • d)| ≤
      (1 - α) * |P.eqCon i x| + α * (v i + w i) + (hc.H / 2) * α ^ 2 * ‖d‖ ^ 2 := by
    intro i
    have htay := hc.eqCon_taylor_bound i x d hα.1
    have h1 : |P.eqCon i (x + α • d)| ≤ |P.eqCon i x + α * ⟪∇ (P.eqCon i) x, d⟫_ℝ| +
        (hc.H / 2) * α ^ 2 * ‖d‖ ^ 2 := by
      have hid : P.eqCon i (x + α • d) = (P.eqCon i x + α * ⟪∇ (P.eqCon i) x, d⟫_ℝ) +
          (P.eqCon i (x + α • d) - P.eqCon i x - α * ⟪∇ (P.eqCon i) x, d⟫_ℝ) := by ring
      calc |P.eqCon i (x + α • d)|
          ≤ |P.eqCon i x + α * ⟪∇ (P.eqCon i) x, d⟫_ℝ| +
              |P.eqCon i (x + α • d) - P.eqCon i x - α * ⟪∇ (P.eqCon i) x, d⟫_ℝ| := by
            conv_lhs => rw [hid]
            exact abs_add_le _ _
        _ ≤ _ := add_le_add le_rfl htay
    have hconv : |P.eqCon i x + α * ⟪∇ (P.eqCon i) x, d⟫_ℝ| ≤
        (1 - α) * |P.eqCon i x| + α * (v i + w i) := by
      have hid2 : P.eqCon i x + α * ⟪∇ (P.eqCon i) x, d⟫_ℝ =
          (1 - α) * P.eqCon i x + α * (P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ) := by ring
      rw [hid2]
      calc |(1 - α) * P.eqCon i x + α * (P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ)|
          ≤ |(1 - α) * P.eqCon i x| + |α * (P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ)| :=
            abs_add_le _ _
        _ = (1 - α) * |P.eqCon i x| + α * |P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hα.2), abs_of_nonneg hα.1]
        _ = (1 - α) * |P.eqCon i x| + α * (v i + w i) := by
            rw [abs_eqCon_lin_eq_add_slack htheta hkkt i]
    linarith
  calc ∑ i : ιEq, |P.eqCon i (x + α • d)|
      ≤ ∑ i : ιEq, ((1 - α) * |P.eqCon i x| + α * (v i + w i) +
          (hc.H / 2) * α ^ 2 * ‖d‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (1 - α) * (∑ i : ιEq, |P.eqCon i x|) + α * (∑ i : ιEq, (v i + w i)) +
          (((Fintype.card ιEq : ℝ) * hc.H) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring

/-- Slack-form inequality constraint decrease along a step `α ∈ [0, 1]` (`eqn:sqp-ineq-ls-pf-2`). -/
theorem line_search_ineqcons_slack {P : NonlinearProgram E ιEq ιIneq}
    (hc : HasLipschitzConstraintGradients P) {x g : E} {B : E →L[ℝ] E} {theta : ℝ} {d : E}
    {v w : ιEq → ℝ} {t : ιIneq → ℝ} {lamEq : ιEq → ℝ} {lamIneq : ιIneq → ℝ}
    {p q : ιEq → ℝ} {r : ιIneq → ℝ}
    (hkkt : IsRelaxedQPKKT P x g B theta d v w t lamEq lamIneq p q r)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ∑ j : ιIneq, max 0 (-P.ineqCon j (x + α • d)) ≤
      (1 - α) * (∑ j : ιIneq, max 0 (-P.ineqCon j x)) + α * (∑ j : ιIneq, t j) +
        (((Fintype.card ιIneq : ℝ) * hc.H) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
  have hterm : ∀ j : ιIneq, max 0 (-P.ineqCon j (x + α • d)) ≤
      (1 - α) * max 0 (-P.ineqCon j x) + α * t j + (hc.H / 2) * α ^ 2 * ‖d‖ ^ 2 := by
    intro j
    have htay := (abs_le.1 (hc.ineqCon_taylor_bound j x d hα.1)).1
    have hneg_le : -P.ineqCon j (x + α • d) ≤
        -(P.ineqCon j x + α * ⟪∇ (P.ineqCon j) x, d⟫_ℝ) + (hc.H / 2) * α ^ 2 * ‖d‖ ^ 2 := by
      linarith
    have hlin_le : -(P.ineqCon j x + ⟪∇ (P.ineqCon j) x, d⟫_ℝ) ≤ t j := by
      linarith [(hkkt.2.2.2.1 j).2]
    have hid : -(P.ineqCon j x + α * ⟪∇ (P.ineqCon j) x, d⟫_ℝ) =
        (1 - α) * (-P.ineqCon j x) + α * (-(P.ineqCon j x + ⟪∇ (P.ineqCon j) x, d⟫_ℝ)) := by
      ring
    have hrhs_le : -P.ineqCon j (x + α • d) ≤
        (1 - α) * max 0 (-P.ineqCon j x) + α * t j + (hc.H / 2) * α ^ 2 * ‖d‖ ^ 2 := by
      have h1 : (1 - α) * (-P.ineqCon j x) ≤ (1 - α) * max 0 (-P.ineqCon j x) :=
        mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.2 hα.2)
      have h2 : α * (-(P.ineqCon j x + ⟪∇ (P.ineqCon j) x, d⟫_ℝ)) ≤ α * t j :=
        mul_le_mul_of_nonneg_left hlin_le hα.1
      linarith
    have hnn_rhs : 0 ≤ (1 - α) * max 0 (-P.ineqCon j x) + α * t j +
        (hc.H / 2) * α ^ 2 * ‖d‖ ^ 2 := by
      have htj := (hkkt.2.2.2.2.2.2.2.2.2 j).1
      have hH := hc.H_nonneg
      have h1 := mul_nonneg (sub_nonneg.2 hα.2) (le_max_left 0 (-P.ineqCon j x))
      have h2 := mul_nonneg hα.1 htj
      have h3 : 0 ≤ (hc.H / 2) * α ^ 2 * ‖d‖ ^ 2 :=
        mul_nonneg (mul_nonneg (div_nonneg hH zero_le_two) (sq_nonneg α)) (sq_nonneg ‖d‖)
      linarith
    exact max_le hnn_rhs hrhs_le
  calc ∑ j : ιIneq, max 0 (-P.ineqCon j (x + α • d))
      ≤ ∑ j : ιIneq, ((1 - α) * max 0 (-P.ineqCon j x) + α * t j +
          (hc.H / 2) * α ^ 2 * ‖d‖ ^ 2) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (1 - α) * (∑ j : ιIneq, max 0 (-P.ineqCon j x)) + α * (∑ j : ιIneq, t j) +
          (((Fintype.card ιIneq : ℝ) * hc.H) / 2) * α ^ 2 * ‖d‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring

private lemma sum_lamEq_inner_grad_le {P : NonlinearProgram E ιEq ιIneq}
    {x g : E} {B : E →L[ℝ] E} {theta : ℝ} (htheta : 0 < theta) {d : E}
    {v w : ιEq → ℝ} {t : ιIneq → ℝ} {lamEq : ιEq → ℝ} {lamIneq : ιIneq → ℝ}
    {p q : ιEq → ℝ} {r : ιIneq → ℝ}
    (hkkt : IsRelaxedQPKKT P x g B theta d v w t lamEq lamIneq p q r) :
    ∑ i : ιEq, lamEq i * ⟪∇ (P.eqCon i) x, d⟫_ℝ ≤
      theta * ((∑ i : ιEq, |P.eqCon i x|) - ∑ i : ιEq, (v i + w i)) := by
  have hprop := lambda_sqp_prop htheta hkkt
  rcases hkkt with ⟨_, heq, _, _, hpq, _, hcomp_eq, _, _, _⟩
  have heq_term : ∀ i : ιEq, lamEq i * ⟪∇ (P.eqCon i) x, d⟫_ℝ ≤
      theta * (|P.eqCon i x| - (v i + w i)) := fun i ↦ by
    have hd_i : ⟪∇ (P.eqCon i) x, d⟫_ℝ = v i - w i - P.eqCon i x := by linarith [heq i]
    have hp_v : lamEq i * v i = -theta * v i := by
      linear_combination (v i) * (hpq i).1 + (hcomp_eq i).1
    have hq_w : -lamEq i * w i = -theta * w i := by
      linear_combination (w i) * (hpq i).2 + (hcomp_eq i).2
    have habs : -lamEq i * P.eqCon i x ≤ theta * |P.eqCon i x| :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_right (hprop.1 i) (abs_nonneg _)
    rw [hd_i]; linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ heq_term i
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using hsum

private lemma sum_lamIneq_inner_grad_le {P : NonlinearProgram E ιEq ιIneq}
    {x g : E} {B : E →L[ℝ] E} {theta : ℝ} (htheta : 0 < theta) {d : E}
    {v w : ιEq → ℝ} {t : ιIneq → ℝ} {lamEq : ιEq → ℝ} {lamIneq : ιIneq → ℝ}
    {p q : ιEq → ℝ} {r : ιIneq → ℝ}
    (hkkt : IsRelaxedQPKKT P x g B theta d v w t lamEq lamIneq p q r) :
    ∑ j : ιIneq, lamIneq j * ⟪∇ (P.ineqCon j) x, d⟫_ℝ ≤
      theta * ((∑ j : ιIneq, max 0 (-P.ineqCon j x)) - ∑ j : ιIneq, t j) := by
  have hprop := lambda_sqp_prop htheta hkkt
  rcases hkkt with ⟨_, _, hcomp_ineq, _, _, hr_eq, _, hcomp_t, _, _⟩
  have hineq_term : ∀ j : ιIneq, lamIneq j * ⟪∇ (P.ineqCon j) x, d⟫_ℝ ≤
      theta * (max 0 (-P.ineqCon j x) - t j) := fun j ↦ by
    have hcomp_j : lamIneq j * ⟪∇ (P.ineqCon j) x, d⟫_ℝ =
        lamIneq j * (-P.ineqCon j x) - lamIneq j * t j := by linarith [hcomp_ineq j]
    have hr_t : -lamIneq j * t j = -theta * t j := by
      linear_combination (t j) * hr_eq j + hcomp_t j
    have hmax_le : lamIneq j * (-P.ineqCon j x) ≤ theta * max 0 (-P.ineqCon j x) :=
      (mul_le_mul_of_nonneg_left (le_max_right 0 _) (hprop.2.1 j).1).trans
        (mul_le_mul_of_nonneg_right (hprop.2.1 j).2 (le_max_left 0 _))
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hineq_term j
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using hsum

/-- Lemma 3.6 (`lem:line-search-eqcons`, `eqn:line-search-cons-eq`, `Algorithm2.tex:253-263`):
exact multiplier-form equality constraint decrease along a step `α ∈ [0, 1]` with
`c_h^e = |ℰ| * H`. -/
theorem line_search_eqcons {P : NonlinearProgram E ιEq ιIneq}
    (hc : HasLipschitzConstraintGradients P) {x g : E} {B : E →L[ℝ] E} {theta : ℝ}
    (htheta : 0 < theta) {d : E} {v w : ιEq → ℝ} {t : ιIneq → ℝ}
    {lamEq : ιEq → ℝ} {lamIneq : ιIneq → ℝ} {p q : ιEq → ℝ} {r : ιIneq → ℝ}
    (hkkt : IsRelaxedQPKKT P x g B theta d v w t lamEq lamIneq p q r)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    -(1 / 2 : ℝ) * theta * α ^ 2 * ((Fintype.card ιEq : ℝ) * hc.H) * ‖d‖ ^ 2 ≤
      theta * (∑ i : ιEq, |P.eqCon i x|) - theta * (∑ i : ιEq, |P.eqCon i (x + α • d)|) -
        α * (∑ i : ιEq, lamEq i * ⟪∇ (P.eqCon i) x, d⟫_ℝ) := by
  have hsl := mul_le_mul_of_nonneg_left (line_search_eqcons_slack hc htheta hkkt hα) htheta.le
  have hlam := mul_le_mul_of_nonneg_left (sum_lamEq_inner_grad_le htheta hkkt) hα.1
  linarith

/-- Lemma 3.7 (`lem:line-search-ineqcons`, `eqn:line-search-cons-ineq`, `Algorithm2.tex:345-356`):
exact multiplier-form inequality constraint decrease along a step `α ∈ [0, 1]` with
`c_h^i = |ℐ| * H`. -/
theorem line_search_ineqcons {P : NonlinearProgram E ιEq ιIneq}
    (hc : HasLipschitzConstraintGradients P) {x g : E} {B : E →L[ℝ] E} {theta : ℝ}
    (htheta : 0 < theta) {d : E} {v w : ιEq → ℝ} {t : ιIneq → ℝ}
    {lamEq : ιEq → ℝ} {lamIneq : ιIneq → ℝ} {p q : ιEq → ℝ} {r : ιIneq → ℝ}
    (hkkt : IsRelaxedQPKKT P x g B theta d v w t lamEq lamIneq p q r)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    -(1 / 2 : ℝ) * α ^ 2 * theta * ((Fintype.card ιIneq : ℝ) * hc.H) * ‖d‖ ^ 2 ≤
      theta * (∑ j : ιIneq, max 0 (-P.ineqCon j x)) -
        theta * (∑ j : ιIneq, max 0 (-P.ineqCon j (x + α • d))) -
        α * (∑ j : ιIneq, lamIneq j * ⟪∇ (P.ineqCon j) x, d⟫_ℝ) := by
  have hsl := mul_le_mul_of_nonneg_left (line_search_ineqcons_slack hc hkkt hα) htheta.le
  have hlam := mul_le_mul_of_nonneg_left (sum_lamIneq_inner_grad_le htheta hkkt) hα.1
  linarith

private lemma inner_g_d_add_merit_model_le {P : NonlinearProgram E ιEq ιIneq}
    {x g : E} {B : E →L[ℝ] E} (hB_symm : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ)
    {theta : ℝ} (htheta : 0 < theta) {d : E} {v w : ιEq → ℝ} {t : ιIneq → ℝ}
    {lamEq : ιEq → ℝ} {lamIneq : ιIneq → ℝ} {p q : ιEq → ℝ} {r : ιIneq → ℝ}
    (hkkt : IsRelaxedQPKKT P x g B theta d v w t lamEq lamIneq p q r) :
    ⟪g, d⟫_ℝ + theta * ((∑ i, (v i + w i)) + (∑ j, t j) - constraintViolation P x) ≤
      -⟪d, B d⟫_ℝ := by
  have hstat := hkkt.1
  have h0 : g = -B d + (∑ i, lamEq i • ∇ (P.eqCon i) x) +
      (∑ j, lamIneq j • ∇ (P.ineqCon j) x) := by
    have hs := sub_eq_zero.1 (by rwa [sub_sub] at hstat)
    calc g = (g + B d) - B d := by abel
      _ = (∑ i, lamEq i • ∇ (P.eqCon i) x) + (∑ j, lamIneq j • ∇ (P.ineqCon j) x) - B d := by
          rw [hs]
      _ = -B d + (∑ i, lamEq i • ∇ (P.eqCon i) x) + (∑ j, lamIneq j • ∇ (P.ineqCon j) x) := by
          abel
  have hgd : ⟪g, d⟫_ℝ = -⟪d, B d⟫_ℝ + (∑ i, lamEq i * ⟪∇ (P.eqCon i) x, d⟫_ℝ) +
      (∑ j, lamIneq j * ⟪∇ (P.ineqCon j) x, d⟫_ℝ) := by
    rw [h0, inner_add_left, inner_add_left, inner_neg_left, hB_symm d d, sum_inner, sum_inner]
    simp only [real_inner_smul_left]
  have hsum_eq := sum_lamEq_inner_grad_le htheta hkkt
  have hsum_ineq := sum_lamIneq_inner_grad_le htheta hkkt
  rw [constraintViolation_def]
  linarith

/-- Merit decrease model and sufficient-decrease step-size threshold (`lem:line-search-merit`). -/
theorem line_search_merit {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {x g : E} {B : E →L[ℝ] E} {theta rho : ℝ} (hrho : rho = hobj.rho)
    (hB_symm : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ) (htheta : 0 < theta)
    {d : E} {v w : ιEq → ℝ} {t : ιIneq → ℝ} {lamEq : ιEq → ℝ} {lamIneq : ιIneq → ℝ}
    {p q : ιEq → ℝ} {r : ιIneq → ℝ}
    (hg : g ∈ clarkeGradSubdiff P.obj x)
    (hkkt : IsRelaxedQPKKT P x g B theta d v w t lamEq lamIneq p q r)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hx : x ∈ D) (hxα : x + α • d ∈ D) :
    meritFun P (x + α • d) theta - meritFun P x theta ≤
      -α * ⟪d, B d⟫_ℝ +
        ((rho + theta * (((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H)) / 2) *
          α ^ 2 * ‖d‖ ^ 2 := by
  subst hrho
  have hf_le : P.obj (x + α • d) - P.obj x ≤
      α * ⟪g, d⟫_ℝ + (hobj.rho / 2) * α ^ 2 * ‖d‖ ^ 2 := by
    have hb := hobj.subgradient_bound hx hxα hg
    rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg hα.1, mul_pow] at hb
    linarith
  have heq_le := line_search_eqcons_slack hc htheta hkkt hα
  have hineq_le := line_search_ineqcons_slack hc hkkt hα
  have hv_le : constraintViolation P (x + α • d) - constraintViolation P x ≤
      α * ((∑ i, (v i + w i)) + (∑ j, t j) - constraintViolation P x) +
        ((((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H) / 2) *
          α ^ 2 * ‖d‖ ^ 2 := by
    rw [constraintViolation_def, constraintViolation_def]
    push_cast
    linarith
  have hθv_le := mul_le_mul_of_nonneg_left hv_le htheta.le
  have hmodel := mul_le_mul_of_nonneg_left
    (inner_g_d_add_merit_model_le hB_symm htheta hkkt) hα.1
  rw [meritFun_def, meritFun_def]
  linarith

/-- Line-search acceptance condition holds whenever `α ∈ (0, 1]` satisfies the uniform
Armijo threshold (`lem:line-search-merit` + `alg:sqp` line 5). -/
theorem lineSearchCondAt_of_le {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) (k : ℕ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hα_le : α ≤ (2 - S.eta) * hb.b /
      (hobj.rho + S.theta k * (((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H))) :
    LineSearchCondAt P S.B S.theta S.x S.d S.eta k α := by
  let c_h : ℝ := ((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H
  have hc_h_nn : 0 ≤ c_h := mul_nonneg (Nat.cast_nonneg _) hc.H_nonneg
  have hden_pos : 0 < hobj.rho + S.theta k * c_h :=
    add_pos_of_pos_of_nonneg hobj.rho_pos (mul_nonneg (S.theta_pos k).le hc_h_nn)
  have hdiff := line_search_merit hobj hc rfl (hb.B_symm k) (S.theta_pos k)
    (S.g_mem k) (S.kkt k) ⟨hα0, hα1⟩ (hb.x_mem k)
    (hb.x_add_smul_d_mem hobj.isConvex_D k hα0 hα1)
  have hmul : (hobj.rho + S.theta k * c_h) * α ≤ (2 - S.eta) * hb.b := by
    simpa [mul_comm] using (le_div_iff₀ hden_pos).1 hα_le
  have hquad_le : ((hobj.rho + S.theta k * c_h) / 2) * α ^ 2 * ‖S.d k‖ ^ 2 ≤
      ((2 - S.eta) / 2) * α * (hb.b * ‖S.d k‖ ^ 2) := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * α * ‖S.d k‖ ^ 2 := by positivity
    calc ((hobj.rho + S.theta k * c_h) / 2) * α ^ 2 * ‖S.d k‖ ^ 2
        = ((hobj.rho + S.theta k * c_h) * α) * ((1 / 2) * α * ‖S.d k‖ ^ 2) := by ring
      _ ≤ ((2 - S.eta) * hb.b) * ((1 / 2) * α * ‖S.d k‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hmul hnn
      _ = ((2 - S.eta) / 2) * α * (hb.b * ‖S.d k‖ ^ 2) := by ring
  have hcoerc : ((2 - S.eta) / 2) * α * (hb.b * ‖S.d k‖ ^ 2) ≤
      ((2 - S.eta) / 2) * α * ⟪S.d k, S.B k (S.d k)⟫_ℝ := by
    have h2eta : 0 ≤ (2 - S.eta) / 2 := by linarith [S.eta_mem.2]
    exact mul_le_mul_of_nonneg_left (hb.B_coercive k (S.d k)) (mul_nonneg h2eta hα0)
  have hfinal : -α * ⟪S.d k, S.B k (S.d k)⟫_ℝ +
      ((hobj.rho + S.theta k * c_h) / 2) * α ^ 2 * ‖S.d k‖ ^ 2 ≤
      -(S.eta * α * (1 / 2) * ⟪S.d k, S.B k (S.d k)⟫_ℝ) := by
    have : ((2 - S.eta) / 2) * α * ⟪S.d k, S.B k (S.d k)⟫_ℝ =
        α * ⟪S.d k, S.B k (S.d k)⟫_ℝ - S.eta * α * (1 / 2) * ⟪S.d k, S.B k (S.d k)⟫_ℝ := by ring
    linarith [hquad_le, hcoerc]
  rw [lineSearchCondAt_def]
  linarith [hdiff, hfinal]

/-- Finite termination of Armijo backtracking (`lem:line-search-merit`): for every `k`,
step 8 finds `m : ℕ` with `LineSearchCondAt P S.B S.theta S.x S.d S.eta k (S.tauAlpha ^ m)`. -/
theorem exists_lineSearchCondAt_pow {P : NonlinearProgram E ιEq ιIneq} {O D : Set E}
    (hobj : HasUpperC2Objective P O D) (hc : HasLipschitzConstraintGradients P)
    {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S) (k : ℕ) :
    ∃ m : ℕ, LineSearchCondAt P S.B S.theta S.x S.d S.eta k (S.tauAlpha ^ m) := by
  let c_h : ℝ := ((Fintype.card ιEq + Fintype.card ιIneq : ℕ) : ℝ) * hc.H
  let thresh : ℝ := (2 - S.eta) * hb.b / (hobj.rho + S.theta k * c_h)
  have hthresh_pos : 0 < thresh := by
    have h2eta : 0 < 2 - S.eta := by linarith [S.eta_mem.2]
    have hc_h_nn : 0 ≤ c_h := mul_nonneg (Nat.cast_nonneg _) hc.H_nonneg
    have hden_pos : 0 < hobj.rho + S.theta k * c_h :=
      add_pos_of_pos_of_nonneg hobj.rho_pos (mul_nonneg (S.theta_pos k).le hc_h_nn)
    exact div_pos (mul_pos h2eta hb.b_pos) hden_pos
  have hpow_lim : Tendsto (fun m : ℕ ↦ S.tauAlpha ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one S.tauAlpha_mem.1.le S.tauAlpha_mem.2
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hpow_lim (Iic_mem_nhds hthresh_pos))
  exact ⟨m, lineSearchCondAt_of_le hobj hc hb k (pow_nonneg S.tauAlpha_mem.1.le m)
    (pow_le_one₀ S.tauAlpha_mem.1.le S.tauAlpha_mem.2.le) (hm m le_rfl)⟩

end LineSearchLemmas

end

end Papers.arxiv_2310_19286
