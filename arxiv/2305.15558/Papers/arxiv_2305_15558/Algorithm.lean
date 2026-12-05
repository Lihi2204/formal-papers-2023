module

/- Source paper attribution (adapted work):
   Adapted from: Ahmed Sid-Ali, Ioannis Lambadaris, Yiqiang Q. Zhao, Gennady Shaikhet,
   and Shima Kheradmand, "Online Optimization for Randomized Network Resource Allocation
   with Long-Term Constraints", arXiv:2305.15558 (v2, MedComNet2024.tex),
   https://arxiv.org/abs/2305.15558. Copyright (c) 2023-2024 the authors, retained under
   Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2305_15558.Model

/-!
# Online Proximal Saddle-Point Algorithm and Lyapunov Drift Analysis

Online primal-dual proximal saddle-point algorithm and one-slot quadratic Lyapunov drift bounds for
randomized multi-server resource reservation under long-term budget constraints.

Because the current-slot job request `b t` has not yet been observed when choosing the slot-`t`
reservation distribution `P_t ∈ Optimization.stdSimplex (ReservationSpace m)`, the instantaneous
online Lagrangian is approximated using the previously observed request `b (t - 1)` and regularized
by the quadratic proximal penalty `(1 / (2 * α)) * ‖P - P_{t-1}‖ ^ 2`. Minimizing this strongly
convex objective over the probability simplex reduces to the Euclidean simplex projection step
`Papers.arxiv_2305_15558.primalStep`, paired with the projected dual ascent update
`Papers.arxiv_2305_15558.dualStep` on the nonnegative Lagrange multiplier `λ_t`.

## Main declarations

- Online and lagged Lagrangians and proximal objective:
  `Papers.arxiv_2305_15558.onlineLagrangian`,
  `Papers.arxiv_2305_15558.approxLagrangian`,
  `Papers.arxiv_2305_15558.approxLagrangian_eq_onlineLagrangian_pred`,
  `Papers.arxiv_2305_15558.approxLagrangian_succ`,
  `Papers.arxiv_2305_15558.approxLagrangianGrad`,
  `Papers.arxiv_2305_15558.approxLagrangian_eq_inner`,
  `Papers.arxiv_2305_15558.approxLagrangian_sub_eq_inner`,
  `Papers.arxiv_2305_15558.proximalObjective`.
- Primal proximal-point update, variational and vertex characterizations, and Lipschitz step bound:
  `Papers.arxiv_2305_15558.projSimplex_add_const`,
  `Papers.arxiv_2305_15558.primalStep`,
  `Papers.arxiv_2305_15558.primalStep_mem_stdSimplex`,
  `Papers.arxiv_2305_15558.proximalObjective_three_point_le`,
  `Papers.arxiv_2305_15558.isMinOn_proximalObjective_primalStep`,
  `Papers.arxiv_2305_15558.eq_primalStep_of_isMinOn_proximalObjective`,
  `Papers.arxiv_2305_15558.primalStep_eq_of_variational`,
  `Papers.arxiv_2305_15558.primalStep_eq_simplexDirac_of_gap`,
  `Papers.arxiv_2305_15558.norm_primalStep_sub_le`.
- Dual projected gradient ascent and saddle-point trajectory:
  `Papers.arxiv_2305_15558.dualStep`,
  `Papers.arxiv_2305_15558.dualStep_nonneg`,
  `Papers.arxiv_2305_15558.saddlePointState`,
  `Papers.arxiv_2305_15558.saddlePointDist`,
  `Papers.arxiv_2305_15558.saddlePointDual`,
  `Papers.arxiv_2305_15558.saddlePointDist_eq_primalStep`,
  `Papers.arxiv_2305_15558.saddlePointDual_add_one`,
  `Papers.arxiv_2305_15558.saddlePointDist_mem_stdSimplex`,
  `Papers.arxiv_2305_15558.saddlePointDual_nonneg`,
  `Papers.arxiv_2305_15558.saddlePointDual_add_one_sub_ge`,
  `Papers.arxiv_2305_15558.saddlePointDual_add_one_sub_ge_neg_mul`,
  `Papers.arxiv_2305_15558.saddlePointDual_add_one_sub_le`,
  `Papers.arxiv_2305_15558.add_sum_le_saddlePointDual_add`,
  `Papers.arxiv_2305_15558.saddlePointDual_add_ge_sub`,
  `Papers.arxiv_2305_15558.saddlePointDual_add_le`.
- Quadratic Lyapunov drift and drift-plus-cost bounds:
  `Papers.arxiv_2305_15558.lyapunovDrift`,
  `Papers.arxiv_2305_15558.sum_lyapunovDrift_range`,
  `Papers.arxiv_2305_15558.sum_lyapunovDrift_Icc`,
  `Papers.arxiv_2305_15558.driftConst`,
  `Papers.arxiv_2305_15558.lyapunovDrift_le`,
  `Papers.arxiv_2305_15558.approxLagrangian_primalStep_le`,
  `Papers.arxiv_2305_15558.lyapunovDrift_div_add_norm_sq_le`,
  `Papers.arxiv_2305_15558.lyapunovDrift_div_le_unshifted`,
  `Papers.arxiv_2305_15558.expectedReservationCost_sub_sub_norm_sq_le`,
  `Papers.arxiv_2305_15558.lyapunovDrift_div_le_shifted`,
  `Papers.arxiv_2305_15558.lyapunovDrift_div_le_paper_of_card_le_two`.

## Source correspondence

Anchored to `MedComNet2024.tex` (`arXiv:2305.15558v2`):
- Section IV (`\label{algo-sec}`, Algorithm 1 `\label{sad-algo}`):
  `onlineLagrangian`, `approxLagrangian`, `approxLagrangianGrad`, `proximalObjective`,
  `primalStep`, `isMinOn_proximalObjective_primalStep`,
  `eq_primalStep_of_isMinOn_proximalObjective`, `dualStep`, `saddlePointState`,
  `saddlePointDist`, `saddlePointDual`.
- Appendix A:
  `lyapunovDrift`, `driftConst`, `lyapunovDrift_le`, `approxLagrangian_primalStep_le`,
  `lyapunovDrift_div_le_unshifted`, `lyapunovDrift_div_le_shifted`,
  `lyapunovDrift_div_le_paper_of_card_le_two`.

## Formalization Notes

In Appendix A, Lemma A.2, the final
Cauchy–Schwarz completion-of-squares step on `stdSimplex (ReservationSpace m)` yields the residual
term `α * |ReservationSpace m| * Θ ^ 2 / 8`
(`Papers.arxiv_2305_15558.lyapunovDrift_div_le_shifted`), which matches `α * Θ ^ 2 / 4` when
`|ReservationSpace m| ≤ 2`
(`Papers.arxiv_2305_15558.lyapunovDrift_div_le_paper_of_card_le_two`). Meanwhile, the unshifted
three-point proximal drift-plus-cost bound
(`Papers.arxiv_2305_15558.lyapunovDrift_div_le_unshifted`) holds with zero `α * Θ ^ 2` error
term for arbitrary `|ReservationSpace m|`.
-/

public section

namespace Papers.arxiv_2305_15558

open Optimization
open scoped RealInnerProductSpace

section Lagrangians

/-- Instantaneous online Lagrangian
`expectedReservationCost fR P + lam * (expectedIncurredCost fV fT P (b t) - v)` at slot `t`. -/
noncomputable def onlineLagrangian {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v : ℝ) (t : ℕ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) (lam : ℝ) : ℝ :=
  expectedReservationCost fR P + lam * (expectedIncurredCost fV fT P (b t) - v)

theorem onlineLagrangian_def {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v : ℝ) (t : ℕ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) (lam : ℝ) :
    onlineLagrangian fR fV fT b v t P lam =
      expectedReservationCost fR P + lam * (expectedIncurredCost fV fT P (b t) - v) := by rfl

/-- Lagged approximate Lagrangian
`expectedReservationCost fR P + lam * (expectedIncurredCost fV fT P (b (t - 1)) - v)` built from
the most recent observed job request `b (t - 1)`. -/
noncomputable def approxLagrangian {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v : ℝ) (t : ℕ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) (lam : ℝ) : ℝ :=
  expectedReservationCost fR P + lam * (expectedIncurredCost fV fT P (b (t - 1)) - v)

theorem approxLagrangian_def {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v : ℝ) (t : ℕ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) (lam : ℝ) :
    approxLagrangian fR fV fT b v t P lam =
      expectedReservationCost fR P + lam * (expectedIncurredCost fV fT P (b (t - 1)) - v) := by
  rfl

/-- The lagged approximate Lagrangian at slot `t` coincides with the instantaneous online
Lagrangian evaluated at the predecessor slot `t - 1`. -/
theorem approxLagrangian_eq_onlineLagrangian_pred {N : ℕ} {m : Fin N → ℕ}
    (fR fV fT : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m) (v : ℝ) (t : ℕ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) (lam : ℝ) :
    approxLagrangian fR fV fT b v t P lam =
      onlineLagrangian fR fV fT b v (t - 1) P lam := by rfl

/-- At successor slot `t + 1`, `approxLagrangian` coincides with `onlineLagrangian` at slot `t`. -/
theorem approxLagrangian_succ {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v : ℝ) (t : ℕ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) (lam : ℝ) :
    approxLagrangian fR fV fT b v (t + 1) P lam =
      onlineLagrangian fR fV fT b v t P lam := by rfl

/-- Primal cost vector in `EuclideanSpace ℝ (ReservationSpace m)` with coordinates
`a ↦ reservationCost fR a + lam * (incurredCost fV fT a (b (t - 1)) - v)` representing the primal
gradient of `approxLagrangian` on the probability simplex. -/
noncomputable def approxLagrangianGrad {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v : ℝ) (t : ℕ) (lam : ℝ) :
    EuclideanSpace ℝ (ReservationSpace m) :=
  WithLp.toLp 2 fun a ↦ reservationCost fR a + lam * (incurredCost fV fT a (b (t - 1)) - v)

theorem approxLagrangianGrad_def {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v : ℝ) (t : ℕ) (lam : ℝ) :
    approxLagrangianGrad fR fV fT b v t lam =
      WithLp.toLp 2 fun a ↦
        reservationCost fR a + lam * (incurredCost fV fT a (b (t - 1)) - v) := by rfl

@[simp, grind =]
theorem approxLagrangianGrad_apply {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v : ℝ) (t : ℕ) (lam : ℝ) (a : ReservationSpace m) :
    approxLagrangianGrad fR fV fT b v t lam a =
      reservationCost fR a + lam * (incurredCost fV fT a (b (t - 1)) - v) := by rfl

/-- On `stdSimplex (ReservationSpace m)`, `approxLagrangian` equals the Euclidean inner product
`⟪approxLagrangianGrad fR fV fT b v t lam, P⟫`. -/
theorem approxLagrangian_eq_inner {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v : ℝ) (t : ℕ)
    {P : EuclideanSpace ℝ (ReservationSpace m)}
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m)) (lam : ℝ) :
    approxLagrangian fR fV fT b v t P lam =
      ⟪approxLagrangianGrad fR fV fT b v t lam, P⟫ := by
  have hsum : ∑ a : ReservationSpace m, P a = 1 := (mem_stdSimplex_iff.1 hP).2
  rw [approxLagrangian_def, expectedReservationCost_def, expectedIncurredCost_def]
  simp only [PiLp.inner_apply, approxLagrangianGrad_apply, RCLike.inner_apply, conj_trivial]
  calc (∑ a, P a * reservationCost fR a) +
        lam * ((∑ a, P a * incurredCost fV fT a (b (t - 1))) - v)
      = (∑ a, P a * reservationCost fR a) +
          lam * ((∑ a, P a * incurredCost fV fT a (b (t - 1))) - (∑ a, P a) * v) := by
        rw [hsum, one_mul]
    _ = ∑ a, P a * (reservationCost fR a + lam * (incurredCost fV fT a (b (t - 1)) - v)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- For simplex distributions `P, Q ∈ stdSimplex (ReservationSpace m)`, the difference in
`approxLagrangian` equals `⟪approxLagrangianGrad fR fV fT b v t lam, P - Q⟫`. -/
theorem approxLagrangian_sub_eq_inner {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v : ℝ) (t : ℕ)
    {P Q : EuclideanSpace ℝ (ReservationSpace m)}
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m))
    (hQ : Q ∈ Optimization.stdSimplex (ReservationSpace m)) (lam : ℝ) :
    approxLagrangian fR fV fT b v t P lam - approxLagrangian fR fV fT b v t Q lam =
      ⟪approxLagrangianGrad fR fV fT b v t lam, P - Q⟫ := by
  rw [approxLagrangian_eq_inner fR fV fT b v t hP lam,
    approxLagrangian_eq_inner fR fV fT b v t hQ lam, ← inner_sub_right]

/-- Proximal primal objective
`approxLagrangian fR fV fT b v t P lam + (1 / (2 * α)) * ‖P - P_prev‖ ^ 2` at slot `t`. -/
noncomputable def proximalObjective {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α : ℝ) (t : ℕ)
    (P_prev : EuclideanSpace ℝ (ReservationSpace m)) (lam : ℝ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) : ℝ :=
  approxLagrangian fR fV fT b v t P lam + (1 / (2 * α)) * ‖P - P_prev‖ ^ 2

theorem proximalObjective_def {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α : ℝ) (t : ℕ)
    (P_prev : EuclideanSpace ℝ (ReservationSpace m)) (lam : ℝ)
    (P : EuclideanSpace ℝ (ReservationSpace m)) :
    proximalObjective fR fV fT b v α t P_prev lam P =
      approxLagrangian fR fV fT b v t P lam + (1 / (2 * α)) * ‖P - P_prev‖ ^ 2 := by rfl

end Lagrangians

section PrimalAndDualSteps

/-- Translation invariance of `projSimplex` along constant vectors `(c, ..., c)`. -/
theorem projSimplex_add_const {d : Type*} [Fintype d] (x : EuclideanSpace ℝ d) (c : ℝ) :
    projSimplex (x + WithLp.toLp 2 fun _ ↦ c) = projSimplex x := by
  rcases isEmpty_or_nonempty d with hemp | _
  · ext i
    exact hemp.elim i
  · obtain ⟨τ, hmax, hsum⟩ := exists_projSimplex_eq_max x
    refine (eq_projSimplex_of_eq_max (lam := τ + c) (fun i ↦ ?_) hsum).symm
    rw [hmax i, PiLp.add_apply]
    exact congrArg (max 0) (by ring)

/-- Primal proximal-point update
`projSimplex (P_prev - α • approxLagrangianGrad fR fV fT b v t lam)` minimizing `proximalObjective`
over `stdSimplex (ReservationSpace m)`. -/
noncomputable def primalStep {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α : ℝ) (t : ℕ)
    (P_prev : EuclideanSpace ℝ (ReservationSpace m)) (lam : ℝ) :
    EuclideanSpace ℝ (ReservationSpace m) :=
  projSimplex (P_prev - α • approxLagrangianGrad fR fV fT b v t lam)

theorem primalStep_def {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α : ℝ) (t : ℕ)
    (P_prev : EuclideanSpace ℝ (ReservationSpace m)) (lam : ℝ) :
    primalStep fR fV fT b v α t P_prev lam =
      projSimplex (P_prev - α • approxLagrangianGrad fR fV fT b v t lam) := by rfl

/-- When every server has capacity at least `1`, `primalStep` lies in the probability simplex
`stdSimplex (ReservationSpace m)`. -/
theorem primalStep_mem_stdSimplex {N : ℕ} {m : Fin N → ℕ} (hm : ∀ n, 1 ≤ m n)
    (fR fV fT : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m) (v α : ℝ) (t : ℕ)
    (P_prev : EuclideanSpace ℝ (ReservationSpace m)) (lam : ℝ) :
    primalStep fR fV fT b v α t P_prev lam ∈ Optimization.stdSimplex (ReservationSpace m) := by
  have := nonempty_reservationSpace hm
  rw [primalStep_def]
  exact projSimplex_mem _

/-- Three-point `(1 / α)`-strong-convexity inequality for `proximalObjective` around `primalStep`
over `stdSimplex (ReservationSpace m)`. -/
theorem proximalObjective_three_point_le {N : ℕ} {m : Fin N → ℕ} (hm : ∀ n, 1 ≤ m n)
    (fR fV fT : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m) (v : ℝ) {α : ℝ} (hα : 0 < α)
    (t : ℕ) (P_prev : EuclideanSpace ℝ (ReservationSpace m)) (lam : ℝ)
    {P : EuclideanSpace ℝ (ReservationSpace m)}
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m)) :
    proximalObjective fR fV fT b v α t P_prev lam
        (primalStep fR fV fT b v α t P_prev lam) ≤
      proximalObjective fR fV fT b v α t P_prev lam P -
        (1 / (2 * α)) * ‖P - primalStep fR fV fT b v α t P_prev lam‖ ^ 2 := by
  have := nonempty_reservationSpace hm
  set g := approxLagrangianGrad fR fV fT b v t lam
  set P_next := primalStep fR fV fT b v α t P_prev lam
  have hP_next : P_next ∈ Optimization.stdSimplex (ReservationSpace m) :=
    primalStep_mem_stdSimplex hm fR fV fT b v α t P_prev lam
  have hvi : ⟪(P_prev - α • g) - P_next, P - P_next⟫ ≤ 0 := by
    simpa only [P_next, g, primalStep_def] using
      inner_sub_projSimplex_nonpos (P_prev - α • g) hP
  have hvi_exp :
      ⟪P_prev - P_next, P - P_next⟫ + α * ⟪g, P_next - P⟫ ≤ 0 := by
    have heq : ⟪(P_prev - α • g) - P_next, P - P_next⟫ =
        ⟪P_prev - P_next, P - P_next⟫ + α * ⟪g, P_next - P⟫ := by
      rw [show (P_prev - α • g) - P_next = (P_prev - P_next) - α • g by abel,
        inner_sub_left, real_inner_smul_left,
        show P_next - P = -(P - P_next) by abel, inner_neg_right]
      ring
    linarith
  have hnorm_id :
      ‖P - P_prev‖ ^ 2 =
        ‖P - P_next‖ ^ 2 - 2 * ⟪P_prev - P_next, P - P_next⟫ + ‖P_next - P_prev‖ ^ 2 := by
    have hsub : P - P_prev = (P - P_next) - (P_prev - P_next) := by abel
    rw [hsub, norm_sub_sq_real, real_inner_comm (P_prev - P_next) (P - P_next),
      norm_sub_rev P_prev P_next]
  have hlag :
      approxLagrangian fR fV fT b v t P_next lam - approxLagrangian fR fV fT b v t P lam =
        ⟪g, P_next - P⟫ :=
    approxLagrangian_sub_eq_inner fR fV fT b v t hP_next hP lam
  have hmul :
      2 * α * (approxLagrangian fR fV fT b v t P_next lam -
          approxLagrangian fR fV fT b v t P lam) ≤
        ‖P - P_prev‖ ^ 2 - ‖P_next - P_prev‖ ^ 2 - ‖P - P_next‖ ^ 2 := by
    rw [hlag]
    linarith
  have hdiv :
      approxLagrangian fR fV fT b v t P_next lam - approxLagrangian fR fV fT b v t P lam ≤
        (1 / (2 * α)) * (‖P - P_prev‖ ^ 2 - ‖P_next - P_prev‖ ^ 2 - ‖P - P_next‖ ^ 2) := by
    have h2α : 0 < 2 * α := by positivity
    rw [one_div_mul_eq_div, le_div_iff₀ h2α, mul_comm]
    exact hmul
  rw [proximalObjective_def, proximalObjective_def]
  linarith

/-- Optimality of `primalStep` for `proximalObjective` over `stdSimplex (ReservationSpace m)`. -/
theorem isMinOn_proximalObjective_primalStep {N : ℕ} {m : Fin N → ℕ} (hm : ∀ n, 1 ≤ m n)
    (fR fV fT : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m) (v : ℝ) {α : ℝ} (hα : 0 < α)
    (t : ℕ) (P_prev : EuclideanSpace ℝ (ReservationSpace m)) (lam : ℝ) :
    IsMinOn (proximalObjective fR fV fT b v α t P_prev lam)
      (Optimization.stdSimplex (ReservationSpace m)) (primalStep fR fV fT b v α t P_prev lam) := by
  rw [isMinOn_iff]
  intro P hP
  have h3 := proximalObjective_three_point_le hm fR fV fT b v hα t P_prev lam hP
  have hnn : 0 ≤ (1 / (2 * α)) * ‖P - primalStep fR fV fT b v α t P_prev lam‖ ^ 2 := by positivity
  linarith

/-- Uniqueness of the minimizer of `proximalObjective` on `stdSimplex (ReservationSpace m)`: any
simplex minimizer `P'` coincides with `primalStep`. -/
theorem eq_primalStep_of_isMinOn_proximalObjective {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {v α : ℝ} {t : ℕ}
    {P_prev P' : EuclideanSpace ℝ (ReservationSpace m)} {lam : ℝ}
    (hm : ∀ n, 1 ≤ m n) (hα : 0 < α)
    (hP' : P' ∈ Optimization.stdSimplex (ReservationSpace m))
    (hmin : IsMinOn (proximalObjective fR fV fT b v α t P_prev lam)
      (Optimization.stdSimplex (ReservationSpace m)) P') :
    P' = primalStep fR fV fT b v α t P_prev lam := by
  have hle1 : proximalObjective fR fV fT b v α t P_prev lam P' ≤
      proximalObjective fR fV fT b v α t P_prev lam (primalStep fR fV fT b v α t P_prev lam) :=
    isMinOn_iff.1 hmin _ (primalStep_mem_stdSimplex hm fR fV fT b v α t P_prev lam)
  have hle2 := proximalObjective_three_point_le hm fR fV fT b v hα t P_prev lam hP'
  have hcoef : 0 < 1 / (2 * α) := by positivity
  have hsq_le : ‖P' - primalStep fR fV fT b v α t P_prev lam‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith) hcoef
  have hnorm_zero : ‖P' - primalStep fR fV fT b v α t P_prev lam‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (P' - primalStep fR fV fT b v α t P_prev lam)])
      (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm_zero)

private lemma nonempty_of_mem_stdSimplex {d : Type*} [Fintype d] {P : EuclideanSpace ℝ d}
    (hP : P ∈ Optimization.stdSimplex d) : Nonempty d := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have h0 : ∑ a : d, P a = 0 := Finset.sum_eq_zero fun a _ ↦ hemp.elim a
  linarith [(mem_stdSimplex_iff.1 hP).2]

/-- Variational inequality criterion identifying `primalStep` with a target simplex vector
`P_star`. -/
theorem primalStep_eq_of_variational {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {v α : ℝ} {t : ℕ}
    {P_prev P_star : EuclideanSpace ℝ (ReservationSpace m)} {lam : ℝ}
    (hP_star : P_star ∈ Optimization.stdSimplex (ReservationSpace m))
    (hvi : ∀ P ∈ Optimization.stdSimplex (ReservationSpace m),
      ⟪P_prev - α • approxLagrangianGrad fR fV fT b v t lam - P_star, P - P_star⟫ ≤ 0) :
    primalStep fR fV fT b v α t P_prev lam = P_star := by
  have := nonempty_of_mem_stdSimplex hP_star
  rw [primalStep_def]
  exact (eq_projSimplex_iff.2 ⟨hP_star, hvi⟩).symm

/-- Sufficient coordinate-gap condition for `primalStep` from any `P_prev ∈ stdSimplex` to land
exactly at the Dirac vertex `simplexDirac a₀`: a gradient separation of at least `2 / α` against
all other reservations `a ≠ a₀`. -/
theorem primalStep_eq_simplexDirac_of_gap {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {v α : ℝ} {t : ℕ}
    {P_prev : EuclideanSpace ℝ (ReservationSpace m)} {lam : ℝ} {a₀ : ReservationSpace m}
    (hP_prev : P_prev ∈ Optimization.stdSimplex (ReservationSpace m)) (hα : 0 < α)
    (hgap : ∀ a, a ≠ a₀ →
      approxLagrangianGrad fR fV fT b v t lam a₀ + 1 / α ≤
        approxLagrangianGrad fR fV fT b v t lam a - 1 / α) :
    primalStep fR fV fT b v α t P_prev lam = simplexDirac a₀ := by
  classical
  have : Nonempty (ReservationSpace m) := ⟨a₀⟩
  rw [primalStep_def]
  set x := P_prev - α • approxLagrangianGrad fR fV fT b v t lam
  have hsum : ∑ a : ReservationSpace m, simplexDirac a₀ a = 1 :=
    (mem_stdSimplex_iff.1 (simplexDirac_mem_stdSimplex a₀)).2
  refine (eq_projSimplex_of_eq_max (lam := x a₀ - 1) (fun a ↦ ?_) hsum).symm
  by_cases ha : a = a₀
  · subst ha
    simp only [simplexDirac_apply, ↓reduceIte, sub_sub_cancel, max_eq_right zero_le_one]
  · simp only [simplexDirac_apply, ha, ↓reduceIte]
    have h2 : 2 ≤ α * (approxLagrangianGrad fR fV fT b v t lam a -
        approxLagrangianGrad fR fV fT b v t lam a₀) := by
      have hmul := mul_le_mul_of_nonneg_left (hgap a ha) hα.le
      have hα1 : α * (1 / α) = 1 := mul_one_div_cancel hα.ne'
      linarith
    have hPa : P_prev a ≤ 1 := coord_le_one_of_mem_stdSimplex hP_prev a
    have hPa₀ : 0 ≤ P_prev a₀ := (mem_stdSimplex_iff.1 hP_prev).1 a₀
    have hle : x a - (x a₀ - 1) ≤ 0 := by
      simp only [x, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    exact (max_eq_left hle).symm

/-- Centered Lipschitz displacement bound on `primalStep` from `P_prev ∈ stdSimplex`: shifting
`approxLagrangianGrad` by `Θ / 2 + lam * (Θ - v)` centers each coordinate in
`[-(Θ / 2 + lam * Θ), Θ / 2 + lam * Θ]`, yielding
`‖primalStep ... - P_prev‖ ≤ α * √|ReservationSpace m| * (Θ / 2 + lam * Θ)`. -/
theorem norm_primalStep_sub_le {N : ℕ} {m : Fin N → ℕ} {fR fV fT : Fin N → ℤ → ℝ}
    {Θ α lam : ℝ} {P_prev : EuclideanSpace ℝ (ReservationSpace m)}
    (hm : ∀ n, 1 ≤ m n) (hfR : ∀ n x, 0 ≤ fR n x)
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hP_prev : P_prev ∈ Optimization.stdSimplex (ReservationSpace m))
    (b : ℕ → ReservationSpace m) (v : ℝ) (t : ℕ) :
    ‖primalStep fR fV fT b v α t P_prev lam - P_prev‖ ≤
      α * Real.sqrt (Fintype.card (ReservationSpace m)) * (Θ / 2 + lam * Θ) := by
  have := nonempty_reservationSpace hm
  have hΘ : 0 ≤ Θ := nonneg_of_isCostBounded hB
  let c : ℝ := α * (Θ / 2 + lam * (Θ - v))
  let u : EuclideanSpace ℝ (ReservationSpace m) :=
    WithLp.toLp 2 fun a ↦
      (reservationCost fR a - Θ / 2) + lam * (incurredCost fV fT a (b (t - 1)) - Θ)
  have hshift :
      (P_prev - α • approxLagrangianGrad fR fV fT b v t lam) + WithLp.toLp 2 (fun _ ↦ c) =
        P_prev - α • u := by
    ext a
    simp only [c, u, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      approxLagrangianGrad_apply]
    ring
  have hproj : primalStep fR fV fT b v α t P_prev lam = projSimplex (P_prev - α • u) := by
    rw [primalStep_def, ← projSimplex_add_const _ c, hshift]
  have hlip :
      ‖projSimplex (P_prev - α • u) - projSimplex P_prev‖ ≤ ‖(P_prev - α • u) - P_prev‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      lipschitzWith_one_projSimplex.dist_le_mul (P_prev - α • u) P_prev
  have hstep_le : ‖primalStep fR fV fT b v α t P_prev lam - P_prev‖ ≤ α * ‖u‖ := by
    calc ‖primalStep fR fV fT b v α t P_prev lam - P_prev‖
        = ‖projSimplex (P_prev - α • u) - projSimplex P_prev‖ := by
          rw [hproj, projSimplex_eq_self hP_prev]
      _ ≤ ‖(P_prev - α • u) - P_prev‖ := hlip
      _ = α * ‖u‖ := by
          rw [show (P_prev - α • u) - P_prev = -(α • u) by abel, norm_neg, norm_smul,
            Real.norm_eq_abs, abs_of_pos hα]
  have hu_coord (a : ReservationSpace m) : |u a| ≤ Θ / 2 + lam * Θ := by
    have hR_nn : 0 ≤ reservationCost fR a := reservationCost_nonneg hfR a
    have hR_le : reservationCost fR a ≤ Θ :=
      (le_abs_self _).trans ((isCostBounded_iff.1 hB).1 a)
    have hR_abs : |reservationCost fR a - Θ / 2| ≤ Θ / 2 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hC_nn : 0 ≤ incurredCost fV fT a (b (t - 1)) :=
      incurredCost_nonneg hfV hfT a (b (t - 1))
    have hC_le : incurredCost fV fT a (b (t - 1)) ≤ 2 * Θ :=
      (le_abs_self _).trans (abs_incurredCost_le_two_mul hB a (b (t - 1)))
    have hC_abs : |incurredCost fV fT a (b (t - 1)) - Θ| ≤ Θ :=
      abs_le.2 ⟨by linarith, by linarith⟩
    calc |u a|
        = |(reservationCost fR a - Θ / 2) + lam * (incurredCost fV fT a (b (t - 1)) - Θ)| := rfl
      _ ≤ |reservationCost fR a - Θ / 2| + |lam * (incurredCost fV fT a (b (t - 1)) - Θ)| :=
        abs_add_le _ _
      _ = |reservationCost fR a - Θ / 2| + lam * |incurredCost fV fT a (b (t - 1)) - Θ| := by
        rw [abs_mul, abs_of_nonneg hlam]
      _ ≤ Θ / 2 + lam * Θ :=
        add_le_add hR_abs (mul_le_mul_of_nonneg_left hC_abs hlam)
  have hu_norm :
      ‖u‖ ≤ Real.sqrt (Fintype.card (ReservationSpace m)) * (Θ / 2 + lam * Θ) := by
    have hrhs_nn :
        0 ≤ Real.sqrt (Fintype.card (ReservationSpace m)) * (Θ / 2 + lam * Θ) := by positivity
    have hsq :
        ‖u‖ ^ 2 ≤ (Real.sqrt (Fintype.card (ReservationSpace m)) * (Θ / 2 + lam * Θ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ a : ReservationSpace m, ‖u a‖ ^ 2
          ≤ ∑ _a : ReservationSpace m, (Θ / 2 + lam * Θ) ^ 2 := Finset.sum_le_sum fun a _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hu_coord a) 2
        _ = (Fintype.card (ReservationSpace m) : ℝ) * (Θ / 2 + lam * Θ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = (Real.sqrt (Fintype.card (ReservationSpace m)) * (Θ / 2 + lam * Θ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [norm_nonneg u]
  calc ‖primalStep fR fV fT b v α t P_prev lam - P_prev‖
      ≤ α * ‖u‖ := hstep_le
    _ ≤ α * (Real.sqrt (Fintype.card (ReservationSpace m)) * (Θ / 2 + lam * Θ)) :=
      mul_le_mul_of_nonneg_left hu_norm hα.le
    _ = α * Real.sqrt (Fintype.card (ReservationSpace m)) * (Θ / 2 + lam * Θ) := by ring

/-- Dual projected gradient ascent update
`max 0 (lam_t + μ * (expectedIncurredCost fV fT P_t (b (t - 1)) - v))` at slot `t`. -/
noncomputable def dualStep {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v μ : ℝ) (t : ℕ)
    (P_t : EuclideanSpace ℝ (ReservationSpace m)) (lam_t : ℝ) : ℝ :=
  max 0 (lam_t + μ * (expectedIncurredCost fV fT P_t (b (t - 1)) - v))

theorem dualStep_def {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v μ : ℝ) (t : ℕ)
    (P_t : EuclideanSpace ℝ (ReservationSpace m)) (lam_t : ℝ) :
    dualStep fV fT b v μ t P_t lam_t =
      max 0 (lam_t + μ * (expectedIncurredCost fV fT P_t (b (t - 1)) - v)) := by rfl

/-- Nonnegativity of `dualStep`. -/
theorem dualStep_nonneg {N : ℕ} {m : Fin N → ℕ} (fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v μ : ℝ) (t : ℕ)
    (P_t : EuclideanSpace ℝ (ReservationSpace m)) (lam_t : ℝ) :
    0 ≤ dualStep fV fT b v μ t P_t lam_t :=
  le_max_left 0 _

end PrimalAndDualSteps

section SaddlePointTrajectory

/-- Coupled primal-dual trajectory `k ↦ (P^k, λ_{k+1})` of the online randomized saddle-point
algorithm initialized at `(P0, lam1)`. -/
noncomputable def saddlePointState {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) :
    ℕ → EuclideanSpace ℝ (ReservationSpace m) × ℝ
  | 0 => (P0, lam1)
  | k + 1 =>
    let s := saddlePointState fR fV fT b v α μ P0 lam1 k
    let P_next := primalStep fR fV fT b v α (k + 1) s.1 s.2
    (P_next, dualStep fV fT b v μ (k + 1) P_next s.2)

@[simp, grind =]
theorem saddlePointState_zero {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) :
    saddlePointState fR fV fT b v α μ P0 lam1 0 = (P0, lam1) := by rfl

theorem saddlePointState_succ {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) (k : ℕ) :
    saddlePointState fR fV fT b v α μ P0 lam1 (k + 1) =
      let s := saddlePointState fR fV fT b v α μ P0 lam1 k
      let P_next := primalStep fR fV fT b v α (k + 1) s.1 s.2
      (P_next, dualStep fV fT b v μ (k + 1) P_next s.2) := by rfl

/-- Primal probability distribution sequence `P^t` produced by the online saddle-point algorithm. -/
noncomputable def saddlePointDist {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (ReservationSpace m) :=
  (saddlePointState fR fV fT b v α μ P0 lam1 t).1

theorem saddlePointDist_def {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) (t : ℕ) :
    saddlePointDist fR fV fT b v α μ P0 lam1 t =
      (saddlePointState fR fV fT b v α μ P0 lam1 t).1 := by rfl

/-- Dual Lagrange multiplier sequence `λ_t` produced by the online saddle-point algorithm, indexed
so that `saddlePointDual ... 1 = lam1` and slot `t ≥ 1` updates `λ_t` to `λ_{t+1}`. -/
noncomputable def saddlePointDual {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) (t : ℕ) : ℝ :=
  (saddlePointState fR fV fT b v α μ P0 lam1 (t - 1)).2

theorem saddlePointDual_def {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) (t : ℕ) :
    saddlePointDual fR fV fT b v α μ P0 lam1 t =
      (saddlePointState fR fV fT b v α μ P0 lam1 (t - 1)).2 := by rfl

@[simp, grind =]
theorem saddlePointDist_zero {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) :
    saddlePointDist fR fV fT b v α μ P0 lam1 0 = P0 := by rfl

@[simp, grind =]
theorem saddlePointDual_zero {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) :
    saddlePointDual fR fV fT b v α μ P0 lam1 0 = lam1 := by rfl

@[simp, grind =]
theorem saddlePointDual_one {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) :
    saddlePointDual fR fV fT b v α μ P0 lam1 1 = lam1 := by rfl

@[simp, grind =]
theorem saddlePointDist_succ {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) (k : ℕ) :
    saddlePointDist fR fV fT b v α μ P0 lam1 (k + 1) =
      primalStep fR fV fT b v α (k + 1)
        (saddlePointDist fR fV fT b v α μ P0 lam1 k)
        (saddlePointDual fR fV fT b v α μ P0 lam1 (k + 1)) := by rfl

/-- Primal update recurrence at any active time slot `t ≥ 1`. -/
theorem saddlePointDist_eq_primalStep {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {v α μ : ℝ}
    {P0 : EuclideanSpace ℝ (ReservationSpace m)} {lam1 : ℝ} {t : ℕ} (ht : 1 ≤ t) :
    saddlePointDist fR fV fT b v α μ P0 lam1 t =
      primalStep fR fV fT b v α t
        (saddlePointDist fR fV fT b v α μ P0 lam1 (t - 1))
        (saddlePointDual fR fV fT b v α μ P0 lam1 t) := by
  cases t with
  | zero => exact absurd ht (by decide)
  | succ k => rfl

@[simp, grind =]
theorem saddlePointDual_succ_succ {N : ℕ} {m : Fin N → ℕ} (fR fV fT : Fin N → ℤ → ℝ)
    (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) (k : ℕ) :
    saddlePointDual fR fV fT b v α μ P0 lam1 (k + 2) =
      dualStep fV fT b v μ (k + 1)
        (saddlePointDist fR fV fT b v α μ P0 lam1 (k + 1))
        (saddlePointDual fR fV fT b v α μ P0 lam1 (k + 1)) := by rfl

/-- Dual update recurrence at any active time slot `t ≥ 1`. -/
theorem saddlePointDual_add_one {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {v α μ : ℝ}
    {P0 : EuclideanSpace ℝ (ReservationSpace m)} {lam1 : ℝ} {t : ℕ} (ht : 1 ≤ t) :
    saddlePointDual fR fV fT b v α μ P0 lam1 (t + 1) =
      dualStep fV fT b v μ t
        (saddlePointDist fR fV fT b v α μ P0 lam1 t)
        (saddlePointDual fR fV fT b v α μ P0 lam1 t) := by
  cases t with
  | zero => exact absurd ht (by decide)
  | succ k => rfl

/-- Every primal iterate `saddlePointDist ... t` belongs to `stdSimplex (ReservationSpace m)` when
`∀ n, 1 ≤ m n` and `P0 ∈ stdSimplex (ReservationSpace m)`. -/
theorem saddlePointDist_mem_stdSimplex {N : ℕ} {m : Fin N → ℕ}
    {P0 : EuclideanSpace ℝ (ReservationSpace m)}
    (hm : ∀ n, 1 ≤ m n) (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m))
    (fR fV fT : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m) (v α μ lam1 : ℝ) (t : ℕ) :
    saddlePointDist fR fV fT b v α μ P0 lam1 t ∈ Optimization.stdSimplex (ReservationSpace m) := by
  cases t with
  | zero => exact hP0
  | succ k =>
    rw [saddlePointDist_succ]
    exact primalStep_mem_stdSimplex hm fR fV fT b v α (k + 1) _ _

/-- Every dual iterate `saddlePointDual ... t` is nonnegative whenever `0 ≤ lam1`. -/
theorem saddlePointDual_nonneg {N : ℕ} {m : Fin N → ℕ} {lam1 : ℝ} (hlam1 : 0 ≤ lam1)
    (fR fV fT : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (t : ℕ) :
    0 ≤ saddlePointDual fR fV fT b v α μ P0 lam1 t := by
  rw [saddlePointDual_def]
  cases t - 1 with
  | zero => exact hlam1
  | succ k => exact dualStep_nonneg fV fT b v μ (k + 1) _ _

/-- One-slot dual lower increment inequality: for `1 ≤ t`,
`μ * (expectedIncurredCost fV fT (saddlePointDist ... t) (b (t - 1)) - v) ≤ λ_{t+1} - λ_t`. -/
theorem saddlePointDual_add_one_sub_ge {N : ℕ} {m : Fin N → ℕ}
    (fR fV fT : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    μ * (expectedIncurredCost fV fT (saddlePointDist fR fV fT b v α μ P0 lam1 t) (b (t - 1)) - v) ≤
      saddlePointDual fR fV fT b v α μ P0 lam1 (t + 1) -
        saddlePointDual fR fV fT b v α μ P0 lam1 t := by
  rw [saddlePointDual_add_one ht, dualStep_def]
  linarith [le_max_right 0
    (saddlePointDual fR fV fT b v α μ P0 lam1 t +
      μ * (expectedIncurredCost fV fT
        (saddlePointDist fR fV fT b v α μ P0 lam1 t) (b (t - 1)) - v))]

private lemma expectedIncurredCost_nonneg_of_mem_stdSimplex {N : ℕ} {m : Fin N → ℕ}
    {fV fT : Fin N → ℤ → ℝ} {P : EuclideanSpace ℝ (ReservationSpace m)}
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m)) (b : ReservationSpace m) :
    0 ≤ expectedIncurredCost fV fT P b := by
  rw [expectedIncurredCost_def]
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg ((mem_stdSimplex_iff.1 hP).1 a) (incurredCost_nonneg hfV hfT a b)

/-- When violation and transfer costs are nonnegative and `0 ≤ μ`, each dual step decreases by at
most `μ * v`: `-μ * v ≤ λ_{t+1} - λ_t` for all `t ≥ 1`. -/
theorem saddlePointDual_add_one_sub_ge_neg_mul {N : ℕ} {m : Fin N → ℕ}
    {fV fT : Fin N → ℤ → ℝ} {μ : ℝ} {t : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hμ : 0 ≤ μ) (ht : 1 ≤ t) (fR : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m)
    (v α : ℝ) (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) :
    -μ * v ≤
      saddlePointDual fR fV fT b v α μ P0 lam1 (t + 1) -
        saddlePointDual fR fV fT b v α μ P0 lam1 t := by
  have hPt :
      saddlePointDist fR fV fT b v α μ P0 lam1 t ∈
        Optimization.stdSimplex (ReservationSpace m) := by
    rw [saddlePointDist_eq_primalStep ht]
    exact primalStep_mem_stdSimplex hm fR fV fT b v α t _ _
  have hE_nn : 0 ≤ expectedIncurredCost fV fT
      (saddlePointDist fR fV fT b v α μ P0 lam1 t) (b (t - 1)) :=
    expectedIncurredCost_nonneg_of_mem_stdSimplex hfV hfT hPt (b (t - 1))
  have hge := saddlePointDual_add_one_sub_ge fR fV fT b v α μ P0 lam1 ht
  nlinarith

/-- One-slot dual upper increment bound: for `1 ≤ t`, `0 ≤ μ`, and `0 ≤ lam1` under
`IsCostBounded m fR fV fT Θ`, `λ_{t+1} - λ_t ≤ μ * max 0 (2 * Θ - v)`. -/
theorem saddlePointDual_add_one_sub_le {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ μ lam1 : ℝ} {t : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hB : IsCostBounded m fR fV fT Θ) (hμ : 0 ≤ μ)
    (hlam1 : 0 ≤ lam1) (ht : 1 ≤ t) (b : ℕ → ReservationSpace m) (v α : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) :
    saddlePointDual fR fV fT b v α μ P0 lam1 (t + 1) -
        saddlePointDual fR fV fT b v α μ P0 lam1 t ≤
      μ * max 0 (2 * Θ - v) := by
  have hPt :
      saddlePointDist fR fV fT b v α μ P0 lam1 t ∈
        Optimization.stdSimplex (ReservationSpace m) := by
    rw [saddlePointDist_eq_primalStep ht]
    exact primalStep_mem_stdSimplex hm fR fV fT b v α t _ _
  have hE_le : expectedIncurredCost fV fT
      (saddlePointDist fR fV fT b v α μ P0 lam1 t) (b (t - 1)) ≤ 2 * Θ :=
    (le_abs_self _).trans (abs_expectedIncurredCost_le hB hPt (b (t - 1)))
  have hlam_nn : 0 ≤ saddlePointDual fR fV fT b v α μ P0 lam1 t :=
    saddlePointDual_nonneg hlam1 fR fV fT b v α μ P0 t
  rw [saddlePointDual_add_one ht, dualStep_def, sub_le_iff_le_add']
  refine max_le ?_ ?_
  · exact add_nonneg hlam_nn (mul_nonneg hμ (le_max_left 0 _))
  · refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hμ) _
    exact (by linarith : _ - v ≤ 2 * Θ - v).trans (le_max_right 0 (2 * Θ - v))

/-- Multi-step telescopic lower bound on `λ_{t + τ}` summing the lagged constraint residuals from
slot `t` through `t + τ - 1` (`1 ≤ t`). -/
theorem add_sum_le_saddlePointDual_add {N : ℕ} {m : Fin N → ℕ}
    (fR fV fT : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) {t : ℕ} (ht : 1 ≤ t) (τ : ℕ) :
    saddlePointDual fR fV fT b v α μ P0 lam1 t +
        μ * ∑ s ∈ Finset.range τ,
          (expectedIncurredCost fV fT
            (saddlePointDist fR fV fT b v α μ P0 lam1 (t + s)) (b (t + s - 1)) - v) ≤
      saddlePointDual fR fV fT b v α μ P0 lam1 (t + τ) := by
  induction τ with
  | zero => simp
  | succ k ih =>
    have htk : 1 ≤ t + k := Nat.le_add_right_of_le ht
    have hstep := saddlePointDual_add_one_sub_ge fR fV fT b v α μ P0 lam1 htk
    rw [Finset.sum_range_succ, mul_add, ← Nat.add_assoc]
    linarith

/-- Multi-step dual lower bound `λ_t - τ * (μ * v) ≤ λ_{t + τ}` (`1 ≤ t`). -/
theorem saddlePointDual_add_ge_sub {N : ℕ} {m : Fin N → ℕ}
    {fV fT : Fin N → ℤ → ℝ} {μ : ℝ} {t : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hμ : 0 ≤ μ) (ht : 1 ≤ t) (fR : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m)
    (v α : ℝ) (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) (τ : ℕ) :
    saddlePointDual fR fV fT b v α μ P0 lam1 t - (τ : ℝ) * (μ * v) ≤
      saddlePointDual fR fV fT b v α μ P0 lam1 (t + τ) := by
  induction τ with
  | zero => simp
  | succ k ih =>
    have htk : 1 ≤ t + k := Nat.le_add_right_of_le ht
    have hstep := saddlePointDual_add_one_sub_ge_neg_mul hm hfV hfT hμ htk fR b v α P0 lam1
    rw [Nat.cast_add, Nat.cast_one, ← Nat.add_assoc]
    linarith

/-- Multi-step telescopic dual upper bound `λ_{t + τ} ≤ λ_t + τ * (μ * max 0 (2 * Θ - v))`
(`1 ≤ t`). -/
theorem saddlePointDual_add_le {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ μ lam1 : ℝ} {t : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hB : IsCostBounded m fR fV fT Θ) (hμ : 0 ≤ μ)
    (hlam1 : 0 ≤ lam1) (ht : 1 ≤ t) (b : ℕ → ReservationSpace m) (v α : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (τ : ℕ) :
    saddlePointDual fR fV fT b v α μ P0 lam1 (t + τ) ≤
      saddlePointDual fR fV fT b v α μ P0 lam1 t + (τ : ℝ) * (μ * max 0 (2 * Θ - v)) := by
  induction τ with
  | zero => simp
  | succ k ih =>
    have htk : 1 ≤ t + k := Nat.le_add_right_of_le ht
    have hstep := saddlePointDual_add_one_sub_le hm hB hμ hlam1 htk b v α P0
    rw [Nat.cast_add, Nat.cast_one, ← Nat.add_assoc]
    linarith

end SaddlePointTrajectory

section LyapunovDrift

/-- One-slot quadratic Lyapunov drift `(1 / 2) * (lam (t + 1) ^ 2 - lam t ^ 2)`. -/
noncomputable def lyapunovDrift (lam : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 / 2) * (lam (t + 1) ^ 2 - lam t ^ 2)

theorem lyapunovDrift_def (lam : ℕ → ℝ) (t : ℕ) :
    lyapunovDrift lam t = (1 / 2) * (lam (t + 1) ^ 2 - lam t ^ 2) := by rfl

/-- Telescoping sum of `lyapunovDrift` over `s ∈ Finset.range K` starting from slot `t`. -/
theorem sum_lyapunovDrift_range (lam : ℕ → ℝ) (t K : ℕ) :
    ∑ s ∈ Finset.range K, lyapunovDrift lam (t + s) =
      (1 / 2) * (lam (t + K) ^ 2 - lam t ^ 2) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, lyapunovDrift_def, ← Nat.add_assoc]
    ring

/-- Telescoping sum of `lyapunovDrift` over an inclusive interval `Finset.Icc a b` (`a ≤ b + 1`). -/
theorem sum_lyapunovDrift_Icc (lam : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b + 1) :
    ∑ t ∈ Finset.Icc a b, lyapunovDrift lam t =
      (1 / 2) * (lam (b + 1) ^ 2 - lam a ^ 2) := by
  have hbij : ∑ t ∈ Finset.Icc a b, lyapunovDrift lam t =
      ∑ s ∈ Finset.range (b + 1 - a), lyapunovDrift lam (a + s) := by
    refine Finset.sum_bij (fun t _ ↦ t - a) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Icc] at ht
      rw [Finset.mem_range]
      omega
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_Icc] at ht₁ ht₂
      omega
    · intro s hs
      rw [Finset.mem_range] at hs
      exact ⟨a + s, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      rw [Finset.mem_Icc] at ht
      exact congrArg (lyapunovDrift lam) (by omega)
  rw [hbij, sum_lyapunovDrift_range, Nat.add_sub_of_le hab]

/-- Quadratic dual drift constant `(1 / 2) * μ ^ 2 * (4 * Θ ^ 2 + v ^ 2)`. -/
noncomputable def driftConst (μ Θ v : ℝ) : ℝ :=
  (1 / 2) * μ ^ 2 * (4 * Θ ^ 2 + v ^ 2)

theorem driftConst_def (μ Θ v : ℝ) :
    driftConst μ Θ v = (1 / 2) * μ ^ 2 * (4 * Θ ^ 2 + v ^ 2) := by rfl

private lemma max_zero_sq_le (x : ℝ) : max 0 x ^ 2 ≤ x ^ 2 := by
  rcases le_total x 0 with hx | hx
  · simpa [max_eq_left hx] using sq_nonneg x
  · rw [max_eq_right hx]

/-- One-slot quadratic Lyapunov drift upper bound: for `1 ≤ t` under nonnegative violation/transfer
costs, `IsCostBounded m fR fV fT Θ`, and `0 ≤ v`,
`Δ(λ_t) ≤ driftConst μ Θ v + μ * λ_t * (expectedIncurredCost ... (b (t - 1)) - v)`. -/
theorem lyapunovDrift_le {N : ℕ} {m : Fin N → ℕ} {fR fV fT : Fin N → ℤ → ℝ}
    {Θ v : ℝ} {t : ℕ} (hm : ∀ n, 1 ≤ m n)
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v) (ht : 1 ≤ t)
    (b : ℕ → ReservationSpace m) (α μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) :
    lyapunovDrift (saddlePointDual fR fV fT b v α μ P0 lam1) t ≤
      driftConst μ Θ v +
        μ * saddlePointDual fR fV fT b v α μ P0 lam1 t *
          (expectedIncurredCost fV fT
            (saddlePointDist fR fV fT b v α μ P0 lam1 t) (b (t - 1)) - v) := by
  set P_t := saddlePointDist fR fV fT b v α μ P0 lam1 t
  set lam_t := saddlePointDual fR fV fT b v α μ P0 lam1 t
  set E := expectedIncurredCost fV fT P_t (b (t - 1))
  have hPt : P_t ∈ Optimization.stdSimplex (ReservationSpace m) := by
    rw [show P_t = saddlePointDist fR fV fT b v α μ P0 lam1 t from rfl,
      saddlePointDist_eq_primalStep ht]
    exact primalStep_mem_stdSimplex hm fR fV fT b v α t _ _
  have hE_nn : 0 ≤ E := expectedIncurredCost_nonneg_of_mem_stdSimplex hfV hfT hPt (b (t - 1))
  have hE_le : E ≤ 2 * Θ := (le_abs_self _).trans (abs_expectedIncurredCost_le hB hPt (b (t - 1)))
  have hsq_bound : (E - v) ^ 2 ≤ 4 * Θ ^ 2 + v ^ 2 := by nlinarith
  have hnext_sq :
      saddlePointDual fR fV fT b v α μ P0 lam1 (t + 1) ^ 2 ≤ (lam_t + μ * (E - v)) ^ 2 := by
    rw [saddlePointDual_add_one ht, dualStep_def]
    exact max_zero_sq_le (lam_t + μ * (E - v))
  have hquad : (1 / 2) * μ ^ 2 * (E - v) ^ 2 ≤ driftConst μ Θ v := by
    rw [driftConst_def]
    exact mul_le_mul_of_nonneg_left hsq_bound (by positivity)
  rw [lyapunovDrift_def]
  linarith [show (lam_t + μ * (E - v)) ^ 2 =
      lam_t ^ 2 + 2 * (μ * lam_t * (E - v)) + μ ^ 2 * (E - v) ^ 2 by ring]

/-- Expanded one-step three-point proximal comparison along the `saddlePointDist` trajectory at
slot `t ≥ 1` against any comparator `P ∈ stdSimplex (ReservationSpace m)`. -/
theorem approxLagrangian_primalStep_le {N : ℕ} {m : Fin N → ℕ} {α : ℝ} {t : ℕ}
    {P : EuclideanSpace ℝ (ReservationSpace m)}
    (hm : ∀ n, 1 ≤ m n) (hα : 0 < α) (ht : 1 ≤ t)
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m))
    (fR fV fT : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m) (v μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) :
    expectedReservationCost fR (saddlePointDist fR fV fT b v α μ P0 lam1 t) +
        saddlePointDual fR fV fT b v α μ P0 lam1 t *
          (expectedIncurredCost fV fT (saddlePointDist fR fV fT b v α μ P0 lam1 t) (b (t - 1)) -
            v) +
        (1 / (2 * α)) *
          ‖saddlePointDist fR fV fT b v α μ P0 lam1 t -
            saddlePointDist fR fV fT b v α μ P0 lam1 (t - 1)‖ ^ 2 ≤
      expectedReservationCost fR P +
        saddlePointDual fR fV fT b v α μ P0 lam1 t *
          (expectedIncurredCost fV fT P (b (t - 1)) - v) +
        (1 / (2 * α)) *
          (‖P - saddlePointDist fR fV fT b v α μ P0 lam1 (t - 1)‖ ^ 2 -
            ‖P - saddlePointDist fR fV fT b v α μ P0 lam1 t‖ ^ 2) := by
  have h3 := proximalObjective_three_point_le hm fR fV fT b v hα t
    (saddlePointDist fR fV fT b v α μ P0 lam1 (t - 1))
    (saddlePointDual fR fV fT b v α μ P0 lam1 t) hP
  rw [← saddlePointDist_eq_primalStep ht] at h3
  simp only [proximalObjective_def, approxLagrangian_def] at h3
  linarith

/-- Combined one-slot drift-plus-cost inequality retaining the proximal step penalty
`(1 / (2 * α)) * ‖P_t - P_{t-1}‖ ^ 2` on the left-hand side (`1 ≤ t`, `0 < α`, `0 < μ`). -/
theorem lyapunovDrift_div_add_norm_sq_le {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ v α μ : ℝ} {t : ℕ}
    {P : EuclideanSpace ℝ (ReservationSpace m)}
    (hm : ∀ n, 1 ≤ m n) (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v) (hα : 0 < α) (hμ : 0 < μ)
    (ht : 1 ≤ t) (hP : P ∈ Optimization.stdSimplex (ReservationSpace m))
    (b : ℕ → ReservationSpace m) (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) :
    expectedReservationCost fR (saddlePointDist fR fV fT b v α μ P0 lam1 t) +
        lyapunovDrift (saddlePointDual fR fV fT b v α μ P0 lam1) t / μ +
        (1 / (2 * α)) *
          ‖saddlePointDist fR fV fT b v α μ P0 lam1 t -
            saddlePointDist fR fV fT b v α μ P0 lam1 (t - 1)‖ ^ 2 ≤
      driftConst μ Θ v / μ + expectedReservationCost fR P +
        saddlePointDual fR fV fT b v α μ P0 lam1 t *
          (expectedIncurredCost fV fT P (b (t - 1)) - v) +
        (1 / (2 * α)) *
          (‖P - saddlePointDist fR fV fT b v α μ P0 lam1 (t - 1)‖ ^ 2 -
            ‖P - saddlePointDist fR fV fT b v α μ P0 lam1 t‖ ^ 2) := by
  have hdrift := lyapunovDrift_le hm hfV hfT hB hv ht b α μ P0 lam1
  have hdrift_div :
      lyapunovDrift (saddlePointDual fR fV fT b v α μ P0 lam1) t / μ ≤
        driftConst μ Θ v / μ +
          saddlePointDual fR fV fT b v α μ P0 lam1 t *
            (expectedIncurredCost fV fT
              (saddlePointDist fR fV fT b v α μ P0 lam1 t) (b (t - 1)) - v) := by
    have hdiv := div_le_div_of_nonneg_right hdrift hμ.le
    rwa [add_div, mul_assoc, mul_div_cancel_left₀ _ hμ.ne'] at hdiv
  have hprim := approxLagrangian_primalStep_le hm hα ht hP fR fV fT b v μ P0 lam1
  linarith

/-- Unshifted one-slot drift-plus-cost inequality for any `P ∈ stdSimplex (ReservationSpace m)` and
`t ≥ 1`, bounding `Δ(λ_t) / μ` in terms of `expectedReservationCost fR P -
expectedReservationCost fR P_t` with zero `α * Θ ^ 2` residual term for arbitrary
`|ReservationSpace m|`. -/
theorem lyapunovDrift_div_le_unshifted {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ v α μ : ℝ} {t : ℕ}
    {P : EuclideanSpace ℝ (ReservationSpace m)}
    (hm : ∀ n, 1 ≤ m n) (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v) (hα : 0 < α) (hμ : 0 < μ)
    (ht : 1 ≤ t) (hP : P ∈ Optimization.stdSimplex (ReservationSpace m))
    (b : ℕ → ReservationSpace m) (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) :
    lyapunovDrift (saddlePointDual fR fV fT b v α μ P0 lam1) t / μ ≤
      driftConst μ Θ v / μ + expectedReservationCost fR P -
        expectedReservationCost fR (saddlePointDist fR fV fT b v α μ P0 lam1 t) +
        saddlePointDual fR fV fT b v α μ P0 lam1 t *
          (expectedIncurredCost fV fT P (b (t - 1)) - v) +
        (1 / (2 * α)) *
          (‖P - saddlePointDist fR fV fT b v α μ P0 lam1 (t - 1)‖ ^ 2 -
            ‖P - saddlePointDist fR fV fT b v α μ P0 lam1 t‖ ^ 2) := by
  have hfull := lyapunovDrift_div_add_norm_sq_le hm hfV hfT hB hv hα hμ ht hP b P0 lam1
  have hnn : 0 ≤ (1 / (2 * α)) *
      ‖saddlePointDist fR fV fT b v α μ P0 lam1 t -
        saddlePointDist fR fV fT b v α μ P0 lam1 (t - 1)‖ ^ 2 := by positivity
  linarith

/-- Centered Cauchy–Schwarz completion-of-squares bound on `stdSimplex (ReservationSpace m)`:
for `0 < α` and nonnegative bounded reservation costs,
`expectedReservationCost fR Q - expectedReservationCost fR P - (1 / (2 * α)) * ‖P - Q‖ ^ 2 ≤
α * |ReservationSpace m| * Θ ^ 2 / 8`. -/
theorem expectedReservationCost_sub_sub_norm_sq_le {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ α : ℝ} {P Q : EuclideanSpace ℝ (ReservationSpace m)}
    (hfR : ∀ n x, 0 ≤ fR n x) (hB : IsCostBounded m fR fV fT Θ) (hα : 0 < α)
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m))
    (hQ : Q ∈ Optimization.stdSimplex (ReservationSpace m)) :
    expectedReservationCost fR Q - expectedReservationCost fR P - (1 / (2 * α)) * ‖P - Q‖ ^ 2 ≤
      α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 / 8 := by
  let L : ℝ := Real.sqrt (Fintype.card (ReservationSpace m)) * Θ / 2
  have hcs : expectedReservationCost fR Q - expectedReservationCost fR P ≤ L * ‖P - Q‖ := by
    have habs := abs_expectedReservationCost_sub_le_norm hfR hB hQ hP
    rw [norm_sub_rev Q P] at habs
    exact (le_abs_self _).trans habs
  have hL_sq : L ^ 2 = (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 / 4 := by
    simp only [L]
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hsq_nonneg : 0 ≤ (1 / (2 * α)) * (‖P - Q‖ - α * L) ^ 2 := by positivity
  have hid : L * ‖P - Q‖ - (1 / (2 * α)) * ‖P - Q‖ ^ 2 =
      α * L ^ 2 / 2 - (1 / (2 * α)) * (‖P - Q‖ - α * L) ^ 2 := by
    field_simp [hα.ne']; ring
  have hquad : α * L ^ 2 / 2 = α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 / 8 := by
    rw [hL_sq]; ring
  linarith

/-- Shifted one-slot drift-plus-cost inequality for any `P ∈ stdSimplex (ReservationSpace m)` and
`t ≥ 1`, shifting `expectedReservationCost` from `P_t` to `P_{t-1}` at the sharp dimension-aware
cost `α * |ReservationSpace m| * Θ ^ 2 / 8`. -/
theorem lyapunovDrift_div_le_shifted {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ v α μ : ℝ}
    {P0 P : EuclideanSpace ℝ (ReservationSpace m)} {t : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfR : ∀ n x, 0 ≤ fR n x)
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v) (hα : 0 < α) (hμ : 0 < μ)
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m)) (ht : 1 ≤ t)
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m))
    (b : ℕ → ReservationSpace m) (lam1 : ℝ) :
    lyapunovDrift (saddlePointDual fR fV fT b v α μ P0 lam1) t / μ ≤
      driftConst μ Θ v / μ + expectedReservationCost fR P -
        expectedReservationCost fR (saddlePointDist fR fV fT b v α μ P0 lam1 (t - 1)) +
        saddlePointDual fR fV fT b v α μ P0 lam1 t *
          (expectedIncurredCost fV fT P (b (t - 1)) - v) +
        (1 / (2 * α)) *
          (‖P - saddlePointDist fR fV fT b v α μ P0 lam1 (t - 1)‖ ^ 2 -
            ‖P - saddlePointDist fR fV fT b v α μ P0 lam1 t‖ ^ 2) +
        α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 / 8 := by
  have hfull := lyapunovDrift_div_add_norm_sq_le hm hfV hfT hB hv hα hμ ht hP b P0 lam1
  have hPt :
      saddlePointDist fR fV fT b v α μ P0 lam1 t ∈
        Optimization.stdSimplex (ReservationSpace m) :=
    saddlePointDist_mem_stdSimplex hm hP0 fR fV fT b v α μ lam1 t
  have hPprev :
      saddlePointDist fR fV fT b v α μ P0 lam1 (t - 1) ∈
        Optimization.stdSimplex (ReservationSpace m) :=
    saddlePointDist_mem_stdSimplex hm hP0 fR fV fT b v α μ lam1 (t - 1)
  have hshift := expectedReservationCost_sub_sub_norm_sq_le hfR hB hα hPt hPprev
  linarith

/-- Two-state specialization of `lyapunovDrift_div_le_shifted`: when
`Fintype.card (ReservationSpace m) ≤ 2`, the shift residual `α * |ReservationSpace m| * Θ ^ 2 / 8`
is at most `α * Θ ^ 2 / 4`. -/
theorem lyapunovDrift_div_le_paper_of_card_le_two {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ v α μ : ℝ}
    {P0 P : EuclideanSpace ℝ (ReservationSpace m)} {t : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hcard : Fintype.card (ReservationSpace m) ≤ 2)
    (hfR : ∀ n x, 0 ≤ fR n x) (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v) (hα : 0 < α) (hμ : 0 < μ)
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m)) (ht : 1 ≤ t)
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m))
    (b : ℕ → ReservationSpace m) (lam1 : ℝ) :
    lyapunovDrift (saddlePointDual fR fV fT b v α μ P0 lam1) t / μ ≤
      driftConst μ Θ v / μ + expectedReservationCost fR P -
        expectedReservationCost fR (saddlePointDist fR fV fT b v α μ P0 lam1 (t - 1)) +
        saddlePointDual fR fV fT b v α μ P0 lam1 t *
          (expectedIncurredCost fV fT P (b (t - 1)) - v) +
        (1 / (2 * α)) *
          (‖P - saddlePointDist fR fV fT b v α μ P0 lam1 (t - 1)‖ ^ 2 -
            ‖P - saddlePointDist fR fV fT b v α μ P0 lam1 t‖ ^ 2) +
        α * Θ ^ 2 / 4 := by
  have hshift := lyapunovDrift_div_le_shifted hm hfR hfV hfT hB hv hα hμ hP0 ht hP b lam1
  have hcard_r : (Fintype.card (ReservationSpace m) : ℝ) ≤ 2 := Nat.cast_le.2 hcard
  have hnn : 0 ≤ α * Θ ^ 2 := mul_nonneg hα.le (sq_nonneg Θ)
  linarith [show α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 / 8 ≤ α * Θ ^ 2 / 4 by
    nlinarith]

end LyapunovDrift

end Papers.arxiv_2305_15558
