module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Safe Control of
   Euler-Lagrange Systems with Limited Model Information", arXiv:2309.04839 (v1),
   https://arxiv.org/abs/2309.04839. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04839.Defs
public import Papers.arxiv_2309_04839.JointSpaceBLF
public import PaperLib.Optimization.Control.ControlBarrier
public import TauCeti.Analysis.Calculus.Morse.Linearization

import PaperLib.Analysis.ODE.ExtendedClassK
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Task-Space Safe Control: Backstepping Tracking, Auxiliary CBF, and CBF-QP Safety

Task-space proxy-CBF-BLF safe control (`arXiv:2309.04839v1`, Section II-C Problem 2 and
Section IV): backstepping (`taskJacobian`, `taskVirtualVelocity`, `taskBacksteppingLiteral`,
`taskBacksteppingRepaired`), Proposition 1 (`proposition_task_tracking_repaired`,
`proposition_task_tracking_const_jacobian`), Theorem 3 (`taskPullbackGrad`, `taskAuxBarrier`,
`taskAuxBarrierFDerivP`, `taskAuxBarrierFDerivQ`, `taskCbfPhi0`, `taskCbfPhi1`,
`taskCbfAdmissibleSet`, `theorem_task_cbf_proxy`), and CBF-QP (22) safety (`taskCbfQpControl`,
`theorem_task_safe_closed_loop`, `theorem_task_safe_closed_loop_of_eta_zero`,
`theorem_task_safe_qp_closed_loop`, `theorem_task_safe_qp_closed_loop_of_spatial`).

## Source correspondence (`main.tex`, `arXiv:2309.04839v1`)

* Problem 2 (`\label{probtask}`, lines 296–308); Proposition 1
  (`\label{theorem:tasktracking}`, lines 610–638); Theorem 3
  (`\label{theorem:task}`, lines 641–658); CBF-QP (22) (lines 662–670).
* Errata (`README.md#formalization-notes`, `ErrataCounterexamples.lean`): omitted
  $(\partial\delta/\partial q)$ in
  Prop. 1 (lines 617, 632–635) and $\partial\bar{h}/\partial p$ vs. $\partial\bar{h}/\partial q$
  in Theorem 3 (line 647).
-/

public section

open Filter Matrix Set Topology
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2309_04839

/-! ### Task-Space Backstepping Definitions (Equations 20a–20b) -/

section
variable {n k : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
  (q : EuclideanSpace ℝ (Fin n))

/-- Task-space forward-kinematics Jacobian `J(q) = fderiv ℝ f q` at configuration `q`. -/
noncomputable def taskJacobian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  fderiv ℝ f q

theorem taskJacobian_def : taskJacobian f q = fderiv ℝ f q := by rfl

@[simp, grind =]
theorem taskJacobian_apply : taskJacobian f q = fderiv ℝ f q := by rfl
end

section
variable {n k : ℕ}
  (Jinv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n))
  (κ : EuclideanSpace ℝ (Fin n) → ℝ) (l₁ : ℝ) (pd pdDot : ℝ → EuclideanSpace ℝ (Fin k))
  (p : EuclideanSpace ℝ (Fin k)) (q : EuclideanSpace ℝ (Fin n)) (t : ℝ)

/-- Virtual backstepping velocity `δ(p, q, t) = J†(q) (-l₁ (p - p_d) + ṗ_d - (κ(q)/2) (p - p_d))`
using right inverse `Jinv` and smooth Jacobian norm-squared upper bound `κ`. -/
noncomputable def taskVirtualVelocity : EuclideanSpace ℝ (Fin n) :=
  Jinv q (-l₁ • (p - pd t) + pdDot t - (κ q / 2) • (p - pd t))

theorem taskVirtualVelocity_def : taskVirtualVelocity Jinv κ l₁ pd pdDot p q t =
    Jinv q (-l₁ • (p - pd t) + pdDot t - (κ q / 2) • (p - pd t)) := by rfl

@[simp, grind =]
theorem taskVirtualVelocity_apply : taskVirtualVelocity Jinv κ l₁ pd pdDot p q t =
    Jinv q (-l₁ • (p - pd t) + pdDot t - (κ q / 2) • (p - pd t)) := by rfl
end

section
variable {n k : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) (l₂ : ℝ)
  (dDeltaDP : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n))

section
variable (dDeltaDt q η εη : EuclideanSpace ℝ (Fin n)) (εd : EuclideanSpace ℝ (Fin k))

/-- Literal equation (20b) task-space backstepping control law omitting `(∂δ/∂q)`. -/
noncomputable def taskBacksteppingLiteral : EuclideanSpace ℝ (Fin n) :=
  -l₂ • εη + dDeltaDP (taskJacobian f q η) + dDeltaDt - ((1 / 2 : ℝ) *
    ‖dDeltaDP.comp (taskJacobian f q)‖ ^ 2) • εη - ContinuousLinearMap.adjoint (taskJacobian f q) εd

theorem taskBacksteppingLiteral_def :
    taskBacksteppingLiteral f l₂ dDeltaDP dDeltaDt q η εη εd = -l₂ • εη +
      dDeltaDP (taskJacobian f q η) + dDeltaDt - ((1 / 2 : ℝ) *
      ‖dDeltaDP.comp (taskJacobian f q)‖ ^ 2) • εη -
      ContinuousLinearMap.adjoint (taskJacobian f q) εd := by rfl

@[simp, grind =]
theorem taskBacksteppingLiteral_apply :
    taskBacksteppingLiteral f l₂ dDeltaDP dDeltaDt q η εη εd = -l₂ • εη +
      dDeltaDP (taskJacobian f q η) + dDeltaDt - ((1 / 2 : ℝ) *
      ‖dDeltaDP.comp (taskJacobian f q)‖ ^ 2) • εη -
      ContinuousLinearMap.adjoint (taskJacobian f q) εd := by rfl
end

section
variable (dDeltaDQ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  (dDeltaDt q η εη : EuclideanSpace ℝ (Fin n)) (εd : EuclideanSpace ℝ (Fin k))

/-- Repaired task-space backstepping control law including `(∂δ/∂q) η` and
`D_tot = (∂δ/∂p) J(q) + (∂δ/∂q)` inside `-(1/2) ‖D_tot‖² ε_η`. -/
noncomputable def taskBacksteppingRepaired : EuclideanSpace ℝ (Fin n) :=
  let Dtot := dDeltaDP.comp (taskJacobian f q) + dDeltaDQ; -l₂ • εη + Dtot η + dDeltaDt -
    ((1 / 2 : ℝ) * ‖Dtot‖ ^ 2) • εη - ContinuousLinearMap.adjoint (taskJacobian f q) εd

theorem taskBacksteppingRepaired_def :
    taskBacksteppingRepaired f l₂ dDeltaDP dDeltaDQ dDeltaDt q η εη εd =
      let Dtot := dDeltaDP.comp (taskJacobian f q) + dDeltaDQ; -l₂ • εη + Dtot η + dDeltaDt -
        ((1 / 2 : ℝ) * ‖Dtot‖ ^ 2) • εη - ContinuousLinearMap.adjoint (taskJacobian f q) εd := by
  rfl

@[simp, grind =]
theorem taskBacksteppingRepaired_apply :
    taskBacksteppingRepaired f l₂ dDeltaDP dDeltaDQ dDeltaDt q η εη εd =
      let Dtot := dDeltaDP.comp (taskJacobian f q) + dDeltaDQ; -l₂ • εη + Dtot η + dDeltaDt -
        ((1 / 2 : ℝ) * ‖Dtot‖ ^ 2) • εη - ContinuousLinearMap.adjoint (taskJacobian f q) εd := by
  rfl
end

/-- When `∂δ/∂q = 0`, `taskBacksteppingRepaired` equals `taskBacksteppingLiteral`. -/
theorem taskBacksteppingRepaired_zero
    (dDeltaDt q η εη : EuclideanSpace ℝ (Fin n)) (εd : EuclideanSpace ℝ (Fin k)) :
    taskBacksteppingRepaired f l₂ dDeltaDP 0 dDeltaDt q η εη εd =
      taskBacksteppingLiteral f l₂ dDeltaDP dDeltaDt q η εη εd := by
  simp [taskBacksteppingRepaired_apply, taskBacksteppingLiteral_apply]
end

/-! ### Proposition 1: Task-Space Backstepping Tracking and UUB -/

private lemma inner_le_half_opNorm_sq_add_half_sq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x : E) (A : F →L[ℝ] E) (y : F) {M : ℝ} (hy : ‖y‖ ≤ M) :
    ⟪x, A y⟫ ≤ (1 / 2 : ℝ) * ‖A‖ ^ 2 * ‖x‖ ^ 2 + (1 / 2 : ℝ) * M ^ 2 := by
  have hAy : ‖A y‖ ≤ ‖A‖ * M := (A.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg A))
  have hmul : ‖x‖ * ‖A y‖ ≤ (‖A‖ * ‖x‖) * M := by nlinarith [norm_nonneg x]
  linarith [real_inner_le_norm x (A y), two_mul_le_add_sq (‖A‖ * ‖x‖) M]

private lemma continuousOn_Ici_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g g' : ℝ → E} (hg : ∀ t, 0 ≤ t → HasDerivWithinAt g (g' t) (Ici 0) t) :
    ContinuousOn g (Ici 0) :=
  fun t ht ↦ (hg t ht).continuousWithinAt

/-- Repaired Proposition 1: under `‖e_p‖ < L`, `‖ξ‖ ≤ D₁`,
right-inverse `J(q) J†(q) = I`, `‖J(q)‖² ≤ κ(q)`, and joint Fréchet differentiability of
`δ(p, q, t)`, `taskBacksteppingRepaired` makes `V₂ = (1/2) ‖ε_d‖² + (1/2) ‖ε_η‖²` satisfy
`V̇₂ ≤ -l₁ ‖ε_d‖² - l₂ ‖ε_η‖² + (D₁ + L)²`, hence `ε_d` and `ε_η` are UUB. -/
theorem proposition_task_tracking_repaired {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {Jinv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {κ : EuclideanSpace ℝ (Fin n) → ℝ} {p pd pdDot : ℝ → EuclideanSpace ℝ (Fin k)}
    {q η ep ξ υ : ℝ → EuclideanSpace ℝ (Fin n)}
    {dDeltaDP : ℝ → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {dDeltaDQ : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {dDeltaDt : ℝ → EuclideanSpace ℝ (Fin n)} {l₁ l₂ L D₁ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hproxy : IsTaskProxyTrajectory f p q η ep ξ υ)
    (hpd : ∀ t, 0 ≤ t → HasDerivWithinAt pd (pdDot t) (Ici 0) t)
    (hJinv : ∀ q', (taskJacobian f q').comp (Jinv q') =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)))
    (hκ : ∀ q', ‖taskJacobian f q'‖ ^ 2 ≤ κ q')
    (hep : ∀ t, 0 ≤ t → ‖ep t‖ < L) (hξ : ∀ t, 0 ≤ t → ‖ξ t‖ ≤ D₁)
    (hδ_diff : ∀ t, 0 ≤ t → HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        taskVirtualVelocity Jinv κ l₁ pd pdDot x.1 x.2.1 x.2.2)
      ((dDeltaDP t).comp (ContinuousLinearMap.fst ℝ _ _) + (dDeltaDQ t).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dDeltaDt t)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) (p t, q t, t))
    (hυ : ∀ t, 0 ≤ t → υ t = taskBacksteppingRepaired f l₂ (dDeltaDP t) (dDeltaDQ t) (dDeltaDt t)
      (q t) (η t) (η t - taskVirtualVelocity Jinv κ l₁ pd pdDot (p t) (q t) t) (p t - pd t)) :
    let δ := fun t ↦ taskVirtualVelocity Jinv κ l₁ pd pdDot (p t) (q t) t
    let εd := fun t ↦ p t - pd t; let εη := fun t ↦ η t - δ t
    let V₂ := fun t ↦ (1 / 2 : ℝ) * ‖εd t‖ ^ 2 + (1 / 2 : ℝ) * ‖εη t‖ ^ 2
    (∀ t, 0 ≤ t → ∃ v', HasDerivWithinAt V₂ v' (Ici t) t ∧
        v' ≤ -l₁ * ‖εd t‖ ^ 2 - l₂ * ‖εη t‖ ^ 2 + (D₁ + L) ^ 2) ∧
      IsUniformlyUltimatelyBounded εd ∧ IsUniformlyUltimatelyBounded εη := by
  intro δ εd εη V₂
  have hproxy' := isTaskProxyTrajectory_iff.mp hproxy
  let p' : ℝ → EuclideanSpace ℝ (Fin k) := fun t ↦
    taskJacobian f (q t) (η t) + taskJacobian f (q t) (ep t + ξ t)
  let δ' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    dDeltaDP t (p' t) + dDeltaDQ t (η t + ep t + ξ t) + dDeltaDt t
  have hεd_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt εd (p' t - pdDot t) (Ici 0) t :=
    fun t ht ↦ (hproxy' t ht).2.2.1.sub (hpd t ht)
  have hδ_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt δ (δ' t) (Ici 0) t := fun t ht ↦ by
    have htriple : HasDerivWithinAt (fun s ↦ (p s, q s, s)) (p' t, η t + ep t + ξ t, 1)
        (Ici 0) t :=
      (hproxy' t ht).2.2.1.prodMk ((hproxy' t ht).2.1.prodMk (hasDerivWithinAt_id t (Ici 0)))
    refine ((hδ_diff t ht).comp_hasDerivWithinAt t htriple).congr_deriv ?_
    simp [δ', p', ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
  have hεη_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt εη (υ t - δ' t) (Ici 0) t :=
    fun t ht ↦ (hproxy' t ht).2.2.2.sub (hδ_deriv t ht)
  let V₂' : ℝ → ℝ := fun t ↦ ⟪εd t, p' t - pdDot t⟫ + ⟪εη t, υ t - δ' t⟫
  have hV₂_step : ∀ t, 0 ≤ t → HasDerivWithinAt V₂ (V₂' t) (Ici t) t ∧
      V₂' t ≤ -l₁ * ‖εd t‖ ^ 2 - l₂ * ‖εη t‖ ^ 2 + (D₁ + L) ^ 2 := fun t ht ↦ by
    refine ⟨(((ODE.hasDerivWithinAt_norm_sq
      ((hεd_deriv t ht).mono (Ici_subset_Ici.mpr ht))).const_mul (1 / 2 : ℝ)).add
      ((ODE.hasDerivWithinAt_norm_sq ((hεη_deriv t ht).mono
        (Ici_subset_Ici.mpr ht))).const_mul (1 / 2 : ℝ))).congr_deriv (by dsimp [V₂']; ring), ?_⟩
    have hpert : ‖ep t + ξ t‖ ≤ D₁ + L :=
      (norm_add_le (ep t) (ξ t)).trans (by linarith [hep t ht, hξ t ht])
    let Jt := taskJacobian f (q t); let Dtot := (dDeltaDP t).comp Jt + dDeltaDQ t
    have hV1_in : ⟪εd t, p' t - pdDot t⟫ ≤
        -l₁ * ‖εd t‖ ^ 2 + ⟪εd t, Jt (εη t)⟫ + (D₁ + L) ^ 2 / 2 := by
      have hJδ : Jt (δ t) = -l₁ • εd t + pdDot t - (κ (q t) / 2) • εd t := by
        dsimp [δ]; rw [taskVirtualVelocity_apply]
        simpa [Jt, ContinuousLinearMap.comp_apply, εd] using DFunLike.congr_fun (hJinv (q t))
          (-l₁ • (p t - pd t) + pdDot t - (κ (q t) / 2) • (p t - pd t))
      have hεd_eq : p' t - pdDot t =
          (-l₁ • εd t - (κ (q t) / 2) • εd t + Jt (εη t)) + Jt (ep t + ξ t) := by
        have hη_split : η t = δ t + εη t := by dsimp [εη]; abel
        dsimp [p']; rw [hη_split, map_add, hJδ]; abel
      rw [hεd_eq, inner_add_right, inner_add_right, inner_sub_right, inner_smul_right,
        inner_smul_right, real_inner_self_eq_norm_sq]
      have hκ_le : (1 / 2 : ℝ) * ‖Jt‖ ^ 2 * ‖εd t‖ ^ 2 ≤ (κ (q t) / 2) * ‖εd t‖ ^ 2 := by
        nlinarith [hκ (q t), sq_nonneg ‖εd t‖]
      linarith [inner_le_half_opNorm_sq_add_half_sq (εd t) Jt (ep t + ξ t) hpert]
    have hV2_in : ⟪εη t, υ t - δ' t⟫ ≤
        -l₂ * ‖εη t‖ ^ 2 - ⟪εd t, Jt (εη t)⟫ + (D₁ + L) ^ 2 / 2 := by
      have hεη_eq : υ t - δ' t = -l₂ • εη t - ((1 / 2 : ℝ) * ‖Dtot‖ ^ 2) • εη t -
          Jt.adjoint (εd t) - Dtot (ep t + ξ t) := by
        have hη_split : η t + ep t + ξ t = η t + (ep t + ξ t) := by abel
        dsimp only [δ', p']; rw [hη_split, hυ t ht, taskBacksteppingRepaired_apply]
        simp only [Dtot, add_apply, ContinuousLinearMap.comp_apply, map_add]
        dsimp only [Jt, Dtot, δ, εd, εη]; abel
      rw [hεη_eq, inner_sub_right, inner_sub_right, inner_sub_right, inner_smul_right,
        inner_smul_right, real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right,
        real_inner_comm (Jt (εη t)) (εd t)]
      have hbd2 : -⟪εη t, Dtot (ep t + ξ t)⟫ ≤
          (1 / 2 : ℝ) * ‖Dtot‖ ^ 2 * ‖εη t‖ ^ 2 + (1 / 2 : ℝ) * (D₁ + L) ^ 2 := by
        rw [← inner_neg_right, ← map_neg]
        exact inner_le_half_opNorm_sq_add_half_sq (εη t) Dtot (-(ep t + ξ t))
          (by simpa only [norm_neg] using hpert)
      linarith
    dsimp [V₂']; linarith
  refine ⟨fun t ht ↦ ⟨V₂' t, hV₂_step t ht⟩, ?_⟩
  let μ := 2 * min l₁ l₂; have hμ : 0 < μ := by positivity
  have hV₂_cont : ContinuousOn V₂ (Ici 0) :=
    ((continuousOn_Ici_of_hasDerivWithinAt hεd_deriv).norm.pow 2).const_mul (1 / 2 : ℝ) |>.add
      (((continuousOn_Ici_of_hasDerivWithinAt hεη_deriv).norm.pow 2).const_mul (1 / 2 : ℝ))
  have hV₂_ineq : ∀ s ∈ Ici 0, V₂' s ≤ -μ * V₂ s + (D₁ + L) ^ 2 := fun s hs ↦ by
    dsimp [V₂, μ]
    linarith [(hV₂_step s hs).2, mul_le_mul_of_nonneg_right (min_le_left l₁ l₂) (sq_nonneg ‖εd s‖),
      mul_le_mul_of_nonneg_right (min_le_right l₁ l₂) (sq_nonneg ‖εη s‖)]
  let C : ℝ := max (V₂ 0) ((D₁ + L) ^ 2 / μ) + 1; let B : ℝ := Real.sqrt (2 * C)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by
    have h0 : 0 ≤ V₂ 0 := by dsimp [V₂]; positivity
    linarith [le_max_left (V₂ 0) ((D₁ + L) ^ 2 / μ)])
  have hV₂_bd : ∀ t, 0 ≤ t → V₂ t ≤ C := fun t ht ↦ by
    have hexp : 0 ≤ Real.exp (-μ * t) := (Real.exp_pos _).le
    have h1m : 0 ≤ 1 - Real.exp (-μ * t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hμ hV₂_cont
      (fun s hs ↦ (hV₂_step s hs).1) hV₂_ineq ht
    have hml := le_max_left (V₂ 0) ((D₁ + L) ^ 2 / μ)
    have hmr := le_max_right (V₂ 0) ((D₁ + L) ^ 2 / μ)
    nlinarith [show C = max (V₂ 0) ((D₁ + L) ^ 2 / μ) + 1 from rfl]
  refine ⟨isUniformlyUltimatelyBounded_iff.mpr ⟨B, hB_pos, 0, le_rfl, fun t ht ↦ ?_⟩,
    isUniformlyUltimatelyBounded_iff.mpr ⟨B, hB_pos, 0, le_rfl, fun t ht ↦ ?_⟩⟩
  · have hsq : ‖εd t‖ ^ 2 ≤ 2 * C := by
      have hVt := hV₂_bd t ht; dsimp [V₂] at hVt; linarith [sq_nonneg ‖εη t‖]
    simpa [B, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  · have hsq : ‖εη t‖ ^ 2 ≤ 2 * C := by
      have hVt := hV₂_bd t ht; dsimp [V₂] at hVt; linarith [sq_nonneg ‖εd t‖]
    simpa [B, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

/-- Constant-Jacobian specialization of Proposition 1: when `taskJacobian f q = J₀` is constant,
`∂δ/∂q = 0`, so the exact literal eq. (20b) law `taskBacksteppingLiteral` achieves the same
dissipation bound and uniform ultimate boundedness of `ε_d` and `ε_η`. -/
theorem proposition_task_tracking_const_jacobian {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {J₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {J₀inv : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {p pd pdDot pdDDot : ℝ → EuclideanSpace ℝ (Fin k)}
    {q η ep ξ υ : ℝ → EuclideanSpace ℝ (Fin n)} {l₁ l₂ L D₁ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hf_const : ∀ q', taskJacobian f q' = J₀)
    (hJinv : J₀.comp J₀inv = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)))
    (hproxy : IsTaskProxyTrajectory f p q η ep ξ υ)
    (hpd : ∀ t, 0 ≤ t → HasDerivAt pd (pdDot t) t ∧ HasDerivAt pdDot (pdDDot t) t)
    (hep : ∀ t, 0 ≤ t → ‖ep t‖ < L) (hξ : ∀ t, 0 ≤ t → ‖ξ t‖ ≤ D₁)
    (hυ : ∀ t, 0 ≤ t → υ t = taskBacksteppingLiteral f l₂ (J₀inv.comp (-(l₁ + ‖J₀‖ ^ 2 / 2) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))))
      (J₀inv ((l₁ + ‖J₀‖ ^ 2 / 2) • pdDot t + pdDDot t)) (q t) (η t)
      (η t - taskVirtualVelocity (fun _ ↦ J₀inv) (fun _ ↦ ‖J₀‖ ^ 2) l₁ pd pdDot (p t) (q t) t)
      (p t - pd t)) :
    let δ := fun t ↦ taskVirtualVelocity (fun _ ↦ J₀inv) (fun _ ↦ ‖J₀‖ ^ 2) l₁ pd pdDot
      (p t) (q t) t
    let εd := fun t ↦ p t - pd t; let εη := fun t ↦ η t - δ t
    let V₂ := fun t ↦ (1 / 2 : ℝ) * ‖εd t‖ ^ 2 + (1 / 2 : ℝ) * ‖εη t‖ ^ 2
    (∀ t, 0 ≤ t → ∃ v', HasDerivWithinAt V₂ v' (Ici t) t ∧
        v' ≤ -l₁ * ‖εd t‖ ^ 2 - l₂ * ‖εη t‖ ^ 2 + (D₁ + L) ^ 2) ∧
      IsUniformlyUltimatelyBounded εd ∧ IsUniformlyUltimatelyBounded εη := by
  let c : ℝ := l₁ + ‖J₀‖ ^ 2 / 2
  let dDeltaDP : ℝ → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun _ ↦ J₀inv.comp (-c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)))
  let dDeltaDt : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ J₀inv (c • pdDot t + pdDDot t)
  have hδ_diff : ∀ t, 0 ≤ t → HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        taskVirtualVelocity (fun _ ↦ J₀inv) (fun _ ↦ ‖J₀‖ ^ 2) l₁ pd pdDot x.1 x.2.1 x.2.2)
      ((dDeltaDP t).comp (ContinuousLinearMap.fst ℝ _ _) + (0 : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)).comp ((ContinuousLinearMap.fst ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _)) + (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (dDeltaDt t)).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      (p t, q t, t) := fun t ht ↦ by
    let π₁ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin n) × ℝ)
    let π₃ := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin n) × ℝ))
    have htot := J₀inv.hasFDerivAt.comp (p t, q t, t) (((π₁.hasFDerivAt.sub
      ((hpd t ht).1.hasFDerivAt.comp (p t, q t, t) π₃.hasFDerivAt)).const_smul (-c)).add
      ((hpd t ht).2.hasFDerivAt.comp (p t, q t, t) π₃.hasFDerivAt))
    refine (htot.congr_fderiv (ContinuousLinearMap.ext fun ⟨vp, vq, vt⟩ ↦ ?_)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ⟨x₁, x₂, x₃⟩ ↦ ?_)
    · simp only [dDeltaDP, dDeltaDt, π₁, π₃, add_apply, sub_apply, smul_apply, neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        zero_apply, add_zero, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply, map_add, map_sub,
        map_smul, map_neg, smul_sub, smul_add, smul_smul, neg_smul]
      rw [mul_comm vt c]; abel
    · simp only [taskVirtualVelocity_apply, c, π₁, π₃, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
      congr 1; ext i; simp; ring
  refine proposition_task_tracking_repaired hl₁ hl₂ hproxy
    (fun t ht ↦ (hpd t ht).1.hasDerivWithinAt) (fun q' ↦ by
      have h := hf_const q'; rw [taskJacobian_apply] at h; rw [taskJacobian_apply, h, hJinv])
    (fun q' ↦ by rw [hf_const q']) hep hξ hδ_diff
    (fun t ht ↦ by simpa only [taskBacksteppingRepaired_zero] using hυ t ht)

/-! ### Task-Space Auxiliary CBF and Theorem 3 -/

section
variable {n k : ℕ} (h : EuclideanSpace ℝ (Fin k) → ℝ)
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))

section
variable (p : EuclideanSpace ℝ (Fin k)) (q : EuclideanSpace ℝ (Fin n))

/-- Pullback gradient vector `((∂h/∂p) J(q))ᵀ ∈ ℝⁿ` represented via Riesz duality. -/
noncomputable def taskPullbackGrad : EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ((fderiv ℝ h p).comp (fderiv ℝ f q))

theorem taskPullbackGrad_def : taskPullbackGrad h f p q = (InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin n))).symm ((fderiv ℝ h p).comp (fderiv ℝ f q)) := by rfl

@[simp, grind =]
theorem taskPullbackGrad_apply : taskPullbackGrad h f p q = (InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin n))).symm ((fderiv ℝ h p).comp (fderiv ℝ f q)) := by rfl

theorem inner_taskPullbackGrad_left (v : EuclideanSpace ℝ (Fin n)) :
    ⟪taskPullbackGrad h f p q, v⟫ = fderiv ℝ h p (fderiv ℝ f q v) := by
  rw [taskPullbackGrad_apply, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]

theorem inner_gradient_fderiv_eq_inner_taskPullbackGrad (v : EuclideanSpace ℝ (Fin n)) :
    ⟪∇ h p, fderiv ℝ f q v⟫ = ⟪taskPullbackGrad h f p q, v⟫ := by
  rw [inner_taskPullbackGrad_left, inner_gradient_left]

/-- Task-space CBF input vector `Φ₁ = ((∂h/∂p) J(q))ᵀ = taskPullbackGrad h f p q`. -/
noncomputable def taskCbfPhi1 : EuclideanSpace ℝ (Fin n) := taskPullbackGrad h f p q

theorem taskCbfPhi1_def : taskCbfPhi1 h f p q = taskPullbackGrad h f p q := by rfl

@[simp, grind =]
theorem taskCbfPhi1_apply : taskCbfPhi1 h f p q = taskPullbackGrad h f p q := by rfl
end

section
variable (D₁ L β lam : ℝ) (p : EuclideanSpace ℝ (Fin k)) (q η : EuclideanSpace ℝ (Fin n))

/-- Task-space auxiliary barrier function
`h̄(p, q, η) = ⟪∇ h p, J(q) η⟫ - (1/(2β)) ‖(∂h/∂p) J(q)‖² - β (D₁ + L)² / 2 + λ h(p)`. -/
noncomputable def taskAuxBarrier : ℝ :=
  ⟪∇ h p, fderiv ℝ f q η⟫ - (1 / (2 * β)) * ‖taskPullbackGrad h f p q‖ ^ 2 -
    (β * (D₁ + L) ^ 2) / 2 + lam * h p

theorem taskAuxBarrier_def : taskAuxBarrier h f D₁ L β lam p q η = ⟪∇ h p, fderiv ℝ f q η⟫ -
    (1 / (2 * β)) * ‖taskPullbackGrad h f p q‖ ^ 2 - (β * (D₁ + L) ^ 2) / 2 + lam * h p := by rfl

@[simp, grind =]
theorem taskAuxBarrier_apply : taskAuxBarrier h f D₁ L β lam p q η = ⟪∇ h p, fderiv ℝ f q η⟫ -
    (1 / (2 * β)) * ‖taskPullbackGrad h f p q‖ ^ 2 - (β * (D₁ + L) ^ 2) / 2 + lam * h p := by rfl
end

section
variable (β lam : ℝ) (p : EuclideanSpace ℝ (Fin k)) (q η : EuclideanSpace ℝ (Fin n))

/-- Explicit partial Fréchet derivative `∂h̄/∂p` of `taskAuxBarrier` with respect to `p`. -/
noncomputable def taskAuxBarrierFDerivP : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
  (innerSL ℝ (fderiv ℝ f q (η - (1 / β) • taskPullbackGrad h f p q))).comp
      (TauCeti.hessianOperator h p) + lam • fderiv ℝ h p

theorem taskAuxBarrierFDerivP_def : taskAuxBarrierFDerivP h f β lam p q η =
    (innerSL ℝ (fderiv ℝ f q (η - (1 / β) • taskPullbackGrad h f p q))).comp
        (TauCeti.hessianOperator h p) + lam • fderiv ℝ h p := by rfl

@[simp, grind =]
theorem taskAuxBarrierFDerivP_apply (vp : EuclideanSpace ℝ (Fin k)) :
    taskAuxBarrierFDerivP h f β lam p q η vp = ⟪fderiv ℝ f q
      (η - (1 / β) • taskPullbackGrad h f p q), TauCeti.hessianOperator h p vp⟫ +
        lam * fderiv ℝ h p vp := by
  simp only [taskAuxBarrierFDerivP_def, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_apply, smul_eq_mul]
end

section
variable (β : ℝ) (p : EuclideanSpace ℝ (Fin k)) (q η : EuclideanSpace ℝ (Fin n))

/-- Explicit partial Fréchet derivative `∂h̄/∂q` of `taskAuxBarrier` with respect to `q`. -/
noncomputable def taskAuxBarrierFDerivQ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (innerSL ℝ (∇ h p)).comp ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin k))
    (η - (1 / β) • taskPullbackGrad h f p q)).comp (fderiv ℝ (fderiv ℝ f) q))

theorem taskAuxBarrierFDerivQ_def : taskAuxBarrierFDerivQ h f β p q η =
    (innerSL ℝ (∇ h p)).comp ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin k))
      (η - (1 / β) • taskPullbackGrad h f p q)).comp (fderiv ℝ (fderiv ℝ f) q)) := by rfl

@[simp, grind =]
theorem taskAuxBarrierFDerivQ_apply (vq : EuclideanSpace ℝ (Fin n)) :
    taskAuxBarrierFDerivQ h f β p q η vq =
      ⟪∇ h p, fderiv ℝ (fderiv ℝ f) q vq (η - (1 / β) • taskPullbackGrad h f p q)⟫ := by
  simp [taskAuxBarrierFDerivQ_def, innerSL_apply_apply]
end

section
variable (D₁ L β lam γ : ℝ) (p : EuclideanSpace ℝ (Fin k)) (q η ωHat : EuclideanSpace ℝ (Fin n))

/-- Repaired Theorem 3 CBF drift-and-barrier term `Φ₀` (fixing the line 647 misprint in
`main.tex` by replacing the first two `∂h̄/∂q` occurrences with `∂h̄/∂p`). -/
noncomputable def taskCbfPhi0 : ℝ :=
  let dP := taskAuxBarrierFDerivP h f β lam p q η; let dQ := taskAuxBarrierFDerivQ h f β p q η
  dP (fderiv ℝ f q η) + dQ ωHat - ‖dP.comp (fderiv ℝ f q)‖ * (D₁ + L) - ‖dQ‖ * D₁ +
    γ * taskAuxBarrier h f D₁ L β lam p q η

theorem taskCbfPhi0_def : taskCbfPhi0 h f D₁ L β lam γ p q η ωHat =
    let dP := taskAuxBarrierFDerivP h f β lam p q η; let dQ := taskAuxBarrierFDerivQ h f β p q η
    dP (fderiv ℝ f q η) + dQ ωHat - ‖dP.comp (fderiv ℝ f q)‖ * (D₁ + L) - ‖dQ‖ * D₁ +
      γ * taskAuxBarrier h f D₁ L β lam p q η := by rfl

@[simp, grind =]
theorem taskCbfPhi0_apply : taskCbfPhi0 h f D₁ L β lam γ p q η ωHat =
    let dP := taskAuxBarrierFDerivP h f β lam p q η; let dQ := taskAuxBarrierFDerivQ h f β p q η
    dP (fderiv ℝ f q η) + dQ ωHat - ‖dP.comp (fderiv ℝ f q)‖ * (D₁ + L) - ‖dQ‖ * D₁ +
      γ * taskAuxBarrier h f D₁ L β lam p q η := by rfl

/-- Task-space CBF admissible input halfspace `K_{BF}^p = {u ∈ ℝⁿ | 0 ≤ Φ₀ + ⟪Φ₁, u⟫}`. -/
def taskCbfAdmissibleSet : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | 0 ≤ taskCbfPhi0 h f D₁ L β lam γ p q η ωHat + ⟪taskCbfPhi1 h f p q, u⟫}

theorem taskCbfAdmissibleSet_def : taskCbfAdmissibleSet h f D₁ L β lam γ p q η ωHat =
    {u | 0 ≤ taskCbfPhi0 h f D₁ L β lam γ p q η ωHat + ⟪taskCbfPhi1 h f p q, u⟫} := by rfl

/-- Closed-form minimum-norm QP control law solving CBF-QP (22) via halfspace projection onto
`taskCbfAdmissibleSet`. -/
noncomputable def taskCbfQpControl (υd : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Dynamics.halfspaceProj (taskCbfPhi1 h f p q) (-taskCbfPhi0 h f D₁ L β lam γ p q η ωHat) υd

theorem taskCbfQpControl_def (υd : EuclideanSpace ℝ (Fin n)) :
    taskCbfQpControl h f D₁ L β lam γ p q η ωHat υd = Dynamics.halfspaceProj
      (taskCbfPhi1 h f p q) (-taskCbfPhi0 h f D₁ L β lam γ p q η ωHat) υd := by rfl

@[simp, grind =]
theorem taskCbfQpControl_apply (υd : EuclideanSpace ℝ (Fin n)) :
    taskCbfQpControl h f D₁ L β lam γ p q η ωHat υd = Dynamics.halfspaceProj
      (taskCbfPhi1 h f p q) (-taskCbfPhi0 h f D₁ L β lam γ p q η ωHat) υd := by rfl
end
end

@[simp, grind =]
theorem mem_taskCbfAdmissibleSet_iff {n k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} {D₁ L β lam γ : ℝ}
    {p : EuclideanSpace ℝ (Fin k)} {q η ωHat u : EuclideanSpace ℝ (Fin n)} :
    u ∈ taskCbfAdmissibleSet h f D₁ L β lam γ p q η ωHat ↔
      0 ≤ taskCbfPhi0 h f D₁ L β lam γ p q η ωHat + ⟪taskCbfPhi1 h f p q, u⟫ := by rfl

/-- Joint Fréchet derivative of `taskAuxBarrier` in `(p, q, η)` for `C²` maps `h` and `f`. -/
theorem hasFDerivAt_taskAuxBarrier {n k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) (D₁ L β lam : ℝ)
    (p : EuclideanSpace ℝ (Fin k)) (q η : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        taskAuxBarrier h f D₁ L β lam x.1 x.2.1 x.2.2)
      ((taskAuxBarrierFDerivP h f β lam p q η).comp (ContinuousLinearMap.fst ℝ _ _) +
        (taskAuxBarrierFDerivQ h f β p q η).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
          (taskPullbackGrad h f p q)).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      (p, q, η) := by
  let π₁ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k))
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  let snd := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k))
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  let π₂ := (ContinuousLinearMap.fst ℝ _ _).comp snd
  let π₃ := (ContinuousLinearMap.snd ℝ _ _).comp snd
  let symm : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv
  have h1_J := ((hf.contDiffAt (x := q)).hasFDerivAt_fderiv le_rfl).comp (p, q, η) π₂.hasFDerivAt
  have hterm1 := (((hh.contDiffAt (x := p)).hasFDerivAt_gradient).comp (p, q, η)
    π₁.hasFDerivAt).inner ℝ (h1_J.clm_apply π₃.hasFDerivAt)
  have h2_pb := symm.hasFDerivAt.comp (p, q, η)
    ((((hh.contDiffAt (x := p)).hasFDerivAt_fderiv le_rfl).comp (p, q, η)
      π₁.hasFDerivAt).clm_comp h1_J)
  have hterm2 := ((h2_pb.norm_sq).const_mul (1 / (2 * β))).add_const ((β * (D₁ + L) ^ 2) / 2)
  have hterm3 := (((hh.contDiffAt (x := p)).differentiableAt (by norm_num)).hasFDerivAt.comp
    (p, q, η) π₁.hasFDerivAt).const_mul lam
  refine (((hterm1.sub hterm2).add hterm3).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨vp, vq, vη⟩ ↦ ?_)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ⟨x₁, x₂, x₃⟩ ↦ ?_)
  · have hself : ⟪taskPullbackGrad h f p q,
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          ((fderiv ℝ h p).comp (fderiv ℝ (fderiv ℝ f) q vq) +
            (fderiv ℝ (fderiv ℝ h) p vp).comp (fderiv ℝ f q))⟫ =
        ⟪∇ h p, fderiv ℝ (fderiv ℝ f) q vq (taskPullbackGrad h f p q)⟫ +
          ⟪fderiv ℝ f q (taskPullbackGrad h f p q), TauCeti.hessianOperator h p vp⟫ := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        real_inner_comm (TauCeti.hessianOperator h p vp) _,
        TauCeti.inner_hessianOperator_left, inner_gradient_left]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.compL_apply,
      taskAuxBarrierFDerivP_apply, taskAuxBarrierFDerivQ_apply,
      InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, π₁, snd, π₂, π₃,
      symm, LinearIsometryEquiv.coe_toContinuousLinearEquiv, taskPullbackGrad_apply]
    rw [← taskPullbackGrad_apply, hself, map_sub, map_smul, map_sub, map_smul, inner_add_right,
      inner_sub_left, inner_smul_left, inner_sub_right, inner_smul_right,
      inner_gradient_fderiv_eq_inner_taskPullbackGrad]
    simp only [starRingEnd_apply, star_trivial, real_inner_comm (fderiv ℝ f q η) _]; ring
  · simp only [taskAuxBarrier_apply, taskPullbackGrad_apply, π₁, snd, π₂, π₃, symm,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv, Pi.add_apply,
      Pi.sub_apply]; ring

/-- Partial `p`-Fréchet derivative of `taskAuxBarrier` for `C²` maps `h` and `f`. -/
theorem hasFDerivAt_taskAuxBarrier_p {n k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) (D₁ L β lam : ℝ)
    (p : EuclideanSpace ℝ (Fin k)) (q η : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ taskAuxBarrier h f D₁ L β lam y q η)
      (taskAuxBarrierFDerivP h f β lam p q η) p := by
  have hι : HasFDerivAt (fun y ↦ (y, q, η))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))).prod 0) p :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))).hasFDerivAt.prodMk
      (hasFDerivAt_const (q, η) p)
  refine ((hasFDerivAt_taskAuxBarrier hh hf D₁ L β lam p q η).comp p hι).congr_fderiv
    (ContinuousLinearMap.ext fun vp ↦ ?_); simp

/-- Partial `q`-Fréchet derivative of `taskAuxBarrier` for `C²` maps `h` and `f`. -/
theorem hasFDerivAt_taskAuxBarrier_q {n k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) (D₁ L β lam : ℝ)
    (p : EuclideanSpace ℝ (Fin k)) (q η : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ taskAuxBarrier h f D₁ L β lam p y η)
      (taskAuxBarrierFDerivQ h f β p q η) q := by
  have hι : HasFDerivAt (fun y ↦ (p, y, η))
      ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)).prod
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0)) q :=
    (hasFDerivAt_const p q).prodMk
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt.prodMk
        (hasFDerivAt_const η q))
  refine ((hasFDerivAt_taskAuxBarrier hh hf D₁ L β lam p q η).comp q hι).congr_fderiv
    (ContinuousLinearMap.ext fun vq ↦ ?_); simp

private lemma hasDerivWithinAt_taskAuxBarrier_traj {n k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {p : ℝ → EuclideanSpace ℝ (Fin k)} {q η ep ξ υ : ℝ → EuclideanSpace ℝ (Fin n)}
    {D₁ L β lam : ℝ} (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f)
    (hproxy : IsTaskProxyTrajectory f p q η ep ξ υ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ taskAuxBarrier h f D₁ L β lam (p s) (q s) (η s))
      (taskAuxBarrierFDerivP h f β lam (p t) (q t) (η t)
        (fderiv ℝ f (q t) (η t) + fderiv ℝ f (q t) (ep t + ξ t)) +
        taskAuxBarrierFDerivQ h f β (p t) (q t) (η t) (η t + ep t + ξ t) +
        ⟪taskPullbackGrad h f (p t) (q t), υ t⟫) (Ici 0) t := by
  have hproxy' := isTaskProxyTrajectory_iff.mp hproxy t ht
  have htriple : HasDerivWithinAt (fun s ↦ (p s, q s, η s))
      (fderiv ℝ f (q t) (η t) + fderiv ℝ f (q t) (ep t + ξ t), η t + ep t + ξ t, υ t)
      (Ici 0) t :=
    hproxy'.2.2.1.prodMk (hproxy'.2.1.prodMk hproxy'.2.2.2)
  refine ((hasFDerivAt_taskAuxBarrier hh hf D₁ L β lam (p t) (q t) (η t)).comp_hasDerivWithinAt
    t htriple).congr_deriv ?_
  simp [ContinuousLinearMap.comp_apply]

private lemma taskAuxBarrier_deriv_ge_neg_mul {n k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {D₁ L β lam γ : ℝ} {p : EuclideanSpace ℝ (Fin k)} {q η ωHat ep ξ υ : EuclideanSpace ℝ (Fin n)}
    (hep_eq : ep = virtualTrackingError ωHat η) (hep : ‖ep‖ < L) (hξ : ‖ξ‖ ≤ D₁)
    (hυ : υ ∈ taskCbfAdmissibleSet h f D₁ L β lam γ p q η ωHat) :
    -(γ * taskAuxBarrier h f D₁ L β lam p q η) ≤
      taskAuxBarrierFDerivP h f β lam p q η (fderiv ℝ f q η + fderiv ℝ f q (ep + ξ)) +
        taskAuxBarrierFDerivQ h f β p q η (η + ep + ξ) + ⟪taskPullbackGrad h f p q, υ⟫ := by
  have hpert : ‖ep + ξ‖ ≤ D₁ + L := (norm_add_le ep ξ).trans (by linarith)
  have hq_vel : η + ep + ξ = ωHat + ξ := by
    rw [hep_eq, virtualTrackingError_apply]; abel
  let dP := taskAuxBarrierFDerivP h f β lam p q η
  let dQ := taskAuxBarrierFDerivQ h f β p q η
  have hdP_bd : -dP (fderiv ℝ f q (ep + ξ)) ≤ ‖dP.comp (fderiv ℝ f q)‖ * (D₁ + L) := by
    rw [show -dP (fderiv ℝ f q (ep + ξ)) = dP.comp (fderiv ℝ f q) (-(ep + ξ)) from by
      simp [ContinuousLinearMap.comp_apply]]
    exact ((Real.le_norm_self _).trans ((dP.comp (fderiv ℝ f q)).le_opNorm _)).trans
      (by rw [norm_neg]; exact mul_le_mul_of_nonneg_left hpert (norm_nonneg _))
  have hdQ_bd : -dQ ξ ≤ ‖dQ‖ * D₁ := by
    rw [← map_neg dQ]
    exact ((Real.le_norm_self _).trans (dQ.le_opNorm _)).trans
      (by rw [norm_neg]; exact mul_le_mul_of_nonneg_left hξ (norm_nonneg _))
  have hsplit : dP (fderiv ℝ f q η + fderiv ℝ f q (ep + ξ)) + dQ (η + ep + ξ) +
        ⟪taskPullbackGrad h f p q, υ⟫ =
      dP (fderiv ℝ f q η) + dP (fderiv ℝ f q (ep + ξ)) + (dQ ωHat + dQ ξ) +
        ⟪taskCbfPhi1 h f p q, υ⟫ := by
    dsimp [dP, dQ]; rw [hq_vel, dP.map_add, dQ.map_add, taskCbfPhi1_apply]
  have hmem := mem_taskCbfAdmissibleSet_iff.mp hυ
  rw [taskCbfPhi0_apply] at hmem; linarith

private lemma taskAuxBarrier_lt_fderiv_add_lam_mul {n k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} {D₁ L β lam : ℝ}
    {p : EuclideanSpace ℝ (Fin k)} {q η ep ξ : EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hep : ‖ep‖ < L) (hξ : ‖ξ‖ ≤ D₁) :
    taskAuxBarrier h f D₁ L β lam p q η <
      fderiv ℝ h p (fderiv ℝ f q η + fderiv ℝ f q (ep + ξ)) + lam * h p := by
  have hpert : ‖ep + ξ‖ < D₁ + L := (norm_add_le ep ξ).trans_lt (by linarith)
  have hpert_sq : ‖ep + ξ‖ ^ 2 < (D₁ + L) ^ 2 := by nlinarith [norm_nonneg (ep + ξ)]
  let pb := taskPullbackGrad h f p q
  have hyoung : -⟪pb, ep + ξ⟫ < (1 / (2 * β)) * ‖pb‖ ^ 2 + (β * (D₁ + L) ^ 2) / 2 := by
    have hcs : -⟪pb, ep + ξ⟫ ≤ ‖pb‖ * ‖ep + ξ‖ := by
      simpa only [inner_neg_right, norm_neg] using real_inner_le_norm pb (-(ep + ξ))
    have hsq : 0 ≤ (‖pb‖ - β * ‖ep + ξ‖) ^ 2 / (2 * β) := by positivity
    have hid : (‖pb‖ - β * ‖ep + ξ‖) ^ 2 / (2 * β) =
        (1 / (2 * β)) * ‖pb‖ ^ 2 + (β * ‖ep + ξ‖ ^ 2) / 2 - ‖pb‖ * ‖ep + ξ‖ := by
      field_simp [hβ.ne']; ring
    have hstrict : (β * ‖ep + ξ‖ ^ 2) / 2 < (β * (D₁ + L) ^ 2) / 2 := by nlinarith
    linarith
  have hderiv_eq : fderiv ℝ h p (fderiv ℝ f q η + fderiv ℝ f q (ep + ξ)) =
      ⟪∇ h p, fderiv ℝ f q η⟫ + ⟪pb, ep + ξ⟫ := by
    dsimp [pb]
    rw [map_add, ← inner_taskPullbackGrad_left, ← inner_taskPullbackGrad_left,
      inner_gradient_fderiv_eq_inner_taskPullbackGrad]
  rw [taskAuxBarrier_apply, hderiv_eq]; linarith

/-- Repaired Theorem 3: along a task-space proxy trajectory with
`e_p = ω̂ - η`, `‖e_p(t)‖ < L`, `‖ξ(t)‖ ≤ D₁`, `0 ≤ h(p(0))`, Condition `(i)` `0 ≤ h̄(0)`, and
repaired admissible inputs `υ(t) ∈ K_{BF}^p`, both `0 ≤ h̄(t)` and `0 ≤ h(p(t))` hold for all
`t ≥ 0`. -/
theorem theorem_task_cbf_proxy {n k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {p : ℝ → EuclideanSpace ℝ (Fin k)} {q η ωHat ep ξ υ : ℝ → EuclideanSpace ℝ (Fin n)}
    {D₁ L β lam γ : ℝ} (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f)
    (hlam : 0 < lam) (hγ : 0 < γ) (hβ : 0 < β) (hh0 : 0 ≤ h (p 0))
    (hhBar0 : 0 ≤ taskAuxBarrier h f D₁ L β lam (p 0) (q 0) (η 0))
    (hproxy : IsTaskProxyTrajectory f p q η ep ξ υ)
    (hep_eq : ∀ t, 0 ≤ t → ep t = virtualTrackingError (ωHat t) (η t))
    (hep : ∀ t, 0 ≤ t → ‖ep t‖ < L) (hξ : ∀ t, 0 ≤ t → ‖ξ t‖ ≤ D₁)
    (hυ : ∀ t, 0 ≤ t →
      υ t ∈ taskCbfAdmissibleSet h f D₁ L β lam γ (p t) (q t) (η t) (ωHat t)) :
    (∀ t, 0 ≤ t → 0 ≤ taskAuxBarrier h f D₁ L β lam (p t) (q t) (η t)) ∧
      (∀ t, 0 ≤ t → 0 ≤ h (p t)) := by
  have hproxy' := isTaskProxyTrajectory_iff.mp hproxy
  let hBar : ℝ → ℝ := fun t ↦ taskAuxBarrier h f D₁ L β lam (p t) (q t) (η t)
  let hBar' : ℝ → ℝ := fun t ↦ taskAuxBarrierFDerivP h f β lam (p t) (q t) (η t)
    (fderiv ℝ f (q t) (η t) + fderiv ℝ f (q t) (ep t + ξ t)) +
    taskAuxBarrierFDerivQ h f β (p t) (q t) (η t) (η t + ep t + ξ t) +
    ⟪taskPullbackGrad h f (p t) (q t), υ t⟫
  have hhBar_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt hBar (hBar' t) (Ici 0) t := fun t ht ↦
    hasDerivWithinAt_taskAuxBarrier_traj hh hf hproxy ht
  have hhBar_ineq : ∀ t, 0 ≤ t → -(γ * hBar t) ≤ hBar' t := fun t ht ↦
    taskAuxBarrier_deriv_ge_neg_mul (hep_eq t ht) (hep t ht) (hξ t ht) (hυ t ht)
  have hhBar_nonneg : ∀ t, 0 ≤ t → 0 ≤ hBar t :=
    ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf
      (ODE.isExtendedClassKInf_mul_left hγ) (continuousOn_Ici_of_hasDerivWithinAt hhBar_deriv)
      hhBar0 (fun s hs ↦ (hhBar_deriv s hs).mono (Ici_subset_Ici.mpr hs)) hhBar_ineq
  refine ⟨hhBar_nonneg, ?_⟩
  let hp_fun : ℝ → ℝ := fun t ↦ h (p t)
  let hp_fun' : ℝ → ℝ := fun t ↦
    fderiv ℝ h (p t) (fderiv ℝ f (q t) (η t) + fderiv ℝ f (q t) (ep t + ξ t))
  have hhp_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt hp_fun (hp_fun' t) (Ici 0) t := fun t ht ↦
    (((hh.contDiffAt (x := p t)).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivWithinAt
      t (hproxy' t ht).2.2.1
  have hhp_ineq : ∀ t, 0 ≤ t → -(lam * hp_fun t) ≤ hp_fun' t := fun t ht ↦ by
    have hlt := taskAuxBarrier_lt_fderiv_add_lam_mul (h := h) (f := f) (D₁ := D₁) (L := L)
      (lam := lam) (p := p t) (q := q t) (η := η t) hβ (hep t ht) (hξ t ht)
    have hhBar_t := hhBar_nonneg t ht
    dsimp [hBar, hp_fun, hp_fun'] at hhBar_t hlt ⊢; linarith
  exact ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf
    (ODE.isExtendedClassKInf_mul_left hlam) (continuousOn_Ici_of_hasDerivWithinAt hhp_deriv) hh0
    (fun s hs ↦ (hhp_deriv s hs).mono (Ici_subset_Ici.mpr hs)) hhp_ineq

/-! ### CBF-QP (22) and Closed-Loop Task-Space Safety (Problem 2) -/

section
variable {n k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} {D₁ L β lam γ : ℝ}
  {p : EuclideanSpace ℝ (Fin k)} {q η ωHat : EuclideanSpace ℝ (Fin n)}

private lemma halfspace_or_ne_of_nonempty (υd : EuclideanSpace ℝ (Fin n))
    (hne : (taskCbfAdmissibleSet h f D₁ L β lam γ p q η ωHat).Nonempty) :
    -taskCbfPhi0 h f D₁ L β lam γ p q η ωHat ≤ ⟪taskCbfPhi1 h f p q, υd⟫ ∨
      taskCbfPhi1 h f p q ≠ 0 := by
  by_cases hnom : -taskCbfPhi0 h f D₁ L β lam γ p q η ωHat ≤ ⟪taskCbfPhi1 h f p q, υd⟫
  · exact Or.inl hnom
  · right; intro h0; obtain ⟨u, hu⟩ := hne
    rw [mem_taskCbfAdmissibleSet_iff, h0, inner_zero_left, add_zero] at hu
    rw [h0, inner_zero_left] at hnom; linarith

/-- Feasibility of CBF-QP (22): whenever `K_{BF}^p` is nonempty, `taskCbfQpControl` lies in
`taskCbfAdmissibleSet`. -/
theorem taskCbfQpControl_mem (υd : EuclideanSpace ℝ (Fin n))
    (hne : (taskCbfAdmissibleSet h f D₁ L β lam γ p q η ωHat).Nonempty) :
    taskCbfQpControl h f D₁ L β lam γ p q η ωHat υd ∈
      taskCbfAdmissibleSet h f D₁ L β lam γ p q η ωHat := by
  rw [mem_taskCbfAdmissibleSet_iff, taskCbfQpControl_apply, ← neg_le_iff_add_nonneg']
  exact Dynamics.inner_halfspaceProj_ge _ _ _ (halfspace_or_ne_of_nonempty υd hne)

/-- Optimality of CBF-QP (22): `taskCbfQpControl` minimizes `‖u - υ_d‖²` over `K_{BF}^p`. -/
theorem taskCbfQpControl_minimizer (υd : EuclideanSpace ℝ (Fin n)) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ taskCbfAdmissibleSet h f D₁ L β lam γ p q η ωHat) :
    ‖taskCbfQpControl h f D₁ L β lam γ p q η ωHat υd - υd‖ ^ 2 ≤ ‖u - υd‖ ^ 2 := by
  rw [mem_taskCbfAdmissibleSet_iff, ← neg_le_iff_add_nonneg'] at hu
  rw [taskCbfQpControl_apply]; exact Dynamics.norm_halfspaceProj_sub_sq_le _ _ _ u hu

/-- Uniqueness of the CBF-QP (22) minimizer in `K_{BF}^p`. -/
theorem eq_taskCbfQpControl_of_sq_le {υd u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ taskCbfAdmissibleSet h f D₁ L β lam γ p q η ωHat)
    (hle : ‖u - υd‖ ^ 2 ≤ ‖taskCbfQpControl h f D₁ L β lam γ p q η ωHat υd - υd‖ ^ 2) :
    u = taskCbfQpControl h f D₁ L β lam γ p q η ωHat υd := by
  rw [mem_taskCbfAdmissibleSet_iff, ← neg_le_iff_add_nonneg'] at hu
  rw [taskCbfQpControl_apply] at hle ⊢
  exact Dynamics.eq_halfspaceProj_of_sq_le _ _ _ u hu hle
end

section
variable {n k : ℕ} {sys : EulerLagrangeDynamics n}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} {h : EuclideanSpace ℝ (Fin k) → ℝ}
  {q ω ωHat η τ τd ξDot : ℝ → EuclideanSpace ℝ (Fin n)} {θHat₁ θHat₂ : ℝ → ℝ}
  {L k₁ ε ε₁ ε₂ γθ D₀ D₁ D₂ lam₁ lam₂ ζc ζg β lam γ : ℝ}

/-- Closed-loop task-space safety (Problem 2): combining the adaptive BLF torque `τ` from Theorem 1
with any admissible virtual control `υ t ∈ K_{BF}^p` on the Euler-Lagrange dynamics yields forward
invariance `IsSafeTrajectory h (fun t ↦ f (q t))` and `‖ω̂(t) - η(t)‖ < L` for all `t ≥ 0`. -/
theorem theorem_task_safe_closed_loop {υ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) (hL : 0 < L) (hε : 0 < ε) (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hγθ : 0 < γθ) (hk₁ : blfDampingSum ε ε₁ ε₂ / L ^ 2 < k₁) (hlam : 0 < lam)
    (hγ : 0 < γ) (hβ : 0 < β) (hτd : IsBoundedDisturbance τd D₀)
    (hξ : IsBoundedVelocityNoise (fun s ↦ velocityUncertainty (ω s) (ωHat s)) ξDot D₁ D₂)
    (hM : IsUniformlyPosDefInertia sys.inertia lam₁ lam₂)
    (hCG : IsBoundedCoriolisGravity sys.coriolis sys.gravity ζc ζg)
    (hel : IsEulerLagrangeTrajectory sys q ω τ τd)
    (hη : ∀ t, 0 ≤ t → HasDerivWithinAt η (υ t) (Ici 0) t)
    (hadapt : IsAdaptiveThetaLaw L γθ D₁ (fun s ↦ virtualTrackingError (ωHat s) (η s)) ωHat
      θHat₁ θHat₂) (hτ : ∀ t, 0 ≤ t → τ t = adaptiveBlfTorque lam₂ k₁ ε ε₁ ε₂ (θHat₁ t)
      (θHat₂ t) (blfRegressor (ωHat t) D₁) (virtualTrackingError (ωHat t) (η t)) (υ t))
    (hθ₁0 : 0 < θHat₁ 0) (hθ₂0 : 0 < θHat₂ 0) (hep0 : ‖virtualTrackingError (ωHat 0) (η 0)‖ < L)
    (hh0 : 0 ≤ h (f (q 0))) (hhBar0 : 0 ≤ taskAuxBarrier h f D₁ L β lam (f (q 0)) (q 0) (η 0))
    (hυ : ∀ t, 0 ≤ t →
      υ t ∈ taskCbfAdmissibleSet h f D₁ L β lam γ (f (q t)) (q t) (η t) (ωHat t)) :
    IsSafeTrajectory h (fun t ↦ f (q t)) ∧ ∀ t, 0 ≤ t → ‖ωHat t - η t‖ < L := by
  obtain ⟨hproxy, hvts⟩ := isTaskProxyTrajectory_and_virtualTracking_of_eulerLagrange sys f hel
    (fun t _ ↦ (hf.contDiffAt (x := q t)).differentiableAt (by norm_num))
    (fun t ht ↦ ((isBoundedVelocityNoise_iff.mp hξ).2.2 t ht).1) hη
  have hblf := theorem_blf_virtual_tracking (eq := fun s ↦ virtualTrackingError (ωHat s) (η s))
    hL hε hε₁ hε₂ hγθ hk₁ hτd hξ hM hCG hvts hadapt hτ hθ₁0 hθ₂0 hep0
  have hcbf := theorem_task_cbf_proxy (p := fun t ↦ f (q t)) hh hf hlam hγ hβ hh0 hhBar0 hproxy
    (fun _ _ ↦ rfl) hblf.1 (fun t ht ↦ ((isBoundedVelocityNoise_iff.mp hξ).2.2 t ht).2.1) hυ
  exact ⟨isSafeTrajectory_iff.mpr hcbf.2,
    fun t ht ↦ by simpa only [virtualTrackingError_apply] using hblf.1 t ht⟩

/-- Closed-loop task-space safety when initialized with matching virtual velocity
`η 0 = ωHat 0`. -/
theorem theorem_task_safe_closed_loop_of_eta_zero {υ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) (hL : 0 < L) (hε : 0 < ε) (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hγθ : 0 < γθ) (hk₁ : blfDampingSum ε ε₁ ε₂ / L ^ 2 < k₁) (hlam : 0 < lam)
    (hγ : 0 < γ) (hβ : 0 < β) (hτd : IsBoundedDisturbance τd D₀)
    (hξ : IsBoundedVelocityNoise (fun s ↦ velocityUncertainty (ω s) (ωHat s)) ξDot D₁ D₂)
    (hM : IsUniformlyPosDefInertia sys.inertia lam₁ lam₂)
    (hCG : IsBoundedCoriolisGravity sys.coriolis sys.gravity ζc ζg)
    (hel : IsEulerLagrangeTrajectory sys q ω τ τd)
    (hη : ∀ t, 0 ≤ t → HasDerivWithinAt η (υ t) (Ici 0) t)
    (hadapt : IsAdaptiveThetaLaw L γθ D₁ (fun s ↦ virtualTrackingError (ωHat s) (η s)) ωHat
      θHat₁ θHat₂) (hτ : ∀ t, 0 ≤ t → τ t = adaptiveBlfTorque lam₂ k₁ ε ε₁ ε₂ (θHat₁ t)
      (θHat₂ t) (blfRegressor (ωHat t) D₁) (virtualTrackingError (ωHat t) (η t)) (υ t))
    (hθ₁0 : 0 < θHat₁ 0) (hθ₂0 : 0 < θHat₂ 0) (hη0 : η 0 = ωHat 0) (hh0 : 0 ≤ h (f (q 0)))
    (hhBar0 : 0 ≤ taskAuxBarrier h f D₁ L β lam (f (q 0)) (q 0) (η 0))
    (hυ : ∀ t, 0 ≤ t →
      υ t ∈ taskCbfAdmissibleSet h f D₁ L β lam γ (f (q t)) (q t) (η t) (ωHat t)) :
    IsSafeTrajectory h (fun t ↦ f (q t)) ∧ ∀ t, 0 ≤ t → ‖ωHat t - η t‖ < L :=
  theorem_task_safe_closed_loop hh hf hL hε hε₁ hε₂ hγθ hk₁ hlam hγ hβ hτd hξ hM hCG hel hη
    hadapt hτ hθ₁0 hθ₂0
    (by rw [virtualTrackingError_apply, hη0, sub_self, norm_zero]; exact hL) hh0 hhBar0 hυ

/-- Closed-loop task-space safety under the CBF-QP (22) controller `taskCbfQpControl` assuming
`0 ≤ h (f (q 0))`, Condition `(i)` `0 ≤ taskAuxBarrier h f D₁ L β lam (f (q 0)) (q 0) (η 0)`,
and Condition `(ii)` gated on `Dynamics.safeSet h` along the trajectory. Proved via a
non-circular first-exit argument using `ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc` and the
strict Young inequality from `‖e_p(t)‖ < L`. -/
theorem theorem_task_safe_qp_closed_loop {υd : ℝ → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) (hL : 0 < L) (hε : 0 < ε) (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hγθ : 0 < γθ) (hk₁ : blfDampingSum ε ε₁ ε₂ / L ^ 2 < k₁) (hlam : 0 < lam)
    (hγ : 0 < γ) (hβ : 0 < β) (hτd : IsBoundedDisturbance τd D₀)
    (hξ : IsBoundedVelocityNoise (fun s ↦ velocityUncertainty (ω s) (ωHat s)) ξDot D₁ D₂)
    (hM : IsUniformlyPosDefInertia sys.inertia lam₁ lam₂)
    (hCG : IsBoundedCoriolisGravity sys.coriolis sys.gravity ζc ζg)
    (hel : IsEulerLagrangeTrajectory sys q ω τ τd)
    (hη : ∀ t, 0 ≤ t → HasDerivWithinAt η
      (taskCbfQpControl h f D₁ L β lam γ (f (q t)) (q t) (η t) (ωHat t) (υd t)) (Ici 0) t)
    (hadapt : IsAdaptiveThetaLaw L γθ D₁ (fun s ↦ virtualTrackingError (ωHat s) (η s)) ωHat
      θHat₁ θHat₂) (hτ : ∀ t, 0 ≤ t → τ t = adaptiveBlfTorque lam₂ k₁ ε ε₁ ε₂ (θHat₁ t)
      (θHat₂ t) (blfRegressor (ωHat t) D₁) (virtualTrackingError (ωHat t) (η t))
      (taskCbfQpControl h f D₁ L β lam γ (f (q t)) (q t) (η t) (ωHat t) (υd t)))
    (hθ₁0 : 0 < θHat₁ 0) (hθ₂0 : 0 < θHat₂ 0) (hep0 : ‖virtualTrackingError (ωHat 0) (η 0)‖ < L)
    (hh0 : 0 ≤ h (f (q 0))) (hhBar0 : 0 ≤ taskAuxBarrier h f D₁ L β lam (f (q 0)) (q 0) (η 0))
    (hcond2 : ∀ t, 0 ≤ t → f (q t) ∈ Dynamics.safeSet h →
      (taskCbfAdmissibleSet h f D₁ L β lam γ (f (q t)) (q t) (η t) (ωHat t)).Nonempty) :
    IsSafeTrajectory h (fun t ↦ f (q t)) ∧
      (∀ t, 0 ≤ t → 0 ≤ taskAuxBarrier h f D₁ L β lam (f (q t)) (q t) (η t)) ∧
      ∀ t, 0 ≤ t → ‖ωHat t - η t‖ < L := by
  let υ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    taskCbfQpControl h f D₁ L β lam γ (f (q t)) (q t) (η t) (ωHat t) (υd t)
  have hξ' := isBoundedVelocityNoise_iff.mp hξ
  obtain ⟨hproxy, hvts⟩ := isTaskProxyTrajectory_and_virtualTracking_of_eulerLagrange sys f hel
    (fun t _ ↦ (hf.contDiffAt (x := q t)).differentiableAt (by norm_num))
    (fun t ht ↦ (hξ'.2.2 t ht).1) hη
  have hblf := (theorem_blf_virtual_tracking (eq := fun s ↦ virtualTrackingError (ωHat s) (η s))
    hL hε hε₁ hε₂ hγθ hk₁ hτd hξ hM hCG hvts hadapt hτ hθ₁0 hθ₂0 hep0).1
  have hproxy' := isTaskProxyTrajectory_iff.mp hproxy
  let ep : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ virtualTrackingError (ωHat t) (η t)
  let ξ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ velocityUncertainty (ω t) (ωHat t)
  let hBar : ℝ → ℝ := fun t ↦ taskAuxBarrier h f D₁ L β lam (f (q t)) (q t) (η t)
  let hBar' : ℝ → ℝ := fun t ↦ taskAuxBarrierFDerivP h f β lam (f (q t)) (q t) (η t)
    (fderiv ℝ f (q t) (η t) + fderiv ℝ f (q t) (ep t + ξ t)) +
    taskAuxBarrierFDerivQ h f β (f (q t)) (q t) (η t) (η t + ep t + ξ t) +
    ⟪taskPullbackGrad h f (f (q t)) (q t), υ t⟫
  let hp_fun : ℝ → ℝ := fun t ↦ h (f (q t))
  let hp_fun' : ℝ → ℝ := fun t ↦
    fderiv ℝ h (f (q t)) (fderiv ℝ f (q t) (η t) + fderiv ℝ f (q t) (ep t + ξ t))
  have hhBar_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt hBar (hBar' t) (Ici 0) t := fun t ht ↦
    hasDerivWithinAt_taskAuxBarrier_traj hh hf hproxy ht
  have hhBar_cont : ContinuousOn hBar (Ici 0) := continuousOn_Ici_of_hasDerivWithinAt hhBar_deriv
  have hhp_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt hp_fun (hp_fun' t) (Ici 0) t := fun t ht ↦
    (((hh.contDiffAt (x := f (q t))).differentiableAt
      (by norm_num)).hasFDerivAt).comp_hasDerivWithinAt t (hproxy' t ht).2.2.1
  have hhp_cont : ContinuousOn hp_fun (Ici 0) := continuousOn_Ici_of_hasDerivWithinAt hhp_deriv
  have hsafe_all : ∀ t, 0 ≤ t → 0 ≤ hp_fun t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t, ht, ht_lt⟩ := hnot
    let E : Set ℝ := {s ∈ Icc 0 t | hp_fun s < 0}
    have hE_ne : E.Nonempty := ⟨t, ⟨ht, le_rfl⟩, ht_lt⟩
    have hE_bdd : BddBelow E := ⟨0, fun _ hs ↦ hs.1.1⟩
    let s₁ : ℝ := sInf E
    have hs₁_mem : s₁ ∈ Icc 0 t :=
      ⟨le_csInf hE_ne fun _ hs ↦ hs.1.1, csInf_le hE_bdd ⟨⟨ht, le_rfl⟩, ht_lt⟩⟩
    have hge_Ico : ∀ r ∈ Ico 0 s₁, 0 ≤ hp_fun r := fun r hr ↦ by
      by_contra hlt
      exact (not_le_of_gt hr.2) (csInf_le hE_bdd ⟨⟨hr.1, hr.2.le.trans hs₁_mem.2⟩, not_le.mp hlt⟩)
    have hs₁_ge : 0 ≤ hp_fun s₁ := by
      rcases hs₁_mem.1.eq_or_lt with h0 | hpos
      · rw [← h0]; exact hh0
      · have hne : (𝓝[Ico 0 s₁] s₁).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ico hpos.ne]; exact ⟨hpos.le, le_rfl⟩)
        exact ge_of_tendsto ((hhp_cont s₁ hs₁_mem.1).mono Ico_subset_Ici_self)
          (eventually_nhdsWithin_of_forall hge_Ico)
    have hs₁_le : hp_fun s₁ ≤ 0 := by
      by_contra hpos
      have hpos' : 0 < hp_fun s₁ := not_le.mp hpos
      have hev : ∀ᶠ r in 𝓝[Ici 0] s₁, 0 < hp_fun r :=
        (hhp_cont s₁ hs₁_mem.1) (isOpen_Ioi.mem_nhds hpos')
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ_pos, hball⟩ := hev
      have hbd : ∀ r ∈ E, s₁ + δ ≤ r := fun r hr ↦ by
        have hs₁_le_r : s₁ ≤ r := csInf_le hE_bdd hr
        by_contra hlt
        have hr_ball : r ∈ Metric.ball s₁ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs₁_le_r)]
          linarith
        linarith [show 0 < hp_fun r from hball ⟨hr_ball, hr.1.1⟩, hr.2]
      linarith [le_csInf hE_ne hbd]
    have hs₁_eq : hp_fun s₁ = 0 := le_antisymm hs₁_le hs₁_ge
    have hhBar_s₁ : 0 ≤ hBar s₁ := by
      have hυ_Ico : ∀ r ∈ Ico 0 s₁, υ r ∈ taskCbfAdmissibleSet h f D₁ L β lam γ
          (f (q r)) (q r) (η r) (ωHat r) := fun r hr ↦
        taskCbfQpControl_mem (υd r)
          (hcond2 r hr.1 ((Dynamics.mem_safeSet_iff h _).mpr (hge_Ico r hr)))
      have hneg := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := γ)
        (V := fun r ↦ -hBar r) (V' := fun r ↦ -hBar' r)
        (hhBar_cont.neg.mono fun _ hr ↦ hr.1)
        (fun r hr ↦ ((hhBar_deriv r hr.1).mono (Ici_subset_Ici.mpr hr.1)).neg)
        (fun r hr ↦ by
          have hineq := taskAuxBarrier_deriv_ge_neg_mul
            (rfl : ep r = virtualTrackingError (ωHat r) (η r))
            (hblf r hr.1) (hξ'.2.2 r hr.1).2.1 (hυ_Ico r hr)
          linarith) ⟨hs₁_mem.1, le_rfl⟩
      have hexp0 : -hBar 0 * Real.exp (-(γ * (s₁ - 0))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hhBar0) (Real.exp_pos _).le
      linarith
    have hp'_pos : 0 < hp_fun' s₁ := by
      have hlt := taskAuxBarrier_lt_fderiv_add_lam_mul (h := h) (f := f) (D₁ := D₁) (L := L)
        (lam := lam) (p := f (q s₁)) (q := q s₁) (η := η s₁) hβ (hblf s₁ hs₁_mem.1)
        (hξ'.2.2 s₁ hs₁_mem.1).2.1
      have hh0_s₁ : lam * hp_fun s₁ = 0 := by simp [hp_fun, hs₁_eq]
      dsimp [hBar, hp_fun, hp_fun'] at hhBar_s₁ hlt hh0_s₁ ⊢
      linarith
    have htend : Tendsto (slope hp_fun s₁) (𝓝[Ici s₁ \ {s₁}] s₁) (𝓝 (hp_fun' s₁)) :=
      hasDerivWithinAt_iff_tendsto_slope.mp
        ((hhp_deriv s₁ hs₁_mem.1).mono (Ici_subset_Ici.mpr hs₁_mem.1))
    have hev : ∀ᶠ y in 𝓝[Ici s₁ \ {s₁}] s₁, 0 < slope hp_fun s₁ y :=
      htend (isOpen_Ioi.mem_nhds hp'_pos)
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hslope⟩ := hev
    have hex : ∃ s ∈ E, s < s₁ + δ := by
      by_contra hnone
      push Not at hnone
      linarith [le_csInf hE_ne hnone]
    obtain ⟨s, hs_mem, hs_lt⟩ := hex
    have hs₁_le_s : s₁ ≤ s := csInf_le hE_bdd hs_mem
    have hs_gt : s₁ < s := lt_of_le_of_ne hs₁_le_s (fun h_eq ↦ by
      have h0 : hp_fun s = 0 := by rw [← h_eq]; exact hs₁_eq
      linarith [hs_mem.2])
    have hs_ball : s ∈ Metric.ball s₁ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      linarith
    have hpos_slope : 0 < slope hp_fun s₁ s := hslope ⟨hs_ball, hs_gt.le, hs_gt.ne'⟩
    rw [slope_def_field, hs₁_eq, sub_zero] at hpos_slope
    have hpos_hp : 0 < hp_fun s := lt_of_not_ge fun hle ↦
      (div_nonpos_of_nonpos_of_nonneg hle (sub_pos.mpr hs_gt).le).not_gt hpos_slope
    linarith [hs_mem.2]
  have hυ_all : ∀ t, 0 ≤ t →
      υ t ∈ taskCbfAdmissibleSet h f D₁ L β lam γ (f (q t)) (q t) (η t) (ωHat t) :=
    fun t ht ↦ taskCbfQpControl_mem (υd t)
      (hcond2 t ht ((Dynamics.mem_safeSet_iff h _).mpr (hsafe_all t ht)))
  have hcbf := theorem_task_cbf_proxy (p := fun t ↦ f (q t)) hh hf hlam hγ hβ hh0 hhBar0 hproxy
    (fun _ _ ↦ rfl) hblf (fun t ht ↦ (hξ'.2.2 t ht).2.1) hυ_all
  exact ⟨isSafeTrajectory_iff.mpr hcbf.2, hcbf.1,
    fun t ht ↦ by simpa only [virtualTrackingError_apply] using hblf t ht⟩

/-- Spatial-Condition-`(ii)` specialization of `theorem_task_safe_qp_closed_loop` when
`K_{BF}^p` is nonempty at every `(q, η, ω̂)` with `f q ∈ Dynamics.safeSet h`. -/
theorem theorem_task_safe_qp_closed_loop_of_spatial {υd : ℝ → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) (hL : 0 < L) (hε : 0 < ε) (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hγθ : 0 < γθ) (hk₁ : blfDampingSum ε ε₁ ε₂ / L ^ 2 < k₁) (hlam : 0 < lam)
    (hγ : 0 < γ) (hβ : 0 < β) (hτd : IsBoundedDisturbance τd D₀)
    (hξ : IsBoundedVelocityNoise (fun s ↦ velocityUncertainty (ω s) (ωHat s)) ξDot D₁ D₂)
    (hM : IsUniformlyPosDefInertia sys.inertia lam₁ lam₂)
    (hCG : IsBoundedCoriolisGravity sys.coriolis sys.gravity ζc ζg)
    (hel : IsEulerLagrangeTrajectory sys q ω τ τd)
    (hη : ∀ t, 0 ≤ t → HasDerivWithinAt η
      (taskCbfQpControl h f D₁ L β lam γ (f (q t)) (q t) (η t) (ωHat t) (υd t)) (Ici 0) t)
    (hadapt : IsAdaptiveThetaLaw L γθ D₁ (fun s ↦ virtualTrackingError (ωHat s) (η s)) ωHat
      θHat₁ θHat₂) (hτ : ∀ t, 0 ≤ t → τ t = adaptiveBlfTorque lam₂ k₁ ε ε₁ ε₂ (θHat₁ t)
      (θHat₂ t) (blfRegressor (ωHat t) D₁) (virtualTrackingError (ωHat t) (η t))
      (taskCbfQpControl h f D₁ L β lam γ (f (q t)) (q t) (η t) (ωHat t) (υd t)))
    (hθ₁0 : 0 < θHat₁ 0) (hθ₂0 : 0 < θHat₂ 0) (hep0 : ‖virtualTrackingError (ωHat 0) (η 0)‖ < L)
    (hh0 : 0 ≤ h (f (q 0))) (hhBar0 : 0 ≤ taskAuxBarrier h f D₁ L β lam (f (q 0)) (q 0) (η 0))
    (hcond2 : ∀ q0 η0 ωHat0, f q0 ∈ Dynamics.safeSet h →
      (taskCbfAdmissibleSet h f D₁ L β lam γ (f q0) q0 η0 ωHat0).Nonempty) :
    IsSafeTrajectory h (fun t ↦ f (q t)) ∧
      (∀ t, 0 ≤ t → 0 ≤ taskAuxBarrier h f D₁ L β lam (f (q t)) (q t) (η t)) ∧
      ∀ t, 0 ≤ t → ‖ωHat t - η t‖ < L :=
  theorem_task_safe_qp_closed_loop hh hf hL hε hε₁ hε₂ hγθ hk₁ hlam hγ hβ hτd hξ hM hCG hel hη
    hadapt hτ hθ₁0 hθ₂0 hep0 hh0 hhBar0 fun t _ ht_safe ↦ hcond2 (q t) (η t) (ωHat t) ht_safe
end

end Papers.arxiv_2309_04839
