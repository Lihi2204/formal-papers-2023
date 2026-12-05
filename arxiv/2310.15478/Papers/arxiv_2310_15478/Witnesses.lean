module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin So, Zachary Serlin, Makai Mann, Jake
   Gonzales, Kwesi Rutledge, Nicholas Roy, Chuchu Fan, "How to Train Your Neural Control Barrier
   Function: Learning Safety Filters for Complex Input-Constrained Systems", arXiv:2310.15478,
   https://arxiv.org/abs/2310.15478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15478.DiscountedHJ

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End Non-Vacuity Witness for Policy Neural CBFs

Concrete non-degenerate two-dimensional actuated witness (`EuclideanSpace ℝ (Fin 2)` with unit-ball
actuator constraints `Metric.closedBall 0 1`) demonstrating that all hypotheses of Theorems 1, 2,
and 3 (`policyValue_isZeroingControlBarrier`, `pncbf_fwdinvariance`, and
`policyValue_viscosity_solution`) hold jointly on a genuine control-affine system:

- Dynamics: $\dot{x} = -x + u$ on $X = B(0, 2) \subset \mathbb{R}^2$,
  $u \in \mathcal{U} = \overline{B}(0, 1)$.
- Cost and avoid set: $h(x) = \|x\|^2 - 1$, $\mathcal{A} = \{x \in B(0, 2) \mid \|x\| > 1\}$.
- Nominal policy $\pi(x) = 0$ induces flow $\varphi(t, x_0) = e^{-t} x_0$, giving the exact
  smooth policy value function $V^{h,\pi}(x_0) = \|x_0\|^2 - 1$ on $X$.
- Adversarial new nominal policy $\tilde{\pi}(x) = e_0 \in \mathcal{U}$ is filtered by the CBF-QP
  safety filter to keep $\overline{B}(0, 1)$ forward-invariant and safe.

## Main declarations

* `Papers.arxiv_2310_15478.witnessPlanarPncbf`: joint non-vacuity theorem instantiating
  `IsClosedLoopFlow`, `IsTrajCostBounded`, `policyValue_isZeroingControlBarrier`,
  `pncbf_fwdinvariance`, and `policyValue_viscosity_solution` on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- End-to-end instantiation of Theorems 1, 2, and 3 (`arxiv_main.tex`,
  Sections III-A, III-B, and Appendix A).

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient NNReal

namespace Papers.arxiv_2310_15478

section PlanarWitness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def witnessFlow (t : ℝ) (x₀ : E2) : E2 :=
  Real.exp (-t) • x₀

private noncomputable def witnessCost (x : E2) : ℝ :=
  ‖x‖ ^ 2 - 1

private lemma witnessFlow_isClosedLoopFlow :
    IsClosedLoopFlow (fun x : E2 ↦ -x)
      (fun _ : E2 ↦ ContinuousLinearMap.id ℝ E2)
      (Metric.ball (0 : E2) 2) (fun _ : E2 ↦ (0 : E2)) witnessFlow := by
  rw [isClosedLoopFlow_iff]
  refine ⟨fun x₀ hx₀ ↦ ?_, fun x₀ _ s t _ _ ↦ ?_⟩
  · refine ⟨by simp [witnessFlow], fun t ht ↦ ?_, fun t _ ↦ ?_⟩
    · have ht0 : 0 ≤ t := ht
      rw [Metric.mem_ball, dist_zero_right] at hx₀ ⊢
      dsimp only [witnessFlow]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [norm_nonneg x₀]
    · have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-r) • x₀)
          (-(Real.exp (-t) • x₀)) t := by
        have h1 : HasDerivAt (fun r : ℝ ↦ -r) (-1) t := (hasDerivAt_id t).neg
        convert (h1.exp.smul_const x₀) using 1
        simp
      have heq : closedLoopField (fun x : E2 ↦ -x)
          (fun _ : E2 ↦ ContinuousLinearMap.id ℝ E2) (fun _ : E2 ↦ (0 : E2))
          (witnessFlow t x₀) = -(Real.exp (-t) • x₀) := by
        simp [closedLoopField_apply, witnessFlow]
      rw [heq]
      exact hd.hasDerivWithinAt
  · dsimp only [witnessFlow]
    rw [show -(t + s) = -s + -t by ring, Real.exp_add, mul_smul]

private lemma witnessCost_trajBounded :
    IsTrajCostBounded witnessCost (Metric.ball (0 : E2) 2) witnessFlow := by
  rw [isTrajCostBounded_def]
  intro x₀ hx₀
  rw [Metric.mem_ball, dist_zero_right] at hx₀
  refine ⟨5, by norm_num, fun t ht ↦ ?_⟩
  dsimp only [witnessCost, witnessFlow]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hnorm_le : Real.exp (-t) * ‖x₀‖ ≤ 2 := by nlinarith [norm_nonneg x₀]
  have h0 : 0 ≤ Real.exp (-t) * ‖x₀‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg x₀)
  have hsq_le : (Real.exp (-t) * ‖x₀‖) ^ 2 ≤ 4 := by nlinarith
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (Real.exp (-t) * ‖x₀‖)]

private lemma witnessCost_flow_le {t : ℝ} (ht : 0 ≤ t) (x : E2) :
    witnessCost (witnessFlow t x) ≤ witnessCost x := by
  dsimp only [witnessCost, witnessFlow]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hnorm_le : Real.exp (-t) * ‖x‖ ≤ ‖x‖ :=
    mul_le_of_le_one_left (norm_nonneg x) hexp_le
  have h0 : 0 ≤ Real.exp (-t) * ‖x‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg x)
  nlinarith

private lemma policyValue_witnessCost_eq_all (x : E2) :
    policyValue witnessCost witnessFlow x = witnessCost x := by
  refine le_antisymm ?_ ?_
  · rw [policyValue_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact witnessCost_flow_le t.2 x
  · rw [policyValue_def]
    refine le_csSup ⟨witnessCost x, ?_⟩ ⟨0, by simp [witnessCost, witnessFlow]⟩
    rintro _ ⟨t, rfl⟩
    exact witnessCost_flow_le t.2 x

private lemma differentiableAt_policyValue_witnessCost (x₀ : E2) :
    DifferentiableAt ℝ (policyValue witnessCost witnessFlow) x₀ := by
  have heq : policyValue witnessCost witnessFlow = witnessCost :=
    funext policyValue_witnessCost_eq_all
  rw [heq]
  exact ((differentiableAt_id.norm_sq ℝ).sub (differentiableAt_const (1 : ℝ)))

/-- **End-to-end non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)` with control-affine dynamics
`x' = -x + u`, control constraint set `Uset = Metric.closedBall 0 1`, domain `X = Metric.ball 0 2`,
cost `h(x) = ‖x‖^2 - 1`, nominal policy `π(x) = 0`, and adversarial policy `π_tilde(x) = e₀`,
all hypotheses and conclusions of Theorems 1, 2, and 3 hold simultaneously. -/
theorem witnessPlanarPncbf :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -x
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) := fun _ ↦ ContinuousLinearMap.id ℝ _
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    let Uset : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let π_tilde : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t x₀ ↦ Real.exp (-t) • x₀
    IsClosedLoopFlow f g X π φ ∧
      IsTrajCostBounded h X φ ∧
      ODE.IsZeroingControlBarrier f g X (avoidSetOfCost X h) (policyValue h φ) id Uset ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        (ODE.zeroingCbfInputSet f g (policyValue h φ) id Uset x).Nonempty) ∧
      (∀ (hne : ∀ x : EuclideanSpace ℝ (Fin 2),
        (ODE.zeroingCbfInputSet f g (policyValue h φ) id Uset x).Nonempty)
        (x : EuclideanSpace ℝ (Fin 2)),
        cbfQpFilter f g (policyValue h φ) id Uset Metric.isClosed_closedBall
          (convex_closedBall 0 1) π_tilde hne x ∈
          ODE.zeroingCbfInputSet f g (policyValue h φ) id Uset x) ∧
      ((∀ x₀ ∈ X, ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ, DifferentiableAt ℝ ψ x₀ →
        TauCeti.PDE.TouchesFromBelowOn X (policyValue h φ) ψ x₀ →
          max (h x₀ - ψ x₀) ⟪∇ ψ x₀, closedLoopField f g π x₀⟫_ℝ ≤ 0) ∧
       (∀ x₀ ∈ X, ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ, DifferentiableAt ℝ ψ x₀ →
        TauCeti.PDE.TouchesFromAboveOn X (policyValue h φ) ψ x₀ →
          0 ≤ max (h x₀ - ψ x₀) ⟪∇ ψ x₀, closedLoopField f g π x₀⟫_ℝ)) := by
  intro f g X Uset π π_tilde h φ
  have hφ : IsClosedLoopFlow f g X π φ := witnessFlow_isClosedLoopFlow
  have hb : IsTrajCostBounded h X φ := witnessCost_trajBounded
  have hh_cont : ContinuousOn h X := by
    intro x _
    exact ((continuous_norm.pow 2).sub continuous_const).continuousWithinAt
  have hV_all : policyValue h φ = witnessCost := funext policyValue_witnessCost_eq_all
  have hV_cont : ContinuousOn (policyValue h φ) X :=
    hh_cont.congr fun x _ ↦ congrFun hV_all x
  have hπU : ∀ x ∈ X, π x ∈ Uset := fun _ _ ↦ by
    simp [π, Uset]
  have hdiff : ∀ x ∈ X, DifferentiableAt ℝ (policyValue h φ) x :=
    fun x _ ↦ differentiableAt_policyValue_witnessCost x
  have hzcb := policyValue_isZeroingControlBarrier hφ hb.isTrajCostBddAbove hπU hdiff
    ODE.isExtendedClassK_id
  have hne : ∀ x : E2, (ODE.zeroingCbfInputSet f g (policyValue h φ) id Uset x).Nonempty := by
    intro x
    refine ⟨(0 : E2), by simp [Uset], ?_⟩
    have hfd_w : fderiv ℝ witnessCost x = 2 • innerSL ℝ x := by
      have hd : HasFDerivAt witnessCost (2 • innerSL ℝ x) x := by
        convert ((hasFDerivAt_id x).norm_sq.sub_const (1 : ℝ)) using 1
        · rfl
        · simp
      exact hd.fderiv
    change fderiv ℝ (policyValue h φ) x (-x + ContinuousLinearMap.id ℝ E2 0) ≤
      -(policyValue h φ x)
    rw [hV_all, hfd_w]
    simp [witnessCost, inner_neg_right]
    nlinarith [real_inner_self_eq_norm_sq x, sq_nonneg ‖x‖]
  exact ⟨hφ, hb, hzcb, hne,
    fun hne' x ↦ cbfQpFilter_mem Metric.isClosed_closedBall (convex_closedBall 0 1) π_tilde hne' x,
    policyValue_viscosity_solution hφ hh_cont hb hV_cont⟩

end PlanarWitness

end Papers.arxiv_2310_15478
