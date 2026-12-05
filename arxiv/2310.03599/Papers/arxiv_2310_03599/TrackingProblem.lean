module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Zavrakli, Andrew Parnell, and
   Subhrakanti Dey, "Output Feedback Reinforcement Learning with Parameter Optimisation for
   Temperature Control in a Material Extrusion Additive Manufacturing system",
   arXiv:2310.03599 (v1), https://arxiv.org/abs/2310.03599. Original paper copyright (c) 2023
   Eleni Zavrakli, Andrew Parnell, and Subhrakanti Dey, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Linear Quadratic Output Feedback Tracking and Bellman Optimality

This module formalizes the discrete-time state-space tracking model, exogenous reference
dynamics, infinite-horizon discounted Linear Quadratic Tracking (LQT) performance index, cost-to-go
value function, Bellman functional equation, and Bellman Principle of Optimality from Section 2
of Eleni Zavrakli, Andrew Parnell, and Subhrakanti Dey, *Output Feedback Reinforcement Learning
with Parameter Optimisation for Temperature Control in a Material Extrusion Additive Manufacturing
system* (`arXiv:2310.03599v1`):

1. **Discrete-time linear state-space and reference dynamics** (`\eqref{original_sys}`,
   `\eqref{reference_sys}`, `main.tex:77–94`): `stateTrajectory`, `outputTrajectory`,
   `IsLinearOutputSystem`, and `refTrajectory`.
2. **Stage tracking cost and infinite-horizon discounted LQT performance index**
   (`\eqref{cost_func}`, `main.tex:96–100`): `lqtStageCost`, `lqtStateStageCost`, nonnegativity
   under positive-semidefinite weights `Q` and `R`, and `lqtPerformanceIndex`.
3. **Cost-to-go value function, Bellman equation, and Principle of Optimality** (`Definition 1`,
   `\eqref{perf_index}`, `\eqref{bellman_general}`, `main.tex:102–114`): `tailPolicy`,
   `prependControl`, `lqtValueFunction`, the Markov time-shift identity
   `lqtValueFunction_eq_performanceIndex_shifted`, the Bellman functional equation
   `lqtValueFunction_eq_stageCost_add_mul_succ`, and the formal Principle of Optimality
   `isOptimalLqtPolicy_tailPolicy`.

## Main declarations

- `Papers.arxiv_2310_03599.stateTrajectory`, `Papers.arxiv_2310_03599.outputTrajectory`,
  `Papers.arxiv_2310_03599.IsLinearOutputSystem`,
  `Papers.arxiv_2310_03599.isLinearOutputSystem_iff`.
- `Papers.arxiv_2310_03599.refTrajectory`, `Papers.arxiv_2310_03599.refTrajectory_one`.
- `Papers.arxiv_2310_03599.lqtStageCost`, `Papers.arxiv_2310_03599.lqtStateStageCost`,
  `Papers.arxiv_2310_03599.lqtStageCost_nonneg`,
  `Papers.arxiv_2310_03599.lqtStateStageCost_nonneg`,
  `Papers.arxiv_2310_03599.lqtPerformanceIndex`.
- `Papers.arxiv_2310_03599.tailPolicy`, `Papers.arxiv_2310_03599.prependControl`,
  `Papers.arxiv_2310_03599.lqtValueFunction`,
  `Papers.arxiv_2310_03599.lqtValueFunction_zero`,
  `Papers.arxiv_2310_03599.lqtValueFunction_eq_performanceIndex_shifted`,
  `Papers.arxiv_2310_03599.lqtValueFunction_eq_stageCost_add_mul_succ`,
  `Papers.arxiv_2310_03599.IsSummableLqtPolicy`, `Papers.arxiv_2310_03599.IsOptimalLqtPolicy`,
  `Papers.arxiv_2310_03599.isOptimalLqtPolicy_tailPolicy`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2310.03599v1`):
- `\label{original_sys}` (`main.tex:77–80`): `stateTrajectory`, `outputTrajectory`,
  `IsLinearOutputSystem`, `isLinearOutputSystem_iff`.
- `\label{reference_sys}` (`main.tex:91–94`): `refTrajectory`, `refTrajectory_zero`,
  `refTrajectory_succ`, `refTrajectory_add`, `refTrajectory_one`.
- `\label{cost_func}` (`main.tex:96–100`): `lqtStageCost`, `lqtStateStageCost`,
  `lqtStageCost_nonneg`, `lqtStateStageCost_nonneg`, `lqtPerformanceIndex`.
- `Definition 1` (`main.tex:102–104`): `tailPolicy`, `prependControl`, `IsSummableLqtPolicy`,
  `IsOptimalLqtPolicy`, `isOptimalLqtPolicy_tailPolicy`.
- `\label{perf_index}` and `\label{bellman_general}` (`main.tex:106–114`): `lqtValueFunction`,
  `lqtValueFunction_zero`, `lqtValueFunction_eq_performanceIndex_shifted`,
  `lqtValueFunction_eq_stageCost_add_mul_succ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_03599

open Matrix

/-! ### 1. Discrete-time state-space and reference trajectories -/

section StateTrajectories

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Discrete-time linear state trajectory `x(t)` starting at `x₀ : n → ℝ` under transition
matrix `A : Matrix n n ℝ`, input matrix `B : Matrix n m ℝ`, and control sequence `u : ℕ → m → ℝ`,
defined by `x(0) = x₀` and `x(t + 1) = A x(t) + B u(t)`. -/
def stateTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ℕ → n → ℝ :=
  Matrix.controlTrajectory A B x₀ u

/-- Definitional unfolding of `stateTrajectory`. -/
theorem stateTrajectory_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    stateTrajectory A B x₀ u = Matrix.controlTrajectory A B x₀ u := rfl

/-- At time `t = 0`, `stateTrajectory A B x₀ u 0` equals `x₀`. -/
@[simp, grind =]
lemma stateTrajectory_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    stateTrajectory A B x₀ u 0 = x₀ := rfl

/-- One-step state update `x(t + 1) = A x(t) + B u(t)` for `stateTrajectory`. -/
@[simp, grind =]
lemma stateTrajectory_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ)
    (t : ℕ) :
    stateTrajectory A B x₀ u (t + 1) =
      A *ᵥ stateTrajectory A B x₀ u t + B *ᵥ u t := rfl

/-- Time-shift semigroup property of `stateTrajectory`. -/
theorem stateTrajectory_add_time (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (t k : ℕ) :
    stateTrajectory A B x₀ u (t + k) =
      stateTrajectory A B (stateTrajectory A B x₀ u t) (fun s ↦ u (t + s)) k :=
  Matrix.controlTrajectory_add_time A B x₀ u t k

/-- Sensor output trajectory `y(t) = C x(t)` associated with `stateTrajectory A B x₀ u`. -/
def outputTrajectory {p : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) : p → ℝ :=
  C *ᵥ stateTrajectory A B x₀ u t

/-- Definitional unfolding of `outputTrajectory`. -/
theorem outputTrajectory_def {p : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    outputTrajectory A B C x₀ u t = C *ᵥ stateTrajectory A B x₀ u t := rfl

/-- Evaluation of `outputTrajectory` at time `t`. -/
@[simp, grind =]
lemma outputTrajectory_apply {p : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    outputTrajectory A B C x₀ u t = C *ᵥ stateTrajectory A B x₀ u t := rfl

/-- Predicate asserting that `(x, y)` satisfies the discrete-time state-space equations
`x(t + 1) = A x(t) + B u(t)` and `y(t) = C x(t)` from initial state `x(0) = x₀`. -/
def IsLinearOutputSystem {p : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (x₀ : n → ℝ) (x : ℕ → n → ℝ) (y : ℕ → p → ℝ) (u : ℕ → m → ℝ) : Prop :=
  x 0 = x₀ ∧ (∀ t : ℕ, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧ (∀ t : ℕ, y t = C *ᵥ x t)

/-- Definitional unfolding of `IsLinearOutputSystem`. -/
theorem isLinearOutputSystem_def {p : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (x₀ : n → ℝ) (x : ℕ → n → ℝ) (y : ℕ → p → ℝ) (u : ℕ → m → ℝ) :
    IsLinearOutputSystem A B C x₀ x y u ↔
      x 0 = x₀ ∧ (∀ t : ℕ, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧ (∀ t : ℕ, y t = C *ᵥ x t) :=
  Iff.rfl

/-- Uniqueness characterization of solutions to `IsLinearOutputSystem`: `(x, y)` solves the
state-space equations from `x₀` under `u` if and only if `x = stateTrajectory A B x₀ u` and
`y = outputTrajectory A B C x₀ u`. -/
theorem isLinearOutputSystem_iff {p : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (x₀ : n → ℝ) (x : ℕ → n → ℝ) (y : ℕ → p → ℝ) (u : ℕ → m → ℝ) :
    IsLinearOutputSystem A B C x₀ x y u ↔
      x = stateTrajectory A B x₀ u ∧ y = outputTrajectory A B C x₀ u := by
  refine ⟨fun ⟨hx₀, hxstep, hy⟩ ↦ ?_, ?_⟩
  · have hx : x = stateTrajectory A B x₀ u := by
      funext t
      induction t with
      | zero => exact hx₀
      | succ t ih => rw [hxstep t, ih, stateTrajectory_succ]
    refine ⟨hx, funext fun t ↦ ?_⟩
    rw [hy t, hx, outputTrajectory_apply]
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

end StateTrajectories

section ReferenceTrajectories

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- Exogenous reference trajectory `r(t) = F^t r₀` solving `r(t + 1) = F r(t)` from `r(0) = r₀`. -/
def refTrajectory (F : Matrix p p ℝ) (r₀ : p → ℝ) (t : ℕ) : p → ℝ :=
  (F ^ t) *ᵥ r₀

/-- Definitional unfolding of `refTrajectory`. -/
theorem refTrajectory_def (F : Matrix p p ℝ) (r₀ : p → ℝ) (t : ℕ) :
    refTrajectory F r₀ t = (F ^ t) *ᵥ r₀ := rfl

/-- At `t = 0`, `refTrajectory F r₀ 0` equals `r₀`. -/
@[simp, grind =]
lemma refTrajectory_zero (F : Matrix p p ℝ) (r₀ : p → ℝ) :
    refTrajectory F r₀ 0 = r₀ := by
  simp [refTrajectory]

/-- One-step reference update `r(t + 1) = F r(t)` for `refTrajectory`. -/
@[simp, grind =]
lemma refTrajectory_succ (F : Matrix p p ℝ) (r₀ : p → ℝ) (t : ℕ) :
    refTrajectory F r₀ (t + 1) = F *ᵥ refTrajectory F r₀ t := by
  simp [refTrajectory, pow_succ', mulVec_mulVec]

/-- Time-shift property `refTrajectory F r₀ (t + k) = refTrajectory F (refTrajectory F r₀ t) k`. -/
theorem refTrajectory_add (F : Matrix p p ℝ) (r₀ : p → ℝ) (t k : ℕ) :
    refTrajectory F r₀ (t + k) = refTrajectory F (refTrajectory F r₀ t) k := by
  rw [refTrajectory, refTrajectory, refTrajectory, Nat.add_comm t k, pow_add, mulVec_mulVec]

/-- When `F = 1`, `refTrajectory 1 r₀ t` is the constant signal `r₀`. -/
@[simp, grind =]
theorem refTrajectory_one (r₀ : p → ℝ) (t : ℕ) :
    refTrajectory (1 : Matrix p p ℝ) r₀ t = r₀ := by
  simp [refTrajectory]

end ReferenceTrajectories

/-! ### 2. Stage tracking cost and infinite-horizon LQT performance index -/

section StageCost

variable {m p : Type*} [Fintype m] [Fintype p]

/-- Instantaneous quadratic tracking and control cost
`(y - r)ᵀ Q (y - r) + uᵀ R u`. -/
def lqtStageCost (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (y r : p → ℝ) (u : m → ℝ) : ℝ :=
  (y - r) ⬝ᵥ (Q *ᵥ (y - r)) + u ⬝ᵥ (R *ᵥ u)

/-- Definitional unfolding of `lqtStageCost`. -/
theorem lqtStageCost_def (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (y r : p → ℝ) (u : m → ℝ) :
    lqtStageCost Q R y r u = (y - r) ⬝ᵥ (Q *ᵥ (y - r)) + u ⬝ᵥ (R *ᵥ u) := rfl

/-- When `Q` and `R` are positive semidefinite, `lqtStageCost Q R y r u` is nonnegative. -/
theorem lqtStageCost_nonneg {Q : Matrix p p ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (y r : p → ℝ) (u : m → ℝ) :
    0 ≤ lqtStageCost Q R y r u := by
  have hy : 0 ≤ (y - r) ⬝ᵥ (Q *ᵥ (y - r)) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (y - r)
  have hu : 0 ≤ u ⬝ᵥ (R *ᵥ u) := by
    simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg u
  exact add_nonneg hy hu

/-- Instantaneous quadratic tracking and control cost expressed directly in the system state `x`:
`(C x - r)ᵀ Q (C x - r) + uᵀ R u`. -/
def lqtStateStageCost {n : Type*} [Fintype n] (C : Matrix p n ℝ) (Q : Matrix p p ℝ)
    (R : Matrix m m ℝ) (x : n → ℝ) (r : p → ℝ) (u : m → ℝ) : ℝ :=
  lqtStageCost Q R (C *ᵥ x) r u

/-- Definitional unfolding of `lqtStateStageCost`. -/
theorem lqtStateStageCost_def {n : Type*} [Fintype n] (C : Matrix p n ℝ) (Q : Matrix p p ℝ)
    (R : Matrix m m ℝ) (x : n → ℝ) (r : p → ℝ) (u : m → ℝ) :
    lqtStateStageCost C Q R x r u = (C *ᵥ x - r) ⬝ᵥ (Q *ᵥ (C *ᵥ x - r)) + u ⬝ᵥ (R *ᵥ u) := rfl

/-- When `Q` and `R` are positive semidefinite, `lqtStateStageCost C Q R x r u` is nonnegative. -/
theorem lqtStateStageCost_nonneg {n : Type*} [Fintype n] (C : Matrix p n ℝ) {Q : Matrix p p ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) (x : n → ℝ) (r : p → ℝ)
    (u : m → ℝ) :
    0 ≤ lqtStateStageCost C Q R x r u :=
  lqtStageCost_nonneg hQ hR (C *ᵥ x) r u

end StageCost

section PerformanceIndex

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq p]

/-- Infinite-horizon discounted Linear Quadratic Tracking (LQT) performance index
`J(x₀, r₀, u) = ∑' t : ℕ, γ^t ((C x(t) - r(t))ᵀ Q (C x(t) - r(t)) + u(t)ᵀ R u(t))`. -/
noncomputable def lqtPerformanceIndex (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (F : Matrix p p ℝ) (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (γ : ℝ)
    (x₀ : n → ℝ) (r₀ : p → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t *
    lqtStateStageCost C Q R (stateTrajectory A B x₀ u t) (refTrajectory F r₀ t) (u t)

/-- Definitional unfolding of `lqtPerformanceIndex`. -/
theorem lqtPerformanceIndex_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (F : Matrix p p ℝ) (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (γ : ℝ)
    (x₀ : n → ℝ) (r₀ : p → ℝ) (u : ℕ → m → ℝ) :
    lqtPerformanceIndex A B C F Q R γ x₀ r₀ u =
      ∑' t : ℕ, γ ^ t *
        lqtStateStageCost C Q R (stateTrajectory A B x₀ u t) (refTrajectory F r₀ t) (u t) := rfl

end PerformanceIndex

/-! ### 3. Cost-to-go value function, Bellman equation, and Principle of Optimality -/

section PolicyShift

/-- Tail policy `u_t = (k ↦ u (t + k))` starting at time step `t`. -/
def tailPolicy {m : Type*} (u : ℕ → m → ℝ) (t k : ℕ) : m → ℝ :=
  u (t + k)

/-- Definitional unfolding of `tailPolicy`. -/
theorem tailPolicy_def {m : Type*} (u : ℕ → m → ℝ) (t k : ℕ) :
    tailPolicy u t k = u (t + k) := rfl

/-- Evaluation of `tailPolicy`. -/
@[simp, grind =]
lemma tailPolicy_apply {m : Type*} (u : ℕ → m → ℝ) (t k : ℕ) :
    tailPolicy u t k = u (t + k) := rfl

/-- Policy concatenation `prependControl u t v` agreeing with `u` on `s < t` and switching to
`v (s - t)` for `t ≤ s`. -/
def prependControl {m : Type*} (u v : ℕ → m → ℝ) (t s : ℕ) : m → ℝ :=
  if s < t then u s else v (s - t)

/-- On times `s < t`, `prependControl u v t s = u s`. -/
@[simp, grind =]
lemma prependControl_of_lt {m : Type*} (u v : ℕ → m → ℝ) {t s : ℕ} (hs : s < t) :
    prependControl u v t s = u s := by
  simp [prependControl, hs]

/-- At times `t + k`, `prependControl u v t (t + k) = v k`. -/
@[simp, grind =]
lemma prependControl_add {m : Type*} (u v : ℕ → m → ℝ) (t k : ℕ) :
    prependControl u v t (t + k) = v k := by
  simp [prependControl]

/-- State trajectories under `u` and `prependControl u v t` agree at time `t`. -/
theorem stateTrajectory_prependControl_eq {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u v : ℕ → m → ℝ) (t : ℕ) :
    stateTrajectory A B x₀ (prependControl u v t) t = stateTrajectory A B x₀ u t :=
  Matrix.controlTrajectory_congr fun _ hs ↦ prependControl_of_lt u v hs

/-- For `k : ℕ`, `stateTrajectory A B x₀ (prependControl u v t) (t + k)` equals
`stateTrajectory A B (stateTrajectory A B x₀ u t) v k`. -/
theorem stateTrajectory_prependControl_add {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u v : ℕ → m → ℝ) (t k : ℕ) :
    stateTrajectory A B x₀ (prependControl u v t) (t + k) =
      stateTrajectory A B (stateTrajectory A B x₀ u t) v k := by
  rw [stateTrajectory_add_time, stateTrajectory_prependControl_eq]
  congr 1
  funext s
  exact prependControl_add u v t s

end PolicyShift

section BellmanOptimality

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq p]

/-- Cost-to-go value function `V(x(t), u_t)` from time `t` onward:
`∑' k : ℕ, γ^k ((C x(t + k) - r(t + k))ᵀ Q (C x(t + k) - r(t + k)) + u(t + k)ᵀ R u(t + k))`. -/
noncomputable def lqtValueFunction (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (F : Matrix p p ℝ) (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (γ : ℝ)
    (x₀ : n → ℝ) (r₀ : p → ℝ) (u : ℕ → m → ℝ) (t : ℕ) : ℝ :=
  ∑' k : ℕ, γ ^ k *
    lqtStateStageCost C Q R
      (stateTrajectory A B x₀ u (t + k)) (refTrajectory F r₀ (t + k)) (u (t + k))

/-- Definitional unfolding of `lqtValueFunction`. -/
theorem lqtValueFunction_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (F : Matrix p p ℝ) (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (γ : ℝ)
    (x₀ : n → ℝ) (r₀ : p → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    lqtValueFunction A B C F Q R γ x₀ r₀ u t =
      ∑' k : ℕ, γ ^ k *
        lqtStateStageCost C Q R
          (stateTrajectory A B x₀ u (t + k)) (refTrajectory F r₀ (t + k)) (u (t + k)) := rfl

/-- At `t = 0`, `lqtValueFunction` equals `lqtPerformanceIndex`. -/
@[simp, grind =]
theorem lqtValueFunction_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (F : Matrix p p ℝ) (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (γ : ℝ)
    (x₀ : n → ℝ) (r₀ : p → ℝ) (u : ℕ → m → ℝ) :
    lqtValueFunction A B C F Q R γ x₀ r₀ u 0 =
      lqtPerformanceIndex A B C F Q R γ x₀ r₀ u := by
  simp [lqtValueFunction, lqtPerformanceIndex]

/-- **Markov time-shift identity**: `lqtValueFunction` at time `t` equals `lqtPerformanceIndex`
started at `(stateTrajectory A B x₀ u t, refTrajectory F r₀ t)` under `tailPolicy u t`. -/
theorem lqtValueFunction_eq_performanceIndex_shifted (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (F : Matrix p p ℝ) (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (γ : ℝ)
    (x₀ : n → ℝ) (r₀ : p → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    lqtValueFunction A B C F Q R γ x₀ r₀ u t =
      lqtPerformanceIndex A B C F Q R γ
        (stateTrajectory A B x₀ u t) (refTrajectory F r₀ t) (tailPolicy u t) := by
  simp only [lqtValueFunction, lqtPerformanceIndex, stateTrajectory_add_time, refTrajectory_add]
  rfl

/-- Admissibility predicate asserting that the infinite-horizon discounted LQT cost series is
summable from `(x₀, r₀)` under policy `u`. -/
def IsSummableLqtPolicy (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (F : Matrix p p ℝ) (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (γ : ℝ)
    (x₀ : n → ℝ) (r₀ : p → ℝ) (u : ℕ → m → ℝ) : Prop :=
  Summable fun t : ℕ ↦ γ ^ t *
    lqtStateStageCost C Q R (stateTrajectory A B x₀ u t) (refTrajectory F r₀ t) (u t)

/-- Definitional unfolding of `IsSummableLqtPolicy`. -/
theorem isSummableLqtPolicy_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (F : Matrix p p ℝ) (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (γ : ℝ)
    (x₀ : n → ℝ) (r₀ : p → ℝ) (u : ℕ → m → ℝ) :
    IsSummableLqtPolicy A B C F Q R γ x₀ r₀ u ↔
      Summable fun t : ℕ ↦ γ ^ t *
        lqtStateStageCost C Q R (stateTrajectory A B x₀ u t) (refTrajectory F r₀ t) (u t) :=
  Iff.rfl

/-- Summability of the cost-to-go series at any time `t` when `IsSummableLqtPolicy` holds and
`0 < γ`. -/
theorem summable_valueFunction_terms {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {F : Matrix p p ℝ} {Q : Matrix p p ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    {x₀ : n → ℝ} {r₀ : p → ℝ} {u : ℕ → m → ℝ}
    (hγ : 0 < γ) (hsum : IsSummableLqtPolicy A B C F Q R γ x₀ r₀ u) (t : ℕ) :
    Summable fun k : ℕ ↦ γ ^ k *
      lqtStateStageCost C Q R
        (stateTrajectory A B x₀ u (t + k)) (refTrajectory F r₀ (t + k)) (u (t + k)) := by
  have hshift :
      Summable fun k : ℕ ↦ γ ^ (k + t) *
        lqtStateStageCost C Q R
          (stateTrajectory A B x₀ u (k + t)) (refTrajectory F r₀ (k + t)) (u (k + t)) :=
    (summable_nat_add_iff t).mpr hsum
  have hγt : γ ^ t ≠ 0 := pow_ne_zero t hγ.ne'
  refine (hshift.mul_left (γ ^ t)⁻¹).congr fun k ↦ ?_
  rw [Nat.add_comm k t, pow_add, mul_assoc, inv_mul_cancel_left₀ hγt]

/-- **Bellman functional equation** (`\eqref{bellman_general}`): for every summable policy `u` and
discount factor `γ > 0`, the cost-to-go value function satisfies
`V(t) = c(x(t), r(t), u(t)) + γ V(t + 1)` at every step `t : ℕ`. -/
theorem lqtValueFunction_eq_stageCost_add_mul_succ {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {F : Matrix p p ℝ} {Q : Matrix p p ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    {x₀ : n → ℝ} {r₀ : p → ℝ} {u : ℕ → m → ℝ}
    (hγ : 0 < γ) (hsum : IsSummableLqtPolicy A B C F Q R γ x₀ r₀ u) (t : ℕ) :
    lqtValueFunction A B C F Q R γ x₀ r₀ u t =
      lqtStateStageCost C Q R (stateTrajectory A B x₀ u t) (refTrajectory F r₀ t) (u t) +
        γ * lqtValueFunction A B C F Q R γ x₀ r₀ u (t + 1) := by
  have hs := summable_valueFunction_terms hγ hsum t
  rw [lqtValueFunction, hs.tsum_eq_zero_add]
  simp only [pow_zero, Nat.add_zero, one_mul]
  congr 1
  rw [lqtValueFunction, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [pow_succ', mul_assoc, Nat.add_comm k 1, ← Nat.add_assoc]

/-- Decomposition of `lqtPerformanceIndex` at horizon `t` into the `t`-step prefix cost plus
`γ^t * lqtValueFunction ... t`. -/
theorem lqtPerformanceIndex_eq_sum_add_mul_valueFunction {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {F : Matrix p p ℝ} {Q : Matrix p p ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    {x₀ : n → ℝ} {r₀ : p → ℝ} {u : ℕ → m → ℝ}
    (hsum : IsSummableLqtPolicy A B C F Q R γ x₀ r₀ u) (t : ℕ) :
    lqtPerformanceIndex A B C F Q R γ x₀ r₀ u =
      (∑ s ∈ Finset.range t, γ ^ s *
          lqtStateStageCost C Q R (stateTrajectory A B x₀ u s) (refTrajectory F r₀ s) (u s)) +
        γ ^ t * lqtValueFunction A B C F Q R γ x₀ r₀ u t := by
  rw [lqtPerformanceIndex, ← hsum.sum_add_tsum_nat_add t]
  congr 1
  rw [lqtValueFunction, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [Nat.add_comm k t, pow_add, mul_assoc]

/-- Optimal policy predicate for the infinite-horizon discounted LQT problem from `(x₀, r₀)`:
`u*` is summable and attains the minimum performance index among all summable policies. -/
def IsOptimalLqtPolicy (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (F : Matrix p p ℝ) (Q : Matrix p p ℝ) (R : Matrix m m ℝ) (γ : ℝ)
    (x₀ : n → ℝ) (r₀ : p → ℝ) (uStar : ℕ → m → ℝ) : Prop :=
  IsSummableLqtPolicy A B C F Q R γ x₀ r₀ uStar ∧
    ∀ u : ℕ → m → ℝ, IsSummableLqtPolicy A B C F Q R γ x₀ r₀ u →
      lqtPerformanceIndex A B C F Q R γ x₀ r₀ uStar ≤
        lqtPerformanceIndex A B C F Q R γ x₀ r₀ u

/-- **Bellman Principle of Optimality** (`Definition 1`, `main.tex:102–104`): if `u*` is an optimal
policy from `(x₀, r₀)` with `γ > 0`, then for every time step `t : ℕ`, the tail policy
`tailPolicy u* t` is optimal from `(stateTrajectory A B x₀ u* t, refTrajectory F r₀ t)`. -/
theorem isOptimalLqtPolicy_tailPolicy {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {F : Matrix p p ℝ} {Q : Matrix p p ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    {x₀ : n → ℝ} {r₀ : p → ℝ} {uStar : ℕ → m → ℝ}
    (hγ : 0 < γ) (hopt : IsOptimalLqtPolicy A B C F Q R γ x₀ r₀ uStar) (t : ℕ) :
    IsOptimalLqtPolicy A B C F Q R γ
      (stateTrajectory A B x₀ uStar t) (refTrajectory F r₀ t) (tailPolicy uStar t) := by
  obtain ⟨hsumStar, hminStar⟩ := hopt
  have hsumTail :
      IsSummableLqtPolicy A B C F Q R γ
        (stateTrajectory A B x₀ uStar t) (refTrajectory F r₀ t) (tailPolicy uStar t) := by
    have hs := summable_valueFunction_terms hγ hsumStar t
    refine hs.congr fun k ↦ ?_
    rw [stateTrajectory_add_time, refTrajectory_add]
    rfl
  refine ⟨hsumTail, fun v hv ↦ ?_⟩
  let uCat : ℕ → m → ℝ := prependControl uStar v t
  have hsumCat : IsSummableLqtPolicy A B C F Q R γ x₀ r₀ uCat := by
    rw [IsSummableLqtPolicy, ← summable_nat_add_iff t]
    have hv_scaled :
        Summable fun k : ℕ ↦ γ ^ t * (γ ^ k *
          lqtStateStageCost C Q R
            (stateTrajectory A B (stateTrajectory A B x₀ uStar t) v k)
            (refTrajectory F (refTrajectory F r₀ t) k) (v k)) :=
      hv.mul_left (γ ^ t)
    refine hv_scaled.congr fun k ↦ ?_
    dsimp [uCat]
    rw [Nat.add_comm k t, stateTrajectory_prependControl_add, prependControl_add,
      refTrajectory_add, pow_add, mul_assoc]
  have hle : lqtPerformanceIndex A B C F Q R γ x₀ r₀ uStar ≤
      lqtPerformanceIndex A B C F Q R γ x₀ r₀ uCat :=
    hminStar uCat hsumCat
  rw [lqtPerformanceIndex_eq_sum_add_mul_valueFunction hsumStar t,
    lqtPerformanceIndex_eq_sum_add_mul_valueFunction hsumCat t] at hle
  have hprefix :
      (∑ s ∈ Finset.range t, γ ^ s *
          lqtStateStageCost C Q R
            (stateTrajectory A B x₀ uStar s) (refTrajectory F r₀ s) (uStar s)) =
        ∑ s ∈ Finset.range t, γ ^ s *
          lqtStateStageCost C Q R
            (stateTrajectory A B x₀ uCat s) (refTrajectory F r₀ s) (uCat s) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s < t := Finset.mem_range.mp hs
    have hx_eq : stateTrajectory A B x₀ uCat s = stateTrajectory A B x₀ uStar s :=
      Matrix.controlTrajectory_congr fun k hk ↦
        prependControl_of_lt uStar v (lt_trans hk hst)
    simp only [uCat, hx_eq, prependControl_of_lt uStar v hst]
  rw [← hprefix] at hle
  have hval_le :
      lqtValueFunction A B C F Q R γ x₀ r₀ uStar t ≤
        lqtValueFunction A B C F Q R γ x₀ r₀ uCat t :=
    le_of_mul_le_mul_left (add_le_add_iff_left _ |>.mp hle) (pow_pos hγ t)
  have hcat_val :
      lqtValueFunction A B C F Q R γ x₀ r₀ uCat t =
        lqtPerformanceIndex A B C F Q R γ
          (stateTrajectory A B x₀ uStar t) (refTrajectory F r₀ t) v := by
    simp only [lqtValueFunction, lqtPerformanceIndex, uCat, stateTrajectory_prependControl_add,
      prependControl_add, refTrajectory_add]
  rw [← lqtValueFunction_eq_performanceIndex_shifted, ← hcat_val]
  exact hval_le

end BellmanOptimality

end Papers.arxiv_2310_03599
