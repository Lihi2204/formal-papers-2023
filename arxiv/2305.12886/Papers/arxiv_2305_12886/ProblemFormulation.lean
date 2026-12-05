module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionis Totsila, Konstantinos
   Chatzilygeroudis, Denis Hadjivelichkov, Valerio Modugno, Ioannis Hatzilygeroudis, Dimitrios
   Kanoulas, "End-to-End Stable Imitation Learning via Autonomous Neural Dynamic Policies",
   arXiv:2305.12886 (v1), https://arxiv.org/abs/2305.12886. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# Discrete-Time Imitation Learning Setup and Autonomous Neural Dynamic Policies

This module formalizes the discrete-time imitation learning problem formulation (Section 3) and
the controllable/non-controllable state decomposition and Autonomous Neural Dynamic Policy (ANDP)
vector field (Section 4) from Totsila et al.,
*"End-to-End Stable Imitation Learning via Autonomous Neural Dynamic Policies"*
(`arXiv:2305.12886v1`).

## Main declarations

* `Papers.«arxiv-2305.12886».StateActionTraj`, `Papers.«arxiv-2305.12886».StateTraj`,
  `Papers.«arxiv-2305.12886».forgetActions`: finite-horizon state-action trajectories
  `(x⁰, u⁰, ..., x^{M-1})` (`M` states, `M - 1` actions) and state-only trajectories of length `M`
  in `EuclideanSpace ℝ (Fin E)`.
* `Papers.«arxiv-2305.12886».noisyTransitionStep`, `Papers.«arxiv-2305.12886».detRollout`,
  `Papers.«arxiv-2305.12886».stochasticRollout`, `Papers.«arxiv-2305.12886».closedLoopTraj`,
  `Papers.«arxiv-2305.12886».closedLoopTraj_step`,
  `Papers.«arxiv-2305.12886».randomClosedLoopTraj`,
  `Papers.«arxiv-2305.12886».IsGaussianNoiseSeq`,
  `Papers.«arxiv-2305.12886».exists_isGaussianNoiseSeq`: discrete-time transition dynamics
  `x^{t+1} = f(x^t, u^t) + w^t` with i.i.d. Gaussian noise.
* `Papers.«arxiv-2305.12886».StateSplit`, `Papers.«arxiv-2305.12886».stateSplitEquiv`,
  `Papers.«arxiv-2305.12886».norm_sq_stateSplitEquiv`,
  `Papers.«arxiv-2305.12886».SecondOrderState`,
  `Papers.«arxiv-2305.12886».secondOrderStateEquiv`: state decomposition into controllable
  (`EuclideanSpace ℝ (Fin d_c)`) and non-controllable (`EuclideanSpace ℝ (Fin d_nc)`) parts,
  including second-order position-velocity state representation.
* `Papers.«arxiv-2305.12886».inner_toEuclideanCLM`,
  `Papers.«arxiv-2305.12886».toEuclideanCLM_inner_left`,
  `Papers.«arxiv-2305.12886».two_mul_inner_toEuclideanCLM`,
  `Papers.«arxiv-2305.12886».AndpPolicy`, `Papers.«arxiv-2305.12886».AndpPolicy.field`,
  `Papers.«arxiv-2305.12886».AndpPolicy.continuous_field`,
  `Papers.«arxiv-2305.12886».AndpPolicy.contDiff_field`,
  `Papers.«arxiv-2305.12886».exists_andpPolicy_posDef`: Autonomous Neural Dynamic Policy structure
  on `Matrix.toEuclideanCLM`, velocity field properties, and non-vacuity witness.

## Source correspondence

* Section 3 (`\label{sec:problem_formulation}`, Eq. `\label{eq:dyn}`):
  `StateActionTraj`, `StateTraj`, `forgetActions`, `noisyTransitionStep`, `detRollout`,
  `stochasticRollout`, `closedLoopTraj`, `closedLoopTraj_step`, `randomClosedLoopTraj`,
  `IsGaussianNoiseSeq`, `exists_isGaussianNoiseSeq`.
* Section 4 (`\label{sec:andps}`, Eqs. `\label{eq:state_vec}`, `\label{eq:policy_dyn}`):
  `StateSplit`, `stateSplitEquiv`, `norm_sq_stateSplitEquiv`, `SecondOrderState`,
  `secondOrderStateEquiv`, `inner_toEuclideanCLM`, `toEuclideanCLM_inner_left`,
  `two_mul_inner_toEuclideanCLM`, `AndpPolicy`, `AndpPolicy.field`,
  `AndpPolicy.field_at_attractor`, `AndpPolicy.continuous_field`, `AndpPolicy.contDiff_field`,
  `exists_andpPolicy_posDef`.

## Formalization notes

None in the problem formulation or policy field definition; see `Papers/arxiv-2305.12886/README.md`
(`## Formalization Notes`) for stability preconditions in Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2305_12886

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix NNReal

/-! ### 1. Discrete-Time Problem Formulation and Stochastic Rollouts -/

section ProblemFormulation

/-- A finite-horizon state-action trajectory `(x⁰, u⁰, x¹, u¹, ..., x^{M-1})` with `M` states in
`ℝ^E` and `M - 1` control inputs in `ℝ^U`. -/
@[ext]
structure StateActionTraj (E U M : ℕ) where
  /-- State sequence along the rollout. -/
  states : Fin M → EuclideanSpace ℝ (Fin E)
  /-- Control input sequence along the rollout. -/
  actions : Fin (M - 1) → EuclideanSpace ℝ (Fin U)

/-- A finite-horizon state-only trajectory `(x⁰, x¹, ..., x^{M-1})` of length `M` in `ℝ^E`,
matching the state-only imitation learning demonstrations. -/
abbrev StateTraj (E M : ℕ) := Fin M → EuclideanSpace ℝ (Fin E)

/-- Forgetting control inputs extracts the state-only trajectory from a state-action rollout. -/
def forgetActions {E U M : ℕ} (τ : StateActionTraj E U M) : StateTraj E M :=
  τ.states

lemma forgetActions_def {E U M : ℕ} (τ : StateActionTraj E U M) :
    forgetActions τ = τ.states := rfl

@[simp, grind =]
lemma forgetActions_apply {E U M : ℕ} (τ : StateActionTraj E U M) (t : Fin M) :
    forgetActions τ t = τ.states t := rfl

/-- Single discrete-time transition step `x^{t+1} = f(x^t, u^t) + w^t`. -/
def noisyTransitionStep {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (x : EuclideanSpace ℝ (Fin E)) (u : EuclideanSpace ℝ (Fin U))
    (w : EuclideanSpace ℝ (Fin E)) : EuclideanSpace ℝ (Fin E) :=
  f x u + w

lemma noisyTransitionStep_def {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (x : EuclideanSpace ℝ (Fin E)) (u : EuclideanSpace ℝ (Fin U))
    (w : EuclideanSpace ℝ (Fin E)) :
    noisyTransitionStep f x u w = f x u + w := rfl

@[simp, grind =]
lemma noisyTransitionStep_zero {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (x : EuclideanSpace ℝ (Fin E)) (u : EuclideanSpace ℝ (Fin U)) :
    noisyTransitionStep f x u 0 = f x u := by
  simp [noisyTransitionStep_def]

/-- Deterministic closed-loop rollout `x^{t+1} = f(x^t, π(x^t))` from initial state `x₀`. -/
def detRollout {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (π : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U))
    (x₀ : EuclideanSpace ℝ (Fin E)) : ℕ → EuclideanSpace ℝ (Fin E)
  | 0 => x₀
  | t + 1 => f (detRollout f π x₀ t) (π (detRollout f π x₀ t))

@[simp, grind =]
lemma detRollout_zero {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (π : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U))
    (x₀ : EuclideanSpace ℝ (Fin E)) :
    detRollout f π x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma detRollout_succ {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (π : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U))
    (x₀ : EuclideanSpace ℝ (Fin E)) (t : ℕ) :
    detRollout f π x₀ (t + 1) = f (detRollout f π x₀ t) (π (detRollout f π x₀ t)) := rfl

/-- Stochastic closed-loop rollout `x^{t+1} = f(x^t, π(x^t)) + w^t` driven by a noise sequence
`w : ℕ → EuclideanSpace ℝ (Fin E)`. -/
def stochasticRollout {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (π : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U))
    (x₀ : EuclideanSpace ℝ (Fin E)) (w : ℕ → EuclideanSpace ℝ (Fin E)) :
    ℕ → EuclideanSpace ℝ (Fin E)
  | 0 => x₀
  | t + 1 => noisyTransitionStep f (stochasticRollout f π x₀ w t)
      (π (stochasticRollout f π x₀ w t)) (w t)

@[simp, grind =]
lemma stochasticRollout_zero {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (π : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U))
    (x₀ : EuclideanSpace ℝ (Fin E)) (w : ℕ → EuclideanSpace ℝ (Fin E)) :
    stochasticRollout f π x₀ w 0 = x₀ := rfl

@[simp, grind =]
lemma stochasticRollout_succ {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (π : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U))
    (x₀ : EuclideanSpace ℝ (Fin E)) (w : ℕ → EuclideanSpace ℝ (Fin E)) (t : ℕ) :
    stochasticRollout f π x₀ w (t + 1) =
      noisyTransitionStep f (stochasticRollout f π x₀ w t)
        (π (stochasticRollout f π x₀ w t)) (w t) := rfl

/-- Zero noise reduces `stochasticRollout` identically to `detRollout`. -/
@[simp, grind =]
theorem stochasticRollout_zero_noise {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (π : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U))
    (x₀ : EuclideanSpace ℝ (Fin E)) :
    stochasticRollout f π x₀ 0 = detRollout f π x₀ := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Extracting the finite-horizon state-action trajectory `(x⁰, u⁰, x¹, u¹, ..., x^{M-1})`
generated by a closed-loop policy `π` under noise realization `w`. -/
def closedLoopTraj {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (π : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U))
    (x₀ : EuclideanSpace ℝ (Fin E)) (w : ℕ → EuclideanSpace ℝ (Fin E)) (M : ℕ) :
    StateActionTraj E U M where
  states t := stochasticRollout f π x₀ w t.1
  actions t := π (stochasticRollout f π x₀ w t.1)

@[simp, grind =]
lemma closedLoopTraj_states {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (π : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U))
    (x₀ : EuclideanSpace ℝ (Fin E)) (w : ℕ → EuclideanSpace ℝ (Fin E)) (M : ℕ) (t : Fin M) :
    (closedLoopTraj f π x₀ w M).states t = stochasticRollout f π x₀ w t.1 := rfl

@[simp, grind =]
lemma closedLoopTraj_actions {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (π : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U))
    (x₀ : EuclideanSpace ℝ (Fin E)) (w : ℕ → EuclideanSpace ℝ (Fin E)) (M : ℕ)
    (t : Fin (M - 1)) :
    (closedLoopTraj f π x₀ w M).actions t = π (stochasticRollout f π x₀ w t.1) := rfl

/-- Along a closed-loop trajectory of horizon `M`, each step `t` with `t + 1 < M` satisfies
`x^{t+1} = f(x^t, u^t) + w^t`. -/
theorem closedLoopTraj_step {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (π : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U))
    (x₀ : EuclideanSpace ℝ (Fin E)) (w : ℕ → EuclideanSpace ℝ (Fin E)) (M t : ℕ)
    (ht : t + 1 < M) :
    (closedLoopTraj f π x₀ w M).states ⟨t + 1, ht⟩ =
      noisyTransitionStep f
        ((closedLoopTraj f π x₀ w M).states ⟨t, Nat.lt_of_succ_lt ht⟩)
        ((closedLoopTraj f π x₀ w M).actions ⟨t, Nat.lt_sub_of_add_lt ht⟩)
        (w t) :=
  rfl

/-- Random finite-horizon state-action trajectory generated by closed-loop policy `π` from an
initial state random variable `X₀` (with distribution `p(x⁰) = Measure.map X₀ μ`) and stochastic
noise sequence `W`. -/
def randomClosedLoopTraj {Ω : Type*} {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (π : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U))
    (X₀ : Ω → EuclideanSpace ℝ (Fin E)) (W : ℕ → Ω → EuclideanSpace ℝ (Fin E)) (M : ℕ) :
    Ω → StateActionTraj E U M :=
  fun ω ↦ closedLoopTraj f π (X₀ ω) (fun t ↦ W t ω) M

lemma randomClosedLoopTraj_def {Ω : Type*} {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (π : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U))
    (X₀ : Ω → EuclideanSpace ℝ (Fin E)) (W : ℕ → Ω → EuclideanSpace ℝ (Fin E)) (M : ℕ) :
    randomClosedLoopTraj f π X₀ W M =
      fun ω ↦ closedLoopTraj f π (X₀ ω) (fun t ↦ W t ω) M := rfl

@[simp, grind =]
lemma randomClosedLoopTraj_apply {Ω : Type*} {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (π : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U))
    (X₀ : Ω → EuclideanSpace ℝ (Fin E)) (W : ℕ → Ω → EuclideanSpace ℝ (Fin E)) (M : ℕ)
    (ω : Ω) :
    randomClosedLoopTraj f π X₀ W M ω =
      closedLoopTraj f π (X₀ ω) (fun t ↦ W t ω) M := rfl

/-- Predicate expressing that a random noise sequence `W : ℕ → Ω → EuclideanSpace ℝ (Fin E)` on
a probability space `(Ω, μ)` is i.i.d. across time steps and independent across coordinates
within each step, with centered Gaussian coordinate marginals of variance `σSq`. -/
def IsGaussianNoiseSeq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {E : ℕ}
    (W : ℕ → Ω → EuclideanSpace ℝ (Fin E)) (σSq : ℝ≥0) : Prop :=
  IsProbabilityMeasure μ ∧
    iIndepFun W μ ∧
    (∀ t : ℕ, iIndepFun (fun i ω ↦ W t ω i) μ) ∧
    ∀ (t : ℕ) (i : Fin E), Measure.map (fun ω ↦ W t ω i) μ = gaussianReal 0 σSq

lemma isGaussianNoiseSeq_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {E : ℕ}
    (W : ℕ → Ω → EuclideanSpace ℝ (Fin E)) (σSq : ℝ≥0) :
    IsGaussianNoiseSeq μ W σSq =
      (IsProbabilityMeasure μ ∧
        iIndepFun W μ ∧
        (∀ t : ℕ, iIndepFun (fun i ω ↦ W t ω i) μ) ∧
        ∀ (t : ℕ) (i : Fin E), Measure.map (fun ω ↦ W t ω i) μ = gaussianReal 0 σSq) := rfl

/-- Any measurable Gaussian white-noise sequence `W` has jointly independent coordinates across
all time steps `t : ℕ` and spatial indices `i : Fin E`. -/
theorem IsGaussianNoiseSeq.iIndepFun_uncurry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ} {W : ℕ → Ω → EuclideanSpace ℝ (Fin E)} {σSq : ℝ≥0}
    (hW : IsGaussianNoiseSeq μ W σSq)
    (hm : ∀ (t : ℕ) (i : Fin E), Measurable (fun ω ↦ W t ω i)) :
    iIndepFun (fun (p : ℕ × Fin E) ω ↦ W p.1 ω p.2) μ := by
  refine ProbabilityTheory.iIndepFun_uncurry' hm ?_ hW.2.2.1
  exact hW.2.1.comp (fun _ ↦ WithLp.ofLp) (fun _ ↦ WithLp.measurable_ofLp 2 _)

/-- Constructive existence of an i.i.d. `E`-dimensional centered Gaussian noise sequence
`W : ℕ → Ω → EuclideanSpace ℝ (Fin E)` with coordinate variance `σSq`. -/
theorem exists_isGaussianNoiseSeq (E : ℕ) (σSq : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (W : ℕ → Ω → EuclideanSpace ℝ (Fin E)), IsGaussianNoiseSeq μ W σSq := by
  let μ : Measure ((ℕ × Fin E) → ℝ) :=
    Measure.infinitePi (fun _ : ℕ × Fin E ↦ gaussianReal 0 σSq)
  let W : ℕ → ((ℕ × Fin E) → ℝ) → EuclideanSpace ℝ (Fin E) :=
    fun t ω ↦ WithLp.toLp 2 (fun i : Fin E ↦ ω (t, i))
  refine ⟨(ℕ × Fin E) → ℝ, inferInstance, μ, W, inferInstance, ?_, ?_, ?_⟩
  · let V : ℕ → ((ℕ × Fin E) → ℝ) → (Fin E → ℝ) := fun t ω i ↦ ω (t, i)
    have hV_meas : ∀ t : ℕ, Measurable (V t) := fun t ↦ by fun_prop
    have hV_map :
        ∀ t : ℕ, μ.map (V t) = Measure.infinitePi (fun _ : Fin E ↦ gaussianReal 0 σSq) := by
      intro t
      have hVt : V t = Function.eval t ∘ (MeasurableEquiv.curry ℕ (Fin E) ℝ) := rfl
      rw [hVt, ← Measure.map_map (measurable_pi_apply t)
          (MeasurableEquiv.curry ℕ (Fin E) ℝ).measurable,
        Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin E) ↦ gaussianReal 0 σSq),
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦
          Measure.infinitePi (fun _ : Fin E ↦ gaussianReal 0 σSq)) t).map_eq]
    have hV : iIndepFun V μ := by
      rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map hV_meas]
      simp_rw [hV_map]
      exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin E) ↦ gaussianReal 0 σSq)
    exact hV.comp (fun _ ↦ WithLp.toLp 2) (fun _ ↦ WithLp.measurable_toLp 2 _)
  · intro t
    have hAll : iIndepFun (fun (p : ℕ × Fin E) (ω : (ℕ × Fin E) → ℝ) ↦ ω p) μ :=
      ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
    exact hAll.precomp (Prod.mk_right_injective t)
  · intro t i
    exact (measurePreserving_eval_infinitePi
      (fun _ : ℕ × Fin E ↦ gaussianReal 0 σSq) (t, i)).map_eq

/-- Along any stochastic rollout, the one-step transition residual `x^{t+1} - f(x^t, π(x^t))`
recovers the noise vector `W t`. -/
theorem stochasticRollout_residual_eq {Ω : Type*} {E U : ℕ}
    (f : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U) → EuclideanSpace ℝ (Fin E))
    (π : EuclideanSpace ℝ (Fin E) → EuclideanSpace ℝ (Fin U))
    (x₀ : EuclideanSpace ℝ (Fin E)) (W : ℕ → Ω → EuclideanSpace ℝ (Fin E))
    (t : ℕ) (ω : Ω) :
    stochasticRollout f π x₀ (fun s ↦ W s ω) (t + 1) -
        f (stochasticRollout f π x₀ (fun s ↦ W s ω) t)
          (π (stochasticRollout f π x₀ (fun s ↦ W s ω) t)) =
      W t ω := by
  simp [noisyTransitionStep_def]

end ProblemFormulation

/-! ### 2. State Space Decomposition and ANDP Vector Field -/

section StateDecomposition

/-- Split system state space `ℝ^{d_c} × ℝ^{d_nc}` separating the directly controllable part
`x_c ∈ ℝ^{d_c}` from the observed/indirectly controlled non-controllable part `x_nc ∈ ℝ^{d_nc}`. -/
abbrev StateSplit (d_c d_nc : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d_c) × EuclideanSpace ℝ (Fin d_nc)

/-- Canonical linear equivalence identifying the split state `(x_c, x_nc) ∈ ℝ^{d_c} × ℝ^{d_nc}`
with the stacked state vector `x ∈ ℝ^{d_c + d_nc}`. -/
noncomputable def stateSplitEquiv (d_c d_nc : ℕ) :
    StateSplit d_c d_nc ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d_c + d_nc)) where
  toFun x := WithLp.toLp 2 (Fin.append x.1.ofLp x.2.ofLp)
  invFun y :=
    (WithLp.toLp 2 (fun i : Fin d_c ↦ y (Fin.castAdd d_nc i)),
     WithLp.toLp 2 (fun j : Fin d_nc ↦ y (Fin.natAdd d_c j)))
  left_inv x := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv y := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  map_add' x y := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  map_smul' c x := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]

@[simp]
lemma stateSplitEquiv_apply_castAdd (d_c d_nc : ℕ) (x : StateSplit d_c d_nc) (i : Fin d_c) :
    stateSplitEquiv d_c d_nc x (Fin.castAdd d_nc i) = x.1 i := by
  simp [stateSplitEquiv, Fin.append_left]

@[simp]
lemma stateSplitEquiv_apply_natAdd (d_c d_nc : ℕ) (x : StateSplit d_c d_nc) (j : Fin d_nc) :
    stateSplitEquiv d_c d_nc x (Fin.natAdd d_c j) = x.2 j := by
  simp [stateSplitEquiv, Fin.append_right]

@[simp]
lemma stateSplitEquiv_symm_apply_fst (d_c d_nc : ℕ)
    (y : EuclideanSpace ℝ (Fin (d_c + d_nc))) (i : Fin d_c) :
    ((stateSplitEquiv d_c d_nc).symm y).1 i = y (Fin.castAdd d_nc i) := rfl

@[simp]
lemma stateSplitEquiv_symm_apply_snd (d_c d_nc : ℕ)
    (y : EuclideanSpace ℝ (Fin (d_c + d_nc))) (j : Fin d_nc) :
    ((stateSplitEquiv d_c d_nc).symm y).2 j = y (Fin.natAdd d_c j) := rfl

/-- The squared Euclidean norm of the stacked state `stateSplitEquiv d_c d_nc x` equals the sum of
the squared Euclidean norms of the controllable and non-controllable components. -/
theorem norm_sq_stateSplitEquiv (d_c d_nc : ℕ) (x : StateSplit d_c d_nc) :
    ‖stateSplitEquiv d_c d_nc x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [stateSplitEquiv_apply_castAdd]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [stateSplitEquiv_apply_natAdd]

/-- `stateSplitEquiv d_c d_nc` is continuous in both directions. -/
theorem continuous_stateSplitEquiv (d_c d_nc : ℕ) :
    Continuous (stateSplitEquiv d_c d_nc) :=
  (stateSplitEquiv d_c d_nc).toLinearMap.continuous_of_finiteDimensional

/-- `(stateSplitEquiv d_c d_nc).symm` is continuous. -/
theorem continuous_stateSplitEquiv_symm (d_c d_nc : ℕ) :
    Continuous (stateSplitEquiv d_c d_nc).symm :=
  (stateSplitEquiv d_c d_nc).symm.toLinearMap.continuous_of_finiteDimensional

/-- Second-order controllable state representation `(ξ, ξ̇) ∈ ℝ^d × ℝ^d` pairing end-effector
coordinates `ξ` with velocities `ξ̇` (Section 4, line 193). -/
abbrev SecondOrderState (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-- Canonical linear equivalence identifying a second-order state `(ξ, ξ̇) ∈ ℝ^d × ℝ^d` with
a stacked vector in `ℝ^{d + d}`. -/
noncomputable def secondOrderStateEquiv (d : ℕ) :
    SecondOrderState d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + d)) :=
  stateSplitEquiv d d

lemma secondOrderStateEquiv_def (d : ℕ) :
    secondOrderStateEquiv d = stateSplitEquiv d d := rfl

end StateDecomposition

section AndpField

/-- Inner product identity for `Matrix.toEuclideanCLM` on `EuclideanSpace ℝ (Fin d)`. -/
lemma inner_toEuclideanCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toEuclideanCLM,
    dotProduct_comm]

/-- Adjoint identity for `Matrix.toEuclideanCLM` on `EuclideanSpace ℝ (Fin d)`. -/
lemma toEuclideanCLM_inner_left {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M u, v⟫_ℝ =
      ⟪u, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Mᵀ v⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Symmetric-part quadratic form identity for `Matrix.toEuclideanCLM`. -/
lemma two_mul_inner_toEuclideanCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    2 * ⟪v, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M v⟫_ℝ =
      ⟪v, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (M + Mᵀ) v⟫_ℝ := by
  rw [map_add, add_apply, inner_add_right, ← toEuclideanCLM_inner_left,
    real_inner_comm (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M v) v, two_mul]

/-- An **Autonomous Neural Dynamic Policy (ANDP)** with `N` elementary linear dynamical systems,
controllable state dimension `d_c`, and non-controllable state dimension `d_nc`. -/
@[ext]
structure AndpPolicy (N d_c d_nc : ℕ) where
  /-- Elementary dynamical system matrices `A_i ∈ ℝ^{d_c × d_c}`. -/
  matrices : Fin N → Matrix (Fin d_c) (Fin d_c) ℝ
  /-- State-dependent scalar weighting functions `w_i(x_c, x_nc)`. -/
  weights : Fin N → StateSplit d_c d_nc → ℝ
  /-- Fixed target attractor `x_c^* ∈ ℝ^{d_c}` in the controllable state space. -/
  attractor : EuclideanSpace ℝ (Fin d_c)

/-- The ANDP continuous-time controllable velocity field
`π(x_c, x_nc) = ∑_{i=1}^N w_i(x_c, x_nc) A_i (x_c^* - x_c)`. -/
noncomputable def AndpPolicy.field {N d_c d_nc : ℕ} (P : AndpPolicy N d_c d_nc)
    (x : StateSplit d_c d_nc) : EuclideanSpace ℝ (Fin d_c) :=
  ∑ i : Fin N, P.weights i x •
    Matrix.toEuclideanCLM (n := Fin d_c) (𝕜 := ℝ) (P.matrices i) (P.attractor - x.1)

lemma AndpPolicy.field_def {N d_c d_nc : ℕ} (P : AndpPolicy N d_c d_nc)
    (x : StateSplit d_c d_nc) :
    P.field x = ∑ i : Fin N, P.weights i x •
      Matrix.toEuclideanCLM (n := Fin d_c) (𝕜 := ℝ) (P.matrices i) (P.attractor - x.1) := rfl

/-- The ANDP velocity field vanishes identically at the target attractor `x_c = x_c^*`
regardless of the non-controllable state `x_nc`. -/
@[simp, grind =]
theorem AndpPolicy.field_at_attractor {N d_c d_nc : ℕ} (P : AndpPolicy N d_c d_nc)
    (xnc : EuclideanSpace ℝ (Fin d_nc)) :
    P.field (P.attractor, xnc) = 0 := by
  simp [AndpPolicy.field_def]

/-- Continuity of the ANDP vector field `P.field` when all weighting functions `P.weights i`
are continuous. -/
theorem AndpPolicy.continuous_field {N d_c d_nc : ℕ} (P : AndpPolicy N d_c d_nc)
    (hw : ∀ i : Fin N, Continuous (P.weights i)) :
    Continuous P.field := by
  classical
  have hterm : ∀ i : Fin N, Continuous
      (fun x : StateSplit d_c d_nc ↦
        P.weights i x •
          Matrix.toEuclideanCLM (n := Fin d_c) (𝕜 := ℝ) (P.matrices i) (P.attractor - x.1)) :=
    fun i ↦ (hw i).smul
      ((Matrix.toEuclideanCLM (n := Fin d_c) (𝕜 := ℝ) (P.matrices i)).continuous.comp
        (continuous_const.sub continuous_fst))
  have hsum : ∀ s : Finset (Fin N), Continuous
      (fun x : StateSplit d_c d_nc ↦
        ∑ i ∈ s, P.weights i x •
          Matrix.toEuclideanCLM (n := Fin d_c) (𝕜 := ℝ) (P.matrices i) (P.attractor - x.1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm a).add ih
  exact hsum Finset.univ

section Smoothness

open scoped ContDiff

/-- Smoothness (`ContDiff ℝ r`) of the ANDP vector field `P.field` when all weighting functions
`P.weights i` are `C^r` smooth. -/
theorem AndpPolicy.contDiff_field {N d_c d_nc : ℕ} (P : AndpPolicy N d_c d_nc)
    {r : WithTop ℕ∞} (hw : ∀ i : Fin N, ContDiff ℝ r (P.weights i)) :
    ContDiff ℝ r P.field := by
  refine ContDiff.sum fun i _ ↦ (hw i).smul ?_
  exact (Matrix.toEuclideanCLM (n := Fin d_c) (𝕜 := ℝ) (P.matrices i)).contDiff.comp
    (contDiff_const.sub contDiff_fst)

end Smoothness

/-- Non-vacuity witness for `AndpPolicy`: for any number of elementary systems `N` and state
dimensions `d_c, d_nc`, there exists an ANDP policy whose symmetric parts `A_i + A_iᵀ` are positive
definite and whose weights are strictly positive and sum to `1` (when `N > 0`). -/
theorem exists_andpPolicy_posDef (N d_c d_nc : ℕ) :
    ∃ P : AndpPolicy N d_c d_nc,
      (∀ i : Fin N, (P.matrices i + (P.matrices i)ᵀ).PosDef) ∧
      (∀ (i : Fin N) (x : StateSplit d_c d_nc), 0 < P.weights i x) ∧
      (∀ x : StateSplit d_c d_nc, ∑ i : Fin N, P.weights i x = if N = 0 then 0 else 1) := by
  refine ⟨⟨fun _ ↦ 1, fun _ _ ↦ (N : ℝ)⁻¹, 0⟩, fun _ ↦ ?_, fun i _ ↦ ?_, fun _ ↦ ?_⟩
  · simpa using (Matrix.PosDef.one (n := Fin d_c) (R := ℝ)).add Matrix.PosDef.one
  · exact inv_pos.mpr (Nat.cast_pos.mpr (Fin.pos i))
  · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    split_ifs with hN
    · subst hN; simp
    · exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN)

end AndpField

end Papers.arxiv_2305_12886
