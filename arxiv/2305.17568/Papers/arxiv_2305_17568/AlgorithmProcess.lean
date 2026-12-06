module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghao Ying, Yunkai Zhang, Yuhao Ding,
   Alec Koppel, Javad Lavaei, "Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL
   with General Utilities", arXiv:2305.17568 (v1), https://arxiv.org/abs/2305.17568. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2305_17568.UniformDualConcentration

import Mathlib.Tactic.Linter.Style
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Algorithm 1 Stochastic Execution Law and Trajectory Union Bound

Formalization of Algorithm 1 from Donghao Ying, Yunkai Zhang, Yuhao Ding,
Alec Koppel, and Javad Lavaei, *Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL
with General Utilities* (`arXiv:2305.17568v1`), as an explicit stochastic trajectory-batch
Markov process (`alg1Step`, `alg1BatchSeqPMF`, `alg1Iterates`) together with an inductive
high-probability trajectory union bound (`prob_alg1BatchSeqPMF_forall_good`).

## Main declarations

* `Papers.arxiv_2305_17568.iidPMF`, `Papers.arxiv_2305_17568.iidPMF_toMeasure`: finite i.i.d.
  product `PMF` over `Fin B → α`, matching the product measure `Measure.pi`.
* `Papers.arxiv_2305_17568.alg1Step`, `Papers.arxiv_2305_17568.alg1BatchSeqPMF`,
  `Papers.arxiv_2305_17568.alg1Iterates`: exact stochastic transition law and deterministic
  iterate trajectory of Algorithm 1.
* `Papers.arxiv_2305_17568.prob_alg1BatchSeqPMF_forall_good`: inductive union bound across `T`
  sequential Algorithm 1 trajectory batches.

## Source correspondence

Corresponds to `arXiv:2305.17568v1`, Section 3.3 and Appendix D.1, and the
multi-iteration union bound at the start of the proof of Theorem 4.6 (`app/appendix4.tex`, lines
294–297).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2305_17568

section Algorithm1Process

/-- Product `PMF` of `B` i.i.d. draws from a finite probability mass function `p : PMF α`. -/
def iidPMF {α : Type*} [Fintype α] (p : PMF α) (B : ℕ) : PMF (Fin B → α) :=
  PMF.ofFintype (fun x : Fin B → α ↦ ∏ b : Fin B, p (x b)) <| by
    rw [← Fintype.prod_sum (fun (_ : Fin B) (a : α) ↦ p a)]
    exact Finset.prod_eq_one fun _ _ ↦ (tsum_fintype fun a ↦ p a).symm.trans p.tsum_coe

/-- Definitional unfolding of `iidPMF`. -/
theorem iidPMF_def {α : Type*} [Fintype α] (p : PMF α) (B : ℕ) :
    iidPMF p B = PMF.ofFintype (fun x : Fin B → α ↦ ∏ b : Fin B, p (x b)) (by
      rw [← Fintype.prod_sum (fun (_ : Fin B) (a : α) ↦ p a)]
      exact Finset.prod_eq_one fun _ _ ↦ (tsum_fintype fun a ↦ p a).symm.trans p.tsum_coe) :=
  (rfl)

/-- Pointwise evaluation formula for `iidPMF`. -/
@[simp] theorem iidPMF_apply {α : Type*} [Fintype α] (p : PMF α) (B : ℕ) (x : Fin B → α) :
    iidPMF p B x = ∏ b : Fin B, p (x b) := (rfl)

/-- Identification of `(iidPMF p B).toMeasure` with the product measure `Measure.pi`. -/
theorem iidPMF_toMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (B : ℕ) :
    (iidPMF p B).toMeasure = Measure.pi (fun _ : Fin B ↦ p.toMeasure) := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hx_meas : MeasurableSet ({x} : Set (Fin B → α)) := by
    rw [← Set.univ_pi_singleton]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  rw [PMF.toMeasure_apply_singleton _ x hx_meas, iidPMF_apply, ← Set.univ_pi_singleton,
    Measure.pi_pi]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private theorem pmf_toMeasure_real_compl {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) (E : Set X) :
    p.toMeasure.real Eᶜ = 1 - p.toMeasure.real E := by
  let _ := Fintype.ofFinite X
  classical
  have hsum : p.toMeasure.real E + p.toMeasure.real Eᶜ = 1 := by
    rw [Measure.real, Measure.real, PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum (fun x _ ↦
        ne_top_of_le_ne_top (PMF.apply_ne_top p x) (Set.indicator_le_self _ _ x)),
      ENNReal.toReal_sum (fun x _ ↦
        ne_top_of_le_ne_top (PMF.apply_ne_top p x) (Set.indicator_le_self _ _ x)),
      ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (PMF.sum_toReal_eq_one p)
    by_cases hx : x ∈ E <;> simp [hx]
  linarith

private theorem pmf_toMeasure_real_eq_sum {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) (E : Set X) [DecidablePred (· ∈ E)] :
    p.toMeasure.real E = ∑ x : X, if x ∈ E then (p x).toReal else 0 := by
  rw [Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun x _ ↦
      ne_top_of_le_ne_top (PMF.apply_ne_top p x) (Set.indicator_le_self _ _ x))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ E <;> simp [hx]

private theorem bind_cons_pmf_apply {α : Type*} [Finite α] {T : ℕ}
    (p₀ : PMF α) (q : α → PMF (Fin T → α)) (seq : Fin (T + 1) → α) :
    (p₀.bind fun b₀ ↦ (q b₀).map (Fin.cons b₀)) seq = p₀ (seq 0) * q (seq 0) (Fin.tail seq) := by
  classical
  let _ := Fintype.ofFinite α
  rw [PMF.bind_apply, tsum_fintype]
  have hinner : ∀ b₀ : α, ((q b₀).map (Fin.cons b₀)) seq =
      if b₀ = seq 0 then q (seq 0) (Fin.tail seq) else 0 := fun b₀ ↦ by
    rw [PMF.map_apply, tsum_fintype]
    by_cases hb : b₀ = seq 0
    · subst hb
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine (Finset.sum_eq_single (Fin.tail seq) (fun rest _ hrest ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      · have hne : seq ≠ Fin.cons (seq 0) rest := fun heq ↦ by
          have h1 := heq.symm.trans (Fin.cons_self_tail seq).symm
          exact hrest (Fin.cons_inj.mp h1).2
        simp [hne]
      · have heq : seq = Fin.cons (seq 0) (Fin.tail seq) := (Fin.cons_self_tail seq).symm
        rw [ite_eq_left heq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      refine Finset.sum_eq_zero fun rest _ ↦ ?_
      have hne : seq ≠ Fin.cons b₀ rest := fun heq ↦
        hb (by simpa using (congrFun heq 0).symm)
      simp [hne]
  simp_rw [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

section AlgDefs

variable {n : ℕ} {Θ S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

/-- One outer iteration of Algorithm 1 (`app/appendix2.tex`, lines 10–35): given current policy
parameters `θ` and a sampled trajectory batch `batch`, computes empirical local occupancies,
shadow rewards, Q-function table evaluations `evalQ`, the projected dual iterate `μNext`, the
empirical policy gradient, and the projected primal iterate `θNext`. -/
def alg1Step (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (ThetaSet : Set (GlobalParam Θ))
    (μBar η_μ η_θ : ℝ) (K_eval : ℕ)
    (evalQ : (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i) → ℝ)
    {B H : ℕ} (θ : GlobalParam Θ)
    (batch : Fin B → Fin H → GlobalState S × GlobalAction A) :
    GlobalParam Θ × EuclideanSpace ℝ (Fin n) :=
  let Qf : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ :=
    fun j ↦ evalQ j θ (empiricalShadowReward j (prob.f j) mdp.discount batch) K_eval
  let Qg : ∀ j : Fin n, SubState S (kHopNeighbors mdp.graph κ j) ×
      SubAction A (kHopNeighbors mdp.graph κ j) → ℝ :=
    fun j ↦ evalQ j θ (empiricalShadowReward j (prob.g j) mdp.discount batch) K_eval
  let μNext := dualUpdateStep μBar η_μ (empiricalDualGrad prob mdp.discount batch)
  let gθ := empiricalPolicyGrad mdp π κ θ μNext.ofLp Qf Qg batch
  let θNext := primalUpdateStep ThetaSet η_θ θ gθ
  (θNext, μNext)

/-- Definitional unfolding of `alg1Step`. -/
theorem alg1Step_def (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (ThetaSet : Set (GlobalParam Θ))
    (μBar η_μ η_θ : ℝ) (K_eval : ℕ)
    (evalQ : (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i) → ℝ)
    {B H : ℕ} (θ : GlobalParam Θ)
    (batch : Fin B → Fin H → GlobalState S × GlobalAction A) :
    alg1Step mdp prob π κ ThetaSet μBar η_μ η_θ K_eval evalQ θ batch =
      (primalUpdateStep ThetaSet η_θ θ
          (empiricalPolicyGrad mdp π κ θ
            (dualUpdateStep μBar η_μ (empiricalDualGrad prob mdp.discount batch)).ofLp
            (fun j ↦ evalQ j θ (empiricalShadowReward j (prob.f j) mdp.discount batch) K_eval)
            (fun j ↦ evalQ j θ (empiricalShadowReward j (prob.g j) mdp.discount batch) K_eval)
            batch),
        dualUpdateStep μBar η_μ (empiricalDualGrad prob mdp.discount batch)) := by rfl

/-- Dual component of `alg1Step` belongs to `dualBox n μBar` whenever `0 ≤ μBar`. -/
theorem alg1Step_snd_mem (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (ThetaSet : Set (GlobalParam Θ))
    {μBar : ℝ} (hμBar : 0 ≤ μBar) (η_μ η_θ : ℝ) (K_eval : ℕ)
    (evalQ : (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i) → ℝ)
    {B H : ℕ} (θ : GlobalParam Θ)
    (batch : Fin B → Fin H → GlobalState S × GlobalAction A) :
    (alg1Step mdp prob π κ ThetaSet μBar η_μ η_θ K_eval evalQ θ batch).2 ∈
      dualBox n μBar :=
  dualUpdateStep_mem hμBar η_μ (empiricalDualGrad prob mdp.discount batch)

/-- Primal component of `alg1Step` belongs to `ThetaSet` when `ThetaSet` is nonempty, closed, and
convex. -/
theorem alg1Step_fst_mem (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) {ThetaSet : Set (GlobalParam Θ)}
    (hne : ThetaSet.Nonempty) (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet)
    (μBar η_μ η_θ : ℝ) (K_eval : ℕ)
    (evalQ : (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i) → ℝ)
    {B H : ℕ} (θ : GlobalParam Θ)
    (batch : Fin B → Fin H → GlobalState S × GlobalAction A) :
    (alg1Step mdp prob π κ ThetaSet μBar η_μ η_θ K_eval evalQ θ batch).1 ∈ ThetaSet :=
  primalUpdateStep_mem hne hclosed hconv η_θ θ
    (empiricalPolicyGrad mdp π κ θ
      (dualUpdateStep μBar η_μ (empiricalDualGrad prob mdp.discount batch)).ofLp
      (fun j ↦ evalQ j θ (empiricalShadowReward j (prob.f j) mdp.discount batch) K_eval)
      (fun j ↦ evalQ j θ (empiricalShadowReward j (prob.g j) mdp.discount batch) K_eval) batch)

/-- Exact `PMF` over sequences of `T` batches of `B` length-`H` trajectories generated by running
Algorithm 1 from initial policy parameter `θ₀`. -/
def alg1BatchSeqPMF (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (ThetaSet : Set (GlobalParam Θ))
    (μBar η_μ η_θ : ℝ) (B H K_eval : ℕ)
    (evalQ : (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i) → ℝ) :
    (T : ℕ) → GlobalParam Θ →
      PMF (Fin T → Fin B → Fin H → GlobalState S × GlobalAction A)
  | 0, _ => PMF.pure Fin.elim0
  | T + 1, θ₀ =>
    (iidPMF (ProbabilityTheory.trajectoryPMF mdp.globalTransition mdp.initDist
        (globalPolicy (evalParamPolicy π θ₀)) H) B).bind fun b₀ ↦
      let θ₁ := (alg1Step mdp prob π κ ThetaSet μBar η_μ η_θ K_eval evalQ θ₀ b₀).1
      (alg1BatchSeqPMF mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ T θ₁).map
        (Fin.cons b₀)

/-- Definitional unfolding of `alg1BatchSeqPMF` at horizon `T + 1`. -/
theorem alg1BatchSeqPMF_succ_def (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (ThetaSet : Set (GlobalParam Θ))
    (μBar η_μ η_θ : ℝ) (B H K_eval : ℕ)
    (evalQ : (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i) → ℝ)
    (T : ℕ) (θ₀ : GlobalParam Θ) :
    alg1BatchSeqPMF mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ (T + 1) θ₀ =
      (iidPMF (ProbabilityTheory.trajectoryPMF mdp.globalTransition mdp.initDist
          (globalPolicy (evalParamPolicy π θ₀)) H) B).bind fun b₀ ↦
        let θ₁ := (alg1Step mdp prob π κ ThetaSet μBar η_μ η_θ K_eval evalQ θ₀ b₀).1
        (alg1BatchSeqPMF mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ T θ₁).map
          (Fin.cons b₀) :=
  by rfl

/-- Deterministic iterate sequence `(θ^t, μ^t)` produced by Algorithm 1 from `(θ₀, μ₀)` on a
sampled batch sequence `seq : Fin T → Fin B → Fin H → GlobalState S × GlobalAction A` (held fixed
for indices `t ≥ T`, so `μ (T + 1) = μ T` when `1 ≤ T`). -/
def alg1Iterates (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (ThetaSet : Set (GlobalParam Θ))
    (μBar η_μ η_θ : ℝ) (B H K_eval : ℕ)
    (evalQ : (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i) → ℝ) :
    (T : ℕ) → GlobalParam Θ → EuclideanSpace ℝ (Fin n) →
      (Fin T → Fin B → Fin H → GlobalState S × GlobalAction A) →
      ℕ → GlobalParam Θ × EuclideanSpace ℝ (Fin n)
  | 0, θ₀, μ₀, _, _ => (θ₀, μ₀)
  | T + 1, θ₀, μ₀, seq, t =>
    let step₀ := alg1Step mdp prob π κ ThetaSet μBar η_μ η_θ K_eval evalQ θ₀ (seq 0)
    match t with
    | 0 => (θ₀, μ₀)
    | t + 1 =>
      alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ
        T step₀.1 step₀.2 (Fin.tail seq) t

/-- Initial value `alg1Iterates ... 0 = (θ₀, μ₀)`. -/
@[simp] theorem alg1Iterates_zero (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (ThetaSet : Set (GlobalParam Θ))
    (μBar η_μ η_θ : ℝ) (B H K_eval : ℕ)
    (evalQ : (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i) → ℝ)
    (T : ℕ) (θ₀ : GlobalParam Θ) (μ₀ : EuclideanSpace ℝ (Fin n))
    (seq : Fin T → Fin B → Fin H → GlobalState S × GlobalAction A) :
    alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ T θ₀ μ₀ seq 0 =
      (θ₀, μ₀) := by
  cases T
  · exact (rfl : alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ
      0 θ₀ μ₀ seq 0 = (θ₀, μ₀))
  · rfl

/-- Prepend unfolding of `alg1Iterates` on `Fin.cons b₀ rest` at index `t + 1`. -/
theorem alg1Iterates_succ_cons (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (ThetaSet : Set (GlobalParam Θ))
    (μBar η_μ η_θ : ℝ) (B H K_eval : ℕ)
    (evalQ : (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i) → ℝ)
    (T : ℕ) (θ₀ : GlobalParam Θ) (μ₀ : EuclideanSpace ℝ (Fin n))
    (b₀ : Fin B → Fin H → GlobalState S × GlobalAction A)
    (rest : Fin T → Fin B → Fin H → GlobalState S × GlobalAction A) (t : ℕ) :
    alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ
        (T + 1) θ₀ μ₀ (Fin.cons b₀ rest) (t + 1) =
      let step₀ := alg1Step mdp prob π κ ThetaSet μBar η_μ η_θ K_eval evalQ θ₀ b₀
      alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ
        T step₀.1 step₀.2 rest t :=
  (rfl)

/-- Primal iterates `(alg1Iterates ...).1` are independent of the initial dual variable `μ₀`. -/
theorem alg1Iterates_fst_indep (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (ThetaSet : Set (GlobalParam Θ))
    (μBar η_μ η_θ : ℝ) (B H K_eval : ℕ)
    (evalQ : (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i) → ℝ) :
    ∀ (T : ℕ) (θ₀ : GlobalParam Θ) (μ₀ μ₀' : EuclideanSpace ℝ (Fin n))
      (seq : Fin T → Fin B → Fin H → GlobalState S × GlobalAction A) (t : ℕ),
      (alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ T θ₀ μ₀ seq t).1 =
        (alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ T θ₀ μ₀' seq t).1
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, 0 => rfl
  | T + 1, θ₀, _, _, seq, t + 1 =>
    let step₀ := alg1Step mdp prob π κ ThetaSet μBar η_μ η_θ K_eval evalQ θ₀ (seq 0)
    alg1Iterates_fst_indep mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ
      T step₀.1 step₀.2 step₀.2 (Fin.tail seq) t

/-- One-step recursion relation for `alg1Iterates` at every `t < T`. -/
theorem alg1Iterates_step_eq (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (ThetaSet : Set (GlobalParam Θ))
    (μBar η_μ η_θ : ℝ) (B H K_eval : ℕ)
    (evalQ : (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i) → ℝ) :
    ∀ (T : ℕ) (θ₀ : GlobalParam Θ) (μ₀ : EuclideanSpace ℝ (Fin n))
      (seq : Fin T → Fin B → Fin H → GlobalState S × GlobalAction A)
      {t : ℕ} (ht : t < T),
      alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ T θ₀ μ₀ seq (t + 1) =
        alg1Step mdp prob π κ ThetaSet μBar η_μ η_θ K_eval evalQ
          (alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ T θ₀ μ₀ seq t).1
          (seq ⟨t, ht⟩)
  | 0, _, _, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | T + 1, θ₀, μ₀, seq, 0, _ => by cases T <;> rfl
  | T + 1, θ₀, μ₀, seq, t + 1, ht => by
    let step₀ := alg1Step mdp prob π κ ThetaSet μBar η_μ η_θ K_eval evalQ θ₀ (seq 0)
    exact alg1Iterates_step_eq mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ
      T step₀.1 step₀.2 (Fin.tail seq) (Nat.succ_lt_succ_iff.mp ht)

/-- When `1 ≤ T` and `0 ≤ μBar`, the padded dual iterate `(alg1Iterates ... (T + 1)).2` lies in
`dualBox n μBar`. -/
theorem alg1Iterates_snd_last_mem (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) (ThetaSet : Set (GlobalParam Θ))
    {μBar : ℝ} (hμBar : 0 ≤ μBar) (η_μ η_θ : ℝ) (B H K_eval : ℕ)
    (evalQ : (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i) → ℝ) :
    ∀ {T : ℕ} (_hT : 1 ≤ T) (θ₀ : GlobalParam Θ) (μ₀ : EuclideanSpace ℝ (Fin n))
      (seq : Fin T → Fin B → Fin H → GlobalState S × GlobalAction A),
      (alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ T θ₀ μ₀ seq
        (T + 1)).2 ∈ dualBox n μBar
  | 0, hT, _, _, _ => absurd hT (by omega)
  | 1, _, θ₀, μ₀, seq =>
    alg1Step_snd_mem mdp prob π κ ThetaSet hμBar η_μ η_θ K_eval evalQ θ₀ (seq 0)
  | T + 2, _, θ₀, μ₀, seq => by
    let step₀ := alg1Step mdp prob π κ ThetaSet μBar η_μ η_θ K_eval evalQ θ₀ (seq 0)
    exact alg1Iterates_snd_last_mem mdp prob π κ ThetaSet hμBar η_μ η_θ B H K_eval evalQ
      (by omega : 1 ≤ T + 1) step₀.1 step₀.2 (Fin.tail seq)

/-- Inductive trajectory union bound: if every single-batch draw at any `θ ∈ ThetaSet` satisfies
`Good θ batch` with probability at least `1 - α`, then under the sequential Algorithm 1 law
`alg1BatchSeqPMF`, all `T` batches simultaneously satisfy `Good (θ^t) (batch^t)` with probability
at least `1 - (T : ℝ) * α`. -/
theorem prob_alg1BatchSeqPMF_forall_good [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSingletonClass (S i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)]
    (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (κ : ℕ) {ThetaSet : Set (GlobalParam Θ)}
    (hclosed : IsClosed ThetaSet) (hconv : Convex ℝ ThetaSet)
    (μBar η_μ η_θ : ℝ) (B H K_eval : ℕ)
    (evalQ : (i : Fin n) → GlobalParam Θ → (S i × A i → ℝ) → ℕ →
      SubState S (kHopNeighbors mdp.graph κ i) ×
        SubAction A (kHopNeighbors mdp.graph κ i) → ℝ)
    (Good : GlobalParam Θ → (Fin B → Fin H → GlobalState S × GlobalAction A) → Prop)
    {α : ℝ}
    (hstep : ∀ θ ∈ ThetaSet,
      1 - α ≤ (Measure.pi fun _ : Fin B ↦
        (ProbabilityTheory.trajectoryPMF mdp.globalTransition mdp.initDist
          (globalPolicy (evalParamPolicy π θ)) H).toMeasure).real
        { batch : Fin B → Fin H → GlobalState S × GlobalAction A | Good θ batch }) :
    ∀ (T : ℕ) (θ₀ : GlobalParam Θ) (_hθ₀ : θ₀ ∈ ThetaSet) (μ₀ : EuclideanSpace ℝ (Fin n)),
      1 - (T : ℝ) * α ≤
        (alg1BatchSeqPMF mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ T θ₀).toMeasure.real
          { seq | ∀ t : Fin T,
            Good (alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ
              T θ₀ μ₀ seq t).1 (seq t) } := by
  classical
  let β := Fin B → Fin H → GlobalState S × GlobalAction A
  let Bad : (T : ℕ) → GlobalParam Θ → Set (Fin T → β) := fun T θ ↦
    { seq | ¬ ∀ t : Fin T, Good (alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ
      T θ 0 seq t).1 (seq t) }
  have hbad : ∀ (T : ℕ) (θ₀ : GlobalParam Θ), θ₀ ∈ ThetaSet →
      (alg1BatchSeqPMF mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ T θ₀).toMeasure.real
        (Bad T θ₀) ≤ (T : ℝ) * α := by
    intro T
    induction T with
    | zero =>
      intro θ₀ _
      have hemp : Bad 0 θ₀ = ∅ := by
        ext seq
        simp [Bad]
      rw [hemp, measureReal_empty, Nat.cast_zero, zero_mul]
    | succ T ih =>
      intro θ₀ hθ₀
      let p₀ : PMF β := iidPMF (ProbabilityTheory.trajectoryPMF mdp.globalTransition mdp.initDist
        (globalPolicy (evalParamPolicy π θ₀)) H) B
      let θNext : β → GlobalParam Θ := fun b₀ ↦
        (alg1Step mdp prob π κ ThetaSet μBar η_μ η_θ K_eval evalQ θ₀ b₀).1
      let P_T : β → PMF (Fin T → β) := fun b₀ ↦
        alg1BatchSeqPMF mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ T (θNext b₀)
      have hbad₀ : p₀.toMeasure.real { b₀ : β | ¬ Good θ₀ b₀ } ≤ α := by
        have h1 : 1 - α ≤ p₀.toMeasure.real { b₀ : β | Good θ₀ b₀ } := by
          dsimp only [p₀]
          rw [iidPMF_toMeasure]
          exact hstep θ₀ hθ₀
        have hcomp : p₀.toMeasure.real { b₀ : β | ¬ Good θ₀ b₀ } =
            1 - p₀.toMeasure.real { b₀ : β | Good θ₀ b₀ } :=
          pmf_toMeasure_real_compl p₀ { b₀ : β | Good θ₀ b₀ }
        linarith
      have hbad_mem : ∀ b₀ (rest : Fin T → β),
          Fin.cons b₀ rest ∈ Bad (T + 1) θ₀ →
            ¬ Good θ₀ b₀ ∨ rest ∈ Bad T (θNext b₀) := by
        intro b₀ rest hmem
        simp only [Bad, Set.mem_ofPred_eq, not_forall] at hmem ⊢
        rcases hmem with ⟨t, ht⟩
        refine Fin.cases (fun ht0 ↦ Or.inl ?_) (fun k htk ↦ Or.inr ⟨k, ?_⟩) t ht
        · simpa [alg1Iterates] using ht0
        · simp only [Fin.val_succ] at htk
          rw [alg1Iterates_succ_cons] at htk
          have hfst := alg1Iterates_fst_indep mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ
            T (θNext b₀) (alg1Step mdp prob π κ ThetaSet μBar η_μ η_θ K_eval evalQ θ₀ b₀).2 0
            rest k
          simpa [θNext, hfst] using htk
      rw [pmf_toMeasure_real_eq_sum]
      rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (T + 1) ↦ β)).symm _
        (fun p : β × (Fin T → β) ↦
          if Fin.cons p.1 p.2 ∈ Bad (T + 1) θ₀ then
            ((alg1BatchSeqPMF mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ
              (T + 1) θ₀) (Fin.cons p.1 p.2)).toReal
          else 0)
        (fun seq ↦ by
          change (if seq ∈ Bad (T + 1) θ₀ then _ else 0) =
            if Fin.cons (seq 0) (Fin.tail seq) ∈ Bad (T + 1) θ₀ then _ else 0
          simp [Fin.cons_self_tail])]
      rw [Fintype.sum_prod_type]
      have hsplit_term : ∀ b₀ (rest : Fin T → β),
          (if Fin.cons b₀ rest ∈ Bad (T + 1) θ₀ then
            ((alg1BatchSeqPMF mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ
              (T + 1) θ₀) (Fin.cons b₀ rest)).toReal else 0) ≤
            (if ¬ Good θ₀ b₀ then (p₀ b₀).toReal * (P_T b₀ rest).toReal else 0) +
              (if rest ∈ Bad T (θNext b₀) then
                (p₀ b₀).toReal * (P_T b₀ rest).toReal else 0) :=
        fun b₀ rest ↦ by
          have hpmf : (alg1BatchSeqPMF mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ
              (T + 1) θ₀) (Fin.cons b₀ rest) = p₀ b₀ * P_T b₀ rest := by
            rw [alg1BatchSeqPMF_succ_def]
            exact (bind_cons_pmf_apply p₀ P_T (Fin.cons b₀ rest)).trans (by simp)
          rw [hpmf, ENNReal.toReal_mul]
          have hnn : 0 ≤ (p₀ b₀).toReal * (P_T b₀ rest).toReal :=
            mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          by_cases h1 : Fin.cons b₀ rest ∈ Bad (T + 1) θ₀
          · rw [ite_eq_left h1]
            rcases hbad_mem b₀ rest h1 with ha | hb
            · rw [ite_eq_left ha]; split_ifs <;> linarith
            · rw [ite_eq_left hb]; split_ifs <;> linarith
          · rw [ite_eq_right h1]; split_ifs <;> linarith
      calc ∑ b₀ : β, ∑ rest : Fin T → β,
            (if Fin.cons b₀ rest ∈ Bad (T + 1) θ₀ then
              ((alg1BatchSeqPMF mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ
                (T + 1) θ₀) (Fin.cons b₀ rest)).toReal else 0)
          ≤ ∑ b₀ : β, ∑ rest : Fin T → β,
              ((if ¬ Good θ₀ b₀ then (p₀ b₀).toReal * (P_T b₀ rest).toReal else 0) +
                (if rest ∈ Bad T (θNext b₀) then
                  (p₀ b₀).toReal * (P_T b₀ rest).toReal else 0)) :=
            Finset.sum_le_sum fun b₀ _ ↦ Finset.sum_le_sum fun rest _ ↦ hsplit_term b₀ rest
        _ = (∑ b₀ : β, ∑ rest : Fin T → β,
              if ¬ Good θ₀ b₀ then (p₀ b₀).toReal * (P_T b₀ rest).toReal else 0) +
              ∑ b₀ : β, ∑ rest : Fin T → β,
                if rest ∈ Bad T (θNext b₀) then (p₀ b₀).toReal * (P_T b₀ rest).toReal else 0 := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ α + (T : ℝ) * α := by
            refine add_le_add ?_ ?_
            · have hpart1 : ∀ b₀ : β,
                  (∑ rest : Fin T → β,
                    if ¬ Good θ₀ b₀ then (p₀ b₀).toReal * (P_T b₀ rest).toReal else 0) =
                    if ¬ Good θ₀ b₀ then (p₀ b₀).toReal else 0 := fun b₀ ↦ by
                by_cases hb : ¬ Good θ₀ b₀
                · simp_rw [ite_eq_left hb, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
                · simp [hb]
              simp_rw [hpart1]
              have hsum_eq : (∑ b₀ : β, if ¬ Good θ₀ b₀ then (p₀ b₀).toReal else 0) =
                  p₀.toMeasure.real { b₀ : β | ¬ Good θ₀ b₀ } := by
                rw [pmf_toMeasure_real_eq_sum]
                refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
                by_cases hb : Good θ₀ b₀ <;> simp [hb]
              rw [hsum_eq]
              exact hbad₀
            · have hpart2 : ∀ b₀ : β,
                  (∑ rest : Fin T → β,
                    if rest ∈ Bad T (θNext b₀) then
                      (p₀ b₀).toReal * (P_T b₀ rest).toReal else 0) =
                    (p₀ b₀).toReal * (P_T b₀).toMeasure.real (Bad T (θNext b₀)) := fun b₀ ↦ by
                rw [pmf_toMeasure_real_eq_sum (P_T b₀) (Bad T (θNext b₀)), Finset.mul_sum]
                refine Finset.sum_congr rfl fun rest _ ↦ ?_
                by_cases hr : rest ∈ Bad T (θNext b₀) <;> simp [hr]
              simp_rw [hpart2]
              calc ∑ b₀ : β, (p₀ b₀).toReal * (P_T b₀).toMeasure.real (Bad T (θNext b₀))
                  ≤ ∑ b₀ : β, (p₀ b₀).toReal * ((T : ℝ) * α) :=
                    Finset.sum_le_sum fun b₀ _ ↦ mul_le_mul_of_nonneg_left
                      (ih (θNext b₀) (alg1Step_fst_mem mdp prob π κ ⟨θ₀, hθ₀⟩ hclosed hconv
                        μBar η_μ η_θ K_eval evalQ θ₀ b₀))
                      ENNReal.toReal_nonneg
                _ = (T : ℝ) * α := by
                    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        _ = ((T + 1 : ℕ) : ℝ) * α := by push_cast; ring
  intro T θ₀ hθ₀ μ₀
  have hcomp :
      { seq | ∀ t : Fin T,
          Good (alg1Iterates mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ
            T θ₀ μ₀ seq t).1 (seq t) } = (Bad T θ₀)ᶜ := by
    ext seq
    dsimp only [Bad, β]
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    refine forall_congr' fun t ↦ ?_
    rw [alg1Iterates_fst_indep mdp prob π κ ThetaSet μBar η_μ η_θ B H K_eval evalQ
      T θ₀ μ₀ 0 seq t]
  rw [hcomp, pmf_toMeasure_real_compl]
  linarith [hbad T θ₀ hθ₀]

end AlgDefs

end Algorithm1Process

attribute [nolint defsWithUnderscore] alg1BatchSeqPMF alg1Iterates alg1Step iidPMF

end Papers.arxiv_2305_17568
