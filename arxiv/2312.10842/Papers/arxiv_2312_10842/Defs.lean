module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhao Zhou, Stavros Tripakis,
   "Compositional Inductive Invariant Based Verification of Neural Network Controlled Systems",
   arXiv:2312.10842, https://arxiv.org/abs/2312.10842. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Basic.Real.Basic
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Cslib.Foundations.Relation.Preserves
import Cslib.Foundations.Semantics.LTS.Relation

/-!
# Preliminaries for Compositional Inductive Invariant Verification of NNCS

This module formalizes Section 2 (`sec:prelim_problem_statement`) and the core predicate
definitions of Section 3 (`sec:our_approach`) of Zhou and Tripakis,
*Compositional Inductive Invariant Based Verification of Neural Network Controlled Systems*
(`arXiv:2312.10842`).

## Main definitions

- `STS`: Symbolic transition system `(Init, Next)` with infinite traces `STS.IsTrace` (modeled via
  `Cslib.ωSequence` and bridged to `Cslib.LTS.OmegaExecution`), reachable state set
  `STS.reachableSet`, invariants `STS.IsInvariant`, inductiveness `STS.IsInductive` (via
  `Relation.Preserves`), and inductive invariants `STS.IsInductiveInvariant`.
- `relu`, `FeedForwardNN`: Feed-forward neural networks with per-layer activations
  `z^{(i)} = σ_i(W^{(i)} z^{(i-1)} + b^{(i)})` and ReLU activation `max 0 x`, bridged to
  `TauCeti.Neuromanifold.MLPSpec` and `TauCeti.Neuromanifold.reluActivation`.
- `NNCS`: Closed-loop neural network controlled system `(Init, f_NN, Next_ENV)` with
  deadlock-freedom (`∀ s a, ∃ s', nextEnv s a s'`), temporary action-variable elimination
  `NNCS.next_iff_nextEnv_fNN`, and underlying symbolic transition system `NNCS.toSTS`.
- `MonolithicInductive`, `NncCheck`, `EnvCheck`, `IsNaiveBridge`, `allPosts`, `disjBridge`,
  `IsDecomposition`, `FalsifyingNncCheck`, `FalsifyingEnvCheck`: Predicates for compositional
  inductiveness verification and falsification (Equations (1)–(3), (5)–(7), (11)–(13), (15)–(17)).

## Main results

- `STS.reachableSet_eq_reflTransGen_of_serial` and `STS.reachableSet_eq_canReach_of_serial`:
  equivalence between infinite-trace reachability, `Relation.ReflTransGen`, and
  `Cslib.LTS.CanReach` for deadlock-free systems.
- `STS.IsInductiveInvariant.isInvariant_indInv` and `STS.IsInductiveInvariant.isInvariant_safe`:
  soundness of the inductive invariant method (Section 2, `subsubsec:inductive_invariant`).
- `FeedForwardNN.eval_eq_mlpSpec_realize`: agreement between `FeedForwardNN.eval` with identity
  output activation and `TauCeti.Neuromanifold.MLPSpec.realize`.
-/

public section

namespace Papers.arxiv_2312_10842

open Cslib Matrix

/-! ### Symbolic Transition Systems, Invariants, and Inductive Invariants -/

/-- A symbolic transition system (STS) over a state space `State`, specified by an initial-state
predicate `init` and a transition relation `next` (Section 2,
`subsubsec:symbolic_transition_system`, `main.tex:128-143`). -/
@[ext]
structure STS (State : Type*) where
  /-- Predicate specifying the set of initial states (`Init`). -/
  init : State → Prop
  /-- Binary transition relation between current and next states (`Next`). -/
  next : State → State → Prop

namespace STS

variable {State : Type*}

/-- Lift an STS to an unlabelled (unit-labelled) `Cslib.LTS`. -/
def toLTS (M : STS State) : LTS State Unit where
  Tr s _ s' := M.next s s'

/-- Transition in `M.toLTS` agrees with `M.next`. -/
@[simp]
theorem toLTS_tr_iff (M : STS State) (s s' : State) (u : Unit) :
    M.toLTS.Tr s u s' ↔ M.next s s' :=
  Iff.rfl

/-- Unlabelled transition relation of `M.toLTS` agrees with `M.next`. -/
theorem toLTS_unlabelledTr_iff (M : STS State) (s s' : State) :
    M.toLTS.UnlabelledTr s s' ↔ M.next s s' := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨(), h⟩

/-- An infinite trace `x₀, x₁, …` of an STS `M`: `x₀` satisfies `M.init` and every consecutive pair
satisfies `M.next` (`main.tex:141-142`). -/
def IsTrace (M : STS State) (σ : ωSequence State) : Prop :=
  M.init (σ 0) ∧ ∀ i : ℕ, M.next (σ i) (σ (i + 1))

/-- Characterization of `M.IsTrace` via `Cslib.LTS.OmegaExecution`. -/
theorem isTrace_iff_omegaExecution (M : STS State) (σ : ωSequence State) :
    M.IsTrace σ ↔ M.init (σ 0) ∧ M.toLTS.OmegaExecution σ (ωSequence.const ()) :=
  Iff.rfl

/-- The initial state of a trace satisfies `M.init`. -/
theorem IsTrace.init_zero {M : STS State} {σ : ωSequence State} (h : M.IsTrace σ) :
    M.init (σ 0) :=
  h.1

/-- Every consecutive step of a trace satisfies `M.next`. -/
theorem IsTrace.step {M : STS State} {σ : ωSequence State} (h : M.IsTrace σ) (i : ℕ) :
    M.next (σ i) (σ (i + 1)) :=
  h.2 i

/-- Every state along a trace is reachable in finitely many steps from `σ 0`. -/
theorem IsTrace.reflTransGen_zero {M : STS State} {σ : ωSequence State} (h : M.IsTrace σ)
    (i : ℕ) : Relation.ReflTransGen M.next (σ 0) (σ i) := by
  induction i with
  | zero => exact .refl
  | succ k ih => exact ih.tail (h.step k)

/-- The set `Reach(M)` of all states reachable along some infinite trace of `M`
(`main.tex:142`). -/
def reachableSet (M : STS State) : Set State :=
  {x | ∃ σ : ωSequence State, M.IsTrace σ ∧ ∃ i : ℕ, σ i = x}

/-- Membership characterization of `M.reachableSet`. -/
theorem mem_reachableSet_iff (M : STS State) (x : State) :
    x ∈ M.reachableSet ↔ ∃ σ : ωSequence State, M.IsTrace σ ∧ ∃ i : ℕ, σ i = x :=
  Iff.rfl

/-- Every infinite-trace reachable state is reachable in finitely many `M.next` steps from some
initial state. -/
theorem reachableSet_subset_reflTransGen (M : STS State) :
    M.reachableSet ⊆ {x | ∃ x₀, M.init x₀ ∧ Relation.ReflTransGen M.next x₀ x} := by
  rintro x ⟨σ, hσ, i, rfl⟩
  exact ⟨σ 0, hσ.init_zero, hσ.reflTransGen_zero i⟩

/-- For a deadlock-free (`Relation.Serial`) STS, `Reach(M)` coincides with finite-step
reachability via `Relation.ReflTransGen`. -/
theorem reachableSet_eq_reflTransGen_of_serial (M : STS State) [hser : Relation.Serial M.next] :
    M.reachableSet = {x | ∃ x₀, M.init x₀ ∧ Relation.ReflTransGen M.next x₀ x} := by
  classical
  apply Set.Subset.antisymm M.reachableSet_subset_reflTransGen
  rintro x ⟨x₀, hx₀, hrt⟩
  have hlt : M.toLTS.UnlabelledTr = M.next := by
    funext s s'
    exact propext (M.toLTS_unlabelledTr_iff s s')
  have hcan : M.toLTS.CanReach x₀ x := by
    rw [← LTS.reflTransGen_unlabelledTr_iff, hlt]
    exact hrt
  obtain ⟨μs, hmtr⟩ := hcan
  let step : State → State := fun s ↦ (hser.serial s).choose
  have hstep : ∀ s, M.next s (step s) := fun s ↦ (hser.serial s).choose_spec
  have hω : M.toLTS.OmegaExecution (ωSequence.iterate step x) (ωSequence.const ()) := by
    intro i
    change M.next (step^[i] x) (step^[i + 1] x)
    rw [Function.iterate_succ_apply']
    exact hstep _
  have hhead : (ωSequence.iterate step x) 0 = x := rfl
  obtain ⟨σ, hσ, h0, hlen, _⟩ := hω.append hmtr hhead
  refine ⟨σ, ⟨?_, ?_⟩, μs.length, hlen⟩
  · simpa [h0] using hx₀
  · intro i
    exact hσ i

/-- For a deadlock-free (`Relation.Serial`) STS, `Reach(M)` coincides with reachability in
`M.toLTS` via `Cslib.LTS.CanReach`. -/
theorem reachableSet_eq_canReach_of_serial (M : STS State) [Relation.Serial M.next] :
    M.reachableSet = {x | ∃ x₀, M.init x₀ ∧ M.toLTS.CanReach x₀ x} := by
  rw [M.reachableSet_eq_reflTransGen_of_serial]
  ext x
  have hlt : M.toLTS.UnlabelledTr = M.next := by
    funext s s'
    exact propext (M.toLTS_unlabelledTr_iff s s')
  simp only [Set.mem_ofPred_eq, ← LTS.reflTransGen_unlabelledTr_iff, hlt]

/-- A state predicate `inv` is an invariant of `M` if `Reach(M) ⊆ {s | inv s}`
(Section 2, `subsubsec:invariant`, `main.tex:180-185`). -/
def IsInvariant (M : STS State) (inv : State → Prop) : Prop :=
  M.reachableSet ⊆ {s | inv s}

/-- Characterization of `M.IsInvariant inv`. -/
theorem isInvariant_iff (M : STS State) (inv : State → Prop) :
    M.IsInvariant inv ↔ ∀ s ∈ M.reachableSet, inv s :=
  Iff.rfl

/-- An invariant implied by a stronger invariant is also an invariant. -/
theorem IsInvariant.mono {M : STS State} {p q : State → Prop}
    (hp : M.IsInvariant p) (hpq : ∀ s, p s → q s) : M.IsInvariant q :=
  fun s hs ↦ hpq s (hp hs)

/-- A state predicate `indInv` is inductive for `M` if `M.next` preserves `indInv`
(Condition `eq:indinv_inductiveness`, `main.tex:194`), reusing `Relation.Preserves`. -/
def IsInductive (M : STS State) (indInv : State → Prop) : Prop :=
  Relation.Preserves M.next indInv

/-- Characterization of `M.IsInductive indInv`. -/
theorem isInductive_iff (M : STS State) (indInv : State → Prop) :
    M.IsInductive indInv ↔ ∀ s s', indInv s → M.next s s' → indInv s' := by
  constructor
  · intro h s s' hs hnext
    exact h hnext hs
  · intro h s s' hnext hs
    exact h s s' hs hnext

/-- Inductiveness in `M` is equivalent to single-step invariance `Cslib.LTS.TrInv` in `M.toLTS`. -/
theorem isInductive_iff_toLTS_trInv (M : STS State) (indInv : State → Prop) :
    M.IsInductive indInv ↔ M.toLTS.TrInv indInv := by
  constructor
  · intro h s _ s' htr hs
    exact h htr hs
  · intro h s s' hnext hs
    exact h s () s' hnext hs

/-- An inductive invariant `indInv` stronger than `safe` for an STS `M` satisfies
Conditions (`eq:indinv_initial`), (`eq:indinv_inductiveness`), and (`eq:indinv_safety`)
(`main.tex:192-196`). -/
structure IsInductiveInvariant (M : STS State) (indInv safe : State → Prop) : Prop where
  /-- Condition (`eq:indinv_initial`): `Init → IndInv`. -/
  init_imp : ∀ s, M.init s → indInv s
  /-- Condition (`eq:indinv_inductiveness`): `(IndInv ∧ Next) → IndInv'`. -/
  isInductive : M.IsInductive indInv
  /-- Condition (`eq:indinv_safety`): `IndInv → Safe`. -/
  imp_safe : ∀ s, indInv s → safe s

/-- Conditions (`eq:indinv_initial`) and (`eq:indinv_inductiveness`) imply that all reachable
states satisfy `indInv` (`main.tex:199`). -/
theorem isInvariant_of_init_and_inductive {M : STS State} {indInv : State → Prop}
    (hinit : ∀ s, M.init s → indInv s) (hind : M.IsInductive indInv) :
    M.IsInvariant indInv := by
  intro x hx
  obtain ⟨x₀, hx₀, hrt⟩ := M.reachableSet_subset_reflTransGen hx
  have hpres : Relation.Preserves (Relation.ReflTransGen M.next) indInv :=
    Relation.preserves_reflTransGen_iff.mpr hind
  exact hpres hrt (hinit x₀ hx₀)

/-- Every inductive invariant `indInv` is an invariant of `M` (`main.tex:199`). -/
theorem IsInductiveInvariant.isInvariant_indInv {M : STS State} {indInv safe : State → Prop}
    (h : M.IsInductiveInvariant indInv safe) : M.IsInvariant indInv :=
  isInvariant_of_init_and_inductive h.init_imp h.isInductive

/-- Soundness of the inductive invariant method: if `indInv` is an inductive invariant stronger
than `safe`, then `safe` is an invariant of `M` (`main.tex:199`). -/
theorem IsInductiveInvariant.isInvariant_safe {M : STS State} {indInv safe : State → Prop}
    (h : M.IsInductiveInvariant indInv safe) : M.IsInvariant safe :=
  h.isInvariant_indInv.mono h.imp_safe

end STS

/-! ### Feed-Forward Neural Networks and ReLU Activation -/

/-- The scalar ReLU activation function `ReLU(x) = max(0, x)` (`main.tex:210`). -/
def relu (x : ℝ) : ℝ :=
  max 0 x

/-- `relu x` is nonnegative. -/
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x :=
  le_max_left 0 x

/-- `relu x = x` when `0 ≤ x`. -/
theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x :=
  max_eq_right hx

/-- `relu x = 0` when `x ≤ 0`. -/
theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 :=
  max_eq_left hx

/-- Pointwise agreement of `relu` with `TauCeti.Neuromanifold.reluActivation`. -/
theorem reluActivation_eq_relu {ι : Type*} (x : ι → ℝ) (i : ι) :
    TauCeti.Neuromanifold.reluActivation PUnit.unit x i = relu (x i) :=
  TauCeti.Neuromanifold.reluActivation_apply PUnit.unit x i

/-- A feed-forward neural network with `L` layers, layer widths `width : Fin (L + 1) → ℕ`,
weight matrices `weight`, bias vectors `bias`, and per-layer activation functions `activation`
(Section 2, `subsubsec:neural_network`, `main.tex:205-210`). -/
@[ext]
structure FeedForwardNN (L : ℕ) where
  /-- Number of neurons in layer `i` (`0` is input, `L` is output). -/
  width : Fin (L + 1) → ℕ
  /-- Weight matrix `W^{(i+1)}` for layer `i + 1`. -/
  weight : (i : Fin L) → Matrix (Fin (width i.succ)) (Fin (width i.castSucc)) ℝ
  /-- Bias vector `b^{(i+1)}` for layer `i + 1`. -/
  bias : (i : Fin L) → Fin (width i.succ) → ℝ
  /-- Scalar activation function `σ_{i+1}` applied coordinatewise at layer `i + 1`. -/
  activation : Fin L → ℝ → ℝ

namespace FeedForwardNN

/-- Prefix layer outputs `z^{(i)}` computed by `z^{(0)} = x` and
`z^{(i)} = σ_i(W^{(i)} z^{(i-1)} + b^{(i)})` (`main.tex:206-210`). -/
def evalPrefix {L : ℕ} (N : FeedForwardNN L) (x : Fin (N.width 0) → ℝ) :
    (i : Fin (L + 1)) → Fin (N.width i) → ℝ :=
  Fin.induction x fun i h j ↦ N.activation i ((N.weight i *ᵥ h) j + N.bias i j)

/-- The zeroth prefix output is the input vector `x`. -/
@[simp]
theorem evalPrefix_zero {L : ℕ} (N : FeedForwardNN L) (x : Fin (N.width 0) → ℝ) :
    N.evalPrefix x 0 = x :=
  Fin.induction_zero ..

/-- Layer recurrence `z^{(i+1)}_j = σ_{i+1}((W^{(i+1)} z^{(i)})_j + b^{(i+1)}_j)`. -/
@[simp]
theorem evalPrefix_succ {L : ℕ} (N : FeedForwardNN L) (x : Fin (N.width 0) → ℝ) (i : Fin L) :
    N.evalPrefix x i.succ =
      fun j ↦ N.activation i ((N.weight i *ᵥ N.evalPrefix x i.castSucc) j + N.bias i j) :=
  Fin.induction_succ ..

/-- The input-output function computed by a feed-forward neural network `N`. -/
def eval {L : ℕ} (N : FeedForwardNN L) (x : Fin (N.width 0) → ℝ) :
    Fin (N.width (Fin.last L)) → ℝ :=
  N.evalPrefix x (Fin.last L)

/-- A depth-0 network evaluates to the identity function. -/
@[simp]
theorem eval_depth_zero (N : FeedForwardNN 0) (x : Fin (N.width 0) → ℝ) :
    N.eval x = x :=
  N.evalPrefix_zero x

/-- A positive-depth network applies its final layer to the preceding prefix output. -/
theorem eval_succ {L : ℕ} (N : FeedForwardNN (L + 1)) (x : Fin (N.width 0) → ℝ) :
    N.eval x = fun j ↦
      N.activation (Fin.last L)
        ((N.weight (Fin.last L) *ᵥ N.evalPrefix x (Fin.last L).castSucc) j +
          N.bias (Fin.last L) j) := by
  change N.evalPrefix x (Fin.last L).succ = _
  exact N.evalPrefix_succ x (Fin.last L)

/-- Construct a feed-forward ReLU neural network whose hidden layers use `relu` and whose output
layer applies `outAct` (typically `id` for control outputs, or `relu`). Exposed so `.width`
reduces definitionally in dependent input/output types. -/
@[expose]
def ofReLU {L : ℕ} (width : Fin (L + 1) → ℕ)
    (weight : (i : Fin L) → Matrix (Fin (width i.succ)) (Fin (width i.castSucc)) ℝ)
    (bias : (i : Fin L) → Fin (width i.succ) → ℝ)
    (outAct : ℝ → ℝ := id) : FeedForwardNN L where
  width := width
  weight := weight
  bias := bias
  activation i := if i.val + 1 < L then relu else outAct

/-- Underlying `TauCeti.Neuromanifold.MLPSpec` capturing the widths and hidden activations of
`N`. Exposed so `N.toMLPSpec.width` reduces definitionally to `N.width` in dependent types. -/
@[expose]
def toMLPSpec {L : ℕ} (N : FeedForwardNN L) : TauCeti.Neuromanifold.MLPSpec ℝ L where
  width := N.width
  activation j := N.activation ⟨j.val, by omega⟩

/-- The affine parameters of `N` packaged for `N.toMLPSpec`. -/
def toMLPParameters {L : ℕ} (N : FeedForwardNN L) : N.toMLPSpec.Parameters :=
  fun i ↦ (N.weight i, N.bias i)

/-- When the final layer activation of `N` is `id` (standard affine output layer), `N.eval`
coincides pointwise with `TauCeti.Neuromanifold.MLPSpec.realize`. -/
theorem eval_eq_mlpSpec_realize {L : ℕ} (N : FeedForwardNN L)
    (hLast : ∀ h : 0 < L, N.activation ⟨L - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = id)
    (x : Fin (N.width 0) → ℝ) :
    N.eval x = N.toMLPSpec.realize N.toMLPParameters x := by
  have hprefix : ∀ i : Fin (L + 1),
      N.evalPrefix x i = N.toMLPSpec.evalPrefix N.toMLPParameters x i := by
    intro i
    induction i using Fin.induction with
    | zero =>
      exact (N.evalPrefix_zero x).trans
        (N.toMLPSpec.evalPrefix_zero N.toMLPParameters x).symm
    | succ k ih =>
      have hL := N.evalPrefix_succ x k
      have hR := N.toMLPSpec.evalPrefix_succ N.toMLPParameters x k
      have hact : N.activation k = N.toMLPSpec.layerActivation k := by
        by_cases hk : k.val + 1 < L
        · rw [N.toMLPSpec.layerActivation_of_lt k hk]
          rfl
        · have hk' : k.val + 1 = L := by omega
          rw [N.toMLPSpec.layerActivation_of_val_add_one_eq k hk']
          have hpos : 0 < L := by omega
          have hkeq : k = ⟨L - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hkeq]
          exact hLast hpos
      rw [hL, hR]
      funext j
      rw [ih, hact]
      rfl
  exact (hprefix (Fin.last L)).trans (N.toMLPSpec.realize_def N.toMLPParameters x).symm

end FeedForwardNN

/-! ### Neural Network Controlled Systems (NNCS) -/

/-- A neural network controlled system (NNCS) in closed-loop configuration, consisting of an
initial-state predicate `init`, a neural network controller function `fNN : State → Action`, and
a deadlock-free environment transition relation `nextEnv : State → Action → State → Prop`
(Section 2, `subsubsec:closed_loop_system`, `main.tex:216-225`). -/
@[ext]
structure NNCS (State Action : Type*) where
  /-- Predicate specifying the initial states (`Init`). -/
  init : State → Prop
  /-- Controller function (`f_NN`). -/
  fNN : State → Action
  /-- Environment transition relation (`Next_ENV`) on current state, controller output, and next
  state. -/
  nextEnv : State → Action → State → Prop
  /-- Standing deadlock-freedom assumption (`main.tex:224`): for any assignment of state and
  controller output, there exists a valid next state. -/
  deadlock_free : ∀ s a, ∃ s', nextEnv s a s'

namespace NNCS

variable {State Action : Type*}

/-- Controller transition relation `Next_NNC`: `a = f_NN(s)` (`main.tex:221`). -/
def nextNNC (M : NNCS State Action) (s : State) (a : Action) : Prop :=
  a = M.fNN s

/-- Characterization of `M.nextNNC`. -/
theorem nextNNC_iff (M : NNCS State Action) (s : State) (a : Action) :
    M.nextNNC s a ↔ a = M.fNN s :=
  Iff.rfl

/-- `M.nextNNC` holds at `M.fNN s`. -/
theorem nextNNC_fNN (M : NNCS State Action) (s : State) : M.nextNNC s (M.fNN s) := by
  rfl

/-- Closed-loop transition relation `Next` obtained by conjoining `Next_NNC` and `Next_ENV` and
eliminating the temporary output variable `a` (`main.tex:219-223`). -/
def next (M : NNCS State Action) (s s' : State) : Prop :=
  ∃ a, M.nextNNC s a ∧ M.nextEnv s a s'

/-- Temporary-variable elimination (`main.tex:223`): `a` is eliminated and replaced by `f_NN(s)`. -/
theorem next_iff_nextEnv_fNN (M : NNCS State Action) (s s' : State) :
    M.next s s' ↔ M.nextEnv s (M.fNN s) s' := by
  constructor
  · rintro ⟨a, ha, henv⟩
    rw [M.nextNNC_iff] at ha
    rwa [← ha]
  · intro henv
    exact ⟨M.fNN s, M.nextNNC_fNN s, henv⟩

/-- Underlying symbolic transition system of an NNCS (`main.tex:218`). -/
def toSTS (M : NNCS State Action) : STS State where
  init := M.init
  next := M.next

/-- Initial predicate of `M.toSTS` is `M.init`. -/
@[simp]
theorem toSTS_init (M : NNCS State Action) : M.toSTS.init = M.init := by
  rfl

/-- Transition relation of `M.toSTS` is `M.next`. -/
@[simp]
theorem toSTS_next (M : NNCS State Action) : M.toSTS.next = M.next := by
  rfl

/-- Every NNCS induces a deadlock-free (`Relation.Serial`) STS transition relation. -/
theorem serial_next (M : NNCS State Action) : Relation.Serial M.toSTS.next where
  serial s := by
    obtain ⟨s', hs'⟩ := M.deadlock_free s (M.fNN s)
    exact ⟨s', M.fNN s, M.nextNNC_fNN s, hs'⟩

end NNCS

/-! ### Compositional Inductiveness, Bridge Predicates, Postconditions, and Falsification -/

section CompositionalPredicates

variable {State Action : Type*}

/-- Monolithic inductiveness condition (Equations (1) and `eq:monolithic_method_inductiveness`,
`main.tex:94, 248`): `(IndInv ∧ Next_NNC ∧ Next_ENV) → IndInv'`. -/
def MonolithicInductive (nextNNC : State → Action → Prop)
    (nextEnv : State → Action → State → Prop) (indInv : State → Prop) : Prop :=
  ∀ s a s', indInv s → nextNNC s a → nextEnv s a s' → indInv s'

/-- Characterization of `MonolithicInductive`. -/
theorem monolithicInductive_iff (nextNNC : State → Action → Prop)
    (nextEnv : State → Action → State → Prop) (indInv : State → Prop) :
    MonolithicInductive nextNNC nextEnv indInv ↔
      ∀ s a s', indInv s → nextNNC s a → nextEnv s a s' → indInv s' :=
  Iff.rfl

/-- For an NNCS `M`, the monolithic inductiveness condition coincides with STS inductiveness of
`M.toSTS` (`main.tex:244-249`). -/
theorem monolithicInductive_iff_isInductive (M : NNCS State Action) (indInv : State → Prop) :
    MonolithicInductive M.nextNNC M.nextEnv indInv ↔ M.toSTS.IsInductive indInv := by
  rw [monolithicInductive_iff, STS.isInductive_iff]
  constructor
  · intro h s s' hs hnext
    rcases hnext with ⟨a, hnnc, henv⟩
    exact h s a s' hs hnnc henv
  · intro h s a s' hs hnnc henv
    exact h s s' hs ⟨a, hnnc, henv⟩

/-- Neural-network controller verification condition (Equation `eq:nnc_check`, `main.tex:105, 261`):
`(IndInv ∧ Next_NNC) → Bridge`. -/
def NncCheck (nextNNC : State → Action → Prop) (indInv : State → Prop)
    (bridge : State → Action → Prop) : Prop :=
  ∀ s a, indInv s → nextNNC s a → bridge s a

/-- Characterization of `NncCheck`. -/
theorem nncCheck_iff (nextNNC : State → Action → Prop) (indInv : State → Prop)
    (bridge : State → Action → Prop) :
    NncCheck nextNNC indInv bridge ↔ ∀ s a, indInv s → nextNNC s a → bridge s a :=
  Iff.rfl

/-- Environment verification condition (Equation `eq:env_check`, `main.tex:106, 262`):
`(Bridge ∧ Next_ENV) → IndInv'`. -/
def EnvCheck (nextEnv : State → Action → State → Prop) (indInv : State → Prop)
    (bridge : State → Action → Prop) : Prop :=
  ∀ s a s', bridge s a → nextEnv s a s' → indInv s'

/-- Characterization of `EnvCheck`. -/
theorem envCheck_iff (nextEnv : State → Action → State → Prop) (indInv : State → Prop)
    (bridge : State → Action → Prop) :
    EnvCheck nextEnv indInv bridge ↔ ∀ s a s', bridge s a → nextEnv s a s' → indInv s' :=
  Iff.rfl

/-- A bridge predicate is *naive* if it depends only on the NN controller output `a` and not on
the state `s` (`main.tex:283-284`). -/
def IsNaiveBridge (bridge : State → Action → Prop) : Prop :=
  ∃ B : Action → Prop, ∀ s a, bridge s a ↔ B a

/-- Characterization of `IsNaiveBridge`. -/
theorem isNaiveBridge_iff (bridge : State → Action → Prop) :
    IsNaiveBridge bridge ↔ ∃ B : Action → Prop, ∀ s a, bridge s a ↔ B a :=
  Iff.rfl

/-- A predicate depending only on `a` is a naive bridge predicate. -/
theorem isNaiveBridge_of_action (B : Action → Prop) :
    IsNaiveBridge (fun (_ : State) a ↦ B a) :=
  ⟨B, fun _ _ ↦ Iff.rfl⟩

/-- The set `AllPosts(A, B)` of all postconditions `C` over controller outputs `a` such that
`(A ∧ B) → C` is valid (Section 3.2, `main.tex:332-333`). -/
def allPosts (A : State → Action → Prop) (B : State → Prop) : Set (Action → Prop) :=
  {C | ∀ s a, A s a → B s → C a}

/-- Membership characterization of `allPosts A B`. -/
theorem mem_allPosts_iff (A : State → Action → Prop) (B : State → Prop) (C : Action → Prop) :
    C ∈ allPosts A B ↔ ∀ s a, A s a → B s → C a :=
  Iff.rfl

/-- Decomposed generalized bridge predicate `(p₁ ∧ ψ₁) ∨ ⋯ ∨ (pₙ ∧ ψₙ)`
(Equation `eq:bridge_predicate_form`, `main.tex:337-340`). -/
def disjBridge {n : ℕ} (p : Fin n → State → Prop) (ψ : Fin n → Action → Prop)
    (s : State) (a : Action) : Prop :=
  ∃ i : Fin n, p i s ∧ ψ i a

/-- Characterization of `disjBridge`. -/
theorem disjBridge_iff {n : ℕ} (p : Fin n → State → Prop) (ψ : Fin n → Action → Prop)
    (s : State) (a : Action) :
    disjBridge p ψ s a ↔ ∃ i : Fin n, p i s ∧ ψ i a :=
  Iff.rfl

/-- Decomposition condition `(p₁ ∨ ⋯ ∨ pₙ) ↔ IndInv`
(Equation `eq:ind_inv_split_condition`, `main.tex:344`). -/
def IsDecomposition {n : ℕ} (indInv : State → Prop) (p : Fin n → State → Prop) : Prop :=
  ∀ s, (∃ i : Fin n, p i s) ↔ indInv s

/-- Characterization of `IsDecomposition`. -/
theorem isDecomposition_iff {n : ℕ} (indInv : State → Prop) (p : Fin n → State → Prop) :
    IsDecomposition indInv p ↔ ∀ s, (∃ i : Fin n, p i s) ↔ indInv s :=
  Iff.rfl

/-- Falsification NN-controller condition (Equation `eq:falsifying_nnc_check`, `main.tex:418`):
`(FState ∧ Next_NNC) → FPred`. -/
def FalsifyingNncCheck (nextNNC : State → Action → Prop) (fState : State → Prop)
    (fPred : Action → Prop) : Prop :=
  ∀ s a, fState s → nextNNC s a → fPred a

/-- Characterization of `FalsifyingNncCheck`. -/
theorem falsifyingNncCheck_iff (nextNNC : State → Action → Prop) (fState : State → Prop)
    (fPred : Action → Prop) :
    FalsifyingNncCheck nextNNC fState fPred ↔ ∀ s a, fState s → nextNNC s a → fPred a :=
  Iff.rfl

/-- `FalsifyingNncCheck` is equivalent to membership `fPred ∈ allPosts nextNNC fState`
(`main.tex:456`). -/
theorem falsifyingNncCheck_iff_mem_allPosts (nextNNC : State → Action → Prop)
    (fState : State → Prop) (fPred : Action → Prop) :
    FalsifyingNncCheck nextNNC fState fPred ↔ fPred ∈ allPosts nextNNC fState := by
  constructor
  · intro h s a hnnc hf
    exact h s a hf hnnc
  · intro h s a hf hnnc
    exact h s a hnnc hf

/-- Falsification environment condition (Equation `eq:falsifying_env_check`, `main.tex:420`):
`(FState ∧ FPred ∧ Next_ENV) → ¬IndInv'`. -/
def FalsifyingEnvCheck (nextEnv : State → Action → State → Prop) (indInv : State → Prop)
    (fState : State → Prop) (fPred : Action → Prop) : Prop :=
  ∀ s a s', fState s → fPred a → nextEnv s a s' → ¬indInv s'

/-- Characterization of `FalsifyingEnvCheck`. -/
theorem falsifyingEnvCheck_iff (nextEnv : State → Action → State → Prop) (indInv : State → Prop)
    (fState : State → Prop) (fPred : Action → Prop) :
    FalsifyingEnvCheck nextEnv indInv fState fPred ↔
      ∀ s a s', fState s → fPred a → nextEnv s a s' → ¬indInv s' :=
  Iff.rfl

end CompositionalPredicates

end Papers.arxiv_2312_10842
