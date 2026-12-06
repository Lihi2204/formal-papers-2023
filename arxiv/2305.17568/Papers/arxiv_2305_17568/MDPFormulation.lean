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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Linter.Style
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Agent Constrained Markov Decision Processes with General Utilities

Formalization of the decentralized Safe Multi-Agent Constrained Markov Decision Process (CMDP)
formulation with general utilities from Section 2, Section 5, Appendix C, Appendix F.1, and
Appendix H of Donghao Ying, Yunkai Zhang, Yuhao Ding, Alec Koppel, and Javad Lavaei, *Scalable
Primal-Dual Actor-Critic Method for Safe Multi-Agent RL with General Utilities*
(`arXiv:2305.17568v1`).

## Main declarations

* `Papers.arxiv_2305_17568.GlobalState`, `Papers.arxiv_2305_17568.GlobalAction`,
  `Papers.arxiv_2305_17568.SubState`, `Papers.arxiv_2305_17568.SubAction`,
  `Papers.arxiv_2305_17568.projState`, `Papers.arxiv_2305_17568.projAction`,
  `Papers.arxiv_2305_17568.spliceState`, `Papers.arxiv_2305_17568.spliceAction`:
  product state/action spaces over `Fin n` and subset projections/splicings.
* `Papers.arxiv_2305_17568.kHopNeighbors`, `Papers.arxiv_2305_17568.kHopComplement`,
  `Papers.arxiv_2305_17568.lineGraph`: $\kappa$-hop graph neighborhoods, complements, and path
  graph.
* `Papers.arxiv_2305_17568.MultiAgentCMDP`,
  `Papers.arxiv_2305_17568.MultiAgentCMDP.globalTransition`,
  `Papers.arxiv_2305_17568.LocalPolicy`, `Papers.arxiv_2305_17568.FactorizedPolicy`,
  `Papers.arxiv_2305_17568.globalPolicy`, `Papers.arxiv_2305_17568.syntheticLocalTransition`,
  `Papers.arxiv_2305_17568.syntheticCMDP`: decentralized CMDP, factorized policies, and
  synthetic line-network environment.
* `Papers.arxiv_2305_17568.marginalizeOccupancy`, `Papers.arxiv_2305_17568.globalOccupancy`,
  `Papers.arxiv_2305_17568.discountedStateOccupancy`,
  `Papers.arxiv_2305_17568.localOccupancy`, `Papers.arxiv_2305_17568.localStateOccupancy`,
  `Papers.arxiv_2305_17568.occupancyPolytope`,
  `Papers.arxiv_2305_17568.localOccupancyPolytope`,
  `Papers.arxiv_2305_17568.localOccupancySubsimplex`,
  `Papers.arxiv_2305_17568.occupancyPolytope_paper_eq_erratum_counterexample`: global/local
  occupancy measures, polytopes, sub-simplex $\mathcal{B}_i$, and 2-agent erratum counterexample.
* `Papers.arxiv_2305_17568.SafeMARLProblem`, `Papers.arxiv_2305_17568.linearUtility`,
  `Papers.arxiv_2305_17568.standardCMDP_value_eq`,
  `Papers.arxiv_2305_17568.apprenticeshipUtility`,
  `Papers.arxiv_2305_17568.feasibilityConstraintUtility`,
  `Papers.arxiv_2305_17568.entropyUtility`, `Papers.arxiv_2305_17568.l2ConstraintUtility`,
  `Papers.arxiv_2305_17568.syntheticSafeMARL`, `Papers.arxiv_2305_17568.wirelessSafeMARL`:
  decentralized safe MARL objective, constraints, Lagrangian, LP value identity, and utilities.

## Source correspondence

Corresponds to `arXiv:2305.17568v1`:
- Section 2: `GlobalState`, `GlobalAction`,
  `SubState`, `SubAction`, `kHopNeighbors`, `kHopComplement`, `MultiAgentCMDP`,
  `FactorizedPolicy`, `globalOccupancy`, `localOccupancy`, `SafeMARLProblem`,
  `SafeMARLProblem.globalObjective`, `SafeMARLProblem.constraintValue`,
  `SafeMARLProblem.lagrangian`, `SafeMARLProblem.IsFeasible`, `SafeMARLProblem.IsSaddlePoint`.
- Appendix C: `linearUtility`,
  `standardCMDP_value_eq`, `apprenticeshipUtility`, `feasibilityConstraintUtility`,
  `entropyUtility`.
- Appendix F.1 (Eq. (45)): `occupancyPolytope`,
  `convex_occupancyPolytope`, `isCompact_occupancyPolytope`, `localOccupancyPolytope`,
  `localOccupancySubsimplex`, `occupancyPolytope_paper_eq_erratum_counterexample`.
- Section 5 and Appendix H: `l2ConstraintUtility`,
  `lineGraph`, `syntheticLocalTransition`, `syntheticCMDP`, `syntheticSafeMARL`,
  `wirelessSafeMARL`.

## Formalization Notes

- In `app/appendix3.tex` (Eq. (45)), the global occupancy polytope is written with
  Bellman flow right-hand side $(1 - \gamma) \cdot \rho(s)$, whereas
  Eq. (1) (`file/2_preliminary.tex`) defines the unnormalized occupancy measure $\lambda^\pi$ of
  total mass $(1 - \gamma)^{-1}$, whose Bellman flow right-hand side is $\rho(s)$.
  `occupancyPolytope` uses the exact $\rho(s)$ Bellman flow equation, and
  `occupancyPolytope_paper_eq_erratum_counterexample` exhibits a nontrivial 2-agent binary CMDP
  with $\gamma = 1 / 2$ on which the $(1 - \gamma) \cdot \rho(s)$ identity fails for every
  factorized policy.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2305_17568

private def prodPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Fintype (F i)] (p : ∀ i, PMF (F i)) : PMF (∀ i, F i) :=
  PMF.ofFintype (fun x ↦ ∏ i, p i (x i)) <| by
    rw [← Fintype.prod_sum (fun i a ↦ p i a)]
    exact Finset.prod_eq_one fun i _ ↦ (tsum_fintype fun a ↦ p i a).symm.trans (p i).tsum_coe

@[simp]
private theorem prodPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Fintype (F i)] (p : ∀ i, PMF (F i)) (x : ∀ i, F i) :
    prodPMF p x = ∏ i, p i (x i) := rfl

section SpacesAndGraph

variable {n : ℕ}

/-- Global joint state space $\mathcal{S} = \mathcal{S}_1 \times \dots \times \mathcal{S}_n$. -/
abbrev GlobalState (S : Fin n → Type*) : Type _ := ∀ i : Fin n, S i

/-- Global joint action space $\mathcal{A} = \mathcal{A}_1 \times \dots \times \mathcal{A}_n$. -/
abbrev GlobalAction (A : Fin n → Type*) : Type _ := ∀ i : Fin n, A i

/-- Subset joint state space $\mathcal{S}_{\mathcal{N}'}$ for an agent subset $\mathcal{N}'$. -/
abbrev SubState (S : Fin n → Type*) (I : Finset (Fin n)) : Type _ := ∀ i : I, S i.1

/-- Subset joint action space $\mathcal{A}_{\mathcal{N}'}$ for an agent subset $\mathcal{N}'$. -/
abbrev SubAction (A : Fin n → Type*) (I : Finset (Fin n)) : Type _ := ∀ i : I, A i.1

/-- Restrict a global state $s$ to a subset of agents $I$. -/
def projState {S : Fin n → Type*} (I : Finset (Fin n)) (s : GlobalState S) : SubState S I :=
  fun i ↦ s i.1

/-- Definitional unfolding of `projState`. -/
theorem projState_def {S : Fin n → Type*} (I : Finset (Fin n)) (s : GlobalState S) :
    projState I s = fun i : I ↦ s i.1 := (rfl)

/-- Evaluation of `projState` at an agent in $I$. -/
@[simp]
theorem projState_apply {S : Fin n → Type*} (I : Finset (Fin n)) (s : GlobalState S) (i : I) :
    projState I s i = s i.1 := (rfl)

/-- Restrict a global action $a$ to a subset of agents $I$. -/
def projAction {A : Fin n → Type*} (I : Finset (Fin n)) (a : GlobalAction A) : SubAction A I :=
  fun i ↦ a i.1

/-- Definitional unfolding of `projAction`. -/
theorem projAction_def {A : Fin n → Type*} (I : Finset (Fin n)) (a : GlobalAction A) :
    projAction I a = fun i : I ↦ a i.1 := (rfl)

/-- Evaluation of `projAction` at an agent in $I$. -/
@[simp]
theorem projAction_apply {A : Fin n → Type*} (I : Finset (Fin n)) (a : GlobalAction A) (i : I) :
    projAction I a i = a i.1 := (rfl)

/-- Combine states $s_I$ on $I$ and $s_{I^c}$ on the complement into a global state. -/
def spliceState {S : Fin n → Type*} (I : Finset (Fin n)) (sI : SubState S I)
    (sComp : ∀ i : {j : Fin n // j ∉ I}, S i.1) : GlobalState S :=
  fun i ↦ if hi : i ∈ I then sI ⟨i, hi⟩ else sComp ⟨i, hi⟩

/-- Definitional unfolding of `spliceState`. -/
theorem spliceState_def {S : Fin n → Type*} (I : Finset (Fin n)) (sI : SubState S I)
    (sComp : ∀ i : {j : Fin n // j ∉ I}, S i.1) :
    spliceState I sI sComp = fun i ↦ if hi : i ∈ I then sI ⟨i, hi⟩ else sComp ⟨i, hi⟩ := (rfl)

/-- Evaluation of `spliceState` at an agent `i ∈ I`. -/
@[simp]
theorem spliceState_of_mem {S : Fin n → Type*} {I : Finset (Fin n)} (sI : SubState S I)
    (sComp : ∀ i : {j : Fin n // j ∉ I}, S i.1) {i : Fin n} (hi : i ∈ I) :
    spliceState I sI sComp i = sI ⟨i, hi⟩ := by
  simp [spliceState, hi]

/-- Evaluation of `spliceState` at an agent `i ∉ I`. -/
@[simp]
theorem spliceState_of_notMem {S : Fin n → Type*} {I : Finset (Fin n)} (sI : SubState S I)
    (sComp : ∀ i : {j : Fin n // j ∉ I}, S i.1) {i : Fin n} (hi : i ∉ I) :
    spliceState I sI sComp i = sComp ⟨i, hi⟩ := by
  simp [spliceState, hi]

/-- Combine actions $a_I$ on $I$ and $a_{I^c}$ on the complement into a global action. -/
def spliceAction {A : Fin n → Type*} (I : Finset (Fin n)) (aI : SubAction A I)
    (aComp : ∀ i : {j : Fin n // j ∉ I}, A i.1) : GlobalAction A :=
  fun i ↦ if hi : i ∈ I then aI ⟨i, hi⟩ else aComp ⟨i, hi⟩

/-- Definitional unfolding of `spliceAction`. -/
theorem spliceAction_def {A : Fin n → Type*} (I : Finset (Fin n)) (aI : SubAction A I)
    (aComp : ∀ i : {j : Fin n // j ∉ I}, A i.1) :
    spliceAction I aI aComp = fun i ↦ if hi : i ∈ I then aI ⟨i, hi⟩ else aComp ⟨i, hi⟩ := (rfl)

/-- Evaluation of `spliceAction` at an agent `i ∈ I`. -/
@[simp]
theorem spliceAction_of_mem {A : Fin n → Type*} {I : Finset (Fin n)} (aI : SubAction A I)
    (aComp : ∀ i : {j : Fin n // j ∉ I}, A i.1) {i : Fin n} (hi : i ∈ I) :
    spliceAction I aI aComp i = aI ⟨i, hi⟩ := by
  simp [spliceAction, hi]

/-- Evaluation of `spliceAction` at an agent `i ∉ I`. -/
@[simp]
theorem spliceAction_of_notMem {A : Fin n → Type*} {I : Finset (Fin n)} (aI : SubAction A I)
    (aComp : ∀ i : {j : Fin n // j ∉ I}, A i.1) {i : Fin n} (hi : i ∉ I) :
    spliceAction I aI aComp i = aComp ⟨i, hi⟩ := by
  simp [spliceAction, hi]

/-- Projecting `spliceState` onto $I$ recovers $s_I$. -/
@[simp]
theorem projState_spliceState {S : Fin n → Type*} (I : Finset (Fin n)) (sI : SubState S I)
    (sComp : ∀ i : {j : Fin n // j ∉ I}, S i.1) :
    projState I (spliceState I sI sComp) = sI := by
  ext ⟨i, hi⟩
  simp [hi]

/-- Splicing the $I$-projection of $s$ with its complement restriction recovers $s$. -/
@[simp]
theorem spliceState_projState {S : Fin n → Type*} (I : Finset (Fin n)) (s : GlobalState S) :
    spliceState I (projState I s) (fun i ↦ s i.1) = s := by
  ext i
  by_cases hi : i ∈ I <;> simp [hi]

/-- Projecting `spliceAction` onto $I$ recovers $a_I$. -/
@[simp]
theorem projAction_spliceAction {A : Fin n → Type*} (I : Finset (Fin n)) (aI : SubAction A I)
    (aComp : ∀ i : {j : Fin n // j ∉ I}, A i.1) :
    projAction I (spliceAction I aI aComp) = aI := by
  ext ⟨i, hi⟩
  simp [hi]

/-- Splicing the $I$-projection of $a$ with its complement restriction recovers $a$. -/
@[simp]
theorem spliceAction_projAction {A : Fin n → Type*} (I : Finset (Fin n)) (a : GlobalAction A) :
    spliceAction I (projAction I a) (fun i ↦ a i.1) = a := by
  ext i
  by_cases hi : i ∈ I <;> simp [hi]

/-- The $\kappa$-hop neighborhood
$\mathcal{N}_i^\kappa = \{j \in \mathcal{N} \mid d(i, j) \le \kappa\}$ of agent $i$ in the
communication graph $\mathcal{G}$, requiring graph reachability so disconnected vertices are
excluded. -/
def kHopNeighbors (G : SimpleGraph (Fin n)) (κ : ℕ) (i : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j ↦ G.Reachable i j ∧ G.dist i j ≤ κ)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional unfolding of `kHopNeighbors`. -/
theorem kHopNeighbors_def (G : SimpleGraph (Fin n)) (κ : ℕ) (i : Fin n) :
    kHopNeighbors G κ i =
      @Finset.filter (Fin n) (fun j ↦ G.Reachable i j ∧ G.dist i j ≤ κ)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := (rfl)

/-- The $\kappa$-hop complement
$\mathcal{N}_{-i}^\kappa = \mathcal{N} \setminus \mathcal{N}_i^\kappa$. -/
def kHopComplement (G : SimpleGraph (Fin n)) (κ : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ \ kHopNeighbors G κ i

/-- Definitional unfolding of `kHopComplement`. -/
theorem kHopComplement_def (G : SimpleGraph (Fin n)) (κ : ℕ) (i : Fin n) :
    kHopComplement G κ i = Finset.univ \ kHopNeighbors G κ i := (rfl)

/-- Membership characterization of `kHopNeighbors`. -/
@[simp] theorem mem_kHopNeighbors {G : SimpleGraph (Fin n)} {κ : ℕ} {i j : Fin n} :
    j ∈ kHopNeighbors G κ i ↔ G.Reachable i j ∧ G.dist i j ≤ κ := by
  classical
  simp [kHopNeighbors]

/-- Every agent belongs to its own $\kappa$-hop neighborhood. -/
theorem self_mem_kHopNeighbors (G : SimpleGraph (Fin n)) (κ : ℕ) (i : Fin n) :
    i ∈ kHopNeighbors G κ i := by simp

/-- The $0$-hop neighborhood of agent $i$ is the singleton $\{i\}$. -/
@[simp] theorem kHopNeighbors_zero (G : SimpleGraph (Fin n)) (i : Fin n) :
    kHopNeighbors G 0 i = {i} := by
  ext j
  simp only [mem_kHopNeighbors, Finset.mem_singleton, Nat.le_zero]
  refine ⟨fun ⟨hr, hd⟩ ↦ (hr.dist_eq_zero_iff.mp hd).symm, ?_⟩
  rintro rfl
  exact ⟨SimpleGraph.Reachable.refl j, SimpleGraph.dist_self⟩

/-- Monotonicity of $\kappa$-hop neighborhoods in the hop radius $\kappa$. -/
theorem kHopNeighbors_mono (G : SimpleGraph (Fin n)) {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) (i : Fin n) :
    kHopNeighbors G κ₁ i ⊆ kHopNeighbors G κ₂ i := by
  intro j hj
  rw [mem_kHopNeighbors] at hj ⊢
  exact ⟨hj.1, hj.2.trans hκ⟩

/-- Symmetry of $\kappa$-hop neighborhood membership in undirected graphs. -/
theorem kHopNeighbors_comm {G : SimpleGraph (Fin n)} {κ : ℕ} {i j : Fin n} :
    j ∈ kHopNeighbors G κ i ↔ i ∈ kHopNeighbors G κ j := by
  simp only [mem_kHopNeighbors, SimpleGraph.reachable_comm, G.dist_comm]

/-- Membership characterization of `kHopComplement`. -/
@[simp] theorem mem_kHopComplement {G : SimpleGraph (Fin n)} {κ : ℕ} {i j : Fin n} :
    j ∈ kHopComplement G κ i ↔ ¬(G.Reachable i j ∧ G.dist i j ≤ κ) := by
  simp [kHopComplement]

/-- Symmetry characterization of `kHopComplement` via `kHopNeighbors`. -/
theorem mem_kHopComplement_iff_not_mem_kHopNeighbors {G : SimpleGraph (Fin n)} {κ : ℕ}
    {i j : Fin n} :
    j ∈ kHopComplement G κ i ↔ i ∉ kHopNeighbors G κ j := by
  rw [mem_kHopComplement, ← mem_kHopNeighbors, kHopNeighbors_comm]

/-- Disjointness of $\mathcal{N}_i^\kappa$ and its complement $\mathcal{N}_{-i}^\kappa$. -/
theorem disjoint_kHopNeighbors_kHopComplement (G : SimpleGraph (Fin n)) (κ : ℕ) (i : Fin n) :
    Disjoint (kHopNeighbors G κ i) (kHopComplement G κ i) := by
  rw [kHopComplement]
  exact disjoint_sdiff_self_right

/-- Partition of the agent set $\mathcal{N}$ into $\mathcal{N}_i^\kappa$ and
$\mathcal{N}_{-i}^\kappa$. -/
@[simp] theorem kHopNeighbors_union_kHopComplement (G : SimpleGraph (Fin n)) (κ : ℕ) (i : Fin n) :
    kHopNeighbors G κ i ∪ kHopComplement G κ i = Finset.univ := by
  rw [kHopComplement, Finset.union_sdiff_of_subset (Finset.subset_univ _)]

/-- Every $\kappa$-hop neighborhood has positive cardinality since it contains its center. -/
theorem card_kHopNeighbors_pos (G : SimpleGraph (Fin n)) (κ : ℕ) (i : Fin n) :
    0 < (kHopNeighbors G κ i).card :=
  Finset.card_pos.mpr ⟨i, self_mem_kHopNeighbors G κ i⟩

/-- Every $\kappa$-hop neighborhood has cardinality at most $n$. -/
theorem card_kHopNeighbors_le (G : SimpleGraph (Fin n)) (κ : ℕ) (i : Fin n) :
    (kHopNeighbors G κ i).card ≤ n := by
  simpa using Finset.card_le_univ (kHopNeighbors G κ i)

/-- The $n$-agent undirected path (line) graph $1 - 2 - \dots - n$ on `Fin n`, where agents
`i` and `j` are adjacent iff `(i : ℕ) + 1 = (j : ℕ)` or `(j : ℕ) + 1 = (i : ℕ)`. -/
def lineGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Definitional unfolding of adjacency in `lineGraph`. -/
theorem lineGraph_def (n : ℕ) (i j : Fin n) :
    (lineGraph n).Adj i j = ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := (rfl)

/-- Adjacency characterization in `lineGraph`. -/
@[simp]
theorem lineGraph_adj {n : ℕ} (i j : Fin n) :
    (lineGraph n).Adj i j ↔ (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := Iff.rfl

end SpacesAndGraph

section CMDPAndOccupancy

variable {n : ℕ}
variable {S : Fin n → Type*} {A : Fin n → Type*}

/-- A decentralized Constrained Markov Decision Process over a network graph $\mathcal{G}$ on $n$
agents with product state space $\mathcal{S} = \prod_i \mathcal{S}_i$, product action space
$\mathcal{A} = \prod_i \mathcal{A}_i$, factorized local transition kernels
$\mathbb{P}_i(\cdot \mid s, a)$, initial state distribution $\rho$, and discount factor
$\gamma \in [0, 1)$. -/
structure MultiAgentCMDP (n : ℕ) (S : Fin n → Type*) (A : Fin n → Type*)
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] where
  /-- Local transition probability kernel $\mathbb{P}_i(\cdot \mid s, a)$ for agent $i$. -/
  localTransition : ∀ i : Fin n, GlobalState S → GlobalAction A → PMF (S i)
  /-- Initial global state distribution $\rho \in \Delta(\mathcal{S})$. -/
  initDist : PMF (GlobalState S)
  /-- Discount factor $\gamma \in [0, 1)$. -/
  discount : ℝ
  /-- Nonnegativity $\gamma \ge 0$. -/
  discount_nonneg : 0 ≤ discount
  /-- Contraction condition $\gamma < 1$. -/
  discount_lt_one : discount < 1
  /-- Agent communication graph $\mathcal{G} = (\mathcal{N}, \mathcal{E}_{\mathcal{G}})$. -/
  graph : SimpleGraph (Fin n)

/-- Global product transition distribution
$\mathbb{P}(s' \mid s, a) = \prod_{i \in \mathcal{N}} \mathbb{P}_i(s'_i \mid s, a)$. -/
def MultiAgentCMDP.globalTransition [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (s : GlobalState S) (a : GlobalAction A) :
    PMF (GlobalState S) :=
  prodPMF fun i ↦ mdp.localTransition i s a

/-- Definitional evaluation of `MultiAgentCMDP.globalTransition`. -/
theorem MultiAgentCMDP.globalTransition_def [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (s s' : GlobalState S) (a : GlobalAction A) :
    mdp.globalTransition s a s' = ∏ i : Fin n, mdp.localTransition i s a (s' i) := by rfl

/-- Product evaluation formula for `MultiAgentCMDP.globalTransition`. -/
@[simp]
theorem MultiAgentCMDP.globalTransition_apply [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (mdp : MultiAgentCMDP n S A) (s s' : GlobalState S) (a : GlobalAction A) :
    mdp.globalTransition s a s' = ∏ i : Fin n, mdp.localTransition i s a (s' i) := by rfl

/-- Local randomized Markov policy $\pi^i : \mathcal{S} \to \Delta(\mathcal{A}_i)$ for agent
$i$. -/
abbrev LocalPolicy (S : Fin n → Type*) (A : Fin n → Type*) (i : Fin n) : Type _ :=
  GlobalState S → PMF (A i)

/-- Factorized joint policy $\pi(a \mid s) = \prod_{i \in \mathcal{N}} \pi^i(a_i \mid s)$. -/
abbrev FactorizedPolicy (S : Fin n → Type*) (A : Fin n → Type*) : Type _ :=
  ∀ i : Fin n, LocalPolicy S A i

/-- Joint product policy distribution $\pi(\cdot \mid s) \in \Delta(\mathcal{A})$. -/
def globalPolicy [∀ i, Fintype (A i)] (π : FactorizedPolicy S A) (s : GlobalState S) :
    PMF (GlobalAction A) :=
  prodPMF fun i ↦ π i s

/-- Definitional evaluation of `globalPolicy`. -/
theorem globalPolicy_def [∀ i, Fintype (A i)] (π : FactorizedPolicy S A)
    (s : GlobalState S) (a : GlobalAction A) :
    globalPolicy π s a = ∏ i : Fin n, π i s (a i) := (rfl)

/-- Product evaluation formula for `globalPolicy`. -/
@[simp]
theorem globalPolicy_apply [∀ i, Fintype (A i)] (π : FactorizedPolicy S A)
    (s : GlobalState S) (a : GlobalAction A) :
    globalPolicy π s a = ∏ i : Fin n, π i s (a i) := (rfl)

section OccupancyMeasures

variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

/-- Marginalize a joint state-action vector
$\lambda : \mathcal{S} \times \mathcal{A} \to \mathbb{R}$ onto agent $i$'s local state-action
space $\mathcal{S}_i \times \mathcal{A}_i$ by summing over $(s_{-i}, a_{-i})$. -/
def marginalizeOccupancy (i : Fin n) (lam : GlobalState S × GlobalAction A → ℝ) :
    S i × A i → ℝ :=
  fun p ↦ ∑ sa : GlobalState S × GlobalAction A,
    @ite ℝ (sa.1 i = p.1 ∧ sa.2 i = p.2) (Classical.propDecidable _) (lam sa) 0

/-- Definitional unfolding of `marginalizeOccupancy`. -/
theorem marginalizeOccupancy_def (i : Fin n) (lam : GlobalState S × GlobalAction A → ℝ) :
    marginalizeOccupancy i lam =
      fun p ↦ ∑ sa : GlobalState S × GlobalAction A,
        @ite ℝ (sa.1 i = p.1 ∧ sa.2 i = p.2) (Classical.propDecidable _) (lam sa) 0 := (rfl)

/-- Clean `Finset.sum` evaluation formula for `marginalizeOccupancy` under `DecidableEq`. -/
theorem marginalizeOccupancy_apply_eq_sum (i : Fin n) [DecidableEq (S i)] [DecidableEq (A i)]
    (lam : GlobalState S × GlobalAction A → ℝ) (p : S i × A i) :
    marginalizeOccupancy i lam p =
      ∑ sa : GlobalState S × GlobalAction A,
        if sa.1 i = p.1 ∧ sa.2 i = p.2 then lam sa else 0 :=
  Finset.sum_congr rfl fun _ _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Marginalizing the zero vector yields zero. -/
@[simp]
theorem marginalizeOccupancy_zero (i : Fin n) :
    marginalizeOccupancy i (0 : GlobalState S × GlobalAction A → ℝ) = 0 := by
  ext p
  simp [marginalizeOccupancy]

/-- Additivity of `marginalizeOccupancy`. -/
theorem marginalizeOccupancy_add (i : Fin n)
    (lam₁ lam₂ : GlobalState S × GlobalAction A → ℝ) :
    marginalizeOccupancy i (lam₁ + lam₂) =
      marginalizeOccupancy i lam₁ + marginalizeOccupancy i lam₂ := by
  ext p
  simp only [marginalizeOccupancy, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun sa _ ↦ ?_
  split_ifs <;> simp

/-- Scalar-multiplication homogeneity of `marginalizeOccupancy`. -/
theorem marginalizeOccupancy_smul (i : Fin n) (c : ℝ)
    (lam : GlobalState S × GlobalAction A → ℝ) :
    marginalizeOccupancy i (c • lam) = c • marginalizeOccupancy i lam := by
  ext p
  simp only [marginalizeOccupancy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun sa _ ↦ ?_
  split_ifs <;> simp

/-- Subtraction preservation of `marginalizeOccupancy`. -/
theorem marginalizeOccupancy_sub (i : Fin n)
    (lam₁ lam₂ : GlobalState S × GlobalAction A → ℝ) :
    marginalizeOccupancy i (lam₁ - lam₂) =
      marginalizeOccupancy i lam₁ - marginalizeOccupancy i lam₂ := by
  ext p
  simp only [marginalizeOccupancy, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun sa _ ↦ ?_
  split_ifs <;> simp

/-- Bundled $\mathbb{R}$-linear map for `marginalizeOccupancy`. -/
def marginalizeOccupancyLinearMap (i : Fin n) :
    (GlobalState S × GlobalAction A → ℝ) →ₗ[ℝ] (S i × A i → ℝ) where
  toFun := marginalizeOccupancy i
  map_add' := marginalizeOccupancy_add i
  map_smul' := marginalizeOccupancy_smul i

/-- Evaluation of `marginalizeOccupancyLinearMap` agrees with `marginalizeOccupancy`. -/
@[simp]
theorem marginalizeOccupancyLinearMap_apply (i : Fin n)
    (lam : GlobalState S × GlobalAction A → ℝ) :
    marginalizeOccupancyLinearMap i lam = marginalizeOccupancy i lam := (rfl)

/-- `marginalizeOccupancy` preserves pointwise nonnegativity. -/
theorem marginalizeOccupancy_nonneg {lam : GlobalState S × GlobalAction A → ℝ}
    (hlam : ∀ sa, 0 ≤ lam sa) (i : Fin n) (p : S i × A i) :
    0 ≤ marginalizeOccupancy i lam p := by
  refine Finset.sum_nonneg fun sa _ ↦ ?_
  split_ifs
  · exact hlam sa
  · exact le_rfl

private theorem sum_mul_marginalizeOccupancy (i : Fin n) (r : S i × A i → ℝ)
    (lam : GlobalState S × GlobalAction A → ℝ) :
    ∑ p : S i × A i, r p * marginalizeOccupancy i lam p =
      ∑ sa : GlobalState S × GlobalAction A, r (sa.1 i, sa.2 i) * lam sa := by
  classical
  simp only [marginalizeOccupancy, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sa _ ↦ ?_
  have hsplit :
      (∑ p : S i × A i,
        r p * @ite ℝ (sa.1 i = p.1 ∧ sa.2 i = p.2) (Classical.propDecidable _) (lam sa) 0) =
      ∑ p : S i × A i, if p = (sa.1 i, sa.2 i) then r p * lam sa else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp : (sa.1 i = p.1 ∧ sa.2 i = p.2) ↔ p = (sa.1 i, sa.2 i) :=
      ⟨fun h ↦ Prod.ext h.1.symm h.2.symm,
        fun h ↦ ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩
    rw [mul_ite, mul_zero]
    exact ite_congr (propext hp) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hsplit, Finset.sum_ite_eq']
  simp

/-- Total mass preservation under `marginalizeOccupancy`:
$\sum_{(s_i, a_i)} (\mathrm{marginalizeOccupancy}_i\,\lambda)(s_i, a_i)
= \sum_{(s, a)} \lambda(s, a)$. -/
theorem sum_marginalizeOccupancy (i : Fin n) (lam : GlobalState S × GlobalAction A → ℝ) :
    ∑ p : S i × A i, marginalizeOccupancy i lam p =
      ∑ sa : GlobalState S × GlobalAction A, lam sa := by
  simpa using sum_mul_marginalizeOccupancy i (fun _ ↦ 1) lam

/-- $\ell_1$-contraction (non-expansiveness) of `marginalizeOccupancy`:
$\|\mathrm{marginalizeOccupancy}_i\,\lambda_1 - \mathrm{marginalizeOccupancy}_i\,\lambda_2\|_1
\le \|\lambda_1 - \lambda_2\|_1$. -/
theorem sum_abs_marginalizeOccupancy_sub_le (i : Fin n)
    (lam₁ lam₂ : GlobalState S × GlobalAction A → ℝ) :
    ∑ p : S i × A i, |marginalizeOccupancy i lam₁ p - marginalizeOccupancy i lam₂ p| ≤
      ∑ sa : GlobalState S × GlobalAction A, |lam₁ sa - lam₂ sa| := by
  calc
    ∑ p : S i × A i, |marginalizeOccupancy i lam₁ p - marginalizeOccupancy i lam₂ p|
        = ∑ p : S i × A i, |marginalizeOccupancy i (lam₁ - lam₂) p| := by
          simp_rw [← Pi.sub_apply (marginalizeOccupancy i lam₁), ← marginalizeOccupancy_sub]
    _ ≤ ∑ p : S i × A i, marginalizeOccupancy i (fun sa ↦ |lam₁ sa - lam₂ sa|) p := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun sa _ ↦ ?_
          split_ifs <;> simp
    _ = ∑ sa : GlobalState S × GlobalAction A, |lam₁ sa - lam₂ sa| :=
          sum_marginalizeOccupancy i (fun sa ↦ |lam₁ sa - lam₂ sa|)

/-- Global discounted state-action occupancy measure
$\lambda^\pi(s, a) = \sum_{k=0}^\infty \gamma^k \mathbb{P}(s^k = s, a^k = a \mid \pi, s^0)$,
defined via `ProbabilityTheory.policyOccupancyFlow`. -/
def globalOccupancy (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) :
    GlobalState S × GlobalAction A → ℝ :=
  ProbabilityTheory.policyOccupancyFlow mdp.globalTransition mdp.discount_nonneg
    mdp.discount_lt_one (fun s ↦ (mdp.initDist s).toReal) (globalPolicy π)

/-- Definitional unfolding of `globalOccupancy`. -/
theorem globalOccupancy_def (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) :
    globalOccupancy mdp π =
      ProbabilityTheory.policyOccupancyFlow mdp.globalTransition mdp.discount_nonneg
        mdp.discount_lt_one (fun s ↦ (mdp.initDist s).toReal) (globalPolicy π) := by rfl

/-- Pointwise evaluation formula for `globalOccupancy` at a joint state-action pair. -/
theorem globalOccupancy_apply (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (sa : GlobalState S × GlobalAction A) :
    globalOccupancy mdp π sa =
      ProbabilityTheory.stateOccupancy mdp.globalTransition mdp.discount_nonneg
        mdp.discount_lt_one (fun s ↦ (mdp.initDist s).toReal) (globalPolicy π) sa.1 *
        (globalPolicy π sa.1 sa.2).toReal := by
  rw [globalOccupancy_def mdp, ProbabilityTheory.policyOccupancyFlow_apply]

/-- Discounted global state occupancy measure
$d^\pi(s) = (1 - \gamma) \sum_{a \in \mathcal{A}} \lambda^\pi(s, a) = (1 - \gamma)\,\rho_\pi(s)$,
where $\rho_\pi$ is `ProbabilityTheory.stateOccupancy`. -/
def discountedStateOccupancy (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) :
    GlobalState S → ℝ :=
  fun s ↦ (1 - mdp.discount) *
    ProbabilityTheory.stateOccupancy mdp.globalTransition mdp.discount_nonneg
      mdp.discount_lt_one (fun s' ↦ (mdp.initDist s').toReal) (globalPolicy π) s

/-- Definitional unfolding of `discountedStateOccupancy`. -/
theorem discountedStateOccupancy_def (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (s : GlobalState S) :
    discountedStateOccupancy mdp π s =
      (1 - mdp.discount) *
        ProbabilityTheory.stateOccupancy mdp.globalTransition mdp.discount_nonneg
          mdp.discount_lt_one (fun s' ↦ (mdp.initDist s').toReal) (globalPolicy π) s := by rfl

/-- Local discounted state-action occupancy measure
$\lambda_i^\pi(s_i, a_i) = \sum_{s_{-i}, a_{-i}} \lambda^\pi(s, a)$ for agent $i$. -/
def localOccupancy (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) (i : Fin n)
    (si : S i) (ai : A i) : ℝ :=
  ∑ sa : GlobalState S × GlobalAction A,
    @ite ℝ (sa.1 i = si ∧ sa.2 i = ai) (Classical.propDecidable _) (globalOccupancy mdp π sa) 0

/-- Definitional unfolding of `localOccupancy`. -/
theorem localOccupancy_def (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) (i : Fin n)
    (si : S i) (ai : A i) :
    localOccupancy mdp π i si ai =
      ∑ sa : GlobalState S × GlobalAction A,
        @ite ℝ (sa.1 i = si ∧ sa.2 i = ai) (Classical.propDecidable _)
          (globalOccupancy mdp π sa) 0 := by rfl

/-- `localOccupancy` coincides with `marginalizeOccupancy` applied to `globalOccupancy`. -/
theorem localOccupancy_eq_marginalizeOccupancy (mdp : MultiAgentCMDP n S A)
    (π : FactorizedPolicy S A) (i : Fin n) (si : S i) (ai : A i) :
    localOccupancy mdp π i si ai = marginalizeOccupancy i (globalOccupancy mdp π) (si, ai) :=
  by rfl

/-- Clean `Finset.sum` unfolding of `localOccupancy` under `DecidableEq`. -/
theorem localOccupancy_apply_eq_sum (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) [DecidableEq (S i)] [DecidableEq (A i)] (si : S i) (ai : A i) :
    localOccupancy mdp π i si ai =
      ∑ sa : GlobalState S × GlobalAction A,
        if sa.1 i = si ∧ sa.2 i = ai then globalOccupancy mdp π sa else 0 :=
  marginalizeOccupancy_apply_eq_sum i (globalOccupancy mdp π) (si, ai)

/-- Local discounted state occupancy measure
$d_i^\pi(s_i) = (1 - \gamma) \sum_{a_i \in \mathcal{A}_i} \lambda_i^\pi(s_i, a_i)$ for agent
$i$. -/
def localStateOccupancy (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) (i : Fin n)
    (si : S i) : ℝ :=
  (1 - mdp.discount) * ∑ ai : A i, localOccupancy mdp π i si ai

/-- Definitional unfolding of `localStateOccupancy`. -/
theorem localStateOccupancy_def (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) (si : S i) :
    localStateOccupancy mdp π i si =
      (1 - mdp.discount) * ∑ ai : A i, localOccupancy mdp π i si ai := by rfl

/-- Action-marginalization identity $d^\pi(s) = (1 - \gamma) \sum_a \lambda^\pi(s, a)$. -/
theorem discountedStateOccupancy_eq_one_sub_mul_sum (mdp : MultiAgentCMDP n S A)
    (π : FactorizedPolicy S A) (s : GlobalState S) :
    discountedStateOccupancy mdp π s =
      (1 - mdp.discount) * ∑ a : GlobalAction A, globalOccupancy mdp π (s, a) := by
  simp only [discountedStateOccupancy, globalOccupancy,
    ProbabilityTheory.policyOccupancyFlow_apply, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one, mul_one]

/-- Factorization $(1 - \gamma) \lambda^\pi(s, a) = d^\pi(s)\,\pi(a \mid s)$. -/
theorem globalOccupancy_eq_discountedStateOccupancy_mul (mdp : MultiAgentCMDP n S A)
    (π : FactorizedPolicy S A) (sa : GlobalState S × GlobalAction A) :
    (1 - mdp.discount) * globalOccupancy mdp π sa =
      discountedStateOccupancy mdp π sa.1 * (globalPolicy π sa.1 sa.2).toReal := by
  simp only [globalOccupancy, discountedStateOccupancy,
    ProbabilityTheory.policyOccupancyFlow_apply]
  ring

/-- `globalOccupancy mdp π` satisfies the Bellman occupancy flow equations for `mdp`. -/
theorem isBellmanOccupancyFlow_globalOccupancy (mdp : MultiAgentCMDP n S A)
    (π : FactorizedPolicy S A) :
    ProbabilityTheory.IsBellmanOccupancyFlow mdp.globalTransition mdp.discount
      (fun s ↦ (mdp.initDist s).toReal) (globalOccupancy mdp π) :=
  ProbabilityTheory.isBellmanOccupancyFlow_policyOccupancyFlow mdp.globalTransition
    mdp.discount_nonneg mdp.discount_lt_one (fun _ ↦ ENNReal.toReal_nonneg) (globalPolicy π)

/-- Pointwise nonnegativity of `globalOccupancy`. -/
theorem globalOccupancy_nonneg (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (sa : GlobalState S × GlobalAction A) :
    0 ≤ globalOccupancy mdp π sa :=
  (isBellmanOccupancyFlow_globalOccupancy mdp π).nonneg sa

/-- Pointwise nonnegativity of `discountedStateOccupancy`. -/
theorem discountedStateOccupancy_nonneg (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (s : GlobalState S) :
    0 ≤ discountedStateOccupancy mdp π s :=
  mul_nonneg (sub_nonneg.mpr mdp.discount_lt_one.le)
    (ProbabilityTheory.stateOccupancy_nonneg mdp.globalTransition mdp.discount_nonneg
      mdp.discount_lt_one (fun _ ↦ ENNReal.toReal_nonneg) (globalPolicy π) s)

/-- Pointwise nonnegativity of `localOccupancy`. -/
theorem localOccupancy_nonneg (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) (si : S i) (ai : A i) :
    0 ≤ localOccupancy mdp π i si ai :=
  marginalizeOccupancy_nonneg (globalOccupancy_nonneg mdp π) i (si, ai)

/-- Pointwise nonnegativity of `localStateOccupancy`. -/
theorem localStateOccupancy_nonneg (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) (si : S i) :
    0 ≤ localStateOccupancy mdp π i si :=
  mul_nonneg (sub_nonneg.mpr mdp.discount_lt_one.le)
    (Finset.sum_nonneg fun ai _ ↦ localOccupancy_nonneg mdp π i si ai)

/-- The global occupancy polytope
$\Lambda = \{\lambda \ge 0 \mid \sum_a \lambda(s, a) = \rho(s) +
\gamma \sum_{s', a'} \mathbb{P}(s \mid s', a') \lambda(s', a')\}$. -/
def occupancyPolytope (mdp : MultiAgentCMDP n S A) :
    Set (GlobalState S × GlobalAction A → ℝ) :=
  {lam | ProbabilityTheory.IsBellmanOccupancyFlow mdp.globalTransition mdp.discount
    (fun s ↦ (mdp.initDist s).toReal) lam}

/-- Definitional unfolding of `occupancyPolytope`. -/
theorem occupancyPolytope_def (mdp : MultiAgentCMDP n S A) :
    occupancyPolytope mdp =
      {lam | ProbabilityTheory.IsBellmanOccupancyFlow mdp.globalTransition mdp.discount
        (fun s ↦ (mdp.initDist s).toReal) lam} := by rfl

/-- Membership characterization of `occupancyPolytope`. -/
@[simp]
theorem mem_occupancyPolytope_iff {mdp : MultiAgentCMDP n S A}
    {lam : GlobalState S × GlobalAction A → ℝ} :
    lam ∈ occupancyPolytope mdp ↔
      ProbabilityTheory.IsBellmanOccupancyFlow mdp.globalTransition mdp.discount
        (fun s ↦ (mdp.initDist s).toReal) lam := Iff.rfl

/-- Every policy's `globalOccupancy` belongs to `occupancyPolytope mdp`. -/
theorem globalOccupancy_mem_occupancyPolytope (mdp : MultiAgentCMDP n S A)
    (π : FactorizedPolicy S A) :
    globalOccupancy mdp π ∈ occupancyPolytope mdp :=
  isBellmanOccupancyFlow_globalOccupancy mdp π

/-- Every occupancy flow $\lambda \in \Lambda$ has total mass $(1 - \gamma)^{-1}$. -/
theorem sum_eq_of_mem_occupancyPolytope (mdp : MultiAgentCMDP n S A)
    {lam : GlobalState S × GlobalAction A → ℝ} (hlam : lam ∈ occupancyPolytope mdp) :
    ∑ sa : GlobalState S × GlobalAction A, lam sa = (1 - mdp.discount)⁻¹ := by
  have hsum : (1 - mdp.discount) * ∑ sa : GlobalState S × GlobalAction A, lam sa = 1 := by
    calc
      (1 - mdp.discount) * ∑ sa : GlobalState S × GlobalAction A, lam sa
        = ∑ sa : GlobalState S × GlobalAction A, lam sa -
            mdp.discount * ∑ sa : GlobalState S × GlobalAction A,
              lam sa * ∑ s' : GlobalState S, (mdp.globalTransition sa.1 sa.2 s').toReal := by
            have h1 :
                ∑ sa : GlobalState S × GlobalAction A,
                  lam sa * ∑ s' : GlobalState S, (mdp.globalTransition sa.1 sa.2 s').toReal =
                ∑ sa : GlobalState S × GlobalAction A, lam sa := by
              refine Finset.sum_congr rfl fun sa _ ↦ ?_
              rw [PMF.sum_toReal_eq_one, mul_one]
            rw [h1]
            ring
      _ = ∑ s' : GlobalState S, (∑ act : GlobalAction A, lam (s', act) -
            mdp.discount * ∑ s : GlobalState S, ∑ act : GlobalAction A,
              lam (s, act) * (mdp.globalTransition s act s').toReal) := by
            rw [Fintype.sum_prod_type, Finset.sum_sub_distrib, ← Finset.mul_sum]
            congr 2
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s' _ ↦ Fintype.sum_prod_type _
      _ = ∑ s' : GlobalState S, (mdp.initDist s').toReal :=
            Finset.sum_congr rfl fun s' _ ↦ hlam.flow_eq s'
      _ = 1 := PMF.sum_toReal_eq_one mdp.initDist
  exact eq_inv_of_mul_eq_one_right hsum

/-- Total mass of the global occupancy measure:
$\sum_{(s, a)} \lambda^\pi(s, a) = \frac{1}{1 - \gamma}$. -/
theorem sum_globalOccupancy (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) :
    ∑ sa : GlobalState S × GlobalAction A, globalOccupancy mdp π sa = (1 - mdp.discount)⁻¹ :=
  sum_eq_of_mem_occupancyPolytope mdp (globalOccupancy_mem_occupancyPolytope mdp π)

/-- Total mass of each local occupancy measure:
$\sum_{(s_i, a_i)} \lambda_i^\pi(s_i, a_i) = \frac{1}{1 - \gamma}$. -/
theorem sum_localOccupancy (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) (i : Fin n) :
    ∑ siai : S i × A i, localOccupancy mdp π i siai.1 siai.2 = (1 - mdp.discount)⁻¹ :=
  (sum_marginalizeOccupancy i (globalOccupancy mdp π)).trans (sum_globalOccupancy mdp π)

/-- Total mass of the discounted state occupancy measure: $\sum_s d^\pi(s) = 1$. -/
theorem sum_discountedStateOccupancy (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) :
    ∑ s : GlobalState S, discountedStateOccupancy mdp π s = 1 := by
  simp_rw [discountedStateOccupancy_eq_one_sub_mul_sum, ← Finset.mul_sum,
    ← Fintype.sum_prod_type, sum_globalOccupancy]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr mdp.discount_lt_one.ne')

/-- Total mass of each local discounted state occupancy measure: $\sum_{s_i} d_i^\pi(s_i) = 1$. -/
theorem sum_localStateOccupancy (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) :
    ∑ si : S i, localStateOccupancy mdp π i si = 1 := by
  simp_rw [localStateOccupancy, ← Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun siai : S i × A i ↦ localOccupancy mdp π i siai.1 siai.2),
    sum_localOccupancy]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr mdp.discount_lt_one.ne')

/-- $\ell_1$-norm of local occupancy measures: $\|\lambda_i^\pi\|_1 = \frac{1}{1 - \gamma}$. -/
theorem norm_one_localOccupancy (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) :
    ∑ si : S i, ∑ ai : A i, |localOccupancy mdp π i si ai| = (1 - mdp.discount)⁻¹ := by
  calc
    ∑ si : S i, ∑ ai : A i, |localOccupancy mdp π i si ai|
        = ∑ si : S i, ∑ ai : A i, localOccupancy mdp π i si ai := by
          refine Finset.sum_congr rfl fun si _ ↦ Finset.sum_congr rfl fun ai _ ↦ ?_
          exact abs_of_nonneg (localOccupancy_nonneg mdp π i si ai)
    _ = ∑ siai : S i × A i, localOccupancy mdp π i siai.1 siai.2 :=
          (Fintype.sum_prod_type
            (fun siai : S i × A i ↦ localOccupancy mdp π i siai.1 siai.2)).symm
    _ = (1 - mdp.discount)⁻¹ := sum_localOccupancy mdp π i

/-- Convexity of the occupancy polytope $\Lambda$. -/
theorem convex_occupancyPolytope (mdp : MultiAgentCMDP n S A) :
    Convex ℝ (occupancyPolytope mdp) := by
  intro lam₁ h₁ lam₂ h₂ a b ha hb hab
  change ProbabilityTheory.IsBellmanOccupancyFlow mdp.globalTransition mdp.discount
    (fun s ↦ (mdp.initDist s).toReal) (a • lam₁ + b • lam₂)
  rw [ProbabilityTheory.isBellmanOccupancyFlow_iff]
  refine ⟨fun sa ↦ add_nonneg (mul_nonneg ha (h₁.nonneg sa)) (mul_nonneg hb (h₂.nonneg sa)),
    fun s' ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ act : GlobalAction A, (a * lam₁ (s', act) + b * lam₂ (s', act)) -
        mdp.discount * ∑ s : GlobalState S, ∑ act : GlobalAction A,
          (a * lam₁ (s, act) + b * lam₂ (s, act)) * (mdp.globalTransition s act s').toReal
      = a * (∑ act : GlobalAction A, lam₁ (s', act) -
          mdp.discount * ∑ s : GlobalState S, ∑ act : GlobalAction A,
            lam₁ (s, act) * (mdp.globalTransition s act s').toReal) +
        b * (∑ act : GlobalAction A, lam₂ (s', act) -
          mdp.discount * ∑ s : GlobalState S, ∑ act : GlobalAction A,
            lam₂ (s, act) * (mdp.globalTransition s act s').toReal) := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
    _ = a * (mdp.initDist s').toReal + b * (mdp.initDist s').toReal := by
          rw [h₁.flow_eq s', h₂.flow_eq s']
    _ = (mdp.initDist s').toReal := by
          rw [← add_mul, hab, one_mul]

/-- Every occupancy flow $\lambda \in \Lambda$ satisfies $\|\lambda\|_1 = (1 - \gamma)^{-1}$. -/
theorem norm_one_eq_of_mem_occupancyPolytope (mdp : MultiAgentCMDP n S A)
    {lam : GlobalState S × GlobalAction A → ℝ} (hlam : lam ∈ occupancyPolytope mdp) :
    ∑ sa : GlobalState S × GlobalAction A, |lam sa| = (1 - mdp.discount)⁻¹ := by
  simp_rw [fun sa ↦ abs_of_nonneg (hlam.nonneg sa)]
  exact sum_eq_of_mem_occupancyPolytope mdp hlam

/-- Compactness of the occupancy polytope $\Lambda$. -/
theorem isCompact_occupancyPolytope (mdp : MultiAgentCMDP n S A) :
    IsCompact (occupancyPolytope mdp) := by
  have hclosed : IsClosed (occupancyPolytope mdp) := by
    have hnonneg : IsClosed {lam : GlobalState S × GlobalAction A → ℝ | ∀ sa, 0 ≤ lam sa} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun sa ↦ isClosed_le continuous_const (continuous_apply sa)
    have hflow : IsClosed {lam : GlobalState S × GlobalAction A → ℝ |
        ∀ s', ∑ act : GlobalAction A, lam (s', act) -
          mdp.discount * ∑ s : GlobalState S, ∑ act : GlobalAction A,
            lam (s, act) * (mdp.globalTransition s act s').toReal =
              (mdp.initDist s').toReal} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun s' ↦ isClosed_eq ?_ continuous_const
      fun_prop
    have heq : occupancyPolytope mdp =
        {lam | ∀ sa, 0 ≤ lam sa} ∩
        {lam | ∀ s', ∑ act : GlobalAction A, lam (s', act) -
          mdp.discount * ∑ s : GlobalState S, ∑ act : GlobalAction A,
            lam (s, act) * (mdp.globalTransition s act s').toReal =
              (mdp.initDist s').toReal} := by
      ext lam
      change ProbabilityTheory.IsBellmanOccupancyFlow mdp.globalTransition mdp.discount
          (fun s ↦ (mdp.initDist s).toReal) lam ↔ _
      rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        ProbabilityTheory.isBellmanOccupancyFlow_iff]
    rw [heq]
    exact hnonneg.inter hflow
  have hbdd : Bornology.IsBounded (occupancyPolytope mdp) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(1 - mdp.discount)⁻¹, fun lam hlam ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr mdp.discount_lt_one.le))]
    intro sa
    rw [Real.norm_eq_abs, ← norm_one_eq_of_mem_occupancyPolytope mdp hlam]
    exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (lam x)) (Finset.mem_univ sa)
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- The local occupancy sub-simplex
$\mathcal{B}_i = \{\lambda_i \in \mathbb{R}^{\mathcal{S}_i \times \mathcal{A}_i} \mid
\lambda_i \ge 0,\ \sum_{(s_i, a_i)} \lambda_i(s_i, a_i) \le (1 - \gamma)^{-1}\}$,
containing both exact local occupancy measures and truncated empirical occupancy estimators. -/
def localOccupancySubsimplex (Si Ai : Type*) [Fintype Si] [Fintype Ai] (γ : ℝ) :
    Set (Si × Ai → ℝ) :=
  {lam | (∀ p, 0 ≤ lam p) ∧ ∑ p, lam p ≤ (1 - γ)⁻¹}

/-- Definitional unfolding of `localOccupancySubsimplex`. -/
theorem localOccupancySubsimplex_def (Si Ai : Type*) [Fintype Si] [Fintype Ai] (γ : ℝ) :
    localOccupancySubsimplex Si Ai γ =
      {lam | (∀ p, 0 ≤ lam p) ∧ ∑ p, lam p ≤ (1 - γ)⁻¹} := (rfl)

/-- Membership characterization of `localOccupancySubsimplex`. -/
@[simp]
theorem mem_localOccupancySubsimplex_iff {Si Ai : Type*} [Fintype Si] [Fintype Ai] {γ : ℝ}
    {lam : Si × Ai → ℝ} :
    lam ∈ localOccupancySubsimplex Si Ai γ ↔ (∀ p, 0 ≤ lam p) ∧ ∑ p, lam p ≤ (1 - γ)⁻¹ :=
  Iff.rfl

/-- For $\gamma < 1$, the zero vector belongs to `localOccupancySubsimplex`. -/
theorem zero_mem_localOccupancySubsimplex {Si Ai : Type*} [Fintype Si] [Fintype Ai] {γ : ℝ}
    (hγ : γ < 1) :
    (0 : Si × Ai → ℝ) ∈ localOccupancySubsimplex Si Ai γ :=
  ⟨fun _ ↦ le_rfl, by simpa using inv_nonneg.mpr (sub_nonneg.mpr hγ.le)⟩

/-- Convexity of `localOccupancySubsimplex`. -/
theorem convex_localOccupancySubsimplex (Si Ai : Type*) [Fintype Si] [Fintype Ai] (γ : ℝ) :
    Convex ℝ (localOccupancySubsimplex Si Ai γ) := by
  rintro lam₁ ⟨h₁₀, h₁s⟩ lam₂ ⟨h₂₀, h₂s⟩ a b ha hb hab
  refine ⟨fun p ↦ add_nonneg (mul_nonneg ha (h₁₀ p)) (mul_nonneg hb (h₂₀ p)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    a * ∑ p, lam₁ p + b * ∑ p, lam₂ p
        ≤ a * (1 - γ)⁻¹ + b * (1 - γ)⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left h₁s ha) (mul_le_mul_of_nonneg_left h₂s hb)
    _ = (1 - γ)⁻¹ := by rw [← add_mul, hab, one_mul]

/-- Compactness of `localOccupancySubsimplex` for $\gamma < 1$. -/
theorem isCompact_localOccupancySubsimplex {Si Ai : Type*} [Fintype Si] [Fintype Ai] {γ : ℝ}
    (hγ : γ < 1) :
    IsCompact (localOccupancySubsimplex Si Ai γ) := by
  have hclosed : IsClosed (localOccupancySubsimplex Si Ai γ) := by
    have hnonneg : IsClosed {lam : Si × Ai → ℝ | ∀ p, 0 ≤ lam p} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)
    have hsum : IsClosed {lam : Si × Ai → ℝ | ∑ p, lam p ≤ (1 - γ)⁻¹} :=
      isClosed_le (by fun_prop) continuous_const
    exact hnonneg.inter hsum
  have hbdd : Bornology.IsBounded (localOccupancySubsimplex Si Ai γ) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(1 - γ)⁻¹, fun lam hlam ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hγ.le))]
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (hlam.1 p)]
    exact (Finset.single_le_sum (fun q _ ↦ hlam.1 q) (Finset.mem_univ p)).trans hlam.2
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Squared $\ell_2$-norm bound on `localOccupancySubsimplex` for $\gamma < 1$:
$\sum_{(s_i, a_i)} \lambda_i(s_i, a_i)^2 \le (1 - \gamma)^{-2}$. -/
theorem sum_sq_le_of_mem_localOccupancySubsimplex {Si Ai : Type*} [Fintype Si] [Fintype Ai]
    {γ : ℝ} (hγ : γ < 1) {lam : Si × Ai → ℝ} (hlam : lam ∈ localOccupancySubsimplex Si Ai γ) :
    ∑ p : Si × Ai, (lam p) ^ 2 ≤ (1 - γ)⁻¹ ^ 2 := by
  calc
    ∑ p : Si × Ai, (lam p) ^ 2 ≤ (∑ p : Si × Ai, lam p) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun p _ ↦ hlam.1 p
    _ ≤ (1 - γ)⁻¹ ^ 2 := by
      simpa only [sq] using mul_le_mul hlam.2 hlam.2
        (Finset.sum_nonneg fun p _ ↦ hlam.1 p) (inv_nonneg.mpr (sub_nonneg.mpr hγ.le))

/-- Agent $i$'s local occupancy polytope $\Lambda_i$, defined as the image of `occupancyPolytope`
under `marginalizeOccupancy i`. -/
def localOccupancyPolytope (mdp : MultiAgentCMDP n S A) (i : Fin n) :
    Set (S i × A i → ℝ) :=
  marginalizeOccupancy i '' occupancyPolytope mdp

/-- Definitional unfolding of `localOccupancyPolytope`. -/
theorem localOccupancyPolytope_def (mdp : MultiAgentCMDP n S A) (i : Fin n) :
    localOccupancyPolytope mdp i = marginalizeOccupancy i '' occupancyPolytope mdp := by rfl

/-- Membership characterization of `localOccupancyPolytope`. -/
@[simp]
theorem mem_localOccupancyPolytope_iff {mdp : MultiAgentCMDP n S A} {i : Fin n}
    {lamI : S i × A i → ℝ} :
    lamI ∈ localOccupancyPolytope mdp i ↔
      ∃ lam ∈ occupancyPolytope mdp, marginalizeOccupancy i lam = lamI := Iff.rfl

/-- Every factorized policy's local occupancy vector belongs to `localOccupancyPolytope`. -/
theorem localOccupancy_mem_localOccupancyPolytope (mdp : MultiAgentCMDP n S A)
    (π : FactorizedPolicy S A) (i : Fin n) :
    (fun p ↦ localOccupancy mdp π i p.1 p.2) ∈ localOccupancyPolytope mdp i :=
  ⟨globalOccupancy mdp π, globalOccupancy_mem_occupancyPolytope mdp π, rfl⟩

/-- `localOccupancyPolytope` is contained in `localOccupancySubsimplex`. -/
theorem localOccupancyPolytope_subset_localOccupancySubsimplex (mdp : MultiAgentCMDP n S A)
    (i : Fin n) :
    localOccupancyPolytope mdp i ⊆ localOccupancySubsimplex (S i) (A i) mdp.discount := by
  rintro _ ⟨lam, hlam, rfl⟩
  exact ⟨marginalizeOccupancy_nonneg hlam.nonneg i,
    (sum_marginalizeOccupancy i lam).trans_le (sum_eq_of_mem_occupancyPolytope mdp hlam).le⟩

/-- Convexity of `localOccupancyPolytope`. -/
theorem convex_localOccupancyPolytope (mdp : MultiAgentCMDP n S A) (i : Fin n) :
    Convex ℝ (localOccupancyPolytope mdp i) :=
  (convex_occupancyPolytope mdp).linear_image (marginalizeOccupancyLinearMap i)

/-- Compactness of `localOccupancyPolytope`. -/
theorem isCompact_localOccupancyPolytope (mdp : MultiAgentCMDP n S A) (i : Fin n) :
    IsCompact (localOccupancyPolytope mdp i) := by
  refine (isCompact_occupancyPolytope mdp).image ?_
  refine continuous_pi fun p ↦ ?_
  classical
  have hsum : ∀ t : Finset (GlobalState S × GlobalAction A),
      Continuous fun lam : GlobalState S × GlobalAction A → ℝ ↦
        ∑ sa ∈ t, @ite ℝ (sa.1 i = p.1 ∧ sa.2 i = p.2)
          (Classical.propDecidable _) (lam sa) 0 := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert sa t hsa ih =>
      simp_rw [Finset.sum_insert hsa]
      refine Continuous.add ?_ ih
      split_ifs
      · exact continuous_apply sa
      · exact continuous_const
  exact hsum Finset.univ

/-- Every factorized policy's local occupancy vector belongs to `localOccupancySubsimplex`. -/
theorem localOccupancy_mem_localOccupancySubsimplex (mdp : MultiAgentCMDP n S A)
    (π : FactorizedPolicy S A) (i : Fin n) :
    (fun p ↦ localOccupancy mdp π i p.1 p.2) ∈
      localOccupancySubsimplex (S i) (A i) mdp.discount :=
  localOccupancyPolytope_subset_localOccupancySubsimplex mdp i
    (localOccupancy_mem_localOccupancyPolytope mdp π i)

/-- Squared $\ell_2$-norm bound on local occupancy measures:
$\|\lambda_i^\pi\|_2^2 \le \frac{1}{(1 - \gamma)^2}$. -/
theorem norm_two_sq_localOccupancy (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) :
    ∑ si : S i, ∑ ai : A i, (localOccupancy mdp π i si ai) ^ 2 ≤ (1 - mdp.discount)⁻¹ ^ 2 := by
  rw [← Fintype.sum_prod_type (fun p : S i × A i ↦ (localOccupancy mdp π i p.1 p.2) ^ 2)]
  exact sum_sq_le_of_mem_localOccupancySubsimplex mdp.discount_lt_one
    (localOccupancy_mem_localOccupancySubsimplex mdp π i)

end OccupancyMeasures

section SyntheticEnvironmentAndErratum

private def fin2BernoulliPMF (p : ℝ≥0∞) (hp : p ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun x : Fin 2 ↦ if x = 1 then p else 1 - p) <| by
    rw [Fin.sum_univ_two]
    simp [tsub_add_cancel_of_le hp]

@[simp]
private theorem fin2BernoulliPMF_apply_one (p : ℝ≥0∞) (hp : p ≤ 1) :
    fin2BernoulliPMF p hp 1 = p := rfl

@[simp]
private theorem fin2BernoulliPMF_apply_zero (p : ℝ≥0∞) (hp : p ≤ 1) :
    fin2BernoulliPMF p hp 0 = 1 - p := rfl

private def syntheticOneProb (n : ℕ) (i : Fin n)
    (s : GlobalState (fun _ : Fin n ↦ Fin 2))
    (a : GlobalAction (fun _ : Fin n ↦ Fin 2)) : ℝ≥0∞ :=
  if hi : (i : ℕ) + 1 < n then
    if (i : ℕ) = 0 then
      if s ⟨(i : ℕ) + 1, hi⟩ = 1 then 1 else 0
    else if a i = 1 ∧ s ⟨(i : ℕ) + 1, hi⟩ = 1 then 1
    else if a i = 1 ∧ s ⟨(i : ℕ) + 1, hi⟩ = 0 then 4 / 5
    else 0
  else
    if a i = 1 then 1 else 0

private theorem syntheticOneProb_le_one (n : ℕ) (i : Fin n)
    (s : GlobalState (fun _ : Fin n ↦ Fin 2))
    (a : GlobalAction (fun _ : Fin n ↦ Fin 2)) :
    syntheticOneProb n i s a ≤ 1 := by
  dsimp [syntheticOneProb]
  split_ifs
  · exact le_rfl
  · exact zero_le
  · exact le_rfl
  · exact ENNReal.div_le_of_le_mul (by norm_num)
  · exact zero_le
  · exact le_rfl
  · exact zero_le

/-- Binary local transition kernel $\mathbb{P}_i(\cdot \mid s, a)$ for the $n$-agent synthetic
line-network environment:
- when $n \ge 2$, agent $0$ transitions to $1$ iff $s_1 = 1$ (when $n = 1$, iff $a_0 = 1$);
- agent $n - 1$ transitions to $1$ iff $a_{n - 1} = 1$;
- each interior agent $0 < i < n - 1$ transitions to $1$ with probability $1$ if
  $a_i = 1 \wedge s_{i + 1} = 1$, $4 / 5$ if $a_i = 1 \wedge s_{i + 1} = 0$, and $0$ otherwise. -/
def syntheticLocalTransition (n : ℕ) (i : Fin n)
    (s : GlobalState (fun _ : Fin n ↦ Fin 2))
    (a : GlobalAction (fun _ : Fin n ↦ Fin 2)) : PMF (Fin 2) :=
  fin2BernoulliPMF (syntheticOneProb n i s a) (syntheticOneProb_le_one n i s a)

/-- Definitional evaluation of `syntheticLocalTransition` at state `1`. -/
theorem syntheticLocalTransition_def (n : ℕ) (i : Fin n)
    (s : GlobalState (fun _ : Fin n ↦ Fin 2))
    (a : GlobalAction (fun _ : Fin n ↦ Fin 2)) :
    syntheticLocalTransition n i s a 1 =
      if hi : (i : ℕ) + 1 < n then
        if (i : ℕ) = 0 then
          if s ⟨(i : ℕ) + 1, hi⟩ = 1 then 1 else 0
        else if a i = 1 ∧ s ⟨(i : ℕ) + 1, hi⟩ = 1 then 1
        else if a i = 1 ∧ s ⟨(i : ℕ) + 1, hi⟩ = 0 then 4 / 5
        else 0
      else
        if a i = 1 then 1 else 0 := (rfl)

/-- Evaluation of `syntheticLocalTransition` at state `0` as $1 - \mathbb{P}_i(1 \mid s, a)$. -/
@[simp]
theorem syntheticLocalTransition_apply_zero (n : ℕ) (i : Fin n)
    (s : GlobalState (fun _ : Fin n ↦ Fin 2))
    (a : GlobalAction (fun _ : Fin n ↦ Fin 2)) :
    syntheticLocalTransition n i s a 0 = 1 - syntheticLocalTransition n i s a 1 := (rfl)

/-- Transition probability to state `1` for agent `0` when $n \ge 2$. -/
@[simp]
theorem syntheticLocalTransition_first_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (s : GlobalState (fun _ : Fin n ↦ Fin 2))
    (a : GlobalAction (fun _ : Fin n ↦ Fin 2)) :
    syntheticLocalTransition n ⟨0, by omega⟩ s a 1 =
      if s ⟨1, by omega⟩ = 1 then 1 else 0 := by
  have hi : (0 : ℕ) + 1 < n := by omega
  simp [syntheticLocalTransition_def, hi]

/-- Transition probability to state `1` for the last agent $n - 1$. -/
@[simp]
theorem syntheticLocalTransition_last {n : ℕ} (hn : 0 < n)
    (s : GlobalState (fun _ : Fin n ↦ Fin 2))
    (a : GlobalAction (fun _ : Fin n ↦ Fin 2)) :
    syntheticLocalTransition n ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ s a 1 =
      if a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 1 then 1 else 0 := by
  have hnot : ¬(n - 1 + 1 < n) := by omega
  simp [syntheticLocalTransition_def, hnot]

/-- Transition probability to state `1` for an interior agent $0 < i < n - 1$. -/
@[simp]
theorem syntheticLocalTransition_interior {n : ℕ} (i : Fin n) (hi0 : 0 < (i : ℕ))
    (hi1 : (i : ℕ) + 1 < n) (s : GlobalState (fun _ : Fin n ↦ Fin 2))
    (a : GlobalAction (fun _ : Fin n ↦ Fin 2)) :
    syntheticLocalTransition n i s a 1 =
      if a i = 1 ∧ s ⟨(i : ℕ) + 1, hi1⟩ = 1 then 1
      else if a i = 1 ∧ s ⟨(i : ℕ) + 1, hi1⟩ = 0 then 4 / 5
      else 0 := by
  simp [syntheticLocalTransition_def, hi1, hi0.ne']

/-- The $n$-agent synthetic line-network Constrained Markov Decision Process over binary local
state and action spaces $\mathcal{S}_i = \mathcal{A}_i = \{0, 1\}$, equipped with
`syntheticLocalTransition`, initial state distribution `initDist`, discount factor
$\gamma \in [0, 1)$, and path communication graph `lineGraph n`. -/
def syntheticCMDP (n : ℕ) (initDist : PMF (GlobalState (fun _ : Fin n ↦ Fin 2)))
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    MultiAgentCMDP n (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  localTransition := syntheticLocalTransition n
  initDist := initDist
  discount := γ
  discount_nonneg := hγ₀
  discount_lt_one := hγ₁
  graph := lineGraph n

/-- Definitional unfolding of `syntheticCMDP`. -/
theorem syntheticCMDP_def (n : ℕ) (initDist : PMF (GlobalState (fun _ : Fin n ↦ Fin 2)))
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    syntheticCMDP n initDist γ hγ₀ hγ₁ =
      { localTransition := syntheticLocalTransition n
        initDist := initDist
        discount := γ
        discount_nonneg := hγ₀
        discount_lt_one := hγ₁
        graph := lineGraph n } := (rfl)

/-- Local transition projection of `syntheticCMDP`. -/
@[simp]
theorem syntheticCMDP_localTransition (n : ℕ)
    (initDist : PMF (GlobalState (fun _ : Fin n ↦ Fin 2)))
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (syntheticCMDP n initDist γ hγ₀ hγ₁).localTransition = syntheticLocalTransition n := (rfl)

/-- Initial distribution projection of `syntheticCMDP`. -/
@[simp]
theorem syntheticCMDP_initDist (n : ℕ)
    (initDist : PMF (GlobalState (fun _ : Fin n ↦ Fin 2)))
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (syntheticCMDP n initDist γ hγ₀ hγ₁).initDist = initDist := (rfl)

/-- Discount factor projection of `syntheticCMDP`. -/
@[simp]
theorem syntheticCMDP_discount (n : ℕ)
    (initDist : PMF (GlobalState (fun _ : Fin n ↦ Fin 2)))
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (syntheticCMDP n initDist γ hγ₀ hγ₁).discount = γ := (rfl)

/-- Graph projection of `syntheticCMDP`. -/
@[simp]
theorem syntheticCMDP_graph (n : ℕ)
    (initDist : PMF (GlobalState (fun _ : Fin n ↦ Fin 2)))
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (syntheticCMDP n initDist γ hγ₀ hγ₁).graph = lineGraph n := (rfl)

/-- Nontrivial 2-agent binary CMDP counterexample showing that for unnormalized occupancy
measures of total mass $(1 - \gamma)^{-1}$, the Bellman flow equation with right-hand side
$(1 - \gamma) \cdot \rho(s)$ fails for every factorized policy when $\gamma = 1 / 2$. -/
theorem occupancyPolytope_paper_eq_erratum_counterexample :
    ∃ (S : Fin 2 → Type) (A : Fin 2 → Type)
      (_ : ∀ i, Fintype (S i)) (_ : ∀ i, Nontrivial (S i)) (_ : ∀ i, DecidableEq (S i))
      (_ : ∀ i, Fintype (A i)) (_ : ∀ i, Nontrivial (A i)) (_ : ∀ i, DecidableEq (A i))
      (_ : Nontrivial (GlobalState S)) (_ : Nontrivial (GlobalAction A))
      (mdp : MultiAgentCMDP 2 S A),
      mdp.discount = 1 / 2 ∧
      ∀ π : FactorizedPolicy S A, ∃ s : GlobalState S,
        ∑ act : GlobalAction A, globalOccupancy mdp π (s, act) ≠
          (1 - mdp.discount) * (mdp.initDist s).toReal +
            mdp.discount * ∑ s' : GlobalState S, ∑ act : GlobalAction A,
              (mdp.globalTransition s' act s).toReal * globalOccupancy mdp π (s', act) := by
  let S : Fin 2 → Type := fun _ ↦ Fin 2
  let A : Fin 2 → Type := fun _ ↦ Fin 2
  have hS : Nontrivial (GlobalState S) :=
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h 0)⟩
  have hA : Nontrivial (GlobalAction A) :=
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h 0)⟩
  let s0 : GlobalState S := fun _ ↦ 0
  let mdp : MultiAgentCMDP 2 S A :=
    syntheticCMDP 2 (PMF.pure s0) (1 / 2) (by norm_num) (by norm_num)
  refine ⟨S, A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hS, hA, mdp, rfl, fun π ↦ ⟨s0, ?_⟩⟩
  have hflow := (isBellmanOccupancyFlow_globalOccupancy mdp π).flow_eq s0
  have hinit : (mdp.initDist s0).toReal = 1 := by
    simp [mdp]
  have hdisc : mdp.discount = 1 / 2 := rfl
  have hcomm :
      ∑ s' : GlobalState S, ∑ act : GlobalAction A,
        globalOccupancy mdp π (s', act) * (mdp.globalTransition s' act s0).toReal =
      ∑ s' : GlobalState S, ∑ act : GlobalAction A,
        (mdp.globalTransition s' act s0).toReal * globalOccupancy mdp π (s', act) :=
    Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun act _ ↦ mul_comm _ _
  intro heq
  rw [hcomm, hdisc, hinit] at hflow
  rw [hdisc, hinit] at heq
  linarith

end SyntheticEnvironmentAndErratum

end CMDPAndOccupancy

section GeneralUtilityProblem

/-- Decentralized Safe Multi-Agent RL problem with general utilities:
$$\max_{\theta} F(\theta) \coloneqq \frac{1}{n} \sum_{i} f_i(\lambda_i^{\pi_\theta})
\quad \text{s.t.} \quad G_i(\theta) \coloneqq g_i(\lambda_i^{\pi_\theta}) \ge 0.$$ -/
structure SafeMARLProblem (n : ℕ) (S : Fin n → Type*) (A : Fin n → Type*) where
  /-- Local objective utility
  $f_i : \mathbb{R}^{\mathcal{S}_i \times \mathcal{A}_i} \to \mathbb{R}$. -/
  f : ∀ i : Fin n, (S i × A i → ℝ) → ℝ
  /-- Local safety constraint utility
  $g_i : \mathbb{R}^{\mathcal{S}_i \times \mathcal{A}_i} \to \mathbb{R}$. -/
  g : ∀ i : Fin n, (S i × A i → ℝ) → ℝ

section ProblemSemantics

variable {n : ℕ}
variable {S : Fin n → Type*} {A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

/-- Global objective $F(\pi) = \frac{1}{n} \sum_{i=1}^n f_i(\lambda_i^\pi)$. -/
def SafeMARLProblem.globalObjective (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : FactorizedPolicy S A) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, prob.f i (fun p ↦ localOccupancy mdp π i p.1 p.2)

/-- Definitional unfolding of `SafeMARLProblem.globalObjective`. -/
theorem SafeMARLProblem.globalObjective_def (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : FactorizedPolicy S A) :
    prob.globalObjective mdp π =
      (1 / (n : ℝ)) * ∑ i : Fin n, prob.f i (fun p ↦ localOccupancy mdp π i p.1 p.2) := by rfl

/-- Expression of `SafeMARLProblem.globalObjective` via `marginalizeOccupancy`. -/
theorem SafeMARLProblem.globalObjective_eq_sum_marginalizeOccupancy (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : FactorizedPolicy S A) :
    prob.globalObjective mdp π =
      (1 / (n : ℝ)) * ∑ i : Fin n, prob.f i (marginalizeOccupancy i (globalOccupancy mdp π)) :=
  by rfl

/-- Local constraint value $G_i(\pi) = g_i(\lambda_i^\pi)$. -/
def SafeMARLProblem.constraintValue (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : FactorizedPolicy S A) (i : Fin n) : ℝ :=
  prob.g i (fun p ↦ localOccupancy mdp π i p.1 p.2)

/-- Definitional unfolding of `SafeMARLProblem.constraintValue`. -/
theorem SafeMARLProblem.constraintValue_def (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : FactorizedPolicy S A) (i : Fin n) :
    prob.constraintValue mdp π i = prob.g i (fun p ↦ localOccupancy mdp π i p.1 p.2) := by rfl

/-- Expression of `SafeMARLProblem.constraintValue` via `marginalizeOccupancy`. -/
theorem SafeMARLProblem.constraintValue_eq_marginalizeOccupancy (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : FactorizedPolicy S A) (i : Fin n) :
    prob.constraintValue mdp π i =
      prob.g i (marginalizeOccupancy i (globalOccupancy mdp π)) := by rfl

/-- Lagrangian function
$\mathcal{L}(\pi, \mu) = F(\pi) + \frac{1}{n} \sum_{i=1}^n \mu_i G_i(\pi)$. -/
def SafeMARLProblem.lagrangian (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : FactorizedPolicy S A) (μ : Fin n → ℝ) : ℝ :=
  prob.globalObjective mdp π + (1 / (n : ℝ)) * ∑ i : Fin n, μ i * prob.constraintValue mdp π i

/-- Definitional unfolding of `SafeMARLProblem.lagrangian`. -/
theorem SafeMARLProblem.lagrangian_def (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : FactorizedPolicy S A) (μ : Fin n → ℝ) :
    prob.lagrangian mdp π μ =
      prob.globalObjective mdp π +
        (1 / (n : ℝ)) * ∑ i : Fin n, μ i * prob.constraintValue mdp π i := by rfl

/-- Per-agent average decomposition of the Lagrangian:
$\mathcal{L}(\pi, \mu) = \frac{1}{n} \sum_{i=1}^n
[f_i(\lambda_i^\pi) + \mu_i g_i(\lambda_i^\pi)]$. -/
theorem SafeMARLProblem.lagrangian_eq_avg (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : FactorizedPolicy S A) (μ : Fin n → ℝ) :
    prob.lagrangian mdp π μ =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        (prob.f i (fun p ↦ localOccupancy mdp π i p.1 p.2) +
          μ i * prob.constraintValue mdp π i) := by
  simp only [SafeMARLProblem.lagrangian_def mdp prob,
    SafeMARLProblem.globalObjective_def mdp prob, SafeMARLProblem.constraintValue,
    ← mul_add, ← Finset.sum_add_distrib]

/-- Primal feasibility predicate $G_i(\pi) \ge 0$ for all $i \in \mathcal{N}$. -/
def SafeMARLProblem.IsFeasible (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : FactorizedPolicy S A) : Prop :=
  ∀ i : Fin n, 0 ≤ prob.constraintValue mdp π i

/-- Definitional unfolding of `SafeMARLProblem.IsFeasible`. -/
theorem SafeMARLProblem.isFeasible_def (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : FactorizedPolicy S A) :
    prob.IsFeasible mdp π = ∀ i : Fin n, 0 ≤ prob.constraintValue mdp π i := by rfl

/-- Characterization of `SafeMARLProblem.IsFeasible`. -/
@[simp] theorem SafeMARLProblem.isFeasible_iff {mdp : MultiAgentCMDP n S A}
    {prob : SafeMARLProblem n S A} {π : FactorizedPolicy S A} :
    prob.IsFeasible mdp π ↔ ∀ i : Fin n, 0 ≤ prob.constraintValue mdp π i := Iff.rfl

/-- Maximin saddle-point condition over parameter space $\Theta$ and dual domain
$\mathcal{U} = [0, \overline{\mu}]^n$. -/
def SafeMARLProblem.IsSaddlePoint {Θ : Type*} (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : Θ → FactorizedPolicy S A)
    (ThetaSet : Set Θ) (μMax : ℝ) (θstar : Θ) (μstar : Fin n → ℝ) : Prop :=
  θstar ∈ ThetaSet ∧ (∀ i, μstar i ∈ Set.Icc 0 μMax) ∧
    (∀ θ ∈ ThetaSet, prob.lagrangian mdp (π θ) μstar ≤ prob.lagrangian mdp (π θstar) μstar) ∧
    (∀ μ, (∀ i, μ i ∈ Set.Icc 0 μMax) →
      prob.lagrangian mdp (π θstar) μstar ≤ prob.lagrangian mdp (π θstar) μ)

/-- Definitional unfolding of `SafeMARLProblem.IsSaddlePoint`. -/
theorem SafeMARLProblem.isSaddlePoint_def {Θ : Type*} (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : Θ → FactorizedPolicy S A)
    (ThetaSet : Set Θ) (μMax : ℝ) (θstar : Θ) (μstar : Fin n → ℝ) :
    prob.IsSaddlePoint mdp π ThetaSet μMax θstar μstar =
      (θstar ∈ ThetaSet ∧ (∀ i, μstar i ∈ Set.Icc 0 μMax) ∧
        (∀ θ ∈ ThetaSet,
          prob.lagrangian mdp (π θ) μstar ≤ prob.lagrangian mdp (π θstar) μstar) ∧
        (∀ μ, (∀ i, μ i ∈ Set.Icc 0 μMax) →
          prob.lagrangian mdp (π θstar) μstar ≤ prob.lagrangian mdp (π θstar) μ)) := by rfl

/-- Characterization of `SafeMARLProblem.IsSaddlePoint`. -/
@[simp] theorem SafeMARLProblem.isSaddlePoint_iff {Θ : Type*} {mdp : MultiAgentCMDP n S A}
    {prob : SafeMARLProblem n S A} {π : Θ → FactorizedPolicy S A}
    {ThetaSet : Set Θ} {μMax : ℝ} {θstar : Θ} {μstar : Fin n → ℝ} :
    prob.IsSaddlePoint mdp π ThetaSet μMax θstar μstar ↔
      θstar ∈ ThetaSet ∧ (∀ i, μstar i ∈ Set.Icc 0 μMax) ∧
        (∀ θ ∈ ThetaSet,
          prob.lagrangian mdp (π θ) μstar ≤ prob.lagrangian mdp (π θstar) μstar) ∧
        (∀ μ, (∀ i, μ i ∈ Set.Icc 0 μMax) →
          prob.lagrangian mdp (π θstar) μstar ≤ prob.lagrangian mdp (π θstar) μ) := Iff.rfl

end ProblemSemantics

/-- Linear reward utility $u(\lambda_i) = \langle r_i, \lambda_i \rangle$ for standard CMDPs. -/
def linearUtility {Si Ai : Type*} [Fintype Si] [Fintype Ai]
    (r : Si × Ai → ℝ) (lam : Si × Ai → ℝ) : ℝ :=
  ∑ p : Si × Ai, r p * lam p

/-- Definitional unfolding of `linearUtility`. -/
theorem linearUtility_def {Si Ai : Type*} [Fintype Si] [Fintype Ai] (r : Si × Ai → ℝ) :
    linearUtility r = fun lam ↦ ∑ p : Si × Ai, r p * lam p := (rfl)

/-- Evaluation formula for `linearUtility`. -/
@[simp] theorem linearUtility_apply {Si Ai : Type*} [Fintype Si] [Fintype Ai]
    (r : Si × Ai → ℝ) (lam : Si × Ai → ℝ) :
    linearUtility r lam = ∑ p : Si × Ai, r p * lam p := (rfl)

/-- Bellman value and local-occupancy inner-product identity: when local reward
$r_i : \mathcal{S}_i \times \mathcal{A}_i \to \mathbb{R}$ is lifted to
$(s, a) \mapsto r_i(s_i, a_i)$, the inner product $\langle r_i, \lambda_i^\pi \rangle$ equals the
discounted cumulative reward value $\mathbb{E}_{s^0 \sim \rho}[V^\pi(\tilde{r}_i; s^0)]$. -/
theorem standardCMDP_value_eq {n : ℕ} {S A : Fin n → Type*} [∀ i, Fintype (S i)]
    [∀ i, Fintype (A i)] (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) (r : S i × A i → ℝ) :
    linearUtility r (fun p ↦ localOccupancy mdp π i p.1 p.2) =
      ∑ s0 : GlobalState S, (mdp.initDist s0).toReal *
        ProbabilityTheory.randPolicyValue mdp.globalTransition
          (fun s a ↦ r (s i, a i)) mdp.discount_nonneg mdp.discount_lt_one
          (globalPolicy π) s0 := by
  rw [← ProbabilityTheory.sum_policyOccupancyFlow_mul_reward mdp.globalTransition
    (fun s a ↦ r (s i, a i)) mdp.discount_nonneg mdp.discount_lt_one
    (fun s ↦ (mdp.initDist s).toReal) (globalPolicy π)]
  rw [linearUtility_apply]
  change ∑ p : S i × A i, r p * marginalizeOccupancy i (globalOccupancy mdp π) p = _
  rw [sum_mul_marginalizeOccupancy, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- Apprenticeship learning utility $f(\lambda) = -\frac{1}{2}\|\lambda - \lambda_e\|_2^2$. -/
def apprenticeshipUtility {ι : Type*} [Fintype ι] (lamE lam : ι → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ x : ι, (lam x - lamE x) ^ 2

/-- Definitional unfolding of `apprenticeshipUtility`. -/
theorem apprenticeshipUtility_def {ι : Type*} [Fintype ι] (lamE : ι → ℝ) :
    apprenticeshipUtility lamE = fun lam ↦ -(1 / 2 : ℝ) * ∑ x : ι, (lam x - lamE x) ^ 2 := (rfl)

/-- Evaluation formula for `apprenticeshipUtility`. -/
@[simp] theorem apprenticeshipUtility_apply {ι : Type*} [Fintype ι] (lamE lam : ι → ℝ) :
    apprenticeshipUtility lamE lam = -(1 / 2 : ℝ) * ∑ x : ι, (lam x - lamE x) ^ 2 := (rfl)

/-- Feasibility-constrained squared-distance utility
$d_0^2 - \|\lambda - \lambda_{\mathrm{target}}\|_2^2$. -/
def feasibilityConstraintUtility {ι : Type*} [Fintype ι] (d0Sq : ℝ) (lamTarget lam : ι → ℝ) : ℝ :=
  d0Sq - ∑ x : ι, (lam x - lamTarget x) ^ 2

/-- Definitional unfolding of `feasibilityConstraintUtility`. -/
theorem feasibilityConstraintUtility_def {ι : Type*} [Fintype ι] (d0Sq : ℝ)
    (lamTarget : ι → ℝ) :
    feasibilityConstraintUtility d0Sq lamTarget =
      fun lam ↦ d0Sq - ∑ x : ι, (lam x - lamTarget x) ^ 2 := (rfl)

/-- Evaluation formula for `feasibilityConstraintUtility`. -/
@[simp] theorem feasibilityConstraintUtility_apply {ι : Type*} [Fintype ι] (d0Sq : ℝ)
    (lamTarget lam : ι → ℝ) :
    feasibilityConstraintUtility d0Sq lamTarget lam =
      d0Sq - ∑ x : ι, (lam x - lamTarget x) ^ 2 := (rfl)

/-- Discounted state-occupancy entropy constraint utility
$\mathrm{Entropy}(\lambda_i) - c = -\sum_{s_i} d_i(s_i) \log d_i(s_i) - c$, where
$d_i(s_i) = (1 - \gamma) \sum_{a_i} \lambda_i(s_i, a_i)$. -/
def entropyUtility {Si Ai : Type*} [Fintype Si] [Fintype Ai]
    (gamma cThreshold : ℝ) (lam : Si × Ai → ℝ) : ℝ :=
  -(∑ si : Si,
      let di := (1 - gamma) * ∑ ai : Ai, lam (si, ai)
      di * Real.log di) - cThreshold

/-- Definitional unfolding of `entropyUtility`. -/
theorem entropyUtility_def {Si Ai : Type*} [Fintype Si] [Fintype Ai] (gamma cThreshold : ℝ) :
    entropyUtility (Si := Si) (Ai := Ai) gamma cThreshold =
      fun lam ↦ -(∑ si : Si,
        let di := (1 - gamma) * ∑ ai : Ai, lam (si, ai)
        di * Real.log di) - cThreshold := (rfl)

/-- Evaluation formula for `entropyUtility`. -/
@[simp] theorem entropyUtility_apply {Si Ai : Type*} [Fintype Si] [Fintype Ai]
    (gamma cThreshold : ℝ) (lam : Si × Ai → ℝ) :
    entropyUtility gamma cThreshold lam =
      -(∑ si : Si,
        let di := (1 - gamma) * ∑ ai : Ai, lam (si, ai)
        di * Real.log di) - cThreshold := (rfl)

/-- Action-marginalized $\ell_2$-norm constraint utility
$\left\|\sum_{s_i \in \mathcal{S}_i} \lambda_i(s_i, \cdot)\right\|_2^2 - c$. -/
def l2ConstraintUtility {Si Ai : Type*} [Fintype Si] [Fintype Ai]
    (cThreshold : ℝ) (lam : Si × Ai → ℝ) : ℝ :=
  (∑ ai : Ai, (∑ si : Si, lam (si, ai)) ^ 2) - cThreshold

/-- Definitional unfolding of `l2ConstraintUtility`. -/
theorem l2ConstraintUtility_def {Si Ai : Type*} [Fintype Si] [Fintype Ai] (cThreshold : ℝ) :
    l2ConstraintUtility (Si := Si) (Ai := Ai) cThreshold =
      fun lam ↦ (∑ ai : Ai, (∑ si : Si, lam (si, ai)) ^ 2) - cThreshold := (rfl)

/-- Evaluation formula for `l2ConstraintUtility`. -/
@[simp] theorem l2ConstraintUtility_apply {Si Ai : Type*} [Fintype Si] [Fintype Ai]
    (cThreshold : ℝ) (lam : Si × Ai → ℝ) :
    l2ConstraintUtility cThreshold lam =
      (∑ ai : Ai, (∑ si : Si, lam (si, ai)) ^ 2) - cThreshold := (rfl)

/-- Synthetic line-network safe MARL problem with state-dependent binary rewards ($r_0(1) = 1$
and $r_i(1) = 1 / 10$ for $i \ne 0$) and per-agent state-occupancy entropy constraints. -/
def syntheticSafeMARL (n : ℕ) (gamma entropyThreshold : ℝ) :
    SafeMARLProblem n (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  f := fun i ↦
    let r : Fin 2 × Fin 2 → ℝ := fun sa ↦ if sa.1 = 1 then (if i.1 = 0 then 1 else 1 / 10) else 0
    linearUtility r
  g := fun _ ↦ entropyUtility gamma entropyThreshold

/-- Definitional unfolding of `syntheticSafeMARL`. -/
theorem syntheticSafeMARL_def (n : ℕ) (gamma entropyThreshold : ℝ) :
    syntheticSafeMARL n gamma entropyThreshold =
      { f := fun i ↦ linearUtility
          (fun sa : Fin 2 × Fin 2 ↦ if sa.1 = 1 then (if i.1 = 0 then 1 else 1 / 10) else 0)
        g := fun _ ↦ entropyUtility gamma entropyThreshold } := (rfl)

/-- Objective utility projection of `syntheticSafeMARL`. -/
@[simp] theorem syntheticSafeMARL_f (n : ℕ) (gamma entropyThreshold : ℝ) (i : Fin n) :
    (syntheticSafeMARL n gamma entropyThreshold).f i =
      linearUtility
        (fun sa : Fin 2 × Fin 2 ↦ if sa.1 = 1 then (if i.1 = 0 then 1 else 1 / 10) else 0) :=
  (rfl)

/-- Safety constraint utility projection of `syntheticSafeMARL`. -/
@[simp] theorem syntheticSafeMARL_g (n : ℕ) (gamma entropyThreshold : ℝ) (i : Fin n) :
    (syntheticSafeMARL n gamma entropyThreshold).g i =
      entropyUtility gamma entropyThreshold := (rfl)

/-- Wireless access control safe MARL problem maximizing average cumulative reward subject to
normalized action-marginalized $\ell_2$ predictability constraints
$\frac{(1 - \gamma)^2}{2} \left\|\sum_{s_i \in \mathcal{S}_i} \lambda_i(s_i, \cdot)\right\|_2^2
\ge c$. -/
def wirelessSafeMARL (n : ℕ) {S A : Fin n → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (r : ∀ i : Fin n, S i × A i → ℝ) (gamma cThreshold : ℝ) :
    SafeMARLProblem n S A where
  f := fun i ↦ linearUtility (r i)
  g := fun i lam ↦
    ((1 - gamma) ^ 2 / 2) * (∑ ai : A i, (∑ si : S i, lam (si, ai)) ^ 2) - cThreshold

/-- Definitional unfolding of `wirelessSafeMARL`. -/
theorem wirelessSafeMARL_def (n : ℕ) {S A : Fin n → Type*} [∀ i, Fintype (S i)]
    [∀ i, Fintype (A i)] (r : ∀ i : Fin n, S i × A i → ℝ) (gamma cThreshold : ℝ) :
    wirelessSafeMARL n r gamma cThreshold =
      { f := fun i ↦ linearUtility (r i)
        g := fun i lam ↦
          ((1 - gamma) ^ 2 / 2) * (∑ ai : A i, (∑ si : S i, lam (si, ai)) ^ 2) -
            cThreshold } := (rfl)

/-- Objective utility projection of `wirelessSafeMARL`. -/
@[simp] theorem wirelessSafeMARL_f (n : ℕ) {S A : Fin n → Type*} [∀ i, Fintype (S i)]
    [∀ i, Fintype (A i)] (r : ∀ i : Fin n, S i × A i → ℝ) (gamma cThreshold : ℝ) (i : Fin n) :
    (wirelessSafeMARL n r gamma cThreshold).f i = linearUtility (r i) := (rfl)

/-- Safety constraint utility projection of `wirelessSafeMARL`. -/
@[simp] theorem wirelessSafeMARL_g (n : ℕ) {S A : Fin n → Type*} [∀ i, Fintype (S i)]
    [∀ i, Fintype (A i)] (r : ∀ i : Fin n, S i × A i → ℝ) (gamma cThreshold : ℝ) (i : Fin n)
    (lam : S i × A i → ℝ) :
    (wirelessSafeMARL n r gamma cThreshold).g i lam =
      ((1 - gamma) ^ 2 / 2) * (∑ ai : A i, (∑ si : S i, lam (si, ai)) ^ 2) - cThreshold := (rfl)

end GeneralUtilityProblem

attribute [nolint defsWithUnderscore] FactorizedPolicy GlobalAction GlobalState LocalPolicy
  MultiAgentCMDP.discount MultiAgentCMDP.globalTransition MultiAgentCMDP.graph
  MultiAgentCMDP.initDist MultiAgentCMDP.localTransition SafeMARLProblem.IsFeasible
  SafeMARLProblem.IsSaddlePoint SafeMARLProblem.constraintValue SafeMARLProblem.f
  SafeMARLProblem.g SafeMARLProblem.globalObjective SafeMARLProblem.lagrangian SubAction SubState
  apprenticeshipUtility discountedStateOccupancy entropyUtility feasibilityConstraintUtility
  globalOccupancy globalPolicy kHopComplement kHopNeighbors l2ConstraintUtility lineGraph
  linearUtility localOccupancy localOccupancyPolytope localOccupancySubsimplex
  localStateOccupancy marginalizeOccupancy marginalizeOccupancyLinearMap occupancyPolytope
  projAction projState spliceAction spliceState syntheticCMDP syntheticLocalTransition
  syntheticSafeMARL wirelessSafeMARL

end Papers.arxiv_2305_17568
