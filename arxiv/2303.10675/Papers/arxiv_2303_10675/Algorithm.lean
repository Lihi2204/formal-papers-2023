module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaus Vertovec, Kostas Margellos, "State
   Aggregation for Distributed Value Iteration in Dynamic Programming", arXiv:2303.10675 (v3),
   https://arxiv.org/abs/2303.10675v3, DOI: https://doi.org/10.1109/LCSYS.2023.3285655. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10675.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Distributed Value Iteration Algorithm, Communication Networks, and Aggregated Bellman Operator

Formalization of Algorithm 1 (Distributed Value Iteration, including threshold-gated transmission
with bounded intercommunication fallback), Algorithm 2 (`Agent-Update` with in-place Gauss-Seidel
local Bellman sweep), Assumption 1 (periodic communication network connectivity), and the global
aggregated Bellman operator $\widehat{T}$ from Sections II-B and III of Vertovec and Margellos
(`arXiv:2303.10675v3`).

## Main declarations

- `Papers.arxiv_2303_10675.gaussSeidelUpdate`,
  `Papers.arxiv_2303_10675.agentUpdate`: Algorithm 2 (`Agent-Update`), performing an in-place
  Gauss-Seidel sweep of `syncLocalBellmanOp` over an ordering of $I_\ell$ followed by
  disaggregation-weighted aggregation $r_{\ell,\ell}^{k+1}$.
- `Papers.arxiv_2303_10675.windowEdges`, `Papers.arxiv_2303_10675.PeriodicConnectivity`:
  Assumption 1 (`Connectivity and Communication`), requiring $(V, \bigcup_{i=k}^{k+B} E(i))$ to
  contain every distinct directed pair $(m, \ell)$ ($m \neq \ell$) for every iteration $k \ge 0$.
- `Papers.arxiv_2303_10675.DistVIState`, `Papers.arxiv_2303_10675.zeroDistVIState`,
  `Papers.arxiv_2303_10675.distVIStep`, `Papers.arxiv_2303_10675.distVIRun`:
  core Algorithm 1 (`Distributed value iteration`), evolving local value functions $V_\ell^k$ and
  aggregate estimates $r_\ell^k$ over time-varying directed communication graphs.
- `Papers.arxiv_2303_10675.DistVIThresholdState`,
  `Papers.arxiv_2303_10675.zeroDistVIThresholdState`,
  `Papers.arxiv_2303_10675.thresholdBroadcastEdges`,
  `Papers.arxiv_2303_10675.thresholdDistVIStep`,
  `Papers.arxiv_2303_10675.thresholdDistVIRun`, `Papers.arxiv_2303_10675.thresholdComm`,
  `Papers.arxiv_2303_10675.thresholdDistVIRun_core_eq`,
  `Papers.arxiv_2303_10675.periodicConnectivity_thresholdComm`: threshold-gated Algorithm 1 with
  bounded intercommunication fallback (`main.tex:136`), reduction of its core state to `distVIRun`,
  and preservation of periodic connectivity with window $2B$.
- `Papers.arxiv_2303_10675.literalBroadcastEdges`,
  `Papers.arxiv_2303_10675.literalBroadcastEdges_eq_of_pos`,
  `Papers.arxiv_2303_10675.literalThresholdStep`,
  `Papers.arxiv_2303_10675.literalThresholdRun`: literal Step 11 pseudocode (`main.tex:159`)
  and proof that its fallback disjunct collapses for all $B \ge 1$.
- `Papers.arxiv_2303_10675.aggBellmanOp`, `Papers.arxiv_2303_10675.aggFixedValue`,
  `Papers.arxiv_2303_10675.aggFixedConsensus`: global aggregated Bellman operator $\widehat{T}$,
  its supremum-norm contraction property, unique fixed point $V^*$, and consensus aggregate
  vector $\bar{r}$.

## Source correspondence

Corresponds to `main.tex`:
- Assumption 1 (`\label{ass:Network}`, `main.tex:123-125`):
  `windowEdges`, `PeriodicConnectivity`, `periodicConnectivity_iff`,
  `periodicConnectivity_zero_iff`.
- Algorithm 1 (`\label{alg:AgentComms}`, `main.tex:136, 146-175`):
  `DistVIState`, `zeroDistVIState`, `distVIStep`, `distVIRun`, `DistVIThresholdState`,
  `zeroDistVIThresholdState`, `thresholdBroadcastEdges`, `thresholdDistVIStep`,
  `thresholdDistVIRun`, `thresholdComm`, `thresholdDistVIRun_core_eq`,
  `periodicConnectivity_thresholdComm`, `literalBroadcastEdges`,
  `literalBroadcastEdges_eq_of_pos`, `literalThresholdStep`, `literalThresholdRun`.
- Algorithm 2 (`\label{alg:AgentUpdate}`, `main.tex:178-192`):
  `gaussSeidelUpdate`, `agentUpdate`.
- Aggregated Bellman operator (`main.tex:314-337`):
  `aggBellmanOp`, `contractingWith_aggBellmanOp`, `aggFixedValue`, `aggFixedConsensus`.

## Formalization notes

- Step 11 of Algorithm 1 (`main.tex:159`) writes $(\ell, m) \notin \bigcup_{i=k-B+1}^k E(i)$ inside
  the branch for $m \in N_\ell(k)$ ($(\ell, m) \in E(k)$), which is vacuously false for all
  $B \ge 1$ since $k \in [k - B + 1, k]$ (`literalBroadcastEdges_eq_of_pos`). Following the prose
  specification (`main.tex:136`), `thresholdDistVIStep` tracks consecutive silent iterations per
  directed link (`silentSteps`), restoring `PeriodicConnectivity (2 * B)` for `thresholdComm`
  (`periodicConnectivity_thresholdComm`). See `Papers/arxiv_2303_10675/README.md`
  (`## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2303_10675

open scoped BigOperators ENNReal NNReal Topology

/-! ### Algorithm 2: Gauss-Seidel Local Sweep and `Agent-Update` -/

section AgentUpdateDefs
variable {X L : Type*} {U : X → Type*} [Fintype X] [Fintype L] [DecidableEq L]
  [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (M : MultiAgentMDP X L U)

/-- In-place Gauss-Seidel sweep updating `v` sequentially along `order : List X` using
`syncLocalBellmanOp M ℓ · r_ℓ`. -/
def gaussSeidelUpdate [DecidableEq X] (ℓ : L) (order : List X) (v : X → ℝ) (r_ℓ : L → ℝ) :
    X → ℝ :=
  order.foldl (fun w i ↦ Function.update w i (syncLocalBellmanOp M ℓ w r_ℓ i)) v

/-- Definitional unfolding of `gaussSeidelUpdate`. -/
lemma gaussSeidelUpdate_def [DecidableEq X] (ℓ : L) (order : List X) (v : X → ℝ) (r_ℓ : L → ℝ) :
    gaussSeidelUpdate M ℓ order v r_ℓ =
      order.foldl (fun w i ↦ Function.update w i (syncLocalBellmanOp M ℓ w r_ℓ i)) v := (rfl)

/-- Empty sweep leaves `v` unchanged. -/
@[simp] lemma gaussSeidelUpdate_nil [DecidableEq X] (ℓ : L) (v : X → ℝ) (r_ℓ : L → ℝ) :
    gaussSeidelUpdate M ℓ [] v r_ℓ = v := (rfl)

/-- Cons step of `gaussSeidelUpdate`. -/
@[simp] lemma gaussSeidelUpdate_cons [DecidableEq X] (ℓ : L) (i : X) (order : List X)
    (v : X → ℝ) (r_ℓ : L → ℝ) :
    gaussSeidelUpdate M ℓ (i :: order) v r_ℓ =
      gaussSeidelUpdate M ℓ order (Function.update v i (syncLocalBellmanOp M ℓ v r_ℓ i)) r_ℓ :=
  (rfl)

/-- States not appearing in `order` are unchanged by `gaussSeidelUpdate`. -/
lemma gaussSeidelUpdate_apply_of_notMem [DecidableEq X] (ℓ : L) {order : List X} (v : X → ℝ)
    (r_ℓ : L → ℝ) {j : X} (hj : j ∉ order) :
    gaussSeidelUpdate M ℓ order v r_ℓ j = v j := by
  induction order generalizing v with
  | nil => rfl
  | cons i rest ih =>
    rw [gaussSeidelUpdate_cons, ih _ (List.not_mem_of_not_mem_cons hj)]
    exact Function.update_of_ne (List.ne_of_not_mem_cons hj) _ _

/-- Canonical list ordering of agent `ℓ`'s cluster $I_\ell$. -/
def defaultClusterOrder (ℓ : L) : List X :=
  (clusterStates M.cluster ℓ).toList

/-- `defaultClusterOrder M ℓ` contains no duplicate states. -/
lemma nodup_defaultClusterOrder (ℓ : L) : (defaultClusterOrder M ℓ).Nodup :=
  Finset.nodup_toList _

/-- Every state in $I_\ell$ appears in `defaultClusterOrder M ℓ`. -/
lemma mem_defaultClusterOrder_iff (ℓ : L) (i : X) :
    i ∈ defaultClusterOrder M ℓ ↔ i ∈ clusterStates M.cluster ℓ :=
  Finset.mem_toList

/-- Algorithm 2 (`Agent-Update`): updates agent `ℓ`'s local value function via Gauss-Seidel value
iteration over `order` and computes the updated local aggregate
$r_{\ell,\ell}^{k+1} = \sum_{j \in I_\ell} d_{\ell j} V_\ell^{k+1}(j)$. -/
def agentUpdate [DecidableEq X] (ℓ : L) (order : List X) (v : X → ℝ) (r_ℓ : L → ℝ) :
    (X → ℝ) × ℝ :=
  let vNext := gaussSeidelUpdate M ℓ order v r_ℓ
  (vNext, ∑ j : X, M.d ℓ j * vNext j)

/-- Definitional unfolding of `agentUpdate`. -/
lemma agentUpdate_def [DecidableEq X] (ℓ : L) (order : List X) (v : X → ℝ) (r_ℓ : L → ℝ) :
    agentUpdate M ℓ order v r_ℓ =
      (gaussSeidelUpdate M ℓ order v r_ℓ,
        ∑ j : X, M.d ℓ j * gaussSeidelUpdate M ℓ order v r_ℓ j) := (rfl)

/-- First component of `agentUpdate` is `gaussSeidelUpdate`. -/
@[simp] lemma fst_agentUpdate [DecidableEq X] (ℓ : L) (order : List X) (v : X → ℝ) (r_ℓ : L → ℝ) :
    (agentUpdate M ℓ order v r_ℓ).1 = gaussSeidelUpdate M ℓ order v r_ℓ := (rfl)

/-- Second component of `agentUpdate` is the disaggregation-weighted aggregate. -/
@[simp] lemma snd_agentUpdate [DecidableEq X] (ℓ : L) (order : List X) (v : X → ℝ) (r_ℓ : L → ℝ) :
    (agentUpdate M ℓ order v r_ℓ).2 =
      ∑ j : X, M.d ℓ j * gaussSeidelUpdate M ℓ order v r_ℓ j := (rfl)

end AgentUpdateDefs

/-! ### Communication Graph and Assumption 1 (`ass:Network`) -/

section NetworkConnectivity
variable {L : Type*}

/-- Out-neighbors $N_\ell(k) = \{m \in L \mid (\ell, m) \in E(k)\}$ at iteration $k$. -/
def outNeighbors (E : ℕ → Set (L × L)) (k : ℕ) (ℓ : L) : Set L :=
  {m : L | (ℓ, m) ∈ E k}

/-- Union of directed communication edges $E_B(k) = \bigcup_{t = k}^{k + B} E(t)$ over a window of
length $B + 1$. -/
def windowEdges (E : ℕ → Set (L × L)) (B k : ℕ) : Set (L × L) :=
  ⋃ t ∈ Finset.Icc k (k + B), E t

/-- Definitional unfolding of `windowEdges`. -/
lemma windowEdges_def (E : ℕ → Set (L × L)) (B k : ℕ) :
    windowEdges E B k = ⋃ t ∈ Finset.Icc k (k + B), E t := (rfl)

/-- Assumption 1 (`Connectivity and Communication`): there is a uniform window parameter $B \in
\mathbb{N}$ such that every distinct directed pair $(m, \ell)$ ($m \neq \ell$) appears in
$E_B(k) = \bigcup_{t=k}^{k+B} E(t)$ for every iteration $k \ge 0$. -/
def PeriodicConnectivity (B : ℕ) (E : ℕ → Set (L × L)) : Prop :=
  ∀ (k : ℕ) (m ℓ : L), m ≠ ℓ → (m, ℓ) ∈ windowEdges E B k

/-- Definitional unfolding of `PeriodicConnectivity`. -/
lemma periodicConnectivity_def (B : ℕ) (E : ℕ → Set (L × L)) :
    PeriodicConnectivity B E =
      ∀ (k : ℕ) (m ℓ : L), m ≠ ℓ → (m, ℓ) ∈ windowEdges E B k := (rfl)

/-- Characterization of `PeriodicConnectivity B E` via existence of a communication step
$t \in [k, k + B]$ carrying $(m, \ell)$ for each $m \neq \ell$. -/
@[simp, grind =] lemma periodicConnectivity_iff {B : ℕ} {E : ℕ → Set (L × L)} :
    PeriodicConnectivity B E ↔
      ∀ (k : ℕ) (m ℓ : L), m ≠ ℓ → ∃ t ∈ Finset.Icc k (k + B), (m, ℓ) ∈ E t := by
  simp [PeriodicConnectivity, windowEdges]

/-- For $B = 0$, `PeriodicConnectivity 0 E` means all-to-all off-diagonal directed connectivity at
every iteration $k$. -/
lemma periodicConnectivity_zero_iff {E : ℕ → Set (L × L)} :
    PeriodicConnectivity 0 E ↔ ∀ (k : ℕ) (m ℓ : L), m ≠ ℓ → (m, ℓ) ∈ E k := by
  simp [periodicConnectivity_iff]

end NetworkConnectivity

/-! ### Algorithm 1: Distributed Value Iteration -/

section DistributedVIState
variable {X L : Type*}

/-- Joint state of Algorithm 1 at iteration $k$, storing each agent `ℓ`'s local value function
`V ℓ : X → ℝ` and aggregate estimate vector `r ℓ : L → ℝ`. -/
@[ext] structure DistVIState (X L : Type*) where
  /-- Local value function $V_\ell^k$ maintained by each agent $\ell$. -/
  V : L → X → ℝ
  /-- Aggregate vector estimate $r_\ell^k = (r_{\ell,1}^k, \dots, r_{\ell,q}^k)$ maintained by
  agent $\ell$. -/
  r : L → L → ℝ

/-- Zero initialization $V_\ell^0 = 0$ and $r_\ell^0 = 0$ from Algorithm 1, Steps 2–4. -/
def zeroDistVIState : DistVIState X L where
  V := fun _ _ ↦ 0
  r := fun _ _ ↦ 0

/-- Augmented state of threshold-gated Algorithm 1 (`main.tex:136`) at iteration $k$, extending
`DistVIState X L` with the previously broadcast self-aggregates `rPrev` and per-link silent step
counters `silentSteps`. -/
@[ext] structure DistVIThresholdState (X L : Type*) where
  /-- Core value and aggregate table state $(V^k, r^k)$. -/
  core : DistVIState X L
  /-- Previously broadcast self-aggregate $r_{\ell,\ell}^{\mathrm{prev}}$ for each agent $\ell$.
  -/
  rPrev : L → ℝ
  /-- Consecutive iterations elapsed since directed pair $(m, \ell)$ last transmitted. -/
  silentSteps : L → L → ℕ

/-- Zero initialization for threshold-gated Algorithm 1 with `core := zeroDistVIState`,
`rPrev := fun _ ↦ 0`, and `silentSteps := fun _ _ ↦ 0`. -/
def zeroDistVIThresholdState : DistVIThresholdState X L where
  core := zeroDistVIState
  rPrev := fun _ ↦ 0
  silentSteps := fun _ _ ↦ 0

/-- Core component of `zeroDistVIThresholdState` is `zeroDistVIState`. -/
@[simp] lemma zeroDistVIThresholdState_core :
    (zeroDistVIThresholdState : DistVIThresholdState X L).core = zeroDistVIState := (rfl)

/-- Previously broadcast self-aggregate in `zeroDistVIThresholdState` is `0`. -/
@[simp] lemma zeroDistVIThresholdState_rPrev (ℓ : L) :
    (zeroDistVIThresholdState : DistVIThresholdState X L).rPrev ℓ = 0 := (rfl)

/-- Silent-step counter in `zeroDistVIThresholdState` is `0`. -/
@[simp] lemma zeroDistVIThresholdState_silentSteps (m ℓ : L) :
    (zeroDistVIThresholdState : DistVIThresholdState X L).silentSteps m ℓ = 0 := (rfl)

/-- Transmitted directed edge set at iteration $k$ for threshold-gated Algorithm 1 with bounded
intercommunication fallback (`main.tex:136`): $(m, \ell) \in E(k)$ transmits when either
$|r_{m,m}^{k+1} - r_{m,m}^{\mathrm{prev}}| > C_{\mathrm{threshold}}$ or $(m, \ell)$ has been
silent for at least $B$ iterations. -/
def thresholdBroadcastEdges (E : ℕ → Set (L × L)) (B : ℕ) (cThresh : ℝ)
    (rSelf : L → ℝ) (s : DistVIThresholdState X L) (k : ℕ) : Set (L × L) :=
  {p | p ∈ E k ∧ (cThresh < |rSelf p.1 - s.rPrev p.1| ∨ B ≤ s.silentSteps p.1 p.2)}

/-- Definitional unfolding of `thresholdBroadcastEdges`. -/
lemma thresholdBroadcastEdges_def (E : ℕ → Set (L × L)) (B : ℕ) (cThresh : ℝ)
    (rSelf : L → ℝ) (s : DistVIThresholdState X L) (k : ℕ) :
    thresholdBroadcastEdges E B cThresh rSelf s k =
      {p | p ∈ E k ∧ (cThresh < |rSelf p.1 - s.rPrev p.1| ∨ B ≤ s.silentSteps p.1 p.2)} :=
  (rfl)

/-- Membership characterization for `thresholdBroadcastEdges`. -/
@[simp, grind =] lemma mem_thresholdBroadcastEdges {E : ℕ → Set (L × L)} {B : ℕ} {cThresh : ℝ}
    {rSelf : L → ℝ} {s : DistVIThresholdState X L} {k : ℕ} {p : L × L} :
    p ∈ thresholdBroadcastEdges E B cThresh rSelf s k ↔
      p ∈ E k ∧ (cThresh < |rSelf p.1 - s.rPrev p.1| ∨ B ≤ s.silentSteps p.1 p.2) :=
  Iff.rfl

/-- Literal broadcast edge set from Algorithm 1, Step 11 (`main.tex:159`), checking whether
`p ∈ E k` satisfies either `|rSelf p.1 - rPrev p.1| > cThresh` or
`p ∉ ⋃ i ∈ Finset.Icc (k + 1 - B) k, E i`. Because `k ∈ Finset.Icc (k + 1 - B) k` whenever
`B ≥ 1`, the fallback disjunct is vacuous for all `B ≥ 1`
(`literalBroadcastEdges_eq_of_pos`). -/
def literalBroadcastEdges (E : ℕ → Set (L × L)) (B : ℕ) (cThresh : ℝ)
    (rSelf rPrev : L → ℝ) (k : ℕ) : Set (L × L) :=
  {p | p ∈ E k ∧
    (cThresh < |rSelf p.1 - rPrev p.1| ∨ p ∉ ⋃ i ∈ Finset.Icc (k + 1 - B) k, E i)}

/-- Definitional unfolding of `literalBroadcastEdges`. -/
lemma literalBroadcastEdges_def (E : ℕ → Set (L × L)) (B : ℕ) (cThresh : ℝ)
    (rSelf rPrev : L → ℝ) (k : ℕ) :
    literalBroadcastEdges E B cThresh rSelf rPrev k =
      {p | p ∈ E k ∧
        (cThresh < |rSelf p.1 - rPrev p.1| ∨ p ∉ ⋃ i ∈ Finset.Icc (k + 1 - B) k, E i)} :=
  (rfl)

/-- Membership characterization for `literalBroadcastEdges`. -/
lemma mem_literalBroadcastEdges {E : ℕ → Set (L × L)} {B : ℕ} {cThresh : ℝ}
    {rSelf rPrev : L → ℝ} {k : ℕ} {p : L × L} :
    p ∈ literalBroadcastEdges E B cThresh rSelf rPrev k ↔
      p ∈ E k ∧ (cThresh < |rSelf p.1 - rPrev p.1| ∨
        p ∉ ⋃ i ∈ Finset.Icc (k + 1 - B) k, E i) :=
  Iff.rfl

/-- For every $B \ge 1$, the fallback disjunct $p \notin \bigcup_{i = k + 1 - B}^k E(i)$ in
`literalBroadcastEdges` is vacuously false for $p \in E(k)$ because $k \in [k + 1 - B, k]$, so
`literalBroadcastEdges` reduces purely to threshold-exceeding edges. -/
theorem literalBroadcastEdges_eq_of_pos {E : ℕ → Set (L × L)} {B : ℕ} {cThresh : ℝ}
    {rSelf rPrev : L → ℝ} {k : ℕ} (hB : 1 ≤ B) :
    literalBroadcastEdges E B cThresh rSelf rPrev k =
      {p | p ∈ E k ∧ cThresh < |rSelf p.1 - rPrev p.1|} := by
  ext p
  simp only [literalBroadcastEdges, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc,
    exists_prop, not_exists, not_and]
  constructor
  · rintro ⟨hp, hlt | hnot⟩
    · exact ⟨hp, hlt⟩
    · exact False.elim (hnot k ⟨by omega, le_rfl⟩ hp)
  · rintro ⟨hp, hlt⟩
    exact ⟨hp, Or.inl hlt⟩

end DistributedVIState

section DistributedVI
variable {X L : Type*} {U : X → Type*} [Fintype X] [Fintype L] [DecidableEq X] [DecidableEq L]
  [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (M : MultiAgentMDP X L U)

/-- One iteration of Algorithm 1 (`Distributed value iteration`) with local sweep orders `orders`
and active communication links `comm k`. -/
def distVIStep (orders : L → List X) (comm : ℕ → Set (L × L)) (k : ℕ)
    (s : DistVIState X L) : DistVIState X L where
  V := fun ℓ ↦ (agentUpdate M ℓ (orders ℓ) (s.V ℓ) (s.r ℓ)).1
  r := fun ℓ m ↦ by
    classical
    exact if m = ℓ then (agentUpdate M ℓ (orders ℓ) (s.V ℓ) (s.r ℓ)).2
      else if (m, ℓ) ∈ comm k then (agentUpdate M m (orders m) (s.V m) (s.r m)).2
      else s.r ℓ m

/-- Definitional unfolding of `distVIStep`. -/
lemma distVIStep_def (orders : L → List X) (comm : ℕ → Set (L × L)) (k : ℕ)
    (s : DistVIState X L) :
    distVIStep M orders comm k s =
      { V := fun ℓ ↦ (agentUpdate M ℓ (orders ℓ) (s.V ℓ) (s.r ℓ)).1
        r := fun ℓ m ↦ by
          classical
          exact if m = ℓ then (agentUpdate M ℓ (orders ℓ) (s.V ℓ) (s.r ℓ)).2
            else if (m, ℓ) ∈ comm k then (agentUpdate M m (orders m) (s.V m) (s.r m)).2
            else s.r ℓ m } := (rfl)

/-- Local value update formula under `distVIStep`. -/
@[simp] lemma distVIStep_V (orders : L → List X) (comm : ℕ → Set (L × L)) (k : ℕ)
    (s : DistVIState X L) (ℓ : L) :
    (distVIStep M orders comm k s).V ℓ = gaussSeidelUpdate M ℓ (orders ℓ) (s.V ℓ) (s.r ℓ) := (rfl)

/-- Self-aggregate update formula $r_{\ell,\ell}^{k+1} = \sum_{j \in I_\ell} d_{\ell j}
V_\ell^{k+1}(j)$ under `distVIStep`. -/
@[simp] lemma distVIStep_r_self (orders : L → List X) (comm : ℕ → Set (L × L)) (k : ℕ)
    (s : DistVIState X L) (ℓ : L) :
    (distVIStep M orders comm k s).r ℓ ℓ =
      ∑ j : X, M.d ℓ j * (distVIStep M orders comm k s).V ℓ j := by
  classical
  simp [distVIStep]

/-- Cross-agent aggregate update formula ($m \neq \ell$) under `distVIStep`. -/
lemma distVIStep_r_of_ne (orders : L → List X) (comm : ℕ → Set (L × L)) (k : ℕ)
    (s : DistVIState X L) {ℓ m : L} (hmℓ : m ≠ ℓ) :
    (distVIStep M orders comm k s).r ℓ m = by
      classical
      exact if (m, ℓ) ∈ comm k then (distVIStep M orders comm k s).r m m else s.r ℓ m := by
  classical
  simp [distVIStep, hmℓ]

/-- Trajectory $\{ (V^k, r^k) \}_{k \ge 0}$ generated by iterating `distVIStep` from initial state
`s₀`. -/
def distVIRun (orders : L → List X) (comm : ℕ → Set (L × L))
    (s₀ : DistVIState X L) : ℕ → DistVIState X L
  | 0 => s₀
  | k + 1 => distVIStep M orders comm k (distVIRun orders comm s₀ k)

/-- Initial state at $k = 0$ of `distVIRun`. -/
@[simp] lemma distVIRun_zero (orders : L → List X) (comm : ℕ → Set (L × L))
    (s₀ : DistVIState X L) :
    distVIRun M orders comm s₀ 0 = s₀ := (rfl)

/-- Recursive step $k \mapsto k + 1$ of `distVIRun`. -/
@[simp] lemma distVIRun_succ (orders : L → List X) (comm : ℕ → Set (L × L))
    (s₀ : DistVIState X L) (k : ℕ) :
    distVIRun M orders comm s₀ (k + 1) =
      distVIStep M orders comm k (distVIRun M orders comm s₀ k) := (rfl)

/-! #### Repaired Threshold-Gated Algorithm 1 with Bounded Intercommunication Fallback -/

/-- One iteration of threshold-gated Algorithm 1 (`main.tex:136`, Algorithm 1) with bounded
intercommunication fallback `B` and transmission threshold `cThresh`. -/
def thresholdDistVIStep (orders : L → List X) (E : ℕ → Set (L × L)) (B : ℕ) (cThresh : ℝ)
    (k : ℕ) (s : DistVIThresholdState X L) : DistVIThresholdState X L :=
  let rSelf := fun m ↦ (agentUpdate M m (orders m) (s.core.V m) (s.core.r m)).2
  let tx := thresholdBroadcastEdges E B cThresh rSelf s k
  { core := distVIStep M orders (fun _ ↦ tx) k s.core
    rPrev := fun m ↦ by classical exact if ∃ ℓ, (m, ℓ) ∈ tx then rSelf m else s.rPrev m
    silentSteps := fun m ℓ ↦ by
      classical exact if (m, ℓ) ∈ tx then 0 else s.silentSteps m ℓ + 1 }

/-- Definitional unfolding of `thresholdDistVIStep`. -/
lemma thresholdDistVIStep_def (orders : L → List X) (E : ℕ → Set (L × L)) (B : ℕ) (cThresh : ℝ)
    (k : ℕ) (s : DistVIThresholdState X L) :
    thresholdDistVIStep M orders E B cThresh k s =
      let rSelf := fun m ↦ (agentUpdate M m (orders m) (s.core.V m) (s.core.r m)).2
      let tx := thresholdBroadcastEdges E B cThresh rSelf s k
      { core := distVIStep M orders (fun _ ↦ tx) k s.core
        rPrev := fun m ↦ by classical exact if ∃ ℓ, (m, ℓ) ∈ tx then rSelf m else s.rPrev m
        silentSteps := fun m ℓ ↦ by
          classical exact if (m, ℓ) ∈ tx then 0 else s.silentSteps m ℓ + 1 } :=
  (rfl)

/-- Core state update under `thresholdDistVIStep`. -/
@[simp] lemma thresholdDistVIStep_core (orders : L → List X) (E : ℕ → Set (L × L)) (B : ℕ)
    (cThresh : ℝ) (k : ℕ) (s : DistVIThresholdState X L) :
    (thresholdDistVIStep M orders E B cThresh k s).core =
      distVIStep M orders
        (fun _ ↦ thresholdBroadcastEdges E B cThresh
          (fun m ↦ (agentUpdate M m (orders m) (s.core.V m) (s.core.r m)).2) s k)
        k s.core := (rfl)

/-- Trajectory generated by iterating `thresholdDistVIStep` from initial state `s₀`. -/
def thresholdDistVIRun (orders : L → List X) (E : ℕ → Set (L × L)) (B : ℕ) (cThresh : ℝ)
    (s₀ : DistVIThresholdState X L) : ℕ → DistVIThresholdState X L
  | 0 => s₀
  | k + 1 => thresholdDistVIStep M orders E B cThresh k
      (thresholdDistVIRun orders E B cThresh s₀ k)

/-- Initial state at $k = 0$ of `thresholdDistVIRun`. -/
@[simp] lemma thresholdDistVIRun_zero (orders : L → List X) (E : ℕ → Set (L × L)) (B : ℕ)
    (cThresh : ℝ) (s₀ : DistVIThresholdState X L) :
    thresholdDistVIRun M orders E B cThresh s₀ 0 = s₀ := (rfl)

/-- Recursive step $k \mapsto k + 1$ of `thresholdDistVIRun`. -/
@[simp] lemma thresholdDistVIRun_succ (orders : L → List X) (E : ℕ → Set (L × L)) (B : ℕ)
    (cThresh : ℝ) (s₀ : DistVIThresholdState X L) (k : ℕ) :
    thresholdDistVIRun M orders E B cThresh s₀ (k + 1) =
      thresholdDistVIStep M orders E B cThresh k
        (thresholdDistVIRun M orders E B cThresh s₀ k) := (rfl)

/-- Effective transmitted edge set at iteration $k$ along `thresholdDistVIRun`. -/
def thresholdComm (orders : L → List X) (E : ℕ → Set (L × L)) (B : ℕ) (cThresh : ℝ)
    (s₀ : DistVIThresholdState X L) (k : ℕ) : Set (L × L) :=
  let s := thresholdDistVIRun M orders E B cThresh s₀ k
  let rSelf := fun m ↦ (agentUpdate M m (orders m) (s.core.V m) (s.core.r m)).2
  thresholdBroadcastEdges E B cThresh rSelf s k

/-- Definitional unfolding of `thresholdComm`. -/
lemma thresholdComm_def (orders : L → List X) (E : ℕ → Set (L × L)) (B : ℕ) (cThresh : ℝ)
    (s₀ : DistVIThresholdState X L) (k : ℕ) :
    thresholdComm M orders E B cThresh s₀ k =
      let s := thresholdDistVIRun M orders E B cThresh s₀ k
      let rSelf := fun m ↦ (agentUpdate M m (orders m) (s.core.V m) (s.core.r m)).2
      thresholdBroadcastEdges E B cThresh rSelf s k := (rfl)

/-- Core state trajectory of `thresholdDistVIRun` equals `distVIRun` driven by `thresholdComm`.
-/
lemma thresholdDistVIRun_core_eq (orders : L → List X) (E : ℕ → Set (L × L)) (B : ℕ)
    (cThresh : ℝ) (s₀ : DistVIThresholdState X L) (k : ℕ) :
    (thresholdDistVIRun M orders E B cThresh s₀ k).core =
      distVIRun M orders (thresholdComm M orders E B cThresh s₀) s₀.core k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [thresholdDistVIRun_succ, distVIRun_succ, ← ih]
    rfl

/-- Under `PeriodicConnectivity B E`, the effective transmitted edge sequence `thresholdComm`
satisfies `PeriodicConnectivity (2 * B)`. -/
theorem periodicConnectivity_thresholdComm (orders : L → List X) {E : ℕ → Set (L × L)}
    {B : ℕ} (cThresh : ℝ) (s₀ : DistVIThresholdState X L)
    (hconn : PeriodicConnectivity B E) :
    PeriodicConnectivity (2 * B) (thresholdComm M orders E B cThresh s₀) := by
  rw [periodicConnectivity_iff]
  intro k m ℓ hmℓ
  by_contra hno
  push Not at hno
  set run := thresholdDistVIRun M orders E B cThresh s₀
  set tx := thresholdComm M orders E B cThresh s₀
  have hsilent : ∀ j ≤ 2 * B, j ≤ (run (k + j)).silentSteps m ℓ := by
    intro j hj
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hj_le : j ≤ 2 * B := Nat.le_of_succ_le hj
      have hkj_mem : k + j ∈ Finset.Icc k (k + 2 * B) :=
        Finset.mem_Icc.mpr ⟨Nat.le_add_right k j, Nat.add_le_add_left hj_le k⟩
      have hnot : (m, ℓ) ∉ tx (k + j) := hno (k + j) hkj_mem
      have hstep : (run (k + j + 1)).silentSteps m ℓ = (run (k + j)).silentSteps m ℓ + 1 := by
        simp only [run, thresholdDistVIRun_succ, thresholdDistVIStep]
        split_ifs with hmem
        · exact absurd hmem hnot
        · rfl
      rw [← Nat.add_assoc, hstep]
      exact Nat.succ_le_succ (ih hj_le)
  obtain ⟨t, ht_mem, ht_edge⟩ := periodicConnectivity_iff.mp hconn (k + B) m ℓ hmℓ
  rw [Finset.mem_Icc] at ht_mem
  have hkt_le : k ≤ t := le_trans (Nat.le_add_right k B) ht_mem.1
  have ht2B_le : t ≤ k + 2 * B := by omega
  have ht_Icc : t ∈ Finset.Icc k (k + 2 * B) := Finset.mem_Icc.mpr ⟨hkt_le, ht2B_le⟩
  have hB_silent : B ≤ (run t).silentSteps m ℓ := by
    have hsub : t - k ≤ 2 * B := by omega
    have hle := hsilent (t - k) hsub
    rw [Nat.add_sub_of_le hkt_le] at hle
    exact le_trans (by omega : B ≤ t - k) hle
  have htx : (m, ℓ) ∈ tx t := by
    simp only [tx, thresholdComm, mem_thresholdBroadcastEdges]
    exact ⟨ht_edge, Or.inr hB_silent⟩
  exact hno t ht_Icc htx

/-! #### Literal Step 11 Pseudocode (`main.tex:159`) -/

/-- One iteration of the literal Step 11 pseudocode (`main.tex:159`), updating `core` via
`literalBroadcastEdges` and `rPrev` upon broadcast while leaving `silentSteps` identically `0`. -/
def literalThresholdStep (orders : L → List X) (E : ℕ → Set (L × L)) (B : ℕ) (cThresh : ℝ)
    (k : ℕ) (s : DistVIThresholdState X L) : DistVIThresholdState X L :=
  let rSelf := fun m ↦ (agentUpdate M m (orders m) (s.core.V m) (s.core.r m)).2
  let tx := literalBroadcastEdges E B cThresh rSelf s.rPrev k
  { core := distVIStep M orders (fun _ ↦ tx) k s.core
    rPrev := fun m ↦ by classical exact if ∃ ℓ, (m, ℓ) ∈ tx then rSelf m else s.rPrev m
    silentSteps := fun _ _ ↦ 0 }

/-- Definitional unfolding of `literalThresholdStep`. -/
lemma literalThresholdStep_def (orders : L → List X) (E : ℕ → Set (L × L)) (B : ℕ) (cThresh : ℝ)
    (k : ℕ) (s : DistVIThresholdState X L) :
    literalThresholdStep M orders E B cThresh k s =
      let rSelf := fun m ↦ (agentUpdate M m (orders m) (s.core.V m) (s.core.r m)).2
      let tx := literalBroadcastEdges E B cThresh rSelf s.rPrev k
      { core := distVIStep M orders (fun _ ↦ tx) k s.core
        rPrev := fun m ↦ by classical exact if ∃ ℓ, (m, ℓ) ∈ tx then rSelf m else s.rPrev m
        silentSteps := fun _ _ ↦ 0 } :=
  (rfl)

/-- Core state update under `literalThresholdStep`. -/
@[simp] lemma literalThresholdStep_core (orders : L → List X) (E : ℕ → Set (L × L)) (B : ℕ)
    (cThresh : ℝ) (k : ℕ) (s : DistVIThresholdState X L) :
    (literalThresholdStep M orders E B cThresh k s).core =
      distVIStep M orders
        (fun _ ↦ literalBroadcastEdges E B cThresh
          (fun m ↦ (agentUpdate M m (orders m) (s.core.V m) (s.core.r m)).2) s.rPrev k)
        k s.core := (rfl)

/-- Silent-step counter under `literalThresholdStep` is identically `0`. -/
@[simp] lemma literalThresholdStep_silentSteps (orders : L → List X) (E : ℕ → Set (L × L))
    (B : ℕ) (cThresh : ℝ) (k : ℕ) (s : DistVIThresholdState X L) (m ℓ : L) :
    (literalThresholdStep M orders E B cThresh k s).silentSteps m ℓ = 0 := (rfl)

/-- Trajectory generated by iterating `literalThresholdStep` from initial state `s₀`. -/
def literalThresholdRun (orders : L → List X) (E : ℕ → Set (L × L)) (B : ℕ) (cThresh : ℝ)
    (s₀ : DistVIThresholdState X L) : ℕ → DistVIThresholdState X L
  | 0 => s₀
  | k + 1 => literalThresholdStep M orders E B cThresh k
      (literalThresholdRun orders E B cThresh s₀ k)

/-- Initial state at $k = 0$ of `literalThresholdRun`. -/
@[simp] lemma literalThresholdRun_zero (orders : L → List X) (E : ℕ → Set (L × L)) (B : ℕ)
    (cThresh : ℝ) (s₀ : DistVIThresholdState X L) :
    literalThresholdRun M orders E B cThresh s₀ 0 = s₀ := (rfl)

/-- Recursive step $k \mapsto k + 1$ of `literalThresholdRun`. -/
@[simp] lemma literalThresholdRun_succ (orders : L → List X) (E : ℕ → Set (L × L)) (B : ℕ)
    (cThresh : ℝ) (s₀ : DistVIThresholdState X L) (k : ℕ) :
    literalThresholdRun M orders E B cThresh s₀ (k + 1) =
      literalThresholdStep M orders E B cThresh k
        (literalThresholdRun M orders E B cThresh s₀ k) := (rfl)

end DistributedVI

/-! ### Global Aggregated Bellman Operator and Fixed Point -/

section AggregatedBellman
variable {X L : Type*} {U : X → Type*} [Fintype X] [Fintype L] [DecidableEq L]
  [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (M : MultiAgentMDP X L U)

/-- Global aggregated Bellman operator $\widehat{T} : (\mathcal{X} \to \mathbb{R}) \to
(\mathcal{X} \to \mathbb{R})$ replacing remote cluster values by disaggregation-weighted
averages $r_m(v) = \sum_{s \in I_m} d_{ms} v(s)$. -/
def aggBellmanOp (v : X → ℝ) : X → ℝ :=
  fun i ↦ syncLocalBellmanOp M (M.cluster i) v (fun m ↦ ∑ s : X, M.d m s * v s) i

/-- Definitional unfolding of `aggBellmanOp`. -/
lemma aggBellmanOp_def (v : X → ℝ) :
    aggBellmanOp M v =
      fun i ↦ syncLocalBellmanOp M (M.cluster i) v (fun m ↦ ∑ s : X, M.d m s * v s) i := (rfl)

/-- Pointwise evaluation formula for `aggBellmanOp`. -/
@[simp, grind =] lemma aggBellmanOp_apply (v : X → ℝ) (i : X) :
    aggBellmanOp M v i =
      Finset.univ.inf' Finset.univ_nonempty fun u ↦
        ∑ j : X, (M.P i u j).toReal * (M.g i u j + M.α *
          if M.cluster j = M.cluster i then v j else ∑ s : X, M.d (M.cluster j) s * v s) := by
  simp [aggBellmanOp]

/-- `aggBellmanOp M` is monotone on `X → ℝ`. -/
theorem aggBellmanOp_mono : Monotone (aggBellmanOp M) := by
  intro v w hvw i
  simp only [aggBellmanOp_apply]
  refine Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_
  refine (Finset.inf'_le _ (Finset.mem_univ u)).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hα := M.hα₀
  gcongr
  split_ifs
  · exact hvw j
  · exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hvw s) (M.hd_nonneg _ s)

/-- Constant-shift equivariance $\widehat{T}(v + c\,\mathbf{1}) = \widehat{T} v + \alpha
c\,\mathbf{1}$. -/
theorem aggBellmanOp_add_const (v : X → ℝ) (c : ℝ) :
    aggBellmanOp M (v + Function.const X c) =
      aggBellmanOp M v + Function.const X (M.α * c) := by
  ext i
  have hact : ∀ u : U i,
      (∑ j : X, (M.P i u j).toReal * (M.g i u j + M.α *
        if M.cluster j = M.cluster i then (v + Function.const X c) j
        else ∑ s : X, M.d (M.cluster j) s * (v + Function.const X c) s)) =
      (∑ j : X, (M.P i u j).toReal * (M.g i u j + M.α *
        if M.cluster j = M.cluster i then v j
        else ∑ s : X, M.d (M.cluster j) s * v s)) + M.α * c := by
    intro u
    have hinner : ∀ j : X,
        (if M.cluster j = M.cluster i then (v + Function.const X c) j
         else ∑ s : X, M.d (M.cluster j) s * (v + Function.const X c) s) =
        (if M.cluster j = M.cluster i then v j
         else ∑ s : X, M.d (M.cluster j) s * v s) + c := by
      intro j
      split_ifs
      · simp
      · simp only [Pi.add_apply, Function.const_apply, mul_add, Finset.sum_add_distrib,
          sum_disagg_mul_const]
    simp_rw [hinner]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one]
    ring
  simp only [aggBellmanOp_apply, Pi.add_apply, Function.const_apply]
  apply le_antisymm
  · obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u ↦ ∑ j : X, (M.P i u j).toReal * (M.g i u j + M.α *
        if M.cluster j = M.cluster i then v j else ∑ s : X, M.d (M.cluster j) s * v s))
    rw [hu, ← hact u]
    exact Finset.inf'_le (fun u ↦ ∑ j : X, (M.P i u j).toReal * (M.g i u j + M.α *
      if M.cluster j = M.cluster i then (v + Function.const X c) j
      else ∑ s : X, M.d (M.cluster j) s * (v + Function.const X c) s)) (Finset.mem_univ u)
  · refine Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_
    have hact_u := hact u
    simp only [Pi.add_apply, Function.const_apply] at hact_u
    rw [hact_u]
    linarith [Finset.inf'_le (fun u ↦ ∑ j : X, (M.P i u j).toReal * (M.g i u j + M.α *
      if M.cluster j = M.cluster i then v j else ∑ s : X, M.d (M.cluster j) s * v s))
      (Finset.mem_univ u)]

/-- Supremum-norm Lipschitz bound $\|\widehat{T} v - \widehat{T} w\|_\infty \le \alpha
\|v - w\|_\infty$. -/
theorem norm_aggBellmanOp_sub_le (v w : X → ℝ) :
    ‖aggBellmanOp M v - aggBellmanOp M w‖ ≤ M.α * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg M.hα₀ (norm_nonneg (v - w)))).mpr fun i ↦ ?_
  have hvw : v ≤ w + Function.const X ‖v - w‖ := fun j ↦ by
    have hn : ‖(v - w) j‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) j
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (v j - w j)]
  have hwv : w ≤ v + Function.const X ‖v - w‖ := fun j ↦ by
    have hn : ‖(v - w) j‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) j
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (w j - v j)]
  have hup := aggBellmanOp_mono M hvw i
  have hlo := aggBellmanOp_mono M hwv i
  rw [aggBellmanOp_add_const, Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `aggBellmanOp M` is an `M.α`-contraction on `X → ℝ`. -/
theorem contractingWith_aggBellmanOp :
    ContractingWith (⟨M.α, M.hα₀⟩ : ℝ≥0) (aggBellmanOp M) := by
  refine ⟨Subtype.mk_lt_mk.mpr M.hα₁, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  change dist (aggBellmanOp M v) (aggBellmanOp M w) ≤ M.α * dist v w
  simpa only [dist_eq_norm] using norm_aggBellmanOp_sub_le M v w

/-- Unique fixed point $V^* : \mathcal{X} \to \mathbb{R}$ of the aggregated Bellman operator
$\widehat{T}$. -/
def aggFixedValue : X → ℝ :=
  (contractingWith_aggBellmanOp M).fixedPoint (aggBellmanOp M)

/-- Definitional unfolding of `aggFixedValue`. -/
lemma aggFixedValue_def :
    aggFixedValue M = (contractingWith_aggBellmanOp M).fixedPoint (aggBellmanOp M) := (rfl)

/-- Fixed-point equation $\widehat{T} V^* = V^*$ for `aggFixedValue`. -/
@[simp, grind =] theorem aggBellmanOp_aggFixedValue :
    aggBellmanOp M (aggFixedValue M) = aggFixedValue M :=
  (contractingWith_aggBellmanOp M).fixedPoint_isFixedPt

/-- Uniqueness of `aggFixedValue`: any fixed point of `aggBellmanOp M` equals `aggFixedValue M`.
-/
theorem aggFixedValue_unique {v : X → ℝ} (hv : aggBellmanOp M v = v) :
    v = aggFixedValue M :=
  (contractingWith_aggBellmanOp M).fixedPoint_unique hv

/-- Consensus aggregate vector $\bar{r}_m = \sum_{s \in I_m} d_{ms} V^*(s)$ induced by
`aggFixedValue M`. -/
def aggFixedConsensus (m : L) : ℝ :=
  ∑ s : X, M.d m s * aggFixedValue M s

/-- Definitional unfolding of `aggFixedConsensus`. -/
lemma aggFixedConsensus_def (m : L) :
    aggFixedConsensus M m = ∑ s : X, M.d m s * aggFixedValue M s := (rfl)

/-- On every state $i \in I_\ell$, `aggFixedValue M` is a fixed point of agent `ℓ`'s synchronous
local Bellman operator with remote aggregates `aggFixedConsensus M`. -/
lemma syncLocalBellmanOp_aggFixedValue {ℓ : L} {i : X} (hi : i ∈ clusterStates M.cluster ℓ) :
    syncLocalBellmanOp M ℓ (aggFixedValue M) (aggFixedConsensus M) i = aggFixedValue M i := by
  have hcl : M.cluster i = ℓ := mem_clusterStates_iff.mp hi
  have hfp := congr_fun (aggBellmanOp_aggFixedValue M) i
  rw [aggBellmanOp_apply, hcl] at hfp
  simpa [syncLocalBellmanOp_apply, localBellmanActionVal_eq_ite, aggFixedConsensus] using hfp

end AggregatedBellman

end Papers.arxiv_2303_10675
