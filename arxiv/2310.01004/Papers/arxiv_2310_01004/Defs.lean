module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Webster, "The Recursive Arrival
   Problem", arXiv:2310.01004, https://arxiv.org/abs/2310.01004, DOI:
   https://doi.org/10.4204/EPTCS.390.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Section 2.1: Recursive Arrival Graphs, Local-Semantics Runs, and Recursion Depth Bound

This module formalizes Subsection 2.1 (`local-rec-arrival.tex`, lines 1–85) of Thomas Webster,
*The Recursive Arrival Problem* (`arXiv:2310.01004`):

* `def:rec:rec-arrival-graph`: general multi-entry Recursive Arrival graphs `GenRecArrivalGraph k`
  specified by component tuples `(G¹, …, Gᵏ)` with disjoint nodes and boxes, box labellings `Y_i`,
  entry and exit sets `En_i, Ex_i ⊆ N_i`, call/return ports `Call_{b,i}, Return_{b,i}, Port_i`,
  source and destination sets `Sor_i, Dest_i`, and total functional transition relations `δ_i`
  inducing `s⁰_i, s¹_i : Sor_i → Dest_i`, together with edges `E⁰_i, E¹_i, E_i`, the component
  call graph `C = ([k], E_C)`, dead ends `DE_i`, switch positions `Q_i`, initial switch position
  `q⁰_i`, flip action `flip_i`, well-formed states `Γ` and call stacks `Γ_S`, component call-stacks,
  the deterministic transition function `δ : Γ → Γ`, runs, termination, termination time `T ∈ ℕ∞`,
  and vertex hitting.
* `prob:loc:gen-local-term-refined`: single-entry Recursive Arrival graphs `RecArrivalGraph k`
  (`|En_j| = 1` for all `j ∈ [k]`), embedded into `GenRecArrivalGraph k` via
  `RecArrivalGraph.toGen` (`toGen_entries_card`), together with context-freeness
  (stack-prefix invariance) of component executions under local switch semantics.
* `cor:loc:rec-depth-bound` (`rec_depth_bound`): if the run on a `k`-component Recursive Arrival
  instance hits a well-formed state `(β, (v, q))` with call-stack depth `|β| ≥ k`, then the run
  does not terminate.
-/

public section

namespace Papers.arxiv_2310_01004

universe u

/-! ### 1. General Multi-Entry Recursive Arrival Graphs (`def:rec:rec-arrival-graph`) -/

/-- Vertex of component `i` in a general Recursive Arrival graph with node sets `Node`, box sets
`Box`, box labellings `boxLabel`, entry sets `entries`, and exit sets `exits`: the disjoint union
`V_i = N_i ∪ Call_i ∪ Return_i`. -/
inductive GenCompVertex {k : ℕ} (Node Box : Fin k → Type u)
    (boxLabel : ∀ i, Box i → Fin k)
    (entries exits : ∀ i, Finset (Node i)) (i : Fin k) : Type u
  /-- An ordinary node `n ∈ N_i` of component `G^i`. -/
  | node (n : Node i)
  /-- A call port `(b, o) ∈ Call_{b, i}` with `b ∈ B_i` and `o ∈ En_{Y_i(b)}`. -/
  | callPort (b : Box i) (o : {x : Node (boxLabel i b) // x ∈ entries (boxLabel i b)})
  /-- A return port `(b, d) ∈ Return_{b, i}` with `b ∈ B_i` and `d ∈ Ex_{Y_i(b)}`. -/
  | retPort (b : Box i) (d : {x : Node (boxLabel i b) // x ∈ exits (boxLabel i b)})

namespace GenCompVertex

variable {k : ℕ} {Node Box : Fin k → Type u} {boxLabel : ∀ i, Box i → Fin k}
  {entries exits : ∀ i, Finset (Node i)} {i : Fin k}

/-- Predicate defining source vertices `Sor_i = (N_i \ Ex_i) ∪ Return_i`. -/
@[expose]
def IsSource : GenCompVertex Node Box boxLabel entries exits i → Prop
  | .node n => n ∉ exits i
  | .callPort _ _ => False
  | .retPort _ _ => True

/-- Computable decidability of `GenCompVertex.IsSource`. -/
instance instDecidableIsSource [∀ j, DecidableEq (Node j)]
    (v : GenCompVertex Node Box boxLabel entries exits i) : Decidable v.IsSource := by
  cases v <;> dsimp only [IsSource] <;> infer_instance

/-- Predicate defining destination vertices `Dest_i = (N_i \ En_i) ∪ Call_i`. -/
@[expose]
def IsDest : GenCompVertex Node Box boxLabel entries exits i → Prop
  | .node n => n ∉ entries i
  | .callPort _ _ => True
  | .retPort _ _ => False

/-- Computable decidability of `GenCompVertex.IsDest`. -/
instance instDecidableIsDest [∀ j, DecidableEq (Node j)]
    (v : GenCompVertex Node Box boxLabel entries exits i) : Decidable v.IsDest := by
  cases v <;> dsimp only [IsDest] <;> infer_instance

end GenCompVertex

/-- **Definition 2.6 (`def:rec:rec-arrival-graph`, `local-rec-arrival.tex:3-31`):** a general
*Recursive Arrival graph* `(G¹, …, Gᵏ)` of `k` components, each specifying disjoint node and box
types `N_i, B_i`, box labelling `Y_i : B_i → [k]`, entry and exit subsets `En_i, Ex_i ⊆ N_i`, and a
transition relation `δ_i` assigning to every source `u ∈ Sor_i = (N_i \ Ex_i) ∪ Return_i` and every
label `σ ∈ {0, 1}` a unique destination `v ∈ Dest_i = (N_i \ En_i) ∪ Call_i`. -/
structure GenRecArrivalGraph (k : ℕ) where
  /-- Node set `N_i` of component `G^i`. -/
  Node : Fin k → Type u
  /-- Box set `B_i` of component `G^i` (disjoint from `N_i` in `Vertex i`). -/
  Box : Fin k → Type u
  /-- Decidable equality on component nodes. -/
  [decEqNode : ∀ i, DecidableEq (Node i)]
  /-- Decidable equality on component boxes. -/
  [decEqBox : ∀ i, DecidableEq (Box i)]
  /-- Box labelling `Y_i : B_i → {1, …, k}` (indexed by `Fin k`). -/
  boxLabel : ∀ i, Box i → Fin k
  /-- Entry nodes `En_i ⊆ N_i`. -/
  entries : ∀ i, Finset (Node i)
  /-- Exit nodes `Ex_i ⊆ N_i`. -/
  exits : ∀ i, Finset (Node i)
  /-- Transition relation `δ_i` of triples `(u, σ, v)` (`false` for `0`, `true` for `1`). -/
  transRel : ∀ i,
    Set (GenCompVertex Node Box boxLabel entries exits i × Bool ×
      GenCompVertex Node Box boxLabel entries exits i)
  /-- Domain condition: every `(u, σ, v) ∈ δ_i` satisfies `u ∈ Sor_i` and `v ∈ Dest_i`. -/
  transRel_dom : ∀ i u σ v, (u, σ, v) ∈ transRel i → u.IsSource ∧ v.IsDest
  /-- Functional totality: for every `u ∈ Sor_i` and `σ ∈ {0, 1}`, there is a unique `v ∈ Dest_i`
  with `(u, σ, v) ∈ δ_i`. -/
  transRel_unique : ∀ i u, u.IsSource → ∀ σ, ∃! v, v.IsDest ∧ (u, σ, v) ∈ transRel i

namespace GenRecArrivalGraph

/-- Computable node equality instance for component `i`. -/
instance instDecEqNode {k : ℕ} (G : GenRecArrivalGraph.{u} k) (i : Fin k) :
    DecidableEq (G.Node i) :=
  G.decEqNode i

/-- Computable box equality instance for component `i`. -/
instance instDecEqBox {k : ℕ} (G : GenRecArrivalGraph.{u} k) (i : Fin k) :
    DecidableEq (G.Box i) :=
  G.decEqBox i

variable {k : ℕ} (G : GenRecArrivalGraph.{u} k)

/-- Vertices `V_i = N_i ∪ Port_i` of component `G^i`. -/
abbrev Vertex (i : Fin k) : Type u :=
  GenCompVertex G.Node G.Box G.boxLabel G.entries G.exits i

/-- Source vertices `Sor_i = (N_i \ Ex_i) ∪ Return_i` of component `G^i`. -/
abbrev Source (i : Fin k) : Type u :=
  {v : G.Vertex i // v.IsSource}

/-- Destination vertices `Dest_i = (N_i \ En_i) ∪ Call_i` of component `G^i`. -/
abbrev Dest (i : Fin k) : Type u :=
  {v : G.Vertex i // v.IsDest}

/-- Call ports `Call_{b, i} = {(b, o) | o ∈ En_{Y_i(b)}}` associated with box `b ∈ B_i`. -/
def callPortsOfBox (i : Fin k) (b : G.Box i) : Set (G.Vertex i) :=
  {v | ∃ o, v = .callPort b o}

/-- Return ports `Return_{b, i} = {(b, d) | d ∈ Ex_{Y_i(b)}}` associated with box `b ∈ B_i`. -/
def retPortsOfBox (i : Fin k) (b : G.Box i) : Set (G.Vertex i) :=
  {v | ∃ d, v = .retPort b d}

/-- All call ports `Call_i = ⋃_{b ∈ B_i} Call_{b, i}` of component `G^i`. -/
def callPorts (i : Fin k) : Set (G.Vertex i) :=
  ⋃ b : G.Box i, G.callPortsOfBox i b

/-- All return ports `Return_i = ⋃_{b ∈ B_i} Return_{b, i}` of component `G^i`. -/
def retPorts (i : Fin k) : Set (G.Vertex i) :=
  ⋃ b : G.Box i, G.retPortsOfBox i b

/-- All ports `Port_i = Call_i ∪ Return_i` of component `G^i`. -/
def ports (i : Fin k) : Set (G.Vertex i) :=
  G.callPorts i ∪ G.retPorts i

/-- Induced total transition function `s^σ_i : Sor_i → Dest_i` characterized by
`(u, σ, s^σ_i(u)) ∈ δ_i`. -/
noncomputable def succ (i : Fin k) (σ : Bool) (u : G.Source i) : G.Dest i :=
  ⟨(G.transRel_unique i u.1 u.2 σ).choose, (G.transRel_unique i u.1 u.2 σ).choose_spec.1.1⟩

/-- Defining property `(u, σ, s^σ_i(u)) ∈ δ_i`. -/
theorem succ_mem_transRel (i : Fin k) (σ : Bool) (u : G.Source i) :
    (u.1, σ, (G.succ i σ u).1) ∈ G.transRel i :=
  (G.transRel_unique i u.1 u.2 σ).choose_spec.1.2

/-- Exact characterization `(u, σ, v) ∈ δ_i ↔ ∃ hu : u ∈ Sor_i, v = s^σ_i(u)`. -/
theorem mem_transRel_iff (i : Fin k) (u : G.Vertex i) (σ : Bool) (v : G.Vertex i) :
    (u, σ, v) ∈ G.transRel i ↔ ∃ hu : u.IsSource, v = (G.succ i σ ⟨u, hu⟩).1 := by
  constructor
  · intro h
    obtain ⟨hu, hv⟩ := G.transRel_dom i u σ v h
    exact ⟨hu, (G.transRel_unique i u hu σ).choose_spec.2 v ⟨hv, h⟩⟩
  · rintro ⟨hu, rfl⟩
    exact G.succ_mem_transRel i σ ⟨u, hu⟩

/-- Edges `E^σ_i = {(u, v) | (u, σ, v) ∈ δ_i}` with label `σ ∈ {0, 1}`. -/
def edgesOf (i : Fin k) (σ : Bool) : Set (G.Vertex i × G.Vertex i) :=
  {e | (e.1, σ, e.2) ∈ G.transRel i}

/-- Internal edges `E_i = E⁰_i ∪ E¹_i` of component `G^i`. -/
def edges (i : Fin k) : Set (G.Vertex i × G.Vertex i) :=
  G.edgesOf i false ∪ G.edgesOf i true

/-- Component call graph edge set `E_C = {(i, j) ∈ [k] × [k] | ∃ b ∈ B_i, j = Y_i(b)}`. -/
def callGraphEdges : Set (Fin k × Fin k) :=
  {p | ∃ b : G.Box p.1, p.2 = G.boxLabel p.1 b}

/-- Dead-end set `DE_i = {v ∈ Sor_i | s⁰_i(v) = s¹_i(v) = v} ∪ Ex_i` of component `G^i`. -/
def deadEnds (i : Fin k) : Set (G.Vertex i) :=
  {v | ∃ hv : v.IsSource, (G.succ i false ⟨v, hv⟩).1 = v ∧ (G.succ i true ⟨v, hv⟩).1 = v} ∪
    {v | ∃ d ∈ G.exits i, v = .node d}

/-- Switch position `q : Sor_i → {0, 1}` on component `G^i`. -/
abbrev SwitchPos (i : Fin k) : Type u := G.Source i → Bool

/-- Initial switch position `q⁰_i(v) = 0` for all `v ∈ Sor_i`. -/
def initSwitch (i : Fin k) : G.SwitchPos i := Function.const _ false

/-- Flip action `flip_i(v, q)` toggling the switch bit at `v ∈ Sor_i`. -/
noncomputable def flip (i : Fin k) (v : G.Source i) (q : G.SwitchPos i) : G.SwitchPos i :=
  by classical exact Function.update q v (!q v)

/-- Well-formed call stack `β = (b_1, q_1) … (b_r, q_r)` starting at component `c₁` and leading to
active component `c_{r+1}`, enforcing `b_m ∈ B_{c_m}`, `q_m ∈ Q_{c_m}`, and `Y_{c_m}(b_m) = c_{m+1}`
for every `m ∈ [r]`. -/
inductive CallStack (root : Fin k) : Fin k → Type u
  /-- Empty call stack `ε` at component `c₁ = root`. -/
  | nil : CallStack root root
  /-- Pushed call frame `(b_r, q_r)` with `b_r ∈ B_j`, `q_r ∈ Q_j`, targeting `Y_j(b_r)`. -/
  | snoc {j : Fin k} (prev : CallStack root j) (box : G.Box j) (savedSwitch : G.SwitchPos j) :
      CallStack root (G.boxLabel j box)

/-- Depth `|β| = r` of a well-formed call stack. -/
def CallStack.depth {root curr : Fin k} : G.CallStack root curr → ℕ
  | .nil => 0
  | .snoc prev _ _ => prev.depth + 1

/-- Component call-stack `(c_1, …, c_r, c_{r+1})` of length `|β| + 1`. -/
def CallStack.compSeq {root curr : Fin k} : G.CallStack root curr → List (Fin k)
  | .nil => [root]
  | .snoc prev box _ => prev.compSeq ++ [G.boxLabel _ box]

/-- A well-formed state `γ = ((b_1, q_1) … (b_r, q_r), (v, q)) ∈ Γ` of `G`. -/
structure State where
  /-- Initial (bottom-of-stack) component `c_1 ∈ [k]`. -/
  root : Fin k
  /-- Current (top-of-stack) component `c_{r+1} ∈ [k]`. -/
  curr : Fin k
  /-- Well-formed call stack `β ∈ Γ_S` from `c_1` to `c_{r+1}`. -/
  stack : G.CallStack root curr
  /-- Current vertex `v ∈ V_{c_{r+1}}`. -/
  vertex : G.Vertex curr
  /-- Current switch position `q ∈ Q_{c_{r+1}}`. -/
  switch : G.SwitchPos curr

/-- Deterministic transition function `δ : Γ → Γ` (`local-rec-arrival.tex:52-58`):
1. at `v ∈ Sor_j`, step to `s^{q(v)}_j(v)` and flip `q` at `v`;
2. at a call port `(b, e) ∈ Call_j`, push `(b, q)` and enter `(e, q⁰_{Y_j(b)})`;
3. at `v ∈ Ex_j` with `r ≥ 1`, pop `(b_r, q_r)` and return to `((b_r, v), q_r)`;
4. at `v ∈ Ex_j` with `r = 0`, stay at `γ`. -/
noncomputable def step (γ : G.State) : G.State :=
  match γ with
  | ⟨root, curr, stack, .node n, sw⟩ =>
    if hn : n ∈ G.exits curr then
      match stack with
      | .nil => ⟨root, root, .nil, .node n, sw⟩
      | .snoc prev b qPrev => ⟨root, _, prev, .retPort b ⟨n, hn⟩, qPrev⟩
    else
      let u : G.Source curr := ⟨.node n, hn⟩
      ⟨root, curr, stack, (G.succ curr (sw u) u).1, G.flip curr u sw⟩
  | ⟨root, curr, stack, .callPort b e, sw⟩ =>
    ⟨root, G.boxLabel curr b, .snoc stack b sw, .node e.1,
      G.initSwitch (G.boxLabel curr b)⟩
  | ⟨root, curr, stack, .retPort b d, sw⟩ =>
    let u : G.Source curr := ⟨.retPort b d, trivial⟩
    ⟨root, curr, stack, (G.succ curr (sw u) u).1, G.flip curr u sw⟩

/-- Run `RUN^∞(G, (o, q₀))` starting from component `j`, entry `o ∈ En_j`, and switch position
`q₀ ∈ Q_j`. -/
noncomputable def run (j : Fin k) (o : {x : G.Node j // x ∈ G.entries j})
    (q₀ : G.SwitchPos j) (t : ℕ) : G.State :=
  G.step^[t] ⟨j, j, .nil, .node o.1, q₀⟩

/-- The run from `(j, o, q₀)` *terminates at* exit `d ∈ Ex_j` if `∃ t, ∀ i ≥ t, ∃ q_i,
γ_i = (ε, (d, q_i))`. -/
def TerminatesAt (j : Fin k) (o : {x : G.Node j // x ∈ G.entries j}) (q₀ : G.SwitchPos j)
    (d : {x : G.Node j // x ∈ G.exits j}) : Prop :=
  ∃ t : ℕ, ∀ i ≥ t, ∃ q : G.SwitchPos j, G.run j o q₀ i = ⟨j, j, .nil, .node d.1, q⟩

/-- Termination time `T = inf {t | ∀ i ≥ t, γ_i is at an exit of G^j} ∈ ℕ∞`. -/
noncomputable def terminationTime (j : Fin k) (o : {x : G.Node j // x ∈ G.entries j})
    (q₀ : G.SwitchPos j) : ℕ∞ :=
  sInf {(t : ℕ∞) | ∃ n : ℕ, t = n ∧ ∀ i ≥ n,
    ∃ (d : G.Node j) (_ : d ∈ G.exits j) (q : G.SwitchPos j),
      G.run j o q₀ i = ⟨j, j, .nil, .node d, q⟩}

/-- The run from `(j, o, q₀)` *hits* vertex `v ∈ V_l` if some `γ_t` has current component `l` and
current vertex `v`. -/
def Hits (j : Fin k) (o : {x : G.Node j // x ∈ G.entries j}) (q₀ : G.SwitchPos j)
    (l : Fin k) (v : G.Vertex l) : Prop :=
  ∃ (t : ℕ) (β : G.CallStack j l) (q : G.SwitchPos l), G.run j o q₀ t = ⟨j, l, β, v, q⟩

end GenRecArrivalGraph

/-! ### 2. Single-Entry Recursive Arrival Graphs (`prob:loc:gen-local-term-refined`) -/

/-- Vertex of component `i` in a single-entry Recursive Arrival graph (`En_j = {o_j}`): either a
node `n ∈ N_i`, the unique call port `(b, o_{Y_i(b)})` of a box `b ∈ B_i`, or a return port
`(b, d)` of a box `b ∈ B_i` and exit `d ∈ Ex_{Y_i(b)}`. -/
inductive CompVertex {k : ℕ} (Node Box : Fin k → Type u)
    (boxLabel : ∀ i, Box i → Fin k) (exits : ∀ i, Finset (Node i)) (i : Fin k) : Type u
  /-- Node `n ∈ N_i`. -/
  | node (n : Node i)
  /-- Call port `(b, o_{Y_i(b)}) ∈ Call_{b, i}` for box `b ∈ B_i`. -/
  | callPort (b : Box i)
  /-- Return port `(b, d) ∈ Return_{b, i}` for box `b ∈ B_i` and `d ∈ Ex_{Y_i(b)}`. -/
  | retPort (b : Box i) (d : {x : Node (boxLabel i b) // x ∈ exits (boxLabel i b)})

namespace CompVertex

variable {k : ℕ} {Node Box : Fin k → Type u} {boxLabel : ∀ i, Box i → Fin k}
  {exits : ∀ i, Finset (Node i)} {i : Fin k}

/-- Equivalence decomposing `CompVertex` as `Node i ⊕ Box i ⊕ (Σ b : Box i, exits (boxLabel i b))`
for canonical `Fintype` and `DecidableEq` transport. -/
def equivSum :
    CompVertex Node Box boxLabel exits i ≃
      Node i ⊕ Box i ⊕ (Σ b : Box i, {x : Node (boxLabel i b) // x ∈ exits (boxLabel i b)}) where
  toFun
    | .node n => .inl n
    | .callPort b => .inr (.inl b)
    | .retPort b d => .inr (.inr ⟨b, d⟩)
  invFun
    | .inl n => .node n
    | .inr (.inl b) => .callPort b
    | .inr (.inr ⟨b, d⟩) => .retPort b d
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with n | b | ⟨b, d⟩ <;> rfl

/-- Computable `DecidableEq` on `CompVertex`. -/
instance instDecidableEq [∀ j, DecidableEq (Node j)] [∀ j, DecidableEq (Box j)] :
    DecidableEq (CompVertex Node Box boxLabel exits i) :=
  equivSum.decidableEq

/-- Finite enumeration of `CompVertex` when all `Node j` and `Box j` are finite. -/
instance instFintype [∀ j, Fintype (Node j)] [∀ j, Fintype (Box j)] :
    Fintype (CompVertex Node Box boxLabel exits i) :=
  Fintype.ofEquiv _ equivSum.symm

/-- Predicate for source vertices `Sor_i = (N_i \ Ex_i) ∪ Return_i`. -/
@[expose]
def IsSource : CompVertex Node Box boxLabel exits i → Prop
  | .node n => n ∉ exits i
  | .callPort _ => False
  | .retPort _ _ => True

/-- Computable decidability of `CompVertex.IsSource`. -/
instance instDecidableIsSource [∀ j, DecidableEq (Node j)]
    (v : CompVertex Node Box boxLabel exits i) : Decidable v.IsSource := by
  cases v <;> dsimp only [IsSource] <;> infer_instance

/-- Predicate for destination vertices `Dest_i = (N_i \ {o_i}) ∪ Call_i`. -/
@[expose]
def IsDest (entry : Node i) : CompVertex Node Box boxLabel exits i → Prop
  | .node n => n ≠ entry
  | .callPort _ => True
  | .retPort _ _ => False

/-- Computable decidability of `CompVertex.IsDest`. -/
instance instDecidableIsDest [∀ j, DecidableEq (Node j)] (entry : Node i)
    (v : CompVertex Node Box boxLabel exits i) : Decidable (v.IsDest entry) := by
  cases v <;> dsimp only [IsDest] <;> infer_instance

/-- Predicate for call ports `Call_i`. -/
@[expose]
def IsCall : CompVertex Node Box boxLabel exits i → Prop
  | .callPort _ => True
  | _ => False

/-- Computable decidability of `CompVertex.IsCall`. -/
instance instDecidableIsCall (v : CompVertex Node Box boxLabel exits i) : Decidable v.IsCall := by
  cases v <;> dsimp only [IsCall] <;> infer_instance

/-- Predicate for return ports `Return_i`. -/
@[expose]
def IsReturn : CompVertex Node Box boxLabel exits i → Prop
  | .retPort _ _ => True
  | _ => False

/-- Computable decidability of `CompVertex.IsReturn`. -/
instance instDecidableIsReturn (v : CompVertex Node Box boxLabel exits i) :
    Decidable v.IsReturn := by
  cases v <;> dsimp only [IsReturn] <;> infer_instance

/-- Predicate for exit vertices `Ex_i ⊆ V_i`. -/
@[expose]
def IsExit : CompVertex Node Box boxLabel exits i → Prop
  | .node n => n ∈ exits i
  | _ => False

/-- Computable decidability of `CompVertex.IsExit`. -/
instance instDecidableIsExit [∀ j, DecidableEq (Node j)]
    (v : CompVertex Node Box boxLabel exits i) : Decidable v.IsExit := by
  cases v <;> dsimp only [IsExit] <;> infer_instance

@[simp] theorem isCall_callPort (b : Box i) :
    (CompVertex.callPort b : CompVertex Node Box boxLabel exits i).IsCall := trivial

@[simp] theorem not_isCall_node (n : Node i) :
    ¬(CompVertex.node n : CompVertex Node Box boxLabel exits i).IsCall := id

@[simp] theorem not_isCall_retPort (b : Box i) (d : {x // x ∈ exits (boxLabel i b)}) :
    ¬(CompVertex.retPort b d : CompVertex Node Box boxLabel exits i).IsCall := id

@[simp] theorem isExit_node (n : Node i) :
    (CompVertex.node n : CompVertex Node Box boxLabel exits i).IsExit ↔ n ∈ exits i := Iff.rfl

@[simp] theorem not_isExit_callPort (b : Box i) :
    ¬(CompVertex.callPort b : CompVertex Node Box boxLabel exits i).IsExit := id

@[simp] theorem not_isExit_retPort (b : Box i) (d : {x // x ∈ exits (boxLabel i b)}) :
    ¬(CompVertex.retPort b d : CompVertex Node Box boxLabel exits i).IsExit := id

/-- Disjointness of `Sor_i` and `Call_i`. -/
theorem not_isCall_of_isSource
    {v : CompVertex Node Box boxLabel exits i} (h : v.IsSource) : ¬v.IsCall := by
  cases v <;> simp_all only [IsSource, IsCall, not_false_eq_true]

/-- Disjointness of `Sor_i` and `Ex_i`. -/
theorem not_isExit_of_isSource
    {v : CompVertex Node Box boxLabel exits i} (h : v.IsSource) : ¬v.IsExit := by
  cases v <;> simp_all only [IsSource, IsExit, not_false_eq_true]

/-- Disjointness of `Call_i` and `Ex_i`. -/
theorem not_isExit_of_isCall
    {v : CompVertex Node Box boxLabel exits i} (h : v.IsCall) : ¬v.IsExit := by
  cases v <;> simp_all only [IsCall, IsExit, not_false_eq_true]

/-- Disjointness of `Dest_i` and `Return_i`. -/
theorem not_isReturn_of_isDest {entry : Node i}
    {v : CompVertex Node Box boxLabel exits i} (h : v.IsDest entry) : ¬v.IsReturn := by
  cases v <;> simp_all only [IsDest, IsReturn, not_false_eq_true]

/-- The entry `.node entry` is never in `Dest_i`. -/
theorem entry_not_isDest (entry : Node i) :
    ¬(CompVertex.node entry : CompVertex Node Box boxLabel exits i).IsDest entry :=
  fun h => h rfl

/-- The entry `.node entry` is never a call port. -/
theorem entry_not_isCall (entry : Node i) :
    ¬(CompVertex.node entry : CompVertex Node Box boxLabel exits i).IsCall :=
  id

/-- The entry `.node entry` is never a return port. -/
theorem entry_not_isReturn (entry : Node i) :
    ¬(CompVertex.node entry : CompVertex Node Box boxLabel exits i).IsReturn :=
  id

/-- Trichotomy of `V_i` into `Sor_i`, `Call_i`, and `Ex_i`. -/
theorem trichotomy (v : CompVertex Node Box boxLabel exits i) :
    v.IsSource ∨ v.IsCall ∨ v.IsExit := by
  cases v with
  | node n =>
    by_cases hn : n ∈ exits i
    · exact .inr (.inr hn)
    · exact .inl hn
  | callPort _ => exact .inr (.inl trivial)
  | retPort _ _ => exact .inl trivial

end CompVertex

/-- Single-entry finite **Recursive Arrival graph** `(G¹, …, Gᵏ)`
(`prob:loc:gen-local-term-refined`, `local-rec-arrival.tex:64-78`), where each component `G^i` has
finite nodes `N_i` and boxes `B_i`, box labelling `Y_i : B_i → [k]`, unique entry `o_i ∈ N_i`
(`En_i = {o_i}`), exit set `Ex_i ⊆ N_i`, and total switching transition functions
`s⁰_i, s¹_i : Sor_i → Dest_i`. -/
structure RecArrivalGraph (k : ℕ) where
  /-- Finite node type `N_i` of component `G^i`. -/
  Node : Fin k → Type u
  /-- Finite box type `B_i` of component `G^i`. -/
  Box : Fin k → Type u
  /-- Finiteness of `N_i`. -/
  [fintypeNode : ∀ i, Fintype (Node i)]
  /-- Finiteness of `B_i`. -/
  [fintypeBox : ∀ i, Fintype (Box i)]
  /-- Decidable equality on `N_i`. -/
  [decEqNode : ∀ i, DecidableEq (Node i)]
  /-- Decidable equality on `B_i`. -/
  [decEqBox : ∀ i, DecidableEq (Box i)]
  /-- Box labelling `Y_i : B_i → {1, …, k}` (0-indexed as `Fin k`, so `0` is component `G¹`). -/
  boxLabel : ∀ i, Box i → Fin k
  /-- Unique entry node `o_i` of component `G^i` (`En_i = {o_i}`). -/
  entry : ∀ i, Node i
  /-- Exit nodes `Ex_i ⊆ N_i` of component `G^i`. -/
  exits : ∀ i, Finset (Node i)
  /-- First switching transition `s⁰_i : Sor_i → Dest_i`. -/
  s0 : ∀ i, {v : CompVertex Node Box boxLabel exits i // v.IsSource} →
    {v : CompVertex Node Box boxLabel exits i // v.IsDest (entry i)}
  /-- Second switching transition `s¹_i : Sor_i → Dest_i`. -/
  s1 : ∀ i, {v : CompVertex Node Box boxLabel exits i // v.IsSource} →
    {v : CompVertex Node Box boxLabel exits i // v.IsDest (entry i)}

namespace RecArrivalGraph

/-- Finiteness instance for nodes of component `i`. -/
instance instFintypeNode {k : ℕ} (G : RecArrivalGraph.{u} k) (i : Fin k) :
    Fintype (G.Node i) :=
  G.fintypeNode i

/-- Finiteness instance for boxes of component `i`. -/
instance instFintypeBox {k : ℕ} (G : RecArrivalGraph.{u} k) (i : Fin k) :
    Fintype (G.Box i) :=
  G.fintypeBox i

/-- Computable equality instance for nodes of component `i`. -/
instance instDecEqNode {k : ℕ} (G : RecArrivalGraph.{u} k) (i : Fin k) :
    DecidableEq (G.Node i) :=
  G.decEqNode i

/-- Computable equality instance for boxes of component `i`. -/
instance instDecEqBox {k : ℕ} (G : RecArrivalGraph.{u} k) (i : Fin k) :
    DecidableEq (G.Box i) :=
  G.decEqBox i

variable {k : ℕ} (G : RecArrivalGraph.{u} k)

/-- Vertices `V_i = N_i ∪ Port_i` of component `G^i`. -/
abbrev Vertex (i : Fin k) : Type u :=
  CompVertex G.Node G.Box G.boxLabel G.exits i

/-- Source vertices `Sor_i = (N_i \ Ex_i) ∪ Return_i` of component `G^i`. -/
abbrev Source (i : Fin k) : Type u :=
  {v : G.Vertex i // v.IsSource}

/-- Destination vertices `Dest_i = (N_i \ {o_i}) ∪ Call_i` of component `G^i`. -/
abbrev Dest (i : Fin k) : Type u :=
  {v : G.Vertex i // v.IsDest (G.entry i)}

/-- Exit node subtype `{d : N_i // d ∈ Ex_i}` of component `G^i`. -/
abbrev ExitNode (i : Fin k) : Type u :=
  {d : G.Node i // d ∈ G.exits i}

/-- Entry vertex `o_i ∈ V_i` of component `G^i`. -/
@[expose] def entryVertex (i : Fin k) : G.Vertex i :=
  .node (G.entry i)

theorem entryVertex_eq_node (i : Fin k) : G.entryVertex i = .node (G.entry i) := rfl

/-- Switching transition `s^σ_i : Sor_i → Dest_i` (`false` for `s⁰_i`, `true` for `s¹_i`). -/
@[expose]
def succ (i : Fin k) : Bool → G.Source i → G.Dest i
  | false => G.s0 i
  | true => G.s1 i

@[simp]
theorem succ_false (i : Fin k) : G.succ i false = G.s0 i := rfl

@[simp]
theorem succ_true (i : Fin k) : G.succ i true = G.s1 i := rfl

/-- Underlying transition relation `δ_i = {(u, σ, s^σ_i(u)) | u ∈ Sor_i, σ ∈ {0, 1}}`. -/
def transRel (i : Fin k) : Set (G.Vertex i × Bool × G.Vertex i) :=
  {t | ∃ hu : t.1.IsSource, t.2.2 = (G.succ i t.2.1 ⟨t.1, hu⟩).1}

/-- Canonical embedding of a single-entry `RecArrivalGraph k` into a `GenRecArrivalGraph k` with
`|En_j| = 1` for every `j : Fin k`. -/
def toGen : GenRecArrivalGraph.{u} k where
  Node := G.Node
  Box := G.Box
  boxLabel := G.boxLabel
  entries i := {G.entry i}
  exits := G.exits
  transRel i := {t | ∃ (u : G.Source i) (v : G.Dest i),
    v = G.succ i t.2.1 u ∧
    t.1 = (match u.1 with
      | .node n => .node n
      | .callPort b => .callPort b ⟨G.entry _, Finset.mem_singleton_self _⟩
      | .retPort b d => .retPort b d) ∧
    t.2.2 = (match v.1 with
      | .node n => .node n
      | .callPort b => .callPort b ⟨G.entry _, Finset.mem_singleton_self _⟩
      | .retPort b d => .retPort b d)}
  transRel_dom i _ σ _ := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, -, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · cases u <;> [exact hu; exact hu.elim; exact trivial]
    · cases v with
      | node n => exact fun h => hv (Finset.mem_singleton.mp h)
      | callPort _ => exact trivial
      | retPort _ _ => exact hv.elim
  transRel_unique i u hu σ := by
    let u' : G.Source i := match u, hu with
      | .node n, hn => ⟨.node n, hn⟩
      | .retPort b d, _ => ⟨.retPort b d, trivial⟩
    let mapV (w : G.Vertex i) : GenCompVertex G.Node G.Box G.boxLabel (fun j => {G.entry j})
        G.exits i :=
      match w with
      | .node n => .node n
      | .callPort b => .callPort b ⟨G.entry _, Finset.mem_singleton_self _⟩
      | .retPort b d => .retPort b d
    have hmap_inj : Function.Injective mapV := by
      intro a b h
      cases a <;> cases b <;> simp only [mapV, GenCompVertex.node.injEq,
        GenCompVertex.callPort.injEq, GenCompVertex.retPort.injEq, reduceCtorEq] at h
      · exact congrArg CompVertex.node h
      · exact congrArg CompVertex.callPort h.1
      · obtain ⟨rfl, hd⟩ := h
        exact congrArg (CompVertex.retPort _) (eq_of_heq hd)
    have hu_eq : u = mapV u'.1 := by
      cases u with
      | node n => rfl
      | callPort b o => exact hu.elim
      | retPort b d => rfl
    let v' := G.succ i σ u'
    have hv'_dest : (mapV v'.1).IsDest := by
      rcases v' with ⟨w, hw⟩
      cases w with
      | node n => exact fun h => hw (Finset.mem_singleton.mp h)
      | callPort _ => exact trivial
      | retPort _ _ => exact hw.elim
    refine ⟨mapV v'.1, ⟨hv'_dest, u', v', rfl, hu_eq, rfl⟩, ?_⟩
    rintro w ⟨_, u₂, v₂, hv₂, hu₂, hw₂⟩
    dsimp only at hv₂ hu₂ hw₂
    have hu_same : u₂ = u' := Subtype.ext (hmap_inj (hu₂.symm.trans hu_eq))
    rw [hw₂, hv₂, hu_same]

/-- Every component of `G.toGen` has singleton entry set (`|En_i| = 1`). -/
@[simp]
theorem toGen_entries_card (i : Fin k) : (G.toGen.entries i).card = 1 :=
  Finset.card_singleton (G.entry i)

/-- Component call graph edge set `E_C = {(i, j) | ∃ b ∈ B_i, j = Y_i(b)}`. -/
def callGraphEdges : Set (Fin k × Fin k) :=
  {p | ∃ b : G.Box p.1, p.2 = G.boxLabel p.1 b}

/-- Dead-end set `DE_i = {v ∈ Sor_i | s⁰_i(v) = s¹_i(v) = v} ∪ Ex_i` of component `G^i`. -/
def deadEnds (i : Fin k) : Set (G.Vertex i) :=
  {v | ∃ hv : v.IsSource, (G.s0 i ⟨v, hv⟩).1 = v ∧ (G.s1 i ⟨v, hv⟩).1 = v} ∪
    {v | v.IsExit}

/-- Switch position `q : Sor_i → Bool` on component `G^i`. -/
abbrev SwitchPos (i : Fin k) : Type u := G.Source i → Bool

/-- Initial switch position `q⁰_i(v) = false` on component `G^i`. -/
@[expose]
def initSwitch (i : Fin k) : G.SwitchPos i := Function.const _ false

@[simp]
theorem initSwitch_apply (i : Fin k) (u : G.Source i) : G.initSwitch i u = false := rfl

/-- Flip action `flip_i(v, q)` on component `G^i`. -/
@[expose]
def flip (i : Fin k) (u : G.Source i) (q : G.SwitchPos i) : G.SwitchPos i :=
  Function.update q u (!q u)

@[simp]
theorem flip_self (i : Fin k) (u : G.Source i) (q : G.SwitchPos i) :
    G.flip i u q u = !q u := by
  simp only [flip, Function.update_self]

@[simp]
theorem flip_of_ne (i : Fin k) {u w : G.Source i} (h : w ≠ u) (q : G.SwitchPos i) :
    G.flip i u q w = q w := by
  simp only [flip, Function.update_of_ne h]

/-- Well-formed call stack `β = (b_1, q_1) … (b_r, q_r) ∈ Γ_S` starting at component `root` and
reaching active component `curr`. -/
inductive CallStack (root : Fin k) : Fin k → Type u
  /-- Empty stack `ε`. -/
  | nil : CallStack root root
  /-- Frame `(b, q)` pushed from component `j` onto `prev`, calling `Y_j(b)`. -/
  | snoc {j : Fin k} (prev : CallStack root j) (box : G.Box j) (savedSwitch : G.SwitchPos j) :
      CallStack root (G.boxLabel j box)

namespace CallStack

variable {G}

/-- Stack depth `|β| = r`. -/
@[expose]
def depth {r c : Fin k} : G.CallStack r c → ℕ
  | .nil => 0
  | .snoc prev _ _ => prev.depth + 1

@[simp]
theorem depth_nil (r : Fin k) : (CallStack.nil (G := G) (root := r)).depth = 0 := rfl

@[simp]
theorem depth_snoc {r j : Fin k} (prev : G.CallStack r j) (b : G.Box j) (q : G.SwitchPos j) :
    (prev.snoc b q).depth = prev.depth + 1 := rfl

/-- A stack of depth `0` has `curr = root` and equals `.nil`. -/
theorem eq_nil_of_depth_eq_zero {r c : Fin k} (β : G.CallStack r c) (h : β.depth = 0) :
    ∃ hc : r = c, β = hc ▸ .nil := by
  cases β with
  | nil => exact ⟨rfl, rfl⟩
  | snoc _ _ _ => simp only [depth_snoc, Nat.add_one_ne_zero] at h

/-- Concatenation `β₁ ++ β₂` of compatible well-formed call stacks. -/
@[expose]
def append {r₁ r₂ r₃ : Fin k} (β₁ : G.CallStack r₁ r₂) :
    G.CallStack r₂ r₃ → G.CallStack r₁ r₃
  | .nil => β₁
  | .snoc prev b q => .snoc (β₁.append prev) b q

@[simp]
theorem append_nil {r₁ r₂ : Fin k} (β₁ : G.CallStack r₁ r₂) : β₁.append .nil = β₁ := rfl

@[simp]
theorem nil_append {r₁ r₂ : Fin k} (β : G.CallStack r₁ r₂) :
    (CallStack.nil (G := G)).append β = β := by
  induction β with
  | nil => rfl
  | snoc prev b q ih => simp only [append, ih]

@[simp]
theorem append_snoc {r₁ r₂ j : Fin k} (β₁ : G.CallStack r₁ r₂) (β₂ : G.CallStack r₂ j)
    (b : G.Box j) (q : G.SwitchPos j) :
    β₁.append (β₂.snoc b q) = (β₁.append β₂).snoc b q := rfl

@[simp]
theorem depth_append {r₁ r₂ r₃ : Fin k} (β₁ : G.CallStack r₁ r₂) (β₂ : G.CallStack r₂ r₃) :
    (β₁.append β₂).depth = β₁.depth + β₂.depth := by
  induction β₂ with
  | nil => simp only [append_nil, depth_nil, add_zero]
  | snoc prev b q ih => simp only [append_snoc, depth_snoc, ih, Nat.add_assoc]

theorem append_assoc {r₁ r₂ r₃ r₄ : Fin k} (β₁ : G.CallStack r₁ r₂) (β₂ : G.CallStack r₂ r₃)
    (β₃ : G.CallStack r₃ r₄) :
    (β₁.append β₂).append β₃ = β₁.append (β₂.append β₃) := by
  induction β₃ with
  | nil => rfl
  | snoc _ _ _ ih => simp only [append_snoc, ih]

/-- Component call-stack sequence `(c_1, …, c_r, c_{r+1})` of length `|β| + 1`. -/
def compSeq {r c : Fin k} : G.CallStack r c → List (Fin k)
  | .nil => [r]
  | .snoc prev b _ => prev.compSeq ++ [G.boxLabel _ b]

@[simp]
theorem length_compSeq {r c : Fin k} (β : G.CallStack r c) :
    β.compSeq.length = β.depth + 1 := by
  induction β with
  | nil => rfl
  | snoc prev b q ih => simp only [compSeq, List.length_append, ih, List.length_singleton,
      depth_snoc]

end CallStack

/-- Well-formed state `γ = (β, (v, q)) ∈ Γ` anchored at bottom-of-stack component `root`. -/
structure State (root : Fin k) where
  /-- Current active component `c_{r+1} ∈ [k]`. -/
  curr : Fin k
  /-- Well-formed call stack `β ∈ Γ_S` from `root` to `curr`. -/
  stack : G.CallStack root curr
  /-- Current vertex `v ∈ V_{curr}`. -/
  vertex : G.Vertex curr
  /-- Current switch position `q ∈ Q_{curr}`. -/
  switch : G.SwitchPos curr

/-- Initial state `(ε, (o_j, q⁰_j))` of component `G^j`. -/
@[expose]
def initState (j : Fin k) : G.State j :=
  ⟨j, .nil, .node (G.entry j), G.initSwitch j⟩

theorem initState_eq_mk (j : Fin k) :
    G.initState j = ⟨j, .nil, .node (G.entry j), G.initSwitch j⟩ := rfl

@[simp] theorem initState_curr (j : Fin k) : (G.initState j).curr = j := rfl
@[simp] theorem initState_stack (j : Fin k) : (G.initState j).stack = .nil := rfl
@[simp] theorem initState_vertex (j : Fin k) : (G.initState j).vertex = .node (G.entry j) := rfl
@[simp] theorem initState_switch (j : Fin k) : (G.initState j).switch = G.initSwitch j := rfl

/-- Predicate stating that `γ : G.State j` has terminated at a top-level exit `(ε, (d, q))` with
`d ∈ Ex_j`. -/
@[expose]
def State.IsRootExit {G : RecArrivalGraph.{u} k} {j : Fin k} (γ : G.State j) : Prop :=
  γ.stack.depth = 0 ∧ γ.vertex.IsExit

/-- Prepend a prefix stack `β₀ : CallStack r₁ r₂` onto a state `γ : State r₂`. -/
@[expose]
def pushPrefix {r₁ r₂ : Fin k} (β₀ : G.CallStack r₁ r₂) (γ : G.State r₂) : G.State r₁ :=
  ⟨γ.curr, β₀.append γ.stack, γ.vertex, γ.switch⟩

theorem pushPrefix_mk {r₁ r₂ c : Fin k} (β₀ : G.CallStack r₁ r₂) (s : G.CallStack r₂ c)
    (v : G.Vertex c) (q : G.SwitchPos c) :
    G.pushPrefix β₀ ⟨c, s, v, q⟩ = ⟨c, β₀.append s, v, q⟩ := rfl

@[simp] theorem pushPrefix_curr {r₁ r₂ : Fin k} (β₀ : G.CallStack r₁ r₂) (γ : G.State r₂) :
    (G.pushPrefix β₀ γ).curr = γ.curr := rfl

@[simp] theorem pushPrefix_stack {r₁ r₂ : Fin k} (β₀ : G.CallStack r₁ r₂) (γ : G.State r₂) :
    (G.pushPrefix β₀ γ).stack = β₀.append γ.stack := rfl

@[simp] theorem pushPrefix_vertex {r₁ r₂ : Fin k} (β₀ : G.CallStack r₁ r₂) (γ : G.State r₂) :
    (G.pushPrefix β₀ γ).vertex = γ.vertex := rfl

@[simp] theorem pushPrefix_switch {r₁ r₂ : Fin k} (β₀ : G.CallStack r₁ r₂) (γ : G.State r₂) :
    (G.pushPrefix β₀ γ).switch = γ.switch := rfl

@[simp]
theorem pushPrefix_nil {r : Fin k} (γ : G.State r) : G.pushPrefix .nil γ = γ := by
  cases γ; simp only [pushPrefix, CallStack.nil_append]

theorem pushPrefix_pushPrefix {r₁ r₂ r₃ : Fin k} (β₁ : G.CallStack r₁ r₂)
    (β₂ : G.CallStack r₂ r₃) (γ : G.State r₃) :
    G.pushPrefix β₁ (G.pushPrefix β₂ γ) = G.pushPrefix (β₁.append β₂) γ := by
  cases γ; simp only [pushPrefix, CallStack.append_assoc]

theorem pushPrefix_stack_depth {r₁ r₂ : Fin k} (β₀ : G.CallStack r₁ r₂) (γ : G.State r₂) :
    (G.pushPrefix β₀ γ).stack.depth = β₀.depth + γ.stack.depth :=
  CallStack.depth_append β₀ γ.stack

/-- Left cancellation of `CallStack.append`. -/
theorem pushPrefix_inj_stack {r₁ r₂ c : Fin k} (β₀ : G.CallStack r₁ r₂) :
    ∀ (s₁ s₂ : G.CallStack r₂ c), β₀.append s₁ = β₀.append s₂ → s₁ = s₂ := by
  let popFrame : ∀ {a z : Fin k}, G.CallStack a z →
      Option (Σ j : Fin k, G.CallStack a j × G.Box j × G.SwitchPos j)
    | _, _, .nil => none
    | _, _, .snoc p b q => some ⟨_, (p, b, q)⟩
  suffices ∀ (d : ℕ) {c₁ c₂ : Fin k} (s₁ : G.CallStack r₂ c₁) (s₂ : G.CallStack r₂ c₂),
      s₁.depth = d → c₁ = c₂ → HEq (β₀.append s₁) (β₀.append s₂) → HEq s₁ s₂ from
    fun s₁ s₂ h => eq_of_heq (this s₁.depth s₁ s₂ rfl rfl (heq_of_eq h))
  intro d
  induction d with
  | zero =>
    intro c₁ c₂ s₁ s₂ hd1 hc hh
    cases hc
    obtain ⟨rfl, rfl⟩ := CallStack.eq_nil_of_depth_eq_zero s₁ hd1
    have hd := congrArg CallStack.depth (eq_of_heq hh)
    simp only [CallStack.append_nil, CallStack.depth_append] at hd
    obtain ⟨_, rfl⟩ := CallStack.eq_nil_of_depth_eq_zero s₂ (by omega)
    exact .rfl
  | succ d ih =>
    intro c₁ c₂ s₁ s₂ hd1 hc hh
    cases s₁ with
    | nil => cases hd1
    | @snoc j₁ p₁ b₁ q₁ =>
      cases s₂ with
      | nil =>
        cases hc
        have hd := congrArg CallStack.depth (eq_of_heq hh)
        simp only [CallStack.append_snoc, CallStack.append_nil, CallStack.depth_snoc,
          CallStack.depth_append] at hd
        omega
      | @snoc j₂ p₂ b₂ q₂ =>
        have hpop_aux : ∀ {c₁ c₂ : Fin k} (x₁ : G.CallStack r₁ c₁) (x₂ : G.CallStack r₁ c₂),
            c₁ = c₂ → HEq x₁ x₂ → popFrame x₁ = popFrame x₂ := by
          intro c₁ c₂ x₁ x₂ hc' h; subst hc'; cases eq_of_heq h; rfl
        have hpop := hpop_aux _ _ hc hh
        dsimp only [CallStack.append, popFrame] at hpop
        injection hpop with hsig
        injection hsig with hj hrest
        subst hj
        obtain ⟨hp, hbq⟩ := Prod.mk.inj (eq_of_heq hrest)
        obtain ⟨hb, hq⟩ := Prod.mk.inj hbq
        subst hb hq
        have hp_eq : p₁ = p₂ :=
          eq_of_heq (ih p₁ p₂ (Nat.succ.inj hd1) rfl (heq_of_eq hp))
        subst hp_eq
        exact .rfl

/-- Deterministic one-step transition function `δ : Γ → Γ` (`local-rec-arrival.tex:52-58`). -/
@[expose]
def step {root : Fin k} (γ : G.State root) : G.State root :=
  match γ with
  | ⟨curr, stack, .node n, sw⟩ =>
    if hn : n ∈ G.exits curr then
      match stack with
      | .nil => ⟨root, .nil, .node n, sw⟩
      | .snoc prev b qPrev => ⟨_, prev, .retPort b ⟨n, hn⟩, qPrev⟩
    else
      let u : G.Source curr := ⟨.node n, hn⟩
      ⟨curr, stack, (G.succ curr (sw u) u).1, G.flip curr u sw⟩
  | ⟨curr, stack, .callPort b, sw⟩ =>
    ⟨G.boxLabel curr b, stack.snoc b sw, .node (G.entry (G.boxLabel curr b)),
      G.initSwitch (G.boxLabel curr b)⟩
  | ⟨curr, stack, .retPort b d, sw⟩ =>
    let u : G.Source curr := ⟨.retPort b d, trivial⟩
    ⟨curr, stack, (G.succ curr (sw u) u).1, G.flip curr u sw⟩

theorem step_apply {root : Fin k} (γ : G.State root) :
    G.step γ = match γ with
      | ⟨curr, stack, .node n, sw⟩ =>
        if hn : n ∈ G.exits curr then
          match stack with
          | .nil => ⟨root, .nil, .node n, sw⟩
          | .snoc prev b qPrev => ⟨_, prev, .retPort b ⟨n, hn⟩, qPrev⟩
        else
          let u : G.Source curr := ⟨.node n, hn⟩
          ⟨curr, stack, (G.succ curr (sw u) u).1, G.flip curr u sw⟩
      | ⟨curr, stack, .callPort b, sw⟩ =>
        ⟨G.boxLabel curr b, stack.snoc b sw, .node (G.entry (G.boxLabel curr b)),
          G.initSwitch (G.boxLabel curr b)⟩
      | ⟨curr, stack, .retPort b d, sw⟩ =>
        let u : G.Source curr := ⟨.retPort b d, trivial⟩
        ⟨curr, stack, (G.succ curr (sw u) u).1, G.flip curr u sw⟩ := rfl

theorem step_node_nil_of_mem {r : Fin k} {n : G.Node r} (hn : n ∈ G.exits r)
    (sw : G.SwitchPos r) :
    G.step ⟨r, .nil, .node n, sw⟩ = ⟨r, .nil, .node n, sw⟩ := by
  simp only [step, hn, ↓reduceDIte]

theorem step_node_snoc_of_mem {r j : Fin k} (prev : G.CallStack r j) (b : G.Box j)
    (qPrev : G.SwitchPos j) {n : G.Node (G.boxLabel j b)}
    (hn : n ∈ G.exits (G.boxLabel j b)) (sw : G.SwitchPos (G.boxLabel j b)) :
    G.step ⟨G.boxLabel j b, prev.snoc b qPrev, .node n, sw⟩ =
      ⟨j, prev, .retPort b ⟨n, hn⟩, qPrev⟩ := by
  simp only [step, hn, ↓reduceDIte]

theorem step_node_of_notMem {r curr : Fin k} (stack : G.CallStack r curr) {n : G.Node curr}
    (hn : n ∉ G.exits curr) (sw : G.SwitchPos curr) :
    G.step ⟨curr, stack, .node n, sw⟩ =
      ⟨curr, stack, (G.succ curr (sw ⟨.node n, hn⟩) ⟨.node n, hn⟩).1,
        G.flip curr ⟨.node n, hn⟩ sw⟩ := by
  simp only [step, hn, ↓reduceDIte]

theorem step_callPort {r curr : Fin k} (stack : G.CallStack r curr) (b : G.Box curr)
    (sw : G.SwitchPos curr) :
    G.step ⟨curr, stack, .callPort b, sw⟩ =
      ⟨G.boxLabel curr b, stack.snoc b sw, .node (G.entry (G.boxLabel curr b)),
        G.initSwitch (G.boxLabel curr b)⟩ := rfl

theorem step_retPort {r curr : Fin k} (stack : G.CallStack r curr) (b : G.Box curr)
    (d : G.ExitNode (G.boxLabel curr b)) (sw : G.SwitchPos curr) :
    G.step ⟨curr, stack, .retPort b d, sw⟩ =
      ⟨curr, stack, (G.succ curr (sw ⟨.retPort b d, trivial⟩) ⟨.retPort b d, trivial⟩).1,
        G.flip curr ⟨.retPort b d, trivial⟩ sw⟩ := rfl

/-- Run `RUN^∞(G, (o_j, q⁰_j))` starting from component `G^j`'s initial state `(ε, (o_j, q⁰_j))`. -/
@[expose]
def compRun (j : Fin k) (t : ℕ) : G.State j :=
  G.step^[t] (G.initState j)

theorem compRun_eq_iterate (j : Fin k) (t : ℕ) : G.compRun j t = G.step^[t] (G.initState j) := rfl

@[simp]
theorem compRun_zero (j : Fin k) : G.compRun j 0 = G.initState j := rfl

theorem compRun_succ (j : Fin k) (t : ℕ) : G.compRun j (t + 1) = G.step (G.compRun j t) :=
  Function.iterate_succ_apply' G.step t (G.initState j)

/-- Canonical run `RUN^∞(G)` from initial component `G¹` (`0 : Fin k` when `k ≥ 1`). -/
@[expose]
def mainRun [NeZero k] (t : ℕ) : G.State 0 :=
  G.compRun 0 t

theorem mainRun_eq_compRun [NeZero k] (t : ℕ) : G.mainRun t = G.compRun 0 t := rfl

@[simp] theorem mainRun_zero [NeZero k] : G.mainRun 0 = G.initState 0 := rfl

theorem mainRun_succ [NeZero k] (t : ℕ) : G.mainRun (t + 1) = G.step (G.mainRun t) :=
  G.compRun_succ 0 t

/-- Top-level exit states `(ε, (d, q))` with `d ∈ Ex_j` are fixed points of `step`. -/
theorem step_eq_self_of_isRootExit {j : Fin k} {γ : G.State j} (h : γ.IsRootExit) :
    G.step γ = γ := by
  rcases γ with ⟨curr, stack, v, q⟩
  obtain ⟨hd, hex⟩ := h
  cases stack with
  | nil =>
    cases v with
    | node n =>
      dsimp only [CompVertex.IsExit] at hex
      simp only [step, hex, ↓reduceDIte]
    | callPort _ => exact hex.elim
    | retPort _ _ => exact hex.elim
  | snoc _ _ _ => simp only [CallStack.depth_snoc, Nat.add_one_ne_zero] at hd

/-- Component `G^j`'s run *terminates at* exit `d ∈ Ex_j` (`local-rec-arrival.tex:60`). -/
@[expose] def CompTerminatesAt (j : Fin k) (d : G.Node j) : Prop :=
  d ∈ G.exits j ∧ ∃ t : ℕ, ∀ i ≥ t, ∃ q : G.SwitchPos j,
    G.compRun j i = ⟨j, .nil, .node d, q⟩

/-- Component `G^j`'s run *terminates* (at some exit `d ∈ Ex_j`). -/
@[expose] def CompTerminates (j : Fin k) : Prop :=
  ∃ d : G.Node j, G.CompTerminatesAt j d

/-- Canonical termination predicate on `G` from `G¹` (`0 : Fin k`) at exit `d`
(`prob:loc:gen-local-term-refined`, `local-rec-arrival.tex:64-67`). -/
@[expose] def TerminatesAt [NeZero k] (d : G.Node 0) : Prop :=
  G.CompTerminatesAt 0 d

/-- The canonical run on `G` terminates at some exit of `G¹`. -/
@[expose] def Terminates [NeZero k] : Prop :=
  G.CompTerminates 0

/-- Termination time `T ∈ ℕ∞` of `G` from `G¹` (`local-rec-arrival.tex:60`). -/
noncomputable def terminationTime [NeZero k] : ℕ∞ :=
  sInf {(t : ℕ∞) | ∃ n : ℕ, t = n ∧ ∀ i ≥ n, (G.mainRun i).IsRootExit}

/-- The canonical run on `G` hits state `γ : G.State 0`. -/
@[expose] def HitsState [NeZero k] (γ : G.State 0) : Prop :=
  ∃ t : ℕ, G.mainRun t = γ

/-- The canonical run on `G` hits vertex `v ∈ V_l` (`local-rec-arrival.tex:60`). -/
def HitsVertex [NeZero k] (l : Fin k) (v : G.Vertex l) : Prop :=
  ∃ (t : ℕ) (β : G.CallStack 0 l) (q : G.SwitchPos l), G.mainRun t = ⟨l, β, v, q⟩

/-- Reaching any `IsRootExit` state at time `t` fixes the state for all `i ≥ t`. -/
theorem compRun_eq_of_isRootExit {j : Fin k} {t : ℕ} (ht : (G.compRun j t).IsRootExit)
    {i : ℕ} (hi : t ≤ i) : G.compRun j i = G.compRun j t := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [compRun_succ, ih, G.step_eq_self_of_isRootExit ht]

/-- `CompTerminates j` holds iff some time `t` satisfies `(compRun j t).IsRootExit`. -/
theorem compTerminates_iff_exists_isRootExit (j : Fin k) :
    G.CompTerminates j ↔ ∃ t : ℕ, (G.compRun j t).IsRootExit := by
  constructor
  · rintro ⟨d, hd, t, ht⟩
    obtain ⟨q, hq⟩ := ht t le_rfl
    exact ⟨t, by rw [hq]; exact ⟨rfl, hd⟩⟩
  · rintro ⟨t, ht⟩
    have hstay := fun i hi => G.compRun_eq_of_isRootExit ht (i := i) hi
    rcases hγ : G.compRun j t with ⟨curr, stack, v, q⟩
    rw [hγ] at ht hstay
    obtain ⟨hdep, hex⟩ := ht
    cases stack with
    | nil =>
      cases v with
      | node d =>
        exact ⟨d, hex, t, fun i hi => ⟨q, hstay i hi⟩⟩
      | callPort _ => exact hex.elim
      | retPort _ _ => exact hex.elim
    | snoc _ _ _ => simp only [CallStack.depth_snoc, Nat.add_one_ne_zero] at hdep

/-- Termination exit of `compRun j` is unique. -/
theorem compTerminatesAt_unique {j : Fin k} {d₁ d₂ : G.Node j}
    (h₁ : G.CompTerminatesAt j d₁) (h₂ : G.CompTerminatesAt j d₂) : d₁ = d₂ := by
  obtain ⟨-, t₁, ht₁⟩ := h₁
  obtain ⟨-, t₂, ht₂⟩ := h₂
  obtain ⟨q₁, hq₁⟩ := ht₁ (max t₁ t₂) (le_max_left _ _)
  obtain ⟨q₂, hq₂⟩ := ht₂ (max t₁ t₂) (le_max_right _ _)
  have := hq₁.symm.trans hq₂
  injection this with _ _ hv _
  cases hv; rfl

/-- First exit time `T_j : ℕ` of a terminating component `G^j`. -/
noncomputable def firstExitTime {j : Fin k} (h : G.CompTerminates j) : ℕ :=
  by classical exact Nat.find ((G.compTerminates_iff_exists_isRootExit j).mp h)

theorem firstExitTime_isRootExit {j : Fin k} (h : G.CompTerminates j) :
    (G.compRun j (G.firstExitTime h)).IsRootExit := by
  classical exact Nat.find_spec ((G.compTerminates_iff_exists_isRootExit j).mp h)

theorem not_isRootExit_of_lt_firstExitTime {j : Fin k} (h : G.CompTerminates j) {s : ℕ}
    (hs : s < G.firstExitTime h) : ¬(G.compRun j s).IsRootExit := by
  classical exact Nat.find_min ((G.compTerminates_iff_exists_isRootExit j).mp h) hs

/-- Unique exit node `d_j ∈ Ex_j` reached by a terminating component `G^j`. -/
noncomputable def exitOf {j : Fin k} (h : G.CompTerminates j) : G.ExitNode j :=
  by classical exact
    have hex : ∃ d : G.ExitNode j, ∃ q : G.SwitchPos j,
        G.compRun j (G.firstExitTime h) = ⟨j, .nil, .node d.1, q⟩ := by
      have hre := G.firstExitTime_isRootExit h
      rcases hγ : G.compRun j (G.firstExitTime h) with ⟨curr, stack, v, q⟩
      rw [hγ] at hre
      cases stack with
      | nil =>
        cases v with
        | node d => exact ⟨⟨d, hre.2⟩, q, rfl⟩
        | callPort _ => exact hre.2.elim
        | retPort _ _ => exact hre.2.elim
      | snoc _ _ _ => exact (Nat.succ_ne_zero _ hre.1).elim
    hex.choose

theorem compRun_firstExitTime {j : Fin k} (h : G.CompTerminates j) :
    ∃ q : G.SwitchPos j,
      G.compRun j (G.firstExitTime h) = ⟨j, .nil, .node (G.exitOf h).1, q⟩ := by
  classical
  have hex : ∃ d : G.ExitNode j, ∃ q : G.SwitchPos j,
      G.compRun j (G.firstExitTime h) = ⟨j, .nil, .node d.1, q⟩ := by
    have hre := G.firstExitTime_isRootExit h
    rcases hγ : G.compRun j (G.firstExitTime h) with ⟨curr, stack, v, q⟩
    rw [hγ] at hre
    cases stack with
    | nil =>
      cases v with
      | node d => exact ⟨⟨d, hre.2⟩, q, rfl⟩
      | callPort _ => exact hre.2.elim
      | retPort _ _ => exact hre.2.elim
    | snoc _ _ _ => exact (Nat.succ_ne_zero _ hre.1).elim
  exact hex.choose_spec

theorem compTerminatesAt_exitOf {j : Fin k} (h : G.CompTerminates j) :
    G.CompTerminatesAt j (G.exitOf h).1 := by
  obtain ⟨q, hq⟩ := G.compRun_firstExitTime h
  exact ⟨(G.exitOf h).2, G.firstExitTime h, fun i hi =>
    ⟨q, (G.compRun_eq_of_isRootExit (G.firstExitTime_isRootExit h) hi).trans hq⟩⟩

/-! ### 3. Stack-Prefix Invariance (Context-Freeness) and Recursion Depth Bound -/

/-- **One-step stack-prefix invariance:** as long as `γ : G.State r₂` is not a top-level exit,
`step` commutes with prepending any call stack `β₀ : CallStack r₁ r₂`. -/
theorem step_pushPrefix {r₁ r₂ : Fin k} (β₀ : G.CallStack r₁ r₂) {γ : G.State r₂}
    (h : ¬γ.IsRootExit) :
    G.step (G.pushPrefix β₀ γ) = G.pushPrefix β₀ (G.step γ) := by
  rcases γ with ⟨curr, stack, v, q⟩
  cases v with
  | node n =>
    by_cases hn : n ∈ G.exits curr
    · cases stack with
      | nil => exact (h ⟨rfl, hn⟩).elim
      | snoc prev b qPrev =>
        dsimp only [pushPrefix, CallStack.append]
        rw [G.step_node_snoc_of_mem _ b qPrev hn, G.step_node_snoc_of_mem prev b qPrev hn]
    · dsimp only [pushPrefix]
      rw [G.step_node_of_notMem _ hn, G.step_node_of_notMem _ hn]
  | callPort b => simp only [pushPrefix, step, CallStack.append_snoc]
  | retPort b d => simp only [pushPrefix, step]

/-- **Multi-step stack-prefix invariance:** if `compRun r₂ u` never hits a top-level exit for
`u < s`, then iterating `step` `s` times from `pushPrefix β₀ (initState r₂)` equals
`pushPrefix β₀ (compRun r₂ s)`. -/
theorem step_iter_pushPrefix {r₁ r₂ : Fin k} (β₀ : G.CallStack r₁ r₂) {s : ℕ}
    (h : ∀ u < s, ¬(G.compRun r₂ u).IsRootExit) :
    G.step^[s] (G.pushPrefix β₀ (G.initState r₂)) = G.pushPrefix β₀ (G.compRun r₂ s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih (fun u hu => h u (by omega)),
      G.step_pushPrefix β₀ (h s (by omega)), ← compRun_succ]

/-- **Sub-call return law:** from a call-port state `⟨j, β, .callPort b, q⟩` whose callee
`c = Y_j(b)` terminates at first exit time `T_c = firstExitTime hc` and exit `d = exitOf hc`,
the run returns to `⟨j, β, .retPort b d, q⟩` in exactly `T_c + 2` steps, maintaining stack depth
strictly above `|β|` throughout `1 ≤ m ≤ T_c + 1`. -/
theorem step_iter_callPort_return {r j : Fin k} (β : G.CallStack r j) (b : G.Box j)
    (q : G.SwitchPos j) (hc : G.CompTerminates (G.boxLabel j b)) :
    G.step^[G.firstExitTime hc + 2] ⟨j, β, .callPort b, q⟩ =
        ⟨j, β, .retPort b (G.exitOf hc), q⟩ ∧
      ∀ m, 1 ≤ m → m ≤ G.firstExitTime hc + 1 →
        β.depth < (G.step^[m] ⟨j, β, .callPort b, q⟩).stack.depth := by
  set c := G.boxLabel j b
  set T := G.firstExitTime hc
  have h1 : G.step ⟨j, β, .callPort b, q⟩ = G.pushPrefix (β.snoc b q) (G.initState c) := rfl
  have hmid : ∀ s ≤ T, G.step^[s + 1] ⟨j, β, .callPort b, q⟩ =
      G.pushPrefix (β.snoc b q) (G.compRun c s) := by
    intro s hs
    rw [Function.iterate_succ_apply, h1]
    exact G.step_iter_pushPrefix (β.snoc b q) fun u hu =>
      G.not_isRootExit_of_lt_firstExitTime hc (by omega)
  refine ⟨?_, fun m hm1 hm2 => ?_⟩
  · rw [show T + 2 = (T + 1) + 1 by omega, Function.iterate_succ_apply', hmid T le_rfl]
    obtain ⟨qExit, hqExit⟩ := G.compRun_firstExitTime hc
    rw [hqExit]
    exact G.step_node_snoc_of_mem β b q (G.exitOf hc).2 qExit
  · obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
    rw [hmid s (by omega), pushPrefix_stack_depth, CallStack.depth_snoc]
    omega

/-- **Sub-call divergence law:** if a call-port state `⟨j, β, .callPort b, q⟩` invokes a
non-terminating component `c = Y_j(b)`, then every future state strictly extends `β` (stack depth
`≥ |β| + 1`). -/
theorem step_iter_callPort_diverge {r j : Fin k} (β : G.CallStack r j) (b : G.Box j)
    (q : G.SwitchPos j) (hnc : ¬G.CompTerminates (G.boxLabel j b)) {m : ℕ} (hm : 1 ≤ m) :
    G.step^[m] ⟨j, β, .callPort b, q⟩ =
      G.pushPrefix (β.snoc b q) (G.compRun (G.boxLabel j b) (m - 1)) := by
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, Function.iterate_succ_apply]
  change G.step^[s] (G.pushPrefix (β.snoc b q) (G.initState _)) = _
  exact G.step_iter_pushPrefix (β.snoc b q) fun u _ hre =>
    hnc ((G.compTerminates_iff_exists_isRootExit _).mpr ⟨u, hre⟩)

/-- **Strict decrease of `firstExitTime` across active calls:** if `compRun j s` reaches a
top-level call port `(ε, (.callPort b, q))` before terminating and `G^j` terminates, then
`G^{Y_j(b)}` also terminates and `firstExitTime (Y_j(b)) + 2 ≤ firstExitTime j`. -/
theorem firstExitTime_callee_lt {j : Fin k} {s : ℕ} {b : G.Box j} {q : G.SwitchPos j}
    (hcall : G.compRun j s = ⟨j, .nil, .callPort b, q⟩)
    (hpre : ∀ u < s, ¬(G.compRun j u).IsRootExit)
    (hj : G.CompTerminates j) :
    ∃ hc : G.CompTerminates (G.boxLabel j b), G.firstExitTime hc + 2 ≤ G.firstExitTime hj := by
  have hs_lt : s < G.firstExitTime hj := by
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hgt | heq
    · exact hpre _ hgt (G.firstExitTime_isRootExit hj)
    · have hre := G.firstExitTime_isRootExit hj
      rw [heq, hcall] at hre
      exact hre.2
  have hshift : ∀ m, G.compRun j (s + m) = G.step^[m] ⟨j, .nil, .callPort b, q⟩ := by
    intro m
    rw [compRun, Nat.add_comm, Function.iterate_add_apply, ← compRun, hcall]
  have hc : G.CompTerminates (G.boxLabel j b) := by
    by_contra hnc
    have hm : 1 ≤ G.firstExitTime hj - s := by omega
    have hstate := G.step_iter_callPort_diverge .nil b q hnc hm
    rw [← hshift, show s + (G.firstExitTime hj - s) = G.firstExitTime hj by omega] at hstate
    have hdep := (G.firstExitTime_isRootExit hj).1
    rw [hstate, pushPrefix_stack_depth, CallStack.depth_snoc, CallStack.depth_nil] at hdep
    omega
  refine ⟨hc, ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨-, hdepth⟩ := G.step_iter_callPort_return .nil b q hc
  have hpos := hdepth (G.firstExitTime hj - s) (by omega) (by omega)
  rw [← hshift, show s + (G.firstExitTime hj - s) = G.firstExitTime hj by omega,
    CallStack.depth_nil] at hpos
  have hzero := (G.firstExitTime_isRootExit hj).1
  omega

/-- Inductive predicate characterizing active call stacks arising along `compRun r`: each frame
`(b, q)` from `j` to `Y_j(b)` was pushed at a top-level call-port state of `compRun j` prior to
termination of `G^j`. -/
inductive ActiveStack : ∀ {r c : Fin k}, G.CallStack r c → Prop
  /-- The empty call stack is active. -/
  | nil (r : Fin k) : ActiveStack (.nil : G.CallStack r r)
  /-- Pushing `(b, q)` from a pre-exit top-level call-port state of `compRun j` preserves
  activity. -/
  | snoc {r j : Fin k} {β : G.CallStack r j} (b : G.Box j) (q : G.SwitchPos j) :
      ActiveStack β →
      (∃ s : ℕ, (∀ u < s, ¬(G.compRun j u).IsRootExit) ∧
        G.compRun j s = ⟨j, .nil, .callPort b, q⟩) →
      ActiveStack (β.snoc b q)

/-- **Fundamental context-freeness theorem for Recursive Arrival runs:** at every step `t : ℕ`,
`compRun r t` decomposes as `pushPrefix β (compRun c s)` where `β : CallStack r c` is an
`ActiveStack`, `compRun c s` is at empty stack (`depth = 0`), and no `u < s` is a top-level exit
of `G^c`. -/
theorem compRun_decompose (r : Fin k) (t : ℕ) :
    ∃ (c : Fin k) (β : G.CallStack r c) (s : ℕ),
      G.ActiveStack β ∧ (∀ u < s, ¬(G.compRun c u).IsRootExit) ∧
      (G.compRun c s).stack.depth = 0 ∧
      G.compRun r t = G.pushPrefix β (G.compRun c s) := by
  induction t with
  | zero =>
    exact ⟨r, .nil, 0, .nil r, fun _ h => (Nat.not_lt_zero _ h).elim, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨c, β, s, hact, hpre, hdep, hγ⟩ := ih
    rw [compRun_succ, hγ]
    rcases hcs : G.compRun c s with ⟨c', stk, v, q⟩
    rw [hcs] at hdep
    cases stk with
    | snoc _ _ _ => simp only [CallStack.depth_snoc, Nat.add_one_ne_zero] at hdep
    | nil =>
      have hnot_re_step : ¬(⟨c, .nil, v, q⟩ : G.State c).IsRootExit →
          ∀ u < s + 1, ¬(G.compRun c u).IsRootExit := by
        intro hn u hu
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hu) with hlt | rfl
        · exact hpre u hlt
        · rwa [hcs]
      cases v with
      | node n =>
        by_cases hn : n ∈ G.exits c
        · cases hact with
          | nil =>
            refine ⟨_, .nil, s, .nil _, hpre, by rw [hcs]; rfl, ?_⟩
            rw [hcs]; exact G.step_node_nil_of_mem hn q
          | @snoc j β₀ b₀ q₀ hact₀ hcall₀ =>
            obtain ⟨s₀, hpre₀, hs₀⟩ := hcall₀
            have hc_term : G.CompTerminates (G.boxLabel j b₀) :=
              (G.compTerminates_iff_exists_isRootExit _).mpr ⟨s, by rw [hcs]; exact ⟨rfl, hn⟩⟩
            have hT_eq : G.firstExitTime hc_term = s := by
              apply Nat.le_antisymm
              · exact Nat.le_of_not_lt fun hgt =>
                  G.not_isRootExit_of_lt_firstExitTime hc_term hgt (by rw [hcs]; exact ⟨rfl, hn⟩)
              · exact Nat.le_of_not_lt fun hgt =>
                  hpre _ hgt (G.firstExitTime_isRootExit hc_term)
            have hd_eq : G.exitOf hc_term = ⟨n, hn⟩ := by
              apply Subtype.ext
              obtain ⟨qE, hqE⟩ := G.compRun_firstExitTime hc_term
              rw [hT_eq, hcs] at hqE
              injection hqE with _ _ hv _
              cases hv; rfl
            obtain ⟨hret, hpos⟩ := G.step_iter_callPort_return .nil b₀ q₀ hc_term
            have hshift : ∀ m, G.compRun j (s₀ + m) =
                G.step^[m] ⟨j, .nil, .callPort b₀, q₀⟩ := by
              intro m
              rw [compRun, Nat.add_comm, Function.iterate_add_apply, ← compRun, hs₀]
            have hland : G.compRun j (s₀ + (s + 2)) = ⟨j, .nil, .retPort b₀ ⟨n, hn⟩, q₀⟩ := by
              rw [hshift, ← hT_eq, hret, hd_eq]
            have hpre_new : ∀ u < s₀ + (s + 2), ¬(G.compRun j u).IsRootExit := by
              intro u hu
              rcases lt_trichotomy u s₀ with hlt | rfl | hgt
              · exact hpre₀ u hlt
              · rw [hs₀]; exact fun h => h.2
              · have hgt_dep := hpos (u - s₀) (by omega) (by omega)
                rw [← hshift, show s₀ + (u - s₀) = u by omega, CallStack.depth_nil] at hgt_dep
                exact fun h => by have := h.1; omega
            refine ⟨j, β₀, s₀ + (s + 2), hact₀, hpre_new, by rw [hland]; rfl, ?_⟩
            rw [hland]; exact G.step_node_snoc_of_mem β₀ b₀ q₀ hn q
        · have hnre : ¬(⟨c, .nil, .node n, q⟩ : G.State c).IsRootExit := fun h => hn h.2
          have hnext : G.compRun c (s + 1) = G.step ⟨c, .nil, .node n, q⟩ := by
            rw [compRun_succ, hcs]
          refine ⟨c, β, s + 1, hact, hnot_re_step hnre, ?_, ?_⟩
          · rw [hnext, G.step_node_of_notMem .nil hn]; rfl
          · rw [hnext]; exact G.step_pushPrefix β hnre
      | callPort b =>
        let cNext := G.boxLabel c b
        refine ⟨cNext, β.snoc b q, 0, .snoc b q hact ⟨s, hpre, hcs⟩,
          fun _ h => (Nat.not_lt_zero _ h).elim, rfl, ?_⟩
        simp only [pushPrefix, CallStack.append_nil, step, compRun_zero, initState, cNext]
      | retPort b d =>
        have hnre : ¬(⟨c, .nil, .retPort b d, q⟩ : G.State c).IsRootExit := fun h => h.2
        have hnext : G.compRun c (s + 1) = G.step ⟨c, .nil, .retPort b d, q⟩ := by
          rw [compRun_succ, hcs]
        refine ⟨c, β, s + 1, hact, hnot_re_step hnre, ?_, ?_⟩
        · rw [hnext]; simp only [step, CallStack.depth_nil]
        · rw [hnext]; exact G.step_pushPrefix β hnre

/-- Along any `ActiveStack β : CallStack r c`, if `G^r` terminates then every component in
`β.compSeq` terminates, with strictly decreasing `firstExitTime` from left to right. -/
private theorem activeStack_strictAnti {r c : Fin k} {β : G.CallStack r c}
    (hact : G.ActiveStack β) (hr : G.CompTerminates r) :
    ∃ (f : Fin (β.depth + 1) → Fin k) (hf : ∀ i, G.CompTerminates (f i)),
      f ⟨β.depth, Nat.lt_succ_self _⟩ = c ∧
      ∀ i j : Fin (β.depth + 1), i < j → G.firstExitTime (hf j) < G.firstExitTime (hf i) := by
  induction hact with
  | nil =>
    exact ⟨fun _ => r, fun _ => hr, rfl, fun i j hij => by
      have hi := i.isLt; have hj := j.isLt
      simp only [CallStack.depth_nil] at hi hj
      exact absurd (show i.val < j.val from hij) (by omega)⟩
  | @snoc j β₀ b q _ hcall ih =>
    obtain ⟨f, hf, hlast, hanti⟩ := ih
    have hj_term : G.CompTerminates j := hlast ▸ hf ⟨β₀.depth, Nat.lt_succ_self _⟩
    obtain ⟨s, hpre, hs⟩ := hcall
    obtain ⟨hc_term, hc_le⟩ := G.firstExitTime_callee_lt hs hpre hj_term
    let f' : Fin (β₀.depth + 2) → Fin k := fun i =>
      if hi : i.val < β₀.depth + 1 then f ⟨i.val, hi⟩ else G.boxLabel j b
    have hf' : ∀ i, G.CompTerminates (f' i) := fun i => by
      dsimp only [f']
      split_ifs with hi
      · exact hf ⟨i.val, hi⟩
      · exact hc_term
    have hfeq : ∀ {x y : Fin k} (hxy : x = y) (hx : G.CompTerminates x)
        (hy : G.CompTerminates y), G.firstExitTime hx = G.firstExitTime hy := by
      intro x y hxy hx hy; subst hxy; rfl
    have htime : ∀ i : Fin (β₀.depth + 2), G.firstExitTime (hf' i) =
        if hi : i.val < β₀.depth + 1 then G.firstExitTime (hf ⟨i.val, hi⟩)
        else G.firstExitTime hc_term := by
      intro i
      split_ifs with hi
      · exact hfeq (by simp only [f', hi, ↓reduceDIte]) (hf' i) (hf ⟨i.val, hi⟩)
      · exact hfeq (by simp only [f', hi, ↓reduceDIte]) (hf' i) hc_term
    have hlast_time : G.firstExitTime (hf ⟨β₀.depth, Nat.lt_succ_self _⟩) =
        G.firstExitTime hj_term :=
      hfeq hlast (hf ⟨β₀.depth, Nat.lt_succ_self _⟩) hj_term
    refine ⟨f', hf', by simp only [f', CallStack.depth_snoc, lt_self_iff_false, ↓reduceDIte],
      fun a b' hab => ?_⟩
    have hab' : a.val < b'.val := hab
    have hb_lt : b'.val < β₀.depth + 2 := b'.isLt
    rw [htime a, htime b']
    have ha : a.val < β₀.depth + 1 := by omega
    simp only [ha, ↓reduceDIte]
    split_ifs with hb'
    · exact hanti ⟨a.val, ha⟩ ⟨b'.val, hb'⟩ hab'
    · have hle_last : G.firstExitTime (hf ⟨β₀.depth, Nat.lt_succ_self _⟩) ≤
          G.firstExitTime (hf ⟨a.val, ha⟩) := by
        rcases lt_or_eq_of_le (show a.val ≤ β₀.depth by omega) with hlt | heq
        · exact (hanti ⟨a.val, ha⟩ ⟨β₀.depth, Nat.lt_succ_self _⟩ hlt).le
        · rw [show (⟨a.val, ha⟩ : Fin (β₀.depth + 1)) = ⟨β₀.depth, Nat.lt_succ_self _⟩ from
            Fin.ext heq]
      omega

/-- **Lemma 2.7 (`cor:loc:rec-depth-bound`, `local-rec-arrival.tex:82-85`):** if the run on a
`k`-component Recursive Arrival instance `G = (G¹, …, Gᵏ)` hits some state `γ = (β, (v, q))` with
call-stack depth `|β| ≥ k`, then the run on `G` does not terminate. -/
theorem rec_depth_bound [NeZero k] {γ : G.State 0} (hhit : G.HitsState γ)
    (hdepth : k ≤ γ.stack.depth) : ¬G.Terminates := by
  intro hterm
  obtain ⟨t, rfl⟩ := hhit
  obtain ⟨c, β, s, hact, -, hstk0, hdecomp⟩ := G.compRun_decompose 0 t
  have hβ_depth : k ≤ β.depth := by
    have hd := congrArg (fun st : G.State 0 => st.stack.depth) hdecomp
    simp only [pushPrefix_stack_depth, hstk0, add_zero] at hd
    change k ≤ (G.compRun 0 t).stack.depth at hdepth
    omega
  obtain ⟨f, hf, -, hanti⟩ := G.activeStack_strictAnti hact hterm
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp only [Fintype.card_fin]; omega)
  have htime_eq : G.firstExitTime (hf i) = G.firstExitTime (hf j) := by
    have : ∀ (c₁ c₂ : Fin k) (h : c₁ = c₂) (p₁ : G.CompTerminates c₁)
        (p₂ : G.CompTerminates c₂), G.firstExitTime p₁ = G.firstExitTime p₂ := by
      rintro c _ rfl _ _; rfl
    exact this (f i) (f j) heq (hf i) (hf j)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd htime_eq (ne_of_gt (hanti i j hlt))
  · exact hij rfl
  · exact absurd htime_eq (ne_of_lt (hanti j i hgt))

/-- General-component version of Lemma 2.7: starting from any component `r : Fin k`, hitting stack
depth `≥ k` precludes termination of `compRun r`. -/
theorem comp_rec_depth_bound {r : Fin k} {t : ℕ} (hdepth : k ≤ (G.compRun r t).stack.depth) :
    ¬G.CompTerminates r := by
  intro hterm
  obtain ⟨c, β, s, hact, -, hstk0, hdecomp⟩ := G.compRun_decompose r t
  have hβ : k ≤ β.depth := by
    have hd := congrArg (fun st : G.State r => st.stack.depth) hdecomp
    simp only [pushPrefix_stack_depth, hstk0, add_zero] at hd
    omega
  obtain ⟨f, hf, -, hanti⟩ := G.activeStack_strictAnti hact hterm
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp only [Fintype.card_fin]; omega)
  have htime_eq : G.firstExitTime (hf i) = G.firstExitTime (hf j) := by
    have : ∀ (c₁ c₂ : Fin k) (h : c₁ = c₂) (p₁ : G.CompTerminates c₁)
        (p₂ : G.CompTerminates c₂), G.firstExitTime p₁ = G.firstExitTime p₂ := by
      rintro c _ rfl _ _; rfl
    exact this (f i) (f j) heq (hf i) (hf j)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd htime_eq (ne_of_gt (hanti i j hlt))
  · exact hij rfl
  · exact absurd htime_eq (ne_of_lt (hanti j i hgt))

end RecArrivalGraph

attribute [nolint defsWithUnderscore] GenCompVertex.IsSource GenCompVertex.instDecidableIsSource
  GenCompVertex.IsDest GenCompVertex.instDecidableIsDest GenRecArrivalGraph.Node
  GenRecArrivalGraph.Box GenRecArrivalGraph.decEqNode GenRecArrivalGraph.decEqBox
  GenRecArrivalGraph.boxLabel GenRecArrivalGraph.entries GenRecArrivalGraph.exits
  GenRecArrivalGraph.transRel GenRecArrivalGraph.instDecEqNode GenRecArrivalGraph.instDecEqBox
  GenRecArrivalGraph.Vertex GenRecArrivalGraph.Source GenRecArrivalGraph.Dest
  GenRecArrivalGraph.callPortsOfBox GenRecArrivalGraph.retPortsOfBox GenRecArrivalGraph.callPorts
  GenRecArrivalGraph.retPorts GenRecArrivalGraph.ports GenRecArrivalGraph.succ
  GenRecArrivalGraph.edgesOf GenRecArrivalGraph.edges GenRecArrivalGraph.callGraphEdges
  GenRecArrivalGraph.deadEnds GenRecArrivalGraph.SwitchPos GenRecArrivalGraph.initSwitch
  GenRecArrivalGraph.flip GenRecArrivalGraph.CallStack.depth GenRecArrivalGraph.CallStack.compSeq
  GenRecArrivalGraph.State.root GenRecArrivalGraph.State.curr GenRecArrivalGraph.State.stack
  GenRecArrivalGraph.State.vertex GenRecArrivalGraph.State.switch GenRecArrivalGraph.step
  GenRecArrivalGraph.run GenRecArrivalGraph.TerminatesAt GenRecArrivalGraph.Hits
  CompVertex.equivSum CompVertex.instDecidableEq CompVertex.instFintype CompVertex.IsSource
  CompVertex.instDecidableIsSource CompVertex.IsDest CompVertex.instDecidableIsDest
  CompVertex.IsCall CompVertex.instDecidableIsCall CompVertex.IsReturn
  CompVertex.instDecidableIsReturn CompVertex.IsExit CompVertex.instDecidableIsExit
  RecArrivalGraph.Node RecArrivalGraph.Box RecArrivalGraph.fintypeNode RecArrivalGraph.fintypeBox
  RecArrivalGraph.decEqNode RecArrivalGraph.decEqBox RecArrivalGraph.boxLabel RecArrivalGraph.entry
  RecArrivalGraph.exits RecArrivalGraph.s0 RecArrivalGraph.s1 RecArrivalGraph.instFintypeNode
  RecArrivalGraph.instFintypeBox RecArrivalGraph.instDecEqNode RecArrivalGraph.instDecEqBox
  RecArrivalGraph.Vertex RecArrivalGraph.Source RecArrivalGraph.Dest RecArrivalGraph.ExitNode
  RecArrivalGraph.entryVertex RecArrivalGraph.succ RecArrivalGraph.transRel RecArrivalGraph.toGen
  RecArrivalGraph.callGraphEdges RecArrivalGraph.deadEnds RecArrivalGraph.SwitchPos
  RecArrivalGraph.initSwitch RecArrivalGraph.flip RecArrivalGraph.CallStack.depth
  RecArrivalGraph.CallStack.append RecArrivalGraph.CallStack.compSeq RecArrivalGraph.State.curr
  RecArrivalGraph.State.stack RecArrivalGraph.State.vertex RecArrivalGraph.State.switch
  RecArrivalGraph.initState RecArrivalGraph.State.IsRootExit RecArrivalGraph.pushPrefix
  RecArrivalGraph.step RecArrivalGraph.compRun RecArrivalGraph.mainRun
  RecArrivalGraph.CompTerminatesAt RecArrivalGraph.CompTerminates RecArrivalGraph.TerminatesAt
  RecArrivalGraph.Terminates RecArrivalGraph.HitsState RecArrivalGraph.HitsVertex
  RecArrivalGraph.firstExitTime RecArrivalGraph.exitOf

end Papers.arxiv_2310_01004
