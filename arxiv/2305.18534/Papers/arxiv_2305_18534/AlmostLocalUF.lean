module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Chan, Simon C. Benjamin, "Actis: A
   Strictly Local Union-Find Decoder", arXiv:2305.18534, https://arxiv.org/abs/2305.18534, DOI:
   https://doi.org/10.22331/q-2023-11-14-1183. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Papers.arxiv_2305_18534.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Almost-Local Union-Find (ALUF): Algorithms 1–4, Pointer Acyclicity, and Anyon Annihilation

Formalization of the Almost-Local Union-Find cellular-automaton state machine, Algorithms 1–4,
pointer forest invariants, and anyon-annihilation parity/monotonicity laws from Section 3.2 of Tim
Chan and Simon C. Benjamin, *"Actis: A Strictly Local Union-Find Decoder"* (`arXiv:2305.18534`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2305_18534.Stage` and `Papers.arxiv_2305_18534.EdgeSupport`: the seven stages
  (`growing`, `merging`, `presyncing`, `syncing`, `burning`, `peeling`, `done`) and three edge
  growth values `{0, 1/2, 1}` (`main.tex`, Sections 2.2.1 and 3.2).
* `Papers.arxiv_2305_18534.ALUFState` and `Papers.arxiv_2305_18534.alufInit`: full node/edge
  cellular-automaton state for ALUF (`main.tex`, Section 3.2, L843–909).
* `Papers.arxiv_2305_18534.ownedEdges`, `Papers.arxiv_2305_18534.accessibles`,
  `Papers.arxiv_2305_18534.grownGraph`, `Papers.arxiv_2305_18534.pointerGraph`,
  `Papers.arxiv_2305_18534.clusterSubgraph`, and `Papers.arxiv_2305_18534.clusterFinset`.
* `Papers.arxiv_2305_18534.stepGrowing`, `Papers.arxiv_2305_18534.stepMerging`,
  `Papers.arxiv_2305_18534.stepPresyncing`, `Papers.arxiv_2305_18534.stepSyncing`,
  `Papers.arxiv_2305_18534.stepBurning`, `Papers.arxiv_2305_18534.stepPeeling`,
  `Papers.arxiv_2305_18534.advanceAlmostLocalController`, and
  `Papers.arxiv_2305_18534.alufStep`: faithful formalization of **Algorithms 1–4**
  (`alg:controller_advance`, `alg:node_advance`, `alg:burning`, `alg:peeling`).

## Main results

* `Papers.arxiv_2305_18534.ownedEdges_partition`: `E_owned(v)` partitions `E(G)`.
* `Papers.arxiv_2305_18534.PointerValid.isAcyclic`: the pointer invariant guarantees that
  `pointerGraph` is always acyclic (a directed rooted forest).
* `Papers.arxiv_2305_18534.anyonCount_stepMerging_le`: total anyons are monotonically
  non-increasing and never exceed `|S| ≤ N` (`main.tex`, L1100–1103).
* `Papers.arxiv_2305_18534.stepMerging_anyon_parity_preserved` and
  `Papers.arxiv_2305_18534.anyonParityValid_stepGrowing`: boundary-free cluster anyon parity
  equals defect parity across all growth rounds and merging steps (`main.tex`, L1043–1044).
-/

public section

namespace Papers.arxiv_2305_18534

section CoreTypes

/-- The seven stages of Almost-Local and Strictly Local Union-Find (`main.tex`, Section 3.2,
L826–835). -/
inductive Stage where
  | growing
  | merging
  | presyncing
  | syncing
  | burning
  | peeling
  | done
  deriving DecidableEq, Repr

/-- Standard stage successor order (`main.tex`, Figure 6 and Algorithm 1). -/
@[expose] def Stage.next : Stage → Stage
  | .growing => .merging
  | .merging => .presyncing
  | .presyncing => .syncing
  | .syncing => .burning
  | .burning => .peeling
  | .peeling => .done
  | .done => .done

/-- Arbitrary-duration stages (`merging`, `syncing`, `peeling`; `main.tex`, L834–835, L1440). -/
@[expose] def Stage.isArbitrary : Stage → Bool
  | .merging => true
  | .syncing => true
  | .peeling => true
  | _ => false

/-- Fixed-duration stages (`growing`, `presyncing`, `burning`, `done`; `main.tex`, L834–835). -/
@[expose] def Stage.isFixed (st : Stage) : Bool := !st.isArbitrary

/-- Edge growth values `{0, 1/2, 1}` (`main.tex`, Section 2.2.1, L587; Section 3.2, L900). -/
inductive EdgeSupport where
  | zero
  | half
  | full
  deriving DecidableEq, Repr

/-- Increment edge growth by `1/2`, capped at `1` (`main.tex`, Algorithm 2, L989). -/
@[expose] def EdgeSupport.incHalf : EdgeSupport → EdgeSupport
  | .zero => .half
  | .half => .full
  | .full => .full

/-- Integer half-unit measure `2 * support ∈ {0, 1, 2}`. -/
@[expose] def EdgeSupport.toNat : EdgeSupport → ℕ
  | .zero => 0
  | .half => 1
  | .full => 2

/-- `incHalf` is monotone with respect to `toNat`. -/
theorem EdgeSupport.le_incHalf (a : EdgeSupport) : a.toNat ≤ a.incHalf.toNat := by
  cases a <;> decide

/-- `incHalf` fixes `.full`. -/
@[simp]
theorem EdgeSupport.incHalf_full : EdgeSupport.full.incHalf = .full := rfl

/-- Applying `incHalf` twice always reaches `.full`. -/
@[simp]
theorem EdgeSupport.incHalf_incHalf (a : EdgeSupport) : a.incHalf.incHalf = .full := by
  cases a <;> rfl

/-- Full cellular-automaton state of Almost-Local UF (`main.tex`, Section 3.2, L822–909). -/
structure ALUFState (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Current controller stage. -/
  stage : Stage
  /-- Node defect bit `v.defect`. -/
  defect : V → Bool
  /-- Node activity bit `v.active`. -/
  active : V → Bool
  /-- Node cluster identifier `v.CID`. -/
  cid : V → ℕ
  /-- Node anyon bit `v.anyon`. -/
  anyon : V → Bool
  /-- Node relay pointer `v.pointer` (`none` represents centre `C`, `some u` points toward `u`). -/
  pointer : V → Option V
  /-- Node busy bit `v.busy`. -/
  busy : V → Bool
  /-- Edge growth support `e.support ∈ {0, 1/2, 1}`. -/
  support : Sym2 V → EdgeSupport
  /-- Accumulated correction edge set `ℂ`. -/
  correction : Finset (Sym2 V)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Initial ALUF state for syndrome `S` (`main.tex`, Section 3.2, L824, L851–901). -/
def alufInit (idg : IndexedDecodingGraph V) (S : Finset V) : ALUFState V where
  stage := .growing
  defect v := decide (v ∈ S)
  active v := decide (v ∈ S)
  cid v := idg.nodeId v
  anyon v := decide (v ∈ S)
  pointer _ := none
  busy _ := false
  support _ := .zero
  correction := ∅

/-- Field projections of `alufInit`. -/
@[simp] theorem alufInit_stage (idg : IndexedDecodingGraph V) (S : Finset V) :
    (alufInit idg S).stage = .growing := by unfold alufInit; rfl
@[simp] theorem alufInit_defect (idg : IndexedDecodingGraph V) (S : Finset V) (v : V) :
    (alufInit idg S).defect v = decide (v ∈ S) := by unfold alufInit; rfl
@[simp] theorem alufInit_active (idg : IndexedDecodingGraph V) (S : Finset V) (v : V) :
    (alufInit idg S).active v = decide (v ∈ S) := by unfold alufInit; rfl
@[simp] theorem alufInit_cid (idg : IndexedDecodingGraph V) (S : Finset V) (v : V) :
    (alufInit idg S).cid v = idg.nodeId v := by unfold alufInit; rfl
@[simp] theorem alufInit_anyon (idg : IndexedDecodingGraph V) (S : Finset V) (v : V) :
    (alufInit idg S).anyon v = decide (v ∈ S) := by unfold alufInit; rfl
@[simp] theorem alufInit_pointer (idg : IndexedDecodingGraph V) (S : Finset V) (v : V) :
    (alufInit idg S).pointer v = none := by unfold alufInit; rfl
@[simp] theorem alufInit_busy (idg : IndexedDecodingGraph V) (S : Finset V) (v : V) :
    (alufInit idg S).busy v = false := by unfold alufInit; rfl
@[simp] theorem alufInit_support (idg : IndexedDecodingGraph V) (S : Finset V) (e : Sym2 V) :
    (alufInit idg S).support e = .zero := by unfold alufInit; rfl
@[simp] theorem alufInit_correction (idg : IndexedDecodingGraph V) (S : Finset V) :
    (alufInit idg S).correction = ∅ := by unfold alufInit; rfl

/-- Owned edges `E_owned(v) := {uv ∈ E | v.ID < u.ID}` (`main.tex`, L906–909). -/
def ownedEdges (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj] (v : V) :
    Finset (Sym2 V) :=
  ((idg.graph.neighborFinset v).filter (fun u ↦ idg.nodeId v < idg.nodeId u)).image
    (fun u ↦ s(v, u))

/-- Every edge in `idg.graph` is owned by a unique endpoint (its lower-ID endpoint). -/
theorem ownedEdges_partition (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj] :
    (Finset.univ.biUnion (ownedEdges idg) = idg.graph.edgeFinset) ∧
    (∀ u v : V, u ≠ v → Disjoint (ownedEdges idg u) (ownedEdges idg v)) := by
  constructor
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, ownedEdges, Finset.mem_image,
      Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · rintro ⟨v, u, ⟨hvu, _⟩, hEq⟩
        rw [← hEq]
        exact hvu
      · intro hxy
        have hne : idg.nodeId x ≠ idg.nodeId y := fun h ↦ hxy.ne (idg.nodeId_injective h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨x, y, ⟨hxy, hlt⟩, rfl⟩
        · exact ⟨y, x, ⟨hxy.symm, hgt⟩, Sym2.eq_swap⟩
  · intro u v huv
    rw [Finset.disjoint_left]
    intro e heu hev
    simp only [ownedEdges, Finset.mem_image, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset] at heu hev
    rcases heu with ⟨x, ⟨_, hux⟩, rfl⟩
    rcases hev with ⟨y, ⟨_, hvy⟩, hEq⟩
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv rfl
    · omega

/-- Accessible neighbours `accessibles(v) := {u ∈ V | uv ∈ E ∧ uv.support = 1}`
(`main.tex`, L973–975). -/
def accessibles (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (sup : Sym2 V → EdgeSupport) (v : V) : Finset V :=
  (idg.graph.neighborFinset v).filter (fun u ↦ sup s(v, u) = .full)

/-- Membership characterization of `accessibles`. -/
@[simp]
theorem mem_accessibles_iff (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (sup : Sym2 V → EdgeSupport) {v u : V} :
    u ∈ accessibles idg sup v ↔ idg.graph.Adj v u ∧ sup s(v, u) = .full := by
  simp [accessibles, SimpleGraph.mem_neighborFinset]

/-- The simple graph of fully grown edges (`support = .full`). -/
@[expose] def grownGraph (idg : IndexedDecodingGraph V) (sup : Sym2 V → EdgeSupport) :
    SimpleGraph V where
  Adj u v := idg.graph.Adj u v ∧ sup s(u, v) = .full
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ idg.graph.loopless.irrefl _ h.1⟩

instance instDecidableRelGrownGraph (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (sup : Sym2 V → EdgeSupport) : DecidableRel (grownGraph idg sup).Adj :=
  fun u v ↦ by unfold grownGraph; infer_instance

/-- `grownGraph idg sup` is a subgraph of `idg.graph`. -/
theorem grownGraph_le (idg : IndexedDecodingGraph V) (sup : Sym2 V → EdgeSupport) :
    grownGraph idg sup ≤ idg.graph :=
  fun _ _ h ↦ h.1

/-- Adjacency in `grownGraph` coincides with membership in `accessibles`. -/
theorem grownGraph_adj_iff_mem_accessibles (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] (sup : Sym2 V → EdgeSupport) {u v : V} :
    (grownGraph idg sup).Adj u v ↔ v ∈ accessibles idg sup u := by
  rw [mem_accessibles_iff]
  rfl

/-- `neighborFinset` in `grownGraph` is `accessibles`. -/
theorem grownGraph_neighborFinset_eq_accessibles (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] (sup : Sym2 V → EdgeSupport) (v : V) :
    (grownGraph idg sup).neighborFinset v = accessibles idg sup v := by
  ext u
  rw [SimpleGraph.mem_neighborFinset, grownGraph_adj_iff_mem_accessibles]

/-- Connected cluster subgraph of `v` in `grownGraph idg sup`, viewed as a connected subgraph of
`idg.graph`. -/
def clusterSubgraph (idg : IndexedDecodingGraph V) (sup : Sym2 V → EdgeSupport) (v : V) :
    idg.graph.Subgraph where
  verts := {w | (grownGraph idg sup).Reachable v w}
  Adj u w := (grownGraph idg sup).Reachable v u ∧ (grownGraph idg sup).Adj u w
  adj_sub h := h.2.1
  edge_vert h := h.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.trans h.2.reachable, h.2.symm⟩⟩

/-- Vertices of `clusterSubgraph idg sup v` are those reachable from `v` in `grownGraph`. -/
@[simp]
theorem mem_clusterSubgraph_verts_iff (idg : IndexedDecodingGraph V)
    (sup : Sym2 V → EdgeSupport) {v w : V} :
    w ∈ (clusterSubgraph idg sup v).verts ↔ (grownGraph idg sup).Reachable v w :=
  Iff.rfl

/-- Two reachable vertices define the exact same `clusterSubgraph`. -/
theorem clusterSubgraph_eq_of_reachable (idg : IndexedDecodingGraph V)
    (sup : Sym2 V → EdgeSupport) {u v : V} (huv : (grownGraph idg sup).Reachable u v) :
    clusterSubgraph idg sup u = clusterSubgraph idg sup v := by
  apply SimpleGraph.Subgraph.ext
  · ext w
    exact ⟨fun h ↦ huv.symm.trans h, fun h ↦ huv.trans h⟩
  · funext a b
    exact propext ⟨fun h ↦ ⟨huv.symm.trans h.1, h.2⟩, fun h ↦ ⟨huv.trans h.1, h.2⟩⟩

/-- Every cluster subgraph `clusterSubgraph idg sup v` is connected. -/
theorem clusterSubgraph_connected (idg : IndexedDecodingGraph V) (sup : Sym2 V → EdgeSupport)
    (v : V) : (clusterSubgraph idg sup v).Connected := by
  rw [SimpleGraph.Subgraph.connected_iff_forall_exists_walk_subgraph]
  refine ⟨⟨v, SimpleGraph.Reachable.refl v⟩, ?_⟩
  intro x y hx hy
  have hxy : (grownGraph idg sup).Reachable x y := hx.symm.trans hy
  obtain ⟨p⟩ := hxy
  refine ⟨p.mapLe (grownGraph_le idg sup), ?_⟩
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.support_mapLe_eq_support] at hz
    exact hx.trans (SimpleGraph.Walk.reachable_of_mem_support p.start_mem_support hz)
  · intro a b hab
    have hedge : s(a, b) ∈ p.edges := by
      rw [← SimpleGraph.Walk.edges_mapLe_eq_edges (h := grownGraph_le idg sup),
        ← SimpleGraph.Walk.mem_edges_toSubgraph]
      exact hab
    have hadj : (grownGraph idg sup).Adj a b :=
      SimpleGraph.Walk.adj_of_mem_edges p hedge
    have ha_supp : a ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p hedge
    exact ⟨hx.trans (SimpleGraph.Walk.reachable_of_mem_support p.start_mem_support ha_supp), hadj⟩

/-- Vertex finset of `v`'s cluster in `grownGraph idg sup`. -/
noncomputable def clusterFinset (idg : IndexedDecodingGraph V) (sup : Sym2 V → EdgeSupport)
    (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w ↦ (grownGraph idg sup).Reachable v w)

/-- Membership characterization of `clusterFinset`. -/
@[simp]
theorem mem_clusterFinset_iff (idg : IndexedDecodingGraph V) (sup : Sym2 V → EdgeSupport)
    {v w : V} : w ∈ clusterFinset idg sup v ↔ (grownGraph idg sup).Reachable v w := by
  classical
  simp [clusterFinset]

/-- Coercion of `clusterFinset` equals `(clusterSubgraph idg sup v).verts`. -/
theorem coe_clusterFinset (idg : IndexedDecodingGraph V) (sup : Sym2 V → EdgeSupport) (v : V) :
    (clusterFinset idg sup v : Set V) = (clusterSubgraph idg sup v).verts := by
  ext w; simp

/-- Undirected pointer graph: edges `{u, v} ∈ E(G)` where either `u` points to `v` or `v` points
to `u` (`main.tex`, Section 3.2.2). -/
@[expose] def pointerGraph (idg : IndexedDecodingGraph V) (ptr : V → Option V) :
    SimpleGraph V where
  Adj u v := idg.graph.Adj u v ∧ (ptr u = some v ∨ ptr v = some u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ idg.graph.loopless.irrefl _ h.1⟩

instance instDecidableRelPointerGraph (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (ptr : V → Option V) : DecidableRel (pointerGraph idg ptr).Adj :=
  fun u v ↦ by unfold pointerGraph; infer_instance

end CoreTypes

section ALUFProcedures

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Algorithm 2 — Growing** (`main.tex`, `alg:node_advance`, L986–992): each active node
increments the support of every incident unfully grown edge by `1/2` (so an edge with two active
endpoints increments twice, reaching `1`). -/
def stepGrowing (s : ALUFState V) : ALUFState V where
  stage := s.stage
  defect := s.defect
  active := s.active
  cid := s.cid
  anyon := s.anyon
  pointer := s.pointer
  busy _ := false
  support e :=
    Sym2.lift ⟨fun u v ↦
      match s.active u, s.active v with
      | true, true => (s.support s(u, v)).incHalf.incHalf
      | true, false => (s.support s(u, v)).incHalf
      | false, true => (s.support s(u, v)).incHalf
      | false, false => s.support s(u, v),
      fun u v ↦ by
        dsimp only
        rw [Sym2.eq_swap]
        cases s.active u <;> cases s.active v <;> rfl⟩ e
  correction := s.correction

/-- Support evaluation on `s(u, v)` after `stepGrowing`. -/
theorem stepGrowing_support_mk (s : ALUFState V) (u v : V) :
    (stepGrowing s).support s(u, v) =
      match s.active u, s.active v with
      | true, true => (s.support s(u, v)).incHalf.incHalf
      | true, false => (s.support s(u, v)).incHalf
      | false, true => (s.support s(u, v)).incHalf
      | false, false => s.support s(u, v) := by
  unfold stepGrowing
  rfl

/-- `stepGrowing` preserves `stage`. -/
@[simp]
theorem stepGrowing_stage (s : ALUFState V) :
    (stepGrowing s).stage = s.stage := by unfold stepGrowing; rfl

/-- `stepGrowing` preserves `cid`. -/
@[simp]
theorem stepGrowing_cid (s : ALUFState V) :
    (stepGrowing s).cid = s.cid := by unfold stepGrowing; rfl

/-- `stepGrowing` preserves `pointer`. -/
@[simp]
theorem stepGrowing_pointer (s : ALUFState V) :
    (stepGrowing s).pointer = s.pointer := by unfold stepGrowing; rfl

/-- `stepGrowing` preserves `anyon`. -/
@[simp]
theorem stepGrowing_anyon (s : ALUFState V) :
    (stepGrowing s).anyon = s.anyon := by unfold stepGrowing; rfl

/-- `stepGrowing` preserves `defect`. -/
@[simp]
theorem stepGrowing_defect (s : ALUFState V) :
    (stepGrowing s).defect = s.defect := by unfold stepGrowing; rfl

/-- `stepGrowing` preserves `active`. -/
@[simp]
theorem stepGrowing_active (s : ALUFState V) :
    (stepGrowing s).active = s.active := by unfold stepGrowing; rfl

/-- `stepGrowing` preserves `correction`. -/
@[simp]
theorem stepGrowing_correction (s : ALUFState V) :
    (stepGrowing s).correction = s.correction := by unfold stepGrowing; rfl

/-- `stepGrowing` sets all `busy` flags to `false`. -/
@[simp]
theorem stepGrowing_busy (s : ALUFState V) (v : V) :
    (stepGrowing s).busy v = false := by unfold stepGrowing; rfl

/-- `stepGrowing` is monotone on edge supports. -/
theorem stepGrowing_support_mono (s : ALUFState V) (e : Sym2 V) :
    (s.support e).toNat ≤ ((stepGrowing s).support e).toNat := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [stepGrowing_support_mk]
    cases s.active u <;> cases s.active v
    · exact le_rfl
    · exact EdgeSupport.le_incHalf _
    · exact EdgeSupport.le_incHalf _
    · exact le_trans (EdgeSupport.le_incHalf _) (EdgeSupport.le_incHalf _)

/-- `stepGrowing` preserves already-full edges. -/
theorem stepGrowing_support_full (s : ALUFState V) {e : Sym2 V}
    (he : s.support e = .full) : (stepGrowing s).support e = .full := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [stepGrowing_support_mk, he]
    cases s.active u <;> cases s.active v <;> rfl

/-- `stepGrowing` only enlarges `grownGraph`. -/
theorem grownGraph_le_stepGrowing (idg : IndexedDecodingGraph V) (s : ALUFState V) :
    grownGraph idg s.support ≤ grownGraph idg (stepGrowing s).support :=
  fun _ _ h ↦ ⟨h.1, stepGrowing_support_full s h.2⟩

/-- Helper predicate: whether node `v` relays its anyon during `Merging`
(`main.tex`, Algorithm 2, L996). -/
def relaysAnyon (idg : IndexedDecodingGraph V) (s : ALUFState V) (v : V) : Bool :=
  decide (v ∈ idg.bulk) && decide (s.cid v ≠ idg.nodeId v) && s.anyon v

/-- Boolean characterization of `relaysAnyon`. -/
theorem relaysAnyon_eq_true_iff (idg : IndexedDecodingGraph V) (s : ALUFState V) (v : V) :
    relaysAnyon idg s v = true ↔ v ∈ idg.bulk ∧ s.cid v ≠ idg.nodeId v ∧ s.anyon v = true := by
  unfold relaysAnyon
  simp [and_assoc]

/-- Minimum-CID accessible neighbour strictly below `s.cid v`, if one exists (`main.tex`,
Algorithm 2, L1000–1006). -/
noncomputable def bestLowerNeighbor (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) (v : V) : Option V :=
  let cands := (accessibles idg s.support v).filter (fun u ↦ s.cid u < s.cid v)
  if h : cands.Nonempty then
    some (Finset.exists_min_image cands s.cid h).choose
  else none

/-- `bestLowerNeighbor` returns `some u` iff there exists an accessible neighbour with strictly
smaller `cid`, and `u` achieves the minimum `cid` over all accessible neighbours. -/
theorem bestLowerNeighbor_spec (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) {v u : V} (hu : bestLowerNeighbor idg s v = some u) :
    u ∈ accessibles idg s.support v ∧ s.cid u < s.cid v ∧
      ∀ w ∈ accessibles idg s.support v, s.cid u ≤ s.cid w := by
  unfold bestLowerNeighbor at hu
  dsimp only at hu
  split_ifs at hu with hne
  · cases hu
    have hspec := (Finset.exists_min_image _ s.cid hne).choose_spec
    have hmem := Finset.mem_filter.mp hspec.1
    refine ⟨hmem.1, hmem.2, fun w hw ↦ ?_⟩
    by_cases hwlt : s.cid w < s.cid v
    · exact hspec.2 w (Finset.mem_filter.mpr ⟨hw, hwlt⟩)
    · omega

/-- `bestLowerNeighbor` is `none` iff no accessible neighbour has strictly smaller `cid`. -/
theorem bestLowerNeighbor_eq_none_iff (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) (v : V) :
    bestLowerNeighbor idg s v = none ↔ ∀ u ∈ accessibles idg s.support v, s.cid v ≤ s.cid u := by
  unfold bestLowerNeighbor
  dsimp only
  split_ifs with hne
  · constructor
    · intro h; cases h
    · intro hall
      obtain ⟨u, hu⟩ := hne
      have h1 := Finset.mem_filter.mp hu
      have h2 := hall u h1.1
      omega
  · constructor
    · intro _ u hu
      by_contra hlt
      exact hne ⟨u, Finset.mem_filter.mpr ⟨hu, by omega⟩⟩
    · intro _; rfl

/-- **Algorithm 2 — Merging** (`main.tex`, `alg:node_advance`, L994–1007): simultaneous anyon
annihilation relay along pointers and minimum-CID flooding across `accessibles`. -/
noncomputable def stepMerging (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : ALUFState V where
  stage := s.stage
  defect := s.defect
  active := s.active
  cid v :=
    match bestLowerNeighbor idg s v with
    | some u => s.cid u
    | none => s.cid v
  anyon u :=
    let kept := if relaysAnyon idg s u then false else s.anyon u
    let incoming :=
      (Finset.univ.filter (fun v ↦ relaysAnyon idg s v = true ∧ s.pointer v = some u)).card
    xor kept (decide (incoming % 2 = 1))
  pointer v :=
    match bestLowerNeighbor idg s v with
    | some u => some u
    | none => s.pointer v
  busy v := relaysAnyon idg s v || (bestLowerNeighbor idg s v).isSome
  support := s.support
  correction := s.correction

/-- `stepMerging` preserves `stage`. -/
@[simp]
theorem stepMerging_stage (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : (stepMerging idg s).stage = s.stage := by unfold stepMerging; rfl

/-- `stepMerging` preserves `support`. -/
@[simp]
theorem stepMerging_support (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : (stepMerging idg s).support = s.support := by unfold stepMerging; rfl

/-- `stepMerging` preserves `defect`. -/
@[simp]
theorem stepMerging_defect (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : (stepMerging idg s).defect = s.defect := by unfold stepMerging; rfl

/-- `stepMerging` preserves `correction`. -/
@[simp]
theorem stepMerging_correction (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : (stepMerging idg s).correction = s.correction := by unfold stepMerging; rfl

/-- `stepMerging` preserves `active`. -/
@[simp]
theorem stepMerging_active (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : (stepMerging idg s).active = s.active := by unfold stepMerging; rfl

/-- `stepMerging` CID update equation. -/
theorem stepMerging_cid (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) (v : V) :
    (stepMerging idg s).cid v =
      match bestLowerNeighbor idg s v with
      | some u => s.cid u
      | none => s.cid v := by unfold stepMerging; rfl

/-- `stepMerging` pointer update equation. -/
theorem stepMerging_pointer (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) (v : V) :
    (stepMerging idg s).pointer v =
      match bestLowerNeighbor idg s v with
      | some u => some u
      | none => s.pointer v := by unfold stepMerging; rfl

/-- `stepMerging` anyon update equation. -/
theorem stepMerging_anyon (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) (u : V) :
    (stepMerging idg s).anyon u =
      xor (if relaysAnyon idg s u then false else s.anyon u)
        (decide ((Finset.univ.filter (fun v ↦
          relaysAnyon idg s v = true ∧ s.pointer v = some u)).card % 2 = 1)) := by
  unfold stepMerging; rfl

/-- `stepMerging` busy update equation. -/
theorem stepMerging_busy (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) (v : V) :
    (stepMerging idg s).busy v = (relaysAnyon idg s v || (bestLowerNeighbor idg s v).isSome) := by
  unfold stepMerging; rfl

/-- **Algorithm 2 — Presyncing** (`main.tex`, `alg:node_advance`, L1009–1012): each bulk root
with an anyon sets `active := true`; every other node sets `active := false`. -/
def stepPresyncing (idg : IndexedDecodingGraph V) (s : ALUFState V) : ALUFState V where
  stage := s.stage
  defect := s.defect
  active v := decide (v ∈ idg.bulk) && decide (s.cid v = idg.nodeId v) && s.anyon v
  cid := s.cid
  anyon := s.anyon
  pointer := s.pointer
  busy _ := false
  support := s.support
  correction := s.correction

/-- `stepPresyncing` preserves `stage`. -/
@[simp]
theorem stepPresyncing_stage (idg : IndexedDecodingGraph V) (s : ALUFState V) :
    (stepPresyncing idg s).stage = s.stage := by unfold stepPresyncing; rfl

/-- `stepPresyncing` preserves `support`. -/
@[simp]
theorem stepPresyncing_support (idg : IndexedDecodingGraph V) (s : ALUFState V) :
    (stepPresyncing idg s).support = s.support := by unfold stepPresyncing; rfl

/-- `stepPresyncing` preserves `cid`. -/
@[simp]
theorem stepPresyncing_cid (idg : IndexedDecodingGraph V) (s : ALUFState V) :
    (stepPresyncing idg s).cid = s.cid := by unfold stepPresyncing; rfl

/-- `stepPresyncing` preserves `pointer`. -/
@[simp]
theorem stepPresyncing_pointer (idg : IndexedDecodingGraph V) (s : ALUFState V) :
    (stepPresyncing idg s).pointer = s.pointer := by unfold stepPresyncing; rfl

/-- `stepPresyncing` preserves `anyon`. -/
@[simp]
theorem stepPresyncing_anyon (idg : IndexedDecodingGraph V) (s : ALUFState V) :
    (stepPresyncing idg s).anyon = s.anyon := by unfold stepPresyncing; rfl

/-- `stepPresyncing` preserves `defect`. -/
@[simp]
theorem stepPresyncing_defect (idg : IndexedDecodingGraph V) (s : ALUFState V) :
    (stepPresyncing idg s).defect = s.defect := by unfold stepPresyncing; rfl

/-- `stepPresyncing` preserves `correction`. -/
@[simp]
theorem stepPresyncing_correction (idg : IndexedDecodingGraph V) (s : ALUFState V) :
    (stepPresyncing idg s).correction = s.correction := by unfold stepPresyncing; rfl

/-- `stepPresyncing` sets `busy` to `false`. -/
@[simp]
theorem stepPresyncing_busy (idg : IndexedDecodingGraph V) (s : ALUFState V) (v : V) :
    (stepPresyncing idg s).busy v = false := by unfold stepPresyncing; rfl

/-- `stepPresyncing` sets `active v` to `(v ∈ bulk) ∧ (v is root) ∧ v.anyon`. -/
theorem stepPresyncing_active (idg : IndexedDecodingGraph V) (s : ALUFState V) (v : V) :
    (stepPresyncing idg s).active v =
      (decide (v ∈ idg.bulk) && decide (s.cid v = idg.nodeId v) && s.anyon v) := by
  unfold stepPresyncing; rfl

/-- **Algorithm 2 — Syncing** (`main.tex`, `alg:node_advance`, L1014–1019): flood `active` along
`accessibles` by one hop per timestep. -/
def stepSyncing (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : ALUFState V where
  stage := s.stage
  defect := s.defect
  active v := s.active v || decide (∃ u ∈ accessibles idg s.support v, s.active u = true)
  cid := s.cid
  anyon := s.anyon
  pointer := s.pointer
  busy v := (!s.active v) && decide (∃ u ∈ accessibles idg s.support v, s.active u = true)
  support := s.support
  correction := s.correction

/-- `stepSyncing` preserves `stage`. -/
@[simp]
theorem stepSyncing_stage (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : (stepSyncing idg s).stage = s.stage := by unfold stepSyncing; rfl

/-- `stepSyncing` preserves `support`. -/
@[simp]
theorem stepSyncing_support (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : (stepSyncing idg s).support = s.support := by unfold stepSyncing; rfl

/-- `stepSyncing` preserves `cid`. -/
@[simp]
theorem stepSyncing_cid (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : (stepSyncing idg s).cid = s.cid := by unfold stepSyncing; rfl

/-- `stepSyncing` preserves `pointer`. -/
@[simp]
theorem stepSyncing_pointer (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : (stepSyncing idg s).pointer = s.pointer := by unfold stepSyncing; rfl

/-- `stepSyncing` preserves `anyon`. -/
@[simp]
theorem stepSyncing_anyon (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : (stepSyncing idg s).anyon = s.anyon := by unfold stepSyncing; rfl

/-- `stepSyncing` preserves `defect`. -/
@[simp]
theorem stepSyncing_defect (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : (stepSyncing idg s).defect = s.defect := by unfold stepSyncing; rfl

/-- `stepSyncing` preserves `correction`. -/
@[simp]
theorem stepSyncing_correction (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : (stepSyncing idg s).correction = s.correction := by unfold stepSyncing; rfl

/-- `stepSyncing` active update equation. -/
theorem stepSyncing_active (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) (v : V) :
    (stepSyncing idg s).active v =
      (s.active v || decide (∃ u ∈ accessibles idg s.support v, s.active u = true)) := by
  unfold stepSyncing; rfl

/-- `stepSyncing` busy update equation. -/
theorem stepSyncing_busy (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) (v : V) :
    (stepSyncing idg s).busy v =
      ((!s.active v) && decide (∃ u ∈ accessibles idg s.support v, s.active u = true)) := by
  unfold stepSyncing; rfl

/-- **Algorithm 3 — Burning** (`main.tex`, `alg:burning`, L1148–1160): in 1 timestep, set
`uv.support ← 0` for every fully grown edge unused by either endpoint's pointer. -/
def stepBurning (s : ALUFState V) : ALUFState V where
  stage := s.stage
  defect := s.defect
  active := s.active
  cid := s.cid
  anyon := s.anyon
  pointer := s.pointer
  busy _ := false
  support e :=
    Sym2.lift ⟨fun u v ↦
      if s.support s(u, v) = .full ∧ s.pointer u ≠ some v ∧ s.pointer v ≠ some u then .zero
      else s.support s(u, v),
      fun u v ↦ by
        dsimp only
        rw [Sym2.eq_swap]
        by_cases h : s.support s(v, u) = .full ∧ s.pointer v ≠ some u ∧ s.pointer u ≠ some v
        · simp [h]
        · have h' : ¬ (s.support s(v, u) = .full ∧ s.pointer u ≠ some v ∧ s.pointer v ≠ some u) :=
            fun hx ↦ h ⟨hx.1, hx.2.2, hx.2.1⟩
          simp [h, h']⟩ e
  correction := s.correction

/-- Support evaluation on `s(u, v)` after `stepBurning`. -/
theorem stepBurning_support_mk (s : ALUFState V) (u v : V) :
    (stepBurning s).support s(u, v) =
      if s.support s(u, v) = .full ∧ s.pointer u ≠ some v ∧ s.pointer v ≠ some u then .zero
      else s.support s(u, v) := by
  unfold stepBurning
  rfl

/-- `stepBurning` preserves `stage`. -/
@[simp]
theorem stepBurning_stage (s : ALUFState V) :
    (stepBurning s).stage = s.stage := by unfold stepBurning; rfl

/-- `stepBurning` preserves `cid`. -/
@[simp]
theorem stepBurning_cid (s : ALUFState V) :
    (stepBurning s).cid = s.cid := by unfold stepBurning; rfl

/-- `stepBurning` preserves `defect`. -/
@[simp]
theorem stepBurning_defect (s : ALUFState V) :
    (stepBurning s).defect = s.defect := by unfold stepBurning; rfl

/-- `stepBurning` preserves `pointer`. -/
@[simp]
theorem stepBurning_pointer (s : ALUFState V) :
    (stepBurning s).pointer = s.pointer := by unfold stepBurning; rfl

/-- `stepBurning` preserves `correction`. -/
@[simp]
theorem stepBurning_correction (s : ALUFState V) :
    (stepBurning s).correction = s.correction := by unfold stepBurning; rfl

/-- `stepBurning` sets `busy` to `false`. -/
@[simp]
theorem stepBurning_busy (s : ALUFState V) (v : V) :
    (stepBurning s).busy v = false := by unfold stepBurning; rfl

/-- Unique accessible neighbour of a degree-1 node (used in `stepPeeling`). -/
noncomputable def peelTarget (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) (v : V) : Option V :=
  if h : (accessibles idg s.support v).card = 1 then
    some (Finset.card_eq_one.mp h).choose
  else none

/-- Characterization of `peelTarget idg s v = some u`. -/
theorem peelTarget_eq_some_iff (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) {v u : V} :
    peelTarget idg s v = some u ↔ accessibles idg s.support v = {u} := by
  unfold peelTarget
  split_ifs with h
  · constructor
    · intro hEq
      cases hEq
      exact (Finset.card_eq_one.mp h).choose_spec
    · intro hEq
      have hspec := (Finset.card_eq_one.mp h).choose_spec
      have : (Finset.card_eq_one.mp h).choose = u := by
        rw [← Finset.singleton_inj, ← hspec, hEq]
      rw [this]
  · constructor
    · intro hEq; cases hEq
    · intro hEq
      exact absurd (by rw [hEq, Finset.card_singleton]) h

/-- Whether node `v` peels its unique leaf edge during `Peeling` (`main.tex`, Algorithm 4,
L1182). -/
def peelsLeaf (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) (v : V) : Bool :=
  decide (s.cid v ≠ idg.nodeId v) && decide ((accessibles idg s.support v).card = 1)

/-- Boolean characterization of `peelsLeaf`. -/
theorem peelsLeaf_eq_true_iff (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) (v : V) :
    peelsLeaf idg s v = true ↔
      s.cid v ≠ idg.nodeId v ∧ (accessibles idg s.support v).card = 1 := by
  unfold peelsLeaf
  simp

/-- **Algorithm 4 — Peeling** (`main.tex`, `alg:peeling`, L1177–1194): every non-root leaf peels
its unique accessible edge; if it holds a defect, the edge is added to `correction` and the
parent's defect bit is flipped. -/
noncomputable def stepPeeling (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : ALUFState V where
  stage := s.stage
  defect u :=
    if peelsLeaf idg s u then false
    else
      let flips := (Finset.univ.filter fun v ↦
        peelsLeaf idg s v = true ∧ s.defect v = true ∧ peelTarget idg s v = some u).card
      xor (s.defect u) (decide (flips % 2 = 1))
  active := s.active
  cid := s.cid
  anyon := s.anyon
  pointer := s.pointer
  busy v := peelsLeaf idg s v
  support e :=
    Sym2.lift ⟨fun u w ↦
      if (peelsLeaf idg s u = true ∧ peelTarget idg s u = some w) ∨
          (peelsLeaf idg s w = true ∧ peelTarget idg s w = some u) then .zero
      else s.support s(u, w),
      fun u w ↦ by
        dsimp only
        rw [Sym2.eq_swap]
        by_cases h : (peelsLeaf idg s u = true ∧ peelTarget idg s u = some w) ∨
            (peelsLeaf idg s w = true ∧ peelTarget idg s w = some u)
        · simp [h, h.symm]
        · have h' : ¬ ((peelsLeaf idg s w = true ∧ peelTarget idg s w = some u) ∨
              (peelsLeaf idg s u = true ∧ peelTarget idg s u = some w)) :=
            fun hx ↦ h hx.symm
          simp [h, h']⟩ e
  correction :=
    s.correction ∪
      ((Finset.univ.filter fun v ↦ peelsLeaf idg s v = true ∧ s.defect v = true).biUnion fun v ↦
        match peelTarget idg s v with
        | some u => {s(v, u)}
        | none => ∅)

/-- Support evaluation on `s(u, w)` after `stepPeeling`. -/
theorem stepPeeling_support_mk (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) (u w : V) :
    (stepPeeling idg s).support s(u, w) =
      if (peelsLeaf idg s u = true ∧ peelTarget idg s u = some w) ∨
          (peelsLeaf idg s w = true ∧ peelTarget idg s w = some u) then .zero
      else s.support s(u, w) := by
  unfold stepPeeling
  rfl

/-- `stepPeeling` preserves `stage`. -/
@[simp]
theorem stepPeeling_stage (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : (stepPeeling idg s).stage = s.stage := by unfold stepPeeling; rfl

/-- `stepPeeling` preserves `cid`. -/
@[simp]
theorem stepPeeling_cid (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : (stepPeeling idg s).cid = s.cid := by unfold stepPeeling; rfl

/-- `stepPeeling` busy flag equals `peelsLeaf`. -/
@[simp]
theorem stepPeeling_busy (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) (v : V) : (stepPeeling idg s).busy v = peelsLeaf idg s v := by
  unfold stepPeeling; rfl

/-- `stepPeeling` defect update equation. -/
theorem stepPeeling_defect (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) (u : V) :
    (stepPeeling idg s).defect u =
      if peelsLeaf idg s u then false
      else xor (s.defect u) (decide ((Finset.univ.filter fun v ↦
        peelsLeaf idg s v = true ∧ s.defect v = true ∧
          peelTarget idg s v = some u).card % 2 = 1)) := by
  unfold stepPeeling; rfl

/-- `stepPeeling` correction update equation. -/
theorem stepPeeling_correction (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) :
    (stepPeeling idg s).correction =
      s.correction ∪
        ((Finset.univ.filter fun v ↦ peelsLeaf idg s v = true ∧ s.defect v = true).biUnion fun v ↦
          match peelTarget idg s v with
          | some u => {s(v, u)}
          | none => ∅) := by
  unfold stepPeeling; rfl

/-- Dispatch the node procedure corresponding to `s.stage`. -/
noncomputable def stepNodeForStage (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : ALUFState V :=
  match s.stage with
  | .growing => stepGrowing s
  | .merging => stepMerging idg s
  | .presyncing => stepPresyncing idg s
  | .syncing => stepSyncing idg s
  | .burning => stepBurning s
  | .peeling => stepPeeling idg s
  | .done => s

/-- Unfolding lemma for `stepNodeForStage`. -/
theorem stepNodeForStage_eq (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) :
    stepNodeForStage idg s =
      match s.stage with
      | .growing => stepGrowing s
      | .merging => stepMerging idg s
      | .presyncing => stepPresyncing idg s
      | .syncing => stepSyncing idg s
      | .burning => stepBurning s
      | .peeling => stepPeeling idg s
      | .done => s := by
  unfold stepNodeForStage; rfl

/-- **Algorithm 1 — AdvanceAlmostLocalController** (`main.tex`, `alg:controller_advance`,
L927–945): advance `stage` whenever no node is busy; after `syncing`, branch to `burning` if no
node is active and otherwise loop back to `growing`. -/
def advanceAlmostLocalController (s : ALUFState V) : Stage :=
  if ∀ v : V, s.busy v = false then
    if s.stage = .syncing then
      if ∀ v : V, s.active v = false then .burning else .growing
    else s.stage.next
  else s.stage

/-- Unfolding lemma for `advanceAlmostLocalController`. -/
theorem advanceAlmostLocalController_eq (s : ALUFState V) :
    advanceAlmostLocalController s =
      if ∀ v : V, s.busy v = false then
        if s.stage = .syncing then
          if ∀ v : V, s.active v = false then .burning else .growing
        else s.stage.next
      else s.stage := by
  unfold advanceAlmostLocalController; rfl

/-- One synchronous ALUF timestep: nodes execute their stage procedure and the controller
advances `stage` per Algorithm 1. -/
noncomputable def alufStep (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : ALUFState V :=
  let s₁ := stepNodeForStage idg s
  { s₁ with stage := advanceAlmostLocalController s₁ }

/-- Unfolding lemma for `alufStep`. -/
theorem alufStep_eq (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj] (s : ALUFState V) :
    alufStep idg s =
      let s₁ := stepNodeForStage idg s
      { s₁ with stage := advanceAlmostLocalController s₁ } := by
  unfold alufStep; rfl

end ALUFProcedures

section PointerAndAnyonInvariants

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Structural pointer and CID invariant maintained throughout ALUF syndrome validation:
1. `cid v ≤ nodeId v`
2. `pointer v = none ↔ cid v = nodeId v`
3. every `cid v` is the `nodeId` of a reachable vertex in `grownGraph`
4. every pointer `v → u` traverses a fully grown edge with `cid u ≤ cid v`
5. there exists a rank function `rank : V → ℕ` such that every pointer `v → u` strictly decreases
   the lexicographic pair `(cid, rank)` (guaranteeing pointer acyclicity). -/
def PointerValid (idg : IndexedDecodingGraph V) (sup : Sym2 V → EdgeSupport)
    (cid : V → ℕ) (ptr : V → Option V) : Prop :=
  (∀ v, cid v ≤ idg.nodeId v) ∧
  (∀ v, ptr v = none ↔ cid v = idg.nodeId v) ∧
  (∀ v, ∃ r, (grownGraph idg sup).Reachable v r ∧ cid v = idg.nodeId r) ∧
  (∀ v u, ptr v = some u → idg.graph.Adj v u ∧ sup s(v, u) = .full ∧ cid u ≤ cid v) ∧
  (∃ rank : V → ℕ, ∀ v u, ptr v = some u →
    cid u < cid v ∨ (cid u = cid v ∧ rank u < rank v))

/-- Projection 1 of `PointerValid`: `cid v ≤ nodeId v`. -/
theorem PointerValid.cid_le {idg : IndexedDecodingGraph V} {sup : Sym2 V → EdgeSupport}
    {cid : V → ℕ} {ptr : V → Option V} (h : PointerValid idg sup cid ptr) (v : V) :
    cid v ≤ idg.nodeId v := h.1 v

/-- Projection 2 of `PointerValid`: `ptr v = none ↔ cid v = nodeId v`. -/
theorem PointerValid.pointer_none_iff {idg : IndexedDecodingGraph V} {sup : Sym2 V → EdgeSupport}
    {cid : V → ℕ} {ptr : V → Option V} (h : PointerValid idg sup cid ptr) (v : V) :
    ptr v = none ↔ cid v = idg.nodeId v := h.2.1 v

/-- Projection 3 of `PointerValid`: every `cid v` is the `nodeId` of a reachable vertex. -/
theorem PointerValid.cid_reachable {idg : IndexedDecodingGraph V} {sup : Sym2 V → EdgeSupport}
    {cid : V → ℕ} {ptr : V → Option V} (h : PointerValid idg sup cid ptr) (v : V) :
    ∃ r, (grownGraph idg sup).Reachable v r ∧ cid v = idg.nodeId r := h.2.2.1 v

/-- Projection 4 of `PointerValid`: every pointer traverses a fully grown edge with
`cid u ≤ cid v`. -/
theorem PointerValid.pointer_spec {idg : IndexedDecodingGraph V} {sup : Sym2 V → EdgeSupport}
    {cid : V → ℕ} {ptr : V → Option V} (h : PointerValid idg sup cid ptr) {v u : V}
    (hp : ptr v = some u) : idg.graph.Adj v u ∧ sup s(v, u) = .full ∧ cid u ≤ cid v :=
  h.2.2.2.1 v u hp

/-- Projection 5 of `PointerValid`: existence of a strictly decreasing `(cid, rank)` witness. -/
theorem PointerValid.exists_rank {idg : IndexedDecodingGraph V} {sup : Sym2 V → EdgeSupport}
    {cid : V → ℕ} {ptr : V → Option V} (h : PointerValid idg sup cid ptr) :
    ∃ rank : V → ℕ, ∀ v u, ptr v = some u →
      cid u < cid v ∨ (cid u = cid v ∧ rank u < rank v) := h.2.2.2.2

/-- The initial ALUF state satisfies `PointerValid`. -/
theorem pointerValid_alufInit (idg : IndexedDecodingGraph V) (S : Finset V) :
    PointerValid idg (alufInit idg S).support (alufInit idg S).cid (alufInit idg S).pointer := by
  refine ⟨fun _ ↦ le_rfl, fun _ ↦ by simp [alufInit],
    fun v ↦ ⟨v, SimpleGraph.Reachable.refl v, rfl⟩,
    fun _ _ h ↦ by simp [alufInit] at h,
    ⟨fun _ ↦ 0, fun _ _ h ↦ by simp [alufInit] at h⟩⟩

/-- `PointerValid` is preserved by `stepGrowing` (monotonic edge-support growth). -/
theorem pointerValid_stepGrowing {idg : IndexedDecodingGraph V} {s : ALUFState V}
    (h : PointerValid idg s.support s.cid s.pointer) :
    PointerValid idg (stepGrowing s).support (stepGrowing s).cid
      (stepGrowing s).pointer := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, ?_, ?_, h5⟩
  · intro v
    obtain ⟨r, hreach, hcid⟩ := h3 v
    exact ⟨r, hreach.mono (grownGraph_le_stepGrowing idg s), hcid⟩
  · intro v u hptr
    obtain ⟨hadj, hfull, hle⟩ := h4 v u hptr
    exact ⟨hadj, stepGrowing_support_full s hfull, hle⟩

/-- `PointerValid` is preserved by `stepMerging` (minimum-CID flooding + pointer updates). -/
theorem pointerValid_stepMerging {idg : IndexedDecodingGraph V} [DecidableRel idg.graph.Adj]
    {s : ALUFState V} (h : PointerValid idg s.support s.cid s.pointer) :
    PointerValid idg (stepMerging idg s).support (stepMerging idg s).cid
      (stepMerging idg s).pointer := by
  obtain ⟨h1, h2, h3, h4, rank, hrank⟩ := h
  have hcid_le_old : ∀ v, (stepMerging idg s).cid v ≤ s.cid v := by
    intro v
    simp only [stepMerging]
    cases hb : bestLowerNeighbor idg s v with
    | none => exact le_rfl
    | some u => exact le_of_lt (bestLowerNeighbor_spec idg s hb).2.1
  refine ⟨fun v ↦ le_trans (hcid_le_old v) (h1 v), ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [stepMerging]
    cases hb : bestLowerNeighbor idg s v with
    | none => exact h2 v
    | some u =>
      have hlt := (bestLowerNeighbor_spec idg s hb).2.1
      have hle := h1 v
      simp only [reduceCtorEq, false_iff]
      omega
  · intro v
    simp only [stepMerging]
    cases hb : bestLowerNeighbor idg s v with
    | none => exact h3 v
    | some u =>
      have hspec := bestLowerNeighbor_spec idg s hb
      have hadj : (grownGraph idg s.support).Adj v u :=
        (grownGraph_adj_iff_mem_accessibles idg s.support).mpr hspec.1
      obtain ⟨r, hreach, hcid⟩ := h3 u
      exact ⟨r, hadj.reachable.trans hreach, hcid⟩
  · intro v u hptr
    simp only [stepMerging] at hptr ⊢
    cases hb : bestLowerNeighbor idg s v with
    | none =>
      rw [hb] at hptr
      obtain ⟨hadj, hfull, hle⟩ := h4 v u hptr
      exact ⟨hadj, hfull, le_trans (hcid_le_old u) hle⟩
    | some w =>
      rw [hb] at hptr
      cases hptr
      have hspec := bestLowerNeighbor_spec idg s hb
      have hmem := (mem_accessibles_iff idg s.support).mp hspec.1
      exact ⟨hmem.1, hmem.2, hcid_le_old u⟩
  · let M : ℕ := Finset.univ.sup rank + 1
    have hrank_lt_M : ∀ x : V, rank x < M := by
      intro x
      have hle : rank x ≤ Finset.univ.sup rank := Finset.le_sup (f := rank) (Finset.mem_univ x)
      dsimp only [M]
      omega
    let rank' : V → ℕ := fun x ↦ if (stepMerging idg s).cid x < s.cid x then M else rank x
    refine ⟨rank', fun v u hptr ↦ ?_⟩
    simp only [stepMerging] at hptr
    cases hb : bestLowerNeighbor idg s v with
    | some w =>
      rw [hb] at hptr
      cases hptr
      have hspec := bestLowerNeighbor_spec idg s hb
      have hv_cid : (stepMerging idg s).cid v = s.cid u := by simp [stepMerging, hb]
      have hv_lt : (stepMerging idg s).cid v < s.cid v := by rw [hv_cid]; exact hspec.2.1
      have hv_rank : rank' v = M := by simp [rank', hv_lt]
      by_cases hu_lt : (stepMerging idg s).cid u < s.cid u
      · left; omega
      · right
        have hu_eq : (stepMerging idg s).cid u = s.cid u := by
          have := hcid_le_old u; omega
        have hu_rank : rank' u = rank u := by simp [rank', hu_lt]
        exact ⟨by omega, by rw [hu_rank, hv_rank]; exact hrank_lt_M u⟩
    | none =>
      rw [hb] at hptr
      have hv_eq : (stepMerging idg s).cid v = s.cid v := by simp [stepMerging, hb]
      have hv_notlt : ¬ (stepMerging idg s).cid v < s.cid v := by omega
      have hv_rank : rank' v = rank v := by simp [rank', hv_notlt]
      have hle_old := (h4 v u hptr).2.2
      by_cases hu_lt : (stepMerging idg s).cid u < s.cid u
      · left; omega
      · have hu_eq : (stepMerging idg s).cid u = s.cid u := by
          have := hcid_le_old u; omega
        have hu_rank : rank' u = rank u := by simp [rank', hu_lt]
        rw [hu_eq, hv_eq, hu_rank, hv_rank]
        exact hrank v u hptr

/-- **Pointer Acyclicity Theorem**: whenever `PointerValid` holds, the undirected pointer graph
`pointerGraph idg ptr` is acyclic (`main.tex`, Section 3.2.2, L1141–1144). -/
theorem PointerValid.isAcyclic {idg : IndexedDecodingGraph V} {sup : Sym2 V → EdgeSupport}
    {cid : V → ℕ} {ptr : V → Option V} (h : PointerValid idg sup cid ptr) :
    (pointerGraph idg ptr).IsAcyclic := by
  classical
  obtain ⟨_, _, _, _, rank, hrank⟩ := h
  intro v c hc
  let M : ℕ := Finset.univ.sup rank + 1
  let key : V → ℕ := fun x ↦ cid x * M + rank x
  have hkey_lt : ∀ x y, ptr x = some y → key y < key x := by
    intro x y hxy
    have hrx : rank x < M := by
      have hle := Finset.le_sup (f := rank) (Finset.mem_univ x); dsimp only [M]; omega
    have hry : rank y < M := by
      have hle := Finset.le_sup (f := rank) (Finset.mem_univ y); dsimp only [M]; omega
    rcases hrank x y hxy with hlt | ⟨heq, hlt⟩
    · have : (cid y + 1) * M ≤ cid x * M := Nat.mul_le_mul_right M hlt
      simp only [key]
      nlinarith
    · simp only [key, heq]; omega
  let suppFin : Finset V := c.support.toFinset
  have hne : suppFin.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image suppFin key hne
  have hu_supp : u ∈ c.support := List.mem_toFinset.mp hu_mem
  have hncard : (c.toSubgraph.neighborSet u).ncard = 2 :=
    hc.ncard_neighborSet_toSubgraph_eq_two hu_supp
  have hfin : (c.toSubgraph.neighborSet u).Finite := Set.toFinite _
  have hcard2 : hfin.toFinset.card = 2 := by
    rwa [← Set.ncard_eq_toFinset_card _ hfin]
  obtain ⟨w₁, w₂, hwne, hpair⟩ := Finset.card_eq_two.mp hcard2
  have hw₁_mem : w₁ ∈ c.toSubgraph.neighborSet u := by
    have : w₁ ∈ hfin.toFinset := by rw [hpair]; simp
    exact hfin.mem_toFinset.mp this
  have hw₂_mem : w₂ ∈ c.toSubgraph.neighborSet u := by
    have : w₂ ∈ hfin.toFinset := by rw [hpair]; simp
    exact hfin.mem_toFinset.mp this
  have hadj₁ : (pointerGraph idg ptr).Adj u w₁ := c.toSubgraph.adj_sub hw₁_mem
  have hadj₂ : (pointerGraph idg ptr).Adj u w₂ := c.toSubgraph.adj_sub hw₂_mem
  have hw₁_supp : w₁ ∈ c.support := by
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph]
    exact c.toSubgraph.edge_vert hw₁_mem.symm
  have hw₂_supp : w₂ ∈ c.support := by
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph]
    exact c.toSubgraph.edge_vert hw₂_mem.symm
  have hptr₁ : ptr u = some w₁ := by
    rcases hadj₁.2 with h1 | h2
    · exact h1
    · have hlt := hkey_lt w₁ u h2
      have hle := hu_max w₁ (List.mem_toFinset.mpr hw₁_supp)
      omega
  have hptr₂ : ptr u = some w₂ := by
    rcases hadj₂.2 with h1 | h2
    · exact h1
    · have hlt := hkey_lt w₂ u h2
      have hle := hu_max w₂ (List.mem_toFinset.mpr hw₂_supp)
      omega
  rw [hptr₁] at hptr₂
  exact hwne (Option.some.inj hptr₂)

/-- Every node reaches a root (`ptr r = none`) in `pointerGraph idg ptr` whenever `PointerValid`
holds. -/
theorem PointerValid.exists_root_reachable {idg : IndexedDecodingGraph V}
    {sup : Sym2 V → EdgeSupport} {cid : V → ℕ} {ptr : V → Option V}
    (h : PointerValid idg sup cid ptr) :
    ∀ v : V, ∃ r : V, ptr r = none ∧ (pointerGraph idg ptr).Reachable v r := by
  classical
  obtain ⟨_, _, _, h4, rank, hrank⟩ := h
  let M : ℕ := Finset.univ.sup rank + 1
  let key : V → ℕ := fun x ↦ cid x * M + rank x
  have hkey_lt : ∀ x y, ptr x = some y → key y < key x := by
    intro x y hxy
    have hrx : rank x < M := by
      have hle := Finset.le_sup (f := rank) (Finset.mem_univ x); dsimp only [M]; omega
    have hry : rank y < M := by
      have hle := Finset.le_sup (f := rank) (Finset.mem_univ y); dsimp only [M]; omega
    rcases hrank x y hxy with hlt | ⟨heq, hlt⟩
    · have : (cid y + 1) * M ≤ cid x * M := Nat.mul_le_mul_right M hlt
      simp only [key]
      nlinarith
    · simp only [key, heq]; omega
  suffices ∀ (k : ℕ) (v : V), key v ≤ k →
      ∃ r : V, ptr r = none ∧ (pointerGraph idg ptr).Reachable v r by
    intro v; exact this (key v) v le_rfl
  intro k
  induction k with
  | zero =>
    intro v hv
    cases hp : ptr v with
    | none => exact ⟨v, hp, SimpleGraph.Reachable.refl v⟩
    | some u =>
      have := hkey_lt v u hp
      omega
  | succ k ih =>
    intro v hv
    cases hp : ptr v with
    | none => exact ⟨v, hp, SimpleGraph.Reachable.refl v⟩
    | some u =>
      have hlt := hkey_lt v u hp
      obtain ⟨r, hr, hreach⟩ := ih u (by omega)
      have hadj : (pointerGraph idg ptr).Adj v u := ⟨(h4 v u hp).1, Or.inl hp⟩
      exact ⟨r, hr, hadj.reachable.trans hreach⟩

/-- `pointerGraph idg ptr` is always a subgraph of `grownGraph idg sup` under `PointerValid`. -/
theorem PointerValid.pointerGraph_le_grownGraph {idg : IndexedDecodingGraph V}
    {sup : Sym2 V → EdgeSupport} {cid : V → ℕ} {ptr : V → Option V}
    (h : PointerValid idg sup cid ptr) :
    pointerGraph idg ptr ≤ grownGraph idg sup := by
  intro u v huv
  rcases huv.2 with h1 | h2
  · exact ⟨huv.1, (h.2.2.2.1 u v h1).2.1⟩
  · exact ⟨huv.1, by simpa [Sym2.eq_swap] using (h.2.2.2.1 v u h2).2.1⟩

/-- Total number of anyons currently present in the lattice (`main.tex`, L1100–1103). -/
def anyonCount (s : ALUFState V) : ℕ :=
  (Finset.univ.filter (fun v ↦ s.anyon v = true)).card

/-- Initial anyon count equals the number of defects `|S|`. -/
theorem anyonCount_alufInit (idg : IndexedDecodingGraph V) (S : Finset V) :
    anyonCount (alufInit idg S) = S.card := by
  unfold anyonCount alufInit
  congr 1
  ext v; simp

/-- **Anyon Monotonicity Theorem** (`main.tex`, L1100–1103): every `Merging` step never increases
the total number of anyons (anyons only move or annihilate in pairs). -/
theorem anyonCount_stepMerging_le (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) :
    anyonCount (stepMerging idg s) ≤ anyonCount s := by
  let dest : V → V := fun v ↦
    if relaysAnyon idg s v then (s.pointer v).getD v else v
  let oldAnyons := Finset.univ.filter (fun v ↦ s.anyon v = true)
  let newAnyons := Finset.univ.filter (fun u ↦ (stepMerging idg s).anyon u = true)
  have hsub : newAnyons ⊆ oldAnyons.image dest := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hu_anyon : (stepMerging idg s).anyon u = true := hu.2
    simp only [stepMerging] at hu_anyon
    by_cases hodd : (Finset.univ.filter (fun v ↦
        relaysAnyon idg s v = true ∧ s.pointer v = some u)).card % 2 = 1
    · have hne : (Finset.univ.filter (fun v ↦
          relaysAnyon idg s v = true ∧ s.pointer v = some u)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      rw [Finset.mem_filter] at hv
      have hrel : relaysAnyon idg s v = true := hv.2.1
      have hvp : s.pointer v = some u := hv.2.2
      have hva : s.anyon v = true := by
        simp only [relaysAnyon, Bool.and_eq_true] at hrel
        exact hrel.2
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hva⟩, by
        simp [dest, hrel, hvp]⟩
    · have hdec : decide ((Finset.univ.filter (fun v ↦
          relaysAnyon idg s v = true ∧ s.pointer v = some u)).card % 2 = 1) = false :=
        decide_eq_false hodd
      rw [hdec, Bool.xor_false] at hu_anyon
      by_cases hru : relaysAnyon idg s u = true
      · simp [hru] at hu_anyon
      · have hru' : relaysAnyon idg s u = false := Bool.eq_false_iff.mpr hru
        simp only [hru', Bool.false_eq_true, ↓reduceIte] at hu_anyon
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_anyon⟩, by
          simp [dest, hru']⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- **Anyon Parity Conservation Theorem** (`main.tex`, L1043–1044): for any pointer-closed set
`K : Finset V` (in particular, any connected component of `grownGraph`), `stepMerging` preserves
the parity of the number of anyons in `K`. -/
theorem stepMerging_anyon_parity_preserved (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] {s : ALUFState V}
    (hptr : PointerValid idg s.support s.cid s.pointer)
    {K : Finset V}
    (hclosed_out : ∀ v ∈ K, ∀ u, s.pointer v = some u → u ∈ K)
    (hclosed_in : ∀ v, ∀ u ∈ K, s.pointer v = some u → v ∈ K) :
    (K.filter (fun u ↦ (stepMerging idg s).anyon u = true)).card % 2 =
      (K.filter (fun v ↦ s.anyon v = true)).card % 2 := by
  have hsum_filter : ∀ (p : V → Bool),
      (K.filter (fun v ↦ p v = true)).card = ∑ v ∈ K, if p v then 1 else 0 := by
    intro p
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum_filter, hsum_filter]
  have hpt : ∀ u ∈ K,
      (if (stepMerging idg s).anyon u then 1 else 0) % 2 =
        ((if relaysAnyon idg s u then 0 else if s.anyon u then 1 else 0) +
          (K.filter (fun v ↦ relaysAnyon idg s v = true ∧ s.pointer v = some u)).card) % 2 := by
    intro u hu
    have hfilt_eq :
        Finset.univ.filter (fun v ↦ relaysAnyon idg s v = true ∧ s.pointer v = some u) =
          K.filter (fun v ↦ relaysAnyon idg s v = true ∧ s.pointer v = some u) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨hclosed_in v u hu h.2, h⟩, fun h ↦ h.2⟩
    simp only [stepMerging, hfilt_eq]
    cases relaysAnyon idg s u <;> cases s.anyon u <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, Bool.true_xor,
        decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, zero_add] <;>
      split_ifs <;> omega
  have hsum_mod :
      (∑ u ∈ K, if (stepMerging idg s).anyon u then 1 else 0) % 2 =
      (∑ u ∈ K, ((if relaysAnyon idg s u then 0 else if s.anyon u then 1 else 0) +
        (K.filter (fun v ↦ relaysAnyon idg s v = true ∧ s.pointer v = some u)).card)) % 2 := by
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    exact Finset.sum_congr rfl hpt
  rw [hsum_mod, Finset.sum_add_distrib]
  have hdouble :
      ∑ u ∈ K, (K.filter (fun v ↦ relaysAnyon idg s v = true ∧ s.pointer v = some u)).card =
        ∑ v ∈ K, if relaysAnyon idg s v then 1 else 0 := by
    have h1 : ∀ u ∈ K,
        (K.filter (fun v ↦ relaysAnyon idg s v = true ∧ s.pointer v = some u)).card =
          ∑ v ∈ K, if relaysAnyon idg s v = true ∧ s.pointer v = some u then 1 else 0 := by
      intro u _
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hrel : relaysAnyon idg s v = true
    · have hne : s.cid v ≠ idg.nodeId v := by
        simp only [relaysAnyon, Bool.and_eq_true, decide_eq_true_eq] at hrel
        exact hrel.1.2
      have hp_ne : s.pointer v ≠ none := fun hnone ↦ hne ((hptr.2.1 v).mp hnone)
      obtain ⟨u₀, hu₀⟩ := Option.ne_none_iff_exists'.mp hp_ne
      have hu₀K : u₀ ∈ K := hclosed_out v hv u₀ hu₀
      have hterm : (∑ u ∈ K, if relaysAnyon idg s v = true ∧ s.pointer v = some u then 1 else 0) =
          1 := by
        rw [Finset.sum_eq_single u₀]
        · simp [hrel, hu₀]
        · intro u _ hune
          simp [hu₀, hune.symm]
        · intro hnot; exact absurd hu₀K hnot
      rw [hterm]
      simp [hrel]
    · simp [hrel]
  rw [hdouble, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  by_cases hrel : relaysAnyon idg s v = true
  · have hva : s.anyon v = true := by
      simp only [relaysAnyon, Bool.and_eq_true] at hrel
      exact hrel.2
    simp [hrel, hva]
  · simp [hrel]

/-- Boundary-free cluster parity invariant: for every connected component `K = clusterFinset v`
of `grownGraph` containing no boundary vertex, the parity of anyons in `K` equals the parity of
defects `S ∩ K`. -/
def AnyonParityValid (idg : IndexedDecodingGraph V)
    (S : Finset V) (s : ALUFState V) : Prop :=
  ∀ v : V,
    let K := clusterFinset idg s.support v
    Disjoint idg.boundary K →
    (K.filter (fun w ↦ s.anyon w = true)).card % 2 = (K.filter (fun w ↦ w ∈ S)).card % 2

/-- Projection of `AnyonParityValid` to a boundary-free cluster. -/
theorem AnyonParityValid.parity_eq {idg : IndexedDecodingGraph V} {S : Finset V} {s : ALUFState V}
    (h : AnyonParityValid idg S s) (v : V)
    (hdisj : Disjoint idg.boundary (clusterFinset idg s.support v)) :
    ((clusterFinset idg s.support v).filter (fun w ↦ s.anyon w = true)).card % 2 =
      ((clusterFinset idg s.support v).filter (fun w ↦ w ∈ S)).card % 2 :=
  h v hdisj

/-- Transfer `AnyonParityValid` across states with identical `support` and `anyon`. -/
theorem AnyonParityValid.of_support_anyon_eq {idg : IndexedDecodingGraph V} {S : Finset V}
    {s₁ s₂ : ALUFState V} (h : AnyonParityValid idg S s₁)
    (hsup : s₂.support = s₁.support) (hany : s₂.anyon = s₁.anyon) :
    AnyonParityValid idg S s₂ := by
  intro v K hdisj
  have hK : K = clusterFinset idg s₁.support v := by simp [K, hsup]
  simpa [hK, hany] using h v (hK ▸ hdisj)

/-- The initial state satisfies `AnyonParityValid`. -/
theorem anyonParityValid_alufInit (idg : IndexedDecodingGraph V) (S : Finset V) :
    AnyonParityValid idg S (alufInit idg S) := by
  intro v K _
  simp [alufInit]

/-- `AnyonParityValid` is preserved by `stepMerging`. -/
theorem anyonParityValid_stepMerging {idg : IndexedDecodingGraph V} [DecidableRel idg.graph.Adj]
    {S : Finset V} {s : ALUFState V}
    (hptr : PointerValid idg s.support s.cid s.pointer)
    (hpar : AnyonParityValid idg S s) :
    AnyonParityValid idg S (stepMerging idg s) := by
  intro v K hdisj
  have hKeq : K = clusterFinset idg s.support v := rfl
  have hpres := stepMerging_anyon_parity_preserved idg hptr (K := K)
    (fun x hx u hpu ↦ by
      rw [hKeq, mem_clusterFinset_iff] at hx ⊢
      have hadj : (grownGraph idg s.support).Adj x u :=
        ⟨(hptr.2.2.2.1 x u hpu).1, (hptr.2.2.2.1 x u hpu).2.1⟩
      exact hx.trans hadj.reachable)
    (fun x u hu hpu ↦ by
      rw [hKeq, mem_clusterFinset_iff] at hu ⊢
      have hadj : (grownGraph idg s.support).Adj x u :=
        ⟨(hptr.2.2.2.1 x u hpu).1, (hptr.2.2.2.1 x u hpu).2.1⟩
      exact hu.trans hadj.symm.reachable)
  rw [hpres]
  exact hpar v hdisj

/-- `AnyonParityValid` is preserved by `stepGrowing` (merging boundary-free clusters adds parities
mod 2). -/
theorem anyonParityValid_stepGrowing {idg : IndexedDecodingGraph V}
    {S : Finset V} {s : ALUFState V}
    (hpar : AnyonParityValid idg S s) :
    AnyonParityValid idg S (stepGrowing s) := by
  classical
  intro v K hdisj
  let G₀ := grownGraph idg s.support
  let G₁ := grownGraph idg (stepGrowing s).support
  have hle : G₀ ≤ G₁ := grownGraph_le_stepGrowing idg s
  let comps : Finset G₀.ConnectedComponent := K.image G₀.connectedComponentMk
  have hpart_anyon :
      (K.filter (fun w ↦ s.anyon w = true)).card =
        ∑ c ∈ comps,
          ((Finset.univ.filter (fun w ↦ G₀.connectedComponentMk w = c)).filter
            (fun w ↦ s.anyon w = true)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, comps,
        Finset.mem_image]
      constructor
      · intro ⟨hwK, hwa⟩
        exact ⟨G₀.connectedComponentMk w, ⟨w, hwK, rfl⟩, rfl, hwa⟩
      · rintro ⟨_, ⟨x, hxK, rfl⟩, hcomp, hwa⟩
        have hreach0 : G₀.Reachable x w := (SimpleGraph.ConnectedComponent.eq.mp hcomp).symm
        have hx1 : G₁.Reachable v x := (mem_clusterFinset_iff idg _).mp hxK
        exact ⟨(mem_clusterFinset_iff idg _).mpr (hx1.trans (hreach0.mono hle)), hwa⟩
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).2
      exact hne (h1.symm.trans h2)
  have hpart_S :
      (K.filter (fun w ↦ w ∈ S)).card =
        ∑ c ∈ comps,
          ((Finset.univ.filter (fun w ↦ G₀.connectedComponentMk w = c)).filter
            (fun w ↦ w ∈ S)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, comps,
        Finset.mem_image]
      constructor
      · intro ⟨hwK, hwS⟩
        exact ⟨G₀.connectedComponentMk w, ⟨w, hwK, rfl⟩, rfl, hwS⟩
      · rintro ⟨_, ⟨x, hxK, rfl⟩, hcomp, hwS⟩
        have hreach0 : G₀.Reachable x w := (SimpleGraph.ConnectedComponent.eq.mp hcomp).symm
        have hx1 : G₁.Reachable v x := (mem_clusterFinset_iff idg _).mp hxK
        exact ⟨(mem_clusterFinset_iff idg _).mpr (hx1.trans (hreach0.mono hle)), hwS⟩
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).2
      exact hne (h1.symm.trans h2)
  change (K.filter (fun w ↦ s.anyon w = true)).card % 2 = _
  rw [hpart_anyon, hpart_S]
  conv_lhs => rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hc
  have hcomp_eq :
      Finset.univ.filter (fun w ↦ G₀.connectedComponentMk w = G₀.connectedComponentMk x) =
        clusterFinset idg s.support x := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.ConnectedComponent.eq,
      mem_clusterFinset_iff]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  rw [hcomp_eq]
  have hsub : clusterFinset idg s.support x ⊆ K := by
    intro w hw
    have hx1 : G₁.Reachable v x := (mem_clusterFinset_iff idg _).mp hxK
    exact (mem_clusterFinset_iff idg _).mpr
      (hx1.trans (((mem_clusterFinset_iff idg _).mp hw).mono hle))
  exact hpar x (hdisj.mono_right hsub)

end PointerAndAnyonInvariants

end Papers.arxiv_2305_18534
