module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_2308_10600.StraightLineRACPoly
public import Papers.arxiv_2308_10600.Subdivision

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary-Encoded `BRAC` Instances, Active Subgraphs, and Base-4 Edge Subdivision

Defines the computational instance type `BRACInstance` on `Cslib.Complexity.Graph`, its binary
encoding `encBRAC`, the decision problem `BRAC`, canonical non-isolated subgraphs
(`activeVerts`, `activeEdges`, `numEdges`), isolated-vertex invariance
(`hasBRACDrawing_of_induce_nonIsolated`, `mem_BRAC_iff_active`), and the base-4 bend-allocation
subdivision builder (`bendDigit`, `subdivEdges`, `subdivGraph_iso_canonGraph`).

## Main definitions

* `BRACInstance`, `encBRAC`, `edgeCapLookup`, `BRACInstance.betaFn`, `BRAC`.
* `activeVerts`, `activeEdges`, `numEdges`, `activeBetaFn`.
* `bendDigit`, `subdivOffset`, `subdivNumVerts`, `subdivEdgeSegs`, `subdivEdges`, `bendAllocFn`.

## Main results

* `length_activeVerts_le_two_mul`, `numEdges_eq_card_edgeFinset`, `numEdges_le_graph_edges`.
* `hasBRACDrawing_of_induce_nonIsolated`, `mem_BRAC_iff_active`.
* `subdivGraph_iso_canonGraph`: canonical isomorphism between `subdivideGraph` and `subdivEdges`.
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Complexity Cslib.Polygonal Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### 1. `BRACInstance`, Binary Encoding, and `BRAC` Decision Language -/

/-- A computational instance `(G, b, β)` of `$b$-bend $\beta$-restricted RAC Drawing`:
an encoded simple graph `graph`, a total bend budget `b`, and an explicit list `edgeCaps` of
undirected per-edge bend caps (defaulting to `3`, capped at `3`). -/
@[ext]
structure BRACInstance where
  /-- Input graph encoded by declared vertex and edge lists. -/
  graph : Cslib.Complexity.Graph
  /-- Total bend budget `b`. -/
  b : ℕ
  /-- Per-edge bend capacity overrides `((u, v), cap)`. -/
  edgeCaps : List ((ℕ × ℕ) × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Tuple encoding underlying `encBRAC`. -/
abbrev encBRACTuple :
    (Cslib.Complexity.Graph × (ℕ × List ((ℕ × ℕ) × ℕ))) ↪ List Bool :=
  encPair encGraph (encPair encNat (encList (encPair (encPair encNat encNat) encNat)))

/-- Binary encoding of `BRACInstance`. -/
@[expose] def encBRAC : BRACInstance ↪ List Bool :=
  (⟨fun x => (x.graph, (x.b, x.edgeCaps)),
    fun a b h => by
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl⟩ : BRACInstance ↪ _).trans encBRACTuple

/-- Unfolding `encBRAC` as `encBRACTuple`. -/
theorem encBRAC_apply (x : BRACInstance) :
    encBRAC x = encBRACTuple (x.graph, (x.b, x.edgeCaps)) := by rfl

/-- Exact encoded bit length of `encBRAC x`. -/
theorem length_encBRAC_eq (x : BRACInstance) :
    (encBRAC x).length =
      2 * (encGraph x.graph).length + 1 +
        (2 * (encNat x.b).length + 1 +
          (encList (encPair (encPair encNat encNat) encNat) x.edgeCaps).length) := by
  rw [encBRAC_apply, encBRACTuple, length_encPair, length_encPair]

/-- Converting `BRACInstance` to its tuple representation is polynomial-time. -/
theorem bracToTuple_polyTime :
    ComputableInPolyTime (fun x : BRACInstance => (x.graph, (x.b, x.edgeCaps)))
      encBRAC encBRACTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Constructing `BRACInstance` from its tuple representation is polynomial-time. -/
theorem bracOfTuple_polyTime :
    ComputableInPolyTime
      (fun t : Cslib.Complexity.Graph × (ℕ × List ((ℕ × ℕ) × ℕ)) =>
        (⟨t.1, t.2.1, t.2.2⟩ : BRACInstance))
      encBRACTuple encBRAC :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Reading `BRACInstance.graph` is polynomial-time. -/
@[fun_prop]
theorem encBRAC_graph_polyTime {γ : Type} {enc : γ ↪ List Bool} {f : γ → BRACInstance}
    (hf : ComputableInPolyTime f enc encBRAC) :
    ComputableInPolyTime (fun c => (f c).graph) enc encGraph :=
  ((ComputableInPolyTime.fst encGraph _).comp (bracToTuple_polyTime.comp hf)).of_enc_eq fun _ => rfl

/-- Reading `BRACInstance.b` is polynomial-time. -/
@[fun_prop]
theorem encBRAC_b_polyTime {γ : Type} {enc : γ ↪ List Bool} {f : γ → BRACInstance}
    (hf : ComputableInPolyTime f enc encBRAC) :
    ComputableInPolyTime (fun c => (f c).b) enc encNat :=
  ((ComputableInPolyTime.fst encNat _).comp
    ((ComputableInPolyTime.snd encGraph _).comp (bracToTuple_polyTime.comp hf))).of_enc_eq
      fun _ => rfl

/-- Reading `BRACInstance.edgeCaps` is polynomial-time. -/
@[fun_prop]
theorem encBRAC_edgeCaps_polyTime {γ : Type} {enc : γ ↪ List Bool} {f : γ → BRACInstance}
    (hf : ComputableInPolyTime f enc encBRAC) :
    ComputableInPolyTime (fun c => (f c).edgeCaps) enc
      (encList (encPair (encPair encNat encNat) encNat)) :=
  ((ComputableInPolyTime.snd encNat _).comp
    ((ComputableInPolyTime.snd encGraph _).comp (bracToTuple_polyTime.comp hf))).of_enc_eq
      fun _ => rfl

/-- Constructing `BRACInstance` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem encBRAC_mk_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {g : γ → Cslib.Complexity.Graph} {b : γ → ℕ} {caps : γ → List ((ℕ × ℕ) × ℕ)}
    (hg : ComputableInPolyTime g enc encGraph) (hb : ComputableInPolyTime b enc encNat)
    (hcaps : ComputableInPolyTime caps enc (encList (encPair (encPair encNat encNat) encNat))) :
    ComputableInPolyTime (fun c => (⟨g c, b c, caps c⟩ : BRACInstance)) enc encBRAC :=
  (bracOfTuple_polyTime.comp (hg.prod (hb.prod hcaps))).of_enc_eq fun _ => rfl

/-- Symmetric lookup of the bend cap `β({u, v}) ∈ {0, 1, 2, 3}` in `caps` (defaulting to `3`). -/
@[expose] def edgeCapLookup (caps : List ((ℕ × ℕ) × ℕ)) (u v : ℕ) : ℕ :=
  ((caps.filter fun p =>
      (decide (p.1.1 = u) && decide (p.1.2 = v)) ||
      (decide (p.1.1 = v) && decide (p.1.2 = u))).map fun p => min 3 p.2).getD 0 3

/-- Filter-and-map formula for `edgeCapLookup`. -/
theorem edgeCapLookup_eq (caps : List ((ℕ × ℕ) × ℕ)) (u v : ℕ) :
    edgeCapLookup caps u v =
      ((caps.filter fun p =>
          (decide (p.1.1 = u) && decide (p.1.2 = v)) ||
          (decide (p.1.1 = v) && decide (p.1.2 = u))).map fun p => min 3 p.2).getD 0 3 := by
  rfl

/-- `edgeCapLookup` is symmetric in `u` and `v`. -/
theorem edgeCapLookup_symm (caps : List ((ℕ × ℕ) × ℕ)) (u v : ℕ) :
    edgeCapLookup caps u v = edgeCapLookup caps v u := by
  unfold edgeCapLookup
  congr 3
  funext p
  exact Bool.or_comm _ _

/-- `edgeCapLookup` always returns a value at most `3`. -/
theorem edgeCapLookup_le (caps : List ((ℕ × ℕ) × ℕ)) (u v : ℕ) :
    edgeCapLookup caps u v ≤ 3 := by
  unfold edgeCapLookup
  set L := (caps.filter fun p =>
      (decide (p.1.1 = u) && decide (p.1.2 = v)) ||
      (decide (p.1.1 = v) && decide (p.1.2 = u))).map fun p => min 3 p.2
  cases hL : L with
  | nil => simp
  | cons a t =>
    simp only [List.getD_cons_zero]
    have hmem : a ∈ L := by rw [hL]; exact List.mem_cons_self
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hmem
    exact Nat.min_le_left 3 p.2

/-- The per-edge bend capacity function `β : Sym2 V(G) → Fin 4` of a `BRACInstance`. -/
def BRACInstance.betaFn (inst : BRACInstance) :
    Sym2 {v // v ∈ inst.graph.vertices} → Fin 4 :=
  Sym2.lift
    ⟨fun u v => ⟨edgeCapLookup inst.edgeCaps u.1 v.1, Nat.lt_succ_of_le (edgeCapLookup_le _ _ _)⟩,
     fun u v => Fin.ext (edgeCapLookup_symm inst.edgeCaps u.1 v.1)⟩

/-- Evaluation of `BRACInstance.betaFn` on an edge pair. -/
theorem BRACInstance.betaFn_mk (inst : BRACInstance) (u v : {w // w ∈ inst.graph.vertices}) :
    (inst.betaFn s(u, v) : ℕ) = edgeCapLookup inst.edgeCaps u.1 v.1 := by rfl

/-- The decision problem `$b$-bend $\beta$-restricted RAC Drawing` (`BRAC`, `main.tex:233`). -/
def BRAC : Set BRACInstance :=
  {inst | HasBRACDrawing inst.graph.induced inst.b inst.betaFn}

/-- Membership characterization for `BRAC`. -/
theorem mem_BRAC_iff (inst : BRACInstance) :
    inst ∈ BRAC ↔ HasBRACDrawing inst.graph.induced inst.b inst.betaFn := by rfl

/-! ### 2. Active Vertices, Canonical Undirected Edges, and Isolated-Vertex Reduction -/

/-- Distinct declared vertices of `G` with at least one declared neighbor. -/
@[expose] def activeVerts (G : Cslib.Complexity.Graph) : List ℕ :=
  G.distinctVertices.filter fun u => G.distinctVertices.any fun v => G.adjBool u v

/-- Canonical ordered undirected edge list `(i, j)` (`i < j`) on `Fin (activeVerts G).length`. -/
@[expose] def activeEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let vs := activeVerts G
  (List.range vs.length).flatMap fun i =>
    ((List.range vs.length).filter fun j =>
      decide (i < j) && G.adjBool (vs.getD i 0) (vs.getD j 0)).map fun j => (i, j)

/-- Explicit `flatMap` formula for `activeEdges`. -/
theorem activeEdges_eq (G : Cslib.Complexity.Graph) :
    activeEdges G =
      (List.range (activeVerts G).length).flatMap fun i =>
        ((List.range (activeVerts G).length).filter fun j =>
          decide (i < j) &&
            G.adjBool ((activeVerts G).getD i 0) ((activeVerts G).getD j 0)).map fun j =>
              (i, j) := by
  rfl

/-- Exact number of undirected edges `m = |E(G)|` of a `BRACInstance`. -/
@[expose] def numEdges (inst : BRACInstance) : ℕ :=
  (activeEdges inst.graph).length

/-- `activeVerts G` has no duplicate entries. -/
theorem nodup_activeVerts (G : Cslib.Complexity.Graph) : (activeVerts G).Nodup :=
  G.nodup_distinctVertices.filter _

/-- Membership characterization for `activeVerts G`. -/
theorem mem_activeVerts_iff (G : Cslib.Complexity.Graph) (u : ℕ) :
    u ∈ activeVerts G ↔ u ∈ G.vertices ∧ ∃ v ∈ G.vertices, G.toSimpleGraph.Adj u v := by
  simp only [activeVerts, List.mem_filter, List.any_eq_true, Graph.mem_distinctVertices,
    Graph.adjBool_eq_true_iff]

/-- Every listed pair in `activeEdges G` satisfies `i < j < (activeVerts G).length`. -/
theorem validCanonEdges_activeEdges (G : Cslib.Complexity.Graph) :
    ValidCanonEdges (activeVerts G).length (activeEdges G) := by
  rw [validCanonEdges_iff]
  intro e he
  simp only [activeEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨i, _, j, ⟨hj, hij, _⟩, rfl⟩ := he
  exact ⟨hij, hj⟩

/-- Membership characterization for `activeEdges G`. -/
theorem mem_activeEdges_iff (G : Cslib.Complexity.Graph) (i j : ℕ) :
    (i, j) ∈ activeEdges G ↔
      i < j ∧ j < (activeVerts G).length ∧
        G.toSimpleGraph.Adj ((activeVerts G).getD i 0) ((activeVerts G).getD j 0) := by
  simp only [activeEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨i', _, j', ⟨hj', hij', hadj⟩, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact ⟨hij', hj', hadj⟩
  · rintro ⟨hij, hj, hadj⟩
    exact ⟨i, lt_trans hij hj, j, ⟨hj, hij, hadj⟩, rfl⟩

/-- `activeEdges G` has no duplicate pairs. -/
theorem nodup_activeEdges (G : Cslib.Complexity.Graph) : (activeEdges G).Nodup := by
  unfold activeEdges
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · exact ((List.nodup_range.filter _).map fun a b h => (Prod.mk.inj h).2)
  · exact List.nodup_range.imp fun {i j} hij => by
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro p hp1 hp2
      simp only [List.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hij (Prod.mk.inj h2).1.symm

/-- Every active vertex is incident to some edge, so `|activeVerts G| ≤ 2 * |activeEdges G|`. -/
theorem length_activeVerts_le_two_mul (G : Cslib.Complexity.Graph) :
    (activeVerts G).length ≤ 2 * (activeEdges G).length := by
  classical
  set vs := activeVerts G
  set es := activeEdges G
  let endpts : Finset ℕ := es.toFinset.image Prod.fst ∪ es.toFinset.image Prod.snd
  have hsub : Finset.range vs.length ⊆ endpts := by
    intro i hi
    have hil : i < vs.length := Finset.mem_range.mp hi
    have hmem : vs[i] ∈ activeVerts G := List.getElem_mem hil
    obtain ⟨_, w, hwV, hadj⟩ := (mem_activeVerts_iff G vs[i]).mp hmem
    have hw_act : w ∈ vs := (mem_activeVerts_iff G w).mpr ⟨hwV, vs[i],
      ((mem_activeVerts_iff G vs[i]).mp hmem).1, hadj.symm⟩
    obtain ⟨j, hjl, hgetj⟩ := List.getElem_of_mem hw_act
    have hij_ne : i ≠ j := by
      intro hEq; subst hEq; rw [hgetj] at hadj; exact hadj.ne rfl
    have hgi : vs.getD i 0 = vs[i] := List.getD_eq_getElem vs 0 hil
    have hgj : vs.getD j 0 = w := by rw [List.getD_eq_getElem vs 0 hjl, hgetj]
    rcases Nat.lt_or_gt_of_ne hij_ne with hlt | hlt
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩)
      rw [List.mem_toFinset, mem_activeEdges_iff]
      exact ⟨hlt, hjl, by rw [hgi, hgj]; exact hadj⟩
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, i), ?_, rfl⟩)
      rw [List.mem_toFinset, mem_activeEdges_iff]
      exact ⟨hlt, hil, by rw [hgj, hgi]; exact hadj.symm⟩
  calc vs.length = (Finset.range vs.length).card := (Finset.card_range _).symm
    _ ≤ endpts.card := Finset.card_le_card hsub
    _ ≤ (es.toFinset.image Prod.fst).card + (es.toFinset.image Prod.snd).card :=
        Finset.card_union_le _ _
    _ ≤ es.toFinset.card + es.toFinset.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ es.length + es.length :=
        Nat.add_le_add (List.toFinset_card_le es) (List.toFinset_card_le es)
    _ = 2 * es.length := by ring

/-- `numEdges inst` equals the cardinality of `inst.graph.induced.edgeFinset`. -/
theorem numEdges_eq_card_edgeFinset (inst : BRACInstance) :
    numEdges inst = inst.graph.induced.edgeFinset.card := by
  set G := inst.graph
  set vs := activeVerts G
  set es := activeEdges G
  have hnodup := nodup_activeEdges G
  have hcard_es : es.length = es.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
  rw [show numEdges inst = es.length from rfl, hcard_es]
  refine Finset.card_bij
    (fun p (hp : p ∈ es.toFinset) =>
      let hp' := (mem_activeEdges_iff G p.1 p.2).mp (List.mem_toFinset.mp hp)
      let hu : vs.getD p.1 0 ∈ G.vertices := by
        rw [List.getD_eq_getElem vs 0 (lt_trans hp'.1 hp'.2.1)]
        exact ((mem_activeVerts_iff G _).mp (List.getElem_mem _)).1
      let hv : vs.getD p.2 0 ∈ G.vertices := by
        rw [List.getD_eq_getElem vs 0 hp'.2.1]
        exact ((mem_activeVerts_iff G _).mp (List.getElem_mem _)).1
      s((⟨vs.getD p.1 0, hu⟩ : {w // w ∈ G.vertices}), ⟨vs.getD p.2 0, hv⟩))
    (fun p hp => by
      have hp' := (mem_activeEdges_iff G p.1 p.2).mp (List.mem_toFinset.mp hp)
      exact SimpleGraph.mem_edgeFinset.mpr hp'.2.2)
    (fun p1 hp1 p2 hp2 heq => by
      have h1 := (mem_activeEdges_iff G p1.1 p1.2).mp (List.mem_toFinset.mp hp1)
      have h2 := (mem_activeEdges_iff G p2.1 p2.2).mp (List.mem_toFinset.mp hp2)
      have hinj : ∀ {a b : ℕ}, a < vs.length → b < vs.length →
          vs.getD a 0 = vs.getD b 0 → a = b := fun ha hb h => by
        rw [List.getD_eq_getElem vs 0 ha, List.getD_eq_getElem vs 0 hb] at h
        exact (List.Nodup.getElem_inj_iff (nodup_activeVerts G)).mp h
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hfst := hinj (lt_trans h1.1 h1.2.1) (lt_trans h2.1 h2.2.1) (congrArg Subtype.val ha)
        have hsnd := hinj h1.2.1 h2.2.1 (congrArg Subtype.val hb)
        exact Prod.ext hfst hsnd
      · have hfst := hinj (lt_trans h1.1 h1.2.1) h2.2.1 (congrArg Subtype.val ha)
        have hsnd := hinj h1.2.1 (lt_trans h2.1 h2.2.1) (congrArg Subtype.val hb)
        omega)
    (fun e he => by
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.toSimpleGraph.Adj u.1 v.1 := SimpleGraph.mem_edgeFinset.mp he
        have hu_act : u.1 ∈ vs := (mem_activeVerts_iff G u.1).mpr ⟨u.2, v.1, v.2, hadj⟩
        have hv_act : v.1 ∈ vs := (mem_activeVerts_iff G v.1).mpr ⟨v.2, u.1, u.2, hadj.symm⟩
        obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hu_act
        obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hv_act
        have hdi : vs.getD i 0 = u.1 := by rw [List.getD_eq_getElem vs 0 hi, hgi]
        have hdj : vs.getD j 0 = v.1 := by rw [List.getD_eq_getElem vs 0 hj, hgj]
        have hij : i ≠ j := by
          intro hEq; subst hEq; rw [hgi] at hgj; exact hadj.ne hgj
        rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
        · refine ⟨(i, j), List.mem_toFinset.mpr ((mem_activeEdges_iff G i j).mpr
            ⟨hlt, hj, by rw [hdi, hdj]; exact hadj⟩), ?_⟩
          apply Sym2.eq_iff.mpr; left
          exact ⟨Subtype.ext hdi, Subtype.ext hdj⟩
        · refine ⟨(j, i), List.mem_toFinset.mpr ((mem_activeEdges_iff G j i).mpr
            ⟨hlt, hi, by rw [hdj, hdi]; exact hadj.symm⟩), ?_⟩
          apply Sym2.eq_iff.mpr; right
          exact ⟨Subtype.ext hdj, Subtype.ext hdi⟩)

/-- `numEdges inst ≤ inst.graph.edges.length` (hence `≤ (encBRAC inst).length`). -/
theorem numEdges_le_graph_edges (inst : BRACInstance) :
    numEdges inst ≤ inst.graph.edges.length := by
  classical
  set G := inst.graph
  set vs := activeVerts G
  set es := activeEdges G
  have hnodup := nodup_activeEdges G
  change es.length ≤ G.edges.length
  rw [← List.toFinset_card_of_nodup hnodup]
  let toUndir : ℕ × ℕ → Sym2 ℕ := fun p => s(p.1, p.2)
  have hsub : es.toFinset.image (fun p => s(vs.getD p.1 0, vs.getD p.2 0)) ⊆
      G.edges.toFinset.image toUndir := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hp' := (mem_activeEdges_iff G p.1 p.2).mp (List.mem_toFinset.mp hp)
    rcases (Graph.toSimpleGraph_adj.mp hp'.2.2).2 with h | h
    · exact Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr h, rfl⟩
    · exact Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr h, Sym2.eq_swap⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => s(vs.getD p.1 0, vs.getD p.2 0))
      (es.toFinset : Set (ℕ × ℕ)) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := (mem_activeEdges_iff G p1.1 p1.2).mp (List.mem_toFinset.mp hp1)
    have h2 := (mem_activeEdges_iff G p2.1 p2.2).mp (List.mem_toFinset.mp hp2)
    have hv_inj : ∀ {a b : ℕ}, a < vs.length → b < vs.length →
        vs.getD a 0 = vs.getD b 0 → a = b := fun ha hb h => by
      rw [List.getD_eq_getElem vs 0 ha, List.getD_eq_getElem vs 0 hb] at h
      exact (List.Nodup.getElem_inj_iff (nodup_activeVerts G)).mp h
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (hv_inj (lt_trans h1.1 h1.2.1) (lt_trans h2.1 h2.2.1) ha)
        (hv_inj h1.2.1 h2.2.1 hb)
    · have hfst := hv_inj (lt_trans h1.1 h1.2.1) h2.2.1 ha
      have hsnd := hv_inj h1.2.1 (lt_trans h2.1 h2.2.1) hb
      omega
  calc es.toFinset.card
      = (es.toFinset.image fun p => s(vs.getD p.1 0, vs.getD p.2 0)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (G.edges.toFinset.image toUndir).card := Finset.card_le_card hsub
    _ ≤ G.edges.toFinset.card := Finset.card_image_le
    _ ≤ G.edges.length := List.toFinset_card_le G.edges

/-- Adding isolated vertices outside a vertex subset `S` containing all non-isolated vertices
preserves `HasBRACDrawing`. -/
theorem hasBRACDrawing_of_induce_nonIsolated {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : ∀ u v : V, G.Adj u v → u ∈ S) {b : ℕ} {β : Sym2 V → Fin 4}
    (hD : HasBRACDrawing (G.induce S) b (fun e => β (Sym2.map Subtype.val e))) :
    HasBRACDrawing G b β := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite S
  obtain ⟨D, hBRAC⟩ := (hasBRACDrawing_iff _ _ _).mp hD
  let eFin : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let R : ℝ :=
    1 + (∑ u : S, ‖D.vertex u‖) +
      ∑ p : S × S,
        if h : (G.induce S).Adj p.1 p.2 then
          ∑ k : Fin ((D.route h).bends + 2), ‖(D.route h).point k‖
        else 0
  have hR_pos : 0 < R := by
    have h1 : 0 ≤ ∑ u : S, ‖D.vertex u‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h2 : 0 ≤ ∑ p : S × S,
        if h : (G.induce S).Adj p.1 p.2 then
          ∑ k : Fin ((D.route h).bends + 2), ‖(D.route h).point k‖
        else 0 := Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
      · exact le_rfl
    dsimp only [R]; linarith
  have hv_lt_R : ∀ u : S, ‖D.vertex u‖ < R := by
    intro u
    have h1 : ‖D.vertex u‖ ≤ ∑ x : S, ‖D.vertex x‖ :=
      Finset.single_le_sum (fun x _ => norm_nonneg (D.vertex x)) (Finset.mem_univ u)
    have h2 : 0 ≤ ∑ p : S × S,
        if h : (G.induce S).Adj p.1 p.2 then
          ∑ k : Fin ((D.route h).bends + 2), ‖(D.route h).point k‖
        else 0 := Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
      · exact le_rfl
    dsimp only [R]; linarith
  have hpt_lt_R : ∀ {u v : S} (h : (G.induce S).Adj u v) (k : Fin ((D.route h).bends + 2)),
      ‖(D.route h).point k‖ < R := by
    intro u v h k
    have h1 : 0 ≤ ∑ x : S, ‖D.vertex x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hinner : ‖(D.route h).point k‖ ≤
        ∑ j : Fin ((D.route h).bends + 2), ‖(D.route h).point j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ k)
    have houter : (if h' : (G.induce S).Adj u v then
          ∑ j : Fin ((D.route h').bends + 2), ‖(D.route h').point j‖
        else 0) ≤
        ∑ p : S × S, if h' : (G.induce S).Adj p.1 p.2 then
          ∑ j : Fin ((D.route h').bends + 2), ‖(D.route h').point j‖
        else 0 :=
      Finset.single_le_sum
        (f := fun p : S × S => if h' : (G.induce S).Adj p.1 p.2 then
          ∑ j : Fin ((D.route h').bends + 2), ‖(D.route h').point j‖ else 0)
        (fun p _ => by
          split_ifs
          · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
          · exact le_rfl) (Finset.mem_univ (u, v))
    simp only [h, ↓reduceDIte] at houter
    dsimp only [R]; linarith
  have heval_lt_R : ∀ {u v : S} (h : (G.induce S).Adj u v)
      (i : Fin (D.route h).segments) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ‖(D.route h).eval i t‖ < R := by
    intro u v h i t ht
    rw [Route.eval, AffineMap.lineMap_apply_module]
    have htri := norm_add_le ((1 - t) • (D.route h).point i.castSucc)
      (t • (D.route h).point i.succ)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      Real.norm_of_nonneg ht.1] at htri
    have h1 := hpt_lt_R h i.castSucc
    have h2 := hpt_lt_R h i.succ
    have hcomb : (1 - t) * ‖(D.route h).point i.castSucc‖ +
        t * ‖(D.route h).point i.succ‖ < (1 - t) * R + t * R := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [h1]
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · simp [h2]
        · exact add_lt_add (mul_lt_mul_of_pos_left h1 (sub_pos.mpr ht1))
            (mul_lt_mul_of_pos_left h2 ht0)
    linarith
  let vtx : V → ℂ := fun v =>
    if hv : v ∈ S then D.vertex ⟨v, hv⟩ else ((R + (eFin v).val + 1 : ℝ) : ℂ)
  have hiso_norm : ∀ {v : V} (hv : v ∉ S), R < ‖vtx v‖ := by
    intro v hv
    dsimp only [vtx]
    have hnn : 0 ≤ R + (eFin v).val + 1 := by positivity
    simp only [hv, ↓reduceDIte, Complex.norm_real, Real.norm_of_nonneg hnn]
    have : (0 : ℝ) ≤ (eFin v).val := Nat.cast_nonneg _
    linarith
  let D' : PolylineDrawing G :=
    { vertex := vtx
      route := fun u v h => D.route (show (G.induce S).Adj ⟨u, hS u v h⟩ ⟨v, hS v u h.symm⟩ from h)
      vertex_injective := by
        intro u v huv
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · dsimp only [vtx] at huv
          simp only [hu, hv, ↓reduceDIte] at huv
          exact congrArg Subtype.val (D.vertex_injective huv)
        · exfalso
          have h1 : ‖vtx u‖ < R := by
            dsimp only [vtx]; simp only [hu, ↓reduceDIte]; exact hv_lt_R ⟨u, hu⟩
          have h2 : R < ‖vtx v‖ := hiso_norm hv
          rw [huv] at h1; linarith
        · exfalso
          have h1 : R < ‖vtx u‖ := hiso_norm hu
          have h2 : ‖vtx v‖ < R := by
            dsimp only [vtx]; simp only [hv, ↓reduceDIte]; exact hv_lt_R ⟨v, hv⟩
          rw [huv] at h1; linarith
        · dsimp only [vtx] at huv
          simp only [hu, hv, ↓reduceDIte] at huv
          have hr := Complex.ofReal_injective huv
          have hnat : (eFin u).val = (eFin v).val := by
            exact_mod_cast (by linarith : ((eFin u).val : ℝ) = (eFin v).val)
          exact eFin.injective (Fin.ext hnat)
      route_start := fun u v h => by
        dsimp only [vtx]; simp only [hS u v h, ↓reduceDIte]
        exact D.route_start (show (G.induce S).Adj ⟨u, hS u v h⟩ ⟨v, hS v u h.symm⟩ from h)
      route_finish := fun u v h => by
        dsimp only [vtx]; simp only [hS v u h.symm, ↓reduceDIte]
        exact D.route_finish (show (G.induce S).Adj ⟨u, hS u v h⟩ ⟨v, hS v u h.symm⟩ from h)
      route_symm := fun u v h =>
        D.route_symm (show (G.induce S).Adj ⟨u, hS u v h⟩ ⟨v, hS v u h.symm⟩ from h)
      route_simple := fun u v h =>
        D.route_simple (show (G.induce S).Adj ⟨u, hS u v h⟩ ⟨v, hS v u h.symm⟩ from h)
      route_noCollinear := fun u v h =>
        D.route_noCollinear (show (G.induce S).Adj ⟨u, hS u v h⟩ ⟨v, hS v u h.symm⟩ from h)
      vertex_notMem_interior := fun u v h w hw => by
        by_cases hws : w ∈ S
        · dsimp only [vtx] at hw; simp only [hws, ↓reduceDIte] at hw
          exact D.vertex_notMem_interior
            (show (G.induce S).Adj ⟨u, hS u v h⟩ ⟨v, hS v u h.symm⟩ from h) ⟨w, hws⟩ hw
        · obtain ⟨i, t, ht, _, _, heq⟩ := (mem_routeInterior_iff _ _).mp hw
          have hlt := heval_lt_R (show (G.induce S).Adj ⟨u, hS u v h⟩ ⟨v, hS v u h.symm⟩ from h)
            i t ht
          have hgt := hiso_norm hws
          rw [heq] at hlt
          linarith }
  refine (hasBRACDrawing_iff G b β).mpr ⟨D', ?_, ?_, ?_⟩
  · refine (D'.isRAC_iff).mpr fun u v u' v' h h' hne i j s t hs ht heq hi hj => ?_
    have hneS : s((⟨u, hS u v h⟩ : S), ⟨v, hS v u h.symm⟩) ≠
        s(⟨u', hS u' v' h'⟩, ⟨v', hS v' u' h'.symm⟩) := fun he =>
      hne (by simpa using congrArg (Sym2.map Subtype.val) he)
    exact (D.isRAC_iff).mp hBRAC.rac
      (show (G.induce S).Adj ⟨u, hS u v h⟩ ⟨v, hS v u h.symm⟩ from h)
      (show (G.induce S).Adj ⟨u', hS u' v' h'⟩ ⟨v', hS v' u' h'.symm⟩ from h')
      hneS i j s t hs ht heq hi hj
  · intro u v h
    exact hBRAC.edge_le (show (G.induce S).Adj ⟨u, hS u v h⟩ ⟨v, hS v u h.symm⟩ from h)
  · rw [D'.totalBends_eq_sum]
    have hsum_eq : ∑ e : G.edgeSet, D'.edgeBends e = ∑ e : (G.induce S).edgeSet, D.edgeBends e := by
      refine Finset.sum_bij
        (fun e _ =>
          ⟨e.1.pmap (fun v hv => ⟨v, hv⟩) (by
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with
            | _ u v =>
              intro x hx
              rcases Sym2.mem_iff.mp hx with hxu | hxv
              · rw [hxu]; exact hS u v he
              · rw [hxv]; exact hS v u he.symm), by
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with | _ u v => exact he⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun e1 _ e2 _ he => by
          apply Subtype.ext
          have h1 := congrArg (fun x : (G.induce S).edgeSet => Sym2.map Subtype.val x.1) he
          rcases e1 with ⟨e1, he1⟩; rcases e2 with ⟨e2, he2⟩
          induction e1 using Sym2.ind with | _ u1 v1 =>
          induction e2 using Sym2.ind with | _ u2 v2 =>
          simpa using h1)
        (fun e _ => by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with | _ u v =>
          refine ⟨⟨s(u.1, v.1), he⟩, Finset.mem_univ _, ?_⟩
          apply Subtype.ext; rfl)
        (fun e _ => by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with | _ u v =>
          have he' : G.Adj u v := he
          have heS : (G.induce S).Adj ⟨u, hS u v he'⟩ ⟨v, hS v u he'.symm⟩ := he'
          change D'.edgeBends ⟨s(u, v), he'⟩ =
            D.edgeBends ⟨s(⟨u, hS u v he'⟩, ⟨v, hS v u he'.symm⟩), heS⟩
          rw [D'.edgeBends_mk he', D.edgeBends_mk heS])
    rw [hsum_eq, ← D.totalBends_eq_sum]
    exact hBRAC.total_le

/-- Bend capacity function pulled back to `Fin (activeVerts inst.graph).length`. -/
def activeBetaFn (inst : BRACInstance) :
    Sym2 (Fin (activeVerts inst.graph).length) → Fin 4 :=
  Sym2.lift
    ⟨fun i j =>
      ⟨edgeCapLookup inst.edgeCaps ((activeVerts inst.graph).getD i.val 0)
        ((activeVerts inst.graph).getD j.val 0), Nat.lt_succ_of_le (edgeCapLookup_le _ _ _)⟩,
     fun _ _ => Fin.ext (edgeCapLookup_symm _ _ _)⟩

/-- Evaluation of `activeBetaFn` on a canonical edge pair. -/
theorem activeBetaFn_mk (inst : BRACInstance)
    (i j : Fin (activeVerts inst.graph).length) :
    (activeBetaFn inst s(i, j) : ℕ) =
      edgeCapLookup inst.edgeCaps ((activeVerts inst.graph).getD i.val 0)
        ((activeVerts inst.graph).getD j.val 0) := by rfl

/-- `inst ∈ BRAC` iff the canonical active graph admits a `b`-bend `activeBetaFn`-restricted
RAC drawing. -/
theorem mem_BRAC_iff_active (inst : BRACInstance) :
    inst ∈ BRAC ↔
      HasBRACDrawing (canonGraph (activeVerts inst.graph).length (activeEdges inst.graph))
        inst.b (activeBetaFn inst) := by
  set G := inst.graph
  set vs := activeVerts G
  let S : Set {v // v ∈ G.vertices} := {v | v.1 ∈ vs}
  have hS : ∀ u v : {w // w ∈ G.vertices}, G.induced.Adj u v → u ∈ S := fun u v huv =>
    (mem_activeVerts_iff G u.1).mpr ⟨u.2, v.1, v.2, huv⟩
  have hmem_v : ∀ i : Fin vs.length, vs.getD i.val 0 ∈ G.vertices := fun i => by
    rw [List.getD_eq_getElem vs 0 i.isLt]
    exact ((mem_activeVerts_iff G _).mp (List.getElem_mem i.isLt)).1
  have hmem_s : ∀ i : Fin vs.length, (⟨vs.getD i.val 0, hmem_v i⟩ : {v // v ∈ G.vertices}) ∈ S :=
    fun i => by
      change vs.getD i.val 0 ∈ vs
      rw [List.getD_eq_getElem vs 0 i.isLt]
      exact List.getElem_mem i.isLt
  let toS : Fin vs.length → S := fun i => ⟨⟨vs.getD i.val 0, hmem_v i⟩, hmem_s i⟩
  have hbij : Function.Bijective toS := by
    constructor
    · intro i j h
      have hv : vs[i.val] = vs[j.val] := by
        have h0 := congrArg (fun x : S => x.1.1) h
        simpa [toS, List.getD_eq_getElem vs 0 i.isLt, List.getD_eq_getElem vs 0 j.isLt] using h0
      exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_activeVerts G)).mp hv)
    · intro x
      obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem x.2
      refine ⟨⟨i, hi⟩, Subtype.ext (Subtype.ext ?_)⟩
      change vs.getD i 0 = x.1.1
      rw [List.getD_eq_getElem vs 0 hi, hgi]
  let eIso : canonGraph vs.length (activeEdges G) ≃g G.induced.induce S :=
    { toEquiv := Equiv.ofBijective toS hbij
      map_rel_iff' := by
        intro i j
        rw [canonGraph_adj_iff]
        change G.toSimpleGraph.Adj (vs.getD i.val 0) (vs.getD j.val 0) ↔ _
        constructor
        · intro hadj
          have hne : i ≠ j := fun h => by subst h; exact hadj.ne rfl
          refine ⟨hne, ?_⟩
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · exact Or.inl ((mem_activeEdges_iff G i.val j.val).mpr ⟨hlt, j.isLt, hadj⟩)
          · exact Or.inr ((mem_activeEdges_iff G j.val i.val).mpr ⟨hlt, i.isLt, hadj.symm⟩)
        · rintro ⟨_, h | h⟩
          · exact ((mem_activeEdges_iff G i.val j.val).mp h).2.2
          · exact ((mem_activeEdges_iff G j.val i.val).mp h).2.2.symm }
  have hβ_eq : activeBetaFn inst =
      fun e => inst.betaFn (Sym2.map Subtype.val (Sym2.map eIso e)) := by
    funext e
    induction e using Sym2.ind with
    | _ i j =>
      apply Fin.ext
      change edgeCapLookup inst.edgeCaps (vs.getD i.val 0) (vs.getD j.val 0) =
        edgeCapLookup inst.edgeCaps _ _
      rfl
  constructor
  · intro h
    have hSdraw : HasBRACDrawing (G.induced.induce S) inst.b
        (fun e => inst.betaFn (Sym2.map Subtype.val e)) := h.induce S
    rw [hβ_eq]
    exact (Iso.hasBRACDrawing_iff eIso inst.b _).mpr hSdraw
  · intro h
    rw [hβ_eq] at h
    have hSdraw := (Iso.hasBRACDrawing_iff eIso inst.b
      (fun e => inst.betaFn (Sym2.map Subtype.val e))).mp h
    exact hasBRACDrawing_of_induce_nonIsolated hS hSdraw

/-! ### 3. Base-4 Bend-Allocation Decoder and Canonical Subdivided Graph Builder -/

/-- `i`-th base-4 digit `(r / 4 ^ i) % 4 ∈ {0, 1, 2, 3}` of bend-allocation code `r`. -/
@[expose] def bendDigit (r i : ℕ) : ℕ :=
  (r / 4 ^ i) % 4

/-- Prefix sum of base-4 bend counts for the first `i` edges. -/
@[expose] def subdivOffset (r i : ℕ) : ℕ :=
  ((List.range i).map fun j => bendDigit r j).sum

/-- Total number of vertices in the subdivided canonical graph for bend code `r`. -/
@[expose] def subdivNumVerts (n₀ m r : ℕ) : ℕ :=
  n₀ + subdivOffset r m

/-- Canonical subdivided edge segments for the `i`-th edge `e = (u, v)` under bend code `r`. -/
@[expose] def subdivEdgeSegs (n₀ r i : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  let k := bendDigit r i
  let base := n₀ + subdivOffset r i
  if decide (k = 0) then [e]
  else
    [(e.1, base)] ++
    ((List.range (k - 1)).map fun t => (base + t, base + t + 1)) ++
    [(e.2, base + (k - 1))]

/-- Full canonical edge list of the subdivided graph for bend code `r`. -/
@[expose] def subdivEdges (n₀ : ℕ) (E₀ : List (ℕ × ℕ)) (r : ℕ) : List (ℕ × ℕ) :=
  (List.range E₀.length).flatMap fun i => subdivEdgeSegs n₀ r i (E₀.getD i (0, 0))

/-- Arithmetic formula for `bendDigit`. -/
theorem bendDigit_eq (r i : ℕ) : bendDigit r i = (r / 4 ^ i) % 4 := by rfl

/-- Sum formula for `subdivOffset`. -/
theorem subdivOffset_eq (r i : ℕ) :
    subdivOffset r i = ((List.range i).map fun j => bendDigit r j).sum := by rfl

/-- Sum formula for `subdivNumVerts`. -/
theorem subdivNumVerts_eq (n₀ m r : ℕ) : subdivNumVerts n₀ m r = n₀ + subdivOffset r m := by rfl

/-- Explicit segment list formula for `subdivEdgeSegs`. -/
theorem subdivEdgeSegs_eq (n₀ r i : ℕ) (e : ℕ × ℕ) :
    subdivEdgeSegs n₀ r i e =
      if decide (bendDigit r i = 0) then [e]
      else
        [(e.1, n₀ + subdivOffset r i)] ++
        ((List.range (bendDigit r i - 1)).map fun t =>
          (n₀ + subdivOffset r i + t, n₀ + subdivOffset r i + t + 1)) ++
        [(e.2, n₀ + subdivOffset r i + (bendDigit r i - 1))] := by rfl

/-- Explicit `flatMap` formula for `subdivEdges`. -/
theorem subdivEdges_eq (n₀ : ℕ) (E₀ : List (ℕ × ℕ)) (r : ℕ) :
    subdivEdges n₀ E₀ r =
      (List.range E₀.length).flatMap fun i => subdivEdgeSegs n₀ r i (E₀.getD i (0, 0)) := by rfl

/-- Auxiliary lemma `bendDigit_lt` for bend-allocation subdivisions. -/
theorem bendDigit_lt (r i : ℕ) : bendDigit r i < 4 :=
  Nat.mod_lt _ (by decide)

/-- Auxiliary lemma `subdivOffset_succ` for bend-allocation subdivisions. -/
theorem subdivOffset_succ (r i : ℕ) :
    subdivOffset r (i + 1) = subdivOffset r i + bendDigit r i := by
  simp [subdivOffset, List.range_succ]

/-- Auxiliary lemma `subdivOffset_mono` for bend-allocation subdivisions. -/
theorem subdivOffset_mono (r : ℕ) {i j : ℕ} (h : i ≤ j) :
    subdivOffset r i ≤ subdivOffset r j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [subdivOffset_succ]; omega

/-- Auxiliary lemma `subdivOffset_le_three_mul` for bend-allocation subdivisions. -/
theorem subdivOffset_le_three_mul (r i : ℕ) : subdivOffset r i ≤ 3 * i := by
  induction i with
  | zero => simp [subdivOffset]
  | succ i ih =>
    rw [subdivOffset_succ]
    have := bendDigit_lt r i
    omega

/-- Auxiliary lemma `validCanonEdges_subdivEdges` for bend-allocation subdivisions. -/
theorem validCanonEdges_subdivEdges {n₀ : ℕ} {E₀ : List (ℕ × ℕ)}
    (hvalid : ValidCanonEdges n₀ E₀) (r : ℕ) :
    ValidCanonEdges (subdivNumVerts n₀ E₀.length r) (subdivEdges n₀ E₀ r) := by
  rw [validCanonEdges_iff]
  have hvalid' := (validCanonEdges_iff n₀ E₀).mp hvalid
  intro seg hseg
  simp only [subdivEdges, List.mem_flatMap, List.mem_range] at hseg
  obtain ⟨i, hi, hseg⟩ := hseg
  set e := E₀.getD i (0, 0)
  have hev : e.1 < e.2 ∧ e.2 < n₀ := hvalid' e (by
    dsimp only [e]; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  have hoff_step : subdivOffset r i + bendDigit r i ≤ subdivOffset r E₀.length := by
    rw [← subdivOffset_succ]
    exact subdivOffset_mono r hi
  unfold subdivEdgeSegs at hseg
  dsimp only at hseg
  split_ifs at hseg with hk0
  · simp only [List.mem_singleton] at hseg; subst hseg
    unfold subdivNumVerts; omega
  · simp only [decide_eq_true_eq] at hk0
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hseg
    unfold subdivNumVerts
    rcases hseg with (rfl | ⟨t, ht, rfl⟩) | rfl <;> omega

/-- Auxiliary lemma `length_subdivEdges_le` for bend-allocation subdivisions. -/
theorem length_subdivEdges_le (n₀ : ℕ) (E₀ : List (ℕ × ℕ)) (r : ℕ) :
    (subdivEdges n₀ E₀ r).length ≤ 4 * E₀.length := by
  have h1 : ∀ i ∈ List.range E₀.length, (subdivEdgeSegs n₀ r i (E₀.getD i (0, 0))).length ≤ 4 := by
    intro i _
    unfold subdivEdgeSegs
    dsimp only
    split_ifs with hk0
    · simp
    · simp only [List.length_append, List.length_singleton, List.length_map, List.length_range]
      have := bendDigit_lt r i
      omega
  have hflat : ∀ (L : List ℕ) (f : ℕ → List (ℕ × ℕ)),
      (∀ i ∈ L, (f i).length ≤ 4) → (L.flatMap f).length ≤ 4 * L.length := by
    intro L f hf
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha := hf a List.mem_cons_self
      have ht := ih fun x hx => hf x (List.mem_cons_of_mem a hx)
      omega
  exact (hflat _ _ h1).trans (by simp)

/-- Bend allocation function on `Sym2 (Fin n₀)` extracted from code `r` and `E₀`. -/
def bendAllocFn (n₀ : ℕ) (E₀ : List (ℕ × ℕ)) (r : ℕ) : Sym2 (Fin n₀) → Fin 4 :=
  Sym2.lift
    ⟨fun u v =>
      match E₀.findIdx? fun e =>
          (decide (e.1 = u.val) && decide (e.2 = v.val)) ||
          (decide (e.1 = v.val) && decide (e.2 = u.val)) with
      | some i => ⟨bendDigit r i, bendDigit_lt r i⟩
      | none => 0,
     fun u v => by
       dsimp only
       have hfn : (fun e : ℕ × ℕ =>
           (decide (e.1 = u.val) && decide (e.2 = v.val)) ||
           (decide (e.1 = v.val) && decide (e.2 = u.val))) =
         (fun e : ℕ × ℕ =>
           (decide (e.1 = v.val) && decide (e.2 = u.val)) ||
           (decide (e.1 = u.val) && decide (e.2 = v.val))) := by
         funext e; exact Bool.or_comm _ _
       rw [hfn]⟩

/-- Auxiliary lemma `bendAllocFn_getD` for bend-allocation subdivisions. -/
theorem bendAllocFn_getD {n₀ : ℕ} {E₀ : List (ℕ × ℕ)} (hvalid : ValidCanonEdges n₀ E₀)
    (hnodup : E₀.Nodup) (r : ℕ) {i : ℕ} (hi : i < E₀.length)
    (ha : (E₀.getD i (0, 0)).1 < n₀) (hb : (E₀.getD i (0, 0)).2 < n₀) :
    (bendAllocFn n₀ E₀ r s(⟨(E₀.getD i (0, 0)).1, ha⟩, ⟨(E₀.getD i (0, 0)).2, hb⟩) : ℕ) =
      bendDigit r i := by
  have hvalid' := (validCanonEdges_iff n₀ E₀).mp hvalid
  set p : ℕ × ℕ → Bool := fun e =>
    (decide (e.1 = (E₀.getD i (0, 0)).1) && decide (e.2 = (E₀.getD i (0, 0)).2)) ||
    (decide (e.1 = (E₀.getD i (0, 0)).2) && decide (e.2 = (E₀.getD i (0, 0)).1))
  have hpi : p E₀[i] = true := by
    dsimp only [p]; rw [List.getD_eq_getElem E₀ (0, 0) hi]; simp
  have huniq : ∀ j (hj : j < E₀.length), p E₀[j] = true → j = i := by
    intro j hj hpj
    have hvi := hvalid' E₀[i] (List.getElem_mem hi)
    have hvj := hvalid' E₀[j] (List.getElem_mem hj)
    simp only [p, List.getD_eq_getElem E₀ (0, 0) hi, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hpj
    rcases hpj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq : E₀[j] = E₀[i] := Prod.ext h1 h2
      exact (List.Nodup.getElem_inj_iff hnodup).mp heq
    · omega
  have hfind : E₀.findIdx? p = some i := by
    have hlt : E₀.findIdx p < E₀.length :=
      List.findIdx_lt_length.mpr ⟨E₀[i], List.getElem_mem hi, hpi⟩
    have hpred := List.findIdx_getElem (w := hlt)
    have heq : E₀.findIdx p = i := huniq (E₀.findIdx p) hlt hpred
    rw [List.findIdx?_eq_some_iff_findIdx_eq]
    exact ⟨heq ▸ hlt, heq⟩
  unfold bendAllocFn
  dsimp only [Sym2.lift_mk]
  rw [hfind]

/-- Every edge-subdivision graph `subdivideGraph (canonGraph n₀ E₀) (bendAllocFn n₀ E₀ r)` is
isomorphic to `canonGraph (subdivNumVerts n₀ E₀.length r) (subdivEdges n₀ E₀ r)`. -/
theorem subdivGraph_iso_canonGraph {n₀ : ℕ} {E₀ : List (ℕ × ℕ)} (hvalid : ValidCanonEdges n₀ E₀)
    (hnodup : E₀.Nodup) (r : ℕ) :
    Nonempty
      (subdivideGraph (canonGraph n₀ E₀) (bendAllocFn n₀ E₀ r) ≃g
        canonGraph (subdivNumVerts n₀ E₀.length r) (subdivEdges n₀ E₀ r)) := by
  classical
  have hvalid' := (validCanonEdges_iff n₀ E₀).mp hvalid
  set G := canonGraph n₀ E₀
  set kFn := bendAllocFn n₀ E₀ r
  set n' := subdivNumVerts n₀ E₀.length r
  set E' := subdivEdges n₀ E₀ r
  -- Unique edge index in `E₀` for every `e : G.edgeSet`.
  have hedge_idx : ∀ e : G.edgeSet, ∃! i : ℕ, ∃ hi : i < E₀.length,
      s(⟨(E₀.getD i (0, 0)).1, by
          have := hvalid' (E₀.getD i (0, 0))
            (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi); omega⟩,
        ⟨(E₀.getD i (0, 0)).2,
          (hvalid' (E₀.getD i (0, 0))
            (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)).2⟩) = e.1 := by
    intro e
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj := (canonGraph_adj_iff n₀ E₀ u v).mp he
      have hex : ∃ i, ∃ hi : i < E₀.length,
          E₀[i] = (u.val, v.val) ∨ E₀[i] = (v.val, u.val) := by
        rcases hadj.2 with h | h
        · obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem h; exact ⟨i, hi, Or.inl hgi⟩
        · obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem h; exact ⟨i, hi, Or.inr hgi⟩
      obtain ⟨i, hi, hgi⟩ := hex
      refine ⟨i, ⟨hi, ?_⟩, ?_⟩
      · rcases hgi with hgi | hgi
        · have hgd : E₀.getD i (0, 0) = (u.val, v.val) := by
            rw [List.getD_eq_getElem _ _ hi, hgi]
          apply Sym2.eq_iff.mpr; left
          exact ⟨Fin.ext (by change (E₀.getD i (0, 0)).1 = u.val; rw [hgd]),
            Fin.ext (by change (E₀.getD i (0, 0)).2 = v.val; rw [hgd])⟩
        · have hgd : E₀.getD i (0, 0) = (v.val, u.val) := by
            rw [List.getD_eq_getElem _ _ hi, hgi]
          apply Sym2.eq_iff.mpr; right
          exact ⟨Fin.ext (by change (E₀.getD i (0, 0)).1 = v.val; rw [hgd]),
            Fin.ext (by change (E₀.getD i (0, 0)).2 = u.val; rw [hgd])⟩
      · rintro j ⟨hj, heqj⟩
        have hvi := hvalid' E₀[i] (List.getElem_mem hi)
        have hvj := hvalid' E₀[j] (List.getElem_mem hj)
        have hsym : s(E₀[j].1, E₀[j].2) = s(E₀[i].1, E₀[i].2) := by
          have h1 : s(E₀[j].1, E₀[j].2) = s(u.val, v.val) := by
            have hval := congrArg (Sym2.map Fin.val) heqj
            change s((E₀.getD j (0, 0)).1, (E₀.getD j (0, 0)).2) = s(u.val, v.val) at hval
            rwa [List.getD_eq_getElem _ _ hj] at hval
          rcases hgi with hgi | hgi
          · rw [h1, hgi]
          · rw [h1, hgi, Sym2.eq_swap]
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (List.Nodup.getElem_inj_iff hnodup).mp (Prod.ext h1 h2)
        · omega
  let idxOf : G.edgeSet → ℕ := fun e => Classical.choose (hedge_idx e)
  have hidxOf_lt : ∀ e : G.edgeSet, idxOf e < E₀.length := fun e =>
    (Classical.choose_spec (hedge_idx e)).1.1
  have hidxOf_sym : ∀ e : G.edgeSet,
      s(⟨(E₀.getD (idxOf e) (0, 0)).1, by
          have := hvalid' (E₀.getD (idxOf e) (0, 0))
            (by rw [List.getD_eq_getElem _ _ (hidxOf_lt e)]; exact List.getElem_mem _); omega⟩,
        ⟨(E₀.getD (idxOf e) (0, 0)).2,
          (hvalid' (E₀.getD (idxOf e) (0, 0))
            (by rw [List.getD_eq_getElem _ _ (hidxOf_lt e)]; exact List.getElem_mem _)).2⟩) = e.1 :=
    fun e => (Classical.choose_spec (hedge_idx e)).1.2
  have hidxOf_inj : Function.Injective idxOf := by
    intro e1 e2 h
    apply Subtype.ext
    rw [← hidxOf_sym e1, ← hidxOf_sym e2]
    congr 1 <;> simp [h]
  have hk_eq : ∀ e : G.edgeSet, (kFn e.1 : ℕ) = bendDigit r (idxOf e) := by
    intro e
    rw [← hidxOf_sym e]
    exact bendAllocFn_getD hvalid hnodup r (hidxOf_lt e) _ _
  -- Forward map `SubdivideVert G kFn → Fin n'`, reversing internal order when needed.
  let mapVert : SubdivideVert G kFn → Fin n' := fun x =>
    match x with
    | Sum.inl u => ⟨u.val, by unfold n' subdivNumVerts; omega⟩
    | Sum.inr ⟨e, t⟩ =>
      let i := idxOf e
      let k := bendDigit r i
      let t' := if (edgeEndpoints e).1.val = (E₀.getD i (0, 0)).1 then t.val else k - 1 - t.val
      ⟨n₀ + subdivOffset r i + t', by
        have ht : t.val < k := by dsimp only [k, i]; rw [← hk_eq e]; exact t.isLt
        have ht' : t' < k := by dsimp only [t']; split_ifs <;> omega
        have hoff := subdivOffset_mono r (hidxOf_lt e)
        rw [subdivOffset_succ] at hoff
        dsimp only [n', subdivNumVerts, i, k, t'] at ht' ⊢
        omega⟩
  have hmap_inj : Function.Injective mapVert := by
    intro x y hxy
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        have hval : u.val = v.val := by
          have := congrArg Fin.val hxy
          dsimp only [mapVert] at this
          exact this
        exact congrArg Sum.inl (Fin.ext hval)
      | inr p =>
        exfalso
        have hval := congrArg Fin.val hxy
        dsimp only [mapVert] at hval
        omega
    | inr p =>
      cases y with
      | inl v =>
        exfalso
        have hval := congrArg Fin.val hxy
        dsimp only [mapVert] at hval
        omega
      | inr q =>
        rcases p with ⟨e1, t1⟩; rcases q with ⟨e2, t2⟩
        have hval := congrArg Fin.val hxy
        dsimp only [mapVert] at hval
        have ht1 : t1.val < bendDigit r (idxOf e1) := by rw [← hk_eq e1]; exact t1.isLt
        have ht2 : t2.val < bendDigit r (idxOf e2) := by rw [← hk_eq e2]; exact t2.isLt
        have heq_idx : idxOf e1 = idxOf e2 := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · have hm := subdivOffset_mono r hlt
            rw [subdivOffset_succ] at hm
            split_ifs at hval <;> omega
          · have hm := subdivOffset_mono r hlt
            rw [subdivOffset_succ] at hm
            split_ifs at hval <;> omega
        have heq_e : e1 = e2 := hidxOf_inj heq_idx
        subst heq_e
        have hteq : t1 = t2 := by
          apply Fin.ext
          split_ifs at hval <;> omega
        subst hteq; rfl
  have hmap_surj : Function.Surjective mapVert := by
    intro y
    by_cases hy : y.val < n₀
    · exact ⟨Sum.inl ⟨y.val, hy⟩, Fin.ext rfl⟩
    · -- Find the unique edge index `i < E₀.length` whose offset interval contains `y.val - n₀`.
      have hsub_lt : y.val - n₀ < subdivOffset r E₀.length := by
        have := y.isLt; unfold n' subdivNumVerts at this; omega
      have hex_i : ∀ m (hm : y.val - n₀ < subdivOffset r m),
          ∃ i < m, subdivOffset r i ≤ y.val - n₀ ∧
            y.val - n₀ < subdivOffset r i + bendDigit r i := by
        intro m
        induction m with
        | zero => simp [subdivOffset]
        | succ m ih =>
          intro hm
          rw [subdivOffset_succ] at hm
          by_cases hlt : y.val - n₀ < subdivOffset r m
          · obtain ⟨i, hi, h1, h2⟩ := ih hlt
            exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
          · exact ⟨m, Nat.lt_succ_self m, Nat.le_of_not_lt hlt, hm⟩
      obtain ⟨i, hi, hlo, hhi⟩ := hex_i E₀.length hsub_lt
      have hev := hvalid' (E₀.getD i (0, 0)) (by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      let e : G.edgeSet :=
        ⟨s(⟨(E₀.getD i (0, 0)).1, by omega⟩, ⟨(E₀.getD i (0, 0)).2, hev.2⟩),
          (canonGraph_adj_iff n₀ E₀ _ _).mpr ⟨fun h => Nat.ne_of_lt hev.1 (congrArg Fin.val h),
            Or.inl (by
              change (E₀.getD i (0, 0)) ∈ E₀
              rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)⟩⟩
      have hidx_e : idxOf e = i := by
        have huniq := (Classical.choose_spec (hedge_idx e)).2 i ⟨hi, rfl⟩
        exact huniq.symm
      set off := y.val - n₀ - subdivOffset r i
      have hoff_lt : off < bendDigit r (idxOf e) := by rw [hidx_e]; omega
      let tval : ℕ :=
        if (edgeEndpoints e).1.val = (E₀.getD (idxOf e) (0, 0)).1 then off
        else bendDigit r (idxOf e) - 1 - off
      have ht_lt : tval < (kFn e.1 : ℕ) := by
        rw [hk_eq e]; dsimp only [tval]; split_ifs <;> omega
      refine ⟨Sum.inr ⟨e, ⟨tval, ht_lt⟩⟩, Fin.ext ?_⟩
      dsimp only [mapVert, tval]
      rw [hidx_e]
      split_ifs <;> omega
  -- Helper: image of `subdividePathVertex kFn e j` under `mapVert`.
  have hpath_val : ∀ (e : G.edgeSet) (j : Fin ((kFn e.1 : ℕ) + 2)),
      (mapVert (subdividePathVertex kFn e j)).val =
        if (edgeEndpoints e).1.val = (E₀.getD (idxOf e) (0, 0)).1 then
          if j.val = 0 then (E₀.getD (idxOf e) (0, 0)).1
          else if j.val = bendDigit r (idxOf e) + 1 then (E₀.getD (idxOf e) (0, 0)).2
          else n₀ + subdivOffset r (idxOf e) + (j.val - 1)
        else
          if j.val = 0 then (E₀.getD (idxOf e) (0, 0)).2
          else if j.val = bendDigit r (idxOf e) + 1 then (E₀.getD (idxOf e) (0, 0)).1
          else n₀ + subdivOffset r (idxOf e) + (bendDigit r (idxOf e) - j.val) := by
    intro e j
    have hespec := (edgeEndpoints_spec e).1
    rw [← hidxOf_sym e] at hespec
    have hke : (kFn e.1 : ℕ) = bendDigit r (idxOf e) := hk_eq e
    have hev := hvalid' (E₀.getD (idxOf e) (0, 0))
      (by rw [List.getD_eq_getElem _ _ (hidxOf_lt e)]; exact List.getElem_mem _)
    have hpair_or :
        ((edgeEndpoints e).1.val = (E₀.getD (idxOf e) (0, 0)).1 ∧
          (edgeEndpoints e).2.val = (E₀.getD (idxOf e) (0, 0)).2) ∨
        ((edgeEndpoints e).1.val = (E₀.getD (idxOf e) (0, 0)).2 ∧
          (edgeEndpoints e).2.val = (E₀.getD (idxOf e) (0, 0)).1) := by
      rcases Sym2.eq_iff.mp hespec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
      · right; exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    rw [subdividePathVertex_eq]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte, ↓reduceIte, mapVert]
      rcases hpair_or with ⟨h1, _⟩ | ⟨h1, _⟩
      · simp only [h1, ↓reduceIte]
      · have hne : (edgeEndpoints e).1.val ≠ (E₀.getD (idxOf e) (0, 0)).1 := by omega
        simp only [hne, ↓reduceIte]; exact h1
    · by_cases hjl : j.val = (kFn e.1 : ℕ) + 1
      · simp only [hjl, Nat.succ_ne_zero, hke, ↓reduceDIte, ↓reduceIte, mapVert]
        rcases hpair_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, ↓reduceIte]; exact h2
        · have hne : (edgeEndpoints e).1.val ≠ (E₀.getD (idxOf e) (0, 0)).1 := by omega
          simp only [hne, ↓reduceIte]; exact h2
      · have hjl' : j.val ≠ bendDigit r (idxOf e) + 1 := by omega
        simp only [hj0, hjl, hjl', ↓reduceDIte, ↓reduceIte, mapVert]
        have hjlt := j.isLt
        split_ifs <;> omega
  -- Helper for the forward direction of adjacency along `mapVert`.
  have hdir : ∀ (a b : SubdivideVert G kFn),
      ((mapVert a).val, (mapVert b).val) ∈ E' → (subdivideGraph G kFn).Adj a b := by
    intro a b hab
    simp only [E', subdivEdges, List.mem_flatMap, List.mem_range] at hab
    obtain ⟨i, hi, hseg⟩ := hab
    have hev := hvalid' (E₀.getD i (0, 0)) (by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    let e : G.edgeSet :=
      ⟨s(⟨(E₀.getD i (0, 0)).1, by omega⟩, ⟨(E₀.getD i (0, 0)).2, hev.2⟩),
        (canonGraph_adj_iff n₀ E₀ _ _).mpr ⟨fun h => Nat.ne_of_lt hev.1 (congrArg Fin.val h),
          Or.inl (by
            change (E₀.getD i (0, 0)) ∈ E₀
            rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)⟩⟩
    have hidx_e : idxOf e = i := ((Classical.choose_spec (hedge_idx e)).2 i ⟨hi, rfl⟩).symm
    have hke : (kFn e.1 : ℕ) = bendDigit r i := by rw [hk_eq e, hidx_e]
    have hstep_match : ∀ (step : Fin ((kFn e.1 : ℕ) + 1)),
        ((mapVert (subdividePathVertex kFn e step.castSucc)).val = (mapVert a).val ∧
         (mapVert (subdividePathVertex kFn e step.succ)).val = (mapVert b).val) ∨
        ((mapVert (subdividePathVertex kFn e step.succ)).val = (mapVert a).val ∧
         (mapVert (subdividePathVertex kFn e step.castSucc)).val = (mapVert b).val) →
        (subdivideGraph G kFn).Adj a b := fun step h => by
      rw [subdivideGraph_adj_iff]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨e, step, Or.inl ⟨(hmap_inj (Fin.ext h1)).symm, (hmap_inj (Fin.ext h2)).symm⟩⟩
      · exact ⟨e, step, Or.inr ⟨(hmap_inj (Fin.ext h1)).symm, (hmap_inj (Fin.ext h2)).symm⟩⟩
    set k := bendDigit r i
    have hstep_val : ∀ (st : Fin ((kFn e.1 : ℕ) + 1)),
        (mapVert (subdividePathVertex kFn e st.castSucc)).val =
          (if (edgeEndpoints e).1.val = (E₀.getD i (0, 0)).1 then
            if st.val = 0 then (E₀.getD i (0, 0)).1
            else if st.val = k + 1 then (E₀.getD i (0, 0)).2
            else n₀ + subdivOffset r i + (st.val - 1)
          else
            if st.val = 0 then (E₀.getD i (0, 0)).2
            else if st.val = k + 1 then (E₀.getD i (0, 0)).1
            else n₀ + subdivOffset r i + (k - st.val)) ∧
        (mapVert (subdividePathVertex kFn e st.succ)).val =
          (if (edgeEndpoints e).1.val = (E₀.getD i (0, 0)).1 then
            if st.val + 1 = k + 1 then (E₀.getD i (0, 0)).2
            else n₀ + subdivOffset r i + st.val
          else
            if st.val + 1 = k + 1 then (E₀.getD i (0, 0)).1
            else n₀ + subdivOffset r i + (k - (st.val + 1))) := fun st =>
      ⟨by simpa [hidx_e, k] using hpath_val e st.castSucc,
       by simpa [hidx_e, k] using hpath_val e st.succ⟩
    unfold subdivEdgeSegs at hseg
    dsimp only at hseg
    split_ifs at hseg with hk0
    · simp only [decide_eq_true_eq] at hk0
      simp only [List.mem_singleton] at hseg
      have ha : (mapVert a).val = (E₀.getD i (0, 0)).1 := congrArg Prod.fst hseg
      have hb : (mapVert b).val = (E₀.getD i (0, 0)).2 := congrArg Prod.snd hseg
      let st : Fin ((kFn e.1 : ℕ) + 1) := ⟨0, by omega⟩
      refine hstep_match st ?_
      obtain ⟨h0, h1⟩ := hstep_val st
      have hstv : st.val = 0 := rfl
      rw [hstv] at h0 h1
      by_cases hor : (edgeEndpoints e).1.val = (E₀.getD i (0, 0)).1
      · left; split_ifs at h0 h1 <;> exact ⟨by omega, by omega⟩
      · right; split_ifs at h0 h1 <;> exact ⟨by omega, by omega⟩
    · simp only [decide_eq_true_eq] at hk0
      simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range,
        Prod.mk.injEq] at hseg
      rcases hseg with (⟨ha, hb⟩ | ⟨t, ht, ha, hb⟩) | ⟨ha, hb⟩
      · by_cases hor : (edgeEndpoints e).1.val = (E₀.getD i (0, 0)).1
        · let st : Fin ((kFn e.1 : ℕ) + 1) := ⟨0, by omega⟩
          refine hstep_match st (Or.inl ?_)
          obtain ⟨h0, h1⟩ := hstep_val st
          have hstv : st.val = 0 := rfl
          rw [hstv] at h0 h1
          split_ifs at h0 h1 <;> exact ⟨by omega, by omega⟩
        · let st : Fin ((kFn e.1 : ℕ) + 1) := ⟨k, by omega⟩
          refine hstep_match st (Or.inr ?_)
          obtain ⟨h0, h1⟩ := hstep_val st
          have hstv : st.val = k := rfl
          rw [hstv] at h0 h1
          split_ifs at h0 h1 <;> exact ⟨by omega, by omega⟩
      · have htk : t + 1 < k := by dsimp only [k]; omega
        by_cases hor : (edgeEndpoints e).1.val = (E₀.getD i (0, 0)).1
        · let st : Fin ((kFn e.1 : ℕ) + 1) := ⟨t + 1, by omega⟩
          refine hstep_match st (Or.inl ?_)
          obtain ⟨h0, h1⟩ := hstep_val st
          have hstv : st.val = t + 1 := rfl
          rw [hstv] at h0 h1
          have h0ne0 : ¬ (t + 1 = 0) := by omega
          have h0nek : ¬ (t + 1 = k + 1) := by omega
          have h1nek : ¬ (t + 1 + 1 = k + 1) := by omega
          simp only [hor, h0ne0, h0nek, h1nek, ↓reduceIte] at h0 h1
          exact ⟨by omega, by omega⟩
        · let st : Fin ((kFn e.1 : ℕ) + 1) := ⟨k - 1 - t, by omega⟩
          refine hstep_match st (Or.inr ?_)
          obtain ⟨h0, h1⟩ := hstep_val st
          have hstv : st.val = k - 1 - t := rfl
          rw [hstv] at h0 h1
          split_ifs at h0 h1 <;> exact ⟨by omega, by omega⟩
      · by_cases hor : (edgeEndpoints e).1.val = (E₀.getD i (0, 0)).1
        · let st : Fin ((kFn e.1 : ℕ) + 1) := ⟨k, by omega⟩
          refine hstep_match st (Or.inr ?_)
          obtain ⟨h0, h1⟩ := hstep_val st
          have hstv : st.val = k := rfl
          rw [hstv] at h0 h1
          split_ifs at h0 h1 <;> exact ⟨by omega, by omega⟩
        · let st : Fin ((kFn e.1 : ℕ) + 1) := ⟨0, by omega⟩
          refine hstep_match st (Or.inl ?_)
          obtain ⟨h0, h1⟩ := hstep_val st
          have hstv : st.val = 0 := rfl
          rw [hstv] at h0 h1
          split_ifs at h0 h1 <;> exact ⟨by omega, by omega⟩
  -- Adjacency equivalence along `mapVert`.
  have hmem_pair : ∀ {a b : ℕ} {p : ℕ × ℕ}, p ∈ E' →
      ((a = p.1 ∧ b = p.2) ∨ (b = p.1 ∧ a = p.2)) → (a, b) ∈ E' ∨ (b, a) ∈ E' := by
    rintro a b ⟨p1, p2⟩ hp (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl hp
    · exact Or.inr hp
  refine ⟨{
    toEquiv := Equiv.ofBijective mapVert ⟨hmap_inj, hmap_surj⟩
    map_rel_iff' := by
      intro x y
      change (canonGraph n' E').Adj (mapVert x) (mapVert y) ↔
        (subdivideGraph G kFn).Adj x y
      rw [canonGraph_adj_iff, subdivideGraph_adj_iff]
      constructor
      · rintro ⟨_, hmem | hmem⟩
        · exact (subdivideGraph_adj_iff _ _ _ _).mp (hdir x y hmem)
        · exact (subdivideGraph_adj_iff _ _ _ _).mp (hdir y x hmem).symm
      · have hstep_edge : ∀ (e : G.edgeSet) (step : Fin ((kFn e.1 : ℕ) + 1)),
            ((mapVert (subdividePathVertex kFn e step.castSucc)).val,
              (mapVert (subdividePathVertex kFn e step.succ)).val) ∈ E' ∨
            ((mapVert (subdividePathVertex kFn e step.succ)).val,
              (mapVert (subdividePathVertex kFn e step.castSucc)).val) ∈ E' := by
          intro e step
          set i := idxOf e
          set k := bendDigit r i
          have hi : i < E₀.length := hidxOf_lt e
          have hke : (kFn e.1 : ℕ) = k := hk_eq e
          have h0 : (mapVert (subdividePathVertex kFn e step.castSucc)).val =
              if (edgeEndpoints e).1.val = (E₀.getD i (0, 0)).1 then
                if step.val = 0 then (E₀.getD i (0, 0)).1
                else if step.val = k + 1 then (E₀.getD i (0, 0)).2
                else n₀ + subdivOffset r i + (step.val - 1)
              else
                if step.val = 0 then (E₀.getD i (0, 0)).2
                else if step.val = k + 1 then (E₀.getD i (0, 0)).1
                else n₀ + subdivOffset r i + (k - step.val) := by
            simpa [i, k] using hpath_val e step.castSucc
          have h1 : (mapVert (subdividePathVertex kFn e step.succ)).val =
              if (edgeEndpoints e).1.val = (E₀.getD i (0, 0)).1 then
                if step.val + 1 = k + 1 then (E₀.getD i (0, 0)).2
                else n₀ + subdivOffset r i + step.val
              else
                if step.val + 1 = k + 1 then (E₀.getD i (0, 0)).1
                else n₀ + subdivOffset r i + (k - (step.val + 1)) := by
            simpa [i, k] using hpath_val e step.succ
          have hmemE : ∀ p, p ∈ subdivEdgeSegs n₀ r i (E₀.getD i (0, 0)) → p ∈ E' := fun p hp => by
            simp only [E', subdivEdges, List.mem_flatMap, List.mem_range]
            exact ⟨i, hi, hp⟩
          have hstep_lt : step.val < k + 1 := hke ▸ step.isLt
          by_cases hk0 : k = 0
          · have hs0 : step.val = 0 := by omega
            have hseg0 : E₀.getD i (0, 0) ∈ subdivEdgeSegs n₀ r i (E₀.getD i (0, 0)) := by
              unfold subdivEdgeSegs; simp [k, hk0]
            have hm0 := hmemE _ hseg0
            by_cases hor : (edgeEndpoints e).1.val = (E₀.getD i (0, 0)).1
            · split_ifs at h0 h1 <;> exact hmem_pair hm0 (Or.inl ⟨by omega, by omega⟩)
            · split_ifs at h0 h1 <;> exact hmem_pair hm0 (Or.inr ⟨by omega, by omega⟩)
          · have hseg_head : ((E₀.getD i (0, 0)).1, n₀ + subdivOffset r i) ∈
                subdivEdgeSegs n₀ r i (E₀.getD i (0, 0)) := by
              unfold subdivEdgeSegs; simp [k, hk0]
            have hseg_tail : ((E₀.getD i (0, 0)).2, n₀ + subdivOffset r i + (k - 1)) ∈
                subdivEdgeSegs n₀ r i (E₀.getD i (0, 0)) := by
              unfold subdivEdgeSegs; simp [k, hk0]
            have hseg_mid : ∀ t < k - 1,
                (n₀ + subdivOffset r i + t, n₀ + subdivOffset r i + t + 1) ∈
                  subdivEdgeSegs n₀ r i (E₀.getD i (0, 0)) := fun t ht => by
              unfold subdivEdgeSegs
              dsimp only
              simp only [show ¬ (bendDigit r i = 0) from hk0, decide_false, Bool.false_eq_true,
                ↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
              exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
            by_cases hor : (edgeEndpoints e).1.val = (E₀.getD i (0, 0)).1
            · by_cases hs0 : step.val = 0
              · split_ifs at h0 h1 <;>
                  exact hmem_pair (hmemE _ hseg_head) (Or.inl ⟨by omega, by omega⟩)
              · by_cases hsk : step.val = k
                · split_ifs at h0 h1 <;>
                    exact hmem_pair (hmemE _ hseg_tail) (Or.inr ⟨by omega, by omega⟩)
                · split_ifs at h0 h1 <;>
                    exact hmem_pair (hmemE _ (hseg_mid (step.val - 1) (by omega)))
                      (Or.inl ⟨by omega, by omega⟩)
            · by_cases hs0 : step.val = 0
              · split_ifs at h0 h1 <;>
                  exact hmem_pair (hmemE _ hseg_tail) (Or.inl ⟨by omega, by omega⟩)
              · by_cases hsk : step.val = k
                · split_ifs at h0 h1 <;>
                    exact hmem_pair (hmemE _ hseg_head) (Or.inr ⟨by omega, by omega⟩)
                · split_ifs at h0 h1 <;>
                    exact hmem_pair (hmemE _ (hseg_mid (k - step.val - 1) (by omega)))
                      (Or.inr ⟨by omega, by omega⟩)
        rintro ⟨e, step, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨fun h => subdividePathVertex_ne_succ kFn e step (hmap_inj h), hstep_edge e step⟩
        · exact ⟨fun h => subdividePathVertex_ne_succ kFn e step (hmap_inj h).symm,
            (hstep_edge e step).symm⟩ }⟩


end Papers.arxiv_2308_10600
