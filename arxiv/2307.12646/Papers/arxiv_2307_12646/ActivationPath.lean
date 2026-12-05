module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Dawod Kahba, "A
   1.5-pproximation algorithms for activating 2 disjoint $st$-paths", arXiv:2307.12646,
   https://arxiv.org/abs/2307.12646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12646.Defs
public import Papers.arxiv_2307_12646.BellmanFord
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-time Activation $st$-Path solver via levels reduction

Implements and verifies `solveActivationPath`, the exact polynomial-time algorithm for
*Activation $st$-Path* (Althaus et al. / Lando–Nutov levels reduction, recalled in
`arXiv:2307.12646` §1–§2), used both in the §3 attachment-path preprocessing and in Lemma
`l:folk`.

## Main definitions

* `levelsAt`, `levelNodes`: candidate activation levels `L_v` (always including `0`) and nodes
  `(v, l)` of the levels digraph.
* `levelsDigraph`: weighted directed graph on `{(v, l)} ∪ {S*, T*}` whose shortest `S* → T*`
  path gives an optimal activation `st`-path.
* `solveActivationPath`: exact minimum activation-cost `st`-path solver.

## Main results

* `mem_levelsAt_of_levelAt`: every optimal activation level `ℓ_F(v)` lies in `levelsAt I v`.
* `solveActivationPath_spec`: exact feasibility and optimality of `solveActivationPath`.
* `computableInPolyTime_levelsAt`, `computableInPolyTime_solveActivationPath`: polynomial-time
  computability certificates.
-/

public section

namespace Papers.arxiv_2307_12646

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Activation levels and levels-reduction digraph -/

/-- All possible activation levels at vertex `v` in `I`, always including `0`. -/
def levelsAt (I : ActivationInstance) (v : ℕ) : List ℕ :=
  0 :: (I.edges.filter fun e => e.u == v || e.v == v).map fun e => e.costAt v

/-- Flat list of all `(vertex, level)` pairs for the levels digraph of `I`. -/
def levelNodes (I : ActivationInstance) : List (ℕ × ℕ) :=
  (List.range I.numVerts).flatMap fun v => (levelsAt I v).map fun l => (v, l)

/-- Source edges `S* → (s, l)` of weight `l` in the levels digraph. -/
private def levelsSrcEdges (I : ActivationInstance) : List WDigraphEdge :=
  let nodes := levelNodes I
  let K := nodes.length
  let sentinel := I.edges.length
  nodes.zipIdx.flatMap fun pair =>
    if pair.1.1 == I.s then [⟨K, pair.2, pair.1.2, sentinel⟩] else []

/-- Sink edges `(t, l) → T*` of weight `0` in the levels digraph. -/
private def levelsDstEdges (I : ActivationInstance) : List WDigraphEdge :=
  let nodes := levelNodes I
  let K := nodes.length
  let sentinel := I.edges.length
  nodes.zipIdx.flatMap fun pair =>
    if pair.1.1 == I.t then [⟨pair.2, K + 1, 0, sentinel⟩] else []

/-- Single-triple check producing an edge `(u, l_u) → (v, l_v)` of weight `l_v` when `e` is
activated by `(l_u, l_v)`. -/
private def levelsMidEdgeStep (ep : ActivationEdge × ℕ)
    (a b : (ℕ × ℕ) × ℕ) : List WDigraphEdge :=
  let e := ep.1
  let eidx := ep.2
  if (a.1.1 == e.u && b.1.1 == e.v && decide (e.costU ≤ a.1.2) &&
        decide (e.costV ≤ b.1.2)) ||
     (a.1.1 == e.v && b.1.1 == e.u && decide (e.costV ≤ a.1.2) &&
        decide (e.costU ≤ b.1.2)) then
    [⟨a.2, b.2, b.1.2, eidx⟩]
  else []

/-- Internal edges `(u, l_u) → (v, l_v)` of weight `l_v` in the levels digraph. -/
private def levelsMidEdges (I : ActivationInstance) : List WDigraphEdge :=
  let nodes := levelNodes I
  I.edges.zipIdx.flatMap fun ep =>
    nodes.zipIdx.flatMap fun a =>
      nodes.zipIdx.flatMap fun b =>
        levelsMidEdgeStep ep a b

/-- Levels-reduction weighted digraph for *Activation $st$-Path*:
nodes `0..K-1` are `(v, l) ∈ levelNodes I`, `K` is super-source `S*`, `K + 1` is super-sink `T*`.
Edge `S* → (s, l)` has weight `l`; `(u, l_u) → (v, l_v)` has weight `l_v` when an edge `e`
between `u, v` satisfies `c_e^u ≤ l_u` and `c_e^v ≤ l_v`; `(t, l) → T*` has weight `0`. -/
def levelsDigraph (I : ActivationInstance) : WDigraph :=
  let K := (levelNodes I).length
  ⟨K + 2, levelsSrcEdges I ++ levelsDstEdges I ++ levelsMidEdges I⟩

/-- Minimum activation-cost `st`-path solver using the levels reduction + Bellman–Ford. -/
def solveActivationPath (I : ActivationInstance) : Option (List ℕ) :=
  let K := (levelNodes I).length
  let D := levelsDigraph I
  (bfSolve D K (K + 1)).map fun res =>
    let tags := res.2.reverse.map fun idx => (D.edges.getD idx defaultWEdge).tag
    I.normalizeEdges (tags.filter fun idx => decide (idx < I.edges.length))

/-- Membership characterization for `levelNodes I`. -/
theorem mem_levelNodes (I : ActivationInstance) (v l : ℕ) :
    (v, l) ∈ levelNodes I ↔ v < I.numVerts ∧ l ∈ levelsAt I v := by
  simp [levelNodes, List.mem_flatMap, List.mem_map, List.mem_range]

/-- Every activation level `I.levelAt F v` appears in `levelsAt I v.val`. -/
theorem mem_levelsAt_of_levelAt (I : ActivationInstance)
    (F : Finset (Fin I.edges.length)) (v : Fin I.numVerts) :
    I.levelAt F v ∈ levelsAt I v.val := by
  by_cases h0 : I.levelAt F v = 0
  · rw [h0]; simp [levelsAt]
  · have hex : ∃ i ∈ F, (I.edges[i]).costAt v.val = I.levelAt F v := by
      by_contra hall
      push Not at hall
      have hle : I.levelAt F v ≤ I.levelAt F v - 1 := by
        rw [ActivationInstance.levelAt_le_iff]
        intro i hi
        have h1 := I.costAt_le_levelAt hi v
        have h2 := hall i hi
        omega
      omega
    obtain ⟨i, _, heq⟩ := hex
    have hcost_pos : (I.edges[i]).costAt v.val ≠ 0 := by omega
    have hinc : I.edges[i].u == v.val || I.edges[i].v == v.val := by
      rcases (I.edges[i]).eq_u_or_eq_v_of_costAt_ne_zero hcost_pos with h1 | h2
      · simp [h1]
      · simp [h2]
    simp only [levelsAt, List.mem_cons]
    right
    exact List.mem_map.2 ⟨I.edges[i], List.mem_filter.2 ⟨List.getElem_mem i.isLt, hinc⟩, heq⟩

/-- Classify every directed edge in `levelsDigraph I`. -/
private theorem levelsDigraph_edge_spec (I : ActivationInstance) {we : WDigraphEdge}
    (hmem : we ∈ (levelsDigraph I).edges) :
    let nodes := levelNodes I
    let K := nodes.length
    (we.src = K ∧ we.dst < K ∧ (nodes.getD we.dst (0, 0)).1 = I.s ∧
      we.weight = (nodes.getD we.dst (0, 0)).2 ∧ we.tag = I.edges.length) ∨
    (we.src < K ∧ we.dst = K + 1 ∧ (nodes.getD we.src (0, 0)).1 = I.t ∧
      we.weight = 0 ∧ we.tag = I.edges.length) ∨
    (we.src < K ∧ we.dst < K ∧ we.tag < I.edges.length ∧
      we.weight = (nodes.getD we.dst (0, 0)).2 ∧
      let e := I.edges.getD we.tag defaultActEdge
      let a := nodes.getD we.src (0, 0)
      let b := nodes.getD we.dst (0, 0)
      ((a.1 = e.u ∧ b.1 = e.v ∧ e.costU ≤ a.2 ∧ e.costV ≤ b.2) ∨
       (a.1 = e.v ∧ b.1 = e.u ∧ e.costV ≤ a.2 ∧ e.costU ≤ b.2))) := by
  set nodes := levelNodes I
  set K := nodes.length
  simp only [levelsDigraph, List.mem_append] at hmem
  rcases hmem with (h1 | h2) | h3
  · left
    simp only [levelsSrcEdges, List.mem_flatMap] at h1
    obtain ⟨pair, hpair_mem, hwe⟩ := h1
    obtain ⟨j, hj, hpair_eq⟩ := List.getElem_of_mem hpair_mem
    rw [List.length_zipIdx] at hj
    simp only [List.getElem_zipIdx, Nat.zero_add] at hpair_eq
    split_ifs at hwe with hs
    · simp only [List.mem_singleton] at hwe
      subst hwe
      simp only [beq_iff_eq] at hs
      have h2eq : pair.2 = j := (congrArg Prod.snd hpair_eq).symm
      have h1eq : pair.1 = nodes[j]'hj := (congrArg Prod.fst hpair_eq).symm
      have hg : nodes.getD pair.2 (0, 0) = pair.1 := by
        rw [h2eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, h1eq]; rfl
      exact ⟨rfl, h2eq ▸ hj, by rw [hg]; exact hs, by rw [hg], rfl⟩
    · simp at hwe
  · right; left
    simp only [levelsDstEdges, List.mem_flatMap] at h2
    obtain ⟨pair, hpair_mem, hwe⟩ := h2
    obtain ⟨j, hj, hpair_eq⟩ := List.getElem_of_mem hpair_mem
    rw [List.length_zipIdx] at hj
    simp only [List.getElem_zipIdx, Nat.zero_add] at hpair_eq
    split_ifs at hwe with ht
    · simp only [List.mem_singleton] at hwe
      subst hwe
      simp only [beq_iff_eq] at ht
      have h2eq : pair.2 = j := (congrArg Prod.snd hpair_eq).symm
      have h1eq : pair.1 = nodes[j]'hj := (congrArg Prod.fst hpair_eq).symm
      have hg : nodes.getD pair.2 (0, 0) = pair.1 := by
        rw [h2eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, h1eq]; rfl
      exact ⟨h2eq ▸ hj, rfl, by rw [hg]; exact ht, rfl, rfl⟩
    · simp at hwe
  · right; right
    simp only [levelsMidEdges, List.mem_flatMap] at h3
    obtain ⟨ep, hep_mem, a, ha_mem, b, hb_mem, hwe⟩ := h3
    obtain ⟨ie, hie, hep_eq⟩ := List.getElem_of_mem hep_mem
    obtain ⟨ia, hia, ha_eq⟩ := List.getElem_of_mem ha_mem
    obtain ⟨ib, hib, hb_eq⟩ := List.getElem_of_mem hb_mem
    rw [List.length_zipIdx] at hie hia hib
    simp only [List.getElem_zipIdx, Nat.zero_add] at hep_eq ha_eq hb_eq
    unfold levelsMidEdgeStep at hwe
    dsimp only at hwe
    split_ifs at hwe with hcond
    · simp only [List.mem_singleton] at hwe
      subst hwe
      have hie2 : ep.2 = ie := (congrArg Prod.snd hep_eq).symm
      have hie1 : ep.1 = I.edges[ie]'hie := (congrArg Prod.fst hep_eq).symm
      have hia2 : a.2 = ia := (congrArg Prod.snd ha_eq).symm
      have hia1 : a.1 = nodes[ia]'hia := (congrArg Prod.fst ha_eq).symm
      have hib2 : b.2 = ib := (congrArg Prod.snd hb_eq).symm
      have hib1 : b.1 = nodes[ib]'hib := (congrArg Prod.fst hb_eq).symm
      have hge : I.edges.getD ep.2 defaultActEdge = ep.1 := by
        rw [hie2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hie, hie1]; rfl
      have hga : nodes.getD a.2 (0, 0) = a.1 := by
        rw [hia2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia, hia1]; rfl
      have hgb : nodes.getD b.2 (0, 0) = b.1 := by
        rw [hib2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hib, hib1]; rfl
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      refine ⟨hia2 ▸ hia, hib2 ▸ hib, hie2 ▸ hie, by rw [hgb], ?_⟩
      rw [hge, hga, hgb]
      rcases hcond with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      · exact Or.inl ⟨h1, h2, h3, h4⟩
      · exact Or.inr ⟨h1, h2, h3, h4⟩
    · simp at hwe

/-- Forward simulation: any `st`-reachable edge subset `F` gives a directed `S* → T*` walk in
`levelsDigraph I` of weight `≤ I.actCost F`. -/
private theorem exists_levelsDigraph_walk {I : ActivationInstance} (hI : I.Valid)
    (F : Finset (Fin I.edges.length))
    (hreach : (I.toGraph (F : Set (Fin I.edges.length))).Reachable (I.srcFin hI) (I.dstFin hI)) :
    let K := (levelNodes I).length
    ∃ l : List ℕ, (levelsDigraph I).IsDirWalk K (K + 1) l ∧
      (levelsDigraph I).walkWeight l ≤ I.actCost F := by
  set nodes := levelNodes I
  set K := nodes.length
  set D := levelsDigraph I
  have hD_nv : D.numVerts = K + 2 := rfl
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hnode_idx : ∀ v : Fin I.numVerts,
      ∃ j : ℕ, ∃ hj : j < K, nodes[j]'hj = (v.val, I.levelAt F v) := by
    intro v
    have hmem : (v.val, I.levelAt F v) ∈ nodes := by
      simp only [nodes, levelNodes, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨v.val, v.isLt, I.levelAt F v, mem_levelsAt_of_levelAt I F v, rfl⟩
    obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
    exact ⟨j, hj, heq⟩
  choose nodeIdx hnodeIdx_lt hnodeIdx_eq using hnode_idx
  have hwalk_of_path : ∀ {x y : Fin I.numVerts}
      (q : (I.toGraph (F : Set (Fin I.edges.length))).Walk x y),
      ∃ l : List ℕ, D.IsDirWalk (nodeIdx x) (nodeIdx y) l ∧
        D.walkWeight l = (q.support.tail.map fun v => I.levelAt F v).sum := by
    intro x y q
    induction q with
    | @nil x =>
      refine ⟨[], WDigraph.isDirWalk_nil.2 ⟨rfl, ?_⟩, by simp⟩
      have := hnodeIdx_lt x; omega
    | @cons x z y e he q ih =>
      obtain ⟨l, hl, hlw⟩ := ih
      rw [ActivationInstance.toGraph_isLink_iff] at he
      have he_mem : e ∈ F := he.1
      have hcx : (I.edges[e]).costAt x.val ≤ I.levelAt F x := I.costAt_le_levelAt he_mem x
      have hcz : (I.edges[e]).costAt z.val ≤ I.levelAt F z := I.costAt_le_levelAt he_mem z
      have he_val := hI.edges_valid I.edges[e] (List.getElem_mem e.isLt)
      have hwe_mem : (⟨nodeIdx x, nodeIdx z, I.levelAt F z, e.val⟩ : WDigraphEdge) ∈ D.edges := by
        simp only [D, levelsDigraph, List.mem_append]
        right
        simp only [levelsMidEdges, List.mem_flatMap]
        refine ⟨(I.edges[e], e.val), ?_, ((x.val, I.levelAt F x), nodeIdx x), ?_,
          ((z.val, I.levelAt F z), nodeIdx z), ?_, ?_⟩
        · have hlt : e.val < I.edges.zipIdx.length := by rw [List.length_zipIdx]; exact e.isLt
          have hget : I.edges.zipIdx[e.val]'hlt = (I.edges[e], e.val) := by
            simp [List.getElem_zipIdx]
          exact hget ▸ List.getElem_mem hlt
        · have hlt : nodeIdx x < nodes.zipIdx.length := by
            rw [List.length_zipIdx]; exact hnodeIdx_lt x
          have hget : nodes.zipIdx[nodeIdx x]'hlt = ((x.val, I.levelAt F x), nodeIdx x) := by
            simp [List.getElem_zipIdx, hnodeIdx_eq x]
          exact hget ▸ List.getElem_mem hlt
        · have hlt : nodeIdx z < nodes.zipIdx.length := by
            rw [List.length_zipIdx]; exact hnodeIdx_lt z
          have hget : nodes.zipIdx[nodeIdx z]'hlt = ((z.val, I.levelAt F z), nodeIdx z) := by
            simp [List.getElem_zipIdx, hnodeIdx_eq z]
          exact hget ▸ List.getElem_mem hlt
        · unfold levelsMidEdgeStep
          dsimp only
          have hcond : ((x.val == I.edges[e].u && z.val == I.edges[e].v &&
                decide (I.edges[e].costU ≤ I.levelAt F x) &&
                decide (I.edges[e].costV ≤ I.levelAt F z)) ||
               (x.val == I.edges[e].v && z.val == I.edges[e].u &&
                decide (I.edges[e].costV ≤ I.levelAt F x) &&
                decide (I.edges[e].costU ≤ I.levelAt F z))) = true := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            rcases he.2 with ⟨hx, hz⟩ | ⟨hx, hz⟩
            · left
              rw [hx, ActivationEdge.costAt_u] at hcx
              rw [hz, ActivationEdge.costAt_v _ he_val.2.2] at hcz
              exact ⟨⟨⟨hx, hz⟩, hcx⟩, hcz⟩
            · right
              rw [hx, ActivationEdge.costAt_v _ he_val.2.2] at hcx
              rw [hz, ActivationEdge.costAt_u] at hcz
              exact ⟨⟨⟨hx, hz⟩, hcx⟩, hcz⟩
          simp only [hcond, ↓reduceIte, List.mem_singleton]
      obtain ⟨idx, hidx, hwe_eq⟩ := List.getElem_of_mem hwe_mem
      have hgetD : D.edges.getD idx defaultWEdge = D.edges[idx] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
      refine ⟨idx :: l, WDigraph.isDirWalk_cons.2 ⟨hidx, by rw [hwe_eq],
        by rw [hwe_eq]; dsimp only; have := hnodeIdx_lt x; omega,
        by rw [hwe_eq]; dsimp only; have := hnodeIdx_lt z; omega,
        by rw [hwe_eq]; exact hl⟩, ?_⟩
      rw [WDigraph.walkWeight_cons, hgetD, hwe_eq, hlw]
      cases hq_sup : q.support with
      | nil => exact absurd hq_sup (Graph.Walk.support_ne_nil q)
      | cons hd tl =>
        have hhd : hd = z := by
          have := q.head_support; simp only [hq_sup, List.head_cons] at this; exact this
        simp [Graph.Walk.support_cons, hq_sup, hhd]
  obtain ⟨l_mid, hl_mid, hw_mid⟩ := hwalk_of_path p
  have hsrc_mem : (⟨K, nodeIdx (I.srcFin hI), I.levelAt F (I.srcFin hI), I.edges.length⟩ :
      WDigraphEdge) ∈ D.edges := by
    simp only [D, levelsDigraph, List.mem_append]
    left; left
    simp only [levelsSrcEdges, List.mem_flatMap]
    refine ⟨((I.s, I.levelAt F (I.srcFin hI)), nodeIdx (I.srcFin hI)), ?_, by simp [K, nodes]⟩
    have hlt : nodeIdx (I.srcFin hI) < nodes.zipIdx.length := by
      rw [List.length_zipIdx]; exact hnodeIdx_lt _
    have hget : nodes.zipIdx[nodeIdx (I.srcFin hI)]'hlt =
        ((I.s, I.levelAt F (I.srcFin hI)), nodeIdx (I.srcFin hI)) := by
      rw [List.getElem_zipIdx, Nat.zero_add, hnodeIdx_eq (I.srcFin hI)]
      rfl
    exact hget ▸ List.getElem_mem hlt
  have hdst_mem : (⟨nodeIdx (I.dstFin hI), K + 1, 0, I.edges.length⟩ :
      WDigraphEdge) ∈ D.edges := by
    simp only [D, levelsDigraph, List.mem_append]
    left; right
    simp only [levelsDstEdges, List.mem_flatMap]
    refine ⟨((I.t, I.levelAt F (I.dstFin hI)), nodeIdx (I.dstFin hI)), ?_, by simp [K, nodes]⟩
    have hlt : nodeIdx (I.dstFin hI) < nodes.zipIdx.length := by
      rw [List.length_zipIdx]; exact hnodeIdx_lt _
    have hget : nodes.zipIdx[nodeIdx (I.dstFin hI)]'hlt =
        ((I.t, I.levelAt F (I.dstFin hI)), nodeIdx (I.dstFin hI)) := by
      rw [List.getElem_zipIdx, Nat.zero_add, hnodeIdx_eq (I.dstFin hI)]
      rfl
    exact hget ▸ List.getElem_mem hlt
  obtain ⟨isrc, hisrc, hsrc_eq⟩ := List.getElem_of_mem hsrc_mem
  obtain ⟨idst, hidst, hdst_eq⟩ := List.getElem_of_mem hdst_mem
  have hwalk_dst : D.IsDirWalk (nodeIdx (I.dstFin hI)) (K + 1) [idst] :=
    WDigraph.isDirWalk_cons.2 ⟨hidst, by rw [hdst_eq],
      by rw [hdst_eq]; dsimp only; have := hnodeIdx_lt (I.dstFin hI); omega,
      by rw [hdst_eq]; dsimp only; omega,
      WDigraph.isDirWalk_nil.2 ⟨by rw [hdst_eq], by rw [hdst_eq]; dsimp only; omega⟩⟩
  have hwalk_full : D.IsDirWalk K (K + 1) (isrc :: (l_mid ++ [idst])) :=
    WDigraph.isDirWalk_cons.2 ⟨hisrc, by rw [hsrc_eq],
      by rw [hsrc_eq]; dsimp only; omega,
      by rw [hsrc_eq]; dsimp only; have := hnodeIdx_lt (I.srcFin hI); omega,
      by rw [hsrc_eq]; exact hl_mid.append hwalk_dst⟩
  refine ⟨isrc :: (l_mid ++ [idst]), hwalk_full, ?_⟩
  have hgsrc : D.edges.getD isrc defaultWEdge = D.edges[isrc] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hisrc]; rfl
  have hgdst : D.edges.getD idst defaultWEdge = D.edges[idst] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidst]; rfl
  rw [WDigraph.walkWeight_cons, hgsrc, hsrc_eq, D.walkWeight_append, hw_mid,
    WDigraph.walkWeight_cons, hgdst, hdst_eq, WDigraph.walkWeight_nil]
  dsimp only
  rw [Nat.add_zero]
  have hsum_sup : I.levelAt F (I.srcFin hI) + (p.support.tail.map (I.levelAt F)).sum =
      (p.support.map (I.levelAt F)).sum := by
    cases hs' : p.support with
    | nil => exact absurd hs' (Graph.Walk.support_ne_nil p)
    | cons hd tl =>
      have hhd : hd = I.srcFin hI := by
        have := p.head_support; simp only [hs', List.head_cons] at this; exact this
      simp [hhd]
  have hsum_nodup : ∀ (L : List (Fin I.numVerts)), L.Nodup →
      (L.map (I.levelAt F)).sum = ∑ v ∈ L.toFinset, I.levelAt F v := by
    intro L hL
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hL
      have hnot : a ∉ t.toFinset := by simpa using hL.1
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot, ih hL.2]
  rw [hsum_sup, hsum_nodup p.support hp.support_nodup, ActivationInstance.actCost_eq_sum]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Exactness of `solveActivationPath`: on every valid instance `I`:
- if `solveActivationPath I = some L`, then `(I.toGraph (I.edgeFinset L)).Reachable s t` and
  `I.actCost (I.edgeFinset L) ≤ I.actCost F` for every `F` connecting `s` to `t`;
- if `solveActivationPath I = none`, then `s` and `t` are unreachable in `I.toGraph Set.univ`. -/
theorem solveActivationPath_spec {I : ActivationInstance} (hI : I.Valid) :
    (∀ L, solveActivationPath I = some L →
      (I.toGraph (I.edgeFinset L : Set (Fin I.edges.length))).Reachable
        (I.srcFin hI) (I.dstFin hI) ∧
      ∀ F : Finset (Fin I.edges.length),
        (I.toGraph (F : Set (Fin I.edges.length))).Reachable (I.srcFin hI) (I.dstFin hI) →
        I.actCost (I.edgeFinset L) ≤ I.actCost F) ∧
    (solveActivationPath I = none →
      ¬ (I.toGraph Set.univ).Reachable (I.srcFin hI) (I.dstFin hI)) := by
  set nodes := levelNodes I
  set K := nodes.length
  set D := levelsDigraph I
  have hedge_sp : ∀ we ∈ D.edges,
      (we.src = K ∧ we.dst < K ∧ (nodes.getD we.dst (0, 0)).1 = I.s ∧
        we.weight = (nodes.getD we.dst (0, 0)).2 ∧ we.tag = I.edges.length) ∨
      (we.src < K ∧ we.dst = K + 1 ∧ (nodes.getD we.src (0, 0)).1 = I.t ∧
        we.weight = 0 ∧ we.tag = I.edges.length) ∨
      (we.src < K ∧ we.dst < K ∧ we.tag < I.edges.length ∧
        we.weight = (nodes.getD we.dst (0, 0)).2 ∧
        (((nodes.getD we.src (0, 0)).1 = (I.edges.getD we.tag defaultActEdge).u ∧
          (nodes.getD we.dst (0, 0)).1 = (I.edges.getD we.tag defaultActEdge).v ∧
          (I.edges.getD we.tag defaultActEdge).costU ≤ (nodes.getD we.src (0, 0)).2 ∧
          (I.edges.getD we.tag defaultActEdge).costV ≤ (nodes.getD we.dst (0, 0)).2) ∨
         ((nodes.getD we.src (0, 0)).1 = (I.edges.getD we.tag defaultActEdge).v ∧
          (nodes.getD we.dst (0, 0)).1 = (I.edges.getD we.tag defaultActEdge).u ∧
          (I.edges.getD we.tag defaultActEdge).costV ≤ (nodes.getD we.src (0, 0)).2 ∧
          (I.edges.getD we.tag defaultActEdge).costU ≤ (nodes.getD we.dst (0, 0)).2))) :=
    fun we hmem => levelsDigraph_edge_spec I hmem
  constructor
  · intro L hsol
    unfold solveActivationPath at hsol
    cases hbf : bfSolve D K (K + 1) with
    | none => simp [D, K, nodes, hbf] at hsol
    | some res =>
      simp only [D, K, nodes, hbf, Option.map_some, Option.some.injEq] at hsol
      obtain ⟨hwalk, hwt, -⟩ := bfSolve_sound hbf
      set fwd := res.2.reverse
      set F := I.edgeFinset L
      have hF_eq : F = I.edgeFinset
          ((fwd.map fun idx => (D.edges.getD idx defaultWEdge).tag).filter
            fun idx => decide (idx < I.edges.length)) := by
        dsimp only [F, D]
        rw [← hsol, ActivationInstance.edgeFinset_normalizeEdges]
      have hreach_gen : ∀ {u : ℕ} (w : List ℕ), D.IsDirWalk u (K + 1) w →
          (∀ idx ∈ w, idx ∈ fwd) →
          (u = K →
            (I.toGraph (F : Set (Fin I.edges.length))).Reachable (I.srcFin hI) (I.dstFin hI)) ∧
          (∀ v_u : Fin I.numVerts, u < K → (nodes.getD u (0, 0)).1 = v_u.val →
            (I.toGraph (F : Set (Fin I.edges.length))).Reachable v_u (I.dstFin hI)) := by
        intro u w hw hsub
        induction w generalizing u with
        | nil =>
          rcases WDigraph.isDirWalk_nil.1 hw with ⟨rfl, _⟩
          exact ⟨fun h => by omega, fun _ hlt _ => by omega⟩
        | cons idx rest ih =>
          rcases WDigraph.isDirWalk_cons.1 hw with ⟨hidx, hsrc, -, -, hrest⟩
          have hmem_fwd : idx ∈ fwd := hsub idx List.mem_cons_self
          have hrest_sub : ∀ j ∈ rest, j ∈ fwd := fun j hj => hsub j (List.mem_cons_of_mem _ hj)
          have hsp := hedge_sp (D.edges[idx]'hidx) (List.getElem_mem hidx)
          have ih' := ih hrest hrest_sub
          constructor
          · intro huK
            rcases hsp with ⟨_, hdst_lt, hdst_s, _, _⟩ | ⟨hsrc_lt, _, _, _, _⟩ |
                ⟨hsrc_lt, _, _, _, _⟩
            · exact ih'.2 (I.srcFin hI) hdst_lt hdst_s
            · omega
            · omega
          · intro v_u hu_lt hvu
            rcases hsp with ⟨hsrcK, _, _, _, _⟩ | ⟨_, hdstK1, hsrc_t, _, _⟩ |
                ⟨_, hdst_lt, htag_lt, _, hmid⟩
            · omega
            · have heq_v : v_u = I.dstFin hI := Fin.ext (hvu.symm.trans (hsrc ▸ hsrc_t))
              rw [heq_v]
              exact Graph.Reachable.refl (by simp)
            · let eFin : Fin I.edges.length := ⟨D.edges[idx].tag, htag_lt⟩
              have htag_in_F : eFin ∈ F := by
                rw [hF_eq, ActivationInstance.mem_edgeFinset, List.mem_filter]
                refine ⟨List.mem_map.2 ⟨idx, hmem_fwd, ?_⟩, by simp⟩
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
              have he_get : I.edges.getD D.edges[idx].tag defaultActEdge = I.edges[eFin] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htag_lt]; rfl
              have hval := hI.edges_valid I.edges[eFin] (List.getElem_mem htag_lt)
              rw [he_get, hsrc] at hmid
              rcases hmid with ⟨ha_u, hb_v, -, -⟩ | ⟨ha_v, hb_u, -, -⟩
              · let v_next : Fin I.numVerts := ⟨(I.edges[eFin]).v, hval.2.1⟩
                have hlink : (I.toGraph (F : Set (Fin I.edges.length))).IsLink eFin v_u v_next := by
                  rw [ActivationInstance.toGraph_isLink_iff]
                  exact ⟨htag_in_F, Or.inl ⟨hvu.symm.trans ha_u, rfl⟩⟩
                exact hlink.reachable.trans (ih'.2 v_next hdst_lt hb_v)
              · let v_next : Fin I.numVerts := ⟨(I.edges[eFin]).u, hval.1⟩
                have hlink : (I.toGraph (F : Set (Fin I.edges.length))).IsLink eFin v_u v_next := by
                  rw [ActivationInstance.toGraph_isLink_iff]
                  exact ⟨htag_in_F, Or.inr ⟨hvu.symm.trans ha_v, rfl⟩⟩
                exact hlink.reachable.trans (ih'.2 v_next hdst_lt hb_u)
      have hreach_F := (hreach_gen fwd hwalk fun _ h => h).1 rfl
      let contrib (v : Fin I.numVerts) (idx : ℕ) : ℕ :=
        let we := D.edges.getD idx defaultWEdge
        if we.dst < K ∧ (nodes.getD we.dst (0, 0)).1 = v.val then we.weight else 0
      let l_assign (v : Fin I.numVerts) : ℕ := (fwd.map (contrib v)).sum
      have hact : I.Activates l_assign F := by
        rw [ActivationInstance.activates_iff_levelAt_le]
        intro v
        rw [ActivationInstance.levelAt_le_iff]
        intro e heF
        rw [hF_eq, ActivationInstance.mem_edgeFinset, List.mem_filter] at heF
        obtain ⟨idx, hidx_mem, htag_eq⟩ := List.mem_map.1 heF.1
        have hidx_lt := hwalk.mem_lt hidx_mem
        have hget : D.edges.getD idx defaultWEdge = D.edges[idx] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; rfl
        rw [hget] at htag_eq
        have hsp := hedge_sp (D.edges[idx]'hidx_lt) (List.getElem_mem hidx_lt)
        rcases hsp with ⟨_, _, _, _, hbad⟩ | ⟨_, _, _, _, hbad⟩ |
            ⟨hsrc_lt, hdst_lt, htag_lt, hw_eq, hmid⟩
        · omega
        · omega
        · have he_get : I.edges.getD D.edges[idx].tag defaultActEdge =
              I.edges[e] := by
            rw [htag_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.isLt]; rfl
          rw [he_get] at hmid
          have hprev : ∃ idx_prev ∈ fwd, ∃ hp : idx_prev < D.edges.length,
              D.edges[idx_prev].dst = D.edges[idx].src := by
            have hfind : ∀ {u : ℕ} (w : List ℕ), D.IsDirWalk u (K + 1) w →
                idx ∈ w → u ≠ D.edges[idx].src →
                ∃ ip ∈ w, ∃ hp : ip < D.edges.length, D.edges[ip].dst = D.edges[idx].src := by
              intro u w hw hm hne
              induction w generalizing u with
              | nil => simp at hm
              | cons j r ihr =>
                rcases WDigraph.isDirWalk_cons.1 hw with ⟨hj, hjsrc, _, _, hr⟩
                rcases List.mem_cons.1 hm with rfl | hmr
                · exact (hne hjsrc.symm).elim
                · by_cases hjd : D.edges[j].dst = D.edges[idx].src
                  · exact ⟨j, List.mem_cons_self, hj, hjd⟩
                  · obtain ⟨ip, hip, hplt, hpd⟩ := ihr hr hmr hjd
                    exact ⟨ip, List.mem_cons_of_mem _ hip, hplt, hpd⟩
            exact hfind fwd hwalk hidx_mem (by omega)
          have hpaid_dst : ∀ (j : ℕ), j ∈ fwd → (hj : j < D.edges.length) →
              D.edges[j].dst < K → (nodes.getD D.edges[j].dst (0, 0)).1 = v.val →
              (nodes.getD D.edges[j].dst (0, 0)).2 ≤ l_assign v := by
            intro j hj_mem hj_lt hjd hdv
            have hj_get : D.edges.getD j defaultWEdge = D.edges[j] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]; rfl
            have hj_wt : D.edges[j].weight = (nodes.getD D.edges[j].dst (0, 0)).2 := by
              rcases hedge_sp (D.edges[j]'hj_lt) (List.getElem_mem hj_lt) with
                ⟨_, _, _, hw, _⟩ | ⟨_, hK1, _, _, _⟩ | ⟨_, _, _, hw, _⟩
              · exact hw
              · omega
              · exact hw
            have hle_sum : contrib v j ≤ l_assign v :=
              List.le_sum_of_mem (List.mem_map.2 ⟨j, hj_mem, rfl⟩)
            have hcon : contrib v j = (nodes.getD D.edges[j].dst (0, 0)).2 := by
              simp only [contrib, hj_get, hjd, hdv, and_self, ↓reduceIte, hj_wt]
            omega
          by_cases hvu : v.val = (I.edges[e]).u
          · rw [(I.edges[e]).costAt_of_eq_u hvu]
            rcases hmid with ⟨ha_u, _, hcu, _⟩ | ⟨_, hb_u, _, hcu⟩
            · obtain ⟨ip, hip_mem, hip_lt, hip_dst⟩ := hprev
              have hp := hpaid_dst ip hip_mem hip_lt (hip_dst ▸ hsrc_lt)
                (hip_dst ▸ ha_u.trans hvu.symm)
              rw [hip_dst] at hp
              exact hcu.trans hp
            · exact hcu.trans (hpaid_dst idx hidx_mem hidx_lt hdst_lt (hb_u.trans hvu.symm))
          · by_cases hvv : v.val = (I.edges[e]).v
            · rw [(I.edges[e]).costAt_of_ne_u_eq_v hvu hvv]
              rcases hmid with ⟨_, hb_v, _, hcv⟩ | ⟨ha_v, _, hcv, _⟩
              · exact hcv.trans (hpaid_dst idx hidx_mem hidx_lt hdst_lt (hb_v.trans hvv.symm))
              · obtain ⟨ip, hip_mem, hip_lt, hip_dst⟩ := hprev
                have hp := hpaid_dst ip hip_mem hip_lt (hip_dst ▸ hsrc_lt)
                  (hip_dst ▸ ha_v.trans hvv.symm)
                rw [hip_dst] at hp
                exact hcv.trans hp
            · rw [(I.edges[e]).costAt_of_ne hvu hvv]
              exact Nat.zero_le _
      have hsum_l : ∑ v : Fin I.numVerts, l_assign v ≤ D.walkWeight fwd := by
        have hswap : ∑ v : Fin I.numVerts, l_assign v =
            (fwd.map fun idx => ∑ v : Fin I.numVerts, contrib v idx).sum := by
          unfold l_assign
          clear hact hreach_F hwalk hwt
          induction fwd with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
        rw [hswap]
        clear hswap hact hreach_F hwalk hwt
        induction fwd with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, WDigraph.walkWeight_cons]
          refine Nat.add_le_add ?_ ih
          set we := D.edges.getD a defaultWEdge
          by_cases hcond : we.dst < K ∧ (nodes.getD we.dst (0, 0)).1 < I.numVerts
          · let v0 : Fin I.numVerts := ⟨(nodes.getD we.dst (0, 0)).1, hcond.2⟩
            have hsingle : ∑ v : Fin I.numVerts, contrib v a = contrib v0 a := by
              refine Finset.sum_eq_single v0 (fun v _ hne => ?_)
                (fun h => (h (Finset.mem_univ _)).elim)
              simp only [contrib]
              split_ifs with hc
              · exfalso; exact hne (Fin.ext hc.2.symm)
              · rfl
            rw [hsingle]
            simp only [contrib, we, hcond.1, true_and]
            split_ifs <;> omega
          · have hzero : ∑ v : Fin I.numVerts, contrib v a = 0 := by
              refine Finset.sum_eq_zero fun v _ => ?_
              simp only [contrib]
              split_ifs with hc
              · exfalso; exact hcond ⟨hc.1, hc.2 ▸ v.isLt⟩
              · rfl
            omega
      have hcost_le_res : I.actCost F ≤ res.1 := by
        have hmin := (I.min_levelAssignment_eq_actCost F).2 l_assign hact
        omega
      refine ⟨hreach_F, fun F' hF' => ?_⟩
      obtain ⟨l', hl', hw'⟩ := exists_levelsDigraph_walk hI F' hF'
      obtain ⟨d', rp', hbf', hd'⟩ := bfSolve_complete hl'
      rw [hbf] at hbf'
      rcases Option.some.inj hbf' with ⟨rfl, rfl⟩
      exact hcost_le_res.trans (hd'.trans hw')
  · intro hnone hreach_univ
    obtain ⟨l0, hl0, -⟩ := exists_levelsDigraph_walk hI Finset.univ (by simpa using hreach_univ)
    obtain ⟨d, rp, hbf, -⟩ := bfSolve_complete hl0
    simp [solveActivationPath, hbf] at hnone

/-! ### Polynomial-time certificates for `levelsAt`, `levelsDigraph`, `solveActivationPath` -/

/-- Polynomial-time certificate for `levelsAt`. -/
theorem computableInPolyTime_levelsAt :
    ComputableInPolyTime (fun p : ActivationInstance × ℕ => levelsAt p.1 p.2)
      (encPair encActivationInstance encUnary) (encList encNat) := by
  unfold levelsAt
  have hfilt : ComputableInPolyTime
      (fun p : ActivationInstance × ℕ => p.1.edges.filter fun e => e.u == p.2 || e.v == p.2)
      (encPair encActivationInstance encUnary) (encList encActivationEdge) := by
    have htest : ComputableInPolyTime
        (fun q : (ActivationInstance × ℕ) × ActivationEdge => q.2.u == q.1.2 || q.2.v == q.1.2)
        (encPair (encPair encActivationInstance encUnary) encActivationEdge) encBool := by
      have he := snd (encPair encActivationInstance encUnary) encActivationEdge
      have hv := (snd encActivationInstance encUnary).comp
        (fst (encPair encActivationInstance encUnary) encActivationEdge)
      exact bool_or' (unary_beq (encActivationEdge_u_polyTime he) hv)
        (unary_beq (encActivationEdge_v_polyTime he) hv)
    exact filterWith htest id'
      (encActivationInstance_edges_polyTime (fst encActivationInstance encUnary))
  have hmap : ComputableInPolyTime
      (fun p : ActivationInstance × ℕ =>
        (p.1.edges.filter fun e => e.u == p.2 || e.v == p.2).map fun e => e.costAt p.2)
      (encPair encActivationInstance encUnary) (encList encNat) := by
    have hf : ComputableInPolyTime (fun q : ℕ × ActivationEdge => q.2.costAt q.1)
        (encPair encUnary encActivationEdge) encNat :=
      computableInPolyTime_activationEdge_costAt.comp ((snd _ _).prod (fst _ _))
    exact mapWith hf (snd encActivationInstance encUnary) hfilt
  exact (ComputableInPolyTime.cons encNat).comp ((const 0).prod hmap)

/-- Polynomial-time certificate for `levelNodes`. -/
theorem computableInPolyTime_levelNodes :
    ComputableInPolyTime levelNodes encActivationInstance (encList (encPair encUnary encNat)) := by
  unfold levelNodes
  have hrange : ComputableInPolyTime (fun I : ActivationInstance => List.range I.numVerts)
      encActivationInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp (encActivationInstance_numVerts_polyTime id')
  have hbody : ComputableInPolyTime
      (fun p : ActivationInstance × ℕ => (levelsAt p.1 p.2).map fun l => (p.2, l))
      (encPair encActivationInstance encUnary) (encList (encPair encUnary encNat)) :=
    mapWith (id' (encIn := encPair encUnary encNat)) (snd _ _) computableInPolyTime_levelsAt
  exact flatMapWith hbody id' hrange

private theorem computableInPolyTime_levelsSrcEdges :
    ComputableInPolyTime levelsSrcEdges encActivationInstance (encList encWDigraphEdge) := by
  unfold levelsSrcEdges
  dsimp only
  let encNode := encPair encUnary encNat
  let encNodeIdx := encPair encNode encUnary
  have hK : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).length)
      encActivationInstance encUnary :=
    (ComputableInPolyTime.length encNode).comp computableInPolyTime_levelNodes
  have hsent : ComputableInPolyTime (fun I : ActivationInstance => I.edges.length)
      encActivationInstance encUnary :=
    (ComputableInPolyTime.length encActivationEdge).comp (encActivationInstance_edges_polyTime id')
  have hnz : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).zipIdx)
      encActivationInstance (encList encNodeIdx) :=
    (ComputableInPolyTime.zipIdx encNode).comp computableInPolyTime_levelNodes
  have hb : ComputableInPolyTime
      (fun q : ActivationInstance × ((ℕ × ℕ) × ℕ) =>
        if q.2.1.1 == q.1.s then
          [⟨(levelNodes q.1).length, q.2.2, q.2.1.2, q.1.edges.length⟩]
        else [])
      (encPair encActivationInstance encNodeIdx) (encList encWDigraphEdge) := by
    have h1 := fst encActivationInstance encNodeIdx
    have h2 := snd encActivationInstance encNodeIdx
    have hcond := unary_beq ((fst encUnary encNat).comp ((fst encNode encUnary).comp h2))
      (encActivationInstance_s_polyTime h1)
    have hedge := encWDigraphEdge_mk_polyTime (hK.comp h1) ((snd encNode encUnary).comp h2)
      ((snd encUnary encNat).comp ((fst encNode encUnary).comp h2)) (hsent.comp h1)
    exact ite' hcond (cons' hedge (const [])) (const [])
  exact flatMapWith hb id' hnz

private theorem computableInPolyTime_levelsDstEdges :
    ComputableInPolyTime levelsDstEdges encActivationInstance (encList encWDigraphEdge) := by
  unfold levelsDstEdges
  dsimp only
  let encNode := encPair encUnary encNat
  let encNodeIdx := encPair encNode encUnary
  have hK : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).length)
      encActivationInstance encUnary :=
    (ComputableInPolyTime.length encNode).comp computableInPolyTime_levelNodes
  have hsent : ComputableInPolyTime (fun I : ActivationInstance => I.edges.length)
      encActivationInstance encUnary :=
    (ComputableInPolyTime.length encActivationEdge).comp (encActivationInstance_edges_polyTime id')
  have hnz : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).zipIdx)
      encActivationInstance (encList encNodeIdx) :=
    (ComputableInPolyTime.zipIdx encNode).comp computableInPolyTime_levelNodes
  have hb : ComputableInPolyTime
      (fun q : ActivationInstance × ((ℕ × ℕ) × ℕ) =>
        if q.2.1.1 == q.1.t then
          [⟨q.2.2, (levelNodes q.1).length + 1, 0, q.1.edges.length⟩]
        else [])
      (encPair encActivationInstance encNodeIdx) (encList encWDigraphEdge) := by
    have h1 := fst encActivationInstance encNodeIdx
    have h2 := snd encActivationInstance encNodeIdx
    have hcond := unary_beq ((fst encUnary encNat).comp ((fst encNode encUnary).comp h2))
      (encActivationInstance_t_polyTime h1)
    have hK1 := unary_add.comp ((hK.comp h1).prod (const 1))
    have hedge := encWDigraphEdge_mk_polyTime ((snd encNode encUnary).comp h2) hK1
      (const 0) (hsent.comp h1)
    exact ite' hcond (cons' hedge (const [])) (const [])
  exact flatMapWith hb id' hnz

private theorem computableInPolyTime_levelsMidEdgeStep :
    ComputableInPolyTime
      (fun r : ((ActivationEdge × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
        levelsMidEdgeStep r.1.1 r.1.2 r.2)
      (encPair (encPair (encPair encActivationEdge encUnary)
        (encPair (encPair encUnary encNat) encUnary))
        (encPair (encPair encUnary encNat) encUnary))
      (encList encWDigraphEdge) := by
  unfold levelsMidEdgeStep
  dsimp only
  let encNode := encPair encUnary encNat
  let encNodeIdx := encPair encNode encUnary
  let encEP := encPair encActivationEdge encUnary
  let encR := encPair (encPair encEP encNodeIdx) encNodeIdx
  have hep : ComputableInPolyTime (fun r => r.1.1) encR encEP :=
    (fst encEP encNodeIdx).comp (fst _ _)
  have ha : ComputableInPolyTime (fun r => r.1.2) encR encNodeIdx :=
    (snd encEP encNodeIdx).comp (fst _ _)
  have hb : ComputableInPolyTime (fun r => r.2) encR encNodeIdx := snd _ _
  have he := (fst encActivationEdge encUnary).comp hep
  have heidx := (snd encActivationEdge encUnary).comp hep
  have hau := (fst encUnary encNat).comp ((fst encNode encUnary).comp ha)
  have hal := (snd encUnary encNat).comp ((fst encNode encUnary).comp ha)
  have haidx := (snd encNode encUnary).comp ha
  have hbu := (fst encUnary encNat).comp ((fst encNode encUnary).comp hb)
  have hbl := (snd encUnary encNat).comp ((fst encNode encUnary).comp hb)
  have hbidx := (snd encNode encUnary).comp hb
  have heu := encActivationEdge_u_polyTime he
  have hev := encActivationEdge_v_polyTime he
  have hecu := encActivationEdge_costU_polyTime he
  have hecv := encActivationEdge_costV_polyTime he
  have hc1 := bool_and' (bool_and' (bool_and' (unary_beq hau heu) (unary_beq hbu hev))
    (binary_le' hecu hal)) (binary_le' hecv hbl)
  have hc2 := bool_and' (bool_and' (bool_and' (unary_beq hau hev) (unary_beq hbu heu))
    (binary_le' hecv hal)) (binary_le' hecu hbl)
  have hedge := encWDigraphEdge_mk_polyTime haidx hbidx hbl heidx
  exact ite' (bool_or' hc1 hc2) (cons' hedge (const [])) (const [])

private theorem computableInPolyTime_levelsMidEdges :
    ComputableInPolyTime levelsMidEdges encActivationInstance (encList encWDigraphEdge) := by
  unfold levelsMidEdges
  let encNode := encPair encUnary encNat
  let encNodeIdx := encPair encNode encUnary
  let encEP := encPair encActivationEdge encUnary
  have hnz : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).zipIdx)
      encActivationInstance (encList encNodeIdx) :=
    (ComputableInPolyTime.zipIdx encNode).comp computableInPolyTime_levelNodes
  have hez : ComputableInPolyTime (fun I : ActivationInstance => I.edges.zipIdx)
      encActivationInstance (encList encEP) :=
    (ComputableInPolyTime.zipIdx encActivationEdge).comp (encActivationInstance_edges_polyTime id')
  have hmid1 : ComputableInPolyTime
      (fun q : (ActivationInstance × (ActivationEdge × ℕ)) × ((ℕ × ℕ) × ℕ) =>
        (levelNodes q.1.1).zipIdx.flatMap fun b => levelsMidEdgeStep q.1.2 q.2 b)
      (encPair (encPair encActivationInstance encEP) encNodeIdx) (encList encWDigraphEdge) := by
    have hpar : ComputableInPolyTime
        (fun q : (ActivationInstance × (ActivationEdge × ℕ)) × ((ℕ × ℕ) × ℕ) => (q.1.2, q.2))
        (encPair (encPair encActivationInstance encEP) encNodeIdx) (encPair encEP encNodeIdx) :=
      ((snd encActivationInstance encEP).comp (fst _ _)).prod (snd _ _)
    exact flatMapWith computableInPolyTime_levelsMidEdgeStep hpar
      (hnz.comp ((fst encActivationInstance encEP).comp (fst _ _)))
  have hmid2 : ComputableInPolyTime
      (fun q : ActivationInstance × (ActivationEdge × ℕ) =>
        (levelNodes q.1).zipIdx.flatMap fun a =>
          (levelNodes q.1).zipIdx.flatMap fun b => levelsMidEdgeStep q.2 a b)
      (encPair encActivationInstance encEP) (encList encWDigraphEdge) :=
    flatMapWith hmid1 id' (hnz.comp (fst encActivationInstance encEP))
  exact flatMapWith hmid2 id' hez

private theorem computableInPolyTime_levelsDigraph :
    ComputableInPolyTime levelsDigraph encActivationInstance encWDigraph := by
  unfold levelsDigraph
  have hK : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).length)
      encActivationInstance encUnary :=
    (ComputableInPolyTime.length (encPair encUnary encNat)).comp computableInPolyTime_levelNodes
  have hnv : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).length + 2)
      encActivationInstance encUnary := unary_add.comp (hK.prod (const 2))
  have hall := (ComputableInPolyTime.listAppend encWDigraphEdge).comp
    (((ComputableInPolyTime.listAppend encWDigraphEdge).comp
      (computableInPolyTime_levelsSrcEdges.prod computableInPolyTime_levelsDstEdges)).prod
        computableInPolyTime_levelsMidEdges)
  exact encWDigraph_mk_polyTime hnv hall

/-- Polynomial-time certificate for `solveActivationPath`. -/
theorem computableInPolyTime_solveActivationPath :
    ComputableInPolyTime solveActivationPath encActivationInstance encOptEdgeList := by
  unfold solveActivationPath
  have hD := computableInPolyTime_levelsDigraph
  have hK : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).length)
      encActivationInstance encUnary :=
    (ComputableInPolyTime.length (encPair encUnary encNat)).comp computableInPolyTime_levelNodes
  have hK1 : ComputableInPolyTime (fun I : ActivationInstance => (levelNodes I).length + 1)
      encActivationInstance encUnary := unary_add.comp (hK.prod (const 1))
  have hbf := computableInPolyTime_bfSolve.comp ((hD.prod hK).prod hK1)
  have hbody : ComputableInPolyTime
      (fun q : ActivationInstance × (ℕ × List ℕ) =>
        let D := levelsDigraph q.1
        let tags := q.2.2.reverse.map fun idx => (D.edges.getD idx defaultWEdge).tag
        q.1.normalizeEdges (tags.filter fun idx => decide (idx < q.1.edges.length)))
      (encPair encActivationInstance (encPair encNat encEdgeList)) encEdgeList := by
    let encQ := encPair encActivationInstance (encPair encNat encEdgeList)
    have hq1 := fst encActivationInstance (encPair encNat encEdgeList)
    have hq2 := snd encActivationInstance (encPair encNat encEdgeList)
    have hDq := hD.comp hq1
    have hfwd := (ComputableInPolyTime.listReverse encUnary).comp
      ((snd encNat encEdgeList).comp hq2)
    have htags : ComputableInPolyTime
        (fun q : ActivationInstance × (ℕ × List ℕ) =>
          q.2.2.reverse.map fun idx => ((levelsDigraph q.1).edges.getD idx defaultWEdge).tag)
        encQ encEdgeList := by
      have hf : ComputableInPolyTime
          (fun r : WDigraph × ℕ => (r.1.edges.getD r.2 defaultWEdge).tag)
          (encPair encWDigraph encUnary) encUnary :=
        encWDigraphEdge_tag_polyTime
          (listGetDWithInput (encWDigraph_edges_polyTime (fst _ _)) (snd _ _) defaultWEdge)
      exact mapWith hf hDq hfwd
    have hfilt : ComputableInPolyTime
        (fun q : ActivationInstance × (ℕ × List ℕ) =>
          (q.2.2.reverse.map fun idx =>
            ((levelsDigraph q.1).edges.getD idx defaultWEdge).tag).filter
            fun idx => decide (idx < q.1.edges.length))
        encQ encEdgeList := by
      have htest : ComputableInPolyTime
          (fun r : ActivationInstance × ℕ => decide (r.2 < r.1.edges.length))
          (encPair encActivationInstance encUnary) encBool :=
        unary_lt' (snd _ _)
          ((ComputableInPolyTime.length encActivationEdge).comp
            (encActivationInstance_edges_polyTime (fst _ _)))
      exact filterWith htest hq1 htags
    exact computableInPolyTime_normalizeEdges.comp (hq1.prod hfilt)
  exact optionMapWithInput hbf hbody

end Papers.arxiv_2307_12646
