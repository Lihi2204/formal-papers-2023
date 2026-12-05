module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aljoscha Meyer, "Better Prefix
   Authentication", arXiv:2308.15058, https://arxiv.org/abs/2308.15058. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.PNat.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Linking Schemes, Hash-Labeled DAGs, and Antimonotone Graphs

This module formalizes the foundational definitions and general results of Section 3 of
Aljoscha Meyer, *Better Prefix Authentication* (`arXiv:2308.15058`, `main.tex:448-492`), together
with the general antimonotone shortest-path and jump-edge-closure machinery used in Sections 4–5
(`main.tex:521, 541, 578, 626`).

## Main definitions

* `Papers.arxiv_2308_15058.IsAcyclic`: acyclicity of a `Digraph`.
* `Papers.arxiv_2308_15058.IsShortestDipath`: minimum-length directed path (`Digraph.IsDipath`).
* `Papers.arxiv_2308_15058.outNeighborhood` and `outNeighborhoodFinset`: external
  out-neighborhood `N⁺(S)` of a vertex set `S`.
* `Papers.arxiv_2308_15058.LinkingScheme`: linking scheme (`main.tex:458`).
* `Papers.arxiv_2308_15058.IsHashLabeling`: hash-labeled DAG (`main.tex:456`).
* `Papers.arxiv_2308_15058.IsCertificatePool`: valid certificate pool (`main.tex:478`).
* `Papers.arxiv_2308_15058.linearLinkingScheme`: the linear linking scheme (`main.tex:458`,
  Figure 1, Table 2).
* `Papers.arxiv_2308_15058.AntimonotoneGraph`: non-crossing antimonotone binary linking graph
  on `ℕ+`, with greedy shortest-path construction `AntimonotoneGraph.greedyPath`.

## Main results

* `hashLabeling_eq_of_eq_on_outNeighborhood`: labels on `N⁺(S)` uniquely determine labels on `S`
  (`main.tex:463, 476`).
* `prefix_authenticated_of_injective_hash`: collision-resistant hash labels at `digestVertex t`
  authenticate the entire prefix `1, …, t` (`main.tex:474`).
* `linearPool_isCertificatePool` and `linearPositionalCert_card`: certificate pool validity and
  positional certificate size `n` for the linear linking scheme (Table 2).
* `AntimonotoneGraph.greedyPath_isShortestDipath` and `isShortestDipath_eq_greedyPath`: unique
  greedy shortest paths in any non-crossing antimonotone graph.
* `AntimonotoneGraph.jump_mem_threeSegmentPool`: jump-edge closure on certificate pools
  (`main.tex:541`).
* `AntimonotoneGraph.greedyPath_subset_pool_union`: same-generation shortest paths are contained
  in the union of two certificate pools (`main.tex:521, 578, 626`).
-/

public section

namespace Papers.arxiv_2308_15058

private theorem pnat_sub_one_val {u : ℕ+} (hu : 1 < u) : ((u - 1 : ℕ+) : ℕ) = (u : ℕ) - 1 := by
  rw [PNat.sub_coe]
  simp only [hu, ↓reduceIte, PNat.one_coe]

/-! ### Digraph acyclicity, shortest paths, and out-neighborhoods -/

/-- A directed graph `G` is acyclic if no vertex can reach itself by a nonempty directed walk. -/
@[expose] def IsAcyclic {V : Type*} (G : Digraph V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen G.Adj v v

/-- Any digraph admitting a measure `μ : V → ℕ` that strictly decreases along every edge is
acyclic. -/
theorem isAcyclic_of_measure {V : Type*} {G : Digraph V} (μ : V → ℕ)
    (hμ : ∀ u v, G.Adj u v → μ v < μ u) : IsAcyclic G := by
  intro v hvv
  have hlt : ∀ a b, Relation.TransGen G.Adj a b → μ b < μ a := by
    intro a b hab
    induction hab with
    | single h => exact hμ _ _ h
    | tail _ hbc ih => exact lt_trans (hμ _ _ hbc) ih
  exact lt_irrefl (μ v) (hlt v v hvv)

/-- A single vertex forms a trivial directed path from itself to itself. -/
theorem isDipath_singleton {V : Type*} (G : Digraph V) (v : V) : G.IsDipath v v [v] := by
  refine ⟨List.nodup_singleton v, rfl, rfl, List.isChain_singleton v⟩

/-- Prepending an adjacent fresh vertex `u` to a directed `v`–`t` path yields a directed `u`–`t`
path. -/
theorem isDipath_cons {V : Type*} {G : Digraph V} {u v t : V} {p : List V}
    (huv : G.Adj u v) (hp : G.IsDipath v t p) (hu : u ∉ p) : G.IsDipath u t (u :: p) := by
  rcases hp with ⟨hnodup, hhead, hlast, hchain⟩
  cases p with
  | nil => simp at hhead
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    refine ⟨List.nodup_cons.mpr ⟨hu, hnodup⟩, rfl, ?_, List.isChain_cons_cons.mpr ⟨huv, hchain⟩⟩
    simpa using hlast

/-- Every directed path is nonempty. -/
theorem isDipath_ne_nil {V : Type*} {G : Digraph V} {s t : V} {p : List V}
    (hp : G.IsDipath s t p) : p ≠ [] := by
  intro h
  have := hp.2.1
  simp [h] at this

/-- The start vertex of a directed path belongs to the path. -/
theorem isDipath_head_mem {V : Type*} {G : Digraph V} {s t : V} {p : List V}
    (hp : G.IsDipath s t p) : s ∈ p :=
  List.mem_of_head? hp.2.1

/-- The end vertex of a directed path belongs to the path. -/
theorem isDipath_last_mem {V : Type*} {G : Digraph V} {s t : V} {p : List V}
    (hp : G.IsDipath s t p) : t ∈ p :=
  List.mem_of_getLast? hp.2.2.1

/-- If `u :: v :: rest` is a directed `s`–`t` path, then `s = u`, `G.Adj u v`, and `v :: rest` is
a directed `v`–`t` path. -/
theorem isDipath_cons_cons_iff {V : Type*} {G : Digraph V} {s t u v : V} {rest : List V} :
    G.IsDipath s t (u :: v :: rest) ↔
      s = u ∧ u ∉ v :: rest ∧ G.Adj u v ∧ G.IsDipath v t (v :: rest) := by
  constructor
  · rintro ⟨hnodup, hhead, hlast, hchain⟩
    simp only [List.head?_cons, Option.some.injEq] at hhead
    rw [List.nodup_cons] at hnodup
    rw [List.isChain_cons_cons] at hchain
    refine ⟨hhead.symm, hnodup.1, hchain.1, hnodup.2, rfl, ?_, hchain.2⟩
    simpa using hlast
  · rintro ⟨rfl, hu, huv, hv⟩
    exact isDipath_cons huv hv hu

/-- In a digraph with a strictly decreasing measure `μ : V → ℕ`, every `G.Adj`-chain starting at
`s` and ending at `t` is automatically duplicate-free, hence a `Digraph.IsDipath`. -/
theorem isDipath_of_chain_measure {V : Type*} {G : Digraph V} (μ : V → ℕ)
    (hμ : ∀ u v, G.Adj u v → μ v < μ u) {s t : V} {p : List V}
    (hhead : p.head? = some s) (hlast : p.getLast? = some t) (hchain : p.IsChain G.Adj) :
    G.IsDipath s t p := by
  refine ⟨?_, hhead, hlast, hchain⟩
  have hlt : p.IsChain (fun a b ↦ μ b < μ a) := hchain.imp hμ
  have hpw : p.Pairwise (fun a b ↦ μ b < μ a) := hlt.pairwise
  exact hpw.imp (fun h heq ↦ by rw [heq] at h; exact lt_irrefl _ h)

/-- A directed path in `G` yields reflexive-transitive reachability from its start to its end. -/
theorem reflTransGen_of_isDipath {V : Type*} {G : Digraph V} {s t : V} {p : List V}
    (hp : G.IsDipath s t p) : Relation.ReflTransGen G.Adj s t := by
  have hne := isDipath_ne_nil hp
  have h := List.relationReflTransGen_of_exists_isChain p hp.2.2.2 hne
  have hs : p.head hne = s := by
    have h1 := hp.2.1
    rw [List.head?_eq_some_head hne] at h1
    exact Option.some.inj h1
  have ht : p.getLast hne = t := by
    have h2 := hp.2.2.1
    rw [List.getLast?_eq_some_getLast hne] at h2
    exact Option.some.inj h2
  rwa [hs, ht] at h

/-- A directed path with `s ≠ t` yields transitive reachability from `s` to `t`. -/
theorem transGen_of_isDipath_of_ne {V : Type*} {G : Digraph V} {s t : V} {p : List V}
    (hp : G.IsDipath s t p) (hne : s ≠ t) : Relation.TransGen G.Adj s t :=
  (Relation.reflTransGen_iff_eq_or_transGen.mp (reflTransGen_of_isDipath hp)).resolve_left hne.symm

/-- Concatenating two directed paths `p` (from `s` to `m`) and `q` (from `m` to `t`) in a digraph
with a strictly decreasing measure produces a directed path from `s` to `t`. -/
theorem isDipath_append_tail_of_measure {V : Type*} {G : Digraph V} (μ : V → ℕ)
    (hμ : ∀ u v, G.Adj u v → μ v < μ u) {s m t : V} {p q : List V}
    (hp : G.IsDipath s m p) (hq : G.IsDipath m t q) :
    G.IsDipath s t (p ++ q.tail) := by
  cases q with
  | nil => exact absurd rfl (isDipath_ne_nil hq)
  | cons x xs =>
    have hx : x = m := Option.some.inj hq.2.1
    subst x
    apply isDipath_of_chain_measure μ hμ
    · rw [List.head?_append_of_ne_nil _ (isDipath_ne_nil hp)]
      exact hp.2.1
    · cases xs with
      | nil =>
        have hm : m = t := Option.some.inj hq.2.2.1
        subst hm
        simpa using hp.2.2.1
      | cons y ys =>
        rw [List.tail_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y ys)]
        have h2 := hq.2.2.1
        simpa using h2
    · rw [List.tail_cons]
      cases xs with
      | nil => simpa using hp.2.2.2
      | cons y ys =>
        have hch := hq.2.2.2
        rw [List.isChain_cons_cons] at hch
        rw [List.isChain_append]
        refine ⟨hp.2.2.2, hch.2, ?_⟩
        intro a ha b hb
        have ham : a = m := Option.some.inj ((Option.mem_def.mp ha).symm.trans hp.2.2.1)
        have hby : b = y := Option.some.inj (Option.mem_def.mp hb).symm
        rw [ham, hby]
        exact hch.1

/-- `p` is a shortest directed `s`–`t` path in `G` if it is a directed `s`–`t` path of minimum
vertex count among all directed `s`–`t` paths. -/
@[expose] def IsShortestDipath {V : Type*} (G : Digraph V) (s t : V) (p : List V) : Prop :=
  G.IsDipath s t p ∧ ∀ q, G.IsDipath s t q → p.length ≤ q.length

/-- The external out-neighborhood `N⁺_G(S)` of a vertex set `S` in `G`: all vertices outside `S`
having an incoming edge from some vertex of `S` (`main.tex:145, 463, 478, 537`). -/
@[expose] def outNeighborhood {V : Type*} (G : Digraph V) (S : Set V) : Set V :=
  {w | w ∉ S ∧ ∃ u ∈ S, G.Adj u w}

/-- Membership characterization for `outNeighborhood`. -/
theorem mem_outNeighborhood {V : Type*} {G : Digraph V} {S : Set V} {w : V} :
    w ∈ outNeighborhood G S ↔ w ∉ S ∧ ∃ u ∈ S, G.Adj u w :=
  Iff.rfl

/-- Computable finite external out-neighborhood of a `Finset` `S` given a finite out-neighbor
function `out : V → Finset V`. -/
def outNeighborhoodFinset {V : Type*} [DecidableEq V] (out : V → Finset V) (S : Finset V) :
    Finset V :=
  S.biUnion out \ S

/-- Membership characterization for `outNeighborhoodFinset`. -/
theorem mem_outNeighborhoodFinset {V : Type*} [DecidableEq V] {out : V → Finset V}
    {S : Finset V} {w : V} :
    w ∈ outNeighborhoodFinset out S ↔ w ∉ S ∧ ∃ u ∈ S, w ∈ out u := by
  simp only [outNeighborhoodFinset, Finset.mem_sdiff, Finset.mem_biUnion, and_comm]

/-- When `out u` enumerates the exact out-neighbors of `u` in `G`, `outNeighborhoodFinset out S`
coerces to `outNeighborhood G S`. -/
theorem coe_outNeighborhoodFinset {V : Type*} [DecidableEq V] {G : Digraph V}
    {out : V → Finset V} (hout : ∀ u w, G.Adj u w ↔ w ∈ out u) (S : Finset V) :
    (outNeighborhoodFinset out S : Set V) = outNeighborhood G (S : Set V) := by
  ext w
  simp only [Finset.mem_coe, mem_outNeighborhoodFinset, mem_outNeighborhood, hout]

/-! ### Linking schemes, hash-labeled DAGs, and certificate pools -/

/-- A linking scheme (`main.tex:458`): an acyclic directed graph whose sinks are precisely `ℕ+`,
where every sink `n` has a unique parent `digestVertex n`, and every `digestVertex (n + 1)` has a
directed path to `digestVertex n`. -/
structure LinkingScheme (V : Type*) where
  /-- The underlying directed graph. -/
  graph : Digraph V
  /-- The underlying graph is acyclic. -/
  acyclic : IsAcyclic graph
  /-- Embedding of positive natural numbers `ℕ+` as the sinks of `graph`. -/
  sink : ℕ+ ↪ V
  /-- Sinks have no outgoing edges. -/
  sink_no_out : ∀ n : ℕ+, ∀ w : V, ¬ graph.Adj (sink n) w
  /-- Every non-sink vertex has at least one outgoing edge (so `sink` enumerates all sinks). -/
  nonSink_has_out : ∀ v : V, (∀ n : ℕ+, v ≠ sink n) → ∃ w : V, graph.Adj v w
  /-- The unique parent vertex `digest_vertex(n)` of sink `n`. -/
  digestVertex : ℕ+ → V
  /-- Every sink `n` has `digestVertex n` as its unique in-neighbor. -/
  adj_sink_iff : ∀ (u : V) (n : ℕ+), graph.Adj u (sink n) ↔ u = digestVertex n
  /-- For every `n ≥ 1`, there is a directed path from `digestVertex (n + 1)` to
  `digestVertex n`. -/
  step_reachable : ∀ n : ℕ+, ∃ p, graph.IsDipath (digestVertex (n + 1)) (digestVertex n) p

/-- Every `digestVertex n` is adjacent to `sink n`. -/
theorem LinkingScheme.digestVertex_adj_sink {V : Type*} (L : LinkingScheme V) (n : ℕ+) :
    L.graph.Adj (L.digestVertex n) (L.sink n) :=
  (L.adj_sink_iff (L.digestVertex n) n).mpr rfl

/-- No digest vertex is a sink. -/
theorem LinkingScheme.digestVertex_ne_sink {V : Type*} (L : LinkingScheme V) (n m : ℕ+) :
    L.digestVertex n ≠ L.sink m := by
  intro h
  exact L.sink_no_out m (L.sink n) (h ▸ L.digestVertex_adj_sink n)

/-- For all `s ≤ t`, `digestVertex s` is reachable from `digestVertex t` (`main.tex:474`). -/
theorem LinkingScheme.digestVertex_reachable_of_le {V : Type*} (L : LinkingScheme V)
    {s t : ℕ+} (hst : s ≤ t) :
    Relation.ReflTransGen L.graph.Adj (L.digestVertex t) (L.digestVertex s) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (t : ℕ) = (s : ℕ) + k := Nat.exists_eq_add_of_le hst
  induction k generalizing t with
  | zero =>
    have heq : t = s := PNat.eq (by omega)
    subst heq
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    have hpos : 0 < (s : ℕ) + k := by positivity
    let t' : ℕ+ := ⟨(s : ℕ) + k, hpos⟩
    have ht : t = t' + 1 := PNat.eq (by
      rw [PNat.add_coe, PNat.one_coe]
      change (t : ℕ) = ((s : ℕ) + k) + 1
      omega)
    have hst' : s ≤ t' := by
      change (s : ℕ) ≤ (s : ℕ) + k
      omega
    obtain ⟨p, hp⟩ := L.step_reachable t'
    rw [ht]
    exact Relation.ReflTransGen.trans (reflTransGen_of_isDipath hp) (ih hst' rfl)

/-- For all `s ≤ t`, sink `s` is strictly reachable from `digestVertex t`, so the `s`-th sequence
item influences the hash at `digestVertex t` (`main.tex:474`). -/
theorem LinkingScheme.sink_reachable_of_le {V : Type*} (L : LinkingScheme V)
    {s t : ℕ+} (hst : s ≤ t) :
    Relation.TransGen L.graph.Adj (L.digestVertex t) (L.sink s) :=
  Relation.TransGen.tail' (L.digestVertex_reachable_of_le hst) (L.digestVertex_adj_sink s)

/-- A certificate pool mapping `pool : ℕ+ → Set V` for a linking scheme `L` (`main.tex:478`): for
all `s < t`, there exists a shortest directed path from `digestVertex t` to `digestVertex s`
contained in `pool s ∪ pool t`. -/
@[expose] def IsCertificatePool {V : Type*} (L : LinkingScheme V) (pool : ℕ+ → Set V) : Prop :=
  ∀ s t : ℕ+, s < t →
    ∃ p, IsShortestDipath L.graph (L.digestVertex t) (L.digestVertex s) p ∧
      ∀ v ∈ p, v ∈ pool s ∪ pool t

/-- A valid hash-labeling of a linking scheme `L` (`main.tex:456`): each sink `n` receives label
`sinkLbl n`, and each non-sink vertex `v` is labeled with `hash` applied to the list of labels of
its out-neighbors `outList v`. -/
@[expose] def IsHashLabeling {V H : Type*} (L : LinkingScheme V) (outList : V → List V)
    (hash : List H → H) (sinkLbl : ℕ+ → H) (lbl : V → H) : Prop :=
  (∀ n : ℕ+, lbl (L.sink n) = sinkLbl n) ∧
  (∀ v : V, (∀ n : ℕ+, v ≠ L.sink n) → lbl v = hash ((outList v).map lbl))

/-- Label-determination theorem (`main.tex:463, 476`): in a linking scheme with a strictly
decreasing measure `μ : V → ℕ`, for any sink-free set `S` of vertices (such as a path between two
digest vertices or a certificate pool), the labels of the external out-neighborhood `N⁺(S)`
uniquely determine the label of every vertex in `S`. -/
theorem hashLabeling_eq_of_eq_on_outNeighborhood {V H : Type*} (L : LinkingScheme V)
    (outList : V → List V) (hout : ∀ u w, L.graph.Adj u w ↔ w ∈ outList u)
    (μ : V → ℕ) (hμ : ∀ u w, L.graph.Adj u w → μ w < μ u)
    (hash : List H → H) {sinkLbl₁ sinkLbl₂ : ℕ+ → H} {lbl₁ lbl₂ : V → H}
    (hl₁ : IsHashLabeling L outList hash sinkLbl₁ lbl₁)
    (hl₂ : IsHashLabeling L outList hash sinkLbl₂ lbl₂)
    {S : Set V} (hS : ∀ n : ℕ+, L.sink n ∉ S)
    (hagree : ∀ w ∈ outNeighborhood L.graph S, lbl₁ w = lbl₂ w) :
    ∀ v ∈ S, lbl₁ v = lbl₂ v := by
  intro v hv
  induction hmv : μ v using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    have hns : ∀ n : ℕ+, v ≠ L.sink n := fun n heq ↦ hS n (heq ▸ hv)
    rw [hl₁.2 v hns, hl₂.2 v hns]
    congr 1
    apply List.map_congr_left
    intro w hw
    have hadj : L.graph.Adj v w := (hout v w).mpr hw
    by_cases hwS : w ∈ S
    · exact ih (μ w) (hmv ▸ hμ v w hadj) w hwS rfl
    · exact hagree w ⟨hwS, v, hv, hadj⟩

/-- Prefix authentication soundness (`main.tex:474-476`): if `hash` is collision-resistant
(injective), then two hash-labelings that agree on `digestVertex t` must agree on the sink labels
for every prefix position `s ≤ t`. -/
theorem prefix_authenticated_of_injective_hash {V H : Type*} (L : LinkingScheme V)
    (outList : V → List V) (hout : ∀ u w, L.graph.Adj u w ↔ w ∈ outList u)
    (hash : List H → H) (hinj : Function.Injective hash)
    {sinkLbl₁ sinkLbl₂ : ℕ+ → H} {lbl₁ lbl₂ : V → H}
    (hl₁ : IsHashLabeling L outList hash sinkLbl₁ lbl₁)
    (hl₂ : IsHashLabeling L outList hash sinkLbl₂ lbl₂)
    {t : ℕ+} (hdig : lbl₁ (L.digestVertex t) = lbl₂ (L.digestVertex t)) :
    ∀ s : ℕ+, s ≤ t → sinkLbl₁ s = sinkLbl₂ s := by
  have hstep : ∀ a b, L.graph.Adj a b → lbl₁ a = lbl₂ a → lbl₁ b = lbl₂ b := by
    intro a b hab ha
    have hns : ∀ n : ℕ+, a ≠ L.sink n := fun n heq ↦ L.sink_no_out n b (heq ▸ hab)
    rw [hl₁.2 a hns, hl₂.2 a hns] at ha
    have hmap := hinj ha
    have hmem : b ∈ outList a := (hout a b).mp hab
    exact List.map_eq_map_iff.mp hmap b hmem
  have hprop : ∀ a b, Relation.TransGen L.graph.Adj a b → lbl₁ a = lbl₂ a → lbl₁ b = lbl₂ b := by
    intro a b hab
    induction hab with
    | single h => exact hstep _ _ h
    | tail _ hbc ih => exact fun ha ↦ hstep _ _ hbc (ih ha)
  intro s hst
  have heq := hprop _ _ (L.sink_reachable_of_le hst) hdig
  rwa [hl₁.1 s, hl₂.1 s] at heq

/-- Existence of a valid hash labeling (`main.tex:456`): any linking scheme equipped with a
strictly decreasing measure `μ : V → ℕ` and an out-neighbor enumeration admits a valid hash
labeling for arbitrary hash function `hash` and sink labels `sinkLbl`. -/
theorem exists_hashLabeling_of_measure {V H : Type*} (L : LinkingScheme V)
    (outList : V → List V) (hout : ∀ u w, L.graph.Adj u w ↔ w ∈ outList u)
    (μ : V → ℕ) (hμ : ∀ u w, L.graph.Adj u w → μ w < μ u)
    (hash : List H → H) (sinkLbl : ℕ+ → H) :
    ∃ lbl : V → H, IsHashLabeling L outList hash sinkLbl lbl := by
  classical
  let F : ∀ v : V, (∀ w : V, InvImage (· < ·) μ w v → H) → H := fun v rec ↦
    if h : ∃ n : ℕ+, v = L.sink n then
      sinkLbl h.choose
    else
      hash ((outList v).pmap (fun w hw ↦ rec w (hμ v w ((hout v w).mpr hw))) (fun _ h ↦ h))
  let lbl : V → H := WellFounded.fix (InvImage.wf μ Nat.lt_wfRel.wf) F
  refine ⟨lbl, fun n ↦ ?_, fun v hv ↦ ?_⟩
  · have hfix := WellFounded.fix_eq (InvImage.wf μ Nat.lt_wfRel.wf) F (L.sink n)
    change WellFounded.fix (InvImage.wf μ Nat.lt_wfRel.wf) F (L.sink n) = sinkLbl n
    rw [hfix]
    have hex : ∃ m : ℕ+, L.sink n = L.sink m := ⟨n, rfl⟩
    simp only [F, hex, ↓reduceDIte]
    exact congrArg sinkLbl (L.sink.injective hex.choose_spec).symm
  · have hfix := WellFounded.fix_eq (InvImage.wf μ Nat.lt_wfRel.wf) F v
    change WellFounded.fix (InvImage.wf μ Nat.lt_wfRel.wf) F v = hash ((outList v).map lbl)
    rw [hfix]
    have hnex : ¬ ∃ n : ℕ+, v = L.sink n := fun ⟨n, hn⟩ ↦ hv n hn
    simp only [F, hnex, ↓reduceDIte]
    congr 1
    exact List.pmap_eq_map (p := fun w ↦ w ∈ outList v) (f := lbl) _

/-! ### The linear linking scheme (Section 3, Figure 1, Table 2) -/

/-- Vertices of the linear linking scheme (`main.tex:458`, Figure 1): internal vertices `Sum.inl n`
(`p_n`) and sinks `Sum.inr n` (`n`), for `n ∈ ℕ+`. -/
public abbrev LinearVertex : Type := ℕ+ ⊕ ℕ+

/-- Edge relation of the linear linking scheme: `p_n → n` for all `n ≥ 1`, and `p_{n+1} → p_n` for
all `n ≥ 1`. -/
def linearDigraph : Digraph LinearVertex where
  Adj u v :=
    match u with
    | Sum.inl n => v = Sum.inr n ∨ (1 < n ∧ v = Sum.inl (n - 1))
    | Sum.inr _ => False

/-- Strictly decreasing measure on `LinearVertex` proving acyclicity of `linearDigraph`. -/
private def linearMeasure : LinearVertex → ℕ
  | Sum.inl n => n.val
  | Sum.inr _ => 0

private theorem linearMeasure_lt {u v : LinearVertex} (h : linearDigraph.Adj u v) :
    linearMeasure v < linearMeasure u := by
  cases u with
  | inr _ => exact False.elim h
  | inl n =>
    rcases h with rfl | ⟨hn, rfl⟩
    · exact n.pos
    · simp only [linearMeasure, pnat_sub_one_val hn]
      have h1 : (1 : ℕ) < n.val := hn
      omega

/-- The linear linking scheme (`main.tex:458`, Figure 1). -/
def linearLinkingScheme : LinkingScheme LinearVertex where
  graph := linearDigraph
  acyclic := isAcyclic_of_measure linearMeasure (fun _ _ h ↦ linearMeasure_lt h)
  sink := ⟨Sum.inr, Sum.inr_injective⟩
  sink_no_out _ _ h := h
  nonSink_has_out v hv := by
    cases v with
    | inl n => exact ⟨Sum.inr n, Or.inl rfl⟩
    | inr n => exact absurd rfl (hv n)
  digestVertex n := Sum.inl n
  adj_sink_iff u n := by
    cases u with
    | inr m => simp [linearDigraph]
    | inl m =>
      simp only [linearDigraph, Function.Embedding.coeFn_mk, Sum.inr.injEq, reduceCtorEq,
        and_false, or_false, Sum.inl.injEq]
      exact eq_comm
  step_reachable n := by
    refine ⟨[Sum.inl (n + 1), Sum.inl n], ?_⟩
    refine isDipath_cons ?_ (isDipath_singleton linearDigraph (Sum.inl n)) ?_
    · right
      refine ⟨PNat.lt_add_left 1 n, ?_⟩
      congr 1
      exact (@PNat.add_sub n 1).symm
    · simp only [List.mem_singleton, Sum.inl.injEq]
      exact ne_of_gt (PNat.lt_add_right n 1)

/-- Explicit finite out-neighbor set of a vertex in `linearDigraph`. -/
def linearOut : LinearVertex → Finset LinearVertex
  | Sum.inl n => if 1 < n then {Sum.inr n, Sum.inl (n - 1)} else {Sum.inr n}
  | Sum.inr _ => ∅

/-- `linearOut` enumerates the exact out-neighbors in `linearDigraph`. -/
theorem linearDigraph_adj_iff_mem_out (u w : LinearVertex) :
    linearDigraph.Adj u w ↔ w ∈ linearOut u := by
  cases u with
  | inr _ => simp [linearDigraph, linearOut]
  | inl n =>
    by_cases hn : 1 < n <;> simp [linearDigraph, linearOut, hn]

/-- Auxiliary descending path `[p_{s+k}, p_{s+k-1}, …, p_s]` in `linearDigraph`. -/
private def linearPathAux : ℕ → ℕ+ → List LinearVertex
  | 0, s => [Sum.inl s]
  | k + 1, s => Sum.inl ⟨s.val + (k + 1), by positivity⟩ :: linearPathAux k s

/-- The downward chain `[p_t, p_{t-1}, …, p_s]` in the linear linking scheme. -/
def linearPath (t s : ℕ+) : List LinearVertex :=
  linearPathAux (t.val - s.val) s

private theorem linearPathAux_length (k : ℕ) (s : ℕ+) :
    (linearPathAux k s).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [linearPathAux, ih]

private theorem linearPathAux_isDipath (k : ℕ) (s : ℕ+) :
    linearDigraph.IsDipath (Sum.inl ⟨s.val + k, by positivity⟩) (Sum.inl s)
      (linearPathAux k s) := by
  induction k with
  | zero =>
    have heq : (⟨s.val + 0, by positivity⟩ : ℕ+) = s := PNat.eq (by simp)
    rw [heq]
    exact isDipath_singleton linearDigraph (Sum.inl s)
  | succ k ih =>
    simp only [linearPathAux]
    let top : ℕ+ := ⟨s.val + (k + 1), by positivity⟩
    let prev : ℕ+ := ⟨s.val + k, by positivity⟩
    have h1 : 1 < top := by
      change 1 < s.val + (k + 1)
      have := s.pos
      omega
    have hsub : top - 1 = prev := PNat.eq (by
      rw [pnat_sub_one_val h1]
      change s.val + (k + 1) - 1 = s.val + k
      omega)
    have hadj : linearDigraph.Adj (Sum.inl top) (Sum.inl prev) := Or.inr ⟨h1, by rw [hsub]⟩
    refine isDipath_cons hadj ih ?_
    intro hmem
    have hle : ∀ (j : ℕ) (v : LinearVertex), v ∈ linearPathAux j s →
        linearMeasure v ≤ s.val + j := by
      intro j
      induction j with
      | zero =>
        intro v hv
        simp only [linearPathAux, List.mem_singleton] at hv
        rw [hv]
        simp [linearMeasure]
      | succ j ihj =>
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · simp [linearMeasure]
        · exact le_trans (ihj v hv') (by omega)
    have hbound := hle k (Sum.inl top) hmem
    simp only [linearMeasure, top, PNat.mk_coe] at hbound
    omega

private theorem linearPath_isDipath {s t : ℕ+} (hst : s ≤ t) :
    linearDigraph.IsDipath (Sum.inl t) (Sum.inl s) (linearPath t s) := by
  have heq : (⟨s.val + (t.val - s.val), by positivity⟩ : ℕ+) = t :=
    PNat.eq (Nat.add_sub_of_le hst)
  simpa [linearPath, heq] using linearPathAux_isDipath (t.val - s.val) s

/-- Certificate pool for the linear linking scheme: `{p_1, …, p_n}` (Table 2). -/
def linearPoolFinset (n : ℕ+) : Finset LinearVertex :=
  (Finset.range n.val).image (fun i ↦ Sum.inl ⟨i + 1, Nat.succ_pos i⟩)

private theorem mem_linearPoolFinset_iff {n : ℕ+} {v : LinearVertex} :
    v ∈ linearPoolFinset n ↔ ∃ m : ℕ+, v = Sum.inl m ∧ m ≤ n := by
  simp only [linearPoolFinset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i + 1, Nat.succ_pos i⟩, rfl, by change i + 1 ≤ n.val; omega⟩
  · rintro ⟨m, rfl, hmn⟩
    refine ⟨m.val - 1, by have := m.pos; have : m.val ≤ n.val := hmn; omega, ?_⟩
    congr 1
    exact PNat.eq (by have := m.pos; change m.val - 1 + 1 = m.val; omega)

/-- Any directed path between internal vertices in `linearDigraph` only visits internal vertices
in `[s, t]`. -/
private theorem linearDigraph_dipath_mem_inl {s t : ℕ+} {p : List LinearVertex}
    (hp : linearDigraph.IsDipath (Sum.inl t) (Sum.inl s) p) :
    ∀ v ∈ p, ∃ m : ℕ+, v = Sum.inl m ∧ s ≤ m ∧ m ≤ t := by
  induction p generalizing t with
  | nil => exact absurd rfl (isDipath_ne_nil hp)
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hxt : x = Sum.inl t := Option.some.inj hp.2.1
      have hxs : x = Sum.inl s := Option.some.inj hp.2.2.1
      have hts : t = s := Sum.inl.inj (hxt.symm.trans hxs)
      intro v hv
      simp only [List.mem_singleton] at hv
      exact ⟨t, hv.trans hxt, le_of_eq hts.symm, le_refl t⟩
    | cons y ys =>
      rw [isDipath_cons_cons_iff] at hp
      rcases hp with ⟨hx, _, hxy, hrest⟩
      subst hx
      rcases hxy with rfl | ⟨ht1, rfl⟩
      · cases ys with
        | nil =>
          have := Option.some.inj hrest.2.2.1
          simp at this
        | cons z zs =>
          rw [isDipath_cons_cons_iff] at hrest
          exact False.elim hrest.2.2.1
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · have hst : s ≤ t - 1 := by
            obtain ⟨m, hm, hsm, _⟩ := ih hrest (Sum.inl (t - 1)) (isDipath_head_mem hrest)
            have := Sum.inl.inj hm
            subst this
            exact hsm
          exact ⟨t, rfl, le_trans hst (PNat.sub_le t 1), le_refl t⟩
        · obtain ⟨m, hm, hsm, hmt1⟩ := ih hrest v hv'
          exact ⟨m, hm, hsm, le_trans hmt1 (PNat.sub_le t 1)⟩

/-- In the linear linking scheme, `[p_t, …, p_s]` is the unique shortest directed path from
`p_t` to `p_s`. -/
theorem linearPath_isShortestDipath {s t : ℕ+} (hst : s ≤ t) :
    IsShortestDipath linearDigraph (Sum.inl t) (Sum.inl s) (linearPath t s) := by
  refine ⟨linearPath_isDipath hst, ?_⟩
  intro q hq
  have hstep : ∀ (a b : ℕ+) (r : List LinearVertex),
      linearDigraph.IsDipath (Sum.inl a) (Sum.inl b) r → a.val - b.val + 1 ≤ r.length := by
    intro a b r hr
    induction r generalizing a with
    | nil => exact absurd rfl (isDipath_ne_nil hr)
    | cons x xs ih =>
      cases xs with
      | nil =>
        have h1 : x = Sum.inl a := Option.some.inj hr.2.1
        have h2 : x = Sum.inl b := Option.some.inj hr.2.2.1
        have hab : a = b := Sum.inl.inj (h1.symm.trans h2)
        subst hab
        simp
      | cons y ys =>
        rw [isDipath_cons_cons_iff] at hr
        rcases hr with ⟨hx, _, hxy, hrest⟩
        subst hx
        rcases hxy with rfl | ⟨ha1, rfl⟩
        · cases ys with
          | nil =>
            have := Option.some.inj hrest.2.2.1
            simp at this
          | cons z zs =>
            rw [isDipath_cons_cons_iff] at hrest
            exact False.elim hrest.2.2.1
        · have hsub := ih (a - 1) hrest
          have hval := pnat_sub_one_val ha1
          simp only [List.length_cons] at hsub ⊢
          omega
  rw [linearPath, linearPathAux_length]
  exact hstep t s q hq

/-- `linearPoolFinset` is a valid certificate pool for `linearLinkingScheme` (`main.tex:478`). -/
theorem linearPool_isCertificatePool :
    IsCertificatePool linearLinkingScheme (fun n ↦ (linearPoolFinset n : Set LinearVertex)) := by
  intro s t hst
  refine ⟨linearPath t s, linearPath_isShortestDipath (le_of_lt hst), ?_⟩
  intro v hv
  obtain ⟨m, rfl, _, hmt⟩ := linearDigraph_dipath_mem_inl (linearPath_isDipath (le_of_lt hst)) v hv
  right
  exact mem_linearPoolFinset_iff.mpr ⟨m, rfl, hmt⟩

/-- The positional certificate of `n` in the linear linking scheme has exact size `n`
(`main.tex:713`, Table 2). -/
theorem linearPositionalCert_card (n : ℕ+) :
    (outNeighborhoodFinset linearOut (linearPoolFinset n)).card = n.val := by
  have heq : outNeighborhoodFinset linearOut (linearPoolFinset n) =
      (Finset.range n.val).image (fun i ↦ Sum.inr ⟨i + 1, Nat.succ_pos i⟩) := by
    ext w
    rw [mem_outNeighborhoodFinset]
    simp only [mem_linearPoolFinset_iff, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hnot, u, ⟨m, rfl, hmn⟩, hw⟩
      rw [← linearDigraph_adj_iff_mem_out] at hw
      rcases hw with rfl | ⟨hmgt, rfl⟩
      · refine ⟨m.val - 1, by have := m.pos; have : m.val ≤ n.val := hmn; omega, ?_⟩
        congr 1
        exact PNat.eq (by have := m.pos; change m.val - 1 + 1 = m.val; omega)
      · exact absurd ⟨m - 1, rfl, le_trans (PNat.sub_le m 1) hmn⟩ hnot
    · rintro ⟨i, hi, rfl⟩
      let m : ℕ+ := ⟨i + 1, Nat.succ_pos i⟩
      refine ⟨fun ⟨_, h, _⟩ ↦ Sum.inl_ne_inr h.symm, Sum.inl m, ⟨m, rfl, by
        change i + 1 ≤ n.val; omega⟩, ?_⟩
      rw [← linearDigraph_adj_iff_mem_out]
      exact Or.inl rfl
  rw [heq, Finset.card_image_of_injective]
  · exact Finset.card_range n.val
  · intro i j hij
    have h := congrArg Subtype.val (Sum.inr.inj hij)
    exact Nat.succ.inj h

/-! ### Antimonotone binary linking graphs and greedy shortest paths -/

/-- A non-crossing antimonotone binary linking graph on `ℕ+` (`main.tex:480, 541`): every vertex
`u > 1` has a predecessor edge `u → u - 1` and a jump edge `u → jump u` with `jump u < u`,
satisfying the non-crossing (antimonotonicity) law: whenever `jump u < v < u`, `jump u ≤ jump v`. -/
@[ext]
structure AntimonotoneGraph where
  /-- The jump target `f(u)` of each vertex `u ∈ ℕ+`. -/
  jump : ℕ+ → ℕ+
  /-- Every jump from `u > 1` strictly decreases the vertex index. -/
  jump_lt : ∀ u : ℕ+, 1 < u → jump u < u
  /-- Non-crossing antimonotonicity: no jump from an interior vertex `v ∈ (jump u, u)` can land
  strictly below `jump u` (`main.tex:541`). -/
  nonCrossing : ∀ u v : ℕ+, jump u < v → v < u → jump u ≤ jump v

/-- The underlying directed graph of an `AntimonotoneGraph` on `ℕ+`: `u → v` iff `1 < u` and
`v = u - 1` or `v = A.jump u`. -/
def AntimonotoneGraph.digraph (A : AntimonotoneGraph) : Digraph ℕ+ where
  Adj u v := 1 < u ∧ (v = u - 1 ∨ v = A.jump u)

/-- Edge characterization for `AntimonotoneGraph.digraph`. -/
theorem AntimonotoneGraph.digraph_adj_iff (A : AntimonotoneGraph) {u v : ℕ+} :
    A.digraph.Adj u v ↔ 1 < u ∧ (v = u - 1 ∨ v = A.jump u) :=
  Iff.rfl

/-- Every edge of `A.digraph` strictly decreases the vertex index. -/
theorem AntimonotoneGraph.adj_lt (A : AntimonotoneGraph) {u v : ℕ+}
    (h : A.digraph.Adj u v) : v < u := by
  rcases h with ⟨hu, rfl | rfl⟩
  · change ((u - 1 : ℕ+) : ℕ) < (u : ℕ)
    rw [pnat_sub_one_val hu]
    have h1 : (1 : ℕ) < (u : ℕ) := hu
    omega
  · exact A.jump_lt u hu

/-- Every `AntimonotoneGraph` is acyclic. -/
theorem AntimonotoneGraph.isAcyclic (A : AntimonotoneGraph) : IsAcyclic A.digraph :=
  isAcyclic_of_measure (fun u : ℕ+ ↦ u.val) (fun _ _ h ↦ A.adj_lt h)

/-- Every vertex `w` on a directed path from `u` to `v` in `A.digraph` satisfies `v ≤ w ≤ u`. -/
theorem AntimonotoneGraph.mem_dipath_bounds (A : AntimonotoneGraph) {u v : ℕ+} {p : List ℕ+}
    (hp : A.digraph.IsDipath u v p) {w : ℕ+} (hw : w ∈ p) : v ≤ w ∧ w ≤ u := by
  induction p generalizing u w with
  | nil => exact absurd rfl (isDipath_ne_nil hp)
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hxu : x = u := Option.some.inj hp.2.1
      have hxv : x = v := Option.some.inj hp.2.2.1
      have hwu : w = u := (List.mem_singleton.mp hw).trans hxu
      have hwv : w = v := (List.mem_singleton.mp hw).trans hxv
      exact ⟨le_of_eq hwv.symm, le_of_eq hwu⟩
    | cons y ys =>
      rw [isDipath_cons_cons_iff] at hp
      rcases hp with ⟨hux, _, hxy, hrest⟩
      subst hux
      rcases List.mem_cons.mp hw with rfl | hw'
      · have hvy : v ≤ y := (ih hrest (isDipath_head_mem hrest)).1
        exact ⟨le_trans hvy (le_of_lt (A.adj_lt hxy)), le_refl _⟩
      · obtain ⟨hvw, hwy⟩ := ih hrest hw'
        exact ⟨hvw, le_trans hwy (le_of_lt (A.adj_lt hxy))⟩

/-- Barrier lemma: if `p` is any directed path in `A.digraph` from `x` to `y` with
`y ≤ A.jump u < x < u`, then `p` must pass through `A.jump u`. -/
theorem AntimonotoneGraph.jump_mem_of_dipath_crossing (A : AntimonotoneGraph)
    {u x y : ℕ+} {p : List ℕ+} (hp : A.digraph.IsDipath x y p)
    (hy : y ≤ A.jump u) (hux : A.jump u < x) (hxu : x < u) : A.jump u ∈ p := by
  induction p generalizing x with
  | nil => exact absurd rfl (isDipath_ne_nil hp)
  | cons a rest ih =>
    cases rest with
    | nil =>
      have hax : a = x := Option.some.inj hp.2.1
      have hay : a = y := Option.some.inj hp.2.2.1
      have hxy : x = y := hax.symm.trans hay
      exact absurd (lt_of_lt_of_le hux (hxy ▸ hy)) (lt_irrefl _)
    | cons b bs =>
      rw [isDipath_cons_cons_iff] at hp
      rcases hp with ⟨rfl, _, hxb, hrest⟩
      have hge : A.jump u ≤ b := by
        rcases hxb with ⟨_, rfl | rfl⟩
        · exact PNat.le_sub_one_of_lt hux
        · exact A.nonCrossing u x hux hxu
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq]
        exact List.mem_cons_of_mem x (isDipath_head_mem hrest)
      · exact List.mem_cons_of_mem x (ih hrest hlt (lt_trans (A.adj_lt hxb) hxu))

/-- Greedy next step from `u > target` toward `target` in `A`: take `A.jump u` if it does not
overshoot `target`, otherwise step to `u - 1`. -/
def AntimonotoneGraph.greedyStep (A : AntimonotoneGraph) (target u : ℕ+) : ℕ+ :=
  if target ≤ A.jump u then A.jump u else u - 1

/-- When `target ≤ A.jump u`, `A.greedyStep target u = A.jump u`. -/
theorem AntimonotoneGraph.greedyStep_of_le (A : AntimonotoneGraph) {target u : ℕ+}
    (h : target ≤ A.jump u) : A.greedyStep target u = A.jump u := by
  unfold greedyStep; simp [h]

/-- When `¬ target ≤ A.jump u`, `A.greedyStep target u = u - 1`. -/
theorem AntimonotoneGraph.greedyStep_of_not_le (A : AntimonotoneGraph) {target u : ℕ+}
    (h : ¬ target ≤ A.jump u) : A.greedyStep target u = u - 1 := by
  unfold greedyStep; simp [h]

/-- When `target < u`, `A.greedyStep target u` is an out-neighbor of `u` lying in `[target, u)`. -/
theorem AntimonotoneGraph.greedyStep_spec (A : AntimonotoneGraph) {target u : ℕ+}
    (h : target < u) :
    A.digraph.Adj u (A.greedyStep target u) ∧
      target ≤ A.greedyStep target u ∧ A.greedyStep target u < u := by
  have hu1 : 1 < u := lt_of_le_of_lt one_le h
  unfold greedyStep
  split_ifs with hj
  · exact ⟨⟨hu1, Or.inr rfl⟩, hj, A.jump_lt u hu1⟩
  · refine ⟨⟨hu1, Or.inl rfl⟩, PNat.le_sub_one_of_lt h, ?_⟩
    exact A.adj_lt ⟨hu1, Or.inl rfl⟩

/-- The greedy path from `u` down to `target` in `A` (defined when `target ≤ u`, terminating in
`[u]` if `u ≤ target`). -/
def AntimonotoneGraph.greedyPath (A : AntimonotoneGraph) (u target : ℕ+) : List ℕ+ :=
  if target < u then
    u :: A.greedyPath (A.greedyStep target u) target
  else
    [u]
termination_by u.val
decreasing_by
  exact (A.greedyStep_spec ‹_›).2.2

/-- Equation lemma for `greedyPath` when `u = target`. -/
theorem AntimonotoneGraph.greedyPath_self (A : AntimonotoneGraph) (u : ℕ+) :
    A.greedyPath u u = [u] := by
  rw [greedyPath]
  simp

/-- Equation lemma for `greedyPath` when `target < u`. -/
theorem AntimonotoneGraph.greedyPath_of_lt (A : AntimonotoneGraph) {u target : ℕ+}
    (h : target < u) :
    A.greedyPath u target = u :: A.greedyPath (A.greedyStep target u) target := by
  rw [greedyPath]
  simp only [h, ↓reduceIte]

/-- `A.greedyPath u target` is a valid directed path from `u` to `target` whenever
`target ≤ u`. -/
theorem AntimonotoneGraph.greedyPath_isDipath (A : AntimonotoneGraph) {u target : ℕ+}
    (h : target ≤ u) : A.digraph.IsDipath u target (A.greedyPath u target) := by
  induction hu : u.val using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [A.greedyPath_self]
      exact isDipath_singleton A.digraph target
    · rw [A.greedyPath_of_lt hlt]
      obtain ⟨hadj, hge, hstep_lt⟩ := A.greedyStep_spec hlt
      have hrec := ih (A.greedyStep target u).val (hu ▸ hstep_lt) hge rfl
      refine isDipath_cons hadj hrec ?_
      intro hmem
      have hle := (A.mem_dipath_bounds hrec hmem).2
      exact not_lt_of_ge hle hstep_lt

/-- Any suffix of a directed path starting at a member vertex `w ∈ p` is a directed path from `w`
to the end vertex, of length strictly smaller than `p.length` when `w` is not the head. -/
private theorem exists_dipath_suffix_of_mem {V : Type*} {G : Digraph V} {s t w : V} {p : List V}
    (hp : G.IsDipath s t p) (hw : w ∈ p) :
    ∃ q, G.IsDipath w t q ∧ q.length ≤ p.length ∧ (w ≠ s → q.length < p.length) := by
  induction p generalizing s with
  | nil => exact absurd rfl (isDipath_ne_nil hp)
  | cons a rest ih =>
    cases rest with
    | nil =>
      have has : a = s := Option.some.inj hp.2.1
      have hwa : w = a := List.mem_singleton.mp hw
      have hst : s = t := has.symm.trans (Option.some.inj hp.2.2.1)
      subst has hwa hst
      exact ⟨[w], isDipath_singleton G w, le_refl _, fun hne ↦ absurd rfl hne⟩
    | cons b bs =>
      rw [isDipath_cons_cons_iff] at hp
      rcases hp with ⟨hsa, ha, hab, hrest⟩
      subst hsa
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ⟨w :: b :: bs, isDipath_cons hab hrest ha, le_refl _, fun hne ↦ absurd rfl hne⟩
      · obtain ⟨q, hq, hlen, _⟩ := ih hrest hw'
        refine ⟨q, hq, ?_, ?_⟩
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro _
          simp only [List.length_cons] at hlen ⊢
          omega

/-- Greedy shortest path optimality and uniqueness (`main.tex:521, 541`): for every `target ≤ u` in
an `AntimonotoneGraph`, every directed path `q` from `u` to `target` has length at least
`(A.greedyPath u target).length`, with equality iff `q = A.greedyPath u target`. -/
theorem AntimonotoneGraph.greedyPath_le_and_unique (A : AntimonotoneGraph) {u target : ℕ+}
    (h : target ≤ u) {q : List ℕ+} (hq : A.digraph.IsDipath u target q) :
    (A.greedyPath u target).length ≤ q.length ∧
      (q.length = (A.greedyPath u target).length → q = A.greedyPath u target) := by
  induction hu : u.val using Nat.strong_induction_on generalizing u q with
  | ind m ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [A.greedyPath_self]
      cases q with
      | nil => exact absurd rfl (isDipath_ne_nil hq)
      | cons a rest =>
        cases rest with
        | nil =>
          have hau : a = target := Option.some.inj hq.2.1
          subst hau
          exact ⟨le_refl _, fun _ ↦ rfl⟩
        | cons b bs =>
          rw [isDipath_cons_cons_iff] at hq
          rcases hq with ⟨rfl, _, hab, hrest⟩
          have hle := (A.mem_dipath_bounds hrest (isDipath_head_mem hrest)).1
          exact absurd (lt_of_le_of_lt hle (A.adj_lt hab)) (lt_irrefl _)
    · rw [A.greedyPath_of_lt hlt]
      cases q with
      | nil => exact absurd rfl (isDipath_ne_nil hq)
      | cons a rest =>
        cases rest with
        | nil =>
          have h1 : a = u := Option.some.inj hq.2.1
          have h2 : a = target := Option.some.inj hq.2.2.1
          exact absurd (h1.symm.trans h2 ▸ hlt) (lt_irrefl _)
        | cons b bs =>
          rw [isDipath_cons_cons_iff] at hq
          rcases hq with ⟨rfl, _, hub, hrest⟩
          have htb : target ≤ b := (A.mem_dipath_bounds hrest (isDipath_head_mem hrest)).1
          have hbu : b < u := A.adj_lt hub
          by_cases hbeq : b = A.greedyStep target u
          · subst hbeq
            obtain ⟨hlen, huniq⟩ := ih (A.greedyStep target u).val (hu ▸ hbu) htb hrest rfl
            refine ⟨Nat.succ_le_succ hlen, fun heq ↦ ?_⟩
            simp only [List.length_cons, Nat.succ.injEq] at heq
            rw [huniq heq]
          · -- `b ≠ greedyStep target u`: necessarily `target ≤ jump u < b = u - 1`.
            have hju_ge : target ≤ A.jump u := by
              by_contra hnot
              have hgs : A.greedyStep target u = u - 1 := by simp [greedyStep, hnot]
              rcases hub.2 with rfl | rfl
              · exact hbeq hgs.symm
              · exact hnot htb
            have hgs : A.greedyStep target u = A.jump u := by simp [greedyStep, hju_ge]
            have hjb : A.jump u < b := by
              rcases hub.2 with rfl | rfl
              · have hne : A.jump u ≠ u - 1 := fun he ↦ hbeq (hgs.trans he).symm
                have hle : A.jump u ≤ u - 1 := PNat.le_sub_one_of_lt (A.jump_lt u hub.1)
                exact lt_of_le_of_ne hle hne
              · exact absurd hgs.symm hbeq
            have hjmem : A.jump u ∈ b :: bs :=
              A.jump_mem_of_dipath_crossing hrest hju_ge hjb hbu
            obtain ⟨q', hq', _, hq'lt⟩ := exists_dipath_suffix_of_mem hrest hjmem
            have hstrict : q'.length < (b :: bs).length := hq'lt (ne_of_lt hjb)
            have hgs_lt : (A.greedyStep target u).val < m := hu ▸ (A.greedyStep_spec hlt).2.2
            have hle := (ih (A.greedyStep target u).val hgs_lt (hgs ▸ hju_ge) (hgs ▸ hq') rfl).1
            simp only [List.length_cons] at hstrict
            refine ⟨by simp only [List.length_cons]; omega, fun heq ↦ ?_⟩
            simp only [List.length_cons] at heq
            omega

/-- `A.greedyPath u target` is a shortest directed path from `u` to `target` for all
`target ≤ u`. -/
theorem AntimonotoneGraph.greedyPath_isShortestDipath (A : AntimonotoneGraph) {u target : ℕ+}
    (h : target ≤ u) : IsShortestDipath A.digraph u target (A.greedyPath u target) :=
  ⟨A.greedyPath_isDipath h, fun _ hq ↦ (A.greedyPath_le_and_unique h hq).1⟩

/-- Every shortest directed path from `u` to `target` in `A.digraph` equals
`A.greedyPath u target`. -/
theorem AntimonotoneGraph.isShortestDipath_eq_greedyPath (A : AntimonotoneGraph) {u target : ℕ+}
    (h : target ≤ u) {p : List ℕ+} (hp : IsShortestDipath A.digraph u target p) :
    p = A.greedyPath u target := by
  obtain ⟨hle, huniq⟩ := A.greedyPath_le_and_unique h hp.1
  have hge := hp.2 (A.greedyPath u target) (A.greedyPath_isDipath h)
  exact huniq (le_antisymm hge hle)

/-- Every jump edge from a vertex `z > 1` on `A.greedyPath u 1` lands inside `A.greedyPath u 1`
(`main.tex:541`). -/
theorem AntimonotoneGraph.jump_mem_greedyPath_one (A : AntimonotoneGraph) {u z : ℕ+}
    (hz : z ∈ A.greedyPath u 1) (hz1 : 1 < z) : A.jump z ∈ A.greedyPath u 1 := by
  induction hu : u.val using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    rcases eq_or_lt_of_le (one_le : (1 : ℕ+) ≤ u) with hu1 | hu1
    · rw [← hu1, A.greedyPath_self] at hz
      have := List.mem_singleton.mp hz
      subst this
      exact absurd hz1 (lt_irrefl _)
    · rw [A.greedyPath_of_lt hu1] at hz ⊢
      have hgs : A.greedyStep 1 u = A.jump u := by simp [greedyStep, one_le]
      rw [hgs] at hz ⊢
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact List.mem_cons_of_mem z
          (isDipath_head_mem (A.greedyPath_isDipath (one_le : 1 ≤ A.jump z)))
      · exact List.mem_cons_of_mem u
          (ih (A.jump u).val (hu ▸ A.jump_lt u hu1) hz' rfl)

/-- Jump-edge closure on a three-segment pool `P(c, b) ∪ P(b, a) ∪ P(a, 1)` where `a < b ≤ c`
and `A.jump c = a` (`main.tex:541`): every jump edge from any vertex `z > 1` in the pool lands
inside the pool. -/
theorem AntimonotoneGraph.jump_mem_threeSegmentPool (A : AntimonotoneGraph) {a b c z : ℕ+}
    (hab : a < b) (hbc : b ≤ c) (hca : A.jump c = a) (hz1 : 1 < z)
    (hz : z ∈ A.greedyPath c b ∨ z ∈ A.greedyPath b a ∨ z ∈ A.greedyPath a 1) :
    A.jump z ∈ A.greedyPath c b ∨ A.jump z ∈ A.greedyPath b a ∨ A.jump z ∈ A.greedyPath a 1 := by
  have htake : ∀ (x t : ℕ+), t ≤ x → z ∈ A.greedyPath x t → t ≤ A.jump z →
      A.jump z ∈ A.greedyPath x t := by
    intro x t htx hzx htz
    induction hx : x.val using Nat.strong_induction_on generalizing x with
    | ind m ih =>
      rcases eq_or_lt_of_le htx with rfl | hlt
      · rw [A.greedyPath_self] at hzx
        have heq := List.mem_singleton.mp hzx
        subst heq
        exact absurd (lt_of_le_of_lt htz (A.jump_lt z hz1)) (lt_irrefl _)
      · rw [A.greedyPath_of_lt hlt] at hzx ⊢
        rcases List.mem_cons.mp hzx with rfl | hzx'
        · have hgs : A.greedyStep t z = A.jump z := by simp [greedyStep, htz]
          rw [hgs]
          exact List.mem_cons_of_mem z (isDipath_head_mem (A.greedyPath_isDipath htz))
        · obtain ⟨_, hge, hstep_lt⟩ := A.greedyStep_spec hlt
          exact List.mem_cons_of_mem x
            (ih (A.greedyStep t x).val (hx ▸ hstep_lt) (A.greedyStep t x) hge hzx' rfl)
  rcases hz with hcb | hba | ha1
  · by_cases hzb : b ≤ A.jump z
    · exact Or.inl (htake c b hbc hcb hzb)
    · obtain ⟨hbz, hzc⟩ := A.mem_dipath_bounds (A.greedyPath_isDipath hbc) hcb
      rcases eq_or_lt_of_le hzc with rfl | hzc_lt
      · rw [hca]
        exact Or.inr (Or.inl (isDipath_last_mem (A.greedyPath_isDipath (le_of_lt hab))))
      · have haz : a ≤ A.jump z := by
          rw [← hca]
          exact A.nonCrossing c z (hca.symm ▸ lt_of_lt_of_le hab hbz) hzc_lt
        rcases eq_or_lt_of_le hbz with rfl | hbz_lt
        · exact Or.inr (Or.inl (htake b a (le_of_lt hab)
            (isDipath_head_mem (A.greedyPath_isDipath (le_of_lt hab))) haz))
        · exact Or.inr (Or.inl (A.jump_mem_of_dipath_crossing
            (A.greedyPath_isDipath (le_of_lt hab)) haz (not_le.mp hzb) hbz_lt))
  · obtain ⟨haz, hzb⟩ := A.mem_dipath_bounds (A.greedyPath_isDipath (le_of_lt hab)) hba
    rcases eq_or_lt_of_le haz with rfl | haz_lt
    · exact Or.inr (Or.inr (A.jump_mem_greedyPath_one
        (isDipath_head_mem (A.greedyPath_isDipath (one_le : 1 ≤ a))) hz1))
    · have hjge : a ≤ A.jump z := by
        rcases eq_or_lt_of_le (le_trans hzb hbc) with rfl | hzc_lt
        · exact le_of_eq hca.symm
        · rw [← hca]
          exact A.nonCrossing c z (hca.symm ▸ haz_lt) hzc_lt
      exact Or.inr (Or.inl (htake b a (le_of_lt hab) hba hjge))
  · exact Or.inr (Or.inr (A.jump_mem_greedyPath_one ha1 hz1))

/-- Same-generation pool union theorem (`main.tex:521, 578, 626`): for any `a ≤ x ≤ y ≤ c` in an
`AntimonotoneGraph`, every vertex `v` of `A.greedyPath y x` belongs to `A.greedyPath y a` or
`A.greedyPath c x`. -/
theorem AntimonotoneGraph.greedyPath_subset_pool_union (A : AntimonotoneGraph) {a x y c : ℕ+}
    (hax : a ≤ x) (hxy : x ≤ y) (hyc : y ≤ c) :
    ∀ v ∈ A.greedyPath y x, v ∈ A.greedyPath y a ∨ v ∈ A.greedyPath c x := by
  have hsuffix : ∀ (u w : ℕ+), x ≤ u → w ∈ A.greedyPath u x →
      ∀ v ∈ A.greedyPath w x, v ∈ A.greedyPath u x := by
    intro u w hxu hwu v hv
    induction hu : u.val using Nat.strong_induction_on generalizing u with
    | ind m ih =>
      rcases eq_or_lt_of_le hxu with rfl | hlt
      · rw [A.greedyPath_self] at hwu
        have := List.mem_singleton.mp hwu
        subst this
        simpa [A.greedyPath_self] using hv
      · rw [A.greedyPath_of_lt hlt] at hwu ⊢
        rcases List.mem_cons.mp hwu with rfl | hwu'
        · rwa [A.greedyPath_of_lt hlt] at hv
        · obtain ⟨_, hge, hstep_lt⟩ := A.greedyStep_spec hlt
          exact List.mem_cons_of_mem u
            (ih (A.greedyStep x u).val (hu ▸ hstep_lt) (A.greedyStep x u) hge hwu' rfl)
  have hmust_hit : ∀ (u w : ℕ+), x < w → w ≤ u → A.jump w < x → w ∈ A.greedyPath u x := by
    intro u w hxw hwu hjwx
    induction hu : u.val using Nat.strong_induction_on generalizing u with
    | ind m ih =>
      rcases eq_or_lt_of_le hwu with rfl | hwu_lt
      · exact isDipath_head_mem (A.greedyPath_isDipath (le_of_lt hxw))
      · have hxu : x < u := lt_trans hxw hwu_lt
        rw [A.greedyPath_of_lt hxu]
        apply List.mem_cons_of_mem
        obtain ⟨_, _, hstep_lt⟩ := A.greedyStep_spec hxu
        have hw_le_step : w ≤ A.greedyStep x u := by
          unfold greedyStep
          split_ifs with hju
          · by_contra hlt
            have hlt' : A.jump u < w := not_le.mp hlt
            have hnc := A.nonCrossing u w hlt' hwu_lt
            exact not_lt_of_ge (le_trans hju hnc) hjwx
          · exact PNat.le_sub_one_of_lt hwu_lt
        exact ih (A.greedyStep x u).val (hu ▸ hstep_lt) (A.greedyStep x u) hw_le_step rfl
  intro v hv
  induction hy : y.val using Nat.strong_induction_on generalizing y with
  | ind m ih =>
    rcases eq_or_lt_of_le hxy with rfl | hxy_lt
    · rw [A.greedyPath_self] at hv
      have := List.mem_singleton.mp hv
      subst this
      exact Or.inr (isDipath_last_mem (A.greedyPath_isDipath hyc))
    · by_cases hjy : x ≤ A.jump y
      · have hstep_x : A.greedyStep x y = A.jump y := by simp [greedyStep, hjy]
        have hstep_a : A.greedyStep a y = A.jump y := by simp [greedyStep, le_trans hax hjy]
        rw [A.greedyPath_of_lt hxy_lt, hstep_x] at hv
        rw [A.greedyPath_of_lt (lt_of_le_of_lt hax hxy_lt), hstep_a]
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact Or.inl (List.mem_cons_self ..)
        · have hjlt : A.jump y < y := A.jump_lt y (lt_of_le_of_lt one_le hxy_lt)
          rcases ih (A.jump y).val (hy ▸ hjlt) hjy (le_trans (le_of_lt hjlt) hyc) hv' rfl with
            hl | hr
          · exact Or.inl (List.mem_cons_of_mem y hl)
          · exact Or.inr hr
      · have hy_mem : y ∈ A.greedyPath c x := hmust_hit c y hxy_lt hyc (not_le.mp hjy)
        exact Or.inr (hsuffix c y (le_trans (le_of_lt hxy_lt) hyc) hy_mem v hv)

end Papers.arxiv_2308_15058
