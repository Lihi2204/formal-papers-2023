module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H.A. Kierstead, E.R. Ren, "Improved upper
   bounds on longest-path and maximal-subdivision transversals", arXiv:2305.05045,
   https://arxiv.org/abs/2305.05045, DOI: https://doi.org/10.1016/j.disc.2023.113514. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_05045/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Structural API for Maximal Subdivision Transversals

This module defines multigraph subdivisions, maximal subdivisions, transversals, the Gallai
number, pretransversals, and the canonical multigraphs `K2Graph` and `C1Graph`.

## Main declarations

* `SubdivisionWitness`, `IsSubdivision`: witnessing that a subgraph `Q : G.Subgraph` is an
  `M`-subdivision of a multigraph `M : Graph W F` in a simple graph `G : SimpleGraph V`.
* `SubdivisionWitness.connected`, `SubdivisionWitness.edgeSet_ncard_eq`,
  `SubdivisionWitness.verts_ncard_eq`, `SubdivisionWitness.map`, `SubdivisionWitness.induce`:
  connectivity, edge/vertex counting, and pushforward/pullback along graph embeddings.
* `IsMaxSubdivision`, `maxSubdivisionSet`, `IsPairwiseIntersecting`, `IsTransversal`,
  `transversalNum`: maximum `M`-subdivisions and their transversal number.
* `isMaxPathSubgraph`, `gallaiNumber`, `K2Graph`, `C1Graph`: Gallai number and its identification
  with `transversalNum K2Graph G`, plus cycle characterization of `C1Graph`-subdivisions.
* `IsPretransversalWith`, `IsPretransversal`: pretransversals and their union closure under
  vertex-deletion induction.

## Source correspondence

Corresponds to Section 1 (definitions of $M$-subdivision, $\mathcal{L}(M, G)$, $\tau(M, G)$,
$\mathrm{Gal}(G)$, $K_2$, $C_1$) and Section 2 (pretransversal setup) of
H. A. Kierstead and E. R. Ren, *Improved upper bounds on longest-path and maximal-subdivision
transversals*, `arXiv:2305.05045`.
-/

@[expose] public section

open SimpleGraph Graph Set

namespace Papers.arxiv_2305_05045

/-! ### Helper lemmas for walks and subgraphs -/

private lemma walk_isTrail_edgeSet_ncard {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsTrail) :
    p.edgeSet.ncard = p.length := by
  classical
  have hlen := p.length_edges
  rw [← hlen, ← List.toFinset_card_of_nodup hp.edges_nodup]
  have heq : p.edgeSet = (p.edges.toFinset : Set (Sym2 V)) := by
    ext x; simp [SimpleGraph.Walk.mem_edgeSet]
  rw [heq, Set.ncard_coe_finset]

private lemma subgraph_map_iSup {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') {ι : Sort*} (H : ι → G.Subgraph) :
    (⨆ i, H i).map f = ⨆ i, (H i).map f := by
  ext x y
  · simp only [SimpleGraph.Subgraph.map_verts, SimpleGraph.Subgraph.verts_iSup,
      Set.mem_image, Set.mem_iUnion]
    exact ⟨fun ⟨a, ⟨i, ha⟩, hax⟩ => ⟨i, a, ha, hax⟩,
      fun ⟨i, a, ha, hax⟩ => ⟨a, ⟨i, ha⟩, hax⟩⟩
  · simp only [SimpleGraph.Subgraph.map_adj, SimpleGraph.Subgraph.iSup_adj, Relation.Map]
    exact ⟨fun ⟨a, b, ⟨i, hab⟩, hax, hby⟩ => ⟨i, a, b, hab, hax, hby⟩,
      fun ⟨i, a, b, hab, hax, hby⟩ => ⟨a, b, ⟨i, hab⟩, hax, hby⟩⟩

private lemma walk_isCycle_induce_branch {W V : Type*} {G : SimpleGraph V} (s : Set V)
    (br : W → V) (br' : W → s) {a b : W} (hab : a = b)
    (h1 : (br' a : V) = br a) (h2 : (br' b : V) = br b)
    (p : G.Walk (br a) (br b)) (hp : ∀ z ∈ p.support, z ∈ s)
    (hc : (p.copy rfl (congrArg br hab.symm)).IsCycle) :
    (((p.induce s hp).copy (Subtype.ext h1.symm) (Subtype.ext h2.symm)).copy
      rfl (congrArg br' hab.symm)).IsCycle := by
  subst hab
  rw [← SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f := (SimpleGraph.Embedding.induce (G := G) s).toHom)
    (SimpleGraph.Embedding.induce (G := G) s).injective]
  have hm : (((p.induce s hp).copy (Subtype.ext h1.symm) (Subtype.ext h2.symm)).copy
      rfl (congrArg br' rfl)).map (SimpleGraph.Embedding.induce s).toHom =
      p.copy h1.symm h2.symm := by
    simp [SimpleGraph.Walk.map_copy, SimpleGraph.Walk.map_induce]
  rw [hm]
  change (p.copy h1.symm h2.symm).IsCycle
  have h12 : h1.symm = h2.symm := rfl
  rw [h12, SimpleGraph.Walk.isCycle_copy]
  exact hc

section Subdivisions

/-- A witness that `Q : G.Subgraph` is an `M`-subdivision in `G : SimpleGraph V`.
Each vertex `w ∈ V(M)` is mapped injectively to a branch vertex `branch w ∈ Q.verts`, and each
edge `e ∈ E(M)` with ends `(ep e).1, (ep e).2` is realized by a path (if non-loop) or cycle
(if loop) `edgeWalk e he` in `G`, pairwise internally vertex-disjoint and edge-disjoint across
distinct edges of `M`, meeting branch vertices only at their endpoints, whose union with the
branch singletons equals `Q`. -/
structure SubdivisionWitness {W F V : Type*}
    (M : Graph W F) (G : SimpleGraph V) (Q : G.Subgraph) : Type _ where
  /-- Map sending vertices of `M` to branch vertices in `G`. -/
  branch : W → V
  branch_inj : Set.InjOn branch V(M)
  branch_mem : ∀ w ∈ V(M), branch w ∈ Q.verts
  /-- Chosen ordered endpoint pair in `M` for each edge. -/
  ep : F → W × W
  ep_isLink : ∀ e ∈ E(M), M.IsLink e (ep e).1 (ep e).2
  /-- Subdivided walk (path or cycle) in `G` realizing each actual edge of `M`. -/
  edgeWalk : ∀ (e : F), e ∈ E(M) → G.Walk (branch (ep e).1) (branch (ep e).2)
  edgeWalk_isPath_or_isCycle : ∀ (e : F) (he : e ∈ E(M)),
    ((ep e).1 ≠ (ep e).2 → (edgeWalk e he).IsPath) ∧
    (∀ h : (ep e).1 = (ep e).2,
      ((edgeWalk e he).copy rfl (congrArg branch h.symm)).IsCycle)
  edgeWalk_branch : ∀ (e : F) (he : e ∈ E(M)) (w : W),
    w ∈ V(M) → branch w ∈ (edgeWalk e he).support → w = (ep e).1 ∨ w = (ep e).2
  edgeWalk_internal_disjoint : ∀ (e₁ : F) (he₁ : e₁ ∈ E(M)) (e₂ : F) (he₂ : e₂ ∈ E(M)),
    e₁ ≠ e₂ → ∀ z : V, z ∈ (edgeWalk e₁ he₁).support → z ∈ (edgeWalk e₂ he₂).support →
      (z = branch (ep e₁).1 ∨ z = branch (ep e₁).2) ∧
      (z = branch (ep e₂).1 ∨ z = branch (ep e₂).2)
  edgeWalk_edge_disjoint : ∀ (e₁ : F) (he₁ : e₁ ∈ E(M)) (e₂ : F) (he₂ : e₂ ∈ E(M)),
    e₁ ≠ e₂ →
      Disjoint (edgeWalk e₁ he₁).toSubgraph.edgeSet (edgeWalk e₂ he₂).toSubgraph.edgeSet
  subgraph_eq : Q = (⨆ w : V(M), G.singletonSubgraph (branch w.1)) ⊔
    ⨆ e : E(M), (edgeWalk e.1 e.2).toSubgraph

/-- A subgraph `Q : G.Subgraph` is an `M`-subdivision in `G` if it admits a
`SubdivisionWitness`. -/
def IsSubdivision {W F V : Type*} (M : Graph W F) (G : SimpleGraph V) (Q : G.Subgraph) : Prop :=
  Nonempty (SubdivisionWitness M G Q)

lemma isSubdivision_def {W F V : Type*} {M : Graph W F} {G : SimpleGraph V} {Q : G.Subgraph} :
    IsSubdivision M G Q ↔ Nonempty (SubdivisionWitness M G Q) :=
  Iff.rfl

namespace SubdivisionWitness

variable {W F V : Type*} {M : Graph W F} {G : SimpleGraph V} {Q : G.Subgraph}

lemma ep_fst_mem (w : SubdivisionWitness M G Q) {e : F} (he : e ∈ E(M)) :
    (w.ep e).1 ∈ V(M) :=
  (w.ep_isLink e he).left_mem

lemma ep_snd_mem (w : SubdivisionWitness M G Q) {e : F} (he : e ∈ E(M)) :
    (w.ep e).2 ∈ V(M) :=
  (w.ep_isLink e he).right_mem

lemma edgeWalk_toSubgraph_le (w : SubdivisionWitness M G Q) {e : F} (he : e ∈ E(M)) :
    (w.edgeWalk e he).toSubgraph ≤ Q := by
  have hQ := w.subgraph_eq
  calc
    (w.edgeWalk e he).toSubgraph
      ≤ ⨆ f : E(M), (w.edgeWalk f.1 f.2).toSubgraph :=
        le_iSup (fun f : E(M) => (w.edgeWalk f.1 f.2).toSubgraph) ⟨e, he⟩
    _ ≤ (⨆ v : V(M), G.singletonSubgraph (w.branch v.1)) ⊔
          ⨆ f : E(M), (w.edgeWalk f.1 f.2).toSubgraph := le_sup_right
    _ = Q := hQ.symm

lemma singletonSubgraph_branch_le (w : SubdivisionWitness M G Q) {x : W} (hx : x ∈ V(M)) :
    G.singletonSubgraph (w.branch x) ≤ Q := by
  have hQ := w.subgraph_eq
  calc
    G.singletonSubgraph (w.branch x)
      ≤ ⨆ y : V(M), G.singletonSubgraph (w.branch y.1) :=
        le_iSup (fun y : V(M) => G.singletonSubgraph (w.branch y.1)) ⟨x, hx⟩
    _ ≤ (⨆ y : V(M), G.singletonSubgraph (w.branch y.1)) ⊔
          ⨆ f : E(M), (w.edgeWalk f.1 f.2).toSubgraph := le_sup_left
    _ = Q := hQ.symm

lemma edgeWalk_support_subset (w : SubdivisionWitness M G Q) {e : F} (he : e ∈ E(M)) :
    {z : V | z ∈ (w.edgeWalk e he).support} ⊆ Q.verts := by
  rw [← SimpleGraph.Walk.verts_toSubgraph]
  exact (w.edgeWalk_toSubgraph_le he).1

lemma edgeWalk_isTrail (w : SubdivisionWitness M G Q) {e : F} (he : e ∈ E(M)) :
    (w.edgeWalk e he).IsTrail := by
  by_cases h : (w.ep e).1 = (w.ep e).2
  · have hc := (w.edgeWalk_isPath_or_isCycle e he).2 h
    have ht : ((w.edgeWalk e he).copy rfl (congrArg w.branch h.symm)).IsTrail := hc.isTrail
    simpa [SimpleGraph.Walk.isTrail_copy] using ht
  · exact ((w.edgeWalk_isPath_or_isCycle e he).1 h).isTrail

lemma edgeWalk_not_nil (w : SubdivisionWitness M G Q) {e : F} (he : e ∈ E(M)) :
    ¬(w.edgeWalk e he).Nil := by
  by_cases h : (w.ep e).1 = (w.ep e).2
  · have hc := (w.edgeWalk_isPath_or_isCycle e he).2 h
    intro hnil
    have hlen : ((w.edgeWalk e he).copy rfl (congrArg w.branch h.symm)).length = 0 := by
      simp [SimpleGraph.Walk.length_eq_zero_iff.mpr hnil]
    have h3 := hc.three_le_length
    omega
  · intro hnil
    exact h (w.branch_inj (w.ep_fst_mem he) (w.ep_snd_mem he) hnil.eq)

lemma edgeWalk_length_pos (w : SubdivisionWitness M G Q) {e : F} (he : e ∈ E(M)) :
    0 < (w.edgeWalk e he).length :=
  SimpleGraph.Walk.not_nil_iff_lt_length.mp (w.edgeWalk_not_nil he)

lemma verts_eq (w : SubdivisionWitness M G Q) :
    Q.verts = (w.branch '' V(M)) ∪ ⋃ e : E(M), {z | z ∈ (w.edgeWalk e.1 e.2).support} := by
  have hsub := congrArg SimpleGraph.Subgraph.verts w.subgraph_eq
  rw [SimpleGraph.Subgraph.verts_sup, SimpleGraph.Subgraph.verts_iSup,
    SimpleGraph.Subgraph.verts_iSup] at hsub
  rw [hsub]
  congr 1
  · ext z
    simp only [SimpleGraph.singletonSubgraph_verts, Set.mem_iUnion, Set.mem_image,
      Subtype.exists]
    exact ⟨fun ⟨a, ha, hza⟩ => ⟨a, ha, hza.symm⟩, fun ⟨a, ha, haz⟩ => ⟨a, ha, haz.symm⟩⟩
  · simp [SimpleGraph.Walk.verts_toSubgraph]

lemma edgeSet_eq (w : SubdivisionWitness M G Q) :
    Q.edgeSet = ⋃ e : E(M), (w.edgeWalk e.1 e.2).edgeSet := by
  have hsub := congrArg SimpleGraph.Subgraph.edgeSet w.subgraph_eq
  rw [SimpleGraph.Subgraph.edgeSet_sup, SimpleGraph.Subgraph.edgeSet_iSup,
    SimpleGraph.Subgraph.edgeSet_iSup] at hsub
  simp only [SimpleGraph.edgeSet_singletonSubgraph, SimpleGraph.Walk.edgeSet_toSubgraph] at hsub
  simpa using hsub

private lemma walk_between_branches (w : SubdivisionWitness M G Q)
    {x y : W} (hx : x ∈ V(M)) (m : M.Walk x y) :
    ∃ p : G.Walk (w.branch x) (w.branch y), p.toSubgraph ≤ Q := by
  induction m with
  | nil =>
    rename_i x₀
    refine ⟨SimpleGraph.Walk.nil, ?_⟩
    simpa [SimpleGraph.Walk.toSubgraph] using w.singletonSubgraph_branch_le hx
  | @cons a b c e h m ih =>
    obtain ⟨p, hp⟩ := ih h.right_mem
    have he : e ∈ E(M) := h.edge_mem
    have hlink := w.ep_isLink e he
    rcases hlink.eq_and_eq_or_eq_and_eq h with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · refine ⟨((w.edgeWalk e he).copy (congrArg w.branch ha) (congrArg w.branch hb)).append p,
        ?_⟩
      rw [SimpleGraph.Walk.toSubgraph_append, sup_le_iff]
      refine ⟨?_, hp⟩
      subst ha hb
      exact w.edgeWalk_toSubgraph_le he
    · refine ⟨((w.edgeWalk e he).reverse.copy (congrArg w.branch ha)
        (congrArg w.branch hb)).append p, ?_⟩
      rw [SimpleGraph.Walk.toSubgraph_append, sup_le_iff]
      refine ⟨?_, hp⟩
      subst ha hb
      simpa using w.edgeWalk_toSubgraph_le he

lemma connected (hM : M.Connected) (w : SubdivisionWitness M G Q) : Q.Connected := by
  classical
  rw [SimpleGraph.Subgraph.connected_iff_forall_exists_walk_subgraph]
  obtain ⟨x₀, hx₀⟩ := hM.nonempty
  refine ⟨⟨w.branch x₀, w.branch_mem x₀ hx₀⟩, fun {u v} hu hv => ?_⟩
  have reach_from_branch : ∀ {z : V}, z ∈ Q.verts →
      ∃ x ∈ V(M), ∃ p : G.Walk (w.branch x) z, p.toSubgraph ≤ Q := by
    intro z hz
    rw [w.verts_eq] at hz
    rcases hz with ⟨x, hx, rfl⟩ | hz
    · refine ⟨x, hx, SimpleGraph.Walk.nil, ?_⟩
      simpa [SimpleGraph.Walk.toSubgraph] using w.singletonSubgraph_branch_le hx
    · rw [Set.mem_iUnion] at hz
      obtain ⟨⟨e, he⟩, hze⟩ := hz
      refine ⟨(w.ep e).1, w.ep_fst_mem he, (w.edgeWalk e he).takeUntil z hze, ?_⟩
      have hle : ((w.edgeWalk e he).takeUntil z hze).toSubgraph ≤ (w.edgeWalk e he).toSubgraph := by
        calc
          ((w.edgeWalk e he).takeUntil z hze).toSubgraph
            ≤ ((w.edgeWalk e he).takeUntil z hze).toSubgraph ⊔
                ((w.edgeWalk e he).dropUntil z hze).toSubgraph := le_sup_left
          _ = ((w.edgeWalk e he).takeUntil z hze |>.append
                ((w.edgeWalk e he).dropUntil z hze)).toSubgraph :=
              (SimpleGraph.Walk.toSubgraph_append _ _).symm
          _ = (w.edgeWalk e he).toSubgraph := by rw [SimpleGraph.Walk.take_spec]
      exact le_trans hle (w.edgeWalk_toSubgraph_le he)
  obtain ⟨x, hx, px, hpx⟩ := reach_from_branch hu
  obtain ⟨y, hy, py, hpy⟩ := reach_from_branch hv
  obtain ⟨_, ⟨m⟩⟩ := Graph.reachable_def.mp (hM.reachable hx hy)
  obtain ⟨pm, hpm⟩ := w.walk_between_branches hx m
  refine ⟨px.reverse.append (pm.append py), ?_⟩
  simp only [SimpleGraph.Walk.toSubgraph_append, SimpleGraph.Walk.toSubgraph_reverse, sup_le_iff]
  exact ⟨hpx, hpm, hpy⟩

lemma verts_nonempty (hM : M.Connected) (w : SubdivisionWitness M G Q) : Q.verts.Nonempty :=
  (w.connected hM).nonempty

lemma exists_edge_mem_support (hM : M.Connected) (hE : E(M).Nonempty)
    (w : SubdivisionWitness M G Q) {v : V} (hv : v ∈ Q.verts) :
    ∃ (e : F) (he : e ∈ E(M)), v ∈ (w.edgeWalk e he).support := by
  rw [w.verts_eq] at hv
  rcases hv with ⟨u, hu, rfl⟩ | hv
  · obtain ⟨e₀, he₀⟩ := hE
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he₀
    by_cases hux : u = x
    · refine ⟨e₀, he₀, ?_⟩
      rcases (w.ep_isLink e₀ he₀).eq_and_eq_or_eq_and_eq hxy with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [hux, ← h1]; exact SimpleGraph.Walk.start_mem_support _
      · rw [hux, ← h2]; exact SimpleGraph.Walk.end_mem_support _
    · obtain ⟨_, ⟨m⟩⟩ := Graph.reachable_def.mp (hM.reachable hu hxy.left_mem)
      cases m with
      | nil => exact (hux rfl).elim
      | @cons _ z _ e₁ h₁ _ =>
        have he₁ : e₁ ∈ E(M) := h₁.edge_mem
        refine ⟨e₁, he₁, ?_⟩
        rcases (w.ep_isLink e₁ he₁).eq_and_eq_or_eq_and_eq h₁ with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [← h1]; exact SimpleGraph.Walk.start_mem_support _
        · rw [← h2]; exact SimpleGraph.Walk.end_mem_support _
  · rw [Set.mem_iUnion] at hv
    obtain ⟨⟨e, he⟩, hve⟩ := hv
    exact ⟨e, he, hve⟩

lemma verts_eq_iUnion_support (hM : M.Connected) (hE : E(M).Nonempty)
    (w : SubdivisionWitness M G Q) :
    Q.verts = ⋃ e : E(M), {z : V | z ∈ (w.edgeWalk e.1 e.2).support} := by
  apply Set.Subset.antisymm
  · intro v hv
    obtain ⟨e, he, hve⟩ := w.exists_edge_mem_support hM hE hv
    exact Set.mem_iUnion.mpr ⟨⟨e, he⟩, hve⟩
  · exact Set.iUnion_subset fun (e : E(M)) => w.edgeWalk_support_subset e.2

lemma edgeSet_ncard_eq_sum_univ [Fintype E(M)] (w : SubdivisionWitness M G Q) :
    Q.edgeSet.ncard = ∑ e : E(M), (w.edgeWalk e.1 e.2).length := by
  classical
  rw [w.edgeSet_eq, Set.ncard_iUnion_of_finite, finsum_eq_sum_of_fintype]
  · refine Finset.sum_congr rfl fun e _ => walk_isTrail_edgeSet_ncard (w.edgeWalk_isTrail e.2)
  · intro e
    have heq : (w.edgeWalk e.1 e.2).edgeSet =
        ((w.edgeWalk e.1 e.2).edges.toFinset : Set (Sym2 V)) := by
      ext x; simp [SimpleGraph.Walk.mem_edgeSet]
    rw [heq]
    exact Finset.finite_toSet _
  · intro e₁ e₂ hne
    have h := w.edgeWalk_edge_disjoint e₁.1 e₁.2 e₂.1 e₂.2 (fun heq => hne (Subtype.ext heq))
    simpa [SimpleGraph.Walk.edgeSet_toSubgraph] using h

lemma edgeSet_ncard_eq (hE : E(M).Finite) (w : SubdivisionWitness M G Q) :
    Q.edgeSet.ncard =
      ∑ e ∈ hE.toFinset.attach, (w.edgeWalk e.1 (hE.mem_toFinset.mp e.2)).length := by
  classical
  have : Fintype E(M) := hE.fintype
  rw [w.edgeSet_ncard_eq_sum_univ]
  let eEquiv : E(M) ≃ {x : F // x ∈ hE.toFinset} :=
    { toFun := fun e => ⟨e.1, hE.mem_toFinset.mpr e.2⟩
      invFun := fun e => ⟨e.1, hE.mem_toFinset.mp e.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finset.sum_equiv eEquiv (fun i => by simp [eEquiv]) (fun i _ => rfl)

/-- The set of internal vertices of the subdivided walk for an edge `e ∈ E(M)`. -/
def internalVerts (w : SubdivisionWitness M G Q) (e : F) (he : e ∈ E(M)) : Set V :=
  {z ∈ (w.edgeWalk e he).support | z ≠ w.branch (w.ep e).1 ∧ z ≠ w.branch (w.ep e).2}

lemma mem_internalVerts_iff (w : SubdivisionWitness M G Q) {e : F} (he : e ∈ E(M)) {z : V} :
    z ∈ w.internalVerts e he ↔
      z ∈ (w.edgeWalk e he).support ∧ z ≠ w.branch (w.ep e).1 ∧ z ≠ w.branch (w.ep e).2 :=
  Iff.rfl

lemma internalVerts_subset_verts (w : SubdivisionWitness M G Q) {e : F} (he : e ∈ E(M)) :
    w.internalVerts e he ⊆ Q.verts :=
  fun _ hz => w.edgeWalk_support_subset he hz.1

lemma finite_internalVerts (w : SubdivisionWitness M G Q) {e : F} (he : e ∈ E(M)) :
    (w.internalVerts e he).Finite := by
  classical
  exact ((w.edgeWalk e he).support.toFinset.finite_toSet).subset fun _ hz =>
    List.mem_toFinset.mpr hz.1

lemma pairwiseDisjoint_internalVerts (w : SubdivisionWitness M G Q) :
    Pairwise (fun e₁ e₂ : E(M) =>
      Disjoint (w.internalVerts e₁.1 e₁.2) (w.internalVerts e₂.1 e₂.2)) := by
  intro e₁ e₂ hne
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have h := w.edgeWalk_internal_disjoint e₁.1 e₁.2 e₂.1 e₂.2
    (fun heq => hne (Subtype.ext heq)) z hz₁.1 hz₂.1
  rcases h.1 with rfl | rfl
  · exact hz₁.2.1 rfl
  · exact hz₁.2.2 rfl

lemma disjoint_internalVerts_branch (w : SubdivisionWitness M G Q) {e : F} (he : e ∈ E(M)) :
    Disjoint (w.internalVerts e he) (w.branch '' V(M)) := by
  rw [Set.disjoint_left]
  rintro z hz ⟨x, hx, rfl⟩
  rcases w.edgeWalk_branch e he x hx hz.1 with rfl | rfl
  · exact hz.2.1 rfl
  · exact hz.2.2 rfl

lemma verts_eq_branch_union_iUnion_internalVerts (w : SubdivisionWitness M G Q) :
    Q.verts = (w.branch '' V(M)) ∪ ⋃ e : E(M), w.internalVerts e.1 e.2 := by
  apply Set.Subset.antisymm
  · intro z hz
    rw [w.verts_eq] at hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · rw [Set.mem_iUnion] at hz
      obtain ⟨⟨e, he⟩, hze⟩ := hz
      by_cases h1 : z = w.branch (w.ep e).1
      · exact Or.inl ⟨(w.ep e).1, w.ep_fst_mem he, h1.symm⟩
      · by_cases h2 : z = w.branch (w.ep e).2
        · exact Or.inl ⟨(w.ep e).2, w.ep_snd_mem he, h2.symm⟩
        · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨e, he⟩, hze, h1, h2⟩)
  · refine Set.union_subset (fun z ⟨x, hx, hxz⟩ => hxz ▸ w.branch_mem x hx) ?_
    exact Set.iUnion_subset fun e => w.internalVerts_subset_verts e.2

lemma internalVerts_ncard_add_one (w : SubdivisionWitness M G Q) {e : F} (he : e ∈ E(M)) :
    (w.internalVerts e he).ncard + 1 = (w.edgeWalk e he).length := by
  classical
  by_cases h : (w.ep e).1 = (w.ep e).2
  · have hc := (w.edgeWalk_isPath_or_isCycle e he).2 h
    set c := (w.edgeWalk e he).copy rfl (congrArg w.branch h.symm)
    have hc_mem : w.branch (w.ep e).1 ∈ c.support.tail := by
      cases hc_eq : c with
      | nil => exact (hc.not_nil (hc_eq ▸ SimpleGraph.Walk.Nil.nil)).elim
      | cons _ q =>
        simp [SimpleGraph.Walk.support_cons, List.tail_cons]
    have hsupp_eq : {z : V | z ∈ (w.edgeWalk e he).support} = {z : V | z ∈ c.support.tail} := by
      ext z
      change z ∈ (w.edgeWalk e he).support ↔ z ∈ c.support.tail
      rw [← SimpleGraph.Walk.support_copy (w.edgeWalk e he) rfl (congrArg w.branch h.symm)]
      change z ∈ c.support ↔ z ∈ c.support.tail
      conv_lhs => rw [← SimpleGraph.Walk.cons_tail_support c]
      simp only [List.mem_cons]
      exact ⟨fun hz => hz.elim (fun hzx => hzx ▸ hc_mem) id, Or.inr⟩
    have hsupp_card : {z : V | z ∈ (w.edgeWalk e he).support}.ncard = (w.edgeWalk e he).length := by
      rw [hsupp_eq]
      have heq : {z : V | z ∈ c.support.tail} = (c.support.tail.toFinset : Set V) := by
        ext z; simp
      rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.support_nodup]
      have hlen : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
      have htail : c.support.tail.length + 1 = c.support.length := by
        have hcons := SimpleGraph.Walk.cons_tail_support c
        have hlen_cons := congrArg List.length hcons
        simp only [List.length_cons] at hlen_cons
        exact hlen_cons
      have hclen : c.length = (w.edgeWalk e he).length := SimpleGraph.Walk.length_copy _ _ _
      omega
    have hint_eq : w.internalVerts e he =
        {z : V | z ∈ (w.edgeWalk e he).support} \ {w.branch (w.ep e).1} := by
      ext z
      simp [internalVerts, congrArg w.branch h]
    have hmem : w.branch (w.ep e).1 ∈ {z : V | z ∈ (w.edgeWalk e he).support} :=
      SimpleGraph.Walk.start_mem_support (w.edgeWalk e he)
    rw [hint_eq, Set.ncard_sdiff (Set.singleton_subset_iff.mpr hmem), hsupp_card,
      Set.ncard_singleton]
    have hlen_pos := w.edgeWalk_length_pos he
    omega
  · have hp := (w.edgeWalk_isPath_or_isCycle e he).1 h
    have hsupp_card :
        {z : V | z ∈ (w.edgeWalk e he).support}.ncard = (w.edgeWalk e he).length + 1 := by
      have heq : {z : V | z ∈ (w.edgeWalk e he).support} =
          ((w.edgeWalk e he).support.toFinset : Set V) := by
        ext z; simp
      rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup,
        SimpleGraph.Walk.length_support]
    have hint_eq : w.internalVerts e he =
        {z : V | z ∈ (w.edgeWalk e he).support} \
          {w.branch (w.ep e).1, w.branch (w.ep e).2} := by
      ext z
      simp [internalVerts]
    have hsub : {w.branch (w.ep e).1, w.branch (w.ep e).2} ⊆
        {z : V | z ∈ (w.edgeWalk e he).support} := by
      intro z hz
      rcases hz with rfl | rfl
      · exact SimpleGraph.Walk.start_mem_support _
      · exact SimpleGraph.Walk.end_mem_support _
    have hne : w.branch (w.ep e).1 ≠ w.branch (w.ep e).2 :=
      fun heq => h (w.branch_inj (w.ep_fst_mem he) (w.ep_snd_mem he) heq)
    rw [hint_eq, Set.ncard_sdiff hsub, hsupp_card, Set.ncard_pair hne]
    have hlen_pos := w.edgeWalk_length_pos he
    omega

lemma verts_ncard_eq (hV : V(M).Finite) (hE : E(M).Finite) (w : SubdivisionWitness M G Q) :
    Q.verts.ncard = V(M).ncard +
      ∑ e ∈ hE.toFinset.attach, (w.internalVerts e.1 (hE.mem_toFinset.mp e.2)).ncard := by
  classical
  have : Fintype E(M) := hE.fintype
  have hdisj : Disjoint (w.branch '' V(M)) (⋃ e : E(M), w.internalVerts e.1 e.2) := by
    rw [Set.disjoint_iUnion_right]
    intro e
    exact (w.disjoint_internalVerts_branch e.2).symm
  have hfin1 : (w.branch '' V(M)).Finite := hV.image w.branch
  have hfin2 : (⋃ e : E(M), w.internalVerts e.1 e.2).Finite :=
    Set.finite_iUnion fun e => w.finite_internalVerts e.2
  rw [w.verts_eq_branch_union_iUnion_internalVerts, Set.ncard_union_eq hdisj hfin1 hfin2,
    Set.InjOn.ncard_image w.branch_inj]
  congr 1
  rw [Set.ncard_iUnion_of_finite (fun e => w.finite_internalVerts e.2)
    w.pairwiseDisjoint_internalVerts, finsum_eq_sum_of_fintype]
  let eEquiv : E(M) ≃ {x : F // x ∈ hE.toFinset} :=
    { toFun := fun e => ⟨e.1, hE.mem_toFinset.mpr e.2⟩
      invFun := fun e => ⟨e.1, hE.mem_toFinset.mp e.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finset.sum_equiv eEquiv (fun i => by simp [eEquiv]) (fun i _ => rfl)

lemma sum_internalVerts_ncard_le_verts_ncard (hV : V(M).Finite) (hE : E(M).Finite)
    (w : SubdivisionWitness M G Q) :
    ∑ e ∈ hE.toFinset.attach, (w.internalVerts e.1 (hE.mem_toFinset.mp e.2)).ncard ≤
      Q.verts.ncard := by
  rw [w.verts_ncard_eq hV hE]
  exact Nat.le_add_left _ _

/-! ### Pushing forward and pulling back subdivisions along graph embeddings -/

/-- Push a subdivision witness forward along a graph embedding `f : G ↪g G'`. -/
def map {V' : Type*} {G' : SimpleGraph V'} (f : G ↪g G')
    (w : SubdivisionWitness M G Q) :
    SubdivisionWitness M G' (Q.map f.toHom) where
  branch := f ∘ w.branch
  branch_inj _ ha _ hb hab := w.branch_inj ha hb (f.injective hab)
  branch_mem x hx := ⟨w.branch x, w.branch_mem x hx, rfl⟩
  ep := w.ep
  ep_isLink := w.ep_isLink
  edgeWalk e he := (w.edgeWalk e he).map f.toHom
  edgeWalk_isPath_or_isCycle e he := by
    refine ⟨fun h => ((w.edgeWalk_isPath_or_isCycle e he).1 h).map
      (show Function.Injective f.toHom from f.injective), fun h => ?_⟩
    have aux : ∀ {a b : W} (hab : a = b) (p : G.Walk (w.branch a) (w.branch b)),
        (p.copy rfl (congrArg w.branch hab.symm)).IsCycle →
        ((p.map f.toHom).copy rfl (congrArg (f ∘ w.branch) hab.symm)).IsCycle := by
      intro a b hab p hc
      subst hab
      exact hc.map (show Function.Injective f.toHom from f.injective)
    exact aux h (w.edgeWalk e he) ((w.edgeWalk_isPath_or_isCycle e he).2 h)
  edgeWalk_branch e he x hx hz := by
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨z, hz, hfz⟩ := hz
    exact w.edgeWalk_branch e he x hx (f.injective hfz ▸ hz)
  edgeWalk_internal_disjoint e₁ he₁ e₂ he₂ hne z hz₁ hz₂ := by
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz₁ hz₂
    obtain ⟨z₁, hz₁, hz₁_eq⟩ := hz₁
    obtain ⟨z₂, hz₂, hz₂_eq⟩ := hz₂
    obtain rfl : z₁ = z₂ := f.injective (hz₁_eq.trans hz₂_eq.symm)
    have h := w.edgeWalk_internal_disjoint e₁ he₁ e₂ he₂ hne z₁ hz₁ hz₂
    subst hz₁_eq
    exact ⟨h.1.imp (congrArg f) (congrArg f), h.2.imp (congrArg f) (congrArg f)⟩
  edgeWalk_edge_disjoint e₁ he₁ e₂ he₂ hne := by
    simp only [SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.edgeSet_map]
    rw [Set.disjoint_left]
    rintro _ ⟨e₁', he₁', rfl⟩ ⟨e₂', he₂', heq⟩
    obtain rfl := Sym2.map.injective f.injective heq
    have hd := w.edgeWalk_edge_disjoint e₁ he₁ e₂ he₂ hne
    simp only [SimpleGraph.Walk.edgeSet_toSubgraph] at hd
    exact Set.disjoint_left.mp hd he₁' he₂'
  subgraph_eq := by
    conv_lhs => rw [w.subgraph_eq]
    rw [SimpleGraph.Subgraph.map_sup, subgraph_map_iSup, subgraph_map_iSup]
    refine congrArg₂ (· ⊔ ·) (iSup_congr fun v => ?_) (iSup_congr fun e => ?_)
    · exact SimpleGraph.map_singletonSubgraph f.toHom
    · exact (SimpleGraph.Walk.toSubgraph_map f.toHom _).symm

end SubdivisionWitness

lemma IsSubdivision.map_embedding {W F V V' : Type*} {M : Graph W F}
    {G : SimpleGraph V} {G' : SimpleGraph V'} {Q : G.Subgraph}
    (f : G ↪g G') (h : IsSubdivision M G Q) :
    IsSubdivision M G' (Q.map f.toHom) :=
  let ⟨w⟩ := h; ⟨w.map f⟩

lemma ncard_edgeSet_map_embedding {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G ↪g G') (Q : G.Subgraph) :
    (Q.map f.toHom).edgeSet.ncard = Q.edgeSet.ncard := by
  rw [SimpleGraph.Subgraph.edgeSet_map]
  exact Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)

lemma ncard_verts_map_embedding {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G ↪g G') (Q : G.Subgraph) :
    (Q.map f.toHom).verts.ncard = Q.verts.ncard := by
  rw [SimpleGraph.Subgraph.map_verts]
  exact Set.ncard_image_of_injective _ f.injective

lemma map_induce_comap_eq {V : Type*} {G : SimpleGraph V} (s : Set V) (Q : G.Subgraph)
    (hs : Q.verts ⊆ s) :
    (Q.comap (SimpleGraph.Embedding.induce s).toHom).map
      (SimpleGraph.Embedding.induce s).toHom = Q := by
  ext x y
  · simp only [SimpleGraph.Subgraph.map_verts, SimpleGraph.Subgraph.comap_verts,
      SimpleGraph.Embedding.coe_toHom, SimpleGraph.Embedding.comap_apply,
      Function.Embedding.subtype_apply, Set.mem_image, Set.mem_preimage, Subtype.exists]
    exact ⟨fun ⟨a, _, ha, hax⟩ => hax ▸ ha, fun hx => ⟨x, hs hx, hx, rfl⟩⟩
  · simp only [SimpleGraph.Subgraph.map_adj, SimpleGraph.Subgraph.comap_adj, Relation.Map,
      SimpleGraph.Embedding.coe_toHom, SimpleGraph.Embedding.comap_apply,
      Function.Embedding.subtype_apply, SimpleGraph.induce_adj]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨⟨a, _⟩, ⟨b, _⟩, ⟨_, hab⟩, rfl, rfl⟩
      exact hab
    · exact ⟨⟨x, hs (Q.edge_vert h)⟩, ⟨y, hs (Q.edge_vert h.symm)⟩, ⟨Q.adj_sub h, h⟩, rfl, rfl⟩

lemma ncard_edgeSet_comap_induce {V : Type*} {G : SimpleGraph V} (s : Set V) (Q : G.Subgraph)
    (hs : Q.verts ⊆ s) :
    (Q.comap (SimpleGraph.Embedding.induce s).toHom).edgeSet.ncard = Q.edgeSet.ncard := by
  rw [← ncard_edgeSet_map_embedding (SimpleGraph.Embedding.induce s),
    map_induce_comap_eq s Q hs]

lemma ncard_verts_comap_induce {V : Type*} {G : SimpleGraph V} (s : Set V) (Q : G.Subgraph)
    (hs : Q.verts ⊆ s) :
    (Q.comap (SimpleGraph.Embedding.induce s).toHom).verts.ncard = Q.verts.ncard := by
  rw [← ncard_verts_map_embedding (SimpleGraph.Embedding.induce s),
    map_induce_comap_eq s Q hs]

namespace SubdivisionWitness

variable {W F V : Type*} {M : Graph W F} {G : SimpleGraph V} {Q : G.Subgraph}

/-- Pull a subdivision witness back into `G.induce s` when `Q.verts ⊆ s` and `s` is nonempty. -/
noncomputable def induce (s : Set V) (w : SubdivisionWitness M G Q)
    (hs : Q.verts ⊆ s) (hne : s.Nonempty) :
    SubdivisionWitness M (G.induce s)
      (Q.comap (SimpleGraph.Embedding.induce s).toHom) := by
  classical
  let f := SimpleGraph.Embedding.induce (G := G) s
  let br : W → s := fun x =>
    if hx : x ∈ V(M) then ⟨w.branch x, hs (w.branch_mem x hx)⟩ else ⟨hne.some, hne.some_mem⟩
  have hbr_val : ∀ x ∈ V(M), (br x : V) = w.branch x := by
    intro x hx; simp [br, hx]
  refine
    { branch := br
      branch_inj := fun a ha b hb hab => by
        apply w.branch_inj ha hb
        have := congrArg Subtype.val hab
        simpa [br, ha, hb] using this
      branch_mem := fun x hx => by simp [br, hx, w.branch_mem x hx]
      ep := w.ep
      ep_isLink := w.ep_isLink
      edgeWalk := fun e he =>
        ((w.edgeWalk e he).induce s fun z hz => hs (w.edgeWalk_support_subset he hz)).copy
          (Subtype.ext (hbr_val _ (w.ep_fst_mem he)).symm)
          (Subtype.ext (hbr_val _ (w.ep_snd_mem he)).symm)
      edgeWalk_isPath_or_isCycle := fun e he => by
        constructor
        · intro hne_ep
          rw [SimpleGraph.Walk.isPath_copy,
            ← SimpleGraph.Walk.isPath_map_iff_of_injective (f := f.toHom) f.injective,
            SimpleGraph.Walk.map_induce]
          exact (w.edgeWalk_isPath_or_isCycle e he).1 hne_ep
        · intro heq_ep
          exact walk_isCycle_induce_branch s w.branch br heq_ep
            (hbr_val _ (w.ep_fst_mem he)) (hbr_val _ (w.ep_snd_mem he))
            (w.edgeWalk e he) (fun z hz => hs (w.edgeWalk_support_subset he hz))
            ((w.edgeWalk_isPath_or_isCycle e he).2 heq_ep)
      edgeWalk_branch := fun e he x hx hz => by
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_induce,
          List.mem_attachWith] at hz
        have hmem : w.branch x ∈ (w.edgeWalk e he).support := by
          rwa [← hbr_val x hx]
        exact w.edgeWalk_branch e he x hx hmem
      edgeWalk_internal_disjoint := fun e₁ he₁ e₂ he₂ hne_e z hz₁ hz₂ => by
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_induce,
          List.mem_attachWith] at hz₁ hz₂
        have h := w.edgeWalk_internal_disjoint e₁ he₁ e₂ he₂ hne_e z.1 hz₁ hz₂
        constructor
        · rcases h.1 with h1 | h2
          · left; exact Subtype.ext (h1.trans (hbr_val _ (w.ep_fst_mem he₁)).symm)
          · right; exact Subtype.ext (h2.trans (hbr_val _ (w.ep_snd_mem he₁)).symm)
        · rcases h.2 with h1 | h2
          · left; exact Subtype.ext (h1.trans (hbr_val _ (w.ep_fst_mem he₂)).symm)
          · right; exact Subtype.ext (h2.trans (hbr_val _ (w.ep_snd_mem he₂)).symm)
      edgeWalk_edge_disjoint := fun e₁ he₁ e₂ he₂ hne_e => by
        rw [Set.disjoint_left]
        intro e' he₁' he₂'
        have himg : ∀ (e : F) (he : e ∈ E(M)),
            e' ∈ (((w.edgeWalk e he).induce s
              (fun z hz => hs (w.edgeWalk_support_subset he hz))).copy
              (Subtype.ext (hbr_val _ (w.ep_fst_mem he)).symm)
              (Subtype.ext (hbr_val _ (w.ep_snd_mem he)).symm)).toSubgraph.edgeSet →
            Sym2.map Subtype.val e' ∈ (w.edgeWalk e he).toSubgraph.edgeSet := by
          intro e he hemem
          rw [SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.mem_edgeSet,
            SimpleGraph.Walk.edges_copy] at hemem
          rw [SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.mem_edgeSet]
          have hmem_map : Sym2.map f.toHom e' ∈
              (((w.edgeWalk e he).induce s
                (fun z hz => hs (w.edgeWalk_support_subset he hz))).map f.toHom).edges := by
            rw [SimpleGraph.Walk.edges_map]
            exact List.mem_map_of_mem hemem
          rwa [SimpleGraph.Walk.map_induce] at hmem_map
        have hd := w.edgeWalk_edge_disjoint e₁ he₁ e₂ he₂ hne_e
        exact Set.disjoint_left.mp hd (himg e₁ he₁ he₁') (himg e₂ he₂ he₂')
      subgraph_eq := by
        apply SimpleGraph.Subgraph.ext
        · ext ⟨z, hzs⟩
          simp only [SimpleGraph.Subgraph.comap_verts, Set.mem_preimage,
            SimpleGraph.Embedding.coe_toHom, SimpleGraph.Embedding.comap_apply,
            Function.Embedding.subtype_apply, SimpleGraph.Subgraph.verts_sup,
            SimpleGraph.Subgraph.verts_iSup, SimpleGraph.singletonSubgraph_verts,
            SimpleGraph.Walk.verts_toSubgraph, SimpleGraph.Walk.support_copy,
            SimpleGraph.Walk.support_induce, Set.mem_union, Set.mem_iUnion,
            Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_attachWith]
          rw [w.verts_eq]
          simp only [Set.mem_union, Set.mem_image, Set.mem_iUnion, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨x, hx, hxz⟩ | ⟨e, hze⟩)
            · left; exact ⟨⟨x, hx⟩, Subtype.ext (hxz.symm.trans (hbr_val x hx).symm)⟩
            · right; exact ⟨e, hze⟩
          · rintro (⟨⟨x, hx⟩, hzx⟩ | ⟨e, hze⟩)
            · left; exact ⟨x, hx, (hbr_val x hx).symm.trans (congrArg Subtype.val hzx).symm⟩
            · right; exact ⟨e, hze⟩
        · ext ⟨a, has⟩ ⟨b, hbs⟩
          simp only [SimpleGraph.Subgraph.comap_adj, SimpleGraph.induce_adj,
            SimpleGraph.Embedding.coe_toHom, SimpleGraph.Embedding.comap_apply,
            Function.Embedding.subtype_apply, SimpleGraph.Subgraph.sup_adj,
            SimpleGraph.Subgraph.iSup_adj, SimpleGraph.singletonSubgraph_adj, Pi.bot_apply,
            SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, SimpleGraph.Walk.edges_copy]
          have hedge_eq : ∀ (e : F) (he : e ∈ E(M)),
              s(⟨a, has⟩, ⟨b, hbs⟩) ∈ ((w.edgeWalk e he).induce s
                (fun z hz => hs (w.edgeWalk_support_subset he hz))).edges ↔
                s(a, b) ∈ (w.edgeWalk e he).edges := by
            intro e he
            constructor
            · intro hmem
              have hmem_map : Sym2.map f.toHom s(⟨a, has⟩, ⟨b, hbs⟩) ∈
                  (((w.edgeWalk e he).induce s
                    (fun z hz => hs (w.edgeWalk_support_subset he hz))).map f.toHom).edges := by
                rw [SimpleGraph.Walk.edges_map]
                exact List.mem_map_of_mem hmem
              rw [SimpleGraph.Walk.map_induce] at hmem_map
              simpa [f] using hmem_map
            · intro hmem
              have hmem_map : Sym2.map f.toHom s(⟨a, has⟩, ⟨b, hbs⟩) ∈
                  (((w.edgeWalk e he).induce s
                    (fun z hz => hs (w.edgeWalk_support_subset he hz))).map f.toHom).edges := by
                rw [SimpleGraph.Walk.map_induce]
                simpa [f] using hmem
              rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem_map
              obtain ⟨e', he', heq⟩ := hmem_map
              have hinj : Sym2.map f.toHom e' = Sym2.map f.toHom s(⟨a, has⟩, ⟨b, hbs⟩) := heq
              rwa [← (Sym2.map.injective f.injective) hinj]
          simp_rw [hedge_eq]
          have hQ := w.subgraph_eq
          have hQ_adj : Q.Adj a b ↔ ∃ e : E(M), s(a, b) ∈ (w.edgeWalk e.1 e.2).edges := by
            conv_lhs => rw [hQ]
            simp only [SimpleGraph.Subgraph.sup_adj, SimpleGraph.Subgraph.iSup_adj,
              SimpleGraph.singletonSubgraph_adj, Pi.bot_apply,
              SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
            exact ⟨fun h => h.elim (fun ⟨_, hbot⟩ => hbot.elim) id, Or.inr⟩
          rw [hQ_adj]
          refine ⟨fun h => Or.inr h.2, fun h => ?_⟩
          rcases h with ⟨_, hbot⟩ | ⟨e, he⟩
          · exact hbot.elim
          · exact ⟨Q.adj_sub (hQ_adj.mpr ⟨e, he⟩), e, he⟩ }

/-- Pull a subdivision witness back into `G.induce s` when `M` is connected and `Q.verts ⊆ s`. -/
noncomputable def induce_of_connected (hM : M.Connected) (s : Set V)
    (w : SubdivisionWitness M G Q) (hs : Q.verts ⊆ s) :
    SubdivisionWitness M (G.induce s)
      (Q.comap (SimpleGraph.Embedding.induce s).toHom) :=
  w.induce s hs ((w.verts_nonempty hM).mono hs)

end SubdivisionWitness

lemma IsSubdivision.induce {W F V : Type*} {M : Graph W F} {G : SimpleGraph V} {Q : G.Subgraph}
    (s : Set V) (h : IsSubdivision M G Q) (hs : Q.verts ⊆ s) (hne : s.Nonempty) :
    IsSubdivision M (G.induce s) (Q.comap (SimpleGraph.Embedding.induce s).toHom) :=
  let ⟨w⟩ := h; ⟨w.induce s hs hne⟩

end Subdivisions

section MaxSubdivisionsAndTransversals

variable {W F V : Type*}

/-- `Q` is a maximum `M`-subdivision in `G` if it is an `M`-subdivision and no `M`-subdivision
in `G` has strictly more edges. -/
def IsMaxSubdivision (M : Graph W F) (G : SimpleGraph V) (Q : G.Subgraph) : Prop :=
  IsSubdivision M G Q ∧ ∀ Q' : G.Subgraph, IsSubdivision M G Q' → Q'.edgeSet.ncard ≤ Q.edgeSet.ncard

lemma isMaxSubdivision_def {M : Graph W F} {G : SimpleGraph V} {Q : G.Subgraph} :
    IsMaxSubdivision M G Q ↔
      IsSubdivision M G Q ∧
        ∀ Q' : G.Subgraph, IsSubdivision M G Q' → Q'.edgeSet.ncard ≤ Q.edgeSet.ncard :=
  Iff.rfl

/-- The set `ℒ(M, G)` of all maximum `M`-subdivisions in `G`. -/
def maxSubdivisionSet (M : Graph W F) (G : SimpleGraph V) : Set G.Subgraph :=
  {Q | IsMaxSubdivision M G Q}

lemma mem_maxSubdivisionSet_iff {M : Graph W F} {G : SimpleGraph V} {Q : G.Subgraph} :
    Q ∈ maxSubdivisionSet M G ↔ IsMaxSubdivision M G Q :=
  Iff.rfl

lemma exists_maxSubdivision [Finite V] {M : Graph W F} {G : SimpleGraph V}
    (h : ∃ Q : G.Subgraph, IsSubdivision M G Q) :
    (maxSubdivisionSet M G).Nonempty := by
  classical
  have hfin : {Q : G.Subgraph | IsSubdivision M G Q}.Finite := Set.toFinite _
  let S : Finset G.Subgraph := hfin.toFinset
  have hS : S.Nonempty := by
    obtain ⟨Q, hQ⟩ := h
    exact ⟨Q, hfin.mem_toFinset.mpr hQ⟩
  obtain ⟨Q, hQS, hmax⟩ := S.exists_max_image (fun Q : G.Subgraph => Q.edgeSet.ncard) hS
  refine ⟨Q, hfin.mem_toFinset.mp hQS, fun Q' hQ' => ?_⟩
  exact hmax Q' (hfin.mem_toFinset.mpr hQ')

/-- A family `L` of subgraphs of `G` is pairwise intersecting if any two members share a vertex. -/
def IsPairwiseIntersecting {G : SimpleGraph V} (L : Set G.Subgraph) : Prop :=
  ∀ Q ∈ L, ∀ R ∈ L, (Q.verts ∩ R.verts).Nonempty

/-- A vertex set `S` is a transversal of a family `L` of subgraphs if it meets every `Q ∈ L`. -/
def IsTransversal {G : SimpleGraph V} (L : Set G.Subgraph) (S : Set V) : Prop :=
  ∀ Q ∈ L, (Q.verts ∩ S).Nonempty

/-- The transversal number `τ(M, G)` is the minimum cardinality of a finite vertex set meeting
every maximum `M`-subdivision in `G` (or `0` if none exists, though on finite graphs
`Finset.univ` is always a transversal when `M` is connected). -/
noncomputable def transversalNum (M : Graph W F) (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsTransversal (maxSubdivisionSet M G) (S : Set V) ∧ S.card = k}

lemma transversalNum_le_of_isTransversal {M : Graph W F} {G : SimpleGraph V} {S : Finset V}
    (hS : IsTransversal (maxSubdivisionSet M G) (S : Set V)) :
    transversalNum M G ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

lemma exists_min_transversal [Finite V] {M : Graph W F} {G : SimpleGraph V} (hM : M.Connected) :
    ∃ S : Finset V, IsTransversal (maxSubdivisionSet M G) (S : Set V) ∧
      S.card = transversalNum M G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have huniv : IsTransversal (maxSubdivisionSet M G) (Finset.univ : Finset V) := by
    intro Q hQ
    obtain ⟨w⟩ := hQ.1
    obtain ⟨v, hv⟩ := w.verts_nonempty hM
    exact ⟨v, hv, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
  have hne : {k : ℕ | ∃ S : Finset V,
      IsTransversal (maxSubdivisionSet M G) (S : Set V) ∧ S.card = k}.Nonempty :=
    ⟨(Finset.univ : Finset V).card, Finset.univ, huniv, rfl⟩
  exact Nat.sInf_mem hne

lemma transversalNum_le_card [Fintype V] {M : Graph W F} {G : SimpleGraph V} (hM : M.Connected) :
    transversalNum M G ≤ Fintype.card V := by
  have huniv : IsTransversal (maxSubdivisionSet M G) (Finset.univ : Finset V) := by
    intro Q hQ
    obtain ⟨w⟩ := hQ.1
    obtain ⟨v, hv⟩ := w.verts_nonempty hM
    exact ⟨v, hv, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
  simpa using transversalNum_le_of_isTransversal huniv

lemma transversalNum_le_verts_ncard [Finite V] {M : Graph W F} {G : SimpleGraph V}
    (hinter : IsPairwiseIntersecting (maxSubdivisionSet M G))
    {Q : G.Subgraph} (hQ : Q ∈ maxSubdivisionSet M G) :
    transversalNum M G ≤ Q.verts.ncard := by
  classical
  let S : Finset V := (Set.toFinite Q.verts).toFinset
  have hS : IsTransversal (maxSubdivisionSet M G) (S : Set V) := by
    intro R hR
    simpa [S] using hinter R hR Q hQ
  calc
    transversalNum M G ≤ S.card := transversalNum_le_of_isTransversal hS
    _ = Q.verts.ncard := by
      rw [← Set.ncard_coe_finset]
      simp [S]

/-- `Q` is a maximum path subgraph of `G` if `Q = p.toSubgraph` for a path `p` in `G` of maximum
length among all paths in `G`. -/
def isMaxPathSubgraph (G : SimpleGraph V) (Q : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ Q = p.toSubgraph ∧
    ∀ (u' v' : V) (p' : G.Walk u' v'), p'.IsPath → p'.length ≤ p.length

/-- The Gallai number `Gal(G)` of `G` is the minimum size of a finite vertex set meeting every
maximum path subgraph in `G`. -/
noncomputable def gallaiNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsTransversal {Q | isMaxPathSubgraph G Q} (S : Set V) ∧ S.card = k}

end MaxSubdivisionsAndTransversals

section CanonicalGraphs

/-- The single-edge multigraph `K₂` on two vertices `0, 1 : Fin 2` with edge `() : Unit`. -/
def K2Graph : Graph (Fin 2) Unit :=
  Graph.banana (0 : Fin 2) (1 : Fin 2) Set.univ

lemma K2Graph_connected : K2Graph.Connected :=
  Graph.componentCount_eq_one_iff.mp (Graph.componentCount_banana Set.univ_nonempty)

lemma K2Graph_edgeSet_ncard : E(K2Graph).ncard = 1 := by
  simp [K2Graph]

lemma K2Graph_bridgeSet_ncard : K2Graph.bridgeSet.ncard = 1 := by
  have hbr : K2Graph.bridgeSet = Set.univ := by
    ext e
    simp only [Graph.mem_bridgeSet, Set.mem_univ, iff_true]
    have hlink : K2Graph.IsLink e 0 1 := by simp [K2Graph]
    rw [hlink.isBridge_iff_not_reachable_deleteEdges]
    intro hr
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr
    cases p with
    | cons f hf _ =>
      have hmem := hf.edge_mem
      rw [Graph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hmem
      exact hmem.2 (Subsingleton.elim f e)
  rw [hbr, Set.ncard_univ, Nat.card_unique]

/-- `C₁` is the single-vertex multigraph with one loop `() : Unit`. -/
def C1Graph : Graph Unit Unit :=
  Graph.bouquet () Set.univ

lemma C1Graph_connected : C1Graph.Connected :=
  Graph.componentCount_eq_one_iff.mp (Graph.componentCount_banana Set.univ_nonempty)

lemma C1Graph_edgeSet_ncard : E(C1Graph).ncard = 1 := by
  simp [C1Graph]

lemma C1Graph_bridgeSet_ncard : C1Graph.bridgeSet.ncard = 0 := by
  have hbr : C1Graph.bridgeSet = ∅ := by
    ext e
    simp only [Graph.mem_bridgeSet, Set.mem_empty_iff_false, iff_false]
    have hloop : C1Graph.IsLoopAt e () := by simp [C1Graph]
    exact hloop.not_isBridge
  rw [hbr, Set.ncard_empty]

lemma isSubdivision_K2Graph_iff {V : Type*} {G : SimpleGraph V} {Q : G.Subgraph} :
    IsSubdivision K2Graph G Q ↔
      ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ¬p.Nil ∧ Q = p.toSubgraph := by
  constructor
  · rintro ⟨w⟩
    have he : () ∈ E(K2Graph) := Set.mem_univ ()
    have hlink := w.ep_isLink () he
    have hne : (w.ep ()).1 ≠ (w.ep ()).2 := by
      simp only [K2Graph, Graph.banana_isLink, Set.mem_univ, true_and] at hlink
      rcases hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
    refine ⟨w.branch (w.ep ()).1, w.branch (w.ep ()).2, w.edgeWalk () he,
      (w.edgeWalk_isPath_or_isCycle () he).1 hne, w.edgeWalk_not_nil he, ?_⟩
    have hQ := w.subgraph_eq
    have hsup1 : (⨆ v : V(K2Graph), G.singletonSubgraph (w.branch v.1)) ≤
        (w.edgeWalk () he).toSubgraph := by
      refine iSup_le fun v => ?_
      rw [SimpleGraph.singletonSubgraph_le_iff, SimpleGraph.Walk.mem_verts_toSubgraph]
      have hv_mem : v.1 = (w.ep ()).1 ∨ v.1 = (w.ep ()).2 := by
        simp only [K2Graph, Graph.banana_isLink, Set.mem_univ, true_and] at hlink
        rcases v with ⟨v, hv⟩
        rcases hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> fin_cases v <;> simp_all
      rcases hv_mem with hv1 | hv2
      · rw [hv1]; exact SimpleGraph.Walk.start_mem_support _
      · rw [hv2]; exact SimpleGraph.Walk.end_mem_support _
    have hsup2 : (⨆ e : E(K2Graph), (w.edgeWalk e.1 e.2).toSubgraph) =
        (w.edgeWalk () he).toSubgraph := by
      refine le_antisymm (iSup_le fun e => ?_)
        (le_iSup (fun e : E(K2Graph) => (w.edgeWalk e.1 e.2).toSubgraph) ⟨(), he⟩)
      have heq : e = ⟨(), he⟩ := Subtype.ext (Subsingleton.elim e.1 ())
      rw [heq]
    calc
      Q = (⨆ v : V(K2Graph), G.singletonSubgraph (w.branch v.1)) ⊔
            ⨆ e : E(K2Graph), (w.edgeWalk e.1 e.2).toSubgraph := hQ
      _ = (⨆ v : V(K2Graph), G.singletonSubgraph (w.branch v.1)) ⊔
            (w.edgeWalk () he).toSubgraph := by rw [hsup2]
      _ = (w.edgeWalk () he).toSubgraph := sup_eq_right.mpr hsup1
  · rintro ⟨u, v, p, hp, hnil, rfl⟩
    have huv : u ≠ v := fun heq => by
      subst heq
      exact hnil (SimpleGraph.Walk.isPath_iff_nil.mp hp)
    let br : Fin 2 → V := fun i => if i = 0 then u else v
    refine ⟨{
      branch := br
      branch_inj := fun a _ b _ hab => by
        fin_cases a <;> fin_cases b
        · rfl
        · have hab' : u = v := by simpa [br] using hab
          exact (huv hab').elim
        · have hab' : v = u := by simpa [br] using hab
          exact (huv hab'.symm).elim
        · rfl
      branch_mem := fun w _ => by
        fin_cases w <;> simp [br]
      ep := fun _ => (0, 1)
      ep_isLink := fun e _ => by simp [K2Graph]
      edgeWalk := fun _ _ => p.copy rfl rfl
      edgeWalk_isPath_or_isCycle := fun _ _ => ⟨fun _ => hp, fun h => by simp at h⟩
      edgeWalk_branch := fun _ _ w _ _ => by fin_cases w <;> simp
      edgeWalk_internal_disjoint := fun e₁ _ e₂ _ hne =>
        (hne (Subsingleton.elim e₁ e₂)).elim
      edgeWalk_edge_disjoint := fun e₁ _ e₂ _ hne =>
        (hne (Subsingleton.elim e₁ e₂)).elim
      subgraph_eq := by
        refine le_antisymm ?_ ?_
        · exact le_trans (le_iSup (fun e : E(K2Graph) =>
              (p.copy rfl rfl).toSubgraph) ⟨(), Set.mem_univ ()⟩) le_sup_right
        · refine sup_le (iSup_le fun w => ?_) (iSup_le fun _ => le_rfl)
          rcases w with ⟨w, _⟩
          rw [SimpleGraph.singletonSubgraph_le_iff, SimpleGraph.Walk.mem_verts_toSubgraph]
          fin_cases w <;> simp [br] }⟩

lemma transversalNum_K2Graph_eq_gallaiNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Nat.card V) :
    transversalNum K2Graph G = gallaiNumber G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hnt : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have hle : Nat.card V ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr h
    omega
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨u₀, hadj₀⟩ := hconn.preconnected.exists_adj_of_nontrivial v₀
  let p₀ : G.Walk v₀ u₀ := SimpleGraph.Walk.cons hadj₀ SimpleGraph.Walk.nil
  have hp₀ : p₀.IsPath := hadj₀.isPath_toWalk
  have hlen₀ : p₀.length = 1 := rfl
  have hset : maxSubdivisionSet K2Graph G = {Q | isMaxPathSubgraph G Q} := by
    ext Q
    simp only [mem_maxSubdivisionSet_iff, isMaxSubdivision_def, Set.mem_ofPred_eq,
      isSubdivision_K2Graph_iff, isMaxPathSubgraph]
    constructor
    · rintro ⟨⟨u, v, p, hp, _, hQ⟩, hle⟩
      refine ⟨u, v, p, hp, hQ, fun u' v' p' hp' => ?_⟩
      by_cases hnil' : p'.Nil
      · rw [SimpleGraph.Walk.length_eq_zero_iff.mpr hnil']
        exact Nat.zero_le _
      · have hle' := hle p'.toSubgraph ⟨u', v', p', hp', hnil', rfl⟩
        rw [hQ, SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.edgeSet_toSubgraph,
          walk_isTrail_edgeSet_ncard hp'.isTrail, walk_isTrail_edgeSet_ncard hp.isTrail] at hle'
        exact hle'
    · rintro ⟨u, v, p, hp, hQ, hmax⟩
      have h1 : 1 ≤ p.length := hlen₀ ▸ hmax v₀ u₀ p₀ hp₀
      have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
      refine ⟨⟨u, v, p, hp, hnil, hQ⟩, fun Q' ⟨u', v', p', hp', _, hQ'⟩ => ?_⟩
      rw [hQ, hQ', SimpleGraph.Walk.edgeSet_toSubgraph, SimpleGraph.Walk.edgeSet_toSubgraph,
        walk_isTrail_edgeSet_ncard hp'.isTrail, walk_isTrail_edgeSet_ncard hp.isTrail]
      exact hmax u' v' p' hp'
  rw [transversalNum, gallaiNumber, hset]

lemma isSubdivision_C1Graph_iff {V : Type*} {G : SimpleGraph V} {Q : G.Subgraph} :
    IsSubdivision C1Graph G Q ↔
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Q = c.toSubgraph := by
  constructor
  · rintro ⟨w⟩
    have he : () ∈ E(C1Graph) := Set.mem_univ ()
    have heq_ep : (w.ep ()).1 = (w.ep ()).2 := Subsingleton.elim _ _
    set c := (w.edgeWalk () he).copy rfl (congrArg w.branch heq_ep.symm)
    have hc : c.IsCycle := (w.edgeWalk_isPath_or_isCycle () he).2 heq_ep
    refine ⟨w.branch (w.ep ()).1, c, hc, ?_⟩
    have hQ := w.subgraph_eq
    have hsup1 : (⨆ v : V(C1Graph), G.singletonSubgraph (w.branch v.1)) ≤ c.toSubgraph := by
      refine iSup_le fun v => ?_
      have hv : v.1 = (w.ep ()).1 := Subsingleton.elim _ _
      rw [hv, SimpleGraph.singletonSubgraph_le_iff, SimpleGraph.Walk.mem_verts_toSubgraph]
      exact SimpleGraph.Walk.start_mem_support _
    have hsup2 : (⨆ e : E(C1Graph), (w.edgeWalk e.1 e.2).toSubgraph) = c.toSubgraph := by
      have hc_eq : (w.edgeWalk () he).toSubgraph = c.toSubgraph := by
        simp [c]
      refine le_antisymm (iSup_le fun e => ?_) ?_
      · have heq : e = ⟨(), he⟩ := Subtype.ext (Subsingleton.elim e.1 ())
        rw [heq, hc_eq]
      · rw [← hc_eq]
        exact le_iSup (fun e : E(C1Graph) => (w.edgeWalk e.1 e.2).toSubgraph) ⟨(), he⟩
    calc
      Q = (⨆ v : V(C1Graph), G.singletonSubgraph (w.branch v.1)) ⊔
            ⨆ e : E(C1Graph), (w.edgeWalk e.1 e.2).toSubgraph := hQ
      _ = (⨆ v : V(C1Graph), G.singletonSubgraph (w.branch v.1)) ⊔ c.toSubgraph := by rw [hsup2]
      _ = c.toSubgraph := sup_eq_right.mpr hsup1
  · rintro ⟨u, c, hc, rfl⟩
    refine ⟨{
      branch := fun _ => u
      branch_inj := fun _ _ _ _ _ => Subsingleton.elim _ _
      branch_mem := fun _ _ => SimpleGraph.Walk.start_mem_verts_toSubgraph c
      ep := fun _ => ((), ())
      ep_isLink := fun _ _ => by simp [C1Graph]
      edgeWalk := fun _ _ => c
      edgeWalk_isPath_or_isCycle := fun _ _ =>
        ⟨fun h => (h rfl).elim, fun _ => hc⟩
      edgeWalk_branch := fun _ _ _ _ _ => Or.inl rfl
      edgeWalk_internal_disjoint := fun e₁ _ e₂ _ hne =>
        (hne (Subsingleton.elim e₁ e₂)).elim
      edgeWalk_edge_disjoint := fun e₁ _ e₂ _ hne =>
        (hne (Subsingleton.elim e₁ e₂)).elim
      subgraph_eq := by
        refine le_antisymm ?_ ?_
        · exact le_trans (le_iSup (fun e : E(C1Graph) => c.toSubgraph) ⟨(), Set.mem_univ ()⟩)
            le_sup_right
        · refine sup_le (iSup_le fun _ => ?_) (iSup_le fun _ => le_rfl)
          rw [SimpleGraph.singletonSubgraph_le_iff]
          exact SimpleGraph.Walk.start_mem_verts_toSubgraph c }⟩

end CanonicalGraphs

section Pretransversals

variable {W F V : Type*}

/-- An `H`-pretransversal with respect to ambient vertex count `n`: a pair `(X, Y)` of finsets
satisfying `Y ⊆ X`, `n^{1/3} |Y| ≤ |X|` (written equivalently as `|Y|^3 * n ≤ |X|^3`), and every
maximum `M`-subdivision `Q` in `H` either is disjoint from `X` or meets `Y`. -/
def IsPretransversalWith (n : ℕ) (M : Graph W F) (H : SimpleGraph V) (X Y : Finset V) : Prop :=
  Y ⊆ X ∧ Y.card ^ 3 * n ≤ X.card ^ 3 ∧
    ∀ Q ∈ maxSubdivisionSet M H, Disjoint Q.verts (X : Set V) ∨ (Q.verts ∩ (Y : Set V)).Nonempty

/-- A `G`-pretransversal: `IsPretransversalWith (Nat.card V) M G X Y`. -/
abbrev IsPretransversal (M : Graph W F) (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  IsPretransversalWith (Nat.card V) M G X Y

lemma isPretransversal_empty (M : Graph W F) (G : SimpleGraph V) :
    IsPretransversal M G ∅ ∅ :=
  ⟨Finset.Subset.rfl, by simp, fun _ _ => Or.inl (by simp)⟩

lemma isPretransversal_iff_real {n : ℕ} {M : Graph W F} {H : SimpleGraph V} {X Y : Finset V} :
    IsPretransversalWith n M H X Y ↔
      Y ⊆ X ∧ (Y.card : ℝ) ^ 3 * (n : ℝ) ≤ (X.card : ℝ) ^ 3 ∧
        ∀ Q ∈ maxSubdivisionSet M H,
          Disjoint Q.verts (X : Set V) ∨ (Q.verts ∩ (Y : Set V)).Nonempty := by
  have hcast : Y.card ^ 3 * n ≤ X.card ^ 3 ↔
      (Y.card : ℝ) ^ 3 * (n : ℝ) ≤ (X.card : ℝ) ^ 3 := by
    exact_mod_cast Iff.rfl
  simp only [IsPretransversalWith, hcast]

lemma isPretransversal_card_iff_rpow {n : ℕ} {X Y : Finset V} :
    Y.card ^ 3 * n ≤ X.card ^ 3 ↔ (Y.card : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (X.card : ℝ) := by
  have h1 : (0 : ℝ) ≤ (Y.card : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ (X.card : ℝ) := by positivity
  have hpow : ((Y.card : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (Y.card : ℝ) ^ 3 * (n : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  constructor
  · intro h
    have hr : ((Y.card : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ (X.card : ℝ) ^ 3 := by
      rw [hpow]
      exact_mod_cast h
    exact (pow_le_pow_iff_left₀ h1 h2 (by norm_num : 3 ≠ 0)).mp hr
  · intro h
    have hr : (Y.card : ℝ) ^ 3 * (n : ℝ) ≤ (X.card : ℝ) ^ 3 := by
      rw [← hpow]
      exact pow_le_pow_left₀ h1 h 3
    exact_mod_cast hr

lemma isTransversal_of_isPretransversal_univ {M : Graph W F} {G : SimpleGraph V}
    [Fintype V] (hM : M.Connected) {Y : Finset V}
    (h : IsPretransversal M G (Finset.univ) Y) :
    IsTransversal (maxSubdivisionSet M G) (Y : Set V) := by
  intro Q hQ
  rcases h.2.2 Q hQ with hdisj | hinter
  · obtain ⟨w⟩ := hQ.1
    obtain ⟨v, hv⟩ := w.verts_nonempty hM
    exact (Set.disjoint_left.mp hdisj hv (by simp)).elim
  · exact hinter

lemma maxSubdivisionSet_induce_subset {M : Graph W F} {G : SimpleGraph V}
    (hM : M.Connected) (X : Finset V)
    (hdisj : ∃ Q ∈ maxSubdivisionSet M G, Disjoint Q.verts (X : Set V)) :
    ∀ Q' ∈ maxSubdivisionSet M (G.induce (X : Set V)ᶜ),
      Q'.map (SimpleGraph.Embedding.induce (X : Set V)ᶜ).toHom ∈ maxSubdivisionSet M G := by
  classical
  obtain ⟨Q₀, hQ₀, hQ₀_disj⟩ := hdisj
  have hQ₀_sub : Q₀.verts ⊆ (X : Set V)ᶜ := Set.subset_compl_iff_disjoint_right.mpr hQ₀_disj
  obtain ⟨w₀⟩ := hQ₀.1
  have hne : ((X : Set V)ᶜ).Nonempty := (w₀.verts_nonempty hM).mono hQ₀_sub
  let Q₀' := Q₀.comap (SimpleGraph.Embedding.induce (X : Set V)ᶜ).toHom
  have hQ₀'_sub : IsSubdivision M (G.induce (X : Set V)ᶜ) Q₀' := hQ₀.1.induce _ hQ₀_sub hne
  intro Q' hQ'
  refine ⟨hQ'.1.map_embedding _, fun R hR => ?_⟩
  rw [ncard_edgeSet_map_embedding]
  have hle₁ : Q₀'.edgeSet.ncard ≤ Q'.edgeSet.ncard := hQ'.2 Q₀' hQ₀'_sub
  have hle₂ : R.edgeSet.ncard ≤ Q₀.edgeSet.ncard := hQ₀.2 R hR
  rw [ncard_edgeSet_comap_induce _ Q₀ hQ₀_sub] at hle₁
  exact le_trans hle₂ hle₁

lemma IsPretransversalWith.union_induce {n : ℕ} {M : Graph W F} {G : SimpleGraph V}
    [DecidableEq V] (hM : M.Connected) {X Y : Finset V}
    (hXY : IsPretransversalWith n M G X Y)
    {X' Y' : Finset ↥((X : Set V)ᶜ)}
    (hX'Y' : IsPretransversalWith n M (G.induce (X : Set V)ᶜ) X' Y') :
    IsPretransversalWith n M G
      (X ∪ X'.map (Function.Embedding.subtype _))
      (Y ∪ Y'.map (Function.Embedding.subtype _)) := by
  classical
  refine ⟨Finset.union_subset_union hXY.1 (Finset.map_subset_map.mpr hX'Y'.1), ?_, ?_⟩
  · have hdisjX : Disjoint X (X'.map (Function.Embedding.subtype _)) := by
      rw [Finset.disjoint_left]
      intro v hvX hvX'
      rw [Finset.mem_map] at hvX'
      obtain ⟨⟨v', hv'⟩, _, rfl⟩ := hvX'
      exact hv' hvX
    have hdisjY : Disjoint Y (Y'.map (Function.Embedding.subtype _)) := by
      rw [Finset.disjoint_left]
      intro v hvY hvY'
      rw [Finset.mem_map] at hvY'
      obtain ⟨⟨v', hv'⟩, _, rfl⟩ := hvY'
      exact hv' (hXY.1 hvY)
    rw [Finset.card_union_of_disjoint hdisjX, Finset.card_union_of_disjoint hdisjY,
      Finset.card_map, Finset.card_map]
    have h1 : Y.card ^ 3 * n ≤ X.card ^ 3 := hXY.2.1
    have h2 : Y'.card ^ 3 * n ≤ X'.card ^ 3 := hX'Y'.2.1
    have hcross1 : Y.card ^ 2 * Y'.card * n ≤ X.card ^ 2 * X'.card := by
      refine (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp ?_
      calc
        (Y.card ^ 2 * Y'.card * n) ^ 3
          = (Y.card ^ 3 * n) ^ 2 * (Y'.card ^ 3 * n) := by ring
        _ ≤ (X.card ^ 3) ^ 2 * X'.card ^ 3 := by gcongr
        _ = (X.card ^ 2 * X'.card) ^ 3 := by ring
    have hcross2 : Y.card * Y'.card ^ 2 * n ≤ X.card * X'.card ^ 2 := by
      refine (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp ?_
      calc
        (Y.card * Y'.card ^ 2 * n) ^ 3
          = (Y.card ^ 3 * n) * (Y'.card ^ 3 * n) ^ 2 := by ring
        _ ≤ X.card ^ 3 * (X'.card ^ 3) ^ 2 := by gcongr
        _ = (X.card * X'.card ^ 2) ^ 3 := by ring
    calc
      (Y.card + Y'.card) ^ 3 * n
        = Y.card ^ 3 * n + 3 * (Y.card ^ 2 * Y'.card * n) +
            3 * (Y.card * Y'.card ^ 2 * n) + Y'.card ^ 3 * n := by ring
      _ ≤ X.card ^ 3 + 3 * (X.card ^ 2 * X'.card) +
            3 * (X.card * X'.card ^ 2) + X'.card ^ 3 := by gcongr
      _ = (X.card + X'.card) ^ 3 := by ring
  · intro Q hQ
    rcases hXY.2.2 Q hQ with hdisjQ | hinterQ
    · have hQ_sub : Q.verts ⊆ (X : Set V)ᶜ := Set.subset_compl_iff_disjoint_right.mpr hdisjQ
      obtain ⟨w⟩ := hQ.1
      have hne : ((X : Set V)ᶜ).Nonempty := (w.verts_nonempty hM).mono hQ_sub
      let Q' := Q.comap (SimpleGraph.Embedding.induce (X : Set V)ᶜ).toHom
      have hQ'_max : Q' ∈ maxSubdivisionSet M (G.induce (X : Set V)ᶜ) := by
        refine ⟨hQ.1.induce _ hQ_sub hne, fun R' hR' => ?_⟩
        have hR := hQ.2 _ (hR'.map_embedding (SimpleGraph.Embedding.induce (X : Set V)ᶜ))
        rw [ncard_edgeSet_map_embedding] at hR
        rwa [ncard_edgeSet_comap_induce _ Q hQ_sub]
      rcases hX'Y'.2.2 Q' hQ'_max with hdisjQ' | hinterQ'
      · left
        rw [Finset.coe_union, Set.disjoint_union_right]
        refine ⟨hdisjQ, ?_⟩
        rw [Set.disjoint_left]
        intro v hvQ hvX'
        simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
          Finset.mem_coe, Subtype.exists] at hvX'
        obtain ⟨a, ha_c, haX', rfl⟩ := hvX'
        exact Set.disjoint_left.mp hdisjQ' (by simpa [Q'] using hvQ) haX'
      · right
        obtain ⟨⟨v, hv_c⟩, hvQ', hvY'⟩ := hinterQ'
        refine ⟨v, by simpa [Q'] using hvQ', ?_⟩
        rw [Finset.coe_union, Set.mem_union]
        right
        simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
          Finset.mem_coe, Subtype.exists]
        exact ⟨v, hv_c, hvY', rfl⟩
    · right
      obtain ⟨v, hvQ, hvY⟩ := hinterQ
      exact ⟨v, hvQ, Finset.mem_coe.mpr (Finset.mem_union_left _ hvY)⟩

lemma IsPretransversal.union_induce {M : Graph W F} {G : SimpleGraph V}
    [DecidableEq V] (hM : M.Connected) {X Y : Finset V}
    (hXY : IsPretransversal M G X Y)
    {X' Y' : Finset ↥((X : Set V)ᶜ)}
    (hX'Y' : IsPretransversalWith (Nat.card V) M (G.induce (X : Set V)ᶜ) X' Y') :
    IsPretransversal M G
      (X ∪ X'.map (Function.Embedding.subtype _))
      (Y ∪ Y'.map (Function.Embedding.subtype _)) :=
  IsPretransversalWith.union_induce hM hXY hX'Y'

end Pretransversals

section NonVacuityExamples

/-- Path `0 - 1 - 2` in the complete graph on `Fin 3`. -/
def fin3Path02 : (⊤ : SimpleGraph (Fin 3)).Walk 0 2 :=
  SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
      SimpleGraph.Walk.nil)

/-- `fin3Path02` is a path. -/
lemma fin3Path02_isPath : fin3Path02.IsPath := by
  refine SimpleGraph.Walk.IsPath.mk' ?_
  decide

/-- Concrete `K2Graph`-subdivision witness in `⊤ : SimpleGraph (Fin 3)` given by the path
`0 - 1 - 2`. -/
def K2Graph_witness_fin3 :
    SubdivisionWitness K2Graph (⊤ : SimpleGraph (Fin 3)) fin3Path02.toSubgraph where
  branch i := if i = 0 then 0 else 2
  branch_inj := fun a _ b _ hab => by fin_cases a <;> fin_cases b <;> simp_all
  branch_mem w _ := by
    fin_cases w <;> simp [fin3Path02]
  ep _ := (0, 1)
  ep_isLink _ _ := by simp [K2Graph]
  edgeWalk _ _ := fin3Path02
  edgeWalk_isPath_or_isCycle _ _ := ⟨fun _ => fin3Path02_isPath, fun h => by simp at h⟩
  edgeWalk_branch _ _ w _ _ := by fin_cases w <;> simp
  edgeWalk_internal_disjoint := fun e₁ _ e₂ _ hne => (hne (Subsingleton.elim e₁ e₂)).elim
  edgeWalk_edge_disjoint := fun e₁ _ e₂ _ hne => (hne (Subsingleton.elim e₁ e₂)).elim
  subgraph_eq := by
    refine le_antisymm ?_ ?_
    · exact le_trans
        (le_iSup (fun e : E(K2Graph) => fin3Path02.toSubgraph) ⟨(), Set.mem_univ ()⟩)
        le_sup_right
    · refine sup_le (iSup_le fun w => ?_) (iSup_le fun _ => le_rfl)
      rcases w with ⟨w, _⟩
      rw [SimpleGraph.singletonSubgraph_le_iff, SimpleGraph.Walk.mem_verts_toSubgraph]
      fin_cases w <;> simp [fin3Path02]

/-- Triangle `0 - 1 - 2 - 0` in the complete graph on `Fin 3`. -/
def fin3Cycle012 : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
  SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0)
        SimpleGraph.Walk.nil))

/-- `fin3Cycle012` is a cycle. -/
lemma fin3Cycle012_isCycle : fin3Cycle012.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨by decide⟩, by simp [fin3Cycle012], by decide⟩

/-- Concrete `C1Graph`-subdivision witness in `⊤ : SimpleGraph (Fin 3)` given by the triangle
`0 - 1 - 2 - 0`. -/
def C1Graph_witness_fin3 :
    SubdivisionWitness C1Graph (⊤ : SimpleGraph (Fin 3)) fin3Cycle012.toSubgraph where
  branch _ := 0
  branch_inj := fun _ _ _ _ _ => Subsingleton.elim _ _
  branch_mem _ _ := SimpleGraph.Walk.start_mem_verts_toSubgraph fin3Cycle012
  ep _ := ((), ())
  ep_isLink _ _ := by simp [C1Graph]
  edgeWalk _ _ := fin3Cycle012
  edgeWalk_isPath_or_isCycle _ _ := ⟨fun h => (h rfl).elim, fun _ => fin3Cycle012_isCycle⟩
  edgeWalk_branch _ _ _ _ _ := Or.inl rfl
  edgeWalk_internal_disjoint := fun e₁ _ e₂ _ hne => (hne (Subsingleton.elim e₁ e₂)).elim
  edgeWalk_edge_disjoint := fun e₁ _ e₂ _ hne => (hne (Subsingleton.elim e₁ e₂)).elim
  subgraph_eq := by
    refine le_antisymm ?_ ?_
    · exact le_trans
        (le_iSup (fun e : E(C1Graph) => fin3Cycle012.toSubgraph) ⟨(), Set.mem_univ ()⟩)
        le_sup_right
    · refine sup_le (iSup_le fun _ => ?_) (iSup_le fun _ => le_rfl)
      rw [SimpleGraph.singletonSubgraph_le_iff]
      exact SimpleGraph.Walk.start_mem_verts_toSubgraph fin3Cycle012

end NonVacuityExamples

end Papers.arxiv_2305_05045
