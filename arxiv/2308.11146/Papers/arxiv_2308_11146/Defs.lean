module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, Adrian Dumitrescu, Andrzej Lingas,
   "Finding Small Complete Subgraphs Efficiently", arXiv:2308.11146,
   https://arxiv.org/abs/2308.11146. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.Graph.CycleMatroid
import PaperLib.Combinatorics.Graph.TreePacking
import PaperLib.Combinatorics.Matroid.Intersection
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Graph Arboricity, Nash–Williams Criterion, Degeneracy, and Minimum-Degree Edge Sums

This module formalizes the graph-theoretic preliminaries from Section 1 (`sec:intro`, lines
278–298) and the edge function `f(e)` and sum `F(G)` from Section 2.1 (`eq:f`, lines 456–460) of
Chen, Dumitrescu, and Lingas, *Finding Small Complete Subgraphs Efficiently* (`arXiv:2308.11146`).

## Main definitions

* `Papers.arxiv_2308_11146.IsForestPartition`: edge-disjoint decomposition of a simple graph into
  `k` forests.
* `Papers.arxiv_2308_11146.arboricity`: graph arboricity `α(G)`, the minimum number of
  edge-disjoint forests partitioning `E(G)`.
* `Papers.arxiv_2308_11146.IsAcyclicOrientation` and
  `Papers.arxiv_2308_11146.HasAcyclicOrientationOutDegLe`: acyclic orientations of a simple graph
  and bounded out-degree characterizations of degeneracy.
* `Papers.arxiv_2308_11146.completeBipartite`: complete bipartite graph `K_{a, b}` on
  `Fin a ⊕ Fin b`.
* `Papers.arxiv_2308_11146.edgeMinDeg` and `Papers.arxiv_2308_11146.edgeMinDegSum`:
  `f(uv) = min(deg(u), deg(v))` and `F(G) = ∑_{e ∈ E(G)} f(e)`.

## Main results

* `Papers.arxiv_2308_11146.theorem_1_nashWilliams_multigraph`: Theorem 1 (`thm:k-forests`,
  Nash–Williams 1964; Tutte 1961) for finite loopless multigraphs.
* `Papers.arxiv_2308_11146.nashWilliams_simpleGraph`: simple-graph Nash–Williams criterion.
* `Papers.arxiv_2308_11146.arboricity_completeGraph`: `α(K_n) = ⌈n / 2⌉` for `n ≥ 2` (line 281).
* `Papers.arxiv_2308_11146.orientationDegeneracy_eq_degeneracy`,
  `Papers.arxiv_2308_11146.arboricity_le_degeneracy`, and
  `Papers.arxiv_2308_11146.degeneracy_le_two_mul_arboricity_sub_one`:
  `α(G) ≤ d(G) ≤ 2 α(G) - 1` (lines 290–294).
* `Papers.arxiv_2308_11146.cliqueFinset_three_completeBipartite` and
  `Papers.arxiv_2308_11146.arboricity_balancedCompleteBipartite_ge`: high-arboricity
  triangle-free complete bipartite graphs (lines 296–298).
-/

public section

open Finset Set
open scoped Function Graph SimpleGraph

namespace Papers.arxiv_2308_11146

/-! ### 1. Forest Partitions and Arboricity -/

section Arboricity

variable {V : Type*}

/-- A simple graph `G` admits a `k`-forest partition (`IsForestPartition G k`) if `G` is the
edge-disjoint union of `k` acyclic spanning subgraphs (forests). -/
def IsForestPartition (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Fin k → SimpleGraph V,
    (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
      Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)

/-- Characterization of `IsForestPartition`. -/
theorem isForestPartition_iff {G : SimpleGraph V} {k : ℕ} :
    IsForestPartition G k ↔
      ∃ F : Fin k → SimpleGraph V,
        (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := Iff.rfl

/-- The **arboricity** `α(G)` of a simple graph `G`: the minimum number of pairwise edge-disjoint
forests into which `E(G)` can be partitioned. -/
noncomputable def arboricity (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsForestPartition G k}

/-- Monotonicity of `IsForestPartition` in the number of forests. -/
theorem IsForestPartition.mono {G : SimpleGraph V} {k m : ℕ} (h : IsForestPartition G k)
    (hkm : k ≤ m) : IsForestPartition G m := by
  obtain ⟨F, hAcyc, hLe, hSup, hDisj⟩ := h
  refine ⟨fun i ↦ if hi : i.val < k then F ⟨i.val, hi⟩ else ⊥, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · exact hAcyc ⟨i.val, hi⟩
    · exact SimpleGraph.isAcyclic_bot
  · intro i
    dsimp only
    split_ifs with hi
    · exact hLe ⟨i.val, hi⟩
    · exact bot_le
  · ext u v
    rw [SimpleGraph.iSup_adj, ← hSup, SimpleGraph.iSup_adj]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hlt
      · exact ⟨⟨i.val, hlt⟩, hi⟩
      · simp at hi
    · rintro ⟨j, hj⟩
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hkm⟩, ?_⟩
      simp [j.isLt, hj]
  · intro i j hij
    dsimp only
    split_ifs with hi hj hj
    · exact hDisj fun heq ↦ hij (Fin.ext (by simpa using congrArg Fin.val heq))
    · simp
    · simp
    · simp

/-- Monotonicity of `IsForestPartition` with respect to subgraphs. -/
theorem IsForestPartition.anti_graph {G H : SimpleGraph V} {k : ℕ} (h : IsForestPartition G k)
    (hHG : H ≤ G) : IsForestPartition H k := by
  obtain ⟨F, hAcyc, hLe, hSup, hDisj⟩ := h
  refine ⟨fun i ↦ F i ⊓ H, ?_, fun i ↦ inf_le_right, ?_, ?_⟩
  · intro i
    exact (hAcyc i).anti inf_le_left
  · ext u v
    rw [SimpleGraph.iSup_adj]
    constructor
    · rintro ⟨i, -, huv⟩
      exact huv
    · intro huv
      have huvG : G.Adj u v := hHG huv
      rw [← hSup, SimpleGraph.iSup_adj] at huvG
      obtain ⟨i, hi⟩ := huvG
      exact ⟨i, hi, huv⟩
  · intro i j hij
    exact (hDisj hij).mono (SimpleGraph.edgeSet_mono inf_le_left)
      (SimpleGraph.edgeSet_mono inf_le_left)

/-- The empty graph admits a `0`-forest partition. -/
theorem isForestPartition_bot (V : Type*) : IsForestPartition (⊥ : SimpleGraph V) 0 := by
  refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_, fun i ↦ i.elim0⟩
  simp

/-- Every finite simple graph admits a forest partition into `G.edgeFinset.card` single-edge
forests. -/
theorem exists_isForestPartition_of_finite [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, IsForestPartition G k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let eEquiv : Fin G.edgeFinset.card ≃ G.edgeFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)).symm
  refine ⟨G.edgeFinset.card, fun i ↦ SimpleGraph.fromEdgeSet {(eEquiv i).1}, ?_, ?_, ?_, ?_⟩
  · intro i u c hc
    have hsub : c.edges.toFinset ⊆ {(eEquiv i).1} := by
      intro e he
      have he' := c.edges_subset_edgeSet (List.mem_toFinset.mp he)
      rw [SimpleGraph.edgeSet_fromEdgeSet] at he'
      exact Finset.mem_singleton.mpr he'.1
    have hcard : c.edges.toFinset.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnd : c.edges.Nodup := hc.edges_nodup
    have hcl : c.edges.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hnd, SimpleGraph.Walk.length_edges]
    omega
  · intro i u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    have hmem : s(u, v) ∈ G.edgeFinset := huv.1 ▸ (eEquiv i).2
    exact SimpleGraph.mem_edgeFinset.mp hmem
  · ext u v
    rw [SimpleGraph.iSup_adj]
    constructor
    · rintro ⟨i, hi⟩
      rw [SimpleGraph.fromEdgeSet_adj] at hi
      exact SimpleGraph.mem_edgeFinset.mp (hi.1 ▸ (eEquiv i).2)
    · intro huv
      refine ⟨eEquiv.symm ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv⟩, ?_⟩
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨by simp, huv.ne⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hei hej
    have heq : eEquiv i = eEquiv j := Subtype.ext (hei.1.symm.trans hej.1)
    exact hij (eEquiv.injective heq)

/-- Every finite simple graph has a forest partition into `arboricity G` forests. -/
theorem isForestPartition_arboricity [Finite V] (G : SimpleGraph V) :
    IsForestPartition G (arboricity G) :=
  Nat.sInf_mem (s := {k : ℕ | IsForestPartition G k}) (exists_isForestPartition_of_finite G)

/-- For a finite simple graph, `arboricity G ≤ k` iff `G` admits a `k`-forest partition. -/
theorem arboricity_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    arboricity G ≤ k ↔ IsForestPartition G k :=
  ⟨fun h ↦ (isForestPartition_arboricity G).mono h, fun h ↦ Nat.sInf_le h⟩

/-- If `G` admits a `k`-forest partition, then `arboricity G ≤ k`. -/
theorem arboricity_le_of_isForestPartition {G : SimpleGraph V} {k : ℕ}
    (h : IsForestPartition G k) : arboricity G ≤ k :=
  Nat.sInf_le h

/-- The empty graph has arboricity `0`. -/
@[simp]
theorem arboricity_bot (V : Type*) : arboricity (⊥ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (isForestPartition_bot V))

/-- A finite simple graph has arboricity `0` iff it is empty. -/
theorem arboricity_eq_zero_iff [Finite V] {G : SimpleGraph V} :
    arboricity G = 0 ↔ G = ⊥ := by
  constructor
  · intro h
    obtain ⟨F, -, -, hSup, -⟩ := h ▸ isForestPartition_arboricity G
    rw [← hSup]
    simp
  · rintro rfl
    exact arboricity_bot V

/-- Arboricity is monotone under taking subgraphs. -/
@[gcongr]
theorem arboricity_mono [Finite V] {G H : SimpleGraph V} (h : H ≤ G) :
    arboricity H ≤ arboricity G :=
  arboricity_le_iff.mpr ((isForestPartition_arboricity G).anti_graph h)

/-- Pulling back a forest partition along an injective graph homomorphism preserves acyclicity. -/
theorem IsForestPartition.comap_of_injective {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (h : IsForestPartition H k) (f : G →g H) (hf : Function.Injective f) :
    IsForestPartition G k := by
  obtain ⟨F, hAcyc, hLe, hSup, hDisj⟩ := h
  refine ⟨fun i ↦ (F i).comap f ⊓ G, ?_, fun i ↦ inf_le_right, ?_, ?_⟩
  · intro i
    refine SimpleGraph.IsAcyclic.anti inf_le_left ?_
    intro u c hc
    have hmap : (c.map (SimpleGraph.Hom.comap f (F i))).IsCycle := hc.map hf
    exact hAcyc i (c.map (SimpleGraph.Hom.comap f (F i))) hmap
  · ext u v
    rw [SimpleGraph.iSup_adj]
    constructor
    · rintro ⟨i, -, huv⟩
      exact huv
    · intro huv
      have hfuv : (⨆ i, F i).Adj (f u) (f v) := hSup.symm ▸ f.map_rel huv
      rw [SimpleGraph.iSup_adj] at hfuv
      obtain ⟨i, hi⟩ := hfuv
      exact ⟨i, hi, huv⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at hei hej
      have h1 : s(f u, f v) ∈ (F i).edgeSet := hei.1
      have h2 : s(f u, f v) ∈ (F j).edgeSet := hej.1
      exact Set.disjoint_left.mp (hDisj hij) h1 h2

/-- Arboricity is monotone under injective graph homomorphisms (in particular embeddings). -/
theorem arboricity_le_of_hom_injective {W : Type*} [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f) :
    arboricity G ≤ arboricity H :=
  arboricity_le_of_isForestPartition
    ((isForestPartition_arboricity H).comap_of_injective f hf)

end Arboricity

/-! ### 2. Theorem 1 (Nash–Williams 1964; Tutte 1961) -/

section NashWilliams

variable {α β : Type*}

private lemma ncard_edgeSet_induce_eq_zero_of_ncard_le_one (G : Graph α β) [G.Loopless]
    {U : Set α} (hUfin : U.Finite) (hU : U.ncard ≤ 1) :
    E(G.induce U).ncard = 0 := by
  have hemp : E(G.induce U) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro e he
    rw [Graph.edgeSet_induce] at he
    obtain ⟨x, y, hlink, hx, hy⟩ := he
    have hxy : x = y := (Set.ncard_le_one_iff hUfin).mp hU hx hy
    subst hxy
    exact G.not_isLoopAt e x hlink
  rw [hemp, Set.ncard_empty]

private lemma cycleMatroid_rk_induce_le (G : Graph α β) [Finite V(G)]
    {U : Set α} (hU : U ⊆ V(G)) (hUne : U.Nonempty) :
    G.cycleMatroid.rk E(G.induce U) ≤ U.ncard - 1 := by
  classical
  let H : Graph α β := G.restrict E(G.induce U)
  have hVH : V(H) = V(G) := Graph.vertexSet_restrict G _
  have hVfin : V(G).Finite := Set.toFinite V(G)
  rw [G.cycleMatroid_rk_eq E(G.induce U)]
  have hcomp_outside : ∀ v : α, (hv : v ∈ V(G) \ U) →
      V((H.connectedComponentOf v (by rw [hVH]; exact hv.1)).1) = {v} := by
    intro v hv
    ext w
    rw [Graph.mem_vertexSet_connectedComponentOf_iff (by rw [hVH]; exact hv.1),
      Set.mem_singleton_iff]
    constructor
    · intro hr
      obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr
      cases p with
      | nil => rfl
      | cons _ he =>
        exfalso
        have heU : _ ∈ E(G.induce U) := he.1
        rw [Graph.edgeSet_induce] at heU
        obtain ⟨x, y, hlink, hx, hy⟩ := heU
        have hmem := Graph.IsLink.eq_and_eq_or_eq_and_eq he.2 hlink
        rcases hmem with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hv.2 hx
        · exact hv.2 hy
    · rintro rfl
      exact Graph.Reachable.refl (by rw [hVH]; exact hv.1)
  obtain ⟨u₀, hu₀⟩ := hUne
  have hU_ne_comp : ∀ v : α, (hv : v ∈ V(G) \ U) →
      H.connectedComponentOf v (by rw [hVH]; exact hv.1) ≠
        H.connectedComponentOf u₀ (by rw [hVH]; exact hU hu₀) := by
    intro v hv heq
    have hu₀_in : u₀ ∈ V((H.connectedComponentOf v (by rw [hVH]; exact hv.1)).1) := by
      rw [heq]
      exact Graph.mem_vertexSet_connectedComponentOf_self (by rw [hVH]; exact hU hu₀)
    rw [hcomp_outside v hv, Set.mem_singleton_iff] at hu₀_in
    exact hv.2 (hu₀_in ▸ hu₀)
  let compOf : V(G) → H.ConnectedComponent :=
    fun v ↦ H.connectedComponentOf v.1 (by rw [hVH]; exact v.2)
  have hinj : Set.InjOn compOf {v : V(G) | v.1 ∉ U} := by
    intro v hv w hw heq
    have hw_in : w.1 ∈ V((compOf v).1) := by
      rw [heq]
      exact Graph.mem_vertexSet_connectedComponentOf_self (by rw [hVH]; exact w.2)
    change w.1 ∈ V((H.connectedComponentOf v.1 (by rw [hVH]; exact v.2)).1) at hw_in
    rw [hcomp_outside v.1 ⟨v.2, hv⟩, Set.mem_singleton_iff] at hw_in
    exact Subtype.ext hw_in.symm
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  have _ : Finite V(H) := by rw [hVH]; infer_instance
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let S : Finset H.ConnectedComponent :=
    (Finset.univ.filter fun v : V(G) ↦ v.1 ∉ U).image compOf
  let c₀ : H.ConnectedComponent := H.connectedComponentOf u₀ (by rw [hVH]; exact hU hu₀)
  have hc₀_notMem : c₀ ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    intro v hv
    exact hU_ne_comp v.1 ⟨v.2, hv⟩
  have hS_card : S.card = (Finset.univ.filter fun v : V(G) ↦ v.1 ∉ U).card :=
    Finset.card_image_of_injOn fun v hv w hw heq ↦
      hinj (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2 heq
  have hcc_ge : S.card + 1 ≤ H.componentCount := by
    rw [← H.ncard_componentPartition]
    have hsub : ((insert c₀ S : Finset H.ConnectedComponent).image fun c ↦ V(c.1) : Set (Set α)) ⊆
        H.componentPartition := by
      intro A hA
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨c, -, rfl⟩
      exact H.mem_componentPartition_iff.mpr ⟨c, rfl⟩
    have hinjC : Set.InjOn (fun c : H.ConnectedComponent ↦ V(c.1))
        ((insert c₀ S : Finset H.ConnectedComponent) : Set H.ConnectedComponent) := by
      intro c₁ _ c₂ _ heq
      obtain ⟨v, hv⟩ := c₁.property.nonempty
      have hEq : V(c₁.1) = V(c₂.1) := heq
      exact Graph.ConnectedComponent.eq_of_mem_of_mem hv (hEq ▸ hv)
    have hcard_img : ((insert c₀ S).image fun c ↦ V(c.1)).card = (insert c₀ S).card :=
      Finset.card_image_of_injOn hinjC
    rw [← Finset.card_insert_of_notMem hc₀_notMem, ← hcard_img, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub H.isVertexPartition_componentPartition.finite
  have hfilter_add :
      (Finset.univ.filter fun v : V(G) ↦ v.1 ∉ U).card +
        (Finset.univ.filter fun v : V(G) ↦ v.1 ∈ U).card = Fintype.card V(G) := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V(G)))
      (p := fun v : V(G) ↦ v.1 ∈ U)
    rw [Finset.card_univ] at h
    omega
  have hU_card : (Finset.univ.filter fun v : V(G) ↦ v.1 ∈ U).card = U.ncard := by
    rw [← Set.ncard_coe_finset]
    have hbij : Set.BijOn (fun v : V(G) ↦ v.1)
        ((Finset.univ.filter fun v : V(G) ↦ v.1 ∈ U : Finset V(G)) : Set V(G)) U := by
      refine ⟨fun v hv ↦ (Finset.mem_filter.mp hv).2,
        fun _ _ _ _ h ↦ Subtype.ext h,
        fun u hu ↦ ⟨⟨u, hU hu⟩, by simp [hu], rfl⟩⟩
    exact hbij.ncard_eq
  have hV_card : V(G).ncard = Fintype.card V(G) := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hHcc : (G.restrict E(G.induce U)).componentCount = H.componentCount := rfl
  rw [hHcc]
  omega

/-- **Theorem 1 (`thm:k-forests`, Nash–Williams 1964; Tutte 1961)**: a finite loopless multigraph
`G` can be partitioned into `k` pairwise edge-disjoint forests if and only if every vertex subset
`U ⊆ V(G)` with `2 ≤ U.ncard` (equivalently every nonempty `U ⊆ V(G)`) induces at most
`k * (U.ncard - 1)` edges. -/
theorem theorem_1_nashWilliams_multigraph (G : Graph α β)
    [Finite V(G)] [Finite E(G)] [G.Loopless] (k : ℕ) :
    (∃ Fs : Fin k → Set β,
        (∀ i, Fs i ⊆ E(G) ∧ (G.restrict (Fs i)).IsForest) ∧
        Pairwise (Disjoint on Fs) ∧ ⋃ i, Fs i = E(G)) ↔
      ∀ U ⊆ V(G), 2 ≤ U.ncard → E(G.induce U).ncard ≤ k * (U.ncard - 1) := by
  have hcov_iff :
      (∃ Fs : Fin k → Set β,
          (∀ i, Fs i ⊆ E(G) ∧ (G.restrict (Fs i)).IsForest) ∧
          Pairwise (Disjoint on Fs) ∧ ⋃ i, Fs i = E(G)) ↔
        ∀ X ⊆ E(G), X.ncard ≤ k * G.cycleMatroid.rk X := by
    have hdisj_iff :
        (∃ Fs : Fin k → Set β,
            (∀ i, G.cycleMatroid.Indep (Fs i)) ∧ Pairwise (Disjoint on Fs) ∧
              ⋃ i, Fs i = G.cycleMatroid.E) ↔
          (∃ Fs : Fin k → Set β,
            (∀ i, G.cycleMatroid.Indep (Fs i)) ∧ ⋃ i, Fs i = G.cycleMatroid.E) := by
      constructor
      · rintro ⟨Fs, hInd, -, hUn⟩
        exact ⟨Fs, hInd, hUn⟩
      · intro h
        have hmul : (G.cycleMatroid.mulUnion k).Indep G.cycleMatroid.E := by
          rw [Matroid.mulUnion_indep_iff]
          obtain ⟨Fs, hInd, hUn⟩ := h
          exact ⟨Fs, hInd, hUn.symm⟩
        obtain ⟨Fs, hInd, hDisj, hUn⟩ :=
          (Matroid.mulUnion_indep_iff_pairwiseDisjoint G.cycleMatroid).mp hmul
        exact ⟨Fs, hInd, hDisj, hUn.symm⟩
    have h1 := hdisj_iff.trans (Matroid.exists_indep_iUnion_eq_ground_iff G.cycleMatroid k)
    simpa [G.cycleMatroid_ground, G.cycleMatroid_indep_iff] using h1
  rw [hcov_iff]
  constructor
  · intro h U hU h2
    have hUne : U.Nonempty := (Set.ncard_pos ((Set.toFinite V(G)).subset hU)).mp (by omega)
    exact (h E(G.induce U) (G.induce_le hU).edgeSet_mono).trans
      (Nat.mul_le_mul_left k (cycleMatroid_rk_induce_le G hU hUne))
  · intro hind X hXE
    classical
    let H : Graph α β := G.restrict X
    have hVH : V(H) = V(G) := Graph.vertexSet_restrict G X
    have hEH : E(H) = X := by rw [Graph.edgeSet_restrict, Set.inter_eq_right.mpr hXE]
    have _ : Finite V(H) := by rw [hVH]; infer_instance
    have hVfin : V(G).Finite := Set.toFinite V(G)
    have hEfin : E(G).Finite := Set.toFinite E(G)
    let P : Set (Set α) := H.componentPartition
    have hP : H.IsVertexPartition P := H.isVertexPartition_componentPartition
    have hPfin : P.Finite := hP.finite
    let s : Finset (Set α) := hPfin.toFinset
    have hXsub : X ⊆ ⋃ S ∈ s, E(G.induce S) := by
      intro e heX
      obtain ⟨x, y, hlinkH⟩ := Graph.exists_isLink_of_mem_edgeSet (hEH ▸ heX)
      have hlinkG : G.IsLink e x y := ((G.restrict_isLink X e x y).mp hlinkH).2
      let C : H.ConnectedComponent := H.connectedComponentOf x hlinkH.left_mem
      have hxC : x ∈ V(C.1) := Graph.mem_vertexSet_connectedComponentOf_self hlinkH.left_mem
      have hyC : y ∈ V(C.1) :=
        (Graph.mem_vertexSet_connectedComponentOf_iff hlinkH.left_mem).mpr hlinkH.reachable
      have hCS : V(C.1) ∈ s :=
        hPfin.mem_toFinset.mpr (H.mem_componentPartition_iff.mpr ⟨C, rfl⟩)
      exact Set.mem_biUnion hCS (by rw [Graph.edgeSet_induce]; exact ⟨x, y, hlinkG, hxC, hyC⟩)
    have hncard_le : X.ncard ≤ ∑ S ∈ s, E(G.induce S).ncard := by
      have hfin_u : (⋃ S ∈ s, E(G.induce S)).Finite :=
        s.finite_toSet.biUnion fun S hS ↦
          hEfin.subset ((G.induce_le ((hP.subset_vertexSet (hPfin.mem_toFinset.mp hS)).trans
            hVH.subset)).edgeSet_mono)
      refine (Set.ncard_le_ncard hXsub hfin_u).trans ?_
      clear hXsub hfin_u
      induction s using Finset.induction_on with
      | empty => simp
      | @insert A t hAt ih =>
        rw [Finset.sum_insert hAt, Finset.set_biUnion_insert]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    have hcomp_bound : ∀ S ∈ s, E(G.induce S).ncard ≤ k * (S.ncard - 1) := by
      intro S hS
      have hSV : S ⊆ V(G) :=
        (hP.subset_vertexSet (hPfin.mem_toFinset.mp hS)).trans hVH.subset
      rcases le_or_gt 2 S.ncard with h2 | hlt
      · exact hind S hSV h2
      · rw [ncard_edgeSet_induce_eq_zero_of_ncard_le_one G (hVfin.subset hSV) (by omega)]
        exact Nat.zero_le _
    have hsum_V : ∑ S ∈ s, S.ncard = V(G).ncard := by
      have hunionV : (⋃ S ∈ s, S) = V(G) := by
        rw [← hVH, ← hP.sUnion_eq, Set.sUnion_eq_biUnion]
        ext x; simp [s, hPfin.mem_toFinset]
      have hfinS : ∀ S ∈ s, S.Finite := fun S hS ↦
        hVfin.subset ((hP.subset_vertexSet (hPfin.mem_toFinset.mp hS)).trans hVH.subset)
      have hdisjS : (s : Set (Set α)).PairwiseDisjoint id := by
        have hcoe : (s : Set (Set α)) = P := hPfin.coe_toFinset
        rw [hcoe]
        exact hP.pairwiseDisjoint
      rw [← hunionV]
      clear hunionV
      revert hfinS hdisjS
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert A t hAt ih =>
        intro hfinS hdisjS
        rw [Finset.sum_insert hAt, Finset.set_biUnion_insert]
        have hfinA : A.Finite := hfinS A (Finset.mem_insert_self A t)
        have hfinT : ∀ B ∈ t, B.Finite := fun B hB ↦ hfinS B (Finset.mem_insert_of_mem hB)
        have hdisjA : Disjoint A (⋃ B ∈ t, B) := by
          rw [Set.disjoint_iUnion₂_right]
          intro B hBt
          have hne : A ≠ B := fun h ↦ hAt (h ▸ hBt)
          exact hdisjS (Finset.mem_coe.mpr (Finset.mem_insert_self A t))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hBt)) hne
        rw [Set.ncard_union_eq hdisjA hfinA (t.finite_toSet.biUnion hfinT)]
        congr 1
        exact ih hfinT (hdisjS.subset (Finset.coe_subset.mpr (Finset.subset_insert A t)))
    have hsum_sub : ∑ S ∈ s, (S.ncard - 1) = G.cycleMatroid.rk X := by
      rw [G.cycleMatroid_rk_eq X]
      have hpos : ∀ S ∈ s, 1 ≤ S.ncard := fun S hS ↦
        Nat.one_le_iff_ne_zero.mpr
          ((Set.ncard_pos (hVfin.subset ((hP.subset_vertexSet
            (hPfin.mem_toFinset.mp hS)).trans hVH.subset))).mpr
            (hP.nonempty_of_mem (hPfin.mem_toFinset.mp hS))).ne'
      have hadd : (∑ S ∈ s, (S.ncard - 1)) + s.card = ∑ S ∈ s, S.ncard := by
        have h1 : s.card = ∑ _ ∈ s, 1 := by simp
        rw [h1, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S hS ↦ Nat.sub_add_cancel (hpos S hS)
      have hcard_eq : s.card = (G.restrict X).componentCount := by
        rw [← H.ncard_componentPartition, ← Set.ncard_coe_finset s, hPfin.coe_toFinset]
      rw [hsum_V, hcard_eq] at hadd
      omega
    calc X.ncard ≤ ∑ S ∈ s, E(G.induce S).ncard := hncard_le
      _ ≤ ∑ S ∈ s, k * (S.ncard - 1) := Finset.sum_le_sum hcomp_bound
      _ = k * ∑ S ∈ s, (S.ncard - 1) := (Finset.mul_sum _ _ _).symm
      _ = k * G.cycleMatroid.rk X := by rw [hsum_sub]

private lemma restrict_ofSimpleGraph_eq_ofSimpleGraph_fromEdgeSet {V : Type*} {G : SimpleGraph V}
    {A : Set (Sym2 V)} (hA : A ⊆ G.edgeSet) :
    (Graph.ofSimpleGraph G).restrict A = Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet A) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink,
    SimpleGraph.edgeSet_fromEdgeSet_of_subset hA]
  exact ⟨fun ⟨heA, he_eq, _⟩ ↦ ⟨he_eq, heA⟩, fun ⟨he_eq, heA⟩ ↦ ⟨heA, he_eq, hA heA⟩⟩

/-- Simple-graph specialization of Theorem 1 (Nash–Williams): a finite simple graph `G` decomposes
into `k` pairwise edge-disjoint forests iff every subset `U` of at least `2` vertices induces at
most `k * (U.card - 1)` edges. -/
theorem nashWilliams_simpleGraph {V : Type*} [Finite V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    IsForestPartition G k ↔
      ∀ U : Finset V, 2 ≤ U.card → #(G.induce (U : Set V)).edgeFinset ≤ k * (U.card - 1) := by
  classical
  let MG : Graph V (Sym2 V) := Graph.ofSimpleGraph G
  have hMG_loopless : MG.Loopless := by
    refine ⟨fun e x hx ↦ ?_⟩
    have hlink : MG.IsLink e x x := Graph.isLink_self_iff.mpr hx
    rw [Graph.ofSimpleGraph_isLink] at hlink
    exact G.loopless.irrefl x (G.mem_edgeSet.mp (hlink.1 ▸ hlink.2))
  have : Finite V(MG) := by rw [Graph.vertexSet_ofSimpleGraph]; exact inferInstance
  have : Finite E(MG) := by rw [Graph.edgeSet_ofSimpleGraph]; exact Set.toFinite _
  have hpart_iff :
      IsForestPartition G k ↔
        ∃ Fs : Fin k → Set (Sym2 V),
          (∀ i, Fs i ⊆ E(MG) ∧ (MG.restrict (Fs i)).IsForest) ∧
          Pairwise (Disjoint on Fs) ∧ ⋃ i, Fs i = E(MG) := by
    constructor
    · rintro ⟨F, hAcyc, hLe, hSup, hDisj⟩
      refine ⟨fun i ↦ (F i).edgeSet, fun i ↦ ?_, hDisj, ?_⟩
      · have hsub : (F i).edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono (hLe i)
        refine ⟨by rwa [Graph.edgeSet_ofSimpleGraph], ?_⟩
        rw [restrict_ofSimpleGraph_eq_ofSimpleGraph_fromEdgeSet hsub,
          SimpleGraph.fromEdgeSet_edgeSet, Graph.isForest_ofSimpleGraph_iff]
        exact hAcyc i
      · rw [Graph.edgeSet_ofSimpleGraph, ← SimpleGraph.edgeSet_iSup, hSup]
    · rintro ⟨Fs, hFs, hDisj, hUn⟩
      refine ⟨fun i ↦ SimpleGraph.fromEdgeSet (Fs i), ?_, ?_, ?_, ?_⟩
      · intro i
        have hsub : Fs i ⊆ G.edgeSet := by
          simpa [MG, Graph.edgeSet_ofSimpleGraph] using (hFs i).1
        have hFor := (hFs i).2
        rw [restrict_ofSimpleGraph_eq_ofSimpleGraph_fromEdgeSet hsub,
          Graph.isForest_ofSimpleGraph_iff] at hFor
        exact hFor
      · intro i u v huv
        have hsub : Fs i ⊆ G.edgeSet := by
          simpa [MG, Graph.edgeSet_ofSimpleGraph] using (hFs i).1
        exact G.mem_edgeSet.mp (hsub ((SimpleGraph.fromEdgeSet_adj (Fs i)).mp huv).1)
      · apply SimpleGraph.edgeSet_injective
        rw [SimpleGraph.edgeSet_iSup]
        refine (Set.iUnion_congr (t := Fs) fun i ↦ ?_).trans ?_
        · have hsub : Fs i ⊆ G.edgeSet := by
            simpa [MG, Graph.edgeSet_ofSimpleGraph] using (hFs i).1
          exact SimpleGraph.edgeSet_fromEdgeSet_of_subset hsub
        · simpa [MG, Graph.edgeSet_ofSimpleGraph] using hUn
      · intro i j hij
        have hi : Fs i ⊆ G.edgeSet := by
          simpa [MG, Graph.edgeSet_ofSimpleGraph] using (hFs i).1
        have hj : Fs j ⊆ G.edgeSet := by
          simpa [MG, Graph.edgeSet_ofSimpleGraph] using (hFs j).1
        rw [SimpleGraph.edgeSet_fromEdgeSet_of_subset hi,
          SimpleGraph.edgeSet_fromEdgeSet_of_subset hj]
        exact hDisj hij
  rw [hpart_iff, theorem_1_nashWilliams_multigraph MG k]
  have hedge_eq : ∀ U : Finset V,
      E(MG.induce (U : Set V)).ncard = #(G.induce (U : Set V)).edgeFinset := by
    intro U
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    have hbij : Set.BijOn (Sym2.map Subtype.val)
        (G.induce (U : Set V)).edgeSet E(MG.induce (U : Set V)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
          rw [Graph.edgeSet_induce]
          exact ⟨x.1, y.1, ⟨rfl, G.mem_edgeSet.mpr he⟩, x.2, y.2⟩
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective Subtype.val_injective heq
      · intro e he
        rw [Graph.edgeSet_induce] at he
        obtain ⟨x, y, hlink, hx, hy⟩ := he
        rw [Graph.ofSimpleGraph_isLink] at hlink
        refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, ?_⟩
        · rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
          exact G.mem_edgeSet.mp (hlink.1 ▸ hlink.2)
        · exact hlink.1.symm
    exact hbij.ncard_eq.symm
  constructor
  · intro h U hU
    rw [← hedge_eq U]
    have hcard : (U : Set V).ncard = U.card := Set.ncard_coe_finset U
    rw [← hcard]
    exact h (U : Set V) (by simp [MG]) (by omega)
  · intro h U _ hU2
    let Uf : Finset V := (Set.toFinite U).toFinset
    have hUf : (Uf : Set V) = U := (Set.toFinite U).coe_toFinset
    have hcard : Uf.card = U.ncard := by rw [← Set.ncard_coe_finset, hUf]
    rw [← hcard, ← hUf, hedge_eq Uf]
    exact h Uf (by omega)

/-- Arboricity upper-bound characterization via induced edge density (Nash–Williams). -/
theorem arboricity_le_iff_forall_induce {V : Type*} [Finite V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    arboricity G ≤ k ↔
      ∀ U : Finset V, 2 ≤ U.card → #(G.induce (U : Set V)).edgeFinset ≤ k * (U.card - 1) :=
  arboricity_le_iff.trans (nashWilliams_simpleGraph G k)

/-- Every finite simple graph `G` with `|V| ≥ 2` has at most `α(G) * (|V| - 1)` edges. -/
theorem card_edgeFinset_le_arboricity_mul_sub_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.edgeFinset ≤ arboricity G * (Fintype.card V - 1) := by
  classical
  rcases lt_or_ge (Fintype.card V) 2 with hlt | h2
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hbot : G = ⊥ := by
      ext u v
      simp [Subsingleton.elim u v]
    simp [hbot]
  · have h := (arboricity_le_iff_forall_induce G (arboricity G)).mp le_rfl Finset.univ
      (by simpa using h2)
    have hbij : #(G.induce (Finset.univ : Finset V)).edgeFinset = #G.edgeFinset := by
      let eEquiv : ((Finset.univ : Finset V) : Set V) ≃ V :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, by simp⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      let iso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
        { toEquiv := eEquiv
          map_rel_iff' := Iff.rfl }
      simpa only [SimpleGraph.edgeFinset, Set.toFinset_card] using
        Fintype.card_congr iso.mapEdgeSet
    rw [← hbij]
    simpa using h

/-- **Arboricity of the complete graph `K_n`** (`main.tex:281`): for `n ≥ 2`,
`α(K_n) = ⌈n / 2⌉ = (n + 1) / 2`. -/
theorem arboricity_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    arboricity (⊤ : SimpleGraph (Fin n)) = (n + 1) / 2 := by
  classical
  apply le_antisymm
  · rw [arboricity_le_iff_forall_induce]
    intro U hU
    have hcard : #((⊤ : SimpleGraph (Fin n)).induce (U : Set (Fin n))).edgeFinset =
        U.card.choose 2 := by
      have hiso : ((⊤ : SimpleGraph (Fin n)).induce (U : Set (Fin n))) ≃g
          (⊤ : SimpleGraph (Fin U.card)) :=
        { toEquiv := Fintype.equivFinOfCardEq (Fintype.card_coe U)
          map_rel_iff' := by
            intro a b
            simp [SimpleGraph.top_adj] }
      have h1 : #((⊤ : SimpleGraph (Fin n)).induce (U : Set (Fin n))).edgeFinset =
          #(⊤ : SimpleGraph (Fin U.card)).edgeFinset := by
        simpa only [SimpleGraph.edgeFinset, Set.toFinset_card] using
          Fintype.card_congr hiso.mapEdgeSet
      rw [h1, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    rw [hcard, Nat.choose_two_right]
    have hUn : U.card ≤ n := by simpa using Finset.card_le_univ U
    have hmul : U.card * (U.card - 1) ≤ 2 * (((n + 1) / 2) * (U.card - 1)) := by
      have hle : U.card ≤ 2 * ((n + 1) / 2) := by omega
      calc U.card * (U.card - 1) ≤ (2 * ((n + 1) / 2)) * (U.card - 1) :=
            Nat.mul_le_mul_right _ hle
        _ = 2 * (((n + 1) / 2) * (U.card - 1)) := by ring
    exact Nat.div_le_of_le_mul hmul
  · have h := card_edgeFinset_le_arboricity_mul_sub_one (⊤ : SimpleGraph (Fin n))
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
      Nat.choose_two_right] at h
    have hmul : n * (n - 1) ≤ 2 * (arboricity (⊤ : SimpleGraph (Fin n)) * (n - 1)) := by
      have heven : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
      have h2 := Nat.mul_le_mul_left 2 h
      rwa [Nat.mul_div_cancel' heven] at h2
    have hpos : 0 < n - 1 := by omega
    have hle : n ≤ 2 * arboricity (⊤ : SimpleGraph (Fin n)) := by
      have : n * (n - 1) ≤ (2 * arboricity (⊤ : SimpleGraph (Fin n))) * (n - 1) := by
        linarith
      exact Nat.le_of_mul_le_mul_right this hpos
    omega

/-- For `n ≤ 1`, the complete graph `K_n` has no edges and hence arboricity `0`. -/
theorem arboricity_completeGraph_le_one {n : ℕ} (hn : n ≤ 1) :
    arboricity (⊤ : SimpleGraph (Fin n)) = 0 := by
  have hbot : (⊤ : SimpleGraph (Fin n)) = ⊥ := by
    ext u v
    simp [show u = v from Fin.ext (by omega)]
  rw [hbot, arboricity_bot]

end NashWilliams

/-! ### 3. Acyclic Orientations and the Degeneracy–Arboricity Relation -/

section DegeneracyRelation

variable {V : Type*}

/-- An **acyclic orientation** of a simple graph `G` is a directed edge relation `D` orienting
every edge of `G` in exactly one direction with no directed cycles (irreflexive transitive
closure). -/
def IsAcyclicOrientation (G : SimpleGraph V) (D : V → V → Prop) : Prop :=
  (∀ u v, D u v → G.Adj u v) ∧
  (∀ u v, G.Adj u v → (D u v ∧ ¬ D v u) ∨ (D v u ∧ ¬ D u v)) ∧
  ∀ v, ¬ Relation.TransGen D v v

/-- A simple graph `G` admits an acyclic orientation with all out-degrees at most `d`. -/
def HasAcyclicOrientationOutDegLe (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ D : V → V → Prop, IsAcyclicOrientation G D ∧ ∀ v : V, {w : V | D v w}.ncard ≤ d

/-- `HasAcyclicOrientationOutDegLe G d` is equivalent to `G.IsSubgraphDegenerate d` (hence
`G.IsDegenerate d`) on finite graphs (`main.tex:290–292`). -/
theorem hasAcyclicOrientationOutDegLe_iff_isSubgraphDegenerate [Finite V]
    (G : SimpleGraph V) (d : ℕ) :
    HasAcyclicOrientationOutDegLe G d ↔ G.IsSubgraphDegenerate d := by
  classical
  constructor
  · rintro ⟨D, ⟨_, hDir, hAcyc⟩, hOut⟩
    rw [SimpleGraph.isSubgraphDegenerate_iff]
    intro S hSfin hSne
    let Sf : Finset V := hSfin.toFinset
    have hSfne : Sf.Nonempty := hSfin.toFinset_nonempty.mpr hSne
    -- Pick a source of `D` inside `Sf` (`∀ w ∈ Sf, ¬ D w v`).
    have hsource : ∃ v ∈ Sf, ∀ w ∈ Sf, ¬ D w v := by
      by_contra hno
      push Not at hno
      choose prev hprev_mem hprev_D using fun (x : Sf) ↦ hno x.1 x.2
      let f : ℕ → Sf :=
        fun n ↦ Nat.rec ⟨hSfne.choose, hSfne.choose_spec⟩ (fun _ x ↦ ⟨prev x, hprev_mem x⟩) n
      have hreach : ∀ a b : ℕ, a < b → Relation.TransGen D (f b).1 (f a).1 := by
        intro a b hab
        induction b with
        | zero => omega
        | succ b ih =>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
          · exact Relation.TransGen.single (hprev_D (f a))
          · exact Relation.TransGen.head (hprev_D (f b)) (ih hlt)
      obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact hAcyc (f a).1 (congrArg Subtype.val heq ▸ hreach a b hab)
      · exact hAcyc (f b).1 (congrArg Subtype.val heq.symm ▸ hreach b a hba)
    obtain ⟨v, hvSf, hvSrc⟩ := hsource
    have hvS : v ∈ S := hSfin.mem_toFinset.mp hvSf
    refine ⟨v, hvS, ?_⟩
    have hsub : {w ∈ S | G.Adj v w} ⊆ {w : V | D v w} := by
      intro w ⟨hwS, hvw⟩
      rcases hDir v w hvw with ⟨hDvw, -⟩ | ⟨hDwv, -⟩
      · exact hDvw
      · exact (hvSrc w (hSfin.mem_toFinset.mpr hwS) hDwv).elim
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hOut v)
  · intro hdeg
    obtain ⟨ord, hord⟩ := SimpleGraph.isDegenerate_iff.mp
      ((SimpleGraph.isSubgraphDegenerate_iff_isDegenerate).mp hdeg)
    let D : V → V → Prop := fun u v ↦ G.Adj u v ∧ ord.symm v < ord.symm u
    refine ⟨D, ⟨fun _ _ h ↦ h.1, ?_, ?_⟩, ?_⟩
    · intro u v huv
      rcases lt_or_gt_of_ne (ord.symm.injective.ne huv.ne) with hlt | hgt
      · exact Or.inr ⟨⟨huv.symm, hlt⟩, fun h ↦ lt_asymm hlt h.2⟩
      · exact Or.inl ⟨⟨huv, hgt⟩, fun h ↦ lt_asymm hgt h.2⟩
    · intro u htr
      have hlt : ∀ a b, Relation.TransGen D a b → ord.symm b < ord.symm a := by
        intro a b h
        induction h with
        | single h1 => exact h1.2
        | tail _ h2 ih => exact lt_trans h2.2 ih
      exact lt_irrefl _ (hlt u u htr)
    · intro v
      let i : Fin (Nat.card V) := ord.symm v
      have hbij : Set.BijOn ord {j : Fin (Nat.card V) | j < i ∧ G.Adj (ord j) (ord i)}
          {w : V | D v w} := by
        refine ⟨?_, fun _ _ _ _ h ↦ ord.injective h, ?_⟩
        · intro j hj
          refine ⟨?_, ?_⟩
          · have : ord i = v := ord.apply_symm_apply v
            exact (this ▸ hj.2).symm
          · simpa [i] using hj.1
        · intro w hw
          refine ⟨ord.symm w, ⟨hw.2, ?_⟩, ord.apply_symm_apply w⟩
          rw [ord.apply_symm_apply, ord.apply_symm_apply]
          exact hw.1.symm
      rw [← hbij.ncard_eq]
      exact (SimpleGraph.isDegeneracyOrdering_iff.mp hord) i

/-- The smallest maximum out-degree of an acyclic orientation of a finite graph `G` equals
`G.degeneracy` (`main.tex:290–292`). -/
theorem orientationDegeneracy_eq_degeneracy [Finite V] (G : SimpleGraph V) :
    sInf {d : ℕ | HasAcyclicOrientationOutDegLe G d} = G.degeneracy := by
  rw [SimpleGraph.degeneracy_def]
  congr 1
  ext d
  exact hasAcyclicOrientationOutDegLe_iff_isSubgraphDegenerate G d

/-- Lower bound of the degeneracy–arboricity inequality (`main.tex:294`):
`α(G) ≤ d(G)` for every finite simple graph `G`. -/
theorem arboricity_le_degeneracy [Finite V] (G : SimpleGraph V) :
    arboricity G ≤ G.degeneracy := by
  classical
  rw [arboricity_le_iff_forall_induce]
  intro U _
  have hdeg := SimpleGraph.isSubgraphDegenerate_degeneracy_of_finite G
  exact hdeg.card_edgeFinset_induce_le_mul_sub_one U

/-- Upper bound of the degeneracy–arboricity inequality (`main.tex:294`):
for every finite simple graph `G ≠ ⊥`, `d(G) ≤ 2 α(G) - 1` (and `d(G) ≤ 2 α(G)` for all `G`). -/
theorem degeneracy_le_two_mul_arboricity_sub_one [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    G.degeneracy ≤ 2 * arboricity G - 1 := by
  classical
  have hα_pos : 1 ≤ arboricity G :=
    Nat.one_le_iff_ne_zero.mpr (mt arboricity_eq_zero_iff.mp hG)
  rw [SimpleGraph.degeneracy_le_iff_of_finite, SimpleGraph.isSubgraphDegenerate_iff_forall_induce]
  intro S hSne
  rcases eq_or_lt_of_le (Finset.one_le_card.mpr hSne) with h1 | h2
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1.symm
    have hv : v ∈ (({v} : Finset V) : Set V) := by simp
    refine ⟨⟨v, hv⟩, ?_⟩
    have hdeg0 : (G.induce (({v} : Finset V) : Set V)).degree ⟨v, hv⟩ = 0 := by
      rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hvw := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      have hwv : w.1 = v := by simpa using w.2
      exact hvw.ne (Subtype.ext hwv).symm
    omega
  · have hE : #(G.induce (S : Set V)).edgeFinset ≤ arboricity G * (S.card - 1) :=
      (arboricity_le_iff_forall_induce G (arboricity G)).mp le_rfl S (by omega)
    have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (S : Set V))
    by_contra hall
    push Not at hall
    have hge : ∑ _v : (S : Set V), 2 * arboricity G ≤
        ∑ v : (S : Set V), (G.induce (S : Set V)).degree v := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hv := hall v
      omega
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hhand] at hge
    have hcardS : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
    rw [hcardS] at hge
    have h1 : S.card * (2 * arboricity G) ≤ 2 * (arboricity G * (S.card - 1)) :=
      hge.trans (Nat.mul_le_mul_left 2 hE)
    have h2' : (2 * arboricity G) * S.card ≤ (2 * arboricity G) * (S.card - 1) := by linarith
    have hle : S.card ≤ S.card - 1 := Nat.le_of_mul_le_mul_left h2' (by omega)
    omega

/-- Unconditional upper bound `d(G) ≤ 2 α(G)` for every finite simple graph `G`. -/
theorem degeneracy_le_two_mul_arboricity [Finite V] (G : SimpleGraph V) :
    G.degeneracy ≤ 2 * arboricity G := by
  by_cases hG : G = ⊥
  · simp [hG, SimpleGraph.degeneracy_bot]
  · exact (degeneracy_le_two_mul_arboricity_sub_one hG).trans (Nat.sub_le _ _)

end DegeneracyRelation

/-! ### 4. Complete Bipartite High-Arboricity Triangle-Free Graphs (`main.tex:296–298`) -/

section CompleteBipartite

/-- The complete bipartite graph `K_{a, b}` on `Fin a ⊕ Fin b`. -/
@[expose]
def completeBipartite (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩

instance instDecidableRelCompleteBipartite (a b : ℕ) :
    DecidableRel (completeBipartite a b).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)))

/-- `K_{a, b}` is triangle-free (`main.tex:296–298`). -/
theorem cliqueFinset_three_completeBipartite (a b : ℕ) :
    (completeBipartite a b).cliqueFinset 3 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
  obtain ⟨u, v, w, huv, huw, hvw, -⟩ := hs
  cases u <;> cases v <;> cases w <;> simp [completeBipartite] at huv huw hvw

/-- The number of edges of `K_{a, b}` equals `a * b`. -/
theorem card_edgeFinset_completeBipartite (a b : ℕ) :
    #(completeBipartite a b).edgeFinset = a * b := by
  symm
  calc a * b = #(Finset.univ : Finset (Fin a × Fin b)) := by simp
    _ = #(completeBipartite a b).edgeFinset := by
      refine Finset.card_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
      · intro p _
        rw [SimpleGraph.mem_edgeFinset]
        simp [completeBipartite]
      · intro p₁ _ p₂ _ h
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
        rcases h with ⟨h1, h2⟩ | h
        · exact Prod.ext h1 h2
        · simp at h
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset] at he
          cases u with
          | inl x =>
            cases v with
            | inl y => simp [completeBipartite] at he
            | inr y => exact ⟨(x, y), Finset.mem_univ _, rfl⟩
          | inr x =>
            cases v with
            | inl y => exact ⟨(y, x), Finset.mem_univ _, Sym2.eq_swap⟩
            | inr y => simp [completeBipartite] at he

/-- The balanced complete bipartite graph `K_{⌊n/2⌋, ⌈n/2⌉}` has arboricity at least `n / 4`
for `n ≥ 2` while containing no triangles (`main.tex:296–298`). -/
theorem arboricity_balancedCompleteBipartite_ge {n : ℕ} (hn : 2 ≤ n) :
    n / 4 ≤ arboricity (completeBipartite (n / 2) ((n + 1) / 2)) := by
  have h := card_edgeFinset_le_arboricity_mul_sub_one (completeBipartite (n / 2) ((n + 1) / 2))
  rw [card_edgeFinset_completeBipartite, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  have hsum : n / 2 + (n + 1) / 2 = n := by omega
  rw [hsum] at h
  have hprod : n / 4 * (n - 1) ≤ (n / 2) * ((n + 1) / 2) := by
    have h1 : 2 * (n / 4) ≤ n / 2 := by omega
    have h2 : n - 1 ≤ 2 * ((n + 1) / 2) := by omega
    have hdouble : 2 * (n / 4 * (n - 1)) ≤ 2 * ((n / 2) * ((n + 1) / 2)) := by
      calc 2 * (n / 4 * (n - 1)) = (2 * (n / 4)) * (n - 1) := by ring
        _ ≤ (n / 2) * (n - 1) := Nat.mul_le_mul_right _ h1
        _ ≤ (n / 2) * (2 * ((n + 1) / 2)) := Nat.mul_le_mul_left _ h2
        _ = 2 * ((n / 2) * ((n + 1) / 2)) := by ring
    exact Nat.le_of_mul_le_mul_left hdouble (by omega)
  have hmul : n / 4 * (n - 1) ≤ arboricity (completeBipartite (n / 2) ((n + 1) / 2)) * (n - 1) :=
    hprod.trans h
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

end CompleteBipartite

/-! ### 5. Edge Minimum-Degree Function `f(e)` and Sum `F(G)` (`eq:f`, `main.tex:458–460`) -/

section EdgeMinDeg

variable {V : Type*} [Fintype V]

/-- For an edge `e = s(u, v)` of `G`, `edgeMinDeg G e = min (G.degree u) (G.degree v)`
(`eq:f`, `main.tex:459`). -/
def edgeMinDeg (G : SimpleGraph V) [DecidableRel G.Adj] : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v ↦ min (G.degree u) (G.degree v), fun _ _ ↦ min_comm _ _⟩

/-- Evaluation of `edgeMinDeg` on `s(u, v)`. -/
@[simp]
theorem edgeMinDeg_mk (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    edgeMinDeg G s(u, v) = min (G.degree u) (G.degree v) := by
  simp [edgeMinDeg]

/-- The sum `F(G) = ∑_{e ∈ E(G)} min(deg(u), deg(v))` (`eq:f`, `main.tex:459`). -/
def edgeMinDegSum (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ e ∈ G.edgeFinset, edgeMinDeg G e

/-- Expansion of `edgeMinDegSum` as a sum over `G.edgeFinset`. -/
theorem edgeMinDegSum_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeMinDegSum G = ∑ e ∈ G.edgeFinset, edgeMinDeg G e := by
  simp [edgeMinDegSum]

/-- `F(⊥) = 0`. -/
@[simp]
theorem edgeMinDegSum_bot : edgeMinDegSum (⊥ : SimpleGraph V) = 0 := by
  simp [edgeMinDegSum]

/-- Every edge `e ∈ E(G)` satisfies `1 ≤ edgeMinDeg G e`. -/
theorem one_le_edgeMinDeg_of_mem_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {e : Sym2 V} (he : e ∈ G.edgeFinset) : 1 ≤ edgeMinDeg G e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he
    rw [edgeMinDeg_mk]
    exact le_min (Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr he⟩)
      (Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr he.symm⟩)

/-- Every graph satisfies `|E(G)| ≤ F(G)`. -/
theorem card_edgeFinset_le_edgeMinDegSum (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.edgeFinset ≤ edgeMinDegSum G := by
  calc #G.edgeFinset = ∑ _e ∈ G.edgeFinset, 1 := by simp
    _ ≤ ∑ e ∈ G.edgeFinset, edgeMinDeg G e :=
      Finset.sum_le_sum fun _ he ↦ one_le_edgeMinDeg_of_mem_edgeFinset he

end EdgeMinDeg

end Papers.arxiv_2308_11146
