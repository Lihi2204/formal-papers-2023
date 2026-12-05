module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lesage-Landry, Julien Pallage,
   "Online Dynamic Submodular Optimization", arXiv:2306.10835 (v3),
   https://arxiv.org/abs/2306.10835.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10835.NetworkReconfiguration

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Multi-Feeder Distribution Network Reconfiguration

This module formalizes the multi-feeder virtual-line augmentation and removal steps (Algorithm 1,
steps 5–8) in Section 5.2 of *Online Dynamic Submodular Optimization* (`arXiv:2306.10835v3` by
Antoine Lesage-Landry and Julien Pallage):

* **Virtual feeder clique and augmented graph (`feederVirtualGraph`, `multiFeederAugGraph`)**:
  virtual complete graph connecting distinct feeders in `Nr`, single-feeder collapse
  (`multiFeederAugGraph_eq_left_of_card_le_one`), and global connectivity whenever every bus
  reaches at least one feeder (`multiFeederAugGraph_connected`).
* **Virtual-edge removal and radial forest guarantees (`removeVirtualEdges`)**:
  radiality and feeder reachability for any spanning tree
  (`removeVirtualEdges_isAcyclic_and_feederReachable`), feeder separation, unique-feeder supply,
  exact branch count `|V| - |Nr|`, and spanning-forest guarantees under large virtual feeder
  currents (`kruskal_removeVirtualEdges_uniqueFeeder_and_card`,
  `isSpanningForest_removeVirtualEdges_of_feederSeparated`).

## Main declarations

* `feederVirtualGraph`, `feederVirtualGraph_def`, `feederVirtualGraph_adj`,
  `mem_edgeSet_feederVirtualGraph`, `edgeSet_feederVirtualGraph_eq_empty_of_card_le_one`.
* `multiFeederAugGraph`, `multiFeederAugGraph_def`, `multiFeederAugGraph_adj`,
  `multiFeederAugGraph_eq_left_of_card_le_one`, `multiFeederAugGraph_connected`.
* `removeVirtualEdges`, `removeVirtualEdges_def`, `mem_removeVirtualEdges`,
  `removeVirtualEdges_isAcyclic_and_feederReachable`,
  `kruskal_removeVirtualEdges_uniqueFeeder_and_card`,
  `isSpanningForest_removeVirtualEdges_of_feederSeparated`.

## Source correspondence

* Section 5.2 (`Algorithm 1`, steps 5–8): `feederVirtualGraph`, `multiFeederAugGraph`,
  `multiFeederAugGraph_connected`, `removeVirtualEdges`,
  `removeVirtualEdges_isAcyclic_and_feederReachable`,
  `kruskal_removeVirtualEdges_uniqueFeeder_and_card`,
  `isSpanningForest_removeVirtualEdges_of_feederSeparated`.

## Formalization notes

* In Section 5.2 (Eqs. (18)–(19) and Algorithm 1), the radiality condition is written with subset
  notation `⊆` rather than set membership in the spanning-tree family; formalized via
  `SimpleGraph.IsSpanningTree` and `SimpleGraph.IsSpanningForest`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2306_10835

/-! ### Multi-feeder virtual-line augmentation and removal (`Algorithm 1`) -/

section MultiFeeder

/-- Virtual complete graph connecting distinct feeder nodes `u ≠ v` in `Nr`. -/
def feederVirtualGraph {V : Type*} (Nr : Finset V) : SimpleGraph V where
  Adj u v := u ∈ Nr ∧ v ∈ Nr ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2 rfl⟩

/-- Definitional formula for `feederVirtualGraph`. -/
theorem feederVirtualGraph_def {V : Type*} (Nr : Finset V) :
    feederVirtualGraph Nr =
      { Adj := fun u v ↦ u ∈ Nr ∧ v ∈ Nr ∧ u ≠ v
        symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.2.2 rfl⟩ } :=
  rfl

/-- Adjacency characterization for `feederVirtualGraph`. -/
@[simp]
theorem feederVirtualGraph_adj {V : Type*} (Nr : Finset V) (u v : V) :
    (feederVirtualGraph Nr).Adj u v ↔ u ∈ Nr ∧ v ∈ Nr ∧ u ≠ v :=
  Iff.rfl

/-- Edge-set membership characterization for `feederVirtualGraph`. -/
theorem mem_edgeSet_feederVirtualGraph {V : Type*} (Nr : Finset V) (u v : V) :
    s(u, v) ∈ (feederVirtualGraph Nr).edgeSet ↔ u ∈ Nr ∧ v ∈ Nr ∧ u ≠ v :=
  Iff.rfl

/-- When there is at most one feeder (`Nr.card ≤ 1`), `feederVirtualGraph Nr` has no edges. -/
theorem edgeSet_feederVirtualGraph_eq_empty_of_card_le_one {V : Type*} {Nr : Finset V}
    (hNr : Nr.card ≤ 1) :
    (feederVirtualGraph Nr).edgeSet = ∅ := by
  ext e
  induction e using Sym2.inductionOn with | _ u v =>
    simp only [mem_edgeSet_feederVirtualGraph, Set.mem_empty_iff_false, iff_false,
      not_and, not_not]
    intro hu hv
    exact Finset.card_le_one.mp hNr u hu v hv

/-- Multi-feeder augmented network `G ⊔ feederVirtualGraph Nr` formed by adjoining virtual lines
between distinct feeders in `Nr`. -/
def multiFeederAugGraph {V : Type*} (G : SimpleGraph V) (Nr : Finset V) : SimpleGraph V :=
  G ⊔ feederVirtualGraph Nr

/-- Definitional formula for `multiFeederAugGraph`. -/
theorem multiFeederAugGraph_def {V : Type*} (G : SimpleGraph V) (Nr : Finset V) :
    multiFeederAugGraph G Nr = G ⊔ feederVirtualGraph Nr :=
  rfl

/-- Adjacency characterization for `multiFeederAugGraph`. -/
@[simp]
theorem multiFeederAugGraph_adj {V : Type*} (G : SimpleGraph V) (Nr : Finset V) (u v : V) :
    (multiFeederAugGraph G Nr).Adj u v ↔ G.Adj u v ∨ (u ∈ Nr ∧ v ∈ Nr ∧ u ≠ v) :=
  Iff.rfl

/-- In the single-feeder case (`Nr.card ≤ 1`), `multiFeederAugGraph G Nr` coincides with `G`. -/
theorem multiFeederAugGraph_eq_left_of_card_le_one {V : Type*} (G : SimpleGraph V)
    {Nr : Finset V} (hNr : Nr.card ≤ 1) :
    multiFeederAugGraph G Nr = G := by
  ext u v
  simp only [multiFeederAugGraph_adj, or_iff_left_iff_imp]
  rintro ⟨hu, hv, hne⟩
  exact absurd (Finset.card_le_one.mp hNr u hu v hv) hne

/-- Whenever `Nr` is nonempty and every bus `v` reaches at least one feeder `r ∈ Nr` in `G`,
the multi-feeder augmented graph `multiFeederAugGraph G Nr` is connected. -/
theorem multiFeederAugGraph_connected {V : Type*} {G : SimpleGraph V} {Nr : Finset V}
    (hNr : Nr.Nonempty) (hreach : ∀ v : V, ∃ r ∈ Nr, G.Reachable v r) :
    (multiFeederAugGraph G Nr).Connected := by
  obtain ⟨r₀, _⟩ := hNr
  have : Nonempty V := ⟨r₀⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨ru, hru, hur⟩ := hreach u
  obtain ⟨rv, hrv, hvr⟩ := hreach v
  have hmid : (multiFeederAugGraph G Nr).Reachable ru rv := by
    by_cases heq : ru = rv
    · subst heq
      rfl
    · exact SimpleGraph.Adj.reachable (Or.inr ⟨hru, hrv, heq⟩)
  exact (hur.mono le_sup_left).trans (hmid.trans (hvr.symm.mono le_sup_left))

/-- Removal of virtual feeder-to-feeder edges from a candidate spanning tree `Ttilde` of
`multiFeederAugGraph G Nr`. -/
noncomputable def removeVirtualEdges {V : Type*} (Nr : Finset V)
    (Ttilde : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical
  exact Ttilde.filter (fun e ↦ e ∉ (feederVirtualGraph Nr).edgeSet)

/-- Definitional formula for `removeVirtualEdges`. -/
theorem removeVirtualEdges_def {V : Type*} (Nr : Finset V) (Ttilde : Finset (Sym2 V))
    [DecidablePred (fun e : Sym2 V ↦ e ∉ (feederVirtualGraph Nr).edgeSet)] :
    removeVirtualEdges Nr Ttilde =
      Ttilde.filter (fun e ↦ e ∉ (feederVirtualGraph Nr).edgeSet) := by
  dsimp only [removeVirtualEdges]
  congr 1

/-- Membership characterization for `removeVirtualEdges`. -/
@[simp]
theorem mem_removeVirtualEdges {V : Type*} (Nr : Finset V) (Ttilde : Finset (Sym2 V))
    (e : Sym2 V) :
    e ∈ removeVirtualEdges Nr Ttilde ↔ e ∈ Ttilde ∧ e ∉ (feederVirtualGraph Nr).edgeSet := by
  classical
  rw [removeVirtualEdges_def, Finset.mem_filter]

private noncomputable def virtualEdges {V : Type*} (Nr : Finset V)
    (Ttilde : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical
  exact Ttilde.filter (fun e ↦ e ∈ (feederVirtualGraph Nr).edgeSet)

@[simp]
private lemma mem_virtualEdges {V : Type*} (Nr : Finset V) (Ttilde : Finset (Sym2 V))
    (e : Sym2 V) :
    e ∈ virtualEdges Nr Ttilde ↔ e ∈ Ttilde ∧ e ∈ (feederVirtualGraph Nr).edgeSet := by
  classical
  dsimp only [virtualEdges]
  rw [Finset.mem_filter]

private lemma exists_feeder_reachable_and_mem_support_of_walk {V : Type*}
    {G : SimpleGraph V} {Nr : Finset V} {Ttilde : Finset (Sym2 V)}
    (hTtilde : (multiFeederAugGraph G Nr).IsSpanningTree (Ttilde : Set (Sym2 V)))
    {v r₀ : V} (w : (SimpleGraph.fromEdgeSet (Ttilde : Set (Sym2 V))).Walk v r₀)
    (hr₀ : r₀ ∈ Nr) :
    ∃ r ∈ Nr, r ∈ w.support ∧
      (SimpleGraph.fromEdgeSet
        ((removeVirtualEdges Nr Ttilde : Finset (Sym2 V)) : Set (Sym2 V))).Reachable v r := by
  induction w with
  | nil =>
    exact ⟨_, hr₀, by simp, .refl _⟩
  | @cons u x y hadj w' ih =>
    by_cases hu : u ∈ Nr
    · exact ⟨u, hu, by simp, .refl u⟩
    · obtain ⟨r, hr, hsupp, hxr⟩ := ih hr₀
      have hed : s(u, x) ∈ (SimpleGraph.fromEdgeSet (Ttilde : Set (Sym2 V))).edgeSet :=
        (SimpleGraph.mem_edgeSet _).mpr hadj
      have hmemT : s(u, x) ∈ Ttilde :=
        Finset.mem_coe.mp ((SimpleGraph.edgeSet_fromEdgeSet_of_subset hTtilde.1).symm ▸ hed)
      have hnotV : s(u, x) ∉ (feederVirtualGraph Nr).edgeSet := by
        rw [mem_edgeSet_feederVirtualGraph]
        exact fun h ↦ hu h.1
      have hmemS : s(u, x) ∈ removeVirtualEdges Nr Ttilde :=
        (mem_removeVirtualEdges Nr Ttilde _).mpr ⟨hmemT, hnotV⟩
      have hadjS :
          (SimpleGraph.fromEdgeSet
            ((removeVirtualEdges Nr Ttilde : Finset (Sym2 V)) : Set (Sym2 V))).Adj u x :=
        ⟨Finset.mem_coe.mpr hmemS, hadj.ne⟩
      exact ⟨r, hr, by simp [hsupp], hadjS.reachable.trans hxr⟩

/-- For any spanning tree `Ttilde` of `multiFeederAugGraph G Nr` (with `Nr` nonempty), removing
all virtual feeder edges yields a physical edge subset `S ⊆ G.edgeSet` whose induced graph is
acyclic (radial) and connects every bus `v : V` to at least one feeder `r ∈ Nr`. -/
theorem removeVirtualEdges_isAcyclic_and_feederReachable {V : Type*}
    {G : SimpleGraph V} {Nr : Finset V} (hNr : Nr.Nonempty)
    {Ttilde : Finset (Sym2 V)}
    (hTtilde : (multiFeederAugGraph G Nr).IsSpanningTree (Ttilde : Set (Sym2 V))) :
    ((removeVirtualEdges Nr Ttilde : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet ∧
      Disjoint ((removeVirtualEdges Nr Ttilde : Finset (Sym2 V)) : Set (Sym2 V))
        (feederVirtualGraph Nr).edgeSet ∧
      (SimpleGraph.fromEdgeSet
        ((removeVirtualEdges Nr Ttilde : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic ∧
      ∀ v : V, ∃ r ∈ Nr,
        (SimpleGraph.fromEdgeSet
          ((removeVirtualEdges Nr Ttilde : Finset (Sym2 V)) : Set (Sym2 V))).Reachable v r := by
  let S : Finset (Sym2 V) := removeVirtualEdges Nr Ttilde
  have hsubT : S ⊆ Ttilde := fun e he ↦ ((mem_removeVirtualEdges Nr Ttilde e).mp he).1
  have hdisj : Disjoint (S : Set (Sym2 V)) (feederVirtualGraph Nr).edgeSet := by
    rw [Set.disjoint_left]
    intro e heS
    exact ((mem_removeVirtualEdges Nr Ttilde e).mp (Finset.mem_coe.mp heS)).2
  have hsubG : (S : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e heS
    have heH : e ∈ (multiFeederAugGraph G Nr).edgeSet := hTtilde.1 (Finset.mem_coe.mpr (hsubT heS))
    rw [multiFeederAugGraph_def, SimpleGraph.edgeSet_sup] at heH
    exact heH.resolve_right (Set.disjoint_left.mp hdisj heS)
  have hacyc : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).IsAcyclic :=
    hTtilde.2.isAcyclic.anti (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr hsubT))
  refine ⟨hsubG, hdisj, hacyc, fun v ↦ ?_⟩
  obtain ⟨r₀, hr₀⟩ := hNr
  obtain ⟨w⟩ := hTtilde.2.connected v r₀
  obtain ⟨r, hr, _, hreach⟩ := exists_feeder_reachable_and_mem_support_of_walk hTtilde w hr₀
  exact ⟨r, hr, hreach⟩

private lemma feeder_not_reachable_in_removeVirtualEdges_of_minCost {V : Type*} [Finite V]
    {G : SimpleGraph V} {Nr : Finset V} {Ttilde : Finset (Sym2 V)}
    (hTtilde : (multiFeederAugGraph G Nr).IsSpanningTree (Ttilde : Set (Sym2 V)))
    (Imax : ℝ) (I : Sym2 V → ℝ)
    (hmin : ∀ T' : Finset (Sym2 V),
      (multiFeederAugGraph G Nr).IsSpanningTree T' →
        ∑ e ∈ Ttilde, (Imax - I e) ≤ ∑ e ∈ T', (Imax - I e))
    (hvirt : ∀ e_virt ∈ (feederVirtualGraph Nr).edgeSet,
      ∀ e_phys ∈ G.edgeSet \ (feederVirtualGraph Nr).edgeSet, I e_phys < I e_virt)
    {r₁ r₂ : V} (hr₁ : r₁ ∈ Nr) (hr₂ : r₂ ∈ Nr)
    (hreach :
      (SimpleGraph.fromEdgeSet
        ((removeVirtualEdges Nr Ttilde : Finset (Sym2 V)) : Set (Sym2 V))).Reachable r₁ r₂) :
    r₁ = r₂ := by
  classical
  by_contra hne
  let S : Finset (Sym2 V) := removeVirtualEdges Nr Ttilde
  have hsubT : S ⊆ Ttilde := fun e he ↦ ((mem_removeVirtualEdges Nr Ttilde e).mp he).1
  have hsubT_set : (S : Set (Sym2 V)) ⊆ (multiFeederAugGraph G Nr).edgeSet :=
    (Finset.coe_subset.mpr hsubT).trans hTtilde.1
  have hdisj : Disjoint (S : Set (Sym2 V)) (feederVirtualGraph Nr).edgeSet := by
    rw [Set.disjoint_left]
    intro e heS
    exact ((mem_removeVirtualEdges Nr Ttilde e).mp (Finset.mem_coe.mp heS)).2
  have hsubG : (S : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e heS
    have heH : e ∈ (multiFeederAugGraph G Nr).edgeSet := hTtilde.1 (Finset.mem_coe.mpr (hsubT heS))
    rw [multiFeederAugGraph_def, SimpleGraph.edgeSet_sup] at heH
    exact heH.resolve_right (Set.disjoint_left.mp hdisj heS)
  have hSG_sdiff : ∀ e ∈ S, e ∈ G.edgeSet \ (feederVirtualGraph Nr).edgeSet := fun e he ↦
    ⟨hsubG (Finset.mem_coe.mpr he), Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr he)⟩
  obtain ⟨w⟩ := hreach
  let p := w.toPath
  have hp_edges_T :
      ∀ e ∈ p.val.edges, e ∈ (SimpleGraph.fromEdgeSet (Ttilde : Set (Sym2 V))).edgeSet := by
    intro e he
    have heS_edge : e ∈ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).edgeSet :=
      p.val.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet_of_subset hsubT_set] at heS_edge
    rw [SimpleGraph.edgeSet_fromEdgeSet_of_subset hTtilde.1]
    exact Finset.mem_coe.mpr (hsubT (Finset.mem_coe.mp heS_edge))
  let q := p.val.transfer (SimpleGraph.fromEdgeSet (Ttilde : Set (Sym2 V))) hp_edges_T
  have hq_path : q.IsPath := p.property.transfer hp_edges_T
  have hq_edges : q.edges = p.val.edges := p.val.edges_transfer hp_edges_T
  have hs_virt : s(r₁, r₂) ∈ (feederVirtualGraph Nr).edgeSet :=
    (mem_edgeSet_feederVirtualGraph Nr r₁ r₂).mpr ⟨hr₁, hr₂, hne⟩
  have hs_not_T : s(r₁, r₂) ∉ (Ttilde : Set (Sym2 V)) := by
    intro hsT
    have hadjT : (SimpleGraph.fromEdgeSet (Ttilde : Set (Sym2 V))).Adj r₁ r₂ := ⟨hsT, hne⟩
    let q₁ : (SimpleGraph.fromEdgeSet (Ttilde : Set (Sym2 V))).Walk r₁ r₂ :=
      SimpleGraph.Walk.cons hadjT SimpleGraph.Walk.nil
    have hq₁_path : q₁.IsPath := SimpleGraph.Walk.IsPath.of_adj hadjT
    have hq_eq : q = q₁ := congrArg Subtype.val
      ((hTtilde.2.isAcyclic.subsingleton_path r₁ r₂).elim ⟨q, hq_path⟩ ⟨q₁, hq₁_path⟩)
    have hs_in_q : s(r₁, r₂) ∈ q.edges := by
      rw [hq_eq]
      simp [q₁]
    rw [hq_edges] at hs_in_q
    have hs_in_S : s(r₁, r₂) ∈ (S : Set (Sym2 V)) := by
      have heS_edge : s(r₁, r₂) ∈ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).edgeSet :=
        p.val.edges_subset_edgeSet hs_in_q
      rwa [SimpleGraph.edgeSet_fromEdgeSet_of_subset hsubT_set] at heS_edge
    exact Set.disjoint_left.mp hdisj hs_in_S hs_virt
  have hs_H : s(r₁, r₂) ∈ (multiFeederAugGraph G Nr).edgeSet := by
    rw [multiFeederAugGraph_def, SimpleGraph.edgeSet_sup]
    exact Or.inr hs_virt
  have hcyc := (SimpleGraph.spanning_tree_min_cost_iff_cycle_optimality
    (fun e ↦ Imax - I e) hTtilde.1 hTtilde.2).mp hmin
  have hex_edge : ∃ f, f ∈ q.edges := by
    cases hq : q with
    | nil => exact absurd rfl hne
    | @cons _ u _ _ q' => exact ⟨s(r₁, u), by simp⟩
  obtain ⟨f, hf_q⟩ := hex_edge
  have hcost_le := hcyc ⟨hs_H, hs_not_T⟩ q hq_path f hf_q
  have hf_S : f ∈ S := by
    rw [hq_edges] at hf_q
    have heS_edge : f ∈ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).edgeSet :=
      p.val.edges_subset_edgeSet hf_q
    rw [SimpleGraph.edgeSet_fromEdgeSet_of_subset hsubT_set] at heS_edge
    exact Finset.mem_coe.mp heS_edge
  have hlt := hvirt s(r₁, r₂) hs_virt f (hSG_sdiff f hf_S)
  linarith

private lemma reachable_virtualEdges_of_tree_path {V : Type*} [Finite V]
    {G : SimpleGraph V} {Nr : Finset V} {Ttilde : Finset (Sym2 V)}
    (hTtilde : (multiFeederAugGraph G Nr).IsSpanningTree (Ttilde : Set (Sym2 V)))
    (Imax : ℝ) (I : Sym2 V → ℝ)
    (hmin : ∀ T' : Finset (Sym2 V),
      (multiFeederAugGraph G Nr).IsSpanningTree T' →
        ∑ e ∈ Ttilde, (Imax - I e) ≤ ∑ e ∈ T', (Imax - I e))
    (hvirt : ∀ e_virt ∈ (feederVirtualGraph Nr).edgeSet,
      ∀ e_phys ∈ G.edgeSet \ (feederVirtualGraph Nr).edgeSet, I e_phys < I e_virt)
    {u v : V} (p : (SimpleGraph.fromEdgeSet (Ttilde : Set (Sym2 V))).Walk u v)
    (hp : p.IsPath) (hu : u ∈ Nr) (hv : v ∈ Nr) :
    (SimpleGraph.fromEdgeSet ((virtualEdges Nr Ttilde : Finset (Sym2 V)) : Set (Sym2 V))).Reachable
      u v := by
  induction p with
  | nil => exact .refl _
  | @cons a x b hadj p' ih =>
    by_cases hx : x ∈ Nr
    · have hed : s(a, x) ∈ (SimpleGraph.fromEdgeSet (Ttilde : Set (Sym2 V))).edgeSet :=
        (SimpleGraph.mem_edgeSet _).mpr hadj
      have hmemT : s(a, x) ∈ Ttilde :=
        Finset.mem_coe.mp ((SimpleGraph.edgeSet_fromEdgeSet_of_subset hTtilde.1).symm ▸ hed)
      have hmemV : s(a, x) ∈ virtualEdges Nr Ttilde :=
        (mem_virtualEdges Nr Ttilde _).mpr
          ⟨hmemT, (mem_edgeSet_feederVirtualGraph Nr a x).mpr ⟨hu, hx, hadj.ne⟩⟩
      have hadjV :
          (SimpleGraph.fromEdgeSet
            ((virtualEdges Nr Ttilde : Finset (Sym2 V)) : Set (Sym2 V))).Adj a x :=
        ⟨Finset.mem_coe.mpr hmemV, hadj.ne⟩
      exact hadjV.reachable.trans (ih hp.of_cons hx hv)
    · obtain ⟨r, hrNr, hrSupp, hxr⟩ :=
        exists_feeder_reachable_and_mem_support_of_walk hTtilde p' hv
      have har : a ≠ r := by
        intro heq
        subst heq
        have hnodup := hp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 hrSupp
      have hed : s(a, x) ∈ (SimpleGraph.fromEdgeSet (Ttilde : Set (Sym2 V))).edgeSet :=
        (SimpleGraph.mem_edgeSet _).mpr hadj
      have hmemT : s(a, x) ∈ Ttilde :=
        Finset.mem_coe.mp ((SimpleGraph.edgeSet_fromEdgeSet_of_subset hTtilde.1).symm ▸ hed)
      have hnotV : s(a, x) ∉ (feederVirtualGraph Nr).edgeSet := by
        rw [mem_edgeSet_feederVirtualGraph]
        exact fun h ↦ hx h.2.1
      have hmemS : s(a, x) ∈ removeVirtualEdges Nr Ttilde :=
        (mem_removeVirtualEdges Nr Ttilde _).mpr ⟨hmemT, hnotV⟩
      have hadjS :
          (SimpleGraph.fromEdgeSet
            ((removeVirtualEdges Nr Ttilde : Finset (Sym2 V)) : Set (Sym2 V))).Adj a x :=
        ⟨Finset.mem_coe.mpr hmemS, hadj.ne⟩
      exact absurd
        (feeder_not_reachable_in_removeVirtualEdges_of_minCost hTtilde Imax I hmin hvirt hu hrNr
          (hadjS.reachable.trans hxr))
        har

private lemma mem_feeder_of_walk_virtualEdges {V : Type*} (Nr : Finset V)
    (Vedges : Set (Sym2 V)) (hV : Vedges ⊆ (feederVirtualGraph Nr).edgeSet) :
    (∀ {u v : V}, (SimpleGraph.fromEdgeSet Vedges).Walk u v → u ∈ Nr → v ∈ Nr) ∧
      (∀ {u v : V}, (SimpleGraph.fromEdgeSet Vedges).Walk u v → u ∉ Nr → u = v) := by
  have hadj_mem : ∀ {a b : V}, (SimpleGraph.fromEdgeSet Vedges).Adj a b → a ∈ Nr ∧ b ∈ Nr := by
    intro a b hab
    have hs : s(a, b) ∈ (feederVirtualGraph Nr).edgeSet := hV hab.1
    rw [mem_edgeSet_feederVirtualGraph] at hs
    exact ⟨hs.1, hs.2.1⟩
  refine ⟨fun w hu ↦ ?_, fun w hu ↦ ?_⟩
  · induction w with
    | nil => exact hu
    | cons hadj _ ih => exact ih (hadj_mem hadj).2
  · cases w with
    | nil => rfl
    | cons hadj _ => exact absurd (hadj_mem hadj).1 hu

private lemma card_removeVirtualEdges_add_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {Nr : Finset V} (hNr : Nr.Nonempty)
    {Ttilde : Finset (Sym2 V)}
    (hTtilde : (multiFeederAugGraph G Nr).IsSpanningTree (Ttilde : Set (Sym2 V)))
    (Imax : ℝ) (I : Sym2 V → ℝ)
    (hmin : ∀ T' : Finset (Sym2 V),
      (multiFeederAugGraph G Nr).IsSpanningTree T' →
        ∑ e ∈ Ttilde, (Imax - I e) ≤ ∑ e ∈ T', (Imax - I e))
    (hvirt : ∀ e_virt ∈ (feederVirtualGraph Nr).edgeSet,
      ∀ e_phys ∈ G.edgeSet \ (feederVirtualGraph Nr).edgeSet, I e_phys < I e_virt) :
    (removeVirtualEdges Nr Ttilde).card + Nr.card = Fintype.card V := by
  classical
  let S : Finset (Sym2 V) := removeVirtualEdges Nr Ttilde
  let Vedges : Finset (Sym2 V) := virtualEdges Nr Ttilde
  have hcard_split : Vedges.card + S.card = Ttilde.card := by
    have hV_eq : Vedges = Ttilde.filter (fun e ↦ e ∈ (feederVirtualGraph Nr).edgeSet) := rfl
    have hS_eq : S = Ttilde.filter (fun e ↦ ¬ (e ∈ (feederVirtualGraph Nr).edgeSet)) :=
      removeVirtualEdges_def Nr Ttilde
    rw [hV_eq, hS_eq]
    exact Finset.card_filter_add_card_filter_not (fun e ↦ e ∈ (feederVirtualGraph Nr).edgeSet)
  have hV_sub_virt : (Vedges : Set (Sym2 V)) ⊆ (feederVirtualGraph Nr).edgeSet := by
    intro e he
    exact ((mem_virtualEdges Nr Ttilde e).mp (Finset.mem_coe.mp he)).2
  have hV_sub_T : Vedges ⊆ Ttilde := fun e he ↦ ((mem_virtualEdges Nr Ttilde e).mp he).1
  have hV_sub_H : (Vedges : Set (Sym2 V)) ⊆ (multiFeederAugGraph G Nr).edgeSet :=
    (Finset.coe_subset.mpr hV_sub_T).trans hTtilde.1
  let HV := SimpleGraph.fromEdgeSet (Vedges : Set (Sym2 V))
  have hHV_acyc : HV.IsAcyclic :=
    hTtilde.2.isAcyclic.anti (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr hV_sub_T))
  have hrank : Vedges.card + Nat.card HV.ConnectedComponent = Fintype.card V :=
    SimpleGraph.card_add_card_connectedComponent_of_subset_edgeSet_fintype hV_sub_H hHV_acyc
  have hNr_pos : 1 ≤ Nr.card := Finset.Nonempty.card_pos hNr
  obtain ⟨r₀, hr₀⟩ := hNr
  have hwalk_prop := mem_feeder_of_walk_virtualEdges Nr (Vedges : Set (Sym2 V)) hV_sub_virt
  have hNr_reach : ∀ r ∈ Nr, HV.Reachable r r₀ := by
    intro r hr
    obtain ⟨w⟩ := hTtilde.2.connected r r₀
    exact reachable_virtualEdges_of_tree_path hTtilde Imax I hmin hvirt w.toPath
      w.toPath.property hr hr₀
  let toFun : HV.ConnectedComponent → Unit ⊕ {v : V // v ∉ Nr} :=
    SimpleGraph.ConnectedComponent.lift
      (fun v ↦ if hv : v ∈ Nr then Sum.inl () else Sum.inr ⟨v, hv⟩)
      fun u v p _ ↦ by
        by_cases hu : u ∈ Nr
        · have hv : v ∈ Nr := hwalk_prop.1 p hu
          rw [dite_eq_left hu, dite_eq_left hv]
        · have huv_eq : u = v := hwalk_prop.2 p hu
          subst huv_eq
          rw [dite_eq_right hu]
  let invFun : Unit ⊕ {v : V // v ∉ Nr} → HV.ConnectedComponent
    | Sum.inl () => HV.connectedComponentMk r₀
    | Sum.inr ⟨v, _⟩ => HV.connectedComponentMk v
  have hcomp_equiv : HV.ConnectedComponent ≃ Unit ⊕ {v : V // v ∉ Nr} :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun c ↦ by
        induction c using SimpleGraph.ConnectedComponent.ind with | _ v =>
          dsimp only [toFun]
          rw [SimpleGraph.ConnectedComponent.lift_mk]
          by_cases hv : v ∈ Nr
          · rw [dite_eq_left hv]
            exact (SimpleGraph.ConnectedComponent.eq.mpr (hNr_reach v hv)).symm
          · rw [dite_eq_right hv]
      right_inv := fun x ↦ by
        rcases x with ⟨⟩ | ⟨v, hv⟩
        · dsimp only [toFun, invFun]
          rw [SimpleGraph.ConnectedComponent.lift_mk, dite_eq_left hr₀]
        · dsimp only [toFun, invFun]
          rw [SimpleGraph.ConnectedComponent.lift_mk, dite_eq_right hv] }
  have hcard_cc : Nat.card HV.ConnectedComponent = 1 + (Nat.card V - Nr.card) := by
    rw [Nat.card_congr hcomp_equiv, Nat.card_sum, Nat.card_unique, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun v : V ↦ v ∈ Nr), Fintype.card_coe,
      ← Nat.card_eq_fintype_card]
  have hcard_T : Ttilde.card + 1 = Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact hTtilde.card_add_one
  have hNr_le : Nr.card ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ Nr
  rw [hcard_cc, ← Nat.card_eq_fintype_card] at hrank
  rw [← Nat.card_eq_fintype_card]
  change S.card + Nr.card = Nat.card V
  omega

/-- **Algorithm 1 multi-feeder radial forest theorem**: when `Nr` is nonempty, every bus in `V`
reaches a feeder `r ∈ Nr` in `G`, and virtual feeder edges carry strictly higher current than
non-virtual physical edges (`I e_phys < I e_virt`), Kruskal's minimum spanning tree on
`multiFeederAugGraph G Nr` followed by `removeVirtualEdges Nr` produces a physical edge set `S`
such that:
1. `(S : Set (Sym2 V)) ⊆ G.edgeSet` (all remaining edges are physical lines),
2. `(SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).IsAcyclic` (radial topology),
3. distinct feeders `r₁, r₂ ∈ Nr` are never interconnected in `S`,
4. every bus `v : V` is supplied by a unique feeder `r ∈ Nr` (`∃! r, r ∈ Nr ∧ Reachable v r`), and
5. `S.card + Nr.card = Fintype.card V` (exact `|V| - |Nr|` active branches). -/
theorem kruskal_removeVirtualEdges_uniqueFeeder_and_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {Nr : Finset V} (hNr : Nr.Nonempty)
    (hreach : ∀ v : V, ∃ r ∈ Nr, G.Reachable v r)
    [Fintype (multiFeederAugGraph G Nr).edgeSet]
    (Imax : ℝ) (I : Sym2 V → ℝ)
    (hvirt : ∀ e_virt ∈ (feederVirtualGraph Nr).edgeSet,
      ∀ e_phys ∈ G.edgeSet \ (feederVirtualGraph Nr).edgeSet, I e_phys < I e_virt)
    {m : ℕ} (τ : Fin m ≃ ↥(multiFeederAugGraph G Nr).edgeFinset)
    (hτ : Monotone (fun i : Fin m ↦ Imax - I (τ i))) :
    let S := removeVirtualEdges Nr ((multiFeederAugGraph G Nr).kruskalFinset τ)
    (S : Set (Sym2 V)) ⊆ G.edgeSet ∧
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).IsAcyclic ∧
      (∀ r₁ ∈ Nr, ∀ r₂ ∈ Nr,
        (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable r₁ r₂ → r₁ = r₂) ∧
      (∀ v : V, ∃! r : V, r ∈ Nr ∧
        (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v r) ∧
      S.card + Nr.card = Fintype.card V := by
  intro S
  have hH_conn : (multiFeederAugGraph G Nr).Connected := multiFeederAugGraph_connected hNr hreach
  have hTtilde :
      (multiFeederAugGraph G Nr).IsSpanningTree
        (((multiFeederAugGraph G Nr).kruskalFinset τ : Finset (Sym2 V)) : Set (Sym2 V)) :=
    hH_conn.isSpanningTree_kruskalFinset τ
  have hmin :
      ∀ T' : Finset (Sym2 V),
        (multiFeederAugGraph G Nr).IsSpanningTree T' →
          ∑ e ∈ (multiFeederAugGraph G Nr).kruskalFinset τ, (Imax - I e) ≤
            ∑ e ∈ T', (Imax - I e) :=
    fun T' hT' ↦ hH_conn.sum_kruskalFinset_le_sum_of_isSpanningTree hτ hT'
  obtain ⟨hsubG, _, hacyc, hbus_reach⟩ :=
    removeVirtualEdges_isAcyclic_and_feederReachable hNr hTtilde
  have hsep :
      ∀ r₁ ∈ Nr, ∀ r₂ ∈ Nr,
        (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable r₁ r₂ → r₁ = r₂ :=
    fun r₁ hr₁ r₂ hr₂ hr ↦
      feeder_not_reachable_in_removeVirtualEdges_of_minCost hTtilde Imax I hmin hvirt hr₁ hr₂ hr
  have huniq :
      ∀ v : V, ∃! r : V, r ∈ Nr ∧
        (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v r := by
    intro v
    obtain ⟨r, hr, hvr⟩ := hbus_reach v
    exact ⟨r, ⟨hr, hvr⟩, fun r' ⟨hr', hvr'⟩ ↦ (hsep r hr r' hr' (hvr.symm.trans hvr')).symm⟩
  have hcard : S.card + Nr.card = Fintype.card V :=
    card_removeVirtualEdges_add_card hNr hTtilde Imax I hmin hvirt
  exact ⟨hsubG, hacyc, hsep, huniq, hcard⟩

/-- When each feeder in `Nr` lies in its own physical connected component of `G`
(`∀ r₁ ∈ Nr, ∀ r₂ ∈ Nr, G.Reachable r₁ r₂ → r₁ = r₂`), the physical edge set
`S = removeVirtualEdges Nr ((multiFeederAugGraph G Nr).kruskalFinset τ)` is a maximal spanning
forest of `G` (`G.IsSpanningForest S`). -/
theorem isSpanningForest_removeVirtualEdges_of_feederSeparated
    {V : Type*} [Finite V]
    {G : SimpleGraph V} {Nr : Finset V} (hNr : Nr.Nonempty)
    (hreach : ∀ v : V, ∃ r ∈ Nr, G.Reachable v r)
    (hsepG : ∀ r₁ ∈ Nr, ∀ r₂ ∈ Nr, G.Reachable r₁ r₂ → r₁ = r₂)
    [Fintype (multiFeederAugGraph G Nr).edgeSet]
    (Imax : ℝ) (I : Sym2 V → ℝ)
    (hvirt : ∀ e_virt ∈ (feederVirtualGraph Nr).edgeSet,
      ∀ e_phys ∈ G.edgeSet \ (feederVirtualGraph Nr).edgeSet, I e_phys < I e_virt)
    {m : ℕ} (τ : Fin m ≃ ↥(multiFeederAugGraph G Nr).edgeFinset)
    (hτ : Monotone (fun i : Fin m ↦ Imax - I (τ i))) :
    G.IsSpanningForest
      ((removeVirtualEdges Nr ((multiFeederAugGraph G Nr).kruskalFinset τ) : Finset (Sym2 V)) :
        Set (Sym2 V)) := by
  let S := removeVirtualEdges Nr ((multiFeederAugGraph G Nr).kruskalFinset τ)
  have hH_conn : (multiFeederAugGraph G Nr).Connected := multiFeederAugGraph_connected hNr hreach
  have hTtilde :
      (multiFeederAugGraph G Nr).IsSpanningTree
        (((multiFeederAugGraph G Nr).kruskalFinset τ : Finset (Sym2 V)) : Set (Sym2 V)) :=
    hH_conn.isSpanningTree_kruskalFinset τ
  have hmin :
      ∀ T' : Finset (Sym2 V),
        (multiFeederAugGraph G Nr).IsSpanningTree T' →
          ∑ e ∈ (multiFeederAugGraph G Nr).kruskalFinset τ, (Imax - I e) ≤
            ∑ e ∈ T', (Imax - I e) :=
    fun T' hT' ↦ hH_conn.sum_kruskalFinset_le_sum_of_isSpanningTree hτ hT'
  obtain ⟨hsubG, _, hacyc, hbus_reach⟩ :=
    removeVirtualEdges_isAcyclic_and_feederReachable hNr hTtilde
  have hsep :
      ∀ r₁ ∈ Nr, ∀ r₂ ∈ Nr,
        (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable r₁ r₂ → r₁ = r₂ :=
    fun r₁ hr₁ r₂ hr₂ hr ↦
      feeder_not_reachable_in_removeVirtualEdges_of_minCost hTtilde Imax I hmin hvirt hr₁ hr₂ hr
  have huniq :
      ∀ v : V, ∃! r : V, r ∈ Nr ∧
        (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v r := by
    intro v
    obtain ⟨r, hr, hvr⟩ := hbus_reach v
    exact ⟨r, ⟨hr, hvr⟩, fun r' ⟨hr', hvr'⟩ ↦ (hsep r hr r' hr' (hvr.symm.trans hvr')).symm⟩
  refine ⟨hsubG, hacyc, ?_⟩
  have hSG_le : SimpleGraph.fromEdgeSet (S : Set (Sym2 V)) ≤ G :=
    (SimpleGraph.fromEdgeSet_le G).mpr (Set.sdiff_subset.trans hsubG)
  ext u v
  refine ⟨fun huv ↦ huv.mono hSG_le, fun huv ↦ ?_⟩
  obtain ⟨ru, ⟨hru, huru⟩, _⟩ := huniq u
  obtain ⟨rv, ⟨hrv, hvrv⟩, _⟩ := huniq v
  have hGr : G.Reachable ru rv :=
    (huru.mono hSG_le).symm.trans (huv.trans (hvrv.mono hSG_le))
  obtain rfl : ru = rv := hsepG ru hru rv hrv hGr
  exact huru.trans hvrv.symm

end MultiFeeder

end Papers.arxiv_2306_10835

end
