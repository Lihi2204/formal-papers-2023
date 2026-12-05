module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt DeVos, "Longer cycles in vertex
   transitive graphs", arXiv:2302.04255, https://arxiv.org/abs/2302.04255. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircumference
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2302_04255.DoubleCounting
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Connectivity and Mader-Watkins Theorem for Finite Vertex-Transitive Graphs

This module formalizes the vertex-connectivity foundations used in Matt DeVos,
*Longer cycles in vertex transitive graphs* (`arXiv:2302.04255`):

1. **2-vertex-connectivity of finite connected vertex-transitive graphs** (`main.tex:114`):
   in any finite connected graph on at least $2$ vertices, a vertex at maximum distance from a
   fixed root (a leaf of a shortest-path spanning tree) is not a cut-vertex; by vertex
   transitivity, no vertex is a cut-vertex, so every finite connected vertex-transitive graph on
   $n \ge 3$ vertices is $2$-vertex-connected (`X.IsVertexConnected 2`) and non-acyclic.
2. **2-regular connected graphs are Hamiltonian cycles** (`main.tex:95`):
   every finite connected $2$-regular simple graph contains a cycle of length `Nat.card V`
   (so `X.circumference = Nat.card V`).
3. **Mader-Watkins Theorem for finite connected vertex-transitive graphs** (`main.tex:95`):
   every finite connected vertex-transitive simple graph on $n \ge 3$ vertices is either a cycle
   (i.e. $2$-regular, with `X.HasCycleOfLength (Nat.card V)` and `X.circumference = Nat.card V`)
   or is $3$-vertex-connected (`X.IsVertexConnected 3`).
-/

public section

namespace Papers.arxiv_2302_04255

open SimpleGraph

variable {V : Type*}

section TwoConnectivity

/-- In a connected simple graph `X`, any vertex `u` at maximum graph distance from a root `r`
is not a cut-vertex (`main.tex:114`, spanning-tree leaf observation). -/
theorem not_isCutVertex_of_forall_dist_le {X : SimpleGraph V} (hconn : X.Connected)
    {r u : V} (hmax : ∀ v : V, X.dist r v ≤ X.dist r u) :
    ¬ X.IsCutVertex u := by
  classical
  rw [X.isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨a, b, hau, hbu, -, hab⟩
  have hreach_u : ∀ {v : V}, v ≠ u → ∃ p : X.Walk r v, u ∉ p.support := by
    intro v hvu
    obtain ⟨p, hplen⟩ := (hconn.preconnected r v).exists_walk_length_eq_dist
    refine ⟨p, fun hu_mem ↦ hvu ?_⟩
    have hsplit : (p.takeUntil u hu_mem).length + (p.dropUntil u hu_mem).length = p.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have hdist_u : X.dist r u ≤ (p.takeUntil u hu_mem).length :=
      X.dist_le (p.takeUntil u hu_mem)
    have hle : X.dist r v ≤ X.dist r u := hmax v
    have hdrop0 : (p.dropUntil u hu_mem).length = 0 := by omega
    exact (Walk.eq_of_length_eq_zero hdrop0).symm
  obtain ⟨pa, hpa⟩ := hreach_u hau
  obtain ⟨pb, hpb⟩ := hreach_u hbu
  have hnot : u ∉ (pa.reverse.append pb).support := by
    rw [Walk.support_append]
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hpa (by simpa [Walk.support_reverse] using h1)
    · exact hpb (List.mem_of_mem_tail h2)
  exact hnot (hab (pa.reverse.append pb))

/-- Every finite connected simple graph on a nontrivial vertex type has at least one vertex that
is not a cut-vertex (`main.tex:114`). -/
theorem exists_not_isCutVertex_of_connected [Finite V] [Nontrivial V]
    {X : SimpleGraph V} (hconn : X.Connected) :
    ∃ u : V, ¬ X.IsCutVertex u := by
  cases nonempty_fintype V
  classical
  obtain ⟨r⟩ := hconn.nonempty
  have hne : (Finset.univ.erase r).Nonempty := by
    obtain ⟨w, hwr⟩ := exists_ne r
    exact ⟨w, Finset.mem_erase.mpr ⟨hwr, Finset.mem_univ w⟩⟩
  obtain ⟨u, _, humax⟩ := Finset.exists_max_image (Finset.univ.erase r) (X.dist r) hne
  refine ⟨u, not_isCutVertex_of_forall_dist_le (r := r) hconn fun v ↦ ?_⟩
  by_cases hvr : v = r
  · subst hvr
    simp
  · exact humax v (Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩)

/-- Graph isomorphisms preserve `SimpleGraph.IsCutVertex`. -/
theorem Iso.isCutVertex_iff {W : Type*} {X : SimpleGraph V} {Y : SimpleGraph W}
    (e : X ≃g Y) {v : V} :
    Y.IsCutVertex (e v) ↔ X.IsCutVertex v := by
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support,
    SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  constructor
  · rintro ⟨a, b, ha, hb, hreach, hall⟩
    refine ⟨e.symm a, e.symm b,
      fun h ↦ ha (by simpa using congrArg e h),
      fun h ↦ hb (by simpa using congrArg e h), ?_, fun p ↦ ?_⟩
    · obtain ⟨q⟩ := hreach
      exact ⟨q.map e.symm.toHom⟩
    · have hmem := hall ((p.map e.toHom).copy (by simp) (by simp))
      rw [Walk.support_copy, Walk.support_map] at hmem
      obtain ⟨z, hz, hze⟩ := List.mem_map.mp hmem
      exact e.injective hze ▸ hz
  · rintro ⟨a, b, ha, hb, hreach, hall⟩
    refine ⟨e a, e b, e.injective.ne ha, e.injective.ne hb, ?_, fun p ↦ ?_⟩
    · obtain ⟨q⟩ := hreach
      exact ⟨q.map e.toHom⟩
    · have hmem := hall ((p.map e.symm.toHom).copy (by simp) (by simp))
      rw [Walk.support_copy, Walk.support_map] at hmem
      obtain ⟨z, hz, hze⟩ := List.mem_map.mp hmem
      have hzv : z = e v := by simpa using congrArg e hze
      exact hzv ▸ hz

/-- **2-vertex-connectivity of finite connected vertex-transitive graphs** (`main.tex:114`):
every finite connected vertex-transitive graph on $n \ge 3$ vertices is $2$-vertex-connected. -/
theorem isVertexConnected_two_of_isVertexTransitive [Finite V] {X : SimpleGraph V}
    (hconn : X.Connected) (hvt : X.IsVertexTransitive) (hn : 3 ≤ Nat.card V) :
    X.IsVertexConnected 2 := by
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu⟩ := exists_not_isCutVertex_of_connected hconn
  rw [X.isVertexConnected_two_iff]
  refine ⟨?_, hconn, fun v ↦ ?_⟩
  · rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hn
  · obtain ⟨φ, rfl⟩ := (SimpleGraph.isVertexTransitive_iff.mp hvt) u v
    rwa [Iso.isCutVertex_iff φ]

/-- In a finite $2$-vertex-connected simple graph, every vertex has degree at least `2`. -/
theorem two_le_degree_of_isVertexConnected_two [Fintype V] {X : SimpleGraph V}
    [DecidableRel X.Adj] (h2 : X.IsVertexConnected 2) (v : V) :
    2 ≤ X.degree v := by
  have h3 : 3 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using h2.add_one_le_natCard (n := 2)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hle : (2 : ℕ∞) ≤ X.degree v := h2.isEdgeConnected.le_degree
  exact_mod_cast hle

/-- Every finite $2$-vertex-connected simple graph is not acyclic. -/
theorem not_isAcyclic_of_isVertexConnected_two [Finite V] {X : SimpleGraph V}
    (h2 : X.IsVertexConnected 2) : ¬ X.IsAcyclic := by
  cases nonempty_fintype V
  classical
  intro hacyc
  have htree : X.IsTree := ⟨h2.connected (by decide), hacyc⟩
  have hedge : X.edgeFinset.card + 1 = Fintype.card V := htree.card_edgeFinset
  have hsum : Fintype.card V * 2 ≤ ∑ v : V, X.degree v := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      fun v _ ↦ two_le_degree_of_isVertexConnected_two h2 v
  rw [X.sum_degrees_eq_twice_card_edges] at hsum
  have h3 : 3 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using h2.add_one_le_natCard (n := 2)
  omega

/-- Every finite $2$-vertex-connected simple graph has circumference at least `3`. -/
theorem three_le_circumference_of_isVertexConnected_two [Finite V] {X : SimpleGraph V}
    (h2 : X.IsVertexConnected 2) : 3 ≤ X.circumference :=
  X.three_le_circumference (not_isAcyclic_of_isVertexConnected_two h2)

/-- Every finite $2$-vertex-connected simple graph contains a cycle of length `X.circumference`. -/
theorem hasCycleOfLength_circumference_of_isVertexConnected_two [Finite V] {X : SimpleGraph V}
    (h2 : X.IsVertexConnected 2) : X.HasCycleOfLength X.circumference :=
  X.hasCycleOfLength_circumference (not_isAcyclic_of_isVertexConnected_two h2)

end TwoConnectivity

section TwoRegularCycle

/-- In a vertex-transitive locally finite simple graph, all vertices have equal degree. -/
theorem degree_eq_of_isVertexTransitive {X : SimpleGraph V} [X.LocallyFinite]
    (hvt : X.IsVertexTransitive) (u v : V) :
    X.degree u = X.degree v := by
  obtain ⟨φ, rfl⟩ := (SimpleGraph.isVertexTransitive_iff.mp hvt) u v
  exact (φ.degree_eq u).symm

/-- Every finite connected $2$-regular simple graph contains a Hamiltonian cycle of length
`Nat.card V` (`main.tex:95`). -/
theorem hasCycleOfLength_natCard_of_regular_two [Fintype V] {X : SimpleGraph V}
    [DecidableRel X.Adj] (hconn : X.Connected) (hreg : ∀ v : V, X.degree v = 2) :
    X.HasCycleOfLength (Nat.card V) := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  have : Nonempty V := ⟨v₀⟩
  have hacyc : ¬ X.IsAcyclic := by
    intro hacyc
    have htree : X.IsTree := ⟨hconn, hacyc⟩
    have hedge : X.edgeFinset.card + 1 = Fintype.card V := htree.card_edgeFinset
    have hsum : ∑ v : V, X.degree v = Fintype.card V * 2 := by
      simp [hreg]
    rw [X.sum_degrees_eq_twice_card_edges] at hsum
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    omega
  obtain ⟨m, u, p, hp, rfl⟩ := X.not_isAcyclic_iff_exists_hasCycleOfLength.mp hacyc
  have h2_sub : p.toSubgraph.coe.IsVertexConnected 2 := hp.isVertexConnected_two_toSubgraph
  have hclosed : ∀ x ∈ p.support, ∀ y : V, X.Adj x y → y ∈ p.support := by
    intro x hx
    let x' : p.toSubgraph.verts := ⟨x, by simpa using hx⟩
    have hdeg_sub : 2 ≤ p.toSubgraph.coe.degree x' := by
      convert two_le_degree_of_isVertexConnected_two h2_sub x'
    let S : Finset V :=
      (p.toSubgraph.coe.neighborFinset x').map ⟨Subtype.val, Subtype.val_injective⟩
    have hS_card : 2 ≤ S.card := by
      simpa [S, p.toSubgraph.coe.card_neighborFinset_eq_degree] using hdeg_sub
    have hS_sub : S ⊆ X.neighborFinset x := by
      intro w hw
      simp only [S, Finset.mem_map, mem_neighborFinset] at hw ⊢
      obtain ⟨z, hz, rfl⟩ := hw
      exact p.toSubgraph.adj_sub hz
    have hS_eq : S = X.neighborFinset x :=
      Finset.eq_of_subset_of_card_le hS_sub (by
        rw [X.card_neighborFinset_eq_degree, hreg x]
        exact hS_card)
    intro y hxy
    have hy : y ∈ S := hS_eq ▸ (mem_neighborFinset X x y).mpr hxy
    simp only [S, Finset.mem_map, mem_neighborFinset] at hy
    obtain ⟨z, -, rfl⟩ := hy
    simpa using z.2
  have hall : ∀ w : V, w ∈ p.support := by
    intro w
    obtain ⟨q⟩ := hconn.preconnected u w
    suffices ∀ {a b : V} (r : X.Walk a b), a ∈ p.support → b ∈ p.support from
      this q p.start_mem_support
    intro a b r
    induction r with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hclosed _ ha _ hadj)
  have hfinset : p.support.toFinset = Finset.univ := by
    ext w
    simp [hall w]
  have hlen : p.length = Nat.card V := by
    rw [← card_support_toFinset_of_isCycle hp, hfinset, Finset.card_univ,
      Nat.card_eq_fintype_card]
  exact ⟨u, p, hp, hlen⟩

/-- The circumference of a finite connected $2$-regular simple graph equals `Nat.card V`. -/
theorem circumference_eq_natCard_of_regular_two [Fintype V] {X : SimpleGraph V}
    [DecidableRel X.Adj] (hconn : X.Connected) (hreg : ∀ v : V, X.degree v = 2) :
    X.circumference = Nat.card V :=
  le_antisymm X.circumference_le_natCard
    (hasCycleOfLength_natCard_of_regular_two hconn hreg).le_circumference

end TwoRegularCycle

section MaderWatkins

private lemma connected_induce_componentCompl {X : SimpleGraph V} {K : Set V}
    (C : X.ComponentCompl K) : (X.induce (C : Set V)).Connected := by
  classical
  obtain ⟨⟨u, hu⟩, hCu⟩ := C.exists_rep
  rw [connected_iff]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨u, hu, hCu⟩⟩⟩
  obtain ⟨hxK, hCx⟩ := hx
  obtain ⟨hyK, hCy⟩ := hy
  obtain ⟨p⟩ := ConnectedComponent.exact (hCx.trans hCy.symm)
  refine ⟨(p.map (Embedding.induce Kᶜ).toHom).induce (C : Set V) fun z hz ↦ ?_⟩
  rw [Walk.support_map] at hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  refine ⟨w.2, ?_⟩
  have hreach : (X.induce Kᶜ).Reachable ⟨x, hxK⟩ w := ⟨p.takeUntil w hw⟩
  exact (ConnectedComponent.sound hreach).symm.trans hCx

private lemma mem_componentCompl_of_adj {X : SimpleGraph V} {K : Set V}
    {C : X.ComponentCompl K} {u v : V} (hu : u ∈ C) (hv : v ∉ K) (huv : X.Adj u v) :
    v ∈ C := by
  obtain ⟨huK, hCu⟩ := hu
  exact ⟨hv, (X.componentComplMk_eq_of_adj huK hv huv).symm.trans hCu⟩

private lemma componentCompl_nonempty {X : SimpleGraph V} {K : Set V}
    (C : X.ComponentCompl K) : (C : Set V).Nonempty := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := C.exists_rep
  exact ⟨u, X.componentComplMk_mem hu⟩

private lemma exists_other_componentCompl_of_not_preconnected {X : SimpleGraph V} {S : Set V}
    (hnot : ¬ (X.induce Sᶜ).Preconnected) (C : X.ComponentCompl S) :
    ∃ D : X.ComponentCompl S, D ≠ C := by
  by_contra hall
  push Not at hall
  apply hnot
  intro x y
  have hx : X.componentComplMk x.2 = C := hall (X.componentComplMk x.2)
  have hy : X.componentComplMk y.2 = C := hall (X.componentComplMk y.2)
  exact ConnectedComponent.exact (hx.trans hy.symm)

private lemma disjoint_componentCompl_of_ne {X : SimpleGraph V} {S : Set V}
    {C D : X.ComponentCompl S} (hne : C ≠ D) :
    Disjoint (C : Set V) (D : Set V) := by
  rw [Set.disjoint_left]
  intro x hxC hxD
  exact hne (hxC.2.symm.trans hxD.2)

private lemma disjoint_componentCompl_sep {X : SimpleGraph V} {S : Set V}
    (C : X.ComponentCompl S) :
    Disjoint (C : Set V) S := by
  rw [Set.disjoint_left]
  intro x hxC hxS
  exact hxC.1 hxS

private lemma card_ge_of_boundary_le_two [Finite V] {X : SimpleGraph V}
    (h2 : X.IsVertexConnected 2) {m₀ : ℕ}
    (hmin : ∀ (S : Set V), S.ncard = 2 → ¬ (X.induce Sᶜ).Preconnected →
      ∀ (C : X.ComponentCompl S), m₀ ≤ (C : Set V).ncard)
    (hn : 2 * m₀ + 2 ≤ Nat.card V)
    {C S : Set V} (hC_ne : C.Nonempty) (hC_le : C.ncard ≤ m₀)
    (hS_card : S.ncard ≤ 2) (hdisj : Disjoint C S)
    (hclosed : ∀ x ∈ C, ∀ y, X.Adj x y → y ∈ C ∨ y ∈ S) :
    S.ncard = 2 ∧ m₀ ≤ C.ncard := by
  classical
  obtain ⟨x₀, hx₀C⟩ := hC_ne
  have hx₀S : x₀ ∉ S := Set.disjoint_left.mp hdisj hx₀C
  let K : X.ComponentCompl S := X.componentComplMk hx₀S
  have hK_sub : (K : Set V) ⊆ C := by
    intro y hyK
    obtain ⟨p⟩ := ConnectedComponent.exact hyK.2
    suffices ∀ {a b : (Sᶜ : Set V)} (q : (X.induce Sᶜ).Walk a b), b.1 ∈ C → a.1 ∈ C from
      this p hx₀C
    intro a b q
    induction q with
    | nil => exact id
    | @cons u v z huv tail ih =>
      intro hzC
      have hvC := ih hzC
      exact (hclosed v.1 hvC u.1 huv.symm).resolve_right u.2
  have hcompl_ne : (C ∪ S)ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have hcard_univ : (C ∪ S).ncard = Nat.card V := by
      rw [hemp, Set.ncard_univ]
    have hle : (C ∪ S).ncard ≤ C.ncard + S.ncard := Set.ncard_union_le C S
    have hpos : 1 ≤ m₀ := by
      have : 0 < C.ncard := (Set.ncard_pos (Set.toFinite C)).mpr ⟨x₀, hx₀C⟩
      omega
    omega
  obtain ⟨u, hu⟩ := hcompl_ne
  have huS : u ∉ S := fun h ↦ hu (.inr h)
  have huC : u ∉ C := fun h ↦ hu (.inl h)
  have hnot_pre : ¬ (X.induce Sᶜ).Preconnected := by
    intro hpre
    have hreach := hpre ⟨u, huS⟩ ⟨x₀, hx₀S⟩
    have huK : u ∈ (K : Set V) := ⟨huS, ConnectedComponent.sound hreach⟩
    exact huC (hK_sub huK)
  have hS_eq2 : S.ncard = 2 := by
    by_contra hne2
    have hlt2 : S.encard < 2 := by
      rw [← (Set.toFinite S).cast_ncard_eq]
      exact_mod_cast (by omega : S.ncard < 2)
    exact hnot_pre ((isVertexConnected_iff.mp h2).2 hlt2)
  exact ⟨hS_eq2, (hmin S hS_eq2 hnot_pre K).trans (Set.ncard_le_ncard hK_sub)⟩

/-- **Mader-Watkins Theorem for finite vertex-transitive graphs** (`main.tex:95`):
every finite connected vertex-transitive simple graph on $n \ge 3$ vertices is either $2$-regular
(a single cycle of length $n$) or $3$-vertex-connected (`X.IsVertexConnected 3`). -/
theorem isVertexConnected_three_or_regular_two_of_isVertexTransitive [Fintype V]
    {X : SimpleGraph V} [DecidableRel X.Adj] (hconn : X.Connected)
    (hvt : X.IsVertexTransitive) (hn : 3 ≤ Nat.card V) :
    X.IsVertexConnected 3 ∨ ∀ v : V, X.degree v = 2 := by
  classical
  have h2 : X.IsVertexConnected 2 := isVertexConnected_two_of_isVertexTransitive hconn hvt hn
  by_cases h3 : X.IsVertexConnected 3
  · exact .inl h3
  · right
    by_cases hn3 : Nat.card V = 3
    · intro v
      have hge2 : 2 ≤ X.degree v := two_le_degree_of_isVertexConnected_two h2 v
      have hlt3 : X.degree v < Fintype.card V := X.degree_lt_card_verts v
      rw [← Nat.card_eq_fintype_card, hn3] at hlt3
      omega
    · have hn4 : 4 ≤ ENat.card V := by
        rw [ENat.card_eq_coe_natCard]
        exact_mod_cast (by omega : 4 ≤ Nat.card V)
      rw [isVertexConnected_iff] at h3
      push Not at h3
      obtain ⟨S₀, hS₀_lt3, hnot₀⟩ := h3 hn4
      have hS₀_fin : S₀.Finite := Set.toFinite S₀
      have hS₀_card : S₀.ncard = 2 := by
        have hlt3 : S₀.ncard < 3 := by
          rw [← ENat.natCast_lt_natCast, hS₀_fin.cast_ncard_eq]
          exact hS₀_lt3
        by_contra hne2
        have hlt2 : S₀.encard < 2 := by
          rw [← hS₀_fin.cast_ncard_eq]
          exact_mod_cast (by omega : S₀.ncard < 2)
        exact hnot₀ ((isVertexConnected_iff.mp h2).2 hlt2)
      let P : ℕ → Prop := fun m ↦ ∃ (S : Set V), S.ncard = 2 ∧
        ¬ (X.induce Sᶜ).Preconnected ∧ ∃ C : X.ComponentCompl S, (C : Set V).ncard = m
      have hexP : ∃ m, P m := by
        obtain ⟨x, hx⟩ : S₀ᶜ.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
          have : S₀.ncard = Nat.card V := by rw [hemp, Set.ncard_univ]
          omega
        exact ⟨(X.componentComplMk hx : Set V).ncard, S₀, hS₀_card, hnot₀,
          X.componentComplMk hx, rfl⟩
      let m₀ := Nat.find hexP
      have hmin : ∀ (S : Set V), S.ncard = 2 → ¬ (X.induce Sᶜ).Preconnected →
          ∀ (C : X.ComponentCompl S), m₀ ≤ (C : Set V).ncard := fun S hSc hnp C ↦
        Nat.find_min' hexP ⟨S, hSc, hnp, C, rfl⟩
      obtain ⟨S, hS_card, hS_not_pre, C₀, hC₀_card⟩ := Nat.find_spec hexP
      let A : Set V := (C₀ : Set V)
      have hA_card : A.ncard = m₀ := hC₀_card
      have hA_fin' : A.Finite := Set.toFinite A
      have hA_ne' : A.Nonempty := componentCompl_nonempty C₀
      have hS_fin : S.Finite := Set.toFinite S
      have hA_disj_S : Disjoint A S := disjoint_componentCompl_sep C₀
      have hA_closed : ∀ x ∈ A, ∀ y, X.Adj x y → y ∈ A ∨ y ∈ S := fun x hx y hxy ↦
        if hyS : y ∈ S then .inr hyS else .inl (mem_componentCompl_of_adj hx hyS hxy)
      let Abar : Set V := (A ∪ S)ᶜ
      obtain ⟨D₀, hD₀_ne⟩ := exists_other_componentCompl_of_not_preconnected hS_not_pre C₀
      have hD₀_sub_Abar : (D₀ : Set V) ⊆ Abar := by
        intro x hxD
        rintro (hxA | hxS)
        · exact Set.disjoint_left.mp (disjoint_componentCompl_of_ne hD₀_ne) hxD hxA
        · exact hxD.1 hxS
      have hm₀_le_Abar : m₀ ≤ Abar.ncard :=
        (hmin S hS_card hS_not_pre D₀).trans (Set.ncard_le_ncard hD₀_sub_Abar)
      have hAbar_ne : Abar.Nonempty := (componentCompl_nonempty D₀).mono hD₀_sub_Abar
      have hn_bound : 2 * m₀ + 2 ≤ Nat.card V := by
        have hpart : A.ncard + S.ncard + Abar.ncard = Nat.card V := by
          have hun : (A ∪ S) ∪ Abar = Set.univ := Set.union_compl_self (A ∪ S)
          rw [← Set.ncard_univ, ← hun,
            Set.ncard_union_eq disjoint_compl_right,
            Set.ncard_union_eq hA_disj_S]
        omega
      have hS_adj_Abar : ∀ s ∈ S, ∃ z ∈ Abar, X.Adj s z := by
        intro s hs
        by_contra hno
        push Not at hno
        let S' := S \ {s}
        have hS'_card : S'.ncard = 1 := by
          have h := Set.ncard_insert_of_notMem (a := s) (s := S') (fun h ↦ h.2 rfl)
          rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hs] at h
          omega
        have hS'_lt2 : S'.encard < 2 := by
          rw [← (Set.toFinite S').cast_ncard_eq, hS'_card]
          norm_num
        obtain ⟨z, hz⟩ := hAbar_ne
        have hzS' : z ∉ S' := fun h ↦ hz (.inr h.1)
        have hsS' : s ∉ S' := fun h ↦ h.2 rfl
        obtain ⟨p⟩ := (isVertexConnected_iff.mp h2).2 hS'_lt2 ⟨s, hsS'⟩ ⟨z, hzS'⟩
        suffices ∀ {u v : (S'ᶜ : Set V)} (q : (X.induce S'ᶜ).Walk u v),
            u.1 ∈ A ∪ {s} → v.1 ∈ A ∪ {s} from by
          rcases this p (.inr rfl) with hzA | hzs
          · exact hz (.inl hzA)
          · exact hz (.inr ((show z = s from Set.mem_singleton_iff.mp hzs) ▸ hs))
        intro u v q
        induction q with
        | nil => exact id
        | @cons u w v huw tail ih =>
          intro hu
          apply ih
          rcases hu with huA | hus
          · rcases hA_closed u.1 huA w.1 huw with hwA | hwS
            · exact .inl hwA
            · by_cases hws : w.1 = s
              · exact .inr hws
              · exact (w.2 ⟨hwS, hws⟩).elim
          · have hus' : u.1 = s := hus
            by_cases hwA : w.1 ∈ A
            · exact .inl hwA
            · by_cases hwS : w.1 ∈ S
              · by_cases hws : w.1 = s
                · exact .inr hws
                · exact (w.2 ⟨hwS, hws⟩).elim
              · exact (hno w.1 (fun h ↦ h.elim hwA hwS) (hus' ▸ huw)).elim
      have hS_adj_A : ∀ s ∈ S, ∃ x ∈ A, X.Adj s x := by
        intro s hs
        by_contra hno
        push Not at hno
        let S' := S \ {s}
        have hS'_card : S'.ncard = 1 := by
          have h := Set.ncard_insert_of_notMem (a := s) (s := S') (fun h ↦ h.2 rfl)
          rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hs] at h
          omega
        have hclosed' : ∀ x ∈ A, ∀ y, X.Adj x y → y ∈ A ∨ y ∈ S' := by
          intro x hx y hxy
          rcases hA_closed x hx y hxy with hyA | hyS
          · exact .inl hyA
          · refine .inr ⟨hyS, fun hys ↦ hno x hx (Set.mem_singleton_iff.mp hys ▸ hxy.symm)⟩
        have hcard : S'.ncard = 2 :=
          (card_ge_of_boundary_le_two h2 hmin hn_bound hA_ne' (by omega)
            (by rw [hS'_card]; omega) (hA_disj_S.mono_right Set.sdiff_subset) hclosed').1
        rw [hS'_card] at hcard
        omega
      by_cases hm1 : m₀ = 1
      · obtain ⟨a, haA_eq⟩ := Set.ncard_eq_one.mp (hA_card.trans hm1)
        have hNa : X.neighborSet a = S := by
          ext y
          constructor
          · intro hay
            have ha : a ∈ A := haA_eq ▸ Set.mem_singleton a
            rcases hA_closed a ha y hay with hyA | hyS
            · exact (hay.ne (haA_eq ▸ hyA).symm).elim
            · exact hyS
          · intro hyS
            obtain ⟨x, hxA, hyx⟩ := hS_adj_A y hyS
            have hxa : x = a := Set.mem_singleton_iff.mp (haA_eq ▸ hxA)
            exact hxa ▸ hyx.symm
        have hdeg_a : X.degree a = 2 := by
          rw [← X.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
          have hns : (X.neighborFinset a : Set V) = S := by
            rw [← hNa]
            ext y
            simp
          rw [hns, hS_card]
        exact fun v ↦ (degree_eq_of_isVertexTransitive hvt v a).trans hdeg_a
      · exfalso
        have hm2 : 2 ≤ m₀ := by
          have hpos : 0 < m₀ := hA_card ▸ (Set.ncard_pos hA_fin').mpr hA_ne'
          omega
        obtain ⟨s₁, hs₁S⟩ : S.Nonempty := (Set.ncard_pos hS_fin).mp (by omega)
        obtain ⟨a₀, ha₀A⟩ := hA_ne'
        obtain ⟨e, he⟩ := (SimpleGraph.isVertexTransitive_iff.mp hvt) s₁ a₀
        let T : Set V := e '' S
        let B : Set V := e '' A
        let Bbar : Set V := (B ∪ T)ᶜ
        have hT_fin : T.Finite := hS_fin.image e
        have hT_card : T.ncard = 2 := by
          rw [Set.ncard_image_of_injective _ e.injective]
          exact hS_card
        have hB_fin : B.Finite := hA_fin'.image e
        have hB_card : B.ncard = m₀ := by
          rw [Set.ncard_image_of_injective _ e.injective]
          exact hA_card
        have ha₀T : a₀ ∈ T := ⟨s₁, hs₁S, he⟩
        have hB_disj_T : Disjoint B T := Set.disjoint_image_of_injective e.injective hA_disj_S
        have hB_closed : ∀ x ∈ B, ∀ y, X.Adj x y → y ∈ B ∨ y ∈ T := by
          rintro _ ⟨x, hxA, rfl⟩ y hxy
          have h1' : X.Adj x (e.symm y) := by simpa using e.symm.map_rel_iff.mpr hxy
          rcases hA_closed x hxA (e.symm y) h1' with hyA | hyS
          · exact .inl ⟨e.symm y, hyA, e.apply_symm_apply y⟩
          · exact .inr ⟨e.symm y, hyS, e.apply_symm_apply y⟩
        have hT_adj_B : ∀ t ∈ T, ∃ b ∈ B, X.Adj t b := by
          rintro _ ⟨s, hs, rfl⟩
          obtain ⟨x, hxA, hsx⟩ := hS_adj_A s hs
          exact ⟨e x, ⟨x, hxA, rfl⟩, e.map_rel_iff.mpr hsx⟩
        have hpartS : (S ∩ B).ncard + (S ∩ T).ncard + (S ∩ Bbar).ncard = 2 := by
          have hdisj1 : Disjoint (S ∩ B) (S ∩ T) :=
            hB_disj_T.mono Set.inter_subset_right Set.inter_subset_right
          have hdisj2 : Disjoint ((S ∩ B) ∪ (S ∩ T)) (S ∩ Bbar) := by
            rw [Set.disjoint_left]
            rintro x (⟨_, h⟩ | ⟨_, h⟩) ⟨_, hbar⟩
            · exact hbar (.inl h)
            · exact hbar (.inr h)
          have hun : ((S ∩ B) ∪ (S ∩ T)) ∪ (S ∩ Bbar) = S := by
            ext x
            simp only [Set.mem_union, Set.mem_inter_iff, Bbar, Set.mem_compl_iff]
            tauto
          rw [← Set.ncard_union_eq hdisj1, ← Set.ncard_union_eq hdisj2, hun, hS_card]
        have hpartT : (T ∩ A).ncard + (S ∩ T).ncard + (T ∩ Abar).ncard = 2 := by
          have hST : T ∩ S = S ∩ T := Set.inter_comm T S
          have hdisj1 : Disjoint (T ∩ A) (T ∩ S) :=
            hA_disj_S.mono Set.inter_subset_right Set.inter_subset_right
          have hdisj2 : Disjoint ((T ∩ A) ∪ (T ∩ S)) (T ∩ Abar) := by
            rw [Set.disjoint_left]
            rintro x (⟨_, h⟩ | ⟨_, h⟩) ⟨_, hbar⟩
            · exact hbar (.inl h)
            · exact hbar (.inr h)
          have hun : ((T ∩ A) ∪ (T ∩ S)) ∪ (T ∩ Abar) = T := by
            ext x
            simp only [Set.mem_union, Set.mem_inter_iff, Abar, Set.mem_compl_iff]
            tauto
          rw [← hST, ← Set.ncard_union_eq hdisj1, ← Set.ncard_union_eq hdisj2, hun, hT_card]
        have hpartB : (A ∩ B).ncard + (S ∩ B).ncard + (Abar ∩ B).ncard = m₀ := by
          have hdisj1 : Disjoint (A ∩ B) (S ∩ B) :=
            hA_disj_S.mono Set.inter_subset_left Set.inter_subset_left
          have hdisj2 : Disjoint ((A ∩ B) ∪ (S ∩ B)) (Abar ∩ B) := by
            rw [Set.disjoint_left]
            rintro x (⟨h, _⟩ | ⟨h, _⟩) ⟨hbar, _⟩
            · exact hbar (.inl h)
            · exact hbar (.inr h)
          have hun : ((A ∩ B) ∪ (S ∩ B)) ∪ (Abar ∩ B) = B := by
            ext x
            simp only [Set.mem_union, Set.mem_inter_iff, Abar, Set.mem_compl_iff]
            tauto
          rw [← Set.ncard_union_eq hdisj1, ← Set.ncard_union_eq hdisj2, hun, hB_card]
        have hpartA : (A ∩ B).ncard + (T ∩ A).ncard + (A ∩ Bbar).ncard = m₀ := by
          have hdisj1 : Disjoint (A ∩ B) (T ∩ A) :=
            hB_disj_T.mono Set.inter_subset_right Set.inter_subset_left
          have hdisj2 : Disjoint ((A ∩ B) ∪ (T ∩ A)) (A ∩ Bbar) := by
            rw [Set.disjoint_left]
            rintro x (⟨_, h⟩ | ⟨h, _⟩) ⟨_, hbar⟩
            · exact hbar (.inl h)
            · exact hbar (.inr h)
          have hun : ((A ∩ B) ∪ (T ∩ A)) ∪ (A ∩ Bbar) = A := by
            ext x
            simp only [Set.mem_union, Set.mem_inter_iff, Bbar, Set.mem_compl_iff]
            tauto
          rw [← Set.ncard_union_eq hdisj1, ← Set.ncard_union_eq hdisj2, hun, hA_card]
        have hcorner_AB : (A ∩ B).Nonempty →
            3 ≤ (S ∩ B).ncard + (S ∩ T).ncard + (T ∩ A).ncard := by
          intro hne
          let Bd := (S ∩ B) ∪ (S ∩ T) ∪ (T ∩ A)
          have hBd_le : Bd.ncard ≤ (S ∩ B).ncard + (S ∩ T).ncard + (T ∩ A).ncard :=
            (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
          have hdisj : Disjoint (A ∩ B) Bd := by
            rw [Set.disjoint_left]
            rintro x ⟨hxA, hxB⟩ ((⟨hxS, _⟩ | ⟨hxS, _⟩) | ⟨hxT, _⟩)
            · exact Set.disjoint_left.mp hA_disj_S hxA hxS
            · exact Set.disjoint_left.mp hA_disj_S hxA hxS
            · exact Set.disjoint_left.mp hB_disj_T hxB hxT
          have hcl : ∀ x ∈ A ∩ B, ∀ y, X.Adj x y → y ∈ A ∩ B ∨ y ∈ Bd := by
            intro x ⟨hxA, hxB⟩ y hxy
            rcases hA_closed x hxA y hxy with hyA | hyS <;>
              rcases hB_closed x hxB y hxy with hyB | hyT
            · exact .inl ⟨hyA, hyB⟩
            · exact .inr (.inr ⟨hyT, hyA⟩)
            · exact .inr (.inl (.inl ⟨hyS, hyB⟩))
            · exact .inr (.inl (.inr ⟨hyS, hyT⟩))
          by_contra hlt
          have hge := (card_ge_of_boundary_le_two h2 hmin hn_bound hne
            (by omega) (by omega) hdisj hcl).2
          have hta_pos : 0 < (T ∩ A).ncard :=
            (Set.ncard_pos (Set.toFinite (T ∩ A))).mpr ⟨a₀, ha₀T, ha₀A⟩
          omega
        have hcorner_ABbar : (A ∩ Bbar).Nonempty →
            3 ≤ (S ∩ Bbar).ncard + (S ∩ T).ncard + (T ∩ A).ncard := by
          intro hne
          let Bd := (S ∩ Bbar) ∪ (S ∩ T) ∪ (T ∩ A)
          have hBd_le : Bd.ncard ≤ (S ∩ Bbar).ncard + (S ∩ T).ncard + (T ∩ A).ncard :=
            (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
          have hdisj : Disjoint (A ∩ Bbar) Bd := by
            rw [Set.disjoint_left]
            rintro x ⟨hxA, hxBb⟩ ((⟨hxS, _⟩ | ⟨hxS, _⟩) | ⟨hxT, _⟩)
            · exact Set.disjoint_left.mp hA_disj_S hxA hxS
            · exact Set.disjoint_left.mp hA_disj_S hxA hxS
            · exact hxBb (.inr hxT)
          have hcl : ∀ x ∈ A ∩ Bbar, ∀ y, X.Adj x y → y ∈ A ∩ Bbar ∨ y ∈ Bd := by
            intro x ⟨hxA, hxBb⟩ y hxy
            rcases hA_closed x hxA y hxy with hyA | hyS
            · by_cases hyB : y ∈ B
              · rcases hB_closed y hyB x hxy.symm with hxB | hxT
                · exact (hxBb (.inl hxB)).elim
                · exact (hxBb (.inr hxT)).elim
              · by_cases hyT : y ∈ T
                · exact .inr (.inr ⟨hyT, hyA⟩)
                · exact .inl ⟨hyA, fun h ↦ h.elim hyB hyT⟩
            · by_cases hyB : y ∈ B
              · rcases hB_closed y hyB x hxy.symm with hxB | hxT
                · exact (hxBb (.inl hxB)).elim
                · exact (hxBb (.inr hxT)).elim
              · by_cases hyT : y ∈ T
                · exact .inr (.inl (.inr ⟨hyS, hyT⟩))
                · exact .inr (.inl (.inl ⟨hyS, fun h ↦ h.elim hyB hyT⟩))
          by_contra hlt
          have hge := (card_ge_of_boundary_le_two h2 hmin hn_bound hne
            (by omega) (by omega) hdisj hcl).2
          have hta_pos : 0 < (T ∩ A).ncard :=
            (Set.ncard_pos (Set.toFinite (T ∩ A))).mpr ⟨a₀, ha₀T, ha₀A⟩
          omega
        have hcorner_AbarB_empty : (S ∩ B).ncard + (S ∩ T).ncard + (T ∩ Abar).ncard < 2 →
            Abar ∩ B = ∅ := by
          intro hlt
          by_contra hne
          have hne' : (Abar ∩ B).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
          let Bd := (S ∩ B) ∪ (S ∩ T) ∪ (T ∩ Abar)
          have hBd_le : Bd.ncard ≤ (S ∩ B).ncard + (S ∩ T).ncard + (T ∩ Abar).ncard :=
            (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
          have hdisj : Disjoint (Abar ∩ B) Bd := by
            rw [Set.disjoint_left]
            rintro x ⟨hxAb, hxB⟩ ((⟨hxS, _⟩ | ⟨hxS, _⟩) | ⟨hxT, _⟩)
            · exact hxAb (.inr hxS)
            · exact hxAb (.inr hxS)
            · exact Set.disjoint_left.mp hB_disj_T hxB hxT
          have hcl : ∀ x ∈ Abar ∩ B, ∀ y, X.Adj x y → y ∈ Abar ∩ B ∨ y ∈ Bd := by
            intro x ⟨hxAb, hxB⟩ y hxy
            rcases hB_closed x hxB y hxy with hyB | hyT
            · by_cases hyA : y ∈ A
              · rcases hA_closed y hyA x hxy.symm with hxA | hxS
                · exact (hxAb (.inl hxA)).elim
                · exact (hxAb (.inr hxS)).elim
              · by_cases hyS : y ∈ S
                · exact .inr (.inl (.inl ⟨hyS, hyB⟩))
                · exact .inl ⟨fun h ↦ h.elim hyA hyS, hyB⟩
            · by_cases hyA : y ∈ A
              · rcases hA_closed y hyA x hxy.symm with hxA | hxS
                · exact (hxAb (.inl hxA)).elim
                · exact (hxAb (.inr hxS)).elim
              · by_cases hyS : y ∈ S
                · exact .inr (.inl (.inr ⟨hyS, hyT⟩))
                · exact .inr (.inr ⟨hyT, fun h ↦ h.elim hyA hyS⟩)
          have hcard := (card_ge_of_boundary_le_two h2 hmin hn_bound hne'
            (by omega) (by omega) hdisj hcl).1
          omega
        have hcontra_SB : (S ∩ B).Nonempty → Abar ∩ B = ∅ → T ∩ Abar = ∅ → False := by
          rintro ⟨s, hsS, hsB⟩ hAbB hTAb
          obtain ⟨z, hzAb, hsz⟩ := hS_adj_Abar s hsS
          rcases hB_closed s hsB z hsz with hzB | hzT
          · exact (Set.eq_empty_iff_forall_notMem.mp hAbB) z ⟨hzAb, hzB⟩
          · exact (Set.eq_empty_iff_forall_notMem.mp hTAb) z ⟨hzT, hzAb⟩
        have hta_pos : 1 ≤ (T ∩ A).ncard :=
          Nat.one_le_iff_ne_zero.mpr
            ((Set.ncard_pos (Set.toFinite (T ∩ A))).mpr ⟨a₀, ha₀T, ha₀A⟩).ne'
        have hta_le2 : (T ∩ A).ncard ≤ 2 := by omega
        rcases eq_or_lt_of_le hta_le2 with hta2 | hta_lt2
        · have hST0 : (S ∩ T).ncard = 0 := by omega
          have hTAb0 : (T ∩ Abar).ncard = 0 := by omega
          have hTAb_emp : T ∩ Abar = ∅ := (Set.ncard_eq_zero).mp hTAb0
          by_cases hSB0 : (S ∩ B).ncard = 0
          · have hAbB_emp : Abar ∩ B = ∅ := hcorner_AbarB_empty (by omega)
            have hAbB0 : (Abar ∩ B).ncard = 0 := by rw [hAbB_emp]; simp
            omega
          · by_cases hSB1 : (S ∩ B).ncard = 1
            · have hAbB_emp : Abar ∩ B = ∅ := hcorner_AbarB_empty (by omega)
              have hSB_ne : (S ∩ B).Nonempty :=
                (Set.ncard_pos (Set.toFinite (S ∩ B))).mp (by omega)
              exact hcontra_SB hSB_ne hAbB_emp hTAb_emp
            · have hSB2 : (S ∩ B).ncard = 2 := by omega
              have hSBbar0 : (S ∩ Bbar).ncard = 0 := by omega
              have hABbar_emp : A ∩ Bbar = ∅ := by
                by_contra hne
                have := hcorner_ABbar (Set.nonempty_iff_ne_empty.mpr hne)
                omega
              have hABbar0 : (A ∩ Bbar).ncard = 0 := by rw [hABbar_emp]; simp
              have hAbB0 : (Abar ∩ B).ncard = 0 := by omega
              have hAbB_emp : Abar ∩ B = ∅ := (Set.ncard_eq_zero).mp hAbB0
              have hSB_ne : (S ∩ B).Nonempty :=
                (Set.ncard_pos (Set.toFinite (S ∩ B))).mp (by omega)
              exact hcontra_SB hSB_ne hAbB_emp hTAb_emp
        · have hta1 : (T ∩ A).ncard = 1 := by omega
          by_cases hAB_ne : (A ∩ B).Nonempty
          · have h1' := hcorner_AB hAB_ne
            by_cases hABbar_ne : (A ∩ Bbar).Nonempty
            · have h2' := hcorner_ABbar hABbar_ne
              omega
            · rw [Set.not_nonempty_iff_eq_empty] at hABbar_ne
              have hABbar0 : (A ∩ Bbar).ncard = 0 := by rw [hABbar_ne]; simp
              have hTAb0 : (T ∩ Abar).ncard = 0 := by omega
              have hAbB0 : (Abar ∩ B).ncard = 0 := by omega
              have hAbB_emp : Abar ∩ B = ∅ := (Set.ncard_eq_zero).mp hAbB0
              have hTAb_emp : T ∩ Abar = ∅ := (Set.ncard_eq_zero).mp hTAb0
              have hSB_ne : (S ∩ B).Nonempty :=
                (Set.ncard_pos (Set.toFinite (S ∩ B))).mp (by omega)
              exact hcontra_SB hSB_ne hAbB_emp hTAb_emp
          · rw [Set.not_nonempty_iff_eq_empty] at hAB_ne
            have hAB0 : (A ∩ B).ncard = 0 := by rw [hAB_ne]; simp
            have hABbar_ne : (A ∩ Bbar).Nonempty :=
              (Set.ncard_pos (Set.toFinite (A ∩ Bbar))).mp (by omega)
            have h2' := hcorner_ABbar hABbar_ne
            have hSB0 : (S ∩ B).ncard = 0 := by omega
            have hSB_emp : S ∩ B = ∅ := (Set.ncard_eq_zero).mp hSB0
            obtain ⟨b, hbB, ha₀b⟩ := hT_adj_B a₀ ha₀T
            rcases hA_closed a₀ ha₀A b ha₀b with hbA | hbS
            · exact (Set.eq_empty_iff_forall_notMem.mp hAB_ne) b ⟨hbA, hbB⟩
            · exact (Set.eq_empty_iff_forall_notMem.mp hSB_emp) b ⟨hbS, hbB⟩

/-- **Mader-Watkins dichotomy for finite connected vertex-transitive graphs** (`main.tex:95`):
every finite connected vertex-transitive simple graph on $n \ge 3$ vertices either is
$3$-vertex-connected (`X.IsVertexConnected 3`) or contains a Hamiltonian cycle of length
`Nat.card V` (`X.HasCycleOfLength (Nat.card V)` and `X.circumference = Nat.card V`). -/
theorem isVertexConnected_three_or_circumference_eq_natCard_of_isVertexTransitive [Finite V]
    {X : SimpleGraph V} (hconn : X.Connected) (hvt : X.IsVertexTransitive)
    (hn : 3 ≤ Nat.card V) :
    X.IsVertexConnected 3 ∨
      (X.HasCycleOfLength (Nat.card V) ∧ X.circumference = Nat.card V) := by
  cases nonempty_fintype V
  classical
  rcases isVertexConnected_three_or_regular_two_of_isVertexTransitive hconn hvt hn with h3 | hreg
  · exact .inl h3
  · exact .inr ⟨hasCycleOfLength_natCard_of_regular_two hconn hreg,
      circumference_eq_natCard_of_regular_two hconn hreg⟩

end MaderWatkins

end Papers.arxiv_2302_04255
