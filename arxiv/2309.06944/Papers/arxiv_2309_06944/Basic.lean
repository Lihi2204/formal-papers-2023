module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Kardoš, Edita Máčajová, Jean Paul
   Zerafa, "Three-Cuts are a Charm: Acyclicity in 3-Connected Cubic Graphs", arXiv:2309.06944,
   https://arxiv.org/abs/2309.06944, DOI: https://doi.org/10.1007/s00493-024-00126-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Foundations for Acyclicity and Circuit-Hitting in Cubic Graphs

Foundations for arXiv:2309.06944 (*Three-cuts are a charm: acyclicity in 3-connected cubic
graphs*): cubic graphs, perfect matchings and $1^+$-factors, disjoint circuit collections and
acyclic-quelling equivalence, cyclic edge-cuts and cyclic edge-connectivity, Hamiltonian cubic
and Hamiltonian cubic graphs.

## Main declarations
- `IsCubic`, `isCubic_iff_isRegularOfDegree`, `iso_isCubic_iff`
- `IsPerfectMatchingSet`, `IsPerfectMatchingSet.symmDiff_four_cycle`,
  `exists_isPerfectMatchingSet_iff_exists_isPerfectMatching`,
  `IsOnePlusFactor`
- `cycleVerts`, `cycleMap`,
  `IsDisjointCircuitCollection`, `IsCubic.disjoint_verts_iff_disjoint_edges`
- `HasAcyclicQuellingAt`, `HasCircuitHittingAt`,
  `HasCircuitHitting`,
  `IsCubic.hasAcyclicQuellingAt_iff_hasCircuitHittingAt`,
  `IsCubic.exists_quelling_acyclic_iff_exists_hitting_circuits`
- `edgeCut`, `IsCyclicEdgeCut`, `cyclicEdgeConnectivity`,
  `IsCyclicallyEdgeConnected`,
  `IsCubic.isCyclicallyEdgeConnected_three_iff`,
  `IsCubic.no_triangle_of_isCyclicallyEdgeConnected_four`,
  `IsCubic.no_four_cycle_of_isCyclicallyEdgeConnected_five`,
  `IsCubic.card_eq_two_of_ncard_edgeCut_eq_four_of_cyc5`
- `IsCubic.exists_perfectMatchingSet_hitting_of_isHamiltonian`

## Source correspondence
In `Manuscript.tex`:
- Section 1:
  `IsCubic.hasAcyclicQuellingAt_iff_hasCircuitHittingAt`.
- Section 1.1: `edgeCut`, `IsCyclicEdgeCut`,
  `cyclicEdgeConnectivity`, `IsCyclicallyEdgeConnected`,
  `IsOnePlusFactor`.
- Section 2:
  `IsCubic.exists_perfectMatchingSet_hitting_of_isHamiltonian`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 1. Cubic Graphs -/

section Cubic

variable {V W : Type*}

/-- A simple graph is cubic (3-regular) if every vertex has exactly 3 neighbors. -/
def IsCubic (G : SimpleGraph V) : Prop := ∀ v : V, (G.neighborSet v).encard = 3
lemma isCubic_def (G : SimpleGraph V) : IsCubic G = ∀ v : V, (G.neighborSet v).encard = 3 := rfl
@[simp, grind =] lemma isCubic_iff (G : SimpleGraph V) :
    IsCubic G ↔ ∀ v : V, (G.neighborSet v).encard = 3 := Iff.rfl

/-- Every vertex in a cubic graph has a finite neighbor set. -/
lemma IsCubic.neighborSet_finite {G : SimpleGraph V} (hG : IsCubic G) (v : V) :
    (G.neighborSet v).Finite := Set.finite_of_encard_eq_coe (hG v)

/-- Every vertex in a cubic graph has `ncard` of its neighbor set equal to 3. -/
lemma IsCubic.ncard_neighborSet {G : SimpleGraph V} (hG : IsCubic G) (v : V) :
    (G.neighborSet v).ncard = 3 := by rw [Set.ncard_def, hG v]; rfl

/-- At any vertex with finite neighbor set, a cubic graph has degree 3. -/
lemma IsCubic.degree_eq {G : SimpleGraph V} (hG : IsCubic G) (v : V)
    [Fintype (G.neighborSet v)] : G.degree v = 3 := by
  have h := hG v
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, G.card_neighborSet_eq_degree] at h
  exact_mod_cast h

/-- On a finite graph with decidable adjacency, `IsCubic` equals `IsRegularOfDegree 3`. -/
lemma isCubic_iff_isRegularOfDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsCubic G ↔ G.IsRegularOfDegree 3 :=
  ⟨fun hG v ↦ hG.degree_eq v, fun hreg v ↦ by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, G.card_neighborSet_eq_degree, hreg v]
    rfl⟩

/-- Graph isomorphisms preserve `IsCubic`. -/
lemma iso_isCubic_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsCubic G ↔ IsCubic H := by
  have himg : ∀ v : V, e '' G.neighborSet v = H.neighborSet (e v) := fun v ↦ by
    ext w; simp only [Set.mem_image, mem_neighborSet]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ e.map_adj_iff.mpr hu,
      fun hw ↦ ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩
  exact ⟨fun hG w ↦ by
      rw [← e.apply_symm_apply w, ← himg (e.symm w), e.injective.encard_image]; exact hG _,
    fun hH v ↦ by rw [← e.injective.encard_image, himg v]; exact hH (e v)⟩

/-- Handshaking identity for finite cubic graphs: `2 * |E(G)| = 3 * |V(G)|`. -/
lemma IsCubic.two_mul_card_edgeFinset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsCubic G) : 2 * G.edgeFinset.card = 3 * Fintype.card V := by
  rw [← G.sum_degrees_eq_twice_card_edges, Finset.sum_congr rfl fun v _ ↦ hG.degree_eq v]
  simp [Nat.mul_comm]

/-- Every finite cubic graph has an even number of vertices. -/
lemma IsCubic.even_card [Fintype V] {G : SimpleGraph V} (hG : IsCubic G) :
    Even (Fintype.card V) := by
  classical
  have := hG.two_mul_card_edgeFinset; rw [Nat.even_iff]; omega

/-- Every nonempty finite cubic graph has at least 4 vertices. -/
lemma IsCubic.four_le_card [Fintype V] [Nonempty V] {G : SimpleGraph V} (hG : IsCubic G) :
    4 ≤ Fintype.card V := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have := hG.degree_eq v; have := G.degree_lt_card_verts v; omega

/-- Every vertex of a cubic graph has exactly three pairwise distinct neighbors. -/
lemma IsCubic.exists_three_neighbors {G : SimpleGraph V} (hG : IsCubic G) (v : V) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.neighborSet v = {a, b, c} :=
  Set.encard_eq_three.mp (hG v)

end Cubic

/-! ### 2. Perfect Matchings and $1^+$-Factors -/

section MatchingsAndFactors

variable {V W : Type*}

/-- An edge set $M \subseteq E(G)$ is a perfect matching of $G$ if every vertex is incident to a
unique edge in $M$. -/
def IsPerfectMatchingSet (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  M ⊆ G.edgeSet ∧ ∀ v : V, ∃! w : V, s(v, w) ∈ M
lemma isPerfectMatchingSet_def (G : SimpleGraph V) (M : Set (Sym2 V)) :
    IsPerfectMatchingSet G M = (M ⊆ G.edgeSet ∧ ∀ v : V, ∃! w : V, s(v, w) ∈ M) := rfl
@[simp, grind =] lemma isPerfectMatchingSet_iff (G : SimpleGraph V) (M : Set (Sym2 V)) :
    IsPerfectMatchingSet G M ↔ M ⊆ G.edgeSet ∧ ∀ v : V, ∃! w : V, s(v, w) ∈ M := Iff.rfl

/-- Every edge of a perfect matching belongs to `G.edgeSet`. -/
lemma IsPerfectMatchingSet.mem_edgeSet {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : IsPerfectMatchingSet G M) {e : Sym2 V} (he : e ∈ M) : e ∈ G.edgeSet := hM.1 he

/-- No element of a perfect matching is diagonal. -/
lemma IsPerfectMatchingSet.not_isDiag {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : IsPerfectMatchingSet G M) {e : Sym2 V} (he : e ∈ M) : ¬ e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (hM.mem_edgeSet he)

/-- Uniqueness of the partner of a vertex in a perfect matching. -/
lemma IsPerfectMatchingSet.eq_of_mem_left {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : IsPerfectMatchingSet G M) {v w₁ w₂ : V} (h₁ : s(v, w₁) ∈ M) (h₂ : s(v, w₂) ∈ M) :
    w₁ = w₂ := (hM.2 v).unique h₁ h₂

/-- Switching a perfect matching $M$ along an alternating 4-cycle $(a, b, c, d)$ with
$ab, cd \in M$ and $bc, da \in E(G)$ yields another perfect matching. -/
theorem IsPerfectMatchingSet.symmDiff_four_cycle {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : IsPerfectMatchingSet G M) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hmab : s(a, b) ∈ M) (hmcd : s(c, d) ∈ M)
    (hgebc : s(b, c) ∈ G.edgeSet) (hgeda : s(d, a) ∈ G.edgeSet) :
    IsPerfectMatchingSet G ((M \ {s(a, b), s(c, d)}) ∪ {s(b, c), s(d, a)}) := by
  refine ⟨fun e he ↦ he.elim (fun h ↦ hM.1 h.1) (fun h ↦ h.elim (· ▸ hgebc) (· ▸ hgeda)),
    fun v ↦ ?_⟩
  have hcase : ∀ {p q s : V}, s(p, q) ∈ M → s(p, q) ∈ ({s(a, b), s(c, d)} : Set (Sym2 V)) →
      s(p, s) ∈ ({s(b, c), s(d, a)} : Set (Sym2 V)) →
      (∀ w, s(p, w) ∈ ({s(b, c), s(d, a)} : Set (Sym2 V)) → w = s) →
      ∃! w : V, s(p, w) ∈ (M \ {s(a, b), s(c, d)}) ∪ {s(b, c), s(d, a)} :=
    fun hmpq hdel hadd huniq ↦ ⟨_, Or.inr hadd, fun w hw ↦ hw.elim
      (fun ⟨hwM, hn⟩ ↦ (hn (hM.eq_of_mem_left hwM hmpq ▸ hdel)).elim) (huniq w)⟩
  by_cases hva : v = a
  · subst hva; exact hcase hmab (Or.inl rfl) (Or.inr Sym2.eq_swap) fun w hw ↦ by
      rcases hw with h | h <;> rcases Sym2.eq_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> tauto
  · by_cases hvb : v = b
    · subst hvb; exact hcase (Sym2.eq_swap ▸ hmab) (Or.inl Sym2.eq_swap) (Or.inl rfl) fun w hw ↦ by
        rcases hw with h | h <;> rcases Sym2.eq_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> tauto
    · by_cases hvc : v = c
      · subst hvc; exact hcase hmcd (Or.inr rfl) (Or.inl Sym2.eq_swap) fun w hw ↦ by
          rcases hw with h | h <;> rcases Sym2.eq_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> tauto
      · by_cases hvd : v = d
        · subst hvd; exact hcase (Sym2.eq_swap ▸ hmcd) (Or.inr Sym2.eq_swap) (Or.inr rfl)
            fun w hw ↦ by
              rcases hw with h | h <;> rcases Sym2.eq_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> tauto
        · obtain ⟨w, hvw, hwuniq⟩ := hM.2 v
          refine ⟨w, Or.inl ⟨hvw, ?_⟩, fun u hu ↦ hu.elim (fun h ↦ hwuniq u h.1) ?_⟩ <;>
            (rintro (h | h) <;> rcases Sym2.eq_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> tauto)

private lemma sym2_mem_image_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set (Sym2 V)} {u v : V} : s(e u, e v) ∈ Sym2.map e '' S ↔ s(u, v) ∈ S :=
  ⟨fun ⟨x, hx, hxeq⟩ ↦ by
      have hx' : x = s(u, v) := Sym2.map.injective e.injective (hxeq.trans (Sym2.map_mk e u v).symm)
      exact hx' ▸ hx,
    fun huv ↦ ⟨s(u, v), huv, Sym2.map_mk e u v⟩⟩

private lemma iso_image_edgeSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Sym2.map e '' G.edgeSet = H.edgeSet := by
  ext y; induction y using Sym2.inductionOn with
  | _ w₁ w₂ =>
    rw [show s(w₁, w₂) = s(e (e.symm w₁), e (e.symm w₂)) by simp, sym2_mem_image_map_iff e]
    simp only [mem_edgeSet]; exact e.map_adj_iff.symm

private lemma sym2_image_map_symm_cancel {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set (Sym2 W)) : Sym2.map e '' (Sym2.map e.symm '' S) = S := by
  ext y; simp only [Set.mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨z, hz, h⟩ ↦ by rw [← h]; simpa [Sym2.map_map] using hz,
    fun hy ↦ ⟨y, hy, by simp [Sym2.map_map]⟩⟩

private lemma sym2_image_symm_map_cancel {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set (Sym2 V)) : Sym2.map e.symm '' (Sym2.map e '' S) = S :=
  sym2_image_map_symm_cancel e.symm S

private lemma iso_isPerfectMatchingSet_mp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {M : Set (Sym2 V)} (hM : IsPerfectMatchingSet G M) :
    IsPerfectMatchingSet H (Sym2.map e '' M) :=
  ⟨(Set.image_mono hM.1).trans (iso_image_edgeSet e).subset, fun w ↦ by
    obtain ⟨u, hu, huniq⟩ := hM.2 (e.symm w)
    refine ⟨e u, ?_, fun w' hw' ↦ ?_⟩
    · change s(w, e u) ∈ Sym2.map e '' M
      rw [← e.apply_symm_apply w, sym2_mem_image_map_iff e]; exact hu
    · change s(w, w') ∈ Sym2.map e '' M at hw'
      rw [← e.apply_symm_apply w, ← e.apply_symm_apply w', sym2_mem_image_map_iff e] at hw'
      rw [← e.apply_symm_apply w', huniq (e.symm w') hw']⟩

/-- Graph isomorphisms preserve perfect matching edge sets. -/
lemma iso_isPerfectMatchingSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {M : Set (Sym2 V)} :
    IsPerfectMatchingSet G M ↔ IsPerfectMatchingSet H (Sym2.map e '' M) :=
  ⟨iso_isPerfectMatchingSet_mp e, fun hM ↦ by
    have h := iso_isPerfectMatchingSet_mp e.symm hM
    rwa [sym2_image_symm_map_cancel e M] at h⟩

/-- Bridge between `IsPerfectMatchingSet` and Mathlib's `Subgraph.IsPerfectMatching`, preserving
edge membership and acyclicity of `G \ (F ∪ M)`. -/
theorem exists_isPerfectMatchingSet_iff_exists_isPerfectMatching {G : SimpleGraph V}
    (F : Set (Sym2 V)) (e : Sym2 V) :
    (∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ e ∈ M ∧ (G.deleteEdges (F ∪ M)).IsAcyclic) ↔
      (∃ M' : G.Subgraph, M'.IsPerfectMatching ∧ e ∈ M'.edgeSet ∧
        (G.deleteEdges (F ∪ M'.edgeSet)).IsAcyclic) := by
  refine ⟨fun ⟨M, hM, heM, hacyc⟩ ↦ ?_, fun ⟨M', hM', heM', hacyc⟩ ↦
    ⟨M'.edgeSet, ⟨M'.edgeSet_subset, fun v ↦ by
      simpa [Subgraph.mem_edgeSet] using Subgraph.isPerfectMatching_iff.mp hM' v⟩, heM', hacyc⟩⟩
  let M' : G.Subgraph :=
    { verts := Set.univ, Adj := fun u v ↦ s(u, v) ∈ M, adj_sub := fun h ↦ hM.1 h,
      edge_vert := fun _ ↦ trivial, symm := ⟨fun _ _ h ↦ Sym2.eq_swap ▸ h⟩ }
  have hedge : M'.edgeSet = M := by ext x; induction x using Sym2.inductionOn with | _ u v => rfl
  refine ⟨M', Subgraph.isPerfectMatching_iff.mpr hM.2, ?_, ?_⟩ <;> rwa [hedge]

/-- An edge set $F \subseteq E(G)$ is a $1^+$-factor of $G$ if every vertex of $G$ is incident to
at least one edge in $F$. -/
def IsOnePlusFactor (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ ∀ v : V, ∃ w : V, s(v, w) ∈ F
lemma isOnePlusFactor_def (G : SimpleGraph V) (F : Set (Sym2 V)) :
    IsOnePlusFactor G F = (F ⊆ G.edgeSet ∧ ∀ v : V, ∃ w : V, s(v, w) ∈ F) := rfl
@[simp, grind =] lemma isOnePlusFactor_iff (G : SimpleGraph V) (F : Set (Sym2 V)) :
    IsOnePlusFactor G F ↔ F ⊆ G.edgeSet ∧ ∀ v : V, ∃ w : V, s(v, w) ∈ F := Iff.rfl

/-- Every perfect matching is a $1^+$-factor. -/
lemma IsPerfectMatchingSet.isOnePlusFactor {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : IsPerfectMatchingSet G M) : IsOnePlusFactor G M := ⟨hM.1, fun v ↦ (hM.2 v).exists⟩

private lemma iso_isOnePlusFactor_mp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {F : Set (Sym2 V)} (hF : IsOnePlusFactor G F) : IsOnePlusFactor H (Sym2.map e '' F) :=
  ⟨(Set.image_mono hF.1).trans (iso_image_edgeSet e).subset, fun w ↦ by
    obtain ⟨u, hu⟩ := hF.2 (e.symm w)
    exact ⟨e u, by rw [← e.apply_symm_apply w, sym2_mem_image_map_iff e]; exact hu⟩⟩

/-- Graph isomorphisms preserve $1^+$-factors. -/
lemma iso_isOnePlusFactor_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {F : Set (Sym2 V)} : IsOnePlusFactor G F ↔ IsOnePlusFactor H (Sym2.map e '' F) :=
  ⟨iso_isOnePlusFactor_mp e, fun hF ↦ by
    have h := iso_isOnePlusFactor_mp e.symm hF
    rwa [sym2_image_symm_map_cancel e F] at h⟩

end MatchingsAndFactors

/-! ### 3. Circuits, Disjoint Collections, and Quelling Equivalence -/

section CircuitsAndQuelling

variable {V W : Type*}


/-- The vertex set of an unoriented simple cycle: all vertices incident to at least one edge. -/
def cycleVerts {G : SimpleGraph V} (C : SimpleCycle G) : Set V := {v : V | ∃ e ∈ C.edges, v ∈ e}
lemma cycleVerts_def {G : SimpleGraph V} (C : SimpleCycle G) :
    (cycleVerts C) = {v : V | ∃ e ∈ C.edges, v ∈ e} := rfl
@[simp, grind =] lemma mem_cycleVerts_iff {G : SimpleGraph V} (C : SimpleCycle G) (v : V) :
    v ∈ cycleVerts C ↔ ∃ e ∈ C.edges, v ∈ e := Iff.rfl

/-- Transport an unoriented simple cycle along a graph isomorphism. -/
def cycleMap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (C : SimpleCycle G) :
    SimpleCycle H :=
  ⟨C.edges.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩, by
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    refine ⟨e u, c.map e.toHom, hc.map e.injective, fun x ↦ ?_⟩
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, SimpleCycle.mem_edges_ofWalk_iff,
      Walk.edges_map, List.mem_map]; rfl⟩

@[simp] lemma edges_cycleMap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (C : SimpleCycle G) :
    (cycleMap e C).edges = C.edges.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩ := rfl
lemma mem_edges_cycleMap_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (C : SimpleCycle G) (x : Sym2 W) :
    x ∈ (cycleMap e C).edges ↔ ∃ y ∈ C.edges, Sym2.map e y = x := by simp [edges_cycleMap]
@[simp] lemma cycleVerts_cycleMap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (C : SimpleCycle G) :
    (cycleVerts (cycleMap e C)) = e '' (cycleVerts C) := by
  ext w; simp only [mem_cycleVerts_iff, mem_edges_cycleMap_iff, Set.mem_image]
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hwx⟩ ↦ let ⟨v, hvy, h⟩ := Sym2.mem_map.mp hwx; ⟨v, ⟨y, hy, hvy⟩, h⟩,
    fun ⟨v, ⟨y, hy, hvy⟩, h⟩ ↦ ⟨Sym2.map e y, ⟨y, hy, rfl⟩, Sym2.mem_map.mpr ⟨v, hvy, h⟩⟩⟩
@[simp] lemma length_cycleMap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (C : SimpleCycle G) :
    (cycleMap e C).length = C.length := by simp [SimpleCycle.length_def, edges_cycleMap]
@[simp] lemma cycleMap_symm_cycleMap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (C : SimpleCycle G) : cycleMap e.symm (cycleMap e C) = C := by
  ext x; simp only [mem_edges_cycleMap_iff]
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ by rw [← h]; simpa [Sym2.map_map] using hy,
    fun hx ↦ ⟨Sym2.map e x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩⟩


/-- A collection `𝒞` of unoriented simple cycles of `G` is disjoint if distinct cycles in `𝒞` are
vertex-disjoint. -/
def IsDisjointCircuitCollection (G : SimpleGraph V) (𝒞 : Set (SimpleCycle G)) : Prop :=
  𝒞.Pairwise fun C₁ C₂ ↦ Disjoint (cycleVerts C₁) (cycleVerts C₂)
lemma isDisjointCircuitCollection_def (G : SimpleGraph V) (𝒞 : Set (SimpleCycle G)) :
    IsDisjointCircuitCollection G 𝒞 =
      (𝒞.Pairwise fun C₁ C₂ ↦ Disjoint (cycleVerts C₁) (cycleVerts C₂)) := rfl
@[simp, grind =] lemma isDisjointCircuitCollection_iff (G : SimpleGraph V)
    (𝒞 : Set (SimpleCycle G)) :
    IsDisjointCircuitCollection G 𝒞 ↔
      𝒞.Pairwise fun C₁ C₂ ↦ Disjoint (cycleVerts C₁) (cycleVerts C₂) := Iff.rfl

/-- In a cubic graph, two simple cycles are vertex-disjoint iff they are edge-disjoint. -/
theorem IsCubic.disjoint_verts_iff_disjoint_edges {G : SimpleGraph V} (hG : IsCubic G)
    (C₁ C₂ : SimpleCycle G) :
    Disjoint (cycleVerts C₁) (cycleVerts C₂) ↔
      Disjoint (C₁.edges : Set (Sym2 V)) (C₂.edges : Set (Sym2 V)) := by
  classical
  refine ⟨fun hdisj ↦ Set.disjoint_left.mpr fun e he₁ he₂ ↦ ?_,
    fun hdisj ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
  · induction e using Sym2.inductionOn with
    | _ u v =>
      exact Set.disjoint_left.mp hdisj ⟨s(u, v), he₁, Sym2.mem_mk_left u v⟩
        ⟨s(u, v), he₂, Sym2.mem_mk_left u v⟩
  · have hc₁ := C₁.card_edges_incident_of_mem hv₁
    have hc₂ := C₂.card_edges_incident_of_mem hv₂
    have hdisjF : Disjoint (C₁.edges.filter fun e ↦ v ∈ e) (C₂.edges.filter fun e ↦ v ∈ e) :=
      Finset.disjoint_left.mpr fun e h₁ h₂ ↦
        Set.disjoint_left.mp hdisj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
    let inc : Finset (Sym2 V) := (C₁.edges.filter fun e ↦ v ∈ e) ∪ (C₂.edges.filter fun e ↦ v ∈ e)
    have hinc_card : inc.card = 4 := by rw [Finset.card_union_of_disjoint hdisjF, hc₁, hc₂]
    have hfin := hG.neighborSet_finite v; have hncard := hG.ncard_neighborSet v
    have hsub : (inc : Set (Sym2 V)) ⊆ (fun w ↦ s(v, w)) '' G.neighborSet v := fun e he ↦ by
      have hmem : (e ∈ C₁.edges ∧ v ∈ e) ∨ (e ∈ C₂.edges ∧ v ∈ e) := by simpa [inc] using he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp (hmem.elim And.right And.right)
      exact ⟨w, hmem.elim (fun h ↦ C₁.edges_subset_edgeSet h.1)
        (fun h ↦ C₂.edges_subset_edgeSet h.1), rfl⟩
    have hle := Set.ncard_le_ncard hsub (hfin.image _)
    have himg := Set.ncard_image_le hfin (f := fun w ↦ s(v, w))
    rw [Set.ncard_coe_finset, hinc_card] at hle; omega

/-- `G` has acyclic quelling at `e` if for every $1^+$-factor `F`, there is a perfect matching `M`
containing `e` with `G \ (F ∪ M)` acyclic. -/
def HasAcyclicQuellingAt (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  ∀ F : Set (Sym2 V), IsOnePlusFactor G F →
    ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ e ∈ M ∧ (G.deleteEdges (F ∪ M)).IsAcyclic
lemma hasAcyclicQuellingAt_def (G : SimpleGraph V) (e : Sym2 V) :
    HasAcyclicQuellingAt G e = (∀ F : Set (Sym2 V), IsOnePlusFactor G F →
      ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ e ∈ M ∧ (G.deleteEdges (F ∪ M)).IsAcyclic) :=
  rfl
@[simp, grind =] lemma hasAcyclicQuellingAt_iff (G : SimpleGraph V) (e : Sym2 V) :
    HasAcyclicQuellingAt G e ↔ ∀ F : Set (Sym2 V), IsOnePlusFactor G F →
      ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ e ∈ M ∧ (G.deleteEdges (F ∪ M)).IsAcyclic :=
  Iff.rfl

/-- `G` has circuit-hitting at `e` if for every collection `𝒞` of pairwise vertex-disjoint
circuits, there is a perfect matching `M` containing `e` that hits every circuit in `𝒞`. -/
def HasCircuitHittingAt (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  ∀ 𝒞 : Set (SimpleCycle G), IsDisjointCircuitCollection G 𝒞 →
    ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ e ∈ M ∧ ∀ C ∈ 𝒞, ∃ f ∈ M, f ∈ C.edges
lemma hasCircuitHittingAt_def (G : SimpleGraph V) (e : Sym2 V) :
    HasCircuitHittingAt G e = (∀ 𝒞 : Set (SimpleCycle G), IsDisjointCircuitCollection G 𝒞 →
      ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ e ∈ M ∧ ∀ C ∈ 𝒞, ∃ f ∈ M, f ∈ C.edges) := rfl
@[simp, grind =] lemma hasCircuitHittingAt_iff (G : SimpleGraph V) (e : Sym2 V) :
    HasCircuitHittingAt G e ↔ ∀ 𝒞 : Set (SimpleCycle G), IsDisjointCircuitCollection G 𝒞 →
      ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ e ∈ M ∧ ∀ C ∈ 𝒞, ∃ f ∈ M, f ∈ C.edges :=
  Iff.rfl

/-- `G` has circuit-hitting if `HasCircuitHittingAt G e` holds for every edge `e ∈ E(G)`. -/
def HasCircuitHitting (G : SimpleGraph V) : Prop := ∀ e ∈ G.edgeSet, HasCircuitHittingAt G e
lemma hasCircuitHitting_def (G : SimpleGraph V) :
    HasCircuitHitting G = ∀ e ∈ G.edgeSet, HasCircuitHittingAt G e := rfl
@[simp, grind =] lemma hasCircuitHitting_iff (G : SimpleGraph V) :
    HasCircuitHitting G ↔ ∀ e ∈ G.edgeSet, HasCircuitHittingAt G e := Iff.rfl

private lemma cycle_edges_subset_of_shared_vertex_inc_eq {G : SimpleGraph V}
    {C₁ C₂ : SimpleCycle G} {v₀ : V} (hv₀₁ : v₀ ∈ cycleVerts C₁) (hv₀₂ : v₀ ∈ cycleVerts C₂)
    (hinc : ∀ v, v ∈ cycleVerts C₁ → v ∈ cycleVerts C₂ →
      ∀ e, (e ∈ C₁.edges ∧ v ∈ e) ↔ (e ∈ C₂.edges ∧ v ∈ e)) : C₁.edges ⊆ C₂.edges := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := C₁.exists_ofWalk_eq
  have hv₀_supp : v₀ ∈ c.support := by
    obtain ⟨e, he, hve⟩ := hv₀₁
    induction e using Sym2.inductionOn with
    | _ a b =>
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact c.fst_mem_support_of_mem_edges he
      · exact c.snd_mem_support_of_mem_edges he
  have hc'_eq := SimpleCycle.ofWalk_rotate c hc hv₀_supp
  have hwalk : ∀ {a b : V} (p : G.Walk a b),
      (∀ e ∈ p.edges, e ∈ (SimpleCycle.ofWalk c hc).edges) →
      a ∈ cycleVerts C₂ → ∀ e ∈ p.edges, e ∈ C₂.edges := fun p ↦ by
    induction p with
    | nil => intro _ _ e he; simp at he
    | @cons x y z _ q ih =>
      intro hp hx₂ e he
      have hxy₂ : s(x, y) ∈ C₂.edges := ((hinc x ⟨s(x, y), hp _ (by simp), Sym2.mem_mk_left x y⟩
        hx₂ s(x, y)).mp ⟨hp _ (by simp), Sym2.mem_mk_left x y⟩).1
      rcases List.mem_cons.mp (Walk.edges_cons _ _ ▸ he) with rfl | heq
      · exact hxy₂
      · exact ih (fun f hf ↦ hp f (by simp [hf])) ⟨s(x, y), hxy₂, Sym2.mem_mk_right x y⟩ e heq
  intro e he; rw [← hc'_eq] at he
  exact hwalk (c.rotate v₀ hv₀_supp) (fun f hf ↦ by rw [← hc'_eq]; exact hf) hv₀₂ e he

private lemma disjoint_verts_of_cycles_in_deleteEdges_onePlusFactor {G : SimpleGraph V}
    (hG : IsCubic G) {F : Set (Sym2 V)} (hF : IsOnePlusFactor G F)
    {C₁ C₂ : SimpleCycle G} (hne : C₁ ≠ C₂)
    (h₁ : ∀ f ∈ C₁.edges, f ∉ F) (h₂ : ∀ f ∈ C₂.edges, f ∉ F) :
    Disjoint (cycleVerts C₁) (cycleVerts C₂) := by
  classical
  rw [Set.disjoint_left]; intro v₀ hv₀₁ hv₀₂
  have hinc : ∀ v, v ∈ cycleVerts C₁ → v ∈ cycleVerts C₂ →
      ∀ e, (e ∈ C₁.edges ∧ v ∈ e) ↔ (e ∈ C₂.edges ∧ v ∈ e) := fun v hv₁ hv₂ ↦ by
    obtain ⟨w₀, hw₀⟩ := hF.2 v
    have hfin := hG.neighborSet_finite v; have hncard := hG.ncard_neighborSet v
    let S₁ : Finset (Sym2 V) := C₁.edges.filter fun e ↦ v ∈ e
    let S₂ : Finset (Sym2 V) := C₂.edges.filter fun e ↦ v ∈ e
    have hcard₁ : S₁.card = 2 := C₁.card_edges_incident_of_mem hv₁
    have hcard₂ : S₂.card = 2 := C₂.card_edges_incident_of_mem hv₂
    have hsub : ((S₁ ∪ S₂ : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
        (fun w ↦ s(v, w)) '' (G.neighborSet v \ {w₀}) := fun e he ↦ by
      have hmem : (e ∈ C₁.edges ∧ v ∈ e) ∨ (e ∈ C₂.edges ∧ v ∈ e) := by simpa [S₁, S₂] using he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp (hmem.elim And.right And.right)
      exact ⟨w, ⟨hmem.elim (fun h ↦ C₁.edges_subset_edgeSet h.1)
        (fun h ↦ C₂.edges_subset_edgeSet h.1),
        fun h ↦ by subst h; exact hmem.elim (fun h ↦ h₁ _ h.1) (fun h ↦ h₂ _ h.1) hw₀⟩, rfl⟩
    have hfin_diff : (G.neighborSet v \ {w₀}).Finite := hfin.subset Set.sdiff_subset
    have hcard_diff : (G.neighborSet v \ {w₀}).ncard = 2 := by
      have := Set.ncard_sdiff_singleton_add_one (a := w₀) (s := G.neighborSet v) (hF.1 hw₀) hfin
      omega
    have hle : (S₁ ∪ S₂).card ≤ 2 := by
      have h1 := Set.ncard_le_ncard hsub (hfin_diff.image _)
      have h2 := Set.ncard_image_le hfin_diff (f := fun w ↦ s(v, w))
      rw [Set.ncard_coe_finset] at h1; omega
    have heq : S₁ = S₂ :=
      (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).trans
        (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm
    intro e; simpa [S₁, S₂] using Finset.ext_iff.mp heq e
  exact hne (SimpleCycle.ext (Finset.Subset.antisymm
    (cycle_edges_subset_of_shared_vertex_inc_eq hv₀₁ hv₀₂ hinc)
    (cycle_edges_subset_of_shared_vertex_inc_eq hv₀₂ hv₀₁
      fun v hv₂ hv₁ e ↦ (hinc v hv₁ hv₂ e).symm)))

private lemma isOnePlusFactor_sdiff_disjointCircuitCollection {G : SimpleGraph V}
    (hG : IsCubic G) {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞) :
    IsOnePlusFactor G (G.edgeSet \ ⋃ C ∈ 𝒞, (C.edges : Set (Sym2 V))) := by
  classical
  refine ⟨Set.sdiff_subset, fun v ↦ ?_⟩
  obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := hG.exists_three_neighbors v
  by_cases hv : ∃ C ∈ 𝒞, v ∈ cycleVerts C
  · obtain ⟨C, hC, hvC⟩ := hv
    have hinc := C.card_edges_incident_of_mem hvC
    have hex : ∃ w ∈ ({a, b, c} : Set V), s(v, w) ∉ C.edges := by
      by_contra! hall
      have hsub : ({s(v, a), s(v, b), s(v, c)} : Finset (Sym2 V)) ⊆
          C.edges.filter (fun e ↦ v ∈ e) := fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;>
          exact Finset.mem_filter.mpr ⟨hall _ (by simp), Sym2.mem_mk_left _ _⟩
      have hne_p : ∀ x y : V, x ∈ G.neighborSet v → x ≠ y → s(v, x) ≠ s(v, y) :=
        fun x y hx hxy h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ hxy h'.2)
          (fun h' ↦ G.loopless.irrefl v (h'.2 ▸ (mem_neighborSet G v x).mp hx))
      have h3 : ({s(v, a), s(v, b), s(v, c)} : Finset (Sym2 V)).card = 3 := by
        simp [hne_p a b (by rw [hN]; simp) hab, hne_p a c (by rw [hN]; simp) hac,
          hne_p b c (by rw [hN]; simp) hbc]
      have := Finset.card_le_card hsub; omega
    obtain ⟨w, hw, hnotC⟩ := hex
    refine ⟨w, by change G.Adj v w; rw [← mem_neighborSet, hN]; exact hw, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_coe, not_exists]; intro C' hC' hmem
    by_cases hCC' : C' = C
    · subst hCC'; exact hnotC hmem
    · exact Set.disjoint_left.mp (h𝒞 hC hC' (Ne.symm hCC')) hvC
        ⟨s(v, w), hmem, Sym2.mem_mk_left v w⟩
  · push Not at hv
    refine ⟨a, by change G.Adj v a; rw [← mem_neighborSet, hN]; simp, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_coe, not_exists]
    exact fun C hC hmem ↦ hv C hC ⟨s(v, a), hmem, Sym2.mem_mk_left v a⟩

private lemma isAcyclic_deleteEdges_iff_forall_simpleCycle {G : SimpleGraph V}
    (S : Set (Sym2 V)) :
    (G.deleteEdges S).IsAcyclic ↔ ∀ C : SimpleCycle G, ∃ f ∈ S, f ∈ C.edges :=
  ⟨fun hacyc C ↦ by
      by_contra! hall; obtain ⟨_, c, hc, rfl⟩ := C.exists_ofWalk_eq
      have ht : ∀ e ∈ c.edges, e ∈ (G.deleteEdges S).edgeSet := fun e he ↦
        (G.edgeSet_deleteEdges S).symm ▸ ⟨c.edges_subset_edgeSet he,
          fun heS ↦ hall e heS ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr he)⟩
      exact hacyc (c.transfer _ ht) (hc.transfer (H := G.deleteEdges S) ht),
    fun hhit _ c hc ↦ by
      obtain ⟨f, hfS, hfC⟩ := hhit (SimpleCycle.ofWalk (c.map (Hom.ofLE (G.deleteEdges_le S)))
        (hc.map Function.injective_id))
      exact ((G.edgeSet_deleteEdges S).subset (c.edges_subset_edgeSet
        (by simpa [SimpleCycle.mem_edges_ofWalk_iff] using hfC))).2 hfS⟩

private lemma IsCubic.quelling_iff_hitting_gen {G : SimpleGraph V} (hG : IsCubic G)
    (P : Set (Sym2 V) → Prop) :
    (∀ F : Set (Sym2 V), IsOnePlusFactor G F →
      ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ P M ∧ (G.deleteEdges (F ∪ M)).IsAcyclic) ↔
    (∀ 𝒞 : Set (SimpleCycle G), IsDisjointCircuitCollection G 𝒞 →
      ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ P M ∧ ∀ C ∈ 𝒞, ∃ f ∈ M, f ∈ C.edges) :=
  ⟨fun hQ 𝒞 h𝒞 ↦ by
      let F := G.edgeSet \ ⋃ C ∈ 𝒞, (C.edges : Set (Sym2 V))
      obtain ⟨M, hM, hPM, hacyc⟩ := hQ F (isOnePlusFactor_sdiff_disjointCircuitCollection hG h𝒞)
      exact ⟨M, hM, hPM, fun C hC ↦
        let ⟨f, hfFM, hfC⟩ := (isAcyclic_deleteEdges_iff_forall_simpleCycle (F ∪ M)).mp hacyc C
        hfFM.elim (fun hfF ↦ (hfF.2 (Set.mem_biUnion hC hfC)).elim) (fun hfM ↦ ⟨f, hfM, hfC⟩)⟩,
    fun hH F hF ↦ by
      obtain ⟨M, hM, hPM, hhit⟩ := hH {C | ∀ f ∈ C.edges, f ∉ F} fun _ h₁ _ h₂ hne ↦
        disjoint_verts_of_cycles_in_deleteEdges_onePlusFactor hG hF hne h₁ h₂
      refine ⟨M, hM, hPM, (isAcyclic_deleteEdges_iff_forall_simpleCycle (F ∪ M)).mpr fun C ↦ ?_⟩
      by_cases hCF : ∃ f ∈ C.edges, f ∈ F
      · obtain ⟨f, hfC, hfF⟩ := hCF; exact ⟨f, Or.inl hfF, hfC⟩
      · push Not at hCF; obtain ⟨f, hfM, hfC⟩ := hhit C hCF; exact ⟨f, Or.inr hfM, hfC⟩⟩

/-- In a cubic graph `G`, acyclic quelling at `e` is equivalent to circuit-hitting at `e`. -/
theorem IsCubic.hasAcyclicQuellingAt_iff_hasCircuitHittingAt {G : SimpleGraph V}
    (hG : IsCubic G) {e : Sym2 V} : HasAcyclicQuellingAt G e ↔ HasCircuitHittingAt G e :=
  hG.quelling_iff_hitting_gen (fun M ↦ e ∈ M)

/-- Unpinned equivalence between acyclic quelling and circuit-hitting in a cubic graph. -/
theorem IsCubic.exists_quelling_acyclic_iff_exists_hitting_circuits {G : SimpleGraph V}
    (hG : IsCubic G) :
    (∀ F : Set (Sym2 V), IsOnePlusFactor G F →
      ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ (G.deleteEdges (F ∪ M)).IsAcyclic) ↔
    (∀ 𝒞 : Set (SimpleCycle G), IsDisjointCircuitCollection G 𝒞 →
      ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ ∀ C ∈ 𝒞, ∃ f ∈ M, f ∈ C.edges) := by
  simpa using hG.quelling_iff_hitting_gen (fun _ ↦ True)

private lemma iso_isDisjointCircuitCollection_map {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {𝒞 : Set (SimpleCycle G)} (h𝒞 : IsDisjointCircuitCollection G 𝒞) :
    IsDisjointCircuitCollection H (cycleMap e '' 𝒞) := by
  rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
  rw [cycleVerts_cycleMap, cycleVerts_cycleMap]
  exact Set.disjoint_image_of_injective e.injective (h𝒞 hC₁ hC₂ fun h ↦ hne (congrArg _ h))

private lemma iso_hasCircuitHittingAt_mp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {x : Sym2 V} (hG : HasCircuitHittingAt G x) : HasCircuitHittingAt H (Sym2.map e x) :=
  fun 𝒞 h𝒞 ↦ by
    obtain ⟨M, hM, hxM, hhit⟩ :=
      hG (cycleMap e.symm '' 𝒞) (iso_isDisjointCircuitCollection_map e.symm h𝒞)
    refine ⟨Sym2.map e '' M, (iso_isPerfectMatchingSet_iff e).mp hM, ⟨x, hxM, rfl⟩, fun C hC ↦ ?_⟩
    obtain ⟨g, hgM, hgC⟩ := hhit (cycleMap e.symm C) ⟨C, hC, rfl⟩
    obtain ⟨z, hzC, rfl⟩ := (mem_edges_cycleMap_iff e.symm C g).mp hgC
    exact ⟨z, ⟨Sym2.map e.symm z, hgM, by simp [Sym2.map_map]⟩, hzC⟩

/-- Graph isomorphisms preserve `HasCircuitHittingAt`. -/
lemma iso_hasCircuitHittingAt_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {x : Sym2 V} : HasCircuitHittingAt G x ↔ HasCircuitHittingAt H (Sym2.map e x) :=
  ⟨iso_hasCircuitHittingAt_mp e, fun hH ↦ by
    simpa [Sym2.map_map] using iso_hasCircuitHittingAt_mp e.symm hH⟩

private lemma iso_hasAcyclicQuellingAt_mp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {x : Sym2 V} (hG : HasAcyclicQuellingAt G x) : HasAcyclicQuellingAt H (Sym2.map e x) :=
  fun F' hF' ↦ by
    let F := Sym2.map e.symm '' F'
    have hF'eq := sym2_image_map_symm_cancel e F'
    obtain ⟨M, hM, hxM, hacyc⟩ := hG F ((iso_isOnePlusFactor_iff e).mpr (hF'eq.symm ▸ hF'))
    let isoDel : (G.deleteEdges (F ∪ M)) ≃g (H.deleteEdges (Sym2.map e '' (F ∪ M))) :=
      { toEquiv := e.toEquiv, map_rel_iff' := fun {u v} ↦ by
          simp only [deleteEdges_adj]
          exact and_congr e.map_adj_iff (not_congr (sym2_mem_image_map_iff e)) }
    refine ⟨Sym2.map e '' M, (iso_isPerfectMatchingSet_iff e).mp hM, ⟨x, hxM, rfl⟩, ?_⟩
    rw [show F' ∪ Sym2.map e '' M = Sym2.map e '' (F ∪ M) by rw [Set.image_union, hF'eq]]
    exact isoDel.isAcyclic_iff.mp hacyc

/-- Graph isomorphisms preserve `HasAcyclicQuellingAt`. -/
lemma iso_hasAcyclicQuellingAt_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {x : Sym2 V} : HasAcyclicQuellingAt G x ↔ HasAcyclicQuellingAt H (Sym2.map e x) :=
  ⟨iso_hasAcyclicQuellingAt_mp e, fun hH ↦ by
    simpa [Sym2.map_map] using iso_hasAcyclicQuellingAt_mp e.symm hH⟩

/-- Graph isomorphisms preserve `HasCircuitHitting`. -/
lemma iso_hasCircuitHitting_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasCircuitHitting G ↔ HasCircuitHitting H :=
  ⟨fun hG y hy ↦ by
      have hx : Sym2.map e.symm y ∈ G.edgeSet := iso_image_edgeSet e.symm ▸ ⟨y, hy, rfl⟩
      simpa [Sym2.map_map] using
        (iso_hasCircuitHittingAt_iff e (x := Sym2.map e.symm y)).mp (hG _ hx),
    fun hH x hx ↦ (iso_hasCircuitHittingAt_iff e).mpr (hH _ (iso_image_edgeSet e ▸ ⟨x, hx, rfl⟩))⟩

end CircuitsAndQuelling

/-! ### 4. Edge-Cuts, Cyclic Edge-Cuts, and Cyclic Edge-Connectivity -/

section CyclicEdgeConnectivity

variable {V W : Type*}

/-- The edge-cut `E(S, Sᶜ)` of edges of `G` with one endpoint in `S` and one in `Sᶜ`. -/
def edgeCut (G : SimpleGraph V) (S : Set V) : Set (Sym2 V) := {e ∈ G.edgeSet | e.Crosses S}
lemma edgeCut_def (G : SimpleGraph V) (S : Set V) :
    edgeCut G S = {e ∈ G.edgeSet | e.Crosses S} := rfl
@[simp, grind =] lemma mem_edgeCut_iff (G : SimpleGraph V) (S : Set V) (e : Sym2 V) :
    e ∈ edgeCut G S ↔ e ∈ G.edgeSet ∧ e.Crosses S := Iff.rfl
@[simp, grind =] lemma edgeCut_compl (G : SimpleGraph V) (S : Set V) :
    edgeCut G Sᶜ = edgeCut G S := by ext e; simp only [mem_edgeCut_iff, Sym2.crosses_compl]

/-- Bridge between `SimpleGraph.edgeCut` and `SimpleGraph.edgeBoundaryFinset`. -/
lemma edgeCut_eq_coe_edgeBoundaryFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    edgeCut G (S : Set V) = (G.edgeBoundaryFinset S : Set (Sym2 V)) := by
  ext e; simp only [mem_edgeCut_iff, Finset.mem_coe, mem_edgeBoundaryFinset_iff]

/-- An edge-cut `E(S, Sᶜ)` is cyclic if both `G[S]` and `G[Sᶜ]` contain a circuit. -/
def IsCyclicEdgeCut (G : SimpleGraph V) (S : Set V) : Prop :=
  ¬ (G.induce S).IsAcyclic ∧ ¬ (G.induce Sᶜ).IsAcyclic
lemma isCyclicEdgeCut_def (G : SimpleGraph V) (S : Set V) :
    IsCyclicEdgeCut G S = (¬ (G.induce S).IsAcyclic ∧ ¬ (G.induce Sᶜ).IsAcyclic) := rfl
@[simp, grind =] lemma isCyclicEdgeCut_iff (G : SimpleGraph V) (S : Set V) :
    IsCyclicEdgeCut G S ↔ ¬ (G.induce S).IsAcyclic ∧ ¬ (G.induce Sᶜ).IsAcyclic := Iff.rfl

/-- Complement symmetry of `SimpleGraph.IsCyclicEdgeCut`. -/
lemma IsCyclicEdgeCut.compl {G : SimpleGraph V} {S : Set V} (hS : IsCyclicEdgeCut G S) :
    IsCyclicEdgeCut G Sᶜ := ⟨hS.2, by rw [compl_compl]; exact hS.1⟩

private noncomputable def isoInduce {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : G.induce S ≃g H.induce (e '' S) where
  toEquiv := Equiv.Set.image e S e.injective
  map_rel_iff' := by rintro ⟨u, _⟩ ⟨v, _⟩; exact e.map_adj_iff

/-- Graph isomorphisms preserve cyclic edge-cuts. -/
lemma iso_isCyclicEdgeCut_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S : Set V} : IsCyclicEdgeCut G S ↔ IsCyclicEdgeCut H (e '' S) := by
  have h1 := (isoInduce e S).isAcyclic_iff
  have h2 : (G.induce Sᶜ).IsAcyclic ↔ (H.induce (e '' S)ᶜ).IsAcyclic := by
    rw [← Set.image_compl_eq e.bijective]; exact (isoInduce e Sᶜ).isAcyclic_iff
  exact and_congr (not_congr h1) (not_congr h2)

/-- The cyclic edge-connectivity of a finite simple graph `G`: the smallest size of a cyclic
edge-cut if `G` admits one, and `|E(G)| - |V(G)| + 1` otherwise (in `ℤ`, avoiding truncated
natural-number subtraction on sparse graphs). -/
noncomputable def cyclicEdgeConnectivity (G : SimpleGraph V) [Fintype V] : ℤ :=
  @ite ℤ (∃ S : Set V, IsCyclicEdgeCut G S) (Classical.propDecidable _)
    ((sInf {k : ℕ | ∃ S : Set V, IsCyclicEdgeCut G S ∧ (edgeCut G S).ncard = k} : ℕ) : ℤ)
    ((G.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) + 1)
lemma cyclicEdgeConnectivity_def (G : SimpleGraph V) [Fintype V] :
    cyclicEdgeConnectivity G =
      @ite ℤ (∃ S : Set V, IsCyclicEdgeCut G S) (Classical.propDecidable _)
        ((sInf {k : ℕ | ∃ S : Set V, IsCyclicEdgeCut G S ∧ (edgeCut G S).ncard = k} : ℕ) : ℤ)
        ((G.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) + 1) := rfl

/-- When `G` admits a cyclic edge-cut, `cyclicEdgeConnectivity G` is the minimum size of one. -/
lemma cyclicEdgeConnectivity_eq_sInf [Fintype V] {G : SimpleGraph V}
    (h : ∃ S : Set V, IsCyclicEdgeCut G S) :
    cyclicEdgeConnectivity G =
      ((sInf {k : ℕ | ∃ S : Set V, IsCyclicEdgeCut G S ∧ (edgeCut G S).ncard = k} : ℕ) : ℤ) := by
  rw [cyclicEdgeConnectivity_def]; exact ite_eq_left h

/-- When `G` has no cyclic edge-cut, `cyclicEdgeConnectivity G = |E(G)| - |V(G)| + 1`. -/
lemma cyclicEdgeConnectivity_eq_edge_sub_vert_add_one [Fintype V] {G : SimpleGraph V}
    (h : ¬ ∃ S : Set V, IsCyclicEdgeCut G S) :
    cyclicEdgeConnectivity G = (G.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) + 1 := by
  rw [cyclicEdgeConnectivity_def]; exact ite_eq_right h

/-- A finite simple graph `G` is cyclically `k`-edge-connected if
`(k : ℤ) ≤ cyclicEdgeConnectivity G`. -/
def IsCyclicallyEdgeConnected (G : SimpleGraph V) [Fintype V] (k : ℕ) : Prop :=
  (k : ℤ) ≤ cyclicEdgeConnectivity G
lemma isCyclicallyEdgeConnected_def (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    IsCyclicallyEdgeConnected G k = ((k : ℤ) ≤ cyclicEdgeConnectivity G) := rfl
@[simp, grind =] lemma isCyclicallyEdgeConnected_iff_le (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    IsCyclicallyEdgeConnected G k ↔ (k : ℤ) ≤ cyclicEdgeConnectivity G := Iff.rfl

/-- Every cyclic edge-cut of a cyclically `k`-edge-connected graph has size at least `k`. -/
lemma IsCyclicallyEdgeConnected.le_ncard_edgeCut_of_isCyclicEdgeCut [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : IsCyclicallyEdgeConnected G k) {S : Set V}
    (hS : IsCyclicEdgeCut G S) : k ≤ (edgeCut G S).ncard := by
  have hle : cyclicEdgeConnectivity G ≤ ((edgeCut G S).ncard : ℤ) := by
    rw [cyclicEdgeConnectivity_eq_sInf ⟨S, hS⟩]
    exact Int.ofNat_le.mpr (Nat.sInf_le ⟨S, hS, rfl⟩)
  exact Int.ofNat_le.mp (hk.trans hle)

/-- Antitonicity of `IsCyclicallyEdgeConnected` in `k`. -/
lemma IsCyclicallyEdgeConnected.anti [Fintype V] {G : SimpleGraph V} {l k : ℕ}
    (hlk : l ≤ k) (hk : IsCyclicallyEdgeConnected G k) : IsCyclicallyEdgeConnected G l :=
  (Int.ofNat_le.mpr hlk).trans hk

/-- Graph isomorphisms preserve `cyclicEdgeConnectivity`. -/
lemma iso_cyclicEdgeConnectivity_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    cyclicEdgeConnectivity G = cyclicEdgeConnectivity H := by
  have himg_cancel : ∀ T : Set W, e '' (e.symm '' T) = T := fun T ↦ by
    ext w; simp only [Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨z, hz, hzw⟩ ↦ by rw [e.apply_symm_apply] at hzw; exact hzw ▸ hz,
      fun hw ↦ ⟨w, hw, e.apply_symm_apply w⟩⟩
  have hcut_eq : ∀ S : Set V, Sym2.map e '' edgeCut G S = edgeCut H (e '' S) := fun S ↦ by
    ext y; induction y using Sym2.inductionOn with
    | _ w₁ w₂ =>
      rw [show s(w₁, w₂) = s(e (e.symm w₁), e (e.symm w₂)) by simp, sym2_mem_image_map_iff e]
      simp only [mem_edgeCut_iff, mem_edgeSet, e.map_adj_iff, Sym2.crosses_mk_iff,
        e.injective.mem_set_image]
  have hncard_cut : ∀ S : Set V, (edgeCut H (e '' S)).ncard = (edgeCut G S).ncard := fun S ↦ by
    rw [← hcut_eq S, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
  have hex_iff : (∃ S : Set V, IsCyclicEdgeCut G S) ↔ (∃ T : Set W, IsCyclicEdgeCut H T) :=
    ⟨fun ⟨S, hS⟩ ↦ ⟨e '' S, (iso_isCyclicEdgeCut_iff e).mp hS⟩,
      fun ⟨T, hT⟩ ↦ ⟨e.symm '' T, (iso_isCyclicEdgeCut_iff e).mpr (by rwa [himg_cancel T])⟩⟩
  by_cases hG : ∃ S : Set V, IsCyclicEdgeCut G S
  · rw [cyclicEdgeConnectivity_eq_sInf hG, cyclicEdgeConnectivity_eq_sInf (hex_iff.mp hG)]
    congr 2; ext k; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨S, hS, h⟩ ↦ ⟨e '' S, (iso_isCyclicEdgeCut_iff e).mp hS, (hncard_cut S).trans h⟩,
      fun ⟨T, hT, h⟩ ↦ ⟨e.symm '' T, (iso_isCyclicEdgeCut_iff e).mpr ((himg_cancel T).symm ▸ hT),
        by rw [← hncard_cut (e.symm '' T), himg_cancel T]; exact h⟩⟩
  · have hH : ¬ ∃ T : Set W, IsCyclicEdgeCut H T := mt hex_iff.mpr hG
    rw [cyclicEdgeConnectivity_eq_edge_sub_vert_add_one hG,
      cyclicEdgeConnectivity_eq_edge_sub_vert_add_one hH]
    have hEcard : G.edgeSet.ncard = H.edgeSet.ncard := by
      rw [← iso_image_edgeSet e, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
    rw [hEcard, Fintype.card_congr e.toEquiv]

/-- Graph isomorphisms preserve `IsCyclicallyEdgeConnected`. -/
lemma iso_isCyclicallyEdgeConnected_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    IsCyclicallyEdgeConnected G k ↔ IsCyclicallyEdgeConnected H k := by
  simp only [isCyclicallyEdgeConnected_iff_le, (iso_cyclicEdgeConnectivity_eq e)]

/-- Cut-degree identity for a finite cubic graph: `2 * |E(G[S])| + |E(S, Sᶜ)| = 3 * |S|`. -/
theorem IsCubic.sum_degree_induce_add_edgeCut [Finite V] {G : SimpleGraph V} (hG : IsCubic G)
    (S : Set V) : 2 * (G.induce S).edgeSet.ncard + (edgeCut G S).ncard = 3 * S.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Sf : Finset V := S.toFinset
  have hSf : (Sf : Set V) = S := Set.coe_toFinset S
  have hsum := sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset G Sf
  have hlhs : ∑ v ∈ Sf, G.degree v = 3 * S.ncard := by
    calc ∑ v ∈ Sf, G.degree v = ∑ _v ∈ Sf, 3 := Finset.sum_congr rfl fun v _ ↦ hG.degree_eq v
      _ = 3 * S.ncard := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, ← Set.ncard_coe_finset, hSf]
  have hcut : (G.edgeBoundaryFinset Sf).card = (edgeCut G S).ncard := by
    rw [← Set.ncard_coe_finset, ← edgeCut_eq_coe_edgeBoundaryFinset, hSf]
  have hind : (G.induce (Sf : Set V)).edgeFinset.card = (G.induce S).edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
    let hcongr : (G.induce (Sf : Set V)) ≃g (G.induce S) :=
      { toEquiv := Equiv.subtypeEquivRight (fun x ↦ by simp [Sf]),
        map_rel_iff' := by rintro ⟨_, _⟩ ⟨_, _⟩; rfl }
    rw [← iso_image_edgeSet hcongr,
      Set.ncard_image_of_injective _ (Sym2.map.injective hcongr.injective)]
  rw [hlhs, hind, hcut] at hsum; exact hsum.symm

private lemma ncard_edgeSet_induce_add_one_le_of_isAcyclic [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : S.Nonempty) (hacyc : (G.induce S).IsAcyclic) :
    (G.induce S).edgeSet.ncard + 1 ≤ S.ncard := by
  have : Nonempty S := hS.to_subtype
  have hle : (G.induce S).edgeSet.ncard + 1 ≤ Nat.card S := hacyc.ncard_edgeSet_add_one_le_card
  rwa [Nat.card_coe_set_eq] at hle

/-- In a finite cubic graph, if `|S| ≥ 3` and `|E(S, Sᶜ)| ≤ 3`, then `G[S]` contains a cycle. -/
theorem IsCubic.not_isAcyclic_induce_of_three_le_card_edgeCut_le_three [Finite V]
    {G : SimpleGraph V} (hG : IsCubic G) {S : Set V}
    (hS3 : 3 ≤ S.ncard) (hcut : (edgeCut G S).ncard ≤ 3) : ¬ (G.induce S).IsAcyclic := fun ha ↦ by
  have := ncard_edgeSet_induce_add_one_le_of_isAcyclic (Set.nonempty_of_ncard_ne_zero (by omega)) ha
  have := hG.sum_degree_induce_add_edgeCut S; omega

/-- In a finite cubic graph, any nonempty proper `S` with `|E(S, Sᶜ)| ≤ 2` is a cyclic edge-cut. -/
theorem IsCubic.isCyclicEdgeCut_of_cut_le_two [Finite V] {G : SimpleGraph V} (hG : IsCubic G)
    {S : Set V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (hcut : (edgeCut G S).ncard ≤ 2) :
    IsCyclicEdgeCut G S := by
  have hside : ∀ T : Set V, T.Nonempty → (edgeCut G T).ncard ≤ 2 → ¬ (G.induce T).IsAcyclic :=
    fun T hT hTcut ha ↦ by
      have := ncard_edgeSet_induce_add_one_le_of_isAcyclic hT ha
      have := hG.sum_degree_induce_add_edgeCut T
      have : 0 < T.ncard := (Set.ncard_pos (Set.toFinite T)).mpr hT; omega
  exact ⟨hside S hS hcut, hside Sᶜ hSc (by rwa [edgeCut_compl])⟩

/-- In a finite cyclically 3-edge-connected cubic graph, every nonempty proper vertex subset has
edge-cut of size at least 3. -/
theorem IsCubic.three_le_ncard_edgeCut_of_isCyclicallyEdgeConnected_three [Fintype V]
    {G : SimpleGraph V} (hG : IsCubic G) (h3 : IsCyclicallyEdgeConnected G 3)
    {S : Set V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) : 3 ≤ (edgeCut G S).ncard := by
  by_contra! hlt
  have := h3.le_ncard_edgeCut_of_isCyclicEdgeCut
    (hG.isCyclicEdgeCut_of_cut_le_two hS hSc (by omega))
  omega

/-- For a nonempty finite cubic graph, cyclic 3-edge-connectivity is equivalent to every cyclic
edge-cut having size at least 3. -/
theorem IsCubic.isCyclicallyEdgeConnected_three_iff [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : IsCubic G) :
    IsCyclicallyEdgeConnected G 3 ↔ ∀ S : Set V, IsCyclicEdgeCut G S → 3 ≤ (edgeCut G S).ncard := by
  classical
  refine ⟨fun h3 S hS ↦ h3.le_ncard_edgeCut_of_isCyclicEdgeCut hS, fun hall ↦ ?_⟩
  rw [isCyclicallyEdgeConnected_iff_le]
  by_cases hex : ∃ S : Set V, IsCyclicEdgeCut G S
  · rw [cyclicEdgeConnectivity_eq_sInf hex]; obtain ⟨S₀, hS₀⟩ := hex
    exact Int.ofNat_le.mpr (le_csInf ⟨_, S₀, hS₀, rfl⟩ fun _ ⟨S, hS, h⟩ ↦ h ▸ hall S hS)
  · rw [cyclicEdgeConnectivity_eq_edge_sub_vert_add_one hex]
    have := hG.four_le_card
    have h2E : 2 * G.edgeSet.ncard = 3 * Fintype.card V := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]; exact hG.two_mul_card_edgeFinset
    omega

private lemma mem_support_eq_start_or_incident {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (x : V) (hx : x ∈ p.support) : x = a ∨ ∃ e ∈ p.edges, x ∈ e := by
  induction p with
  | nil => left; simpa using hx
  | @cons a₁ b₁ _ _ r ih =>
    rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ hx) with rfl | hxr
    · exact Or.inl rfl
    · rcases ih hxr with hxb | ⟨e, he, hxe⟩
      · exact Or.inr ⟨s(a₁, b₁), by simp, hxb ▸ Sym2.mem_mk_right a₁ b₁⟩
      · exact Or.inr ⟨e, by simp [he], hxe⟩

private lemma mem_verts_of_mem_support_cycle {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) {v : V} (hv : v ∈ c.support) : v ∈ (cycleVerts (SimpleCycle.ofWalk c hc)) := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ w _ _ q =>
    rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ hv) with hvu | hq
    · exact ⟨s(u, w), by simp, hvu ▸ Sym2.mem_mk_left u w⟩
    · rcases mem_support_eq_start_or_incident q v hq with hvw | ⟨e, he, hve⟩
      · exact ⟨s(u, w), by simp, hvw ▸ Sym2.mem_mk_right u w⟩
      · exact ⟨e, by simp [he], hve⟩

/-- The number of vertices of a simple cycle equals its length. -/
lemma card_verts_eq_length {G : SimpleGraph V} (C : SimpleCycle G) :
    (cycleVerts C).ncard = C.length := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq; rw [SimpleCycle.length_ofWalk]
  have hverts : (cycleVerts (SimpleCycle.ofWalk c hc)) = (c.support.tail.toFinset : Set V) := by
    ext v; simp only [mem_cycleVerts_iff, SimpleCycle.mem_edges_ofWalk_iff, Finset.mem_coe,
      List.mem_toFinset]
    refine ⟨fun ⟨e, he, hve⟩ ↦ ?_,
      fun hv ↦ mem_verts_of_mem_support_cycle c hc (List.mem_of_mem_tail hv)⟩
    have hsupp : v ∈ c.support := by
      induction e using Sym2.inductionOn with
      | _ a b =>
        exact (Sym2.mem_iff.mp hve).elim (· ▸ c.fst_mem_support_of_mem_edges he)
          (· ▸ c.snd_mem_support_of_mem_edges he)
    cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | @cons _ _ _ _ q =>
      exact (List.mem_cons.mp (Walk.support_cons _ _ ▸ hsupp)).elim
        (fun h ↦ by subst h; simp [Walk.end_mem_support]) id
  rw [hverts, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.support_nodup,
    List.length_tail, c.length_support, Nat.add_sub_cancel]

private lemma not_isAcyclic_induce_verts {G : SimpleGraph V} (C : SimpleCycle G) :
    ¬ (G.induce (cycleVerts C)).IsAcyclic := by
  obtain ⟨_, c, hc, rfl⟩ := C.exists_ofWalk_eq
  exact fun hacyc ↦ hacyc (c.induce _ fun _ ↦ mem_verts_of_mem_support_cycle c hc)
    (Walk.IsCycle.of_map (f := (Embedding.induce _).toHom) (by simpa using hc))

/-- The induced subgraph on a cycle's vertices has at least `C.length` edges. -/
lemma length_le_ncard_edgeSet_induce_verts [Finite V] {G : SimpleGraph V}
    (C : SimpleCycle G) : C.length ≤ (G.induce (cycleVerts C)).edgeSet.ncard := by
  classical
  have hle := Set.ncard_le_ncard (s := (C.edges : Set (Sym2 V)))
    (t := Sym2.map Subtype.val '' (G.induce (cycleVerts C)).edgeSet) fun e he ↦ by
      induction e using Sym2.inductionOn with
      | _ u v => exact ⟨s(⟨u, ⟨s(u, v), he, Sym2.mem_mk_left u v⟩⟩,
          ⟨v, ⟨s(u, v), he, Sym2.mem_mk_right u v⟩⟩), C.edges_subset_edgeSet he, rfl⟩
  rwa [Set.ncard_coe_finset, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective)] at hle

/-- For any subset of a finite type, `S.ncard + Sᶜ.ncard = Fintype.card V`. -/
lemma ncard_add_ncard_compl [Fintype V] (S : Set V) :
    S.ncard + Sᶜ.ncard = Fintype.card V := by
  classical
  rw [Set.ncard_eq_toFinset_card' S, Set.ncard_eq_toFinset_card' Sᶜ, Set.toFinset_compl]
  exact Finset.card_add_card_compl S.toFinset

/-- A finite cyclically 4-edge-connected cubic graph on at least 6 vertices is triangle-free. -/
theorem IsCubic.no_triangle_of_isCyclicallyEdgeConnected_four [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h6 : 6 ≤ Fintype.card V) (h4 : IsCyclicallyEdgeConnected G 4)
    (C : SimpleCycle G) : C.length ≠ 3 := fun hlen ↦ by
  have hverts : (cycleVerts C).ncard = 3 := by rw [card_verts_eq_length, hlen]
  have hedge : 3 ≤ (G.induce (cycleVerts C)).edgeSet.ncard :=
    hlen ▸ length_le_ncard_edgeSet_induce_verts C
  have hdeg := hG.sum_degree_induce_add_edgeCut (cycleVerts C)
  have hcompl_card : 3 ≤ (cycleVerts C)ᶜ.ncard := by
    have := ncard_add_ncard_compl (cycleVerts C); omega
  have hcompl_cut : (edgeCut G (cycleVerts C)ᶜ).ncard ≤ 3 := by rw [edgeCut_compl]; omega
  have := h4.le_ncard_edgeCut_of_isCyclicEdgeCut ⟨not_isAcyclic_induce_verts C,
    hG.not_isAcyclic_induce_of_three_le_card_edgeCut_le_three hcompl_card hcompl_cut⟩; omega

/-- A finite cyclically 5-edge-connected cubic graph on at least 8 vertices has no 3-cycle and no
4-cycle. -/
theorem IsCubic.no_four_cycle_of_isCyclicallyEdgeConnected_five [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h8 : 8 ≤ Fintype.card V) (h5 : IsCyclicallyEdgeConnected G 5)
    (C : SimpleCycle G) : C.length ≠ 3 ∧ C.length ≠ 4 := by
  refine ⟨hG.no_triangle_of_isCyclicallyEdgeConnected_four (by omega) (h5.anti (by omega)) C,
    fun hlen ↦ ?_⟩
  have hverts : (cycleVerts C).ncard = 4 := by rw [card_verts_eq_length, hlen]
  have hedge : 4 ≤ (G.induce (cycleVerts C)).edgeSet.ncard :=
    hlen ▸ length_le_ncard_edgeSet_induce_verts C
  have hdeg := hG.sum_degree_induce_add_edgeCut (cycleVerts C)
  have hcompl_card : 4 ≤ (cycleVerts C)ᶜ.ncard := by
    have := ncard_add_ncard_compl (cycleVerts C); omega
  have hnot_acyc : ¬ (G.induce (cycleVerts C)ᶜ).IsAcyclic := fun hacyc ↦ by
    have := ncard_edgeSet_induce_add_one_le_of_isAcyclic
      (Set.nonempty_of_ncard_ne_zero (by omega)) hacyc
    have hdeg_c := hG.sum_degree_induce_add_edgeCut (cycleVerts C)ᶜ
    rw [edgeCut_compl] at hdeg_c; omega
  have := h5.le_ncard_edgeCut_of_isCyclicEdgeCut ⟨not_isAcyclic_induce_verts C, hnot_acyc⟩; omega

/-- In a finite cyclically 5-edge-connected cubic graph, any edge-cut of size 4 isolates a single
edge on one of its two sides. -/
theorem IsCubic.card_eq_two_of_ncard_edgeCut_eq_four_of_cyc5 [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h5 : IsCyclicallyEdgeConnected G 5) {S : Set V}
    (hcut : (edgeCut G S).ncard = 4) :
    (S.ncard = 2 ∧ ∃ u v : V, S = {u, v} ∧ G.Adj u v) ∨
      (Sᶜ.ncard = 2 ∧ ∃ u v : V, Sᶜ = {u, v} ∧ G.Adj u v) := by
  have hnot_cyc : ¬ IsCyclicEdgeCut G S := fun hcyc ↦ by
    have := h5.le_ncard_edgeCut_of_isCyclicEdgeCut hcyc; omega
  have hacyc_side : ∀ T : Set V, (edgeCut G T).ncard = 4 → (G.induce T).IsAcyclic →
      T.ncard = 2 ∧ ∃ u v : V, T = {u, v} ∧ G.Adj u v := fun T hTcut hacyc ↦ by
    have hdeg := hG.sum_degree_induce_add_edgeCut T
    have hTne : T.Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; subst h
      have h0 : edgeCut G (∅ : Set V) = ∅ := by
        ext e; induction e using Sym2.inductionOn with | _ x y => simp [mem_edgeCut_iff]
      rw [h0, Set.ncard_empty] at hTcut; omega
    have := ncard_edgeSet_induce_add_one_le_of_isAcyclic hTne hacyc
    have hT2 : T.ncard = 2 := by omega
    obtain ⟨u, v, _, hTpair⟩ := Set.ncard_eq_two.mp hT2
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (G.induce T).edgeSet.ncard ≠ 0)
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x.1 y.1 := he
      have hx : x.1 = u ∨ x.1 = v := by simpa [hTpair] using x.2
      have hy : y.1 = u ∨ y.1 = v := by simpa [hTpair] using y.2
      refine ⟨hT2, u, v, hTpair, ?_⟩
      rcases hx with hxu | hxv <;> rcases hy with hyu | hyv
      · exact (hxy.ne (hxu.trans hyu.symm)).elim
      · exact hxu ▸ hyv ▸ hxy
      · exact hxv ▸ hyu ▸ hxy.symm
      · exact (hxy.ne (hxv.trans hyv.symm)).elim
  rw [isCyclicEdgeCut_iff, not_and_or, not_not, not_not] at hnot_cyc
  exact hnot_cyc.elim (fun hS ↦ Or.inl (hacyc_side S hcut hS))
    (fun hSc ↦ Or.inr (hacyc_side Sᶜ (by rwa [edgeCut_compl]) hSc))

end CyclicEdgeConnectivity

/-! ### 5. Hamiltonian Cubic Graphs -/

section HamiltonianCubic

variable {V : Type*}

/-- Every vertex on a simple cycle is incident to exactly 2 edges of the cycle. -/
lemma card_neighborFinset_filter_cycle [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : SimpleCycle G) {v : V} (hv : v ∈ cycleVerts C) :
    ((G.neighborFinset v).filter fun w ↦ s(v, w) ∈ C.edges).card = 2 := by
  rw [← C.card_edges_incident_of_mem hv]
  refine Finset.card_bij (fun w _ ↦ s(v, w))
    (fun w hw ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, Sym2.mem_mk_left v w⟩)
    (fun a ha b _ hab ↦ (Sym2.eq_iff.mp hab).elim And.right fun ⟨_, hva⟩ ↦
      ((mem_neighborFinset G v a).mp (Finset.mem_filter.mp ha).1 |>.ne hva.symm).elim)
    fun f hf ↦ let ⟨w, hw⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp hf).2
      ⟨w, Finset.mem_filter.mpr ⟨(mem_neighborFinset G v w).mpr
        (C.edges_subset_edgeSet (hw ▸ (Finset.mem_filter.mp hf).1)),
        hw ▸ (Finset.mem_filter.mp hf).1⟩, hw.symm⟩

private lemma isPerfectMatchingSet_even_cycle_edges {G : SimpleGraph V} {m : ℕ}
    (f : Fin (2 * m) ≃ V)
    (hadj : ∀ k : Fin m, G.Adj (f ⟨2 * k.1, by omega⟩) (f ⟨2 * k.1 + 1, by omega⟩)) :
    IsPerfectMatchingSet G
      {e | ∃ k : Fin m, e = s(f ⟨2 * k.1, by omega⟩, f ⟨2 * k.1 + 1, by omega⟩)} := by
  let g₀ : Fin m → V := fun k ↦ f ⟨2 * k.1, by omega⟩
  let g₁ : Fin m → V := fun k ↦ f ⟨2 * k.1 + 1, by omega⟩
  have hg₀ : Function.Injective g₀ := fun a b h ↦ by
    have := congrArg Fin.val (f.injective h); dsimp only at this; exact Fin.ext (by omega)
  have hg₁ : Function.Injective g₁ := fun a b h ↦ by
    have := congrArg Fin.val (f.injective h); dsimp only at this; exact Fin.ext (by omega)
  have hdisj : ∀ a b : Fin m, g₀ a ≠ g₁ b := fun a b h ↦ by
    have := congrArg Fin.val (f.injective h); dsimp only at this; omega
  refine ⟨fun _ ⟨k, hk⟩ ↦ hk ▸ hadj k, fun v ↦ ?_⟩
  obtain ⟨⟨iv, hiv⟩, hv⟩ := f.surjective v
  let k : Fin m := ⟨iv / 2, by omega⟩
  by_cases heven : iv % 2 = 0
  · have hveq : v = g₀ k := hv.symm.trans (congrArg f (Fin.ext (by dsimp [k]; omega)))
    refine ⟨g₁ k, ⟨k, by rw [hveq]⟩, fun w ⟨k', hk'⟩ ↦ ?_⟩
    rw [hveq] at hk'
    exact (Sym2.eq_iff.mp hk').elim (fun ⟨h1, h2⟩ ↦ by rw [h2, hg₀ h1])
      (fun ⟨h1, _⟩ ↦ (hdisj k k' h1).elim)
  · have hveq : v = g₁ k := hv.symm.trans (congrArg f (Fin.ext (by dsimp [k]; omega)))
    refine ⟨g₀ k, ⟨k, by rw [hveq, Sym2.eq_swap]⟩, fun w ⟨k', hk'⟩ ↦ ?_⟩
    rw [hveq] at hk'
    exact (Sym2.eq_iff.mp hk').elim (fun ⟨h1, _⟩ ↦ (hdisj k' k h1.symm).elim)
      (fun ⟨h1, h2⟩ ↦ by rw [h2, hg₁ h1])

/-- In every finite Hamiltonian cubic graph, for any collection `𝒞` of pairwise vertex-disjoint
circuits, there exists a perfect matching intersecting every circuit in `𝒞`. -/
theorem IsCubic.exists_perfectMatchingSet_hitting_of_isHamiltonian [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsCubic G) (hH : G.IsHamiltonian) (𝒞 : Set (SimpleCycle G))
    (h𝒞 : IsDisjointCircuitCollection G 𝒞) :
    ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ ∀ C ∈ 𝒞, ∃ f ∈ M, f ∈ C.edges := by
  classical
  have : Nonempty V := hH.nonempty; have h4 := hG.four_le_card
  obtain ⟨u, p, hp⟩ := hH (by omega)
  have hlen : p.length = Fintype.card V := hp.length_eq
  obtain ⟨m, hm⟩ := hlen.symm ▸ hG.even_card
  have hm_pos : 0 < m := by have := hp.isCycle.three_le_length; omega
  let Cₚ : SimpleCycle G := SimpleCycle.ofWalk p hp.isCycle
  let M₁ : Set (Sym2 V) := G.edgeSet \ (Cₚ.edges : Set (Sym2 V))
  have hM₁ : IsPerfectMatchingSet G M₁ := by
    refine ⟨Set.sdiff_subset, fun v ↦ ?_⟩
    let NC := (G.neighborFinset v).filter fun w ↦ s(v, w) ∈ Cₚ.edges
    have hdiff : (G.neighborFinset v \ NC).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), card_neighborFinset_eq_degree,
        hG.degree_eq v, card_neighborFinset_filter_cycle Cₚ
          (mem_verts_of_mem_support_cycle p hp.isCycle (hp.mem_support v))]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff
    have hw_mem : w ∈ G.neighborFinset v \ NC := by rw [hw_eq]; simp
    simp only [Finset.mem_sdiff, NC, Finset.mem_filter, mem_neighborFinset, not_and] at hw_mem
    refine ⟨w, ⟨hw_mem.1, hw_mem.2 hw_mem.1⟩, fun w' hw' ↦ ?_⟩
    have : w' ∈ G.neighborFinset v \ NC := by
      simp only [Finset.mem_sdiff, NC, Finset.mem_filter, mem_neighborFinset, not_and]
      exact ⟨hw'.1, fun _ ↦ hw'.2⟩
    simpa [hw_eq] using this
  by_cases h1 : ∀ C ∈ 𝒞, ∃ f ∈ M₁, f ∈ C.edges
  · exact ⟨M₁, hM₁, h1⟩
  · push Not at h1; obtain ⟨C₀, hC₀, hC₀_miss⟩ := h1
    have hC₀_sub_p : ∀ f ∈ C₀.edges, f ∈ p.edges := fun f hf ↦ by
      by_contra hnot; exact hC₀_miss f ⟨C₀.edges_subset_edgeSet hf, hnot⟩ hf
    have hC₀_eq : C₀ = Cₚ := by
      by_contra hne
      have hdisj := disjoint_verts_of_cycles_in_deleteEdges_onePlusFactor hG hM₁.isOnePlusFactor hne
        (fun f hf hfM₁ ↦ hC₀_miss f hfM₁ hf) (fun f hf hmem ↦ hmem.2 hf)
      have hC₀_3 : 3 ≤ C₀.edges.card := C₀.three_le_length
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < C₀.edges.card)
      induction e using Sym2.inductionOn with
      | _ a b =>
        exact Set.disjoint_left.mp hdisj ⟨s(a, b), he, Sym2.mem_mk_left a b⟩
          ⟨s(a, b), hC₀_sub_p _ he, Sym2.mem_mk_left a b⟩
    have hC₀_verts : (cycleVerts C₀) = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_verts_eq_length, hC₀_eq,
          SimpleCycle.length_ofWalk, hp.length_eq])
    have h𝒞_sub : ∀ C ∈ 𝒞, C = C₀ := fun C hC ↦ by
      by_contra hne
      have hC_3 : 3 ≤ C.edges.card := C.three_le_length
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < C.edges.card)
      induction e using Sym2.inductionOn with
      | _ a b =>
        exact Set.disjoint_left.mp (h𝒞 hC hC₀ hne) ⟨s(a, b), he, Sym2.mem_mk_left a b⟩
          (hC₀_verts.symm ▸ trivial)
    have hbij : Function.Bijective (fun i : Fin (2 * m) ↦ p.getVert i.1) := by
      have hdrop := hp.isHamiltonian_dropLast
      have hdl : p.dropLast.support.length = 2 * m := by
        rw [Walk.length_support, Walk.length_dropLast]; omega
      let eqv : Fin (2 * m) ≃ V := (finCongr hdl.symm).trans hdrop.getVertEquiv
      have heq : (fun i : Fin (2 * m) ↦ p.getVert i.1) = eqv := funext fun i ↦ by
        simp only [eqv, Equiv.trans_apply, finCongr_apply, Walk.IsHamiltonian.getVertEquiv,
          Equiv.coe_fn_mk]
        exact (Walk.getVert_dropLast (p := p) (by omega)).symm
      rw [heq]; exact eqv.bijective
    let f : Fin (2 * m) ≃ V := Equiv.ofBijective _ hbij
    have hedge_mem : ∀ k : Fin m,
        s(f ⟨2 * k.1, by omega⟩, f ⟨2 * k.1 + 1, by omega⟩) ∈ p.edges := fun k ↦ by
      have hget : p.edges[2 * k.1]'(by rw [p.length_edges]; omega) =
          s(f ⟨2 * k.1, by omega⟩, f ⟨2 * k.1 + 1, by omega⟩) := by simp [f, Walk.getElem_edges]
      rw [← hget]; exact List.getElem_mem _
    let M₂ : Set (Sym2 V) :=
      {e | ∃ k : Fin m, e = s(f ⟨2 * k.1, by omega⟩, f ⟨2 * k.1 + 1, by omega⟩)}
    have hM₂ := isPerfectMatchingSet_even_cycle_edges f
      (fun k ↦ p.edges_subset_edgeSet (hedge_mem k))
    refine ⟨M₂, hM₂, fun C hC ↦ ?_⟩
    rw [h𝒞_sub C hC, hC₀_eq]
    exact ⟨_, ⟨⟨0, hm_pos⟩, rfl⟩, hedge_mem ⟨0, hm_pos⟩⟩

end HamiltonianCubic

end Papers.arxiv_2309_06944
