module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Hevia, Benjamin Kallus, Summer
   McClintic, Samantha Reisner, Darren Strash, Johnathan Wilson, "Solving Edge Clique Cover
   Exactly via Synergistic Data Reduction", arXiv:2306.17804, https://arxiv.org/abs/2306.17804.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CliqueCover
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card

/-!
# Core Definitions for Synergistic ECC/VCC Data Reduction

This module defines the graph-theoretic structures and invariants from
Hevia–Kallus–McClintic–Reisner–Strash–Wilson, *Solving Edge Clique Cover Exactly via Synergistic
Data Reduction* (`arXiv:2306.17804`), built on canonical `SimpleGraph` carriers from `Mathlib`,
`PaperLib`, and `CslibFrontier`.

## Main definitions

- Neighborhood helpers: `closedNeighborSet`, `setOpenNeighborSet`, `setClosedNeighborSet`, and
  `commonNeighborEdgeCount` ($N[v]$, $N(A)$, $N[A]$, $c_{\{u,v\}}$; Section 3 & Section 4.1).
- Vertex clique covers: `IsVCC`, `IsMinVCC`, and `vccNum` ($\theta(G) = \chi(\overline{G})$),
  bridged to `Gᶜ.Colorable` via `CslibFrontier`'s
  `SimpleGraph.exists_cliqueCover_iff_colorable_compl`.
- Edge clique covers and partially-covered ECC instances: `CoversEdge`, `IsPartialECC`,
  `IsMinPartialECC`, `partialECCNum`, `IsECC`, `IsMinECC`, `eccNum` ($\theta_E(G)$).
- Kou et al. and partially-covered transformations: `partialVccGraph` ($G'_{VCC}$), `vccGraph`
  ($G_{VCC}$), `liftClique`, `liftCover`, `lowerClique`, `lowerCover`.
- Reduction predicates: `IsCliqueRemovalReduction`, `IsMatchingBetween`, `IsHeadCrown`,
  `IsStraightCrown`, `IsFlaredCrown`, `FoldVert`, `foldGraph`, `AreCrossingIndependent`,
  `IsFoldableDegTwo`, `IsPrisoner`, `IsExit`, `uncoveredNeighbors`.
-/

public section

namespace Papers.arxiv_2306_17804

open SimpleGraph

/-! ### 1. Neighborhoods and Common-Neighbor Edge Counts -/

section Neighborhoods

variable {V : Type*}

/-- The closed neighborhood `N[v] = N(v) ∪ {v}` of a vertex `v` in `G`. -/
def closedNeighborSet (G : SimpleGraph V) (v : V) : Set V :=
  insert v (G.neighborSet v)

/-- Membership in the closed neighborhood `N[v]`. -/
theorem mem_closedNeighborSet {G : SimpleGraph V} {v u : V} :
    u ∈ closedNeighborSet G v ↔ u = v ∨ G.Adj v u :=
  Iff.rfl

/-- A vertex always belongs to its own closed neighborhood. -/
theorem self_mem_closedNeighborSet (G : SimpleGraph V) (v : V) :
    v ∈ closedNeighborSet G v :=
  Set.mem_insert v _

/-- The open neighborhood is contained in the closed neighborhood. -/
theorem neighborSet_subset_closedNeighborSet (G : SimpleGraph V) (v : V) :
    G.neighborSet v ⊆ closedNeighborSet G v :=
  Set.subset_insert v _

/-- A vertex is simplicial (`SimpleGraph.IsSimplicial`) if and only if its closed neighborhood
`N[v]` forms a clique in `G`. -/
theorem isClique_closedNeighborSet_iff_isSimplicial {G : SimpleGraph V} {v : V} :
    G.IsClique (closedNeighborSet G v) ↔ G.IsSimplicial v := by
  refine ⟨fun h ↦ h.subset (neighborSet_subset_closedNeighborSet G v), fun h ↦ ?_⟩
  intro x hx y hy hne
  rcases mem_closedNeighborSet.mp hx with rfl | hxv <;>
    rcases mem_closedNeighborSet.mp hy with rfl | hyv
  · exact (hne rfl).elim
  · exact hyv
  · exact hxv.symm
  · exact h hxv hyv hne

/-- The open neighborhood `N(A) = (⋃ v ∈ A, N(v)) \ A` of a vertex set `A ⊆ V`. -/
def setOpenNeighborSet (G : SimpleGraph V) (A : Set V) : Set V :=
  (⋃ v ∈ A, G.neighborSet v) \ A

/-- Membership in the open neighborhood `N(A)` of a vertex set `A`. -/
theorem mem_setOpenNeighborSet {G : SimpleGraph V} {A : Set V} {u : V} :
    u ∈ setOpenNeighborSet G A ↔ (∃ v ∈ A, G.Adj v u) ∧ u ∉ A := by
  simp [setOpenNeighborSet]

/-- The open neighborhood `N(A)` is disjoint from `A`. -/
theorem disjoint_setOpenNeighborSet (G : SimpleGraph V) (A : Set V) :
    Disjoint (setOpenNeighborSet G A) A :=
  Set.disjoint_left.mpr fun _ hu ↦ (mem_setOpenNeighborSet.mp hu).2

/-- The closed neighborhood `N[A] = ⋃ v ∈ A, N[v]` of a vertex set `A ⊆ V`. -/
def setClosedNeighborSet (G : SimpleGraph V) (A : Set V) : Set V :=
  ⋃ v ∈ A, closedNeighborSet G v

/-- Membership in the closed neighborhood `N[A]` of a vertex set `A`. -/
theorem mem_setClosedNeighborSet {G : SimpleGraph V} {A : Set V} {u : V} :
    u ∈ setClosedNeighborSet G A ↔ u ∈ A ∨ ∃ v ∈ A, G.Adj v u := by
  simp only [setClosedNeighborSet, Set.mem_iUnion, mem_closedNeighborSet]
  refine ⟨fun ⟨v, hv, h⟩ ↦ h.elim (fun heq ↦ Or.inl (heq ▸ hv)) (fun hadj ↦ Or.inr ⟨v, hv, hadj⟩),
    fun h ↦ h.elim (fun hu ↦ ⟨u, hu, Or.inl rfl⟩) (fun ⟨v, hv, hadj⟩ ↦ ⟨v, hv, Or.inr hadj⟩)⟩

/-- `N[A] = A ∪ N(A)` for every vertex set `A`. -/
theorem setClosedNeighborSet_eq_union (G : SimpleGraph V) (A : Set V) :
    setClosedNeighborSet G A = A ∪ setOpenNeighborSet G A := by
  ext u
  simp only [mem_setClosedNeighborSet, Set.mem_union, mem_setOpenNeighborSet]
  tauto

/-- The count `c_{u,v} = |E(G[N_{u,v}])|` of edges between common neighbors of `u` and `v`. -/
noncomputable def commonNeighborEdgeCount (G : SimpleGraph V) (u v : V) : ℕ :=
  (G.induce (G.commonNeighbors u v)).edgeSet.ncard

/-- Expansion of `commonNeighborEdgeCount` as the edge-set cardinality of the induced subgraph on
common neighbors. -/
theorem commonNeighborEdgeCount_eq (G : SimpleGraph V) (u v : V) :
    commonNeighborEdgeCount G u v = (G.induce (G.commonNeighbors u v)).edgeSet.ncard := by
  rfl

private lemma ncard_edgeSet_top [Finite V] :
    (⊤ : SimpleGraph V).edgeSet.ncard = (Nat.card V).choose 2 := by
  classical
  have := Fintype.ofFinite V
  rw [← (⊤ : SimpleGraph V).coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  have hsum := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ x : V, (⊤ : SimpleGraph V).degree x = Fintype.card V - 1 := fun x ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (⊤ : SimpleGraph V).neighborFinset x = Finset.univ.erase x := by
      ext y; simp [ne_comm]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [Nat.choose_two_right]
  omega

/-- For any finite simple graph `H`, `|E(H)| ≤ (|V(H)| choose 2)`. -/
theorem ncard_edgeSet_le_choose_two [Finite V] (H : SimpleGraph V) :
    H.edgeSet.ncard ≤ (Nat.card V).choose 2 := by
  rw [← ncard_edgeSet_top (V := V)]
  exact Set.ncard_le_ncard (edgeSet_mono le_top) (Set.toFinite _)

/-- On a finite vertex type, `|E(H)| = (|V(H)| choose 2)` if and only if `H = ⊤`. -/
theorem ncard_edgeSet_eq_choose_two_iff_eq_top [Finite V] (H : SimpleGraph V) :
    H.edgeSet.ncard = (Nat.card V).choose 2 ↔ H = ⊤ := by
  rw [← ncard_edgeSet_top (V := V)]
  constructor
  · intro heq
    have hset : H.edgeSet = (⊤ : SimpleGraph V).edgeSet :=
      Set.eq_of_subset_of_ncard_le (edgeSet_mono le_top) heq.symm.le (Set.toFinite _)
    ext x y
    constructor
    · intro hadj; exact hadj.ne
    · intro hne
      have hmem : s(x, y) ∈ (⊤ : SimpleGraph V).edgeSet := hne
      rw [← hset] at hmem
      exact hmem
  · rintro rfl; rfl

/-- The common-neighbor edge count `c_{u,v}` equals `(|N_{u,v}| choose 2)` if and only if
`N_{u,v}` forms a clique in `G`. -/
theorem commonNeighborEdgeCount_eq_choose_two_iff_isClique [Finite V] {G : SimpleGraph V}
    {u v : V} :
    commonNeighborEdgeCount G u v = (G.commonNeighbors u v).ncard.choose 2 ↔
      G.IsClique (G.commonNeighbors u v) := by
  rw [commonNeighborEdgeCount, ← Nat.card_coe_set_eq (G.commonNeighbors u v),
    ncard_edgeSet_eq_choose_two_iff_eq_top]
  constructor
  · intro htop x hx y hy hne
    have hadj : (G.induce (G.commonNeighbors u v)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [htop]; exact fun heq ↦ hne (congrArg Subtype.val heq)
    exact hadj
  · intro hcl
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
    exact ⟨fun hadj ↦ hadj.ne, fun hne ↦ hcl hx hy hne⟩

end Neighborhoods

/-! ### 2. Vertex Clique Covers and Bridge to Complement Chromatic Number -/

section VertexCliqueCover

variable {V : Type*}

/-- A finite family `𝒞` of finite vertex sets is a vertex clique cover (VCC) of `G` if every
member is a clique in `G` and every vertex of `G` belongs to at least one member of `𝒞`. -/
def IsVCC (G : SimpleGraph V) (𝒞 : Finset (Finset V)) : Prop :=
  (∀ C ∈ 𝒞, G.IsClique (C : Set V)) ∧ ∀ v : V, ∃ C ∈ 𝒞, v ∈ C

/-- Logical characterization of `IsVCC`. -/
theorem isVCC_iff {G : SimpleGraph V} {𝒞 : Finset (Finset V)} :
    IsVCC G 𝒞 ↔ (∀ C ∈ 𝒞, G.IsClique (C : Set V)) ∧ ∀ v : V, ∃ C ∈ 𝒞, v ∈ C :=
  Iff.rfl

/-- A VCC `𝒞` of `G` is a minimum VCC if no VCC of `G` has strictly smaller cardinality. -/
def IsMinVCC (G : SimpleGraph V) (𝒞 : Finset (Finset V)) : Prop :=
  IsVCC G 𝒞 ∧ ∀ 𝒞' : Finset (Finset V), IsVCC G 𝒞' → 𝒞.card ≤ 𝒞'.card

/-- Logical characterization of `IsMinVCC`. -/
theorem isMinVCC_iff {G : SimpleGraph V} {𝒞 : Finset (Finset V)} :
    IsMinVCC G 𝒞 ↔ IsVCC G 𝒞 ∧ ∀ 𝒞' : Finset (Finset V), IsVCC G 𝒞' → 𝒞.card ≤ 𝒞'.card :=
  Iff.rfl

/-- Every minimum VCC is a VCC. -/
theorem IsMinVCC.isVCC {G : SimpleGraph V} {𝒞 : Finset (Finset V)} (h : IsMinVCC G 𝒞) :
    IsVCC G 𝒞 :=
  h.1

/-- Minimality projection for `IsMinVCC`. -/
theorem IsMinVCC.card_le {G : SimpleGraph V} {𝒞 𝒞' : Finset (Finset V)} (h : IsMinVCC G 𝒞)
    (h' : IsVCC G 𝒞') : 𝒞.card ≤ 𝒞'.card :=
  h.2 𝒞' h'

/-- The vertex clique cover number `θ(G) = χ(Gᶜ)` of `G` (Section 2.2 & Section 3). -/
noncomputable def vccNum (G : SimpleGraph V) : ℕ∞ :=
  Gᶜ.chromaticNumber

/-- Every finite simple graph has finite vertex clique cover number. -/
theorem vccNum_ne_top_of_finite [Finite V] (G : SimpleGraph V) : vccNum G ≠ ⊤ := by
  have := Fintype.ofFinite V
  exact chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V, Gᶜ.colorable_of_fintype⟩

/-- Graph isomorphisms preserve `vccNum`. -/
theorem vccNum_congr {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    vccNum G = vccNum H := by
  have ec : Gᶜ ≃g Hᶜ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro a b
        simp only [compl_adj, RelIso.coe_fn_toEquiv, e.injective.ne_iff, e.map_adj_iff] }
  exact chromaticNumber_congr ec

/-- A finite simple graph admits a VCC of size at most `k` if and only if `vccNum G ≤ k`. -/
theorem exists_isVCC_card_le_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (∃ 𝒞 : Finset (Finset V), IsVCC G 𝒞 ∧ 𝒞.card ≤ k) ↔ vccNum G ≤ k := by
  rw [vccNum, chromaticNumber_le_iff_colorable,
    ← SimpleGraph.exists_cliqueCover_iff_colorable_compl]
  constructor
  · rintro ⟨𝒞, ⟨hcl, hcov⟩, hcard⟩
    exact ⟨𝒞, hcard, hcl, hcov⟩
  · rintro ⟨𝒞, hcard, hcl, hcov⟩
    exact ⟨𝒞, ⟨hcl, hcov⟩, hcard⟩

/-- Every VCC has cardinality at least `vccNum G`. -/
theorem IsVCC.vccNum_le [Finite V] {G : SimpleGraph V} {𝒞 : Finset (Finset V)}
    (h : IsVCC G 𝒞) : vccNum G ≤ 𝒞.card :=
  (exists_isVCC_card_le_iff G 𝒞.card).mp ⟨𝒞, h, le_rfl⟩

/-- Every finite simple graph admits a minimum VCC whose cardinality equals `vccNum G`. -/
theorem exists_isMinVCC [Finite V] (G : SimpleGraph V) :
    ∃ 𝒞 : Finset (Finset V), IsMinVCC G 𝒞 := by
  have hle : vccNum G ≤ (vccNum G).toNat := by
    rw [ENat.natCast_toNat (vccNum_ne_top_of_finite G)]
  obtain ⟨𝒞, h𝒞, hcard⟩ := (exists_isVCC_card_le_iff G (vccNum G).toNat).mpr hle
  refine ⟨𝒞, h𝒞, fun 𝒞' h𝒞' ↦ ?_⟩
  have h1 : ((vccNum G).toNat : ℕ∞) ≤ 𝒞'.card := by
    rw [ENat.natCast_toNat (vccNum_ne_top_of_finite G)]
    exact h𝒞'.vccNum_le
  exact hcard.trans (Nat.cast_le.mp h1)

/-- The cardinality of a minimum VCC equals `vccNum G`. -/
theorem IsMinVCC.card_eq_vccNum [Finite V] {G : SimpleGraph V} {𝒞 : Finset (Finset V)}
    (h : IsMinVCC G 𝒞) : (𝒞.card : ℕ∞) = vccNum G := by
  refine le_antisymm ?_ h.1.vccNum_le
  have hle : vccNum G ≤ (vccNum G).toNat := by
    rw [ENat.natCast_toNat (vccNum_ne_top_of_finite G)]
  obtain ⟨𝒞', h𝒞', hcard'⟩ := (exists_isVCC_card_le_iff G (vccNum G).toNat).mpr hle
  have hmin : 𝒞.card ≤ (vccNum G).toNat := (h.2 𝒞' h𝒞').trans hcard'
  calc (𝒞.card : ℕ∞) ≤ ((vccNum G).toNat : ℕ∞) := Nat.cast_le.mpr hmin
    _ = vccNum G := ENat.natCast_toNat (vccNum_ne_top_of_finite G)

/-- A VCC is minimum if and only if its cardinality equals `vccNum G`. -/
theorem isMinVCC_iff_card_eq_vccNum [Finite V] {G : SimpleGraph V}
    {𝒞 : Finset (Finset V)} :
    IsMinVCC G 𝒞 ↔ IsVCC G 𝒞 ∧ (𝒞.card : ℕ∞) = vccNum G := by
  refine ⟨fun h ↦ ⟨h.1, h.card_eq_vccNum⟩, fun ⟨h𝒞, heq⟩ ↦ ⟨h𝒞, fun 𝒞' h𝒞' ↦ ?_⟩⟩
  have hle : (𝒞.card : ℕ∞) ≤ 𝒞'.card := heq ▸ h𝒞'.vccNum_le
  exact Nat.cast_le.mp hle

/-- Graph isomorphisms transport VCCs while preserving cardinality. -/
theorem IsVCC.map_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {𝒞 : Finset (Finset V)} (h : IsVCC G 𝒞) :
    IsVCC H (𝒞.map ⟨Finset.map e.toEquiv.toEmbedding, Finset.map_injective _⟩) := by
  refine ⟨fun D hD ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hD
    simp only [Function.Embedding.coeFn_mk, Finset.coe_map, RelIso.coe_fn_toEquiv]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact e.map_adj_iff.mpr (h.1 C hC hx hy fun hxy ↦ hne (congrArg e hxy))
  · obtain ⟨C, hC, hv⟩ := h.2 (e.symm w)
    refine ⟨C.map e.toEquiv.toEmbedding, Finset.mem_map.mpr ⟨C, hC, rfl⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨e.symm w, hv, e.apply_symm_apply w⟩

end VertexCliqueCover

/-! ### 3. Edge Clique Covers and Partially-Covered ECC Instances -/

section EdgeCliqueCover

variable {V : Type*}

/-- A vertex set `C` covers an edge `e : Sym2 V` if both endpoints of `e` belong to `C`. -/
def CoversEdge (C : Set V) (e : Sym2 V) : Prop :=
  ∀ v, v ∈ e → v ∈ C

/-- Logical characterization of `CoversEdge`. -/
theorem coversEdge_iff {C : Set V} {e : Sym2 V} :
    CoversEdge C e ↔ ∀ v, v ∈ e → v ∈ C :=
  Iff.rfl

/-- Characterization of `CoversEdge` on an explicit pair `s(u, v)`. -/
theorem coversEdge_mk {C : Set V} {u v : V} :
    CoversEdge C s(u, v) ↔ u ∈ C ∧ v ∈ C := by
  simp only [CoversEdge, Sym2.mem_iff]
  exact ⟨fun h ↦ ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩,
    fun ⟨hu, hv⟩ w hw ↦ hw.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)⟩

/-- Monotonicity of `CoversEdge` under subset inclusion. -/
theorem CoversEdge.mono {C D : Set V} {e : Sym2 V} (h : CoversEdge C e) (hCD : C ⊆ D) :
    CoversEdge D e :=
  fun v hv ↦ hCD (h v hv)

/-- The set of edges covered by a single vertex set `C`. -/
def coveredEdgesByClique (C : Set V) : Set (Sym2 V) :=
  {e : Sym2 V | CoversEdge C e}

/-- Membership in `coveredEdgesByClique`. -/
theorem mem_coveredEdgesByClique {C : Set V} {e : Sym2 V} :
    e ∈ coveredEdgesByClique C ↔ CoversEdge C e :=
  Iff.rfl

/-- The set of edges covered by at least one clique in a family `𝒞`. -/
def coveredEdgesByFamily (𝒞 : Finset (Finset V)) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ C ∈ 𝒞, CoversEdge (C : Set V) e}

/-- Membership in `coveredEdgesByFamily`. -/
theorem mem_coveredEdgesByFamily {𝒞 : Finset (Finset V)} {e : Sym2 V} :
    e ∈ coveredEdgesByFamily 𝒞 ↔ ∃ C ∈ 𝒞, CoversEdge (C : Set V) e :=
  Iff.rfl

/-- A finite family `𝒞` of cliques in `G` is a partial edge clique cover of `(G, E')` if every
clique in `𝒞` is a clique in `G` and every uncovered edge `e ∈ E'` is covered by some clique
in `𝒞`. -/
def IsPartialECC (G : SimpleGraph V) (E' : Set (Sym2 V)) (𝒞 : Finset (Finset V)) : Prop :=
  (∀ C ∈ 𝒞, G.IsClique (C : Set V)) ∧ ∀ e ∈ E', ∃ C ∈ 𝒞, CoversEdge (C : Set V) e

/-- Logical characterization of `IsPartialECC`. -/
theorem isPartialECC_iff {G : SimpleGraph V} {E' : Set (Sym2 V)} {𝒞 : Finset (Finset V)} :
    IsPartialECC G E' 𝒞 ↔
      (∀ C ∈ 𝒞, G.IsClique (C : Set V)) ∧ ∀ e ∈ E', ∃ C ∈ 𝒞, CoversEdge (C : Set V) e :=
  Iff.rfl

/-- A partial ECC `𝒞` of `(G, E')` is minimum if no partial ECC of `(G, E')` has smaller size. -/
def IsMinPartialECC (G : SimpleGraph V) (E' : Set (Sym2 V)) (𝒞 : Finset (Finset V)) : Prop :=
  IsPartialECC G E' 𝒞 ∧ ∀ 𝒞' : Finset (Finset V), IsPartialECC G E' 𝒞' → 𝒞.card ≤ 𝒞'.card

/-- Logical characterization of `IsMinPartialECC`. -/
theorem isMinPartialECC_iff {G : SimpleGraph V} {E' : Set (Sym2 V)} {𝒞 : Finset (Finset V)} :
    IsMinPartialECC G E' 𝒞 ↔
      IsPartialECC G E' 𝒞 ∧ ∀ 𝒞' : Finset (Finset V), IsPartialECC G E' 𝒞' → 𝒞.card ≤ 𝒞'.card :=
  Iff.rfl

/-- Every minimum partial ECC is a partial ECC. -/
theorem IsMinPartialECC.isPartialECC {G : SimpleGraph V} {E' : Set (Sym2 V)}
    {𝒞 : Finset (Finset V)} (h : IsMinPartialECC G E' 𝒞) : IsPartialECC G E' 𝒞 :=
  h.1

/-- Minimality projection for `IsMinPartialECC`. -/
theorem IsMinPartialECC.card_le {G : SimpleGraph V} {E' : Set (Sym2 V)}
    {𝒞 𝒞' : Finset (Finset V)} (h : IsMinPartialECC G E' 𝒞) (h' : IsPartialECC G E' 𝒞') :
    𝒞.card ≤ 𝒞'.card :=
  h.2 𝒞' h'

/-- The minimum number of cliques of `G` required to cover the uncovered edge set `E'`. -/
noncomputable def partialECCNum (G : SimpleGraph V) (E' : Set (Sym2 V)) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ 𝒞 : Finset (Finset V), IsPartialECC G E' 𝒞 ∧ (𝒞.card : ℕ∞) = k}

/-- An edge clique cover (ECC) of `G` is a partial ECC covering all edges `G.edgeSet`. -/
def IsECC (G : SimpleGraph V) (𝒞 : Finset (Finset V)) : Prop :=
  IsPartialECC G G.edgeSet 𝒞

/-- Logical characterization of `IsECC`. -/
theorem isECC_iff {G : SimpleGraph V} {𝒞 : Finset (Finset V)} :
    IsECC G 𝒞 ↔ IsPartialECC G G.edgeSet 𝒞 :=
  Iff.rfl

/-- A minimum ECC of `G`. -/
def IsMinECC (G : SimpleGraph V) (𝒞 : Finset (Finset V)) : Prop :=
  IsMinPartialECC G G.edgeSet 𝒞

/-- Logical characterization of `IsMinECC`. -/
theorem isMinECC_iff {G : SimpleGraph V} {𝒞 : Finset (Finset V)} :
    IsMinECC G 𝒞 ↔ IsMinPartialECC G G.edgeSet 𝒞 :=
  Iff.rfl

/-- The edge clique cover number `θ_E(G)` of `G`. -/
noncomputable def eccNum (G : SimpleGraph V) : ℕ∞ :=
  partialECCNum G G.edgeSet

/-- Characterization of `eccNum` as `partialECCNum G G.edgeSet`. -/
theorem eccNum_eq_partialECCNum (G : SimpleGraph V) :
    eccNum G = partialECCNum G G.edgeSet := by
  rfl

/-- Every partial ECC of `(G, E')` bounds `partialECCNum G E'` from above. -/
theorem IsPartialECC.partialECCNum_le {G : SimpleGraph V} {E' : Set (Sym2 V)}
    {𝒞 : Finset (Finset V)} (h : IsPartialECC G E' 𝒞) :
    partialECCNum G E' ≤ 𝒞.card :=
  sInf_le ⟨𝒞, h, rfl⟩

/-- Monotonicity of `IsPartialECC` with respect to shrinking the uncovered edge set. -/
theorem IsPartialECC.anti {G : SimpleGraph V} {E₁ E₂ : Set (Sym2 V)} {𝒞 : Finset (Finset V)}
    (h : IsPartialECC G E₂ 𝒞) (hsub : E₁ ⊆ E₂) : IsPartialECC G E₁ 𝒞 :=
  ⟨h.1, fun e he ↦ h.2 e (hsub he)⟩

/-- Monotonicity of `partialECCNum` in the uncovered edge set. -/
@[gcongr]
theorem partialECCNum_mono {G : SimpleGraph V} {E₁ E₂ : Set (Sym2 V)} (hsub : E₁ ⊆ E₂) :
    partialECCNum G E₁ ≤ partialECCNum G E₂ := by
  refine le_sInf ?_
  rintro _ ⟨𝒞, h𝒞, rfl⟩
  exact (h𝒞.anti hsub).partialECCNum_le

/-- Every finite partially-covered ECC instance `(G, E')` with `E' ⊆ G.edgeSet` has a finite
partial ECC (covering each uncovered edge by its 2-element clique). -/
theorem exists_isPartialECC_of_finite [Finite V] {G : SimpleGraph V} {E' : Set (Sym2 V)}
    (hE' : E' ⊆ G.edgeSet) : ∃ 𝒞 : Finset (Finset V), IsPartialECC G E' 𝒞 := by
  classical
  have hfin : E'.Finite := Set.toFinite E'
  refine ⟨hfin.toFinset.image Sym2.toFinset, fun C hC ↦ ?_, fun e he ↦ ?_⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hC
    have hedge : e ∈ G.edgeSet := hE' (hfin.mem_toFinset.mp he)
    induction e with
    | h x y =>
      rw [Sym2.toFinset_mk_eq]
      intro a ha b hb hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hne rfl).elim
      · exact hedge
      · exact hedge.symm
      · exact (hne rfl).elim
  · refine ⟨e.toFinset, Finset.mem_image.mpr ⟨e, hfin.mem_toFinset.mpr he, rfl⟩, fun v hv ↦ ?_⟩
    exact Finset.mem_coe.mpr (Sym2.mem_toFinset.mpr hv)

/-- On a finite vertex type, `partialECCNum G E' ≠ ⊤` whenever `E' ⊆ G.edgeSet`. -/
theorem partialECCNum_ne_top_of_finite [Finite V] {G : SimpleGraph V} {E' : Set (Sym2 V)}
    (hE' : E' ⊆ G.edgeSet) : partialECCNum G E' ≠ ⊤ := by
  obtain ⟨𝒞, h𝒞⟩ := exists_isPartialECC_of_finite hE'
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top 𝒞.card) h𝒞.partialECCNum_le

/-- Every finite partially-covered ECC instance `(G, E')` with `E' ⊆ G.edgeSet` admits a
minimum partial ECC. -/
theorem exists_isMinPartialECC [Finite V] {G : SimpleGraph V} {E' : Set (Sym2 V)}
    (hE' : E' ⊆ G.edgeSet) : ∃ 𝒞 : Finset (Finset V), IsMinPartialECC G E' 𝒞 := by
  have hne : {k : ℕ∞ | ∃ 𝒞 : Finset (Finset V), IsPartialECC G E' 𝒞 ∧ (𝒞.card : ℕ∞) = k}.Nonempty :=
    let ⟨𝒞, h𝒞⟩ := exists_isPartialECC_of_finite hE'
    ⟨𝒞.card, 𝒞, h𝒞, rfl⟩
  obtain ⟨𝒞, h𝒞, hcard⟩ := csInf_mem hne
  refine ⟨𝒞, h𝒞, fun 𝒞' h𝒞' ↦ ?_⟩
  have hle : (𝒞.card : ℕ∞) ≤ 𝒞'.card := hcard ▸ h𝒞'.partialECCNum_le
  exact Nat.cast_le.mp hle

/-- The cardinality of a minimum partial ECC equals `partialECCNum G E'`. -/
theorem IsMinPartialECC.card_eq_partialECCNum {G : SimpleGraph V} {E' : Set (Sym2 V)}
    {𝒞 : Finset (Finset V)} (h : IsMinPartialECC G E' 𝒞) :
    (𝒞.card : ℕ∞) = partialECCNum G E' := by
  refine le_antisymm (le_sInf fun _ ⟨𝒞', h𝒞', heq⟩ ↦ ?_) h.1.partialECCNum_le
  rw [← heq]
  exact Nat.cast_le.mpr (h.2 𝒞' h𝒞')

/-- A partial ECC is minimum if and only if its cardinality equals `partialECCNum G E'`. -/
theorem isMinPartialECC_iff_card_eq_partialECCNum {G : SimpleGraph V} {E' : Set (Sym2 V)}
    {𝒞 : Finset (Finset V)} :
    IsMinPartialECC G E' 𝒞 ↔ IsPartialECC G E' 𝒞 ∧ (𝒞.card : ℕ∞) = partialECCNum G E' := by
  refine ⟨fun h ↦ ⟨h.1, h.card_eq_partialECCNum⟩, fun ⟨h𝒞, heq⟩ ↦ ⟨h𝒞, fun 𝒞' h𝒞' ↦ ?_⟩⟩
  have hle : (𝒞.card : ℕ∞) ≤ 𝒞'.card := heq ▸ h𝒞'.partialECCNum_le
  exact Nat.cast_le.mp hle

/-- `partialECCNum G E' ≤ k` if and only if there exists a partial ECC of size at most `k`. -/
theorem partialECCNum_le_iff {G : SimpleGraph V} {E' : Set (Sym2 V)} {k : ℕ} :
    partialECCNum G E' ≤ k ↔ ∃ 𝒞 : Finset (Finset V), IsPartialECC G E' 𝒞 ∧ 𝒞.card ≤ k := by
  constructor
  · intro hle
    have hne :
        {m : ℕ∞ | ∃ 𝒞 : Finset (Finset V), IsPartialECC G E' 𝒞 ∧ (𝒞.card : ℕ∞) = m}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [partialECCNum, hempty, sInf_empty] at hle
      exact ENat.natCast_ne_top k (top_le_iff.mp hle)
    obtain ⟨𝒞, h𝒞, hcard⟩ := csInf_mem hne
    have hle' : (𝒞.card : ℕ∞) ≤ k := hcard.le.trans hle
    exact ⟨𝒞, h𝒞, Nat.cast_le.mp hle'⟩
  · rintro ⟨𝒞, h𝒞, hcard⟩
    exact h𝒞.partialECCNum_le.trans (Nat.cast_le.mpr hcard)

/-- Lower-bound characterization of `partialECCNum`: `k ≤ partialECCNum G E'` iff every partial
ECC of `(G, E')` has cardinality at least `k`. -/
theorem le_partialECCNum_iff {G : SimpleGraph V} {E' : Set (Sym2 V)} {k : ℕ∞} :
    k ≤ partialECCNum G E' ↔ ∀ 𝒞 : Finset (Finset V), IsPartialECC G E' 𝒞 → k ≤ 𝒞.card := by
  refine ⟨fun h 𝒞 h𝒞 ↦ h.trans h𝒞.partialECCNum_le, fun h ↦ ?_⟩
  refine le_sInf ?_
  rintro _ ⟨𝒞, h𝒞, rfl⟩
  exact h 𝒞 h𝒞

/-- Covering no edges requires `0` cliques. -/
@[simp]
theorem partialECCNum_empty (G : SimpleGraph V) : partialECCNum G ∅ = 0 := by
  refine le_antisymm ?_ (by simp)
  have hemp : IsPartialECC G ∅ ∅ := ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ h.elim⟩
  simpa using hemp.partialECCNum_le

end EdgeCliqueCover

/-! ### 4. Kou et al. and Partially-Covered Transformations (`G'_{VCC}` and `G_{VCC}`) -/

section TransformationDefs

variable {V : Type*}

/-- The transformed VCC graph `G'_{VCC}` of a partially-covered ECC instance `(G, E')`
(Section 5.1, `main.tex:331`). Its vertices are uncovered edges `e ∈ E'`, and two distinct
uncovered edges are adjacent iff the union of their endpoints forms a clique in `G`. -/
@[expose]
def partialVccGraph (G : SimpleGraph V) (E' : Set (Sym2 V)) : SimpleGraph E' where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ G.IsClique {v : V | v ∈ e₁.1 ∨ v ∈ e₂.1}
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [or_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The full Kou et al. transformed VCC graph `G_{VCC}` (Section 4.2, `main.tex:282`), obtained
when all edges of `G` are uncovered (`E' = G.edgeSet`). -/
@[expose]
def vccGraph (G : SimpleGraph V) : SimpleGraph G.edgeSet :=
  partialVccGraph G G.edgeSet

/-- Adjacency in `G'_{VCC}` holds iff the two uncovered edges are distinct and lie in a common
clique of `G`. -/
theorem partialVccGraph_adj_iff_exists_clique {G : SimpleGraph V} {E' : Set (Sym2 V)}
    {e₁ e₂ : E'} :
    (partialVccGraph G E').Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ C : Set V, G.IsClique C ∧ CoversEdge C e₁.1 ∧ CoversEdge C e₂.1 := by
  refine ⟨fun ⟨hne, hcl⟩ ↦ ⟨hne, _, hcl, fun v hv ↦ Or.inl hv, fun v hv ↦ Or.inr hv⟩, ?_⟩
  rintro ⟨hne, C, hcl, h1, h2⟩
  exact ⟨hne, hcl.subset fun v hv ↦ hv.elim (h1 v) (h2 v)⟩

/-- Lifting a finite vertex subset `C'` of `G'_{VCC}` to the union `⋃_{v_{xy} ∈ C'} {x, y}`
in `V`. -/
noncomputable def liftClique {E' : Set (Sym2 V)} (C' : Finset E') : Finset V := by
  classical
  exact C'.biUnion fun e ↦ e.1.toFinset

/-- Membership in a lifted vertex set `liftClique C'`. -/
theorem mem_liftClique {E' : Set (Sym2 V)} {C' : Finset E'} {v : V} :
    v ∈ liftClique C' ↔ ∃ e ∈ C', v ∈ e.1 := by
  classical
  simp [liftClique, Sym2.mem_toFinset]

/-- Lifting a family `𝒞'` of cliques in `G'_{VCC}` to `{⋃_{v_{xy} ∈ C'} {x, y} | C' ∈ 𝒞'}`. -/
noncomputable def liftCover {E' : Set (Sym2 V)} (𝒞' : Finset (Finset E')) : Finset (Finset V) := by
  classical
  exact 𝒞'.image liftClique

/-- Membership in `liftCover 𝒞'`. -/
theorem mem_liftCover {E' : Set (Sym2 V)} {𝒞' : Finset (Finset E')} {C : Finset V} :
    C ∈ liftCover 𝒞' ↔ ∃ C' ∈ 𝒞', liftClique C' = C := by
  classical
  simp [liftCover]

/-- Lifting a family of cliques never increases its cardinality. -/
theorem card_liftCover_le {E' : Set (Sym2 V)} (𝒞' : Finset (Finset E')) :
    (liftCover 𝒞').card ≤ 𝒞'.card := by
  classical
  exact Finset.card_image_le

/-- Lowering a finite vertex set `C` of `G` to the set of uncovered edges in `E'` covered by
`C`. -/
noncomputable def lowerClique [Finite V] {E' : Set (Sym2 V)} (C : Finset V) : Finset E' := by
  classical
  have := Fintype.ofFinite E'
  exact Finset.univ.filter fun e : E' ↦ CoversEdge (C : Set V) e.1

/-- Membership in `lowerClique C`. -/
theorem mem_lowerClique [Finite V] {E' : Set (Sym2 V)} {C : Finset V} {e : E'} :
    e ∈ lowerClique C ↔ CoversEdge (C : Set V) e.1 := by
  classical
  simp [lowerClique]

/-- Lowering a family `𝒞` of cliques in `G` to a family of subsets of `G'_{VCC}`. -/
noncomputable def lowerCover [Finite V] {E' : Set (Sym2 V)} (𝒞 : Finset (Finset V)) :
    Finset (Finset E') := by
  classical
  exact 𝒞.image lowerClique

/-- Membership in `lowerCover 𝒞`. -/
theorem mem_lowerCover [Finite V] {E' : Set (Sym2 V)} {𝒞 : Finset (Finset V)} {C' : Finset E'} :
    C' ∈ lowerCover 𝒞 ↔ ∃ C ∈ 𝒞, lowerClique C = C' := by
  classical
  simp [lowerCover]

/-- Lowering a family of cliques never increases its cardinality. -/
theorem card_lowerCover_le [Finite V] {E' : Set (Sym2 V)} (𝒞 : Finset (Finset V)) :
    (lowerCover (E' := E') 𝒞).card ≤ 𝒞.card := by
  classical
  exact Finset.card_image_le

end TransformationDefs

/-! ### 5. Reduction Predicates: Clique-Removal, Crowns, Folding, Prisoners and Exits -/

section ReductionPredicates

variable {V : Type*}

/-- A finite family `ℛ` of vertex sets in `G` defines a sound clique-removal-based VCC
reduction if `ℛ` is contained in some minimum VCC of `G` (Section 5.2.1). -/
def IsCliqueRemovalReduction (G : SimpleGraph V) (ℛ : Finset (Finset V)) : Prop :=
  ∃ 𝒞 : Finset (Finset V), IsMinVCC G 𝒞 ∧ ℛ ⊆ 𝒞

/-- Logical characterization of `IsCliqueRemovalReduction`. -/
theorem isCliqueRemovalReduction_iff {G : SimpleGraph V} {ℛ : Finset (Finset V)} :
    IsCliqueRemovalReduction G ℛ ↔ ∃ 𝒞 : Finset (Finset V), IsMinVCC G 𝒞 ∧ ℛ ⊆ 𝒞 :=
  Iff.rfl

/-- A matching `M : G.Subgraph` saturating `H` into `I` (between disjoint vertex sets `H` and
`I`): every vertex of `H` is matched, all vertices of `M` lie in `H ∪ I`, and every edge of `M`
connects a vertex of `H` to a vertex of `I`. -/
def IsMatchingBetween (G : SimpleGraph V) (H I : Set V) (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ H ⊆ M.verts ∧ M.verts ⊆ H ∪ I ∧
    ∀ u v, M.Adj u v → (u ∈ H ∧ v ∈ I) ∨ (u ∈ I ∧ v ∈ H)

/-- Logical characterization of `IsMatchingBetween`. -/
theorem isMatchingBetween_iff {G : SimpleGraph V} {H I : Set V} {M : G.Subgraph} :
    IsMatchingBetween G H I M ↔
      M.IsMatching ∧ H ⊆ M.verts ∧ M.verts ⊆ H ∪ I ∧
        ∀ u v, M.Adj u v → (u ∈ H ∧ v ∈ I) ∨ (u ∈ I ∧ v ∈ H) :=
  Iff.rfl

/-- A pair of vertex sets `(H, I)` is a head and crown in `G` (Section 5.2.1, `main.tex:438`)
if `I` is an independent set, `N(I) = H`, and there exists a matching from `H` to `I` of size
`|H|` (saturating `H` into `I`). -/
def IsHeadCrown (G : SimpleGraph V) (H I : Set V) : Prop :=
  G.IsIndepSet I ∧ setOpenNeighborSet G I = H ∧ ∃ M : G.Subgraph, IsMatchingBetween G H I M

/-- Logical characterization of `IsHeadCrown`. -/
theorem isHeadCrown_iff {G : SimpleGraph V} {H I : Set V} :
    IsHeadCrown G H I ↔
      G.IsIndepSet I ∧ setOpenNeighborSet G I = H ∧
        ∃ M : G.Subgraph, IsMatchingBetween G H I M :=
  Iff.rfl

/-- A head and crown `(H, I)` is straight if `|I| = |H|`. -/
def IsStraightCrown (G : SimpleGraph V) (H I : Set V) : Prop :=
  IsHeadCrown G H I ∧ I.ncard = H.ncard

/-- Logical characterization of `IsStraightCrown`. -/
theorem isStraightCrown_iff {G : SimpleGraph V} {H I : Set V} :
    IsStraightCrown G H I ↔ IsHeadCrown G H I ∧ I.ncard = H.ncard :=
  Iff.rfl

/-- A head and crown `(H, I)` is flared if `|I| > |H|`. -/
def IsFlaredCrown (G : SimpleGraph V) (H I : Set V) : Prop :=
  IsHeadCrown G H I ∧ H.ncard < I.ncard

/-- Logical characterization of `IsFlaredCrown`. -/
theorem isFlaredCrown_iff {G : SimpleGraph V} {H I : Set V} :
    IsFlaredCrown G H I ↔ IsHeadCrown G H I ∧ H.ncard < I.ncard :=
  Iff.rfl

/-- The vertex type of the graph `G^f` obtained by folding a vertex subset `S ⊆ V` into a
single new vertex `none` (`v'`), keeping `some ⟨x, hx⟩` for `x ∈ V \ S` (Section 5.2.2,
`main.tex:455`). -/
abbrev FoldVert (S : Set V) :=
  Option {x : V // x ∉ S}

/-- The folded graph `G^f` obtained by contracting `S ⊆ V` into a single vertex `none` (`v'`)
(Section 5.2.2, `main.tex:455`). -/
@[expose]
def foldGraph (G : SimpleGraph V) (S : Set V) : SimpleGraph (FoldVert S) where
  Adj a b :=
    match a, b with
    | none, none => False
    | none, some y => ∃ s ∈ S, G.Adj s y.1
    | some x, none => ∃ s ∈ S, G.Adj s x.1
    | some x, some y => G.Adj x.1 y.1
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact G.loopless.irrefl x.1 h⟩

/-- Two vertices `u, w` are crossing independent in `G` (Section 5.2.2, `main.tex:475`) if
every edge `{x, y} ⊆ N(u) ∪ N(w)` lies entirely inside `N(u)` or entirely inside `N(w)`. -/
def AreCrossingIndependent (G : SimpleGraph V) (u w : V) : Prop :=
  ∀ ⦃x y : V⦄, G.Adj x y →
    x ∈ G.neighborSet u ∪ G.neighborSet w →
    y ∈ G.neighborSet u ∪ G.neighborSet w →
    (x ∈ G.neighborSet u ∧ y ∈ G.neighborSet u) ∨
      (x ∈ G.neighborSet w ∧ y ∈ G.neighborSet w)

/-- Logical characterization of `AreCrossingIndependent`. -/
theorem areCrossingIndependent_iff {G : SimpleGraph V} {u w : V} :
    AreCrossingIndependent G u w ↔
      ∀ ⦃x y : V⦄, G.Adj x y →
        x ∈ G.neighborSet u ∪ G.neighborSet w →
        y ∈ G.neighborSet u ∪ G.neighborSet w →
        (x ∈ G.neighborSet u ∧ y ∈ G.neighborSet u) ∨
          (x ∈ G.neighborSet w ∧ y ∈ G.neighborSet w) :=
  Iff.rfl

/-- A vertex `v` is a foldable degree-2 vertex with non-adjacent neighbors `{u, w}`
(Section 5.2.2, `main.tex:475`) if `u ≠ w`, `¬ G.Adj u w`, `N(v) = {u, w}`, and `u, w` are
crossing independent. -/
def IsFoldableDegTwo (G : SimpleGraph V) (v u w : V) : Prop :=
  u ≠ w ∧ ¬ G.Adj u w ∧ G.neighborSet v = {u, w} ∧ AreCrossingIndependent G u w

/-- Logical characterization of `IsFoldableDegTwo`. -/
theorem isFoldableDegTwo_iff {G : SimpleGraph V} {v u w : V} :
    IsFoldableDegTwo G v u w ↔
      u ≠ w ∧ ¬ G.Adj u w ∧ G.neighborSet v = {u, w} ∧ AreCrossingIndependent G u w :=
  Iff.rfl

/-- The set `N'(v)` of uncovered neighbors of `v` in `(G, E')` (Appendix A, `main.tex:719`). -/
def uncoveredNeighbors (G : SimpleGraph V) (E' : Set (Sym2 V)) (v : V) : Set V :=
  {u : V | G.Adj v u ∧ s(v, u) ∈ E'}

/-- Membership in `uncoveredNeighbors`. -/
theorem mem_uncoveredNeighbors {G : SimpleGraph V} {E' : Set (Sym2 V)} {v u : V} :
    u ∈ uncoveredNeighbors G E' v ↔ G.Adj v u ∧ s(v, u) ∈ E' :=
  Iff.rfl

/-- A neighbor `p` of `v` is a prisoner of `v` (Gramm et al. 2009; clarified closed-neighborhood
form of Appendix A, `main.tex:707`) if `G.Adj v p` and `N(p) ⊆ N[v]`. -/
def IsPrisoner (G : SimpleGraph V) (v p : V) : Prop :=
  G.Adj v p ∧ G.neighborSet p ⊆ closedNeighborSet G v

/-- Logical characterization of `IsPrisoner`. -/
theorem isPrisoner_iff {G : SimpleGraph V} {v p : V} :
    IsPrisoner G v p ↔ G.Adj v p ∧ G.neighborSet p ⊆ closedNeighborSet G v :=
  Iff.rfl

/-- A neighbor `x` of `v` is an exit of `v` (Gramm et al. 2009; clarified form of Appendix A,
`main.tex:707`) if `G.Adj v x` and `x` has a neighbor outside `N[v]`. -/
def IsExit (G : SimpleGraph V) (v x : V) : Prop :=
  G.Adj v x ∧ (G.neighborSet x \ closedNeighborSet G v).Nonempty

/-- Logical characterization of `IsExit`. -/
theorem isExit_iff {G : SimpleGraph V} {v x : V} :
    IsExit G v x ↔ G.Adj v x ∧ (G.neighborSet x \ closedNeighborSet G v).Nonempty :=
  Iff.rfl

/-- Every neighbor of `v` is either a prisoner or an exit of `v`. -/
theorem isPrisoner_or_isExit_of_adj {G : SimpleGraph V} {v u : V} (h : G.Adj v u) :
    IsPrisoner G v u ∨ IsExit G v u := by
  by_cases hsub : G.neighborSet u ⊆ closedNeighborSet G v
  · exact Or.inl ⟨h, hsub⟩
  · exact Or.inr ⟨h, Set.sdiff_nonempty.mpr hsub⟩

/-- Literal compiled prisoner condition `N(p) ⊂ N(v)` from Appendix A (`main.tex:707`),
recorded for the formalization note proving its vacuity. -/
def IsLiteralPrisoner (G : SimpleGraph V) (v p : V) : Prop :=
  G.Adj v p ∧ G.neighborSet p ⊂ G.neighborSet v

/-- Logical characterization of `IsLiteralPrisoner`. -/
theorem isLiteralPrisoner_iff {G : SimpleGraph V} {v p : V} :
    IsLiteralPrisoner G v p ↔ G.Adj v p ∧ G.neighborSet p ⊂ G.neighborSet v :=
  Iff.rfl

/-- Literal compiled exit condition `N(x) \ N(v) = ∅` from Appendix A (`main.tex:707`),
recorded for the formalization note proving its vacuity. -/
def IsLiteralExit (G : SimpleGraph V) (v x : V) : Prop :=
  G.Adj v x ∧ G.neighborSet x \ G.neighborSet v = ∅

/-- Logical characterization of `IsLiteralExit`. -/
theorem isLiteralExit_iff {G : SimpleGraph V} {v x : V} :
    IsLiteralExit G v x ↔ G.Adj v x ∧ G.neighborSet x \ G.neighborSet v = ∅ :=
  Iff.rfl

end ReductionPredicates

end Papers.arxiv_2306_17804
