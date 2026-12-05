module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. C. Brewster, C. M. Mynhardt, L. E.
   Teshima, "The $i$-Graphs of Paths and Cycles", arXiv:2303.08190,
   https://arxiv.org/abs/2303.08190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Independent
public import PaperLib.Combinatorics.Grid.Polyomino
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Foundations for $i$-Graphs, Half-Lattice Graphs, and Bracelet Graphs

Core definitions and structural properties from Section 1, Section 2.2, Section 3.2, and Section
4 of Brewster, Mynhardt,
and Teshima, *The $i$-Graphs of Paths and Cycles* (`arXiv:2303.08190`), proved under standard
Lean axioms.

## Main declarations

- **Minimum independent dominating sets**: `IndepDomSet`, `mem_carrier`, `indepDomSetEquivSubtype`,
  `card_carrier`.
- **$i$-graphs and token slides**: `SlideEdge`, `slideEdge_def`, `slideEdge_iff`,
  `SlideEdge.notMem`, `SlideEdge.symm`, `iGraph`, `iGraph_def`, `iGraph_adj`,
  `iGraph_adj_iff_symmDiff`, `iGraph_adj_iff_ne_insert_erase`, `IsFrozenToken`,
  `isFrozenToken_iff_no_slide`, `IsIGraphRealizable`, `iGraphIso`, `iGraphIso_apply`,
  `iGraphIso_symm_apply`, `isIGraphRealizable_of_fintype`, `iGraph_completeGraph_iso`.
- **Half-lattice graphs $\mathfrak{L}_k$**: `halfLatticeSet`, `halfLatticeGraph`,
  `halfLatticeGraph_adj`, `card_halfLatticeSet`.
- **Bracelet graphs $\mathfrak{B}_k$**: `isBraceletPair`, `BraceletVertex`, `braceletGraph`,
  `braceletGraph_adj`, `two_mul_card_braceletVertex`, `card_braceletVertex`,
  `braceletGraph_adj_type1`, `braceletGraph_degree_type1`, `braceletGraph_adj_type2`,
  `braceletGraph_degree_type2`, `braceletGraph_degree_two_or_four`.

## Formalization Notes

None for the definitions and theorems in this module (`braceletGraph` degree results from Section
3.2 are stated here for $2 \le k$).
-/

@[expose] public section

namespace Papers.arxiv_2303_08190

open SimpleGraph Combinatorics.Grid

/-! ### 1. Minimum Independent Dominating Sets ($i(G)$-sets) -/

section IndepDomSet

variable {V : Type*}

/-- A minimum independent dominating set ($i(G)$-set) of a simple graph `G`: a finite vertex subset
that is independent dominating and attains cardinality `G.indepDominationNumber`. -/
@[ext]
structure IndepDomSet (G : SimpleGraph V) where
  /-- The underlying finite set of vertices. -/
  carrier : Finset V
  /-- Witness that `carrier` is an independent dominating set of `G`. -/
  isIndepDominating : G.IsIndepDominatingSet (carrier : Set V)
  /-- Witness that `carrier` has minimum cardinality `G.indepDominationNumber`. -/
  card_eq : carrier.card = G.indepDominationNumber

/-- Membership in an `IndepDomSet G` coincides with membership in its underlying `Finset`. -/
instance instMembershipIndepDomSet (G : SimpleGraph V) : Membership V (IndepDomSet G) where
  mem X v := v ∈ X.carrier

/-- Membership in `X : IndepDomSet G` reduces to membership in `X.carrier`. -/
@[simp]
lemma mem_carrier {G : SimpleGraph V} {v : V} {X : IndepDomSet G} : v ∈ X ↔ v ∈ X.carrier :=
  Iff.rfl

/-- Decidable equality on `IndepDomSet G` inherited from `Finset V`. -/
instance instDecidableEqIndepDomSet [DecidableEq V] (G : SimpleGraph V) :
    DecidableEq (IndepDomSet G) :=
  fun X Y ↦ decidable_of_iff (X.carrier = Y.carrier) ⟨IndepDomSet.ext, congrArg _⟩

/-- Equivalence between `IndepDomSet G` and the subtype of `Finset V` satisfying
`G.IsIndepDominatingSet` and `S.card = G.indepDominationNumber`. -/
def indepDomSetEquivSubtype (G : SimpleGraph V) :
    IndepDomSet G ≃ {S : Finset V //
      G.IsIndepDominatingSet (S : Set V) ∧ S.card = G.indepDominationNumber} where
  toFun X := ⟨X.carrier, X.isIndepDominating, X.card_eq⟩
  invFun S := ⟨S.1, S.2.1, S.2.2⟩
  left_inv X := by cases X; rfl
  right_inv S := by cases S; rfl

/-- On a finite vertex type, `IndepDomSet G` is finite. -/
noncomputable instance instFintypeIndepDomSet [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Fintype (IndepDomSet G) := by
  classical
  exact Fintype.ofEquiv _ (indepDomSetEquivSubtype G).symm

/-- Every `X : IndepDomSet G` has cardinality `G.indepDominationNumber`. -/
@[simp]
lemma card_carrier {G : SimpleGraph V} (X : IndepDomSet G) :
    X.carrier.card = G.indepDominationNumber :=
  X.card_eq

end IndepDomSet

/-! ### 2. Token Slides, $i$-Graphs, Frozen Tokens, Realizability, and Complete Graphs -/

section IGraph

variable {V W : Type*}

/-- Token-slide relation `X ~^{xy} Y`: `x ∈ X.carrier`, `G.Adj x y`, and `Y` is obtained from `X`
by sliding the token at `x` along the edge `xy` to `y`. -/
def SlideEdge [DecidableEq V] (G : SimpleGraph V) (X : IndepDomSet G) (x y : V)
    (Y : IndepDomSet G) : Prop :=
  x ∈ X.carrier ∧ G.Adj x y ∧ Y.carrier = insert y (X.carrier.erase x)

/-- Definitional unfolding of `SlideEdge`. -/
lemma slideEdge_def [DecidableEq V] (G : SimpleGraph V) (X : IndepDomSet G) (x y : V)
    (Y : IndepDomSet G) :
    SlideEdge G X x y Y =
      (x ∈ X.carrier ∧ G.Adj x y ∧ Y.carrier = insert y (X.carrier.erase x)) :=
  rfl

/-- Logical characterization of `SlideEdge`. -/
lemma slideEdge_iff [DecidableEq V] (G : SimpleGraph V) (X : IndepDomSet G) (x y : V)
    (Y : IndepDomSet G) :
    SlideEdge G X x y Y ↔
      x ∈ X.carrier ∧ G.Adj x y ∧ Y.carrier = insert y (X.carrier.erase x) :=
  Iff.rfl

/-- The destination vertex `y` of a valid token slide from `X` cannot already lie in `X`. -/
lemma SlideEdge.notMem [DecidableEq V] {G : SimpleGraph V} {X Y : IndepDomSet G} {x y : V}
    (h : SlideEdge G X x y Y) : y ∉ X.carrier := fun hy ↦
  X.isIndepDominating.isIndepSet h.1 hy (G.ne_of_adj h.2.1) h.2.1

/-- Token sliding is symmetric: `SlideEdge G X x y Y` reverses to `SlideEdge G Y y x X`. -/
lemma SlideEdge.symm [DecidableEq V] {G : SimpleGraph V} {X Y : IndepDomSet G} {x y : V}
    (h : SlideEdge G X x y Y) : SlideEdge G Y y x X := by
  have hy_erase : y ∉ X.carrier.erase x :=
    fun hm ↦ h.notMem (Finset.erase_subset x X.carrier hm)
  refine ⟨h.2.2 ▸ Finset.mem_insert_self y _, h.2.1.symm, ?_⟩
  rw [h.2.2, Finset.erase_insert hy_erase, Finset.insert_erase h.1]

/-- The $i$-graph $\mathscr{I}(G)$ on `IndepDomSet G`, where two minimum independent dominating
sets are adjacent if and only if one arises from the other by a single token slide along an edge
of `G`. -/
def iGraph [DecidableEq V] (G : SimpleGraph V) : SimpleGraph (IndepDomSet G) where
  Adj X Y := ∃ x y, SlideEdge G X x y Y
  symm := ⟨fun _ _ ⟨x, y, h⟩ ↦ ⟨y, x, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, y, h⟩ ↦ h.notMem (h.2.2 ▸ Finset.mem_insert_self y _)⟩

/-- Definitional unfolding of `iGraph`. -/
lemma iGraph_def [DecidableEq V] (G : SimpleGraph V) :
    iGraph G =
      { Adj := fun X Y ↦ ∃ x y, SlideEdge G X x y Y
        symm := ⟨fun _ _ ⟨x, y, h⟩ ↦ ⟨y, x, h.symm⟩⟩
        loopless := ⟨fun _ ⟨_, y, h⟩ ↦ h.notMem (h.2.2 ▸ Finset.mem_insert_self y _)⟩ } :=
  rfl

/-- Adjacency in `iGraph G` in terms of `SlideEdge`. -/
@[simp, grind =]
lemma iGraph_adj [DecidableEq V] (G : SimpleGraph V) (X Y : IndepDomSet G) :
    (iGraph G).Adj X Y ↔ ∃ x y, SlideEdge G X x y Y :=
  Iff.rfl

/-- Two $i(G)$-sets are adjacent in `iGraph G` if and only if their symmetric difference consists of
two adjacent vertices of `G`. -/
theorem iGraph_adj_iff_symmDiff [DecidableEq V] (G : SimpleGraph V) (X Y : IndepDomSet G) :
    (iGraph G).Adj X Y ↔ ∃ x y, G.Adj x y ∧ symmDiff X.carrier Y.carrier = {x, y} := by
  constructor
  · rintro ⟨x, y, hx, hadj, hY⟩
    have hyX : y ∉ X.carrier := SlideEdge.notMem ⟨hx, hadj, hY⟩
    have hxy : x ≠ y := G.ne_of_adj hadj
    refine ⟨x, y, hadj, Finset.ext fun z ↦ ?_⟩
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, hY, Finset.mem_erase]
    by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp_all
  · rintro ⟨x, y, hadj, hdiff⟩
    have hdisj : Disjoint (X.carrier \ Y.carrier) (Y.carrier \ X.carrier) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hs : (X.carrier \ Y.carrier).card + (Y.carrier \ X.carrier).card = 2 := by
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.symmDiff_def, hdiff,
        Finset.card_pair (G.ne_of_adj hadj)]
    have hX := Finset.card_sdiff_add_card_inter X.carrier Y.carrier
    have hY := Finset.card_sdiff_add_card_inter Y.carrier X.carrier
    rw [Finset.inter_comm] at hY
    have hXY : X.carrier.card = Y.carrier.card := by simp
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : (X.carrier \ Y.carrier).card = 1)
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : (Y.carrier \ X.carrier).card = 1)
    have hu_mem : u ∈ symmDiff X.carrier Y.carrier :=
      Finset.symmDiff_def X.carrier Y.carrier ▸
        Finset.mem_union_left _ (hu ▸ Finset.mem_singleton_self u)
    have hv_mem : v ∈ symmDiff X.carrier Y.carrier :=
      Finset.symmDiff_def X.carrier Y.carrier ▸
        Finset.mem_union_right _ (hv ▸ Finset.mem_singleton_self v)
    have huv_ne : u ≠ v := fun huv ↦ (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).2
      (Finset.mem_sdiff.mp (huv ▸ hv ▸ Finset.mem_singleton_self v)).1
    rw [hdiff, Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
    have hadj_uv : G.Adj u v := by
      rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
      · exact (huv_ne rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (huv_ne rfl).elim
    refine ⟨u, v, (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).1, hadj_uv, ?_⟩
    have hzu : ∀ z, z ∈ X.carrier \ Y.carrier ↔ z = u := fun z ↦ by rw [hu, Finset.mem_singleton]
    have hzv : ∀ z, z ∈ Y.carrier \ X.carrier ↔ z = v := fun z ↦ by rw [hv, Finset.mem_singleton]
    ext z
    have hz1 := hzu z
    have hz2 := hzv z
    simp only [Finset.mem_sdiff] at hz1 hz2
    simp only [Finset.mem_insert, Finset.mem_erase]
    tauto

/-- Adjacency in `iGraph G` expressed via distinctness and insertion after erasing one vertex. -/
lemma iGraph_adj_iff_ne_insert_erase [DecidableEq V] (G : SimpleGraph V) (X Y : IndepDomSet G) :
    (iGraph G).Adj X Y ↔
      X ≠ Y ∧ ∃ x y, G.Adj x y ∧ Y.carrier = insert y (X.carrier.erase x) := by
  constructor
  · intro h
    obtain ⟨x, y, _, hadj, hY⟩ := (iGraph_adj G X Y).mp h
    exact ⟨(iGraph G).ne_of_adj h, x, y, hadj, hY⟩
  · rintro ⟨hne, x, y, hadj, hY⟩
    refine ⟨x, y, ?_, hadj, hY⟩
    by_contra hx
    have hY' : Y.carrier = insert y X.carrier := by rwa [Finset.erase_eq_of_notMem hx] at hY
    by_cases hy : y ∈ X.carrier
    · exact hne (IndepDomSet.ext (by rw [hY', Finset.insert_eq_of_mem hy]))
    · have hcard := congrArg Finset.card hY'
      rw [Finset.card_insert_of_notMem hy, X.card_eq, Y.card_eq] at hcard
      omega

/-- Decidable adjacency on `iGraph G` when `V` is finite with decidable equality and `G.Adj` is
decidable. -/
instance instDecidableRelIGraphAdj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (iGraph G).Adj :=
  fun X Y ↦ decidable_of_iff
    (∃ x y, x ∈ X.carrier ∧ G.Adj x y ∧ Y.carrier = insert y (X.carrier.erase x)) Iff.rfl

/-- A token at `v ∈ X` is frozen if sliding `v` along any incident edge fails to produce an
independent dominating set. -/
def IsFrozenToken [DecidableEq V] (G : SimpleGraph V) (X : IndepDomSet G) (v : V) : Prop :=
  v ∈ X.carrier ∧ ∀ y, G.Adj v y →
    ¬ G.IsIndepDominatingSet ((insert y (X.carrier.erase v) : Finset V) : Set V)

/-- A token at `v` is frozen in `X` if and only if `v ∈ X.carrier` and no token slide from `X`
moves `v` to another `IndepDomSet G`. -/
lemma isFrozenToken_iff_no_slide [DecidableEq V] (G : SimpleGraph V) (X : IndepDomSet G) (v : V) :
    IsFrozenToken G X v ↔ v ∈ X.carrier ∧ ∀ y (Y : IndepDomSet G), ¬ SlideEdge G X v y Y := by
  constructor
  · rintro ⟨hv, hno⟩
    exact ⟨hv, fun y Y hslide ↦ hno y hslide.2.1 (hslide.2.2 ▸ Y.isIndepDominating)⟩
  · rintro ⟨hv, hno⟩
    refine ⟨hv, fun y hadj hdom ↦ ?_⟩
    have hyX : y ∉ X.carrier :=
      fun hy ↦ X.isIndepDominating.isIndepSet hv hy (G.ne_of_adj hadj) hadj
    have hy_erase : y ∉ X.carrier.erase v := fun hm ↦ hyX (Finset.erase_subset v X.carrier hm)
    have hcard : (insert y (X.carrier.erase v)).card = G.indepDominationNumber := by
      rw [Finset.card_insert_of_notMem hy_erase, Finset.card_erase_of_mem hv, ← X.card_eq]
      have hpos : 0 < X.carrier.card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    exact hno y ⟨insert y (X.carrier.erase v), hdom, hcard⟩ ⟨hv, hadj, rfl⟩

/-- A simple graph `H` is $i$-graph realizable if it is isomorphic to `iGraph G` for some finite
seed graph `G` on `Fin n`. -/
def IsIGraphRealizable (H : SimpleGraph W) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Nonempty (iGraph G ≃g H)

private lemma iGraphIso_adj_forward [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {X Y : IndepDomSet G} (h : (iGraph G).Adj X Y) :
    ∃ x y, e x ∈ X.carrier.map e.toEquiv.toEmbedding ∧ H.Adj (e x) (e y) ∧
      Y.carrier.map e.toEquiv.toEmbedding =
        insert (e y) ((X.carrier.map e.toEquiv.toEmbedding).erase (e x)) := by
  obtain ⟨x, y, hx, hadj, hY⟩ := h
  refine ⟨x, y, Finset.mem_map.mpr ⟨x, hx, rfl⟩, e.map_adj_iff.mpr hadj, ?_⟩
  ext w
  obtain ⟨u, rfl⟩ := e.surjective w
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, Finset.mem_insert,
    Finset.mem_erase, ne_eq, e.injective.eq_iff, exists_eq_right]
  rw [hY, Finset.mem_insert, Finset.mem_erase]

/-- Transport a graph isomorphism `G ≃g H` to an isomorphism `iGraph G ≃g iGraph H`. -/
def iGraphIso [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : iGraph G ≃g iGraph H :=
  let toF : IndepDomSet G → IndepDomSet H := fun X ↦
    ⟨X.carrier.map e.toEquiv.toEmbedding,
      by simpa [Finset.coe_map] using
        (e.isIndepDominatingSet_image_iff (X.carrier : Set V)).mpr X.isIndepDominating,
      by rw [Finset.card_map, X.card_eq, e.indepDominationNumber_eq]⟩
  let invF : IndepDomSet H → IndepDomSet G := fun Y ↦
    ⟨Y.carrier.map e.symm.toEquiv.toEmbedding,
      by simpa [Finset.coe_map] using
        (e.symm.isIndepDominatingSet_image_iff (Y.carrier : Set W)).mpr Y.isIndepDominating,
      by rw [Finset.card_map, Y.card_eq, e.symm.indepDominationNumber_eq]⟩
  { toFun := toF
    invFun := invF
    left_inv := fun X ↦ IndepDomSet.ext <| Finset.ext fun v ↦ by
      simp only [toF, invF, Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ (e.symm_apply_apply a ▸ h) ▸ ha,
        fun hv ↦ ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩⟩
    right_inv := fun Y ↦ IndepDomSet.ext <| Finset.ext fun w ↦ by
      simp only [toF, invF, Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, h⟩ ↦ (e.apply_symm_apply b ▸ h) ▸ hb,
        fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
    map_rel_iff' := by
      intro X Y
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨x, y, hx, hadj, hY⟩ := iGraphIso_adj_forward e.symm h
        have hmap : ∀ Z : IndepDomSet G,
            (Z.carrier.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = Z.carrier :=
          fun Z ↦ Finset.ext fun v ↦ by
            simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
            exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ (e.symm_apply_apply a ▸ h) ▸ ha,
              fun hv ↦ ⟨e v, ⟨v, hv, rfl⟩, e.symm_apply_apply v⟩⟩
        change e.symm x ∈
          (X.carrier.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding at hx
        change (Y.carrier.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding =
          insert (e.symm y) (((X.carrier.map e.toEquiv.toEmbedding).map
            e.symm.toEquiv.toEmbedding).erase (e.symm x)) at hY
        rw [hmap X] at hx hY
        rw [hmap Y] at hY
        exact ⟨e.symm x, e.symm y, hx, hadj, hY⟩
      · obtain ⟨x, y, hx, hadj, hY⟩ := iGraphIso_adj_forward e h
        exact ⟨e x, e y, hx, hadj, hY⟩ }

/-- Forward action of `iGraphIso e` on the underlying vertex finset. -/
@[simp, grind =]
lemma iGraphIso_apply [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (X : IndepDomSet G) :
    (iGraphIso e X).carrier = X.carrier.map e.toEquiv.toEmbedding :=
  rfl

/-- Inverse action of `iGraphIso e` on the underlying vertex finset. -/
@[simp, grind =]
lemma iGraphIso_symm_apply [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (Y : IndepDomSet H) :
    ((iGraphIso e).symm Y).carrier = Y.carrier.map e.symm.toEquiv.toEmbedding :=
  rfl

/-- Any graph isomorphic to `iGraph G` for a finite graph `G` is $i$-graph realizable. -/
theorem isIGraphRealizable_of_fintype [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : Nonempty (iGraph G ≃g H)) :
    IsIGraphRealizable H := by
  let instF := Fintype.ofFinite V
  obtain ⟨e⟩ := h
  let φ := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap φ.symm
  let ψ : G' ≃g G := { toEquiv := φ.symm, map_rel_iff' := Iff.rfl }
  exact ⟨Fintype.card V, G', ⟨(iGraphIso ψ).trans e⟩⟩

/-- For every `n ≥ 1`, the $i$-graph of the complete graph $K_n$ is isomorphic to $K_n$. -/
theorem iGraph_completeGraph_iso {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (iGraph (completeGraph (Fin n)) ≃g completeGraph (Fin n)) := by
  have hindep : (completeGraph (Fin n)).indepDominationNumber = 1 :=
    @indepDominationNumber_top (Fin n) _ ⟨⟨0, hn⟩⟩
  let mkSingleton : Fin n → IndepDomSet (completeGraph (Fin n)) := fun v ↦
    ⟨{v}, (Finset.coe_singleton v).symm ▸
      (isIndepDominatingSet_singleton_iff (completeGraph (Fin n)) v).mpr
        (by change (⊤ : SimpleGraph (Fin n)).closedNeighborSet v = Set.univ
            exact closedNeighborSet_top v),
      by rw [Finset.card_singleton, hindep]⟩
  have hbij : Function.Bijective mkSingleton := by
    refine ⟨fun u v h ↦ Finset.singleton_injective (congrArg IndepDomSet.carrier h), fun X ↦ ?_⟩
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (X.card_eq.trans hindep)
    exact ⟨v, IndepDomSet.ext hv.symm⟩
  let e : IndepDomSet (completeGraph (Fin n)) ≃ Fin n :=
    (Equiv.ofBijective mkSingleton hbij).symm
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro X Y
  obtain ⟨u, rfl⟩ := hbij.2 X
  obtain ⟨v, rfl⟩ := hbij.2 Y
  have hL : e (mkSingleton u) = u := Equiv.ofBijective_symm_apply_apply mkSingleton hbij u
  have hR : e (mkSingleton v) = v := Equiv.ofBijective_symm_apply_apply mkSingleton hbij v
  simp only [hL, hR, top_adj]
  exact ⟨fun huv ↦ ⟨u, v, Finset.mem_singleton_self u, huv, by simp [mkSingleton]⟩,
    fun h huv ↦ (iGraph (completeGraph (Fin n))).ne_of_adj h (congrArg mkSingleton huv)⟩

end IGraph

/-! ### 3. Half-Lattice Graphs $\mathfrak{L}_k$ -/

section HalfLattice

/-- Vertex set of the half-lattice graph $\mathfrak{L}_k$: integer pairs `(i, j)` with
`1 ≤ i < j ≤ k + 2`. -/
def halfLatticeSet (k : ℕ) : Set (ℤ × ℤ) :=
  {p | 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ (k : ℤ) + 2}

/-- The half-lattice graph $\mathfrak{L}_k$, defined as the subgraph of the integer lattice
`gridGraphZ2` induced by `halfLatticeSet k`. -/
def halfLatticeGraph (k : ℕ) : SimpleGraph (halfLatticeSet k) :=
  gridGraphZ2.induce (halfLatticeSet k)

/-- The vertex set `halfLatticeSet k` is finite. -/
instance instFintypeHalfLatticeSet (k : ℕ) : Fintype (halfLatticeSet k) :=
  Fintype.ofFinset
    (((Finset.Icc (1 : ℤ) ((k : ℤ) + 2)) ×ˢ (Finset.Icc (1 : ℤ) ((k : ℤ) + 2))).filter
      fun p ↦ p.1 < p.2)
    fun p ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, halfLatticeSet,
        Set.mem_ofPred_eq]
      omega

/-- Adjacency in `halfLatticeGraph k` is decidable. -/
instance instDecidableRelHalfLatticeGraphAdj (k : ℕ) :
    DecidableRel (halfLatticeGraph k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (gridGraphZ2.Adj u.1 v.1))

/-- Two vertices of `halfLatticeGraph k` are adjacent if and only if their underlying lattice
coordinates are adjacent in `gridGraphZ2`. -/
@[simp, grind =]
lemma halfLatticeGraph_adj {k : ℕ} {u v : halfLatticeSet k} :
    (halfLatticeGraph k).Adj u v ↔ gridGraphZ2.Adj u.1 v.1 :=
  Iff.rfl

private lemma halfLatticeFinset_card (k : ℕ) :
    (((Finset.Icc (1 : ℤ) ((k : ℤ) + 2)) ×ˢ (Finset.Icc (1 : ℤ) ((k : ℤ) + 2))).filter
      fun p ↦ p.1 < p.2).card = (k + 2).choose 2 := by
  let S : ℕ → Finset (ℤ × ℤ) := fun m ↦
    ((Finset.Icc (1 : ℤ) ((m : ℤ) + 2)) ×ˢ (Finset.Icc (1 : ℤ) ((m : ℤ) + 2))).filter
      fun p ↦ p.1 < p.2
  have hmem : ∀ m (p : ℤ × ℤ), p ∈ S m ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ (m : ℤ) + 2 := fun m p ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega
  induction k with
  | zero =>
    have h0 : S 0 = {(1, 2)} := by decide
    change (S 0).card = 1; rw [h0, Finset.card_singleton]
  | succ k ih =>
    let topRow : Finset (ℤ × ℤ) :=
      (Finset.Icc (1 : ℤ) ((k : ℤ) + 2)).image fun x ↦ (x, (k : ℤ) + 3)
    have hsplit : S (k + 1) = S k ∪ topRow := by
      ext ⟨x, y⟩
      simp only [hmem, Finset.mem_union, topRow, Finset.mem_image, Finset.mem_Icc]
      refine ⟨fun ⟨hx, hxy, hy⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hy2 : y ≤ (k : ℤ) + 2
        · exact Or.inl ⟨hx, hxy, hy2⟩
        · exact Or.inr ⟨x, ⟨hx, by omega⟩, Prod.ext rfl (by omega)⟩
      · rcases h with ⟨hx, hxy, hy⟩ | ⟨a, ⟨ha1, ha2⟩, hpa⟩
        · exact ⟨hx, hxy, by omega⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpa; exact ⟨ha1, by omega, by omega⟩
    have hdisj : Disjoint (S k) topRow := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rw [hmem] at hp1; simp only [topRow, Finset.mem_image, Finset.mem_Icc] at hp2
      obtain ⟨_, _, rfl⟩ := hp2; omega
    have htop : topRow.card = k + 2 := by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Int.card_Icc]; omega
    change (S (k + 1)).card = (k + 1 + 2).choose 2
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, htop,
      show k + 1 + 2 = (k + 2) + 1 by omega, Nat.choose_succ_succ (k + 2) 1,
      Nat.choose_one_right, add_comm]

/-- The half-lattice graph $\mathfrak{L}_k$ has $\binom{k + 2}{2}$ vertices. -/
theorem card_halfLatticeSet (k : ℕ) : Fintype.card (halfLatticeSet k) = (k + 2).choose 2 := by
  rw [Fintype.card_of_subtype
    (((Finset.Icc (1 : ℤ) ((k : ℤ) + 2)) ×ˢ (Finset.Icc (1 : ℤ) ((k : ℤ) + 2))).filter
      fun p ↦ p.1 < p.2)
    fun p ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      halfLatticeSet, Set.mem_ofPred_eq]; omega]
  exact halfLatticeFinset_card k

end HalfLattice

/-! ### 4. Bracelet Graphs $\mathfrak{B}_k$ -/

section Bracelet

private def braceletStep (k : ℕ) (s : Fin k) : Fin (3 * k + 1) :=
  ⟨3 * s.val + 2, by have hlt := s.isLt; omega⟩

private lemma braceletStep_injective (k : ℕ) : Function.Injective (braceletStep k) :=
  fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp [braceletStep] at hv; omega)

private lemma braceletStep_ne_zero {k : ℕ} (s : Fin k) : braceletStep k s ≠ 0 :=
  fun h ↦ by have hv := congrArg Fin.val h; dsimp [braceletStep] at hv; omega

private lemma neg_braceletStep {k : ℕ} (s : Fin k) :
    -braceletStep k s = braceletStep k ⟨k - 1 - s.val, by have hlt := s.isLt; omega⟩ := by
  apply neg_eq_iff_add_eq_zero.mpr
  apply Fin.ext
  have hs := s.isLt
  change ((3 * s.val + 2) + (3 * (k - 1 - s.val) + 2)) % (3 * k + 1) = 0
  rw [show 3 * s.val + 2 + (3 * (k - 1 - s.val) + 2) = 3 * k + 1 by omega, Nat.mod_self]

/-- Predicate picking out unordered pairs `{j, j + 3s + 2}` in `Sym2 (Fin (3 * k + 1))` with
`0 ≤ s < k`, forming the vertex set of the bracelet graph $\mathfrak{B}_k$. -/
def isBraceletPair (k : ℕ) (p : Sym2 (Fin (3 * k + 1))) : Prop :=
  ∃ j : Fin (3 * k + 1), ∃ s : Fin k, p = s(j, j + ⟨3 * s.val + 2, by have := s.isLt; omega⟩)

/-- Vertex type of the bracelet graph $\mathfrak{B}_k$. -/
abbrev BraceletVertex (k : ℕ) := {p : Sym2 (Fin (3 * k + 1)) // isBraceletPair k p}

/-- Membership in `BraceletVertex k` (`isBraceletPair k`) is decidable. -/
instance instDecidablePredIsBraceletPair (k : ℕ) : DecidablePred (isBraceletPair k) :=
  fun p ↦ inferInstanceAs (Decidable
    (∃ j : Fin (3 * k + 1), ∃ s : Fin k, p = s(j, j + ⟨3 * s.val + 2, by have := s.isLt; omega⟩)))

/-- The vertex type `BraceletVertex k` of $\mathfrak{B}_k$ is finite. -/
instance instFintypeBraceletVertex (k : ℕ) : Fintype (BraceletVertex k) :=
  Subtype.fintype (isBraceletPair k)

private lemma isBraceletPair_mk_iff {k : ℕ} {a b : Fin (3 * k + 1)} :
    isBraceletPair k s(a, b) ↔ ∃ s : Fin k, b - a = braceletStep k s := by
  constructor
  · rintro ⟨j, s, h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨s, by rw [add_sub_cancel_left]; rfl⟩
    · exact ⟨⟨k - 1 - s.val, by have hlt := s.isLt; omega⟩, by
        rw [← neg_braceletStep s, sub_add_eq_sub_sub, sub_self, zero_sub]; rfl⟩
  · rintro ⟨s, hs⟩
    exact ⟨a, s, by rw [sub_eq_iff_eq_add'.mp hs]; rfl⟩

/-- The bracelet graph $\mathfrak{B}_k$: two pairs `p, q : BraceletVertex k` are adjacent if they
share a coordinate `a` and their other coordinates differ by `±3` modulo `3 * k + 1`. -/
def braceletGraph (k : ℕ) : SimpleGraph (BraceletVertex k) where
  Adj p q := ∃ a b c : Fin (3 * k + 1), p.1 = s(a, b) ∧ q.1 = s(a, c) ∧ (c = b + 3 ∨ b = c + 3)
  symm := ⟨fun _ _ ⟨a, b, c, hp, hq, h⟩ ↦ ⟨a, c, b, hq, hp, h.symm⟩⟩
  loopless := ⟨fun p ⟨a, b, c, hp1, hp2, hstep⟩ ↦ by
    have hk1 : 1 ≤ k := by rcases p.2 with ⟨_, s, _⟩; exact s.pos
    have hbc : b = c := by
      rcases Sym2.eq_iff.mp (hp1.symm.trans hp2) with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    subst hbc
    have h30 : (3 : Fin (3 * k + 1)) = 0 := by rcases hstep with h | h <;> exact left_eq_add.mp h
    have hv := congrArg Fin.val h30
    simp [Nat.mod_eq_of_lt (by omega : 3 < 3 * k + 1)] at hv⟩

/-- Adjacency characterization for `braceletGraph k`. -/
@[simp, grind =]
lemma braceletGraph_adj {k : ℕ} {p q : BraceletVertex k} :
    (braceletGraph k).Adj p q ↔
      ∃ a b c : Fin (3 * k + 1), p.1 = s(a, b) ∧ q.1 = s(a, c) ∧ (c = b + 3 ∨ b = c + 3) :=
  Iff.rfl

/-- Adjacency in `braceletGraph k` is decidable. -/
instance instDecidableRelBraceletGraphAdj (k : ℕ) : DecidableRel (braceletGraph k).Adj :=
  fun p q ↦ decidable_of_iff
    (∃ a b c : Fin (3 * k + 1), p.1 = s(a, b) ∧ q.1 = s(a, c) ∧ (c = b + 3 ∨ b = c + 3))
    braceletGraph_adj.symm

/-- Twice the number of vertices of $\mathfrak{B}_k$ equals `k * (3 * k + 1)` for `1 ≤ k`. -/
theorem two_mul_card_braceletVertex (k : ℕ) (hk : 1 ≤ k) :
    2 * Fintype.card (BraceletVertex k) = k * (3 * k + 1) := by
  cases k with
  | zero => omega
  | succ m =>
    let k := m + 1
    let f : Fin (3 * k + 1) × Fin k → BraceletVertex k × Bool := fun x ↦
      (⟨s(x.1, x.1 + braceletStep k x.2), x.1, x.2, rfl⟩,
        decide (x.1 < x.1 + braceletStep k x.2))
    have hbij : Function.Bijective f := by
      constructor
      · intro x₁ x₂ heq
        have hp := congrArg (fun z ↦ z.1.1) heq
        have hb := congrArg Prod.snd heq
        simp only [f] at hp hb
        have hne₁ : x₁.1 ≠ x₁.1 + braceletStep k x₁.2 :=
          fun h ↦ braceletStep_ne_zero x₁.2 (left_eq_add.mp h)
        rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 (braceletStep_injective k (add_left_cancel (a := x₁.1) (h1 ▸ h2)))
        · exfalso; rw [← h1, ← h2] at hb
          rcases lt_or_gt_of_ne hne₁ with hlt | hgt
          · simp [hlt, lt_asymm hlt] at hb
          · simp [hgt, lt_asymm hgt] at hb
      · rintro ⟨p, b⟩
        obtain ⟨j, s, hjs⟩ := p.2
        let l := j + braceletStep k s
        have hjl_ne : j ≠ l := fun h ↦ braceletStep_ne_zero s (left_eq_add.mp h)
        by_cases hbl : b = decide (j < l)
        · exact ⟨(j, s), Prod.ext (Subtype.ext hjs.symm) hbl.symm⟩
        · let s' : Fin k := ⟨k - 1 - s.val, by have hlt := s.isLt; omega⟩
          have hl_step : l + braceletStep k s' = j := by
            dsimp only [l, s']; rw [← neg_braceletStep s, add_assoc, add_neg_cancel, add_zero]
          have hlj : decide (l < l + braceletStep k s') = b := by
            rw [hl_step]
            rcases lt_or_gt_of_ne hjl_ne with h1 | h2 <;> cases b <;>
              simp_all [lt_asymm]
          exact ⟨(l, s'), Prod.ext (Subtype.ext <| by
            dsimp only [f]; rw [hl_step, hjs, Sym2.eq_swap]; rfl) hlj⟩
    have hcard := Fintype.card_of_bijective hbij
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
    rw [mul_comm (Fintype.card _) 2, mul_comm (3 * k + 1) k] at hcard
    exact hcard.symm

/-- For `1 ≤ k`, the bracelet graph $\mathfrak{B}_k$ has `k * (3 * k + 1) / 2` vertices. -/
theorem card_braceletVertex (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (BraceletVertex k) = k * (3 * k + 1) / 2 := by
  have h := two_mul_card_braceletVertex k hk
  omega

private lemma isBraceletPair_of_val_eq {k : ℕ} {a b : Fin (3 * k + 1)} (s : Fin k)
    (hs : (b - a).val = 3 * s.val + 2) : isBraceletPair k s(a, b) :=
  isBraceletPair_mk_iff.mpr ⟨s, Fin.ext (by rw [hs]; rfl)⟩

private lemma not_isBraceletPair_add_one {k : ℕ} (hk : 2 ≤ k) (j : Fin (3 * k + 1)) :
    ¬ isBraceletPair k s(j, j + 1) := by
  intro h
  obtain ⟨s, hs⟩ := isBraceletPair_mk_iff.mp h
  have hv := congrArg Fin.val hs
  have hs_lt := s.isLt
  rw [add_sub_cancel_left] at hv
  simp [braceletStep, Nat.mod_eq_of_lt (by omega : 1 < 3 * k + 1)] at hv

private lemma not_isBraceletPair_sub_one {k : ℕ} (hk : 2 ≤ k) (j : Fin (3 * k + 1)) :
    ¬ isBraceletPair k s(j, j - 1) := by
  intro h
  obtain ⟨s, hs⟩ := isBraceletPair_mk_iff.mp h
  have hv := congrArg Fin.val hs
  have hs_lt := s.isLt
  rw [sub_sub_cancel_left, Fin.val_neg'] at hv
  simp [braceletStep, Nat.mod_eq_of_lt (by omega : 1 < 3 * k + 1)] at hv
  omega

private lemma braceletGraph_adj_of_eq {k : ℕ} {p q : BraceletVertex k} {j l : Fin (3 * k + 1)}
    (hp : p.1 = s(j, l)) :
    (braceletGraph k).Adj p q ↔
      q.1 = s(j, l + 3) ∨ q.1 = s(j, l - 3) ∨ q.1 = s(j + 3, l) ∨ q.1 = s(j - 3, l) := by
  constructor
  · rintro ⟨a, b, c, hpa, hqc, hstep⟩
    rcases Sym2.eq_iff.mp (hp.symm.trans hpa) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hstep with rfl | rfl
    · exact Or.inl hqc
    · exact Or.inr (Or.inl (by rw [hqc]; simp))
    · exact Or.inr (Or.inr (Or.inl (by rw [hqc, Sym2.eq_swap])))
    · exact Or.inr (Or.inr (Or.inr (by rw [hqc, Sym2.eq_swap]; simp)))
  · rintro (hq | hq | hq | hq)
    · exact ⟨j, l, l + 3, hp, hq, Or.inl rfl⟩
    · exact ⟨j, l, l - 3, hp, hq, Or.inr (sub_add_cancel l 3).symm⟩
    · exact ⟨l, j, j + 3, hp.trans Sym2.eq_swap, hq.trans Sym2.eq_swap, Or.inl rfl⟩
    · exact ⟨l, j, j - 3, hp.trans Sym2.eq_swap, hq.trans Sym2.eq_swap,
        Or.inr (sub_add_cancel j 3).symm⟩

private lemma fin_ne_zero_of_val_pos {n : ℕ} [NeZero n] (x : Fin n) (hx : 0 < x.val) : x ≠ 0 :=
  fun h ↦ by have hv := congrArg Fin.val h; rw [Fin.val_zero] at hv; omega

private lemma isBraceletPair_add_three_of_lt {k : ℕ} (hk : 2 ≤ k) {a b : Fin (3 * k + 1)}
    {s : Fin k} (hs : b - a = braceletStep k s) (hslt : s.val + 1 < k) :
    isBraceletPair k s(a, b + 3) := by
  refine isBraceletPair_of_val_eq ⟨s.val + 1, hslt⟩ ?_
  have hba : (b - a).val = 3 * s.val + 2 := by rw [hs]; rfl
  rw [add_sub_right_comm, Fin.val_add, hba]
  simp [Nat.mod_eq_of_lt (by omega : 3 < 3 * k + 1),
    Nat.mod_eq_of_lt (by omega : 3 * s.val + 2 + 3 < 3 * k + 1)]
  omega

private lemma isBraceletPair_sub_three_of_pos {k : ℕ} (hk : 2 ≤ k) {a b : Fin (3 * k + 1)}
    {s : Fin k} (hs : b - a = braceletStep k s) (hspos : 1 ≤ s.val) :
    isBraceletPair k s(a, b - 3) := by
  refine isBraceletPair_of_val_eq ⟨s.val - 1, by omega⟩ ?_
  have hs_lt := s.isLt
  have hba : (b - a).val = 3 * s.val + 2 := by rw [hs]; rfl
  have h3 : (3 : Fin (3 * k + 1)).val = 3 := Nat.mod_eq_of_lt (by omega : 3 < 3 * k + 1)
  have hle : (3 : Fin (3 * k + 1)) ≤ b - a := by rw [Fin.le_def, hba, h3]; omega
  rw [sub_right_comm, Fin.sub_val_of_le hle, hba, h3]; dsimp; omega

/-- Type 1 neighbor characterization in $\mathfrak{B}_k$ (`2 ≤ k`): if `p = {j, j + 2}`, its
neighbors in `braceletGraph k` are `{j, j + 5}` and `{j - 3, j + 2}`, both valid bracelet
vertices. -/
theorem braceletGraph_adj_type1 {k : ℕ} (hk : 2 ≤ k) {p : BraceletVertex k}
    {j : Fin (3 * k + 1)} (hp : p.1 = s(j, j + 2)) :
    isBraceletPair k s(j, j + 5) ∧ isBraceletPair k s(j - 3, j + 2) ∧
      ∀ q : BraceletVertex k,
        (braceletGraph k).Adj p q ↔ q.1 = s(j, j + 5) ∨ q.1 = s(j - 3, j + 2) := by
  have h2_1 : (2 : Fin (3 * k + 1)) + 1 = 3 :=
    Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < 3 * k + 1),
      Nat.mod_eq_of_lt (by omega : 1 < 3 * k + 1), Nat.mod_eq_of_lt (by omega : 3 < 3 * k + 1)])
  have h2_3 : (2 : Fin (3 * k + 1)) + 3 = 5 :=
    Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < 3 * k + 1),
      Nat.mod_eq_of_lt (by omega : 3 < 3 * k + 1), Nat.mod_eq_of_lt (by omega : 5 < 3 * k + 1)])
  have h2 : (2 : Fin (3 * k + 1)) = braceletStep k ⟨0, by omega⟩ :=
    Fin.ext (by simp [braceletStep, Nat.mod_eq_of_lt (by omega : 2 < 3 * k + 1)])
  have hs0 : (j + 2) - j = braceletStep k ⟨0, by omega⟩ := by rw [add_sub_cancel_left, h2]
  have hp5 : isBraceletPair k s(j, j + 5) := by
    have h := isBraceletPair_add_three_of_lt hk hs0 (by dsimp; omega)
    rwa [add_assoc, h2_3] at h
  have hjm3 : isBraceletPair k s(j - 3, j + 2) := by
    have hs' : j - (j + 2) = braceletStep k ⟨k - 1, by omega⟩ := by
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, h2, neg_braceletStep ⟨0, by omega⟩]; rfl
    have h := isBraceletPair_sub_three_of_pos hk hs' (by dsimp; omega)
    rwa [Sym2.eq_swap] at h
  refine ⟨hp5, hjm3, fun q ↦ ?_⟩
  rw [braceletGraph_adj_of_eq hp]
  have hne1 : q.1 ≠ s(j, j - 1) := fun h ↦ not_isBraceletPair_sub_one hk j (h ▸ q.2)
  have hne2 : q.1 ≠ s(j + 3, j + 2) := fun h ↦ not_isBraceletPair_add_one hk (j + 2) (by
    have hq' : isBraceletPair k s(j + 2, j + 3) := by rw [Sym2.eq_swap, ← h]; exact q.2
    rwa [show j + 3 = (j + 2) + 1 by rw [add_assoc, h2_1]] at hq')
  rw [add_assoc j 2 3, h2_3,
    show (j + 2) - 3 = j - 1 by rw [← h2_1, sub_add_eq_sub_sub, add_sub_cancel_right]]
  tauto

/-- Every Type 1 vertex `{j, j + 2}` of $\mathfrak{B}_k$ (`2 ≤ k`) has degree `2`. -/
theorem braceletGraph_degree_type1 {k : ℕ} (hk : 2 ≤ k) {p : BraceletVertex k}
    (hp : ∃ j : Fin (3 * k + 1), p.1 = s(j, j + 2)) :
    (braceletGraph k).degree p = 2 := by
  obtain ⟨j, hj⟩ := hp
  obtain ⟨hq1_mem, hq2_mem, hadj⟩ := braceletGraph_adj_type1 hk hj
  let q₁ : BraceletVertex k := ⟨s(j, j + 5), hq1_mem⟩
  let q₂ : BraceletVertex k := ⟨s(j - 3, j + 2), hq2_mem⟩
  have hnf : (braceletGraph k).neighborFinset p = {q₁, q₂} := by
    ext q; rw [mem_neighborFinset, hadj q, Finset.mem_insert, Finset.mem_singleton,
      Subtype.ext_iff, Subtype.ext_iff]
  have hne : q₁ ≠ q₂ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
    · have h3v : (3 : Fin (3 * k + 1)).val = 3 := Nat.mod_eq_of_lt (by omega : 3 < 3 * k + 1)
      exact fin_ne_zero_of_val_pos 3 (by omega)
        (by rw [← sub_sub_cancel j 3, ← h1, sub_self])
    · have h2v : (2 : Fin (3 * k + 1)).val = 2 := Nat.mod_eq_of_lt (by omega : 2 < 3 * k + 1)
      exact fin_ne_zero_of_val_pos 2 (by omega)
        (by rw [← add_sub_cancel_left j 2, ← h1, sub_self])
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_pair hne]

/-- Type 2 neighbor characterization in $\mathfrak{B}_k$ (`2 ≤ k`): if `p = {j, l}` is not of
the form `{m, m + 2}`, then `{j, l + 3}`, `{j, l - 3}`, `{j + 3, l}`, and `{j - 3, l}` are all
valid bracelet vertices and are precisely the neighbors of `p`. -/
theorem braceletGraph_adj_type2 {k : ℕ} (hk : 2 ≤ k) {p : BraceletVertex k}
    (htype : ¬ ∃ m : Fin (3 * k + 1), p.1 = s(m, m + 2)) {j l : Fin (3 * k + 1)}
    (hp : p.1 = s(j, l)) :
    isBraceletPair k s(j, l + 3) ∧ isBraceletPair k s(j, l - 3) ∧
      isBraceletPair k s(j + 3, l) ∧ isBraceletPair k s(j - 3, l) ∧
      ∀ q : BraceletVertex k,
        (braceletGraph k).Adj p q ↔
          q.1 = s(j, l + 3) ∨ q.1 = s(j, l - 3) ∨ q.1 = s(j + 3, l) ∨ q.1 = s(j - 3, l) := by
  obtain ⟨s, hs⟩ := isBraceletPair_mk_iff.mp (hp ▸ p.2)
  have h2v : (2 : Fin (3 * k + 1)).val = 2 := Nat.mod_eq_of_lt (by omega : 2 < 3 * k + 1)
  have hs_ne0 : s.val ≠ 0 := fun h0 ↦ htype ⟨j, hp.trans <| by
    have hl : l = j + 2 := sub_eq_iff_eq_add'.mp (by
      rw [hs]; refine Fin.ext ?_
      change 3 * s.val + 2 = (2 : Fin (3 * k + 1)).val
      rw [h2v, h0])
    rw [hl]⟩
  have hs_lt : s.val + 1 < k := by
    by_contra hge
    have hs_eq : s.val = k - 1 := by have hlt := s.isLt; omega
    apply htype; refine ⟨l, hp.trans ?_⟩
    have hlj : j - l = -(braceletStep k s) := by rw [← hs, neg_sub]
    have hj : j = l + 2 := sub_eq_iff_eq_add'.mp (by
      rw [hlj, neg_braceletStep s]
      refine Fin.ext ?_
      change 3 * (k - 1 - s.val) + 2 = (2 : Fin (3 * k + 1)).val
      rw [h2v]; omega)
    rw [hj, Sym2.eq_swap]
  have hs' : j - l = braceletStep k ⟨k - 1 - s.val, by omega⟩ := by
    rw [← neg_sub l j, hs, neg_braceletStep s]
  refine ⟨isBraceletPair_add_three_of_lt hk hs hs_lt,
    isBraceletPair_sub_three_of_pos hk hs (by omega), ?_, ?_, fun q ↦ braceletGraph_adj_of_eq hp⟩
  · rw [Sym2.eq_swap]; exact isBraceletPair_add_three_of_lt hk hs' (by dsimp; omega)
  · rw [Sym2.eq_swap]; exact isBraceletPair_sub_three_of_pos hk hs' (by dsimp; omega)

/-- Every Type 2 vertex of $\mathfrak{B}_k$ (`2 ≤ k`) has degree `4`. -/
theorem braceletGraph_degree_type2 {k : ℕ} (hk : 2 ≤ k) {p : BraceletVertex k}
    (htype : ¬ ∃ m : Fin (3 * k + 1), p.1 = s(m, m + 2)) :
    (braceletGraph k).degree p = 4 := by
  obtain ⟨j, s, hjs⟩ := p.2
  let l := j + braceletStep k s
  obtain ⟨h1, h2, h3, h4, hadj⟩ := braceletGraph_adj_type2 hk htype hjs
  let q₁ : BraceletVertex k := ⟨s(j, l + 3), h1⟩
  let q₂ : BraceletVertex k := ⟨s(j, l - 3), h2⟩
  let q₃ : BraceletVertex k := ⟨s(j + 3, l), h3⟩
  let q₄ : BraceletVertex k := ⟨s(j - 3, l), h4⟩
  have hnf : (braceletGraph k).neighborFinset p = {q₁, q₂, q₃, q₄} := by
    ext q; rw [mem_neighborFinset, hadj q]
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]; rfl
  have hjl_ne : j ≠ l := fun h ↦ braceletStep_ne_zero s (left_eq_add.mp h)
  have hjl_ne3 : l - j ≠ 3 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [add_sub_cancel_left j _] at hv
    simp [braceletStep, Nat.mod_eq_of_lt (by omega : 3 < 3 * k + 1)] at hv
  have h3_ne0 : (3 : Fin (3 * k + 1)) ≠ 0 := fin_ne_zero_of_val_pos 3
    (by change 0 < 3 % (3 * k + 1); rw [Nat.mod_eq_of_lt (by omega : 3 < 3 * k + 1)]; omega)
  have h6_ne0 : (6 : Fin (3 * k + 1)) ≠ 0 := fin_ne_zero_of_val_pos 6
    (by change 0 < 6 % (3 * k + 1); rw [Nat.mod_eq_of_lt (by omega : 6 < 3 * k + 1)]; omega)
  have h33 : (3 : Fin (3 * k + 1)) + 3 = 6 := Fin.ext (by
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < 3 * k + 1),
      Nat.mod_eq_of_lt (by omega : 6 < 3 * k + 1)])
  have h12 : q₁ ≠ q₂ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, heq⟩ | ⟨heq, _⟩
    · exact h6_ne0 (by
        rw [← h33, ← show (l + 3) - (l - 3) = 3 + 3 by
          rw [sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left], heq, sub_self])
    · exact hjl_ne3 (by rw [heq, sub_sub_cancel])
  have h34 : q₃ ≠ q₄ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact h6_ne0 (by
        rw [← h33, ← show (j + 3) - (j - 3) = 3 + 3 by
          rw [sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left], heq, sub_self])
    · exact hjl_ne3 (by rw [← heq, add_sub_cancel_left])
  have hcross : ∀ a b : Fin (3 * k + 1), b = j + 3 ∨ b = j - 3 → s(j, a) ≠ s(b, l) := by
    rintro a b (rfl | rfl) h <;> rcases Sym2.eq_iff.mp h with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact h3_ne0 (left_eq_add.mp heq)
    · exact hjl_ne heq
    · exact h3_ne0 (by rw [← sub_sub_cancel j 3, ← heq, sub_self])
    · exact hjl_ne heq
  have h13 : q₁ ≠ q₃ := fun h ↦ hcross _ _ (Or.inl rfl) (congrArg Subtype.val h)
  have h14 : q₁ ≠ q₄ := fun h ↦ hcross _ _ (Or.inr rfl) (congrArg Subtype.val h)
  have h23 : q₂ ≠ q₃ := fun h ↦ hcross _ _ (Or.inl rfl) (congrArg Subtype.val h)
  have h24 : q₂ ≠ q₄ := fun h ↦ hcross _ _ (Or.inr rfl) (congrArg Subtype.val h)
  have hcard : ({q₁, q₂, q₃, q₄} : Finset (BraceletVertex k)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp [h12, h13, h14, h23, h24, h34]
  rw [← card_neighborFinset_eq_degree, hnf, hcard]

/-- For `2 ≤ k`, every vertex of the bracelet graph $\mathfrak{B}_k$ has degree `2` or `4`. -/
theorem braceletGraph_degree_two_or_four {k : ℕ} (hk : 2 ≤ k) (p : BraceletVertex k) :
    (braceletGraph k).degree p = 2 ∨ (braceletGraph k).degree p = 4 := by
  by_cases hp : ∃ j : Fin (3 * k + 1), p.1 = s(j, j + 2)
  · exact Or.inl (braceletGraph_degree_type1 hk hp)
  · exact Or.inr (braceletGraph_degree_type2 hk hp)

end Bracelet

end Papers.arxiv_2303_08190
