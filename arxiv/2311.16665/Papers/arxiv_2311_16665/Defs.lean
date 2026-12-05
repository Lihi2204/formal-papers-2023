module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriëlle Zwaneveld, "Recognizing Trees
   From Incomplete Decks", arXiv:2311.16665, https://arxiv.org/abs/2311.16665, DOI:
   https://doi.org/10.1002/jgt.23274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DeckReconstruction
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Definitions and Card Invariants for `arXiv:2311.16665`

This module defines the shared graph invariants, graph constructions, cycle-edge-set predicates,
and named open conjectures studied in Gabriëlle Zwaneveld, *"Recognizing Trees From Incomplete
Decks"*, `arXiv:2311.16665` (published in *Journal of Graph Theory*, 2025,
`https://doi.org/10.1002/jgt.23274`), formalized under standard Lean axioms.

In `main.tex` (e.g. lines 197–200, 250, 290–294, 540–548), the author measures the "length" (or
"size") of a path $P$ by its vertex count $|V(P)| = \ell(P) + 1$ (so a path on $L - 1$ cycle
vertices has vertex length $L - 1$ and edge count $L - 2$), while measuring a cycle $C$ by
$|V(C)| = \ell(C)$ and graph distance / diameter by edge count (`main.tex` lines 674–684). To make
both conventions completely transparent and unambiguous, we provide both `maxPathVerts` (maximum
number of vertices on a simple path, matching the paper's "path of length $k$" on $k \ge 1$
vertices) and `maxPathEdges` (maximum number of edges on a simple path, related by
`maxPathVerts G = maxPathEdges G + 1` on every nonempty graph).

## Main declarations

* `Papers.arxiv_2311_16665.leafCount`: number of leaves (`deg = 1` vertices, `\Lf(G)`).
* `Papers.arxiv_2311_16665.maxPathEdges`, `Papers.arxiv_2311_16665.maxPathVerts`: maximum edge
  count and maximum vertex count of a simple path in a finite graph `G`.
* `Papers.arxiv_2311_16665.maxCompSize`: maximum vertex cardinality of a connected component
  (`M_G`).
* `Papers.arxiv_2311_16665.starOf`: the star `S_1[G]` obtained by attaching one leaf to every
  vertex of `G`.
* `Papers.arxiv_2311_16665.starOfMinusLeaf`: `S_1[G]'`, obtained by deleting one attached leaf
  from `S_1[G]` (isomorphism-invariant when `G` is vertex-transitive).
* `Papers.arxiv_2311_16665.IsCycleEdgeSet`, `Papers.arxiv_2311_16665.HasAtLeastTwoCycles`:
  undirected cycle edge sets and the property of containing at least two distinct cycles.
* `Papers.arxiv_2311_16665.BowlerBrownFennerTreeConjecture`,
  `Papers.arxiv_2311_16665.GirthOverlapConjecture`,
  `Papers.arxiv_2311_16665.BipartiteOverlapConjecture`: open conjectures from Sections 1 and 7.

## Source correspondence

* `main.tex` (`arXiv:2311.16665`):
  * Lines 105–108 (Kelly–Ulam Reconstruction Conjecture): canonical
    `SimpleGraph.ReconstructionConjecture`.
  * Lines 126–128: `BowlerBrownFennerTreeConjecture`.
  * Lines 184–186: `IsCycleEdgeSet`, `HasAtLeastTwoCycles`.
  * Lines 199–200 (every card of `G` contains a path on `L - 1` vertices / `L - 2` edges):
    `cycle_length_sub_one_le_maxPathVerts_deleteVertex`,
    `cycle_length_sub_two_le_maxPathEdges_deleteVertex`.
  * Line 211 (`\Lf(X)`): `leafCount`.
  * Lines 364–367 (`S_1[G]` and `S_1[G]'`): `starOf`, `starOfMinusLeaf`,
    `starOfMinusLeaf_iso_of_isVertexTransitive`.
  * Line 409 (`\kappa_G`, `M_G`): `Nat.card G.ConnectedComponent`, `maxCompSize`.
  * Lines 710–716 (Discussion conjectures): `GirthOverlapConjecture`,
    `BipartiteOverlapConjecture`.

## Formalization notes

See `Papers/arxiv_2311_16665/README.md` (`## Formalization Notes`) for minor arithmetic and
exposition notes verified during formalization.
-/

public section

namespace Papers.arxiv_2311_16665

open SimpleGraph

/-! ### 1. Leaf Count (`\Lf(G)`) -/

/-- The number of leaves (vertices of degree `1`) in a finite simple graph `G`, denoted `\Lf(G)`
in the paper. -/
noncomputable def leafCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V ↦ G.degree v = 1).card

theorem leafCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    leafCount G = (Finset.univ.filter fun v : V ↦ G.degree v = 1).card := by
  unfold leafCount
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  congr!

/-- Graph isomorphisms preserve `leafCount`. -/
theorem leafCount_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    leafCount G = leafCount H := by
  classical
  unfold leafCount
  refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hdeg := e.degree_eq v
    omega
  · intro v₁ _ v₂ _ h
    exact e.injective h
  · intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hdeg := e.symm.degree_eq w
    omega

/-! ### 2. Maximum Simple Path Length (Edges and Vertices) -/

/-- The set of edge lengths of all simple paths in `G`. -/
def pathEdgeLengths {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {k : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = k}

@[simp, grind =]
theorem mem_pathEdgeLengths_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    k ∈ pathEdgeLengths G ↔ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = k := Iff.rfl

theorem pathEdgeLengths_bddAbove {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove (pathEdgeLengths G) := by
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨u, v, p, hp, rfl⟩
  have hlen := hp.length_lt
  omega

/-- Maximum number of edges in a simple path of `G` (`0` when `V` is empty). -/
noncomputable def maxPathEdges {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup (pathEdgeLengths G)

theorem maxPathEdges_def {V : Type*} (G : SimpleGraph V) :
    maxPathEdges G = sSup (pathEdgeLengths G) := by
  rfl

/-- Maximum number of vertices in a simple path of `G` (`0` when `V` is empty; `maxPathEdges G + 1`
when `V` is nonempty). Matches the paper's vertex-count convention for path length. -/
noncomputable def maxPathVerts {V : Type*} (G : SimpleGraph V) : ℕ := by
  classical
  exact if Nonempty V then maxPathEdges G + 1 else 0

theorem maxPathVerts_def {V : Type*} (G : SimpleGraph V) :
    maxPathVerts G = @ite _ (Nonempty V) (Classical.dec _) (maxPathEdges G + 1) 0 := by
  rfl

@[simp]
theorem maxPathVerts_eq_add_one {V : Type*} [hV : Nonempty V] (G : SimpleGraph V) :
    maxPathVerts G = maxPathEdges G + 1 := by
  classical
  rw [maxPathVerts_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hV).elim

theorem length_le_maxPathEdges_of_isPath {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.length ≤ maxPathEdges G :=
  le_csSup (pathEdgeLengths_bddAbove G) ⟨u, v, p, hp, rfl⟩

theorem support_length_le_maxPathVerts_of_isPath {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.support.length ≤ maxPathVerts G := by
  have : Nonempty V := ⟨u⟩
  rw [maxPathVerts_eq_add_one, Walk.length_support]
  exact Nat.add_le_add_right (length_le_maxPathEdges_of_isPath hp) 1

theorem exists_isPath_length_eq_maxPathEdges {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = maxPathEdges G := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hne : (pathEdgeLengths G).Nonempty := ⟨0, u₀, u₀, Walk.nil, Walk.IsPath.nil, rfl⟩
  exact Nat.sSup_mem hne (pathEdgeLengths_bddAbove G)

theorem maxPathEdges_le_iff {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} {B : ℕ} :
    maxPathEdges G ≤ B ↔ ∀ (u v : V) (p : G.Walk u v), p.IsPath → p.length ≤ B := by
  constructor
  · intro h u v p hp
    exact (length_le_maxPathEdges_of_isPath hp).trans h
  · intro h
    obtain ⟨u, v, p, hp, hlen⟩ := exists_isPath_length_eq_maxPathEdges G
    rw [← hlen]
    exact h u v p hp

theorem maxPathEdges_lt_card {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    maxPathEdges G < Fintype.card V := by
  obtain ⟨u, v, p, hp, hlen⟩ := exists_isPath_length_eq_maxPathEdges G
  rw [← hlen]
  exact hp.length_lt

theorem maxPathVerts_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxPathVerts G ≤ Fintype.card V := by
  classical
  by_cases hV : Nonempty V
  · rw [maxPathVerts_eq_add_one]
    exact maxPathEdges_lt_card G
  · rw [maxPathVerts_def, ite_eq_right_iff.mpr fun h ↦ (hV h).elim]
    exact Nat.zero_le _

/-- Graph embeddings are monotone with respect to `maxPathEdges`. -/
theorem maxPathEdges_le_of_embedding {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    maxPathEdges G ≤ maxPathEdges H := by
  by_cases hV : Nonempty V
  · rw [maxPathEdges_le_iff]
    intro u v p hp
    have hfp : (p.map f.toHom).IsPath := hp.map f.injective
    simpa using length_le_maxPathEdges_of_isPath hfp
  · rw [not_nonempty_iff] at hV
    have hemp : pathEdgeLengths G = ∅ := by
      ext k
      simp only [mem_pathEdgeLengths_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, -⟩
      exact hV.false u
    simp [maxPathEdges, hemp]

/-- Graph embeddings are monotone with respect to `maxPathVerts`. -/
theorem maxPathVerts_le_of_embedding {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    maxPathVerts G ≤ maxPathVerts H := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨u⟩ := hV
    have : Nonempty V := ⟨u⟩
    have : Nonempty W := ⟨f u⟩
    rw [maxPathVerts_eq_add_one G, maxPathVerts_eq_add_one H]
    exact Nat.add_le_add_right (maxPathEdges_le_of_embedding f) 1
  · rw [maxPathVerts_def, ite_eq_right_iff.mpr fun h ↦ (hV h).elim]
    exact Nat.zero_le _

/-- Graph isomorphisms preserve `maxPathEdges`. -/
theorem maxPathEdges_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxPathEdges G = maxPathEdges H :=
  le_antisymm (maxPathEdges_le_of_embedding e.toEmbedding)
    (maxPathEdges_le_of_embedding e.symm.toEmbedding)

/-- Graph isomorphisms preserve `maxPathVerts`. -/
theorem maxPathVerts_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxPathVerts G = maxPathVerts H :=
  le_antisymm (maxPathVerts_le_of_embedding e.toEmbedding)
    (maxPathVerts_le_of_embedding e.symm.toEmbedding)

/-- Canonical embedding of `G.deleteVertex w` into `G`. -/
def deleteVertexEmbedding {V : Type*} (G : SimpleGraph V) (w : V) :
    G.deleteVertex w ↪g G where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

@[simp]
theorem deleteVertexEmbedding_apply {V : Type*} (G : SimpleGraph V) (w : V)
    (x : {v : V // v ≠ w}) :
    deleteVertexEmbedding G w x = x.1 := by
  rfl

theorem maxPathEdges_deleteVertex_le {V : Type*} [Finite V] (G : SimpleGraph V) (w : V) :
    maxPathEdges (G.deleteVertex w) ≤ maxPathEdges G :=
  maxPathEdges_le_of_embedding (deleteVertexEmbedding G w)

theorem maxPathVerts_deleteVertex_le {V : Type*} [Finite V] (G : SimpleGraph V) (w : V) :
    maxPathVerts (G.deleteVertex w) ≤ maxPathVerts G :=
  maxPathVerts_le_of_embedding (deleteVertexEmbedding G w)

/-- Lift a walk avoiding `w` to `G.deleteVertex w` with the same length. -/
def liftWalkDeleteVertex {V : Type*} {G : SimpleGraph V} {w u v : V} :
    ∀ (p : G.Walk u v) (hu : u ≠ w) (hv : v ≠ w), w ∉ p.support →
      (G.deleteVertex w).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | .nil, _, _, _ => .nil
  | @Walk.cons _ _ x y _ hadj q, hx, hv, hp =>
    have hy : y ≠ w := fun h ↦ hp (List.mem_cons_of_mem _ (h ▸ q.start_mem_support))
    have hq : w ∉ q.support := fun h ↦ hp (List.mem_cons_of_mem _ h)
    have hadj' : (G.deleteVertex w).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
    .cons hadj' (liftWalkDeleteVertex q hy hv hq)

@[simp]
theorem liftWalkDeleteVertex_length {V : Type*} {G : SimpleGraph V} {w u v : V} :
    ∀ (p : G.Walk u v) (hu : u ≠ w) (hv : v ≠ w) (hp : w ∉ p.support),
      (liftWalkDeleteVertex p hu hv hp).length = p.length
  | .nil, _, _, _ => rfl
  | @Walk.cons _ _ _ _ _ _ q, _, hv, hp =>
    congrArg (· + 1) (liftWalkDeleteVertex_length q
      (fun h ↦ hp (List.mem_cons_of_mem _ (by subst h; exact q.start_mem_support))) hv
      (fun h ↦ hp (List.mem_cons_of_mem _ h)))

theorem liftWalkDeleteVertex_support_map {V : Type*} {G : SimpleGraph V} {w u v : V} :
    ∀ (p : G.Walk u v) (hu : u ≠ w) (hv : v ≠ w) (hp : w ∉ p.support),
      (liftWalkDeleteVertex p hu hv hp).support.map Subtype.val = p.support
  | .nil, _, _, _ => rfl
  | @Walk.cons _ _ x _ _ _ q, _, hv, hp =>
    congrArg (x :: ·) (liftWalkDeleteVertex_support_map q
      (fun h ↦ hp (List.mem_cons_of_mem _ (by subst h; exact q.start_mem_support))) hv
      (fun h ↦ hp (List.mem_cons_of_mem _ h)))

theorem liftWalkDeleteVertex_isPath {V : Type*} {G : SimpleGraph V} {w u v : V}
    {p : G.Walk u v} (hp_path : p.IsPath) (hu : u ≠ w) (hv : v ≠ w) (hp : w ∉ p.support) :
    (liftWalkDeleteVertex p hu hv hp).IsPath := by
  rw [Walk.isPath_def]
  have hnd : ((liftWalkDeleteVertex p hu hv hp).support.map Subtype.val).Nodup := by
    rw [liftWalkDeleteVertex_support_map]
    exact hp_path.support_nodup
  exact List.Nodup.of_map Subtype.val hnd

private lemma isPath_dropLast_of_isCycle {V : Type*} {G : SimpleGraph V} {w a : V}
    (hadj : G.Adj w a) (p : G.Walk a w) (hc : (Walk.cons hadj p).IsCycle) :
    ∃ (b : V) (q : G.Walk a b), q.IsPath ∧ q.length + 1 = p.length ∧ w ∉ q.support := by
  have hp_path : p.IsPath := by
    rw [Walk.cons_isCycle_iff] at hc
    exact hc.1
  have hlen_c := hc.three_le_length
  cases hrev : p.reverse with
  | nil =>
    have hp0 : p.length = 0 := by
      have := congrArg Walk.length hrev
      simpa using this
    have hc1 : (Walk.cons hadj p).length = 1 := by simp [hp0]
    omega
  | @cons _ b _ hadj_wb r =>
    refine ⟨b, r.reverse, ?_, ?_, ?_⟩
    · have hrev_path : p.reverse.IsPath := hp_path.reverse
      rw [hrev] at hrev_path
      exact hrev_path.of_cons.reverse
    · have := congrArg Walk.length hrev
      simp only [Walk.length_reverse, Walk.length_cons] at this
      rw [Walk.length_reverse]
      omega
    · have hrev_path : p.reverse.IsPath := hp_path.reverse
      rw [hrev] at hrev_path
      have hnd := hrev_path.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      intro hw_mem
      exact hnd.1 (by simpa using hw_mem)

/-- Every cycle of length `L` in `G` leaves a simple path of `L - 2` edges (`L - 1` vertices) on
every vertex-deleted card `G.deleteVertex w`. -/
theorem cycle_length_sub_two_le_maxPathEdges_deleteVertex {V : Type*} [Finite V]
    {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle) (w : V) :
    c.length - 2 ≤ maxPathEdges (G.deleteVertex w) := by
  classical
  have h3 := hc.three_le_length
  by_cases hw : w ∈ c.support
  · let c' : G.Walk w w := c.rotate w hw
    have hc' : c'.IsCycle := hc.rotate hw
    have hlen' : c'.length = c.length := Walk.length_rotate c w hw
    cases h_cons : c' with
    | nil =>
      have : c'.length = 0 := by simp [h_cons]
      omega
    | @cons _ a _ hadj_wa p =>
      rw [h_cons] at hc'
      obtain ⟨b, q, hq_path, hq_len, hw_not⟩ := isPath_dropLast_of_isCycle hadj_wa p hc'
      have ha : a ≠ w := fun h ↦ hw_not (h ▸ q.start_mem_support)
      have hb : b ≠ w := fun h ↦ hw_not (h ▸ q.end_mem_support)
      have hlift := length_le_maxPathEdges_of_isPath
        (liftWalkDeleteVertex_isPath hq_path ha hb hw_not)
      rw [liftWalkDeleteVertex_length] at hlift
      have hclen : c.length = p.length + 1 := by
        rw [← hlen', h_cons]
        simp
      omega
  · cases h_cons : c with
    | nil =>
      have : c.length = 0 := by simp [h_cons]
      omega
    | @cons _ a _ hadj_ua p =>
      have hp_path : p.IsPath := by
        rw [h_cons, Walk.cons_isCycle_iff] at hc
        exact hc.1
      have hw_not_p : w ∉ p.support := fun hwp ↦
        hw (by rw [h_cons, Walk.support_cons]; exact List.mem_cons_of_mem _ hwp)
      have ha : a ≠ w := fun h ↦ hw_not_p (h ▸ p.start_mem_support)
      have hu : u ≠ w := fun h ↦ hw_not_p (h ▸ p.end_mem_support)
      have hlift := length_le_maxPathEdges_of_isPath
        (liftWalkDeleteVertex_isPath hp_path ha hu hw_not_p)
      rw [liftWalkDeleteVertex_length] at hlift
      rw [Walk.length_cons]
      omega

/-- Every vertex-deleted card `G.deleteVertex w` of a finite graph `G` containing a cycle of length
`L` has `maxPathVerts (G.deleteVertex w) ≥ L - 1`. -/
theorem cycle_length_sub_one_le_maxPathVerts_deleteVertex {V : Type*} [Finite V]
    {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle) (w : V) :
    c.length - 1 ≤ maxPathVerts (G.deleteVertex w) := by
  classical
  have := Fintype.ofFinite V
  have h3 := hc.three_le_length
  have hcard : 3 ≤ Fintype.card V := by
    have hsub : c.support.tail.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hc.support_nodup] at hsub
    simp only [List.length_tail, Walk.length_support, add_tsub_cancel_right] at hsub
    omega
  have : Nonempty {x : V // x ≠ w} := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_subtype_compl]
    simp
    omega
  rw [maxPathVerts_eq_add_one]
  have h := cycle_length_sub_two_le_maxPathEdges_deleteVertex hc w
  omega

/-! ### 3. Maximum Connected Component Size (`M_G`) -/

/-- The set of vertex cardinalities of connected components of `G`. -/
noncomputable def compSizes {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  Set.range (fun c : G.ConnectedComponent ↦ c.supp.ncard)

theorem compSizes_bddAbove {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove (compSizes G) := by
  classical
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨c, rfl⟩
  dsimp only
  have hle := Finset.card_le_univ c.supp.toFinset
  rw [← Set.ncard_coe_finset c.supp.toFinset] at hle
  simpa using hle

/-- The maximum vertex cardinality of a connected component of `G` (`0` when `V` is empty). -/
noncomputable def maxCompSize {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup (compSizes G)

theorem maxCompSize_def {V : Type*} (G : SimpleGraph V) :
    maxCompSize G = sSup (compSizes G) := by
  rfl

/-- Every connected component of a finite graph `G` has vertex cardinality at most
`maxCompSize G`. -/
theorem ncard_le_maxCompSize {V : Type*} [Finite V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) :
    c.supp.ncard ≤ maxCompSize G :=
  le_csSup (compSizes_bddAbove G) ⟨c, rfl⟩

/-- Every nonempty finite graph `G` has a connected component attaining `maxCompSize G`. -/
theorem exists_comp_ncard_eq_maxCompSize {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ c : G.ConnectedComponent, c.supp.ncard = maxCompSize G := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hne : (compSizes G).Nonempty := ⟨_, G.connectedComponentMk u₀, rfl⟩
  exact Nat.sSup_mem hne (compSizes_bddAbove G)

/-- Graph isomorphisms preserve `maxCompSize`. -/
theorem maxCompSize_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    maxCompSize G = maxCompSize H := by
  have heq : compSizes G = compSizes H := by
    ext k
    simp only [compSizes, Set.mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨e.connectedComponentEquiv c, ?_⟩
      rw [ConnectedComponent.ncard_supp, ConnectedComponent.ncard_supp]
      have h := Nat.card_congr (c.isoEquivSupp e)
      simpa [Nat.card_coe_set_eq] using h.symm
    · rintro ⟨c, rfl⟩
      refine ⟨e.symm.connectedComponentEquiv c, ?_⟩
      rw [ConnectedComponent.ncard_supp, ConnectedComponent.ncard_supp]
      have h := Nat.card_congr (c.isoEquivSupp e.symm)
      simpa [Nat.card_coe_set_eq] using h.symm
  simp [maxCompSize, heq]

/-- For a connected finite graph `G`, `maxCompSize G` equals `Fintype.card V`. -/
theorem maxCompSize_eq_card_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    maxCompSize G = Fintype.card V := by
  have : Nonempty V := hG.nonempty
  obtain ⟨c, hc⟩ := exists_comp_ncard_eq_maxCompSize G
  have hsupp : c.supp = Set.univ := by
    obtain ⟨u, hu⟩ := c.nonempty_supp
    ext x
    simp only [Set.mem_univ, iff_true]
    rw [ConnectedComponent.mem_supp_iff] at hu ⊢
    exact (ConnectedComponent.eq.mpr (hG.preconnected x u)).trans hu
  rw [← hc, hsupp, Set.ncard_univ, Nat.card_eq_fintype_card]

/-! ### 4. Cycle Edge Sets and Multi-Cycle Graphs -/

/-- A subset `E ⊆ G.edgeSet` is the edge set of a simple cycle in `G`. -/
def IsCycleEdgeSet {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ {e | e ∈ c.edges} = E

theorem isCycleEdgeSet_def {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) :
    IsCycleEdgeSet G E = ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ {e | e ∈ c.edges} = E := by
  rfl

@[simp, grind =]
theorem isCycleEdgeSet_iff {V : Type*} {G : SimpleGraph V} {E : Set (Sym2 V)} :
    IsCycleEdgeSet G E ↔ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ {e | e ∈ c.edges} = E := by
  rfl

/-- A graph `G` contains at least two distinct cycles if it admits two distinct cycle edge sets. -/
def HasAtLeastTwoCycles {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ E₁ E₂ : Set (Sym2 V), E₁ ≠ E₂ ∧ IsCycleEdgeSet G E₁ ∧ IsCycleEdgeSet G E₂

theorem hasAtLeastTwoCycles_def {V : Type*} (G : SimpleGraph V) :
    HasAtLeastTwoCycles G =
      ∃ E₁ E₂ : Set (Sym2 V), E₁ ≠ E₂ ∧ IsCycleEdgeSet G E₁ ∧ IsCycleEdgeSet G E₂ := by
  rfl

@[simp, grind =]
theorem hasAtLeastTwoCycles_iff {V : Type*} {G : SimpleGraph V} :
    HasAtLeastTwoCycles G ↔
      ∃ E₁ E₂ : Set (Sym2 V), E₁ ≠ E₂ ∧ IsCycleEdgeSet G E₁ ∧ IsCycleEdgeSet G E₂ := by
  rfl

/-- The number of distinct vertices in the support of a simple cycle equals its length. -/
theorem support_toFinset_card_of_isCycle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.support.toFinset.card = c.length := by
  have heq : c.support.toFinset = c.support.tail.toFinset := Finset.ext fun x ↦ by
    simp only [List.mem_toFinset]
    exact ⟨fun hx ↦ (List.mem_cons.mp (c.cons_tail_support ▸ hx)).elim
      (fun h ↦ by subst h; exact c.end_mem_tail_support hc.not_nil) id, List.mem_of_mem_tail⟩
  rw [heq, List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support]
  omega

/-! ### 5. Star of a Graph (`S_1[G]` and `S_1[G]'`, `main.tex:364-367`) -/

/-- The *star* `S_1[G]` of a graph `G`, obtained by attaching one extra leaf (`Sum.inr v`) to each
vertex (`Sum.inl v`) of `G`. -/
def starOf {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj a b :=
    match a, b with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr v => u = v
    | .inr u, .inl v => u = v
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h⟩
  loopless := ⟨by rintro (u | u) h <;> simp_all⟩

@[simp]
theorem starOf_adj_inl_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    (starOf G).Adj (.inl u) (.inl v) ↔ G.Adj u v := by
  rfl

@[simp]
theorem starOf_adj_inl_inr {V : Type*} (G : SimpleGraph V) (u v : V) :
    (starOf G).Adj (.inl u) (.inr v) ↔ u = v := by
  rfl

@[simp]
theorem starOf_adj_inr_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    (starOf G).Adj (.inr u) (.inl v) ↔ u = v := by
  rfl

@[simp]
theorem starOf_adj_inr_inr {V : Type*} (G : SimpleGraph V) (u v : V) :
    ¬ (starOf G).Adj (.inr u) (.inr v) := by
  exact id

/-- An isomorphism `φ : G ≃g H` lifts to an isomorphism `starOf G ≃g starOf H`. -/
def starOfCongr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    starOf G ≃g starOf H where
  toEquiv := Equiv.sumCongr φ.toEquiv φ.toEquiv
  map_rel_iff' {a b} := by
    cases a <;> cases b <;> simp [φ.map_adj_iff, φ.injective.eq_iff]

/-- The graph `S_1[G]'` at leaf `v₀`, obtained by deleting the attached leaf `Sum.inr v₀` from
`starOf G`. When `G` is vertex-transitive, `starOfMinusLeaf G v₀` is independent of `v₀` up to
graph isomorphism (`starOfMinusLeaf_iso_of_isVertexTransitive`). -/
def starOfMinusLeaf {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    SimpleGraph {x : V ⊕ V // x ≠ .inr v₀} :=
  (starOf G).deleteVertex (.inr v₀)

theorem starOfMinusLeaf_def {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    starOfMinusLeaf G v₀ = (starOf G).deleteVertex (.inr v₀) := by
  rfl

/-- Well-definedness of `starOfMinusLeaf G` up to isomorphism when `G` is vertex-transitive. -/
theorem starOfMinusLeaf_iso_of_isVertexTransitive {V : Type*} {G : SimpleGraph V}
    (hvt : ∀ a b : V, ∃ φ : G ≃g G, φ a = b) (u v : V) :
    Nonempty (starOfMinusLeaf G u ≃g starOfMinusLeaf G v) := by
  obtain ⟨φ, hφ⟩ := hvt u v
  let Ψ : starOf G ≃g starOf G := starOfCongr φ
  have hΨ : Ψ (.inr u) = .inr v := by simp [Ψ, starOfCongr, hφ]
  have e₀ : (starOf G).deleteVertex (.inr u) ≃g (starOf G).deleteVertex (Ψ (.inr u)) :=
    Ψ.deleteVertex (.inr u)
  rw [hΨ] at e₀
  exact ⟨e₀⟩

/-! ### 6. Open Conjectures Stated in Sections 1 and 7 -/

/-- **Bowler–Brown–Fenner Tree Recognition Conjecture** (Bowler, Brown, and Fenner, 2010): for all
`n ≥ 44`, whether an `n`-vertex graph is a tree is recognizable from any `⌊n / 2⌋ + 2` of its
cards. -/
def BowlerBrownFennerTreeConjecture : Prop :=
  ∀ n : ℕ, 44 ≤ n →
    IsRecognizableFromCards.{0} (fun {V} [Fintype V] (G : SimpleGraph V) ↦ G.IsTree) n (n / 2 + 2)

theorem bowlerBrownFennerTreeConjecture_def :
    BowlerBrownFennerTreeConjecture =
      (∀ n : ℕ, 44 ≤ n →
        IsRecognizableFromCards.{0} (fun {V} [Fintype V] (G : SimpleGraph V) ↦ G.IsTree) n
          (n / 2 + 2)) := by
  rfl

@[simp, grind =]
theorem bowlerBrownFennerTreeConjecture_iff :
    BowlerBrownFennerTreeConjecture ↔
      ∀ n : ℕ, 44 ≤ n →
        IsRecognizableFromCards.{0} (fun {V} [Fintype V] (G : SimpleGraph V) ↦ G.IsTree) n
          (n / 2 + 2) := by
  rfl

/-- **Girth Card-Overlap Conjecture**: for sufficiently large `n`, any two `n`-vertex graphs with
different extended girths (`egirth`, where forests have `egirth = ⊤`) have at most `⌊n / 2⌋ + 1`
common cards. -/
def GirthOverlapConjecture : Prop :=
  ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (G H : SimpleGraph (Fin n)),
    G.egirth ≠ H.egirth → ¬ G.HasCommonCards H (n / 2 + 2)

theorem girthOverlapConjecture_def :
    GirthOverlapConjecture =
      (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (G H : SimpleGraph (Fin n)),
        G.egirth ≠ H.egirth → ¬ G.HasCommonCards H (n / 2 + 2)) := by
  rfl

@[simp, grind =]
theorem girthOverlapConjecture_iff :
    GirthOverlapConjecture ↔
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (G H : SimpleGraph (Fin n)),
        G.egirth ≠ H.egirth → ¬ G.HasCommonCards H (n / 2 + 2) := by
  rfl

/-- **Bipartiteness Card-Overlap Conjecture**: for sufficiently large `n`, any `n`-vertex bipartite
graph and `n`-vertex non-bipartite graph have at most `⌊n / 2⌋ + 1` common cards. -/
def BipartiteOverlapConjecture : Prop :=
  ∃ N₀ : ℕ, ∀ n ≥ N₀,
    IsRecognizableFromCards.{0} (fun {V} [Fintype V] (G : SimpleGraph V) ↦ G.IsBipartite) n
      (n / 2 + 2)

theorem bipartiteOverlapConjecture_def :
    BipartiteOverlapConjecture =
      (∃ N₀ : ℕ, ∀ n ≥ N₀,
        IsRecognizableFromCards.{0} (fun {V} [Fintype V] (G : SimpleGraph V) ↦ G.IsBipartite) n
          (n / 2 + 2)) := by
  rfl

@[simp, grind =]
theorem bipartiteOverlapConjecture_iff :
    BipartiteOverlapConjecture ↔
      ∃ N₀ : ℕ, ∀ n ≥ N₀,
        IsRecognizableFromCards.{0} (fun {V} [Fintype V] (G : SimpleGraph V) ↦ G.IsBipartite) n
          (n / 2 + 2) := by
  rfl

end Papers.arxiv_2311_16665
