module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert E. Kooij, Massimo A. Achterberg,
   "Minimizing the effective graph resistance by adding links is NP-hard", arXiv:2302.12628v1,
   https://arxiv.org/abs/2302.12628v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_2302_12628.TripartiteCharacterization

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Copy Constructions and Lemma 3

This module formalizes:
1. Edge augmentation `augmentGraph G B` (adding a finite set `B ⊆ Gᶜ.edgeFinset` of edges to `G`).
2. The literal **Construction** (Mosk-Aoyama 2008; `arXiv:2302.12628v1`, p. 3) forming three
   disjoint copies `threeDisjointCopies G` of a graph `G`, together with
   **Lemma 3**: `threeDisjointCopies G` can be augmented by at most
   `k = 3n² - 3m` edges to a graph isomorphic to `K_{n,n,n}` iff `G` is 3-colorable, and the
   witness `not_connected_threeDisjointCopies` showing that `threeDisjointCopies G` is never
   connected for nonempty `G`.
3. A connected variant (`connectedLift G` and `connectedThreeCopies G`) that connects `G` via
   subdivided edges to a hub vertex and joins the three copies of the hub into a triangle,
   producing a **connected** simple graph on `3(2n + 2)` vertices that satisfies the exact
   3-colorability equivalence needed for literal connected-input Problem 1.

## Main definitions

* `Papers.arxiv_2302_12628.augmentGraph`: graph obtained by adding edge set `B` to `G`.
* `Papers.arxiv_2302_12628.threeDisjointCopies`: three disjoint copies `G_0 ⊔ G_1 ⊔ G_2`.
* `Papers.arxiv_2302_12628.connectedLift`: connected 3-colorability-preserving lift `Ĝ` of `G`
  on `2n + 2` vertices.
* `Papers.arxiv_2302_12628.connectedThreeCopies`: connected three-copy graph `G''` on
  `3(2n + 2)` vertices with a hub triangle joining the three copies.

## Main results

* `Papers.arxiv_2302_12628.not_connected_threeDisjointCopies`: for any nonempty `V`,
  `threeDisjointCopies G` is disconnected.
* `Papers.arxiv_2302_12628.lemma_part1`: Lemma 3 of `arXiv:2302.12628v1`.
* `Papers.arxiv_2302_12628.exists_augment_resistance_threeDisjointCopies_iff`:
  combined Lemma 3 + Lemma 5 equivalence on `threeDisjointCopies G`.
* `Papers.arxiv_2302_12628.connected_connectedThreeCopies`: `connectedThreeCopies G` is always
  connected.
* `Papers.arxiv_2302_12628.exists_augment_resistance_connectedThreeCopies_iff`:
  combined equivalence on connected `connectedThreeCopies G`.
-/

public section

namespace Papers.arxiv_2302_12628

open Finset SimpleGraph

/-! ### Edge-Augmentation Operations -/

/-- The simple graph `(V, E ∪ B)` obtained by augmenting `G` with a finite edge set `B`. -/
def augmentGraph {V : Type*} (G : SimpleGraph V) (B : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (s(u, v) ∈ B ∧ u ≠ v)
  symm := ⟨fun _ _ h ↦
    h.imp (fun h' ↦ h'.symm) (fun ⟨h1, h2⟩ ↦ ⟨by rwa [Sym2.eq_swap], h2.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) (fun ⟨_, hne⟩ ↦ hne rfl)⟩

/-- Adjacency in `augmentGraph G B`. -/
theorem augmentGraph_adj {V : Type*} (G : SimpleGraph V) (B : Finset (Sym2 V)) (u v : V) :
    (augmentGraph G B).Adj u v ↔ G.Adj u v ∨ (s(u, v) ∈ B ∧ u ≠ v) :=
  Iff.rfl

instance instDecidableRelAugmentGraphAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset (Sym2 V)) : DecidableRel (augmentGraph G B).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u v ∨ (s(u, v) ∈ B ∧ u ≠ v)))

/-- `augmentGraph G B` agrees with `G ⊔ SimpleGraph.fromEdgeSet B`. -/
theorem augmentGraph_eq_sup {V : Type*} (G : SimpleGraph V) (B : Finset (Sym2 V)) :
    augmentGraph G B = G ⊔ SimpleGraph.fromEdgeSet (B : Set (Sym2 V)) := by
  ext u v
  simp only [augmentGraph_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]

/-- `G ≤ augmentGraph G B`. -/
theorem le_augmentGraph {V : Type*} (G : SimpleGraph V) (B : Finset (Sym2 V)) :
    G ≤ augmentGraph G B :=
  fun _ _ h ↦ Or.inl h

/-- Adding a set `B ⊆ Gᶜ.edgeFinset` of non-edges to `G` yields `G.edgeFinset ∪ B` with
cardinality `G.edgeFinset.card + B.card`. -/
theorem card_edgeFinset_augmentGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset (Sym2 V))
    (hB : B ⊆ Gᶜ.edgeFinset) :
    (augmentGraph G B).edgeFinset.card = G.edgeFinset.card + B.card := by
  have hdisj : Disjoint G.edgeFinset B := by
    rw [Finset.disjoint_right]
    intro e he
    have hmem := hB he
    rw [SimpleGraph.mem_edgeFinset] at hmem ⊢
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] at hmem ⊢
      exact hmem.2
  have hedge : (augmentGraph G B).edgeFinset = G.edgeFinset ∪ B := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union]
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, augmentGraph_adj]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · right
          refine ⟨h, ?_⟩
          have hmem := hB h
          rw [SimpleGraph.mem_edgeFinset] at hmem
          exact hmem.1
  rw [hedge, Finset.card_union_of_disjoint hdisj]

/-- Any supergraph `H ≥ G` is obtained by augmenting `G` with
`B = H.edgeFinset \ G.edgeFinset ⊆ Gᶜ.edgeFinset`. -/
theorem augmentGraph_sdiff_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (hle : G ≤ H) :
    H.edgeFinset \ G.edgeFinset ⊆ Gᶜ.edgeFinset ∧
      augmentGraph G (H.edgeFinset \ G.edgeFinset) = H := by
  constructor
  · intro e he
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at he
    rw [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] at he ⊢
      exact ⟨H.ne_of_adj he.1, he.2⟩
  · ext u v
    simp only [augmentGraph_adj, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet]
    constructor
    · rintro (h | ⟨⟨hH, _⟩, _⟩)
      · exact hle h
      · exact hH
    · intro hH
      by_cases hG : G.Adj u v
      · exact Or.inl hG
      · exact Or.inr ⟨⟨hH, hG⟩, H.ne_of_adj hH⟩

/-- Equality of simple graphs induces a graph isomorphism (allowing arbitrary `DecidableRel`
instances to be bridged cleanly). -/
private def isoOfEq {V : Type*} {G H : SimpleGraph V} (h : G = H) : G ≃g H where
  toEquiv := Equiv.refl V
  map_rel_iff' := fun {_ _} ↦ by rw [h]; rfl

/-! ### Equipartite Tripartition from Cyclic 3-Coloring -/

/-- Given a 3-coloring `c : W → Fin 3` of a finite graph `K` on `Fin 3 × W` whose coloring
`c̃ (i, v) = i + c v` is proper on `K`, there exists a supergraph `H ≥ K` isomorphic to
`K_{n,n,n}` (`n = Fintype.card W`). -/
private theorem exists_supergraph_iso_completeEquipartite_three {W : Type*} [Fintype W]
    (K : SimpleGraph (Fin 3 × W))
    (c : W → Fin 3) (hproper : ∀ u v : Fin 3 × W, K.Adj u v → u.1 + c u.2 ≠ v.1 + c v.2) :
    ∃ H : SimpleGraph (Fin 3 × W), K ≤ H ∧
      Nonempty (H ≃g SimpleGraph.completeEquipartiteGraph 3 (Fintype.card W)) := by
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let e : Fin 3 × W ≃ Fin 3 × Fin (Fintype.card W) :=
    { toFun := fun p ↦ (p.1 + c p.2, eW p.2)
      invFun := fun q ↦ (q.1 - c (eW.symm q.2), eW.symm q.2)
      left_inv := fun p ↦ by
        ext
        · simp only [Equiv.symm_apply_apply, add_sub_cancel_right]
        · exact eW.symm_apply_apply p.2
      right_inv := fun q ↦ by
        ext
        · simp only [sub_add_cancel]
        · exact congrArg Fin.val (eW.apply_symm_apply q.2) }
  let H : SimpleGraph (Fin 3 × W) :=
    (SimpleGraph.completeEquipartiteGraph 3 (Fintype.card W)).comap e
  refine ⟨H, fun {u v} huv ↦ ?_, ⟨{
    toEquiv := e
    map_rel_iff' := fun {_ _} ↦ Iff.rfl
  }⟩⟩
  simp only [H, SimpleGraph.comap_adj, e, Equiv.coe_fn_mk]
  exact hproper u v huv

/-! ### Paper's Literal Construction (`threeDisjointCopies`) and Lemma 3 -/

/-- The paper's literal **Construction** (Mosk-Aoyama 2008; `arXiv:2302.12628v1`, p. 3): three
disjoint copies `G_0, G_1, G_2` of a graph `G` on vertex type `Fin 3 × V`. -/
def threeDisjointCopies {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin 3 × V) where
  Adj u v := u.1 = v.1 ∧ G.Adj u.2 v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.2⟩

/-- Adjacency characterization for `threeDisjointCopies`. -/
theorem threeDisjointCopies_adj {V : Type*} (G : SimpleGraph V) (u v : Fin 3 × V) :
    (threeDisjointCopies G).Adj u v ↔ u.1 = v.1 ∧ G.Adj u.2 v.2 :=
  Iff.rfl

instance instDecidableRelThreeDisjointCopiesAdj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (threeDisjointCopies G).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 = v.1 ∧ G.Adj u.2 v.2))

/-- Vertex degrees in `threeDisjointCopies G` equal the corresponding degrees in `G`. -/
theorem degree_threeDisjointCopies {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 3 × V) :
    (threeDisjointCopies G).degree u = G.degree u.2 := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.degree]
  refine Finset.card_bij (fun w _ ↦ w.2) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw.2
  · intro a ha b hb hab
    rw [SimpleGraph.mem_neighborFinset] at ha hb
    exact Prod.ext (ha.1.symm.trans hb.1) hab
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact ⟨(u.1, w), (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨rfl, hw⟩, rfl⟩

/-- `threeDisjointCopies G` has `3m` edges when `G` has `m` edges. -/
theorem card_edgeFinset_threeDisjointCopies {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (threeDisjointCopies G).edgeFinset.card = 3 * G.edgeFinset.card := by
  have h1 := (threeDisjointCopies G).sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges
  simp_rw [degree_threeDisjointCopies] at h1
  rw [Fintype.sum_prod_type] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h2] at h1
  omega

/-- Witness for the connectedness discrepancy between Problem 1 (`main.tex:151-154`, requiring
connected input graphs) and Construction (`main.tex:170-172`): for any nonempty vertex type `V`,
`threeDisjointCopies G` is never connected. -/
theorem not_connected_threeDisjointCopies {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    ¬ (threeDisjointCopies G).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro hconn
  obtain ⟨p⟩ := hconn (0, v₀) (1, v₀)
  have hsame : ∀ {a b : Fin 3 × V}, (threeDisjointCopies G).Walk a b → a.1 = b.1 := by
    intro a b w
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact hadj.1.trans ih
  have h01 : (0 : Fin 3) = 1 := hsame p
  exact absurd h01 (by decide)

/-- **Lemma 3 (Mosk-Aoyama 2008; `arXiv:2302.12628v1`, p. 3)**:
For any finite simple graph `G` on `n` vertices and `m` edges with `k = 3n² - 3m`, there exists
an edge set `B ⊆ (E')ᶜ` of size `|B| ≤ k` such that `(V', E' ∪ B) ≅ K_{n,n,n}` if and only if
`G` is 3-colorable. -/
theorem lemma_part1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∃ B : Finset (Sym2 (Fin 3 × V)),
        B ⊆ (threeDisjointCopies G)ᶜ.edgeFinset ∧
        B.card ≤ 3 * (Fintype.card V) ^ 2 - 3 * G.edgeFinset.card ∧
        Nonempty (augmentGraph (threeDisjointCopies G) B ≃g
          SimpleGraph.completeEquipartiteGraph 3 (Fintype.card V))) ↔
      G.Colorable 3 := by
  classical
  constructor
  · rintro ⟨B, _, _, ⟨e⟩⟩
    have hKcol : (SimpleGraph.completeEquipartiteGraph 3 (Fintype.card V)).Colorable 3 :=
      SimpleGraph.completeEquipartiteGraph_colorable
    obtain ⟨c⟩ := hKcol
    let f : G →g augmentGraph (threeDisjointCopies G) B :=
      { toFun := fun v ↦ (0, v)
        map_rel' := fun {u v} huv ↦ Or.inl ⟨rfl, huv⟩ }
    exact ⟨c.comp (e.toHom.comp f)⟩
  · intro hcol
    obtain ⟨c⟩ := hcol
    obtain ⟨H, hle, ⟨e⟩⟩ := exists_supergraph_iso_completeEquipartite_three
      (threeDisjointCopies G) c fun u v huv ↦ by
        intro heq
        rw [huv.1] at heq
        exact c.valid huv.2 (add_left_cancel heq)
    obtain ⟨hsub, hsup⟩ := augmentGraph_sdiff_eq hle
    refine ⟨H.edgeFinset \ (threeDisjointCopies G).edgeFinset, hsub, ?_, ?_⟩
    · have hsubE : (threeDisjointCopies G).edgeFinset ⊆ H.edgeFinset :=
        SimpleGraph.edgeFinset_mono hle
      have hcardH : H.edgeFinset.card = 3 * (Fintype.card V) ^ 2 := by
        have h1 := H.sum_degrees_eq_twice_card_edges
        have hdeg : ∀ u : Fin 3 × V, H.degree u = 2 * Fintype.card V := fun u ↦ by
          rw [← e.degree_eq u, degree_completeEquipartiteGraph_three]
        simp_rw [hdeg] at h1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          smul_eq_mul] at h1
        have hring : 3 * Fintype.card V * (2 * Fintype.card V) =
            2 * (3 * (Fintype.card V) ^ 2) := by ring
        omega
      rw [Finset.card_sdiff_of_subset hsubE, hcardH, card_edgeFinset_threeDisjointCopies]
    · exact ⟨(isoOfEq hsup).trans e⟩

/-- Combined Lemma 3 + Lemma 5 equivalence on `threeDisjointCopies G` (for `n > 1`):
`G` is 3-colorable iff `threeDisjointCopies G` can be augmented by at most `3n² - 3m` edges
to a connected graph with effective graph resistance at most `(9n - 5) / 2`. -/
theorem exists_augment_resistance_threeDisjointCopies_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 < Fintype.card V) :
    (∃ B : Finset (Sym2 (Fin 3 × V)),
        B ⊆ (threeDisjointCopies G)ᶜ.edgeFinset ∧
        B.card ≤ 3 * (Fintype.card V) ^ 2 - 3 * G.edgeFinset.card ∧
        (augmentGraph (threeDisjointCopies G) B).Connected ∧
        effectiveGraphResistance (augmentGraph (threeDisjointCopies G) B) ≤
          (9 * (Fintype.card V : ℝ) - 5) / 2) ↔
      G.Colorable 3 := by
  have hm_le : 3 * G.edgeFinset.card ≤ 3 * (Fintype.card V) ^ 2 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hle : ∑ v : V, G.degree v ≤ Fintype.card V * Fintype.card V := by
      calc
        ∑ v : V, G.degree v ≤ ∑ _v : V, Fintype.card V :=
          Finset.sum_le_sum fun v _ ↦ (G.degree_lt_card_verts v).le
        _ = Fintype.card V * Fintype.card V := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    nlinarith
  rw [← lemma_part1 G]
  constructor
  · rintro ⟨B, hB, hcard, hconn, hres⟩
    refine ⟨B, hB, hcard, ?_⟩
    have hN : Fintype.card (Fin 3 × V) = 3 * Fintype.card V := by
      simp only [Fintype.card_prod, Fintype.card_fin]
    have hL : (augmentGraph (threeDisjointCopies G) B).edgeFinset.card ≤
        3 * (Fintype.card V) ^ 2 := by
      rw [card_edgeFinset_augmentGraph _ _ hB, card_edgeFinset_threeDisjointCopies]
      omega
    exact (lemma_main hn hconn hN hL).mp hres
  · rintro ⟨B, hB, hcard, ⟨e⟩⟩
    have hconn : (augmentGraph (threeDisjointCopies G) B).Connected := by
      have hKconn := connected_completeEquipartiteGraph_three (n := Fintype.card V) (by omega)
      exact e.symm.connected_iff.mp hKconn
    refine ⟨B, hB, hcard, hconn, ?_⟩
    rw [effectiveGraphResistance_iso e,
      effectiveGraphResistance_completeEquipartiteGraph_three (by omega)]

/-! ### Connected Repair Construction (`connectedLift` & `connectedThreeCopies`) -/

/-- Vertex type for the connected 3-colorability-preserving lift of a graph on `V`:
`inl false` is the hub `z₀`, `inl true` is an attached leaf `z₁`, `inr (inl v)` is the copy of
`v ∈ V`, and `inr (inr v)` is the subdivision vertex `w_v` joining `z₀` to `v`. -/
abbrev ConnectedLiftVert (V : Type*) : Type _ := Bool ⊕ V ⊕ V

/-- Connected 3-colorability-preserving lift `Ĝ` of any simple graph `G` on `V`.
It has `2|V| + 2 ≥ 2` vertices, is always connected, and is 3-colorable iff `G` is 3-colorable. -/
def connectedLift {V : Type*} (G : SimpleGraph V) : SimpleGraph (ConnectedLiftVert V) where
  Adj x y :=
    match x, y with
    | Sum.inl false, Sum.inl true => True
    | Sum.inl true, Sum.inl false => True
    | Sum.inl false, Sum.inr (Sum.inr _) => True
    | Sum.inr (Sum.inr _), Sum.inl false => True
    | Sum.inr (Sum.inl u), Sum.inr (Sum.inr v) => u = v
    | Sum.inr (Sum.inr u), Sum.inr (Sum.inl v) => u = v
    | Sum.inr (Sum.inl u), Sum.inr (Sum.inl v) => G.Adj u v
    | _, _ => False
  symm := ⟨by
    rintro (a | (u | u)) (b | (v | v)) h
    · cases a <;> cases b <;> exact h
    · cases a <;> exact h
    · cases a <;> exact h
    · cases b <;> exact h
    · exact h.symm
    · exact h.symm
    · cases b <;> exact h
    · exact h.symm
    · exact h⟩
  loopless := ⟨by
    rintro (a | (u | u)) h
    · cases a <;> exact h
    · exact G.loopless.irrefl u h
    · exact h⟩

/-- Adjacency characterization for `connectedLift`. -/
theorem connectedLift_adj {V : Type*} (G : SimpleGraph V) (x y : ConnectedLiftVert V) :
    (connectedLift G).Adj x y ↔
      match x, y with
      | Sum.inl false, Sum.inl true => True
      | Sum.inl true, Sum.inl false => True
      | Sum.inl false, Sum.inr (Sum.inr _) => True
      | Sum.inr (Sum.inr _), Sum.inl false => True
      | Sum.inr (Sum.inl u), Sum.inr (Sum.inr v) => u = v
      | Sum.inr (Sum.inr u), Sum.inr (Sum.inl v) => u = v
      | Sum.inr (Sum.inl u), Sum.inr (Sum.inl v) => G.Adj u v
      | _, _ => False :=
  Iff.rfl

instance instDecidableRelConnectedLiftAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (connectedLift G).Adj := by
  intro x y
  rcases x with a | (u | u) <;> rcases y with b | (v | v)
  · cases a <;> cases b
    · exact inferInstanceAs (Decidable False)
    · exact inferInstanceAs (Decidable True)
    · exact inferInstanceAs (Decidable True)
    · exact inferInstanceAs (Decidable False)
  · cases a <;> exact inferInstanceAs (Decidable False)
  · cases a
    · exact inferInstanceAs (Decidable True)
    · exact inferInstanceAs (Decidable False)
  · cases b <;> exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable (G.Adj u v))
  · exact inferInstanceAs (Decidable (u = v))
  · cases b
    · exact inferInstanceAs (Decidable True)
    · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable (u = v))
  · exact inferInstanceAs (Decidable False)

/-- `connectedLift G` has `2|V| + 2` vertices. -/
theorem card_connectedLiftVert (V : Type*) [Fintype V] :
    Fintype.card (ConnectedLiftVert V) = 2 * Fintype.card V + 2 := by
  simp only [ConnectedLiftVert, Fintype.card_sum, Fintype.card_bool]
  omega

/-- `connectedLift G` is always connected (every vertex is at distance at most 2 from `inl false`).
-/
theorem connected_connectedLift {V : Type*} (G : SimpleGraph V) :
    (connectedLift G).Connected := by
  have hne : Nonempty (ConnectedLiftVert V) := ⟨Sum.inl false⟩
  have hreach0 : ∀ x : ConnectedLiftVert V, (connectedLift G).Reachable x (Sum.inl false) := by
    rintro (a | (u | u))
    · cases a
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable
          (by trivial : (connectedLift G).Adj (Sum.inl true) (Sum.inl false))
    · have h1 : (connectedLift G).Adj (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inr u)) := rfl
      have h2 : (connectedLift G).Adj (Sum.inr (Sum.inr u)) (Sum.inl false) := trivial
      exact h1.reachable.trans h2.reachable
    · exact SimpleGraph.Adj.reachable
        (by trivial : (connectedLift G).Adj (Sum.inr (Sum.inr u)) (Sum.inl false))
  exact ⟨fun x y ↦ (hreach0 x).trans (hreach0 y).symm⟩

/-- `connectedLift G` is 3-colorable if and only if `G` is 3-colorable. -/
theorem colorable_connectedLift_iff {V : Type*} (G : SimpleGraph V) :
    (connectedLift G).Colorable 3 ↔ G.Colorable 3 := by
  constructor
  · rintro ⟨c⟩
    let f : G →g connectedLift G :=
      { toFun := fun v ↦ Sum.inr (Sum.inl v)
        map_rel' := fun {_ _} h ↦ h }
    exact ⟨c.comp f⟩
  · rintro ⟨c⟩
    let col : ConnectedLiftVert V → Fin 3 := fun x ↦
      match x with
      | Sum.inl false => 0
      | Sum.inl true => 1
      | Sum.inr (Sum.inl v) => c v
      | Sum.inr (Sum.inr v) => if c v = 1 then 2 else 1
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    rintro (a | (u | u)) (b | (v | v)) h
    · cases a <;> cases b
      · exact h.elim
      · exact (by decide : (0 : Fin 3) ≠ 1)
      · exact (by decide : (1 : Fin 3) ≠ 0)
      · exact h.elim
    · cases a <;> exact h.elim
    · cases a
      · dsimp only [col]; split_ifs <;> decide
      · exact h.elim
    · cases b <;> exact h.elim
    · exact c.valid h
    · subst h
      dsimp only [col]
      split_ifs with hc
      · rw [hc]; decide
      · exact hc
    · cases b
      · dsimp only [col]; split_ifs <;> decide
      · exact h.elim
    · subst h
      dsimp only [col]
      split_ifs with hc
      · rw [hc]; decide
      · exact Ne.symm hc
    · exact h.elim

/-- Connected three-copy graph `G''` for the connected-input Problem 1 reduction: three copies of
`connectedLift G` whose hub vertices `(0, inl false), (1, inl false), (2, inl false)` are connected
by a triangle. -/
def connectedThreeCopies {V : Type*} (G : SimpleGraph V) :
    SimpleGraph (Fin 3 × ConnectedLiftVert V) where
  Adj x y :=
    (x.1 = y.1 ∧ (connectedLift G).Adj x.2 y.2) ∨
      (x.1 ≠ y.1 ∧ x.2 = Sum.inl false ∧ y.2 = Sum.inl false)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨h1, _, _⟩
    · exact (connectedLift G).loopless.irrefl _ h2
    · exact h1 rfl⟩

/-- Adjacency characterization for `connectedThreeCopies`. -/
theorem connectedThreeCopies_adj {V : Type*} (G : SimpleGraph V)
    (x y : Fin 3 × ConnectedLiftVert V) :
    (connectedThreeCopies G).Adj x y ↔
      (x.1 = y.1 ∧ (connectedLift G).Adj x.2 y.2) ∨
        (x.1 ≠ y.1 ∧ x.2 = Sum.inl false ∧ y.2 = Sum.inl false) :=
  Iff.rfl

instance instDecidableRelConnectedThreeCopiesAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (connectedThreeCopies G).Adj :=
  fun x y ↦ inferInstanceAs (Decidable
    ((x.1 = y.1 ∧ (connectedLift G).Adj x.2 y.2) ∨
      (x.1 ≠ y.1 ∧ x.2 = Sum.inl false ∧ y.2 = Sum.inl false)))

/-- `connectedThreeCopies G` is always connected. -/
theorem connected_connectedThreeCopies {V : Type*} (G : SimpleGraph V) :
    (connectedThreeCopies G).Connected := by
  have hne : Nonempty (Fin 3 × ConnectedLiftVert V) := ⟨(0, Sum.inl false)⟩
  have hcopy : ∀ (i : Fin 3) (x y : ConnectedLiftVert V),
      (connectedLift G).Reachable x y → (connectedThreeCopies G).Reachable (i, x) (i, y) := by
    intro i x y h
    obtain ⟨w⟩ := h
    exact ⟨w.map {
      toFun := fun z ↦ (i, z)
      map_rel' := fun {_ _} hadj ↦ Or.inl ⟨rfl, hadj⟩
    }⟩
  have hreach0 : ∀ p : Fin 3 × ConnectedLiftVert V,
      (connectedThreeCopies G).Reachable p (0, Sum.inl false) := by
    rintro ⟨i, x⟩
    have h1 := hcopy i x (Sum.inl false) (connected_connectedLift G x (Sum.inl false))
    by_cases hi : i = 0
    · subst hi; exact h1
    · have hbridge : (connectedThreeCopies G).Adj (i, Sum.inl false) (0, Sum.inl false) :=
        Or.inr ⟨hi, rfl, rfl⟩
      exact h1.trans hbridge.reachable
  exact ⟨fun x y ↦ (hreach0 x).trans (hreach0 y).symm⟩

/-- Upper bound on the number of edges of `connectedThreeCopies G`: it never exceeds
`3 * (2|V| + 2)²`. -/
theorem card_edgeFinset_connectedThreeCopies_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (connectedThreeCopies G).edgeFinset.card ≤ 3 * (Fintype.card (ConnectedLiftVert V)) ^ 2 := by
  have hcard : Fintype.card (ConnectedLiftVert V) = 2 * Fintype.card V + 2 :=
    card_connectedLiftVert V
  have hsum := (connectedThreeCopies G).sum_degrees_eq_twice_card_edges
  have hdeg_le : ∀ p : Fin 3 × ConnectedLiftVert V,
      (connectedThreeCopies G).degree p ≤ Fintype.card (ConnectedLiftVert V) + 1 := by
    intro p
    rw [SimpleGraph.degree]
    have hsub : (connectedThreeCopies G).neighborFinset p ⊆
        (Finset.univ.filter (fun q : Fin 3 × ConnectedLiftVert V ↦ q.1 = p.1 ∧ q.2 ≠ p.2)) ∪
        (Finset.univ.filter
          (fun q : Fin 3 × ConnectedLiftVert V ↦ q.1 ≠ p.1 ∧ q.2 = Sum.inl false)) := by
      intro q hq
      rw [SimpleGraph.mem_neighborFinset] at hq
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hq with ⟨h1, h2⟩ | ⟨h1, _, h3⟩
      · exact Or.inl ⟨Finset.mem_univ _, h1.symm, ((connectedLift G).ne_of_adj h2).symm⟩
      · exact Or.inr ⟨Finset.mem_univ _, h1.symm, h3⟩
    have hcard1 :
        (Finset.univ.filter (fun q : Fin 3 × ConnectedLiftVert V ↦ q.1 = p.1 ∧ q.2 ≠ p.2)).card =
          Fintype.card (ConnectedLiftVert V) - 1 := by
      have hbij :
          (Finset.univ.filter
            (fun q : Fin 3 × ConnectedLiftVert V ↦ q.1 = p.1 ∧ q.2 ≠ p.2)).card =
            (Finset.univ.erase p.2).card := by
        refine Finset.card_bij (fun q _ ↦ q.2) ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact Finset.mem_erase.mpr ⟨hq.2, Finset.mem_univ _⟩
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Prod.ext (ha.1.trans hb.1.symm) hab
        · intro b hb
          rw [Finset.mem_erase] at hb
          exact ⟨(p.1, b), by simp [hb.1], rfl⟩
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hcard2 :
        (Finset.univ.filter
          (fun q : Fin 3 × ConnectedLiftVert V ↦ q.1 ≠ p.1 ∧ q.2 = Sum.inl false)).card = 2 := by
      have hbij :
          (Finset.univ.filter
            (fun q : Fin 3 × ConnectedLiftVert V ↦ q.1 ≠ p.1 ∧ q.2 = Sum.inl false)).card =
            (Finset.univ.erase p.1).card := by
        refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact Finset.mem_erase.mpr ⟨hq.1, Finset.mem_univ _⟩
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Prod.ext hab (ha.2.trans hb.2.symm)
        · intro b hb
          rw [Finset.mem_erase] at hb
          exact ⟨(b, Sum.inl false), by simp [hb.1], rfl⟩
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hcard1, hcard2] at hle
    omega
  have hsum_le : ∑ p : Fin 3 × ConnectedLiftVert V, (connectedThreeCopies G).degree p ≤
      3 * Fintype.card (ConnectedLiftVert V) * (Fintype.card (ConnectedLiftVert V) + 1) := by
    calc
      ∑ p : Fin 3 × ConnectedLiftVert V, (connectedThreeCopies G).degree p
          ≤ ∑ _p : Fin 3 × ConnectedLiftVert V, (Fintype.card (ConnectedLiftVert V) + 1) :=
        Finset.sum_le_sum fun p _ ↦ hdeg_le p
      _ = 3 * Fintype.card (ConnectedLiftVert V) * (Fintype.card (ConnectedLiftVert V) + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          smul_eq_mul]
  rw [hsum] at hsum_le
  nlinarith

/-- Exact edge count of `connectedThreeCopies G`: `3 * |E(G)| + 6 * |V| + 6`. -/
theorem card_edgeFinset_connectedThreeCopies {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (connectedThreeCopies G).edgeFinset.card = 3 * G.edgeFinset.card + 6 * Fintype.card V + 6 := by
  have hdeg_lift : ∀ x : ConnectedLiftVert V,
      (connectedLift G).degree x =
        match x with
        | Sum.inl false => Fintype.card V + 1
        | Sum.inl true => 1
        | Sum.inr (Sum.inl v) => G.degree v + 1
        | Sum.inr (Sum.inr _) => 2 := by
    rintro (a | (v | v))
    · cases a
      · rw [SimpleGraph.degree]
        have hnf : (connectedLift G).neighborFinset (Sum.inl false) =
            insert (Sum.inl true) (Finset.univ.image (fun u : V ↦ Sum.inr (Sum.inr u))) := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image,
            Finset.mem_univ, true_and]
          rcases y with b | (u | u)
          · cases b <;> simp [connectedLift]
          · simp [connectedLift]
          · simp [connectedLift]
        rw [hnf, Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)),
          Finset.card_univ]
      · rw [SimpleGraph.degree]
        have hnf : (connectedLift G).neighborFinset (Sum.inl true) = {Sum.inl false} := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          rcases y with b | (u | u)
          · cases b <;> simp [connectedLift]
          · simp [connectedLift]
          · simp [connectedLift]
        rw [hnf, Finset.card_singleton]
    · rw [SimpleGraph.degree]
      have hnf : (connectedLift G).neighborFinset (Sum.inr (Sum.inl v)) =
          insert (Sum.inr (Sum.inr v))
            ((G.neighborFinset v).image (fun u : V ↦ Sum.inr (Sum.inl u))) := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
        rcases y with b | (u | u)
        · cases b <;> simp [connectedLift]
        · simp only [connectedLift, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, exists_eq_right,
            false_or]
        · simp only [connectedLift, Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false]
          exact eq_comm
      rw [hnf, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
        ← SimpleGraph.degree]
    · rw [SimpleGraph.degree]
      have hnf : (connectedLift G).neighborFinset (Sum.inr (Sum.inr v)) =
          {Sum.inl false, Sum.inr (Sum.inl v)} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases y with b | (u | u)
        · cases b <;> simp [connectedLift]
        · simp only [connectedLift, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, false_or]
          exact eq_comm
        · simp [connectedLift]
      rw [hnf, Finset.card_pair (by simp)]
  have hdeg_three : ∀ p : Fin 3 × ConnectedLiftVert V,
      (connectedThreeCopies G).degree p =
        (connectedLift G).degree p.2 + (if p.2 = Sum.inl false then 2 else 0) := by
    intro p
    rw [SimpleGraph.degree]
    have hnf : (connectedThreeCopies G).neighborFinset p =
        ((connectedLift G).neighborFinset p.2).image (fun y ↦ (p.1, y)) ∪
        (if p.2 = Sum.inl false then
          (Finset.univ.erase p.1).image (fun j : Fin 3 ↦ (j, Sum.inl false))
        else ∅) := by
      ext q
      simp only [SimpleGraph.mem_neighborFinset, connectedThreeCopies_adj, Finset.mem_union,
        Finset.mem_image]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
        · left
          exact ⟨q.2, h2, Prod.ext h1 rfl⟩
        · right
          simp only [h2, ↓reduceIte, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨q.1, h1.symm, Prod.ext rfl h3.symm⟩
      · rintro (⟨y, hy, rfl⟩ | h2)
        · exact Or.inl ⟨rfl, hy⟩
        · by_cases hp : p.2 = Sum.inl false
          · simp only [hp, ↓reduceIte, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
              and_true] at h2
            rcases h2 with ⟨j, hj, rfl⟩
            exact Or.inr ⟨hj.symm, hp, rfl⟩
          · simp only [hp, ↓reduceIte, Finset.notMem_empty] at h2
    have hdisj : Disjoint
        (((connectedLift G).neighborFinset p.2).image (fun y ↦ (p.1, y)))
        (if p.2 = Sum.inl false then
          (Finset.univ.erase p.1).image (fun j : Fin 3 ↦ (j, Sum.inl false))
        else ∅) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rw [Finset.mem_image] at hq1
      rcases hq1 with ⟨y, _, rfl⟩
      by_cases hp : p.2 = Sum.inl false
      · simp only [hp, ↓reduceIte, Finset.mem_image, Finset.mem_erase] at hq2
        rcases hq2 with ⟨j, hj, heq⟩
        exact hj.1 (congrArg Prod.fst heq)
      · simp only [hp, ↓reduceIte, Finset.notMem_empty] at hq2
    rw [hnf, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), ← SimpleGraph.degree]
    congr 1
    by_cases hp : p.2 = Sum.inl false
    · have hinj : Function.Injective (fun j : Fin 3 ↦ (j, (Sum.inl false : ConnectedLiftVert V))) :=
        fun _ _ h ↦ congrArg Prod.fst h
      simp only [hp, ↓reduceIte, Finset.card_image_of_injective _ hinj,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    · simp only [hp, ↓reduceIte, Finset.card_empty]
  have hsum := (connectedThreeCopies G).sum_degrees_eq_twice_card_edges
  simp_rw [hdeg_three] at hsum
  rw [Fintype.sum_prod_type] at hsum
  have hsum_lift :
      ∑ x : ConnectedLiftVert V,
          ((connectedLift G).degree x + if x = Sum.inl false then 2 else 0) =
        2 * G.edgeFinset.card + 4 * Fintype.card V + 4 := by
    rw [Finset.sum_add_distrib, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
    simp_rw [hdeg_lift]
    have hsum_G := G.sum_degrees_eq_twice_card_edges
    have hsum_ite : ∑ x : ConnectedLiftVert V, (if x = Sum.inl false then 2 else 0) = 2 := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_ite, Finset.sum_add_distrib, hsum_G]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  simp_rw [hsum_lift] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- Combined equivalence for the connected repair construction `connectedThreeCopies G`:
letting `n̂ = 2|V| + 2` and `k = 3n̂² - |E(G'')|`, there exists an edge augmentation `B` of size
at most `k` achieving `R_G(G'' ∪ B) ≤ (9n̂ - 5) / 2` if and only if `G` is 3-colorable. -/
theorem exists_augment_resistance_connectedThreeCopies_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ B : Finset (Sym2 (Fin 3 × ConnectedLiftVert V)),
        B ⊆ (connectedThreeCopies G)ᶜ.edgeFinset ∧
        B.card ≤ 3 * (Fintype.card (ConnectedLiftVert V)) ^ 2 -
          (connectedThreeCopies G).edgeFinset.card ∧
        effectiveGraphResistance (augmentGraph (connectedThreeCopies G) B) ≤
          (9 * (Fintype.card (ConnectedLiftVert V) : ℝ) - 5) / 2) ↔
      G.Colorable 3 := by
  classical
  set nHat := Fintype.card (ConnectedLiftVert V)
  have hnHat : 1 < nHat := by
    rw [show nHat = Fintype.card (ConnectedLiftVert V) from rfl, card_connectedLiftVert]
    omega
  have hm_le : (connectedThreeCopies G).edgeFinset.card ≤ 3 * nHat ^ 2 :=
    card_edgeFinset_connectedThreeCopies_le G
  constructor
  · rintro ⟨B, hB, hcard, hres⟩
    have hconn : (augmentGraph (connectedThreeCopies G) B).Connected :=
      (connected_connectedThreeCopies G).mono (le_augmentGraph _ _)
    have hN : Fintype.card (Fin 3 × ConnectedLiftVert V) = 3 * nHat := by
      simp only [Fintype.card_prod, Fintype.card_fin, nHat]
    have hL : (augmentGraph (connectedThreeCopies G) B).edgeFinset.card ≤ 3 * nHat ^ 2 := by
      rw [card_edgeFinset_augmentGraph _ _ hB]
      omega
    obtain ⟨e⟩ := (lemma_main hnHat hconn hN hL).mp hres
    obtain ⟨c⟩ := SimpleGraph.completeEquipartiteGraph_colorable (r := 3) (t := nHat)
    let f : connectedLift G →g augmentGraph (connectedThreeCopies G) B :=
      { toFun := fun x ↦ (0, x)
        map_rel' := fun {_ _} huv ↦ Or.inl (Or.inl ⟨rfl, huv⟩) }
    exact (colorable_connectedLift_iff G).mp ⟨c.comp (e.toHom.comp f)⟩
  · intro hcol
    obtain ⟨c⟩ := (colorable_connectedLift_iff G).mpr hcol
    obtain ⟨H, hle, ⟨e⟩⟩ := exists_supergraph_iso_completeEquipartite_three
      (connectedThreeCopies G) c fun u v huv ↦ by
        rcases huv with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · intro heq
          rw [h1] at heq
          exact c.valid h2 (add_left_cancel heq)
        · intro heq
          rw [h2, h3] at heq
          exact h1 (add_right_cancel heq)
    obtain ⟨hsub, hsup⟩ := augmentGraph_sdiff_eq hle
    refine ⟨H.edgeFinset \ (connectedThreeCopies G).edgeFinset, hsub, ?_, ?_⟩
    · have hsubE : (connectedThreeCopies G).edgeFinset ⊆ H.edgeFinset :=
        SimpleGraph.edgeFinset_mono hle
      have hcardH : H.edgeFinset.card = 3 * nHat ^ 2 := by
        have h1 := H.sum_degrees_eq_twice_card_edges
        have hdeg : ∀ u : Fin 3 × ConnectedLiftVert V, H.degree u = 2 * nHat := fun u ↦ by
          rw [← e.degree_eq u, degree_completeEquipartiteGraph_three]
        simp_rw [hdeg] at h1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          smul_eq_mul] at h1
        rw [show Fintype.card (ConnectedLiftVert V) = nHat from rfl] at h1
        have hring : 3 * nHat * (2 * nHat) = 2 * (3 * nHat ^ 2) := by ring
        omega
      rw [Finset.card_sdiff_of_subset hsubE, hcardH]
    · rw [effectiveGraphResistance_iso ((isoOfEq hsup).trans e),
        effectiveGraphResistance_completeEquipartiteGraph_three (by omega)]

end Papers.arxiv_2302_12628
