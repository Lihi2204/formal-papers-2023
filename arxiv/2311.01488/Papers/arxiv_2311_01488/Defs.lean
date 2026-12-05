module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, "A note on universal graphs for spanning trees", arXiv:2311.01488,
   https://arxiv.org/abs/2311.01488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Order.Lattice.Nat

/-!
# Universal Graphs for Spanning Trees: Definitions and Basic Properties

This module formalizes the core definitions from Section 1 of Győri, Li, Salia, and Tompkins,
*A note on universal graphs for spanning trees* (`arXiv:2311.01488`):

- `IsTreeUniversal n G`: a graph `G` contains every `n`-vertex tree as a subgraph.
- `IsSpanningTreeUniversal n G`: an `n`-vertex graph `G` is universal for spanning trees.
- `spanningTreeUniversalEdgeMin n` ($\mathrm{s}(n)$): the minimum number of edges of an
  `n`-vertex graph universal for spanning trees.
- `treeUniversalEdgeMin n` ($\mathrm{s}^*(n)$): the minimum number of edges of a graph (with no
  restriction on the number of vertices) containing every `n`-vertex tree as a subgraph.

We prove that `treeUniversalEdgeMin n` agrees with the minimum over all graphs (finite or
infinite, in any universe) with finite edge set, establish the immediate comparison
$\mathrm{s}^*(n) \le \mathrm{s}(n)$, and evaluate both parameters for small $n \in \{0, 1, 2, 3\}$.

## Main declarations

- `Papers.arxiv_2311_01488.IsTreeUniversal`
- `Papers.arxiv_2311_01488.IsSpanningTreeUniversal`
- `Papers.arxiv_2311_01488.spanningTreeUniversalEdgeMin`
- `Papers.arxiv_2311_01488.treeUniversalEdgeMin`
- `Papers.arxiv_2311_01488.treeUniversalEdgeMin_le_spanningTreeUniversalEdgeMin`
- `Papers.arxiv_2311_01488.treeUniversalEdgeMin_le_ncard`
- `Papers.arxiv_2311_01488.treeUniversalEdgeMin_le_enatCard`
- `Papers.arxiv_2311_01488.treeUniversalEdgeMin_eq_sInf_general`

## Source correspondence

- `main.tex` (Section 1, lines 115–117): definitions of universal
  graphs for spanning trees, $\mathrm{s}(n)$, $\mathrm{s}^*(n)$, and
  $\mathrm{s}^*(n) \le \mathrm{s}(n)$ (`arXiv:2311.01488`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2311_01488

open SimpleGraph

private def isoMap {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.map e.toEmbedding where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    constructor
    · rintro ⟨_, u, v, huv, hu, hv⟩
      rw [← e.injective hu, ← e.injective hv]
      exact huv
    · intro hab
      exact ⟨e.injective.ne (G.ne_of_adj hab), a, b, hab, rfl, rfl⟩

public section

/-- A graph `G` is `n`-tree-universal if it contains every `n`-vertex tree (modeled on `Fin n`)
as a subgraph. -/
def IsTreeUniversal (n : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ T : SimpleGraph (Fin n), T.IsTree → T ⊑ G

/-- Unfolding identity for `IsTreeUniversal`. -/
lemma isTreeUniversal_def (n : ℕ) {V : Type*} (G : SimpleGraph V) :
    IsTreeUniversal n G = ∀ T : SimpleGraph (Fin n), T.IsTree → T ⊑ G := by
  rfl

/-- Characterization of `IsTreeUniversal`. -/
@[simp]
lemma isTreeUniversal_iff {n : ℕ} {V : Type*} {G : SimpleGraph V} :
    IsTreeUniversal n G ↔ ∀ T : SimpleGraph (Fin n), T.IsTree → T ⊑ G := by
  rfl

/-- `IsTreeUniversal n G` is equivalent to containing every `n`-vertex tree on any finite vertex
type `W` in any universe `u`. -/
theorem isTreeUniversal_iff_forall_fintype.{u, v} {n : ℕ} {V : Type v} {G : SimpleGraph V} :
    IsTreeUniversal n G ↔
      ∀ (W : Type u) [Fintype W] (T : SimpleGraph W), Fintype.card W = n → T.IsTree → T ⊑ G := by
  constructor
  · intro hG W _ T hcard hT
    let e : W ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let hiso : T ≃g T.map e.toEmbedding := isoMap T e
    have hT' : (T.map e.toEmbedding).IsTree := hiso.isTree_iff.mp hT
    exact (SimpleGraph.isContained_congr_left hiso).mpr (hG _ hT')
  · intro h T hT
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let hiso : T ≃g T.map e.toEmbedding := isoMap T e
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hT' : (T.map e.toEmbedding).IsTree := hiso.isTree_iff.mp hT
    exact (SimpleGraph.isContained_congr_left hiso).mpr (h (ULift.{u} (Fin n)) _ hcard hT')

/-- Any `n`-vertex tree on a finite type `W` is contained in an `n`-tree-universal graph `G`. -/
theorem IsTreeUniversal.isContained_of_isTree {n : ℕ} {V W : Type*} [Fintype W]
    {G : SimpleGraph V} (hG : IsTreeUniversal n G) {T : SimpleGraph W}
    (hcard : Fintype.card W = n) (hT : T.IsTree) : T ⊑ G :=
  isTreeUniversal_iff_forall_fintype.mp hG W T hcard hT

/-- `IsTreeUniversal` is invariant under graph isomorphism. -/
theorem IsTreeUniversal.congr {n : ℕ} {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsTreeUniversal n G ↔ IsTreeUniversal n H := by
  simp only [isTreeUniversal_iff]
  constructor <;> intro h T hT
  · exact (SimpleGraph.isContained_congr_right e).mp (h T hT)
  · exact (SimpleGraph.isContained_congr_right e).mpr (h T hT)

/-- `IsTreeUniversal` is upward-closed under subgraph containment. -/
theorem IsTreeUniversal.of_isContained {n : ℕ} {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : IsTreeUniversal n G) (hGH : G ⊑ H) : IsTreeUniversal n H :=
  fun T hT ↦ (hG T hT).trans hGH

/-- `IsTreeUniversal` is monotone in the host graph. -/
theorem IsTreeUniversal.mono {n : ℕ} {V : Type*} {G H : SimpleGraph V}
    (hG : IsTreeUniversal n G) (hGH : G ≤ H) : IsTreeUniversal n H :=
  hG.of_isContained (SimpleGraph.IsContained.of_le hGH)

/-- The complete graph on `Fin n` is `n`-tree-universal. -/
theorem isTreeUniversal_top_fin (n : ℕ) : IsTreeUniversal n (⊤ : SimpleGraph (Fin n)) :=
  fun _ _ ↦ SimpleGraph.IsContained.of_le le_top

/-- Every graph is vacuously `0`-tree-universal, as there is no `0`-vertex tree. -/
theorem isTreeUniversal_zero {V : Type*} (G : SimpleGraph V) : IsTreeUniversal 0 G := by
  intro _ hT
  exact False.elim (IsEmpty.false hT.connected.nonempty.some)

/-- A graph is `1`-tree-universal if and only if its vertex type is nonempty. -/
theorem isTreeUniversal_one_iff {V : Type*} (G : SimpleGraph V) :
    IsTreeUniversal 1 G ↔ Nonempty V := by
  constructor
  · intro hG
    have hT : (⊥ : SimpleGraph (Fin 1)).IsTree := SimpleGraph.IsTree.of_subsingleton
    rcases hG ⊥ hT with ⟨f⟩
    exact ⟨f 0⟩
  · rintro ⟨v⟩ T _
    refine ⟨⟨⟨fun _ ↦ v, ?_⟩, ?_⟩⟩
    · intro a b hab
      exact absurd (Subsingleton.elim a b) (T.ne_of_adj hab)
    · intro a b _
      exact Subsingleton.elim a b

/-- An `n`-vertex graph `G` is universal for spanning trees if it has `n` vertices and contains
every `n`-vertex tree as a subgraph. -/
def IsSpanningTreeUniversal (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  Fintype.card V = n ∧ IsTreeUniversal n G

/-- Unfolding identity for `IsSpanningTreeUniversal`. -/
lemma isSpanningTreeUniversal_def (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsSpanningTreeUniversal n G = (Fintype.card V = n ∧ IsTreeUniversal n G) := by
  rfl

/-- Characterization of `IsSpanningTreeUniversal`. -/
@[simp]
lemma isSpanningTreeUniversal_iff {n : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsSpanningTreeUniversal n G ↔ Fintype.card V = n ∧ IsTreeUniversal n G := by
  rfl

/-- The complete graph on `Fin n` is universal for spanning trees. -/
theorem isSpanningTreeUniversal_top_fin (n : ℕ) :
    IsSpanningTreeUniversal n (⊤ : SimpleGraph (Fin n)) :=
  ⟨Fintype.card_fin n, isTreeUniversal_top_fin n⟩

/-- `IsSpanningTreeUniversal` is invariant under graph isomorphism. -/
theorem IsSpanningTreeUniversal.congr {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsSpanningTreeUniversal n G ↔ IsSpanningTreeUniversal n H := by
  simp only [isSpanningTreeUniversal_iff, Fintype.card_congr e.toEquiv, IsTreeUniversal.congr e]

/-- The parameter $\mathrm{s}(n)$: the minimum number of edges of an `n`-vertex graph universal
for spanning trees. -/
noncomputable def spanningTreeUniversalEdgeMin (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin n), IsTreeUniversal n G ∧ G.edgeSet.ncard = m}

/-- Unfolding identity for `spanningTreeUniversalEdgeMin`. -/
lemma spanningTreeUniversalEdgeMin_def (n : ℕ) :
    spanningTreeUniversalEdgeMin n =
      sInf {m : ℕ | ∃ G : SimpleGraph (Fin n), IsTreeUniversal n G ∧ G.edgeSet.ncard = m} := by
  rfl

/-- The parameter $\mathrm{s}^*(n)$: the minimum number of edges of a graph (with no condition on
the number of vertices) containing every `n`-vertex tree as a subgraph. -/
noncomputable def treeUniversalEdgeMin (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ (k : ℕ) (G : SimpleGraph (Fin k)),
    IsTreeUniversal n G ∧ G.edgeSet.ncard = m}

/-- Unfolding identity for `treeUniversalEdgeMin`. -/
lemma treeUniversalEdgeMin_def (n : ℕ) :
    treeUniversalEdgeMin n =
      sInf {m : ℕ | ∃ (k : ℕ) (G : SimpleGraph (Fin k)),
        IsTreeUniversal n G ∧ G.edgeSet.ncard = m} := by
  rfl

private lemma edgeSet_ncard_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  let f : G.edgeSet ≃ H.edgeSet :=
    { toFun := fun x ↦ ⟨Sym2.map e x.1, by
        rcases x with ⟨⟨u, v⟩, huv⟩
        change H.Adj (e u) (e v)
        exact e.map_rel_iff.mpr huv⟩
      invFun := fun y ↦ ⟨Sym2.map e.symm y.1, by
        rcases y with ⟨⟨u, v⟩, huv⟩
        change G.Adj (e.symm u) (e.symm v)
        exact e.symm.map_rel_iff.mpr huv⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by
        induction x using Sym2.ind with
        | _ u v => simp)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by
        induction y using Sym2.ind with
        | _ u v => simp) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr f

/-- There exists an `n`-vertex spanning-tree-universal graph attaining
`spanningTreeUniversalEdgeMin n`. -/
theorem spanningTreeUniversalEdgeMin_mem (n : ℕ) :
    ∃ G : SimpleGraph (Fin n),
      IsTreeUniversal n G ∧ G.edgeSet.ncard = spanningTreeUniversalEdgeMin n := by
  have hne :
      {m : ℕ | ∃ G : SimpleGraph (Fin n), IsTreeUniversal n G ∧ G.edgeSet.ncard = m}.Nonempty :=
    ⟨(⊤ : SimpleGraph (Fin n)).edgeSet.ncard, ⊤, isTreeUniversal_top_fin n, rfl⟩
  exact Nat.sInf_mem hne

/-- Any `n`-vertex graph universal for spanning trees has at least `spanningTreeUniversalEdgeMin n`
edges. -/
theorem spanningTreeUniversalEdgeMin_le {n : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsSpanningTreeUniversal n G) :
    spanningTreeUniversalEdgeMin n ≤ G.edgeSet.ncard := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hG.1
  let hiso : G ≃g G.map e.toEmbedding := isoMap G e
  have hG' : IsTreeUniversal n (G.map e.toEmbedding) := (IsTreeUniversal.congr hiso).mp hG.2
  have hcard : (G.map e.toEmbedding).edgeSet.ncard = G.edgeSet.ncard :=
    (edgeSet_ncard_congr hiso).symm
  exact Nat.sInf_le ⟨G.map e.toEmbedding, hG', hcard⟩

/-- Lower-bound criterion for `spanningTreeUniversalEdgeMin`. -/
theorem le_spanningTreeUniversalEdgeMin {n m : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), IsTreeUniversal n G → m ≤ G.edgeSet.ncard) :
    m ≤ spanningTreeUniversalEdgeMin n := by
  rcases spanningTreeUniversalEdgeMin_mem n with ⟨G, hG, hcard⟩
  simpa only [hcard] using h G hG

/-- `spanningTreeUniversalEdgeMin n` agrees with the minimum over all finite `n`-vertex graphs in
any universe `u`. -/
theorem spanningTreeUniversalEdgeMin_eq_sInf_fintype.{u} (n : ℕ) :
    spanningTreeUniversalEdgeMin n =
      sInf {m : ℕ | ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V),
        IsSpanningTreeUniversal n G ∧ G.edgeSet.ncard = m} := by
  apply le_antisymm
  · have hne : {m : ℕ | ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V),
        IsSpanningTreeUniversal n G ∧ G.edgeSet.ncard = m}.Nonempty := by
      let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
      let G : SimpleGraph (ULift.{u} (Fin n)) := ⊤
      refine ⟨G.edgeSet.ncard, ULift.{u} (Fin n), inferInstance, G, ?_, rfl⟩
      exact ⟨by simp, (IsTreeUniversal.congr
        { toEquiv := e
          map_rel_iff' := by intro a b; simp [G, e] }).mp (isTreeUniversal_top_fin n)⟩
    rcases Nat.sInf_mem hne with ⟨V, _, G, hG, hcard⟩
    simpa only [hcard] using spanningTreeUniversalEdgeMin_le hG
  · rcases spanningTreeUniversalEdgeMin_mem n with ⟨G, hG, hcard⟩
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let hiso : G ≃g G.map e.toEmbedding := isoMap G e
    have hG' : IsSpanningTreeUniversal n (G.map e.toEmbedding) :=
      ⟨by simp, (IsTreeUniversal.congr hiso).mp hG⟩
    exact Nat.sInf_le ⟨ULift.{u} (Fin n), inferInstance, G.map e.toEmbedding, hG',
      (edgeSet_ncard_congr hiso).symm.trans hcard⟩

/-- There exists a finite `n`-tree-universal graph attaining `treeUniversalEdgeMin n`. -/
theorem treeUniversalEdgeMin_mem (n : ℕ) :
    ∃ (k : ℕ) (G : SimpleGraph (Fin k)),
      IsTreeUniversal n G ∧ G.edgeSet.ncard = treeUniversalEdgeMin n := by
  have hne :
      {m : ℕ | ∃ (k : ℕ) (G : SimpleGraph (Fin k)),
        IsTreeUniversal n G ∧ G.edgeSet.ncard = m}.Nonempty :=
    ⟨(⊤ : SimpleGraph (Fin n)).edgeSet.ncard, n, ⊤, isTreeUniversal_top_fin n, rfl⟩
  exact Nat.sInf_mem hne

/-- Lower-bound criterion for `treeUniversalEdgeMin`. -/
theorem le_treeUniversalEdgeMin {n m : ℕ}
    (h : ∀ (k : ℕ) (G : SimpleGraph (Fin k)), IsTreeUniversal n G → m ≤ G.edgeSet.ncard) :
    m ≤ treeUniversalEdgeMin n := by
  rcases treeUniversalEdgeMin_mem n with ⟨k, G, hG, hcard⟩
  simpa only [hcard] using h k G hG

/-- Obviously $\mathrm{s}^*(n) \le \mathrm{s}(n)$ for every `n : ℕ`. -/
theorem treeUniversalEdgeMin_le_spanningTreeUniversalEdgeMin (n : ℕ) :
    treeUniversalEdgeMin n ≤ spanningTreeUniversalEdgeMin n := by
  rcases spanningTreeUniversalEdgeMin_mem n with ⟨G, hG, hcard⟩
  exact Nat.sInf_le ⟨n, G, hG, hcard⟩

private lemma support_finite_of_edgeSet_finite {V : Type*} {G : SimpleGraph V}
    (hfin : G.edgeSet.Finite) : G.support.Finite := by
  have hsub : G.support ⊆ ⋃ e ∈ G.edgeSet, {v : V | v ∈ e} := by
    intro v hv
    rcases hv with ⟨w, hvw⟩
    exact Set.mem_biUnion (show s(v, w) ∈ G.edgeSet from hvw) (Sym2.mem_mk_left v w)
  refine Set.Finite.subset ?_ hsub
  refine hfin.biUnion fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hpair : {w : V | w ∈ s(u, v)} = ({u, v} : Set V) := by
      ext w
      simp [Sym2.mem_iff]
    rw [hpair]
    exact Set.toFinite {u, v}

private lemma edgeSet_ncard_induce_support {V : Type*} (G : SimpleGraph V) :
    (G.induce G.support).edgeSet.ncard = G.edgeSet.ncard := by
  let f : (G.induce G.support).edgeSet → G.edgeSet := fun x ↦
    ⟨Sym2.map Subtype.val x.1, by
      rcases x with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v => exact he⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hxy)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := he
        refine ⟨⟨s(⟨u, ⟨v, huv⟩⟩, ⟨v, ⟨u, huv.symm⟩⟩), huv⟩, ?_⟩
        exact Subtype.ext rfl
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective f hbij)

private lemma exists_adj_of_isTree_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) (x : Fin n) :
    ∃ y : Fin n, T.Adj x y := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rcases exists_ne x with ⟨z, hzx⟩
  rcases hT.connected x z with ⟨w⟩
  cases w with
  | nil => exact absurd rfl hzx
  | cons hadj _ => exact ⟨_, hadj⟩

/-- Any graph `G` (finite or infinite, in any universe) with finite edge set that contains every
`n`-vertex tree has at least `treeUniversalEdgeMin n` edges. -/
theorem treeUniversalEdgeMin_le_ncard {n : ℕ} {V : Type*} {G : SimpleGraph V}
    (hG : IsTreeUniversal n G) (hfin : G.edgeSet.Finite) :
    treeUniversalEdgeMin n ≤ G.edgeSet.ncard := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : treeUniversalEdgeMin 0 = 0 := by
      apply Nat.eq_zero_of_le_zero
      have hbot : (⊥ : SimpleGraph (Fin 0)).edgeSet.ncard = 0 := by simp
      exact Nat.sInf_le ⟨0, ⊥, isTreeUniversal_zero _, hbot⟩
    omega
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : treeUniversalEdgeMin 1 = 0 := by
      apply Nat.eq_zero_of_le_zero
      have hbot : (⊥ : SimpleGraph (Fin 1)).edgeSet.ncard = 0 := by simp
      exact Nat.sInf_le ⟨1, ⊥, (isTreeUniversal_one_iff _).mpr ⟨0⟩, hbot⟩
    omega
  have hn2 : 2 ≤ n := by omega
  have hsupp_fin : G.support.Finite := support_finite_of_edgeSet_finite hfin
  have : Fintype G.support := hsupp_fin.fintype
  let H : SimpleGraph G.support := G.induce G.support
  have hH : IsTreeUniversal n H := by
    intro T hT
    rcases hG T hT with ⟨f⟩
    have hf_mem : ∀ x : Fin n, f x ∈ G.support := by
      intro x
      rcases exists_adj_of_isTree_of_two_le hn2 hT x with ⟨y, hxy⟩
      exact ⟨f y, f.toHom.map_rel hxy⟩
    refine ⟨⟨⟨fun x ↦ ⟨f x, hf_mem x⟩, ?_⟩, ?_⟩⟩
    · intro x y hxy
      exact f.toHom.map_rel hxy
    · intro x y hxy
      exact f.injective (congrArg Subtype.val hxy)
  let k := Fintype.card G.support
  let e : G.support ≃ Fin k := Fintype.equivFin G.support
  let hiso : H ≃g H.map e.toEmbedding := isoMap H e
  have hH' : IsTreeUniversal n (H.map e.toEmbedding) := (IsTreeUniversal.congr hiso).mp hH
  have hcard : (H.map e.toEmbedding).edgeSet.ncard = G.edgeSet.ncard :=
    (edgeSet_ncard_congr hiso).symm.trans (edgeSet_ncard_induce_support G)
  exact Nat.sInf_le ⟨k, H.map e.toEmbedding, hH', hcard⟩

/-- Any graph `G` (even with infinite vertex set or infinite edge set) containing every `n`-vertex
tree satisfies `(treeUniversalEdgeMin n : ℕ∞) ≤ ENat.card G.edgeSet`. -/
theorem treeUniversalEdgeMin_le_enatCard {n : ℕ} {V : Type*} {G : SimpleGraph V}
    (hG : IsTreeUniversal n G) :
    (treeUniversalEdgeMin n : ℕ∞) ≤ ENat.card G.edgeSet := by
  by_cases hfin : G.edgeSet.Finite
  · have : Finite G.edgeSet := hfin.to_subtype
    rw [ENat.card_eq_coe_natCard]
    exact Nat.cast_le.mpr (treeUniversalEdgeMin_le_ncard hG hfin)
  · have : Infinite G.edgeSet := Set.infinite_coe_iff.mpr hfin
    simp

/-- `treeUniversalEdgeMin n` equals the minimum number of edges over all graphs (of any vertex
cardinality, in any universe `u`) with finite edge set containing every `n`-vertex tree. -/
theorem treeUniversalEdgeMin_eq_sInf_general.{u} (n : ℕ) :
    treeUniversalEdgeMin n =
      sInf {m : ℕ | ∃ (V : Type u) (G : SimpleGraph V),
        IsTreeUniversal n G ∧ G.edgeSet.Finite ∧ G.edgeSet.ncard = m} := by
  apply le_antisymm
  · have hne : {m : ℕ | ∃ (V : Type u) (G : SimpleGraph V),
        IsTreeUniversal n G ∧ G.edgeSet.Finite ∧ G.edgeSet.ncard = m}.Nonempty := by
      let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
      let G : SimpleGraph (ULift.{u} (Fin n)) := ⊤
      refine ⟨G.edgeSet.ncard, ULift.{u} (Fin n), G, ?_, Set.toFinite _, rfl⟩
      exact (IsTreeUniversal.congr
        { toEquiv := e
          map_rel_iff' := by intro a b; simp [G, e] }).mp (isTreeUniversal_top_fin n)
    rcases Nat.sInf_mem hne with ⟨V, G, hG, hfin, hcard⟩
    simpa only [hcard] using treeUniversalEdgeMin_le_ncard hG hfin
  · rcases treeUniversalEdgeMin_mem n with ⟨k, G, hG, hcard⟩
    let e : Fin k ≃ ULift.{u} (Fin k) := Equiv.ulift.symm
    let hiso : G ≃g G.map e.toEmbedding := isoMap G e
    exact Nat.sInf_le ⟨ULift.{u} (Fin k), G.map e.toEmbedding, (IsTreeUniversal.congr hiso).mp hG,
      Set.toFinite _, (edgeSet_ncard_congr hiso).symm.trans hcard⟩

/-- Exact small-value check: $\mathrm{s}(0) = 0$. -/
theorem spanningTreeUniversalEdgeMin_zero : spanningTreeUniversalEdgeMin 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le ⟨⊥, isTreeUniversal_zero _, by simp⟩

/-- Exact small-value check: $\mathrm{s}^*(0) = 0$. -/
theorem treeUniversalEdgeMin_zero : treeUniversalEdgeMin 0 = 0 :=
  Nat.eq_zero_of_le_zero
    ((treeUniversalEdgeMin_le_spanningTreeUniversalEdgeMin 0).trans
      spanningTreeUniversalEdgeMin_zero.le)

/-- Exact small-value check: $\mathrm{s}(1) = 0$. -/
theorem spanningTreeUniversalEdgeMin_one : spanningTreeUniversalEdgeMin 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le ⟨⊥, (isTreeUniversal_one_iff _).mpr ⟨0⟩, by simp⟩

/-- Exact small-value check: $\mathrm{s}^*(1) = 0$. -/
theorem treeUniversalEdgeMin_one : treeUniversalEdgeMin 1 = 0 :=
  Nat.eq_zero_of_le_zero
    ((treeUniversalEdgeMin_le_spanningTreeUniversalEdgeMin 1).trans
      spanningTreeUniversalEdgeMin_one.le)

private lemma card_edgeSet_le_of_copy {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H.Copy G) (hfin : G.edgeSet.Finite) : H.edgeSet.ncard ≤ G.edgeSet.ncard := by
  have : Finite G.edgeSet := hfin.to_subtype
  have : Finite H.edgeSet := Finite.of_injective f.mapEdgeSet f.mapEdgeSet.injective
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f.mapEdgeSet f.mapEdgeSet.injective

/-- Every finite `n`-tree-universal graph (`1 ≤ n`) has at least `n - 1` edges, since it contains
an `n`-vertex star tree. -/
theorem sub_one_le_treeUniversalEdgeMin {n : ℕ} (hn : 1 ≤ n) :
    n - 1 ≤ treeUniversalEdgeMin n := by
  apply le_treeUniversalEdgeMin
  intro k G hG
  let r : Fin n := ⟨0, hn⟩
  have hT : (SimpleGraph.starGraph r).IsTree := SimpleGraph.isTree_starGraph r
  rcases hG (SimpleGraph.starGraph r) hT with ⟨f⟩
  have hcard_star : (SimpleGraph.starGraph r).edgeSet.ncard + 1 = n := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hT.ncard_edgeSet_add_one
  have hle := card_edgeSet_le_of_copy f (Set.toFinite _)
  omega

/-- Exact small-value check: $\mathrm{s}(2) = 1$. -/
theorem spanningTreeUniversalEdgeMin_two : spanningTreeUniversalEdgeMin 2 = 1 := by
  apply le_antisymm
  · have htop : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
      have hT : (SimpleGraph.starGraph (0 : Fin 2)).IsTree := SimpleGraph.isTree_starGraph 0
      have heq : (⊤ : SimpleGraph (Fin 2)) = SimpleGraph.starGraph 0 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [SimpleGraph.starGraph_adj]
      rw [heq]
      have hcard := hT.ncard_edgeSet_add_one
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
      omega
    exact Nat.sInf_le ⟨⊤, isTreeUniversal_top_fin 2, htop⟩
  · exact (sub_one_le_treeUniversalEdgeMin (n := 2) (by omega)).trans
      (treeUniversalEdgeMin_le_spanningTreeUniversalEdgeMin 2)

/-- Exact small-value check: $\mathrm{s}^*(2) = 1$. -/
theorem treeUniversalEdgeMin_two : treeUniversalEdgeMin 2 = 1 :=
  le_antisymm
    ((treeUniversalEdgeMin_le_spanningTreeUniversalEdgeMin 2).trans
      spanningTreeUniversalEdgeMin_two.le)
    (sub_one_le_treeUniversalEdgeMin (n := 2) (by omega))

/-- Exact small-value check: $\mathrm{s}(3) = 2$. -/
theorem spanningTreeUniversalEdgeMin_three : spanningTreeUniversalEdgeMin 3 = 2 := by
  apply le_antisymm
  · let S : SimpleGraph (Fin 3) := SimpleGraph.starGraph 0
    have hS_tree : S.IsTree := SimpleGraph.isTree_starGraph 0
    have hS_univ : IsTreeUniversal 3 S := by
      intro T hT
      have hcardT : T.edgeSet.ncard = 2 := by
        have h := hT.ncard_edgeSet_add_one
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h
        omega
      -- Every 3-vertex tree has a vertex of degree 2 (hence is isomorphic to `starGraph 0`).
      have hex_deg : ∃ r : Fin 3, ∀ v : Fin 3, v ≠ r → T.Adj r v := by
        classical
        by_contra hno
        push Not at hno
        have hlt : ∀ r : Fin 3, T.degree r ≤ 1 := by
          intro r
          rcases hno r with ⟨v, hvr, hnv⟩
          have hsub : T.neighborFinset r ⊆ ({r, v}ᶜ : Finset (Fin 3)) := by
            intro w hw
            simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
            have hadj : T.Adj r w := (SimpleGraph.mem_neighborFinset T r w).mp hw
            exact ⟨(T.ne_of_adj hadj).symm, fun h ↦ hnv (h ▸ hadj)⟩
          have hcard_c : ({r, v}ᶜ : Finset (Fin 3)).card = 1 := by
            rw [Finset.card_compl, Finset.card_pair hvr.symm, Fintype.card_fin]
          calc T.degree r = (T.neighborFinset r).card := rfl
            _ ≤ ({r, v}ᶜ : Finset (Fin 3)).card := Finset.card_le_card hsub
            _ = 1 := hcard_c
        have hsum := T.sum_degrees_eq_twice_card_edges
        have hsum_le : ∑ v : Fin 3, T.degree v ≤ 3 :=
          (Finset.sum_le_sum fun v _ ↦ hlt v).trans (by simp)
        have hed : T.edgeFinset.card = 2 := by
          rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
          exact hcardT
        omega
      rcases hex_deg with ⟨r, hr⟩
      have hT_le : T ≤ SimpleGraph.starGraph r := by
        intro u v huv
        by_contra hnot
        have hru : u ≠ r := fun h ↦ hnot (by
          rw [SimpleGraph.starGraph_adj]
          exact ⟨T.ne_of_adj huv, Or.inl h⟩)
        have hrv : v ≠ r := fun h ↦ hnot (by
          rw [SimpleGraph.starGraph_adj]
          exact ⟨T.ne_of_adj huv, Or.inr h⟩)
        have h1 : T.Adj r u := hr u hru
        have h2 : T.Adj r v := hr v hrv
        have hcyc : (Walk.cons h1 (Walk.cons huv (Walk.cons h2.symm Walk.nil))).IsCycle := by
          refine Walk.IsCycle.mk ?_ ?_
          · refine Walk.IsCircuit.mk ?_ ?_
            · simp [Walk.isTrail_def, hru, hrv, T.ne_of_adj huv, hru.symm, hrv.symm]
            · simp
          · simp [hru, hrv, T.ne_of_adj huv]
        exact hT.isAcyclic _ hcyc
      have heq_r : SimpleGraph.starGraph r ≃g S :=
        { toEquiv := Equiv.swap r 0
          map_rel_iff' := by
            intro a b
            simp only [S, SimpleGraph.starGraph_adj, Equiv.swap_apply_def]
            by_cases ha : a = r <;> by_cases hb : b = r <;>
              by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;>
              aesop }
      exact (SimpleGraph.IsContained.of_le hT_le).trans heq_r.isContained
    have hS_card : S.edgeSet.ncard = 2 := by
      have h := hS_tree.ncard_edgeSet_add_one
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h
      omega
    exact Nat.sInf_le ⟨S, hS_univ, hS_card⟩
  · exact (sub_one_le_treeUniversalEdgeMin (n := 3) (by omega)).trans
      (treeUniversalEdgeMin_le_spanningTreeUniversalEdgeMin 3)

/-- Exact small-value check: $\mathrm{s}^*(3) = 2$. -/
theorem treeUniversalEdgeMin_three : treeUniversalEdgeMin 3 = 2 :=
  le_antisymm
    ((treeUniversalEdgeMin_le_spanningTreeUniversalEdgeMin 3).trans
      spanningTreeUniversalEdgeMin_three.le)
    (sub_one_le_treeUniversalEdgeMin (n := 3) (by omega))

end

end Papers.arxiv_2311_01488
