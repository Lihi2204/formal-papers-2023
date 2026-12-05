module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Cook, Keld Helsgaun, Stefan Hougardy, and Rasmus T. Schroeder, "Local elimination in the
traveling salesman problem", arXiv:2307.07054 (v1), https://arxiv.org/abs/2307.07054v1. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2307_07054.Witnesses

/-!
# Set Witness Families, Non-Pairs, and Full-Witness Families

This module formalizes set witness families, non-pair elimination, and full-witness bootstrapping
for local edge elimination in the symmetric traveling salesman problem (TSP) from Cook, Helsgaun,
Hougardy, and Schroeder (`arXiv:2307.07054v1`), proved under standard Lean axioms:

1. **Set witness families and non-pair elimination (Section 2.5)**:
   $F_0$-witness families (`IsSetWitnessFamily`, `isIncompatible_of_isSetWitnessFamily`),
   two-edge path incompatibility (`isIncompatible_pair_of_isSetWitnessFamily`), non-pair pruning
   (`isIncompatible_of_nonPair_subset`), and exclusion of the third midpoint edge $yv$ from any
   tour containing $x-y-z$ (`not_mem_tour_of_twoEdgePath`,
   `isIncompatible_twoEdgePath_insert_third`, `twoEdgePathNeighborWitnessFamily`,
   `isSetWitnessFamily_twoEdgePathNeighborWitnessFamily`).
2. **Full-witness families (Section 5.1.1)**:
   full-witness families (`IsFullWitnessFamily`), multi-edge elimination
   (`isEliminatedEdge_of_isFullWitnessFamily`), the full-witness incompatibility test
   (`isIncompatible_of_isFullWitnessFamily`), local vertex-rooted full-witness families
   (`isFullWitnessFamily_of_vertex`), and tree refinement and bootstrapping
   (`IsFullWitnessFamily.refine`, `IsFullWitnessFamily.erase_of_isIncompatible`,
   `IsFullWitnessFamily.bootstrap_erase`).

## Main declarations

* `Papers.arxiv_2307_07054.IsSetWitnessFamily`,
  `Papers.arxiv_2307_07054.isIncompatible_of_isSetWitnessFamily`,
  `Papers.arxiv_2307_07054.isIncompatible_pair_of_isSetWitnessFamily`,
  `Papers.arxiv_2307_07054.isIncompatible_of_nonPair_subset`,
  `Papers.arxiv_2307_07054.not_mem_tour_of_twoEdgePath`,
  `Papers.arxiv_2307_07054.isIncompatible_twoEdgePath_insert_third`,
  `Papers.arxiv_2307_07054.twoEdgePathNeighborWitnessFamily`,
  `Papers.arxiv_2307_07054.isSetWitnessFamily_twoEdgePathNeighborWitnessFamily`: Set witness
  families and non-pair elimination.
* `Papers.arxiv_2307_07054.IsFullWitnessFamily`,
  `Papers.arxiv_2307_07054.isEliminatedEdge_of_isFullWitnessFamily`,
  `Papers.arxiv_2307_07054.isIncompatible_of_isFullWitnessFamily`,
  `Papers.arxiv_2307_07054.isFullWitnessFamily_of_vertex`,
  `Papers.arxiv_2307_07054.IsFullWitnessFamily.refine`,
  `Papers.arxiv_2307_07054.IsFullWitnessFamily.bootstrap_erase`: Full-witness families and
  bootstrapping.

## Source correspondence

* Section 2.5 (`\subsection{Non-pairs}`, lines 517–527): $\{xy, yz\}$-witness families, non-pair
  pruning, and midpoint third-edge exclusion for $yv$ on a two-edge path $x-y-z$.
* Section 5.1.1 (`\subsubsection{Full-witness families}`, lines 984–995): full-witness families,
  edge elimination and edge-set incompatibility tests against a full-witness family, local
  vertex-rooted full-witness families, and bootstrapping.
-/

public section

namespace Papers.arxiv_2307_07054

open Finset SimpleGraph

/-! ### Section 2.5: Set witness families and non-pair elimination -/

section SetWitnessFamilies

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite family `Q` of edge sets is an *`F₀`-witness family* in `G` if every `F ∈ Q` is a
subset of `G.edgeFinset` containing `F₀` as a subset, and every tour `T` of `G` with
`F₀ ⊆ T.edgeSet` contains some `F ∈ Q` as a subset of `T.edgeSet`. -/
structure IsSetWitnessFamily (G : SimpleGraph V) [DecidableRel G.Adj]
    (F₀ : Finset (Sym2 V)) (Q : Finset (Finset (Sym2 V))) : Prop where
  /-- Every witness set `F ∈ Q` is a subset of `G.edgeFinset`. -/
  subset_edgeFinset : ∀ F ∈ Q, F ⊆ G.edgeFinset
  /-- Every witness set `F ∈ Q` contains `F₀` as a subset. -/
  subset_of_mem : ∀ F ∈ Q, F₀ ⊆ F
  /-- Every tour `T` of `G` containing `F₀` contains some `F ∈ Q` as a subset of `T.edgeSet`. -/
  exists_subset_tour : ∀ T : Tour G, F₀ ⊆ T.edgeSet → ∃ F ∈ Q, F ⊆ T.edgeSet

lemma isSetWitnessFamily_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (F₀ : Finset (Sym2 V)) (Q : Finset (Finset (Sym2 V))) :
    IsSetWitnessFamily G F₀ Q ↔
      (∀ F ∈ Q, F ⊆ G.edgeFinset) ∧ (∀ F ∈ Q, F₀ ⊆ F) ∧
        (∀ T : Tour G, F₀ ⊆ T.edgeSet → ∃ F ∈ Q, F ⊆ T.edgeSet) :=
  ⟨fun h ↦ ⟨h.subset_edgeFinset, h.subset_of_mem, h.exists_subset_tour⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

variable {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp, grind =]
lemma isSetWitnessFamily_iff {F₀ : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))} :
    IsSetWitnessFamily G F₀ Q ↔
      (∀ F ∈ Q, F ⊆ G.edgeFinset) ∧ (∀ F ∈ Q, F₀ ⊆ F) ∧
        (∀ T : Tour G, F₀ ⊆ T.edgeSet → ∃ F ∈ Q, F ⊆ T.edgeSet) :=
  isSetWitnessFamily_def G F₀ Q

/-- A family `Q` is a `{e}`-witness family if and only if it is an `e`-witness family. -/
theorem isSetWitnessFamily_singleton_iff {e : Sym2 V} {Q : Finset (Finset (Sym2 V))} :
    IsSetWitnessFamily G {e} Q ↔ IsEdgeWitnessFamily G e Q := by
  simp [isSetWitnessFamily_iff, isEdgeWitnessFamily_iff]

/-- For any edge subset `F₀ ⊆ G.edgeFinset`, the singleton family `{F₀}` is an `F₀`-witness
family. -/
theorem isSetWitnessFamily_singleton {F₀ : Finset (Sym2 V)} (hF₀ : F₀ ⊆ G.edgeFinset) :
    IsSetWitnessFamily G F₀ {F₀} := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF
    rw [mem_singleton.mp hF]
    exact hF₀
  · intro F hF
    rw [mem_singleton.mp hF]
  · intro T hFT
    exact ⟨F₀, mem_singleton_self _, hFT⟩

/-- Refining an `F₀`-witness family `Q` by replacing a member `F₁ ∈ Q` with a sub-family `Q_sub`
covering all tours that contain `F₁` produces an `F₀`-witness family. -/
theorem IsSetWitnessFamily.refine {F₀ : Finset (Sym2 V)} {Q : Finset (Finset (Sym2 V))}
    (hQ : IsSetWitnessFamily G F₀ Q) {F₁ : Finset (Sym2 V)} (hF₁ : F₁ ∈ Q)
    {Q_sub : Finset (Finset (Sym2 V))}
    (hsub : ∀ F ∈ Q_sub, F ⊆ G.edgeFinset ∧ F₁ ⊆ F)
    (htour : ∀ T : Tour G, F₁ ⊆ T.edgeSet → ∃ F ∈ Q_sub, F ⊆ T.edgeSet) :
    IsSetWitnessFamily G F₀ (Q.erase F₁ ∪ Q_sub) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF
    rcases mem_union.mp hF with hF_old | hF_new
    · exact hQ.subset_edgeFinset F (mem_of_mem_erase hF_old)
    · exact (hsub F hF_new).1
  · intro F hF
    rcases mem_union.mp hF with hF_old | hF_new
    · exact hQ.subset_of_mem F (mem_of_mem_erase hF_old)
    · exact (hQ.subset_of_mem F₁ hF₁).trans (hsub F hF_new).2
  · intro T hF₀T
    obtain ⟨F, hFQ, hFT⟩ := hQ.exists_subset_tour T hF₀T
    by_cases hEq : F = F₁
    · subst hEq
      obtain ⟨F', hF'Q, hF'T⟩ := htour T hFT
      exact ⟨F', mem_union_right _ hF'Q, hF'T⟩
    · exact ⟨F, mem_union_left _ (mem_erase.mpr ⟨hEq, hFQ⟩), hFT⟩

/-- If `Q` is an `F₀`-witness family in `G` such that every `F ∈ Q` is incompatible with TSP
optimality for edge lengths `d`, then `F₀` is incompatible with TSP optimality. -/
theorem isIncompatible_of_isSetWitnessFamily {d : Sym2 V → ℝ} {F₀ : Finset (Sym2 V)}
    {Q : Finset (Finset (Sym2 V))} (hQ : IsSetWitnessFamily G F₀ Q)
    (hInc : ∀ F ∈ Q, IsIncompatible G d F) :
    IsIncompatible G d F₀ := by
  rw [isIncompatible_iff]
  intro T hT hF₀
  obtain ⟨F, hFQ, hFT⟩ := hQ.exists_subset_tour T hF₀
  exact isIncompatible_iff.mp (hInc F hFQ) T hT hFT

/-- **Pair elimination via a `{s(x, y), s(y, z)}`-witness family**: if `Q` is a
`{s(x, y), s(y, z)}`-witness family in `G` and every `F ∈ Q` is incompatible with TSP optimality,
then the two-edge path `{s(x, y), s(y, z)}` is incompatible with TSP optimality. -/
theorem isIncompatible_pair_of_isSetWitnessFamily {d : Sym2 V → ℝ} {x y z : V}
    {Q : Finset (Finset (Sym2 V))}
    (hQ : IsSetWitnessFamily G {s(x, y), s(y, z)} Q)
    (hInc : ∀ F ∈ Q, IsIncompatible G d F) :
    IsIncompatible G d {s(x, y), s(y, z)} :=
  isIncompatible_of_isSetWitnessFamily hQ hInc

end SetWitnessFamilies

section NonPairProperties

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- **Non-pair pruning**: if a pair of edges `{s(x, y), s(y, z)}` is incompatible with TSP
optimality, then any edge set `F` containing both `s(x, y)` and `s(y, z)` is incompatible with TSP
optimality and can be discarded during edge elimination or edge fixing. -/
theorem isIncompatible_of_nonPair_subset {d : Sym2 V → ℝ} {x y z : V} {F : Finset (Sym2 V)}
    (hPair : IsIncompatible G d {s(x, y), s(y, z)})
    (hxy : s(x, y) ∈ F) (hyz : s(y, z) ∈ F) :
    IsIncompatible G d F := by
  refine hPair.mono ?_
  intro e he
  simp only [mem_insert, mem_singleton] at he
  rcases he with rfl | rfl
  · exact hxy
  · exact hyz

/-- **Midpoint third-edge exclusion**: in any tour `T : Tour G` containing the two-edge path
$x-y-z$ (`x ≠ z`, `s(x, y) ∈ T.edgeSet`, `s(y, z) ∈ T.edgeSet`), no third edge `s(y, v)` incident
to `y` (`v ≠ x`, `v ≠ z`) can belong to `T.edgeSet`. -/
theorem not_mem_tour_of_twoEdgePath (T : Tour G) {x y z v : V}
    (hxz : x ≠ z) (hxy : s(x, y) ∈ T.edgeSet) (hyz : s(y, z) ∈ T.edgeSet)
    (hvx : v ≠ x) (hvz : v ≠ z) :
    s(y, v) ∉ T.edgeSet :=
  T.not_mem_edgeSet_of_two_incident hxz hvx hvz (Sym2.eq_swap ▸ hxy) hyz

/-- For any two-edge path $x-y-z$ (`x ≠ z`) and any vertex `v` (`v ≠ x`, `v ≠ z`), the three-edge
star `{s(x, y), s(y, z), s(y, v)}` at midpoint `y` is contained in no tour of `G` and is therefore
incompatible with TSP optimality. -/
theorem isIncompatible_twoEdgePath_insert_third {d : Sym2 V → ℝ} {x y z v : V}
    (hxz : x ≠ z) (hvx : v ≠ x) (hvz : v ≠ z) :
    IsIncompatible G d {s(x, y), s(y, z), s(y, v)} := by
  refine isIncompatible_of_not_subset_any_tour fun T hsub ↦ ?_
  have hxy : s(x, y) ∈ T.edgeSet := hsub (by simp)
  have hyz : s(y, z) ∈ T.edgeSet := hsub (by simp)
  have hyv : s(y, v) ∈ T.edgeSet := hsub (by simp)
  exact not_mem_tour_of_twoEdgePath T hxz hxy hyz hvx hvz hyv

variable [Fintype V]

/-- The `{s(x, y), s(y, z)}`-witness family obtained at a second-move Tutte vertex `v` (`v ≠ x`,
`v ≠ z`) by restricting Hamilton reveals at `v` to pairs of neighbors in
`(G.neighborFinset v).erase y`, taking immediate advantage of the fact that `s(y, v)` cannot belong
to any tour containing $x-y-z$. -/
def twoEdgePathNeighborWitnessFamily (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y z v : V) : Finset (Finset (Sym2 V)) :=
  (((G.neighborFinset v).erase y).offDiag).image
    (fun uw ↦ {s(x, y), s(y, z), s(v, uw.1), s(v, uw.2)})

lemma twoEdgePathNeighborWitnessFamily_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y z v : V) :
    twoEdgePathNeighborWitnessFamily G x y z v =
      (((G.neighborFinset v).erase y).offDiag).image
        (fun uw ↦ {s(x, y), s(y, z), s(v, uw.1), s(v, uw.2)}) := by rfl

variable [DecidableRel G.Adj]

@[simp, grind =]
lemma mem_twoEdgePathNeighborWitnessFamily_iff {x y z v : V} {F : Finset (Sym2 V)} :
    F ∈ twoEdgePathNeighborWitnessFamily G x y z v ↔
      ∃ u w : V, u ≠ w ∧ u ≠ y ∧ w ≠ y ∧ G.Adj v u ∧ G.Adj v w ∧
        F = {s(x, y), s(y, z), s(v, u), s(v, w)} := by
  rw [twoEdgePathNeighborWitnessFamily_def, mem_image]
  constructor
  · rintro ⟨⟨u, w⟩, huw, rfl⟩
    rw [mem_offDiag, mem_erase, mem_erase, mem_neighborFinset, mem_neighborFinset] at huw
    exact ⟨u, w, huw.2.2, huw.1.1, huw.2.1.1, huw.1.2, huw.2.1.2, rfl⟩
  · rintro ⟨u, w, huw, huy, hwy, hvu, hvw, rfl⟩
    refine ⟨(u, w), mem_offDiag.mpr ⟨?_, ?_, huw⟩, rfl⟩
    · exact mem_erase.mpr ⟨huy, (G.mem_neighborFinset v u).mpr hvu⟩
    · exact mem_erase.mpr ⟨hwy, (G.mem_neighborFinset v w).mpr hvw⟩

/-- For any two-edge path $x-y-z$ in `G` (`G.Adj x y`, `G.Adj y z`, `x ≠ z`) and any vertex `v`
with `v ≠ x` and `v ≠ z`, `twoEdgePathNeighborWitnessFamily G x y z v` (which excludes all reveals
using `s(y, v)`) is a `{s(x, y), s(y, z)}`-witness family. -/
theorem isSetWitnessFamily_twoEdgePathNeighborWitnessFamily {x y z v : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z) (hvx : v ≠ x) (hvz : v ≠ z) :
    IsSetWitnessFamily G {s(x, y), s(y, z)}
      (twoEdgePathNeighborWitnessFamily G x y z v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨u, w, _, _, _, hvu, hvw, rfl⟩ :=
      mem_twoEdgePathNeighborWitnessFamily_iff.mp hF
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_edgeFinset.mpr hxy
    · exact mem_edgeFinset.mpr hyz
    · exact mem_edgeFinset.mpr hvu
    · exact mem_edgeFinset.mpr hvw
  · intro F hF
    obtain ⟨u, w, _, _, _, _, _, rfl⟩ :=
      mem_twoEdgePathNeighborWitnessFamily_iff.mp hF
    intro e he
    simp only [mem_insert, mem_singleton] at he ⊢
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · intro T hsub
    have hxyT : s(x, y) ∈ T.edgeSet := hsub (by simp)
    have hyzT : s(y, z) ∈ T.edgeSet := hsub (by simp)
    have hyv_not : s(y, v) ∉ T.edgeSet :=
      not_mem_tour_of_twoEdgePath T hxz hxyT hyzT hvx hvz
    obtain ⟨u, w, huw, hvu, hvw, hinc⟩ := T.exists_incidentEdges_eq_pair v
    have hvuT : s(v, u) ∈ T.edgeSet := by
      have : s(v, u) ∈ incidentEdges T.edgeSet v := by rw [hinc]; simp
      exact (mem_incidentEdges_iff.mp this).1
    have hvwT : s(v, w) ∈ T.edgeSet := by
      have : s(v, w) ∈ incidentEdges T.edgeSet v := by rw [hinc]; simp
      exact (mem_incidentEdges_iff.mp this).1
    have huy : u ≠ y := by
      rintro rfl
      exact hyv_not (Sym2.eq_swap ▸ hvuT)
    have hwy : w ≠ y := by
      rintro rfl
      exact hyv_not (Sym2.eq_swap ▸ hvwT)
    refine ⟨{s(x, y), s(y, z), s(v, u), s(v, w)},
      mem_twoEdgePathNeighborWitnessFamily_iff.mpr ⟨u, w, huw, huy, hwy, hvu, hvw, rfl⟩, ?_⟩
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hxyT
    · exact hyzT
    · exact hvuT
    · exact hvwT

end NonPairProperties

/-! ### Section 5.1.1: Full-witness families and bootstrapping -/

section FullWitnessFamilies

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite family `Q` of edge sets is a *full-witness family* for `(G, d)` if every `F ∈ Q` is a
subset of `G.edgeFinset` and every optimal tour `T` of `(G, d)` satisfies `F ⊆ T.edgeSet` for some
`F ∈ Q`. -/
structure IsFullWitnessFamily (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℝ) (Q : Finset (Finset (Sym2 V))) : Prop where
  /-- Every witness set `F ∈ Q` is a subset of `G.edgeFinset`. -/
  subset_edgeFinset : ∀ F ∈ Q, F ⊆ G.edgeFinset
  /-- Every optimal tour `T` of `(G, d)` contains some `F ∈ Q` as a subset of `T.edgeSet`. -/
  exists_subset_optimal : ∀ T : Tour G, T.IsOptimal d → ∃ F ∈ Q, F ⊆ T.edgeSet

lemma isFullWitnessFamily_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℝ) (Q : Finset (Finset (Sym2 V))) :
    IsFullWitnessFamily G d Q ↔
      (∀ F ∈ Q, F ⊆ G.edgeFinset) ∧
        (∀ T : Tour G, T.IsOptimal d → ∃ F ∈ Q, F ⊆ T.edgeSet) :=
  ⟨fun h ↦ ⟨h.subset_edgeFinset, h.exists_subset_optimal⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

variable {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp, grind =]
lemma isFullWitnessFamily_iff {d : Sym2 V → ℝ} {Q : Finset (Finset (Sym2 V))} :
    IsFullWitnessFamily G d Q ↔
      (∀ F ∈ Q, F ⊆ G.edgeFinset) ∧
        (∀ T : Tour G, T.IsOptimal d → ∃ F ∈ Q, F ⊆ T.edgeSet) :=
  isFullWitnessFamily_def G d Q

/-- The trivial root family `{∅}` (a Hamilton-Tutte tree with no starting edge or path) is a
full-witness family for `(G, d)`. -/
theorem isFullWitnessFamily_singleton_empty (d : Sym2 V → ℝ) :
    IsFullWitnessFamily G d {∅} := by
  refine ⟨?_, ?_⟩
  · intro F hF
    rw [mem_singleton.mp hF]
    exact empty_subset _
  · intro T _
    exact ⟨∅, mem_singleton_self _, empty_subset _⟩

/-- **Full-Witness Family Edge Elimination**: if `Q` is a full-witness family for `(G, d)` and
`F ∪ {f}` is incompatible with TSP optimality for every `F ∈ Q`, then the edge `f` can be
eliminated from `(G, d)`. -/
theorem isEliminatedEdge_of_isFullWitnessFamily {d : Sym2 V → ℝ}
    {Q : Finset (Finset (Sym2 V))} (hQ : IsFullWitnessFamily G d Q) {f : Sym2 V}
    (hInc : ∀ F ∈ Q, IsIncompatible G d (F ∪ {f})) :
    IsEliminatedEdge G d f := by
  rw [isEliminatedEdge_iff]
  intro T hT hfT
  obtain ⟨F, hFQ, hFT⟩ := hQ.exists_subset_optimal T hT
  exact isIncompatible_iff.mp (hInc F hFQ) T hT
    (union_subset hFT (singleton_subset_iff.mpr hfT))

/-- **Full-Witness Family Incompatibility Test**: if `Q` is a full-witness family for `(G, d)` and
`F_i ∪ F` is incompatible with TSP optimality for every `F_i ∈ Q`, then `F` is incompatible with
TSP optimality. -/
theorem isIncompatible_of_isFullWitnessFamily {d : Sym2 V → ℝ}
    {Q : Finset (Finset (Sym2 V))} (hQ : IsFullWitnessFamily G d Q) {F : Finset (Sym2 V)}
    (hInc : ∀ F_i ∈ Q, IsIncompatible G d (F_i ∪ F)) :
    IsIncompatible G d F := by
  rw [isIncompatible_iff]
  intro T hT hFT
  obtain ⟨F_i, hFiQ, hFiT⟩ := hQ.exists_subset_optimal T hT
  exact isIncompatible_iff.mp (hInc F_i hFiQ) T hT (union_subset hFiT hFT)

/-- **Local vertex-rooted full-witness family**: for any vertex `v : V`, the family of all pairs
`{s(v, x), s(v, y)}` of distinct edges in `G` incident to `v` is a full-witness family for
`(G, d)`. -/
theorem isFullWitnessFamily_of_vertex (d : Sym2 V → ℝ) (v : V) :
    IsFullWitnessFamily G d
      (((G.neighborFinset v).offDiag).image (fun xy ↦ {s(v, xy.1), s(v, xy.2)})) := by
  refine ⟨?_, ?_⟩
  · intro F hF
    rw [mem_image] at hF
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hF
    rw [mem_offDiag, mem_neighborFinset, mem_neighborFinset] at hxy
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact mem_edgeFinset.mpr hxy.1
    · exact mem_edgeFinset.mpr hxy.2.1
  · intro T _
    obtain ⟨x, y, hxy, hvx, hvy, hinc⟩ := T.exists_incidentEdges_eq_pair v
    have hvxT : s(v, x) ∈ T.edgeSet := by
      have : s(v, x) ∈ incidentEdges T.edgeSet v := by rw [hinc]; simp
      exact (mem_incidentEdges_iff.mp this).1
    have hvyT : s(v, y) ∈ T.edgeSet := by
      have : s(v, y) ∈ incidentEdges T.edgeSet v := by rw [hinc]; simp
      exact (mem_incidentEdges_iff.mp this).1
    refine ⟨{s(v, x), s(v, y)}, mem_image.mpr ⟨(x, y), ?_, rfl⟩, ?_⟩
    · exact mem_offDiag.mpr
        ⟨(G.mem_neighborFinset v x).mpr hvx, (G.mem_neighborFinset v y).mpr hvy, hxy⟩
    · intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact hvxT
      · exact hvyT

/-- Growing a full-witness family `Q` by expanding a leaf `F₀ ∈ Q` into a sub-family `Q_sub`
covering all optimal tours that contain `F₀` preserves the full-witness family property. -/
theorem IsFullWitnessFamily.refine {d : Sym2 V → ℝ} {Q : Finset (Finset (Sym2 V))}
    (hQ : IsFullWitnessFamily G d Q) {F₀ : Finset (Sym2 V)}
    {Q_sub : Finset (Finset (Sym2 V))}
    (hsub : ∀ F ∈ Q_sub, F ⊆ G.edgeFinset)
    (hopt : ∀ T : Tour G, T.IsOptimal d → F₀ ⊆ T.edgeSet → ∃ F ∈ Q_sub, F ⊆ T.edgeSet) :
    IsFullWitnessFamily G d (Q.erase F₀ ∪ Q_sub) := by
  refine ⟨?_, ?_⟩
  · intro F hF
    rcases mem_union.mp hF with hF₁ | hF₂
    · exact hQ.subset_edgeFinset F (mem_of_mem_erase hF₁)
    · exact hsub F hF₂
  · intro T hT
    obtain ⟨F₁, hF₁Q, hF₁T⟩ := hQ.exists_subset_optimal T hT
    by_cases hEq : F₁ = F₀
    · subst hEq
      obtain ⟨F₂, hF₂Q, hF₂T⟩ := hopt T hT hF₁T
      exact ⟨F₂, mem_union_right _ hF₂Q, hF₂T⟩
    · exact ⟨F₁, mem_union_left _ (mem_erase.mpr ⟨hEq, hF₁Q⟩), hF₁T⟩

/-- Pruning an incompatible leaf `F₀` from a full-witness family `Q` preserves the full-witness
family property. -/
theorem IsFullWitnessFamily.erase_of_isIncompatible {d : Sym2 V → ℝ}
    {Q : Finset (Finset (Sym2 V))} (hQ : IsFullWitnessFamily G d Q)
    {F₀ : Finset (Sym2 V)} (hInc : IsIncompatible G d F₀) :
    IsFullWitnessFamily G d (Q.erase F₀) := by
  refine ⟨fun F hF ↦ hQ.subset_edgeFinset F (mem_of_mem_erase hF), fun T hT ↦ ?_⟩
  obtain ⟨F, hFQ, hFT⟩ := hQ.exists_subset_optimal T hT
  refine ⟨F, mem_erase.mpr ⟨?_, hFQ⟩, hFT⟩
  rintro rfl
  exact isIncompatible_iff.mp hInc T hT hFT

/-- **Bootstrapping full-witness families**: a previously constructed full-witness family `Q_prev`
can be used to prune any branch `F₀` of a new full-witness family `Q` whenever `F_i ∪ F₀` is
incompatible with TSP optimality for every `F_i ∈ Q_prev`. -/
theorem IsFullWitnessFamily.bootstrap_erase {d : Sym2 V → ℝ}
    {Q Q_prev : Finset (Finset (Sym2 V))}
    (hQ : IsFullWitnessFamily G d Q) (hQ_prev : IsFullWitnessFamily G d Q_prev)
    {F₀ : Finset (Sym2 V)} (hInc : ∀ F_i ∈ Q_prev, IsIncompatible G d (F_i ∪ F₀)) :
    IsFullWitnessFamily G d (Q.erase F₀) :=
  hQ.erase_of_isIncompatible (isIncompatible_of_isFullWitnessFamily hQ_prev hInc)

end FullWitnessFamilies

end Papers.arxiv_2307_07054
