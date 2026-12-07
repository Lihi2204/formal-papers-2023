module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Asthana, Shreev Goyal, "Rainbow Stars
   and Rota's Basis Conjecture for Graphic Matroids", arXiv:2310.19242,
   https://arxiv.org/abs/2310.19242v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19242.Defs

/-!
# Monochromatic Spanning Colorings and Rainbow Tree, Star, and Path Decompositions

Formalization of monochromatic spanning tree, star, and path colorings, unordered rainbow
decompositions, indexed rainbow families, vertex-degree summation, and `TreesToTrees` /
`StarsToStars` / `PathsToPaths` predicates for Asthana and Goyal (`arXiv:2310.19242v2`,
*"Rainbow Stars and Rota's Basis Conjecture for Graphic Matroids"*).

## Main declarations

* `Papers.arxiv_2310_19242.IsMonoSpanningTreeColoring`,
  `Papers.arxiv_2310_19242.IsMonoSpanningStarColoring`,
  `Papers.arxiv_2310_19242.IsMonoSpanningPathColoring`: monochromatic spanning tree, star, and
  path colorings, connectedness, looplessness, edge counting, and degree sums.
* `Papers.arxiv_2310_19242.isRainbowSpanningTree_image_edgeSet_eq_univ`,
  `Papers.arxiv_2310_19242.isRainbowSpanningTree_existsUnique_mem_edgeSet_color`: color-use
  uniqueness on rainbow spanning trees.
* `Papers.arxiv_2310_19242.IsRainbowSpanningTreeDecomp`,
  `Papers.arxiv_2310_19242.IsRainbowSpanningStarDecomp`,
  `Papers.arxiv_2310_19242.IsRainbowSpanningPathDecomp`,
  `Papers.arxiv_2310_19242.IsRainbowSpanningTreeFamily`,
  `Papers.arxiv_2310_19242.IsRainbowSpanningStarFamily`,
  `Papers.arxiv_2310_19242.IsRainbowSpanningPathFamily`: unordered decompositions, indexed
  families, degree summation, and conversion equivalences.
* `Papers.arxiv_2310_19242.TreesToTrees`, `Papers.arxiv_2310_19242.StarsToStars`,
  `Papers.arxiv_2310_19242.PathsToPaths`: main decomposition predicates and family
  characterizations.

## Source correspondence

Source paper: Anant Asthana and Shreev Goyal, `arXiv:2310.19242v2` (`main.tex`):

* Section 2: `IsMonoSpanningTreeColoring`, `IsMonoSpanningStarColoring`,
  `IsRainbowSpanningTreeDecomp`, `IsRainbowSpanningStarDecomp`, `TreesToTrees`, `StarsToStars`.
* Section 4: `IsMonoSpanningPathColoring`,
  `IsRainbowSpanningPathDecomp`, `PathsToPaths`.

## Formalization Notes

None.
-/

public section

open Set Function Finset Graph
open scoped Graph

universe u v w

namespace Papers.arxiv_2310_19242

/-! ### 1. Monochromatic Spanning Tree, Star, and Path Colorings -/

section MonochromaticColorings

variable {α : Type u} {β : Type v} {ι : Type w} {G T : Graph α β} {c : β → ι}

/-- An edge coloring `c : β → ι` of `G` is a *monochromatic spanning tree coloring* if every color
class `colorClass G c k` is a spanning tree of `G`. -/
def IsMonoSpanningTreeColoring (G : Graph α β) (c : β → ι) : Prop :=
  ∀ k : ι, (colorClass G c k).IsSpanningTree G

/-- Unfolding characterization of `IsMonoSpanningTreeColoring`. -/
@[grind =] theorem isMonoSpanningTreeColoring_def (G : Graph α β) (c : β → ι) :
    IsMonoSpanningTreeColoring G c ↔ ∀ k : ι, (colorClass G c k).IsSpanningTree G := Iff.rfl

/-- Extract the spanning tree property for a given color `k`. -/
theorem IsMonoSpanningTreeColoring.isSpanningTree (h : IsMonoSpanningTreeColoring G c) (k : ι) :
    (colorClass G c k).IsSpanningTree G := h k

/-- An edge coloring `c : β → ι` of `G` is a *monochromatic spanning star coloring* if every color
class `colorClass G c k` is a spanning star of `G`. -/
def IsMonoSpanningStarColoring (G : Graph α β) (c : β → ι) : Prop :=
  ∀ k : ι, IsSpanningStar (colorClass G c k) G

/-- Unfolding characterization of `IsMonoSpanningStarColoring`. -/
@[grind =] theorem isMonoSpanningStarColoring_def (G : Graph α β) (c : β → ι) :
    IsMonoSpanningStarColoring G c ↔ ∀ k : ι, IsSpanningStar (colorClass G c k) G := Iff.rfl

/-- Extract the spanning star property for a given color `k`. -/
theorem IsMonoSpanningStarColoring.isSpanningStar (h : IsMonoSpanningStarColoring G c) (k : ι) :
    IsSpanningStar (colorClass G c k) G := h k

/-- Every monochromatic spanning star coloring is a monochromatic spanning tree coloring. -/
theorem IsMonoSpanningStarColoring.isMonoSpanningTreeColoring
    (h : IsMonoSpanningStarColoring G c) : IsMonoSpanningTreeColoring G c :=
  fun k ↦ (h k).isSpanningTree

/-- An edge coloring `c : β → ι` of `G` is a *monochromatic spanning path coloring* if every color
class `colorClass G c k` is a spanning path of `G`. -/
def IsMonoSpanningPathColoring (G : Graph α β) (c : β → ι) : Prop :=
  ∀ k : ι, IsSpanningPath (colorClass G c k) G

/-- Unfolding characterization of `IsMonoSpanningPathColoring`. -/
@[grind =] theorem isMonoSpanningPathColoring_def (G : Graph α β) (c : β → ι) :
    IsMonoSpanningPathColoring G c ↔ ∀ k : ι, IsSpanningPath (colorClass G c k) G := Iff.rfl

/-- Extract the spanning path property for a given color `k`. -/
theorem IsMonoSpanningPathColoring.isSpanningPath (h : IsMonoSpanningPathColoring G c) (k : ι) :
    IsSpanningPath (colorClass G c k) G := h k

/-- Every monochromatic spanning path coloring is a monochromatic spanning tree coloring. -/
theorem IsMonoSpanningPathColoring.isMonoSpanningTreeColoring
    (h : IsMonoSpanningPathColoring G c) : IsMonoSpanningTreeColoring G c :=
  fun k ↦ (h k).isSpanningTree

/-- If `ι` is nonempty and `G` admits a monochromatic spanning tree coloring, `G` is connected. -/
theorem IsMonoSpanningTreeColoring.connected [Nonempty ι]
    (h : IsMonoSpanningTreeColoring G c) : G.Connected :=
  let ⟨k⟩ := ‹Nonempty ι›; (h k).connected

/-- Every multigraph admitting a monochromatic spanning tree coloring is loopless. -/
theorem IsMonoSpanningTreeColoring.loopless (h : IsMonoSpanningTreeColoring G c) : G.Loopless where
  not_isLoopAt e x hloop :=
    (h (c e)).isTree.loopless.not_isLoopAt e x (colorClass_isLoopAt_iff.mpr ⟨hloop, rfl⟩)

/-- A finite-vertex multigraph with a monochromatic spanning tree coloring by finitely many colors
has finitely many edges. -/
theorem IsMonoSpanningTreeColoring.finite_edgeSet [Finite V(G)] [Finite ι]
    (h : IsMonoSpanningTreeColoring G c) : E(G).Finite := by
  rw [← iUnion_edgeSet_colorClass G c]
  refine finite_iUnion fun k ↦ ?_
  have _ : Finite V(colorClass G c k) := by rw [vertexSet_colorClass]; infer_instance
  exact (h k).isTree.finite_edgeSet

/-- In a finite-vertex multigraph with a monochromatic spanning tree coloring by `[Fintype ι]`,
`E(G).ncard = Fintype.card ι * (V(G).ncard - 1)`. -/
theorem IsMonoSpanningTreeColoring.ncard_edgeSet [Finite V(G)] [Fintype ι]
    (h : IsMonoSpanningTreeColoring G c) : E(G).ncard = Fintype.card ι * (V(G).ncard - 1) := by
  have _ : Finite E(G) := h.finite_edgeSet.to_subtype
  rw [← sum_ncard_edgeSet_colorClass G c]
  have hcard : ∀ k : ι, E(colorClass G c k).ncard = V(G).ncard - 1 := by
    intro k
    have _ : Finite V(colorClass G c k) := by rw [vertexSet_colorClass]; infer_instance
    have htree := (h k).isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [vertexSet_colorClass] at htree
    omega
  simp_rw [hcard]
  simp

/-- In a finite-vertex multigraph with a monochromatic spanning tree coloring by `[Fintype ι]`,
`G.degree v` equals the sum of the degrees of `v` across all color classes. -/
theorem IsMonoSpanningTreeColoring.degree_eq_sum [Finite V(G)] [Fintype ι]
    (h : IsMonoSpanningTreeColoring G c) (v : α) :
    G.degree v = ∑ k : ι, (colorClass G c k).degree v := by
  have _ : Finite E(G) := h.finite_edgeSet.to_subtype
  exact degree_eq_sum_degree_colorClass G c v

/-- When `Fintype.card ι = V(G).ncard - 1`, every rainbow spanning tree of `(G, c)` uses every color
in `ι`. -/
theorem isRainbowSpanningTree_image_edgeSet_eq_univ [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1) (hT : T.IsRainbowSpanningTree G c) :
    c '' E(T) = Set.univ := by
  have _ : Finite V(T) := by rw [hT.vertexSet_eq]; infer_instance
  have hEt : E(T).ncard = Fintype.card ι := by
    have hV := hT.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [hT.vertexSet_eq] at hV; omega
  have hnc : (c '' E(T)).ncard = (Set.univ : Set ι).ncard := by
    rw [hT.isRainbow.ncard_image_edgeSet, hEt, ncard_univ, Nat.card_eq_fintype_card]
  exact eq_of_subset_of_ncard_le (subset_univ _) hnc.ge finite_univ

/-- When `Fintype.card ι = V(G).ncard - 1`, every rainbow spanning tree of `(G, c)` contains a
unique edge of each color `k : ι`. -/
theorem isRainbowSpanningTree_existsUnique_mem_edgeSet_color [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1) (hT : T.IsRainbowSpanningTree G c) (k : ι) :
    ∃! e : β, e ∈ E(T) ∧ c e = k := by
  have hk : k ∈ c '' E(T) := by
    rw [isRainbowSpanningTree_image_edgeSet_eq_univ hcard hT]; exact mem_univ k
  obtain ⟨e, heT, hce⟩ := hk
  exact ⟨e, ⟨heT, hce⟩, fun e' ⟨he'T, hce'⟩ ↦
    hT.isRainbow.eq_of_mem he'T heT (hce'.trans hce.symm)⟩

end MonochromaticColorings

/-! ### 2. Rainbow Decompositions and Indexed Families -/

section Decompositions

variable {α : Type u} {β : Type v} {ι : Type w} {G : Graph α β} {c : β → ι}

/-- An unordered collection `D` of subgraphs of `G` is a *rainbow spanning tree decomposition* of
`(G, c)` if `D` has cardinality `Fintype.card ι`, consists of pairwise edge-disjoint rainbow
spanning trees of `(G, c)`, and covers `E(G)`. -/
def IsRainbowSpanningTreeDecomp (G : Graph α β) (c : β → ι) [Fintype ι]
    (D : Set (Graph α β)) : Prop :=
  D.encard = (Fintype.card ι : ℕ∞) ∧ (∀ T ∈ D, T.IsRainbowSpanningTree G c) ∧
    D.Pairwise (fun T₁ T₂ ↦ Disjoint E(T₁) E(T₂)) ∧ (⋃ T ∈ D, E(T)) = E(G)

/-- Unfolding characterization of `IsRainbowSpanningTreeDecomp`. -/
@[grind =] theorem isRainbowSpanningTreeDecomp_def (G : Graph α β) (c : β → ι) [Fintype ι]
    (D : Set (Graph α β)) :
    IsRainbowSpanningTreeDecomp G c D ↔
      D.encard = (Fintype.card ι : ℕ∞) ∧ (∀ T ∈ D, T.IsRainbowSpanningTree G c) ∧
        D.Pairwise (fun T₁ T₂ ↦ Disjoint E(T₁) E(T₂)) ∧ (⋃ T ∈ D, E(T)) = E(G) := Iff.rfl

theorem IsRainbowSpanningTreeDecomp.encard_eq [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningTreeDecomp G c D) : D.encard = (Fintype.card ι : ℕ∞) := hD.1

theorem IsRainbowSpanningTreeDecomp.isRainbowSpanningTree_of_mem [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningTreeDecomp G c D) {T : Graph α β} (hT : T ∈ D) :
    T.IsRainbowSpanningTree G c := hD.2.1 T hT

theorem IsRainbowSpanningTreeDecomp.pairwise_disjoint [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningTreeDecomp G c D) :
    D.Pairwise (fun T₁ T₂ ↦ Disjoint E(T₁) E(T₂)) := hD.2.2.1

theorem IsRainbowSpanningTreeDecomp.biUnion_edgeSet_eq [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningTreeDecomp G c D) : (⋃ T ∈ D, E(T)) = E(G) := hD.2.2.2

/-- An unordered collection `D` of subgraphs of `G` is a *rainbow spanning star decomposition* of
`(G, c)` if `D` has cardinality `Fintype.card ι`, consists of pairwise edge-disjoint rainbow
spanning stars of `(G, c)`, and covers `E(G)`. -/
def IsRainbowSpanningStarDecomp (G : Graph α β) (c : β → ι) [Fintype ι]
    (D : Set (Graph α β)) : Prop :=
  D.encard = (Fintype.card ι : ℕ∞) ∧ (∀ S ∈ D, IsRainbowSpanningStar S G c) ∧
    D.Pairwise (fun S₁ S₂ ↦ Disjoint E(S₁) E(S₂)) ∧ (⋃ S ∈ D, E(S)) = E(G)

/-- Unfolding characterization of `IsRainbowSpanningStarDecomp`. -/
@[grind =] theorem isRainbowSpanningStarDecomp_def (G : Graph α β) (c : β → ι) [Fintype ι]
    (D : Set (Graph α β)) :
    IsRainbowSpanningStarDecomp G c D ↔
      D.encard = (Fintype.card ι : ℕ∞) ∧ (∀ S ∈ D, IsRainbowSpanningStar S G c) ∧
        D.Pairwise (fun S₁ S₂ ↦ Disjoint E(S₁) E(S₂)) ∧ (⋃ S ∈ D, E(S)) = E(G) := Iff.rfl

theorem IsRainbowSpanningStarDecomp.encard_eq [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningStarDecomp G c D) : D.encard = (Fintype.card ι : ℕ∞) := hD.1

theorem IsRainbowSpanningStarDecomp.isRainbowSpanningStar_of_mem [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningStarDecomp G c D) {S : Graph α β} (hS : S ∈ D) :
    IsRainbowSpanningStar S G c := hD.2.1 S hS

theorem IsRainbowSpanningStarDecomp.pairwise_disjoint [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningStarDecomp G c D) :
    D.Pairwise (fun S₁ S₂ ↦ Disjoint E(S₁) E(S₂)) := hD.2.2.1

theorem IsRainbowSpanningStarDecomp.biUnion_edgeSet_eq [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningStarDecomp G c D) : (⋃ S ∈ D, E(S)) = E(G) := hD.2.2.2

/-- Every rainbow spanning star decomposition is a rainbow spanning tree decomposition. -/
theorem IsRainbowSpanningStarDecomp.isRainbowSpanningTreeDecomp [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningStarDecomp G c D) : IsRainbowSpanningTreeDecomp G c D :=
  ⟨hD.1, fun S hS ↦ (hD.2.1 S hS).isRainbowSpanningTree, hD.2.2.1, hD.2.2.2⟩

/-- An unordered collection `D` of subgraphs of `G` is a *rainbow spanning path decomposition* of
`(G, c)` if `D` has cardinality `Fintype.card ι`, consists of pairwise edge-disjoint rainbow
spanning paths of `(G, c)`, and covers `E(G)`. -/
def IsRainbowSpanningPathDecomp (G : Graph α β) (c : β → ι) [Fintype ι]
    (D : Set (Graph α β)) : Prop :=
  D.encard = (Fintype.card ι : ℕ∞) ∧ (∀ P ∈ D, IsRainbowSpanningPath P G c) ∧
    D.Pairwise (fun P₁ P₂ ↦ Disjoint E(P₁) E(P₂)) ∧ (⋃ P ∈ D, E(P)) = E(G)

/-- Unfolding characterization of `IsRainbowSpanningPathDecomp`. -/
@[grind =] theorem isRainbowSpanningPathDecomp_def (G : Graph α β) (c : β → ι) [Fintype ι]
    (D : Set (Graph α β)) :
    IsRainbowSpanningPathDecomp G c D ↔
      D.encard = (Fintype.card ι : ℕ∞) ∧ (∀ P ∈ D, IsRainbowSpanningPath P G c) ∧
        D.Pairwise (fun P₁ P₂ ↦ Disjoint E(P₁) E(P₂)) ∧ (⋃ P ∈ D, E(P)) = E(G) := Iff.rfl

theorem IsRainbowSpanningPathDecomp.encard_eq [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningPathDecomp G c D) : D.encard = (Fintype.card ι : ℕ∞) := hD.1

theorem IsRainbowSpanningPathDecomp.isRainbowSpanningPath_of_mem [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningPathDecomp G c D) {P : Graph α β} (hP : P ∈ D) :
    IsRainbowSpanningPath P G c := hD.2.1 P hP

theorem IsRainbowSpanningPathDecomp.pairwise_disjoint [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningPathDecomp G c D) :
    D.Pairwise (fun P₁ P₂ ↦ Disjoint E(P₁) E(P₂)) := hD.2.2.1

theorem IsRainbowSpanningPathDecomp.biUnion_edgeSet_eq [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningPathDecomp G c D) : (⋃ P ∈ D, E(P)) = E(G) := hD.2.2.2

/-- Every rainbow spanning path decomposition is a rainbow spanning tree decomposition. -/
theorem IsRainbowSpanningPathDecomp.isRainbowSpanningTreeDecomp [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningPathDecomp G c D) : IsRainbowSpanningTreeDecomp G c D :=
  ⟨hD.1, fun P hP ↦ (hD.2.1 P hP).isRainbowSpanningTree, hD.2.2.1, hD.2.2.2⟩

/-- An indexed family `T : ι → Graph α β` is a *rainbow spanning tree family* of `(G, c)` if every
`T i` is a rainbow spanning tree of `(G, c)`, the edge sets `E(T i)` are pairwise disjoint, and
their union is `E(G)`. -/
def IsRainbowSpanningTreeFamily (G : Graph α β) (c : β → ι) (T : ι → Graph α β) : Prop :=
  (∀ i : ι, (T i).IsRainbowSpanningTree G c) ∧
    Pairwise (Disjoint on fun i : ι ↦ E(T i)) ∧ (⋃ i : ι, E(T i)) = E(G)

/-- Unfolding characterization of `IsRainbowSpanningTreeFamily`. -/
@[grind =] theorem isRainbowSpanningTreeFamily_def (G : Graph α β) (c : β → ι)
    (T : ι → Graph α β) :
    IsRainbowSpanningTreeFamily G c T ↔
      (∀ i : ι, (T i).IsRainbowSpanningTree G c) ∧
        Pairwise (Disjoint on fun i : ι ↦ E(T i)) ∧ (⋃ i : ι, E(T i)) = E(G) := Iff.rfl

theorem IsRainbowSpanningTreeFamily.isRainbowSpanningTree {T : ι → Graph α β}
    (hT : IsRainbowSpanningTreeFamily G c T) (i : ι) : (T i).IsRainbowSpanningTree G c := hT.1 i

theorem IsRainbowSpanningTreeFamily.pairwise_disjoint {T : ι → Graph α β}
    (hT : IsRainbowSpanningTreeFamily G c T) : Pairwise (Disjoint on fun i : ι ↦ E(T i)) :=
  hT.2.1

theorem IsRainbowSpanningTreeFamily.iUnion_edgeSet_eq {T : ι → Graph α β}
    (hT : IsRainbowSpanningTreeFamily G c T) : (⋃ i : ι, E(T i)) = E(G) := hT.2.2

/-- An indexed family `S : ι → Graph α β` is a *rainbow spanning star family* of `(G, c)` if every
`S i` is a rainbow spanning star of `(G, c)`, the edge sets `E(S i)` are pairwise disjoint, and
their union is `E(G)`. -/
def IsRainbowSpanningStarFamily (G : Graph α β) (c : β → ι) (S : ι → Graph α β) : Prop :=
  (∀ i : ι, IsRainbowSpanningStar (S i) G c) ∧
    Pairwise (Disjoint on fun i : ι ↦ E(S i)) ∧ (⋃ i : ι, E(S i)) = E(G)

/-- Unfolding characterization of `IsRainbowSpanningStarFamily`. -/
@[grind =] theorem isRainbowSpanningStarFamily_def (G : Graph α β) (c : β → ι)
    (S : ι → Graph α β) :
    IsRainbowSpanningStarFamily G c S ↔
      (∀ i : ι, IsRainbowSpanningStar (S i) G c) ∧
        Pairwise (Disjoint on fun i : ι ↦ E(S i)) ∧ (⋃ i : ι, E(S i)) = E(G) := Iff.rfl

theorem IsRainbowSpanningStarFamily.isRainbowSpanningStar {S : ι → Graph α β}
    (hS : IsRainbowSpanningStarFamily G c S) (i : ι) : IsRainbowSpanningStar (S i) G c := hS.1 i

theorem IsRainbowSpanningStarFamily.pairwise_disjoint {S : ι → Graph α β}
    (hS : IsRainbowSpanningStarFamily G c S) : Pairwise (Disjoint on fun i : ι ↦ E(S i)) :=
  hS.2.1

theorem IsRainbowSpanningStarFamily.iUnion_edgeSet_eq {S : ι → Graph α β}
    (hS : IsRainbowSpanningStarFamily G c S) : (⋃ i : ι, E(S i)) = E(G) := hS.2.2

/-- Every rainbow spanning star family is a rainbow spanning tree family. -/
theorem IsRainbowSpanningStarFamily.isRainbowSpanningTreeFamily {S : ι → Graph α β}
    (hS : IsRainbowSpanningStarFamily G c S) : IsRainbowSpanningTreeFamily G c S :=
  ⟨fun i ↦ (hS.1 i).isRainbowSpanningTree, hS.2.1, hS.2.2⟩

/-- An indexed family `P : ι → Graph α β` is a *rainbow spanning path family* of `(G, c)` if every
`P i` is a rainbow spanning path of `(G, c)`, the edge sets `E(P i)` are pairwise disjoint, and
their union is `E(G)`. -/
def IsRainbowSpanningPathFamily (G : Graph α β) (c : β → ι) (P : ι → Graph α β) : Prop :=
  (∀ i : ι, IsRainbowSpanningPath (P i) G c) ∧
    Pairwise (Disjoint on fun i : ι ↦ E(P i)) ∧ (⋃ i : ι, E(P i)) = E(G)

/-- Unfolding characterization of `IsRainbowSpanningPathFamily`. -/
@[grind =] theorem isRainbowSpanningPathFamily_def (G : Graph α β) (c : β → ι)
    (P : ι → Graph α β) :
    IsRainbowSpanningPathFamily G c P ↔
      (∀ i : ι, IsRainbowSpanningPath (P i) G c) ∧
        Pairwise (Disjoint on fun i : ι ↦ E(P i)) ∧ (⋃ i : ι, E(P i)) = E(G) := Iff.rfl

theorem IsRainbowSpanningPathFamily.isRainbowSpanningPath {P : ι → Graph α β}
    (hP : IsRainbowSpanningPathFamily G c P) (i : ι) : IsRainbowSpanningPath (P i) G c := hP.1 i

theorem IsRainbowSpanningPathFamily.pairwise_disjoint {P : ι → Graph α β}
    (hP : IsRainbowSpanningPathFamily G c P) : Pairwise (Disjoint on fun i : ι ↦ E(P i)) :=
  hP.2.1

theorem IsRainbowSpanningPathFamily.iUnion_edgeSet_eq {P : ι → Graph α β}
    (hP : IsRainbowSpanningPathFamily G c P) : (⋃ i : ι, E(P i)) = E(G) := hP.2.2

/-- Every rainbow spanning path family is a rainbow spanning tree family. -/
theorem IsRainbowSpanningPathFamily.isRainbowSpanningTreeFamily {P : ι → Graph α β}
    (hP : IsRainbowSpanningPathFamily G c P) : IsRainbowSpanningTreeFamily G c P :=
  ⟨fun i ↦ (hP.1 i).isRainbowSpanningTree, hP.2.1, hP.2.2⟩

private lemma incidenceSet_of_le {H G : Graph α β} (hHG : H ≤ G) (v : α) :
    H.incidenceSet v = G.incidenceSet v ∩ E(H) := by
  ext e; simp only [mem_incidenceSet, mem_inter_iff]
  refine ⟨fun h ↦ ⟨h.mono hHG, h.edge_mem⟩, fun ⟨hG, heH⟩ ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet heH
  rcases hG.eq_or_eq_of_isLink (hxy.mono hHG) with rfl | rfl
  · exact hxy.inc_left
  · exact hxy.inc_right

private lemma loopSet_of_le {H G : Graph α β} (hHG : H ≤ G) (v : α) :
    H.loopSet v = G.loopSet v ∩ E(H) := by
  ext e; simp only [mem_loopSet, mem_inter_iff]
  refine ⟨fun h ↦ ⟨h.mono hHG, h.edge_mem⟩, fun ⟨hG, heH⟩ ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet heH
  have hGxy : G.IsLink e x y := hxy.mono hHG
  rcases hG.left_eq_or_eq hGxy with rfl | rfl
  · have hy : y = v := hGxy.right_unique hG; subst hy; exact hxy
  · have hx : x = v := hGxy.symm.right_unique hG; subst hx; exact hxy

private lemma sum_ncard_inter_edgeSet_eq_ncard {D : Set (Graph α β)}
    (hDfin : D.Finite) (hdisj : D.Pairwise fun T₁ T₂ ↦ Disjoint E(T₁) E(T₂))
    (hcov : (⋃ T ∈ D, E(T)) = E(G)) {S : Set β} (hS : S.Finite) (hSE : S ⊆ E(G)) :
    ∑ T ∈ hDfin.toFinset, (S ∩ E(T)).ncard = S.ncard := by
  classical
  have hcard : ∀ T ∈ hDfin.toFinset,
      (S ∩ E(T)).ncard = (hS.toFinset.filter (· ∈ E(T))).card := fun T _ ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext e
    simp only [mem_inter_iff, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
  rw [Finset.sum_congr rfl hcard, ← Finset.card_biUnion]
  · rw [← Set.ncard_coe_finset]; congr 1; ext e
    simp only [Finset.mem_coe, Finset.mem_biUnion, Set.Finite.mem_toFinset, Finset.mem_filter]
    refine ⟨fun ⟨_, _, heS, _⟩ ↦ heS, fun heS ↦ ?_⟩
    obtain ⟨T, hTD, heT⟩ := mem_iUnion₂.mp (hcov.symm ▸ hSE heS)
    exact ⟨T, hTD, heS, heT⟩
  · intro T₁ hT₁ T₂ hT₂ hne
    exact Finset.disjoint_left.mpr fun e he₁ he₂ ↦ Set.disjoint_left.mp
      (hdisj (hDfin.mem_toFinset.mp hT₁) (hDfin.mem_toFinset.mp hT₂) hne)
      (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2

private lemma sum_ncard_inter_family_eq_ncard [Fintype ι] {F : ι → Graph α β}
    (hdisj : Pairwise (Disjoint on fun i : ι ↦ E(F i)))
    (hcov : (⋃ i : ι, E(F i)) = E(G)) {S : Set β} (hS : S.Finite) (hSE : S ⊆ E(G)) :
    ∑ i : ι, (S ∩ E(F i)).ncard = S.ncard := by
  classical
  have hcard : ∀ i : ι, (S ∩ E(F i)).ncard = (hS.toFinset.filter (· ∈ E(F i))).card := fun i ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext e
    simp only [mem_inter_iff, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
  simp_rw [hcard]
  rw [← Finset.card_biUnion]
  · rw [← Set.ncard_coe_finset]; congr 1; ext e
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      Set.Finite.mem_toFinset]
    refine ⟨fun ⟨_, heS, _⟩ ↦ heS, fun heS ↦ ?_⟩
    obtain ⟨i, hei⟩ := mem_iUnion.mp (hcov.symm ▸ hSE heS)
    exact ⟨i, heS, hei⟩
  · intro i₁ _ i₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ Set.disjoint_left.mp (hdisj hne) h₁ h₂

/-- A rainbow spanning tree decomposition has finite underlying set. -/
theorem IsRainbowSpanningTreeDecomp.finite [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningTreeDecomp G c D) : D.Finite :=
  encard_ne_top_iff.mp (by rw [hD.1]; exact ENat.natCast_ne_top _)

/-- The natural-number cardinality of a rainbow spanning tree decomposition is `Fintype.card ι`. -/
theorem IsRainbowSpanningTreeDecomp.ncard_eq [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningTreeDecomp G c D) : D.ncard = Fintype.card ι := by
  rw [Set.ncard_def, hD.1, ENat.toNat_natCast]

/-- The `Finset` cardinality of a rainbow spanning tree decomposition equals `Fintype.card ι`. -/
theorem IsRainbowSpanningTreeDecomp.card_toFinset [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningTreeDecomp G c D) : hD.finite.toFinset.card = Fintype.card ι := by
  rw [← Set.ncard_coe_finset, hD.finite.coe_toFinset, hD.ncard_eq]

/-- A finite-vertex multigraph admitting a rainbow spanning tree decomposition has finitely many
edges. -/
theorem IsRainbowSpanningTreeDecomp.finite_edgeSet [Finite V(G)] [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningTreeDecomp G c D) : E(G).Finite := by
  rw [← hD.2.2.2]
  refine hD.finite.biUnion fun T hT ↦ ?_
  have hTr := hD.2.1 T hT
  have _ : Finite V(T) := by rw [hTr.vertexSet_eq]; infer_instance
  exact hTr.isTree.finite_edgeSet

/-- Across a rainbow spanning tree decomposition `D` of a finite-vertex multigraph `G`, the degree
of every vertex `v` equals the sum of its degrees in the trees `T ∈ D`. -/
theorem IsRainbowSpanningTreeDecomp.degree_eq_sum [Finite V(G)] [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningTreeDecomp G c D) (v : α) :
    G.degree v = ∑ T ∈ hD.finite.toFinset, T.degree v := by
  have _ : Finite E(G) := hD.finite_edgeSet.to_subtype
  have hfin : (G.incidenceSet v).Finite := G.finite_incidenceSet v
  have hdeg : ∀ T ∈ hD.finite.toFinset, T.degree v =
      (G.incidenceSet v ∩ E(T)).ncard + (G.loopSet v ∩ E(T)).ncard := by
    intro T hT
    have hle : T ≤ G := (hD.2.1 T (hD.finite.mem_toFinset.mp hT)).le
    have hfinT : (T.incidenceSet v).Finite := by
      rw [incidenceSet_of_le hle]; exact hfin.inter_of_left _
    rw [T.degree_eq_ncard_add_ncard hfinT, incidenceSet_of_le hle, loopSet_of_le hle]
  rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib,
    sum_ncard_inter_edgeSet_eq_ncard hD.finite hD.2.2.1 hD.2.2.2 hfin
      (G.incidenceSet_subset_edgeSet v),
    sum_ncard_inter_edgeSet_eq_ncard hD.finite hD.2.2.1 hD.2.2.2
      (hfin.subset (G.loopSet_subset_incidenceSet v))
      ((G.loopSet_subset_incidenceSet v).trans (G.incidenceSet_subset_edgeSet v)),
    G.degree_eq_ncard_add_ncard hfin]

/-- Across a rainbow spanning tree family `F : ι → Graph α β` of a finite-vertex multigraph `G`,
the degree of every vertex `v` equals `∑ i : ι, (F i).degree v`. -/
theorem IsRainbowSpanningTreeFamily.degree_eq_sum [Finite V(G)] [Fintype ι] {F : ι → Graph α β}
    (hF : IsRainbowSpanningTreeFamily G c F) (v : α) :
    G.degree v = ∑ i : ι, (F i).degree v := by
  have hEfin : E(G).Finite := by
    rw [← hF.2.2]
    refine finite_iUnion fun i ↦ ?_
    have _ : Finite V(F i) := by rw [(hF.1 i).vertexSet_eq]; infer_instance
    exact (hF.1 i).isTree.finite_edgeSet
  have _ : Finite E(G) := hEfin.to_subtype
  have hfin : (G.incidenceSet v).Finite := G.finite_incidenceSet v
  have hdeg : ∀ i : ι, (F i).degree v =
      (G.incidenceSet v ∩ E(F i)).ncard + (G.loopSet v ∩ E(F i)).ncard := by
    intro i
    have hle : F i ≤ G := (hF.1 i).le
    have hfinF : ((F i).incidenceSet v).Finite := by
      rw [incidenceSet_of_le hle]; exact hfin.inter_of_left _
    rw [(F i).degree_eq_ncard_add_ncard hfinF, incidenceSet_of_le hle, loopSet_of_le hle]
  simp_rw [hdeg, Finset.sum_add_distrib]
  rw [sum_ncard_inter_family_eq_ncard hF.2.1 hF.2.2 hfin (G.incidenceSet_subset_edgeSet v),
    sum_ncard_inter_family_eq_ncard hF.2.1 hF.2.2
      (hfin.subset (G.loopSet_subset_incidenceSet v))
      ((G.loopSet_subset_incidenceSet v).trans (G.incidenceSet_subset_edgeSet v)),
    G.degree_eq_ncard_add_ncard hfin]

/-- In a finite-vertex multigraph with a monochromatic spanning tree coloring by finitely many
colors, any `ι`-indexed family of pairwise edge-disjoint rainbow spanning trees covers `E(G)`. -/
theorem isRainbowSpanningTreeFamily_of_pairwise_disjoint [Finite V(G)] [Finite ι]
    (hmono : IsMonoSpanningTreeColoring G c) {F : ι → Graph α β}
    (hF : ∀ i : ι, (F i).IsRainbowSpanningTree G c)
    (hdisj : Pairwise (Disjoint on fun i : ι ↦ E(F i))) :
    IsRainbowSpanningTreeFamily G c F := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨hF, hdisj, ?_⟩
  have hsub : (⋃ i : ι, E(F i)) ⊆ E(G) := iUnion_subset fun i ↦ (hF i).le.edgeSet_mono
  have hfin_i : ∀ i : ι, E(F i).Finite := fun i ↦ by
    have _ : Finite V(F i) := by rw [(hF i).vertexSet_eq]; infer_instance
    exact (hF i).isTree.finite_edgeSet
  have hnc_i : ∀ i : ι, E(F i).ncard = V(G).ncard - 1 := fun i ↦ by
    have _ : Finite V(F i) := by rw [(hF i).vertexSet_eq]; infer_instance
    have hV := (hF i).isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [(hF i).vertexSet_eq] at hV; omega
  have hnc_u : (⋃ i : ι, E(F i)).ncard = Fintype.card ι * (V(G).ncard - 1) := by
    have hu_eq : (⋃ i : ι, E(F i)) = (Finset.univ.biUnion fun i ↦ (hfin_i i).toFinset : Set β) := by
      ext e; simp
    rw [hu_eq, Set.ncard_coe_finset, Finset.card_biUnion]
    · simp_rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hnc_i]; simp
    · intro i₁ _ i₂ _ hne
      exact Finset.disjoint_left.mpr fun e he₁ he₂ ↦ Set.disjoint_left.mp (hdisj hne)
        ((hfin_i i₁).mem_toFinset.mp he₁) ((hfin_i i₂).mem_toFinset.mp he₂)
  exact eq_of_subset_of_ncard_le hsub (by rw [hnc_u, hmono.ncard_edgeSet]) hmono.finite_edgeSet

/-- A rainbow spanning tree family on a finite-vertex multigraph is injective whenever
`2 ≤ V(G).ncard` or `IsEmpty ι`. -/
theorem IsRainbowSpanningTreeFamily.injective [Finite V(G)] {F : ι → Graph α β}
    (hF : IsRainbowSpanningTreeFamily G c F) (hcard : 2 ≤ V(G).ncard ∨ IsEmpty ι) :
    Injective F := by
  rcases hcard with h2 | hempty
  · intro i j hij
    by_contra hne
    have hdisj := hF.2.1 hne
    rw [Function.onFun, hij] at hdisj
    have hem : E(F j) = ∅ := disjoint_self.mp hdisj
    have _ : Finite V(F j) := by rw [(hF.1 j).vertexSet_eq]; infer_instance
    have hV := (hF.1 j).isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [(hF.1 j).vertexSet_eq, hem, ncard_empty] at hV; omega
  · exact injective_of_subsingleton F

/-- Converting a rainbow spanning tree family to a decomposition via its range when
`2 ≤ V(G).ncard ∨ IsEmpty ι`. -/
theorem IsRainbowSpanningTreeFamily.isRainbowSpanningTreeDecomp_range [Finite V(G)] [Fintype ι]
    {F : ι → Graph α β} (hF : IsRainbowSpanningTreeFamily G c F)
    (hcard : 2 ≤ V(G).ncard ∨ IsEmpty ι) : IsRainbowSpanningTreeDecomp G c (Set.range F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(hF.injective hcard).encard_range, ENat.card_eq_coe_fintype_card]
  · rintro _ ⟨i, rfl⟩; exact hF.1 i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hF.2.1 (fun hij ↦ hne (congrArg F hij))
  · rw [biUnion_range]; exact hF.2.2

/-- Converting a rainbow spanning tree family to a decomposition when
`Fintype.card ι = V(G).ncard - 1`. -/
theorem IsRainbowSpanningTreeFamily.isRainbowSpanningTreeDecomp_range_of_card [Finite V(G)]
    [Fintype ι] (hcard : Fintype.card ι = V(G).ncard - 1) {F : ι → Graph α β}
    (hF : IsRainbowSpanningTreeFamily G c F) : IsRainbowSpanningTreeDecomp G c (Set.range F) := by
  refine hF.isRainbowSpanningTreeDecomp_range ?_
  by_cases h2 : 2 ≤ V(G).ncard
  · exact Or.inl h2
  · exact Or.inr (Fintype.card_eq_zero_iff.mp (by omega))

/-- Extracting an injective indexed family from an unordered rainbow spanning tree decomposition.
-/
theorem IsRainbowSpanningTreeDecomp.exists_family [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningTreeDecomp G c D) :
    ∃ F : ι → Graph α β, Set.range F = D ∧ Injective F ∧ IsRainbowSpanningTreeFamily G c F := by
  have _ : Fintype D := hD.finite.fintype
  have hcard : Fintype.card ι = Fintype.card D := by
    rw [← hD.ncard_eq, Set.ncard_eq_toFinset_card' D, toFinset_card]
  let e : ι ≃ D := Fintype.equivOfCardEq hcard
  let F : ι → Graph α β := fun i ↦ (e i).1
  have hrange : Set.range F = D := by
    ext T; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hT ↦ ⟨e.symm ⟨T, hT⟩, by simp [F]⟩⟩
  have hinj : Injective F := Subtype.val_injective.comp e.injective
  refine ⟨F, hrange, hinj, fun i ↦ hD.2.1 (F i) (e i).2,
    fun i j hij ↦ hD.2.2.1 (e i).2 (e j).2 (fun hEq ↦ hij (hinj hEq)), ?_⟩
  rw [← biUnion_range, hrange]; exact hD.2.2.2

/-- Converting a rainbow spanning star family to a decomposition via its range when
`2 ≤ V(G).ncard ∨ IsEmpty ι`. -/
theorem IsRainbowSpanningStarFamily.isRainbowSpanningStarDecomp_range [Finite V(G)] [Fintype ι]
    {S : ι → Graph α β} (hS : IsRainbowSpanningStarFamily G c S)
    (hcard : 2 ≤ V(G).ncard ∨ IsEmpty ι) : IsRainbowSpanningStarDecomp G c (Set.range S) := by
  have hT := hS.isRainbowSpanningTreeFamily.isRainbowSpanningTreeDecomp_range hcard
  exact ⟨hT.1, fun _ ⟨i, hi⟩ ↦ hi ▸ hS.1 i, hT.2.2.1, hT.2.2.2⟩

/-- Converting a rainbow spanning star family to a decomposition when
`Fintype.card ι = V(G).ncard - 1`. -/
theorem IsRainbowSpanningStarFamily.isRainbowSpanningStarDecomp_range_of_card [Finite V(G)]
    [Fintype ι] (hcard : Fintype.card ι = V(G).ncard - 1) {S : ι → Graph α β}
    (hS : IsRainbowSpanningStarFamily G c S) : IsRainbowSpanningStarDecomp G c (Set.range S) := by
  refine hS.isRainbowSpanningStarDecomp_range ?_
  by_cases h2 : 2 ≤ V(G).ncard
  · exact Or.inl h2
  · exact Or.inr (Fintype.card_eq_zero_iff.mp (by omega))

/-- Extracting an injective indexed family from an unordered rainbow spanning star decomposition.
-/
theorem IsRainbowSpanningStarDecomp.exists_family [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningStarDecomp G c D) :
    ∃ S : ι → Graph α β, Set.range S = D ∧ Injective S ∧ IsRainbowSpanningStarFamily G c S := by
  obtain ⟨S, hrange, hinj, _, hdisj, hcov⟩ := hD.isRainbowSpanningTreeDecomp.exists_family
  exact ⟨S, hrange, hinj, fun i ↦ hD.2.1 (S i) (hrange ▸ mem_range_self i), hdisj, hcov⟩

/-- Converting a rainbow spanning path family to a decomposition via its range when
`2 ≤ V(G).ncard ∨ IsEmpty ι`. -/
theorem IsRainbowSpanningPathFamily.isRainbowSpanningPathDecomp_range [Finite V(G)] [Fintype ι]
    {P : ι → Graph α β} (hP : IsRainbowSpanningPathFamily G c P)
    (hcard : 2 ≤ V(G).ncard ∨ IsEmpty ι) : IsRainbowSpanningPathDecomp G c (Set.range P) := by
  have hT := hP.isRainbowSpanningTreeFamily.isRainbowSpanningTreeDecomp_range hcard
  exact ⟨hT.1, fun _ ⟨i, hi⟩ ↦ hi ▸ hP.1 i, hT.2.2.1, hT.2.2.2⟩

/-- Converting a rainbow spanning path family to a decomposition when
`Fintype.card ι = V(G).ncard - 1`. -/
theorem IsRainbowSpanningPathFamily.isRainbowSpanningPathDecomp_range_of_card [Finite V(G)]
    [Fintype ι] (hcard : Fintype.card ι = V(G).ncard - 1) {P : ι → Graph α β}
    (hP : IsRainbowSpanningPathFamily G c P) : IsRainbowSpanningPathDecomp G c (Set.range P) := by
  refine hP.isRainbowSpanningPathDecomp_range ?_
  by_cases h2 : 2 ≤ V(G).ncard
  · exact Or.inl h2
  · exact Or.inr (Fintype.card_eq_zero_iff.mp (by omega))

/-- Extracting an injective indexed family from an unordered rainbow spanning path decomposition.
-/
theorem IsRainbowSpanningPathDecomp.exists_family [Fintype ι] {D : Set (Graph α β)}
    (hD : IsRainbowSpanningPathDecomp G c D) :
    ∃ P : ι → Graph α β, Set.range P = D ∧ Injective P ∧ IsRainbowSpanningPathFamily G c P := by
  obtain ⟨P, hrange, hinj, _, hdisj, hcov⟩ := hD.isRainbowSpanningTreeDecomp.exists_family
  exact ⟨P, hrange, hinj, fun i ↦ hD.2.1 (P i) (hrange ▸ mem_range_self i), hdisj, hcov⟩

/-- **Trees-to-Trees**: `(G, c)` admits a rainbow spanning tree decomposition of size
`Fintype.card ι`. -/
def TreesToTrees (G : Graph α β) (c : β → ι) [Fintype ι] : Prop :=
  ∃ D, IsRainbowSpanningTreeDecomp G c D

/-- Unfolding characterization of `TreesToTrees`. -/
@[grind =] theorem treesToTrees_def (G : Graph α β) (c : β → ι) [Fintype ι] :
    TreesToTrees G c ↔ ∃ D, IsRainbowSpanningTreeDecomp G c D := Iff.rfl

/-- **Stars-to-Stars**: `(G, c)` admits a rainbow spanning star decomposition of size
`Fintype.card ι`. -/
def StarsToStars (G : Graph α β) (c : β → ι) [Fintype ι] : Prop :=
  ∃ D, IsRainbowSpanningStarDecomp G c D

/-- Unfolding characterization of `StarsToStars`. -/
@[grind =] theorem starsToStars_def (G : Graph α β) (c : β → ι) [Fintype ι] :
    StarsToStars G c ↔ ∃ D, IsRainbowSpanningStarDecomp G c D := Iff.rfl

/-- **Paths-to-Paths**: `(G, c)` admits a rainbow spanning path decomposition of size
`Fintype.card ι`. -/
def PathsToPaths (G : Graph α β) (c : β → ι) [Fintype ι] : Prop :=
  ∃ D, IsRainbowSpanningPathDecomp G c D

/-- Unfolding characterization of `PathsToPaths`. -/
@[grind =] theorem pathsToPaths_def (G : Graph α β) (c : β → ι) [Fintype ι] :
    PathsToPaths G c ↔ ∃ D, IsRainbowSpanningPathDecomp G c D := Iff.rfl

/-- Stars-to-Stars implies Trees-to-Trees. -/
theorem StarsToStars.treesToTrees [Fintype ι] (h : StarsToStars G c) : TreesToTrees G c :=
  let ⟨D, hD⟩ := h; ⟨D, hD.isRainbowSpanningTreeDecomp⟩

/-- Paths-to-Paths implies Trees-to-Trees. -/
theorem PathsToPaths.treesToTrees [Fintype ι] (h : PathsToPaths G c) : TreesToTrees G c :=
  let ⟨D, hD⟩ := h; ⟨D, hD.isRainbowSpanningTreeDecomp⟩

/-- Family characterization of `TreesToTrees` when `2 ≤ V(G).ncard ∨ IsEmpty ι`. -/
theorem treesToTrees_iff_exists_family [Finite V(G)] [Fintype ι]
    (hcard : 2 ≤ V(G).ncard ∨ IsEmpty ι) :
    TreesToTrees G c ↔ ∃ F : ι → Graph α β, IsRainbowSpanningTreeFamily G c F :=
  ⟨fun ⟨_, hD⟩ ↦ let ⟨F, _, _, hF⟩ := hD.exists_family; ⟨F, hF⟩,
    fun ⟨F, hF⟩ ↦ ⟨Set.range F, hF.isRainbowSpanningTreeDecomp_range hcard⟩⟩

/-- Family characterization of `StarsToStars` when `2 ≤ V(G).ncard ∨ IsEmpty ι`. -/
theorem starsToStars_iff_exists_family [Finite V(G)] [Fintype ι]
    (hcard : 2 ≤ V(G).ncard ∨ IsEmpty ι) :
    StarsToStars G c ↔ ∃ S : ι → Graph α β, IsRainbowSpanningStarFamily G c S :=
  ⟨fun ⟨_, hD⟩ ↦ let ⟨S, _, _, hS⟩ := hD.exists_family; ⟨S, hS⟩,
    fun ⟨S, hS⟩ ↦ ⟨Set.range S, hS.isRainbowSpanningStarDecomp_range hcard⟩⟩

/-- Family characterization of `PathsToPaths` when `2 ≤ V(G).ncard ∨ IsEmpty ι`. -/
theorem pathsToPaths_iff_exists_family [Finite V(G)] [Fintype ι]
    (hcard : 2 ≤ V(G).ncard ∨ IsEmpty ι) :
    PathsToPaths G c ↔ ∃ P : ι → Graph α β, IsRainbowSpanningPathFamily G c P :=
  ⟨fun ⟨_, hD⟩ ↦ let ⟨P, _, _, hP⟩ := hD.exists_family; ⟨P, hP⟩,
    fun ⟨P, hP⟩ ↦ ⟨Set.range P, hP.isRainbowSpanningPathDecomp_range hcard⟩⟩

end Decompositions

end Papers.arxiv_2310_19242
