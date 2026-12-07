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

public import PaperLib.Combinatorics.Graph.RainbowSpanningTree

/-!
# Color Classes, Stars, and Spanning Paths in Edge-Colored Multigraphs

Foundational definitions and structural APIs for color-class subgraphs, spanning stars, rainbow
spanning stars, and spanning paths on edge-colored multigraphs `G : Graph α β` with edge
coloring `c : β → ι`, supporting the formalization of Asthana and Goyal (`arXiv:2310.19242v2`,
*"Rainbow Stars and Rota's Basis Conjecture for Graphic Matroids"*).

## Main declarations

* `Papers.arxiv_2310_19242.eq_of_isSpanningSubgraph_of_edgeSet_eq`,
  `Papers.arxiv_2310_19242.restrict_edgeSet_eq_of_isSpanningSubgraph`,
  `Papers.arxiv_2310_19242.isSpanningTree_eq_of_edgeSet_eq`: spanning subgraph and spanning
  tree extensionality.
* `Papers.arxiv_2310_19242.colorClass`, `Papers.arxiv_2310_19242.IsMonochromatic`,
  `Papers.arxiv_2310_19242.sum_ncard_edgeSet_colorClass`,
  `Papers.arxiv_2310_19242.sum_degree_colorClass`: color-class spanning subgraphs and additive
  edge/degree splitting.
* `Papers.arxiv_2310_19242.IsStarAt`, `Papers.arxiv_2310_19242.IsStar`,
  `Papers.arxiv_2310_19242.IsSpanningStarAt`, `Papers.arxiv_2310_19242.IsSpanningStar`,
  `Papers.arxiv_2310_19242.IsRainbowSpanningStar`,
  `Papers.arxiv_2310_19242.IsRainbowSpanningStarAt`,
  `Papers.arxiv_2310_19242.IsStarAt.existsUnique_isLink`,
  `Papers.arxiv_2310_19242.IsStarAt.degree_center`,
  `Papers.arxiv_2310_19242.IsStarAt.degree_of_ne`,
  `Papers.arxiv_2310_19242.IsStarAt.unique_center`,
  `Papers.arxiv_2310_19242.isStarAt_of_existsUnique_isLink`,
  `Papers.arxiv_2310_19242.isSpanningStarAt_restrict`: stars, spanning stars, rainbow spanning
  stars, degree and center-uniqueness APIs, and constructors.
* `Papers.arxiv_2310_19242.IsSpanningPath`, `Papers.arxiv_2310_19242.IsRainbowSpanningPath`,
  `Papers.arxiv_2310_19242.isSpanningPath_iff_degree_le_two`,
  `Papers.arxiv_2310_19242.IsSpanningPath.not_isStarAt_of_four_le`: spanning paths, rainbow
  spanning paths, and non-star separation for `4 ≤ V(G).ncard`.

## Source correspondence

Source paper: Anant Asthana and Shreev Goyal, `arXiv:2310.19242v2` (`main.tex`):

* Section 2: `colorClass`, `IsMonochromatic`, `IsStarAt`, `IsStar`,
  `IsSpanningStarAt`, `IsSpanningStar`, `IsRainbowSpanningStar`, `IsRainbowSpanningStarAt`.
* Section 4: `IsSpanningPath`, `IsRainbowSpanningPath`,
  `isSpanningPath_iff_degree_le_two`, `IsSpanningPath.not_isStarAt_of_four_le`.

## Formalization Notes

None.
-/

public section

open Set Function Finset Graph
open scoped Graph

universe u v w

namespace Papers.arxiv_2310_19242

/-! ### 1. Spanning Subgraph Equality and Color Classes -/

section SpanningSubgraphHelpers

variable {α : Type u} {β : Type v} {H H₁ H₂ G : Graph α β}

/-- Two spanning subgraphs of the same multigraph with equal edge sets are equal. -/
theorem eq_of_isSpanningSubgraph_of_edgeSet_eq (h₁ : H₁ ≤s G) (h₂ : H₂ ≤s G)
    (hE : E(H₁) = E(H₂)) : H₁ = H₂ :=
  (Compatible.of_le_le h₁.le h₂.le).ext (h₁.vertexSet_eq.trans h₂.vertexSet_eq.symm) hE

/-- Restricting `G` to the edge set of a spanning subgraph `H ≤s G` recovers `H`. -/
theorem restrict_edgeSet_eq_of_isSpanningSubgraph (h : H ≤s G) : G.restrict E(H) = H :=
  eq_of_isSpanningSubgraph_of_edgeSet_eq (G.restrict_isSpanningSubgraph E(H)) h
    (by rw [edgeSet_restrict, inter_eq_right.mpr h.le.edgeSet_mono])

/-- Two spanning trees of `G` with equal edge sets are equal. -/
theorem isSpanningTree_eq_of_edgeSet_eq {T₁ T₂ : Graph α β}
    (h₁ : T₁.IsSpanningTree G) (h₂ : T₂.IsSpanningTree G) (hE : E(T₁) = E(T₂)) : T₁ = T₂ :=
  eq_of_isSpanningSubgraph_of_edgeSet_eq h₁.isSpanningSubgraph h₂.isSpanningSubgraph hE

end SpanningSubgraphHelpers

section ColorClass

variable {α : Type u} {β : Type v} {ι : Type w} {G H : Graph α β} {c : β → ι} {k : ι}

/-- The color-`k` monochromatic spanning subgraph of `(G, c)`, obtained by restricting `G` to the
edges receiving color `k`. -/
def colorClass (G : Graph α β) (c : β → ι) (k : ι) : Graph α β := G.restrict {e | c e = k}

/-- Unfolding characterization of `colorClass`. -/
theorem colorClass_def (G : Graph α β) (c : β → ι) (k : ι) :
    colorClass G c k = G.restrict {e | c e = k} := by rw [colorClass]

/-- The vertex set of `colorClass G c k` equals `V(G)`. -/
@[simp, grind =] theorem vertexSet_colorClass (G : Graph α β) (c : β → ι) (k : ι) :
    V(colorClass G c k) = V(G) := by rw [colorClass_def, vertexSet_restrict]

/-- The edge set of `colorClass G c k` is `E(G) ∩ {e | c e = k}`. -/
@[simp, grind =] theorem edgeSet_colorClass (G : Graph α β) (c : β → ι) (k : ι) :
    E(colorClass G c k) = E(G) ∩ {e | c e = k} := by rw [colorClass_def, edgeSet_restrict]

/-- An edge belongs to `colorClass G c k` iff it belongs to `E(G)` and has color `k`. -/
theorem mem_edgeSet_colorClass_iff {e : β} :
    e ∈ E(colorClass G c k) ↔ e ∈ E(G) ∧ c e = k := by
  simp only [edgeSet_colorClass, mem_inter_iff, mem_ofPred_eq]

/-- Link characterization of `colorClass G c k`. -/
@[simp, grind =] theorem colorClass_isLink_iff {e : β} {x y : α} :
    (colorClass G c k).IsLink e x y ↔ G.IsLink e x y ∧ c e = k := by
  rw [colorClass_def, restrict_isLink, mem_ofPred_eq, and_comm]

/-- Incidence characterization of `colorClass G c k`. -/
@[simp, grind =] theorem colorClass_inc_iff {e : β} {x : α} :
    (colorClass G c k).Inc e x ↔ G.Inc e x ∧ c e = k := by
  rw [colorClass_def, restrict_inc, mem_ofPred_eq]

/-- Loop characterization of `colorClass G c k`. -/
@[simp, grind =] theorem colorClass_isLoopAt_iff {e : β} {x : α} :
    (colorClass G c k).IsLoopAt e x ↔ G.IsLoopAt e x ∧ c e = k := by
  rw [colorClass_def, restrict_isLoopAt, mem_ofPred_eq]

/-- The incidence set of `x` in `colorClass G c k` is `G.incidenceSet x ∩ {e | c e = k}`. -/
@[simp, grind =] theorem incidenceSet_colorClass (G : Graph α β) (c : β → ι) (k : ι) (x : α) :
    (colorClass G c k).incidenceSet x = G.incidenceSet x ∩ {e | c e = k} := by
  ext e; simp only [mem_incidenceSet, colorClass_inc_iff, mem_inter_iff, mem_ofPred_eq]

/-- The loop set of `x` in `colorClass G c k` is `G.loopSet x ∩ {e | c e = k}`. -/
@[simp, grind =] theorem loopSet_colorClass (G : Graph α β) (c : β → ι) (k : ι) (x : α) :
    (colorClass G c k).loopSet x = G.loopSet x ∩ {e | c e = k} := by
  ext e; simp only [mem_loopSet, colorClass_isLoopAt_iff, mem_inter_iff, mem_ofPred_eq]

/-- Every color class is a subgraph of `G`. -/
@[simp] theorem colorClass_le (G : Graph α β) (c : β → ι) (k : ι) :
    colorClass G c k ≤ G := by rw [colorClass_def]; exact restrict_le

/-- Every color class is a spanning subgraph of `G`. -/
@[simp] theorem colorClass_isSpanningSubgraph (G : Graph α β) (c : β → ι) (k : ι) :
    colorClass G c k ≤s G := by rw [colorClass_def]; exact G.restrict_isSpanningSubgraph _

/-- A multigraph `G` is *monochromatic* under `c : β → ι` if all its edges have the same color. -/
def IsMonochromatic (G : Graph α β) (c : β → ι) : Prop :=
  ∀ e₁ ∈ E(G), ∀ e₂ ∈ E(G), c e₁ = c e₂

/-- Unfolding characterization of `IsMonochromatic`. -/
@[grind =] theorem isMonochromatic_def (G : Graph α β) (c : β → ι) :
    IsMonochromatic G c ↔ ∀ e₁ ∈ E(G), ∀ e₂ ∈ E(G), c e₁ = c e₂ := Iff.rfl

/-- Being monochromatic is anti-monotone under subgraph inclusion. -/
theorem IsMonochromatic.anti (hHG : H ≤ G) (hG : IsMonochromatic G c) : IsMonochromatic H c :=
  fun _ he₁ _ he₂ ↦ hG _ (hHG.edgeSet_mono he₁) _ (hHG.edgeSet_mono he₂)

/-- Every color class `colorClass G c k` is monochromatic under `c`. -/
@[simp] theorem isMonochromatic_colorClass (G : Graph α β) (c : β → ι) (k : ι) :
    IsMonochromatic (colorClass G c k) c :=
  fun _ he₁ _ he₂ ↦ (mem_edgeSet_colorClass_iff.mp he₁).2.trans
    (mem_edgeSet_colorClass_iff.mp he₂).2.symm

/-- Distinct color classes of `(G, c)` have pairwise disjoint edge sets. -/
theorem pairwise_disjoint_edgeSet_colorClass (G : Graph α β) (c : β → ι) :
    Pairwise (Disjoint on fun k : ι ↦ E(colorClass G c k)) := fun _ _ hne ↦
  Set.disjoint_left.mpr fun _ he₁ he₂ ↦
    hne ((mem_edgeSet_colorClass_iff.mp he₁).2.symm.trans (mem_edgeSet_colorClass_iff.mp he₂).2)

/-- The edge sets of the color classes of `(G, c)` cover `E(G)`. -/
theorem iUnion_edgeSet_colorClass (G : Graph α β) (c : β → ι) :
    (⋃ k : ι, E(colorClass G c k)) = E(G) := by
  ext e; simp only [mem_iUnion, mem_edgeSet_colorClass_iff]
  exact ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨c e, he, rfl⟩⟩

private lemma sum_ncard_inter_eq_ncard [Fintype ι] {S : Set β} (hS : S.Finite) (c : β → ι) :
    ∑ k : ι, (S ∩ {e | c e = k}).ncard = S.ncard := by
  classical
  have hcard : ∀ k : ι, (S ∩ {e | c e = k}).ncard = (hS.toFinset.filter (c · = k)).card := by
    intro k; rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
  simp_rw [hcard]
  rw [← Finset.card_biUnion]
  · rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
  · intro k₁ _ k₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- When `E(G)` is finite and `ι` is a `Fintype`, color-class edge counts sum to `E(G).ncard`. -/
theorem sum_ncard_edgeSet_colorClass (G : Graph α β) [Finite E(G)] [Fintype ι] (c : β → ι) :
    ∑ k : ι, E(colorClass G c k).ncard = E(G).ncard := by
  simp_rw [edgeSet_colorClass]
  exact sum_ncard_inter_eq_ncard (Set.toFinite E(G)) c

/-- For any vertex `v` with finite incidence set and `[Fintype ι]`, the degrees of `v` across all
color classes sum to `G.degree v`. -/
theorem sum_degree_colorClass (G : Graph α β) [Fintype ι] (c : β → ι) {v : α}
    (hfin : (G.incidenceSet v).Finite) :
    ∑ k : ι, (colorClass G c k).degree v = G.degree v := by
  have hdeg : ∀ k : ι, (colorClass G c k).degree v =
      (G.incidenceSet v ∩ {e | c e = k}).ncard + (G.loopSet v ∩ {e | c e = k}).ncard := by
    intro k
    have hfin_k : ((colorClass G c k).incidenceSet v).Finite := by
      rw [incidenceSet_colorClass]; exact hfin.inter_of_left _
    rw [(colorClass G c k).degree_eq_ncard_add_ncard hfin_k,
      incidenceSet_colorClass, loopSet_colorClass]
  simp_rw [hdeg, Finset.sum_add_distrib]
  rw [sum_ncard_inter_eq_ncard hfin c,
    sum_ncard_inter_eq_ncard (hfin.subset (G.loopSet_subset_incidenceSet v)) c,
    G.degree_eq_ncard_add_ncard hfin]

/-- When `E(G)` is finite and `ι` is a `Fintype`, `G.degree v` equals the sum of the degrees of `v`
in all color classes `colorClass G c k`. -/
theorem degree_eq_sum_degree_colorClass (G : Graph α β) [Finite E(G)] [Fintype ι]
    (c : β → ι) (v : α) :
    G.degree v = ∑ k : ι, (colorClass G c k).degree v :=
  (sum_degree_colorClass G c (G.finite_incidenceSet v)).symm

end ColorClass

/-! ### 2. Stars, Spanning Stars, and Rainbow Spanning Stars -/

section Stars

variable {α : Type u} {β : Type v} {ι : Type w} {S S₁ S₂ G : Graph α β} {c : β → ι} {r r₁ r₂ : α}

/-- A multigraph `S` is a *star centered at `r`* if `S` is a tree, `r ∈ V(S)`, and every edge of
`S` is incident with `r`. -/
def IsStarAt (S : Graph α β) (r : α) : Prop := S.IsTree ∧ r ∈ V(S) ∧ ∀ e ∈ E(S), S.Inc e r

/-- Unfolding characterization of `IsStarAt`. -/
@[grind =] theorem isStarAt_def (S : Graph α β) (r : α) :
    IsStarAt S r ↔ S.IsTree ∧ r ∈ V(S) ∧ ∀ e ∈ E(S), S.Inc e r := Iff.rfl

/-- Every star is a tree. -/
theorem IsStarAt.isTree (hS : IsStarAt S r) : S.IsTree := hS.1

/-- The center of a star belongs to its vertex set. -/
theorem IsStarAt.center_mem (hS : IsStarAt S r) : r ∈ V(S) := hS.2.1

/-- Every edge of a star centered at `r` is incident with `r`. -/
theorem IsStarAt.inc_center (hS : IsStarAt S r) {e : β} (he : e ∈ E(S)) : S.Inc e r := hS.2.2 e he

/-- A multigraph `S` is a *star* if it is a star centered at some vertex `r`. -/
def IsStar (S : Graph α β) : Prop := ∃ r, IsStarAt S r

/-- Unfolding characterization of `IsStar`. -/
@[grind =] theorem isStar_def (S : Graph α β) : IsStar S ↔ ∃ r, IsStarAt S r := Iff.rfl

/-- A star centered at `r` is a star. -/
theorem IsStarAt.isStar (hS : IsStarAt S r) : IsStar S := ⟨r, hS⟩

/-- Every star is a tree. -/
theorem IsStar.isTree (hS : IsStar S) : S.IsTree := let ⟨_, hr⟩ := hS; hr.isTree

/-- A subgraph `S` is a *spanning star of `G` centered at `r`* if it is a spanning tree of `G`
that is a star centered at `r`. -/
def IsSpanningStarAt (S G : Graph α β) (r : α) : Prop := S.IsSpanningTree G ∧ IsStarAt S r

/-- Unfolding characterization of `IsSpanningStarAt`. -/
@[grind =] theorem isSpanningStarAt_def (S G : Graph α β) (r : α) :
    IsSpanningStarAt S G r ↔ S.IsSpanningTree G ∧ IsStarAt S r := Iff.rfl

/-- A spanning star centered at `r` is a spanning tree. -/
theorem IsSpanningStarAt.isSpanningTree (h : IsSpanningStarAt S G r) : S.IsSpanningTree G := h.1

/-- A spanning star centered at `r` is a star centered at `r`. -/
theorem IsSpanningStarAt.isStarAt (h : IsSpanningStarAt S G r) : IsStarAt S r := h.2

/-- A spanning star centered at `r` is a spanning subgraph of `G`. -/
theorem IsSpanningStarAt.isSpanningSubgraph (h : IsSpanningStarAt S G r) : S ≤s G :=
  h.1.isSpanningSubgraph

/-- A spanning star centered at `r` is a subgraph of `G`. -/
theorem IsSpanningStarAt.le (h : IsSpanningStarAt S G r) : S ≤ G := h.1.le

/-- A spanning star centered at `r` has the same vertex set as `G`. -/
theorem IsSpanningStarAt.vertexSet_eq (h : IsSpanningStarAt S G r) : V(S) = V(G) := h.1.vertexSet_eq

/-- A spanning star centered at `r` is a tree. -/
theorem IsSpanningStarAt.isTree (h : IsSpanningStarAt S G r) : S.IsTree := h.1.isTree

/-- The center of a spanning star of `G` belongs to `V(G)`. -/
theorem IsSpanningStarAt.center_mem (h : IsSpanningStarAt S G r) : r ∈ V(G) :=
  h.vertexSet_eq ▸ h.isStarAt.center_mem

/-- Two spanning stars of `G` with equal edge sets are equal. -/
theorem IsSpanningStarAt.eq_of_edgeSet_eq (h₁ : IsSpanningStarAt S₁ G r₁)
    (h₂ : IsSpanningStarAt S₂ G r₂) (hE : E(S₁) = E(S₂)) : S₁ = S₂ :=
  eq_of_isSpanningSubgraph_of_edgeSet_eq h₁.isSpanningSubgraph h₂.isSpanningSubgraph hE

/-- A subgraph `S` is a *spanning star of `G`* if `S` is a spanning tree of `G` and a star. -/
def IsSpanningStar (S G : Graph α β) : Prop := S.IsSpanningTree G ∧ IsStar S

/-- Unfolding characterization of `IsSpanningStar`. -/
@[grind =] theorem isSpanningStar_def (S G : Graph α β) :
    IsSpanningStar S G ↔ S.IsSpanningTree G ∧ IsStar S := Iff.rfl

/-- `S` is a spanning star of `G` iff it is a spanning star of `G` centered at some vertex `r`. -/
theorem isSpanningStar_iff_exists_isSpanningStarAt :
    IsSpanningStar S G ↔ ∃ r, IsSpanningStarAt S G r :=
  ⟨fun ⟨hT, r, hS⟩ ↦ ⟨r, hT, hS⟩, fun ⟨r, hT, hS⟩ ↦ ⟨hT, r, hS⟩⟩

/-- When `S` is already a spanning star of `G`, `IsSpanningStarAt S G r` is equivalent to
`IsStarAt S r`. -/
theorem isSpanningStarAt_iff_isStarAt_of_isSpanningStar (h : IsSpanningStar S G) {r : α} :
    IsSpanningStarAt S G r ↔ IsStarAt S r :=
  ⟨IsSpanningStarAt.isStarAt, fun hr ↦ ⟨h.1, hr⟩⟩

/-- A spanning star centered at `r` is a spanning star. -/
theorem IsSpanningStarAt.isSpanningStar (h : IsSpanningStarAt S G r) : IsSpanningStar S G :=
  ⟨h.1, h.2.isStar⟩

/-- A spanning star is a spanning tree. -/
theorem IsSpanningStar.isSpanningTree (h : IsSpanningStar S G) : S.IsSpanningTree G := h.1

/-- A spanning star is a star. -/
theorem IsSpanningStar.isStar (h : IsSpanningStar S G) : IsStar S := h.2

/-- A spanning star is a spanning subgraph of `G`. -/
theorem IsSpanningStar.isSpanningSubgraph (h : IsSpanningStar S G) : S ≤s G :=
  h.1.isSpanningSubgraph

/-- A spanning star is a subgraph of `G`. -/
theorem IsSpanningStar.le (h : IsSpanningStar S G) : S ≤ G := h.1.le

/-- A spanning star has the same vertex set as `G`. -/
theorem IsSpanningStar.vertexSet_eq (h : IsSpanningStar S G) : V(S) = V(G) := h.1.vertexSet_eq

/-- A subgraph `S` is a *rainbow spanning star* of `(G, c)` if it is a spanning star of `G` and
rainbow under `c`. -/
def IsRainbowSpanningStar (S G : Graph α β) (c : β → ι) : Prop :=
  IsSpanningStar S G ∧ S.IsRainbow c

/-- Unfolding characterization of `IsRainbowSpanningStar`. -/
@[grind =] theorem isRainbowSpanningStar_def (S G : Graph α β) (c : β → ι) :
    IsRainbowSpanningStar S G c ↔ IsSpanningStar S G ∧ S.IsRainbow c := Iff.rfl

/-- A subgraph `S` is a *rainbow spanning star of `(G, c)` centered at `r`* if it is a spanning
star of `G` centered at `r` and rainbow under `c`. -/
def IsRainbowSpanningStarAt (S G : Graph α β) (c : β → ι) (r : α) : Prop :=
  IsSpanningStarAt S G r ∧ S.IsRainbow c

/-- Unfolding characterization of `IsRainbowSpanningStarAt`. -/
@[grind =] theorem isRainbowSpanningStarAt_def (S G : Graph α β) (c : β → ι) (r : α) :
    IsRainbowSpanningStarAt S G c r ↔ IsSpanningStarAt S G r ∧ S.IsRainbow c := Iff.rfl

/-- `S` is a rainbow spanning star of `(G, c)` iff it is a rainbow spanning star at some center. -/
theorem isRainbowSpanningStar_iff_exists :
    IsRainbowSpanningStar S G c ↔ ∃ r, IsRainbowSpanningStarAt S G c r :=
  ⟨fun ⟨⟨hT, r, hS⟩, hR⟩ ↦ ⟨r, ⟨hT, hS⟩, hR⟩, fun ⟨r, ⟨hT, hS⟩, hR⟩ ↦ ⟨⟨hT, r, hS⟩, hR⟩⟩

/-- A rainbow spanning star is a spanning star. -/
theorem IsRainbowSpanningStar.isSpanningStar (h : IsRainbowSpanningStar S G c) :
    IsSpanningStar S G := h.1

/-- A rainbow spanning star is rainbow under `c`. -/
theorem IsRainbowSpanningStar.isRainbow (h : IsRainbowSpanningStar S G c) : S.IsRainbow c := h.2

/-- Every rainbow spanning star is a rainbow spanning tree. -/
theorem IsRainbowSpanningStar.isRainbowSpanningTree (h : IsRainbowSpanningStar S G c) :
    S.IsRainbowSpanningTree G c := ⟨h.1.isSpanningTree, h.2⟩

/-- A rainbow spanning star is a spanning tree. -/
theorem IsRainbowSpanningStar.isSpanningTree (h : IsRainbowSpanningStar S G c) :
    S.IsSpanningTree G := h.1.isSpanningTree

/-- A rainbow spanning star is a subgraph of `G`. -/
theorem IsRainbowSpanningStar.le (h : IsRainbowSpanningStar S G c) : S ≤ G := h.1.le

/-- A rainbow spanning star has the same vertex set as `G`. -/
theorem IsRainbowSpanningStar.vertexSet_eq (h : IsRainbowSpanningStar S G c) : V(S) = V(G) :=
  h.1.vertexSet_eq

/-- A rainbow spanning star centered at `r` is a spanning star centered at `r`. -/
theorem IsRainbowSpanningStarAt.isSpanningStarAt (h : IsRainbowSpanningStarAt S G c r) :
    IsSpanningStarAt S G r := h.1

/-- A rainbow spanning star centered at `r` is rainbow under `c`. -/
theorem IsRainbowSpanningStarAt.isRainbow (h : IsRainbowSpanningStarAt S G c r) : S.IsRainbow c :=
  h.2

/-- A rainbow spanning star centered at `r` is a rainbow spanning star. -/
theorem IsRainbowSpanningStarAt.isRainbowSpanningStar (h : IsRainbowSpanningStarAt S G c r) :
    IsRainbowSpanningStar S G c := ⟨h.1.isSpanningStar, h.2⟩

/-- A rainbow spanning star centered at `r` is a rainbow spanning tree. -/
theorem IsRainbowSpanningStarAt.isRainbowSpanningTree (h : IsRainbowSpanningStarAt S G c r) :
    S.IsRainbowSpanningTree G c := ⟨h.1.isSpanningTree, h.2⟩

/-- A rainbow spanning star centered at `r` is a star centered at `r`. -/
theorem IsRainbowSpanningStarAt.isStarAt (h : IsRainbowSpanningStarAt S G c r) : IsStarAt S r :=
  h.1.isStarAt

/-- The center of a rainbow spanning star of `(G, c)` belongs to `V(G)`. -/
theorem IsRainbowSpanningStarAt.center_mem (h : IsRainbowSpanningStarAt S G c r) : r ∈ V(G) :=
  h.1.center_mem

/-- A rainbow spanning star centered at `r` is a subgraph of `G`. -/
theorem IsRainbowSpanningStarAt.le (h : IsRainbowSpanningStarAt S G c r) : S ≤ G := h.1.le

/-- Every link `S.IsLink e x y` in a star centered at `r` has one endpoint equal to `r` and its
endpoints are distinct. -/
theorem IsStarAt.eq_of_isLink (hS : IsStarAt S r) {e : β} {x y : α} (he : S.IsLink e x y) :
    (x = r ∨ y = r) ∧ x ≠ y := by
  have _ : S.Loopless := hS.isTree.loopless
  exact ⟨((hS.inc_center he.edge_mem).eq_or_eq_of_isLink he).imp Eq.symm Eq.symm, he.ne⟩

/-- In a star centered at `r`, the incidence set of `r` is the entire edge set `E(S)`. -/
theorem IsStarAt.incidenceSet_center (hS : IsStarAt S r) : S.incidenceSet r = E(S) :=
  subset_antisymm (S.incidenceSet_subset_edgeSet r) fun _ he ↦ hS.inc_center he

/-- In a star centered at `r`, an edge is incident with a non-center vertex `v ≠ r` iff it links
`r` and `v`. -/
theorem IsStarAt.inc_iff_isLink_center (hS : IsStarAt S r) {e : β} {v : α} (hvr : v ≠ r) :
    S.Inc e v ↔ S.IsLink e r v := by
  refine ⟨fun ⟨w, he⟩ ↦ ?_, fun he ↦ he.inc_right⟩
  rcases (hS.eq_of_isLink he).1 with h | rfl
  · exact (hvr h).elim
  · exact he.symm

/-- Link characterization in a star centered at `r`. -/
theorem IsStarAt.isLink_iff (hS : IsStarAt S r) {e : β} {x y : α} :
    S.IsLink e x y ↔ (x = r ∧ S.Inc e y ∧ y ≠ r) ∨ (y = r ∧ S.Inc e x ∧ x ≠ r) := by
  constructor
  · intro he
    obtain ⟨hr, hne⟩ := hS.eq_of_isLink he
    rcases hr with rfl | rfl
    · exact Or.inl ⟨rfl, he.inc_right, hne.symm⟩
    · exact Or.inr ⟨rfl, he.inc_left, hne⟩
  · rintro (⟨rfl, hinc, hne⟩ | ⟨rfl, hinc, hne⟩)
    · exact (hS.inc_iff_isLink_center hne).mp hinc
    · exact ((hS.inc_iff_isLink_center hne).mp hinc).symm

/-- In a star `S` centered at `r`, every vertex `v ∈ V(S)` with `v ≠ r` is linked to `r` by a
unique edge of `S`. -/
theorem IsStarAt.existsUnique_isLink (hS : IsStarAt S r) {v : α} (hv : v ∈ V(S)) (hvr : v ≠ r) :
    ∃! e : β, S.IsLink e r v := by
  have hsimp : S.Simple := hS.isTree.simple
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hS.isTree.connected.reachable hv hS.center_mem)
  cases p with
  | nil => exact (hvr rfl).elim
  | @cons _ w _ e he _ =>
    have hw : w = r := (hS.eq_of_isLink he).1.resolve_left hvr
    subst hw
    exact ⟨e, he.symm, fun f hf ↦ hsimp.eq_of_isLink hf he.symm⟩

/-- In a spanning star `S` of `G` centered at `r`, every `v ∈ V(G)` with `v ≠ r` is linked to `r`
by a unique edge of `S`. -/
theorem IsSpanningStarAt.existsUnique_isLink (h : IsSpanningStarAt S G r) {v : α}
    (hv : v ∈ V(G)) (hvr : v ≠ r) : ∃! e : β, S.IsLink e r v :=
  h.isStarAt.existsUnique_isLink (h.vertexSet_eq.symm ▸ hv) hvr

/-- In a finite-vertex star `S` centered at `r`, the center has degree `V(S).ncard - 1`. -/
theorem IsStarAt.degree_center [Finite V(S)] (hS : IsStarAt S r) :
    S.degree r = V(S).ncard - 1 := by
  have _ : S.Loopless := hS.isTree.loopless
  have hcard := hS.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  rw [S.degree_eq_incidenceCount, S.incidenceCount_def, hS.incidenceSet_center]
  omega

/-- In a finite-vertex spanning star `S` of `G` centered at `r`, the center has degree
`V(G).ncard - 1` in `S`. -/
theorem IsSpanningStarAt.degree_center [Finite V(G)] (h : IsSpanningStarAt S G r) :
    S.degree r = V(G).ncard - 1 := by
  have _ : Finite V(S) := by rw [h.vertexSet_eq]; infer_instance
  rw [h.isStarAt.degree_center, h.vertexSet_eq]

/-- Every non-center vertex `v ∈ V(S)` of a star `S` centered at `r` has extended degree `1`. -/
theorem IsStarAt.eDegree_of_ne (hS : IsStarAt S r) {v : α} (hv : v ∈ V(S)) (hvr : v ≠ r) :
    S.eDegree v = 1 := by
  have _ : S.Loopless := hS.isTree.loopless
  obtain ⟨e, he, huniq⟩ := hS.existsUnique_isLink hv hvr
  have hinc : S.incidenceSet v = {e} := by
    ext f
    rw [mem_incidenceSet, hS.inc_iff_isLink_center hvr, mem_singleton_iff]
    exact ⟨huniq f, fun hfe ↦ hfe ▸ he⟩
  rw [S.eDegree_eq_encard_incidenceSet, hinc, encard_singleton]

/-- Every non-center vertex `v ∈ V(S)` of a star `S` centered at `r` is a leaf of `S`. -/
theorem IsStarAt.isLeaf_of_ne (hS : IsStarAt S r) {v : α} (hv : v ∈ V(S)) (hvr : v ≠ r) :
    S.IsLeaf v :=
  isLeaf_iff_eDegree_eq_one.mpr (hS.eDegree_of_ne hv hvr)

/-- Every non-center vertex `v ∈ V(S)` of a star `S` centered at `r` has degree `1`. -/
theorem IsStarAt.degree_of_ne (hS : IsStarAt S r) {v : α} (hv : v ∈ V(S)) (hvr : v ≠ r) :
    S.degree v = 1 := by
  rw [S.degree_def, hS.eDegree_of_ne hv hvr]; rfl

/-- Every non-center vertex `v ∈ V(G)` of a spanning star `S` of `G` centered at `r` has degree `1`
in `S`. -/
theorem IsSpanningStarAt.degree_of_ne (h : IsSpanningStarAt S G r) {v : α}
    (hv : v ∈ V(G)) (hvr : v ≠ r) : S.degree v = 1 :=
  h.isStarAt.degree_of_ne (h.vertexSet_eq.symm ▸ hv) hvr

/-- A finite star with at least `3` vertices has a unique center. -/
theorem IsStarAt.unique_center [Finite V(S)] (hcard : 3 ≤ V(S).ncard)
    (h₁ : IsStarAt S r₁) (h₂ : IsStarAt S r₂) : r₁ = r₂ := by
  by_contra hne
  have h1 : S.degree r₁ = V(S).ncard - 1 := h₁.degree_center
  have h2 : S.degree r₁ = 1 := h₂.degree_of_ne h₁.center_mem hne
  omega

/-- A finite spanning star of `G` with `3 ≤ V(G).ncard` has a unique center. -/
theorem IsSpanningStarAt.unique_center [Finite V(G)] (hcard : 3 ≤ V(G).ncard)
    (h₁ : IsSpanningStarAt S G r₁) (h₂ : IsSpanningStarAt S G r₂) : r₁ = r₂ := by
  have _ : Finite V(S) := by rw [h₁.vertexSet_eq]; infer_instance
  exact h₁.isStarAt.unique_center (h₁.vertexSet_eq ▸ hcard) h₂.isStarAt

/-- Constructor for `IsStarAt`: a loopless multigraph `S` with `r ∈ V(S)` in which every edge
is incident with `r` and every `v ∈ V(S) \ {r}` is linked to `r` by a unique edge is a star
centered at `r`. -/
theorem isStarAt_of_existsUnique_isLink (hloop : S.Loopless) (hr : r ∈ V(S))
    (hinc : ∀ e ∈ E(S), S.Inc e r)
    (huniq : ∀ v ∈ V(S), v ≠ r → ∃! e : β, S.IsLink e r v) : IsStarAt S r := by
  have hlink_r : ∀ {e x y}, S.IsLink e x y → (x = r ∨ y = r) ∧ x ≠ y := fun he ↦
    ⟨((hinc _ he.edge_mem).eq_or_eq_of_isLink he).imp Eq.symm Eq.symm, he.ne⟩
  have hsimp : S.Simple :=
    { toLoopless := hloop
      eq_of_isLink := fun e₁ e₂ x y he₁ he₂ ↦ by
        obtain ⟨hx | hy, hne⟩ := hlink_r he₁
        · subst hx; exact (huniq y he₁.right_mem hne.symm).unique he₁ he₂
        · subst hy; exact (huniq x he₁.left_mem hne).unique he₁.symm he₂.symm }
  have hreach_r : ∀ x ∈ V(S), S.Reachable r x := fun x hx ↦ by
    by_cases hxr : x = r
    · subst hxr; exact Reachable.refl hr
    · obtain ⟨e, he, _⟩ := huniq x hx hxr; exact he.reachable
  have hconn : S.Connected :=
    connected_iff_forall_reachable.mpr ⟨⟨r, hr⟩, fun x y hx hy ↦
      (hreach_r x hx).symm.trans (hreach_r y hy)⟩
  have hfor : S.IsForest := isForest_def.mpr fun u c hc ↦ by
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ v₁ _ e₁ h₁ p₁ =>
      cases p₁ with
      | nil => exact h₁.ne rfl
      | @cons _ v₂ _ e₂ h₂ p₂ =>
        cases p₂ with
        | nil =>
          have heq : e₁ = e₂ := hsimp.eq_of_isLink h₁ h₂.symm
          have hnd : ([e₁, e₂] : List β).Nodup := by
            simpa only [Walk.isTrail_def, Walk.edges_cons, Walk.edges_nil] using hc.isTrail
          simp [heq] at hnd
        | @cons _ v₃ _ e₃ h₃ p₃ =>
          have hnd : (v₁ :: v₂ :: p₃.support).Nodup := by
            simpa only [Walk.support_cons, List.tail_cons] using hc.support_tail_nodup
          rw [List.nodup_cons, List.mem_cons, not_or, List.nodup_cons] at hnd
          obtain ⟨hr₂, hne₂⟩ := hlink_r h₂
          rcases hr₂ with rfl | rfl
          · have hv₃ : v₃ = v₁ := (hlink_r h₃).1.resolve_left hne₂.symm
            exact hnd.1.2 (hv₃ ▸ p₃.start_mem_support)
          · have hu : u = v₂ := (hlink_r h₁).1.resolve_right hne₂
            exact hnd.2.1 (hu ▸ p₃.end_mem_support)
  exact ⟨(isTree_def S).mpr ⟨hconn, hfor⟩, hr, hinc⟩

/-- Constructor for `IsSpanningStarAt` on `G.restrict F`: if `r ∈ V(G)`, every `e ∈ F` is a
nonloop incident with `r` in `G`, and every `v ∈ V(G) \ {r}` has a unique edge `e ∈ F` linking `r`
and `v`, then `G.restrict F` is a spanning star of `G` centered at `r`. -/
theorem isSpanningStarAt_restrict {F : Set β} (hr : r ∈ V(G))
    (hinc : ∀ e ∈ F, G.IsNonloopAt e r)
    (huniq : ∀ v ∈ V(G), v ≠ r → ∃! e : β, e ∈ F ∧ G.IsLink e r v) :
    IsSpanningStarAt (G.restrict F) G r := by
  have hstar : IsStarAt (G.restrict F) r := isStarAt_of_existsUnique_isLink
    ⟨fun e x hloop ↦
      let ⟨hG, heF⟩ := restrict_isLoopAt.mp hloop
      (hinc e heF).not_isLoopAt x hG⟩
    (by rwa [vertexSet_restrict])
    (fun e he ↦ by
      rw [edgeSet_restrict] at he
      exact restrict_inc.mpr ⟨(hinc e he.2).inc, he.2⟩)
    (fun v hv hvr ↦ by
      rw [vertexSet_restrict] at hv
      simpa only [restrict_isLink] using huniq v hv hvr)
  exact ⟨(isSpanningTree_def (G.restrict F) G).mpr
    ⟨G.restrict_isSpanningSubgraph F, hstar.isTree⟩, hstar⟩

/-- Constructor for `IsSpanningStarAt` on `G.restrict F` when `G` is already loopless. -/
theorem isSpanningStarAt_restrict_of_loopless [G.Loopless] {F : Set β} (hr : r ∈ V(G))
    (hinc : ∀ e ∈ F, G.Inc e r)
    (huniq : ∀ v ∈ V(G), v ≠ r → ∃! e : β, e ∈ F ∧ G.IsLink e r v) :
    IsSpanningStarAt (G.restrict F) G r :=
  isSpanningStarAt_restrict hr (fun e he ↦ (hinc e he).isNonloopAt) huniq

end Stars

/-! ### 3. Spanning Paths and Rainbow Spanning Paths -/

section Paths

variable {α : Type u} {β : Type v} {ι : Type w} {P G : Graph α β} {c : β → ι}

/-- A subgraph `P` is a *spanning path of `G`* if `P` is a spanning tree of `G` in which every
vertex has extended degree at most `2`. -/
def IsSpanningPath (P G : Graph α β) : Prop :=
  P.IsSpanningTree G ∧ ∀ v ∈ V(P), P.eDegree v ≤ 2

/-- Unfolding characterization of `IsSpanningPath`. -/
@[grind =] theorem isSpanningPath_def (P G : Graph α β) :
    IsSpanningPath P G ↔ P.IsSpanningTree G ∧ ∀ v ∈ V(P), P.eDegree v ≤ 2 := Iff.rfl

/-- Every spanning path is a spanning tree. -/
theorem IsSpanningPath.isSpanningTree (h : IsSpanningPath P G) : P.IsSpanningTree G := h.1

/-- Every vertex of a spanning path has extended degree at most `2`. -/
theorem IsSpanningPath.eDegree_le_two (h : IsSpanningPath P G) {v : α} (hv : v ∈ V(P)) :
    P.eDegree v ≤ 2 := h.2 v hv

/-- A spanning path is a spanning subgraph of `G`. -/
theorem IsSpanningPath.isSpanningSubgraph (h : IsSpanningPath P G) : P ≤s G :=
  h.1.isSpanningSubgraph

/-- A spanning path is a subgraph of `G`. -/
theorem IsSpanningPath.le (h : IsSpanningPath P G) : P ≤ G := h.1.le

/-- A spanning path has the same vertex set as `G`. -/
theorem IsSpanningPath.vertexSet_eq (h : IsSpanningPath P G) : V(P) = V(G) := h.1.vertexSet_eq

/-- A spanning path is a tree. -/
theorem IsSpanningPath.isTree (h : IsSpanningPath P G) : P.IsTree := h.1.isTree

/-- Every vertex has natural-number degree at most `2` in a spanning path. -/
theorem IsSpanningPath.degree_le_two (h : IsSpanningPath P G) (v : α) : P.degree v ≤ 2 := by
  by_cases hv : v ∈ V(P)
  · rw [P.degree_def]; exact ENat.toNat_le_of_le_natCast (h.eDegree_le_two hv)
  · rw [P.degree_eq_zero_of_notMem hv]; exact Nat.zero_le 2

/-- On a finite-vertex multigraph `G`, `P` is a spanning path of `G` iff `P` is a spanning tree of
`G` and every `v ∈ V(P)` satisfies `P.degree v ≤ 2`. -/
theorem isSpanningPath_iff_degree_le_two [Finite V(G)] :
    IsSpanningPath P G ↔ P.IsSpanningTree G ∧ ∀ v ∈ V(P), P.degree v ≤ 2 := by
  refine ⟨fun h ↦ ⟨h.isSpanningTree, fun v _ ↦ h.degree_le_two v⟩, fun ⟨hT, hdeg⟩ ↦ ⟨hT, ?_⟩⟩
  have _ : Finite V(P) := by rw [hT.vertexSet_eq]; infer_instance
  have hEfin : E(P).Finite := hT.isTree.finite_edgeSet
  intro v hv
  have hfin : (P.incidenceSet v).Finite := hEfin.subset (P.incidenceSet_subset_edgeSet v)
  rw [← P.cast_degree_eq hfin]
  exact_mod_cast hdeg v hv

/-- A subgraph `P` is a *rainbow spanning path* of `(G, c)` if it is a spanning path of `G` and
rainbow under `c`. -/
def IsRainbowSpanningPath (P G : Graph α β) (c : β → ι) : Prop :=
  IsSpanningPath P G ∧ P.IsRainbow c

/-- Unfolding characterization of `IsRainbowSpanningPath`. -/
@[grind =] theorem isRainbowSpanningPath_def (P G : Graph α β) (c : β → ι) :
    IsRainbowSpanningPath P G c ↔ IsSpanningPath P G ∧ P.IsRainbow c := Iff.rfl

/-- A rainbow spanning path is a spanning path. -/
theorem IsRainbowSpanningPath.isSpanningPath (h : IsRainbowSpanningPath P G c) :
    IsSpanningPath P G := h.1

/-- A rainbow spanning path is rainbow under `c`. -/
theorem IsRainbowSpanningPath.isRainbow (h : IsRainbowSpanningPath P G c) : P.IsRainbow c := h.2

/-- Every rainbow spanning path is a rainbow spanning tree. -/
theorem IsRainbowSpanningPath.isRainbowSpanningTree (h : IsRainbowSpanningPath P G c) :
    P.IsRainbowSpanningTree G c := ⟨h.1.isSpanningTree, h.2⟩

/-- A rainbow spanning path is a spanning tree. -/
theorem IsRainbowSpanningPath.isSpanningTree (h : IsRainbowSpanningPath P G c) :
    P.IsSpanningTree G := h.1.isSpanningTree

/-- A rainbow spanning path is a subgraph of `G`. -/
theorem IsRainbowSpanningPath.le (h : IsRainbowSpanningPath P G c) : P ≤ G := h.1.le

/-- On a finite multigraph with at least `4` vertices, a spanning path cannot be a star centered
at any vertex `r` (since a star center has degree `V(G).ncard - 1 ≥ 3 > 2`). -/
theorem IsSpanningPath.not_isStarAt_of_four_le [Finite V(G)] (hcard : 4 ≤ V(G).ncard)
    (hP : IsSpanningPath P G) (r : α) : ¬ IsStarAt P r := by
  intro hS
  have _ : Finite V(P) := by rw [hP.vertexSet_eq]; infer_instance
  have hdeg_r : P.degree r = V(G).ncard - 1 := by rw [hS.degree_center, hP.vertexSet_eq]
  have hle : P.degree r ≤ 2 := hP.degree_le_two r
  omega

/-- On a finite multigraph with at least `4` vertices, no spanning path is a star. -/
theorem IsSpanningPath.not_isStar_of_four_le [Finite V(G)] (hcard : 4 ≤ V(G).ncard)
    (hP : IsSpanningPath P G) : ¬ IsStar P :=
  fun ⟨r, hr⟩ ↦ hP.not_isStarAt_of_four_le hcard r hr

end Paths

end Papers.arxiv_2310_19242
