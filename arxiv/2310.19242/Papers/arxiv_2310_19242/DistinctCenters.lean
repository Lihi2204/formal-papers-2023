module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Asthana, Shreev Goyal, "Rainbow Stars
   and Rota's Basis Conjecture for Graphic Matroids", arXiv:2310.19242,
   https://arxiv.org/abs/2310.19242v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19242.Decompositions

/-!
# Rainbow Star Decompositions for Distinct-Center Monochromatic Stars

Formalization of Section 3.1 (`\label{thm:starsdifferent}` and `\label{prop:onlyone}`) of Asthana
and Goyal (`arXiv:2310.19242v1`, *"Rainbow Stars and Rota's Basis Conjecture for Graphic
Matroids"*): when an `n`-vertex connected finite multigraph `G` is edge-colored with `n - 1` colors
so that every color class is a spanning star with a distinct center, `G` admits a decomposition
into `n - 1` edge-disjoint rainbow spanning stars (`StarsToStars`), and this decomposition is
unique.

## Main declarations

* `Papers.arxiv_2310_19242.distinctCenterRainbowStar`: explicit rainbow spanning star centered at
  `center k`, built from the color-`k` edge to the uncolored vertex `v₀` and the color-`j` edges
  to `center j` for `j ≠ k`.
* `Papers.arxiv_2310_19242.existsUnique_mem_vertexSet_notMem_range`,
  `Papers.arxiv_2310_19242.distinctCenterRainbowStar_isRainbowSpanningStarAt`,
  `Papers.arxiv_2310_19242.distinctCenterRainbowStar_isRainbowSpanningStarFamily`,
  `Papers.arxiv_2310_19242.distinctCenterRainbowStar_isRainbowSpanningStarDecomp`: structural API
  for the uncolored vertex and the constructed rainbow star decomposition.
* `Papers.arxiv_2310_19242.starsToStars_of_injective_center`,
  `Papers.arxiv_2310_19242.starsToStars_of_distinct_centers`: Stars-to-Stars holds whenever all
  monochromatic spanning stars have pairwise distinct centers.
* `Papers.arxiv_2310_19242.degree_eq_card_filter_isSpanningStarAt`,
  `Papers.arxiv_2310_19242.not_isSpanningStarAt_of_notMem_range_of_mem_decomp`,
  `Papers.arxiv_2310_19242.eq_distinctCenterRainbowStar_of_isRainbowSpanningStarAt`,
  `Papers.arxiv_2310_19242.isRainbowSpanningStarDecomp_eq_range_distinctCenterRainbowStar`,
  `Papers.arxiv_2310_19242.existsUnique_isRainbowSpanningStarDecomp_of_injective_center`,
  `Papers.arxiv_2310_19242.natCard_isRainbowSpanningStarDecomp_of_injective_center`,
  `Papers.arxiv_2310_19242.existsUnique_isRainbowSpanningStarDecomp_of_distinct_centers`,
  `Papers.arxiv_2310_19242.natCard_isRainbowSpanningStarDecomp_of_distinct_centers`:
  degree-counting formula, obstruction at `v₀`, edge-forcing for each rainbow star, and
  uniqueness of the rainbow spanning star decomposition.

## Source correspondence

Source paper: Anant Asthana and Shreev Goyal, `arXiv:2310.19242v1` (`main.tex`), Section 3.1:

* `\label{thm:starsdifferent}`: `distinctCenterRainbowStar`,
  `distinctCenterRainbowStar_isRainbowSpanningStarAt`,
  `distinctCenterRainbowStar_isRainbowSpanningStarFamily`,
  `distinctCenterRainbowStar_isRainbowSpanningStarDecomp`, `starsToStars_of_injective_center`,
  `starsToStars_of_distinct_centers`.
* `\label{prop:onlyone}`: `degree_eq_card_filter_isSpanningStarAt`,
  `not_isSpanningStarAt_of_notMem_range_of_mem_decomp`,
  `eq_distinctCenterRainbowStar_of_isRainbowSpanningStarAt`,
  `isRainbowSpanningStarDecomp_eq_range_distinctCenterRainbowStar`,
  `existsUnique_isRainbowSpanningStarDecomp_of_injective_center`,
  `natCard_isRainbowSpanningStarDecomp_of_injective_center`,
  `existsUnique_isRainbowSpanningStarDecomp_of_distinct_centers`,
  `natCard_isRainbowSpanningStarDecomp_of_distinct_centers`.

## Formalization Notes

None.
-/

public section

open Set Function Finset Graph
open scoped Graph

universe u v w

namespace Papers.arxiv_2310_19242

/-! ### 1. Rainbow Star Construction and Existence -/

section DistinctCenterConstruction

variable {α : Type u} {β : Type v} {ι : Type w} {G : Graph α β} {c : β → ι} {center : ι → α}
  {v₀ : α} {k : ι}

/-- The candidate rainbow spanning star centered at `center k` in the distinct-center
construction: it keeps the edges of `G` linking `center k` to `v₀` of color `k`, together with
the edges of `G` linking `center k` to `center (c e)` of every other color `c e ≠ k`. -/
def distinctCenterRainbowStar (G : Graph α β) (c : β → ι) (center : ι → α) (v₀ : α)
    (k : ι) : Graph α β :=
  G.restrict {e | e ∈ E(G) ∧
    ((c e = k ∧ G.IsLink e (center k) v₀) ∨
      (c e ≠ k ∧ G.IsLink e (center k) (center (c e))))}

/-- Unfolding characterization of `distinctCenterRainbowStar`. -/
theorem distinctCenterRainbowStar_def (G : Graph α β) (c : β → ι) (center : ι → α) (v₀ : α)
    (k : ι) :
    distinctCenterRainbowStar G c center v₀ k =
      G.restrict {e | e ∈ E(G) ∧
        ((c e = k ∧ G.IsLink e (center k) v₀) ∨
          (c e ≠ k ∧ G.IsLink e (center k) (center (c e))))} := by
  rw [distinctCenterRainbowStar]

/-- The vertex set of `distinctCenterRainbowStar G c center v₀ k` equals `V(G)`. -/
@[simp, grind =] theorem vertexSet_distinctCenterRainbowStar (G : Graph α β) (c : β → ι)
    (center : ι → α) (v₀ : α) (k : ι) :
    V(distinctCenterRainbowStar G c center v₀ k) = V(G) := by
  rw [distinctCenterRainbowStar_def, vertexSet_restrict]

/-- The edge set of `distinctCenterRainbowStar G c center v₀ k`. -/
@[simp, grind =] theorem edgeSet_distinctCenterRainbowStar (G : Graph α β) (c : β → ι)
    (center : ι → α) (v₀ : α) (k : ι) :
    E(distinctCenterRainbowStar G c center v₀ k) =
      {e | e ∈ E(G) ∧
        ((c e = k ∧ G.IsLink e (center k) v₀) ∨
          (c e ≠ k ∧ G.IsLink e (center k) (center (c e))))} := by
  rw [distinctCenterRainbowStar_def, edgeSet_restrict]
  ext e
  simp only [mem_inter_iff, mem_ofPred_eq, and_iff_right_iff_imp]
  exact And.left

/-- Link characterization of `distinctCenterRainbowStar G c center v₀ k`. -/
@[simp, grind =] theorem distinctCenterRainbowStar_isLink_iff {e : β} {x y : α} :
    (distinctCenterRainbowStar G c center v₀ k).IsLink e x y ↔
      G.IsLink e x y ∧
        ((c e = k ∧ G.IsLink e (center k) v₀) ∨
          (c e ≠ k ∧ G.IsLink e (center k) (center (c e)))) := by
  rw [distinctCenterRainbowStar_def, restrict_isLink, mem_ofPred_eq]
  exact ⟨fun ⟨⟨_, h⟩, hg⟩ ↦ ⟨hg, h⟩, fun ⟨hg, h⟩ ↦ ⟨⟨hg.edge_mem, h⟩, hg⟩⟩

/-- `distinctCenterRainbowStar G c center v₀ k` is a subgraph of `G`. -/
@[simp] theorem distinctCenterRainbowStar_le (G : Graph α β) (c : β → ι) (center : ι → α)
    (v₀ : α) (k : ι) : distinctCenterRainbowStar G c center v₀ k ≤ G := by
  rw [distinctCenterRainbowStar_def]; exact restrict_le

/-- `distinctCenterRainbowStar G c center v₀ k` is a spanning subgraph of `G`. -/
@[simp] theorem distinctCenterRainbowStar_isSpanningSubgraph (G : Graph α β) (c : β → ι)
    (center : ι → α) (v₀ : α) (k : ι) : distinctCenterRainbowStar G c center v₀ k ≤s G := by
  rw [distinctCenterRainbowStar_def]; exact G.restrict_isSpanningSubgraph _

private lemma mem_edgeSet_distinctCenterRainbowStar_iff {e : β} :
    e ∈ E(distinctCenterRainbowStar G c center v₀ k) ↔
      e ∈ E(G) ∧
        ((c e = k ∧ G.IsLink e (center k) v₀) ∨
          (c e ≠ k ∧ G.IsLink e (center k) (center (c e)))) := by
  rw [edgeSet_distinctCenterRainbowStar, mem_ofPred_eq]

private lemma ncard_vertexSet_sdiff_range_eq_one [Finite V(G)] [Fintype ι]
    (hV : V(G).Nonempty) (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmem : ∀ k : ι, center k ∈ V(G)) (hinj : Injective center) :
    (V(G) \ Set.range center).ncard = 1 := by
  have hsub : Set.range center ⊆ V(G) := Set.range_subset_iff.mpr hmem
  have hVpos : 1 ≤ V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hV
  have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite V(G))
  have hrange : (Set.range center).ncard = Fintype.card ι := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  omega

/-- When `V(G)` is finite and nonempty, `Fintype.card ι = V(G).ncard - 1`, and `center : ι → α`
injectively picks vertices of `G`, there is a unique vertex `v₀ ∈ V(G)` outside
`Set.range center`. -/
theorem existsUnique_mem_vertexSet_notMem_range [Finite V(G)] [Fintype ι] (hV : V(G).Nonempty)
    (hcard : Fintype.card ι = V(G).ncard - 1) (hmem : ∀ k : ι, center k ∈ V(G))
    (hinj : Injective center) : ∃! v₀ : α, v₀ ∈ V(G) ∧ v₀ ∉ Set.range center := by
  have hnc := ncard_vertexSet_sdiff_range_eq_one hV hcard hmem hinj
  obtain ⟨v₀, hv₀⟩ := Set.ncard_eq_one.mp hnc
  refine ⟨v₀, ?_, fun w hw ↦ ?_⟩
  · have hmem' : v₀ ∈ V(G) \ Set.range center := by rw [hv₀]; exact Set.mem_singleton v₀
    exact hmem'
  · have hmem' : w ∈ ({v₀} : Set α) := by rw [← hv₀]; exact hw
    exact Set.mem_singleton_iff.mp hmem'

/-- Every vertex `v ∈ V(G)` either equals the uncolored vertex `v₀` or lies in
`Set.range center`. -/
theorem mem_vertexSet_eq_or_mem_range [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1) (hmem : ∀ k : ι, center k ∈ V(G))
    (hinj : Injective center) (hv₀ : v₀ ∈ V(G)) (hv₀_not : v₀ ∉ Set.range center)
    {v : α} (hv : v ∈ V(G)) : v = v₀ ∨ v ∈ Set.range center := by
  by_cases hvr : v ∈ Set.range center
  · exact Or.inr hvr
  · have hnc := ncard_vertexSet_sdiff_range_eq_one ⟨v₀, hv₀⟩ hcard hmem hinj
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hnc
    have hv₀_mem : v₀ ∈ ({w} : Set α) := hw ▸ ⟨hv₀, hv₀_not⟩
    have hv_mem : v ∈ ({w} : Set α) := hw ▸ ⟨hv, hvr⟩
    exact Or.inl ((Set.mem_singleton_iff.mp hv_mem).trans (Set.mem_singleton_iff.mp hv₀_mem).symm)

private lemma isMonoSpanningTreeColoring_of_isSpanningStarAt
    (hstar : ∀ j : ι, IsSpanningStarAt (colorClass G c j) G (center j)) :
    IsMonoSpanningTreeColoring G c :=
  (isMonoSpanningTreeColoring_def G c).mpr fun j ↦ (hstar j).isSpanningTree

/-- Each `distinctCenterRainbowStar G c center v₀ k` is a spanning star of `G` centered at
`center k`. -/
theorem distinctCenterRainbowStar_isSpanningStarAt [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hstar : ∀ j : ι, IsSpanningStarAt (colorClass G c j) G (center j))
    (hinj : Injective center) (hv₀ : v₀ ∈ V(G)) (hv₀_not : v₀ ∉ Set.range center) (k : ι) :
    IsSpanningStarAt (distinctCenterRainbowStar G c center v₀ k) G (center k) := by
  have hmono : IsMonoSpanningTreeColoring G c :=
    isMonoSpanningTreeColoring_of_isSpanningStarAt hstar
  have _ : G.Loopless := hmono.loopless
  rw [distinctCenterRainbowStar_def]
  refine isSpanningStarAt_restrict_of_loopless (hstar k).center_mem (fun e he ↦ ?_)
    (fun v hv hvk ↦ ?_)
  · rcases he.2 with ⟨_, hlink⟩ | ⟨_, hlink⟩
    · exact hlink.inc_left
    · exact hlink.inc_left
  · rcases mem_vertexSet_eq_or_mem_range hcard (fun j ↦ (hstar j).center_mem) hinj hv₀
        hv₀_not hv with hvv₀ | ⟨j, hj⟩
    · subst hvv₀
      have hne : v ≠ center k := fun h ↦ hv₀_not ⟨k, h.symm⟩
      obtain ⟨e, he, huniq⟩ := (hstar k).existsUnique_isLink hv₀ hne
      rw [colorClass_isLink_iff] at he
      refine ⟨e, ⟨⟨he.1.edge_mem, Or.inl ⟨he.2, he.1⟩⟩, he.1⟩, fun e' ⟨he', hlink'⟩ ↦ ?_⟩
      rcases he'.2 with ⟨hck, _⟩ | ⟨_, hlink2⟩
      · exact huniq e' (colorClass_isLink_iff.mpr ⟨hlink', hck⟩)
      · exact (hv₀_not ⟨c e', (hlink'.right_unique hlink2).symm⟩).elim
    · subst hj
      have hjk : j ≠ k := fun h ↦ hvk (congrArg center h)
      have hkj : center k ≠ center j := hinj.ne hjk.symm
      obtain ⟨e, he, huniq⟩ := (hstar j).existsUnique_isLink (hstar k).center_mem hkj
      rw [colorClass_isLink_iff] at he
      refine ⟨e, ⟨⟨he.1.edge_mem, Or.inr ⟨he.2.symm ▸ hjk, he.2.symm ▸ he.1.symm⟩⟩, he.1.symm⟩,
        fun e' ⟨he', hlink'⟩ ↦ ?_⟩
      rcases he'.2 with ⟨_, hlink2⟩ | ⟨_, hlink2⟩
      · exact (hv₀_not ⟨j, hlink'.right_unique hlink2⟩).elim
      · have hce' : c e' = j := hinj (hlink2.right_unique hlink')
        exact huniq e' (colorClass_isLink_iff.mpr ⟨hlink'.symm, hce'⟩)

/-- Each `distinctCenterRainbowStar G c center v₀ k` is rainbow under `c`. -/
theorem distinctCenterRainbowStar_isRainbow
    (hstar : ∀ j : ι, IsSpanningStarAt (colorClass G c j) G (center j)) (k : ι) :
    (distinctCenterRainbowStar G c center v₀ k).IsRainbow c := by
  rw [isRainbow_def]
  intro e₁ he₁ e₂ he₂ hc
  rw [mem_edgeSet_distinctCenterRainbowStar_iff] at he₁ he₂
  by_cases hck : c e₁ = k
  · have hck₂ : c e₂ = k := hc.symm.trans hck
    have hl₁ : (colorClass G c k).IsLink e₁ (center k) v₀ := by
      rcases he₁.2 with ⟨_, h⟩ | ⟨hne, _⟩
      · exact colorClass_isLink_iff.mpr ⟨h, hck⟩
      · exact (hne hck).elim
    have hl₂ : (colorClass G c k).IsLink e₂ (center k) v₀ := by
      rcases he₂.2 with ⟨_, h⟩ | ⟨hne, _⟩
      · exact colorClass_isLink_iff.mpr ⟨h, hck₂⟩
      · exact (hne hck₂).elim
    exact (hstar k).isTree.simple.eq_of_isLink hl₁ hl₂
  · have hck₂ : c e₂ ≠ k := fun h ↦ hck (hc.trans h)
    have hl₁ : (colorClass G c (c e₁)).IsLink e₁ (center k) (center (c e₁)) := by
      rcases he₁.2 with ⟨heq, _⟩ | ⟨_, h⟩
      · exact (hck heq).elim
      · exact colorClass_isLink_iff.mpr ⟨h, rfl⟩
    have hl₂ : (colorClass G c (c e₁)).IsLink e₂ (center k) (center (c e₁)) := by
      rcases he₂.2 with ⟨heq, _⟩ | ⟨_, h⟩
      · exact (hck₂ heq).elim
      · exact colorClass_isLink_iff.mpr ⟨hc ▸ h, hc.symm⟩
    exact (hstar (c e₁)).isTree.simple.eq_of_isLink hl₁ hl₂

/-- Each `distinctCenterRainbowStar G c center v₀ k` is a rainbow spanning star of `(G, c)`
centered at `center k`. -/
theorem distinctCenterRainbowStar_isRainbowSpanningStarAt [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hstar : ∀ j : ι, IsSpanningStarAt (colorClass G c j) G (center j))
    (hinj : Injective center) (hv₀ : v₀ ∈ V(G)) (hv₀_not : v₀ ∉ Set.range center) (k : ι) :
    IsRainbowSpanningStarAt (distinctCenterRainbowStar G c center v₀ k) G c (center k) :=
  (isRainbowSpanningStarAt_def _ _ _ _).mpr
    ⟨distinctCenterRainbowStar_isSpanningStarAt hcard hstar hinj hv₀ hv₀_not k,
      distinctCenterRainbowStar_isRainbow hstar k⟩

/-- Distinct constructed rainbow stars `distinctCenterRainbowStar G c center v₀ k` have pairwise
disjoint edge sets. -/
theorem pairwise_disjoint_edgeSet_distinctCenterRainbowStar (hinj : Injective center)
    (hv₀_not : v₀ ∉ Set.range center) :
    Pairwise (Disjoint on fun k : ι ↦ E(distinctCenterRainbowStar G c center v₀ k)) := by
  intro k₁ k₂ hne
  refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
  rw [mem_edgeSet_distinctCenterRainbowStar_iff] at he₁ he₂
  rcases he₁.2 with ⟨hc₁, hl₁⟩ | ⟨hc₁, hl₁⟩ <;> rcases he₂.2 with ⟨hc₂, hl₂⟩ | ⟨hc₂, hl₂⟩
  · exact hne (hc₁.symm.trans hc₂)
  · rcases hl₁.eq_and_eq_or_eq_and_eq hl₂ with ⟨_, hv⟩ | ⟨_, hv⟩
    · exact hv₀_not ⟨c e, hv.symm⟩
    · exact hv₀_not ⟨k₂, hv.symm⟩
  · rcases hl₂.eq_and_eq_or_eq_and_eq hl₁ with ⟨_, hv⟩ | ⟨_, hv⟩
    · exact hv₀_not ⟨c e, hv.symm⟩
    · exact hv₀_not ⟨k₁, hv.symm⟩
  · exact hne (hinj (hl₁.left_unique hl₂))

/-- The family `distinctCenterRainbowStar G c center v₀` is a rainbow spanning star family of
`(G, c)`. -/
theorem distinctCenterRainbowStar_isRainbowSpanningStarFamily [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hstar : ∀ j : ι, IsSpanningStarAt (colorClass G c j) G (center j))
    (hinj : Injective center) (hv₀ : v₀ ∈ V(G)) (hv₀_not : v₀ ∉ Set.range center) :
    IsRainbowSpanningStarFamily G c (distinctCenterRainbowStar G c center v₀) := by
  have hmono : IsMonoSpanningTreeColoring G c :=
    isMonoSpanningTreeColoring_of_isSpanningStarAt hstar
  have htree : IsRainbowSpanningTreeFamily G c (distinctCenterRainbowStar G c center v₀) :=
    isRainbowSpanningTreeFamily_of_pairwise_disjoint hmono
      (fun k ↦ (distinctCenterRainbowStar_isRainbowSpanningStarAt hcard hstar hinj hv₀ hv₀_not
        k).isRainbowSpanningTree)
      (pairwise_disjoint_edgeSet_distinctCenterRainbowStar hinj hv₀_not)
  exact (isRainbowSpanningStarFamily_def _ _ _).mpr
    ⟨fun k ↦ (distinctCenterRainbowStar_isRainbowSpanningStarAt hcard hstar hinj hv₀ hv₀_not
      k).isRainbowSpanningStar, htree.pairwise_disjoint, htree.iUnion_edgeSet_eq⟩

/-- The range of `distinctCenterRainbowStar G c center v₀` is a rainbow spanning star
decomposition of `(G, c)`. -/
theorem distinctCenterRainbowStar_isRainbowSpanningStarDecomp [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hstar : ∀ j : ι, IsSpanningStarAt (colorClass G c j) G (center j))
    (hinj : Injective center) (hv₀ : v₀ ∈ V(G)) (hv₀_not : v₀ ∉ Set.range center) :
    IsRainbowSpanningStarDecomp G c (Set.range (distinctCenterRainbowStar G c center v₀)) :=
  (distinctCenterRainbowStar_isRainbowSpanningStarFamily hcard hstar hinj hv₀
    hv₀_not).isRainbowSpanningStarDecomp_range_of_card hcard

/-- **Distinct-Center Stars-to-Stars**: if `G` is connected,
`Fintype.card ι = V(G).ncard - 1`, and every color class `colorClass G c k` is a spanning star of
`G` centered at `center k` with `center` injective, then `StarsToStars G c` holds. -/
theorem starsToStars_of_injective_center [Finite V(G)] [Fintype ι] (hG : G.Connected)
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (center k))
    (hinj : Injective center) : StarsToStars G c := by
  obtain ⟨v₀, ⟨hv₀, hv₀_not⟩, -⟩ :=
    existsUnique_mem_vertexSet_notMem_range hG.nonempty hcard (fun k ↦ (hstar k).center_mem) hinj
  exact (starsToStars_def G c).mpr ⟨Set.range (distinctCenterRainbowStar G c center v₀),
    distinctCenterRainbowStar_isRainbowSpanningStarDecomp hcard hstar hinj hv₀ hv₀_not⟩

/-- Existential-center formulation of `starsToStars_of_injective_center`: if `G` is connected,
`Fintype.card ι = V(G).ncard - 1`, and the monochromatic spanning stars have pairwise distinct
centers, then `StarsToStars G c` holds. -/
theorem starsToStars_of_distinct_centers [Finite V(G)] [Fintype ι] (hG : G.Connected)
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (h : ∃ center : ι → α, Injective center ∧
      ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (center k)) :
    StarsToStars G c :=
  let ⟨_, hinj, hstar⟩ := h
  starsToStars_of_injective_center hG hcard hstar hinj

end DistinctCenterConstruction

/-! ### 2. Uniqueness of the Rainbow Star Decomposition -/

section DistinctCenterUniqueness

variable {α : Type u} {β : Type v} {ι : Type w} {G S : Graph α β} {c : β → ι} {center : ι → α}
  {v₀ : α} {D : Set (Graph α β)}

/-- In `G`, the uncolored vertex `v₀ ∉ Set.range center` has degree `Fintype.card ι`. -/
theorem degree_uncolored_of_injective_center [Finite V(G)] [Fintype ι]
    (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (center k))
    (hv₀ : v₀ ∈ V(G)) (hv₀_not : v₀ ∉ Set.range center) :
    G.degree v₀ = Fintype.card ι := by
  have hmono : IsMonoSpanningTreeColoring G c :=
    isMonoSpanningTreeColoring_of_isSpanningStarAt hstar
  rw [hmono.degree_eq_sum v₀]
  have hdeg : ∀ k : ι, (colorClass G c k).degree v₀ = 1 := fun k ↦
    (hstar k).degree_of_ne hv₀ (fun h ↦ hv₀_not ⟨k, h.symm⟩)
  simp [hdeg]

/-- In `G`, each monochromatic star center `center k` has degree
`(V(G).ncard - 1) + (Fintype.card ι - 1)`. -/
theorem degree_center_of_injective_center [Finite V(G)] [Fintype ι]
    (hstar : ∀ j : ι, IsSpanningStarAt (colorClass G c j) G (center j))
    (hinj : Injective center) (k : ι) :
    G.degree (center k) = (V(G).ncard - 1) + (Fintype.card ι - 1) := by
  classical
  have hmono : IsMonoSpanningTreeColoring G c :=
    isMonoSpanningTreeColoring_of_isSpanningStarAt hstar
  rw [hmono.degree_eq_sum (center k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hk : (colorClass G c k).degree (center k) = V(G).ncard - 1 := (hstar k).degree_center
  have hother : ∑ j ∈ Finset.univ.erase k, (colorClass G c j).degree (center k) =
      Fintype.card ι - 1 := by
    have h1 : ∀ j ∈ Finset.univ.erase k, (colorClass G c j).degree (center k) = 1 := by
      intro j hj
      exact (hstar j).degree_of_ne (hstar k).center_mem
        (hinj.ne (Finset.ne_of_mem_erase hj).symm)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]
  rw [hk, hother]

/-- In any rainbow spanning star decomposition `D` of a finite multigraph with `2 ≤ V(G).ncard` and
`Fintype.card ι = V(G).ncard - 1`, the degree of every vertex `v ∈ V(G)` equals
`r_v * (V(G).ncard - 2) + (V(G).ncard - 1)`, where `r_v` is the number of stars in `D` centered at
`v`. -/
theorem degree_eq_card_filter_isSpanningStarAt [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1) (h2 : 2 ≤ V(G).ncard)
    (hD : IsRainbowSpanningStarDecomp G c D) {v : α} (hv : v ∈ V(G))
    [DecidablePred fun S : Graph α β ↦ IsSpanningStarAt S G v] :
    let Dfin := hD.isRainbowSpanningTreeDecomp.finite.toFinset
    G.degree v = (Dfin.filter fun S ↦ IsSpanningStarAt S G v).card * (V(G).ncard - 2) +
      (V(G).ncard - 1) := by
  have hDt := hD.isRainbowSpanningTreeDecomp
  let Dfin := hDt.finite.toFinset
  let Dv := Dfin.filter fun S ↦ IsSpanningStarAt S G v
  let Dnv := Dfin.filter fun S ↦ ¬ IsSpanningStarAt S G v
  have hdeg_sum := hDt.degree_eq_sum v
  have hpart := Finset.sum_filter_add_sum_filter_not Dfin (fun S ↦ IsSpanningStarAt S G v)
    (fun S ↦ S.degree v)
  have hcard_part : Dv.card + Dnv.card = Dfin.card := by
    have hs := Finset.sum_filter_add_sum_filter_not Dfin (fun S ↦ IsSpanningStarAt S G v)
      (fun _ ↦ (1 : ℕ))
    simpa [Dv, Dnv] using hs
  have hDfin_card : Dfin.card = V(G).ncard - 1 := by rw [hDt.card_toFinset, hcard]
  have hDv_sum : ∑ S ∈ Dv, S.degree v = Dv.card * (V(G).ncard - 1) := by
    have h1 : ∀ S ∈ Dv, S.degree v = V(G).ncard - 1 := fun S hS ↦
      (Finset.mem_filter.mp hS).2.degree_center
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
  have hDnv_sum : ∑ S ∈ Dnv, S.degree v = Dnv.card := by
    have h1 : ∀ S ∈ Dnv, S.degree v = 1 := by
      intro S hS
      obtain ⟨hSD, hnot⟩ := Finset.mem_filter.mp hS
      obtain ⟨r, hr⟩ := isSpanningStar_iff_exists_isSpanningStarAt.mp
        (hD.isRainbowSpanningStar_of_mem (hDt.finite.mem_toFinset.mp hSD)).isSpanningStar
      have hvr : v ≠ r := fun h ↦ hnot (h ▸ hr)
      exact hr.degree_of_ne hv hvr
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  change G.degree v = Dv.card * (V(G).ncard - 2) + (V(G).ncard - 1)
  rw [hdeg_sum, ← hpart, hDv_sum, hDnv_sum]
  have hsplit : V(G).ncard - 1 = (V(G).ncard - 2) + 1 := by omega
  rw [hsplit, Nat.mul_add, mul_one, add_assoc, add_left_cancel_iff]
  rw [← hsplit, ← hDfin_card, ← hcard_part]

/-- When `3 ≤ V(G).ncard`, no rainbow spanning star in any decomposition `D` of `(G, c)` can be
centered at the uncolored vertex `v₀ ∉ Set.range center`. -/
theorem not_isSpanningStarAt_of_notMem_range_of_mem_decomp [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1) (h3 : 3 ≤ V(G).ncard)
    (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (center k))
    (hv₀ : v₀ ∈ V(G)) (hv₀_not : v₀ ∉ Set.range center)
    (hD : IsRainbowSpanningStarDecomp G c D) (hS : S ∈ D) :
    ¬ IsSpanningStarAt S G v₀ := by
  classical
  have hDt := hD.isRainbowSpanningTreeDecomp
  have hdeg := degree_eq_card_filter_isSpanningStarAt hcard (by omega) hD hv₀
  have hdeg0 := degree_uncolored_of_injective_center hstar hv₀ hv₀_not
  rw [hdeg0, hcard] at hdeg
  have hmul : (hDt.finite.toFinset.filter fun T ↦ IsSpanningStarAt T G v₀).card *
      (V(G).ncard - 2) = 0 := by omega
  rcases Nat.mul_eq_zero.mp hmul with hzero | hsub
  · intro hSv₀
    have hmem : S ∈ hDt.finite.toFinset.filter fun T ↦ IsSpanningStarAt T G v₀ :=
      Finset.mem_filter.mpr ⟨hDt.finite.mem_toFinset.mpr hS, hSv₀⟩
    rw [Finset.card_eq_zero.mp hzero] at hmem
    exact Finset.notMem_empty S hmem
  · omega

private lemma exists_mem_decomp_isSpanningStarAt_center [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1) (h3 : 3 ≤ V(G).ncard)
    (hstar : ∀ j : ι, IsSpanningStarAt (colorClass G c j) G (center j))
    (hinj : Injective center) (hD : IsRainbowSpanningStarDecomp G c D) (k : ι) :
    ∃ S ∈ D, IsSpanningStarAt S G (center k) := by
  classical
  have hDt := hD.isRainbowSpanningTreeDecomp
  have hdeg := degree_eq_card_filter_isSpanningStarAt hcard (by omega) hD (hstar k).center_mem
  have hdegk := degree_center_of_injective_center hstar hinj k
  rw [hdegk, hcard] at hdeg
  have hpos : 0 < V(G).ncard - 2 := by omega
  have hmul : (hDt.finite.toFinset.filter fun T ↦ IsSpanningStarAt T G (center k)).card *
      (V(G).ncard - 2) = 1 * (V(G).ncard - 2) := by omega
  have hcard_one :
      (hDt.finite.toFinset.filter fun T ↦ IsSpanningStarAt T G (center k)).card = 1 :=
    Nat.eq_of_mul_eq_mul_right hpos hmul
  obtain ⟨S, hS⟩ := Finset.card_eq_one.mp hcard_one
  have hmem : S ∈ hDt.finite.toFinset.filter fun T ↦ IsSpanningStarAt T G (center k) := by
    rw [hS]; exact Finset.mem_singleton_self S
  obtain ⟨hSD, hSk⟩ := Finset.mem_filter.mp hmem
  exact ⟨S, hDt.finite.mem_toFinset.mp hSD, hSk⟩

/-- Every rainbow spanning star of `(G, c)` centered at `center k` must equal
`distinctCenterRainbowStar G c center v₀ k`. -/
theorem eq_distinctCenterRainbowStar_of_isRainbowSpanningStarAt [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hstar : ∀ j : ι, IsSpanningStarAt (colorClass G c j) G (center j))
    (hinj : Injective center) (hv₀ : v₀ ∈ V(G)) (hv₀_not : v₀ ∉ Set.range center)
    {k : ι} (hS : IsRainbowSpanningStarAt S G c (center k)) :
    S = distinctCenterRainbowStar G c center v₀ k := by
  have hRS := distinctCenterRainbowStar_isRainbowSpanningStarAt hcard hstar hinj hv₀ hv₀_not k
  have hE_sub : E(distinctCenterRainbowStar G c center v₀ k) ⊆ E(S) := by
    have hother : ∀ m : ι, m ≠ k →
        ∃ e_m ∈ E(S), c e_m = m ∧ G.IsLink e_m (center k) (center m) := by
      intro m hmk
      obtain ⟨e_m, ⟨he_m, hc_m⟩, -⟩ :=
        isRainbowSpanningTree_existsUnique_mem_edgeSet_color hcard hS.isRainbowSpanningTree m
      have hinc : (colorClass G c m).Inc e_m (center k) :=
        colorClass_inc_iff.mpr ⟨(hS.isStarAt.inc_center he_m).mono hS.isSpanningStarAt.le, hc_m⟩
      have hlink_m : (colorClass G c m).IsLink e_m (center m) (center k) :=
        ((hstar m).isStarAt.inc_iff_isLink_center (hinj.ne hmk.symm)).mp hinc
      exact ⟨e_m, he_m, hc_m, (colorClass_isLink_iff.mp hlink_m).1.symm⟩
    obtain ⟨e₀, he₀_link, -⟩ :=
      hS.isSpanningStarAt.existsUnique_isLink hv₀ (fun h ↦ hv₀_not ⟨k, h.symm⟩)
    have he₀_mem : e₀ ∈ E(S) := he₀_link.edge_mem
    have he₀_G : G.IsLink e₀ (center k) v₀ := he₀_link.mono hS.isSpanningStarAt.le
    have hc₀ : c e₀ = k := by
      by_contra hne
      obtain ⟨e_m, he_m, hc_m, hl_m⟩ := hother (c e₀) hne
      have heq : e₀ = e_m := hS.isRainbow.eq_of_mem he₀_mem he_m hc_m.symm
      rw [← heq] at hl_m
      exact hv₀_not ⟨c e₀, (he₀_G.right_unique hl_m).symm⟩
    intro e he
    rw [mem_edgeSet_distinctCenterRainbowStar_iff] at he
    rcases he.2 with ⟨hck, hlink⟩ | ⟨hck, hlink⟩
    · have hl₁ : (colorClass G c k).IsLink e (center k) v₀ :=
        colorClass_isLink_iff.mpr ⟨hlink, hck⟩
      have hl₂ : (colorClass G c k).IsLink e₀ (center k) v₀ :=
        colorClass_isLink_iff.mpr ⟨he₀_G, hc₀⟩
      rw [(hstar k).isTree.simple.eq_of_isLink hl₁ hl₂]
      exact he₀_mem
    · obtain ⟨e_m, he_m, hc_m, hl_m⟩ := hother (c e) hck
      have hl₁ : (colorClass G c (c e)).IsLink e (center k) (center (c e)) :=
        colorClass_isLink_iff.mpr ⟨hlink, rfl⟩
      have hl₂ : (colorClass G c (c e)).IsLink e_m (center k) (center (c e)) :=
        colorClass_isLink_iff.mpr ⟨hl_m, hc_m⟩
      rw [(hstar (c e)).isTree.simple.eq_of_isLink hl₁ hl₂]
      exact he_m
  have _ : Finite V(S) := by rw [hS.isSpanningStarAt.vertexSet_eq]; infer_instance
  have _ : Finite V(distinctCenterRainbowStar G c center v₀ k) := by
    rw [vertexSet_distinctCenterRainbowStar]; infer_instance
  have hS_card : E(S).ncard = V(G).ncard - 1 := by
    have hV := hS.isSpanningStarAt.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [hS.isSpanningStarAt.vertexSet_eq] at hV; omega
  have hRS_card : E(distinctCenterRainbowStar G c center v₀ k).ncard = V(G).ncard - 1 := by
    have hV := hRS.isSpanningStarAt.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [hRS.isSpanningStarAt.vertexSet_eq] at hV; omega
  have hE_eq : E(distinctCenterRainbowStar G c center v₀ k) = E(S) :=
    Set.eq_of_subset_of_ncard_le hE_sub (by rw [hS_card, hRS_card])
      hS.isSpanningStarAt.isTree.finite_edgeSet
  exact hS.isSpanningStarAt.eq_of_edgeSet_eq hRS.isSpanningStarAt hE_eq.symm

/-- Every rainbow spanning star decomposition `D` of `(G, c)` coincides with
`Set.range (distinctCenterRainbowStar G c center v₀)`. -/
theorem isRainbowSpanningStarDecomp_eq_range_distinctCenterRainbowStar [Finite V(G)] [Fintype ι]
    (hG : G.Connected) (hcard : Fintype.card ι = V(G).ncard - 1)
    (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (center k))
    (hinj : Injective center) (hv₀ : v₀ ∈ V(G)) (hv₀_not : v₀ ∉ Set.range center)
    (hD : IsRainbowSpanningStarDecomp G c D) :
    D = Set.range (distinctCenterRainbowStar G c center v₀) := by
  have hVpos : 1 ≤ V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hG.nonempty
  obtain ⟨hD_enc, hD_mem, -, hD_cov⟩ := (isRainbowSpanningStarDecomp_def G c D).mp hD
  by_cases h1 : V(G).ncard = 1
  · have hzero : Fintype.card ι = 0 := by omega
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hzero
    have hD_empty : D = ∅ := Set.encard_eq_zero.mp (by simpa [hzero] using hD_enc)
    rw [hD_empty, Set.range_eq_empty]
  · by_cases h2 : V(G).ncard = 2
    · have hone : Fintype.card ι = 1 := by omega
      have hD_one : D.encard = 1 := by simpa [hone] using hD_enc
      obtain ⟨S, hSD⟩ := Set.encard_eq_one.mp hD_one
      have hS_sub : S ≤s G :=
        (hD_mem S (by rw [hSD]; exact Set.mem_singleton S)).isSpanningTree.isSpanningSubgraph
      have hS_E : E(S) = E(G) := by
        have hcov := hD_cov
        rw [hSD, Set.biUnion_singleton] at hcov
        exact hcov
      have hSG : S = G := hS_sub.ext_of_edgeSet hS_E
      have hD₀ := distinctCenterRainbowStar_isRainbowSpanningStarDecomp hcard hstar hinj hv₀ hv₀_not
      obtain ⟨hD₀_enc, hD₀_mem, -, hD₀_cov⟩ :=
        (isRainbowSpanningStarDecomp_def G c _).mp hD₀
      have hD₀_one : (Set.range (distinctCenterRainbowStar G c center v₀)).encard = 1 := by
        simpa [hone] using hD₀_enc
      obtain ⟨S₀, hS₀⟩ := Set.encard_eq_one.mp hD₀_one
      have hS₀_sub : S₀ ≤s G :=
        (hD₀_mem S₀ (by rw [hS₀]; exact Set.mem_singleton S₀)).isSpanningTree.isSpanningSubgraph
      have hS₀_E : E(S₀) = E(G) := by
        have hcov := hD₀_cov
        rw [hS₀, Set.biUnion_singleton] at hcov
        exact hcov
      have hS₀G : S₀ = G := hS₀_sub.ext_of_edgeSet hS₀_E
      rw [hSD, hS₀, hSG, hS₀G]
    · have h3 : 3 ≤ V(G).ncard := by omega
      have hsub : Set.range (distinctCenterRainbowStar G c center v₀) ⊆ D := by
        rintro _ ⟨k, rfl⟩
        obtain ⟨S, hSD, hSk⟩ := exists_mem_decomp_isSpanningStarAt_center hcard h3 hstar hinj hD k
        have hSrb : IsRainbowSpanningStarAt S G c (center k) :=
          (isRainbowSpanningStarAt_def _ _ _ _).mpr ⟨hSk, (hD_mem S hSD).isRainbow⟩
        rwa [← eq_distinctCenterRainbowStar_of_isRainbowSpanningStarAt hcard hstar hinj hv₀ hv₀_not
          hSrb]
      have hD₀ := distinctCenterRainbowStar_isRainbowSpanningStarDecomp hcard hstar hinj hv₀ hv₀_not
      have hnc : D.ncard ≤ (Set.range (distinctCenterRainbowStar G c center v₀)).ncard := by
        rw [hD.isRainbowSpanningTreeDecomp.ncard_eq, hD₀.isRainbowSpanningTreeDecomp.ncard_eq]
      exact (Set.eq_of_subset_of_ncard_le hsub hnc hD.isRainbowSpanningTreeDecomp.finite).symm

/-- **Uniqueness for Distinct Centers**: if `G` is connected,
`Fintype.card ι = V(G).ncard - 1`, and every color class `colorClass G c k` is a spanning star of
`G` centered at `center k` with `center` injective, then there exists a unique rainbow spanning
star decomposition `D` of `(G, c)`. -/
theorem existsUnique_isRainbowSpanningStarDecomp_of_injective_center [Finite V(G)] [Fintype ι]
    (hG : G.Connected) (hcard : Fintype.card ι = V(G).ncard - 1)
    (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (center k))
    (hinj : Injective center) :
    ∃! D : Set (Graph α β), IsRainbowSpanningStarDecomp G c D := by
  obtain ⟨v₀, ⟨hv₀, hv₀_not⟩, -⟩ :=
    existsUnique_mem_vertexSet_notMem_range hG.nonempty hcard (fun k ↦ (hstar k).center_mem) hinj
  exact ⟨Set.range (distinctCenterRainbowStar G c center v₀),
    distinctCenterRainbowStar_isRainbowSpanningStarDecomp hcard hstar hinj hv₀ hv₀_not,
    fun D hD ↦ isRainbowSpanningStarDecomp_eq_range_distinctCenterRainbowStar hG hcard hstar hinj
      hv₀ hv₀_not hD⟩

/-- Under the hypotheses of `existsUnique_isRainbowSpanningStarDecomp_of_injective_center`, the
subtype `{D : Set (Graph α β) // IsRainbowSpanningStarDecomp G c D}` has cardinality `1`. -/
theorem natCard_isRainbowSpanningStarDecomp_of_injective_center [Finite V(G)] [Fintype ι]
    (hG : G.Connected) (hcard : Fintype.card ι = V(G).ncard - 1)
    (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (center k))
    (hinj : Injective center) :
    Nat.card {D : Set (Graph α β) // IsRainbowSpanningStarDecomp G c D} = 1 := by
  obtain ⟨D₀, hD₀, huniq⟩ :=
    existsUnique_isRainbowSpanningStarDecomp_of_injective_center hG hcard hstar hinj
  have : Unique {D : Set (Graph α β) // IsRainbowSpanningStarDecomp G c D} :=
    { default := ⟨D₀, hD₀⟩
      uniq := fun ⟨D, hD⟩ ↦ Subtype.ext (huniq D hD) }
  exact Nat.card_unique

/-- Existential-center formulation of
`existsUnique_isRainbowSpanningStarDecomp_of_injective_center`. -/
theorem existsUnique_isRainbowSpanningStarDecomp_of_distinct_centers [Finite V(G)] [Fintype ι]
    (hG : G.Connected) (hcard : Fintype.card ι = V(G).ncard - 1)
    (h : ∃ center : ι → α, Injective center ∧
      ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (center k)) :
    ∃! D : Set (Graph α β), IsRainbowSpanningStarDecomp G c D :=
  let ⟨_, hinj, hstar⟩ := h
  existsUnique_isRainbowSpanningStarDecomp_of_injective_center hG hcard hstar hinj

/-- Existential-center formulation of
`natCard_isRainbowSpanningStarDecomp_of_injective_center`. -/
theorem natCard_isRainbowSpanningStarDecomp_of_distinct_centers [Finite V(G)] [Fintype ι]
    (hG : G.Connected) (hcard : Fintype.card ι = V(G).ncard - 1)
    (h : ∃ center : ι → α, Injective center ∧
      ∀ k : ι, IsSpanningStarAt (colorClass G c k) G (center k)) :
    Nat.card {D : Set (Graph α β) // IsRainbowSpanningStarDecomp G c D} = 1 :=
  let ⟨_, hinj, hstar⟩ := h
  natCard_isRainbowSpanningStarDecomp_of_injective_center hG hcard hstar hinj

end DistinctCenterUniqueness

end Papers.arxiv_2310_19242
