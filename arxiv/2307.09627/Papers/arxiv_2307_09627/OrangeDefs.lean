module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maritza Sirvent, Tatyana Sorokina, Nelly
   Villamizar, Beihui Yuan, "Multivariate polynomial splines on generalized oranges",
   arXiv:2307.09627, https://arxiv.org/abs/2307.09627v1, DOI:
   https://doi.org/10.1016/j.jat.2024.106016. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.Analysis.Convex.SimplicialComplex.Map
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Generalized Oranges, Coordinate Projections, and Medial Alignment

This module formalizes Section 1 and the coordinate setup of Section 2 of Maritza Sirvent,
Tatyana Sorokina, Nelly
Villamizar, and Beihui Yuan, *Multivariate polynomial splines on generalized oranges*
(`arXiv:2307.09627v1`), proved under standard Lean axioms.

We define closed stars (`IsClosedStarOf`) and `(k, i)`-oranges (`IsOrange`) on
`Geometry.SimplicialComplex ℝ E`, establish uniqueness and closed-star properties of
`IsOrange.medialSimplex`, formalize the extremal cases `i = 0` (`ofSimplex`, `isOrange_zero_iff`)
and `i = k` (`IsOrange.exists_medialSimplex_eq_singleton`), prove affine covariance
(`isOrange_map_iff`, `IsOrange.map_affineEquiv`), construct `orangeProj`, `medialProj`, and
`orangeSplitEquiv`, prove `image_orangeProj_convexJoin`, and characterize medial alignment
(`IsMedialAligned`, `IsOrange.exists_affineEquiv_isMedialAligned`).

## Main declarations

- `Papers.arxiv_2307_09627.IsClosedStarOf`, `Papers.arxiv_2307_09627.IsOrange`,
  `Papers.arxiv_2307_09627.IsOrange.medialSimplex`: closed stars, `(k, i)`-oranges, and the
  unique medial `(k - i)`-simplex.
- `Papers.arxiv_2307_09627.ofSimplex`, `Papers.arxiv_2307_09627.isOrange_zero_iff`,
  `Papers.arxiv_2307_09627.IsOrange.exists_medialSimplex_eq_singleton`: extremal cases `i = 0, k`.
- `Papers.arxiv_2307_09627.orangeProj`, `Papers.arxiv_2307_09627.medialProj`,
  `Papers.arxiv_2307_09627.orangeSplitEquiv`,
  `Papers.arxiv_2307_09627.image_orangeProj_convexJoin`: coordinate projections, product
  splitting, and `convexJoin` covariance.
- `Papers.arxiv_2307_09627.IsMedialAligned`,
  `Papers.arxiv_2307_09627.IsOrange.exists_affineEquiv_isMedialAligned`: medial coordinate
  alignment and affine normalization.

## Source correspondence

- `\label{def:orange}` (`arXiv:2307.09627v1`, Definition 1.1 & remarks) — `IsClosedStarOf`,
  `IsOrange`, `IsOrange.medialSimplex`, `IsOrange.isClosedStarOf_medialSimplex`, `ofSimplex`,
  `isOrange_zero_iff`, `IsOrange.exists_medialSimplex_eq_singleton`, `isOrange_map_iff`
- `\label{eq:projection}` (`arXiv:2307.09627v1`, Eq. (2)) — `orangeProj`, `medialProj`,
  `orangeSplitEquiv`, `IsMedialAligned`, `IsOrange.exists_affineEquiv_isMedialAligned`
- `\label{convex}` (`arXiv:2307.09627v1`, Eq. (4)) — `image_orangeProj_convexJoin`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09627

open Finset Set Geometry Geometry.SimplicialComplex

/-! ### Closed stars and generalized oranges -/

section VectorSpace

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A geometric simplicial complex `Δ` is the closed star of a simplex `τ` if `τ` is a face of `Δ`
and every face of `Δ` is contained together with `τ` in some common face of `Δ`. -/
def IsClosedStarOf (Δ : SimplicialComplex ℝ E) (τ : Finset E) : Prop :=
  τ ∈ Δ.faces ∧ ∀ ρ ∈ Δ.faces, ∃ σ ∈ Δ.faces, τ ⊆ σ ∧ ρ ⊆ σ

theorem isClosedStarOf_def (Δ : SimplicialComplex ℝ E) (τ : Finset E) :
    IsClosedStarOf Δ τ = (τ ∈ Δ.faces ∧ ∀ ρ ∈ Δ.faces, ∃ σ ∈ Δ.faces, τ ⊆ σ ∧ ρ ⊆ σ) := by rfl

theorem isClosedStarOf_iff {Δ : SimplicialComplex ℝ E} {τ : Finset E} :
    IsClosedStarOf Δ τ ↔ τ ∈ Δ.faces ∧ ∀ ρ ∈ Δ.faces, ∃ σ ∈ Δ.faces, τ ⊆ σ ∧ ρ ⊆ σ := by rfl

/-- In a closed star of `τ`, `τ` itself is a face. -/
theorem IsClosedStarOf.mem_faces {Δ : SimplicialComplex ℝ E} {τ : Finset E}
    (h : IsClosedStarOf Δ τ) : τ ∈ Δ.faces := h.1

/-- Every face of a closed star of `τ` lies in a common face with `τ`. -/
theorem IsClosedStarOf.exists_superset {Δ : SimplicialComplex ℝ E} {τ ρ : Finset E}
    (h : IsClosedStarOf Δ τ) (hρ : ρ ∈ Δ.faces) : ∃ σ ∈ Δ.faces, τ ⊆ σ ∧ ρ ⊆ σ := h.2 ρ hρ

/-- `Δ` is the closed star of `τ` if and only if `τ` is a face of `Δ` and the abstract closed star
of `τ` in `Δ` equals the underlying abstract simplicial complex of `Δ`. -/
theorem isClosedStarOf_iff_closedStar_eq [DecidableEq E] {Δ : SimplicialComplex ℝ E}
    {τ : Finset E} :
    IsClosedStarOf Δ τ ↔
      τ ∈ Δ.faces ∧
        PreAbstractSimplicialComplex.closedStar Δ.toPreAbstractSimplicialComplex τ =
          Δ.toPreAbstractSimplicialComplex := by
  refine ⟨fun ⟨hτ, hsup⟩ ↦ ⟨hτ, le_antisymm PreAbstractSimplicialComplex.closedStar_le ?_⟩,
    fun ⟨hτ, heq⟩ ↦ ⟨hτ, fun ρ hρ ↦ ?_⟩⟩
  · intro ρ hρ
    obtain ⟨σ, hσ, hτσ, hρσ⟩ := hsup ρ hρ
    exact PreAbstractSimplicialComplex.mem_closedStar_nonempty.mpr ⟨Δ.nonempty_of_mem_faces hρ,
      Δ.down_closed hσ (Finset.union_subset hρσ hτσ)
        ((Δ.nonempty_of_mem_faces hρ).mono subset_union_left)⟩
  · have hρ' : ρ ∈ PreAbstractSimplicialComplex.closedStar Δ.toPreAbstractSimplicialComplex τ := by
      rw [heq]; exact hρ
    exact ⟨ρ ∪ τ, (PreAbstractSimplicialComplex.mem_closedStar.mp hρ').2,
      subset_union_right, subset_union_left⟩

/-- For a face `τ ∈ Δ.faces`, `IsClosedStarOf Δ τ` holds if and only if the abstract closed star
of `τ` equals `Δ.toPreAbstractSimplicialComplex`. -/
theorem isClosedStarOf_iff_closedStar_eq_of_mem [DecidableEq E] {Δ : SimplicialComplex ℝ E}
    {τ : Finset E} (hτ : τ ∈ Δ.faces) :
    IsClosedStarOf Δ τ ↔
      PreAbstractSimplicialComplex.closedStar Δ.toPreAbstractSimplicialComplex τ =
        Δ.toPreAbstractSimplicialComplex := by
  rw [isClosedStarOf_iff_closedStar_eq, and_iff_right hτ]

/-- A `(k, i)`-orange is a finite, pure `k`-dimensional geometric simplicial complex with `i ≤ k`
and a unique `(k - i)`-dimensional face contained in every facet. -/
def IsOrange (O : SimplicialComplex ℝ E) (k i : ℕ) : Prop :=
  i ≤ k ∧ O.faces.Finite ∧ O.toPreAbstractSimplicialComplex.IsPure k ∧
    ∃! τ : Finset E, τ ∈ O.faces ∧ τ.card = k - i + 1 ∧ ∀ σ ∈ O.facets, τ ⊆ σ

theorem isOrange_def (O : SimplicialComplex ℝ E) (k i : ℕ) :
    IsOrange O k i =
      (i ≤ k ∧ O.faces.Finite ∧ O.toPreAbstractSimplicialComplex.IsPure k ∧
        ∃! τ : Finset E, τ ∈ O.faces ∧ τ.card = k - i + 1 ∧ ∀ σ ∈ O.facets, τ ⊆ σ) := by rfl

theorem isOrange_iff {O : SimplicialComplex ℝ E} {k i : ℕ} :
    IsOrange O k i ↔
      i ≤ k ∧ O.faces.Finite ∧ O.toPreAbstractSimplicialComplex.IsPure k ∧
        ∃! τ : Finset E, τ ∈ O.faces ∧ τ.card = k - i + 1 ∧ ∀ σ ∈ O.facets, τ ⊆ σ := by rfl

namespace IsOrange

variable {O : SimplicialComplex ℝ E} {k i : ℕ}

/-- In a `(k, i)`-orange, `i ≤ k`. -/
theorem le (hO : IsOrange O k i) : i ≤ k := hO.1

/-- A `(k, i)`-orange has finitely many faces. -/
theorem faces_finite (hO : IsOrange O k i) : O.faces.Finite := hO.2.1

/-- A `(k, i)`-orange has finitely many facets. -/
theorem facets_finite (hO : IsOrange O k i) : O.facets.Finite :=
  hO.faces_finite.subset O.facets_subset

/-- A `(k, i)`-orange is pure of dimension `k`. -/
theorem isPure (hO : IsOrange O k i) : O.toPreAbstractSimplicialComplex.IsPure k := hO.2.2.1

private theorem existsUnique_medial (hO : IsOrange O k i) :
    ∃! τ : Finset E, τ ∈ O.faces ∧ τ.card = k - i + 1 ∧ ∀ σ ∈ O.facets, τ ⊆ σ :=
  (isOrange_iff.mp hO).2.2.2

/-- The unique medial `(k - i)`-simplex contained in every facet of a `(k, i)`-orange. -/
noncomputable def medialSimplex (hO : IsOrange O k i) : Finset E := hO.existsUnique_medial.choose

theorem medialSimplex_def (hO : IsOrange O k i) :
    hO.medialSimplex = (isOrange_iff.mp hO).2.2.2.choose := by rfl

@[simp] theorem medialSimplex_mem_faces (hO : IsOrange O k i) : hO.medialSimplex ∈ O.faces :=
  hO.existsUnique_medial.choose_spec.1.1

@[simp, grind =]
theorem card_medialSimplex (hO : IsOrange O k i) : hO.medialSimplex.card = k - i + 1 :=
  hO.existsUnique_medial.choose_spec.1.2.1

/-- The medial simplex of a `(k, i)`-orange is nonempty. -/
theorem medialSimplex_nonempty (hO : IsOrange O k i) : hO.medialSimplex.Nonempty :=
  O.nonempty_of_mem_faces hO.medialSimplex_mem_faces

/-- Every facet of a `(k, i)`-orange contains its medial simplex. -/
theorem medialSimplex_subset_of_mem_facets (hO : IsOrange O k i) {σ : Finset E}
    (hσ : σ ∈ O.facets) : hO.medialSimplex ⊆ σ := hO.existsUnique_medial.choose_spec.1.2.2 σ hσ

/-- Any `(k - i)`-dimensional face contained in all facets of `O` equals `hO.medialSimplex`. -/
theorem eq_medialSimplex_of_subset_facets (hO : IsOrange O k i) {τ : Finset E}
    (hτ : τ ∈ O.faces) (hcard : τ.card = k - i + 1) (hsub : ∀ σ ∈ O.facets, τ ⊆ σ) :
    τ = hO.medialSimplex := hO.existsUnique_medial.choose_spec.2 τ ⟨hτ, hcard, hsub⟩

/-- In a `(k, i)`-orange, the facets are precisely the faces of cardinality `k + 1`. -/
theorem mem_facets_iff_card_eq (hO : IsOrange O k i) {σ : Finset E} :
    σ ∈ O.facets ↔ σ ∈ O.faces ∧ σ.card = k + 1 := by
  rw [mem_facets]
  refine ⟨fun ⟨hσ, hmax⟩ ↦ ⟨hσ, ?_⟩, fun ⟨hσ, hcard⟩ ↦ ⟨hσ, fun t ht hst ↦
    Finset.eq_of_subset_of_card_le hst ((hO.isPure.card_le ht).trans_eq hcard.symm)⟩⟩
  obtain ⟨τ, hτ, hστ, hcard⟩ := hO.isPure.exists_coface hσ
  exact hmax τ hτ hστ ▸ hcard

/-- Every facet of a `(k, i)`-orange has `k + 1` vertices. -/
theorem card_eq_of_mem_facets (hO : IsOrange O k i) {σ : Finset E} (hσ : σ ∈ O.facets) :
    σ.card = k + 1 := (hO.mem_facets_iff_card_eq.mp hσ).2

/-- Every face of a `(k, i)`-orange is contained in a facet. -/
theorem exists_facet_superset (hO : IsOrange O k i) {ρ : Finset E} (hρ : ρ ∈ O.faces) :
    ∃ σ ∈ O.facets, ρ ⊆ σ :=
  let ⟨σ, hσ, hρσ, hcard⟩ := hO.isPure.exists_coface hρ
  ⟨σ, hO.mem_facets_iff_card_eq.mpr ⟨hσ, hcard⟩, hρσ⟩

/-- A `(k, i)`-orange has at least one facet. -/
theorem facets_nonempty (hO : IsOrange O k i) : O.facets.Nonempty :=
  let ⟨σ, hσ, _⟩ := hO.exists_facet_superset hO.medialSimplex_mem_faces; ⟨σ, hσ⟩

/-- Every `(k, i)`-orange is the closed star of its medial simplex. -/
theorem isClosedStarOf_medialSimplex (hO : IsOrange O k i) :
    IsClosedStarOf O hO.medialSimplex :=
  ⟨hO.medialSimplex_mem_faces, fun _ hρ ↦
    let ⟨σ, hσ, hρσ⟩ := hO.exists_facet_superset hρ
    ⟨σ, O.facets_subset hσ, hO.medialSimplex_subset_of_mem_facets hσ, hρσ⟩⟩

/-- Taking the union of any face of an orange with its medial simplex produces a face. -/
theorem union_medialSimplex_mem_faces [DecidableEq E] (hO : IsOrange O k i) {ρ : Finset E}
    (hρ : ρ ∈ O.faces) : ρ ∪ hO.medialSimplex ∈ O.faces :=
  let ⟨_σ, hσ, hτσ, hρσ⟩ := hO.isClosedStarOf_medialSimplex.exists_superset hρ
  O.down_closed hσ (Finset.union_subset hρσ hτσ)
    ((O.nonempty_of_mem_faces hρ).mono subset_union_left)

/-- The vector span of the medial simplex of a `(k, i)`-orange has dimension `k - i`. -/
theorem finrank_vectorSpan_medialSimplex (hO : IsOrange O k i) :
    Module.finrank ℝ (vectorSpan ℝ (hO.medialSimplex : Set E)) = k - i := by
  have hcard : Fintype.card hO.medialSimplex = (k - i) + 1 := by
    rw [Fintype.card_coe, hO.card_medialSimplex]
  rw [← Subtype.range_coe (s := (hO.medialSimplex : Set E))]
  exact (affineIndependent_iff_finrank_vectorSpan_eq ℝ ((↑) : hO.medialSimplex → E) hcard).mp
    (O.indep hO.medialSimplex_mem_faces)

/-- For `0 < i`, any `(k, i)`-orange has at least two distinct facets. -/
theorem two_le_ncard_facets_of_pos (hO : IsOrange O k i) (hi : 0 < i) :
    2 ≤ O.facets.ncard := by
  classical
  by_contra hlt
  obtain ⟨σ₀, hσ₀⟩ := hO.facets_nonempty
  have hsub : O.facets.Subsingleton :=
    (Set.ncard_le_one_iff_eq hO.facets_finite).mp (by omega)
      |>.elim (fun hemp ↦ (Set.notMem_empty σ₀ (hemp ▸ hσ₀)).elim)
        fun ⟨a, ha⟩ ↦ ha ▸ Set.subsingleton_singleton
  have hτ_sub : hO.medialSimplex ⊆ σ₀ := hO.medialSimplex_subset_of_mem_facets hσ₀
  obtain ⟨p, hpσ₀, hpτ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨hτ_sub, fun heq ↦ by
      have hm := hO.card_medialSimplex; have := hO.le
      rw [heq, hO.card_eq_of_mem_facets hσ₀] at hm; omega⟩)
  obtain ⟨z₀, hz₀⟩ := hO.medialSimplex_nonempty
  set τ' : Finset E := insert p (hO.medialSimplex.erase z₀)
  have hτ'_sub : τ' ⊆ σ₀ :=
    Finset.insert_subset_iff.mpr ⟨hpσ₀, (Finset.erase_subset z₀ _).trans hτ_sub⟩
  have hτ'_card : τ'.card = k - i + 1 := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hpτ (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hz₀, hO.card_medialSimplex]; omega
  have hτ'_eq : τ' = hO.medialSimplex := hO.eq_medialSimplex_of_subset_facets
    (O.down_closed (O.facets_subset hσ₀) hτ'_sub (Finset.insert_nonempty _ _))
    hτ'_card fun σ hσ ↦ (hsub hσ hσ₀) ▸ hτ'_sub
  exact hpτ (hτ'_eq ▸ Finset.mem_insert_self p _)

/-- In the extremal case `i = 0`, the medial simplex is the unique facet of the orange. -/
theorem facets_eq_singleton_of_zero (hO : IsOrange O k 0) :
    O.facets = {hO.medialSimplex} := by
  ext σ; simp only [Set.mem_singleton_iff]
  refine ⟨fun hσ ↦ (Finset.eq_of_subset_of_card_le (hO.medialSimplex_subset_of_mem_facets hσ)
    (by rw [hO.card_eq_of_mem_facets hσ, hO.card_medialSimplex]; omega)).symm, fun h ↦ ?_⟩
  rw [h, hO.mem_facets_iff_card_eq]; exact ⟨hO.medialSimplex_mem_faces, by simp⟩

/-- In the extremal case `i = 0`, the faces of the orange are precisely the nonempty subsets of
its medial simplex. -/
theorem faces_eq_of_zero (hO : IsOrange O k 0) :
    O.faces = {s | s.Nonempty ∧ s ⊆ hO.medialSimplex} := by
  ext s; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hs ↦ ⟨O.nonempty_of_mem_faces hs, ?_⟩,
    fun ⟨hne, hsub⟩ ↦ O.down_closed hO.medialSimplex_mem_faces hsub hne⟩
  obtain ⟨σ, hσ, hsσ⟩ := hO.exists_facet_superset hs
  rw [hO.facets_eq_singleton_of_zero, Set.mem_singleton_iff] at hσ; exact hσ ▸ hsσ

/-- In the extremal case `i = k`, the medial simplex is a singleton `{v₀}` and the orange is the
closed star of `{v₀}`. -/
theorem exists_medialSimplex_eq_singleton (hO : IsOrange O k k) :
    ∃ v₀ : E, hO.medialSimplex = {v₀} ∧ IsClosedStarOf O {v₀} := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp
    (by have := hO.card_medialSimplex; omega : hO.medialSimplex.card = 1)
  exact ⟨v₀, hv₀, hv₀ ▸ hO.isClosedStarOf_medialSimplex⟩

end IsOrange

/-- A geometric simplicial complex is a `(k, 0)`-orange if and only if its faces are the nonempty
subsets of a single `(k + 1)`-vertex simplex. -/
theorem isOrange_zero_iff {O : SimplicialComplex ℝ E} {k : ℕ} :
    IsOrange O k 0 ↔ ∃ τ : Finset E, τ.card = k + 1 ∧ O.faces = {s | s.Nonempty ∧ s ⊆ τ} := by
  refine ⟨fun hO ↦ ⟨hO.medialSimplex, by simp, hO.faces_eq_of_zero⟩, fun ⟨τ, hcard, hfaces⟩ ↦ ?_⟩
  classical
  have hτ_mem : τ ∈ O.faces := by
    rw [hfaces]; exact ⟨Finset.card_pos.mp (by omega), Finset.Subset.rfl⟩
  have hfin : O.faces.Finite :=
    hfaces ▸ τ.powerset.finite_toSet.subset fun _ hs ↦ Finset.mem_powerset.mpr hs.2
  have hpure : O.toPreAbstractSimplicialComplex.IsPure k :=
    PreAbstractSimplicialComplex.isPure_iff.mpr fun s hs ↦ by
      have hs' : s ∈ O.faces := hs; rw [hfaces] at hs'; exact ⟨τ, hτ_mem, hs'.2, hcard⟩
  have hfacets : ∀ σ ∈ O.facets, τ ⊆ σ := fun σ hσ ↦ by
    obtain ⟨hσ_mem, hσ_max⟩ := mem_facets.mp hσ
    rw [hfaces] at hσ_mem; exact (hσ_max τ hτ_mem hσ_mem.2).ge
  refine ⟨Nat.zero_le k, hfin, hpure, ⟨τ, ⟨hτ_mem, by omega, hfacets⟩, fun τ' ⟨hm, _hc, _⟩ ↦ ?_⟩⟩
  rw [hfaces] at hm; exact Finset.eq_of_subset_of_card_le hm.2 (by omega)

/-- The geometric simplicial complex consisting of all nonempty subsets of an affinely independent
finite vertex set `τ`. -/
def ofSimplex (τ : Finset E) (hτ : AffineIndependent ℝ ((↑) : τ → E)) :
    SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ s ⊆ τ}
  isRelLowerSet_faces := fun {_} ⟨hne, hsub⟩ ↦ ⟨hne, fun {_} hts ht ↦ ⟨ht, hts.trans hsub⟩⟩
  indep := fun {_} ⟨_, hsub⟩ ↦ hτ.mono (Finset.coe_subset.mpr hsub)
  inter_subset_convexHull := fun {s t : Finset E} ⟨_, hs⟩ ⟨_, ht⟩ x ⟨hxs, hxt⟩ ↦ by
    classical
    obtain ⟨ws, hws₀, hws₁, rfl⟩ := Finset.mem_convexHull'.mp hxs
    obtain ⟨wt, _, hwt₁, h_eq⟩ := Finset.mem_convexHull'.mp hxt
    set ws' : τ → ℝ := fun z ↦ if (z : E) ∈ s then ws z else 0
    set wt' : τ → ℝ := fun z ↦ if (z : E) ∈ t then wt z else 0
    have hws'_sum : ∑ z : τ, ws' z = 1 := by
      rw [Finset.sum_coe_sort τ (fun z ↦ if z ∈ s then ws z else 0),
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr hs, hws₁]
    have hwt'_sum : ∑ z : τ, wt' z = 1 := by
      rw [Finset.sum_coe_sort τ (fun z ↦ if z ∈ t then wt z else 0),
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht, hwt₁]
    have hcomb : ∑ z : τ, ws' z • (z : E) = ∑ z : τ, wt' z • (z : E) := by
      rw [Finset.sum_coe_sort τ (fun z ↦ (if z ∈ s then ws z else 0) • z),
        Finset.sum_coe_sort τ (fun z ↦ (if z ∈ t then wt z else 0) • z)]
      simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hs,
        Finset.inter_eq_right.mpr ht, h_eq]
    have heq_w : ws' = wt' := funext fun z ↦ sub_eq_zero.mp <|
      affineIndependent_iff.mp hτ Finset.univ (fun u ↦ ws' u - wt' u)
        (by rw [Finset.sum_sub_distrib, hws'_sum, hwt'_sum, sub_self])
        (by simp only [sub_smul, Finset.sum_sub_distrib, hcomb, sub_self]) z (Finset.mem_univ z)
    have hsupp : ∀ y ∈ s, y ∉ t → ws y = 0 := fun y hys hyt ↦ by
      simpa [ws', wt', hys, hyt] using congrFun heq_w ⟨y, hs hys⟩
    rw [← Finset.coe_inter, Finset.mem_convexHull']
    refine ⟨ws, fun y hy ↦ hws₀ y (Finset.mem_of_mem_inter_left hy),
      hws₁ ▸ Finset.sum_subset Finset.inter_subset_left fun y hys h ↦
        hsupp y hys (fun hyt ↦ h (Finset.mem_inter.mpr ⟨hys, hyt⟩)),
      Finset.sum_subset Finset.inter_subset_left fun y hys h ↦ by
        rw [hsupp y hys (fun hyt ↦ h (Finset.mem_inter.mpr ⟨hys, hyt⟩)), zero_smul]⟩

theorem faces_ofSimplex (τ : Finset E) (hτ : AffineIndependent ℝ ((↑) : τ → E)) :
    (ofSimplex τ hτ).faces = {s | s.Nonempty ∧ s ⊆ τ} := by rfl

@[simp]
theorem mem_ofSimplex_faces_iff {τ : Finset E} {hτ : AffineIndependent ℝ ((↑) : τ → E)}
    {s : Finset E} : s ∈ (ofSimplex τ hτ).faces ↔ s.Nonempty ∧ s ⊆ τ := by
  rw [faces_ofSimplex, Set.mem_ofPred_eq]

/-- Every affinely independent `(k + 1)`-element vertex set spans a `(k, 0)`-orange. -/
theorem isOrange_zero_ofSimplex {τ : Finset E} (hτ : AffineIndependent ℝ ((↑) : τ → E))
    {k : ℕ} (hcard : τ.card = k + 1) : IsOrange (ofSimplex τ hτ) k 0 :=
  isOrange_zero_iff.mpr ⟨τ, hcard, faces_ofSimplex τ hτ⟩

/-! ### Transport of oranges along simplexwise affine injections and equivalences -/

section MapOrange

variable {K : SimplicialComplex ℝ E} {f : E → F} {hf : InjOn f K.space}
  {haff : ∀ s ∈ K.faces, ∃ g : E →ᵃ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E))}

/-- Simplexwise affine injections preserve and reflect the `(k, i)`-orange structure. -/
@[simp, grind =]
theorem isOrange_map_iff {k i : ℕ} :
    IsOrange (K.map f hf haff) k i ↔ IsOrange K k i := by
  classical
  have hinj_face : ∀ {s : Finset E}, s ∈ K.faces → InjOn f (s : Set E) :=
    fun hs ↦ hf.mono (K.subset_space hs)
  have himg_eq : ∀ {s t : Finset E}, s ∈ K.faces → t ∈ K.faces →
      (s.image f = t.image f ↔ s = t) := fun hs ht ↦ by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image,
      hf.image_eq_image_iff (K.subset_space hs) (K.subset_space ht), Finset.coe_inj]
  have himg_sub : ∀ {s t : Finset E}, s ∈ K.faces → t ∈ K.faces →
      (s.image f ⊆ t.image f ↔ s ⊆ t) := fun hs ht ↦ by
    refine ⟨fun h x hx ↦ ?_, Finset.image_subset_image⟩
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem f hx))
    rwa [hf (K.subset_space hs hx) (K.subset_space ht hy) hyx.symm]
  have hfacets_map : ∀ {s : Finset E}, s ∈ K.faces →
      (s.image f ∈ (K.map f hf haff).facets ↔ s ∈ K.facets) := fun hs ↦ by
    simp only [mem_facets, image_mem_map_faces hs, true_and, hs]
    refine ⟨fun hmax t ht hst ↦ (himg_eq hs ht).mp
      (hmax (t.image f) (image_mem_map_faces ht) (Finset.image_subset_image hst)),
      fun hmax t' ht' hst' ↦ ?_⟩
    obtain ⟨t, ht, hft⟩ := mem_map_faces.mp ht'
    have ht_eq : t.image f = t' := by rw [← Finset.coe_inj, Finset.coe_image, hft]
    rw [← ht_eq] at hst' ⊢; rw [hmax t ht ((himg_sub hs ht).mp hst')]
  refine ⟨fun ⟨hik, hfin, hpure, huniq⟩ ↦ ?_, fun ⟨hik, hfin, hpure, huniq⟩ ↦ ?_⟩
  · have hKfin : K.faces.Finite :=
      Set.Finite.of_finite_image
        (hfin.subset (by rintro _ ⟨s, hs, rfl⟩; exact image_mem_map_faces hs))
        (fun s₁ hs₁ s₂ hs₂ heq ↦ (himg_eq hs₁ hs₂).mp heq)
    have hKpure : K.toPreAbstractSimplicialComplex.IsPure k :=
      PreAbstractSimplicialComplex.isPure_iff.mpr fun s hs ↦ by
        obtain ⟨ω, hω, hsω, hcard⟩ := hpure.exists_coface (image_mem_map_faces hs)
        obtain ⟨t, ht, hft⟩ := mem_map_faces.mp hω
        have ht_eq : t.image f = ω := by rw [← Finset.coe_inj, Finset.coe_image, hft]
        rw [← ht_eq] at hsω hcard
        exact ⟨t, ht, (himg_sub hs ht).mp hsω,
          by rwa [Finset.card_image_of_injOn (hinj_face ht)] at hcard⟩
    obtain ⟨ω₀, ⟨hω₀_mem, hω₀_card, hω₀_sub⟩, hω₀_uniq⟩ := huniq
    obtain ⟨τ₀, hτ₀_mem, hfτ₀⟩ := mem_map_faces.mp hω₀_mem
    have hτ₀_eq : τ₀.image f = ω₀ := by rw [← Finset.coe_inj, Finset.coe_image, hfτ₀]
    have hτ₀_card : τ₀.card = k - i + 1 := by
      rwa [← hτ₀_eq, Finset.card_image_of_injOn (hinj_face hτ₀_mem)] at hω₀_card
    refine ⟨hik, hKfin, hKpure, ⟨τ₀, ⟨hτ₀_mem, hτ₀_card, fun σ hσ ↦ ?_⟩,
      fun τ' ⟨hτ', hc', hs'⟩ ↦ ?_⟩⟩
    · exact (himg_sub hτ₀_mem (K.facets_subset hσ)).mp
        (hτ₀_eq.symm ▸ hω₀_sub (σ.image f) ((hfacets_map (K.facets_subset hσ)).mpr hσ))
    · refine (himg_eq hτ' hτ₀_mem).mp (hτ₀_eq.symm ▸ hω₀_uniq (τ'.image f) ⟨image_mem_map_faces hτ',
        by rwa [Finset.card_image_of_injOn (hinj_face hτ')], fun ω hω ↦ ?_⟩)
      obtain ⟨σ, hσ_mem, hfσ⟩ := mem_map_faces.mp ((K.map f hf haff).facets_subset hω)
      have hσ_eq : σ.image f = ω := by rw [← Finset.coe_inj, Finset.coe_image, hfσ]
      rw [← hσ_eq] at hω ⊢
      exact Finset.image_subset_image (hs' σ ((hfacets_map hσ_mem).mp hω))
  · have hMfin : (K.map f hf haff).faces.Finite := finite_faces_map hfin
    have hMpure : (K.map f hf haff).toPreAbstractSimplicialComplex.IsPure k :=
      PreAbstractSimplicialComplex.isPure_iff.mpr fun ω hω ↦ by
        obtain ⟨s, hs, hfs⟩ := mem_map_faces.mp hω
        have hs_eq : s.image f = ω := by rw [← Finset.coe_inj, Finset.coe_image, hfs]
        obtain ⟨t, ht, hst, hcard⟩ := hpure.exists_coface hs
        exact ⟨t.image f, image_mem_map_faces ht, hs_eq ▸ Finset.image_subset_image hst,
          by rwa [Finset.card_image_of_injOn (hinj_face ht)]⟩
    obtain ⟨τ₀, ⟨hτ₀_mem, hτ₀_card, hτ₀_sub⟩, hτ₀_uniq⟩ := huniq
    refine ⟨hik, hMfin, hMpure, ⟨τ₀.image f, ⟨image_mem_map_faces hτ₀_mem,
      by rwa [Finset.card_image_of_injOn (hinj_face hτ₀_mem)], fun ω hω ↦ ?_⟩,
      fun ω' ⟨hω', hc', hs'⟩ ↦ ?_⟩⟩
    · obtain ⟨σ, hσ_mem, hfσ⟩ := mem_map_faces.mp ((K.map f hf haff).facets_subset hω)
      have hσ_eq : σ.image f = ω := by rw [← Finset.coe_inj, Finset.coe_image, hfσ]
      rw [← hσ_eq] at hω ⊢
      exact Finset.image_subset_image (hτ₀_sub σ ((hfacets_map hσ_mem).mp hω))
    · obtain ⟨τ', hτ'_mem, hfτ'⟩ := mem_map_faces.mp hω'
      have hτ'_eq : τ'.image f = ω' := by rw [← Finset.coe_inj, Finset.coe_image, hfτ']
      rw [← hτ'_eq] at hc' hs' ⊢
      rw [Finset.card_image_of_injOn (hinj_face hτ'_mem)] at hc'
      congr 1
      exact hτ₀_uniq τ' ⟨hτ'_mem, hc', fun σ hσ ↦ (himg_sub hτ'_mem (K.facets_subset hσ)).mp
        (hs' (σ.image f) ((hfacets_map (K.facets_subset hσ)).mpr hσ))⟩

/-- Transporting an orange along `K.map` carries its medial simplex to the image of the original
medial simplex. -/
theorem coe_medialSimplex_map {k i : ℕ} (hK : IsOrange K k i) :
    (((isOrange_map_iff (f := f) (hf := hf) (haff := haff)).mpr hK).medialSimplex : Set F) =
      f '' (hK.medialSimplex : Set E) := by
  classical
  set hK' := (isOrange_map_iff (f := f) (hf := hf) (haff := haff)).mpr hK
  have hmem : hK.medialSimplex.image f ∈ (K.map f hf haff).faces :=
    image_mem_map_faces hK.medialSimplex_mem_faces
  have hcard : (hK.medialSimplex.image f).card = k - i + 1 := by
    rw [Finset.card_image_of_injOn (hf.mono (K.subset_space hK.medialSimplex_mem_faces)),
      hK.card_medialSimplex]
  have hsub : ∀ ω ∈ (K.map f hf haff).facets, hK.medialSimplex.image f ⊆ ω := fun ω hω ↦ by
    obtain ⟨σ, hσ_mem, hfσ⟩ := mem_map_faces.mp ((K.map f hf haff).facets_subset hω)
    have hσ_eq : σ.image f = ω := by rw [← Finset.coe_inj, Finset.coe_image, hfσ]
    have hσ_card : σ.card = k + 1 := by
      have hω_card := hK'.card_eq_of_mem_facets hω
      rwa [← hσ_eq, Finset.card_image_of_injOn (hf.mono (K.subset_space hσ_mem))] at hω_card
    rw [← hσ_eq]
    exact Finset.image_subset_image
      (hK.medialSimplex_subset_of_mem_facets (hK.mem_facets_iff_card_eq.mpr ⟨hσ_mem, hσ_card⟩))
  rw [← hK'.eq_medialSimplex_of_subset_facets hmem hcard hsub, Finset.coe_image]

/-- Transport of an `IsOrange` proof along a global affine equivalence `Φ : E ≃ᵃ[ℝ] F`. -/
theorem IsOrange.map_affineEquiv {k i : ℕ} (hK : IsOrange K k i) (Φ : E ≃ᵃ[ℝ] F) :
    IsOrange (K.map Φ Φ.injective.injOn (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)) k i :=
  isOrange_map_iff.mpr hK

/-- Set-level covariance of `medialSimplex` under an affine equivalence `Φ : E ≃ᵃ[ℝ] F`. -/
theorem IsOrange.coe_medialSimplex_map_affineEquiv {k i : ℕ} (hK : IsOrange K k i)
    (Φ : E ≃ᵃ[ℝ] F) :
    ((hK.map_affineEquiv Φ).medialSimplex : Set F) = Φ '' (hK.medialSimplex : Set E) :=
  coe_medialSimplex_map hK

/-- Finset-level covariance of `medialSimplex` under an affine equivalence `Φ : E ≃ᵃ[ℝ] F`. -/
@[simp]
theorem IsOrange.medialSimplex_map_affineEquiv [DecidableEq F] {k i : ℕ} (hK : IsOrange K k i)
    (Φ : E ≃ᵃ[ℝ] F) :
    (hK.map_affineEquiv Φ).medialSimplex = hK.medialSimplex.image Φ := by
  rw [← Finset.coe_inj, hK.coe_medialSimplex_map_affineEquiv Φ, Finset.coe_image]

end MapOrange

end VectorSpace

/-! ### Coordinate projections, splitting, and medial alignment in `EuclideanSpace ℝ (Fin k)` -/

section Coordinates

private def orangeProjLM {k i : ℕ} (hik : i ≤ k) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin i) where
  toFun x := WithLp.toLp 2 (fun j : Fin i ↦ x (Fin.castLE hik j))
  map_add' _ _ := PiLp.ext fun _ ↦ rfl
  map_smul' _ _ := PiLp.ext fun _ ↦ rfl

/-- Continuous linear coordinate projection `ℝ^k →L[ℝ] ℝ^i` onto the first `i` coordinates
(`x ↦ (x₁, ..., x_i)`). -/
noncomputable def orangeProj {k i : ℕ} (hik : i ≤ k) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin i) :=
  (orangeProjLM hik).toContinuousLinearMap

theorem orangeProj_def {k i : ℕ} (hik : i ≤ k) (x : EuclideanSpace ℝ (Fin k)) :
    orangeProj hik x = WithLp.toLp 2 (fun j : Fin i ↦ x (Fin.castLE hik j)) := by rfl

@[simp]
theorem orangeProj_apply {k i : ℕ} (hik : i ≤ k) (x : EuclideanSpace ℝ (Fin k)) (j : Fin i) :
    orangeProj hik x j = x (Fin.castLE hik j) :=
  congrFun (congrArg WithLp.ofLp (orangeProj_def hik x)) j

private def medialProjLM {k i : ℕ} (hik : i ≤ k) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k - i)) where
  toFun x := WithLp.toLp 2 (fun j : Fin (k - i) ↦
    x (Fin.cast (Nat.add_sub_of_le hik) (Fin.natAdd i j)))
  map_add' _ _ := PiLp.ext fun _ ↦ rfl
  map_smul' _ _ := PiLp.ext fun _ ↦ rfl

/-- Complementary continuous linear coordinate projection `ℝ^k →L[ℝ] ℝ^(k - i)` onto the last
`k - i` coordinates (`x ↦ (x_{i+1}, ..., x_k)`). -/
noncomputable def medialProj {k i : ℕ} (hik : i ≤ k) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k - i)) :=
  (medialProjLM hik).toContinuousLinearMap

theorem medialProj_def {k i : ℕ} (hik : i ≤ k) (x : EuclideanSpace ℝ (Fin k)) :
    medialProj hik x = WithLp.toLp 2 (fun j : Fin (k - i) ↦
      x (Fin.cast (Nat.add_sub_of_le hik) (Fin.natAdd i j))) := by rfl

@[simp]
theorem medialProj_apply {k i : ℕ} (hik : i ≤ k) (x : EuclideanSpace ℝ (Fin k))
    (j : Fin (k - i)) :
    medialProj hik x j = x (Fin.cast (Nat.add_sub_of_le hik) (Fin.natAdd i j)) :=
  congrFun (congrArg WithLp.ofLp (medialProj_def hik x)) j

private noncomputable def orangeSplitLinearEquiv {k i : ℕ} (hik : i ≤ k) :
    EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (k - i)) where
  toFun x := (orangeProj hik x, medialProj hik x)
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]
  invFun p := WithLp.toLp 2 (fun m : Fin k ↦
    if hm : (m : ℕ) < i then p.1 ⟨(m : ℕ), hm⟩ else p.2 ⟨(m : ℕ) - i, by omega⟩)
  left_inv x := PiLp.ext fun m ↦ by
    change (if hm : (m : ℕ) < i then orangeProj hik x ⟨(m : ℕ), hm⟩
      else medialProj hik x ⟨(m : ℕ) - i, by omega⟩) = x m
    split_ifs with hm
    · exact orangeProj_apply hik x ⟨(m : ℕ), hm⟩
    · rw [medialProj_apply hik x ⟨(m : ℕ) - i, by omega⟩]
      exact congrArg x (Fin.ext (by simp; omega))
  right_inv p := Prod.ext
    (PiLp.ext fun j ↦ by rw [orangeProj_apply]; simp [Fin.val_castLE, j.isLt])
    (PiLp.ext fun j ↦ by
      rw [medialProj_apply]
      simp only [Fin.val_cast, Fin.val_natAdd]
      have hnot : ¬ (i + (j : ℕ) < i) := by omega
      change (if hm : i + (j : ℕ) < i then p.1 ⟨i + (j : ℕ), hm⟩
        else p.2 ⟨i + (j : ℕ) - i, by omega⟩) = p.2 j
      simp only [hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by simp)))

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ (Fin k)` into its first `i` and last
`k - i` coordinates via `(orangeProj hik, medialProj hik)`. -/
noncomputable def orangeSplitEquiv {k i : ℕ} (hik : i ≤ k) :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ]
      EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (k - i)) :=
  (orangeSplitLinearEquiv hik).toContinuousLinearEquiv

theorem orangeSplitEquiv_def {k i : ℕ} (hik : i ≤ k) (x : EuclideanSpace ℝ (Fin k)) :
    orangeSplitEquiv hik x = (orangeProj hik x, medialProj hik x) := by rfl

@[simp]
theorem orangeSplitEquiv_apply {k i : ℕ} (hik : i ≤ k) (x : EuclideanSpace ℝ (Fin k)) :
    orangeSplitEquiv hik x = (orangeProj hik x, medialProj hik x) :=
  orangeSplitEquiv_def hik x

theorem orangeSplitEquiv_symm_def {k i : ℕ} (hik : i ≤ k)
    (p : EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (k - i))) :
    (orangeSplitEquiv hik).symm p = WithLp.toLp 2 (fun m : Fin k ↦
      if hm : (m : ℕ) < i then p.1 ⟨(m : ℕ), hm⟩ else p.2 ⟨(m : ℕ) - i, by omega⟩) := by rfl

@[simp]
theorem orangeSplitEquiv_symm_apply {k i : ℕ} (hik : i ≤ k)
    (p : EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (k - i))) (m : Fin k) :
    (orangeSplitEquiv hik).symm p m =
      if hm : (m : ℕ) < i then p.1 ⟨(m : ℕ), hm⟩ else p.2 ⟨(m : ℕ) - i, by omega⟩ :=
  congrFun (congrArg WithLp.ofLp (orangeSplitEquiv_symm_def hik p)) m

theorem orangeSplitEquiv_symm_apply_castLE {k i : ℕ} (hik : i ≤ k)
    (p : EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (k - i))) (j : Fin i) :
    (orangeSplitEquiv hik).symm p (Fin.castLE hik j) = p.1 j := by simp

theorem orangeSplitEquiv_symm_apply_natAdd {k i : ℕ} (hik : i ≤ k)
    (p : EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (k - i))) (j : Fin (k - i)) :
    (orangeSplitEquiv hik).symm p (Fin.cast (Nat.add_sub_of_le hik) (Fin.natAdd i j)) = p.2 j := by
  simp

@[simp, grind =]
theorem orangeProj_orangeSplitEquiv_symm {k i : ℕ} (hik : i ≤ k)
    (p : EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (k - i))) :
    orangeProj hik ((orangeSplitEquiv hik).symm p) = p.1 :=
  congrArg Prod.fst ((orangeSplitEquiv hik).apply_symm_apply p)

@[simp, grind =]
theorem medialProj_orangeSplitEquiv_symm {k i : ℕ} (hik : i ≤ k)
    (p : EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (k - i))) :
    medialProj hik ((orangeSplitEquiv hik).symm p) = p.2 :=
  congrArg Prod.snd ((orangeSplitEquiv hik).apply_symm_apply p)

/-- The coordinate projection `orangeProj hik` is surjective. -/
theorem orangeProj_surjective {k i : ℕ} (hik : i ≤ k) : Function.Surjective (orangeProj hik) :=
  fun u ↦ ⟨(orangeSplitEquiv hik).symm (u, 0), orangeProj_orangeSplitEquiv_symm hik (u, 0)⟩

/-- The complementary coordinate projection `medialProj hik` is surjective. -/
theorem medialProj_surjective {k i : ℕ} (hik : i ≤ k) : Function.Surjective (medialProj hik) :=
  fun v ↦ ⟨(orangeSplitEquiv hik).symm (0, v), medialProj_orangeSplitEquiv_symm hik (0, v)⟩

/-- The kernel of `orangeProj hik` has dimension `k - i`. -/
theorem finrank_ker_orangeProj {k i : ℕ} (hik : i ≤ k) :
    Module.finrank ℝ (LinearMap.ker (orangeProj hik).toLinearMap) = k - i := by
  let incl : EuclideanSpace ℝ (Fin (k - i)) →ₗ[ℝ] LinearMap.ker (orangeProj hik).toLinearMap :=
    ((orangeSplitEquiv hik).symm.toLinearMap.comp
      (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin (k - i))))).codRestrict
      (LinearMap.ker (orangeProj hik).toLinearMap) fun v ↦ by simp [LinearMap.mem_ker]
  let e : EuclideanSpace ℝ (Fin (k - i)) ≃ₗ[ℝ] LinearMap.ker (orangeProj hik).toLinearMap :=
    LinearEquiv.ofBijective incl ⟨fun v₁ v₂ h ↦ by
      simpa [incl] using congrArg (medialProj hik) (congrArg Subtype.val h), fun x ↦ by
      refine ⟨medialProj hik x.1, Subtype.ext ?_⟩
      change (orangeSplitEquiv hik).symm (0, medialProj hik x.1) = x.1
      rw [← LinearMap.mem_ker.mp x.2]
      exact (orangeSplitEquiv hik).symm_apply_apply x.1⟩
  rw [← e.finrank_eq, finrank_euclideanSpace, Fintype.card_fin]

/-- Coordinate projection `orangeProj hik` commutes with `convexJoin`. -/
theorem image_orangeProj_convexJoin {k i : ℕ} (hik : i ≤ k)
    (X Y : Set (EuclideanSpace ℝ (Fin k))) :
    orangeProj hik '' convexJoin ℝ X Y =
      convexJoin ℝ (orangeProj hik '' X) (orangeProj hik '' Y) := by
  simp only [convexJoin, image_iUnion, Set.biUnion_image]
  exact iUnion₂_congr fun x _ ↦ iUnion₂_congr fun y _ ↦
    image_segment ℝ (orangeProj hik).toLinearMap.toAffineMap x y

/-- A `(k, i)`-orange in `EuclideanSpace ℝ (Fin k)` is medial-aligned if its medial simplex lies in
the `(k - i)`-dimensional coordinate subspace `x₁ = ⋯ = x_i = 0`. -/
def IsMedialAligned {k i : ℕ} {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))}
    (hO : IsOrange O k i) : Prop :=
  ∀ z ∈ hO.medialSimplex, orangeProj hO.le z = 0

theorem isMedialAligned_def {k i : ℕ} {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))}
    (hO : IsOrange O k i) :
    IsMedialAligned hO = (∀ z ∈ hO.medialSimplex, orangeProj hO.le z = 0) := by rfl

theorem isMedialAligned_iff {k i : ℕ} {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))}
    {hO : IsOrange O k i} :
    IsMedialAligned hO ↔ ∀ z ∈ hO.medialSimplex, orangeProj hO.le z = 0 := by rfl

namespace IsMedialAligned

variable {k i : ℕ} {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO : IsOrange O k i}

/-- Every vertex of a medial-aligned orange's medial simplex projects to `0` under `orangeProj`. -/
theorem orangeProj_eq_zero (halign : IsMedialAligned hO) {z : EuclideanSpace ℝ (Fin k)}
    (hz : z ∈ hO.medialSimplex) : orangeProj hO.le z = 0 := halign z hz

/-- Every vertex of a medial-aligned orange's medial simplex is reconstructed from its `medialProj`
coordinate. -/
theorem orangeSplitEquiv_symm_zero_medialProj (halign : IsMedialAligned hO)
    {z : EuclideanSpace ℝ (Fin k)} (hz : z ∈ hO.medialSimplex) :
    (orangeSplitEquiv hO.le).symm (0, medialProj hO.le z) = z := by
  rw [← halign.orangeProj_eq_zero hz]; exact (orangeSplitEquiv hO.le).symm_apply_apply z

/-- When `O` is medial-aligned, the vector span of its medial simplex equals
`LinearMap.ker (orangeProj hO.le).toLinearMap`. -/
theorem vectorSpan_medialSimplex_eq_ker_orangeProj (halign : IsMedialAligned hO) :
    vectorSpan ℝ (hO.medialSimplex : Set (EuclideanSpace ℝ (Fin k))) =
      LinearMap.ker (orangeProj hO.le).toLinearMap := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change orangeProj hO.le (z₁ - z₂) = 0
    rw [map_sub, halign z₁ hz₁, halign z₂ hz₂, sub_self]
  · rw [hO.finrank_vectorSpan_medialSimplex, finrank_ker_orangeProj hO.le]

/-- When `O` is medial-aligned, the linear span of its medial simplex equals
`LinearMap.ker (orangeProj hO.le).toLinearMap`. -/
theorem span_medialSimplex_eq_ker_orangeProj (halign : IsMedialAligned hO) :
    Submodule.span ℝ (hO.medialSimplex : Set (EuclideanSpace ℝ (Fin k))) =
      LinearMap.ker (orangeProj hO.le).toLinearMap := by
  refine le_antisymm (Submodule.span_le.mpr fun z hz ↦ LinearMap.mem_ker.mpr (halign z hz)) ?_
  rw [← halign.vectorSpan_medialSimplex_eq_ker_orangeProj, vectorSpan_def, Submodule.span_le]
  rintro v ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span hz₁) (Submodule.subset_span hz₂)

/-- When `O` is medial-aligned, the affine span of its medial simplex equals
`(LinearMap.ker (orangeProj hO.le).toLinearMap).toAffineSubspace`. -/
theorem affineSpan_medialSimplex_eq_ker_orangeProj (halign : IsMedialAligned hO) :
    affineSpan ℝ (hO.medialSimplex : Set (EuclideanSpace ℝ (Fin k))) =
      (LinearMap.ker (orangeProj hO.le).toLinearMap).toAffineSubspace := by
  obtain ⟨z₀, hz₀⟩ := hO.medialSimplex_nonempty
  exact AffineSubspace.ext_of_direction_eq
    (by rw [direction_affineSpan, halign.vectorSpan_medialSimplex_eq_ker_orangeProj,
      Submodule.toAffineSubspace_direction])
    ⟨z₀, subset_affineSpan ℝ _ hz₀, LinearMap.mem_ker.mpr (halign z₀ hz₀)⟩

/-- In any medial-aligned orange, the origin `0` belongs to the affine span of the medial
simplex. -/
theorem zero_mem_affineSpan_medialSimplex (halign : IsMedialAligned hO) :
    (0 : EuclideanSpace ℝ (Fin k)) ∈
      affineSpan ℝ (hO.medialSimplex : Set (EuclideanSpace ℝ (Fin k))) := by
  rw [halign.affineSpan_medialSimplex_eq_ker_orangeProj]; exact Submodule.zero_mem _

/-- `medialProj hO.le` is injective on the medial simplex of a medial-aligned orange. -/
theorem injOn_medialProj_medialSimplex (halign : IsMedialAligned hO) :
    InjOn (medialProj hO.le) (hO.medialSimplex : Set (EuclideanSpace ℝ (Fin k))) :=
  fun _ hz₁ _ hz₂ heq ↦ by
    rw [← halign.orangeSplitEquiv_symm_zero_medialProj hz₁,
      ← halign.orangeSplitEquiv_symm_zero_medialProj hz₂, heq]

/-- The projections of the vertices of `hO.medialSimplex` under `medialProj hO.le` are affinely
independent in `EuclideanSpace ℝ (Fin (k - i))`. -/
theorem affineIndependent_medialProj_medialSimplex (halign : IsMedialAligned hO) :
    AffineIndependent ℝ (fun z : hO.medialSimplex ↦ medialProj hO.le z.1) := by
  let incl : EuclideanSpace ℝ (Fin (k - i)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((orangeSplitEquiv hO.le).symm.toLinearMap.comp
      (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin i))
        (EuclideanSpace ℝ (Fin (k - i))))).toAffineMap
  have hcomp : incl ∘ (fun z : hO.medialSimplex ↦ medialProj hO.le z.1) =
      ((↑) : hO.medialSimplex → EuclideanSpace ℝ (Fin k)) :=
    funext fun z ↦ halign.orangeSplitEquiv_symm_zero_medialProj z.2
  exact AffineIndependent.of_comp incl (hcomp.symm ▸ O.indep hO.medialSimplex_mem_faces)

/-- For a medial-aligned orange, the affine span of `medialProj hO.le '' hO.medialSimplex` is the
entire coordinate space `EuclideanSpace ℝ (Fin (k - i))`. -/
theorem affineSpan_image_medialProj_medialSimplex (halign : IsMedialAligned hO) :
    affineSpan ℝ (medialProj hO.le '' (hO.medialSimplex : Set (EuclideanSpace ℝ (Fin k)))) = ⊤ := by
  have hrange : Set.range (fun z : hO.medialSimplex ↦ medialProj hO.le z.1) =
      medialProj hO.le '' (hO.medialSimplex : Set (EuclideanSpace ℝ (Fin k))) := by ext; simp
  rw [← hrange,
    halign.affineIndependent_medialProj_medialSimplex.affineSpan_eq_top_iff_card_eq_finrank_add_one,
    Fintype.card_coe, hO.card_medialSimplex, finrank_euclideanSpace, Fintype.card_fin]

/-- For a medial-aligned orange, the convex hull of `medialProj hO.le '' hO.medialSimplex` has
nonempty interior in `EuclideanSpace ℝ (Fin (k - i))`. -/
theorem interior_convexHull_image_medialProj_medialSimplex_nonempty
    (halign : IsMedialAligned hO) :
    (interior (convexHull ℝ
      (medialProj hO.le '' (hO.medialSimplex : Set (EuclideanSpace ℝ (Fin k)))))).Nonempty :=
  interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    halign.affineSpan_image_medialProj_medialSimplex

end IsMedialAligned

/-- Every `(k, i)`-orange in `EuclideanSpace ℝ (Fin k)` can be transported by an affine equivalence
`Φ` of `EuclideanSpace ℝ (Fin k)` to a medial-aligned `(k, i)`-orange whose medial simplex contains
the origin `0`. -/
theorem IsOrange.exists_affineEquiv_isMedialAligned {k i : ℕ}
    {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} (hO : IsOrange O k i) :
    ∃ (Φ : EuclideanSpace ℝ (Fin k) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin k))
      (hO₁ : IsOrange (O.map Φ Φ.injective.injOn
        (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)) k i),
      IsMedialAligned hO₁ ∧ (0 : EuclideanSpace ℝ (Fin k)) ∈ hO₁.medialSimplex := by
  obtain ⟨z₀, hz₀⟩ := hO.medialSimplex_nonempty
  set U : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
    vectorSpan ℝ (hO.medialSimplex : Set (EuclideanSpace ℝ (Fin k)))
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := LinearMap.ker (orangeProj hO.le).toLinearMap
  have hfinrank : Module.finrank ℝ U = Module.finrank ℝ W := by
    rw [hO.finrank_vectorSpan_medialSimplex, finrank_ker_orangeProj hO.le]
  obtain ⟨L, hL⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofFinrankEq U W hfinrank)
  set Φ : EuclideanSpace ℝ (Fin k) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (AffineEquiv.vaddConst ℝ z₀).symm.trans L.toAffineEquiv
  have hO₁ := hO.map_affineEquiv Φ
  have hmed_coe := hO.coe_medialSimplex_map_affineEquiv Φ
  refine ⟨Φ, hO₁, fun w hw ↦ ?_, ?_⟩
  · have hw' : w ∈ (hO₁.medialSimplex : Set (EuclideanSpace ℝ (Fin k))) := hw
    rw [hmed_coe] at hw'; obtain ⟨z, hz, rfl⟩ := hw'
    have hLz : L (z -ᵥ z₀) ∈ W := by
      rw [← hL ⟨z -ᵥ z₀, vsub_mem_vectorSpan ℝ hz hz₀⟩]
      exact (LinearEquiv.ofFinrankEq U W hfinrank ⟨z -ᵥ z₀, vsub_mem_vectorSpan ℝ hz hz₀⟩).2
    simpa [Φ, AffineEquiv.vaddConst_symm_apply] using LinearMap.mem_ker.mp hLz
  · rw [← Finset.mem_coe, hmed_coe]
    exact ⟨z₀, hz₀, by simp [Φ, AffineEquiv.vaddConst_symm_apply]⟩

end Coordinates

end Papers.arxiv_2307_09627
