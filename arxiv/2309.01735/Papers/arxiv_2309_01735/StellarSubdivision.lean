module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, "The
   Dijkgraaf-Witten invariant is a partial case of the photography method", arXiv:2309.01735,
   https://arxiv.org/abs/2309.01735. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01735.Pachner14Invariance
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Basic

/-!
# Concrete Stellar `(1, m + 2)` Subdivision and Pachner 1-4 Bridge

This module bridges `PreAbstractSimplicialComplex.stellarSubdivision` to
`AbstractSimplicialComplex`, purity, ordered simplicial chains, and `IsPachnerOneSuccMove` (and
`IsPachner14Move` for `m = 2`) for Section 3 of
Vassily Olegovich Manturov, *"The Dijkgraaf-Witten invariant is a partial case of the photography
method"* (`arXiv:2309.01735`).

## Main declarations

- `Papers.arxiv_2309_01735.stellarSubdivisionComplex`:
  lift of `(K₁.toPreAbstractSimplicialComplex.map WithTop.some).stellarSubdivision` at
  `Finset.univ.image v` with fresh apex `⊤ : WithTop ι` to `AbstractSimplicialComplex (WithTop ι)`.
- `Papers.arxiv_2309_01735.isPure_stellarSubdivisionComplex`,
  `Papers.arxiv_2309_01735.mem_stellarSubdivisionComplex_card_iff`:
  purity preservation and `(m + 1)`-facet classification.
- `Papers.arxiv_2309_01735.stellarSubdivisionChain`:
  induced `(m + 1)`-chain replacing the subdivided simplex by the signed cone facets.
- `Papers.arxiv_2309_01735.isPachnerOneSuccMove_stellarSubdivision`,
  `Papers.arxiv_2309_01735.isPachner14Move_stellarSubdivision`:
  construction of `IsPachnerOneSuccMove` (and `IsPachner14Move`) from a stellar subdivision.

## Source correspondence

- Section 3, Fig. 2 (`DW-photography-3.tex`, lines 574--616):
  `stellarSubdivisionComplex`, `stellarSubdivisionChain`, `isPachnerOneSuccMove_stellarSubdivision`,
  `isPachner14Move_stellarSubdivision`.

## Formalization Notes

None.
-/

public section

open AbstractSimplicialComplex Finset

namespace Papers.arxiv_2309_01735

universe u

section StellarComplex

private lemma top_notMem_image_some {ι : Type u} [DecidableEq ι] (τ : Finset ι) :
    (⊤ : WithTop ι) ∉ τ.image WithTop.some := by
  simp

private lemma exists_image_some_of_top_notMem {ι : Type u} [DecidableEq ι]
    {σ : Finset (WithTop ι)} (htop : (⊤ : WithTop ι) ∉ σ) :
    ∃ τ : Finset ι, σ = τ.image WithTop.some := by
  refine ⟨σ.preimage WithTop.some WithTop.coe_injective.injOn, ?_⟩
  ext x
  induction x using WithTop.recTopCoe with
  | top => simp [htop]
  | coe a => simp

private lemma stellarOldSimplexSet_eq_image {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (v : Fin (m + 2) ↪o ι) :
    stellarOldSimplexSet v = (Finset.univ.image v).image WithTop.some := by
  rw [stellarOldSimplexSet_def, Finset.image_image]; rfl

private lemma stellarSubSimplexSet_eq_insert {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (v : Fin (m + 2) ↪o ι) (k : Fin (m + 2)) :
    stellarSubSimplexSet v k =
      insert (⊤ : WithTop ι) (((Finset.univ.erase k).image v).image WithTop.some) := by
  rw [stellarSubSimplexSet_def, Finset.image_image]; rfl

private lemma mem_map_some_iff {ι : Type u} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {τ : Finset ι} : τ.image WithTop.some ∈ K.map WithTop.some ↔ τ ∈ K := by
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  exact ⟨fun ⟨σ, hσ, h⟩ ↦ Finset.image_injective WithTop.coe_injective h ▸ hσ,
    fun h ↦ ⟨τ, h, rfl⟩⟩

private lemma image_some_mem_stellarSubdivision_iff {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    {K₁ : AbstractSimplicialComplex ι} {v : Fin (m + 2) ↪o ι} {τ : Finset ι} :
    τ.image WithTop.some ∈
        (K₁.toPreAbstractSimplicialComplex.map WithTop.some).stellarSubdivision
          ((Finset.univ.image v).image WithTop.some) ⊤ ↔
      τ ∈ K₁ ∧ ¬ Finset.univ.image v ⊆ τ := by
  rw [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem (top_notMem_image_some τ),
    mem_map_some_iff, mem_toPreAbstractSimplicialComplex,
    Finset.image_subset_image_iff WithTop.coe_injective]

private lemma insert_top_image_some_mem_stellarSubdivision_iff {ι : Type u} [DecidableEq ι]
    [LE ι] {m : ℕ} {K₁ : AbstractSimplicialComplex ι} {v : Fin (m + 2) ↪o ι} {τ : Finset ι} :
    insert (⊤ : WithTop ι) (τ.image WithTop.some) ∈
        (K₁.toPreAbstractSimplicialComplex.map WithTop.some).stellarSubdivision
          ((Finset.univ.image v).image WithTop.some) ⊤ ↔
      ¬ Finset.univ.image v ⊆ τ ∧ τ ∪ Finset.univ.image v ∈ K₁ := by
  rw [PreAbstractSimplicialComplex.insert_mem_stellarSubdivision_iff (top_notMem_image_some τ),
    Finset.image_subset_image_iff WithTop.coe_injective, ← Finset.image_union,
    mem_map_some_iff, mem_toPreAbstractSimplicialComplex]

/-- The abstract simplicial complex on `WithTop ι` obtained by starring `K₁` at the `(m + 1)`-face
`Finset.univ.image v` with the fresh top vertex `⊤ : WithTop ι`. -/
def stellarSubdivisionComplex {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (K₁ : AbstractSimplicialComplex ι) (v : Fin (m + 2) ↪o ι)
    (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁) : AbstractSimplicialComplex (WithTop ι) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (WithTop ι)
    ((K₁.toPreAbstractSimplicialComplex.map WithTop.some).stellarSubdivision
      ((Finset.univ.image v).image WithTop.some) ⊤)
    fun x ↦ by
      induction x using WithTop.recTopCoe with
      | top =>
        have hmem : ({(⊤ : WithTop ι)} : Finset (WithTop ι)) ∈
            (K₁.toPreAbstractSimplicialComplex.map WithTop.some).stellarSubdivision
              ((Finset.univ.image v).image WithTop.some) ⊤ := by
          rw [PreAbstractSimplicialComplex.singleton_mem_stellarSubdivision_iff, mem_map_some_iff,
            mem_toPreAbstractSimplicialComplex]
          exact hσ₀
        exact hmem
      | coe a =>
        have hsing : ({(a : WithTop ι)} : Finset (WithTop ι)) =
            ({a} : Finset ι).image WithTop.some := by
          simp
        have hmem : ({(a : WithTop ι)} : Finset (WithTop ι)) ∈
            (K₁.toPreAbstractSimplicialComplex.map WithTop.some).stellarSubdivision
              ((Finset.univ.image v).image WithTop.some) ⊤ := by
          rw [hsing, image_some_mem_stellarSubdivision_iff]
          refine ⟨K₁.singleton_mem a, fun hsub ↦ ?_⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ v.injective, Finset.card_fin,
            Finset.card_singleton] at hcard
          omega
        exact hmem

/-- Definitional bridge from `stellarSubdivisionComplex` to
`PreAbstractSimplicialComplex.stellarSubdivision`. -/
theorem stellarSubdivisionComplex_def {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (K₁ : AbstractSimplicialComplex ι) (v : Fin (m + 2) ↪o ι)
    (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁) :
    (stellarSubdivisionComplex K₁ v hσ₀).toPreAbstractSimplicialComplex =
      (K₁.toPreAbstractSimplicialComplex.map WithTop.some).stellarSubdivision
        ((Finset.univ.image v).image WithTop.some) ⊤ := by rfl

/-- Membership characterization for `stellarSubdivisionComplex`. -/
@[simp]
theorem mem_stellarSubdivisionComplex_iff {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    {K₁ : AbstractSimplicialComplex ι} {v : Fin (m + 2) ↪o ι}
    {hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁} {σ : Finset (WithTop ι)} :
    σ ∈ stellarSubdivisionComplex K₁ v hσ₀ ↔
      σ ∈ (K₁.toPreAbstractSimplicialComplex.map WithTop.some).stellarSubdivision
        ((Finset.univ.image v).image WithTop.some) ⊤ := by rfl

/-- The starred simplex `stellarOldSimplexSet v` is not a face of `stellarSubdivisionComplex`. -/
theorem stellarOldSimplexSet_notMem_stellarSubdivisionComplex {ι : Type u} [DecidableEq ι] [LE ι]
    {m : ℕ} (K₁ : AbstractSimplicialComplex ι) (v : Fin (m + 2) ↪o ι)
    (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁) :
    stellarOldSimplexSet v ∉ stellarSubdivisionComplex K₁ v hσ₀ := by
  rw [mem_stellarSubdivisionComplex_iff, stellarOldSimplexSet_eq_image]
  exact PreAbstractSimplicialComplex.self_notMem_stellarSubdivision (top_notMem_image_some _)

/-- Each stellar cone facet `stellarSubSimplexSet v k` belongs to `stellarSubdivisionComplex`. -/
theorem stellarSubSimplexSet_mem_stellarSubdivisionComplex {ι : Type u} [DecidableEq ι] [LE ι]
    {m : ℕ} (K₁ : AbstractSimplicialComplex ι) (v : Fin (m + 2) ↪o ι)
    (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁) (k : Fin (m + 2)) :
    stellarSubSimplexSet v k ∈ stellarSubdivisionComplex K₁ v hσ₀ := by
  rw [mem_stellarSubdivisionComplex_iff, stellarSubSimplexSet_eq_insert,
    insert_top_image_some_mem_stellarSubdivision_iff]
  refine ⟨fun hsub ↦ ?_, ?_⟩
  · obtain ⟨i, hi, hik⟩ := Finset.mem_image.mp
      (hsub (Finset.mem_image_of_mem v (Finset.mem_univ k)))
    exact (Finset.mem_erase.mp hi).1 (v.injective hik)
  · have hunion : (Finset.univ.erase k).image v ∪ Finset.univ.image v = Finset.univ.image v :=
      Finset.union_eq_right.mpr (Finset.image_subset_image (Finset.erase_subset _ _))
    rwa [hunion]

end StellarComplex

section PurityAndFacets

private lemma card_image_v {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (v : Fin (m + 2) ↪o ι) : (Finset.univ.image v : Finset ι).card = m + 2 := by
  rw [Finset.card_image_of_injective _ v.injective, Finset.card_fin]

private lemma subset_image_v_of_union_mem_of_isPure {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    {K₁ : AbstractSimplicialComplex ι} (hPure : K₁.toPreAbstractSimplicialComplex.IsPure (m + 1))
    {v : Fin (m + 2) ↪o ι} {τ : Finset ι} (hunion : τ ∪ Finset.univ.image v ∈ K₁) :
    τ ⊆ Finset.univ.image v := by
  have hle := hPure.card_le (mem_toPreAbstractSimplicialComplex.mpr hunion)
  have heq := Finset.eq_of_subset_of_card_le Finset.subset_union_right
    (by rw [card_image_v v]; omega)
  exact heq ▸ Finset.subset_union_left

private lemma exists_erase_v_of_ssubset_image_v {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    {v : Fin (m + 2) ↪o ι} {τ : Finset ι} (hsub : τ ⊆ Finset.univ.image v)
    (hnotsub : ¬ Finset.univ.image v ⊆ τ) :
    ∃ k : Fin (m + 2), τ ⊆ (Finset.univ.erase k).image v := by
  obtain ⟨x, hxv, hxτ⟩ := Finset.not_subset.mp hnotsub
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hxv
  refine ⟨k, fun y hy ↦ ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hsub hy)
  exact Finset.mem_image.mpr
    ⟨i, Finset.mem_erase.mpr ⟨fun hik ↦ hxτ (hik ▸ hy), Finset.mem_univ i⟩, rfl⟩

/-- If `K₁` is pure of dimension `m + 1`, then `stellarSubdivisionComplex K₁ v hσ₀` is also pure
of dimension `m + 1`. -/
theorem isPure_stellarSubdivisionComplex {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    {K₁ : AbstractSimplicialComplex ι} (hPure : K₁.toPreAbstractSimplicialComplex.IsPure (m + 1))
    (v : Fin (m + 2) ↪o ι) (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁) :
    (stellarSubdivisionComplex K₁ v hσ₀).toPreAbstractSimplicialComplex.IsPure (m + 1) := by
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
  rw [mem_toPreAbstractSimplicialComplex, mem_stellarSubdivisionComplex_iff] at hσ
  by_cases htop : (⊤ : WithTop ι) ∈ σ
  · obtain ⟨τ, hτ⟩ := exists_image_some_of_top_notMem (Finset.notMem_erase (⊤ : WithTop ι) σ)
    have hσeq : σ = insert (⊤ : WithTop ι) (τ.image WithTop.some) := by
      rw [← hτ, Finset.insert_erase htop]
    rw [hσeq, insert_top_image_some_mem_stellarSubdivision_iff] at hσ
    obtain ⟨k, hk⟩ := exists_erase_v_of_ssubset_image_v
      (subset_image_v_of_union_mem_of_isPure hPure hσ.2) hσ.1
    refine ⟨stellarSubSimplexSet v k,
      mem_toPreAbstractSimplicialComplex.mpr
        (stellarSubSimplexSet_mem_stellarSubdivisionComplex K₁ v hσ₀ k),
      ?_, stellarSubSimplexSet_card v k⟩
    rw [hσeq, stellarSubSimplexSet_eq_insert]
    exact Finset.insert_subset_insert _ (Finset.image_subset_image hk)
  · obtain ⟨τ, rfl⟩ := exists_image_some_of_top_notMem htop
    rw [image_some_mem_stellarSubdivision_iff] at hσ
    obtain ⟨η, hηK, hτη, hηcard⟩ :=
      hPure.exists_coface (mem_toPreAbstractSimplicialComplex.mpr hσ.1)
    by_cases hsub : Finset.univ.image v ⊆ η
    · have hηeq : η = Finset.univ.image v :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hηcard, card_image_v v])).symm
      obtain ⟨k, hk⟩ := exists_erase_v_of_ssubset_image_v (hηeq ▸ hτη) hσ.2
      refine ⟨stellarSubSimplexSet v k,
        mem_toPreAbstractSimplicialComplex.mpr
          (stellarSubSimplexSet_mem_stellarSubdivisionComplex K₁ v hσ₀ k),
        ?_, stellarSubSimplexSet_card v k⟩
      rw [stellarSubSimplexSet_eq_insert]
      exact (Finset.image_subset_image hk).trans (Finset.subset_insert _ _)
    · refine ⟨η.image WithTop.some, mem_toPreAbstractSimplicialComplex.mpr ?_,
        Finset.image_subset_image hτη,
        (Finset.card_image_of_injective _ WithTop.coe_injective).trans hηcard⟩
      rw [mem_stellarSubdivisionComplex_iff, image_some_mem_stellarSubdivision_iff]
      exact ⟨mem_toPreAbstractSimplicialComplex.mp hηK, hsub⟩

/-- Facet classification for `stellarSubdivisionComplex K₁ v hσ₀`: an `(m + 2)`-element vertex
set belongs to the subdivision iff it is either the `WithTop.some`-image of a facet of `K₁` other
than `Finset.univ.image v`, or one of the `m + 2` stellar subsimplices `stellarSubSimplexSet v k`.
-/
theorem mem_stellarSubdivisionComplex_card_iff {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    {K₁ : AbstractSimplicialComplex ι} (hPure : K₁.toPreAbstractSimplicialComplex.IsPure (m + 1))
    {v : Fin (m + 2) ↪o ι} {hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁}
    {σ : Finset (WithTop ι)} (hcard : σ.card = m + 2) :
    σ ∈ stellarSubdivisionComplex K₁ v hσ₀ ↔
      (∃ σ₀ ∈ K₁, σ₀ ≠ Finset.univ.image v ∧ σ = σ₀.image WithTop.some) ∨
        (∃ k : Fin (m + 2), σ = stellarSubSimplexSet v k) := by
  constructor
  · intro hσ
    rw [mem_stellarSubdivisionComplex_iff] at hσ
    by_cases htop : (⊤ : WithTop ι) ∈ σ
    · obtain ⟨τ, hτ⟩ := exists_image_some_of_top_notMem (Finset.notMem_erase (⊤ : WithTop ι) σ)
      have hσeq : σ = insert (⊤ : WithTop ι) (τ.image WithTop.some) := by
        rw [← hτ, Finset.insert_erase htop]
      rw [hσeq, insert_top_image_some_mem_stellarSubdivision_iff] at hσ
      obtain ⟨k, hk⟩ := exists_erase_v_of_ssubset_image_v
        (subset_image_v_of_union_mem_of_isPure hPure hσ.2) hσ.1
      refine Or.inr ⟨k, Finset.eq_of_subset_of_card_le ?_ ?_⟩
      · rw [hσeq, stellarSubSimplexSet_eq_insert]
        exact Finset.insert_subset_insert _ (Finset.image_subset_image hk)
      · rw [stellarSubSimplexSet_card, hcard]
    · obtain ⟨σ₀, rfl⟩ := exists_image_some_of_top_notMem htop
      rw [image_some_mem_stellarSubdivision_iff] at hσ
      exact Or.inl ⟨σ₀, hσ.1, fun h ↦ hσ.2 (h ▸ Finset.Subset.rfl), rfl⟩
  · rintro (⟨σ₀, hσ₀K, hσ₀ne, rfl⟩ | ⟨k, rfl⟩)
    · rw [mem_stellarSubdivisionComplex_iff, image_some_mem_stellarSubdivision_iff]
      refine ⟨hσ₀K, fun hsub ↦ hσ₀ne ?_⟩
      rw [Finset.card_image_of_injective _ WithTop.coe_injective] at hcard
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_image_v v])).symm
    · exact stellarSubSimplexSet_mem_stellarSubdivisionComplex K₁ v hσ₀ k

end PurityAndFacets

section SubdivisionChain

/-- The `(m + 1)`-cell of `K₁` spanned by `Finset.univ.image v`. -/
def stellarOldCell {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (K₁ : AbstractSimplicialComplex ι) (v : Fin (m + 2) ↪o ι)
    (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁) : RealizationCell K₁ (m + 1) :=
  ⟨⟨Finset.univ.image v, hσ₀⟩, card_image_v v⟩

/-- The underlying finset of `stellarOldCell` is `Finset.univ.image v`. -/
@[simp]
theorem stellarOldCell_val {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (K₁ : AbstractSimplicialComplex ι) (v : Fin (m + 2) ↪o ι)
    (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁) :
    (stellarOldCell K₁ v hσ₀).1.1 = Finset.univ.image v := by rfl

/-- The `k`-th subdivided `(m + 1)`-cell of `stellarSubdivisionComplex K₁ v hσ₀`. -/
def stellarSubCell {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (K₁ : AbstractSimplicialComplex ι) (v : Fin (m + 2) ↪o ι)
    (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁) (k : Fin (m + 2)) :
    RealizationCell (stellarSubdivisionComplex K₁ v hσ₀) (m + 1) :=
  ⟨⟨stellarSubSimplexSet v k, stellarSubSimplexSet_mem_stellarSubdivisionComplex K₁ v hσ₀ k⟩,
    stellarSubSimplexSet_card v k⟩

/-- The underlying finset of `stellarSubCell` is `stellarSubSimplexSet v k`. -/
@[simp]
theorem stellarSubCell_val {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (K₁ : AbstractSimplicialComplex ι) (v : Fin (m + 2) ↪o ι)
    (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁) (k : Fin (m + 2)) :
    (stellarSubCell K₁ v hσ₀ k).1.1 = stellarSubSimplexSet v k := by rfl

/-- Lift of an exterior `(m + 1)`-cell of `K₁` (distinct from `Finset.univ.image v`) to
`stellarSubdivisionComplex K₁ v hσ₀`. -/
def stellarExtCell {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (K₁ : AbstractSimplicialComplex ι) (v : Fin (m + 2) ↪o ι)
    (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁) (σ₁ : RealizationCell K₁ (m + 1))
    (hne : σ₁.1.1 ≠ Finset.univ.image v) :
    RealizationCell (stellarSubdivisionComplex K₁ v hσ₀) (m + 1) :=
  ⟨⟨σ₁.1.1.image WithTop.some, by
    rw [mem_stellarSubdivisionComplex_iff, image_some_mem_stellarSubdivision_iff]
    refine ⟨σ₁.1.2, fun hsub ↦ hne ?_⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [σ₁.2, card_image_v v])).symm⟩,
    (Finset.card_image_of_injective _ WithTop.coe_injective).trans σ₁.2⟩

/-- The underlying finset of `stellarExtCell` is `σ₁.1.1.image WithTop.some`. -/
@[simp]
theorem stellarExtCell_val {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (K₁ : AbstractSimplicialComplex ι) (v : Fin (m + 2) ↪o ι)
    (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁) (σ₁ : RealizationCell K₁ (m + 1))
    (hne : σ₁.1.1 ≠ Finset.univ.image v) :
    (stellarExtCell K₁ v hσ₀ σ₁ hne).1.1 = σ₁.1.1.image WithTop.some := by rfl

/-- The `(m + 1)`-chain on `stellarSubdivisionComplex K₁ v hσ₀` induced by `c₁`, keeping exterior
coefficients unchanged and assigning `(-1 : ℤ) ^ ((k : ℕ) + m + 1) * c₁ σ₀` to the `k`-th stellar
subcell. -/
noncomputable def stellarSubdivisionChain {ι : Type u} [DecidableEq ι] [LinearOrder ι] {m : ℕ}
    (K₁ : AbstractSimplicialComplex ι) (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1))
    (v : Fin (m + 2) ↪o ι) (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁) :
    TauCeti.OrderedSimplicialChain (stellarSubdivisionComplex K₁ v hσ₀) ℤ (m + 1) :=
  (∑ σ₁ ∈ c₁.support,
    if h : σ₁.1.1 = Finset.univ.image v then 0
    else Finsupp.single (stellarExtCell K₁ v hσ₀ σ₁ h) (c₁ σ₁)) +
  ∑ k : Fin (m + 2),
    Finsupp.single (stellarSubCell K₁ v hσ₀ k)
      ((-1 : ℤ) ^ ((k : ℕ) + m + 1) * c₁ (stellarOldCell K₁ v hσ₀))

/-- Definitional equation for `stellarSubdivisionChain`. -/
theorem stellarSubdivisionChain_def {ι : Type u} [DecidableEq ι] [LinearOrder ι] {m : ℕ}
    (K₁ : AbstractSimplicialComplex ι) (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1))
    (v : Fin (m + 2) ↪o ι) (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁) :
    stellarSubdivisionChain K₁ c₁ v hσ₀ =
      (∑ σ₁ ∈ c₁.support,
        if h : σ₁.1.1 = Finset.univ.image v then 0
        else Finsupp.single (stellarExtCell K₁ v hσ₀ σ₁ h) (c₁ σ₁)) +
      ∑ k : Fin (m + 2),
        Finsupp.single (stellarSubCell K₁ v hσ₀ k)
          ((-1 : ℤ) ^ ((k : ℕ) + m + 1) * c₁ (stellarOldCell K₁ v hσ₀)) := by rfl

/-- On an exterior `(m + 1)`-cell `σ₂` corresponding to `σ₁`, `stellarSubdivisionChain` agrees
with `c₁ σ₁`. -/
theorem stellarSubdivisionChain_apply_ext {ι : Type u} [DecidableEq ι] [LinearOrder ι] {m : ℕ}
    (K₁ : AbstractSimplicialComplex ι) (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1))
    (v : Fin (m + 2) ↪o ι) (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁)
    (σ₁ : RealizationCell K₁ (m + 1))
    (σ₂ : RealizationCell (stellarSubdivisionComplex K₁ v hσ₀) (m + 1))
    (himg : σ₂.1.1 = σ₁.1.1.image WithTop.some) (hne : σ₁.1.1 ≠ Finset.univ.image v) :
    stellarSubdivisionChain K₁ c₁ v hσ₀ σ₂ = c₁ σ₁ := by
  classical
  rw [stellarSubdivisionChain_def, Finsupp.add_apply, Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply]
  have hsub0 : ∀ k : Fin (m + 2),
      Finsupp.single (stellarSubCell K₁ v hσ₀ k)
        ((-1 : ℤ) ^ ((k : ℕ) + m + 1) * c₁ (stellarOldCell K₁ v hσ₀)) σ₂ = 0 := fun k ↦ by
    refine Finsupp.single_eq_of_ne (fun heq ↦ ?_)
    have hmem : (⊤ : WithTop ι) ∈ (stellarSubCell K₁ v hσ₀ k).1.1 := by
      rw [stellarSubCell_val, stellarSubSimplexSet_def]
      exact Finset.mem_insert_self _ _
    have hmem2 : (⊤ : WithTop ι) ∈ σ₂.1.1 := (congrArg (fun x ↦ x.1.1) heq) ▸ hmem
    rw [himg] at hmem2
    exact top_notMem_image_some _ hmem2
  rw [Finset.sum_eq_zero (fun k _ ↦ hsub0 k), add_zero]
  have hterm : ∀ τ : RealizationCell K₁ (m + 1),
      (if h : τ.1.1 = Finset.univ.image v then (0 :
          TauCeti.OrderedSimplicialChain (stellarSubdivisionComplex K₁ v hσ₀) ℤ (m + 1))
        else Finsupp.single (stellarExtCell K₁ v hσ₀ τ h) (c₁ τ)) σ₂ =
      if τ = σ₁ then c₁ σ₁ else 0 := fun τ ↦ by
    by_cases hτ : τ.1.1 = Finset.univ.image v
    · simp only [hτ, ↓reduceDIte, Finsupp.zero_apply]
      by_cases hτσ : τ = σ₁
      · subst hτσ; exact absurd hτ hne
      · simp [hτσ]
    · simp only [hτ, ↓reduceDIte]
      by_cases hτσ : τ = σ₁
      · subst hτσ
        have heq : stellarExtCell K₁ v hσ₀ τ hτ = σ₂ := RealizationCell.ext himg.symm
        rw [heq, Finsupp.single_eq_same, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · have hne2 : σ₂ ≠ stellarExtCell K₁ v hσ₀ τ hτ := fun heq ↦ hτσ (RealizationCell.ext
          (Finset.image_injective WithTop.coe_injective
            ((congrArg (fun x ↦ x.1.1) heq.symm).trans himg)))
        rw [Finsupp.single_eq_of_ne hne2, ite_eq_right_iff.mpr (fun h ↦ absurd h hτσ)]
  simp_rw [hterm]
  by_cases hsup : σ₁ ∈ c₁.support
  · rw [Finset.sum_ite_eq' c₁.support σ₁ (fun _ ↦ c₁ σ₁),
      ite_eq_left_iff.mpr (fun h ↦ absurd hsup h)]
  · have hzero : (∑ x ∈ c₁.support, if x = σ₁ then c₁ σ₁ else 0) = 0 := by
      rw [Finset.sum_ite_eq' c₁.support σ₁ (fun _ ↦ c₁ σ₁)]
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hsup)
    rw [hzero]
    exact (Finsupp.notMem_support_iff.mp hsup).symm

/-- On the `k`-th stellar subcell, `stellarSubdivisionChain` evaluates to
`(-1 : ℤ) ^ ((k : ℕ) + m + 1) * c₁ (stellarOldCell K₁ v hσ₀)`. -/
theorem stellarSubdivisionChain_apply_sub {ι : Type u} [DecidableEq ι] [LinearOrder ι] {m : ℕ}
    (K₁ : AbstractSimplicialComplex ι) (c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1))
    (v : Fin (m + 2) ↪o ι) (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁)
    (σ₂ : RealizationCell (stellarSubdivisionComplex K₁ v hσ₀) (m + 1)) (k : Fin (m + 2))
    (hsub : σ₂.1.1 = stellarSubSimplexSet v k) :
    stellarSubdivisionChain K₁ c₁ v hσ₀ σ₂ =
      (-1 : ℤ) ^ ((k : ℕ) + m + 1) * c₁ (stellarOldCell K₁ v hσ₀) := by
  classical
  rw [stellarSubdivisionChain_def, Finsupp.add_apply, Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply]
  have hext0 : ∀ τ ∈ c₁.support,
      (if h : τ.1.1 = Finset.univ.image v then (0 :
          TauCeti.OrderedSimplicialChain (stellarSubdivisionComplex K₁ v hσ₀) ℤ (m + 1))
        else Finsupp.single (stellarExtCell K₁ v hσ₀ τ h) (c₁ τ)) σ₂ = 0 := fun τ _ ↦ by
    split_ifs with hτ
    · simp
    · refine Finsupp.single_eq_of_ne (fun heq ↦ ?_)
      have hmem : (⊤ : WithTop ι) ∈ (stellarExtCell K₁ v hσ₀ τ hτ).1.1 := by
        rw [← heq, hsub, stellarSubSimplexSet_def]
        exact Finset.mem_insert_self _ _
      exact top_notMem_image_some _ hmem
  rw [Finset.sum_eq_zero hext0, zero_add]
  have hcell : stellarSubCell K₁ v hσ₀ k = σ₂ := RealizationCell.ext hsub.symm
  rw [Finset.sum_eq_single k]
  · rw [hcell, Finsupp.single_eq_same]
  · intro j _ hjk
    refine Finsupp.single_eq_of_ne (fun heq ↦ hjk (stellarSubSimplexSet_injective v ?_))
    rw [← stellarSubCell_val K₁ v hσ₀ j, ← stellarSubCell_val K₁ v hσ₀ k]
    exact congrArg (fun x ↦ x.1.1) (heq.symm.trans hcell.symm)
  · intro hk; exact (hk (Finset.mem_univ k)).elim

end SubdivisionChain

section PachnerMoveBridge

private lemma subset_pair_image_v_of_card_le_two {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (v : Fin (m + 2) ↪o ι) {τ : Finset ι} (hcard : τ.card ≤ 2)
    (hsub : τ ⊆ Finset.univ.image v) :
    ∃ i j : Fin (m + 2), τ ⊆ {v i, v j} := by
  rcases τ.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, 0, Finset.empty_subset _⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hsub ha)
    have herase : (τ.erase (v i)).card ≤ 1 := by
      rw [Finset.card_erase_of_mem ha]; omega
    rcases (τ.erase (v i)).eq_empty_or_nonempty with hemp | ⟨b, hb⟩
    · refine ⟨i, i, fun x hx ↦ ?_⟩
      by_cases hxi : x = v i
      · simp [hxi]
      · exact absurd (hemp ▸ Finset.mem_erase.mpr ⟨hxi, hx⟩) (Finset.notMem_empty _)
    · have hbe : τ.erase (v i) = {b} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hb, fun z hz ↦ Finset.card_le_one.mp herase z hz b hb⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hsub (Finset.mem_of_mem_erase hb))
      refine ⟨i, j, fun x hx ↦ ?_⟩
      by_cases hxi : x = v i
      · simp [hxi]
      · have hxb : x = v j := Finset.mem_singleton.mp (hbe ▸ Finset.mem_erase.mpr ⟨hxi, hx⟩)
        simp [hxb]

/-- Canonical order embedding `WithTop.some : ι ↪o WithTop ι`. -/
def withTopSomeOrderEmb (ι : Type u) [LinearOrder ι] : ι ↪o WithTop ι :=
  OrderEmbedding.ofStrictMono WithTop.some WithTop.coe_strictMono

/-- Evaluation of `withTopSomeOrderEmb` is coercion `WithTop.some`. -/
@[simp]
theorem withTopSomeOrderEmb_apply {ι : Type u} [LinearOrder ι] (x : ι) :
    withTopSomeOrderEmb ι x = (x : WithTop ι) := by rfl

private lemma stellarSubSimplexSetIn_withTop {ι : Type u} [DecidableEq ι] [LinearOrder ι]
    {m : ℕ} (v : Fin (m + 2) ↪o ι) (k : Fin (m + 2)) :
    stellarSubSimplexSetIn (withTopSomeOrderEmb ι) v ⊤ k = stellarSubSimplexSet v k := by
  rw [stellarSubSimplexSetIn_def, stellarSubSimplexSet_def]
  simp [withTopSomeOrderEmb_apply]

/-- A stellar subdivision at a simplex `Finset.univ.image v` in a pure `(m + 1)`-dimensional
complex (`1 ≤ m`) with chain value `ε` (`ε ^ 2 = 1`) realizes `IsPachnerOneSuccMove`. -/
theorem isPachnerOneSuccMove_stellarSubdivision {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {m : ℕ} {K₁ : AbstractSimplicialComplex ι}
    {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)} {v : Fin (m + 2) ↪o ι} {ε : ℤ}
    (hm : 1 ≤ m) (hPure : K₁.toPreAbstractSimplicialComplex.IsPure (m + 1))
    (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁) (hε : ε ^ 2 = 1)
    (hc₀ : ∀ σ : RealizationCell K₁ (m + 1), σ.1.1 = Finset.univ.image v → c₁ σ = ε) :
    IsPachnerOneSuccMove K₁ c₁ (stellarSubdivisionComplex K₁ v hσ₀)
      (stellarSubdivisionChain K₁ c₁ v hσ₀) (withTopSomeOrderEmb ι) ⊤ v ε where
  one_le_m := hm
  eps_sq := hε
  new_notMem_range := by
    rintro ⟨x, hx⟩
    exact WithTop.coe_ne_top hx
  univ_eq_insert_new y := by
    induction y using WithTop.recTopCoe with
    | top => exact Or.inl rfl
    | coe x => exact Or.inr ⟨x, rfl⟩
  old_mem := hσ₀
  sub_mem k := by
    rw [stellarSubSimplexSetIn_withTop]
    exact stellarSubSimplexSet_mem_stellarSubdivisionComplex K₁ v hσ₀ k
  cells_iff σ hcard := by
    rw [mem_stellarSubdivisionComplex_card_iff hPure hcard]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, stellarSubSimplexSetIn_withTop]
    change (∃ σ₀ ∈ K₁, σ₀ ≠ Finset.univ.image v ∧ σ = σ₀.image WithTop.some) ↔
      ((∃ σ₀ ∈ K₁, σ₀ ≠ Finset.univ.image v ∧ σ = σ₀.image WithTop.some) ∨
        ∃ k, σ = stellarSubSimplexSet v k) ∧ ¬ ∃ a, stellarSubSimplexSet v a = σ
    constructor
    · rintro ⟨σ₀, hσ₀K, hσ₀ne, rfl⟩
      refine ⟨Or.inl ⟨σ₀, hσ₀K, hσ₀ne, rfl⟩, fun ⟨k, hk⟩ ↦ ?_⟩
      have htop : (⊤ : WithTop ι) ∈ σ₀.image WithTop.some := by
        rw [← hk, stellarSubSimplexSet_def]; exact Finset.mem_insert_self _ _
      exact top_notMem_image_some _ htop
    · rintro ⟨⟨σ₀, hσ₀K, hσ₀ne, rfl⟩ | ⟨k, rfl⟩, hnot⟩
      · exact ⟨σ₀, hσ₀K, hσ₀ne, rfl⟩
      · exact absurd ⟨k, rfl⟩ hnot
  chain_ext σ₁ σ₂ himg hne := by
    have himg' : σ₂.1.1 = σ₁.1.1.image WithTop.some := himg
    exact (stellarSubdivisionChain_apply_ext K₁ c₁ v hσ₀ σ₁ σ₂ himg' hne).symm
  chain_old := hc₀
  chain_sub σ₂ k hsub := by
    rw [stellarSubSimplexSetIn_withTop] at hsub
    rw [stellarSubdivisionChain_apply_sub K₁ c₁ v hσ₀ σ₂ k hsub,
      hc₀ (stellarOldCell K₁ v hσ₀) rfl]
    rw [stellarNewVertexRank_withTop _ (fun _ ↦ rfl), Fin.val_last, Fin.succAbove_last,
      Fin.val_castSucc]
    congr 1
    rw [show (m + 2) + (k : ℕ) = ((k : ℕ) + m + 1) + 1 by omega, pow_succ]
    ring
  edges_iff x y := by
    induction x using WithTop.recTopCoe <;> induction y using WithTop.recTopCoe
    · constructor
      · intro _; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · intro _
        rw [Finset.pair_eq_singleton, mem_stellarSubdivisionComplex_iff,
          PreAbstractSimplicialComplex.singleton_mem_stellarSubdivision_iff, mem_map_some_iff,
          mem_toPreAbstractSimplicialComplex]
        exact hσ₀
    · rename_i b
      have hpair : ({(⊤ : WithTop ι), (b : WithTop ι)} : Finset (WithTop ι)) =
          insert ⊤ (({b} : Finset ι).image WithTop.some) := by simp
      rw [mem_stellarSubdivisionComplex_iff, hpair,
        insert_top_image_some_mem_stellarSubdivision_iff]
      constructor
      · rintro ⟨-, hmem⟩
        have hb : b ∈ Finset.univ.image v :=
          (subset_image_v_of_union_mem_of_isPure hPure hmem) (Finset.mem_singleton_self b)
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
        exact Or.inr (Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩⟩)
      · rintro (⟨a, b', -, ha, _⟩ | ⟨i, ⟨ht, _⟩ | ⟨_, hb⟩⟩ | ⟨_, hb⟩)
        · exact absurd ha WithTop.top_ne_coe
        · exact absurd ht WithTop.top_ne_coe
        · refine ⟨fun hsub ↦ ?_, ?_⟩
          · have hcard := Finset.card_le_card hsub
            rw [card_image_v v, Finset.card_singleton] at hcard; omega
          · have hbi : b = v i := WithTop.coe_injective hb
            have hunion : ({b} : Finset ι) ∪ Finset.univ.image v = Finset.univ.image v :=
              Finset.union_eq_right.mpr
                (Finset.singleton_subset_iff.mpr
                  (hbi ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)))
            rwa [hunion]
        · exact absurd hb WithTop.coe_ne_top
    · rename_i a
      have hpair : ({(a : WithTop ι), (⊤ : WithTop ι)} : Finset (WithTop ι)) =
          insert ⊤ (({a} : Finset ι).image WithTop.some) := by ext w; simp [or_comm]
      rw [mem_stellarSubdivisionComplex_iff, hpair,
        insert_top_image_some_mem_stellarSubdivision_iff]
      constructor
      · rintro ⟨-, hmem⟩
        have ha : a ∈ Finset.univ.image v :=
          (subset_image_v_of_union_mem_of_isPure hPure hmem) (Finset.mem_singleton_self a)
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
        exact Or.inr (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
      · rintro (⟨a', b, -, _, hb⟩ | ⟨i, ⟨ha, _⟩ | ⟨ht, _⟩⟩ | ⟨ha, _⟩)
        · exact absurd hb WithTop.top_ne_coe
        · refine ⟨fun hsub ↦ ?_, ?_⟩
          · have hcard := Finset.card_le_card hsub
            rw [card_image_v v, Finset.card_singleton] at hcard; omega
          · have hai : a = v i := WithTop.coe_injective ha
            have hunion : ({a} : Finset ι) ∪ Finset.univ.image v = Finset.univ.image v :=
              Finset.union_eq_right.mpr
                (Finset.singleton_subset_iff.mpr
                  (hai ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)))
            rwa [hunion]
        · exact absurd ht WithTop.coe_ne_top
        · exact absurd ha WithTop.coe_ne_top
    · rename_i a b
      have hpair : ({(a : WithTop ι), (b : WithTop ι)} : Finset (WithTop ι)) =
          ({a, b} : Finset ι).image WithTop.some := by simp
      rw [mem_stellarSubdivisionComplex_iff, hpair, image_some_mem_stellarSubdivision_iff]
      constructor
      · rintro ⟨hab, -⟩; exact Or.inl ⟨a, b, hab, rfl, rfl⟩
      · rintro (⟨a', b', hab', ha, hb⟩ | ⟨i, ⟨_, ht⟩ | ⟨ht, _⟩⟩ | ⟨ht, _⟩)
        · obtain rfl := WithTop.coe_injective ha
          obtain rfl := WithTop.coe_injective hb
          refine ⟨hab', fun hsub ↦ ?_⟩
          have hcard := Finset.card_le_card hsub
          rw [card_image_v v] at hcard
          have h2 : ({a, b} : Finset ι).card ≤ 2 := Finset.card_le_two
          omega
        · exact absurd ht WithTop.coe_ne_top
        · exact absurd ht WithTop.coe_ne_top
        · exact absurd ht WithTop.coe_ne_top
  tri_iff x y z := by
    by_cases htop : (⊤ : WithTop ι) ∈ ({x, y, z} : Finset (WithTop ι))
    · obtain ⟨τ, hτ⟩ :=
        exists_image_some_of_top_notMem (Finset.notMem_erase (⊤ : WithTop ι) {x, y, z})
      have hseq : ({x, y, z} : Finset (WithTop ι)) = insert ⊤ (τ.image WithTop.some) := by
        rw [← hτ, Finset.insert_erase htop]
      have hτcard : τ.card ≤ 2 := by
        have hcard1 : (insert (⊤ : WithTop ι) (τ.image WithTop.some)).card ≤ 3 := by
          rw [← hseq]; exact Finset.card_le_three
        rw [Finset.card_insert_of_notMem (top_notMem_image_some τ),
          Finset.card_image_of_injective _ WithTop.coe_injective] at hcard1
        omega
      rw [mem_stellarSubdivisionComplex_iff, hseq,
        insert_top_image_some_mem_stellarSubdivision_iff]
      constructor
      · rintro ⟨-, hunion⟩
        refine Or.inr ?_
        obtain ⟨i, j, hij⟩ := subset_pair_image_v_of_card_le_two v hτcard
          (subset_image_v_of_union_mem_of_isPure hPure hunion)
        refine ⟨i, j, Finset.insert_subset_insert _ ?_⟩
        intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        rcases Finset.mem_insert.mp (hij hu) with rfl | hu2
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.mp hu2]; simp
      · rintro (⟨a, b, d, -, -, ha, hb, hd⟩ | ⟨i, j, hsub⟩)
        · exfalso
          simp only [Finset.mem_insert, Finset.mem_singleton] at htop
          rcases htop with rfl | rfl | rfl <;>
            [exact WithTop.top_ne_coe ha; exact WithTop.top_ne_coe hb;
              exact WithTop.top_ne_coe hd]
        · refine ⟨fun hsubv ↦ ?_, ?_⟩
          · have hcard := Finset.card_le_card hsubv
            rw [card_image_v v] at hcard; omega
          · have hτsub : τ ⊆ Finset.univ.image v := fun u hu ↦ by
              have hmem : (u : WithTop ι) ∈ ({⊤, (v i : WithTop ι), (v j : WithTop ι)} :
                  Finset (WithTop ι)) :=
                hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu))
              simp only [Finset.mem_insert, Finset.mem_singleton, WithTop.coe_ne_top,
                WithTop.coe_inj, false_or] at hmem
              rcases hmem with rfl | rfl <;> exact Finset.mem_image_of_mem v (Finset.mem_univ _)
            rwa [Finset.union_eq_right.mpr hτsub]
    · obtain ⟨τ, hτ⟩ := exists_image_some_of_top_notMem htop
      rw [mem_stellarSubdivisionComplex_iff, hτ, image_some_mem_stellarSubdivision_iff]
      have hτcard : τ.card ≤ 3 := by
        have hle := Finset.card_le_three (a := x) (b := y) (c := z)
        rwa [hτ, Finset.card_image_of_injective _ WithTop.coe_injective] at hle
      have hx : ∃ a : ι, x = (a : WithTop ι) := by
        induction x using WithTop.recTopCoe with
        | top => exact absurd (Finset.mem_insert_self _ _) htop
        | coe a => exact ⟨a, rfl⟩
      have hy : ∃ b : ι, y = (b : WithTop ι) := by
        induction y using WithTop.recTopCoe with
        | top => exact absurd (by simp : (⊤ : WithTop ι) ∈ {x, ⊤, z}) htop
        | coe b => exact ⟨b, rfl⟩
      have hz : ∃ d : ι, z = (d : WithTop ι) := by
        induction z using WithTop.recTopCoe with
        | top => exact absurd (by simp : (⊤ : WithTop ι) ∈ {x, y, ⊤}) htop
        | coe d => exact ⟨d, rfl⟩
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      obtain ⟨d, rfl⟩ := hz
      have hτeq : τ = {a, b, d} := by
        apply Finset.image_injective WithTop.coe_injective
        rw [← hτ]; simp
      subst hτeq
      constructor
      · rintro ⟨hmem, hnot⟩
        refine Or.inl ⟨a, b, d, hmem, fun heq ↦ hnot (heq ▸ Finset.Subset.rfl), rfl, rfl, rfl⟩
      · rintro (⟨a', b', d', hmem', hne', ha, hb, hd⟩ | ⟨i, j, hsub⟩)
        · obtain rfl := WithTop.coe_injective ha
          obtain rfl := WithTop.coe_injective hb
          obtain rfl := WithTop.coe_injective hd
          refine ⟨hmem', fun hsub ↦ hne' ?_⟩
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_image_v v]; omega)).symm
        · have habd : ({a, b, d} : Finset ι) ⊆ {v i, v j} := fun u hu ↦ by
            have hu_mem : (u : WithTop ι) ∈
                ({(a : WithTop ι), (b : WithTop ι), (d : WithTop ι)} : Finset (WithTop ι)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
              rcases hu with rfl | rfl | rfl <;> tauto
            have hsub' : ({(a : WithTop ι), (b : WithTop ι), (d : WithTop ι)} :
                Finset (WithTop ι)) ⊆ {⊤, (v i : WithTop ι), (v j : WithTop ι)} := by
              simpa [← hτ] using hsub
            have hu' := hsub' hu_mem
            simp only [Finset.mem_insert, Finset.mem_singleton, WithTop.coe_ne_top,
              WithTop.coe_inj, false_or] at hu'
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hu'
          have hsubv : ({a, b, d} : Finset ι) ⊆ Finset.univ.image v :=
            habd.trans (fun u hu ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> exact Finset.mem_image_of_mem v (Finset.mem_univ _))
          refine ⟨K₁.isRelLowerSet_faces.mem_of_le hσ₀ hsubv (Finset.insert_nonempty _ _),
            fun hsub' ↦ ?_⟩
          have hc := (card_image_v v ▸ Finset.card_le_card (hsub'.trans habd)).trans
            Finset.card_le_two
          omega

/-- Specialization of `isPachnerOneSuccMove_stellarSubdivision` to `m = 2`, yielding a
3-dimensional Pachner 1-4 move (`IsPachner14Move`). -/
theorem isPachner14Move_stellarSubdivision {ι : Type u} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {K₁ : AbstractSimplicialComplex ι}
    {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ 3} {v : Fin 4 ↪o ι} {ε : ℤ}
    (hPure : K₁.toPreAbstractSimplicialComplex.IsPure 3)
    (hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁) (hε : ε ^ 2 = 1)
    (hc₀ : ∀ σ : RealizationCell K₁ 3, σ.1.1 = Finset.univ.image v → c₁ σ = ε) :
    IsPachner14Move K₁ c₁ (stellarSubdivisionComplex K₁ v hσ₀)
      (stellarSubdivisionChain K₁ c₁ v hσ₀) (withTopSomeOrderEmb ι) ⊤ v ε :=
  isPachnerOneSuccMove_stellarSubdivision (by omega) hPure hσ₀ hε hc₀

end PachnerMoveBridge

end Papers.arxiv_2309_01735
