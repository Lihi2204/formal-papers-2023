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

public import Papers.arxiv_2309_01735.StellarSubdivision

/-!
# Preservation of Pseudomanifolds and Fundamental Chains under Stellar Subdivision

This module proves that concrete stellar `(1, m + 2)` subdivision (`stellarSubdivisionComplex`,
`stellarSubdivisionChain`) preserves weak pseudomanifolds, closed weak pseudomanifolds, strong
pseudomanifolds, integral fundamental chains, and orientable pseudomanifolds (all `m : ℕ`) for
Section 3 of Vassily Olegovich Manturov, *"The
Dijkgraaf-Witten invariant is a partial case of the photography method"* (`arXiv:2309.01735`).

## Main declarations

- `Papers.arxiv_2309_01735.incidentFacets_stellarSubdivisionComplex_encard_of_top_mem`,
  `Papers.arxiv_2309_01735.incidentFacets_stellarSubdivisionComplex_encard_of_top_notMem`:
  exact ridge-incidence counts on `stellarSubdivisionComplex`.
- `Papers.arxiv_2309_01735.isWeakPseudomanifold_stellarSubdivisionComplex`,
  `Papers.arxiv_2309_01735.isClosedWeakPseudomanifold_stellarSubdivisionComplex`,
  `Papers.arxiv_2309_01735.isPseudomanifold_stellarSubdivisionComplex`:
  preservation of weak, closed weak, and strong `(m + 1)`-pseudomanifolds.
- `Papers.arxiv_2309_01735.isFundamentalChain_stellarSubdivisionChain`,
  `Papers.arxiv_2309_01735.isOrientablePseudomanifold_stellarSubdivisionComplex`:
  transport of integral fundamental `(m + 1)`-chains and orientability.

## Source correspondence

- `\label{sec:main}`, `\label{fig:Pachner2}`
  (`DW-photography-3.tex`, lines 574--616):
  pseudomanifold and fundamental-chain invariance under stellar `1-4` moves.

## Formalization Notes

None.
-/

public section

open AbstractSimplicialComplex Finset

namespace Papers.arxiv_2309_01735

universe u

section LocalHelpers

private lemma top_notMem_image_some {ι : Type u} [DecidableEq ι] (τ : Finset ι) :
    (⊤ : WithTop ι) ∉ τ.image WithTop.some := by
  simp

private lemma preimage_image_some {ι : Type u} [DecidableEq ι] (τ : Finset ι) :
    (τ.image WithTop.some).preimage WithTop.some WithTop.coe_injective.injOn = τ := by
  ext x; simp

private lemma exists_image_some_of_top_notMem {ι : Type u} [DecidableEq ι]
    {σ : Finset (WithTop ι)} (htop : (⊤ : WithTop ι) ∉ σ) :
    ∃ τ : Finset ι, σ = τ.image WithTop.some := by
  refine ⟨σ.preimage WithTop.some WithTop.coe_injective.injOn, ?_⟩
  ext x
  induction x using WithTop.recTopCoe with
  | top => simp [htop]
  | coe a => simp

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

private lemma filter_not_mem_v_card {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (v : Fin (m + 2) ↪o ι) (τ : Finset ι) :
    (Finset.univ.filter fun k : Fin (m + 2) ↦ v k ∉ τ).card =
      ((Finset.univ.image v) \ τ).card := by
  rw [← Finset.card_image_of_injective _ v.injective]
  congr 1; ext x
  rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, Finset.mem_univ k, rfl⟩, (Finset.mem_filter.mp hk).2⟩
  · rintro ⟨⟨k, -, rfl⟩, hxk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩, rfl⟩

private lemma subset_erase_v_iff_notMem {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    (v : Fin (m + 2) ↪o ι) {τ : Finset ι} (hsub : τ ⊆ Finset.univ.image v) (k : Fin (m + 2)) :
    τ ⊆ (Finset.univ.erase k).image v ↔ v k ∉ τ := by
  constructor
  · intro h hvk
    obtain ⟨j, hj, hjv⟩ := Finset.mem_image.mp (h hvk)
    exact (Finset.mem_erase.mp hj).1 (v.injective hjv)
  · intro hvk x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hsub hx)
    exact Finset.mem_image.mpr
      ⟨j, Finset.mem_erase.mpr ⟨fun hjk ↦ hvk (hjk ▸ hx), Finset.mem_univ j⟩, rfl⟩

end LocalHelpers

section RidgeCountsAndPseudomanifold

/-- Every `(m + 1)`-ridge of `stellarSubdivisionComplex K₁ v hσ₀` containing `⊤` has exactly `2`
incident `(m + 1)`-facets, namely `{stellarSubSimplexSet v i, stellarSubSimplexSet v j}`. -/
theorem incidentFacets_stellarSubdivisionComplex_encard_of_top_mem {ι : Type u} [DecidableEq ι]
    [LE ι] {m : ℕ} {K₁ : AbstractSimplicialComplex ι}
    (hPure : K₁.toPreAbstractSimplicialComplex.IsPure (m + 1)) {v : Fin (m + 2) ↪o ι}
    {hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁} {ρ : Finset (WithTop ι)}
    (htop : (⊤ : WithTop ι) ∈ ρ)
    (hρ : (stellarSubdivisionComplex K₁ v hσ₀).toPreAbstractSimplicialComplex.IsRidge (m + 1) ρ) :
    ((stellarSubdivisionComplex K₁ v hσ₀).toPreAbstractSimplicialComplex.incidentFacets
      (m + 1) ρ).encard = 2 := by
  rw [PreAbstractSimplicialComplex.isRidge_iff, mem_toPreAbstractSimplicialComplex,
    mem_stellarSubdivisionComplex_iff] at hρ
  obtain ⟨hρK, hρcard⟩ := hρ
  obtain ⟨τ, hτ⟩ := exists_image_some_of_top_notMem (Finset.notMem_erase (⊤ : WithTop ι) ρ)
  have hρeq : ρ = insert (⊤ : WithTop ι) (τ.image WithTop.some) := by
    rw [← hτ, Finset.insert_erase htop]
  rw [hρeq, insert_top_image_some_mem_stellarSubdivision_iff] at hρK
  have hτsub : τ ⊆ Finset.univ.image v := subset_image_v_of_union_mem_of_isPure hPure hρK.2
  have hτcard : τ.card = m := by
    have hc := hρcard
    rw [hρeq, Finset.card_insert_of_notMem (top_notMem_image_some τ),
      Finset.card_image_of_injective _ WithTop.coe_injective] at hc
    omega
  have hS : (Finset.univ.filter fun k : Fin (m + 2) ↦ v k ∉ τ).card = 2 := by
    rw [filter_not_mem_v_card, Finset.card_sdiff_of_subset hτsub, card_image_v v, hτcard]
    omega
  obtain ⟨i, j, hij, hSij⟩ := Finset.card_eq_two.mp hS
  have hinc :
      (stellarSubdivisionComplex K₁ v hσ₀).toPreAbstractSimplicialComplex.incidentFacets
          (m + 1) ρ =
        {stellarSubSimplexSet v i, stellarSubSimplexSet v j} := by
    ext σ
    rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff, mem_toPreAbstractSimplicialComplex,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hσK, hρσ, hσcard⟩
      rcases (mem_stellarSubdivisionComplex_card_iff hPure hσcard).mp hσK with
        ⟨σ₀, -, -, rfl⟩ | ⟨k, rfl⟩
      · exact absurd (hρσ htop) (top_notMem_image_some _)
      · have hksub : τ ⊆ (Finset.univ.erase k).image v := by
          rw [← Finset.image_subset_image_iff WithTop.coe_injective]
          intro x hx
          have hx' := hρσ (hρeq ▸ Finset.mem_insert_of_mem hx)
          rw [stellarSubSimplexSet_eq_insert, Finset.mem_insert] at hx'
          rcases hx' with hxt | hx'
          · exact absurd hxt (by
              obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
              exact WithTop.coe_ne_top)
          · exact hx'
        have hkS : k ∈ Finset.univ.filter (fun r : Fin (m + 2) ↦ v r ∉ τ) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k,
            (subset_erase_v_iff_notMem v hτsub k).mp hksub⟩
        rw [hSij, Finset.mem_insert, Finset.mem_singleton] at hkS
        rcases hkS with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    · have hmem_sub : ∀ k ∈ Finset.univ.filter (fun r : Fin (m + 2) ↦ v r ∉ τ),
          stellarSubSimplexSet v k ∈ stellarSubdivisionComplex K₁ v hσ₀ ∧
            ρ ⊆ stellarSubSimplexSet v k ∧ (stellarSubSimplexSet v k).card = m + 2 := by
        intro k hk
        refine ⟨stellarSubSimplexSet_mem_stellarSubdivisionComplex K₁ v hσ₀ k, ?_,
          stellarSubSimplexSet_card v k⟩
        rw [hρeq, stellarSubSimplexSet_eq_insert]
        exact Finset.insert_subset_insert _ (Finset.image_subset_image
          ((subset_erase_v_iff_notMem v hτsub k).mpr (Finset.mem_filter.mp hk).2))
      rintro (rfl | rfl)
      · exact hmem_sub i (hSij ▸ Finset.mem_insert_self _ _)
      · exact hmem_sub j (hSij ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [hinc, Set.encard_pair (fun h ↦ hij (stellarSubSimplexSet_injective v h))]

/-- For every `(m + 1)`-ridge `ρ₀.image WithTop.some` of `stellarSubdivisionComplex K₁ v hσ₀`
missing `⊤`, its incident facet count equals that of `ρ₀` in `K₁`. -/
theorem incidentFacets_stellarSubdivisionComplex_encard_of_top_notMem {ι : Type u} [DecidableEq ι]
    [LE ι] {m : ℕ} {K₁ : AbstractSimplicialComplex ι}
    (hPure : K₁.toPreAbstractSimplicialComplex.IsPure (m + 1)) {v : Fin (m + 2) ↪o ι}
    {hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁} {ρ₀ : Finset ι}
    (hρ : (stellarSubdivisionComplex K₁ v hσ₀).toPreAbstractSimplicialComplex.IsRidge
      (m + 1) (ρ₀.image WithTop.some)) :
    ((stellarSubdivisionComplex K₁ v hσ₀).toPreAbstractSimplicialComplex.incidentFacets
        (m + 1) (ρ₀.image WithTop.some)).encard =
      (K₁.toPreAbstractSimplicialComplex.incidentFacets (m + 1) ρ₀).encard := by
  rw [PreAbstractSimplicialComplex.isRidge_iff, mem_toPreAbstractSimplicialComplex,
    mem_stellarSubdivisionComplex_iff, image_some_mem_stellarSubdivision_iff,
    Finset.card_image_of_injective _ WithTop.coe_injective] at hρ
  obtain ⟨⟨-, -⟩, hρcard⟩ := hρ
  let K₂ := stellarSubdivisionComplex K₁ v hσ₀
  symm
  by_cases hsubv : ρ₀ ⊆ Finset.univ.image v
  · have hS : (Finset.univ.filter fun k : Fin (m + 2) ↦ v k ∉ ρ₀).card = 1 := by
      rw [filter_not_mem_v_card, Finset.card_sdiff_of_subset hsubv, card_image_v v, hρcard]
      omega
    obtain ⟨k, hkS⟩ := Finset.card_eq_one.mp hS
    have hvk : v k ∉ ρ₀ :=
      (Finset.mem_filter.mp (hkS ▸ Finset.mem_singleton_self k :
        k ∈ Finset.univ.filter fun r : Fin (m + 2) ↦ v r ∉ ρ₀)).2
    have hρek : ρ₀ ⊆ (Finset.univ.erase k).image v :=
      (subset_erase_v_iff_notMem v hsubv k).mpr hvk
    let e : ↑(K₁.toPreAbstractSimplicialComplex.incidentFacets (m + 1) ρ₀) ≃
        ↑(K₂.toPreAbstractSimplicialComplex.incidentFacets (m + 1) (ρ₀.image WithTop.some)) :=
      { toFun := fun σ₁ ↦
          ⟨if σ₁.1 = Finset.univ.image v then stellarSubSimplexSet v k
            else σ₁.1.image WithTop.some, by
            obtain ⟨hσ₁K, hρσ₁, hσ₁card⟩ :=
              PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp σ₁.2
            rw [mem_toPreAbstractSimplicialComplex] at hσ₁K
            rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff,
              mem_toPreAbstractSimplicialComplex]
            by_cases heq : σ₁.1 = Finset.univ.image v
            · simp only [heq, ↓reduceIte]
              refine ⟨stellarSubSimplexSet_mem_stellarSubdivisionComplex K₁ v hσ₀ k, ?_,
                stellarSubSimplexSet_card v k⟩
              rw [stellarSubSimplexSet_eq_insert]
              exact (Finset.image_subset_image hρek).trans (Finset.subset_insert _ _)
            · simp only [heq, ↓reduceIte]
              have hcard_img : (σ₁.1.image WithTop.some).card = m + 2 :=
                (Finset.card_image_of_injective _ WithTop.coe_injective).trans hσ₁card
              exact ⟨(mem_stellarSubdivisionComplex_card_iff hPure hcard_img).mpr
                  (Or.inl ⟨σ₁.1, hσ₁K, heq, rfl⟩),
                Finset.image_subset_image hρσ₁, hcard_img⟩⟩
        invFun := fun σ₂ ↦
          ⟨if (⊤ : WithTop ι) ∈ σ₂.1 then Finset.univ.image v
            else σ₂.1.preimage WithTop.some WithTop.coe_injective.injOn, by
            obtain ⟨hσ₂K, hρσ₂, hσ₂card⟩ :=
              PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp σ₂.2
            rw [mem_toPreAbstractSimplicialComplex] at hσ₂K
            rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff,
              mem_toPreAbstractSimplicialComplex]
            by_cases htop : (⊤ : WithTop ι) ∈ σ₂.1
            · simp only [htop, ↓reduceIte]
              exact ⟨hσ₀, hsubv, card_image_v v⟩
            · simp only [htop, ↓reduceIte]
              rcases (mem_stellarSubdivisionComplex_card_iff hPure hσ₂card).mp hσ₂K with
                ⟨σ₀, hσ₀K, -, hσ₀eq⟩ | ⟨j, hj⟩
              · rw [hσ₀eq, preimage_image_some]
                have hσ₀card : σ₀.card = m + 2 := by
                  have hc := hσ₂card
                  rw [hσ₀eq, Finset.card_image_of_injective _ WithTop.coe_injective] at hc
                  exact hc
                exact ⟨hσ₀K, (Finset.image_subset_image_iff WithTop.coe_injective).mp
                  (hσ₀eq ▸ hρσ₂), hσ₀card⟩
              · have hmem : (⊤ : WithTop ι) ∈ σ₂.1 := by
                  rw [hj, stellarSubSimplexSet_def]; exact Finset.mem_insert_self _ _
                exact absurd hmem htop⟩
        left_inv := fun σ₁ ↦ Subtype.ext (by
          dsimp only
          by_cases heq : σ₁.1 = Finset.univ.image v
          · simp [heq, stellarSubSimplexSet_def]
          · have htop : (⊤ : WithTop ι) ∉ σ₁.1.image WithTop.some := top_notMem_image_some _
            simp [heq, htop, preimage_image_some])
        right_inv := fun σ₂ ↦ Subtype.ext (by
          dsimp only
          obtain ⟨hσ₂K, hρσ₂, hσ₂card⟩ :=
            PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp σ₂.2
          rw [mem_toPreAbstractSimplicialComplex] at hσ₂K
          by_cases htop : (⊤ : WithTop ι) ∈ σ₂.1
          · simp only [htop, ↓reduceIte]
            rcases (mem_stellarSubdivisionComplex_card_iff hPure hσ₂card).mp hσ₂K with
              ⟨σ₀, -, -, hσ₀eq⟩ | ⟨j, hj⟩
            · exact absurd (hσ₀eq ▸ htop) (top_notMem_image_some _)
            · have hjk : j = k := by
                have hjsub : ρ₀ ⊆ (Finset.univ.erase j).image v := by
                  rw [← Finset.image_subset_image_iff WithTop.coe_injective]
                  intro x hx
                  have hx' := hρσ₂ hx
                  rw [hj, stellarSubSimplexSet_eq_insert, Finset.mem_insert] at hx'
                  rcases hx' with hxt | hx'
                  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
                    exact absurd hxt WithTop.coe_ne_top
                  · exact hx'
                have hjS : j ∈ Finset.univ.filter (fun r : Fin (m + 2) ↦ v r ∉ ρ₀) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ j,
                    (subset_erase_v_iff_notMem v hsubv j).mp hjsub⟩
                rw [hkS, Finset.mem_singleton] at hjS; exact hjS
              simp [hjk, hj]
          · simp only [htop, ↓reduceIte]
            rcases (mem_stellarSubdivisionComplex_card_iff hPure hσ₂card).mp hσ₂K with
              ⟨σ₀, -, hσ₀ne, hσ₀eq⟩ | ⟨j, hj⟩
            · simp [hσ₀eq, preimage_image_some, hσ₀ne]
            · have hmem : (⊤ : WithTop ι) ∈ σ₂.1 := by
                rw [hj, stellarSubSimplexSet_def]; exact Finset.mem_insert_self _ _
              exact absurd hmem htop) }
    exact Set.encard_congr e
  · let e : ↑(K₁.toPreAbstractSimplicialComplex.incidentFacets (m + 1) ρ₀) ≃
        ↑(K₂.toPreAbstractSimplicialComplex.incidentFacets (m + 1) (ρ₀.image WithTop.some)) :=
      { toFun := fun σ₁ ↦ ⟨σ₁.1.image WithTop.some, by
          obtain ⟨hσ₁K, hρσ₁, hσ₁card⟩ :=
            PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp σ₁.2
          rw [mem_toPreAbstractSimplicialComplex] at hσ₁K
          have hne : σ₁.1 ≠ Finset.univ.image v := fun h ↦ hsubv (h ▸ hρσ₁)
          have hcard_img : (σ₁.1.image WithTop.some).card = m + 2 :=
            (Finset.card_image_of_injective _ WithTop.coe_injective).trans hσ₁card
          rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff,
            mem_toPreAbstractSimplicialComplex]
          exact ⟨(mem_stellarSubdivisionComplex_card_iff hPure hcard_img).mpr
              (Or.inl ⟨σ₁.1, hσ₁K, hne, rfl⟩),
            Finset.image_subset_image hρσ₁, hcard_img⟩⟩
        invFun := fun σ₂ ↦ ⟨σ₂.1.preimage WithTop.some WithTop.coe_injective.injOn, by
          obtain ⟨hσ₂K, hρσ₂, hσ₂card⟩ :=
            PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp σ₂.2
          rw [mem_toPreAbstractSimplicialComplex] at hσ₂K
          rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff,
            mem_toPreAbstractSimplicialComplex]
          rcases (mem_stellarSubdivisionComplex_card_iff hPure hσ₂card).mp hσ₂K with
            ⟨σ₀, hσ₀K, -, hσ₀eq⟩ | ⟨j, hj⟩
          · rw [hσ₀eq, preimage_image_some]
            have hσ₀card : σ₀.card = m + 2 := by
              have hc := hσ₂card
              rw [hσ₀eq, Finset.card_image_of_injective _ WithTop.coe_injective] at hc
              exact hc
            exact ⟨hσ₀K, (Finset.image_subset_image_iff WithTop.coe_injective).mp (hσ₀eq ▸ hρσ₂),
              hσ₀card⟩
          · exfalso; apply hsubv
            intro x hx
            have hx' := hρσ₂ (Finset.mem_image_of_mem _ hx)
            rw [hj, stellarSubSimplexSet_eq_insert, Finset.mem_insert] at hx'
            rcases hx' with hxt | hx'
            · exact absurd hxt WithTop.coe_ne_top
            · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
              obtain rfl := WithTop.coe_injective hyx
              obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
              exact Finset.mem_image_of_mem v (Finset.mem_univ r)⟩
        left_inv := fun σ₁ ↦ Subtype.ext (preimage_image_some σ₁.1)
        right_inv := fun σ₂ ↦ Subtype.ext (by
          obtain ⟨hσ₂K, hρσ₂, hσ₂card⟩ :=
            PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp σ₂.2
          rw [mem_toPreAbstractSimplicialComplex] at hσ₂K
          rcases (mem_stellarSubdivisionComplex_card_iff hPure hσ₂card).mp hσ₂K with
            ⟨σ₀, -, -, hσ₀eq⟩ | ⟨j, hj⟩
          · dsimp only
            rw [hσ₀eq, preimage_image_some]
          · exfalso; apply hsubv
            intro x hx
            have hx' := hρσ₂ (Finset.mem_image_of_mem _ hx)
            rw [hj, stellarSubSimplexSet_eq_insert, Finset.mem_insert] at hx'
            rcases hx' with hxt | hx'
            · exact absurd hxt WithTop.coe_ne_top
            · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
              obtain rfl := WithTop.coe_injective hyx
              obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
              exact Finset.mem_image_of_mem v (Finset.mem_univ r)) }
    exact Set.encard_congr e

/-- Stellar subdivision preserves weak `(m + 1)`-pseudomanifolds. -/
theorem isWeakPseudomanifold_stellarSubdivisionComplex {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    {K₁ : AbstractSimplicialComplex ι} {v : Fin (m + 2) ↪o ι}
    {hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁}
    (hK₁ : K₁.IsWeakPseudomanifold (m + 1)) :
    (stellarSubdivisionComplex K₁ v hσ₀).IsWeakPseudomanifold (m + 1) := by
  rw [AbstractSimplicialComplex.isWeakPseudomanifold_iff,
    PreAbstractSimplicialComplex.isWeakPseudomanifold_iff] at hK₁ ⊢
  refine ⟨isPure_stellarSubdivisionComplex hK₁.1 v hσ₀, fun ρ hρ ↦ ?_⟩
  by_cases htop : (⊤ : WithTop ι) ∈ ρ
  · rw [incidentFacets_stellarSubdivisionComplex_encard_of_top_mem hK₁.1 htop hρ]
  · obtain ⟨ρ₀, rfl⟩ := exists_image_some_of_top_notMem htop
    rw [incidentFacets_stellarSubdivisionComplex_encard_of_top_notMem hK₁.1 hρ]
    have hρK₁ : K₁.toPreAbstractSimplicialComplex.IsRidge (m + 1) ρ₀ := by
      rw [PreAbstractSimplicialComplex.isRidge_iff, mem_toPreAbstractSimplicialComplex] at hρ ⊢
      rw [mem_stellarSubdivisionComplex_iff, image_some_mem_stellarSubdivision_iff,
        Finset.card_image_of_injective _ WithTop.coe_injective] at hρ
      exact ⟨hρ.1.1, hρ.2⟩
    exact hK₁.2 hρK₁

/-- Stellar subdivision preserves closed weak `(m + 1)`-pseudomanifolds. -/
theorem isClosedWeakPseudomanifold_stellarSubdivisionComplex {ι : Type u} [DecidableEq ι] [LE ι]
    {m : ℕ} {K₁ : AbstractSimplicialComplex ι} {v : Fin (m + 2) ↪o ι}
    {hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁}
    (hK₁ : K₁.IsClosedWeakPseudomanifold (m + 1)) :
    (stellarSubdivisionComplex K₁ v hσ₀).IsClosedWeakPseudomanifold (m + 1) := by
  rw [AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff] at hK₁ ⊢
  obtain ⟨hweak, hbot⟩ := hK₁
  have hPure : K₁.toPreAbstractSimplicialComplex.IsPure (m + 1) :=
    (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hweak).isPure
  rw [AbstractSimplicialComplex.pseudomanifoldBoundary_def,
    PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff] at hbot ⊢
  refine ⟨isWeakPseudomanifold_stellarSubdivisionComplex hweak, fun ρ hbdry ↦ ?_⟩
  rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff] at hbdry
  by_cases htop : (⊤ : WithTop ι) ∈ ρ
  · have h2 := incidentFacets_stellarSubdivisionComplex_encard_of_top_mem hPure htop hbdry.1
    exact absurd (hbdry.2.symm.trans h2) (by decide)
  · obtain ⟨ρ₀, rfl⟩ := exists_image_some_of_top_notMem htop
    have h1 := incidentFacets_stellarSubdivisionComplex_encard_of_top_notMem hPure hbdry.1
    have hρK₁ : K₁.toPreAbstractSimplicialComplex.IsRidge (m + 1) ρ₀ := by
      have h' := PreAbstractSimplicialComplex.isRidge_iff.mp hbdry.1
      rw [mem_toPreAbstractSimplicialComplex, mem_stellarSubdivisionComplex_iff,
        image_some_mem_stellarSubdivision_iff,
        Finset.card_image_of_injective _ WithTop.coe_injective] at h'
      exact PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨h'.1.1, h'.2⟩
    exact hbot ρ₀
      (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mpr ⟨hρK₁, h1.symm.trans hbdry.2⟩)

private lemma reflTransGen_symm_of_symm {α : Type*} {r : α → α → Prop}
    (hr : ∀ ⦃x y⦄, r x y → r y x) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (hr hstep)).trans ih

private lemma reflTransGen_map {α : Type*} {β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hmap : ∀ a b, r a b → Relation.ReflTransGen s (f a) (f b))
    {a b : α} (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen s (f a) (f b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.trans (hmap _ _ hstep)

/-- Stellar subdivision preserves strong `(m + 1)`-pseudomanifolds. -/
theorem isPseudomanifold_stellarSubdivisionComplex {ι : Type u} [DecidableEq ι] [LE ι] {m : ℕ}
    {K₁ : AbstractSimplicialComplex ι} {v : Fin (m + 2) ↪o ι}
    {hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁}
    (hK₁ : K₁.IsPseudomanifold (m + 1)) :
    (stellarSubdivisionComplex K₁ v hσ₀).IsPseudomanifold (m + 1) := by
  rw [AbstractSimplicialComplex.isPseudomanifold_iff,
    PreAbstractSimplicialComplex.isPseudomanifold_iff] at hK₁ ⊢
  obtain ⟨hweak1, hconn1⟩ := hK₁
  have hPure : K₁.toPreAbstractSimplicialComplex.IsPure (m + 1) := hweak1.isPure
  have hweak2 : (stellarSubdivisionComplex K₁ v hσ₀).IsWeakPseudomanifold (m + 1) :=
    isWeakPseudomanifold_stellarSubdivisionComplex
      (AbstractSimplicialComplex.isWeakPseudomanifold_toPreAbstractSimplicialComplex_iff.mp
        hweak1)
  refine ⟨AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hweak2, ?_⟩
  let F₁ := {σ : Finset ι // σ ∈ K₁.toPreAbstractSimplicialComplex ∧ σ.card = m + 2}
  let F₂ := {σ : Finset (WithTop ι) //
    σ ∈ (stellarSubdivisionComplex K₁ v hσ₀).toPreAbstractSimplicialComplex ∧ σ.card = m + 2}
  let adj₁ := fun a b : F₁ ↦ PreAbstractSimplicialComplex.RidgeAdjacent (m + 1) a.1 b.1
  let adj₂ := fun a b : F₂ ↦ PreAbstractSimplicialComplex.RidgeAdjacent (m + 1) a.1 b.1
  let subFac : Fin (m + 2) → F₂ := fun k ↦
    ⟨stellarSubSimplexSet v k,
      mem_toPreAbstractSimplicialComplex.mpr
        (stellarSubSimplexSet_mem_stellarSubdivisionComplex K₁ v hσ₀ k),
      stellarSubSimplexSet_card v k⟩
  let sub0 : F₂ := subFac 0
  have hsub_reach : ∀ k : Fin (m + 2), Relation.ReflTransGen adj₂ sub0 (subFac k) := fun k ↦ by
    by_cases hk : k = 0
    · rw [hk]
    · refine Relation.ReflTransGen.single
        (PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mpr ⟨?_, ?_⟩)
      · exact fun h ↦ hk (stellarSubSimplexSet_injective v h).symm
      · have hinter : stellarSubSimplexSet v 0 ∩ stellarSubSimplexSet v k =
            insert (⊤ : WithTop ι)
              (((Finset.univ.erase 0 ∩ Finset.univ.erase k).image v).image WithTop.some) := by
          ext x
          rw [stellarSubSimplexSet_eq_insert, stellarSubSimplexSet_eq_insert]
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨ht1 | hy, ht2 | hz⟩
            · exact Or.inl ht1
            · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hz
              exact absurd ht1 WithTop.coe_ne_top
            · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
              exact absurd ht2 WithTop.coe_ne_top
            · obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨z, hz', hzy⟩ := Finset.mem_image.mp hz
              obtain rfl := WithTop.coe_injective hzy
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy'
              obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hz'
              obtain rfl := v.injective hji
              exact Or.inr (Finset.mem_image_of_mem _
                (Finset.mem_image_of_mem v (Finset.mem_inter.mpr ⟨hi, hj⟩)))
          · rintro (ht | hy)
            · exact ⟨Or.inl ht, Or.inl ht⟩
            · obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy'
              obtain ⟨h0, hk'⟩ := Finset.mem_inter.mp hi
              exact ⟨Or.inr (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem v h0)),
                Or.inr (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem v hk'))⟩
        rw [hinter, Finset.card_insert_of_notMem (top_notMem_image_some _),
          Finset.card_image_of_injective _ WithTop.coe_injective,
          Finset.card_image_of_injective _ v.injective]
        have h0k : (Finset.univ.erase (0 : Fin (m + 2)) ∩ Finset.univ.erase k).card = m := by
          have hsub0 : Finset.univ.erase (0 : Fin (m + 2)) ∩ Finset.univ.erase k =
              (Finset.univ.erase (0 : Fin (m + 2))).erase k := by
            ext i; simp [Finset.mem_erase, and_comm]
          rw [hsub0, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩),
            Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
          omega
        omega
  let rep : F₁ → F₂ := fun σ ↦
    if h : σ.1 = Finset.univ.image v then sub0
    else ⟨σ.1.image WithTop.some, mem_toPreAbstractSimplicialComplex.mpr
        ((mem_stellarSubdivisionComplex_card_iff hPure
          ((Finset.card_image_of_injective _ WithTop.coe_injective).trans σ.2.2)).mpr
          (Or.inl ⟨σ.1, mem_toPreAbstractSimplicialComplex.mp σ.2.1, h, rfl⟩)),
      (Finset.card_image_of_injective _ WithTop.coe_injective).trans σ.2.2⟩
  have hadj_step : ∀ a b : F₁, adj₁ a b → Relation.ReflTransGen adj₂ (rep a) (rep b) := by
    intro a b hab
    obtain ⟨hne, hcard⟩ := PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mp hab
    have haux : ∀ (x y : F₁), x.1 = Finset.univ.image v → y.1 ≠ Finset.univ.image v →
        PreAbstractSimplicialComplex.RidgeAdjacent (m + 1) x.1 y.1 →
        Relation.ReflTransGen adj₂ sub0 (rep y) := by
      intro x y hx hy hxy
      obtain ⟨-, hxycard⟩ := PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mp hxy
      have hdiff : (x.1 \ y.1).card = 1 := by
        have hu := Finset.card_sdiff_add_card_inter x.1 y.1
        rw [x.2.2, hxycard] at hu; omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff
      have hwx : w ∈ x.1 \ y.1 := hw ▸ Finset.mem_singleton_self w
      obtain ⟨hwx', hwy⟩ := Finset.mem_sdiff.mp hwx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (hx ▸ hwx')
      have hksub : (Finset.univ.erase k).image v ⊆ x.1 ∩ y.1 := fun z hz ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        refine Finset.mem_inter.mpr ⟨hx ▸ Finset.mem_image_of_mem v (Finset.mem_univ i), ?_⟩
        by_contra hiy
        have hmem : v i ∈ x.1 \ y.1 :=
          Finset.mem_sdiff.mpr ⟨hx ▸ Finset.mem_image_of_mem v (Finset.mem_univ i), hiy⟩
        have hik := v.injective (Finset.mem_singleton.mp (hw ▸ hmem))
        exact (Finset.mem_erase.mp hi).1 hik
      have hinter_eq : x.1 ∩ y.1 = (Finset.univ.erase k).image v :=
        (Finset.eq_of_subset_of_card_le hksub (by
          rw [Finset.card_image_of_injective _ v.injective,
            Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin, hxycard]; omega)).symm
      have hadj_ky : adj₂ (subFac k) (rep y) := by
        refine PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mpr ⟨?_, ?_⟩
        · intro h
          have htop : (⊤ : WithTop ι) ∈ (subFac k).1 := by
            dsimp only [subFac]; rw [stellarSubSimplexSet_def]; exact Finset.mem_insert_self _ _
          have htop' : (⊤ : WithTop ι) ∈ (rep y).1 := h ▸ htop
          dsimp only [rep] at htop'
          simp only [hy, ↓reduceDIte] at htop'
          exact top_notMem_image_some _ htop'
        · dsimp only [rep, subFac]
          simp only [hy, ↓reduceDIte]
          have hinter2 : stellarSubSimplexSet v k ∩ y.1.image WithTop.some =
              ((Finset.univ.erase k).image v).image WithTop.some := by
            ext z
            rw [stellarSubSimplexSet_eq_insert, Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨ht | hzm, hzy⟩
              · exact absurd (ht ▸ hzy) (top_notMem_image_some _)
              · obtain ⟨u, huy, rfl⟩ := Finset.mem_image.mp hzm
                exact Finset.mem_image_of_mem _ huy
            · intro hz
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
              have hxy' : u ∈ x.1 ∩ y.1 := hinter_eq ▸ hu
              exact ⟨Or.inr (Finset.mem_image_of_mem _ hu),
                Finset.mem_image_of_mem _ (Finset.mem_inter.mp hxy').2⟩
          rw [hinter2, Finset.card_image_of_injective _ WithTop.coe_injective,
            Finset.card_image_of_injective _ v.injective,
            Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
          omega
      exact (hsub_reach k).trans (Relation.ReflTransGen.single hadj_ky)
    by_cases ha : a.1 = Finset.univ.image v <;> by_cases hb : b.1 = Finset.univ.image v
    · exact absurd (ha.trans hb.symm) hne
    · dsimp only [rep]; simp only [ha, ↓reduceDIte]; exact haux a b ha hb hab
    · dsimp only [rep]; simp only [hb, ↓reduceDIte]
      exact reflTransGen_symm_of_symm (fun _ _ h ↦ h.symm) (haux b a hb ha hab.symm)
    · dsimp only [rep]; simp only [ha, hb, ↓reduceDIte]
      refine Relation.ReflTransGen.single
        (PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mpr ⟨?_, ?_⟩)
      · exact fun h ↦ hne (Finset.image_injective WithTop.coe_injective h)
      · have hinter : a.1.image WithTop.some ∩ b.1.image WithTop.some =
            (a.1 ∩ b.1).image WithTop.some := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_image]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, ⟨w, hw, hwu⟩⟩
            cases WithTop.coe_injective hwu
            exact ⟨_, ⟨hu, hw⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hw⟩, rfl⟩
            exact ⟨⟨u, hu, rfl⟩, ⟨u, hw, rfl⟩⟩
        rw [hinter, Finset.card_image_of_injective _ WithTop.coe_injective, hcard]
  let σ₀_fac : F₁ :=
    ⟨Finset.univ.image v, mem_toPreAbstractSimplicialComplex.mpr hσ₀, card_image_v v⟩
  have hrep_reach : ∀ τ : F₂, Relation.ReflTransGen adj₂ sub0 τ := fun τ ↦ by
    rcases (mem_stellarSubdivisionComplex_card_iff hPure τ.2.2).mp
        (mem_toPreAbstractSimplicialComplex.mp τ.2.1) with
      ⟨σ, hσK, hσne, hσeq⟩ | ⟨k, hk⟩
    · have hσcard : σ.card = m + 2 := by
        have hc := τ.2.2
        rw [hσeq, Finset.card_image_of_injective _ WithTop.coe_injective] at hc
        exact hc
      let σf : F₁ := ⟨σ, mem_toPreAbstractSimplicialComplex.mpr hσK, hσcard⟩
      have hrep_eq : rep σf = τ :=
        Subtype.ext (by dsimp only [rep, σf]; simp only [hσne, ↓reduceDIte]; exact hσeq.symm)
      have h0 : rep σ₀_fac = sub0 :=
        Subtype.ext (by dsimp only [rep, σ₀_fac]; simp only [↓reduceDIte])
      rw [← h0, ← hrep_eq]
      exact reflTransGen_map rep hadj_step (hconn1 σ₀_fac σf)
    · have hτk : τ = subFac k := Subtype.ext hk
      rw [hτk]; exact hsub_reach k
  intro τ₁ τ₂
  exact (reflTransGen_symm_of_symm (fun _ _ h ↦ h.symm) (hrep_reach τ₁)).trans (hrep_reach τ₂)

end RidgeCountsAndPseudomanifold

section FundamentalChainAndOrientability

private lemma cell_vertexEmbedding_eq_of_strictMono_mem {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (σ : RealizationCell K d)
    {f : Fin (d + 1) → ι} (hf : StrictMono f) (hmem : ∀ i : Fin (d + 1), f i ∈ σ.1.1) :
    ⇑σ.vertexEmbedding = f := by
  have h₁ : ⇑σ.vertexEmbedding = ⇑(σ.1.1.orderEmbOfFin σ.2) :=
    Finset.orderEmbOfFin_unique σ.2 (fun i ↦ σ.vertexEmbedding_mem i)
      σ.strictMono_vertexEmbedding
  have h₂ : f = ⇑(σ.1.1.orderEmbOfFin σ.2) := Finset.orderEmbOfFin_unique σ.2 hmem hf
  exact h₁.trans h₂.symm

private def liftTopCell {ι : Type u} [DecidableEq ι] {K : AbstractSimplicialComplex ι} {d : ℕ}
    (σ : RealizationCell K d) : RealizationCell (⊤ : AbstractSimplicialComplex (WithTop ι)) d :=
  ⟨⟨σ.1.1.image WithTop.some, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.image_nonempty.mpr (Finset.card_pos.mp (by rw [σ.2]; omega)))⟩,
    (Finset.card_image_of_injective _ WithTop.coe_injective).trans σ.2⟩

@[simp]
private lemma liftTopCell_val {ι : Type u} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {d : ℕ} (σ : RealizationCell K d) : (liftTopCell σ).1.1 = σ.1.1.image WithTop.some := by rfl

private lemma liftTopCell_injective {ι : Type u} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} :
    Function.Injective (liftTopCell (K := K) (d := d)) :=
  fun _ _ h ↦ RealizationCell.ext
    (Finset.image_injective WithTop.coe_injective (congrArg (fun x ↦ x.1.1) h))

private lemma liftTopCell_vertexEmbedding {ι : Type u} [DecidableEq ι] [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (σ : RealizationCell K d) :
    ⇑(liftTopCell σ).vertexEmbedding = WithTop.some ∘ ⇑σ.vertexEmbedding :=
  cell_vertexEmbedding_eq_of_strictMono_mem (liftTopCell σ)
    (WithTop.coe_strictMono.comp σ.strictMono_vertexEmbedding)
    (fun i ↦ Finset.mem_image_of_mem _ (σ.vertexEmbedding_mem i))

private lemma liftTopCell_face {ι : Type u} [DecidableEq ι] [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (σ : RealizationCell K (d + 1)) (j : Fin (d + 2)) :
    (liftTopCell σ).face j = liftTopCell (σ.face j) := by
  apply RealizationCell.ext
  rw [RealizationCell.face_val, congrFun (liftTopCell_vertexEmbedding σ) j,
    Function.comp_apply, liftTopCell_val, liftTopCell_val, RealizationCell.face_val]
  ext x
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hxne, y, hy, rfl⟩
    exact ⟨y, ⟨fun hyj ↦ hxne (hyj ▸ rfl), hy⟩, rfl⟩
  · rintro ⟨y, ⟨hyne, hy⟩, rfl⟩
    exact ⟨fun hyj ↦ hyne (WithTop.coe_injective hyj), y, hy, rfl⟩

private def inclTopCell {ι : Type u} {K : AbstractSimplicialComplex ι} {d : ℕ}
    (σ : RealizationCell K d) : RealizationCell (⊤ : AbstractSimplicialComplex ι) d :=
  ⟨⟨σ.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.card_pos.mp (by rw [σ.2]; omega))⟩, σ.2⟩

@[simp]
private lemma inclTopCell_val {ι : Type u} {K : AbstractSimplicialComplex ι} {d : ℕ}
    (σ : RealizationCell K d) : (inclTopCell σ).1.1 = σ.1.1 := by rfl

private lemma inclTopCell_injective {ι : Type u} {K : AbstractSimplicialComplex ι} {d : ℕ} :
    Function.Injective (inclTopCell (K := K) (d := d)) :=
  fun _ _ h ↦ RealizationCell.ext (congrArg (fun x ↦ x.1.1) h)

private lemma inclTopCell_vertexEmbedding {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (σ : RealizationCell K d) :
    ⇑(inclTopCell σ).vertexEmbedding = ⇑σ.vertexEmbedding :=
  cell_vertexEmbedding_eq_of_strictMono_mem (inclTopCell σ)
    σ.strictMono_vertexEmbedding (fun i ↦ σ.vertexEmbedding_mem i)

private lemma inclTopCell_face {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (σ : RealizationCell K (d + 1)) (j : Fin (d + 2)) :
    (inclTopCell σ).face j = inclTopCell (σ.face j) := by
  apply RealizationCell.ext
  rw [RealizationCell.face_val, congrFun (inclTopCell_vertexEmbedding σ) j, inclTopCell_val,
    ← RealizationCell.face_val, inclTopCell_val]

private noncomputable def pushTopChainLift {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ) :
    TauCeti.OrderedSimplicialChain K ℤ d →ₗ[ℤ]
      TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex (WithTop ι)) ℤ d :=
  Finsupp.linearCombination ℤ (fun σ ↦ Finsupp.single (liftTopCell σ) (1 : ℤ))

private lemma pushTopChainLift_single {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ) (σ : RealizationCell K d) (a : ℤ) :
    pushTopChainLift K d (Finsupp.single σ a) = Finsupp.single (liftTopCell σ) a := by
  simp [pushTopChainLift, Finsupp.linearCombination_single]

private lemma pushTopChainLift_apply {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ) (c : TauCeti.OrderedSimplicialChain K ℤ d)
    (σ : RealizationCell K d) : pushTopChainLift K d c (liftTopCell σ) = c σ := by
  classical
  conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  rw [Finsupp.finsetSum_apply]
  have hterm : ∀ τ : RealizationCell K d,
      pushTopChainLift K d (Finsupp.single τ (c τ)) (liftTopCell σ) =
        if τ = σ then c σ else 0 := fun τ ↦ by
    rw [pushTopChainLift_single]
    by_cases h : τ = σ
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne (fun heq ↦ h (liftTopCell_injective heq.symm)),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
  simp_rw [hterm]
  by_cases hsup : σ ∈ c.support
  · rw [Finset.sum_ite_eq' c.support σ (fun _ ↦ c σ),
      ite_eq_left_iff.mpr (fun h ↦ absurd hsup h)]
  · have hzero : (∑ x ∈ c.support, if x = σ then c σ else 0) = 0 := by
      rw [Finset.sum_ite_eq' c.support σ (fun _ ↦ c σ)]
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hsup)
    rw [hzero]
    exact (Finsupp.notMem_support_iff.mp hsup).symm

private lemma pushTopChainLift_apply_of_top_mem {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ) (c : TauCeti.OrderedSimplicialChain K ℤ d)
    (τ : RealizationCell (⊤ : AbstractSimplicialComplex (WithTop ι)) d)
    (htop : (⊤ : WithTop ι) ∈ τ.1.1) : pushTopChainLift K d c τ = 0 := by
  classical
  conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [pushTopChainLift_single]
  refine Finsupp.single_eq_of_ne (fun heq ↦ ?_)
  have hmem : (⊤ : WithTop ι) ∈ (liftTopCell σ).1.1 := heq ▸ htop
  exact top_notMem_image_some _ hmem

private lemma pushTopChainLift_boundary {ι : Type u} [DecidableEq ι] [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ) (c : TauCeti.OrderedSimplicialChain K ℤ (d + 1)) :
    pushTopChainLift K d (TauCeti.OrderedSimplicialChain.boundary ℤ d c) =
      TauCeti.OrderedSimplicialChain.boundary ℤ d (pushTopChainLift K (d + 1) c) := by
  refine LinearMap.congr_fun (show
      pushTopChainLift K d ∘ₗ TauCeti.OrderedSimplicialChain.boundary ℤ d =
        TauCeti.OrderedSimplicialChain.boundary ℤ d ∘ₗ pushTopChainLift K (d + 1) from ?_) c
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    TauCeti.OrderedSimplicialChain.boundary_single, map_sum, map_zsmul, pushTopChainLift_single,
    liftTopCell_face]

private noncomputable def pushTopChainIncl {ι : Type u}
    (K : AbstractSimplicialComplex ι) (d : ℕ) :
    TauCeti.OrderedSimplicialChain K ℤ d →ₗ[ℤ]
      TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex ι) ℤ d :=
  Finsupp.linearCombination ℤ (fun σ ↦ Finsupp.single (inclTopCell σ) (1 : ℤ))

private lemma pushTopChainIncl_single {ι : Type u}
    (K : AbstractSimplicialComplex ι) (d : ℕ) (σ : RealizationCell K d) (a : ℤ) :
    pushTopChainIncl K d (Finsupp.single σ a) = Finsupp.single (inclTopCell σ) a := by
  simp [pushTopChainIncl, Finsupp.linearCombination_single]

private lemma pushTopChainIncl_apply {ι : Type u}
    (K : AbstractSimplicialComplex ι) (d : ℕ) (c : TauCeti.OrderedSimplicialChain K ℤ d)
    (σ : RealizationCell K d) : pushTopChainIncl K d c (inclTopCell σ) = c σ := by
  classical
  conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  rw [Finsupp.finsetSum_apply]
  have hterm : ∀ τ : RealizationCell K d,
      pushTopChainIncl K d (Finsupp.single τ (c τ)) (inclTopCell σ) =
        if τ = σ then c σ else 0 := fun τ ↦ by
    rw [pushTopChainIncl_single]
    by_cases h : τ = σ
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne (fun heq ↦ h (inclTopCell_injective heq.symm)),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
  simp_rw [hterm]
  by_cases hsup : σ ∈ c.support
  · rw [Finset.sum_ite_eq' c.support σ (fun _ ↦ c σ),
      ite_eq_left_iff.mpr (fun h ↦ absurd hsup h)]
  · have hzero : (∑ x ∈ c.support, if x = σ then c σ else 0) = 0 := by
      rw [Finset.sum_ite_eq' c.support σ (fun _ ↦ c σ)]
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hsup)
    rw [hzero]
    exact (Finsupp.notMem_support_iff.mp hsup).symm

private lemma pushTopChainIncl_boundary {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ) (c : TauCeti.OrderedSimplicialChain K ℤ (d + 1)) :
    pushTopChainIncl K d (TauCeti.OrderedSimplicialChain.boundary ℤ d c) =
      TauCeti.OrderedSimplicialChain.boundary ℤ d (pushTopChainIncl K (d + 1) c) := by
  refine LinearMap.congr_fun (show
      pushTopChainIncl K d ∘ₗ TauCeti.OrderedSimplicialChain.boundary ℤ d =
        TauCeti.OrderedSimplicialChain.boundary ℤ d ∘ₗ pushTopChainIncl K (d + 1) from ?_) c
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    TauCeti.OrderedSimplicialChain.boundary_single, map_sum, map_zsmul, pushTopChainIncl_single,
    inclTopCell_face]

/-- `stellarSubdivisionChain` preserves integral fundamental `(m + 1)`-chains on weak
`(m + 1)`-pseudomanifolds. -/
theorem isFundamentalChain_stellarSubdivisionChain {ι : Type u} [DecidableEq ι] [LinearOrder ι]
    {m : ℕ} {K₁ : AbstractSimplicialComplex ι}
    {c₁ : TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1)} {v : Fin (m + 2) ↪o ι}
    {hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁}
    (hWeak : K₁.IsWeakPseudomanifold (m + 1)) (hc₁ : K₁.IsFundamentalChain (m + 1) c₁) :
    (stellarSubdivisionComplex K₁ v hσ₀).IsFundamentalChain (m + 1)
      (stellarSubdivisionChain K₁ c₁ v hσ₀) := by
  classical
  let K₂ := stellarSubdivisionComplex K₁ v hσ₀
  let c₂ := stellarSubdivisionChain K₁ c₁ v hσ₀
  have hPure : K₁.toPreAbstractSimplicialComplex.IsPure (m + 1) :=
    (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hWeak).isPure
  rw [AbstractSimplicialComplex.isFundamentalChain_iff] at hc₁ ⊢
  refine ⟨fun σ₂ ↦ ?_, fun ρ hρ ↦ ?_⟩
  · rcases (mem_stellarSubdivisionComplex_card_iff hPure σ₂.2).mp σ₂.1.2 with
      ⟨σ₀, hσ₀K, hσ₀ne, hσ₀eq⟩ | ⟨k, hsub⟩
    · have hcard0 : σ₀.card = m + 2 := by
        have hc := σ₂.2
        rw [hσ₀eq, Finset.card_image_of_injective _ WithTop.coe_injective] at hc
        exact hc
      let σ₁ : RealizationCell K₁ (m + 1) := ⟨⟨σ₀, hσ₀K⟩, hcard0⟩
      rw [stellarSubdivisionChain_apply_ext K₁ c₁ v hσ₀ σ₁ σ₂ hσ₀eq hσ₀ne]
      exact hc₁.1 σ₁
    · rw [stellarSubdivisionChain_apply_sub K₁ c₁ v hσ₀ σ₂ k hsub]
      rcases neg_one_pow_eq_or ℤ ((k : ℕ) + m + 1) with h1 | hm1
      · rcases hc₁.1 (stellarOldCell K₁ v hσ₀) with hc1 | hcm1
        · left; simp [h1, hc1]
        · right; simp [h1, hcm1]
      · rcases hc₁.1 (stellarOldCell K₁ v hσ₀) with hc1 | hcm1
        · right; simp [hm1, hc1]
        · left; simp [hm1, hcm1]
  · let σ₀Cell := stellarOldCell K₁ v hσ₀
    let σ₀Top : RealizationCell (⊤ : AbstractSimplicialComplex (WithTop ι)) (m + 1) :=
      liftTopCell σ₀Cell
    have hlt : ∀ w ∈ σ₀Top.1.1, w < (⊤ : WithTop ι) := fun w hw ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw
      exact WithTop.coe_lt_top u
    let topConeCell := σ₀Top.cone (⊤ : WithTop ι) hlt (by
      rw [TauCeti.AbstractSimplicialComplex.mem_top_iff]
      exact ⟨(⊤ : WithTop ι), @Finset.mem_insert_self _ LinearOrder.toDecidableEq _ _⟩)
    have htop_last : topConeCell.face (Fin.last (m + 2)) = σ₀Top :=
      RealizationCell.face_cone_last σ₀Top (⊤ : WithTop ι) hlt _
    have hemb_old : ⇑σ₀Cell.vertexEmbedding = ⇑v :=
      cell_vertexEmbedding_eq_of_strictMono_mem σ₀Cell v.strictMono
        (fun i ↦ by rw [stellarOldCell_val]; exact Finset.mem_image_of_mem v (Finset.mem_univ i))
    have htop_cast : ∀ k : Fin (m + 2),
        topConeCell.face k.castSucc = inclTopCell (stellarSubCell K₁ v hσ₀ k) := fun k ↦ by
      apply RealizationCell.ext
      rw [RealizationCell.face_cone_castSucc, RealizationCell.cone_val, RealizationCell.face_val,
        congrFun (liftTopCell_vertexEmbedding σ₀Cell) k, Function.comp_apply,
        congrFun hemb_old k, liftTopCell_val, stellarOldCell_val, inclTopCell_val,
        stellarSubCell_val, stellarSubSimplexSet_eq_insert]
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro (rfl | ⟨hne, a, ⟨j, -, rfl⟩, rfl⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨v j, ⟨j, ⟨fun hjk ↦ hne (congrArg WithTop.some (congrArg v hjk)),
            Finset.mem_univ j⟩, rfl⟩, rfl⟩
      · rintro (rfl | ⟨a, ⟨j, hj, rfl⟩, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h ↦ hj.1 (v.injective (WithTop.coe_injective h)),
            v j, ⟨j, Finset.mem_univ j, rfl⟩, rfl⟩
    have hpush_eq : pushTopChainIncl K₂ (m + 1) c₂ =
        pushTopChainLift K₁ (m + 1) c₁ -
          ((-1 : ℤ) ^ (m + 2) * c₁ σ₀Cell) •
            TauCeti.OrderedSimplicialChain.boundary ℤ (m + 1) (Finsupp.single topConeCell 1) := by
      have hbdry_cone :
          ((-1 : ℤ) ^ (m + 2) * c₁ σ₀Cell) •
              TauCeti.OrderedSimplicialChain.boundary ℤ (m + 1) (Finsupp.single topConeCell 1) =
            (∑ k : Fin (m + 2),
              Finsupp.single (inclTopCell (stellarSubCell K₁ v hσ₀ k))
                (-((-1 : ℤ) ^ ((k : ℕ) + m + 1) * c₁ σ₀Cell))) +
            Finsupp.single σ₀Top (c₁ σ₀Cell) := by
        rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_castSucc, smul_add,
          Finset.smul_sum, htop_last, Fin.val_last]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [htop_cast k, smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
            Fin.val_castSucc]
          congr 1
          have hpow : (-1 : ℤ) ^ (m + 2) * (-1 : ℤ) ^ (k : ℕ) =
              -((-1 : ℤ) ^ ((k : ℕ) + m + 1)) := by
            rw [← pow_add, show (m + 2) + (k : ℕ) = ((k : ℕ) + m + 1) + 1 by omega,
              pow_succ, mul_neg_one]
          calc
            (-1 : ℤ) ^ (m + 2) * c₁ σ₀Cell * (-1 : ℤ) ^ (k : ℕ)
              = ((-1 : ℤ) ^ (m + 2) * (-1 : ℤ) ^ (k : ℕ)) * c₁ σ₀Cell := by ring
            _ = -((-1 : ℤ) ^ ((k : ℕ) + m + 1) * c₁ σ₀Cell) := by rw [hpow, neg_mul]
        · rw [smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
          have hsq : (-1 : ℤ) ^ (m + 2) * (-1 : ℤ) ^ (m + 2) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          calc
            Finsupp.single σ₀Top ((-1 : ℤ) ^ (m + 2) * c₁ σ₀Cell * (-1 : ℤ) ^ (m + 2))
              = Finsupp.single σ₀Top (((-1 : ℤ) ^ (m + 2) * (-1 : ℤ) ^ (m + 2)) * c₁ σ₀Cell) := by
                  ring_nf
            _ = Finsupp.single σ₀Top (c₁ σ₀Cell) := by rw [hsq, one_mul]
      have hc₁_split : c₁ = (∑ σ₁ ∈ c₁.support,
          if σ₁.1.1 = Finset.univ.image v then 0 else Finsupp.single σ₁ (c₁ σ₁)) +
          Finsupp.single σ₀Cell (c₁ σ₀Cell) := by
        conv_lhs => rw [← Finsupp.sum_single c₁, Finsupp.sum]
        by_cases hmem : σ₀Cell ∈ c₁.support
        · rw [← Finset.sum_erase_add _ _ hmem]
          congr 1
          have hzero : (if σ₀Cell.1.1 = Finset.univ.image v then (0 :
              TauCeti.OrderedSimplicialChain K₁ ℤ (m + 1))
              else Finsupp.single σ₀Cell (c₁ σ₀Cell)) = 0 := by
            rw [ite_eq_left_iff]
            intro h; exact absurd (stellarOldCell_val K₁ v hσ₀) h
          rw [← Finset.add_sum_erase _ _ hmem, hzero, zero_add]
          refine Finset.sum_congr rfl fun σ₁ hσ₁ ↦ ?_
          have hne : σ₁ ≠ σ₀Cell := (Finset.mem_erase.mp hσ₁).1
          by_cases h : σ₁.1.1 = Finset.univ.image v
          · exact absurd (RealizationCell.ext (h.trans (stellarOldCell_val K₁ v hσ₀).symm)) hne
          · simp [h]
        · rw [Finsupp.notMem_support_iff.mp hmem, Finsupp.single_zero, add_zero]
          refine Finset.sum_congr rfl fun σ₁ hσ₁ ↦ ?_
          have hne : σ₁ ≠ σ₀Cell := fun h ↦ hmem (h ▸ hσ₁)
          by_cases h : σ₁.1.1 = Finset.univ.image v
          · exact absurd (RealizationCell.ext (h.trans (stellarOldCell_val K₁ v hσ₀).symm)) hne
          · simp [h]
      have hpush₁ : pushTopChainLift K₁ (m + 1) c₁ =
          (∑ σ₁ ∈ c₁.support,
            if σ₁.1.1 = Finset.univ.image v then 0
            else Finsupp.single (liftTopCell σ₁) (c₁ σ₁)) +
          Finsupp.single σ₀Top (c₁ σ₀Cell) := by
        conv_lhs => rw [hc₁_split, map_add, map_sum, pushTopChainLift_single]
        congr 1
        refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
        split_ifs <;> simp [pushTopChainLift_single]
      have hpush₂ : pushTopChainIncl K₂ (m + 1) c₂ =
          (∑ σ₁ ∈ c₁.support,
            if σ₁.1.1 = Finset.univ.image v then 0
            else Finsupp.single (liftTopCell σ₁) (c₁ σ₁)) +
          ∑ k : Fin (m + 2),
            Finsupp.single (inclTopCell (stellarSubCell K₁ v hσ₀ k))
              ((-1 : ℤ) ^ ((k : ℕ) + m + 1) * c₁ σ₀Cell) := by
        change pushTopChainIncl K₂ (m + 1) (stellarSubdivisionChain K₁ c₁ v hσ₀) = _
        rw [stellarSubdivisionChain_def, map_add, map_sum, map_sum]
        congr 1
        · refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
          by_cases h : σ₁.1.1 = Finset.univ.image v
          · simp [h]
          · simp only [h, ↓reduceDIte, ↓reduceIte, pushTopChainIncl_single]
            congr 1
            apply RealizationCell.ext
            rw [inclTopCell_val, stellarExtCell_val, liftTopCell_val]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pushTopChainIncl_single]
      have hneg : ∑ k : Fin (m + 2),
          Finsupp.single (inclTopCell (stellarSubCell K₁ v hσ₀ k))
            (-((-1 : ℤ) ^ ((k : ℕ) + m + 1) * c₁ σ₀Cell)) =
          -∑ k : Fin (m + 2),
            Finsupp.single (inclTopCell (stellarSubCell K₁ v hσ₀ k))
              ((-1 : ℤ) ^ ((k : ℕ) + m + 1) * c₁ σ₀Cell) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [Finsupp.single_neg]
      rw [hpush₂, hpush₁, hbdry_cone, hneg]
      abel
    have hbdry_eq : pushTopChainIncl K₂ m (TauCeti.OrderedSimplicialChain.boundary ℤ m c₂) =
        pushTopChainLift K₁ m (TauCeti.OrderedSimplicialChain.boundary ℤ m c₁) := by
      rw [pushTopChainIncl_boundary, hpush_eq, map_sub, map_smul,
        ← pushTopChainLift_boundary]
      have hbb := LinearMap.congr_fun
        (TauCeti.OrderedSimplicialChain.boundary_boundary
          (K := (⊤ : AbstractSimplicialComplex (WithTop ι))) ℤ m)
        (Finsupp.single topConeCell 1)
      rw [LinearMap.comp_apply, LinearMap.zero_apply] at hbb
      rw [hbb, smul_zero, sub_zero]
    have hcard_rho : ρ.1.1.card = m + 1 := by have := ρ.2; omega
    let ρ' : RealizationCell K₂ m := ⟨ρ.1, hcard_rho⟩
    change K₂.outBoundary ℤ (m + 1) c₂ ρ = 0
    have hout : K₂.outBoundary ℤ (m + 1) c₂ ρ =
        TauCeti.OrderedSimplicialChain.boundary ℤ m c₂ ρ' := by
      rw [AbstractSimplicialComplex.outBoundary_succ]; rfl
    rw [hout, ← pushTopChainIncl_apply K₂ m _ ρ', hbdry_eq]
    by_cases htop : (⊤ : WithTop ι) ∈ ρ'.1.1
    · exact pushTopChainLift_apply_of_top_mem K₁ m _ (inclTopCell ρ') htop
    · obtain ⟨ρ₀, hρ₀⟩ := exists_image_some_of_top_notMem htop
      rw [AbstractSimplicialComplex.isInteriorRidge_iff,
        PreAbstractSimplicialComplex.isInteriorRidge_iff,
        PreAbstractSimplicialComplex.isRidge_iff, mem_toPreAbstractSimplicialComplex] at hρ
      have hρ₀K : ρ₀ ∈ K₁ := by
        have hmem := hρ.1.1
        rw [hρ₀, mem_stellarSubdivisionComplex_iff, image_some_mem_stellarSubdivision_iff] at hmem
        exact hmem.1
      have hρ₀card : ρ₀.card = m + 1 := by
        have hc := hcard_rho
        rw [hρ₀, Finset.card_image_of_injective _ WithTop.coe_injective] at hc
        exact hc
      let ρ₁ : RealizationCell K₁ m := ⟨⟨ρ₀, hρ₀K⟩, hρ₀card⟩
      have hcell_eq : inclTopCell ρ' = liftTopCell ρ₁ := RealizationCell.ext hρ₀
      rw [hcell_eq, pushTopChainLift_apply]
      have hridge₂ : K₂.toPreAbstractSimplicialComplex.IsRidge (m + 1) (ρ₀.image WithTop.some) :=
        PreAbstractSimplicialComplex.isRidge_iff.mpr
          ⟨mem_toPreAbstractSimplicialComplex.mpr (hρ₀ ▸ ρ'.1.2), by
            rw [Finset.card_image_of_injective _ WithTop.coe_injective, hρ₀card]⟩
      have henc := incidentFacets_stellarSubdivisionComplex_encard_of_top_notMem hPure hridge₂
      have hint₁ : K₁.IsInteriorRidge (m + 1) ρ₁.1.1 := by
        rw [AbstractSimplicialComplex.isInteriorRidge_iff,
          PreAbstractSimplicialComplex.isInteriorRidge_iff,
          PreAbstractSimplicialComplex.isRidge_iff]
        refine ⟨⟨mem_toPreAbstractSimplicialComplex.mpr ρ₁.1.2, ρ₁.2⟩, ?_⟩
        rw [← henc]; exact hρ₀ ▸ hρ.2
      have hc₁_bdry := hc₁.2 ⟨ρ₁.1, by simp [ρ₁.2]⟩ hint₁
      rw [AbstractSimplicialComplex.outBoundary_succ] at hc₁_bdry
      exact hc₁_bdry

/-- Stellar subdivision preserves orientable `(m + 1)`-pseudomanifolds. -/
theorem isOrientablePseudomanifold_stellarSubdivisionComplex {ι : Type u} [DecidableEq ι]
    [LinearOrder ι] {m : ℕ} {K₁ : AbstractSimplicialComplex ι} (v : Fin (m + 2) ↪o ι)
    {hσ₀ : (Finset.univ.image v : Finset ι) ∈ K₁}
    (hK₁ : K₁.IsOrientablePseudomanifold (m + 1)) :
    (stellarSubdivisionComplex K₁ v hσ₀).IsOrientablePseudomanifold (m + 1) := by
  rw [AbstractSimplicialComplex.isOrientablePseudomanifold_iff] at hK₁ ⊢
  obtain ⟨hweak, hfin, c₁, hc₁⟩ := hK₁
  refine ⟨isWeakPseudomanifold_stellarSubdivisionComplex hweak, ?_,
    stellarSubdivisionChain K₁ c₁ v hσ₀,
    isFundamentalChain_stellarSubdivisionChain hweak hc₁⟩
  rw [stellarSubdivisionComplex_def]
  refine PreAbstractSimplicialComplex.finite_faces_stellarSubdivision ?_
  rw [PreAbstractSimplicialComplex.finite_faces_map_iff_of_injective WithTop.some
    WithTop.coe_injective]
  exact hfin

end FundamentalChainAndOrientability

end Papers.arxiv_2309_01735
