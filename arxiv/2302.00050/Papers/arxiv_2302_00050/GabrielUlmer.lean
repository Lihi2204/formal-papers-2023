module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, Miroslav Husek, Jiri Rosicky,
   Walter Tholen, "Smallness in Topology", arXiv:2302.00050 (arXiv:2302.00050v1),
   https://arxiv.org/abs/2302.00050v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.WithTopology
public import Papers.arxiv_2302_00050.Defs

import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# The Corrected Gabriel–Ulmer Characterization in `Top`

This module formalizes the characterization of finitely generated, finitely presentable,
`λ`-generated, and `λ`-presentable objects in the category `TopCat.{u}` of topological spaces,
following the amended Gabriel–Ulmer proof, together with the explicit counterexample analysis of
the unamended Gabriel–Ulmer topology, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_00050.isFinitelyPresentable_of_finite_discrete`,
  `Papers.arxiv_2302_00050.isCardinalPresentable_of_cardinal_lt_discrete`: discrete spaces of
  finite (respectively `< λ`) cardinality are categorically finitely (respectively `λ`-)
  presentable in `TopCat.{u}`.
- `Papers.arxiv_2302_00050.finsetIndiscreteDiagram`,
  `Papers.arxiv_2302_00050.finsetIndiscreteCocone`,
  `Papers.arxiv_2302_00050.isColimitFinsetIndiscreteCocone`,
  `Papers.arxiv_2302_00050.finite_of_isFinitelyGeneratedObj`: the directed diagram of finite
  indiscrete subsets of `X` has indiscrete colimit `(X, ⊤)` in `TopCat.{u}`, forcing every finitely
  generated space to be finite.
- `Papers.arxiv_2302_00050.gabrielUlmerTop`,
  `Papers.arxiv_2302_00050.gabrielUlmerDiagram`,
  `Papers.arxiv_2302_00050.isColimitGabrielUlmerCocone`,
  `Papers.arxiv_2302_00050.discreteTopology_of_isFinitelyGeneratedObj`: the corrected
  Gabriel–Ulmer topology on `X ⊕ ULift.{u} ℕ` using tail sets `{n | m ≤ n.down}` has indiscrete
  colimit over `Finset (ULift.{u} ℕ)`, forcing every finitely generated space to be discrete.
- `Papers.arxiv_2302_00050.unamendedGabrielUlmerTop`,
  `Papers.arxiv_2302_00050.isOpen_inl_image_unamendedGabrielUlmerColim`,
  `Papers.arxiv_2302_00050.not_continuous_inl_unamendedGabrielUlmerColim`: omitting the tail
  condition makes `Sum.inl '' S` open in every stage and in the colimit, so `Sum.inl` fails to be
  continuous whenever `S` is not open in `X`.
- `Papers.arxiv_2302_00050.isFinitelyGeneratedObj_topCat_iff`,
  `Papers.arxiv_2302_00050.isFinitelyPresentableObj_topCat_iff`,
  `Papers.arxiv_2302_00050.isFinitelyPresentable_topCat_iff`: equivalences with
  `Finite X ∧ DiscreteTopology X`.
- `Papers.arxiv_2302_00050.lambdaGabrielUlmerTop`,
  `Papers.arxiv_2302_00050.isLambdaGeneratedObj_topCat_iff`,
  `Papers.arxiv_2302_00050.isLambdaPresentableObj_topCat_iff`,
  `Papers.arxiv_2302_00050.isCardinalPresentable_topCat_iff`: equivalences with
  `#X < lam ∧ DiscreteTopology X` for every infinite regular cardinal `lam : Cardinal.{u}`.

## Source correspondence

- `arXiv:2302.00050v1`, Proposition 2.3 (, `main.tex:281-295`):
  `isFinitelyPresentable_of_finite_discrete`, `finite_of_isFinitelyGeneratedObj`,
  `gabrielUlmerTop`, `discreteTopology_of_isFinitelyGeneratedObj`,
  `isFinitelyGeneratedObj_topCat_iff`, `isFinitelyPresentableObj_topCat_iff`,
  `isFinitelyPresentable_topCat_iff`.
- `arXiv:2302.00050v1`, Remark 2.4 (`main.tex:297-300`): `unamendedGabrielUlmerTop`,
  `unamendedGabrielUlmerDiagram`, `isOpen_inl_image_unamendedGabrielUlmerColim`,
  `not_continuous_inl_unamendedGabrielUlmerColim`.
- `arXiv:2302.00050v1`, Theorem 2.5 (, `main.tex:306-308`):
  `isCardinalPresentable_of_cardinal_lt_discrete`, `cardinal_lt_of_isLambdaGeneratedObj`,
  `lambdaGabrielUlmerTop`, `discreteTopology_of_isLambdaGeneratedObj`,
  `isLambdaGeneratedObj_topCat_iff`, `isLambdaPresentableObj_topCat_iff`,
  `isCardinalPresentable_topCat_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00050

open CategoryTheory Limits Cardinal
open scoped Topology

universe u

/-! ### Internal `WithTopology`, Sum-Tail Topology, and Poset Colimit Builders -/

private theorem indiscreteTopology_withTopology_top (α : Type u) :
    IndiscreteTopology (WithTopology α ⊤) := by
  refine ⟨eq_top_iff.mpr fun U hU ↦ ?_⟩
  have hpre : IsOpen[⊤] (WithTopology.toTopology ⊤ ⁻¹' U) :=
    (WithTopology.isOpen_iff (⊤ : TopologicalSpace α)).mp hU
  rcases (TopologicalSpace.isOpen_top_iff _).mp hpre with hemp | huniv
  · have hUemp : U = ∅ := by
      ext z
      refine ⟨fun hz ↦ ?_, False.elim⟩
      have hz' : z.ofTopology ∈ WithTopology.toTopology ⊤ ⁻¹' U := hz
      rw [hemp] at hz'
      exact hz'
    exact hUemp ▸ @isOpen_empty _ ⊤
  · have hUuniv : U = Set.univ := by
      ext z
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hz' : z.ofTopology ∈ WithTopology.toTopology ⊤ ⁻¹' U := by
        rw [huniv]
        trivial
      exact hz'
    exact hUuniv ▸ @isOpen_univ _ ⊤

@[instance_reducible]
private def sumRightPredTop {X α : Type u} (S : Set X) (P : Set α → Prop)
    (hinter : ∀ {B₁ B₂ : Set α}, P B₁ → P B₂ → P (B₁ ∩ B₂))
    (hsUnion : ∀ {ℬ : Set (Set α)}, ℬ.Nonempty → (∀ B ∈ ℬ, P B) → P (⋃₀ ℬ)) :
    TopologicalSpace (X ⊕ α) where
  IsOpen U := U = ∅ ∨ U = Set.univ ∨ (Sum.inl ⁻¹' U = S ∧ P (Sum.inr ⁻¹' U))
  isOpen_univ := Or.inr (Or.inl rfl)
  isOpen_inter := by
    rintro U₁ U₂ (rfl | rfl | ⟨hS₁, hP₁⟩) (rfl | rfl | ⟨hS₂, hP₂⟩)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr ⟨by simpa using hS₂, by simpa using hP₂⟩)
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr ⟨by simpa using hS₁, by simpa using hP₁⟩)
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rw [Set.preimage_inter, hS₁, hS₂, Set.inter_self]
      · rw [Set.preimage_inter]
        exact hinter hP₁ hP₂
  isOpen_sUnion := by
    intro 𝒜 h𝒜
    by_cases huniv : Set.univ ∈ 𝒜
    · exact Or.inr (Or.inl (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem huniv)))
    · let 𝒜' : Set (Set (X ⊕ α)) := {V ∈ 𝒜 | V ≠ ∅}
      have hsU : ⋃₀ 𝒜 = ⋃₀ 𝒜' := by
        ext z
        simp only [Set.mem_sUnion, 𝒜', Set.mem_ofPred_eq]
        refine ⟨fun ⟨V, hV, hz⟩ ↦ ⟨V, ⟨hV, ?_⟩, hz⟩, fun ⟨V, ⟨hV, _⟩, hz⟩ ↦ ⟨V, hV, hz⟩⟩
        rintro rfl
        exact hz
      rw [hsU]
      by_cases hne : 𝒜'.Nonempty
      · have hnt : ∀ V ∈ 𝒜', Sum.inl ⁻¹' V = S ∧ P (Sum.inr ⁻¹' V) := by
          intro V ⟨hV𝒜, hVne⟩
          rcases h𝒜 V hV𝒜 with rfl | rfl | hVnt
          · exact False.elim (hVne rfl)
          · exact False.elim (huniv hV𝒜)
          · exact hVnt
        obtain ⟨V₀, hV₀⟩ := hne
        refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · ext x
          simp only [Set.preimage_sUnion, Set.mem_iUnion, exists_prop]
          exact ⟨fun ⟨V, hV, hx⟩ ↦ (hnt V hV).1 ▸ hx,
            fun hxS ↦ ⟨V₀, hV₀, (hnt V₀ hV₀).1.symm ▸ hxS⟩⟩
        · have hpre_sU : Sum.inr ⁻¹' (⋃₀ 𝒜') = ⋃₀ ((fun V ↦ Sum.inr ⁻¹' V) '' 𝒜') := by
            ext a
            simp
          rw [hpre_sU]
          refine hsUnion ⟨Sum.inr ⁻¹' V₀, V₀, hV₀, rfl⟩ ?_
          rintro B ⟨V, hV, rfl⟩
          exact (hnt V hV).2
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.sUnion_empty]
        exact Or.inl rfl

private abbrev withTopologyMap {α β : Type u} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    (f : α → β) (hf : ∀ U : Set β, tβ.IsOpen U → tα.IsOpen (f ⁻¹' U)) :
    TopCat.of (WithTopology α tα) ⟶ TopCat.of (WithTopology β tβ) :=
  TopCat.ofHom
    ⟨fun z ↦ WithTopology.toTopology tβ (f z.ofTopology),
      continuous_def.mpr fun _ hU ↦
        (WithTopology.isOpen_iff tα).mpr (hf _ ((WithTopology.isOpen_iff tβ).mp hU))⟩

private theorem mono_withTopologyMap {α β : Type u} (tα : TopologicalSpace α)
    (tβ : TopologicalSpace β) (f : α → β) (hf : ∀ U : Set β, tβ.IsOpen U → tα.IsOpen (f ⁻¹' U))
    (hinj : Function.Injective f) :
    Mono (withTopologyMap tα tβ f hf) := by
  rw [TopCat.mono_iff_injective]
  intro x y hxy
  have hval : f x.ofTopology = f y.ofTopology := by
    simpa [withTopologyMap] using congrArg WithTopology.ofTopology hxy
  exact WithTopology.ext (hinj hval)

private theorem isOpen_preimage_top {α β : Type u} (tα : TopologicalSpace α) (f : α → β)
    (U : Set β) (hU : (⊤ : TopologicalSpace β).IsOpen U) :
    tα.IsOpen (f ⁻¹' U) := by
  rcases (TopologicalSpace.isOpen_top_iff U).mp hU with rfl | rfl
  · exact @isOpen_empty α tα
  · exact @isOpen_univ α tα

private abbrev subsetIndiscreteDiagram {X : Type u} {I : Type u} [PartialOrder I]
    (sub : I → Set X) (hmono : ∀ ⦃i j : I⦄, i ≤ j → sub i ⊆ sub j) :
    I ⥤ TopCat.{u} where
  obj i := TopCat.of (WithTopology (sub i) ⊤)
  map hij := withTopologyMap ⊤ ⊤ (Set.inclusion (hmono (leOfHom hij)))
    (isOpen_preimage_top ⊤ _)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private theorem diagramIn_mono_subsetIndiscreteDiagram {X : Type u} {I : Type u} [PartialOrder I]
    (sub : I → Set X) (hmono : ∀ ⦃i j : I⦄, i ≤ j → sub i ⊆ sub j) :
    DiagramIn (MorphismProperty.monomorphisms TopCat.{u}) (subsetIndiscreteDiagram sub hmono) := by
  rw [diagramIn_iff]
  intro i j u
  exact mono_withTopologyMap ⊤ ⊤ _ (isOpen_preimage_top ⊤ _)
    (Set.inclusion_injective (hmono (leOfHom u)))

private abbrev subsetIndiscreteCocone {X : Type u} {I : Type u} [PartialOrder I]
    (sub : I → Set X) (hmono : ∀ ⦃i j : I⦄, i ≤ j → sub i ⊆ sub j) :
    Cocone (subsetIndiscreteDiagram sub hmono) where
  pt := TopCat.of (WithTopology X ⊤)
  ι :=
    { app i := withTopologyMap ⊤ ⊤ Subtype.val (isOpen_preimage_top ⊤ _)
      naturality _ _ _ := by ext; rfl }

private noncomputable def isColimitSubsetIndiscreteCocone {X : Type u} {I : Type u}
    [PartialOrder I] [IsDirected I (· ≤ ·)]
    (sub : I → Set X) (hmono : ∀ ⦃i j : I⦄, i ≤ j → sub i ⊆ sub j)
    (hcover : ∀ x : X, ∃ i : I, x ∈ sub i)
    (htop : ∀ V : Set X, (∀ i : I, Disjoint V (sub i) ∨ sub i ⊆ V) → V = ∅ ∨ V = Set.univ) :
    IsColimit (subsetIndiscreteCocone sub hmono) := by
  choose idx hidx using hcover
  have hcompat : ∀ (s : Cocone (subsetIndiscreteDiagram sub hmono)) (i j : I) (x : X)
      (hxi : x ∈ sub i) (hxj : x ∈ sub j),
      s.ι.app i (WithTopology.toTopology ⊤ ⟨x, hxi⟩) =
        s.ι.app j (WithTopology.toTopology ⊤ ⟨x, hxj⟩) := by
    intro s i j x hxi hxj
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have h₁ := ConcreteCategory.congr_hom (s.w (homOfLE hik)) (WithTopology.toTopology ⊤ ⟨x, hxi⟩)
    have h₂ := ConcreteCategory.congr_hom (s.w (homOfLE hjk)) (WithTopology.toTopology ⊤ ⟨x, hxj⟩)
    exact h₁.symm.trans h₂
  refine
    { desc s := TopCat.ofHom
        { toFun z := s.ι.app (idx z.ofTopology)
            (WithTopology.toTopology ⊤ ⟨z.ofTopology, hidx z.ofTopology⟩)
          continuous_toFun := by
            rw [continuous_def]
            intro W hW
            rw [WithTopology.isOpen_iff ⊤]
            let V : Set X :=
              {x : X | s.ι.app (idx x) (WithTopology.toTopology ⊤ ⟨x, hidx x⟩) ∈ W}
            refine (TopologicalSpace.isOpen_top_iff V).mpr (htop V fun i ↦ ?_)
            have hopen_i : IsOpen[⊤] (WithTopology.toTopology ⊤ ⁻¹' (s.ι.app i ⁻¹' W)) :=
              (WithTopology.isOpen_iff (⊤ : TopologicalSpace (sub i))).mp
                (hW.preimage (s.ι.app i).hom.continuous)
            have hpre_eq : (Subtype.val : sub i → X) ⁻¹' V =
                WithTopology.toTopology ⊤ ⁻¹' (s.ι.app i ⁻¹' W) := by
              ext ⟨x, hxi⟩
              exact Iff.of_eq (congrArg (· ∈ W) (hcompat s (idx x) i x (hidx x) hxi))
            rcases (TopologicalSpace.isOpen_top_iff _).mp hopen_i with hemp | huniv
            · left
              rw [Set.disjoint_left]
              intro x hxV hxi
              have hxpre : (⟨x, hxi⟩ : sub i) ∈ (Subtype.val : sub i → X) ⁻¹' V := hxV
              rw [hpre_eq, hemp] at hxpre
              exact hxpre
            · right
              intro x hxi
              have hxpre : (⟨x, hxi⟩ : sub i) ∈ (Subtype.val : sub i → X) ⁻¹' V := by
                rw [hpre_eq, huniv]
                trivial
              exact hxpre }
      fac s i := by
        ext z
        exact hcompat s (idx z.ofTopology.1) i z.ofTopology.1 (hidx z.ofTopology.1) z.ofTopology.2
      uniq s m hm := by
        ext z
        exact congrArg (fun k : _ ⟶ s.pt ↦
          k (WithTopology.toTopology ⊤ ⟨z.ofTopology, hidx z.ofTopology⟩)) (hm (idx z.ofTopology)) }

private abbrev constCarrierDiagram {α : Type u} {I : Type u} [PartialOrder I]
    (τ : I → TopologicalSpace α) (hmono : ∀ ⦃i j : I⦄, i ≤ j → τ i ≤ τ j) :
    I ⥤ TopCat.{u} where
  obj i := TopCat.of (WithTopology α (τ i))
  map hij := withTopologyMap (τ _) (τ _) id (fun U hU ↦ hmono (leOfHom hij) U hU)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private theorem diagramIn_mono_constCarrierDiagram {α : Type u} {I : Type u} [PartialOrder I]
    (τ : I → TopologicalSpace α) (hmono : ∀ ⦃i j : I⦄, i ≤ j → τ i ≤ τ j) :
    DiagramIn (MorphismProperty.monomorphisms TopCat.{u}) (constCarrierDiagram τ hmono) := by
  rw [diagramIn_iff]
  intro i j u
  exact mono_withTopologyMap (τ i) (τ j) id (fun U hU ↦ hmono (leOfHom u) U hU)
    Function.injective_id

private abbrev constCarrierCocone {α : Type u} {I : Type u} [PartialOrder I]
    (τ : I → TopologicalSpace α) (hmono : ∀ ⦃i j : I⦄, i ≤ j → τ i ≤ τ j)
    (τColim : TopologicalSpace α) (hle : ∀ i : I, τ i ≤ τColim) :
    Cocone (constCarrierDiagram τ hmono) where
  pt := TopCat.of (WithTopology α τColim)
  ι :=
    { app i := withTopologyMap (τ i) τColim id (fun U hU ↦ hle i U hU)
      naturality _ _ _ := by ext; rfl }

private noncomputable def isColimitConstCarrierCocone {α : Type u} {I : Type u}
    [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (τ : I → TopologicalSpace α) (hmono : ∀ ⦃i j : I⦄, i ≤ j → τ i ≤ τ j)
    (τColim : TopologicalSpace α) (hle : ∀ i : I, τ i ≤ τColim)
    (hiff : ∀ U : Set α, τColim.IsOpen U ↔ ∀ i : I, (τ i).IsOpen U) :
    IsColimit (constCarrierCocone τ hmono τColim hle) := by
  let i₀ : I := Classical.arbitrary I
  have hcompat : ∀ (s : Cocone (constCarrierDiagram τ hmono)) (i j : I) (a : α),
      s.ι.app i (WithTopology.toTopology (τ i) a) =
        s.ι.app j (WithTopology.toTopology (τ j) a) := by
    intro s i j a
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have h₁ := ConcreteCategory.congr_hom (s.w (homOfLE hik)) (WithTopology.toTopology (τ i) a)
    have h₂ := ConcreteCategory.congr_hom (s.w (homOfLE hjk)) (WithTopology.toTopology (τ j) a)
    exact h₁.symm.trans h₂
  refine
    { desc s := TopCat.ofHom
        { toFun z := s.ι.app i₀ (WithTopology.toTopology (τ i₀) z.ofTopology)
          continuous_toFun := by
            rw [continuous_def]
            intro W hW
            refine (WithTopology.isOpen_iff τColim).mpr ((hiff _).mpr fun i ↦ ?_)
            have hopen_i : (τ i).IsOpen (WithTopology.toTopology (τ i) ⁻¹' (s.ι.app i ⁻¹' W)) :=
              (WithTopology.isOpen_iff (τ i)).mp (hW.preimage (s.ι.app i).hom.continuous)
            have hpre_eq :
                WithTopology.toTopology τColim ⁻¹'
                  ((fun z ↦ s.ι.app i₀ (WithTopology.toTopology (τ i₀) z.ofTopology)) ⁻¹' W) =
                WithTopology.toTopology (τ i) ⁻¹' (s.ι.app i ⁻¹' W) := by
              ext a
              exact Iff.of_eq (congrArg (· ∈ W) (hcompat s i₀ i a))
            rw [hpre_eq]
            exact hopen_i }
      fac s i := by
        ext z
        exact hcompat s i₀ i z.ofTopology
      uniq s m hm := by
        ext z
        exact congrArg (fun k : _ ⟶ s.pt ↦ k (WithTopology.toTopology (τ i₀) z.ofTopology))
          (hm i₀) }

/-! ### Sufficiency of Discrete Cardinality Bounds in `TopCat` -/

/-- Every discrete topological space `X : TopCat.{u}` of cardinality strictly less than an infinite
regular cardinal `lam` is categorically `lam`-presentable in `TopCat.{u}`. -/
theorem isCardinalPresentable_of_cardinal_lt_discrete {lam : Cardinal.{u}}
    {X : TopCat.{u}} (hcard : #X < lam) [Fact lam.IsRegular] [DiscreteTopology X] :
    IsCardinalPresentable.{u} X lam := by
  have hlt : HasCardinalLT (X : Type u) lam := (hasCardinalLT_iff_cardinal_mk_lt X lam).mpr hcard
  have htype : IsCardinalPresentable.{u} (X : Type u) lam := hlt.isCardinalPresentable
  refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
  let cSet : Cocone (F ⋙ forget TopCat.{u}) := (forget TopCat.{u}).mapCocone c
  have hcSet : IsColimit cSet := isColimitOfPreserves (forget TopCat.{u}) hc
  refine ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
  · obtain ⟨j, f₀, hf₀⟩ :=
      IsCardinalPresentable.exists_hom_of_isColimit (κ := lam) hcSet ((forget TopCat.{u}).map g)
    refine ⟨j, TopCat.ofHom ⟨f₀, continuous_of_discreteTopology⟩, ?_⟩
    ext x
    exact ConcreteCategory.congr_hom hf₀ x
  · have hfSet : (forget TopCat.{u}).map f₁ ≫ cSet.ι.app j =
        (forget TopCat.{u}).map f₂ ≫ cSet.ι.app j := by
      change (forget TopCat.{u}).map (f₁ ≫ c.ι.app j) = (forget TopCat.{u}).map (f₂ ≫ c.ι.app j)
      rw [hf]
    obtain ⟨j', a, ha⟩ :=
      IsCardinalPresentable.exists_eq_of_isColimit' (κ := lam) hcSet
        ((forget TopCat.{u}).map f₁) ((forget TopCat.{u}).map f₂) hfSet
    refine ⟨j', a, ?_⟩
    ext x
    exact ConcreteCategory.congr_hom ha x

/-- Every discrete space of cardinality `< lam` is `lam`-presentable over `lam`-directed posets in
`TopCat.{u}`. -/
theorem isLambdaPresentableObj_of_cardinal_lt_discrete {lam : Cardinal.{u}}
    {X : TopCat.{u}} (hcard : #X < lam) [Fact lam.IsRegular] [DiscreteTopology X] :
    IsLambdaPresentableObj.{u} lam X :=
  have : IsCardinalPresentable.{u} X lam := isCardinalPresentable_of_cardinal_lt_discrete hcard
  isLambdaPresentableObj_of_isCardinalPresentable lam

/-- Every discrete space of cardinality `< lam` is `lam`-generated in `TopCat.{u}`. -/
theorem isLambdaGeneratedObj_of_cardinal_lt_discrete {lam : Cardinal.{u}}
    {X : TopCat.{u}} (hcard : #X < lam) [Fact lam.IsRegular] [DiscreteTopology X] :
    IsLambdaGeneratedObj.{u} lam X :=
  (isLambdaPresentableObj_of_cardinal_lt_discrete hcard).isLambdaGeneratedObj

/-- Every finite discrete topological space `X : TopCat.{u}` is categorically finitely presentable
in `TopCat.{u}`. -/
theorem isFinitelyPresentable_of_finite_discrete {X : TopCat.{u}} [Finite X] [DiscreteTopology X] :
    IsFinitelyPresentable.{u} X := by
  have : Fact (ℵ₀ : Cardinal.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  exact isCardinalPresentable_of_cardinal_lt_discrete (Cardinal.mk_lt_aleph0_iff.mpr inferInstance)

/-- Every finite discrete space is finitely presentable over directed posets in `TopCat.{u}`. -/
theorem isFinitelyPresentableObj_of_finite_discrete {X : TopCat.{u}}
    [Finite X] [DiscreteTopology X] :
    IsFinitelyPresentableObj.{u} X :=
  have : IsFinitelyPresentable.{u} X := isFinitelyPresentable_of_finite_discrete
  isFinitelyPresentableObj_of_isFinitelyPresentable

/-- Every finite discrete space is finitely generated in `TopCat.{u}`. -/
theorem isFinitelyGeneratedObj_of_finite_discrete {X : TopCat.{u}}
    [Finite X] [DiscreteTopology X] :
    IsFinitelyGeneratedObj.{u} X :=
  isFinitelyPresentableObj_of_finite_discrete.isFinitelyGeneratedObj

/-! ### Finite Indiscrete Subsets Diagram and Finiteness Necessity -/

/-- The directed diagram of finite subsets `E : Finset X` equipped with the indiscrete topology
`⊤`, connected by monomorphic inclusion maps in `TopCat.{u}`. -/
def finsetIndiscreteDiagram (X : Type u) : Finset X ⥤ TopCat.{u} :=
  subsetIndiscreteDiagram (fun E : Finset X ↦ (↑E : Set X)) (fun _ _ h ↦ Finset.coe_subset.mpr h)

/-- Every stage `(finsetIndiscreteDiagram X).obj E` has the indiscrete topology. -/
theorem indiscreteTopology_finsetIndiscreteDiagram_obj (X : Type u) (E : Finset X) :
    IndiscreteTopology ((finsetIndiscreteDiagram X).obj E) :=
  indiscreteTopology_withTopology_top (↑E : Set X)

/-- All connecting maps in `finsetIndiscreteDiagram X` are monomorphisms in `TopCat.{u}`. -/
theorem diagramIn_monomorphisms_finsetIndiscreteDiagram (X : Type u) :
    DiagramIn (MorphismProperty.monomorphisms TopCat.{u}) (finsetIndiscreteDiagram X) :=
  diagramIn_mono_subsetIndiscreteDiagram (fun E : Finset X ↦ (↑E : Set X))
    (fun _ _ h ↦ Finset.coe_subset.mpr h)

/-- The canonical cocone on `finsetIndiscreteDiagram X` with indiscrete vertex
`WithTopology X ⊤`. -/
def finsetIndiscreteCocone (X : Type u) : Cocone (finsetIndiscreteDiagram X) :=
  subsetIndiscreteCocone (fun E : Finset X ↦ (↑E : Set X)) (fun _ _ h ↦ Finset.coe_subset.mpr h)

/-- The cocone vertex `(finsetIndiscreteCocone X).pt` has the indiscrete topology. -/
theorem indiscreteTopology_finsetIndiscreteCocone_pt (X : Type u) :
    IndiscreteTopology (finsetIndiscreteCocone X).pt :=
  indiscreteTopology_withTopology_top X

/-- A subset `V : Set X` is disjoint from or contains every finite subset of `X` if and only if
`V = ∅` or `V = Set.univ`. -/
theorem forall_finset_disjoint_or_subset_iff {X : Type u} {V : Set X} :
    (∀ E : Finset X, Disjoint V (↑E : Set X) ∨ (↑E : Set X) ⊆ V) ↔ V = ∅ ∨ V = Set.univ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases Set.eq_empty_or_nonempty V with rfl | ⟨a, ha⟩
    · exact Or.inl rfl
    · rcases Set.eq_empty_or_nonempty Vᶜ with hcompl | ⟨b, hb⟩
      · exact Or.inr (Set.compl_empty_iff.mp hcompl)
      · classical
        rcases h {a, b} with hdisj | hsub
        · exact False.elim (Set.disjoint_left.mp hdisj ha (by simp))
        · exact False.elim (hb (hsub (by simp)))
  · rintro (rfl | rfl) E
    · exact Or.inl (by simp)
    · exact Or.inr (Set.subset_univ _)

/-- The indiscrete space `WithTopology X ⊤` is the colimit in `TopCat.{u}` of the directed diagram
`finsetIndiscreteDiagram X` of finite indiscrete subsets of `X`. -/
noncomputable def isColimitFinsetIndiscreteCocone (X : Type u) :
    IsColimit (finsetIndiscreteCocone X) := by
  classical
  exact isColimitSubsetIndiscreteCocone
    (fun E : Finset X ↦ (↑E : Set X))
    (fun _ _ h ↦ Finset.coe_subset.mpr h)
    (fun x ↦ ⟨{x}, by simp⟩)
    (fun _ hV ↦ forall_finset_disjoint_or_subset_iff.mp hV)

/-- Every finitely generated space `X : TopCat.{u}` is finite. -/
theorem finite_of_isFinitelyGeneratedObj {X : TopCat.{u}} (hX : IsFinitelyGeneratedObj.{u} X) :
    Finite X := by
  classical
  rw [isFinitelyGeneratedObj_iff, isFinitelyGeneratedWRT_iff] at hX
  have hfact := hX (Finset X) (finsetIndiscreteDiagram X)
    (diagramIn_monomorphisms_finsetIndiscreteDiagram X)
    (finsetIndiscreteCocone X) (isColimitFinsetIndiscreteCocone X)
  have : IndiscreteTopology (finsetIndiscreteCocone X).pt :=
    indiscreteTopology_finsetIndiscreteCocone_pt X
  let idIndisc : X ⟶ (finsetIndiscreteCocone X).pt :=
    TopCat.ofHom ⟨WithTopology.toTopology ⊤, continuous_of_indiscreteTopology⟩
  obtain ⟨E, g, hg⟩ := hfact.exists_hom idIndisc
  have hinj : Function.Injective (fun x : X ↦ (g x).ofTopology) := by
    intro x y hxy
    have hval : ((g x).ofTopology : X) = ((g y).ofTopology : X) := congrArg Subtype.val hxy
    have hx : ((g x).ofTopology : X) = x :=
      congrArg (fun k : X ⟶ (finsetIndiscreteCocone X).pt ↦ (k x).ofTopology) hg
    have hy : ((g y).ofTopology : X) = y :=
      congrArg (fun k : X ⟶ (finsetIndiscreteCocone X).pt ↦ (k y).ofTopology) hg
    exact hx.symm.trans (hval.trans hy)
  exact Finite.of_injective _ hinj

/-! ### Corrected Gabriel–Ulmer Topology and Discreteness Necessity -/

/-- The corrected Gabriel–Ulmer topology on `X ⊕ ULift.{u} ℕ` associated to `S : Set X` and
`F : Finset (ULift.{u} ℕ)`: the open sets are `∅`, `Set.univ`, and subsets `U` meeting `X` in `S`
and meeting `ULift.{u} ℕ` in a tail `{n | m ≤ n.down}` disjoint from `F`. -/
@[instance_reducible]
def gabrielUlmerTop {X : Type u} (S : Set X) (F : Finset (ULift.{u} ℕ)) :
    TopologicalSpace (X ⊕ ULift.{u} ℕ) :=
  sumRightPredTop S
    (fun B ↦ Disjoint B (↑F : Set (ULift.{u} ℕ)) ∧
      ∃ m : ℕ, B = {n : ULift.{u} ℕ | m ≤ n.down})
    (fun ⟨hF₁, m₁, hm₁⟩ ⟨_, m₂, hm₂⟩ ↦
      ⟨hF₁.mono_left Set.inter_subset_left, max m₁ m₂, by
        ext n
        simp only [hm₁, hm₂, Set.mem_inter_iff, Set.mem_ofPred_eq, max_le_iff]⟩)
    (fun {ℬ} ⟨B₀, hB₀⟩ hℬ ↦ by
      classical
      obtain ⟨_, m₀, hm₀⟩ := hℬ B₀ hB₀
      have hex : ∃ m : ℕ, ∃ B ∈ ℬ, B = {n : ULift.{u} ℕ | m ≤ n.down} := ⟨m₀, B₀, hB₀, hm₀⟩
      obtain ⟨BStar, hBStar, hmStar⟩ := Nat.find_spec hex
      refine ⟨Set.disjoint_sUnion_left.mpr fun B hB ↦ (hℬ B hB).1, Nat.find hex, ?_⟩
      ext n
      simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
      refine ⟨fun ⟨B, hB, hn⟩ ↦ ?_, fun hn ↦ ⟨BStar, hBStar, ?_⟩⟩
      · obtain ⟨m, hm⟩ := (hℬ B hB).2
        have hmn : m ≤ n.down := by simpa [hm] using hn
        exact (Nat.find_min' hex ⟨B, hB, hm⟩).trans hmn
      · rw [hmStar]
        exact hn)

/-- Unfolded equality characterizing open sets in `gabrielUlmerTop S F`. -/
theorem gabrielUlmerTop_isOpen_def {X : Type u} (S : Set X) (F : Finset (ULift.{u} ℕ))
    (U : Set (X ⊕ ULift.{u} ℕ)) :
    (gabrielUlmerTop S F).IsOpen U =
      (U = ∅ ∨ U = Set.univ ∨
        (Sum.inl ⁻¹' U = S ∧
          Disjoint (Sum.inr ⁻¹' U) (↑F : Set (ULift.{u} ℕ)) ∧
          ∃ m : ℕ, Sum.inr ⁻¹' U = {n : ULift.{u} ℕ | m ≤ n.down})) :=
  propext Iff.rfl

/-- Characterization of open sets in the corrected Gabriel–Ulmer topology `gabrielUlmerTop S F`. -/
@[simp]
theorem isOpen_gabrielUlmerTop_iff {X : Type u} {S : Set X} {F : Finset (ULift.{u} ℕ)}
    {U : Set (X ⊕ ULift.{u} ℕ)} :
    (gabrielUlmerTop S F).IsOpen U ↔
      U = ∅ ∨ U = Set.univ ∨
        (Sum.inl ⁻¹' U = S ∧
          Disjoint (Sum.inr ⁻¹' U) (↑F : Set (ULift.{u} ℕ)) ∧
          ∃ m : ℕ, Sum.inr ⁻¹' U = {n : ULift.{u} ℕ | m ≤ n.down}) :=
  Iff.rfl

private theorem gabrielUlmerTop_mono {X : Type u} (S : Set X)
    ⦃F₁ F₂ : Finset (ULift.{u} ℕ)⦄ (hF : F₁ ≤ F₂) :
    gabrielUlmerTop S F₁ ≤ gabrielUlmerTop S F₂ := by
  rintro U (rfl | rfl | ⟨hS, hdisj, hm⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨hS, hdisj.mono_right (Finset.coe_subset.mpr hF), hm⟩)

/-- The directed diagram `F ↦ (X ⊕ ULift.{u} ℕ, gabrielUlmerTop S F)` indexed by
`Finset (ULift.{u} ℕ)` with identity connecting morphisms. -/
def gabrielUlmerDiagram (X : Type u) (S : Set X) : Finset (ULift.{u} ℕ) ⥤ TopCat.{u} :=
  constCarrierDiagram (gabrielUlmerTop S) (gabrielUlmerTop_mono S)

/-- All connecting morphisms of `gabrielUlmerDiagram X S` are monomorphisms in `TopCat.{u}`. -/
theorem diagramIn_monomorphisms_gabrielUlmerDiagram (X : Type u) (S : Set X) :
    DiagramIn (MorphismProperty.monomorphisms TopCat.{u}) (gabrielUlmerDiagram X S) :=
  diagramIn_mono_constCarrierDiagram (gabrielUlmerTop S) (gabrielUlmerTop_mono S)

/-- The indiscrete cocone on `gabrielUlmerDiagram X S` with vertex
`WithTopology (X ⊕ ULift.{u} ℕ) ⊤`. -/
def gabrielUlmerCocone (X : Type u) (S : Set X) : Cocone (gabrielUlmerDiagram X S) :=
  constCarrierCocone (gabrielUlmerTop S) (gabrielUlmerTop_mono S) ⊤ (fun _ ↦ le_top)

/-- A subset `U : Set (X ⊕ ULift.{u} ℕ)` is open in `gabrielUlmerTop S F` for every finite subset
`F : Finset (ULift.{u} ℕ)` if and only if `U = ∅` or `U = Set.univ`. -/
theorem forall_isOpen_gabrielUlmerTop_iff {X : Type u} {S : Set X}
    {U : Set (X ⊕ ULift.{u} ℕ)} :
    (∀ F : Finset (ULift.{u} ℕ), (gabrielUlmerTop S F).IsOpen U) ↔
      U = ∅ ∨ U = Set.univ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases h ∅ with rfl | rfl | ⟨_, _, m, hm⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases h {ULift.up m} with rfl | rfl | ⟨_, hdisj, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have hmem : ULift.up m ∈ Sum.inr ⁻¹' U := by simp [hm]
        exact False.elim (Set.disjoint_left.mp hdisj hmem (by simp))
  · rintro (rfl | rfl) F
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

/-- The indiscrete space `WithTopology (X ⊕ ULift.{u} ℕ) ⊤` is the colimit in `TopCat.{u}` of the
corrected Gabriel–Ulmer diagram `gabrielUlmerDiagram X S`. -/
noncomputable def isColimitGabrielUlmerCocone (X : Type u) (S : Set X) :
    IsColimit (gabrielUlmerCocone X S) := by
  classical
  exact isColimitConstCarrierCocone (gabrielUlmerTop S) (gabrielUlmerTop_mono S) ⊤
    (fun _ ↦ le_top)
    (fun U ↦ (TopologicalSpace.isOpen_top_iff U).trans forall_isOpen_gabrielUlmerTop_iff.symm)

/-- Every finitely generated space `X : TopCat.{u}` has the discrete topology. -/
theorem discreteTopology_of_isFinitelyGeneratedObj {X : TopCat.{u}}
    (hX : IsFinitelyGeneratedObj.{u} X) :
    DiscreteTopology X := by
  classical
  rw [discreteTopology_iff_forall_isOpen]
  rw [isFinitelyGeneratedObj_iff, isFinitelyGeneratedWRT_iff] at hX
  intro S
  have hfact := hX (Finset (ULift.{u} ℕ)) (gabrielUlmerDiagram X S)
    (diagramIn_monomorphisms_gabrielUlmerDiagram X S)
    (gabrielUlmerCocone X S) (isColimitGabrielUlmerCocone X S)
  have : IndiscreteTopology (gabrielUlmerCocone X S).pt :=
    indiscreteTopology_withTopology_top (X ⊕ ULift.{u} ℕ)
  let inlMap : X ⟶ (gabrielUlmerCocone X S).pt :=
    TopCat.ofHom ⟨fun x ↦ WithTopology.toTopology ⊤ (Sum.inl x), continuous_of_indiscreteTopology⟩
  obtain ⟨F, g, hg⟩ := hfact.exists_hom inlMap
  have hg_eq : ∀ x : X, (g x).ofTopology = Sum.inl x := fun x ↦
    congrArg (fun k : X ⟶ (gabrielUlmerCocone X S).pt ↦ (k x).ofTopology) hg
  let m : ℕ := F.sup ULift.down + 1
  let U₀ : Set (X ⊕ ULift.{u} ℕ) := {z | Sum.elim (· ∈ S) (fun n ↦ m ≤ n.down) z}
  have hU₀ : (gabrielUlmerTop S F).IsOpen U₀ := by
    refine Or.inr (Or.inr ⟨rfl, Set.disjoint_left.mpr fun k hkU hkF ↦ ?_, m, rfl⟩)
    have hmk : m ≤ k.down := hkU
    have hkm : k.down ≤ F.sup ULift.down := Finset.le_sup (f := ULift.down) hkF
    omega
  let U : Set ((gabrielUlmerDiagram X S).obj F) := WithTopology.ofTopology ⁻¹' U₀
  have hU_open : IsOpen U := (WithTopology.isOpen_iff (gabrielUlmerTop S F)).mpr hU₀
  have hpre : g ⁻¹' U = S := by
    ext x
    change (g x).ofTopology ∈ U₀ ↔ x ∈ S
    simp [hg_eq x, U₀]
  exact hpre ▸ hU_open.preimage g.hom.continuous

/-- A topological space `X : TopCat.{u}` is finitely generated in `TopCat.{u}` if and only if it is
finite and discrete. -/
theorem isFinitelyGeneratedObj_topCat_iff {X : TopCat.{u}} :
    IsFinitelyGeneratedObj.{u} X ↔ Finite X ∧ DiscreteTopology X :=
  ⟨fun h ↦ ⟨finite_of_isFinitelyGeneratedObj h, discreteTopology_of_isFinitelyGeneratedObj h⟩,
    fun ⟨_, _⟩ ↦ isFinitelyGeneratedObj_of_finite_discrete⟩

/-- A topological space `X : TopCat.{u}` is finitely presentable over directed posets in
`TopCat.{u}` if and only if it is finite and discrete. -/
theorem isFinitelyPresentableObj_topCat_iff {X : TopCat.{u}} :
    IsFinitelyPresentableObj.{u} X ↔ Finite X ∧ DiscreteTopology X :=
  ⟨fun h ↦ isFinitelyGeneratedObj_topCat_iff.mp h.isFinitelyGeneratedObj,
    fun ⟨_, _⟩ ↦ isFinitelyPresentableObj_of_finite_discrete⟩

/-- A topological space `X : TopCat.{u}` is categorically finitely presentable in `TopCat.{u}` if
and only if it is finite and discrete. -/
theorem isFinitelyPresentable_topCat_iff {X : TopCat.{u}} :
    IsFinitelyPresentable.{u} X ↔ Finite X ∧ DiscreteTopology X :=
  ⟨fun h ↦
      have : IsFinitelyPresentable.{u} X := h
      isFinitelyPresentableObj_topCat_iff.mp isFinitelyPresentableObj_of_isFinitelyPresentable,
    fun ⟨_, _⟩ ↦ isFinitelyPresentable_of_finite_discrete⟩

/-! ### Unamended Gabriel–Ulmer Topology Counterexample -/

/-- The unamended Gabriel–Ulmer topology on `X ⊕ ULift.{u} ℕ` omitting the tail requirement on
`ULift.{u} ℕ`: a subset `U` is open if and only if `U = ∅`, `U = Set.univ`, or
`Sum.inl ⁻¹' U = S` and `Sum.inr ⁻¹' U` is disjoint from `F`. -/
@[instance_reducible]
def unamendedGabrielUlmerTop {X : Type u} (S : Set X) (F : Finset (ULift.{u} ℕ)) :
    TopologicalSpace (X ⊕ ULift.{u} ℕ) :=
  sumRightPredTop S
    (fun B ↦ Disjoint B (↑F : Set (ULift.{u} ℕ)))
    (fun hF₁ _ ↦ hF₁.mono_left Set.inter_subset_left)
    (fun _ hℬ ↦ Set.disjoint_sUnion_left.mpr hℬ)

/-- Unfolded equality characterizing open sets in `unamendedGabrielUlmerTop S F`. -/
theorem unamendedGabrielUlmerTop_isOpen_def {X : Type u} (S : Set X) (F : Finset (ULift.{u} ℕ))
    (U : Set (X ⊕ ULift.{u} ℕ)) :
    (unamendedGabrielUlmerTop S F).IsOpen U =
      (U = ∅ ∨ U = Set.univ ∨
        (Sum.inl ⁻¹' U = S ∧ Disjoint (Sum.inr ⁻¹' U) (↑F : Set (ULift.{u} ℕ)))) :=
  propext Iff.rfl

/-- Characterization of open sets in the unamended Gabriel–Ulmer topology
`unamendedGabrielUlmerTop S F`. -/
@[simp]
theorem isOpen_unamendedGabrielUlmerTop_iff {X : Type u} {S : Set X} {F : Finset (ULift.{u} ℕ)}
    {U : Set (X ⊕ ULift.{u} ℕ)} :
    (unamendedGabrielUlmerTop S F).IsOpen U ↔
      U = ∅ ∨ U = Set.univ ∨
        (Sum.inl ⁻¹' U = S ∧ Disjoint (Sum.inr ⁻¹' U) (↑F : Set (ULift.{u} ℕ))) :=
  Iff.rfl

/-- In the unamended Gabriel–Ulmer topology, `Sum.inl '' S` is open at every stage `F`. -/
theorem isOpen_inl_image_unamendedGabrielUlmerTop {X : Type u} (S : Set X)
    (F : Finset (ULift.{u} ℕ)) :
    (unamendedGabrielUlmerTop S F).IsOpen (Sum.inl '' S) := by
  refine Or.inr (Or.inr ⟨Set.preimage_image_eq S Sum.inl_injective, ?_⟩)
  have hempty : Sum.inr ⁻¹' (Sum.inl '' S : Set (X ⊕ ULift.{u} ℕ)) = ∅ := by
    ext n
    simp
  simp [hempty]

private theorem unamendedGabrielUlmerTop_mono {X : Type u} (S : Set X)
    ⦃F₁ F₂ : Finset (ULift.{u} ℕ)⦄ (hF : F₁ ≤ F₂) :
    unamendedGabrielUlmerTop S F₁ ≤ unamendedGabrielUlmerTop S F₂ := by
  rintro U (rfl | rfl | ⟨hS, hdisj⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨hS, hdisj.mono_right (Finset.coe_subset.mpr hF)⟩)

/-- The directed diagram `F ↦ (X ⊕ ULift.{u} ℕ, unamendedGabrielUlmerTop S F)` indexed by
`Finset (ULift.{u} ℕ)` with identity connecting morphisms. -/
def unamendedGabrielUlmerDiagram (X : Type u) (S : Set X) : Finset (ULift.{u} ℕ) ⥤ TopCat.{u} :=
  constCarrierDiagram (unamendedGabrielUlmerTop S) (unamendedGabrielUlmerTop_mono S)

/-- All connecting morphisms of `unamendedGabrielUlmerDiagram X S` are monomorphisms in
`TopCat.{u}`. -/
theorem diagramIn_monomorphisms_unamendedGabrielUlmerDiagram (X : Type u) (S : Set X) :
    DiagramIn (MorphismProperty.monomorphisms TopCat.{u}) (unamendedGabrielUlmerDiagram X S) :=
  diagramIn_mono_constCarrierDiagram (unamendedGabrielUlmerTop S) (unamendedGabrielUlmerTop_mono S)

/-- The colimit topological space `X ⊕ ULift.{u} ℕ` equipped with the supremum topology
`⨆ F, unamendedGabrielUlmerTop S F` over all `F : Finset (ULift.{u} ℕ)`. -/
abbrev UnamendedGabrielUlmerColim (X : Type u) (S : Set X) : Type u :=
  WithTopology (X ⊕ ULift.{u} ℕ) (⨆ F : Finset (ULift.{u} ℕ), unamendedGabrielUlmerTop S F)

/-- The colimit cocone of `unamendedGabrielUlmerDiagram X S` with vertex
`TopCat.of (UnamendedGabrielUlmerColim X S)`. -/
def unamendedGabrielUlmerColimCocone (X : Type u) (S : Set X) :
    Cocone (unamendedGabrielUlmerDiagram X S) :=
  constCarrierCocone (unamendedGabrielUlmerTop S) (unamendedGabrielUlmerTop_mono S)
    (⨆ F, unamendedGabrielUlmerTop S F) (fun F ↦ le_iSup (unamendedGabrielUlmerTop S) F)

/-- `unamendedGabrielUlmerColimCocone X S` is a colimit cocone of
`unamendedGabrielUlmerDiagram X S` in `TopCat.{u}`. -/
noncomputable def isColimitUnamendedGabrielUlmerColimCocone (X : Type u) (S : Set X) :
    IsColimit (unamendedGabrielUlmerColimCocone X S) := by
  classical
  exact isColimitConstCarrierCocone (unamendedGabrielUlmerTop S) (unamendedGabrielUlmerTop_mono S)
    (⨆ F, unamendedGabrielUlmerTop S F) (fun F ↦ le_iSup (unamendedGabrielUlmerTop S) F)
    (fun _ ↦ isOpen_iSup_iff)

/-- The image of `S` under `Sum.inl` is open in the colimit space
`UnamendedGabrielUlmerColim X S` of the unamended Gabriel–Ulmer diagram. -/
theorem isOpen_inl_image_unamendedGabrielUlmerColim (X : Type u) (S : Set X) :
    IsOpen (WithTopology.ofTopology ⁻¹' (Sum.inl '' S) : Set (UnamendedGabrielUlmerColim X S)) := by
  rw [WithTopology.isOpen_iff (⨆ F, unamendedGabrielUlmerTop S F), isOpen_iSup_iff]
  intro F
  exact isOpen_inl_image_unamendedGabrielUlmerTop S F

/-- Whenever `S : Set X` is nonempty, the colimit `UnamendedGabrielUlmerColim X S` of the unamended
Gabriel–Ulmer diagram is not indiscrete. -/
theorem not_indiscreteTopology_unamendedGabrielUlmerColim {X : Type u} {S : Set X}
    (hS : S.Nonempty) :
    ¬ IndiscreteTopology (UnamendedGabrielUlmerColim X S) := by
  intro hind
  have hopen := (IndiscreteTopology.isOpen_iff
    (WithTopology.ofTopology ⁻¹' (Sum.inl '' S) : Set (UnamendedGabrielUlmerColim X S))).mp
    (isOpen_inl_image_unamendedGabrielUlmerColim X S)
  rcases hopen with hemp | huniv
  · obtain ⟨x, hx⟩ := hS
    have hmem : (WithTopology.toTopology (⨆ F, unamendedGabrielUlmerTop S F) (Sum.inl x) :
        UnamendedGabrielUlmerColim X S) ∈ WithTopology.ofTopology ⁻¹' (Sum.inl '' S) :=
      ⟨x, hx, rfl⟩
    rw [hemp] at hmem
    exact hmem
  · have hmem : (WithTopology.toTopology (⨆ F, unamendedGabrielUlmerTop S F)
        (Sum.inr (ULift.up 0)) : UnamendedGabrielUlmerColim X S) ∈
        WithTopology.ofTopology ⁻¹' (Sum.inl '' S) := by
      rw [huniv]
      trivial
    rcases hmem with ⟨x, _, hcontra⟩
    exact Sum.inl_ne_inr hcontra

/-- Whenever `S : Set X` is not open in `X : TopCat.{u}`, the canonical inclusion `Sum.inl` from
`X` into the colimit space `UnamendedGabrielUlmerColim X S` of the unamended Gabriel–Ulmer diagram
fails to be continuous. -/
theorem not_continuous_inl_unamendedGabrielUlmerColim {X : TopCat.{u}} {S : Set X}
    (hS : ¬ IsOpen S) :
    ¬ Continuous (fun x : X ↦
      (WithTopology.toTopology (⨆ F, unamendedGabrielUlmerTop S F) (Sum.inl x) :
        UnamendedGabrielUlmerColim X S)) := by
  intro hcont
  apply hS
  have hopen := (isOpen_inl_image_unamendedGabrielUlmerColim X S).preimage hcont
  have hpre :
      (fun x : X ↦
          (WithTopology.toTopology (⨆ F, unamendedGabrielUlmerTop S F) (Sum.inl x) :
            UnamendedGabrielUlmerColim X S)) ⁻¹'
        (WithTopology.ofTopology ⁻¹' (Sum.inl '' S)) = S := by
    ext x
    simp [Sum.inl_injective.eq_iff]
  exact hpre ▸ hopen

/-! ### Cardinal Generalization for Infinite Regular Cardinals -/

/-- The poset of subsets of `α` of cardinality strictly less than `lam`, ordered by inclusion. -/
abbrev SmallSetPoset (lam : Cardinal.{u}) (α : Type u) : Type u :=
  {E : Set α // #E < lam}

/-- For every infinite regular cardinal `lam`, `SmallSetPoset lam α` is a `lam`-directed poset. -/
theorem isLambdaDirectedPoset_smallSetPoset (lam : Cardinal.{u}) [Fact lam.IsRegular]
    (α : Type u) :
    IsLambdaDirectedPoset lam (SmallSetPoset lam α) := by
  rw [isLambdaDirectedPoset_iff]
  intro 𝒮 h𝒮
  let U : Set α := ⋃ s : 𝒮, s.1.1
  have hU : #U < lam := by
    rw [← hasCardinalLT_iff_cardinal_mk_lt]
    exact hasCardinalLT_iUnion (fun s : 𝒮 ↦ s.1.1)
      ((hasCardinalLT_iff_cardinal_mk_lt 𝒮 lam).mpr h𝒮)
      (fun s ↦ (hasCardinalLT_iff_cardinal_mk_lt s.1.1 lam).mpr s.1.2)
  exact ⟨⟨U, hU⟩, fun e he ↦ Set.subset_iUnion (fun s : 𝒮 ↦ s.1.1) ⟨e, he⟩⟩

private theorem directed_and_nonempty_smallSetPoset (lam : Cardinal.{u}) [Fact lam.IsRegular]
    (α : Type u) :
    IsDirected (SmallSetPoset lam α) (· ≤ ·) ∧ Nonempty (SmallSetPoset lam α) := by
  have hreg : lam.IsRegular := Fact.out
  refine ⟨⟨fun a b ↦ ?_⟩, ⟨⟨∅, by simp [hreg.pos]⟩⟩⟩
  have hab : #(a.1 ∪ b.1 : Set α) < lam := by
    rw [← hasCardinalLT_iff_cardinal_mk_lt]
    exact hasCardinalLT_union hreg.aleph0_le
      ((hasCardinalLT_iff_cardinal_mk_lt a.1 lam).mpr a.2)
      ((hasCardinalLT_iff_cardinal_mk_lt b.1 lam).mpr b.2)
  exact ⟨⟨a.1 ∪ b.1, hab⟩, Set.subset_union_left, Set.subset_union_right⟩

/-- Every `lam`-generated space `X : TopCat.{u}` (for an infinite regular cardinal `lam`) has
cardinality strictly less than `lam`. -/
theorem cardinal_lt_of_isLambdaGeneratedObj {lam : Cardinal.{u}}
    {X : TopCat.{u}} (hX : IsLambdaGeneratedObj.{u} lam X) [Fact lam.IsRegular] :
    #X < lam := by
  have hreg : lam.IsRegular := Fact.out
  obtain ⟨hdir, _⟩ := directed_and_nonempty_smallSetPoset lam X
  let D : SmallSetPoset lam X ⥤ TopCat.{u} :=
    subsetIndiscreteDiagram (fun E : SmallSetPoset lam X ↦ E.1) (fun _ _ h ↦ h)
  let c : Cocone D := subsetIndiscreteCocone (fun E : SmallSetPoset lam X ↦ E.1) (fun _ _ h ↦ h)
  have hc : IsColimit c := by
    refine @isColimitSubsetIndiscreteCocone X (SmallSetPoset lam X) _ hdir
      (fun E ↦ E.1) (fun _ _ h ↦ h)
      (fun x ↦ ⟨⟨{x}, (hasCardinalLT_iff_cardinal_mk_lt _ _).mp
        (hasCardinalLT_of_finite ({x} : Set X) lam hreg.aleph0_le)⟩, Set.mem_singleton x⟩)
      (fun V hV ↦ ?_)
    rcases Set.eq_empty_or_nonempty V with rfl | ⟨a, ha⟩
    · exact Or.inl rfl
    · rcases Set.eq_empty_or_nonempty Vᶜ with hcompl | ⟨b, hb⟩
      · exact Or.inr (Set.compl_empty_iff.mp hcompl)
      · have hab : #({a, b} : Set X) < lam :=
          (hasCardinalLT_iff_cardinal_mk_lt _ _).mp
            (hasCardinalLT_of_finite ({a, b} : Set X) lam hreg.aleph0_le)
        rcases hV ⟨{a, b}, hab⟩ with hdisj | hsub
        · exact False.elim (Set.disjoint_left.mp hdisj ha (by simp))
        · exact False.elim (hb (hsub (by simp)))
  rw [isLambdaGeneratedObj_iff, isLambdaGeneratedWRT_iff] at hX
  have hfact := hX (SmallSetPoset lam X) (isLambdaDirectedPoset_smallSetPoset lam X) D
    (diagramIn_mono_subsetIndiscreteDiagram (fun E : SmallSetPoset lam X ↦ E.1) (fun _ _ h ↦ h))
    c hc
  have : IndiscreteTopology c.pt := indiscreteTopology_withTopology_top X
  let idIndisc : X ⟶ c.pt :=
    TopCat.ofHom ⟨WithTopology.toTopology ⊤, continuous_of_indiscreteTopology⟩
  obtain ⟨E, g, hg⟩ := hfact.exists_hom idIndisc
  have hinj : Function.Injective (fun x : X ↦ (g x).ofTopology) := by
    intro x y hxy
    have hval : ((g x).ofTopology : X) = ((g y).ofTopology : X) := congrArg Subtype.val hxy
    have hx : ((g x).ofTopology : X) = x :=
      congrArg (fun k : X ⟶ c.pt ↦ (k x).ofTopology) hg
    have hy : ((g y).ofTopology : X) = y :=
      congrArg (fun k : X ⟶ c.pt ↦ (k y).ofTopology) hg
    exact hx.symm.trans (hval.trans hy)
  exact (Cardinal.mk_le_of_injective hinj).trans_lt E.2

/-- The cardinal-generalized Gabriel–Ulmer topology on `X ⊕ lam.ord.ToType` associated to
`S : Set X` and `F : Set lam.ord.ToType`, whose non-trivial open sets meet `X` in `S` and meet
`lam.ord.ToType` in an ordinal tail `{ξ | α ≤ ξ}` disjoint from `F`. -/
@[instance_reducible]
def lambdaGabrielUlmerTop (lam : Cardinal.{u}) {X : Type u} (S : Set X)
    (F : Set lam.ord.ToType) :
    TopologicalSpace (X ⊕ lam.ord.ToType) :=
  sumRightPredTop S
    (fun B ↦ Disjoint B F ∧ ∃ α : lam.ord.ToType, B = {ξ : lam.ord.ToType | α ≤ ξ})
    (fun ⟨hF₁, α₁, hα₁⟩ ⟨_, α₂, hα₂⟩ ↦
      ⟨hF₁.mono_left Set.inter_subset_left, max α₁ α₂, by
        ext ξ
        simp only [hα₁, hα₂, Set.mem_inter_iff, Set.mem_ofPred_eq, max_le_iff]⟩)
    (fun {ℬ} ⟨B₀, hB₀⟩ hℬ ↦ by
      obtain ⟨_, α₀, hα₀⟩ := hℬ B₀ hB₀
      let T : Set lam.ord.ToType :=
        {α : lam.ord.ToType | ∃ B ∈ ℬ, B = {ξ : lam.ord.ToType | α ≤ ξ}}
      have hTne : T.Nonempty := ⟨α₀, B₀, hB₀, hα₀⟩
      let αMin : lam.ord.ToType := wellFounded_lt.min T hTne
      obtain ⟨BMin, hBMin, hαMin⟩ := wellFounded_lt.min_mem T hTne
      refine ⟨Set.disjoint_sUnion_left.mpr fun B hB ↦ (hℬ B hB).1, αMin, ?_⟩
      ext ξ
      simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
      refine ⟨fun ⟨B, hB, hξ⟩ ↦ ?_, fun hξ ↦ ⟨BMin, hBMin, ?_⟩⟩
      · obtain ⟨α, hα⟩ := (hℬ B hB).2
        have hmemT : α ∈ T := ⟨B, hB, hα⟩
        have hαξ : α ≤ ξ := by simpa [hα] using hξ
        exact (not_lt.mp (wellFounded_lt.not_lt_min T hmemT)).trans hαξ
      · rw [hαMin]
        exact hξ)

/-- Unfolded equality characterizing open sets in `lambdaGabrielUlmerTop lam S F`. -/
theorem lambdaGabrielUlmerTop_isOpen_def (lam : Cardinal.{u}) {X : Type u} (S : Set X)
    (F : Set lam.ord.ToType) (U : Set (X ⊕ lam.ord.ToType)) :
    (lambdaGabrielUlmerTop lam S F).IsOpen U =
      (U = ∅ ∨ U = Set.univ ∨
        (Sum.inl ⁻¹' U = S ∧
          Disjoint (Sum.inr ⁻¹' U) F ∧
          ∃ α : lam.ord.ToType, Sum.inr ⁻¹' U = {ξ : lam.ord.ToType | α ≤ ξ})) :=
  propext Iff.rfl

/-- Characterization of open sets in the cardinal-generalized Gabriel–Ulmer topology
`lambdaGabrielUlmerTop lam S F`. -/
@[simp]
theorem isOpen_lambdaGabrielUlmerTop_iff {lam : Cardinal.{u}} {X : Type u} {S : Set X}
    {F : Set lam.ord.ToType} {U : Set (X ⊕ lam.ord.ToType)} :
    (lambdaGabrielUlmerTop lam S F).IsOpen U ↔
      U = ∅ ∨ U = Set.univ ∨
        (Sum.inl ⁻¹' U = S ∧
          Disjoint (Sum.inr ⁻¹' U) F ∧
          ∃ α : lam.ord.ToType, Sum.inr ⁻¹' U = {ξ : lam.ord.ToType | α ≤ ξ}) :=
  Iff.rfl

private theorem lambdaGabrielUlmerTop_mono (lam : Cardinal.{u}) {X : Type u} (S : Set X)
    ⦃F₁ F₂ : SmallSetPoset lam lam.ord.ToType⦄ (hF : F₁ ≤ F₂) :
    lambdaGabrielUlmerTop lam S F₁.1 ≤ lambdaGabrielUlmerTop lam S F₂.1 := by
  rintro U (rfl | rfl | ⟨hS, hdisj, hα⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨hS, hdisj.mono_right hF, hα⟩)

/-- The `lam`-directed diagram `F ↦ (X ⊕ lam.ord.ToType, lambdaGabrielUlmerTop lam S F.1)` indexed
by `SmallSetPoset lam lam.ord.ToType` with identity connecting morphisms. -/
def lambdaGabrielUlmerDiagram (lam : Cardinal.{u}) (X : Type u) (S : Set X) :
    SmallSetPoset lam lam.ord.ToType ⥤ TopCat.{u} :=
  constCarrierDiagram (fun F : SmallSetPoset lam lam.ord.ToType ↦ lambdaGabrielUlmerTop lam S F.1)
    (lambdaGabrielUlmerTop_mono lam S)

/-- Every `lam`-generated space `X : TopCat.{u}` (for an infinite regular cardinal `lam`) has the
discrete topology. -/
theorem discreteTopology_of_isLambdaGeneratedObj {lam : Cardinal.{u}}
    {X : TopCat.{u}} (hX : IsLambdaGeneratedObj.{u} lam X) [Fact lam.IsRegular] :
    DiscreteTopology X := by
  have hreg : lam.IsRegular := Fact.out
  obtain ⟨hdir, hne⟩ := directed_and_nonempty_smallSetPoset lam lam.ord.ToType
  rw [discreteTopology_iff_forall_isOpen]
  rw [isLambdaGeneratedObj_iff, isLambdaGeneratedWRT_iff] at hX
  intro S
  let c : Cocone (lambdaGabrielUlmerDiagram lam X S) :=
    constCarrierCocone
      (fun F : SmallSetPoset lam lam.ord.ToType ↦ lambdaGabrielUlmerTop lam S F.1)
      (lambdaGabrielUlmerTop_mono lam S) ⊤ (fun _ ↦ le_top)
  have hc : IsColimit c := by
    refine @isColimitConstCarrierCocone (X ⊕ lam.ord.ToType) (SmallSetPoset lam lam.ord.ToType)
      _ hdir hne
      (fun F ↦ lambdaGabrielUlmerTop lam S F.1) (lambdaGabrielUlmerTop_mono lam S)
      ⊤ (fun _ ↦ le_top) fun U ↦ (TopologicalSpace.isOpen_top_iff U).trans ?_
    refine ⟨fun hU F ↦ ?_, fun hU ↦ ?_⟩
    · rcases hU with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases hU ⟨∅, by simp [hreg.pos]⟩ with rfl | rfl | ⟨_, _, α, hα⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have hα_card : #({α} : Set lam.ord.ToType) < lam :=
          (hasCardinalLT_iff_cardinal_mk_lt _ _).mp
            (hasCardinalLT_of_finite ({α} : Set lam.ord.ToType) lam hreg.aleph0_le)
        rcases hU ⟨{α}, hα_card⟩ with rfl | rfl | ⟨_, hdisj, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · have hmem : α ∈ Sum.inr ⁻¹' U := by simp [hα]
          exact False.elim (Set.disjoint_left.mp hdisj hmem (Set.mem_singleton α))
  have hfact := hX (SmallSetPoset lam lam.ord.ToType)
    (isLambdaDirectedPoset_smallSetPoset lam lam.ord.ToType)
    (lambdaGabrielUlmerDiagram lam X S)
    (diagramIn_mono_constCarrierDiagram
      (fun F : SmallSetPoset lam lam.ord.ToType ↦ lambdaGabrielUlmerTop lam S F.1)
      (lambdaGabrielUlmerTop_mono lam S))
    c hc
  have : IndiscreteTopology c.pt :=
    indiscreteTopology_withTopology_top (X ⊕ lam.ord.ToType)
  let inlMap : X ⟶ c.pt :=
    TopCat.ofHom ⟨fun x ↦ WithTopology.toTopology ⊤ (Sum.inl x), continuous_of_indiscreteTopology⟩
  obtain ⟨F, g, hg⟩ := hfact.exists_hom inlMap
  have hg_eq : ∀ x : X, (g x).ofTopology = Sum.inl x := fun x ↦
    congrArg (fun k : X ⟶ c.pt ↦ (k x).ofTopology) hg
  have hlt : #F.1 < Order.cof lam.ord.ToType := by
    rw [Ordinal.cof_toType, hreg.cof_ord]
    exact F.2
  have hncof : ¬ IsCofinal F.1 := fun hcf ↦ not_le_of_gt hlt (Order.cof_le hcf)
  simp only [IsCofinal, not_forall, not_exists, not_and, not_le] at hncof
  obtain ⟨α, hα⟩ := hncof
  let U₀ : Set (X ⊕ lam.ord.ToType) := {z | Sum.elim (· ∈ S) (fun ξ ↦ α ≤ ξ) z}
  have hU₀ : (lambdaGabrielUlmerTop lam S F.1).IsOpen U₀ := by
    refine Or.inr (Or.inr ⟨rfl, Set.disjoint_left.mpr fun ξ hξU hξF ↦ ?_, α, rfl⟩)
    exact not_lt_of_ge hξU (hα ξ hξF)
  let U : Set ((lambdaGabrielUlmerDiagram lam X S).obj F) := WithTopology.ofTopology ⁻¹' U₀
  have hU_open : IsOpen U := (WithTopology.isOpen_iff (lambdaGabrielUlmerTop lam S F.1)).mpr hU₀
  have hpre : g ⁻¹' U = S := by
    ext x
    change (g x).ofTopology ∈ U₀ ↔ x ∈ S
    simp [hg_eq x, U₀]
  exact hpre ▸ hU_open.preimage g.hom.continuous

/-- For every infinite regular cardinal `lam`, a topological space `X : TopCat.{u}` is
`lam`-generated in `TopCat.{u}` if and only if `#X < lam` and `X` is discrete. -/
theorem isLambdaGeneratedObj_topCat_iff (lam : Cardinal.{u}) [Fact lam.IsRegular]
    {X : TopCat.{u}} :
    IsLambdaGeneratedObj.{u} lam X ↔ #X < lam ∧ DiscreteTopology X :=
  ⟨fun h ↦ ⟨cardinal_lt_of_isLambdaGeneratedObj h, discreteTopology_of_isLambdaGeneratedObj h⟩,
    fun ⟨hcard, hdisc⟩ ↦ @isLambdaGeneratedObj_of_cardinal_lt_discrete lam X hcard _ hdisc⟩

/-- For every infinite regular cardinal `lam`, a topological space `X : TopCat.{u}` is
`lam`-presentable over `lam`-directed posets in `TopCat.{u}` if and only if `#X < lam` and `X` is
discrete. -/
theorem isLambdaPresentableObj_topCat_iff (lam : Cardinal.{u}) [Fact lam.IsRegular]
    {X : TopCat.{u}} :
    IsLambdaPresentableObj.{u} lam X ↔ #X < lam ∧ DiscreteTopology X :=
  ⟨fun h ↦ (isLambdaGeneratedObj_topCat_iff lam).mp h.isLambdaGeneratedObj,
    fun ⟨hcard, hdisc⟩ ↦ @isLambdaPresentableObj_of_cardinal_lt_discrete lam X hcard _ hdisc⟩

/-- For every infinite regular cardinal `lam`, a topological space `X : TopCat.{u}` is
categorically `lam`-presentable in `TopCat.{u}` if and only if `#X < lam` and `X` is discrete. -/
theorem isCardinalPresentable_topCat_iff (lam : Cardinal.{u}) [Fact lam.IsRegular]
    {X : TopCat.{u}} :
    IsCardinalPresentable.{u} X lam ↔ #X < lam ∧ DiscreteTopology X :=
  ⟨fun h ↦
      have : IsCardinalPresentable.{u} X lam := h
      (isLambdaPresentableObj_topCat_iff lam).mp
        (isLambdaPresentableObj_of_isCardinalPresentable lam),
    fun ⟨hcard, hdisc⟩ ↦ @isCardinalPresentable_of_cardinal_lt_discrete lam X hcard _ hdisc⟩

end Papers.arxiv_2302_00050
