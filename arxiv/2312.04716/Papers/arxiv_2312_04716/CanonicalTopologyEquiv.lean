module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo J. Dubuc, "From Yoneda to Topoi
   morphisms", arXiv:2312.04716 (v1), https://arxiv.org/abs/2312.04716v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Papers.arxiv_2312_04716.ToposPrelims
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda

/-!
# Canonical Topology Dense-Subsite and Sheaf Equivalences

Formalization of the dense-subsite property of the canonical functor
`canonicalFunctor K : D ⥤ Sheaf K (Type u)` and the canonical topology / canonical pretopology
self-sheaf equivalences for a Grothendieck topos `Z` from Eduardo J. Dubuc,
*From Yoneda to Topoi morphisms*, `arXiv:2312.04716v1`.

## Main declarations

* `Papers.arxiv_2312_04716.canonicalFunctor_isDenseSubsite_canonicalTopology`
* `Papers.arxiv_2312_04716.canonicalTopologyEquiv`
* `Papers.arxiv_2312_04716.canonicalTopologyEquiv_inverse_iso`
* `Papers.arxiv_2312_04716.canonicalPretopologyEquiv`

## Source correspondence

* `main.tex` (`arXiv:2312.04716v1`), and `\label{itself}`:
  `canonicalFunctor_isDenseSubsite_canonicalTopology`, `canonicalTopologyEquiv`,
  `canonicalTopologyEquiv_inverse_iso`, `canonicalPretopologyEquiv`.

## Formalization Notes

None.
-/

public section

universe u u' u₁ u₂ v₁ v₂

namespace Papers.arxiv_2312_04716

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite

section CanonicalTopologyEquiv

private noncomputable def canonicalHomEquiv {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} {X : C} {F : Sheaf J (Type u)} :
    ((canonicalFunctor J).obj X ⟶ F) ≃ F.obj.obj (op X) :=
  ((sheafificationAdjunction J (Type u)).homEquiv (CategoryTheory.yoneda.obj X) F).trans
    CategoryTheory.yonedaEquiv

private lemma canonicalHomEquiv_map {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} {X Y : C} {F : Sheaf J (Type u)} (f : X ⟶ Y)
    (α : (canonicalFunctor J).obj Y ⟶ F) :
    canonicalHomEquiv ((canonicalFunctor J).map f ≫ α) =
      F.obj.map f.op (canonicalHomEquiv α) := by
  dsimp [canonicalHomEquiv]
  rw [Adjunction.homEquiv_naturality_left]
  exact (CategoryTheory.yonedaEquiv_naturality _ f).symm

private lemma coverByImage_canonicalFunctor_isSheafFor {D : Type u} [SmallCategory D]
    (K : GrothendieckTopology D) (ℱ 𝒢 : Sheaf K (Type u)) :
    (Sieve.coverByImage (canonicalFunctor K) ℱ).arrows.IsSheafFor
      (CategoryTheory.yoneda.obj 𝒢) := by
  intro x hx
  have hcol : IsColimit ((presheafToSheaf K (Type u)).mapCocone
      (Functor.Elements.yonedaCocone ℱ.obj)) :=
    isColimitOfPreserves (presheafToSheaf K (Type u))
      (Functor.Elements.isColimitYonedaCocone ℱ.obj)
  let ι : ∀ p : ℱ.obj.Elementsᵒᵖ, (canonicalFunctor K).obj p.unop.obj.unop ⟶ ℱ := fun p =>
    (presheafToSheaf K (Type u)).map
      ((Functor.Elements.yonedaCocone ℱ.obj).ι.app p) ≫
      (sheafification_comp_inclusion_iso K).hom.app ℱ
  let c : Cocone (((Functor.Elements.π ℱ.obj).leftOp ⋙ CategoryTheory.yoneda) ⋙
      presheafToSheaf K (Type u)) :=
    { pt := 𝒢
      ι :=
        { app := fun p => x (ι p) ⟨p.unop.obj.unop, 𝟙 _, ι p, (Category.id_comp _).symm⟩
          naturality := fun p₁ p₂ f => by
            dsimp
            rw [Category.comp_id]
            have hw := (Functor.Elements.yonedaCocone ℱ.obj).w f
            have hmap : (presheafToSheaf K (Type u)).map (CategoryTheory.yoneda.map f.unop.1.unop) ≫
                (presheafToSheaf K (Type u)).map
                  ((Functor.Elements.yonedaCocone ℱ.obj).ι.app p₂) =
                (presheafToSheaf K (Type u)).map
                  ((Functor.Elements.yonedaCocone ℱ.obj).ι.app p₁) := by
              rw [← Functor.map_comp]
              exact congrArg (presheafToSheaf K (Type u)).map hw
            have hfac : (canonicalFunctor K).map f.unop.1.unop ≫ ι p₂ =
                𝟙 ((canonicalFunctor K).obj p₁.unop.obj.unop) ≫ ι p₁ := by
              rw [Category.id_comp]
              change ((presheafToSheaf K (Type u)).map
                  (CategoryTheory.yoneda.map f.unop.1.unop) ≫
                  (presheafToSheaf K (Type u)).map
                    ((Functor.Elements.yonedaCocone ℱ.obj).ι.app p₂)) ≫
                  (sheafification_comp_inclusion_iso K).hom.app ℱ = _
              rw [hmap]
            have heq := hx ((canonicalFunctor K).map f.unop.1.unop)
              (𝟙 ((canonicalFunctor K).obj p₁.unop.obj.unop))
              (f₁ := ι p₂) (f₂ := ι p₁)
              ⟨p₂.unop.obj.unop, 𝟙 _, ι p₂, (Category.id_comp _).symm⟩
              ⟨p₁.unop.obj.unop, 𝟙 _, ι p₁, (Category.id_comp _).symm⟩ hfac
            change (canonicalFunctor K).map f.unop.1.unop ≫ x (ι p₂) _ =
              𝟙 ((canonicalFunctor K).obj p₁.unop.obj.unop) ≫ x (ι p₁) _ at heq
            have heq' : (canonicalFunctor K).map f.unop.1.unop ≫
                x (ι p₂) ⟨p₂.unop.obj.unop, 𝟙 _, ι p₂, (Category.id_comp _).symm⟩ =
              x (ι p₁) ⟨p₁.unop.obj.unop, 𝟙 _, ι p₁, (Category.id_comp _).symm⟩ := by
              simpa [Category.id_comp] using heq
            exact heq' } }
  let α : ℱ ⟶ 𝒢 := (sheafification_comp_inclusion_iso K).inv.app ℱ ≫ hcol.desc c
  refine ⟨α, ?_, ?_⟩
  · rintro ℋ f ⟨d, lift, map, rfl⟩
    have hfac : ∀ u : (canonicalFunctor K).obj d ⟶ ℱ, u ≫ α =
        x u ⟨d, 𝟙 _, u, Category.id_comp _⟩ := by
      intro u
      let p : ℱ.obj.Elementsᵒᵖ :=
        op (Functor.elementsMk _ (op d) (canonicalHomEquiv u))
      have hu : ι p = u := by
        dsimp [ι, p, canonicalHomEquiv]
        rw [Equiv.symm_apply_apply, Adjunction.homEquiv_unit]
        dsimp
        rw [Functor.map_comp, Category.assoc]
        have hnat : (presheafToSheaf K (Type u)).map u.hom ≫
            (sheafificationAdjunction K (Type u)).counit.app ℱ =
            (sheafificationAdjunction K (Type u)).counit.app
              ((presheafToSheaf K (Type u)).obj (CategoryTheory.yoneda.obj d)) ≫ u :=
          (sheafificationAdjunction K (Type u)).counit.naturality u
        rw [hnat, (sheafificationAdjunction K (Type u)).left_triangle_components_assoc]
      calc u ≫ α
          = ι p ≫ ((sheafification_comp_inclusion_iso K).inv.app ℱ ≫ hcol.desc c) := by
            rw [hu]
        _ = (presheafToSheaf K (Type u)).map
              ((Functor.Elements.yonedaCocone ℱ.obj).ι.app p) ≫ hcol.desc c := by
            dsimp only [ι]
            rw [Category.assoc, Iso.hom_inv_id_app_assoc]
        _ = c.ι.app p := hcol.fac c p
        _ = x u ⟨d, 𝟙 _, u, Category.id_comp _⟩ := by
            dsimp [c]
            congr 1
    have hmap := hfac map
    have hcompat := hx (𝟙 ℋ) lift (f₁ := lift ≫ map) (f₂ := map)
      ⟨d, lift, map, rfl⟩ ⟨d, 𝟙 _, map, Category.id_comp _⟩ (by simp)
    dsimp at hcompat ⊢
    rw [Category.id_comp] at hcompat
    rw [Category.assoc, hmap, ← hcompat]
  · intro β hβ
    have hdesc : (sheafification_comp_inclusion_iso K).hom.app ℱ ≫ β = hcol.desc c := by
      refine hcol.hom_ext fun p => ?_
      rw [← Category.assoc, hcol.fac]
      exact hβ (ι p) ⟨p.unop.obj.unop, 𝟙 _, ι p, (Category.id_comp _).symm⟩
    calc β
        = (sheafification_comp_inclusion_iso K).inv.app ℱ ≫
            (sheafification_comp_inclusion_iso K).hom.app ℱ ≫ β := by
          rw [Iso.inv_hom_id_app_assoc]
      _ = α := by rw [hdesc]

private lemma hom_ext_of_canonicalFunctor {D : Type u} [SmallCategory D]
    (K : GrothendieckTopology D) {ℱ 𝒢 : Sheaf K (Type u)} {f g : ℱ ⟶ 𝒢}
    (h : ∀ (d : D) (u : (canonicalFunctor K).obj d ⟶ ℱ), u ≫ f = u ≫ g) :
    f = g := by
  refine ((coverByImage_canonicalFunctor_isSheafFor K ℱ 𝒢).isSeparatedFor).ext ?_
  rintro ℋ w ⟨d, lift, map, rfl⟩
  dsimp
  rw [Category.assoc, Category.assoc, h d map]

private lemma coverByImage_canonicalFunctor_mem_canonicalTopology {D : Type u} [SmallCategory D]
    (K : GrothendieckTopology D) (ℱ : Sheaf K (Type u)) :
    Sieve.coverByImage (canonicalFunctor K) ℱ ∈
      Sheaf.canonicalTopology (Sheaf K (Type u)) ℱ := by
  refine Sheaf.mem_finestTopology_of_forall_isSheafFor ?_
  rintro _ ⟨𝒢, rfl⟩ ℋ f
  refine Presieve.isSheafFor_subsieve_aux (CategoryTheory.yoneda.obj 𝒢)
    (S := Sieve.coverByImage (canonicalFunctor K) ℋ)
    (fun T g ⟨d, lift, map, hfac⟩ => ⟨d, lift, map ≫ f, by rw [← Category.assoc, hfac]⟩)
    (coverByImage_canonicalFunctor_isSheafFor K ℋ 𝒢)
    fun T g _ => ?_
  intro x h₁ h₂ hx₁ hx₂
  refine ((coverByImage_canonicalFunctor_isSheafFor K T 𝒢).isSeparatedFor).ext ?_
  rintro 𝒦 w ⟨d, lift, map, rfl⟩
  have hmem : ((Sieve.coverByImage (canonicalFunctor K) ℋ).pullback g) (lift ≫ map) := by
    rw [Sieve.pullback_apply]
    exact ⟨d, lift, map ≫ g, by simp⟩
  exact (hx₁ (lift ≫ map) hmem).trans (hx₂ (lift ≫ map) hmem).symm

private lemma canonicalHomEquiv_canonicalMap {D : Type u} [SmallCategory D]
    (K : GrothendieckTopology D) {d₀ d₂ : D} (t : d₀ ⟶ d₂) :
    canonicalHomEquiv ((canonicalFunctor K).map t) =
      (CategoryTheory.toSheafify K (CategoryTheory.yoneda.obj d₂)).app (op d₀) t := by
  dsimp [canonicalHomEquiv]
  rw [Adjunction.homEquiv_unit]
  dsimp
  rw [← CategoryTheory.toSheafify_naturality (J := K) (CategoryTheory.yoneda.map t)]
  dsimp [CategoryTheory.yonedaEquiv]
  simp

private lemma canonicalFunctor_imageSieve_mem {D : Type u} [SmallCategory D]
    (K : GrothendieckTopology D) {d₁ d₂ : D}
    (f : (canonicalFunctor K).obj d₁ ⟶ (canonicalFunctor K).obj d₂) :
    (canonicalFunctor K).imageSieve f ∈ K d₁ := by
  let P := CategoryTheory.yoneda.obj d₂
  let s : (CategoryTheory.sheafify K P).obj (op d₁) := canonicalHomEquiv f
  have : Presheaf.IsLocallySurjective K (CategoryTheory.toSheafify K P) :=
    (K.W_toSheafify P).isLocallySurjective
  refine K.superset_covering ?_
    (Presheaf.imageSieve_mem K (CategoryTheory.toSheafify K P) s)
  rintro d₀ i ⟨t, ht⟩
  refine ⟨t, canonicalHomEquiv.injective ?_⟩
  rw [canonicalHomEquiv_map, canonicalHomEquiv_canonicalMap]
  exact ht

private lemma canonicalFunctor_equalizer_mem {D : Type u} [SmallCategory D]
    (K : GrothendieckTopology D) {d₁ d₂ : D} (f₁ f₂ : d₁ ⟶ d₂)
    (h : (canonicalFunctor K).map f₁ = (canonicalFunctor K).map f₂) :
    Sieve.equalizer f₁ f₂ ∈ K d₁ := by
  let P := CategoryTheory.yoneda.obj d₂
  have : Presheaf.IsLocallyInjective K (CategoryTheory.toSheafify K P) :=
    (K.W_toSheafify P).isLocallyInjective
  have heq : (CategoryTheory.toSheafify K P).app (op d₁) f₁ =
      (CategoryTheory.toSheafify K P).app (op d₁) f₂ := by
    rw [← canonicalHomEquiv_canonicalMap, ← canonicalHomEquiv_canonicalMap, h]
  refine K.superset_covering ?_
    (Presheaf.equalizerSieve_mem K (CategoryTheory.toSheafify K P) f₁ f₂ heq)
  intro d₀ i hi
  exact hi

private lemma canonicalFunctor_coverPreserving_canonicalTopology {D : Type u} [SmallCategory D]
    (K : GrothendieckTopology D) :
    CoverPreserving K (Sheaf.canonicalTopology (Sheaf K (Type u))) (canonicalFunctor K) where
  cover_preserve {d S} hS := by
    refine Sheaf.mem_finestTopology_of_forall_isSheafFor ?_
    rintro _ ⟨𝒢, rfl⟩ ℱ α
    let T : Sieve ℱ := (S.functorPushforward (canonicalFunctor K)).pullback α
    have hRu : ∀ {d' : D} (u : (canonicalFunctor K).obj d' ⟶ ℱ),
        (T.pullback u).functorPullback (canonicalFunctor K) ∈ K d' := by
      intro d' u
      let R₁ := (canonicalFunctor K).imageSieve (u ≫ α)
      have hR₁ : R₁ ∈ K d' := canonicalFunctor_imageSieve_mem K (u ≫ α)
      let B : ∀ ⦃Y : D⦄ ⦃i : Y ⟶ d'⦄, R₁ i → Sieve Y := fun _ _ hi =>
        S.pullback hi.choose
      have hB : Sieve.bind R₁.arrows B ∈ K d' :=
        K.bind_covering hR₁ fun Y i hi => K.pullback_stable hi.choose hS
      refine K.superset_covering ?_ hB
      rintro d₀ _ ⟨d₁, j, i, hi, hj, rfl⟩
      change T ((canonicalFunctor K).map (j ≫ i) ≫ u)
      rw [Sieve.pullback_apply]
      let l : d₁ ⟶ d := hi.choose
      have hl : (canonicalFunctor K).map l = (canonicalFunctor K).map i ≫ u ≫ α := hi.choose_spec
      refine ⟨d₀, j ≫ l, 𝟙 ((canonicalFunctor K).obj d₀), hj, ?_⟩
      calc (canonicalFunctor K).map (j ≫ i) ≫ u ≫ α
          = (canonicalFunctor K).map j ≫ (canonicalFunctor K).map i ≫ u ≫ α := by
            rw [Functor.map_comp, Category.assoc]
        _ = (canonicalFunctor K).map j ≫ (canonicalFunctor K).map l := by rw [hl]
        _ = 𝟙 ((canonicalFunctor K).obj d₀) ≫ (canonicalFunctor K).map (j ≫ l) := by
            rw [Category.id_comp, Functor.map_comp]
    intro x hx
    let amalg : ∀ {d' : D} (u : (canonicalFunctor K).obj d' ⟶ ℱ),
        (canonicalFunctor K).obj d' ⟶ 𝒢 := fun {d'} u =>
      let Ru := (T.pullback u).functorPullback (canonicalFunctor K)
      let y : Presieve.FamilyOfElements 𝒢.obj Ru.arrows := fun d₀ k hk =>
        canonicalHomEquiv (x ((canonicalFunctor K).map k ≫ u) hk)
      have hy : y.Compatible := by
        intro Y₁ Y₂ Z g₁ g₂ k₁ k₂ hk₁ hk₂ hcomm
        have hmap : (canonicalFunctor K).map g₁ ≫ ((canonicalFunctor K).map k₁ ≫ u) =
            (canonicalFunctor K).map g₂ ≫ ((canonicalFunctor K).map k₂ ≫ u) := by
          simp only [← Functor.map_comp_assoc, hcomm]
        have hxeq := hx ((canonicalFunctor K).map g₁) ((canonicalFunctor K).map g₂)
          hk₁ hk₂ hmap
        dsimp [y]
        rw [← canonicalHomEquiv_map, ← canonicalHomEquiv_map]
        exact congrArg canonicalHomEquiv hxeq
      let h𝒢 := ((isSheaf_iff_isSheaf_of_type K 𝒢.obj).1 𝒢.property) Ru (hRu u)
      canonicalHomEquiv.symm (h𝒢.amalgamate y hy)
    have hamalg_spec : ∀ {d' : D} (u : (canonicalFunctor K).obj d' ⟶ ℱ)
        {d₀ : D} (k : d₀ ⟶ d') (hk : T ((canonicalFunctor K).map k ≫ u)),
        (canonicalFunctor K).map k ≫ amalg u = x ((canonicalFunctor K).map k ≫ u) hk := by
      intro d' u d₀ k hk
      apply canonicalHomEquiv.injective
      rw [canonicalHomEquiv_map]
      dsimp [amalg]
      rw [Equiv.apply_symm_apply]
      exact (((isSheaf_iff_isSheaf_of_type K 𝒢.obj).1 𝒢.property)
        ((T.pullback u).functorPullback (canonicalFunctor K)) (hRu u)).valid_glue _ k hk
    have hamalg_T : ∀ {d' : D} (u : (canonicalFunctor K).obj d' ⟶ ℱ) (hu : T u),
        amalg u = x u hu := by
      intro d' u hu
      have hk : T ((canonicalFunctor K).map (𝟙 d') ≫ u) := by simpa using hu
      have h := hamalg_spec u (𝟙 d') hk
      have hxeq := hx (𝟙 ((canonicalFunctor K).obj d')) (𝟙 ((canonicalFunctor K).obj d'))
        hk hu (by simp)
      dsimp at hxeq
      rw [Category.id_comp, Category.id_comp] at hxeq
      have h1 : (canonicalFunctor K).map (𝟙 d') ≫ amalg u = amalg u := by simp
      exact h1.symm.trans (h.trans hxeq)
    have hamalg_map : ∀ {d₀ d' : D} (h : d₀ ⟶ d') (u : (canonicalFunctor K).obj d' ⟶ ℱ),
        (canonicalFunctor K).map h ≫ amalg u = amalg ((canonicalFunctor K).map h ≫ u) := by
      intro d₀ d' h u
      let R' := ((T.pullback ((canonicalFunctor K).map h ≫ u)).functorPullback
        (canonicalFunctor K)) ⊓
        (((T.pullback u).functorPullback (canonicalFunctor K)).pullback h)
      have hR' : R' ∈ K d₀ :=
        K.intersection_covering (hRu _) (K.pullback_stable h (hRu u))
      apply canonicalHomEquiv.injective
      refine (((isSheaf_iff_isSheaf_of_type K 𝒢.obj).1 𝒢.property).isSeparated R' hR').ext ?_
      intro d₁ k ⟨hk₁, hk₂⟩
      have hk₂' : T ((canonicalFunctor K).map (k ≫ h) ≫ u) := by
        simpa [Sieve.pullback_apply] using hk₂
      rw [← canonicalHomEquiv_map, ← canonicalHomEquiv_map, ← Category.assoc,
        ← Functor.map_comp, hamalg_spec u (k ≫ h) hk₂',
        hamalg_spec ((canonicalFunctor K).map h ≫ u) k hk₁]
      have hxeq := hx (𝟙 ((canonicalFunctor K).obj d₁)) (𝟙 ((canonicalFunctor K).obj d₁))
        hk₂' hk₁ (by simp)
      dsimp at hxeq
      rw [Category.id_comp, Category.id_comp] at hxeq
      exact congrArg canonicalHomEquiv hxeq
    have hamalg_compat : ∀ {ℋ : Sheaf K (Type u)} {d₁ d₂ : D}
        (g₁ : ℋ ⟶ (canonicalFunctor K).obj d₁) (g₂ : ℋ ⟶ (canonicalFunctor K).obj d₂)
        (u₁ : (canonicalFunctor K).obj d₁ ⟶ ℱ) (u₂ : (canonicalFunctor K).obj d₂ ⟶ ℱ),
        g₁ ≫ u₁ = g₂ ≫ u₂ → g₁ ≫ amalg u₁ = g₂ ≫ amalg u₂ := by
      intro ℋ d₁ d₂ g₁ g₂ u₁ u₂ hcomm
      refine hom_ext_of_canonicalFunctor K fun d₀ p => ?_
      let S₀ := (canonicalFunctor K).imageSieve (p ≫ g₁) ⊓
        (canonicalFunctor K).imageSieve (p ≫ g₂)
      have hS₀ : S₀ ∈ K d₀ :=
        K.intersection_covering (canonicalFunctor_imageSieve_mem K _)
          (canonicalFunctor_imageSieve_mem K _)
      have hsep := ((Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).1
        (canonicalFunctor_sends_covering_to_effectiveEpimorphic K S₀ hS₀) 𝒢).isSeparatedFor
      refine hsep.ext ?_
      rintro 𝒦 w ⟨d₃, q, lift, hq, rfl⟩
      obtain ⟨a₁, ha₁⟩ := hq.1
      obtain ⟨a₂, ha₂⟩ := hq.2
      dsimp
      change lift ≫ (canonicalFunctor K).map q ≫ p ≫ g₁ ≫ amalg u₁ =
        lift ≫ (canonicalFunctor K).map q ≫ p ≫ g₂ ≫ amalg u₂
      calc lift ≫ (canonicalFunctor K).map q ≫ p ≫ g₁ ≫ amalg u₁
          = lift ≫ ((canonicalFunctor K).map q ≫ p ≫ g₁) ≫ amalg u₁ := by
            simp only [Category.assoc]
        _ = lift ≫ (canonicalFunctor K).map a₁ ≫ amalg u₁ := by rw [← ha₁]
        _ = lift ≫ amalg ((canonicalFunctor K).map a₁ ≫ u₁) := by rw [hamalg_map]
        _ = lift ≫ amalg ((canonicalFunctor K).map a₂ ≫ u₂) := by
            rw [ha₁, ha₂]
            simp only [Category.assoc, hcomm]
        _ = lift ≫ (canonicalFunctor K).map a₂ ≫ amalg u₂ := by rw [hamalg_map]
        _ = lift ≫ ((canonicalFunctor K).map q ≫ p ≫ g₂) ≫ amalg u₂ := by rw [ha₂]
        _ = lift ≫ (canonicalFunctor K).map q ≫ p ≫ g₂ ≫ amalg u₂ := by
            simp only [Category.assoc]
    let z : Presieve.FamilyOfElements (CategoryTheory.yoneda.obj 𝒢)
        (Sieve.coverByImage (canonicalFunctor K) ℱ).arrows := fun ℋ f hf =>
      hf.some.lift ≫ amalg hf.some.map
    have hz : z.Compatible := by
      intro ℋ₁ ℋ₂ 𝒦 g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
      dsimp [z]
      rw [← Category.assoc, ← Category.assoc]
      apply hamalg_compat
      rw [Category.assoc, Category.assoc, hf₁.some.fac, hf₂.some.fac, hcomm]
    obtain ⟨β, hβ₁, hβ₂⟩ := coverByImage_canonicalFunctor_isSheafFor K ℱ 𝒢 z hz
    refine ⟨β, ?_, ?_⟩
    · intro ℋ f hf
      refine hom_ext_of_canonicalFunctor K fun d' v => ?_
      have hv : (Sieve.coverByImage (canonicalFunctor K) ℱ).arrows (v ≫ f) :=
        ⟨d', 𝟙 _, v ≫ f, Category.id_comp _⟩
      have h1 := hβ₁ (v ≫ f) hv
      dsimp [z] at h1
      dsimp
      rw [← Category.assoc, h1]
      have hfac := hv.some.fac
      have hcompat := hamalg_compat (𝟙 _) hv.some.lift
        (v ≫ f) hv.some.map (by simp [hfac])
      rw [Category.id_comp] at hcompat
      rw [← hcompat, hamalg_T (v ≫ f) (T.downward_closed hf v)]
      have hvf : ((S.functorPushforward (canonicalFunctor K)).pullback α).arrows (v ≫ f) :=
        T.downward_closed hf v
      have hx_eq := hx (𝟙 ((canonicalFunctor K).obj d')) v hvf hf (Category.id_comp _).symm
      change 𝟙 ((canonicalFunctor K).obj d') ≫ x (v ≫ f) hvf = v ≫ x f hf at hx_eq
      rw [Category.id_comp] at hx_eq
      exact hx_eq
    · intro β' hβ'
      refine hom_ext_of_canonicalFunctor K fun d' (u : (canonicalFunctor K).obj d' ⟶ ℱ) => ?_
      have hβ'u : ∀ {d₀ : D} (k : d₀ ⟶ d') (hk : T ((canonicalFunctor K).map k ≫ u)),
          (canonicalFunctor K).map k ≫ (u ≫ β') =
            (canonicalFunctor K).map k ≫ amalg u := by
        intro d₀ k hk
        have hβ'k : ((canonicalFunctor K).map k ≫ u) ≫ β' =
            x ((canonicalFunctor K).map k ≫ u) hk := hβ' _ hk
        rw [← Category.assoc, hβ'k, hamalg_spec u k hk]
      have h1 : u ≫ β' = amalg u := by
        apply canonicalHomEquiv.injective
        refine (((isSheaf_iff_isSheaf_of_type K 𝒢.obj).1 𝒢.property).isSeparated
          ((T.pullback u).functorPullback (canonicalFunctor K)) (hRu u)).ext ?_
        intro d₀ k hk
        rw [← canonicalHomEquiv_map, ← canonicalHomEquiv_map, hβ'u k hk]
      have hu : (Sieve.coverByImage (canonicalFunctor K) ℱ).arrows u :=
        ⟨d', 𝟙 _, u, Category.id_comp _⟩
      have h2 := hβ₁ u hu
      dsimp [z] at h2
      have hcompat := hamalg_compat (𝟙 _) hu.some.lift
        u hu.some.map (by simp [hu.some.fac])
      rw [Category.id_comp] at hcompat
      rw [h1, h2, ← hcompat]

/-- The canonical functor `canonicalFunctor K : D ⥤ Sheaf K (Type u)` exhibits `(D, K)` as a
dense subsite of `Sheaf K (Type u)` equipped with its canonical topology. -/
theorem canonicalFunctor_isDenseSubsite_canonicalTopology {D : Type u} [SmallCategory D]
    (K : GrothendieckTopology D) :
    (canonicalFunctor K).IsDenseSubsite K (Sheaf.canonicalTopology (Sheaf K (Type u))) := by
  let J_sheaf := Sheaf.canonicalTopology (Sheaf K (Type u))
  have hcov : (canonicalFunctor K).IsCoverDense J_sheaf :=
    ⟨fun ℱ => coverByImage_canonicalFunctor_mem_canonicalTopology K ℱ⟩
  have hcp := canonicalFunctor_coverPreserving_canonicalTopology K
  have hlf : (canonicalFunctor K).IsLocallyFull J_sheaf :=
    ⟨fun f => hcp.cover_preserve (canonicalFunctor_imageSieve_mem K f)⟩
  have hlfa : (canonicalFunctor K).IsLocallyFaithful J_sheaf :=
    ⟨fun f₁ f₂ h => hcp.cover_preserve (canonicalFunctor_equalizer_mem K f₁ f₂ h)⟩
  refine { functorPushforward_mem_iff := fun {d S} => ⟨fun hS => ?_, hcp.cover_preserve⟩ }
  let ι : S.functor ⟶ CategoryTheory.yoneda.obj d := S.functorInclusion
  have : ∀ X, Mono (ι.app X) := fun _ =>
    ConcreteCategory.mono_of_injective _ Subtype.val_injective
  have hmono_ι : Mono ι := NatTrans.mono_of_mono_app ι
  have hmono : Mono ((presheafToSheaf K (Type u)).map ι) := inferInstance
  have hepi : Epi ((presheafToSheaf K (Type u)).map ι) := by
    refine ⟨fun {𝒢} f₁ f₂ hf => ?_⟩
    have hsh : Presieve.IsSheafFor (CategoryTheory.yoneda.obj 𝒢)
        (S.functorPushforward (canonicalFunctor K)).arrows :=
      Sheaf.isSheaf_yoneda_obj 𝒢 _ hS
    refine hsh.isSeparatedFor.ext ?_
    rintro ℋ w ⟨d', g, lift, hg, rfl⟩
    dsimp
    rw [Category.assoc, Category.assoc]
    congr 1
    have hto : (presheafToSheaf K (Type u)).map (S.toFunctor g hg) ≫
        (presheafToSheaf K (Type u)).map ι =
        (presheafToSheaf K (Type u)).map (CategoryTheory.yoneda.map g) := by
      rw [← Functor.map_comp]
      rfl
    change (presheafToSheaf K (Type u)).map (CategoryTheory.yoneda.map g) ≫ f₁ =
      (presheafToSheaf K (Type u)).map (CategoryTheory.yoneda.map g) ≫ f₂
    rw [← hto, Category.assoc, Category.assoc, hf]
  have hiso : IsIso ((presheafToSheaf K (Type u)).map ι) :=
    isIso_of_mono_of_epi _
  have hw : K.W ι := (K.W_iff ι).mpr hiso
  have hsurj : Presheaf.IsLocallySurjective K ι := hw.isLocallySurjective
  refine K.superset_covering ?_ (Presheaf.imageSieve_mem K ι (𝟙 d))
  rintro d' g ⟨⟨g', hg'⟩, hg⟩
  have hgg : g' = g := by
    simpa [ι] using hg
  exact hgg ▸ hg'

private lemma equivalence_coverPreserving_canonicalTopology {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] (E : C₁ ≌ C₂) :
    CoverPreserving (Sheaf.canonicalTopology C₁) (Sheaf.canonicalTopology C₂) E.functor where
  cover_preserve {X S} hS := by
    refine Sheaf.mem_finestTopology_of_forall_isSheafFor ?_
    rintro _ ⟨W, rfl⟩ Y f
    let f' : E.inverse.obj Y ⟶ X := E.inverse.map f ≫ E.unitInv.app X
    have hsheaf : Presieve.IsSheafFor (CategoryTheory.yoneda.obj (E.inverse.obj W))
        (S.pullback f').arrows :=
      Sheaf.isSheaf_yoneda_obj (E.inverse.obj W) (S.pullback f')
        ((Sheaf.canonicalTopology C₁).pullback_stable f' hS)
    have hmem_push : ∀ {Z : C₁} {g : Z ⟶ E.inverse.obj Y},
        (S.pullback f') g →
        ((S.functorPushforward E.functor).pullback f) (E.functor.map g ≫ E.counit.app Y) := by
      intro Z g hg
      rw [Sieve.pullback_apply, Sieve.mem_functorPushforward_functor]
      rw [Sieve.pullback_apply] at hg
      have heq : E.inverse.map ((E.functor.map g ≫ E.counit.app Y) ≫ f) ≫ E.unitInv.app X =
          E.unitInv.app Z ≫ g ≫ f' := by
        simp only [Functor.map_comp, Category.assoc]
        rw [E.inv_fun_map_assoc, E.unit_inverse_comp_assoc]
      rw [heq]
      exact S.downward_closed hg (E.unitInv.app Z)
    intro x hx
    let y : Presieve.FamilyOfElements (CategoryTheory.yoneda.obj (E.inverse.obj W))
        (S.pullback f').arrows := fun Z g hg =>
      E.unit.app Z ≫ E.inverse.map (x (E.functor.map g ≫ E.counit.app Y) (hmem_push hg))
    have hy : y.Compatible := by
      intro Z₁ Z₂ U g₁ g₂ k₁ k₂ hk₁ hk₂ hcomm
      have hcom : E.functor.map g₁ ≫ (E.functor.map k₁ ≫ E.counit.app Y) =
          E.functor.map g₂ ≫ (E.functor.map k₂ ≫ E.counit.app Y) := by
        simp only [← Functor.map_comp_assoc, hcomm]
      have hxeq := hx (E.functor.map g₁) (E.functor.map g₂)
        (hmem_push hk₁) (hmem_push hk₂) hcom
      dsimp [y]
      have hnat₁ : g₁ ≫ E.unit.app Z₁ = E.unit.app U ≫ E.inverse.map (E.functor.map g₁) := by
        simp
      have hnat₂ : g₂ ≫ E.unit.app Z₂ = E.unit.app U ≫ E.inverse.map (E.functor.map g₂) := by
        simp
      rw [← Category.assoc, hnat₁, Category.assoc, ← E.inverse.map_comp,
        ← Category.assoc, hnat₂, Category.assoc, ← E.inverse.map_comp]
      exact congrArg (fun m => E.unit.app U ≫ E.inverse.map m) hxeq
    obtain ⟨t, ht₁, ht₂⟩ := hsheaf y hy
    let t' : Y ⟶ W := E.counitInv.app Y ≫ E.functor.map t ≫ E.counit.app W
    refine ⟨t', ?_, ?_⟩
    · intro Z g hg
      have hg' : (S.pullback f') (E.inverse.map g) := by
        rw [Sieve.pullback_apply] at hg ⊢
        rw [Sieve.mem_functorPushforward_functor] at hg
        simpa [f', Category.assoc] using hg
      have htg := ht₁ (E.inverse.map g) hg'
      dsimp [y] at htg
      have hcg : E.functor.map (E.inverse.map g) ≫ E.counit.app Y = E.counit.app Z ≫ g :=
        E.counit.naturality g
      have hmem_cg : ((S.functorPushforward E.functor).pullback f) (E.counit.app Z ≫ g) := by
        rw [← hcg]
        exact hmem_push hg'
      have hx' := hx (𝟙 _) (E.counit.app Z) hmem_cg hg (by simp)
      dsimp at hx'
      rw [Category.id_comp] at hx'
      have hx'' := congrArg (E.counitInv.app Z ≫ ·) hx'
      dsimp at hx''
      rw [← Category.assoc, E.counitIso.inv_hom_id_app] at hx''
      simp only [Functor.id_obj, Category.id_comp] at hx''
      have hcni : g ≫ E.counitInv.app Y =
          E.counitInv.app Z ≫ E.functor.map (E.inverse.map g) := by
        simp
      dsimp
      calc g ≫ t'
          = E.counitInv.app Z ≫ E.functor.map (E.inverse.map g) ≫
              E.functor.map t ≫ E.counit.app W := by
            dsimp [t']
            rw [← Category.assoc, hcni, Category.assoc]
        _ = E.counitInv.app Z ≫
              E.functor.map (E.inverse.map g ≫ t) ≫ E.counit.app W := by
            simp only [Functor.map_comp, Category.assoc]
        _ = E.counitInv.app Z ≫
              E.functor.map (E.unit.app (E.inverse.obj Z)) ≫
              E.functor.map (E.inverse.map (x (E.functor.map (E.inverse.map g) ≫
                E.counit.app Y) (hmem_push hg'))) ≫
              E.counit.app W := by
            rw [htg, Functor.map_comp, Category.assoc]
        _ = E.counitInv.app Z ≫
              E.functor.map (E.unit.app (E.inverse.obj Z)) ≫
              E.counit.app (E.functor.obj (E.inverse.obj Z)) ≫
              x (E.functor.map (E.inverse.map g) ≫ E.counit.app Y) (hmem_push hg') := by
            congr 2
            exact E.counit.naturality _
        _ = E.counitInv.app Z ≫
              x (E.functor.map (E.inverse.map g) ≫ E.counit.app Y) (hmem_push hg') := by
            rw [E.functor_unit_comp_assoc]
        _ = E.counitInv.app Z ≫ x (E.counit.app Z ≫ g) hmem_cg := by
            congr 1
            have hxeq := hx (𝟙 _) (𝟙 _) (hmem_push hg') hmem_cg (by simp)
            simpa using hxeq
        _ = x g hg := hx''
    · intro β hβ
      have hβ' : E.inverse.map β = t := by
        refine ht₂ (E.inverse.map β) fun Z g hg => ?_
        dsimp [y]
        have hβg := hβ _ (hmem_push hg)
        dsimp at hβg
        have hnat : g ≫ E.unit.app (E.inverse.obj Y) =
            E.unit.app Z ≫ E.inverse.map (E.functor.map g) := by
          simp
        calc g ≫ E.inverse.map β
            = g ≫ (E.unit.app (E.inverse.obj Y) ≫ E.inverse.map (E.counit.app Y)) ≫
                E.inverse.map β := by
              rw [E.unit_inverse_comp, Category.id_comp]
          _ = (g ≫ E.unit.app (E.inverse.obj Y)) ≫ E.inverse.map (E.counit.app Y) ≫
                E.inverse.map β := by
              simp only [Category.assoc]
          _ = E.unit.app Z ≫ E.inverse.map (E.functor.map g) ≫
                E.inverse.map (E.counit.app Y) ≫ E.inverse.map β := by
              rw [hnat, Category.assoc]
          _ = E.unit.app Z ≫ E.inverse.map ((E.functor.map g ≫ E.counit.app Y) ≫ β) := by
              simp only [Functor.map_comp, Category.assoc]
          _ = E.unit.app Z ≫ E.inverse.map (x (E.functor.map g ≫ E.counit.app Y)
                (hmem_push hg)) := by
              rw [hβg]
      calc β
          = E.counitInv.app Y ≫ E.counit.app Y ≫ β := by
            rw [← Category.assoc, E.counitIso.inv_hom_id_app]
            simp
        _ = E.counitInv.app Y ≫ E.functor.map (E.inverse.map β) ≫ E.counit.app W := by
            change _ = E.counitInv.app Y ≫ (E.inverse ⋙ E.functor).map β ≫ E.counit.app W
            rw [E.counit.naturality β]
            rfl
        _ = t' := by
            dsimp [t']
            rw [hβ']

private lemma equivalence_isCocontinuous_canonicalTopology {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] (E : C₁ ≌ C₂) :
    E.functor.IsCocontinuous (Sheaf.canonicalTopology C₁) (Sheaf.canonicalTopology C₂) :=
  ⟨fun {X S} hS => by
    have hcov : S.functorPushforward E.inverse ∈
        Sheaf.canonicalTopology C₁ (E.inverse.obj (E.functor.obj X)) :=
      (equivalence_coverPreserving_canonicalTopology E.symm).cover_preserve hS
    refine (Sheaf.canonicalTopology C₁).superset_covering ?_
      ((Sheaf.canonicalTopology C₁).pullback_stable (E.unit.app X) hcov)
    intro Y g hg
    rw [Sieve.pullback_apply] at hg
    obtain ⟨Z, a, b, hb, hfac⟩ := hg
    dsimp [Sieve.functorPullback, Presieve.functorPullback]
    have hmap := congrArg E.functor.map hfac
    simp only [Functor.map_comp] at hmap
    have heq : E.functor.map g = (E.functor.map b ≫ E.counit.app Z) ≫ a := by
      calc E.functor.map g
          = E.functor.map g ≫ E.functor.map (E.unit.app X) ≫ E.counit.app (E.functor.obj X) := by
            simp
        _ = (E.functor.map b ≫ E.functor.map (E.inverse.map a)) ≫
              E.counit.app (E.functor.obj X) := by
            rw [← Category.assoc, hmap]
        _ = E.functor.map b ≫ (E.inverse ⋙ E.functor).map a ≫
              E.counit.app (E.functor.obj X) := by
            rw [Category.assoc]; rfl
        _ = (E.functor.map b ≫ E.counit.app Z) ≫ a := by
            rw [E.counit.naturality, Category.assoc]
            simp
    rw [heq]
    exact S.downward_closed hb _⟩

private lemma equivalence_isDenseSubsite_canonicalTopology {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] (E : C₁ ≌ C₂) :
    E.inverse.IsDenseSubsite (Sheaf.canonicalTopology C₂) (Sheaf.canonicalTopology C₁) :=
  have : E.functor.IsCocontinuous (Sheaf.canonicalTopology C₁) (Sheaf.canonicalTopology C₂) :=
    equivalence_isCocontinuous_canonicalTopology E
  have : E.inverse.IsCocontinuous (Sheaf.canonicalTopology C₂) (Sheaf.canonicalTopology C₁) :=
    equivalence_isCocontinuous_canonicalTopology E.symm
  Equivalence.isDenseSubsite_inverse_of_isCocontinuous
    (Sheaf.canonicalTopology C₁) (Sheaf.canonicalTopology C₂) E

/-- For any Grothendieck topos `Z` presented by `e : Z ≌ Sheaf K (Type u)`, `Z` is equivalent
to the category of sheaves on `Z` for the canonical topology `Sheaf.canonicalTopology Z`. -/
noncomputable def canonicalTopologyEquiv {Z : Type u'} [Category.{u} Z] {D : Type u}
    [SmallCategory D] {K : GrothendieckTopology D} (e : Z ≌ Sheaf K (Type u)) :
    Z ≌ Sheaf (Sheaf.canonicalTopology Z) (Type u) :=
  have := canonicalFunctor_isDenseSubsite_canonicalTopology K
  have : ∀ X : (Sheaf K (Type u))ᵒᵖ,
      HasLimitsOfShape (StructuredArrow X (canonicalFunctor K).op) (Type u) := fun _ =>
    Limits.hasLimitsOfShape_of_essentiallySmall.{u} _ _
  let e₁ : Sheaf K (Type u) ≌ Sheaf (Sheaf.canonicalTopology (Sheaf K (Type u))) (Type u) :=
    Functor.IsDenseSubsite.sheafEquiv K (Sheaf.canonicalTopology (Sheaf K (Type u)))
      (canonicalFunctor K) (Type u)
  have := equivalence_isDenseSubsite_canonicalTopology e
  let e₂ : Sheaf (Sheaf.canonicalTopology Z) (Type u) ≌
      Sheaf (Sheaf.canonicalTopology (Sheaf K (Type u))) (Type u) :=
    e.sheafCongr (Sheaf.canonicalTopology Z) (Sheaf.canonicalTopology (Sheaf K (Type u))) (Type u)
  e.trans (e₁.trans e₂.symm)

/-- The inverse of `canonicalTopologyEquiv e` is naturally isomorphic to the restriction of
`toposSheafify e` to canonical sheaves. -/
noncomputable def canonicalTopologyEquiv_inverse_iso {Z : Type u'} [Category.{u} Z] {D : Type u}
    [SmallCategory D] {K : GrothendieckTopology D} (e : Z ≌ Sheaf K (Type u)) :
    (canonicalTopologyEquiv e).inverse ≅
      sheafToPresheaf (Sheaf.canonicalTopology Z) (Type u) ⋙ toposSheafify e :=
  have := canonicalFunctor_isDenseSubsite_canonicalTopology K
  have : ∀ X : (Sheaf K (Type u))ᵒᵖ,
      HasLimitsOfShape (StructuredArrow X (canonicalFunctor K).op) (Type u) := fun _ =>
    Limits.hasLimitsOfShape_of_essentiallySmall.{u} _ _
  have := equivalence_isDenseSubsite_canonicalTopology e
  let R : Sheaf (Sheaf.canonicalTopology Z) (Type u) ⥤ Sheaf K (Type u) :=
    (e.sheafCongr (Sheaf.canonicalTopology Z)
        (Sheaf.canonicalTopology (Sheaf K (Type u))) (Type u)).functor ⋙
      (Functor.IsDenseSubsite.sheafEquiv K (Sheaf.canonicalTopology (Sheaf K (Type u)))
        (canonicalFunctor K) (Type u)).inverse
  have hR : R ⋙ sheafToPresheaf K (Type u) =
      sheafToPresheaf (Sheaf.canonicalTopology Z) (Type u) ⋙
        (Functor.whiskeringLeft Dᵒᵖ Zᵒᵖ (Type u)).obj (toposGeneratorFunctor e).op := rfl
  Functor.isoWhiskerRight
    ((Functor.rightUnitor R).symm ≪≫
      Functor.isoWhiskerLeft R (sheafification_comp_inclusion_iso K).symm ≪≫
      (Functor.associator R (sheafToPresheaf K (Type u)) (presheafToSheaf K (Type u))).symm ≪≫
      Functor.isoWhiskerRight (eqToIso hR) (presheafToSheaf K (Type u)))
    e.inverse ≪≫
    Functor.associator _ (presheafToSheaf K (Type u)) e.inverse ≪≫
    Functor.associator (sheafToPresheaf (Sheaf.canonicalTopology Z) (Type u))
      ((Functor.whiskeringLeft Dᵒᵖ Zᵒᵖ (Type u)).obj (toposGeneratorFunctor e).op)
      (presheafToSheaf K (Type u) ⋙ e.inverse)

/-- For any Grothendieck topos `Z` presented by `e : Z ≌ Sheaf K (Type u)`, `Z` is equivalent
to the category of sheaves on `Z` for the topology generated by `canonicalPretopology Z`. -/
noncomputable def canonicalPretopologyEquiv {Z : Type u'} [Category.{u} Z] {D : Type u}
    [SmallCategory D] {K : GrothendieckTopology D} (e : Z ≌ Sheaf K (Type u)) :
    let _ : HasFiniteLimits Z := isGrothendieckTopos_hasFiniteLimits ⟨D, inferInstance, K, ⟨e⟩⟩
    Z ≌ Sheaf (canonicalPretopology Z).toGrothendieck (Type u) :=
  let _ : HasFiniteLimits Z := isGrothendieckTopos_hasFiniteLimits ⟨D, inferInstance, K, ⟨e⟩⟩
  (canonicalPretopology_toGrothendieck Z ▸ canonicalTopologyEquiv e :
    Z ≌ Sheaf (canonicalPretopology Z).toGrothendieck (Type u))

end CanonicalTopologyEquiv

end Papers.arxiv_2312_04716
