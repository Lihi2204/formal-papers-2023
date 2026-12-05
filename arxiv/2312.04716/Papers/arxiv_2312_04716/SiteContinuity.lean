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

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import Mathlib.CategoryTheory.Sites.Pretopology
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Papers.arxiv_2312_04716.LeftAdjointExtension
public import Papers.arxiv_2312_04716.ToposPrelims
public import Papers.arxiv_2312_04716.YonedaBasics

import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Sites.Sieves.Presheaf
import Mathlib.CategoryTheory.Sites.Subcanonical
import Papers.arxiv_2312_04716.CanonicalTopologyEquiv
import Papers.arxiv_2312_04716.CocontinuousExtension

/-!
# Site Continuity and Proposition 9.2

Formalization of the site-continuity definitions and Proposition 9.2 in
Section 9 of Eduardo J. Dubuc, *From Yoneda to Topoi morphisms*,
`arXiv:2312.04716v1`, under standard Lean axioms:

1. **Continuous functors into a topos (Section 9, lines 788–790)**: the predicates
   `IsContinuousToTopos J p` (for a Grothendieck topology `J`) and
   `IsPretopologyContinuous K p` (for a pretopology `K`), the family-indexed characterization
   `isPretopologyContinuous_iff_forall_isStrictEpiFamily`, the Grothendieck topology comparison
   `isContinuousToTopos_toGrothendieck_iff_pretopology`, invariance under natural isomorphism,
   preservation of effective epimorphic sieves by left adjoint functors, and the full subcategory
   `ContFlatFunctor J Z` (`ContFlat[C, Z]`) of continuous flat functors.
2. **Proposition 9.2**: `forall_isSheaf_hp_iff_isContinuous`, its bundled
   specialization `forall_isSheaf_hp_iff_isContinuous_of_flat`, and the pretopology formulation
   `forall_isSheaf_hp_iff_isPretopologyContinuous`, proving that for a flat functor `p : C ⥤ Z`,
   `(hp p).obj z` is a sheaf for every `z : Z` if and only if `p` is continuous. The forward
   implication (`isContinuousToTopos_of_forall_isSheaf_hp`) holds without flatness, while the
   converse (`forall_isSheaf_hp_of_isFlat_isContinuous`) uses flatness via preservation of
   monomorphisms by `cocontExt p`.

## Main declarations

* `Papers.arxiv_2312_04716.IsContinuousToTopos`,
  `Papers.arxiv_2312_04716.isContinuousToTopos_iff`,
  `Papers.arxiv_2312_04716.IsPretopologyContinuous`,
  `Papers.arxiv_2312_04716.isPretopologyContinuous_iff`,
  `Papers.arxiv_2312_04716.isPretopologyContinuous_iff_forall_isStrictEpiFamily`,
  `Papers.arxiv_2312_04716.isContinuousToTopos_toGrothendieck_iff_pretopology`,
  `Papers.arxiv_2312_04716.isContinuousToTopos_of_natIso`,
  `Papers.arxiv_2312_04716.effectiveEpimorphic_functorPushforward_of_adj`,
  `Papers.arxiv_2312_04716.isContinuousToTopos_canonicalCompInvImage`,
  `Papers.arxiv_2312_04716.IsContFlatFunctor`,
  `Papers.arxiv_2312_04716.isContFlatFunctor_iff`,
  `Papers.arxiv_2312_04716.ContFlatFunctor`,
  `Papers.arxiv_2312_04716.isContFlatFunctor_of_natIso`,
  `Papers.arxiv_2312_04716.isContFlatFunctor_toGrothendieck_iff_pretopology`.
* `Papers.arxiv_2312_04716.isContinuousToTopos_of_forall_isSheaf_hp`,
  `Papers.arxiv_2312_04716.forall_isSheaf_hp_of_isFlat_isContinuous`,
  `Papers.arxiv_2312_04716.forall_isSheaf_hp_iff_isContinuous`,
  `Papers.arxiv_2312_04716.forall_isSheaf_hp_iff_isContinuous_of_flat`,
  `Papers.arxiv_2312_04716.forall_isSheaf_hp_iff_isPretopologyContinuous`.

## Source correspondence

* `main.tex` (`arXiv:2312.04716v1`), Section `\ref{sec_yoneda6}`:
  - Continuous functors (lines 788–790): `IsContinuousToTopos`, `IsPretopologyContinuous`,
    `isPretopologyContinuous_iff_forall_isStrictEpiFamily`,
    `isContinuousToTopos_toGrothendieck_iff_pretopology`, `IsContFlatFunctor`, `ContFlatFunctor`.
  - Proposition `\label{preyoneda6}` (lines 793–831): `isContinuousToTopos_of_forall_isSheaf_hp`,
    `forall_isSheaf_hp_of_isFlat_isContinuous`, `forall_isSheaf_hp_iff_isContinuous`,
    `forall_isSheaf_hp_iff_isContinuous_of_flat`, `forall_isSheaf_hp_iff_isPretopologyContinuous`.

## Formalization Notes

None.
-/

public section

universe u v u' u₁ u₂ v₁ v₂

namespace Papers.arxiv_2312_04716

open CategoryTheory CategoryTheory.Limits Opposite PaperLib.CategoryTheory

/-! ## 1. Continuous functors and `ContFlat[C, Z]` -/

section ContinuousFunctors

/-- **Section 9 (Continuous functors).** A functor `p : C ⥤ Z` on a site `(C, J)` is *continuous*
if it sends every `J`-covering sieve `S ∈ J X` to an effective epimorphic (strict epimorphic)
sieve `S.functorPushforward p` in `Z`. -/
def IsContinuousToTopos {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
    (J : GrothendieckTopology C) (p : C ⥤ Z) : Prop :=
  ∀ ⦃X : C⦄ (S : Sieve X), S ∈ J X → (S.functorPushforward p).EffectiveEpimorphic

/-- Characterization of `IsContinuousToTopos`. -/
@[simp]
lemma isContinuousToTopos_iff {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
    (J : GrothendieckTopology C) (p : C ⥤ Z) :
    IsContinuousToTopos J p ↔
      ∀ ⦃X : C⦄ (S : Sieve X), S ∈ J X → (S.functorPushforward p).EffectiveEpimorphic :=
  Iff.rfl

/-- **Section 9 (Pretopology-continuous functors, `main.tex` lines 788–790).** A functor
`p : C ⥤ Z` on a site `(C, K)` defined by a pretopology `K` is *pretopology-continuous* if it
sends every `K`-covering presieve `R ∈ K X` to an effective epimorphic (strict epimorphic) presieve
`R.map p` in `Z`. -/
def IsPretopologyContinuous {C : Type u} [SmallCategory C] [HasPullbacks C]
    {Z : Type u'} [Category.{v} Z] (K : Pretopology C) (p : C ⥤ Z) : Prop :=
  ∀ ⦃X : C⦄ (R : Presieve X), R ∈ K X → (R.map p).EffectiveEpimorphic

/-- Characterization of `IsPretopologyContinuous`. -/
@[simp]
lemma isPretopologyContinuous_iff {C : Type u} [SmallCategory C] [HasPullbacks C]
    {Z : Type u'} [Category.{v} Z] (K : Pretopology C) (p : C ⥤ Z) :
    IsPretopologyContinuous K p ↔
      ∀ ⦃X : C⦄ (R : Presieve X), R ∈ K X → (R.map p).EffectiveEpimorphic :=
  Iff.rfl

/-- Family-indexed characterization of `IsPretopologyContinuous` (`main.tex` lines 788–790):
a functor `p : C ⥤ Z` is pretopology-continuous for `K` if and only if for every `K`-covering
family `(π i : Y i ⟶ X)_{i : ι}`, the image family `(p.map (π i) : p.obj (Y i) ⟶ p.obj X)`
is a strict epimorphic family (`IsStrictEpiFamily`) in `Z`. -/
theorem isPretopologyContinuous_iff_forall_isStrictEpiFamily {C : Type u} [SmallCategory C]
    [HasPullbacks C] {Z : Type u'} [Category.{v} Z] (K : Pretopology C) (p : C ⥤ Z) :
    IsPretopologyContinuous K p ↔
      ∀ ⦃X : C⦄ {ι : Type u} (Y : ι → C) (π : (i : ι) → Y i ⟶ X),
        Presieve.ofArrows Y π ∈ K X →
          IsStrictEpiFamily (fun i => p.obj (Y i)) (fun i => p.map (π i)) := by
  have hiff : ∀ ⦃X : C⦄ {ι : Type u} (Y : ι → C) (π : (i : ι) → Y i ⟶ X),
      ((Presieve.ofArrows Y π).map p).EffectiveEpimorphic ↔
        IsStrictEpiFamily (fun i => p.obj (Y i)) (fun i => p.map (π i)) := by
    intro X ι Y π
    rw [Presieve.map_ofArrows, Sieve.effectiveEpimorphic_family,
      isStrictEpiFamily_iff_effectiveEpiFamily]
  constructor
  · intro hp X ι Y π hR
    exact (hiff Y π).1 (hp (Presieve.ofArrows Y π) hR)
  · intro hp X R hR
    have heq : Presieve.ofArrows (fun a : R.uncurry => a.1.1) (fun a => a.1.2) = R := by
      funext W g
      apply propext
      constructor
      · rintro ⟨a⟩
        exact a.2
      · intro hg
        exact Presieve.ofArrows.mk (i := (⟨⟨W, g⟩, hg⟩ : R.uncurry))
    rw [← heq] at hR ⊢
    exact (hiff (fun a : R.uncurry => a.1.1) (fun a => a.1.2)).2
      (hp (fun a : R.uncurry => a.1.1) (fun a => a.1.2) hR)

private noncomputable def sheafCanonicalHomEquiv {D : Type u} [SmallCategory D]
    {J : GrothendieckTopology D} {X : D} {F : Sheaf J (Type u)} :
    ((canonicalFunctor J).obj X ⟶ F) ≃ F.obj.obj (op X) :=
  ((sheafificationAdjunction J (Type u)).homEquiv (CategoryTheory.yoneda.obj X) F).trans
    CategoryTheory.yonedaEquiv

private lemma sheafCanonicalHomEquiv_map {D : Type u} [SmallCategory D]
    {J : GrothendieckTopology D} {X Y : D} {F : Sheaf J (Type u)} (f : X ⟶ Y)
    (α : (canonicalFunctor J).obj Y ⟶ F) :
    sheafCanonicalHomEquiv ((canonicalFunctor J).map f ≫ α) =
      F.obj.map f.op (sheafCanonicalHomEquiv α) := by
  dsimp [sheafCanonicalHomEquiv]
  rw [Adjunction.homEquiv_naturality_left]
  exact (CategoryTheory.yonedaEquiv_naturality _ f).symm

private lemma sheaf_effectiveEpimorphic_mem_canonicalTopology {D : Type u} [SmallCategory D]
    (J : GrothendieckTopology D) {ℱ : Sheaf J (Type u)} (T : Sieve ℱ)
    (hT : T.EffectiveEpimorphic) :
    T ∈ Sheaf.canonicalTopology (Sheaf J (Type u)) ℱ := by
  let J_sheaf := Sheaf.canonicalTopology (Sheaf J (Type u))
  have hdense := canonicalFunctor_isDenseSubsite_canonicalTopology J
  refine J_sheaf.transitive (hdense.isCoverDense'.is_cover ℱ) T ?_
  rintro ℋ u ⟨d, lift, v, hfac⟩
  have hpull : (T.pullback v).pullback lift ≤ T.pullback u := by
    intro 𝒦 g hg
    rw [Sieve.pullback_apply, Sieve.pullback_apply, Category.assoc, hfac] at hg
    exact hg
  refine J_sheaf.superset_covering hpull (J_sheaf.pullback_stable lift ?_)
  let P : Dᵒᵖ ⥤ Type u :=
    { obj := fun X =>
        { s : ℱ.obj.obj X // ∃ (𝒦 : Sheaf J (Type u)) (f : 𝒦 ⟶ ℱ)
          (w : (canonicalFunctor J).obj X.unop ⟶ 𝒦), T f ∧ sheafCanonicalHomEquiv (w ≫ f) = s }
      map := fun {X Y} k => TypeCat.ofHom fun s =>
        ⟨ℱ.obj.map k s.1, by
          obtain ⟨𝒦, f, w, hf, hs⟩ := s.2
          refine ⟨𝒦, f, (canonicalFunctor J).map k.unop ≫ w, hf, ?_⟩
          rw [Category.assoc, sheafCanonicalHomEquiv_map, hs]
          rfl⟩ }
  let ι : P ⟶ ℱ.obj := { app := fun _ => TypeCat.ofHom fun s => s.1 }
  have hmono_ι_app : ∀ X, Mono (ι.app X) := fun _ =>
    (CategoryTheory.ofHom_mono_iff_injective _).2 Subtype.val_injective
  have hmono_ι : Mono ι := NatTrans.mono_of_mono_app ι
  let 𝒢 : Sheaf J (Type u) := (presheafToSheaf J (Type u)).obj P
  let m : 𝒢 ⟶ ℱ :=
    (presheafToSheaf J (Type u)).map ι ≫ (sheafification_comp_inclusion_iso J).hom.app ℱ
  have hmono_m : Mono m := mono_comp _ _
  have hfac_T : ∀ {𝒦 : Sheaf J (Type u)} (f : 𝒦 ⟶ ℱ), T f → ∃ g : 𝒦 ⟶ 𝒢, g ≫ m = f := by
    intro 𝒦 f hf
    let fP : 𝒦.obj ⟶ P :=
      { app := fun X => TypeCat.ofHom fun x =>
          ⟨f.hom.app X x, ⟨𝒦, f, sheafCanonicalHomEquiv.symm x, hf, by
            dsimp [sheafCanonicalHomEquiv]
            rw [(sheafificationAdjunction J (Type u)).homEquiv_naturality_right,
              Equiv.apply_symm_apply]
            have hyon : CategoryTheory.yonedaEquiv
                (CategoryTheory.yonedaEquiv.symm x ≫ f.hom) = f.hom.app X x := by
              rw [CategoryTheory.yonedaEquiv_comp, Equiv.apply_symm_apply]
            exact hyon⟩⟩
        naturality := fun {X Y} k => by
          ext x
          exact ConcreteCategory.congr_hom (f.hom.naturality k) x }
    refine ⟨(sheafification_comp_inclusion_iso J).inv.app 𝒦 ≫
      (presheafToSheaf J (Type u)).map fP, ?_⟩
    dsimp [m]
    rw [Category.assoc, ← Functor.map_comp_assoc]
    have hcomp : fP ≫ ι = f.hom := rfl
    rw [hcomp, ← sheafification_comp_inclusion_iso_hom_app]
    have hnat := (sheafification_comp_inclusion_iso J).hom.naturality f
    dsimp at hnat
    simp only [← sheafification_comp_inclusion_iso_hom_app] at hnat
    rw [hnat, Iso.inv_hom_id_app_assoc]
  let y : Presieve.FamilyOfElements (CategoryTheory.yoneda.obj 𝒢) T.arrows :=
    fun _ f hf => (hfac_T f hf).choose
  have hy_spec : ∀ {𝒦 : Sheaf J (Type u)} (f : 𝒦 ⟶ ℱ) (hf : T f), y f hf ≫ m = f :=
    fun f hf => (hfac_T f hf).choose_spec
  have hy : y.Compatible := by
    intro 𝒦₁ 𝒦₂ ℒ g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    apply (cancel_mono m).1
    dsimp
    rw [Category.assoc, hy_spec f₁ hf₁, Category.assoc, hy_spec f₂ hf₂, hcomm]
  obtain ⟨r, hr₁, _⟩ :=
    (Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda T).1 hT 𝒢 y hy
  have hrm : r ≫ m = 𝟙 ℱ := by
    refine ((Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda T).1 hT ℱ).isSeparatedFor.ext
      fun 𝒦 f hf => ?_
    have hfr : f ≫ r = y f hf := hr₁ f hf
    change f ≫ r ≫ m = f ≫ 𝟙 ℱ
    rw [← Category.assoc, hfr, hy_spec f hf, Category.comp_id]
  have hiso_m : IsIso m :=
    ⟨⟨r, (cancel_mono m).1 (by rw [Category.assoc, hrm, Category.comp_id, Category.id_comp]), hrm⟩⟩
  have hiso_ι : IsIso ((presheafToSheaf J (Type u)).map ι) := by
    have heq : (presheafToSheaf J (Type u)).map ι =
        m ≫ (sheafification_comp_inclusion_iso J).inv.app ℱ := by
      dsimp [m]
      rw [Category.assoc, ← sheafification_comp_inclusion_iso_hom_app,
        Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm
    rw [heq]
    infer_instance
  have hsurj : Presheaf.IsLocallySurjective J ι := ((J.W_iff ι).mpr hiso_ι).isLocallySurjective
  let s_v : ℱ.obj.obj (op d) := sheafCanonicalHomEquiv v
  have hRu : (T.pullback v).functorPullback (canonicalFunctor J) ∈ J d := by
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J ι s_v)
    rintro d' k ⟨⟨_, 𝒦, f, w, hf, hw⟩, hk⟩
    dsimp [Sieve.functorPullback, Presieve.functorPullback, Sieve.pullback]
    have heq : sheafCanonicalHomEquiv ((canonicalFunctor J).map k ≫ v) =
        sheafCanonicalHomEquiv (w ≫ f) := by
      rw [sheafCanonicalHomEquiv_map, hw]
      exact hk.symm
    change T ((canonicalFunctor J).map k ≫ v)
    rw [sheafCanonicalHomEquiv.injective heq]
    exact T.downward_closed hf w
  refine J_sheaf.superset_covering ?_ (hdense.functorPushforward_mem_iff.2 hRu)
  rintro 𝒦 g ⟨d', k, lift, hk, rfl⟩
  exact (T.pullback v).downward_closed hk lift

private lemma equiv_effectiveEpimorphic_of_pushforward {X : Type u₁} [Category.{v₁} X]
    {Y : Type u₂} [Category.{v₂} Y] (e : X ≌ Y) {A : X} (S : Sieve A)
    (hS : (S.functorPushforward e.functor).EffectiveEpimorphic) :
    S.EffectiveEpimorphic := by
  rw [Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro W
  have hpush := (Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).1 hS (e.functor.obj W)
  intro x hx
  let adj := e.symm.toAdjunction
  let y : Presieve.FamilyOfElements (CategoryTheory.yoneda.obj (e.functor.obj W))
      (S.functorPushforward e.functor).arrows := fun _ _ hf =>
    let st := Presieve.getFunctorPushforwardStructure hf
    st.lift ≫ e.functor.map (x st.premap st.cover)
  have hy : y.Compatible := by
    intro B₁ B₂ Q g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    let s₁ := Presieve.getFunctorPushforwardStructure hf₁
    let s₂ := Presieve.getFunctorPushforwardStructure hf₂
    have hcomm' : (adj.homEquiv Q s₁.preobj).symm (g₁ ≫ s₁.lift) ≫ s₁.premap =
        (adj.homEquiv Q s₂.preobj).symm (g₂ ≫ s₂.lift) ≫ s₂.premap := by
      apply (adj.homEquiv Q A).injective
      rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply,
        adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
      simpa [Category.assoc, ← s₁.fac, ← s₂.fac] using hcomm
    have hxeq := hx _ _ s₁.cover s₂.cover hcomm'
    have hmap := congrArg (adj.homEquiv Q W) hxeq
    change adj.homEquiv Q W ((adj.homEquiv Q s₁.preobj).symm (g₁ ≫ s₁.lift) ≫
        x s₁.premap s₁.cover) =
      adj.homEquiv Q W ((adj.homEquiv Q s₂.preobj).symm (g₂ ≫ s₂.lift) ≫
        x s₂.premap s₂.cover) at hmap
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply,
      adj.homEquiv_naturality_right, Equiv.apply_symm_apply] at hmap
    simpa [y, Category.assoc] using hmap
  obtain ⟨t, ht₁, ht₂⟩ := hpush y hy
  refine ⟨e.functor.preimage t, ?_, ?_⟩
  · intro U s hs
    apply e.functor.map_injective
    change e.functor.map (s ≫ e.functor.preimage t) = e.functor.map (x s hs)
    rw [e.functor.map_comp, e.functor.map_preimage]
    have hmem : (S.functorPushforward e.functor).arrows (e.functor.map s) :=
      ⟨U, s, 𝟙 _, hs, by simp⟩
    have h1 := ht₁ (e.functor.map s) hmem
    dsimp [y] at h1
    let st := Presieve.getFunctorPushforwardStructure hmem
    have hcomm' : (adj.homEquiv (e.functor.obj U) st.preobj).symm st.lift ≫ st.premap =
        e.unitInv.app U ≫ s := by
      apply (adj.homEquiv (e.functor.obj U) A).injective
      rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, adj.homEquiv_naturality_right]
      have hu : adj.homEquiv (e.functor.obj U) U (e.unitInv.app U) = 𝟙 (e.functor.obj U) := by
        rw [Adjunction.homEquiv_unit]
        exact e.counitInv_functor_comp U
      dsimp
      rw [hu, Category.id_comp]
      exact st.fac.symm
    have hxeq := hx _ _ st.cover hs hcomm'
    have hmap := congrArg (adj.homEquiv (e.functor.obj U) W) hxeq
    change adj.homEquiv (e.functor.obj U) W
        ((adj.homEquiv (e.functor.obj U) st.preobj).symm st.lift ≫ x st.premap st.cover) =
      adj.homEquiv (e.functor.obj U) W (e.unitInv.app U ≫ x s hs) at hmap
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply,
      adj.homEquiv_naturality_right] at hmap
    have hu : adj.homEquiv (e.functor.obj U) U (e.unitInv.app U) = 𝟙 (e.functor.obj U) := by
      rw [Adjunction.homEquiv_unit]
      exact e.counitInv_functor_comp U
    dsimp at hmap
    rw [hu, Category.id_comp] at hmap
    exact h1.trans hmap
  · intro β hβ
    apply e.functor.map_injective
    rw [e.functor.map_preimage]
    refine ht₂ (e.functor.map β) ?_
    rintro B _ ⟨U, s, l, hs, rfl⟩
    dsimp [y]
    have hmem : (S.functorPushforward e.functor).arrows (l ≫ e.functor.map s) :=
      ⟨U, s, l, hs, rfl⟩
    let st := Presieve.getFunctorPushforwardStructure hmem
    have hcomm' : (adj.homEquiv B st.preobj).symm st.lift ≫ st.premap =
        (adj.homEquiv B U).symm l ≫ s := by
      apply (adj.homEquiv B A).injective
      rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply,
        adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
      exact st.fac.symm
    have hxeq := hx _ _ st.cover hs hcomm'
    have hmap := congrArg (adj.homEquiv B W) hxeq
    change adj.homEquiv B W ((adj.homEquiv B st.preobj).symm st.lift ≫ x st.premap st.cover) =
      adj.homEquiv B W ((adj.homEquiv B U).symm l ≫ x s hs) at hmap
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply,
      adj.homEquiv_naturality_right, Equiv.apply_symm_apply] at hmap
    change st.lift ≫ e.functor.map (x st.premap st.cover) = l ≫ e.functor.map (x s hs) at hmap
    have hβs : s ≫ β = x s hs := hβ s hs
    change (l ≫ e.functor.map s) ≫ e.functor.map β =
      st.lift ≫ e.functor.map (x st.premap st.cover)
    rw [Category.assoc, ← e.functor.map_comp, hβs, ← hmap]

private lemma effectiveEpimorphic_of_le_of_isGrothendieckTopos {Z : Type u'} [Category.{u} Z]
    (hZ : CategoryTheory.IsGrothendieckTopos.{u} Z) {X : Z} {S₁ S₂ : Sieve X}
    (hle : S₁ ≤ S₂) (hS₁ : S₁.EffectiveEpimorphic) :
    S₂.EffectiveEpimorphic := by
  obtain ⟨D, _, J₀, ⟨e⟩⟩ := hZ
  have hS₁_push : (S₁.functorPushforward e.functor).EffectiveEpimorphic := by
    rw [Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
    intro 𝒢
    have hS₁' := (Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda S₁).1
      hS₁ (e.inverse.obj 𝒢)
    intro x hx
    let y : Presieve.FamilyOfElements (CategoryTheory.yoneda.obj (e.inverse.obj 𝒢)) S₁.arrows :=
      fun W f hf => e.toAdjunction.homEquiv W 𝒢
        (x (e.functor.map f) ⟨W, f, 𝟙 _, hf, (Category.id_comp _).symm⟩)
    have hy : y.Compatible := by
      intro W₁ W₂ T g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
      have hL : e.functor.map g₁ ≫ e.functor.map f₁ = e.functor.map g₂ ≫ e.functor.map f₂ := by
        rw [← e.functor.map_comp, ← e.functor.map_comp, hcomm]
      have hxeq := hx (e.functor.map g₁) (e.functor.map g₂)
        ⟨W₁, f₁, 𝟙 _, hf₁, (Category.id_comp _).symm⟩
        ⟨W₂, f₂, 𝟙 _, hf₂, (Category.id_comp _).symm⟩ hL
      dsimp [y]
      rw [← e.toAdjunction.homEquiv_naturality_left, ← e.toAdjunction.homEquiv_naturality_left]
      exact congrArg (e.toAdjunction.homEquiv T 𝒢) hxeq
    obtain ⟨t, ht₁, ht₂⟩ := hS₁' y hy
    refine ⟨(e.toAdjunction.homEquiv X 𝒢).symm t, ?_, ?_⟩
    · rintro ℋ _ ⟨W, f, l, hf, rfl⟩
      have hcomp_l : e.functor.map f ≫ (e.toAdjunction.homEquiv X 𝒢).symm t =
          x (e.functor.map f) ⟨W, f, 𝟙 _, hf, (Category.id_comp _).symm⟩ := by
        apply (e.toAdjunction.homEquiv W 𝒢).injective
        change e.toAdjunction.homEquiv W 𝒢
            (e.functor.map f ≫ (e.toAdjunction.homEquiv X 𝒢).symm t) =
          e.toAdjunction.homEquiv W 𝒢
            (x (e.functor.map f) ⟨W, f, 𝟙 _, hf, (Category.id_comp _).symm⟩)
        rw [e.toAdjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
        exact ht₁ f hf
      have hxeq := hx (𝟙 ℋ) l
        ⟨W, f, l, hf, rfl⟩ ⟨W, f, 𝟙 _, hf, (Category.id_comp _).symm⟩
        (by simp)
      change 𝟙 ℋ ≫ x (l ≫ e.functor.map f) ⟨W, f, l, hf, rfl⟩ =
        l ≫ x (e.functor.map f) ⟨W, f, 𝟙 _, hf, (Category.id_comp _).symm⟩ at hxeq
      rw [Category.id_comp] at hxeq
      change (l ≫ e.functor.map f) ≫ (e.toAdjunction.homEquiv X 𝒢).symm t =
        x (l ≫ e.functor.map f) ⟨W, f, l, hf, rfl⟩
      rw [Category.assoc, hcomp_l, ← hxeq]
    · intro β hβ
      apply (e.toAdjunction.homEquiv X 𝒢).injective
      rw [Equiv.apply_symm_apply]
      refine ht₂ (e.toAdjunction.homEquiv X 𝒢 β) fun W f hf => ?_
      dsimp [y]
      rw [← e.toAdjunction.homEquiv_naturality_left]
      exact congrArg (e.toAdjunction.homEquiv W 𝒢)
        (hβ (e.functor.map f) ⟨W, f, 𝟙 _, hf, (Category.id_comp _).symm⟩)
  have hT_mem : S₁.functorPushforward e.functor ∈
      Sheaf.canonicalTopology (Sheaf J₀ (Type u)) (e.functor.obj X) :=
    sheaf_effectiveEpimorphic_mem_canonicalTopology J₀ _ hS₁_push
  have hpull : ∀ ⦃Y : Z⦄ (g : Y ⟶ X), (S₁.pullback g).EffectiveEpimorphic := by
    intro Y g
    have hpull_mem : (S₁.functorPushforward e.functor).pullback (e.functor.map g) ∈
        Sheaf.canonicalTopology (Sheaf J₀ (Type u)) (e.functor.obj Y) :=
      (Sheaf.canonicalTopology (Sheaf J₀ (Type u))).pullback_stable (e.functor.map g) hT_mem
    have hpull_eff : ((S₁.functorPushforward e.functor).pullback
        (e.functor.map g)).EffectiveEpimorphic :=
      ((Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic _).1
        hpull_mem).effectiveEpimorphic
    have hpush_sub : (S₁.functorPushforward e.functor).pullback (e.functor.map g) ≤
        (S₁.pullback g).functorPushforward e.functor := by
      rintro ℋ h ⟨W, s, l, hs, hfac⟩
      let W' := e.inverse.obj ℋ
      let l' : W' ⟶ W := e.inverse.map l ≫ e.unitInv.app W
      let h' : W' ⟶ Y := e.inverse.map h ≫ e.unitInv.app Y
      have hcomm : h' ≫ g = l' ≫ s := by
        have nat_g := e.unitInv.naturality g
        have nat_s := e.unitInv.naturality s
        simp only [Functor.comp_map, Functor.id_map] at nat_g nat_s
        dsimp [h', l']
        rw [Category.assoc, ← nat_g, Category.assoc, ← nat_s,
          ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hfac]
      have hs' : (S₁.pullback g) h' := by
        rw [Sieve.pullback_apply, hcomm]
        exact S₁.downward_closed hs l'
      refine ⟨W', h', e.counitInv.app ℋ, hs', ?_⟩
      have nat_h := e.counitInv.naturality h
      simp only [Functor.id_map, Functor.comp_map] at nat_h
      dsimp [h']
      rw [Functor.map_comp, ← Category.assoc, ← nat_h, Category.assoc,
        e.counitInv_functor_comp]
      exact (Category.comp_id h).symm
    refine equiv_effectiveEpimorphic_of_pushforward e _ ?_
    rw [Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
    intro 𝒢
    refine Presieve.isSheafFor_subsieve_aux (CategoryTheory.yoneda.obj 𝒢) hpush_sub
      ((Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).1 hpull_eff 𝒢)
      fun ℋ k _ => ?_
    have hk_mem : ((S₁.functorPushforward e.functor).pullback (e.functor.map g)).pullback k ∈
        Sheaf.canonicalTopology (Sheaf J₀ (Type u)) ℋ :=
      (Sheaf.canonicalTopology (Sheaf J₀ (Type u))).pullback_stable k hpull_mem
    have hk_eff := ((Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic _).1
      hk_mem).effectiveEpimorphic
    exact ((Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).1 hk_eff 𝒢).isSeparatedFor
  rw [Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro W
  refine Presieve.isSheafFor_subsieve_aux (CategoryTheory.yoneda.obj W) hle
    ((Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda S₁).1 hS₁ W)
    fun Y f _ =>
      ((Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda (S₁.pullback f)).1
        (hpull f) W).isSeparatedFor

/-- A functor `p : C ⥤ Z` into a Grothendieck topos `Z` is continuous for the Grothendieck
topology `K.toGrothendieck` generated by a pretopology `K` if and only if it is
pretopology-continuous (`IsPretopologyContinuous K p`). -/
theorem isContinuousToTopos_toGrothendieck_iff_pretopology {C : Type u} [SmallCategory C]
    [HasPullbacks C] {Z : Type u'} [Category.{u} Z]
    (hZ : CategoryTheory.IsGrothendieckTopos.{u} Z)
    (K : Pretopology C) (p : C ⥤ Z) :
    IsContinuousToTopos K.toGrothendieck p ↔ IsPretopologyContinuous K p := by
  constructor
  · intro hp X R hR
    rw [Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
    intro z
    rw [Presieve.isSheafFor_iff_generate]
    have hmem : Sieve.generate R ∈ K.toGrothendieck X :=
      (Pretopology.mem_toGrothendieck K X (Sieve.generate R)).2 ⟨R, hR, Sieve.le_generate R⟩
    have heff := (Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).1 (hp _ hmem) z
    rwa [Sieve.generate_map_eq_functorPushforward]
  · intro hp X S hS
    obtain ⟨R, hR, hRS⟩ := (Pretopology.mem_toGrothendieck K X S).1 hS
    have hgen_eff : (Sieve.generate (R.map p)).EffectiveEpimorphic := by
      rw [Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
      intro z
      rw [← Presieve.isSheafFor_iff_generate]
      exact (Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).1 (hp R hR) z
    have hle : Sieve.generate (R.map p) ≤ S.functorPushforward p := by
      rw [Sieve.generate_le_iff]
      rintro W _ ⟨hf⟩
      exact ⟨_, _, 𝟙 _, hRS _ _ hf, by simp⟩
    exact effectiveEpimorphic_of_le_of_isGrothendieckTopos hZ hle hgen_eff

/-- Continuity is invariant under natural isomorphism `p ≅ q`. -/
theorem isContinuousToTopos_of_natIso {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
    {J : GrothendieckTopology C} {p q : C ⥤ Z} (e : p ≅ q) (hp : IsContinuousToTopos J p) :
    IsContinuousToTopos J q := by
  intro X S hS
  rw [Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro z
  have hpush : (S.functorPushforward p).arrows.IsSheafFor (CategoryTheory.yoneda.obj z) :=
    (Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).1 (hp S hS) z
  have hmem_q : ∀ {W : Z} {f : W ⟶ p.obj X}, (S.functorPushforward p).arrows f →
      (S.functorPushforward q).arrows (f ≫ e.hom.app X) := by
    rintro W f ⟨Y, g, l, hg, rfl⟩
    refine ⟨Y, g, l ≫ e.hom.app Y, hg, ?_⟩
    rw [Category.assoc, e.hom.naturality g, ← Category.assoc]
  have hmem_p : ∀ {W : Z} {f : W ⟶ q.obj X}, (S.functorPushforward q).arrows f →
      (S.functorPushforward p).arrows (f ≫ e.inv.app X) := by
    rintro W f ⟨Y, g, l, hg, rfl⟩
    refine ⟨Y, g, l ≫ e.inv.app Y, hg, ?_⟩
    rw [Category.assoc, e.inv.naturality g, ← Category.assoc]
  intro x hx
  let y : Presieve.FamilyOfElements (CategoryTheory.yoneda.obj z)
      (S.functorPushforward p).arrows := fun W f hf =>
    x (f ≫ e.hom.app X) (hmem_q hf)
  have hy : y.Compatible := by
    intro W₁ W₂ T g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    have hcomm' : g₁ ≫ (f₁ ≫ e.hom.app X) = g₂ ≫ (f₂ ≫ e.hom.app X) := by
      simp only [← Category.assoc, hcomm]
    exact hx g₁ g₂ (hmem_q hf₁) (hmem_q hf₂) hcomm'
  obtain ⟨t, ht₁, ht₂⟩ := hpush y hy
  refine ⟨e.inv.app X ≫ t, ?_, ?_⟩
  · intro W f hf
    have hfp := hmem_p hf
    have h1 := ht₁ (f ≫ e.inv.app X) hfp
    dsimp [y] at h1
    have heq : (f ≫ e.inv.app X) ≫ e.hom.app X = f := by simp
    have hxeq := hx (𝟙 W) (𝟙 W) (hmem_q hfp) hf (by simp [heq])
    dsimp at hxeq ⊢
    rw [Category.id_comp, Category.id_comp] at hxeq
    rw [← Category.assoc, h1, hxeq]
  · intro β hβ
    have h1 : e.hom.app X ≫ β = t := by
      refine ht₂ (e.hom.app X ≫ β) fun W f hf => ?_
      dsimp [y]
      rw [← Category.assoc]
      exact hβ (f ≫ e.hom.app X) (hmem_q hf)
    calc β = e.inv.app X ≫ e.hom.app X ≫ β := by simp
      _ = e.inv.app X ≫ t := by rw [h1]

/-- Any left adjoint functor `L : X ⥤ Y` (with right adjoint `R : Y ⥤ X`) preserves effective
epimorphic sieves. -/
theorem effectiveEpimorphic_functorPushforward_of_adj
    {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    {L : X ⥤ Y} {R : Y ⥤ X} (adj : L ⊣ R) {A : X} (S : Sieve A) (hS : S.EffectiveEpimorphic) :
    (S.functorPushforward L).EffectiveEpimorphic := by
  rw [Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro B
  rw [← S.generate_sieve, ← Sieve.generate_map_eq_functorPushforward,
    ← Presieve.isSheafFor_iff_generate]
  intro x hx
  have hS_sheaf : S.arrows.IsSheafFor (CategoryTheory.yoneda.obj (R.obj B)) :=
    (Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda S).1 hS (R.obj B)
  let y : Presieve.FamilyOfElements (CategoryTheory.yoneda.obj (R.obj B)) S.arrows :=
    fun W f hf => adj.homEquiv W B (x (L.map f) ⟨hf⟩)
  have hy : y.Compatible := by
    intro W₁ W₂ T g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    have hL : L.map g₁ ≫ L.map f₁ = L.map g₂ ≫ L.map f₂ := by
      rw [← L.map_comp, ← L.map_comp, hcomm]
    have hxeq := hx (L.map g₁) (L.map g₂) ⟨hf₁⟩ ⟨hf₂⟩ hL
    dsimp [y]
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
    exact congrArg (adj.homEquiv T B) hxeq
  obtain ⟨t, ht₁, ht₂⟩ := hS_sheaf y hy
  refine ⟨(adj.homEquiv A B).symm t, ?_, ?_⟩
  · rintro _ _ (@⟨W, f, hf⟩)
    apply (adj.homEquiv W B).injective
    dsimp
    change adj.homEquiv W B (L.map f ≫ (adj.homEquiv A B).symm t) =
      adj.homEquiv W B (x (L.map f) ⟨hf⟩)
    rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
    exact ht₁ f hf
  · intro β hβ
    apply (adj.homEquiv A B).injective
    rw [Equiv.apply_symm_apply]
    refine ht₂ (adj.homEquiv A B β) fun W f hf => ?_
    dsimp [y]
    rw [← adj.homEquiv_naturality_left]
    exact congrArg (adj.homEquiv W B) (hβ (L.map f) ⟨hf⟩)

/-- For any topos morphism `u : ToposMorphism Z (Sheaf J (Type u))`, the composite
`canonicalFunctor J ⋙ u.invImage` is continuous. -/
theorem isContinuousToTopos_canonicalCompInvImage {C : Type u} [SmallCategory C]
    {Z : Type u'} [Category.{v} Z] (J : GrothendieckTopology C)
    (u : ToposMorphism Z (Sheaf J (Type u))) :
    IsContinuousToTopos J (canonicalFunctor J ⋙ u.invImage) := by
  intro X S hS
  have heff := effectiveEpimorphic_functorPushforward_of_adj u.adj
    (S.functorPushforward (canonicalFunctor J))
    (canonicalFunctor_sends_covering_to_effectiveEpimorphic J S hS)
  have hcomp : S.functorPushforward (canonicalFunctor J ⋙ u.invImage) =
      (S.functorPushforward (canonicalFunctor J)).functorPushforward u.invImage :=
    Sieve.functorPushforward_comp (F := canonicalFunctor J) (G := u.invImage) S
  rwa [hcomp]

/-- **Section 9 (`ContFlat[C, Z]`).** A functor `p : C ⥤ Z` into a cocomplete category `Z` is a
continuous flat functor on `(C, J)` if it is flat (`IsFlatFunctor p`) and continuous
(`IsContinuousToTopos J p`). -/
@[expose]
def IsContFlatFunctor {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
    [HasColimitsOfSize.{u, u} Z] (J : GrothendieckTopology C) (p : C ⥤ Z) : Prop :=
  IsFlatFunctor p ∧ IsContinuousToTopos J p

/-- Characterization of `IsContFlatFunctor`. -/
@[simp]
lemma isContFlatFunctor_iff {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
    [HasColimitsOfSize.{u, u} Z] (J : GrothendieckTopology C) (p : C ⥤ Z) :
    IsContFlatFunctor J p ↔ IsFlatFunctor p ∧ IsContinuousToTopos J p :=
  Iff.rfl

/-- The full subcategory `ContFlat[C, Z]` of `C ⥤ Z` consisting of continuous flat functors. -/
abbrev ContFlatFunctor {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (Z : Type u') [Category.{v} Z] [HasColimitsOfSize.{u, u} Z] :=
  ObjectProperty.FullSubcategory (IsContFlatFunctor (C := C) (Z := Z) J)

/-- Continuous flatness is invariant under natural isomorphism `p ≅ q`. -/
theorem isContFlatFunctor_of_natIso {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
    [HasColimitsOfSize.{u, u} Z] {J : GrothendieckTopology C} {p q : C ⥤ Z}
    (e : p ≅ q) (hp : IsContFlatFunctor J p) :
    IsContFlatFunctor J q :=
  ⟨isFlatFunctor_of_natIso e hp.1, isContinuousToTopos_of_natIso e hp.2⟩

/-- A functor `p : C ⥤ Z` into a Grothendieck topos `Z` is continuous and flat for
`K.toGrothendieck` if and only if it is flat and pretopology-continuous for `K`. -/
theorem isContFlatFunctor_toGrothendieck_iff_pretopology {C : Type u} [SmallCategory C]
    [HasPullbacks C] {Z : Type u'} [Category.{u} Z] [HasColimitsOfSize.{u, u} Z]
    (hZ : CategoryTheory.IsGrothendieckTopos.{u} Z) (K : Pretopology C) (p : C ⥤ Z) :
    IsContFlatFunctor K.toGrothendieck p ↔ IsFlatFunctor p ∧ IsPretopologyContinuous K p :=
  and_congr Iff.rfl (isContinuousToTopos_toGrothendieck_iff_pretopology hZ K p)

end ContinuousFunctors

/-! ## 2. Proposition 9.2 -/

section Prop91

variable {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{u} Z]

/-- Forward implication of Proposition 9.2: if `(hp p).obj z` is a `J`-sheaf
for every `z : Z`, then `p` is continuous (no flatness assumption is required for this direction).
-/
theorem isContinuousToTopos_of_forall_isSheaf_hp (J : GrothendieckTopology C) (p : C ⥤ Z)
    (hsh : ∀ z : Z, Presieve.IsSheaf J ((hp p).obj z)) :
    IsContinuousToTopos J p := by
  intro X S hS
  rw [Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro z
  rw [← S.generate_sieve, ← Sieve.generate_map_eq_functorPushforward,
    ← Presieve.isSheafFor_iff_generate]
  intro x hx
  have hFz : Presieve.IsSheafFor ((hp p).obj z) S.arrows := hsh z S hS
  let y : Presieve.FamilyOfElements ((hp p).obj z) S.arrows := fun Y f hf =>
    x (p.map f) ⟨hf⟩
  have hy : y.Compatible := by
    intro Y₁ Y₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    have hmap : p.map g₁ ≫ p.map f₁ = p.map g₂ ≫ p.map f₂ := by
      rw [← p.map_comp, ← p.map_comp, hcomm]
    exact hx (p.map g₁) (p.map g₂) ⟨hf₁⟩ ⟨hf₂⟩ hmap
  obtain ⟨t, ht₁, ht₂⟩ := hFz y hy
  refine ⟨t, ?_, ?_⟩
  · rintro _ _ (@⟨Y, f, hf⟩)
    exact ht₁ f hf
  · intro α hα
    exact ht₂ α fun Y f hf => hα (p.map f) ⟨hf⟩

/-- Converse implication of Proposition 9.2: if `p : C ⥤ Z` is flat and
continuous, then `(hp p).obj z` is a `J`-sheaf for every `z : Z`.

Flatness implies `cocontExt p` preserves finite limits and hence monomorphisms, so the image of
`S.functorInclusion : S.functor ⟶ yoneda.obj X` under `cocontExt p` is a monomorphism through which
every `p.map f` (`f ∈ S`) factors; effective epimorphicity of `S.functorPushforward p` then produces
a two-sided inverse, making `(cocontExt p).map S.functorInclusion` an isomorphism. -/
theorem forall_isSheaf_hp_of_isFlat_isContinuous [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) (p : C ⥤ Z) (hflat : IsFlatFunctor p)
    (hcont : IsContinuousToTopos J p) :
    ∀ z : Z, Presieve.IsSheaf J ((hp p).obj z) := by
  have : PreservesFiniteLimits (cocontExt p) := hflat
  have : PreservesLimitsOfShape WalkingCospan (cocontExt p) := inferInstance
  have hiso : ∀ {X : C} (S : Sieve X), S ∈ J X →
      IsIso ((cocontExt p).map S.functorInclusion) := by
    intro X S hS
    have hlim : IsLimit (PullbackCone.mk (𝟙 ((cocontExt p).obj S.functor))
        (𝟙 ((cocontExt p).obj S.functor)) rfl :
        PullbackCone ((cocontExt p).map S.functorInclusion)
          ((cocontExt p).map S.functorInclusion)) := by
      let c := PullbackCone.isLimitMkIdId S.functorInclusion
      refine IsLimit.equivOfNatIsoOfIso (cospanCompIso (cocontExt p) _ _) _ _ ?_
        (isLimitOfPreserves (cocontExt p) c)
      refine PullbackCone.ext (Iso.refl _)
        (by
          change (cocontExt p).map (𝟙 S.functor) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
          rw [CategoryTheory.Functor.map_id])
        (by
          change (cocontExt p).map (𝟙 S.functor) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
          rw [CategoryTheory.Functor.map_id])
    have hmono_ι : Mono ((cocontExt p).map S.functorInclusion) :=
      PullbackCone.mono_of_isLimitMkIdId _ hlim
    let m : (cocontExt p).obj S.functor ⟶ p.obj X :=
      (cocontExt p).map S.functorInclusion ≫ (cocontExtCompYonedaIso p).inv.app X
    have hmono_m : Mono m := mono_comp _ _
    let s : ∀ {Y : C} (f : Y ⟶ X), S f → (p.obj Y ⟶ (cocontExt p).obj S.functor) :=
      fun f hf =>
        (cocontExtCompYonedaIso p).hom.app _ ≫ (cocontExt p).map (S.toFunctor f hf)
    have hto_inc : ∀ {Y : C} (f : Y ⟶ X) (hf : S f),
        S.toFunctor f hf ≫ S.functorInclusion = CategoryTheory.yoneda.map f := fun _ _ => rfl
    have hs_m : ∀ {Y : C} (f : Y ⟶ X) (hf : S f), s f hf ≫ m = p.map f := by
      intro Y f hf
      change ((cocontExtCompYonedaIso p).hom.app Y ≫ (cocontExt p).map (S.toFunctor f hf)) ≫
        ((cocontExt p).map S.functorInclusion ≫ (cocontExtCompYonedaIso p).inv.app X) = p.map f
      rw [Category.assoc, ← Functor.map_comp_assoc, hto_inc f hf]
      have hnat : (cocontExtCompYonedaIso p).hom.app Y ≫
          (cocontExt p).map (CategoryTheory.yoneda.map f) =
          p.map f ≫ (cocontExtCompYonedaIso p).hom.app X :=
        ((cocontExtCompYonedaIso p).hom.naturality f).symm
      rw [← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    have hpush_sheaf : ∀ W : Z,
        (S.functorPushforward p).arrows.IsSheafFor (CategoryTheory.yoneda.obj W) :=
      (Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).1 (hcont S hS)
    let x : Presieve.FamilyOfElements
        (CategoryTheory.yoneda.obj ((cocontExt p).obj S.functor))
        (S.functorPushforward p).arrows := fun _ _ hw =>
      let st := Presieve.getFunctorPushforwardStructure hw
      st.lift ≫ s st.premap st.cover
    have hx_m : ∀ {W : Z} (w : W ⟶ p.obj X) (hw : (S.functorPushforward p).arrows w),
        x w hw ≫ m = w := by
      intro W w hw
      dsimp [x]
      rw [Category.assoc, hs_m]
      exact (Presieve.getFunctorPushforwardStructure hw).fac.symm
    have hx_compat : x.Compatible := by
      intro W₁ W₂ T g₁ g₂ w₁ w₂ hw₁ hw₂ hcomm
      apply (cancel_mono m).1
      dsimp
      rw [Category.assoc, hx_m w₁ hw₁, Category.assoc, hx_m w₂ hw₂, hcomm]
    obtain ⟨r, hr₁, _⟩ := hpush_sheaf ((cocontExt p).obj S.functor) x hx_compat
    have hrm : r ≫ m = 𝟙 (p.obj X) := by
      refine (hpush_sheaf (p.obj X)).isSeparatedFor.ext fun W w hw => ?_
      have hwr : w ≫ r = x w hw := hr₁ w hw
      change w ≫ r ≫ m = w ≫ 𝟙 (p.obj X)
      rw [← Category.assoc, hwr, hx_m w hw, Category.comp_id]
    have hmr : m ≫ r = 𝟙 ((cocontExt p).obj S.functor) := by
      apply (cancel_mono m).1
      rw [Category.assoc, hrm, Category.comp_id, Category.id_comp]
    have hiso_m : IsIso m := ⟨⟨r, hmr, hrm⟩⟩
    have hmap_eq : (cocontExt p).map S.functorInclusion =
        m ≫ (cocontExtCompYonedaIso p).hom.app X := by
      change (cocontExt p).map S.functorInclusion =
        ((cocontExt p).map S.functorInclusion ≫ (cocontExtCompYonedaIso p).inv.app X) ≫
          (cocontExtCompYonedaIso p).hom.app X
      rw [Category.assoc, Iso.inv_hom_id_app]
      exact (Category.comp_id _).symm
    rw [hmap_eq]
    infer_instance
  intro z X S hS
  rw [Presieve.isSheafFor_iff_yonedaSheafCondition]
  intro f
  have := hiso S hS
  let g₀ : CategoryTheory.yoneda.obj X ⟶ (hp p).obj z :=
    (cocontExtAdj p).homEquiv (CategoryTheory.yoneda.obj X) z
      (inv ((cocontExt p).map S.functorInclusion) ≫
        ((cocontExtAdj p).homEquiv S.functor z).symm f)
  refine ⟨g₀, ?_, ?_⟩
  · dsimp [g₀]
    have hnat := (cocontExtAdj p).homEquiv_naturality_left S.functorInclusion
      (inv ((cocontExt p).map S.functorInclusion) ≫
        ((cocontExtAdj p).homEquiv S.functor z).symm f)
    rw [← hnat, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  · intro g hg
    apply ((cocontExtAdj p).homEquiv (CategoryTheory.yoneda.obj X) z).symm.injective
    dsimp [g₀]
    rw [Equiv.symm_apply_apply]
    apply (IsIso.eq_inv_comp ((cocontExt p).map S.functorInclusion)).2
    have hnat := (cocontExtAdj p).homEquiv_naturality_left_symm S.functorInclusion g
    rw [← hnat, hg]

/-- **Proposition 9.2.** Given a flat functor `p : C ⥤ Z`, `(hp p).obj z`
is a `J`-sheaf for every `z : Z` if and only if `p` is continuous. -/
theorem forall_isSheaf_hp_iff_isContinuous [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) (p : C ⥤ Z) (hflat : IsFlatFunctor p) :
    (∀ z : Z, Presieve.IsSheaf J ((hp p).obj z)) ↔ IsContinuousToTopos J p :=
  ⟨isContinuousToTopos_of_forall_isSheaf_hp J p,
    forall_isSheaf_hp_of_isFlat_isContinuous J p hflat⟩

/-- **Proposition 9.2 (`\label{preyoneda6}`, bundled flat functor form).** Given
`p : FlatFunctor C Z`, `(hp p.obj).obj z` is a `J`-sheaf for every `z : Z` if and only if `p.obj`
is continuous. -/
theorem forall_isSheaf_hp_iff_isContinuous_of_flat [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) (p : FlatFunctor C Z) :
    (∀ z : Z, Presieve.IsSheaf J ((hp p.obj).obj z)) ↔ IsContinuousToTopos J p.obj :=
  forall_isSheaf_hp_iff_isContinuous J p.obj p.property

/-- **Proposition 9.2 (`\label{preyoneda6}`, pretopology form).** Given a flat functor
`p : C ⥤ Z` into a Grothendieck topos `Z` and a pretopology `K` on `C`, `(hp p).obj z` is a
`K.toGrothendieck`-sheaf for every `z : Z` if and only if `p` is pretopology-continuous. -/
theorem forall_isSheaf_hp_iff_isPretopologyContinuous [HasPullbacks C]
    [HasColimitsOfSize.{u, u} Z] (hZ : CategoryTheory.IsGrothendieckTopos.{u} Z)
    (K : Pretopology C) (p : C ⥤ Z) (hflat : IsFlatFunctor p) :
    (∀ z : Z, Presieve.IsSheaf K.toGrothendieck ((hp p).obj z)) ↔
      IsPretopologyContinuous K p :=
  (forall_isSheaf_hp_iff_isContinuous K.toGrothendieck p hflat).trans
    (isContinuousToTopos_toGrothendieck_iff_pretopology hZ K p)

end Prop91

end Papers.arxiv_2312_04716
