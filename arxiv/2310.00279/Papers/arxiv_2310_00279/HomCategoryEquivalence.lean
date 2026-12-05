module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico M. Vitale, "Completion under strong
   homotopy cokernels", arXiv:2310.00279, https://arxiv.org/abs/2310.00279, DOI:
   https://doi.org/10.70930/tac/p06rr0xs. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00279.ArrowExtensionColimits
public import PaperLib.CategoryTheory.Exact.HomotopyTorsion.HomotopyKernel

/-!
# Equivalence of Hom-Categories `HoCok[Arr(A), B] ≃ Colim[A, B]`

This module formalizes the second half of Section 4 of *Completion under strong homotopy cokernels*
(Enrico M. Vitale, `arXiv:2310.00279`) under standard Lean axioms:

- the hom-categories `ColimCat A B` (`Colim[A, B]`, finite-colimit-preserving functors and natural
  transformations) and `HoCokCat A Θ` (`HoCok[Arr(A), B]`, morphisms `(Arrow A, Θ_Δ) → (B, Θ)`
  preserving finite colimits and homotopy cokernels, with 2-morphisms `NullhomotopyNatTrans`);
- the restriction functor `restrictGammaFunctor : HoCokCat A Θ ⥤ ColimCat A B`, the universal
  extension functor `extendGammaFunctor : ColimCat A B ⥤ HoCokCat A Θ` (including its action
  `extendNatTrans` on natural transformations), the natural isomorphisms `extendCompRestrictIso`
  and `restrictCompExtendIso`, and the equivalence of categories `propEquiv`;
- the independence/sufficiency observations of `\label{TextIndHyp}`: obtaining all strong
  `Θ`-cokernels from strong `Θ`-cokernels of identity arrows and `Θ`-strong pushouts, and showing
  that a pre-pointed adjunction triple `C ⊣ U ⊣ D` with `U` full and faithful automatically has
  `Θ`-strong pushouts and all strong `Θ`-cokernels when `B` has pushouts;
- intended-domain non-vacuity witnesses instantiating `propEquiv` and `propExt` on `A = Type` and
  `B = Arrow Type` with `Arrow.nullhomotopyStructure Type`.

## Main declarations

- `Papers.arxiv_2310_00279.ColimCat`, `ColimCat.instCategory`, `ColimCat.ext`,
  `ColimCat.hom_ext`
- `Papers.arxiv_2310_00279.HoCokCat`, `HoCokCat.instCategory`, `HoCokCat.ext`,
  `HoCokCat.hom_ext`
- `Papers.arxiv_2310_00279.restrictGammaFunctor`, `Papers.arxiv_2310_00279.extendNatTrans`,
  `Papers.arxiv_2310_00279.extendGammaFunctor`,
  `Papers.arxiv_2310_00279.extendCompRestrictIso`,
  `Papers.arxiv_2310_00279.restrictCompExtendIso`, `Papers.arxiv_2310_00279.propEquiv`
- `Papers.arxiv_2310_00279.exists_isStrongHomotopyCokernel_of_id_and_strongPushouts`,
  `isStrongHomotopyCokernel_of_isHomotopyCokernel_of_id_and_strongPushouts`,
  `Papers.arxiv_2310_00279.isStrongPushout_of_adjunctionTriple_ofPrecoradical`,
  `Papers.arxiv_2310_00279.exists_isStrongHomotopyCokernel_of_adjunctionTriple_ofPrecoradical`,
  `Papers.arxiv_2310_00279.adjunctionTriple_strongPushouts_and_strongHomotopyCokernels`
- `Papers.arxiv_2310_00279.propEquivArrowType`,
  `Papers.arxiv_2310_00279.exists_nontrivial_propEquiv_and_propExt_type`

## Source correspondence

Corresponds to `main.tex` (`\label{SecUniv1}`, `arXiv:2310.00279`):
- `\label{TextPropEquiv}` -> `ColimCat`, `HoCokCat`
- `\label{PropEquiv}` -> `restrictGammaFunctor`, `extendNatTrans`, `extendGammaFunctor`,
  `extendCompRestrictIso`, `restrictCompExtendIso`, `propEquiv`
- `\label{TextIndHyp}` -> `exists_isStrongHomotopyCokernel_of_id_and_strongPushouts`,
  `isStrongHomotopyCokernel_of_isHomotopyCokernel_of_id_and_strongPushouts`,
  `isStrongPushout_of_adjunctionTriple_ofPrecoradical`,
  `exists_isStrongHomotopyCokernel_of_adjunctionTriple_ofPrecoradical`,
  `adjunctionTriple_strongPushouts_and_strongHomotopyCokernels`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00279

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

/-! ## Hom-categories `Colim[A, B]` and `HoCok[Arr(A), B]` -/

section HomCategories

universe w v₁ v₂ u₁ u₂

/-- The category `Colim[A, B]` whose objects are functors `A ⥤ B` preserving finite colimits and
whose morphisms are natural transformations. -/
structure ColimCat (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B] :
    Type (max u₁ v₁ u₂ v₂) where
  /-- Underlying functor `A ⥤ B`. -/
  obj : A ⥤ B
  /-- Proof that `obj` preserves finite colimits. -/
  preservesFiniteColimits : PreservesFiniteColimits obj := by infer_instance

namespace ColimCat

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

instance instPreservesFiniteColimits (F : ColimCat A B) : PreservesFiniteColimits F.obj :=
  F.preservesFiniteColimits

@[ext]
lemma ext {F G : ColimCat A B} (h : F.obj = G.obj) : F = G := by
  cases F with
  | mk Fobj hF =>
    cases G with
    | mk Gobj hG =>
      dsimp at h
      subst h
      congr!

/-- Category structure on `ColimCat A B` with natural transformations as morphisms. -/
instance instCategory : Category.{max u₁ v₂} (ColimCat A B) where
  Hom F G := F.obj ⟶ G.obj
  id F := 𝟙 F.obj
  comp α β := α ≫ β
  id_comp _ := Category.id_comp _
  comp_id _ := Category.comp_id _
  assoc _ _ _ := Category.assoc _ _ _

@[ext]
lemma hom_ext {F G : ColimCat A B} {α β : F ⟶ G} (h : ∀ X : A, α.app X = β.app X) : α = β :=
  NatTrans.ext (funext h)

@[simp]
lemma id_app (F : ColimCat A B) (X : A) : (𝟙 F : F ⟶ F).app X = 𝟙 (F.obj.obj X) := rfl

@[simp]
lemma comp_app {F G H : ColimCat A B} (α : F ⟶ G) (β : G ⟶ H) (X : A) :
    (α ≫ β : F ⟶ H).app X = α.app X ≫ β.app X := rfl

end ColimCat

/-- The category `HoCok[Arr(A), B]` whose objects are morphisms
`M : (Arrow A, Θ_Δ) → (B, Θ)` preserving finite colimits and homotopy cokernels, and whose
morphisms are 2-morphisms `NullhomotopyNatTrans`. -/
structure HoCokCat (A : Type u₁) [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (Θ : NullhomotopyStructure.{w} B) : Type (max u₁ v₁ u₂ v₂ w) where
  /-- Underlying morphism `(Arrow A, Θ_Δ) → (B, Θ)` of categories with nullhomotopies. -/
  obj : NullhomotopyFunctor (Arrow.nullhomotopyStructure A) Θ
  /-- Proof that `obj.toFunctor` preserves finite colimits. -/
  preservesFiniteColimits : PreservesFiniteColimits obj.toFunctor := by infer_instance
  /-- Proof that `obj` preserves homotopy cokernels. -/
  preservesHomotopyCokernels : PreservesHomotopyCokernels obj

namespace HoCokCat

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
variable {Θ : NullhomotopyStructure.{w} B}

instance instPreservesFiniteColimits (M : HoCokCat A Θ) :
    PreservesFiniteColimits M.obj.toFunctor :=
  M.preservesFiniteColimits

@[ext]
lemma ext {M N : HoCokCat A Θ} (h : M.obj = N.obj) : M = N := by
  cases M with
  | mk Mobj hMF hMC =>
    cases N with
    | mk Nobj hNF hNC =>
      dsimp at h
      subst h
      congr!

/-- Category structure on `HoCokCat A Θ` with 2-morphisms `NullhomotopyNatTrans` as morphisms. -/
instance instCategory : Category.{max u₁ v₁ v₂} (HoCokCat A Θ) where
  Hom M N := NullhomotopyNatTrans M.obj N.obj
  id M := NullhomotopyNatTrans.vId M.obj
  comp μ ν := NullhomotopyNatTrans.vcomp μ ν
  id_comp _ := NullhomotopyNatTrans.ext (Category.id_comp _)
  comp_id _ := NullhomotopyNatTrans.ext (Category.comp_id _)
  assoc _ _ _ := NullhomotopyNatTrans.ext (Category.assoc _ _ _)

@[ext]
lemma hom_ext {M N : HoCokCat A Θ} {μ ν : M ⟶ N}
    (h : ∀ a : Arrow A, μ.toNatTrans.app a = ν.toNatTrans.app a) : μ = ν :=
  NullhomotopyNatTrans.hom_ext h

@[simp]
lemma id_toNatTrans (M : HoCokCat A Θ) :
    (𝟙 M : M ⟶ M).toNatTrans = 𝟙 M.obj.toFunctor := rfl

@[simp]
lemma comp_toNatTrans {M N P : HoCokCat A Θ} (μ : M ⟶ N) (ν : N ⟶ P) :
    (μ ≫ ν : M ⟶ P).toNatTrans = μ.toNatTrans ≫ ν.toNatTrans := rfl

end HoCokCat

end HomCategories

/-! ## Equivalence `HoCokCat A Θ ≌ ColimCat A B` -/

section HomCategoryEquivalence

universe w v₁ v₂ u₁ u₂

section ColimHelpers

variable (A : Type u₁) [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B] (Θ : NullhomotopyStructure.{w} B)

private lemma strongColim_mapCocone
    (hStrongColim : ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ B)
      {c : Cocone K}, IsColimit c → IsStrongColimit Θ c)
    (F : ColimCat A B) :
    ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ A)
      {c : Cocone K}, IsColimit c → IsStrongColimit Θ (F.obj.mapCocone c) := by
  intro J _ _ K c hc
  have : PreservesColimitsOfShape J F.obj := F.preservesFiniteColimits.preservesFiniteColimits J
  exact hStrongColim J (K ⋙ F.obj) (isColimitOfPreserves F.obj hc)

private lemma strongPushout_map_of_colimCat
    (hStrongColim : ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ B)
      {c : Cocone K}, IsColimit c → IsStrongColimit Θ c)
    (F : ColimCat A B)
    {W X Y P : A} {f : W ⟶ X} {g : W ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P}
    (hp : IsPushout f g inl inr) :
    Θ.IsStrongPushout (F.obj.map f) (F.obj.map g) (F.obj.map inl) (F.obj.map inr) := by
  have hs := strongColim_mapCocone A Θ hStrongColim F WalkingSpan (span f g) hp.isColimit
  let e : (span f g ⋙ F.obj) ≅ span (F.obj.map f) (F.obj.map g) :=
    diagramIsoSpan (span f g ⋙ F.obj)
  let cF : PushoutCocone (F.obj.map f) (F.obj.map g) :=
    PushoutCocone.mk (F.obj.map inl) (F.obj.map inr) (by simp only [← F.obj.map_comp, hp.w])
  have hc :
      cF ≅ (Cocone.precompose e.inv).obj (F.obj.mapCocone (PushoutCocone.mk inl inr hp.w)) :=
    Cocone.ext (Iso.refl _) (by rintro (_ | (_ | _)) <;> simp [e, cF])
  exact (isStrongColimit_pushoutCocone_iff Θ (F.obj.map f) (F.obj.map g) (F.obj.map inl)
    (F.obj.map inr) (by simp only [← F.obj.map_comp, hp.w])).1
    (IsStrongColimit.of_natIso e hc hs)

private noncomputable def colimCat_isInitial [HasFiniteColimits A]
    (hStrongColim : ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ B)
      {c : Cocone K}, IsColimit c → IsStrongColimit Θ c)
    (F : ColimCat A B) : IsInitial (F.obj.obj (⊥_ A)) :=
  (isColimitEquivIsInitialOfIsEmpty B _)
    (strongColim_mapCocone A Θ hStrongColim F (Discrete.{0} PEmpty)
      (Functor.empty.{0} A) (colimit.isColimit _)).1.some

private lemma colimCat_isStrongInitial [HasFiniteColimits A]
    (hStrongColim : ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ B)
      {c : Cocone K}, IsColimit c → IsStrongColimit Θ c)
    (F : ColimCat A B) :
    IsStrongInitial Θ (colimCat_isInitial A Θ hStrongColim F) :=
  IsStrongColimit.isStrongInitial_of_isEmpty
    (strongColim_mapCocone A Θ hStrongColim F (Discrete.{0} PEmpty)
      (Functor.empty.{0} A) (colimit.isColimit _))

end ColimHelpers

section RestrictAndExtend

variable (A : Type u₁) [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B] (Θ : NullhomotopyStructure.{w} B)

/-- Restriction along `Γ : A ⥤ Arrow A` defines a functor `HoCokCat A Θ ⥤ ColimCat A B`. -/
@[expose] noncomputable def restrictGammaFunctor [HasFiniteColimits A] :
    HoCokCat A Θ ⥤ ColimCat A B where
  obj M :=
    { obj := gammaFunctor A ⋙ M.obj.toFunctor
      preservesFiniteColimits := comp_preservesFiniteColimits (gammaFunctor A) M.obj.toFunctor }
  map μ := Functor.whiskerLeft (gammaFunctor A) μ.toNatTrans
  map_id M := NatTrans.ext (funext fun X ↦ by
    change (𝟙 M : M ⟶ M).toNatTrans.app ((gammaFunctor A).obj X) = _
    simp)
  map_comp μ ν := NatTrans.ext (funext fun X ↦ by
    change (μ ≫ ν : _ ⟶ _).toNatTrans.app ((gammaFunctor A).obj X) = _
    simp)

@[simp]
lemma restrictGammaFunctor_obj_obj [HasFiniteColimits A] (M : HoCokCat A Θ) :
    ((restrictGammaFunctor A Θ).obj M).obj = gammaFunctor A ⋙ M.obj.toFunctor := rfl

@[simp]
lemma restrictGammaFunctor_map_app [HasFiniteColimits A] {M N : HoCokCat A Θ}
    (μ : M ⟶ N) (X : A) :
    ((restrictGammaFunctor A Θ).map μ).app X = μ.toNatTrans.app ((gammaFunctor A).obj X) := rfl

variable (hStrongCok : ∀ ⦃X Y : B⦄ (g : X ⟶ Y),
  ∃ (Q : B) (q : Y ⟶ Q) (θ : Θ.hom (g ≫ q)), Θ.IsStrongHomotopyCokernel g q θ)

private noncomputable def extendNatTransApp {F G : A ⥤ B} (lam : F ⟶ G) (a : Arrow A) :
    arrowExtObj Θ F (fun _ _ f ↦ hStrongCok (F.map f)) a ⟶
      arrowExtObj Θ G (fun _ _ f ↦ hStrongCok (G.map f)) a :=
  homotopyCokernelMap (lam.naturality a.hom).symm
    (arrowExt_isStrongHomotopyCokernel Θ F (fun _ _ f ↦ hStrongCok (F.map f)) a).1
    (arrowExtNullhomotopy Θ G (fun _ _ f ↦ hStrongCok (G.map f)) a)

private lemma arrowExtLeg_comp_extendNatTransApp {F G : A ⥤ B} (lam : F ⟶ G) (a : Arrow A) :
    arrowExtLeg Θ F (fun _ _ f ↦ hStrongCok (F.map f)) a ≫
        extendNatTransApp A Θ hStrongCok lam a =
      lam.app a.right ≫ arrowExtLeg Θ G (fun _ _ f ↦ hStrongCok (G.map f)) a :=
  comp_homotopyCokernelMap (lam.naturality a.hom).symm
    (arrowExt_isStrongHomotopyCokernel Θ F (fun _ _ f ↦ hStrongCok (F.map f)) a).1
    (arrowExtNullhomotopy Θ G (fun _ _ f ↦ hStrongCok (G.map f)) a)

private lemma heq_whiskerRight_extendNatTransApp {F G : A ⥤ B} (lam : F ⟶ G) (a : Arrow A) :
    HEq (Θ.whiskerRight (arrowExtNullhomotopy Θ F (fun _ _ f ↦ hStrongCok (F.map f)) a)
          (extendNatTransApp A Θ hStrongCok lam a))
      (Θ.whiskerLeft (lam.app a.left)
        (arrowExtNullhomotopy Θ G (fun _ _ f ↦ hStrongCok (G.map f)) a)) :=
  heq_whiskerRight_homotopyCokernelMap (lam.naturality a.hom).symm
    (arrowExt_isStrongHomotopyCokernel Θ F (fun _ _ f ↦ hStrongCok (F.map f)) a).1
    (arrowExtNullhomotopy Θ G (fun _ _ f ↦ hStrongCok (G.map f)) a)

private lemma extendNatTransApp_naturality {F G : A ⥤ B} (lam : F ⟶ G)
    {a b : Arrow A} (sq : a ⟶ b) :
    (arrowExtFunctor Θ F (fun _ _ f ↦ hStrongCok (F.map f))).map sq ≫
        extendNatTransApp A Θ hStrongCok lam b =
      extendNatTransApp A Θ hStrongCok lam a ≫
        (arrowExtFunctor Θ G (fun _ _ f ↦ hStrongCok (G.map f))).map sq := by
  let hCF : ∀ ⦃X Y : A⦄ (f : X ⟶ Y),
      ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map f ≫ q)),
        Θ.IsStrongHomotopyCokernel (F.map f) q θ := fun _ _ f ↦ hStrongCok (F.map f)
  let hCG : ∀ ⦃X Y : A⦄ (f : X ⟶ Y),
      ∃ (Q : B) (q : G.obj Y ⟶ Q) (θ : Θ.hom (G.map f ≫ q)),
        Θ.IsStrongHomotopyCokernel (G.map f) q θ := fun _ _ f ↦ hStrongCok (G.map f)
  refine homotopyCokernel_hom_ext (arrowExt_isStrongHomotopyCokernel Θ F hCF a).1 ?_ ?_
  · calc
      arrowExtLeg Θ F hCF a ≫
          (arrowExtFunctor Θ F hCF).map sq ≫ extendNatTransApp A Θ hStrongCok lam b
        = (arrowExtLeg Θ F hCF a ≫ (arrowExtFunctor Θ F hCF).map sq) ≫
            extendNatTransApp A Θ hStrongCok lam b := (Category.assoc _ _ _).symm
      _ = F.map sq.right ≫ arrowExtLeg Θ F hCF b ≫ extendNatTransApp A Θ hStrongCok lam b := by
          rw [arrowExtLeg_comp_map, Category.assoc]
      _ = (F.map sq.right ≫ lam.app b.right) ≫ arrowExtLeg Θ G hCG b := by
          rw [arrowExtLeg_comp_extendNatTransApp, Category.assoc]
      _ = lam.app a.right ≫ G.map sq.right ≫ arrowExtLeg Θ G hCG b := by
          rw [lam.naturality sq.right, Category.assoc]
      _ = (lam.app a.right ≫ arrowExtLeg Θ G hCG a) ≫ (arrowExtFunctor Θ G hCG).map sq := by
          rw [← arrowExtLeg_comp_map, Category.assoc]
      _ = arrowExtLeg Θ F hCF a ≫
            extendNatTransApp A Θ hStrongCok lam a ≫ (arrowExtFunctor Θ G hCG).map sq := by
          rw [← arrowExtLeg_comp_extendNatTransApp, Category.assoc]
  · have hL : HEq (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCF a)
        ((arrowExtFunctor Θ F hCF).map sq ≫ extendNatTransApp A Θ hStrongCok lam b))
        (Θ.whiskerLeft (F.map sq.left ≫ lam.app b.left) (arrowExtNullhomotopy Θ G hCG b)) := by
      refine (heq_whiskerRight_comp _ _ _).trans ?_
      refine (heq_whiskerRight_congr_eq
          (by rw [Category.assoc, arrowExtLeg_comp_map, ← Category.assoc, ← F.map_comp, ← sq.w,
                F.map_comp, Category.assoc])
          (heq_whiskerRight_arrowExtNullhomotopy_map Θ F hCF sq) rfl).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
      refine (heq_whiskerLeft_congr_eq rfl
          (by rw [Category.assoc, arrowExtLeg_comp_extendNatTransApp, ← Category.assoc,
                lam.naturality b.hom, Category.assoc])
          (heq_whiskerRight_extendNatTransApp A Θ hStrongCok lam b)).trans ?_
      exact (heq_whiskerLeft_comp _ _ _).symm
    have hR : HEq (Θ.whiskerRight (arrowExtNullhomotopy Θ F hCF a)
        (extendNatTransApp A Θ hStrongCok lam a ≫ (arrowExtFunctor Θ G hCG).map sq))
        (Θ.whiskerLeft (lam.app a.left ≫ G.map sq.left) (arrowExtNullhomotopy Θ G hCG b)) := by
      refine (heq_whiskerRight_comp _ _ _).trans ?_
      refine (heq_whiskerRight_congr_eq
          (by rw [Category.assoc, arrowExtLeg_comp_extendNatTransApp, ← Category.assoc,
                lam.naturality a.hom, Category.assoc])
          (heq_whiskerRight_extendNatTransApp A Θ hStrongCok lam a) rfl).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
      refine (heq_whiskerLeft_congr_eq rfl
          (by rw [Category.assoc, arrowExtLeg_comp_map, ← Category.assoc, ← G.map_comp, ← sq.w,
                G.map_comp, Category.assoc])
          (heq_whiskerRight_arrowExtNullhomotopy_map Θ G hCG sq)).trans ?_
      exact (heq_whiskerLeft_comp _ _ _).symm
    exact hL.trans <|
      (heq_whiskerLeft_congr_eq (lam.naturality sq.left) rfl HEq.rfl).trans hR.symm

/-- Action on natural transformations, lifting `lam : F ⟶ G` to a 2-morphism
`arrowExt Θ F ... ⟶ arrowExt Θ G ...`. -/
noncomputable def extendNatTrans [IsReducedInterchange Θ] {F G : A ⥤ B} (lam : F ⟶ G) :
    arrowExt Θ F (fun _ _ f ↦ hStrongCok (F.map f)) ⟶
      arrowExt Θ G (fun _ _ f ↦ hStrongCok (G.map f)) where
  toNatTrans :=
    { app a := extendNatTransApp A Θ hStrongCok lam a
      naturality {a b} sq := extendNatTransApp_naturality A Θ hStrongCok lam sq }
  naturality_nullhomotopy {a b sq} φ := by
    let hCF : ∀ ⦃X Y : A⦄ (f : X ⟶ Y),
        ∃ (Q : B) (q : F.obj Y ⟶ Q) (θ : Θ.hom (F.map f ≫ q)),
          Θ.IsStrongHomotopyCokernel (F.map f) q θ := fun _ _ f ↦ hStrongCok (F.map f)
    let hCG : ∀ ⦃X Y : A⦄ (f : X ⟶ Y),
        ∃ (Q : B) (q : G.obj Y ⟶ Q) (θ : Θ.hom (G.map f ≫ q)),
          Θ.IsStrongHomotopyCokernel (G.map f) q θ := fun _ _ f ↦ hStrongCok (G.map f)
    have hnat : (arrowExtFunctor Θ F hCF).map sq ≫ extendNatTransApp A Θ hStrongCok lam b =
        extendNatTransApp A Θ hStrongCok lam a ≫ (arrowExtFunctor Θ G hCG).map sq :=
      extendNatTransApp_naturality A Θ hStrongCok lam sq
    refine strongHomotopyCokernel_nullhomotopy_ext
      (arrowExt_isStrongHomotopyCokernel Θ F hCF a) (eq_of_heq ?_)
    have hL : HEq (Θ.whiskerLeft (arrowExtLeg Θ F hCF a)
        (Θ.whiskerLeft (extendNatTransApp A Θ hStrongCok lam a)
          ((arrowExt Θ G hCG).mapNullhomotopy φ)))
        (Θ.whiskerLeft (lam.app a.right ≫ G.map φ.1) (arrowExtNullhomotopy Θ G hCG b)) := by
      refine (heq_whiskerLeft_comp _ _ _).symm.trans ?_
      refine (heq_whiskerLeft_congr_eq
          (arrowExtLeg_comp_extendNatTransApp A Θ hStrongCok lam a) rfl HEq.rfl).trans ?_
      refine (heq_whiskerLeft_comp _ _ _).trans ?_
      refine (heq_whiskerLeft_congr_eq rfl
          (by
            dsimp only [arrowExt_toFunctor]
            rw [arrowExtLeg_comp_map, ← Category.assoc, ← G.map_comp, φ.2.2])
          (heq_whiskerLeft_arrowExtLeg_mapNullhomotopy Θ G hCG φ)).trans ?_
      exact (heq_whiskerLeft_comp _ _ _).symm
    have hR : HEq (Θ.whiskerLeft (arrowExtLeg Θ F hCF a)
        (Θ.congr hnat (Θ.whiskerRight ((arrowExt Θ F hCF).mapNullhomotopy φ)
          (extendNatTransApp A Θ hStrongCok lam b))))
        (Θ.whiskerLeft (F.map φ.1 ≫ lam.app b.left) (arrowExtNullhomotopy Θ G hCG b)) := by
      refine (heq_whiskerLeft_congr_eq rfl hnat.symm (heq_congr_eq _ _)).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).symm.trans ?_
      refine (heq_whiskerRight_congr_eq
          (by
            dsimp only [arrowExt_toFunctor]
            rw [arrowExtLeg_comp_map, ← Category.assoc, ← F.map_comp, φ.2.2])
          (heq_whiskerLeft_arrowExtLeg_mapNullhomotopy Θ F hCF φ) rfl).trans ?_
      refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
      refine (heq_whiskerLeft_congr_eq rfl
          (by rw [Category.assoc, arrowExtLeg_comp_extendNatTransApp, ← Category.assoc,
                lam.naturality b.hom, Category.assoc])
          (heq_whiskerRight_extendNatTransApp A Θ hStrongCok lam b)).trans ?_
      exact (heq_whiskerLeft_comp _ _ _).symm
    exact hL.trans <|
      (heq_whiskerLeft_congr_eq (lam.naturality φ.1).symm rfl HEq.rfl).trans hR.symm

@[reassoc (attr := simp)]
lemma arrowExtLeg_comp_extendNatTrans [IsReducedInterchange Θ] {F G : A ⥤ B}
    (lam : F ⟶ G) (a : Arrow A) :
    arrowExtLeg Θ F (fun _ _ f ↦ hStrongCok (F.map f)) a ≫
        (extendNatTrans A Θ hStrongCok lam).toNatTrans.app a =
      lam.app a.right ≫ arrowExtLeg Θ G (fun _ _ f ↦ hStrongCok (G.map f)) a :=
  arrowExtLeg_comp_extendNatTransApp A Θ hStrongCok lam a

lemma heq_whiskerRight_arrowExtNullhomotopy_extendNatTrans [IsReducedInterchange Θ]
    {F G : A ⥤ B} (lam : F ⟶ G) (a : Arrow A) :
    HEq (Θ.whiskerRight (arrowExtNullhomotopy Θ F (fun _ _ f ↦ hStrongCok (F.map f)) a)
          ((extendNatTrans A Θ hStrongCok lam).toNatTrans.app a))
      (Θ.whiskerLeft (lam.app a.left)
        (arrowExtNullhomotopy Θ G (fun _ _ f ↦ hStrongCok (G.map f)) a)) :=
  heq_whiskerRight_extendNatTransApp A Θ hStrongCok lam a

variable [HasFiniteColimits A] [IsReducedInterchange Θ]
variable (hStrongColim : ∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ B)
  {c : Cocone K}, IsColimit c → IsStrongColimit Θ c)

/-- Universal extension along `Γ : A ⥤ Arrow A` defines a functor `ColimCat A B ⥤ HoCokCat A Θ`. -/
noncomputable def extendGammaFunctor : ColimCat A B ⥤ HoCokCat A Θ where
  obj F :=
    { obj := arrowExt Θ F.obj (fun _ _ a ↦ hStrongCok (F.obj.map a))
      preservesFiniteColimits :=
        arrowExt_preservesFiniteColimits Θ F.obj (fun _ _ a ↦ hStrongCok (F.obj.map a))
          (strongColim_mapCocone A Θ hStrongColim F)
      preservesHomotopyCokernels :=
        (arrowExt_sendsHomotopyCokernelsToStrong Θ F.obj (fun _ _ a ↦ hStrongCok (F.obj.map a))
          (fun _ _ _ f g ↦ strongPushout_map_of_colimCat A Θ hStrongColim F
            (IsPushout.of_hasPushout f g))).preservesHomotopyCokernels }
  map lam := extendNatTrans A Θ hStrongCok lam
  map_id F := NullhomotopyNatTrans.hom_ext fun a ↦ by
    change extendNatTransApp A Θ hStrongCok (𝟙 F.obj) a = 𝟙 _
    exact homotopyCokernelMap_id
      (arrowExt_isStrongHomotopyCokernel Θ F.obj (fun _ _ f ↦ hStrongCok (F.obj.map f)) a).1
  map_comp {F G H} lam μ := NullhomotopyNatTrans.hom_ext fun a ↦ by
    change extendNatTransApp A Θ hStrongCok (lam ≫ μ) a =
      extendNatTransApp A Θ hStrongCok lam a ≫ extendNatTransApp A Θ hStrongCok μ a
    exact (homotopyCokernelMap_comp
      (lam.naturality a.hom).symm (μ.naturality a.hom).symm
      (arrowExt_isStrongHomotopyCokernel Θ F.obj (fun _ _ f ↦ hStrongCok (F.obj.map f)) a).1
      (arrowExt_isStrongHomotopyCokernel Θ G.obj (fun _ _ f ↦ hStrongCok (G.obj.map f)) a).1
      (arrowExtNullhomotopy Θ H.obj (fun _ _ f ↦ hStrongCok (H.obj.map f)) a)).symm

@[simp]
lemma extendGammaFunctor_obj_obj (F : ColimCat A B) :
    ((extendGammaFunctor A Θ hStrongCok hStrongColim).obj F).obj =
      arrowExt Θ F.obj (fun _ _ a ↦ hStrongCok (F.obj.map a)) := by rfl

lemma heq_extendGammaFunctor_map_toNatTrans {F G : ColimCat A B} (lam : F ⟶ G) :
    HEq ((extendGammaFunctor A Θ hStrongCok hStrongColim).map lam).toNatTrans
      (extendNatTrans A Θ hStrongCok lam).toNatTrans := by rfl

/-- Natural isomorphism `extendGammaFunctor ⋙ restrictGammaFunctor ≅ 𝟭 (ColimCat A B)`. -/
noncomputable def extendCompRestrictIso :
    extendGammaFunctor A Θ hStrongCok hStrongColim ⋙ restrictGammaFunctor A Θ ≅
      𝟭 (ColimCat A B) :=
  NatIso.ofComponents
    (fun F ↦
      let e := gammaCompArrowExtIso Θ F.obj (colimCat_isInitial A Θ hStrongColim F)
        (colimCat_isStrongInitial A Θ hStrongColim F) (fun _ _ a ↦ hStrongCok (F.obj.map a))
      { hom := e.hom
        inv := e.inv
        hom_inv_id := e.hom_inv_id
        inv_hom_id := e.inv_hom_id })
    (fun {F G} lam ↦ by
      apply ColimCat.hom_ext
      intro X
      let eF := gammaCompArrowExtIso Θ F.obj (colimCat_isInitial A Θ hStrongColim F)
        (colimCat_isStrongInitial A Θ hStrongColim F) (fun _ _ a ↦ hStrongCok (F.obj.map a))
      let eG := gammaCompArrowExtIso Θ G.obj (colimCat_isInitial A Θ hStrongColim G)
        (colimCat_isStrongInitial A Θ hStrongColim G) (fun _ _ a ↦ hStrongCok (G.obj.map a))
      change (extendNatTrans A Θ hStrongCok lam).toNatTrans.app ((gammaFunctor A).obj X) ≫
          eG.hom.app X = eF.hom.app X ≫ lam.app X
      have h1 : arrowExtLeg Θ F.obj (fun _ _ a ↦ hStrongCok (F.obj.map a))
            ((gammaFunctor A).obj X) ≫
            (extendNatTrans A Θ hStrongCok lam).toNatTrans.app ((gammaFunctor A).obj X) =
          lam.app X ≫ arrowExtLeg Θ G.obj (fun _ _ a ↦ hStrongCok (G.obj.map a))
            ((gammaFunctor A).obj X) :=
        arrowExtLeg_comp_extendNatTrans A Θ hStrongCok lam ((gammaFunctor A).obj X)
      have h2 : arrowExtLeg Θ G.obj (fun _ _ a ↦ hStrongCok (G.obj.map a))
            ((gammaFunctor A).obj X) ≫ eG.hom.app X = 𝟙 (G.obj.obj X) :=
        arrowExtLeg_gamma_comp_hom Θ G.obj (colimCat_isInitial A Θ hStrongColim G)
          (colimCat_isStrongInitial A Θ hStrongColim G)
          (fun _ _ a ↦ hStrongCok (G.obj.map a)) X
      have hEq : eF.inv.app X ≫
          ((extendNatTrans A Θ hStrongCok lam).toNatTrans.app ((gammaFunctor A).obj X) ≫
            eG.hom.app X) = eF.inv.app X ≫ (eF.hom.app X ≫ lam.app X) := by
        rw [← Category.assoc]
        have hF : eF.inv.app X =
            arrowExtLeg Θ F.obj (fun _ _ a ↦ hStrongCok (F.obj.map a)) ((gammaFunctor A).obj X) :=
          gammaCompArrowExtIso_inv_app Θ F.obj (colimCat_isInitial A Θ hStrongColim F)
            (colimCat_isStrongInitial A Θ hStrongColim F) (fun _ _ a ↦ hStrongCok (F.obj.map a)) X
        have hL : (eF.inv.app X ≫
              (extendNatTrans A Θ hStrongCok lam).toNatTrans.app ((gammaFunctor A).obj X)) ≫
              eG.hom.app X =
            lam.app X := by
          calc
            (eF.inv.app X ≫
                (extendNatTrans A Θ hStrongCok lam).toNatTrans.app ((gammaFunctor A).obj X)) ≫
                eG.hom.app X
              = (lam.app X ≫ arrowExtLeg Θ G.obj (fun _ _ a ↦ hStrongCok (G.obj.map a))
                  ((gammaFunctor A).obj X)) ≫ eG.hom.app X := by
                have hstep : eF.inv.app X ≫
                    (extendNatTrans A Θ hStrongCok lam).toNatTrans.app ((gammaFunctor A).obj X) =
                  lam.app X ≫ arrowExtLeg Θ G.obj (fun _ _ a ↦ hStrongCok (G.obj.map a))
                    ((gammaFunctor A).obj X) := by
                  rw [hF]
                  exact h1
                exact congrArg (· ≫ eG.hom.app X) hstep
            _ = lam.app X ≫ (arrowExtLeg Θ G.obj (fun _ _ a ↦ hStrongCok (G.obj.map a))
                  ((gammaFunctor A).obj X) ≫ eG.hom.app X) := Category.assoc _ _ _
            _ = lam.app X ≫ 𝟙 (G.obj.obj X) := congrArg (lam.app X ≫ ·) h2
            _ = lam.app X := Category.comp_id _
        rw [hL, ← Category.assoc, eF.inv_hom_id_app X, Category.id_comp]
      exact (cancel_epi (eF.inv.app X)).1 hEq)

/-- Natural isomorphism `restrictGammaFunctor ⋙ extendGammaFunctor ≅ 𝟭 (HoCokCat A Θ)`. -/
noncomputable def restrictCompExtendIso :
    restrictGammaFunctor A Θ ⋙ extendGammaFunctor A Θ hStrongCok hStrongColim ≅
      𝟭 (HoCokCat A Θ) :=
  NatIso.ofComponents
    (fun M ↦
      let e := arrowExtIsoOfPreservesHomotopyCokernels Θ (gammaFunctor A ⋙ M.obj.toFunctor)
        (fun _ _ a ↦ hStrongCok ((gammaFunctor A ⋙ M.obj.toFunctor).map a))
        M.obj M.preservesHomotopyCokernels (Iso.refl _)
      { hom := e.hom
        inv := e.inv
        hom_inv_id := e.hom_inv_id
        inv_hom_id := e.inv_hom_id })
    (fun {M N} μ ↦ by
      apply HoCokCat.hom_ext
      intro a
      suffices ∀ {al ar : A} (ah : al ⟶ ar),
          ((restrictGammaFunctor A Θ ⋙
              extendGammaFunctor A Θ hStrongCok hStrongColim).map μ).toNatTrans.app (Arrow.mk ah) ≫
            (arrowExtIsoOfPreservesHomotopyCokernels Θ (gammaFunctor A ⋙ N.obj.toFunctor)
              (fun _ _ f ↦ hStrongCok ((gammaFunctor A ⋙ N.obj.toFunctor).map f))
              N.obj N.preservesHomotopyCokernels (Iso.refl _)).hom.toNatTrans.app (Arrow.mk ah) =
          (arrowExtIsoOfPreservesHomotopyCokernels Θ (gammaFunctor A ⋙ M.obj.toFunctor)
            (fun _ _ f ↦ hStrongCok ((gammaFunctor A ⋙ M.obj.toFunctor).map f))
            M.obj M.preservesHomotopyCokernels (Iso.refl _)).hom.toNatTrans.app (Arrow.mk ah) ≫
            μ.toNatTrans.app (Arrow.mk ah) by
        exact this a.hom
      intro al ar ah
      let a : Arrow A := Arrow.mk ah
      let FM := gammaFunctor A ⋙ M.obj.toFunctor
      let FN := gammaFunctor A ⋙ N.obj.toFunctor
      let hCM : ∀ ⦃X Y : A⦄ (f : X ⟶ Y),
          ∃ (Q : B) (q : FM.obj Y ⟶ Q) (θ : Θ.hom (FM.map f ≫ q)),
            Θ.IsStrongHomotopyCokernel (FM.map f) q θ := fun _ _ f ↦ hStrongCok (FM.map f)
      let hCN : ∀ ⦃X Y : A⦄ (f : X ⟶ Y),
          ∃ (Q : B) (q : FN.obj Y ⟶ Q) (θ : Θ.hom (FN.map f ≫ q)),
            Θ.IsStrongHomotopyCokernel (FN.map f) q θ := fun _ _ f ↦ hStrongCok (FN.map f)
      let lam : FM ⟶ FN := Functor.whiskerLeft (gammaFunctor A) μ.toNatTrans
      let m := (arrowExtIsoOfPreservesHomotopyCokernels Θ FM hCM M.obj
        M.preservesHomotopyCokernels (Iso.refl _)).hom.toNatTrans.app a
      let n := (arrowExtIsoOfPreservesHomotopyCokernels Θ FN hCN N.obj
        N.preservesHomotopyCokernels (Iso.refl _)).hom.toNatTrans.app a
      change (extendNatTrans A Θ hStrongCok lam).toNatTrans.app a ≫ n = m ≫ μ.toNatTrans.app a
      have hleg_lam : arrowExtLeg Θ FM hCM a ≫
            (extendNatTrans A Θ hStrongCok lam).toNatTrans.app a =
          lam.app ar ≫ arrowExtLeg Θ FN hCN a :=
        arrowExtLeg_comp_extendNatTrans A Θ hStrongCok lam a
      have hleg_m : arrowExtLeg Θ FM hCM a ≫ m = M.obj.toFunctor.map (gammaCokernelLeg A ah) := by
        have h := arrowExtLeg_comp_isoOfPreserves_hom Θ FM hCM M.obj
          M.preservesHomotopyCokernels (Iso.refl _) a
        rw [Iso.refl_inv, NatTrans.id_app, Category.id_comp] at h
        exact h
      have hleg_n : arrowExtLeg Θ FN hCN a ≫ n = N.obj.toFunctor.map (gammaCokernelLeg A ah) := by
        have h := arrowExtLeg_comp_isoOfPreserves_hom Θ FN hCN N.obj
          N.preservesHomotopyCokernels (Iso.refl _) a
        rw [Iso.refl_inv, NatTrans.id_app, Category.id_comp] at h
        exact h
      refine homotopyCokernel_hom_ext (arrowExt_isStrongHomotopyCokernel Θ FM hCM a).1 ?_ ?_
      · calc
          arrowExtLeg Θ FM hCM a ≫ (extendNatTrans A Θ hStrongCok lam).toNatTrans.app a ≫ n
            = (arrowExtLeg Θ FM hCM a ≫ (extendNatTrans A Θ hStrongCok lam).toNatTrans.app a) ≫ n
              := (Category.assoc _ _ _).symm
          _ = (lam.app ar ≫ arrowExtLeg Θ FN hCN a) ≫ n := congrArg (· ≫ n) hleg_lam
          _ = lam.app ar ≫ arrowExtLeg Θ FN hCN a ≫ n := Category.assoc _ _ _
          _ = μ.toNatTrans.app ((gammaFunctor A).obj ar) ≫
                N.obj.toFunctor.map (gammaCokernelLeg A ah) := congrArg (lam.app ar ≫ ·) hleg_n
          _ = M.obj.toFunctor.map (gammaCokernelLeg A ah) ≫ μ.toNatTrans.app a :=
              (μ.toNatTrans.naturality (gammaCokernelLeg A ah)).symm
          _ = (arrowExtLeg Θ FM hCM a ≫ m) ≫ μ.toNatTrans.app a :=
              congrArg (· ≫ μ.toNatTrans.app a) hleg_m.symm
          _ = arrowExtLeg Θ FM hCM a ≫ m ≫ μ.toNatTrans.app a := Category.assoc _ _ _
      · have hL : HEq (Θ.whiskerRight (arrowExtNullhomotopy Θ FM hCM a)
            ((extendNatTrans A Θ hStrongCok lam).toNatTrans.app a ≫ n))
            (Θ.whiskerLeft (μ.toNatTrans.app ((gammaFunctor A).obj al))
              (N.obj.mapNullhomotopy (gammaCokernelNullhomotopy A ah))) := by
          refine (heq_whiskerRight_comp _ _ _).trans ?_
          have hsq1 : (FM.map a.hom ≫ arrowExtLeg Θ FM hCM a) ≫
                (extendNatTrans A Θ hStrongCok lam).toNatTrans.app a =
              lam.app a.left ≫ FN.map a.hom ≫ arrowExtLeg Θ FN hCN a := by
            let eL : arrowExtObj Θ FM hCM a ⟶ arrowExtObj Θ FN hCN a :=
              (extendNatTrans A Θ hStrongCok lam).toNatTrans.app a
            change (FM.map a.hom ≫ arrowExtLeg Θ FM hCM a) ≫ eL = _
            have hleg_lam' : arrowExtLeg Θ FM hCM a ≫ eL =
                lam.app a.right ≫ arrowExtLeg Θ FN hCN a := hleg_lam
            rw [Category.assoc, hleg_lam', ← Category.assoc, lam.naturality a.hom, Category.assoc]
          refine (heq_whiskerRight_congr_eq hsq1
              (heq_whiskerRight_arrowExtNullhomotopy_extendNatTrans A Θ hStrongCok lam a) rfl).trans
              ?_
          refine (heq_whiskerRight_whiskerLeft _ _ _).trans ?_
          have hsq2 : (FN.map a.hom ≫ arrowExtLeg Θ FN hCN a) ≫ n =
              (Iso.refl (gammaFunctor A ⋙ N.obj.toFunctor)).inv.app a.left ≫
                N.obj.toFunctor.map ((gammaFunctor A).map a.hom ≫ gammaCokernelLeg A a.hom) := by
            calc
              (FN.map a.hom ≫ arrowExtLeg Θ FN hCN a) ≫ n
                = FN.map a.hom ≫ arrowExtLeg Θ FN hCN a ≫ n := Category.assoc _ _ _
              _ = FN.map a.hom ≫ N.obj.toFunctor.map (gammaCokernelLeg A ah) :=
                  congrArg (FN.map a.hom ≫ ·) hleg_n
              _ = 𝟙 _ ≫ N.obj.toFunctor.map ((gammaFunctor A).map a.hom ≫
                    gammaCokernelLeg A a.hom) := by
                  rw [Category.id_comp, N.obj.toFunctor.map_comp]; rfl
          refine (heq_whiskerLeft_congr_eq rfl hsq2
              (heq_whiskerRight_arrowExtNullhomotopy_isoOfPreserves_hom Θ FN hCN N.obj
                N.preservesHomotopyCokernels (Iso.refl _) a)).trans ?_
          exact heq_whiskerLeft_congr_eq rfl (Category.id_comp _) (heq_whiskerLeft_id _)
        have hR : HEq (Θ.whiskerRight (arrowExtNullhomotopy Θ FM hCM a) (m ≫ μ.toNatTrans.app a))
            (Θ.whiskerRight (M.obj.mapNullhomotopy (gammaCokernelNullhomotopy A ah))
              (μ.toNatTrans.app a)) := by
          refine (heq_whiskerRight_comp _ _ _).trans ?_
          have hsq3 : (FM.map a.hom ≫ arrowExtLeg Θ FM hCM a) ≫ m =
              (Iso.refl (gammaFunctor A ⋙ M.obj.toFunctor)).inv.app a.left ≫
                M.obj.toFunctor.map ((gammaFunctor A).map a.hom ≫ gammaCokernelLeg A a.hom) := by
            calc
              (FM.map a.hom ≫ arrowExtLeg Θ FM hCM a) ≫ m
                = FM.map a.hom ≫ arrowExtLeg Θ FM hCM a ≫ m := Category.assoc _ _ _
              _ = FM.map a.hom ≫ M.obj.toFunctor.map (gammaCokernelLeg A ah) :=
                  congrArg (FM.map a.hom ≫ ·) hleg_m
              _ = 𝟙 _ ≫ M.obj.toFunctor.map ((gammaFunctor A).map a.hom ≫
                    gammaCokernelLeg A a.hom) := by
                  rw [Category.id_comp, M.obj.toFunctor.map_comp]; rfl
          refine (heq_whiskerRight_congr_eq hsq3
              (heq_whiskerRight_arrowExtNullhomotopy_isoOfPreserves_hom Θ FM hCM M.obj
                M.preservesHomotopyCokernels (Iso.refl _) a) rfl).trans ?_
          exact heq_whiskerRight_congr_eq (Category.id_comp _) (heq_whiskerLeft_id _) rfl
        have hμ : HEq (Θ.whiskerLeft (μ.toNatTrans.app ((gammaFunctor A).obj al))
            (N.obj.mapNullhomotopy (gammaCokernelNullhomotopy A ah)))
            (Θ.whiskerRight (M.obj.mapNullhomotopy (gammaCokernelNullhomotopy A ah))
              (μ.toNatTrans.app a)) := by
          rw [μ.naturality_nullhomotopy (gammaCokernelNullhomotopy A ah)]
          exact heq_congr_eq _ _
        exact hL.trans (hμ.trans hR.symm))

/-- Under `[HasFiniteColimits A]`, `[IsReducedInterchange Θ]`, `Θ`-strongness of finite colimits in
`B`, and existence of strong `Θ`-cokernels in `B`, restriction along `Γ` and universal extension
form an equivalence of categories `HoCokCat A Θ ≌ ColimCat A B`. -/
noncomputable def propEquiv : HoCokCat A Θ ≌ ColimCat A B :=
  CategoryTheory.Equivalence.mk
    (restrictGammaFunctor A Θ)
    (extendGammaFunctor A Θ hStrongCok hStrongColim)
    (restrictCompExtendIso A Θ hStrongCok hStrongColim).symm
    (extendCompRestrictIso A Θ hStrongCok hStrongColim)

@[simp]
lemma propEquiv_functor :
    (propEquiv A Θ hStrongCok hStrongColim).functor = restrictGammaFunctor A Θ := by rfl

@[simp]
lemma propEquiv_inverse :
    (propEquiv A Θ hStrongCok hStrongColim).inverse =
      extendGammaFunctor A Θ hStrongCok hStrongColim := by rfl

end RestrictAndExtend

end HomCategoryEquivalence

/-! ## Sufficiency and independence observations -/

section IndependenceObservations

universe w v₁ v₂ u₁ u₂

/-- If `B` has pushouts that are `Θ`-strong and every identity arrow `𝟙 X` admits a strong
`Θ`-cokernel, then every arrow `g : X ⟶ Y` in `B` admits a strong `Θ`-cokernel (constructed as the
pushout of the strong `Θ`-cokernel of `𝟙 X` along `g`). -/
theorem exists_isStrongHomotopyCokernel_of_id_and_strongPushouts
    {B : Type u₁} [Category.{v₁} B] [HasPushouts B] (Θ : NullhomotopyStructure.{w} B)
    (hStrongPush : ∀ ⦃Z X Y P : B⦄ {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P},
      IsPushout f g inl inr → Θ.IsStrongPushout f g inl inr)
    (hIdCok : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)),
      Θ.IsStrongHomotopyCokernel (𝟙 X) q θ)
    {X Y : B} (g : X ⟶ Y) :
    ∃ (Q : B) (q : Y ⟶ Q) (θ : Θ.hom (g ≫ q)), Θ.IsStrongHomotopyCokernel g q θ := by
  obtain ⟨Q, q, θ, hs⟩ := hIdCok X
  exact ⟨pushout g q, pushout.inl g q, _,
    hs.of_isStrongPushout (hStrongPush (IsPushout.of_hasPushout g q))⟩

/-- If `B` has `Θ`-strong pushouts and strong `Θ`-cokernels of identity arrows, then every
`Θ`-homotopy cokernel in `B` is automatically strong. -/
theorem isStrongHomotopyCokernel_of_isHomotopyCokernel_of_id_and_strongPushouts
    {B : Type u₁} [Category.{v₁} B] [HasPushouts B] (Θ : NullhomotopyStructure.{w} B)
    (hStrongPush : ∀ ⦃Z X Y P : B⦄ {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P},
      IsPushout f g inl inr → Θ.IsStrongPushout f g inl inr)
    (hIdCok : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)),
      Θ.IsStrongHomotopyCokernel (𝟙 X) q θ)
    {X Y Q : B} {g : X ⟶ Y} {q : Y ⟶ Q} {θ : Θ.hom (g ≫ q)}
    (hc : Θ.IsHomotopyCokernel g q θ) : Θ.IsStrongHomotopyCokernel g q θ :=
  let ⟨_, _, _, hs⟩ :=
    exists_isStrongHomotopyCokernel_of_id_and_strongPushouts Θ hStrongPush hIdCok g
  isStrongHomotopyCokernel_of_isHomotopyCokernel hc hs

/-- For an adjunction triple `C ⊣ U ⊣ D` with `U` full and faithful, every pushout square in `B` is
strong for the induced nullhomotopy structure `NullhomotopyStructure.ofPrecoradical t.adj₁.unit`. -/
theorem isStrongPushout_of_adjunctionTriple_ofPrecoradical
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C D : B ⥤ A} {U : A ⥤ B} (t : Adjunction.Triple C U D) [U.Full] [U.Faithful]
    {Z X Y P : B} {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P}
    (hp : IsPushout f g inl inr) :
    (NullhomotopyStructure.ofPrecoradical t.adj₁.unit).IsStrongPushout f g inl inr :=
  (NullhomotopyStructure.isStrongPushout_iff_of_iso
    (Adjunction.Triple.precoradicalIsoPreradical t) _ _ _ _).2
    (NullhomotopyStructure.isStrongPushout_ofPreradical t.adj₂.counit hp)

/-- For an adjunction triple `C ⊣ U ⊣ D` with `U` full and faithful, if `B` has pushouts then every
morphism in `B` has a strong homotopy cokernel for
`NullhomotopyStructure.ofPrecoradical t.adj₁.unit`. -/
theorem exists_isStrongHomotopyCokernel_of_adjunctionTriple_ofPrecoradical
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C D : B ⥤ A} {U : A ⥤ B} (t : Adjunction.Triple C U D) [U.Full] [U.Faithful]
    [HasPushouts B] {X Y : B} (g : X ⟶ Y) :
    ∃ (Q : B) (q : Y ⟶ Q) (θ : (NullhomotopyStructure.ofPrecoradical t.adj₁.unit).hom (g ≫ q)),
      (NullhomotopyStructure.ofPrecoradical t.adj₁.unit).IsStrongHomotopyCokernel g q θ :=
  Adjunction.Triple.exists_isStrongHomotopyCokernel_ofPrecoradical t g

/-- Given an adjunction triple `C ⊣ U ⊣ D` with `U` full and faithful and `[HasPushouts B]`, all
pushouts in `B` are strong and all morphisms in `B` admit strong homotopy cokernels for
`Θ := NullhomotopyStructure.ofPrecoradical t.adj₁.unit`. -/
theorem adjunctionTriple_strongPushouts_and_strongHomotopyCokernels
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C D : B ⥤ A} {U : A ⥤ B} (t : Adjunction.Triple C U D) [U.Full] [U.Faithful]
    [HasPushouts B] :
    (∀ ⦃Z X Y P : B⦄ {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P},
      IsPushout f g inl inr →
        (NullhomotopyStructure.ofPrecoradical t.adj₁.unit).IsStrongPushout f g inl inr) ∧
    (∀ ⦃X Y : B⦄ (g : X ⟶ Y),
      ∃ (Q : B) (q : Y ⟶ Q) (θ : (NullhomotopyStructure.ofPrecoradical t.adj₁.unit).hom (g ≫ q)),
        (NullhomotopyStructure.ofPrecoradical t.adj₁.unit).IsStrongHomotopyCokernel g q θ) :=
  ⟨fun _ _ _ _ _ _ _ _ hp ↦ isStrongPushout_of_adjunctionTriple_ofPrecoradical t hp,
   fun _ _ g ↦ exists_isStrongHomotopyCokernel_of_adjunctionTriple_ofPrecoradical t g⟩

end IndependenceObservations

/-! ## Intended-domain non-vacuity witnesses -/

section Witnesses

/-- Concrete instantiation of `propEquiv` on the non-degenerate categories `A = Type` and
`B = Arrow Type` equipped with `Arrow.nullhomotopyStructure Type`. -/
noncomputable def propEquivArrowType :
    HoCokCat Type (Arrow.nullhomotopyStructure Type) ≌ ColimCat Type (Arrow Type) :=
  propEquiv Type (Arrow.nullhomotopyStructure Type)
    (fun _ _ g ↦ Arrow.exists_isStrongHomotopyCokernel g)
    (fun _ _ _ K _ hc ↦ isStrongColimit_arrow K hc)

@[simp]
lemma propEquivArrowType_functor :
    propEquivArrowType.functor =
      restrictGammaFunctor Type (Arrow.nullhomotopyStructure Type) := by rfl

/-- The identity nullhomotopy functor preserves all homotopy cokernels. -/
theorem preservesHomotopyCokernels_id {C : Type*} [Category C]
    (Θ : NullhomotopyStructure C) : PreservesHomotopyCokernels (NullhomotopyFunctor.id Θ) := by
  intro X Y Q g q θ hc
  have h : ∀ (F : NullhomotopyFunctor Θ Θ) (hF : F.toFunctor = 𝟭 C)
      (hM : ∀ ⦃A B : C⦄ {u : A ⟶ B} (φ : Θ.hom u), HEq (F.mapNullhomotopy φ) φ),
      Θ.IsHomotopyCokernel (F.toFunctor.map g) (F.toFunctor.map q)
        (Θ.congr (F.toFunctor.map_comp g q) (F.mapNullhomotopy θ)) := by
    intro F hF hM
    cases F with | mk toF mapF hwF =>
    dsimp at hF; subst hF
    have heq : Θ.congr ((𝟭 C).map_comp g q) (mapF θ) = θ :=
      eq_of_heq ((heq_congr_eq _ _).trans (hM θ))
    rw [heq]
    exact hc
  exact h (NullhomotopyFunctor.id Θ) (NullhomotopyFunctor.id_toFunctor Θ)
    (fun _ _ _ φ ↦ by rw [NullhomotopyFunctor.id_mapNullhomotopy]; exact HEq.rfl)

/-- Intended-domain non-vacuity witness for both `propEquiv` and `propExt` on `A = Type` and
`B = Arrow Type`: all standing hypotheses hold jointly, `propEquivArrowType` sends the identity
nullhomotopy functor on `Arrow Type` to the non-constant functor `gammaFunctor Type`, and
`propExt` produces a universal extension of `gammaFunctor Type`. -/
theorem exists_nontrivial_propEquiv_and_propExt_type :
    let idObj : HoCokCat Type (Arrow.nullhomotopyStructure Type) :=
      { obj := NullhomotopyFunctor.id (Arrow.nullhomotopyStructure Type)
        preservesFiniteColimits := by
          rw [NullhomotopyFunctor.id_toFunctor]
          exact inferInstanceAs (PreservesFiniteColimits (𝟭 (Arrow Type)))
        preservesHomotopyCokernels :=
          preservesHomotopyCokernels_id (Arrow.nullhomotopyStructure Type) }
    Nontrivial Type ∧
      Nontrivial (Arrow Type) ∧
      (propEquivArrowType.functor.obj idObj).obj = gammaFunctor Type ∧
      (∃ Fhat : NullhomotopyFunctor (Arrow.nullhomotopyStructure Type)
            (Arrow.nullhomotopyStructure Type),
        Nonempty (gammaFunctor Type ⋙ Fhat.toFunctor ≅ gammaFunctor Type) ∧
        SendsHomotopyCokernelsToStrong Fhat ∧
        (∀ (J : Type) [SmallCategory J] [FinCategory J] (K : J ⥤ Arrow Type)
          {c : Cocone K}, IsColimit c →
            IsStrongColimit (Arrow.nullhomotopyStructure Type) (Fhat.toFunctor.mapCocone c))) := by
  refine ⟨⟨⟨PUnit, Bool, fun h ↦ by
      have hs : Subsingleton Bool := h ▸ (inferInstance : Subsingleton PUnit)
      exact Bool.false_ne_true (hs.elim false true)⟩⟩,
    ⟨⟨Arrow.mk (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit)),
      Arrow.mk (TypeCat.ofHom (id : Bool → Bool)), fun h ↦ by
        have hp : PUnit = Bool := congrArg (fun x : Arrow Type ↦ x.right) h
        have hs : Subsingleton Bool := hp ▸ (inferInstance : Subsingleton PUnit)
        exact Bool.false_ne_true (hs.elim false true)⟩⟩,
    by
      rw [propEquivArrowType_functor]
      change gammaFunctor Type ⋙
        (NullhomotopyFunctor.id (Arrow.nullhomotopyStructure Type)).toFunctor = gammaFunctor Type
      rw [NullhomotopyFunctor.id_toFunctor]
      rfl, ?_⟩
  obtain ⟨Fhat, eF, hStrong, hColim, _⟩ :=
    propExt (Arrow.nullhomotopyStructure Type) (gammaFunctor Type)
      (fun _ _ a ↦ Arrow.exists_isStrongHomotopyCokernel ((gammaFunctor Type).map a))
      (fun J _ _ K c hc ↦ by
        have : PreservesColimitsOfShape J (gammaFunctor Type) :=
          (instPreservesFiniteColimitsGammaFunctor Type).preservesFiniteColimits J
        exact isStrongColimit_arrow (K ⋙ gammaFunctor Type)
          (isColimitOfPreserves (gammaFunctor Type) hc))
  exact ⟨Fhat, ⟨eF⟩, hStrong, hColim⟩

end Witnesses

end Papers.arxiv_2310_00279
