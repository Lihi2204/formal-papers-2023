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

public import Papers.arxiv_2310_00279.InternalGroupoid
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Strict 2-Category Structures on Reflexive Graphs and Arrows

This module formalizes the second part of the concluding paragraph of
Section 5 of *Completion under strong homotopy cokernels* (Enrico M. Vitale, `arXiv:2310.00279`)
under standard Lean axioms:

- strict 2-category (`Bicategory` and `Bicategory.Strict`) structures on `ReflGraphTwoCat A` and
  `ArrowTwoCat A`, together with the 2-cell transport bijections `internalGroupoidTwoCellEquiv`,
  `denormTwoCellEquiv`, and `normTwoCellEquiv` preserving vertical identities, vertical
  composition, and left/right whiskering;
- identification of the 2-cells `0 ⟶ (f, f₀)` in `ArrowTwoCat A` with the nullhomotopies
  `Arrow.nullhomotopyStructure A` ($\Theta_\Delta$) via `arrowTwoCellZeroEquiv`,
  `arrowTwoCatNullhomotopyIso`, and `arrowTwoCatNullhomotopyZeroObjectIso`, together with the
  corresponding identification on `ReflGraphTwoCat A` (`reflGraphTwoCellZeroEquiv`,
  `reflGraphTwoCatNullhomotopyIso`, `reflGraphTwoCatNullhomotopyZeroObjectIso`);
- a non-vacuity witness on `AddCommGrpCat.{0}` (`exists_nontrivial_internalGroupoidTwoCat`).

## Main declarations

- `Papers.arxiv_2310_00279.ReflGraphTwoCat`, `ReflGraphTwoCell`,
  `internalGroupoidTwoCellEquiv`
- `Papers.arxiv_2310_00279.ArrowTwoCat`, `ArrowTwoCell`, `denormTwoCellEquiv`,
  `normTwoCellEquiv`, `normTwoCellEquiv_denormTwoCellEquiv`
- `Papers.arxiv_2310_00279.arrowTwoCatInducedNullhomotopy`, `arrowTwoCellZeroEquiv`,
  `arrowTwoCatNullhomotopyIso`, `arrowTwoCatNullhomotopyZeroObjectIso`,
  `arrowTwoCatToArrowNullhomotopy`, `arrowToArrowTwoCatNullhomotopy`
- `Papers.arxiv_2310_00279.reflGraphTwoCatInducedNullhomotopy`, `reflGraphTwoCellZeroEquiv`,
  `reflGraphTwoCatNullhomotopyIso`, `reflGraphTwoCatNullhomotopyZeroObjectIso`
- `Papers.arxiv_2310_00279.exists_nontrivial_internalGroupoidTwoCat`

## Source correspondence

Corresponds to `main.tex` (`\label{SecDenorm}`, `arXiv:2310.00279`):
- `\label{Text2catStr}` (second part: transported strict 2-category structures on
  $\mathrm{RG}(\mathcal{A})$ and $\mathrm{Arr}(\mathcal{A})$, and extension of $\Theta_\Delta$
  by the zero-morphism 2-cell nullhomotopy structure) -> all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00279

open CategoryTheory CategoryTheory.Limits ZeroObject Bicategory PaperLib.CategoryTheory

/-! ## Strict 2-category `ReflGraphTwoCat A` on reflexive graphs -/

section ReflGraphTwoCategory

universe v u

/-- Thin paper-local wrapper over `InternalReflGraph A` carrying the strict 2-category structure
transported from `InternalGroupoidCat A` without introducing orphan instances on upstream types. -/
@[ext]
structure ReflGraphTwoCat (A : Type u) [Category.{v} A] where
  /-- Underlying internal reflexive graph. -/
  of : InternalReflGraph A

/-- 2-cells between morphisms `f, g : G ⟶ H` of internal reflexive graphs in a preadditive
category. -/
structure ReflGraphTwoCell {A : Type u} [Category.{v} A] [Preadditive A]
    {G H : InternalReflGraph A} (f g : G ⟶ H) where
  /-- Component morphism `G₀ ⟶ H₁`. -/
  app : G.G₀ ⟶ H.G₁
  /-- Source condition `α ≫ H.d = f₀`. -/
  app_d : app ≫ H.d = f.φ₀
  /-- Target condition `α ≫ H.c = g₀`. -/
  app_c : app ≫ H.c = g.φ₀
  /-- Additive naturality condition
  `f₁ - f₁ ≫ H.c ≫ H.e + G.c ≫ α = G.d ≫ α - G.d ≫ α ≫ H.c ≫ H.e + g₁`. -/
  naturality :
    f.φ₁ - f.φ₁ ≫ H.c ≫ H.e + G.c ≫ app =
      G.d ≫ app - G.d ≫ app ≫ H.c ≫ H.e + g.φ₁

namespace ReflGraphTwoCell

variable {A : Type u} [Category.{v} A] [Preadditive A]

attribute [reassoc (attr := simp)] app_d app_c

@[ext]
lemma ext {G H : InternalReflGraph A} {f g : G ⟶ H} {α β : ReflGraphTwoCell f g}
    (h : α.app = β.app) : α = β := by
  cases α; cases β; dsimp at h; subst h; rfl

/-- Vertical identity 2-cell on `f : G ⟶ H`. -/
def vId {G H : InternalReflGraph A} (f : G ⟶ H) : ReflGraphTwoCell f f where
  app := f.φ₀ ≫ H.e
  app_d := by simp
  app_c := by simp
  naturality := by
    have hc : G.c ≫ (f.φ₀ ≫ H.e) = f.φ₁ ≫ H.c ≫ H.e := by
      rw [← Category.assoc, ← f.comm_c, Category.assoc]
    have hd : G.d ≫ (f.φ₀ ≫ H.e) ≫ H.c ≫ H.e = G.d ≫ (f.φ₀ ≫ H.e) := by
      rw [Category.assoc f.φ₀ H.e, H.ec_assoc]
    rw [hc, hd]
    abel

/-- Vertical composition of 2-cells `α : f ⟶ g` and `β : g ⟶ h`. -/
def vComp {G H : InternalReflGraph A} {f g h : G ⟶ H}
    (α : ReflGraphTwoCell f g) (β : ReflGraphTwoCell g h) : ReflGraphTwoCell f h where
  app := α.app - α.app ≫ H.c ≫ H.e + β.app
  app_d := by
    simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, H.ed,
      Category.comp_id, α.app_d, α.app_c, β.app_d]
    abel
  app_c := by
    simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, H.ec,
      Category.comp_id, α.app_c, β.app_c]
    abel
  naturality := by
    have hα := α.naturality
    have hβ := β.naturality
    have hgc : G.c ≫ α.app ≫ H.c ≫ H.e = g.φ₁ ≫ H.c ≫ H.e := by
      rw [α.app_c_assoc, ← Category.assoc, ← g.comm_c, Category.assoc]
    have hgd : (α.app - α.app ≫ H.c ≫ H.e + β.app) ≫ H.c = h.φ₀ := by
      simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, H.ec,
        Category.comp_id, α.app_c, β.app_c]
      abel
    have hβc : G.d ≫ β.app ≫ H.c ≫ H.e = G.d ≫ h.φ₀ ≫ H.e := by rw [β.app_c_assoc]
    have hαc : G.d ≫ α.app ≫ H.c ≫ H.e = G.d ≫ g.φ₀ ≫ H.e := by rw [α.app_c_assoc]
    have hLHS :
        f.φ₁ - f.φ₁ ≫ H.c ≫ H.e + G.c ≫ (α.app - α.app ≫ H.c ≫ H.e + β.app) =
        (f.φ₁ - f.φ₁ ≫ H.c ≫ H.e + G.c ≫ α.app) - g.φ₁ ≫ H.c ≫ H.e + G.c ≫ β.app := by
      simp only [Preadditive.comp_add, Preadditive.comp_sub, hgc]
      abel
    rw [hLHS, hα]
    have hmid :
        G.d ≫ α.app - G.d ≫ α.app ≫ H.c ≫ H.e + g.φ₁ - g.φ₁ ≫ H.c ≫ H.e + G.c ≫ β.app =
        G.d ≫ α.app - G.d ≫ α.app ≫ H.c ≫ H.e + (g.φ₁ - g.φ₁ ≫ H.c ≫ H.e + G.c ≫ β.app) := by
      abel
    rw [hmid, hβ]
    simp only [Preadditive.comp_add, Preadditive.comp_sub, reassoc_of% hgd, hβc]
    abel

/-- Left whiskering of a 2-cell in `ReflGraphTwoCat A`. -/
def whiskerLeft {E G H : InternalReflGraph A} (u : E ⟶ G) {f g : G ⟶ H}
    (α : ReflGraphTwoCell f g) : ReflGraphTwoCell (u ≫ f) (u ≫ g) where
  app := u.φ₀ ≫ α.app
  app_d := by rw [Category.assoc, α.app_d]; rfl
  app_c := by rw [Category.assoc, α.app_c]; rfl
  naturality := by
    have h := congrArg (u.φ₁ ≫ ·) α.naturality
    simp only [Preadditive.comp_add, Preadditive.comp_sub,
      u.comm_c_assoc, u.comm_d_assoc] at h
    simpa only [InternalReflGraph.comp_φ₁, Category.assoc] using h

/-- Right whiskering of a 2-cell in `ReflGraphTwoCat A`. -/
def whiskerRight {G H K : InternalReflGraph A} {f g : G ⟶ H} (α : ReflGraphTwoCell f g)
    (v : H ⟶ K) : ReflGraphTwoCell (f ≫ v) (g ≫ v) where
  app := α.app ≫ v.φ₁
  app_d := by rw [Category.assoc, v.comm_d, α.app_d_assoc]; rfl
  app_c := by rw [Category.assoc, v.comm_c, α.app_c_assoc]; rfl
  naturality := by
    have h := congrArg (· ≫ v.φ₁) α.naturality
    simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc,
      v.comm_e, ← v.comm_c_assoc] at h
    simpa [Category.assoc] using h

@[simp] lemma vId_app {G H : InternalReflGraph A} (f : G ⟶ H) :
    (vId f).app = f.φ₀ ≫ H.e := by rfl
@[simp] lemma vComp_app {G H : InternalReflGraph A} {f g h : G ⟶ H}
    (α : ReflGraphTwoCell f g) (β : ReflGraphTwoCell g h) :
    (vComp α β).app = α.app - α.app ≫ H.c ≫ H.e + β.app := by rfl
@[simp] lemma whiskerLeft_app {E G H : InternalReflGraph A} (u : E ⟶ G) {f g : G ⟶ H}
    (α : ReflGraphTwoCell f g) : (whiskerLeft u α).app = u.φ₀ ≫ α.app := by rfl
@[simp] lemma whiskerRight_app {G H K : InternalReflGraph A} {f g : G ⟶ H}
    (α : ReflGraphTwoCell f g) (v : H ⟶ K) : (whiskerRight α v).app = α.app ≫ v.φ₁ := by rfl

end ReflGraphTwoCell

namespace ReflGraphTwoCat

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- Hom-category structure on morphisms in `ReflGraphTwoCat A`. -/
instance instHomCategory (G H : ReflGraphTwoCat A) : Category.{v} (G.of ⟶ H.of) where
  Hom f g := ReflGraphTwoCell f g
  id f := ReflGraphTwoCell.vId f
  comp α β := ReflGraphTwoCell.vComp α β
  id_comp α := by
    apply ReflGraphTwoCell.ext
    simp [ReflGraphTwoCell.vComp_app, ReflGraphTwoCell.vId_app]
  comp_id α := by
    apply ReflGraphTwoCell.ext
    simp [ReflGraphTwoCell.vComp_app, ReflGraphTwoCell.vId_app, α.app_c_assoc]
  assoc α β γ := by
    apply ReflGraphTwoCell.ext
    simp only [ReflGraphTwoCell.vComp_app, Preadditive.add_comp, Preadditive.sub_comp,
      Category.assoc, H.of.ec_assoc]
    abel

@[simp]
lemma hom_id_app {G H : ReflGraphTwoCat A} (f : G.of ⟶ H.of) :
    (𝟙 f : f ⟶ f).app = f.φ₀ ≫ H.of.e := by rfl

@[simp]
lemma hom_comp_app {G H : ReflGraphTwoCat A} {f g h : G.of ⟶ H.of}
    (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).app = α.app - α.app ≫ H.of.c ≫ H.of.e + β.app := by rfl

@[simp]
lemma eqToHom_app {G H : ReflGraphTwoCat A} {f g : G.of ⟶ H.of} (e : f = g) :
    (eqToHom e).app = f.φ₀ ≫ H.of.e := by
  subst e; rfl

lemma eqToHom_comp_app {G H : ReflGraphTwoCat A} {f f' g : G.of ⟶ H.of}
    (e : f = f') (α : f' ⟶ g) :
    (eqToHom e ≫ α).app = α.app := by
  subst e
  exact congrArg ReflGraphTwoCell.app (Category.id_comp α)

lemma comp_eqToHom_app {G H : ReflGraphTwoCat A} {f g g' : G.of ⟶ H.of}
    (α : f ⟶ g) (e : g = g') :
    (α ≫ eqToHom e).app = α.app := by
  subst e
  exact congrArg ReflGraphTwoCell.app (Category.comp_id α)

lemma whiskerLeft_eqToHom {E G H : ReflGraphTwoCat A} (u : E.of ⟶ G.of)
    {f g : G.of ⟶ H.of} (e : f = g) :
    ReflGraphTwoCell.whiskerLeft u (eqToHom e) = eqToHom (congrArg (u ≫ ·) e) := by
  subst e
  exact ReflGraphTwoCell.ext (Category.assoc _ _ _).symm

lemma whiskerRight_eqToHom {G H K : ReflGraphTwoCat A} {f g : G.of ⟶ H.of}
    (e : f = g) (v : H.of ⟶ K.of) :
    ReflGraphTwoCell.whiskerRight (eqToHom e) v = eqToHom (congrArg (· ≫ v) e) := by
  subst e
  apply ReflGraphTwoCell.ext
  change (f.φ₀ ≫ _) ≫ v.φ₁ = _
  rw [Category.assoc, v.comm_e, ← Category.assoc]
  rfl

/-- Strict 2-category (`Bicategory`) structure on `ReflGraphTwoCat A`. -/
instance instBicategory : Bicategory.{v, v} (ReflGraphTwoCat A) where
  Hom G H := G.of ⟶ H.of
  id G := 𝟙 G.of
  comp f g := f ≫ g
  homCategory G H := instHomCategory G H
  whiskerLeft {_ _ _} u {_ _} α := ReflGraphTwoCell.whiskerLeft u α
  whiskerRight {_ _ _ _ _} α v := ReflGraphTwoCell.whiskerRight α v
  associator f g h := eqToIso (Category.assoc f g h)
  leftUnitor f := eqToIso (Category.id_comp f)
  rightUnitor f := eqToIso (Category.comp_id f)
  whiskerLeft_id := by
    intro _ _ _ u f
    apply ReflGraphTwoCell.ext
    exact (Category.assoc u.φ₀ f.φ₀ _).symm
  whiskerLeft_comp := by
    intro _ _ _ u _ _ _ α β
    apply ReflGraphTwoCell.ext
    simp only [hom_comp_app, ReflGraphTwoCell.whiskerLeft_app, Preadditive.comp_add,
      Preadditive.comp_sub, Category.assoc]
  id_whiskerLeft := by
    intro _ _ _ _ α
    apply ReflGraphTwoCell.ext
    dsimp only [eqToIso]
    rw [eqToHom_comp_app, comp_eqToHom_app]
    exact Category.id_comp α.app
  comp_whiskerLeft := by
    intro _ _ _ _ f g _ _ α
    apply ReflGraphTwoCell.ext
    dsimp only [eqToIso]
    rw [eqToHom_comp_app, comp_eqToHom_app]
    exact Category.assoc _ _ _
  id_whiskerRight := by
    intro _ _ _ f v
    apply ReflGraphTwoCell.ext
    change (f.φ₀ ≫ _) ≫ v.φ₁ = (f.φ₀ ≫ _) ≫ _
    rw [Category.assoc, v.comm_e, Category.assoc]
  comp_whiskerRight := by
    intro _ _ _ _ _ _ α β v
    apply ReflGraphTwoCell.ext
    simp only [hom_comp_app, ReflGraphTwoCell.whiskerRight_app, Preadditive.add_comp,
      Preadditive.sub_comp, Category.assoc, v.comm_e, ← v.comm_c_assoc]
  whiskerRight_id := by
    intro _ _ _ _ α
    apply ReflGraphTwoCell.ext
    dsimp only [eqToIso]
    rw [eqToHom_comp_app, comp_eqToHom_app]
    exact Category.comp_id α.app
  whiskerRight_comp := by
    intro _ _ _ _ _ _ α g h
    apply ReflGraphTwoCell.ext
    dsimp only [eqToIso]
    rw [eqToHom_comp_app, comp_eqToHom_app]
    exact (Category.assoc _ _ _).symm
  whisker_assoc := by
    intro _ _ _ _ f _ _ α h
    apply ReflGraphTwoCell.ext
    dsimp only [eqToIso]
    rw [eqToHom_comp_app, comp_eqToHom_app]
    exact Category.assoc _ _ _
  whisker_exchange {G H K f g h i} η θ := by
    apply ReflGraphTwoCell.ext
    change f.φ₀ ≫ θ.app - (f.φ₀ ≫ θ.app) ≫ K.of.c ≫ K.of.e + η.app ≫ i.φ₁ =
      η.app ≫ h.φ₁ - (η.app ≫ h.φ₁) ≫ K.of.c ≫ K.of.e + g.φ₀ ≫ θ.app
    have hnat := congrArg (η.app ≫ ·) θ.naturality
    simp only [Preadditive.comp_add, Preadditive.comp_sub, η.app_d_assoc, η.app_c_assoc] at hnat
    simpa only [Category.assoc] using hnat.symm
  pentagon := by
    intro _ _ _ _ _ f g h i
    dsimp only [eqToIso]
    rw [whiskerRight_eqToHom, whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  triangle := by
    intro _ _ _ f g
    dsimp only [eqToIso]
    rw [whiskerLeft_eqToHom, whiskerRight_eqToHom, eqToHom_trans]

/-- `ReflGraphTwoCat A` is a strict 2-category (`Bicategory.Strict`). -/
instance instStrictBicategory : Bicategory.Strict (ReflGraphTwoCat A) where
  id_comp {G H} f := @Category.id_comp (InternalReflGraph A) _ G.of H.of f
  comp_id {G H} f := @Category.comp_id (InternalReflGraph A) _ G.of H.of f
  assoc {E G H K} f g h := @Category.assoc (InternalReflGraph A) _ E.of G.of H.of K.of f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- Underlying 1-category of `ReflGraphTwoCat A`. -/
instance instCategory : Category.{v} (ReflGraphTwoCat A) :=
  StrictBicategory.category (ReflGraphTwoCat A)

/-- Zero morphisms on `ReflGraphTwoCat A`. -/
instance instHasZeroMorphisms : HasZeroMorphisms (ReflGraphTwoCat A) where
  zero G H :=
    ⟨{ φ₁ := 0
       φ₀ := 0
       comm_d := by simp
       comm_c := by simp
       comm_e := by simp }⟩
  comp_zero := by intro _ _ _ _; exact InternalReflGraph.hom_ext Limits.comp_zero Limits.comp_zero
  zero_comp := by intro _ _ _ _; exact InternalReflGraph.hom_ext Limits.zero_comp Limits.zero_comp

@[simp]
lemma zero_φ₁ {G H : ReflGraphTwoCat A} : (0 : G ⟶ H).φ₁ = 0 := by rfl

@[simp]
lemma zero_φ₀ {G H : ReflGraphTwoCat A} : (0 : G ⟶ H).φ₀ = 0 := by rfl

/-- Zero object in `ReflGraphTwoCat A` whenever `A` has a zero object. -/
instance instHasZeroObject [HasZeroObject A] : HasZeroObject (ReflGraphTwoCat A) where
  zero :=
    ⟨⟨{ G₁ := 0, G₀ := 0, d := 0, c := 0, e := 0,
        ed := (isZero_zero A).eq_of_src _ _, ec := (isZero_zero A).eq_of_src _ _ }⟩,
      { unique_to := fun _ ↦
          ⟨{ default := { φ₁ := 0, φ₀ := 0, comm_d := by simp, comm_c := by simp,
                          comm_e := by simp }
             uniq := fun _ ↦ InternalReflGraph.hom_ext ((isZero_zero A).eq_of_src _ _)
               ((isZero_zero A).eq_of_src _ _) }⟩
        unique_from := fun _ ↦
          ⟨{ default := { φ₁ := 0, φ₀ := 0, comm_d := by simp, comm_c := by simp,
                          comm_e := by simp }
             uniq := fun _ ↦ InternalReflGraph.hom_ext ((isZero_zero A).eq_of_tgt _ _)
               ((isZero_zero A).eq_of_tgt _ _) }⟩ }⟩

end ReflGraphTwoCat

/-- Bijection between 2-cells in `InternalGroupoidCat A` and `ReflGraphTwoCell` in any preadditive
category with pullbacks. -/
def internalGroupoidTwoCellEquiv {A : Type u} [Category.{v} A] [Preadditive A] [HasPullbacks A]
    {G H : InternalGroupoidCat A} (f g : G ⟶ H) :
    InternalNatTrans f g ≃ ReflGraphTwoCell f.toReflGraphHom g.toReflGraphHom where
  toFun α :=
    { app := α.app
      app_d := α.app_d
      app_c := α.app_c
      naturality := by
        have hH : H.comp = reflGraphComp H.toReflGraph :=
          reflGraphComp_unique H.toReflGraph H.comp H.unitLeft_comp H.unitRight_comp
        have h := α.naturality
        rw [InternalGroupoidCat.compGen_def, InternalGroupoidCat.compGen_def, hH,
          lift_comp_reflGraphComp, lift_comp_reflGraphComp] at h
        simpa only [Category.assoc] using h }
  invFun α :=
    { app := α.app
      app_d := α.app_d
      app_c := α.app_c
      naturality := by
        have hH : H.comp = reflGraphComp H.toReflGraph :=
          reflGraphComp_unique H.toReflGraph H.comp H.unitLeft_comp H.unitRight_comp
        rw [InternalGroupoidCat.compGen_def, InternalGroupoidCat.compGen_def, hH,
          lift_comp_reflGraphComp, lift_comp_reflGraphComp]
        simpa only [Category.assoc] using α.naturality }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma internalGroupoidTwoCellEquiv_vId {A : Type u} [Category.{v} A] [Preadditive A]
    [HasPullbacks A] {G H : InternalGroupoidCat A} (f : G ⟶ H) :
    internalGroupoidTwoCellEquiv f f (InternalNatTrans.vId f) =
      ReflGraphTwoCell.vId f.toReflGraphHom := by rfl

@[simp]
lemma internalGroupoidTwoCellEquiv_vComp {A : Type u} [Category.{v} A] [Preadditive A]
    [HasPullbacks A] {G H : InternalGroupoidCat A} {f g h : G ⟶ H}
    (α : InternalNatTrans f g) (β : InternalNatTrans g h) :
    internalGroupoidTwoCellEquiv f h (InternalNatTrans.vComp α β) =
      ReflGraphTwoCell.vComp (internalGroupoidTwoCellEquiv f g α)
        (internalGroupoidTwoCellEquiv g h β) := by
  apply ReflGraphTwoCell.ext
  have hH : H.comp = reflGraphComp H.toReflGraph :=
    reflGraphComp_unique H.toReflGraph H.comp H.unitLeft_comp H.unitRight_comp
  change H.compGen α.app β.app _ = _
  rw [InternalGroupoidCat.compGen_def, hH, lift_comp_reflGraphComp]
  rfl

lemma internalGroupoidTwoCellEquiv_whiskerLeft {A : Type u} [Category.{v} A] [Preadditive A]
    [HasPullbacks A] {E G H : InternalGroupoidCat A} (u : E ⟶ G) {f g : G ⟶ H}
    (α : InternalNatTrans f g) :
    internalGroupoidTwoCellEquiv (u ≫ f) (u ≫ g) (InternalNatTrans.whiskerLeft u α) =
      ReflGraphTwoCell.whiskerLeft u.toReflGraphHom (internalGroupoidTwoCellEquiv f g α) := by rfl

lemma internalGroupoidTwoCellEquiv_whiskerRight {A : Type u} [Category.{v} A] [Preadditive A]
    [HasPullbacks A] {G H K : InternalGroupoidCat A} {f g : G ⟶ H}
    (α : InternalNatTrans f g) (v : H ⟶ K) :
    internalGroupoidTwoCellEquiv (f ≫ v) (g ≫ v) (InternalNatTrans.whiskerRight α v) =
      ReflGraphTwoCell.whiskerRight (internalGroupoidTwoCellEquiv f g α) v.toReflGraphHom := by rfl

end ReflGraphTwoCategory

/-! ## Strict 2-category `ArrowTwoCat A`, 2-cell transport, and extension of `Θ_Δ` -/

section ArrowTwoCategory

universe v u

/-- Thin paper-local wrapper over `Arrow A` carrying the strict 2-category structure transported
along `Grpd(A) ≅ RG(A) ≃ Arr(A)` without introducing orphan instances on `Arrow A`. -/
@[ext]
structure ArrowTwoCat (A : Type u) [Category.{v} A] where
  /-- Underlying arrow object. -/
  of : Arrow A

/-- 2-cells between morphisms `f, g : a ⟶ b` in `Arrow A` over a preadditive category `A`:
diagonal morphisms `φ : a.right ⟶ b.left` witnessing `a.hom ≫ φ = g.left - f.left` and
`φ ≫ b.hom = g.right - f.right`. -/
structure ArrowTwoCell {A : Type u} [Category.{v} A] [Preadditive A]
    {a b : Arrow A} (f g : a ⟶ b) where
  /-- Diagonal homotopy component `a.right ⟶ b.left`. -/
  val : a.right ⟶ b.left
  /-- Upper triangle `a.hom ≫ φ = g.left - f.left`. -/
  left_eq : a.hom ≫ val = g.left - f.left
  /-- Lower triangle `φ ≫ b.hom = g.right - f.right`. -/
  right_eq : val ≫ b.hom = g.right - f.right

namespace ArrowTwoCell

variable {A : Type u} [Category.{v} A] [Preadditive A]

attribute [reassoc (attr := simp)] left_eq right_eq

@[ext]
lemma ext {a b : Arrow A} {f g : a ⟶ b} {φ ψ : ArrowTwoCell f g}
    (h : φ.val = ψ.val) : φ = ψ := by
  cases φ; cases ψ; dsimp at h; subst h; rfl

/-- Vertical identity 2-cell in `ArrowTwoCat A`. -/
def vId {a b : Arrow A} (f : a ⟶ b) : ArrowTwoCell f f where
  val := 0
  left_eq := by simp
  right_eq := by simp

/-- Vertical composition of 2-cells in `ArrowTwoCat A`. -/
def vComp {a b : Arrow A} {f g h : a ⟶ b} (φ : ArrowTwoCell f g) (ψ : ArrowTwoCell g h) :
    ArrowTwoCell f h where
  val := φ.val + ψ.val
  left_eq := by
    rw [Preadditive.comp_add, φ.left_eq, ψ.left_eq]
    abel
  right_eq := by
    rw [Preadditive.add_comp, φ.right_eq, ψ.right_eq]
    abel

/-- Left whiskering of a 2-cell in `ArrowTwoCat A`. -/
def whiskerLeft {w a b : Arrow A} (u : w ⟶ a) {f g : a ⟶ b} (φ : ArrowTwoCell f g) :
    ArrowTwoCell (u ≫ f) (u ≫ g) where
  val := u.right ≫ φ.val
  left_eq := by
    rw [← Category.assoc, ← u.w, Category.assoc, φ.left_eq, Preadditive.comp_sub]
    rfl
  right_eq := by
    rw [Category.assoc, φ.right_eq, Preadditive.comp_sub]
    rfl

/-- Right whiskering of a 2-cell in `ArrowTwoCat A`. -/
def whiskerRight {a b c : Arrow A} {f g : a ⟶ b} (φ : ArrowTwoCell f g) (v : b ⟶ c) :
    ArrowTwoCell (f ≫ v) (g ≫ v) where
  val := φ.val ≫ v.left
  left_eq := by
    rw [← Category.assoc, φ.left_eq, Preadditive.sub_comp]
    rfl
  right_eq := by
    rw [Category.assoc, v.w, ← Category.assoc, φ.right_eq, Preadditive.sub_comp]
    rfl

@[simp] lemma vId_val {a b : Arrow A} (f : a ⟶ b) : (vId f).val = 0 := by rfl
@[simp] lemma vComp_val {a b : Arrow A} {f g h : a ⟶ b}
    (φ : ArrowTwoCell f g) (ψ : ArrowTwoCell g h) : (vComp φ ψ).val = φ.val + ψ.val := by rfl
@[simp] lemma whiskerLeft_val {w a b : Arrow A} (u : w ⟶ a) {f g : a ⟶ b}
    (φ : ArrowTwoCell f g) : (whiskerLeft u φ).val = u.right ≫ φ.val := by rfl
@[simp] lemma whiskerRight_val {a b c : Arrow A} {f g : a ⟶ b}
    (φ : ArrowTwoCell f g) (v : b ⟶ c) : (whiskerRight φ v).val = φ.val ≫ v.left := by rfl

end ArrowTwoCell

namespace ArrowTwoCat

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- Hom-category structure on morphisms in `ArrowTwoCat A`. -/
instance instHomCategory (a b : ArrowTwoCat A) : Category.{v} (a.of ⟶ b.of) where
  Hom f g := ArrowTwoCell f g
  id f := ArrowTwoCell.vId f
  comp φ ψ := ArrowTwoCell.vComp φ ψ
  id_comp φ := by apply ArrowTwoCell.ext; simp
  comp_id φ := by apply ArrowTwoCell.ext; simp
  assoc φ ψ χ := by apply ArrowTwoCell.ext; simp [add_assoc]

@[simp]
lemma hom_id_val {a b : ArrowTwoCat A} (f : a.of ⟶ b.of) :
    (𝟙 f : f ⟶ f).val = 0 := by rfl

@[simp]
lemma hom_comp_val {a b : ArrowTwoCat A} {f g h : a.of ⟶ b.of}
    (φ : f ⟶ g) (ψ : g ⟶ h) :
    (φ ≫ ψ).val = φ.val + ψ.val := by rfl

@[simp]
lemma eqToHom_val {a b : ArrowTwoCat A} {f g : a.of ⟶ b.of} (e : f = g) :
    (eqToHom e).val = 0 := by
  subst e; rfl

lemma eqToHom_comp_val {a b : ArrowTwoCat A} {f f' g : a.of ⟶ b.of}
    (e : f = f') (φ : f' ⟶ g) :
    (eqToHom e ≫ φ).val = φ.val := by
  subst e
  exact congrArg ArrowTwoCell.val (Category.id_comp φ)

lemma comp_eqToHom_val {a b : ArrowTwoCat A} {f g g' : a.of ⟶ b.of}
    (φ : f ⟶ g) (e : g = g') :
    (φ ≫ eqToHom e).val = φ.val := by
  subst e
  exact congrArg ArrowTwoCell.val (Category.comp_id φ)

lemma whiskerLeft_eqToHom {w a b : ArrowTwoCat A} (u : w.of ⟶ a.of)
    {f g : a.of ⟶ b.of} (e : f = g) :
    ArrowTwoCell.whiskerLeft u (eqToHom e) = eqToHom (congrArg (u ≫ ·) e) := by
  subst e
  exact ArrowTwoCell.ext (comp_zero)

lemma whiskerRight_eqToHom {a b c : ArrowTwoCat A} {f g : a.of ⟶ b.of}
    (e : f = g) (v : b.of ⟶ c.of) :
    ArrowTwoCell.whiskerRight (eqToHom e) v = eqToHom (congrArg (· ≫ v) e) := by
  subst e
  exact ArrowTwoCell.ext (zero_comp)

/-- Strict 2-category (`Bicategory`) structure on `ArrowTwoCat A`. -/
instance instBicategory : Bicategory.{v, v} (ArrowTwoCat A) where
  Hom a b := a.of ⟶ b.of
  id a := 𝟙 a.of
  comp f g := f ≫ g
  homCategory a b := instHomCategory a b
  whiskerLeft {_ _ _} u {_ _} φ := ArrowTwoCell.whiskerLeft u φ
  whiskerRight {_ _ _ _ _} φ v := ArrowTwoCell.whiskerRight φ v
  associator f g h := eqToIso (Category.assoc f g h)
  leftUnitor f := eqToIso (Category.id_comp f)
  rightUnitor f := eqToIso (Category.comp_id f)
  whiskerLeft_id := by
    intro _ _ _ u f
    apply ArrowTwoCell.ext
    exact comp_zero
  whiskerLeft_comp := by
    intro _ _ _ u _ _ _ φ ψ
    apply ArrowTwoCell.ext
    exact Preadditive.comp_add _ _ _ _ _ _
  id_whiskerLeft := by
    intro _ _ _ _ φ
    apply ArrowTwoCell.ext
    dsimp only [eqToIso]
    rw [eqToHom_comp_val, comp_eqToHom_val]
    exact Category.id_comp φ.val
  comp_whiskerLeft := by
    intro _ _ _ _ f g _ _ φ
    apply ArrowTwoCell.ext
    dsimp only [eqToIso]
    rw [eqToHom_comp_val, comp_eqToHom_val]
    exact Category.assoc _ _ _
  id_whiskerRight := by
    intro _ _ _ f v
    apply ArrowTwoCell.ext
    exact zero_comp
  comp_whiskerRight := by
    intro _ _ _ _ _ _ φ ψ v
    apply ArrowTwoCell.ext
    exact Preadditive.add_comp _ _ _ _ _ _
  whiskerRight_id := by
    intro _ _ _ _ φ
    apply ArrowTwoCell.ext
    dsimp only [eqToIso]
    rw [eqToHom_comp_val, comp_eqToHom_val]
    exact Category.comp_id φ.val
  whiskerRight_comp := by
    intro _ _ _ _ _ _ φ g h
    apply ArrowTwoCell.ext
    dsimp only [eqToIso]
    rw [eqToHom_comp_val, comp_eqToHom_val]
    exact (Category.assoc _ _ _).symm
  whisker_assoc := by
    intro _ _ _ _ f _ _ φ h
    apply ArrowTwoCell.ext
    dsimp only [eqToIso]
    rw [eqToHom_comp_val, comp_eqToHom_val]
    exact Category.assoc _ _ _
  whisker_exchange {a b c f g h i} η θ := by
    apply ArrowTwoCell.ext
    change f.right ≫ θ.val + η.val ≫ i.left = η.val ≫ h.left + g.right ≫ θ.val
    have h1 : η.val ≫ (i.left - h.left) = (g.right - f.right) ≫ θ.val := by
      rw [← θ.left_eq, ← Category.assoc, η.right_eq]
    rw [Preadditive.comp_sub, Preadditive.sub_comp] at h1
    calc
      f.right ≫ θ.val + η.val ≫ i.left
        = (η.val ≫ i.left - η.val ≫ h.left) + (η.val ≫ h.left + f.right ≫ θ.val) := by abel
      _ = (g.right ≫ θ.val - f.right ≫ θ.val) + (η.val ≫ h.left + f.right ≫ θ.val) := by rw [h1]
      _ = η.val ≫ h.left + g.right ≫ θ.val := by abel
  pentagon := by
    intro _ _ _ _ _ f g h i
    dsimp only [eqToIso]
    rw [whiskerRight_eqToHom, whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  triangle := by
    intro _ _ _ f g
    dsimp only [eqToIso]
    rw [whiskerLeft_eqToHom, whiskerRight_eqToHom, eqToHom_trans]

/-- `ArrowTwoCat A` is a strict 2-category (`Bicategory.Strict`). -/
instance instStrictBicategory : Bicategory.Strict (ArrowTwoCat A) where
  id_comp {a b} f := @Category.id_comp (Arrow A) _ a.of b.of f
  comp_id {a b} f := @Category.comp_id (Arrow A) _ a.of b.of f
  assoc {a b c d} f g h := @Category.assoc (Arrow A) _ a.of b.of c.of d.of f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- Underlying 1-category of `ArrowTwoCat A`. -/
instance instCategory : Category.{v} (ArrowTwoCat A) :=
  StrictBicategory.category (ArrowTwoCat A)

/-- Zero morphisms on `ArrowTwoCat A`. -/
instance instHasZeroMorphisms : HasZeroMorphisms (ArrowTwoCat A) where
  zero a b := ⟨Arrow.homMk 0 0 (by simp)⟩
  comp_zero := by intro _ _ _ _; exact Arrow.hom_ext _ _ Limits.comp_zero Limits.comp_zero
  zero_comp := by intro _ _ _ _; exact Arrow.hom_ext _ _ Limits.zero_comp Limits.zero_comp

@[simp] lemma zero_left {a b : ArrowTwoCat A} : (0 : a ⟶ b).left = 0 := by rfl
@[simp] lemma zero_right {a b : ArrowTwoCat A} : (0 : a ⟶ b).right = 0 := by rfl

/-- Zero object in `ArrowTwoCat A` whenever `A` has a zero object. -/
instance instHasZeroObject [HasZeroObject A] : HasZeroObject (ArrowTwoCat A) where
  zero :=
    ⟨⟨Arrow.mk (0 : (0 : A) ⟶ (0 : A))⟩,
      { unique_to := fun _ ↦
          ⟨{ default := Arrow.homMk 0 0 (by simp)
             uniq := fun _ ↦ Arrow.hom_ext _ _ ((isZero_zero A).eq_of_src _ _)
               ((isZero_zero A).eq_of_src _ _) }⟩
        unique_from := fun _ ↦
          ⟨{ default := Arrow.homMk 0 0 (by simp)
             uniq := fun _ ↦ Arrow.hom_ext _ _ ((isZero_zero A).eq_of_tgt _ _)
               ((isZero_zero A).eq_of_tgt _ _) }⟩ }⟩

end ArrowTwoCat

section TwoCellTransport

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- 2-cell transport bijection along `denormalizationFunctor A`:
`ArrowTwoCell f g ≃ ReflGraphTwoCell (𝒟 f) (𝒟 g)`. -/
noncomputable def denormTwoCellEquiv [HasBinaryBiproducts A] {a b : Arrow A} (f g : a ⟶ b) :
    ArrowTwoCell f g ≃
      ReflGraphTwoCell ((denormalizationFunctor A).map f) ((denormalizationFunctor A).map g) where
  toFun φ :=
    { app := biprod.lift f.right φ.val
      app_d := by simp
      app_c := by
        change biprod.lift f.right φ.val ≫ biprod.desc (𝟙 b.right) b.hom = g.right
        rw [biprod.lift_desc, Category.comp_id, φ.right_eq]
        abel
      naturality := by
        dsimp only [denormalizationFunctor_obj_G₁, denormalizationFunctor_obj_G₀,
          denormalizationFunctor_obj_d, denormalizationFunctor_obj_c, denormalizationFunctor_obj_e,
          denormalizationFunctor_map_φ₁, denormalizationFunctor_map_φ₀]
        apply biprod.hom_ext'
        · apply biprod.hom_ext
          · simp
          · simp
        · apply biprod.hom_ext
          · simp
          · simp }
  invFun α :=
    { val := α.app ≫ biprod.snd
      left_eq := by
        suffices h' : f.left + a.hom ≫ α.app ≫ biprod.snd = g.left by
          calc
            a.hom ≫ α.app ≫ biprod.snd
              = (f.left + a.hom ≫ α.app ≫ biprod.snd) - f.left := by abel
            _ = g.left - f.left := by rw [h']
        have h := congrArg (fun k ↦ biprod.inr ≫ k ≫ biprod.snd) α.naturality
        dsimp only [denormalizationFunctor_obj_G₁, denormalizationFunctor_obj_G₀,
          denormalizationFunctor_obj_d, denormalizationFunctor_obj_c, denormalizationFunctor_obj_e,
          denormalizationFunctor_map_φ₁, denormalizationFunctor_map_φ₀] at h
        simpa using h
      right_eq := by
        let αa : a.right ⟶ b.right ⊞ b.left := α.app
        have hc : αa ≫ biprod.desc (𝟙 b.right) b.hom = g.right := α.app_c
        have hd : αa ≫ biprod.fst = f.right := α.app_d
        have hsplit : αa = biprod.lift f.right (αa ≫ biprod.snd) := by
          apply biprod.hom_ext <;> simp [hd]
        rw [hsplit, biprod.lift_desc, Category.comp_id] at hc
        change (αa ≫ biprod.snd) ≫ b.hom = g.right - f.right
        calc
          (αa ≫ biprod.snd) ≫ b.hom
            = (f.right + αa ≫ biprod.snd ≫ b.hom) - f.right := by rw [Category.assoc]; abel
          _ = g.right - f.right := by rw [← Category.assoc, hc] }
  left_inv φ := by
    apply ArrowTwoCell.ext
    change biprod.lift f.right φ.val ≫ biprod.snd = φ.val
    exact biprod.lift_snd _ _
  right_inv α := by
    apply ReflGraphTwoCell.ext
    dsimp only [denormalizationFunctor_obj_G₁, denormalizationFunctor_obj_G₀]
    apply biprod.hom_ext
    · rw [biprod.lift_fst]
      exact α.app_d.symm
    · simp

@[simp]
lemma denormTwoCellEquiv_vId [HasBinaryBiproducts A] {a b : Arrow A} (f : a ⟶ b) :
    denormTwoCellEquiv f f (ArrowTwoCell.vId f) =
      ReflGraphTwoCell.vId ((denormalizationFunctor A).map f) := by
  apply ReflGraphTwoCell.ext
  dsimp only [denormalizationFunctor_obj_G₁, denormalizationFunctor_obj_G₀,
    denormalizationFunctor_obj_e, denormalizationFunctor_map_φ₀, denormTwoCellEquiv,
    Equiv.coe_fn_mk]
  apply biprod.hom_ext <;> simp

@[simp]
lemma denormTwoCellEquiv_vComp [HasBinaryBiproducts A] {a b : Arrow A} {f g h : a ⟶ b}
    (φ : ArrowTwoCell f g) (ψ : ArrowTwoCell g h) :
    denormTwoCellEquiv f h (ArrowTwoCell.vComp φ ψ) =
      ReflGraphTwoCell.vComp (denormTwoCellEquiv f g φ) (denormTwoCellEquiv g h ψ) := by
  apply ReflGraphTwoCell.ext
  dsimp only [denormalizationFunctor_obj_G₁, denormalizationFunctor_obj_G₀,
    denormalizationFunctor_obj_c, denormalizationFunctor_obj_e, denormTwoCellEquiv,
    Equiv.coe_fn_mk]
  apply biprod.hom_ext <;> simp

@[simp]
lemma denormTwoCellEquiv_whiskerLeft [HasBinaryBiproducts A] {w a b : Arrow A} (u : w ⟶ a)
    {f g : a ⟶ b} (φ : ArrowTwoCell f g) :
    (denormTwoCellEquiv (u ≫ f) (u ≫ g) (ArrowTwoCell.whiskerLeft u φ)).app =
      (ReflGraphTwoCell.whiskerLeft ((denormalizationFunctor A).map u)
        (denormTwoCellEquiv f g φ)).app := by
  dsimp only [denormalizationFunctor_obj_G₁, denormalizationFunctor_obj_G₀,
    denormalizationFunctor_map_φ₀, denormTwoCellEquiv, Equiv.coe_fn_mk]
  apply biprod.hom_ext <;> simp

@[simp]
lemma denormTwoCellEquiv_whiskerRight [HasBinaryBiproducts A] {a b c : Arrow A} {f g : a ⟶ b}
    (φ : ArrowTwoCell f g) (v : b ⟶ c) :
    (denormTwoCellEquiv (f ≫ v) (g ≫ v) (ArrowTwoCell.whiskerRight φ v)).app =
      (ReflGraphTwoCell.whiskerRight (denormTwoCellEquiv f g φ)
        ((denormalizationFunctor A).map v)).app := by
  dsimp only [denormalizationFunctor_obj_G₁, denormalizationFunctor_obj_G₀,
    denormalizationFunctor_map_φ₁, denormTwoCellEquiv, Equiv.coe_fn_mk]
  apply biprod.hom_ext <;> simp

private lemma reflGraph_hom_ext_of_e_kernel [HasKernels A] {G : InternalReflGraph A} {Z : A}
    {u v : G.G₁ ⟶ Z} (he : G.e ≫ u = G.e ≫ v) (hk : kernel.ι G.d ≫ u = kernel.ι G.d ≫ v) :
    u = v := by
  let δ : G.G₁ ⟶ kernel G.d :=
    kernel.lift G.d (𝟙 G.G₁ - G.d ≫ G.e)
      (by rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, G.ed, Category.comp_id,
        sub_self])
  have hsplit : G.d ≫ G.e + δ ≫ kernel.ι G.d = 𝟙 G.G₁ := by
    rw [kernel.lift_ι]
    abel
  calc
    u = 𝟙 G.G₁ ≫ u := (Category.id_comp u).symm
    _ = (G.d ≫ G.e + δ ≫ kernel.ι G.d) ≫ u := by rw [hsplit]
    _ = G.d ≫ (G.e ≫ u) + δ ≫ (kernel.ι G.d ≫ u) := by
      simp only [Preadditive.add_comp, Category.assoc]
    _ = G.d ≫ (G.e ≫ v) + δ ≫ (kernel.ι G.d ≫ v) := by rw [he, hk]
    _ = (G.d ≫ G.e + δ ≫ kernel.ι G.d) ≫ v := by
      simp only [Preadditive.add_comp, Category.assoc]
    _ = 𝟙 G.G₁ ≫ v := by rw [hsplit]
    _ = v := Category.id_comp v

/-- Inverse 2-cell transport bijection along `normalizationFunctor A`:
`ReflGraphTwoCell f g ≃ ArrowTwoCell (𝒦 f) (𝒦 g)`. -/
noncomputable def normTwoCellEquiv [HasKernels A] {G H : InternalReflGraph A} (f g : G ⟶ H) :
    ReflGraphTwoCell f g ≃
      ArrowTwoCell ((normalizationFunctor A).map f) ((normalizationFunctor A).map g) where
  toFun α :=
    let vα : G.G₀ ⟶ kernel H.d :=
      kernel.lift H.d (α.app - f.φ₀ ≫ H.e)
        (by rw [Preadditive.sub_comp, α.app_d, Category.assoc, H.ed, Category.comp_id, sub_self])
    { val := vα
      left_eq := by
        let gl : kernel G.d ⟶ kernel H.d := ((normalizationFunctor A).map g).left
        let fl : kernel G.d ⟶ kernel H.d := ((normalizationFunctor A).map f).left
        have hgl : gl ≫ kernel.ι H.d = kernel.ι G.d ≫ g.φ₁ :=
          normalizationFunctor_map_left_comp_ι A g
        have hfl : fl ≫ kernel.ι H.d = kernel.ι G.d ≫ f.φ₁ :=
          normalizationFunctor_map_left_comp_ι A f
        change (kernel.ι G.d ≫ G.c) ≫ vα = gl - fl
        apply (cancel_mono (kernel.ι H.d)).1
        rw [Category.assoc, Preadditive.sub_comp, hgl, hfl]
        dsimp only [vα]
        rw [Category.assoc, kernel.lift_ι, Preadditive.comp_sub, ← f.comm_c_assoc,
          Preadditive.comp_sub]
        have hnat := congrArg (kernel.ι G.d ≫ ·) α.naturality
        rw [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.comp_add,
          Preadditive.comp_sub, kernel.condition_assoc, kernel.condition_assoc,
          zero_comp, zero_comp, sub_zero, zero_add] at hnat
        calc
          kernel.ι G.d ≫ G.c ≫ α.app - kernel.ι G.d ≫ f.φ₁ ≫ H.c ≫ H.e
            = (kernel.ι G.d ≫ f.φ₁ - kernel.ι G.d ≫ f.φ₁ ≫ H.c ≫ H.e +
                kernel.ι G.d ≫ G.c ≫ α.app) - kernel.ι G.d ≫ f.φ₁ := by abel
          _ = kernel.ι G.d ≫ g.φ₁ - kernel.ι G.d ≫ f.φ₁ := by rw [hnat]
      right_eq := by
        change vα ≫ (kernel.ι H.d ≫ H.c) = g.φ₀ - f.φ₀
        dsimp only [vα]
        rw [← Category.assoc, kernel.lift_ι, Preadditive.sub_comp, α.app_c, Category.assoc, H.ec,
          Category.comp_id] }
  invFun φ :=
    let φv : G.G₀ ⟶ kernel H.d := φ.val
    { app := f.φ₀ ≫ H.e + φv ≫ kernel.ι H.d
      app_d := by
        rw [Preadditive.add_comp, Category.assoc, H.ed, Category.comp_id, Category.assoc,
          kernel.condition, comp_zero, add_zero]
      app_c := by
        have h : φv ≫ kernel.ι H.d ≫ H.c = g.φ₀ - f.φ₀ := φ.right_eq
        rw [Preadditive.add_comp, Category.assoc, H.ec, Category.comp_id, Category.assoc, h]
        abel
      naturality := by
        apply reflGraph_hom_ext_of_e_kernel
        · have hr : φv ≫ kernel.ι H.d ≫ H.c = g.φ₀ - f.φ₀ := φ.right_eq
          have h : (f.φ₀ ≫ H.e + φv ≫ kernel.ι H.d) ≫ H.c = g.φ₀ := by
            rw [Preadditive.add_comp, Category.assoc, H.ec, Category.comp_id, Category.assoc, hr]
            abel
          rw [Preadditive.comp_add, Preadditive.comp_sub, f.comm_e_assoc, f.comm_e, G.ec_assoc,
            Preadditive.comp_add, Preadditive.comp_sub, G.ed_assoc, G.ed_assoc, reassoc_of% h,
            g.comm_e, H.ec_assoc]
          abel
        · let gl : kernel G.d ⟶ kernel H.d := ((normalizationFunctor A).map g).left
          let fl : kernel G.d ⟶ kernel H.d := ((normalizationFunctor A).map f).left
          have hgl : gl ≫ kernel.ι H.d = kernel.ι G.d ≫ g.φ₁ :=
            normalizationFunctor_map_left_comp_ι A g
          have hfl : fl ≫ kernel.ι H.d = kernel.ι G.d ≫ f.φ₁ :=
            normalizationFunctor_map_left_comp_ι A f
          have hl : (kernel.ι G.d ≫ G.c) ≫ φv = gl - fl := φ.left_eq
          have hl' := congrArg (· ≫ kernel.ι H.d) hl
          rw [Preadditive.sub_comp, hgl, hfl, Category.assoc, Category.assoc] at hl'
          rw [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.comp_add, ← f.comm_c_assoc,
            Preadditive.comp_add, hl', Preadditive.comp_add, Preadditive.comp_sub,
            kernel.condition_assoc, kernel.condition_assoc, zero_comp, zero_comp, sub_zero,
            zero_add]
          abel }
  left_inv α := by
    apply ReflGraphTwoCell.ext
    change f.φ₀ ≫ H.e + kernel.lift H.d (α.app - f.φ₀ ≫ H.e) _ ≫ kernel.ι H.d = α.app
    rw [kernel.lift_ι]
    abel
  right_inv φ := by
    apply ArrowTwoCell.ext
    let φv : G.G₀ ⟶ kernel H.d := φ.val
    change kernel.lift H.d ((f.φ₀ ≫ H.e + φv ≫ kernel.ι H.d) - f.φ₀ ≫ H.e) _ = φv
    apply (cancel_mono (kernel.ι H.d)).1
    rw [kernel.lift_ι]
    abel

private noncomputable def normVal [HasKernels A] {G H : InternalReflGraph A} {f g : G ⟶ H}
    (α : ReflGraphTwoCell f g) : G.G₀ ⟶ kernel H.d :=
  (normTwoCellEquiv f g α).val

private lemma normVal_comp_ι [HasKernels A] {G H : InternalReflGraph A} {f g : G ⟶ H}
    (α : ReflGraphTwoCell f g) :
    normVal α ≫ kernel.ι H.d = α.app - f.φ₀ ≫ H.e :=
  kernel.lift_ι H.d (α.app - f.φ₀ ≫ H.e) _

@[simp]
lemma normTwoCellEquiv_vId [HasKernels A] {G H : InternalReflGraph A} (f : G ⟶ H) :
    normTwoCellEquiv f f (ReflGraphTwoCell.vId f) =
      ArrowTwoCell.vId ((normalizationFunctor A).map f) := by
  apply ArrowTwoCell.ext
  change normVal (ReflGraphTwoCell.vId f) = 0
  apply (cancel_mono (kernel.ι H.d)).1
  rw [normVal_comp_ι, ReflGraphTwoCell.vId_app, sub_self, zero_comp]

@[simp]
lemma normTwoCellEquiv_vComp [HasKernels A] {G H : InternalReflGraph A} {f g h : G ⟶ H}
    (α : ReflGraphTwoCell f g) (β : ReflGraphTwoCell g h) :
    normTwoCellEquiv f h (ReflGraphTwoCell.vComp α β) =
      ArrowTwoCell.vComp (normTwoCellEquiv f g α) (normTwoCellEquiv g h β) := by
  apply ArrowTwoCell.ext
  change normVal (ReflGraphTwoCell.vComp α β) = normVal α + normVal β
  apply (cancel_mono (kernel.ι H.d)).1
  rw [Preadditive.add_comp, normVal_comp_ι, normVal_comp_ι, normVal_comp_ι,
    ReflGraphTwoCell.vComp_app, α.app_c_assoc]
  abel

@[simp]
lemma normTwoCellEquiv_whiskerLeft [HasKernels A] {E G H : InternalReflGraph A} (u : E ⟶ G)
    {f g : G ⟶ H} (α : ReflGraphTwoCell f g) :
    (normTwoCellEquiv (u ≫ f) (u ≫ g) (ReflGraphTwoCell.whiskerLeft u α)).val =
      (ArrowTwoCell.whiskerLeft ((normalizationFunctor A).map u) (normTwoCellEquiv f g α)).val := by
  change normVal (f := u ≫ f) (g := u ≫ g) (ReflGraphTwoCell.whiskerLeft u α) = u.φ₀ ≫ normVal α
  apply (cancel_mono (kernel.ι H.d)).1
  rw [Category.assoc, normVal_comp_ι, normVal_comp_ι, ReflGraphTwoCell.whiskerLeft_app,
    InternalReflGraph.comp_φ₀, Preadditive.comp_sub, Category.assoc]

@[simp]
lemma normTwoCellEquiv_whiskerRight [HasKernels A] {G H K : InternalReflGraph A} {f g : G ⟶ H}
    (α : ReflGraphTwoCell f g) (v : H ⟶ K) :
    (normTwoCellEquiv (f ≫ v) (g ≫ v) (ReflGraphTwoCell.whiskerRight α v)).val =
      (ArrowTwoCell.whiskerRight (normTwoCellEquiv f g α)
        ((normalizationFunctor A).map v)).val := by
  let vl : kernel H.d ⟶ kernel K.d := ((normalizationFunctor A).map v).left
  have hv : vl ≫ kernel.ι K.d = kernel.ι H.d ≫ v.φ₁ :=
    normalizationFunctor_map_left_comp_ι A v
  change normVal (f := f ≫ v) (g := g ≫ v) (ReflGraphTwoCell.whiskerRight α v) = normVal α ≫ vl
  apply (cancel_mono (kernel.ι K.d)).1
  rw [Category.assoc, hv, normVal_comp_ι, ← Category.assoc, normVal_comp_ι,
    ReflGraphTwoCell.whiskerRight_app, InternalReflGraph.comp_φ₀, Preadditive.sub_comp,
    Category.assoc, Category.assoc f.φ₀ H.e v.φ₁, v.comm_e]

/-- Compatibility of `denormTwoCellEquiv` and `normTwoCellEquiv`: transporting a 2-cell forward
along `denormalizationFunctor A` and back along `normalizationFunctor A` agrees with the
canonical kernel identification `kernelDenormFstIso`. -/
theorem normTwoCellEquiv_denormTwoCellEquiv [HasBinaryBiproducts A] [HasKernels A]
    {a b : Arrow A} {f g : a ⟶ b} (φ : ArrowTwoCell f g) :
    (normTwoCellEquiv ((denormalizationFunctor A).map f) ((denormalizationFunctor A).map g)
      (denormTwoCellEquiv f g φ)).val = φ.val ≫ (kernelDenormFstIso b).inv := by
  let rhs : ((denormalizationFunctor A).obj a).G₀ ⟶ kernel ((denormalizationFunctor A).obj b).d :=
    φ.val ≫ (kernelDenormFstIso b).inv
  have hrhs : rhs ≫ kernel.ι ((denormalizationFunctor A).obj b).d = φ.val ≫ biprod.inr := by
    change (φ.val ≫ (kernelDenormFstIso b).inv) ≫ _ = _
    rw [Category.assoc, kernelDenormFstIso_inv_comp_ι]
  change normVal (denormTwoCellEquiv f g φ) = rhs
  apply (cancel_mono (kernel.ι ((denormalizationFunctor A).obj b).d)).1
  rw [normVal_comp_ι, hrhs]
  dsimp only [denormalizationFunctor_obj_G₁, denormalizationFunctor_obj_G₀,
    denormalizationFunctor_obj_e, denormalizationFunctor_map_φ₀, denormTwoCellEquiv,
    Equiv.coe_fn_mk]
  apply biprod.hom_ext <;> simp

end TwoCellTransport

section NullhomotopyExtension

variable (A : Type u) [Category.{v} A] [Preadditive A]

/-- The nullhomotopy structure `Θ_Δ` on `ArrowTwoCat A` induced by `Arrow.nullhomotopyStructure A`
on underlying arrows. -/
@[implicit_reducible]
def arrowTwoCatInducedNullhomotopy : NullhomotopyStructure.{v} (ArrowTwoCat A) where
  hom {_ _} f := (Arrow.nullhomotopyStructure A).hom f
  whisker u φ v := (Arrow.nullhomotopyStructure A).whisker u φ v
  whisker_id φ := (Arrow.nullhomotopyStructure A).whisker_id φ
  whisker_comp u' u φ v v' := (Arrow.nullhomotopyStructure A).whisker_comp u' u φ v v'

/-- Explicit bijection identifying 2-cells `(0 : a ⟶ b) ⟶ f` in `ArrowTwoCat A` with
nullhomotopies in `(Arrow.nullhomotopyStructure A).hom f` (`Θ_Δ(f)`). -/
def arrowTwoCellZeroEquiv {a b : ArrowTwoCat A} (f : a ⟶ b) :
    ((0 : a ⟶ b) ⟶ f) ≃ (Arrow.nullhomotopyStructure A).hom f where
  toFun φ := ⟨φ.val, ⟨by simp, by simp⟩⟩
  invFun φ := ⟨φ.1, by rw [φ.2.1]; simp, by rw [φ.2.2]; simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma arrowTwoCellZeroEquiv_val {a b : ArrowTwoCat A} (f : a ⟶ b) (φ : (0 : a ⟶ b) ⟶ f) :
    (arrowTwoCellZeroEquiv A f φ).1 = φ.val := by rfl

@[simp]
lemma arrowTwoCellZeroEquiv_symm_val {a b : ArrowTwoCat A} (f : a ⟶ b)
    (φ : (Arrow.nullhomotopyStructure A).hom f) :
    ((arrowTwoCellZeroEquiv A f).symm φ).val = φ.1 := by rfl

/-- Isomorphism of nullhomotopy structures showing that `ofBicategoryZero (ArrowTwoCat A)`
coincides with `Θ_Δ` (`arrowTwoCatInducedNullhomotopy A`), including two-sided whiskering. -/
def arrowTwoCatNullhomotopyIso :
    ofBicategoryZero (ArrowTwoCat A) ≅ arrowTwoCatInducedNullhomotopy A :=
  NullhomotopyStructure.isoOfEquiv
    (fun {_ _} f ↦ arrowTwoCellZeroEquiv A f)
    (fun {_ _ _ _ _} u φ v ↦ by
      apply Subtype.ext
      change (eqToHom _ ≫ ((u ◁ φ) ▷ v) ≫ eqToHom _ : _ ⟶ _).val =
        ((Arrow.nullhomotopyStructure A).whisker u (arrowTwoCellZeroEquiv A _ φ) v).1
      rw [ArrowTwoCat.eqToHom_comp_val, ArrowTwoCat.comp_eqToHom_val]
      exact Category.assoc _ _ _)

/-- When `A` has a zero object, `ofBicategoryZeroObject (ArrowTwoCat A)` coincides with `Θ_Δ`. -/
noncomputable def arrowTwoCatNullhomotopyZeroObjectIso [HasZeroObject A] :
    ofBicategoryZeroObject (ArrowTwoCat A) ≅ arrowTwoCatInducedNullhomotopy A := by
  have hzero : @HasZeroObject.zeroMorphismsOfZeroObject (ArrowTwoCat A) _ _ =
      ArrowTwoCat.instHasZeroMorphisms := Subsingleton.elim _ _
  rw [ofBicategoryZeroObject_def, hzero]
  exact arrowTwoCatNullhomotopyIso A

/-- Strict isomorphism of categories with nullhomotopies
`(ArrowTwoCat A, ofBicategoryZero (ArrowTwoCat A)) → (Arrow A, Arrow.nullhomotopyStructure A)`. -/
def arrowTwoCatToArrowNullhomotopy :
    NullhomotopyFunctor (ofBicategoryZero (ArrowTwoCat A)) (Arrow.nullhomotopyStructure A) where
  toFunctor :=
    { obj := ArrowTwoCat.of
      map := fun f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  mapNullhomotopy {_ _ f} φ := arrowTwoCellZeroEquiv A f φ
  map_whisker u φ v := by
    apply Subtype.ext
    rw [Arrow.nullhomotopyStructure_congr_val, Arrow.nullhomotopyStructure_whisker_val]
    change (eqToHom _ ≫ ((u ◁ φ) ▷ v) ≫ eqToHom _ : _ ⟶ _).val = _
    rw [ArrowTwoCat.eqToHom_comp_val, ArrowTwoCat.comp_eqToHom_val]
    exact Category.assoc _ _ _

/-- Strict inverse of `arrowTwoCatToArrowNullhomotopy A`. -/
def arrowToArrowTwoCatNullhomotopy :
    NullhomotopyFunctor (Arrow.nullhomotopyStructure A) (ofBicategoryZero (ArrowTwoCat A)) where
  toFunctor :=
    { obj := ArrowTwoCat.mk
      map := fun f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  mapNullhomotopy {a b f} φ := (arrowTwoCellZeroEquiv A (a := ⟨a⟩) (b := ⟨b⟩) f).symm φ
  map_whisker u φ v := by
    apply ArrowTwoCell.ext
    rw [ofBicategoryZero_congr, ofBicategoryZero_whisker, ArrowTwoCat.comp_eqToHom_val,
      ArrowTwoCat.eqToHom_comp_val, ArrowTwoCat.comp_eqToHom_val]
    exact (Category.assoc _ _ _).symm

/-- The nullhomotopy structure on `ReflGraphTwoCat A` induced by
`reflGraphNullhomotopyStructure A`. -/
@[implicit_reducible]
noncomputable def reflGraphTwoCatInducedNullhomotopy [HasKernels A] :
    NullhomotopyStructure.{v} (ReflGraphTwoCat A) where
  hom {_ _} f := (reflGraphNullhomotopyStructure A).hom f
  whisker u φ v := (reflGraphNullhomotopyStructure A).whisker u φ v
  whisker_id φ := (reflGraphNullhomotopyStructure A).whisker_id φ
  whisker_comp u' u φ v v' := (reflGraphNullhomotopyStructure A).whisker_comp u' u φ v v'

/-- Explicit bijection identifying 2-cells `(0 : G ⟶ H) ⟶ f` in `ReflGraphTwoCat A` with
nullhomotopies in `(reflGraphNullhomotopyStructure A).hom f`. -/
noncomputable def reflGraphTwoCellZeroEquiv [HasKernels A] {G H : ReflGraphTwoCat A} (f : G ⟶ H) :
    ((0 : G ⟶ H) ⟶ f) ≃ (reflGraphNullhomotopyStructure A).hom f where
  toFun α :=
    ⟨α.app, α.app_d, α.app_c, by
      have h := α.naturality
      rw [ReflGraphTwoCat.zero_φ₁, zero_comp, sub_zero, zero_add] at h
      have hk := congrArg (kernel.ι G.of.d ≫ ·) h
      rw [Preadditive.comp_add, Preadditive.comp_sub, kernel.condition_assoc,
        kernel.condition_assoc, zero_comp, zero_comp, sub_zero, zero_add] at hk
      exact hk.trans (normalizationFunctor_map_left_comp_ι A f).symm⟩
  invFun φ :=
    { app := φ.1
      app_d := φ.2.1
      app_c := φ.2.2.1
      naturality := by
        rw [ReflGraphTwoCat.zero_φ₁, zero_comp, sub_zero, zero_add]
        apply reflGraph_hom_ext_of_e_kernel
        · have hc : φ.1 ≫ H.of.c = f.φ₀ := φ.2.2.1
          rw [G.of.ec_assoc, Preadditive.comp_add, Preadditive.comp_sub, G.of.ed_assoc,
            G.of.ed_assoc, reassoc_of% hc, f.comm_e]
          abel
        · have hk : kernel.ι G.of.d ≫ G.of.c ≫ φ.1 = kernel.ι G.of.d ≫ f.φ₁ :=
            φ.2.2.2.trans (normalizationFunctor_map_left_comp_ι A f)
          rw [hk, Preadditive.comp_add, Preadditive.comp_sub, kernel.condition_assoc,
            kernel.condition_assoc, zero_comp, zero_comp, sub_zero, zero_add] }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma reflGraphTwoCellZeroEquiv_val [HasKernels A] {G H : ReflGraphTwoCat A} (f : G ⟶ H)
    (α : (0 : G ⟶ H) ⟶ f) :
    (reflGraphTwoCellZeroEquiv A f α).1 = α.app := by rfl

@[simp]
lemma reflGraphTwoCellZeroEquiv_symm_app [HasKernels A] {G H : ReflGraphTwoCat A} (f : G ⟶ H)
    (φ : (reflGraphNullhomotopyStructure A).hom f) :
    ((reflGraphTwoCellZeroEquiv A f).symm φ).app = φ.1 := by rfl

/-- Isomorphism of nullhomotopy structures showing that `ofBicategoryZero (ReflGraphTwoCat A)`
coincides with `reflGraphTwoCatInducedNullhomotopy A`, including two-sided whiskering. -/
noncomputable def reflGraphTwoCatNullhomotopyIso [HasKernels A] :
    ofBicategoryZero (ReflGraphTwoCat A) ≅ reflGraphTwoCatInducedNullhomotopy A :=
  NullhomotopyStructure.isoOfEquiv
    (fun {_ _} f ↦ reflGraphTwoCellZeroEquiv A f)
    (fun {_ _ _ _ _} u α v ↦ by
      apply reflGraphNullhomotopy_hom_ext
      change (eqToHom _ ≫ ((u ◁ α) ▷ v) ≫ eqToHom _ : _ ⟶ _).app =
        ((reflGraphNullhomotopyStructure A).whisker u (reflGraphTwoCellZeroEquiv A _ α) v).1
      rw [ReflGraphTwoCat.eqToHom_comp_app, ReflGraphTwoCat.comp_eqToHom_app]
      exact Category.assoc _ _ _)

/-- When `A` has a zero object and kernels, `ofBicategoryZeroObject (ReflGraphTwoCat A)`
coincides with `reflGraphTwoCatInducedNullhomotopy A`. -/
noncomputable def reflGraphTwoCatNullhomotopyZeroObjectIso [HasKernels A] [HasZeroObject A] :
    ofBicategoryZeroObject (ReflGraphTwoCat A) ≅ reflGraphTwoCatInducedNullhomotopy A := by
  have hzero : @HasZeroObject.zeroMorphismsOfZeroObject (ReflGraphTwoCat A) _ _ =
      ReflGraphTwoCat.instHasZeroMorphisms := Subsingleton.elim _ _
  rw [ofBicategoryZeroObject_def, hzero]
  exact reflGraphTwoCatNullhomotopyIso A

end NullhomotopyExtension

end ArrowTwoCategory

/-! ## Non-vacuity witness on `AddCommGrpCat.{0}` -/

section NonVacuity

/-- Non-vacuity witness on `AddCommGrpCat.{0}`: the identity arrow `a = 𝟙 ℤ` has non-trivial
denormalization internal groupoid, non-trivial internal composition `denormComp a`, and a
non-trivial 2-cell `0 ⟶ 𝟙 a` in `ArrowTwoCat AddCommGrpCat.{0}` matching the canonical
nullhomotopy in `Θ_Δ` and transporting faithfully via `denormTwoCellEquiv`. -/
theorem exists_nontrivial_internalGroupoidTwoCat :
    ∃ (a : Arrow AddCommGrpCat.{0}) (G : InternalGroupoidCat AddCommGrpCat.{0})
      (f : (⟨a⟩ : ArrowTwoCat AddCommGrpCat.{0}) ⟶ ⟨a⟩)
      (φ : (0 : (⟨a⟩ : ArrowTwoCat AddCommGrpCat.{0}) ⟶ ⟨a⟩) ⟶ f),
      G.toReflGraph = (denormalizationFunctor AddCommGrpCat.{0}).obj a ∧
      G.toReflGraph.IsInternalGroupoid ∧
      f ≠ 0 ∧
      φ.val ≠ 0 ∧
      (arrowTwoCellZeroEquiv AddCommGrpCat.{0} f φ).1 ≠ 0 ∧
      (denormTwoCellEquiv (0 : (⟨a⟩ : ArrowTwoCat AddCommGrpCat.{0}) ⟶ ⟨a⟩) f φ).app ≠ 0 := by
  let Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
  let a : Arrow AddCommGrpCat.{0} := Arrow.mk (𝟙 Z)
  let a₂ : ArrowTwoCat AddCommGrpCat.{0} := ⟨a⟩
  let G : InternalGroupoidCat AddCommGrpCat.{0} :=
    (reflGraphToInternalGroupoid AddCommGrpCat.{0}).obj
      ((denormalizationFunctor AddCommGrpCat.{0}).obj a)
  let f : a₂ ⟶ a₂ := 𝟙 a₂
  let φ : (0 : a₂ ⟶ a₂) ⟶ f :=
    { val := 𝟙 Z
      left_eq := by dsimp [a₂, a, f]; simp; rfl
      right_eq := by dsimp [a₂, a, f]; simp; rfl }
  have hid_ne : (𝟙 Z : Z ⟶ Z) ≠ 0 := by
    intro h
    have h1 := ConcreteCategory.congr_hom h (1 : ℤ)
    simp [Z] at h1
  refine ⟨a, G, f, φ, rfl, G.isInternalGroupoid, ?_, hid_ne, hid_ne, ?_⟩
  · intro hf
    exact hid_ne (congrArg CommaMorphism.left hf)
  · intro hα
    change biprod.lift _ (𝟙 Z) = 0 at hα
    have hsnd := congrArg (· ≫ biprod.snd) hα
    rw [biprod.lift_snd, zero_comp] at hsnd
    exact hid_ne hsnd

end NonVacuity

end Papers.arxiv_2310_00279
