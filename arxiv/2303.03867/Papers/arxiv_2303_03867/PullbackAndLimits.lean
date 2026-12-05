module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Boccali, Andrea Laretto, Fosco
   Loregian, Stefano Luneia, "Completeness for categories of generalized automata",
   arXiv:2303.03867, https://arxiv.org/abs/2303.03867, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2023.20. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import Papers.arxiv_2303_03867.Automata

/-!
# Adjoint Triples and Pullback Characterization of $F$-Automata

Formalization of adjoint-triple composition and Proposition 3.5 of
Guido Boccali, Andrea Laretto, Fosco Loregian, and Stefano Luneia, *Completeness for categories of
generalized automata* (`arXiv:2303.03867`, `DOI:10.4230/LIPIcs.CALCO.2023.20`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

We establish:
- Adjoint-triple composition (`L ⊣ G ⊣ R` yields `G ⋙ L ⊣ G ⋙ R` and `L ⋙ G ⊣ R ⋙ G`),
  witnessed concretely on `typeSumFunctor ⊣ typeDiagFunctor ⊣ typeProdFunctor` between
  `Type u × Type u` and `Type u`.
- The strict 2-pullback characterization (1-cell functor lifting and 2-cell natural
  transformation lifting) of `FMealyMachine F O` over
  `Endofunctor.Algebra F ⥤ K ⥢ CostructuredArrow F O` and of `FMooreMachine F O` over
  `Endofunctor.Algebra F ⥤ K ⥢ Over O`, including `Limits.IsPullback` in `Cat.{v, max u v}`.

## Main declarations

- `Papers.arxiv_2303_03867.adjTripleLeftComonadLeftAdjoint`,
  `Papers.arxiv_2303_03867.adjTripleRightComonadLeftAdjoint`: adjunctions `G ⋙ L ⊣ G ⋙ R` and
  `L ⋙ G ⊣ R ⋙ G` induced by an adjoint triple `L ⊣ G ⊣ R`.
- `Papers.arxiv_2303_03867.typeSumFunctor`,
  `Papers.arxiv_2303_03867.typeDiagFunctor`,
  `Papers.arxiv_2303_03867.typeProdFunctor`,
  `Papers.arxiv_2303_03867.typeSumAdjDiag`,
  `Papers.arxiv_2303_03867.typeDiagAdjProd`,
  `Papers.arxiv_2303_03867.adjTripleWitness`: concrete adjoint-triple witness
  `typeSumFunctor ⊣ typeDiagFunctor ⊣ typeProdFunctor` in `Type u`.
- `Papers.arxiv_2303_03867.FMealyMachine.pullbackLift`,
  `Papers.arxiv_2303_03867.FMealyMachine.natTransLift`,
  `Papers.arxiv_2303_03867.FMooreMachine.pullbackLift`,
  `Papers.arxiv_2303_03867.FMooreMachine.natTransLift`,
  `Papers.arxiv_2303_03867.FMealyMachine.isPullbackCat`,
  `Papers.arxiv_2303_03867.FMooreMachine.isPullbackCat`: strict 2-pullback characterizations of
  `F`-Mealy and `F`-Moore machines in `Cat.{v, max u v}`.

## Source correspondence

- Section 3 (adjoint triples `L \dashv G \dashv R`): `adjTripleLeftComonadLeftAdjoint`,
  `adjTripleRightComonadLeftAdjoint`, `typeSumFunctor`, `typeDiagFunctor`, `typeProdFunctor`,
  `typeSumAdjDiag`, `typeDiagAdjProd`, `adjTripleWitness`.
- `\label{machines_are_pb}` (`\label{mly_pb}`, strict 2-pullbacks in `Cat`):
  `FMealyMachine.pullbackLift`, `FMealyMachine.ext_obj`,
  `FMealyMachine.pullbackLift_comp_toAlgebra`,
  `FMealyMachine.pullbackLift_comp_toCostructuredArrow`, `FMealyMachine.pullbackLift_uniq`,
  `FMealyMachine.natTransLift`, `FMealyMachine.natTransLift_whiskerRight_toAlgebra`,
  `FMealyMachine.natTransLift_whiskerRight_toCostructuredArrow`,
  `FMealyMachine.natTransLift_uniq`, `FMealyMachine.isPullbackCat`,
  `FMooreMachine.pullbackLift`, `FMooreMachine.ext_obj`,
  `FMooreMachine.pullbackLift_comp_toAlgebra`, `FMooreMachine.pullbackLift_comp_toOver`,
  `FMooreMachine.pullbackLift_uniq`, `FMooreMachine.natTransLift`,
  `FMooreMachine.natTransLift_whiskerRight_toAlgebra`,
  `FMooreMachine.natTransLift_whiskerRight_toOver`, `FMooreMachine.natTransLift_uniq`,
  `FMooreMachine.isPullbackCat`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_03867

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂ v u

section AdjointTriple

variable {B : Type u₁} [Category.{v₁} B] {E : Type u₂} [Category.{v₂} E]
variable {L : B ⥤ E} {G : E ⥤ B} {R : B ⥤ E}

/-- Given an adjoint triple `L ⊣ G ⊣ R`, the endofunctor `G ⋙ L : E ⥤ E` is left adjoint to
`G ⋙ R : E ⥤ E`. -/
def adjTripleLeftComonadLeftAdjoint (hLG : L ⊣ G) (hGR : G ⊣ R) : (G ⋙ L) ⊣ (G ⋙ R) :=
  hGR.comp hLG

/-- Given an adjoint triple `L ⊣ G ⊣ R`, the endofunctor `L ⋙ G : B ⥤ B` is left adjoint to
`R ⋙ G : B ⥤ B`. -/
def adjTripleRightComonadLeftAdjoint (hLG : L ⊣ G) (hGR : G ⊣ R) : (L ⋙ G) ⊣ (R ⋙ G) :=
  hLG.comp hGR

/-- Disjoint-union functor `(X, Y) ↦ X ⊕ Y` on `Type u × Type u`. -/
@[simps]
def typeSumFunctor : Type u × Type u ⥤ Type u where
  obj P := P.1 ⊕ P.2
  map f := TypeCat.ofHom (Sum.map f.1 f.2)
  map_id _ := by
    ext x
    cases x <;> rfl
  map_comp _ _ := by
    ext x
    cases x <;> rfl

/-- Diagonal functor `X ↦ (X, X)` into `Type u × Type u`. -/
@[simps]
def typeDiagFunctor : Type u ⥤ Type u × Type u where
  obj X := (X, X)
  map f := (f, f)

/-- Cartesian-product functor `(X, Y) ↦ X × Y` on `Type u × Type u`. -/
@[simps]
def typeProdFunctor : Type u × Type u ⥤ Type u where
  obj P := P.1 × P.2
  map f := TypeCat.ofHom (Prod.map f.1 f.2)

/-- The disjoint-union functor `typeSumFunctor` is left adjoint to `typeDiagFunctor`. -/
def typeSumAdjDiag : typeSumFunctor.{u} ⊣ typeDiagFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦
            (TypeCat.ofHom (fun a ↦ f (Sum.inl a)), TypeCat.ofHom (fun b ↦ f (Sum.inr b)))
          invFun := fun g ↦ TypeCat.ofHom (Sum.elim g.1 g.2)
          left_inv := fun f ↦ by
            ext x
            cases x <;> rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ by
        ext x
        cases x <;> rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- The diagonal functor `typeDiagFunctor` is left adjoint to `typeProdFunctor`. -/
def typeDiagAdjProd : typeDiagFunctor.{u} ⊣ typeProdFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ TypeCat.ofHom (fun x ↦ (f.1 x, f.2 x))
          invFun := fun g ↦
            (TypeCat.ofHom (fun x ↦ (g x).1), TypeCat.ofHom (fun x ↦ (g x).2))
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- Concrete non-trivial adjoint-triple witness in `Type u`, instantiating
`adjTripleLeftComonadLeftAdjoint` and `adjTripleRightComonadLeftAdjoint` on
`typeSumFunctor ⊣ typeDiagFunctor ⊣ typeProdFunctor`. -/
theorem adjTripleWitness :
    Nonempty
      ((typeDiagFunctor.{u} ⋙ typeSumFunctor.{u}) ⊣
        (typeDiagFunctor.{u} ⋙ typeProdFunctor.{u})) ∧
    Nonempty
      ((typeSumFunctor.{u} ⋙ typeDiagFunctor.{u}) ⊣
        (typeProdFunctor.{u} ⋙ typeDiagFunctor.{u})) :=
  ⟨⟨adjTripleLeftComonadLeftAdjoint typeSumAdjDiag.{u} typeDiagAdjProd.{u}⟩,
   ⟨adjTripleRightComonadLeftAdjoint typeSumAdjDiag.{u} typeDiagAdjProd.{u}⟩⟩

end AdjointTriple

section PullbackUniversalProperty

variable {K : Type u} [Category.{v} K] (F : K ⥤ K) (O : K)

namespace FMealyMachine

section Cone

variable {D : Type u₁} [Category.{v₁} D]

section FunctorCone

variable (P : D ⥤ Endofunctor.Algebra F) (Q : D ⥤ CostructuredArrow F O)
variable (h : P ⋙ Endofunctor.Algebra.forget F = Q ⋙ CostructuredArrow.proj F O)

/-- Universal mediating functor into `FMealyMachine F O` for any cone `(P, Q)` over the
cospan `Endofunctor.Algebra F ⥤ K ⥢ CostructuredArrow F O`. -/
@[simps]
def pullbackLift : D ⥤ FMealyMachine F O where
  obj X :=
    { carrier := (P.obj X).a
      next := (P.obj X).str
      out := F.map (eqToHom (Functor.congr_obj h X)) ≫ (Q.obj X).hom }
  map {X Y} f :=
    { hom := (P.map f).f
      next_comm := (P.map f).h
      out_comm := by
        have h0 : ∀ Z : D, (P.obj Z).a = (Q.obj Z).left := fun Z ↦ Functor.congr_obj h Z
        have hhom : (P.map f).f = eqToHom (h0 X) ≫ (Q.map f).left ≫ eqToHom (h0 Y).symm :=
          Functor.congr_hom h f
        have hnat : (P.map f).f ≫ eqToHom (h0 Y) = eqToHom (h0 X) ≫ (Q.map f).left := by
          simp only [hhom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        rw [← Category.assoc, ← F.map_comp, hnat, F.map_comp, Category.assoc]
        exact congrArg (F.map (eqToHom (h0 X)) ≫ ·) (CostructuredArrow.w (Q.map f)) }

theorem ext_obj {M₁ M₂ : FMealyMachine F O}
    (ha : (toAlgebra F O).obj M₁ = (toAlgebra F O).obj M₂)
    (hq : (toCostructuredArrow F O).obj M₁ = (toCostructuredArrow F O).obj M₂) :
    M₁ = M₂ := by
  rcases M₁ with ⟨c₁, n₁, o₁⟩
  rcases M₂ with ⟨c₂, n₂, o₂⟩
  have ha' : ({ a := c₁, str := n₁ } : Endofunctor.Algebra F) = { a := c₂, str := n₂ } := ha
  cases ha'
  have hq' : ({ left := c₁, right := ⟨⟨⟩⟩, hom := o₁ } : CostructuredArrow F O) =
      { left := c₁, right := ⟨⟨⟩⟩, hom := o₂ } := hq
  cases hq'
  rfl

theorem pullbackLift_comp_toAlgebra :
    pullbackLift F O P Q h ⋙ toAlgebra F O = P :=
  rfl

theorem pullbackLift_comp_toCostructuredArrow :
    pullbackLift F O P Q h ⋙ toCostructuredArrow F O = Q := by
  have hobj : ∀ X : D, (pullbackLift F O P Q h ⋙ toCostructuredArrow F O).obj X = Q.obj X := by
    intro X
    have hobjX : (P.obj X).a = (Q.obj X).left := Functor.congr_obj h X
    rcases hQX : Q.obj X with ⟨qleft, ⟨⟨⟩⟩, qhom⟩
    have hobjX' : (P.obj X).a = qleft := hobjX.trans (congrArg CostructuredArrow.left hQX)
    cases hobjX'
    dsimp only [Functor.comp_obj, pullbackLift]
    have hqhom : ∀ {A B : CostructuredArrow F O} (p : A = B),
        A.hom = F.map (eqToHom (congrArg CostructuredArrow.left p)) ≫ B.hom := fun p ↦ by
      cases p
      simp only [eqToHom_refl, F.map_id, Category.id_comp]
    have hqhom' : (Q.obj X).hom =
        F.map (eqToHom (congrArg CostructuredArrow.left hQX)) ≫
          (qhom : F.obj (P.obj X).a ⟶ O) := hqhom hQX
    rw [hqhom', ← Category.assoc, ← F.map_comp]
    have hcomp :
        (eqToHom (Functor.congr_obj h X) :
          (P.obj X).a ⟶ (CostructuredArrow.proj F O).obj (Q.obj X)) ≫
          eqToHom (congrArg CostructuredArrow.left hQX) = 𝟙 (P.obj X).a :=
      (eqToHom_trans _ _).trans (eqToHom_refl _ _)
    rw [hcomp, F.map_id, Category.id_comp]
    rfl
  refine CategoryTheory.Functor.hext hobj (fun X Y f ↦ ?_)
  refine (conj_eqToHom_iff_heq
    ((pullbackLift F O P Q h ⋙ toCostructuredArrow F O).map f) (Q.map f)
    (hobj X) (hobj Y)).mp ?_
  apply CostructuredArrow.ext
  have h0 : ∀ Z : D, (P.obj Z).a = (Q.obj Z).left := fun Z ↦ Functor.congr_obj h Z
  have hhom : (P.map f).f = eqToHom (h0 X) ≫ (Q.map f).left ≫ eqToHom (h0 Y).symm :=
    Functor.congr_hom h f
  have heq_left : ∀ {A B : CostructuredArrow F O} (p : A = B),
      (eqToHom p).left = eqToHom (congrArg CostructuredArrow.left p) := fun p ↦ by
    cases p
    rfl
  change (P.map f).f = (eqToHom (hobj X)).left ≫ (Q.map f).left ≫ (eqToHom (hobj Y).symm).left
  rw [heq_left, heq_left]
  exact hhom

theorem pullbackLift_uniq (M : D ⥤ FMealyMachine F O)
    (hP : M ⋙ toAlgebra F O = P) (hQ : M ⋙ toCostructuredArrow F O = Q) :
    M = pullbackLift F O P Q h := by
  have hobj : ∀ X : D, M.obj X = (pullbackLift F O P Q h).obj X := fun X ↦
    ext_obj F O
      ((Functor.congr_obj hP X).trans
        (Functor.congr_obj (pullbackLift_comp_toAlgebra F O P Q h) X).symm)
      ((Functor.congr_obj hQ X).trans
        (Functor.congr_obj (pullbackLift_comp_toCostructuredArrow F O P Q h) X).symm)
  refine CategoryTheory.Functor.hext hobj (fun X Y f ↦ ?_)
  refine (conj_eqToHom_iff_heq (M.map f) ((pullbackLift F O P Q h).map f)
    (hobj X) (hobj Y)).mp ?_
  apply hom_ext
  have hp0 : ∀ Z : D, (M.obj Z).carrier = (P.obj Z).a := fun Z ↦
    congrArg Endofunctor.Algebra.a (Functor.congr_obj hP Z)
  have hPf : (M.map f).hom = eqToHom (hp0 X) ≫ (P.map f).f ≫ eqToHom (hp0 Y).symm := by
    have h1 := congrArg Endofunctor.Algebra.Hom.f (Functor.congr_hom hP f)
    change (M.map f).hom =
      (eqToHom (Functor.congr_obj hP X)).f ≫ (P.map f).f ≫
        (eqToHom (Functor.congr_obj hP Y).symm).f at h1
    have heq_f : ∀ {A B : Endofunctor.Algebra F} (p : A = B),
        (eqToHom p).f = eqToHom (congrArg Endofunctor.Algebra.a p) := fun p ↦ by
      cases p
      rfl
    rw [heq_f, heq_f] at h1
    exact h1
  have heq_hom : ∀ {A B : FMealyMachine F O} (p : A = B),
      (eqToHom p).hom = eqToHom (congrArg FMealyMachine.carrier p) := fun p ↦ by
    cases p
    rfl
  change (M.map f).hom = (eqToHom (hobj X)).hom ≫ (P.map f).f ≫ (eqToHom (hobj Y).symm).hom
  rw [heq_hom, heq_hom]
  exact hPf

end FunctorCone

/-- Universal mediating natural transformation into `FMealyMachine F O` for any two functors
`M₁ M₂ : D ⥤ FMealyMachine F O` and compatible natural transformations on their projections
(strict 2-pullback property in `Cat`, Proposition 3.5). -/
@[simps]
def natTransLift {M₁ M₂ : D ⥤ FMealyMachine F O}
    (α : M₁ ⋙ toAlgebra F O ⟶ M₂ ⋙ toAlgebra F O)
    (β : M₁ ⋙ toCostructuredArrow F O ⟶ M₂ ⋙ toCostructuredArrow F O)
    (h : Functor.whiskerRight α (Endofunctor.Algebra.forget F) =
      Functor.whiskerRight β (CostructuredArrow.proj F O)) :
    M₁ ⟶ M₂ where
  app X :=
    { hom := (α.app X).f
      next_comm := (α.app X).h
      out_comm := by
        have hX : (α.app X).f = (β.app X).left := NatTrans.congr_app h X
        rw [hX]
        exact CostructuredArrow.w (β.app X) }
  naturality {X Y} f := by
    ext
    exact congrArg Endofunctor.Algebra.Hom.f (α.naturality f)

@[simp]
theorem natTransLift_whiskerRight_toAlgebra {M₁ M₂ : D ⥤ FMealyMachine F O}
    (α : M₁ ⋙ toAlgebra F O ⟶ M₂ ⋙ toAlgebra F O)
    (β : M₁ ⋙ toCostructuredArrow F O ⟶ M₂ ⋙ toCostructuredArrow F O)
    (h : Functor.whiskerRight α (Endofunctor.Algebra.forget F) =
      Functor.whiskerRight β (CostructuredArrow.proj F O)) :
    Functor.whiskerRight (natTransLift F O α β h) (toAlgebra F O) = α := by
  ext X
  rfl

@[simp]
theorem natTransLift_whiskerRight_toCostructuredArrow {M₁ M₂ : D ⥤ FMealyMachine F O}
    (α : M₁ ⋙ toAlgebra F O ⟶ M₂ ⋙ toAlgebra F O)
    (β : M₁ ⋙ toCostructuredArrow F O ⟶ M₂ ⋙ toCostructuredArrow F O)
    (h : Functor.whiskerRight α (Endofunctor.Algebra.forget F) =
      Functor.whiskerRight β (CostructuredArrow.proj F O)) :
    Functor.whiskerRight (natTransLift F O α β h) (toCostructuredArrow F O) = β := by
  ext X
  exact NatTrans.congr_app h X

theorem natTransLift_uniq {M₁ M₂ : D ⥤ FMealyMachine F O}
    (α : M₁ ⋙ toAlgebra F O ⟶ M₂ ⋙ toAlgebra F O)
    (β : M₁ ⋙ toCostructuredArrow F O ⟶ M₂ ⋙ toCostructuredArrow F O)
    (h : Functor.whiskerRight α (Endofunctor.Algebra.forget F) =
      Functor.whiskerRight β (CostructuredArrow.proj F O))
    (γ : M₁ ⟶ M₂)
    (hα : Functor.whiskerRight γ (toAlgebra F O) = α)
    (_hβ : Functor.whiskerRight γ (toCostructuredArrow F O) = β) :
    γ = natTransLift F O α β h := by
  ext X
  exact congrArg Endofunctor.Algebra.Hom.f (NatTrans.congr_app hα X)

end Cone

section CatPullback

variable {K₀ : Type (max u v)} [Category.{v} K₀] (F₀ : K₀ ⥤ K₀) (O₀ : K₀)

/-- Proposition 3.5: `FMealyMachine F₀ O₀` is a pullback of
`Endofunctor.Algebra F₀ ⥤ K₀ ⥢ CostructuredArrow F₀ O₀` in `Cat.{v, max u v}`. -/
theorem isPullbackCat :
    IsPullback
      (toCostructuredArrow F₀ O₀).toCatHom
      (toAlgebra F₀ O₀).toCatHom
      (CostructuredArrow.proj F₀ O₀).toCatHom
      (Endofunctor.Algebra.forget F₀).toCatHom where
  w := Cat.ext rfl
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ (pullbackLift F₀ O₀ s.snd.toFunctor s.fst.toFunctor
      (Cat.ext_iff.mp s.condition).symm).toCatHom)
    (fun s ↦ Cat.ext (pullbackLift_comp_toCostructuredArrow F₀ O₀ s.snd.toFunctor s.fst.toFunctor
      (Cat.ext_iff.mp s.condition).symm))
    (fun s ↦ Cat.ext (pullbackLift_comp_toAlgebra F₀ O₀ s.snd.toFunctor s.fst.toFunctor
      (Cat.ext_iff.mp s.condition).symm))
    (fun s m hm₁ hm₂ ↦ Cat.ext (pullbackLift_uniq F₀ O₀ s.snd.toFunctor s.fst.toFunctor
      (Cat.ext_iff.mp s.condition).symm m.toFunctor
      (Cat.ext_iff.mp hm₂) (Cat.ext_iff.mp hm₁)))⟩

end CatPullback

end FMealyMachine

namespace FMooreMachine

section Cone

variable {D : Type u₁} [Category.{v₁} D]

section FunctorCone

variable (P : D ⥤ Endofunctor.Algebra F) (Q : D ⥤ Over O)
variable (h : P ⋙ Endofunctor.Algebra.forget F = Q ⋙ Over.forget O)

/-- Universal mediating functor into `FMooreMachine F O` for any cone `(P, Q)` over the
cospan `Endofunctor.Algebra F ⥤ K ⥢ Over O`. -/
@[simps]
def pullbackLift : D ⥤ FMooreMachine F O where
  obj X :=
    { carrier := (P.obj X).a
      next := (P.obj X).str
      out := eqToHom (Functor.congr_obj h X) ≫ (Q.obj X).hom }
  map {X Y} f :=
    { hom := (P.map f).f
      next_comm := (P.map f).h
      out_comm := by
        have h0 : ∀ Z : D, (P.obj Z).a = (Q.obj Z).left := fun Z ↦ Functor.congr_obj h Z
        have hhom : (P.map f).f = eqToHom (h0 X) ≫ (Q.map f).left ≫ eqToHom (h0 Y).symm :=
          Functor.congr_hom h f
        have hnat : (P.map f).f ≫ eqToHom (h0 Y) = eqToHom (h0 X) ≫ (Q.map f).left := by
          simp only [hhom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (Q.obj Y).hom) hnat).trans
            ((Category.assoc _ _ _).trans
              (congrArg (eqToHom (h0 X) ≫ ·) (Over.w (Q.map f))))) }

theorem ext_obj {M₁ M₂ : FMooreMachine F O}
    (ha : (toAlgebra F O).obj M₁ = (toAlgebra F O).obj M₂)
    (hq : (toOver F O).obj M₁ = (toOver F O).obj M₂) :
    M₁ = M₂ := by
  rcases M₁ with ⟨c₁, n₁, o₁⟩
  rcases M₂ with ⟨c₂, n₂, o₂⟩
  have ha' : ({ a := c₁, str := n₁ } : Endofunctor.Algebra F) = { a := c₂, str := n₂ } := ha
  cases ha'
  have hq' : ({ left := c₁, right := ⟨⟨⟩⟩, hom := o₁ } : Over O) =
      { left := c₁, right := ⟨⟨⟩⟩, hom := o₂ } := hq
  cases hq'
  rfl

theorem pullbackLift_comp_toAlgebra :
    pullbackLift F O P Q h ⋙ toAlgebra F O = P :=
  rfl

theorem pullbackLift_comp_toOver :
    pullbackLift F O P Q h ⋙ toOver F O = Q := by
  have hobj : ∀ X : D, (pullbackLift F O P Q h ⋙ toOver F O).obj X = Q.obj X := by
    intro X
    have hobjX : (P.obj X).a = (Q.obj X).left := Functor.congr_obj h X
    rcases hQX : Q.obj X with ⟨qleft, ⟨⟨⟩⟩, qhom⟩
    have hobjX' : (P.obj X).a = qleft := hobjX.trans (congrArg CostructuredArrow.left hQX)
    cases hobjX'
    dsimp only [Functor.comp_obj, pullbackLift]
    have hqhom : ∀ {A B : Over O} (p : A = B),
        A.hom = eqToHom (congrArg CostructuredArrow.left p) ≫ B.hom := fun p ↦ by
      cases p
      simp only [eqToHom_refl, Category.id_comp]
    have hqhom' : (Q.obj X).hom =
        eqToHom (congrArg CostructuredArrow.left hQX) ≫ (qhom : (P.obj X).a ⟶ O) := hqhom hQX
    rw [hqhom', ← Category.assoc]
    have hcomp :
        (eqToHom (Functor.congr_obj h X) :
          (P.obj X).a ⟶ (Over.forget O).obj (Q.obj X)) ≫
          eqToHom (congrArg CostructuredArrow.left hQX) = 𝟙 (P.obj X).a :=
      (eqToHom_trans _ _).trans (eqToHom_refl _ _)
    rw [hcomp, Category.id_comp]
    rfl
  refine CategoryTheory.Functor.hext hobj (fun X Y f ↦ ?_)
  refine (conj_eqToHom_iff_heq
    ((pullbackLift F O P Q h ⋙ toOver F O).map f) (Q.map f)
    (hobj X) (hobj Y)).mp ?_
  apply Over.OverMorphism.ext
  have h0 : ∀ Z : D, (P.obj Z).a = (Q.obj Z).left := fun Z ↦ Functor.congr_obj h Z
  have hhom : (P.map f).f = eqToHom (h0 X) ≫ (Q.map f).left ≫ eqToHom (h0 Y).symm :=
    Functor.congr_hom h f
  have heq_left : ∀ {A B : Over O} (p : A = B),
      (eqToHom p).left = eqToHom (congrArg CostructuredArrow.left p) := fun p ↦ by
    cases p
    rfl
  change (P.map f).f = (eqToHom (hobj X)).left ≫ (Q.map f).left ≫ (eqToHom (hobj Y).symm).left
  rw [heq_left, heq_left]
  exact hhom

theorem pullbackLift_uniq (M : D ⥤ FMooreMachine F O)
    (hP : M ⋙ toAlgebra F O = P) (hQ : M ⋙ toOver F O = Q) :
    M = pullbackLift F O P Q h := by
  have hobj : ∀ X : D, M.obj X = (pullbackLift F O P Q h).obj X := fun X ↦
    ext_obj F O
      ((Functor.congr_obj hP X).trans
        (Functor.congr_obj (pullbackLift_comp_toAlgebra F O P Q h) X).symm)
      ((Functor.congr_obj hQ X).trans
        (Functor.congr_obj (pullbackLift_comp_toOver F O P Q h) X).symm)
  refine CategoryTheory.Functor.hext hobj (fun X Y f ↦ ?_)
  refine (conj_eqToHom_iff_heq (M.map f) ((pullbackLift F O P Q h).map f)
    (hobj X) (hobj Y)).mp ?_
  apply hom_ext
  have hp0 : ∀ Z : D, (M.obj Z).carrier = (P.obj Z).a := fun Z ↦
    congrArg Endofunctor.Algebra.a (Functor.congr_obj hP Z)
  have hPf : (M.map f).hom = eqToHom (hp0 X) ≫ (P.map f).f ≫ eqToHom (hp0 Y).symm := by
    have h1 := congrArg Endofunctor.Algebra.Hom.f (Functor.congr_hom hP f)
    change (M.map f).hom =
      (eqToHom (Functor.congr_obj hP X)).f ≫ (P.map f).f ≫
        (eqToHom (Functor.congr_obj hP Y).symm).f at h1
    have heq_f : ∀ {A B : Endofunctor.Algebra F} (p : A = B),
        (eqToHom p).f = eqToHom (congrArg Endofunctor.Algebra.a p) := fun p ↦ by
      cases p
      rfl
    rw [heq_f, heq_f] at h1
    exact h1
  have heq_hom : ∀ {A B : FMooreMachine F O} (p : A = B),
      (eqToHom p).hom = eqToHom (congrArg FMooreMachine.carrier p) := fun p ↦ by
    cases p
    rfl
  change (M.map f).hom = (eqToHom (hobj X)).hom ≫ (P.map f).f ≫ (eqToHom (hobj Y).symm).hom
  rw [heq_hom, heq_hom]
  exact hPf

end FunctorCone

/-- Universal mediating natural transformation into `FMooreMachine F O` for any two functors
`M₁ M₂ : D ⥤ FMooreMachine F O` and compatible natural transformations on their projections
(strict 2-pullback property in `Cat`, Proposition 3.5). -/
@[simps]
def natTransLift {M₁ M₂ : D ⥤ FMooreMachine F O}
    (α : M₁ ⋙ toAlgebra F O ⟶ M₂ ⋙ toAlgebra F O)
    (β : M₁ ⋙ toOver F O ⟶ M₂ ⋙ toOver F O)
    (h : Functor.whiskerRight α (Endofunctor.Algebra.forget F) =
      Functor.whiskerRight β (Over.forget O)) :
    M₁ ⟶ M₂ where
  app X :=
    { hom := (α.app X).f
      next_comm := (α.app X).h
      out_comm := by
        have hX : (α.app X).f = (β.app X).left := NatTrans.congr_app h X
        rw [hX]
        exact Over.w (β.app X) }
  naturality {X Y} f := by
    ext
    exact congrArg Endofunctor.Algebra.Hom.f (α.naturality f)

@[simp]
theorem natTransLift_whiskerRight_toAlgebra {M₁ M₂ : D ⥤ FMooreMachine F O}
    (α : M₁ ⋙ toAlgebra F O ⟶ M₂ ⋙ toAlgebra F O)
    (β : M₁ ⋙ toOver F O ⟶ M₂ ⋙ toOver F O)
    (h : Functor.whiskerRight α (Endofunctor.Algebra.forget F) =
      Functor.whiskerRight β (Over.forget O)) :
    Functor.whiskerRight (natTransLift F O α β h) (toAlgebra F O) = α := by
  ext X
  rfl

@[simp]
theorem natTransLift_whiskerRight_toOver {M₁ M₂ : D ⥤ FMooreMachine F O}
    (α : M₁ ⋙ toAlgebra F O ⟶ M₂ ⋙ toAlgebra F O)
    (β : M₁ ⋙ toOver F O ⟶ M₂ ⋙ toOver F O)
    (h : Functor.whiskerRight α (Endofunctor.Algebra.forget F) =
      Functor.whiskerRight β (Over.forget O)) :
    Functor.whiskerRight (natTransLift F O α β h) (toOver F O) = β := by
  ext X
  exact NatTrans.congr_app h X

theorem natTransLift_uniq {M₁ M₂ : D ⥤ FMooreMachine F O}
    (α : M₁ ⋙ toAlgebra F O ⟶ M₂ ⋙ toAlgebra F O)
    (β : M₁ ⋙ toOver F O ⟶ M₂ ⋙ toOver F O)
    (h : Functor.whiskerRight α (Endofunctor.Algebra.forget F) =
      Functor.whiskerRight β (Over.forget O))
    (γ : M₁ ⟶ M₂)
    (hα : Functor.whiskerRight γ (toAlgebra F O) = α)
    (_hβ : Functor.whiskerRight γ (toOver F O) = β) :
    γ = natTransLift F O α β h := by
  ext X
  exact congrArg Endofunctor.Algebra.Hom.f (NatTrans.congr_app hα X)

end Cone

section CatPullback

variable {K₀ : Type (max u v)} [Category.{v} K₀] (F₀ : K₀ ⥤ K₀) (O₀ : K₀)

/-- Proposition 3.5: `FMooreMachine F₀ O₀` is a pullback of
`Endofunctor.Algebra F₀ ⥤ K₀ ⥢ Over O₀` in `Cat.{v, max u v}`. -/
theorem isPullbackCat :
    IsPullback
      (toOver F₀ O₀).toCatHom
      (toAlgebra F₀ O₀).toCatHom
      (Over.forget O₀).toCatHom
      (Endofunctor.Algebra.forget F₀).toCatHom where
  w := Cat.ext rfl
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ (pullbackLift F₀ O₀ s.snd.toFunctor s.fst.toFunctor
      (Cat.ext_iff.mp s.condition).symm).toCatHom)
    (fun s ↦ Cat.ext (pullbackLift_comp_toOver F₀ O₀ s.snd.toFunctor s.fst.toFunctor
      (Cat.ext_iff.mp s.condition).symm))
    (fun s ↦ Cat.ext (pullbackLift_comp_toAlgebra F₀ O₀ s.snd.toFunctor s.fst.toFunctor
      (Cat.ext_iff.mp s.condition).symm))
    (fun s m hm₁ hm₂ ↦ Cat.ext (pullbackLift_uniq F₀ O₀ s.snd.toFunctor s.fst.toFunctor
      (Cat.ext_iff.mp s.condition).symm m.toFunctor
      (Cat.ext_iff.mp hm₂) (Cat.ext_iff.mp hm₁)))⟩

end CatPullback

end FMooreMachine

end PullbackUniversalProperty

end Papers.arxiv_2303_03867
