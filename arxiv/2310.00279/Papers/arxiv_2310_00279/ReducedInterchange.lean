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

public import Papers.arxiv_2310_00279.NullhomotopyCat
public import PaperLib.CategoryTheory.Monad.Idempotent.Basic
public import PaperLib.CategoryTheory.Monad.Idempotent.Comonad

/-!
# The Initial Embedding `Γ` and the Reduced Interchange Condition

This module completes Section 2 of *Completion under strong homotopy cokernels* (Enrico M. Vitale,
`arXiv:2310.00279`) under standard Lean axioms:

- the full, faithful, nullhomotopy-bijective embedding `gammaFunctor` / `gamma` from
  `(A, ofInitial A)` into `(Arrow A, Arrow.nullhomotopyStructure A)`;
- the reduced interchange condition `IsReducedInterchange` on a category with nullhomotopies,
  invariance under isomorphism and opposite duality, and general transfer backwards along any
  `NullhomotopyFunctor` injective on nullhomotopies
  (`IsReducedInterchange.of_nullhomotopyFunctor_injective`);
- verification of reduced interchange for `(Arrow A, Arrow.nullhomotopyStructure A)`,
  `(A, ofInitial A)` (via `gamma` and the injective-transfer theorem), `(A, ofIsInitial hI)`,
  idempotent monads (`ofPrecoradical S.η`), and idempotent comonads (`ofPreradical R.ε`);
- non-vacuity and sharpness witnesses on `Type`.

## Main declarations

- `Papers.arxiv_2310_00279.gammaFunctor`, `gammaFunctorFullyFaithful`,
  `instFullGammaFunctor`, `instFaithfulGammaFunctor`, `gamma`, `gammaNullhomotopyEquiv`,
  `gamma_mapNullhomotopy_bijective`
- `Papers.arxiv_2310_00279.IsReducedInterchange`, `isReducedInterchange_iff`,
  `whiskerRight_eq_whiskerLeft`, `isReducedInterchange_iff_of_iso`,
  `isReducedInterchange_op_iff`, `IsReducedInterchange.of_nullhomotopyFunctor_injective`
- `Papers.arxiv_2310_00279.instIsReducedInterchangeArrow`,
  `instIsReducedInterchangeOfInitial`, `instIsReducedInterchangeOfIsInitial`,
  `instIsReducedInterchangeOfPrecoradical`, `instIsReducedInterchangeOfPreradical`
- `Papers.arxiv_2310_00279.exists_nontrivial_nullhomotopyFunctor_type`,
  `exists_not_isReducedInterchange_type`

## Source correspondence

Corresponds to `main.tex` (`\label{SecCatNull}`, `arXiv:2310.00279`):
- `\label{ExFunctNullHom}` -> `gammaFunctor`, `gammaFunctorFullyFaithful`, `gamma`,
  `gammaNullhomotopyEquiv`, `gamma_mapNullhomotopy_bijective`
- `\label{CondRedInter}` -> `IsReducedInterchange`, `isReducedInterchange_iff`,
  `whiskerRight_eq_whiskerLeft`, `exists_not_isReducedInterchange_type`
- `\label{ExRedInter}` (1) -> `instIsReducedInterchangeArrow`
- `\label{ExRedInter}` (2) -> `IsReducedInterchange.of_nullhomotopyFunctor_injective`,
  `instIsReducedInterchangeOfInitial`, `instIsReducedInterchangeOfIsInitial`
- `\label{ExRedInter}` (3) -> `instIsReducedInterchangeOfPrecoradical`,
  `instIsReducedInterchangeOfPreradical`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_00279

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

/-! ## The initial embedding `Γ : (A, Θ_∅) → (Arrow A, Θ_Δ)` -/

section Gamma

universe v u

variable (A : Type u) [Category.{v} A] [HasInitial A]

/-- The functor `A ⥤ Arrow A` sending an object `X` to the unique morphism `⊥_ A ⟶ X` and a
morphism `f : X ⟶ Y` to the commutative square `(𝟙 (⊥_ A), f)`. -/
noncomputable def gammaFunctor : A ⥤ Arrow A where
  obj X := Arrow.mk (initial.to X)
  map {X Y} f := Arrow.homMk (𝟙 (⊥_ A)) f (initial.hom_ext _ _)
  map_id X := by apply Arrow.hom_ext <;> simp
  map_comp f g := by apply Arrow.hom_ext <;> simp

@[simp]
lemma gammaFunctor_obj_left (X : A) : ((gammaFunctor A).obj X).left = ⊥_ A := rfl

@[simp]
lemma gammaFunctor_obj_right (X : A) : ((gammaFunctor A).obj X).right = X := rfl

@[simp]
lemma gammaFunctor_obj_hom (X : A) :
    ((gammaFunctor A).obj X).hom = initial.to X := rfl

@[simp]
lemma gammaFunctor_map_left {X Y : A} (f : X ⟶ Y) :
    ((gammaFunctor A).map f).left = 𝟙 (⊥_ A) := rfl

@[simp]
lemma gammaFunctor_map_right {X Y : A} (f : X ⟶ Y) :
    ((gammaFunctor A).map f).right = f := rfl

/-- `gammaFunctor A` is fully faithful. -/
noncomputable def gammaFunctorFullyFaithful : (gammaFunctor A).FullyFaithful where
  preimage sq := sq.right
  map_preimage {X Y} sq := by
    apply Arrow.hom_ext
    · exact initial.hom_ext _ _
    · rfl
  preimage_map _ := rfl

/-- `gammaFunctor A` is a full functor. -/
noncomputable instance instFullGammaFunctor : (gammaFunctor A).Full :=
  (gammaFunctorFullyFaithful A).full

/-- `gammaFunctor A` is a faithful functor. -/
noncomputable instance instFaithfulGammaFunctor : (gammaFunctor A).Faithful :=
  (gammaFunctorFullyFaithful A).faithful

/-- The morphism of categories with nullhomotopies
`(A, ofInitial A) → (Arrow A, Arrow.nullhomotopyStructure A)`. -/
@[simps]
noncomputable def gamma :
    NullhomotopyFunctor (ofInitial A) (Arrow.nullhomotopyStructure A) where
  toFunctor := gammaFunctor A
  mapNullhomotopy {B C g} φ :=
    ⟨φ.1, ⟨initial.hom_ext _ _, φ.2⟩⟩
  map_whisker f φ h := by
    apply Subtype.ext
    dsimp only
    rw [ofInitial_whisker_val, Arrow.nullhomotopyStructure_congr_val,
      Arrow.nullhomotopyStructure_whisker_val]
    simp

/-- Equivalence witnessing that `(gamma A).mapNullhomotopy` is bijective on every arrow. -/
noncomputable def gammaNullhomotopyEquiv {B C : A} (g : B ⟶ C) :
    (ofInitial A).hom g ≃
      (Arrow.nullhomotopyStructure A).hom ((gammaFunctor A).map g) where
  toFun := (gamma A).mapNullhomotopy
  invFun d := ⟨d.1, d.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma gammaNullhomotopyEquiv_apply {B C : A} {g : B ⟶ C} (φ : (ofInitial A).hom g) :
    gammaNullhomotopyEquiv A g φ = (gamma A).mapNullhomotopy φ := rfl

@[simp]
lemma gammaNullhomotopyEquiv_symm_val {B C : A} {g : B ⟶ C}
    (d : (Arrow.nullhomotopyStructure A).hom ((gammaFunctor A).map g)) :
    ((gammaNullhomotopyEquiv A g).symm d).1 = d.1 := rfl

/-- For every morphism `g : B ⟶ C`, `(gamma A).mapNullhomotopy` is a bijection. -/
theorem gamma_mapNullhomotopy_bijective {B C : A} (g : B ⟶ C) :
    Function.Bijective (fun φ ↦ (gamma A).mapNullhomotopy (g := g) φ) :=
  (gammaNullhomotopyEquiv A g).bijective

end Gamma

/-! ## Reduced interchange condition and examples -/

section ReducedInterchange

universe w₁ w₂ w v₁ v₂ v u₁ u₂ u

/-- A structure of nullhomotopies `Θ` on a category `B` satisfies reduced interchange if for any
composable arrows `f : X ⟶ Y`, `g : Y ⟶ Z` and nullhomotopies `α : Θ.hom f`, `β : Θ.hom g`, one
has `Θ.whiskerRight α g = Θ.whiskerLeft f β`. -/
class IsReducedInterchange {B : Type u} [Category.{v} B]
    (Θ : NullhomotopyStructure.{w} B) : Prop where
  /-- Reduced interchange identity `α ∘ g = f ∘ β`. -/
  reduced_interchange {X Y Z : B} {f : X ⟶ Y} {g : Y ⟶ Z}
      (α : Θ.hom f) (β : Θ.hom g) : Θ.whiskerRight α g = Θ.whiskerLeft f β

lemma isReducedInterchange_iff {B : Type u} [Category.{v} B]
    (Θ : NullhomotopyStructure.{w} B) :
    IsReducedInterchange Θ ↔
      ∀ {X Y Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} (α : Θ.hom f) (β : Θ.hom g),
        Θ.whiskerRight α g = Θ.whiskerLeft f β :=
  ⟨fun h ↦ h.reduced_interchange, fun h ↦ ⟨h⟩⟩

lemma whiskerRight_eq_whiskerLeft {B : Type u} [Category.{v} B]
    (Θ : NullhomotopyStructure.{w} B) [IsReducedInterchange Θ]
    {X Y Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} (α : Θ.hom f) (β : Θ.hom g) :
    Θ.whiskerRight α g = Θ.whiskerLeft f β :=
  IsReducedInterchange.reduced_interchange α β

/-- Reduced interchange is invariant under isomorphisms in `NullhomotopyStructure B`. -/
theorem isReducedInterchange_iff_of_iso {B : Type u} [Category.{v} B]
    {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ') :
    IsReducedInterchange Θ ↔ IsReducedInterchange Θ' := by
  constructor
  · intro h
    refine ⟨fun α β ↦ ?_⟩
    have h' := h.reduced_interchange (e.inv.app _ α) (e.inv.app _ β)
    simpa [NullhomotopyStructure.Hom.map_whiskerRight,
      NullhomotopyStructure.Hom.map_whiskerLeft] using congrArg (e.hom.app _) h'
  · intro h
    refine ⟨fun α β ↦ ?_⟩
    have h' := h.reduced_interchange (e.hom.app _ α) (e.hom.app _ β)
    simpa [NullhomotopyStructure.Hom.map_whiskerRight,
      NullhomotopyStructure.Hom.map_whiskerLeft] using congrArg (e.inv.app _) h'

/-- Reduced interchange is invariant under opposite duality `Θ.op`. -/
theorem isReducedInterchange_op_iff {B : Type u} [Category.{v} B]
    (Θ : NullhomotopyStructure.{w} B) :
    IsReducedInterchange Θ.op ↔ IsReducedInterchange Θ := by
  refine ⟨fun h ↦ ⟨fun {_ _ _} {f g} α β ↦ ?_⟩, fun h ↦ ⟨fun {_ _ _} {f g} α β ↦ ?_⟩⟩
  · simpa [NullhomotopyStructure.op_whiskerLeft, NullhomotopyStructure.op_whiskerRight] using
      (h.reduced_interchange (f := g.op) (g := f.op) β α).symm
  · simpa [NullhomotopyStructure.op_whiskerLeft, NullhomotopyStructure.op_whiskerRight] using
      (h.reduced_interchange (f := g.unop) (g := f.unop) β α).symm

/-- Reduced interchange reflects backwards along any morphism `F : NullhomotopyFunctor Θ₁ Θ₂`
whose action `F.mapNullhomotopy` is injective on every morphism. -/
theorem IsReducedInterchange.of_nullhomotopyFunctor_injective
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    (F : NullhomotopyFunctor Θ₁ Θ₂)
    (hinj : ∀ ⦃X Y : A⦄ (h : X ⟶ Y),
      Function.Injective (fun φ : Θ₁.hom h ↦ F.mapNullhomotopy φ))
    [IsReducedInterchange Θ₂] : IsReducedInterchange Θ₁ := by
  refine ⟨fun {X Y Z} {f g} α β ↦ hinj (f ≫ g) ?_⟩
  dsimp only
  rw [F.map_whiskerRight, F.map_whiskerLeft,
    whiskerRight_eq_whiskerLeft Θ₂ (F.mapNullhomotopy α) (F.mapNullhomotopy β)]

/-- Reduced interchange holds in `(Arrow A, Arrow.nullhomotopyStructure A)`. -/
instance instIsReducedInterchangeArrow (A : Type u) [Category.{v} A] :
    IsReducedInterchange (Arrow.nullhomotopyStructure A) := by
  refine ⟨fun {x y z} {f g} α β ↦ Subtype.ext ?_⟩
  rw [Arrow.nullhomotopyStructure_whiskerRight_val, Arrow.nullhomotopyStructure_whiskerLeft_val]
  calc
    α.1 ≫ g.left = α.1 ≫ (y.hom ≫ β.1) := by rw [β.2.1]
    _ = (α.1 ≫ y.hom) ≫ β.1 := (Category.assoc α.1 y.hom β.1).symm
    _ = f.right ≫ β.1 := by rw [α.2.2]

/-- Reduced interchange holds in `(A, ofInitial A)`, deduced from reduced interchange in
`(Arrow A, Arrow.nullhomotopyStructure A)` via the nullhomotopy-bijective embedding `gamma A`. -/
instance instIsReducedInterchangeOfInitial (A : Type u) [Category.{v} A] [HasInitial A] :
    IsReducedInterchange (ofInitial A) :=
  IsReducedInterchange.of_nullhomotopyFunctor_injective (gamma A)
    (fun _ _ g ↦ (gamma_mapNullhomotopy_bijective A g).injective)

/-- Reduced interchange holds for `ofIsInitial hI` for any initial object witness `hI`. -/
instance instIsReducedInterchangeOfIsInitial {A : Type u} [Category.{v} A]
    {I : A} (hI : IsInitial I) : IsReducedInterchange (ofIsInitial hI) := by
  refine ⟨fun {X Y Z} {f g} α β ↦ Subtype.ext ?_⟩
  rw [ofIsInitial_whiskerRight_val, ofIsInitial_whiskerLeft_val]
  calc
    α.1 = α.1 ≫ 𝟙 I := (Category.comp_id α.1).symm
    _ = α.1 ≫ hI.to Y ≫ β.1 := by rw [hI.hom_ext (𝟙 I) (hI.to Y ≫ β.1)]
    _ = (α.1 ≫ hI.to Y) ≫ β.1 := (Category.assoc α.1 _ β.1).symm
    _ = f ≫ β.1 := by rw [α.2]

/-- Reduced interchange holds for the nullhomotopy structure induced by the unit of an idempotent
monad. -/
instance instIsReducedInterchangeOfPrecoradical {B : Type u} [Category.{v} B]
    (S : Monad B) [S.IsIdempotent] :
    IsReducedInterchange (NullhomotopyStructure.ofPrecoradical S.η) := by
  refine ⟨fun {X Y Z} {f g} α β ↦ Subtype.ext ?_⟩
  rw [NullhomotopyStructure.ofPrecoradical_whiskerRight_val,
    NullhomotopyStructure.ofPrecoradical_whiskerLeft_val]
  have hnat : S.η.app (S.obj X) ≫ S.map α.1 = α.1 ≫ S.η.app Y := by
    simpa using (S.η.naturality α.1).symm
  calc
    α.1 ≫ g = α.1 ≫ S.η.app Y ≫ β.1 := by rw [β.2]
    _ = (S.η.app (S.obj X) ≫ S.map α.1) ≫ β.1 := by rw [← Category.assoc, ← hnat]
    _ = (S.map (S.η.app X) ≫ S.map α.1) ≫ β.1 := by rw [S.η_app_obj_eq_map_η X]
    _ = S.map f ≫ β.1 := by rw [← S.toFunctor.map_comp, α.2]

/-- Reduced interchange holds for the nullhomotopy structure induced by the counit of an
idempotent comonad. -/
instance instIsReducedInterchangeOfPreradical {B : Type u} [Category.{v} B]
    (R : Comonad B) [R.IsIdempotent] :
    IsReducedInterchange (NullhomotopyStructure.ofPreradical R.ε) := by
  refine ⟨fun {X Y Z} {f g} α β ↦ Subtype.ext ?_⟩
  rw [NullhomotopyStructure.ofPreradical_whiskerRight_val,
    NullhomotopyStructure.ofPreradical_whiskerLeft_val]
  have hnat : R.map β.1 ≫ R.ε.app (R.obj Z) = R.ε.app Y ≫ β.1 := by
    simp
  calc
    α.1 ≫ R.map g = α.1 ≫ R.map (β.1 ≫ R.ε.app Z) := by rw [β.2]
    _ = α.1 ≫ R.map β.1 ≫ R.map (R.ε.app Z) := by rw [R.toFunctor.map_comp]
    _ = α.1 ≫ R.map β.1 ≫ R.ε.app (R.obj Z) := by rw [R.counit_app_obj_eq_map_counit_app Z]
    _ = (α.1 ≫ R.ε.app Y) ≫ β.1 := by rw [hnat, Category.assoc]
    _ = f ≫ β.1 := by rw [α.2]

end ReducedInterchange

/-! ## Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Inhabitation of `NullhomotopyCat` on nontrivial categories (`Type` with initial nullhomotopies
and `Arrow Type` with diagonal-filler nullhomotopies), witnessed by the full embedding `gamma`. -/
theorem exists_nontrivial_nullhomotopyFunctor_type :
    ∃ (C₁ C₂ : NullhomotopyCat.{0, 0, 1}) (F : C₁ ⟶ C₂),
      Nontrivial (C₁ : Type 1) ∧ Nontrivial (Arrow Type) ∧
        (NullhomotopyFunctor.toFunctor F).Full :=
  ⟨NullhomotopyCat.of (ofInitial Type),
    NullhomotopyCat.of (Arrow.nullhomotopyStructure Type), gamma Type,
    ⟨⟨PUnit, Bool, fun h ↦ by
      have hs : Subsingleton Bool := h ▸ (inferInstance : Subsingleton PUnit)
      exact Bool.false_ne_true (hs.elim false true)⟩⟩,
    ⟨⟨Arrow.mk (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit)),
      Arrow.mk (TypeCat.ofHom (id : Bool → Bool)), fun h ↦ by
        have hp : PUnit = Bool := congrArg (fun x : Arrow Type ↦ x.right) h
        have hs : Subsingleton Bool := hp ▸ (inferInstance : Subsingleton PUnit)
        exact Bool.false_ne_true (hs.elim false true)⟩⟩,
    instFullGammaFunctor Type⟩

/-- Sharpness witness for `IsReducedInterchange`: reduced interchange does not hold for an
arbitrary nullhomotopy structure. On `Type`, the non-idempotent precoradical `Bool × X` fails
reduced interchange. -/
theorem exists_not_isReducedInterchange_type :
    ∃ Θ : NullhomotopyStructure.{0} Type, ¬ IsReducedInterchange Θ := by
  let S : Type ⥤ Type :=
    { obj X := Bool × X
      map f := TypeCat.ofHom (fun p ↦ (p.1, f p.2)) }
  let η : 𝟭 Type ⟶ S :=
    { app X := TypeCat.ofHom (fun x ↦ (false, x)) }
  let Θ := NullhomotopyStructure.ofPrecoradical η
  refine ⟨Θ, fun h ↦ ?_⟩
  let α : Θ.hom (𝟙 Bool) :=
    ⟨TypeCat.ofHom (fun p : Bool × Bool ↦ if p.1 then true else p.2), by
      ext x; simp [η]⟩
  let β : Θ.hom (𝟙 Bool) :=
    ⟨TypeCat.ofHom (fun p : Bool × Bool ↦ if p.1 then false else p.2), by
      ext x; simp [η]⟩
  have heq := congrArg (fun ψ ↦ (ψ.1 : Bool × Bool → Bool) (true, true))
    (h.reduced_interchange α β)
  simp [Θ, α, β, S] at heq

end Witnesses

end Papers.arxiv_2310_00279
