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

public import Papers.arxiv_2310_00279.StrongColimitTransfer
public import PaperLib.CategoryTheory.SemiAbelian.InternalGroupoid
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Terminal Dual Construction, Reflexive Graphs, and Normalization

This module formalizes the first part of Section 5 of *Completion under strong homotopy cokernels*
(Enrico M. Vitale, `arXiv:2310.00279`) under standard Lean axioms:

- the terminal-object nullhomotopy structure `ofIsTerminal` / `ofTerminal` ($\Theta_*$), the full,
  faithful, nullhomotopy-bijective embedding `lambdaFunctor` / `lambda`
  ($\Lambda : (\mathcal{A}, \Theta_*) \to (\mathrm{Arr}(\mathcal{A}), \Theta_\Delta)$), reduced
  interchange for `ofTerminal` / `ofIsTerminal`, dual `Θ`-strong limits `IsStrongLimit` and strong
  terminal objects `IsStrongTerminal` characterized via opposite duality, opposite functoriality
  `NullhomotopyFunctor.op` / `NullhomotopyNatTrans.op`, the strict opposite equivalence
  `arrowOpEquiv` / `arrowOpNullhomotopy` between `(Arrow A, Θ_Δ)ᵒᵖ` and `(Arrow Aᵒᵖ, Θ_Δ)`, and
  the compatibility isomorphism `lambdaOpCompArrowOpIsoGamma`;
- the normalization functor `normalizationFunctor` ($\mathcal{K} : \mathrm{RG}(\mathcal{A}) \to
  \mathrm{Arr}(\mathcal{A})$), the induced nullhomotopy structure
  `reflGraphNullhomotopyStructure` on `InternalReflGraph A`, the nullhomotopy-bijective lift
  `normalization`, and reduced interchange for `reflGraphNullhomotopyStructure`;
- the pre-denormalization functors `gammaPrimeFunctor` ($\Gamma'$) and `lambdaPrimeFunctor`
  ($\Lambda'$) from `A` into `InternalReflGraph A`, together with their normalization comparisons
  `gammaPrimeCompNormalizationIso` and `lambdaPrimeCompNormalizationIso`.

## Main declarations

- `Papers.arxiv_2310_00279.ofIsTerminal`, `ofIsTerminalMk`, `ofTerminal`, `ofTerminalMk`,
  `ofIsTerminalOpIsoOfIsInitial`, `ofTerminalOpIsoOfInitial`
- `Papers.arxiv_2310_00279.lambdaFunctor`, `lambdaFunctorFullyFaithful`,
  `instFullLambdaFunctor`, `instFaithfulLambdaFunctor`, `lambda`, `lambdaNullhomotopyEquiv`,
  `lambda_mapNullhomotopy_bijective`, `instIsReducedInterchangeOfTerminal`,
  `instIsReducedInterchangeOfIsTerminal`
- `Papers.arxiv_2310_00279.IsStrongLimit`, `isStrongLimit_def`, `isStrongLimit_iff`,
  `isStrongLimit_iff_isStrongColimit_op`, `IsStrongLimit.of_iso`, `IsStrongLimit.of_isoCone`,
  `IsStrongTerminal`, `isStrongTerminal_def`, `isStrongTerminal_iff`,
  `isStrongTerminal_iff_isOrthogonal`, `isStrongTerminal_iff_isStrongInitial_op`
- `Papers.arxiv_2310_00279.arrowOpFunctor`, `arrowOpInvFunctor`, `arrowOpEquiv`,
  `arrowOpNullhomotopy`, `arrowOpInvNullhomotopy`, `arrowOpNullhomotopyEquiv`,
  `arrowOp_mapNullhomotopy_bijective`, `arrowOpNullhomotopy_comp_inv`,
  `arrowOpInvNullhomotopy_comp`, `NullhomotopyFunctor.op`, `NullhomotopyNatTrans.op`,
  `lambdaOpCompArrowOpIsoGamma`
- `Papers.arxiv_2310_00279.normalizationFunctor`, `reflGraphNullhomotopyStructure`,
  `reflGraphNullhomotopyMk`, `normalization`, `normalizationNullhomotopyEquiv`,
  `normalization_mapNullhomotopy_bijective`, `instIsReducedInterchangeReflGraph`
- `Papers.arxiv_2310_00279.gammaPrimeFunctor`, `lambdaPrimeFunctor`,
  `gammaPrimeCompNormalizationIso`, `lambdaPrimeCompNormalizationIso`

## Source correspondence

Corresponds to `main.tex` (`\label{SecDenorm}`, `arXiv:2310.00279`):
- `\label{TextDual}` -> `ofIsTerminal`, `ofTerminal`, `lambdaFunctor`, `lambda`, `IsStrongLimit`,
  `IsStrongTerminal`, `arrowOpEquiv`, `arrowOpNullhomotopy`, `NullhomotopyFunctor.op`,
  `NullhomotopyNatTrans.op`, `lambdaOpCompArrowOpIsoGamma`
- `\label{TextReflGr}` -> `normalizationFunctor`, `reflGraphNullhomotopyStructure`,
  `normalization`, `normalizationNullhomotopyEquiv`, `normalization_mapNullhomotopy_bijective`,
  `instIsReducedInterchangeReflGraph`
- `\label{TextPreDen}` -> `gammaPrimeFunctor`, `lambdaPrimeFunctor`,
  `gammaPrimeCompNormalizationIso`, `lambdaPrimeCompNormalizationIso`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00279

open CategoryTheory CategoryTheory.Limits ZeroObject PaperLib.CategoryTheory

/-! ## Terminal-object nullhomotopy structure and the `Λ` embedding -/

section Terminal
universe v u
variable {A : Type u} [Category.{v} A]

/-- The nullhomotopy structure associated to a terminal object witness `hT : IsTerminal T`:
nullhomotopies on `g : B ⟶ C` are morphisms `φ : T ⟶ C` satisfying `hT.from B ≫ φ = g`, with
two-sided whiskering sending `φ` to `φ ≫ h`. -/
@[expose, implicit_reducible]
def ofIsTerminal {T : A} (hT : IsTerminal T) : NullhomotopyStructure.{v} A where
  hom {B C} g := { φ : T ⟶ C // hT.from B ≫ φ = g }
  whisker {W B _ _} {_} f φ h :=
    ⟨φ.1 ≫ h, by
      rw [← Category.assoc, hT.hom_ext (hT.from W) (f ≫ hT.from B), Category.assoc,
        Category.assoc, ← Category.assoc (hT.from B) φ.1 h, φ.2]⟩
  whisker_id φ := (Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).2 (Category.comp_id φ.1)
  whisker_comp _ _ φ h h' :=
    (Subtype.heq_iff_coe_eq (fun _ ↦ by simp only [Category.assoc])).2
      (Category.assoc φ.1 h h').symm

/-- Construct a nullhomotopy in `ofIsTerminal hT` from `φ : T ⟶ C` with `hT.from B ≫ φ = g`. -/
def ofIsTerminalMk {T : A} (hT : IsTerminal T) {B C : A} {g : B ⟶ C} (φ : T ⟶ C)
    (hφ : hT.from B ≫ φ = g) : (ofIsTerminal hT).hom g := ⟨φ, hφ⟩

@[simp] lemma ofIsTerminalMk_val {T : A} (hT : IsTerminal T) {B C : A} {g : B ⟶ C} (φ : T ⟶ C)
    (hφ : hT.from B ≫ φ = g) : (ofIsTerminalMk hT φ hφ).1 = φ := by rfl
@[reassoc (attr := simp)] lemma ofIsTerminal_hom_eq {T : A} (hT : IsTerminal T) {B C : A}
    {g : B ⟶ C} (φ : (ofIsTerminal hT).hom g) : hT.from B ≫ φ.1 = g := φ.2
@[ext] lemma ofIsTerminal_hom_ext {T : A} (hT : IsTerminal T) {B C : A} {g : B ⟶ C}
    {φ ψ : (ofIsTerminal hT).hom g} (h : φ.1 = ψ.1) : φ = ψ := Subtype.ext h
@[simp] lemma ofIsTerminal_congr_val {T : A} (hT : IsTerminal T) {B C : A} {g₁ g₂ : B ⟶ C}
    (e : g₁ = g₂) (φ : (ofIsTerminal hT).hom g₁) : ((ofIsTerminal hT).congr e φ).1 = φ.1 := by
  subst e; rfl
@[simp] lemma ofIsTerminal_whisker_val {T : A} (hT : IsTerminal T) {W B C D : A} {g : B ⟶ C}
    (f : W ⟶ B) (φ : (ofIsTerminal hT).hom g) (h : C ⟶ D) :
    ((ofIsTerminal hT).whisker f φ h).1 = φ.1 ≫ h := rfl
@[simp] lemma ofIsTerminal_whiskerLeft_val {T : A} (hT : IsTerminal T) {W B C : A} {g : B ⟶ C}
    (f : W ⟶ B) (φ : (ofIsTerminal hT).hom g) : ((ofIsTerminal hT).whiskerLeft f φ).1 = φ.1 := by
  simp [NullhomotopyStructure.whiskerLeft_def]
@[simp] lemma ofIsTerminal_whiskerRight_val {T : A} (hT : IsTerminal T) {B C D : A} {g : B ⟶ C}
    (φ : (ofIsTerminal hT).hom g) (h : C ⟶ D) :
    ((ofIsTerminal hT).whiskerRight φ h).1 = φ.1 ≫ h := by
  simp [NullhomotopyStructure.whiskerRight_def]

/-- Opposite duality identification `(ofIsTerminal hT).op ≅ ofIsInitial hT.op`. -/
def ofIsTerminalOpIsoOfIsInitial {T : A} (hT : IsTerminal T) :
    (ofIsTerminal hT).op ≅ ofIsInitial hT.op where
  hom :=
    { app {X Y} g φ :=
        ⟨φ.1.op, by
          have hto : hT.op.to Y = (hT.from Y.unop).op := hT.op.hom_ext _ _
          rw [hto]
          exact Quiver.Hom.unop_inj (by simp [φ.2])⟩
      map_whisker f φ h := Subtype.ext (by
        dsimp only
        rw [NullhomotopyStructure.whisker_eq_whiskerLeft_whiskerRight,
          NullhomotopyStructure.op_whiskerLeft, NullhomotopyStructure.op_whiskerRight,
          ofIsTerminal_whiskerRight_val, ofIsTerminal_whiskerLeft_val, ofIsInitial_whisker_val]
        rfl) }
  inv :=
    { app {X Y} g ψ :=
        ⟨ψ.1.unop, by
          have hto : (hT.op.to Y).unop = hT.from Y.unop := hT.hom_ext _ _
          rw [← hto]
          exact congrArg Quiver.Hom.unop ψ.2⟩
      map_whisker f ψ h := Subtype.ext (by
        dsimp only
        rw [ofIsInitial_whisker_val, NullhomotopyStructure.whisker_eq_whiskerLeft_whiskerRight,
          NullhomotopyStructure.op_whiskerLeft, NullhomotopyStructure.op_whiskerRight,
          ofIsTerminal_whiskerRight_val, ofIsTerminal_whiskerLeft_val]
        rfl) }
  hom_inv_id := by ext _ _ _ φ; rfl
  inv_hom_id := by ext _ _ _ ψ; rfl

@[simp] lemma ofIsTerminalOpIsoOfIsInitial_hom_app_val {T : A} (hT : IsTerminal T) {X Y : Aᵒᵖ}
    (g : X ⟶ Y) (φ : (ofIsTerminal hT).op.hom g) :
    ((ofIsTerminalOpIsoOfIsInitial hT).hom.app g φ).1 = φ.1.op := by rfl
@[simp] lemma ofIsTerminalOpIsoOfIsInitial_inv_app_val {T : A} (hT : IsTerminal T) {X Y : Aᵒᵖ}
    (g : X ⟶ Y) (ψ : (ofIsInitial hT.op).hom g) :
    ((ofIsTerminalOpIsoOfIsInitial hT).inv.app g ψ).1 = ψ.1.unop := by rfl

/-- The terminal-object nullhomotopy structure on a category `A` equipped with `[HasTerminal A]`. -/
@[expose, implicit_reducible]
noncomputable def ofTerminal (A : Type u) [Category.{v} A] [HasTerminal A] :
    NullhomotopyStructure.{v} A := ofIsTerminal terminalIsTerminal

lemma ofTerminal_def (A : Type u) [Category.{v} A] [HasTerminal A] :
    ofTerminal A = ofIsTerminal terminalIsTerminal := rfl

/-- Construct a nullhomotopy in `ofTerminal A` from `φ : ⊤_ A ⟶ C` with
`terminal.from B ≫ φ = g`. -/
noncomputable def ofTerminalMk [HasTerminal A] {B C : A} {g : B ⟶ C} (φ : ⊤_ A ⟶ C)
    (hφ : terminal.from B ≫ φ = g) : (ofTerminal A).hom g := ⟨φ, hφ⟩

@[simp] lemma ofTerminalMk_val [HasTerminal A] {B C : A} {g : B ⟶ C} (φ : ⊤_ A ⟶ C)
    (hφ : terminal.from B ≫ φ = g) : (ofTerminalMk φ hφ).1 = φ := by rfl
@[reassoc (attr := simp)] lemma ofTerminal_hom_eq [HasTerminal A] {B C : A} {g : B ⟶ C}
    (φ : (ofTerminal A).hom g) : terminal.from B ≫ φ.1 = g := φ.2
@[ext] lemma ofTerminal_hom_ext [HasTerminal A] {B C : A} {g : B ⟶ C}
    {φ ψ : (ofTerminal A).hom g} (h : φ.1 = ψ.1) : φ = ψ := Subtype.ext h
@[simp] lemma ofTerminal_congr_val [HasTerminal A] {B C : A} {g₁ g₂ : B ⟶ C} (e : g₁ = g₂)
    (φ : (ofTerminal A).hom g₁) : ((ofTerminal A).congr e φ).1 = φ.1 := by subst e; rfl
@[simp] lemma ofTerminal_whisker_val [HasTerminal A] {W B C D : A} {g : B ⟶ C}
    (f : W ⟶ B) (φ : (ofTerminal A).hom g) (h : C ⟶ D) :
    ((ofTerminal A).whisker f φ h).1 = φ.1 ≫ h := rfl
@[simp] lemma ofTerminal_whiskerLeft_val [HasTerminal A] {W B C : A} {g : B ⟶ C}
    (f : W ⟶ B) (φ : (ofTerminal A).hom g) : ((ofTerminal A).whiskerLeft f φ).1 = φ.1 :=
  ofIsTerminal_whiskerLeft_val terminalIsTerminal f φ
@[simp] lemma ofTerminal_whiskerRight_val [HasTerminal A] {B C D : A} {g : B ⟶ C}
    (φ : (ofTerminal A).hom g) (h : C ⟶ D) : ((ofTerminal A).whiskerRight φ h).1 = φ.1 ≫ h :=
  ofIsTerminal_whiskerRight_val terminalIsTerminal φ h

/-- Opposite duality identification `(ofTerminal A).op ≅ ofInitial Aᵒᵖ`. -/
noncomputable def ofTerminalOpIsoOfInitial (A : Type u) [Category.{v} A] [HasTerminal A] :
    (ofTerminal A).op ≅ ofInitial Aᵒᵖ :=
  let e : Opposite.op (⊤_ A) ≅ ⊥_ Aᵒᵖ := terminalIsTerminal.op.uniqueUpToIso initialIsInitial
  ofIsTerminalOpIsoOfIsInitial terminalIsTerminal ≪≫
    { hom :=
        { app {_ Y} _ φ :=
            ⟨φ.1 ≫ e.hom, by
              rw [Category.assoc,
                terminalIsTerminal.op.hom_ext (e.hom ≫ initialIsInitial.to Y)
                  (terminalIsTerminal.op.to Y)]
              exact φ.2⟩
          map_whisker _ _ _ := Subtype.ext (Category.assoc _ _ _) }
      inv :=
        { app {_ Y} _ ψ :=
            ⟨ψ.1 ≫ e.inv, by
              rw [Category.assoc,
                initialIsInitial.hom_ext (e.inv ≫ terminalIsTerminal.op.to Y)
                  (initialIsInitial.to Y)]
              exact ψ.2⟩
          map_whisker _ _ _ := Subtype.ext (Category.assoc _ _ _) }
      hom_inv_id := by
        ext _ _ _ φ
        apply congrArg Quiver.Hom.unop
        change (φ.1 ≫ e.hom) ≫ e.inv = φ.1
        rw [Category.assoc, e.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        ext _ _ _ ψ
        apply congrArg Quiver.Hom.unop
        change (ψ.1 ≫ e.inv) ≫ e.hom = ψ.1
        rw [Category.assoc, e.inv_hom_id, Category.comp_id] }

variable (A)

/-- The functor `A ⥤ Arrow A` sending an object `X` to the unique morphism `X ⟶ ⊤_ A` and a
morphism `g : B ⟶ C` to the commutative square `(g, 𝟙 (⊤_ A))`. -/
@[expose]
noncomputable def lambdaFunctor [HasTerminal A] : A ⥤ Arrow A where
  obj X := Arrow.mk (terminal.from X)
  map {_ _} g := Arrow.homMk g (𝟙 (⊤_ A)) (terminal.hom_ext _ _)
  map_id _ := by apply Arrow.hom_ext <;> simp
  map_comp _ _ := by apply Arrow.hom_ext <;> simp

@[simp] lemma lambdaFunctor_obj_left [HasTerminal A] (X : A) :
    ((lambdaFunctor A).obj X).left = X := rfl
@[simp] lemma lambdaFunctor_obj_right [HasTerminal A] (X : A) :
    ((lambdaFunctor A).obj X).right = ⊤_ A := rfl
@[simp] lemma lambdaFunctor_obj_hom [HasTerminal A] (X : A) :
    ((lambdaFunctor A).obj X).hom = terminal.from X := rfl
@[simp] lemma lambdaFunctor_map_left [HasTerminal A] {B C : A} (g : B ⟶ C) :
    ((lambdaFunctor A).map g).left = g := rfl
@[simp] lemma lambdaFunctor_map_right [HasTerminal A] {B C : A} (g : B ⟶ C) :
    ((lambdaFunctor A).map g).right = 𝟙 (⊤_ A) := rfl

/-- `lambdaFunctor A` is fully faithful. -/
noncomputable def lambdaFunctorFullyFaithful [HasTerminal A] : (lambdaFunctor A).FullyFaithful where
  preimage sq := sq.left
  map_preimage {_ _} _ := by
    apply Arrow.hom_ext
    · rfl
    · exact terminal.hom_ext _ _
  preimage_map _ := rfl

/-- `lambdaFunctor A` is a full functor. -/
noncomputable instance instFullLambdaFunctor [HasTerminal A] : (lambdaFunctor A).Full :=
  (lambdaFunctorFullyFaithful A).full

/-- `lambdaFunctor A` is a faithful functor. -/
noncomputable instance instFaithfulLambdaFunctor [HasTerminal A] : (lambdaFunctor A).Faithful :=
  (lambdaFunctorFullyFaithful A).faithful

/-- The morphism of categories with nullhomotopies
`(A, ofTerminal A) → (Arrow A, Arrow.nullhomotopyStructure A)`. -/
@[expose, simps]
noncomputable def lambda [HasTerminal A] :
    NullhomotopyFunctor (ofTerminal A) (Arrow.nullhomotopyStructure A) where
  toFunctor := lambdaFunctor A
  mapNullhomotopy {_ _ _} φ := ⟨φ.1, ⟨φ.2, terminal.hom_ext _ _⟩⟩
  map_whisker _ _ _ := by
    apply Subtype.ext
    dsimp only
    rw [ofTerminal_whisker_val, Arrow.nullhomotopyStructure_congr_val,
      Arrow.nullhomotopyStructure_whisker_val]
    simp

/-- Equivalence witnessing that `(lambda A).mapNullhomotopy` is bijective on every arrow. -/
noncomputable def lambdaNullhomotopyEquiv [HasTerminal A] {B C : A} (g : B ⟶ C) :
    (ofTerminal A).hom g ≃
      (Arrow.nullhomotopyStructure A).hom ((lambdaFunctor A).map g) where
  toFun := (lambda A).mapNullhomotopy
  invFun d := ⟨d.1, d.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma lambdaNullhomotopyEquiv_apply [HasTerminal A] {B C : A} {g : B ⟶ C}
    (φ : (ofTerminal A).hom g) :
    lambdaNullhomotopyEquiv A g φ = (lambda A).mapNullhomotopy φ := by rfl
@[simp] lemma lambdaNullhomotopyEquiv_symm_val [HasTerminal A] {B C : A} {g : B ⟶ C}
    (d : (Arrow.nullhomotopyStructure A).hom ((lambdaFunctor A).map g)) :
    ((lambdaNullhomotopyEquiv A g).symm d).1 = d.1 := by rfl

/-- For every morphism `g : B ⟶ C`, `(lambda A).mapNullhomotopy` is a bijection. -/
theorem lambda_mapNullhomotopy_bijective [HasTerminal A] {B C : A} (g : B ⟶ C) :
    Function.Bijective (fun φ ↦ (lambda A).mapNullhomotopy (g := g) φ) :=
  (lambdaNullhomotopyEquiv A g).bijective

/-- Reduced interchange holds in `(A, ofTerminal A)`, deduced from reduced interchange in
`(Arrow A, Arrow.nullhomotopyStructure A)` via the nullhomotopy-bijective embedding `lambda A`. -/
instance instIsReducedInterchangeOfTerminal [HasTerminal A] :
    IsReducedInterchange (ofTerminal A) :=
  IsReducedInterchange.of_nullhomotopyFunctor_injective (lambda A)
    (fun _ _ g ↦ (lambda_mapNullhomotopy_bijective A g).injective)

/-- Reduced interchange holds for `ofIsTerminal hT` for any terminal object witness `hT`. -/
instance instIsReducedInterchangeOfIsTerminal {A : Type u} [Category.{v} A]
    {T : A} (hT : IsTerminal T) : IsReducedInterchange (ofIsTerminal hT) := by
  refine ⟨fun {X Y Z} {f g} α β ↦ Subtype.ext ?_⟩
  rw [ofIsTerminal_whiskerRight_val, ofIsTerminal_whiskerLeft_val]
  calc
    α.1 ≫ g = α.1 ≫ hT.from Y ≫ β.1 := by rw [β.2]
    _ = (α.1 ≫ hT.from Y) ≫ β.1 := (Category.assoc α.1 _ β.1).symm
    _ = 𝟙 T ≫ β.1 := by rw [hT.hom_ext (α.1 ≫ hT.from Y) (𝟙 T)]
    _ = β.1 := Category.id_comp β.1

end Terminal

/-! ## Dual `Θ`-strong limits and `Θ`-strong terminal objects -/

section StrongLimit
universe w' w wθ v₁ u₁
variable {B : Type u₁} [Category.{v₁} B] (Θ : NullhomotopyStructure.{wθ} B)

/-- A cone `c : Cone F` is `Θ`-strong if it is a limit cone and every natural nullhomotopy
`τ : (Functor.const D).obj X ⟹ F` lifts along `c.π` to a unique nullhomotopy on the mediating
morphism `X ⟶ c.pt`. -/
def IsStrongLimit {D : Type w} [Category.{w'} D] {F : D ⥤ B} (c : Cone F) : Prop :=
  Nonempty (IsLimit c) ∧
    ∀ (X : B) (τ : NaturalNullhomotopy Θ ((Functor.const D).obj X) F) (t : X ⟶ c.pt),
      (∀ d : D, t ≫ c.π.app d = τ.toNatTrans.app d) →
        ∃! ψ : Θ.hom t, ∀ d : D, HEq (Θ.whiskerRight ψ (c.π.app d)) (τ.hom d)

lemma isStrongLimit_def {D : Type w} [Category.{w'} D] {F : D ⥤ B} (c : Cone F) :
    IsStrongLimit Θ c =
      (Nonempty (IsLimit c) ∧
        ∀ (X : B) (τ : NaturalNullhomotopy Θ ((Functor.const D).obj X) F) (t : X ⟶ c.pt),
          (∀ d : D, t ≫ c.π.app d = τ.toNatTrans.app d) →
            ∃! ψ : Θ.hom t, ∀ d : D, HEq (Θ.whiskerRight ψ (c.π.app d)) (τ.hom d)) := by rfl

lemma isStrongLimit_iff {D : Type w} [Category.{w'} D] {F : D ⥤ B} (c : Cone F) :
    IsStrongLimit Θ c ↔
      Nonempty (IsLimit c) ∧
        ∀ (X : B) (τ : NaturalNullhomotopy Θ ((Functor.const D).obj X) F) (t : X ⟶ c.pt),
          (∀ d : D, t ≫ c.π.app d = τ.toNatTrans.app d) →
            ∃! ψ : Θ.hom t, ∀ d : D, HEq (Θ.whiskerRight ψ (c.π.app d)) (τ.hom d) := by
  exact Iff.rfl

private def natNullConeToOp {D : Type w} [Category.{w'} D] {F : D ⥤ B} {X : B}
    (τ : NaturalNullhomotopy Θ ((Functor.const D).obj X) F) :
    NaturalNullhomotopy Θ.op F.op ((Functor.const Dᵒᵖ).obj (Opposite.op X)) where
  toNatTrans :=
    { app d := (τ.toNatTrans.app d.unop).op
      naturality {_ _} g :=
        Quiver.Hom.unop_inj (by simpa using (τ.toNatTrans.naturality g.unop).symm) }
  hom d := τ.hom d.unop
  naturality_hom {_ _} g := by
    apply eq_of_heq
    rw [NullhomotopyStructure.op_whiskerRight, NullhomotopyStructure.op_congr,
      NullhomotopyStructure.op_whiskerLeft]
    exact (τ.heq_naturality g.unop).symm.trans (heq_congr_eq _ _).symm

private def natNullOpToCone {D : Type w} [Category.{w'} D] {F : D ⥤ B} {Y : Bᵒᵖ}
    (τ : NaturalNullhomotopy Θ.op F.op ((Functor.const Dᵒᵖ).obj Y)) :
    NaturalNullhomotopy Θ ((Functor.const D).obj Y.unop) F where
  toNatTrans :=
    { app d := (τ.toNatTrans.app (Opposite.op d)).unop
      naturality {_ _} g :=
        Quiver.Hom.op_inj (by simpa using (τ.toNatTrans.naturality g.op).symm) }
  hom d := τ.hom (Opposite.op d)
  naturality_hom {_ _} g := by
    apply eq_of_heq
    have hnat := τ.heq_naturality g.op
    rw [NullhomotopyStructure.op_whiskerRight, NullhomotopyStructure.op_whiskerLeft] at hnat
    exact hnat.symm.trans (heq_congr_eq _ _).symm

/-- Opposite duality between `Θ`-strong limits in `B` and `Θ.op`-strong colimits in `Bᵒᵖ`. -/
theorem isStrongLimit_iff_isStrongColimit_op {D : Type w} [Category.{w'} D] {F : D ⥤ B}
    (c : Cone F) : IsStrongLimit Θ c ↔ IsStrongColimit Θ.op c.op := by
  constructor
  · intro ⟨hlim, hstrong⟩
    refine ⟨isLimitEquivIsColimitOp.nonempty_congr.1 hlim, fun Y τ t ht ↦ ?_⟩
    have ht' : ∀ d : D, t.unop ≫ c.π.app d = (natNullOpToCone Θ τ).toNatTrans.app d :=
      fun d ↦ congrArg Quiver.Hom.unop (ht (Opposite.op d))
    obtain ⟨ψ, hψ, huniq⟩ := hstrong Y.unop (natNullOpToCone Θ τ) t.unop ht'
    refine ⟨ψ, fun d ↦ ?_, fun ψ' hψ' ↦ huniq ψ' fun d ↦ ?_⟩
    · cases d with
      | op d =>
        simpa [NullhomotopyStructure.op_whiskerLeft, natNullOpToCone] using hψ d
    · simpa [NullhomotopyStructure.op_whiskerLeft, natNullOpToCone] using hψ' (Opposite.op d)
  · intro ⟨hcolim, hstrong⟩
    refine ⟨isLimitEquivIsColimitOp.nonempty_congr.2 hcolim, fun X τ t ht ↦ ?_⟩
    have ht' : ∀ d : Dᵒᵖ, c.op.ι.app d ≫ t.op = (natNullConeToOp Θ τ).toNatTrans.app d :=
      fun d ↦ congrArg Quiver.Hom.op (ht d.unop)
    obtain ⟨ψ, hψ, huniq⟩ := hstrong (Opposite.op X) (natNullConeToOp Θ τ) t.op ht'
    refine ⟨ψ, fun d ↦ ?_, fun ψ' hψ' ↦ huniq ψ' fun d ↦ ?_⟩
    · simpa [NullhomotopyStructure.op_whiskerLeft, natNullConeToOp] using hψ (Opposite.op d)
    · cases d with
      | op d =>
        simpa [NullhomotopyStructure.op_whiskerLeft, natNullConeToOp] using hψ' d

/-- Transport `IsStrongLimit` along an isomorphism `Θ ≅ Θ'` of nullhomotopy structures. -/
theorem IsStrongLimit.of_iso {Θ Θ' : NullhomotopyStructure.{wθ} B} (e : Θ ≅ Θ')
    {D : Type w} [Category.{w'} D] {F : D ⥤ B} {c : Cone F} (hs : IsStrongLimit Θ c) :
    IsStrongLimit Θ' c :=
  (isStrongLimit_iff_isStrongColimit_op Θ' c).2
    (IsStrongColimit.of_iso (NullhomotopyStructure.opIso e)
      ((isStrongLimit_iff_isStrongColimit_op Θ c).1 hs))

/-- Invariance of `IsStrongLimit` under cone isomorphisms `c₁ ≅ c₂`. -/
theorem IsStrongLimit.of_isoCone {Θ : NullhomotopyStructure.{wθ} B}
    {D : Type w} [Category.{w'} D] {F : D ⥤ B} {c₁ c₂ : Cone F}
    (e : c₁ ≅ c₂) (hs : IsStrongLimit Θ c₁) : IsStrongLimit Θ c₂ := by
  let eOp : c₁.op ≅ c₂.op :=
    Cocone.ext
      { hom := e.inv.hom.op
        inv := e.hom.hom.op
        hom_inv_id := Quiver.Hom.unop_inj (congrArg ConeMorphism.hom e.hom_inv_id)
        inv_hom_id := Quiver.Hom.unop_inj (congrArg ConeMorphism.hom e.inv_hom_id) }
      (fun d ↦ Quiver.Hom.unop_inj (by simp))
  exact (isStrongLimit_iff_isStrongColimit_op Θ c₂).2
    (IsStrongColimit.of_isoCocone eOp ((isStrongLimit_iff_isStrongColimit_op Θ c₁).1 hs))

/-- A terminal object witness `hT : IsTerminal T` is `Θ`-strong if every unique arrow
`hT.from X : X ⟶ T` admits a unique nullhomotopy. -/
def IsStrongTerminal {T : B} (hT : IsTerminal T) : Prop :=
  ∀ X : B, Nonempty (Θ.hom (hT.from X)) ∧ Subsingleton (Θ.hom (hT.from X))

lemma isStrongTerminal_def {T : B} (hT : IsTerminal T) :
    IsStrongTerminal Θ hT =
      (∀ X : B, Nonempty (Θ.hom (hT.from X)) ∧ Subsingleton (Θ.hom (hT.from X))) := by rfl

lemma isStrongTerminal_iff {T : B} (hT : IsTerminal T) :
    IsStrongTerminal Θ hT ↔
      ∀ X : B, Nonempty (Θ.hom (hT.from X)) ∧ Subsingleton (Θ.hom (hT.from X)) := by
  exact Iff.rfl

/-- `IsStrongTerminal Θ hT` is equivalent to every object `X` being `Θ`-orthogonal to `T`. -/
theorem isStrongTerminal_iff_isOrthogonal {T : B} (hT : IsTerminal T) :
    IsStrongTerminal Θ hT ↔ ∀ X : B, Θ.IsOrthogonal X T :=
  ⟨fun hs X h ↦ hT.hom_ext h (hT.from X) ▸ hs X, fun hO X ↦ hO X (hT.from X)⟩

/-- Opposite duality between `Θ`-strong terminal objects in `B` and `Θ.op`-strong initial objects
in `Bᵒᵖ`. -/
theorem isStrongTerminal_iff_isStrongInitial_op {T : B} (hT : IsTerminal T) :
    IsStrongTerminal Θ hT ↔ IsStrongInitial Θ.op hT.op := by
  rw [isStrongTerminal_iff_isOrthogonal, isStrongInitial_iff_isOrthogonal]
  constructor
  · intro h X
    exact (NullhomotopyStructure.isOrthogonal_op_iff Θ (Opposite.op T) X).2 (h X.unop)
  · intro h X
    exact (NullhomotopyStructure.isOrthogonal_op_iff Θ (Opposite.op T) (Opposite.op X)).1
      (h (Opposite.op X))

end StrongLimit

/-! ## Opposite functoriality and the strict equivalence `(Arrow A)ᵒᵖ ≌ Arrow Aᵒᵖ` -/

section OppositeEquivalence
universe w₁ w₂ v₁ v₂ v u₁ u₂ u

/-- Opposite functor `NullhomotopyFunctor Θ₁.op Θ₂.op` induced by
`M : NullhomotopyFunctor Θ₁ Θ₂`. -/
@[expose, simps]
def NullhomotopyFunctor.op {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    (M : NullhomotopyFunctor Θ₁ Θ₂) : NullhomotopyFunctor Θ₁.op Θ₂.op where
  toFunctor := M.toFunctor.op
  mapNullhomotopy {_ _ g} φ := M.mapNullhomotopy (g := g.unop) φ
  map_whisker {W X Y Z} {g} f φ h := by
    apply eq_of_heq
    have h1 :
        HEq (M.mapNullhomotopy (g := (f ≫ g ≫ h).unop) (Θ₁.op.whisker f φ h))
          (M.mapNullhomotopy (Θ₁.whisker h.unop (φ : Θ₁.hom g.unop) f.unop)) := by
      change HEq (M.mapNullhomotopy (Θ₁.congr _ (Θ₁.whisker h.unop φ f.unop))) _
      rw [M.map_congr]
      exact heq_congr_eq _ _
    have h2 :
        HEq (M.mapNullhomotopy (Θ₁.whisker h.unop (φ : Θ₁.hom g.unop) f.unop))
          (Θ₂.whisker (M.toFunctor.map h.unop) (M.mapNullhomotopy φ) (M.toFunctor.map f.unop)) := by
      rw [M.map_whisker]
      exact heq_congr_eq _ _
    have h3 :
        HEq (Θ₂.op.whisker (M.toFunctor.op.map f) (M.mapNullhomotopy (g := g.unop) φ)
              (M.toFunctor.op.map h))
          (Θ₂.whisker (M.toFunctor.map h.unop) (M.mapNullhomotopy φ) (M.toFunctor.map f.unop)) := by
      change HEq (Θ₂.congr _ (Θ₂.whisker (M.toFunctor.map h.unop) (M.mapNullhomotopy φ)
        (M.toFunctor.map f.unop))) _
      exact heq_congr_eq _ _
    exact h1.trans (h2.trans (h3.symm.trans (heq_congr_eq _ _).symm))

/-- Opposite 2-morphism `G.op ⟶ F.op` induced by a 2-morphism `α : F ⟶ G` of categories with
nullhomotopies. -/
@[expose, simps]
def NullhomotopyNatTrans.op {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    {F G : NullhomotopyFunctor Θ₁ Θ₂} (α : NullhomotopyNatTrans F G) :
    NullhomotopyNatTrans G.op F.op where
  toNatTrans := NatTrans.op α.toNatTrans
  naturality_nullhomotopy {X Y g} φ := by
    rw [NullhomotopyStructure.op_whiskerLeft, NullhomotopyStructure.op_congr,
      NullhomotopyStructure.op_whiskerRight]
    exact α.whiskerRight_eq_whiskerLeft (g := g.unop) φ

variable (A : Type u) [Category.{v} A]

/-- Functor `(Arrow A)ᵒᵖ ⥤ Arrow Aᵒᵖ` sending `op (a : X ⟶ Y)` to `a.op : op Y ⟶ op X`. -/
@[expose]
def arrowOpFunctor : (Arrow A)ᵒᵖ ⥤ Arrow Aᵒᵖ where
  obj a := Arrow.mk a.unop.hom.op
  map {_ _} sq := Arrow.homMk sq.unop.right.op sq.unop.left.op (Quiver.Hom.unop_inj (by simp))
  map_id _ := by apply Arrow.hom_ext <;> rfl
  map_comp _ _ := by apply Arrow.hom_ext <;> rfl

@[simp] lemma arrowOpFunctor_obj_left (a : (Arrow A)ᵒᵖ) :
    ((arrowOpFunctor A).obj a).left = Opposite.op a.unop.right := rfl
@[simp] lemma arrowOpFunctor_obj_right (a : (Arrow A)ᵒᵖ) :
    ((arrowOpFunctor A).obj a).right = Opposite.op a.unop.left := rfl
@[simp] lemma arrowOpFunctor_obj_hom (a : (Arrow A)ᵒᵖ) :
    ((arrowOpFunctor A).obj a).hom = a.unop.hom.op := rfl
@[simp] lemma arrowOpFunctor_map_left {a b : (Arrow A)ᵒᵖ} (sq : a ⟶ b) :
    ((arrowOpFunctor A).map sq).left = sq.unop.right.op := rfl
@[simp] lemma arrowOpFunctor_map_right {a b : (Arrow A)ᵒᵖ} (sq : a ⟶ b) :
    ((arrowOpFunctor A).map sq).right = sq.unop.left.op := rfl

/-- Inverse functor `Arrow Aᵒᵖ ⥤ (Arrow A)ᵒᵖ` sending `a : X ⟶ Y` in `Aᵒᵖ` to
`op (Arrow.mk a.hom.unop)`. -/
@[expose]
def arrowOpInvFunctor : Arrow Aᵒᵖ ⥤ (Arrow A)ᵒᵖ where
  obj a := Opposite.op (Arrow.mk a.hom.unop)
  map {_ _} sq := (Arrow.homMk sq.right.unop sq.left.unop (Quiver.Hom.op_inj (by simp))).op
  map_id _ := Quiver.Hom.unop_inj (by apply Arrow.hom_ext <;> rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (by apply Arrow.hom_ext <;> rfl)

@[simp] lemma arrowOpInvFunctor_obj_unop_left (a : Arrow Aᵒᵖ) :
    ((arrowOpInvFunctor A).obj a).unop.left = a.right.unop := rfl
@[simp] lemma arrowOpInvFunctor_obj_unop_right (a : Arrow Aᵒᵖ) :
    ((arrowOpInvFunctor A).obj a).unop.right = a.left.unop := rfl
@[simp] lemma arrowOpInvFunctor_obj_unop_hom (a : Arrow Aᵒᵖ) :
    ((arrowOpInvFunctor A).obj a).unop.hom = a.hom.unop := rfl
@[simp] lemma arrowOpInvFunctor_map_unop_left {a b : Arrow Aᵒᵖ} (sq : a ⟶ b) :
    ((arrowOpInvFunctor A).map sq).unop.left = sq.right.unop := rfl
@[simp] lemma arrowOpInvFunctor_map_unop_right {a b : Arrow Aᵒᵖ} (sq : a ⟶ b) :
    ((arrowOpInvFunctor A).map sq).unop.right = sq.left.unop := rfl

/-- The canonical equivalence of categories `(Arrow A)ᵒᵖ ≌ Arrow Aᵒᵖ`. -/
def arrowOpEquiv : (Arrow A)ᵒᵖ ≌ Arrow Aᵒᵖ where
  functor := arrowOpFunctor A
  inverse := arrowOpInvFunctor A
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := by
    change (arrowOpFunctor A).map (𝟙 X) ≫ 𝟙 _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Lift of `arrowOpFunctor A` to a morphism of categories with nullhomotopies
`(Arrow A, Θ_Δ)ᵒᵖ → (Arrow Aᵒᵖ, Θ_Δ)`. -/
@[expose, simps]
def arrowOpNullhomotopy :
    NullhomotopyFunctor (Arrow.nullhomotopyStructure A).op (Arrow.nullhomotopyStructure Aᵒᵖ) where
  toFunctor := arrowOpFunctor A
  mapNullhomotopy {_ _ _} d :=
    ⟨d.1.op, ⟨congrArg Quiver.Hom.op d.2.2, congrArg Quiver.Hom.op d.2.1⟩⟩
  map_whisker _ _ _ := Subtype.ext (by
    dsimp only
    rw [Arrow.nullhomotopyStructure_congr_val, Arrow.nullhomotopyStructure_whisker_val,
      NullhomotopyStructure.whisker_eq_whiskerLeft_whiskerRight,
      NullhomotopyStructure.op_whiskerLeft, NullhomotopyStructure.op_whiskerRight,
      Arrow.nullhomotopyStructure_whiskerRight_val, Arrow.nullhomotopyStructure_whiskerLeft_val]
    simp [Category.assoc])

/-- Lift of `arrowOpInvFunctor A` to a morphism of categories with nullhomotopies
`(Arrow Aᵒᵖ, Θ_Δ) → (Arrow A, Θ_Δ)ᵒᵖ`. -/
@[expose, simps]
def arrowOpInvNullhomotopy :
    NullhomotopyFunctor (Arrow.nullhomotopyStructure Aᵒᵖ) (Arrow.nullhomotopyStructure A).op where
  toFunctor := arrowOpInvFunctor A
  mapNullhomotopy {_ _ _} d :=
    ⟨d.1.unop, ⟨congrArg Quiver.Hom.unop d.2.2, congrArg Quiver.Hom.unop d.2.1⟩⟩
  map_whisker _ _ _ := Subtype.ext (by
    dsimp only
    rw [NullhomotopyStructure.op_congr, Arrow.nullhomotopyStructure_congr_val,
      Arrow.nullhomotopyStructure_whisker_val,
      NullhomotopyStructure.whisker_eq_whiskerLeft_whiskerRight,
      NullhomotopyStructure.op_whiskerLeft, NullhomotopyStructure.op_whiskerRight,
      Arrow.nullhomotopyStructure_whiskerRight_val, Arrow.nullhomotopyStructure_whiskerLeft_val]
    simp [Category.assoc])

/-- Equivalence witnessing that `(arrowOpNullhomotopy A).mapNullhomotopy` is bijective on every
arrow. -/
def arrowOpNullhomotopyEquiv {a b : (Arrow A)ᵒᵖ} (sq : a ⟶ b) :
    (Arrow.nullhomotopyStructure A).op.hom sq ≃
      (Arrow.nullhomotopyStructure Aᵒᵖ).hom ((arrowOpFunctor A).map sq) where
  toFun := (arrowOpNullhomotopy A).mapNullhomotopy
  invFun := (arrowOpInvNullhomotopy A).mapNullhomotopy
  left_inv _ := rfl
  right_inv _ := rfl

/-- For every morphism `sq` in `(Arrow A)ᵒᵖ`, `(arrowOpNullhomotopy A).mapNullhomotopy` is a
bijection. -/
theorem arrowOp_mapNullhomotopy_bijective {a b : (Arrow A)ᵒᵖ} (sq : a ⟶ b) :
    Function.Bijective (fun d ↦ (arrowOpNullhomotopy A).mapNullhomotopy (g := sq) d) :=
  (arrowOpNullhomotopyEquiv A sq).bijective

/-- Strict left-inverse identity `arrowOpNullhomotopy ≫ arrowOpInvNullhomotopy = id`. -/
@[simp]
lemma arrowOpNullhomotopy_comp_inv :
    (arrowOpNullhomotopy A).comp (arrowOpInvNullhomotopy A) =
      NullhomotopyFunctor.id (Arrow.nullhomotopyStructure A).op := by
  refine NullhomotopyFunctor.ext_of_toFunctor_eq ?_ (fun _ _ _ _ ↦ HEq.rfl)
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
    change f = 𝟙 _ ≫ f ≫ 𝟙 _
    simp)

/-- Strict right-inverse identity `arrowOpInvNullhomotopy ≫ arrowOpNullhomotopy = id`. -/
@[simp]
lemma arrowOpInvNullhomotopy_comp :
    (arrowOpInvNullhomotopy A).comp (arrowOpNullhomotopy A) =
      NullhomotopyFunctor.id (Arrow.nullhomotopyStructure Aᵒᵖ) := by
  refine NullhomotopyFunctor.ext_of_toFunctor_eq ?_ (fun _ _ _ _ ↦ HEq.rfl)
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
    change f = 𝟙 _ ≫ f ≫ 𝟙 _
    simp)

/-- Compatibility isomorphism identifying `(lambdaFunctor A).op ⋙ arrowOpFunctor A` with
`gammaFunctor Aᵒᵖ`. -/
noncomputable def lambdaOpCompArrowOpIsoGamma [HasTerminal A] :
    (lambdaFunctor A).op ⋙ arrowOpFunctor A ≅ gammaFunctor Aᵒᵖ :=
  let eInit : Opposite.op (⊤_ A) ≅ ⊥_ Aᵒᵖ :=
    terminalIsTerminal.op.uniqueUpToIso initialIsInitial
  NatIso.ofComponents
    (fun X ↦ Arrow.isoMk eInit (Iso.refl X) (terminalIsTerminal.op.hom_ext _ _))
    (fun {X Y} f ↦ by
      apply Arrow.hom_ext
      · exact terminalIsTerminal.op.hom_ext _ _
      · change f ≫ 𝟙 Y = 𝟙 X ≫ f; simp)

@[simp] lemma lambdaOpCompArrowOpIsoGamma_hom_app_right [HasTerminal A] (X : Aᵒᵖ) :
    ((lambdaOpCompArrowOpIsoGamma A).hom.app X).right = 𝟙 X := by rfl
@[simp] lemma lambdaOpCompArrowOpIsoGamma_inv_app_right [HasTerminal A] (X : Aᵒᵖ) :
    ((lambdaOpCompArrowOpIsoGamma A).inv.app X).right = 𝟙 X := by rfl

end OppositeEquivalence

/-! ## Normalization functor and nullhomotopy structure on `InternalReflGraph A` -/

section Normalization
universe v u
variable (A : Type u) [Category.{v} A] [HasZeroMorphisms A] [HasKernels A]

/-- The normalization functor `InternalReflGraph A ⥤ Arrow A` sending a reflexive graph `G` to
`kernel.ι G.d ≫ G.c : kernel G.d ⟶ G.G₀`. -/
@[expose]
noncomputable def normalizationFunctor : InternalReflGraph A ⥤ Arrow A where
  obj G := Arrow.mk (kernel.ι G.d ≫ G.c)
  map {G H} f :=
    Arrow.homMk
      (kernel.lift H.d (kernel.ι G.d ≫ f.φ₁)
        (by rw [Category.assoc, f.comm_d, kernel.condition_assoc, zero_comp]))
      f.φ₀
      (by simp [f.comm_c])
  map_id G := by
    apply Arrow.hom_ext
    · apply equalizer.hom_ext; simp
    · rfl
  map_comp {E G H} f g := by
    apply Arrow.hom_ext
    · apply equalizer.hom_ext; simp
    · rfl

@[simp] lemma normalizationFunctor_obj_left (G : InternalReflGraph A) :
    ((normalizationFunctor A).obj G).left = kernel G.d := rfl
@[simp] lemma normalizationFunctor_obj_right (G : InternalReflGraph A) :
    ((normalizationFunctor A).obj G).right = G.G₀ := rfl
@[simp] lemma normalizationFunctor_obj_hom (G : InternalReflGraph A) :
    ((normalizationFunctor A).obj G).hom = kernel.ι G.d ≫ G.c := rfl
@[simp] lemma normalizationFunctor_map_right {G H : InternalReflGraph A} (f : G ⟶ H) :
    ((normalizationFunctor A).map f).right = f.φ₀ := rfl
@[reassoc (attr := simp)]
lemma normalizationFunctor_map_left_comp_ι {G H : InternalReflGraph A} (f : G ⟶ H) :
    ((normalizationFunctor A).map f).left ≫ kernel.ι H.d = kernel.ι G.d ≫ f.φ₁ :=
  kernel.lift_ι _ _ _

/-- The nullhomotopy structure on `InternalReflGraph A` for which the normalization functor is
bijective on nullhomotopies: a nullhomotopy on `f : G ⟶ H` is a morphism `φ : G.G₀ ⟶ H.G₁`
satisfying `φ ≫ H.d = 0`, `φ ≫ H.c = f.φ₀`, and
`kernel.ι G.d ≫ G.c ≫ φ = ((normalizationFunctor A).map f).left ≫ kernel.ι H.d`. -/
@[expose, implicit_reducible]
noncomputable def reflGraphNullhomotopyStructure :
    NullhomotopyStructure.{v} (InternalReflGraph A) where
  hom {G H} f :=
    { φ : G.G₀ ⟶ H.G₁ //
        φ ≫ H.d = 0 ∧
        φ ≫ H.c = f.φ₀ ∧
        kernel.ι G.d ≫ G.c ≫ φ = ((normalizationFunctor A).map f).left ≫ kernel.ι H.d }
  whisker {E G H M} {f} g φ h :=
    ⟨g.φ₀ ≫ φ.1 ≫ h.φ₁,
      ⟨by
        rw [Category.assoc, Category.assoc, h.comm_d, ← Category.assoc φ.1 H.d h.φ₀, φ.2.1,
          zero_comp, comp_zero],
       by
        rw [Category.assoc, Category.assoc, h.comm_c, ← Category.assoc φ.1 H.c h.φ₀, φ.2.2.1]
        rfl,
       by
        have hφk : kernel.ι G.d ≫ G.c ≫ φ.1 = kernel.ι G.d ≫ f.φ₁ :=
          φ.2.2.2.trans (normalizationFunctor_map_left_comp_ι A f)
        have hφk_assoc : ∀ {Z : A} (k : H.G₁ ⟶ Z),
            kernel.ι G.d ≫ G.c ≫ φ.1 ≫ k = kernel.ι G.d ≫ f.φ₁ ≫ k := fun k ↦ by
          simpa only [Category.assoc] using congrArg (· ≫ k) hφk
        have hmain : kernel.ι E.d ≫ E.c ≫ g.φ₀ ≫ φ.1 ≫ h.φ₁ =
            kernel.ι E.d ≫ (g ≫ f ≫ h).φ₁ := by
          let kg : kernel E.d ⟶ kernel G.d := ((normalizationFunctor A).map g).left
          have hkg : kg ≫ kernel.ι G.d = kernel.ι E.d ≫ g.φ₁ :=
            normalizationFunctor_map_left_comp_ι A g
          rw [← g.comm_c_assoc, ← Category.assoc (kernel.ι E.d) g.φ₁, ← hkg, Category.assoc,
            hφk_assoc, ← Category.assoc, hkg, Category.assoc]
          rfl
        exact hmain.trans (normalizationFunctor_map_left_comp_ι A (g ≫ f ≫ h)).symm⟩⟩
  whisker_id φ := (Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).2 (by simp)
  whisker_comp {E' E G H M M'} {f} g' g φ h h' := by
    have heq : (g' ≫ g) ≫ f ≫ h ≫ h' = g' ≫ (g ≫ f ≫ h) ≫ h' := by simp only [Category.assoc]
    exact (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [heq])).2 (by
      change (g'.φ₀ ≫ g.φ₀) ≫ φ.1 ≫ (h.φ₁ ≫ h'.φ₁) = g'.φ₀ ≫ (g.φ₀ ≫ φ.1 ≫ h.φ₁) ≫ h'.φ₁
      simp only [Category.assoc])

variable {A}

/-- Construct a nullhomotopy in `reflGraphNullhomotopyStructure A`. -/
noncomputable def reflGraphNullhomotopyMk {G H : InternalReflGraph A} {f : G ⟶ H}
    (φ : G.G₀ ⟶ H.G₁) (hd : φ ≫ H.d = 0) (hc : φ ≫ H.c = f.φ₀)
    (hk : kernel.ι G.d ≫ G.c ≫ φ = ((normalizationFunctor A).map f).left ≫ kernel.ι H.d) :
    (reflGraphNullhomotopyStructure A).hom f := ⟨φ, hd, hc, hk⟩

@[simp] lemma reflGraphNullhomotopyMk_val {G H : InternalReflGraph A} {f : G ⟶ H}
    (φ : G.G₀ ⟶ H.G₁) (hd : φ ≫ H.d = 0) (hc : φ ≫ H.c = f.φ₀)
    (hk : kernel.ι G.d ≫ G.c ≫ φ = ((normalizationFunctor A).map f).left ≫ kernel.ι H.d) :
    (reflGraphNullhomotopyMk φ hd hc hk).1 = φ := by rfl
@[reassoc (attr := simp)] lemma reflGraphNullhomotopy_hom_d {G H : InternalReflGraph A} {f : G ⟶ H}
    (φ : (reflGraphNullhomotopyStructure A).hom f) : φ.1 ≫ H.d = 0 := φ.2.1
@[reassoc (attr := simp)] lemma reflGraphNullhomotopy_hom_c {G H : InternalReflGraph A} {f : G ⟶ H}
    (φ : (reflGraphNullhomotopyStructure A).hom f) : φ.1 ≫ H.c = f.φ₀ := φ.2.2.1
lemma reflGraphNullhomotopy_hom_kernel {G H : InternalReflGraph A} {f : G ⟶ H}
    (φ : (reflGraphNullhomotopyStructure A).hom f) :
    kernel.ι G.d ≫ G.c ≫ φ.1 = ((normalizationFunctor A).map f).left ≫ kernel.ι H.d := φ.2.2.2
@[ext] lemma reflGraphNullhomotopy_hom_ext {G H : InternalReflGraph A} {f : G ⟶ H}
    {φ ψ : (reflGraphNullhomotopyStructure A).hom f} (h : φ.1 = ψ.1) : φ = ψ := Subtype.ext h
@[simp] lemma reflGraphNullhomotopy_congr_val {G H : InternalReflGraph A} {f₁ f₂ : G ⟶ H}
    (e : f₁ = f₂) (φ : (reflGraphNullhomotopyStructure A).hom f₁) :
    ((reflGraphNullhomotopyStructure A).congr e φ).1 = φ.1 := by subst e; rfl
@[simp] lemma reflGraphNullhomotopy_whisker_val {E G H M : InternalReflGraph A} {f : G ⟶ H}
    (g : E ⟶ G) (φ : (reflGraphNullhomotopyStructure A).hom f) (h : H ⟶ M) :
    ((reflGraphNullhomotopyStructure A).whisker g φ h).1 = g.φ₀ ≫ φ.1 ≫ h.φ₁ := rfl
@[simp] lemma reflGraphNullhomotopy_whiskerLeft_val {E G H : InternalReflGraph A} {f : G ⟶ H}
    (g : E ⟶ G) (φ : (reflGraphNullhomotopyStructure A).hom f) :
    ((reflGraphNullhomotopyStructure A).whiskerLeft g φ).1 = g.φ₀ ≫ φ.1 := by
  simp [NullhomotopyStructure.whiskerLeft_def]
@[simp] lemma reflGraphNullhomotopy_whiskerRight_val {G H M : InternalReflGraph A} {f : G ⟶ H}
    (φ : (reflGraphNullhomotopyStructure A).hom f) (h : H ⟶ M) :
    ((reflGraphNullhomotopyStructure A).whiskerRight φ h).1 = φ.1 ≫ h.φ₁ := by
  simp [NullhomotopyStructure.whiskerRight_def]

variable (A)

/-- The normalization morphism of categories with nullhomotopies
`(InternalReflGraph A, reflGraphNullhomotopyStructure A) → (Arrow A, Θ_Δ)`. -/
@[expose, simps]
noncomputable def normalization :
    NullhomotopyFunctor (reflGraphNullhomotopyStructure A) (Arrow.nullhomotopyStructure A) where
  toFunctor := normalizationFunctor A
  mapNullhomotopy {G H f} φ :=
    ⟨kernel.lift H.d φ.1 φ.2.1,
      ⟨by
        apply equalizer.hom_ext
        simpa [Category.assoc] using φ.2.2.2,
       by simp [φ.2.2.1]⟩⟩
  map_whisker {E G H M} {f} g φ h := by
    apply Subtype.ext
    apply (cancel_mono (kernel.ι M.d)).1
    refine (kernel.lift_ι M.d _ _).trans ?_
    refine Eq.trans ?_
      (congrArg (· ≫ kernel.ι M.d)
        ((Arrow.nullhomotopyStructure_congr_val _ _).trans
          (Arrow.nullhomotopyStructure_whisker_val A _ _ _))).symm
    rw [reflGraphNullhomotopy_whisker_val]
    let kh : kernel H.d ⟶ kernel M.d := ((normalizationFunctor A).map h).left
    have hkh : kh ≫ kernel.ι M.d = kernel.ι H.d ≫ h.φ₁ := normalizationFunctor_map_left_comp_ι A h
    change g.φ₀ ≫ φ.1 ≫ h.φ₁ = (g.φ₀ ≫ kernel.lift H.d φ.1 φ.2.1 ≫ kh) ≫ kernel.ι M.d
    rw [Category.assoc, Category.assoc, hkh, kernel.lift_ι_assoc]

/-- Equivalence witnessing that `(normalization A).mapNullhomotopy` is bijective on every morphism
of internal reflexive graphs. -/
noncomputable def normalizationNullhomotopyEquiv {G H : InternalReflGraph A} (f : G ⟶ H) :
    (reflGraphNullhomotopyStructure A).hom f ≃
      (Arrow.nullhomotopyStructure A).hom ((normalizationFunctor A).map f) where
  toFun := (normalization A).mapNullhomotopy
  invFun d :=
    ⟨d.1 ≫ kernel.ι H.d,
      ⟨by simp,
       by simpa [Category.assoc] using d.2.2,
       by
        have h := congrArg (· ≫ kernel.ι H.d) d.2.1
        simpa [Category.assoc] using h⟩⟩
  left_inv φ := Subtype.ext (kernel.lift_ι H.d φ.1 φ.2.1)
  right_inv d := Subtype.ext (by apply (cancel_mono (kernel.ι H.d)).1; exact kernel.lift_ι _ _ _)

@[simp] lemma normalizationNullhomotopyEquiv_apply {G H : InternalReflGraph A} {f : G ⟶ H}
    (φ : (reflGraphNullhomotopyStructure A).hom f) :
    normalizationNullhomotopyEquiv A f φ = (normalization A).mapNullhomotopy φ := by rfl
@[simp] lemma normalizationNullhomotopyEquiv_symm_val {G H : InternalReflGraph A} {f : G ⟶ H}
    (d : (Arrow.nullhomotopyStructure A).hom ((normalizationFunctor A).map f)) :
    ((normalizationNullhomotopyEquiv A f).symm d).1 = d.1 ≫ kernel.ι H.d := by rfl

/-- For every morphism `f : G ⟶ H` of internal reflexive graphs, `(normalization A).mapNullhomotopy`
is a bijection. -/
theorem normalization_mapNullhomotopy_bijective {G H : InternalReflGraph A} (f : G ⟶ H) :
    Function.Bijective (fun φ ↦ (normalization A).mapNullhomotopy (g := f) φ) :=
  (normalizationNullhomotopyEquiv A f).bijective

/-- Reduced interchange holds in `(InternalReflGraph A, reflGraphNullhomotopyStructure A)`,
reflected backwards along `normalization A` from `(Arrow A, Arrow.nullhomotopyStructure A)`. -/
instance instIsReducedInterchangeReflGraph :
    IsReducedInterchange (reflGraphNullhomotopyStructure A) :=
  IsReducedInterchange.of_nullhomotopyFunctor_injective (normalization A)
    (fun _ _ f ↦ (normalization_mapNullhomotopy_bijective A f).injective)

end Normalization

/-! ## The pre-denormalization functors `Γ'` and `Λ'` and normalization comparisons -/

section PreDenormalization
universe v u
variable (A : Type u) [Category.{v} A]

/-- The discrete reflexive graph functor `Γ' : A ⥤ InternalReflGraph A`, requiring no extra
assumptions on `A`. -/
@[expose]
def gammaPrimeFunctor : A ⥤ InternalReflGraph A where
  obj X := ⟨X, X, 𝟙 X, 𝟙 X, 𝟙 X, Category.id_comp _, Category.id_comp _⟩
  map f := ⟨f, f, by simp, by simp, by simp⟩
  map_id _ := by apply InternalReflGraph.hom_ext <;> rfl
  map_comp _ _ := by apply InternalReflGraph.hom_ext <;> rfl

@[simp] lemma gammaPrimeFunctor_obj_G₁ (X : A) : ((gammaPrimeFunctor A).obj X).G₁ = X := rfl
@[simp] lemma gammaPrimeFunctor_obj_G₀ (X : A) : ((gammaPrimeFunctor A).obj X).G₀ = X := rfl
@[simp] lemma gammaPrimeFunctor_obj_d (X : A) : ((gammaPrimeFunctor A).obj X).d = 𝟙 X := rfl
@[simp] lemma gammaPrimeFunctor_obj_c (X : A) : ((gammaPrimeFunctor A).obj X).c = 𝟙 X := rfl
@[simp] lemma gammaPrimeFunctor_obj_e (X : A) : ((gammaPrimeFunctor A).obj X).e = 𝟙 X := rfl
@[simp] lemma gammaPrimeFunctor_map_φ₁ {X Y : A} (f : X ⟶ Y) :
    ((gammaPrimeFunctor A).map f).φ₁ = f := rfl
@[simp] lemma gammaPrimeFunctor_map_φ₀ {X Y : A} (f : X ⟶ Y) :
    ((gammaPrimeFunctor A).map f).φ₀ = f := rfl

/-- The one-vertex reflexive graph functor `Λ' : A ⥤ InternalReflGraph A` sending `X` to the
reflexive graph `X ⇉ 0`, requiring only `[HasZeroObject A]`. -/
@[expose]
noncomputable def lambdaPrimeFunctor [HasZeroObject A] : A ⥤ InternalReflGraph A where
  obj X :=
    ⟨X, 0, (isZero_zero A).from_ X, (isZero_zero A).from_ X, (isZero_zero A).to_ X,
      (isZero_zero A).eq_of_src _ _, (isZero_zero A).eq_of_src _ _⟩
  map f :=
    ⟨f, 𝟙 (0 : A), (isZero_zero A).eq_of_tgt _ _, (isZero_zero A).eq_of_tgt _ _,
      (isZero_zero A).eq_of_src _ _⟩
  map_id _ := by apply InternalReflGraph.hom_ext <;> simp
  map_comp _ _ := by apply InternalReflGraph.hom_ext <;> simp

@[simp] lemma lambdaPrimeFunctor_obj_G₁ [HasZeroObject A] (X : A) :
    ((lambdaPrimeFunctor A).obj X).G₁ = X := rfl
@[simp] lemma lambdaPrimeFunctor_obj_G₀ [HasZeroObject A] (X : A) :
    ((lambdaPrimeFunctor A).obj X).G₀ = 0 := rfl
@[simp] lemma lambdaPrimeFunctor_obj_d [HasZeroObject A] (X : A) :
    ((lambdaPrimeFunctor A).obj X).d = (isZero_zero A).from_ X := rfl
@[simp] lemma lambdaPrimeFunctor_obj_c [HasZeroObject A] (X : A) :
    ((lambdaPrimeFunctor A).obj X).c = (isZero_zero A).from_ X := rfl
@[simp] lemma lambdaPrimeFunctor_obj_e [HasZeroObject A] (X : A) :
    ((lambdaPrimeFunctor A).obj X).e = (isZero_zero A).to_ X := rfl
@[simp] lemma lambdaPrimeFunctor_map_φ₁ [HasZeroObject A] {X Y : A} (f : X ⟶ Y) :
    ((lambdaPrimeFunctor A).map f).φ₁ = f := rfl
@[simp] lemma lambdaPrimeFunctor_map_φ₀ [HasZeroObject A] {X Y : A} (f : X ⟶ Y) :
    ((lambdaPrimeFunctor A).map f).φ₀ = 𝟙 (0 : A) := rfl

lemma lambdaPrimeFunctor_obj_d_eq_zero [HasZeroObject A] [HasZeroMorphisms A] (X : A) :
    ((lambdaPrimeFunctor A).obj X).d = 0 := (isZero_zero A).eq_of_tgt _ _
lemma lambdaPrimeFunctor_obj_c_eq_zero [HasZeroObject A] [HasZeroMorphisms A] (X : A) :
    ((lambdaPrimeFunctor A).obj X).c = 0 := (isZero_zero A).eq_of_tgt _ _
lemma lambdaPrimeFunctor_obj_e_eq_zero [HasZeroObject A] [HasZeroMorphisms A] (X : A) :
    ((lambdaPrimeFunctor A).obj X).e = 0 := (isZero_zero A).eq_of_src _ _

private lemma isZero_kernel_id [HasZeroMorphisms A] [HasKernels A] (X : A) :
    IsZero (kernel (𝟙 X)) := by
  have hι : kernel.ι (𝟙 X) = 0 := by simpa using (kernel.condition (f := 𝟙 X))
  have hzero_to : ∀ (Y : A) (g : Y ⟶ kernel (𝟙 X)), g = 0 := fun Y g ↦ by
    apply (cancel_mono (kernel.ι (𝟙 X))).1
    simp [hι]
  have hid : 𝟙 (kernel (𝟙 X)) = 0 := hzero_to _ _
  refine ⟨fun Y ↦ ⟨{ default := 0, uniq := fun g ↦ ?_ }⟩,
    fun Y ↦ ⟨{ default := 0, uniq := fun g ↦ hzero_to Y g }⟩⟩
  rw [← Category.id_comp g, hid, zero_comp]

/-- Comparison isomorphism `gammaPrimeFunctor A ⋙ normalizationFunctor A ≅ gammaFunctor A`. -/
noncomputable def gammaPrimeCompNormalizationIso [HasZeroObject A] [HasZeroMorphisms A]
    [HasKernels A] : gammaPrimeFunctor A ⋙ normalizationFunctor A ≅ gammaFunctor A :=
  NatIso.ofComponents
    (fun X ↦
      let hI : IsInitial (kernel (𝟙 X)) := (isZero_kernel_id A X).isInitial
      Arrow.isoMk (hI.uniqueUpToIso initialIsInitial) (Iso.refl X) (hI.hom_ext _ _))
    (fun {X Y} f ↦ by
      apply Arrow.hom_ext
      · exact (isZero_kernel_id A X).isInitial.hom_ext _ _
      · change f ≫ 𝟙 Y = 𝟙 X ≫ f; simp)

@[simp] lemma gammaPrimeCompNormalizationIso_hom_app_right [HasZeroObject A] [HasZeroMorphisms A]
    [HasKernels A] (X : A) : ((gammaPrimeCompNormalizationIso A).hom.app X).right = 𝟙 X := by rfl
@[simp] lemma gammaPrimeCompNormalizationIso_inv_app_right [HasZeroObject A] [HasZeroMorphisms A]
    [HasKernels A] (X : A) : ((gammaPrimeCompNormalizationIso A).inv.app X).right = 𝟙 X := by rfl

/-- Comparison isomorphism `lambdaPrimeFunctor A ⋙ normalizationFunctor A ≅ lambdaFunctor A`. -/
noncomputable def lambdaPrimeCompNormalizationIso [HasZeroObject A] [HasZeroMorphisms A]
    [HasKernels A] : lambdaPrimeFunctor A ⋙ normalizationFunctor A ≅ lambdaFunctor A :=
  let eTerm : (0 : A) ≅ ⊤_ A := (isZero_zero A).isTerminal.uniqueUpToIso terminalIsTerminal
  NatIso.ofComponents
    (fun X ↦
      let eLeft : kernel ((isZero_zero A).from_ X) ≅ X :=
        { hom := kernel.ι ((isZero_zero A).from_ X)
          inv := kernel.lift ((isZero_zero A).from_ X) (𝟙 X)
            (by rw [Category.id_comp]; exact (isZero_zero A).eq_of_tgt _ _)
          hom_inv_id := by apply equalizer.hom_ext; simp
          inv_hom_id := by simp }
      Arrow.isoMk eLeft eTerm (terminal.hom_ext _ _))
    (fun {X Y} f ↦ by
      apply Arrow.hom_ext
      · exact normalizationFunctor_map_left_comp_ι A ((lambdaPrimeFunctor A).map f)
      · exact terminal.hom_ext _ _)

@[simp] lemma lambdaPrimeCompNormalizationIso_hom_app_left [HasZeroObject A] [HasZeroMorphisms A]
    [HasKernels A] (X : A) :
    ((lambdaPrimeCompNormalizationIso A).hom.app X).left =
      kernel.ι ((isZero_zero A).from_ X) := by rfl

end PreDenormalization

end Papers.arxiv_2310_00279
