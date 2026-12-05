module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Pym, Eike Ritter, Edmund Robinson,
   "Categorical Proof-Theoretic Semantics", arXiv:2302.09031, https://arxiv.org/abs/2302.09031.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09031.BaseExtension
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Yoneda

/-!
# World Category $\mathcal{W}$, Presheaf Right Adjoints, and Interpretation Functor

Formalization of the categorical foundations of Pym, Ritter, and Robinson, *Categorical
Proof-Theoretic Semantics* (`arXiv:2302.09031`), Section 3 and
Section 4 (lines 1269–1300), under standard Lean axioms:

- **Category $\mathcal{W}$ of bases and contexts**:
  `BaseCtx A` with objects `(B, P)` and morphisms
  `(C ⊆ B, σ : ∀ {a}, BaseVar a Q → BaseDeriv B P a)`, identity `(fun v ↦ .var v)`, and
  substitution-based composition proved associative via `BaseDeriv.subst_subst` and
  `BaseDeriv.mono_subst`.
- **Presheaf right adjoints and $\Delta_{\mathcal{A}} \dashv \forall_{\mathcal{A}}$**:
  `presheafRightAdjointObjEquiv` characterizing `(R.obj G).obj (op c)` via `uliftYoneda` and
  adjunction, together with the constant-family / dependent-product adjunction
  `deltaAtomsAdjunction` over the discrete category `Discrete A` of atomic propositions.
- **Full subcategories $\mathcal{W}_{\mathcal{B}}$ and $\mathcal{W}_{\mathcal{B}, Q}$**:
  `extWorldProp B`, `extWorldCtxProp B Q`, `ExtWorldCat B`, and `ExtWorldCtxCat B Q` built on
  Mathlib's `ObjectProperty.FullSubcategory`, with upward-closure `IsUpwardClosedWorldProp`.
- **Interpretation functor $\llbracket \phi \rrbracket$ (`\label{def:int-func}` and Sec. 4 L1291)**:
  `semAtom`, `forallAtoms`, `sandqvistOr`, `semObj`, `semAtomList`, `semList`, `semFinset`, and
  restriction `semRestrict` to any full subcategory $\mathcal{W}'$, together with natural
  isomorphisms connecting conjunction, implication, falsum, and disjunction to categorical
  products, internal homs (`ihom`), and $\forall_{\mathcal{A}}$ in `(BaseCtx A)ᵒᵖ ⥤ Type u` (and
  in `(P.FullSubcategory)ᵒᵖ ⥤ Type u` for every upward-closed `P`).
- **Categorical base-extension validity**:
  `CatBValidList`, `CatBValid`, `CatValidList`, and `CatValid`.

## Main declarations

- `BaseCtx`, `BaseCtx.Hom`, `BaseCtx.instCategory`, `BaseCtx.ofInclusion`, `BaseCtx.ofAppendLeft`,
  `BaseCtx.ofAppendRight`, `BaseCtx.ofConsTail`: world category $\mathcal{W}$ and canonical arrows.
- `presheafRightAdjointObjEquiv`, `presheafIhomObjEquiv`, `deltaAtomsFunctor`,
  `forallAtomsFunctor`, `deltaAtomsAdjunction`: Yoneda characterization of right adjoints on
  presheaves and the $\Delta_{\mathcal{A}} \dashv \forall_{\mathcal{A}}$ adjunction.
- `IsUpwardClosedWorldProp`, `topWorldProp`, `extWorldProp`, `extWorldCtxProp`, `ExtWorldCat`,
  `ExtWorldCtxCat`, `restrictPresheaf`: full subcategories $\mathcal{W}'$,
  $\mathcal{W}_{\mathcal{B}}$, and $\mathcal{W}_{\mathcal{B}, Q}$.
- `semAtom`, `forallAtoms`, `sandqvistOr`, `semObj`, `semAtomList`, `semList`, `semFinset`,
  `semRestrict`: presheaf interpretation of atoms, connectives, formulas, and contexts.
- `semObjAndIso`, `semObjImpIso`, `semObjBotIsoForallAtoms`, `semObjOrIsoForallAtoms`,
  `semRestrictImpIso`, `restrictCurryEquiv`: structural natural isomorphisms and currying in
  presheaf categories.
- `CatBValidList`, `CatBValid`, `CatValidList`, `CatValid`: categorical base-extension validity.

## Source correspondence

- `sn-cpts.tex` (`\label{def:bases-contexts}`, L710–728):
  `BaseCtx`, `BaseCtx.Hom`, `BaseCtx.instCategory`.
- `sn-cpts.tex` (`\label{lemma:right-adjoints-presheaves}`,
  L757–799): `presheafRightAdjointObjEquiv`, `presheafIhomObjEquiv`, `deltaAtomsFunctor`,
  `forallAtomsFunctor`, `deltaAtomsAdjunction`.
- `sn-cpts.tex` (`\label{def:int-func}`, L807–828, L850–858;
  Sec. 4 L1291–1300): `semAtom`, `forallAtoms`, `sandqvistOr`, `semObj`, `semList`, `semFinset`,
  `semRestrict`, `semObjAndIso`, `semObjImpIso`, `semObjBotIsoForallAtoms`,
  `semObjOrIsoForallAtoms`, `semRestrictImpIso`.
- `sn-cpts.tex` (`\label{def:cat-base-val}`, L842–858):
  `CatBValidList`, `CatBValid`, `CatValidList`, `CatValid`.

## Formalization Notes

None in this module (downstream errata on `\label{lem:algSoundInd}` and `\label{lemma:logCompl}`
are documented in `AlgebraicEquivalence.lean`, `LogicalMetatheory.lean`, and
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2302_09031

open CategoryTheory MonoidalCategory Opposite

universe u v w

/-! ### Category $\mathcal{W}$ of Bases and Contexts -/

section WorldCategory

/-- Objects `(B, P)` of the world category $\mathcal{W}$ (`def:bases-contexts`), consisting of an
atomic base `B : Base A` and an atomic context `P : List A` representing $(X : P)$. -/
@[ext]
structure BaseCtx (A : Type u) : Type u where
  /-- Underlying atomic base $\mathcal{B}$. -/
  base : Base A
  /-- Underlying atomic context list $P = [p_1, \dots, p_m]$. -/
  ctx : List A

namespace BaseCtx

variable {A : Type u}

/-- A morphism in $\mathcal{W}$ from `w₁ = (B, P)` to `w₂ = (C, Q)` (`def:bases-contexts`) consists
of a reverse base inclusion `C ⊆ B` together with a family of derivations
`X : P ⊢_B Φ_i : q_i` indexed by variables in `Q`. -/
structure Hom (w₁ w₂ : BaseCtx A) : Type u where
  /-- Reverse base inclusion `w₂.base ⊆ w₁.base`. -/
  le_base : w₂.base ⊆ w₁.base
  /-- Derivation assignment mapping each variable in `w₂.ctx` to a derivation in `w₁.base` from
  `w₁.ctx`. -/
  substMap : ∀ {a : A}, BaseVar a w₂.ctx → BaseDeriv w₁.base w₁.ctx a

@[ext]
theorem Hom.ext {w₁ w₂ : BaseCtx A} {f g : Hom w₁ w₂}
    (h : ∀ {a : A} (v : BaseVar a w₂.ctx), f.substMap v = g.substMap v) : f = g := by
  cases f
  cases g
  simp only [Hom.mk.injEq]
  funext a v
  exact h v

/-- Identity morphism on `w = (B, P)` in $\mathcal{W}$, mapping each variable in `P` to itself. -/
def Hom.id (w : BaseCtx A) : Hom w w where
  le_base := Set.Subset.rfl
  substMap v := .var v

/-- Composition of `f : Hom w₁ w₂` and `g : Hom w₂ w₃` in $\mathcal{W}$ via base monotonicity and
simultaneous substitution (`def:bases-contexts`). -/
def Hom.comp {w₁ w₂ w₃ : BaseCtx A} (f : Hom w₁ w₂) (g : Hom w₂ w₃) : Hom w₁ w₃ where
  le_base := g.le_base.trans f.le_base
  substMap v := ((g.substMap v).mono f.le_base).subst f.substMap

/-- Associativity of morphism composition in `BaseCtx A`, derived from `BaseDeriv.mono_subst` and
`BaseDeriv.subst_subst`. -/
theorem Hom.comp_assoc {w₁ w₂ w₃ w₄ : BaseCtx A}
    (f : Hom w₁ w₂) (g : Hom w₂ w₃) (h : Hom w₃ w₄) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Hom.ext fun v ↦ by
    change ((h.substMap v).mono (g.le_base.trans f.le_base)).subst
        (fun w ↦ ((g.substMap w).mono f.le_base).subst f.substMap) =
      ((((h.substMap v).mono g.le_base).subst g.substMap).mono f.le_base).subst f.substMap
    rw [BaseDeriv.mono_subst, BaseDeriv.subst_subst, ← BaseDeriv.mono_trans]

/-- Category instance on `BaseCtx A` ($\mathcal{W}$), with associativity proved from
`BaseDeriv.subst_subst` and `BaseDeriv.mono_subst`. -/
instance instCategory : Category.{u} (BaseCtx A) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext fun v ↦ by
    change ((f.substMap v).mono Set.Subset.rfl).subst (fun w ↦ .var w) = f.substMap v
    rw [BaseDeriv.mono_refl, BaseDeriv.subst_id]
  comp_id _ := Hom.ext fun _ ↦ rfl
  assoc f g h := Hom.comp_assoc f g h

lemma id_le_base (w : BaseCtx A) : Hom.le_base (𝟙 w) = Set.Subset.rfl := rfl

@[simp]
lemma id_substMap (w : BaseCtx A) {a : A} (v : BaseVar a w.ctx) :
    Hom.substMap (𝟙 w) v = BaseDeriv.var v := rfl

lemma comp_le_base {w₁ w₂ w₃ : BaseCtx A} (f : w₁ ⟶ w₂) (g : w₂ ⟶ w₃) :
    Hom.le_base (f ≫ g) = (Hom.le_base g).trans (Hom.le_base f) := rfl

@[simp]
lemma comp_substMap {w₁ w₂ w₃ : BaseCtx A} (f : w₁ ⟶ w₂) (g : w₂ ⟶ w₃)
    {a : A} (v : BaseVar a w₃.ctx) :
    Hom.substMap (f ≫ g) v = ((Hom.substMap g v).mono (Hom.le_base f)).subst (Hom.substMap f) := rfl

/-- Reverse base inclusion morphism `(C, P) ⟶ (B, P)` induced by `B ⊆ C` with identity context map.
-/
def ofInclusion {B C : Base A} (hBC : B ⊆ C) (P : List A) :
    (⟨C, P⟩ : BaseCtx A) ⟶ ⟨B, P⟩ where
  le_base := hBC
  substMap v := BaseDeriv.var v

@[simp]
lemma ofInclusion_substMap {B C : Base A} (hBC : B ⊆ C) (P : List A) {a : A}
    (v : BaseVar a P) : Hom.substMap (ofInclusion hBC P) v = BaseDeriv.var v := rfl

/-- Projection morphism `(B, Q ++ P) ⟶ (B, P)` projecting onto the suffix context `P`. -/
def ofAppendRight (B : Base A) (Q P : List A) :
    (⟨B, Q ++ P⟩ : BaseCtx A) ⟶ ⟨B, P⟩ where
  le_base := Set.Subset.rfl
  substMap v := BaseDeriv.var (BaseVar.appendRight Q v)

@[simp]
lemma ofAppendRight_substMap (B : Base A) (Q P : List A) {a : A} (v : BaseVar a P) :
    Hom.substMap (ofAppendRight B Q P) v = BaseDeriv.var (BaseVar.appendRight Q v) := rfl

/-- Projection morphism `(B, Q ++ P) ⟶ (B, Q)` projecting onto the prefix context `Q`. -/
def ofAppendLeft (B : Base A) (Q P : List A) :
    (⟨B, Q ++ P⟩ : BaseCtx A) ⟶ ⟨B, Q⟩ where
  le_base := Set.Subset.rfl
  substMap v := BaseDeriv.var (BaseVar.appendLeft P v)

@[simp]
lemma ofAppendLeft_substMap (B : Base A) (Q P : List A) {a : A} (v : BaseVar a Q) :
    Hom.substMap (ofAppendLeft B Q P) v = BaseDeriv.var (BaseVar.appendLeft P v) := rfl

/-- Tail-weakening morphism `(B, q :: P) ⟶ (B, P)` forgetting the head hypothesis `q`. -/
def ofConsTail (B : Base A) (q : A) (P : List A) :
    (⟨B, q :: P⟩ : BaseCtx A) ⟶ ⟨B, P⟩ where
  le_base := Set.Subset.rfl
  substMap v := BaseDeriv.var (.tail v)

@[simp]
lemma ofConsTail_substMap (B : Base A) (q : A) (P : List A) {a : A} (v : BaseVar a P) :
    Hom.substMap (ofConsTail B q P) v = BaseDeriv.var (.tail v) := rfl

end BaseCtx

end WorldCategory

/-! ### Right Adjoints on Presheaf Categories -/

section PresheafRightAdjoints

/-- Characterization of right adjoints between presheaf categories via the Yoneda lemma: if `L ⊣
R` between `Cᵒᵖ ⥤ Type (max w v)` and
`Dᵒᵖ ⥤ Type (max w v)`, then `(R.obj G).obj (op c)` is canonically in bijection with natural
transformations `L.obj (uliftYoneda.obj c) ⟶ G`. -/
def presheafRightAdjointObjEquiv
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {L : (Cᵒᵖ ⥤ Type (max w v)) ⥤ (Dᵒᵖ ⥤ Type (max w v))}
    {R : (Dᵒᵖ ⥤ Type (max w v)) ⥤ (Cᵒᵖ ⥤ Type (max w v))}
    (adj : L ⊣ R) (G : Dᵒᵖ ⥤ Type (max w v)) (c : C) :
    (R.obj G).obj (op c) ≃ (L.obj (uliftYoneda.{w}.obj c) ⟶ G) :=
  uliftYonedaEquiv.symm.trans ((adj.homEquiv (uliftYoneda.{w}.obj c) G).symm)

@[simp]
lemma presheafRightAdjointObjEquiv_symm_apply
    {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {L : (Cᵒᵖ ⥤ Type (max w v)) ⥤ (Dᵒᵖ ⥤ Type (max w v))}
    {R : (Dᵒᵖ ⥤ Type (max w v)) ⥤ (Cᵒᵖ ⥤ Type (max w v))}
    (adj : L ⊣ R) (G : Dᵒᵖ ⥤ Type (max w v)) (c : C)
    (η : L.obj (uliftYoneda.{w}.obj c) ⟶ G) :
    (presheafRightAdjointObjEquiv adj G c).symm η =
      uliftYonedaEquiv (adj.homEquiv (uliftYoneda.{w}.obj c) G η) := rfl

/-- Specialization of `presheafRightAdjointObjEquiv` to the exponential functor `ihom F` on
`Cᵒᵖ ⥤ Type (max u v)`: sections of `(ihom F).obj G` at `op c` correspond to natural
transformations `F ⊗ uliftYoneda.obj c ⟶ G` (L770–783). -/
def presheafIhomObjEquiv {C : Type u} [Category.{v} C]
    (F G : Cᵒᵖ ⥤ Type (max u v)) (c : C) :
    ((ihom F).obj G).obj (op c) ≃ (F ⊗ uliftYoneda.{u}.obj c ⟶ G) :=
  presheafRightAdjointObjEquiv (ihom.adjunction F) G c

/-- Constant-family functor $\Delta_{\mathcal{A}} : (Wᵒᵖ ⥤ \mathbf{Set}) \to
((Wᵒᵖ \times \mathrm{Discrete}\,A) ⥤ \mathbf{Set})$ ignoring the discrete atom coordinate
(L786–790). -/
def deltaAtomsFunctor (W : Type u) [Category.{u} W] (A : Type u) :
    (Wᵒᵖ ⥤ Type u) ⥤ (Wᵒᵖ × Discrete A ⥤ Type u) :=
  (Functor.whiskeringLeft (Wᵒᵖ × Discrete A) Wᵒᵖ (Type u)).obj
    (CategoryTheory.Prod.fst Wᵒᵖ (Discrete A))

@[simp]
lemma deltaAtomsFunctor_obj_obj (W : Type u) [Category.{u} W] (A : Type u)
    (H : Wᵒᵖ ⥤ Type u) (x : Wᵒᵖ × Discrete A) :
    ((deltaAtomsFunctor W A).obj H).obj x = H.obj x.1 := rfl

@[simp]
lemma deltaAtomsFunctor_obj_map (W : Type u) [Category.{u} W] (A : Type u)
    (H : Wᵒᵖ ⥤ Type u) {x y : Wᵒᵖ × Discrete A} (f : x ⟶ y) :
    ((deltaAtomsFunctor W A).obj H).map f = H.map f.1 := rfl

/-- Object action of $\forall_{\mathcal{A}}$ on a two-variable presheaf `K : Wᵒᵖ × Discrete A ⥤
Type u`. -/
def forallAtomsObj {W : Type u} [Category.{u} W] {A : Type u}
    (K : Wᵒᵖ × Discrete A ⥤ Type u) : Wᵒᵖ ⥤ Type u where
  obj X := ∀ p : A, K.obj (X, Discrete.mk p)
  map {X Y} f := ↾fun s p ↦ K.map (CategoryTheory.Prod.mkHom f (𝟙 (Discrete.mk p))) (s p)
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ funext fun p ↦ ?_
    have hid : CategoryTheory.Prod.mkHom (𝟙 X) (𝟙 (Discrete.mk p)) = 𝟙 (X, Discrete.mk p) := rfl
    exact congrArg (fun φ ↦ (ConcreteCategory.hom φ) (s p)) (hid ▸ K.map_id (X, Discrete.mk p))
  map_comp {X Y Z} f g := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ funext fun p ↦ ?_
    have hcomp : CategoryTheory.Prod.mkHom (f ≫ g) (𝟙 (Discrete.mk p)) =
        CategoryTheory.Prod.mkHom f (𝟙 (Discrete.mk p)) ≫
          CategoryTheory.Prod.mkHom g (𝟙 (Discrete.mk p)) := by
      ext <;> simp
    exact congrArg (fun φ ↦ (ConcreteCategory.hom φ) (s p))
      (hcomp ▸ K.map_comp (CategoryTheory.Prod.mkHom f (𝟙 (Discrete.mk p)))
        (CategoryTheory.Prod.mkHom g (𝟙 (Discrete.mk p))))

/-- Dependent-product right adjoint functor $\forall_{\mathcal{A}} :
((Wᵒᵖ \times \mathrm{Discrete}\,A) ⥤ \mathbf{Set}) \to (Wᵒᵖ ⥤ \mathbf{Set})$ taking a family `K` to
`forallAtomsObj K` (L790–799). -/
def forallAtomsFunctor (W : Type u) [Category.{u} W] (A : Type u) :
    (Wᵒᵖ × Discrete A ⥤ Type u) ⥤ (Wᵒᵖ ⥤ Type u) where
  obj K := forallAtomsObj K
  map {K₁ K₂} η :=
    { app := fun X ↦ ↾fun (s : (forallAtomsObj K₁).obj X) (p : A) ↦
        η.app (X, Discrete.mk p) (s p)
      naturality := fun {X Y} f ↦
        ConcreteCategory.hom_ext _ _ fun s ↦ funext fun p ↦
          NatTrans.naturality_apply η (CategoryTheory.Prod.mkHom f (𝟙 (Discrete.mk p))) (s p) }

@[simp]
lemma forallAtomsFunctor_obj_obj (W : Type u) [Category.{u} W] (A : Type u)
    (K : Wᵒᵖ × Discrete A ⥤ Type u) (X : Wᵒᵖ) :
    ((forallAtomsFunctor W A).obj K).obj X = ∀ p : A, K.obj (X, Discrete.mk p) := rfl

@[simp]
lemma forallAtomsFunctor_obj_map_apply (W : Type u) [Category.{u} W] (A : Type u)
    (K : Wᵒᵖ × Discrete A ⥤ Type u) {X Y : Wᵒᵖ} (f : X ⟶ Y)
    (s : ∀ p : A, K.obj (X, Discrete.mk p)) (p : A) :
    dsimp% ((forallAtomsFunctor W A).obj K).map f s p =
      K.map (CategoryTheory.Prod.mkHom f (𝟙 (Discrete.mk p))) (s p) := rfl

@[simp]
lemma forallAtomsFunctor_map_app_apply (W : Type u) [Category.{u} W] (A : Type u)
    {K₁ K₂ : Wᵒᵖ × Discrete A ⥤ Type u} (η : K₁ ⟶ K₂) (X : Wᵒᵖ)
    (s : ∀ p : A, K₁.obj (X, Discrete.mk p)) (p : A) :
    dsimp% ((forallAtomsFunctor W A).map η).app X s p = η.app (X, Discrete.mk p) (s p) := rfl

/-- Adjunction $\Delta_{\mathcal{A}} \dashv \forall_{\mathcal{A}}$ over the discrete category of
atoms `Discrete A` (Section 3, L786–799). -/
def deltaAtomsAdjunction (W : Type u) [Category.{u} W] (A : Type u) :
    deltaAtomsFunctor W A ⊣ forallAtomsFunctor W A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun H K ↦
        { toFun := fun η ↦
            { app := fun X ↦
                (↾fun (x : H.obj X) (p : A) ↦ η.app (X, Discrete.mk p) x :
                  H.obj X ⟶ ((forallAtomsFunctor W A).obj K).obj X)
              naturality := fun {X Y} f ↦
                ConcreteCategory.hom_ext _ _ fun x ↦ funext fun p ↦
                  NatTrans.naturality_apply η
                    (CategoryTheory.Prod.mkHom f (𝟙 (Discrete.mk p))) x }
          invFun := fun θ ↦
            { app := fun x ↦ ↾fun (h : H.obj x.1) ↦
                (θ.app x.1 h : ∀ p : A, K.obj (x.1, Discrete.mk p)) x.2.as
              naturality := fun {x y} f ↦ by
                rcases x with ⟨X, ⟨p⟩⟩
                rcases y with ⟨Y, ⟨q⟩⟩
                rcases f with ⟨f₁, f₂⟩
                have hpq : p = q := Discrete.eq_of_hom f₂
                subst hpq
                have hf₂ : f₂ = 𝟙 (Discrete.mk p) := Subsingleton.elim _ _
                subst hf₂
                refine ConcreteCategory.hom_ext _ _ fun h ↦ ?_
                have hnat := NatTrans.naturality_apply θ f₁ h
                exact congrArg (fun (g : ∀ a : A, K.obj (Y, Discrete.mk a)) ↦ g p) hnat }
          left_inv := fun _ ↦ NatTrans.ext (funext fun ⟨_, ⟨_⟩⟩ ↦
            ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
          right_inv := fun _ ↦ NatTrans.ext (funext fun _ ↦
            ConcreteCategory.hom_ext _ _ fun _ ↦ funext fun _ ↦ rfl) }
      homEquiv_naturality_left_symm := fun _ _ ↦ NatTrans.ext (funext fun ⟨_, ⟨_⟩⟩ ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
      homEquiv_naturality_right := fun _ _ ↦ NatTrans.ext (funext fun _ ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦ funext fun _ ↦ rfl) }

end PresheafRightAdjoints

/-! ### Full Subcategories $\mathcal{W}'$, $\mathcal{W}_{\mathcal{B}}$, and
$\mathcal{W}_{\mathcal{B}, Q}$ -/

section WorldSubcategories

variable {A : Type u}

/-- A full subcategory `P : ObjectProperty (BaseCtx A)` of $\mathcal{W}$ is upward-closed under
world morphisms (i.e., closed under arbitrary incoming morphisms `w' ⟶ w` in $\mathcal{W}$, meaning
base extensions `w.base ⊆ w'.base` and arbitrary contexts `w'.ctx`). -/
def IsUpwardClosedWorldProp (P : ObjectProperty (BaseCtx A)) : Prop :=
  ∀ ⦃w w' : BaseCtx A⦄, (w' ⟶ w) → P w → P w'

/-- The full world property $\top$ selecting all objects of $\mathcal{W}$. -/
abbrev topWorldProp (A : Type u) : ObjectProperty (BaseCtx A) := fun _ ↦ True

/-- `topWorldProp A` is upward-closed under all incoming morphisms in $\mathcal{W}$. -/
theorem isUpwardClosedWorldProp_top (A : Type u) : IsUpwardClosedWorldProp (topWorldProp A) :=
  fun _ _ _ _ ↦ trivial

/-- Object property defining the full subcategory $\mathcal{W}_{\mathcal{B}}$ of worlds `(C, Q)`
whose base extends `B` (`B ⊆ C`, L850–853). -/
def extWorldProp (B : Base A) : ObjectProperty (BaseCtx A) :=
  fun w ↦ B ⊆ w.base

@[simp]
lemma extWorldProp_iff {B : Base A} {w : BaseCtx A} :
    extWorldProp B w ↔ B ⊆ w.base := Iff.rfl

/-- `extWorldProp B` ($\mathcal{W}_{\mathcal{B}}$) is upward-closed under all incoming morphisms in
$\mathcal{W}$, since `f : w' ⟶ w` carries `w.base ⊆ w'.base`. -/
theorem isUpwardClosedWorldProp_extWorldProp (B : Base A) :
    IsUpwardClosedWorldProp (extWorldProp B) :=
  fun _ _ f hw ↦ hw.trans (BaseCtx.Hom.le_base f)

/-- The full subcategory $\mathcal{W}_{\mathcal{B}}$ of `BaseCtx A` consisting of worlds `(C, Q)`
with `B ⊆ C`. -/
abbrev ExtWorldCat (B : Base A) : Type u := (extWorldProp B).FullSubcategory

/-- Object property defining the fixed-context full subcategory $\mathcal{W}_{\mathcal{B}, (Y:Q)}$
of worlds `(C, P)` with `B ⊆ C` and `P = Q` (`\label{lemma:logCompl}`, L1763). -/
def extWorldCtxProp (B : Base A) (Q : List A) : ObjectProperty (BaseCtx A) :=
  fun w ↦ B ⊆ w.base ∧ w.ctx = Q

@[simp]
lemma extWorldCtxProp_iff {B : Base A} {Q : List A} {w : BaseCtx A} :
    extWorldCtxProp B Q w ↔ B ⊆ w.base ∧ w.ctx = Q := Iff.rfl

/-- The full subcategory $\mathcal{W}_{\mathcal{B}, (Y:Q)}$ of `BaseCtx A`. -/
abbrev ExtWorldCtxCat (B : Base A) (Q : List A) : Type u := (extWorldCtxProp B Q).FullSubcategory

/-- Restriction of a presheaf `F : (BaseCtx A)ᵒᵖ ⥤ Type u` to a full subcategory `P.FullSubcategory`
(denoted $F^{\mathcal{W}'}$ in Section 3, L854–857). -/
def restrictPresheaf (P : ObjectProperty (BaseCtx A)) (F : (BaseCtx A)ᵒᵖ ⥤ Type u) :
    (P.FullSubcategory)ᵒᵖ ⥤ Type u :=
  P.ι.op ⋙ F

@[simp]
lemma restrictPresheaf_obj (P : ObjectProperty (BaseCtx A)) (F : (BaseCtx A)ᵒᵖ ⥤ Type u)
    (w : (P.FullSubcategory)ᵒᵖ) :
    (restrictPresheaf P F).obj w = F.obj (op w.unop.obj) := rfl

@[simp]
lemma restrictPresheaf_map (P : ObjectProperty (BaseCtx A)) (F : (BaseCtx A)ᵒᵖ ⥤ Type u)
    {w₁ w₂ : (P.FullSubcategory)ᵒᵖ} (f : w₁ ⟶ w₂) :
    (restrictPresheaf P F).map f = F.map f.unop.hom.op := rfl

end WorldSubcategories

/-! ### Interpretation Functor $\llbracket \phi \rrbracket$ -/

section InterpretationFunctor

variable {A : Type u}

/-- Atomic interpretation presheaf $\llbracket p \rrbracket : \mathcal{W}^{\mathrm{op}} \to
\mathbf{Set}$: at `w = (B, P)`, sections are atomic derivations
`BaseDeriv B P p`, and morphism action is simultaneous substitution. -/
def semAtom (p : A) : (BaseCtx A)ᵒᵖ ⥤ Type u where
  obj w := BaseDeriv w.unop.base w.unop.ctx p
  map {w₁ w₂} f := ↾fun d ↦
    (d.mono (BaseCtx.Hom.le_base f.unop)).subst (BaseCtx.Hom.substMap f.unop)
  map_id w := by
    ext d
    change (d.mono Set.Subset.rfl).subst (fun v ↦ .var v) = d
    rw [BaseDeriv.mono_refl, BaseDeriv.subst_id]
  map_comp {w₁ w₂ w₃} f g := by
    ext d
    change (d.mono ((BaseCtx.Hom.le_base f.unop).trans (BaseCtx.Hom.le_base g.unop))).subst
        (fun v ↦ ((BaseCtx.Hom.substMap f.unop v).mono
          (BaseCtx.Hom.le_base g.unop)).subst (BaseCtx.Hom.substMap g.unop)) =
      (((d.mono (BaseCtx.Hom.le_base f.unop)).subst (BaseCtx.Hom.substMap f.unop)).mono
        (BaseCtx.Hom.le_base g.unop)).subst (BaseCtx.Hom.substMap g.unop)
    rw [BaseDeriv.mono_subst, BaseDeriv.subst_subst, ← BaseDeriv.mono_trans]

@[simp]
lemma semAtom_obj (p : A) (w : (BaseCtx A)ᵒᵖ) :
    (semAtom p).obj w = BaseDeriv w.unop.base w.unop.ctx p := rfl

@[simp]
lemma semAtom_map_apply (p : A) {w₁ w₂ : (BaseCtx A)ᵒᵖ} (f : w₁ ⟶ w₂)
    (d : BaseDeriv w₁.unop.base w₁.unop.ctx p) :
    dsimp% (semAtom p).map f d =
      (d.mono (BaseCtx.Hom.le_base f.unop)).subst (BaseCtx.Hom.substMap f.unop) := rfl

/-- Indexed product presheaf $\prod_{p : A} K_p$ over atomic propositions in any presheaf category
`Wᵒᵖ ⥤ Type u`. -/
def forallAtoms {W : Type u} [Category.{u} W] (K : A → (Wᵒᵖ ⥤ Type u)) : Wᵒᵖ ⥤ Type u where
  obj w := ∀ p : A, (K p).obj w
  map {w₁ w₂} f := ↾fun s p ↦ (K p).map f (s p)
  map_id w := by
    ext s p
    simp
  map_comp f g := by
    ext s p
    simp

@[simp]
lemma forallAtoms_obj {W : Type u} [Category.{u} W] (K : A → (Wᵒᵖ ⥤ Type u)) (w : Wᵒᵖ) :
    (forallAtoms K).obj w = ∀ p : A, (K p).obj w := rfl

@[simp]
lemma forallAtoms_map_apply {W : Type u} [Category.{u} W] (K : A → (Wᵒᵖ ⥤ Type u))
    {w₁ w₂ : Wᵒᵖ} (f : w₁ ⟶ w₂) (s : ∀ p : A, (K p).obj w₁) (p : A) :
    dsimp% (forallAtoms K).map f s p = (K p).map f (s p) := rfl

/-- Bundling an atom-indexed family `K : A → (Wᵒᵖ ⥤ Type u)` as a functor
`Wᵒᵖ × Discrete A ⥤ Type u`. -/
def atomFamilyFunctor {W : Type u} [Category.{u} W] (K : A → (Wᵒᵖ ⥤ Type u)) :
    Wᵒᵖ × Discrete A ⥤ Type u where
  obj x := (K x.2.as).obj x.1
  map {x y} f :=
    have hpq : x.2.as = y.2.as := Discrete.eq_of_hom f.2
    hpq ▸ (K x.2.as).map f.1
  map_id x := by
    change (K x.2.as).map (𝟙 x.1) = 𝟙 _
    exact (K x.2.as).map_id x.1
  map_comp {x y z} f g := by
    rcases x with ⟨X, ⟨p⟩⟩
    rcases y with ⟨Y, ⟨q⟩⟩
    rcases z with ⟨Z, ⟨r⟩⟩
    rcases f with ⟨f₁, f₂⟩
    rcases g with ⟨g₁, g₂⟩
    have hpq : p = q := Discrete.eq_of_hom f₂
    have hqr : q = r := Discrete.eq_of_hom g₂
    subst hpq hqr
    exact (K p).map_comp f₁ g₁

/-- Natural isomorphism identifying `forallAtoms K` with `(forallAtomsFunctor W A).obj
(atomFamilyFunctor K)`. -/
def forallAtomsIsoForallAtomsFunctor {W : Type u} [Category.{u} W] (K : A → (Wᵒᵖ ⥤ Type u)) :
    forallAtoms K ≅ (forallAtomsFunctor W A).obj (atomFamilyFunctor K) :=
  NatIso.ofComponents
    (fun X ↦
      { hom := (↾fun (s : ∀ p : A, (K p).obj X) (p : A) ↦ s p :
          (forallAtoms K).obj X ⟶ ((forallAtomsFunctor W A).obj (atomFamilyFunctor K)).obj X)
        inv := (↾fun (s : ∀ p : A, (K p).obj X) (p : A) ↦ s p :
          ((forallAtomsFunctor W A).obj (atomFamilyFunctor K)).obj X ⟶ (forallAtoms K).obj X) })
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ funext fun _ ↦ rfl)

/-- Sandqvist's second-order disjunction constructor
$\sigma_{\mathrm{At}}(F, G) = \prod_{p : A} ((F \Rightarrow \mathrm{At}(p)) \Rightarrow
((G \Rightarrow \mathrm{At}(p)) \Rightarrow \mathrm{At}(p)))$ in any presheaf category
`Wᵒᵖ ⥤ Type u` relative to an atomic assignment `At : A → (Wᵒᵖ ⥤ Type u)` (L822–824, L1401–1405).
-/
def sandqvistOr {W : Type u} [Category.{u} W] (At : A → (Wᵒᵖ ⥤ Type u))
    (F G : Wᵒᵖ ⥤ Type u) : Wᵒᵖ ⥤ Type u :=
  forallAtoms fun p ↦ ((F.functorHom (At p)).functorHom ((G.functorHom (At p)).functorHom (At p)))

/-- Interpretation functor $\llbracket \phi \rrbracket : \mathcal{W}^{\mathrm{op}} \to \mathbf{Set}$
defined by structural recursion on `φ : IntFormula A`. -/
def semObj : IntFormula A → ((BaseCtx A)ᵒᵖ ⥤ Type u)
  | .var p => semAtom p
  | .bot => forallAtoms semAtom
  | .and φ ψ => semObj φ ⊗ semObj ψ
  | .imp φ ψ => (semObj φ).functorHom (semObj ψ)
  | .or φ ψ => sandqvistOr semAtom (semObj φ) (semObj ψ)

@[simp]
lemma semObj_var (p : A) : semObj (IntFormula.var p) = semAtom p := rfl

@[simp]
lemma semObj_bot : semObj (IntFormula.bot : IntFormula A) = forallAtoms semAtom := rfl

@[simp]
lemma semObj_and (φ ψ : IntFormula A) : semObj (φ.and ψ) = (semObj φ ⊗ semObj ψ) := rfl

@[simp]
lemma semObj_imp (φ ψ : IntFormula A) :
    semObj (φ.imp ψ) = (semObj φ).functorHom (semObj ψ) := rfl

@[simp]
lemma semObj_or (φ ψ : IntFormula A) :
    semObj (φ.or ψ) = sandqvistOr semAtom (semObj φ) (semObj ψ) := rfl

/-- Structural lemma (Section 4, L1291–1300): for every `φ ψ : IntFormula A`, conjunction in
`semObj` is the presheaf product `semObj φ ⊗ semObj ψ`. -/
def semObjAndIso (φ ψ : IntFormula A) :
    semObj (φ.and ψ) ≅ semObj φ ⊗ semObj ψ :=
  Iso.refl _

/-- Structural lemma (Section 4, L1291–1300): for every `φ ψ : IntFormula A`, implication in
`semObj` is the categorical internal hom `(ihom (semObj φ)).obj (semObj ψ)`. -/
def semObjImpIso (φ ψ : IntFormula A) :
    semObj (φ.imp ψ) ≅ (ihom (semObj φ)).obj (semObj ψ) :=
  Iso.refl _

/-- Structural lemma (`\label{def:int-func}`, L825–826): `semObj .bot` is isomorphic to
`∀_A (atomFamilyFunctor semAtom)`. -/
def semObjBotIsoForallAtoms :
    semObj (IntFormula.bot : IntFormula A) ≅
      (forallAtomsFunctor (BaseCtx A) A).obj (atomFamilyFunctor semAtom) :=
  forallAtomsIsoForallAtomsFunctor semAtom

/-- Structural lemma (`\label{def:int-func}`, L822–824): `semObj (φ.or ψ)` is isomorphic to
`∀_A` applied to the two-variable functor `(w, p) ↦ ((semObj φ ⊃ semAtom p) ⊃ (semObj ψ ⊃ semAtom p)
⊃ semAtom p)(w)`. -/
def semObjOrIsoForallAtoms (φ ψ : IntFormula A) :
    semObj (φ.or ψ) ≅
      (forallAtomsFunctor (BaseCtx A) A).obj
        (atomFamilyFunctor fun p ↦
          (((semObj φ).functorHom (semAtom p)).functorHom
            (((semObj ψ).functorHom (semAtom p)).functorHom (semAtom p)))) :=
  forallAtomsIsoForallAtomsFunctor _

/-- Presheaf interpretation $\llbracket \Gamma \rrbracket$ of an ordered list of formulas `Γ`
via iterated binary products with terminal unit `𝟙_` for `[]`. -/
def semList : List (IntFormula A) → ((BaseCtx A)ᵒᵖ ⥤ Type u)
  | [] => 𝟙_ ((BaseCtx A)ᵒᵖ ⥤ Type u)
  | φ :: Γ => semObj φ ⊗ semList Γ

@[simp]
lemma semList_nil : semList ([] : List (IntFormula A)) = 𝟙_ ((BaseCtx A)ᵒᵖ ⥤ Type u) := rfl

@[simp]
lemma semList_cons (φ : IntFormula A) (Γ : List (IntFormula A)) :
    semList (φ :: Γ) = (semObj φ ⊗ semList Γ) := rfl

/-- Presheaf interpretation of an atomic context `P : List A` as `semList (P.map .var)`. -/
def semAtomList (P : List A) : (BaseCtx A)ᵒᵖ ⥤ Type u :=
  semList (P.map IntFormula.var)

/-- Presheaf interpretation $\llbracket \Gamma \rrbracket$ of a `Set (IntFormula A)` as the
pointwise dependent product `w ↦ ∀ γ ∈ Γ, (semObj γ).obj w`. -/
def semSet (Γ : Set (IntFormula A)) : (BaseCtx A)ᵒᵖ ⥤ Type u where
  obj w := ∀ γ : Γ, (semObj γ.1).obj w
  map {w₁ w₂} f := ↾fun s γ ↦ (semObj γ.1).map f (s γ)
  map_id w := by
    ext s γ
    simp
  map_comp f g := by
    ext s γ
    simp

@[simp]
lemma semSet_obj (Γ : Set (IntFormula A)) (w : (BaseCtx A)ᵒᵖ) :
    (semSet Γ).obj w = ∀ γ : Γ, (semObj γ.1).obj w := rfl

@[simp]
lemma semSet_map_apply (Γ : Set (IntFormula A)) {w₁ w₂ : (BaseCtx A)ᵒᵖ} (f : w₁ ⟶ w₂)
    (s : ∀ γ : Γ, (semObj γ.1).obj w₁) (γ : Γ) :
    dsimp% (semSet Γ).map f s γ = (semObj γ.1).map f (s γ) := rfl

/-- Presheaf interpretation $\llbracket \Gamma_0 \rrbracket$ of a finite set `Γ₀ : Finset` via
`semSet ↑Γ₀`. -/
abbrev semFinset (Γ₀ : Finset (IntFormula A)) : (BaseCtx A)ᵒᵖ ⥤ Type u :=
  semSet (↑Γ₀ : Set (IntFormula A))

/-- Canonical projection `semSet Γ ⟶ semObj φ` when `φ ∈ Γ`. -/
def semSetProj {Γ : Set (IntFormula A)} {φ : IntFormula A} (hφ : φ ∈ Γ) :
    semSet Γ ⟶ semObj φ where
  app w := ↾fun (s : ∀ γ : Γ, (semObj γ.1).obj w) ↦ s ⟨φ, hφ⟩

@[simp]
lemma semSetProj_app {Γ : Set (IntFormula A)} {φ : IntFormula A} (hφ : φ ∈ Γ)
    (w : (BaseCtx A)ᵒᵖ) (s : ∀ γ : Γ, (semObj γ.1).obj w) :
    dsimp% (semSetProj hφ).app w s = s ⟨φ, hφ⟩ := rfl

/-- Canonical morphism `semSet Γ ⟶ semList L` whenever every formula in `L` belongs to `Γ`. -/
def semSetToSemList {Γ : Set (IntFormula A)} :
    ∀ {L : List (IntFormula A)}, (∀ ψ ∈ L, ψ ∈ Γ) → (semSet Γ ⟶ semList L)
  | [], _ =>
      { app := fun _ ↦ ↾fun _ ↦ PUnit.unit
        naturality := fun _ _ _ ↦ rfl }
  | φ :: _, hL =>
      CartesianMonoidalCategory.lift
        (semSetProj (hL φ List.mem_cons_self))
        (semSetToSemList fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem φ hψ))

/-- Componentwise map extracting a `semSet {ψ | ψ ∈ L}` section from a `semList L` section by
selecting the first occurrence in `L`. -/
noncomputable def semListToSemSetApp :
    ∀ (L : List (IntFormula A)) (w : (BaseCtx A)ᵒᵖ),
      (semList L).obj w → ∀ γ : {ψ // ψ ∈ L}, (semObj γ.1).obj w
  | [], _, _, ⟨_, hmem⟩ => nomatch hmem
  | φ :: L, w, x, ⟨ψ, hmem⟩ => by
      classical
      exact if h : ψ = φ then
        cast (congrArg (fun θ ↦ (semObj θ).obj w) h.symm) x.1
      else
        semListToSemSetApp L w x.2 ⟨ψ, (List.mem_cons.mp hmem).resolve_left h⟩

lemma semListToSemSetApp_naturality :
    ∀ (L : List (IntFormula A)) {w₁ w₂ : (BaseCtx A)ᵒᵖ} (f : w₁ ⟶ w₂)
      (x : (semList L).obj w₁) (γ : {ψ // ψ ∈ L}),
      semListToSemSetApp L w₂ ((semList L).map f x) γ =
        (semObj γ.1).map f (semListToSemSetApp L w₁ x γ)
  | [], _, _, _, _, ⟨_, hmem⟩ => nomatch hmem
  | φ :: L, _, _, f, x, ⟨ψ, hmem⟩ => by
      classical
      dsimp only [semListToSemSetApp]
      by_cases h : ψ = φ
      · subst h
        simp only [↓reduceDIte, cast_eq]
        rfl
      · simp only [h, ↓reduceDIte]
        exact semListToSemSetApp_naturality L f x.2 ⟨ψ, (List.mem_cons.mp hmem).resolve_left h⟩

/-- Canonical morphism `semList L ⟶ semSet {ψ | ψ ∈ L}` selecting the first occurrence of each
formula in `L`. -/
noncomputable def semListToSemSet (L : List (IntFormula A)) :
    semList L ⟶ semSet {ψ | ψ ∈ L} where
  app w := (↾(semListToSemSetApp L w) : (semList L).obj w ⟶ (semSet {ψ | ψ ∈ L}).obj w)
  naturality {_ _} f := ConcreteCategory.hom_ext _ _ fun x ↦
    funext fun γ ↦ semListToSemSetApp_naturality L f x γ

/-- Restricted interpretation $\llbracket \phi \rrbracket^{\mathcal{W}'}$ on any full subcategory
`P.FullSubcategory` (L854–857). -/
abbrev semRestrict (P : ObjectProperty (BaseCtx A)) (φ : IntFormula A) :
    (P.FullSubcategory)ᵒᵖ ⥤ Type u :=
  restrictPresheaf P (semObj φ)

/-- Restricted list-context interpretation $\llbracket L \rrbracket^{\mathcal{W}'}$. -/
abbrev semListRestrict (P : ObjectProperty (BaseCtx A)) (L : List (IntFormula A)) :
    (P.FullSubcategory)ᵒᵖ ⥤ Type u :=
  restrictPresheaf P (semList L)

/-- Restricted set-context interpretation $\llbracket \Gamma \rrbracket^{\mathcal{W}'}$. -/
abbrev semSetRestrict (P : ObjectProperty (BaseCtx A)) (Γ : Set (IntFormula A)) :
    (P.FullSubcategory)ᵒᵖ ⥤ Type u :=
  restrictPresheaf P (semSet Γ)

/-- Crucial upward-closure commutation isomorphism: when `P` is upward-closed under incoming
morphisms in $\mathcal{W}$ (such as $\mathcal{W}$ itself or $\mathcal{W}_{\mathcal{B}}$), the
restricted exponential `restrictPresheaf P (F.functorHom G)` is naturally isomorphic to the
intrinsic presheaf exponential `(restrictPresheaf P F).functorHom (restrictPresheaf P G)` on
`(P.FullSubcategory)ᵒᵖ`. -/
def restrictFunctorHomIso {P : ObjectProperty (BaseCtx A)} (hP : IsUpwardClosedWorldProp P)
    (F G : (BaseCtx A)ᵒᵖ ⥤ Type u) :
    restrictPresheaf P (F.functorHom G) ≅
      (restrictPresheaf P F).functorHom (restrictPresheaf P G) :=
  NatIso.ofComponents
    (fun W ↦
      { hom := ↾fun (α : (F.functorHom G).obj (op W.unop.obj)) ↦
          ({ app := fun V f ↦ α.app (op V.unop.obj) f.unop.hom.op
             naturality := fun {V₁ V₂} g f ↦ α.naturality g.unop.hom.op f.unop.hom.op } :
            ((restrictPresheaf P F).functorHom (restrictPresheaf P G)).obj W)
        inv := ↾fun (β : ((restrictPresheaf P F).functorHom (restrictPresheaf P G)).obj W) ↦
          ({ app := fun Y f ↦
               let YP : P.FullSubcategory := ⟨Y.unop, hP f.unop W.unop.property⟩
               let fP : W ⟶ op YP := (ObjectProperty.homMk f.unop).op
               β.app (op YP) fP
             naturality := fun {Y₁ Y₂} g f ↦ by
               let Y₁P : P.FullSubcategory := ⟨Y₁.unop, hP f.unop W.unop.property⟩
               let Y₂P : P.FullSubcategory := ⟨Y₂.unop, hP (g.unop ≫ f.unop) W.unop.property⟩
               let fP : W ⟶ op Y₁P := (ObjectProperty.homMk f.unop).op
               let gP : op Y₁P ⟶ op Y₂P := (ObjectProperty.homMk g.unop).op
               exact β.naturality gP fP } :
            (F.functorHom G).obj (op W.unop.obj))
        hom_inv_id := TypeCat.Hom.ext (TypeCat.Fun.ext
          (funext fun _ ↦ Functor.functorHom_ext fun _ _ ↦ rfl))
        inv_hom_id := TypeCat.Hom.ext (TypeCat.Fun.ext
          (funext fun _ ↦ Functor.functorHom_ext fun _ _ ↦ rfl)) })
    (fun _ ↦ TypeCat.Hom.ext (TypeCat.Fun.ext
      (funext fun _ ↦ Functor.functorHom_ext fun _ _ ↦ rfl)))

/-- Upward-closed subcategories commute with `semObj` implication (`semRestrict P (φ.imp ψ) ≅
(semRestrict P φ).functorHom (semRestrict P ψ)`). -/
def semRestrictImpIso {P : ObjectProperty (BaseCtx A)} (hP : IsUpwardClosedWorldProp P)
    (φ ψ : IntFormula A) :
    semRestrict P (φ.imp ψ) ≅ (semRestrict P φ).functorHom (semRestrict P ψ) :=
  restrictFunctorHomIso hP (semObj φ) (semObj ψ)

/-- Currying equivalence on an upward-closed full subcategory `P`: natural transformations
`H ⊗ restrictPresheaf P F ⟶ restrictPresheaf P G` correspond bijectively to natural transformations
`H ⟶ restrictPresheaf P (F.functorHom G)`. -/
def restrictCurryEquiv {P : ObjectProperty (BaseCtx A)} (hP : IsUpwardClosedWorldProp P)
    (H : (P.FullSubcategory)ᵒᵖ ⥤ Type u) (F G : (BaseCtx A)ᵒᵖ ⥤ Type u) :
    (H ⊗ restrictPresheaf P F ⟶ restrictPresheaf P G) ≃
      (H ⟶ restrictPresheaf P (F.functorHom G)) :=
  ((β_ H (restrictPresheaf P F)).homCongr (Iso.refl _)).trans <|
    (FunctorToTypes.functorHomEquiv (restrictPresheaf P F) H (restrictPresheaf P G)).symm.trans <|
      (Iso.refl H).homCongr (restrictFunctorHomIso hP F G).symm

end InterpretationFunctor

/-! ### Categorical Base-Extension Validity -/

section CatValidity

variable {A : Type u}

/-- Categorical base-extension validity relative to a base `B` for a `Set` of hypotheses `Γ`
(L846–858): existence of a natural
transformation $\eta_{\mathcal{B}} : \llbracket \Gamma \rrbracket^{\mathcal{W}_{\mathcal{B}}} \to
\llbracket \phi \rrbracket^{\mathcal{W}_{\mathcal{B}}}$. -/
def CatBValid (B : Base A) (Γ : Set (IntFormula A)) (φ : IntFormula A) : Prop :=
  Nonempty (semSetRestrict (extWorldProp B) Γ ⟶ semRestrict (extWorldProp B) φ)

lemma catBValid_def (B : Base A) (Γ : Set (IntFormula A)) (φ : IntFormula A) :
    CatBValid B Γ φ =
      Nonempty (semSetRestrict (extWorldProp B) Γ ⟶ semRestrict (extWorldProp B) φ) := rfl

@[simp, grind =]
lemma catBValid_iff {B : Base A} {Γ : Set (IntFormula A)} {φ : IntFormula A} :
    CatBValid B Γ φ ↔
      Nonempty (semSetRestrict (extWorldProp B) Γ ⟶ semRestrict (extWorldProp B) φ) := Iff.rfl

/-- List-context presentation of categorical base-extension validity relative to `B`. -/
def CatBValidList (B : Base A) (L : List (IntFormula A)) (φ : IntFormula A) : Prop :=
  Nonempty (semListRestrict (extWorldProp B) L ⟶ semRestrict (extWorldProp B) φ)

lemma catBValidList_def (B : Base A) (L : List (IntFormula A)) (φ : IntFormula A) :
    CatBValidList B L φ =
      Nonempty (semListRestrict (extWorldProp B) L ⟶ semRestrict (extWorldProp B) φ) := rfl

/-- Categorical base-extension validity $\Gamma \models \phi$:
existence of a natural transformation $\eta : \llbracket \Gamma \rrbracket \to \llbracket \phi
\rrbracket$ over $\mathcal{W}$. -/
def CatValid (Γ : Set (IntFormula A)) (φ : IntFormula A) : Prop :=
  Nonempty (semSet Γ ⟶ semObj φ)

lemma catValid_def (Γ : Set (IntFormula A)) (φ : IntFormula A) :
    CatValid Γ φ = Nonempty (semSet Γ ⟶ semObj φ) := rfl

@[simp, grind =]
lemma catValid_iff {Γ : Set (IntFormula A)} {φ : IntFormula A} :
    CatValid Γ φ ↔ Nonempty (semSet Γ ⟶ semObj φ) := Iff.rfl

/-- List-context presentation of global categorical base-extension validity. -/
def CatValidList (L : List (IntFormula A)) (φ : IntFormula A) : Prop :=
  Nonempty (semList L ⟶ semObj φ)

lemma catValidList_def (L : List (IntFormula A)) (φ : IntFormula A) :
    CatValidList L φ = Nonempty (semList L ⟶ semObj φ) := rfl

@[simp, grind =]
lemma catValidList_iff {L : List (IntFormula A)} {φ : IntFormula A} :
    CatValidList L φ ↔ Nonempty (semList L ⟶ semObj φ) := Iff.rfl

/-- Equivalence between `CatValid Γ φ` on $\mathcal{W}$ and `CatBValid ∅ Γ φ` on
$\mathcal{W}_{\emptyset}$ (L848: "Soundness and completeness then arise by considering the empty
base"). -/
theorem catValid_iff_catBValid_empty {Γ : Set (IntFormula A)} {φ : IntFormula A} :
    CatValid Γ φ ↔ CatBValid (∅ : Base A) Γ φ := by
  refine ⟨fun ⟨η⟩ ↦ ⟨Functor.whiskerLeft (extWorldProp (∅ : Base A)).ι.op η⟩, fun ⟨η⟩ ↦ ?_⟩
  refine ⟨{ app := fun w ↦ η.app (op ⟨w.unop, Set.empty_subset _⟩)
            naturality := fun {w₁ w₂} f ↦ ?_ }⟩
  let f' : (op ⟨w₁.unop, Set.empty_subset _⟩ : ((extWorldProp (∅ : Base A)).FullSubcategory)ᵒᵖ) ⟶
      op ⟨w₂.unop, Set.empty_subset _⟩ := (ObjectProperty.homMk f.unop).op
  exact η.naturality f'

/-- Equivalence between `CatValid {ψ | ψ ∈ L} φ` and `CatValidList L φ` for any finite list `L`. -/
theorem catValidList_iff_catValid {L : List (IntFormula A)} {φ : IntFormula A} :
    CatValidList L φ ↔ CatValid {ψ | ψ ∈ L} φ :=
  ⟨fun ⟨η⟩ ↦ ⟨semSetToSemList (fun _ h ↦ h) ≫ η⟩,
   fun ⟨η⟩ ↦ ⟨semListToSemSet L ≫ η⟩⟩

/-- Equivalence between `CatBValidList B L φ` and `CatBValid B {ψ | ψ ∈ L} φ` for any base `B` and
finite list `L`. -/
theorem catBValidList_iff_catBValid {B : Base A} {L : List (IntFormula A)} {φ : IntFormula A} :
    CatBValidList B L φ ↔ CatBValid B {ψ | ψ ∈ L} φ :=
  ⟨fun ⟨η⟩ ↦ ⟨Functor.whiskerLeft (extWorldProp B).ι.op (semSetToSemList (fun _ h ↦ h)) ≫ η⟩,
   fun ⟨η⟩ ↦ ⟨Functor.whiskerLeft (extWorldProp B).ι.op (semListToSemSet L) ≫ η⟩⟩

end CatValidity

end Papers.arxiv_2302_09031
