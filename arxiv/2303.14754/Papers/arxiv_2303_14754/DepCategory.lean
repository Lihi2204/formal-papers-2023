module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Categories with dependent
   arrows", arXiv:2303.14754 (v1), https://arxiv.org/abs/2303.14754. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2303_14754/README.md.
-/

public import Papers.arxiv_2303_14754.FamCategory
public import Papers.arxiv_2303_14754.FamExamples
public import Papers.arxiv_2303_14754.FamSigma

/-!
# Categories with Dependent Arrows

Formalization of Section 4 of Iosif Petrakis, "Categories with dependent arrows"
(`arXiv:2303.14754v1`): `dep`-categories, transport and smallness/largeness predicates for
dependent arrows, canonical examples (trivial dependent arrows, dependent functions in `Type` and
`Topology.BishopSet`, alternative plain dependent arrows in `Topology.BishopSet`, and dependent
arrows of constant families), the induced `dep`-category structure of dependent objects (global
sections) on any `(fam, Σ)`-category with its constant-family comparison, and the `dHom`-presheaf
and category of dependent arrows.

## Main declarations

- `Papers.arxiv_2303_14754.DepCategory`: `dep`-category structure extending `FamCategory` with
  dependent arrows `dHom`, application `dApp`, and strict `HEq` axioms `dApp_id` and `dApp_comp`,
  plus `dHomTransport`, `dApp_id_eq`, `dApp_comp_eq`, `dHomTransport_dApp`, `TotalDep`,
  `IsLocallySmallDep`, `IsSmallDep`, and `IsLargeDep`.
- `Papers.arxiv_2303_14754.DepCategory.trivial`, `Papers.arxiv_2303_14754.DepCategory.types`,
  `Papers.arxiv_2303_14754.DepCategory.bishSet`,
  `Papers.arxiv_2303_14754.DepCategory.bishSetPlain`,
  `Papers.arxiv_2303_14754.DepCategory.const`,
  `Papers.arxiv_2303_14754.witness_bishSet_boolFin2_depArrow`: canonical `dep`-category
  structures on a `FamCategory`, `Type u`, `Topology.BishopSet.{u}` (with and without transport
  maps), and any category `C`, plus a concrete `BishopSetFamily.boolFin2` witness.
- `Papers.arxiv_2303_14754.FamSigmaCategory.DependentObj`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.DependentObj.app`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.toDepCategory`,
  `Papers.arxiv_2303_14754.witness_commRing_int_dependentObj`: dependent objects (global
  sections) of a `(fam, Σ)`-category, its induced `dep`-category structure, and a concrete
  `FamSigmaCategory.commRing ℤ` witness.
- `Papers.arxiv_2303_14754.DepCategory.constDependentObjEquiv`: bijection identifying
  constant-family dependent arrows `(a ⟶ b)` with dependent objects of
  `FamSigmaCategory.const C`, compatible with application.
- `Papers.arxiv_2303_14754.DepCategory.presheaf`,
  `Papers.arxiv_2303_14754.DepCategory.CatOfElements`,
  `Papers.arxiv_2303_14754.DepCategory.CatOfElements.forget`,
  `Papers.arxiv_2303_14754.DepCategory.CatOfElements.instFaithfulForget`,
  `Papers.arxiv_2303_14754.DepCategory.CatOfElements.equivOpElements`: the `dHom`-presheaf on
  `(D.toFamCategory.CatOfElements)ᵒᵖ`, the category of dependent arrows `dHom(C)`, its faithful
  forgetful projection to `fHom(C)`, and its equivalence with `(D.presheaf.Elements)ᵒᵖ`.

## Source correspondence

- Definition 4.1 (`arXiv:2303.14754v1`, Section 4):
  `Papers.arxiv_2303_14754.DepCategory`, `Papers.arxiv_2303_14754.DepCategory.dHomTransport`,
  `Papers.arxiv_2303_14754.DepCategory.TotalDep`,
  `Papers.arxiv_2303_14754.DepCategory.IsLocallySmallDep`,
  `Papers.arxiv_2303_14754.DepCategory.IsSmallDep`,
  `Papers.arxiv_2303_14754.DepCategory.IsLargeDep`.
- Example 4.2 (`arXiv:2303.14754v1`, Section 4):
  `Papers.arxiv_2303_14754.DepCategory.trivial`.
- Example 4.3 (`arXiv:2303.14754v1`, Section 4):
  `Papers.arxiv_2303_14754.DepCategory.types`, `Papers.arxiv_2303_14754.DepCategory.bishSet`,
  `Papers.arxiv_2303_14754.witness_bishSet_boolFin2_depArrow`.
- Example 4.4 (`arXiv:2303.14754v1`, Section 4):
  `Papers.arxiv_2303_14754.DepCategory.bishSetPlain`.
- Example 4.5 (`arXiv:2303.14754v1`, Section 4):
  `Papers.arxiv_2303_14754.DepCategory.const`.
- Theorem 4.6 (`arXiv:2303.14754v1`, Section 4):
  `Papers.arxiv_2303_14754.FamSigmaCategory.DependentObj`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.DependentObj.subtypeEquiv`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.DependentObj.app`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.DependentObj.app_comp_sigmaMap`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.DependentObj.app_comp_pr₁`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.DependentObj.app_id_eq`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.DependentObj.app_id_heq`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.DependentObj.app_comp_eq`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.DependentObj.app_comp_heq`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.toDepCategory`,
  `Papers.arxiv_2303_14754.witness_commRing_int_dependentObj`.
- Example 4.7 (`arXiv:2303.14754v1`, Section 4):
  `Papers.arxiv_2303_14754.DepCategory.constDependentObjEquiv`,
  `Papers.arxiv_2303_14754.DepCategory.constDependentObjEquiv_apply_app`,
  `Papers.arxiv_2303_14754.DepCategory.constDependentObjEquiv_symm_app`.
- Definition 4.8 (`arXiv:2303.14754v1`, Section 4):
  `Papers.arxiv_2303_14754.DepCategory.presheaf`,
  `Papers.arxiv_2303_14754.DepCategory.CatOfElements`,
  `Papers.arxiv_2303_14754.DepCategory.CatOfElements.forget`,
  `Papers.arxiv_2303_14754.DepCategory.CatOfElements.instFaithfulForget`,
  `Papers.arxiv_2303_14754.DepCategory.CatOfElements.equivOpElements`.
-/

public section

namespace Papers.arxiv_2303_14754

open CategoryTheory Opposite PaperLib PaperLib.Topology
open scoped Papers.arxiv_2303_14754

universe w w' v u

/-! ### 1. Categories with Dependent Arrows -/

/-- A `dep`-category structure on a category `C` extends a `FamCategory` structure with a type
`dHom l` of dependent arrows over each family-arrow `l : fHom a` and an application operation
`dApp : dHom l → (b ⟶ a) → dHom (comp l f)` satisfying `(dep₁) dApp Φ (𝟙 a) ≍ Φ` and
`(dep₂) dApp Φ (g ≫ f) ≍ dApp (dApp Φ f) g`. -/
structure DepCategory (C : Type u) [Category.{v} C] : Type (max u v (w + 1) (w' + 1))
    extends FamCategory.{w} C where
  /-- The type of dependent arrows over `(a, λ)` for `λ : fHom a`. -/
  dHom : ∀ {a : C}, fHom a → Type w'
  /-- Application `Φ(f)` of a dependent arrow `Φ : dHom l` to a morphism `f : b ⟶ a`. -/
  dApp : ∀ {a b : C} {l : fHom a}, dHom l → (f : b ⟶ a) → dHom (comp l f)
  /-- Strict identity law `(dep₁)`: `Φ(𝟙 a) ≍ Φ`. -/
  dApp_id : ∀ {a : C} {l : fHom a} (Φ : dHom l), dApp Φ (𝟙 a) ≍ Φ := by cat_disch
  /-- Strict associativity law `(dep₂)`: `Φ(g ≫ f) ≍ (Φ(f))(g)`. -/
  dApp_comp : ∀ {a b c : C} {l : fHom a} (Φ : dHom l) (f : b ⟶ a) (g : c ⟶ b),
    dApp Φ (g ≫ f) ≍ dApp (dApp Φ f) g := by cat_disch

namespace DepCategory

section Basic

variable {C : Type u} [Category.{v} C]

/-- Transport of a dependent arrow along an equality `l₁ = l₂` of family-arrows over `a : C`. -/
@[expose]
def dHomTransport (D : DepCategory.{w, w'} C) {a : C} {l₁ l₂ : D.fHom a} (h : l₁ = l₂) :
    D.dHom l₁ → D.dHom l₂ :=
  fun Φ ↦ h ▸ Φ

/-- Transporting a dependent arrow along `rfl` is the identity. -/
@[simp]
lemma dHomTransport_rfl (D : DepCategory.{w, w'} C) {a : C} {l : D.fHom a} (Φ : D.dHom l) :
    D.dHomTransport rfl Φ = Φ :=
  rfl

/-- Iterated transport along equalities `l₁ = l₂` and `l₂ = l₃` equals transport along the
composite equality `l₁.trans l₂`. -/
@[simp]
lemma dHomTransport_trans (D : DepCategory.{w, w'} C) {a : C} {l₁ l₂ l₃ : D.fHom a}
    (h₁ : l₁ = l₂) (h₂ : l₂ = l₃) (Φ : D.dHom l₁) :
    D.dHomTransport h₂ (D.dHomTransport h₁ Φ) = D.dHomTransport (h₁.trans h₂) Φ := by
  subst h₁
  subst h₂
  rfl

/-- Transporting a dependent arrow preserves it up to `HEq`. -/
lemma dHomTransport_heq (D : DepCategory.{w, w'} C) {a : C} {l₁ l₂ : D.fHom a}
    (h : l₁ = l₂) (Φ : D.dHom l₁) : D.dHomTransport h Φ ≍ Φ := by
  subst h
  rfl

/-- Equality of transported dependent arrows from `HEq`. -/
lemma dHomTransport_eq_of_heq (D : DepCategory.{w, w'} C) {a : C} {l₁ l₂ : D.fHom a}
    (h : l₁ = l₂) {Φ : D.dHom l₁} {Ψ : D.dHom l₂} (hheq : Φ ≍ Ψ) :
    D.dHomTransport h Φ = Ψ := by
  subst h
  exact eq_of_heq hheq

/-- Equivalence between transported equality and `HEq` of dependent arrows over equal
family-arrows. -/
lemma dHomTransport_eq_iff_heq (D : DepCategory.{w, w'} C) {a : C} {l₁ l₂ : D.fHom a}
    (h : l₁ = l₂) (Φ : D.dHom l₁) (Ψ : D.dHom l₂) :
    D.dHomTransport h Φ = Ψ ↔ Φ ≍ Ψ := by
  subst h
  exact heq_iff_eq.symm

/-- Transported form of the identity law `(dep₁)`: `Φ(𝟙 a)` transported along `comp_id l`
equals `Φ`. -/
@[simp]
lemma dApp_id_eq (D : DepCategory.{w, w'} C) {a : C} {l : D.fHom a} (Φ : D.dHom l) :
    D.dHomTransport (D.comp_id l) (D.dApp Φ (𝟙 a)) = Φ :=
  D.dHomTransport_eq_of_heq (D.comp_id l) (D.dApp_id Φ)

/-- Transported form of the associativity law `(dep₂)`: `Φ(g ≫ f)` transported along
`comp_assoc l f g` equals `(Φ(f))(g)`. -/
@[simp]
lemma dApp_comp_eq (D : DepCategory.{w, w'} C) {a b c : C} {l : D.fHom a}
    (Φ : D.dHom l) (f : b ⟶ a) (g : c ⟶ b) :
    D.dHomTransport (D.comp_assoc l f g) (D.dApp Φ (g ≫ f)) = D.dApp (D.dApp Φ f) g :=
  D.dHomTransport_eq_of_heq (D.comp_assoc l f g) (D.dApp_comp Φ f g)

/-- Application commutes with `dHomTransport` along equal family-arrows. -/
lemma dHomTransport_dApp (D : DepCategory.{w, w'} C) {a b : C} {l₁ l₂ : D.fHom a}
    (h : l₁ = l₂) (Φ : D.dHom l₁) (g : b ⟶ a) :
    D.dHomTransport (congrArg (fun l ↦ D.comp l g) h) (D.dApp Φ g) =
      D.dApp (D.dHomTransport h Φ) g := by
  subst h
  rfl

/-- Pushing `dHomTransport` outside `dApp`. -/
@[simp]
lemma dApp_dHomTransport (D : DepCategory.{w, w'} C) {a b : C} {l₁ l₂ : D.fHom a}
    (h : l₁ = l₂) (Φ : D.dHom l₁) (g : b ⟶ a) :
    D.dApp (D.dHomTransport h Φ) g =
      D.dHomTransport (congrArg (fun l ↦ D.comp l g) h) (D.dApp Φ g) := by
  subst h
  rfl

/-- The total collection `C₃ := Σ (a : C) (λ : D.fHom a), D.dHom λ` of all dependent arrows
of `D`. -/
abbrev TotalDep (D : DepCategory.{w, w'} C) : Type (max u w w') :=
  Σ (a : C) (l : D.fHom a), D.dHom l

/-- A `dep`-structure is locally small (relative to `Type v`) when each `D.dHom l` is
`v`-small. -/
def IsLocallySmallDep (D : DepCategory.{w, w'} C) : Prop :=
  ∀ (a : C) (l : D.fHom a), Small.{v} (D.dHom l)

/-- Characterization of `DepCategory.IsLocallySmallDep`. -/
@[simp, grind =]
theorem isLocallySmallDep_iff (D : DepCategory.{w, w'} C) :
    D.IsLocallySmallDep ↔ ∀ (a : C) (l : D.fHom a), Small.{v} (D.dHom l) :=
  Iff.rfl

/-- A `dep`-structure is small (relative to `Type v`) when the total collection `D.TotalDep` is
`v`-small. -/
def IsSmallDep (D : DepCategory.{w, w'} C) : Prop :=
  Small.{v} D.TotalDep

/-- Characterization of `DepCategory.IsSmallDep`. -/
@[simp, grind =]
theorem isSmallDep_iff (D : DepCategory.{w, w'} C) :
    D.IsSmallDep ↔ Small.{v} D.TotalDep :=
  Iff.rfl

/-- A `dep`-structure is large (relative to `Type v`) when the total collection `D.TotalDep` is
not `v`-small (a proper class). -/
def IsLargeDep (D : DepCategory.{w, w'} C) : Prop :=
  ¬ D.IsSmallDep

/-- Characterization of `DepCategory.IsLargeDep`. -/
@[simp, grind =]
theorem isLargeDep_iff (D : DepCategory.{w, w'} C) :
    D.IsLargeDep ↔ ¬ D.IsSmallDep :=
  Iff.rfl

end Basic

/-! ### 2. Canonical Examples of `dep`-Categories -/

section Examples

/-- Trivial `dep`-category structure on any `FamCategory`: `dHom _ := PUnit` and
`dApp _ _ := PUnit.unit`. -/
@[expose, simps toFamCategory dHom dApp]
def trivial {C : Type u} [Category.{v} C] (F : FamCategory.{w} C) : DepCategory.{w, 0} C where
  toFamCategory := F
  dHom _ := PUnit
  dApp _ _ := PUnit.unit
  dApp_id Φ := by cases Φ; exact HEq.rfl
  dApp_comp _ _ _ := HEq.rfl

/-- Canonical `dep`-category structure on `Type u` extending `FamCategory.types`:
`dHom l := ∀ i : I, l i` and `dApp x f := fun j ↦ x (f j)`. -/
@[expose, simps toFamCategory dHom dApp]
def types : DepCategory.{max u (v + 1), max u v} (Type u) where
  toFamCategory := FamCategory.types.{v, u}
  dHom l := ∀ i, l i
  dApp x f := fun j ↦ x (f j)
  dApp_id _ := HEq.rfl
  dApp_comp _ _ _ := HEq.rfl

/-- Canonical `dep`-category structure on `Topology.BishopSet.{u}` extending
`FamCategory.bishSet`: dependent arrows over `l : BishopSetFamily.{v, u} I` are dependent
functions preserving transport maps. -/
@[expose, simps toFamCategory dHom dApp]
def bishSet : DepCategory.{max u (v + 1), max u v} Topology.BishopSet.{u} where
  toFamCategory := FamCategory.bishSet.{v, u}
  dHom {I} l :=
    { x : ∀ i : I, l.fiber i // ∀ {i j : I} (h : i ≈ j), l.transport h (x i) ≈ x j }
  dApp x f := ⟨fun j ↦ x.1 (f.toFun j), fun h ↦ x.2 (f.map_rel h)⟩
  dApp_id _ := HEq.rfl
  dApp_comp _ _ _ := HEq.rfl

/-- Alternative plain `dep`-category structure on `Topology.BishopSet.{u}` without transport
maps, extending `FamCategory.bishSetPlain`: `dHom l := ∀ i : I, (l i).carrier` and
`dApp x f := fun j ↦ x (f.toFun j)`. -/
@[expose, simps toFamCategory dHom dApp]
def bishSetPlain : DepCategory.{max u (v + 1), max u v} Topology.BishopSet.{u} where
  toFamCategory := FamCategory.bishSetPlain.{v, u}
  dHom l := ∀ i, (l i).carrier
  dApp x f := fun j ↦ x (f.toFun j)
  dApp_id _ := HEq.rfl
  dApp_comp _ _ _ := HEq.rfl

/-- Constant-family `dep`-category structure on any category `C` extending `FamCategory.const C`:
`dHom {a} b := (a ⟶ b)` and `dApp f g := g ≫ f`. -/
@[expose, simps toFamCategory dHom dApp]
def const (C : Type u) [Category.{v} C] : DepCategory.{u, v} C where
  toFamCategory := FamCategory.const C
  dHom {a} b := (a ⟶ b)
  dApp f g := g ≫ f
  dApp_id f := heq_of_eq (Category.id_comp f)
  dApp_comp f g h := heq_of_eq (Category.assoc h g f)

end Examples

end DepCategory

/-- Non-degenerate witness: `DepCategory.bishSet` admits a dependent arrow over the non-discrete
type-changing family `BishopSetFamily.boolFin2` sending `false ↦ true` and
`true ↦ (1 : Fin 2)`. -/
theorem witness_bishSet_boolFin2_depArrow :
    ∃ Φ : (DepCategory.bishSet.{0, 0}).dHom BishopSetFamily.boolFin2,
      Φ.1 false = true ∧ Φ.1 true = (1 : Fin 2) :=
  ⟨⟨fun b ↦ Bool.rec true (1 : Fin 2) b, fun {i j} _ ↦ by cases i <;> cases j <;> rfl⟩,
    rfl, rfl⟩

/-! ### 3. Dependent Objects of `(fam, Σ)`-Categories -/

namespace FamSigmaCategory

section DependentObj

variable {C : Type u} [Category.{v} C]

/-- A dependent object (or global section) over `(a, λ)` in a `(fam, Σ)`-category `FS` is a
section morphism `φ : a ⟶ FS.sigmaObj a l` of `FS.pr₁ a l`. -/
@[ext]
structure DependentObj (FS : FamSigmaCategory.{w} C) {a : C} (l : FS.fHom a) : Type v where
  /-- The underlying section morphism `φ : a ⟶ ∑_a λ`. -/
  hom : a ⟶ FS.sigmaObj a l
  /-- Section condition `φ ≫ pr₁^{a, λ} = 𝟙 a`. -/
  comp_pr₁ : hom ≫ FS.pr₁ a l = 𝟙 a := by cat_disch

attribute [scoped simp] DependentObj.comp_pr₁

namespace DependentObj

/-- Associativity form of `DependentObj.comp_pr₁`. -/
@[simp]
lemma comp_pr₁_assoc {FS : FamSigmaCategory.{w} C} {a b : C} {l : FS.fHom a}
    (φ : FS.DependentObj l) (g : a ⟶ b) :
    φ.hom ≫ FS.pr₁ a l ≫ g = g := by
  rw [← Category.assoc, φ.comp_pr₁, Category.id_comp]

/-- Equivalence between `FS.DependentObj l` and the subtype
`{ φ : a ⟶ FS.sigmaObj a l // φ ≫ FS.pr₁ a l = 𝟙 a }`. -/
@[expose, simps]
def subtypeEquiv (FS : FamSigmaCategory.{w} C) {a : C} (l : FS.fHom a) :
    FS.DependentObj l ≃ { φ : a ⟶ FS.sigmaObj a l // φ ≫ FS.pr₁ a l = 𝟙 a } where
  toFun φ := ⟨φ.hom, φ.comp_pr₁⟩
  invFun φ := ⟨φ.1, φ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma eqRec_hom {FS : FamSigmaCategory.{w} C} {a : C} {l₁ l₂ : FS.fHom a}
    (h : l₁ = l₂) (φ : FS.DependentObj l₁) :
    (h ▸ φ).hom = φ.hom ≫ eqToHom (congrArg (FS.sigmaObj a) h) := by
  subst h
  simp

private lemma eqRec_heq {FS : FamSigmaCategory.{w} C} {a : C} {l₁ l₂ : FS.fHom a}
    (h : l₁ = l₂) (φ : FS.DependentObj l₁) : h ▸ φ ≍ φ := by
  subst h
  rfl

/-- Application `φ(f)` of a dependent object `φ : FS.DependentObj l` to `f : b ⟶ a`, induced
by the universal property of the Sigma pullback square `FS.isPullback l f`. -/
noncomputable def app {FS : FamSigmaCategory.{w} C} {a b : C} {l : FS.fHom a}
    (φ : FS.DependentObj l) (f : b ⟶ a) : FS.DependentObj (FS.comp l f) where
  hom := (FS.isPullback l f).lift (f ≫ φ.hom) (𝟙 b) (by simp)
  comp_pr₁ := (FS.isPullback l f).lift_snd _ _ _

/-- Pullback upper-triangle identity for dependent-object application:
`(φ.app f).hom ≫ FS.sigmaMap l f = f ≫ φ.hom`. -/
@[reassoc (attr := simp)]
lemma app_comp_sigmaMap {FS : FamSigmaCategory.{w} C} {a b : C} {l : FS.fHom a}
    (φ : FS.DependentObj l) (f : b ⟶ a) :
    (φ.app f).hom ≫ FS.sigmaMap l f = f ≫ φ.hom :=
  (FS.isPullback l f).lift_fst _ _ _

/-- Section identity for dependent-object application:
`(φ.app f).hom ≫ FS.pr₁ b (FS.comp l f) = 𝟙 b`. -/
@[reassoc]
lemma app_comp_pr₁ {FS : FamSigmaCategory.{w} C} {a b : C} {l : FS.fHom a}
    (φ : FS.DependentObj l) (f : b ⟶ a) :
    (φ.app f).hom ≫ FS.pr₁ b (FS.comp l f) = 𝟙 b :=
  (φ.app f).comp_pr₁

/-- Transported identity law `(dep₁)` for dependent objects:
`FS.comp_id l ▸ φ.app (𝟙 a) = φ`. -/
lemma app_id_eq {FS : FamSigmaCategory.{w} C} {a : C} {l : FS.fHom a}
    (φ : FS.DependentObj l) : FS.comp_id l ▸ φ.app (𝟙 a) = φ := by
  ext
  rw [eqRec_hom, ← FS.sigmaMap_id l, app_comp_sigmaMap, Category.id_comp]

/-- Heterogeneous identity law `(dep₁)` for dependent objects: `φ.app (𝟙 a) ≍ φ`. -/
lemma app_id_heq {FS : FamSigmaCategory.{w} C} {a : C} {l : FS.fHom a}
    (φ : FS.DependentObj l) : φ.app (𝟙 a) ≍ φ :=
  (eqRec_heq (FS.comp_id l) (φ.app (𝟙 a))).symm.trans (heq_of_eq φ.app_id_eq)

/-- Transported associativity law `(dep₂)` for dependent objects:
`FS.comp_assoc l f g ▸ φ.app (g ≫ f) = (φ.app f).app g`. -/
lemma app_comp_eq {FS : FamSigmaCategory.{w} C} {a b c : C} {l : FS.fHom a}
    (φ : FS.DependentObj l) (f : b ⟶ a) (g : c ⟶ b) :
    FS.comp_assoc l f g ▸ φ.app (g ≫ f) = (φ.app f).app g := by
  ext
  rw [eqRec_hom]
  apply (FS.isPullback (FS.comp l f) g).hom_ext
  · rw [app_comp_sigmaMap]
    apply (FS.isPullback l f).hom_ext
    · simp only [Category.assoc]
      rw [← FS.sigmaMap_comp l f g, app_comp_sigmaMap, app_comp_sigmaMap, Category.assoc]
    · simp only [Category.assoc, FS.sigmaMap_comp_pr₁]
      rw [FS.eqToHom_comp_pr₁_assoc (FS.comp_assoc l f g), app_comp_pr₁_assoc, comp_pr₁,
        Category.comp_id]
  · rw [Category.assoc, FS.eqToHom_comp_pr₁ (FS.comp_assoc l f g), app_comp_pr₁, comp_pr₁]

/-- Heterogeneous associativity law `(dep₂)` for dependent objects:
`φ.app (g ≫ f) ≍ (φ.app f).app g`. -/
lemma app_comp_heq {FS : FamSigmaCategory.{w} C} {a b c : C} {l : FS.fHom a}
    (φ : FS.DependentObj l) (f : b ⟶ a) (g : c ⟶ b) :
    φ.app (g ≫ f) ≍ (φ.app f).app g :=
  (eqRec_heq (FS.comp_assoc l f g) (φ.app (g ≫ f))).symm.trans (heq_of_eq (φ.app_comp_eq f g))

end DependentObj

/-- Every `(fam, Σ)`-category `FS` carries a canonical `dep`-category structure with
`dHom l := FS.DependentObj l` and `dApp φ f := φ.app f`. -/
@[expose, simps toFamCategory dHom dApp]
noncomputable def toDepCategory (FS : FamSigmaCategory.{w} C) : DepCategory.{w, v} C where
  toFamCategory := FS.toFamCategory
  dHom l := FS.DependentObj l
  dApp φ f := φ.app f
  dApp_id φ := φ.app_id_heq
  dApp_comp φ f g := φ.app_comp_heq f g

end DependentObj

end FamSigmaCategory

/-- Non-degenerate witness: for every `(a, b) : ℤ × ℤ`,
`(FamSigmaCategory.commRing ℤ).toDepCategory` admits a dependent object (global section of
`pr₁`) with underlying morphism `Multiplicative.ofAdd (-(a * b))`. -/
theorem witness_commRing_int_dependentObj (a b : ℤ) :
    ∃ φ : (FamSigmaCategory.commRing ℤ).toDepCategory.dHom
        (a := SingleObj.star (Multiplicative ℤ)) (a, b),
      φ.hom = Multiplicative.ofAdd (-(a * b)) := by
  refine ⟨{ hom := Multiplicative.ofAdd (-(a * b)), comp_pr₁ := ?_ }, rfl⟩
  change Multiplicative.ofAdd (a * b + -(a * b)) = (1 : Multiplicative ℤ)
  simp

/-! ### 4. Constant-Family Dependent Objects -/

namespace DepCategory

section ConstDependentObj

variable {C : Type u} [Category.{v} C] [Limits.HasBinaryProducts C]

/-- Bijection identifying constant-family dependent arrows `(a ⟶ b)` with dependent objects
`(FamSigmaCategory.const C).DependentObj (a := a) b`. -/
@[expose, simps! apply_hom symm_apply]
noncomputable def constDependentObjEquiv (a b : C) :
    (a ⟶ b) ≃ (FamSigmaCategory.const C).DependentObj (a := a) b where
  toFun f := ⟨Limits.prod.lift (𝟙 a) f, Limits.prod.lift_fst (𝟙 a) f⟩
  invFun φ := φ.hom ≫ Limits.prod.snd
  left_inv f := Limits.prod.lift_snd (𝟙 a) f
  right_inv φ := by
    apply FamSigmaCategory.DependentObj.ext
    dsimp
    let φ₀ : a ⟶ Limits.prod a b := φ.hom
    change Limits.prod.lift (𝟙 a) (φ₀ ≫ Limits.prod.snd) = φ₀
    apply Limits.prod.hom_ext
    · rw [Limits.prod.lift_fst]
      exact φ.comp_pr₁.symm
    · rw [Limits.prod.lift_snd]

/-- `constDependentObjEquiv` intertwines precomposition `g ≫ f` with dependent-object
application `app`. -/
lemma constDependentObjEquiv_apply_app {a b c : C} (f : a ⟶ b) (g : c ⟶ a) :
    constDependentObjEquiv c b (g ≫ f) = (constDependentObjEquiv a b f).app g := by
  apply FamSigmaCategory.DependentObj.ext
  let ψ : c ⟶ Limits.prod c b := ((constDependentObjEquiv a b f).app g).hom
  change Limits.prod.lift (𝟙 c) (g ≫ f) = ψ
  apply Limits.prod.hom_ext
  · rw [Limits.prod.lift_fst]
    exact (((constDependentObjEquiv a b f).app g).comp_pr₁).symm
  · have hsig : ψ ≫ Limits.prod.map g (𝟙 b) = g ≫ Limits.prod.lift (𝟙 a) f :=
      (constDependentObjEquiv a b f).app_comp_sigmaMap g
    have hsnd := congrArg (· ≫ Limits.prod.snd) hsig
    simp only [Category.assoc, Limits.prod.map_snd, Category.comp_id,
      Limits.prod.lift_snd] at hsnd
    rw [Limits.prod.lift_snd, hsnd]

/-- Inverse `constDependentObjEquiv` intertwines dependent-object application `app` with
precomposition `g ≫ _`. -/
lemma constDependentObjEquiv_symm_app {a b c : C}
    (φ : (FamSigmaCategory.const C).DependentObj (a := a) b) (g : c ⟶ a) :
    (φ.app g).hom ≫ Limits.prod.snd = g ≫ (φ.hom ≫ Limits.prod.snd) := by
  let ψ : c ⟶ Limits.prod c b := (φ.app g).hom
  let φ₀ : a ⟶ Limits.prod a b := φ.hom
  have hsig : ψ ≫ Limits.prod.map g (𝟙 b) = g ≫ φ₀ := φ.app_comp_sigmaMap g
  have hsnd := congrArg (· ≫ Limits.prod.snd) hsig
  simp only [Category.assoc, Limits.prod.map_snd, Category.comp_id] at hsnd
  exact hsnd

end ConstDependentObj

/-! ### 5. The `dHom`-Presheaf and Category of Dependent Arrows -/

section CatOfElements

variable {C : Type u} [Category.{v} C]

/-- The `dHom`-presheaf `(D.toFamCategory.CatOfElements)ᵒᵖ ⥤ Type w'` associated to a
`dep`-category `D`, sending `(a, λ)` to `D.dHom λ` and `f : (b, μ) ⟶ (a, λ)` to
`Φ ↦ D.dHomTransport f.comp_eq (D.dApp Φ f.hom)`. -/
@[expose, simps! obj map]
def presheaf (D : DepCategory.{w, w'} C) :
    (D.toFamCategory.CatOfElements)ᵒᵖ ⥤ Type w' where
  obj x := D.dHom x.unop.fam
  map f := TypeCat.ofHom fun Φ ↦ D.dHomTransport f.unop.comp_eq (D.dApp Φ f.unop.hom)
  map_id _ := by
    ext Φ
    exact D.dApp_id_eq Φ
  map_comp f g := by
    ext Φ
    change D.dHomTransport (f ≫ g).unop.comp_eq (D.dApp Φ (g.unop.hom ≫ f.unop.hom)) =
      D.dHomTransport g.unop.comp_eq
        (D.dApp (D.dHomTransport f.unop.comp_eq (D.dApp Φ f.unop.hom)) g.unop.hom)
    rw [D.dApp_dHomTransport, D.dHomTransport_trans, ← D.dApp_comp_eq, D.dHomTransport_trans]

/-- Objects of the category `dHom(C)` of dependent arrows of `D` are pairs `((a, λ), Φ)` with
`(a, λ) : D.toFamCategory.CatOfElements` and `Φ : D.dHom λ`. -/
structure CatOfElements (D : DepCategory.{w, w'} C) : Type (max u w w') where
  /-- The underlying object `(a, λ)` in `D.toFamCategory.CatOfElements`. -/
  obj : D.toFamCategory.CatOfElements
  /-- The dependent arrow `Φ : D.dHom obj.fam`. -/
  dep : D.dHom obj.fam

namespace CatOfElements

/-- Extensionality for objects of `D.CatOfElements`. -/
lemma ext {D : DepCategory.{w, w'} C} {x y : D.CatOfElements} (h₁ : x.obj = y.obj)
    (h₂ : x.dep ≍ y.dep) : x = y := by
  cases x
  cases y
  dsimp at h₁ h₂
  subst h₁
  cases h₂
  rfl

/-- Morphisms `((b, μ), Ψ) ⟶ ((a, λ), Φ)` in `D.CatOfElements` are morphisms
`f : (b, μ) ⟶ (a, λ)` in `D.toFamCategory.CatOfElements` satisfying `Φ(f) = Ψ` up to transport
along `f.comp_eq`. -/
@[ext]
structure Hom {D : DepCategory.{w, w'} C} (x y : D.CatOfElements) : Type v where
  /-- The underlying morphism `(b, μ) ⟶ (a, λ)` in `D.toFamCategory.CatOfElements`. -/
  hom : x.obj ⟶ y.obj
  /-- Compatibility condition `D.dHomTransport hom.comp_eq (D.dApp y.dep hom.hom) = x.dep`. -/
  dep_eq : D.dHomTransport hom.comp_eq (D.dApp y.dep hom.hom) = x.dep := by cat_disch

attribute [scoped simp] Hom.dep_eq

/-- Category instance on `D.CatOfElements` with compatible morphisms in
`D.toFamCategory.CatOfElements`. -/
instance instCategory (D : DepCategory.{w, w'} C) : Category.{v} D.CatOfElements where
  Hom := Hom
  id x := { hom := 𝟙 x.obj, dep_eq := D.dApp_id_eq x.dep }
  comp {x y z} f g :=
    { hom := f.hom ≫ g.hom
      dep_eq := by
        calc
          D.dHomTransport (f.hom ≫ g.hom).comp_eq (D.dApp z.dep (f.hom ≫ g.hom).hom)
          _ = D.dHomTransport f.hom.comp_eq
                (D.dHomTransport (congrArg (fun l ↦ D.comp l f.hom.hom) g.hom.comp_eq)
                  (D.dApp (D.dApp z.dep g.hom.hom) f.hom.hom)) := by
              rw [D.dHomTransport_trans, ← D.dApp_comp_eq, D.dHomTransport_trans]
              rfl
          _ = D.dHomTransport f.hom.comp_eq
                (D.dApp (D.dHomTransport g.hom.comp_eq (D.dApp z.dep g.hom.hom)) f.hom.hom) := by
              rw [D.dApp_dHomTransport]
          _ = x.dep := by
              rw [g.dep_eq, f.dep_eq] }
  id_comp f := by apply Hom.ext; exact Category.id_comp f.hom
  comp_id f := by apply Hom.ext; exact Category.comp_id f.hom
  assoc f g h := by apply Hom.ext; exact Category.assoc f.hom g.hom h.hom

/-- Identity morphism underlying arrow in `D.CatOfElements`. -/
@[simp, grind =]
lemma id_hom {D : DepCategory.{w, w'} C} (x : D.CatOfElements) : (𝟙 x : x ⟶ x).hom = 𝟙 x.obj :=
  rfl

/-- Composite morphism underlying arrow in `D.CatOfElements`. -/
@[simp, grind =]
lemma comp_hom {D : DepCategory.{w, w'} C} {x y z : D.CatOfElements} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- Extensionality for morphisms in `D.CatOfElements`. -/
@[ext]
lemma hom_ext {D : DepCategory.{w, w'} C} {x y : D.CatOfElements} {f g : x ⟶ y}
    (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- Constructor for morphisms in `D.CatOfElements`. -/
@[expose, simps]
def homMk {D : DepCategory.{w, w'} C} {x y : D.CatOfElements} (f : x.obj ⟶ y.obj)
    (hf : D.dHomTransport f.comp_eq (D.dApp y.dep f.hom) = x.dep := by cat_disch) : x ⟶ y :=
  ⟨f, hf⟩

/-- The forgetful projection functor `dHom(C) ⥤ fHom(C)`. -/
@[expose, simps]
def forget (D : DepCategory.{w, w'} C) : D.CatOfElements ⥤ D.toFamCategory.CatOfElements where
  obj x := x.obj
  map f := f.hom

/-- The forgetful projection functor `D.CatOfElements ⥤ D.toFamCategory.CatOfElements` is
faithful. -/
instance instFaithfulForget (D : DepCategory.{w, w'} C) : (forget D).Faithful where
  map_injective h := hom_ext h

/-- Functor from `D.CatOfElements` into `(D.presheaf.Elements)ᵒᵖ`. -/
@[expose, simps!]
def toOpElements (D : DepCategory.{w, w'} C) :
    D.CatOfElements ⥤ (D.presheaf.Elements)ᵒᵖ where
  obj x := op (Functor.elementsMk D.presheaf (op x.obj) x.dep)
  map f := (Functor.Elements.homMk f.hom.op f.dep_eq).op

/-- Functor from `(D.presheaf.Elements)ᵒᵖ` back to `D.CatOfElements`. -/
@[expose, simps]
def fromOpElements (D : DepCategory.{w, w'} C) :
    (D.presheaf.Elements)ᵒᵖ ⥤ D.CatOfElements where
  obj x := ⟨x.unop.obj.unop, x.unop.val⟩
  map f := homMk f.unop.hom.unop f.unop.map_val

/-- Equivalence identifying the category of dependent arrows `dHom(C)` with the opposite of the
category of elements of `D.presheaf : (D.toFamCategory.CatOfElements)ᵒᵖ ⥤ Type w'`. -/
@[expose, simps!]
def equivOpElements (D : DepCategory.{w, w'} C) :
    D.CatOfElements ≌ (D.presheaf.Elements)ᵒᵖ where
  functor := toOpElements D
  inverse := fromOpElements D
  unitIso := NatIso.ofComponents
    (fun x ↦
      { hom := homMk (𝟙 x.obj) (D.dApp_id_eq x.dep)
        inv := homMk (𝟙 x.obj) (D.dApp_id_eq x.dep)
        hom_inv_id := hom_ext (Category.comp_id _)
        inv_hom_id := hom_ext (Category.comp_id _) })
    (fun f ↦ hom_ext ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm))
  counitIso := NatIso.ofComponents
    (fun x ↦ Iso.op
      { hom := Functor.Elements.homMk (𝟙 x.unop.obj) (D.dApp_id_eq x.unop.val)
        inv := Functor.Elements.homMk (𝟙 x.unop.obj) (D.dApp_id_eq x.unop.val)
        hom_inv_id := Functor.Elements.hom_ext (Category.comp_id _)
        inv_hom_id := Functor.Elements.hom_ext (Category.comp_id _) })
    (fun f ↦ Quiver.Hom.unop_inj (Functor.Elements.hom_ext
      ((Category.id_comp f.unop.hom).trans (Category.comp_id f.unop.hom).symm)))
  functor_unitIso_comp _ := Quiver.Hom.unop_inj (Functor.Elements.hom_ext (Category.comp_id _))

end CatOfElements

end CatOfElements

end DepCategory

end Papers.arxiv_2303_14754
