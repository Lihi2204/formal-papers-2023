module

/- Source paper attribution (adapted work):
   Adapted from: Tim Stokes, "Ehresmann-Schein-Nambooripad theorems for classes of biunary
   semigroups", arXiv:2305.08064 (v2), https://arxiv.org/abs/2305.08064.
   Copyright (c) 2023 Tim Stokes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Mathlib.CategoryTheory.EqToHom
public import Papers.arxiv_2305_08064.PrecatSemigroup

/-!
# Object-Free Categories, Categories with Biaction, and Match-Up Characterizations

Object-free small categories, their equivalence with `Papers.arxiv_2305_08064.SmallCategory`,
the restricted
product category ${\mathcal C}(S)$ of a cat-semigroup $S$, categories with biaction, transcription
and Ehresmann biactions, match-up characterizations of `(TC4)` and `(TC4a)`, counterexamples, and
biaction functors following Tim Stokes (`arXiv:2305.08064v2`, Sections 1–3).

## Main declarations

- **Object-free categories & `SmallCategory` bridge**:
  `Papers.arxiv_2305_08064.ObjectFreeCategory`,
  `Papers.arxiv_2305_08064.ObjectFreeCategory.IsIdentity`,
  `Papers.arxiv_2305_08064.ObjectFreeCategory.identities`,
  `Papers.arxiv_2305_08064.ObjectFreeCategory.domId`,
  `Papers.arxiv_2305_08064.ObjectFreeCategory.ranId`,
  `Papers.arxiv_2305_08064.ObjectFreeCategory.comp`,
  `Papers.arxiv_2305_08064.ObjectFreeCategory.toSmallCategory`,
  `Papers.arxiv_2305_08064.ObjectFreeCategory.ofSmallCategory`,
  `Papers.arxiv_2305_08064.ObjectFreeFunctor`,
  `Papers.arxiv_2305_08064.ObjectFreeIso`,
  `Papers.arxiv_2305_08064.ObjectFreeCategory.objectFreeFunctorEquivFunctor`,
  `Papers.arxiv_2305_08064.ObjectFreeCategory.isoOfSmallCategoryToSmallCategory`.
- **Restricted product & cat-semigroup category**: `Papers.arxiv_2305_08064.restrictedComp?`,
  `Papers.arxiv_2305_08064.ObjectFreeCategory.ofCatSemigroup`,
  `Papers.arxiv_2305_08064.exists_objectFreeCategory_restrictedComp?_iff`.
- **Categories with biaction & transcription laws**: `Papers.arxiv_2305_08064.BiactionCategory`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsIdentityClosed`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC3`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC4a`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC4b`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC4`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC5a`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC5b`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTC5`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsTranscription`,
  `Papers.arxiv_2305_08064.BiactionCategory.IsEhresmannBiaction`,
  `Papers.arxiv_2305_08064.BiactionCategory.ofCatSemigroup`,
  `Papers.arxiv_2305_08064.BiactionCategory.factors_eq_iff_isLocalisable`.
- **Match-up characterizations, counterexamples & biaction functors**:
  `Papers.arxiv_2305_08064.SameBiactionElem`,
  `Papers.arxiv_2305_08064.sameBiactionSubsemigroup₁`,
  `Papers.arxiv_2305_08064.sameBiactionSubsemigroup₂`,
  `Papers.arxiv_2305_08064.not_nonempty_sameBiaction_mulEquiv`,
  `Papers.arxiv_2305_08064.ofCatSemigroup_sameBiaction_eq`,
  `Papers.arxiv_2305_08064.BiactionCategory.isTC4_ofCatSemigroup_iff`,
  `Papers.arxiv_2305_08064.BiactionCategory.isLeftMatchUp_iff_ranOp_law_and_isTC4a`,
  `Papers.arxiv_2305_08064.BiactionCategory.isRightMatchUp_iff_domOp_law_and_isTC4b`,
  `Papers.arxiv_2305_08064.TC4aCounterexampleCarrier`,
  `Papers.arxiv_2305_08064.BiactionFunctor`,
  `Papers.arxiv_2305_08064.BiactionFunctor.ofBiunaryHom`.

## Source correspondence

- `main.tex` (`arXiv:2305.08064v2`):
  - Section 1 (`\label{sec:intro}`, lines 68–77, 102–126):
    `Papers.arxiv_2305_08064.ObjectFreeCategory`,
    `Papers.arxiv_2305_08064.ObjectFreeCategory.identities`,
    `Papers.arxiv_2305_08064.ObjectFreeCategory.comp`,
    `Papers.arxiv_2305_08064.ObjectFreeCategory.toSmallCategory`,
    `Papers.arxiv_2305_08064.ObjectFreeCategory.ofSmallCategory`,
    `Papers.arxiv_2305_08064.BiactionCategory.IsTranscription`,
    `Papers.arxiv_2305_08064.BiactionCategory.IsEhresmannBiaction`,
    `Papers.arxiv_2305_08064.BiactionCategory.IsTC5a.isIdentityClosed`,
    `Papers.arxiv_2305_08064.BiactionCategory.IsTC5b.isIdentityClosed`,
    `Papers.arxiv_2305_08064.BiactionCategory.IsTC5.isSome_comp?_leftAct`,
    `Papers.arxiv_2305_08064.BiactionCategory.IsTC5.isSome_comp?_rightAct`,
    `Papers.arxiv_2305_08064.BiactionCategory.isTranscription_ofCatSemigroup_of_isLocalisable`,
    `Papers.arxiv_2305_08064.BiactionCategory.isEhresmannBiaction_ofCatSemigroup_of_isEhresmann`.
  - Section 2.2 (Definition `\label{restr}` and Definition 2.4, lines 184–195):
    `Papers.arxiv_2305_08064.restrictedComp?`,
    `Papers.arxiv_2305_08064.exists_objectFreeCategory_restrictedComp?_iff`,
    `Papers.arxiv_2305_08064.ObjectFreeCategory.ofCatSemigroup`.
  - Section 2.5 (Proposition `\label{match}`, lines 331–341):
    `Papers.arxiv_2305_08064.BiactionCategory.ofCatSemigroup_comp?_mul_domOp`,
    `Papers.arxiv_2305_08064.BiactionCategory.ofCatSemigroup_comp?_ranOp_mul`,
    `Papers.arxiv_2305_08064.BiactionCategory.factors_eq_iff_isLocalisable`.
  - Section 3 (Definitions 3.1–3.2, Example 3.3, Propositions `\label{TC4}` and `\label{TC4a}`,
    inline counterexample, and Definition `\label{funcdef}`, lines 424–520):
    `Papers.arxiv_2305_08064.BiactionCategory`,
    `Papers.arxiv_2305_08064.BiactionCategory.ofCatSemigroup`,
    `Papers.arxiv_2305_08064.SameBiactionElem`,
    `Papers.arxiv_2305_08064.ofCatSemigroup_sameBiaction_eq`,
    `Papers.arxiv_2305_08064.BiactionCategory.isTC4_ofCatSemigroup_iff`,
    `Papers.arxiv_2305_08064.BiactionCategory.isLeftMatchUp_iff_ranOp_law_and_isTC4a`,
    `Papers.arxiv_2305_08064.TC4aCounterexampleCarrier`,
    `Papers.arxiv_2305_08064.BiactionFunctor`,
    `Papers.arxiv_2305_08064.BiactionFunctor.ofBiunaryHom`.

## Formalization Notes

None in the sections formalized by this module (the right match-up law used via
`Papers.arxiv_2305_08064.IsRightMatchUp` incorporates the dual-variable correction documented in
`Papers/arxiv_2305_08064/PrecatSemigroup.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2305_08064
open CategoryTheory
universe u v w

/-! ### 1. Object-Free Small Categories and `SmallCategory` Bridge -/

/-- An *object-free small category* on `C` consists of a partial left-to-right composition `comp?`
together with domain and range operations `domOp` ($D$) and `ranOp` ($R$) obeying `(C1)`–`(C5)`. -/
@[ext] structure ObjectFreeCategory (C : Type u) where
  /-- Partial left-to-right composition $x \circ y$. -/
  comp? : C → C → Option C
  /-- Unary domain operation $D : C \to C$. -/
  domOp : C → C
  /-- Unary range operation $R : C \to C$. -/
  ranOp : C → C
  /-- Left half of `(C1)`: $D(x) \circ x = x$. -/
  comp?_domOp_self : ∀ x : C, comp? (domOp x) x = some x
  /-- Right half of `(C1)`: $x \circ R(x) = x$. -/
  comp?_self_ranOp : ∀ x : C, comp? x (ranOp x) = some x
  /-- Left half of `(C2)`: $R(D(x)) = D(x)$. -/
  ranOp_domOp : ∀ x : C, ranOp (domOp x) = domOp x
  /-- Right half of `(C2)`: $D(R(x)) = R(x)$. -/
  domOp_ranOp : ∀ x : C, domOp (ranOp x) = ranOp x
  /-- `(C3)`: $x \circ y$ is defined if and only if $R(x) = D(y)$. -/
  isSome_comp?_iff : ∀ x y : C, (comp? x y).isSome ↔ ranOp x = domOp y
  /-- `(C4)`: whenever $x \circ y = z$, $D(z) = D(x)$ and $R(z) = R(y)$. -/
  domOp_ranOp_of_comp?_eq_some :
    ∀ {x y z : C}, comp? x y = some z → domOp z = domOp x ∧ ranOp z = ranOp y
  /-- `(C5)`: partial associativity $x \circ (y \circ z) = (x \circ y) \circ z$ whenever defined. -/
  comp?_assoc : ∀ {x y z yz xy xyz₁ xyz₂ : C}, comp? y z = some yz → comp? x yz = some xyz₁ →
    comp? x y = some xy → comp? xy z = some xyz₂ → xyz₁ = xyz₂

namespace ObjectFreeCategory
attribute [local simp, local grind =] comp?_domOp_self comp?_self_ranOp ranOp_domOp domOp_ranOp

section BasicAPI
variable {α : Type u} (C : ObjectFreeCategory α)
/-- Domain of a defined composite: if `comp? x y = some z`, then `domOp z = domOp x`. -/
theorem domOp_of_comp?_eq_some {x y z : α} (h : C.comp? x y = some z) : C.domOp z = C.domOp x :=
  (C.domOp_ranOp_of_comp?_eq_some h).1
/-- Range of a defined composite: if `comp? x y = some z`, then `ranOp z = ranOp y`. -/
theorem ranOp_of_comp?_eq_some {x y z : α} (h : C.comp? x y = some z) : C.ranOp z = C.ranOp y :=
  (C.domOp_ranOp_of_comp?_eq_some h).2
/-- Composability necessary condition: if `comp? x y = some z`, then `ranOp x = domOp y`. -/
theorem ranOp_eq_domOp_of_comp?_eq_some {x y z : α} (h : C.comp? x y = some z) :
    C.ranOp x = C.domOp y := (C.isSome_comp?_iff x y).mp (by simp [h])
@[simp, grind =] theorem domOp_domOp (x : α) : C.domOp (C.domOp x) = C.domOp x :=
  (C.domOp_of_comp?_eq_some (C.comp?_domOp_self x)).symm
@[simp, grind =] theorem ranOp_ranOp (x : α) : C.ranOp (C.ranOp x) = C.ranOp x :=
  (C.ranOp_of_comp?_eq_some (C.comp?_self_ranOp x)).symm
/-- An element `e` of an object-free category `C` is an *identity* ($e \in C^0$) if `domOp e = e`.
-/
def IsIdentity (e : α) : Prop := C.domOp e = e
theorem isIdentity_def (e : α) : C.IsIdentity e = (C.domOp e = e) := rfl
theorem isIdentity_iff {e : α} : C.IsIdentity e ↔ C.domOp e = e := Iff.rfl
/-- The set $C^0 = \{e \in C \mid D(e) = e\}$ of identities of an object-free category `C`. -/
def identities : Set α := {e : α | C.IsIdentity e}
theorem identities_def : C.identities = {e : α | C.IsIdentity e} := rfl
@[simp, grind =] theorem mem_identities_iff {e : α} : e ∈ C.identities ↔ C.IsIdentity e := Iff.rfl
@[simp, grind .] theorem isIdentity_domOp (x : α) : C.IsIdentity (C.domOp x) := C.domOp_domOp x
@[simp, grind .] theorem isIdentity_ranOp (x : α) : C.IsIdentity (C.ranOp x) := C.domOp_ranOp x
@[simp, grind .] theorem coe_isIdentity (e : C.identities) : C.IsIdentity e.1 := e.2
/-- Every identity is fixed by `domOp`. -/
theorem IsIdentity.domOp_eq {C : ObjectFreeCategory α} {e : α} (he : C.IsIdentity e) :
    C.domOp e = e := he
/-- Every identity is fixed by `ranOp`. -/
theorem IsIdentity.ranOp_eq {C : ObjectFreeCategory α} {e : α} (he : C.IsIdentity e) :
    C.ranOp e = e := by rw [← he.domOp_eq, C.ranOp_domOp]
@[simp, grind =] theorem coe_domOp_identities (e : C.identities) : C.domOp e.1 = e.1 := e.2
@[simp, grind =] theorem coe_ranOp_identities (e : C.identities) : C.ranOp e.1 = e.1 := e.2.ranOp_eq
/-- Characterization of identities as elements in the image of `domOp`. -/
theorem isIdentity_iff_exists_domOp {e : α} : C.IsIdentity e ↔ ∃ s : α, C.domOp s = e :=
  ⟨fun he ↦ ⟨e, he⟩, by rintro ⟨s, rfl⟩; exact C.domOp_domOp s⟩
/-- Characterization of identities as elements in the image of `ranOp`. -/
theorem isIdentity_iff_exists_ranOp {e : α} : C.IsIdentity e ↔ ∃ s : α, C.ranOp s = e :=
  ⟨fun he ↦ ⟨e, he.ranOp_eq⟩, by rintro ⟨s, rfl⟩; exact C.domOp_ranOp s⟩
/-- An element `e` is an identity of `C` if and only if `ranOp e = e`. -/
theorem isIdentity_iff_ranOp_eq {e : α} : C.IsIdentity e ↔ C.ranOp e = e :=
  ⟨IsIdentity.ranOp_eq, fun h ↦ by rw [IsIdentity, ← h, C.domOp_ranOp]⟩
/-- Domain of `x` bundled as an element of `C.identities` ($C^0$). -/
def domId (x : α) : C.identities := ⟨C.domOp x, C.domOp_domOp x⟩
theorem domId_def (x : α) : C.domId x = ⟨C.domOp x, C.domOp_domOp x⟩ := rfl
@[simp, grind =] theorem coe_domId (x : α) : (C.domId x : α) = C.domOp x := rfl
/-- Range of `x` bundled as an element of `C.identities` ($C^0$). -/
def ranId (x : α) : C.identities := ⟨C.ranOp x, C.domOp_ranOp x⟩
theorem ranId_def (x : α) : C.ranId x = ⟨C.ranOp x, C.domOp_ranOp x⟩ := rfl
@[simp, grind =] theorem coe_ranId (x : α) : (C.ranId x : α) = C.ranOp x := rfl
@[simp, grind =] theorem domId_coe (e : C.identities) : C.domId e.1 = e := Subtype.ext e.2
@[simp, grind =] theorem ranId_coe (e : C.identities) : C.ranId e.1 = e := Subtype.ext e.2.ranOp_eq
/-- Every identity `e ∈ C⁰` is idempotent under partial composition: `comp? e e = some e`. -/
theorem comp?_self_of_isIdentity {e : α} (he : C.IsIdentity e) : C.comp? e e = some e := by
  simpa [he.domOp_eq] using C.comp?_domOp_self e
@[simp, grind =] theorem comp?_coe_identities_self (e : C.identities) :
    C.comp? e.1 e.1 = some e.1 := C.comp?_self_of_isIdentity e.2
/-- Totalized composition `x ∘ y` of composable arrows satisfying `ranOp x = domOp y`. -/
def comp (x y : α) (h : C.ranOp x = C.domOp y) : α :=
  (C.comp? x y).get ((C.isSome_comp?_iff x y).mpr h)
theorem comp_def (x y : α) (h : C.ranOp x = C.domOp y) :
    C.comp x y h = (C.comp? x y).get ((C.isSome_comp?_iff x y).mpr h) := rfl
/-- When `ranOp x = domOp y`, `comp? x y` evaluates to `some (C.comp x y h)`. -/
theorem comp?_eq_some (x y : α) (h : C.ranOp x = C.domOp y) :
    C.comp? x y = some (C.comp x y h) := (Option.some_get ((C.isSome_comp?_iff x y).mpr h)).symm
/-- `comp? x y = some z` holds iff `ranOp x = domOp y` and `C.comp x y h = z`. -/
theorem comp?_eq_some_iff {x y z : α} :
    C.comp? x y = some z ↔ ∃ h : C.ranOp x = C.domOp y, C.comp x y h = z := by
  refine ⟨fun h ↦ ?_, fun ⟨h, hz⟩ ↦ hz ▸ C.comp?_eq_some x y h⟩
  have hr := C.ranOp_eq_domOp_of_comp?_eq_some h
  exact ⟨hr, Option.some.inj ((C.comp?_eq_some x y hr).symm.trans h)⟩
/-- `comp? x y = none` holds iff `ranOp x ≠ domOp y`. -/
theorem comp?_eq_none_iff {x y : α} : C.comp? x y = none ↔ C.ranOp x ≠ C.domOp y := by
  rw [← Option.not_isSome_iff_eq_none, C.isSome_comp?_iff]
/-- Given `h : ranOp x = domOp y`, `C.comp x y h = z` iff `C.comp? x y = some z`. -/
theorem comp_eq_iff {x y z : α} (h : C.ranOp x = C.domOp y) :
    C.comp x y h = z ↔ C.comp? x y = some z := by rw [C.comp?_eq_some x y h, Option.some.injEq]
@[simp, grind =] theorem domOp_comp (x y : α) (h : C.ranOp x = C.domOp y) :
    C.domOp (C.comp x y h) = C.domOp x := C.domOp_of_comp?_eq_some (C.comp?_eq_some x y h)
@[simp, grind =] theorem ranOp_comp (x y : α) (h : C.ranOp x = C.domOp y) :
    C.ranOp (C.comp x y h) = C.ranOp y := C.ranOp_of_comp?_eq_some (C.comp?_eq_some x y h)
@[simp, grind =] theorem comp_domOp_self (x : α)
    (h : C.ranOp (C.domOp x) = C.domOp x := C.ranOp_domOp x) :
    C.comp (C.domOp x) x h = x := (C.comp_eq_iff h).mpr (C.comp?_domOp_self x)
@[simp, grind =] theorem comp_self_ranOp (x : α) :
    C.comp x (C.ranOp x) (C.domOp_ranOp x).symm = x :=
  (C.comp_eq_iff (C.domOp_ranOp x).symm).mpr (C.comp?_self_ranOp x)
/-- Unconditional `Option.bind` associativity of partial composition in an object-free category. -/
theorem bind_comp?_assoc (x y z : α) :
    (C.comp? y z).bind (C.comp? x ·) = (C.comp? x y).bind (C.comp? · z) := by
  cases hyz : C.comp? y z with
  | none => cases hxy : C.comp? x y with
    | none => rfl
    | some _ => exact (C.comp?_eq_none_iff.mpr (C.ranOp_of_comp?_eq_some hxy ▸
        C.comp?_eq_none_iff.mp hyz)).symm
  | some yz => cases hxy : C.comp? x y with
    | none => exact C.comp?_eq_none_iff.mpr (C.domOp_of_comp?_eq_some hyz ▸
        C.comp?_eq_none_iff.mp hxy)
    | some xy =>
      have h₁ := C.comp?_eq_some x yz
        (C.domOp_of_comp?_eq_some hyz ▸ C.ranOp_eq_domOp_of_comp?_eq_some hxy)
      have h₂ := C.comp?_eq_some xy z
        ((C.ranOp_of_comp?_eq_some hxy).trans (C.ranOp_eq_domOp_of_comp?_eq_some hyz))
      simp only [Option.bind_some, h₁, h₂, Option.some.injEq]
      exact C.comp?_assoc hyz h₁ hxy h₂
/-- Associativity of totalized composition `(x ∘ y) ∘ z = x ∘ (y ∘ z)` for composable triples. -/
theorem comp_assoc (x y z : α) (hxy : C.ranOp x = C.domOp y) (hyz : C.ranOp y = C.domOp z) :
    C.comp (C.comp x y hxy) z (by rw [C.ranOp_comp]; exact hyz) =
      C.comp x (C.comp y z hyz) (by rw [C.domOp_comp]; exact hxy) :=
  (C.comp?_assoc (C.comp?_eq_some y z hyz)
    (C.comp?_eq_some x (C.comp y z hyz) (by rw [C.domOp_comp]; exact hxy))
    (C.comp?_eq_some x y hxy)
    (C.comp?_eq_some (C.comp x y hxy) z (by rw [C.ranOp_comp]; exact hyz))).symm
end BasicAPI
end ObjectFreeCategory

/-- A functor between object-free small categories preserves domain, range, and partial composites.
-/
structure ObjectFreeFunctor {α : Type u} {β : Type v}
    (C₁ : ObjectFreeCategory α) (C₂ : ObjectFreeCategory β) where
  /-- Underlying function on arrows. -/
  toFun : α → β
  /-- Preservation of `domOp`. -/
  map_domOp' : ∀ x : α, toFun (C₁.domOp x) = C₂.domOp (toFun x)
  /-- Preservation of `ranOp`. -/
  map_ranOp' : ∀ x : α, toFun (C₁.ranOp x) = C₂.ranOp (toFun x)
  /-- Preservation of defined partial composites. -/
  map_comp?' : ∀ {x y z : α}, C₁.comp? x y = some z →
    C₂.comp? (toFun x) (toFun y) = some (toFun z)

namespace ObjectFreeFunctor
section API
variable {α : Type u} {β : Type v} {γ : Type w}
  {C₁ : ObjectFreeCategory α} {C₂ : ObjectFreeCategory β} {C₃ : ObjectFreeCategory γ}
/-- Coercion of an `ObjectFreeFunctor` to a function via `FunLike`. -/
instance instFunLike : FunLike (ObjectFreeFunctor C₁ C₂) α β where
  coe F := F.toFun
  coe_injective F G h := by cases F; cases G; congr
@[simp] theorem toFun_eq_coe (F : ObjectFreeFunctor C₁ C₂) : F.toFun = F := rfl
/-- Two `ObjectFreeFunctor`s are equal if they agree on all arrows. -/
@[ext] theorem ext {F G : ObjectFreeFunctor C₁ C₂} (h : ∀ x : α, F x = G x) : F = G :=
  DFunLike.ext F G h
@[simp, grind =] theorem map_domOp (F : ObjectFreeFunctor C₁ C₂) (x : α) :
    F (C₁.domOp x) = C₂.domOp (F x) := F.map_domOp' x
@[simp, grind =] theorem map_ranOp (F : ObjectFreeFunctor C₁ C₂) (x : α) :
    F (C₁.ranOp x) = C₂.ranOp (F x) := F.map_ranOp' x
@[simp, grind .] theorem map_isIdentity (F : ObjectFreeFunctor C₁ C₂) {e : α}
    (he : C₁.IsIdentity e) : C₂.IsIdentity (F e) := by
  rw [C₂.isIdentity_iff, ← F.map_domOp, he.domOp_eq]
/-- Every bundled identity of `C₁` maps to an identity of `C₂`. -/
@[grind .] theorem map_coe_isIdentity (F : ObjectFreeFunctor C₁ C₂) (e : C₁.identities) :
    C₂.IsIdentity (F e.1) := F.map_isIdentity e.2
/-- Induced map on bundled identities `C₁.identities → C₂.identities`. -/
def mapId (F : ObjectFreeFunctor C₁ C₂) (e : C₁.identities) : C₂.identities :=
  ⟨F e.1, F.map_isIdentity e.2⟩
theorem mapId_def (F : ObjectFreeFunctor C₁ C₂) (e : C₁.identities) :
    F.mapId e = ⟨F e.1, F.map_isIdentity e.2⟩ := rfl
@[simp, grind =] theorem coe_mapId (F : ObjectFreeFunctor C₁ C₂) (e : C₁.identities) :
    (F.mapId e : β) = F e.1 := rfl
@[simp, grind =] theorem mapId_domId (F : ObjectFreeFunctor C₁ C₂) (x : α) :
    F.mapId (C₁.domId x) = C₂.domId (F x) := Subtype.ext (F.map_domOp x)
@[simp, grind =] theorem mapId_ranId (F : ObjectFreeFunctor C₁ C₂) (x : α) :
    F.mapId (C₁.ranId x) = C₂.ranId (F x) := Subtype.ext (F.map_ranOp x)
/-- Preservation of defined partial composites. -/
theorem map_comp? (F : ObjectFreeFunctor C₁ C₂) {x y z : α} (h : C₁.comp? x y = some z) :
    C₂.comp? (F x) (F y) = some (F z) := F.map_comp?' h
@[simp, grind =] theorem map_comp (F : ObjectFreeFunctor C₁ C₂) (x y : α)
    (h : C₁.ranOp x = C₁.domOp y) :
    F (C₁.comp x y h) = C₂.comp (F x) (F y) (by rw [← F.map_ranOp, ← F.map_domOp, h]) :=
  ((C₂.comp_eq_iff _).mpr (F.map_comp? (C₁.comp?_eq_some x y h))).symm
variable (C₁) in
/-- Identity functor on an object-free category `C₁`. -/
def id : ObjectFreeFunctor C₁ C₁ := ⟨_root_.id, fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ h⟩
variable (C₁) in
theorem id_def : ObjectFreeFunctor.id C₁ = ⟨_root_.id, fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ h⟩ := rfl
@[simp] theorem coe_id : ⇑(ObjectFreeFunctor.id C₁) = _root_.id := rfl
@[simp, grind =] theorem id_apply (x : α) : ObjectFreeFunctor.id C₁ x = x := rfl
/-- Composition of `ObjectFreeFunctor`s. -/
def comp (G : ObjectFreeFunctor C₂ C₃) (F : ObjectFreeFunctor C₁ C₂) : ObjectFreeFunctor C₁ C₃ :=
  ⟨G ∘ F, fun x ↦ by simp, fun x ↦ by simp, fun h ↦ G.map_comp? (F.map_comp? h)⟩
theorem comp_def (G : ObjectFreeFunctor C₂ C₃) (F : ObjectFreeFunctor C₁ C₂) :
    (G.comp F : α → γ) = G ∘ F := rfl
@[simp] theorem coe_comp (G : ObjectFreeFunctor C₂ C₃) (F : ObjectFreeFunctor C₁ C₂) :
    ⇑(G.comp F) = G ∘ F := rfl
@[simp, grind =] theorem comp_apply (G : ObjectFreeFunctor C₂ C₃) (F : ObjectFreeFunctor C₁ C₂)
    (x : α) : G.comp F x = G (F x) := rfl
@[simp] theorem comp_assoc {δ : Type*} {C₄ : ObjectFreeCategory δ}
    (H : ObjectFreeFunctor C₃ C₄) (G : ObjectFreeFunctor C₂ C₃) (F : ObjectFreeFunctor C₁ C₂) :
    (H.comp G).comp F = H.comp (G.comp F) := rfl
@[simp] theorem id_comp (F : ObjectFreeFunctor C₁ C₂) : (ObjectFreeFunctor.id C₂).comp F = F :=
  ext fun _ ↦ rfl
@[simp] theorem comp_id (F : ObjectFreeFunctor C₁ C₂) : F.comp (ObjectFreeFunctor.id C₁) = F :=
  ext fun _ ↦ rfl
end API
end ObjectFreeFunctor

/-- An isomorphism between object-free small categories is a bijection preserving domain, range,
and defined partial composites (and hence reflecting them as well). -/
structure ObjectFreeIso {α : Type u} {β : Type v}
    (C₁ : ObjectFreeCategory α) (C₂ : ObjectFreeCategory β) extends α ≃ β where
  /-- Preservation of `domOp`. -/
  map_domOp' : ∀ x : α, toFun (C₁.domOp x) = C₂.domOp (toFun x)
  /-- Preservation of `ranOp`. -/
  map_ranOp' : ∀ x : α, toFun (C₁.ranOp x) = C₂.ranOp (toFun x)
  /-- Preservation of defined partial composites. -/
  map_comp?' : ∀ {x y z : α}, C₁.comp? x y = some z →
    C₂.comp? (toFun x) (toFun y) = some (toFun z)

/-- Underlying bijection of an `ObjectFreeIso`. -/
add_decl_doc ObjectFreeIso.toEquiv

namespace ObjectFreeIso
section API
variable {α : Type u} {β : Type v} {γ : Type w}
  {C₁ : ObjectFreeCategory α} {C₂ : ObjectFreeCategory β} {C₃ : ObjectFreeCategory γ}
/-- `EquivLike` instance for `ObjectFreeIso`. -/
instance instEquivLike : EquivLike (ObjectFreeIso C₁ C₂) α β where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    rcases e₁ with ⟨⟨_, _, _, _⟩, _, _, _⟩; rcases e₂ with ⟨⟨_, _, _, _⟩, _, _, _⟩; congr
@[simp] theorem coe_toEquiv (e : ObjectFreeIso C₁ C₂) : ⇑e.toEquiv = e := rfl
/-- Two `ObjectFreeIso`s are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : ObjectFreeIso C₁ C₂} (h : ∀ x : α, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- View an `ObjectFreeIso` as an `ObjectFreeFunctor`. -/
def toObjectFreeFunctor (e : ObjectFreeIso C₁ C₂) : ObjectFreeFunctor C₁ C₂ :=
  ⟨e.toFun, e.map_domOp', e.map_ranOp', e.map_comp?'⟩
@[simp] theorem coe_toObjectFreeFunctor (e : ObjectFreeIso C₁ C₂) :
    ⇑e.toObjectFreeFunctor = e := rfl
@[simp, grind =] theorem map_domOp (e : ObjectFreeIso C₁ C₂) (x : α) :
    e (C₁.domOp x) = C₂.domOp (e x) := e.map_domOp' x
@[simp, grind =] theorem map_ranOp (e : ObjectFreeIso C₁ C₂) (x : α) :
    e (C₁.ranOp x) = C₂.ranOp (e x) := e.map_ranOp' x
@[simp, grind =] theorem map_comp? (e : ObjectFreeIso C₁ C₂) (x y : α) :
    C₂.comp? (e x) (e y) = (C₁.comp? x y).map e := by
  cases h : C₁.comp? x y with
  | none => exact C₂.comp?_eq_none_iff.mpr fun heq ↦ C₁.comp?_eq_none_iff.mp h <|
      EquivLike.injective e <| by rw [e.map_ranOp, e.map_domOp, heq]
  | some z => exact e.map_comp?' h
variable (C₁) in
/-- Reflexive `ObjectFreeIso` on `C₁`. -/
def refl : ObjectFreeIso C₁ C₁ := ⟨Equiv.refl α, fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ h⟩
@[simp, grind =] theorem refl_apply (x : α) : ObjectFreeIso.refl C₁ x = x := rfl
/-- Inverse of an `ObjectFreeIso`. -/
def symm (e : ObjectFreeIso C₁ C₂) : ObjectFreeIso C₂ C₁ where
  toEquiv := e.toEquiv.symm
  map_domOp' y := EquivLike.injective e <| (e.toEquiv.apply_symm_apply (C₂.domOp y)).trans
    ((e.map_domOp _).trans (congrArg C₂.domOp (e.toEquiv.apply_symm_apply y))).symm
  map_ranOp' y := EquivLike.injective e <| (e.toEquiv.apply_symm_apply (C₂.ranOp y)).trans
    ((e.map_ranOp _).trans (congrArg C₂.ranOp (e.toEquiv.apply_symm_apply y))).symm
  map_comp?' {u v w} h := by
    have hu : e (e.toEquiv.symm u) = u := e.toEquiv.apply_symm_apply u
    have hv : e (e.toEquiv.symm v) = v := e.toEquiv.apply_symm_apply v
    have hw : e (e.toEquiv.symm w) = w := e.toEquiv.apply_symm_apply w
    rw [← hu, ← hv, ← hw, e.map_comp?] at h; exact Option.map_injective (EquivLike.injective e) h
@[simp, grind =] theorem apply_symm_apply (e : ObjectFreeIso C₁ C₂) (y : β) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y
@[simp, grind =] theorem symm_apply_apply (e : ObjectFreeIso C₁ C₂) (x : α) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x
/-- Transitivity of `ObjectFreeIso`. -/
def trans (e₁ : ObjectFreeIso C₁ C₂) (e₂ : ObjectFreeIso C₂ C₃) : ObjectFreeIso C₁ C₃ :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, fun x ↦ by simp [Equiv.trans_apply],
    fun x ↦ by simp [Equiv.trans_apply], fun h ↦ e₂.map_comp?' (e₁.map_comp?' h)⟩
@[simp, grind =] theorem trans_apply (e₁ : ObjectFreeIso C₁ C₂) (e₂ : ObjectFreeIso C₂ C₃)
    (x : α) : e₁.trans e₂ x = e₂ (e₁ x) := rfl
end API
end ObjectFreeIso

namespace ObjectFreeCategory
section SmallCategoryBridge
/-- Type of morphisms `e ⟶ f` in `C.toSmallCategory`. -/
abbrev Hom {α : Type u} (C : ObjectFreeCategory α) (e f : C.identities) : Type u :=
  {x : α // C.domOp x = e.1 ∧ C.ranOp x = f.1}

/-- Associated `SmallCategory` on `C.identities`, with `Hom e f = C.Hom e f` and left-to-right
composition. -/
@[instance_reducible]
def toSmallCategory {α : Type u} (C : ObjectFreeCategory α) : SmallCategory C.identities where
  Hom := C.Hom
  id e := ⟨e.1, e.2, e.2.ranOp_eq⟩
  comp u v := ⟨C.comp u.1 v.1 (u.2.2.trans v.2.1.symm),
    (C.domOp_comp _ _ _).trans u.2.1, (C.ranOp_comp _ _ _).trans v.2.2⟩
  id_comp {e _} u := Subtype.ext <| by
    rcases e with ⟨e, he⟩; rcases u with ⟨x, hd, _⟩; dsimp only at hd ⊢; subst hd; simp
  comp_id {_ f} u := Subtype.ext <| by
    rcases f with ⟨f, hf⟩; rcases u with ⟨x, _, hr⟩; dsimp only at hr ⊢; subst hr; simp
  assoc u v w := Subtype.ext <|
    C.comp_assoc u.1 v.1 w.1 (u.2.2.trans v.2.1.symm) (v.2.2.trans w.2.1.symm)

/-- Associated object-free category on `Σ x y : Obj, x ⟶ y` for a `SmallCategory Obj`. -/
noncomputable def ofSmallCategory (Obj : Type u) [SmallCategory Obj] :
    ObjectFreeCategory (Σ x y : Obj, x ⟶ y) where
  comp? p q := @dite _ (p.2.1 = q.1) (Classical.propDecidable _)
    (fun h ↦ some ⟨p.1, q.2.1, p.2.2 ≫ eqToHom h ≫ q.2.2⟩) (fun _ ↦ none)
  domOp p := ⟨p.1, p.1, 𝟙 p.1⟩
  ranOp p := ⟨p.2.1, p.2.1, 𝟙 p.2.1⟩
  comp?_domOp_self := by rintro ⟨x, y, f⟩; simp
  comp?_self_ranOp := by rintro ⟨x, y, f⟩; simp
  ranOp_domOp := by rintro ⟨x, _, _⟩; rfl
  domOp_ranOp := by rintro ⟨_, y, _⟩; rfl
  isSome_comp?_iff := by
    rintro ⟨x₁, y₁, f⟩ ⟨x₂, y₂, g⟩; dsimp only; split_ifs with h
    · subst h; simp
    · exact ⟨fun hs ↦ False.elim (by simp at hs),
        fun heq ↦ False.elim (h (congrArg Sigma.fst heq))⟩
  domOp_ranOp_of_comp?_eq_some := by
    rintro ⟨x₁, y₁, f⟩ ⟨x₂, y₂, g⟩ r hcomp; dsimp only at hcomp; split_ifs at hcomp with h
    cases Option.some.inj hcomp; exact ⟨rfl, rfl⟩
  comp?_assoc := by
    rintro ⟨x₁, x₂, fx⟩ ⟨y₁, y₂, fy⟩ ⟨z₁, z₂, fz⟩ yz xy xyz₁ xyz₂ hyz hxyz₁ hxy hxyz₂
    dsimp only at hyz hxy; split_ifs at hyz with heq_yz; subst heq_yz; cases Option.some.inj hyz
    split_ifs at hxy with heq_xy; subst heq_xy; cases Option.some.inj hxy; dsimp only at hxyz₁ hxyz₂
    simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, Option.some.injEq] at hxyz₁ hxyz₂
    rw [← hxyz₁, ← hxyz₂, Category.assoc]

attribute [local instance] ObjectFreeCategory.toSmallCategory

/-- Interpret a `C.toSmallCategory` morphism `e ⟶ f` as an element of `C.Hom e f`. -/
abbrev homSub {α : Type u} {C : ObjectFreeCategory α} {e f : C.identities} (u : e ⟶ f) :
    C.Hom e f := u

/-- Canonical morphism `C.domId x ⟶ C.ranId x` in `C.toSmallCategory` represented by `x : α`. -/
abbrev arrowHom {α : Type u} (C : ObjectFreeCategory α) (x : α) : C.domId x ⟶ C.ranId x :=
  (⟨x, (C.coe_domId x).symm, (C.coe_ranId x).symm⟩ : C.Hom (C.domId x) (C.ranId x))

/-- Round-trip isomorphism `ofSmallCategory C.identities ≅ C` via `C.toSmallCategory`. -/
noncomputable def isoOfSmallCategoryToSmallCategory {α : Type u} (C : ObjectFreeCategory α) :
    ObjectFreeIso (@ofSmallCategory C.identities C.toSmallCategory) C where
  toFun p := (homSub p.2.2).1
  invFun x := ⟨C.domId x, C.ranId x, C.arrowHom x⟩
  left_inv := by rintro ⟨⟨e, he⟩, ⟨f, hf⟩, ⟨x, hd, hr⟩⟩; dsimp only at hd hr; subst hd hr; rfl
  right_inv _ := rfl
  map_domOp' := by rintro ⟨e, f, u⟩; exact (homSub u).2.1.symm
  map_ranOp' := by rintro ⟨e, f, u⟩; exact (homSub u).2.2.symm
  map_comp?' := by
    rintro ⟨e₁, f₁, u⟩ ⟨e₂, f₂, v⟩ r hcomp; dsimp only [ofSmallCategory] at hcomp
    split_ifs at hcomp with h; subst h; cases Option.some.inj hcomp
    simp only [eqToHom_refl, Category.id_comp]
    exact C.comp?_eq_some (homSub u).1 (homSub v).1 ((homSub u).2.2.trans (homSub v).2.1.symm)

private theorem val_functor_map_eq {α : Type u} {β : Type v}
    {C₁ : ObjectFreeCategory α} {C₂ : ObjectFreeCategory β}
    (G : C₁.identities ⥤ C₂.identities) {e f : C₁.identities} (u : e ⟶ f) :
    (homSub (G.map u)).1 = (homSub (G.map (C₁.arrowHom (homSub u).1))).1 := by
  rcases e with ⟨e, he⟩; rcases f with ⟨f, hf⟩; rcases u with ⟨x, hd, hr⟩
  dsimp only at hd hr; subst hd hr; rfl

private theorem val_functor_map_arrowHom_id {α : Type u} {β : Type v}
    {C₁ : ObjectFreeCategory α} {C₂ : ObjectFreeCategory β}
    (G : C₁.identities ⥤ C₂.identities) (d : C₁.identities) :
    (homSub (G.map (C₁.arrowHom d.1))).1 = (G.obj d).1 :=
  (val_functor_map_eq G (𝟙 d)).symm.trans (by rw [G.map_id]; rfl)

private theorem val_eqToHom_comp_eqToHom {α : Type u} {C : ObjectFreeCategory α}
    {e₁ e₂ f₁ f₂ : C.identities} (h₁ : e₁ = e₂) (u : e₂ ⟶ f₁) (h₂ : f₁ = f₂) :
    (homSub (eqToHom h₁ ≫ u ≫ eqToHom h₂)).1 = (homSub u).1 := by
  subst h₁ h₂; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Equivalence between `ObjectFreeFunctor C₁ C₂` and functors `C₁.identities ⥤ C₂.identities`. -/
def objectFreeFunctorEquivFunctor {α : Type u} {β : Type v}
    (C₁ : ObjectFreeCategory α) (C₂ : ObjectFreeCategory β) :
    ObjectFreeFunctor C₁ C₂ ≃
      (@Functor C₁.identities C₁.toSmallCategory C₂.identities C₂.toSmallCategory) where
  toFun F :=
    { obj := F.mapId
      map := fun {X Y} u ↦ (⟨F (homSub u).1, by rw [← F.map_domOp, (homSub u).2.1, F.coe_mapId],
        by rw [← F.map_ranOp, (homSub u).2.2, F.coe_mapId]⟩ : C₂.Hom (F.mapId X) (F.mapId Y))
      map_id := fun _ ↦ Subtype.ext rfl
      map_comp := fun u v ↦ Subtype.ext
        (F.map_comp (homSub u).1 (homSub v).1 ((homSub u).2.2.trans (homSub v).2.1.symm)) }
  invFun G :=
    { toFun := fun x ↦ (homSub (G.map (C₁.arrowHom x))).1
      map_domOp' := fun x ↦ by
        exact (val_functor_map_arrowHom_id G (C₁.domId x)).trans
          (homSub (G.map (C₁.arrowHom x))).2.1.symm
      map_ranOp' := fun x ↦ by
        exact (val_functor_map_arrowHom_id G (C₁.ranId x)).trans
          (homSub (G.map (C₁.arrowHom x))).2.2.symm
      map_comp?' := fun {x y z} h ↦ by
        obtain ⟨hxy, rfl⟩ := C₁.comp?_eq_some_iff.mp h
        let u : C₁.domId x ⟶ C₁.ranId x := C₁.arrowHom x
        let v : C₁.ranId x ⟶ C₁.ranId y :=
          (⟨y, hxy.symm.trans (C₁.coe_ranId x).symm, (C₁.coe_ranId y).symm⟩ :
            C₁.Hom (C₁.ranId x) (C₁.ranId y))
        have huv : (homSub (G.map u ≫ G.map v)).1 =
            (homSub (G.map (C₁.arrowHom (C₁.comp x y hxy)))).1 := by
          rw [← G.map_comp]; exact val_functor_map_eq G (u ≫ v)
        change C₂.comp? (homSub (G.map u)).1 (homSub (G.map (C₁.arrowHom y))).1 =
          some (homSub (G.map (C₁.arrowHom (C₁.comp x y hxy)))).1
        rw [← huv, ← val_functor_map_eq G v]
        exact C₂.comp?_eq_some (homSub (G.map u)).1 (homSub (G.map v)).1
          ((homSub (G.map u)).2.2.trans (homSub (G.map v)).2.1.symm) }
  left_inv F := ObjectFreeFunctor.ext fun _ ↦ rfl
  right_inv G := by
    refine CategoryTheory.Functor.ext
      (fun e ↦ Subtype.ext (val_functor_map_arrowHom_id G e)) (fun _ _ u ↦ Subtype.ext ?_)
    exact (val_functor_map_eq G u).symm.trans (val_eqToHom_comp_eqToHom _ (G.map u) _).symm
end SmallCategoryBridge
end ObjectFreeCategory

/-! ### 2. Restricted Product and Category Determined by a Cat-Semigroup -/

section RestrictedComp
variable (S : Type u) [BiunarySemigroup S]
/-- The *restricted product* partial binary operation on a biunary semigroup `S`:
`s ∘ t = some (s * t)` when `ranOp s = domOp t`, and `none` otherwise. -/
noncomputable def restrictedComp? (s t : S) : Option S := by
  classical exact if ranOp s = domOp t then some (s * t) else none
theorem restrictedComp?_def (s t : S) : restrictedComp? S s t =
    @ite _ (ranOp s = domOp t) (Classical.propDecidable _)
      (some (s * t)) none := rfl
@[simp, grind =] theorem isSome_restrictedComp?_iff (s t : S) :
    (restrictedComp? S s t).isSome ↔ ranOp s = domOp t := by
  rw [restrictedComp?_def]; split_ifs <;> simp [*]
variable {S}
@[simp, grind =] theorem restrictedComp?_of_eq {s t : S}
    (h : ranOp s = domOp t) : restrictedComp? S s t = some (s * t) :=
  by classical simp [restrictedComp?_def, h]
@[simp, grind =] theorem restrictedComp?_of_ne {s t : S}
    (h : ranOp s ≠ domOp t) : restrictedComp? S s t = none := by
  classical simp [restrictedComp?_def, h]
@[simp, grind =] theorem restrictedComp?_eq_some_iff {s t u : S} :
    restrictedComp? S s t = some u ↔ ranOp s = domOp t ∧ s * t = u :=
  by rw [restrictedComp?_def]; split_ifs <;> simp [*]
end RestrictedComp

namespace ObjectFreeCategory
section OfCatSemigroup
variable (S : Type u) [BiunarySemigroup S] [IsCatSemigroup S]
/-- The object-free category ${\mathcal C}(S) = (S, \circ, D, R)$ determined by a cat-semigroup `S`
under the restricted product. -/
noncomputable def ofCatSemigroup : ObjectFreeCategory S where
  comp? := restrictedComp? S
  domOp := BiunarySemigroup.domOp
  ranOp := BiunarySemigroup.ranOp
  comp?_domOp_self x := by
    rw [restrictedComp?_of_eq (IsPrecatSemigroup.ranOp_domOp x), domOp_mul_self]
  comp?_self_ranOp x := by
    rw [restrictedComp?_of_eq (IsPrecatSemigroup.domOp_ranOp x).symm, mul_ranOp_self]
  ranOp_domOp := IsPrecatSemigroup.ranOp_domOp
  domOp_ranOp := IsPrecatSemigroup.domOp_ranOp
  isSome_comp?_iff := isSome_restrictedComp?_iff S
  domOp_ranOp_of_comp?_eq_some h := by
    obtain ⟨hxy, rfl⟩ := restrictedComp?_eq_some_iff.mp h
    exact IsCatSemigroup.domOp_ranOp_mul hxy
  comp?_assoc hyz hxyz₁ hxy hxyz₂ := by
    obtain ⟨_, rfl⟩ := restrictedComp?_eq_some_iff.mp hyz
    obtain ⟨_, rfl⟩ := restrictedComp?_eq_some_iff.mp hxyz₁
    obtain ⟨_, rfl⟩ := restrictedComp?_eq_some_iff.mp hxy
    obtain ⟨_, rfl⟩ := restrictedComp?_eq_some_iff.mp hxyz₂
    exact (mul_assoc _ _ _).symm
theorem ofCatSemigroup_comp?_def : (ofCatSemigroup S).comp? = restrictedComp? S := rfl
@[simp, grind =] theorem ofCatSemigroup_isIdentity_iff {e : S} :
    (ofCatSemigroup S).IsIdentity e ↔ e ∈ projections S :=
  mem_projections_iff_domOp_eq.symm
@[simp, grind =] theorem ofCatSemigroup_identities_eq_projections :
    (ofCatSemigroup S).identities = projections S :=
  Set.ext fun _ ↦ ofCatSemigroup_isIdentity_iff S
variable {S}
@[simp, grind =] theorem ofCatSemigroup_comp?_of_eq {s t : S}
    (h : BiunarySemigroup.ranOp s = BiunarySemigroup.domOp t) :
    (ofCatSemigroup S).comp? s t = some (s * t) :=
  restrictedComp?_of_eq h
@[simp, grind =] theorem ofCatSemigroup_comp?_of_ne {s t : S}
    (h : BiunarySemigroup.ranOp s ≠ BiunarySemigroup.domOp t) :
    (ofCatSemigroup S).comp? s t = none :=
  restrictedComp?_of_ne h
@[simp, grind =] theorem ofCatSemigroup_domOp (s : S) :
    (ofCatSemigroup S).domOp s = BiunarySemigroup.domOp s := rfl
@[simp, grind =] theorem ofCatSemigroup_ranOp (s : S) :
    (ofCatSemigroup S).ranOp s = BiunarySemigroup.ranOp s := rfl
@[simp, grind =] theorem ofCatSemigroup_comp (s t : S)
    (h : (ofCatSemigroup S).ranOp s = (ofCatSemigroup S).domOp t) :
    (ofCatSemigroup S).comp s t h = s * t :=
  ((ofCatSemigroup S).comp_eq_iff h).mpr (restrictedComp?_of_eq h)
end OfCatSemigroup
end ObjectFreeCategory

/-- For a precat-semigroup `S`, `(S, restrictedComp? S, domOp, ranOp)` forms an object-free category
if and only if `S` is a cat-semigroup. -/
theorem exists_objectFreeCategory_restrictedComp?_iff (S : Type u)
    [BiunarySemigroup S] [IsPrecatSemigroup S] :
    (∃ C : ObjectFreeCategory S, C.comp? = restrictedComp? S ∧
      C.domOp = domOp ∧ C.ranOp = ranOp) ↔ IsCatSemigroup S := by
  refine ⟨fun ⟨C, hcomp, hdom, hran⟩ ↦ ⟨fun {x y} hxy ↦ ?_⟩, fun _ ↦
    ⟨ObjectFreeCategory.ofCatSemigroup S, rfl, rfl, rfl⟩⟩
  have hdr := C.domOp_ranOp_of_comp?_eq_some (hcomp ▸ restrictedComp?_of_eq hxy)
  rwa [hdom, hran] at hdr

/-! ### 3. Categories with Biaction and Transcription Axioms -/

/-- A *category with biaction* is an object-free small category `C` equipped with left and right
actions `leftAct` ($e \mid a$) and `rightAct` ($a \mid e$) of its identities $C^0$ on all of `C`
satisfying `(TC1)`, `(TC2)`, and `(TC6)`. -/
structure BiactionCategory (C : Type u) extends ObjectFreeCategory C where
  /-- Left action $e \mid a$ of an identity $e \in C^0$ on $a \in C$. -/
  leftAct : toObjectFreeCategory.identities → C → C
  /-- Right action $a \mid e$ of an identity $e \in C^0$ on $a \in C$. -/
  rightAct : C → toObjectFreeCategory.identities → C
  /-- `(TC1)`: for $e, f \in C^0$, the left and right actions $e \mid f$ coincide. -/
  tc1 : ∀ e f : toObjectFreeCategory.identities, leftAct e f.1 = rightAct e.1 f
  /-- Left half of `(TC2)`: $D(a) \mid a = a$. -/
  tc2_left : ∀ a : C, leftAct (toObjectFreeCategory.domId a) a = a
  /-- Right half of `(TC2)`: $a \mid R(a) = a$. -/
  tc2_right : ∀ a : C, rightAct a (toObjectFreeCategory.ranId a) = a
  /-- `(TC6)`: $(e \mid a) \mid f = e \mid (a \mid f)$ for all $e, f \in C^0$ and $a \in C$. -/
  tc6 : ∀ (e f : toObjectFreeCategory.identities) (a : C),
    rightAct (leftAct e a) f = leftAct e (rightAct a f)

namespace BiactionCategory
section CoreAPI
variable {α : Type u}
/-- Extensionality for `BiactionCategory` structures on a common carrier `α`. -/
@[ext] theorem ext {B₁ B₂ : BiactionCategory α}
    (hcomp : B₁.comp? = B₂.comp?) (hdom : B₁.domOp = B₂.domOp) (hran : B₁.ranOp = B₂.ranOp)
    (hl : ∀ (e : α) (he₁ : B₁.IsIdentity e) (he₂ : B₂.IsIdentity e) (a : α),
      B₁.leftAct ⟨e, he₁⟩ a = B₂.leftAct ⟨e, he₂⟩ a)
    (hr : ∀ (a : α) (e : α) (he₁ : B₁.IsIdentity e) (he₂ : B₂.IsIdentity e),
      B₁.rightAct a ⟨e, he₁⟩ = B₂.rightAct a ⟨e, he₂⟩) : B₁ = B₂ := by
  cases B₁ with | mk C₁ l₁ r₁ _ _ _ _ =>
  cases B₂ with | mk C₂ l₂ r₂ _ _ _ _ =>
  have hC : C₁ = C₂ := ObjectFreeCategory.ext hcomp hdom hran; subst hC
  have hl' : l₁ = l₂ := funext fun ⟨e, he⟩ ↦ funext fun a ↦ hl e he he a
  have hr' : r₁ = r₂ := funext fun a ↦ funext fun ⟨e, he⟩ ↦ hr a e he he
  subst hl' hr'; rfl

variable (B : BiactionCategory α)
@[simp, grind =] theorem leftAct_domId (a : α) : B.leftAct (B.domId a) a = a := B.tc2_left a
@[simp, grind =] theorem rightAct_ranId (a : α) : B.rightAct a (B.ranId a) = a := B.tc2_right a
@[simp, grind =] theorem leftAct_self (e : B.identities) : B.leftAct e e.1 = e.1 := by
  simpa only [B.domId_coe] using B.tc2_left e.1
@[simp, grind =] theorem rightAct_self (e : B.identities) : B.rightAct e.1 e = e.1 := by
  simpa only [B.ranId_coe] using B.tc2_right e.1
/-- Closure of $C^0$ under the biaction: $e \mid f \in C^0$ for all $e, f \in C^0$. -/
def IsIdentityClosed : Prop := ∀ e f : B.identities, B.IsIdentity (B.leftAct e f.1)
theorem isIdentityClosed_def :
    B.IsIdentityClosed = ∀ e f : B.identities, B.IsIdentity (B.leftAct e f.1) := rfl
@[simp, grind =] theorem isIdentityClosed_iff :
    B.IsIdentityClosed ↔ ∀ e f : B.identities, B.IsIdentity (B.leftAct e f.1) := Iff.rfl
/-- Condition `(TC3)`: $C^0$ is closed under the biaction and satisfies
$e \mid (f \mid a) = (e \mid f) \mid a$ and $a \mid (e \mid f) = (a \mid e) \mid f$. -/
def IsTC3 : Prop := ∃ h : B.IsIdentityClosed,
  (∀ (e f : B.identities) (a : α), B.leftAct e (B.leftAct f a) = B.leftAct ⟨_, h e f⟩ a) ∧
  (∀ (e f : B.identities) (a : α), B.rightAct a ⟨_, h e f⟩ = B.rightAct (B.rightAct a e) f)
theorem isTC3_def : B.IsTC3 = ∃ h : B.IsIdentityClosed,
    (∀ (e f : B.identities) (a : α), B.leftAct e (B.leftAct f a) = B.leftAct ⟨_, h e f⟩ a) ∧
    (∀ (e f : B.identities) (a : α), B.rightAct a ⟨_, h e f⟩ = B.rightAct (B.rightAct a e) f) := rfl
@[simp, grind =] theorem isTC3_iff : B.IsTC3 ↔ ∃ h : B.IsIdentityClosed,
    (∀ (e f : B.identities) (a : α), B.leftAct e (B.leftAct f a) = B.leftAct ⟨_, h e f⟩ a) ∧
    (∀ (e f : B.identities) (a : α), B.rightAct a ⟨_, h e f⟩ = B.rightAct (B.rightAct a e) f) :=
  Iff.rfl
/-- Condition `(TC4a)`: if $a \circ b = ab$, then
$(e \mid a) \circ (R(e \mid a) \mid b) = e \mid ab$. -/
def IsTC4a : Prop := ∀ {a b ab : α}, B.comp? a b = some ab → ∀ e : B.identities,
  B.comp? (B.leftAct e a) (B.leftAct (B.ranId (B.leftAct e a)) b) = some (B.leftAct e ab)
theorem isTC4a_def : B.IsTC4a = ∀ {a b ab : α}, B.comp? a b = some ab → ∀ e : B.identities,
    B.comp? (B.leftAct e a) (B.leftAct (B.ranId (B.leftAct e a)) b) = some (B.leftAct e ab) := rfl
@[simp, grind =] theorem isTC4a_iff :
    B.IsTC4a ↔ ∀ {a b ab : α}, B.comp? a b = some ab → ∀ e : B.identities,
      B.comp? (B.leftAct e a) (B.leftAct (B.ranId (B.leftAct e a)) b) = some (B.leftAct e ab) :=
  Iff.rfl
/-- Condition `(TC4b)`: if $a \circ b = ab$, then
$(a \mid D(b \mid e)) \circ (b \mid e) = ab \mid e$. -/
def IsTC4b : Prop := ∀ {a b ab : α}, B.comp? a b = some ab → ∀ e : B.identities,
  B.comp? (B.rightAct a (B.domId (B.rightAct b e))) (B.rightAct b e) = some (B.rightAct ab e)
theorem isTC4b_def : B.IsTC4b = ∀ {a b ab : α}, B.comp? a b = some ab → ∀ e : B.identities,
    B.comp? (B.rightAct a (B.domId (B.rightAct b e))) (B.rightAct b e) = some (B.rightAct ab e) :=
  rfl
@[simp, grind =] theorem isTC4b_iff :
    B.IsTC4b ↔ ∀ {a b ab : α}, B.comp? a b = some ab → ∀ e : B.identities,
      B.comp? (B.rightAct a (B.domId (B.rightAct b e))) (B.rightAct b e) =
        some (B.rightAct ab e) := Iff.rfl
/-- Condition `(TC4)`: conjunction of `(TC4a)` and `(TC4b)`. -/
def IsTC4 : Prop := B.IsTC4a ∧ B.IsTC4b
theorem isTC4_def : B.IsTC4 = (B.IsTC4a ∧ B.IsTC4b) := rfl
@[simp, grind =] theorem isTC4_iff : B.IsTC4 ↔ B.IsTC4a ∧ B.IsTC4b := Iff.rfl
/-- Condition `(TC5a)`: $D(e \mid a) = e \mid D(a)$ for all $e \in C^0$ and $a \in C$. -/
def IsTC5a : Prop := ∀ (e : B.identities) (a : α), B.domOp (B.leftAct e a) = B.leftAct e (B.domOp a)
theorem isTC5a_def : B.IsTC5a =
    ∀ (e : B.identities) (a : α), B.domOp (B.leftAct e a) = B.leftAct e (B.domOp a) := rfl
@[simp, grind =] theorem isTC5a_iff :
    B.IsTC5a ↔ ∀ (e : B.identities) (a : α), B.domOp (B.leftAct e a) = B.leftAct e (B.domOp a) :=
  Iff.rfl
/-- Condition `(TC5b)`: $R(a \mid e) = R(a) \mid e$ for all $a \in C$ and $e \in C^0$. -/
def IsTC5b : Prop :=
  ∀ (a : α) (e : B.identities), B.ranOp (B.rightAct a e) = B.rightAct (B.ranOp a) e
theorem isTC5b_def : B.IsTC5b =
    ∀ (a : α) (e : B.identities), B.ranOp (B.rightAct a e) = B.rightAct (B.ranOp a) e := rfl
@[simp, grind =] theorem isTC5b_iff :
    B.IsTC5b ↔ ∀ (a : α) (e : B.identities), B.ranOp (B.rightAct a e) = B.rightAct (B.ranOp a) e :=
  Iff.rfl
/-- Condition `(TC5)`: conjunction of `(TC5a)` and `(TC5b)`. -/
def IsTC5 : Prop := B.IsTC5a ∧ B.IsTC5b
theorem isTC5_def : B.IsTC5 = (B.IsTC5a ∧ B.IsTC5b) := rfl
@[simp, grind =] theorem isTC5_iff : B.IsTC5 ↔ B.IsTC5a ∧ B.IsTC5b := Iff.rfl
/-- A `BiactionCategory` is a *transcription category* (FitzGerald–Kinyon) if `(TC3)`–`(TC5)` hold.
-/
def IsTranscription : Prop := B.IsTC3 ∧ B.IsTC4 ∧ B.IsTC5
theorem isTranscription_def : B.IsTranscription = (B.IsTC3 ∧ B.IsTC4 ∧ B.IsTC5) := rfl
@[simp, grind =] theorem isTranscription_iff : B.IsTranscription ↔ B.IsTC3 ∧ B.IsTC4 ∧ B.IsTC5 :=
  Iff.rfl
/-- A `BiactionCategory` has an *Ehresmann biaction* (Lawson) if it is a transcription category
whose identities commute under the biaction ($e \mid f = f \mid e$). -/
def IsEhresmannBiaction : Prop :=
  B.IsTranscription ∧ ∀ e f : B.identities, B.leftAct e f.1 = B.leftAct f e.1
theorem isEhresmannBiaction_def : B.IsEhresmannBiaction =
    (B.IsTranscription ∧ ∀ e f : B.identities, B.leftAct e f.1 = B.leftAct f e.1) := rfl
@[simp, grind =] theorem isEhresmannBiaction_iff : B.IsEhresmannBiaction ↔
    B.IsTranscription ∧ ∀ e f : B.identities, B.leftAct e f.1 = B.leftAct f e.1 := Iff.rfl
/-- `(TC5a)` implies that $C^0$ is closed under the biaction ($e \mid f \in C^0$). -/
theorem IsTC5a.isIdentityClosed {B : BiactionCategory α} (h5a : B.IsTC5a) :
    B.IsIdentityClosed := fun e f ↦ by rw [B.isIdentity_iff, h5a e f.1, f.2.domOp_eq]
/-- `(TC5b)` implies that $C^0$ is closed under the biaction ($e \mid f \in C^0$). -/
theorem IsTC5b.isIdentityClosed {B : BiactionCategory α} (h5b : B.IsTC5b) :
    B.IsIdentityClosed := fun e f ↦ by
  rw [B.isIdentity_iff_ranOp_eq, B.tc1 e f, h5b e.1 f, e.2.ranOp_eq]
/-- Under `(TC5)`, existence of $a \circ b$ automatically implies existence of
$(e \mid a) \circ (R(e \mid a) \mid b)$ for every $e \in C^0$. -/
theorem IsTC5.isSome_comp?_leftAct {B : BiactionCategory α} (h5 : B.IsTC5)
    {a b ab : α} (hab : B.comp? a b = some ab) (e : B.identities) :
    (B.comp? (B.leftAct e a) (B.leftAct (B.ranId (B.leftAct e a)) b)).isSome := by
  rw [B.isSome_comp?_iff, h5.1, ← B.ranOp_eq_domOp_of_comp?_eq_some hab]
  calc B.ranOp (B.leftAct e a)
      = B.ranOp (B.rightAct (B.leftAct e a) (B.ranId a)) := by rw [B.tc6, B.rightAct_ranId]
    _ = B.leftAct (B.ranId (B.leftAct e a)) (B.ranOp a) :=
      (h5.2 _ _).trans (B.tc1 (B.ranId (B.leftAct e a)) (B.ranId a)).symm
/-- Under `(TC5)`, existence of $a \circ b$ automatically implies existence of
$(a \mid D(b \mid e)) \circ (b \mid e)$ for every $e \in C^0$. -/
theorem IsTC5.isSome_comp?_rightAct {B : BiactionCategory α} (h5 : B.IsTC5)
    {a b ab : α} (hab : B.comp? a b = some ab) (e : B.identities) :
    (B.comp? (B.rightAct a (B.domId (B.rightAct b e))) (B.rightAct b e)).isSome := by
  rw [B.isSome_comp?_iff, h5.2, B.ranOp_eq_domOp_of_comp?_eq_some hab]
  calc B.rightAct (B.domOp b) (B.domId (B.rightAct b e))
      = B.domOp (B.leftAct (B.domId b) (B.rightAct b e)) :=
        (B.tc1 (B.domId b) (B.domId (B.rightAct b e))).symm.trans (h5.1 _ _).symm
    _ = B.domOp (B.rightAct b e) := by rw [← B.tc6, B.leftAct_domId]
end CoreAPI

section OfCatSemigroup
variable (S : Type u) [BiunarySemigroup S] [IsCatSemigroup S]
/-- The *category with biaction determined by a cat-semigroup `S`*, equipping
`ObjectFreeCategory.ofCatSemigroup S` with projection actions $e \mid s = e s$ and $s \mid e = s e$.
-/
noncomputable def ofCatSemigroup : BiactionCategory S where
  toObjectFreeCategory := ObjectFreeCategory.ofCatSemigroup S
  leftAct e s := e.1 * s
  rightAct s e := s * e.1
  tc1 _ _ := rfl
  tc2_left := domOp_mul_self
  tc2_right := mul_ranOp_self
  tc6 e f a := mul_assoc e.1 a f.1
@[simp, grind =] theorem ofCatSemigroup_toObjectFreeCategory :
    (ofCatSemigroup S).toObjectFreeCategory = ObjectFreeCategory.ofCatSemigroup S := rfl
variable {S} in
@[simp, grind =] theorem ofCatSemigroup_leftAct (e : (ofCatSemigroup S).identities) (s : S) :
    (ofCatSemigroup S).leftAct e s = e.1 * s := rfl
variable {S} in
@[simp, grind =] theorem ofCatSemigroup_rightAct (s : S) (e : (ofCatSemigroup S).identities) :
    (ofCatSemigroup S).rightAct s e = s * e.1 := rfl
end OfCatSemigroup

section LocalisableTranscription
/-- When `S` is a localisable semigroup, `ofCatSemigroup S` is a transcription category. -/
@[grind .] theorem isTranscription_ofCatSemigroup_of_isLocalisable
    (S : Type u) [BiunarySemigroup S] [IsLocalisable S] :
    (ofCatSemigroup S).IsTranscription := by
  have h5 : (ofCatSemigroup S).IsTC5 := ⟨fun e a ↦ by
      have he := (ObjectFreeCategory.ofCatSemigroup_isIdentity_iff S).mp e.2
      exact (domOp_mul_eq_domOp_mul_domOp e.1 a).trans
        (domOp_mul_of_mem_projections he (domOp_mem_projections a)),
    fun a e ↦ by
      have he := (ObjectFreeCategory.ofCatSemigroup_isIdentity_iff S).mp e.2
      exact (ranOp_mul_eq_ranOp_ranOp_mul a e.1).trans
        (ranOp_mul_of_mem_projections (ranOp_mem_projections a) he)⟩
  refine ⟨⟨h5.1.isIdentityClosed, fun e f a ↦ (mul_assoc e.1 f.1 a).symm,
    fun e f a ↦ (mul_assoc a e.1 f.1).symm⟩, ⟨fun {a b ab} hab e ↦ ?_, fun {a b ab} hab e ↦ ?_⟩,
    h5⟩
  · have hc : ranOp (e.1 * a) = domOp (ranOp (e.1 * a) * b) :=
      ((ofCatSemigroup S).isSome_comp?_iff _ _).mp (h5.isSome_comp?_leftAct hab e)
    obtain ⟨_, rfl⟩ := restrictedComp?_eq_some_iff.mp hab
    exact (restrictedComp?_of_eq hc).trans <| congrArg some <| by
      rw [ofCatSemigroup_leftAct, ← mul_assoc (e.1 * a), mul_ranOp_self, mul_assoc]
  · have hc : ranOp (a * domOp (b * e.1)) = domOp (b * e.1) :=
      ((ofCatSemigroup S).isSome_comp?_iff _ _).mp (h5.isSome_comp?_rightAct hab e)
    obtain ⟨_, rfl⟩ := restrictedComp?_eq_some_iff.mp hab
    exact (restrictedComp?_of_eq hc).trans <| congrArg some <| by
      rw [ofCatSemigroup_rightAct, mul_assoc a, domOp_mul_self, ← mul_assoc]
/-- When `S` is an Ehresmann semigroup, `ofCatSemigroup S` has an Ehresmann biaction. -/
@[grind .] theorem isEhresmannBiaction_ofCatSemigroup_of_isEhresmann
    (S : Type u) [BiunarySemigroup S] [IsEhresmann S] :
    (ofCatSemigroup S).IsEhresmannBiaction :=
  ⟨isTranscription_ofCatSemigroup_of_isLocalisable S, fun e f ↦
    mul_comm_of_mem_projections
      ((ObjectFreeCategory.ofCatSemigroup_isIdentity_iff S).mp e.2)
      ((ObjectFreeCategory.ofCatSemigroup_isIdentity_iff S).mp f.2)⟩

section FirstStrongMatchUpLaw
variable {S : Type u} [BiunarySemigroup S] [IsCatSemigroup S]
/-- If a cat-semigroup `S` satisfies $R(s D(t)) = D(R(s) t)$, then
$(s \mid D(t)) \circ (R(s \mid D(t)) \mid t)$ exists in `ofCatSemigroup S` and equals `s * t`. -/
theorem ofCatSemigroup_comp?_mul_domOp
    (h : ∀ s t : S, ranOp (s * domOp t) =
      domOp (ranOp s * t)) (s t : S) :
    (ofCatSemigroup S).comp? (s * domOp t)
      (ranOp (s * domOp t) * t) = some (s * t) := by
  have hd : s * domOp t * domOp t = s * domOp t := by
    rw [mul_assoc, domOp_mul_domOp_self]
  have hc : ranOp (s * domOp t) =
      domOp (ranOp (s * domOp t) * t) := by
    simpa only [hd] using h (s * domOp t) t
  exact (restrictedComp?_of_eq hc).trans
    (congrArg some (mul_domOp_mul_ranOp_mul_domOp s t))
/-- If a cat-semigroup `S` satisfies $R(s D(t)) = D(R(s) t)$, then
$(s \mid D(R(s) \mid t)) \circ (R(s) \mid t)$ exists in `ofCatSemigroup S` and equals `s * t`. -/
theorem ofCatSemigroup_comp?_ranOp_mul
    (h : ∀ s t : S, ranOp (s * domOp t) =
      domOp (ranOp s * t)) (s t : S) :
    (ofCatSemigroup S).comp? (s * domOp (ranOp s * t))
      (ranOp s * t) = some (s * t) := by
  have hr : ranOp s * (ranOp s * t) = ranOp s * t := by
    rw [← mul_assoc, ranOp_mul_ranOp_self]
  have hc : ranOp (s * domOp (ranOp s * t)) =
      domOp (ranOp s * t) := by
    simpa only [hr] using h s (ranOp s * t)
  exact (restrictedComp?_of_eq hc).trans
    (congrArg some (mul_domOp_ranOp_mul_mul_ranOp_mul s t))
/-- For a cat-semigroup `S` satisfying $R(s D(t)) = D(R(s) t)$, the corresponding factors in
`(s * D(t)) ∘ (R(s * D(t)) * t)` and `(s * D(R(s) * t)) ∘ (R(s) * t)` coincide iff `S` is
localisable. -/
theorem factors_eq_iff_isLocalisable
    (h : ∀ s t : S, ranOp (s * domOp t) =
      domOp (ranOp s * t)) :
    (∀ s t : S, s * domOp t = s * domOp (ranOp s * t) ∧
      ranOp (s * domOp t) * t = ranOp s * t) ↔
      IsLocalisable S := by
  refine ⟨fun harg ↦ ?_, fun _ s t ↦ ⟨?_, ?_⟩⟩
  · rw [isLocalisable_iff_congruence_and_projectionBand, isCongruence_iff]
    have hlc : IsLeftCongruence S := ⟨fun s t ↦ by
      rw [← mul_domOp_mul_ranOp_mul_domOp s t, domOp_mul_of_ranOp_eq_domOp
        (restrictedComp?_eq_some_iff.mp (ofCatSemigroup_comp?_mul_domOp h s t)).1]⟩
    have hrc : IsRightCongruence S := ⟨fun s t ↦ by
      rw [← mul_domOp_ranOp_mul_mul_ranOp_mul s t, ranOp_mul_of_ranOp_eq_domOp
        (restrictedComp?_eq_some_iff.mp (ofCatSemigroup_comp?_ranOp_mul h s t)).1]⟩
    refine ⟨⟨hlc, hrc⟩, ⟨fun {e f} he hf ↦ ?_⟩⟩
    rw [mem_projections_iff_domOp_eq]
    have hre := ranOp_eq_self_of_mem_projections he
    have hdf := domOp_eq_self_of_mem_projections hf
    have hdr : domOp (e * domOp (e * f)) =
        ranOp (e * domOp (e * f)) := by
      calc domOp (e * domOp (e * f))
          = domOp (ranOp e * domOp (e * f)) := by rw [hre]
        _ = ranOp (e * domOp (e * f)) := by
            rw [← h e (domOp (e * f)), domOp_domOp]
    calc domOp (e * f)
        = domOp (e * domOp (e * f)) * domOp (e * f) := by
          rw [← hlc.domOp_mul_eq_domOp_mul_domOp, ← mul_assoc e e f,
            (isIdempotentElem_of_mem_projections he).eq, domOp_mul_domOp_self]
      _ = ranOp (e * domOp (domOp (e * f))) *
            domOp (e * f) := by rw [domOp_domOp, hdr]
      _ = e * domOp (ranOp e * f) := by
          rw [(harg e (domOp (e * f))).2, hre]
      _ = e * f := by rw [← (harg e f).1, hdf]
  · rw [domOp_mul_eq_domOp_mul_domOp, domOp_mul_of_mem_projections
      (ranOp_mem_projections s) (domOp_mem_projections t), ← mul_assoc,
      mul_ranOp_self]
  · rw [ranOp_mul_eq_ranOp_ranOp_mul, ranOp_mul_of_mem_projections
      (ranOp_mem_projections s) (domOp_mem_projections t), mul_assoc,
      domOp_mul_self]
/-- In a cat-semigroup `S`, $(s \mid D(t)) \circ (R(s \mid D(t)) \mid t)$ exists and equals `s * t`
in `ofCatSemigroup S` if and only if `S` satisfies the left match-up condition. -/
theorem ofCatSemigroup_comp?_mul_domOp_iff_isLeftMatchUp :
    (∀ s t : S, (ofCatSemigroup S).comp? (s * domOp t) (ranOp (s * domOp t) * t) = some (s * t)) ↔
      IsLeftMatchUp S :=
  ⟨fun h ↦ ⟨fun s t ↦ (restrictedComp?_eq_some_iff.mp (h s t)).1⟩,
   fun _ s t ↦ (restrictedComp?_of_eq (ranOp_mul_domOp_eq_domOp s t)).trans
     (congrArg some (mul_domOp_mul_ranOp_mul_domOp s t))⟩
/-- In a cat-semigroup `S`, $(s \mid D(R(s) \mid t)) \circ (R(s) \mid t)$ exists and equals `s * t`
in `ofCatSemigroup S` if and only if `S` satisfies the right match-up condition. -/
theorem ofCatSemigroup_comp?_ranOp_mul_iff_isRightMatchUp :
    (∀ s t : S, (ofCatSemigroup S).comp? (s * domOp (ranOp s * t)) (ranOp s * t) = some (s * t)) ↔
      IsRightMatchUp S :=
  ⟨fun h ↦ ⟨fun s t ↦ (restrictedComp?_eq_some_iff.mp (h s t)).1.symm⟩,
   fun _ s t ↦ (restrictedComp?_of_eq (domOp_ranOp_mul_eq_ranOp s t).symm).trans
     (congrArg some (mul_domOp_ranOp_mul_mul_ranOp_mul s t))⟩
end FirstStrongMatchUpLaw
end LocalisableTranscription
end BiactionCategory

/-! ### 4. Distinct Cat-Semigroups with Identical Biaction and Match-Up Characterizations -/

/-- Four-element carrier `{0, e, f, b}` supporting two non-isomorphic four-element subsemigroups of
`Papers.arxiv_2305_08064.PartialFnBiunary (Fin 4)` whose induced cat-semigroups determine the
exact same
`BiactionCategory`. -/
inductive SameBiactionElem : Type
  /-- Distinguished element `0` (`∅` in the first semigroup, `{(2,3),(3,2)}` in the second). -/
  | zero
  /-- Domain projection `e = {(1,1),(2,2),(3,3)}`. -/
  | e
  /-- Range projection `f = {(2,2),(3,3),(4,4)}`. -/
  | f
  /-- Restriction `b = {(2,2),(3,3)}`. -/
  | b
  deriving DecidableEq

section SameBiactionExample
/-- Embedding of `SameBiactionElem` into $PT(\{1,2,3,4\})$ with `0 ↦ ∅`. -/
def SameBiactionElem.toPartialFn₁ : SameBiactionElem → PartialFnBiunary (Fin 4)
  | .zero => ⟨fun _ ↦ none⟩
  | .e => ⟨fun | 0 => some 0 | 1 => some 1 | 2 => some 2 | 3 => none⟩
  | .f => ⟨fun | 0 => none | 1 => some 1 | 2 => some 2 | 3 => some 3⟩
  | .b => ⟨fun | 0 => none | 1 => some 1 | 2 => some 2 | 3 => none⟩
/-- Embedding of `SameBiactionElem` into $PT(\{1,2,3,4\})$ with `0 ↦ {(2,3),(3,2)}`. -/
def SameBiactionElem.toPartialFn₂ : SameBiactionElem → PartialFnBiunary (Fin 4)
  | .zero => ⟨fun | 0 => none | 1 => some 2 | 2 => some 1 | 3 => none⟩
  | x => x.toPartialFn₁
/-- Common retraction of both partial-transformation embeddings back to `SameBiactionElem`. -/
def SameBiactionElem.ofPartialFn (g : PartialFnBiunary (Fin 4)) : SameBiactionElem :=
  if (g.toFun 0).isSome then .e else if (g.toFun 3).isSome then .f
  else if g.toFun 1 = some 1 then .b else .zero
/-- Multiplication table of the first four-element subsemigroup (`0 * 0 = 0`). -/
def SameBiactionElem.mul₁ : SameBiactionElem → SameBiactionElem → SameBiactionElem
  | .zero, _ | _, .zero => .zero | .e, .e => .e | .f, .f => .f | _, _ => .b
/-- Multiplication table of the second four-element subsemigroup (`0 * 0 = b`). -/
def SameBiactionElem.mul₂ : SameBiactionElem → SameBiactionElem → SameBiactionElem
  | .zero, .zero => .b | .zero, _ | _, .zero => .zero | .e, .e => .e | .f, .f => .f | _, _ => .b
/-- Common domain operation on `SameBiactionElem`: `D(0) = D(b) = e`, `D(e) = e`, `D(f) = f`. -/
def SameBiactionElem.dom : SameBiactionElem → SameBiactionElem | .f => .f | _ => .e
/-- Common range operation on `SameBiactionElem`: `R(0) = R(b) = f`, `R(e) = e`, `R(f) = f`. -/
def SameBiactionElem.ran : SameBiactionElem → SameBiactionElem | .e => .e | _ => .f

theorem SameBiactionElem.ofPartialFn_toPartialFn₁ :
    Function.LeftInverse SameBiactionElem.ofPartialFn SameBiactionElem.toPartialFn₁ :=
  fun x ↦ by cases x <;> rfl
theorem SameBiactionElem.ofPartialFn_toPartialFn₂ :
    Function.LeftInverse SameBiactionElem.ofPartialFn SameBiactionElem.toPartialFn₂ :=
  fun x ↦ by cases x <;> rfl
theorem SameBiactionElem.toPartialFn₁_mul (x y : SameBiactionElem) :
    (x.mul₁ y).toPartialFn₁ = x.toPartialFn₁ * y.toPartialFn₁ := by
  apply PartialFnBiunary.ext; funext i; cases x <;> cases y <;> revert i <;> decide
theorem SameBiactionElem.toPartialFn₂_mul (x y : SameBiactionElem) :
    (x.mul₂ y).toPartialFn₂ = x.toPartialFn₂ * y.toPartialFn₂ := by
  apply PartialFnBiunary.ext; funext i; cases x <;> cases y <;> revert i <;> decide
/-- First four-element subsemigroup $S = \{0, e, f, b\} \le PT(\{1,2,3,4\})$ with $0 = \emptyset$.
-/
def sameBiactionSubsemigroup₁ : Subsemigroup (PartialFnBiunary (Fin 4)) where
  carrier := Set.range SameBiactionElem.toPartialFn₁
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x.mul₁ y, x.toPartialFn₁_mul y⟩
/-- Second four-element subsemigroup $T = \{0, e, f, b\} \le PT(\{1,2,3,4\})$ with
$0 = \{(2,3),(3,2)\}$. -/
def sameBiactionSubsemigroup₂ : Subsemigroup (PartialFnBiunary (Fin 4)) where
  carrier := Set.range SameBiactionElem.toPartialFn₂
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x.mul₂ y, x.toPartialFn₂_mul y⟩
/-- First `BiunarySemigroup` structure on `SameBiactionElem` (`0 * 0 = 0`). -/
@[instance_reducible] def sameBiactionBiunary₁ : BiunarySemigroup SameBiactionElem where
  mul := SameBiactionElem.mul₁
  mul_assoc x y z := SameBiactionElem.ofPartialFn_toPartialFn₁.injective <| by
    change ((x.mul₁ y).mul₁ z).toPartialFn₁ = (x.mul₁ (y.mul₁ z)).toPartialFn₁
    simp only [SameBiactionElem.toPartialFn₁_mul, mul_assoc]
  domOp := SameBiactionElem.dom
  ranOp := SameBiactionElem.ran
/-- Second `BiunarySemigroup` structure on `SameBiactionElem` (`0 * 0 = b`). -/
@[instance_reducible] def sameBiactionBiunary₂ : BiunarySemigroup SameBiactionElem where
  mul := SameBiactionElem.mul₂
  mul_assoc x y z := SameBiactionElem.ofPartialFn_toPartialFn₂.injective <| by
    change ((x.mul₂ y).mul₂ z).toPartialFn₂ = (x.mul₂ (y.mul₂ z)).toPartialFn₂
    simp only [SameBiactionElem.toPartialFn₂_mul, mul_assoc]
  domOp := SameBiactionElem.dom
  ranOp := SameBiactionElem.ran
/-- Multiplicative isomorphism `(SameBiactionElem, mul₁) ≃* sameBiactionSubsemigroup₁`. -/
def sameBiactionMulEquiv₁ :
    @MulEquiv SameBiactionElem ↥sameBiactionSubsemigroup₁ sameBiactionBiunary₁.toMul _ :=
  @MulEquiv.mk SameBiactionElem ↥sameBiactionSubsemigroup₁ sameBiactionBiunary₁.toMul _
    ⟨fun x ↦ ⟨x.toPartialFn₁, x, rfl⟩, fun u ↦ SameBiactionElem.ofPartialFn u.1,
      SameBiactionElem.ofPartialFn_toPartialFn₁, by
        rintro ⟨_, x, rfl⟩; exact Subtype.ext
          (congrArg SameBiactionElem.toPartialFn₁ (SameBiactionElem.ofPartialFn_toPartialFn₁ x))⟩
    fun x y ↦ Subtype.ext (x.toPartialFn₁_mul y)
/-- Multiplicative isomorphism `(SameBiactionElem, mul₂) ≃* sameBiactionSubsemigroup₂`. -/
def sameBiactionMulEquiv₂ :
    @MulEquiv SameBiactionElem ↥sameBiactionSubsemigroup₂ sameBiactionBiunary₂.toMul _ :=
  @MulEquiv.mk SameBiactionElem ↥sameBiactionSubsemigroup₂ sameBiactionBiunary₂.toMul _
    ⟨fun x ↦ ⟨x.toPartialFn₂, x, rfl⟩, fun u ↦ SameBiactionElem.ofPartialFn u.1,
      SameBiactionElem.ofPartialFn_toPartialFn₂, by
        rintro ⟨_, x, rfl⟩; exact Subtype.ext
          (congrArg SameBiactionElem.toPartialFn₂ (SameBiactionElem.ofPartialFn_toPartialFn₂ x))⟩
    fun x y ↦ Subtype.ext (x.toPartialFn₂_mul y)

/-- The first biunary structure on `SameBiactionElem` satisfies both congruence conditions. -/
theorem sameBiactionIsCongruence₁ :
    @IsCongruence SameBiactionElem sameBiactionBiunary₁ :=
  @IsCongruence.mk _ sameBiactionBiunary₁
    (@IsLeftCongruence.mk _ sameBiactionBiunary₁
      (@IsPrecatSemigroup.mk _ sameBiactionBiunary₁ (by rintro ⟨⟩ <;> rfl)
        (by rintro ⟨⟩ <;> rfl) (by rintro ⟨⟩ <;> rfl) (by rintro ⟨⟩ <;> rfl) (by rintro ⟨⟩ <;> rfl))
      (by rintro ⟨⟩ ⟨⟩ <;> rfl)) (by rintro ⟨⟩ ⟨⟩ <;> rfl)
/-- The second biunary structure on `SameBiactionElem` satisfies both congruence conditions. -/
theorem sameBiactionIsCongruence₂ :
    @IsCongruence SameBiactionElem sameBiactionBiunary₂ :=
  @IsCongruence.mk _ sameBiactionBiunary₂
    (@IsLeftCongruence.mk _ sameBiactionBiunary₂
      (@IsPrecatSemigroup.mk _ sameBiactionBiunary₂ (by rintro ⟨⟩ <;> rfl)
        (by rintro ⟨⟩ <;> rfl) (by rintro ⟨⟩ <;> rfl) (by rintro ⟨⟩ <;> rfl) (by rintro ⟨⟩ <;> rfl))
      (by rintro ⟨⟩ ⟨⟩ <;> rfl)) (by rintro ⟨⟩ ⟨⟩ <;> rfl)
/-- The first biunary structure on `SameBiactionElem` is a cat-semigroup. -/
theorem sameBiactionIsCat₁ : @IsCatSemigroup SameBiactionElem sameBiactionBiunary₁ :=
  @IsCongruence.toIsCatSemigroup _ sameBiactionBiunary₁ sameBiactionIsCongruence₁
/-- The second biunary structure on `SameBiactionElem` is a cat-semigroup. -/
theorem sameBiactionIsCat₂ : @IsCatSemigroup SameBiactionElem sameBiactionBiunary₂ :=
  @IsCongruence.toIsCatSemigroup _ sameBiactionBiunary₂ sameBiactionIsCongruence₂
/-- The two four-element subsemigroups `sameBiactionSubsemigroup₁` and `sameBiactionSubsemigroup₂`
of `Papers.arxiv_2305_08064.PartialFnBiunary (Fin 4)` are not isomorphic as semigroups. -/
theorem not_nonempty_sameBiaction_mulEquiv :
    ¬ Nonempty (↥sameBiactionSubsemigroup₁ ≃* ↥sameBiactionSubsemigroup₂) := by
  rintro ⟨φ⟩
  let v : ↥sameBiactionSubsemigroup₂ := ⟨SameBiactionElem.toPartialFn₂ .zero, .zero, rfl⟩
  have hu : φ.symm v * φ.symm v = φ.symm v := by
    rcases φ.symm v with ⟨_, x, rfl⟩
    apply Subtype.ext; change _ * _ = _; rw [← SameBiactionElem.toPartialFn₁_mul]; cases x <;> rfl
  have hv : v * v = v := by
    calc v * v = φ (φ.symm v * φ.symm v) := by rw [map_mul, φ.apply_symm_apply]
      _ = v := by rw [hu, φ.apply_symm_apply]
  have h1 := congrFun (congrArg PartialFnBiunary.toFun (congrArg Subtype.val hv)) 1
  simp [v, SameBiactionElem.toPartialFn₂] at h1
/-- Although `sameBiactionBiunary₁` and `sameBiactionBiunary₂` are non-isomorphic as semigroups,
their associated categories with biaction on `SameBiactionElem` are literally equal. -/
theorem ofCatSemigroup_sameBiaction_eq :
    @BiactionCategory.ofCatSemigroup SameBiactionElem sameBiactionBiunary₁ sameBiactionIsCat₁ =
      @BiactionCategory.ofCatSemigroup SameBiactionElem sameBiactionBiunary₂ sameBiactionIsCat₂ :=
  BiactionCategory.ext (funext fun x ↦ funext fun y ↦ by
      by_cases h : SameBiactionElem.ran x = SameBiactionElem.dom y
      · change @restrictedComp? _ sameBiactionBiunary₁ x y =
          @restrictedComp? _ sameBiactionBiunary₂ x y
        rw [@restrictedComp?_of_eq _ sameBiactionBiunary₁ x y h,
          @restrictedComp?_of_eq _ sameBiactionBiunary₂ x y h]
        cases x <;> cases y <;> cases h <;> rfl
      · exact (@restrictedComp?_of_ne _ sameBiactionBiunary₁ x y h).trans
          (@restrictedComp?_of_ne _ sameBiactionBiunary₂ x y h).symm) rfl rfl
    (fun u hu₁ _ a ↦ by
      change u.dom = u at hu₁; change u.mul₁ a = u.mul₂ a
      cases u <;> cases a <;> cases hu₁ <;> rfl)
    (fun a u hu₁ _ ↦ by
      change u.dom = u at hu₁; change a.mul₁ u = a.mul₂ u
      cases a <;> cases u <;> cases hu₁ <;> rfl)
end SameBiactionExample

namespace BiactionCategory
section MatchUpCharacterizations
variable (S : Type u) [BiunarySemigroup S] [IsCatSemigroup S]
/-- If a cat-semigroup `S` satisfies the left match-up condition, then `ofCatSemigroup S` satisfies
`(TC4a)`. -/
theorem isTC4a_ofCatSemigroup_of_isLeftMatchUp [IsLeftMatchUp S] :
    (ofCatSemigroup S).IsTC4a := fun {a b _} hab e ↦ by
  obtain ⟨hcomp, rfl⟩ := restrictedComp?_eq_some_iff.mp hab
  have hea : e.1 * a * domOp b = e.1 * a := by
    rw [← hcomp, mul_assoc, mul_ranOp_self]
  have hc : ranOp (e.1 * a) = domOp (ranOp (e.1 * a) * b) := by
    simpa only [hea] using ranOp_mul_domOp_eq_domOp (e.1 * a) b
  exact (restrictedComp?_of_eq hc).trans <| congrArg some <| by
    rw [ofCatSemigroup_leftAct, ← mul_assoc (e.1 * a), mul_ranOp_self, mul_assoc]
/-- If a cat-semigroup `S` satisfies the right match-up condition, then `ofCatSemigroup S`
satisfies `(TC4b)`. -/
theorem isTC4b_ofCatSemigroup_of_isRightMatchUp [IsRightMatchUp S] :
    (ofCatSemigroup S).IsTC4b := fun {a b _} hab e ↦ by
  obtain ⟨hcomp, rfl⟩ := restrictedComp?_eq_some_iff.mp hab
  have hbe : ranOp a * (b * e.1) = b * e.1 := by
    rw [hcomp, ← mul_assoc, domOp_mul_self]
  have hc : ranOp (a * domOp (b * e.1)) = domOp (b * e.1) := by
    simpa only [hbe] using (domOp_ranOp_mul_eq_ranOp a (b * e.1)).symm
  exact (restrictedComp?_of_eq hc).trans <| congrArg some <| by
    rw [ofCatSemigroup_rightAct, mul_assoc a, domOp_mul_self, ← mul_assoc]
variable {S} in
private theorem ranOp_mul_domOp_of_isTC4a (h4a : (ofCatSemigroup S).IsTC4a)
    (e : (ofCatSemigroup S).identities) (y : S) :
    ranOp (e.1 * domOp y) =
      domOp (ranOp (e.1 * domOp y) * y) :=
  (restrictedComp?_eq_some_iff.mp (h4a ((ofCatSemigroup S).comp?_domOp_self y) e)).1
variable {S} in
private theorem domOp_mul_domOp_of_isTC4a (h4a : (ofCatSemigroup S).IsTC4a)
    (e : (ofCatSemigroup S).identities) (y : S) :
    domOp (e.1 * domOp y) = domOp (e.1 * y) := by
  rw [← domOp_mul_of_ranOp_eq_domOp (ranOp_mul_domOp_of_isTC4a h4a e y),
    mul_domOp_mul_ranOp_mul_domOp]
variable {S} in
private theorem ranOp_mul_domOp_ranOp_of_isTC4b (h4b : (ofCatSemigroup S).IsTC4b)
    (y : S) (e : (ofCatSemigroup S).identities) :
    ranOp (y * domOp (ranOp y * e.1)) =
      domOp (ranOp y * e.1) :=
  (restrictedComp?_eq_some_iff.mp (h4b ((ofCatSemigroup S).comp?_self_ranOp y) e)).1
variable {S} in
private theorem ranOp_ranOp_mul_of_isTC4b (h4b : (ofCatSemigroup S).IsTC4b)
    (y : S) (e : (ofCatSemigroup S).identities) :
    ranOp (ranOp y * e.1) = ranOp (y * e.1) := by
  rw [← ranOp_mul_of_ranOp_eq_domOp (ranOp_mul_domOp_ranOp_of_isTC4b h4b y e),
    mul_domOp_ranOp_mul_mul_ranOp_mul]
/-- The category with biaction `ofCatSemigroup S` determined by a cat-semigroup `S` satisfies
`(TC4)` if and only if `S` satisfies both match-up conditions. -/
theorem isTC4_ofCatSemigroup_iff : (ofCatSemigroup S).IsTC4 ↔ IsMatchUp S := by
  refine ⟨fun ⟨h4a, h4b⟩ ↦ ?_, fun _ ↦
    ⟨isTC4a_ofCatSemigroup_of_isLeftMatchUp S, isTC4b_ofCatSemigroup_of_isRightMatchUp S⟩⟩
  rw [isMatchUp_iff]; refine ⟨⟨fun x y ↦ ?_⟩, ⟨fun x y ↦ ?_⟩⟩
  · have h₁ : ranOp (ranOp x * domOp y) =
        domOp (ranOp (ranOp x * domOp y) * y) :=
      ranOp_mul_domOp_of_isTC4a h4a ((ofCatSemigroup S).ranId x) y
    have h₂ : ranOp (ranOp x * domOp y) =
        ranOp (x * domOp y) :=
      ranOp_ranOp_mul_of_isTC4b h4b x ((ofCatSemigroup S).domId y)
    rwa [h₂] at h₁
  · have h₁ : ranOp (x * domOp (ranOp x * domOp y)) =
        domOp (ranOp x * domOp y) :=
      ranOp_mul_domOp_ranOp_of_isTC4b h4b x ((ofCatSemigroup S).domId y)
    have h₂ : domOp (ranOp x * domOp y) =
        domOp (ranOp x * y) :=
      domOp_mul_domOp_of_isTC4a h4a ((ofCatSemigroup S).ranId x) y
    rw [h₂] at h₁; exact h₁.symm
/-- A cat-semigroup `S` satisfies the left match-up condition if and only if it satisfies the law
$R(s t) = D(R(s t) R(t))$ and `ofCatSemigroup S` satisfies `(TC4a)`. -/
theorem isLeftMatchUp_iff_ranOp_law_and_isTC4a :
    IsLeftMatchUp S ↔
      (∀ s t : S, ranOp (s * t) =
        domOp (ranOp (s * t) * ranOp t)) ∧
      (ofCatSemigroup S).IsTC4a := by
  refine ⟨fun _ ↦ ⟨fun s t ↦ ?_, isTC4a_ofCatSemigroup_of_isLeftMatchUp S⟩,
    fun ⟨hlaw, h4a⟩ ↦ ⟨fun x y ↦ ?_⟩⟩
  · have hst : s * t * domOp (ranOp t) = s * t := by
      rw [domOp_ranOp, mul_assoc, mul_ranOp_self]
    simpa only [hst] using ranOp_mul_domOp_eq_domOp (s * t) (ranOp t)
  · have hd : domOp (ranOp (x * domOp y) * y) =
        domOp (ranOp (x * domOp y) * domOp y) :=
      (domOp_mul_domOp_of_isTC4a h4a ((ofCatSemigroup S).ranId (x * domOp y)) y).symm
    have h₁ := hlaw x (domOp y)
    rw [ranOp_domOp] at h₁; exact h₁.trans hd.symm
/-- Dual characterization of the right match-up condition on a cat-semigroup `S` via the law
$D(s t) = R(D(s) D(s t))$ and `(TC4b)` on `ofCatSemigroup S`. -/
theorem isRightMatchUp_iff_domOp_law_and_isTC4b :
    IsRightMatchUp S ↔
      (∀ s t : S, domOp (s * t) =
        ranOp (domOp s * domOp (s * t))) ∧
      (ofCatSemigroup S).IsTC4b := by
  refine ⟨fun _ ↦ ⟨fun s t ↦ ?_, isTC4b_ofCatSemigroup_of_isRightMatchUp S⟩,
    fun ⟨hlaw, h4b⟩ ↦ ⟨fun x y ↦ ?_⟩⟩
  · have hst : ranOp (domOp s) * (s * t) = s * t := by
      rw [ranOp_domOp, ← mul_assoc, domOp_mul_self]
    simpa only [hst] using domOp_ranOp_mul_eq_ranOp (domOp s) (s * t)
  · have hr : ranOp (x * domOp (ranOp x * y)) =
        ranOp (ranOp x * domOp (ranOp x * y)) :=
      (ranOp_ranOp_mul_of_isTC4b h4b x ((ofCatSemigroup S).domId (ranOp x * y))).symm
    have h₁ := hlaw (ranOp x) y
    rw [domOp_ranOp] at h₁; exact h₁.trans hr.symm
end MatchUpCharacterizations
end BiactionCategory

/-- Three-element semilattice `{0, e, 1}` witnessing that `(TC4a)` on `ofCatSemigroup S` does not
imply the left match-up condition without $R(s t) = D(R(s t) R(t))$. -/
inductive TC4aCounterexampleCarrier : Type
  /-- Absorbing zero element `0` with `D(0) = e` and `R(0) = 1`. -/
  | zero
  /-- Intermediate idempotent `e` with `D(e) = R(e) = e`. -/
  | e
  /-- Identity element `1` with `D(1) = R(1) = 1`. -/
  | one
  deriving DecidableEq

section TC4aCounterexample
/-- Multiplication on `TC4aCounterexampleCarrier` as the chain meet-semilattice `0 < e < 1`. -/
def TC4aCounterexampleCarrier.mul :
    TC4aCounterexampleCarrier → TC4aCounterexampleCarrier → TC4aCounterexampleCarrier
  | .zero, _ | _, .zero => .zero | .one, x | x, .one => x | .e, .e => .e
/-- Biunary semigroup structure on `TC4aCounterexampleCarrier` with `D(0) = e`, `R(0) = 1`, and
`D(x) = R(x) = x` for `x ≠ 0`. -/
instance instBiunaryTC4aCounterexample :
    BiunarySemigroup TC4aCounterexampleCarrier where
  mul := TC4aCounterexampleCarrier.mul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  domOp | .one => .one | _ => .e
  ranOp | .e => .e | _ => .one
/-- `TC4aCounterexampleCarrier` is a cat-semigroup. -/
instance instIsCatSemigroupTC4aCounterexample :
    IsCatSemigroup TC4aCounterexampleCarrier where
  domOp_mul_self := by rintro ⟨⟩ <;> rfl
  mul_ranOp_self := by rintro ⟨⟩ <;> rfl
  domOp_mul_domOp_self := by rintro ⟨⟩ <;> rfl
  domOp_ranOp := by rintro ⟨⟩ <;> rfl
  ranOp_domOp := by rintro ⟨⟩ <;> rfl
  domOp_ranOp_mul {x y} h := by cases x <;> cases y <;> cases h <;> exact ⟨rfl, rfl⟩
/-- `BiactionCategory.ofCatSemigroup TC4aCounterexampleCarrier` satisfies `(TC4a)`. -/
theorem isTC4a_ofCatSemigroup_tc4aCounterexample :
    (BiactionCategory.ofCatSemigroup TC4aCounterexampleCarrier).IsTC4a := by
  rintro a b ab hab ⟨u, hu⟩
  obtain ⟨hcomp, rfl⟩ := restrictedComp?_eq_some_iff.mp hab
  change domOp u = u at hu
  have hc : ranOp (u * a) = domOp (ranOp (u * a) * b) := by
    cases u <;> cases a <;> cases b <;> cases hu <;> cases hcomp <;> rfl
  exact (restrictedComp?_of_eq hc).trans <| congrArg some <| by
    rw [BiactionCategory.ofCatSemigroup_leftAct, ← mul_assoc (u * a), mul_ranOp_self,
      mul_assoc]
/-- `TC4aCounterexampleCarrier` refutes the law $R(s t) = D(R(s t) R(t))$ (at $s = 0, t = e$). -/
theorem not_ranOp_law_tc4aCounterexample :
    ¬ ∀ s t : TC4aCounterexampleCarrier,
      ranOp (s * t) = domOp (ranOp (s * t) * ranOp t) :=
  fun h ↦ by cases h .zero .e
/-- `TC4aCounterexampleCarrier` does not satisfy the left match-up condition despite satisfying
`(TC4a)` on `ofCatSemigroup TC4aCounterexampleCarrier`. -/
theorem not_isLeftMatchUp_tc4aCounterexample :
    ¬ IsLeftMatchUp TC4aCounterexampleCarrier := fun h ↦
  not_ranOp_law_tc4aCounterexample
    ((BiactionCategory.isLeftMatchUp_iff_ranOp_law_and_isTC4a TC4aCounterexampleCarrier).mp h).1
end TC4aCounterexample

/-! ### 5. Biaction Functors and Non-Degenerate Concrete Instantiation -/

/-- A *biaction functor* between categories with biaction `B₁` and `B₂` is an object-free functor
between their underlying categories that commutes with both the left and right identity actions. -/
structure BiactionFunctor {α : Type u} {β : Type v}
    (B₁ : BiactionCategory α) (B₂ : BiactionCategory β)
    extends ObjectFreeFunctor B₁.toObjectFreeCategory B₂.toObjectFreeCategory where
  /-- Preservation of left identity action: $\psi(e \mid s) = \psi(e) \mid \psi(s)$. -/
  map_leftAct' : ∀ (e : B₁.identities) (s : α),
    toFun (B₁.leftAct e s) =
      B₂.leftAct ⟨toFun e.1, toObjectFreeFunctor.map_isIdentity e.2⟩ (toFun s)
  /-- Preservation of right identity action: $\psi(s \mid e) = \psi(s) \mid \psi(e)$. -/
  map_rightAct' : ∀ (s : α) (e : B₁.identities),
    toFun (B₁.rightAct s e) =
      B₂.rightAct (toFun s) ⟨toFun e.1, toObjectFreeFunctor.map_isIdentity e.2⟩

/-- Underlying `ObjectFreeFunctor` of a `BiactionFunctor`. -/
add_decl_doc BiactionFunctor.toObjectFreeFunctor

namespace BiactionFunctor
section API
variable {α : Type u} {β : Type v} {γ : Type w}
  {B₁ : BiactionCategory α} {B₂ : BiactionCategory β} {B₃ : BiactionCategory γ}
/-- Coercion of a `BiactionFunctor` to a function via `FunLike`. -/
instance instFunLike : FunLike (BiactionFunctor B₁ B₂) α β where
  coe F := F.toFun
  coe_injective F G h := by
    rcases F with ⟨⟨_, _, _, _⟩, _, _⟩; rcases G with ⟨⟨_, _, _, _⟩, _, _⟩; congr
@[simp] theorem toFun_eq_coe (F : BiactionFunctor B₁ B₂) : F.toFun = F := rfl
@[simp] theorem coe_toObjectFreeFunctor (F : BiactionFunctor B₁ B₂) :
    ⇑F.toObjectFreeFunctor = F := rfl
/-- Two `BiactionFunctor`s are equal if they agree on all arrows. -/
@[ext] theorem ext {F G : BiactionFunctor B₁ B₂} (h : ∀ x : α, F x = G x) : F = G :=
  DFunLike.ext F G h
@[simp, grind =] theorem map_domOp (F : BiactionFunctor B₁ B₂) (x : α) :
    F (B₁.domOp x) = B₂.domOp (F x) := F.toObjectFreeFunctor.map_domOp x
@[simp, grind =] theorem map_ranOp (F : BiactionFunctor B₁ B₂) (x : α) :
    F (B₁.ranOp x) = B₂.ranOp (F x) := F.toObjectFreeFunctor.map_ranOp x
@[simp, grind .] theorem map_isIdentity (F : BiactionFunctor B₁ B₂) {e : α}
    (he : B₁.IsIdentity e) : B₂.IsIdentity (F e) := F.toObjectFreeFunctor.map_isIdentity he
/-- Every bundled identity of `B₁` maps to an identity of `B₂`. -/
@[grind .] theorem map_coe_isIdentity (F : BiactionFunctor B₁ B₂) (e : B₁.identities) :
    B₂.IsIdentity (F e.1) := F.map_isIdentity e.2
/-- Induced map on bundled identities `B₁.identities → B₂.identities`. -/
def mapId (F : BiactionFunctor B₁ B₂) (e : B₁.identities) : B₂.identities :=
  ⟨F e.1, F.map_isIdentity e.2⟩
theorem mapId_def (F : BiactionFunctor B₁ B₂) (e : B₁.identities) :
    F.mapId e = ⟨F e.1, F.map_isIdentity e.2⟩ := rfl
@[simp, grind =] theorem coe_mapId (F : BiactionFunctor B₁ B₂) (e : B₁.identities) :
    (F.mapId e : β) = F e.1 := rfl
@[simp, grind =] theorem mapId_domId (F : BiactionFunctor B₁ B₂) (x : α) :
    F.mapId (B₁.domId x) = B₂.domId (F x) := Subtype.ext (F.map_domOp x)
@[simp, grind =] theorem mapId_ranId (F : BiactionFunctor B₁ B₂) (x : α) :
    F.mapId (B₁.ranId x) = B₂.ranId (F x) := Subtype.ext (F.map_ranOp x)
/-- Preservation of defined partial composites by a `BiactionFunctor`. -/
theorem map_comp? (F : BiactionFunctor B₁ B₂) {x y z : α} (h : B₁.comp? x y = some z) :
    B₂.comp? (F x) (F y) = some (F z) := F.toObjectFreeFunctor.map_comp? h
@[simp, grind =] theorem map_comp (F : BiactionFunctor B₁ B₂) (x y : α)
    (h : B₁.ranOp x = B₁.domOp y) :
    F (B₁.comp x y h) = B₂.comp (F x) (F y) (by rw [← F.map_ranOp, ← F.map_domOp, h]) :=
  F.toObjectFreeFunctor.map_comp x y h
@[simp, grind =] theorem map_leftAct (F : BiactionFunctor B₁ B₂) (e : B₁.identities) (s : α) :
    F (B₁.leftAct e s) = B₂.leftAct (F.mapId e) (F s) := F.map_leftAct' e s
@[simp, grind =] theorem map_rightAct (F : BiactionFunctor B₁ B₂) (s : α) (e : B₁.identities) :
    F (B₁.rightAct s e) = B₂.rightAct (F s) (F.mapId e) := F.map_rightAct' s e
variable (B₁) in
/-- Identity `BiactionFunctor` on `B₁`. -/
def id : BiactionFunctor B₁ B₁ :=
  ⟨ObjectFreeFunctor.id B₁.toObjectFreeCategory, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
variable (B₁) in
theorem id_def : BiactionFunctor.id B₁ =
    ⟨ObjectFreeFunctor.id B₁.toObjectFreeCategory, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl
@[simp] theorem coe_id : ⇑(BiactionFunctor.id B₁) = _root_.id := rfl
@[simp, grind =] theorem id_apply (x : α) : BiactionFunctor.id B₁ x = x := rfl
@[simp, grind =] theorem mapId_id (e : B₁.identities) : (BiactionFunctor.id B₁).mapId e = e := rfl
/-- Composition of `BiactionFunctor`s. -/
def comp (G : BiactionFunctor B₂ B₃) (F : BiactionFunctor B₁ B₂) : BiactionFunctor B₁ B₃ :=
  ⟨G.toObjectFreeFunctor.comp F.toObjectFreeFunctor, fun _ _ ↦ by simp [mapId_def],
    fun _ _ ↦ by simp [mapId_def]⟩
theorem comp_def (G : BiactionFunctor B₂ B₃) (F : BiactionFunctor B₁ B₂) :
    (G.comp F : α → γ) = G ∘ F := rfl
@[simp] theorem coe_comp (G : BiactionFunctor B₂ B₃) (F : BiactionFunctor B₁ B₂) :
    ⇑(G.comp F) = G ∘ F := rfl
@[simp, grind =] theorem comp_apply (G : BiactionFunctor B₂ B₃) (F : BiactionFunctor B₁ B₂)
    (x : α) : G.comp F x = G (F x) := rfl
@[simp, grind =] theorem mapId_comp (G : BiactionFunctor B₂ B₃) (F : BiactionFunctor B₁ B₂)
    (e : B₁.identities) : (G.comp F).mapId e = G.mapId (F.mapId e) := rfl
@[simp] theorem comp_assoc {δ : Type*} {B₄ : BiactionCategory δ}
    (H : BiactionFunctor B₃ B₄) (G : BiactionFunctor B₂ B₃) (F : BiactionFunctor B₁ B₂) :
    (H.comp G).comp F = H.comp (G.comp F) := rfl
@[simp] theorem id_comp (F : BiactionFunctor B₁ B₂) : (BiactionFunctor.id B₂).comp F = F :=
  ext fun _ ↦ rfl
@[simp] theorem comp_id (F : BiactionFunctor B₁ B₂) : F.comp (BiactionFunctor.id B₁) = F :=
  ext fun _ ↦ rfl
end API

section OfBiunaryHom
variable {S : Type u} {T : Type v} {U : Type w}
  [BiunarySemigroup S] [IsCatSemigroup S]
  [BiunarySemigroup T] [IsCatSemigroup T]
  [BiunarySemigroup U] [IsCatSemigroup U]
/-- Functoriality of `BiactionCategory.ofCatSemigroup`: every homomorphism of cat-semigroups induces
a `BiactionFunctor` between their associated categories with biaction. -/
noncomputable def ofBiunaryHom (f : BiunaryHom S T) :
    BiactionFunctor (BiactionCategory.ofCatSemigroup S) (BiactionCategory.ofCatSemigroup T) where
  toFun := f
  map_domOp' := f.map_domOp
  map_ranOp' := f.map_ranOp
  map_comp?' h := by
    obtain ⟨hxy, rfl⟩ := restrictedComp?_eq_some_iff.mp h
    exact (restrictedComp?_of_eq
      (by rw [← f.map_ranOp, ← f.map_domOp, hxy])).trans (congrArg some (map_mul f _ _).symm)
  map_leftAct' e s := map_mul f e.1 s
  map_rightAct' s e := map_mul f s e.1
theorem ofBiunaryHom_def (f : BiunaryHom S T) : (ofBiunaryHom f : S → T) = f := rfl
@[simp] theorem coe_ofBiunaryHom (f : BiunaryHom S T) : ⇑(ofBiunaryHom f) = f := rfl
@[simp, grind =] theorem ofBiunaryHom_apply (f : BiunaryHom S T) (x : S) :
    ofBiunaryHom f x = f x := rfl
variable (S) in
@[simp, grind =] theorem ofBiunaryHom_id :
    ofBiunaryHom (BiunaryHom.id S) =
      BiactionFunctor.id (BiactionCategory.ofCatSemigroup S) := ext fun _ ↦ rfl
@[simp, grind =] theorem ofBiunaryHom_comp
    (g : BiunaryHom T U) (f : BiunaryHom S T) :
    ofBiunaryHom (g.comp f) = (ofBiunaryHom g).comp (ofBiunaryHom f) := ext fun _ ↦ rfl
end OfBiunaryHom
end BiactionFunctor

section ConcreteInstantiation
/-- For any nonempty set `X`, the set of identities of
`BiactionCategory.ofCatSemigroup (PartialFnBiunary X)` is nontrivial. -/
instance instNontrivialIdentitiesPartialFnBiunary {X : Type u} [Nonempty X] :
    Nontrivial (BiactionCategory.ofCatSemigroup (PartialFnBiunary X)).identities := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let B := BiactionCategory.ofCatSemigroup (PartialFnBiunary X)
  refine ⟨B.domId ⟨fun _ ↦ none⟩, B.domId ⟨fun x ↦ some x⟩, fun h ↦ ?_⟩
  have hx := congrFun (congrArg PartialFnBiunary.toFun (congrArg Subtype.val h)) x₀
  simp [B] at hx

/-- Non-degenerate concrete instantiation on $PT(\mathrm{Bool})$: the carrier and identity subtype
are nontrivial, and `BiactionCategory.ofCatSemigroup (PartialFnBiunary Bool)` satisfies
`IsEhresmannBiaction`. -/
theorem isEhresmannBiaction_partialFnBiunary_bool :
    Nontrivial (PartialFnBiunary Bool) ∧
      Nontrivial (BiactionCategory.ofCatSemigroup (PartialFnBiunary Bool)).identities ∧
      (BiactionCategory.ofCatSemigroup (PartialFnBiunary Bool)).IsEhresmannBiaction :=
  ⟨inferInstance, inferInstance,
    BiactionCategory.isEhresmannBiaction_ofCatSemigroup_of_isEhresmann
      (PartialFnBiunary Bool)⟩
end ConcreteInstantiation

end Papers.arxiv_2305_08064
