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

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.GroupTheory.Congruence.Hom

import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Biunary Semigroups, Precat-Semigroups, and Subclasses

Algebraic foundation for biunary semigroups, their morphisms, subsemigroups, congruences,
varieties and quasivarieties, and the hierarchy of precat-semigroups and subclasses studied by Tim
Stokes (`arXiv:2305.08064v2`, Section 1 and Subsections 2.1–2.7).

## Main declarations

- **Biunary semigroups and universal algebra**: `Papers.arxiv_2305_08064.BiunarySemigroup`,
  `Papers.arxiv_2305_08064.domOp`,
  `Papers.arxiv_2305_08064.ranOp`, `Papers.arxiv_2305_08064.BiunarySemigroup.ext`,
  `Papers.arxiv_2305_08064.BiunarySemigroup.ext_iff`,
  `Papers.arxiv_2305_08064.BiunaryHom`, `Papers.arxiv_2305_08064.BiunaryEquiv`,
  `Papers.arxiv_2305_08064.BiunarySubsemigroup`,
  `Papers.arxiv_2305_08064.BiunaryCon`, `Papers.arxiv_2305_08064.BiunaryTerm`,
  `Papers.arxiv_2305_08064.BiunaryEquation`,
  `Papers.arxiv_2305_08064.BiunaryVariety`, `Papers.arxiv_2305_08064.BiunaryQuasiEquation`,
  `Papers.arxiv_2305_08064.BiunaryQuasivariety`.
- **Precat-semigroups and subclasses**: `Papers.arxiv_2305_08064.IsPrecatSemigroup`,
  `Papers.arxiv_2305_08064.projections`,
  `Papers.arxiv_2305_08064.IsCatSemigroup`, `Papers.arxiv_2305_08064.IsLeftCongruence`,
  `Papers.arxiv_2305_08064.IsRightCongruence`,
  `Papers.arxiv_2305_08064.IsCongruence`, `Papers.arxiv_2305_08064.IsLeftWeakCongruence`,
  `Papers.arxiv_2305_08064.IsRightWeakCongruence`,
  `Papers.arxiv_2305_08064.IsWeakCongruence`,
  `Papers.arxiv_2305_08064.IsWeakCongruence.toIsCatSemigroup`,
  `Papers.arxiv_2305_08064.IsCongruence.toIsCatSemigroup`,
  `Papers.arxiv_2305_08064.IsStrongMatchUp`, `Papers.arxiv_2305_08064.IsLeftMatchUp`,
  `Papers.arxiv_2305_08064.IsRightMatchUp`, `Papers.arxiv_2305_08064.IsMatchUp`,
  `Papers.arxiv_2305_08064.IsProjectionBand`,
  `Papers.arxiv_2305_08064.IsProjectionSemilattice`,
  `Papers.arxiv_2305_08064.IsLeftSemiLocalisable`,
  `Papers.arxiv_2305_08064.IsRightSemiLocalisable`, `Papers.arxiv_2305_08064.IsLocalisable`,
  `Papers.arxiv_2305_08064.biunaryOfBand`,
  `Papers.arxiv_2305_08064.IsEhresmann`, `Papers.arxiv_2305_08064.IsDAmple`,
  `Papers.arxiv_2305_08064.IsLeftRestriction`,
  `Papers.arxiv_2305_08064.IsLeftRestrictionWithRange`,
  `Papers.arxiv_2305_08064.ranOp_le_of_mul_eq_self`, and the concrete
  carrier `Papers.arxiv_2305_08064.PartialFnBiunary` ($PT(X)$).

## Source correspondence

- `main.tex` (`arXiv:2305.08064v2`):
  - Section 1 (`\label{sec:intro}`, lines 64–95): `Papers.arxiv_2305_08064.IsLocalisable`,
    `Papers.arxiv_2305_08064.IsEhresmann`, `Papers.arxiv_2305_08064.PartialFnBiunary`.
  - Subsection 2.1 (Definitions 2.1–2.2, lines 134–179):
    `Papers.arxiv_2305_08064.IsPrecatSemigroup`,
    `Papers.arxiv_2305_08064.projections`, `Papers.arxiv_2305_08064.IsCatSemigroup`,
    `Papers.arxiv_2305_08064.IsLeftCongruence`,
    `Papers.arxiv_2305_08064.IsRightCongruence`, `Papers.arxiv_2305_08064.IsCongruence`,
    `Papers.arxiv_2305_08064.IsLeftWeakCongruence`,
    `Papers.arxiv_2305_08064.IsRightWeakCongruence`,
    `Papers.arxiv_2305_08064.IsWeakCongruence`, `Papers.arxiv_2305_08064.IsStrongMatchUp`,
    `Papers.arxiv_2305_08064.IsLeftMatchUp`, `Papers.arxiv_2305_08064.IsRightMatchUp`,
    `Papers.arxiv_2305_08064.IsMatchUp`,
    `Papers.arxiv_2305_08064.IsLeftSemiLocalisable`,
    `Papers.arxiv_2305_08064.IsRightSemiLocalisable`, `Papers.arxiv_2305_08064.IsDAmple`,
    `Papers.arxiv_2305_08064.IsLeftRestrictionWithRange`.
  - Subsections 2.2–2.7 (`\label{fbv}`, lines 180–423): `Papers.arxiv_2305_08064.BiunaryVariety`,
    `Papers.arxiv_2305_08064.BiunaryQuasivariety`,
    `Papers.arxiv_2305_08064.IsWeakCongruence.toIsCatSemigroup`,
    `Papers.arxiv_2305_08064.IsCongruence.toIsCatSemigroup`,
    `Papers.arxiv_2305_08064.isLocalisable_iff_congruence_and_projectionBand`,
    `Papers.arxiv_2305_08064.isLocalisable_iff_left_and_right_semiLocalisable`,
    `Papers.arxiv_2305_08064.biunaryOfBand`,
    `Papers.arxiv_2305_08064.mul_domOp_mul_ranOp_mul_domOp`,
    `Papers.arxiv_2305_08064.mul_domOp_ranOp_mul_mul_ranOp_mul`,
    `Papers.arxiv_2305_08064.IsLeftRestriction`, `Papers.arxiv_2305_08064.domOp_mul_mul_domOp`,
    `Papers.arxiv_2305_08064.ranOp_le_of_mul_eq_self`.

## Formalization Notes

In `arXiv:2305.08064v2`, Definition 2.2 (`main.tex`, line 170) prints the right match-up condition
with a typographical transposition in the innermost product as $D(R(x)y) = R(x D(R(y)x))$ rather
than the dual law $D(R(x)y) = R(x D(R(x)y))$ used in Proposition 2.8 and
Subsection 2.4 (`main.tex`, lines 250–254). `Papers.arxiv_2305_08064.IsRightMatchUp` formalizes
the intended dual
law `domOp (ranOp x * y) = ranOp (x * domOp (ranOp x * y))`.
-/

@[expose] public section

namespace Papers.arxiv_2305_08064
universe u v w

/-! ### 1. Biunary Semigroups, Morphisms, Subsemigroups, Congruences, and Products -/

/-- A *biunary semigroup* is a semigroup equipped with unary domain and range operations
`domOp` ($D$) and `ranOp` ($R$). -/
class BiunarySemigroup (S : Type u) extends Semigroup S where
  /-- The unary domain operation $D : S \to S$. -/
  domOp : S → S
  /-- The unary range operation $R : S \to S$. -/
  ranOp : S → S

export BiunarySemigroup (domOp ranOp)

/-- Extensionality for `BiunarySemigroup` instances on a common carrier `S`. -/
@[ext] theorem BiunarySemigroup.ext {S : Type u} {inst₁ inst₂ : BiunarySemigroup S}
    (hmul : ∀ x y : S, inst₁.mul x y = inst₂.mul x y)
    (hdom : inst₁.domOp = inst₂.domOp) (hran : inst₁.ranOp = inst₂.ranOp) : inst₁ = inst₂ := by
  cases inst₁ with | @mk s₁ d₁ r₁ =>
  cases inst₂ with | @mk s₂ d₂ r₂ =>
  cases s₁ with | @mk m₁ _ =>
  cases s₂ with | @mk m₂ _ =>
  cases m₁; cases m₂
  have hm : _ = _ := funext fun x ↦ funext (hmul x)
  subst hm hdom hran; rfl

/-- A homomorphism of biunary semigroups is a semigroup homomorphism preserving `domOp` and
`ranOp`. -/
structure BiunaryHom (S : Type u) (T : Type v) [BiunarySemigroup S] [BiunarySemigroup T]
    extends S →ₙ* T where
  /-- Preservation of `domOp`. -/
  map_domOp' : ∀ x : S, toFun (domOp x) = domOp (toFun x)
  /-- Preservation of `ranOp`. -/
  map_ranOp' : ∀ x : S, toFun (ranOp x) = ranOp (toFun x)

/-- The underlying semigroup homomorphism of a `BiunaryHom`. -/
add_decl_doc BiunaryHom.toMulHom

namespace BiunaryHom
section Basic
variable {S : Type u} {T : Type v} {U : Type w}
  [BiunarySemigroup S] [BiunarySemigroup T] [BiunarySemigroup U]
/-- Coercion of a `BiunaryHom` to a function via `FunLike`. -/
instance instFunLike : FunLike (BiunaryHom S T) S T where
  coe f := f.toFun
  coe_injective f g h := by rcases f with ⟨⟨_, _⟩, _, _⟩; rcases g with ⟨⟨_, _⟩, _, _⟩; congr
/-- Every `BiunaryHom` is a multiplication-preserving homomorphism. -/
instance instMulHomClass : MulHomClass (BiunaryHom S T) S T where map_mul f := f.map_mul'
@[simp] theorem toFun_eq_coe (f : BiunaryHom S T) : f.toFun = f := rfl
@[simp] theorem coe_toMulHom (f : BiunaryHom S T) : ⇑f.toMulHom = f := rfl
@[simp] theorem coe_mk (f : S →ₙ* T) (hd hr) : ⇑(BiunaryHom.mk f hd hr) = f := rfl
/-- Two `BiunaryHom`s are equal if they agree pointwise. -/
@[ext] theorem ext {f g : BiunaryHom S T} (h : ∀ x : S, f x = g x) : f = g := DFunLike.ext f g h
@[simp, grind =]
theorem map_domOp (f : BiunaryHom S T) (x : S) : f (domOp x) = domOp (f x) := f.map_domOp' x
@[simp, grind =]
theorem map_ranOp (f : BiunaryHom S T) (x : S) : f (ranOp x) = ranOp (f x) := f.map_ranOp' x
variable (S) in
/-- The identity morphism on a biunary semigroup `S`. -/
def id : BiunaryHom S S := ⟨MulHom.id S, fun _ ↦ rfl, fun _ ↦ rfl⟩
variable (S) in
theorem id_def : BiunaryHom.id S = ⟨MulHom.id S, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp] theorem coe_id : ⇑(BiunaryHom.id S) = _root_.id := rfl
@[simp, grind =] theorem id_apply (x : S) : BiunaryHom.id S x = x := rfl
/-- Composition of morphisms of biunary semigroups. -/
def comp (g : BiunaryHom T U) (f : BiunaryHom S T) : BiunaryHom S U :=
  ⟨g.toMulHom.comp f.toMulHom, fun x ↦ by simp, fun x ↦ by simp⟩
theorem comp_def (g : BiunaryHom T U) (f : BiunaryHom S T) : (g.comp f : S → U) = g ∘ f := rfl
@[simp] theorem coe_comp (g : BiunaryHom T U) (f : BiunaryHom S T) : ⇑(g.comp f) = g ∘ f := rfl
@[simp, grind =]
theorem comp_apply (g : BiunaryHom T U) (f : BiunaryHom S T) (x : S) : g.comp f x = g (f x) := rfl
@[simp] theorem comp_assoc {V : Type*} [BiunarySemigroup V]
    (h : BiunaryHom U V) (g : BiunaryHom T U) (f : BiunaryHom S T) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
@[simp] theorem id_comp (f : BiunaryHom S T) : (BiunaryHom.id T).comp f = f := ext fun _ ↦ rfl
@[simp] theorem comp_id (f : BiunaryHom S T) : f.comp (BiunaryHom.id S) = f := ext fun _ ↦ rfl
end Basic
end BiunaryHom

/-- An isomorphism of biunary semigroups is a multiplicative isomorphism preserving `domOp` and
`ranOp`. -/
structure BiunaryEquiv (S : Type u) (T : Type v) [BiunarySemigroup S] [BiunarySemigroup T]
    extends S ≃* T where
  /-- Preservation of `domOp`. -/
  map_domOp' : ∀ x : S, toFun (domOp x) = domOp (toFun x)
  /-- Preservation of `ranOp`. -/
  map_ranOp' : ∀ x : S, toFun (ranOp x) = ranOp (toFun x)

/-- The underlying multiplicative isomorphism of a `BiunaryEquiv`. -/
add_decl_doc BiunaryEquiv.toMulEquiv

namespace BiunaryEquiv
section Basic
variable {S : Type u} {T : Type v} {U : Type w}
  [BiunarySemigroup S] [BiunarySemigroup T] [BiunarySemigroup U]
/-- `EquivLike` instance for `BiunaryEquiv`. -/
instance instEquivLike : EquivLike (BiunaryEquiv S T) S T where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    rcases e₁ with ⟨⟨⟨_, _, _, _⟩, _⟩, _, _⟩; rcases e₂ with ⟨⟨⟨_, _, _, _⟩, _⟩, _, _⟩; congr
/-- `MulEquivClass` instance for `BiunaryEquiv`. -/
instance instMulEquivClass : MulEquivClass (BiunaryEquiv S T) S T where map_mul e := e.map_mul'
@[simp] theorem coe_toMulEquiv (e : BiunaryEquiv S T) : ⇑e.toMulEquiv = e := rfl
@[simp] theorem coe_mk (e : S ≃* T) (hd hr) : ⇑(BiunaryEquiv.mk e hd hr) = e := rfl
/-- Two `BiunaryEquiv`s are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : BiunaryEquiv S T} (h : ∀ x : S, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
@[simp, grind =]
theorem map_domOp (e : BiunaryEquiv S T) (x : S) : e (domOp x) = domOp (e x) := e.map_domOp' x
@[simp, grind =]
theorem map_ranOp (e : BiunaryEquiv S T) (x : S) : e (ranOp x) = ranOp (e x) := e.map_ranOp' x
/-- View a `BiunaryEquiv` as a `BiunaryHom`. -/
def toBiunaryHom (e : BiunaryEquiv S T) : BiunaryHom S T :=
  ⟨e.toMulEquiv.toMulHom, e.map_domOp', e.map_ranOp'⟩
@[simp] theorem coe_toBiunaryHom (e : BiunaryEquiv S T) : ⇑e.toBiunaryHom = e := rfl
@[simp, grind =]
theorem toBiunaryHom_apply (e : BiunaryEquiv S T) (x : S) : e.toBiunaryHom x = e x := rfl
variable (S) in
/-- The identity isomorphism of a biunary semigroup `S`. -/
def refl : BiunaryEquiv S S := ⟨MulEquiv.refl S, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem coe_refl : ⇑(BiunaryEquiv.refl S) = _root_.id := rfl
@[simp, grind =] theorem refl_apply (x : S) : BiunaryEquiv.refl S x = x := rfl
/-- Inverse of a `BiunaryEquiv`. -/
def symm (e : BiunaryEquiv S T) : BiunaryEquiv T S where
  toMulEquiv := e.toMulEquiv.symm
  map_domOp' y := e.toMulEquiv.injective <|
    (e.toMulEquiv.apply_symm_apply (domOp y)).trans
      ((e.map_domOp' _).trans (congrArg domOp (e.toMulEquiv.apply_symm_apply y))).symm
  map_ranOp' y := e.toMulEquiv.injective <|
    (e.toMulEquiv.apply_symm_apply (ranOp y)).trans
      ((e.map_ranOp' _).trans (congrArg ranOp (e.toMulEquiv.apply_symm_apply y))).symm
@[simp] theorem toMulEquiv_symm (e : BiunaryEquiv S T) :
    (BiunaryEquiv.symm e).toMulEquiv = e.toMulEquiv.symm := rfl
@[simp, grind =] theorem apply_symm_apply (e : BiunaryEquiv S T) (y : T) :
    e (e.symm y) = y := e.toMulEquiv.apply_symm_apply y
@[simp, grind =] theorem symm_apply_apply (e : BiunaryEquiv S T) (x : S) :
    e.symm (e x) = x := e.toMulEquiv.symm_apply_apply x
@[simp] theorem symm_symm (e : BiunaryEquiv S T) : e.symm.symm = e := rfl
@[simp] theorem refl_symm : (BiunaryEquiv.refl S).symm = BiunaryEquiv.refl S := rfl
/-- Composition of `BiunaryEquiv`s. -/
def trans (e₁ : BiunaryEquiv S T) (e₂ : BiunaryEquiv T U) : BiunaryEquiv S U :=
  ⟨e₁.toMulEquiv.trans e₂.toMulEquiv, fun x ↦ by simp [MulEquiv.trans_apply],
    fun x ↦ by simp [MulEquiv.trans_apply]⟩
@[simp] theorem coe_trans (e₁ : BiunaryEquiv S T) (e₂ : BiunaryEquiv T U) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl
@[simp, grind =] theorem trans_apply (e₁ : BiunaryEquiv S T) (e₂ : BiunaryEquiv T U) (x : S) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl
@[simp] theorem refl_trans (e : BiunaryEquiv S T) : (BiunaryEquiv.refl S).trans e = e :=
  ext fun _ ↦ rfl
@[simp] theorem trans_refl (e : BiunaryEquiv S T) : e.trans (BiunaryEquiv.refl T) = e :=
  ext fun _ ↦ rfl
@[simp] theorem symm_trans_self (e : BiunaryEquiv S T) :
    e.symm.trans e = BiunaryEquiv.refl T := ext e.apply_symm_apply
@[simp] theorem self_trans_symm (e : BiunaryEquiv S T) :
    e.trans e.symm = BiunaryEquiv.refl S := ext e.symm_apply_apply
@[simp] theorem trans_assoc {V : Type*} [BiunarySemigroup V]
    (e₁ : BiunaryEquiv S T) (e₂ : BiunaryEquiv T U) (e₃ : BiunaryEquiv U V) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := rfl
/-- Construct a `BiunaryEquiv` from a bijective `BiunaryHom`. -/
noncomputable def ofBijective (f : BiunaryHom S T) (hf : Function.Bijective f) :
    BiunaryEquiv S T := ⟨MulEquiv.ofBijective f.toMulHom hf, f.map_domOp, f.map_ranOp⟩
@[simp] theorem coe_ofBijective (f : BiunaryHom S T) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl
@[simp, grind =] theorem ofBijective_apply (f : BiunaryHom S T) (hf : Function.Bijective f)
    (x : S) : ofBijective f hf x = f x := rfl
end Basic
end BiunaryEquiv

/-- A *biunary subsemigroup* of `S` is a subsemigroup closed under `domOp` and `ranOp`. -/
structure BiunarySubsemigroup (S : Type u) [BiunarySemigroup S] extends Subsemigroup S where
  /-- Closure under `domOp`. -/
  domOp_mem' : ∀ {x : S}, x ∈ carrier → domOp x ∈ carrier
  /-- Closure under `ranOp`. -/
  ranOp_mem' : ∀ {x : S}, x ∈ carrier → ranOp x ∈ carrier

/-- The underlying `Subsemigroup` of a `BiunarySubsemigroup`. -/
add_decl_doc BiunarySubsemigroup.toSubsemigroup

namespace BiunarySubsemigroup
variable {S : Type u} [BiunarySemigroup S]
/-- `SetLike` instance for `BiunarySubsemigroup`. -/
instance instSetLike : SetLike (BiunarySubsemigroup S) S where
  coe U := U.carrier
  coe_injective U V h := by rcases U with ⟨⟨_, _⟩, _, _⟩; rcases V with ⟨⟨_, _⟩, _, _⟩; congr
/-- `MulMemClass` instance for `BiunarySubsemigroup`. -/
instance instMulMemClass : MulMemClass (BiunarySubsemigroup S) S where
  mul_mem := fun {_ _ _} ha hb ↦ Subsemigroup.mul_mem' _ ha hb
@[simp] theorem coe_toSubsemigroup (U : BiunarySubsemigroup S) : (U.toSubsemigroup : Set S) = U :=
  rfl
/-- Two `BiunarySubsemigroup`s are equal if they have the same elements. -/
@[ext] theorem ext {U V : BiunarySubsemigroup S} (h : ∀ x : S, x ∈ U ↔ x ∈ V) : U = V :=
  SetLike.ext h
/-- Closure of a `BiunarySubsemigroup` under `domOp`. -/
theorem domOp_mem (U : BiunarySubsemigroup S) {x : S} (hx : x ∈ U) : domOp x ∈ U := U.domOp_mem' hx
/-- Closure of a `BiunarySubsemigroup` under `ranOp`. -/
theorem ranOp_mem (U : BiunarySubsemigroup S) {x : S} (hx : x ∈ U) : ranOp x ∈ U := U.ranOp_mem' hx
/-- Induced `BiunarySemigroup` structure on a `BiunarySubsemigroup`. -/
instance instBiunarySemigroupSubtype (U : BiunarySubsemigroup S) : BiunarySemigroup ↥U where
  toSemigroup := inferInstance
  domOp x := ⟨domOp x.1, U.domOp_mem x.2⟩
  ranOp x := ⟨ranOp x.1, U.ranOp_mem x.2⟩
@[simp, norm_cast, grind =]
theorem coe_domOp (U : BiunarySubsemigroup S) (x : ↥U) : ((domOp x : ↥U) : S) = domOp (x : S) :=
  rfl
@[simp, norm_cast, grind =]
theorem coe_ranOp (U : BiunarySubsemigroup S) (x : ↥U) : ((ranOp x : ↥U) : S) = ranOp (x : S) :=
  rfl
/-- The canonical inclusion `BiunaryHom` of a `BiunarySubsemigroup` into `S`. -/
def subtype (U : BiunarySubsemigroup S) : BiunaryHom ↥U S :=
  ⟨MulMemClass.subtype U, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem coe_subtype (U : BiunarySubsemigroup S) : ⇑U.subtype = Subtype.val := rfl
@[simp, grind =]
theorem subtype_apply (U : BiunarySubsemigroup S) (x : ↥U) : U.subtype x = (x : S) := rfl
/-- The inclusion morphism `U.subtype` is injective. -/
theorem subtype_injective (U : BiunarySubsemigroup S) : Function.Injective U.subtype :=
  Subtype.coe_injective
end BiunarySubsemigroup

/-- A *biunary congruence* on `S` is a multiplicative congruence `Con S` that also preserves
`domOp` and `ranOp`. -/
structure BiunaryCon (S : Type u) [BiunarySemigroup S] extends Con S where
  /-- Construct a `BiunaryCon` from a `Con S` preserving `domOp` and `ranOp`. -/
  ofCon ::
  /-- Compatibility of the congruence with `domOp`. -/
  domOp' : ∀ {x y : S}, r x y → r (domOp x) (domOp y)
  /-- Compatibility of the congruence with `ranOp`. -/
  ranOp' : ∀ {x y : S}, r x y → r (ranOp x) (ranOp y)

/-- The underlying multiplicative congruence `Con S` of a `BiunaryCon`. -/
add_decl_doc BiunaryCon.toCon

namespace BiunaryCon
variable {S : Type u} [BiunarySemigroup S]
/-- Coercion of a `BiunaryCon` to its underlying binary relation. -/
instance instFunLike : FunLike (BiunaryCon S) S (S → Prop) where
  coe c := c.r
  coe_injective c d h := by
    rcases c with ⟨⟨⟨_, _⟩, _⟩, _, _⟩; rcases d with ⟨⟨⟨_, _⟩, _⟩, _, _⟩
    have hr : _ = _ := h; subst hr; rfl
@[simp] theorem rel_eq_coe (c : BiunaryCon S) : c.r = c := rfl
@[simp] theorem coe_toCon (c : BiunaryCon S) : ⇑c.toCon = c := rfl
/-- Two `BiunaryCon`s are equal if they relate the same pairs of elements. -/
@[ext] theorem ext {c d : BiunaryCon S} (h : ∀ x y : S, c x y ↔ d x y) : c = d :=
  DFunLike.coe_injective <| funext fun x ↦ funext fun y ↦ propext (h x y)
/-- Reflexivity of a `BiunaryCon`. -/
protected theorem refl (c : BiunaryCon S) (x : S) : c x x := c.toCon.refl x
/-- Symmetry of a `BiunaryCon`. -/
protected theorem symm {c : BiunaryCon S} {x y : S} (h : c x y) : c y x := c.toCon.symm h
/-- Transitivity of a `BiunaryCon`. -/
protected theorem trans {c : BiunaryCon S} {x y z : S} (h₁ : c x y) (h₂ : c y z) : c x z :=
  c.toCon.trans h₁ h₂
/-- Multiplicative compatibility of a `BiunaryCon`. -/
protected theorem mul {c : BiunaryCon S} {w x y z : S} (h₁ : c w x) (h₂ : c y z) :
    c (w * y) (x * z) := c.toCon.mul h₁ h₂
/-- Compatibility of a `BiunaryCon` with `domOp`. -/
protected theorem domOp {c : BiunaryCon S} {x y : S} (h : c x y) : c (domOp x) (domOp y) :=
  c.domOp' h
/-- Compatibility of a `BiunaryCon` with `ranOp`. -/
protected theorem ranOp {c : BiunaryCon S} {x y : S} (h : c x y) : c (ranOp x) (ranOp y) :=
  c.ranOp' h
/-- The quotient type of `S` modulo a biunary congruence `c`. -/
protected def Quotient (c : BiunaryCon S) : Type u := c.toCon.Quotient
/-- Induced `BiunarySemigroup` structure on `c.Quotient`. -/
instance instBiunarySemigroupQuotient (c : BiunaryCon S) : BiunarySemigroup c.Quotient where
  toSemigroup := Con.semigroup c.toCon
  domOp := Quotient.map' domOp fun _ _ h ↦ c.domOp h
  ranOp := Quotient.map' ranOp fun _ _ h ↦ c.ranOp h
/-- The natural quotient `BiunaryHom` from `S` onto `c.Quotient`. -/
def mk (c : BiunaryCon S) : BiunaryHom S c.Quotient :=
  ⟨Con.mkMulHom c.toCon, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- The quotient homomorphism `c.mk` is surjective. -/
theorem mk_surjective (c : BiunaryCon S) : Function.Surjective c.mk := Quotient.mk''_surjective
@[simp, grind =]
theorem mk_eq_iff {c : BiunaryCon S} {x y : S} : c.mk x = c.mk y ↔ c x y := c.toCon.eq
/-- Quotient induction principle for `c.Quotient`. -/
@[elab_as_elim]
protected theorem induction_on {c : BiunaryCon S} {P : c.Quotient → Prop} (q : c.Quotient)
    (h : ∀ x : S, P (c.mk x)) : P q := Quotient.inductionOn' q h
/-- The kernel biunary congruence of a `BiunaryHom`. -/
def ker {T : Type v} [BiunarySemigroup T] (f : BiunaryHom S T) : BiunaryCon S where
  toCon := Con.ker f
  domOp' h := by change f (domOp _) = f (domOp _); rw [f.map_domOp, f.map_domOp, h]
  ranOp' h := by change f (ranOp _) = f (ranOp _); rw [f.map_ranOp, f.map_ranOp, h]
@[simp, grind =]
theorem ker_rel {T : Type v} [BiunarySemigroup T] (f : BiunaryHom S T) {x y : S} :
    ker f x y ↔ f x = f y := Iff.rfl
@[simp] theorem ker_mk (c : BiunaryCon S) : ker c.mk = c := ext fun _ _ ↦ c.mk_eq_iff
end BiunaryCon

section Products
variable {S : Type u} {T : Type v} [BiunarySemigroup S] [BiunarySemigroup T]
/-- Coordinatewise `BiunarySemigroup` structure on an indexed `Pi` product. -/
instance instPiBiunarySemigroup {ι : Type*} {F : ι → Type*} [∀ i, BiunarySemigroup (F i)] :
    BiunarySemigroup (∀ i, F i) where
  toSemigroup := inferInstance
  domOp f i := domOp (f i)
  ranOp f i := ranOp (f i)
@[simp, grind =]
theorem pi_domOp_apply {ι : Type*} {F : ι → Type*} [∀ i, BiunarySemigroup (F i)]
    (f : ∀ i, F i) (i : ι) : domOp f i = domOp (f i) := rfl
@[simp, grind =]
theorem pi_ranOp_apply {ι : Type*} {F : ι → Type*} [∀ i, BiunarySemigroup (F i)]
    (f : ∀ i, F i) (i : ι) : ranOp f i = ranOp (f i) := rfl
/-- Componentwise `BiunarySemigroup` structure on a binary product `S × T`. -/
instance instProdBiunarySemigroup : BiunarySemigroup (S × T) where
  toSemigroup := inferInstance
  domOp p := (domOp p.1, domOp p.2)
  ranOp p := (ranOp p.1, ranOp p.2)
@[simp, grind =] theorem prod_fst_domOp (p : S × T) : (domOp p).1 = domOp p.1 := rfl
@[simp, grind =] theorem prod_snd_domOp (p : S × T) : (domOp p).2 = domOp p.2 := rfl
@[simp, grind =] theorem prod_fst_ranOp (p : S × T) : (ranOp p).1 = ranOp p.1 := rfl
@[simp, grind =] theorem prod_snd_ranOp (p : S × T) : (ranOp p).2 = ranOp p.2 := rfl
@[simp, grind =] theorem prod_mk_domOp (s : S) (t : T) : domOp (s, t) = (domOp s, domOp t) := rfl
@[simp, grind =] theorem prod_mk_ranOp (s : S) (t : T) : ranOp (s, t) = (ranOp s, ranOp t) := rfl
end Products

/-! ### 2. Universal Algebra of Biunary Semigroups (Varieties and Quasivarieties) -/

/-- Formal first-order algebraic terms over variable alphabet `α` in the signature `(· * ·, D, R)`
of biunary semigroups. -/
inductive BiunaryTerm (α : Type u) : Type u
  /-- Variable term. -/
  | var : α → BiunaryTerm α
  /-- Formal product of two terms. -/
  | mul : BiunaryTerm α → BiunaryTerm α → BiunaryTerm α
  /-- Formal domain operation applied to a term. -/
  | dom : BiunaryTerm α → BiunaryTerm α
  /-- Formal range operation applied to a term. -/
  | ran : BiunaryTerm α → BiunaryTerm α
  deriving DecidableEq

namespace BiunaryTerm
section Eval
variable {α : Type u} {S : Type v} {T : Type w} [BiunarySemigroup S] [BiunarySemigroup T]
/-- Evaluate a `BiunaryTerm α` in a `BiunarySemigroup S` under variable assignment `v : α → S`. -/
def eval (v : α → S) : BiunaryTerm α → S
  | .var a => v a
  | .mul t₁ t₂ => t₁.eval v * t₂.eval v
  | .dom t => domOp (t.eval v)
  | .ran t => ranOp (t.eval v)
theorem eval_def (v : α → S) (t : BiunaryTerm α) :
    t.eval v = match t with
      | .var a => v a | .mul t₁ t₂ => t₁.eval v * t₂.eval v
      | .dom t₀ => domOp (t₀.eval v) | .ran t₀ => ranOp (t₀.eval v) := by cases t <;> rfl
@[simp, grind =] theorem eval_var (v : α → S) (a : α) : (var a).eval v = v a := rfl
@[simp, grind =] theorem eval_mul (v : α → S) (t₁ t₂ : BiunaryTerm α) :
    (mul t₁ t₂).eval v = t₁.eval v * t₂.eval v := rfl
@[simp, grind =]
theorem eval_dom (v : α → S) (t : BiunaryTerm α) : (dom t).eval v = domOp (t.eval v) := rfl
@[simp, grind =]
theorem eval_ran (v : α → S) (t : BiunaryTerm α) : (ran t).eval v = ranOp (t.eval v) := rfl
@[simp, grind =] theorem prod_fst_eval (v : α → S × T) (t : BiunaryTerm α) :
    (t.eval v).1 = t.eval (fun a ↦ (v a).1) := by induction t <;> simp [*]
@[simp, grind =] theorem prod_snd_eval (v : α → S × T) (t : BiunaryTerm α) :
    (t.eval v).2 = t.eval (fun a ↦ (v a).2) := by induction t <;> simp [*]
end Eval
@[simp, grind =]
theorem pi_eval_apply {α : Type u} {ι : Type v} {F : ι → Type w} [∀ i, BiunarySemigroup (F i)]
    (v : α → ∀ i, F i) (t : BiunaryTerm α) (i : ι) :
    t.eval v i = t.eval (fun a ↦ v a i) := by induction t <;> simp [*]
end BiunaryTerm

@[simp, grind =]
theorem BiunaryHom.map_eval {α : Type u} {S : Type v} {T : Type w}
    [BiunarySemigroup S] [BiunarySemigroup T]
    (f : BiunaryHom S T) (v : α → S) (t : BiunaryTerm α) :
    f (t.eval v) = t.eval (f ∘ v) := by induction t <;> simp [map_mul, *]

@[simp, grind =]
theorem BiunaryEquiv.map_eval {α : Type u} {S : Type v} {T : Type w}
    [BiunarySemigroup S] [BiunarySemigroup T]
    (e : BiunaryEquiv S T) (v : α → S) (t : BiunaryTerm α) :
    e (t.eval v) = t.eval (e ∘ v) := e.toBiunaryHom.map_eval v t

/-- A formal equation `lhs ≈ rhs` in `n` variables in the signature of biunary semigroups. -/
@[ext] structure BiunaryEquation (n : ℕ) where
  /-- Left-hand side term. -/
  lhs : BiunaryTerm (Fin n)
  /-- Right-hand side term. -/
  rhs : BiunaryTerm (Fin n)
  deriving DecidableEq

namespace BiunaryEquation
section Closure
variable {n : ℕ} {S : Type u} {T : Type v} [BiunarySemigroup S] [BiunarySemigroup T]
variable (S) in
/-- Satisfaction of a `BiunaryEquation n` in a `BiunarySemigroup S` under all valuations. -/
def Holds (eq : BiunaryEquation n) : Prop := ∀ v : Fin n → S, eq.lhs.eval v = eq.rhs.eval v
variable (S) in
theorem holds_def (eq : BiunaryEquation n) :
    eq.Holds S = (∀ v : Fin n → S, eq.lhs.eval v = eq.rhs.eval v) := rfl
@[simp, grind =] theorem holds_iff {eq : BiunaryEquation n} :
    eq.Holds S ↔ ∀ v : Fin n → S, eq.lhs.eval v = eq.rhs.eval v := Iff.rfl
/-- Satisfaction of a `BiunaryEquation` descends along surjective `BiunaryHom`s. -/
theorem Holds.of_surjective {eq : BiunaryEquation n}
    (f : BiunaryHom S T) (hf : Function.Surjective f) (hS : eq.Holds S) : eq.Holds T := fun w ↦ by
  have hv : f ∘ (fun i ↦ (hf (w i)).choose) = w := funext fun i ↦ (hf (w i)).choose_spec
  rw [← hv, ← f.map_eval, hS, f.map_eval]
/-- Satisfaction of a `BiunaryEquation` pulls back along injective `BiunaryHom`s. -/
theorem Holds.of_injective {eq : BiunaryEquation n}
    (f : BiunaryHom S T) (hf : Function.Injective f) (hT : eq.Holds T) : eq.Holds S := fun v ↦
  hf <| by rw [f.map_eval, f.map_eval]; exact hT (f ∘ v)
/-- Satisfaction of a `BiunaryEquation` is preserved by binary products. -/
theorem Holds.prod {eq : BiunaryEquation n} (hS : eq.Holds S) (hT : eq.Holds T) :
    eq.Holds (S × T) := fun v ↦
  Prod.ext (by simpa using hS (fun k ↦ (v k).1)) (by simpa using hT (fun k ↦ (v k).2))
/-- Satisfaction of a `BiunaryEquation` is invariant under `BiunaryEquiv`. -/
theorem iff_of_biunaryEquiv (eq : BiunaryEquation n) (e : BiunaryEquiv S T) :
    eq.Holds S ↔ eq.Holds T :=
  ⟨Holds.of_surjective e.toBiunaryHom e.surjective, Holds.of_injective e.toBiunaryHom e.injective⟩
end Closure
/-- Satisfaction of a `BiunaryEquation` is preserved by indexed `Pi` products. -/
theorem Holds.pi {n : ℕ} {eq : BiunaryEquation n} {ι : Type u} {F : ι → Type v}
    [∀ i, BiunarySemigroup (F i)] (h : ∀ i, eq.Holds (F i)) : eq.Holds (∀ i, F i) := fun v ↦ by
  ext i; simpa using h i (fun k ↦ v k i)
end BiunaryEquation

/-- An equational variety of biunary semigroups presented by a set of formal equations. -/
@[ext] structure BiunaryVariety where
  /-- Defining equational laws of the variety. -/
  laws : Set (Σ n : ℕ, BiunaryEquation n)

namespace BiunaryVariety
/-- A `BiunaryVariety` is *finitely based* if its set of defining laws is finite. -/
def IsFinitelyBased (V : BiunaryVariety) : Prop :=
  ∃ F : Finset (Σ n : ℕ, BiunaryEquation n), (↑F : Set (Σ n : ℕ, BiunaryEquation n)) = V.laws
theorem isFinitelyBased_def (V : BiunaryVariety) :
    V.IsFinitelyBased = ∃ F : Finset (Σ n : ℕ, BiunaryEquation n),
      (↑F : Set (Σ n : ℕ, BiunaryEquation n)) = V.laws := rfl
@[simp, grind =] theorem isFinitelyBased_iff {V : BiunaryVariety} :
    V.IsFinitelyBased ↔ ∃ F : Finset (Σ n : ℕ, BiunaryEquation n),
      (↑F : Set (Σ n : ℕ, BiunaryEquation n)) = V.laws := Iff.rfl
section Birkhoff
variable {V : BiunaryVariety} {S : Type u} {T : Type v} [BiunarySemigroup S] [BiunarySemigroup T]
variable (V S) in
/-- Membership of a `BiunarySemigroup S` in a `BiunaryVariety V`. -/
def Mem : Prop := ∀ law ∈ V.laws, law.2.Holds S
variable (V S) in
theorem mem_def : V.Mem S = (∀ law ∈ V.laws, law.2.Holds S) := rfl
@[simp, grind =] theorem mem_iff : V.Mem S ↔ ∀ law ∈ V.laws, law.2.Holds S := Iff.rfl
/-- Birkhoff H-closure: varieties are closed under surjective `BiunaryHom`s. -/
theorem of_surjective (f : BiunaryHom S T) (hf : Function.Surjective f) (hS : V.Mem S) : V.Mem T :=
  fun law hlaw ↦ (hS law hlaw).of_surjective f hf
/-- Varieties of biunary semigroups are closed under `BiunaryCon` quotients. -/
theorem quotient (c : BiunaryCon S) (hS : V.Mem S) : V.Mem c.Quotient :=
  V.of_surjective c.mk c.mk_surjective hS
/-- Birkhoff S-closure: varieties are closed under injective `BiunaryHom`s. -/
theorem of_injective (f : BiunaryHom S T) (hf : Function.Injective f) (hT : V.Mem T) : V.Mem S :=
  fun law hlaw ↦ (hT law hlaw).of_injective f hf
/-- Varieties of biunary semigroups are closed under `BiunarySubsemigroup`s. -/
theorem subsemigroup (U : BiunarySubsemigroup S) (hS : V.Mem S) : V.Mem ↥U :=
  V.of_injective U.subtype U.subtype_injective hS
/-- Varieties of biunary semigroups are closed under binary products. -/
theorem prod (hS : V.Mem S) (hT : V.Mem T) : V.Mem (S × T) :=
  fun law hlaw ↦ (hS law hlaw).prod (hT law hlaw)
variable (V) in
/-- Variety membership is invariant under `BiunaryEquiv`. -/
theorem iff_of_biunaryEquiv (e : BiunaryEquiv S T) : V.Mem S ↔ V.Mem T :=
  ⟨V.of_surjective e.toBiunaryHom e.surjective, V.of_injective e.toBiunaryHom e.injective⟩
end Birkhoff
/-- Birkhoff P-closure: varieties are closed under indexed `Pi` products. -/
theorem pi {V : BiunaryVariety} {ι : Type u} {F : ι → Type v}
    [∀ i, BiunarySemigroup (F i)] (h : ∀ i, V.Mem (F i)) : V.Mem (∀ i, F i) :=
  fun law hlaw ↦ BiunaryEquation.Holds.pi fun i ↦ h i law hlaw
end BiunaryVariety

/-- A formal quasiequation `p₁ ∧ ⋯ ∧ pₖ → conclusion` in `n` variables. -/
@[ext] structure BiunaryQuasiEquation (n : ℕ) where
  /-- Finite list of premise equations. -/
  premises : List (BiunaryEquation n)
  /-- Conclusion equation. -/
  conclusion : BiunaryEquation n
  deriving DecidableEq

namespace BiunaryQuasiEquation
section Closure
variable {n : ℕ} {S : Type u} {T : Type v} [BiunarySemigroup S] [BiunarySemigroup T]
variable (S) in
/-- Satisfaction of a `BiunaryQuasiEquation n` in a `BiunarySemigroup S`. -/
def Holds (qeq : BiunaryQuasiEquation n) : Prop :=
  ∀ v : Fin n → S, (∀ p ∈ qeq.premises, p.lhs.eval v = p.rhs.eval v) →
    qeq.conclusion.lhs.eval v = qeq.conclusion.rhs.eval v
variable (S) in
theorem holds_def (qeq : BiunaryQuasiEquation n) :
    qeq.Holds S = (∀ v : Fin n → S, (∀ p ∈ qeq.premises, p.lhs.eval v = p.rhs.eval v) →
      qeq.conclusion.lhs.eval v = qeq.conclusion.rhs.eval v) := rfl
@[simp, grind =] theorem holds_iff {qeq : BiunaryQuasiEquation n} :
    qeq.Holds S ↔ ∀ v : Fin n → S, (∀ p ∈ qeq.premises, p.lhs.eval v = p.rhs.eval v) →
      qeq.conclusion.lhs.eval v = qeq.conclusion.rhs.eval v := Iff.rfl
/-- Satisfaction of a `BiunaryQuasiEquation` pulls back along injective `BiunaryHom`s. -/
theorem Holds.of_injective {qeq : BiunaryQuasiEquation n}
    (f : BiunaryHom S T) (hf : Function.Injective f) (hT : qeq.Holds T) : qeq.Holds S :=
  fun v hp ↦ hf <| by
    rw [f.map_eval, f.map_eval]
    exact hT (f ∘ v) fun p hmem ↦ by rw [← f.map_eval, ← f.map_eval, hp p hmem]
/-- Satisfaction of a `BiunaryQuasiEquation` is preserved by binary products. -/
theorem Holds.prod {qeq : BiunaryQuasiEquation n} (hS : qeq.Holds S) (hT : qeq.Holds T) :
    qeq.Holds (S × T) := fun v hp ↦
  Prod.ext
    (by simpa using hS (fun k ↦ (v k).1) fun p hm ↦ by simpa using congrArg Prod.fst (hp p hm))
    (by simpa using hT (fun k ↦ (v k).2) fun p hm ↦ by simpa using congrArg Prod.snd (hp p hm))
/-- Satisfaction of a `BiunaryQuasiEquation` is invariant under `BiunaryEquiv`. -/
theorem iff_of_biunaryEquiv (qeq : BiunaryQuasiEquation n) (e : BiunaryEquiv S T) :
    qeq.Holds S ↔ qeq.Holds T :=
  ⟨Holds.of_injective e.symm.toBiunaryHom e.symm.injective,
    Holds.of_injective e.toBiunaryHom e.injective⟩
end Closure
/-- Satisfaction of a `BiunaryQuasiEquation` is preserved by indexed `Pi` products. -/
theorem Holds.pi {n : ℕ} {qeq : BiunaryQuasiEquation n} {ι : Type u} {F : ι → Type v}
    [∀ i, BiunarySemigroup (F i)] (h : ∀ i, qeq.Holds (F i)) : qeq.Holds (∀ i, F i) :=
  fun v hp ↦ funext fun i ↦ by
    simpa using h i (fun k ↦ v k i) fun p hmem ↦ by simpa using congrFun (hp p hmem) i
end BiunaryQuasiEquation

/-- A quasivariety of biunary semigroups presented by a set of formal quasiequations. -/
@[ext] structure BiunaryQuasivariety where
  /-- Defining quasiequational laws of the quasivariety. -/
  laws : Set (Σ n : ℕ, BiunaryQuasiEquation n)

namespace BiunaryQuasivariety
/-- A `BiunaryQuasivariety` is *finitely based* if its set of defining laws is finite. -/
def IsFinitelyBased (Q : BiunaryQuasivariety) : Prop :=
  ∃ F : Finset (Σ n : ℕ, BiunaryQuasiEquation n),
    (↑F : Set (Σ n : ℕ, BiunaryQuasiEquation n)) = Q.laws
theorem isFinitelyBased_def (Q : BiunaryQuasivariety) :
    Q.IsFinitelyBased = ∃ F : Finset (Σ n : ℕ, BiunaryQuasiEquation n),
      (↑F : Set (Σ n : ℕ, BiunaryQuasiEquation n)) = Q.laws := rfl
@[simp, grind =] theorem isFinitelyBased_iff {Q : BiunaryQuasivariety} :
    Q.IsFinitelyBased ↔ ∃ F : Finset (Σ n : ℕ, BiunaryQuasiEquation n),
      (↑F : Set (Σ n : ℕ, BiunaryQuasiEquation n)) = Q.laws := Iff.rfl
section Closure
variable {Q : BiunaryQuasivariety} {S : Type u} {T : Type v} [BiunarySemigroup S]
  [BiunarySemigroup T]
variable (Q S) in
/-- Membership of a `BiunarySemigroup S` in a `BiunaryQuasivariety Q`. -/
def Mem : Prop := ∀ law ∈ Q.laws, law.2.Holds S
variable (Q S) in
theorem mem_def : Q.Mem S = (∀ law ∈ Q.laws, law.2.Holds S) := rfl
@[simp, grind =] theorem mem_iff : Q.Mem S ↔ ∀ law ∈ Q.laws, law.2.Holds S := Iff.rfl
/-- Quasivarieties of biunary semigroups are closed under injective `BiunaryHom`s. -/
theorem of_injective (f : BiunaryHom S T) (hf : Function.Injective f) (hT : Q.Mem T) : Q.Mem S :=
  fun law hlaw ↦ (hT law hlaw).of_injective f hf
/-- Quasivarieties of biunary semigroups are closed under `BiunarySubsemigroup`s. -/
theorem subsemigroup (U : BiunarySubsemigroup S) (hS : Q.Mem S) : Q.Mem ↥U :=
  Q.of_injective U.subtype U.subtype_injective hS
/-- Quasivarieties of biunary semigroups are closed under binary products. -/
theorem prod (hS : Q.Mem S) (hT : Q.Mem T) : Q.Mem (S × T) :=
  fun law hlaw ↦ (hS law hlaw).prod (hT law hlaw)
variable (Q) in
/-- Quasivariety membership is invariant under `BiunaryEquiv`. -/
theorem iff_of_biunaryEquiv (e : BiunaryEquiv S T) : Q.Mem S ↔ Q.Mem T :=
  ⟨Q.of_injective e.symm.toBiunaryHom e.symm.injective,
    Q.of_injective e.toBiunaryHom e.injective⟩
end Closure
/-- Quasivarieties of biunary semigroups are closed under indexed `Pi` products. -/
theorem pi {Q : BiunaryQuasivariety} {ι : Type u} {F : ι → Type v}
    [∀ i, BiunarySemigroup (F i)] (h : ∀ i, Q.Mem (F i)) : Q.Mem (∀ i, F i) :=
  fun law hlaw ↦ BiunaryQuasiEquation.Holds.pi fun i ↦ h i law hlaw
end BiunaryQuasivariety

/-! ### 3. Precat-Semigroups and Projections (Definition 2.1) -/

/-- A biunary semigroup `S` is a *precat-semigroup* if it satisfies `(CS1)`–`(CS5)`: `domOp x` is
an idempotent left identity for `x`, `ranOp x` is a right identity for `x`, and `domOp` and `ranOp`
fix each other's images. -/
class IsPrecatSemigroup (S : Type u) [BiunarySemigroup S] : Prop where
  /-- `(CS1)`: $D(x) x = x$. -/
  domOp_mul_self : ∀ x : S, domOp x * x = x
  /-- `(CS2)`: $x R(x) = x$. -/
  mul_ranOp_self : ∀ x : S, x * ranOp x = x
  /-- `(CS3)`: $D(x) D(x) = D(x)$. -/
  domOp_mul_domOp_self : ∀ x : S, domOp x * domOp x = domOp x
  /-- `(CS4)`: $D(R(x)) = R(x)$. -/
  domOp_ranOp : ∀ x : S, domOp (ranOp x) = ranOp x
  /-- `(CS5)`: $R(D(x)) = D(x)$. -/
  ranOp_domOp : ∀ x : S, ranOp (domOp x) = domOp x

export IsPrecatSemigroup (domOp_mul_self mul_ranOp_self domOp_mul_domOp_self domOp_ranOp
  ranOp_domOp)
attribute [local simp, local grind =] domOp_mul_self mul_ranOp_self domOp_mul_domOp_self
  domOp_ranOp ranOp_domOp

theorem isPrecatSemigroup_iff {S : Type u} [BiunarySemigroup S] :
    IsPrecatSemigroup S ↔
      (∀ x : S, domOp x * x = x) ∧ (∀ x : S, x * ranOp x = x) ∧
      (∀ x : S, domOp x * domOp x = domOp x) ∧ (∀ x : S, domOp (ranOp x) = ranOp x) ∧
      (∀ x : S, ranOp (domOp x) = domOp x) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- The set of *projections* $D(S) = \{D(s) \mid s \in S\}$ of a biunary semigroup `S`. -/
def projections (S : Type u) [BiunarySemigroup S] : Set S := Set.range (domOp (S := S))
theorem projections_def (S : Type u) [BiunarySemigroup S] :
    projections S = Set.range (domOp (S := S)) := rfl
@[simp, grind .] theorem domOp_mem_projections {S : Type u} [BiunarySemigroup S] (x : S) :
    domOp x ∈ projections S := ⟨x, rfl⟩

section PrecatAPI
variable {S : Type u} [BiunarySemigroup S] [IsPrecatSemigroup S]
@[simp, grind =] theorem domOp_domOp (x : S) : domOp (domOp x) = domOp x :=
  (congrArg domOp (ranOp_domOp x).symm).trans ((domOp_ranOp (domOp x)).trans (ranOp_domOp x))
@[simp, grind =] theorem ranOp_ranOp (x : S) : ranOp (ranOp x) = ranOp x :=
  (congrArg ranOp (domOp_ranOp x).symm).trans ((ranOp_domOp (ranOp x)).trans (domOp_ranOp x))
@[simp, grind =] theorem ranOp_mul_ranOp_self (x : S) : ranOp x * ranOp x = ranOp x := by
  conv_rhs => rw [← mul_ranOp_self (ranOp x), ranOp_ranOp]
@[simp, grind .]
theorem isIdempotentElem_domOp (x : S) : IsIdempotentElem (domOp x) := domOp_mul_domOp_self x
@[simp, grind .]
theorem isIdempotentElem_ranOp (x : S) : IsIdempotentElem (ranOp x) := ranOp_mul_ranOp_self x
theorem mem_projections_iff_domOp_eq {e : S} : e ∈ projections S ↔ domOp e = e :=
  ⟨by rintro ⟨x, rfl⟩; exact domOp_domOp x, fun h ↦ ⟨e, h⟩⟩
theorem mem_projections_iff_ranOp_eq {e : S} : e ∈ projections S ↔ ranOp e = e :=
  ⟨by rintro ⟨x, rfl⟩; exact ranOp_domOp x, fun h ↦ ⟨ranOp e, by rw [domOp_ranOp, h]⟩⟩
@[simp, grind =] theorem range_ranOp_eq_projections : Set.range (ranOp (S := S)) = projections S :=
  Set.ext fun e ↦ (Iff.trans ⟨by rintro ⟨x, rfl⟩; exact ranOp_ranOp x, fun h ↦ ⟨e, h⟩⟩
    mem_projections_iff_ranOp_eq.symm)
@[simp, grind .] theorem ranOp_mem_projections (x : S) : ranOp x ∈ projections S :=
  mem_projections_iff_domOp_eq.mpr (domOp_ranOp x)
/-- `domOp` fixes every element of `projections S`. -/
theorem domOp_eq_self_of_mem_projections {e : S} (he : e ∈ projections S) : domOp e = e :=
  mem_projections_iff_domOp_eq.mp he
/-- `ranOp` fixes every element of `projections S`. -/
theorem ranOp_eq_self_of_mem_projections {e : S} (he : e ∈ projections S) : ranOp e = e :=
  mem_projections_iff_ranOp_eq.mp he
@[simp, grind =] theorem coe_domOp_projections (e : projections S) : domOp (e : S) = e :=
  domOp_eq_self_of_mem_projections e.2
@[simp, grind =] theorem coe_ranOp_projections (e : projections S) : ranOp (e : S) = e :=
  ranOp_eq_self_of_mem_projections e.2
/-- Every projection in a precat-semigroup is an idempotent element ($D(S) \subseteq E(S)$). -/
theorem isIdempotentElem_of_mem_projections {e : S} (he : e ∈ projections S) :
    IsIdempotentElem e := by
  rw [← domOp_eq_self_of_mem_projections he]; exact isIdempotentElem_domOp e
@[simp, grind .]
theorem isIdempotentElem_coe_projections (e : projections S) : IsIdempotentElem (e : S) :=
  isIdempotentElem_of_mem_projections e.2
/-- Left precat product factorization: $(s D(t)) (R(s D(t)) t) = s t$. -/
@[simp, grind =] theorem mul_domOp_mul_ranOp_mul_domOp (s t : S) :
    (s * domOp t) * (ranOp (s * domOp t) * t) = s * t := by
  rw [← mul_assoc, mul_ranOp_self, mul_assoc, domOp_mul_self]
/-- Right precat product factorization: $(s D(R(s) t)) (R(s) t) = s t$. -/
@[simp, grind =] theorem mul_domOp_ranOp_mul_mul_ranOp_mul (s t : S) :
    (s * domOp (ranOp s * t)) * (ranOp s * t) = s * t := by
  rw [mul_assoc, domOp_mul_self, ← mul_assoc, mul_ranOp_self]
end PrecatAPI

/-! ### 4. Subclasses of Precat-Semigroups (Section 1 and Definition 2.2) -/

/-- A precat-semigroup `S` is a *cat-semigroup* if it satisfies `(CS6)`. -/
class IsCatSemigroup (S : Type u) [BiunarySemigroup S] : Prop extends IsPrecatSemigroup S where
  /-- `(CS6)`: composable elements preserve domain and range under multiplication. -/
  domOp_ranOp_mul : ∀ {x y : S}, ranOp x = domOp y →
    domOp (x * y) = domOp x ∧ ranOp (x * y) = ranOp y

theorem isCatSemigroup_iff {S : Type u} [BiunarySemigroup S] :
    IsCatSemigroup S ↔ IsPrecatSemigroup S ∧
      ∀ ⦃x y : S⦄, ranOp x = domOp y → domOp (x * y) = domOp x ∧ ranOp (x * y) = ranOp y :=
  ⟨fun h ↦ ⟨h.toIsPrecatSemigroup, fun _ _ hxy ↦ h.domOp_ranOp_mul hxy⟩,
    fun ⟨hp, hc⟩ ↦ { toIsPrecatSemigroup := hp, domOp_ranOp_mul := fun hxy ↦ hc hxy }⟩

/-- First half of `(CS6)`: `ranOp x = domOp y` implies `domOp (x * y) = domOp x`. -/
theorem domOp_mul_of_ranOp_eq_domOp {S : Type u} [BiunarySemigroup S] [IsCatSemigroup S]
    {x y : S} (h : ranOp x = domOp y) : domOp (x * y) = domOp x :=
  (IsCatSemigroup.domOp_ranOp_mul h).1

/-- Second half of `(CS6)`: `ranOp x = domOp y` implies `ranOp (x * y) = ranOp y`. -/
theorem ranOp_mul_of_ranOp_eq_domOp {S : Type u} [BiunarySemigroup S] [IsCatSemigroup S]
    {x y : S} (h : ranOp x = domOp y) : ranOp (x * y) = ranOp y :=
  (IsCatSemigroup.domOp_ranOp_mul h).2

/-- A precat-semigroup satisfies the *left congruence condition* if $D(x y) = D(x D(y))$. -/
class IsLeftCongruence (S : Type u) [BiunarySemigroup S] : Prop extends IsPrecatSemigroup S where
  /-- Left congruence law $D(x y) = D(x D(y))$. -/
  domOp_mul_eq_domOp_mul_domOp : ∀ x y : S, domOp (x * y) = domOp (x * domOp y)
export IsLeftCongruence (domOp_mul_eq_domOp_mul_domOp)

/-- A precat-semigroup satisfies the *right congruence condition* if $R(x y) = R(R(x) y)$. -/
class IsRightCongruence (S : Type u) [BiunarySemigroup S] : Prop extends IsPrecatSemigroup S where
  /-- Right congruence law $R(x y) = R(R(x) y)$. -/
  ranOp_mul_eq_ranOp_ranOp_mul : ∀ x y : S, ranOp (x * y) = ranOp (ranOp x * y)
export IsRightCongruence (ranOp_mul_eq_ranOp_ranOp_mul)

/-- A precat-semigroup satisfies the *congruence conditions* if both left and right congruence
conditions hold. -/
class IsCongruence (S : Type u) [BiunarySemigroup S] : Prop
    extends IsLeftCongruence S, IsRightCongruence S

/-- A precat-semigroup satisfies the *left weak congruence condition* if
$D(x y) = D(x D(R(x) y))$. -/
class IsLeftWeakCongruence (S : Type u) [BiunarySemigroup S] : Prop
    extends IsPrecatSemigroup S where
  /-- Left weak congruence law $D(x y) = D(x D(R(x) y))$. -/
  domOp_mul_eq_domOp_mul_domOp_ranOp_mul :
    ∀ x y : S, domOp (x * y) = domOp (x * domOp (ranOp x * y))
export IsLeftWeakCongruence (domOp_mul_eq_domOp_mul_domOp_ranOp_mul)

/-- A precat-semigroup satisfies the *right weak congruence condition* if
$R(x y) = R(R(x D(y)) y)$. -/
class IsRightWeakCongruence (S : Type u) [BiunarySemigroup S] : Prop
    extends IsPrecatSemigroup S where
  /-- Right weak congruence law $R(x y) = R(R(x D(y)) y)$. -/
  ranOp_mul_eq_ranOp_ranOp_mul_domOp_mul :
    ∀ x y : S, ranOp (x * y) = ranOp (ranOp (x * domOp y) * y)
export IsRightWeakCongruence (ranOp_mul_eq_ranOp_ranOp_mul_domOp_mul)

/-- A precat-semigroup satisfies the *weak congruence conditions* if both left and right weak
congruence conditions hold. -/
class IsWeakCongruence (S : Type u) [BiunarySemigroup S] : Prop
    extends IsLeftWeakCongruence S, IsRightWeakCongruence S

/-- The left congruence condition implies the left weak congruence condition. -/
instance (priority := 100) IsLeftCongruence.toIsLeftWeakCongruence
    {S : Type u} [BiunarySemigroup S] [IsLeftCongruence S] : IsLeftWeakCongruence S where
  domOp_mul_eq_domOp_mul_domOp_ranOp_mul x y := by
    rw [← domOp_mul_eq_domOp_mul_domOp, ← mul_assoc, mul_ranOp_self]

/-- The right congruence condition implies the right weak congruence condition. -/
instance (priority := 100) IsRightCongruence.toIsRightWeakCongruence
    {S : Type u} [BiunarySemigroup S] [IsRightCongruence S] : IsRightWeakCongruence S where
  ranOp_mul_eq_ranOp_ranOp_mul_domOp_mul x y := by
    rw [← ranOp_mul_eq_ranOp_ranOp_mul, mul_assoc, domOp_mul_self]

/-- The congruence conditions imply the weak congruence conditions. -/
instance (priority := 100) IsCongruence.toIsWeakCongruence
    {S : Type u} [BiunarySemigroup S] [IsCongruence S] : IsWeakCongruence S := {}

/-- Every precat-semigroup satisfying the weak congruence conditions is a cat-semigroup. -/
instance (priority := 100) IsWeakCongruence.toIsCatSemigroup
    {S : Type u} [BiunarySemigroup S] [IsWeakCongruence S] : IsCatSemigroup S where
  domOp_ranOp_mul {x y} h :=
    ⟨by rw [domOp_mul_eq_domOp_mul_domOp_ranOp_mul, h, domOp_mul_self, ← h, mul_ranOp_self],
     by rw [ranOp_mul_eq_ranOp_ranOp_mul_domOp_mul, ← h, mul_ranOp_self, h, domOp_mul_self]⟩

/-- Every precat-semigroup satisfying the congruence conditions is a cat-semigroup. -/
instance (priority := 100) IsCongruence.toIsCatSemigroup
    {S : Type u} [BiunarySemigroup S] [IsCongruence S] : IsCatSemigroup S := inferInstance

/-- A precat-semigroup satisfies the *strong match-up conditions* if
$R(x D(y)) = D(R(x) y)$ and $x D(y) R(x) y = x y$ for all $x, y \in S$. -/
class IsStrongMatchUp (S : Type u) [BiunarySemigroup S] : Prop extends IsPrecatSemigroup S where
  /-- First strong match-up law $R(x D(y)) = D(R(x) y)$. -/
  ranOp_mul_domOp_eq : ∀ x y : S, ranOp (x * domOp y) = domOp (ranOp x * y)
  /-- Second strong match-up law $x D(y) R(x) y = x y$. -/
  mul_domOp_mul_ranOp_mul : ∀ x y : S, x * domOp y * ranOp x * y = x * y
export IsStrongMatchUp (ranOp_mul_domOp_eq mul_domOp_mul_ranOp_mul)

/-- A precat-semigroup satisfies the *left match-up condition* if
$R(x D(y)) = D(R(x D(y)) y)$ for all $x, y \in S$. -/
class IsLeftMatchUp (S : Type u) [BiunarySemigroup S] : Prop extends IsPrecatSemigroup S where
  /-- Left match-up law $R(x D(y)) = D(R(x D(y)) y)$. -/
  ranOp_mul_domOp_eq_domOp : ∀ x y : S, ranOp (x * domOp y) = domOp (ranOp (x * domOp y) * y)
export IsLeftMatchUp (ranOp_mul_domOp_eq_domOp)

/-- A precat-semigroup satisfies the *right match-up condition* if
$D(R(x) y) = R(x D(R(x) y))$ for all $x, y \in S$, dual to `IsLeftMatchUp`. -/
class IsRightMatchUp (S : Type u) [BiunarySemigroup S] : Prop extends IsPrecatSemigroup S where
  /-- Right match-up law $D(R(x) y) = R(x D(R(x) y))$. -/
  domOp_ranOp_mul_eq_ranOp : ∀ x y : S, domOp (ranOp x * y) = ranOp (x * domOp (ranOp x * y))
export IsRightMatchUp (domOp_ranOp_mul_eq_ranOp)

/-- A precat-semigroup satisfies the *match-up conditions* if both left and right match-up
conditions hold. -/
class IsMatchUp (S : Type u) [BiunarySemigroup S] : Prop extends IsLeftMatchUp S, IsRightMatchUp S

/-- A precat-semigroup has a *band of projections* if `projections S` is closed under
multiplication. -/
class IsProjectionBand (S : Type u) [BiunarySemigroup S] : Prop extends IsPrecatSemigroup S where
  /-- Closure of `projections S` under multiplication. -/
  mul_mem_projections : ∀ {e f : S}, e ∈ projections S → f ∈ projections S → e * f ∈ projections S
export IsProjectionBand (mul_mem_projections)

/-- A precat-semigroup has a *semilattice of projections* if its projections form a commutative
band ($D(x) D(y) = D(y) D(x)$). -/
class IsProjectionSemilattice (S : Type u) [BiunarySemigroup S] : Prop
    extends IsProjectionBand S where
  /-- Commutativity of projections $D(x) D(y) = D(y) D(x)$. -/
  domOp_mul_comm : ∀ x y : S, domOp x * domOp y = domOp y * domOp x

/-- A precat-semigroup is *left semi-localisable* if it satisfies the left congruence condition,
the right weak congruence condition, and `projections S` is a band. -/
class IsLeftSemiLocalisable (S : Type u) [BiunarySemigroup S] : Prop
    extends IsLeftCongruence S, IsRightWeakCongruence S, IsProjectionBand S

/-- A precat-semigroup is *right semi-localisable* if it satisfies the right congruence condition,
the left weak congruence condition, and `projections S` is a band. -/
class IsRightSemiLocalisable (S : Type u) [BiunarySemigroup S] : Prop
    extends IsRightCongruence S, IsLeftWeakCongruence S, IsProjectionBand S

section SubclassIffs
variable {S : Type u} [BiunarySemigroup S]
theorem isLeftCongruence_iff :
    IsLeftCongruence S ↔ IsPrecatSemigroup S ∧ ∀ x y : S, domOp (x * y) = domOp (x * domOp y) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩,
    fun ⟨hp, hl⟩ ↦ { toIsPrecatSemigroup := hp, domOp_mul_eq_domOp_mul_domOp := hl }⟩
theorem isRightCongruence_iff :
    IsRightCongruence S ↔ IsPrecatSemigroup S ∧ ∀ x y : S, ranOp (x * y) = ranOp (ranOp x * y) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩,
    fun ⟨hp, hr⟩ ↦ { toIsPrecatSemigroup := hp, ranOp_mul_eq_ranOp_ranOp_mul := hr }⟩
theorem isCongruence_iff : IsCongruence S ↔ IsLeftCongruence S ∧ IsRightCongruence S :=
  ⟨fun h ↦ ⟨h.1, h.toIsRightCongruence⟩, fun ⟨hl, hr⟩ ↦
    { toIsLeftCongruence := hl, ranOp_mul_eq_ranOp_ranOp_mul := hr.2 }⟩
theorem isLeftWeakCongruence_iff : IsLeftWeakCongruence S ↔
    IsPrecatSemigroup S ∧ ∀ x y : S, domOp (x * y) = domOp (x * domOp (ranOp x * y)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨hp, hl⟩ ↦
    { toIsPrecatSemigroup := hp, domOp_mul_eq_domOp_mul_domOp_ranOp_mul := hl }⟩
theorem isRightWeakCongruence_iff : IsRightWeakCongruence S ↔
    IsPrecatSemigroup S ∧ ∀ x y : S, ranOp (x * y) = ranOp (ranOp (x * domOp y) * y) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨hp, hr⟩ ↦
    { toIsPrecatSemigroup := hp, ranOp_mul_eq_ranOp_ranOp_mul_domOp_mul := hr }⟩
theorem isWeakCongruence_iff :
    IsWeakCongruence S ↔ IsLeftWeakCongruence S ∧ IsRightWeakCongruence S :=
  ⟨fun h ↦ ⟨h.1, h.toIsRightWeakCongruence⟩, fun ⟨hl, hr⟩ ↦
    { toIsLeftWeakCongruence := hl, ranOp_mul_eq_ranOp_ranOp_mul_domOp_mul := hr.2 }⟩
theorem isStrongMatchUp_iff : IsStrongMatchUp S ↔ IsPrecatSemigroup S ∧
    (∀ x y : S, ranOp (x * domOp y) = domOp (ranOp x * y)) ∧
    (∀ x y : S, x * domOp y * ranOp x * y = x * y) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨hp, h₁, h₂⟩ ↦
    { toIsPrecatSemigroup := hp, ranOp_mul_domOp_eq := h₁, mul_domOp_mul_ranOp_mul := h₂ }⟩
theorem isLeftMatchUp_iff : IsLeftMatchUp S ↔
    IsPrecatSemigroup S ∧ ∀ x y : S, ranOp (x * domOp y) = domOp (ranOp (x * domOp y) * y) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨hp, hl⟩ ↦ { toIsPrecatSemigroup := hp, ranOp_mul_domOp_eq_domOp := hl }⟩
theorem isRightMatchUp_iff : IsRightMatchUp S ↔
    IsPrecatSemigroup S ∧ ∀ x y : S, domOp (ranOp x * y) = ranOp (x * domOp (ranOp x * y)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨hp, hr⟩ ↦ { toIsPrecatSemigroup := hp, domOp_ranOp_mul_eq_ranOp := hr }⟩
theorem isMatchUp_iff : IsMatchUp S ↔ IsLeftMatchUp S ∧ IsRightMatchUp S :=
  ⟨fun h ↦ ⟨h.1, h.toIsRightMatchUp⟩, fun ⟨hl, hr⟩ ↦
    { toIsLeftMatchUp := hl, domOp_ranOp_mul_eq_ranOp := hr.2 }⟩
theorem isProjectionBand_iff : IsProjectionBand S ↔ IsPrecatSemigroup S ∧
    ∀ ⦃e f : S⦄, e ∈ projections S → f ∈ projections S → e * f ∈ projections S :=
  ⟨fun h ↦ ⟨h.1, fun _ _ he hf ↦ h.2 he hf⟩,
    fun ⟨hp, hm⟩ ↦ { toIsPrecatSemigroup := hp, mul_mem_projections := fun he hf ↦ hm he hf }⟩
theorem isProjectionSemilattice_iff : IsProjectionSemilattice S ↔
    IsProjectionBand S ∧ ∀ x y : S, domOp x * domOp y = domOp y * domOp x :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨hb, hc⟩ ↦ { toIsProjectionBand := hb, domOp_mul_comm := hc }⟩
theorem isLeftSemiLocalisable_iff : IsLeftSemiLocalisable S ↔
    IsLeftCongruence S ∧ IsRightWeakCongruence S ∧ IsProjectionBand S :=
  ⟨fun h ↦ ⟨h.1, h.toIsRightWeakCongruence, h.toIsProjectionBand⟩, fun ⟨hl, hr, hb⟩ ↦
    { toIsLeftCongruence := hl, ranOp_mul_eq_ranOp_ranOp_mul_domOp_mul := hr.2
      mul_mem_projections := hb.2 }⟩
theorem isRightSemiLocalisable_iff : IsRightSemiLocalisable S ↔
    IsRightCongruence S ∧ IsLeftWeakCongruence S ∧ IsProjectionBand S :=
  ⟨fun h ↦ ⟨h.1, h.toIsLeftWeakCongruence, h.toIsProjectionBand⟩, fun ⟨hr, hl, hb⟩ ↦
    { toIsRightCongruence := hr, domOp_mul_eq_domOp_mul_domOp_ranOp_mul := hl.2
      mul_mem_projections := hb.2 }⟩
end SubclassIffs

/-- Equational characterization of `IsProjectionBand` inside a precat-semigroup via
$D(D(x) D(y)) = D(x) D(y)$. -/
theorem isProjectionBand_iff_domOp_mul_domOp {S : Type u} [BiunarySemigroup S]
    [IsPrecatSemigroup S] :
    IsProjectionBand S ↔ ∀ x y : S, domOp (domOp x * domOp y) = domOp x * domOp y := by
  refine ⟨fun _ x y ↦ domOp_eq_self_of_mem_projections
    (mul_mem_projections (domOp_mem_projections x) (domOp_mem_projections y)), fun h ↦ ⟨?_⟩⟩
  intro e f he hf
  rw [mem_projections_iff_domOp_eq, ← domOp_eq_self_of_mem_projections he,
    ← domOp_eq_self_of_mem_projections hf]
  exact h e f

section ProjectionBandAPI
variable {S : Type u} [BiunarySemigroup S] [IsProjectionBand S]
/-- In a precat-semigroup with a band of projections, `domOp` fixes any product of projections. -/
theorem domOp_mul_of_mem_projections {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    domOp (e * f) = e * f := domOp_eq_self_of_mem_projections (mul_mem_projections he hf)
/-- In a precat-semigroup with a band of projections, `ranOp` fixes any product of projections. -/
theorem ranOp_mul_of_mem_projections {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    ranOp (e * f) = e * f := ranOp_eq_self_of_mem_projections (mul_mem_projections he hf)
@[simp, grind =] theorem domOp_domOp_mul_domOp (x y : S) :
    domOp (domOp x * domOp y) = domOp x * domOp y :=
  domOp_mul_of_mem_projections (domOp_mem_projections x) (domOp_mem_projections y)
@[simp, grind =] theorem ranOp_domOp_mul_domOp (x y : S) :
    ranOp (domOp x * domOp y) = domOp x * domOp y :=
  ranOp_mul_of_mem_projections (domOp_mem_projections x) (domOp_mem_projections y)
@[simp, grind =] theorem domOp_ranOp_mul_ranOp (x y : S) :
    domOp (ranOp x * ranOp y) = ranOp x * ranOp y :=
  domOp_mul_of_mem_projections (ranOp_mem_projections x) (ranOp_mem_projections y)
@[simp, grind =] theorem ranOp_ranOp_mul_ranOp (x y : S) :
    ranOp (ranOp x * ranOp y) = ranOp x * ranOp y :=
  ranOp_mul_of_mem_projections (ranOp_mem_projections x) (ranOp_mem_projections y)
end ProjectionBandAPI

section ProjectionSemilatticeAPI
variable {S : Type u} [BiunarySemigroup S] [IsProjectionSemilattice S]
/-- Projections commute under multiplication when `[IsProjectionSemilattice S]`. -/
theorem mul_comm_of_mem_projections {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    e * f = f * e := by
  rw [← domOp_eq_self_of_mem_projections he, ← domOp_eq_self_of_mem_projections hf,
    IsProjectionSemilattice.domOp_mul_comm]
/-- Range projections commute under multiplication when `[IsProjectionSemilattice S]`. -/
theorem ranOp_mul_comm (x y : S) : ranOp x * ranOp y = ranOp y * ranOp x :=
  mul_comm_of_mem_projections (ranOp_mem_projections x) (ranOp_mem_projections y)
/-- The canonical `SemilatticeInf` (and `PartialOrder`) structure on `projections S` when
`[IsProjectionSemilattice S]`, ordered by `e ≤ f ↔ (e : S) = (e : S) * (f : S)`. -/
instance instSemilatticeInfProjections : SemilatticeInf (projections S) where
  le e f := (e : S) = (e : S) * (f : S)
  le_refl e := (isIdempotentElem_of_mem_projections e.2).eq.symm
  le_trans e f g hef hfg := by
    calc (e : S) = (e : S) * ((f : S) * (g : S)) := by rw [← hfg, ← hef]
      _ = (e : S) * (g : S) := by rw [← mul_assoc, ← hef]
  le_antisymm e f hef hfe := Subtype.ext <| by
    rw [hef, mul_comm_of_mem_projections e.2 f.2, ← hfe]
  inf e f := ⟨(e : S) * (f : S), mul_mem_projections e.2 f.2⟩
  inf_le_left e f := by
    change (e : S) * (f : S) = (e : S) * (f : S) * (e : S)
    rw [mul_assoc, mul_comm_of_mem_projections f.2 e.2, ← mul_assoc,
      (isIdempotentElem_of_mem_projections e.2).eq]
  inf_le_right e f := by
    change (e : S) * (f : S) = (e : S) * (f : S) * (f : S)
    rw [mul_assoc, (isIdempotentElem_of_mem_projections f.2).eq]
  le_inf e f g hef heg := by
    change (e : S) = (e : S) * ((f : S) * (g : S)); rw [← mul_assoc, ← hef, ← heg]
@[simp, grind =] theorem projections_le_iff {e f : projections S} :
    e ≤ f ↔ (e : S) = (e : S) * (f : S) := Iff.rfl
@[simp, norm_cast, grind =] theorem coe_projections_inf (e f : projections S) :
    ((e ⊓ f : projections S) : S) = (e : S) * (f : S) := rfl
end ProjectionSemilatticeAPI

/-! ### 5. Localisable and Ehresmann Semigroups (Section 1 and Section 2.3) -/

/-- A biunary semigroup `S` is *localisable* (in the sense of FitzGerald–Kinyon) if its domain and
range operations satisfy $D(x) x = x$, $D(x y) = D(x D(y))$, $D(x) D(y) = D(D(x) y)$, $x R(x) = x$,
$R(x y) = R(R(x) y)$, $R(x) R(y) = R(x R(y))$, $R(D(x)) = D(x)$, and $D(R(x)) = R(x)$. -/
class IsLocalisable (S : Type u) [BiunarySemigroup S] : Prop where
  /-- $D(x) x = x$. -/
  domOp_mul_self : ∀ x : S, domOp x * x = x
  /-- $D(x y) = D(x D(y))$. -/
  domOp_mul_eq_domOp_mul_domOp : ∀ x y : S, domOp (x * y) = domOp (x * domOp y)
  /-- $D(x) D(y) = D(D(x) y)$. -/
  domOp_mul_domOp : ∀ x y : S, domOp x * domOp y = domOp (domOp x * y)
  /-- $x R(x) = x$. -/
  mul_ranOp_self : ∀ x : S, x * ranOp x = x
  /-- $R(x y) = R(R(x) y)$. -/
  ranOp_mul_eq_ranOp_ranOp_mul : ∀ x y : S, ranOp (x * y) = ranOp (ranOp x * y)
  /-- $R(x) R(y) = R(x R(y))$. -/
  ranOp_mul_ranOp : ∀ x y : S, ranOp x * ranOp y = ranOp (x * ranOp y)
  /-- $R(D(x)) = D(x)$. -/
  ranOp_domOp : ∀ x : S, ranOp (domOp x) = domOp x
  /-- $D(R(x)) = R(x)$. -/
  domOp_ranOp : ∀ x : S, domOp (ranOp x) = ranOp x

theorem isLocalisable_iff {S : Type u} [BiunarySemigroup S] :
    IsLocalisable S ↔
      (∀ x : S, domOp x * x = x) ∧ (∀ x y : S, domOp (x * y) = domOp (x * domOp y)) ∧
      (∀ x y : S, domOp x * domOp y = domOp (domOp x * y)) ∧ (∀ x : S, x * ranOp x = x) ∧
      (∀ x y : S, ranOp (x * y) = ranOp (ranOp x * y)) ∧
      (∀ x y : S, ranOp x * ranOp y = ranOp (x * ranOp y)) ∧
      (∀ x : S, ranOp (domOp x) = domOp x) ∧ (∀ x : S, domOp (ranOp x) = ranOp x) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩⟩

section LocalisableInstances
variable {S : Type u} [BiunarySemigroup S] [IsLocalisable S]
/-- Every localisable semigroup is a precat-semigroup. -/
instance (priority := 100) IsLocalisable.toIsPrecatSemigroup : IsPrecatSemigroup S where
  domOp_mul_self := IsLocalisable.domOp_mul_self
  mul_ranOp_self := IsLocalisable.mul_ranOp_self
  domOp_mul_domOp_self x := by rw [IsLocalisable.domOp_mul_domOp, IsLocalisable.domOp_mul_self]
  domOp_ranOp := IsLocalisable.domOp_ranOp
  ranOp_domOp := IsLocalisable.ranOp_domOp
/-- Every localisable semigroup satisfies the left and right congruence conditions. -/
instance (priority := 100) IsLocalisable.toIsCongruence : IsCongruence S where
  domOp_mul_eq_domOp_mul_domOp := IsLocalisable.domOp_mul_eq_domOp_mul_domOp
  ranOp_mul_eq_ranOp_ranOp_mul := IsLocalisable.ranOp_mul_eq_ranOp_ranOp_mul
/-- In any localisable semigroup, `projections S` forms a band. -/
instance (priority := 100) IsLocalisable.toIsProjectionBand : IsProjectionBand S :=
  isProjectionBand_iff_domOp_mul_domOp.mpr fun x y ↦ by
    rw [← IsLocalisable.domOp_mul_eq_domOp_mul_domOp, ← IsLocalisable.domOp_mul_domOp]
/-- Every localisable semigroup is left semi-localisable. -/
instance (priority := 100) IsLocalisable.toIsLeftSemiLocalisable : IsLeftSemiLocalisable S := {}
/-- Every localisable semigroup is right semi-localisable. -/
instance (priority := 100) IsLocalisable.toIsRightSemiLocalisable : IsRightSemiLocalisable S := {}
end LocalisableInstances

/-- Localisable semigroups are precisely the precat-semigroups satisfying the left and right
congruence conditions whose projections form a band. -/
theorem isLocalisable_iff_congruence_and_projectionBand {S : Type u} [BiunarySemigroup S] :
    IsLocalisable S ↔ IsCongruence S ∧ IsProjectionBand S :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦
    { domOp_mul_self := domOp_mul_self
      domOp_mul_eq_domOp_mul_domOp := domOp_mul_eq_domOp_mul_domOp
      domOp_mul_domOp := fun x y ↦ by rw [← domOp_domOp_mul_domOp, ← domOp_mul_eq_domOp_mul_domOp]
      mul_ranOp_self := mul_ranOp_self
      ranOp_mul_eq_ranOp_ranOp_mul := ranOp_mul_eq_ranOp_ranOp_mul
      ranOp_mul_ranOp := fun x y ↦ by rw [← ranOp_ranOp_mul_ranOp, ← ranOp_mul_eq_ranOp_ranOp_mul]
      ranOp_domOp := ranOp_domOp
      domOp_ranOp := domOp_ranOp }⟩

/-- A biunary semigroup is localisable if and only if it is both left semi-localisable and right
semi-localisable. -/
theorem isLocalisable_iff_left_and_right_semiLocalisable {S : Type u} [BiunarySemigroup S] :
    IsLocalisable S ↔ IsLeftSemiLocalisable S ∧ IsRightSemiLocalisable S := by
  rw [isLocalisable_iff_congruence_and_projectionBand, isCongruence_iff,
    isLeftSemiLocalisable_iff, isRightSemiLocalisable_iff]
  exact ⟨fun ⟨⟨hl, hr⟩, hb⟩ ↦ ⟨⟨hl, hr.toIsRightWeakCongruence, hb⟩,
      ⟨hr, hl.toIsLeftWeakCongruence, hb⟩⟩, fun ⟨⟨hl, _, hb⟩, ⟨hr, _, _⟩⟩ ↦ ⟨⟨hl, hr⟩, hb⟩⟩

/-- Equip any semigroup `S` with trivial unary operations `domOp = id` and `ranOp = id`. -/
@[instance_reducible]
def biunaryOfBand (S : Type u) [Semigroup S] : BiunarySemigroup S :=
  { domOp := id, ranOp := id }
@[simp] theorem biunaryOfBand_domOp (S : Type u) [Semigroup S] : (biunaryOfBand S).domOp = id :=
  rfl
@[simp] theorem biunaryOfBand_ranOp (S : Type u) [Semigroup S] : (biunaryOfBand S).ranOp = id :=
  rfl

/-- Any band (`∀ x : S, x * x = x`) becomes a localisable biunary semigroup under `biunaryOfBand`.
-/
theorem isLocalisable_biunaryOfBand {S : Type u} [Semigroup S] (hband : ∀ x : S, x * x = x) :
    @IsLocalisable S (biunaryOfBand S) :=
  let _inst := biunaryOfBand S
  { domOp_mul_self := hband, domOp_mul_eq_domOp_mul_domOp := fun _ _ ↦ rfl
    domOp_mul_domOp := fun _ _ ↦ rfl, mul_ranOp_self := hband
    ranOp_mul_eq_ranOp_ranOp_mul := fun _ _ ↦ rfl, ranOp_mul_ranOp := fun _ _ ↦ rfl
    ranOp_domOp := fun _ ↦ rfl, domOp_ranOp := fun _ ↦ rfl }

/-- Under `biunaryOfBand`, `S` is localisable if and only if `S` is a band. -/
theorem isLocalisable_biunaryOfBand_iff {S : Type u} [Semigroup S] :
    @IsLocalisable S (biunaryOfBand S) ↔ ∀ x : S, x * x = x :=
  ⟨fun h ↦ h.domOp_mul_self, isLocalisable_biunaryOfBand⟩

/-- An *Ehresmann semigroup* is a localisable semigroup whose projections commute
($D(x) D(y) = D(y) D(x)$). -/
class IsEhresmann (S : Type u) [BiunarySemigroup S] : Prop extends IsLocalisable S where
  /-- Commutativity of domain projections $D(x) D(y) = D(y) D(x)$. -/
  domOp_mul_comm : ∀ x y : S, domOp x * domOp y = domOp y * domOp x

theorem isEhresmann_iff {S : Type u} [BiunarySemigroup S] :
    IsEhresmann S ↔ IsLocalisable S ∧ ∀ x y : S, domOp x * domOp y = domOp y * domOp x :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨hl, hc⟩ ↦ { toIsLocalisable := hl, domOp_mul_comm := hc }⟩

/-- Every Ehresmann semigroup has a semilattice of projections. -/
instance (priority := 100) IsEhresmann.toIsProjectionSemilattice
    {S : Type u} [BiunarySemigroup S] [IsEhresmann S] : IsProjectionSemilattice S where
  domOp_mul_comm := IsEhresmann.domOp_mul_comm

/-- Ehresmann semigroups are precisely the precat-semigroups satisfying the congruence conditions
whose projections form a semilattice. -/
theorem isEhresmann_iff_congruence_and_projectionSemilattice {S : Type u} [BiunarySemigroup S] :
    IsEhresmann S ↔ IsCongruence S ∧ IsProjectionSemilattice S := by
  rw [isEhresmann_iff, isLocalisable_iff_congruence_and_projectionBand,
    isProjectionSemilattice_iff]
  exact ⟨fun ⟨⟨hc, hb⟩, hcomm⟩ ↦ ⟨hc, hb, hcomm⟩, fun ⟨hc, hb, hcomm⟩ ↦ ⟨⟨hc, hb⟩, hcomm⟩⟩

/-! ### 6. D-Ample and Left Restriction Semigroups with Range (Subsection 2.7) -/

/-- A precat-semigroup `S` is *D-ample* if $x D(y) = D(x y) x$ for all $x, y \in S$. -/
class IsDAmple (S : Type u) [BiunarySemigroup S] : Prop extends IsPrecatSemigroup S where
  /-- D-ample law $x D(y) = D(x y) x$. -/
  mul_domOp_eq : ∀ x y : S, x * domOp y = domOp (x * y) * x
export IsDAmple (mul_domOp_eq)

theorem isDAmple_iff {S : Type u} [BiunarySemigroup S] :
    IsDAmple S ↔ IsPrecatSemigroup S ∧ ∀ x y : S, x * domOp y = domOp (x * y) * x :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨hp, hd⟩ ↦ { toIsPrecatSemigroup := hp, mul_domOp_eq := hd }⟩

/-- A biunary semigroup `S` is a *left restriction semigroup* with respect to `(· * ·, domOp)` if
$D(x) x = x$, $D(x) D(y) = D(y) D(x)$, $D(D(x) y) = D(x) D(y)$, and $x D(y) = D(x y) x$ for all
$x, y \in S$. -/
class IsLeftRestriction (S : Type u) [BiunarySemigroup S] : Prop where
  /-- $D(x) x = x$. -/
  domOp_mul_self : ∀ x : S, domOp x * x = x
  /-- $D(x) D(y) = D(y) D(x)$. -/
  domOp_mul_comm : ∀ x y : S, domOp x * domOp y = domOp y * domOp x
  /-- $D(D(x) y) = D(x) D(y)$. -/
  domOp_domOp_mul : ∀ x y : S, domOp (domOp x * y) = domOp x * domOp y
  /-- $x D(y) = D(x y) x$. -/
  mul_domOp_eq : ∀ x y : S, x * domOp y = domOp (x * y) * x

theorem isLeftRestriction_iff {S : Type u} [BiunarySemigroup S] :
    IsLeftRestriction S ↔
      (∀ x : S, domOp x * x = x) ∧ (∀ x y : S, domOp x * domOp y = domOp y * domOp x) ∧
      (∀ x y : S, domOp (domOp x * y) = domOp x * domOp y) ∧
      (∀ x y : S, x * domOp y = domOp (x * y) * x) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- In any left restriction semigroup, $D(x y) D(x) = D(x y)$ for all $x, y \in S$. -/
theorem domOp_mul_mul_domOp {S : Type u} [BiunarySemigroup S] [IsLeftRestriction S] (x y : S) :
    domOp (x * y) * domOp x = domOp (x * y) := by
  have hx : domOp x * (x * y) = x * y := by rw [← mul_assoc, IsLeftRestriction.domOp_mul_self]
  calc domOp (x * y) * domOp x = domOp x * domOp (x * y) :=
        IsLeftRestriction.domOp_mul_comm (x * y) x
    _ = domOp (domOp x * (x * y)) := (IsLeftRestriction.domOp_domOp_mul x (x * y)).symm
    _ = domOp (x * y) := by rw [hx]

/-- A precat-semigroup `S` is a *left restriction semigroup with range* if `(S, ·, domOp)` is a
left restriction semigroup and `ranOp` satisfies $R(x y) R(y) = R(x y)$ for all $x, y \in S$. -/
class IsLeftRestrictionWithRange (S : Type u) [BiunarySemigroup S] : Prop
    extends IsPrecatSemigroup S, IsLeftRestriction S where
  /-- Range absorption law $R(x y) R(y) = R(x y)$. -/
  ranOp_mul_mul_ranOp : ∀ x y : S, ranOp (x * y) * ranOp y = ranOp (x * y)
export IsLeftRestrictionWithRange (ranOp_mul_mul_ranOp)

theorem isLeftRestrictionWithRange_iff {S : Type u} [BiunarySemigroup S] :
    IsLeftRestrictionWithRange S ↔ IsPrecatSemigroup S ∧ IsLeftRestriction S ∧
      ∀ x y : S, ranOp (x * y) * ranOp y = ranOp (x * y) :=
  ⟨fun h ↦ ⟨h.1, h.toIsLeftRestriction, h.ranOp_mul_mul_ranOp⟩, fun ⟨hp, hlr, hr⟩ ↦
    { toIsPrecatSemigroup := hp, domOp_mul_comm := hlr.2, domOp_domOp_mul := hlr.3
      mul_domOp_eq := hlr.4, ranOp_mul_mul_ranOp := hr }⟩

section LeftRestrictionWithRangeAPI
variable {S : Type u} [BiunarySemigroup S] [IsLeftRestrictionWithRange S]
/-- Every left restriction semigroup with range satisfies the left congruence condition. -/
instance (priority := 100) IsLeftRestrictionWithRange.toIsLeftCongruence : IsLeftCongruence S where
  domOp_mul_eq_domOp_mul_domOp x y := by
    rw [IsLeftRestriction.mul_domOp_eq, IsLeftRestriction.domOp_domOp_mul, domOp_mul_mul_domOp]
/-- Every left restriction semigroup with range is D-ample. -/
instance (priority := 100) IsLeftRestrictionWithRange.toIsDAmple : IsDAmple S where
  mul_domOp_eq := IsLeftRestriction.mul_domOp_eq
/-- Every left restriction semigroup with range has a semilattice of projections. -/
instance (priority := 100) IsLeftRestrictionWithRange.toIsProjectionSemilattice :
    IsProjectionSemilattice S where
  mul_mem_projections {e f} he hf := by
    rw [mem_projections_iff_domOp_eq, ← domOp_eq_self_of_mem_projections he,
      IsLeftRestriction.domOp_domOp_mul, domOp_eq_self_of_mem_projections hf]
  domOp_mul_comm := IsLeftRestriction.domOp_mul_comm
/-- In a left restriction semigroup with range, `ranOp s` is the least projection `e ∈ D(S)`
satisfying `s * e = s`. -/
theorem ranOp_le_of_mul_eq_self {s : S} {e : projections S} (h : s * (e : S) = s) :
    (⟨ranOp s, ranOp_mem_projections s⟩ : projections S) ≤ e := by
  rw [projections_le_iff]
  calc ranOp s = ranOp (s * (e : S)) * ranOp (e : S) := by rw [ranOp_mul_mul_ranOp, h]
    _ = ranOp s * (e : S) := by rw [h, coe_ranOp_projections]
/-- In a left restriction semigroup with range, `s * e = s` holds iff `ranOp s ≤ e` in
`projections S`. -/
theorem mul_coe_projections_eq_self_iff {s : S} {e : projections S} :
    s * (e : S) = s ↔ (⟨ranOp s, ranOp_mem_projections s⟩ : projections S) ≤ e := by
  refine ⟨ranOp_le_of_mul_eq_self, fun h ↦ ?_⟩
  rw [projections_le_iff] at h
  calc s * (e : S) = s * (ranOp s * (e : S)) := by rw [← mul_assoc, mul_ranOp_self]
    _ = s := by rw [← h, mul_ranOp_self]
end LeftRestrictionWithRangeAPI

/-! ### 7. Concrete Non-Degenerate Instantiation: Partial Transformations $PT(X)$ -/

/-- The biunary semigroup $PT(X)$ of partial functions on `X` under left-to-right composition
(`(f * g) x = (f x).bind g`), equipped with domain and range partial identities. -/
@[ext] structure PartialFnBiunary (X : Type u) where
  /-- Underlying `Option`-valued partial map `X → Option X`. -/
  toFun : X → Option X

namespace PartialFnBiunary
section General
variable {X : Type u}
/-- Biunary semigroup structure on `PartialFnBiunary X` ($PT(X)$). -/
noncomputable instance instBiunarySemigroup : BiunarySemigroup (PartialFnBiunary X) where
  mul f g := ⟨fun x ↦ (f.toFun x).bind g.toFun⟩
  mul_assoc f g h := PartialFnBiunary.ext <| funext fun x ↦
    Option.bind_assoc (f.toFun x) g.toFun h.toFun
  domOp f := ⟨fun x ↦ (f.toFun x).map fun _ ↦ x⟩
  ranOp f := ⟨fun y ↦
    @ite _ (∃ x : X, f.toFun x = some y) (Classical.propDecidable _) (some y) none⟩
@[simp] theorem mul_toFun (f g : PartialFnBiunary X) (x : X) :
    (f * g).toFun x = (f.toFun x).bind g.toFun := rfl
@[simp] theorem domOp_toFun (f : PartialFnBiunary X) (x : X) :
    (domOp f).toFun x = (f.toFun x).map fun _ ↦ x := rfl
private theorem ext_some {f g : PartialFnBiunary X}
    (h : ∀ x y : X, f.toFun x = some y ↔ g.toFun x = some y) : f = g := by ext x y; exact h x y
private theorem mul_eq_some_iff (f g : PartialFnBiunary X) (x z : X) :
    (f * g).toFun x = some z ↔ ∃ y : X, f.toFun x = some y ∧ g.toFun y = some z := by
  cases h : f.toFun x <;> simp [mul_toFun, h]
private theorem domOp_eq_some_iff (f : PartialFnBiunary X) (x y : X) :
    (domOp f).toFun x = some y ↔ x = y ∧ ∃ z : X, f.toFun x = some z := by
  cases h : f.toFun x <;> simp [domOp_toFun, h]
private theorem ranOp_eq_some_iff (f : PartialFnBiunary X) (y z : X) :
    (ranOp f).toFun y = some z ↔ y = z ∧ ∃ x : X, f.toFun x = some y := by
  classical
  change (if ∃ x : X, f.toFun x = some y then some y else none) = some z ↔ _
  split_ifs with h <;> simp [h]
/-- `PartialFnBiunary X` is nontrivial whenever `X` is nonempty. -/
instance instNontrivial [Nonempty X] : Nontrivial (PartialFnBiunary X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨⟨fun _ ↦ none⟩, ⟨fun x ↦ some x⟩, fun h ↦ ?_⟩
  have hx := congrFun (congrArg PartialFnBiunary.toFun h) x₀; simp at hx
/-- `PartialFnBiunary X` ($PT(X)$) is an Ehresmann semigroup (hence localisable, semi-localisable,
congruence, weak congruence, projection semilattice, projection band, and precat-semigroup). -/
instance instIsEhresmann : IsEhresmann (PartialFnBiunary X) where
  domOp_mul_self f := ext_some fun x y ↦ by simp only [mul_eq_some_iff, domOp_eq_some_iff]; grind
  domOp_mul_eq_domOp_mul_domOp f g := ext_some fun x y ↦ by
    simp only [domOp_eq_some_iff, mul_eq_some_iff]; grind
  domOp_mul_domOp f g := ext_some fun x y ↦ by
    simp only [mul_eq_some_iff, domOp_eq_some_iff]; grind
  mul_ranOp_self f := ext_some fun x y ↦ by simp only [mul_eq_some_iff, ranOp_eq_some_iff]; grind
  ranOp_mul_eq_ranOp_ranOp_mul f g := ext_some fun y z ↦ by
    simp only [ranOp_eq_some_iff, mul_eq_some_iff]; grind
  ranOp_mul_ranOp f g := ext_some fun y z ↦ by
    simp only [mul_eq_some_iff, ranOp_eq_some_iff]; grind
  ranOp_domOp f := ext_some fun x y ↦ by simp only [ranOp_eq_some_iff, domOp_eq_some_iff]; grind
  domOp_ranOp f := ext_some fun y z ↦ by simp only [domOp_eq_some_iff, ranOp_eq_some_iff]; grind
  domOp_mul_comm f g := ext_some fun x y ↦ by
    simp only [mul_eq_some_iff, domOp_eq_some_iff]; grind
/-- `PartialFnBiunary X` ($PT(X)$) is a cat-semigroup. -/
instance instIsCatSemigroup : IsCatSemigroup (PartialFnBiunary X) := inferInstance
/-- `PartialFnBiunary X` ($PT(X)$) satisfies the strong match-up conditions. -/
instance instIsStrongMatchUp : IsStrongMatchUp (PartialFnBiunary X) where
  ranOp_mul_domOp_eq f g := by
    rw [ranOp_mul_eq_ranOp_ranOp_mul, domOp_mul_eq_domOp_mul_domOp (ranOp f) g,
      ranOp_mul_of_mem_projections (ranOp_mem_projections f) (domOp_mem_projections g),
      domOp_mul_of_mem_projections (ranOp_mem_projections f) (domOp_mem_projections g)]
  mul_domOp_mul_ranOp_mul f g := by
    rw [mul_assoc f (domOp g) (ranOp f), ← domOp_ranOp f,
      IsProjectionSemilattice.domOp_mul_comm g (ranOp f), domOp_ranOp f,
      ← mul_assoc f (ranOp f) (domOp g), mul_ranOp_self, mul_assoc, domOp_mul_self]
/-- `PartialFnBiunary X` ($PT(X)$) satisfies both match-up conditions. -/
instance instIsMatchUp : IsMatchUp (PartialFnBiunary X) where
  ranOp_mul_domOp_eq_domOp f g := by
    conv_lhs => rw [← domOp_mul_domOp_self g, ← mul_assoc]
    exact IsStrongMatchUp.ranOp_mul_domOp_eq (f * domOp g) g
  domOp_ranOp_mul_eq_ranOp f g := by
    conv_lhs => rw [← ranOp_mul_ranOp_self f, mul_assoc]
    exact (IsStrongMatchUp.ranOp_mul_domOp_eq f (ranOp f * g)).symm
/-- `PartialFnBiunary X` ($PT(X)$) is a left restriction semigroup with range, hence also
`IsLeftRestriction` and `IsDAmple`. -/
instance instIsLeftRestrictionWithRange : IsLeftRestrictionWithRange (PartialFnBiunary X) where
  toIsPrecatSemigroup := inferInstance
  domOp_mul_comm := IsEhresmann.domOp_mul_comm
  domOp_domOp_mul f g := (IsLocalisable.domOp_mul_domOp f g).symm
  mul_domOp_eq f g := ext_some fun x z ↦ by simp only [mul_eq_some_iff, domOp_eq_some_iff]; grind
  ranOp_mul_mul_ranOp f g := by rw [IsLocalisable.ranOp_mul_ranOp, mul_assoc, mul_ranOp_self]
end General

/-- Concrete non-degeneracy witness in $PT(\mathrm{Bool})$: there exist non-commuting,
non-idempotent elements with distinct nontrivial domain and range projections. -/
theorem exists_nonIdempotent_partialFnBiunary_bool :
    ∃ f g : PartialFnBiunary Bool,
      f * g ≠ g * f ∧ ¬ IsIdempotentElem f ∧ domOp f ≠ f ∧ ranOp f ≠ f := by
  let f : PartialFnBiunary Bool := ⟨fun b ↦ if b then some false else none⟩
  let g : PartialFnBiunary Bool := ⟨fun b ↦ if b then none else some true⟩
  refine ⟨f, g, ?_, ?_, ?_, ?_⟩
  · intro h; have hx := congrFun (congrArg PartialFnBiunary.toFun h) true; simp [f, g] at hx
  · intro h; have hx := congrFun (congrArg PartialFnBiunary.toFun h.eq) true; simp [f] at hx
  · intro h; have hx := congrFun (congrArg PartialFnBiunary.toFun h) true; simp [f] at hx
  · intro h
    have hx := congrFun (congrArg PartialFnBiunary.toFun h) false
    have hran : (ranOp f).toFun false = some false :=
      (ranOp_eq_some_iff f false false).mpr ⟨rfl, true, rfl⟩
    rw [hran] at hx; simp [f] at hx
end PartialFnBiunary

end Papers.arxiv_2305_08064
