module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v1),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Sets with an Extensional Inequality

Formalization of Section 2 ("Sets with an extensional inequality") of Iosif Petrakis,
"Topologies of open complemented subsets" (`arXiv:2312.17095v1`), covering Bishop-style sets
(`Setoid`), sets with an inequality (`Ineq`) and their axiom hierarchy (`IsExtIneq`,
`IsTightIneq`, `IsSymmIneq`, `IsCotransIneq`, `IsDiscreteIneq`, `IsApartness`), canonical
inequalities on `ℕ`, `Bool`, `ℝ`, metric spaces, function-induced sets, products, and function
spaces, setoid functions (`SetoidFun`) and their morphism classes, inverses and left
inequality-adjoints, BST formulas with strong negation, and the categories `SetIneqCat` and
`SetExtIneqCat`.

## Main declarations

* `Papers.«arxiv-2312.17095».Ineq`, `Papers.«arxiv-2312.17095».Ineq.irrefl`,
  `Papers.«arxiv-2312.17095».IsExtIneq`, `Papers.«arxiv-2312.17095».IsTightIneq`,
  `Papers.«arxiv-2312.17095».IsSymmIneq`, `Papers.«arxiv-2312.17095».IsCotransIneq`,
  `Papers.«arxiv-2312.17095».IsDiscreteIneq`, `Papers.«arxiv-2312.17095».IsApartness`,
  `Papers.«arxiv-2312.17095».IsApartness.toIsExtIneq`.
* `Papers.«arxiv-2312.17095».Ineq.ofEq`, `Papers.«arxiv-2312.17095».Nat.instIneq`,
  `Papers.«arxiv-2312.17095».Bool.instIneq`, `Papers.«arxiv-2312.17095».metricIneq`,
  `Papers.«arxiv-2312.17095».Real.instIneq`, `Papers.«arxiv-2312.17095».Real.ineq_iff_gt_or_lt`,
  `Papers.«arxiv-2312.17095».funInducedIneq`,
  `Papers.«arxiv-2312.17095».isTightIneq_funInducedIneq_iff`.
* `Papers.«arxiv-2312.17095».SetoidFun`, `Papers.«arxiv-2312.17095».SetoidFun.IsEmbedding`,
  `Papers.«arxiv-2312.17095».SetoidFun.IsSurjection`,
  `Papers.«arxiv-2312.17095».SetoidFun.IsStronglyExtensional`,
  `Papers.«arxiv-2312.17095».SetoidFun.IsIneqInj`,
  `Papers.«arxiv-2312.17095».SetoidFun.IsStrongInj`,
  `Papers.«arxiv-2312.17095».SetoidFun.IsLeftInverse`,
  `Papers.«arxiv-2312.17095».SetoidFun.IsRightInverse`,
  `Papers.«arxiv-2312.17095».SetoidFun.IsInverse`,
  `Papers.«arxiv-2312.17095».SetoidFun.IsLeftIneqAdjoint`.
* `Papers.«arxiv-2312.17095».prodIneq`, `Papers.«arxiv-2312.17095».setoidFunIneq`,
  `Papers.«arxiv-2312.17095».SetoidFun.isStronglyExtensional_fst`,
  `Papers.«arxiv-2312.17095».SetoidFun.isStronglyExtensional_snd`,
  `Papers.«arxiv-2312.17095».SetoidFun.isStronglyExtensional_const`.
* `Papers.«arxiv-2312.17095».SetoidFun.isLeftInverse_isSurjection_and_isStrongInj`,
  `Papers.«arxiv-2312.17095».SetoidFun.isLeftInverse_isStronglyExtensional`,
  `Papers.«arxiv-2312.17095».SetoidFun.isLeftInverse_isIneqInj`,
  `Papers.«arxiv-2312.17095».SetoidFun.isRightInverse_isSurjection`,
  `Papers.«arxiv-2312.17095».SetoidFun.isRightInverse_isEmbedding`,
  `Papers.«arxiv-2312.17095».SetoidFun.isRightInverse_isIneqInj`,
  `Papers.«arxiv-2312.17095».SetoidFun.isRightInverse_isStronglyExtensional`,
  `Papers.«arxiv-2312.17095».SetoidFun.isLeftInverse_equiv_isRightInverse`,
  `Papers.«arxiv-2312.17095».SetoidFun.isInverse_isSurjection_and_surj_isStrongInj`,
  `Papers.«arxiv-2312.17095».SetoidFun.isInverse_isIneqInj_iff_isStronglyExtensional`.
* `Papers.«arxiv-2312.17095».SetoidFun.isLeftIneqAdjoint_isIneqInj_left`,
  `Papers.«arxiv-2312.17095».SetoidFun.isLeftIneqAdjoint_isIneqInj_right`,
  `Papers.«arxiv-2312.17095».SetoidFun.isLeftIneqAdjoint_isStronglyExtensional_left`,
  `Papers.«arxiv-2312.17095».SetoidFun.isLeftIneqAdjoint_isStronglyExtensional_right`,
  `Papers.«arxiv-2312.17095».not_leftIneqAdjoint_preserves_isIneqInj_without_symm`,
  `Papers.«arxiv-2312.17095».not_leftIneqAdjoint_preserves_isStronglyExtensional_without_symm`,
  `Papers.«arxiv-2312.17095».SetoidFun.isInverse_isLeftIneqAdjoint`.
* `Papers.«arxiv-2312.17095».BSTFormula`, `Papers.«arxiv-2312.17095».BSTFormula.strongNeg`,
  `Papers.«arxiv-2312.17095».BSTFormula.doubleStrongNeg`,
  `Papers.«arxiv-2312.17095».BSTFormula.strongImp`,
  `Papers.«arxiv-2312.17095».BSTFormula.eval`,
  `Papers.«arxiv-2312.17095».BSTFormula.eval_strongNeg_neg_iff`.
* `Papers.«arxiv-2312.17095».SetIneqCat`, `Papers.«arxiv-2312.17095».SetExtIneqCat`.

## Source correspondence

* `main.tex`, Section 2 (`\label{sec: setineq}`, lines 1408–1718):
  Definitions `\label{def: function}`, `\label{def: formulas}`, `\label{def: strongneg}`,
  `\label{def: apartness}`, `\label{def: setineq}`, `\label{def: canonicalineq}`,
  `\label{def: canonical}`, `\label{def: invcats}`; Propositions `\label{prp: leftinv}`,
  `\label{prp: rightinv}`, `\label{prp: inv}`, `\label{prp: adj}`; and line 1995 for
  `eval_strongNeg_neg_iff`.

## Formalization notes

* Proposition `\label{prp: adj}` (lines 1678–1686) is stated for sets with an extensional
  inequality without assuming symmetry (`\mathrm{Ineq}_4`). Without symmetry on either set,
  parts (i) and (ii) fail: explicit `Fin 3` counterexamples are proved in
  `not_leftIneqAdjoint_preserves_isIneqInj_without_symm` and
  `not_leftIneqAdjoint_preserves_isStronglyExtensional_without_symm`. All four parts hold under
  a single-side symmetry hypothesis (`IsSymmIneq Y` / `IsSymmIneq X`).
* In the remark after `\label{prp: adj}` (line 1690), deducing `g ⊣ f` from a two-sided inverse
  `g` of `f` requires both `f` and `g` to be strongly extensional (equivalently, `f` is a strongly
  extensional inequality-injection).
-/

@[expose] public section

namespace Papers.arxiv_2312_17095

universe u v w

/-! ### Sets with an inequality and axiom hierarchy -/

/-- A Bishop-style set `(X, ≈)` with an inequality `ineq` satisfying `x ≈ y → ¬ ineq x y`. -/
class Ineq (X : Type u) extends Setoid X where
  /-- The inequality relation on `X`. -/
  ineq : X → X → Prop
  /-- Equivalent elements cannot stand in the inequality relation. -/
  irrefl_of_equiv : ∀ {x y : X}, x ≈ y → ¬ ineq x y

/-- Scoped infix notation `x ≠ᵢ y` for `Ineq.ineq x y`. -/
scoped[Papers.arxiv_2312_17095] infix:50 " ≠ᵢ " => Ineq.ineq

/-- No element stands in the inequality relation to itself. -/
theorem Ineq.irrefl {X : Type u} [Ineq X] (x : X) : ¬ (x ≠ᵢ x) :=
  Ineq.irrefl_of_equiv (Setoid.refl x)

/-- Extensionality of an inequality: equivalent pairs preserve `≠ᵢ`. -/
class IsExtIneq (X : Type u) [Ineq X] : Prop where
  /-- Extensionality with respect to setoid equivalence in both arguments. -/
  ext : ∀ {x x' y y' : X}, x ≈ x' → y ≈ y' → (x ≠ᵢ y) → (x' ≠ᵢ y')

/-- Tightness of an inequality: `¬ (x ≠ᵢ y) → x ≈ y`. -/
class IsTightIneq (X : Type u) [Ineq X] : Prop where
  /-- Tightness: `¬ (x ≠ᵢ y) → x ≈ y`. -/
  tight : ∀ {x y : X}, ¬ (x ≠ᵢ y) → x ≈ y

/-- Symmetry of an inequality: `x ≠ᵢ y → y ≠ᵢ x`. -/
class IsSymmIneq (X : Type u) [Ineq X] : Prop where
  /-- Symmetry of `Ineq.ineq`. -/
  symm : ∀ {x y : X}, (x ≠ᵢ y) → (y ≠ᵢ x)

/-- Cotransitivity of an inequality: `x ≠ᵢ y → ∀ z, z ≠ᵢ x ∨ z ≠ᵢ y`. -/
class IsCotransIneq (X : Type u) [Ineq X] : Prop where
  /-- Cotransitivity of `Ineq.ineq`. -/
  cotrans : ∀ {x y : X}, (x ≠ᵢ y) → ∀ z : X, (z ≠ᵢ x) ∨ (z ≠ᵢ y)

/-- Discreteness of an inequality: `x ≈ y ∨ x ≠ᵢ y`. -/
class IsDiscreteIneq (X : Type u) [Ineq X] : Prop where
  /-- Discreteness: `x ≈ y ∨ x ≠ᵢ y`. -/
  discrete : ∀ x y : X, x ≈ y ∨ (x ≠ᵢ y)

/-- An apartness relation is a symmetric, cotransitive inequality. -/
class IsApartness (X : Type u) [Ineq X] : Prop extends IsSymmIneq X, IsCotransIneq X

/-- Extensionality equivalence: equivalent pairs have equivalent inequality propositions. -/
theorem IsExtIneq.congr {X : Type u} [Ineq X] [IsExtIneq X] {x x' y y' : X}
    (hx : x ≈ x') (hy : y ≈ y') : (x ≠ᵢ y) ↔ (x' ≠ᵢ y') :=
  ⟨IsExtIneq.ext hx hy, IsExtIneq.ext (Setoid.symm hx) (Setoid.symm hy)⟩

/-- Every apartness relation is extensional. -/
theorem IsApartness.isExtIneq {X : Type u} [Ineq X] [IsApartness X]
    {x x' y y' : X} (hx : x ≈ x') (hy : y ≈ y') (hxy : x ≠ᵢ y) : x' ≠ᵢ y' := by
  rcases IsCotransIneq.cotrans hxy x' with h1 | h2
  · exact False.elim (Ineq.irrefl_of_equiv (Setoid.symm hx) h1)
  · rcases IsCotransIneq.cotrans h2 y' with h3 | h4
    · exact IsSymmIneq.symm h3
    · exact False.elim (Ineq.irrefl_of_equiv (Setoid.symm hy) h4)

/-- Every apartness relation yields an `IsExtIneq` proof. -/
theorem IsApartness.toIsExtIneq {X : Type u} [Ineq X] [IsApartness X] : IsExtIneq X :=
  ⟨IsApartness.isExtIneq⟩

/-- Tightness equivalence: in a tight inequality, `x ≈ y ↔ ¬ (x ≠ᵢ y)`. -/
theorem IsTightIneq.equiv_iff_not_ineq {X : Type u} [Ineq X] [IsTightIneq X] {x y : X} :
    x ≈ y ↔ ¬ (x ≠ᵢ y) :=
  ⟨Ineq.irrefl_of_equiv, IsTightIneq.tight⟩

/-- Every discrete inequality is tight. -/
theorem IsDiscreteIneq.toIsTightIneq {X : Type u} [Ineq X] [IsDiscreteIneq X] : IsTightIneq X where
  tight {x y} h := (IsDiscreteIneq.discrete x y).resolve_right h

/-! ### Functions between Bishop sets (`SetoidFun`) -/

/-- A function between Bishop sets `(X, ≈)` and `(Y, ≈)`: a map preserving setoid equivalence. -/
@[ext]
structure SetoidFun (X : Type u) (Y : Type v) [Setoid X] [Setoid Y] where
  /-- The underlying function on carriers. -/
  toFun : X → Y
  /-- Preservation of setoid equivalence. -/
  map_equiv : ∀ {x x' : X}, x ≈ x' → toFun x ≈ toFun x'

/-- The identity `SetoidFun` on a setoid `X`. -/
def SetoidFun.id (X : Type u) [Setoid X] : SetoidFun X X := ⟨fun x ↦ x, fun h ↦ h⟩
/-- The constant `SetoidFun` with value `y`. -/
def SetoidFun.const (X : Type u) {Y : Type v} [Setoid X] [Setoid Y] (y : Y) : SetoidFun X Y :=
  ⟨fun _ ↦ y, fun _ ↦ Setoid.refl y⟩

/-- The canonical product setoid on `X × Y`. -/
scoped instance prodSetoid {X : Type u} {Y : Type v} [Setoid X] [Setoid Y] :
    Setoid (X × Y) where
  r p q := p.1 ≈ q.1 ∧ p.2 ≈ q.2
  iseqv :=
    ⟨fun p ↦ ⟨Setoid.refl p.1, Setoid.refl p.2⟩,
     fun h ↦ ⟨Setoid.symm h.1, Setoid.symm h.2⟩,
     fun h1 h2 ↦ ⟨Setoid.trans h1.1 h2.1, Setoid.trans h1.2 h2.2⟩⟩

/-- First projection from a product of Bishop sets. -/
def SetoidFun.fst (X : Type u) (Y : Type v) [Setoid X] [Setoid Y] : SetoidFun (X × Y) X :=
  ⟨Prod.fst, fun h ↦ h.1⟩
/-- Second projection from a product of Bishop sets. -/
def SetoidFun.snd (X : Type u) (Y : Type v) [Setoid X] [Setoid Y] : SetoidFun (X × Y) Y :=
  ⟨Prod.snd, fun h ↦ h.2⟩

section SetoidFunAPI

variable {X : Type u} {Y : Type v} {Z : Type w} [Setoid X] [Setoid Y]

/-- `FunLike` coercion for `SetoidFun`. -/
instance SetoidFun.instFunLike : FunLike (SetoidFun X Y) X Y where
  coe := SetoidFun.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =]
theorem SetoidFun.coe_mk (f : X → Y) (hf : ∀ {x x' : X}, x ≈ x' → f x ≈ f x') (x : X) :
    (SetoidFun.mk f hf : SetoidFun X Y) x = f x := rfl

/-- Pointwise setoid equivalence on `SetoidFun X Y`. -/
instance SetoidFun.instSetoid : Setoid (SetoidFun X Y) where
  r f g := ∀ x : X, f x ≈ g x
  iseqv :=
    ⟨fun f x ↦ Setoid.refl (f x), fun h x ↦ Setoid.symm (h x),
     fun h1 h2 x ↦ Setoid.trans (h1 x) (h2 x)⟩

theorem SetoidFun.equiv_def (f g : SetoidFun X Y) : (f ≈ g) ↔ ∀ x : X, f x ≈ g x := Iff.rfl
@[simp, grind =]
theorem SetoidFun.equiv_iff (f g : SetoidFun X Y) : (f ≈ g) ↔ ∀ x : X, f x ≈ g x := Iff.rfl
theorem SetoidFun.id_def (x : X) : SetoidFun.id X x = x := rfl
@[simp, grind =] theorem SetoidFun.id_apply (x : X) : SetoidFun.id X x = x := rfl
theorem SetoidFun.const_def (y : Y) (x : X) : SetoidFun.const X y x = y := rfl
@[simp, grind =] theorem SetoidFun.const_apply (y : Y) (x : X) : SetoidFun.const X y x = y := rfl
@[scoped simp, scoped grind =]
theorem prodSetoid_equiv_iff (p q : X × Y) : (p ≈ q) ↔ p.1 ≈ q.1 ∧ p.2 ≈ q.2 := Iff.rfl
theorem SetoidFun.fst_def (p : X × Y) : SetoidFun.fst X Y p = p.1 := rfl
@[simp, grind =] theorem SetoidFun.fst_apply (p : X × Y) : SetoidFun.fst X Y p = p.1 := rfl
theorem SetoidFun.snd_def (p : X × Y) : SetoidFun.snd X Y p = p.2 := rfl
@[simp, grind =] theorem SetoidFun.snd_apply (p : X × Y) : SetoidFun.snd X Y p = p.2 := rfl

/-- Composition of two `SetoidFun`s. -/
def SetoidFun.comp [Setoid Z] (g : SetoidFun Y Z) (f : SetoidFun X Y) : SetoidFun X Z :=
  ⟨fun x ↦ g (f x), fun h ↦ g.map_equiv (f.map_equiv h)⟩

theorem SetoidFun.comp_def [Setoid Z] (g : SetoidFun Y Z) (f : SetoidFun X Y) (x : X) :
    (g.comp f) x = g (f x) := rfl
@[simp, grind =]
theorem SetoidFun.comp_apply [Setoid Z] (g : SetoidFun Y Z) (f : SetoidFun X Y) (x : X) :
    (g.comp f) x = g (f x) := rfl
@[simp]
theorem SetoidFun.comp_id (f : SetoidFun X Y) : f.comp (SetoidFun.id X) = f := rfl
@[simp]
theorem SetoidFun.id_comp (f : SetoidFun X Y) : (SetoidFun.id Y).comp f = f := rfl

theorem SetoidFun.comp_assoc {W : Type*} [Setoid W] [Setoid Z]
    (h : SetoidFun Y Z) (g : SetoidFun X Y) (f : SetoidFun W X) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Composition respects setoid equivalence of functions. -/
theorem SetoidFun.comp_congr [Setoid Z] {g g' : SetoidFun Y Z} {f f' : SetoidFun X Y}
    (hg : g ≈ g') (hf : f ≈ f') : g.comp f ≈ g'.comp f' :=
  fun x ↦ Setoid.trans (g.map_equiv (hf x)) (hg (f' x))

end SetoidFunAPI

/-! ### Canonical inequalities on concrete sets, metric spaces, and function-induced sets -/

/-- The equality-based inequality on a type `X`: `x ≈ y ↔ x = y` and `x ≠ᵢ y ↔ x ≠ y`. -/
@[instance_reducible]
def Ineq.ofEq (X : Type u) : Ineq X where
  r := Eq
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
  ineq := Ne
  irrefl_of_equiv h hne := hne h

theorem Ineq.ofEq_equiv_iff (X : Type u) (x y : X) :
    @HasEquiv.Equiv X (@instHasEquivOfSetoid X (Ineq.ofEq X).toSetoid) x y ↔ x = y := Iff.rfl
@[simp, grind =]
theorem Ineq.ofEq_ineq_iff (X : Type u) (x y : X) :
    @Ineq.ineq X (Ineq.ofEq X) x y ↔ x ≠ y := Iff.rfl

/-- `Ineq.ofEq X` is extensional. -/
theorem isExtIneq_ofEq (X : Type u) : @IsExtIneq X (Ineq.ofEq X) :=
  @IsExtIneq.mk X (Ineq.ofEq X) fun {_ _ _ _} hx hy hxy ↦ by cases hx; cases hy; exact hxy

/-- `Ineq.ofEq X` is an apartness relation. -/
theorem isApartness_ofEq (X : Type u) : @IsApartness X (Ineq.ofEq X) :=
  let _ : Ineq X := Ineq.ofEq X
  have _ : IsSymmIneq X := ⟨fun h ↦ h.symm⟩
  have _ : IsCotransIneq X := ⟨fun {x y} hxy z ↦ by
    classical
    by_cases hzx : z = x
    · exact Or.inr fun hzy ↦ hxy (hzx.symm.trans hzy)
    · exact Or.inl hzx⟩
  ⟨⟩

/-- `Ineq.ofEq X` is tight. -/
theorem isTightIneq_ofEq (X : Type u) : @IsTightIneq X (Ineq.ofEq X) :=
  @IsTightIneq.mk X (Ineq.ofEq X) fun {_ _} h ↦ by classical exact Classical.not_not.mp h

/-- `Ineq.ofEq X` is discrete. -/
theorem isDiscreteIneq_ofEq (X : Type u) : @IsDiscreteIneq X (Ineq.ofEq X) :=
  @IsDiscreteIneq.mk X (Ineq.ofEq X) fun x y ↦ by classical exact eq_or_ne x y

/-- The canonical inequality on `ℕ`: standard equality `=` and inequality `≠`. -/
@[instance_reducible] def Nat.instIneq : Ineq ℕ := Ineq.ofEq ℕ
/-- Scoped registration of `Nat.instIneq`. -/
scoped instance instIneqNat : Ineq ℕ := Nat.instIneq
/-- The canonical inequality on `ℕ` is extensional. -/
scoped instance instIsExtIneqNat : IsExtIneq ℕ := isExtIneq_ofEq ℕ
/-- The canonical inequality on `ℕ` is an apartness relation. -/
scoped instance instIsApartnessNat : IsApartness ℕ := isApartness_ofEq ℕ
/-- The canonical inequality on `ℕ` is tight. -/
scoped instance instIsTightIneqNat : IsTightIneq ℕ := isTightIneq_ofEq ℕ
/-- The canonical inequality on `ℕ` is discrete. -/
scoped instance instIsDiscreteIneqNat : IsDiscreteIneq ℕ := isDiscreteIneq_ofEq ℕ
/-- On `ℕ`, `Ineq.ineq` coincides with `≠`. -/
theorem Nat.ineq_iff (m n : ℕ) : Ineq.ineq m n ↔ m ≠ n := Iff.rfl

/-- The canonical inequality on `Bool` (modeling `𝟚 = {0, 1}`): equality `=` and inequality `≠`. -/
@[instance_reducible] def Bool.instIneq : Ineq Bool := Ineq.ofEq Bool
/-- Scoped registration of `Bool.instIneq`. -/
scoped instance instIneqBool : Ineq Bool := Bool.instIneq
/-- The canonical inequality on `Bool` is extensional. -/
scoped instance instIsExtIneqBool : IsExtIneq Bool := isExtIneq_ofEq Bool
/-- The canonical inequality on `Bool` is an apartness relation. -/
scoped instance instIsApartnessBool : IsApartness Bool := isApartness_ofEq Bool
/-- The canonical inequality on `Bool` is tight. -/
scoped instance instIsTightIneqBool : IsTightIneq Bool := isTightIneq_ofEq Bool
/-- The canonical inequality on `Bool` is discrete. -/
scoped instance instIsDiscreteIneqBool : IsDiscreteIneq Bool := isDiscreteIneq_ofEq Bool
/-- On `Bool`, `Ineq.ineq` coincides with `≠`. -/
theorem Bool.ineq_iff (a b : Bool) : Ineq.ineq a b ↔ a ≠ b := Iff.rfl

/-- Canonical inequality on a metric space `(X, d)`: `x ≈ y ↔ x = y` and `x ≠ᵢ y ↔ 0 < d x y`. -/
@[instance_reducible]
def metricIneq (X : Type u) [MetricSpace X] : Ineq X where
  r := Eq
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
  ineq x y := 0 < dist x y
  irrefl_of_equiv {_ _} h hlt := by subst h; simp at hlt

theorem metricIneq_ineq_def (X : Type u) [MetricSpace X] (x y : X) :
    @Ineq.ineq X (metricIneq X) x y ↔ 0 < dist x y := Iff.rfl

/-- The metric inequality is extensional. -/
theorem isExtIneq_metricIneq (X : Type u) [MetricSpace X] : @IsExtIneq X (metricIneq X) :=
  @IsExtIneq.mk X (metricIneq X) fun {_ _ _ _} hx hy hxy ↦ by cases hx; cases hy; exact hxy

/-- The metric inequality is tight. -/
theorem isTightIneq_metricIneq (X : Type u) [MetricSpace X] : @IsTightIneq X (metricIneq X) :=
  @IsTightIneq.mk X (metricIneq X) fun {_ _} h ↦ dist_le_zero.mp (le_of_not_gt h)

/-- The metric inequality is an apartness relation. -/
theorem isApartness_metricIneq (X : Type u) [MetricSpace X] : @IsApartness X (metricIneq X) := by
  let _ : Ineq X := metricIneq X
  have _ : IsSymmIneq X := ⟨fun {x y} (h : 0 < dist x y) ↦ by
    change 0 < dist y x; rwa [dist_comm]⟩
  have _ : IsCotransIneq X := ⟨fun {x y} (hxy : 0 < dist x y) z ↦ by
    change 0 < dist z x ∨ 0 < dist z y
    have hsum : 0 < dist x z + dist z y := lt_of_lt_of_le hxy (dist_triangle x z y)
    by_cases h1 : 0 < dist z x
    · exact Or.inl h1
    · right
      have hzx : dist x z ≤ 0 := by simpa [dist_comm] using le_of_not_gt h1
      linarith⟩
  exact ⟨⟩

/-- Canonical inequality on `ℝ`, defined via `metricIneq ℝ` (`0 < |a - b|`). -/
@[instance_reducible] def Real.instIneq : Ineq ℝ := metricIneq ℝ
/-- Scoped registration of `Real.instIneq`. -/
scoped instance instIneqReal : Ineq ℝ := Real.instIneq
/-- The canonical inequality on `ℝ` is extensional. -/
scoped instance instIsExtIneqReal : IsExtIneq ℝ := isExtIneq_metricIneq ℝ
/-- The canonical inequality on `ℝ` is tight. -/
scoped instance instIsTightIneqReal : IsTightIneq ℝ := isTightIneq_metricIneq ℝ
/-- The canonical inequality on `ℝ` is an apartness relation. -/
scoped instance instIsApartnessReal : IsApartness ℝ := isApartness_metricIneq ℝ

@[simp, grind =]
theorem Real.ineq_iff_abs_pos (a b : ℝ) : (a ≠ᵢ b) ↔ 0 < |a - b| := by
  change 0 < dist a b ↔ 0 < |a - b|; rw [Real.dist_eq]

/-- In `ℝ`, `a ≠ᵢ b` holds if and only if `a > b ∨ a < b`. -/
theorem Real.ineq_iff_gt_or_lt (a b : ℝ) : (a ≠ᵢ b) ↔ a > b ∨ a < b := by
  rw [Real.ineq_iff_abs_pos, abs_pos, sub_ne_zero, ne_iff_lt_or_gt, or_comm]

/-- The inequality on a setoid `X` induced by a set `F` of real-valued `SetoidFun`s:
`x ≠ᵢ y ↔ ∃ f ∈ F, 0 < |f x - f y|`. -/
@[instance_reducible]
def funInducedIneq {X : Type u} [s : Setoid X] (F : Set (SetoidFun X ℝ)) : Ineq X where
  toSetoid := s
  ineq x x' := ∃ f ∈ F, 0 < |f x - f x'|
  irrefl_of_equiv {x y} hxy := by
    rintro ⟨f, _, hpos⟩
    have hfeq : f x = f y := f.map_equiv hxy
    simp [hfeq] at hpos

theorem funInducedIneq_ineq_def {X : Type u} [Setoid X] (F : Set (SetoidFun X ℝ)) (x x' : X) :
    @Ineq.ineq X (funInducedIneq F) x x' ↔ ∃ f ∈ F, 0 < |f x - f x'| := Iff.rfl

/-- The function-induced inequality is an apartness relation. -/
theorem isApartness_funInducedIneq {X : Type u} [Setoid X] (F : Set (SetoidFun X ℝ)) :
    @IsApartness X (funInducedIneq F) := by
  let _ : Ineq X := funInducedIneq F
  have _ : IsSymmIneq X := ⟨fun {x y} ⟨f, hf, hpos⟩ ↦
    ⟨f, hf, by simpa [abs_sub_comm] using hpos⟩⟩
  have _ : IsCotransIneq X := ⟨fun {x y} ⟨f, hf, hpos⟩ z ↦ by
    have hreal : (f x ≠ᵢ f y) := (Real.ineq_iff_abs_pos _ _).mpr hpos
    rcases IsCotransIneq.cotrans hreal (f z) with h1 | h2
    · exact Or.inl ⟨f, hf, (Real.ineq_iff_abs_pos _ _).mp h1⟩
    · exact Or.inr ⟨f, hf, (Real.ineq_iff_abs_pos _ _).mp h2⟩⟩
  exact ⟨⟩

/-- The function-induced inequality is extensional. -/
theorem isExtIneq_funInducedIneq {X : Type u} [Setoid X] (F : Set (SetoidFun X ℝ)) :
    @IsExtIneq X (funInducedIneq F) :=
  let _ : Ineq X := funInducedIneq F
  let _ : IsApartness X := isApartness_funInducedIneq F
  IsApartness.toIsExtIneq

/-- The function-induced inequality `funInducedIneq F` is tight if and only if `F` separates
non-equivalent points of `X`. -/
theorem isTightIneq_funInducedIneq_iff {X : Type u} [Setoid X] (F : Set (SetoidFun X ℝ)) :
    @IsTightIneq X (funInducedIneq F) ↔ ∀ x x' : X, (∀ f ∈ F, f x = f x') → x ≈ x' := by
  constructor
  · intro ht x x' hsep
    refine @IsTightIneq.tight X (funInducedIneq F) ht x x' ?_
    rintro ⟨f, hf, hpos⟩
    have hfeq := hsep f hf
    simp [hfeq] at hpos
  · intro hsep
    refine @IsTightIneq.mk X (funInducedIneq F) fun {x x'} hnot ↦ hsep x x' fun f hf ↦ ?_
    by_contra hne
    exact hnot ⟨f, hf, abs_pos.mpr (sub_ne_zero.mpr hne)⟩

/-! ### Predicates on `SetoidFun` -/

section Predicates

variable {X : Type u} {Y : Type v}

/-- A `SetoidFun` is an embedding if `f x ≈ f x' → x ≈ x'`. -/
def SetoidFun.IsEmbedding [Setoid X] [Setoid Y] (f : SetoidFun X Y) : Prop :=
  ∀ ⦃x x' : X⦄, f x ≈ f x' → x ≈ x'

theorem SetoidFun.isEmbedding_def [Setoid X] [Setoid Y] (f : SetoidFun X Y) :
    f.IsEmbedding ↔ ∀ ⦃x x' : X⦄, f x ≈ f x' → x ≈ x' := Iff.rfl

/-- A `SetoidFun` is a surjection if every `y : Y` is equivalent to some `f x`. -/
def SetoidFun.IsSurjection [Setoid X] [Setoid Y] (f : SetoidFun X Y) : Prop :=
  ∀ y : Y, ∃ x : X, f x ≈ y

theorem SetoidFun.isSurjection_def [Setoid X] [Setoid Y] (f : SetoidFun X Y) :
    f.IsSurjection ↔ ∀ y : Y, ∃ x : X, f x ≈ y := Iff.rfl

/-- A `SetoidFun` is strongly extensional if `f x ≠ᵢ f x' → x ≠ᵢ x'`. -/
def SetoidFun.IsStronglyExtensional [Ineq X] [Ineq Y] (f : SetoidFun X Y) : Prop :=
  ∀ ⦃x x' : X⦄, (f x ≠ᵢ f x') → (x ≠ᵢ x')

theorem SetoidFun.isStronglyExtensional_def [Ineq X] [Ineq Y] (f : SetoidFun X Y) :
    f.IsStronglyExtensional ↔ ∀ ⦃x x' : X⦄, (f x ≠ᵢ f x') → (x ≠ᵢ x') := Iff.rfl

/-- A `SetoidFun` is an inequality-injection if `x ≠ᵢ x' → f x ≠ᵢ f x'`. -/
def SetoidFun.IsIneqInj [Ineq X] [Ineq Y] (f : SetoidFun X Y) : Prop :=
  ∀ ⦃x x' : X⦄, (x ≠ᵢ x') → (f x ≠ᵢ f x')

theorem SetoidFun.isIneqInj_def [Ineq X] [Ineq Y] (f : SetoidFun X Y) :
    f.IsIneqInj ↔ ∀ ⦃x x' : X⦄, (x ≠ᵢ x') → (f x ≠ᵢ f x') := Iff.rfl

/-- A `SetoidFun` is a strong injection if it is both an inequality-injection and an embedding. -/
def SetoidFun.IsStrongInj [Ineq X] [Ineq Y] (f : SetoidFun X Y) : Prop :=
  f.IsIneqInj ∧ f.IsEmbedding

theorem SetoidFun.isStrongInj_def [Ineq X] [Ineq Y] (f : SetoidFun X Y) :
    f.IsStrongInj ↔ f.IsIneqInj ∧ f.IsEmbedding := Iff.rfl

/-- `g : SetoidFun Y X` is a left inverse of `f : SetoidFun X Y` (`f ∘ g ≈ id_Y`). -/
def SetoidFun.IsLeftInverse [Setoid X] [Setoid Y] (g : SetoidFun Y X) (f : SetoidFun X Y) : Prop :=
  f.comp g ≈ SetoidFun.id Y

theorem SetoidFun.isLeftInverse_def [Setoid X] [Setoid Y] (g : SetoidFun Y X) (f : SetoidFun X Y) :
    g.IsLeftInverse f ↔ ∀ y : Y, f (g y) ≈ y := Iff.rfl

/-- `g : SetoidFun Y X` is a right inverse of `f : SetoidFun X Y` (`g ∘ f ≈ id_X`). -/
def SetoidFun.IsRightInverse [Setoid X] [Setoid Y] (g : SetoidFun Y X) (f : SetoidFun X Y) :
    Prop := g.comp f ≈ SetoidFun.id X

theorem SetoidFun.isRightInverse_def [Setoid X] [Setoid Y]
    (g : SetoidFun Y X) (f : SetoidFun X Y) :
    g.IsRightInverse f ↔ ∀ x : X, g (f x) ≈ x := Iff.rfl

/-- `g : SetoidFun Y X` is a two-sided inverse of `f : SetoidFun X Y`. -/
def SetoidFun.IsInverse [Setoid X] [Setoid Y] (g : SetoidFun Y X) (f : SetoidFun X Y) : Prop :=
  g.IsLeftInverse f ∧ g.IsRightInverse f

theorem SetoidFun.isInverse_def [Setoid X] [Setoid Y] (g : SetoidFun Y X) (f : SetoidFun X Y) :
    g.IsInverse f ↔ g.IsLeftInverse f ∧ g.IsRightInverse f := Iff.rfl

/-- `g : SetoidFun Y X` is a left inequality-adjoint of `f` (`g ⊣ f`): `g y ≠ᵢ x ↔ y ≠ᵢ f x`. -/
def SetoidFun.IsLeftIneqAdjoint [Ineq X] [Ineq Y] (g : SetoidFun Y X) (f : SetoidFun X Y) : Prop :=
  ∀ (x : X) (y : Y), (g y ≠ᵢ x) ↔ (y ≠ᵢ f x)

theorem SetoidFun.isLeftIneqAdjoint_def [Ineq X] [Ineq Y]
    (g : SetoidFun Y X) (f : SetoidFun X Y) :
    g.IsLeftIneqAdjoint f ↔ ∀ (x : X) (y : Y), (g y ≠ᵢ x) ↔ (y ≠ᵢ f x) := Iff.rfl

/-- Every constant function between sets with an inequality is strongly extensional. -/
theorem SetoidFun.isStronglyExtensional_const [Ineq X] [Ineq Y] (y : Y) :
    (SetoidFun.const X y).IsStronglyExtensional := fun _ _ h ↦ False.elim (Ineq.irrefl y h)

/-- Equivalence invariance of `IsEmbedding`. -/
theorem SetoidFun.IsEmbedding.congr [Setoid X] [Setoid Y]
    {f g : SetoidFun X Y} (hfg : f ≈ g) (hf : f.IsEmbedding) : g.IsEmbedding :=
  fun _ _ h ↦ hf (Setoid.trans (hfg _) (Setoid.trans h (Setoid.symm (hfg _))))

/-- Equivalence invariance of `IsSurjection`. -/
theorem SetoidFun.IsSurjection.congr [Setoid X] [Setoid Y]
    {f g : SetoidFun X Y} (hfg : f ≈ g) (hf : f.IsSurjection) : g.IsSurjection :=
  fun y ↦ let ⟨x, hx⟩ := hf y; ⟨x, Setoid.trans (Setoid.symm (hfg x)) hx⟩

/-- Equivalence invariance of `IsStronglyExtensional` for extensional codomain inequalities. -/
theorem SetoidFun.IsStronglyExtensional.congr [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f g : SetoidFun X Y} (hfg : f ≈ g) (hf : f.IsStronglyExtensional) : g.IsStronglyExtensional :=
  fun _ _ h ↦ hf (IsExtIneq.ext (Setoid.symm (hfg _)) (Setoid.symm (hfg _)) h)

/-- Equivalence invariance of `IsIneqInj` for extensional codomain inequalities. -/
theorem SetoidFun.IsIneqInj.congr [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f g : SetoidFun X Y} (hfg : f ≈ g) (hf : f.IsIneqInj) : g.IsIneqInj :=
  fun _ _ h ↦ IsExtIneq.ext (hfg _) (hfg _) (hf h)

/-- Equivalence invariance of `IsStrongInj` for extensional codomain inequalities. -/
theorem SetoidFun.IsStrongInj.congr [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f g : SetoidFun X Y} (hfg : f ≈ g) (hf : f.IsStrongInj) : g.IsStrongInj :=
  ⟨hf.1.congr hfg, hf.2.congr hfg⟩

end Predicates

/-! ### Canonical inequalities on products and function spaces -/

/-- Canonical inequality on a product `X × Y`: `(x, y) ≠ᵢ (x', y') ↔ x ≠ᵢ x' ∨ y ≠ᵢ y'`. -/
scoped instance prodIneq {X : Type u} {Y : Type v} [Ineq X] [Ineq Y] : Ineq (X × Y) where
  toSetoid := prodSetoid
  ineq p q := (p.1 ≠ᵢ q.1) ∨ (p.2 ≠ᵢ q.2)
  irrefl_of_equiv h hne := hne.elim (Ineq.irrefl_of_equiv h.1) (Ineq.irrefl_of_equiv h.2)

@[simp, grind =]
theorem prodIneq_ineq_iff {X : Type u} {Y : Type v} [Ineq X] [Ineq Y] (p q : X × Y) :
    (p ≠ᵢ q) ↔ (p.1 ≠ᵢ q.1) ∨ (p.2 ≠ᵢ q.2) := Iff.rfl

/-- Extensionality is preserved by the canonical product inequality. -/
scoped instance prodIneq_isExtIneq {X : Type u} {Y : Type v}
    [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y] : IsExtIneq (X × Y) where
  ext hx hy h := h.elim (fun h1 ↦ Or.inl (IsExtIneq.ext hx.1 hy.1 h1))
    (fun h2 ↦ Or.inr (IsExtIneq.ext hx.2 hy.2 h2))

/-- Symmetry is preserved by the canonical product inequality. -/
scoped instance prodIneq_isSymmIneq {X : Type u} {Y : Type v}
    [Ineq X] [IsSymmIneq X] [Ineq Y] [IsSymmIneq Y] : IsSymmIneq (X × Y) where
  symm h := h.elim (fun h1 ↦ Or.inl (IsSymmIneq.symm h1)) (fun h2 ↦ Or.inr (IsSymmIneq.symm h2))

/-- Cotransitivity is preserved by the canonical product inequality. -/
scoped instance prodIneq_isCotransIneq {X : Type u} {Y : Type v}
    [Ineq X] [IsCotransIneq X] [Ineq Y] [IsCotransIneq Y] : IsCotransIneq (X × Y) where
  cotrans h z := h.elim
    (fun h1 ↦ (IsCotransIneq.cotrans h1 z.1).elim
      (fun hx ↦ Or.inl (Or.inl hx)) (fun hy ↦ Or.inr (Or.inl hy)))
    (fun h2 ↦ (IsCotransIneq.cotrans h2 z.2).elim
      (fun hx ↦ Or.inl (Or.inr hx)) (fun hy ↦ Or.inr (Or.inr hy)))

/-- Apartness is preserved by the canonical product inequality. -/
scoped instance prodIneq_isApartness {X : Type u} {Y : Type v}
    [Ineq X] [IsApartness X] [Ineq Y] [IsApartness Y] : IsApartness (X × Y) where

/-- Discreteness is preserved by the canonical product inequality. -/
scoped instance prodIneq_isDiscreteIneq {X : Type u} {Y : Type v}
    [Ineq X] [IsDiscreteIneq X] [Ineq Y] [IsDiscreteIneq Y] : IsDiscreteIneq (X × Y) where
  discrete p q := by
    rcases IsDiscreteIneq.discrete p.1 q.1 with h1 | h1
    · rcases IsDiscreteIneq.discrete p.2 q.2 with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h1)

/-- The first projection `X × Y → X` is strongly extensional. -/
theorem SetoidFun.isStronglyExtensional_fst (X : Type u) (Y : Type v) [Ineq X] [Ineq Y] :
    (SetoidFun.fst X Y).IsStronglyExtensional := fun _ _ h ↦ Or.inl h

/-- The second projection `X × Y → Y` is strongly extensional. -/
theorem SetoidFun.isStronglyExtensional_snd (X : Type u) (Y : Type v) [Ineq X] [Ineq Y] :
    (SetoidFun.snd X Y).IsStronglyExtensional := fun _ _ h ↦ Or.inr h

/-- Canonical inequality on the function space `SetoidFun X Y`: `f ≠ᵢ g ↔ ∃ x, f x ≠ᵢ g x`. -/
instance setoidFunIneq {X : Type u} {Y : Type v} [Setoid X] [Ineq Y] : Ineq (SetoidFun X Y) where
  toSetoid := SetoidFun.instSetoid
  ineq f g := ∃ x : X, f x ≠ᵢ g x
  irrefl_of_equiv h := fun ⟨x, hx⟩ ↦ Ineq.irrefl_of_equiv (h x) hx

@[simp, grind =]
theorem setoidFunIneq_ineq_iff {X : Type u} {Y : Type v} [Setoid X] [Ineq Y]
    (f g : SetoidFun X Y) : (f ≠ᵢ g) ↔ ∃ x : X, f x ≠ᵢ g x := Iff.rfl

/-- Extensionality is preserved by the canonical function-space inequality. -/
instance setoidFunIneq_isExtIneq {X : Type u} {Y : Type v} [Setoid X] [Ineq Y] [IsExtIneq Y] :
    IsExtIneq (SetoidFun X Y) where
  ext hf hg := fun ⟨x, hx⟩ ↦ ⟨x, IsExtIneq.ext (hf x) (hg x) hx⟩

/-- Symmetry is preserved by the canonical function-space inequality. -/
instance setoidFunIneq_isSymmIneq {X : Type u} {Y : Type v} [Setoid X] [Ineq Y] [IsSymmIneq Y] :
    IsSymmIneq (SetoidFun X Y) where
  symm := fun ⟨x, hx⟩ ↦ ⟨x, IsSymmIneq.symm hx⟩

/-- Cotransitivity is preserved by the canonical function-space inequality. -/
instance setoidFunIneq_isCotransIneq {X : Type u} {Y : Type v}
    [Setoid X] [Ineq Y] [IsCotransIneq Y] : IsCotransIneq (SetoidFun X Y) where
  cotrans := fun ⟨x, hx⟩ h ↦
    (IsCotransIneq.cotrans hx (h x)).elim (fun h1 ↦ Or.inl ⟨x, h1⟩) (fun h2 ↦ Or.inr ⟨x, h2⟩)

/-- Apartness is preserved by the canonical function-space inequality. -/
instance setoidFunIneq_isApartness {X : Type u} {Y : Type v}
    [Setoid X] [Ineq Y] [IsApartness Y] : IsApartness (SetoidFun X Y) where

/-! ### Left inverses, right inverses, two-sided inverses, and inequality-adjoints -/

section InversesAndAdjoints

variable {X : Type u} {Y : Type v}

/-- If `f` is strongly extensional into a set with an extensional inequality and `g` is a left
inverse of `f` (`f ∘ g ≈ id`), then `f` is a surjection and `g` is a strong injection. -/
theorem SetoidFun.isLeftInverse_isSurjection_and_isStrongInj
    [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} {g : SetoidFun Y X}
    (hf : f.IsStronglyExtensional) (hinv : g.IsLeftInverse f) :
    f.IsSurjection ∧ g.IsStrongInj :=
  ⟨fun y ↦ ⟨g y, hinv y⟩,
   ⟨fun y y' hy ↦ hf (IsExtIneq.ext (Setoid.symm (hinv y)) (Setoid.symm (hinv y')) hy),
    fun y y' hgy ↦ Setoid.trans (Setoid.symm (hinv y)) (Setoid.trans (f.map_equiv hgy) (hinv y'))⟩⟩

/-- If `f` is an inequality-injection into a set with an extensional inequality and `g` is a left
inverse of `f`, then `g` is strongly extensional. -/
theorem SetoidFun.isLeftInverse_isStronglyExtensional
    [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} {g : SetoidFun Y X}
    (hfinj : f.IsIneqInj) (hinv : g.IsLeftInverse f) : g.IsStronglyExtensional :=
  fun _ _ h ↦ IsExtIneq.ext (hinv _) (hinv _) (hfinj h)

/-- If `g` is a strongly extensional, surjective left inverse of `f` between sets with extensional
inequalities, then `f` is an inequality-injection. -/
theorem SetoidFun.isLeftInverse_isIneqInj
    [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} {g : SetoidFun Y X}
    (hinv : g.IsLeftInverse f) (hgse : g.IsStronglyExtensional) (hgsurj : g.IsSurjection) :
    f.IsIneqInj := by
  intro x x' hx
  rcases hgsurj x with ⟨y, hy⟩
  rcases hgsurj x' with ⟨y', hy'⟩
  have hyy' : y ≠ᵢ y' := hgse (IsExtIneq.ext (Setoid.symm hy) (Setoid.symm hy') hx)
  exact IsExtIneq.ext (Setoid.trans (Setoid.symm (hinv y)) (f.map_equiv hy))
    (Setoid.trans (Setoid.symm (hinv y')) (f.map_equiv hy')) hyy'

/-- If `g` is a right inverse of `f` (`g ∘ f ≈ id`), then `g` is a surjection. -/
theorem SetoidFun.isRightInverse_isSurjection [Setoid X] [Setoid Y]
    {f : SetoidFun X Y} {g : SetoidFun Y X} (hinv : g.IsRightInverse f) : g.IsSurjection :=
  fun x ↦ ⟨f x, hinv x⟩

/-- If `g` is a right inverse of a surjection `f`, then `g` is an embedding. -/
theorem SetoidFun.isRightInverse_isEmbedding [Setoid X] [Setoid Y]
    {f : SetoidFun X Y} {g : SetoidFun Y X}
    (hinv : g.IsRightInverse f) (hfsurj : f.IsSurjection) : g.IsEmbedding := by
  intro y y' hgy
  rcases hfsurj y with ⟨x, hx⟩
  rcases hfsurj y' with ⟨x', hx'⟩
  have hxx' : x ≈ x' :=
    Setoid.trans (Setoid.symm (hinv x)) (Setoid.trans (g.map_equiv hx)
      (Setoid.trans hgy (Setoid.trans (Setoid.symm (g.map_equiv hx')) (hinv x'))))
  exact Setoid.trans (Setoid.symm hx) (Setoid.trans (f.map_equiv hxx') hx')

/-- If `g` is a strongly extensional right inverse of `f` from a set with an extensional
inequality, then `f` is an inequality-injection. -/
theorem SetoidFun.isRightInverse_isIneqInj
    [Ineq X] [IsExtIneq X] [Ineq Y]
    {f : SetoidFun X Y} {g : SetoidFun Y X}
    (hinv : g.IsRightInverse f) (hgse : g.IsStronglyExtensional) : f.IsIneqInj :=
  fun _ _ hx ↦ hgse (IsExtIneq.ext (Setoid.symm (hinv _)) (Setoid.symm (hinv _)) hx)

/-- If `f` is a surjective inequality-injection between sets with extensional inequalities and `g`
is a right inverse of `f`, then `g` is strongly extensional. -/
theorem SetoidFun.isRightInverse_isStronglyExtensional
    [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} {g : SetoidFun Y X}
    (hinv : g.IsRightInverse f) (hfsurj : f.IsSurjection) (hfinj : f.IsIneqInj) :
    g.IsStronglyExtensional := by
  intro y y' hgy
  rcases hfsurj y with ⟨x, hx⟩
  rcases hfsurj y' with ⟨x', hx'⟩
  exact IsExtIneq.ext hx hx' (hfinj (IsExtIneq.ext
    (Setoid.trans (g.map_equiv (Setoid.symm hx)) (hinv x))
    (Setoid.trans (g.map_equiv (Setoid.symm hx')) (hinv x')) hgy))

/-- Any left inverse and right inverse of the same `SetoidFun` are setoid-equivalent. -/
theorem SetoidFun.isLeftInverse_equiv_isRightInverse [Setoid X] [Setoid Y]
    {f : SetoidFun X Y} {gl gr : SetoidFun Y X}
    (hgl : gl.IsLeftInverse f) (hgr : gr.IsRightInverse f) : gl ≈ gr :=
  fun y ↦ Setoid.trans (Setoid.symm (hgr (gl y))) (gr.map_equiv (hgl y))

/-- If `f` is strongly extensional into a set with an extensional inequality and `g` is a
two-sided inverse of `f`, then `f` is a surjection and `g` is a surjective strong injection. -/
theorem SetoidFun.isInverse_isSurjection_and_surj_isStrongInj
    [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} {g : SetoidFun Y X}
    (hf : f.IsStronglyExtensional) (hinv : g.IsInverse f) :
    f.IsSurjection ∧ g.IsSurjection ∧ g.IsStrongInj :=
  let ⟨hfs, hgs⟩ := SetoidFun.isLeftInverse_isSurjection_and_isStrongInj hf hinv.1
  ⟨hfs, SetoidFun.isRightInverse_isSurjection hinv.2, hgs⟩

/-- For a two-sided inverse `g` of `f` between sets with extensional inequalities, `f` is an
inequality-injection if and only if `g` is strongly extensional. -/
theorem SetoidFun.isInverse_isIneqInj_iff_isStronglyExtensional
    [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f : SetoidFun X Y} {g : SetoidFun Y X} (hinv : g.IsInverse f) :
    f.IsIneqInj ↔ g.IsStronglyExtensional :=
  ⟨fun hfinj ↦ SetoidFun.isLeftInverse_isStronglyExtensional hfinj hinv.1,
   fun hgse ↦ SetoidFun.isRightInverse_isIneqInj hinv.2 hgse⟩

/-- If `g ⊣ f`, the inequality on `Y` is extensional and symmetric, and `f` is a surjective
inequality-injection, then `g` is an inequality-injection. -/
theorem SetoidFun.isLeftIneqAdjoint_isIneqInj_left
    [Ineq X] [Ineq Y] [IsExtIneq Y] [IsSymmIneq Y]
    {f : SetoidFun X Y} {g : SetoidFun Y X}
    (hadj : g.IsLeftIneqAdjoint f) (hfsurj : f.IsSurjection) (hfinj : f.IsIneqInj) :
    g.IsIneqInj := by
  intro y y' hyy'
  rcases hfsurj y with ⟨x, hx⟩
  have hy'fx : y' ≠ᵢ f x := IsExtIneq.ext (Setoid.refl y') (Setoid.symm hx) (IsSymmIneq.symm hyy')
  have hfgy'y : f (g y') ≠ᵢ y := IsExtIneq.ext (Setoid.refl _) hx (hfinj ((hadj x y').mpr hy'fx))
  exact (hadj (g y') y).mpr (IsSymmIneq.symm hfgy'y)

/-- If `g ⊣ f`, the inequality on `X` is extensional and symmetric, and `g` is a surjective
inequality-injection, then `f` is an inequality-injection. -/
theorem SetoidFun.isLeftIneqAdjoint_isIneqInj_right
    [Ineq X] [IsExtIneq X] [IsSymmIneq X] [Ineq Y]
    {f : SetoidFun X Y} {g : SetoidFun Y X}
    (hadj : g.IsLeftIneqAdjoint f) (hgsurj : g.IsSurjection) (hginj : g.IsIneqInj) :
    f.IsIneqInj := by
  intro x x' hxx'
  rcases hgsurj x' with ⟨y', hy'⟩
  have hgy'x : g y' ≠ᵢ x := IsExtIneq.ext (Setoid.symm hy') (Setoid.refl x) (IsSymmIneq.symm hxx')
  have hx'gfx : x' ≠ᵢ g (f x) := IsExtIneq.ext hy' (Setoid.refl _) (hginj ((hadj x y').mp hgy'x))
  exact (hadj x' (f x)).mp (IsSymmIneq.symm hx'gfx)

/-- If `g ⊣ f`, the inequality on `Y` is extensional and symmetric, and `f` is a strongly
extensional surjection, then `g` is strongly extensional. -/
theorem SetoidFun.isLeftIneqAdjoint_isStronglyExtensional_left
    [Ineq X] [Ineq Y] [IsExtIneq Y] [IsSymmIneq Y]
    {f : SetoidFun X Y} {g : SetoidFun Y X}
    (hadj : g.IsLeftIneqAdjoint f) (hfsurj : f.IsSurjection) (hfse : f.IsStronglyExtensional) :
    g.IsStronglyExtensional := by
  intro y y' hgygy'
  have hfgy'y : f (g y') ≠ᵢ y := IsSymmIneq.symm ((hadj (g y') y).mp hgygy')
  rcases hfsurj y with ⟨x, hx⟩
  have hgy'x : g y' ≠ᵢ x := hfse (IsExtIneq.ext (Setoid.refl _) (Setoid.symm hx) hfgy'y)
  exact IsSymmIneq.symm (IsExtIneq.ext (Setoid.refl y') hx ((hadj x y').mp hgy'x))

/-- If `g ⊣ f`, the inequality on `X` is extensional and symmetric, and `g` is a strongly
extensional surjection, then `f` is strongly extensional. -/
theorem SetoidFun.isLeftIneqAdjoint_isStronglyExtensional_right
    [Ineq X] [IsExtIneq X] [IsSymmIneq X] [Ineq Y]
    {f : SetoidFun X Y} {g : SetoidFun Y X}
    (hadj : g.IsLeftIneqAdjoint f) (hgsurj : g.IsSurjection) (hgse : g.IsStronglyExtensional) :
    f.IsStronglyExtensional := by
  intro x x' hfxfx'
  have hx'gfx : x' ≠ᵢ g (f x) := IsSymmIneq.symm ((hadj x' (f x)).mpr hfxfx')
  rcases hgsurj x' with ⟨y', hy'⟩
  have hy'fx : y' ≠ᵢ f x := hgse (IsExtIneq.ext (Setoid.symm hy') (Setoid.refl _) hx'gfx)
  exact IsSymmIneq.symm (IsExtIneq.ext hy' (Setoid.refl x) ((hadj x y').mpr hy'fx))

/-- One-sided adjointness implication from a left inverse: if `g` is a left inverse of a strongly
extensional `f` and `Y` has an extensional inequality, then `y ≠ᵢ f x → g y ≠ᵢ x`. -/
theorem SetoidFun.isLeftInverse_ineq_imp
    [Ineq X] [Ineq Y] [IsExtIneq Y] {f : SetoidFun X Y} {g : SetoidFun Y X}
    (hfse : f.IsStronglyExtensional) (hinv : g.IsLeftInverse f)
    {x : X} {y : Y} (h : y ≠ᵢ f x) : g y ≠ᵢ x :=
  hfse (IsExtIneq.ext (Setoid.symm (hinv y)) (Setoid.refl (f x)) h)

/-- One-sided adjointness implication from a right inverse: if `g` is a strongly extensional right
inverse of `f` and `X` has an extensional inequality, then `g y ≠ᵢ x → y ≠ᵢ f x`. -/
theorem SetoidFun.isRightInverse_ineq_imp
    [Ineq X] [IsExtIneq X] [Ineq Y] {f : SetoidFun X Y} {g : SetoidFun Y X}
    (hgse : g.IsStronglyExtensional) (hinv : g.IsRightInverse f)
    {x : X} {y : Y} (h : g y ≠ᵢ x) : y ≠ᵢ f x :=
  hgse (IsExtIneq.ext (Setoid.refl (g y)) (Setoid.symm (hinv x)) h)

/-- If `g` is a two-sided inverse of `f` between sets with extensional inequalities and both `f`
and `g` are strongly extensional, then `g ⊣ f`. -/
theorem SetoidFun.isInverse_isLeftIneqAdjoint
    [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y] {f : SetoidFun X Y} {g : SetoidFun Y X}
    (hfse : f.IsStronglyExtensional) (hgse : g.IsStronglyExtensional) (hinv : g.IsInverse f) :
    g.IsLeftIneqAdjoint f :=
  fun _ _ ↦ ⟨SetoidFun.isRightInverse_ineq_imp hgse hinv.2,
    SetoidFun.isLeftInverse_ineq_imp hfse hinv.1⟩

/-- Sharpness counterexample without symmetry: there exist extensional inequalities on `Fin 3` and
maps `f, g : Fin 3 → Fin 3` with `g ⊣ f` such that `f` is a surjective inequality-injection yet `g`
is not an inequality-injection. -/
theorem not_leftIneqAdjoint_preserves_isIneqInj_without_symm :
    ∃ (iX iY : Ineq (Fin 3)) (_ : @IsExtIneq (Fin 3) iX) (_ : @IsExtIneq (Fin 3) iY)
      (f : @SetoidFun (Fin 3) (Fin 3) iX.toSetoid iY.toSetoid)
      (g : @SetoidFun (Fin 3) (Fin 3) iY.toSetoid iX.toSetoid),
      @SetoidFun.IsLeftIneqAdjoint (Fin 3) (Fin 3) iX iY g f ∧
      @SetoidFun.IsSurjection (Fin 3) (Fin 3) iX.toSetoid iY.toSetoid f ∧
      @SetoidFun.IsIneqInj (Fin 3) (Fin 3) iX iY f ∧
      ¬ @SetoidFun.IsIneqInj (Fin 3) (Fin 3) iY iX g := by
  let iX : Ineq (Fin 3) :=
    { r := Eq, iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
      ineq := fun a b ↦ a = 0 ∧ b = 1
      irrefl_of_equiv := by rintro a b rfl ⟨rfl, h⟩; cases h }
  let iY : Ineq (Fin 3) :=
    { r := Eq, iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
      ineq := fun a b ↦ (a = 0 ∨ a = 2) ∧ b = 1
      irrefl_of_equiv := by rintro a b rfl ⟨rfl | rfl, h1⟩ <;> cases h1 }
  let hExtX : @IsExtIneq (Fin 3) iX :=
    @IsExtIneq.mk (Fin 3) iX fun {_ _ _ _} hx hy h ↦ by cases hx; cases hy; exact h
  let hExtY : @IsExtIneq (Fin 3) iY :=
    @IsExtIneq.mk (Fin 3) iY fun {_ _ _ _} hx hy h ↦ by cases hx; cases hy; exact h
  let f : @SetoidFun (Fin 3) (Fin 3) iX.toSetoid iY.toSetoid := ⟨fun x ↦ x, fun h ↦ h⟩
  let gFun : Fin 3 → Fin 3 := fun y ↦ if y = 1 then 2 else 0
  let g : @SetoidFun (Fin 3) (Fin 3) iY.toSetoid iX.toSetoid := ⟨gFun, fun h ↦ congrArg gFun h⟩
  refine ⟨iX, iY, hExtX, hExtY, f, g, ?_, fun y ↦ ⟨y, rfl⟩, fun _ _ h ↦ ⟨Or.inl h.1, h.2⟩, ?_⟩
  · intro x y; change (gFun y = 0 ∧ x = 1) ↔ ((y = 0 ∨ y = 2) ∧ x = 1); fin_cases y <;> simp [gFun]
  · intro hginj; have hcontra : (2 : Fin 3) = 1 :=
      (hginj (show @Ineq.ineq (Fin 3) iY 0 1 from ⟨Or.inl rfl, rfl⟩)).2; cases hcontra

/-- Sharpness counterexample without symmetry: there exist extensional inequalities on `Fin 3` and
maps `f, g : Fin 3 → Fin 3` with `g ⊣ f` such that `f` is a strongly extensional surjection yet `g`
is not strongly extensional. -/
theorem not_leftIneqAdjoint_preserves_isStronglyExtensional_without_symm :
    ∃ (iX iY : Ineq (Fin 3)) (_ : @IsExtIneq (Fin 3) iX) (_ : @IsExtIneq (Fin 3) iY)
      (f : @SetoidFun (Fin 3) (Fin 3) iX.toSetoid iY.toSetoid)
      (g : @SetoidFun (Fin 3) (Fin 3) iY.toSetoid iX.toSetoid),
      @SetoidFun.IsLeftIneqAdjoint (Fin 3) (Fin 3) iX iY g f ∧
      @SetoidFun.IsSurjection (Fin 3) (Fin 3) iX.toSetoid iY.toSetoid f ∧
      @SetoidFun.IsStronglyExtensional (Fin 3) (Fin 3) iX iY f ∧
      ¬ @SetoidFun.IsStronglyExtensional (Fin 3) (Fin 3) iY iX g := by
  let iX : Ineq (Fin 3) :=
    { r := Eq, iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
      ineq := fun a b ↦ a = 0 ∧ b = 1
      irrefl_of_equiv := by rintro a b rfl ⟨rfl, h⟩; cases h }
  let hExtX : @IsExtIneq (Fin 3) iX :=
    @IsExtIneq.mk (Fin 3) iX fun {_ _ _ _} hx hy h ↦ by cases hx; cases hy; exact h
  let f : @SetoidFun (Fin 3) (Fin 3) iX.toSetoid iX.toSetoid := ⟨fun x ↦ x, fun h ↦ h⟩
  let gFun : Fin 3 → Fin 3 := fun y ↦ if y = 0 then 0 else 1
  let g : @SetoidFun (Fin 3) (Fin 3) iX.toSetoid iX.toSetoid := ⟨gFun, fun h ↦ congrArg gFun h⟩
  refine ⟨iX, iX, hExtX, hExtX, f, g, ?_, fun y ↦ ⟨y, rfl⟩, fun _ _ h ↦ h, ?_⟩
  · intro x y; change (gFun y = 0 ∧ x = 1) ↔ (y = 0 ∧ x = 1); fin_cases y <;> simp [gFun]
  · intro hgse; have hcontra : (2 : Fin 3) = 1 :=
      (hgse (show @Ineq.ineq (Fin 3) iX (g 0) (g 2) from ⟨rfl, rfl⟩)).2; cases hcontra

end InversesAndAdjoints

/-! ### BST formulas and strong negation -/

/-- Inductive syntax of formulas in Bishop Set Theory (BST), with primitive equality and inequality
on `ℕ`, propositional connectives, and quantification over arbitrary types `S : Type u`. -/
inductive BSTFormula : Type (u + 1) where
  /-- Primitive equality `s =_ℕ t`. -/
  | natEq (s t : ℕ) : BSTFormula
  /-- Primitive inequality `s ≠_ℕ t`. -/
  | natNe (s t : ℕ) : BSTFormula
  /-- Disjunction `A ∨ B`. -/
  | or (A B : BSTFormula) : BSTFormula
  /-- Conjunction `A ∧ B`. -/
  | and (A B : BSTFormula) : BSTFormula
  /-- Implication `A → B`. -/
  | imp (A B : BSTFormula) : BSTFormula
  /-- Existential quantification `∃ x : S, φ x`. -/
  | existsS {S : Type u} (φ : S → BSTFormula) : BSTFormula
  /-- Universal quantification `∀ x : S, φ x`. -/
  | forallS {S : Type u} (φ : S → BSTFormula) : BSTFormula

namespace BSTFormula

/-- Truth constant `⊤ := (0 ≠_ℕ 1)`. -/
def top : BSTFormula.{u} := natNe 0 1
/-- Falsity constant `⊥ := (0 =_ℕ 1)`. -/
def bot : BSTFormula.{u} := natEq 0 1
/-- Weak negation `¬ A := (A → ⊥)`. -/
def neg (A : BSTFormula.{u}) : BSTFormula.{u} := imp A bot

/-- Strong negation `∼ A` defined recursively by clauses `(SN₁)`–`(SN₆)`. -/
def strongNeg : BSTFormula.{u} → BSTFormula.{u}
  | natEq s t => natNe s t
  | natNe s t => natEq s t
  | or A B => and (strongNeg A) (strongNeg B)
  | and A B => or (strongNeg A) (strongNeg B)
  | imp A B => and A (strongNeg B)
  | existsS φ => forallS fun x ↦ strongNeg (φ x)
  | forallS φ => existsS fun x ↦ strongNeg (φ x)

/-- Double strong negation `∼∼ A := ∼ (∼ A)`. -/
def doubleStrongNeg (A : BSTFormula.{u}) : BSTFormula.{u} := strongNeg (strongNeg A)
/-- Strong implication `A ⟹ B := (A → B) ∧ (∼ B → ∼ A)`. -/
def strongImp (A B : BSTFormula.{u}) : BSTFormula.{u} :=
  and (imp A B) (imp (strongNeg B) (strongNeg A))

/-- Tarski-style interpretation of a `BSTFormula` into `Prop`. -/
def eval : BSTFormula.{u} → Prop
  | natEq s t => s = t
  | natNe s t => s ≠ t
  | or A B => eval A ∨ eval B
  | and A B => eval A ∧ eval B
  | imp A B => eval A → eval B
  | existsS φ => ∃ x, eval (φ x)
  | forallS φ => ∀ x, eval (φ x)

theorem top_def : top.{u} = natNe 0 1 := rfl
theorem bot_def : bot.{u} = natEq 0 1 := rfl
theorem neg_def (A : BSTFormula.{u}) : neg A = imp A bot := rfl
theorem doubleStrongNeg_def (A : BSTFormula.{u}) :
    doubleStrongNeg A = strongNeg (strongNeg A) := rfl
theorem strongImp_def (A B : BSTFormula.{u}) :
    strongImp A B = and (imp A B) (imp (strongNeg B) (strongNeg A)) := rfl

@[simp, grind =] theorem strongNeg_natEq (s t : ℕ) :
    strongNeg (natEq.{u} s t) = natNe s t := rfl
@[simp, grind =] theorem strongNeg_natNe (s t : ℕ) :
    strongNeg (natNe.{u} s t) = natEq s t := rfl
@[simp, grind =] theorem strongNeg_or (A B : BSTFormula.{u}) :
    strongNeg (or A B) = and (strongNeg A) (strongNeg B) := rfl
@[simp, grind =] theorem strongNeg_and (A B : BSTFormula.{u}) :
    strongNeg (and A B) = or (strongNeg A) (strongNeg B) := rfl
@[simp, grind =] theorem strongNeg_imp (A B : BSTFormula.{u}) :
    strongNeg (imp A B) = and A (strongNeg B) := rfl
@[simp, grind =] theorem strongNeg_existsS {S : Type u} (φ : S → BSTFormula.{u}) :
    strongNeg (existsS φ) = forallS fun x ↦ strongNeg (φ x) := rfl
@[simp, grind =] theorem strongNeg_forallS {S : Type u} (φ : S → BSTFormula.{u}) :
    strongNeg (forallS φ) = existsS fun x ↦ strongNeg (φ x) := rfl
@[simp, grind =] theorem strongNeg_top : strongNeg top.{u} = bot.{u} := rfl
@[simp, grind =] theorem strongNeg_bot : strongNeg bot.{u} = top.{u} := rfl

@[simp, grind =] theorem eval_natEq (s t : ℕ) : (natEq.{u} s t).eval ↔ s = t := Iff.rfl
@[simp, grind =] theorem eval_natNe (s t : ℕ) : (natNe.{u} s t).eval ↔ s ≠ t := Iff.rfl
@[simp, grind =] theorem eval_or (A B : BSTFormula.{u}) :
    (or A B).eval ↔ A.eval ∨ B.eval := Iff.rfl
@[simp, grind =] theorem eval_and (A B : BSTFormula.{u}) :
    (and A B).eval ↔ A.eval ∧ B.eval := Iff.rfl
@[simp, grind =] theorem eval_imp (A B : BSTFormula.{u}) :
    (imp A B).eval ↔ (A.eval → B.eval) := Iff.rfl
@[simp, grind =] theorem eval_existsS {S : Type u} (φ : S → BSTFormula.{u}) :
    (existsS φ).eval ↔ ∃ x, (φ x).eval := Iff.rfl
@[simp, grind =] theorem eval_forallS {S : Type u} (φ : S → BSTFormula.{u}) :
    (forallS φ).eval ↔ ∀ x, (φ x).eval := Iff.rfl
@[simp, grind =] theorem eval_top : top.{u}.eval ↔ True := by simp [top]
@[simp, grind =] theorem eval_bot : bot.{u}.eval ↔ False := by simp [bot]
@[simp, grind =] theorem eval_neg (A : BSTFormula.{u}) : A.neg.eval ↔ ¬ A.eval := by simp [neg]

/-- Semantic equivalence of `∼ (¬ A)` and `A`, since `∼ (A → ⊥) = A ∧ ⊤`. -/
@[simp, grind =]
theorem eval_strongNeg_neg_iff (A : BSTFormula.{u}) :
    A.neg.strongNeg.eval ↔ A.eval := by simp [neg]

/-- Semantic characterization of strong implication `A ⟹ B`. -/
@[simp, grind =]
theorem eval_strongImp (A B : BSTFormula.{u}) :
    (strongImp A B).eval ↔ (A.eval → B.eval) ∧ (B.strongNeg.eval → A.strongNeg.eval) := Iff.rfl

/-- Syntactic identity `∼ (¬ A) = A ∧ ⊤`. -/
theorem strongNeg_neg (A : BSTFormula.{u}) : A.neg.strongNeg = and A top := rfl

end BSTFormula

/-! ### Identity/composition closure and categories of sets with an inequality -/

section Closure

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The identity `SetoidFun` is an embedding. -/
theorem SetoidFun.isEmbedding_id (X : Type u) [Setoid X] : (SetoidFun.id X).IsEmbedding :=
  fun _ _ h ↦ h

/-- Composition of embeddings is an embedding. -/
theorem SetoidFun.IsEmbedding.comp [Setoid X] [Setoid Y] [Setoid Z]
    {g : SetoidFun Y Z} {f : SetoidFun X Y} (hg : g.IsEmbedding) (hf : f.IsEmbedding) :
    (g.comp f).IsEmbedding := fun _ _ h ↦ hf (hg h)

/-- The identity `SetoidFun` is a surjection. -/
theorem SetoidFun.isSurjection_id (X : Type u) [Setoid X] : (SetoidFun.id X).IsSurjection :=
  fun x ↦ ⟨x, Setoid.refl x⟩

/-- Composition of surjections is a surjection. -/
theorem SetoidFun.IsSurjection.comp [Setoid X] [Setoid Y] [Setoid Z]
    {g : SetoidFun Y Z} {f : SetoidFun X Y} (hg : g.IsSurjection) (hf : f.IsSurjection) :
    (g.comp f).IsSurjection := fun z ↦
  let ⟨y, hy⟩ := hg z; let ⟨x, hx⟩ := hf y; ⟨x, Setoid.trans (g.map_equiv hx) hy⟩

/-- The identity `SetoidFun` is strongly extensional. -/
theorem SetoidFun.isStronglyExtensional_id (X : Type u) [Ineq X] :
    (SetoidFun.id X).IsStronglyExtensional := fun _ _ h ↦ h

/-- Composition of strongly extensional functions is strongly extensional. -/
theorem SetoidFun.IsStronglyExtensional.comp [Ineq X] [Ineq Y] [Ineq Z]
    {g : SetoidFun Y Z} {f : SetoidFun X Y}
    (hg : g.IsStronglyExtensional) (hf : f.IsStronglyExtensional) :
    (g.comp f).IsStronglyExtensional := fun _ _ h ↦ hf (hg h)

/-- The identity `SetoidFun` is an inequality-injection. -/
theorem SetoidFun.isIneqInj_id (X : Type u) [Ineq X] : (SetoidFun.id X).IsIneqInj := fun _ _ h ↦ h

/-- Composition of inequality-injections is an inequality-injection. -/
theorem SetoidFun.IsIneqInj.comp [Ineq X] [Ineq Y] [Ineq Z]
    {g : SetoidFun Y Z} {f : SetoidFun X Y} (hg : g.IsIneqInj) (hf : f.IsIneqInj) :
    (g.comp f).IsIneqInj := fun _ _ h ↦ hg (hf h)

/-- The identity `SetoidFun` is a strong injection. -/
theorem SetoidFun.isStrongInj_id (X : Type u) [Ineq X] : (SetoidFun.id X).IsStrongInj :=
  ⟨SetoidFun.isIneqInj_id X, SetoidFun.isEmbedding_id X⟩

/-- Composition of strong injections is a strong injection. -/
theorem SetoidFun.IsStrongInj.comp [Ineq X] [Ineq Y] [Ineq Z]
    {g : SetoidFun Y Z} {f : SetoidFun X Y} (hg : g.IsStrongInj) (hf : f.IsStrongInj) :
    (g.comp f).IsStrongInj := ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- The identity `SetoidFun` is its own left inverse. -/
theorem SetoidFun.isLeftInverse_id (X : Type u) [Setoid X] :
    (SetoidFun.id X).IsLeftInverse (SetoidFun.id X) := fun x ↦ Setoid.refl x

/-- Composition of functions with left inverses has a left inverse (`fₗ ∘ gₗ` for `g ∘ f`). -/
theorem SetoidFun.IsLeftInverse.comp [Setoid X] [Setoid Y] [Setoid Z]
    {g : SetoidFun Y Z} {f : SetoidFun X Y} {gl : SetoidFun Z Y} {fl : SetoidFun Y X}
    (hgl : gl.IsLeftInverse g) (hfl : fl.IsLeftInverse f) :
    (fl.comp gl).IsLeftInverse (g.comp f) :=
  fun z ↦ Setoid.trans (g.map_equiv (hfl (gl z))) (hgl z)

/-- The identity `SetoidFun` is its own right inverse. -/
theorem SetoidFun.isRightInverse_id (X : Type u) [Setoid X] :
    (SetoidFun.id X).IsRightInverse (SetoidFun.id X) := fun x ↦ Setoid.refl x

/-- Composition of functions with right inverses has a right inverse (`fᵣ ∘ gᵣ` for `g ∘ f`). -/
theorem SetoidFun.IsRightInverse.comp [Setoid X] [Setoid Y] [Setoid Z]
    {g : SetoidFun Y Z} {f : SetoidFun X Y} {gr : SetoidFun Z Y} {fr : SetoidFun Y X}
    (hgr : gr.IsRightInverse g) (hfr : fr.IsRightInverse f) :
    (fr.comp gr).IsRightInverse (g.comp f) :=
  fun x ↦ Setoid.trans (fr.map_equiv (hgr (f x))) (hfr x)

/-- The identity `SetoidFun` is its own two-sided inverse. -/
theorem SetoidFun.isInverse_id (X : Type u) [Setoid X] :
    (SetoidFun.id X).IsInverse (SetoidFun.id X) :=
  ⟨SetoidFun.isLeftInverse_id X, SetoidFun.isRightInverse_id X⟩

/-- Composition of invertible functions is invertible. -/
theorem SetoidFun.IsInverse.comp [Setoid X] [Setoid Y] [Setoid Z]
    {g : SetoidFun Y Z} {f : SetoidFun X Y} {gi : SetoidFun Z Y} {fi : SetoidFun Y X}
    (hg : gi.IsInverse g) (hf : fi.IsInverse f) :
    (fi.comp gi).IsInverse (g.comp f) := ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- The identity `SetoidFun` is its own left inequality-adjoint. -/
theorem SetoidFun.isLeftIneqAdjoint_id (X : Type u) [Ineq X] :
    (SetoidFun.id X).IsLeftIneqAdjoint (SetoidFun.id X) := fun _ _ ↦ Iff.rfl

/-- Composition of functions with left inequality-adjoints has a left inequality-adjoint: if
`gl ⊣ g` and `fl ⊣ f`, then `fl ∘ gl ⊣ g ∘ f`. -/
theorem SetoidFun.IsLeftIneqAdjoint.comp [Ineq X] [Ineq Y] [Ineq Z]
    {g : SetoidFun Y Z} {f : SetoidFun X Y} {gl : SetoidFun Z Y} {fl : SetoidFun Y X}
    (hgl : gl.IsLeftIneqAdjoint g) (hfl : fl.IsLeftIneqAdjoint f) :
    (fl.comp gl).IsLeftIneqAdjoint (g.comp f) :=
  fun x z ↦ (hfl x (gl z)).trans (hgl (f x) z)

end Closure

/-- Bundled object of the category `(SetIneq, StrExtFun)` of sets with an inequality. -/
structure SetIneqCat : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The inequality structure on the carrier. -/
  [ineq : Ineq carrier]

attribute [scoped instance] SetIneqCat.ineq

/-- Bundled strongly extensional `SetoidFun` between objects of `SetIneqCat`. -/
@[ext]
structure StrExtFun (X Y : SetIneqCat.{u}) where
  /-- The underlying setoid function. -/
  toSetoidFun : SetoidFun X.carrier Y.carrier
  /-- Strong extensionality of the morphism. -/
  isStronglyExtensional : toSetoidFun.IsStronglyExtensional

/-- Pointwise setoid equivalence on `StrExtFun X Y`. -/
instance StrExtFun.instSetoid (X Y : SetIneqCat.{u}) : Setoid (StrExtFun X Y) where
  r f g := f.toSetoidFun ≈ g.toSetoidFun
  iseqv :=
    ⟨fun f ↦ Setoid.refl f.toSetoidFun, fun h ↦ Setoid.symm h, fun h1 h2 ↦ Setoid.trans h1 h2⟩

/-- Quotient of strongly extensional functions by pointwise setoid equivalence. -/
abbrev StrExtHom (X Y : SetIneqCat.{u}) : Type u := Quotient (StrExtFun.instSetoid X Y)

/-- Identity morphism in `SetIneqCat`. -/
def StrExtFun.id (X : SetIneqCat.{u}) : StrExtFun X X :=
  ⟨SetoidFun.id X.carrier, SetoidFun.isStronglyExtensional_id X.carrier⟩

/-- Composition of strongly extensional functions. -/
def StrExtFun.comp {X Y Z : SetIneqCat.{u}} (g : StrExtFun Y Z) (f : StrExtFun X Y) :
    StrExtFun X Z :=
  ⟨g.toSetoidFun.comp f.toSetoidFun, g.isStronglyExtensional.comp f.isStronglyExtensional⟩

/-- The category `(SetIneq, StrExtFun)` of sets with an inequality and strongly extensional
functions modulo pointwise setoid equivalence. -/
instance SetIneqCat.instCategory : CategoryTheory.Category.{u} SetIneqCat.{u} where
  Hom X Y := StrExtHom X Y
  id X := Quotient.mk' (StrExtFun.id X)
  comp f g :=
    Quotient.liftOn₂ f g (fun f' g' ↦ Quotient.mk' (g'.comp f')) fun _ _ _ _ hf hg ↦
      Quotient.sound (SetoidFun.comp_congr hg hf)
  id_comp f :=
    Quotient.inductionOn f fun f' ↦ Quotient.sound fun x ↦ Setoid.refl (f'.toSetoidFun x)
  comp_id f :=
    Quotient.inductionOn f fun f' ↦ Quotient.sound fun x ↦ Setoid.refl (f'.toSetoidFun x)
  assoc f g h :=
    Quotient.inductionOn₃ f g h fun f' g' h' ↦
      Quotient.sound fun x ↦ Setoid.refl (h'.toSetoidFun (g'.toSetoidFun (f'.toSetoidFun x)))

/-- Bundled object of the full subcategory `(SetExtIneq, StrExtFun)` of sets with an extensional
inequality. -/
structure SetExtIneqCat : Type (u + 1) where
  /-- The underlying object in `SetIneqCat`. -/
  toSetIneq : SetIneqCat.{u}
  /-- Proof that the inequality is extensional. -/
  [isExtIneq : IsExtIneq toSetIneq.carrier]

attribute [scoped instance] SetExtIneqCat.isExtIneq

/-- The category `(SetExtIneq, StrExtFun)` of sets with an extensional inequality and strongly
extensional functions modulo pointwise setoid equivalence. -/
instance SetExtIneqCat.instCategory : CategoryTheory.Category.{u} SetExtIneqCat.{u} where
  Hom X Y := StrExtHom X.toSetIneq Y.toSetIneq
  id X := @CategoryTheory.CategoryStruct.id SetIneqCat
    SetIneqCat.instCategory.toCategoryStruct X.toSetIneq
  comp f g := @CategoryTheory.CategoryStruct.comp SetIneqCat
    SetIneqCat.instCategory.toCategoryStruct _ _ _ f g
  id_comp f := @CategoryTheory.Category.id_comp SetIneqCat SetIneqCat.instCategory _ _ f
  comp_id f := @CategoryTheory.Category.comp_id SetIneqCat SetIneqCat.instCategory _ _ f
  assoc f g h := @CategoryTheory.Category.assoc SetIneqCat SetIneqCat.instCategory _ _ _ _ f g h

end Papers.arxiv_2312_17095
