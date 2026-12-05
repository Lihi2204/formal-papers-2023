module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Samsonadze, Dali Zangurashvili,
   "Descent in the dual category of ternary rings", arXiv:2308.04747 (v1),
   https://arxiv.org/abs/2308.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.Category.Ring.Adjunctions
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel

/-!
# Chajda–Halaš Ternary Rings, Equational Variety Presentation, and Reflective Ring Embeddings

This module formalizes under standard Lean axioms the foundational algebraic, model-theoretic,
and categorical theory of ternary (and bi-ternary) rings in the sense of Chajda and Halaš from
Guram Samsonadze and Dali Zangurashvili, *Descent in the dual category of ternary rings*
(`arXiv:2308.04747v1`), together with the first-order equational variety presentation over
`ternLang` and the full reflective subcategory embeddings of unital associative and commutative
rings into `TernRingCat`.

## Main declarations

- `Papers.«arxiv-2308.04747».ChajdaHalasTernaryRing`,
  `Papers.«arxiv-2308.04747».TernaryRing`,
  `Papers.«arxiv-2308.04747».TernaryRing.toChajdaHalasTernaryRing`,
  `Papers.«arxiv-2308.04747».ChajdaHalasTernaryRing.toTernaryRing`:
  Chajda–Halaš ternary rings with unique right solvability, equational bi-ternary rings with
  explicit right-quotient operation `rquot`, their bidirectional equivalence, uniqueness of
  `rquot`, derived `rquot` identities, and Machala's nontriviality criterion `0 ≠ 1`.
- `Papers.«arxiv-2308.04747».TernaryRingHom`,
  `Papers.«arxiv-2308.04747».TernaryRingHom.mkOfTern`,
  `Papers.«arxiv-2308.04747».TernRingCat`:
  bundled ternary ring homomorphisms (including automatic preservation of `rquot` from `0`, `1`,
  and `tern`) and the concrete category `TernRingCat.{u}` with monomorphism characterization.
- `Papers.«arxiv-2308.04747».TernFunc`, `Papers.«arxiv-2308.04747».ternLang`,
  `Papers.«arxiv-2308.04747».TernaryRing.toStructure`,
  `Papers.«arxiv-2308.04747».ternSigmaEquations`,
  `Papers.«arxiv-2308.04747».ternSigmaPrimeEquations`,
  `Papers.«arxiv-2308.04747».ternaryRingVariety`,
  `Papers.«arxiv-2308.04747».ternaryRingHomEquivLangHom`:
  the algebraic first-order signature `(0, 1, t, q)`, equivalence between `TernaryRing` structures
  and models of the 6-identity and 10-identity equational theories, and isomorphism of hom-sets.
- `Papers.«arxiv-2308.04747».TernaryRing.ofRing`,
  `Papers.«arxiv-2308.04747».ringToTernRing`,
  `Papers.«arxiv-2308.04747».commRingToTernRing`,
  `Papers.«arxiv-2308.04747».instReflectiveRingToTernRing`,
  `Papers.«arxiv-2308.04747».instReflectiveCommRingToTernRing`,
  `Papers.«arxiv-2308.04747».mono_commRingToTernRing_iff`,
  `Papers.«arxiv-2308.04747».mono_commRingToTernRing_iff_injective`:
  full reflective embeddings `RingCat.{u} ⥤ TernRingCat.{u}` and
  `CommRingCat.{u} ⥤ TernRingCat.{u}` via quotient enveloping rings over `FreeAlgebra ℤ T` and
  `MvPolynomial T ℤ`, and preservation/reflection of monomorphisms.

## Source correspondence

- Specification file: `main.tex`
- Lines 70–103 (equations (1.1)–(1.7) and Machala's `0 ≠ 1` condition):
  `ChajdaHalasTernaryRing`, `TernaryRing`, `TernaryRing.toChajdaHalasTernaryRing`,
  `ChajdaHalasTernaryRing.toTernaryRing`, `zero_ne_one_of_nontrivial`,
  `nontrivial_iff_zero_ne_one`, `TernFunc`, `ternLang`, `ternSigmaEquations`,
  `ternaryRingVariety`.
- Lines 93–95, 115, 275 (associative and commutative rings as full reflective subcategories):
  `TernaryRing.ofRing`, `TernRingCat.ofRing`, `ringToTernRing`, `commRingToTernRing`,
  `instReflectiveRingToTernRing`, `instReflectiveCommRingToTernRing`,
  `mono_commRingToTernRing_iff`, `mono_commRingToTernRing_iff_injective`.
- Line 136 (condition `(**)` on nullary operations in nontrivial algebras):
  `constantMap_injective_of_nontrivial`.
- Lines 203–216 (equations (3.1)–(3.4) and extended equational presentation `Σ'`):
  `zero_rquot`, `rquot_zero`, `one_rquot_self`, `rquot_one_self`, `ternSigmaPrimeEquations`,
  `ternaryRingVariety_eq_models_sigmaPrime`.
-/

@[expose] public section

namespace Papers.arxiv_2308_04747

open CategoryTheory FirstOrder FirstOrder.Language

universe u v

/-! ### Section 1: Chajda–Halaš Ternary Rings, Bi-Ternary Presentation, and `TernRingCat` -/

/-- A ternary ring in the sense of Chajda and Halaš: a carrier `R` equipped with constants `0` and
`1` and a ternary operation `tern` satisfying left/second-argument zero absorption, left/right unit
identities at zero third argument, and unique solvability in the third argument. -/
class ChajdaHalasTernaryRing (R : Type u) extends Zero R, One R where
  /-- Primary ternary operation `t(a, b, c)`. -/
  tern : R → R → R → R
  /-- Zero in the first argument projects onto the third argument: `t(0, x, y) = y`. -/
  zero_tern : ∀ x y : R, tern 0 x y = y
  /-- Zero in the second argument projects onto the third argument: `t(x, 0, y) = y`. -/
  tern_zero : ∀ x y : R, tern x 0 y = y
  /-- Left unit identity at zero third argument: `t(1, x, 0) = x`. -/
  one_tern_zero : ∀ x : R, tern 1 x 0 = x
  /-- Right unit identity at zero third argument: `t(x, 1, 0) = x`. -/
  tern_one_zero : ∀ x : R, tern x 1 0 = x
  /-- Unique solvability of `t(a, b, x) = c` in the third coordinate. -/
  existsUnique_tern_eq : ∀ a b c : R, ∃! x : R, tern a b x = c

/-- In any nontrivial Chajda–Halaš ternary ring, the constants `0` and `1` are distinct. -/
theorem ChajdaHalasTernaryRing.zero_ne_one_of_nontrivial {R : Type u} [ChajdaHalasTernaryRing R]
    [Nontrivial R] : (0 : R) ≠ 1 := by
  intro h01
  obtain ⟨x, y, hxy⟩ := exists_pair_ne R
  have hx : ∀ z : R, z = 0 := fun z ↦ by
    calc
      z = ChajdaHalasTernaryRing.tern 1 z 0 := (ChajdaHalasTernaryRing.one_tern_zero z).symm
      _ = ChajdaHalasTernaryRing.tern 0 z 0 := by rw [← h01]
      _ = 0 := ChajdaHalasTernaryRing.zero_tern z 0
  exact hxy ((hx x).trans (hx y).symm)

/-- Machala's nontriviality characterization for Chajda–Halaš ternary rings: `R` is nontrivial if
and only if `(0 : R) ≠ 1`. -/
theorem ChajdaHalasTernaryRing.nontrivial_iff_zero_ne_one {R : Type u} [ChajdaHalasTernaryRing R] :
    Nontrivial R ↔ (0 : R) ≠ 1 :=
  ⟨fun _ ↦ ChajdaHalasTernaryRing.zero_ne_one_of_nontrivial, fun h ↦ ⟨⟨0, 1, h⟩⟩⟩

/-- Equational (bi-ternary) presentation of a Chajda–Halaš ternary ring: a carrier `R` equipped
with constants `0` and `1`, a primary ternary operation `tern`, and a right-quotient ternary
operation `rquot` mutually inverse to `tern` in the third argument. -/
class TernaryRing (R : Type u) extends Zero R, One R where
  /-- Primary ternary operation `t(a, b, c)`. -/
  tern : R → R → R → R
  /-- Right-quotient ternary operation `q(a, b, c)` solving `t(a, b, x) = c`. -/
  rquot : R → R → R → R
  /-- Zero in the first argument of `tern`: `t(0, x, y) = y`. -/
  zero_tern : ∀ x y : R, tern 0 x y = y
  /-- Zero in the second argument of `tern`: `t(x, 0, y) = y`. -/
  tern_zero : ∀ x y : R, tern x 0 y = y
  /-- Left unit law for `tern` at zero third argument: `t(1, x, 0) = x`. -/
  one_tern_zero : ∀ x : R, tern 1 x 0 = x
  /-- Right unit law for `tern` at zero third argument: `t(x, 1, 0) = x`. -/
  tern_one_zero : ∀ x : R, tern x 1 0 = x
  /-- Left cancellation of `tern` by `rquot`: `q(x, y, t(x, y, z)) = z`. -/
  rquot_tern : ∀ x y z : R, rquot x y (tern x y z) = z
  /-- Right cancellation of `rquot` by `tern`: `t(x, y, q(x, y, z)) = z`. -/
  tern_rquot : ∀ x y z : R, tern x y (rquot x y z) = z

attribute [simp, grind =] TernaryRing.zero_tern TernaryRing.tern_zero TernaryRing.one_tern_zero
  TernaryRing.tern_one_zero TernaryRing.rquot_tern TernaryRing.tern_rquot

section TernaryRingIdentities
variable {R : Type u} [TernaryRing R]

/-- `TernaryRing.tern a b x = c` holds if and only if `x = TernaryRing.rquot a b c`. -/
theorem tern_eq_iff_eq_rquot {a b x c : R} :
    TernaryRing.tern a b x = c ↔ x = TernaryRing.rquot a b c :=
  ⟨fun h ↦ by rw [← h, TernaryRing.rquot_tern], fun h ↦ by rw [h, TernaryRing.tern_rquot]⟩
/-- `TernaryRing.rquot a b c = x` holds if and only if `TernaryRing.tern a b x = c`. -/
theorem rquot_eq_iff_tern_eq {a b c x : R} :
    TernaryRing.rquot a b c = x ↔ TernaryRing.tern a b x = c :=
  ⟨fun h ↦ by rw [← h, TernaryRing.tern_rquot], fun h ↦ by rw [← h, TernaryRing.rquot_tern]⟩
/-- For fixed `a, b : R`, `TernaryRing.tern a b` is injective in its third argument. -/
theorem tern_right_injective (a b : R) : Function.Injective (TernaryRing.tern a b) :=
  fun x _ h ↦ by rw [← TernaryRing.rquot_tern a b x, h, TernaryRing.rquot_tern]
/-- For fixed `a, b : R`, `TernaryRing.rquot a b` is injective in its third argument. -/
theorem rquot_right_injective (a b : R) : Function.Injective (TernaryRing.rquot a b) :=
  fun x _ h ↦ by rw [← TernaryRing.tern_rquot a b x, h, TernaryRing.tern_rquot]
/-- Uniqueness of the right-quotient operation: any ternary operation `q'` satisfying
`tern x y (q' x y z) = z` coincides with `TernaryRing.rquot`. -/
theorem rquot_unique {q' : R → R → R → R}
    (hq' : ∀ x y z : R, TernaryRing.tern x y (q' x y z) = z) : q' = TernaryRing.rquot :=
  funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ tern_eq_iff_eq_rquot.mp (hq' _ _ _)

/-- Derived right-quotient identity with `0` in the first argument: `q(0, x, y) = y`. -/
@[simp, grind =] theorem zero_rquot (x y : R) : TernaryRing.rquot (0 : R) x y = y := by
  calc TernaryRing.rquot (0 : R) x y = TernaryRing.rquot 0 x (TernaryRing.tern 0 x y) := by
        rw [TernaryRing.zero_tern]
    _ = y := TernaryRing.rquot_tern 0 x y
/-- Derived right-quotient identity with `0` in the second argument: `q(x, 0, y) = y`. -/
@[simp, grind =] theorem rquot_zero (x y : R) : TernaryRing.rquot x (0 : R) y = y := by
  calc TernaryRing.rquot x (0 : R) y = TernaryRing.rquot x 0 (TernaryRing.tern x 0 y) := by
        rw [TernaryRing.tern_zero]
    _ = y := TernaryRing.rquot_tern x 0 y
/-- Derived right-quotient cancellation with `1` in the first argument: `q(1, x, x) = 0`. -/
@[simp, grind =] theorem one_rquot_self (x : R) : TernaryRing.rquot (1 : R) x x = 0 := by
  calc TernaryRing.rquot (1 : R) x x = TernaryRing.rquot 1 x (TernaryRing.tern 1 x 0) := by
        rw [TernaryRing.one_tern_zero]
    _ = 0 := TernaryRing.rquot_tern 1 x 0
/-- Derived right-quotient cancellation with `1` in the second argument: `q(x, 1, x) = 0`. -/
@[simp, grind =] theorem rquot_one_self (x : R) : TernaryRing.rquot x (1 : R) x = 0 := by
  calc TernaryRing.rquot x (1 : R) x = TernaryRing.rquot x 1 (TernaryRing.tern x 1 0) := by
        rw [TernaryRing.tern_one_zero]
    _ = 0 := TernaryRing.rquot_tern x 1 0

end TernaryRingIdentities

/-- Every equational `TernaryRing` induces a `ChajdaHalasTernaryRing` structure with the same
constants and primary ternary operation. -/
@[instance_reducible]
def TernaryRing.toChajdaHalasTernaryRing (R : Type u) [TernaryRing R] :
    ChajdaHalasTernaryRing R where
  zero := 0
  one := 1
  tern := TernaryRing.tern
  zero_tern := by exact TernaryRing.zero_tern
  tern_zero := by exact TernaryRing.tern_zero
  one_tern_zero := by exact TernaryRing.one_tern_zero
  tern_one_zero := by exact TernaryRing.tern_one_zero
  existsUnique_tern_eq a b c := by
    exact ⟨TernaryRing.rquot a b c, TernaryRing.tern_rquot a b c,
      fun _ hx ↦ tern_eq_iff_eq_rquot.mp hx⟩

/-- Every `ChajdaHalasTernaryRing` carries a unique equational `TernaryRing` structure whose
`rquot a b c` is the unique witness solving `tern a b x = c`. -/
@[instance_reducible]
noncomputable def ChajdaHalasTernaryRing.toTernaryRing (R : Type u) [ChajdaHalasTernaryRing R] :
    TernaryRing R where
  zero := 0
  one := 1
  tern := ChajdaHalasTernaryRing.tern
  rquot a b c := (ChajdaHalasTernaryRing.existsUnique_tern_eq a b c).choose
  zero_tern := by exact ChajdaHalasTernaryRing.zero_tern
  tern_zero := by exact ChajdaHalasTernaryRing.tern_zero
  one_tern_zero := by exact ChajdaHalasTernaryRing.one_tern_zero
  tern_one_zero := by exact ChajdaHalasTernaryRing.tern_one_zero
  rquot_tern x y z := by
    exact (ChajdaHalasTernaryRing.existsUnique_tern_eq x y
      (ChajdaHalasTernaryRing.tern x y z)).unique
      (ChajdaHalasTernaryRing.existsUnique_tern_eq x y
        (ChajdaHalasTernaryRing.tern x y z)).choose_spec.1 rfl
  tern_rquot x y z := by exact (ChajdaHalasTernaryRing.existsUnique_tern_eq x y z).choose_spec.1

/-- In any nontrivial `TernaryRing`, the constants `0` and `1` are distinct. -/
theorem zero_ne_one_of_nontrivial {R : Type u} [TernaryRing R] [Nontrivial R] : (0 : R) ≠ 1 :=
  @ChajdaHalasTernaryRing.zero_ne_one_of_nontrivial R
    (TernaryRing.toChajdaHalasTernaryRing R) ‹Nontrivial R›
/-- A `TernaryRing` is nontrivial if and only if `(0 : R) ≠ 1`. -/
theorem nontrivial_iff_zero_ne_one {R : Type u} [TernaryRing R] : Nontrivial R ↔ (0 : R) ≠ 1 :=
  ⟨fun _ ↦ zero_ne_one_of_nontrivial, fun h ↦ ⟨⟨0, 1, h⟩⟩⟩
/-- A `TernaryRing` is a subsingleton if and only if `(0 : R) = 1`. -/
theorem subsingleton_iff_zero_eq_one {R : Type u} [TernaryRing R] :
    Subsingleton R ↔ (0 : R) = 1 := by
  rw [← not_nontrivial_iff_subsingleton, nontrivial_iff_zero_ne_one, not_not]

/-- Two `TernaryRing` structures on `R` with the same `0`, `1`, and `tern` are equal, since `rquot`
is uniquely determined by `tern`. -/
theorem TernaryRing.ext {R : Type u} {t₁ t₂ : TernaryRing R}
    (h0 : @Zero.zero R t₁.toZero = @Zero.zero R t₂.toZero)
    (h1 : @One.one R t₁.toOne = @One.one R t₂.toOne)
    (ht : t₁.tern = t₂.tern) : t₁ = t₂ := by
  have hrq : t₁.rquot = t₂.rquot := by
    funext x y z
    calc t₁.rquot x y z = t₁.rquot x y (t₂.tern x y (t₂.rquot x y z)) := by
          rw [@TernaryRing.tern_rquot R t₂]
      _ = t₁.rquot x y (t₁.tern x y (t₂.rquot x y z)) := by rw [ht]
      _ = t₂.rquot x y z := @TernaryRing.rquot_tern R t₁ x y (t₂.rquot x y z)
  cases t₁; cases t₂
  cases ‹Zero R›; cases ‹Zero R›; cases ‹One R›; cases ‹One R›
  dsimp at h0 h1 ht hrq
  subst h0 h1 ht hrq
  rfl

/-- Round-trip identity from `TernaryRing` to `ChajdaHalasTernaryRing` and back. -/
@[simp] theorem TernaryRing.toTernaryRing_toChajdaHalasTernaryRing (R : Type u)
    [inst : TernaryRing R] :
    @ChajdaHalasTernaryRing.toTernaryRing R (TernaryRing.toChajdaHalasTernaryRing R) = inst :=
  TernaryRing.ext rfl rfl rfl
/-- Round-trip identity from `ChajdaHalasTernaryRing` to `TernaryRing` and back. -/
@[simp] theorem ChajdaHalasTernaryRing.toChajdaHalasTernaryRing_toTernaryRing (R : Type u)
    [inst : ChajdaHalasTernaryRing R] :
    @TernaryRing.toChajdaHalasTernaryRing R (ChajdaHalasTernaryRing.toTernaryRing R) = inst := by
  cases inst; cases ‹Zero R›; cases ‹One R›; rfl

/-- Canonical trivial `TernaryRing` structure on `PUnit`. -/
instance instTernaryRingPUnit : TernaryRing PUnit.{u + 1} where
  zero := PUnit.unit
  one := PUnit.unit
  tern _ _ _ := PUnit.unit
  rquot _ _ _ := PUnit.unit
  zero_tern _ _ := by rfl
  tern_zero _ _ := by rfl
  one_tern_zero _ := by rfl
  tern_one_zero _ := by rfl
  rquot_tern _ _ _ := by rfl
  tern_rquot _ _ _ := by rfl

/-- Bundled homomorphism of bi-ternary rings preserving `0`, `1`, `tern`, and `rquot`. -/
@[ext]
structure TernaryRingHom (R : Type*) (S : Type*) [TernaryRing R] [TernaryRing S] where
  /-- Underlying function of a ternary ring homomorphism. -/
  toFun : R → S
  /-- Preservation of the zero constant. -/
  map_zero' : toFun 0 = 0
  /-- Preservation of the unit constant. -/
  map_one' : toFun 1 = 1
  /-- Preservation of the primary ternary operation `tern`. -/
  map_tern' : ∀ a b c : R,
    toFun (TernaryRing.tern a b c) = TernaryRing.tern (toFun a) (toFun b) (toFun c)
  /-- Preservation of the right-quotient operation `rquot`. -/
  map_rquot' : ∀ a b c : R,
    toFun (TernaryRing.rquot a b c) = TernaryRing.rquot (toFun a) (toFun b) (toFun c)

namespace TernaryRingHom

/-- Identity homomorphism of a ternary ring. -/
protected def id (R : Type*) [TernaryRing R] : TernaryRingHom R R :=
  ⟨_root_.id, by rfl, by rfl, fun _ _ _ ↦ by rfl, fun _ _ _ ↦ by rfl⟩

variable {R S T W : Type*} [TernaryRing R] [TernaryRing S] [TernaryRing T] [TernaryRing W]

/-- Function-like coercion for bundled ternary ring homomorphisms. -/
instance instFunLike : FunLike (TernaryRingHom R S) R S where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- `TernaryRingHom` preserves `0`. -/
@[simp, grind =] theorem map_zero (f : TernaryRingHom R S) : f 0 = 0 := f.map_zero'
/-- `TernaryRingHom` preserves `1`. -/
@[simp, grind =] theorem map_one (f : TernaryRingHom R S) : f 1 = 1 := f.map_one'
/-- `TernaryRingHom` preserves `TernaryRing.tern`. -/
@[simp, grind =] theorem map_tern (f : TernaryRingHom R S) (a b c : R) :
    f (TernaryRing.tern a b c) = TernaryRing.tern (f a) (f b) (f c) := f.map_tern' a b c
/-- `TernaryRingHom` preserves `TernaryRing.rquot`. -/
@[simp, grind =] theorem map_rquot (f : TernaryRingHom R S) (a b c : R) :
    f (TernaryRing.rquot a b c) = TernaryRing.rquot (f a) (f b) (f c) := f.map_rquot' a b c

/-- Constructor building a `TernaryRingHom` from preservation of `0`, `1`, and `tern` alone,
deriving preservation of `rquot` from the mutual cancellation identities. -/
def mkOfTern (f : R → S) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (ht : ∀ a b c : R, f (TernaryRing.tern a b c) = TernaryRing.tern (f a) (f b) (f c)) :
    TernaryRingHom R S where
  toFun := f
  map_zero' := by exact h0
  map_one' := by exact h1
  map_tern' := by exact ht
  map_rquot' a b c := by
    rw [← TernaryRing.rquot_tern (f a) (f b) (f (TernaryRing.rquot a b c)), ← ht,
      TernaryRing.tern_rquot]

/-- Evaluation of `TernaryRingHom.mkOfTern`. -/
@[simp, grind =] theorem mkOfTern_apply (f : R → S) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (ht : ∀ a b c : R, f (TernaryRing.tern a b c) = TernaryRing.tern (f a) (f b) (f c)) (x : R) :
    mkOfTern f h0 h1 ht x = f x := rfl
/-- Applying `TernaryRingHom.id` returns its input. -/
@[simp, grind =] theorem id_apply (x : R) : TernaryRingHom.id R x = x := rfl
/-- Composition of ternary ring homomorphisms. -/
def comp (g : TernaryRingHom S T) (f : TernaryRingHom R S) : TernaryRingHom R T :=
  ⟨g ∘ f, by simp, by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
/-- Applying `TernaryRingHom.comp` evaluates `g (f x)`. -/
@[simp, grind =] theorem comp_apply (g : TernaryRingHom S T) (f : TernaryRingHom R S) (x : R) :
    g.comp f x = g (f x) := rfl
/-- Right identity law for `TernaryRingHom.comp`. -/
@[simp] theorem comp_id (f : TernaryRingHom R S) : f.comp (TernaryRingHom.id R) = f := rfl
/-- Left identity law for `TernaryRingHom.comp`. -/
@[simp] theorem id_comp (f : TernaryRingHom R S) : (TernaryRingHom.id S).comp f = f := rfl
/-- Associativity of `TernaryRingHom.comp`. -/
theorem comp_assoc (h : TernaryRingHom T W) (g : TernaryRingHom S T) (f : TernaryRingHom R S) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end TernaryRingHom

/-- Bundled category of Chajda–Halaš ternary rings in universe `u`. -/
structure TernRingCat : Type (u + 1) where
  /-- Bundle a carrier equipped with `TernaryRing` as an object of `TernRingCat`. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  [str : TernaryRing carrier]

/-- `TernaryRing` instance on the carrier of an object of `TernRingCat`. -/
instance TernRingCat.instTernaryRing (R : TernRingCat.{u}) : TernaryRing R.carrier := R.str

namespace TernRingCat

/-- Coercion of an object of `TernRingCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort TernRingCat.{u} (Type u) := ⟨TernRingCat.carrier⟩
attribute [coe] TernRingCat.carrier

/-- Carrier of `TernRingCat.of R` is definitionally `R`. -/
@[simp] theorem coe_of (R : Type u) [TernaryRing R] : (of R : Type u) = R := rfl
/-- Rebundling the carrier of `R : TernRingCat` recovers `R`. -/
@[simp] theorem of_carrier (R : TernRingCat.{u}) : of R = R := rfl

/-- Bundled morphisms in `TernRingCat`. -/
@[ext]
structure Hom (R S : TernRingCat.{u}) where
  /-- Underlying `TernaryRingHom`. -/
  hom' : TernaryRingHom R S

/-- Category structure on `TernRingCat`. -/
instance instCategory : Category TernRingCat.{u} where
  Hom R S := Hom R S
  id R := ⟨TernaryRingHom.id R⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `TernRingCat`. -/
instance instConcreteCategory :
    ConcreteCategory.{u} TernRingCat.{u} (fun R S ↦ TernaryRingHom R S) where
  hom := Hom.hom'
  ofHom := Hom.mk
  hom_ofHom _ := by rfl
  ofHom_hom _ := by rfl
  id_apply _ := by rfl
  comp_apply _ _ _ := by rfl

/-- Extract the underlying `TernaryRingHom` from a morphism in `TernRingCat`. -/
abbrev Hom.hom {R S : TernRingCat.{u}} (f : R ⟶ S) : TernaryRingHom R S :=
  ConcreteCategory.hom (C := TernRingCat.{u}) f
/-- Package a `TernaryRingHom` as a morphism in `TernRingCat`. -/
abbrev ofHom {R S : Type u} [TernaryRing R] [TernaryRing S] (f : TernaryRingHom R S) :
    of R ⟶ of S := ConcreteCategory.ofHom (C := TernRingCat.{u}) f
/-- Extensionality for morphisms in `TernRingCat` via their underlying `TernaryRingHom`. -/
@[ext] theorem hom_ext {R S : TernRingCat.{u}} {f g : R ⟶ S} (h : f.hom = g.hom) : f = g :=
  Hom.ext h
/-- Underlying `TernaryRingHom` of the identity morphism in `TernRingCat`. -/
@[simp] theorem hom_id {R : TernRingCat.{u}} : (𝟙 R : R ⟶ R).hom = TernaryRingHom.id R := rfl
/-- Underlying `TernaryRingHom` of a composition in `TernRingCat`. -/
@[simp] theorem hom_comp {R S T : TernRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
/-- Underlying `TernaryRingHom` of `TernRingCat.ofHom f` is `f`. -/
@[simp] theorem hom_ofHom {R S : Type u} [TernaryRing R] [TernaryRing S]
    (f : TernaryRingHom R S) : (ofHom f).hom = f := rfl
/-- Rebundling `f.hom` via `ofHom` recovers `f`. -/
@[simp] theorem ofHom_hom {R S : TernRingCat.{u}} (f : R ⟶ S) : ofHom f.hom = f := rfl
/-- `ofHom` maps `TernaryRingHom.id` to the categorical identity. -/
@[simp] theorem ofHom_id (R : Type u) [TernaryRing R] :
    ofHom (TernaryRingHom.id R) = 𝟙 (of R) := rfl
/-- `ofHom` reverses composition order into categorical composition. -/
@[simp] theorem ofHom_comp {R S T : Type u} [TernaryRing R] [TernaryRing S] [TernaryRing T]
    (f : TernaryRingHom R S) (g : TernaryRingHom S T) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl
/-- Pointwise evaluation of `TernRingCat.ofHom`. -/
@[simp, grind =] theorem ofHom_apply {R S : Type u} [TernaryRing R] [TernaryRing S]
    (f : TernaryRingHom R S) (x : R) : ofHom f x = f x := rfl
/-- Inhabited instance on `TernRingCat` witnessed by `PUnit`. -/
instance instInhabited : Inhabited TernRingCat.{u} := ⟨of PUnit.{u + 1}⟩

end TernRingCat

/-! ### Section 2: First-Order Algebraic Signature `ternLang` and Variety Presentation -/

/-- Function symbols of the bi-ternary ring signature: two nullary symbols `zero`, `one` and two
ternary symbols `tern`, `rquot`. -/
inductive TernFunc : ℕ → Type
  /-- Nullary symbol representing `0`. -/ | zero : TernFunc 0
  /-- Nullary symbol representing `1`. -/ | one : TernFunc 0
  /-- Ternary symbol representing `t`. -/ | tern : TernFunc 3
  /-- Ternary symbol representing `q`. -/ | rquot : TernFunc 3
  deriving DecidableEq

/-- Explicit equivalence between nullary function symbols `TernFunc 0` and `Bool`. -/
def TernFunc.arityZeroEquivBool : TernFunc 0 ≃ Bool where
  toFun | .zero => false | .one => true
  invFun | false => .zero | true => .one
  left_inv f := by cases f <;> rfl
  right_inv b := by cases b <;> rfl
/-- Explicit equivalence between ternary function symbols `TernFunc 3` and `Bool`. -/
def TernFunc.arityThreeEquivBool : TernFunc 3 ≃ Bool where
  toFun | .tern => false | .rquot => true
  invFun | false => .tern | true => .rquot
  left_inv f := by cases f <;> rfl
  right_inv b := by cases b <;> rfl

/-- Finite enumeration of the two nullary symbols of `TernFunc`. -/
instance instFintypeTernFuncZero : Fintype (TernFunc 0) :=
  Fintype.ofEquiv Bool TernFunc.arityZeroEquivBool.symm
/-- Finite enumeration of the two ternary symbols of `TernFunc`. -/
instance instFintypeTernFuncThree : Fintype (TernFunc 3) :=
  Fintype.ofEquiv Bool TernFunc.arityThreeEquivBool.symm

/-- First-order algebraic language `ternLang` of bi-ternary rings with function symbols `TernFunc`
and no relation symbols. -/
def ternLang : FirstOrder.Language.{0, 0} where
  Functions := TernFunc
  Relations _ := Empty

/-- `ternLang` is purely algebraic (every relation symbol type is empty). -/
instance instIsAlgebraicTernLang : ternLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)
/-- Decidable equality on `ternLang.Functions n` for every arity `n`. -/
instance instDecidableEqTernLangFunctions (n : ℕ) : DecidableEq (ternLang.Functions n) :=
  inferInstanceAs (DecidableEq (TernFunc n))
/-- Finite enumeration of `ternLang.Constants`. -/
instance instFintypeTernLangConstants : Fintype ternLang.Constants :=
  inferInstanceAs (Fintype (TernFunc 0))
/-- Zero constant symbol in `ternLang.Constants`. -/
instance instZeroTernLangConstants : Zero ternLang.Constants := ⟨TernFunc.zero⟩
/-- Unit constant symbol in `ternLang.Constants`. -/
instance instOneTernLangConstants : One ternLang.Constants := ⟨TernFunc.one⟩
/-- The nullary constant symbols `0` and `1` in `ternLang.Constants` are distinct. -/
theorem ternLang_zero_ne_one : (0 : ternLang.Constants) ≠ (1 : ternLang.Constants) :=
  fun h ↦ by cases h

/-- Canonical `ternLang.Structure` on any `[TernaryRing R]`. -/
instance TernaryRing.toStructure (R : Type u) [TernaryRing R] : ternLang.Structure R where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .tern, v => TernaryRing.tern (v 0) (v 1) (v 2)
    | .rquot, v => TernaryRing.rquot (v 0) (v 1) (v 2)
  RelMap r _ := r.elim

/-- Interpretation of `TernFunc.zero` in `[TernaryRing R]` is `0`. -/
@[simp, grind =] theorem funMap_zero {R : Type u} [TernaryRing R] (v : Fin 0 → R) :
    Language.Structure.funMap (L := ternLang) TernFunc.zero v = 0 := rfl
/-- Interpretation of `TernFunc.one` in `[TernaryRing R]` is `1`. -/
@[simp, grind =] theorem funMap_one {R : Type u} [TernaryRing R] (v : Fin 0 → R) :
    Language.Structure.funMap (L := ternLang) TernFunc.one v = 1 := rfl
/-- Interpretation of `TernFunc.tern` in `[TernaryRing R]` applies `TernaryRing.tern`. -/
@[simp, grind =] theorem funMap_tern {R : Type u} [TernaryRing R] (v : Fin 3 → R) :
    Language.Structure.funMap (L := ternLang) TernFunc.tern v =
      TernaryRing.tern (v 0) (v 1) (v 2) := rfl
/-- Interpretation of `TernFunc.rquot` in `[TernaryRing R]` applies `TernaryRing.rquot`. -/
@[simp, grind =] theorem funMap_rquot {R : Type u} [TernaryRing R] (v : Fin 3 → R) :
    Language.Structure.funMap (L := ternLang) TernFunc.rquot v =
      TernaryRing.rquot (v 0) (v 1) (v 2) := rfl

/-- In any nontrivial ternary ring `R`, the constant interpretation `ternLang.Constants → R`
is injective. -/
theorem constantMap_injective_of_nontrivial (R : Type u) [TernaryRing R] [Nontrivial R] :
    Function.Injective (fun c : ternLang.Constants ↦ (c : R)) := by
  intro c₁ c₂ h
  cases c₁ <;> cases c₂
  · rfl
  · exact False.elim (zero_ne_one_of_nontrivial h)
  · exact False.elim (zero_ne_one_of_nontrivial h.symm)
  · rfl

/-- Syntactic constant term `0` in `ternLang.Term α`. -/
def ternZeroTerm {α : Type*} : ternLang.Term α := Term.func TernFunc.zero Fin.elim0
/-- Definitional unfolding of `ternZeroTerm`. -/
theorem ternZeroTerm_def {α : Type*} :
    (ternZeroTerm : ternLang.Term α) = Term.func TernFunc.zero Fin.elim0 := rfl
/-- Syntactic constant term `1` in `ternLang.Term α`. -/
def ternOneTerm {α : Type*} : ternLang.Term α := Term.func TernFunc.one Fin.elim0
/-- Definitional unfolding of `ternOneTerm`. -/
theorem ternOneTerm_def {α : Type*} :
    (ternOneTerm : ternLang.Term α) = Term.func TernFunc.one Fin.elim0 := rfl
/-- Syntactic ternary term `t(t₁, t₂, t₃)` in `ternLang.Term α`. -/
def ternOpTerm {α : Type*} (t₁ t₂ t₃ : ternLang.Term α) : ternLang.Term α :=
  Term.func TernFunc.tern ![t₁, t₂, t₃]
/-- Definitional unfolding of `ternOpTerm`. -/
theorem ternOpTerm_def {α : Type*} (t₁ t₂ t₃ : ternLang.Term α) :
    ternOpTerm t₁ t₂ t₃ = Term.func TernFunc.tern ![t₁, t₂, t₃] := rfl
/-- Syntactic right-quotient term `q(t₁, t₂, t₃)` in `ternLang.Term α`. -/
def rquotOpTerm {α : Type*} (t₁ t₂ t₃ : ternLang.Term α) : ternLang.Term α :=
  Term.func TernFunc.rquot ![t₁, t₂, t₃]
/-- Definitional unfolding of `rquotOpTerm`. -/
theorem rquotOpTerm_def {α : Type*} (t₁ t₂ t₃ : ternLang.Term α) :
    rquotOpTerm t₁ t₂ t₃ = Term.func TernFunc.rquot ![t₁, t₂, t₃] := rfl

/-- Realizing `ternZeroTerm` in `[TernaryRing R]` evaluates to `0`. -/
@[simp, grind =] theorem realize_ternZeroTerm {R : Type u} [TernaryRing R] {α : Type*}
    (v : α → R) : (ternZeroTerm : ternLang.Term α).realize v = 0 := rfl
/-- Realizing `ternOneTerm` in `[TernaryRing R]` evaluates to `1`. -/
@[simp, grind =] theorem realize_ternOneTerm {R : Type u} [TernaryRing R] {α : Type*}
    (v : α → R) : (ternOneTerm : ternLang.Term α).realize v = 1 := rfl
/-- Realizing `ternOpTerm t₁ t₂ t₃` in `[TernaryRing R]` applies `TernaryRing.tern`. -/
@[simp, grind =] theorem realize_ternOpTerm {R : Type u} [TernaryRing R] {α : Type*}
    (t₁ t₂ t₃ : ternLang.Term α) (v : α → R) :
    (ternOpTerm t₁ t₂ t₃).realize v =
      TernaryRing.tern (t₁.realize v) (t₂.realize v) (t₃.realize v) := rfl
/-- Realizing `rquotOpTerm t₁ t₂ t₃` in `[TernaryRing R]` applies `TernaryRing.rquot`. -/
@[simp, grind =] theorem realize_rquotOpTerm {R : Type u} [TernaryRing R] {α : Type*}
    (t₁ t₂ t₃ : ternLang.Term α) (v : α → R) :
    (rquotOpTerm t₁ t₂ t₃).realize v =
      TernaryRing.rquot (t₁.realize v) (t₂.realize v) (t₃.realize v) := rfl

/-- Enumeration of the six defining equational axioms of bi-ternary rings over `ternLang`. -/
inductive TernSigmaAxiom : Type
  /-- Identity `t(0, x₀, x₁) = x₁`. -/ | zeroTern
  /-- Identity `t(x₀, 0, x₁) = x₁`. -/ | ternZero
  /-- Identity `t(1, x₀, 0) = x₀`. -/ | oneTernZero
  /-- Identity `t(x₀, 1, 0) = x₀`. -/ | ternOneZero
  /-- Identity `q(x₀, x₁, t(x₀, x₁, x₂)) = x₂`. -/ | rquotTern
  /-- Identity `t(x₀, x₁, q(x₀, x₁, x₂)) = x₂`. -/ | ternRquot
  deriving DecidableEq

/-- Finitary `ternLang.FinEquation` corresponding to each `TernSigmaAxiom`. -/
def TernSigmaAxiom.toFinEquation : TernSigmaAxiom → ternLang.FinEquation
  | .zeroTern => ⟨2, ternOpTerm ternZeroTerm (.var 0) (.var 1), .var 1⟩
  | .ternZero => ⟨2, ternOpTerm (.var 0) ternZeroTerm (.var 1), .var 1⟩
  | .oneTernZero => ⟨1, ternOpTerm ternOneTerm (.var 0) ternZeroTerm, .var 0⟩
  | .ternOneZero => ⟨1, ternOpTerm (.var 0) ternOneTerm ternZeroTerm, .var 0⟩
  | .rquotTern =>
      ⟨3, rquotOpTerm (.var 0) (.var 1) (ternOpTerm (.var 0) (.var 1) (.var 2)), .var 2⟩
  | .ternRquot =>
      ⟨3, ternOpTerm (.var 0) (.var 1) (rquotOpTerm (.var 0) (.var 1) (.var 2)), .var 2⟩

/-- Enumeration of the four derived right-quotient identities completing the confluent rewriting
presentation of bi-ternary rings. -/
inductive TernDerivedAxiom : Type
  /-- Identity `q(0, x₀, x₁) = x₁`. -/ | zeroRquot
  /-- Identity `q(x₀, 0, x₁) = x₁`. -/ | rquotZero
  /-- Identity `q(1, x₀, x₀) = 0`. -/ | oneRquotSelf
  /-- Identity `q(x₀, 1, x₀) = 0`. -/ | rquotOneSelf
  deriving DecidableEq

/-- Finitary `ternLang.FinEquation` corresponding to each `TernDerivedAxiom`. -/
def TernDerivedAxiom.toFinEquation : TernDerivedAxiom → ternLang.FinEquation
  | .zeroRquot => ⟨2, rquotOpTerm ternZeroTerm (.var 0) (.var 1), .var 1⟩
  | .rquotZero => ⟨2, rquotOpTerm (.var 0) ternZeroTerm (.var 1), .var 1⟩
  | .oneRquotSelf => ⟨1, rquotOpTerm ternOneTerm (.var 0) (.var 0), ternZeroTerm⟩
  | .rquotOneSelf => ⟨1, rquotOpTerm (.var 0) ternOneTerm (.var 0), ternZeroTerm⟩

/-- Set of the six defining finitary equations of bi-ternary rings over `ternLang`. -/
def ternSigmaEquations : Set ternLang.FinEquation := Set.range TernSigmaAxiom.toFinEquation
/-- Definitional unfolding of `ternSigmaEquations`. -/
theorem ternSigmaEquations_def : ternSigmaEquations = Set.range TernSigmaAxiom.toFinEquation := rfl
/-- Extended set of ten finitary equations adding the four derived right-quotient identities. -/
def ternSigmaPrimeEquations : Set ternLang.FinEquation :=
  ternSigmaEquations ∪ Set.range TernDerivedAxiom.toFinEquation
/-- Definitional unfolding of `ternSigmaPrimeEquations`. -/
theorem ternSigmaPrimeEquations_def :
    ternSigmaPrimeEquations = ternSigmaEquations ∪ Set.range TernDerivedAxiom.toFinEquation := rfl
/-- Equational variety of bi-ternary rings in `Bundled.{u} ternLang.Structure`. -/
def ternaryRingVariety : Set (Bundled.{u} ternLang.Structure) :=
  modelsFinEquations ternSigmaEquations
/-- Definitional unfolding of `ternaryRingVariety`. -/
theorem ternaryRingVariety_def :
    ternaryRingVariety.{u} = modelsFinEquations ternSigmaEquations := rfl
/-- `ternaryRingVariety` is an equational variety in the sense of Birkhoff's theorem. -/
theorem isEquationalVariety_ternaryRingVariety : IsEquationalVariety ternaryRingVariety.{u} :=
  ⟨ternSigmaEquations, rfl⟩

private lemma realize_ternZeroTerm_raw {R : Type u} [ternLang.Structure R] {α : Type*}
    (v : α → R) :
    (ternZeroTerm : ternLang.Term α).realize v =
      Language.Structure.funMap (L := ternLang) TernFunc.zero Fin.elim0 :=
  congrArg (Language.Structure.funMap (L := ternLang) TernFunc.zero) (Subsingleton.elim _ _)

private lemma realize_ternOneTerm_raw {R : Type u} [ternLang.Structure R] {α : Type*}
    (v : α → R) :
    (ternOneTerm : ternLang.Term α).realize v =
      Language.Structure.funMap (L := ternLang) TernFunc.one Fin.elim0 :=
  congrArg (Language.Structure.funMap (L := ternLang) TernFunc.one) (Subsingleton.elim _ _)

private lemma realize_ternOpTerm_raw {R : Type u} [ternLang.Structure R] {α : Type*}
    (t₁ t₂ t₃ : ternLang.Term α) (v : α → R) :
    (ternOpTerm t₁ t₂ t₃).realize v =
      Language.Structure.funMap (L := ternLang) TernFunc.tern
        ![t₁.realize v, t₂.realize v, t₃.realize v] :=
  congrArg (Language.Structure.funMap (L := ternLang) TernFunc.tern)
    (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)

private lemma realize_rquotOpTerm_raw {R : Type u} [ternLang.Structure R] {α : Type*}
    (t₁ t₂ t₃ : ternLang.Term α) (v : α → R) :
    (rquotOpTerm t₁ t₂ t₃).realize v =
      Language.Structure.funMap (L := ternLang) TernFunc.rquot
        ![t₁.realize v, t₂.realize v, t₃.realize v] :=
  congrArg (Language.Structure.funMap (L := ternLang) TernFunc.rquot)
    (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)

@[instance_reducible]
private def ternaryRingOfSatisfiesSigma (R : Type u) [ternLang.Structure R]
    (h : ∀ e ∈ ternSigmaEquations, SatisfiesEquation R e.2.1 e.2.2) : TernaryRing R where
  zero := Language.Structure.funMap (L := ternLang) TernFunc.zero Fin.elim0
  one := Language.Structure.funMap (L := ternLang) TernFunc.one Fin.elim0
  tern a b c := Language.Structure.funMap (L := ternLang) TernFunc.tern ![a, b, c]
  rquot a b c := Language.Structure.funMap (L := ternLang) TernFunc.rquot ![a, b, c]
  zero_tern x y := by
    change Language.Structure.funMap (L := ternLang) TernFunc.tern
        ![Language.Structure.funMap (L := ternLang) TernFunc.zero Fin.elim0, x, y] = y
    have h0 := satisfiesEquation_iff.mp (h _ ⟨.zeroTern, rfl⟩) ![x, y]
    simpa [TernSigmaAxiom.toFinEquation, realize_ternOpTerm_raw, realize_ternZeroTerm_raw] using h0
  tern_zero x y := by
    change Language.Structure.funMap (L := ternLang) TernFunc.tern
        ![x, Language.Structure.funMap (L := ternLang) TernFunc.zero Fin.elim0, y] = y
    have h0 := satisfiesEquation_iff.mp (h _ ⟨.ternZero, rfl⟩) ![x, y]
    simpa [TernSigmaAxiom.toFinEquation, realize_ternOpTerm_raw, realize_ternZeroTerm_raw] using h0
  one_tern_zero x := by
    change Language.Structure.funMap (L := ternLang) TernFunc.tern
        ![Language.Structure.funMap (L := ternLang) TernFunc.one Fin.elim0, x,
          Language.Structure.funMap (L := ternLang) TernFunc.zero Fin.elim0] = x
    have h0 := satisfiesEquation_iff.mp (h _ ⟨.oneTernZero, rfl⟩) ![x]
    simpa [TernSigmaAxiom.toFinEquation, realize_ternOpTerm_raw, realize_ternOneTerm_raw,
      realize_ternZeroTerm_raw] using h0
  tern_one_zero x := by
    change Language.Structure.funMap (L := ternLang) TernFunc.tern
        ![x, Language.Structure.funMap (L := ternLang) TernFunc.one Fin.elim0,
          Language.Structure.funMap (L := ternLang) TernFunc.zero Fin.elim0] = x
    have h0 := satisfiesEquation_iff.mp (h _ ⟨.ternOneZero, rfl⟩) ![x]
    simpa [TernSigmaAxiom.toFinEquation, realize_ternOpTerm_raw, realize_ternOneTerm_raw,
      realize_ternZeroTerm_raw] using h0
  rquot_tern x y z := by
    have h0 := satisfiesEquation_iff.mp (h _ ⟨.rquotTern, rfl⟩) ![x, y, z]
    simpa [TernSigmaAxiom.toFinEquation, realize_rquotOpTerm_raw, realize_ternOpTerm_raw] using h0
  tern_rquot x y z := by
    have h0 := satisfiesEquation_iff.mp (h _ ⟨.ternRquot, rfl⟩) ![x, y, z]
    simpa [TernSigmaAxiom.toFinEquation, realize_rquotOpTerm_raw, realize_ternOpTerm_raw] using h0

private lemma toStructure_ternaryRingOfSatisfiesSigma (R : Type u) [s : ternLang.Structure R]
    (h : ∀ e ∈ ternSigmaEquations, SatisfiesEquation R e.2.1 e.2.2) :
    @TernaryRing.toStructure R (ternaryRingOfSatisfiesSigma R h) = s := by
  apply Language.Structure.ext
  · funext n f v
    cases f
    · change @Language.Structure.funMap ternLang R s 0 .zero Fin.elim0 =
        @Language.Structure.funMap ternLang R s 0 .zero v
      exact congrArg _ (Subsingleton.elim _ _)
    · change @Language.Structure.funMap ternLang R s 0 .one Fin.elim0 =
        @Language.Structure.funMap ternLang R s 0 .one v
      exact congrArg _ (Subsingleton.elim _ _)
    · change @Language.Structure.funMap ternLang R s 3 .tern ![v 0, v 1, v 2] =
        @Language.Structure.funMap ternLang R s 3 .tern v
      exact congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
    · change @Language.Structure.funMap ternLang R s 3 .rquot ![v 0, v 1, v 2] =
        @Language.Structure.funMap ternLang R s 3 .rquot v
      exact congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
  · funext _ r; exact r.elim

private lemma toStructure_injective (R : Type u) :
    Function.Injective (@TernaryRing.toStructure R) := by
  intro t₁ t₂ h
  have hfun {n : ℕ} (f : TernFunc n) (v : Fin n → R) :
      @Language.Structure.funMap ternLang R (@TernaryRing.toStructure R t₁) n f v =
        @Language.Structure.funMap ternLang R (@TernaryRing.toStructure R t₂) n f v := by rw [h]
  exact TernaryRing.ext (hfun .zero Fin.elim0) (hfun .one Fin.elim0)
    (funext fun a ↦ funext fun b ↦ funext fun c ↦ hfun .tern ![a, b, c])

private lemma satisfies_ternSigmaAxiom (R : Type u) [TernaryRing R] (ax : TernSigmaAxiom) :
    SatisfiesEquation R ax.toFinEquation.2.1 ax.toFinEquation.2.2 := by
  cases ax <;> rw [TernSigmaAxiom.toFinEquation, satisfiesEquation_iff] <;> intro v <;> simp

private lemma satisfies_ternDerivedAxiom (R : Type u) [TernaryRing R] (ax : TernDerivedAxiom) :
    SatisfiesEquation R ax.toFinEquation.2.1 ax.toFinEquation.2.2 := by
  cases ax <;> rw [TernDerivedAxiom.toFinEquation, satisfiesEquation_iff] <;> intro v <;> simp

/-- Existence characterization: a `ternLang.Structure` on `R` arises from a `TernaryRing R`
instance if and only if `R` satisfies `ternSigmaEquations`. -/
theorem exists_ternaryRing_iff_satisfies_sigma {R : Type u} (s : ternLang.Structure R) :
    (∃ inst : TernaryRing R, @TernaryRing.toStructure R inst = s) ↔
      ∀ e ∈ ternSigmaEquations, @SatisfiesEquation ternLang R s _ e.2.1 e.2.2 := by
  refine ⟨fun ⟨inst, hstr⟩ ↦ ?_, fun h ↦
    ⟨@ternaryRingOfSatisfiesSigma R s h, @toStructure_ternaryRingOfSatisfiesSigma R s h⟩⟩
  subst hstr; rintro _ ⟨ax, rfl⟩; exact satisfies_ternSigmaAxiom R ax

/-- Unique existence characterization: a `ternLang.Structure` on `R` arises from a unique
`TernaryRing R` instance if and only if `R` satisfies `ternSigmaEquations`. -/
theorem existsUnique_ternaryRing_iff_satisfies_sigma {R : Type u} (s : ternLang.Structure R) :
    (∃! inst : TernaryRing R, @TernaryRing.toStructure R inst = s) ↔
      ∀ e ∈ ternSigmaEquations, @SatisfiesEquation ternLang R s _ e.2.1 e.2.2 := by
  rw [← exists_ternaryRing_iff_satisfies_sigma]
  exact ⟨fun ⟨inst, h, _⟩ ↦ ⟨inst, h⟩, fun ⟨inst, h⟩ ↦
    ⟨inst, h, fun _ h' ↦ toStructure_injective R (h'.trans h.symm)⟩⟩

/-- A `ternLang.Structure` satisfies the six equations `ternSigmaEquations` if and only if it
satisfies all ten equations `ternSigmaPrimeEquations`. -/
theorem satisfies_sigma_iff_satisfies_sigmaPrime {R : Type u} [s : ternLang.Structure R] :
    (∀ e ∈ ternSigmaEquations, SatisfiesEquation R e.2.1 e.2.2) ↔
      (∀ e ∈ ternSigmaPrimeEquations, SatisfiesEquation R e.2.1 e.2.2) := by
  refine ⟨fun h ↦ ?_, fun h e he ↦ h e (Set.mem_union_left _ he)⟩
  obtain ⟨inst, hstr⟩ := (exists_ternaryRing_iff_satisfies_sigma s).mpr h
  subst hstr
  rintro e (⟨ax, rfl⟩ | ⟨ax, rfl⟩)
  · exact satisfies_ternSigmaAxiom R ax
  · exact satisfies_ternDerivedAxiom R ax

/-- The six-equation presentation `ternSigmaEquations` and the ten-equation presentation
`ternSigmaPrimeEquations` cut out the exact same variety `ternaryRingVariety`. -/
theorem ternaryRingVariety_eq_models_sigmaPrime :
    ternaryRingVariety.{u} = modelsFinEquations ternSigmaPrimeEquations := by
  ext A
  simp only [ternaryRingVariety, mem_modelsFinEquations_iff]
  exact @satisfies_sigma_iff_satisfies_sigmaPrime A A.str

/-- Membership in `ternaryRingVariety` is equivalent to carrying a `TernaryRing` structure inducing
the bundled `ternLang.Structure`. -/
theorem mem_ternaryRingVariety_iff {A : Bundled.{u} ternLang.Structure} :
    A ∈ ternaryRingVariety.{u} ↔
      ∃ inst : TernaryRing A, @TernaryRing.toStructure A inst = A.str :=
  (exists_ternaryRing_iff_satisfies_sigma A.str).symm

/-- Canonical bijection between `TernaryRingHom R S` and first-order homomorphisms
`R →[ternLang] S`. -/
def ternaryRingHomEquivLangHom (R : Type*) (S : Type*) [TernaryRing R] [TernaryRing S] :
    TernaryRingHom R S ≃ (R →[ternLang] S) where
  toFun f :=
    { toFun := f
      map_fun' := fun {_} sym v ↦ by
        cases sym
        · exact f.map_zero
        · exact f.map_one
        · exact f.map_tern (v 0) (v 1) (v 2)
        · exact f.map_rquot (v 0) (v 1) (v 2)
      map_rel' := fun {_} r _ ↦ r.elim }
  invFun g :=
    { toFun := g
      map_zero' := by exact g.map_fun TernFunc.zero Fin.elim0
      map_one' := by exact g.map_fun TernFunc.one Fin.elim0
      map_tern' := fun a b c ↦ by exact g.map_fun TernFunc.tern ![a, b, c]
      map_rquot' := fun a b c ↦ by exact g.map_fun TernFunc.rquot ![a, b, c] }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Applying `ternaryRingHomEquivLangHom` preserves the underlying map. -/
@[simp, grind =] theorem ternaryRingHomEquivLangHom_apply {R S : Type*}
    [TernaryRing R] [TernaryRing S] (f : TernaryRingHom R S) (x : R) :
    ternaryRingHomEquivLangHom R S f x = f x := rfl
/-- Applying `(ternaryRingHomEquivLangHom R S).symm` preserves the underlying map. -/
@[simp, grind =] theorem ternaryRingHomEquivLangHom_symm_apply {R S : Type*}
    [TernaryRing R] [TernaryRing S] (g : R →[ternLang] S) (x : R) :
    (ternaryRingHomEquivLangHom R S).symm g x = g x := rfl

/-- Monomorphisms in `TernRingCat.{u}` are precisely the morphisms with injective underlying
maps. -/
theorem TernRingCat.mono_iff_injective {R S : TernRingCat.{u}} (f : R ⟶ S) :
    Mono f ↔ Function.Injective f.hom := by
  refine ⟨fun hf a b hab ↦ ?_, fun hinj ↦ ConcreteCategory.mono_of_injective f hinj⟩
  have hR_mem : Bundled.of (c := ternLang.Structure) (R : Type u) ∈ ternaryRingVariety.{u} :=
    mem_ternaryRingVariety_iff.mpr ⟨R.str, rfl⟩
  let liftHom (r : R) :
      FirstOrder.Language.FreeAlgebra ternaryRingVariety.{u} PUnit.{u + 1} →[ternLang] R :=
    FirstOrder.Language.FreeAlgebra.liftOfMem (K := ternaryRingVariety.{u})
      (α := PUnit.{u + 1}) (B := R) hR_mem (fun _ ↦ r)
  have h0 (r : R) := (liftHom r).map_fun TernFunc.zero Fin.elim0
  have h1 (r : R) := (liftHom r).map_fun TernFunc.one Fin.elim0
  have ht (r : R) (x y z : FirstOrder.Language.FreeAlgebra ternaryRingVariety.{u} PUnit.{u + 1}) :=
    (liftHom r).map_fun TernFunc.tern ![x, y, z]
  have hEqLang :
      (ternaryRingHomEquivLangHom R S f.hom).comp (liftHom a) =
        (ternaryRingHomEquivLangHom R S f.hom).comp (liftHom b) := by
    apply FirstOrder.Language.FreeAlgebra.hom_ext; intro u
    change f.hom (liftHom a (FirstOrder.Language.FreeAlgebra.iot _ _ u)) =
      f.hom (liftHom b (FirstOrder.Language.FreeAlgebra.iot _ _ u))
    simp [liftHom, hab]
  have hF_eq : ∀ e ∈ ternSigmaEquations,
      SatisfiesEquation
        (FirstOrder.Language.FreeAlgebra ternaryRingVariety.{u} PUnit.{u + 1}) e.2.1 e.2.2 :=
    fun e he ↦
      FirstOrder.Language.FreeAlgebra.satisfiesEquation_of_equationalCongruence PUnit.{u + 1}
        (mem_finEquationalTheory_iff_equationalCongruence.mp
          (subset_finEquationalTheory_modelsFinEquations.{0, 0, u} ternSigmaEquations he))
  let instF : TernaryRing (FirstOrder.Language.FreeAlgebra ternaryRingVariety.{u} PUnit.{u + 1}) :=
    ternaryRingOfSatisfiesSigma _ hF_eq
  let liftTern (r : R) :
      @TernaryRingHom
        (FirstOrder.Language.FreeAlgebra ternaryRingVariety.{u} PUnit.{u + 1}) R instF R.str :=
    @TernaryRingHom.mkOfTern _ R instF R.str (liftHom r) (h0 r) (h1 r) (ht r)
  let g₁ : @TernRingCat.of _ instF ⟶ R := @TernRingCat.ofHom _ R instF R.str (liftTern a)
  let g₂ : @TernRingCat.of _ instF ⟶ R := @TernRingCat.ofHom _ R instF R.str (liftTern b)
  have hcomp : g₁ ≫ f = g₂ ≫ f := by
    apply TernRingCat.hom_ext
    refine @TernaryRingHom.ext _ S instF S.str _ _ (funext fun x ↦ ?_)
    exact congrArg (fun k ↦ k x) hEqLang
  have hg : g₁ = g₂ := (cancel_mono f).mp hcomp
  have hval := congrArg
    (fun k : @TernRingCat.of _ instF ⟶ R ↦
      k.hom.toFun
        (FirstOrder.Language.FreeAlgebra.iot ternaryRingVariety.{u} PUnit.{u + 1} PUnit.unit))
    hg
  simpa [g₁, g₂, liftTern, TernaryRingHom.mkOfTern, liftHom] using hval

/-! ### Section 3: Reflective Embeddings of `RingCat.{u}` and `CommRingCat.{u}` -/

/-- Canonical bi-ternary ring structure on any associative unital ring `R`, defined by
`tern a b c = a * b + c` and `rquot a b c = c - a * b` (kept as an explicit `def` rather than a
global instance to avoid `Zero`/`One` diamonds). -/
@[instance_reducible]
def TernaryRing.ofRing (R : Type u) [Ring R] : TernaryRing R where
  zero := 0
  one := 1
  tern a b c := a * b + c
  rquot a b c := c - a * b
  zero_tern x y := by simp
  tern_zero x y := by simp
  one_tern_zero x := by simp
  tern_one_zero x := by simp
  rquot_tern x y z := by exact add_sub_cancel_left (x * y) z
  tern_rquot x y z := by abel

/-- Zero of `TernaryRing.ofRing R` agrees with `(0 : R)`. -/
@[simp, grind =] theorem ofRing_zero (R : Type u) [Ring R] :
    @Zero.zero R (TernaryRing.ofRing R).toZero = (0 : R) := rfl
/-- Unit of `TernaryRing.ofRing R` agrees with `(1 : R)`. -/
@[simp, grind =] theorem ofRing_one (R : Type u) [Ring R] :
    @One.one R (TernaryRing.ofRing R).toOne = (1 : R) := rfl
/-- `tern` in `TernaryRing.ofRing R` evaluates to `a * b + c`. -/
@[simp, grind =] theorem ofRing_tern {R : Type u} [Ring R] (a b c : R) :
    @TernaryRing.tern R (TernaryRing.ofRing R) a b c = a * b + c := rfl
/-- `rquot` in `TernaryRing.ofRing R` evaluates to `c - a * b`. -/
@[simp, grind =] theorem ofRing_rquot {R : Type u} [Ring R] (a b c : R) :
    @TernaryRing.rquot R (TernaryRing.ofRing R) a b c = c - a * b := rfl

/-- Bundled `TernRingCat` object associated to an associative unital ring `R`. -/
abbrev TernRingCat.ofRing (R : Type u) [Ring R] : TernRingCat.{u} :=
  @TernRingCat.of R (TernaryRing.ofRing R)

/-- Every `RingHom` induces a `TernaryRingHom` between the associated `TernaryRing.ofRing`
structures. -/
def TernaryRingHom.ofRingHom {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    @TernaryRingHom R S (TernaryRing.ofRing R) (TernaryRing.ofRing S) :=
  @TernaryRingHom.mk R S (TernaryRing.ofRing R) (TernaryRing.ofRing S) f
    (by exact f.map_zero) (by exact f.map_one)
    (fun a b c ↦ by dsimp [TernaryRing.ofRing]; rw [f.map_add, f.map_mul])
    (fun a b c ↦ by dsimp [TernaryRing.ofRing]; rw [f.map_sub, f.map_mul])

/-- Pointwise evaluation of `TernaryRingHom.ofRingHom`. -/
@[simp, grind =] theorem TernaryRingHom.ofRingHom_apply {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (x : R) :
    @DFunLike.coe _ R (fun _ ↦ S)
      (@TernaryRingHom.instFunLike R S (TernaryRing.ofRing R) (TernaryRing.ofRing S))
      (TernaryRingHom.ofRingHom f) x = f x := rfl

/-- Every `TernaryRingHom` between `TernaryRing.ofRing` structures is automatically an associative
unital ring homomorphism `R →+* S`. -/
def TernaryRingHom.toRingHom {R S : Type*} [Ring R] [Ring S]
    (f : @TernaryRingHom R S (TernaryRing.ofRing R) (TernaryRing.ofRing S)) : R →+* S :=
  let _ : TernaryRing R := TernaryRing.ofRing R
  let _ : TernaryRing S := TernaryRing.ofRing S
  { toFun := f.toFun
    map_one' := by exact f.map_one'
    map_zero' := by exact f.map_zero'
    map_mul' := fun a b ↦ by
      have h := f.map_tern' a b 0
      simp only [ofRing_tern, add_zero, f.map_zero'] at h
      exact h
    map_add' := fun b c ↦ by
      have h := f.map_tern' 1 b c
      simp only [ofRing_tern, one_mul, f.map_one'] at h
      exact h }

/-- Pointwise evaluation of `TernaryRingHom.toRingHom`. -/
@[simp, grind =] theorem TernaryRingHom.toRingHom_apply {R S : Type*} [Ring R] [Ring S]
    (f : @TernaryRingHom R S (TernaryRing.ofRing R) (TernaryRing.ofRing S)) (x : R) :
    TernaryRingHom.toRingHom f x =
      @DFunLike.coe _ R (fun _ ↦ S)
        (@TernaryRingHom.instFunLike R S (TernaryRing.ofRing R) (TernaryRing.ofRing S)) f x := rfl

/-- Bijection between `R →+* S` and `TernaryRingHom` on `TernaryRing.ofRing`. -/
def TernaryRingHom.ringHomEquiv (R S : Type*) [Ring R] [Ring S] :
    (R →+* S) ≃ @TernaryRingHom R S (TernaryRing.ofRing R) (TernaryRing.ofRing S) where
  toFun := TernaryRingHom.ofRingHom
  invFun := TernaryRingHom.toRingHom
  left_inv _ := by ext; rfl
  right_inv _ := by
    let _ : TernaryRing R := TernaryRing.ofRing R
    let _ : TernaryRing S := TernaryRing.ofRing S
    ext; rfl

/-- Embedding functor `RingCat.{u} ⥤ TernRingCat.{u}` equipping every associative unital ring with
`tern a b c = a * b + c` and `rquot a b c = c - a * b`. -/
def ringToTernRing : RingCat.{u} ⥤ TernRingCat.{u} where
  obj R := TernRingCat.ofRing R
  map {R S} f := @TernRingCat.ofHom R S (TernaryRing.ofRing R) (TernaryRing.ofRing S)
    (TernaryRingHom.ofRingHom f.hom)
  map_id _ := by apply TernRingCat.hom_ext; ext; rfl
  map_comp _ _ := by apply TernRingCat.hom_ext; ext; rfl

/-- Underlying carrier of `ringToTernRing.obj R` is `R`. -/
@[grind =] theorem ringToTernRing_obj (R : RingCat.{u}) :
    (ringToTernRing.obj R : Type u) = R := rfl

/-- Object action of `ringToTernRing` as a bundled `TernRingCat` object. -/
theorem ringToTernRing_obj_eq (R : RingCat.{u}) :
    ringToTernRing.obj R = TernRingCat.ofRing R := rfl

/-- Pointwise evaluation of `ringToTernRing.map f` agrees with `f`. -/
@[simp, grind =] theorem ringToTernRing_map_apply {R S : RingCat.{u}} (f : R ⟶ S) (x) :
    ringToTernRing.map f x = f x := rfl

/-- Embedding functor `CommRingCat.{u} ⥤ TernRingCat.{u}` equipping every commutative ring with
`tern a b c = a * b + c` and `rquot a b c = c - a * b`. -/
def commRingToTernRing : CommRingCat.{u} ⥤ TernRingCat.{u} where
  obj R := TernRingCat.ofRing R
  map {R S} f := @TernRingCat.ofHom R S (TernaryRing.ofRing R) (TernaryRing.ofRing S)
    (TernaryRingHom.ofRingHom f.hom)
  map_id _ := by apply TernRingCat.hom_ext; ext; rfl
  map_comp _ _ := by apply TernRingCat.hom_ext; ext; rfl

/-- Underlying carrier of `commRingToTernRing.obj R` is `R`. -/
@[grind =] theorem commRingToTernRing_obj (R : CommRingCat.{u}) :
    (commRingToTernRing.obj R : Type u) = R := rfl

/-- Object action of `commRingToTernRing` as a bundled `TernRingCat` object. -/
theorem commRingToTernRing_obj_eq (R : CommRingCat.{u}) :
    commRingToTernRing.obj R = TernRingCat.ofRing R := rfl

/-- Pointwise evaluation of `commRingToTernRing.map f` agrees with `f`. -/
@[simp, grind =] theorem commRingToTernRing_map_apply {R S : CommRingCat.{u}} (f : R ⟶ S) (x) :
    commRingToTernRing.map f x = f x := rfl

/-- `commRingToTernRing` factors definitionally through `forget₂ CommRingCat RingCat`. -/
theorem commRingToTernRing_eq_comp :
    commRingToTernRing.{u} = forget₂ CommRingCat.{u} RingCat.{u} ⋙ ringToTernRing.{u} := rfl

/-- Fully faithful witness for `ringToTernRing`. -/
def ringToTernRingFullyFaithful : ringToTernRing.{u}.FullyFaithful where
  preimage {X Y} f := RingCat.ofHom (@TernaryRingHom.toRingHom X Y _ _ f.hom)
  map_preimage {X Y} f := by
    apply TernRingCat.hom_ext
    let _ : TernaryRing X := TernaryRing.ofRing X
    let _ : TernaryRing Y := TernaryRing.ofRing Y
    ext x; rfl
  preimage_map _ := by apply RingCat.hom_ext; ext; rfl

/-- `ringToTernRing` is a full functor. -/
instance instFullRingToTernRing : ringToTernRing.{u}.Full := ringToTernRingFullyFaithful.full
/-- `ringToTernRing` is a faithful functor. -/
instance instFaithfulRingToTernRing : ringToTernRing.{u}.Faithful :=
  ringToTernRingFullyFaithful.faithful

/-- Fully faithful witness for `commRingToTernRing`. -/
def commRingToTernRingFullyFaithful : commRingToTernRing.{u}.FullyFaithful where
  preimage {X Y} f := CommRingCat.ofHom (@TernaryRingHom.toRingHom X Y _ _ f.hom)
  map_preimage {X Y} f := by
    apply TernRingCat.hom_ext
    let _ : TernaryRing X := TernaryRing.ofRing X
    let _ : TernaryRing Y := TernaryRing.ofRing Y
    ext x; rfl
  preimage_map _ := by apply CommRingCat.hom_ext; ext; rfl

/-- `commRingToTernRing` is a full functor. -/
instance instFullCommRingToTernRing : commRingToTernRing.{u}.Full :=
  commRingToTernRingFullyFaithful.full
/-- `commRingToTernRing` is a faithful functor. -/
instance instFaithfulCommRingToTernRing : commRingToTernRing.{u}.Faithful :=
  commRingToTernRingFullyFaithful.faithful

/-- Defining relation on `FreeAlgebra ℤ T` cutting out the universal enveloping associative ring of
a ternary ring `T`. -/
inductive TernEnvelopingRel (T : Type u) [TernaryRing T] :
    _root_.FreeAlgebra ℤ T → _root_.FreeAlgebra ℤ T → Prop
  /-- Relation identifying `ι 0` with `0`. -/
  | zero : TernEnvelopingRel T (_root_.FreeAlgebra.ι ℤ (0 : T)) 0
  /-- Relation identifying `ι 1` with `1`. -/
  | one : TernEnvelopingRel T (_root_.FreeAlgebra.ι ℤ (1 : T)) 1
  /-- Relation identifying `ι (tern a b c)` with `ι a * ι b + ι c`. -/
  | tern (a b c : T) :
      TernEnvelopingRel T (_root_.FreeAlgebra.ι ℤ (TernaryRing.tern a b c))
        (_root_.FreeAlgebra.ι ℤ a * _root_.FreeAlgebra.ι ℤ b + _root_.FreeAlgebra.ι ℤ c)

/-- Ring congruence on `FreeAlgebra ℤ T` generated by `TernEnvelopingRel T`. -/
def ternEnvelopingRingCon (T : Type u) [TernaryRing T] : RingCon (_root_.FreeAlgebra ℤ T) :=
  ringConGen (TernEnvelopingRel T)
/-- Universal enveloping associative unital ring of a ternary ring `T`. -/
abbrev EnvelopingRing (T : Type u) [TernaryRing T] : Type u :=
  (ternEnvelopingRingCon T).Quotient
/-- Underlying canonical generator map from `T` into `EnvelopingRing T`. -/
def envelopingRingMap (T : Type u) [TernaryRing T] (x : T) : EnvelopingRing T :=
  (ternEnvelopingRingCon T).mk' (_root_.FreeAlgebra.ι ℤ x)

/-- Canonical ternary ring homomorphism from `T` into `EnvelopingRing T`. -/
def envelopingRingHom (T : Type u) [TernaryRing T] :
    @TernaryRingHom T (EnvelopingRing T) _ (TernaryRing.ofRing (EnvelopingRing T)) :=
  @TernaryRingHom.mkOfTern T (EnvelopingRing T) _ (TernaryRing.ofRing (EnvelopingRing T))
    (envelopingRingMap T)
    (by exact (ternEnvelopingRingCon T).eq.mpr (RingConGen.Rel.of _ _ TernEnvelopingRel.zero))
    (by exact (ternEnvelopingRingCon T).eq.mpr (RingConGen.Rel.of _ _ TernEnvelopingRel.one))
    (fun a b c ↦ by
      exact (ternEnvelopingRingCon T).eq.mpr
        (RingConGen.Rel.of _ _ (TernEnvelopingRel.tern a b c)))

private lemma freeAlgebra_int_ringHom_ext {X : Type u} {R : Type*} [Ring R]
    {f g : _root_.FreeAlgebra ℤ X →+* R}
    (h : ∀ x : X, f (_root_.FreeAlgebra.ι ℤ x) = g (_root_.FreeAlgebra.ι ℤ x)) : f = g := by
  let fAlg : _root_.FreeAlgebra ℤ X →ₐ[ℤ] R := { f with commutes' := fun z ↦ by simp }
  let gAlg : _root_.FreeAlgebra ℤ X →ₐ[ℤ] R := { g with commutes' := fun z ↦ by simp }
  have hfg : fAlg = gAlg := _root_.FreeAlgebra.hom_ext (funext h)
  ext y
  exact congrArg (fun k : _root_.FreeAlgebra ℤ X →ₐ[ℤ] R ↦ k y) hfg

private theorem envelopingRing_hom_ext {T : Type u} [TernaryRing T] {R : Type*} [Ring R]
    {f g : EnvelopingRing T →+* R}
    (h : ∀ x : T, f (envelopingRingMap T x) = g (envelopingRingMap T x)) : f = g :=
  RingCon.Quotient.hom_ext (freeAlgebra_int_ringHom_ext h)

/-- Universal lift of a ternary ring homomorphism `T → R` (into `[Ring R]`) to a ring homomorphism
`EnvelopingRing T →+* R`. -/
noncomputable def envelopingRingLift {T : Type u} [TernaryRing T] {R : Type u} [Ring R]
    (φ : @TernaryRingHom T R _ (TernaryRing.ofRing R)) : EnvelopingRing T →+* R :=
  let fn : T → R := @TernaryRingHom.toFun T R _ (TernaryRing.ofRing R) φ
  (ternEnvelopingRingCon T).lift (_root_.FreeAlgebra.lift ℤ fn).toRingHom <| by
    rw [ternEnvelopingRingCon, RingCon.ringConGen_le]
    intro x y hrel
    cases hrel with
    | zero =>
        change (_root_.FreeAlgebra.lift ℤ fn).toRingHom _ =
          (_root_.FreeAlgebra.lift ℤ fn).toRingHom _
        simp [fn, @TernaryRingHom.map_zero' T R _ (TernaryRing.ofRing R) φ]
    | one =>
        change (_root_.FreeAlgebra.lift ℤ fn).toRingHom _ =
          (_root_.FreeAlgebra.lift ℤ fn).toRingHom _
        simp [fn, @TernaryRingHom.map_one' T R _ (TernaryRing.ofRing R) φ]
    | tern a b c =>
        change (_root_.FreeAlgebra.lift ℤ fn).toRingHom _ =
          (_root_.FreeAlgebra.lift ℤ fn).toRingHom _
        simp [fn, @TernaryRingHom.map_tern' T R _ (TernaryRing.ofRing R) φ a b c]

/-- `envelopingRingLift φ` evaluates on `envelopingRingMap T x` to `φ x`. -/
@[simp, grind =] theorem envelopingRingLift_map {T : Type u} [TernaryRing T] {R : Type u} [Ring R]
    (φ : @TernaryRingHom T R _ (TernaryRing.ofRing R)) (x : T) :
    envelopingRingLift φ (envelopingRingMap T x) =
      @TernaryRingHom.toFun T R _ (TernaryRing.ofRing R) φ x := by
  simp [envelopingRingLift, envelopingRingMap]

/-- Left adjoint reflector `TernRingCat.{u} ⥤ RingCat.{u}` sending `T` to `EnvelopingRing T`. -/
noncomputable def ternToRing : TernRingCat.{u} ⥤ RingCat.{u} where
  obj T := RingCat.of (EnvelopingRing T)
  map {T S} f := RingCat.ofHom
    (envelopingRingLift
      (@TernaryRingHom.comp T S (EnvelopingRing S) _ _
        (TernaryRing.ofRing (EnvelopingRing S)) (envelopingRingHom S) f.hom))
  map_id T := by
    rw [← RingCat.ofHom_id]; congr 1
    apply envelopingRing_hom_ext; intro x
    rw [envelopingRingLift_map]; rfl
  map_comp {T S W} f g := by
    rw [← RingCat.ofHom_comp]; congr 1
    apply envelopingRing_hom_ext; intro x
    rw [RingHom.comp_apply, envelopingRingLift_map, envelopingRingLift_map]
    exact (envelopingRingLift_map
      (@TernaryRingHom.comp S W (EnvelopingRing W) _ _
        (TernaryRing.ofRing (EnvelopingRing W)) (envelopingRingHom W) g.hom) (f.hom x)).symm

/-- Unit morphism `T ⟶ ringToTernRing.obj (ternToRing.obj T)` in `TernRingCat`. -/
noncomputable def envelopingRingUnit (T : TernRingCat.{u}) :
    T ⟶ ringToTernRing.obj (ternToRing.obj T) :=
  @TernRingCat.ofHom T (EnvelopingRing T) _ (TernaryRing.ofRing (EnvelopingRing T))
    (envelopingRingHom T)

/-- Extract the underlying `TernaryRingHom` into `TernaryRing.ofRing R` from a morphism
`T ⟶ ringToTernRing.obj R`. -/
def ringToTernRingHom {T : TernRingCat.{u}} {R : RingCat.{u}}
    (φ : T ⟶ ringToTernRing.obj R) :
    @TernaryRingHom T R _ (TernaryRing.ofRing R) :=
  φ.hom

/-- Package a ring homomorphism `EnvelopingRing T →+* R` as a morphism `ternToRing.obj T ⟶ R` in
`RingCat`. -/
noncomputable def ternToRingHomMk {T : TernRingCat.{u}} {R : RingCat.{u}}
    (h : EnvelopingRing T →+* R) : ternToRing.obj T ⟶ R :=
  RingCat.ofHom h

/-- Adjunction `ternToRing ⊣ ringToTernRing` witnessing that `ringToTernRing` is a right
adjoint. -/
noncomputable def ternToRingAdj : ternToRing.{u} ⊣ ringToTernRing.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun T R ↦
        { toFun := fun g ↦ envelopingRingUnit T ≫ ringToTernRing.map g
          invFun := fun φ ↦ ternToRingHomMk (envelopingRingLift (ringToTernRingHom φ))
          left_inv := fun g ↦ by
            apply RingCat.hom_ext
            change envelopingRingLift
                (ringToTernRingHom (envelopingRingUnit T ≫ ringToTernRing.map g)) =
              (g.hom : EnvelopingRing T →+* R)
            apply envelopingRing_hom_ext; intro x
            rw [envelopingRingLift_map]; rfl
          right_inv := fun φ ↦ by
            apply TernRingCat.hom_ext
            exact @TernaryRingHom.ext T R _ (TernaryRing.ofRing R) _ _
              (funext fun x ↦ envelopingRingLift_map (ringToTernRingHom φ) x) }
      homEquiv_naturality_left_symm := fun {T' T R} f φ ↦ by
        apply RingCat.hom_ext
        change envelopingRingLift (ringToTernRingHom (f ≫ φ)) =
          (envelopingRingLift (ringToTernRingHom φ)).comp
            (envelopingRingLift
              (@TernaryRingHom.comp T' T (EnvelopingRing T) _ _
                (TernaryRing.ofRing (EnvelopingRing T)) (envelopingRingHom T) f.hom))
        apply envelopingRing_hom_ext; intro x
        rw [RingHom.comp_apply, envelopingRingLift_map, envelopingRingLift_map]
        exact (envelopingRingLift_map (ringToTernRingHom φ) (f.hom x)).symm
      homEquiv_naturality_right := fun {T R R'} g h ↦ by
        dsimp; rw [ringToTernRing.map_comp, Category.assoc] }

/-- `RingCat.{u}` is a full reflective subcategory of `TernRingCat.{u}` via `ringToTernRing`. -/
noncomputable instance instReflectiveRingToTernRing : Reflective ringToTernRing.{u} where
  L := ternToRing.{u}
  adj := ternToRingAdj.{u}

/-- Defining ideal of `MvPolynomial T ℤ` cutting out the universal enveloping commutative ring of
a ternary ring `T`. -/
noncomputable def ternEnvelopingIdeal (T : Type u) [TernaryRing T] : Ideal (MvPolynomial T ℤ) :=
  Ideal.span <|
    {MvPolynomial.X (0 : T), MvPolynomial.X (1 : T) - 1} ∪
      Set.range (fun p : T × T × T ↦
        MvPolynomial.X (TernaryRing.tern p.1 p.2.1 p.2.2) -
          (MvPolynomial.X p.1 * MvPolynomial.X p.2.1 + MvPolynomial.X p.2.2))

/-- Universal enveloping commutative unital ring of a ternary ring `T`. -/
abbrev EnvelopingCommRing (T : Type u) [TernaryRing T] : Type u :=
  MvPolynomial T ℤ ⧸ ternEnvelopingIdeal T
/-- Underlying canonical generator map from `T` into `EnvelopingCommRing T`. -/
noncomputable def envelopingCommRingMap (T : Type u) [TernaryRing T] (x : T) :
    EnvelopingCommRing T := Ideal.Quotient.mk (ternEnvelopingIdeal T) (MvPolynomial.X x)

/-- Canonical ternary ring homomorphism from `T` into `EnvelopingCommRing T`. -/
noncomputable def envelopingCommRingHom (T : Type u) [TernaryRing T] :
    @TernaryRingHom T (EnvelopingCommRing T) _ (TernaryRing.ofRing (EnvelopingCommRing T)) :=
  @TernaryRingHom.mkOfTern T (EnvelopingCommRing T) _ (TernaryRing.ofRing (EnvelopingCommRing T))
    (envelopingCommRingMap T)
    (by exact Ideal.Quotient.eq_zero_iff_mem.mpr <|
          Ideal.subset_span (Set.mem_union_left _ (Set.mem_insert _ _)))
    (by exact Ideal.Quotient.eq.mpr <|
          Ideal.subset_span (Set.mem_union_left _ (Set.mem_insert_of_mem _ rfl)))
    (fun a b c ↦ by
      change Ideal.Quotient.mk (ternEnvelopingIdeal T) (MvPolynomial.X (TernaryRing.tern a b c)) =
        Ideal.Quotient.mk (ternEnvelopingIdeal T)
          (MvPolynomial.X a * MvPolynomial.X b + MvPolynomial.X c)
      exact Ideal.Quotient.eq.mpr <|
        Ideal.subset_span (Set.mem_union_right _ ⟨(a, b, c), rfl⟩))

private theorem envelopingCommRing_hom_ext {T : Type u} [TernaryRing T] {R : Type*} [CommRing R]
    {f g : EnvelopingCommRing T →+* R}
    (h : ∀ x : T, f (envelopingCommRingMap T x) = g (envelopingCommRingMap T x)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro z; simp
  · exact h

/-- Universal lift of a ternary ring homomorphism `T → R` (into `[CommRing R]`) to a ring
homomorphism `EnvelopingCommRing T →+* R`. -/
noncomputable def envelopingCommRingLift {T : Type u} [TernaryRing T] {R : Type u} [CommRing R]
    (φ : @TernaryRingHom T R _ (TernaryRing.ofRing R)) : EnvelopingCommRing T →+* R :=
  let fn : T → R := @TernaryRingHom.toFun T R _ (TernaryRing.ofRing R) φ
  Ideal.Quotient.lift (ternEnvelopingIdeal T)
    (MvPolynomial.eval₂Hom (Int.castRingHom R) fn) <| by
      intro p hp
      change p ∈ RingHom.ker (MvPolynomial.eval₂Hom (Int.castRingHom R) fn)
      refine Ideal.span_le.mpr ?_ hp
      rintro q ((rfl | rfl) | ⟨⟨a, b, c⟩, rfl⟩)
      · simp [RingHom.mem_ker, fn, @TernaryRingHom.map_zero' T R _ (TernaryRing.ofRing R) φ]
      · simp [RingHom.mem_ker, fn, @TernaryRingHom.map_one' T R _ (TernaryRing.ofRing R) φ]
      · simp [RingHom.mem_ker, fn,
          @TernaryRingHom.map_tern' T R _ (TernaryRing.ofRing R) φ a b c]

/-- `envelopingCommRingLift φ` evaluates on `envelopingCommRingMap T x` to `φ x`. -/
@[simp, grind =] theorem envelopingCommRingLift_map {T : Type u} [TernaryRing T]
    {R : Type u} [CommRing R] (φ : @TernaryRingHom T R _ (TernaryRing.ofRing R)) (x : T) :
    envelopingCommRingLift φ (envelopingCommRingMap T x) =
      @TernaryRingHom.toFun T R _ (TernaryRing.ofRing R) φ x := by
  simp [envelopingCommRingLift, envelopingCommRingMap]

/-- Left adjoint reflector `TernRingCat.{u} ⥤ CommRingCat.{u}` sending `T` to
`EnvelopingCommRing T`. -/
noncomputable def ternToCommRing : TernRingCat.{u} ⥤ CommRingCat.{u} where
  obj T := CommRingCat.of (EnvelopingCommRing T)
  map {T S} f := CommRingCat.ofHom
    (envelopingCommRingLift
      (@TernaryRingHom.comp T S (EnvelopingCommRing S) _ _
        (TernaryRing.ofRing (EnvelopingCommRing S)) (envelopingCommRingHom S) f.hom))
  map_id T := by
    rw [← CommRingCat.ofHom_id]; congr 1
    apply envelopingCommRing_hom_ext; intro x
    rw [envelopingCommRingLift_map]; rfl
  map_comp {T S W} f g := by
    rw [← CommRingCat.ofHom_comp]; congr 1
    apply envelopingCommRing_hom_ext; intro x
    rw [RingHom.comp_apply, envelopingCommRingLift_map, envelopingCommRingLift_map]
    exact (envelopingCommRingLift_map
      (@TernaryRingHom.comp S W (EnvelopingCommRing W) _ _
        (TernaryRing.ofRing (EnvelopingCommRing W)) (envelopingCommRingHom W) g.hom)
      (f.hom x)).symm

/-- Unit morphism `T ⟶ commRingToTernRing.obj (ternToCommRing.obj T)` in `TernRingCat`. -/
noncomputable def envelopingCommRingUnit (T : TernRingCat.{u}) :
    T ⟶ commRingToTernRing.obj (ternToCommRing.obj T) :=
  @TernRingCat.ofHom T (EnvelopingCommRing T) _ (TernaryRing.ofRing (EnvelopingCommRing T))
    (envelopingCommRingHom T)

/-- Extract the underlying `TernaryRingHom` into `TernaryRing.ofRing R` from a morphism
`T ⟶ commRingToTernRing.obj R`. -/
def commRingToTernRingHom {T : TernRingCat.{u}} {R : CommRingCat.{u}}
    (φ : T ⟶ commRingToTernRing.obj R) :
    @TernaryRingHom T R _ (TernaryRing.ofRing R) :=
  φ.hom

/-- Package a ring homomorphism `EnvelopingCommRing T →+* R` as a morphism
`ternToCommRing.obj T ⟶ R` in `CommRingCat`. -/
noncomputable def ternToCommRingHomMk {T : TernRingCat.{u}} {R : CommRingCat.{u}}
    (h : EnvelopingCommRing T →+* R) : ternToCommRing.obj T ⟶ R :=
  CommRingCat.ofHom h

/-- Adjunction `ternToCommRing ⊣ commRingToTernRing` witnessing that `commRingToTernRing` is a
right adjoint. -/
noncomputable def ternToCommRingAdj : ternToCommRing.{u} ⊣ commRingToTernRing.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun T R ↦
        { toFun := fun g ↦ envelopingCommRingUnit T ≫ commRingToTernRing.map g
          invFun := fun φ ↦ ternToCommRingHomMk (envelopingCommRingLift (commRingToTernRingHom φ))
          left_inv := fun g ↦ by
            apply CommRingCat.hom_ext
            change envelopingCommRingLift
                (commRingToTernRingHom (envelopingCommRingUnit T ≫ commRingToTernRing.map g)) =
              (g.hom : EnvelopingCommRing T →+* R)
            apply envelopingCommRing_hom_ext; intro x
            rw [envelopingCommRingLift_map]; rfl
          right_inv := fun φ ↦ by
            apply TernRingCat.hom_ext
            exact @TernaryRingHom.ext T R _ (TernaryRing.ofRing R) _ _
              (funext fun x ↦ envelopingCommRingLift_map (commRingToTernRingHom φ) x) }
      homEquiv_naturality_left_symm := fun {T' T R} f φ ↦ by
        apply CommRingCat.hom_ext
        change envelopingCommRingLift (commRingToTernRingHom (f ≫ φ)) =
          (envelopingCommRingLift (commRingToTernRingHom φ)).comp
            (envelopingCommRingLift
              (@TernaryRingHom.comp T' T (EnvelopingCommRing T) _ _
                (TernaryRing.ofRing (EnvelopingCommRing T)) (envelopingCommRingHom T) f.hom))
        apply envelopingCommRing_hom_ext; intro x
        rw [RingHom.comp_apply, envelopingCommRingLift_map, envelopingCommRingLift_map]
        exact (envelopingCommRingLift_map (commRingToTernRingHom φ) (f.hom x)).symm
      homEquiv_naturality_right := fun {T R R'} g h ↦ by
        dsimp; rw [commRingToTernRing.map_comp, Category.assoc] }

/-- `CommRingCat.{u}` is a full reflective subcategory of `TernRingCat.{u}` via
`commRingToTernRing`. -/
noncomputable instance instReflectiveCommRingToTernRing : Reflective commRingToTernRing.{u} where
  L := ternToCommRing.{u}
  adj := ternToCommRingAdj.{u}

/-- `ringToTernRing` both preserves and reflects monomorphisms. -/
theorem mono_ringToTernRing_iff {R S : RingCat.{u}} (f : R ⟶ S) :
    Mono (ringToTernRing.map f) ↔ Mono f := ringToTernRing.mono_map_iff_mono f
/-- `commRingToTernRing` both preserves and reflects monomorphisms. -/
theorem mono_commRingToTernRing_iff {R S : CommRingCat.{u}} (f : R ⟶ S) :
    Mono (commRingToTernRing.map f) ↔ Mono f := commRingToTernRing.mono_map_iff_mono f
/-- A morphism `f` in `CommRingCat.{u}` is a monomorphism if and only if `f.hom` is injective. -/
theorem commRingCat_mono_iff_injective {R S : CommRingCat.{u}} (f : R ⟶ S) :
    Mono f ↔ Function.Injective f.hom :=
  ConcreteCategory.mono_iff_injective_of_preservesPullback f
/-- `commRingToTernRing.map f` is a monomorphism in `TernRingCat.{u}` if and only if `f.hom` is
injective. -/
theorem mono_commRingToTernRing_iff_injective {R S : CommRingCat.{u}} (f : R ⟶ S) :
    Mono (commRingToTernRing.map f) ↔ Function.Injective f.hom :=
  (mono_commRingToTernRing_iff f).trans (commRingCat_mono_iff_injective f)

end Papers.arxiv_2308_04747
