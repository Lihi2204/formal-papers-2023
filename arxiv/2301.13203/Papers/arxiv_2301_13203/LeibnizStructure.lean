module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Basic.Complex.Basic

import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Lie.Derivation.Solvable

/-!
# Preliminaries on Leibniz Algebras, Symmetric Algebras, and Solvable Radicals

Formalization of the first part of Section 2 (`\label{section2}`, lines 142--189) of Zhiqi Chen,
Saiyu Wang, and Hui Zhang, *The moment map for the variety of Leibniz algebras*
(`arXiv:2301.13203v3`), proved in Lean with standard axioms. Levi decomposition, nilpotency, and
the nilradical are formalized in `Papers.arxiv-2301.13203.LeibnizLeviNilradical`.

## Main declarations

- `OppositeLeibniz`, `leftLeibniz_iff_rightLeibniz_opposite`,
  `rightLeibniz_iff_leftLeibniz_opposite`: opposite bracket carrier and duality between left and
  right Leibniz rings.
- `IsSymmetricLeibnizRing`, `IsSymmetricLeibnizRing.toRightLeibnizRing`,
  `IsSymmetricLeibnizRing.toRightLeibnizAlgebra`, `leibnizCenter`,
  `leibnizKernel_le_leibnizCenter`, `SymLeibnizWitness`: symmetric Leibniz rings and algebras,
  two-sided center, two-sided annihilation by symmetrized and diagonal brackets, and a concrete
  non-Lie symmetric Leibniz algebra over `ℂ`.
- `IsLeibnizSubalgebra`, `IsLeibnizIdeal`, `leibnizProduct`, `idealDerivedSeries`,
  `leibnizDerivedSeries`, `IsSolvableIdeal`, `IsSolvableLeibniz`, `leibnizRadical`,
  `isSolvableIdeal_leibnizRadical`, `leibnizRadical_eq_comap_radical_liezation`,
  `derivation_mem_leibnizRadical`: two-sided ideals, subalgebras, derived series, solvable radical,
  comparison with universal Lie-zation, and derivation invariance in characteristic zero.

## Source correspondence

- `main.tex`, `\label{left}` (Definition 2.1) &
  Remark 2.2: `LeftLeibnizRing`, `LeftLeibnizAlgebra`, `OppositeLeibniz`,
  `leftLeibniz_iff_rightLeibniz_opposite`, `rightLeibniz_iff_leftLeibniz_opposite`.
- `main.tex`, `\label{l-r}` (Definition 2.3):
  `IsSymmetricLeibnizRing`, `IsSymmetricLeibnizRing.toRightLeibnizRing`,
  `instIsSymmetricLeibnizRingOfLieRing`, `SymLeibnizWitness`,
  `SymLeibnizWitness.exists_lie_self_ne_zero`, `leibnizCenter`,
  `leibnizKernel_le_leibnizCenter`.
- `main.tex`, `\label{solvable}` (Definition 2.4):
  `IsLeibnizIdeal`, `IsLeibnizSubalgebra`, `leibnizProduct`, `leibnizDerivedSeries`,
  `idealDerivedSeries`, `IsSolvableLeibniz`, `IsSolvableIdeal`, `isSolvableIdeal_sup`,
  `leibnizRadical`, `isSolvableIdeal_leibnizRadical`, `leibnizRadical_eq_comap_radical_liezation`,
  `derivation_mem_leibnizRadical`.

## Formalization Notes

None in Section 2 (all finite-dimensionality hypotheses implicit in the paper's ambient convention
are stated explicitly on radical, Levi, and nilradical theorems).
-/

@[expose] public section

namespace Papers.arxiv_2301_13203

universe u v

/-! ### 1. Opposite Leibniz algebras, symmetric Leibniz algebras, and two-sided center -/

/-- Opposite bracket wrapper on an algebra `L`, reversing the order of multiplication:
`⁅op x, op y⁆ = op ⁅y, x⁆`. -/
structure OppositeLeibniz (L : Type u) where
  /-- Extracts the underlying element of `L` from `OppositeLeibniz L`. -/
  unop : L

namespace OppositeLeibniz

/-- Wraps an element of `L` inside `OppositeLeibniz L`. -/
def op {L : Type u} (x : L) : OppositeLeibniz L := ⟨x⟩

theorem ext {L : Type u} {x y : OppositeLeibniz L} (h : x.unop = y.unop) : x = y := by
  cases x; cases y; congr

/-- `OppositeLeibniz.unop` is injective. -/
theorem unop_injective {L : Type u} : Function.Injective (@unop L) := fun _ _ ↦ ext

@[simp, grind =] theorem unop_op {L : Type u} (x : L) : (op x).unop = x := rfl
@[simp, grind =] theorem op_unop {L : Type u} (x : OppositeLeibniz L) : op x.unop = x := rfl

/-- Zero element on `OppositeLeibniz L`. -/
instance instZero {L : Type u} [Zero L] : Zero (OppositeLeibniz L) := ⟨op 0⟩
/-- Addition on `OppositeLeibniz L`. -/
instance instAdd {L : Type u} [Add L] : Add (OppositeLeibniz L) := ⟨fun x y ↦ op (x.unop + y.unop)⟩
/-- Negation on `OppositeLeibniz L`. -/
instance instNeg {L : Type u} [Neg L] : Neg (OppositeLeibniz L) := ⟨fun x ↦ op (-x.unop)⟩
/-- Subtraction on `OppositeLeibniz L`. -/
instance instSub {L : Type u} [Sub L] : Sub (OppositeLeibniz L) := ⟨fun x y ↦ op (x.unop - y.unop)⟩
/-- Scalar multiplication on `OppositeLeibniz L`. -/
instance instSMul {R : Type u} {L : Type v} [SMul R L] : SMul R (OppositeLeibniz L) :=
  ⟨fun r x ↦ op (r • x.unop)⟩

@[simp] theorem unop_zero {L : Type u} [Zero L] : (0 : OppositeLeibniz L).unop = 0 := rfl
@[simp] theorem unop_add {L : Type u} [Add L] (x y : OppositeLeibniz L) :
    (x + y).unop = x.unop + y.unop := rfl
@[simp] theorem unop_neg {L : Type u} [Neg L] (x : OppositeLeibniz L) : (-x).unop = -x.unop := rfl
@[simp] theorem unop_sub {L : Type u} [Sub L] (x y : OppositeLeibniz L) :
    (x - y).unop = x.unop - y.unop := rfl
@[simp] theorem unop_smul {R : Type u} {L : Type v} [SMul R L] (r : R) (x : OppositeLeibniz L) :
    (r • x).unop = r • x.unop := rfl

/-- Additive commutative group structure on `OppositeLeibniz L`. -/
instance instAddCommGroup {L : Type u} [AddCommGroup L] : AddCommGroup (OppositeLeibniz L) :=
  Function.Injective.addCommGroup unop unop_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `OppositeLeibniz L`. -/
instance instModule {R : Type u} {L : Type v} [Semiring R] [AddCommGroup L] [Module R L] :
    Module R (OppositeLeibniz L) :=
  Function.Injective.module R
    { toFun := unop, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } unop_injective (fun _ _ ↦ rfl)

/-- Reversed bracket `⁅x, y⁆ = op ⁅y.unop, x.unop⁆` on `OppositeLeibniz L`. -/
instance instBracket {L : Type u} [Bracket L L] : Bracket (OppositeLeibniz L) (OppositeLeibniz L) :=
  ⟨fun x y ↦ op ⁅y.unop, x.unop⁆⟩

@[simp, grind =] theorem unop_bracket {L : Type u} [Bracket L L] (x y : OppositeLeibniz L) :
    ⁅x, y⁆.unop = ⁅y.unop, x.unop⁆ := rfl

@[simp, grind =] theorem op_bracket {L : Type u} [Bracket L L] (x y : L) :
    ⁅op x, op y⁆ = op ⁅y, x⁆ := rfl

/-- The opposite of a left Leibniz ring is a right Leibniz ring. -/
instance instRightLeibnizRing {L : Type u} [LeftLeibnizRing L] :
    RightLeibnizRing (OppositeLeibniz L) where
  add_lie _ _ _ := ext <| by simp
  lie_add _ _ _ := ext <| by simp
  lie_leibniz x y z := ext <| by
    change ⁅⁅z.unop, y.unop⁆, x.unop⁆ = ⁅z.unop, ⁅y.unop, x.unop⁆⁆ - ⁅y.unop, ⁅z.unop, x.unop⁆⁆
    rw [LeftLeibnizRing.leibniz_lie z.unop y.unop x.unop, add_sub_cancel_right]

/-- The opposite of a left Leibniz `R`-algebra is a right Leibniz `R`-algebra. -/
instance instRightLeibnizAlgebra {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] : RightLeibnizAlgebra R (OppositeLeibniz L) where
  smul_lie _ _ _ := ext <| by simp
  lie_smul _ _ _ := ext <| by simp

/-- The opposite of a right Leibniz ring is a left Leibniz ring. -/
instance instLeftLeibnizRing {L : Type u} [RightLeibnizRing L] :
    LeftLeibnizRing (OppositeLeibniz L) where
  add_lie _ _ _ := ext <| by simp
  lie_add _ _ _ := ext <| by simp
  leibniz_lie x y z := ext <| by
    change ⁅⁅z.unop, y.unop⁆, x.unop⁆ = ⁅z.unop, ⁅y.unop, x.unop⁆⁆ + ⁅⁅z.unop, x.unop⁆, y.unop⁆
    rw [RightLeibnizRing.lie_right_leibniz z.unop y.unop x.unop, add_comm]

/-- The opposite of a right Leibniz `R`-algebra is a left Leibniz `R`-algebra. -/
instance instLeftLeibnizAlgebra {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] : LeftLeibnizAlgebra R (OppositeLeibniz L) where
  smul_lie _ _ _ := ext <| by simp
  lie_smul _ _ _ := ext <| by simp

end OppositeLeibniz

/-- An additive group `L` with bracket satisfies the left Leibniz axioms if and only if
`OppositeLeibniz L` satisfies the right Leibniz axioms. -/
theorem leftLeibniz_iff_rightLeibniz_opposite {L : Type u} [AddCommGroup L] [Bracket L L] :
    ((∀ x y z : L, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆) ∧
      (∀ x y z : L, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆) ∧
      (∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆)) ↔
    ((∀ x y z : OppositeLeibniz L, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆) ∧
      (∀ x y z : OppositeLeibniz L, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆) ∧
      (∀ x y z : OppositeLeibniz L, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆)) := by
  refine ⟨fun ⟨hadd, hlie, hleib⟩ ↦ ?_, fun ⟨hadd, hlie, hleib⟩ ↦ ?_⟩
  · refine ⟨fun x y z ↦ OppositeLeibniz.ext (hlie z.unop x.unop y.unop),
      fun x y z ↦ OppositeLeibniz.ext (hadd y.unop z.unop x.unop), fun x y z ↦ ?_⟩
    apply OppositeLeibniz.ext
    change ⁅⁅z.unop, y.unop⁆, x.unop⁆ = ⁅z.unop, ⁅y.unop, x.unop⁆⁆ - ⁅y.unop, ⁅z.unop, x.unop⁆⁆
    rw [hleib z.unop y.unop x.unop, add_sub_cancel_right]
  · refine ⟨fun x y z ↦ congrArg OppositeLeibniz.unop (hlie (.op z) (.op x) (.op y)),
      fun x y z ↦ congrArg OppositeLeibniz.unop (hadd (.op y) (.op z) (.op x)), fun x y z ↦ ?_⟩
    have h0 := congrArg OppositeLeibniz.unop (hleib (.op z) (.op y) (.op x))
    change ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ at h0
    exact eq_add_of_sub_eq h0.symm

/-- An additive group `L` with bracket satisfies the right Leibniz axioms if and only if
`OppositeLeibniz L` satisfies the left Leibniz axioms. -/
theorem rightLeibniz_iff_leftLeibniz_opposite {L : Type u} [AddCommGroup L] [Bracket L L] :
    ((∀ x y z : L, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆) ∧
      (∀ x y z : L, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆) ∧
      (∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆)) ↔
    ((∀ x y z : OppositeLeibniz L, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆) ∧
      (∀ x y z : OppositeLeibniz L, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆) ∧
      (∀ x y z : OppositeLeibniz L, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆)) := by
  refine ⟨fun ⟨hadd, hlie, hleib⟩ ↦ ?_, fun ⟨hadd, hlie, hleib⟩ ↦ ?_⟩
  · refine ⟨fun x y z ↦ OppositeLeibniz.ext (hlie z.unop x.unop y.unop),
      fun x y z ↦ OppositeLeibniz.ext (hadd y.unop z.unop x.unop), fun x y z ↦ ?_⟩
    apply OppositeLeibniz.ext
    change ⁅⁅z.unop, y.unop⁆, x.unop⁆ = ⁅z.unop, ⁅y.unop, x.unop⁆⁆ + ⁅⁅z.unop, x.unop⁆, y.unop⁆
    exact eq_add_of_sub_eq (hleib z.unop y.unop x.unop).symm
  · refine ⟨fun x y z ↦ congrArg OppositeLeibniz.unop (hlie (.op z) (.op x) (.op y)),
      fun x y z ↦ congrArg OppositeLeibniz.unop (hadd (.op y) (.op z) (.op x)), fun x y z ↦ ?_⟩
    have h0 := congrArg OppositeLeibniz.unop (hleib (.op z) (.op y) (.op x))
    change ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ + ⁅⁅x, z⁆, y⁆ at h0
    exact eq_sub_of_add_eq h0.symm

/-- A left Leibniz ring is *symmetric* if it also satisfies the right Leibniz derivation identity
`⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ + ⁅x, ⁅y, z⁆⁆`. -/
class IsSymmetricLeibnizRing (L : Type u) [LeftLeibnizRing L] : Prop where
  /-- Right multiplication by any element is a derivation of the bracket. -/
  right_leibniz_lie : ∀ x y z : L, ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ + ⁅x, ⁅y, z⁆⁆

@[simp, grind =] theorem isSymmetricLeibnizRing_iff (L : Type u) [LeftLeibnizRing L] :
    IsSymmetricLeibnizRing L ↔ ∀ x y z : L, ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ + ⁅x, ⁅y, z⁆⁆ :=
  ⟨fun h ↦ h.right_leibniz_lie, fun h ↦ ⟨h⟩⟩

namespace IsSymmetricLeibnizRing

/-- Promotes a symmetric left Leibniz ring to a `RightLeibnizRing` sharing the same additive group
and bracket. -/
@[instance_reducible]
def toRightLeibnizRing (L : Type u) [LeftLeibnizRing L] [IsSymmetricLeibnizRing L] :
    RightLeibnizRing L where
  toAddCommGroup := LeftLeibnizRing.toAddCommGroup
  toBracket := LeftLeibnizRing.toBracket
  add_lie := LeftLeibnizRing.add_lie
  lie_add := LeftLeibnizRing.lie_add
  lie_leibniz x y z := eq_sub_of_add_eq' (right_leibniz_lie x y z).symm

/-- Promotes a symmetric left Leibniz `R`-algebra to a `RightLeibnizAlgebra R` sharing the same
`R`-module structure. -/
@[instance_reducible]
def toRightLeibnizAlgebra (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] [IsSymmetricLeibnizRing L] :
    @RightLeibnizAlgebra R L _ (toRightLeibnizRing L) :=
  let _ := toRightLeibnizRing L
  { toModule := LeftLeibnizAlgebra.toModule
    smul_lie := LeftLeibnizAlgebra.smul_lie
    lie_smul := LeftLeibnizAlgebra.lie_smul }

end IsSymmetricLeibnizRing

/-- Every Lie ring is automatically a symmetric Leibniz ring. -/
instance instIsSymmetricLeibnizRingOfLieRing {L : Type u} [LieRing L] :
    IsSymmetricLeibnizRing L where
  right_leibniz_lie x y z := by
    have h := leibniz_lie x y z
    rw [← lie_skew y ⁅x, z⁆, ← sub_eq_add_neg] at h
    exact eq_add_of_sub_eq' h.symm

section SymmetricIdentities

variable {L : Type u} [LeftLeibnizRing L]

/-- In any left Leibniz ring, symmetrized brackets `⁅x, y⁆ + ⁅y, x⁆` annihilate `L` from the
left. -/
theorem lie_add_swap_lie (x y z : L) : ⁅⁅x, y⁆ + ⁅y, x⁆, z⁆ = 0 := by
  have h1 := eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie x y z).symm
  have h2 := eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie y x z).symm
  rw [LeftLeibnizRing.add_lie, h1, h2]; abel

variable [IsSymmetricLeibnizRing L]

/-- In a symmetric Leibniz ring, diagonal brackets `⁅x, x⁆` annihilate `L` from the right as well
as from the left. -/
@[simp] theorem lie_lie_self_of_isSymmetric (z x : L) : ⁅z, ⁅x, x⁆⁆ = 0 := by
  let _ := IsSymmetricLeibnizRing.toRightLeibnizRing L
  exact RightLeibnizRing.lie_lie_self z x

/-- In a symmetric Leibniz ring, symmetrized brackets `⁅x, y⁆ + ⁅y, x⁆` annihilate `L` from the
right as well as from the left. -/
theorem lie_lie_add_swap_of_isSymmetric (z x y : L) : ⁅z, ⁅x, y⁆ + ⁅y, x⁆⁆ = 0 := by
  let _ := IsSymmetricLeibnizRing.toRightLeibnizRing L
  exact RightLeibnizRing.lie_lie_add_swap z x y

end SymmetricIdentities

/-- The two-sided center `{ z ∈ L | ∀ x : L, ⁅z, x⁆ = 0 ∧ ⁅x, z⁆ = 0 }` of a left Leibniz
`R`-algebra `L`. -/
def leibnizCenter (R L : Type*) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    Submodule R L where
  carrier := { z : L | ∀ x : L, ⁅z, x⁆ = 0 ∧ ⁅x, z⁆ = 0 }
  zero_mem' x := ⟨LeftLeibnizRing.zero_lie x, LeftLeibnizRing.lie_zero x⟩
  add_mem' ha hb x := by simp [(ha x).1, (ha x).2, (hb x).1, (hb x).2]
  smul_mem' r _ ha x := by simp [(ha x).1, (ha x).2]

/-- Carrier characterization of `leibnizCenter R L`. -/
theorem leibnizCenter_def (R L : Type*) [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] :
    (leibnizCenter R L : Set L) = { z : L | ∀ x : L, ⁅z, x⁆ = 0 ∧ ⁅x, z⁆ = 0 } := rfl

@[simp, grind =] theorem mem_leibnizCenter_iff {R L : Type*} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] {z : L} :
    z ∈ leibnizCenter R L ↔ ∀ x : L, ⁅z, x⁆ = 0 ∧ ⁅x, z⁆ = 0 := Iff.rfl

/-- In a symmetric Leibniz `R`-algebra, the Leibniz kernel `LeftLeibnizAlgebra.leibnizKernel R L`
lies inside the two-sided center `leibnizCenter R L`. -/
theorem leibnizKernel_le_leibnizCenter (R L : Type*) [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] [IsSymmetricLeibnizRing L] :
    LeftLeibnizAlgebra.leibnizKernel R L ≤ leibnizCenter R L := by
  rw [LeftLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact fun y ↦ ⟨LeftLeibnizRing.lie_self_lie x y, lie_lie_self_of_isSymmetric y x⟩

/-- Concrete two-dimensional symmetric Leibniz algebra `R × R` with bracket
`⁅(a, b), (c, d)⁆ = (0, a * c)`, witnessing that symmetric Leibniz algebras need not be Lie
algebras. -/
structure SymLeibnizWitness (R : Type u) where
  /-- Underlying pair in `R × R`. -/
  val : R × R

namespace SymLeibnizWitness

theorem ext {R : Type u} {x y : SymLeibnizWitness R} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- `SymLeibnizWitness.val` is injective. -/
theorem val_injective {R : Type u} : Function.Injective (@val R) := fun _ _ ↦ ext

section Operations

variable {R : Type u} [CommRing R]

/-- Zero element of `SymLeibnizWitness R`. -/
instance instZero : Zero (SymLeibnizWitness R) := ⟨⟨0⟩⟩
/-- Addition on `SymLeibnizWitness R`. -/
instance instAdd : Add (SymLeibnizWitness R) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `SymLeibnizWitness R`. -/
instance instNeg : Neg (SymLeibnizWitness R) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `SymLeibnizWitness R`. -/
instance instSub : Sub (SymLeibnizWitness R) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Scalar multiplication on `SymLeibnizWitness R`. -/
instance instSMul {S : Type*} [SMul S (R × R)] : SMul S (SymLeibnizWitness R) :=
  ⟨fun s x ↦ ⟨s • x.val⟩⟩

/-- Additive commutative group structure on `SymLeibnizWitness R`. -/
instance instAddCommGroup : AddCommGroup (SymLeibnizWitness R) :=
  Function.Injective.addCommGroup val val_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `SymLeibnizWitness R`. -/
instance instModule : Module R (SymLeibnizWitness R) :=
  Function.Injective.module R
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } val_injective (fun _ _ ↦ rfl)

/-- Bracket `⁅(a, b), (c, d)⁆ = (0, a * c)` on `SymLeibnizWitness R`. -/
instance instBracket : Bracket (SymLeibnizWitness R) (SymLeibnizWitness R) :=
  ⟨fun x y ↦ ⟨(0, x.val.1 * y.val.1)⟩⟩

@[simp, grind =] theorem val_bracket (x y : SymLeibnizWitness R) :
    ⁅x, y⁆.val = (0, x.val.1 * y.val.1) := rfl

/-- Left Leibniz ring structure on `SymLeibnizWitness R`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (SymLeibnizWitness R) where
  add_lie _ _ _ := ext <| Prod.ext (zero_add (0 : R)).symm (add_mul _ _ _)
  lie_add _ _ _ := ext <| Prod.ext (zero_add (0 : R)).symm (mul_add _ _ _)
  leibniz_lie _ _ _ := ext <| Prod.ext (zero_add (0 : R)).symm <| by
    change _ * 0 = 0 * _ + _ * 0; simp

/-- Left Leibniz `R`-algebra structure on `SymLeibnizWitness R`. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra R (SymLeibnizWitness R) where
  smul_lie _ _ _ := ext <| Prod.ext (mul_zero _).symm (mul_assoc _ _ _)
  lie_smul _ _ _ := ext <| Prod.ext (mul_zero _).symm (mul_left_comm _ _ _)

/-- `SymLeibnizWitness R` is a symmetric Leibniz ring. -/
instance instIsSymmetricLeibnizRing : IsSymmetricLeibnizRing (SymLeibnizWitness R) where
  right_leibniz_lie _ _ _ := ext <| Prod.ext (zero_add (0 : R)).symm <| by
    change 0 * _ = 0 * _ + _ * 0; simp

end Operations

/-- Over `ℂ`, `SymLeibnizWitness ℂ` is a symmetric Leibniz algebra whose bracket is not alternating
(`∃ x, ⁅x, x⁆ ≠ 0`), proving the converse of `LieRing → IsSymmetricLeibnizRing` fails. -/
theorem exists_lie_self_ne_zero : ∃ x : SymLeibnizWitness ℂ, ⁅x, x⁆ ≠ 0 :=
  ⟨⟨(1, 0)⟩, fun h ↦ by
    have h2 := congrArg (fun z : SymLeibnizWitness ℂ ↦ z.val.2) h
    change (1 : ℂ) * 1 = 0 at h2; simp at h2⟩

end SymLeibnizWitness

/-! ### 2. Subalgebras, two-sided ideals, derived series, and solvable radical -/

section IdealsAndSolvable

variable (R : Type u) {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- A submodule `S` of a left Leibniz `R`-algebra `L` is a *Leibniz subalgebra* if it is closed
under the bracket operation. -/
def IsLeibnizSubalgebra (S : Submodule R L) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S

@[simp, grind =] theorem isLeibnizSubalgebra_iff {S : Submodule R L} :
    IsLeibnizSubalgebra R S ↔ ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S := Iff.rfl

/-- A submodule `I` of a left Leibniz `R`-algebra `L` is a *two-sided Leibniz ideal* if
`⁅x, y⁆ ∈ I` and `⁅y, x⁆ ∈ I` for all `x : L` and `y ∈ I`. -/
def IsLeibnizIdeal (I : Submodule R L) : Prop :=
  ∀ x : L, ∀ y ∈ I, ⁅x, y⁆ ∈ I ∧ ⁅y, x⁆ ∈ I

@[simp, grind =] theorem isLeibnizIdeal_iff {I : Submodule R L} :
    IsLeibnizIdeal R I ↔ ∀ x : L, ∀ y ∈ I, ⁅x, y⁆ ∈ I ∧ ⁅y, x⁆ ∈ I := Iff.rfl

/-- The `R`-submodule of `L` spanned by all products `⁅x, y⁆` with `x ∈ I` and `y ∈ J`. -/
def leibnizProduct (I J : Submodule R L) : Submodule R L :=
  Submodule.span R { z : L | ∃ x ∈ I, ∃ y ∈ J, ⁅x, y⁆ = z }

/-- Unfolded span formula for `leibnizProduct R I J`. -/
theorem leibnizProduct_def (I J : Submodule R L) :
    leibnizProduct R I J = Submodule.span R { z : L | ∃ x ∈ I, ∃ y ∈ J, ⁅x, y⁆ = z } := rfl

/-- Derived series of a submodule `I`: `I^{(0)} = I` and `I^{(k+1)} = I^{(k)} · I^{(k)}`. -/
def idealDerivedSeries (I : Submodule R L) : ℕ → Submodule R L
  | 0 => I
  | k + 1 => leibnizProduct R (idealDerivedSeries I k) (idealDerivedSeries I k)

variable (L) in
/-- Derived series of a left Leibniz `R`-algebra `L`: `L^{(0)} = ⊤` and
`L^{(k+1)} = L^{(k)} · L^{(k)}`. -/
def leibnizDerivedSeries : ℕ → Submodule R L :=
  idealDerivedSeries R ⊤

/-- A submodule `I` is solvable if `idealDerivedSeries R I r = ⊥` for some `r : ℕ`. -/
def IsSolvableIdeal (I : Submodule R L) : Prop :=
  ∃ r : ℕ, idealDerivedSeries R I r = ⊥

@[simp, grind =] theorem isSolvableIdeal_iff {I : Submodule R L} :
    IsSolvableIdeal R I ↔ ∃ r : ℕ, idealDerivedSeries R I r = ⊥ := Iff.rfl

variable (L) in
/-- A left Leibniz `R`-algebra `L` is *solvable* if `leibnizDerivedSeries R L r = ⊥` for some
`r : ℕ`. -/
def IsSolvableLeibniz : Prop :=
  ∃ r : ℕ, leibnizDerivedSeries R L r = ⊥

@[simp, grind =] theorem isSolvableLeibniz_iff :
    IsSolvableLeibniz R L ↔ ∃ r : ℕ, leibnizDerivedSeries R L r = ⊥ := Iff.rfl

variable (L) in
/-- The solvable radical `Rad(L)` of a left Leibniz `R`-algebra `L`, defined as the supremum of
all solvable two-sided ideals of `L`. -/
def leibnizRadical : Submodule R L :=
  sSup { I : Submodule R L | IsLeibnizIdeal R I ∧ IsSolvableIdeal R I }

/-- Unfolded definition of `leibnizRadical R L`. -/
theorem leibnizRadical_def :
    leibnizRadical R L = sSup { I : Submodule R L | IsLeibnizIdeal R I ∧ IsSolvableIdeal R I } :=
  rfl

variable {R}

namespace IsLeibnizSubalgebra

/-- Induced `LeftLeibnizRing` structure on a Leibniz subalgebra `S ≤ L`. -/
@[instance_reducible]
def toLeftLeibnizRing {S : Submodule R L} (hS : IsLeibnizSubalgebra R S) :
    LeftLeibnizRing S where
  toAddCommGroup := S.addCommGroup
  bracket x y := ⟨⁅(x : L), (y : L)⁆, hS x x.2 y y.2⟩
  add_lie x y z := Subtype.ext (LeftLeibnizRing.add_lie (x : L) (y : L) (z : L))
  lie_add x y z := Subtype.ext (LeftLeibnizRing.lie_add (x : L) (y : L) (z : L))
  leibniz_lie x y z := Subtype.ext (LeftLeibnizRing.leibniz_lie (x : L) (y : L) (z : L))

/-- Induced `LeftLeibnizAlgebra R` structure on a Leibniz subalgebra `S ≤ L`. -/
@[instance_reducible]
def toLeftLeibnizAlgebra {S : Submodule R L} (hS : IsLeibnizSubalgebra R S) :
    @LeftLeibnizAlgebra R S _ hS.toLeftLeibnizRing :=
  let _ := hS.toLeftLeibnizRing
  { toModule := S.module
    smul_lie := fun r x y ↦ Subtype.ext (LeftLeibnizAlgebra.smul_lie r (x : L) (y : L))
    lie_smul := fun r x y ↦ Subtype.ext (LeftLeibnizAlgebra.lie_smul r (x : L) (y : L)) }

/-- Induced `LieRing` structure on a Leibniz subalgebra `S ≤ L` whose diagonal brackets vanish. -/
@[instance_reducible]
def toLieRing {S : Submodule R L} (hS : IsLeibnizSubalgebra R S) (hLie : ∀ x ∈ S, ⁅x, x⁆ = 0) :
    LieRing S where
  toAddCommGroup := S.addCommGroup
  bracket x y := ⟨⁅(x : L), (y : L)⁆, hS x x.2 y y.2⟩
  add_lie x y z := Subtype.ext (LeftLeibnizRing.add_lie (x : L) (y : L) (z : L))
  lie_add x y z := Subtype.ext (LeftLeibnizRing.lie_add (x : L) (y : L) (z : L))
  lie_self x := Subtype.ext (hLie x x.2)
  leibniz_lie x y z := Subtype.ext (LeftLeibnizRing.leibniz_lie (x : L) (y : L) (z : L))

/-- Induced `LieAlgebra R` structure on a Leibniz subalgebra `S ≤ L` whose diagonal brackets
vanish. -/
@[instance_reducible]
def toLieAlgebra {S : Submodule R L} (hS : IsLeibnizSubalgebra R S)
    (hLie : ∀ x ∈ S, ⁅x, x⁆ = 0) :
    @LieAlgebra R S _ (hS.toLieRing hLie) :=
  let _ := hS.toLieRing hLie
  { toModule := S.module
    lie_smul := fun r x y ↦ Subtype.ext (LeftLeibnizAlgebra.lie_smul r (x : L) (y : L)) }

end IsLeibnizSubalgebra

theorem IsLeibnizIdeal.lie_mem_right {I : Submodule R L} (hI : IsLeibnizIdeal R I) (x : L)
    {y : L} (hy : y ∈ I) : ⁅x, y⁆ ∈ I := (hI x y hy).1

theorem IsLeibnizIdeal.lie_mem_left {I : Submodule R L} (hI : IsLeibnizIdeal R I) {y : L}
    (hy : y ∈ I) (x : L) : ⁅y, x⁆ ∈ I := (hI x y hy).2

theorem IsLeibnizIdeal.isLeibnizSubalgebra {I : Submodule R L} (hI : IsLeibnizIdeal R I) :
    IsLeibnizSubalgebra R I := fun x _ _ hy ↦ hI.lie_mem_right x hy

theorem isLeibnizIdeal_bot : IsLeibnizIdeal R (⊥ : Submodule R L) := by
  intro x y hy; rw [(Submodule.mem_bot R).mp hy]; simp

theorem isLeibnizIdeal_top : IsLeibnizIdeal R (⊤ : Submodule R L) :=
  fun _ _ _ ↦ ⟨Submodule.mem_top, Submodule.mem_top⟩

theorem isLeibnizIdeal_sup {I J : Submodule R L} (hI : IsLeibnizIdeal R I)
    (hJ : IsLeibnizIdeal R J) : IsLeibnizIdeal R (I ⊔ J) := by
  intro x y hy
  rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
  rw [LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie]
  exact ⟨Submodule.add_mem_sup (hI.lie_mem_right x hu) (hJ.lie_mem_right x hv),
    Submodule.add_mem_sup (hI.lie_mem_left hu x) (hJ.lie_mem_left hv x)⟩

theorem isLeibnizIdeal_sSup {S : Set (Submodule R L)} (hS : ∀ I ∈ S, IsLeibnizIdeal R I) :
    IsLeibnizIdeal R (sSup S) := by
  intro x y hy
  have hy' : y ∈ ⨆ I : S, (I : Submodule R L) := by
    rw [sSup_eq_iSup] at hy; rwa [iSup_subtype]
  refine ⟨?_, ?_⟩
  · refine Submodule.iSup_induction (fun I : S ↦ (I : Submodule R L))
      (motive := fun z ↦ ⁅x, z⁆ ∈ sSup S) hy'
      (fun I z hz ↦ le_sSup I.2 ((hS I I.2).lie_mem_right x hz)) (by simp)
      (fun _ _ ha hb ↦ by rw [LeftLeibnizRing.lie_add]; exact add_mem ha hb)
  · refine Submodule.iSup_induction (fun I : S ↦ (I : Submodule R L))
      (motive := fun z ↦ ⁅z, x⁆ ∈ sSup S) hy'
      (fun I z hz ↦ le_sSup I.2 ((hS I I.2).lie_mem_left hz x)) (by simp)
      (fun _ _ ha hb ↦ by rw [LeftLeibnizRing.add_lie]; exact add_mem ha hb)

/-- The Leibniz kernel `LeftLeibnizAlgebra.leibnizKernel R L` is a two-sided ideal of `L`. -/
theorem isLeibnizIdeal_leibnizKernel :
    IsLeibnizIdeal R (LeftLeibnizAlgebra.leibnizKernel R L) := by
  intro x y hy
  refine ⟨LeftLeibnizAlgebra.lie_mem_leibnizKernel_right x hy, ?_⟩
  rw [LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hy x]; exact Submodule.zero_mem _

theorem lie_mem_leibnizProduct {I J : Submodule R L} {x y : L} (hx : x ∈ I) (hy : y ∈ J) :
    ⁅x, y⁆ ∈ leibnizProduct R I J :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem leibnizProduct_le_iff {I J K : Submodule R L} :
    leibnizProduct R I J ≤ K ↔ ∀ x ∈ I, ∀ y ∈ J, ⁅x, y⁆ ∈ K := by
  rw [leibnizProduct_def, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩,
    fun h _ ⟨x, hx, y, hy, heq⟩ ↦ heq ▸ h x hx y hy⟩

theorem leibnizProduct_mono {I₁ I₂ J₁ J₂ : Submodule R L} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    leibnizProduct R I₁ J₁ ≤ leibnizProduct R I₂ J₂ :=
  leibnizProduct_le_iff.mpr fun _ hx _ hy ↦ lie_mem_leibnizProduct (hI hx) (hJ hy)

@[simp] theorem leibnizProduct_bot_left (J : Submodule R L) : leibnizProduct R ⊥ J = ⊥ :=
  le_bot_iff.mp <| leibnizProduct_le_iff.mpr fun x hx _ _ ↦ by
    rw [(Submodule.mem_bot R).mp hx, LeftLeibnizRing.zero_lie]; exact Submodule.zero_mem _

@[simp] theorem leibnizProduct_bot_right (I : Submodule R L) : leibnizProduct R I ⊥ = ⊥ :=
  le_bot_iff.mp <| leibnizProduct_le_iff.mpr fun _ _ y hy ↦ by
    rw [(Submodule.mem_bot R).mp hy, LeftLeibnizRing.lie_zero]; exact Submodule.zero_mem _

theorem leibnizProduct_sup_left (I₁ I₂ J : Submodule R L) :
    leibnizProduct R (I₁ ⊔ I₂) J = leibnizProduct R I₁ J ⊔ leibnizProduct R I₂ J := by
  refine le_antisymm (leibnizProduct_le_iff.mpr fun x hx y hy ↦ ?_)
    (sup_le (leibnizProduct_mono le_sup_left le_rfl) (leibnizProduct_mono le_sup_right le_rfl))
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
  rw [LeftLeibnizRing.add_lie]
  exact Submodule.add_mem_sup (lie_mem_leibnizProduct hu hy) (lie_mem_leibnizProduct hv hy)

theorem leibnizProduct_sup_right (I J₁ J₂ : Submodule R L) :
    leibnizProduct R I (J₁ ⊔ J₂) = leibnizProduct R I J₁ ⊔ leibnizProduct R I J₂ := by
  refine le_antisymm (leibnizProduct_le_iff.mpr fun x hx y hy ↦ ?_)
    (sup_le (leibnizProduct_mono le_rfl le_sup_left) (leibnizProduct_mono le_rfl le_sup_right))
  rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
  rw [LeftLeibnizRing.lie_add]
  exact Submodule.add_mem_sup (lie_mem_leibnizProduct hx hu) (lie_mem_leibnizProduct hx hv)

/-- If `I` is a two-sided ideal of `L`, then `leibnizProduct R I I` is also a two-sided ideal of
`L`. -/
theorem isLeibnizIdeal_leibnizProduct_self {I : Submodule R L} (hI : IsLeibnizIdeal R I) :
    IsLeibnizIdeal R (leibnizProduct R I I) := by
  intro x z hz
  refine ⟨?_, ?_⟩
  · induction hz using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨u, hu, v, hv, rfl⟩
      rw [LeftLeibnizRing.leibniz_lie]
      exact add_mem (lie_mem_leibnizProduct (hI.lie_mem_right x hu) hv)
        (lie_mem_leibnizProduct hu (hI.lie_mem_right x hv))
    | zero => simp
    | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact add_mem ha hb
    | smul r _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha
  · induction hz using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨u, hu, v, hv, rfl⟩
      rw [eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie u v x).symm]
      exact sub_mem (lie_mem_leibnizProduct hu (hI.lie_mem_left hv x))
        (lie_mem_leibnizProduct hv (hI.lie_mem_left hu x))
    | zero => simp
    | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie]; exact add_mem ha hb
    | smul r _ _ ha => rw [LeftLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha

@[simp] theorem idealDerivedSeries_zero (I : Submodule R L) : idealDerivedSeries R I 0 = I := rfl
@[simp] theorem idealDerivedSeries_succ (I : Submodule R L) (k : ℕ) :
    idealDerivedSeries R I (k + 1) =
      leibnizProduct R (idealDerivedSeries R I k) (idealDerivedSeries R I k) := rfl
@[simp] theorem leibnizDerivedSeries_zero : leibnizDerivedSeries R L 0 = ⊤ := rfl
@[simp] theorem leibnizDerivedSeries_succ (k : ℕ) :
    leibnizDerivedSeries R L (k + 1) =
      leibnizProduct R (leibnizDerivedSeries R L k) (leibnizDerivedSeries R L k) := rfl

theorem idealDerivedSeries_mono {I J : Submodule R L} (h : I ≤ J) (k : ℕ) :
    idealDerivedSeries R I k ≤ idealDerivedSeries R J k := by
  induction k with
  | zero => exact h
  | succ _ ih => exact leibnizProduct_mono ih ih

theorem idealDerivedSeries_add (I : Submodule R L) (a b : ℕ) :
    idealDerivedSeries R I (a + b) = idealDerivedSeries R (idealDerivedSeries R I b) a := by
  induction a with
  | zero => simp
  | succ _ ih => rw [Nat.succ_add, idealDerivedSeries_succ, idealDerivedSeries_succ, ih]

/-- For a two-sided ideal `I` and any submodule `J`, `(I ⊔ J)^{(k)} ≤ I ⊔ J^{(k)}`. -/
theorem idealDerivedSeries_sup_le {I : Submodule R L} (hI : IsLeibnizIdeal R I)
    (J : Submodule R L) (k : ℕ) :
    idealDerivedSeries R (I ⊔ J) k ≤ I ⊔ idealDerivedSeries R J k := by
  induction k with
  | zero => exact le_rfl
  | succ _ ih =>
    rw [idealDerivedSeries_succ, idealDerivedSeries_succ]
    refine (leibnizProduct_mono ih ih).trans (leibnizProduct_le_iff.mpr fun x hx y hy ↦ ?_)
    rcases Submodule.mem_sup.mp hx with ⟨i₁, hi₁, j₁, hj₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨i₂, hi₂, j₂, hj₂, rfl⟩
    rw [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add]
    exact add_mem
      (add_mem (Submodule.mem_sup_left (hI.lie_mem_right i₁ hi₂))
        (Submodule.mem_sup_left (hI.lie_mem_left hi₁ j₂)))
      (add_mem (Submodule.mem_sup_left (hI.lie_mem_right j₁ hi₂))
        (Submodule.mem_sup_right (lie_mem_leibnizProduct hj₁ hj₂)))

/-- The sum `I ⊔ J` of a solvable two-sided ideal `I` and a solvable submodule `J` is solvable. -/
theorem isSolvableIdeal_sup {I J : Submodule R L} (hI_id : IsLeibnizIdeal R I)
    (hI : IsSolvableIdeal R I) (hJ : IsSolvableIdeal R J) :
    IsSolvableIdeal R (I ⊔ J) := by
  rcases hI with ⟨r, hr⟩; rcases hJ with ⟨s, hs⟩
  refine ⟨r + s, le_bot_iff.mp ?_⟩
  rw [idealDerivedSeries_add]
  have hle : idealDerivedSeries R (I ⊔ J) s ≤ I := by
    simpa [hs] using idealDerivedSeries_sup_le hI_id J s
  exact (idealDerivedSeries_mono hle r).trans hr.le

/-- `leibnizRadical R L` is always a two-sided ideal of `L`. -/
theorem isLeibnizIdeal_leibnizRadical : IsLeibnizIdeal R (leibnizRadical R L) :=
  isLeibnizIdeal_sSup fun _ h ↦ h.1

theorem le_leibnizRadical {I : Submodule R L} (hI : IsLeibnizIdeal R I)
    (hSolv : IsSolvableIdeal R I) : I ≤ leibnizRadical R L := le_sSup ⟨hI, hSolv⟩

/-- `LeftLeibnizAlgebra.leibnizKernel R L` is abelian, hence solvable, and lies inside
`leibnizRadical R L`. -/
theorem leibnizKernel_le_leibnizRadical :
    LeftLeibnizAlgebra.leibnizKernel R L ≤ leibnizRadical R L :=
  le_leibnizRadical isLeibnizIdeal_leibnizKernel ⟨1, le_bot_iff.mp <|
    leibnizProduct_le_iff.mpr fun _ hx y _ ↦ by
      rw [LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hx y]; exact Submodule.zero_mem _⟩

end IdealsAndSolvable

section FiniteDimensionalRadical

variable (K L : Type*) [Field K] [LeftLeibnizRing L] [LeftLeibnizAlgebra K L]
  [FiniteDimensional K L]

/-- In a finite-dimensional left Leibniz `K`-algebra, `leibnizRadical K L` is itself a solvable
two-sided ideal, hence the unique maximum solvable two-sided ideal of `L`. -/
theorem isSolvableIdeal_leibnizRadical : IsSolvableIdeal K (leibnizRadical K L) := by
  let S : Set (Submodule K L) := { I : Submodule K L | IsLeibnizIdeal K I ∧ IsSolvableIdeal K I }
  have hne : S.Nonempty := ⟨⊥, isLeibnizIdeal_bot, ⟨0, rfl⟩⟩
  obtain ⟨M, hMS, hmax⟩ := WellFounded.has_min (isNoetherian_iff.mp inferInstance) S hne
  have heq : leibnizRadical K L = M := by
    refine le_antisymm (sSup_le fun I hIS ↦ ?_) (le_sSup hMS)
    have hsup : M ⊔ I ∈ S :=
      ⟨isLeibnizIdeal_sup hMS.1 hIS.1, isSolvableIdeal_sup hMS.1 hMS.2 hIS.2⟩
    exact le_sup_right.trans (eq_of_le_of_not_lt le_sup_left (hmax (M ⊔ I) hsup)).symm.le
  exact heq ▸ hMS.2

/-- A two-sided ideal of a finite-dimensional left Leibniz `K`-algebra is solvable if and only if
it is contained in `leibnizRadical K L`. -/
theorem isSolvableIdeal_iff_le_leibnizRadical {I : Submodule K L} (hI : IsLeibnizIdeal K I) :
    IsSolvableIdeal K I ↔ I ≤ leibnizRadical K L :=
  ⟨le_leibnizRadical hI, fun hle ↦ by
    rcases isSolvableIdeal_leibnizRadical K L with ⟨r, hr⟩
    exact ⟨r, le_bot_iff.mp ((idealDerivedSeries_mono hle r).trans hr.le)⟩⟩

/-- In a finite-dimensional left Leibniz `K`-algebra, `leibnizRadical K L` equals the preimage of
`LieAlgebra.radical K (LeftLeibnizAlgebra.Liezation K L)` under `mkLiezation K L`. -/
theorem leibnizRadical_eq_comap_radical_liezation :
    leibnizRadical K L =
      (LieAlgebra.radical K (LeftLeibnizAlgebra.Liezation K L)).toSubmodule.comap
        (LeftLeibnizAlgebra.mkLiezation K L).toLinearMap := by
  let π := LeftLeibnizAlgebra.mkLiezation K L
  have hπ_surj : Function.Surjective π := LeftLeibnizAlgebra.mkLiezation_surjective K L
  refine le_antisymm (sSup_le ?_) ?_
  · rintro I ⟨hI_id, r, hr⟩
    let J : LieIdeal K (LeftLeibnizAlgebra.Liezation K L) :=
      { I.map π.toLinearMap with
        lie_mem := by
          rintro q _ ⟨y, hy, rfl⟩
          obtain ⟨x, rfl⟩ := hπ_surj q
          exact ⟨⁅x, y⁆, hI_id.lie_mem_right x hy, π.map_lie x y⟩ }
    have hds : ∀ k : ℕ,
        (LieAlgebra.derivedSeriesOfIdeal K (LeftLeibnizAlgebra.Liezation K L) k J).toSubmodule ≤
          (idealDerivedSeries K I k).map π.toLinearMap := by
      intro k; induction k with
      | zero => exact le_rfl
      | succ _ ih =>
        rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
          Submodule.span_le]
        rintro _ ⟨u, hu, v, hv, rfl⟩
        rcases ih hu with ⟨a, ha, rfl⟩; rcases ih hv with ⟨b, hb, rfl⟩
        exact ⟨⁅a, b⁆, lie_mem_leibnizProduct ha hb, π.map_lie a b⟩
    have hJ_solv : LieAlgebra.IsSolvable J :=
      LieAlgebra.IsSolvable.mk (R := K) (k := r) <|
        (LieIdeal.derivedSeries_eq_bot_iff J r).mpr <|
          (LieSubmodule.toSubmodule_eq_bot _).mp <| le_bot_iff.mp ((hds r).trans (by simp [hr]))
    have hJ_rad : J ≤ LieAlgebra.radical K (LeftLeibnizAlgebra.Liezation K L) := le_sSup hJ_solv
    exact fun x hx ↦ hJ_rad ⟨x, hx, rfl⟩
  · let J := LieAlgebra.radical K (LeftLeibnizAlgebra.Liezation K L)
    let I : Submodule K L := J.toSubmodule.comap π.toLinearMap
    have hI_id : IsLeibnizIdeal K I := by
      intro x y hy
      rw [Submodule.mem_comap, LieSubmodule.mem_toSubmodule] at hy ⊢
      refine ⟨by change π ⁅x, y⁆ ∈ J; rw [π.map_lie]; exact J.lie_mem hy, ?_⟩
      change π ⁅y, x⁆ ∈ J
      rw [π.map_lie, ← lie_skew (π y) (π x)]
      exact J.neg_mem (J.lie_mem hy)
    obtain ⟨k, hk⟩ := (LieAlgebra.radicalIsSolvable K (LeftLeibnizAlgebra.Liezation K L)).solvable
      (R := K)
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
    have hmap_le : ∀ m : ℕ, (idealDerivedSeries K I m).map π.toLinearMap ≤
        (LieAlgebra.derivedSeriesOfIdeal K _ m J).toSubmodule := by
      intro m; induction m with
      | zero => exact Submodule.map_comap_le (f := π.toLinearMap) (q := J.toSubmodule)
      | succ _ ih =>
        rw [idealDerivedSeries_succ, Submodule.map_le_iff_le_comap, leibnizProduct_le_iff]
        intro a ha b hb
        rw [Submodule.mem_comap, LeibnizHom.coe_toLinearMap, π.map_lie,
          LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeriesOfIdeal_succ]
        exact LieSubmodule.lie_mem_lie (ih ⟨a, ha, rfl⟩) (ih ⟨b, hb, rfl⟩)
    have hle_ker : idealDerivedSeries K I k ≤ LeftLeibnizAlgebra.leibnizKernel K L := fun z hz ↦ by
      have hz0 : π z ∈ (LieAlgebra.derivedSeriesOfIdeal K _ k J).toSubmodule :=
        hmap_le k ⟨z, hz, rfl⟩
      rw [hk, LieSubmodule.bot_toSubmodule] at hz0
      exact LeftLeibnizAlgebra.mkLiezation_eq_zero_iff.mp ((Submodule.mem_bot K).mp hz0)
    exact le_leibnizRadical hI_id ⟨k + 1, le_bot_iff.mp <|
      (leibnizProduct_mono hle_ker hle_ker).trans
        (leibnizProduct_le_iff.mpr fun _ ha b _ ↦ by
          rw [LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel ha b]
          exact Submodule.zero_mem _)⟩

variable {K L}

/-- Over a field of characteristic zero, the solvable radical `leibnizRadical K L` of a
finite-dimensional left Leibniz `K`-algebra is invariant under every derivation `D : L →ₗ[K] L`. -/
theorem derivation_mem_leibnizRadical [CharZero K] (D : L →ₗ[K] L)
    (hD : ∀ x y : L, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) {x : L}
    (hx : x ∈ leibnizRadical K L) : D x ∈ leibnizRadical K L := by
  have hD_ker : ∀ u ∈ LeftLeibnizAlgebra.leibnizKernel K L,
      D u ∈ LeftLeibnizAlgebra.leibnizKernel K L := by
    intro u hu
    rw [LeftLeibnizAlgebra.leibnizKernel_def] at hu
    induction hu using Submodule.span_induction with
    | mem _ ha =>
      rcases ha with ⟨z, rfl⟩
      rw [hD z z]; exact LeftLeibnizAlgebra.lie_add_swap_mem_leibnizKernel (D z) z
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  let kerL := LeftLeibnizAlgebra.leibnizKernel K L
  let D_bar : LieDerivation K (LeftLeibnizAlgebra.Liezation K L)
      (LeftLeibnizAlgebra.Liezation K L) :=
    { toLinearMap := Submodule.mapQ kerL kerL D hD_ker
      leibniz' := fun q₁ q₂ ↦ by
        obtain ⟨a, rfl⟩ := LeftLeibnizAlgebra.mkLiezation_surjective K L q₁
        obtain ⟨b, rfl⟩ := LeftLeibnizAlgebra.mkLiezation_surjective K L q₂
        change LeftLeibnizAlgebra.mkLiezation K L (D ⁅a, b⁆) =
          ⁅LeftLeibnizAlgebra.mkLiezation K L a, LeftLeibnizAlgebra.mkLiezation K L (D b)⁆ -
            ⁅LeftLeibnizAlgebra.mkLiezation K L b, LeftLeibnizAlgebra.mkLiezation K L (D a)⁆
        rw [hD a b, map_add, LeibnizHom.map_lie, LeibnizHom.map_lie,
          ← lie_skew (LeftLeibnizAlgebra.mkLiezation K L b)
            (LeftLeibnizAlgebra.mkLiezation K L (D a))]
        abel }
  rw [leibnizRadical_eq_comap_radical_liezation, Submodule.mem_comap,
    LieSubmodule.mem_toSubmodule] at hx ⊢
  exact TauCeti.LieAlgebra.nilradical_le_radical K _ (D_bar.apply_mem_nilradical_of_mem_radical hx)

end FiniteDimensionalRadical

end Papers.arxiv_2301_13203
