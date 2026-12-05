module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, Weihao Yan,
   "A conjecture by Bienvenu and Geroldinger on power monoids", arXiv:2310.17713,
   https://arxiv.org/abs/2310.17713 (DOI: https://doi.org/10.1090/proc/16732).
   Original paper copyright (c) 2023-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Ordinal

import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Section 1: Functoriality and Counterexamples for Arbitrary Monoids

This module formalizes Section 1 of Tringali and Yan's paper *A conjecture by Bienvenu and
Geroldinger on power monoids* (`sect_1.tex`). It establishes the
functorial homomorphism and isomorphism properties of reduced finitary power monoids, classifies all
$2$-element monoids and their reduced finitary power monoids, constructs the opposite-monoid
counterexample via unitizations of left zero semigroups (`Monoid.LeftZeroUnitization`) for
breakable monoids, exhibits non-isomorphic monoids of every cardinality $\kappa \ge 2$ with
isomorphic reduced finitary power monoids, and records the open cancellative isomorphism question.

## Main declarations

- `ReducedFinPowerMonoid.mapOfMonoidHom`,
  `ReducedFinPowerMonoid.equivOfBijectiveMonoidHom`: Remark `rem:iso-implies-ISO`.
- `Monoid.binaryMulSubmonoid`, `Monoid.twoElem_classify`,
  `ReducedFinPowerMonoid.card_two_idem_equiv`,
  `Monoid.not_equiv_zmod_two_binaryMulSubmonoid`: Example `exa:(1)`.
- `Monoid.IsBreakable`,
  `ReducedFinPowerMonoid.coe_mul_eq_union_of_isBreakable`,
  `Monoid.LeftZeroUnitization`,
  `ReducedFinPowerMonoid.leftZeroUnitizationMulEquiv`,
  `Monoid.LeftZeroUnitization.nonempty_equiv_mulOpposite_iff`: Example `exa:(2)`.
- `ReducedFinPowerMonoid.exists_non_iso_same_card_iso`: Example `exa:(3)`.
- `ReducedFinPowerMonoid.CancellativeIsomorphismQuestion`: the open cancellative question in
  Example `exa:(3)`.

## Source correspondence

- `sect_1.tex`:
  - `\label{rem:iso-implies-ISO}`: `ReducedFinPowerMonoid.mapOfMonoidHom`,
    `ReducedFinPowerMonoid.equivOfBijectiveMonoidHom`.
  - `\label{exa:(1)}`: `Monoid.binaryMulSubmonoid`,
    `Monoid.twoElem_classify`,
    `ReducedFinPowerMonoid.card_two_idem_equiv`.
  - `\label{exa:(2)}`: `Monoid.IsBreakable`,
    `Monoid.LeftZeroUnitization`,
    `ReducedFinPowerMonoid.leftZeroUnitizationMulEquiv`,
    `Monoid.LeftZeroUnitization.nonempty_equiv_mulOpposite_iff`.
  - `\label{exa:(3)}`: `ReducedFinPowerMonoid.exists_non_iso_same_card_iso`,
    `ReducedFinPowerMonoid.CancellativeIsomorphismQuestion`.
-/

@[expose] public section

namespace Papers.arxiv_2310_17713

open _root_.ReducedFinPowerMonoid

namespace ReducedFinPowerMonoid

/-- Pushforward monoid homomorphism `ReducedFinPowerMonoid H →* ReducedFinPowerMonoid K` induced
by a monoid homomorphism `f : H →* K` via `X ↦ f '' X`. -/
def mapOfMonoidHom {H K : Type*} [Monoid H] [Monoid K] (f : H →* K) :
    ReducedFinPowerMonoid H →* ReducedFinPowerMonoid K :=
  map f

/-- Any bijective monoid homomorphism `f : H →* K` induces a monoid isomorphism
`ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K`. -/
noncomputable def equivOfBijectiveMonoidHom {H K : Type*} [Monoid H] [Monoid K]
    (f : H →* K) (hf : Function.Bijective f) :
    ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K :=
  congr (MulEquiv.ofBijective f hf)

@[simp]
lemma equivOfBijectiveMonoidHom_apply {H K : Type*} [Monoid H] [Monoid K]
    (f : H →* K) (hf : Function.Bijective f) (X : ReducedFinPowerMonoid H) :
    (equivOfBijectiveMonoidHom f hf X : Set K) = f '' (X : Set H) := rfl

end ReducedFinPowerMonoid

namespace Monoid

/-! ### Two-element monoids (Example 1) -/

section TwoElementMonoids

/-- The idempotent $2$-element multiplicative submonoid `E = {0, 1}` of `(ℤ, *)`. -/
def binaryMulSubmonoid : Submonoid ℤ where
  carrier := {0, 1}
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  one_mem' := by simp

@[simp]
lemma mem_binaryMulSubmonoid_iff {x : ℤ} :
    x ∈ binaryMulSubmonoid ↔ x = 0 ∨ x = 1 := Iff.rfl

private lemma binary_zero_ne_one :
    (⟨0, Or.inl rfl⟩ : binaryMulSubmonoid) ≠ ⟨1, Or.inr rfl⟩ := by
  intro h
  have h01 : (0 : ℤ) = 1 := congrArg Subtype.val h
  omega

instance : Fintype binaryMulSubmonoid :=
  ⟨⟨{⟨0, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩}, by simp [binary_zero_ne_one]⟩, fun x ↦ by
    rcases x with ⟨v, hv⟩
    rcases mem_binaryMulSubmonoid_iff.mp hv with rfl | rfl <;> simp⟩

lemma binaryMulSubmonoid_fintype_card : Fintype.card binaryMulSubmonoid = 2 := by
  change ({(⟨0, Or.inl rfl⟩ : binaryMulSubmonoid), ⟨1, Or.inr rfl⟩} :
      Finset binaryMulSubmonoid).card = 2
  exact Finset.card_pair binary_zero_ne_one

lemma binaryMulSubmonoid_card : Nat.card binaryMulSubmonoid = 2 := by
  simpa only [Nat.card_eq_fintype_card] using binaryMulSubmonoid_fintype_card

lemma binaryMulSubmonoid_idempotent (x : binaryMulSubmonoid) : x * x = x := by
  apply Subtype.ext
  rcases mem_binaryMulSubmonoid_iff.mp x.2 with hx | hx <;> simp [hx]

/-- Every $2$-element monoid is isomorphic either to `Multiplicative (ZMod 2)` or to
`Monoid.binaryMulSubmonoid = {0, 1} ⊆ (ℤ, *)`. -/
theorem twoElem_classify {H : Type*} [Monoid H] (hcard : Nat.card H = 2) :
    Nonempty (H ≃* Multiplicative (ZMod 2)) ∨ Nonempty (H ≃* binaryMulSubmonoid) := by
  classical
  have hfin : Finite H := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype H := Fintype.ofFinite H
  have hfc : Fintype.card H = 2 := by simpa only [Nat.card_eq_fintype_card] using hcard
  have hnt : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha⟩ := exists_ne (1 : H)
  have hmem : ∀ x : H, x = 1 ∨ x = a := by
    intro x
    have h2 : ({1, a} : Finset H).card = 2 := Finset.card_pair ha.symm
    have hsub : ({1, a} : Finset H) = Finset.univ :=
      Finset.eq_univ_of_card {1, a} (by rw [h2, hfc])
    have hx : x ∈ ({1, a} : Finset H) := hsub ▸ Finset.mem_univ x
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have h1_zmod : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have h01_bin : (⟨0, Or.inl rfl⟩ : binaryMulSubmonoid) ≠ 1 := binary_zero_ne_one
  rcases hmem (a * a) with haa | haa
  · left
    refine ⟨{
      toFun := fun x ↦ if x = 1 then 1 else Multiplicative.ofAdd 1
      invFun := fun z ↦ if z = 1 then 1 else a
      left_inv := fun x ↦ by
        rcases hmem x with rfl | rfl
        · simp
        · simp [ha, h1_zmod]
      right_inv := fun z ↦ by
        obtain ⟨u, rfl⟩ := Multiplicative.ofAdd.surjective z
        have hu : u = 0 ∨ u = 1 := by
          fin_cases u
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hu with rfl | rfl
        · simp
        · dsimp only
          rw [ite_eq_right (fun h ↦ absurd h h1_zmod)]
          simp [ha]
      map_mul' := fun x y ↦ by
        rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl
        · simp
        · simp [ha]
        · simp [ha]
        · simp only [ha, haa, ite_true, ite_false]
          decide }⟩
  · right
    refine ⟨{
      toFun := fun x ↦ if x = 1 then 1 else ⟨0, Or.inl rfl⟩
      invFun := fun z ↦ if z = 1 then 1 else a
      left_inv := fun x ↦ by
        rcases hmem x with rfl | rfl
        · simp
        · simp [ha, h01_bin]
      right_inv := fun z ↦ by
        rcases z with ⟨v, hv⟩
        rcases mem_binaryMulSubmonoid_iff.mp hv with rfl | rfl
        · dsimp only
          rw [ite_eq_right (fun h ↦ absurd h h01_bin)]
          simp [ha]
        · have h1 : (⟨1, Or.inr rfl⟩ : binaryMulSubmonoid) = 1 := rfl
          dsimp only
          rw [h1]
          simp
      map_mul' := fun x y ↦ by
        rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl
        · simp
        · simp [ha]
        · simp [ha]
        · simp only [ha, haa, ite_false]
          apply Subtype.ext
          simp }⟩

/-- The two $2$-element monoids `Multiplicative (ZMod 2)` and `Monoid.binaryMulSubmonoid` are
not monoid-isomorphic. -/
theorem not_equiv_zmod_two_binaryMulSubmonoid :
    IsEmpty (Multiplicative (ZMod 2) ≃* binaryMulSubmonoid) := by
  refine ⟨fun e ↦ ?_⟩
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hg1 : g ≠ 1 := by decide
  have hg2 : g * g = 1 := by decide
  have he2 : e g * e g = 1 := by rw [← map_mul, hg2, map_one]
  have hidem := binaryMulSubmonoid_idempotent (e g)
  rw [hidem] at he2
  exact hg1 (e.injective (he2.trans (map_one e).symm))

end TwoElementMonoids

end Monoid

namespace ReducedFinPowerMonoid

/-- For every $2$-element monoid `H`, its reduced FPM `ReducedFinPowerMonoid H` is an idempotent
$2$-element monoid whose elements are `{1}` and `H` (`Set.univ`), and is monoid-isomorphic to
`Monoid.binaryMulSubmonoid`. -/
theorem card_two_idem_equiv {H : Type*} [Monoid H] (hcard : Nat.card H = 2) :
    Nat.card (ReducedFinPowerMonoid H) = 2 ∧
    (∀ X : ReducedFinPowerMonoid H, X = 1 ∨ (X : Set H) = Set.univ) ∧
    (∀ X : ReducedFinPowerMonoid H, X * X = X) ∧
    Nonempty (ReducedFinPowerMonoid H ≃* Monoid.binaryMulSubmonoid) := by
  classical
  have hfin : Finite H := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype H := Fintype.ofFinite H
  have hfc : Fintype.card H = 2 := by simpa only [Nat.card_eq_fintype_card] using hcard
  have hnt : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha⟩ := exists_ne (1 : H)
  have hmem : ∀ x : H, x = 1 ∨ x = a := by
    intro x
    have h2 : ({1, a} : Finset H).card = 2 := Finset.card_pair ha.symm
    have hsub : ({1, a} : Finset H) = Finset.univ :=
      Finset.eq_univ_of_card {1, a} (by rw [h2, hfc])
    have hx : x ∈ ({1, a} : Finset H) := hsub ▸ Finset.mem_univ x
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  let U : ReducedFinPowerMonoid H := ⟨Set.univ, Set.finite_univ, Set.mem_univ 1⟩
  have hU_ne : U ≠ 1 := by
    intro h
    have ha1 : a ∈ (1 : ReducedFinPowerMonoid H) := h ▸ (Set.mem_univ a)
    exact ha (mem_one_iff.mp ha1)
  have hX_dich : ∀ X : ReducedFinPowerMonoid H, X = 1 ∨ X = U := by
    intro X
    by_cases haX : a ∈ X
    · right
      ext x
      rcases hmem x with rfl | rfl
      · exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ X.one_mem⟩
      · exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ haX⟩
    · left
      ext x
      rcases hmem x with rfl | rfl
      · simp
      · simp [haX, ha]
  have hU_mul : U * U = U := by
    ext x
    constructor
    · intro _; exact Set.mem_univ x
    · intro _; exact mem_mul.mpr ⟨1, Set.mem_univ 1, x, Set.mem_univ x, one_mul x⟩
  have hcard_fpm : Nat.card (ReducedFinPowerMonoid H) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq.mpr ⟨{
      toFun := fun X ↦ if X = 1 then (0 : Fin 2) else 1
      invFun := fun i ↦ if i = 0 then 1 else U
      left_inv := fun X ↦ by
        rcases hX_dich X with rfl | rfl <;> simp [hU_ne]
      right_inv := fun i ↦ by fin_cases i <;> simp [hU_ne] }⟩, Fintype.card_fin]
  have hidem : ∀ X : ReducedFinPowerMonoid H, X * X = X := fun X ↦ by
    rcases hX_dich X with rfl | rfl
    · exact one_mul 1
    · exact hU_mul
  have hequiv : Nonempty (ReducedFinPowerMonoid H ≃* Monoid.binaryMulSubmonoid) := by
    rcases Monoid.twoElem_classify hcard_fpm with h_zmod | h_bin
    · exfalso
      obtain ⟨e⟩ := h_zmod
      let X := e.symm (Multiplicative.ofAdd 1)
      have hX_idem := hidem X
      have hX_sq := congrArg e hX_idem
      rw [map_mul] at hX_sq
      simp only [X, MulEquiv.apply_symm_apply] at hX_sq
      have : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 ≠
          Multiplicative.ofAdd 1 := by
        decide
      exact this hX_sq
    · exact h_bin
  refine ⟨hcard_fpm, ?_, hidem, hequiv⟩
  intro X
  rcases hX_dich X with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end ReducedFinPowerMonoid

/-! ### Breakable monoids and opposite unitizations (Example 2) -/

namespace Monoid

/-- A monoid `M` is *breakable* if `x * y ∈ {x, y}` for all `x, y : M`. -/
def IsBreakable (M : Type*) [Monoid M] : Prop :=
  ∀ x y : M, x * y = x ∨ x * y = y

/-- Unitization of the left zero semigroup on a type `V`: `one` is the adjoined identity `e`, and
`of x * of y = of x` for all `x, y : V`. -/
inductive LeftZeroUnitization (V : Type*) : Type _
  | one : LeftZeroUnitization V
  | of : V → LeftZeroUnitization V
  deriving DecidableEq

namespace LeftZeroUnitization

instance {V : Type*} : One (LeftZeroUnitization V) := ⟨one⟩

/-- Multiplication on `LeftZeroUnitization V` extending left-zero multiplication on `V`. -/
def mulOp {V : Type*} :
    LeftZeroUnitization V → LeftZeroUnitization V → LeftZeroUnitization V
  | one, y => y
  | x, one => x
  | of x, of _ => of x

instance {V : Type*} : Mul (LeftZeroUnitization V) := ⟨mulOp⟩

@[simp] lemma one_def {V : Type*} : (1 : LeftZeroUnitization V) = one := rfl
@[simp] lemma mul_eq_mulOp {V : Type*} (x y : LeftZeroUnitization V) :
    x * y = mulOp x y := rfl
@[simp] lemma one_mulOp {V : Type*} (y : LeftZeroUnitization V) : mulOp one y = y := rfl
@[simp] lemma mulOp_one {V : Type*} (x : LeftZeroUnitization V) : mulOp x one = x := by
  cases x <;> rfl
@[simp] lemma of_mulOp_of {V : Type*} (x y : V) : mulOp (of x) (of y) = of x := rfl

instance {V : Type*} : Monoid (LeftZeroUnitization V) where
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp
  one_mul a := by simp [one_def]
  mul_one a := by simp [one_def]

@[simp] lemma of_mul_of {V : Type*} (x y : V) : of x * of y = of x := rfl

private lemma of_ne_one {V : Type*} (x : V) : of x ≠ 1 := by simp [one_def]

lemma of_injective {V : Type*} : Function.Injective (of : V → LeftZeroUnitization V) :=
  fun _ _ h ↦ of.inj h

/-- Canonical equivalence between `LeftZeroUnitization V` and `Option V`. -/
def equivOption (V : Type*) : LeftZeroUnitization V ≃ Option V where
  toFun
    | one => none
    | of x => some x
  invFun
    | none => one
    | some x => of x
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

lemma isBreakable (V : Type*) : IsBreakable (LeftZeroUnitization V) := by
  intro x y
  cases x <;> cases y <;> simp [← one_def]

lemma isBreakable_mulOpposite (V : Type*) :
    IsBreakable (LeftZeroUnitization V)ᵐᵒᵖ := by
  intro x y
  rcases isBreakable V y.unop x.unop with h | h
  · right
    exact MulOpposite.unop_injective (by simpa using h)
  · left
    exact MulOpposite.unop_injective (by simpa using h)

/-- `LeftZeroUnitization V` and `(LeftZeroUnitization V)ᵐᵒᵖ` are monoid-isomorphic if and only
if `Subsingleton V` (i.e., `|V| ≤ 1`). -/
theorem nonempty_equiv_mulOpposite_iff (V : Type*) :
    Nonempty (LeftZeroUnitization V ≃* (LeftZeroUnitization V)ᵐᵒᵖ) ↔ Subsingleton V := by
  constructor
  · rintro ⟨f⟩
    refine ⟨fun u v ↦ ?_⟩
    by_contra huv
    have hunop : ∀ z : (LeftZeroUnitization V)ᵐᵒᵖ,
        z ≠ 1 → ∃ x : V, f (of x) = z := by
      intro z hz1
      obtain ⟨w, rfl⟩ := f.surjective z
      cases w with
      | one => exact False.elim (hz1 (map_one f))
      | of x => exact ⟨x, rfl⟩
    obtain ⟨x, hx⟩ := hunop (MulOpposite.op (of u))
      (fun h ↦ of_ne_one u (MulOpposite.op_inj.mp h))
    obtain ⟨y, hy⟩ := hunop (MulOpposite.op (of v))
      (fun h ↦ of_ne_one v (MulOpposite.op_inj.mp h))
    have hmul : f (of x * of y) = f (of x) := by rw [of_mul_of]
    rw [map_mul, hx, hy] at hmul
    have hmul_op :
        MulOpposite.op (of v * of u) = MulOpposite.op (of u) := by
      simpa only [← MulOpposite.op_mul] using hmul
    rw [of_mul_of] at hmul_op
    exact huv (of_injective (MulOpposite.op_inj.mp hmul_op).symm)
  · intro _
    refine ⟨{
      toFun := MulOpposite.op
      invFun := MulOpposite.unop
      left_inv := MulOpposite.unop_op
      right_inv := MulOpposite.op_unop
      map_mul' := fun x y ↦ by
        cases x with
        | one => simp [← one_def]
        | of a =>
          cases y with
          | one => simp [← one_def]
          | of b =>
            have hab : a = b := Subsingleton.elim a b
            subst hab
            simp [← MulOpposite.op_mul] }⟩

end LeftZeroUnitization

end Monoid

namespace ReducedFinPowerMonoid

/-- In `ReducedFinPowerMonoid M` of a breakable monoid `M`, the product of `X` and `Y` is
pointwise `X ∪ Y`. -/
theorem coe_mul_eq_union_of_isBreakable {M : Type*} [Monoid M] (hM : Monoid.IsBreakable M)
    (X Y : ReducedFinPowerMonoid M) :
    ((X * Y : ReducedFinPowerMonoid M) : Set M) = (X : Set M) ∪ (Y : Set M) := by
  ext z
  simp only [coe_mul, Set.mem_mul, SetLike.mem_coe, Set.mem_union]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rcases hM x y with hxy | hxy <;> rw [hxy]
    · exact Or.inl hx
    · exact Or.inr hy
  · rintro (hx | hy)
    · exact ⟨z, hx, 1, Y.one_mem, mul_one z⟩
    · exact ⟨1, X.one_mem, z, hy, one_mul z⟩

/-- For any type `V`, the reduced FPMs of `Monoid.LeftZeroUnitization V` and
`(Monoid.LeftZeroUnitization V)ᵐᵒᵖ` are canonically isomorphic via the identity on underlying
subsets (`MulOpposite.op`). -/
def leftZeroUnitizationMulEquiv (V : Type*) :
    ReducedFinPowerMonoid (Monoid.LeftZeroUnitization V) ≃*
      ReducedFinPowerMonoid (Monoid.LeftZeroUnitization V)ᵐᵒᵖ :=
  let toOp : ReducedFinPowerMonoid (Monoid.LeftZeroUnitization V) →
      ReducedFinPowerMonoid ((Monoid.LeftZeroUnitization V)ᵐᵒᵖ) := fun X ↦
    ⟨MulOpposite.op '' (X : Set (Monoid.LeftZeroUnitization V)),
      X.coe_finite.image MulOpposite.op, ⟨1, X.one_mem, rfl⟩⟩
  let ofOp : ReducedFinPowerMonoid ((Monoid.LeftZeroUnitization V)ᵐᵒᵖ) →
      ReducedFinPowerMonoid (Monoid.LeftZeroUnitization V) := fun Y ↦
    ⟨MulOpposite.unop '' (Y : Set ((Monoid.LeftZeroUnitization V)ᵐᵒᵖ)),
      Y.coe_finite.image MulOpposite.unop, ⟨1, Y.one_mem, rfl⟩⟩
  { toFun := toOp
    invFun := ofOp
    left_inv := fun X ↦ SetLike.coe_injective
      (MulOpposite.opEquiv.symm_image_image (X : Set (Monoid.LeftZeroUnitization V)))
    right_inv := fun Y ↦ SetLike.coe_injective
      (MulOpposite.opEquiv.image_symm_image (Y : Set ((Monoid.LeftZeroUnitization V)ᵐᵒᵖ)))
    map_mul' := fun X Y ↦ by
      apply SetLike.coe_injective
      have hL := coe_mul_eq_union_of_isBreakable (Monoid.LeftZeroUnitization.isBreakable V) X Y
      have hR := coe_mul_eq_union_of_isBreakable
        (Monoid.LeftZeroUnitization.isBreakable_mulOpposite V) (toOp X) (toOp Y)
      have hlhs : (toOp (X * Y) : Set ((Monoid.LeftZeroUnitization V)ᵐᵒᵖ)) =
          MulOpposite.op ''
            ((X * Y : ReducedFinPowerMonoid (Monoid.LeftZeroUnitization V)) :
              Set (Monoid.LeftZeroUnitization V)) := rfl
      rw [hlhs, hL, hR, Set.image_union]
      rfl }

/-! ### Arbitrary cardinals κ ≥ 2 and open cancellative question (Example 3) -/

section CardinalsAndOpenQuestion

universe u

/-- For every cardinal `κ ≥ 2` (finite or infinite), there exist non-isomorphic monoids `H` and
`K` of cardinality `κ` whose reduced finitary power monoids are monoid-isomorphic. -/
theorem exists_non_iso_same_card_iso (κ : Cardinal.{u}) (hκ : 2 ≤ κ) :
    ∃ (H K : Type u) (_ : Monoid H) (_ : Monoid K),
      Cardinal.mk H = κ ∧ Cardinal.mk K = κ ∧
      IsEmpty (H ≃* K) ∧
      Nonempty (ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) := by
  rcases eq_or_lt_of_le hκ with rfl | hκ_gt2
  · refine ⟨ULift (Multiplicative (ZMod 2)), ULift Monoid.binaryMulSubmonoid, inferInstance,
      inferInstance, ?_, ?_, ?_, ?_⟩
    · rw [Cardinal.mk_uLift, Cardinal.mk_congr Multiplicative.toAdd, Cardinal.mk_fintype,
        ZMod.card, show (2 : ℕ) = ((2 : ℕ) : ℕ) from rfl, Cardinal.lift_natCast]
      norm_cast
    · rw [Cardinal.mk_uLift, Cardinal.mk_fintype, Monoid.binaryMulSubmonoid_fintype_card,
        Cardinal.lift_natCast]
      norm_cast
    · refine ⟨fun e ↦ ?_⟩
      exact Monoid.not_equiv_zmod_two_binaryMulSubmonoid.elim
        ((MulEquiv.ulift.symm.trans e).trans MulEquiv.ulift)
    · have hcardZ : Nat.card (Multiplicative (ZMod 2)) = 2 := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
      obtain ⟨e1⟩ := (card_two_idem_equiv hcardZ).2.2.2
      obtain ⟨e2⟩ := (card_two_idem_equiv Monoid.binaryMulSubmonoid_card).2.2.2
      let eH := congr (MulEquiv.ulift (α := Multiplicative (ZMod 2)))
      let eK := congr (MulEquiv.ulift (α := Monoid.binaryMulSubmonoid))
      exact ⟨(eH.trans e1).trans (e2.symm.trans eK.symm)⟩
  · by_cases hfin : κ < Cardinal.aleph0
    · obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hfin
      have hn3 : 3 ≤ n := by
        have h2n : (2 : Cardinal.{u}) < (n : Cardinal.{u}) := hκ_gt2
        exact_mod_cast h2n
      let V := ULift.{u} (Fin (n - 1))
      have hV_nt : Nontrivial V := by
        refine ⟨⟨⟨⟨0, by omega⟩⟩, ⟨⟨1, by omega⟩⟩, fun h ↦ ?_⟩⟩
        have h01 : (0 : ℕ) = 1 := congrArg (fun x ↦ x.down.1) h
        omega
      let H := Monoid.LeftZeroUnitization V
      let K := Hᵐᵒᵖ
      refine ⟨H, K, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
      · have hcard : Cardinal.mk H = Cardinal.mk (Option V) :=
          Cardinal.mk_congr (Monoid.LeftZeroUnitization.equivOption V)
        rw [hcard, Cardinal.mk_option, Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast]
        exact_mod_cast (by omega : (n - 1 : ℕ) + 1 = n)
      · have hcard : Cardinal.mk K = Cardinal.mk H :=
          Cardinal.mk_congr MulOpposite.opEquiv.symm
        rw [hcard, Cardinal.mk_congr (Monoid.LeftZeroUnitization.equivOption V),
          Cardinal.mk_option, Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast]
        exact_mod_cast (by omega : (n - 1 : ℕ) + 1 = n)
      · refine ⟨fun e ↦ ?_⟩
        have hsub := (Monoid.LeftZeroUnitization.nonempty_equiv_mulOpposite_iff V).mp ⟨e⟩
        exact false_of_nontrivial_of_subsingleton V
      · exact ⟨leftZeroUnitizationMulEquiv V⟩
    · have hinf : Cardinal.aleph0 ≤ κ := not_lt.mp hfin
      let V : Type u := κ.out
      have hV_card : Cardinal.mk V = κ := Cardinal.mk_out κ
      have hV_nt : Nontrivial V := by
        rw [← Cardinal.one_lt_iff_nontrivial, hV_card]
        exact lt_trans (by norm_num) hκ_gt2
      let H : Type u := Monoid.LeftZeroUnitization V
      let K : Type u := Hᵐᵒᵖ
      refine ⟨H, K, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
      · rw [Cardinal.mk_congr (Monoid.LeftZeroUnitization.equivOption V), Cardinal.mk_option,
          hV_card, Cardinal.add_one_of_aleph0_le hinf]
      · rw [Cardinal.mk_congr MulOpposite.opEquiv.symm,
          Cardinal.mk_congr (Monoid.LeftZeroUnitization.equivOption V), Cardinal.mk_option,
          hV_card, Cardinal.add_one_of_aleph0_le hinf]
      · refine ⟨fun e ↦ ?_⟩
        have hsub := (Monoid.LeftZeroUnitization.nonempty_equiv_mulOpposite_iff V).mp ⟨e⟩
        exact false_of_nontrivial_of_subsingleton V
      · exact ⟨leftZeroUnitizationMulEquiv V⟩

/-- Open question from Example `(3)`: whether isomorphism of reduced finitary power monoids
`ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K` forces `H ≃* K` when `H` and `K` are both
cancellative monoids. -/
def CancellativeIsomorphismQuestion : Prop :=
  ∀ (H K : Type u) [CancelMonoid H] [CancelMonoid K],
    Nonempty (ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) → Nonempty (H ≃* K)

end CardinalsAndOpenQuestion

end ReducedFinPowerMonoid

end Papers.arxiv_2310_17713
