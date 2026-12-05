module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Dolžan, "The unitary Cayley graph of
   a semiring", arXiv:2311.08018v1, https://arxiv.org/abs/2311.08018v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.UnitaryCayley

/-!
# Adjoining an Absorbing Zero Element to a Semiring

This module constructs `AdjoinZero R`, the classical Hebisch–Weinert zero-adjoining extension of a
type `R` by a new element `AdjoinZero.zero` (`0`) that acts simultaneously as the additive identity
and the two-sided multiplicative absorbing zero while preserving the operations of `R` on
`AdjoinZero.of a`.

Applied to a semiring `R` (and in particular to finite commutative rings `ZMod m` for `m ≠ 0`),
`AdjoinZero R` produces nontrivial entire zero-sum-free semirings (antirings) that are not
additively cancellative, serving as concrete finite antiring witnesses for Section 3 of
David Dolžan, *The unitary Cayley graph of a semiring* (`arXiv:2311.08018v1`):

1. **Carrier and algebraic structure**: `AdjoinZero R` with `Zero`, `One`, `Add`, `Mul`,
   `Nontrivial`, `Semiring`, `CommSemiring`, `NoZeroDivisors`, and `IsZeroSumFree`, together with
   evaluation lemmas for `of` under positive `ℕ`-scalar multiplication and `ℕ`-casts.
2. **Cardinality via `Option R`**: `AdjoinZero.optionEquiv : AdjoinZero R ≃ Option R`, `Finite` and
   `Fintype` instances, and `Fintype.card (AdjoinZero R) = Fintype.card R + 1`.
3. **Unit group preservation and unit-shift cancellation**: `¬ IsUnit (0 : AdjoinZero R)`,
   `IsUnit (of a) ↔ IsUnit a`, the multiplicative isomorphism
   `AdjoinZero.unitsMulEquiv : Rˣ ≃* (AdjoinZero R)ˣ` preserving `Fintype.card` and `ENat.card`,
   and unit-shift properties `x + (u : AdjoinZero R) ≠ x` and
   `x + (u : AdjoinZero R) = x + (v : AdjoinZero R) ↔ u = v` over rings.
4. **Modular specialization on `ZMod m` (`m ≠ 0`)**: additive periodicity
   `(1 : ℕ) • 1 = (1 + m) • 1` in `AdjoinZero (ZMod m)` and connectedness of
   `SimpleGraph.unitaryCayley (AdjoinZero (ZMod m))`.

## Main declarations

* `AdjoinZero`, `AdjoinZero.zero_eq_zero`, `AdjoinZero.of_one`, `AdjoinZero.of_ne_zero`,
  `AdjoinZero.zero_ne_of`, `AdjoinZero.of_inj`, `AdjoinZero.of_add`, `AdjoinZero.of_mul`
* `AdjoinZero.of_nsmul_succ`, `AdjoinZero.of_natCast_succ`
* `AdjoinZero.optionEquiv`, `AdjoinZero.card`
* `AdjoinZero.isUnit_of`, `AdjoinZero.unitsMulEquiv`,
  `AdjoinZero.val_unitsMulEquiv`, `AdjoinZero.card_units`, `AdjoinZero.enatCard_units`
* `AdjoinZero.add_unit_ne_self`, `AdjoinZero.add_unit_right_inj`
* `AdjoinZero.one_nsmul_eq_add_nsmul_zmod`, `AdjoinZero.connected_unitaryCayley_zmod`

## Source correspondence

* `arXiv:2311.08018v1`:
  * Section 1 (lines 113–115) and Section 3 (Theorem 3.4, Theorem 3.7, Theorem 3.9, Theorem 3.13):
    Hebisch–Weinert zero-adjoining semiring construction `AdjoinZero`, unit-group isomorphism
    `AdjoinZero.unitsMulEquiv`, and connected finite commutative entire antiring specialization
    `AdjoinZero (ZMod m)` (`m ≠ 0`).
-/

@[expose] public section

namespace Papers.arxiv_2311_08018

/-- The carrier obtained from `R` by adjoining a new element `zero` that acts as an additive
identity and multiplicative absorbing zero, while embedding `R` via `of`. -/
inductive AdjoinZero (R : Type*) : Type _
  /-- The adjoined additive identity and multiplicative absorbing zero. -/
  | zero : AdjoinZero R
  /-- Embedding of an element of `R` as a nonzero element of `AdjoinZero R`. -/
  | of (val : R) : AdjoinZero R
  deriving DecidableEq

namespace AdjoinZero

/-! ### 1. Basic Operations and Algebraic Structure -/

/-- `AdjoinZero.zero` is `0 : AdjoinZero R`. -/
instance instZero (R : Type*) : Zero (AdjoinZero R) := ⟨zero⟩

/-- `AdjoinZero R` is inhabited by `0`. -/
instance instInhabited (R : Type*) : Inhabited (AdjoinZero R) := ⟨0⟩

/-- When `R` has `1`, `1 : AdjoinZero R` is `AdjoinZero.of 1`. -/
instance instOne (R : Type*) [One R] : One (AdjoinZero R) := ⟨of 1⟩

/-- Addition on `AdjoinZero R` with `zero` as two-sided identity and `of a + of b = of (a + b)`. -/
instance instAdd (R : Type*) [Add R] : Add (AdjoinZero R) where
  add
    | zero, x => x
    | of a, zero => of a
    | of a, of b => of (a + b)

/-- Multiplication on `AdjoinZero R` with `zero` as two-sided absorbing element and
`of a * of b = of (a * b)`. -/
instance instMul (R : Type*) [Mul R] : Mul (AdjoinZero R) where
  mul
    | zero, _ => zero
    | of _, zero => zero
    | of a, of b => of (a * b)

/-- `AdjoinZero.zero` coincides with `0`. -/
@[grind =]
theorem zero_eq_zero {R : Type*} : (zero : AdjoinZero R) = 0 := rfl

/-- `AdjoinZero.of 1` coincides with `1`. -/
@[simp, grind =]
theorem of_one {R : Type*} [One R] : (of (1 : R) : AdjoinZero R) = 1 := rfl

/-- Every embedded element `AdjoinZero.of a` is nonzero. -/
@[simp]
theorem of_ne_zero {R : Type*} {a : R} : of a ≠ 0 := nofun

/-- `0` is distinct from every embedded element `AdjoinZero.of a`. -/
@[simp]
theorem zero_ne_of {R : Type*} {a : R} : (0 : AdjoinZero R) ≠ of a := nofun

/-- `AdjoinZero.of` is injective. -/
@[grind =]
theorem of_inj {R : Type*} {a b : R} : of a = of b ↔ a = b :=
  ⟨of.inj, congrArg of⟩

/-- `AdjoinZero.of` preserves addition. -/
@[simp, grind =]
theorem of_add {R : Type*} [Add R] (a b : R) : of a + of b = of (a + b) := rfl

/-- `AdjoinZero.of` preserves multiplication. -/
@[simp, grind =]
theorem of_mul {R : Type*} [Mul R] (a b : R) : of a * of b = of (a * b) := rfl

/-- When `R` has `1`, `AdjoinZero R` is nontrivial since `0 ≠ of 1`. -/
instance instNontrivial (R : Type*) [One R] : Nontrivial (AdjoinZero R) :=
  ⟨⟨0, 1, zero_ne_of⟩⟩

/-- When `R` is a semiring, `AdjoinZero R` is a semiring with `0 = zero` and `1 = of 1`. -/
instance instSemiring (R : Type*) [Semiring R] : Semiring (AdjoinZero R) where
  add := (· + ·)
  add_assoc a b c := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg of (add_assoc _ _ _)
  zero := 0
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  add_comm a b := by
    cases a <;> cases b <;> first | rfl | exact congrArg of (add_comm _ _)
  mul := (· * ·)
  left_distrib a b c := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg of (left_distrib _ _ _)
  right_distrib a b c := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg of (right_distrib _ _ _)
  zero_mul _ := rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg of (mul_assoc _ _ _)
  one := 1
  one_mul a := by cases a <;> first | rfl | exact congrArg of (one_mul _)
  mul_one a := by cases a <;> first | rfl | exact congrArg of (mul_one _)
  npow := npowRec

/-- When `R` is a commutative semiring, `AdjoinZero R` is a commutative semiring. -/
instance instCommSemiring (R : Type*) [CommSemiring R] : CommSemiring (AdjoinZero R) where
  mul_comm a b := by
    cases a <;> cases b <;> first | rfl | exact congrArg of (mul_comm _ _)

/-- `AdjoinZero R` has no zero divisors, since `of a * of b = of (a * b) ≠ 0`. -/
instance instNoZeroDivisors (R : Type*) [Semiring R] : NoZeroDivisors (AdjoinZero R) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    cases x with
    | zero => exact Or.inl rfl
    | of _ =>
      cases y with
      | zero => exact Or.inr rfl
      | of _ => exact absurd h of_ne_zero

/-- `AdjoinZero R` is zero-sum-free, since `0` cannot arise as a sum involving `of a`. -/
instance instIsZeroSumFree (R : Type*) [Semiring R] : IsZeroSumFree (AdjoinZero R) where
  eq_zero_of_add_eq_zero_left {x y} h := by
    cases x with
    | zero => rfl
    | of _ => cases y <;> exact absurd h of_ne_zero
  eq_zero_of_add_eq_zero_right {x y} h := by
    cases y with
    | zero => rfl
    | of _ => cases x <;> exact absurd h of_ne_zero

/-- Positive natural scalar multiples commute with `AdjoinZero.of`. -/
@[grind =]
theorem of_nsmul_succ {R : Type*} [Semiring R] (n : ℕ) (a : R) :
    (n + 1) • of a = of ((n + 1) • a) := by
  induction n with
  | zero => simp
  | succ _ ih => rw [succ_nsmul, ih, of_add, ← succ_nsmul]

/-- Positive natural casts in `AdjoinZero R` agree with `AdjoinZero.of` applied to `(n + 1 : R)`. -/
@[grind =]
theorem of_natCast_succ {R : Type*} [Semiring R] (n : ℕ) :
    ((n + 1 : ℕ) : AdjoinZero R) = of (n + 1 : R) := by
  calc
    ((n + 1 : ℕ) : AdjoinZero R) = (n + 1) • (1 : AdjoinZero R) := (nsmul_one (n + 1)).symm
    _ = (n + 1) • of (1 : R) := rfl
    _ = of ((n + 1) • (1 : R)) := of_nsmul_succ n 1
    _ = of (n + 1 : R) := by simp

/-! ### 2. Equivalence with `Option R` and Cardinality -/

/-- Canonical equivalence between `AdjoinZero R` and `Option R` sending `0` to `none` and
`of a` to `some a`. -/
def optionEquiv (R : Type*) : AdjoinZero R ≃ Option R where
  toFun
    | zero => none
    | of a => some a
  invFun
    | none => 0
    | some a => of a
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Definitional evaluation of `AdjoinZero.optionEquiv`. -/
theorem optionEquiv_apply (R : Type*) (x : AdjoinZero R) :
    optionEquiv R x = match x with | zero => none | of a => some a := rfl

/-- Definitional evaluation of `(AdjoinZero.optionEquiv R).symm`. -/
theorem optionEquiv_symm_apply (R : Type*) (x : Option R) :
    (optionEquiv R).symm x = x.elim 0 of := by
  cases x <;> rfl

@[simp, grind =]
theorem optionEquiv_zero (R : Type*) : optionEquiv R 0 = none := rfl

@[simp, grind =]
theorem optionEquiv_of (R : Type*) (a : R) : optionEquiv R (of a) = some a := rfl

@[simp, grind =]
theorem optionEquiv_symm_none (R : Type*) : (optionEquiv R).symm none = 0 := rfl

@[simp, grind =]
theorem optionEquiv_symm_some (R : Type*) (a : R) : (optionEquiv R).symm (some a) = of a := rfl

/-- When `R` is finite, `AdjoinZero R` is finite. -/
instance instFinite (R : Type*) [Finite R] : Finite (AdjoinZero R) :=
  Finite.of_equiv (Option R) (optionEquiv R).symm

/-- When `R` is a `Fintype`, `AdjoinZero R` is a `Fintype` via `AdjoinZero.optionEquiv R`. -/
instance instFintype (R : Type*) [Fintype R] : Fintype (AdjoinZero R) :=
  Fintype.ofEquiv (Option R) (optionEquiv R).symm

/-- `AdjoinZero R` has `Fintype.card R + 1` elements. -/
@[simp]
theorem card (R : Type*) [Fintype R] : Fintype.card (AdjoinZero R) = Fintype.card R + 1 := by
  rw [Fintype.card_congr (optionEquiv R), Fintype.card_option]

/-! ### 3. Units and Unit-Shift Cancellation -/

/-- `AdjoinZero.of a` is a unit in `AdjoinZero R` if and only if `a` is a unit in `R`. -/
@[simp, grind =]
theorem isUnit_of {R : Type*} [Semiring R] {a : R} : IsUnit (of a) ↔ IsUnit a := by
  constructor
  · rintro ⟨⟨u, v, huv, hvu⟩, hu_eq⟩
    change u = of a at hu_eq
    subst hu_eq
    cases v with
    | zero => exact absurd huv zero_ne_one
    | of b => exact ⟨⟨a, b, of_inj.mp huv, of_inj.mp hvu⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨of u.val, of u.inv, congrArg of u.val_inv, congrArg of u.inv_val⟩, rfl⟩

/-- Multiplicative isomorphism between `Rˣ` and `(AdjoinZero R)ˣ` sending a unit `u : Rˣ` to
`⟨of u.val, of u.inv, ...⟩`. -/
def unitsMulEquiv (R : Type*) [Semiring R] : Rˣ ≃* (AdjoinZero R)ˣ where
  toFun u := ⟨of u.val, of u.inv, congrArg of u.val_inv, congrArg of u.inv_val⟩
  invFun
    | ⟨zero, _, huv, _⟩ => False.elim (zero_ne_one huv)
    | ⟨of _, zero, huv, _⟩ => False.elim (zero_ne_one huv)
    | ⟨of a, of b, huv, hvu⟩ => ⟨a, b, of_inj.mp huv, of_inj.mp hvu⟩
  left_inv _ := Units.ext rfl
  right_inv
    | ⟨zero, _, huv, _⟩ => False.elim (zero_ne_one huv)
    | ⟨of _, zero, huv, _⟩ => False.elim (zero_ne_one huv)
    | ⟨of _, of _, _, _⟩ => Units.ext rfl
  map_mul' _ _ := Units.ext rfl

/-- Underlying value of `AdjoinZero.unitsMulEquiv R u`. -/
@[simp, grind =]
theorem val_unitsMulEquiv {R : Type*} [Semiring R] (u : Rˣ) :
    ((unitsMulEquiv R u : (AdjoinZero R)ˣ) : AdjoinZero R) = of (u : R) := rfl

/-- Applying `AdjoinZero.of` to `(unitsMulEquiv R).symm w` recovers `(w : AdjoinZero R)`. -/
@[simp, grind =]
theorem of_val_unitsMulEquiv_symm {R : Type*} [Semiring R] (w : (AdjoinZero R)ˣ) :
    of (((unitsMulEquiv R).symm w : Rˣ) : R) = (w : AdjoinZero R) := by
  rw [← val_unitsMulEquiv, MulEquiv.apply_symm_apply]

/-- `(AdjoinZero R)ˣ` and `Rˣ` have the same finite cardinality. -/
@[simp]
theorem card_units {R : Type*} [Semiring R] [Fintype Rˣ] [Fintype (AdjoinZero R)ˣ] :
    Fintype.card (AdjoinZero R)ˣ = Fintype.card Rˣ :=
  Fintype.card_congr (unitsMulEquiv R).symm.toEquiv

/-- `(AdjoinZero R)ˣ` and `Rˣ` have the same `ℕ∞`-cardinality. -/
@[simp]
theorem enatCard_units {R : Type*} [Semiring R] :
    ENat.card (AdjoinZero R)ˣ = ENat.card Rˣ :=
  ENat.card_congr (unitsMulEquiv R).symm.toEquiv

/-- Over a nontrivial ring `R`, adding any unit of `AdjoinZero R` to any element `x` yields an
element distinct from `x`. -/
theorem add_unit_ne_self {R : Type*} [Ring R] [Nontrivial R]
    (x : AdjoinZero R) (u : (AdjoinZero R)ˣ) :
    x + (u : AdjoinZero R) ≠ x := by
  rw [← of_val_unitsMulEquiv_symm u]
  cases x with
  | zero => simp [zero_eq_zero]
  | of a =>
    rw [of_add, ne_eq, of_inj, add_eq_left]
    exact Units.ne_zero ((unitsMulEquiv R).symm u)

/-- Over a ring `R`, right-addition by units of `AdjoinZero R` is injective at every basepoint
`x : AdjoinZero R`. -/
@[simp, grind =]
theorem add_unit_right_inj {R : Type*} [Ring R]
    (x : AdjoinZero R) {u v : (AdjoinZero R)ˣ} :
    x + (u : AdjoinZero R) = x + (v : AdjoinZero R) ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [← of_val_unitsMulEquiv_symm u, ← of_val_unitsMulEquiv_symm v] at h
  have hval : (((unitsMulEquiv R).symm u : Rˣ) : R) = ((unitsMulEquiv R).symm v : Rˣ) := by
    cases x with
    | zero => exact of_inj.mp (by rwa [zero_eq_zero, zero_add, zero_add] at h)
    | of a => exact add_left_cancel (of_inj.mp h)
  exact (unitsMulEquiv R).symm.injective (Units.ext hval)

/-! ### 4. Specialization to `ZMod m` (`m ≠ 0`) -/

/-- In `AdjoinZero (ZMod m)`, `(1 : ℕ) • 1 = (1 + m) • 1` for every `m : ℕ`. -/
theorem one_nsmul_eq_add_nsmul_zmod (m : ℕ) :
    (1 : ℕ) • (1 : AdjoinZero (ZMod m)) = (1 + m) • (1 : AdjoinZero (ZMod m)) := by
  have hm_comm : 1 + m = m + 1 := Nat.add_comm 1 m
  rw [one_nsmul, hm_comm, ← of_one, of_nsmul_succ]
  simp

/-- For every nonzero `m : ℕ`, the unitary Cayley graph of `AdjoinZero (ZMod m)` is connected. -/
theorem connected_unitaryCayley_zmod (m : ℕ) [NeZero m] :
    (SimpleGraph.unitaryCayley (AdjoinZero (ZMod m))).Connected := by
  have hstep : ∀ a : ZMod m,
      (SimpleGraph.unitaryCayley (AdjoinZero (ZMod m))).Reachable (of a) (of (a + 1)) := by
    intro a
    by_cases h : of a = of (a + 1)
    · rw [h]
    · exact SimpleGraph.Adj.reachable <|
        SimpleGraph.unitaryCayley_adj.mpr ⟨h, 1, isUnit_one, Or.inl (by rw [← of_one, of_add])⟩
  have hnat : ∀ k : ℕ,
      (SimpleGraph.unitaryCayley (AdjoinZero (ZMod m))).Reachable
        0 (of ((k + 1 : ℕ) : ZMod m)) := by
    intro k
    induction k with
    | zero =>
      simpa using SimpleGraph.Adj.reachable <|
        SimpleGraph.unitaryCayley_adj.mpr ⟨zero_ne_one, 1, isUnit_one, Or.inl (zero_add 1)⟩
    | succ n ih =>
      have hcast : ((n + 1 + 1 : ℕ) : ZMod m) = ((n + 1 : ℕ) : ZMod m) + 1 := by push_cast; rfl
      rw [hcast]
      exact ih.trans (hstep ((n + 1 : ℕ) : ZMod m))
  have h0 : ∀ x : AdjoinZero (ZMod m),
      (SimpleGraph.unitaryCayley (AdjoinZero (ZMod m))).Reachable 0 x := by
    intro x
    cases x with
    | zero => exact SimpleGraph.Reachable.refl 0
    | of z =>
      have hm : 0 < m := NeZero.pos m
      have hz : (((z.val + (m - 1)) + 1 : ℕ) : ZMod m) = z := by
        have h_eq : (z.val + (m - 1)) + 1 = z.val + m := by omega
        rw [h_eq, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
      exact hz ▸ hnat (z.val + (m - 1))
  exact ⟨fun x y ↦ (h0 x).symm.trans (h0 y)⟩

end AdjoinZero

end Papers.arxiv_2311_08018
