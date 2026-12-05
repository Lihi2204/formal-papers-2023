module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Semiring Preliminaries for `arxiv-2310.04118`

This module provides the semiring definitions and basic algebraic properties used throughout
the formalization of Muñoz, Riveros, and Vansummeren, *"Enumeration and updates for conjunctive
linear algebra queries through expressibility"* (`arXiv:2310.04118`):

- `BoolSemiring`: the Boolean semiring `𝔹 = ({false, true}, ∨, ∧, false, true)` as a nontrivial
  zero-divisor-free zero-sum-free commutative semiring.
- `IsZeroSumFree`: zero-sum-free commutative semirings (`a + b = 0 → a = 0 ∧ b = 0`).
- `HasZeroSumFreePrimeSubsemiring`: semirings whose `{0, 1}`-generated subsemiring
  `(⊥ : Subsemiring K)` is zero-sum-free, together with its exact characterization
  `∀ n : ℕ, n ≠ 0 → (n : K) ≠ 0` (for nontrivial `K`).
- Concrete witnesses showing `BoolSemiring`, `ℕ`, and `ℝ` are semi-integral domains with
  zero-sum-free `{0, 1}`-subsemirings.
-/

namespace Papers.arxiv_2310_04118

public section

/-- The Boolean semiring `𝔹 = ({false, true}, ∨, ∧, false, true)`. -/
@[ext]
public structure BoolSemiring where
  /-- Underlying Boolean truth value (`false = 0`, `true = 1`). -/
  val : Bool
  deriving DecidableEq, Repr

namespace BoolSemiring

/-- The zero element `false` of `BoolSemiring`. -/
@[expose] public def zero : BoolSemiring := ⟨false⟩

/-- The unit element `true` of `BoolSemiring`. -/
@[expose] public def one : BoolSemiring := ⟨true⟩

/-- Addition (`∨`) in `BoolSemiring`. -/
@[expose] public def add (a b : BoolSemiring) : BoolSemiring := ⟨a.val || b.val⟩

/-- Multiplication (`∧`) in `BoolSemiring`. -/
@[expose] public def mul (a b : BoolSemiring) : BoolSemiring := ⟨a.val && b.val⟩

/-- Equivalence between `BoolSemiring` and `Bool`. -/
@[expose] public def equivBool : BoolSemiring ≃ Bool where
  toFun := BoolSemiring.val
  invFun := BoolSemiring.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

public instance : Fintype BoolSemiring :=
  Fintype.ofEquiv Bool equivBool.symm

public instance : CommSemiring BoolSemiring where
  zero := zero
  one := one
  add := add
  mul := mul
  add_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by rintro ⟨a⟩; cases a <;> rfl
  add_zero := by rintro ⟨a⟩; cases a <;> rfl
  add_comm := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl
  nsmul n a := if n = 0 then zero else a
  nsmul_zero := by intro a; rfl
  nsmul_succ := by
    intro n ⟨a⟩
    cases n with
    | zero => cases a <;> rfl
    | succ k => cases a <;> rfl
  mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by rintro ⟨a⟩; cases a <;> rfl
  mul_one := by rintro ⟨a⟩; cases a <;> rfl
  mul_comm := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl
  zero_mul := by rintro ⟨a⟩; cases a <;> rfl
  mul_zero := by rintro ⟨a⟩; cases a <;> rfl
  left_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl

public instance : Nontrivial BoolSemiring :=
  ⟨⟨⟨false⟩, ⟨true⟩, by decide⟩⟩

public instance : NoZeroDivisors BoolSemiring where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    rintro ⟨a⟩ ⟨b⟩ h
    cases a <;> cases b <;> simp_all [HMul.hMul, Mul.mul, OfNat.ofNat, Zero.zero, mul, zero]

@[simp] public theorem zero_val : (0 : BoolSemiring).val = false := rfl

@[simp] public theorem one_val : (1 : BoolSemiring).val = true := rfl

@[simp] public theorem add_val (a b : BoolSemiring) : (a + b).val = (a.val || b.val) := rfl

@[simp] public theorem mul_val (a b : BoolSemiring) : (a * b).val = (a.val && b.val) := rfl

@[simp] public theorem mk_false : (⟨false⟩ : BoolSemiring) = 0 := rfl

@[simp] public theorem mk_true : (⟨true⟩ : BoolSemiring) = 1 := rfl

public theorem eq_zero_or_eq_one (a : BoolSemiring) : a = 0 ∨ a = 1 := by
  rcases a with ⟨b⟩
  cases b <;> simp

public theorem ne_zero_iff_eq_one (a : BoolSemiring) : a ≠ 0 ↔ a = 1 := by
  rcases a with ⟨b⟩
  cases b <;> simp

public theorem add_self (a : BoolSemiring) : a + a = a := by
  rcases a with ⟨b⟩
  cases b <;> rfl

public theorem natCast_eq_one {n : ℕ} (hn : n ≠ 0) : (n : BoolSemiring) = 1 := by
  induction n with
  | zero => exact absurd rfl hn
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.cast_succ, ih (Nat.succ_ne_zero m), add_self]

/-- Support indicator map `BoolSemiring → K` sending `false ↦ 0` and `true ↦ 1`. -/
@[expose] public def toSemiring (K : Type*) [Zero K] [One K] (b : BoolSemiring) : K :=
  if b.val then 1 else 0

@[simp] public theorem toSemiring_zero (K : Type*) [Zero K] [One K] :
    toSemiring K 0 = 0 := rfl

@[simp] public theorem toSemiring_one (K : Type*) [Zero K] [One K] :
    toSemiring K 1 = 1 := rfl

public theorem toSemiring_mul (K : Type*) [Semiring K] (a b : BoolSemiring) :
    toSemiring K (a * b) = toSemiring K a * toSemiring K b := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩
  cases a <;> cases b <;> simp [toSemiring]

public theorem toSemiring_eq (K : Type*) [Zero K] [One K] (b : BoolSemiring) :
    toSemiring K b = if b.val then 1 else 0 := rfl

/-- Support map `K → BoolSemiring` sending `0 ↦ false` and nonzero elements to `true`. -/
@[expose] public noncomputable def ofSemiring {K : Type*} [Zero K] (x : K) : BoolSemiring :=
  ⟨@decide (x ≠ 0) (Classical.propDecidable _)⟩

public theorem ofSemiring_eq_zero_iff {K : Type*} [Zero K] (x : K) :
    ofSemiring x = 0 ↔ x = 0 := by
  classical
  simp [ofSemiring, BoolSemiring.ext_iff]

public theorem ofSemiring_eq_one_iff {K : Type*} [Zero K] (x : K) :
    ofSemiring x = 1 ↔ x ≠ 0 := by
  classical
  simp [ofSemiring, BoolSemiring.ext_iff]

public theorem ofSemiring_mul {K : Type*} [CommSemiring K] [NoZeroDivisors K] (x y : K) :
    ofSemiring (x * y) = ofSemiring x * ofSemiring y := by
  classical
  ext
  simp [ofSemiring, mul_eq_zero]

public theorem ofSemiring_toSemiring {K : Type*} [Zero K] [One K] [NeZero (1 : K)]
    (b : BoolSemiring) : ofSemiring (toSemiring K b) = b := by
  classical
  rcases b with ⟨b⟩
  cases b <;> simp [ofSemiring, toSemiring, one_ne_zero]

public theorem sum_ne_zero_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    (∑ i ∈ s, f i) ≠ 0 ↔ ∃ i ∈ s, f i ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases eq_zero_or_eq_one (f a) with hfa | hfa
    · simp [hfa, ih]
    · simp [hfa, BoolSemiring.ext_iff]

public theorem prod_ne_zero_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    (∏ i ∈ s, f i) ≠ 0 ↔ ∀ i ∈ s, f i ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ne_eq, mul_eq_zero, not_or]
    simp [ih]

end BoolSemiring

/-- A semiring is zero-sum-free if `a + b = 0` implies `a = 0` and `b = 0`. -/
@[expose] public def IsZeroSumFree (K : Type*) [AddZeroClass K] : Prop :=
  ∀ a b : K, a + b = 0 → a = 0 ∧ b = 0

/-- A commutative semiring whose `{0, 1}`-generated subsemiring `(⊥ : Subsemiring K)` is
zero-sum-free. -/
@[expose] public def HasZeroSumFreePrimeSubsemiring (K : Type*) [CommSemiring K] : Prop :=
  IsZeroSumFree (⊥ : Subsemiring K)

public theorem isZeroSumFree_boolSemiring : IsZeroSumFree BoolSemiring := by
  rintro ⟨a⟩ ⟨b⟩ h
  cases a <;> cases b <;> simp_all [BoolSemiring.ext_iff]

public theorem isZeroSumFree_nat : IsZeroSumFree ℕ := fun _ _ h => Nat.add_eq_zero_iff.mp h

private def natRangeSubsemiring (K : Type*) [CommSemiring K] : Subsemiring K where
  carrier := Set.range (Nat.cast : ℕ → K)
  mul_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m * n, Nat.cast_mul m n⟩
  one_mem' := ⟨1, Nat.cast_one⟩
  add_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, Nat.cast_add m n⟩
  zero_mem' := ⟨0, Nat.cast_zero⟩

public theorem mem_bot_subsemiring_iff {K : Type*} [CommSemiring K] {x : K} :
    x ∈ (⊥ : Subsemiring K) ↔ ∃ n : ℕ, (n : K) = x := by
  constructor
  · intro hx
    have hsub : (⊥ : Subsemiring K) ≤ natRangeSubsemiring K := bot_le
    exact hsub hx
  · rintro ⟨n, rfl⟩
    exact natCast_mem (⊥ : Subsemiring K) n

public theorem hasZeroSumFreePrimeSubsemiring_iff_natCast_ne_zero {K : Type*}
    [CommSemiring K] [Nontrivial K] :
    HasZeroSumFreePrimeSubsemiring K ↔ ∀ n : ℕ, n ≠ 0 → (n : K) ≠ 0 := by
  constructor
  · intro hzsf n hn
    induction n with
    | zero => exact absurd rfl hn
    | succ k _ =>
      intro hzero
      have hmemk : (k : K) ∈ (⊥ : Subsemiring K) := natCast_mem _ k
      have hmem1 : (1 : K) ∈ (⊥ : Subsemiring K) := one_mem _
      have hsum : (⟨(k : K), hmemk⟩ : (⊥ : Subsemiring K)) + ⟨1, hmem1⟩ = 0 := by
        ext
        simpa [Nat.cast_succ] using hzero
      have h1zero := (hzsf _ _ hsum).2
      have : (1 : K) = 0 := congrArg Subtype.val h1zero
      exact one_ne_zero this
  · intro hnat a b hab
    obtain ⟨m, hm⟩ := mem_bot_subsemiring_iff.mp a.2
    obtain ⟨n, hn⟩ := mem_bot_subsemiring_iff.mp b.2
    have hsum : ((m + n : ℕ) : K) = 0 := by
      have hval : a.1 + b.1 = 0 := congrArg Subtype.val hab
      simpa [Nat.cast_add, hm, hn] using hval
    have hmn : m + n = 0 := by
      by_contra hne
      exact hnat (m + n) hne hsum
    have hm0 : m = 0 := Nat.eq_zero_of_add_eq_zero_right hmn
    have hn0 : n = 0 := Nat.eq_zero_of_add_eq_zero_left hmn
    constructor <;> ext
    · simpa [hm0] using hm.symm
    · simpa [hn0] using hn.symm

public theorem hasZeroSumFreePrimeSubsemiring_of_isZeroSumFree {K : Type*} [CommSemiring K]
    (h : IsZeroSumFree K) : HasZeroSumFreePrimeSubsemiring K := by
  intro a b hab
  have hval : a.1 + b.1 = 0 := congrArg Subtype.val hab
  obtain ⟨ha, hb⟩ := h a.1 b.1 hval
  exact ⟨Subtype.ext ha, Subtype.ext hb⟩

public theorem hasZeroSumFreePrimeSubsemiring_boolSemiring :
    HasZeroSumFreePrimeSubsemiring BoolSemiring :=
  hasZeroSumFreePrimeSubsemiring_of_isZeroSumFree isZeroSumFree_boolSemiring

public theorem hasZeroSumFreePrimeSubsemiring_nat :
    HasZeroSumFreePrimeSubsemiring ℕ :=
  hasZeroSumFreePrimeSubsemiring_of_isZeroSumFree isZeroSumFree_nat

public theorem hasZeroSumFreePrimeSubsemiring_real :
    HasZeroSumFreePrimeSubsemiring ℝ := by
  rw [hasZeroSumFreePrimeSubsemiring_iff_natCast_ne_zero]
  intro n hn
  exact Nat.cast_ne_zero.mpr hn

public theorem sum_toSemiring_ne_zero_iff {K : Type*} [CommSemiring K] [Nontrivial K]
    (hzsf : HasZeroSumFreePrimeSubsemiring K) {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    (∑ i ∈ s, BoolSemiring.toSemiring K (f i)) ≠ 0 ↔ ∃ i ∈ s, f i ≠ 0 := by
  classical
  have hsum_eq :
      (∑ i ∈ s, BoolSemiring.toSemiring K (f i)) =
        (((s.filter fun i => f i ≠ 0).card : ℕ) : K) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases BoolSemiring.eq_zero_or_eq_one (f i) with h | h <;> simp [h]
  rw [hsum_eq]
  have hnat := hasZeroSumFreePrimeSubsemiring_iff_natCast_ne_zero.mp hzsf
  constructor
  · intro hne
    have hcard : (s.filter fun i => f i ≠ 0).card ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at hne
      exact hne rfl
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
    exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i, his, hfi⟩
    have hpos : 0 < (s.filter fun j => f j ≠ 0).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨his, hfi⟩⟩
    exact hnat _ (Nat.ne_of_gt hpos)

public theorem prod_ne_zero_iff_of_noZeroDivisors {K : Type*} [CommSemiring K] [Nontrivial K]
    [NoZeroDivisors K] {ι : Type*} (s : Finset ι) (f : ι → K) :
    (∏ i ∈ s, f i) ≠ 0 ↔ ∀ i ∈ s, f i ≠ 0 := by
  rw [ne_eq, Finset.prod_eq_zero_iff]
  push Not
  rfl

public theorem sum_mem_bot_subsemiring {K : Type*} [CommSemiring K] {ι : Type*} (s : Finset ι)
    {f : ι → K} (hf : ∀ i ∈ s, f i ∈ (⊥ : Subsemiring K)) :
    (∑ i ∈ s, f i) ∈ (⊥ : Subsemiring K) :=
  sum_mem hf

end

end Papers.arxiv_2310_04118
