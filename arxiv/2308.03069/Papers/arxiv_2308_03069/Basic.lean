/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "On ideals in quantales --
   I", arXiv:2308.03069, https://arxiv.org/abs/2308.03069. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Ideal
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.UnitInterval

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Foundations and Ideal Operations in Integral Commutative Quantales

This module sets up the core definitions and basic API for ideals in integral commutative
quantales, following Section 1 and Section 2.1 of Amartya Goswami,
*On ideals in quantales, I* (`arXiv:2308.03069`).

## Main declarations

- `IsIntegralQuantale`: typeclass asserting that the multiplicative unit `1` coincides with `⊤`.
- `supNsmul`, `mul_le_inf`, `sup_pow_eq`, `sup_pow_eq_iSup`: elementary arithmetic in integral
  commutative quantales, including the binomial expansion for joins.
- `idealMul`, `idealColon`, `idealSpan`, `annihilator`: product, residual, generated ideal, and
  annihilator on `Order.Ideal Q`.
- `IsMinimalIdeal`, `IsLocalQuantale`, `QuantaleHom`, `idealContraction`, `idealExtension`.
- `IsPrimeIdeal`, `IsMinimalPrimeOver`, `IsSemiprimeIdeal`, `AreCoprimeIdeals`,
  `IsNoetherianQuantale`, `idealRadical`, `IsRadicalIdeal`, `IsNilpotentElem`, `nilradical`,
  `IsReducedQuantale`, `jacobsonRadical`, `IsZeroDivisor`, `IsQuantaleDomain`.
- `IsMultClosed`, `IsSaturatedMultClosed`, `saturation`, `IsPrimaryIdeal`, `IsPPrimaryIdeal`,
  `PrimaryDecomposition`, `IsDecomposableIdeal`, `IsIrreducibleIdeal`,
  `IsStronglyIrreducibleIdeal`, `IsArithmeticQuantale`.
- Concrete examples on power sets, binary relations, lower sets, open sets of `ℝ`, and `[0, 1]`.

## Source correspondence

- Definition `mld` (`IQ.tex:124-137`): `[CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]` together
  with `IsIntegralQuantale Q`.
- Lemma `bip` (`IQ.tex:153-170`): `mul_le_inf`, `mul_bot_eq`, `mul_mono_left`, `mul_mono_both`,
  `sup_pow_eq`, `sup_pow_eq_iSup`.
- Definition `iml` (`IQ.tex:188-197`): `Order.Ideal Q` from `Mathlib.Order.Ideal`.
- Definition `opi` (`IQ.tex:213-232`) and Lemma (`IQ.tex:238-240`): `idealMul`, `idealColon`,
  `sInf`, `sSup`.
- Definition `igs` (`IQ.tex:255-257`) and Lemma `idss` (`IQ.tex:262-265`): `idealSpan`,
  `idealSpan_inter_le`, and counterexample `not_forall_idealSpan_inter_eq`.
- Examples (`IQ.tex:277-339`): `examplePowerSetIdeal`, `exampleRelIdeal`, `exampleLowerSetIdeal`,
  `exampleOpensRealIdeal`, `exampleUnitIntervalIdeal`.
-/

public section

universe u

namespace Papers.arxiv_2308_03069

open scoped Quantale

/-- An integral quantale is a unital quantale whose multiplicative identity `1` equals the top
element `⊤`. -/
class IsIntegralQuantale (Q : Type*) [MulOneClass Q] [LE Q] [OrderTop Q] : Prop where
  /-- The multiplicative identity equals the top element. -/
  one_eq_top : (1 : Q) = ⊤

attribute [simp] IsIntegralQuantale.one_eq_top

/-- The `n`-fold join `x ⊔ ⋯ ⊔ x` (`n` copies of `x`) in a complete lattice, returning `⊥` when
`n = 0` and `x` when `0 < n`. -/
@[expose] def supNsmul {Q : Type*} [CompleteLattice Q] (n : ℕ) (x : Q) : Q :=
  ⨆ _ : Fin n, x

/-- Definitional formula for `supNsmul`. -/
theorem supNsmul_def {Q : Type*} [CompleteLattice Q] (n : ℕ) (x : Q) :
    supNsmul n x = ⨆ _ : Fin n, x := rfl

/-- For `n = 0`, `supNsmul 0 x = ⊥`. -/
@[simp]
theorem supNsmul_zero {Q : Type*} [CompleteLattice Q] (x : Q) : supNsmul 0 x = ⊥ := by
  simp [supNsmul]

/-- For every positive natural number `n`, the `n`-fold join of `x` with itself equals `x`. -/
@[simp]
theorem supNsmul_of_pos {Q : Type*} [CompleteLattice Q] {n : ℕ} (hn : 0 < n) (x : Q) :
    supNsmul n x = x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp [supNsmul]

/-- Every element in an integral quantale is bounded above by `1`. -/
theorem le_one_of_integral {Q : Type*} [MulOneClass Q] [LE Q] [OrderTop Q]
    [IsIntegralQuantale Q] (x : Q) : x ≤ 1 := by
  rw [IsIntegralQuantale.one_eq_top]
  exact le_top

/-- In an integral quantale, `x * y ≤ x`. -/
theorem mul_le_left {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (x y : Q) : x * y ≤ x := by
  have hy : y ≤ 1 := le_one_of_integral y
  calc
    x * y ≤ x * 1 := by gcongr
    _ = x := mul_one x

/-- In an integral quantale, `x * y ≤ y`. -/
theorem mul_le_right {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (x y : Q) : x * y ≤ y := by
  rw [mul_comm]
  exact mul_le_left y x

/-- Lemma `bip`(1): in an integral quantale, `x * y ≤ x ⊓ y` for all `x, y : Q`. -/
theorem mul_le_inf {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (x y : Q) : x * y ≤ x ⊓ y :=
  le_inf (mul_le_left x y) (mul_le_right x y)

/-- Lemma `bip`(2): multiplication by `⊥` on the right yields `⊥`. -/
theorem mul_bot_eq {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q] (x : Q) :
    x * ⊥ = ⊥ :=
  Quantale.mul_bot

/-- Lemma `bip`(3): left multiplication preserves order. -/
theorem mul_mono_left {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    {x y : Q} (h : x ≤ y) (z : Q) : x * z ≤ y * z := by
  gcongr

/-- Lemma `bip`(4): multiplication is monotone in both arguments. -/
theorem mul_mono_both {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    {x y u v : Q} (hxy : x ≤ y) (huv : u ≤ v) : x * u ≤ y * v := by
  gcongr

/-- Powers in an integral quantale are bounded above by the base for `0 < n`. -/
theorem pow_le_self {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] {x : Q} {n : ℕ} (hn : 0 < n) : x ^ n ≤ x := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact (mul_le_left _ _).trans (ih (Nat.succ_pos k))

/-- Powers in an integral quantale are antitone in positive exponents. -/
theorem pow_anti {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] {x : Q} {m n : ℕ} (hmn : m ≤ n) : x ^ n ≤ x ^ m := by
  rcases Nat.exists_eq_add_of_le hmn with ⟨d, rfl⟩
  rw [pow_add]
  exact mul_le_left _ _

/-- Simplified binomial expansion `(x ⊔ y) ^ n = ⨆ k ∈ Finset.Iic n, x ^ (n - k) * y ^ k`. -/
theorem sup_pow_eq_iSup {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (x y : Q) :
    ∀ {n : ℕ}, 0 < n → (x ⊔ y) ^ n = ⨆ k ∈ Finset.Iic n, x ^ (n - k) * y ^ k
  | 0, hn => (lt_irrefl 0 hn).elim
  | 1, _ => by
    rw [pow_one]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · refine le_trans ?_ (le_iSup₂ (f := fun k _ ↦ x ^ (1 - k) * y ^ k) 0 (by simp))
        simp [-IsIntegralQuantale.one_eq_top]
      · refine le_trans ?_ (le_iSup₂ (f := fun k _ ↦ x ^ (1 - k) * y ^ k) 1 (by simp))
        simp [-IsIntegralQuantale.one_eq_top]
    · refine iSup₂_le fun k hk ↦ ?_
      rw [Finset.mem_Iic] at hk
      interval_cases k
      · simp [-IsIntegralQuantale.one_eq_top]
      · simp [-IsIntegralQuantale.one_eq_top]
  | n + 2, _ => by
    have ih := sup_pow_eq_iSup x y (n := n + 1) (Nat.succ_pos n)
    have hprop : ∀ (p : Prop) (a b : Q), (⨆ _ : p, a) * b = ⨆ _ : p, a * b :=
      fun p a b ↦ by by_cases hp : p <;> simp [hp]
    rw [pow_succ, ih, Quantale.iSup_mul_distrib]
    simp_rw [hprop, Quantale.mul_sup_distrib (α := Q)]
    apply le_antisymm
    · refine iSup₂_le fun k hk ↦ ?_
      rw [Finset.mem_Iic] at hk
      refine sup_le ?_ ?_
      · have hk' : k ∈ Finset.Iic (n + 2) := Finset.mem_Iic.mpr (Nat.le_succ_of_le hk)
        have hsub : n + 2 - k = n + 1 - k + 1 := by omega
        have hterm : x ^ (n + 1 - k) * y ^ k * x = x ^ (n + 2 - k) * y ^ k := by
          rw [hsub, pow_succ]
          ac_rfl
        rw [hterm]
        exact le_iSup₂ (f := fun j _ ↦ x ^ (n + 2 - j) * y ^ j) k hk'
      · have hk' : k + 1 ∈ Finset.Iic (n + 2) := Finset.mem_Iic.mpr (Nat.succ_le_succ hk)
        have hterm : x ^ (n + 1 - k) * y ^ k * y = x ^ (n + 2 - (k + 1)) * y ^ (k + 1) := by
          rw [Nat.succ_sub_succ_eq_sub, pow_succ]
          ac_rfl
        rw [hterm]
        exact le_iSup₂ (f := fun j _ ↦ x ^ (n + 2 - j) * y ^ j) (k + 1) hk'
    · refine iSup₂_le fun k hk ↦ ?_
      rw [Finset.mem_Iic] at hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have h0 : 0 ∈ Finset.Iic (n + 1) := Finset.mem_Iic.mpr (Nat.zero_le _)
        refine le_trans ?_ (le_iSup₂ (f := fun j _ ↦
          x ^ (n + 1 - j) * y ^ j * x ⊔ x ^ (n + 1 - j) * y ^ j * y) 0 h0)
        simp only [Nat.sub_zero, pow_zero, mul_one, pow_succ]
        exact le_sup_left
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
        have hj : j ∈ Finset.Iic (n + 1) := Finset.mem_Iic.mpr (Nat.le_of_succ_le_succ hk)
        refine le_trans ?_ (le_iSup₂ (f := fun m _ ↦
          x ^ (n + 1 - m) * y ^ m * x ⊔ x ^ (n + 1 - m) * y ^ m * y) j hj)
        have hterm : x ^ (n + 2 - (j + 1)) * y ^ (j + 1) = x ^ (n + 1 - j) * y ^ j * y := by
          rw [Nat.succ_sub_succ_eq_sub, pow_succ]
          ac_rfl
        rw [hterm]
        exact le_sup_right

/-- Lemma `bip`(5): binomial formula `(x ⊔ y) ^ n = ⨆ k ∈ Finset.Iic n, supNsmul (n.choose k)
(x ^ (n - k) * y ^ k)` for every positive integer `n`. -/
theorem sup_pow_eq {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (x y : Q) {n : ℕ} (hn : 0 < n) :
    (x ⊔ y) ^ n = ⨆ k ∈ Finset.Iic n, supNsmul (Nat.choose n k) (x ^ (n - k) * y ^ k) := by
  rw [sup_pow_eq_iSup x y hn]
  refine iSup_congr fun k ↦ iSup_congr fun hk ↦ ?_
  rw [supNsmul_of_pos (Nat.choose_pos (Finset.mem_Iic.mp hk))]

/-- Product `I * J` of two ideals in an integral commutative quantale (Definition `opi`(3)). -/
def idealMul {Q : Type*} [Mul Q] [CompleteLattice Q] (I J : Order.Ideal Q) : Order.Ideal Q where
  carrier := {l : Q | ∃ s : Finset (Q × Q), (∀ p ∈ s, p.1 ∈ I ∧ p.2 ∈ J) ∧
    l ≤ s.sup (fun p ↦ p.1 * p.2)}
  lower' := fun _ _ hxy ⟨s, hs, hy⟩ ↦ ⟨s, hs, hxy.trans hy⟩
  nonempty' := ⟨⊥, ⟨∅, by simp, by simp⟩⟩
  directed' := fun x ⟨s₁, hs₁, hx⟩ y ⟨s₂, hs₂, hy⟩ ↦ by
    classical
    refine ⟨x ⊔ y, ⟨s₁ ∪ s₂, fun p hp ↦ ?_, ?_⟩, le_sup_left, le_sup_right⟩
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact hs₁ p hp
      · exact hs₂ p hp
    · rw [Finset.sup_union]
      exact sup_le_sup hx hy

/-- Definitional characterization of membership in `idealMul I J`. -/
theorem mem_idealMul_iff {Q : Type*} [Mul Q] [CompleteLattice Q] {I J : Order.Ideal Q} {l : Q} :
    l ∈ idealMul I J ↔ ∃ s : Finset (Q × Q), (∀ p ∈ s, p.1 ∈ I ∧ p.2 ∈ J) ∧
      l ≤ s.sup (fun p ↦ p.1 * p.2) := Iff.rfl

/-- If `x ∈ I` and `y ∈ J`, then `x * y ∈ idealMul I J`. -/
theorem mul_mem_idealMul {Q : Type*} [Mul Q] [CompleteLattice Q] {I J : Order.Ideal Q}
    {x y : Q} (hx : x ∈ I) (hy : y ∈ J) :
    x * y ∈ idealMul I J :=
  ⟨{(x, y)}, by simp [hx, hy], by simp⟩

/-- Multiplication of ideals is monotone in both arguments. -/
theorem idealMul_mono {Q : Type*} [Mul Q] [CompleteLattice Q] {I₁ I₂ J₁ J₂ : Order.Ideal Q}
    (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    idealMul I₁ J₁ ≤ idealMul I₂ J₂ := by
  rintro l ⟨s, hs, hl⟩
  exact ⟨s, fun p hp ↦ ⟨hI (hs p hp).1, hJ (hs p hp).2⟩, hl⟩

/-- Every product `idealMul I J` is contained in `I ⊓ J`. -/
theorem idealMul_le_inf {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I J : Order.Ideal Q) : idealMul I J ≤ I ⊓ J := by
  rintro l ⟨s, hs, hl⟩
  rw [Order.Ideal.mem_inf]
  refine ⟨I.lower hl ((Order.Ideal.finsetSup_mem_iff I).mpr fun p hp ↦ ?_),
    J.lower hl ((Order.Ideal.finsetSup_mem_iff J).mpr fun p hp ↦ ?_)⟩
  · exact I.lower (mul_le_left p.1 p.2) (hs p hp).1
  · exact J.lower (mul_le_right p.1 p.2) (hs p hp).2

/-- Residual `(I : J)` of an ideal `I` by an ideal `J` (Definition `opi`(4)). -/
def idealColon {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    (I J : Order.Ideal Q) : Order.Ideal Q where
  carrier := {x : Q | ∀ j ∈ J, x * j ∈ I}
  lower' := fun _ _ hxy hy j hj ↦ I.lower (mul_mono_left hxy j) (hy j hj)
  nonempty' := ⟨⊥, fun j _ ↦ by rw [Quantale.bot_mul]; exact I.bot_mem⟩
  directed' := fun x hx y hy ↦ ⟨x ⊔ y, fun j hj ↦ by
    rw [Quantale.sup_mul_distrib]
    exact I.sup_mem (hx j hj) (hy j hj), le_sup_left, le_sup_right⟩

/-- Membership characterization for `idealColon I J`. -/
@[simp]
theorem mem_idealColon_iff {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    {I J : Order.Ideal Q} {x : Q} :
    x ∈ idealColon I J ↔ ∀ j ∈ J, x * j ∈ I := Iff.rfl

/-- Residuation Galois connection: `idealMul I J ≤ K ↔ I ≤ idealColon K J`. -/
theorem idealMul_le_iff_le_idealColon {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    {I J K : Order.Ideal Q} :
    idealMul I J ≤ K ↔ I ≤ idealColon K J := by
  constructor
  · intro h i hi j hj
    exact h (mul_mem_idealMul hi hj)
  · rintro h l ⟨s, hs, hl⟩
    refine K.lower hl ((Order.Ideal.finsetSup_mem_iff K).mpr fun p hp ↦ ?_)
    exact h (hs p hp).1 p.2 (hs p hp).2

/-- Ideal generated by a subset `S ⊆ Q` (Definition `igs`). -/
def idealSpan {Q : Type*} [Mul Q] [CompleteLattice Q] (S : Set Q) : Order.Ideal Q where
  carrier := {x : Q | ∃ s : Finset (Q × Q), (∀ p ∈ s, p.2 ∈ S) ∧
    x ≤ s.sup (fun p ↦ p.1 * p.2)}
  lower' := fun _ _ hxy ⟨s, hs, hy⟩ ↦ ⟨s, hs, hxy.trans hy⟩
  nonempty' := ⟨⊥, ⟨∅, by simp, by simp⟩⟩
  directed' := fun x ⟨s₁, hs₁, hx⟩ y ⟨s₂, hs₂, hy⟩ ↦ by
    classical
    refine ⟨x ⊔ y, ⟨s₁ ∪ s₂, fun p hp ↦ ?_, ?_⟩, le_sup_left, le_sup_right⟩
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact hs₁ p hp
      · exact hs₂ p hp
    · rw [Finset.sup_union]
      exact sup_le_sup hx hy

/-- Definitional characterization of membership in `idealSpan S`. -/
theorem mem_idealSpan_iff {Q : Type*} [Mul Q] [CompleteLattice Q] {S : Set Q} {x : Q} :
    x ∈ idealSpan S ↔ ∃ s : Finset (Q × Q), (∀ p ∈ s, p.2 ∈ S) ∧
      x ≤ s.sup (fun p ↦ p.1 * p.2) := Iff.rfl

/-- Every element of `S` belongs to `idealSpan S`. -/
theorem subset_idealSpan {Q : Type*} [CommMonoid Q] [CompleteLattice Q] (S : Set Q) :
    S ⊆ idealSpan S := by
  intro s hs
  refine ⟨{(1, s)}, by simp [hs], ?_⟩
  rw [Finset.sup_singleton, one_mul]

/-- `idealSpan S ≤ I` if and only if `S ⊆ I`. -/
@[simp]
theorem idealSpan_le_iff {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] {S : Set Q} {I : Order.Ideal Q} :
    idealSpan S ≤ I ↔ S ⊆ I := by
  constructor
  · intro h
    exact (subset_idealSpan S).trans h
  · rintro h x ⟨s, hs, hx⟩
    refine I.lower hx ((Order.Ideal.finsetSup_mem_iff I).mpr fun p hp ↦ ?_)
    exact I.lower (mul_le_right p.1 p.2) (h (hs p hp))

/-- `idealSpan S` equals the infimum of all ideals containing `S`. -/
theorem idealSpan_eq_sInf {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (S : Set Q) :
    idealSpan S = sInf {I : Order.Ideal Q | S ⊆ I} := by
  apply le_antisymm
  · rw [le_sInf_iff]
    intro I hI
    exact idealSpan_le_iff.mpr hI
  · exact sInf_le (idealSpan_le_iff.mp le_rfl)

/-- `idealSpan` is monotone. -/
theorem idealSpan_mono {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] {S T : Set Q} (h : S ⊆ T) : idealSpan S ≤ idealSpan T :=
  idealSpan_le_iff.mpr (h.trans (subset_idealSpan T))

/-- The principal ideal generated by `{s}` equals `Order.Ideal.principal s`. -/
@[simp]
theorem idealSpan_singleton {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (s : Q) : idealSpan ({s} : Set Q) = Order.Ideal.principal s := by
  apply le_antisymm
  · rw [idealSpan_le_iff, Set.singleton_subset_iff]
    exact Order.Ideal.mem_principal_self
  · rw [Order.Ideal.principal_le_iff]
    exact subset_idealSpan {s} rfl

/-- Valid half of Lemma `idss`: `idealSpan (S ∩ T) ≤ idealSpan S ⊓ idealSpan T`. -/
theorem idealSpan_inter_le {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (S T : Set Q) : idealSpan (S ∩ T) ≤ idealSpan S ⊓ idealSpan T :=
  le_inf (idealSpan_mono Set.inter_subset_left) (idealSpan_mono Set.inter_subset_right)

/-- Annihilator of a subset `S ⊆ Q`. -/
def annihilator {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    (S : Set Q) : Order.Ideal Q where
  carrier := {x : Q | ∀ s ∈ S, x * s = ⊥}
  lower' := fun x y hxy hy s hs ↦ by
    apply le_bot_iff.mp
    calc
      y * s ≤ x * s := mul_mono_left hxy s
      _ = ⊥ := hy s hs
  nonempty' := ⟨⊥, fun s _ ↦ Quantale.bot_mul⟩
  directed' := fun x hx y hy ↦ ⟨x ⊔ y, fun s hs ↦ by
    rw [Quantale.sup_mul_distrib, hx s hs, hy s hs, sup_idem], le_sup_left, le_sup_right⟩

/-- Membership characterization for `annihilator S`. -/
@[simp]
theorem mem_annihilator_iff {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]
    {S : Set Q} {x : Q} :
    x ∈ annihilator S ↔ ∀ s ∈ S, x * s = ⊥ := Iff.rfl

/-- The radical `rad(I)` of an ideal `I` consists of elements `x` with `x ^ n ∈ I` for some
`0 < n`. -/
def idealRadical {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I : Order.Ideal Q) : Order.Ideal Q where
  carrier := {x : Q | ∃ n : ℕ, 0 < n ∧ x ^ n ∈ I}
  lower' := fun _ _ hxy ⟨n, hn, hy⟩ ↦ ⟨n, hn, I.lower (pow_le_pow_left' hxy n) hy⟩
  nonempty' := ⟨⊥, 1, Nat.one_pos, by rw [pow_one]; exact I.bot_mem⟩
  directed' := fun x ⟨n, hn, hx⟩ y ⟨m, hm, hy⟩ ↦ by
    refine ⟨x ⊔ y, ⟨n + m, Nat.add_pos_left hn m, ?_⟩, le_sup_left, le_sup_right⟩
    rw [sup_pow_eq_iSup x y (Nat.add_pos_left hn m), Order.Ideal.biSup_finset_mem_iff]
    intro k hk
    rw [Finset.mem_Iic] at hk
    by_cases hkm : m ≤ k
    · exact I.lower ((mul_le_right _ _).trans (pow_anti hkm)) hy
    · push Not at hkm
      have hnk : n ≤ n + m - k := by omega
      exact I.lower ((mul_le_left _ _).trans (pow_anti hnk)) hx

/-- Membership characterization for `idealRadical I`. -/
@[simp]
theorem mem_idealRadical_iff {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] {I : Order.Ideal Q} {x : Q} :
    x ∈ idealRadical I ↔ ∃ n : ℕ, 0 < n ∧ x ^ n ∈ I := Iff.rfl

/-- The nilradical of `Q` is the radical of the zero ideal `⊥`. -/
def nilradical (Q : Type*) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] : Order.Ideal Q :=
  idealRadical (⊥ : Order.Ideal Q)

/-- Membership in `nilradical Q` is equivalent to nilpotence. -/
@[simp]
theorem mem_nilradical_iff {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] {x : Q} :
    x ∈ nilradical Q ↔ ∃ n : ℕ, 0 < n ∧ x ^ n = ⊥ := by
  rw [nilradical, mem_idealRadical_iff]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ le_bot_iff.mp h, fun h ↦ by rw [h]; exact (⊥ : Order.Ideal Q).bot_mem⟩

/-- An ideal `I` is minimal if `I ≠ ⊥` and `I` contains no nonzero ideal properly. -/
def IsMinimalIdeal {Q : Type*} [CompleteLattice Q] (I : Order.Ideal Q) : Prop :=
  I ≠ ⊥ ∧ ∀ J : Order.Ideal Q, J ≠ ⊥ → J ≤ I → J = I

/-- A quantale is local if it possesses a unique maximal ideal. -/
def IsLocalQuantale (Q : Type*) [CompleteLattice Q] : Prop :=
  ∃! M : Order.Ideal Q, M.IsMaximal

/-- A proper ideal `P` is prime if `x * y ∈ P` implies `x ∈ P ∨ y ∈ P`. -/
def IsPrimeIdeal {Q : Type*} [Mul Q] [CompleteLattice Q] (P : Order.Ideal Q) : Prop :=
  P.IsProper ∧ ∀ x y : Q, x * y ∈ P → x ∈ P ∨ y ∈ P

/-- `P` is a minimal prime ideal over `I` if `P` is minimal among prime ideals containing `I`. -/
def IsMinimalPrimeOver {Q : Type*} [Mul Q] [CompleteLattice Q] (I P : Order.Ideal Q) : Prop :=
  Minimal (fun J : Order.Ideal Q ↦ IsPrimeIdeal J ∧ I ≤ J) P

/-- A proper ideal `I` is semiprime if `x ^ 2 ∈ I` implies `x ∈ I`. -/
def IsSemiprimeIdeal {Q : Type*} [Monoid Q] [CompleteLattice Q] (I : Order.Ideal Q) : Prop :=
  I.IsProper ∧ ∀ x : Q, x ^ 2 ∈ I → x ∈ I

/-- Two ideals `I` and `J` are coprime if `I ⊔ J = ⊤`. -/
def AreCoprimeIdeals {Q : Type*} [CompleteLattice Q] (I J : Order.Ideal Q) : Prop :=
  I ⊔ J = ⊤

/-- A quantale `Q` is Noetherian if every ascending chain of ideals in `Q` stabilizes. -/
def IsNoetherianQuantale (Q : Type*) [CompleteLattice Q] : Prop :=
  WellFounded ((· > ·) : Order.Ideal Q → Order.Ideal Q → Prop)

/-- An ideal `I` is radical if `idealRadical I = I`. -/
def IsRadicalIdeal {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I : Order.Ideal Q) : Prop :=
  idealRadical I = I

/-- An element `x : Q` is nilpotent if `x ^ n = ⊥` for some positive integer `n`. -/
def IsNilpotentElem {Q : Type*} [Monoid Q] [LE Q] [OrderBot Q] (x : Q) : Prop :=
  ∃ n : ℕ, 0 < n ∧ x ^ n = ⊥

/-- A quantale `Q` is reduced if its nilradical equals `⊥`. -/
def IsReducedQuantale (Q : Type*) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] : Prop :=
  nilradical Q = ⊥

/-- The Jacobson radical of `Q` is the infimum of all maximal ideals in `Q`. -/
def jacobsonRadical (Q : Type*) [CompleteLattice Q] : Order.Ideal Q :=
  sInf {M : Order.Ideal Q | M.IsMaximal}

/-- Membership characterization for `jacobsonRadical Q`. -/
@[simp]
theorem mem_jacobsonRadical_iff {Q : Type*} [CompleteLattice Q] {x : Q} :
    x ∈ jacobsonRadical Q ↔ ∀ M : Order.Ideal Q, M.IsMaximal → x ∈ M := by
  simp [jacobsonRadical]

/-- An element `x : Q` is a zero-divisor if there exists `y ≠ ⊥` with `x * y = ⊥`. -/
def IsZeroDivisor {Q : Type*} [Mul Q] [LE Q] [OrderBot Q] (x : Q) : Prop :=
  ∃ y : Q, y ≠ ⊥ ∧ x * y = ⊥

/-- A quantale `Q` is a quantale domain if `⊥ ≠ ⊤` and `x * y = ⊥` implies `x = ⊥ ∨ y = ⊥`. -/
def IsQuantaleDomain (Q : Type*) [Mul Q] [LE Q] [BoundedOrder Q] : Prop :=
  (⊥ : Q) ≠ ⊤ ∧ ∀ x y : Q, x * y = ⊥ → x = ⊥ ∨ y = ⊥

/-- A subset `S ⊆ Q` is multiplicatively closed if `⊤ ∈ S` and `S` is closed under `*`. -/
def IsMultClosed {Q : Type*} [Mul Q] [LE Q] [OrderTop Q] (S : Set Q) : Prop :=
  (⊤ : Q) ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S

/-- A subset `S ⊆ Q` is saturated multiplicatively closed if it is multiplicatively closed and
`x * y ∈ S` implies `x ∈ S ∧ y ∈ S`. -/
def IsSaturatedMultClosed {Q : Type*} [Mul Q] [LE Q] [OrderTop Q] (S : Set Q) : Prop :=
  IsMultClosed S ∧ ∀ x y : Q, x * y ∈ S → x ∈ S ∧ y ∈ S

/-- The saturation of a subset `S ⊆ Q` is `{x : Q | ∃ y : Q, x * y ∈ S}`. -/
def saturation {Q : Type*} [Mul Q] (S : Set Q) : Set Q :=
  {x : Q | ∃ y : Q, x * y ∈ S}

/-- Membership characterization for `saturation S`. -/
@[simp]
theorem mem_saturation_iff {Q : Type*} [Mul Q] {S : Set Q} {x : Q} :
    x ∈ saturation S ↔ ∃ y : Q, x * y ∈ S := Iff.rfl

/-- A proper ideal `P` is primary if `x * y ∈ P` implies `x ∈ P` or `y ^ n ∈ P` for some
`0 < n`. -/
def IsPrimaryIdeal {Q : Type*} [Monoid Q] [CompleteLattice Q] (P : Order.Ideal Q) : Prop :=
  P.IsProper ∧ ∀ x y : Q, x * y ∈ P → x ∈ P ∨ ∃ n : ℕ, 0 < n ∧ y ^ n ∈ P

/-- An ideal `P'` is `P`-primary if `P'` is primary and `idealRadical P' = P`. -/
def IsPPrimaryIdeal {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (P P' : Order.Ideal Q) : Prop :=
  IsPrimaryIdeal P' ∧ idealRadical P' = P

/-- A finite primary decomposition `I = ⨅ i, comp i` of an ideal `I`. -/
structure PrimaryDecomposition {Q : Type u} [Monoid Q] [CompleteLattice Q] (I : Order.Ideal Q) where
  /-- Indexing type of primary components. -/
  ι : Type u
  /-- Finiteness of the index set. -/
  [fintype : Fintype ι]
  /-- Primary components indexed by `ι`. -/
  comp : ι → Order.Ideal Q
  /-- Every component is a primary ideal. -/
  primary : ∀ i : ι, IsPrimaryIdeal (comp i)
  /-- The infimum of the components equals `I`. -/
  inf_eq : ⨅ i : ι, comp i = I

attribute [scoped instance] PrimaryDecomposition.fintype

/-- A primary decomposition `d` is minimal if the radicals of its components are pairwise distinct
and no component contains the infimum of the remaining components. -/
def PrimaryDecomposition.IsMinimal {Q : Type u} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] {I : Order.Ideal Q} (d : PrimaryDecomposition I) : Prop :=
  Function.Injective (fun i : d.ι ↦ idealRadical (d.comp i)) ∧
    ∀ i : d.ι, ¬ (⨅ (j : d.ι) (_ : j ≠ i), d.comp j ≤ d.comp i)

/-- An ideal `I` is decomposable if it admits a primary decomposition. -/
def IsDecomposableIdeal {Q : Type u} [Monoid Q] [CompleteLattice Q] (I : Order.Ideal Q) : Prop :=
  Nonempty (PrimaryDecomposition I)

/-- Index `i` of a primary decomposition `d` is isolated if `idealRadical (d.comp i)` is minimal
among `{idealRadical (d.comp j) | j : d.ι}`. -/
def PrimaryDecomposition.IsIsolatedIndex {Q : Type u} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {I : Order.Ideal Q} (d : PrimaryDecomposition I)
    (i : d.ι) : Prop :=
  Minimal (fun P : Order.Ideal Q ↦ ∃ j : d.ι, idealRadical (d.comp j) = P)
    (idealRadical (d.comp i))

/-- Index `i` of a primary decomposition `d` is embedded if it is not isolated. -/
def PrimaryDecomposition.IsEmbeddedIndex {Q : Type u} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {I : Order.Ideal Q} (d : PrimaryDecomposition I)
    (i : d.ι) : Prop :=
  ¬ d.IsIsolatedIndex i

/-- An ideal `I` is irreducible if `J ⊓ J' = I` implies `J = I ∨ J' = I`. -/
def IsIrreducibleIdeal {Q : Type*} [CompleteLattice Q] (I : Order.Ideal Q) : Prop :=
  ∀ J J' : Order.Ideal Q, J ⊓ J' = I → J = I ∨ J' = I

/-- An ideal `I` is strongly irreducible if `J ⊓ J' ≤ I` implies `J ≤ I ∨ J' ≤ I`. -/
def IsStronglyIrreducibleIdeal {Q : Type*} [CompleteLattice Q] (I : Order.Ideal Q) : Prop :=
  ∀ J J' : Order.Ideal Q, J ⊓ J' ≤ I → J ≤ I ∨ J' ≤ I

/-- A quantale `Q` is arithmetic if its lattice of ideals `Order.Ideal Q` is distributive
(used in `IQ.tex:1208-1220`, following Iséki 1956). -/
def IsArithmeticQuantale (Q : Type*) [CompleteLattice Q] : Prop :=
  ∀ I J K : Order.Ideal Q, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)

/-- Definitional formula for `IsMinimalIdeal`. -/
theorem isMinimalIdeal_def {Q : Type*} [CompleteLattice Q] (I : Order.Ideal Q) :
    IsMinimalIdeal I ↔ I ≠ ⊥ ∧ ∀ J : Order.Ideal Q, J ≠ ⊥ → J ≤ I → J = I := Iff.rfl

/-- Definitional formula for `IsLocalQuantale`. -/
theorem isLocalQuantale_def (Q : Type*) [CompleteLattice Q] :
    IsLocalQuantale Q ↔ ∃! M : Order.Ideal Q, M.IsMaximal := Iff.rfl

/-- Definitional formula for `IsPrimeIdeal`. -/
theorem isPrimeIdeal_def {Q : Type*} [Mul Q] [CompleteLattice Q] (P : Order.Ideal Q) :
    IsPrimeIdeal P ↔ P.IsProper ∧ ∀ x y : Q, x * y ∈ P → x ∈ P ∨ y ∈ P := Iff.rfl

/-- Definitional formula for `IsMinimalPrimeOver`. -/
theorem isMinimalPrimeOver_def {Q : Type*} [Mul Q] [CompleteLattice Q] (I P : Order.Ideal Q) :
    IsMinimalPrimeOver I P ↔ Minimal (fun J : Order.Ideal Q ↦ IsPrimeIdeal J ∧ I ≤ J) P := Iff.rfl

/-- Definitional formula for `IsSemiprimeIdeal`. -/
theorem isSemiprimeIdeal_def {Q : Type*} [Monoid Q] [CompleteLattice Q] (I : Order.Ideal Q) :
    IsSemiprimeIdeal I ↔ I.IsProper ∧ ∀ x : Q, x ^ 2 ∈ I → x ∈ I := Iff.rfl

/-- Definitional formula for `AreCoprimeIdeals`. -/
theorem areCoprimeIdeals_def {Q : Type*} [CompleteLattice Q] (I J : Order.Ideal Q) :
    AreCoprimeIdeals I J ↔ I ⊔ J = ⊤ := Iff.rfl

/-- Definitional formula for `IsNoetherianQuantale`. -/
theorem isNoetherianQuantale_def (Q : Type*) [CompleteLattice Q] :
    IsNoetherianQuantale Q ↔
      WellFounded ((· > ·) : Order.Ideal Q → Order.Ideal Q → Prop) :=
  Iff.rfl

/-- Definitional formula for `IsRadicalIdeal`. -/
theorem isRadicalIdeal_def {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (I : Order.Ideal Q) :
    IsRadicalIdeal I ↔ idealRadical I = I := Iff.rfl

/-- Definitional formula for `IsNilpotentElem`. -/
theorem isNilpotentElem_def {Q : Type*} [Monoid Q] [LE Q] [OrderBot Q] (x : Q) :
    IsNilpotentElem x ↔ ∃ n : ℕ, 0 < n ∧ x ^ n = ⊥ := Iff.rfl

/-- Definitional formula for `IsReducedQuantale`. -/
theorem isReducedQuantale_def (Q : Type*) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] :
    IsReducedQuantale Q ↔ nilradical Q = ⊥ := Iff.rfl

/-- Definitional formula for `IsZeroDivisor`. -/
theorem isZeroDivisor_def {Q : Type*} [Mul Q] [LE Q] [OrderBot Q] (x : Q) :
    IsZeroDivisor x ↔ ∃ y : Q, y ≠ ⊥ ∧ x * y = ⊥ := Iff.rfl

/-- Definitional formula for `IsQuantaleDomain`. -/
theorem isQuantaleDomain_def (Q : Type*) [Mul Q] [LE Q] [BoundedOrder Q] :
    IsQuantaleDomain Q ↔ (⊥ : Q) ≠ ⊤ ∧ ∀ x y : Q, x * y = ⊥ → x = ⊥ ∨ y = ⊥ := Iff.rfl

/-- Definitional formula for `IsMultClosed`. -/
theorem isMultClosed_def {Q : Type*} [Mul Q] [LE Q] [OrderTop Q] (S : Set Q) :
    IsMultClosed S ↔ (⊤ : Q) ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := Iff.rfl

/-- Definitional formula for `IsSaturatedMultClosed`. -/
theorem isSaturatedMultClosed_def {Q : Type*} [Mul Q] [LE Q] [OrderTop Q] (S : Set Q) :
    IsSaturatedMultClosed S ↔ IsMultClosed S ∧ ∀ x y : Q, x * y ∈ S → x ∈ S ∧ y ∈ S := Iff.rfl

/-- Definitional formula for `IsPrimaryIdeal`. -/
theorem isPrimaryIdeal_def {Q : Type*} [Monoid Q] [CompleteLattice Q] (P : Order.Ideal Q) :
    IsPrimaryIdeal P ↔
      P.IsProper ∧ ∀ x y : Q, x * y ∈ P → x ∈ P ∨ ∃ n : ℕ, 0 < n ∧ y ^ n ∈ P := Iff.rfl

/-- Definitional formula for `IsPPrimaryIdeal`. -/
theorem isPPrimaryIdeal_def {Q : Type*} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] (P P' : Order.Ideal Q) :
    IsPPrimaryIdeal P P' ↔ IsPrimaryIdeal P' ∧ idealRadical P' = P := Iff.rfl

/-- Definitional formula for `PrimaryDecomposition.IsMinimal`. -/
theorem PrimaryDecomposition.isMinimal_def {Q : Type u} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {I : Order.Ideal Q} (d : PrimaryDecomposition I) :
    d.IsMinimal ↔ Function.Injective (fun i : d.ι ↦ idealRadical (d.comp i)) ∧
      ∀ i : d.ι, ¬ (⨅ (j : d.ι) (_ : j ≠ i), d.comp j ≤ d.comp i) := Iff.rfl

/-- Definitional formula for `IsDecomposableIdeal`. -/
theorem isDecomposableIdeal_def {Q : Type u} [Monoid Q] [CompleteLattice Q] (I : Order.Ideal Q) :
    IsDecomposableIdeal I ↔ Nonempty (PrimaryDecomposition I) := Iff.rfl

/-- Definitional formula for `PrimaryDecomposition.IsIsolatedIndex`. -/
theorem PrimaryDecomposition.isIsolatedIndex_def {Q : Type u} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {I : Order.Ideal Q} (d : PrimaryDecomposition I)
    (i : d.ι) :
    d.IsIsolatedIndex i ↔ Minimal (fun P : Order.Ideal Q ↦ ∃ j : d.ι, idealRadical (d.comp j) = P)
      (idealRadical (d.comp i)) := Iff.rfl

/-- Definitional formula for `PrimaryDecomposition.IsEmbeddedIndex`. -/
theorem PrimaryDecomposition.isEmbeddedIndex_def {Q : Type u} [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsIntegralQuantale Q] {I : Order.Ideal Q} (d : PrimaryDecomposition I)
    (i : d.ι) :
    d.IsEmbeddedIndex i ↔ ¬ d.IsIsolatedIndex i := Iff.rfl

/-- Definitional formula for `IsIrreducibleIdeal`. -/
theorem isIrreducibleIdeal_def {Q : Type*} [CompleteLattice Q] (I : Order.Ideal Q) :
    IsIrreducibleIdeal I ↔ ∀ J J' : Order.Ideal Q, J ⊓ J' = I → J = I ∨ J' = I := Iff.rfl

/-- Definitional formula for `IsStronglyIrreducibleIdeal`. -/
theorem isStronglyIrreducibleIdeal_def {Q : Type*} [CompleteLattice Q] (I : Order.Ideal Q) :
    IsStronglyIrreducibleIdeal I ↔ ∀ J J' : Order.Ideal Q, J ⊓ J' ≤ I → J ≤ I ∨ J' ≤ I := Iff.rfl

/-- Definitional formula for `IsArithmeticQuantale`. -/
theorem isArithmeticQuantale_def (Q : Type*) [CompleteLattice Q] :
    IsArithmeticQuantale Q ↔ ∀ I J K : Order.Ideal Q, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) :=
  Iff.rfl

/-- A quantale homomorphism preserves binary joins, binary meets, `⊥`, and multiplication. -/
structure QuantaleHom (Q Q' : Type*) [CompleteLattice Q] [Mul Q] [CompleteLattice Q'] [Mul Q'] where
  /-- Underlying map of a quantale homomorphism. -/
  toFun : Q → Q'
  /-- Preservation of binary joins. -/
  map_sup' : ∀ x y : Q, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of binary meets. -/
  map_inf' : ∀ x y : Q, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preservation of the bottom element. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of multiplication. -/
  map_mul' : ∀ x y : Q, toFun (x * y) = toFun x * toFun y

namespace QuantaleHom

section Basic

variable {Q Q' : Type*} [CompleteLattice Q] [Mul Q] [CompleteLattice Q'] [Mul Q']

instance : FunLike (QuantaleHom Q Q') Q Q' where
  coe := QuantaleHom.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Extensionality for quantale homomorphisms. -/
@[ext]
theorem ext {f g : QuantaleHom Q Q'} (h : ∀ x : Q, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Preservation of binary joins by a quantale homomorphism. -/
@[simp]
theorem map_sup (f : QuantaleHom Q Q') (x y : Q) : f (x ⊔ y) = f x ⊔ f y :=
  f.map_sup' x y

/-- Preservation of binary meets by a quantale homomorphism. -/
@[simp]
theorem map_inf (f : QuantaleHom Q Q') (x y : Q) : f (x ⊓ y) = f x ⊓ f y :=
  f.map_inf' x y

/-- Preservation of `⊥` by a quantale homomorphism. -/
@[simp]
theorem map_bot (f : QuantaleHom Q Q') : f ⊥ = ⊥ :=
  f.map_bot'

/-- Preservation of multiplication by a quantale homomorphism. -/
@[simp]
theorem map_mul (f : QuantaleHom Q Q') (x y : Q) : f (x * y) = f x * f y :=
  f.map_mul' x y

/-- Every quantale homomorphism is monotone. -/
theorem monotone (f : QuantaleHom Q Q') : Monotone f := by
  intro x y hxy
  rw [← sup_eq_right] at hxy ⊢
  rw [← map_sup, hxy]

end Basic

end QuantaleHom

section ContractionExtension

/-- Contraction `J^c = ϕ⁻¹(J)` of an ideal `J` along a quantale homomorphism `ϕ`. -/
def idealContraction {Q Q' : Type*} [CompleteLattice Q] [Mul Q] [CompleteLattice Q'] [Mul Q']
    (ϕ : QuantaleHom Q Q') (J : Order.Ideal Q') : Order.Ideal Q where
  carrier := ϕ ⁻¹' (J : Set Q')
  lower' := fun _ _ hxy hy ↦ J.lower (ϕ.monotone hxy) hy
  nonempty' := ⟨⊥, by
    change ϕ ⊥ ∈ J
    rw [ϕ.map_bot]
    exact J.bot_mem⟩
  directed' := fun x hx y hy ↦ ⟨x ⊔ y, by
    change ϕ (x ⊔ y) ∈ J
    rw [ϕ.map_sup]
    exact J.sup_mem hx hy, le_sup_left, le_sup_right⟩

/-- Membership characterization for `idealContraction ϕ J`. -/
@[simp]
theorem mem_idealContraction_iff {Q Q' : Type*} [CompleteLattice Q] [Mul Q]
    [CompleteLattice Q'] [Mul Q'] (ϕ : QuantaleHom Q Q') (J : Order.Ideal Q') (x : Q) :
    x ∈ idealContraction ϕ J ↔ ϕ x ∈ J := Iff.rfl

/-- Extension `I^e = ⟨ϕ(I)⟩` of an ideal `I` along a quantale homomorphism `ϕ`. -/
def idealExtension {Q Q' : Type*} [CompleteLattice Q] [Mul Q] [CommMonoid Q']
    [CompleteLattice Q'] (ϕ : QuantaleHom Q Q') (I : Order.Ideal Q) : Order.Ideal Q' :=
  idealSpan (ϕ '' (I : Set Q))

/-- Extension and contraction form a Galois connection: `I^e ≤ J ↔ I ≤ J^c`. -/
theorem idealExtension_le_iff_le_idealContraction {Q Q' : Type*} [CompleteLattice Q] [Mul Q]
    [CommMonoid Q'] [CompleteLattice Q'] [IsQuantale Q'] [IsIntegralQuantale Q']
    (ϕ : QuantaleHom Q Q') (I : Order.Ideal Q) (J : Order.Ideal Q') :
    idealExtension ϕ I ≤ J ↔ I ≤ idealContraction ϕ J := by
  rw [idealExtension, idealSpan_le_iff, Set.image_subset_iff]
  rfl

end ContractionExtension

/-! ### Concrete Examples and Source Discrepancy Counterexamples -/

section ExamplesAndCounterexamples

/-- Commutative monoid structure given by binary meet `⊓` on a frame. -/
@[instance_reducible]
def frameCommMonoid (Q : Type*) [Order.Frame Q] : CommMonoid Q where
  mul := (· ⊓ ·)
  mul_assoc := inf_assoc
  one := ⊤
  one_mul := top_inf_eq
  mul_one := inf_top_eq
  mul_comm := inf_comm

/-- Every frame (`Order.Frame Q`) with multiplication given by binary meet `⊓` is an integral
commutative quantale. -/
theorem isQuantale_of_frame (Q : Type*) [Order.Frame Q] :
    @IsQuantale Q (frameCommMonoid Q).toSemigroup inferInstance := by
  let _ : Semigroup Q := (frameCommMonoid Q).toSemigroup
  refine ⟨fun x s ↦ ?_, fun s y ↦ ?_⟩
  · change x ⊓ sSup s = ⨆ y ∈ s, x ⊓ y
    rw [inf_sSup_eq, iSup_subtype']
  · change sSup s ⊓ y = ⨆ x ∈ s, x ⊓ y
    rw [sSup_inf_eq, iSup_subtype']

/-- Every frame with multiplication `⊓` satisfies `IsIntegralQuantale`. -/
theorem isIntegralQuantale_of_frame (Q : Type*) [Order.Frame Q] :
    @IsIntegralQuantale Q (frameCommMonoid Q).toMulOneClass inferInstance inferInstance := by
  let _ : MulOneClass Q := (frameCommMonoid Q).toMulOneClass
  exact ⟨rfl⟩

/-- Example (`IQ.tex:277-291`): on `Set (Fin 3)` ordered by inclusion with multiplication `∩`,
`{A | A ⊆ {0}}` is an ideal. -/
def examplePowerSetIdeal : Order.Ideal (Set (Fin 3)) :=
  Order.Ideal.principal ({(0 : Fin 3)} : Set (Fin 3))

/-- Membership characterization for `examplePowerSetIdeal`. -/
theorem examplePowerSetIdeal_mem_iff (A : Set (Fin 3)) :
    A ∈ examplePowerSetIdeal ↔ A ⊆ {0} := Iff.rfl

/-- Concrete membership checks for `examplePowerSetIdeal`: `∅` and `{0}` belong to it, while
`{1}` does not. -/
theorem examplePowerSetIdeal_mem_checks :
    (∅ : Set (Fin 3)) ∈ examplePowerSetIdeal ∧
      ({(0 : Fin 3)} : Set (Fin 3)) ∈ examplePowerSetIdeal ∧
      ({(1 : Fin 3)} : Set (Fin 3)) ∉ examplePowerSetIdeal := by
  refine ⟨?_, ?_, ?_⟩
  · exact Set.empty_subset _
  · exact Set.Subset.refl _
  · intro h
    have h1 : (1 : Fin 3) ∈ ({(0 : Fin 3)} : Set (Fin 3)) := h rfl
    simp at h1

/-- Relational composition `R & S` on `Set (X × X)` (`IQ.tex:295`). -/
def relComp {X : Type*} (R S : Set (X × X)) : Set (X × X) :=
  {p : X × X | ∃ y : X, (p.1, y) ∈ R ∧ (y, p.2) ∈ S}

/-- Identity relation `{(x, x) | x : X}` on `Set (X × X)` (`IQ.tex:295`). -/
def relId (X : Type*) : Set (X × X) :=
  {p : X × X | p.1 = p.2}

/-- Noncommutative monoid structure on `Set (X × X)` given by relational composition
(`IQ.tex:295`). -/
@[instance_reducible]
def relMonoid (X : Type*) : Monoid (Set (X × X)) where
  mul := relComp
  mul_assoc R S T := by
    ext ⟨x, w⟩
    change (∃ z, (∃ y, (x, y) ∈ R ∧ (y, z) ∈ S) ∧ (z, w) ∈ T) ↔
      (∃ y, (x, y) ∈ R ∧ ∃ z, (y, z) ∈ S ∧ (z, w) ∈ T)
    constructor
    · rintro ⟨z, ⟨y, hxy, hyz⟩, hzw⟩
      exact ⟨y, hxy, z, hyz, hzw⟩
    · rintro ⟨y, hxy, z, hyz, hzw⟩
      exact ⟨z, ⟨y, hxy, hyz⟩, hzw⟩
  one := relId X
  one_mul R := by
    ext ⟨x, y⟩
    change (∃ z, x = z ∧ (z, y) ∈ R) ↔ (x, y) ∈ R
    simp
  mul_one R := by
    ext ⟨x, y⟩
    change (∃ z, (x, z) ∈ R ∧ z = y) ↔ (x, y) ∈ R
    simp

/-- Example (`IQ.tex:293-296`): `Set (X × X)` with union as join and relational composition as
multiplication is a quantale. -/
theorem rel_isQuantale (X : Type*) :
    @IsQuantale (Set (X × X)) (relMonoid X).toSemigroup inferInstance := by
  let _ : Semigroup (Set (X × X)) := (relMonoid X).toSemigroup
  refine ⟨fun R 𝒮 ↦ ?_, fun 𝒮 S ↦ ?_⟩
  · ext ⟨x, z⟩
    change (∃ y, (x, y) ∈ R ∧ (y, z) ∈ sSup 𝒮) ↔
      (x, z) ∈ ⨆ S ∈ 𝒮, relComp R S
    simp only [Set.sSup_eq_sUnion, Set.mem_sUnion, Set.iSup_eq_iUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hxy, S, hS, hyz⟩
      exact ⟨S, hS, y, hxy, hyz⟩
    · rintro ⟨S, hS, y, hxy, hyz⟩
      exact ⟨y, hxy, S, hS, hyz⟩
  · ext ⟨x, z⟩
    change (∃ y, (x, y) ∈ sSup 𝒮 ∧ (y, z) ∈ S) ↔
      (x, z) ∈ ⨆ R ∈ 𝒮, relComp R S
    simp only [Set.sSup_eq_sUnion, Set.mem_sUnion, Set.iSup_eq_iUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨y, ⟨R, hR, hxy⟩, hyz⟩
      exact ⟨R, hR, y, hxy, hyz⟩
    · rintro ⟨R, hR, y, hxy, hyz⟩
      exact ⟨y, ⟨R, hR, hxy⟩, hyz⟩

/-- Example (`IQ.tex:296`): relational composition on `Set (Fin 2 × Fin 2)` is noncommutative. -/
theorem rel_not_comm :
    ¬ ∀ R S : Set (Fin 2 × Fin 2), relComp R S = relComp S R := by
  intro hcomm
  let R : Set (Fin 2 × Fin 2) := {((0 : Fin 2), (1 : Fin 2))}
  let S : Set (Fin 2 × Fin 2) := {((1 : Fin 2), (0 : Fin 2))}
  have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ relComp R S :=
    ⟨(1 : Fin 2), Set.mem_singleton _, Set.mem_singleton _⟩
  rw [hcomm R S] at h00
  rcases h00 with ⟨y, hyS, _⟩
  simp only [S, Set.mem_singleton_iff, Prod.mk.injEq] at hyS
  exact absurd hyS.1 (by decide)

/-- Example (`IQ.tex:296-298`): on `Fin 2`, `{(0, 0), (0, 1)} & {(1, 0)} = {(0, 0)}`. -/
theorem exampleRelComp_fin2 :
    relComp ({((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))} : Set (Fin 2 × Fin 2))
        {((1 : Fin 2), (0 : Fin 2))} =
      {((0 : Fin 2), (0 : Fin 2))} := by
  ext ⟨x, z⟩
  simp only [relComp, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hy1, rfl⟩
    · exact absurd hy1 (by decide)
    · exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(1 : Fin 2), Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Example (`IQ.tex:299-304`): in `Set (Fin 2 × Fin 2)` (relations on `{0, 1}`), the set of
relations not containing `(0, 1)` forms an order ideal (Definition `iml`). -/
def exampleRelIdeal : Order.Ideal (Set (Fin 2 × Fin 2)) where
  carrier := {R : Set (Fin 2 × Fin 2) | ((0 : Fin 2), (1 : Fin 2)) ∉ R}
  lower' := fun _ _ hRS hS h01 ↦ hS (hRS h01)
  nonempty' := ⟨∅, Set.notMem_empty _⟩
  directed' := fun R hR S hS ↦ ⟨R ∪ S, fun h ↦ h.elim hR hS, Set.subset_union_left,
    Set.subset_union_right⟩

/-- Membership characterization for `exampleRelIdeal`. -/
theorem exampleRelIdeal_mem_iff (R : Set (Fin 2 × Fin 2)) :
    R ∈ exampleRelIdeal ↔ ((0 : Fin 2), (1 : Fin 2)) ∉ R := Iff.rfl

/-- Concrete membership checks for `exampleRelIdeal`: `{((0, 0) : Fin 2 × Fin 2)}` belongs to
`exampleRelIdeal`, whereas `{(0, 1)}` does not. -/
theorem exampleRelIdeal_mem_checks :
    ({((0 : Fin 2), (0 : Fin 2))} : Set (Fin 2 × Fin 2)) ∈ exampleRelIdeal ∧
      ({((0 : Fin 2), (1 : Fin 2))} : Set (Fin 2 × Fin 2)) ∉ exampleRelIdeal := by
  refine ⟨?_, ?_⟩
  · simp [exampleRelIdeal_mem_iff]
  · intro h
    exact h rfl

/-- Example (`IQ.tex:306-318`): on `LowerSet ℕ` (with `⊓` as multiplication), lower sets
contained in `Set.Iic 5` form an ideal. -/
def exampleLowerSetIdeal : Order.Ideal (LowerSet ℕ) :=
  Order.Ideal.principal (LowerSet.Iic (5 : ℕ))

/-- Verification of `exampleLowerSetIdeal`: `L ∈ exampleLowerSetIdeal` iff `L ≤ LowerSet.Iic 5`. -/
theorem exampleLowerSetIdeal_mem_iff (L : LowerSet ℕ) :
    L ∈ exampleLowerSetIdeal ↔ L ≤ LowerSet.Iic (5 : ℕ) := Iff.rfl

/-- Example (`IQ.tex:320-327`): in `TopologicalSpace.Opens ℝ`, open sets bounded above form an
ideal. -/
def exampleOpensRealIdeal : Order.Ideal (TopologicalSpace.Opens ℝ) where
  carrier := {U : TopologicalSpace.Opens ℝ | ∃ a : ℝ, (U : Set ℝ) ⊆ Set.Iio a}
  lower' := fun _ _ hUV ⟨a, ha⟩ ↦ ⟨a, Set.Subset.trans hUV ha⟩
  nonempty' := ⟨⊥, 0, by simp⟩
  directed' := fun U ⟨a, ha⟩ V ⟨b, hb⟩ ↦ ⟨U ⊔ V, ⟨max a b, by
    intro x hx
    rcases hx with hxU | hxV
    · exact lt_of_lt_of_le (ha hxU) (le_max_left a b)
    · exact lt_of_lt_of_le (hb hxV) (le_max_right a b)⟩, le_sup_left, le_sup_right⟩

/-- Verification of `exampleOpensRealIdeal`: `U ∈ exampleOpensRealIdeal` iff `U` is bounded
above. -/
theorem exampleOpensRealIdeal_mem_iff (U : TopologicalSpace.Opens ℝ) :
    U ∈ exampleOpensRealIdeal ↔ ∃ a : ℝ, (U : Set ℝ) ⊆ Set.Iio a := Iff.rfl

/-- Example (`IQ.tex:329-334`): the unit interval `Set.Icc (0 : ℝ) 1` with usual order and
multiplication is a quantale. -/
theorem unitInterval_isQuantale : IsQuantale (Set.Icc (0 : ℝ) 1) := by
  have hleft : ∀ (x : Set.Icc (0 : ℝ) 1) (S : Set (Set.Icc (0 : ℝ) 1)),
      x * sSup S = ⨆ y ∈ S, x * y := by
    intro x S
    apply le_antisymm _ (iSup₂_le fun y hy ↦ (Subtype.coe_le_coe (x := x * y) (y := x * sSup S)).mpr
      (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr (le_sSup hy)) x.2.1))
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [sSup_empty]
      have h0 : x * (⊥ : Set.Icc (0 : ℝ) 1) = ⊥ := Subtype.ext (mul_zero (x : ℝ))
      rw [h0]
      exact bot_le
    rcases eq_or_lt_of_le x.2.1 with hx0 | hxpos
    · have hxzero : x = 0 := Subtype.ext hx0.symm
      subst hxzero
      have h0 : (0 : Set.Icc (0 : ℝ) 1) * sSup S = ⊥ := Subtype.ext (zero_mul _)
      rw [h0]
      exact bot_le
    · rw [← Subtype.coe_le_coe, Set.Icc.coe_mul, Set.Icc.coe_sSup zero_le_one hS]
      have hdiv : sSup ((↑) '' S : Set ℝ) ≤ (↑(⨆ y ∈ S, x * y) : ℝ) / (x : ℝ) := by
        refine csSup_le (hS.image Subtype.val) ?_
        rintro _ ⟨y, hy, rfl⟩
        rw [le_div_iff₀ hxpos, mul_comm]
        exact Subtype.coe_le_coe.mpr (le_iSup₂ (f := fun z _ ↦ x * z) y hy)
      exact (mul_le_mul_of_nonneg_left hdiv x.2.1).trans_eq (mul_div_cancel₀ _ hxpos.ne')
  refine ⟨hleft, fun S y ↦ ?_⟩
  rw [mul_comm]
  calc
    y * sSup S = ⨆ x ∈ S, y * x := hleft y S
    _ = ⨆ x ∈ S, x * y := iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm y x

/-- Example (`IQ.tex:333`): the unit interval `Set.Icc (0 : ℝ) 1` satisfies `IsIntegralQuantale`. -/
theorem unitInterval_isIntegralQuantale : IsIntegralQuantale (Set.Icc (0 : ℝ) 1) where
  one_eq_top := rfl

/-- Example (`IQ.tex:329-339`): on `Set.Icc (0 : ℝ) 1`, for `r ∈ Set.Ioo (0 : ℝ) 1`, the subset
`{x : Set.Icc (0 : ℝ) 1 | x.1 ≤ r}` is an ideal. -/
def exampleUnitIntervalIdeal (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Order.Ideal (Set.Icc (0 : ℝ) 1) :=
  Order.Ideal.principal ⟨r, hr.1.le, hr.2.le⟩

/-- Verification of `exampleUnitIntervalIdeal`: membership holds iff `x.1 ≤ r`. -/
theorem exampleUnitIntervalIdeal_mem_iff (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (x : Set.Icc (0 : ℝ) 1) :
    x ∈ exampleUnitIntervalIdeal r hr ↔ x.1 ≤ r := by
  rw [exampleUnitIntervalIdeal, Order.Ideal.mem_principal]
  rfl

/-- Counterexample to Lemma `idss` (`IQ.tex:262-265`): in the integral commutative quantale
`Q = Set (Fin 3)` (with `* = ∩`), the nonempty subsets `S = {∅, {0, 1}}` and `T = {∅, {1, 2}}`
satisfy `idealSpan (S ∩ T) ≠ idealSpan S ⊓ idealSpan T`. -/
theorem not_forall_idealSpan_inter_eq :
    ∃ (S T : Set (Set (Fin 3))), S.Nonempty ∧ T.Nonempty ∧
      @idealSpan (Set (Fin 3)) (frameCommMonoid (Set (Fin 3))).toMul inferInstance (S ∩ T) ≠
      @idealSpan (Set (Fin 3)) (frameCommMonoid (Set (Fin 3))).toMul inferInstance S ⊓
      @idealSpan (Set (Fin 3)) (frameCommMonoid (Set (Fin 3))).toMul inferInstance T := by
  let cm := frameCommMonoid (Set (Fin 3))
  let iq := isQuantale_of_frame (Set (Fin 3))
  let iiq := isIntegralQuantale_of_frame (Set (Fin 3))
  let A : Set (Fin 3) := {0, 1}
  let B : Set (Fin 3) := {1, 2}
  let C : Set (Fin 3) := {1}
  let S : Set (Set (Fin 3)) := {∅, A}
  let T : Set (Set (Fin 3)) := {∅, B}
  refine ⟨S, T, ⟨∅, Or.inl rfl⟩, ⟨∅, Or.inl rfl⟩, fun h ↦ ?_⟩
  have hC_mem : C ∈ @idealSpan _ cm.toMul inferInstance S ⊓
      @idealSpan _ cm.toMul inferInstance T := by
    rw [Order.Ideal.mem_inf]
    refine ⟨?_, ?_⟩
    · refine ⟨{(Set.univ, A)}, by simp [S], ?_⟩
      rw [Finset.sup_singleton]
      change C ⊆ Set.univ ∩ A
      simp [C, A]
    · refine ⟨{(Set.univ, B)}, by simp [T], ?_⟩
      rw [Finset.sup_singleton]
      change C ⊆ Set.univ ∩ B
      simp [C, B]
  rw [← h] at hC_mem
  have hST : S ∩ T = {∅} := by
    ext X
    simp only [S, T, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h2⟩
      · rfl
      · rcases h2 with h2 | h2
        · exact h2
        · exfalso
          have h0 : (0 : Fin 3) ∈ A := by simp [A]
          rw [h2] at h0
          simp [B] at h0
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  rw [hST, @idealSpan_singleton _ cm inferInstance iq iiq] at hC_mem
  change C ⊆ ∅ at hC_mem
  have h1 : (1 : Fin 3) ∈ C := by simp [C]
  exact Set.notMem_empty _ (hC_mem h1)

/-- Counterexample showing that without `ϕ ⊥ = ⊥` (`IQ.tex:531-541`), a map `ϕ : Bool → Bool`
preserving `≤`, `⊔`, `⊓`, and `*` can fail to make `ϕ⁻¹(⊥)` nonempty (hence not an ideal). -/
theorem not_idealContraction_nonempty_without_map_bot :
    ∃ (ϕ : Bool → Bool),
      (∀ x y : Bool, x ≤ y → ϕ x ≤ ϕ y) ∧
      (∀ x y : Bool, ϕ (x ⊔ y) = ϕ x ⊔ ϕ y) ∧
      (∀ x y : Bool, ϕ (x ⊓ y) = ϕ x ⊓ ϕ y) ∧
      (∀ x y : Bool, ϕ (x && y) = (ϕ x && ϕ y)) ∧
      ¬ (ϕ ⁻¹' ((⊥ : Order.Ideal Bool) : Set Bool)).Nonempty := by
  refine ⟨fun _ ↦ true, fun _ _ _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  rintro ⟨x, hx⟩
  change true ≤ false at hx
  exact absurd hx (by decide)

end ExamplesAndCounterexamples

end Papers.arxiv_2308_03069
