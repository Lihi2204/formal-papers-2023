/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AJ Bu, Doron Zeilberger, "Using Symbolic
   Computation to Explore Generalized Dyck Paths and Their Areas", arXiv:2305.09030v1,
   https://arxiv.org/abs/2305.09030v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import PaperLib.RingTheory.Derivation.JacobianAlgebraic
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2305_09030.Decomp
public import Papers.arxiv_2305_09030.StrictDecomp
public import Papers.arxiv_2305_09030.WalkOps
public import Papers.arxiv_2305_09030.Walks

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Straight Enumeration of Generalized Dyck Walks

Ordinary generating functions `straightF` and `straightG` for generalized and strict generalized
Dyck walks with finite step sets `S : Finset ℤ`, trivial step-set theorems, all eight recurrence
equations, the closed polynomial system (`straightSystem`, `straightSol`) with unit constant-term
Jacobian (`det = 1`), algebraicity and D-finiteness for every `S : Finset ℤ` and `a, b : ℕ`,
classical Dyck (`catalanSeries`) and Motzkin (`motzkinSeries`) bridges, and the
`S = {1, 2, -1, -2}` 7-equation system and quartic.

## Source correspondence

Formalizes straight enumeration from `main.tex` (`arXiv:2305.09030`,
lines 137–186, 273–416, and 681–682).
-/

public section

namespace Papers.arxiv_2305_09030

open Finset
open scoped Polynomial PowerSeries

/-! ### Generating functions `straightF` and `straightG` -/

/-- Ordinary generating function for generalized Dyck walks from `(0, a)` to `y = b` with steps in
`S`, taking coefficients in a semiring `R`. -/
noncomputable def straightF (R : Type*) [Semiring R] (S : Finset ℤ) (a b : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Fintype.card (GenDyckWalk S n a b) : R)

/-- Unfolding formula for `straightF`. -/
theorem straightF_def (R : Type*) [Semiring R] (S : Finset ℤ) (a b : ℕ) :
    straightF R S a b = PowerSeries.mk fun n ↦ (Fintype.card (GenDyckWalk S n a b) : R) := by rfl

/-- Coefficient of `X ^ n` in `straightF R S a b`. -/
@[simp] theorem coeff_straightF (R : Type*) [Semiring R] (S : Finset ℤ) (a b n : ℕ) :
    PowerSeries.coeff n (straightF R S a b) = (Fintype.card (GenDyckWalk S n a b) : R) := by
  rw [straightF_def, PowerSeries.coeff_mk]

private theorem card_genDyckWalk_zero (S : Finset ℤ) (a b : ℕ) :
    Fintype.card (GenDyckWalk S 0 a b) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Fintype.card_eq_one_iff]
    exact ⟨GenDyckWalk.empty S a, fun w ↦ by ext i; exact i.elim0⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    exact @Fintype.card_eq_zero _ _ (isEmptyZeroDistinct hab)

/-- Constant coefficient of `straightF R S a b` is `1` when `a = b` and `0` otherwise. -/
@[simp] theorem constantCoeff_straightF (R : Type*) [Semiring R] (S : Finset ℤ) (a b : ℕ) :
    PowerSeries.constantCoeff (straightF R S a b) = if a = b then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_straightF, card_genDyckWalk_zero]
  split_ifs <;> simp

/-- Semiring homomorphisms preserve `straightF`. -/
@[simp] theorem straightF_map {R T : Type*} [Semiring R] [Semiring T] (φ : R →+* T)
    (S : Finset ℤ) (a b : ℕ) : (straightF R S a b).map φ = straightF T S a b := by ext n; simp

/-- Ordinary generating function for strict generalized Dyck walks from `(0, a)` to `y = b` with
steps in `S`, defined to be `0` when both `0 < a` and `0 < b`. -/
noncomputable def straightG (R : Type*) [Semiring R] (S : Finset ℤ) (a b : ℕ) : R⟦X⟧ :=
  if 0 < a ∧ 0 < b then 0
  else PowerSeries.mk fun n ↦ (Fintype.card (StrictGenDyckWalk S n a b) : R)

/-- Unfolding formula for `straightG`. -/
theorem straightG_def (R : Type*) [Semiring R] (S : Finset ℤ) (a b : ℕ) :
    straightG R S a b = if 0 < a ∧ 0 < b then 0
      else PowerSeries.mk fun n ↦ (Fintype.card (StrictGenDyckWalk S n a b) : R) := by rfl

/-- When both endpoints are strictly positive, `straightG R S a b = 0`. -/
@[simp] theorem straightG_of_pos (R : Type*) [Semiring R] (S : Finset ℤ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) : straightG R S a b = 0 := by
  rw [straightG_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hb⟩ h]

/-- Formula for `straightG R S a b` when at least one endpoint vanishes. -/
theorem straightG_of_not (R : Type*) [Semiring R] (S : Finset ℤ) {a b : ℕ}
    (h : ¬(0 < a ∧ 0 < b)) :
    straightG R S a b = PowerSeries.mk fun n ↦ (Fintype.card (StrictGenDyckWalk S n a b) : R) := by
  rw [straightG_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

/-- Coefficient of `X ^ n` in `straightG R S a b` when at least one endpoint vanishes. -/
@[simp] theorem coeff_straightG_of_not (R : Type*) [Semiring R] (S : Finset ℤ) {a b : ℕ}
    (h : ¬(0 < a ∧ 0 < b)) (n : ℕ) :
    PowerSeries.coeff n (straightG R S a b) = (Fintype.card (StrictGenDyckWalk S n a b) : R) := by
  rw [straightG_of_not R S h, PowerSeries.coeff_mk]

/-- Constant coefficient of `straightG R S a b` is always `0`. -/
@[simp] theorem constantCoeff_straightG (R : Type*) [Semiring R] (S : Finset ℤ) (a b : ℕ) :
    PowerSeries.constantCoeff (straightG R S a b) = 0 := by
  by_cases h : 0 < a ∧ 0 < b
  · rw [straightG_of_pos R S h.1 h.2, map_zero]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_straightG_of_not R S h,
      @Fintype.card_eq_zero _ _ (isEmpty_strict_zero S a b), Nat.cast_zero]

/-- The degree-`1` coefficient of `straightG R S 0 0` vanishes. -/
theorem coeff_one_straightG_zero_zero (R : Type*) [Semiring R] (S : Finset ℤ) :
    PowerSeries.coeff 1 (straightG R S 0 0) = 0 := by
  rw [coeff_straightG_of_not R S (by simp),
    @Fintype.card_eq_zero _ _ (isEmpty_strict_zero_zero_one S), Nat.cast_zero]

/-- Semiring homomorphisms preserve `straightG`. -/
@[simp] theorem straightG_map {R T : Type*} [Semiring R] [Semiring T] (φ : R →+* T)
    (S : Finset ℤ) (a b : ℕ) : (straightG R S a b).map φ = straightG T S a b := by
  by_cases h : 0 < a ∧ 0 < b
  · rw [straightG_of_pos R S h.1 h.2, straightG_of_pos T S h.1 h.2, map_zero]
  · ext n; simp [coeff_straightG_of_not, h]

/-! ### Eight combinatorial recurrence equations -/

private theorem coeff_mul_eq_sum_fin {R : Type*} [Semiring R] (f g : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k : Fin (n + 1), PowerSeries.coeff k.1 f * PowerSeries.coeff (n - k.1) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g), ← Fin.sum_univ_eq_sum_range]

private theorem coeff_mul_eq_sum_fin_swap {R : Type*} [Semiring R] (f g : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k : Fin (n + 1), PowerSeries.coeff (n - k.1) f * PowerSeries.coeff k.1 g := by
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]; dsimp only [Prod.swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff j f * PowerSeries.coeff i g), ← Fin.sum_univ_eq_sum_range]

private theorem card_sigma_cast {R α δ : Type*} [Semiring R] [Fintype α] [Fintype δ]
    {β : α → Type*} [∀ a, Fintype (β a)] (e : δ ≃ Σ a, β a) :
    (Fintype.card δ : R) = ∑ a, (Fintype.card (β a) : R) := by
  have h := Fintype.card_congr e; rw [Fintype.card_sigma] at h
  have hc := congrArg (Nat.cast : ℕ → R) h; push_cast at hc; exact hc

private theorem card_sigma_finset_cast {R α δ : Type*} [Semiring R] [Fintype δ]
    {s : Finset α} {β : ↥s → Type*} [∀ a, Fintype (β a)] (e : δ ≃ Σ a : ↥s, β a)
    (f : α → R) (hf : ∀ a : ↥s, (Fintype.card (β a) : R) = f a.1) :
    (Fintype.card δ : R) = ∑ a ∈ s, f a := by
  rw [card_sigma_cast e, Finset.univ_eq_attach, ← Finset.sum_attach s f]
  exact Finset.sum_congr rfl fun a _ ↦ hf a

private theorem card_sigma_prod_cast {R α δ : Type*} [Semiring R] [Fintype α] [Fintype δ]
    {β γ : α → Type*} [∀ a, Fintype (β a)] [∀ a, Fintype (γ a)] (e : δ ≃ Σ a, β a × γ a) :
    (Fintype.card δ : R) = ∑ a, (Fintype.card (β a) : R) * (Fintype.card (γ a) : R) := by
  rw [card_sigma_cast e]; exact Finset.sum_congr rfl fun a _ ↦ by simp [Fintype.card_prod]

/-- First-return equation for `straightF` when `0 < a` and `0 < b`. -/
theorem straightF_eq_pos_pos (R : Type*) [Semiring R] (S : Finset ℤ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    straightF R S a b =
      straightG R S a 0 * straightF R S 0 b + straightF R S (a - 1) (b - 1) := by
  ext n; rw [map_add, coeff_straightF, coeff_straightF, coeff_mul_eq_sum_fin]
  have h := Fintype.card_congr (decompPosPos S n a b ha hb)
  rw [Fintype.card_sum, Fintype.card_sigma] at h; simp only [Fintype.card_prod] at h
  have hc := congrArg (Nat.cast : ℕ → R) h; push_cast at hc; rw [hc]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [coeff_straightG_of_not R S (by simp), coeff_straightF]

/-- First-return equation for `straightF` when `0 < a` and `b = 0`. -/
theorem straightF_eq_pos_zero (R : Type*) [Semiring R] (S : Finset ℤ) {a : ℕ} (ha : 0 < a) :
    straightF R S a 0 = straightG R S a 0 * straightF R S 0 0 := by
  ext n; rw [coeff_straightF, coeff_mul_eq_sum_fin, card_sigma_prod_cast (decompPosZero S n a ha)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_straightG_of_not R S (by simp), coeff_straightF]

/-- Last-visit equation for `straightF` when `a = 0` and `0 < b`. -/
theorem straightF_eq_zero_pos (R : Type*) [Semiring R] (S : Finset ℤ) {b : ℕ} (hb : 0 < b) :
    straightF R S 0 b = straightF R S 0 0 * straightG R S 0 b := by
  ext n
  rw [coeff_straightF, coeff_mul_eq_sum_fin_swap, card_sigma_prod_cast (decompZeroPos S n b hb)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_straightF, coeff_straightG_of_not R S (by simp)]

/-- First-return equation for `straightF` at `(0, 0)` when `0 ∉ S`. -/
theorem straightF_eq_zero_zero_not_mem (R : Type*) [Semiring R] (S : Finset ℤ)
    (h0 : (0 : ℤ) ∉ S) :
    straightF R S 0 0 = 1 + straightG R S 0 0 * straightF R S 0 0 := by
  ext n; cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), zero_add, coeff_straightF,
      coeff_mul_eq_sum_fin, card_sigma_prod_cast (decompZeroZeroSuccNotMem S h0 n)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [coeff_straightG_of_not R S (by simp), coeff_straightF]

/-- First-return equation for `straightF` at `(0, 0)` when `0 ∈ S`. -/
theorem straightF_eq_zero_zero_mem (R : Type*) [Semiring R] (S : Finset ℤ) (h0 : (0 : ℤ) ∈ S) :
    straightF R S 0 0 =
      1 + PowerSeries.X * straightF R S 0 0 + straightG R S 0 0 * straightF R S 0 0 := by
  ext n; cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [map_add, map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), zero_add,
      PowerSeries.coeff_succ_X_mul, coeff_straightF, coeff_straightF, coeff_mul_eq_sum_fin]
    have h := Fintype.card_congr (decompZeroZeroSuccMem S h0 n)
    rw [Fintype.card_sum, Fintype.card_sigma] at h; simp only [Fintype.card_prod] at h
    have hc := congrArg (Nat.cast : ℕ → R) h; push_cast at hc; rw [hc]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [coeff_straightG_of_not R S (by simp), coeff_straightF]

/-- First-step equation for `straightG` when `a = 0` and `0 < b`. -/
theorem straightG_eq_zero_pos (R : Type*) [Semiring R] (S : Finset ℤ) {b : ℕ} (hb : 0 < b) :
    straightG R S 0 b =
      PowerSeries.X * ∑ i ∈ posSteps S, straightF R S (i.toNat - 1) (b - 1) := by
  ext n; cases n with
  | zero =>
    rw [coeff_straightG_of_not R S (by simp),
      @Fintype.card_eq_zero _ _ (isEmpty_strict_zero S 0 b), Nat.cast_zero,
      PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [coeff_straightG_of_not R S (by simp), PowerSeries.coeff_succ_X_mul, map_sum]
    exact card_sigma_finset_cast (strictDecompZeroPos S n b hb)
      (fun i ↦ PowerSeries.coeff n (straightF R S (i.toNat - 1) (b - 1)))
      fun i ↦ (coeff_straightF R S (i.1.toNat - 1) (b - 1) n).symm

/-- Last-step equation for `straightG` when `0 < a` and `b = 0`. -/
theorem straightG_eq_pos_zero (R : Type*) [Semiring R] (S : Finset ℤ) {a : ℕ} (ha : 0 < a) :
    straightG R S a 0 =
      PowerSeries.X * ∑ j ∈ negSteps S, straightF R S (a - 1) ((-j).toNat - 1) := by
  ext n; cases n with
  | zero =>
    rw [coeff_straightG_of_not R S (by simp),
      @Fintype.card_eq_zero _ _ (isEmpty_strict_zero S a 0), Nat.cast_zero,
      PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [coeff_straightG_of_not R S (by simp), PowerSeries.coeff_succ_X_mul, map_sum]
    exact card_sigma_finset_cast (strictDecompPosZero S n a ha)
      (fun j ↦ PowerSeries.coeff n (straightF R S (a - 1) ((-j).toNat - 1)))
      fun j ↦ (coeff_straightF R S (a - 1) ((-j.1).toNat - 1) n).symm

/-- First-and-last-step equation for `straightG` when `a = 0` and `b = 0`. -/
theorem straightG_eq_zero_zero (R : Type*) [Semiring R] (S : Finset ℤ) :
    straightG R S 0 0 =
      PowerSeries.X ^ 2 *
        ∑ i ∈ posSteps S, ∑ j ∈ negSteps S, straightF R S (i.toNat - 1) ((-j).toNat - 1) := by
  ext n; rcases n with _ | _ | n
  · simp [PowerSeries.coeff_X_pow_mul', @Fintype.card_eq_zero _ _ (isEmpty_strict_zero S 0 0)]
  · rw [coeff_one_straightG_zero_zero]; simp [PowerSeries.coeff_X_pow_mul']
  · rw [coeff_straightG_of_not R S (by simp), show n + 1 + 1 = n + 2 from rfl,
      PowerSeries.coeff_X_pow_mul, map_sum]
    refine card_sigma_finset_cast (strictDecompZeroZero S n)
      (fun i ↦ PowerSeries.coeff n (∑ j ∈ negSteps S, straightF R S (i.toNat - 1) ((-j).toNat - 1)))
      fun i ↦ ?_
    rw [Fintype.card_sigma, Nat.cast_sum, map_sum, Finset.univ_eq_attach,
      ← Finset.sum_attach (negSteps S)
        fun j ↦ PowerSeries.coeff n (straightF R S (i.1.toNat - 1) ((-j).toNat - 1))]
    exact Finset.sum_congr rfl fun j _ ↦ (coeff_straightF R S _ _ n).symm

/-! ### Trivial step sets (`posSteps S = ∅` or `negSteps S = ∅`) -/

/-- If `S` has no strictly positive steps, then `straightG R S 0 b = 0` for all `b : ℕ`. -/
theorem straightG_eq_zero_of_posSteps_empty (R : Type*) [Semiring R] {S : Finset ℤ}
    (hP : posSteps S = ∅) (b : ℕ) : straightG R S 0 b = 0 := by
  cases b with
  | zero => rw [straightG_eq_zero_zero, hP, Finset.sum_empty, mul_zero]
  | succ b => rw [straightG_eq_zero_pos R S (Nat.succ_pos b), hP, Finset.sum_empty, mul_zero]

/-- If `S` has no strictly negative steps, then `straightG R S a 0 = 0` for all `a : ℕ`. -/
theorem straightG_eq_zero_of_negSteps_empty (R : Type*) [Semiring R] {S : Finset ℤ}
    (hN : negSteps S = ∅) (a : ℕ) : straightG R S a 0 = 0 := by
  cases a with
  | zero => rw [straightG_eq_zero_zero, hN]; simp
  | succ a => rw [straightG_eq_pos_zero R S (Nat.succ_pos a), hN, Finset.sum_empty, mul_zero]

/-- If `S` has no positive steps and `0 ∉ S`, then `straightF R S 0 0 = 1`. -/
theorem straightF_zero_zero_of_posSteps_empty_not_mem (R : Type*) [Semiring R] {S : Finset ℤ}
    (hP : posSteps S = ∅) (h0 : (0 : ℤ) ∉ S) : straightF R S 0 0 = 1 := by
  rw [straightF_eq_zero_zero_not_mem R S h0, straightG_eq_zero_of_posSteps_empty R hP 0,
    zero_mul, add_zero]

/-- If `S` has no negative steps and `0 ∉ S`, then `straightF R S 0 0 = 1`. -/
theorem straightF_zero_zero_of_negSteps_empty_not_mem (R : Type*) [Semiring R] {S : Finset ℤ}
    (hN : negSteps S = ∅) (h0 : (0 : ℤ) ∉ S) : straightF R S 0 0 = 1 := by
  rw [straightF_eq_zero_zero_not_mem R S h0, straightG_eq_zero_of_negSteps_empty R hN 0,
    zero_mul, add_zero]

private theorem eq_mk_one_of_eq_one_add_X_mul {R : Type*} [Semiring R] {f : R⟦X⟧}
    (hf : f = 1 + PowerSeries.X * f) : f = PowerSeries.mk 1 := by
  ext n; rw [PowerSeries.coeff_mk, Pi.one_apply]
  induction n with
  | zero => simpa using congrArg (PowerSeries.coeff 0) hf
  | succ n ih =>
    have hn := congrArg (PowerSeries.coeff (n + 1)) hf
    rw [map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
      zero_add, PowerSeries.coeff_succ_X_mul] at hn
    exact hn.trans ih

private theorem straightF_zero_zero_eq_of_g0 (R : Type*) [Semiring R] {S : Finset ℤ}
    (h0 : (0 : ℤ) ∈ S) (hg : straightG R S 0 0 = 0) :
    straightF R S 0 0 = 1 + PowerSeries.X * straightF R S 0 0 := by
  have hf := straightF_eq_zero_zero_mem R S h0; rwa [hg, zero_mul, add_zero] at hf

/-- If `S` has no positive steps and `0 ∈ S`, then `straightF R S 0 0 = PowerSeries.mk 1`. -/
theorem straightF_zero_zero_of_posSteps_empty_mem (R : Type*) [Semiring R] {S : Finset ℤ}
    (hP : posSteps S = ∅) (h0 : (0 : ℤ) ∈ S) : straightF R S 0 0 = PowerSeries.mk 1 :=
  eq_mk_one_of_eq_one_add_X_mul
    (straightF_zero_zero_eq_of_g0 R h0 (straightG_eq_zero_of_posSteps_empty R hP 0))

/-- If `S` has no positive steps and `0 ∈ S` over a ring `R`, then
`(1 - X) * straightF R S 0 0 = 1`. -/
theorem one_sub_X_mul_straightF_zero_zero_of_posSteps_empty_mem (R : Type*) [Ring R]
    {S : Finset ℤ} (hP : posSteps S = ∅) (h0 : (0 : ℤ) ∈ S) :
    (1 - PowerSeries.X) * straightF R S 0 0 = 1 := by
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  exact straightF_zero_zero_eq_of_g0 R h0 (straightG_eq_zero_of_posSteps_empty R hP 0)

/-- If `S` has no negative steps and `0 ∈ S`, then `straightF R S 0 0 = PowerSeries.mk 1`. -/
theorem straightF_zero_zero_of_negSteps_empty_mem (R : Type*) [Semiring R] {S : Finset ℤ}
    (hN : negSteps S = ∅) (h0 : (0 : ℤ) ∈ S) : straightF R S 0 0 = PowerSeries.mk 1 :=
  eq_mk_one_of_eq_one_add_X_mul
    (straightF_zero_zero_eq_of_g0 R h0 (straightG_eq_zero_of_negSteps_empty R hN 0))

/-- If `S` has no negative steps and `0 ∈ S` over a ring `R`, then
`(1 - X) * straightF R S 0 0 = 1`. -/
theorem one_sub_X_mul_straightF_zero_zero_of_negSteps_empty_mem (R : Type*) [Ring R]
    {S : Finset ℤ} (hN : negSteps S = ∅) (h0 : (0 : ℤ) ∈ S) :
    (1 - PowerSeries.X) * straightF R S 0 0 = 1 := by
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  exact straightF_zero_zero_eq_of_g0 R h0 (straightG_eq_zero_of_negSteps_empty R hN 0)

/-! ### Finite closed polynomial system, Jacobian invertibility, algebraicity, and D-finiteness -/

/-- Upper bound `A` on the first coordinate `a` needed to close the straight-enumeration
recurrence system containing `(a₀, b₀)` for step set `S`. -/
def straightBoundA (S : Finset ℤ) (a₀ : ℕ) : ℕ :=
  max ((posSteps S).sup Int.toNat) (a₀ + 1)

/-- Unfolding formula for `straightBoundA`. -/
theorem straightBoundA_def (S : Finset ℤ) (a₀ : ℕ) :
    straightBoundA S a₀ = max ((posSteps S).sup Int.toNat) (a₀ + 1) := by rfl

/-- Upper bound `B` on the second coordinate `b` needed to close the straight-enumeration
recurrence system containing `(a₀, b₀)` for step set `S`. -/
def straightBoundB (S : Finset ℤ) (b₀ : ℕ) : ℕ :=
  max ((negSteps S).sup fun j ↦ (-j).toNat) (b₀ + 1)

/-- Unfolding formula for `straightBoundB`. -/
theorem straightBoundB_def (S : Finset ℤ) (b₀ : ℕ) :
    straightBoundB S b₀ = max ((negSteps S).sup fun j ↦ (-j).toNat) (b₀ + 1) := by rfl

/-- Target coordinate `a₀` lies strictly below `straightBoundA S a₀`. -/
theorem lt_straightBoundA (S : Finset ℤ) (a₀ : ℕ) : a₀ < straightBoundA S a₀ := by
  rw [straightBoundA_def]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self a₀) (le_max_right _ _)

/-- Target coordinate `b₀` lies strictly below `straightBoundB S b₀`. -/
theorem lt_straightBoundB (S : Finset ℤ) (b₀ : ℕ) : b₀ < straightBoundB S b₀ := by
  rw [straightBoundB_def]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self b₀) (le_max_right _ _)

/-- Every positive step magnitude is bounded by `straightBoundA S a₀`. -/
theorem posSteps_le_straightBoundA (S : Finset ℤ) (a₀ : ℕ) :
    ∀ i ∈ posSteps S, i.toNat ≤ straightBoundA S a₀ := fun i hi ↦ by
  rw [straightBoundA_def]; exact le_trans (Finset.le_sup (f := Int.toNat) hi) (le_max_left _ _)

/-- Every negative step magnitude is bounded by `straightBoundB S b₀`. -/
theorem negSteps_le_straightBoundB (S : Finset ℤ) (b₀ : ℕ) :
    ∀ j ∈ negSteps S, (-j).toNat ≤ straightBoundB S b₀ := fun j hj ↦ by
  rw [straightBoundB_def]
  exact le_trans (Finset.le_sup (f := fun x : ℤ ↦ (-x).toNat) hj) (le_max_left _ _)

private theorem mul_add_lt_mul {A B a b : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B :=
  lt_of_lt_of_le (Nat.add_lt_add_left hb _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right B ha)

private theorem mul_add_lt_two_mul {A B a b : ℕ} (ha : a < A) (hb : b < B) :
    a * B + b < 2 * A * B := by
  have h1 := mul_add_lt_mul ha hb; rw [show 2 * A * B = A * B + A * B by ring]; omega

private theorem add_mul_add_lt_two_mul {A B a b : ℕ} (ha : a < A) (hb : b < B) :
    A * B + a * B + b < 2 * A * B := by
  have h1 := mul_add_lt_mul ha hb; rw [show 2 * A * B = A * B + A * B by ring]; omega

/-- Variable index in `Fin (2 * A * B)` corresponding to `g[a, b]` (`0 .. A * B - 1`). -/
def straightGIdx (A B a b : ℕ) (ha : a < A) (hb : b < B) : Fin (2 * A * B) :=
  ⟨a * B + b, mul_add_lt_two_mul ha hb⟩

/-- Unfolding formula for `(straightGIdx A B a b ha hb).1`. -/
@[simp] theorem val_straightGIdx (A B a b : ℕ) (ha : a < A) (hb : b < B) :
    (straightGIdx A B a b ha hb).1 = a * B + b := by rfl

/-- Variable index in `Fin (2 * A * B)` corresponding to `f[a, b]` (`A * B .. 2 * A * B - 1`). -/
def straightFIdx (A B a b : ℕ) (ha : a < A) (hb : b < B) : Fin (2 * A * B) :=
  ⟨A * B + a * B + b, add_mul_add_lt_two_mul ha hb⟩

/-- Unfolding formula for `(straightFIdx A B a b ha hb).1`. -/
@[simp] theorem val_straightFIdx (A B a b : ℕ) (ha : a < A) (hb : b < B) :
    (straightFIdx A B a b ha hb).1 = A * B + a * B + b := by rfl

private theorem straightGIdx_lt_straightFIdx {A B a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : a₁ < A) (hb₁ : b₁ < B) (ha₂ : a₂ < A) (hb₂ : b₂ < B) :
    straightGIdx A B a₁ b₁ ha₁ hb₁ < straightFIdx A B a₂ b₂ ha₂ hb₂ := by
  have h := mul_add_lt_mul ha₁ hb₁
  exact Fin.lt_def.mpr (by simp only [val_straightGIdx, val_straightFIdx]; omega)

private theorem straightFIdx_lt_of_lt_left {A B a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : a₁ < A) (hb₁ : b₁ < B) (ha₂ : a₂ < A) (hb₂ : b₂ < B) (hlt : a₁ < a₂) :
    straightFIdx A B a₁ b₁ ha₁ hb₁ < straightFIdx A B a₂ b₂ ha₂ hb₂ := by
  have h1 := mul_add_lt_mul hlt hb₁; exact Fin.lt_def.mpr (by simp only [val_straightFIdx]; omega)

private theorem straightFIdx_lt_of_eq_lt {A B a b₁ b₂ : ℕ}
    (ha : a < A) (hb₁ : b₁ < B) (hb₂ : b₂ < B) (hlt : b₁ < b₂) :
    straightFIdx A B a b₁ ha hb₁ < straightFIdx A B a b₂ ha hb₂ :=
  Fin.lt_def.mpr (by simp only [val_straightFIdx]; omega)

/-- Solution vector in `R⟦X⟧` assigning `straightG R S a b` to indices `< A * B` and
`straightF R S a b` to indices `≥ A * B`. -/
noncomputable def straightSol (R : Type*) [Semiring R] (S : Finset ℤ) (A B : ℕ) :
    Fin (2 * A * B) → R⟦X⟧ := fun k ↦
  if k.1 < A * B then straightG R S (k.1 / B) (k.1 % B)
  else straightF R S ((k.1 - A * B) / B) ((k.1 - A * B) % B)

/-- Unfolding formula for `straightSol`. -/
theorem straightSol_def (R : Type*) [Semiring R] (S : Finset ℤ) (A B : ℕ) (k : Fin (2 * A * B)) :
    straightSol R S A B k = if k.1 < A * B then straightG R S (k.1 / B) (k.1 % B)
      else straightF R S ((k.1 - A * B) / B) ((k.1 - A * B) % B) := by rfl

private theorem mul_add_div_eq {B a b : ℕ} (hb : b < B) : (a * B + b) / B = a := by
  rw [mul_comm a B, Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb, add_zero]

private theorem mul_add_mod_eq {B a b : ℕ} (hb : b < B) : (a * B + b) % B = b := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]

/-- Evaluating `straightSol` at `straightGIdx A B a b` yields `straightG R S a b`. -/
@[simp] theorem straightSol_apply_gIdx (R : Type*) [Semiring R] (S : Finset ℤ) {A B a b : ℕ}
    (ha : a < A) (hb : b < B) :
    straightSol R S A B (straightGIdx A B a b ha hb) = straightG R S a b := by
  rw [straightSol_def, val_straightGIdx,
    ite_eq_left_iff.mpr (fun h ↦ absurd (mul_add_lt_mul ha hb) h),
    mul_add_div_eq hb, mul_add_mod_eq hb]

/-- Evaluating `straightSol` at `straightFIdx A B a b` yields `straightF R S a b`. -/
@[simp] theorem straightSol_apply_fIdx (R : Type*) [Semiring R] (S : Finset ℤ) {A B a b : ℕ}
    (ha : a < A) (hb : b < B) :
    straightSol R S A B (straightFIdx A B a b ha hb) = straightF R S a b := by
  rw [straightSol_def, val_straightFIdx, ite_eq_right_iff.mpr (fun h ↦ by omega),
    show A * B + a * B + b - A * B = a * B + b by omega, mul_add_div_eq hb, mul_add_mod_eq hb]

private noncomputable def straightGPoly (S : Finset ℤ) (A B a b : ℕ) (ha : a < A) (hb : b < B) :
    MvPolynomial (Fin (2 * A * B)) ℚ[X] :=
  match a, b with
  | 0, 0 =>
    MvPolynomial.X (straightGIdx A B 0 0 ha hb) -
      MvPolynomial.C (Polynomial.X ^ 2) * ∑ i ∈ posSteps S, ∑ j ∈ negSteps S,
        if hi : i.toNat - 1 < A then if hj : (-j).toNat - 1 < B then
          MvPolynomial.X (straightFIdx A B (i.toNat - 1) ((-j).toNat - 1) hi hj)
        else 0 else 0
  | 0, b + 1 =>
    MvPolynomial.X (straightGIdx A B 0 (b + 1) ha hb) -
      MvPolynomial.C Polynomial.X * ∑ i ∈ posSteps S,
        if hi : i.toNat - 1 < A then
          MvPolynomial.X (straightFIdx A B (i.toNat - 1) b hi (Nat.lt_of_succ_lt hb)) else 0
  | a + 1, 0 =>
    MvPolynomial.X (straightGIdx A B (a + 1) 0 ha hb) -
      MvPolynomial.C Polynomial.X * ∑ j ∈ negSteps S,
        if hj : (-j).toNat - 1 < B then
          MvPolynomial.X (straightFIdx A B a ((-j).toNat - 1) (Nat.lt_of_succ_lt ha) hj) else 0
  | a + 1, b + 1 => MvPolynomial.X (straightGIdx A B (a + 1) (b + 1) ha hb)

private noncomputable def straightFPoly (S : Finset ℤ) (A B a b : ℕ) (ha : a < A) (hb : b < B) :
    MvPolynomial (Fin (2 * A * B)) ℚ[X] :=
  match a, b with
  | 0, 0 =>
    let x00 : MvPolynomial (Fin (2 * A * B)) ℚ[X] := MvPolynomial.X (straightFIdx A B 0 0 ha hb)
    let g00 : MvPolynomial (Fin (2 * A * B)) ℚ[X] := MvPolynomial.X (straightGIdx A B 0 0 ha hb)
    if (0 : ℤ) ∈ S then x00 - 1 - MvPolynomial.C Polynomial.X * x00 - g00 * x00
    else x00 - 1 - g00 * x00
  | 0, b + 1 =>
    MvPolynomial.X (straightFIdx A B 0 (b + 1) ha hb) -
      MvPolynomial.X (straightFIdx A B 0 0 ha (Nat.zero_lt_of_lt hb)) *
        MvPolynomial.X (straightGIdx A B 0 (b + 1) ha hb)
  | a + 1, 0 =>
    MvPolynomial.X (straightFIdx A B (a + 1) 0 ha hb) -
      MvPolynomial.X (straightGIdx A B (a + 1) 0 ha hb) *
        MvPolynomial.X (straightFIdx A B 0 0 (Nat.zero_lt_of_lt ha) hb)
  | a + 1, b + 1 =>
    MvPolynomial.X (straightFIdx A B (a + 1) (b + 1) ha hb) -
      MvPolynomial.X (straightGIdx A B (a + 1) 0 ha (Nat.zero_lt_of_lt hb)) *
        MvPolynomial.X (straightFIdx A B 0 (b + 1) (Nat.zero_lt_of_lt ha) hb) -
      MvPolynomial.X (straightFIdx A B a b (Nat.lt_of_succ_lt ha) (Nat.lt_of_succ_lt hb))

private theorem div_lt_of_lt_mul {k A B : ℕ} (hk : k < A * B) : k / B < A :=
  Nat.div_lt_of_lt_mul (by rwa [mul_comm])

private theorem mod_lt_of_lt_mul {k A B : ℕ} (hk : k < A * B) : k % B < B :=
  Nat.mod_lt k (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk)

private theorem sub_lt_of_not_lt {k A B : ℕ} (hklt : k < 2 * A * B) (hk : ¬k < A * B) :
    k - A * B < A * B := by
  rw [show 2 * A * B = A * B + A * B by ring] at hklt; omega

/-- The `2 * A * B` × `2 * A * B` polynomial system over `ℚ[X]` encoding the recurrence
equations for `(g[a, b], f[a, b])` with `a < A` and `b < B`. -/
noncomputable def straightSystem (S : Finset ℤ) (A B : ℕ) :
    Fin (2 * A * B) → MvPolynomial (Fin (2 * A * B)) ℚ[X] := fun k ↦
  if hk : k.1 < A * B then
    straightGPoly S A B (k.1 / B) (k.1 % B) (div_lt_of_lt_mul hk) (mod_lt_of_lt_mul hk)
  else
    have hr : k.1 - A * B < A * B := sub_lt_of_not_lt k.isLt hk
    straightFPoly S A B ((k.1 - A * B) / B) ((k.1 - A * B) % B)
      (div_lt_of_lt_mul hr) (mod_lt_of_lt_mul hr)

/-- Row formula for `straightSystem` at variable index `straightGIdx A B a b`. -/
theorem straightSystem_apply_gIdx (S : Finset ℤ) {A B a b : ℕ} (ha : a < A) (hb : b < B) :
    straightSystem S A B (straightGIdx A B a b ha hb) =
      match a, b with
      | 0, 0 => MvPolynomial.X (straightGIdx A B 0 0 ha hb) -
          MvPolynomial.C (Polynomial.X ^ 2) * ∑ i ∈ posSteps S, ∑ j ∈ negSteps S,
            if hi : i.toNat - 1 < A then if hj : (-j).toNat - 1 < B then
              MvPolynomial.X (straightFIdx A B (i.toNat - 1) ((-j).toNat - 1) hi hj)
            else 0 else 0
      | 0, b + 1 => MvPolynomial.X (straightGIdx A B 0 (b + 1) ha hb) -
          MvPolynomial.C Polynomial.X * ∑ i ∈ posSteps S, if hi : i.toNat - 1 < A then
            MvPolynomial.X (straightFIdx A B (i.toNat - 1) b hi (Nat.lt_of_succ_lt hb)) else 0
      | a + 1, 0 => MvPolynomial.X (straightGIdx A B (a + 1) 0 ha hb) -
          MvPolynomial.C Polynomial.X * ∑ j ∈ negSteps S, if hj : (-j).toNat - 1 < B then
            MvPolynomial.X (straightFIdx A B a ((-j).toNat - 1) (Nat.lt_of_succ_lt ha) hj) else 0
      | a + 1, b + 1 => MvPolynomial.X (straightGIdx A B (a + 1) (b + 1) ha hb) := by
  change (if hk : (straightGIdx A B a b ha hb).1 < A * B then _ else _) = _
  rw [dite_eq_left_of_eq_true (eq_true (by rw [val_straightGIdx]; exact mul_add_lt_mul ha hb))]
  simp only [val_straightGIdx, mul_add_div_eq hb, mul_add_mod_eq hb]; rfl

/-- Row formula for `straightSystem` at variable index `straightFIdx A B a b`. -/
theorem straightSystem_apply_fIdx (S : Finset ℤ) {A B a b : ℕ} (ha : a < A) (hb : b < B) :
    straightSystem S A B (straightFIdx A B a b ha hb) =
      match a, b with
      | 0, 0 =>
        let x00 := MvPolynomial.X (straightFIdx A B 0 0 ha hb)
        let g00 := MvPolynomial.X (straightGIdx A B 0 0 ha hb)
        if (0 : ℤ) ∈ S then x00 - 1 - MvPolynomial.C Polynomial.X * x00 - g00 * x00
        else x00 - 1 - g00 * x00
      | 0, b + 1 => MvPolynomial.X (straightFIdx A B 0 (b + 1) ha hb) -
          MvPolynomial.X (straightFIdx A B 0 0 ha (Nat.zero_lt_of_lt hb)) *
            MvPolynomial.X (straightGIdx A B 0 (b + 1) ha hb)
      | a + 1, 0 => MvPolynomial.X (straightFIdx A B (a + 1) 0 ha hb) -
          MvPolynomial.X (straightGIdx A B (a + 1) 0 ha hb) *
            MvPolynomial.X (straightFIdx A B 0 0 (Nat.zero_lt_of_lt ha) hb)
      | a + 1, b + 1 => MvPolynomial.X (straightFIdx A B (a + 1) (b + 1) ha hb) -
          MvPolynomial.X (straightGIdx A B (a + 1) 0 ha (Nat.zero_lt_of_lt hb)) *
            MvPolynomial.X (straightFIdx A B 0 (b + 1) (Nat.zero_lt_of_lt ha) hb) -
          MvPolynomial.X (straightFIdx A B a b (Nat.lt_of_succ_lt ha) (Nat.lt_of_succ_lt hb)) := by
  change (if hk : (straightFIdx A B a b ha hb).1 < A * B then _ else _) = _
  rw [dite_eq_right_of_eq_false (eq_false (by rw [val_straightFIdx]; omega))]
  simp only [val_straightFIdx, show A * B + a * B + b - A * B = a * B + b by omega,
    mul_add_div_eq hb, mul_add_mod_eq hb]; rfl

private theorem algebraMap_ratPoly_X :
    algebraMap ℚ[X] ℚ⟦X⟧ Polynomial.X = (PowerSeries.X : ℚ⟦X⟧) := by
  rw [PowerSeries.algebraMap_apply', Polynomial.coe_X, PowerSeries.map_X]

private theorem aeval_straightGPoly {S : Finset ℤ} {A B a b : ℕ} (ha : a < A) (hb : b < B)
    (hA : ∀ i ∈ posSteps S, i.toNat ≤ A) (hB : ∀ j ∈ negSteps S, (-j).toNat ≤ B) :
    MvPolynomial.aeval (straightSol ℚ S A B) (straightGPoly S A B a b ha hb) = 0 := by
  rcases a with _ | a <;> rcases b with _ | b <;> dsimp only [straightGPoly]
  · simp only [map_sub, map_mul, map_sum, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      algebraMap_ratPoly_X, straightSol_apply_gIdx, sub_eq_zero, straightG_eq_zero_zero]
    refine congrArg _ (Finset.sum_congr rfl fun i hi_m ↦ Finset.sum_congr rfl fun j hj_m ↦ ?_)
    have hi_pos := (mem_posSteps.mp hi_m).2; have hj_neg := (mem_negSteps.mp hj_m).2
    have hiA : i.toNat - 1 < A := by have := hA i hi_m; omega
    have hjB : (-j).toNat - 1 < B := by have := hB j hj_m; omega
    split_ifs; simp
  · simp only [map_sub, map_mul, map_sum, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      algebraMap_ratPoly_X, straightSol_apply_gIdx, sub_eq_zero,
      straightG_eq_zero_pos ℚ S (Nat.succ_pos b)]
    refine congrArg _ (Finset.sum_congr rfl fun i hi_m ↦ ?_)
    have hi_pos := (mem_posSteps.mp hi_m).2
    have hiA : i.toNat - 1 < A := by have := hA i hi_m; omega
    split_ifs; simp
  · simp only [map_sub, map_mul, map_sum, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      algebraMap_ratPoly_X, straightSol_apply_gIdx, sub_eq_zero,
      straightG_eq_pos_zero ℚ S (Nat.succ_pos a)]
    refine congrArg _ (Finset.sum_congr rfl fun j hj_m ↦ ?_)
    have hj_neg := (mem_negSteps.mp hj_m).2
    have hjB : (-j).toNat - 1 < B := by have := hB j hj_m; omega
    split_ifs; simp
  · simp

private theorem aeval_straightFPoly {S : Finset ℤ} {A B a b : ℕ} (ha : a < A) (hb : b < B) :
    MvPolynomial.aeval (straightSol ℚ S A B) (straightFPoly S A B a b ha hb) = 0 := by
  rcases a with _ | a <;> rcases b with _ | b <;> dsimp only [straightFPoly]
  · by_cases h0 : (0 : ℤ) ∈ S
    · simp only [h0, ↓reduceIte, map_sub, map_mul, map_one, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, algebraMap_ratPoly_X, straightSol_apply_fIdx, straightSol_apply_gIdx]
      linear_combination straightF_eq_zero_zero_mem ℚ S h0
    · simp only [h0, ↓reduceIte, map_sub, map_mul, map_one, MvPolynomial.aeval_X,
        straightSol_apply_fIdx, straightSol_apply_gIdx]
      linear_combination straightF_eq_zero_zero_not_mem ℚ S h0
  · simp [straightF_eq_zero_pos ℚ S (Nat.succ_pos b)]
  · simp [straightF_eq_pos_zero ℚ S (Nat.succ_pos a)]
  · simp only [map_sub, map_mul, MvPolynomial.aeval_X, straightSol_apply_fIdx,
      straightSol_apply_gIdx]
    have hf := straightF_eq_pos_pos ℚ S (Nat.succ_pos a) (Nat.succ_pos b)
    simp only [Nat.succ_sub_one] at hf
    linear_combination hf

/-- The tuple `straightSol ℚ S A B` solves `straightSystem S A B` whenever `A` and `B` bound the
magnitudes of `posSteps S` and `negSteps S`. -/
theorem aeval_straightSystem {S : Finset ℤ} {A B : ℕ}
    (hA : ∀ i ∈ posSteps S, i.toNat ≤ A) (hB : ∀ j ∈ negSteps S, (-j).toNat ≤ B) :
    ∀ i : Fin (2 * A * B),
      MvPolynomial.aeval (straightSol ℚ S A B) (straightSystem S A B i) = 0 := by
  intro i; change MvPolynomial.aeval (straightSol ℚ S A B) (if hk : i.1 < A * B then _ else _) = 0
  split_ifs with hi
  · exact aeval_straightGPoly (div_lt_of_lt_mul hi) (mod_lt_of_lt_mul hi) hA hB
  · have hr := sub_lt_of_not_lt i.isLt hi
    exact aeval_straightFPoly (div_lt_of_lt_mul hr) (mod_lt_of_lt_mul hr)

private theorem constantCoeff_aeval_pderiv_X_sub_C_mul {A B : ℕ}
    (x : Fin (2 * A * B) → ℚ⟦X⟧) (i j : Fin (2 * A * B)) (p : Polynomial ℚ) (hp : p.coeff 0 = 0)
    (Q : MvPolynomial (Fin (2 * A * B)) ℚ[X]) :
    PowerSeries.constantCoeff
        (MvPolynomial.aeval x (MvPolynomial.pderiv j (MvPolynomial.X i - MvPolynomial.C p * Q))) =
      if i = j then 1 else 0 := by
  have h0 : PowerSeries.constantCoeff (algebraMap ℚ[X] ℚ⟦X⟧ p) = 0 := by
    rw [PowerSeries.algebraMap_apply', ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, Polynomial.coeff_coe, hp, map_zero]
  rw [map_sub, map_sub, map_sub, MvPolynomial.pderiv_C_mul, map_mul, map_mul, MvPolynomial.aeval_C,
    h0, zero_mul, sub_zero]
  by_cases hj : i = j
  · subst hj
    rw [MvPolynomial.pderiv_X_self, map_one, map_one,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [MvPolynomial.pderiv_X_of_ne hj, map_zero, map_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hj]

private theorem constantCoeff_aeval_pderiv_straightGPoly {S : Finset ℤ} {A B a b : ℕ}
    (ha : a < A) (hb : b < B) (j : Fin (2 * A * B)) :
    PowerSeries.constantCoeff (MvPolynomial.aeval (straightSol ℚ S A B)
        (MvPolynomial.pderiv j (straightGPoly S A B a b ha hb))) =
      if straightGIdx A B a b ha hb = j then 1 else 0 := by
  have hpX : (Polynomial.X : ℚ[X]).coeff 0 = 0 := by simp
  have hpX2 : (Polynomial.X ^ 2 : ℚ[X]).coeff 0 = 0 := by simp
  rcases a with _ | a <;> rcases b with _ | b <;> dsimp only [straightGPoly]
  · exact constantCoeff_aeval_pderiv_X_sub_C_mul _ _ j _ hpX2 _
  · exact constantCoeff_aeval_pderiv_X_sub_C_mul _ _ j _ hpX _
  · exact constantCoeff_aeval_pderiv_X_sub_C_mul _ _ j _ hpX _
  · by_cases hj : straightGIdx A B (a + 1) (b + 1) ha hb = j
    · subst hj
      rw [MvPolynomial.pderiv_X_self, map_one, map_one,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [MvPolynomial.pderiv_X_of_ne hj, map_zero, map_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj]

private theorem pderiv_mul_X_eq_zero {m : ℕ} {i₁ i₂ j : Fin m} (h₁ : i₁ < j) (h₂ : i₂ < j) :
    MvPolynomial.pderiv j (MvPolynomial.X i₁ * MvPolynomial.X i₂ : MvPolynomial (Fin m) ℚ[X]) =
      0 := by
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (Fin.ne_of_lt h₁),
    MvPolynomial.pderiv_X_of_ne (Fin.ne_of_lt h₂), zero_mul, mul_zero, add_zero]

private theorem constantCoeff_aeval_pderiv_straightFPoly_diag {S : Finset ℤ} {A B a b : ℕ}
    (ha : a < A) (hb : b < B) :
    PowerSeries.constantCoeff (MvPolynomial.aeval (straightSol ℚ S A B)
        (MvPolynomial.pderiv (straightFIdx A B a b ha hb) (straightFPoly S A B a b ha hb))) =
      1 := by
  rcases a with _ | a <;> rcases b with _ | b <;> dsimp only [straightFPoly]
  · have hg00 := Fin.ne_of_lt (straightGIdx_lt_straightFIdx ha hb ha hb)
    by_cases h0 : (0 : ℤ) ∈ S <;> simp [h0, MvPolynomial.pderiv_X_of_ne hg00, algebraMap_ratPoly_X]
  · rw [map_sub, MvPolynomial.pderiv_X_self,
      pderiv_mul_X_eq_zero (straightFIdx_lt_of_eq_lt ha (Nat.zero_lt_of_lt hb) hb (Nat.succ_pos _))
        (straightGIdx_lt_straightFIdx ha hb ha hb), sub_zero, map_one, map_one]
  · rw [map_sub, MvPolynomial.pderiv_X_self,
      pderiv_mul_X_eq_zero (straightGIdx_lt_straightFIdx ha hb ha hb)
        (straightFIdx_lt_of_lt_left (Nat.zero_lt_of_lt ha) hb ha hb (Nat.succ_pos _)),
      sub_zero, map_one, map_one]
  · simp only [map_sub]
    rw [MvPolynomial.pderiv_X_self,
      pderiv_mul_X_eq_zero (straightGIdx_lt_straightFIdx ha (Nat.zero_lt_of_lt hb) ha hb)
        (straightFIdx_lt_of_lt_left (Nat.zero_lt_of_lt ha) hb ha hb (Nat.succ_pos _)),
      MvPolynomial.pderiv_X_of_ne (Fin.ne_of_lt (straightFIdx_lt_of_lt_left
        (Nat.lt_of_succ_lt ha) (Nat.lt_of_succ_lt hb) ha hb (Nat.lt_succ_self a)))]
    simp

private theorem pderiv_straightFPoly_of_lt {S : Finset ℤ} {A B a b : ℕ}
    (ha : a < A) (hb : b < B) {j : Fin (2 * A * B)} (hj : straightFIdx A B a b ha hb < j) :
    MvPolynomial.pderiv j (straightFPoly S A B a b ha hb) = 0 := by
  rcases a with _ | a <;> rcases b with _ | b <;> dsimp only [straightFPoly]
  · have hf00 := Fin.ne_of_lt hj
    have hg00 := Fin.ne_of_lt (lt_trans (straightGIdx_lt_straightFIdx ha hb ha hb) hj)
    by_cases h0 : (0 : ℤ) ∈ S <;> simp only [h0, ↓reduceIte, map_sub, MvPolynomial.pderiv_one,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne hf00,
      MvPolynomial.pderiv_X_of_ne hg00, mul_zero, zero_mul, add_zero, sub_self]
  · rw [map_sub, MvPolynomial.pderiv_X_of_ne (Fin.ne_of_lt hj),
      pderiv_mul_X_eq_zero
        (lt_trans (straightFIdx_lt_of_eq_lt ha (Nat.zero_lt_of_lt hb) hb (Nat.succ_pos _)) hj)
        (lt_trans (straightGIdx_lt_straightFIdx ha hb ha hb) hj), sub_self]
  · rw [map_sub, MvPolynomial.pderiv_X_of_ne (Fin.ne_of_lt hj),
      pderiv_mul_X_eq_zero (lt_trans (straightGIdx_lt_straightFIdx ha hb ha hb) hj)
        (lt_trans (straightFIdx_lt_of_lt_left (Nat.zero_lt_of_lt ha) hb ha hb (Nat.succ_pos _))
          hj), sub_self]
  · have hlt := lt_trans (straightFIdx_lt_of_lt_left
      (Nat.lt_of_succ_lt ha) (Nat.lt_of_succ_lt hb) ha hb (Nat.lt_succ_self a)) hj
    rw [map_sub, map_sub, MvPolynomial.pderiv_X_of_ne (Fin.ne_of_lt hj),
      pderiv_mul_X_eq_zero
        (lt_trans (straightGIdx_lt_straightFIdx ha (Nat.zero_lt_of_lt hb) ha hb) hj)
        (lt_trans (straightFIdx_lt_of_lt_left (Nat.zero_lt_of_lt ha) hb ha hb (Nat.succ_pos _))
          hj), MvPolynomial.pderiv_X_of_ne (Fin.ne_of_lt hlt), sub_zero, sub_zero]

private theorem straightGIdx_decode {A B : ℕ} {i : Fin (2 * A * B)} (hi : i.1 < A * B) :
    straightGIdx A B (i.1 / B) (i.1 % B) (div_lt_of_lt_mul hi) (mod_lt_of_lt_mul hi) = i := by
  ext; rw [val_straightGIdx, mul_comm (i.1 / B) B, Nat.div_add_mod]

private theorem straightFIdx_decode {A B : ℕ} {i : Fin (2 * A * B)} (hi : ¬i.1 < A * B) :
    let hr := sub_lt_of_not_lt i.isLt hi
    straightFIdx A B ((i.1 - A * B) / B) ((i.1 - A * B) % B)
      (div_lt_of_lt_mul hr) (mod_lt_of_lt_mul hr) = i := by
  ext; rw [val_straightFIdx, add_assoc, mul_comm ((i.1 - A * B) / B) B, Nat.div_add_mod]; omega

/-- At `t = 0`, the evaluated Jacobian matrix of `straightSystem S A B` at `straightSol ℚ S A B`
is lower triangular with diagonal entries `1`, hence its determinant has constant term `1`. -/
theorem constantCoeff_jacobiDet_straightSystem (S : Finset ℤ) (A B : ℕ) :
    PowerSeries.constantCoeff
        (MvPolynomial.jacobiMatrixAeval (straightSystem S A B) (straightSol ℚ S A B)).det = 1 := by
  let J₀ : Matrix (Fin (2 * A * B)) (Fin (2 * A * B)) ℚ :=
    (PowerSeries.constantCoeff : ℚ⟦X⟧ →+* ℚ).mapMatrix
      (MvPolynomial.jacobiMatrixAeval (straightSystem S A B) (straightSol ℚ S A B))
  have hdet := RingHom.map_det PowerSeries.constantCoeff
    (MvPolynomial.jacobiMatrixAeval (straightSystem S A B) (straightSol ℚ S A B))
  have hJ₀_entry : ∀ i j : Fin (2 * A * B), J₀ i j = PowerSeries.constantCoeff
      (MvPolynomial.aeval (straightSol ℚ S A B) (MvPolynomial.pderiv j (straightSystem S A B i))) :=
    fun _ _ ↦ by simp [J₀, MvPolynomial.jacobiMatrixAeval_apply]
  have htri : J₀.IsLowerTriangular := by
    intro i j hij; have hij' : i < j := hij; change J₀ i j = 0; rw [hJ₀_entry]
    change PowerSeries.constantCoeff (MvPolynomial.aeval (straightSol ℚ S A B)
      (MvPolynomial.pderiv j (if hk : i.1 < A * B then _ else _))) = 0
    split_ifs with hi
    · rw [constantCoeff_aeval_pderiv_straightGPoly, straightGIdx_decode hi,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.ne_of_lt hij')]
    · rw [pderiv_straightFPoly_of_lt _ _ ((straightFIdx_decode hi).symm ▸ hij'), map_zero, map_zero]
  have hdiag : ∀ i : Fin (2 * A * B), J₀ i i = 1 := by
    intro i; rw [hJ₀_entry]
    change PowerSeries.constantCoeff (MvPolynomial.aeval (straightSol ℚ S A B)
      (MvPolynomial.pderiv i (if hk : i.1 < A * B then _ else _))) = 1
    split_ifs with hi
    · rw [constantCoeff_aeval_pderiv_straightGPoly, straightGIdx_decode hi,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · conv_rhs => rw [← constantCoeff_aeval_pderiv_straightFPoly_diag (S := S)
        (div_lt_of_lt_mul (sub_lt_of_not_lt i.isLt hi))
        (mod_lt_of_lt_mul (sub_lt_of_not_lt i.isLt hi))]
      rw [straightFIdx_decode hi]
  rw [hdet, Matrix.det_of_isLowerTriangular J₀ htri]; simp [hdiag]

private theorem isAlgebraic_straightSol (S : Finset ℤ) (a b : ℕ) :
    ∀ j, IsAlgebraic ℚ[X] (straightSol ℚ S (straightBoundA S a) (straightBoundB S b) j) :=
  PowerSeries.isAlgebraic_of_constantCoeff_jacobiDet_ne_zero
    (aeval_straightSystem (posSteps_le_straightBoundA S a) (negSteps_le_straightBoundB S b))
    (by rw [constantCoeff_jacobiDet_straightSystem]; exact one_ne_zero)

/-- For every finite step set `S : Finset ℤ` and every `a, b : ℕ`, the generating series
`straightF ℚ S a b` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_straightF (S : Finset ℤ) (a b : ℕ) :
    IsAlgebraic ℚ[X] (straightF ℚ S a b) := by
  simpa using isAlgebraic_straightSol S a b
    (straightFIdx _ _ a b (lt_straightBoundA S a) (lt_straightBoundB S b))

/-- For every finite step set `S : Finset ℤ` and every `a, b : ℕ`, the strict-walk generating
series `straightG ℚ S a b` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_straightG (S : Finset ℤ) (a b : ℕ) :
    IsAlgebraic ℚ[X] (straightG ℚ S a b) := by
  simpa using isAlgebraic_straightSol S a b
    (straightGIdx _ _ a b (lt_straightBoundA S a) (lt_straightBoundB S b))

/-- For every finite step set `S : Finset ℤ` and every `a, b : ℕ`, `straightF ℚ S a b` is
D-finite over `ℚ`. -/
theorem isDFinite_straightF (S : Finset ℤ) (a b : ℕ) :
    PowerSeries.IsDFinite ℚ (straightF ℚ S a b) :=
  PowerSeries.isDFinite_of_isAlgebraic (isAlgebraic_straightF S a b)

/-- For every finite step set `S : Finset ℤ` and every `a, b : ℕ`, `straightG ℚ S a b` is
D-finite over `ℚ`. -/
theorem isDFinite_straightG (S : Finset ℤ) (a b : ℕ) :
    PowerSeries.IsDFinite ℚ (straightG ℚ S a b) :=
  PowerSeries.isDFinite_of_isAlgebraic (isAlgebraic_straightG S a b)

/-- For every finite step set `S : Finset ℤ` and every `a, b : ℕ`, the walk-count sequence
`n ↦ Fintype.card (GenDyckWalk S n a b)` satisfies a nontrivial linear recurrence with polynomial
coefficients over `ℚ`. -/
theorem exists_pRecursive_straightF (S : Finset ℤ) (a b : ℕ) :
    ∃ (r : ℕ) (q : Fin (r + 1) → ℚ[X]), q (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin (r + 1),
        (q i).eval (n : ℚ) * (Fintype.card (GenDyckWalk S (n + i) a b) : ℚ) = 0 := by
  obtain ⟨r, q, hqr, hrec⟩ := PowerSeries.isDFinite_iff_pRecursive.mp (isDFinite_straightF S a b)
  exact ⟨r, q, hqr, fun n ↦ by simpa [smul_eq_mul, coeff_straightF] using hrec n⟩

/-! ### Classical Dyck (`S = {1, -1}`), Motzkin (`S = {1, 0, -1}`), and `S = {1, 2, -1, -2}` -/

private theorem posSteps_dyck : posSteps ({1, -1} : Finset ℤ) = {1} := by
  ext x; simp only [mem_posSteps, mem_insert, mem_singleton]; omega

private theorem negSteps_dyck : negSteps ({1, -1} : Finset ℤ) = {-1} := by
  ext x; simp only [mem_negSteps, mem_insert, mem_singleton]; omega

/-- First recurrence equation for classical Dyck walks (`S = {1, -1}`). -/
theorem straightF_dyck_eq (R : Type*) [Semiring R] :
    straightF R {1, -1} 0 0 = 1 + straightG R {1, -1} 0 0 * straightF R {1, -1} 0 0 :=
  straightF_eq_zero_zero_not_mem R {1, -1} (by decide)

/-- Second recurrence equation for classical Dyck walks (`S = {1, -1}`). -/
theorem straightG_dyck_eq (R : Type*) [Semiring R] :
    straightG R {1, -1} 0 0 = PowerSeries.X ^ 2 * straightF R {1, -1} 0 0 := by
  rw [straightG_eq_zero_zero, posSteps_dyck, negSteps_dyck]; simp

/-- Classical Dyck quadratic equation `X^2 * f^2 - f + 1 = 0`. -/
theorem straightF_dyck_quadratic (R : Type*) [CommRing R] :
    PowerSeries.X ^ 2 * straightF R {1, -1} 0 0 ^ 2 - straightF R {1, -1} 0 0 + 1 = 0 := by
  have hf := straightF_dyck_eq R; rw [straightG_dyck_eq R] at hf; linear_combination -hf

/-- Even-length classical Dyck walk counts equal the Catalan numbers. -/
theorem coeff_two_mul_straightF_dyck (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff (2 * n) (straightF R {1, -1} 0 0) = (catalan n : R) := by
  rw [coeff_straightF, Fintype.card_congr (dyckEquivDyckWord n),
    DyckWord.card_dyckWord_semilength_eq_catalan]

/-- Odd-length classical Dyck walk counts vanish. -/
theorem coeff_two_mul_add_one_straightF_dyck (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) (straightF R {1, -1} 0 0) = 0 := by
  rw [coeff_straightF, @Fintype.card_eq_zero _ _ (isEmpty_dyck_odd n), Nat.cast_zero]

/-- Bridge to Mathlib's `PowerSeries.catalanSeries`: `straightF R {1, -1} 0 0` equals
`(PowerSeries.catalanSeries.map (Nat.castRingHom R)).subst (X ^ 2)`. -/
theorem straightF_dyck_eq_subst_catalanSeries (R : Type*) [CommRing R] :
    straightF R {1, -1} 0 0 =
      (PowerSeries.catalanSeries.map (Nat.castRingHom R)).subst (PowerSeries.X ^ 2) := by
  ext m; rw [PowerSeries.coeff_subst_X_pow (R := R) (S := R) (by decide : (2 : ℕ) ≠ 0)]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_right 2 k) h),
      Nat.mul_div_cancel_left k (by decide), Algebra.algebraMap_self, RingHom.id_apply,
      PowerSeries.coeff_map, PowerSeries.catalanSeries_coeff, coeff_two_mul_straightF_dyck]; rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), coeff_two_mul_add_one_straightF_dyck]

private theorem posSteps_motzkin : posSteps ({1, 0, -1} : Finset ℤ) = {1} := by
  ext x; simp only [mem_posSteps, mem_insert, mem_singleton]; omega

private theorem negSteps_motzkin : negSteps ({1, 0, -1} : Finset ℤ) = {-1} := by
  ext x; simp only [mem_negSteps, mem_insert, mem_singleton]; omega

/-- First recurrence equation for Motzkin walks (`S = {1, 0, -1}`). -/
theorem straightF_motzkin_eq (R : Type*) [Semiring R] :
    straightF R {1, 0, -1} 0 0 = 1 + PowerSeries.X * straightF R {1, 0, -1} 0 0 +
      straightG R {1, 0, -1} 0 0 * straightF R {1, 0, -1} 0 0 :=
  straightF_eq_zero_zero_mem R {1, 0, -1} (by simp)

/-- Second recurrence equation for Motzkin walks (`S = {1, 0, -1}`). -/
theorem straightG_motzkin_eq (R : Type*) [Semiring R] :
    straightG R {1, 0, -1} 0 0 = PowerSeries.X ^ 2 * straightF R {1, 0, -1} 0 0 := by
  rw [straightG_eq_zero_zero, posSteps_motzkin, negSteps_motzkin]; simp

/-- Motzkin quadratic functional equation `X^2 * f^2 + X * f + 1 = f`. -/
theorem straightF_motzkin_quadratic (R : Type*) [Semiring R] :
    PowerSeries.X ^ 2 * straightF R {1, 0, -1} 0 0 ^ 2 +
        PowerSeries.X * straightF R {1, 0, -1} 0 0 + 1 = straightF R {1, 0, -1} 0 0 := by
  have hf := straightF_motzkin_eq R; rw [straightG_motzkin_eq R, mul_assoc, ← sq] at hf
  conv_rhs => rw [hf]
  abel

/-- Bridge to `PowerSeries.motzkinSeries`: `straightF R {1, 0, -1} 0 0 = motzkinSeries R`. -/
theorem straightF_motzkin_eq_motzkinSeries (R : Type*) [Semiring R] :
    straightF R {1, 0, -1} 0 0 = PowerSeries.motzkinSeries R :=
  PowerSeries.eq_motzkinSeries_iff.mpr (straightF_motzkin_quadratic R)

/-- Motzkin walk counts equal `Nat.motzkin`. -/
theorem coeff_straightF_motzkin (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (straightF R {1, 0, -1} 0 0) = (Nat.motzkin n : R) := by
  rw [straightF_motzkin_eq_motzkinSeries, PowerSeries.coeff_motzkinSeries]

private theorem posSteps_12m1m2 : posSteps ({1, 2, -1, -2} : Finset ℤ) = {1, 2} := by
  ext x; simp only [mem_posSteps, mem_insert, mem_singleton]; omega

private theorem negSteps_12m1m2 : negSteps ({1, 2, -1, -2} : Finset ℤ) = {-1, -2} := by
  ext x; simp only [mem_negSteps, mem_insert, mem_singleton]; omega

/-- The 7-equation polynomial system for `S = {1, 2, -1, -2}` in the seven quantities
`f[0, 0], f[0, 1], f[1, 0], f[1, 1], g[0, 0], g[0, 1], g[1, 0]`. -/
theorem straight_12m1m2_system (R : Type*) [CommSemiring R] :
    let S : Finset ℤ := {1, 2, -1, -2}
    straightF R S 0 0 = straightF R S 0 0 * straightG R S 0 0 + 1 ∧
    straightF R S 0 1 = straightF R S 0 0 * straightG R S 0 1 ∧
    straightF R S 1 0 = straightG R S 1 0 * straightF R S 0 0 ∧
    straightF R S 1 1 = straightF R S 0 1 * straightG R S 1 0 + straightF R S 0 0 ∧
    straightG R S 0 0 = PowerSeries.X ^ 2 * straightF R S 0 0 +
      PowerSeries.X ^ 2 * straightF R S 0 1 + PowerSeries.X ^ 2 * straightF R S 1 0 +
      PowerSeries.X ^ 2 * straightF R S 1 1 ∧
    straightG R S 0 1 = PowerSeries.X * straightF R S 0 0 + PowerSeries.X * straightF R S 1 0 ∧
    straightG R S 1 0 = PowerSeries.X * straightF R S 0 0 + PowerSeries.X * straightF R S 0 1 := by
  intro S
  refine ⟨?_, straightF_eq_zero_pos R S Nat.one_pos, straightF_eq_pos_zero R S Nat.one_pos,
    ?_, ?_, ?_, ?_⟩
  · have h := straightF_eq_zero_zero_not_mem R S (by simp [S]); rwa [mul_comm, add_comm] at h
  · have h := straightF_eq_pos_pos R S Nat.one_pos Nat.one_pos
    rwa [mul_comm (straightG R S 1 0)] at h
  · rw [straightG_eq_zero_zero, posSteps_12m1m2, negSteps_12m1m2,
      Finset.sum_pair (by decide : (1 : ℤ) ≠ 2)]
    simp only [Finset.sum_pair (by decide : (-1 : ℤ) ≠ -2)]; norm_num [mul_add, add_assoc]
  · rw [straightG_eq_zero_pos R S Nat.one_pos, posSteps_12m1m2,
      Finset.sum_pair (by decide : (1 : ℤ) ≠ 2)]; norm_num [mul_add]
  · rw [straightG_eq_pos_zero R S Nat.one_pos, negSteps_12m1m2,
      Finset.sum_pair (by decide : (-1 : ℤ) ≠ -2)]; norm_num [mul_add]

/-- Eliminating the auxiliary variables from `straight_12m1m2_system` yields the quartic
equation for `straightF R {1, 2, -1, -2} 0 0`. -/
theorem straightF_12m1m2_quartic (R : Type*) [CommRing R] :
    let f := straightF R {1, 2, -1, -2} 0 0
    PowerSeries.X ^ 4 * f ^ 4 - (2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 2) * f ^ 3 +
      (3 * PowerSeries.X ^ 2 + 2 * PowerSeries.X) * f ^ 2 -
      (2 * PowerSeries.X + 1) * f + 1 = 0 := by
  obtain ⟨hf00, hf01, hf10, hf11, hg00, hg01, hg10⟩ := straight_12m1m2_system R
  set f00 := straightF R {1, 2, -1, -2} 0 0; set f01 := straightF R {1, 2, -1, -2} 0 1
  set f10 := straightF R {1, 2, -1, -2} 1 0; set f11 := straightF R {1, 2, -1, -2} 1 1
  set g00 := straightG R {1, 2, -1, -2} 0 0; set g01 := straightG R {1, 2, -1, -2} 0 1
  set g10 := straightG R {1, 2, -1, -2} 1 0
  have hu : IsUnit (1 + PowerSeries.X * f00) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [PowerSeries.constantCoeff_X]
  have hsymm_mul : (1 + PowerSeries.X * f00) * (f01 - f10) = 0 := by
    linear_combination hf01 - hf10 + f00 * hg01 - f00 * hg10
  have hsymm : f01 = f10 := sub_eq_zero.mp (hu.mul_right_eq_zero.mp hsymm_mul)
  have h1 : (1 - PowerSeries.X * f00) * f01 = PowerSeries.X * f00 ^ 2 := by
    linear_combination hf01 + f00 * hg01 - PowerSeries.X * f00 * hsymm
  have h2 : (1 - PowerSeries.X * f00) * g10 = PowerSeries.X * f00 := by
    linear_combination (1 - PowerSeries.X * f00) * hg10 + PowerSeries.X * h1
  have h3 : (1 - PowerSeries.X * f00) ^ 2 * f11 =
      2 * PowerSeries.X ^ 2 * f00 ^ 3 - 2 * PowerSeries.X * f00 ^ 2 + f00 := by
    linear_combination (1 - PowerSeries.X * f00) ^ 2 * hf11 +
      ((1 - PowerSeries.X * f00) * f01) * h2 + PowerSeries.X * f00 * h1
  linear_combination -(1 - PowerSeries.X * f00) ^ 2 * hf00 -
    (1 - PowerSeries.X * f00) ^ 2 * f00 * hg00 -
    PowerSeries.X ^ 2 * f00 * (2 * (1 - PowerSeries.X * f00) * h1 + h3) +
    PowerSeries.X ^ 2 * f00 * (1 - PowerSeries.X * f00) ^ 2 * hsymm

end Papers.arxiv_2305_09030
