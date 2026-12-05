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

public import PaperLib.RingTheory.PowerSeries.DFinite
public import Papers.arxiv_2305_09030.WalkOps
public import Papers.arxiv_2305_09030.Walks

import Mathlib.Tactic.Ring
import Papers.arxiv_2305_09030.Decomp
import Papers.arxiv_2305_09030.StrictDecomp

/-!
# Area-Weighted Generating Functions and Non-Algebraicity

Area-weighted generating functions `areaF`, `areaG` (`u = Polynomial.X` representing `q^{1/2}`),
`(0, 0)` integer-area specializations `areaF00`, `areaG00` (`q = Polynomial.X`), the `q ↦ u^2`
bridge, all eight generalized functional equations, the classical Dyck and Motzkin functional
equations, non-algebraicity of Dyck `areaF00` over `(Polynomial ℚ)[X]` and `(RatFunc ℚ)[X]`, and
the seven-equation system for `S = {2, 1, 0, -1, -2}`.

## Main declarations

- `Papers.«arxiv-2305.09030».areaF`, `Papers.«arxiv-2305.09030».areaG`,
  `Papers.«arxiv-2305.09030».areaF00`, `Papers.«arxiv-2305.09030».areaG00`
- `Papers.«arxiv-2305.09030».map_areaF00_eq_areaF`,
  `Papers.«arxiv-2305.09030».map_areaG00_eq_areaG`
- `Papers.«arxiv-2305.09030».areaF_eq_pos_pos`, `Papers.«arxiv-2305.09030».areaF_eq_pos_zero`,
  `Papers.«arxiv-2305.09030».areaF_eq_zero_pos`,
  `Papers.«arxiv-2305.09030».areaF_eq_zero_zero_not_mem`,
  `Papers.«arxiv-2305.09030».areaF_eq_zero_zero_mem`, `Papers.«arxiv-2305.09030».areaG_eq_zero_pos`,
  `Papers.«arxiv-2305.09030».areaG_eq_pos_zero`, `Papers.«arxiv-2305.09030».areaG_eq_zero_zero`
- `Papers.«arxiv-2305.09030».dyck_areaF00_eq`, `Papers.«arxiv-2305.09030».motzkin_areaF00_eq`
- `Papers.«arxiv-2305.09030».not_isDFinite_eval_dyck_areaF00`,
  `Papers.«arxiv-2305.09030».not_isAlgebraic_dyck_areaF00`,
  `Papers.«arxiv-2305.09030».not_isAlgebraic_map_ratFunc_dyck_areaF00`
- `Papers.«arxiv-2305.09030».area_system_21012`

## Source correspondence

Formalizes `main.tex` (`arXiv:2305.09030`, lines 189–221 and
424–568).
-/

public section

namespace Papers.arxiv_2305_09030

open Finset
open scoped PowerSeries

/-! ### Area-weighted generating functions and specialization bridges -/

/-- Area-weighted generating function `f[a, b](t)` for generalized Dyck walks with step set `S`,
where `u := (Polynomial.X : Polynomial R)` represents `q^{1/2}`. -/
noncomputable def areaF (R : Type*) [Semiring R] (S : Finset ℤ) (a b : ℕ) : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ w : GenDyckWalk S n a b, (Polynomial.X : Polynomial R) ^ w.twiceArea

/-- Unfolding formula for `areaF`. -/
theorem areaF_def (R : Type*) [Semiring R] (S : Finset ℤ) (a b : ℕ) :
    areaF R S a b = PowerSeries.mk fun n ↦
      ∑ w : GenDyckWalk S n a b, (Polynomial.X : Polynomial R) ^ w.twiceArea := by rfl

@[simp] theorem coeff_areaF (R : Type*) [Semiring R] (S : Finset ℤ) (a b n : ℕ) :
    PowerSeries.coeff n (areaF R S a b) =
      ∑ w : GenDyckWalk S n a b, (Polynomial.X : Polynomial R) ^ w.twiceArea := by
  rw [areaF_def, PowerSeries.coeff_mk]

/-- Area-weighted generating function `g[a, b](t)` for strict generalized Dyck walks (`0` when
both `0 < a` and `0 < b`). -/
noncomputable def areaG (R : Type*) [Semiring R] (S : Finset ℤ) (a b : ℕ) : (Polynomial R)⟦X⟧ :=
  if 0 < a ∧ 0 < b then 0 else PowerSeries.mk fun n ↦
    ∑ w : StrictGenDyckWalk S n a b, (Polynomial.X : Polynomial R) ^ w.1.twiceArea

/-- Unfolding formula for `areaG`. -/
theorem areaG_def (R : Type*) [Semiring R] (S : Finset ℤ) (a b : ℕ) :
    areaG R S a b = if 0 < a ∧ 0 < b then 0 else PowerSeries.mk fun n ↦
      ∑ w : StrictGenDyckWalk S n a b, (Polynomial.X : Polynomial R) ^ w.1.twiceArea := by rfl

@[simp] theorem areaG_of_pos (R : Type*) [Semiring R] (S : Finset ℤ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) : areaG R S a b = 0 := by
  rw [areaG_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hb⟩ h]

@[simp] theorem coeff_areaG (R : Type*) [Semiring R] (S : Finset ℤ) (a b n : ℕ) :
    PowerSeries.coeff n (areaG R S a b) = if 0 < a ∧ 0 < b then 0
      else ∑ w : StrictGenDyckWalk S n a b, (Polynomial.X : Polynomial R) ^ w.1.twiceArea := by
  rw [areaG_def]; split_ifs <;> simp

/-- Integer-area `(0, 0)` generating function `f[0, 0](t, q)` with `q := Polynomial.X`. -/
noncomputable def areaF00 (R : Type*) [Semiring R] (S : Finset ℤ) : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ w : GenDyckWalk S n 0 0, (Polynomial.X : Polynomial R) ^ w.area

/-- Unfolding formula for `areaF00`. -/
theorem areaF00_def (R : Type*) [Semiring R] (S : Finset ℤ) :
    areaF00 R S = PowerSeries.mk fun n ↦
      ∑ w : GenDyckWalk S n 0 0, (Polynomial.X : Polynomial R) ^ w.area := by rfl

@[simp] theorem coeff_areaF00 (R : Type*) [Semiring R] (S : Finset ℤ) (n : ℕ) :
    PowerSeries.coeff n (areaF00 R S) =
      ∑ w : GenDyckWalk S n 0 0, (Polynomial.X : Polynomial R) ^ w.area := by
  rw [areaF00_def, PowerSeries.coeff_mk]

/-- Integer-area `(0, 0)` generating function `g[0, 0](t, q)` for strict walks. -/
noncomputable def areaG00 (R : Type*) [Semiring R] (S : Finset ℤ) : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ w : StrictGenDyckWalk S n 0 0, (Polynomial.X : Polynomial R) ^ w.1.area

/-- Unfolding formula for `areaG00`. -/
theorem areaG00_def (R : Type*) [Semiring R] (S : Finset ℤ) :
    areaG00 R S = PowerSeries.mk fun n ↦
      ∑ w : StrictGenDyckWalk S n 0 0, (Polynomial.X : Polynomial R) ^ w.1.area := by rfl

@[simp] theorem coeff_areaG00 (R : Type*) [Semiring R] (S : Finset ℤ) (n : ℕ) :
    PowerSeries.coeff n (areaG00 R S) =
      ∑ w : StrictGenDyckWalk S n 0 0, (Polynomial.X : Polynomial R) ^ w.1.area := by
  rw [areaG00_def, PowerSeries.coeff_mk]

@[simp] theorem constantCoeff_areaF_zero_zero (R : Type*) [Semiring R] (S : Finset ℤ) :
    PowerSeries.constantCoeff (areaF R S 0 0) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_areaF, Fintype.sum_unique]; simp

@[simp] theorem constantCoeff_areaF_ne (R : Type*) [Semiring R] (S : Finset ℤ) {a b : ℕ}
    (h : a ≠ b) : PowerSeries.constantCoeff (areaF R S a b) = 0 := by
  have : IsEmpty (GenDyckWalk S 0 a b) := isEmptyZeroDistinct h
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_areaF, Fintype.sum_empty]

@[simp] theorem constantCoeff_areaG (R : Type*) [Semiring R] (S : Finset ℤ) (a b : ℕ) :
    PowerSeries.constantCoeff (areaG R S a b) = 0 := by
  have : IsEmpty (StrictGenDyckWalk S 0 a b) := isEmpty_strict_zero S a b
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_areaG]; split_ifs <;> simp

@[simp] theorem constantCoeff_areaF00 (R : Type*) [Semiring R] (S : Finset ℤ) :
    PowerSeries.constantCoeff (areaF00 R S) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_areaF00, Fintype.sum_unique]; simp

@[simp] theorem constantCoeff_areaG00 (R : Type*) [Semiring R] (S : Finset ℤ) :
    PowerSeries.constantCoeff (areaG00 R S) = 0 := by
  have : IsEmpty (StrictGenDyckWalk S 0 0 0) := isEmpty_strict_zero S 0 0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_areaG00, Fintype.sum_empty]

/-- Substituting `q ↦ u ^ 2` carries `areaF00 R S` to `areaF R S 0 0`. -/
theorem map_areaF00_eq_areaF (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    PowerSeries.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)) (areaF00 R S) =
      areaF R S 0 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, coeff_areaF00, coeff_areaF, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, ← pow_mul, w.two_mul_area]

/-- Substituting `q ↦ u ^ 2` carries `areaG00 R S` to `areaG R S 0 0`. -/
theorem map_areaG00_eq_areaG (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    PowerSeries.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)) (areaG00 R S) =
      areaG R S 0 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, coeff_areaG00, coeff_areaG, ite_eq_right_iff.mpr (by omega), map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, ← pow_mul, w.1.two_mul_area]

/-! ### The eight general functional equations (`main.tex` L442–526) -/

private theorem coeff_mul_eq_sum_fin {A : Type*} [Semiring A] (n : ℕ) (f g : A⟦X⟧) :
    PowerSeries.coeff n (f * g) =
      ∑ k : Fin (n + 1), PowerSeries.coeff k.1 f * PowerSeries.coeff (n - k.1) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g), ← Fin.sum_univ_eq_sum_range]

private theorem coeff_mul_eq_sum_fin_rev {A : Type*} [Semiring A] (n : ℕ) (f g : A⟦X⟧) :
    PowerSeries.coeff n (f * g) =
      ∑ k : Fin (n + 1), PowerSeries.coeff (n - k.1) f * PowerSeries.coeff k.1 g := by
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap
      (f := fun p : ℕ × ℕ ↦ PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff j f * PowerSeries.coeff i g), ← Fin.sum_univ_eq_sum_range]

private theorem sum_sigma_prod_pow {A : Type*} [CommSemiring A] (u : A) {n : ℕ}
    {α β : Fin (n + 1) → Type*} [∀ k, Fintype (α k)] [∀ k, Fintype (β k)]
    (f₁ : ∀ k, α k → ℕ) (f₂ : ∀ k, β k → ℕ) :
    (∑ p : Σ k : Fin (n + 1), α k × β k, u ^ (f₁ p.1 p.2.1 + f₂ p.1 p.2.2)) =
      ∑ k : Fin (n + 1), (∑ x : α k, u ^ f₁ k x) * (∑ y : β k, u ^ f₂ k y) := by
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, pow_add]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private theorem coeff_areaG_zero_mul_areaF (R : Type*) [CommSemiring R] (S : Finset ℤ)
    (a b n : ℕ) :
    PowerSeries.coeff n (areaG R S a 0 * areaF R S 0 b) =
      ∑ p : Σ k : Fin (n + 1), StrictGenDyckWalk S k a 0 × GenDyckWalk S (n - k) 0 b,
        (Polynomial.X : Polynomial R) ^ (p.2.1.1.twiceArea + p.2.2.twiceArea) := by
  rw [coeff_mul_eq_sum_fin, sum_sigma_prod_pow (Polynomial.X : Polynomial R)
    (fun k (w₁ : StrictGenDyckWalk S k a 0) ↦ w₁.1.twiceArea)
    (fun k (w₂ : GenDyckWalk S (n - k) 0 b) ↦ w₂.twiceArea)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [coeff_areaG, ite_eq_right_iff.mpr (by omega), coeff_areaF]

/-- Functional equation for `f[a, b](t)` when `0 < a` and `0 < b` (`main.tex` L444). -/
theorem areaF_eq_pos_pos (R : Type*) [CommSemiring R] (S : Finset ℤ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    areaF R S a b =
      areaG R S a 0 * areaF R S 0 b + (areaF R S (a - 1) (b - 1)).rescale (Polynomial.X ^ 2) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, coeff_areaF, coeff_areaG_zero_mul_areaF, PowerSeries.coeff_rescale, coeff_areaF]
  rw [Fintype.sum_equiv (decompPosPos S n a b ha hb) _ (Sum.elim
      (fun p : Σ k : Fin (n + 1), StrictGenDyckWalk S k a 0 × GenDyckWalk S (n - k) 0 b ↦
        (Polynomial.X : Polynomial R) ^ (p.2.1.1.twiceArea + p.2.2.twiceArea))
      (fun w' : GenDyckWalk S n (a - 1) (b - 1) ↦
        (Polynomial.X : Polynomial R) ^ (w'.twiceArea + 2 * n)))
    fun w ↦ by
      rcases h : decompPosPos S n a b ha hb w with ⟨k, w₁, w₂⟩ | w'
      · exact congrArg ((Polynomial.X : Polynomial R) ^ ·) (twiceArea_decompPosPos_inl h)
      · exact congrArg ((Polynomial.X : Polynomial R) ^ ·) (twiceArea_decompPosPos_inr h)]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← pow_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun w' _ ↦ by rw [← pow_add, add_comm]

/-- Functional equation for `f[a, 0](t)` when `0 < a` (`main.tex` L457). -/
theorem areaF_eq_pos_zero (R : Type*) [CommSemiring R] (S : Finset ℤ) {a : ℕ} (ha : 0 < a) :
    areaF R S a 0 = areaG R S a 0 * areaF R S 0 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_areaF, coeff_areaG_zero_mul_areaF]
  exact Fintype.sum_equiv (decompPosZero S n a ha) _ _
    fun w ↦ congrArg ((Polynomial.X : Polynomial R) ^ ·)
      (twiceArea_decompPosZero (rfl : decompPosZero S n a ha w = _))

/-- Functional equation for `f[0, b](t)` when `0 < b` (`main.tex` L465). -/
theorem areaF_eq_zero_pos (R : Type*) [CommSemiring R] (S : Finset ℤ) {b : ℕ} (hb : 0 < b) :
    areaF R S 0 b = areaF R S 0 0 * areaG R S 0 b := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_areaF, coeff_mul_eq_sum_fin_rev, Fintype.sum_equiv (decompZeroPos S n b hb) _
    (fun p ↦ (Polynomial.X : Polynomial R) ^ (p.2.1.twiceArea + p.2.2.1.twiceArea))
    fun w ↦ congrArg ((Polynomial.X : Polynomial R) ^ ·)
      (twiceArea_decompZeroPos (rfl : decompZeroPos S n b hb w = _))]
  rw [sum_sigma_prod_pow (Polynomial.X : Polynomial R)
    (fun k (w₁ : GenDyckWalk S (n - k) 0 0) ↦ w₁.twiceArea)
    (fun k (w₂ : StrictGenDyckWalk S k 0 b) ↦ w₂.1.twiceArea)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [coeff_areaF, coeff_areaG, ite_eq_right_iff.mpr (by omega)]

/-- Functional equation for `f[0, 0](t)` when `0 ∉ S` (`main.tex` L471). -/
theorem areaF_eq_zero_zero_not_mem (R : Type*) [CommSemiring R] (S : Finset ℤ)
    (h0 : (0 : ℤ) ∉ S) : areaF R S 0 0 = 1 + areaG R S 0 0 * areaF R S 0 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
      zero_add, coeff_areaF, coeff_areaG_zero_mul_areaF]
    exact Fintype.sum_equiv (decompZeroZeroSuccNotMem S h0 n) _ _
      fun w ↦ congrArg ((Polynomial.X : Polynomial R) ^ ·)
        (twiceArea_decompZeroZeroSuccNotMem (rfl : decompZeroZeroSuccNotMem S h0 n w = _))

/-- Functional equation for `f[0, 0](t)` when `0 ∈ S` (`main.tex` L478). -/
theorem areaF_eq_zero_zero_mem (R : Type*) [CommSemiring R] (S : Finset ℤ)
    (h0 : (0 : ℤ) ∈ S) :
    areaF R S 0 0 = 1 + PowerSeries.X * areaF R S 0 0 + areaG R S 0 0 * areaF R S 0 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [map_add, map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), zero_add,
      PowerSeries.coeff_succ_X_mul, coeff_areaF, coeff_areaF, coeff_areaG_zero_mul_areaF]
    rw [Fintype.sum_equiv (decompZeroZeroSuccMem S h0 n) _ (Sum.elim
        (fun w' : GenDyckWalk S n 0 0 ↦ (Polynomial.X : Polynomial R) ^ w'.twiceArea)
        (fun p : Σ k : Fin (n + 2), StrictGenDyckWalk S k 0 0 × GenDyckWalk S (n + 1 - k) 0 0 ↦
          (Polynomial.X : Polynomial R) ^ (p.2.1.1.twiceArea + p.2.2.twiceArea)))
      fun w ↦ by
        rcases h : decompZeroZeroSuccMem S h0 n w with w' | ⟨k, w₁, w₂⟩
        · exact congrArg ((Polynomial.X : Polynomial R) ^ ·) (twiceArea_decompZeroZeroSuccMem_inl h)
        · exact congrArg ((Polynomial.X : Polynomial R) ^ ·)
            (twiceArea_decompZeroZeroSuccMem_inr h)]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

private theorem coeff_C_pow_mul_rescale_areaF (R : Type*) [CommSemiring R] (S : Finset ℤ)
    (c a b n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C ((Polynomial.X : Polynomial R) ^ c) *
      (areaF R S a b).rescale (Polynomial.X ^ 2)) =
      ∑ w' : GenDyckWalk S n a b, (Polynomial.X : Polynomial R) ^ (c + w'.twiceArea + 2 * n) := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, coeff_areaF, ← pow_mul,
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w' _ ↦ by rw [← pow_add, ← pow_add]; congr 1; omega

/-- Functional equation for `g[0, b](t)` when `0 < b` (`main.tex` L504). -/
theorem areaG_eq_zero_pos (R : Type*) [CommSemiring R] (S : Finset ℤ) {b : ℕ} (hb : 0 < b) :
    areaG R S 0 b = PowerSeries.X * ∑ i ∈ posSteps S,
      PowerSeries.C ((Polynomial.X : Polynomial R) ^ i.toNat) *
        (areaF R S (i.toNat - 1) (b - 1)).rescale (Polynomial.X ^ 2) := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => have : IsEmpty (StrictGenDyckWalk S 0 0 b) := isEmpty_strict_zero S 0 b; simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_areaG, ite_eq_right_iff.mpr (by omega), map_sum]
    rw [Fintype.sum_equiv (strictDecompZeroPos S n b hb) _
      (fun p ↦ (Polynomial.X : Polynomial R) ^ (p.1.1.toNat + p.2.twiceArea + 2 * n))
      fun w ↦ congrArg ((Polynomial.X : Polynomial R) ^ ·)
        (twiceArea_strictDecompZeroPos (rfl : strictDecompZeroPos S n b hb w = _))]
    rw [Fintype.sum_sigma, Finset.sum_coe_sort (posSteps S) fun i ↦
      ∑ w' : GenDyckWalk S n (i.toNat - 1) (b - 1),
        (Polynomial.X : Polynomial R) ^ (i.toNat + w'.twiceArea + 2 * n)]
    simp_rw [coeff_C_pow_mul_rescale_areaF]

/-- Functional equation for `g[a, 0](t)` when `0 < a` (`main.tex` L513). -/
theorem areaG_eq_pos_zero (R : Type*) [CommSemiring R] (S : Finset ℤ) {a : ℕ} (ha : 0 < a) :
    areaG R S a 0 = PowerSeries.X * ∑ j ∈ negSteps S,
      PowerSeries.C ((Polynomial.X : Polynomial R) ^ (-j).toNat) *
        (areaF R S (a - 1) ((-j).toNat - 1)).rescale (Polynomial.X ^ 2) := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => have : IsEmpty (StrictGenDyckWalk S 0 a 0) := isEmpty_strict_zero S a 0; simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_areaG, ite_eq_right_iff.mpr (by omega), map_sum]
    rw [Fintype.sum_equiv (strictDecompPosZero S n a ha) _
      (fun p ↦ (Polynomial.X : Polynomial R) ^ ((-p.1.1).toNat + p.2.twiceArea + 2 * n))
      fun w ↦ congrArg ((Polynomial.X : Polynomial R) ^ ·)
        (twiceArea_strictDecompPosZero (rfl : strictDecompPosZero S n a ha w = _))]
    rw [Fintype.sum_sigma, Finset.sum_coe_sort (negSteps S) fun j ↦
      ∑ w' : GenDyckWalk S n (a - 1) ((-j).toNat - 1),
        (Polynomial.X : Polynomial R) ^ ((-j).toNat + w'.twiceArea + 2 * n)]
    simp_rw [coeff_C_pow_mul_rescale_areaF]

/-- Functional equation for `g[0, 0](t)` (`main.tex` L518). -/
theorem areaG_eq_zero_zero (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    areaG R S 0 0 = PowerSeries.X ^ 2 * ∑ i ∈ posSteps S, ∑ j ∈ negSteps S,
      PowerSeries.C ((Polynomial.X : Polynomial R) ^ (i.toNat + (-j).toNat)) *
        (areaF R S (i.toNat - 1) ((-j).toNat - 1)).rescale (Polynomial.X ^ 2) := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | _ | n
  · have : IsEmpty (StrictGenDyckWalk S 0 0 0) := isEmpty_strict_zero S 0 0
    simp [PowerSeries.coeff_X_pow_mul']
  · have : IsEmpty (StrictGenDyckWalk S 1 0 0) := isEmpty_strict_zero_zero_one S
    simp [PowerSeries.coeff_X_pow_mul']
  · rw [show n + 1 + 1 = n + 2 by omega, PowerSeries.coeff_X_pow_mul, coeff_areaG,
      ite_eq_right_iff.mpr (by omega), map_sum]
    rw [Fintype.sum_equiv (strictDecompZeroZero S n) _
      (fun p ↦ (Polynomial.X : Polynomial R) ^
        (p.1.1.toNat + (-p.2.1.1).toNat + p.2.2.twiceArea + 2 * n))
      fun w ↦ congrArg ((Polynomial.X : Polynomial R) ^ ·)
        (twiceArea_strictDecompZeroZero (rfl : strictDecompZeroZero S n w = _))]
    rw [Fintype.sum_sigma, Finset.sum_coe_sort (posSteps S) fun i ↦
      ∑ p : Σ j : ↥(negSteps S), GenDyckWalk S n (i.toNat - 1) ((-j.1).toNat - 1),
        (Polynomial.X : Polynomial R) ^ (i.toNat + (-p.1.1).toNat + p.2.twiceArea + 2 * n)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Fintype.sum_sigma, Finset.sum_coe_sort (negSteps S) fun j ↦
      ∑ w' : GenDyckWalk S n (i.toNat - 1) ((-j).toNat - 1),
        (Polynomial.X : Polynomial R) ^ (i.toNat + (-j).toNat + w'.twiceArea + 2 * n)]
    simp_rw [coeff_C_pow_mul_rescale_areaF]

/-! ### Classical Dyck and Motzkin functional equations in `q` (`main.tex` L201–221) -/

private theorem eval₂_X_sq_injective (R : Type*) [CommSemiring R] :
    Function.Injective
      (Polynomial.eval₂RingHom (Polynomial.C (R := R)) (Polynomial.X ^ 2)) := by
  intro p q hpq; ext k
  have hcoeff : ∀ (r : Polynomial R),
      (Polynomial.eval₂ (Polynomial.C (R := R)) (Polynomial.X ^ 2) r).coeff (2 * k) =
        r.coeff k := fun r ↦ by
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ ih₁ ih₂ => simp [Polynomial.eval₂_add, ih₁, ih₂]
    | monomial m a =>
      simp only [Polynomial.eval₂_monomial, Polynomial.coeff_C_mul, ← pow_mul,
        Polynomial.coeff_X_pow]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [Polynomial.coeff_monomial, Ne.symm hkm, show 2 * k ≠ 2 * m by omega]
  simpa only [Polynomial.coe_eval₂RingHom, hcoeff] using
    congrArg (fun f : Polynomial R ↦ f.coeff (2 * k)) hpq

private theorem areaG00_eq_of_steps_unit (R : Type*) [CommSemiring R] {S : Finset ℤ}
    (hp : posSteps S = {1}) (hn : negSteps S = {-1}) :
    areaG00 R S =
      PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 * (areaF00 R S).rescale Polynomial.X := by
  refine PowerSeries.map_injective _ (eval₂_X_sq_injective R) ?_
  have hG := areaG_eq_zero_zero R S
  rw [hp, hn] at hG
  rw [map_areaG00_eq_areaG, map_mul, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, ← PowerSeries.rescale_map]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_areaF00_eq_areaF]
  rw [hG]; simp [mul_assoc]; ring

/-- Classical Dyck coupled functional system in `(t, q)` (`main.tex` L201). -/
theorem dyck_areaF00_system (R : Type*) [CommSemiring R] :
    areaF00 R {1, -1} = 1 + areaG00 R {1, -1} * areaF00 R {1, -1} ∧
      areaG00 R {1, -1} =
        PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 *
          (areaF00 R {1, -1}).rescale Polynomial.X := by
  have hG := areaG00_eq_of_steps_unit R (S := {1, -1})
    (by ext x; simp only [mem_posSteps, mem_insert, mem_singleton]; omega)
    (by ext x; simp only [mem_negSteps, mem_insert, mem_singleton]; omega)
  refine ⟨PowerSeries.map_injective _ (eval₂_X_sq_injective R) ?_, hG⟩
  simpa only [map_add, map_one, map_mul, map_areaF00_eq_areaF, map_areaG00_eq_areaG] using
    areaF_eq_zero_zero_not_mem R {1, -1} (by simp)

/-- Pure functional equation `X(t) = 1 + q t ^ 2 X(t) X(q t)` for Dyck paths (`main.tex` L205). -/
theorem dyck_areaF00_eq (R : Type*) [CommSemiring R] :
    areaF00 R {1, -1} =
      1 + PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 * areaF00 R {1, -1} *
        (areaF00 R {1, -1}).rescale Polynomial.X := by
  obtain ⟨hF, hG⟩ := dyck_areaF00_system R
  (conv_lhs => rw [hF, hG]); ring

/-- Classical Motzkin coupled functional system in `(t, q)` (`main.tex` L216). -/
theorem motzkin_areaF00_system (R : Type*) [CommSemiring R] :
    areaF00 R {1, 0, -1} =
        1 + PowerSeries.X * areaF00 R {1, 0, -1} +
          areaG00 R {1, 0, -1} * areaF00 R {1, 0, -1} ∧
      areaG00 R {1, 0, -1} =
        PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 *
          (areaF00 R {1, 0, -1}).rescale Polynomial.X := by
  have hG := areaG00_eq_of_steps_unit R (S := {1, 0, -1})
    (by ext x; simp only [mem_posSteps, mem_insert, mem_singleton]; omega)
    (by ext x; simp only [mem_negSteps, mem_insert, mem_singleton]; omega)
  refine ⟨PowerSeries.map_injective _ (eval₂_X_sq_injective R) ?_, hG⟩
  simpa only [map_add, map_one, map_mul, PowerSeries.map_X, map_areaF00_eq_areaF,
    map_areaG00_eq_areaG] using areaF_eq_zero_zero_mem R {1, 0, -1} (by simp)

/-- Pure functional equation `X(t) = 1 + t X(t) + q t ^ 2 X(t) X(q t)` for Motzkin paths
(`main.tex` L220). -/
theorem motzkin_areaF00_eq (R : Type*) [CommSemiring R] :
    areaF00 R {1, 0, -1} =
      1 + PowerSeries.X * areaF00 R {1, 0, -1} +
        PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 * areaF00 R {1, 0, -1} *
          (areaF00 R {1, 0, -1}).rescale Polynomial.X := by
  obtain ⟨hF, hG⟩ := motzkin_areaF00_system R
  (conv_lhs => rw [hF, hG]); ring

/-! ### Non-algebraicity of the area-weighted Dyck generating function (`main.tex` L207) -/

private theorem card_filter_lt_fin (m r : ℕ) :
    (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < r).card = min r m := by
  rw [← Finset.card_range (min r m)]
  refine Finset.card_bij (fun i _ ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_range.mpr (lt_min (Finset.mem_filter.mp hi).2 i.isLt))
    (fun _ _ _ _ h ↦ Fin.ext h)
    fun a ha ↦ ⟨⟨a, (lt_min_iff.mp (Finset.mem_range.mp ha)).2⟩,
      by simp [(lt_min_iff.mp (Finset.mem_range.mp ha)).1], rfl⟩

private theorem sum_staircase_steps (n k : ℕ) (hk : k ≤ 2 * n) :
    (∑ i : Fin (2 * n), if (i : ℕ) < k then (if (i : ℕ) < n then (1 : ℤ) else -1) else 0) =
      (min k (2 * n - k) : ℤ) := by
  let f : ℕ → ℤ := fun j ↦ if j < k then (if j < n then (1 : ℤ) else -1) else 0
  have heq : (∑ i : Fin (2 * n), f i) = ∑ i : Fin (n + n), f i :=
    Fintype.sum_equiv (finCongr (two_mul n)) (fun i ↦ f i) (fun i ↦ f i) fun _ ↦ rfl
  change (∑ i : Fin (2 * n), f i) = _
  rw [heq, Fin.sum_univ_add]
  have hL : (∑ i : Fin n, f (Fin.castAdd n i)) = ((min k n : ℕ) : ℤ) := by
    have hs : ∀ i : Fin n, f (Fin.castAdd n i) = if (i : ℕ) < k then (1 : ℤ) else 0 :=
      fun i ↦ by simp [f, Fin.val_castAdd, i.isLt]
    simp_rw [hs, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_lt_fin]
  have hR : (∑ i : Fin n, f (Fin.natAdd n i)) = -(((min (k - n) n : ℕ) : ℤ)) := by
    have hs : ∀ i : Fin n, f (Fin.natAdd n i) = if (i : ℕ) < k - n then (-1 : ℤ) else 0 :=
      fun i ↦ by simp only [f, Fin.val_natAdd]; split_ifs <;> first | rfl | omega
    simp_rw [hs, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_neg_one,
      card_filter_lt_fin]
  rw [hL, hR]; rcases le_total k n with hkn | hnk <;> omega

/-- The staircase Dyck walk of length `2 * n` ascending `n` times and descending `n` times. -/
def staircaseDyckWalk (n : ℕ) : GenDyckWalk ({1, -1} : Finset ℤ) (2 * n) 0 0 where
  steps i := if (i : ℕ) < n then 1 else -1
  step_mem i := by split_ifs <;> simp
  height_nonneg k hk := by
    rw [Nat.cast_zero, zero_add, sum_staircase_steps n k hk]
    exact le_min (Int.natCast_nonneg k) (by omega)
  final_eq := by
    rw [Nat.cast_zero, zero_add]
    have hfull : (∑ i : Fin (2 * n), if (i : ℕ) < n then (1 : ℤ) else -1) =
        ∑ i : Fin (2 * n),
          if (i : ℕ) < 2 * n then (if (i : ℕ) < n then (1 : ℤ) else -1) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ (ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h).symm
    rw [hfull, sum_staircase_steps n (2 * n) le_rfl]; simp

@[simp] theorem vertexHeight_staircaseDyckWalk (n k : ℕ) :
    (staircaseDyckWalk n).vertexHeight k = min k (2 * n - k) := by
  by_cases hk : k ≤ 2 * n
  · rw [GenDyckWalk.vertexHeight_def, Nat.cast_zero, zero_add]
    change (∑ i : Fin (2 * n),
      if (i : ℕ) < k then (if (i : ℕ) < n then (1 : ℤ) else -1) else 0).toNat = _
    rw [sum_staircase_steps n k hk,
      show min (k : ℤ) (2 * (n : ℤ) - (k : ℤ)) = ((min k (2 * n - k) : ℕ) : ℤ) by omega,
      Int.toNat_natCast]
  · rw [(staircaseDyckWalk n).vertexHeight_eq_of_le (le_of_not_ge hk),
      show 2 * n - k = 0 by omega, _root_.min_zero]

private theorem two_mul_sum_Ico_add (n : ℕ) (hn : 1 ≤ n) :
    2 * (∑ k ∈ Finset.Ico 1 n, k) + n = n ^ 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Finset.sum_Ico_succ_top hm]; have := ih hm; linarith

private theorem sum_Ico_min_self_sub (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 (2 * n), min k (2 * n - k) = n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← Finset.sum_Ico_consecutive _ hn (by omega : n ≤ 2 * n)]
    have hL : ∑ k ∈ Finset.Ico 1 n, min k (2 * n - k) = ∑ k ∈ Finset.Ico 1 n, k :=
      Finset.sum_congr rfl fun k hk ↦ min_eq_left (by rw [Finset.mem_Ico] at hk; omega)
    have hR : ∑ k ∈ Finset.Ico n (2 * n), min k (2 * n - k) = ∑ j ∈ Finset.Ico 1 (n + 1), j :=
      Finset.sum_bij (fun k _ ↦ 2 * n - k) (fun k hk ↦ by rw [Finset.mem_Ico] at hk ⊢; omega)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
        (fun j hj ↦ ⟨2 * n - j, by rw [Finset.mem_Ico] at hj ⊢; omega,
          by rw [Finset.mem_Ico] at hj; omega⟩)
        fun k hk ↦ min_eq_right (by rw [Finset.mem_Ico] at hk; omega)
    rw [hL, hR, Finset.sum_Ico_succ_top hn]; have := two_mul_sum_Ico_add n hn; linarith

@[simp] theorem area_staircaseDyckWalk (n : ℕ) : (staircaseDyckWalk n).area = n ^ 2 := by
  rw [GenDyckWalk.area_eq_sum_intermediate]; simp_rw [vertexHeight_staircaseDyckWalk]
  exact sum_Ico_min_self_sub n

private theorem dyck_vertexHeight_le_left {n : ℕ}
    (w : GenDyckWalk ({1, -1} : Finset ℤ) (2 * n) 0 0) (k : ℕ) : w.vertexHeight k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := w.vertexHeight_succ k; split_ifs at hs with hk
    · have hm := w.step_mem ⟨k, hk⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
    · omega

private theorem dyck_vertexHeight_le_right {n : ℕ}
    (w : GenDyckWalk ({1, -1} : Finset ℤ) (2 * n) 0 0) :
    ∀ d k : ℕ, k ≤ 2 * n → 2 * n - k = d → w.vertexHeight k ≤ d := by
  intro d; induction d with
  | zero => intro k _ hd; rw [show k = 2 * n by omega]; simp
  | succ d ih =>
    intro k hk hd
    have hlt : k < 2 * n := by omega
    have hs := w.vertexHeight_succ k; split_ifs at hs
    have hm := w.step_mem ⟨k, hlt⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have := ih (k + 1) (by omega) (by omega); omega

/-- Every Dyck walk of length `2 * n` has area at most `n ^ 2`. -/
theorem area_dyck_le {n : ℕ} (w : GenDyckWalk ({1, -1} : Finset ℤ) (2 * n) 0 0) :
    w.area ≤ n ^ 2 := by
  rw [GenDyckWalk.area_eq_sum_intermediate, ← sum_Ico_min_self_sub n]
  exact Finset.sum_le_sum fun k hk ↦ le_min (dyck_vertexHeight_le_left w k)
    (dyck_vertexHeight_le_right w (2 * n - k) k (Finset.mem_Ico.mp hk).2.le rfl)

/-- The number of Dyck walks of length `2 * n` is at most `4 ^ n`. -/
theorem card_dyck_le (n : ℕ) :
    Fintype.card (GenDyckWalk ({1, -1} : Finset ℤ) (2 * n) 0 0) ≤ 4 ^ n := by
  have hinj : Function.Injective fun (w : GenDyckWalk ({1, -1} : Finset ℤ) (2 * n) 0 0)
      (i : Fin (2 * n)) ↦ decide (w.steps i = 1) := by
    intro w₁ w₂ heq; ext i
    have hi := congrFun heq i; have hm₁ := w₁.step_mem i; have hm₂ := w₂.step_mem i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
    rcases hm₁ with h1 | h1 <;> rcases hm₂ with h2 | h2 <;> simp_all
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul] at hle
  norm_num at hle; exact hle

private theorem abs_sum_range_eval_le (p : Polynomial ℚ) {k d n : ℕ} (hkd : k ≤ d)
    (hn : 1 ≤ n) :
    |∑ j ∈ Finset.range (k + 1), p.coeff j * (n : ℚ) ^ j| ≤
      (∑ j ∈ Finset.range (k + 1), |p.coeff j|) * (n : ℚ) ^ d := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun j hj ↦ ?_).trans (Finset.sum_mul _ _ _).symm.le
  rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℚ) ≤ n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hn)
    (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hkd)) (abs_nonneg _)

private theorem exists_abs_eval_nat_ge {p : Polynomial ℚ} (hp : p ≠ 0) :
    ∃ (c : ℚ) (N₀ : ℕ), 0 < c ∧ ∀ n : ℕ, N₀ ≤ n → c ≤ |p.eval (n : ℚ)| := by
  have ha : 0 < |p.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  cases hd : p.natDegree with
  | zero =>
    refine ⟨|p.leadingCoeff|, 0, ha, fun _ _ ↦ by
      rw [Polynomial.leadingCoeff, hd]
      conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval_C]⟩
  | succ m =>
    let S : ℚ := ∑ j ∈ Finset.range (m + 1), |p.coeff j|
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * S / |p.leadingCoeff|)
    refine ⟨|p.leadingCoeff| / 2, max 1 N₀, half_pos ha, fun n hn ↦ ?_⟩
    have hn1_nat : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
    have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn1_nat
    have hnN : (N₀ : ℚ) ≤ n := by exact_mod_cast le_trans (le_max_right 1 N₀) hn
    have h2S : 2 * S ≤ |p.leadingCoeff| * (n : ℚ) := by
      have := (div_lt_iff₀ ha).mp (lt_of_lt_of_le hN₀ hnN); linarith
    have heval : p.eval (n : ℚ) = p.leadingCoeff * (n : ℚ) ^ (m + 1) +
        ∑ j ∈ Finset.range (m + 1), p.coeff j * (n : ℚ) ^ j := by
      rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_succ, add_comm,
        Polynomial.leadingCoeff, hd]
    have hrem := abs_sum_range_eval_le p (k := m) (d := m) le_rfl hn1_nat
    have hlead : |p.leadingCoeff * (n : ℚ) ^ (m + 1)| =
        |p.leadingCoeff| * (n : ℚ) * (n : ℚ) ^ m := by
      rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℚ) ≤ n), pow_succ']; ring
    have htri : |p.leadingCoeff * (n : ℚ) ^ (m + 1)| -
        |∑ j ∈ Finset.range (m + 1), p.coeff j * (n : ℚ) ^ j| ≤ |p.eval (n : ℚ)| := by
      rw [heval]; simpa only [sub_neg_eq_add, abs_neg] using
        abs_sub_abs_le_abs_sub (p.leadingCoeff * (n : ℚ) ^ (m + 1))
          (-(∑ j ∈ Finset.range (m + 1), p.coeff j * (n : ℚ) ^ j))
    have h1 : |p.leadingCoeff| / 2 ≤ |p.leadingCoeff| * (n : ℚ) - S := by
      have : |p.leadingCoeff| ≤ |p.leadingCoeff| * (n : ℚ) := le_mul_of_one_le_right ha.le hn1
      linarith
    have h2 : |p.leadingCoeff| / 2 * (n : ℚ) ^ m ≤ (|p.leadingCoeff| * (n : ℚ) - S) * (n : ℚ) ^ m :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : |p.leadingCoeff| / 2 ≤ |p.leadingCoeff| / 2 * (n : ℚ) ^ m :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn1)
    linarith

private theorem exists_pow_two_gt_linear (K : ℕ) :
    ∃ t : ℕ, K < t ∧ K * t + K < 2 ^ t := by
  refine ⟨2 * (2 * K + 3), by omega, ?_⟩
  set m : ℕ := 2 * K + 3
  have hsq : m * m < 2 ^ (2 * m) := by
    rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' Nat.lt_two_pow_self Nat.lt_two_pow_self
  exact lt_trans (by have : m = 2 * K + 3 := rfl; nlinarith) hsq

private theorem coeff_eval_dyck_nonneg (c m : ℕ) :
    0 ≤ PowerSeries.coeff m ((areaF00 ℚ {1, -1}).map (Polynomial.evalRingHom (c : ℚ))) := by
  rw [PowerSeries.coeff_map, coeff_areaF00, map_sum]
  exact Finset.sum_nonneg fun w _ ↦ by
    rw [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X]; positivity

private theorem coeff_eval_dyck_odd (c k : ℕ) :
    PowerSeries.coeff (2 * k + 1)
      ((areaF00 ℚ {1, -1}).map (Polynomial.evalRingHom (c : ℚ))) = 0 := by
  have : IsEmpty (GenDyckWalk ({1, -1} : Finset ℤ) (2 * k + 1) 0 0) := isEmpty_dyck_odd k
  rw [PowerSeries.coeff_map, coeff_areaF00, Fintype.sum_empty, map_zero]

private theorem coeff_eval_dyck_even_lower (c n : ℕ) :
    (c : ℚ) ^ (n ^ 2) ≤ PowerSeries.coeff (2 * n)
      ((areaF00 ℚ {1, -1}).map (Polynomial.evalRingHom (c : ℚ))) := by
  rw [PowerSeries.coeff_map, coeff_areaF00, map_sum]
  have hterm : (c : ℚ) ^ (n ^ 2) = (Polynomial.evalRingHom (c : ℚ))
      ((Polynomial.X : Polynomial ℚ) ^ (staircaseDyckWalk n).area) := by
    rw [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, area_staircaseDyckWalk]
  rw [hterm]
  exact Finset.single_le_sum (f := fun w : GenDyckWalk ({1, -1} : Finset ℤ) (2 * n) 0 0 ↦
      (Polynomial.evalRingHom (c : ℚ)) ((Polynomial.X : Polynomial ℚ) ^ w.area))
    (fun w _ ↦ by rw [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X]; positivity)
    (Finset.mem_univ (staircaseDyckWalk n))

private theorem coeff_eval_dyck_even_upper {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    PowerSeries.coeff (2 * n) ((areaF00 ℚ {1, -1}).map (Polynomial.evalRingHom (c : ℚ))) ≤
      (4 : ℚ) ^ n * (c : ℚ) ^ (n ^ 2) := by
  rw [PowerSeries.coeff_map, coeff_areaF00, map_sum]
  have hsum : ∑ w : GenDyckWalk ({1, -1} : Finset ℤ) (2 * n) 0 0,
      (Polynomial.evalRingHom (c : ℚ)) ((Polynomial.X : Polynomial ℚ) ^ w.area) ≤
      ∑ _w : GenDyckWalk ({1, -1} : Finset ℤ) (2 * n) 0 0, (c : ℚ) ^ (n ^ 2) :=
    Finset.sum_le_sum fun w _ ↦ by
      rw [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X]
      exact pow_le_pow_right₀ (by exact_mod_cast hc) (area_dyck_le w)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_dyck_le n) (by positivity))

private theorem coeff_eval_dyck_lt_bound {c : ℕ} (hc : 1 ≤ c) {n k : ℕ} (hn : 1 ≤ n)
    (hk : k < 2 * n) :
    PowerSeries.coeff k ((areaF00 ℚ {1, -1}).map (Polynomial.evalRingHom (c : ℚ))) ≤
      (4 : ℚ) ^ n * (c : ℚ) ^ ((n - 1) ^ 2) := by
  rcases Nat.even_or_odd k with ⟨l, hl⟩ | ⟨l, hl⟩
  · subst hl; rw [show l + l = 2 * l by omega]
    exact (coeff_eval_dyck_even_upper hc l).trans <|
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        (pow_le_pow_right₀ (by exact_mod_cast hc) (Nat.pow_le_pow_left (by omega) 2))
        (by positivity) (by positivity)
  · subst hl; rw [coeff_eval_dyck_odd c l]; positivity

/-- Evaluating `q = c` for any integer `c ≥ 4` in the area-weighted Dyck series produces a
non-D-finite power series over `ℚ`. -/
theorem not_isDFinite_eval_dyck_areaF00 {c : ℕ} (hc : 4 ≤ c) :
    ¬ PowerSeries.IsDFinite ℚ
      ((areaF00 ℚ {1, -1}).map (Polynomial.evalRingHom (c : ℚ))) := by
  intro hf
  set Fc := (areaF00 ℚ {1, -1}).map (Polynomial.evalRingHom (c : ℚ))
  obtain ⟨r, q, hqr, hrec⟩ := PowerSeries.isDFinite_iff_pRecursive.mp hf
  obtain ⟨c₀, N₀, hc₀_pos, hlow⟩ := exists_abs_eval_nat_ge hqr
  let D : ℕ := Finset.univ.sup fun i : Fin r ↦ (q i.castSucc).natDegree
  let M : ℚ := ∑ i : Fin r, ∑ j ∈ Finset.range ((q i.castSucc).natDegree + 1),
    |(q i.castSucc).coeff j|
  let M' : ℚ := M * (2 : ℚ) ^ D
  obtain ⟨B, hB⟩ := exists_nat_ge (M' / c₀)
  let K : ℕ := max (max (max D B) N₀) (r + 2)
  obtain ⟨t, hKt, ht_lt⟩ := exists_pow_two_gt_linear K
  let n : ℕ := 2 ^ t
  have hK_le_n : K ≤ n := le_trans hKt.le Nat.lt_two_pow_self.le
  have hr2_le : r + 2 ≤ n := le_trans (le_max_right _ _) hK_le_n
  have hN₀_n : N₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK_le_n
  have hn_pos : 1 ≤ n := by omega
  let m : ℕ := 2 * n - r
  have hm_le : m ≤ 2 * n := by omega
  have hm_pos : 1 ≤ m := by omega
  have hN₀_le : N₀ ≤ m := by omega
  have hrel := hrec m
  rw [Fin.sum_univ_castSucc] at hrel
  simp only [smul_eq_mul, Fin.val_last, Fin.val_castSucc, show m + r = 2 * n by omega] at hrel
  have h1 : |(q (Fin.last r)).eval (m : ℚ)| * PowerSeries.coeff (2 * n) Fc ≤
      ∑ i : Fin r, |(q i.castSucc).eval (m : ℚ)| * PowerSeries.coeff (m + (i : ℕ)) Fc := by
    have habs := congrArg abs (eq_neg_of_add_eq_zero_right hrel)
    rw [abs_mul, abs_of_nonneg (coeff_eval_dyck_nonneg c (2 * n)), abs_neg] at habs
    rw [habs]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (coeff_eval_dyck_nonneg c (m + i.1))]
  let A : ℚ := (4 : ℚ) ^ n * (c : ℚ) ^ ((n - 1) ^ 2)
  have hA_pos : 0 < A := by
    have : (0 : ℚ) < c := by exact_mod_cast (by omega : 0 < c)
    positivity
  have hA_low : A * (4 : ℚ) ^ (n - 1) ≤ PowerSeries.coeff (2 * n) Fc := by
    have h4_eq : A * (4 : ℚ) ^ (n - 1) = (4 : ℚ) ^ (2 * n - 1) * (c : ℚ) ^ ((n - 1) ^ 2) := by
      dsimp only [A]; rw [mul_right_comm, ← pow_add, show n + (n - 1) = 2 * n - 1 by omega]
    have hc_eq : (c : ℚ) ^ (2 * n - 1) * (c : ℚ) ^ ((n - 1) ^ 2) = (c : ℚ) ^ (n ^ 2) := by
      have h2n : 1 ≤ 2 * n := by omega
      rw [← pow_add, show 2 * n - 1 + (n - 1) ^ 2 = n ^ 2 by zify [hn_pos, h2n]; ring]
    rw [h4_eq]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hc) _) (by positivity)).trans
      (hc_eq ▸ coeff_eval_dyck_even_lower c n)
  have hA_up : ∑ i : Fin r, |(q i.castSucc).eval (m : ℚ)| * PowerSeries.coeff (m + (i : ℕ)) Fc ≤
      (∑ i : Fin r, |(q i.castSucc).eval (m : ℚ)|) * A := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (coeff_eval_dyck_lt_bound (by omega) hn_pos (by have := i.isLt; omega)) (abs_nonneg _)
  have hcancel : |(q (Fin.last r)).eval (m : ℚ)| * (4 : ℚ) ^ (n - 1) ≤
      ∑ i : Fin r, |(q i.castSucc).eval (m : ℚ)| :=
    le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hA_low (abs_nonneg _)).trans
      (h1.trans hA_up) |>.trans_eq' (by ring)) hA_pos
  have h2_le_4 : (2 : ℚ) ^ n ≤ (4 : ℚ) ^ (n - 1) := by
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hlow_n : c₀ * (2 : ℚ) ^ n ≤ |(q (Fin.last r)).eval (m : ℚ)| * (4 : ℚ) ^ (n - 1) :=
    le_trans (mul_le_mul_of_nonneg_right (hlow m hN₀_le) (by positivity))
      (mul_le_mul_of_nonneg_left h2_le_4 (abs_nonneg _))
  have hupper : ∑ i : Fin r, |(q i.castSucc).eval (m : ℚ)| ≤ M' * (n : ℚ) ^ D := by
    have hm_bound : ∑ i : Fin r, |(q i.castSucc).eval (m : ℚ)| ≤ M * (m : ℚ) ^ D :=
      (Finset.sum_le_sum fun i _ ↦ by
        rw [Polynomial.eval_eq_sum_range]
        exact abs_sum_range_eval_le (q i.castSucc)
          (Finset.le_sup (f := fun i : Fin r ↦ (q i.castSucc).natDegree) (Finset.mem_univ i))
          hm_pos).trans (Finset.sum_mul _ _ _).symm.le
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hmD : (m : ℚ) ^ D ≤ (2 * n : ℚ) ^ D :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm_le) D
    exact hm_bound.trans ((mul_le_mul_of_nonneg_left hmD hM_nn).trans_eq
      (by dsimp only [M']; rw [mul_pow]; ring))
  have hM'_le : M' ≤ c₀ * (2 : ℚ) ^ B :=
    le_trans (by rwa [div_le_iff₀ hc₀_pos, mul_comm] at hB)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_two_pow_self.le) hc₀_pos.le)
  have hDB_le : max D B ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hexp_lt : D * t + B < n :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right t (le_trans (le_max_left D B) hDB_le))
      (le_trans (le_max_right D B) hDB_le)) ht_lt
  have hpow_strict : (2 : ℚ) ^ B * (n : ℚ) ^ D < (2 : ℚ) ^ n := by
    rw [show (n : ℚ) = (2 : ℚ) ^ t by exact_mod_cast rfl, ← pow_mul, ← pow_add,
      add_comm B (t * D), mul_comm t D]
    exact pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) hexp_lt
  have hcontra : M' * (n : ℚ) ^ D < c₀ * (2 : ℚ) ^ n :=
    calc M' * (n : ℚ) ^ D ≤ c₀ * (2 : ℚ) ^ B * (n : ℚ) ^ D :=
          mul_le_mul_of_nonneg_right hM'_le (by positivity)
      _ < c₀ * (2 : ℚ) ^ n := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hpow_strict hc₀_pos
  linarith

private theorem exists_nat_ge_four_eval_ne_zero {p : Polynomial ℚ} (hp : p ≠ 0) :
    ∃ c : ℕ, 4 ≤ c ∧ p.eval (c : ℚ) ≠ 0 := by
  by_contra h; push Not at h
  have hsub : Finset.image (Nat.cast : ℕ → ℚ) (Finset.Icc 4 (4 + p.natDegree)) ⊆
      p.roots.toFinset := fun x hx ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    exact h c (Finset.mem_Icc.mp hc).1
  have hcard1 : (Finset.image (Nat.cast : ℕ → ℚ) (Finset.Icc 4 (4 + p.natDegree))).card =
      p.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
  have := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p))
  omega

private theorem map_ringHom_aeval {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (F : A⟦X⟧) (P : Polynomial (Polynomial A)) :
    Polynomial.aeval (F.map f) (P.map (Polynomial.mapRingHom f)) =
      (Polynomial.aeval F P).map f := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
  congr 1; refine RingHom.ext fun g ↦ PowerSeries.ext fun n ↦ ?_
  simp [PowerSeries.algebraMap_apply']

/-- The area-weighted Dyck generating function `areaF00 ℚ {1, -1}` is not algebraic over
`(Polynomial ℚ)[X]` (`main.tex` L207). -/
theorem not_isAlgebraic_dyck_areaF00 :
    ¬ IsAlgebraic (Polynomial (Polynomial ℚ)) (areaF00 ℚ {1, -1}) := by
  rintro ⟨P, hP_ne, hP_eval⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, P.coeff j ≠ 0 := by
    by_contra h; push Not at h; exact hP_ne (by ext j; simp [h j])
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (P.coeff j).coeff i ≠ 0 := by
    by_contra h; push Not at h; exact hj (by ext i; simp [h i])
  obtain ⟨c, hc4, hc_eval⟩ := exists_nat_ge_four_eval_ne_zero hi
  let ev : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom (c : ℚ)
  let Pc : Polynomial (Polynomial ℚ) := P.map (Polynomial.mapRingHom ev)
  have hPc_ne : Pc ≠ 0 := fun h0 ↦ hc_eval <| by
    simpa [Pc, ev] using congrArg (fun Q : Polynomial (Polynomial ℚ) ↦ (Q.coeff j).coeff i) h0
  have hPc_eval : Polynomial.aeval ((areaF00 ℚ {1, -1}).map ev) Pc = 0 := by
    dsimp only [Pc]; rw [map_ringHom_aeval, hP_eval, map_zero]
  exact not_isDFinite_eval_dyck_areaF00 hc4
    (PowerSeries.isDFinite_of_isAlgebraic ⟨Pc, hPc_ne, hPc_eval⟩)

/-- The area-weighted Dyck generating function is also not algebraic over `(RatFunc ℚ)[X]`
(`main.tex` L207). -/
theorem not_isAlgebraic_map_ratFunc_dyck_areaF00 :
    ¬ IsAlgebraic (Polynomial (RatFunc ℚ))
      ((areaF00 ℚ {1, -1}).map (algebraMap (Polynomial ℚ) (RatFunc ℚ))) := by
  classical
  rintro ⟨Q, hQ_ne, hQ_eval⟩
  let ι : Polynomial ℚ →+* RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
  let s : Finset (RatFunc ℚ) :=
    Q.support.biUnion fun j ↦ (Q.coeff j).support.image (Q.coeff j).coeff
  let D : Polynomial ℚ := ∏ r ∈ s, r.denom
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ RatFunc.denom_ne_zero r
  let numOf : RatFunc ℚ → Polynomial ℚ := fun r ↦ (∏ r' ∈ s.erase r, r'.denom) * r.num
  have hnumOf : ∀ r ∈ s, ι D * r = ι (numOf r) := fun r hr ↦ by
    have hDr : D = (∏ r' ∈ s.erase r, r'.denom) * r.denom := by
      rw [mul_comm, Finset.mul_prod_erase s (fun r' ↦ r'.denom) hr]
    have hden : ι r.denom ≠ 0 := (hι_inj.ne_iff' (map_zero ι)).mpr (RatFunc.denom_ne_zero r)
    rw [hDr, map_mul, mul_assoc]; dsimp only [numOf]; rw [map_mul]; congr 1
    calc ι r.denom * r = ι r.denom * (ι r.num / ι r.denom) := by rw [RatFunc.num_div_denom]
      _ = ι r.num := mul_div_cancel₀ _ hden
  let P : Polynomial (Polynomial (Polynomial ℚ)) := ∑ j ∈ Q.support,
    Polynomial.monomial j (∑ i ∈ (Q.coeff j).support,
      Polynomial.monomial i (numOf ((Q.coeff j).coeff i)))
  have hP_map : P.map (Polynomial.mapRingHom ι) = Polynomial.C (Polynomial.C (ι D)) * Q := by
    ext j i
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ∈ Q.support
    · rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj']) (fun h ↦ absurd hj h)]
      simp only [Finsupp.single_eq_same, Polynomial.coeff_monomial, Polynomial.finsetSum_coeff]
      by_cases hi : i ∈ (Q.coeff j).support
      · rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi']) (fun h ↦ absurd hi h)]
        simp only [Finsupp.single_eq_same]
        exact (hnumOf _ (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image_of_mem _ hi⟩)).symm
      · rw [Finset.sum_eq_zero fun i' hi' ↦ by simp [show i' ≠ i from fun h ↦ hi (h ▸ hi')],
          Polynomial.notMem_support_iff.mp hi, mul_zero, map_zero]
    · rw [Finset.sum_eq_zero fun j' hj' ↦ by simp [show j' ≠ j from fun h ↦ hj (h ▸ hj')],
        Polynomial.notMem_support_iff.mp hj, Polynomial.coeff_zero, mul_zero, map_zero]
  have hP_ne : P ≠ 0 := fun h0 ↦
    absurd (mul_eq_zero.mp (by rw [← hP_map, h0, Polynomial.map_zero]))
      (not_or.mpr ⟨Polynomial.C_ne_zero.mpr (Polynomial.C_ne_zero.mpr
        ((hι_inj.ne_iff' (map_zero ι)).mpr hD_ne)), hQ_ne⟩)
  have hP_eval : Polynomial.aeval (areaF00 ℚ {1, -1}) P = 0 :=
    PowerSeries.map_injective ι hι_inj <| by
      rw [map_zero, ← map_ringHom_aeval, hP_map, map_mul, hQ_eval, mul_zero]
  exact not_isAlgebraic_dyck_areaF00 ⟨P, hP_ne, hP_eval⟩

/-! ### Explicit `S = {2, 1, 0, -1, -2}` seven-equation system (`main.tex` L539–555) -/

/-- The seven-equation functional system for `S = {2, 1, 0, -1, -2}` (`main.tex` L539–555),
with `u = Polynomial.X` (`u^2 = q`, `u^3 = q^{3/2}`, `u^4 = q^2`). -/
theorem area_system_21012 (R : Type*) [CommSemiring R] :
    let S : Finset ℤ := {2, 1, 0, -1, -2}
    let u : Polynomial R := Polynomial.X
    let f00 := areaF R S 0 0; let f01 := areaF R S 0 1
    let f10 := areaF R S 1 0; let f11 := areaF R S 1 1
    let g00 := areaG R S 0 0; let g01 := areaG R S 0 1; let g10 := areaG R S 1 0
    let q := u ^ 2
    f01 = f00 * g01 ∧ f10 = g10 * f00 ∧ f11 = f01 * g10 + f00.rescale q ∧
      g01 = PowerSeries.X * PowerSeries.C u * f00.rescale q +
        PowerSeries.X * PowerSeries.C (u ^ 2) * f10.rescale q ∧
      g10 = PowerSeries.X * PowerSeries.C (u ^ 2) * f01.rescale q +
        PowerSeries.X * PowerSeries.C u * f00.rescale q ∧
      f00 = 1 + PowerSeries.X * f00 + f00 * g00 ∧
      g00 = PowerSeries.X ^ 2 * PowerSeries.C (u ^ 3) * f01.rescale q +
        PowerSeries.X ^ 2 * PowerSeries.C (u ^ 2) * f00.rescale q +
        PowerSeries.X ^ 2 * PowerSeries.C (u ^ 4) * f11.rescale q +
        PowerSeries.X ^ 2 * PowerSeries.C (u ^ 3) * f10.rescale q := by
  intro S u f00 f01 f10 f11 g00 g01 g10 q
  have hpos : posSteps S = {2, 1} := by ext x; simp [S]; omega
  have hneg : negSteps S = {-1, -2} := by ext x; simp [S]; omega
  refine ⟨areaF_eq_zero_pos R S (by omega), areaF_eq_pos_zero R S (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · have h := areaF_eq_pos_pos R S (by omega : 0 < 1) (by omega : 0 < 1)
    dsimp only [f11, g10, f01, f00, q, u]; rw [h, mul_comm g10 f01]
  · have h := areaG_eq_zero_pos R S (by omega : 0 < 1)
    rw [hpos, Finset.sum_pair (by decide : (2 : ℤ) ≠ 1)] at h
    dsimp only [g01, f00, f10, q, u]; rw [h]; norm_num; ring
  · have h := areaG_eq_pos_zero R S (by omega : 0 < 1)
    rw [hneg, Finset.sum_pair (by decide : (-1 : ℤ) ≠ -2)] at h
    dsimp only [g10, f01, f00, q, u]; rw [h]; norm_num; ring
  · have h := areaF_eq_zero_zero_mem R S (by simp [S])
    dsimp only [f00, g00]; (conv_lhs => rw [h]); ring
  · have h := areaG_eq_zero_zero R S
    rw [hpos, hneg, Finset.sum_pair (by decide : (2 : ℤ) ≠ 1)] at h
    simp_rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ -2)] at h
    dsimp only [g00, f01, f00, f11, f10, q, u]; rw [h]; norm_num; ring

end Papers.arxiv_2305_09030
