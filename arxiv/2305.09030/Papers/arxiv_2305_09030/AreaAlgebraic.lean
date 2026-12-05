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
public import Papers.arxiv_2305_09030.AreaFunctional
public import Papers.arxiv_2305_09030.EliminationExamples
public import Papers.arxiv_2305_09030.StraightEnumeration

import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Equations for Sum-of-Areas Generating Functions

First-order Taylor extraction (`q = 1 + ε` via `DualNumber`) from the `(t, q)` functional
equations yields pure algebraic equations, closed-form coefficient formulas, initial terms,
algebraicity, D-finiteness, and P-recursiveness for sum-of-areas generating functions:

1. **Classical Dyck paths (`S = {1, -1}`)**: the strict linear equation
   `(4 t² - 1) G + t² = 0`, the Shapiro–Rogers–Woan formula `4^(n - 1)` for `n ≥ 1`, the quadratic
   equation `t² - (4 t² - 1)(2 t² - 1) F + t² (4 t² - 1)² F² = 0`, and initial values matching
   OEIS A008549.
2. **Motzkin paths (`S = {1, 0, -1}`)**: the strict linear equation `(3 t² + 2 t - 1) G + t² = 0`,
   the OEIS A015518 recurrence and closed form `4 c(n) = 3^(n - 1) - (-1)^(n - 1)`, and the
   quadratic equation for `sumAreaF`.
3. **Step set `S = {2, 1, 0, -1, -2}`**: `q = (1 + ε/2)² = 1 + ε` extraction feeds
   `EliminationExamples.elim_21012_sumArea` to prove `sumAreaPoly21012 X (sumAreaF ℚ S) = 0`, and
   exact truncated arithmetic proves all 30 initial terms match `sumArea21012Init`.
4. **Algebraicity and D-finiteness**: explicit bivariate polynomials certify `IsAlgebraic`,
   `PowerSeries.IsDFinite`, and P-recursiveness over `ℚ`.

## Main declarations

- `Papers.«arxiv-2305.09030».sumAreaF`, `Papers.«arxiv-2305.09030».sumAreaG`
- `Papers.«arxiv-2305.09030».sumAreaF_dyck_eq_mul_sumAreaG`,
  `Papers.«arxiv-2305.09030».strict_dyck_sumAreaG_eq`,
  `Papers.«arxiv-2305.09030».shapiro_rogers_woan`,
  `Papers.«arxiv-2305.09030».dyck_sumAreaF_eq`
- `Papers.«arxiv-2305.09030».sumAreaF_motzkin_eq_mul_sumAreaG`,
  `Papers.«arxiv-2305.09030».strict_motzkin_sumAreaG_eq`,
  `Papers.«arxiv-2305.09030».strict_motzkin_sumArea_closed_form`,
  `Papers.«arxiv-2305.09030».motzkin_sumAreaF_eq`
- `Papers.«arxiv-2305.09030».sumAreaPoly21012_sumAreaF_21012`,
  `Papers.«arxiv-2305.09030».sumArea21012Init`,
  `Papers.«arxiv-2305.09030».coeff_sumAreaF_21012_eq`
- `Papers.«arxiv-2305.09030».isAlgebraic_sumAreaF_dyck`,
  `Papers.«arxiv-2305.09030».isDFinite_sumAreaF_dyck`,
  `Papers.«arxiv-2305.09030».isAlgebraic_sumAreaF_motzkin`,
  `Papers.«arxiv-2305.09030».isDFinite_sumAreaF_motzkin`,
  `Papers.«arxiv-2305.09030».isAlgebraic_sumAreaF_21012`,
  `Papers.«arxiv-2305.09030».isDFinite_sumAreaF_21012`

## Source correspondence

Formalizes `main.tex` (`arXiv:2305.09030`, lines 585–686).
-/

public section

namespace Papers.arxiv_2305_09030

open Finset
open scoped DualNumber Polynomial PowerSeries

/-! ### Sum-of-areas generating functions -/

/-- Sum-of-areas generating function `∑ n, (∑ w : GenDyckWalk S n 0 0, w.area) * X ^ n`. -/
noncomputable def sumAreaF (R : Type*) [Semiring R] (S : Finset ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ w : GenDyckWalk S n 0 0, (w.area : R)

/-- Unfolding formula for `sumAreaF`. -/
theorem sumAreaF_def (R : Type*) [Semiring R] (S : Finset ℤ) :
    sumAreaF R S = PowerSeries.mk fun n ↦ ∑ w : GenDyckWalk S n 0 0, (w.area : R) := by
  rfl

@[simp] theorem coeff_sumAreaF (R : Type*) [Semiring R] (S : Finset ℤ) (n : ℕ) :
    PowerSeries.coeff n (sumAreaF R S) = ∑ w : GenDyckWalk S n 0 0, (w.area : R) := by
  rw [sumAreaF_def, PowerSeries.coeff_mk]

@[simp] theorem constantCoeff_sumAreaF (R : Type*) [Semiring R] (S : Finset ℤ) :
    PowerSeries.constantCoeff (sumAreaF R S) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_sumAreaF, Fintype.sum_unique]
  simp

@[simp] theorem sumAreaF_map {R T : Type*} [Semiring R] [Semiring T] (φ : R →+* T)
    (S : Finset ℤ) : (sumAreaF R S).map φ = sumAreaF T S := by
  ext n; simp

/-- Strict sum-of-areas generating function for walks touching `y = 0` only at endpoints. -/
noncomputable def sumAreaG (R : Type*) [Semiring R] (S : Finset ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ w : StrictGenDyckWalk S n 0 0, (w.1.area : R)

/-- Unfolding formula for `sumAreaG`. -/
theorem sumAreaG_def (R : Type*) [Semiring R] (S : Finset ℤ) :
    sumAreaG R S = PowerSeries.mk fun n ↦ ∑ w : StrictGenDyckWalk S n 0 0, (w.1.area : R) := by
  rfl

@[simp] theorem coeff_sumAreaG (R : Type*) [Semiring R] (S : Finset ℤ) (n : ℕ) :
    PowerSeries.coeff n (sumAreaG R S) =
      ∑ w : StrictGenDyckWalk S n 0 0, (w.1.area : R) := by
  rw [sumAreaG_def, PowerSeries.coeff_mk]

@[simp] theorem constantCoeff_sumAreaG (R : Type*) [Semiring R] (S : Finset ℤ) :
    PowerSeries.constantCoeff (sumAreaG R S) = 0 := by
  have : IsEmpty (StrictGenDyckWalk S 0 0 0) := isEmpty_strict_zero S 0 0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_sumAreaG, Fintype.sum_empty]

@[simp] theorem sumAreaG_map {R T : Type*} [Semiring R] [Semiring T] (φ : R →+* T)
    (S : Finset ℤ) : (sumAreaG R S).map φ = sumAreaG T S := by
  ext n; simp

/-! ### Dual-number component extraction helpers -/

private def dualFstHom {R : Type*} [Semiring R] : R[ε] →+* R where
  toFun := TrivSqZeroExt.fst
  map_one' := TrivSqZeroExt.fst_one
  map_mul' := TrivSqZeroExt.fst_mul
  map_zero' := TrivSqZeroExt.fst_zero
  map_add' := TrivSqZeroExt.fst_add

private noncomputable def fstSeries {R : Type*} [Semiring R] (f : R[ε]⟦X⟧) : R⟦X⟧ :=
  f.map dualFstHom

private theorem coeff_fstSeries {R : Type*} [Semiring R] (f : R[ε]⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (fstSeries f) = (PowerSeries.coeff n f).fst := by
  rw [fstSeries, PowerSeries.coeff_map]; rfl

private theorem fstSeries_add {R : Type*} [Semiring R] (f g : R[ε]⟦X⟧) :
    fstSeries (f + g) = fstSeries f + fstSeries g := by
  dsimp only [fstSeries]; rw [map_add]

private theorem fstSeries_mul {R : Type*} [Semiring R] (f g : R[ε]⟦X⟧) :
    fstSeries (f * g) = fstSeries f * fstSeries g := by
  dsimp only [fstSeries]; rw [map_mul]

private theorem fstSeries_pow {R : Type*} [Semiring R] (f : R[ε]⟦X⟧) (k : ℕ) :
    fstSeries (f ^ k) = fstSeries f ^ k := by
  dsimp only [fstSeries]; rw [map_pow]

private theorem fstSeries_one {R : Type*} [Semiring R] : fstSeries (1 : R[ε]⟦X⟧) = 1 := by
  dsimp only [fstSeries]; rw [map_one]

private theorem fstSeries_X {R : Type*} [Semiring R] :
    fstSeries (PowerSeries.X : R[ε]⟦X⟧) = PowerSeries.X := by
  dsimp only [fstSeries]; rw [PowerSeries.map_X]

private theorem fstSeries_X_pow {R : Type*} [Semiring R] (k : ℕ) :
    fstSeries (PowerSeries.X ^ k : R[ε]⟦X⟧) = PowerSeries.X ^ k := by
  dsimp only [fstSeries]; rw [map_pow, PowerSeries.map_X]

private theorem fstSeries_C {R : Type*} [Semiring R] (c : R[ε]) :
    fstSeries (PowerSeries.C c) = PowerSeries.C c.fst := by
  dsimp only [fstSeries]; rw [PowerSeries.map_C]; rfl

private theorem fstSeries_rescale {R : Type*} [CommSemiring R] (c : R[ε]) (f : R[ε]⟦X⟧) :
    fstSeries (f.rescale c) = (fstSeries f).rescale c.fst := by
  dsimp only [fstSeries]; rw [← PowerSeries.rescale_map]; rfl

private noncomputable def sndSeries {R : Type*} [Semiring R] (f : R[ε]⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (PowerSeries.coeff n f).snd

private theorem coeff_sndSeries {R : Type*} [Semiring R] (f : R[ε]⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (sndSeries f) = (PowerSeries.coeff n f).snd := by
  rw [sndSeries, PowerSeries.coeff_mk]

private theorem sndSeries_add {R : Type*} [Semiring R] (f g : R[ε]⟦X⟧) :
    sndSeries (f + g) = sndSeries f + sndSeries g := by
  ext n; simp [coeff_sndSeries]

private theorem sndSeries_one {R : Type*} [Semiring R] : sndSeries (1 : R[ε]⟦X⟧) = 0 := by
  ext n; cases n <;> simp [coeff_sndSeries]

private theorem sndSeries_X_pow {R : Type*} [Semiring R] (k : ℕ) :
    sndSeries (PowerSeries.X ^ k : R[ε]⟦X⟧) = 0 := by
  ext n; rw [coeff_sndSeries, PowerSeries.coeff_X_pow, map_zero]; split_ifs <;> simp

private theorem sndSeries_X {R : Type*} [Semiring R] :
    sndSeries (PowerSeries.X : R[ε]⟦X⟧) = 0 := by
  simpa using sndSeries_X_pow (R := R) 1

private theorem snd_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι) (h : ι → R[ε]) :
    (∑ x ∈ s, h x).snd = ∑ x ∈ s, (h x).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, TrivSqZeroExt.snd_add, ih]

private theorem sndSeries_mul {R : Type*} [Semiring R] (f g : R[ε]⟦X⟧) :
    sndSeries (f * g) = fstSeries f * sndSeries g + sndSeries f * fstSeries g := by
  ext n
  rw [coeff_sndSeries, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, snd_finset_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_fstSeries, coeff_sndSeries, coeff_sndSeries, coeff_fstSeries, DualNumber.snd_mul]

private theorem pow_one_add_inr {R : Type*} [CommSemiring R] (r : R) (n : ℕ) :
    (1 + TrivSqZeroExt.inr r : R[ε]) ^ n = 1 + TrivSqZeroExt.inr ((n : R) * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one,
        TrivSqZeroExt.fst_inr, add_zero, mul_one]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inr, smul_eq_mul, op_smul_eq_mul, Nat.cast_succ, add_zero, zero_add]
      ring

private theorem pow_one_add_eps {R : Type*} [CommSemiring R] (n : ℕ) :
    (1 + (ε : R[ε])) ^ n = 1 + TrivSqZeroExt.inr (n : R) := by
  rw [DualNumber.eps, pow_one_add_inr, mul_one]

private theorem sndSeries_C_inr_mul {R : Type*} [CommSemiring R] (r : R) (g : R[ε]⟦X⟧) :
    sndSeries (PowerSeries.C (TrivSqZeroExt.inr r) * g) = r • fstSeries g := by
  ext n
  rw [coeff_sndSeries, PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, coeff_fstSeries,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, zero_smul, zero_add,
    op_smul_eq_mul, smul_eq_mul]

private theorem sndSeries_one_add_eps_mul {R : Type*} [CommSemiring R] (g : R[ε]⟦X⟧) :
    sndSeries ((1 + PowerSeries.C (ε : R[ε])) * g) = sndSeries g + fstSeries g := by
  rw [add_mul, one_mul, sndSeries_add, DualNumber.eps, sndSeries_C_inr_mul, one_smul]

private theorem sndSeries_X_mul {R : Type*} [CommSemiring R] (g : R[ε]⟦X⟧) :
    sndSeries (PowerSeries.X * g) = PowerSeries.X * sndSeries g := by
  rw [sndSeries_mul, fstSeries_X, sndSeries_X, zero_mul, add_zero]

private theorem sndSeries_X_sq_mul {R : Type*} [CommSemiring R] (g : R[ε]⟦X⟧) :
    sndSeries (PowerSeries.X ^ 2 * g) = PowerSeries.X ^ 2 * sndSeries g := by
  rw [pow_two, mul_assoc, sndSeries_X_mul, sndSeries_X_mul, ← mul_assoc, ← pow_two]

private theorem sndSeries_rescale_one_add_eps {R : Type*} [CommSemiring R] (f : R[ε]⟦X⟧) :
    sndSeries (f.rescale (1 + (ε : R[ε]))) =
      sndSeries f + PowerSeries.X * d⁄dX (fstSeries f) := by
  ext n
  rw [coeff_sndSeries, PowerSeries.coeff_rescale, map_add, coeff_sndSeries, pow_one_add_eps]
  simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
    add_zero, zero_add, smul_eq_mul, op_smul_eq_mul]
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_fstSeries,
      Nat.cast_succ]
    ring

private noncomputable def dualUnitMap (R : Type*) [CommRing R] : Polynomial R →+* R[ε] :=
  Polynomial.eval₂RingHom (TrivSqZeroExt.inlHom R R) (1 + (ε : R[ε]))

private theorem dualUnitMap_X (R : Type*) [CommRing R] :
    dualUnitMap R Polynomial.X = 1 + (ε : R[ε]) := by
  rw [dualUnitMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem dualFstHom_dualUnitMap_X (R : Type*) [CommRing R] :
    dualFstHom (dualUnitMap R Polynomial.X) = 1 := by
  rw [dualUnitMap_X]; simp [dualFstHom]

private theorem fstSeries_map_areaF00 (R : Type*) [CommRing R] (S : Finset ℤ) :
    fstSeries ((areaF00 R S).map (dualUnitMap R)) = straightF R S 0 0 := by
  ext n
  rw [coeff_fstSeries, PowerSeries.coeff_map, coeff_areaF00, coeff_straightF]
  have hfst : ∀ x : R[ε], x.fst = dualFstHom x := fun _ ↦ rfl
  rw [hfst, map_sum, map_sum]
  simp [map_pow, dualFstHom_dualUnitMap_X]

private theorem sndSeries_map_areaF00 (R : Type*) [CommRing R] (S : Finset ℤ) :
    sndSeries ((areaF00 R S).map (dualUnitMap R)) = sumAreaF R S := by
  ext n
  rw [coeff_sndSeries, PowerSeries.coeff_map, coeff_areaF00, coeff_sumAreaF, map_sum,
    snd_finset_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_pow, dualUnitMap_X, pow_one_add_eps]
  simp

private theorem fstSeries_map_areaG00 (R : Type*) [CommRing R] (S : Finset ℤ) :
    fstSeries ((areaG00 R S).map (dualUnitMap R)) = straightG R S 0 0 := by
  ext n
  rw [coeff_fstSeries, PowerSeries.coeff_map, coeff_areaG00,
    coeff_straightG_of_not R S (by simp)]
  have hfst : ∀ x : R[ε], x.fst = dualFstHom x := fun _ ↦ rfl
  rw [hfst, map_sum, map_sum]
  simp [map_pow, dualFstHom_dualUnitMap_X]

private theorem sndSeries_map_areaG00 (R : Type*) [CommRing R] (S : Finset ℤ) :
    sndSeries ((areaG00 R S).map (dualUnitMap R)) = sumAreaG R S := by
  ext n
  rw [coeff_sndSeries, PowerSeries.coeff_map, coeff_areaG00, coeff_sumAreaG, map_sum,
    snd_finset_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_pow, dualUnitMap_X, pow_one_add_eps]
  simp

/-! ### Classical Dyck sum of areas and Shapiro–Rogers–Woan -/

private theorem dyck_sumArea_relations (R : Type*) [CommRing R] :
    let f := straightF R {1, -1} 0 0
    let g := straightG R {1, -1} 0 0
    let F := sumAreaF R {1, -1}
    let G := sumAreaG R {1, -1}
    F = G * f + g * F ∧
      G = PowerSeries.X ^ 2 * (F + PowerSeries.X * d⁄dX f + f) := by
  obtain ⟨hF, hG⟩ := dyck_areaF00_system R
  have hF' := congrArg (PowerSeries.map (dualUnitMap R)) hF
  have hG' := congrArg (PowerSeries.map (dualUnitMap R)) hG
  simp only [map_add, map_one, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X,
    ← PowerSeries.rescale_map, dualUnitMap_X] at hF' hG'
  have h1 := congrArg sndSeries hF'
  have h2 := congrArg sndSeries hG'
  rw [sndSeries_add, sndSeries_one, zero_add, sndSeries_mul, sndSeries_map_areaF00,
    sndSeries_map_areaG00, fstSeries_map_areaF00, fstSeries_map_areaG00] at h1
  rw [sndSeries_map_areaG00, mul_assoc, sndSeries_one_add_eps_mul, sndSeries_X_sq_mul,
    sndSeries_rescale_one_add_eps, fstSeries_mul, fstSeries_X_pow, fstSeries_rescale,
    show (1 + (ε : R[ε])).fst = 1 by simp, PowerSeries.rescale_one, RingHom.id_apply,
    fstSeries_map_areaF00, sndSeries_map_areaF00] at h2
  refine ⟨?_, ?_⟩
  · linear_combination h1
  · linear_combination h2

/-- Sum-of-areas relation `sumAreaF R {1, -1} = straightF R {1, -1} 0 0 ^ 2 * sumAreaG R {1, -1}`
between all and strict classical Dyck paths over any commutative ring. -/
theorem sumAreaF_dyck_eq_mul_sumAreaG (R : Type*) [CommRing R] :
    sumAreaF R {1, -1} = straightF R {1, -1} 0 0 ^ 2 * sumAreaG R {1, -1} := by
  have hf := straightF_dyck_eq R
  have h1 := (dyck_sumArea_relations R).1
  linear_combination straightF R {1, -1} 0 0 * h1 - sumAreaF R {1, -1} * hf

/-- Algebraic equation `(4 t² - 1) G + t² = 0` for the strict classical Dyck sum-of-areas
generating function. -/
theorem strict_dyck_sumAreaG_eq (R : Type*) [CommRing R] :
    (4 * PowerSeries.X ^ 2 - 1) * sumAreaG R {1, -1} + PowerSeries.X ^ 2 = 0 := by
  set t : R⟦X⟧ := PowerSeries.X
  set f := straightF R {1, -1} 0 0
  set G := sumAreaG R {1, -1}
  have hq : t ^ 2 * f ^ 2 - f + 1 = 0 := straightF_dyck_quadratic R
  have hG : G = t ^ 2 * (f ^ 2 * G + t * d⁄dX f + f) := by
    have h := (dyck_sumArea_relations R).2
    rwa [sumAreaF_dyck_eq_mul_sumAreaG R] at h
  have hdhq : 2 * t * f ^ 2 + (2 * t ^ 2 * f - 1) * d⁄dX f = 0 := by
    have hd := congrArg (PowerSeries.derivative (R := R)) hq
    dsimp only [t] at hd
    simp only [map_add, map_sub, map_zero, Derivation.leibniz, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, PowerSeries.derivative_one, smul_eq_mul, Nat.cast_ofNat] at hd
    linear_combination hd
  have hlin : (4 * t ^ 2 - 1) * f * G + t ^ 2 * f = 0 := by
    linear_combination (2 * t ^ 2 * f - 1) * hG + t ^ 3 * hdhq +
      (2 * t ^ 2 * f + 1) * G * hq
  linear_combination (1 - t ^ 2 * f) * hlin + ((4 * t ^ 2 - 1) * G + t ^ 2) * hq

/-- Rearranged rational identity `(1 - 4 t²) * sumAreaG R {1, -1} = t²`. -/
theorem sumAreaG_dyck_mul_one_sub (R : Type*) [CommRing R] :
    (1 - 4 * PowerSeries.X ^ 2) * sumAreaG R {1, -1} = PowerSeries.X ^ 2 := by
  linear_combination -strict_dyck_sumAreaG_eq R

theorem coeff_zero_sumAreaG_dyck (R : Type*) [Semiring R] :
    PowerSeries.coeff 0 (sumAreaG R {1, -1}) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_sumAreaG]

theorem coeff_two_mul_add_one_sumAreaG_dyck (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) (sumAreaG R {1, -1}) = 0 := by
  rw [coeff_sumAreaG]
  have hempty : IsEmpty (StrictGenDyckWalk ({1, -1} : Finset ℤ) (2 * n + 1) 0 0) :=
    ⟨fun w ↦ (isEmpty_dyck_odd n).false w.1⟩
  exact Fintype.sum_eq_zero _ fun w ↦ (hempty.false w).elim

private theorem coeff_two_mul_sumAreaG_dyck_int {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff (2 * n) (sumAreaG ℤ {1, -1}) = (4 ^ (n - 1) : ℤ) := by
  have hrec : ∀ k : ℕ,
      PowerSeries.coeff (k + 2) (sumAreaG ℤ {1, -1}) -
        4 * PowerSeries.coeff k (sumAreaG ℤ {1, -1}) =
        if k = 0 then (1 : ℤ) else 0 := fun k ↦ by
    have h := congrArg (PowerSeries.coeff (k + 2)) (sumAreaG_dyck_mul_one_sub ℤ)
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_X_pow] at h
    simpa [show k + 2 = 2 ↔ k = 0 by omega] using h
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · have h0 := hrec 0
      simpa using h0
    · have h2 := hrec (2 * (m + 1))
      have ihm := ih (Nat.succ_pos m)
      have hne : 2 * (m + 1) ≠ 0 := by omega
      simp only [show 2 * (m + 1) + 2 = 2 * (m + 1 + 1) by omega, hne, ite_false] at h2
      have heq : PowerSeries.coeff (2 * (m + 1 + 1)) (sumAreaG ℤ {1, -1}) =
          4 * PowerSeries.coeff (2 * (m + 1)) (sumAreaG ℤ {1, -1}) := eq_of_sub_eq_zero h2
      rw [heq, ihm, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ']

/-- **Shapiro–Rogers–Woan theorem**: the sum of the areas of strict classical Dyck paths of
length `2 * n` (`0 < n`) equals `4 ^ (n - 1)`. -/
theorem shapiro_rogers_woan {n : ℕ} (hn : 0 < n) :
    ∑ w : StrictGenDyckWalk {1, -1} (2 * n) 0 0, w.1.area = 4 ^ (n - 1) := by
  have hz := coeff_two_mul_sumAreaG_dyck_int hn
  rw [coeff_sumAreaG] at hz
  exact_mod_cast hz

theorem coeff_two_mul_sumAreaG_dyck (R : Type*) [Semiring R] {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff (2 * n) (sumAreaG R {1, -1}) = (4 ^ (n - 1) : R) := by
  rw [coeff_sumAreaG]
  have hz := shapiro_rogers_woan hn
  have hcast := congrArg (Nat.cast : ℕ → R) hz
  simpa using hcast

/-- Algebraic quadratic equation for the classical Dyck sum-of-areas generating function over any
commutative ring. -/
theorem dyck_sumAreaF_eq (R : Type*) [CommRing R] :
    PowerSeries.X ^ 2 -
      (4 * PowerSeries.X ^ 2 - 1) * (2 * PowerSeries.X ^ 2 - 1) * sumAreaF R {1, -1} +
      PowerSeries.X ^ 2 * (4 * PowerSeries.X ^ 2 - 1) ^ 2 * sumAreaF R {1, -1} ^ 2 = 0 := by
  set t : R⟦X⟧ := PowerSeries.X
  set f := straightF R {1, -1} 0 0
  set F := sumAreaF R {1, -1}
  set G := sumAreaG R {1, -1}
  have hFG : F = f ^ 2 * G := sumAreaF_dyck_eq_mul_sumAreaG R
  have hG : (4 * t ^ 2 - 1) * G + t ^ 2 = 0 := strict_dyck_sumAreaG_eq R
  have hq : t ^ 2 * f ^ 2 - f + 1 = 0 := straightF_dyck_quadratic R
  have hlin : (4 * t ^ 2 - 1) * F + f - 1 = 0 := by
    linear_combination (4 * t ^ 2 - 1) * hFG + f ^ 2 * hG - hq
  linear_combination hq + (1 - t ^ 2 * (f + 1 - (4 * t ^ 2 - 1) * F)) * hlin

/-- Initial coefficients `0, 0, 1, 0, 6, 0, 29, 0, 130` of `sumAreaF ℕ {1, -1}`, matching OEIS
A008549 on even indices. -/
theorem coeff_sumAreaF_dyck_init :
    PowerSeries.coeff 0 (sumAreaF ℕ {1, -1}) = 0 ∧
      PowerSeries.coeff 1 (sumAreaF ℕ {1, -1}) = 0 ∧
      PowerSeries.coeff 2 (sumAreaF ℕ {1, -1}) = 1 ∧
      PowerSeries.coeff 3 (sumAreaF ℕ {1, -1}) = 0 ∧
      PowerSeries.coeff 4 (sumAreaF ℕ {1, -1}) = 6 ∧
      PowerSeries.coeff 5 (sumAreaF ℕ {1, -1}) = 0 ∧
      PowerSeries.coeff 6 (sumAreaF ℕ {1, -1}) = 29 ∧
      PowerSeries.coeff 7 (sumAreaF ℕ {1, -1}) = 0 ∧
      PowerSeries.coeff 8 (sumAreaF ℕ {1, -1}) = 130 := by
  set t : ℤ⟦X⟧ := PowerSeries.X
  set f := straightF ℤ {1, -1} 0 0
  set F := sumAreaF ℤ {1, -1}
  have hq : f = 1 + t ^ 2 * f ^ 2 := by
    have h := straightF_dyck_quadratic ℤ
    linear_combination -h
  have hrel : F = 4 * t ^ 2 * F + (f - 1) := by
    have hFG : F = f ^ 2 * sumAreaG ℤ {1, -1} := sumAreaF_dyck_eq_mul_sumAreaG ℤ
    have hG : (4 * t ^ 2 - 1) * sumAreaG ℤ {1, -1} + t ^ 2 = 0 := strict_dyck_sumAreaG_eq ℤ
    linear_combination -hq - (4 * t ^ 2 - 1) * hFG - f ^ 2 * hG
  have hcast : ∀ k : ℕ, ((PowerSeries.coeff k (sumAreaF ℕ {1, -1}) : ℕ) : ℤ) =
      PowerSeries.coeff k F := fun k ↦ by
    have hmap := congrArg (PowerSeries.coeff k) (sumAreaF_map (Nat.castRingHom ℤ) {1, -1})
    rw [PowerSeries.coeff_map] at hmap
    exact hmap
  have hf_odd : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) f = 0 := fun k ↦ by
    simpa [f] using coeff_two_mul_add_one_straightF_dyck ℤ k
  have hf0 : PowerSeries.coeff 0 f = 1 := by simp [f]
  have hf1 : PowerSeries.coeff 1 f = 0 := hf_odd 0
  have hf3 : PowerSeries.coeff 3 f = 0 := hf_odd 1
  have hf5 : PowerSeries.coeff 5 f = 0 := hf_odd 2
  have hf7 : PowerSeries.coeff 7 f = 0 := hf_odd 3
  have hf_sq : ∀ k : ℕ, PowerSeries.coeff (k + 2) f =
      ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff i f * PowerSeries.coeff (k - i) f :=
    fun k ↦ by
      have h := congrArg (PowerSeries.coeff (k + 2)) hq
      rw [map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h0 ↦ by omega), zero_add,
        PowerSeries.coeff_X_pow_mul, pow_two, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j f)] at h
      exact h
  have hf2 : PowerSeries.coeff 2 f = 1 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, hf_sq 0]; simp [hf0]
  have hf4 : PowerSeries.coeff 4 f = 2 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, hf_sq 2]; simp [Finset.sum_range_succ, hf0, hf1, hf2]
  have hf6 : PowerSeries.coeff 6 f = 5 := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, hf_sq 4]
    simp [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have hf8 : PowerSeries.coeff 8 f = 14 := by
    rw [show (8 : ℕ) = 6 + 2 from rfl, hf_sq 6]
    simp [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hf5, hf6]
  have h0 : PowerSeries.coeff 0 F = 0 := by simp [F]
  have h1 : PowerSeries.coeff 1 F = 0 := by
    have h := congrArg (PowerSeries.coeff 1) hrel
    have hc : PowerSeries.coeff 1 (t ^ 2 * F) = 0 := by simp [t, PowerSeries.coeff_X_pow_mul']
    rw [map_add, map_sub, mul_assoc, PowerSeries.coeff_ofNat_mul, hc, hf1,
      PowerSeries.coeff_one] at h
    norm_num at h
    exact h
  have hstep : ∀ k : ℕ, PowerSeries.coeff (k + 2) F =
      4 * PowerSeries.coeff k F + PowerSeries.coeff (k + 2) f := fun k ↦ by
    have h := congrArg (PowerSeries.coeff (k + 2)) hrel
    rw [map_add, map_sub, mul_assoc, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_X_pow_mul,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h0 ↦ by omega : k + 2 = 0 → _),
      sub_zero] at h
    exact h
  have h2 : PowerSeries.coeff 2 F = 1 := by
    have hs := hstep 0; norm_num [h0, hf2] at hs; exact hs
  have h3 : PowerSeries.coeff 3 F = 0 := by
    have hs := hstep 1; norm_num [h1, hf3] at hs; exact hs
  have h4 : PowerSeries.coeff 4 F = 6 := by
    have hs := hstep 2; norm_num [h2, hf4] at hs; exact hs
  have h5 : PowerSeries.coeff 5 F = 0 := by
    have hs := hstep 3; norm_num [h3, hf5] at hs; exact hs
  have h6 : PowerSeries.coeff 6 F = 29 := by
    have hs := hstep 4; norm_num [h4, hf6] at hs; exact hs
  have h7 : PowerSeries.coeff 7 F = 0 := by
    have hs := hstep 5; norm_num [h5, hf7] at hs; exact hs
  have h8 : PowerSeries.coeff 8 F = 130 := by
    have hs := hstep 6; norm_num [h6, hf8] at hs; exact hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Int.natCast_inj.mp (by rw [hcast, h0]; rfl)
  · exact Int.natCast_inj.mp (by rw [hcast, h1]; rfl)
  · exact Int.natCast_inj.mp (by rw [hcast, h2]; rfl)
  · exact Int.natCast_inj.mp (by rw [hcast, h3]; rfl)
  · exact Int.natCast_inj.mp (by rw [hcast, h4]; rfl)
  · exact Int.natCast_inj.mp (by rw [hcast, h5]; rfl)
  · exact Int.natCast_inj.mp (by rw [hcast, h6]; rfl)
  · exact Int.natCast_inj.mp (by rw [hcast, h7]; rfl)
  · exact Int.natCast_inj.mp (by rw [hcast, h8]; rfl)

/-! ### Motzkin sum of areas and OEIS A015518 -/

private theorem motzkin_sumArea_relations (R : Type*) [CommRing R] :
    let f := straightF R {1, 0, -1} 0 0
    let g := straightG R {1, 0, -1} 0 0
    let F := sumAreaF R {1, 0, -1}
    let G := sumAreaG R {1, 0, -1}
    F = PowerSeries.X * F + G * f + g * F ∧
      G = PowerSeries.X ^ 2 * (F + PowerSeries.X * d⁄dX f + f) := by
  obtain ⟨hF, hG⟩ := motzkin_areaF00_system R
  have hF' := congrArg (PowerSeries.map (dualUnitMap R)) hF
  have hG' := congrArg (PowerSeries.map (dualUnitMap R)) hG
  simp only [map_add, map_one, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X,
    ← PowerSeries.rescale_map, dualUnitMap_X] at hF' hG'
  have h1 := congrArg sndSeries hF'
  have h2 := congrArg sndSeries hG'
  rw [sndSeries_add, sndSeries_add, sndSeries_one, zero_add, sndSeries_X_mul, sndSeries_mul,
    sndSeries_map_areaF00, sndSeries_map_areaG00, fstSeries_map_areaF00,
    fstSeries_map_areaG00] at h1
  rw [sndSeries_map_areaG00, mul_assoc, sndSeries_one_add_eps_mul, sndSeries_X_sq_mul,
    sndSeries_rescale_one_add_eps, fstSeries_mul, fstSeries_X_pow, fstSeries_rescale,
    show (1 + (ε : R[ε])).fst = 1 by simp, PowerSeries.rescale_one, RingHom.id_apply,
    fstSeries_map_areaF00, sndSeries_map_areaF00] at h2
  refine ⟨?_, ?_⟩
  · linear_combination h1
  · linear_combination h2

/-- Sum-of-areas relation between all and strict Motzkin paths over any commutative ring. -/
theorem sumAreaF_motzkin_eq_mul_sumAreaG (R : Type*) [CommRing R] :
    sumAreaF R {1, 0, -1} = straightF R {1, 0, -1} 0 0 ^ 2 * sumAreaG R {1, 0, -1} := by
  have hf := straightF_motzkin_eq R
  have h1 := (motzkin_sumArea_relations R).1
  linear_combination straightF R {1, 0, -1} 0 0 * h1 - sumAreaF R {1, 0, -1} * hf

/-- Algebraic equation `(3 t² + 2 t - 1) G + t² = 0` for the strict Motzkin sum-of-areas
generating function. -/
theorem strict_motzkin_sumAreaG_eq (R : Type*) [CommRing R] :
    (3 * PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) * sumAreaG R {1, 0, -1} +
      PowerSeries.X ^ 2 = 0 := by
  set t : R⟦X⟧ := PowerSeries.X
  set f := straightF R {1, 0, -1} 0 0
  set G := sumAreaG R {1, 0, -1}
  have hq : t ^ 2 * f ^ 2 + (t - 1) * f + 1 = 0 := by
    have h := straightF_motzkin_quadratic R
    linear_combination h
  have hG : G = t ^ 2 * (f ^ 2 * G + t * d⁄dX f + f) := by
    have h := (motzkin_sumArea_relations R).2
    rwa [sumAreaF_motzkin_eq_mul_sumAreaG R] at h
  have hdhq : 2 * t * f ^ 2 + f + (2 * t ^ 2 * f + t - 1) * d⁄dX f = 0 := by
    have hd := congrArg (PowerSeries.derivative (R := R)) hq
    dsimp only [t] at hd
    simp only [map_add, map_sub, map_zero, Derivation.leibniz, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, PowerSeries.derivative_one, smul_eq_mul, Nat.cast_ofNat] at hd
    linear_combination hd
  have hlin : (3 * t ^ 2 + 2 * t - 1) * f * G + t ^ 2 * f = 0 := by
    linear_combination (2 * t ^ 2 * f + t - 1) * hG + t ^ 3 * hdhq +
      (2 * t ^ 2 * f - t + 1) * G * hq
  linear_combination (1 - t - t ^ 2 * f) * hlin + ((3 * t ^ 2 + 2 * t - 1) * G + t ^ 2) * hq

theorem coeff_zero_sumAreaG_motzkin (R : Type*) [Semiring R] :
    PowerSeries.coeff 0 (sumAreaG R {1, 0, -1}) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_sumAreaG]

theorem coeff_one_sumAreaG_motzkin (R : Type*) [Semiring R] :
    PowerSeries.coeff 1 (sumAreaG R {1, 0, -1}) = 0 := by
  rw [coeff_sumAreaG]
  have hempty : IsEmpty (StrictGenDyckWalk ({1, 0, -1} : Finset ℤ) 1 0 0) :=
    isEmpty_strict_zero_zero_one _
  exact Fintype.sum_eq_zero _ fun w ↦ (hempty.false w).elim

private theorem motzkin_sumAreaG_rec_int (n : ℕ) :
    PowerSeries.coeff (n + 3) (sumAreaG ℤ {1, 0, -1}) =
      2 * PowerSeries.coeff (n + 2) (sumAreaG ℤ {1, 0, -1}) +
        3 * PowerSeries.coeff (n + 1) (sumAreaG ℤ {1, 0, -1}) := by
  have h := congrArg (PowerSeries.coeff (n + 3)) (strict_motzkin_sumAreaG_eq ℤ)
  have hx2 : PowerSeries.coeff (n + 3) (PowerSeries.X ^ 2 * sumAreaG ℤ {1, 0, -1}) =
      PowerSeries.coeff (n + 1) (sumAreaG ℤ {1, 0, -1}) := by
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h0 ↦ by omega)]
    rfl
  have hx1 : PowerSeries.coeff (n + 3) (PowerSeries.X * sumAreaG ℤ {1, 0, -1}) =
      PowerSeries.coeff (n + 2) (sumAreaG ℤ {1, 0, -1}) :=
    PowerSeries.coeff_succ_X_mul (n + 2) _
  rw [show (3 * PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) * sumAreaG ℤ {1, 0, -1} =
      3 * (PowerSeries.X ^ 2 * sumAreaG ℤ {1, 0, -1}) +
        2 * (PowerSeries.X * sumAreaG ℤ {1, 0, -1}) - sumAreaG ℤ {1, 0, -1} by ring,
    map_add, map_sub, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    hx2, hx1, PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun h0 ↦ by omega),
    map_zero, add_zero] at h
  omega

private theorem motzkin_sumAreaG_two_int :
    PowerSeries.coeff 2 (sumAreaG ℤ {1, 0, -1}) = 1 := by
  have h := congrArg (PowerSeries.coeff 2) (strict_motzkin_sumAreaG_eq ℤ)
  have hx2 : PowerSeries.coeff 2 (PowerSeries.X ^ 2 * sumAreaG ℤ {1, 0, -1}) =
      PowerSeries.coeff 0 (sumAreaG ℤ {1, 0, -1}) := by
    rw [PowerSeries.coeff_X_pow_mul']; simp
  have hx1 : PowerSeries.coeff 2 (PowerSeries.X * sumAreaG ℤ {1, 0, -1}) =
      PowerSeries.coeff 1 (sumAreaG ℤ {1, 0, -1}) :=
    PowerSeries.coeff_succ_X_mul 1 _
  rw [show (3 * PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) * sumAreaG ℤ {1, 0, -1} =
      3 * (PowerSeries.X ^ 2 * sumAreaG ℤ {1, 0, -1}) +
        2 * (PowerSeries.X * sumAreaG ℤ {1, 0, -1}) - sumAreaG ℤ {1, 0, -1} by ring,
    map_add, map_sub, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    hx2, hx1, PowerSeries.coeff_X_pow, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne),
    map_zero, coeff_zero_sumAreaG_motzkin, coeff_one_sumAreaG_motzkin] at h
  omega

theorem coeff_two_sumAreaG_motzkin (R : Type*) [Semiring R] :
    PowerSeries.coeff 2 (sumAreaG R {1, 0, -1}) = 1 := by
  have hz := motzkin_sumAreaG_two_int
  rw [coeff_sumAreaG] at hz
  have hnat : ∑ w : StrictGenDyckWalk {1, 0, -1} 2 0 0, w.1.area = 1 :=
    Int.ofNat.inj (by simpa using hz)
  rw [coeff_sumAreaG]
  have hcast := congrArg (Nat.cast : ℕ → R) hnat
  simpa using hcast

/-- OEIS A015518 three-term recurrence for the sum of areas under strict Motzkin paths. -/
theorem coeff_add_three_sumAreaG_motzkin (n : ℕ) :
    ∑ w : StrictGenDyckWalk {1, 0, -1} (n + 3) 0 0, w.1.area =
      2 * (∑ w : StrictGenDyckWalk {1, 0, -1} (n + 2) 0 0, w.1.area) +
        3 * (∑ w : StrictGenDyckWalk {1, 0, -1} (n + 1) 0 0, w.1.area) := by
  have hz := motzkin_sumAreaG_rec_int n
  simp only [coeff_sumAreaG] at hz
  exact_mod_cast hz

/-- Closed form `4 * c(n) = 3^(n - 1) - (-1)^(n - 1)` (`n ≥ 1`) for the sum of areas under
strict Motzkin paths of length `n` (OEIS A015518). -/
theorem strict_motzkin_sumArea_closed_form {n : ℕ} (hn : 1 ≤ n) :
    4 * ((∑ w : StrictGenDyckWalk {1, 0, -1} n 0 0, w.1.area : ℕ) : ℤ) =
      3 ^ (n - 1) - (-1 : ℤ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · have h1 := coeff_one_sumAreaG_motzkin ℤ
      rw [coeff_sumAreaG] at h1
      simpa using h1
    · have h2 := motzkin_sumAreaG_two_int
      rw [coeff_sumAreaG] at h2
      norm_num [h2]
    · have hk1 := ih k (by omega) (by omega)
      have hk2 := ih (k + 1) (by omega) (by omega)
      have hrec := coeff_add_three_sumAreaG_motzkin k
      have hrecZ : ((∑ w : StrictGenDyckWalk {1, 0, -1} (k + 3) 0 0, w.1.area : ℕ) : ℤ) =
          2 * ((∑ w : StrictGenDyckWalk {1, 0, -1} (k + 2) 0 0, w.1.area : ℕ) : ℤ) +
            3 * ((∑ w : StrictGenDyckWalk {1, 0, -1} (k + 1) 0 0, w.1.area : ℕ) : ℤ) := by
        exact_mod_cast hrec
      simp only [Nat.add_sub_cancel] at hk1 hk2 ⊢
      have h3 : (3 : ℤ) ^ (k + 2) = 2 * (3 : ℤ) ^ (k + 1) + 3 * (3 : ℤ) ^ k := by ring
      have hm1 : (-1 : ℤ) ^ (k + 2) = 2 * (-1 : ℤ) ^ (k + 1) + 3 * (-1 : ℤ) ^ k := by ring
      rw [show k + 1 + 1 + 1 = k + 3 by omega, hrecZ]
      rw [show k + 1 + 1 = k + 2 by omega] at hk2 ⊢
      linarith

/-- Algebraic quadratic equation for the Motzkin sum-of-areas generating function over any
commutative ring. -/
theorem motzkin_sumAreaF_eq (R : Type*) [CommRing R] :
    PowerSeries.X ^ 2 -
      (3 * PowerSeries.X - 1) * (PowerSeries.X + 1) *
        (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) * sumAreaF R {1, 0, -1} +
      PowerSeries.X ^ 2 * (3 * PowerSeries.X - 1) ^ 2 * (PowerSeries.X + 1) ^ 2 *
        sumAreaF R {1, 0, -1} ^ 2 = 0 := by
  set t : R⟦X⟧ := PowerSeries.X
  set f := straightF R {1, 0, -1} 0 0
  set F := sumAreaF R {1, 0, -1}
  set G := sumAreaG R {1, 0, -1}
  have hFG : F = f ^ 2 * G := sumAreaF_motzkin_eq_mul_sumAreaG R
  have hG : (3 * t ^ 2 + 2 * t - 1) * G + t ^ 2 = 0 := strict_motzkin_sumAreaG_eq R
  have hq : t ^ 2 * f ^ 2 + (t - 1) * f + 1 = 0 := by
    have h := straightF_motzkin_quadratic R
    linear_combination h
  have hlin : (3 * t ^ 2 + 2 * t - 1) * F + (1 - t) * f - 1 = 0 := by
    linear_combination (3 * t ^ 2 + 2 * t - 1) * hFG + f ^ 2 * hG - hq
  linear_combination (1 - t) ^ 2 * hq +
    ((1 - t) ^ 2 - t ^ 2 * ((1 - t) * f + (1 - (3 * t ^ 2 + 2 * t - 1) * F))) * hlin

/-! ### Step set `S = {2, 1, 0, -1, -2}` degree-4 equation and first 30 terms -/

private noncomputable def dualHalfMap : Polynomial ℚ →+* ℚ[ε] :=
  Polynomial.eval₂RingHom (TrivSqZeroExt.inlHom ℚ ℚ) (1 + TrivSqZeroExt.inr (1 / 2 : ℚ))

private theorem dualHalfMap_X : dualHalfMap Polynomial.X = 1 + TrivSqZeroExt.inr (1 / 2 : ℚ) := by
  rw [dualHalfMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem dualHalfMap_X_pow (k : ℕ) :
    dualHalfMap (Polynomial.X ^ k) = 1 + TrivSqZeroExt.inr ((k : ℚ) * (1 / 2 : ℚ)) := by
  rw [map_pow, dualHalfMap_X, pow_one_add_inr]

private theorem dualHalfMap_X_sq : dualHalfMap Polynomial.X ^ 2 = 1 + (ε : ℚ[ε]) := by
  rw [← map_pow, dualHalfMap_X_pow, DualNumber.eps]; norm_num

private theorem C_dualHalfMap_X_pow (k : ℕ) :
    PowerSeries.C (dualHalfMap Polynomial.X) ^ k =
      PowerSeries.C (1 + TrivSqZeroExt.inr ((k : ℚ) * (1 / 2 : ℚ))) := by
  rw [← map_pow, ← map_pow, dualHalfMap_X_pow]

private theorem dualFstHom_dualHalfMap_X : dualFstHom (dualHalfMap Polynomial.X) = 1 := by
  rw [dualHalfMap_X]; simp [dualFstHom]

private theorem fstSeries_map_areaF_half (S : Finset ℤ) (a b : ℕ) :
    fstSeries ((areaF ℚ S a b).map dualHalfMap) = straightF ℚ S a b := by
  ext n
  rw [coeff_fstSeries, PowerSeries.coeff_map, coeff_areaF, coeff_straightF]
  have hfst : ∀ x : ℚ[ε], x.fst = dualFstHom x := fun _ ↦ rfl
  rw [hfst, map_sum, map_sum]
  simp [map_pow, dualFstHom_dualHalfMap_X]

private theorem fstSeries_map_areaG_half (S : Finset ℤ) (a b : ℕ) :
    fstSeries ((areaG ℚ S a b).map dualHalfMap) = straightG ℚ S a b := by
  by_cases hab : 0 < a ∧ 0 < b
  · rw [areaG_of_pos ℚ S hab.1 hab.2, straightG_of_pos ℚ S hab.1 hab.2, map_zero,
      fstSeries, map_zero]
  · ext n
    rw [coeff_fstSeries, PowerSeries.coeff_map, coeff_areaG,
      ite_eq_right_iff.mpr fun h ↦ absurd h hab, coeff_straightG_of_not ℚ S hab]
    have hfst : ∀ x : ℚ[ε], x.fst = dualFstHom x := fun _ ↦ rfl
    rw [hfst, map_sum, map_sum]
    simp [map_pow, dualFstHom_dualHalfMap_X]

private theorem sndSeries_map_areaF00_half (S : Finset ℤ) :
    sndSeries ((areaF ℚ S 0 0).map dualHalfMap) = sumAreaF ℚ S := by
  ext n
  rw [coeff_sndSeries, PowerSeries.coeff_map, coeff_areaF, coeff_sumAreaF, map_sum,
    snd_finset_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [dualHalfMap_X_pow, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one,
    TrivSqZeroExt.snd_inr, zero_add, ← w.two_mul_area]
  push_cast
  ring

private theorem sndSeries_X_pow_mul_C_one_add_inr_rescale (r : ℚ) (k : ℕ) (h : ℚ[ε]⟦X⟧) :
    sndSeries (PowerSeries.X ^ k * PowerSeries.C (1 + TrivSqZeroExt.inr r) *
      h.rescale (1 + (ε : ℚ[ε]))) =
      PowerSeries.X ^ k * (PowerSeries.X * d⁄dX (fstSeries h) + sndSeries h) +
        r • (PowerSeries.X ^ k * fstSeries h) := by
  have hsplit : PowerSeries.X ^ k * PowerSeries.C (1 + TrivSqZeroExt.inr r) *
      h.rescale (1 + (ε : ℚ[ε])) =
      PowerSeries.X ^ k * h.rescale (1 + ε) +
        PowerSeries.C (TrivSqZeroExt.inr r) * (PowerSeries.X ^ k * h.rescale (1 + ε)) := by
    rw [map_add, map_one]; ring
  rw [hsplit, sndSeries_add, sndSeries_C_inr_mul, sndSeries_mul, fstSeries_X_pow, sndSeries_X_pow,
    zero_mul, add_zero, sndSeries_rescale_one_add_eps, fstSeries_mul, fstSeries_X_pow,
    fstSeries_rescale, show (1 + (ε : ℚ[ε])).fst = 1 by simp, PowerSeries.rescale_one,
    RingHom.id_apply]
  ring

/-- Degree-4 algebraic equation `sumAreaPoly21012 X (sumAreaF ℚ {2, 1, 0, -1, -2}) = 0` for the
sum-of-areas generating function of `{2, 1, 0, -1, -2}` walks. -/
theorem sumAreaPoly21012_sumAreaF_21012 :
    sumAreaPoly21012 PowerSeries.X (sumAreaF ℚ {2, 1, 0, -1, -2}) = 0 := by
  set S : Finset ℤ := {2, 1, 0, -1, -2}
  set t : ℚ⟦X⟧ := PowerSeries.X
  let f00 := straightF ℚ S 0 0
  let f01 := straightF ℚ S 0 1
  let f10 := straightF ℚ S 1 0
  let f11 := straightF ℚ S 1 1
  let g00 := straightG ℚ S 0 0
  let g01 := straightG ℚ S 0 1
  let g10 := straightG ℚ S 1 0
  let F00 := sndSeries ((areaF ℚ S 0 0).map dualHalfMap)
  let F01 := sndSeries ((areaF ℚ S 0 1).map dualHalfMap)
  let F10 := sndSeries ((areaF ℚ S 1 0).map dualHalfMap)
  let F11 := sndSeries ((areaF ℚ S 1 1).map dualHalfMap)
  let G00 := sndSeries ((areaG ℚ S 0 0).map dualHalfMap)
  let G01 := sndSeries ((areaG ℚ S 0 1).map dualHalfMap)
  let G10 := sndSeries ((areaG ℚ S 1 0).map dualHalfMap)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := area_system_21012 ℚ
  have me1 := congrArg (PowerSeries.map dualHalfMap) e1
  have me2 := congrArg (PowerSeries.map dualHalfMap) e2
  have me3 := congrArg (PowerSeries.map dualHalfMap) e3
  have me4 := congrArg (PowerSeries.map dualHalfMap) e4
  have me5 := congrArg (PowerSeries.map dualHalfMap) e5
  have me6 := congrArg (PowerSeries.map dualHalfMap) e6
  have me7 := congrArg (PowerSeries.map dualHalfMap) e7
  simp only [map_add, map_one, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    ← PowerSeries.rescale_map] at me1 me2 me3 me4 me5 me6 me7
  have hfeq : ∀ (a b : ℕ), fstSeries ((areaF ℚ S a b).map dualHalfMap) = straightF ℚ S a b :=
    fstSeries_map_areaF_half S
  have hgeq : ∀ (a b : ℕ), fstSeries ((areaG ℚ S a b).map dualHalfMap) = straightG ℚ S a b :=
    fstSeries_map_areaG_half S
  have hfst_X : (dualHalfMap Polynomial.X).fst = 1 := dualFstHom_dualHalfMap_X
  have hfst_X_sq : (dualHalfMap Polynomial.X ^ 2).fst = 1 := by
    rw [dualHalfMap_X_sq]; simp
  have hfst_C_pow (k : ℕ) : fstSeries (PowerSeries.C (dualHalfMap Polynomial.X) ^ k) = 1 := by
    rw [fstSeries_pow, fstSeries_C, hfst_X, map_one, one_pow]
  have hf01 : f01 = f00 * g01 := by
    have h := congrArg fstSeries me1
    rw [fstSeries_mul, hfeq, hfeq, hgeq] at h; exact h
  have hf10 : f10 = g10 * f00 := by
    have h := congrArg fstSeries me2
    rw [fstSeries_mul, hfeq, hgeq, hfeq] at h; exact h
  have hf11 : f11 = f01 * g10 + f00 := by
    have h := congrArg fstSeries me3
    rw [fstSeries_add, fstSeries_mul, fstSeries_rescale, hfst_X_sq,
      PowerSeries.rescale_one, RingHom.id_apply, hfeq, hfeq, hgeq, hfeq] at h
    exact h
  have hg01 : g01 = t * f00 + t * f10 := by
    have h := congrArg fstSeries me4
    simp only [fstSeries_add, fstSeries_mul, fstSeries_X, hfst_C_pow, fstSeries_C, hfst_X,
      map_one, mul_one, fstSeries_rescale, hfst_X_sq, PowerSeries.rescale_one,
      RingHom.id_apply] at h
    rw [hgeq, hfeq, hfeq] at h
    exact h
  have hg10 : g10 = t * f01 + t * f00 := by
    have h := congrArg fstSeries me5
    simp only [fstSeries_add, fstSeries_mul, fstSeries_X, hfst_C_pow, fstSeries_C, hfst_X,
      map_one, mul_one, fstSeries_rescale, hfst_X_sq, PowerSeries.rescale_one,
      RingHom.id_apply] at h
    rw [hgeq, hfeq, hfeq] at h
    exact h
  have hf00 : f00 = f00 * g00 + f00 * t + 1 := by
    have h := congrArg fstSeries me6
    rw [fstSeries_add, fstSeries_add, fstSeries_one, fstSeries_mul, fstSeries_X, fstSeries_mul,
      hfeq, hgeq] at h
    linear_combination h
  have hg00 : g00 = t ^ 2 * f01 + t ^ 2 * f00 + t ^ 2 * f11 + t ^ 2 * f10 := by
    have h := congrArg fstSeries me7
    simp only [fstSeries_add, fstSeries_mul, fstSeries_X_pow, hfst_C_pow, mul_one,
      fstSeries_rescale, hfst_X_sq, PowerSeries.rescale_one, RingHom.id_apply] at h
    rw [hgeq, hfeq, hfeq, hfeq, hfeq] at h
    exact h
  have hdf01 : d⁄dX f01 = d⁄dX f00 * g01 + f00 * d⁄dX g01 := by
    have h := congrArg (PowerSeries.derivative (R := ℚ)) hf01
    rw [Derivation.leibniz] at h; linear_combination h
  have hdf10 : d⁄dX f10 = d⁄dX g10 * f00 + g10 * d⁄dX f00 := by
    have h := congrArg (PowerSeries.derivative (R := ℚ)) hf10
    rw [Derivation.leibniz] at h; linear_combination h
  have hdf11 : d⁄dX f11 = d⁄dX f01 * g10 + f01 * d⁄dX g10 + d⁄dX f00 := by
    have h := congrArg (PowerSeries.derivative (R := ℚ)) hf11
    rw [map_add, Derivation.leibniz] at h; linear_combination h
  have hdg01 : d⁄dX g01 = f00 + t * d⁄dX f00 + f10 + t * d⁄dX f10 := by
    have h := congrArg (PowerSeries.derivative (R := ℚ)) hg01
    dsimp only [t] at h
    simp only [map_add, Derivation.leibniz, PowerSeries.derivative_X] at h
    linear_combination h
  have hdg10 : d⁄dX g10 = f01 + t * d⁄dX f01 + f00 + t * d⁄dX f00 := by
    have h := congrArg (PowerSeries.derivative (R := ℚ)) hg10
    dsimp only [t] at h
    simp only [map_add, Derivation.leibniz, PowerSeries.derivative_X] at h
    linear_combination h
  have hdf00 : d⁄dX f00 = d⁄dX f00 * g00 + f00 * d⁄dX g00 + d⁄dX f00 * t + f00 := by
    have h := congrArg (PowerSeries.derivative (R := ℚ)) hf00
    dsimp only [t] at h
    simp only [map_add, Derivation.leibniz, PowerSeries.derivative_X,
      PowerSeries.derivative_one] at h
    linear_combination h
  have hdg00 : d⁄dX g00 = 2 * t * (f01 + f00 + f11 + f10) +
      t ^ 2 * (d⁄dX f01 + d⁄dX f00 + d⁄dX f11 + d⁄dX f10) := by
    have h := congrArg (PowerSeries.derivative (R := ℚ)) hg00
    dsimp only [t] at h
    simp only [map_add, Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_X,
      smul_eq_mul, Nat.cast_ofNat] at h
    linear_combination h
  have hF01 : F01 = F00 * g01 + f00 * G01 := by
    have h := congrArg sndSeries me1
    rw [sndSeries_mul, hfeq, hgeq] at h; linear_combination h
  have hF10 : F10 = G10 * f00 + g10 * F00 := by
    have h := congrArg sndSeries me2
    rw [sndSeries_mul, hfeq, hgeq] at h; linear_combination h
  have hF11 : F11 = F01 * g10 + f01 * G10 + t * d⁄dX f00 + F00 := by
    have h := congrArg sndSeries me3
    rw [sndSeries_add, sndSeries_mul, dualHalfMap_X_sq, sndSeries_rescale_one_add_eps,
      hfeq, hgeq, hfeq] at h
    linear_combination h
  have hG01 : G01 = t * (t * d⁄dX f00 + F00) + (1 / 2 : ℚ) • (t * f00) +
      t * (t * d⁄dX f10 + F10) + t * f10 := by
    have h := congrArg sndSeries me4
    have hm1 := sndSeries_X_pow_mul_C_one_add_inr_rescale (1 / 2 : ℚ) 1
      ((areaF ℚ S 0 0).map dualHalfMap)
    have hm2 := sndSeries_X_pow_mul_C_one_add_inr_rescale (1 : ℚ) 1
      ((areaF ℚ S 1 0).map dualHalfMap)
    simp only [pow_one] at hm1 hm2
    rw [sndSeries_add, dualHalfMap_X_sq, C_dualHalfMap_X_pow 2, dualHalfMap_X,
      show ((2 : ℕ) : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, hm1, hm2, hfeq, hfeq, one_smul] at h
    dsimp only [G01, t, f00, f10, F00, F10]
    linear_combination h
  have hG10 : G10 = t * (t * d⁄dX f01 + F01) + t * f01 +
      t * (t * d⁄dX f00 + F00) + (1 / 2 : ℚ) • (t * f00) := by
    have h := congrArg sndSeries me5
    have hm1 := sndSeries_X_pow_mul_C_one_add_inr_rescale (1 : ℚ) 1
      ((areaF ℚ S 0 1).map dualHalfMap)
    have hm2 := sndSeries_X_pow_mul_C_one_add_inr_rescale (1 / 2 : ℚ) 1
      ((areaF ℚ S 0 0).map dualHalfMap)
    simp only [pow_one] at hm1 hm2
    rw [sndSeries_add, dualHalfMap_X_sq, C_dualHalfMap_X_pow 2, dualHalfMap_X,
      show ((2 : ℕ) : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, hm1, hm2, hfeq, hfeq, one_smul] at h
    dsimp only [G10, t, f01, f00, F01, F00]
    linear_combination h
  have hF00 : F00 = F00 * g00 + f00 * G00 + F00 * t := by
    have h := congrArg sndSeries me6
    rw [sndSeries_add, sndSeries_add, sndSeries_one, zero_add, sndSeries_X_mul, sndSeries_mul,
      hfeq, hgeq] at h
    linear_combination h
  have hG00 : G00 = t ^ 2 * (t * d⁄dX f01 + F01) + (3 / 2 : ℚ) • (t ^ 2 * f01) +
      t ^ 2 * (t * d⁄dX f00 + F00) + t ^ 2 * f00 + t ^ 2 * (t * d⁄dX f11 + F11) +
      2 * t ^ 2 * f11 + t ^ 2 * (t * d⁄dX f10 + F10) + (3 / 2 : ℚ) • (t ^ 2 * f10) := by
    have h := congrArg sndSeries me7
    rw [dualHalfMap_X_sq, C_dualHalfMap_X_pow 3, C_dualHalfMap_X_pow 2, C_dualHalfMap_X_pow 4,
      show ((2 : ℕ) : ℚ) * (1 / 2 : ℚ) = 1 by norm_num,
      show ((3 : ℕ) : ℚ) * (1 / 2 : ℚ) = 3 / 2 by norm_num,
      show ((4 : ℕ) : ℚ) * (1 / 2 : ℚ) = 2 by norm_num,
      sndSeries_add, sndSeries_add, sndSeries_add,
      sndSeries_X_pow_mul_C_one_add_inr_rescale (3 / 2 : ℚ) 2 ((areaF ℚ S 0 1).map dualHalfMap),
      sndSeries_X_pow_mul_C_one_add_inr_rescale (1 : ℚ) 2 ((areaF ℚ S 0 0).map dualHalfMap),
      sndSeries_X_pow_mul_C_one_add_inr_rescale (2 : ℚ) 2 ((areaF ℚ S 1 1).map dualHalfMap),
      sndSeries_X_pow_mul_C_one_add_inr_rescale (3 / 2 : ℚ) 2 ((areaF ℚ S 1 0).map dualHalfMap),
      hfeq, hfeq, hfeq, hfeq, one_smul] at h
    have h2smul : (2 : ℚ) • (PowerSeries.X ^ 2 * straightF ℚ S 1 1) =
        2 * PowerSeries.X ^ 2 * straightF ℚ S 1 1 := by
      rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul]; ring
    rw [h2smul] at h
    dsimp only [G00, t, f01, f00, f11, f10, F01, F00, F11, F10]
    linear_combination h
  have hreg : IsRegular (f00 * t + 1) := by
    refine IsUnit.isRegular ?_
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [t]
  have ht : IsRegular t :=
    ⟨fun _ _ h ↦ mul_left_cancel₀ PowerSeries.X_ne_zero h,
     fun _ _ h ↦ mul_right_cancel₀ PowerSeries.X_ne_zero h⟩
  have helim := elim_21012_sumArea hf01 hf10 hf11 hg01 hg10 hf00 hg00
    hdf01 hdf10 hdf11 hdg01 hdg10 hdf00 hdg00 hF01 hF10 hF11 hG01 hG10 hF00 hG00 hreg ht
  dsimp only [F00] at helim
  rwa [sndSeries_map_areaF00_half S] at helim

/-- The first 30 sum-of-areas coefficients `∑ w, w.area` (`n = 0, …, 29`) for generalized Dyck
paths with step set `S = {2, 1, 0, -1, -2}`. -/
def sumArea21012Init : List ℕ :=
  [0, 0, 3, 18, 113, 636, 3487, 18656, 98429, 514012,
   2664690, 13737758, 70522801, 360806214, 1840913908,
   9371761174, 47621259557, 241601881822, 1224111502194, 6195045902854,
   31321134873744, 158217553824544, 798622703316154, 4028438371631942,
   20308239308212037, 102323623873153810, 515313296262175206, 2594054240062008690,
   13053194513626873348, 65659889953142043376]

/-- Unfolding formula for `sumArea21012Init`. -/
theorem sumArea21012Init_def :
    sumArea21012Init =
      [0, 0, 3, 18, 113, 636, 3487, 18656, 98429, 514012,
       2664690, 13737758, 70522801, 360806214, 1840913908,
       9371761174, 47621259557, 241601881822, 1224111502194, 6195045902854,
       31321134873744, 158217553824544, 798622703316154, 4028438371631942,
       20308239308212037, 102323623873153810, 515313296262175206, 2594054240062008690,
       13053194513626873348, 65659889953142043376] := by
  rfl

/-- Length of `sumArea21012Init` is `30`. -/
@[simp] theorem sumArea21012Init_length : sumArea21012Init.length = 30 := by
  rw [sumArea21012Init_def]; rfl

private def listCoeff (a : List ℤ) (k : ℕ) : ℤ := a.getD k 0

private def truncAdd (N : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range N).map fun k ↦ listCoeff a k + listCoeff b k

private def truncCoeffMul (a b : List ℤ) (k : ℕ) : ℤ :=
  (List.range (k + 1)).foldl (fun acc i ↦ acc + listCoeff a i * listCoeff b (k - i)) 0

private def truncMul (N : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range N).map (truncCoeffMul a b)

private noncomputable def seriesOfList (a : List ℤ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun k ↦ listCoeff a k

private theorem coeff_seriesOfList (a : List ℤ) (k : ℕ) :
    PowerSeries.coeff k (seriesOfList a) = listCoeff a k := by
  rw [seriesOfList, PowerSeries.coeff_mk]

private theorem seriesOfList_nil : seriesOfList [] = 0 := by
  ext k; simp [coeff_seriesOfList, listCoeff]

private theorem seriesOfList_cons (x : ℤ) (xs : List ℤ) :
    seriesOfList (x :: xs) = PowerSeries.C x + PowerSeries.X * seriesOfList xs := by
  ext k; cases k with
  | zero => simp [coeff_seriesOfList, listCoeff]
  | succ k =>
    rw [map_add, PowerSeries.coeff_C,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), zero_add,
      PowerSeries.coeff_succ_X_mul, coeff_seriesOfList, coeff_seriesOfList]
    rfl

private theorem listCoeff_map_range {N : ℕ} (f : ℕ → ℤ) {k : ℕ} (hk : k < N) :
    listCoeff ((List.range N).map f) k = f k := by
  simp [listCoeff, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]

private theorem foldl_add_eq_sum (l : List ℕ) (g : ℕ → ℤ) (init : ℤ) :
    l.foldl (fun acc i ↦ acc + g i) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private theorem sum_map_range (m : ℕ) (g : ℕ → ℤ) :
    ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Finset.sum_range_succ]

private theorem coeff_add_eq_truncAdd {N : ℕ} {A B : ℤ⟦X⟧} {a b : List ℤ}
    (hA : ∀ k < N, PowerSeries.coeff k A = listCoeff a k)
    (hB : ∀ k < N, PowerSeries.coeff k B = listCoeff b k) :
    ∀ k < N, PowerSeries.coeff k (A + B) = listCoeff (truncAdd N a b) k := fun k hk ↦ by
  rw [map_add, hA k hk, hB k hk, truncAdd, listCoeff_map_range _ hk]

private theorem coeff_mul_eq_truncMul {N : ℕ} {A B : ℤ⟦X⟧} {a b : List ℤ}
    (hA : ∀ k < N, PowerSeries.coeff k A = listCoeff a k)
    (hB : ∀ k < N, PowerSeries.coeff k B = listCoeff b k) :
    ∀ k < N, PowerSeries.coeff k (A * B) = listCoeff (truncMul N a b) k := fun k hk ↦ by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i A * PowerSeries.coeff j B), truncMul,
    listCoeff_map_range _ hk, truncCoeffMul, foldl_add_eq_sum, zero_add, sum_map_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hA i (lt_of_le_of_lt hi_le hk), hB (k - i) (lt_of_le_of_lt (Nat.sub_le k i) hk)]

private def p0List : List ℤ :=
  [0, 0, 24, -264, 1006, -1460, 775]

private def p1List : List ℤ :=
  [-8, 136, -850, 2064, 525, -11022, 17180, -10150, 2125]

private def p2List : List ℤ :=
  [0, 32, -612, 4448, -14399, 14312, 27124, -70380, 47725, -4500, -3750]

private def p3List : List ℤ :=
  [0, 0, -32, 672, -5486, 21246, -35312, 162, 68000, -66750, 5000, 18750, -6250]

private def p4List : List ℤ :=
  [0, 0, 0, 0, 16, -344, 2841, -10744, 14636, 15720, -60250, 35000, 37500, -50000, 15625]

private def sumArea21012InitInt : List ℤ :=
  [0, 0, 3, 18, 113, 636, 3487, 18656, 98429, 514012,
   2664690, 13737758, 70522801, 360806214, 1840913908,
   9371761174, 47621259557, 241601881822, 1224111502194, 6195045902854,
   31321134873744, 158217553824544, 798622703316154, 4028438371631942,
   20308239308212037, 102323623873153810, 515313296262175206, 2594054240062008690,
   13053194513626873348, 65659889953142043376]

private def truncEval21012 (f : List ℤ) : List ℤ :=
  let f2 := truncMul 30 f f
  let f3 := truncMul 30 f f2
  let f4 := truncMul 30 f2 f2
  truncAdd 30 p0List
    (truncAdd 30 (truncMul 30 p1List f)
      (truncAdd 30 (truncMul 30 p2List f2)
        (truncAdd 30 (truncMul 30 p3List f3) (truncMul 30 p4List f4))))

private theorem truncEval21012_init_eq_zero :
    truncEval21012 sumArea21012InitInt = List.replicate 30 0 := by
  decide

private theorem sumArea21012InitInt_eq_map :
    sumArea21012InitInt = sumArea21012Init.map Int.ofNat := by
  decide

private theorem p0_series_eq :
    seriesOfList p0List =
      (PowerSeries.X : ℤ⟦X⟧) ^ 2 *
        (775 * PowerSeries.X ^ 4 - 1460 * PowerSeries.X ^ 3 +
          1006 * PowerSeries.X ^ 2 - 264 * PowerSeries.X + 24) := by
  simp only [p0List, seriesOfList_cons, seriesOfList_nil, map_zero, map_neg, map_ofNat]
  ring

private theorem p1_series_eq :
    seriesOfList p1List =
      ((PowerSeries.X : ℤ⟦X⟧) - 1) * (5 * PowerSeries.X - 1) *
        (425 * PowerSeries.X ^ 6 - 1520 * PowerSeries.X ^ 5 + 1527 * PowerSeries.X ^ 4 -
          68 * PowerSeries.X ^ 3 - 282 * PowerSeries.X ^ 2 + 88 * PowerSeries.X - 8) := by
  simp only [p1List, seriesOfList_cons, seriesOfList_nil, map_neg, map_ofNat]
  ring

private theorem p2_series_eq :
    seriesOfList p2List =
      -(PowerSeries.X : ℤ⟦X⟧) *
        (150 * PowerSeries.X ^ 5 + 540 * PowerSeries.X ^ 4 - 889 * PowerSeries.X ^ 3 -
          240 * PowerSeries.X ^ 2 + 228 * PowerSeries.X - 32) *
        (PowerSeries.X - 1) ^ 2 * (5 * PowerSeries.X - 1) ^ 2 := by
  simp only [p2List, seriesOfList_cons, seriesOfList_nil, map_zero, map_neg, map_ofNat]
  ring

private theorem p3_series_eq :
    seriesOfList p3List =
      -(2 * (PowerSeries.X : ℤ⟦X⟧) ^ 2 * (5 * PowerSeries.X + 4) *
        (5 * PowerSeries.X ^ 3 - PowerSeries.X ^ 2 - 17 * PowerSeries.X + 4) *
        (PowerSeries.X - 1) ^ 3 * (5 * PowerSeries.X - 1) ^ 3) := by
  simp only [p3List, seriesOfList_cons, seriesOfList_nil, map_zero, map_neg, map_ofNat]
  ring

private theorem p4_series_eq :
    seriesOfList p4List =
      (PowerSeries.X : ℤ⟦X⟧) ^ 4 * (5 * PowerSeries.X + 4) ^ 2 *
        (PowerSeries.X - 1) ^ 4 * (5 * PowerSeries.X - 1) ^ 4 := by
  simp only [p4List, seriesOfList_cons, seriesOfList_nil, map_zero, map_neg, map_ofNat]
  ring

private theorem sumAreaPoly21012_split (x : ℤ⟦X⟧) :
    sumAreaPoly21012 PowerSeries.X x =
      seriesOfList p0List + (seriesOfList p1List * x + (seriesOfList p2List * x ^ 2 +
        (seriesOfList p3List * x ^ 3 + seriesOfList p4List * x ^ 4))) := by
  rw [sumAreaPoly21012_def, p0_series_eq, p1_series_eq, p2_series_eq, p3_series_eq, p4_series_eq]
  ring

private theorem coeff_sumAreaPoly21012_init_zero {k : ℕ} (hk : k < 30) :
    PowerSeries.coeff k
      (sumAreaPoly21012 PowerSeries.X (seriesOfList sumArea21012InitInt)) = 0 := by
  set F0 := seriesOfList sumArea21012InitInt
  have hF0 : ∀ j < 30, PowerSeries.coeff j F0 = listCoeff sumArea21012InitInt j :=
    fun j _ ↦ coeff_seriesOfList _ j
  have hF2 : ∀ j < 30, PowerSeries.coeff j (F0 ^ 2) =
      listCoeff (truncMul 30 sumArea21012InitInt sumArea21012InitInt) j := by
    rw [pow_two]; exact coeff_mul_eq_truncMul hF0 hF0
  have hF3 : ∀ j < 30, PowerSeries.coeff j (F0 ^ 3) =
      listCoeff (truncMul 30 sumArea21012InitInt
        (truncMul 30 sumArea21012InitInt sumArea21012InitInt)) j := by
    rw [pow_succ']; exact coeff_mul_eq_truncMul hF0 hF2
  have hF4 : ∀ j < 30, PowerSeries.coeff j (F0 ^ 4) =
      listCoeff (truncMul 30 (truncMul 30 sumArea21012InitInt sumArea21012InitInt)
        (truncMul 30 sumArea21012InitInt sumArea21012InitInt)) j := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; exact coeff_mul_eq_truncMul hF2 hF2
  have hp0 : ∀ j < 30, PowerSeries.coeff j (seriesOfList p0List) = listCoeff p0List j :=
    fun j _ ↦ coeff_seriesOfList _ j
  have hp1 : ∀ j < 30, PowerSeries.coeff j (seriesOfList p1List) = listCoeff p1List j :=
    fun j _ ↦ coeff_seriesOfList _ j
  have hp2 : ∀ j < 30, PowerSeries.coeff j (seriesOfList p2List) = listCoeff p2List j :=
    fun j _ ↦ coeff_seriesOfList _ j
  have hp3 : ∀ j < 30, PowerSeries.coeff j (seriesOfList p3List) = listCoeff p3List j :=
    fun j _ ↦ coeff_seriesOfList _ j
  have hp4 : ∀ j < 30, PowerSeries.coeff j (seriesOfList p4List) = listCoeff p4List j :=
    fun j _ ↦ coeff_seriesOfList _ j
  have heval := coeff_add_eq_truncAdd hp0
    (coeff_add_eq_truncAdd (coeff_mul_eq_truncMul hp1 hF0)
      (coeff_add_eq_truncAdd (coeff_mul_eq_truncMul hp2 hF2)
        (coeff_add_eq_truncAdd (coeff_mul_eq_truncMul hp3 hF3)
          (coeff_mul_eq_truncMul hp4 hF4)))) k hk
  rw [← sumAreaPoly21012_split] at heval
  change PowerSeries.coeff k (sumAreaPoly21012 PowerSeries.X F0) =
    listCoeff (truncEval21012 sumArea21012InitInt) k at heval
  rw [heval, truncEval21012_init_eq_zero, listCoeff, List.getD_eq_getElem?_getD,
    List.getElem?_replicate, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
  rfl

private theorem coeff_pow_eq_of_lt {f g : ℤ⟦X⟧} {n : ℕ}
    (h : ∀ k < n, PowerSeries.coeff k f = PowerSeries.coeff k g) (m : ℕ) :
    ∀ k < n, PowerSeries.coeff k (f ^ m) = PowerSeries.coeff k (g ^ m) := by
  induction m with
  | zero => intro k _; simp
  | succ m ihm =>
    intro k hk
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (f ^ m) * PowerSeries.coeff j f),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (g ^ m) * PowerSeries.coeff j g)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ihm i (lt_of_le_of_lt hi_le hk), h (k - i) (lt_of_le_of_lt (Nat.sub_le k i) hk)]

private theorem coeff_mul_sub_eq_zero_of_const_zero {a f g : ℤ⟦X⟧} {n : ℕ}
    (ha : PowerSeries.coeff 0 a = 0)
    (hfg : ∀ k < n, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    PowerSeries.coeff n (a * (f - g)) = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i a * PowerSeries.coeff j (f - g))]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases Nat.eq_zero_or_pos i with h0 | hi_pos
  · rw [h0, ha, zero_mul]
  · rw [map_sub, hfg (n - i) (by omega), sub_self, mul_zero]

private theorem coeff_p1_mul_sub {a f g : ℤ⟦X⟧} {n : ℕ}
    (hfg : ∀ k < n, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    PowerSeries.coeff n (a * (f - g)) =
      PowerSeries.coeff 0 a * (PowerSeries.coeff n f - PowerSeries.coeff n g) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i a * PowerSeries.coeff j (f - g)),
    Finset.sum_eq_single 0]
  · simp
  · intro i hi hne
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_pos : 0 < i := Nat.pos_of_ne_zero hne
    rw [map_sub, hfg (n - i) (by omega), sub_self, mul_zero]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hmem

/-- Every initial coefficient `n < 30` of `sumAreaF ℕ {2, 1, 0, -1, -2}` matches
`sumArea21012Init`. -/
theorem coeff_sumAreaF_21012_eq (n : Fin 30) :
    ∑ w : GenDyckWalk {2, 1, 0, -1, -2} n.1 0 0, w.area =
      sumArea21012Init[n.1]'(Nat.lt_of_lt_of_eq n.isLt sumArea21012Init_length.symm) := by
  set F : ℤ⟦X⟧ := sumAreaF ℤ {2, 1, 0, -1, -2}
  set F0 : ℤ⟦X⟧ := seriesOfList sumArea21012InitInt
  have hF_eq : sumAreaPoly21012 (PowerSeries.X : ℤ⟦X⟧) F = 0 := by
    refine PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
    have hmap : (sumAreaPoly21012 (PowerSeries.X : ℤ⟦X⟧) F).map (Int.castRingHom ℚ) =
        sumAreaPoly21012 (PowerSeries.X : ℚ⟦X⟧) (sumAreaF ℚ {2, 1, 0, -1, -2}) := by
      rw [sumAreaPoly21012_def, sumAreaPoly21012_def]
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
        sumAreaF_map, F]
    rw [hmap, map_zero, sumAreaPoly21012_sumAreaF_21012]
  have hcoeff : ∀ k < 30, PowerSeries.coeff k F = PowerSeries.coeff k F0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind m ih =>
      have hprev : ∀ j < m, PowerSeries.coeff j F = PowerSeries.coeff j F0 :=
        fun j hj ↦ ih j hj (lt_trans hj hk)
      have hsub : PowerSeries.coeff m (sumAreaPoly21012 PowerSeries.X F) -
          PowerSeries.coeff m (sumAreaPoly21012 PowerSeries.X F0) = 0 := by
        rw [hF_eq, map_zero, coeff_sumAreaPoly21012_init_zero hk, sub_zero]
      have hdiff : sumAreaPoly21012 (PowerSeries.X : ℤ⟦X⟧) F -
          sumAreaPoly21012 (PowerSeries.X : ℤ⟦X⟧) F0 =
          seriesOfList p1List * (F - F0) + seriesOfList p2List * (F ^ 2 - F0 ^ 2) +
            seriesOfList p3List * (F ^ 3 - F0 ^ 3) + seriesOfList p4List * (F ^ 4 - F0 ^ 4) := by
        rw [sumAreaPoly21012_split, sumAreaPoly21012_split]; ring
      have hp1_0 : PowerSeries.coeff 0 (seriesOfList p1List) = -8 := by
        simp [coeff_seriesOfList, p1List, listCoeff]
      have hp2_0 : PowerSeries.coeff 0 (seriesOfList p2List) = 0 := by
        simp [coeff_seriesOfList, p2List, listCoeff]
      have hp3_0 : PowerSeries.coeff 0 (seriesOfList p3List) = 0 := by
        simp [coeff_seriesOfList, p3List, listCoeff]
      have hp4_0 : PowerSeries.coeff 0 (seriesOfList p4List) = 0 := by
        simp [coeff_seriesOfList, p4List, listCoeff]
      rw [← map_sub, hdiff, map_add, map_add, map_add,
        coeff_p1_mul_sub hprev, hp1_0,
        coeff_mul_sub_eq_zero_of_const_zero hp2_0 (coeff_pow_eq_of_lt hprev 2),
        coeff_mul_sub_eq_zero_of_const_zero hp3_0 (coeff_pow_eq_of_lt hprev 3),
        coeff_mul_sub_eq_zero_of_const_zero hp4_0 (coeff_pow_eq_of_lt hprev 4),
        add_zero, add_zero, add_zero] at hsub
      omega
  have hn := hcoeff n.1 n.isLt
  have hlt : n.1 < sumArea21012Init.length :=
    Nat.lt_of_lt_of_eq n.isLt sumArea21012Init_length.symm
  rw [coeff_seriesOfList, sumArea21012InitInt_eq_map, listCoeff, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem hlt] at hn
  simp only [F, coeff_sumAreaF, Option.map_some, Option.getD_some, Int.ofNat_eq_natCast] at hn
  exact_mod_cast hn

/-! ### Algebraicity, D-finiteness, and P-recursiveness -/

private noncomputable def dyckSumAreaGBivar : (ℚ[X])[X] :=
  Polynomial.C (4 * Polynomial.X ^ 2 - 1) * Polynomial.X + Polynomial.C (Polynomial.X ^ 2)

private noncomputable def dyckSumAreaFBivar : (ℚ[X])[X] :=
  Polynomial.C (Polynomial.X ^ 2 * (4 * Polynomial.X ^ 2 - 1) ^ 2) * Polynomial.X ^ 2 -
    Polynomial.C ((4 * Polynomial.X ^ 2 - 1) * (2 * Polynomial.X ^ 2 - 1)) * Polynomial.X +
    Polynomial.C (Polynomial.X ^ 2)

private noncomputable def motzkinSumAreaGBivar : (ℚ[X])[X] :=
  Polynomial.C (3 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1) * Polynomial.X +
    Polynomial.C (Polynomial.X ^ 2)

private noncomputable def motzkinSumAreaFBivar : (ℚ[X])[X] :=
  Polynomial.C (Polynomial.X ^ 2 * (3 * Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2) *
      Polynomial.X ^ 2 -
    Polynomial.C ((3 * Polynomial.X - 1) * (Polynomial.X + 1) *
      (Polynomial.X ^ 2 + 2 * Polynomial.X - 1)) * Polynomial.X +
    Polynomial.C (Polynomial.X ^ 2)

private noncomputable def sumAreaBivar21012 : (ℚ[X])[X] :=
  Polynomial.C (Polynomial.X ^ 2 * (775 * Polynomial.X ^ 4 - 1460 * Polynomial.X ^ 3 +
      1006 * Polynomial.X ^ 2 - 264 * Polynomial.X + 24)) +
    Polynomial.C ((Polynomial.X - 1) * (5 * Polynomial.X - 1) *
      (425 * Polynomial.X ^ 6 - 1520 * Polynomial.X ^ 5 + 1527 * Polynomial.X ^ 4 -
        68 * Polynomial.X ^ 3 - 282 * Polynomial.X ^ 2 + 88 * Polynomial.X - 8)) * Polynomial.X -
    Polynomial.C (Polynomial.X * (150 * Polynomial.X ^ 5 + 540 * Polynomial.X ^ 4 -
      889 * Polynomial.X ^ 3 - 240 * Polynomial.X ^ 2 + 228 * Polynomial.X - 32) *
      (Polynomial.X - 1) ^ 2 * (5 * Polynomial.X - 1) ^ 2) * Polynomial.X ^ 2 -
    Polynomial.C (2 * Polynomial.X ^ 2 * (5 * Polynomial.X + 4) *
      (5 * Polynomial.X ^ 3 - Polynomial.X ^ 2 - 17 * Polynomial.X + 4) *
      (Polynomial.X - 1) ^ 3 * (5 * Polynomial.X - 1) ^ 3) * Polynomial.X ^ 3 +
    Polynomial.C (Polynomial.X ^ 4 * (5 * Polynomial.X + 4) ^ 2 *
      (Polynomial.X - 1) ^ 4 * (5 * Polynomial.X - 1) ^ 4) * Polynomial.X ^ 4

private theorem algebraMap_ratPoly_X_eval :
    algebraMap ℚ[X] ℚ⟦X⟧ Polynomial.X = (PowerSeries.X : ℚ⟦X⟧) := by
  rw [PowerSeries.algebraMap_apply', Polynomial.coe_X, PowerSeries.map_X]

private theorem coeff_zero_C_mul_X_pow {A : Type*} [Semiring A] (q : A) {k : ℕ}
    (hk : 0 < k) : (Polynomial.C q * Polynomial.X ^ k).coeff 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ, ← mul_assoc, Polynomial.coeff_mul_X_zero]

/-- `sumAreaG ℚ {1, -1}` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_sumAreaG_dyck : IsAlgebraic ℚ[X] (sumAreaG ℚ {1, -1}) := by
  refine ⟨dyckSumAreaGBivar, fun h0 ↦ ?_, ?_⟩
  · have h := congrArg (fun P : (ℚ[X])[X] ↦ (P.coeff 0).coeff 2) h0
    simp only [dyckSumAreaGBivar, Polynomial.coeff_add, Polynomial.coeff_mul_X_zero,
      Polynomial.coeff_C_zero, Polynomial.coeff_zero, zero_add] at h
    simp [Polynomial.coeff_X_pow] at h
  · simp only [dyckSumAreaGBivar, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_ratPoly_X_eval]
    exact strict_dyck_sumAreaG_eq ℚ

/-- `sumAreaG ℚ {1, -1}` is D-finite over `ℚ`. -/
theorem isDFinite_sumAreaG_dyck : PowerSeries.IsDFinite ℚ (sumAreaG ℚ {1, -1}) :=
  PowerSeries.isDFinite_of_isAlgebraic isAlgebraic_sumAreaG_dyck

/-- `sumAreaF ℚ {1, -1}` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_sumAreaF_dyck : IsAlgebraic ℚ[X] (sumAreaF ℚ {1, -1}) := by
  refine ⟨dyckSumAreaFBivar, fun h0 ↦ ?_, ?_⟩
  · have h := congrArg (fun P : (ℚ[X])[X] ↦ (P.coeff 0).coeff 2) h0
    simp only [dyckSumAreaFBivar, Polynomial.coeff_add, Polynomial.coeff_sub,
      coeff_zero_C_mul_X_pow _ (by omega : 0 < 2), Polynomial.coeff_mul_X_zero,
      Polynomial.coeff_C_zero, Polynomial.coeff_zero, sub_self, zero_add] at h
    simp [Polynomial.coeff_X_pow] at h
  · simp only [dyckSumAreaFBivar, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_ratPoly_X_eval]
    linear_combination dyck_sumAreaF_eq ℚ

/-- `sumAreaF ℚ {1, -1}` is D-finite over `ℚ`. -/
theorem isDFinite_sumAreaF_dyck : PowerSeries.IsDFinite ℚ (sumAreaF ℚ {1, -1}) :=
  PowerSeries.isDFinite_of_isAlgebraic isAlgebraic_sumAreaF_dyck

/-- The classical Dyck sum-of-areas sequence is P-recursive over `ℚ`. -/
theorem exists_pRecursive_sumAreaF_dyck :
    ∃ (r : ℕ) (q : Fin (r + 1) → ℚ[X]), q (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin (r + 1),
        (q i).eval (n : ℚ) * (∑ w : GenDyckWalk {1, -1} (n + i) 0 0, (w.area : ℚ)) = 0 := by
  obtain ⟨r, q, hqr, hrec⟩ := PowerSeries.isDFinite_iff_pRecursive.mp isDFinite_sumAreaF_dyck
  exact ⟨r, q, hqr, fun n ↦ by simpa [smul_eq_mul, coeff_sumAreaF] using hrec n⟩

/-- `sumAreaG ℚ {1, 0, -1}` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_sumAreaG_motzkin : IsAlgebraic ℚ[X] (sumAreaG ℚ {1, 0, -1}) := by
  refine ⟨motzkinSumAreaGBivar, fun h0 ↦ ?_, ?_⟩
  · have h := congrArg (fun P : (ℚ[X])[X] ↦ (P.coeff 0).coeff 2) h0
    simp only [motzkinSumAreaGBivar, Polynomial.coeff_add, Polynomial.coeff_mul_X_zero,
      Polynomial.coeff_C_zero, Polynomial.coeff_zero, zero_add] at h
    simp [Polynomial.coeff_X_pow] at h
  · simp only [motzkinSumAreaGBivar, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_ratPoly_X_eval]
    exact strict_motzkin_sumAreaG_eq ℚ

/-- `sumAreaG ℚ {1, 0, -1}` is D-finite over `ℚ`. -/
theorem isDFinite_sumAreaG_motzkin : PowerSeries.IsDFinite ℚ (sumAreaG ℚ {1, 0, -1}) :=
  PowerSeries.isDFinite_of_isAlgebraic isAlgebraic_sumAreaG_motzkin

/-- `sumAreaF ℚ {1, 0, -1}` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_sumAreaF_motzkin : IsAlgebraic ℚ[X] (sumAreaF ℚ {1, 0, -1}) := by
  refine ⟨motzkinSumAreaFBivar, fun h0 ↦ ?_, ?_⟩
  · have h := congrArg (fun P : (ℚ[X])[X] ↦ (P.coeff 0).coeff 2) h0
    simp only [motzkinSumAreaFBivar, Polynomial.coeff_add, Polynomial.coeff_sub,
      coeff_zero_C_mul_X_pow _ (by omega : 0 < 2), Polynomial.coeff_mul_X_zero,
      Polynomial.coeff_C_zero, Polynomial.coeff_zero, sub_self, zero_add] at h
    simp [Polynomial.coeff_X_pow] at h
  · simp only [motzkinSumAreaFBivar, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_ratPoly_X_eval]
    linear_combination motzkin_sumAreaF_eq ℚ

/-- `sumAreaF ℚ {1, 0, -1}` is D-finite over `ℚ`. -/
theorem isDFinite_sumAreaF_motzkin : PowerSeries.IsDFinite ℚ (sumAreaF ℚ {1, 0, -1}) :=
  PowerSeries.isDFinite_of_isAlgebraic isAlgebraic_sumAreaF_motzkin

/-- The Motzkin sum-of-areas sequence is P-recursive over `ℚ`. -/
theorem exists_pRecursive_sumAreaF_motzkin :
    ∃ (r : ℕ) (q : Fin (r + 1) → ℚ[X]), q (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin (r + 1),
        (q i).eval (n : ℚ) * (∑ w : GenDyckWalk {1, 0, -1} (n + i) 0 0, (w.area : ℚ)) = 0 := by
  obtain ⟨r, q, hqr, hrec⟩ := PowerSeries.isDFinite_iff_pRecursive.mp isDFinite_sumAreaF_motzkin
  exact ⟨r, q, hqr, fun n ↦ by simpa [smul_eq_mul, coeff_sumAreaF] using hrec n⟩

/-- `sumAreaF ℚ {2, 1, 0, -1, -2}` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_sumAreaF_21012 : IsAlgebraic ℚ[X] (sumAreaF ℚ {2, 1, 0, -1, -2}) := by
  refine ⟨sumAreaBivar21012, fun h0 ↦ ?_, ?_⟩
  · have h := congrArg (fun P : (ℚ[X])[X] ↦ (P.coeff 0).coeff 2) h0
    simp only [sumAreaBivar21012, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_zero, Polynomial.coeff_mul_X_zero,
      coeff_zero_C_mul_X_pow _ (by omega : 0 < 2),
      coeff_zero_C_mul_X_pow _ (by omega : 0 < 3),
      coeff_zero_C_mul_X_pow _ (by omega : 0 < 4),
      Polynomial.coeff_zero, add_zero, sub_zero] at h
    rw [Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero_eq_eval_zero] at h
    simp at h
  · simp only [sumAreaBivar21012, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_ratPoly_X_eval]
    simpa only [sumAreaPoly21012_def] using sumAreaPoly21012_sumAreaF_21012

/-- `sumAreaF ℚ {2, 1, 0, -1, -2}` is D-finite over `ℚ`. -/
theorem isDFinite_sumAreaF_21012 : PowerSeries.IsDFinite ℚ (sumAreaF ℚ {2, 1, 0, -1, -2}) :=
  PowerSeries.isDFinite_of_isAlgebraic isAlgebraic_sumAreaF_21012

/-- The `{2, 1, 0, -1, -2}` sum-of-areas sequence is P-recursive over `ℚ`. -/
theorem exists_pRecursive_sumAreaF_21012 :
    ∃ (r : ℕ) (q : Fin (r + 1) → ℚ[X]), q (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin (r + 1),
        (q i).eval (n : ℚ) *
          (∑ w : GenDyckWalk {2, 1, 0, -1, -2} (n + i) 0 0, (w.area : ℚ)) = 0 := by
  obtain ⟨r, q, hqr, hrec⟩ := PowerSeries.isDFinite_iff_pRecursive.mp isDFinite_sumAreaF_21012
  exact ⟨r, q, hqr, fun n ↦ by simpa [smul_eq_mul, coeff_sumAreaF] using hrec n⟩

end Papers.arxiv_2305_09030
