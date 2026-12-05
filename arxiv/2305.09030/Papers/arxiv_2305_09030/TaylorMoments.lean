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

public import PaperLib.RingTheory.Derivation.JacobianAlgebraic
public import PaperLib.RingTheory.PowerSeries.DFinite
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2305_09030.AreaFunctional
public import Papers.arxiv_2305_09030.StraightEnumeration

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Taylor Expansions Around `q = 1`, Area Power Moments, Algebraicity, and D-Finiteness

Formalizes the `q = 1 + Y` (`u = (1 + Y)^{1/2}`) Taylor-moment reduction for generalized Dyck
walk area generating functions (`main.tex`, `arXiv:2305.09030`,
lines 224–265, 571–581, and 681–682):
1. `swapPowerSeries`, `qShift`, `rescaleOneAddY`, `simpleLemma`, and `coeff_rescaleOneAddY`.
2. `uSeries`, `evalU`, `areaFTaylorSeries`, `areaGTaylorSeries`, `taylorF`, `taylorG`, `Y = 0`
   specializations to `straightF`/`straightG`, and the eight lifted functional equations.
3. `areaPowerMoment`, `eulerQDeriv`, Stirling conversion to `taylorF`, and `eulerOneAddY`.
4. `taylorSol`, `taylorSol_mem_adjoin`, algebraicity, D-finiteness, and P-recursiveness.
-/

public section

namespace Papers.arxiv_2305_09030

open Finset
open scoped Polynomial PowerSeries LaurentSeries

/-! ### Part 1: Bivariate variable swap, `qShift`, `rescaleOneAddY`, and Simple Lemma -/

/-- Ring automorphism of `(R⟦X⟧)⟦X⟧` swapping the outer and inner power-series variables. -/
noncomputable def swapPowerSeries (R : Type*) [Semiring R] : (R⟦X⟧)⟦X⟧ ≃+* (R⟦X⟧)⟦X⟧ where
  toFun F := PowerSeries.mk fun j ↦ PowerSeries.mk fun i ↦
    PowerSeries.coeff j (PowerSeries.coeff i F)
  invFun F := PowerSeries.mk fun j ↦ PowerSeries.mk fun i ↦
    PowerSeries.coeff j (PowerSeries.coeff i F)
  left_inv F := by ext i j; simp only [PowerSeries.coeff_mk]
  right_inv F := by ext i j; simp only [PowerSeries.coeff_mk]
  map_mul' F G := by
    ext j i; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum]
    rw [Finset.sum_comm]
  map_add' F G := by ext j i; simp only [PowerSeries.coeff_mk, map_add]

/-- Unfolding formula for `swapPowerSeries`. -/
theorem swapPowerSeries_apply (R : Type*) [Semiring R] (F : (R⟦X⟧)⟦X⟧) :
    swapPowerSeries R F = PowerSeries.mk fun j ↦ PowerSeries.mk fun i ↦
      PowerSeries.coeff j (PowerSeries.coeff i F) := by rfl

/-- Outer coefficient extraction for `swapPowerSeries`. -/
theorem coeff_swapPowerSeries (R : Type*) [Semiring R] (F : (R⟦X⟧)⟦X⟧) (j : ℕ) :
    PowerSeries.coeff j (swapPowerSeries R F) =
      PowerSeries.mk fun i ↦ PowerSeries.coeff j (PowerSeries.coeff i F) := by
  rw [swapPowerSeries_apply, PowerSeries.coeff_mk]

@[simp] theorem coeff_coeff_swapPowerSeries (R : Type*) [Semiring R] (F : (R⟦X⟧)⟦X⟧)
    (i j : ℕ) : PowerSeries.coeff i (PowerSeries.coeff j (swapPowerSeries R F)) =
      PowerSeries.coeff j (PowerSeries.coeff i F) := by
  rw [coeff_swapPowerSeries, PowerSeries.coeff_mk]

@[simp] theorem swapPowerSeries_symm_apply (R : Type*) [Semiring R] (F : (R⟦X⟧)⟦X⟧) :
    (swapPowerSeries R).symm F = swapPowerSeries R F := by rfl

@[simp] theorem swapPowerSeries_swapPowerSeries (R : Type*) [Semiring R] (F : (R⟦X⟧)⟦X⟧) :
    swapPowerSeries R (swapPowerSeries R F) = F := by ext i j; simp

@[simp] theorem swapPowerSeries_C_map (R : Type*) [Semiring R] (f : R⟦X⟧) :
    swapPowerSeries R (PowerSeries.map PowerSeries.C f) = PowerSeries.C f := by
  ext j i; simp [PowerSeries.coeff_C]; split_ifs <;> simp

@[simp] theorem swapPowerSeries_C (R : Type*) [Semiring R] (p : R⟦X⟧) :
    swapPowerSeries R (PowerSeries.C p) = PowerSeries.map PowerSeries.C p := by
  ext j i; simp [PowerSeries.coeff_C]; split_ifs <;> simp

@[simp] theorem swapPowerSeries_X (R : Type*) [Semiring R] :
    swapPowerSeries R (PowerSeries.X : (R⟦X⟧)⟦X⟧) = PowerSeries.C (PowerSeries.X : R⟦X⟧) := by
  simpa using swapPowerSeries_C_map R (PowerSeries.X : R⟦X⟧)

/-- The ring homomorphism sending `f(t) : R⟦X⟧` to `f((1 + Y) t) : (R⟦X⟧)⟦X⟧`. -/
noncomputable def qShift (R : Type*) [CommSemiring R] : R⟦X⟧ →+* (R⟦X⟧)⟦X⟧ :=
  (swapPowerSeries R).toRingHom.comp
    ((PowerSeries.rescale (1 + PowerSeries.X)).comp (PowerSeries.map PowerSeries.C))

/-- Unfolding formula for `qShift`. -/
theorem qShift_def (R : Type*) [CommSemiring R] (f : R⟦X⟧) : qShift R f =
    swapPowerSeries R ((PowerSeries.map PowerSeries.C f).rescale (1 + PowerSeries.X)) := by rfl

private theorem coeff_one_add_X_pow (R : Type*) [CommSemiring R] (m r : ℕ) :
    PowerSeries.coeff r ((1 + PowerSeries.X : R⟦X⟧) ^ m) = (m.choose r : R) := by
  rw [show (1 + PowerSeries.X : R⟦X⟧) ^ m =
      (((1 + Polynomial.X : Polynomial R) ^ m : Polynomial R) : R⟦X⟧) by simp,
    Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

@[simp] theorem coeff_coeff_qShift (R : Type*) [CommSemiring R] (f : R⟦X⟧) (r i : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff r (qShift R f)) =
      (i.choose r : R) * PowerSeries.coeff i f := by
  rw [qShift_def, coeff_coeff_swapPowerSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
    ← mul_comm (PowerSeries.C (PowerSeries.coeff i f)), PowerSeries.coeff_C_mul,
    coeff_one_add_X_pow, mul_comm]

/-- **Simple Lemma (`main.tex` L253–256)**: `[Y^r] f((1 + Y) t) = (r!)⁻¹ • (t^r (d/dt)^r f)`. -/
theorem simpleLemma {R : Type*} [CommRing R] [Algebra ℚ R] (f : R⟦X⟧) (r : ℕ) :
    PowerSeries.coeff r (qShift R f) =
      ((r.factorial : ℚ)⁻¹ : ℚ) • (PowerSeries.X ^ r * (PowerSeries.derivative)^[r] f) := by
  ext i
  rw [coeff_coeff_qShift, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul_iterate_derivative,
    Algebra.smul_def, Nat.descFactorial_eq_factorial_mul_choose]
  have hfac : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hrat : (r.factorial : ℚ)⁻¹ * ((r.factorial * i.choose r : ℕ) : ℚ) = (i.choose r : ℚ) := by
    push_cast; rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  rw [show (i.choose r : R) = algebraMap ℚ R (i.choose r : ℚ) by simp, ← hrat, map_mul,
    map_natCast, mul_assoc]

/-- The bivariate rescaling homomorphism `F(t, Y) ↦ F((1 + Y) t, Y)` on `(R⟦X⟧)⟦X⟧`. -/
noncomputable def rescaleOneAddY (R : Type*) [CommSemiring R] : (R⟦X⟧)⟦X⟧ →+* (R⟦X⟧)⟦X⟧ :=
  (swapPowerSeries R).toRingHom.comp
    ((PowerSeries.rescale (1 + PowerSeries.X)).comp (swapPowerSeries R).symm.toRingHom)

/-- Unfolding formula for `rescaleOneAddY`. -/
theorem rescaleOneAddY_def (R : Type*) [CommSemiring R] (F : (R⟦X⟧)⟦X⟧) : rescaleOneAddY R F =
    swapPowerSeries R (((swapPowerSeries R).symm F).rescale (1 + PowerSeries.X)) := by rfl

@[simp] theorem rescaleOneAddY_C (R : Type*) [CommSemiring R] (f : R⟦X⟧) :
    rescaleOneAddY R (PowerSeries.C f) = qShift R f := by
  rw [rescaleOneAddY_def, swapPowerSeries_symm_apply, swapPowerSeries_C, qShift_def]

private theorem rescale_C {A : Type*} [CommSemiring A] (a c : A) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by ext n; cases n <;> simp

@[simp] theorem rescaleOneAddY_X (R : Type*) [CommSemiring R] :
    rescaleOneAddY R (PowerSeries.X : (R⟦X⟧)⟦X⟧) = PowerSeries.X := by
  simp [rescaleOneAddY_def, rescale_C, PowerSeries.map_X]

@[simp] theorem coeff_coeff_rescaleOneAddY (R : Type*) [CommSemiring R] (F : (R⟦X⟧)⟦X⟧)
    (k i : ℕ) : PowerSeries.coeff i (PowerSeries.coeff k (rescaleOneAddY R F)) =
      ∑ r ∈ Finset.range (k + 1),
        (i.choose r : R) * PowerSeries.coeff i (PowerSeries.coeff (k - r) F) := by
  rw [rescaleOneAddY_def, coeff_coeff_swapPowerSeries, PowerSeries.coeff_rescale,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [coeff_one_add_X_pow, swapPowerSeries_symm_apply, coeff_coeff_swapPowerSeries]

/-- Coefficient extraction `[Y^k] (rescaleOneAddY R F)` via Simple Lemma (`main.tex` L253–256). -/
theorem coeff_rescaleOneAddY {R : Type*} [CommRing R] [Algebra ℚ R] (F : (R⟦X⟧)⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (rescaleOneAddY R F) = ∑ r ∈ Finset.range (k + 1),
      ((r.factorial : ℚ)⁻¹ : ℚ) •
        (PowerSeries.X ^ r * (PowerSeries.derivative)^[r] (PowerSeries.coeff (k - r) F)) := by
  ext i; rw [coeff_coeff_rescaleOneAddY, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [← simpleLemma (PowerSeries.coeff (k - r) F) r, coeff_coeff_qShift]

/-! ### Part 2: Taylor expansion around `q = 1` and lifted functional equations -/

/-- Canonical formal square root `u = (1 + Y)^{1/2}` in `ℚ⟦X⟧` with constant coefficient `1`. -/
noncomputable def uSeries : ℚ⟦X⟧ := PowerSeries.posSqrt (1 + PowerSeries.X)

/-- Unfolding formula for `uSeries`. -/
theorem uSeries_def : uSeries = PowerSeries.posSqrt (1 + PowerSeries.X) := by rfl

@[simp] theorem constantCoeff_uSeries : PowerSeries.constantCoeff uSeries = 1 :=
  PowerSeries.constantCoeff_posSqrt _

@[simp] theorem coeff_zero_uSeries : PowerSeries.coeff 0 uSeries = 1 :=
  PowerSeries.coeff_zero_posSqrt _

@[simp] theorem uSeries_sq : uSeries ^ 2 = 1 + PowerSeries.X := PowerSeries.posSqrt_sq (by simp)

/-- Evaluation homomorphism sending `u = Polynomial.X` to `uSeries = (1 + Y)^{1/2} ∈ ℚ⟦X⟧`. -/
noncomputable def evalU : Polynomial ℚ →+* ℚ⟦X⟧ := Polynomial.eval₂RingHom PowerSeries.C uSeries

/-- Unfolding formula for `evalU`. -/
theorem evalU_def : evalU = Polynomial.eval₂RingHom PowerSeries.C uSeries := by rfl

@[simp] theorem evalU_X : evalU Polynomial.X = uSeries := Polynomial.eval₂_X PowerSeries.C uSeries

@[simp] theorem evalU_C (c : ℚ) : evalU (Polynomial.C c) = PowerSeries.C c :=
  Polynomial.eval₂_C PowerSeries.C uSeries

/-- `evalU` sends `u ^ 2 = q` to `1 + Y`. -/
theorem evalU_X_sq : evalU (Polynomial.X ^ 2) = 1 + PowerSeries.X := by
  rw [map_pow, evalU_X, uSeries_sq]

@[simp] theorem constantCoeff_evalU (p : Polynomial ℚ) :
    PowerSeries.constantCoeff (evalU p) = p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial, PowerSeries.constantCoeff_C]

/-- Taylor series around `q = 1` (`Y = q - 1`) of `areaF ℚ S a b` in `(ℚ⟦X⟧)⟦X⟧`. -/
noncomputable def areaFTaylorSeries (S : Finset ℤ) (a b : ℕ) : (ℚ⟦X⟧)⟦X⟧ :=
  swapPowerSeries ℚ ((areaF ℚ S a b).map evalU)

/-- Unfolding formula for `areaFTaylorSeries`. -/
theorem areaFTaylorSeries_def (S : Finset ℤ) (a b : ℕ) :
    areaFTaylorSeries S a b = swapPowerSeries ℚ ((areaF ℚ S a b).map evalU) := by rfl

/-- Taylor series around `q = 1` (`Y = q - 1`) of `areaG ℚ S a b` in `(ℚ⟦X⟧)⟦X⟧`. -/
noncomputable def areaGTaylorSeries (S : Finset ℤ) (a b : ℕ) : (ℚ⟦X⟧)⟦X⟧ :=
  swapPowerSeries ℚ ((areaG ℚ S a b).map evalU)

/-- Unfolding formula for `areaGTaylorSeries`. -/
theorem areaGTaylorSeries_def (S : Finset ℤ) (a b : ℕ) :
    areaGTaylorSeries S a b = swapPowerSeries ℚ ((areaG ℚ S a b).map evalU) := by rfl

@[simp] theorem areaGTaylorSeries_of_pos (S : Finset ℤ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    areaGTaylorSeries S a b = 0 := by
  rw [areaGTaylorSeries_def, areaG_of_pos ℚ S ha hb, map_zero, map_zero]

/-- The `k`-th Taylor coefficient `f[a, b, k](t) ∈ ℚ⟦X⟧` around `q = 1` (`main.tex` L239). -/
noncomputable def taylorF (S : Finset ℤ) (a b k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.coeff k (areaFTaylorSeries S a b)

/-- Unfolding formula for `taylorF`. -/
theorem taylorF_def (S : Finset ℤ) (a b k : ℕ) :
    taylorF S a b k = PowerSeries.coeff k (areaFTaylorSeries S a b) := by rfl

/-- The `k`-th Taylor coefficient `g[a, b, k](t) ∈ ℚ⟦X⟧` around `q = 1` (`main.tex` L236). -/
noncomputable def taylorG (S : Finset ℤ) (a b k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.coeff k (areaGTaylorSeries S a b)

/-- Unfolding formula for `taylorG`. -/
theorem taylorG_def (S : Finset ℤ) (a b k : ℕ) :
    taylorG S a b k = PowerSeries.coeff k (areaGTaylorSeries S a b) := by rfl

@[simp] theorem taylorG_of_pos (S : Finset ℤ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    taylorG S a b k = 0 := by rw [taylorG_def, areaGTaylorSeries_of_pos S ha hb, map_zero]

@[simp] theorem coeff_taylorF (S : Finset ℤ) (a b k n : ℕ) :
    PowerSeries.coeff n (taylorF S a b k) =
      ∑ w : GenDyckWalk S n a b, PowerSeries.coeff k (uSeries ^ w.twiceArea) := by
  simp [taylorF_def, areaFTaylorSeries_def]

/-- For `a = b = 0`, `[t^n] taylorF S 0 0 k = ∑ w, Nat.choose w.area k`. -/
theorem coeff_taylorF_zero_zero (S : Finset ℤ) (k n : ℕ) :
    PowerSeries.coeff n (taylorF S 0 0 k) =
      ∑ w : GenDyckWalk S n 0 0, (Nat.choose w.area k : ℚ) := by
  rw [coeff_taylorF]; exact Finset.sum_congr rfl fun w _ ↦ by
    rw [← w.two_mul_area, pow_mul, uSeries_sq, coeff_one_add_X_pow]

/-- `[t^n] taylorF S 0 0 1` is the sum of areas (`main.tex` L263). -/
theorem coeff_taylorF_zero_zero_one (S : Finset ℤ) (n : ℕ) :
    PowerSeries.coeff n (taylorF S 0 0 1) = ∑ w : GenDyckWalk S n 0 0, (w.area : ℚ) := by
  rw [coeff_taylorF_zero_zero]; simp

@[simp] theorem coeff_taylorG_of_not (S : Finset ℤ) {a b : ℕ} (h : ¬(0 < a ∧ 0 < b)) (k n : ℕ) :
    PowerSeries.coeff n (taylorG S a b k) =
      ∑ w : StrictGenDyckWalk S n a b, PowerSeries.coeff k (uSeries ^ w.1.twiceArea) := by
  simp [taylorG_def, areaGTaylorSeries_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

/-- At `k = 0`, `taylorF S a b 0` recovers `straightF ℚ S a b` (`main.tex` L242). -/
@[simp] theorem taylorF_zero (S : Finset ℤ) (a b : ℕ) : taylorF S a b 0 = straightF ℚ S a b := by
  ext n; rw [coeff_taylorF, coeff_straightF, Fintype.card_eq_sum_ones]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

/-- At `k = 0`, `taylorG S a b 0` recovers `straightG ℚ S a b`. -/
@[simp] theorem taylorG_zero (S : Finset ℤ) (a b : ℕ) : taylorG S a b 0 = straightG ℚ S a b := by
  by_cases h : 0 < a ∧ 0 < b
  · rw [taylorG_of_pos S h.1 h.2 0, straightG_of_pos ℚ S h.1 h.2]
  · ext n; rw [coeff_taylorG_of_not S h 0 n, coeff_straightG_of_not ℚ S h n,
      Fintype.card_eq_sum_ones]; simp [PowerSeries.coeff_zero_eq_constantCoeff]

/-- Substituting `q ↦ 1 + Y` in `areaF00 ℚ S` agrees with `areaFTaylorSeries S 0 0`. -/
theorem areaFTaylorSeries_zero_zero_eq (S : Finset ℤ) :
    swapPowerSeries ℚ ((areaF00 ℚ S).map
        (Polynomial.eval₂RingHom PowerSeries.C (1 + PowerSeries.X))) =
      areaFTaylorSeries S 0 0 := by
  have heval : evalU.comp (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)) =
      Polynomial.eval₂RingHom PowerSeries.C (1 + PowerSeries.X) :=
    Polynomial.ringHom_ext (fun _ ↦ by simp) (by simp [evalU_X_sq])
  have hm := congrFun (congrArg DFunLike.coe (PowerSeries.map_comp
    (f := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)) (g := evalU))) (areaF00 ℚ S)
  dsimp only [RingHom.coe_comp, Function.comp_def] at hm
  rw [areaFTaylorSeries_def, ← map_areaF00_eq_areaF ℚ S, ← hm, heval]

private theorem map_evalU_rescale_X_sq (f : (Polynomial ℚ)⟦X⟧) :
    swapPowerSeries ℚ ((f.rescale (Polynomial.X ^ 2)).map evalU) =
      rescaleOneAddY ℚ (swapPowerSeries ℚ (f.map evalU)) := by
  rw [rescaleOneAddY_def, swapPowerSeries_symm_apply, swapPowerSeries_swapPowerSeries,
    ← PowerSeries.rescale_map, evalU_X_sq]

/-- Lifted functional equation for `areaFTaylorSeries` when `0 < a` and `0 < b`. -/
theorem areaFTaylorSeries_eq_pos_pos (S : Finset ℤ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    areaFTaylorSeries S a b = areaGTaylorSeries S a 0 * areaFTaylorSeries S 0 b +
      rescaleOneAddY ℚ (areaFTaylorSeries S (a - 1) (b - 1)) := by
  simpa only [map_add, map_mul, ← areaFTaylorSeries_def, ← areaGTaylorSeries_def,
    map_evalU_rescale_X_sq] using
    congrArg (fun f ↦ swapPowerSeries ℚ (f.map evalU)) (areaF_eq_pos_pos ℚ S ha hb)

/-- Lifted functional equation for `areaFTaylorSeries` when `0 < a` and `b = 0`. -/
theorem areaFTaylorSeries_eq_pos_zero (S : Finset ℤ) {a : ℕ} (ha : 0 < a) :
    areaFTaylorSeries S a 0 = areaGTaylorSeries S a 0 * areaFTaylorSeries S 0 0 := by
  simpa only [map_mul, ← areaFTaylorSeries_def, ← areaGTaylorSeries_def] using
    congrArg (fun f ↦ swapPowerSeries ℚ (f.map evalU)) (areaF_eq_pos_zero ℚ S ha)

/-- Lifted functional equation for `areaFTaylorSeries` when `a = 0` and `0 < b`. -/
theorem areaFTaylorSeries_eq_zero_pos (S : Finset ℤ) {b : ℕ} (hb : 0 < b) :
    areaFTaylorSeries S 0 b = areaFTaylorSeries S 0 0 * areaGTaylorSeries S 0 b := by
  simpa only [map_mul, ← areaFTaylorSeries_def, ← areaGTaylorSeries_def] using
    congrArg (fun f ↦ swapPowerSeries ℚ (f.map evalU)) (areaF_eq_zero_pos ℚ S hb)

/-- Lifted functional equation for `areaFTaylorSeries` at `(0, 0)` when `0 ∉ S`. -/
theorem areaFTaylorSeries_eq_zero_zero_not_mem (S : Finset ℤ) (h0 : (0 : ℤ) ∉ S) :
    areaFTaylorSeries S 0 0 = 1 + areaGTaylorSeries S 0 0 * areaFTaylorSeries S 0 0 := by
  simpa only [map_add, map_one, map_mul, ← areaFTaylorSeries_def, ← areaGTaylorSeries_def] using
    congrArg (fun f ↦ swapPowerSeries ℚ (f.map evalU)) (areaF_eq_zero_zero_not_mem ℚ S h0)

/-- Lifted functional equation for `areaFTaylorSeries` at `(0, 0)` when `0 ∈ S`. -/
theorem areaFTaylorSeries_eq_zero_zero_mem (S : Finset ℤ) (h0 : (0 : ℤ) ∈ S) :
    areaFTaylorSeries S 0 0 = 1 + PowerSeries.C PowerSeries.X * areaFTaylorSeries S 0 0 +
      areaGTaylorSeries S 0 0 * areaFTaylorSeries S 0 0 := by
  simpa only [map_add, map_one, map_mul, PowerSeries.map_X, swapPowerSeries_X,
    ← areaFTaylorSeries_def, ← areaGTaylorSeries_def] using
    congrArg (fun f ↦ swapPowerSeries ℚ (f.map evalU)) (areaF_eq_zero_zero_mem ℚ S h0)

/-- Lifted functional equation for `areaGTaylorSeries` when `a = 0` and `0 < b`. -/
theorem areaGTaylorSeries_eq_zero_pos (S : Finset ℤ) {b : ℕ} (hb : 0 < b) :
    areaGTaylorSeries S 0 b = PowerSeries.C PowerSeries.X * ∑ i ∈ posSteps S,
      PowerSeries.map PowerSeries.C (uSeries ^ i.toNat) *
        rescaleOneAddY ℚ (areaFTaylorSeries S (i.toNat - 1) (b - 1)) := by
  simpa only [map_mul, map_sum, PowerSeries.map_X, swapPowerSeries_X, PowerSeries.map_C,
    map_pow, evalU_X, swapPowerSeries_C, ← areaFTaylorSeries_def, ← areaGTaylorSeries_def,
    map_evalU_rescale_X_sq] using
    congrArg (fun f ↦ swapPowerSeries ℚ (f.map evalU)) (areaG_eq_zero_pos ℚ S hb)

/-- Lifted functional equation for `areaGTaylorSeries` when `0 < a` and `b = 0`. -/
theorem areaGTaylorSeries_eq_pos_zero (S : Finset ℤ) {a : ℕ} (ha : 0 < a) :
    areaGTaylorSeries S a 0 = PowerSeries.C PowerSeries.X * ∑ j ∈ negSteps S,
      PowerSeries.map PowerSeries.C (uSeries ^ (-j).toNat) *
        rescaleOneAddY ℚ (areaFTaylorSeries S (a - 1) ((-j).toNat - 1)) := by
  simpa only [map_mul, map_sum, PowerSeries.map_X, swapPowerSeries_X, PowerSeries.map_C,
    map_pow, evalU_X, swapPowerSeries_C, ← areaFTaylorSeries_def, ← areaGTaylorSeries_def,
    map_evalU_rescale_X_sq] using
    congrArg (fun f ↦ swapPowerSeries ℚ (f.map evalU)) (areaG_eq_pos_zero ℚ S ha)

/-- Lifted functional equation for `areaGTaylorSeries` at `(0, 0)`. -/
theorem areaGTaylorSeries_eq_zero_zero (S : Finset ℤ) :
    areaGTaylorSeries S 0 0 = PowerSeries.C (PowerSeries.X ^ 2) *
      ∑ i ∈ posSteps S, ∑ j ∈ negSteps S,
        PowerSeries.map PowerSeries.C (uSeries ^ (i.toNat + (-j).toNat)) *
          rescaleOneAddY ℚ (areaFTaylorSeries S (i.toNat - 1) ((-j).toNat - 1)) := by
  simpa only [map_mul, map_pow, map_sum, PowerSeries.map_X, swapPowerSeries_X,
    PowerSeries.map_C, evalU_X, swapPowerSeries_C, ← areaFTaylorSeries_def,
    ← areaGTaylorSeries_def, map_evalU_rescale_X_sq] using
    congrArg (fun f ↦ swapPowerSeries ℚ (f.map evalU)) (areaG_eq_zero_zero ℚ S)

/-! ### Part 3: Area power moments, Stirling bridge, and Euler operators -/

private theorem iterate_linearMap_sum {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : M →ₗ[ℚ] M) {ι : Type*} (s : Finset ι) (g : ι → M) (r : ℕ) :
    f^[r] (∑ i ∈ s, g i) = ∑ i ∈ s, f^[r] (g i) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [Function.iterate_succ_apply', ih, map_sum]

private theorem iterate_linearMap_eq_smul {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : M →ₗ[ℚ] M) {g : M} {m : ℕ} (hg : f g = (m : ℚ) • g) (r : ℕ) :
    f^[r] g = ((m : ℚ) ^ r) • g := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, hg, smul_smul, pow_succ', mul_comm]

/-- The `r`-th area power moment generating series `∑_{n ≥ 0} (∑ w, w.area ^ r) t ^ n`. -/
noncomputable def areaPowerMoment (R : Type*) [Semiring R] (S : Finset ℤ) (r : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ w : GenDyckWalk S n 0 0, (w.area : R) ^ r

/-- Unfolding formula for `areaPowerMoment`. -/
theorem areaPowerMoment_def (R : Type*) [Semiring R] (S : Finset ℤ) (r : ℕ) :
    areaPowerMoment R S r =
      PowerSeries.mk fun n ↦ ∑ w : GenDyckWalk S n 0 0, (w.area : R) ^ r := by rfl

@[simp] theorem coeff_areaPowerMoment (R : Type*) [Semiring R] (S : Finset ℤ) (r n : ℕ) :
    PowerSeries.coeff n (areaPowerMoment R S r) =
      ∑ w : GenDyckWalk S n 0 0, (w.area : R) ^ r := by
  rw [areaPowerMoment_def, PowerSeries.coeff_mk]

@[simp] theorem areaPowerMoment_zero (R : Type*) [Semiring R] (S : Finset ℤ) :
    areaPowerMoment R S 0 = straightF R S 0 0 := by
  ext n; simp [coeff_areaPowerMoment, coeff_straightF]

/-- The `1`-st area power moment equals `taylorF S 0 0 1` (`main.tex` L263). -/
theorem areaPowerMoment_one (S : Finset ℤ) : areaPowerMoment ℚ S 1 = taylorF S 0 0 1 := by
  ext n; rw [coeff_areaPowerMoment, coeff_taylorF_zero_zero_one]; simp

/-- The Euler operator `q d/dq` on `Polynomial ℚ` (`main.tex` L232). -/
noncomputable def eulerQDeriv (p : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.X * Polynomial.derivative p

/-- Unfolding formula for `eulerQDeriv`. -/
theorem eulerQDeriv_def (p : Polynomial ℚ) :
    eulerQDeriv p = Polynomial.X * Polynomial.derivative p := by rfl

private noncomputable def eulerQDerivLin : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ where
  toFun := eulerQDeriv
  map_add' p q := by simp [eulerQDeriv_def, mul_add]
  map_smul' c p := by simp [eulerQDeriv_def]

private theorem eulerQDerivLin_X_pow (m : ℕ) :
    eulerQDerivLin ((Polynomial.X : Polynomial ℚ) ^ m) =
      (m : ℚ) • ((Polynomial.X : Polynomial ℚ) ^ m) := by
  cases m with
  | zero => simp [eulerQDerivLin, eulerQDeriv_def]
  | succ m =>
    change Polynomial.X * Polynomial.derivative ((Polynomial.X : Polynomial ℚ) ^ (m + 1)) = _
    rw [Polynomial.derivative_X_pow, Algebra.smul_def, Polynomial.algebraMap_eq,
      Polynomial.C_eq_natCast]; push_cast; ring

/-- `(q d/dq)^r|_{q=1}` on `[t^n] areaF00 ℚ S` gives `areaPowerMoment ℚ S r` (`main.tex` L232). -/
theorem coeff_areaPowerMoment_eq_eulerQDeriv (S : Finset ℤ) (r n : ℕ) :
    PowerSeries.coeff n (areaPowerMoment ℚ S r) =
      (eulerQDeriv^[r] (PowerSeries.coeff n (areaF00 ℚ S))).eval 1 := by
  change _ = ((eulerQDerivLin^[r]) (PowerSeries.coeff n (areaF00 ℚ S))).eval 1
  rw [coeff_areaPowerMoment, coeff_areaF00, iterate_linearMap_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [iterate_linearMap_eq_smul _ (eulerQDerivLin_X_pow w.area), Polynomial.eval_smul]; simp

/-- Stirling conversion between `areaPowerMoment` and `taylorF` (`main.tex` L232, L264). -/
theorem areaPowerMoment_eq_sum_stirlingSecond_taylorF (S : Finset ℤ) (r : ℕ) :
    areaPowerMoment ℚ S r = ∑ j ∈ Finset.range (r + 1),
      (j.factorial * Nat.stirlingSecond r j : ℚ) • taylorF S 0 0 j := by
  ext n; rw [coeff_areaPowerMoment, map_sum]
  simp_rw [PowerSeries.coeff_smul, coeff_taylorF_zero_zero, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hq := congrArg (Nat.cast : ℕ → ℚ)
    (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial w.area r)
  push_cast at hq; rw [hq]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring

/-- The Euler operator `(1 + Y) d/dY` on `(R⟦X⟧)⟦X⟧` (acting on the outer `Y = q - 1`). -/
noncomputable def eulerOneAddY {R : Type*} [CommSemiring R] (F : (R⟦X⟧)⟦X⟧) : (R⟦X⟧)⟦X⟧ :=
  (1 + PowerSeries.X) * PowerSeries.derivative F

/-- Unfolding formula for `eulerOneAddY`. -/
theorem eulerOneAddY_def {R : Type*} [CommSemiring R] (F : (R⟦X⟧)⟦X⟧) :
    eulerOneAddY F = (1 + PowerSeries.X) * PowerSeries.derivative F := by rfl

private noncomputable def eulerOneAddYInner : ℚ⟦X⟧ →ₗ[ℚ] ℚ⟦X⟧ where
  toFun g := (1 + PowerSeries.X) * PowerSeries.derivative g
  map_add' g h := by simp [mul_add]
  map_smul' c g := by simp

private theorem coeff_swap_eulerOneAddY (F : (ℚ⟦X⟧)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (swapPowerSeries ℚ (eulerOneAddY F)) =
      eulerOneAddYInner (PowerSeries.coeff n (swapPowerSeries ℚ F)) := by
  ext k
  simp only [eulerOneAddYInner, LinearMap.coe_mk, AddHom.coe_mk,
    coeff_coeff_swapPowerSeries, eulerOneAddY_def, add_mul, one_mul, map_add]
  cases k with
  | zero => simp [PowerSeries.coeff_derivative]
  | succ k =>
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, ← Nat.cast_add_one]
    have hmul (A : ℚ⟦X⟧) (m : ℕ) :
        PowerSeries.coeff n (A * (m : ℚ⟦X⟧)) = PowerSeries.coeff n A * (m : ℚ) := by
      rw [mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm]
    rw [hmul, hmul, coeff_coeff_swapPowerSeries, coeff_coeff_swapPowerSeries]

private theorem coeff_swap_iterate_eulerOneAddY (F : (ℚ⟦X⟧)⟦X⟧) (r n : ℕ) :
    PowerSeries.coeff n (swapPowerSeries ℚ (eulerOneAddY^[r] F)) =
      eulerOneAddYInner^[r] (PowerSeries.coeff n (swapPowerSeries ℚ F)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coeff_swap_eulerOneAddY, ih]

private theorem eulerOneAddYInner_one_add_X_pow (m : ℕ) :
    eulerOneAddYInner ((1 + PowerSeries.X : ℚ⟦X⟧) ^ m) =
      (m : ℚ) • ((1 + PowerSeries.X : ℚ⟦X⟧) ^ m) := by
  cases m with
  | zero => simp [eulerOneAddYInner]
  | succ m =>
    change (1 + PowerSeries.X) * PowerSeries.derivative ((1 + PowerSeries.X : ℚ⟦X⟧) ^ _) = _
    rw [PowerSeries.derivative_pow, map_add, PowerSeries.derivative_one,
      PowerSeries.derivative_X, zero_add, mul_one, Algebra.smul_def,
      PowerSeries.algebraMap_eq, map_natCast, pow_succ']; push_cast; ring

/-- `((1 + Y) d/dY)^r|_{Y=0} (areaFTaylorSeries S 0 0) = areaPowerMoment ℚ S r`. -/
theorem constantCoeff_iterate_eulerOneAddY_areaFTaylorSeries (S : Finset ℤ) (r : ℕ) :
    PowerSeries.constantCoeff (eulerOneAddY^[r] (areaFTaylorSeries S 0 0)) =
      areaPowerMoment ℚ S r := by
  ext n; rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_areaPowerMoment,
    ← coeff_coeff_swapPowerSeries ℚ _ 0 n, coeff_swap_iterate_eulerOneAddY]
  have h0 : PowerSeries.coeff n (swapPowerSeries ℚ (areaFTaylorSeries S 0 0)) =
      ∑ w : GenDyckWalk S n 0 0, (1 + PowerSeries.X : ℚ⟦X⟧) ^ w.area := by
    rw [areaFTaylorSeries_def, swapPowerSeries_swapPowerSeries, PowerSeries.coeff_map,
      coeff_areaF, map_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [map_pow, evalU_X, ← w.two_mul_area, pow_mul, uSeries_sq]
  rw [h0, iterate_linearMap_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [iterate_linearMap_eq_smul _ (eulerOneAddYInner_one_add_X_pow w.area),
      PowerSeries.coeff_smul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_add, map_one,
      PowerSeries.constantCoeff_X, add_zero, one_pow, smul_eq_mul, mul_one]

/-! ### Part 4: Inductive algebraicity, D-finiteness, and P-recursiveness -/

/-- Solution vector in `ℚ⟦X⟧` at Taylor order `k` matching `straightSol` indexing. -/
noncomputable def taylorSol (S : Finset ℤ) (A B k : ℕ) : Fin (2 * A * B) → ℚ⟦X⟧ := fun i ↦
  if i.1 < A * B then taylorG S (i.1 / B) (i.1 % B) k
  else taylorF S ((i.1 - A * B) / B) ((i.1 - A * B) % B) k

/-- Unfolding formula for `taylorSol`. -/
theorem taylorSol_def (S : Finset ℤ) (A B k : ℕ) (i : Fin (2 * A * B)) :
    taylorSol S A B k i = if i.1 < A * B then taylorG S (i.1 / B) (i.1 % B) k
      else taylorF S ((i.1 - A * B) / B) ((i.1 - A * B) % B) k := by rfl

@[simp] theorem taylorSol_apply_gIdx (S : Finset ℤ) {A B a b : ℕ} (ha : a < A) (hb : b < B)
    (k : ℕ) : taylorSol S A B k (straightGIdx A B a b ha hb) = taylorG S a b k := by
  have hlt : a * B + b < A * B := lt_of_lt_of_le (Nat.add_lt_add_left hb _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right B ha)
  rw [taylorSol_def, val_straightGIdx, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
    mul_comm a B, Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb, add_zero,
    mul_comm B a, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]

@[simp] theorem taylorSol_apply_fIdx (S : Finset ℤ) {A B a b : ℕ} (ha : a < A) (hb : b < B)
    (k : ℕ) : taylorSol S A B k (straightFIdx A B a b ha hb) = taylorF S a b k := by
  rw [taylorSol_def, val_straightFIdx, ite_eq_right_iff.mpr (fun h ↦ by omega),
    show A * B + a * B + b - A * B = a * B + b by omega, mul_comm a B,
    Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb, add_zero, mul_comm B a,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]

@[simp] theorem taylorSol_zero (S : Finset ℤ) (A B : ℕ) :
    taylorSol S A B 0 = straightSol ℚ S A B := by
  funext i; rw [taylorSol_def, straightSol_def]; split_ifs <;> simp

private theorem div_lt_of_lt_mul' {k A B : ℕ} (hk : k < A * B) : k / B < A :=
  Nat.div_lt_of_lt_mul (mul_comm A B ▸ hk)
private theorem mod_lt_of_lt_mul' {k A B : ℕ} (hk : k < A * B) : k % B < B :=
  Nat.mod_lt k (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk)
private theorem sub_lt_of_not_lt' {k A B : ℕ} (hklt : k < 2 * A * B) (hk : ¬k < A * B) :
    k - A * B < A * B := by rw [show 2 * A * B = A * B + A * B by ring] at hklt; omega
private theorem straightGIdx_decode' {A B : ℕ} {i : Fin (2 * A * B)} (hi : i.1 < A * B) :
    straightGIdx A B (i.1 / B) (i.1 % B) (div_lt_of_lt_mul' hi) (mod_lt_of_lt_mul' hi) = i := by
  ext; rw [val_straightGIdx, mul_comm (i.1 / B) B, Nat.div_add_mod]
private theorem straightFIdx_decode' {A B : ℕ} {i : Fin (2 * A * B)} (hi : ¬i.1 < A * B) :
    let hr := sub_lt_of_not_lt' i.isLt hi
    straightFIdx A B ((i.1 - A * B) / B) ((i.1 - A * B) % B)
      (div_lt_of_lt_mul' hr) (mod_lt_of_lt_mul' hr) = i := by
  ext; rw [val_straightFIdx, add_assoc, mul_comm ((i.1 - A * B) / B) B, Nat.div_add_mod]; omega

private noncomputable def linEval {m : ℕ} (x y : Fin m → ℚ⟦X⟧) :
    MvPolynomial (Fin m) ℚ[X] →+ ℚ⟦X⟧ where
  toFun P := ∑ j : Fin m, MvPolynomial.aeval x (MvPolynomial.pderiv j P) * y j
  map_zero' := by simp
  map_add' P Q := by simp [map_add, add_mul, Finset.sum_add_distrib]

private theorem linEval_one {m} (x y : Fin m → ℚ⟦X⟧) : linEval x y 1 = 0 := by simp [linEval]
private theorem linEval_C_mul {m : ℕ} (x y : Fin m → ℚ⟦X⟧) (p : ℚ[X])
    (P : MvPolynomial (Fin m) ℚ[X]) :
    linEval x y (MvPolynomial.C p * P) = algebraMap ℚ[X] ℚ⟦X⟧ p * linEval x y P := by
  simp [linEval, mul_assoc, Finset.mul_sum]
private theorem linEval_X {m : ℕ} (x y : Fin m → ℚ⟦X⟧) (i : Fin m) :
    linEval x y (MvPolynomial.X i) = y i := by
  classical
  simp [linEval, MvPolynomial.pderiv_X, Pi.single_apply]
private theorem linEval_dite_zero {m : ℕ} (x y : Fin m → ℚ⟦X⟧) {p : Prop} [Decidable p]
    (hp : p) {P : p → MvPolynomial (Fin m) ℚ[X]} :
    linEval x y (if h : p then P h else 0) = linEval x y (P hp) := by split_ifs; rfl
private theorem linEval_sum_dite {m : ℕ} {ι : Type*} (s : Finset ι) (x y : Fin m → ℚ⟦X⟧)
    (p : ι → Prop) [DecidablePred p] (idx : ∀ a, p a → Fin m) (hp : ∀ a ∈ s, p a)
    (f : ι → ℚ⟦X⟧) (hf : ∀ a ∈ s, ∀ (ha : p a), y (idx a ha) = f a) :
    linEval x y (∑ a ∈ s, if h : p a then MvPolynomial.X (idx a h) else 0) = ∑ a ∈ s, f a := by
  rw [map_sum]; exact Finset.sum_congr rfl fun a ha ↦ by
    rw [linEval_dite_zero _ _ (hp a ha), linEval_X, hf a ha (hp a ha)]
private theorem linEval_X_mul_X {m : ℕ} (x y : Fin m → ℚ⟦X⟧) (i₁ i₂ : Fin m) :
    linEval x y (MvPolynomial.X i₁ * MvPolynomial.X i₂) = x i₁ * y i₂ + x i₂ * y i₁ := by
  classical
  simp only [linEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Derivation.leibniz,
    MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, map_add,
    apply_ite (MvPolynomial.aeval x), MvPolynomial.aeval_X, map_zero, add_mul, ite_mul,
    zero_mul]
  rw [Finset.sum_add_distrib]; simp

private noncomputable abbrev straightAdjoin (S : Finset ℤ) (A B : ℕ) :
    IntermediateField (RatFunc ℚ) ℚ⸨X⸩ :=
  IntermediateField.adjoin (RatFunc ℚ) (Set.range fun i ↦ (straightSol ℚ S A B i : ℚ⸨X⸩))

private theorem algebraMap_ratPoly_X' :
    algebraMap ℚ[X] ℚ⟦X⟧ Polynomial.X = (PowerSeries.X : ℚ⟦X⟧) := by
  rw [PowerSeries.algebraMap_apply', Polynomial.coe_X, PowerSeries.map_X]
private theorem algebraMap_ratPoly_mem_adjoin {S : Finset ℤ} {A B : ℕ} (p : ℚ[X]) :
    ((algebraMap ℚ[X] ℚ⟦X⟧ p : ℚ⟦X⟧) : ℚ⸨X⸩) ∈ straightAdjoin S A B := by
  rw [show ((algebraMap ℚ[X] ℚ⟦X⟧ p : ℚ⟦X⟧) : ℚ⸨X⸩) =
    algebraMap (RatFunc ℚ) ℚ⸨X⸩ (algebraMap ℚ[X] (RatFunc ℚ) p) from by
    rw [← IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) ℚ⸨X⸩]; rfl]
  exact IntermediateField.algebraMap_mem _ _
private theorem X_mem_adjoin {S : Finset ℤ} {A B : ℕ} :
    ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ∈ straightAdjoin S A B := by
  rw [← algebraMap_ratPoly_X']; exact algebraMap_ratPoly_mem_adjoin Polynomial.X
private theorem rat_smul_coe_mem_adjoin {S : Finset ℤ} {A B : ℕ} (q : ℚ) {f : ℚ⟦X⟧}
    (hf : (f : ℚ⸨X⸩) ∈ straightAdjoin S A B) :
    ((q • f : ℚ⟦X⟧) : ℚ⸨X⸩) ∈ straightAdjoin S A B := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_eq, show PowerSeries.C q =
    algebraMap ℚ[X] ℚ⟦X⟧ (Polynomial.C q) from by
    rw [PowerSeries.algebraMap_apply', Polynomial.coe_C, PowerSeries.map_C]; rfl,
    PowerSeries.coe_mul]
  exact IntermediateField.mul_mem _ (algebraMap_ratPoly_mem_adjoin _) hf
private theorem iterate_derivative_mem_adjoin {S : Finset ℤ} {A B : ℕ}
    (hA : ∀ i ∈ posSteps S, i.toNat ≤ A) (hB : ∀ j ∈ negSteps S, (-j).toNat ≤ B)
    {y : ℚ⸨X⸩} (hy : y ∈ straightAdjoin S A B) (r : ℕ) :
    (LaurentSeries.derivative ℚ)^[r] y ∈ straightAdjoin S A B := by
  induction r with
  | zero => exact hy
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact PowerSeries.derivative_mem_adjoin_of_constantCoeff_jacobiDet_ne_zero
      (aeval_straightSystem hA hB)
      (by rw [constantCoeff_jacobiDet_straightSystem]; exact one_ne_zero) _ ih
private theorem aeval_mvPolynomial_mem_adjoin {S : Finset ℤ} {A B : ℕ}
    (P : MvPolynomial (Fin (2 * A * B)) ℚ[X]) :
    ((MvPolynomial.aeval (straightSol ℚ S A B) P : ℚ⟦X⟧) : ℚ⸨X⸩) ∈ straightAdjoin S A B := by
  induction P using MvPolynomial.induction_on with
  | C p => rw [MvPolynomial.aeval_C]; exact algebraMap_ratPoly_mem_adjoin p
  | add P Q ihP ihQ =>
    rw [map_add, PowerSeries.coe_add]; exact IntermediateField.add_mem _ ihP ihQ
  | mul_X P j ihP =>
    rw [map_mul, MvPolynomial.aeval_X, PowerSeries.coe_mul]
    exact IntermediateField.mul_mem _ ihP (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
private theorem mem_adjoin_of_eq {S : Finset ℤ} {A B : ℕ} {x y : ℚ⟦X⟧}
    (h : x = y) (hy : (y : ℚ⸨X⸩) ∈ straightAdjoin S A B) :
    (x : ℚ⸨X⸩) ∈ straightAdjoin S A B := h ▸ hy

private theorem mem_adjoin_of_sub_prod_eq {S : Finset ℤ} {A B m : ℕ}
    (A_s B_s : (ℚ⟦X⟧)⟦X⟧) {lhs : ℚ⟦X⟧}
    (hA_s : ∀ n ≤ m, ((PowerSeries.coeff n A_s : ℚ⟦X⟧) : ℚ⸨X⸩) ∈ straightAdjoin S A B)
    (hB_s : ∀ n ≤ m, ((PowerSeries.coeff n B_s : ℚ⟦X⟧) : ℚ⸨X⸩) ∈ straightAdjoin S A B)
    (heq : lhs = PowerSeries.coeff (m + 1) (A_s * B_s) -
      PowerSeries.coeff 0 A_s * PowerSeries.coeff (m + 1) B_s -
      PowerSeries.coeff (m + 1) A_s * PowerSeries.coeff 0 B_s) :
    (lhs : ℚ⸨X⸩) ∈ straightAdjoin S A B := by
  have hsplit : lhs = ∑ p ∈ Finset.Ico 1 (m + 1),
      PowerSeries.coeff p A_s * PowerSeries.coeff (m + 1 - p) B_s := by
    rw [heq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Nat.sub_self, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), Nat.sub_zero]; ring
  rw [hsplit, map_sum]; refine IntermediateField.sum_mem _ fun p hp ↦ ?_
  have := Finset.mem_Ico.mp hp; rw [PowerSeries.coe_mul]
  exact IntermediateField.mul_mem _ (hA_s p (by omega)) (hB_s (m + 1 - p) (by omega))

private theorem term_rescaleOneAddY_mem_adjoin {S : Finset ℤ} {A B : ℕ}
    (hA : ∀ i ∈ posSteps S, i.toNat ≤ A) (hB : ∀ j ∈ negSteps S, (-j).toNat ≤ B)
    {g : ℚ⟦X⟧} (hg : (g : ℚ⸨X⸩) ∈ straightAdjoin S A B) (r : ℕ) :
    ((((r.factorial : ℚ)⁻¹ : ℚ) • (PowerSeries.X ^ r * (PowerSeries.derivative)^[r] g) :
      ℚ⟦X⟧) : ℚ⸨X⸩) ∈ straightAdjoin S A B := by
  refine rat_smul_coe_mem_adjoin _ ?_
  rw [PowerSeries.coe_mul, PowerSeries.coe_pow, LaurentSeries.coe_iterate_derivative]
  exact IntermediateField.mul_mem _ (IntermediateField.pow_mem _ X_mem_adjoin r)
    (iterate_derivative_mem_adjoin hA hB hg r)

private theorem coeff_rescaleOneAddY_mem_adjoin {S : Finset ℤ} {A B k : ℕ}
    (hA : ∀ i ∈ posSteps S, i.toNat ≤ A) (hB : ∀ j ∈ negSteps S, (-j).toNat ≤ B)
    (F : (ℚ⟦X⟧)⟦X⟧)
    (hF : ∀ n ≤ k, ((PowerSeries.coeff n F : ℚ⟦X⟧) : ℚ⸨X⸩) ∈ straightAdjoin S A B) :
    ((PowerSeries.coeff k (rescaleOneAddY ℚ F) : ℚ⟦X⟧) : ℚ⸨X⸩) ∈ straightAdjoin S A B := by
  rw [coeff_rescaleOneAddY, map_sum]
  exact IntermediateField.sum_mem _ fun r hr ↦
    term_rescaleOneAddY_mem_adjoin hA hB (hF _ (by have := Finset.mem_range.mp hr; omega)) r

private theorem coeff_rescaleOneAddY_sub_mem_adjoin {S : Finset ℤ} {A B m : ℕ}
    (hA : ∀ i ∈ posSteps S, i.toNat ≤ A) (hB : ∀ j ∈ negSteps S, (-j).toNat ≤ B)
    (F : (ℚ⟦X⟧)⟦X⟧)
    (hF : ∀ n ≤ m, ((PowerSeries.coeff n F : ℚ⟦X⟧) : ℚ⸨X⸩) ∈ straightAdjoin S A B) :
    ((PowerSeries.coeff (m + 1) (rescaleOneAddY ℚ F) -
        PowerSeries.coeff (m + 1) F : ℚ⟦X⟧) : ℚ⸨X⸩) ∈ straightAdjoin S A B := by
  rw [coeff_rescaleOneAddY, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (m + 1))]; simp only [Nat.sub_zero,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, Function.iterate_zero,
    id_eq, one_mul, add_sub_cancel_left, map_sum]
  exact IntermediateField.sum_mem _ fun r hr ↦ term_rescaleOneAddY_mem_adjoin hA hB
    (hF (m + 1 - r) (by have := Finset.mem_Ico.mp hr; omega)) r

private theorem coeff_uSeries_mul_rescaleOneAddY_sub_mem_adjoin {S : Finset ℤ} {A B m : ℕ}
    (hA : ∀ i ∈ posSteps S, i.toNat ≤ A) (hB : ∀ j ∈ negSteps S, (-j).toNat ≤ B)
    (e : ℕ) (F : (ℚ⟦X⟧)⟦X⟧)
    (hF : ∀ n ≤ m, ((PowerSeries.coeff n F : ℚ⟦X⟧) : ℚ⸨X⸩) ∈ straightAdjoin S A B) :
    ((PowerSeries.coeff (m + 1)
          (PowerSeries.map PowerSeries.C (uSeries ^ e) * rescaleOneAddY ℚ F) -
        PowerSeries.coeff (m + 1) F : ℚ⟦X⟧) : ℚ⸨X⸩) ∈ straightAdjoin S A B := by
  have hsplit : PowerSeries.coeff (m + 1)
        (PowerSeries.map PowerSeries.C (uSeries ^ e) * rescaleOneAddY ℚ F) -
        PowerSeries.coeff (m + 1) F =
      (PowerSeries.coeff (m + 1) (rescaleOneAddY ℚ F) - PowerSeries.coeff (m + 1) F) +
        ∑ p ∈ Finset.Ico 1 (m + 2), PowerSeries.coeff p (uSeries ^ e) •
          PowerSeries.coeff (m + 1 - p) (rescaleOneAddY ℚ F) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (m + 1)),
      Nat.sub_zero, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      constantCoeff_uSeries, one_pow, map_one, one_mul]
    simp_rw [show ∀ p, PowerSeries.coeff p (PowerSeries.map PowerSeries.C (uSeries ^ e)) *
      PowerSeries.coeff (m + 1 - p) (rescaleOneAddY ℚ F) =
      PowerSeries.coeff p (uSeries ^ e) • PowerSeries.coeff (m + 1 - p) (rescaleOneAddY ℚ F) from
      fun p ↦ by rw [PowerSeries.coeff_map, Algebra.smul_def]; rfl]; ring
  rw [hsplit, PowerSeries.coe_add]
  refine IntermediateField.add_mem _ (coeff_rescaleOneAddY_sub_mem_adjoin hA hB F hF) ?_
  rw [map_sum]
  exact IntermediateField.sum_mem _ fun p hp ↦ rat_smul_coe_mem_adjoin _
    (coeff_rescaleOneAddY_mem_adjoin hA hB F fun n hn ↦
      hF n (by have := Finset.mem_Ico.mp hp; omega))

private theorem sum_uSeries_rescale_sub_mem {S : Finset ℤ} {A B m : ℕ}
    (hA : ∀ i ∈ posSteps S, i.toNat ≤ A) (hB : ∀ j ∈ negSteps S, (-j).toNat ≤ B)
    {ι : Type*} (s : Finset ι) (e : ι → ℕ) (F : ι → (ℚ⟦X⟧)⟦X⟧)
    (hF : ∀ x ∈ s, ∀ n ≤ m, ((PowerSeries.coeff n (F x) : ℚ⟦X⟧) : ℚ⸨X⸩) ∈ straightAdjoin S A B) :
    ((∑ x ∈ s, PowerSeries.coeff (m + 1) (PowerSeries.map PowerSeries.C (uSeries ^ e x) *
          rescaleOneAddY ℚ (F x)) -
        ∑ x ∈ s, PowerSeries.coeff (m + 1) (F x) : ℚ⟦X⟧) : ℚ⸨X⸩) ∈ straightAdjoin S A B := by
  rw [← Finset.sum_sub_distrib, map_sum]
  exact IntermediateField.sum_mem _ fun x hx ↦
    coeff_uSeries_mul_rescaleOneAddY_sub_mem_adjoin hA hB (e x) (F x) (hF x hx)

/-- **Inductive field membership (`main.tex` L244–246, L258–265, L571–581)**: every Taylor
coefficient `(taylorSol S A B k j : ℚ⸨X⸩)` belongs to `ℚ(X)(straightSol ℚ S A B)` in `ℚ⸨X⸩`. -/
theorem taylorSol_mem_adjoin (S : Finset ℤ) {A B : ℕ}
    (hA : ∀ i ∈ posSteps S, i.toNat ≤ A) (hB : ∀ j ∈ negSteps S, (-j).toNat ≤ B)
    (k : ℕ) (j : Fin (2 * A * B)) :
    (taylorSol S A B k j : ℚ⸨X⸩) ∈ IntermediateField.adjoin (RatFunc ℚ)
      (Set.range fun i ↦ (straightSol ℚ S A B i : ℚ⸨X⸩)) := by
  induction k using Nat.strong_induction_on generalizing j with | _ k ih =>
  cases k with
  | zero => rw [taylorSol_zero]; exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  | succ m =>
    have hF_ih : ∀ a b n, a < A → b < B → n ≤ m →
        ((PowerSeries.coeff n (areaFTaylorSeries S a b) : ℚ⟦X⟧) : ℚ⸨X⸩) ∈
          straightAdjoin S A B := fun a b n ha hb _ ↦ by
      rw [← taylorF_def, ← taylorSol_apply_fIdx S ha hb n]; exact ih n (by omega) _
    have hG_ih : ∀ a b n, a < A → b < B → n ≤ m →
        ((PowerSeries.coeff n (areaGTaylorSeries S a b) : ℚ⟦X⟧) : ℚ⸨X⸩) ∈
          straightAdjoin S A B := fun a b n ha hb _ ↦ by
      rw [← taylorG_def, ← taylorSol_apply_gIdx S ha hb n]; exact ih n (by omega) _
    let J := MvPolynomial.jacobiMatrixAeval (straightSystem S A B) (straightSol ℚ S A B)
    let M : Matrix (Fin (2 * A * B)) (Fin (2 * A * B)) ℚ⸨X⸩ :=
      (HahnSeries.ofPowerSeries ℤ ℚ).mapMatrix J
    have hM : ∀ i j', M i j' ∈ straightAdjoin S A B := fun i j' ↦ by
      simp only [M, J, RingHom.mapMatrix_apply, Matrix.map_apply,
        MvPolynomial.jacobiMatrixAeval_apply]; exact aeval_mvPolynomial_mem_adjoin _
    have hMdet : M.det ≠ 0 := by
      rw [← RingHom.map_det]; intro h0
      have hc0 := congrArg PowerSeries.constantCoeff
        (HahnSeries.ofPowerSeries_injective (h0.trans PowerSeries.coe_zero.symm))
      rw [constantCoeff_jacobiDet_straightSystem, map_zero] at hc0; exact one_ne_zero hc0
    let b : Fin (2 * A * B) → ℚ⸨X⸩ := fun i ↦ ((linEval (straightSol ℚ S A B)
      (taylorSol S A B (m + 1)) (straightSystem S A B i) : ℚ⟦X⟧) : ℚ⸨X⸩)
    have hy : ∀ i, ∑ j', M i j' * (taylorSol S A B (m + 1) j' : ℚ⸨X⸩) = b i := fun i ↦ by
      simp only [b, linEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, M, J, RingHom.mapMatrix_apply,
        Matrix.map_apply, MvPolynomial.jacobiMatrixAeval_apply, map_sum, PowerSeries.coe_mul]
    have hb : ∀ i, b i ∈ straightAdjoin S A B := fun i ↦ by
      dsimp only [b]
      have hposA {x} (hx : x ∈ posSteps S) : x.toNat - 1 < A := by
        have := (mem_posSteps.mp hx).2; have := hA x hx; omega
      have hnegB {y} (hy' : y ∈ negSteps S) : (-y).toNat - 1 < B := by
        have := (mem_negSteps.mp hy').2; have := hB y hy'; omega
      by_cases hi : i.1 < A * B
      · rw [← straightGIdx_decode' hi]
        set a := i.1 / B; set b' := i.1 % B
        have ha : a < A := div_lt_of_lt_mul' hi; have hb' : b' < B := mod_lt_of_lt_mul' hi
        rw [straightSystem_apply_gIdx S ha hb']
        rcases a with _ | a <;> rcases b' with _ | b' <;> dsimp only
        · have heq := congrArg (PowerSeries.coeff (m + 1)) (areaGTaylorSeries_eq_zero_zero S)
          rw [PowerSeries.coeff_C_mul, map_sum] at heq; simp_rw [map_sum] at heq
          have hsum_eq : linEval (straightSol ℚ S A B) (taylorSol S A B (m + 1))
              (∑ x ∈ posSteps S, ∑ y ∈ negSteps S,
                if hx : x.toNat - 1 < A then if hy' : (-y).toNat - 1 < B then
                  MvPolynomial.X (straightFIdx A B (x.toNat - 1) ((-y).toNat - 1) hx hy')
                else 0 else 0) = ∑ x ∈ posSteps S, ∑ y ∈ negSteps S, PowerSeries.coeff (m + 1)
                (areaFTaylorSeries S (x.toNat - 1) ((-y).toNat - 1)) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [map_sum]; refine Finset.sum_congr rfl fun y hy' ↦ ?_
            rw [linEval_dite_zero _ _ (hposA hx), linEval_dite_zero _ _ (hnegB hy'), linEval_X,
              taylorSol_apply_fIdx, taylorF_def]
          rw [map_sub, linEval_X, taylorSol_apply_gIdx, linEval_C_mul, map_pow,
            algebraMap_ratPoly_X', hsum_eq, taylorG_def, heq, ← mul_sub, PowerSeries.coe_mul,
            PowerSeries.coe_pow]
          refine IntermediateField.mul_mem _ (IntermediateField.pow_mem _ X_mem_adjoin 2) ?_
          rw [← Finset.sum_sub_distrib, map_sum]
          exact IntermediateField.sum_mem _ fun x hx ↦ sum_uSeries_rescale_sub_mem hA hB
            (negSteps S) _ _ fun y hy' n hn ↦ hF_ih _ _ n (hposA hx) (hnegB hy') hn
        · have heq := congrArg (PowerSeries.coeff (m + 1))
            (areaGTaylorSeries_eq_zero_pos S (Nat.succ_pos b'))
          rw [PowerSeries.coeff_C_mul, map_sum, Nat.succ_sub_one] at heq
          rw [map_sub, linEval_X, taylorSol_apply_gIdx, linEval_C_mul, algebraMap_ratPoly_X',
            linEval_sum_dite (posSteps S) _ _ _ _ (fun _ ↦ hposA) _
              (fun x _ hx ↦ by rw [taylorSol_apply_fIdx, taylorF_def]),
            taylorG_def, heq, ← mul_sub, PowerSeries.coe_mul]
          exact IntermediateField.mul_mem _ X_mem_adjoin (sum_uSeries_rescale_sub_mem hA hB _ _ _
            fun x hx n hn ↦ hF_ih _ _ n (hposA hx) (Nat.lt_of_succ_lt hb') hn)
        · have heq := congrArg (PowerSeries.coeff (m + 1))
            (areaGTaylorSeries_eq_pos_zero S (Nat.succ_pos a))
          rw [PowerSeries.coeff_C_mul, map_sum, Nat.succ_sub_one] at heq
          rw [map_sub, linEval_X, taylorSol_apply_gIdx, linEval_C_mul, algebraMap_ratPoly_X',
            linEval_sum_dite (negSteps S) _ _ _ _ (fun _ ↦ hnegB) _
              (fun y _ hy' ↦ by rw [taylorSol_apply_fIdx, taylorF_def]),
            taylorG_def, heq, ← mul_sub, PowerSeries.coe_mul]
          exact IntermediateField.mul_mem _ X_mem_adjoin (sum_uSeries_rescale_sub_mem hA hB _ _ _
            fun y hy' n hn ↦ hF_ih _ _ n (Nat.lt_of_succ_lt ha) (hnegB hy') hn)
        · simp [linEval_X]
      · rw [← straightFIdx_decode' hi]
        have hr := sub_lt_of_not_lt' i.isLt hi
        set a := (i.1 - A * B) / B; set b' := (i.1 - A * B) % B
        have ha : a < A := div_lt_of_lt_mul' hr; have hb' : b' < B := mod_lt_of_lt_mul' hr
        rw [straightSystem_apply_fIdx S ha hb']
        rcases a with _ | a <;> rcases b' with _ | b' <;> dsimp only
        · by_cases h0 : (0 : ℤ) ∈ S
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
            have heq := congrArg (PowerSeries.coeff (m + 1))
              (areaFTaylorSeries_eq_zero_zero_mem S h0)
            rw [map_add, map_add, PowerSeries.coeff_one,
              ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), zero_add,
              PowerSeries.coeff_C_mul] at heq
            refine mem_adjoin_of_sub_prod_eq (areaGTaylorSeries S 0 0) (areaFTaylorSeries S 0 0)
              (fun n hn ↦ hG_ih 0 0 n ha hb' hn) (fun n hn ↦ hF_ih 0 0 n ha hb' hn) ?_
            simp only [map_sub, linEval_one, sub_zero, linEval_C_mul, algebraMap_ratPoly_X',
              linEval_X, linEval_X_mul_X, taylorSol_apply_fIdx, taylorSol_apply_gIdx,
              straightSol_apply_gIdx, straightSol_apply_fIdx, ← taylorF_def, ← taylorG_def,
              taylorG_zero, taylorF_zero] at heq ⊢; linear_combination heq
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
            have heq := congrArg (PowerSeries.coeff (m + 1))
              (areaFTaylorSeries_eq_zero_zero_not_mem S h0)
            rw [map_add, PowerSeries.coeff_one,
              ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), zero_add] at heq
            refine mem_adjoin_of_sub_prod_eq (areaGTaylorSeries S 0 0) (areaFTaylorSeries S 0 0)
              (fun n hn ↦ hG_ih 0 0 n ha hb' hn) (fun n hn ↦ hF_ih 0 0 n ha hb' hn) ?_
            simp only [map_sub, linEval_one, sub_zero, linEval_X, linEval_X_mul_X,
              taylorSol_apply_fIdx, taylorSol_apply_gIdx, straightSol_apply_gIdx,
              straightSol_apply_fIdx, ← taylorF_def, ← taylorG_def, taylorG_zero,
              taylorF_zero] at heq ⊢; linear_combination heq
        · have heq := congrArg (PowerSeries.coeff (m + 1))
            (areaFTaylorSeries_eq_zero_pos S (Nat.succ_pos b'))
          refine mem_adjoin_of_sub_prod_eq (areaFTaylorSeries S 0 0)
            (areaGTaylorSeries S 0 (b' + 1))
            (fun n hn ↦ hF_ih 0 0 n ha (Nat.zero_lt_of_lt hb') hn)
            (fun n hn ↦ hG_ih 0 (b' + 1) n ha hb' hn) ?_
          simp only [Nat.succ_eq_add_one, map_sub, linEval_X, linEval_X_mul_X,
            taylorSol_apply_fIdx, taylorSol_apply_gIdx, straightSol_apply_fIdx,
            straightSol_apply_gIdx, ← taylorF_def, ← taylorG_def, taylorG_zero, taylorF_zero]
            at heq ⊢; linear_combination heq
        · have heq := congrArg (PowerSeries.coeff (m + 1))
            (areaFTaylorSeries_eq_pos_zero S (Nat.succ_pos a))
          refine mem_adjoin_of_sub_prod_eq (areaGTaylorSeries S (a + 1) 0)
            (areaFTaylorSeries S 0 0) (fun n hn ↦ hG_ih (a + 1) 0 n ha hb' hn)
            (fun n hn ↦ hF_ih 0 0 n (Nat.zero_lt_of_lt ha) hb' hn) ?_
          simp only [Nat.succ_eq_add_one, map_sub, linEval_X, linEval_X_mul_X,
            taylorSol_apply_fIdx, taylorSol_apply_gIdx, straightSol_apply_gIdx,
            straightSol_apply_fIdx, ← taylorF_def, ← taylorG_def, taylorG_zero, taylorF_zero]
            at heq ⊢; linear_combination heq
        · have heq := congrArg (PowerSeries.coeff (m + 1))
            (areaFTaylorSeries_eq_pos_pos S (Nat.succ_pos a) (Nat.succ_pos b'))
          refine mem_adjoin_of_eq ?_ (by
            rw [PowerSeries.coe_add]
            exact IntermediateField.add_mem _ (mem_adjoin_of_sub_prod_eq
              (areaGTaylorSeries S (a + 1) 0) (areaFTaylorSeries S 0 (b' + 1))
              (fun n hn ↦ hG_ih (a + 1) 0 n ha (Nat.zero_lt_of_lt hb') hn)
              (fun n hn ↦ hF_ih 0 (b' + 1) n (Nat.zero_lt_of_lt ha) hb' hn) rfl)
              (coeff_rescaleOneAddY_sub_mem_adjoin hA hB _
                (fun n hn ↦ hF_ih a b' n (Nat.lt_of_succ_lt ha) (Nat.lt_of_succ_lt hb') hn)))
          simp only [map_add, Nat.succ_sub_one, Nat.succ_eq_add_one, map_sub, linEval_X,
            linEval_X_mul_X, taylorSol_apply_fIdx, taylorSol_apply_gIdx, straightSol_apply_gIdx,
            straightSol_apply_fIdx, ← taylorF_def, ← taylorG_def, taylorG_zero, taylorF_zero]
            at heq ⊢; linear_combination heq
    exact PowerSeries.coe_mem_adjoin_of_linear_system (straightSol ℚ S A B) hM hMdet hb hy j

private theorem isAlgebraic_of_mem_straightAdjoin (S : Finset ℤ) (a b : ℕ) {f : ℚ⟦X⟧}
    (hf : (f : ℚ⸨X⸩) ∈ straightAdjoin S (straightBoundA S a) (straightBoundB S b)) :
    IsAlgebraic ℚ[X] f := by
  let A := straightBoundA S a; let B := straightBoundB S b
  have halg_gen : ∀ z ∈ Set.range (fun i ↦ (straightSol ℚ S A B i : ℚ⸨X⸩)),
      IsIntegral (RatFunc ℚ) z := by
    rintro _ ⟨i, rfl⟩
    exact isAlgebraic_iff_isIntegral.mp <| PowerSeries.isAlgebraic_coe_iff.mpr <|
      PowerSeries.isAlgebraic_of_constantCoeff_jacobiDet_ne_zero
        (aeval_straightSystem (posSteps_le_straightBoundA S a) (negSteps_le_straightBoundB S b))
        (by rw [constantCoeff_jacobiDet_straightSystem]; exact one_ne_zero) i
  have : Algebra.IsAlgebraic (RatFunc ℚ) (straightAdjoin S A B) :=
    IntermediateField.isAlgebraic_adjoin halg_gen
  rw [← PowerSeries.isAlgebraic_coe_iff (k := ℚ)]
  exact (Algebra.IsAlgebraic.isAlgebraic (⟨(f : ℚ⸨X⸩), hf⟩ : straightAdjoin S A B)).algHom
    (straightAdjoin S A B).val

/-- Every Taylor coefficient `taylorF S a b k` is algebraic over `ℚ[X]` (`main.tex` L244–246). -/
theorem isAlgebraic_taylorF (S : Finset ℤ) (a b k : ℕ) : IsAlgebraic ℚ[X] (taylorF S a b k) :=
  isAlgebraic_of_mem_straightAdjoin S a b <| by
    rw [← taylorSol_apply_fIdx S (lt_straightBoundA S a) (lt_straightBoundB S b) k]
    exact taylorSol_mem_adjoin S (posSteps_le_straightBoundA S a)
      (negSteps_le_straightBoundB S b) k _

/-- Every Taylor coefficient `taylorG S a b k` is algebraic over `ℚ[X]` (`main.tex` L244–246). -/
theorem isAlgebraic_taylorG (S : Finset ℤ) (a b k : ℕ) : IsAlgebraic ℚ[X] (taylorG S a b k) :=
  isAlgebraic_of_mem_straightAdjoin S a b <| by
    rw [← taylorSol_apply_gIdx S (lt_straightBoundA S a) (lt_straightBoundB S b) k]
    exact taylorSol_mem_adjoin S (posSteps_le_straightBoundA S a)
      (negSteps_le_straightBoundB S b) k _

/-- Every Taylor coefficient `taylorF S a b k` is D-finite over `ℚ` (`main.tex` L681–682). -/
theorem isDFinite_taylorF (S : Finset ℤ) (a b k : ℕ) :
    PowerSeries.IsDFinite ℚ (taylorF S a b k) :=
  PowerSeries.isDFinite_of_isAlgebraic (isAlgebraic_taylorF S a b k)

/-- Every Taylor coefficient `taylorG S a b k` is D-finite over `ℚ` (`main.tex` L681–682). -/
theorem isDFinite_taylorG (S : Finset ℤ) (a b k : ℕ) :
    PowerSeries.IsDFinite ℚ (taylorG S a b k) :=
  PowerSeries.isDFinite_of_isAlgebraic (isAlgebraic_taylorG S a b k)

/-- `areaPowerMoment ℚ S r` is algebraic over `ℚ[X]` (`main.tex` L244–246, L264). -/
theorem isAlgebraic_areaPowerMoment (S : Finset ℤ) (r : ℕ) :
    IsAlgebraic ℚ[X] (areaPowerMoment ℚ S r) := by
  refine isAlgebraic_of_mem_straightAdjoin S 0 0 ?_
  rw [areaPowerMoment_eq_sum_stirlingSecond_taylorF, map_sum]
  refine IntermediateField.sum_mem _ fun j _ ↦ rat_smul_coe_mem_adjoin _ ?_
  rw [← taylorSol_apply_fIdx S (lt_straightBoundA S 0) (lt_straightBoundB S 0) j]
  exact taylorSol_mem_adjoin S (posSteps_le_straightBoundA S 0)
    (negSteps_le_straightBoundB S 0) j _

/-- `areaPowerMoment ℚ S r` is D-finite over `ℚ` (`main.tex` L681–682). -/
theorem isDFinite_areaPowerMoment (S : Finset ℤ) (r : ℕ) :
    PowerSeries.IsDFinite ℚ (areaPowerMoment ℚ S r) :=
  PowerSeries.isDFinite_of_isAlgebraic (isAlgebraic_areaPowerMoment S r)

/-- Every `r`-th area power moment sequence is P-recursive over `ℚ` (`main.tex` L681–682). -/
theorem exists_pRecursive_areaPowerMoment (S : Finset ℤ) (r : ℕ) :
    ∃ (d : ℕ) (q : Fin (d + 1) → ℚ[X]), q (Fin.last d) ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin (d + 1), (q i).eval (n : ℚ) *
        (∑ w : GenDyckWalk S (n + i) 0 0, (w.area : ℚ) ^ r) = 0 := by
  obtain ⟨d, q, hqd, hrec⟩ :=
    PowerSeries.isDFinite_iff_pRecursive.mp (isDFinite_areaPowerMoment S r)
  exact ⟨d, q, hqd, fun n ↦ by simpa [smul_eq_mul, coeff_areaPowerMoment] using hrec n⟩

end Papers.arxiv_2305_09030
