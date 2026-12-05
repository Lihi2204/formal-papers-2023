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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Explicit Algebraic Elimination Examples

Pure algebraic elimination theorems for the explicit Gröbner-basis systems in
`main.tex` (`arXiv:2305.09030`):

1. **Buchberger degree-12 example** (`main.tex` lines 89–111): ideal membership in
   `MvPolynomial (Fin 3) (Polynomial ℚ)` (`buchberger_ideal_mem`), universal commutative-ring
   elimination (`buchberger_elim_mul_27`, `buchberger_elim_of_isRegular`, `buchberger_elim`), and
   the rational witness `(x, y, z, t) = (1, 0, 0, -1)` (`buchberger_witness_one_zero_zero`).
2. **Step set `S = {1, 2, -1, -2}` straight elimination** (`main.tex` lines 404–416): factored
   relation `(f00 * t + 1) * quartic1212 t f00 = 0` (`elim_1212_factored`) and cancellation under
   regularity or invertibility of `f00 * t + 1`.
3. **Step set `S = {2, 1, 0, -1, -2}` straight and sum-of-areas elimination** (`main.tex` lines
   539–555 and 612–625): straight quartic (`elim_21012_straight_factored`) and the `4 × 4`
   matrix determinant elimination proving the degree-4 equation `sumAreaPoly21012 t F00 = 0`
   (`sumAreaMatrix21012_det`, `elim_21012_sumArea_mulVec`, `elim_21012_sumArea_mul_t_sq`,
   `elim_21012_sumArea_of_isRegular`, `elim_21012_sumArea`).

## Source correspondence

Formalizes the elimination identities from `main.tex`
(`arXiv:2305.09030`):
- Toy Buchberger system and degree-12 eliminant (`main.tex` lines 89–111).
- Seven-equation straight system for `{1, 2, -1, -2}` (`main.tex` lines 404–416).
- Seven-equation functional system and sum-of-areas degree-4 polynomial for `{2, 1, 0, -1, -2}`
  (`main.tex` lines 539–555 and 612–625).
-/

public section

namespace Papers.arxiv_2305_09030

/-! ### Buchberger degree-12 elimination example -/

/-- Evaluation of the degree-12 Buchberger eliminant polynomial `Q(x, t)` in any commutative
ring. -/
def buchbergerEval {A : Type*} [CommRing A] (x t : A) : A :=
  x ^ 12 + 6 * x ^ 11 + (4 * t + 3) * x ^ 10 + (18 * t - 21) * x ^ 9 +
    (6 * t ^ 2 - 8) * x ^ 8 + (18 * t ^ 2 - 44 * t - 9) * x ^ 7 +
    (4 * t ^ 3 + 9 * t ^ 2 + 20 * t + 60) * x ^ 6 +
    (6 * t ^ 3 + 29 * t ^ 2 + 96 * t + 43) * x ^ 5 +
    (t ^ 4 + 30 * t ^ 3 + 16 * t ^ 2 - 14 * t - 24) * x ^ 4 +
    (52 * t ^ 3 + 177 * t ^ 2 + 232 * t + 50) * x ^ 3 +
    (18 * t ^ 4 - 12 * t ^ 3 + 89 * t ^ 2 + 242 * t + 149) * x ^ 2 +
    (54 * t ^ 3 + 12 * t ^ 2 - 150 * t - 105) * x +
    81 * t ^ 4 + 378 * t ^ 3 + 612 * t ^ 2 + 396 * t + 99

/-- Unfolding formula for `buchbergerEval`. -/
theorem buchbergerEval_def {A : Type*} [CommRing A] (x t : A) :
    buchbergerEval x t =
      x ^ 12 + 6 * x ^ 11 + (4 * t + 3) * x ^ 10 + (18 * t - 21) * x ^ 9 +
        (6 * t ^ 2 - 8) * x ^ 8 + (18 * t ^ 2 - 44 * t - 9) * x ^ 7 +
        (4 * t ^ 3 + 9 * t ^ 2 + 20 * t + 60) * x ^ 6 +
        (6 * t ^ 3 + 29 * t ^ 2 + 96 * t + 43) * x ^ 5 +
        (t ^ 4 + 30 * t ^ 3 + 16 * t ^ 2 - 14 * t - 24) * x ^ 4 +
        (52 * t ^ 3 + 177 * t ^ 2 + 232 * t + 50) * x ^ 3 +
        (18 * t ^ 4 - 12 * t ^ 3 + 89 * t ^ 2 + 242 * t + 149) * x ^ 2 +
        (54 * t ^ 3 + 12 * t ^ 2 - 150 * t - 105) * x +
        81 * t ^ 4 + 378 * t ^ 3 + 612 * t ^ 2 + 396 * t + 99 := by
  rfl

/-- Explicit bivariate polynomial representation `Q ∈ (ℤ[t])[X]` of the Buchberger degree-12
eliminant. -/
noncomputable def buchbergerElimBivar : Polynomial (Polynomial ℤ) :=
  let t : Polynomial ℤ := Polynomial.X
  let c := Polynomial.C
  Polynomial.X ^ 12 + c 6 * Polynomial.X ^ 11 + c (4 * t + 3) * Polynomial.X ^ 10 +
    c (18 * t - 21) * Polynomial.X ^ 9 + c (6 * t ^ 2 - 8) * Polynomial.X ^ 8 +
    c (18 * t ^ 2 - 44 * t - 9) * Polynomial.X ^ 7 +
    c (4 * t ^ 3 + 9 * t ^ 2 + 20 * t + 60) * Polynomial.X ^ 6 +
    c (6 * t ^ 3 + 29 * t ^ 2 + 96 * t + 43) * Polynomial.X ^ 5 +
    c (t ^ 4 + 30 * t ^ 3 + 16 * t ^ 2 - 14 * t - 24) * Polynomial.X ^ 4 +
    c (52 * t ^ 3 + 177 * t ^ 2 + 232 * t + 50) * Polynomial.X ^ 3 +
    c (18 * t ^ 4 - 12 * t ^ 3 + 89 * t ^ 2 + 242 * t + 149) * Polynomial.X ^ 2 +
    c (54 * t ^ 3 + 12 * t ^ 2 - 150 * t - 105) * Polynomial.X +
    c (81 * t ^ 4 + 378 * t ^ 3 + 612 * t ^ 2 + 396 * t + 99)

/-- Evaluating `buchbergerElimBivar` at `(t, x)` reproduces `buchbergerEval x t`. -/
theorem buchbergerElimBivar_eval₂ {A : Type*} [CommRing A] (x t : A) :
    buchbergerElimBivar.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom A) t) x =
      buchbergerEval x t := by
  rw [← Polynomial.coe_eval₂RingHom]
  simp only [buchbergerElimBivar, map_add, map_sub, map_mul, map_pow, map_ofNat]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C]
  rw [buchbergerEval_def]
  ring

/-- First generator `X - Y^2 - Z^2 - 1` of the Buchberger elimination ideal in
`MvPolynomial (Fin 3) (Polynomial ℚ)`. -/
noncomputable def buchbergerE1 : MvPolynomial (Fin 3) (Polynomial ℚ) :=
  MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2 - 1

/-- Second generator `Y - X^2 - 3 Z^2 - t` of the Buchberger elimination ideal in
`MvPolynomial (Fin 3) (Polynomial ℚ)`. -/
noncomputable def buchbergerE2 : MvPolynomial (Fin 3) (Polynomial ℚ) :=
  MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 - 3 * MvPolynomial.X 2 ^ 2 -
    MvPolynomial.C Polynomial.X

/-- Third generator `Z - X Y Z - t - 1` of the Buchberger elimination ideal in
`MvPolynomial (Fin 3) (Polynomial ℚ)`. -/
noncomputable def buchbergerE3 : MvPolynomial (Fin 3) (Polynomial ℚ) :=
  MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
    MvPolynomial.C Polynomial.X - 1

/-- The degree-12 Buchberger eliminant viewed in `MvPolynomial (Fin 3) (Polynomial ℚ)`. -/
noncomputable def buchbergerElimPoly : MvPolynomial (Fin 3) (Polynomial ℚ) :=
  buchbergerEval (MvPolynomial.X 0) (MvPolynomial.C Polynomial.X)

/-- Unfolding formula for `buchbergerElimPoly`. -/
theorem buchbergerElimPoly_def :
    buchbergerElimPoly = buchbergerEval (MvPolynomial.X 0) (MvPolynomial.C Polynomial.X) := by
  rfl

private def buchbergerQ27 {A : Type*} [CommRing A] (x y t : A) : A :=
  3 * x ^ 4 + 9 * x ^ 2 * y ^ 2 + 3 * x ^ 2 * t + x ^ 2 + 6 * x + y * (-3 * x ^ 2 - 18 * x) + 9

private def buchbergerA0 {A : Type*} [CommRing A] (x t : A) : A :=
  6 * x ^ 4 + 27 * x ^ 3 + 6 * x ^ 2 * t - 8 * x ^ 2 + 18 * x * t + 6 * x + 9

private def buchbergerB0 {A : Type*} [CommRing A] (x t : A) : A :=
  -3 * x ^ 6 - 9 * x ^ 5 - 6 * x ^ 4 * t + 8 * x ^ 4 - 9 * x ^ 3 * t - 9 * x ^ 3 -
    3 * x ^ 2 * t ^ 2 + 8 * x ^ 2 * t - 24 * x ^ 2 - 6 * x * t + 18 * x -
    27 * t ^ 2 - 63 * t - 27

private theorem buchberger_step3 {A : Type*} [CommRing A] (x y t : A) :
    27 * ((x - 1 - y ^ 2) * (1 - x * y) ^ 2 - (t + 1) ^ 2) -
        buchbergerQ27 x y t * (x ^ 2 + 3 * x - 3 * y ^ 2 - y + t - 3) =
      buchbergerA0 x t * y + buchbergerB0 x t := by
  dsimp [buchbergerQ27, buchbergerA0, buchbergerB0]
  ring

private theorem buchberger_step4_quad {A : Type*} [CommRing A] (x t : A) :
    3 * buchbergerB0 x t ^ 2 - buchbergerA0 x t * buchbergerB0 x t -
        (x ^ 2 + 3 * x + t - 3) * buchbergerA0 x t ^ 2 =
      27 * buchbergerEval x t := by
  dsimp [buchbergerA0, buchbergerB0, buchbergerEval]
  ring

private theorem buchberger_step4_elim {A : Type*} [CommRing A] (x y t : A) :
    (3 * buchbergerB0 x t - (3 * y + 1) * buchbergerA0 x t) *
          (buchbergerA0 x t * y + buchbergerB0 x t) -
        buchbergerA0 x t ^ 2 * (x ^ 2 + 3 * x - 3 * y ^ 2 - y + t - 3) =
      3 * buchbergerB0 x t ^ 2 - buchbergerA0 x t * buchbergerB0 x t -
        (x ^ 2 + 3 * x + t - 3) * buchbergerA0 x t ^ 2 := by
  ring

/-- Universal cofactor identity showing that `27 * buchbergerEval x t` lies in the ideal
generated by `x - y^2 - z^2 - 1`, `y - x^2 - 3 z^2 - t`, and `z - x y z - t - 1` over any
commutative ring. -/
theorem buchberger_elim_identity {A : Type*} [CommRing A] (x y z t : A) :
    ∃ c1 c2 c3 : A,
      c1 * (x - y ^ 2 - z ^ 2 - 1) + c2 * (y - x ^ 2 - 3 * z ^ 2 - t) +
        c3 * (z - x * y * z - t - 1) = 27 * buchbergerEval x t := by
  let e1 := x - y ^ 2 - z ^ 2 - 1
  let e2 := y - x ^ 2 - 3 * z ^ 2 - t
  let e3 := z - x * y * z - t - 1
  let lin := 3 * buchbergerB0 x t - (3 * y + 1) * buchbergerA0 x t
  let c1 := 27 * lin * (1 - x * y) ^ 2 -
    3 * (lin * buchbergerQ27 x y t + buchbergerA0 x t ^ 2)
  let c2 := lin * buchbergerQ27 x y t + buchbergerA0 x t ^ 2
  let c3 := 27 * lin * (z * (1 - x * y) + t + 1)
  refine ⟨c1, c2, c3, ?_⟩
  have hrZ2 : 3 * e1 - e2 = x ^ 2 + 3 * x - 3 * y ^ 2 - y + t - 3 := by
    dsimp [e1, e2]; ring
  have hrZ1 : (z * (1 - x * y) + t + 1) * e3 + e1 * (1 - x * y) ^ 2 =
      (x - 1 - y ^ 2) * (1 - x * y) ^ 2 - (t + 1) ^ 2 := by
    dsimp [e1, e3]; ring
  have hcomb : c1 * e1 + c2 * e2 + c3 * e3 =
      lin * (27 * ((z * (1 - x * y) + t + 1) * e3 + e1 * (1 - x * y) ^ 2) -
        buchbergerQ27 x y t * (3 * e1 - e2)) - buchbergerA0 x t ^ 2 * (3 * e1 - e2) := by
    dsimp [c1, c2, c3]; ring
  change c1 * e1 + c2 * e2 + c3 * e3 = 27 * buchbergerEval x t
  rw [hcomb, hrZ1, hrZ2, buchberger_step3, buchberger_step4_elim, buchberger_step4_quad]

/-- The degree-12 polynomial `buchbergerElimPoly` lies in the ideal generated by
`{buchbergerE1, buchbergerE2, buchbergerE3}` in `MvPolynomial (Fin 3) (Polynomial ℚ)`. -/
theorem buchberger_ideal_mem :
    buchbergerElimPoly ∈ Ideal.span {buchbergerE1, buchbergerE2, buchbergerE3} := by
  set I : Ideal (MvPolynomial (Fin 3) (Polynomial ℚ)) :=
    Ideal.span {buchbergerE1, buchbergerE2, buchbergerE3}
  have he1 : buchbergerE1 ∈ I := Ideal.subset_span (by simp)
  have he2 : buchbergerE2 ∈ I := Ideal.subset_span (by simp)
  have he3 : buchbergerE3 ∈ I := Ideal.subset_span (by simp)
  obtain ⟨c1, c2, c3, hid⟩ := buchberger_elim_identity
    (MvPolynomial.X (0 : Fin 3)) (MvPolynomial.X 1) (MvPolynomial.X 2)
    (MvPolynomial.C (Polynomial.X : Polynomial ℚ))
  have h27mem : (27 : MvPolynomial (Fin 3) (Polynomial ℚ)) * buchbergerElimPoly ∈ I := by
    rw [buchbergerElimPoly_def, ← hid]
    exact I.add_mem (I.add_mem (I.mul_mem_left c1 he1) (I.mul_mem_left c2 he2))
      (I.mul_mem_left c3 he3)
  have hscale : MvPolynomial.C (Polynomial.C (1 / 27 : ℚ)) *
      ((27 : MvPolynomial (Fin 3) (Polynomial ℚ)) * buchbergerElimPoly) =
        buchbergerElimPoly := by
    have hc : MvPolynomial.C (Polynomial.C (1 / 27 : ℚ)) *
        (27 : MvPolynomial (Fin 3) (Polynomial ℚ)) = 1 := by
      have h27 : (27 : MvPolynomial (Fin 3) (Polynomial ℚ)) =
          MvPolynomial.C (Polynomial.C (27 : ℚ)) := by simp [map_ofNat]
      rw [h27, ← MvPolynomial.C_mul, ← Polynomial.C_mul]; norm_num
    rw [← mul_assoc, hc, one_mul]
  rw [← hscale]
  exact I.mul_mem_left _ h27mem

/-- Scaled Buchberger elimination theorem over an arbitrary commutative ring. -/
theorem buchberger_elim_mul_27 {A : Type*} [CommRing A] {x y z t : A}
    (h1 : x = y ^ 2 + z ^ 2 + 1) (h2 : y = x ^ 2 + 3 * z ^ 2 + t)
    (h3 : z = x * y * z + t + 1) :
    (27 : A) * buchbergerEval x t = 0 := by
  have he1 : x - y ^ 2 - z ^ 2 - 1 = 0 := by linear_combination h1
  have he2 : y - x ^ 2 - 3 * z ^ 2 - t = 0 := by linear_combination h2
  have he3 : z - x * y * z - t - 1 = 0 := by linear_combination h3
  obtain ⟨c1, c2, c3, hid⟩ := buchberger_elim_identity x y z t
  rw [he1, he2, he3, mul_zero, mul_zero, mul_zero, zero_add, zero_add] at hid
  exact hid.symm

/-- Buchberger elimination theorem over any commutative ring in which `27` is regular. -/
theorem buchberger_elim_of_isRegular {A : Type*} [CommRing A] (h27 : IsRegular (27 : A))
    {x y z t : A} (h1 : x = y ^ 2 + z ^ 2 + 1) (h2 : y = x ^ 2 + 3 * z ^ 2 + t)
    (h3 : z = x * y * z + t + 1) :
    buchbergerEval x t = 0 :=
  h27.left (by simpa [mul_zero] using buchberger_elim_mul_27 h1 h2 h3)

/-- Buchberger elimination theorem over any characteristic-zero ring with no zero divisors. -/
theorem buchberger_elim {A : Type*} [CommRing A] [NoZeroDivisors A] [CharZero A]
    {x y z t : A} (h1 : x = y ^ 2 + z ^ 2 + 1) (h2 : y = x ^ 2 + 3 * z ^ 2 + t)
    (h3 : z = x * y * z + t + 1) :
    buchbergerEval x t = 0 :=
  (mul_eq_zero.mp (buchberger_elim_mul_27 h1 h2 h3)).resolve_left (by norm_num)

/-- Non-vacuity rational witness `(x, y, z, t) = (1, 0, 0, -1)` satisfying all three Buchberger
equations and the degree-12 eliminant. -/
theorem buchberger_witness_one_zero_zero :
    (1 : ℚ) = 0 ^ 2 + 0 ^ 2 + 1 ∧
      (0 : ℚ) = 1 ^ 2 + 3 * 0 ^ 2 + (-1) ∧
      (0 : ℚ) = 1 * 0 * 0 + (-1) + 1 ∧
      buchbergerEval (1 : ℚ) (-1) = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num [buchbergerEval]

/-! ### Step set `S = {1, 2, -1, -2}` straight elimination -/

/-- The quartic algebraic polynomial satisfied by `f00` for step set `S = {1, 2, -1, -2}`. -/
def quartic1212 {A : Type*} [CommRing A] (t x : A) : A :=
  x ^ 4 * t ^ 4 - (2 * t ^ 3 + t ^ 2) * x ^ 3 + (3 * t ^ 2 + 2 * t) * x ^ 2 -
    (2 * t + 1) * x + 1

/-- Unfolding formula for `quartic1212`. -/
theorem quartic1212_def {A : Type*} [CommRing A] (t x : A) :
    quartic1212 t x =
      x ^ 4 * t ^ 4 - (2 * t ^ 3 + t ^ 2) * x ^ 3 + (3 * t ^ 2 + 2 * t) * x ^ 2 -
        (2 * t + 1) * x + 1 := by
  rfl

/-- Pure polynomial elimination for `S = {1, 2, -1, -2}` over any commutative ring, yielding
the factored relation `(f00 * t + 1) * quartic1212 t f00 = 0`. -/
theorem elim_1212_factored {A : Type*} [CommRing A] {t f00 f01 f10 f11 g00 g01 g10 : A}
    (hf00 : f00 = f00 * g00 + 1) (hf01 : f01 = f00 * g01) (hf10 : f10 = g10 * f00)
    (hf11 : f11 = f01 * g10 + f00) (hg00 : g00 = t ^ 2 * (f00 + f01 + f10 + f11))
    (hg01 : g01 = t * (f00 + f10)) (hg10 : g10 = t * (f00 + f01)) :
    (f00 * t + 1) * quartic1212 t f00 = 0 := by
  have hf01' : f01 = f00 * (t * (f00 + f10)) := by rw [hf01, hg01]
  have hg10' : g10 = t * (f00 + f00 * (t * (f00 + f10))) := by rw [hg10, hf01']
  have hf11' : f11 = f00 * (t * (f00 + f10)) * (t * (f00 + f00 * (t * (f00 + f10)))) + f00 := by
    rw [hf11, hf01', hg10']
  have hg00' : g00 = t ^ 2 * (f00 + f00 * (t * (f00 + f10)) + f10 +
      (f00 * (t * (f00 + f10)) * (t * (f00 + f00 * (t * (f00 + f10)))) + f00)) := by
    rw [hg00, hf01', hf11']
  have hmain : f00 - f00 * g00 - 1 = 0 := by
    linear_combination hf00
  have hu : (f00 * t + 1) * ((1 - t * f00) * f10 - t * f00 ^ 2) = 0 := by
    have h1 := hf10
    rw [hg10'] at h1
    linear_combination h1
  set u : A := (1 - t * f00) * f10 - t * f00 ^ 2
  have hid : (1 - t * f00) ^ 2 * (f00 - f00 * g00 - 1) =
      -quartic1212 t f00 - f00 * t ^ 2 * (f00 * t + 1) * (f00 ^ 2 * t ^ 2 - f00 * t + 1) * u -
        f00 ^ 3 * t ^ 5 * u ^ 2 := by
    rw [hg00', quartic1212_def]
    dsimp [u]
    ring
  rw [hmain, mul_zero] at hid
  have hmul := congrArg ((f00 * t + 1) * ·) hid
  rw [mul_zero] at hmul
  linear_combination hmul -
    (f00 * t ^ 2 * (f00 * t + 1) * (f00 ^ 2 * t ^ 2 - f00 * t + 1) + f00 ^ 3 * t ^ 5 * u) * hu

/-- Quartic algebraic relation for `S = {1, 2, -1, -2}` when `f00 * t + 1` is regular. -/
theorem elim_1212_of_isRegular {A : Type*} [CommRing A] {t f00 f01 f10 f11 g00 g01 g10 : A}
    (hf00 : f00 = f00 * g00 + 1) (hf01 : f01 = f00 * g01) (hf10 : f10 = g10 * f00)
    (hf11 : f11 = f01 * g10 + f00) (hg00 : g00 = t ^ 2 * (f00 + f01 + f10 + f11))
    (hg01 : g01 = t * (f00 + f10)) (hg10 : g10 = t * (f00 + f01))
    (hreg : IsRegular (f00 * t + 1)) :
    quartic1212 t f00 = 0 :=
  hreg.left (by simpa [mul_zero] using elim_1212_factored hf00 hf01 hf10 hf11 hg00 hg01 hg10)

/-- Quartic algebraic relation for `S = {1, 2, -1, -2}` when `f00 * t + 1` is a unit. -/
theorem elim_1212_of_isUnit {A : Type*} [CommRing A] {t f00 f01 f10 f11 g00 g01 g10 : A}
    (hf00 : f00 = f00 * g00 + 1) (hf01 : f01 = f00 * g01) (hf10 : f10 = g10 * f00)
    (hf11 : f11 = f01 * g10 + f00) (hg00 : g00 = t ^ 2 * (f00 + f01 + f10 + f11))
    (hg01 : g01 = t * (f00 + f10)) (hg10 : g10 = t * (f00 + f01))
    (hunit : IsUnit (f00 * t + 1)) :
    quartic1212 t f00 = 0 :=
  elim_1212_of_isRegular hf00 hf01 hf10 hf11 hg00 hg01 hg10 hunit.isRegular

/-! ### Step set `S = {2, 1, 0, -1, -2}` straight elimination -/

/-- The quartic algebraic polynomial satisfied by `f00` for straight enumeration with step set
`S = {2, 1, 0, -1, -2}`. -/
def quartic21012 {A : Type*} [CommRing A] (t x : A) : A :=
  x ^ 4 * t ^ 4 - (t ^ 3 + t ^ 2) * x ^ 3 + (t ^ 2 + 2 * t) * x ^ 2 - (t + 1) * x + 1

/-- Unfolding formula for `quartic21012`. -/
theorem quartic21012_def {A : Type*} [CommRing A] (t x : A) :
    quartic21012 t x =
      x ^ 4 * t ^ 4 - (t ^ 3 + t ^ 2) * x ^ 3 + (t ^ 2 + 2 * t) * x ^ 2 - (t + 1) * x + 1 := by
  rfl

/-- Pure polynomial elimination for straight enumeration with `S = {2, 1, 0, -1, -2}` over any
commutative ring, yielding `(f00 * t + 1) * quartic21012 t f00 = 0`. -/
theorem elim_21012_straight_factored {A : Type*} [CommRing A]
    {t f00 f01 f10 f11 g00 g01 g10 : A}
    (hf01 : f01 = f00 * g01) (hf10 : f10 = g10 * f00) (hf11 : f11 = f01 * g10 + f00)
    (hg01 : g01 = t * f00 + t * f10) (hg10 : g10 = t * f01 + t * f00)
    (hf00 : f00 = f00 * g00 + f00 * t + 1)
    (hg00 : g00 = t ^ 2 * f01 + t ^ 2 * f00 + t ^ 2 * f11 + t ^ 2 * f10) :
    (f00 * t + 1) * quartic21012 t f00 = 0 := by
  have hg01' : g01 = t * (f00 + f10) := by linear_combination hg01
  have hf01' : f01 = f00 * (t * (f00 + f10)) := by rw [hf01, hg01']
  have hg10' : g10 = t * (f00 + f00 * (t * (f00 + f10))) := by
    rw [hg10, hf01']; ring
  have hf11' : f11 = f00 * (t * (f00 + f10)) * (t * (f00 + f00 * (t * (f00 + f10)))) + f00 := by
    rw [hf11, hf01', hg10']
  have hg00' : g00 = t ^ 2 * (f00 + f00 * (t * (f00 + f10)) + f10 +
      (f00 * (t * (f00 + f10)) * (t * (f00 + f00 * (t * (f00 + f10)))) + f00)) := by
    rw [hg00, hf01', hf11']; ring
  have hmain : f00 - f00 * g00 - t * f00 - 1 = 0 := by
    linear_combination hf00
  have hu : (f00 * t + 1) * ((1 - t * f00) * f10 - t * f00 ^ 2) = 0 := by
    have h1 := hf10
    rw [hg10'] at h1
    linear_combination h1
  set u : A := (1 - t * f00) * f10 - t * f00 ^ 2
  have hid : (1 - t * f00) ^ 2 * (f00 - f00 * g00 - t * f00 - 1) =
      -quartic21012 t f00 - f00 * t ^ 2 * (f00 * t + 1) * (f00 ^ 2 * t ^ 2 - f00 * t + 1) * u -
        f00 ^ 3 * t ^ 5 * u ^ 2 := by
    rw [hg00', quartic21012_def]
    dsimp [u]
    ring
  rw [hmain, mul_zero] at hid
  have hmul := congrArg ((f00 * t + 1) * ·) hid
  rw [mul_zero] at hmul
  linear_combination hmul -
    (f00 * t ^ 2 * (f00 * t + 1) * (f00 ^ 2 * t ^ 2 - f00 * t + 1) + f00 ^ 3 * t ^ 5 * u) * hu

/-- Quartic algebraic relation for straight enumeration with `S = {2, 1, 0, -1, -2}` when
`f00 * t + 1` is regular. -/
theorem elim_21012_straight_of_isRegular {A : Type*} [CommRing A]
    {t f00 f01 f10 f11 g00 g01 g10 : A}
    (hf01 : f01 = f00 * g01) (hf10 : f10 = g10 * f00) (hf11 : f11 = f01 * g10 + f00)
    (hg01 : g01 = t * f00 + t * f10) (hg10 : g10 = t * f01 + t * f00)
    (hf00 : f00 = f00 * g00 + f00 * t + 1)
    (hg00 : g00 = t ^ 2 * f01 + t ^ 2 * f00 + t ^ 2 * f11 + t ^ 2 * f10)
    (hreg : IsRegular (f00 * t + 1)) :
    quartic21012 t f00 = 0 :=
  hreg.left (by simpa [mul_zero] using
    elim_21012_straight_factored hf01 hf10 hf11 hg01 hg10 hf00 hg00)

/-- Quartic algebraic relation for straight enumeration with `S = {2, 1, 0, -1, -2}` when
`f00 * t + 1` is a unit. -/
theorem elim_21012_straight_of_isUnit {A : Type*} [CommRing A]
    {t f00 f01 f10 f11 g00 g01 g10 : A}
    (hf01 : f01 = f00 * g01) (hf10 : f10 = g10 * f00) (hf11 : f11 = f01 * g10 + f00)
    (hg01 : g01 = t * f00 + t * f10) (hg10 : g10 = t * f01 + t * f00)
    (hf00 : f00 = f00 * g00 + f00 * t + 1)
    (hg00 : g00 = t ^ 2 * f01 + t ^ 2 * f00 + t ^ 2 * f11 + t ^ 2 * f10)
    (hunit : IsUnit (f00 * t + 1)) :
    quartic21012 t f00 = 0 :=
  elim_21012_straight_of_isRegular hf01 hf10 hf11 hg01 hg10 hf00 hg00 hunit.isRegular

/-! ### Step set `S = {2, 1, 0, -1, -2}` sum-of-areas elimination -/

/-- The degree-4 algebraic polynomial satisfied by the sum-of-areas generating function `F00` for
generalized Dyck paths with step set `S = {2, 1, 0, -1, -2}`. -/
def sumAreaPoly21012 {A : Type*} [CommRing A] (t x : A) : A :=
  t ^ 2 * (775 * t ^ 4 - 1460 * t ^ 3 + 1006 * t ^ 2 - 264 * t + 24) +
    (t - 1) * (5 * t - 1) *
      (425 * t ^ 6 - 1520 * t ^ 5 + 1527 * t ^ 4 - 68 * t ^ 3 - 282 * t ^ 2 + 88 * t - 8) * x -
    t * (150 * t ^ 5 + 540 * t ^ 4 - 889 * t ^ 3 - 240 * t ^ 2 + 228 * t - 32) *
      (t - 1) ^ 2 * (5 * t - 1) ^ 2 * x ^ 2 -
    2 * t ^ 2 * (5 * t + 4) * (5 * t ^ 3 - t ^ 2 - 17 * t + 4) *
      (t - 1) ^ 3 * (5 * t - 1) ^ 3 * x ^ 3 +
    t ^ 4 * (5 * t + 4) ^ 2 * (t - 1) ^ 4 * (5 * t - 1) ^ 4 * x ^ 4

/-- Unfolding formula for `sumAreaPoly21012`. -/
theorem sumAreaPoly21012_def {A : Type*} [CommRing A] (t x : A) :
    sumAreaPoly21012 t x =
      t ^ 2 * (775 * t ^ 4 - 1460 * t ^ 3 + 1006 * t ^ 2 - 264 * t + 24) +
        (t - 1) * (5 * t - 1) *
          (425 * t ^ 6 - 1520 * t ^ 5 + 1527 * t ^ 4 - 68 * t ^ 3 - 282 * t ^ 2 + 88 * t - 8) *
          x -
        t * (150 * t ^ 5 + 540 * t ^ 4 - 889 * t ^ 3 - 240 * t ^ 2 + 228 * t - 32) *
          (t - 1) ^ 2 * (5 * t - 1) ^ 2 * x ^ 2 -
        2 * t ^ 2 * (5 * t + 4) * (5 * t ^ 3 - t ^ 2 - 17 * t + 4) *
          (t - 1) ^ 3 * (5 * t - 1) ^ 3 * x ^ 3 +
        t ^ 4 * (5 * t + 4) ^ 2 * (t - 1) ^ 4 * (5 * t - 1) ^ 4 * x ^ 4 := by
  rfl

/-- The `4 × 4` elimination matrix whose action on `![1, f00, f00 ^ 2, f00 ^ 3]` vanishes and
whose determinant equals `t ^ 2 * sumAreaPoly21012 t x`. -/
def sumAreaMatrix21012 {A : Type*} [CommRing A] (t x : A) : Matrix (Fin 4) (Fin 4) A :=
  Matrix.of fun i j ↦ match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => -35 * x * t ^ 3 + 42 * x * t ^ 2 - 7 * x * t - 11 * t + 4
  | ⟨0, _⟩, ⟨1, _⟩ => 40 * x * t ^ 3 - 48 * x * t ^ 2 + 8 * x * t - t ^ 2 + 13 * t - 4
  | ⟨0, _⟩, ⟨2, _⟩ => -20 * x * t ^ 5 + 4 * x * t ^ 4 + 20 * x * t ^ 3 - 4 * x * t ^ 2 -
      9 * t ^ 3 - 4 * t ^ 2 + 2 * t
  | ⟨0, _⟩, ⟨3, _⟩ => 20 * x * t ^ 6 - 24 * x * t ^ 5 + 4 * x * t ^ 4 + 6 * t ^ 4 - 2 * t ^ 3
  | ⟨1, _⟩, ⟨0, _⟩ => -20 * x * t ^ 3 + 24 * x * t ^ 2 - 4 * x * t - 6 * t + 2
  | ⟨1, _⟩, ⟨1, _⟩ => -15 * x * t ^ 4 + 38 * x * t ^ 3 - 27 * x * t ^ 2 + 4 * x * t -
      5 * t ^ 2 + 8 * t - 2
  | ⟨1, _⟩, ⟨2, _⟩ => -20 * x * t ^ 5 + 24 * x * t ^ 4 - 4 * x * t ^ 3 - 7 * t ^ 3 + 3 * t ^ 2
  | ⟨1, _⟩, ⟨3, _⟩ => -3 * t ^ 4
  | ⟨2, _⟩, ⟨0, _⟩ => 3
  | ⟨2, _⟩, ⟨1, _⟩ => -20 * x * t ^ 3 + 24 * x * t ^ 2 - 4 * x * t - 9 * t - 1
  | ⟨2, _⟩, ⟨2, _⟩ => -15 * x * t ^ 4 + 38 * x * t ^ 3 - 27 * x * t ^ 2 + 4 * x * t -
      2 * t ^ 2 + 14 * t - 2
  | ⟨2, _⟩, ⟨3, _⟩ => -20 * x * t ^ 5 + 24 * x * t ^ 4 - 4 * x * t ^ 3 - 10 * t ^ 3
  | ⟨3, _⟩, ⟨0, _⟩ => 20 * x * t ^ 2 - 24 * x * t + 4 * x + 10
  | ⟨3, _⟩, ⟨1, _⟩ => -20 * x * t ^ 3 + 4 * x * t ^ 2 + 20 * x * t - 4 * x - 7 * t - 10
  | ⟨3, _⟩, ⟨2, _⟩ => 40 * x * t ^ 3 - 48 * x * t ^ 2 + 8 * x * t + t ^ 2 + 19 * t
  | ⟨3, _⟩, ⟨3, _⟩ => -35 * x * t ^ 5 + 42 * x * t ^ 4 - 7 * x * t ^ 3 - 12 * t ^ 3 +
      4 * t ^ 2 - 2 * t

/-- Unfolding formula for `sumAreaMatrix21012`. -/
theorem sumAreaMatrix21012_def {A : Type*} [CommRing A] (t x : A) :
    sumAreaMatrix21012 t x =
      Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => -35 * x * t ^ 3 + 42 * x * t ^ 2 - 7 * x * t - 11 * t + 4
      | ⟨0, _⟩, ⟨1, _⟩ => 40 * x * t ^ 3 - 48 * x * t ^ 2 + 8 * x * t - t ^ 2 + 13 * t - 4
      | ⟨0, _⟩, ⟨2, _⟩ => -20 * x * t ^ 5 + 4 * x * t ^ 4 + 20 * x * t ^ 3 - 4 * x * t ^ 2 -
          9 * t ^ 3 - 4 * t ^ 2 + 2 * t
      | ⟨0, _⟩, ⟨3, _⟩ => 20 * x * t ^ 6 - 24 * x * t ^ 5 + 4 * x * t ^ 4 + 6 * t ^ 4 - 2 * t ^ 3
      | ⟨1, _⟩, ⟨0, _⟩ => -20 * x * t ^ 3 + 24 * x * t ^ 2 - 4 * x * t - 6 * t + 2
      | ⟨1, _⟩, ⟨1, _⟩ => -15 * x * t ^ 4 + 38 * x * t ^ 3 - 27 * x * t ^ 2 + 4 * x * t -
          5 * t ^ 2 + 8 * t - 2
      | ⟨1, _⟩, ⟨2, _⟩ => -20 * x * t ^ 5 + 24 * x * t ^ 4 - 4 * x * t ^ 3 - 7 * t ^ 3 + 3 * t ^ 2
      | ⟨1, _⟩, ⟨3, _⟩ => -3 * t ^ 4
      | ⟨2, _⟩, ⟨0, _⟩ => 3
      | ⟨2, _⟩, ⟨1, _⟩ => -20 * x * t ^ 3 + 24 * x * t ^ 2 - 4 * x * t - 9 * t - 1
      | ⟨2, _⟩, ⟨2, _⟩ => -15 * x * t ^ 4 + 38 * x * t ^ 3 - 27 * x * t ^ 2 + 4 * x * t -
          2 * t ^ 2 + 14 * t - 2
      | ⟨2, _⟩, ⟨3, _⟩ => -20 * x * t ^ 5 + 24 * x * t ^ 4 - 4 * x * t ^ 3 - 10 * t ^ 3
      | ⟨3, _⟩, ⟨0, _⟩ => 20 * x * t ^ 2 - 24 * x * t + 4 * x + 10
      | ⟨3, _⟩, ⟨1, _⟩ => -20 * x * t ^ 3 + 4 * x * t ^ 2 + 20 * x * t - 4 * x - 7 * t - 10
      | ⟨3, _⟩, ⟨2, _⟩ => 40 * x * t ^ 3 - 48 * x * t ^ 2 + 8 * x * t + t ^ 2 + 19 * t
      | ⟨3, _⟩, ⟨3, _⟩ => -35 * x * t ^ 5 + 42 * x * t ^ 4 - 7 * x * t ^ 3 - 12 * t ^ 3 +
          4 * t ^ 2 - 2 * t := by
  rfl

/-- Exact determinant identity `(sumAreaMatrix21012 t x).det = t ^ 2 * sumAreaPoly21012 t x`. -/
theorem sumAreaMatrix21012_det {A : Type*} [CommRing A] (t x : A) :
    (sumAreaMatrix21012 t x).det = t ^ 2 * sumAreaPoly21012 t x := by
  rw [sumAreaMatrix21012_def, sumAreaPoly21012_def, Matrix.det_fin_four]
  dsimp only [Matrix.of_apply]
  ring

private theorem sumArea21012_row0_eq_zero {A : Type*} [CommRing A]
    {t f00 f01 f10 f11 g00 g01 g10 F00 F01 F10 F11 G00 G01 G10
      df00 df01 df10 df11 dg00 dg01 dg10 : A}
    (hf01 : f01 = f00 * g01) (hf10 : f10 = g10 * f00) (hf11 : f11 = f01 * g10 + f00)
    (hg01 : g01 = t * f00 + t * f10) (hg10 : g10 = t * f01 + t * f00)
    (hf00 : f00 = f00 * g00 + f00 * t + 1)
    (hg00 : g00 = t ^ 2 * f01 + t ^ 2 * f00 + t ^ 2 * f11 + t ^ 2 * f10)
    (hdf01 : df01 = df00 * g01 + f00 * dg01) (hdf10 : df10 = dg10 * f00 + g10 * df00)
    (hdf11 : df11 = df01 * g10 + f01 * dg10 + df00)
    (hdg01 : dg01 = f00 + t * df00 + f10 + t * df10)
    (hdg10 : dg10 = f01 + t * df01 + f00 + t * df00)
    (hdf00 : df00 = df00 * g00 + f00 * dg00 + df00 * t + f00)
    (hdg00 : dg00 = 2 * t * (f01 + f00 + f11 + f10) + t ^ 2 * (df01 + df00 + df11 + df10))
    (hF01 : F01 = F00 * g01 + f00 * G01) (hF10 : F10 = G10 * f00 + g10 * F00)
    (hF11 : F11 = F01 * g10 + f01 * G10 + t * df00 + F00)
    (hG01 : 2 * G01 = 2 * t * (t * df00 + F00) + t * f00 + 2 * t * (t * df10 + F10) + 2 * t * f10)
    (hG10 : 2 * G10 = 2 * t * (t * df01 + F01) + 2 * t * f01 + 2 * t * (t * df00 + F00) + t * f00)
    (hF00 : F00 = F00 * g00 + f00 * G00 + F00 * t)
    (hG00 : 2 * G00 = 2 * t ^ 2 * (t * df01 + F01) + 3 * t ^ 2 * f01 +
      2 * t ^ 2 * (t * df00 + F00) + 2 * t ^ 2 * f00 + 2 * t ^ 2 * (t * df11 + F11) +
      4 * t ^ 2 * f11 + 2 * t ^ 2 * (t * df10 + F10) + 3 * t ^ 2 * f10)
    (hreg : IsRegular (f00 * t + 1)) (h2 : IsRegular (2 : A)) :
    20 * F00 * f00 ^ 3 * t ^ 6 - 24 * F00 * f00 ^ 3 * t ^ 5 + 4 * F00 * f00 ^ 3 * t ^ 4 -
      20 * F00 * f00 ^ 2 * t ^ 5 + 4 * F00 * f00 ^ 2 * t ^ 4 + 20 * F00 * f00 ^ 2 * t ^ 3 -
      4 * F00 * f00 ^ 2 * t ^ 2 + 40 * F00 * f00 * t ^ 3 - 48 * F00 * f00 * t ^ 2 +
      8 * F00 * f00 * t - 35 * F00 * t ^ 3 + 42 * F00 * t ^ 2 - 7 * F00 * t +
      6 * f00 ^ 3 * t ^ 4 - 2 * f00 ^ 3 * t ^ 3 - 9 * f00 ^ 2 * t ^ 3 - 4 * f00 ^ 2 * t ^ 2 +
      2 * f00 ^ 2 * t - f00 * t ^ 2 + 13 * f00 * t - 4 * f00 - 11 * t + 4 = 0 := by
  have hquartic : quartic21012 t f00 = 0 :=
    elim_21012_straight_of_isRegular hf01 hf10 hf11 hg01 hg10 hf00 hg00 hreg
  have hq : f00 ^ 4 * t ^ 4 - (t ^ 3 + t ^ 2) * f00 ^ 3 + (t ^ 2 + 2 * t) * f00 ^ 2 -
      (t + 1) * f00 + 1 = 0 := by
    simpa [quartic21012_def] using hquartic
  set invU : A := t ^ 3 * f00 ^ 3 - t * f00 ^ 2 + (t + 1) * f00
  have hinvU : (1 - t * f00) * invU = 1 := by
    dsimp [invU]
    linear_combination -hq
  have hf01_eq_f10 : f01 = f10 := by
    have hmul : (f00 * t + 1) * (f01 - f10) = 0 := by
      linear_combination hf01 - hf10 + f00 * hg01 - f00 * hg10
    exact sub_eq_zero.mp (hreg.left (by simpa [mul_zero] using hmul))
  have hg01_eq_g10 : g01 = g10 := by
    rw [hg01, hg10, hf01_eq_f10]
    ring
  have hf01_poly : f01 = t * f00 ^ 2 * invU := by
    have h1 : (1 - t * f00) * f01 = t * f00 ^ 2 := by
      linear_combination hf01 + f00 * hg01 - t * f00 * hf01_eq_f10
    calc f01 = (1 - t * f00) * invU * f01 := by rw [hinvU, one_mul]
      _ = ((1 - t * f00) * f01) * invU := by ring
      _ = t * f00 ^ 2 * invU := by rw [h1]
  have htf01 : t * f01 = f00 ^ 3 * t ^ 3 - f00 ^ 2 * t + f00 - 1 := by
    have h2 := hf01_poly
    dsimp [invU] at h2
    linear_combination t * h2 + (t * f00 + 1) * hq
  have sg01_eq : g01 = f00 ^ 3 * t ^ 3 - f00 ^ 2 * t + f00 * t + f00 - 1 := by
    linear_combination hg01 - t * hf01_eq_f10 + htf01
  have sf11_eq : f11 = -f00 ^ 2 * (f00 * t ^ 2 + t - 1) := by
    have h2 := hf01_poly
    dsimp [invU] at h2
    linear_combination hf11 + g10 * h2 +
      (t * f00 ^ 2 * (t ^ 3 * f00 ^ 3 - t * f00 ^ 2 + (t + 1) * f00)) *
        (hg01_eq_g10.symm.trans sg01_eq) +
      (f00 ^ 4 * t ^ 3 + f00 ^ 3 * (t ^ 2 - t) + 2 * f00 ^ 2 * t + f00) * hq
  have sg00_eq : g00 = t * (f00 ^ 3 * t ^ 3 - f00 ^ 2 * t ^ 2 - f00 ^ 2 * t +
      f00 * t + 2 * f00 - 2) := by
    linear_combination hg00 - t ^ 2 * hf01_eq_f10 + 2 * t * htf01 + t ^ 2 * sf11_eq
  have hdf01_eq_df10 : df01 = df10 := by
    have hmul : (f00 * t + 1) * (df01 - df10) = 0 := by
      linear_combination hdf01 - hdf10 + f00 * hdg01 - f00 * hdg10 +
        df00 * hg01_eq_g10 - f00 * hf01_eq_f10
    exact sub_eq_zero.mp (hreg.left (by simpa [mul_zero] using hmul))
  have hdg01_eq_dg10 : dg01 = dg10 := by
    rw [hdg01, hdg10, hf01_eq_f10, hdf01_eq_df10]
    ring
  have hF01_eq_F10 : F01 = F10 := by
    have hmul : 2 * ((f00 * t + 1) * (F01 - F10)) = 0 := by
      linear_combination 2 * hF01 - 2 * hF10 + f00 * hG01 - f00 * hG10 +
        2 * F00 * hg01_eq_g10 - 2 * t * f00 * hf01_eq_f10 - 2 * t ^ 2 * f00 * hdf01_eq_df10
    exact sub_eq_zero.mp (hreg.left (by
      simpa [mul_zero] using h2.left (by simpa [mul_zero] using hmul)))
  have hG01_eq_G10 : 2 * G01 = 2 * G10 := by
    rw [hG01, hG10, hf01_eq_f10, hdf01_eq_df10, hF01_eq_F10]
    ring
  set numDf01 : A := df00 * (2 * f00 ^ 3 * t ^ 5 - f00 ^ 2 * t ^ 4 - 2 * f00 ^ 2 * t ^ 3 +
    f00 * t ^ 3 + 3 * f00 * t ^ 2 - 3 * t ^ 2) - f00 ^ 2 * t ^ 2 + f00 * (1 - t) - 1
  have ht2df01 : t ^ 2 * df01 = numDf01 := by
    have h1 : (1 - t * f00) * df01 = (g01 + t * f00) * df00 + f00 * (f00 + f01) := by
      linear_combination hdf01 + f00 * hdg01 - t * f00 * hdf01_eq_df10 - f00 * hf01_eq_f10
    have h2 : df01 = ((g01 + t * f00) * df00 + f00 ^ 2 + f00 * f01) * invU := by
      calc df01 = (1 - t * f00) * invU * df01 := by rw [hinvU, one_mul]
        _ = ((1 - t * f00) * df01) * invU := by ring
        _ = ((g01 + t * f00) * df00 + f00 ^ 2 + f00 * f01) * invU := by rw [h1]; ring
    dsimp [numDf01]
    linear_combination t ^ 2 * h2 + t ^ 2 * df00 * invU * sg01_eq + f00 * t * invU * htf01 +
      (3 * df00 * t ^ 2 + f00 ^ 3 * t ^ 3 + f00 ^ 2 * (df00 * t ^ 4 + t ^ 2 - t) +
        f00 * (df00 * (t ^ 3 - t ^ 2) + 2 * t) + 1) * hq
  set numDg01 : A := df00 * (2 * f00 ^ 3 * t ^ 5 - f00 ^ 2 * t ^ 4 - 2 * f00 ^ 2 * t ^ 3 +
    f00 * t ^ 3 + 3 * f00 * t ^ 2 - 2 * t ^ 2) + f00 ^ 3 * t ^ 3 + f00 ^ 2 * (-t ^ 2 - t) +
    2 * f00 - 2
  have htdg01 : t * dg01 = numDg01 := by
    dsimp [numDg01]
    linear_combination t * hdg01 - t * hf01_eq_f10 - t ^ 2 * hdf01_eq_df10 + htf01 + ht2df01
  set numDf11 : A := df00 * (-6 * f00 ^ 3 * t ^ 6 + 2 * f00 ^ 3 * t ^ 5 - f00 ^ 2 * t ^ 5 +
    6 * f00 ^ 2 * t ^ 4 - 2 * f00 ^ 2 * t ^ 3 - 5 * f00 * t ^ 4 - 3 * f00 * t ^ 3 +
    2 * f00 * t ^ 2 + 4 * t ^ 3 - 2 * t ^ 2) + f00 ^ 3 * (-6 * t ^ 4 + 2 * t ^ 3) +
    f00 ^ 2 * (2 * t ^ 3 + 6 * t ^ 2 - 2 * t) + f00 * (-2 * t ^ 2 - 6 * t + 2) + 6 * t - 2
  have ht3df11 : t ^ 3 * df11 = numDf11 := by
    dsimp [numDf11]
    linear_combination t ^ 3 * hdf11 + t * g10 * ht2df01 +
      t * numDf01 * (hg01_eq_g10.symm.trans sg01_eq) - t ^ 3 * f01 * hdg01_eq_dg10 +
      t ^ 2 * dg01 * htf01 + t * (f00 ^ 3 * t ^ 3 - f00 ^ 2 * t + f00 - 1) * htdg01 +
      (df00 * (2 * t ^ 3 + 2 * t ^ 2) + f00 ^ 2 * (4 * df00 * t ^ 5 + t ^ 3) +
        f00 * (df00 * (2 * t ^ 4 - 4 * t ^ 3) - t ^ 2 - t) - 3 * t + 2) * hq
  set numDg00 : A := df00 * (-2 * f00 ^ 3 * t ^ 6 + 2 * f00 ^ 3 * t ^ 5 - 3 * f00 ^ 2 * t ^ 5 +
    2 * f00 ^ 2 * t ^ 4 - 2 * f00 ^ 2 * t ^ 3 - 3 * f00 * t ^ 4 + 3 * f00 * t ^ 3 +
    2 * f00 * t ^ 2 - t ^ 3 - 2 * t ^ 2) + f00 ^ 3 * (-4 * t ^ 4 + 2 * t ^ 3) +
    f00 ^ 2 * (-2 * t ^ 3 + 4 * t ^ 2 - 2 * t) + f00 * (2 - 2 * t ^ 2) - 2
  have htdg00 : t * dg00 = numDg00 := by
    dsimp [numDg00]
    linear_combination t * hdg00 - 2 * t ^ 2 * hf01_eq_f10 - t ^ 3 * hdf01_eq_df10 +
      4 * t * htf01 + 2 * t ^ 2 * sf11_eq + 2 * t * ht2df01 + ht3df11
  set dPoly : A := f00 ^ 3 * (4 * t ^ 4 - 2 * t ^ 3) + f00 ^ 2 * (2 * t ^ 3 - 4 * t ^ 2 + 2 * t) +
    f00 * (2 * t ^ 2 - 2) - t + 3
  set nT2 : A := f00 ^ 3 * (-6 * t ^ 4 + 2 * t ^ 3) + f00 ^ 2 * (2 * t ^ 3 + 6 * t ^ 2 - 2 * t) +
    f00 * (-3 * t ^ 2 - 4 * t + 2) + 4 * t - 2
  have hDeq : t ^ 2 * dPoly * df00 = nT2 := by
    dsimp [dPoly, nT2]
    linear_combination t ^ 2 * hdf00 + t ^ 2 * df00 * sg00_eq + t * f00 * htdg00 -
      (df00 * (2 * t ^ 3 - 2 * t ^ 2) + 4 * t - 2) * hq
  set num2F01 : A := F00 * (4 * f00 ^ 3 * t ^ 5 - 2 * f00 ^ 2 * t ^ 4 - 4 * f00 ^ 2 * t ^ 3 +
    2 * f00 * t ^ 3 + 6 * f00 * t ^ 2 - 6 * t ^ 2) + df00 * (-4 * f00 ^ 3 * t ^ 6 +
    2 * f00 ^ 3 * t ^ 5 - 2 * f00 ^ 2 * t ^ 5 + 4 * f00 ^ 2 * t ^ 4 - 2 * f00 ^ 2 * t ^ 3 -
    4 * f00 * t ^ 4 + 2 * f00 * t ^ 2 - 2 * t ^ 2) + f00 ^ 3 * (-7 * t ^ 4 + 2 * t ^ 3) +
    f00 ^ 2 * (7 * t ^ 2 - 2 * t) + f00 * (-4 * t ^ 2 - 5 * t + 2) + 5 * t - 2
  have ht2_2F01 : t ^ 2 * (2 * F01) = num2F01 := by
    have h1 : (1 - t * f00) * (2 * F01) =
        2 * F00 * g01 + f00 * (2 * t * (t * df00 + F00 + t * df01 + f01) + t * f00) := by
      linear_combination 2 * hF01 + f00 * hG01 - 2 * t * f00 * hF01_eq_F10 -
        2 * t * f00 * hf01_eq_f10 - 2 * t ^ 2 * f00 * hdf01_eq_df10
    have h2 : 2 * F01 =
        (2 * F00 * g01 + f00 * (2 * t ^ 2 * df00 + 2 * t * F00 + 2 * t ^ 2 * df01 +
          2 * t * f01 + t * f00)) * invU := by
      calc 2 * F01 = (1 - t * f00) * invU * (2 * F01) := by rw [hinvU, one_mul]
        _ = ((1 - t * f00) * (2 * F01)) * invU := by ring
        _ = (2 * F00 * g01 + f00 * (2 * t ^ 2 * df00 + 2 * t * F00 + 2 * t ^ 2 * df01 +
              2 * t * f01 + t * f00)) * invU := by rw [h1]; ring
    dsimp [num2F01]
    linear_combination t ^ 2 * h2 + 2 * t ^ 2 * F00 * invU * sg01_eq +
      2 * t ^ 2 * f00 * invU * ht2df01 + 2 * t ^ 2 * f00 * invU * htf01 +
      (6 * F00 * t ^ 2 + 2 * df00 * t ^ 2 + f00 ^ 3 * (4 * df00 * t ^ 6 + 2 * t ^ 4) +
        f00 ^ 2 * (2 * F00 * t ^ 4 + df00 * (2 * t ^ 5 - 4 * t ^ 4) - 2 * t ^ 2) +
        f00 * (F00 * (2 * t ^ 3 - 2 * t ^ 2) + df00 * (4 * t ^ 4 + 2 * t ^ 3) - t ^ 2 + 2 * t) -
        5 * t + 2) * hq
  set num2G01 : A := F00 * (4 * f00 ^ 3 * t ^ 5 - 2 * f00 ^ 2 * t ^ 4 - 4 * f00 ^ 2 * t ^ 3 +
    2 * f00 * t ^ 3 + 6 * f00 * t ^ 2 - 4 * t ^ 2) + df00 * (2 * f00 ^ 3 * t ^ 5 -
    4 * f00 ^ 2 * t ^ 5 - 2 * f00 ^ 2 * t ^ 3 - 2 * f00 * t ^ 4 + 6 * f00 * t ^ 3 +
    2 * f00 * t ^ 2 - 4 * t ^ 3 - 2 * t ^ 2) + f00 ^ 3 * (-5 * t ^ 4 + 2 * t ^ 3) +
    f00 ^ 2 * (-2 * t ^ 3 + 5 * t ^ 2 - 2 * t) + f00 * (-5 * t ^ 2 - t + 2) + t - 2
  have ht_2G01 : t * (2 * G01) = num2G01 := by
    dsimp [num2G01]
    linear_combination t * hG01 - 2 * t ^ 2 * hf01_eq_f10 - 2 * t ^ 3 * hdf01_eq_df10 -
      2 * t ^ 2 * hF01_eq_F10 + 2 * t * htf01 + 2 * t * ht2df01 + ht2_2F01
  set num2F11 : A := F00 * (-12 * f00 ^ 3 * t ^ 5 + 4 * f00 ^ 3 * t ^ 4 - 2 * f00 ^ 2 * t ^ 4 +
    12 * f00 ^ 2 * t ^ 3 - 4 * f00 ^ 2 * t ^ 2 - 10 * f00 * t ^ 3 - 6 * f00 * t ^ 2 +
    4 * f00 * t + 8 * t ^ 2 - 4 * t) + df00 * (-12 * f00 ^ 3 * t ^ 6 + 4 * f00 ^ 3 * t ^ 5 +
    12 * f00 ^ 2 * t ^ 5 + 8 * f00 ^ 2 * t ^ 4 - 4 * f00 ^ 2 * t ^ 3 - 24 * f00 * t ^ 3 +
    8 * f00 * t ^ 2 + 22 * t ^ 3 - 8 * t ^ 2) + 2 * f00 ^ 3 * t ^ 4 +
    f00 ^ 2 * (14 * t ^ 3 - 6 * t ^ 2) + f00 * (10 * t ^ 2 - 16 * t + 4) + 12 * t - 4
  have ht2_2F11 : t ^ 2 * (2 * F11) = num2F11 := by
    dsimp [num2F11]
    linear_combination 2 * t ^ 2 * hF11 + g10 * ht2_2F01 +
      num2F01 * (hg01_eq_g10.symm.trans sg01_eq) - t ^ 2 * f01 * hG01_eq_G10 +
      t * (2 * G01) * htf01 + (f00 ^ 3 * t ^ 3 - f00 ^ 2 * t + f00 - 1) * ht_2G01 +
      (F00 * (4 * t ^ 2 + 4 * t) + df00 * (-16 * t ^ 3 + 12 * t ^ 2) +
        f00 ^ 2 * (8 * F00 * t ^ 4 + df00 * (-4 * t ^ 5 + 4 * t ^ 4) - 12 * t ^ 3 + 4 * t ^ 2) +
        f00 * (F00 * (4 * t ^ 3 - 8 * t ^ 2) + df00 * (-10 * t ^ 4 + 8 * t ^ 3 - 4 * t ^ 2) -
          14 * t ^ 2 + 16 * t - 4) - 18 * t + 8) * hq
  set num2G00 : A := F00 * (-4 * f00 ^ 3 * t ^ 5 + 4 * f00 ^ 3 * t ^ 4 - 6 * f00 ^ 2 * t ^ 4 +
    4 * f00 ^ 2 * t ^ 3 - 4 * f00 ^ 2 * t ^ 2 - 6 * f00 * t ^ 3 + 6 * f00 * t ^ 2 +
    4 * f00 * t - 2 * t ^ 2 - 4 * t) + df00 * (-24 * f00 ^ 3 * t ^ 6 + 12 * f00 ^ 3 * t ^ 5 +
    2 * f00 ^ 2 * t ^ 5 + 20 * f00 ^ 2 * t ^ 4 - 12 * f00 ^ 2 * t ^ 3 - 14 * f00 * t ^ 4 -
    18 * f00 * t ^ 3 + 16 * f00 * t ^ 2 + 20 * t ^ 3 - 16 * t ^ 2) +
    f00 ^ 3 * (-22 * t ^ 4 + 8 * t ^ 3) + f00 ^ 2 * (10 * t ^ 3 + 18 * t ^ 2 - 8 * t) +
    f00 * (-4 * t ^ 2 - 28 * t + 12) + 24 * t - 12
  have h2G00 : 2 * G00 = num2G00 := by
    dsimp [num2G00]
    linear_combination hG00 - 3 * t ^ 2 * hf01_eq_f10 - 2 * t ^ 3 * hdf01_eq_df10 -
      2 * t ^ 2 * hF01_eq_F10 + 6 * t * htf01 + 4 * t ^ 2 * sf11_eq + 4 * t * ht2df01 +
      2 * ht3df11 + 2 * ht2_2F01 + ht2_2F11
  set eF00 : A := 2 * t * dPoly
  set eDf00Div : A := 22 * f00 ^ 3 * t ^ 4 - 8 * f00 ^ 3 * t ^ 3 - 10 * f00 ^ 2 * t ^ 3 -
    18 * f00 ^ 2 * t ^ 2 + 8 * f00 ^ 2 * t + 4 * f00 * t ^ 2 + 28 * f00 * t - 12 * f00 -
    24 * t + 12
  set e0 : A := f00 ^ 3 * (12 * t ^ 4 - 4 * t ^ 3) + f00 ^ 2 * (-18 * t ^ 3 - 8 * t ^ 2 + 4 * t) +
    f00 * (-2 * t ^ 2 + 26 * t - 8) - 22 * t + 8
  have heq13 : eF00 * F00 + t ^ 2 * eDf00Div * df00 + e0 = 0 := by
    dsimp [eF00, dPoly, eDf00Div, e0]
    linear_combination 2 * t * hF00 + 2 * t * F00 * sg00_eq + t * f00 * h2G00 -
      (F00 * (4 * t ^ 2 - 4 * t) + df00 * (24 * t ^ 3 - 12 * t ^ 2) + 22 * t - 8) * hq
  have h2prod : 2 * (20 * F00 * f00 ^ 3 * t ^ 6 - 24 * F00 * f00 ^ 3 * t ^ 5 +
      4 * F00 * f00 ^ 3 * t ^ 4 - 20 * F00 * f00 ^ 2 * t ^ 5 + 4 * F00 * f00 ^ 2 * t ^ 4 +
      20 * F00 * f00 ^ 2 * t ^ 3 - 4 * F00 * f00 ^ 2 * t ^ 2 + 40 * F00 * f00 * t ^ 3 -
      48 * F00 * f00 * t ^ 2 + 8 * F00 * f00 * t - 35 * F00 * t ^ 3 + 42 * F00 * t ^ 2 -
      7 * F00 * t + 6 * f00 ^ 3 * t ^ 4 - 2 * f00 ^ 3 * t ^ 3 - 9 * f00 ^ 2 * t ^ 3 -
      4 * f00 ^ 2 * t ^ 2 + 2 * f00 ^ 2 * t - f00 * t ^ 2 + 13 * f00 * t - 4 * f00 -
      11 * t + 4) = 0 := by
    linear_combination dPoly * heq13 - eDf00Div * hDeq -
      (F00 * (72 * t ^ 3 - 96 * t ^ 2 + 32 * t) +
        f00 ^ 2 * (F00 * (32 * t ^ 5 - 32 * t ^ 4 + 8 * t ^ 3) - 84 * t ^ 4 + 52 * t ^ 3 -
          8 * t ^ 2) +
        f00 * (F00 * (64 * t ^ 4 - 80 * t ^ 3 + 40 * t ^ 2 - 8 * t) - 28 * t ^ 3 +
          120 * t ^ 2 - 60 * t + 8) -
        74 * t ^ 2 + 44 * t - 8) * hq
  exact h2.left (by simpa [mul_zero] using h2prod)

/-- Annihilation of `![1, f00, f00 ^ 2, f00 ^ 3]` by `sumAreaMatrix21012 t F00` from the
straight, `t`-differentiated, and `2`-cleared sum-of-areas equations over any commutative ring
with `f00 * t + 1` and `2` regular. -/
theorem elim_21012_sumArea_mulVec {A : Type*} [CommRing A]
    {t f00 f01 f10 f11 g00 g01 g10 F00 F01 F10 F11 G00 G01 G10
      df00 df01 df10 df11 dg00 dg01 dg10 : A}
    (hf01 : f01 = f00 * g01) (hf10 : f10 = g10 * f00) (hf11 : f11 = f01 * g10 + f00)
    (hg01 : g01 = t * f00 + t * f10) (hg10 : g10 = t * f01 + t * f00)
    (hf00 : f00 = f00 * g00 + f00 * t + 1)
    (hg00 : g00 = t ^ 2 * f01 + t ^ 2 * f00 + t ^ 2 * f11 + t ^ 2 * f10)
    (hdf01 : df01 = df00 * g01 + f00 * dg01) (hdf10 : df10 = dg10 * f00 + g10 * df00)
    (hdf11 : df11 = df01 * g10 + f01 * dg10 + df00)
    (hdg01 : dg01 = f00 + t * df00 + f10 + t * df10)
    (hdg10 : dg10 = f01 + t * df01 + f00 + t * df00)
    (hdf00 : df00 = df00 * g00 + f00 * dg00 + df00 * t + f00)
    (hdg00 : dg00 = 2 * t * (f01 + f00 + f11 + f10) + t ^ 2 * (df01 + df00 + df11 + df10))
    (hF01 : F01 = F00 * g01 + f00 * G01) (hF10 : F10 = G10 * f00 + g10 * F00)
    (hF11 : F11 = F01 * g10 + f01 * G10 + t * df00 + F00)
    (hG01 : 2 * G01 = 2 * t * (t * df00 + F00) + t * f00 + 2 * t * (t * df10 + F10) + 2 * t * f10)
    (hG10 : 2 * G10 = 2 * t * (t * df01 + F01) + 2 * t * f01 + 2 * t * (t * df00 + F00) + t * f00)
    (hF00 : F00 = F00 * g00 + f00 * G00 + F00 * t)
    (hG00 : 2 * G00 = 2 * t ^ 2 * (t * df01 + F01) + 3 * t ^ 2 * f01 +
      2 * t ^ 2 * (t * df00 + F00) + 2 * t ^ 2 * f00 + 2 * t ^ 2 * (t * df11 + F11) +
      4 * t ^ 2 * f11 + 2 * t ^ 2 * (t * df10 + F10) + 3 * t ^ 2 * f10)
    (hreg : IsRegular (f00 * t + 1)) (h2 : IsRegular (2 : A)) :
    (sumAreaMatrix21012 t F00).mulVec ![1, f00, f00 ^ 2, f00 ^ 3] = 0 := by
  have hq : quartic21012 t f00 = 0 :=
    elim_21012_straight_of_isRegular hf01 hf10 hf11 hg01 hg10 hf00 hg00 hreg
  have hrow0 : 20 * F00 * f00 ^ 3 * t ^ 6 - 24 * F00 * f00 ^ 3 * t ^ 5 +
      4 * F00 * f00 ^ 3 * t ^ 4 - 20 * F00 * f00 ^ 2 * t ^ 5 + 4 * F00 * f00 ^ 2 * t ^ 4 +
      20 * F00 * f00 ^ 2 * t ^ 3 - 4 * F00 * f00 ^ 2 * t ^ 2 + 40 * F00 * f00 * t ^ 3 -
      48 * F00 * f00 * t ^ 2 + 8 * F00 * f00 * t - 35 * F00 * t ^ 3 + 42 * F00 * t ^ 2 -
      7 * F00 * t + 6 * f00 ^ 3 * t ^ 4 - 2 * f00 ^ 3 * t ^ 3 - 9 * f00 ^ 2 * t ^ 3 -
      4 * f00 ^ 2 * t ^ 2 + 2 * f00 ^ 2 * t - f00 * t ^ 2 + 13 * f00 * t - 4 * f00 -
      11 * t + 4 = 0 :=
    sumArea21012_row0_eq_zero hf01 hf10 hf11 hg01 hg10 hf00 hg00
      hdf01 hdf10 hdf11 hdg01 hdg10 hdf00 hdg00 hF01 hF10 hF11 hG01 hG10 hF00 hG00 hreg h2
  rw [quartic21012_def] at hq
  have hrow1 : (-20 * F00 * t ^ 3 + 24 * F00 * t ^ 2 - 4 * F00 * t - 6 * t + 2) * 1 +
      (-15 * F00 * t ^ 4 + 38 * F00 * t ^ 3 - 27 * F00 * t ^ 2 + 4 * F00 * t - 5 * t ^ 2 +
        8 * t - 2) * f00 +
      (-20 * F00 * t ^ 5 + 24 * F00 * t ^ 4 - 4 * F00 * t ^ 3 - 7 * t ^ 3 + 3 * t ^ 2) *
        f00 ^ 2 + (-3 * t ^ 4) * f00 ^ 3 = 0 := by
    linear_combination t * f00 * hrow0 -
      (20 * F00 * t ^ 3 - 24 * F00 * t ^ 2 + 4 * F00 * t + 6 * t - 2) * hq
  have hrow2 : 3 * 1 + (-20 * F00 * t ^ 3 + 24 * F00 * t ^ 2 - 4 * F00 * t - 9 * t - 1) * f00 +
      (-15 * F00 * t ^ 4 + 38 * F00 * t ^ 3 - 27 * F00 * t ^ 2 + 4 * F00 * t - 2 * t ^ 2 +
        14 * t - 2) * f00 ^ 2 +
      (-20 * F00 * t ^ 5 + 24 * F00 * t ^ 4 - 4 * F00 * t ^ 3 - 10 * t ^ 3) * f00 ^ 3 = 0 := by
    linear_combination f00 * hrow1 + 3 * hq
  have hv0 : ![1, f00, f00 ^ 2, f00 ^ 3] 0 = 1 := rfl
  have hv1 : ![1, f00, f00 ^ 2, f00 ^ 3] 1 = f00 := rfl
  have hv2 : ![1, f00, f00 ^ 2, f00 ^ 3] 2 = f00 ^ 2 := rfl
  have hv3 : ![1, f00, f00 ^ 2, f00 ^ 3] 3 = f00 ^ 3 := rfl
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, sumAreaMatrix21012_def, Fin.sum_univ_four,
      Matrix.of_apply, hv0, hv1, hv2, hv3, Pi.zero_apply]
  · linear_combination hrow0
  · linear_combination hrow1
  · linear_combination hrow2
  · linear_combination t * f00 * hrow2 -
      (-20 * F00 * t ^ 2 + 24 * F00 * t - 4 * F00 - 10) * hq

/-- Elimination identity `t ^ 2 * sumAreaPoly21012 t F00 = 0` via the `4 × 4` matrix determinant
method, without requiring regularity of `t`. -/
theorem elim_21012_sumArea_mul_t_sq {A : Type*} [CommRing A]
    {t f00 f01 f10 f11 g00 g01 g10 F00 F01 F10 F11 G00 G01 G10
      df00 df01 df10 df11 dg00 dg01 dg10 : A}
    (hf01 : f01 = f00 * g01) (hf10 : f10 = g10 * f00) (hf11 : f11 = f01 * g10 + f00)
    (hg01 : g01 = t * f00 + t * f10) (hg10 : g10 = t * f01 + t * f00)
    (hf00 : f00 = f00 * g00 + f00 * t + 1)
    (hg00 : g00 = t ^ 2 * f01 + t ^ 2 * f00 + t ^ 2 * f11 + t ^ 2 * f10)
    (hdf01 : df01 = df00 * g01 + f00 * dg01) (hdf10 : df10 = dg10 * f00 + g10 * df00)
    (hdf11 : df11 = df01 * g10 + f01 * dg10 + df00)
    (hdg01 : dg01 = f00 + t * df00 + f10 + t * df10)
    (hdg10 : dg10 = f01 + t * df01 + f00 + t * df00)
    (hdf00 : df00 = df00 * g00 + f00 * dg00 + df00 * t + f00)
    (hdg00 : dg00 = 2 * t * (f01 + f00 + f11 + f10) + t ^ 2 * (df01 + df00 + df11 + df10))
    (hF01 : F01 = F00 * g01 + f00 * G01) (hF10 : F10 = G10 * f00 + g10 * F00)
    (hF11 : F11 = F01 * g10 + f01 * G10 + t * df00 + F00)
    (hG01 : 2 * G01 = 2 * t * (t * df00 + F00) + t * f00 + 2 * t * (t * df10 + F10) + 2 * t * f10)
    (hG10 : 2 * G10 = 2 * t * (t * df01 + F01) + 2 * t * f01 + 2 * t * (t * df00 + F00) + t * f00)
    (hF00 : F00 = F00 * g00 + f00 * G00 + F00 * t)
    (hG00 : 2 * G00 = 2 * t ^ 2 * (t * df01 + F01) + 3 * t ^ 2 * f01 +
      2 * t ^ 2 * (t * df00 + F00) + 2 * t ^ 2 * f00 + 2 * t ^ 2 * (t * df11 + F11) +
      4 * t ^ 2 * f11 + 2 * t ^ 2 * (t * df10 + F10) + 3 * t ^ 2 * f10)
    (hreg : IsRegular (f00 * t + 1)) (h2 : IsRegular (2 : A)) :
    t ^ 2 * sumAreaPoly21012 t F00 = 0 := by
  have hmulVec := elim_21012_sumArea_mulVec hf01 hf10 hf11 hg01 hg10 hf00 hg00
    hdf01 hdf10 hdf11 hdg01 hdg10 hdf00 hdg00 hF01 hF10 hF11 hG01 hG10 hF00 hG00 hreg h2
  have hdet : (sumAreaMatrix21012 t F00).det = 0 :=
    Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hmulVec (i := 0)
      (by simp)
  rwa [sumAreaMatrix21012_det] at hdet

/-- Degree-4 sum-of-areas algebraic equation `sumAreaPoly21012 t F00 = 0` over any commutative
ring with `f00 * t + 1`, `2`, and `t` regular. -/
theorem elim_21012_sumArea_of_isRegular {A : Type*} [CommRing A]
    {t f00 f01 f10 f11 g00 g01 g10 F00 F01 F10 F11 G00 G01 G10
      df00 df01 df10 df11 dg00 dg01 dg10 : A}
    (hf01 : f01 = f00 * g01) (hf10 : f10 = g10 * f00) (hf11 : f11 = f01 * g10 + f00)
    (hg01 : g01 = t * f00 + t * f10) (hg10 : g10 = t * f01 + t * f00)
    (hf00 : f00 = f00 * g00 + f00 * t + 1)
    (hg00 : g00 = t ^ 2 * f01 + t ^ 2 * f00 + t ^ 2 * f11 + t ^ 2 * f10)
    (hdf01 : df01 = df00 * g01 + f00 * dg01) (hdf10 : df10 = dg10 * f00 + g10 * df00)
    (hdf11 : df11 = df01 * g10 + f01 * dg10 + df00)
    (hdg01 : dg01 = f00 + t * df00 + f10 + t * df10)
    (hdg10 : dg10 = f01 + t * df01 + f00 + t * df00)
    (hdf00 : df00 = df00 * g00 + f00 * dg00 + df00 * t + f00)
    (hdg00 : dg00 = 2 * t * (f01 + f00 + f11 + f10) + t ^ 2 * (df01 + df00 + df11 + df10))
    (hF01 : F01 = F00 * g01 + f00 * G01) (hF10 : F10 = G10 * f00 + g10 * F00)
    (hF11 : F11 = F01 * g10 + f01 * G10 + t * df00 + F00)
    (hG01 : 2 * G01 = 2 * t * (t * df00 + F00) + t * f00 + 2 * t * (t * df10 + F10) + 2 * t * f10)
    (hG10 : 2 * G10 = 2 * t * (t * df01 + F01) + 2 * t * f01 + 2 * t * (t * df00 + F00) + t * f00)
    (hF00 : F00 = F00 * g00 + f00 * G00 + F00 * t)
    (hG00 : 2 * G00 = 2 * t ^ 2 * (t * df01 + F01) + 3 * t ^ 2 * f01 +
      2 * t ^ 2 * (t * df00 + F00) + 2 * t ^ 2 * f00 + 2 * t ^ 2 * (t * df11 + F11) +
      4 * t ^ 2 * f11 + 2 * t ^ 2 * (t * df10 + F10) + 3 * t ^ 2 * f10)
    (hreg : IsRegular (f00 * t + 1)) (h2 : IsRegular (2 : A)) (ht : IsRegular t) :
    sumAreaPoly21012 t F00 = 0 :=
  (ht.pow 2).left (by
    simpa [mul_zero] using elim_21012_sumArea_mul_t_sq hf01 hf10 hf11 hg01 hg10 hf00 hg00
      hdf01 hdf10 hdf11 hdg01 hdg10 hdf00 hdg00 hF01 hF10 hF11 hG01 hG10 hF00 hG00 hreg h2)

/-- Degree-4 sum-of-areas algebraic equation `sumAreaPoly21012 t F00 = 0` over any `ℚ`-algebra
from the straight, `t`-differentiated, and rational `[Y^1]` area equations. -/
theorem elim_21012_sumArea {A : Type*} [CommRing A] [Algebra ℚ A]
    {t f00 f01 f10 f11 g00 g01 g10 F00 F01 F10 F11 G00 G01 G10
      df00 df01 df10 df11 dg00 dg01 dg10 : A}
    (hf01 : f01 = f00 * g01) (hf10 : f10 = g10 * f00) (hf11 : f11 = f01 * g10 + f00)
    (hg01 : g01 = t * f00 + t * f10) (hg10 : g10 = t * f01 + t * f00)
    (hf00 : f00 = f00 * g00 + f00 * t + 1)
    (hg00 : g00 = t ^ 2 * f01 + t ^ 2 * f00 + t ^ 2 * f11 + t ^ 2 * f10)
    (hdf01 : df01 = df00 * g01 + f00 * dg01) (hdf10 : df10 = dg10 * f00 + g10 * df00)
    (hdf11 : df11 = df01 * g10 + f01 * dg10 + df00)
    (hdg01 : dg01 = f00 + t * df00 + f10 + t * df10)
    (hdg10 : dg10 = f01 + t * df01 + f00 + t * df00)
    (hdf00 : df00 = df00 * g00 + f00 * dg00 + df00 * t + f00)
    (hdg00 : dg00 = 2 * t * (f01 + f00 + f11 + f10) + t ^ 2 * (df01 + df00 + df11 + df10))
    (hF01 : F01 = F00 * g01 + f00 * G01) (hF10 : F10 = G10 * f00 + g10 * F00)
    (hF11 : F11 = F01 * g10 + f01 * G10 + t * df00 + F00)
    (hG01 : G01 = t * (t * df00 + F00) + (1 / 2 : ℚ) • (t * f00) +
      t * (t * df10 + F10) + t * f10)
    (hG10 : G10 = t * (t * df01 + F01) + t * f01 +
      t * (t * df00 + F00) + (1 / 2 : ℚ) • (t * f00))
    (hF00 : F00 = F00 * g00 + f00 * G00 + F00 * t)
    (hG00 : G00 = t ^ 2 * (t * df01 + F01) + (3 / 2 : ℚ) • (t ^ 2 * f01) +
      t ^ 2 * (t * df00 + F00) + t ^ 2 * f00 + t ^ 2 * (t * df11 + F11) +
      2 * t ^ 2 * f11 + t ^ 2 * (t * df10 + F10) + (3 / 2 : ℚ) • (t ^ 2 * f10))
    (hreg : IsRegular (f00 * t + 1)) (ht : IsRegular t) :
    sumAreaPoly21012 t F00 = 0 := by
  have h12 : (2 : ℚ) * (1 / 2 : ℚ) = 1 := by norm_num
  have h32 : (2 : ℚ) * (3 / 2 : ℚ) = 3 := by norm_num
  have h2unit : IsUnit (2 : A) := isUnit_iff_exists_inv.mpr ⟨algebraMap ℚ A (1 / 2), by
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul, h12, map_one]⟩
  have h2half (x : A) : (2 : A) * ((1 / 2 : ℚ) • x) = x := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap ℚ A) 2, ← map_mul, h12,
      map_one, one_mul]
  have h2threeHalf (x : A) : (2 : A) * ((3 / 2 : ℚ) • x) = 3 * x := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap ℚ A) 2, ← map_mul, h32, map_ofNat]
  have hG01' : 2 * G01 =
      2 * t * (t * df00 + F00) + t * f00 + 2 * t * (t * df10 + F10) + 2 * t * f10 := by
    linear_combination congrArg (2 * ·) hG01 + h2half (t * f00)
  have hG10' : 2 * G10 =
      2 * t * (t * df01 + F01) + 2 * t * f01 + 2 * t * (t * df00 + F00) + t * f00 := by
    linear_combination congrArg (2 * ·) hG10 + h2half (t * f00)
  have hG00' : 2 * G00 = 2 * t ^ 2 * (t * df01 + F01) + 3 * t ^ 2 * f01 +
      2 * t ^ 2 * (t * df00 + F00) + 2 * t ^ 2 * f00 + 2 * t ^ 2 * (t * df11 + F11) +
      4 * t ^ 2 * f11 + 2 * t ^ 2 * (t * df10 + F10) + 3 * t ^ 2 * f10 := by
    linear_combination
      congrArg (2 * ·) hG00 + h2threeHalf (t ^ 2 * f01) + h2threeHalf (t ^ 2 * f10)
  exact elim_21012_sumArea_of_isRegular hf01 hf10 hf11 hg01 hg10 hf00 hg00
    hdf01 hdf10 hdf11 hdg01 hdg10 hdf00 hdg00 hF01 hF10 hF11 hG01' hG10' hF00 hG00'
    hreg h2unit.isRegular ht

end Papers.arxiv_2305_09030
