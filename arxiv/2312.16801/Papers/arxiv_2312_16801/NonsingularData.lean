module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Laplagne, "Sum of squares
   decomposition of positive polynomials with rational coefficients", arXiv:2312.16801,
   https://arxiv.org/abs/2312.16801v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Santiago Laplagne, "Sum of squares decomposition of positive polynomials with rational
coefficients", arXiv:2312.16801 (arXiv:2312.16801v1; Journal of Pure and Applied Algebra,
2024, https://doi.org/10.1016/j.jpaa.2024.107631), https://arxiv.org/abs/2312.16801v1.
Copyright © 2023–2024 Santiago Laplagne. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see
Section 5 of CC BY 4.0). This Lean 4 formalization is an AI-generated adaptation of the
source preprint; no endorsement by the author is implied.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.CharZero.Defs

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2312_16801.NonsingularGroebner

/-!
# Certified `y`-Side Multiplication Matrices and Modular Invertibility Data

This module provides the `5`-local multiplication matrices and `ZMod 5` invertibility certificates
used in the nonsingularity proof for Section 4 of Santiago Laplagne, *"Sum of squares decomposition
of positive polynomials with rational coefficients"* (`arXiv:2312.16801v1`).

Using the 11-element reduced Gröbner basis from `NonsingularGroebner`, we construct the `27 × 27`
multiplication matrices for `(y₀, y₁, y₃)` and `2 u = 2 x₂² / y₂²` over `ℤ_(5) ⊂ ℚ`, and verify via
explicit `ZMod 5` inverses that `u` cannot equal `0`, `1`, or any root of the `x`-side degree-3 or
degree-5 eliminants.

## Main declarations

* `LaplagneSOS.ySide_no_root`: rules out `u ∈ {0, 1}` and all roots of the `x`-side degree-3
  and degree-5 eliminants for any characteristic-`0` solution of the `y`-side gradient system with
  `y₂ ≠ 0`.

## Source correspondence

* Section `\label{section:hyper}` (`arXiv:2312.16801v1`, Section 4): `y`-side modular
  invertibility certificates supporting nonsingularity of `{h = 0}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace LaplagneSOS

open scoped Matrix

/-! ### `5`-local rationals and reduction modulo `5` -/

section FiveLocalRing

private lemma mod5_mul_ne_zero {a b : ℕ} (ha : a % 5 ≠ 0) (hb : b % 5 ≠ 0) :
    (a * b) % 5 ≠ 0 := by
  intro h
  rcases (by decide : Nat.Prime 5).dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with h5 | h5
  · exact ha (Nat.mod_eq_zero_of_dvd h5)
  · exact hb (Nat.mod_eq_zero_of_dvd h5)

private def fiveLocal : Subring ℚ where
  carrier := {q : ℚ | q.den % 5 ≠ 0}
  mul_mem' {p q} hp hq h :=
    mod5_mul_ne_zero hp hq (Nat.mod_eq_zero_of_dvd
      (dvd_trans (Nat.dvd_of_mod_eq_zero h) (Rat.mul_den_dvd p q)))
  one_mem' := by decide
  add_mem' {p q} hp hq h :=
    mod5_mul_ne_zero hp hq (Nat.mod_eq_zero_of_dvd
      (dvd_trans (Nat.dvd_of_mod_eq_zero h) (Rat.add_den_dvd p q)))
  zero_mem' := by decide
  neg_mem' {q} hq := by simpa using hq

private def zmod5InvNat (b : ℕ) : ℕ :=
  match b % 5 with | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | _ => 0

private def zmod5Inv (b : ℕ) : ZMod 5 := (zmod5InvNat b : ℕ)

private lemma natCast_zmod5_mod (n : ℕ) : ((n % 5 : ℕ) : ZMod 5) = (n : ZMod 5) := by
  conv_rhs => rw [← Nat.div_add_mod n 5]
  push_cast
  have h5 : (5 : ZMod 5) = 0 := by decide
  rw [h5, zero_mul, zero_add]

private lemma zmod5Inv_mul (b : ℕ) (hb : b % 5 ≠ 0) : (b : ZMod 5) * zmod5Inv b = 1 := by
  rw [← natCast_zmod5_mod b, zmod5Inv, zmod5InvNat]
  have hlt : b % 5 < 5 := Nat.mod_lt b (by decide)
  rcases (by omega : b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4) with h | h | h | h <;>
    rw [h] <;> decide

private lemma zmod5Inv_mul_eq {a b : ℕ} (ha : a % 5 ≠ 0) (hb : b % 5 ≠ 0) :
    zmod5Inv (a * b) = zmod5Inv a * zmod5Inv b := by
  have hab := zmod5Inv_mul (a * b) (mod5_mul_ne_zero ha hb)
  have hia := zmod5Inv_mul a ha
  have hib := zmod5Inv_mul b hb
  calc
    zmod5Inv (a * b) = ((a : ZMod 5) * zmod5Inv a) * ((b : ZMod 5) * zmod5Inv b) *
        zmod5Inv (a * b) := by rw [hia, hib, one_mul, one_mul]
    _ = (zmod5Inv a * zmod5Inv b) * (((a * b : ℕ) : ZMod 5) * zmod5Inv (a * b)) := by
        push_cast; ring
    _ = zmod5Inv a * zmod5Inv b := by rw [hab, mul_one]

private lemma rat_cross_mul {q : ℚ} {a : ℤ} {b : ℕ} (hb : b ≠ 0)
    (hq : q = (a : ℚ) / (b : ℚ)) : q.num * (b : ℤ) = a * (q.den : ℤ) := by
  have hq' : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by rwa [Rat.num_div_den]
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hq2 : ((q.num * (b : ℤ) : ℤ) : ℚ) = ((a * (q.den : ℤ) : ℤ) : ℚ) := by
    push_cast; linarith [(div_eq_div_iff hden0 hb0).mp hq']
  exact Int.cast_injective hq2

private def mkR5 (a : ℤ) (b : ℕ) (hb : b % 5 ≠ 0) : fiveLocal :=
  ⟨(a : ℚ) / (b : ℚ), fun h ↦ by
    have hb0 : b ≠ 0 := fun h0 ↦ hb (by simp [h0])
    have hmul := rat_cross_mul hb0 (rfl : ((a : ℚ) / (b : ℚ)) = (a : ℚ) / (b : ℚ))
    have hdvd : (((a : ℚ) / (b : ℚ)).den : ℕ) ∣ ((a : ℚ) / (b : ℚ)).num.natAbs * b := by
      have hnat : ((a : ℚ) / (b : ℚ)).num.natAbs * b = a.natAbs * ((a : ℚ) / (b : ℚ)).den := by
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hmul
      exact ⟨a.natAbs, by linarith⟩
    have hred := ((a : ℚ) / (b : ℚ)).reduced.symm.dvd_of_dvd_mul_left hdvd
    exact hb (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hred))⟩

private lemma toZMod5_eq_of_eq {q : fiveLocal} {a : ℤ} {b : ℕ} (hb : b % 5 ≠ 0)
    (hq : q.1 = (a : ℚ) / (b : ℚ)) :
    (q.1.num : ZMod 5) * zmod5Inv q.1.den = (a : ZMod 5) * zmod5Inv b := by
  have hb0 : b ≠ 0 := fun h0 ↦ hb (by simp [h0])
  have hz : (q.1.num : ZMod 5) * (b : ZMod 5) = (a : ZMod 5) * (q.1.den : ZMod 5) := by
    simpa [Int.cast_mul, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ZMod 5) (rat_cross_mul hb0 hq)
  have hinvq := zmod5Inv_mul q.1.den q.2
  have hinvb := zmod5Inv_mul b hb
  calc
    (q.1.num : ZMod 5) * zmod5Inv q.1.den
      = (q.1.num : ZMod 5) * ((b : ZMod 5) * zmod5Inv b) * zmod5Inv q.1.den := by
          rw [hinvb, mul_one]
    _ = ((q.1.num : ZMod 5) * (b : ZMod 5)) * zmod5Inv b * zmod5Inv q.1.den := by ring
    _ = ((a : ZMod 5) * (q.1.den : ZMod 5)) * zmod5Inv b * zmod5Inv q.1.den := by rw [hz]
    _ = (a : ZMod 5) * zmod5Inv b * ((q.1.den : ZMod 5) * zmod5Inv q.1.den) := by ring
    _ = (a : ZMod 5) * zmod5Inv b := by rw [hinvq, mul_one]

private def toZMod5 : fiveLocal →+* ZMod 5 where
  toFun q := (q.1.num : ZMod 5) * zmod5Inv q.1.den
  map_one' := by decide
  map_mul' p q := by
    have hq : (p * q).1 = ((p.1.num * q.1.num : ℤ) : ℚ) / ((p.1.den * q.1.den : ℕ) : ℚ) := by
      change p.1 * q.1 = _
      conv_lhs => rw [← Rat.num_div_den p.1, ← Rat.num_div_den q.1]
      push_cast; ring
    rw [toZMod5_eq_of_eq (mod5_mul_ne_zero p.2 q.2) hq, zmod5Inv_mul_eq p.2 q.2]
    push_cast; ring
  map_zero' := by decide
  map_add' p q := by
    have hq : (p + q).1 =
        ((p.1.num * (q.1.den : ℤ) + q.1.num * (p.1.den : ℤ) : ℤ) : ℚ) /
          ((p.1.den * q.1.den : ℕ) : ℚ) := by
      change p.1 + q.1 = _
      have hp0 : (p.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.1.den_nz
      have hq0 : (q.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.1.den_nz
      conv_lhs => rw [← Rat.num_div_den p.1, ← Rat.num_div_den q.1]
      push_cast; field_simp [hp0, hq0]
    rw [toZMod5_eq_of_eq (mod5_mul_ne_zero p.2 q.2) hq, zmod5Inv_mul_eq p.2 q.2]
    have hinv_p := zmod5Inv_mul _ p.2
    have hinv_q := zmod5Inv_mul _ q.2
    push_cast
    calc
      ((p.1.num : ZMod 5) * (q.1.den : ZMod 5) + (q.1.num : ZMod 5) * (p.1.den : ZMod 5)) *
          (zmod5Inv p.1.den * zmod5Inv q.1.den)
        = (p.1.num : ZMod 5) * zmod5Inv p.1.den * ((q.1.den : ZMod 5) * zmod5Inv q.1.den) +
            (q.1.num : ZMod 5) * zmod5Inv q.1.den * ((p.1.den : ZMod 5) * zmod5Inv p.1.den) := by
          ring
      _ = (p.1.num : ZMod 5) * zmod5Inv p.1.den + (q.1.num : ZMod 5) * zmod5Inv q.1.den := by
          rw [hinv_q, hinv_p, mul_one, mul_one]

private lemma toZMod5_mkR5 (a : ℤ) (b : ℕ) (hb : b % 5 ≠ 0) :
    toZMod5 (mkR5 a b hb) = (a : ZMod 5) * zmod5Inv b :=
  toZMod5_eq_of_eq hb rfl

private noncomputable def toField (K : Type*) [Field K] [CharZero K] : fiveLocal →+* K :=
  (Rat.castHom K).comp fiveLocal.subtype

private lemma toField_injective (K : Type*) [Field K] [CharZero K] :
    Function.Injective (toField K) :=
  (RingHom.injective (Rat.castHom K)).comp Subtype.val_injective

private lemma toField_mkR5 {K : Type*} [Field K] [CharZero K]
    (a : ℤ) (b : ℕ) (hb : b % 5 ≠ 0) :
    toField K (mkR5 a b hb) = (a : K) / (b : K) := by
  change (((a : ℚ) / (b : ℚ) : ℚ) : K) = (a : K) / (b : K); push_cast; rfl


private abbrev Exp3 := ℕ × ℕ × ℕ

private def evalMon {K : Type*} [CommRing K] (y0 y1 y3 : K) (e : Exp3) : K :=
  y0 ^ e.1 * y1 ^ e.2.1 * y3 ^ e.2.2

private def yBasisExp (i : Fin 27) : Exp3 :=
  match i.1 with
  | 0 => (0, 0, 0)  | 1 => (0, 0, 1)  | 2 => (0, 0, 2)  | 3 => (0, 0, 3)  | 4 => (0, 0, 4)
  | 5 => (0, 0, 5)  | 6 => (0, 0, 6)  | 7 => (0, 1, 0)  | 8 => (0, 1, 1)  | 9 => (0, 1, 2)
  | 10 => (0, 1, 3) | 11 => (0, 1, 4) | 12 => (0, 2, 0) | 13 => (0, 2, 1) | 14 => (0, 2, 2)
  | 15 => (0, 3, 0) | 16 => (1, 0, 0) | 17 => (1, 0, 1) | 18 => (1, 0, 2) | 19 => (1, 0, 3)
  | 20 => (1, 0, 4) | 21 => (1, 1, 0) | 22 => (1, 1, 1) | 23 => (1, 1, 2) | 24 => (2, 0, 0)
  | 25 => (2, 0, 1) | _ => (2, 0, 2)

private def gLeadExp : Fin 11 → Exp3
  | ⟨0, _⟩ => (3, 0, 0) | ⟨1, _⟩ => (2, 1, 0) | ⟨2, _⟩ => (1, 2, 0) | ⟨3, _⟩ => (0, 4, 0)
  | ⟨4, _⟩ => (0, 3, 1) | ⟨5, _⟩ => (2, 0, 3) | ⟨6, _⟩ => (1, 1, 3) | ⟨7, _⟩ => (0, 2, 3)
  | ⟨8, _⟩ => (1, 0, 5) | ⟨9, _⟩ => (0, 1, 5) | ⟨10, _⟩ => (0, 0, 7)

private lemma yBasisExp_eq : ∀ j : Fin 27, yBasisExp j = ySideBasisExp j := by decide
private lemma gLeadExp_eq : ∀ k : Fin 11, gLeadExp k = ySideLeadExp k := by decide

private def yBasisVec {K : Type*} [CommRing K] (y0 y1 y3 : K) (j : Fin 27) : K :=
  evalMon y0 y1 y3 (yBasisExp j)

private def gR5 (k : Fin 11) (j : Fin 27) : fiveLocal :=
  mkR5 (ySideTailVec k)[j] (ySideLeadCoeff k) (ySideLeadCoeff_mod5_ne_zero k)

private def gZ5 (k : Fin 11) (j : Fin 27) : ZMod 5 :=
  ((ySideTailVec k)[j] : ZMod 5) * zmod5Inv (ySideLeadCoeff k)

private lemma toZMod5_gR5 (k : Fin 11) (j : Fin 27) : toZMod5 (gR5 k j) = gZ5 k j :=
  toZMod5_mkR5 _ _ _

private lemma gR5_dotProduct_of_groebner {K : Type*} [Field K] [CharZero K] {y0 y1 y3 : K}
    (hd0 : 4 * y0 * (y0 ^ 2 - y3 ^ 2) +
      2 * (-2 * y0 - y1 - 1 + y3) *
        (-y0 ^ 2 - y0 * y1 - y0 + y0 * y3 - y1 + y1 * y3 + y3) = 0)
    (hd1 : 4 * y1 * (y1 ^ 2 - y3 ^ 2) +
      2 * (-y0 - 1 + y3) *
        (-y0 ^ 2 - y0 * y1 - y0 + y0 * y3 - y1 + y1 * y3 + y3) = 0)
    (hd3 : -4 * y3 * ((y0 ^ 2 - y3 ^ 2) + (y1 ^ 2 - y3 ^ 2) + (1 - y3 ^ 2)) +
      2 * (y0 + y1 + 1) *
        (-y0 ^ 2 - y0 * y1 - y0 + y0 * y3 - y1 + y1 * y3 + y3) = 0)
    (k : Fin 11) :
    (fun j ↦ toField K (gR5 k j)) ⬝ᵥ yBasisVec y0 y1 y3 = evalMon y0 y1 y3 (gLeadExp k) := by
  have hlc0 : (ySideLeadCoeff k : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr fun h ↦ ySideLeadCoeff_mod5_ne_zero k (by simp [h])
  have h2 : ∑ j : Fin 27, ((ySideTailVec k)[j] : K) * yBasisVec y0 y1 y3 j =
      (ySideLeadCoeff k : K) * evalMon y0 y1 y3 (gLeadExp k) := by
    have h := ySideGroebner_sum_eq hd0 hd1 hd3 k
    simpa only [← yBasisExp_eq, ← gLeadExp_eq, yBasisVec, evalMon] using h
  have hsum : (fun j ↦ toField K (gR5 k j)) ⬝ᵥ yBasisVec y0 y1 y3 =
      (∑ j : Fin 27, ((ySideTailVec k)[j] : K) * yBasisVec y0 y1 y3 j) *
        (ySideLeadCoeff k : K)⁻¹ := by
    simp only [dotProduct, gR5, toField_mkR5, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, h2, mul_assoc, mul_comm (evalMon y0 y1 y3 (gLeadExp k)), ← mul_assoc,
    mul_inv_cancel₀ hlc0, one_mul]

end FiveLocalRing

/-! ### Polymorphic multiplication matrices and fast `ZMod 5` certificates -/

section YSideMatrices

private def unitRow {R : Type*} [Semiring R] (j0 : Fin 27) : Fin 27 → R :=
  fun j ↦ if j = j0 then 1 else 0

private def mkM3 {R : Type*} [CommRing R] (g : Fin 11 → Fin 27 → R) :
    Matrix (Fin 27) (Fin 27) R :=
  Matrix.of fun i ↦ match i.1 with
    | 0 => unitRow 1   | 1 => unitRow 2   | 2 => unitRow 3   | 3 => unitRow 4
    | 4 => unitRow 5   | 5 => unitRow 6   | 6 => g 10        | 7 => unitRow 8
    | 8 => unitRow 9   | 9 => unitRow 10  | 10 => unitRow 11 | 11 => g 9
    | 12 => unitRow 13 | 13 => unitRow 14 | 14 => g 7        | 15 => g 4
    | 16 => unitRow 17 | 17 => unitRow 18 | 18 => unitRow 19 | 19 => unitRow 20
    | 20 => g 8        | 21 => unitRow 22 | 22 => unitRow 23 | 23 => g 6
    | 24 => unitRow 25 | 25 => unitRow 26 | _ => g 5

private def mkM1 {R : Type*} [CommRing R] (g : Fin 11 → Fin 27 → R)
    (M3 : Matrix (Fin 27) (Fin 27) R) : Matrix (Fin 27) (Fin 27) R :=
  Matrix.of fun i ↦ match i.1 with
    | 0 => unitRow 7               | 1 => unitRow 8   | 2 => unitRow 9   | 3 => unitRow 10
    | 4 => unitRow 11              | 5 => g 9         | 6 => Matrix.vecMul (g 9) M3
    | 7 => unitRow 12              | 8 => unitRow 13  | 9 => unitRow 14  | 10 => g 7
    | 11 => Matrix.vecMul (g 7) M3 | 12 => unitRow 15 | 13 => g 4
    | 14 => Matrix.vecMul (g 4) M3 | 15 => g 3        | 16 => unitRow 21 | 17 => unitRow 22
    | 18 => unitRow 23             | 19 => g 6        | 20 => Matrix.vecMul (g 6) M3
    | 21 => g 2                    | 22 => Matrix.vecMul (g 2) M3
    | 23 => Matrix.vecMul (Matrix.vecMul (g 2) M3) M3
    | 24 => g 1                    | 25 => Matrix.vecMul (g 1) M3
    | _ => Matrix.vecMul (Matrix.vecMul (g 1) M3) M3

private def mkM0 {R : Type*} [CommRing R] (g : Fin 11 → Fin 27 → R)
    (M1 M3 : Matrix (Fin 27) (Fin 27) R) : Matrix (Fin 27) (Fin 27) R :=
  Matrix.of fun i ↦ match i.1 with
    | 0 => unitRow 16              | 1 => unitRow 17  | 2 => unitRow 18  | 3 => unitRow 19
    | 4 => unitRow 20              | 5 => g 8         | 6 => Matrix.vecMul (g 8) M3
    | 7 => unitRow 21              | 8 => unitRow 22  | 9 => unitRow 23  | 10 => g 6
    | 11 => Matrix.vecMul (g 6) M3 | 12 => g 2        | 13 => Matrix.vecMul (g 2) M3
    | 14 => Matrix.vecMul (Matrix.vecMul (g 2) M3) M3
    | 15 => Matrix.vecMul (g 2) M1 | 16 => unitRow 24 | 17 => unitRow 25 | 18 => unitRow 26
    | 19 => g 5                    | 20 => Matrix.vecMul (g 5) M3        | 21 => g 1
    | 22 => Matrix.vecMul (g 1) M3 | 23 => Matrix.vecMul (Matrix.vecMul (g 1) M3) M3
    | 24 => g 0                    | 25 => Matrix.vecMul (g 0) M3
    | _ => Matrix.vecMul (Matrix.vecMul (g 0) M3) M3

private def mkQ4 {R : Type*} [CommRing R] (M0 M1 M3 : Matrix (Fin 27) (Fin 27) R) :
    Matrix (Fin 27) (Fin 27) R :=
  -(M0 * (M0 + M1 + 1 - M3)) - M1 * (1 - M3) + M3

private def mkM2uFromQ4 {R : Type*} [CommRing R] (M0 M1 M3 Q4 : Matrix (Fin 27) (Fin 27) R) :
    Matrix (Fin 27) (Fin 27) R :=
  (4 : ℤ) • (1 : Matrix (Fin 27) (Fin 27) R) - (2 : ℤ) • (M3 * M3) + (-M0 - M1 + M3) * Q4

private lemma map_unitRow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (j0 j : Fin 27) :
    φ (unitRow j0 j) = unitRow j0 j := by by_cases h : j = j0 <;> simp [unitRow, h]

private lemma map_vecMul_apply {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r : Fin 27 → R) (M : Matrix (Fin 27) (Fin 27) R) (j : Fin 27) :
    φ (Matrix.vecMul r M j) = Matrix.vecMul (fun k ↦ φ (r k)) (M.map φ) j := by
  simp [Matrix.vecMul, dotProduct, map_sum, map_mul]

private lemma map_mkM3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : Fin 11 → Fin 27 → R) : (mkM3 g).map φ = mkM3 (fun k j ↦ φ (g k j)) := by
  ext i j; fin_cases i <;> simp only [Matrix.map_apply, mkM3, Matrix.of_apply, map_unitRow]

private lemma map_mkM1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : Fin 11 → Fin 27 → R) (M3 : Matrix (Fin 27) (Fin 27) R) :
    (mkM1 g M3).map φ = mkM1 (fun k j ↦ φ (g k j)) (M3.map φ) := by
  ext i j
  fin_cases i <;>
    simp only [Matrix.map_apply, mkM1, Matrix.of_apply, map_unitRow, map_vecMul_apply]

private lemma map_mkM0 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : Fin 11 → Fin 27 → R) (M1 M3 : Matrix (Fin 27) (Fin 27) R) :
    (mkM0 g M1 M3).map φ = mkM0 (fun k j ↦ φ (g k j)) (M1.map φ) (M3.map φ) := by
  ext i j
  fin_cases i <;>
    simp only [Matrix.map_apply, mkM0, Matrix.of_apply, map_unitRow, map_vecMul_apply]

private lemma unitRow_dotProduct {K : Type*} [CommRing K] (j0 : Fin 27) (v : Fin 27 → K) :
    unitRow j0 ⬝ᵥ v = v j0 := by
  simp only [dotProduct, unitRow]
  rw [Finset.sum_eq_single j0]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ j0) h

private lemma vecMul_dotProduct_mulVec {K : Type*} [CommRing K]
    {M : Matrix (Fin 27) (Fin 27) K} {v r : Fin 27 → K} {a b : K}
    (hM : M *ᵥ v = a • v) (hr : r ⬝ᵥ v = b) : Matrix.vecMul r M ⬝ᵥ v = a * b := by
  rw [← Matrix.dotProduct_mulVec, hM, dotProduct_smul, smul_eq_mul, hr]

private lemma fin27_val_ofNat (n : ℕ) :
    (no_index (OfNat.ofNat n) : Fin 27).1 = n % 27 := rfl

private lemma mulVec_mkM3 {K : Type*} [CommRing K] {g : Fin 11 → Fin 27 → K} {y0 y1 y3 : K}
    (hg : ∀ k : Fin 11, g k ⬝ᵥ yBasisVec y0 y1 y3 = evalMon y0 y1 y3 (gLeadExp k)) :
    mkM3 g *ᵥ yBasisVec y0 y1 y3 = y3 • yBasisVec y0 y1 y3 := by
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, mkM3, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      unitRow_dotProduct, hg, yBasisVec, yBasisExp, gLeadExp, evalMon, fin27_val_ofNat,
      Nat.reduceMod] <;> ring

private lemma mulVec_mkM1 {K : Type*} [CommRing K] {g : Fin 11 → Fin 27 → K}
    {M3 : Matrix (Fin 27) (Fin 27) K} {y0 y1 y3 : K}
    (hg : ∀ k : Fin 11, g k ⬝ᵥ yBasisVec y0 y1 y3 = evalMon y0 y1 y3 (gLeadExp k))
    (hM3 : M3 *ᵥ yBasisVec y0 y1 y3 = y3 • yBasisVec y0 y1 y3) :
    mkM1 g M3 *ᵥ yBasisVec y0 y1 y3 = y1 • yBasisVec y0 y1 y3 := by
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, mkM1, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      unitRow_dotProduct, vecMul_dotProduct_mulVec hM3, hg, yBasisVec, yBasisExp, gLeadExp,
      evalMon, fin27_val_ofNat, Nat.reduceMod] <;> ring

private lemma mulVec_mkM0 {K : Type*} [CommRing K] {g : Fin 11 → Fin 27 → K}
    {M1 M3 : Matrix (Fin 27) (Fin 27) K} {y0 y1 y3 : K}
    (hg : ∀ k : Fin 11, g k ⬝ᵥ yBasisVec y0 y1 y3 = evalMon y0 y1 y3 (gLeadExp k))
    (hM1 : M1 *ᵥ yBasisVec y0 y1 y3 = y1 • yBasisVec y0 y1 y3)
    (hM3 : M3 *ᵥ yBasisVec y0 y1 y3 = y3 • yBasisVec y0 y1 y3) :
    mkM0 g M1 M3 *ᵥ yBasisVec y0 y1 y3 = y0 • yBasisVec y0 y1 y3 := by
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, mkM0, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      unitRow_dotProduct, vecMul_dotProduct_mulVec hM3, vecMul_dotProduct_mulVec hM1, hg,
      yBasisVec, yBasisExp, gLeadExp, evalMon, fin27_val_ofNat, Nat.reduceMod] <;> ring

private lemma mulVec_add_eig {K : Type*} [CommRing K] {M N : Matrix (Fin 27) (Fin 27) K}
    {v : Fin 27 → K} {a b : K} (hM : M *ᵥ v = a • v) (hN : N *ᵥ v = b • v) :
    (M + N) *ᵥ v = (a + b) • v := by rw [Matrix.add_mulVec, hM, hN, add_smul]

private lemma mulVec_sub_eig {K : Type*} [CommRing K] {M N : Matrix (Fin 27) (Fin 27) K}
    {v : Fin 27 → K} {a b : K} (hM : M *ᵥ v = a • v) (hN : N *ᵥ v = b • v) :
    (M - N) *ᵥ v = (a - b) • v := by rw [Matrix.sub_mulVec, hM, hN, sub_smul]

private lemma mulVec_mul_eig {K : Type*} [CommRing K] {M N : Matrix (Fin 27) (Fin 27) K}
    {v : Fin 27 → K} {a b : K} (hM : M *ᵥ v = a • v) (hN : N *ᵥ v = b • v) :
    (M * N) *ᵥ v = (a * b) • v := by
  rw [← Matrix.mulVec_mulVec, hN, Matrix.mulVec_smul, hM, smul_smul, mul_comm]

private lemma mulVec_neg_eig {K : Type*} [CommRing K] {M : Matrix (Fin 27) (Fin 27) K}
    {v : Fin 27 → K} {a : K} (hM : M *ᵥ v = a • v) : (-M) *ᵥ v = (-a) • v := by
  rw [Matrix.neg_mulVec, hM, neg_smul]

private lemma mulVec_zsmul_eig {K : Type*} [CommRing K] {M : Matrix (Fin 27) (Fin 27) K}
    {v : Fin 27 → K} {a : K} (c : ℤ) (hM : M *ᵥ v = a • v) :
    (c • M) *ᵥ v = ((c : K) * a) • v := by
  rw [Matrix.smul_mulVec, hM, ← smul_assoc, zsmul_eq_mul]

private lemma mulVec_pow_eig {K : Type*} [CommRing K] {M : Matrix (Fin 27) (Fin 27) K}
    {v : Fin 27 → K} {a : K} (hM : M *ᵥ v = a • v) :
    ∀ k : ℕ, (M ^ k) *ᵥ v = (a ^ k) • v
  | 0 => by simp
  | k + 1 => by rw [pow_succ, mulVec_mul_eig (mulVec_pow_eig hM k) hM, pow_succ]

private lemma mulVec_mkM2u {K : Type*} [CommRing K] {M0 M1 M3 : Matrix (Fin 27) (Fin 27) K}
    {v : Fin 27 → K} {y0 y1 y3 : K}
    (h0 : M0 *ᵥ v = y0 • v) (h1 : M1 *ᵥ v = y1 • v) (h3 : M3 *ᵥ v = y3 • v) :
    mkM2uFromQ4 M0 M1 M3 (mkQ4 M0 M1 M3) *ᵥ v =
      (4 - 2 * y3 ^ 2 + (-y0 - y1 + y3) *
        (-y0 ^ 2 - y0 * y1 - y0 + y0 * y3 - y1 + y1 * y3 + y3)) • v := by
  have hOne : (1 : Matrix (Fin 27) (Fin 27) K) *ᵥ v = (1 : K) • v := by simp
  have hQ4 : mkQ4 M0 M1 M3 *ᵥ v = (-(y0 * (y0 + y1 + 1 - y3)) - y1 * (1 - y3) + y3) • v := by
    unfold mkQ4
    exact mulVec_add_eig (mulVec_sub_eig (mulVec_neg_eig (mulVec_mul_eig h0
      (mulVec_sub_eig (mulVec_add_eig (mulVec_add_eig h0 h1) hOne) h3)))
      (mulVec_mul_eig h1 (mulVec_sub_eig hOne h3))) h3
  have hM2u : mkM2uFromQ4 M0 M1 M3 (mkQ4 M0 M1 M3) *ᵥ v =
      (((4 : ℤ) : K) * 1 - ((2 : ℤ) : K) * (y3 * y3) +
        (-y0 - y1 + y3) * (-(y0 * (y0 + y1 + 1 - y3)) - y1 * (1 - y3) + y3)) • v := by
    unfold mkM2uFromQ4
    exact mulVec_add_eig
      (mulVec_sub_eig (mulVec_zsmul_eig 4 hOne) (mulVec_zsmul_eig 2 (mulVec_mul_eig h3 h3)))
      (mulVec_mul_eig (mulVec_add_eig (mulVec_sub_eig (mulVec_neg_eig h0) h1) h3) hQ4)
  rw [hM2u]; congr 1; push_cast; ring

private def m3R5 : Matrix (Fin 27) (Fin 27) fiveLocal := mkM3 gR5
private def m1R5 : Matrix (Fin 27) (Fin 27) fiveLocal := mkM1 gR5 m3R5
private def m0R5 : Matrix (Fin 27) (Fin 27) fiveLocal := mkM0 gR5 m1R5 m3R5
private def m2uR5 : Matrix (Fin 27) (Fin 27) fiveLocal :=
  mkM2uFromQ4 m0R5 m1R5 m3R5 (mkQ4 m0R5 m1R5 m3R5)
private def aUR5 : Matrix (Fin 27) (Fin 27) fiveLocal := m2uR5
private def aU1R5 : Matrix (Fin 27) (Fin 27) fiveLocal := m2uR5 - (2 : ℤ) • 1
private def aR3R5 : Matrix (Fin 27) (Fin 27) fiveLocal :=
  (-479 : ℤ) • (m2uR5 ^ 3) + (420 : ℤ) • (m2uR5 ^ 2) + (-576 : ℤ) • m2uR5 + (64 : ℤ) • 1
private def aR5R5 : Matrix (Fin 27) (Fin 27) fiveLocal :=
  (-2851 : ℤ) • (m2uR5 ^ 5) + (-1812 : ℤ) • (m2uR5 ^ 4) + (-200 : ℤ) • (m2uR5 ^ 3) +
    (1040 : ℤ) • (m2uR5 ^ 2) + (480 : ℤ) • m2uR5 + (64 : ℤ) • 1

/-! #### Fast list-based `ZMod 5` matrix evaluator -/

private def rowFromNatGo : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, m => (m % 5) :: rowFromNatGo k (m / 5)

private def matFromNats (ns : List ℕ) : List (List ℕ) := ns.map (rowFromNatGo 27)

private def toMatZ5 (M : List (List ℕ)) : Matrix (Fin 27) (Fin 27) (ZMod 5) :=
  Matrix.of fun i j ↦ ((M.getD i.1 []).getD j.1 0 : ℕ)

private def dotNat : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => (a * b + dotNat as bs) % 5

private def getCol (M : List (List ℕ)) (j : ℕ) : List ℕ := M.map fun r ↦ r.getD j 0

private def vecMulNat (r : List ℕ) (B : List (List ℕ)) : List ℕ :=
  ((List.range 27).map (getCol B)).map fun col ↦ dotNat r col

private def matMulNat (A B : List (List ℕ)) : List (List ℕ) := A.map fun row ↦ vecMulNat row B
private def matAddNat (A B : List (List ℕ)) : List (List ℕ) :=
  List.zipWith (List.zipWith fun a b ↦ (a + b) % 5) A B
private def matSubNat (A B : List (List ℕ)) : List (List ℕ) :=
  List.zipWith (List.zipWith fun a b ↦ (a + 5 - b % 5) % 5) A B
private def matNegNat (A : List (List ℕ)) : List (List ℕ) :=
  A.map fun row ↦ row.map fun a ↦ (5 - a % 5) % 5
private def matScaleNat (c : ℕ) (A : List (List ℕ)) : List (List ℕ) :=
  A.map fun row ↦ row.map fun a ↦ (c * a) % 5
private def unitRowNat (j0 : ℕ) : List ℕ := (List.range 27).map fun j ↦ if j == j0 then 1 else 0
private def matOneNat : List (List ℕ) := (List.range 27).map unitRowNat

private def gNat (k : Fin 11) : List ℕ :=
  let inv := zmod5InvNat (ySideLeadCoeff k)
  (List.finRange 27).map fun j ↦ (((ySideTailVec k)[j].emod 5).toNat * inv) % 5

private def m3L : List (List ℕ) := matFromNats
  [5, 25, 125, 625, 3125, 15625, 1328579894884090955, 390625, 1953125, 9765625, 48828125,
    5098859131630740600, 1220703125, 6103515625, 4679662205940158420, 732972236366484700,
    762939453125, 3814697265625, 19073486328125, 95367431640625, 6032121513466111340,
    2384185791015625, 11920928955078125, 3491149601792039640, 298023223876953125,
    1490116119384765625, 4322646972180793345]
private def m1L : List (List ℕ) := matFromNats
  [78125, 390625, 1953125, 9765625, 48828125, 5098859131630740600, 4366089911651298450,
    244140625, 1220703125, 6103515625, 4679662205940158420, 4072216792542166025, 30517578125,
    732972236366484700, 3520412660863758210, 4109419002713516330, 476837158203125,
    2384185791015625, 11920928955078125, 3491149601792039640, 6408647721519024025,
    307097474125312925, 1535487370626564625, 5151322654495553465, 302804021000078615,
    2979849648473596100, 4104852109461967075]
private def m0L : List (List ℕ) := matFromNats
  [152587890625, 762939453125, 3814697265625, 19073486328125, 95367431640625,
    6032121513466111340, 4894892998787535125, 476837158203125, 2384185791015625,
    11920928955078125, 3491149601792039640, 6408647721519024025, 307097474125312925,
    1535487370626564625, 5151322654495553465, 7109224480007657675, 59604644775390625,
    298023223876953125, 1490116119384765625, 4322646972180793345, 5252301210101325315,
    302804021000078615, 2979849648473596100, 4104852109461967075, 478273499764687765,
    1622283460715314025, 264714018833912675]
private def q4L : List (List ℕ) := matFromNats
  [240327301026093755, 1201636505130468775, 6008182525652343875, 1511430827494768440,
    1273353710781286975, 39159166985032475, 7077602996794778520, 896469973146875610,
    4878592441413908775, 442919416843052645, 749846594329265405, 107794295804304565,
    35840172145078190, 1105024227061021155, 3347675629775211765, 6347053812221563925,
    1261717437753203170, 6212755996096640625, 2290414557065637710, 6910699989661971335,
    5823054156306801260, 4318723181191719575, 1216951629143286640, 3159859435558192335,
    3655494250534143455, 3044996452615867265, 2588123242120305110]
private def m2uL : List (List ℕ) := matFromNats
  [845913547365547124, 4229567736827735620, 628820456234533210, 2926128995994047635,
    3419056144573132300, 1176822022426232380, 3135937916211166395, 2374253429001252410,
    1473208796507905600, 1991507430031490205, 3952761331412228770, 2521607037692452390,
    1134924344658601100, 6085218129701623655, 3297059571451132600, 3496920611777245215,
    1290407644068437870, 6981622831811175080, 1761454080833649665, 6335982493073369185,
    2342187346728773770, 5057211071240862225, 3763789503329705910, 1294395694160679250,
    7152514053891109285, 49768008942961140, 2238008817587482495]
private def m2uSqL : List (List ℕ) := matFromNats
  [4605709419204890626, 4462987170595900100, 3423695897988564050, 6914073891532013535,
    4446952359930974310, 957786838880624910, 273014296597361515, 2821036275449176620,
    1235994839558207955, 6713293457279366125, 5258257637728749215, 4368153464960611905,
    948207165414866200, 4967999581456092865, 5556363708267228910, 5099472548683871360,
    1205891211812300335, 2707575645484555080, 2730103145911978515, 4963802095113559345,
    2161769047222237395, 1262180904502612440, 6965263028982646375, 7322151376688791430,
    3985466003001094655, 988416788645192680, 6249949795704363570]
private def aR3L : List (List ℕ) := matFromNats
  [6928136265548305564, 1942801548509311360, 397615333776666090, 1888379981644735780,
    5472269984167850965, 7349327015220301960, 5124275777884232095, 3144525460767321560,
    6826901906377732825, 7342367705106285090, 6092919634025677195, 1288828348812120570,
    3764924269134535320, 4420587200099637350, 4425209329084897485, 7096805997220882285,
    7293865540754599485, 166807871584995830, 539186380997359920, 3048569186437396445,
    3670565948852049745, 6045812901166388580, 4670617097593076385, 5521232609112890790,
    7154515417222059205, 6120471288598481510, 3264661756029505015]
private def m2u4L : List (List ℕ) := matFromNats
  [807692863913315381, 3064920797461261315, 896553729484296900, 5345695864502967825,
    2726023235119561170, 2892391380022016875, 4366224718817991500, 4639016748407505670,
    6789021216813261745, 5764730864998111670, 2245774649105342010, 101673417413043525,
    6178763165467023820, 476526858514547320, 7098071665499794980, 6548782151877234525,
    550585057378428925, 961867681019296230, 6451913516322691920, 135665692858512075,
    5421481694320504880, 7301195401256210870, 2287554081958542220, 6721366980860187405,
    6068429880752151690, 5617144399745883525, 5313770818895169640]
private def aR5L : List (List ℕ) := matFromNats
  [5259196212456516813, 5521764503765238980, 1206546720193747085, 7347110559227615830,
    4097453566654434385, 623963997448466125, 5794462757339157610, 4651210803468622080,
    7381891812177056865, 4070419034077649160, 2273836333229170520, 1762835520649854760,
    7324488619828417330, 1185085016247917960, 4941805525368899260, 2210414347885253140,
    2542190214722972860, 5666046013799555485, 4709344307183902280, 2197523201188137690,
    5911703807088066705, 3111002589091103840, 3670751151656209210, 6244001939795053790,
    2850812278862807850, 5963940948977204790, 4208422854106682675]
private def bUL : List (List ℕ) := matFromNats
  [800525497038166829, 1392670603644649960, 3484494600778379915, 1931343954833607430,
    3864455915721773125, 4858538396757613645, 1674351014141148550, 533637941038941960,
    123239733013547395, 621183456491221830, 5656733474010042130, 6416957478163903320,
    5572264905141481565, 2853952217606347735, 998313938594602905, 1450296064961789825,
    604547875315642890, 1374028747105433175, 6816690528826051895, 4249117060642438445,
    19789676912796815, 1246675299305227265, 153054162350409530, 2214964069362415105,
    992674707028686690, 3264923997454307325, 3716265108901205825]
private def bU1L : List (List ℕ) := matFromNats
  [411492836139391203, 331044062294973210, 1916475991770869790, 6907839423085627915,
    2128449999568308805, 1836482545596714105, 6157288387398117915, 936963991661384555,
    3090050395498805295, 1716147814143902800, 5812619909069586300, 1518506681982861390,
    7237867520950627390, 2079075155352853950, 4482903614981050575, 4726841933218445350,
    3772336587676735675, 1919612332368077505, 3273019561962201815, 2147292285664388650,
    4906867842718358005, 4011086068587782665, 696292436285708150, 5762110729558092625,
    5197103459583406050, 6997870821050871170, 5252273678389467015]
private def bR3L : List (List ℕ) := matFromNats
  [5189184089429429309, 3279622410179605695, 2433399695557675145, 1318549116974111320,
    988552551910438280, 1935514630823737320, 1085116234714253285, 2898085810487040605,
    369533041692284615, 708225140244493175, 5782747933536475780, 2787092516844904265,
    3950430902719441835, 7043724778712853075, 5785569271672007875, 1420574587797837790,
    2092779463732865455, 4307987526175583285, 6327627156496281265, 6732122060806267110,
    1942949985855660595, 5731671330609843815, 194343400865482760, 4721761219071089460,
    1393796646615278785, 5357973835975557565, 5135813782741733985]
private def bR5L : List (List ℕ) := matFromNats
  [3846926595042458557, 1238025473924100905, 5338581465146642930, 4251423018715258365,
    2546764829905292385, 3363947876893247295, 940192746869302100, 3985148307324153195,
    2102867472019336090, 3858471259259942265, 5954069428204288245, 5509496192022994845,
    5990232896595722595, 3949569000528964085, 376007139370319005, 4026800043341875925,
    6278594537952738065, 6444082833657114925, 846297619819667790, 5146589627174557965,
    6817518164880660110, 2030074487782941435, 2482931697127079180, 7445714309138950760,
    50778051442119500, 266325136629163215, 1743347952173461890]

private def IsMat27 (A : List (List ℕ)) : Prop := A.length = 27 ∧ ∀ r ∈ A, r.length = 27

private lemma rowFromNatGo_length : ∀ k n, (rowFromNatGo k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [rowFromNatGo, rowFromNatGo_length k (n / 5)]

private lemma isMat27_matFromNats (ns : List ℕ) (h : ns.length = 27) : IsMat27 (matFromNats ns) :=
  ⟨by simp [matFromNats, h], fun _ hr ↦ by
    rcases List.mem_map.mp hr with ⟨n, _, rfl⟩; exact rowFromNatGo_length 27 n⟩

private lemma isMat27_one : IsMat27 matOneNat :=
  ⟨by simp [matOneNat], fun _ hr ↦ by
    rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; simp [unitRowNat]⟩

private lemma isMat27_add {A B : List (List ℕ)} (hA : IsMat27 A) (hB : IsMat27 B) :
    IsMat27 (matAddNat A B) := by
  refine ⟨by simp [matAddNat, hA.1, hB.1], fun r hr ↦ ?_⟩
  rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
  have hiA : i < A.length := by simp only [matAddNat, List.length_zipWith] at hi; omega
  have hiB : i < B.length := by simp only [matAddNat, List.length_zipWith] at hi; omega
  simp [matAddNat, hA.2 _ (List.getElem_mem hiA), hB.2 _ (List.getElem_mem hiB)]

private lemma isMat27_sub {A B : List (List ℕ)} (hA : IsMat27 A) (hB : IsMat27 B) :
    IsMat27 (matSubNat A B) := by
  refine ⟨by simp [matSubNat, hA.1, hB.1], fun r hr ↦ ?_⟩
  rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
  have hiA : i < A.length := by simp only [matSubNat, List.length_zipWith] at hi; omega
  have hiB : i < B.length := by simp only [matSubNat, List.length_zipWith] at hi; omega
  simp [matSubNat, hA.2 _ (List.getElem_mem hiA), hB.2 _ (List.getElem_mem hiB)]

private lemma isMat27_neg {A : List (List ℕ)} (hA : IsMat27 A) : IsMat27 (matNegNat A) :=
  ⟨by simp [matNegNat, hA.1], fun _ hr ↦ by
    rcases List.mem_map.mp hr with ⟨row, hrow, rfl⟩; simp [hA.2 _ hrow]⟩

private lemma isMat27_scale (c : ℕ) {A : List (List ℕ)} (hA : IsMat27 A) :
    IsMat27 (matScaleNat c A) :=
  ⟨by simp [matScaleNat, hA.1], fun _ hr ↦ by
    rcases List.mem_map.mp hr with ⟨row, hrow, rfl⟩; simp [hA.2 _ hrow]⟩

private lemma isMat27_mul {A B : List (List ℕ)} (hA : IsMat27 A) : IsMat27 (matMulNat A B) :=
  ⟨by simp [matMulNat, hA.1], fun _ hr ↦ by
    rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; simp [vecMulNat]⟩

private lemma list_getD_map {α β : Type*} (f : α → β) (l : List α) (i : ℕ) (d1 : α) (d2 : β)
    (h : i < l.length) : (l.map f).getD i d2 = f (l.getD i d1) := by
  simp [List.getD_eq_getElem?_getD, h]

private lemma list_getD_zipWith {α β γ : Type*} (f : α → β → γ) (l1 : List α) (l2 : List β)
    (i : ℕ) (d1 : α) (d2 : β) (d3 : γ) (h1 : i < l1.length) (h2 : i < l2.length) :
    (List.zipWith f l1 l2).getD i d3 = f (l1.getD i d1) (l2.getD i d2) := by
  simp [List.getD_eq_getElem?_getD, h1, h2]

private lemma list_getD_range (n i d : ℕ) (h : i < n) : (List.range n).getD i d = i := by
  simp [List.getD_eq_getElem?_getD, h]

private lemma dotNat_cast_eq_sum :
    ∀ (n : ℕ) (a b : List ℕ), a.length = n → b.length = n →
      (dotNat a b : ZMod 5) = ∑ k : Fin n, (a.getD k.1 0 : ZMod 5) * (b.getD k.1 0 : ZMod 5)
  | 0, [], [], _, _ => by simp [dotNat]
  | n + 1, x :: xs, y :: ys, ha, hb => by
    simp only [dotNat, natCast_zmod5_mod, Nat.cast_add, Nat.cast_mul,
      dotNat_cast_eq_sum n xs ys (Nat.succ.inj ha) (Nat.succ.inj hb), Fin.sum_univ_succ]
    simp

private lemma toMatZ5_vecMul_row (r : List ℕ) (B : List (List ℕ)) (hrlen : r.length = 27)
    (hBlen : B.length = 27) (j : Fin 27) :
    ((vecMulNat r B).getD j.1 0 : ZMod 5) =
      Matrix.vecMul (fun k : Fin 27 ↦ (r.getD k.1 0 : ZMod 5)) (toMatZ5 B) j := by
  unfold vecMulNat
  rw [list_getD_map _ _ j.1 [] 0 (by simp [j.2]), list_getD_map _ _ j.1 0 [] (by simp [j.2]),
    list_getD_range 27 j.1 0 j.2,
    dotNat_cast_eq_sum 27 r (getCol B j.1) hrlen (by simp [getCol, hBlen])]
  simp only [Matrix.vecMul, dotProduct, toMatZ5, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [getCol, list_getD_map _ B k.1 [] 0 (by omega)]

private lemma toMatZ5_mul {A B : List (List ℕ)} (hA : IsMat27 A) (hB : IsMat27 B) :
    toMatZ5 A * toMatZ5 B = toMatZ5 (matMulNat A B) := by
  ext i j
  simp only [Matrix.mul_apply, toMatZ5, Matrix.of_apply]
  have hi : i.1 < A.length := by rw [hA.1]; exact i.2
  have hrow : (A.getD i.1 []).length = 27 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hA.2 _ (List.getElem_mem hi)
  rw [matMulNat, list_getD_map _ A i.1 [] [] hi, toMatZ5_vecMul_row _ B hrow hB.1 j]; rfl

private lemma toMatZ5_one : toMatZ5 matOneNat = 1 := by
  ext i j
  simp only [toMatZ5, Matrix.of_apply, matOneNat, Matrix.one_apply]
  rw [list_getD_map _ _ i.1 0 [] (by simp [i.2]), list_getD_range 27 i.1 0 i.2, unitRowNat,
    list_getD_map _ _ j.1 0 0 (by simp [j.2]), list_getD_range 27 j.1 0 j.2]
  by_cases h : i = j
  · subst h; simp
  · have hne : j.1 ≠ i.1 := (Fin.val_ne_of_ne h).symm; simp [h, hne]

private lemma toMatZ5_add {A B : List (List ℕ)} (hA : IsMat27 A) (hB : IsMat27 B) :
    toMatZ5 A + toMatZ5 B = toMatZ5 (matAddNat A B) := by
  ext i j
  simp only [Matrix.add_apply, toMatZ5, Matrix.of_apply, matAddNat]
  have hiA : i.1 < A.length := by rw [hA.1]; exact i.2
  have hiB : i.1 < B.length := by rw [hB.1]; exact i.2
  have hjA : j.1 < (A.getD i.1 []).length := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiA, Option.getD_some]
    rw [hA.2 _ (List.getElem_mem hiA)]; exact j.2
  have hjB : j.1 < (B.getD i.1 []).length := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiB, Option.getD_some]
    rw [hB.2 _ (List.getElem_mem hiB)]; exact j.2
  rw [list_getD_zipWith _ A B i.1 [] [] [] hiA hiB,
    list_getD_zipWith _ _ _ j.1 0 0 0 hjA hjB, natCast_zmod5_mod, Nat.cast_add]

private lemma toMatZ5_sub {A B : List (List ℕ)} (hA : IsMat27 A) (hB : IsMat27 B) :
    toMatZ5 A - toMatZ5 B = toMatZ5 (matSubNat A B) := by
  ext i j
  simp only [Matrix.sub_apply, toMatZ5, Matrix.of_apply, matSubNat]
  have hiA : i.1 < A.length := by rw [hA.1]; exact i.2
  have hiB : i.1 < B.length := by rw [hB.1]; exact i.2
  have hjA : j.1 < (A.getD i.1 []).length := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiA, Option.getD_some]
    rw [hA.2 _ (List.getElem_mem hiA)]; exact j.2
  have hjB : j.1 < (B.getD i.1 []).length := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiB, Option.getD_some]
    rw [hB.2 _ (List.getElem_mem hiB)]; exact j.2
  rw [list_getD_zipWith _ A B i.1 [] [] [] hiA hiB,
    list_getD_zipWith _ _ _ j.1 0 0 0 hjA hjB, natCast_zmod5_mod]
  have hle : (B.getD i.1 []).getD j.1 0 % 5 ≤ (A.getD i.1 []).getD j.1 0 + 5 := by omega
  rw [Nat.cast_sub hle, Nat.cast_add, natCast_zmod5_mod]
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
  rw [h5, add_zero]

private lemma toMatZ5_neg {A : List (List ℕ)} (hA : IsMat27 A) :
    -toMatZ5 A = toMatZ5 (matNegNat A) := by
  ext i j
  simp only [Matrix.neg_apply, toMatZ5, Matrix.of_apply, matNegNat]
  have hiA : i.1 < A.length := by rw [hA.1]; exact i.2
  have hjA : j.1 < (A.getD i.1 []).length := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiA, Option.getD_some]
    rw [hA.2 _ (List.getElem_mem hiA)]; exact j.2
  rw [list_getD_map _ A i.1 [] [] hiA, list_getD_map _ _ j.1 0 0 hjA, natCast_zmod5_mod]
  have hle : (A.getD i.1 []).getD j.1 0 % 5 ≤ 5 := by omega
  rw [Nat.cast_sub hle, natCast_zmod5_mod]
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
  rw [h5, zero_sub]

private lemma toMatZ5_zsmul (c : ℕ) {A : List (List ℕ)} (hA : IsMat27 A) :
    (c : ℤ) • toMatZ5 A = toMatZ5 (matScaleNat c A) := by
  ext i j
  simp only [Matrix.smul_apply, zsmul_eq_mul, Int.cast_natCast, toMatZ5, Matrix.of_apply,
    matScaleNat]
  have hiA : i.1 < A.length := by rw [hA.1]; exact i.2
  have hjA : j.1 < (A.getD i.1 []).length := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiA, Option.getD_some]
    rw [hA.2 _ (List.getElem_mem hiA)]; exact j.2
  rw [list_getD_map _ A i.1 [] [] hiA, list_getD_map _ _ j.1 0 0 hjA, natCast_zmod5_mod,
    Nat.cast_mul]

private lemma unitRowNat_cast (j0 j : Fin 27) :
    ((unitRowNat j0.1).getD j.1 0 : ZMod 5) = unitRow j0 j := by
  unfold unitRowNat unitRow
  rw [list_getD_map _ _ j.1 0 0 (by simp [j.2]), list_getD_range 27 j.1 0 j.2]
  by_cases h : j = j0
  · subst h; simp
  · have hne : j.1 ≠ j0.1 := Fin.val_ne_of_ne h; simp [h, hne]

private lemma gNat_cast (k : Fin 11) (j : Fin 27) : ((gNat k).getD j.1 0 : ZMod 5) = gZ5 k j := by
  unfold gNat gZ5 zmod5Inv
  have hlen : (List.finRange 27).length = 27 := List.length_finRange
  rw [list_getD_map _ _ j.1 0 0 (by omega), natCast_zmod5_mod, Nat.cast_mul]
  have hj : (List.finRange 27).getD j.1 0 = j := by simp [List.getD_eq_getElem?_getD, j.2]
  rw [hj]; congr 1
  set a : ℤ := (ySideTailVec k)[j]
  have hnn : 0 ≤ a.emod 5 := Int.emod_nonneg a (by decide : (5 : ℤ) ≠ 0)
  have hcast : (((a.emod 5).toNat : ℕ) : ZMod 5) = ((a.emod 5 : ℤ) : ZMod 5) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  rw [hcast]
  have hdiv : a = 5 * a.ediv 5 + a.emod 5 := (Int.mul_ediv_add_emod a 5).symm
  conv_rhs => rw [hdiv]
  push_cast
  have h5 : (5 : ZMod 5) = 0 := by decide
  rw [h5, zero_mul, zero_add]

private def m3NatDef : List (List ℕ) :=
  [unitRowNat 1, unitRowNat 2, unitRowNat 3, unitRowNat 4, unitRowNat 5, unitRowNat 6, gNat 10,
   unitRowNat 8, unitRowNat 9, unitRowNat 10, unitRowNat 11, gNat 9, unitRowNat 13, unitRowNat 14,
   gNat 7, gNat 4, unitRowNat 17, unitRowNat 18, unitRowNat 19, unitRowNat 20, gNat 8,
   unitRowNat 22, unitRowNat 23, gNat 6, unitRowNat 25, unitRowNat 26, gNat 5]



private lemma m3Nat_eq : m3NatDef = m3L := by decide


private lemma q4Nat_eq :
    matAddNat (matSubNat (matNegNat (matMulNat m0L
      (matSubNat (matAddNat (matAddNat m0L m1L) matOneNat) m3L)))
      (matMulNat m1L (matSubNat matOneNat m3L))) m3L = q4L := by decide
private lemma m2uNat_eq :
    matAddNat (matSubNat (matScaleNat 4 matOneNat) (matScaleNat 2 (matMulNat m3L m3L)))
      (matMulNat (matAddNat (matSubNat (matNegNat m0L) m1L) m3L) q4L) = m2uL := by decide
private lemma m2uSqNat_eq : matMulNat m2uL m2uL = m2uSqL := by decide
private lemma aR3Nat_eq :
    matAddNat (matMulNat (matSubNat m2uSqL matOneNat) m2uL) (matScaleNat 4 matOneNat) = aR3L := by
  decide
private lemma m2u4Nat_eq : matMulNat m2uSqL m2uSqL = m2u4L := by decide
private lemma aR5Nat_eq :
    matAddNat (matMulNat (matAddNat (matScaleNat 4 m2uL) (matScaleNat 3 matOneNat)) m2u4L)
      (matScaleNat 4 matOneNat) = aR5L := by decide
private lemma bU_mul_nat : matMulNat bUL m2uL = matOneNat := by decide
private lemma bU1_mul_nat :
    matMulNat bU1L (matSubNat m2uL (matScaleNat 2 matOneNat)) = matOneNat := by decide
private lemma bR3_mul_nat : matMulNat bR3L aR3L = matOneNat := by decide
private lemma bR5_mul_nat : matMulNat bR5L aR5L = matOneNat := by decide

private lemma mkM3_z5_eq : mkM3 gZ5 = toMatZ5 m3L := by
  rw [← m3Nat_eq]
  ext i j
  fin_cases i <;>
    simp only [mkM3, toMatZ5, Matrix.of_apply, m3NatDef, List.getD_cons_zero, List.getD_cons_succ,
      gNat_cast]
  all_goals exact (unitRowNat_cast _ j).symm

private lemma vecMul_gZ5_eq (k : Fin 11) {M : List (List ℕ)} (hM : IsMat27 M) (j : Fin 27) :
    Matrix.vecMul (gZ5 k) (toMatZ5 M) j = ((vecMulNat (gNat k) M).getD j.1 0 : ZMod 5) := by
  have hg : gZ5 k = fun i : Fin 27 ↦ ((gNat k).getD i.1 0 : ZMod 5) :=
    funext fun i ↦ (gNat_cast k i).symm
  rw [hg]
  exact (toMatZ5_vecMul_row (gNat k) M (by simp [gNat]) hM.1 j).symm

private lemma vecMul_vecMul_gZ5_eq (k : Fin 11) {M : List (List ℕ)} (hM : IsMat27 M)
    {r : List ℕ} (hr : r = vecMulNat (gNat k) M) (j : Fin 27) :
    Matrix.vecMul (Matrix.vecMul (gZ5 k) (toMatZ5 M)) (toMatZ5 M) j =
      ((vecMulNat r M).getD j.1 0 : ZMod 5) := by
  have h1 : Matrix.vecMul (gZ5 k) (toMatZ5 M) = fun i : Fin 27 ↦ (r.getD i.1 0 : ZMod 5) := by
    ext i; rw [hr]; exact vecMul_gZ5_eq k hM i
  have hlen : r.length = 27 := by rw [hr]; simp [vecMulNat]
  rw [h1]
  exact (toMatZ5_vecMul_row r M hlen hM.1 j).symm

private def m1NatAux (M3 : List (List ℕ)) (r22 r25 : List ℕ) : List (List ℕ) :=
  [unitRowNat 7, unitRowNat 8, unitRowNat 9, unitRowNat 10, unitRowNat 11, gNat 9,
   vecMulNat (gNat 9) M3, unitRowNat 12, unitRowNat 13, unitRowNat 14, gNat 7,
   vecMulNat (gNat 7) M3, unitRowNat 15, gNat 4, vecMulNat (gNat 4) M3, gNat 3,
   unitRowNat 21, unitRowNat 22, unitRowNat 23, gNat 6, vecMulNat (gNat 6) M3, gNat 2,
   vecMulNat (gNat 2) M3, vecMulNat r22 M3, gNat 1,
   vecMulNat (gNat 1) M3, vecMulNat r25 M3]

private def m0NatAux (M1 M3 : List (List ℕ)) (r13 r22 r25 : List ℕ) : List (List ℕ) :=
  [unitRowNat 16, unitRowNat 17, unitRowNat 18, unitRowNat 19, unitRowNat 20, gNat 8,
   vecMulNat (gNat 8) M3, unitRowNat 21, unitRowNat 22, unitRowNat 23, gNat 6,
   vecMulNat (gNat 6) M3, gNat 2, vecMulNat (gNat 2) M3, vecMulNat r13 M3,
   vecMulNat (gNat 2) M1, unitRowNat 24, unitRowNat 25, unitRowNat 26, gNat 5,
   vecMulNat (gNat 5) M3, gNat 1, vecMulNat (gNat 1) M3, vecMulNat r22 M3,
   gNat 0, vecMulNat (gNat 0) M3, vecMulNat r25 M3]

private lemma mkM1_z5_aux {M3 : List (List ℕ)} (hM3 : IsMat27 M3) {r22 r25 : List ℕ}
    (h22 : r22 = vecMulNat (gNat 2) M3) (h25 : r25 = vecMulNat (gNat 1) M3) :
    mkM1 gZ5 (toMatZ5 M3) = toMatZ5 (m1NatAux M3 r22 r25) := by
  ext i j
  fin_cases i
  · exact (unitRowNat_cast 7 j).symm
  · exact (unitRowNat_cast 8 j).symm
  · exact (unitRowNat_cast 9 j).symm
  · exact (unitRowNat_cast 10 j).symm
  · exact (unitRowNat_cast 11 j).symm
  · exact (gNat_cast 9 j).symm
  · exact vecMul_gZ5_eq 9 hM3 j
  · exact (unitRowNat_cast 12 j).symm
  · exact (unitRowNat_cast 13 j).symm
  · exact (unitRowNat_cast 14 j).symm
  · exact (gNat_cast 7 j).symm
  · exact vecMul_gZ5_eq 7 hM3 j
  · exact (unitRowNat_cast 15 j).symm
  · exact (gNat_cast 4 j).symm
  · exact vecMul_gZ5_eq 4 hM3 j
  · exact (gNat_cast 3 j).symm
  · exact (unitRowNat_cast 21 j).symm
  · exact (unitRowNat_cast 22 j).symm
  · exact (unitRowNat_cast 23 j).symm
  · exact (gNat_cast 6 j).symm
  · exact vecMul_gZ5_eq 6 hM3 j
  · exact (gNat_cast 2 j).symm
  · exact vecMul_gZ5_eq 2 hM3 j
  · exact vecMul_vecMul_gZ5_eq 2 hM3 h22 j
  · exact (gNat_cast 1 j).symm
  · exact vecMul_gZ5_eq 1 hM3 j
  · exact vecMul_vecMul_gZ5_eq 1 hM3 h25 j

private lemma mkM0_z5_aux {M1 M3 : List (List ℕ)} (hM1 : IsMat27 M1) (hM3 : IsMat27 M3)
    {r13 r22 r25 : List ℕ} (h13 : r13 = vecMulNat (gNat 2) M3)
    (h22 : r22 = vecMulNat (gNat 1) M3) (h25 : r25 = vecMulNat (gNat 0) M3) :
    mkM0 gZ5 (toMatZ5 M1) (toMatZ5 M3) = toMatZ5 (m0NatAux M1 M3 r13 r22 r25) := by
  ext i j
  fin_cases i
  · exact (unitRowNat_cast 16 j).symm
  · exact (unitRowNat_cast 17 j).symm
  · exact (unitRowNat_cast 18 j).symm
  · exact (unitRowNat_cast 19 j).symm
  · exact (unitRowNat_cast 20 j).symm
  · exact (gNat_cast 8 j).symm
  · exact vecMul_gZ5_eq 8 hM3 j
  · exact (unitRowNat_cast 21 j).symm
  · exact (unitRowNat_cast 22 j).symm
  · exact (unitRowNat_cast 23 j).symm
  · exact (gNat_cast 6 j).symm
  · exact vecMul_gZ5_eq 6 hM3 j
  · exact (gNat_cast 2 j).symm
  · exact vecMul_gZ5_eq 2 hM3 j
  · exact vecMul_vecMul_gZ5_eq 2 hM3 h13 j
  · exact vecMul_gZ5_eq 2 hM1 j
  · exact (unitRowNat_cast 24 j).symm
  · exact (unitRowNat_cast 25 j).symm
  · exact (unitRowNat_cast 26 j).symm
  · exact (gNat_cast 5 j).symm
  · exact vecMul_gZ5_eq 5 hM3 j
  · exact (gNat_cast 1 j).symm
  · exact vecMul_gZ5_eq 1 hM3 j
  · exact vecMul_vecMul_gZ5_eq 1 hM3 h22 j
  · exact (gNat_cast 0 j).symm
  · exact vecMul_gZ5_eq 0 hM3 j
  · exact vecMul_vecMul_gZ5_eq 0 hM3 h25 j

private lemma m1L_row22 : m1L.getD 22 [] = vecMulNat (gNat 2) m3L := by decide
private lemma m1L_row25 : m1L.getD 25 [] = vecMulNat (gNat 1) m3L := by decide
private lemma m0L_row13 : m0L.getD 13 [] = vecMulNat (gNat 2) m3L := by decide
private lemma m0L_row22 : m0L.getD 22 [] = vecMulNat (gNat 1) m3L := by decide
private lemma m0L_row25 : m0L.getD 25 [] = vecMulNat (gNat 0) m3L := by decide

private lemma m1Nat_eq : m1NatAux m3L (m1L.getD 22 []) (m1L.getD 25 []) = m1L := by decide
private lemma m0Nat_eq :
    m0NatAux m1L m3L (m0L.getD 13 []) (m0L.getD 22 []) (m0L.getD 25 []) = m0L := by decide

private lemma mkM1_z5_eq : mkM1 gZ5 (toMatZ5 m3L) = toMatZ5 m1L := by
  have hm3 : IsMat27 m3L := isMat27_matFromNats _ rfl
  rw [mkM1_z5_aux hm3 m1L_row22 m1L_row25]
  exact congrArg toMatZ5 m1Nat_eq

private lemma mkM0_z5_eq : mkM0 gZ5 (toMatZ5 m1L) (toMatZ5 m3L) = toMatZ5 m0L := by
  have hm1 : IsMat27 m1L := isMat27_matFromNats _ rfl
  have hm3 : IsMat27 m3L := isMat27_matFromNats _ rfl
  rw [mkM0_z5_aux hm1 hm3 m0L_row13 m0L_row22 m0L_row25]
  exact congrArg toMatZ5 m0Nat_eq

private lemma map_m2uR5_z5 : toZMod5.mapMatrix m2uR5 = toMatZ5 m2uL := by
  have hm3S : IsMat27 m3L := isMat27_matFromNats _ rfl
  have hm1S : IsMat27 m1L := isMat27_matFromNats _ rfl
  have hm0S : IsMat27 m0L := isMat27_matFromNats _ rfl
  have hq4S : IsMat27 q4L := isMat27_matFromNats _ rfl
  have hfun : (fun k j ↦ toZMod5 (gR5 k j)) = gZ5 := by ext k j; exact toZMod5_gR5 k j
  have hm3 : toZMod5.mapMatrix m3R5 = toMatZ5 m3L := by
    change m3R5.map toZMod5 = toMatZ5 m3L; rw [m3R5, map_mkM3, hfun, mkM3_z5_eq]
  have hm1 : toZMod5.mapMatrix m1R5 = toMatZ5 m1L := by
    change m1R5.map toZMod5 = toMatZ5 m1L
    rw [m1R5, map_mkM1, hfun, show m3R5.map toZMod5 = toMatZ5 m3L from hm3, mkM1_z5_eq]
  have hm0 : toZMod5.mapMatrix m0R5 = toMatZ5 m0L := by
    change m0R5.map toZMod5 = toMatZ5 m0L
    rw [m0R5, map_mkM0, hfun, show m1R5.map toZMod5 = toMatZ5 m1L from hm1,
      show m3R5.map toZMod5 = toMatZ5 m3L from hm3, mkM0_z5_eq]
  have hq4 : toZMod5.mapMatrix (mkQ4 m0R5 m1R5 m3R5) = toMatZ5 q4L := by
    simp only [mkQ4, map_add, map_sub, map_neg, map_mul, map_one, hm0, hm1, hm3, ← toMatZ5_one]
    rw [toMatZ5_add hm0S hm1S, toMatZ5_add (isMat27_add hm0S hm1S) isMat27_one,
      toMatZ5_sub (isMat27_add (isMat27_add hm0S hm1S) isMat27_one) hm3S,
      toMatZ5_mul hm0S (isMat27_sub (isMat27_add (isMat27_add hm0S hm1S) isMat27_one) hm3S),
      toMatZ5_neg (isMat27_mul hm0S), toMatZ5_sub isMat27_one hm3S,
      toMatZ5_mul hm1S (isMat27_sub isMat27_one hm3S),
      toMatZ5_sub (isMat27_neg (isMat27_mul hm0S)) (isMat27_mul hm1S),
      toMatZ5_add (isMat27_sub (isMat27_neg (isMat27_mul hm0S)) (isMat27_mul hm1S)) hm3S, q4Nat_eq]
  simp only [m2uR5, mkM2uFromQ4, map_add, map_sub, map_neg, map_mul, map_zsmul, map_one,
    hm0, hm1, hm3, hq4, ← toMatZ5_one]
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    toMatZ5_zsmul 4 isMat27_one, toMatZ5_mul hm3S hm3S, toMatZ5_zsmul 2 (isMat27_mul hm3S),
    toMatZ5_sub (isMat27_scale 4 isMat27_one) (isMat27_scale 2 (isMat27_mul hm3S)),
    toMatZ5_neg hm0S, toMatZ5_sub (isMat27_neg hm0S) hm1S,
    toMatZ5_add (isMat27_sub (isMat27_neg hm0S) hm1S) hm3S,
    toMatZ5_mul (isMat27_add (isMat27_sub (isMat27_neg hm0S) hm1S) hm3S) hq4S,
    toMatZ5_add (isMat27_sub (isMat27_scale 4 isMat27_one) (isMat27_scale 2 (isMat27_mul hm3S)))
      (isMat27_mul (isMat27_add (isMat27_sub (isMat27_neg hm0S) hm1S) hm3S)), m2uNat_eq]

private lemma det_ne_zero_of_z5_inv {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin 27) (Fin 27) fiveLocal} {B : Matrix (Fin 27) (Fin 27) (ZMod 5)}
    (hinv : B * toZMod5.mapMatrix A = 1) : ((toField K).mapMatrix A).det ≠ 0 := by
  have hdet5 : (toZMod5.mapMatrix A).det ≠ 0 := by
    intro h0
    have h1 : (1 : ZMod 5) = 0 := by
      calc (1 : ZMod 5) = (1 : Matrix (Fin 27) (Fin 27) (ZMod 5)).det := Matrix.det_one.symm
        _ = (B * toZMod5.mapMatrix A).det := by rw [hinv]
        _ = B.det * (toZMod5.mapMatrix A).det := Matrix.det_mul _ _
        _ = 0 := by rw [h0, mul_zero]
    exact (by decide : (1 : ZMod 5) ≠ 0) h1
  have hdetR5 : A.det ≠ 0 := fun h0 ↦ hdet5 (by rw [← RingHom.map_det, h0, map_zero])
  rw [← RingHom.map_det]
  exact fun h0 ↦ hdetR5 (toField_injective K (by rw [h0, map_zero]))

private lemma absurd_of_mulVec_zero_det_ne_zero {K : Type*} [Field K]
    {M : Matrix (Fin 27) (Fin 27) K} {v : Fin 27 → K}
    (hdet : M.det ≠ 0) (hv : M *ᵥ v = 0) (hv0 : v 0 = 1) : False := by
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hvz : v = 0 := by
    calc v = (1 : Matrix (Fin 27) (Fin 27) K) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((↑U⁻¹ : Matrix (Fin 27) (Fin 27) K) * M) *ᵥ v := by rw [← hU, Units.inv_mul]
      _ = (↑U⁻¹ : Matrix (Fin 27) (Fin 27) K) *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hv, Matrix.mulVec_zero]
  exact one_ne_zero (by rw [← hv0, hvz]; rfl)

/-- For any field `K` of characteristic `0`, if `(x₂, y₀, y₁, y₂, y₃)` satisfies the four
`y`-partial derivative equations of `h(x, y) = f(x) + g(y) + (x₂² - y₂²)²` with `y₂ ≠ 0`, then
`u = x₂² / y₂²` is neither `0`, nor `1`, nor a root of `8 - 144 u + 210 u² - 479 u³` or
`2 + 30 u + 130 u² - 50 u³ - 906 u⁴ - 2851 u⁵`. -/
theorem ySide_no_root {K : Type*} [Field K] [CharZero K] {x2 y0 y1 y2 y3 : K}
    (hy2 : y2 ≠ 0)
    (h4 : 4 * y0 * (y0 ^ 2 - y3 ^ 2) +
      2 * (-2 * y0 - y1 - y2 + y3) *
        (-y0 ^ 2 - y0 * y1 - y0 * y2 + y0 * y3 - y1 * y2 + y1 * y3 + y2 * y3) = 0)
    (h5 : 4 * y1 * (y1 ^ 2 - y3 ^ 2) +
      2 * (-y0 - y2 + y3) *
        (-y0 ^ 2 - y0 * y1 - y0 * y2 + y0 * y3 - y1 * y2 + y1 * y3 + y2 * y3) = 0)
    (h6 : 4 * y2 * (y2 ^ 2 - y3 ^ 2) +
      2 * (-y0 - y1 + y3) *
        (-y0 ^ 2 - y0 * y1 - y0 * y2 + y0 * y3 - y1 * y2 + y1 * y3 + y2 * y3) -
      4 * y2 * (x2 ^ 2 - y2 ^ 2) = 0)
    (h7 : -4 * y3 * ((y0 ^ 2 - y3 ^ 2) + (y1 ^ 2 - y3 ^ 2) + (y2 ^ 2 - y3 ^ 2)) +
      2 * (y0 + y1 + y2) *
        (-y0 ^ 2 - y0 * y1 - y0 * y2 + y0 * y3 - y1 * y2 + y1 * y3 + y2 * y3) = 0) :
    let u := x2 ^ 2 / y2 ^ 2
    u ≠ 0 ∧ u ≠ 1 ∧ 8 - 144 * u + 210 * u ^ 2 - 479 * u ^ 3 ≠ 0 ∧
      2 + 30 * u + 130 * u ^ 2 - 50 * u ^ 3 - 906 * u ^ 4 - 2851 * u ^ 5 ≠ 0 := by
  dsimp only
  set a0 : K := y0 / y2
  set a1 : K := y1 / y2
  set a3 : K := y3 / y2
  set u : K := x2 ^ 2 / y2 ^ 2
  have hy0e : y0 = a0 * y2 := (div_mul_cancel₀ y0 hy2).symm
  have hy1e : y1 = a1 * y2 := (div_mul_cancel₀ y1 hy2).symm
  have hy3e : y3 = a3 * y2 := (div_mul_cancel₀ y3 hy2).symm
  have hx2e : x2 ^ 2 = u * y2 ^ 2 := (div_mul_cancel₀ (x2 ^ 2) (pow_ne_zero 2 hy2)).symm
  have hy23 : y2 ^ 3 ≠ 0 := pow_ne_zero 3 hy2
  have hd0 : 4 * a0 * (a0 ^ 2 - a3 ^ 2) +
      2 * (-2 * a0 - a1 - 1 + a3) *
        (-a0 ^ 2 - a0 * a1 - a0 + a0 * a3 - a1 + a1 * a3 + a3) = 0 := by
    apply mul_left_cancel₀ hy23; rw [mul_zero, ← h4, hy0e, hy1e, hy3e]; ring
  have hd1 : 4 * a1 * (a1 ^ 2 - a3 ^ 2) +
      2 * (-a0 - 1 + a3) *
        (-a0 ^ 2 - a0 * a1 - a0 + a0 * a3 - a1 + a1 * a3 + a3) = 0 := by
    apply mul_left_cancel₀ hy23; rw [mul_zero, ← h5, hy0e, hy1e, hy3e]; ring
  have hd3 : -4 * a3 * ((a0 ^ 2 - a3 ^ 2) + (a1 ^ 2 - a3 ^ 2) + (1 - a3 ^ 2)) +
      2 * (a0 + a1 + 1) *
        (-a0 ^ 2 - a0 * a1 - a0 + a0 * a3 - a1 + a1 * a3 + a3) = 0 := by
    apply mul_left_cancel₀ hy23; rw [mul_zero, ← h7, hy0e, hy1e, hy3e]; ring
  have h2u : 4 - 2 * a3 ^ 2 + (-a0 - a1 + a3) *
      (-a0 ^ 2 - a0 * a1 - a0 + a0 * a3 - a1 + a1 * a3 + a3) = 2 * u := by
    have h6' : 2 * y2 ^ 3 * (4 - 2 * a3 ^ 2 + (-a0 - a1 + a3) *
        (-a0 ^ 2 - a0 * a1 - a0 + a0 * a3 - a1 + a1 * a3 + a3) - 2 * u) = 0 := by
      rw [hy0e, hy1e, hy3e] at h6; linear_combination h6 + 4 * y2 * hx2e
    have hsub : 4 - 2 * a3 ^ 2 + (-a0 - a1 + a3) *
        (-a0 ^ 2 - a0 * a1 - a0 + a0 * a3 - a1 + a1 * a3 + a3) - 2 * u = 0 :=
      mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hy23)
        (by rw [mul_zero]; exact h6')
    linear_combination hsub
  have hgK : ∀ k : Fin 11,
      (fun j ↦ toField K (gR5 k j)) ⬝ᵥ yBasisVec a0 a1 a3 = evalMon a0 a1 a3 (gLeadExp k) :=
    gR5_dotProduct_of_groebner hd0 hd1 hd3
  let v := yBasisVec a0 a1 a3
  have hv0 : v 0 = 1 := by simp [v, yBasisVec, yBasisExp, evalMon]
  have hm3K : (toField K).mapMatrix m3R5 *ᵥ v = a3 • v := by
    change m3R5.map (toField K) *ᵥ v = a3 • v; rw [m3R5, map_mkM3]; exact mulVec_mkM3 hgK
  have hm1K : (toField K).mapMatrix m1R5 *ᵥ v = a1 • v := by
    change m1R5.map (toField K) *ᵥ v = a1 • v; rw [m1R5, map_mkM1]; exact mulVec_mkM1 hgK hm3K
  have hm0K : (toField K).mapMatrix m0R5 *ᵥ v = a0 • v := by
    change m0R5.map (toField K) *ᵥ v = a0 • v
    rw [m0R5, map_mkM0]; exact mulVec_mkM0 hgK hm1K hm3K
  have hm2uK : (toField K).mapMatrix m2uR5 *ᵥ v = (2 * u) • v := by
    have hmap : (toField K).mapMatrix m2uR5 =
        mkM2uFromQ4 ((toField K).mapMatrix m0R5) ((toField K).mapMatrix m1R5)
          ((toField K).mapMatrix m3R5)
          (mkQ4 ((toField K).mapMatrix m0R5) ((toField K).mapMatrix m1R5)
            ((toField K).mapMatrix m3R5)) := by
      simp only [m2uR5, mkM2uFromQ4, mkQ4, map_add, map_sub, map_neg, map_mul, map_zsmul, map_one]
    rw [hmap, mulVec_mkM2u hm0K hm1K hm3K, h2u]
  have hOne : (1 : Matrix (Fin 27) (Fin 27) K) *ᵥ v = (1 : K) • v := by simp
  have hc : ∀ (n : ℤ) (M : Matrix (Fin 27) (Fin 27) (ZMod 5)),
      n • M = ((n : ZMod 5).val : ℤ) • M := fun n M ↦ by ext i j; simp
  have hm2uS : IsMat27 m2uL := isMat27_matFromNats _ rfl
  have hm2uSqS : IsMat27 m2uSqL := isMat27_matFromNats _ rfl
  have hm2u4S : IsMat27 m2u4L := isMat27_matFromNats _ rfl
  have haR3S : IsMat27 aR3L := isMat27_matFromNats _ rfl
  have haR5S : IsMat27 aR5L := isMat27_matFromNats _ rfl
  have hbUS : IsMat27 bUL := isMat27_matFromNats _ rfl
  have hbU1S : IsMat27 bU1L := isMat27_matFromNats _ rfl
  have hbR3S : IsMat27 bR3L := isMat27_matFromNats _ rfl
  have hbR5S : IsMat27 bR5L := isMat27_matFromNats _ rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hu0
    have hinv : toMatZ5 bUL * toZMod5.mapMatrix aUR5 = 1 := by
      rw [aUR5, map_m2uR5_z5, toMatZ5_mul hbUS hm2uS, bU_mul_nat, toMatZ5_one]
    refine absurd_of_mulVec_zero_det_ne_zero (det_ne_zero_of_z5_inv hinv) ?_ hv0
    rw [aUR5, hm2uK, hu0]; simp
  · intro hu1
    have hinv : toMatZ5 bU1L * toZMod5.mapMatrix aU1R5 = 1 := by
      simp only [aU1R5, map_sub, map_zsmul, map_one, map_m2uR5_z5, ← toMatZ5_one]
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, toMatZ5_zsmul 2 isMat27_one,
        toMatZ5_sub hm2uS (isMat27_scale 2 isMat27_one),
        toMatZ5_mul hbU1S (isMat27_sub hm2uS (isMat27_scale 2 isMat27_one)),
        bU1_mul_nat, toMatZ5_one]
    refine absurd_of_mulVec_zero_det_ne_zero (det_ne_zero_of_z5_inv hinv) ?_ hv0
    have hmv : (toField K).mapMatrix aU1R5 *ᵥ v = (2 * u - 2) • v := by
      simp only [aU1R5, map_sub, map_zsmul, map_one]
      simpa using mulVec_sub_eig hm2uK (mulVec_zsmul_eig 2 hOne)
    rw [hmv, hu1]; simp
  · intro hr3
    have hinv : toMatZ5 bR3L * toZMod5.mapMatrix aR3R5 = 1 := by
      have hsq : toMatZ5 m2uL ^ 2 = toMatZ5 m2uSqL := by
        rw [sq, toMatZ5_mul hm2uS hm2uS, m2uSqNat_eq]
      have ha3 : toZMod5.mapMatrix aR3R5 = toMatZ5 aR3L := by
        simp only [aR3R5, map_add, map_zsmul, map_pow, map_one, map_m2uR5_z5]
        rw [hc (-479), hc 420, hc (-576), hc 64]
        change (1 : ℤ) • (toMatZ5 m2uL ^ 3) + (0 : ℤ) • (toMatZ5 m2uL ^ 2) +
            (4 : ℤ) • toMatZ5 m2uL + (4 : ℤ) • 1 = toMatZ5 aR3L
        have h4m : (4 : ℤ) • toMatZ5 m2uL = -toMatZ5 m2uL := by
          ext i j; simp only [Matrix.smul_apply, Matrix.neg_apply, zsmul_eq_mul, Int.cast_ofNat]
          have h4 : (4 : ZMod 5) = -1 := by decide
          rw [h4, neg_one_mul]
        have hsub : toMatZ5 m2uSqL * toMatZ5 m2uL + -toMatZ5 m2uL =
            (toMatZ5 m2uSqL - 1) * toMatZ5 m2uL := by
          rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_add_neg]
        rw [pow_succ, hsq, one_zsmul, zero_zsmul, add_zero, h4m, hsub, ← toMatZ5_one,
          show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl,
          toMatZ5_sub hm2uSqS isMat27_one, toMatZ5_mul (isMat27_sub hm2uSqS isMat27_one) hm2uS,
          toMatZ5_zsmul 4 isMat27_one,
          toMatZ5_add (isMat27_mul (isMat27_sub hm2uSqS isMat27_one)) (isMat27_scale 4 isMat27_one),
          aR3Nat_eq]
      rw [ha3, toMatZ5_mul hbR3S haR3S, bR3_mul_nat, toMatZ5_one]
    refine absurd_of_mulVec_zero_det_ne_zero (det_ne_zero_of_z5_inv hinv) ?_ hv0
    have hmv : (toField K).mapMatrix aR3R5 *ᵥ v =
        (8 * (8 - 144 * u + 210 * u ^ 2 - 479 * u ^ 3)) • v := by
      simp only [aR3R5, map_add, map_zsmul, map_pow, map_one]
      have h := mulVec_add_eig (mulVec_add_eig (mulVec_add_eig
        (mulVec_zsmul_eig (-479) (mulVec_pow_eig hm2uK 3))
        (mulVec_zsmul_eig 420 (mulVec_pow_eig hm2uK 2)))
        (mulVec_zsmul_eig (-576) hm2uK)) (mulVec_zsmul_eig 64 hOne)
      rw [h]; congr 1; push_cast; ring
    rw [hmv, hr3]; simp
  · intro hr5
    have hinv : toMatZ5 bR5L * toZMod5.mapMatrix aR5R5 = 1 := by
      have hsq : toMatZ5 m2uL ^ 2 = toMatZ5 m2uSqL := by
        rw [sq, toMatZ5_mul hm2uS hm2uS, m2uSqNat_eq]
      have h4 : toMatZ5 m2uL ^ 4 = toMatZ5 m2u4L := by
        rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hsq, toMatZ5_mul hm2uSqS hm2uSqS, m2u4Nat_eq]
      have ha5 : toZMod5.mapMatrix aR5R5 = toMatZ5 aR5L := by
        simp only [aR5R5, map_add, map_zsmul, map_pow, map_one, map_m2uR5_z5]
        rw [hc (-2851), hc (-1812), hc (-200), hc 1040, hc 480, hc 64]
        change (4 : ℤ) • (toMatZ5 m2uL ^ 5) + (3 : ℤ) • (toMatZ5 m2uL ^ 4) +
            (0 : ℤ) • (toMatZ5 m2uL ^ 3) + (0 : ℤ) • (toMatZ5 m2uL ^ 2) +
            (0 : ℤ) • toMatZ5 m2uL + (4 : ℤ) • 1 = toMatZ5 aR5L
        have hfac : (4 : ℤ) • (toMatZ5 m2uL * toMatZ5 m2u4L) + (3 : ℤ) • toMatZ5 m2u4L =
            ((4 : ℤ) • toMatZ5 m2uL + (3 : ℤ) • 1) * toMatZ5 m2u4L := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
        rw [pow_succ', h4, zero_zsmul, zero_zsmul, zero_zsmul, add_zero, add_zero, add_zero, hfac,
          ← toMatZ5_one, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl,
          show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
          toMatZ5_zsmul 4 hm2uS, toMatZ5_zsmul 3 isMat27_one,
          toMatZ5_add (isMat27_scale 4 hm2uS) (isMat27_scale 3 isMat27_one),
          toMatZ5_mul (isMat27_add (isMat27_scale 4 hm2uS) (isMat27_scale 3 isMat27_one)) hm2u4S,
          toMatZ5_zsmul 4 isMat27_one,
          toMatZ5_add (isMat27_mul (isMat27_add (isMat27_scale 4 hm2uS)
            (isMat27_scale 3 isMat27_one))) (isMat27_scale 4 isMat27_one), aR5Nat_eq]
      rw [ha5, toMatZ5_mul hbR5S haR5S, bR5_mul_nat, toMatZ5_one]
    refine absurd_of_mulVec_zero_det_ne_zero (det_ne_zero_of_z5_inv hinv) ?_ hv0
    have hmv : (toField K).mapMatrix aR5R5 *ᵥ v =
        (32 * (2 + 30 * u + 130 * u ^ 2 - 50 * u ^ 3 - 906 * u ^ 4 - 2851 * u ^ 5)) • v := by
      simp only [aR5R5, map_add, map_zsmul, map_pow, map_one]
      have h := mulVec_add_eig (mulVec_add_eig (mulVec_add_eig (mulVec_add_eig (mulVec_add_eig
        (mulVec_zsmul_eig (-2851) (mulVec_pow_eig hm2uK 5))
        (mulVec_zsmul_eig (-1812) (mulVec_pow_eig hm2uK 4)))
        (mulVec_zsmul_eig (-200) (mulVec_pow_eig hm2uK 3)))
        (mulVec_zsmul_eig 1040 (mulVec_pow_eig hm2uK 2)))
        (mulVec_zsmul_eig 480 hm2uK)) (mulVec_zsmul_eig 64 hOne)
      rw [h]; congr 1; push_cast; ring
    rw [hmv, hr5]; simp


end YSideMatrices

end LaplagneSOS
