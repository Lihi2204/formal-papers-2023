module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06220.Models

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Example 1.3: Explicit Rational Model Equivalence and Shared Integral Helpers

Formalization of Example 1.3 (`\label{ex1}`, `\eqref{cob}`) over `ℚ` together with shared
upper-triangular, `ℤ`-Hessian, and recursive `ℤ`-determinant helpers for concrete models from Tom
Fisher and Mengzhen Liu, *Minimisation of 2-coverings of genus 2 Jacobians* (`arXiv:2309.06220v1`,
Section 1.1), proved under standard Lean axioms in `namespace Papers.«arxiv-2309.06220»`.

## Main declarations

* **Shared helpers**: `intHessOfUpper`, `detIntRec`, `det_eq_detIntRec`,
  `quad_eq_of_hessianMat_eq`, `hessianMat_quadOfUpper_int`, `modelDetPoly_eq_of_int_hessian`,
  `separable_of_int_bezout`, `quadOfUpper_matrix_apply`, `coeffUpper_proj_of_le`.
* **Example 1.3 (`\label{ex1}`, `\eqref{cob}`)**: `ex1Poly`, `ex1Lam1`, `ex1H1`, `ex1C`, `ex1P`,
  `ex1Lam2`, `ex1H2`, `ex1Poly_natDegree`, `ex1Poly_separable`, `modelAct_ex1`, `kEquiv_ex1`,
  `isModel_ex1H2`, `isModel_ex1H1`.

## Source correspondence

`main.tex` (`arXiv:2309.06220v1`), Section 1.1 (`\label{ex1}`,
`\eqref{cob}`, lines 145–176). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix Polynomial

/-! ### 1. Shared Algebraic Helpers for Rational Models and Polynomials -/

section Helpers

/-- Symmetric `ℤ`-Hessian matrix built from an upper-triangular integer matrix `C`, doubling
diagonal entries and leaving off-diagonal entries unchanged. -/
@[expose] def intHessOfUpper (C : Matrix (Fin 6) (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦ if i = j then 2 * C i i else C i j

/-- Definitional unfolding of `intHessOfUpper`. -/
theorem intHessOfUpper_def (C : Matrix (Fin 6) (Fin 6) ℤ) :
    intHessOfUpper C = Matrix.of fun i j ↦ if i = j then 2 * C i i else C i j := by
  rfl

/-- Recursive Laplace determinant of an `n × n` integer matrix for fast kernel evaluation. -/
@[expose] def detIntRec : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | _ + 1, A =>
      ∑ j : Fin _, (-1 : ℤ) ^ (j : ℕ) * A 0 j * detIntRec (A.submatrix Fin.succ j.succAbove)

/-- Agreement between `Matrix.det` and `detIntRec` for any `n × n` integer matrix. -/
theorem det_eq_detIntRec : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ), A.det = detIntRec A
  | 0, A => by simp [detIntRec]
  | n + 1, A => by
    rw [Matrix.det_succ_row_zero, detIntRec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [det_eq_detIntRec]

/-- Two quadratic forms over a field of characteristic `≠ 2` are equal if their `hessianMat`
matrices agree. -/
theorem quad_eq_of_hessianMat_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {Q₁ Q₂ : QuadraticForm K (Fin 6 → K)} (h : hessianMat Q₁ = hessianMat Q₂) : Q₁ = Q₂ := by
  rw [quad_ext_iff_coeffUpper_eq]
  ext i j
  have hij_eq := congrFun (congrFun h i) j
  by_cases hij : i = j
  · subst hij
    rw [hessianMat_diag, hessianMat_diag] at hij_eq
    exact mul_left_cancel₀ h2 hij_eq
  · rwa [hessianMat_eq_coeffUpper_of_ne _ hij, hessianMat_eq_coeffUpper_of_ne _ hij] at hij_eq

/-- `hessianMat` of `quadOfUpper (C.map (Int.castRingHom ℚ))` equals
`(intHessOfUpper C).map (Int.castRingHom ℚ)` whenever `C` is symmetric. -/
theorem hessianMat_quadOfUpper_int (C : Matrix (Fin 6) (Fin 6) ℤ)
    (hC : ∀ i j, C j i = C i j) :
    hessianMat (quadOfUpper (C.map (Int.castRingHom ℚ))) =
      (intHessOfUpper C).map (Int.castRingHom ℚ) := by
  have hsymm : ∀ i j, C.map (Int.castRingHom ℚ) j i = C.map (Int.castRingHom ℚ) i j :=
    fun i j ↦ by simp [Matrix.map_apply, hC i j]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [hessianMat_diag, coeffUpper_quadOfUpper hsymm]
    simp [intHessOfUpper, Matrix.map_apply]
  · rw [hessianMat_eq_coeffUpper_of_ne _ hij, coeffUpper_quadOfUpper hsymm]
    simp [intHessOfUpper, Matrix.map_apply, hij]

/-- Computes `modelDetPoly` of a concrete rational quadratic form via 7 integer evaluation points
using `detIntRec`. -/
theorem modelDetPoly_eq_of_int_hessian (L : ℤ) (hL : (L : ℚ) ≠ 0)
    (C : Matrix (Fin 6) (Fin 6) ℤ) (hC : ∀ i j, C j i = C i j) (rhs : ℚ[X])
    (hdeg : rhs.natDegree ≤ 6) (rhsInt : ℤ → ℤ)
    (hdets : ∀ k ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ),
      detIntRec ((L * k) • bG ℤ - intHessOfUpper C) = rhsInt k)
    (heval : ∀ k : ℤ, (rhsInt k : ℚ) = rhs.eval (k : ℚ)) :
    modelDetPoly (Units.mk0 (L : ℚ) hL) (quadOfUpper (C.map (Int.castRingHom ℚ))) = rhs := by
  let lam : ℚˣ := Units.mk0 (L : ℚ) hL
  let H : QuadraticForm ℚ (Fin 6 → ℚ) := quadOfUpper (C.map (Int.castRingHom ℚ))
  let s : Finset ℚ := ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ).map ⟨Int.cast, Int.cast_injective⟩
  have hs_card : 6 < s.card := by
    rw [Finset.card_map]
    decide
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _ s (fun x hx ↦ ?_)
    (lt_of_le_of_lt (max_le (modelDetPoly_natDegree_le lam H) hdeg) hs_card)
  rcases Finset.mem_map.mp hx with ⟨k, hk, rfl⟩
  change (Polynomial.evalRingHom (k : ℚ)) (modelDetPoly lam H) = rhs.eval (k : ℚ)
  rw [modelDetPoly_def, hessianMat_quadOfUpper_int C hC, RingHom.map_det]
  have hmat : (RingHom.mapMatrix (Polynomial.evalRingHom (k : ℚ)))
      (Polynomial.C lam.1 • ((Polynomial.X : ℚ[X]) • (bG ℚ).map Polynomial.C) -
        ((intHessOfUpper C).map (Int.castRingHom ℚ)).map Polynomial.C) =
      ((L * k) • bG ℤ - intHessOfUpper C).map (Int.castRingHom ℚ) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, lam, Units.val_mk0, ← map_bG (Int.castRingHom ℚ),
      eq_intCast]
    push_cast
    ring
  rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_eq_detIntRec, hdets k hk,
    eq_intCast, heval k]

/-- Separability criterion from a concrete integer-scaled Bezout identity `u * f + v * f' = C N`
with `N ≠ 0`. -/
theorem separable_of_int_bezout {f u v : ℚ[X]} {N : ℚ} (hN : N ≠ 0)
    (hbez : u * f + v * Polynomial.derivative f = Polynomial.C N) : f.Separable :=
  ⟨Polynomial.C N⁻¹ * u, Polynomial.C N⁻¹ * v, by
    calc Polynomial.C N⁻¹ * u * f + Polynomial.C N⁻¹ * v * Polynomial.derivative f
        = Polynomial.C N⁻¹ * (u * f + v * Polynomial.derivative f) := by ring
      _ = Polynomial.C N⁻¹ * Polynomial.C N := by rw [hbez]
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hN, Polynomial.C_1]⟩

/-- Explicit upper-triangular expansion of `quadOfUpper M z` over any commutative ring. -/
theorem quadOfUpper_matrix_apply {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R)
    (z : Fin 6 → R) :
    quadOfUpper M z =
      (M 0 0 * z 0 * z 0 + M 0 1 * z 0 * z 1 + M 0 2 * z 0 * z 2 +
        M 0 3 * z 0 * z 3 + M 0 4 * z 0 * z 4 + M 0 5 * z 0 * z 5) +
      (M 1 1 * z 1 * z 1 + M 1 2 * z 1 * z 2 + M 1 3 * z 1 * z 3 +
        M 1 4 * z 1 * z 4 + M 1 5 * z 1 * z 5) +
      (M 2 2 * z 2 * z 2 + M 2 3 * z 2 * z 3 + M 2 4 * z 2 * z 4 + M 2 5 * z 2 * z 5) +
      (M 3 3 * z 3 * z 3 + M 3 4 * z 3 * z 4 + M 3 5 * z 3 * z 5) +
      (M 4 4 * z 4 * z 4 + M 4 5 * z 4 * z 5) +
      M 5 5 * z 5 * z 5 := by
  change quadOfUpper (fun i j ↦ M i j) z = _
  rw [quadOfUpper_apply, Fin.sum_univ_six]
  have h0 : Finset.Ici (0 : Fin 6) = {0, 1, 2, 3, 4, 5} := by decide
  have h1 : Finset.Ici (1 : Fin 6) = {1, 2, 3, 4, 5} := by decide
  have h2 : Finset.Ici (2 : Fin 6) = {2, 3, 4, 5} := by decide
  have h3 : Finset.Ici (3 : Fin 6) = {3, 4, 5} := by decide
  have h4 : Finset.Ici (4 : Fin 6) = {4, 5} := by decide
  have h5 : Finset.Ici (5 : Fin 6) = {5} := by decide
  rw [h0, h1, h2, h3, h4, h5]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  ring

/-- Upper-triangular coefficients of `QuadraticMap.proj a b` for `a ≤ b`. -/
theorem coeffUpper_proj_of_le {R : Type*} [CommRing R] {a b : Fin 6} (_hab : a ≤ b)
    (i j : Fin 6) :
    coeffUpper (QuadraticMap.proj (R := R) (n := Fin 6) a b) i j =
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [coeffUpper_diag, QuadraticMap.proj_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp_all [eq_comm]
  · rw [coeffUpper_of_ne _ hij]
    simp only [QuadraticMap.polar, QuadraticMap.proj_apply, Pi.add_apply, Pi.single_apply]
    have hmul : ∀ p q r s : R, (p + q) * (r + s) - p * r - q * s = p * s + q * r := fun _ _ _ _ ↦ by
      ring
    rw [hmul]
    split_ifs <;> simp_all [eq_comm]

end Helpers

/-! ### 2. Example 1.3: Explicit Rational Model Equivalence (`\label{ex1}`) -/

section Example1

/-- Genus-`2` curve polynomial `f(x) = -28 x^6 + 84 x^5 - 323 x^4 + 506 x^3 - 471 x^2 + 232 x - 60`
over `ℚ`. -/
noncomputable def ex1Poly : ℚ[X] :=
  -28 * Polynomial.X ^ 6 + 84 * Polynomial.X ^ 5 - 323 * Polynomial.X ^ 4 +
    506 * Polynomial.X ^ 3 - 471 * Polynomial.X ^ 2 + 232 * Polynomial.X - 60

/-- Definitional equation for `ex1Poly`. -/
theorem ex1Poly_def :
    ex1Poly =
      -28 * Polynomial.X ^ 6 + 84 * Polynomial.X ^ 5 - 323 * Polynomial.X ^ 4 +
        506 * Polynomial.X ^ 3 - 471 * Polynomial.X ^ 2 + 232 * Polynomial.X - 60 := by
  rfl

/-- Degree-`6` coefficient of `ex1Poly`. -/
@[simp] theorem coeff_six_ex1Poly : ex1Poly.coeff 6 = -28 := by
  rw [ex1Poly_def]
  norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_X]

/-- Initial scaling parameter `λ₁ = 42336` in `ℚˣ`. -/
def ex1Lam1 : ℚˣ := Units.mk0 42336 (by norm_num)

/-- Definitional equation for `ex1Lam1`. -/
theorem ex1Lam1_def : ex1Lam1 = Units.mk0 42336 (by norm_num) := by rfl

/-- Underlying rational value of `ex1Lam1`. -/
@[simp] theorem val_ex1Lam1 : (ex1Lam1 : ℚ) = 42336 := by rfl

private def ex1H1IntMat : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of
    ![ ![25128, 24480, 14031, 15408, 13959, 25407],
       ![24480, 2232, -16407, 4464, -22815, 1161],
       ![14031, -16407, 2329, 15282, 7687, -19547],
       ![15408, 4464, 15282, -2304, -17838, -22590],
       ![13959, -22815, 7687, -17838, -134, 41978],
       ![25407, 1161, -19547, -22590, 41978, -99584] ]

/-- Initial `6`-variable quadratic form `H₁` over `ℚ` representing the `2`-Selmer element. -/
def ex1H1 : QuadraticForm ℚ (Fin 6 → ℚ) :=
  quadOfUpper (ex1H1IntMat.map (Int.castRingHom ℚ))

/-- Definitional equation for `ex1H1`. -/
theorem ex1H1_def :
    ex1H1 = quadOfUpper (
      (Matrix.of
        ![ ![25128, 24480, 14031, 15408, 13959, 25407],
           ![24480, 2232, -16407, 4464, -22815, 1161],
           ![14031, -16407, 2329, 15282, 7687, -19547],
           ![15408, 4464, 15282, -2304, -17838, -22590],
           ![13959, -22815, 7687, -17838, -134, 41978],
           ![25407, 1161, -19547, -22590, 41978, -99584] ] :
        Matrix (Fin 6) (Fin 6) ℤ).map (Int.castRingHom ℚ)) := by
  rfl

/-- Pointwise evaluation of `ex1H1`. -/
@[simp] theorem ex1H1_apply (z : Fin 6 → ℚ) :
    ex1H1 z =
      25128 * z 0 ^ 2 + 24480 * z 0 * z 1 + 14031 * z 0 * z 2 + 15408 * z 0 * z 3 +
        13959 * z 0 * z 4 + 25407 * z 0 * z 5 + 2232 * z 1 ^ 2 - 16407 * z 1 * z 2 +
        4464 * z 1 * z 3 - 22815 * z 1 * z 4 + 1161 * z 1 * z 5 + 2329 * z 2 ^ 2 +
        15282 * z 2 * z 3 + 7687 * z 2 * z 4 - 19547 * z 2 * z 5 - 2304 * z 3 ^ 2 -
        17838 * z 3 * z 4 - 22590 * z 3 * z 5 - 134 * z 4 ^ 2 + 41978 * z 4 * z 5 -
        99584 * z 5 ^ 2 := by
  rw [ex1H1, quadOfUpper_matrix_apply]
  simp only [ex1H1IntMat, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, eq_intCast]
  norm_num
  ring

/-- Scaling factor `c = 1 / 3024` in `ℚˣ` for the model equivalence. -/
def ex1C : ℚˣ := Units.mk0 (1 / 3024) (by norm_num)

/-- Definitional equation for `ex1C`. -/
theorem ex1C_def : ex1C = Units.mk0 (1 / 3024) (by norm_num) := by rfl

/-- Underlying rational value of `ex1C`. -/
@[simp] theorem val_ex1C : (ex1C : ℚ) = 1 / 3024 := by rfl

private def ex1PIntMat : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of
    ![ ![2, -19, 2, 5],
       ![4, 4, -31, 38],
       ![2, 2, 37, 40],
       ![-7, -7, -14, 7] ]

/-- Invertible `4 × 4` rational change-of-coordinates matrix `P` of determinant `444528`. -/
noncomputable def ex1P : GL (Fin 4) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of
      ![ ![2, -19, 2, 5],
         ![4, 4, -31, 38],
         ![2, 2, 37, 40],
         ![-7, -7, -14, 7] ]) <| by
    have hmap : (Matrix.of
        ![ ![2, -19, 2, 5],
           ![4, 4, -31, 38],
           ![2, 2, 37, 40],
           ![-7, -7, -14, 7] ] : Matrix (Fin 4) (Fin 4) ℚ) =
        ex1PIntMat.map (Int.castRingHom ℚ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ex1PIntMat]
    rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have hdet : ex1PIntMat.det = 444528 := by decide
    rw [hdet]
    norm_num

/-- Definitional matrix of `ex1P`. -/
theorem ex1P_def :
    (ex1P : Matrix (Fin 4) (Fin 4) ℚ) =
      Matrix.of
        ![ ![2, -19, 2, 5],
           ![4, 4, -31, 38],
           ![2, 2, 37, 40],
           ![-7, -7, -14, 7] ] := by
  rfl

/-- Underlying `4 × 4` matrix of `ex1P`. -/
@[simp] theorem coe_ex1P :
    (ex1P : Matrix (Fin 4) (Fin 4) ℚ) =
      Matrix.of
        ![ ![2, -19, 2, 5],
           ![4, 4, -31, 38],
           ![2, 2, 37, 40],
           ![-7, -7, -14, 7] ] := by
  rfl

/-- Determinant of `ex1P` equals `444528`. -/
theorem det_ex1P : ex1P.1.det = 444528 := by
  have hmap : ex1P.1 = ex1PIntMat.map (Int.castRingHom ℚ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex1PIntMat]
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hdet : ex1PIntMat.det = 444528 := by decide
  rw [hdet]
  norm_num

/-- Minimised and reduced scaling parameter `λ₂ = 14` in `ℚˣ`. -/
def ex1Lam2 : ℚˣ := Units.mk0 14 (by norm_num)

/-- Definitional equation for `ex1Lam2`. -/
theorem ex1Lam2_def : ex1Lam2 = Units.mk0 14 (by norm_num) := by rfl

/-- Underlying rational value of `ex1Lam2`. -/
@[simp] theorem val_ex1Lam2 : (ex1Lam2 : ℚ) = 14 := by rfl

private def ex1H2IntMat : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of
    ![ ![0, 0, 1, 2, -1, 8],
       ![0, -7, -13, -12, -15, -20],
       ![1, -13, -5, -2, -25, -59],
       ![2, -12, -2, -4, -14, -18],
       ![-1, -15, -25, -14, 17, -37],
       ![8, -20, -59, -18, -37, -11] ]

/-- Minimised and reduced `6`-variable quadratic form `H₂` over `ℚ`. -/
def ex1H2 : QuadraticForm ℚ (Fin 6 → ℚ) :=
  quadOfUpper (ex1H2IntMat.map (Int.castRingHom ℚ))

/-- Definitional equation for `ex1H2`. -/
theorem ex1H2_def :
    ex1H2 = quadOfUpper (
      (Matrix.of
        ![ ![0, 0, 1, 2, -1, 8],
           ![0, -7, -13, -12, -15, -20],
           ![1, -13, -5, -2, -25, -59],
           ![2, -12, -2, -4, -14, -18],
           ![-1, -15, -25, -14, 17, -37],
           ![8, -20, -59, -18, -37, -11] ] :
        Matrix (Fin 6) (Fin 6) ℤ).map (Int.castRingHom ℚ)) := by
  rfl

/-- Pointwise evaluation of `ex1H2`. -/
@[simp] theorem ex1H2_apply (z : Fin 6 → ℚ) :
    ex1H2 z =
      z 0 * z 2 + 2 * z 0 * z 3 - z 0 * z 4 + 8 * z 0 * z 5 - 7 * z 1 ^ 2 -
        13 * z 1 * z 2 - 12 * z 1 * z 3 - 15 * z 1 * z 4 - 20 * z 1 * z 5 -
        5 * z 2 ^ 2 - 2 * z 2 * z 3 - 25 * z 2 * z 4 - 59 * z 2 * z 5 -
        4 * z 3 ^ 2 - 14 * z 3 * z 4 - 18 * z 3 * z 5 + 17 * z 4 ^ 2 -
        37 * z 4 * z 5 - 11 * z 5 ^ 2 := by
  rw [ex1H2, quadOfUpper_matrix_apply]
  simp only [ex1H2IntMat, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, eq_intCast]
  norm_num
  ring

/-- `ex1Poly` has degree `6`. -/
theorem ex1Poly_natDegree : ex1Poly.natDegree = 6 := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by simp))
  rw [ex1Poly_def]
  compute_degree!

/-- `ex1Poly` is separable over `ℚ`. -/
theorem ex1Poly_separable : ex1Poly.Separable := by
  let u : ℚ[X] :=
    -121665936 * Polynomial.X ^ 4 + 243331872 * Polynomial.X ^ 3 -
      779230156 * Polynomial.X ^ 2 + 657564220 * Polynomial.X - 156786950
  let v : ℚ[X] :=
    20277656 * Polynomial.X ^ 5 - 50694140 * Polynomial.X ^ 4 +
      202774694 * Polynomial.X ^ 3 - 253467901 * Polynomial.X ^ 2 +
      162206387 * Polynomial.X - 40548348
  have hderiv : Polynomial.derivative ex1Poly =
      -168 * Polynomial.X ^ 5 + 420 * Polynomial.X ^ 4 - 1292 * Polynomial.X ^ 3 +
        1518 * Polynomial.X ^ 2 - 942 * Polynomial.X + 232 := by
    rw [ex1Poly_def]
    simp only [map_sub, map_add, map_neg, Polynomial.derivative_mul,
      Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_X]
    norm_num [map_ofNat]
    ring
  refine separable_of_int_bezout (N := 264) (u := u) (v := v) (by norm_num) ?_
  rw [hderiv, ex1Poly_def]
  dsimp [u, v]
  norm_num [map_ofNat]
  ring

/-- Applying `(ex1C, mk ex1P)` to `(ex1Lam1, ex1H1)` produces `(ex1Lam2, ex1H2)`. -/
theorem modelAct_ex1 :
    modelAct (ex1Lam1, ex1H1) (ex1C, Matrix.ProjGenLinGroup.mk ex1P) = (ex1Lam2, ex1H2) := by
  rw [modelAct_mk]
  refine Prod.ext (Units.ext (by norm_num)) ?_
  refine quad_eq_of_hessianMat_eq (by norm_num) ?_
  have hsymm1 : ∀ i j, ex1H1IntMat j i = ex1H1IntMat i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  have hsymm2 : ∀ i j, ex1H2IntMat j i = ex1H2IntMat i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  have hP : ex1P.1 = ex1PIntMat.map (Int.castRingHom ℚ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex1PIntMat]
  have hint :
      (wedge2 ex1PIntMat)ᵀ * intHessOfUpper ex1H1IntMat * wedge2 ex1PIntMat =
        (1344252672 : ℤ) • intHessOfUpper ex1H2IntMat := by
    decide
  rw [hessianMat_smul, hessianMat_comp, ex1H1, ex1H2,
    hessianMat_quadOfUpper_int ex1H1IntMat hsymm1,
    hessianMat_quadOfUpper_int ex1H2IntMat hsymm2, det_ex1P, val_ex1C, hP,
    ← map_wedge2 (Int.castRingHom ℚ) ex1PIntMat, ← Matrix.transpose_map, ← Matrix.map_mul,
    ← Matrix.map_mul, hint]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, eq_intCast, Int.cast_mul,
    Int.cast_ofNat]
  ring

/-- `(ex1Lam1, ex1H1)` and `(ex1Lam2, ex1H2)` are `ℚ`-equivalent. -/
theorem kEquiv_ex1 : KEquiv (ex1Lam1, ex1H1) (ex1Lam2, ex1H2) :=
  (kEquiv_def _ _).mpr ⟨(ex1C, Matrix.ProjGenLinGroup.mk ex1P), modelAct_ex1⟩

/-- `(ex1Lam2, ex1H2)` is a rational model for `y^2 = ex1Poly(x)`. -/
theorem isModel_ex1H2 : IsModel ex1Poly ex1Lam2 ex1H2 := by
  rw [isModel_iff, coeff_six_ex1Poly]
  refine ⟨by norm_num, ?_⟩
  have hsymm2 : ∀ i j, ex1H2IntMat j i = ex1H2IntMat i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  refine modelDetPoly_eq_of_int_hessian 14 (by norm_num) ex1H2IntMat hsymm2 _
    (by rw [ex1Poly_def]; compute_degree!)
    (fun k ↦ 268912 * (-28 * k ^ 6 + 84 * k ^ 5 - 323 * k ^ 4 + 506 * k ^ 3 -
      471 * k ^ 2 + 232 * k - 60))
    (by decide) fun k ↦ ?_
  rw [ex1Poly_def, val_ex1Lam2]
  simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
  push_cast
  ring

/-- `(ex1Lam1, ex1H1)` is a rational model for `y^2 = ex1Poly(x)`. -/
theorem isModel_ex1H1 : IsModel ex1Poly ex1Lam1 ex1H1 :=
  (kEquiv_isModel_iff kEquiv_ex1).mpr isModel_ex1H2

end Example1

end Papers.arxiv_2309_06220
