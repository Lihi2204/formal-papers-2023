module

/- Source paper attribution (adapted work): Tristram de Piro, "Non Oscillatory Functions and A
Fourier Inversion Theorem for Some Functions of Very Moderate Decrease", arXiv:2301.07106
(https://arxiv.org/abs/2301.07106), Copyright © 2023 Tristram de Piro, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5);
this Lean 4 formalization is an AI-generated adaptation without endorsement by the author. -/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2301_07106.HermiteQuintic

/-!
# Hermite Septic `C³` Transition Function

This module formalizes the globally `C³` Hermite septic transition function `hermiteSeptic` and
proves its matching, support, `L^∞`, and `L¹` third-derivative bounds
(`\label{differentialequation}`, repaired).

## Main declarations

* `hermiteSepticPoly`, `hermiteSeptic`, `differentialequation`: globally `C³` Hermite septic
  transition function vanishing on `[m + 1 / m, ∞)`, matching `(a₀, a₁, a₂, a₃)` at `m`, with
  uniform `L^∞` bound on `[m, m + 1]` and `L¹` third-derivative bound on `[m, m + 1 / m]` (repaired
  version of `\label{differentialequation}`).

## Source correspondence

* `main.tex` (`arXiv:2301.07106`):
  * `\label{differentialequation}`: `hermiteSeptic`, `differentialequation` (repaired).

## Formalization Notes

* `\label{differentialequation}` (`main.tex`, lines 374--388): the
  third derivative cannot remain sign-definite nor satisfy `∫_m^{m + 1 / m} |h'''| = |a₂|` when
  `(a₀, a₁, a₂, a₃) = (1, 0, 0, 1)`. We construct a globally `C³` Hermite septic function satisfying
  the boundary, uniform `L^∞`, and `L¹` third-derivative bounds.
-/

public section
noncomputable section

open MeasureTheory Filter Polynomial
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2301_07106

private def septicBase0 : Polynomial ℝ :=
  1 - 35 * X ^ 4 + 84 * X ^ 5 - 70 * X ^ 6 + 20 * X ^ 7

private def septicBase1 : Polynomial ℝ :=
  X - 20 * X ^ 4 + 45 * X ^ 5 - 36 * X ^ 6 + 10 * X ^ 7

private def septicBase2 : Polynomial ℝ :=
  C (1 / 2) * (X ^ 2 - 10 * X ^ 4 + 20 * X ^ 5 - 15 * X ^ 6 + 4 * X ^ 7)

private def septicBase3 : Polynomial ℝ :=
  C (1 / 6) * (X ^ 3 - 4 * X ^ 4 + 6 * X ^ 5 - 4 * X ^ 6 + X ^ 7)

private lemma septicBase0_eval_eq (t : ℝ) :
    septicBase0.eval t = (1 - t) ^ 4 * (1 + 4 * t + 10 * t ^ 2 + 20 * t ^ 3) := by
  dsimp [septicBase0]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_one,
    eval_X]; ring

private lemma septicBase1_eval_eq (t : ℝ) :
    septicBase1.eval t = (1 - t) ^ 4 * (t + 4 * t ^ 2 + 10 * t ^ 3) := by
  dsimp [septicBase1]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]; ring

private lemma septicBase2_eval_eq (t : ℝ) :
    septicBase2.eval t = (1 - t) ^ 4 * ((1 / 2) * t ^ 2 + 2 * t ^ 3) := by
  dsimp [septicBase2]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_ofNat,
    eval_X]; ring

private lemma septicBase3_eval_eq (t : ℝ) :
    septicBase3.eval t = (1 / 6) * t ^ 3 * (1 - t) ^ 4 := by
  dsimp [septicBase3]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_ofNat,
    eval_X]; ring

private lemma septicBase0_deriv1 :
    derivative septicBase0 = -140 * X ^ 3 + 420 * X ^ 4 - 420 * X ^ 5 + 140 * X ^ 6 := by
  dsimp [septicBase0]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_ofNat,
    derivative_one, derivative_X, zero_mul, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma septicBase0_deriv2 :
    derivative (derivative septicBase0) =
      -420 * X ^ 2 + 1680 * X ^ 3 - 2100 * X ^ 4 + 840 * X ^ 5 := by
  rw [septicBase0_deriv1]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_neg,
    derivative_ofNat, derivative_X, zero_mul, neg_zero, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma septicBase0_deriv3 :
    derivative (derivative (derivative septicBase0)) =
      -840 * X + 5040 * X ^ 2 - 8400 * X ^ 3 + 4200 * X ^ 4 := by
  rw [septicBase0_deriv2]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_neg,
    derivative_ofNat, derivative_X, zero_mul, neg_zero, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma septicBase1_deriv1 :
    derivative septicBase1 = 1 - 80 * X ^ 3 + 225 * X ^ 4 - 216 * X ^ 5 + 70 * X ^ 6 := by
  dsimp [septicBase1]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_ofNat,
    derivative_X, zero_mul, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma septicBase1_deriv2 :
    derivative (derivative septicBase1) =
      -240 * X ^ 2 + 900 * X ^ 3 - 1080 * X ^ 4 + 420 * X ^ 5 := by
  rw [septicBase1_deriv1]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_ofNat,
    derivative_one, derivative_X, zero_mul, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma septicBase1_deriv3 :
    derivative (derivative (derivative septicBase1)) =
      -480 * X + 2700 * X ^ 2 - 4320 * X ^ 3 + 2100 * X ^ 4 := by
  rw [septicBase1_deriv2]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_neg,
    derivative_ofNat, derivative_X, zero_mul, neg_zero, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma septicBase2_deriv1 :
    derivative septicBase2 =
      C (1 / 2) * (2 * X - 40 * X ^ 3 + 100 * X ^ 4 - 90 * X ^ 5 + 28 * X ^ 6) := by
  dsimp [septicBase2]
  rw [derivative_C_mul]
  congr 1
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_ofNat, derivative_X, zero_mul, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma septicBase2_deriv2 :
    derivative (derivative septicBase2) =
      C (1 / 2) * (2 - 120 * X ^ 2 + 400 * X ^ 3 - 450 * X ^ 4 + 168 * X ^ 5) := by
  rw [septicBase2_deriv1, derivative_C_mul]
  congr 1
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_ofNat, derivative_X, zero_mul, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma septicBase2_deriv3 :
    derivative (derivative (derivative septicBase2)) =
      C (1 / 2) * (-240 * X + 1200 * X ^ 2 - 1800 * X ^ 3 + 840 * X ^ 4) := by
  rw [septicBase2_deriv2, derivative_C_mul]
  congr 1
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_ofNat, derivative_X, zero_mul, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma septicBase3_deriv1 :
    derivative septicBase3 =
      C (1 / 6) * (3 * X ^ 2 - 16 * X ^ 3 + 30 * X ^ 4 - 24 * X ^ 5 + 7 * X ^ 6) := by
  dsimp [septicBase3]
  rw [derivative_C_mul]
  congr 1
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_ofNat, derivative_X, zero_mul, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma septicBase3_deriv2 :
    derivative (derivative septicBase3) =
      C (1 / 6) * (6 * X - 48 * X ^ 2 + 120 * X ^ 3 - 120 * X ^ 4 + 42 * X ^ 5) := by
  rw [septicBase3_deriv1, derivative_C_mul]
  congr 1
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_ofNat, derivative_X, zero_mul, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma septicBase3_deriv3 :
    derivative (derivative (derivative septicBase3)) =
      C (1 / 6) * (6 - 96 * X + 360 * X ^ 2 - 480 * X ^ 3 + 210 * X ^ 4) := by
  rw [septicBase3_deriv2, derivative_C_mul]
  congr 1
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_ofNat, derivative_X, zero_mul, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma poly_comp_affine_deriv (p : Polynomial ℝ) (m : ℝ) :
    derivative (p.comp (C m * (X - C m))) = C m * (derivative p).comp (C m * (X - C m)) := by
  rw [derivative_comp]
  simp only [derivative_mul, derivative_sub, derivative_C, derivative_X, zero_mul, zero_add,
    sub_zero, mul_one]

/-- Degree `≤ 7` Hermite septic polynomial matching `(a₀, a₁, a₂, a₃)` at `m` and `(0, 0, 0, 0)`
at `m + 1 / m`. -/
def hermiteSepticPoly (m a₀ a₁ a₂ a₃ : ℝ) : Polynomial ℝ :=
  let s : Polynomial ℝ := C m * (X - C m)
  C a₀ * septicBase0.comp s + C (a₁ / m) * septicBase1.comp s +
    C (a₂ / m ^ 2) * septicBase2.comp s + C (a₃ / m ^ 3) * septicBase3.comp s

private lemma hermiteSepticPoly_eval (m a₀ a₁ a₂ a₃ x : ℝ) :
    (hermiteSepticPoly m a₀ a₁ a₂ a₃).eval x =
      a₀ * septicBase0.eval (m * (x - m)) +
        (a₁ / m) * septicBase1.eval (m * (x - m)) +
        (a₂ / m ^ 2) * septicBase2.eval (m * (x - m)) +
        (a₃ / m ^ 3) * septicBase3.eval (m * (x - m)) := by
  dsimp [hermiteSepticPoly]
  simp [eval_mul, eval_sub, eval_C, eval_X]

private lemma hermiteSepticPoly_deriv1 {m : ℝ} (hm : m ≠ 0) (a₀ a₁ a₂ a₃ : ℝ) :
    derivative (hermiteSepticPoly m a₀ a₁ a₂ a₃) =
      let s : Polynomial ℝ := C m * (X - C m)
      C (m * a₀) * (derivative septicBase0).comp s +
        C a₁ * (derivative septicBase1).comp s +
        C (a₂ / m) * (derivative septicBase2).comp s +
        C (a₃ / m ^ 2) * (derivative septicBase3).comp s := by
  dsimp [hermiteSepticPoly]
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    poly_comp_affine_deriv]
  have h1 : C (a₁ / m) * (C m * (derivative septicBase1).comp (C m * (X - C m))) =
      C a₁ * (derivative septicBase1).comp (C m * (X - C m)) := by
    rw [← mul_assoc, ← C_mul, div_mul_cancel₀ a₁ hm]
  have h2 : C (a₂ / m ^ 2) * (C m * (derivative septicBase2).comp (C m * (X - C m))) =
      C (a₂ / m) * (derivative septicBase2).comp (C m * (X - C m)) := by
    rw [← mul_assoc, ← C_mul]
    congr 2
    field_simp [hm]
  have h3 : C (a₃ / m ^ 3) * (C m * (derivative septicBase3).comp (C m * (X - C m))) =
      C (a₃ / m ^ 2) * (derivative septicBase3).comp (C m * (X - C m)) := by
    rw [← mul_assoc, ← C_mul]
    congr 2
    field_simp [hm]
  rw [h1, h2, h3]
  simp only [C_mul, mul_assoc]
  ring

private lemma hermiteSepticPoly_deriv2 {m : ℝ} (hm : m ≠ 0) (a₀ a₁ a₂ a₃ : ℝ) :
    derivative (derivative (hermiteSepticPoly m a₀ a₁ a₂ a₃)) =
      let s : Polynomial ℝ := C m * (X - C m)
      C (m ^ 2 * a₀) * (derivative (derivative septicBase0)).comp s +
        C (m * a₁) * (derivative (derivative septicBase1)).comp s +
        C a₂ * (derivative (derivative septicBase2)).comp s +
        C (a₃ / m) * (derivative (derivative septicBase3)).comp s := by
  rw [hermiteSepticPoly_deriv1 hm]
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    poly_comp_affine_deriv]
  have h2 : C (a₂ / m) * (C m * (derivative (derivative septicBase2)).comp (C m * (X - C m))) =
      C a₂ * (derivative (derivative septicBase2)).comp (C m * (X - C m)) := by
    rw [← mul_assoc, ← C_mul, div_mul_cancel₀ a₂ hm]
  have h3 : C (a₃ / m ^ 2) * (C m * (derivative (derivative septicBase3)).comp (C m * (X - C m))) =
      C (a₃ / m) * (derivative (derivative septicBase3)).comp (C m * (X - C m)) := by
    rw [← mul_assoc, ← C_mul]
    congr 2
    field_simp [hm]
  rw [h2, h3]
  simp only [C_mul, C_pow]
  ring

private lemma hermiteSepticPoly_deriv3 {m : ℝ} (hm : m ≠ 0) (a₀ a₁ a₂ a₃ : ℝ) :
    derivative (derivative (derivative (hermiteSepticPoly m a₀ a₁ a₂ a₃))) =
      let s : Polynomial ℝ := C m * (X - C m)
      C (m ^ 3 * a₀) * (derivative (derivative (derivative septicBase0))).comp s +
        C (m ^ 2 * a₁) * (derivative (derivative (derivative septicBase1))).comp s +
        C (m * a₂) * (derivative (derivative (derivative septicBase2))).comp s +
        C a₃ * (derivative (derivative (derivative septicBase3))).comp s := by
  rw [hermiteSepticPoly_deriv2 hm]
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    poly_comp_affine_deriv]
  have h3 : C (a₃ / m) *
      (C m * (derivative (derivative (derivative septicBase3))).comp (C m * (X - C m))) =
      C a₃ * (derivative (derivative (derivative septicBase3))).comp (C m * (X - C m)) := by
    rw [← mul_assoc, ← C_mul, div_mul_cancel₀ a₃ hm]
  rw [h3]
  simp only [C_mul, C_pow]
  ring

/-- Globally `C³` Hermite septic transition function equal to `hermiteSepticPoly m a₀ a₁ a₂ a₃`
on `(-∞, m + 1 / m]` and identically `0` on `[m + 1 / m, ∞)`. -/
def hermiteSeptic (m a₀ a₁ a₂ a₃ x : ℝ) : ℝ :=
  if x ≤ m + 1 / m then (hermiteSepticPoly m a₀ a₁ a₂ a₃).eval x else 0

private lemma hermiteSeptic_zero_at_right {m : ℝ} (hm : 0 < m) (a₀ a₁ a₂ a₃ : ℝ) :
    let p := hermiteSepticPoly m a₀ a₁ a₂ a₃
    p.eval (m + 1 / m) = 0 ∧ (derivative p).eval (m + 1 / m) = 0 ∧
      (derivative (derivative p)).eval (m + 1 / m) = 0 ∧
      (derivative (derivative (derivative p))).eval (m + 1 / m) = 0 := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hs1 : m * (m + 1 / m - m) = 1 := by field_simp [hm_ne]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hermiteSepticPoly_eval, hs1, septicBase0_eval_eq, septicBase1_eval_eq,
      septicBase2_eval_eq, septicBase3_eval_eq]
    norm_num
  · rw [hermiteSepticPoly_deriv1 hm_ne]
    simp only [eval_add, eval_mul, eval_comp, eval_C, eval_sub, eval_X, hs1]
    rw [septicBase0_deriv1, septicBase1_deriv1, septicBase2_deriv1, septicBase3_deriv1]
    simp; ring
  · rw [hermiteSepticPoly_deriv2 hm_ne]
    simp only [eval_add, eval_mul, eval_comp, eval_C, eval_sub, eval_X, hs1]
    rw [septicBase0_deriv2, septicBase1_deriv2, septicBase2_deriv2, septicBase3_deriv2]
    simp; ring
  · rw [hermiteSepticPoly_deriv3 hm_ne]
    simp only [eval_add, eval_mul, eval_comp, eval_C, eval_sub, eval_X, hs1]
    rw [septicBase0_deriv3, septicBase1_deriv3, septicBase2_deriv3, septicBase3_deriv3]
    simp; ring

private lemma hermiteSeptic_at_left {m : ℝ} (hm : m ≠ 0) (a₀ a₁ a₂ a₃ : ℝ) :
    let p := hermiteSepticPoly m a₀ a₁ a₂ a₃
    p.eval m = a₀ ∧ (derivative p).eval m = a₁ ∧
      (derivative (derivative p)).eval m = a₂ ∧
      (derivative (derivative (derivative p))).eval m = a₃ := by
  have hs0 : m * (m - m) = 0 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hermiteSepticPoly_eval, hs0, septicBase0_eval_eq, septicBase1_eval_eq,
      septicBase2_eval_eq, septicBase3_eval_eq]
    norm_num
  · rw [hermiteSepticPoly_deriv1 hm]
    simp only [eval_add, eval_mul, eval_comp, eval_C, eval_sub, eval_X, hs0]
    rw [septicBase0_deriv1, septicBase1_deriv1, septicBase2_deriv1, septicBase3_deriv1]
    simp
  · rw [hermiteSepticPoly_deriv2 hm]
    simp only [eval_add, eval_mul, eval_comp, eval_C, eval_sub, eval_X, hs0]
    rw [septicBase0_deriv2, septicBase1_deriv2, septicBase2_deriv2, septicBase3_deriv2]
    simp
  · rw [hermiteSepticPoly_deriv3 hm]
    simp only [eval_add, eval_mul, eval_comp, eval_C, eval_sub, eval_X, hs0]
    rw [septicBase0_deriv3, septicBase1_deriv3, septicBase2_deriv3, septicBase3_deriv3]
    simp

private lemma hermiteSeptic_contDiff_and_derivs {m : ℝ} (hm : 0 < m) (a₀ a₁ a₂ a₃ : ℝ) :
    let p := hermiteSepticPoly m a₀ a₁ a₂ a₃
    ContDiff ℝ 3 (hermiteSeptic m a₀ a₁ a₂ a₃) ∧
      (deriv^[1] (hermiteSeptic m a₀ a₁ a₂ a₃) =
        fun x : ℝ ↦ if x ≤ m + 1 / m then (derivative p).eval x else 0) ∧
      (deriv^[2] (hermiteSeptic m a₀ a₁ a₂ a₃) =
        fun x : ℝ ↦ if x ≤ m + 1 / m then (derivative (derivative p)).eval x else 0) ∧
      (deriv^[3] (hermiteSeptic m a₀ a₁ a₂ a₃) =
        fun x : ℝ ↦
          if x ≤ m + 1 / m then (derivative (derivative (derivative p))).eval x else 0) := by
  intro p
  obtain ⟨h0, h1, h2, h3⟩ := hermiteSeptic_zero_at_right hm a₀ a₁ a₂ a₃
  exact contDiff_three_ite_le h0 h1 h2 h3
    (fun x _ ↦ p.hasDerivAt x) (fun x _ ↦ hasDerivAt_const x 0)
    (fun x _ ↦ (derivative p).hasDerivAt x) (fun x _ ↦ hasDerivAt_const x 0)
    (fun x _ ↦ (derivative (derivative p)).hasDerivAt x) (fun x _ ↦ hasDerivAt_const x 0)
    ((derivative (derivative (derivative p))).continuous.continuousOn) continuousOn_const

/-- **Lemma `differentialequation` (repaired)**: for every `m ≥ 1` and `a₀, a₁, a₂, a₃ : ℝ`,
`h = hermiteSeptic m a₀ a₁ a₂ a₃` is globally `C³`, vanishes on `[m + 1 / m, ∞)`, matches
`(a₀, a₁, a₂, a₃)` at `m` and `(0, 0, 0, 0)` at `m + 1 / m`, satisfies the uniform bound
`|h x| ≤ 35 |a₀| + 15 |a₁| + (5 / 2) |a₂| + (1 / 6) |a₃|` on `[m, m + 1]`, and satisfies
`∫ x in m..(m + 1 / m), |iteratedDeriv 3 h x| ≤
  18480 m² |a₀| + 9600 m |a₁| + 2040 |a₂| + 192 |a₃| / m`. -/
theorem differentialequation {m : ℝ} (hm : 1 ≤ m) (a₀ a₁ a₂ a₃ : ℝ) :
    let h := hermiteSeptic m a₀ a₁ a₂ a₃
    ContDiff ℝ 3 h ∧
      h m = a₀ ∧ iteratedDeriv 1 h m = a₁ ∧ iteratedDeriv 2 h m = a₂ ∧ iteratedDeriv 3 h m = a₃ ∧
      (∀ x : ℝ, m + 1 / m ≤ x → h x = 0) ∧
      h (m + 1 / m) = 0 ∧ iteratedDeriv 1 h (m + 1 / m) = 0 ∧
        iteratedDeriv 2 h (m + 1 / m) = 0 ∧ iteratedDeriv 3 h (m + 1 / m) = 0 ∧
      (∀ x ∈ Set.Icc m (m + 1),
        |h x| ≤ 35 * |a₀| + 15 * |a₁| + (5 / 2) * |a₂| + (1 / 6) * |a₃|) ∧
      (∫ x in m..(m + 1 / m), |iteratedDeriv 3 h x| ≤
        18480 * m ^ 2 * |a₀| + 9600 * m * |a₁| + 2040 * |a₂| + 192 * |a₃| / m) := by
  have hm_pos : 0 < m := by linarith
  have hm_ne : m ≠ 0 := hm_pos.ne'
  dsimp only
  obtain ⟨hcd, hd1, hd2, hd3⟩ := hermiteSeptic_contDiff_and_derivs hm_pos a₀ a₁ a₂ a₃
  obtain ⟨hl0, hl1, hl2, hl3⟩ := hermiteSeptic_at_left hm_ne a₀ a₁ a₂ a₃
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hermiteSeptic_zero_at_right hm_pos a₀ a₁ a₂ a₃
  have hle_m : m ≤ m + 1 / m := by linarith [show (0 : ℝ) ≤ 1 / m by positivity]
  have hid1 : iteratedDeriv 1 (hermiteSeptic m a₀ a₁ a₂ a₃) =
      fun x ↦
        if x ≤ m + 1 / m then (derivative (hermiteSepticPoly m a₀ a₁ a₂ a₃)).eval x else 0 := by
    ext x; rw [iteratedDeriv_eq_iterate, hd1]
  have hid2 : iteratedDeriv 2 (hermiteSeptic m a₀ a₁ a₂ a₃) =
      fun x ↦ if x ≤ m + 1 / m then
        (derivative (derivative (hermiteSepticPoly m a₀ a₁ a₂ a₃))).eval x else 0 := by
    ext x; rw [iteratedDeriv_eq_iterate, hd2]
  have hid3 : iteratedDeriv 3 (hermiteSeptic m a₀ a₁ a₂ a₃) =
      fun x ↦ if x ≤ m + 1 / m then
        (derivative (derivative (derivative (hermiteSepticPoly m a₀ a₁ a₂ a₃)))).eval x else 0 := by
    ext x; rw [iteratedDeriv_eq_iterate, hd3]
  have hvanish : ∀ x : ℝ, m + 1 / m ≤ x → hermiteSeptic m a₀ a₁ a₂ a₃ x = 0 := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hx_lt
    · rw [hermiteSeptic, ite_eq_left le_rfl, hr0]
    · rw [hermiteSeptic, ite_eq_right (not_le.mpr hx_lt)]
  have hsup : ∀ x ∈ Set.Icc m (m + 1),
      |hermiteSeptic m a₀ a₁ a₂ a₃ x| ≤
        35 * |a₀| + 15 * |a₁| + (5 / 2) * |a₂| + (1 / 6) * |a₃| := by
    intro x hx
    by_cases hxr : m + 1 / m ≤ x
    · rw [hvanish x hxr, abs_zero]
      positivity
    · have hx_lt : x < m + 1 / m := lt_of_not_ge hxr
      rw [hermiteSeptic, ite_eq_left hx_lt.le, hermiteSepticPoly_eval]
      let t : ℝ := m * (x - m)
      have ht0 : 0 ≤ t := mul_nonneg hm_pos.le (sub_nonneg.mpr hx.1)
      have ht1 : t ≤ 1 := by
        have hx_le : x - m ≤ 1 / m := by linarith [hx_lt]
        calc t = m * (x - m) := rfl
          _ ≤ m * (1 / m) := mul_le_mul_of_nonneg_left hx_le hm_pos.le
          _ = 1 := mul_one_div_cancel hm_ne
      have h1mt0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have h1mt1 : 1 - t ≤ 1 := by linarith
      have ha4 : (1 - t) ^ 4 ≤ 1 := pow_le_one₀ h1mt0 h1mt1
      have htsq : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
      have htcub : t ^ 3 ≤ 1 := pow_le_one₀ ht0 ht1
      have hq0 : |septicBase0.eval t| ≤ 35 := by
        rw [septicBase0_eval_eq, abs_mul, abs_pow, abs_of_nonneg h1mt0]
        have hb : |1 + 4 * t + 10 * t ^ 2 + 20 * t ^ 3| ≤ 35 := by
          rw [abs_of_nonneg (by positivity)]; linarith
        calc (1 - t) ^ 4 * |1 + 4 * t + 10 * t ^ 2 + 20 * t ^ 3| ≤ 1 * 35 :=
              mul_le_mul ha4 hb (abs_nonneg _) zero_le_one
          _ = 35 := one_mul 35
      have hq1 : |septicBase1.eval t| ≤ 15 := by
        rw [septicBase1_eval_eq, abs_mul, abs_pow, abs_of_nonneg h1mt0]
        have hb : |t + 4 * t ^ 2 + 10 * t ^ 3| ≤ 15 := by
          rw [abs_of_nonneg (by positivity)]; linarith
        calc (1 - t) ^ 4 * |t + 4 * t ^ 2 + 10 * t ^ 3| ≤ 1 * 15 :=
              mul_le_mul ha4 hb (abs_nonneg _) zero_le_one
          _ = 15 := one_mul 15
      have hq2 : |septicBase2.eval t| ≤ 5 / 2 := by
        rw [septicBase2_eval_eq, abs_mul, abs_pow, abs_of_nonneg h1mt0]
        have hb : |(1 / 2) * t ^ 2 + 2 * t ^ 3| ≤ 5 / 2 := by
          rw [abs_of_nonneg (by positivity)]; linarith
        calc (1 - t) ^ 4 * |(1 / 2) * t ^ 2 + 2 * t ^ 3| ≤ 1 * (5 / 2) :=
              mul_le_mul ha4 hb (abs_nonneg _) zero_le_one
          _ = 5 / 2 := one_mul _
      have hq3 : |septicBase3.eval t| ≤ 1 / 6 := by
        rw [septicBase3_eval_eq, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg ht0,
          abs_of_nonneg h1mt0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
        calc (1 / 6 : ℝ) * t ^ 3 * (1 - t) ^ 4 ≤ (1 / 6) * 1 * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left htcub (by positivity)) ha4
                (pow_nonneg h1mt0 4) (by positivity)
          _ = 1 / 6 := by ring
      have h_a1 : |a₁ / m| ≤ |a₁| := by
        rw [abs_div, abs_of_pos hm_pos]; exact div_le_self (abs_nonneg a₁) hm
      have h_a2 : |a₂ / m ^ 2| ≤ |a₂| := by
        rw [abs_div, abs_pow, abs_of_pos hm_pos]
        exact div_le_self (abs_nonneg a₂) (one_le_pow₀ hm)
      have h_a3 : |a₃ / m ^ 3| ≤ |a₃| := by
        rw [abs_div, abs_pow, abs_of_pos hm_pos]
        exact div_le_self (abs_nonneg a₃) (one_le_pow₀ hm)
      change |a₀ * septicBase0.eval t + (a₁ / m) * septicBase1.eval t +
          (a₂ / m ^ 2) * septicBase2.eval t + (a₃ / m ^ 3) * septicBase3.eval t| ≤
        35 * |a₀| + 15 * |a₁| + 5 / 2 * |a₂| + 1 / 6 * |a₃|
      have htri : |a₀ * septicBase0.eval t + (a₁ / m) * septicBase1.eval t +
            (a₂ / m ^ 2) * septicBase2.eval t + (a₃ / m ^ 3) * septicBase3.eval t| ≤
          |a₀ * septicBase0.eval t| + |(a₁ / m) * septicBase1.eval t| +
            |(a₂ / m ^ 2) * septicBase2.eval t| + |(a₃ / m ^ 3) * septicBase3.eval t| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      calc
        |a₀ * septicBase0.eval t + (a₁ / m) * septicBase1.eval t +
            (a₂ / m ^ 2) * septicBase2.eval t + (a₃ / m ^ 3) * septicBase3.eval t|
            ≤ |a₀ * septicBase0.eval t| + |(a₁ / m) * septicBase1.eval t| +
              |(a₂ / m ^ 2) * septicBase2.eval t| + |(a₃ / m ^ 3) * septicBase3.eval t| := htri
        _ = |a₀| * |septicBase0.eval t| + |a₁ / m| * |septicBase1.eval t| +
              |a₂ / m ^ 2| * |septicBase2.eval t| + |a₃ / m ^ 3| * |septicBase3.eval t| := by
          simp only [abs_mul]
        _ ≤ |a₀| * 35 + |a₁| * 15 + |a₂| * (5 / 2) + |a₃| * (1 / 6) := by gcongr
        _ = 35 * |a₀| + 15 * |a₁| + (5 / 2) * |a₂| + (1 / 6) * |a₃| := by ring
  have hL1 : ∫ x in m..(m + 1 / m), |iteratedDeriv 3 (hermiteSeptic m a₀ a₁ a₂ a₃) x| ≤
      18480 * m ^ 2 * |a₀| + 9600 * m * |a₁| + 2040 * |a₂| + 192 * |a₃| / m := by
    let M : ℝ := 18480 * m ^ 3 * |a₀| + 9600 * m ^ 2 * |a₁| + 2040 * m * |a₂| + 192 * |a₃|
    have hpt : ∀ x ∈ Set.Icc m (m + 1 / m),
        |iteratedDeriv 3 (hermiteSeptic m a₀ a₁ a₂ a₃) x| ≤ M := by
      intro x hx
      rw [hid3]
      dsimp only
      rw [ite_eq_left hx.2, hermiteSepticPoly_deriv3 hm_ne]
      let t : ℝ := m * (x - m)
      have ht0 : 0 ≤ t := mul_nonneg hm_pos.le (sub_nonneg.mpr hx.1)
      have ht1 : t ≤ 1 := by
        have hx_le : x - m ≤ 1 / m := by linarith [hx.2]
        calc t = m * (x - m) := rfl
          _ ≤ m * (1 / m) := mul_le_mul_of_nonneg_left hx_le hm_pos.le
          _ = 1 := mul_one_div_cancel hm_ne
      have htsq : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
      have htcub : t ^ 3 ≤ 1 := pow_le_one₀ ht0 ht1
      have htfour : t ^ 4 ≤ 1 := pow_le_one₀ ht0 ht1
      have hq0 : |(derivative (derivative (derivative septicBase0))).eval t| ≤ 18480 := by
        rw [septicBase0_deriv3]
        simp only [eval_sub, eval_add, eval_neg, eval_mul, eval_pow, eval_ofNat, eval_X]
        have htri0 : |-840 * t + 5040 * t ^ 2 - 8400 * t ^ 3 + 4200 * t ^ 4| ≤
            |-840 * t| + |5040 * t ^ 2| + |8400 * t ^ 3| + |4200 * t ^ 4| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        calc
          |-840 * t + 5040 * t ^ 2 - 8400 * t ^ 3 + 4200 * t ^ 4|
              ≤ |-840 * t| + |5040 * t ^ 2| + |8400 * t ^ 3| + |4200 * t ^ 4| := htri0
          _ = 840 * t + 5040 * t ^ 2 + 8400 * t ^ 3 + 4200 * t ^ 4 := by
            rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg ht0,
              abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg t),
              abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (pow_nonneg ht0 3),
              abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (pow_nonneg ht0 4)]
          _ ≤ 18480 := by linarith
      have hq1 : |(derivative (derivative (derivative septicBase1))).eval t| ≤ 9600 := by
        rw [septicBase1_deriv3]
        simp only [eval_sub, eval_add, eval_neg, eval_mul, eval_pow, eval_ofNat, eval_X]
        have htri1 : |-480 * t + 2700 * t ^ 2 - 4320 * t ^ 3 + 2100 * t ^ 4| ≤
            |-480 * t| + |2700 * t ^ 2| + |4320 * t ^ 3| + |2100 * t ^ 4| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        calc
          |-480 * t + 2700 * t ^ 2 - 4320 * t ^ 3 + 2100 * t ^ 4|
              ≤ |-480 * t| + |2700 * t ^ 2| + |4320 * t ^ 3| + |2100 * t ^ 4| := htri1
          _ = 480 * t + 2700 * t ^ 2 + 4320 * t ^ 3 + 2100 * t ^ 4 := by
            rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg ht0,
              abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg t),
              abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (pow_nonneg ht0 3),
              abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (pow_nonneg ht0 4)]
          _ ≤ 9600 := by linarith
      have hq2 : |(derivative (derivative (derivative septicBase2))).eval t| ≤ 2040 := by
        rw [septicBase2_deriv3]
        simp only [eval_sub, eval_add, eval_neg, eval_mul, eval_pow, eval_C, eval_ofNat, eval_X]
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h4080 : |-240 * t + 1200 * t ^ 2 - 1800 * t ^ 3 + 840 * t ^ 4| ≤ 4080 := by
          have htri2 : |-240 * t + 1200 * t ^ 2 - 1800 * t ^ 3 + 840 * t ^ 4| ≤
              |-240 * t| + |1200 * t ^ 2| + |1800 * t ^ 3| + |840 * t ^ 4| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          calc
            |-240 * t + 1200 * t ^ 2 - 1800 * t ^ 3 + 840 * t ^ 4|
                ≤ |-240 * t| + |1200 * t ^ 2| + |1800 * t ^ 3| + |840 * t ^ 4| := htri2
            _ = 240 * t + 1200 * t ^ 2 + 1800 * t ^ 3 + 840 * t ^ 4 := by
              rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg ht0,
                abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg t),
                abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (pow_nonneg ht0 3),
                abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (pow_nonneg ht0 4)]
            _ ≤ 4080 := by linarith
        linarith
      have hq3 : |(derivative (derivative (derivative septicBase3))).eval t| ≤ 192 := by
        rw [septicBase3_deriv3]
        simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_ofNat, eval_X]
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
        have h1152 : |6 - 96 * t + 360 * t ^ 2 - 480 * t ^ 3 + 210 * t ^ 4| ≤ 1152 := by
          have htri3 : |6 - 96 * t + 360 * t ^ 2 - 480 * t ^ 3 + 210 * t ^ 4| ≤
              |6| + |96 * t| + |360 * t ^ 2| + |480 * t ^ 3| + |210 * t ^ 4| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
            exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
          calc
            |6 - 96 * t + 360 * t ^ 2 - 480 * t ^ 3 + 210 * t ^ 4|
                ≤ |6| + |96 * t| + |360 * t ^ 2| + |480 * t ^ 3| + |210 * t ^ 4| := htri3
            _ = 6 + 96 * t + 360 * t ^ 2 + 480 * t ^ 3 + 210 * t ^ 4 := by
              rw [abs_of_nonneg (by norm_num),
                abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg ht0,
                abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg t),
                abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (pow_nonneg ht0 3),
                abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (pow_nonneg ht0 4)]
            _ ≤ 1152 := by linarith
        linarith
      simp only [eval_add, eval_mul, eval_comp, eval_C, eval_sub, eval_X]
      change |m ^ 3 * a₀ * (derivative (derivative (derivative septicBase0))).eval t +
          m ^ 2 * a₁ * (derivative (derivative (derivative septicBase1))).eval t +
          m * a₂ * (derivative (derivative (derivative septicBase2))).eval t +
          a₃ * (derivative (derivative (derivative septicBase3))).eval t| ≤ M
      have htri_M : |m ^ 3 * a₀ * (derivative (derivative (derivative septicBase0))).eval t +
            m ^ 2 * a₁ * (derivative (derivative (derivative septicBase1))).eval t +
            m * a₂ * (derivative (derivative (derivative septicBase2))).eval t +
            a₃ * (derivative (derivative (derivative septicBase3))).eval t| ≤
          |m ^ 3 * a₀ * (derivative (derivative (derivative septicBase0))).eval t| +
            |m ^ 2 * a₁ * (derivative (derivative (derivative septicBase1))).eval t| +
            |m * a₂ * (derivative (derivative (derivative septicBase2))).eval t| +
            |a₃ * (derivative (derivative (derivative septicBase3))).eval t| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      calc
        |m ^ 3 * a₀ * (derivative (derivative (derivative septicBase0))).eval t +
            m ^ 2 * a₁ * (derivative (derivative (derivative septicBase1))).eval t +
            m * a₂ * (derivative (derivative (derivative septicBase2))).eval t +
            a₃ * (derivative (derivative (derivative septicBase3))).eval t|
            ≤ |m ^ 3 * a₀ * (derivative (derivative (derivative septicBase0))).eval t| +
              |m ^ 2 * a₁ * (derivative (derivative (derivative septicBase1))).eval t| +
              |m * a₂ * (derivative (derivative (derivative septicBase2))).eval t| +
              |a₃ * (derivative (derivative (derivative septicBase3))).eval t| := htri_M
        _ = m ^ 3 * |a₀| * |(derivative (derivative (derivative septicBase0))).eval t| +
            m ^ 2 * |a₁| * |(derivative (derivative (derivative septicBase1))).eval t| +
            m * |a₂| * |(derivative (derivative (derivative septicBase2))).eval t| +
            |a₃| * |(derivative (derivative (derivative septicBase3))).eval t| := by
          simp only [abs_mul, abs_pow, abs_of_pos hm_pos]
        _ ≤ m ^ 3 * |a₀| * 18480 + m ^ 2 * |a₁| * 9600 + m * |a₂| * 2040 + |a₃| * 192 := by
          gcongr
        _ = M := by dsimp [M]; ring
    have hint_lhs : IntervalIntegrable
        (fun x : ℝ ↦ |iteratedDeriv 3 (hermiteSeptic m a₀ a₁ a₂ a₃) x|)
        volume m (m + 1 / m) :=
      ((hcd.continuous_iteratedDeriv 3 (by norm_num)).abs).intervalIntegrable m (m + 1 / m)
    have hint_rhs : IntervalIntegrable (fun _ : ℝ ↦ M) volume m (m + 1 / m) :=
      intervalIntegrable_const
    have hle_int := intervalIntegral.integral_mono_on hle_m hint_lhs hint_rhs hpt
    calc
      ∫ x in m..(m + 1 / m), |iteratedDeriv 3 (hermiteSeptic m a₀ a₁ a₂ a₃) x|
          ≤ ∫ _ in m..(m + 1 / m), M := hle_int
      _ = ((m + 1 / m) - m) • M := intervalIntegral.integral_const M
      _ = 18480 * m ^ 2 * |a₀| + 9600 * m * |a₁| + 2040 * |a₂| + 192 * |a₃| / m := by
        rw [smul_eq_mul, add_sub_cancel_left]
        dsimp [M]; field_simp [hm_ne]
  refine ⟨hcd, ?_, ?_, ?_, ?_, hvanish, ?_, ?_, ?_, ?_, hsup, hL1⟩
  · rw [hermiteSeptic, ite_eq_left hle_m]; exact hl0
  · rw [hid1]; dsimp only; rw [ite_eq_left hle_m]; exact hl1
  · rw [hid2]; dsimp only; rw [ite_eq_left hle_m]; exact hl2
  · rw [hid3]; dsimp only; rw [ite_eq_left hle_m]; exact hl3
  · rw [hermiteSeptic, ite_eq_left le_rfl]; exact hr0
  · rw [hid1]; dsimp only; rw [ite_eq_left le_rfl]; exact hr1
  · rw [hid2]; dsimp only; rw [ite_eq_left le_rfl]; exact hr2
  · rw [hid3]; dsimp only; rw [ite_eq_left le_rfl]; exact hr3

end Papers.arxiv_2301_07106
