/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Colangeli, M. H. Duong, A. Muntean,
   "Model reduction of Brownian oscillators: quantification of errors and long-time behaviour",
   arXiv:2304.00307, https://arxiv.org/abs/2304.00307, DOI:
   https://doi.org/10.1088/1751-8121/ace948. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Analysis.Matrix.SylvesterExponential
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Explicit Real `2 × 2` Matrix Exponential Formula and Trichotomy

This module formalizes the explicit real `2 × 2` matrix exponential formula from Section 2.3 of
Colangeli, Duong, and Muntean (`error.tex`, `arXiv:2304.00307`),
proving the sharp positive-discriminant formula via Sylvester–Lagrange interpolation together with
the complete real `2 × 2` exponential trichotomy and counterexamples showing that the source's
unrestricted `\eqref{magic}` hypothesis fails for zero and negative discriminants.

## Main declarations

- `Papers.arxiv_2304_00307.twoByTwo`, `Papers.arxiv_2304_00307.twoByTwo_def`,
  `Papers.arxiv_2304_00307.twoByTwo_apply`,
  `Papers.arxiv_2304_00307.twoByTwo_apply_zero_zero`,
  `Papers.arxiv_2304_00307.twoByTwo_apply_zero_one`,
  `Papers.arxiv_2304_00307.twoByTwo_apply_one_zero`,
  `Papers.arxiv_2304_00307.twoByTwo_apply_one_one`, `Papers.arxiv_2304_00307.twoByTwo_trace`,
  `Papers.arxiv_2304_00307.twoByTwo_det`, `Papers.arxiv_2304_00307.twoByTwo_smul`,
  `Papers.arxiv_2304_00307.twoByTwo_charpoly`: canonical `2 × 2`
  real matrix constructor and algebraic API.
- `Papers.arxiv_2304_00307.paperExpTwoNumerator`,
  `Papers.arxiv_2304_00307.paperExpTwoNumerator_def`,
  `Papers.arxiv_2304_00307.paperExpTwoNumerator_apply`: exact numerator matrix matching
  `\eqref{magic}`.
- `Papers.arxiv_2304_00307.exp_twoByTwo_of_disc_pos`,
  `Papers.arxiv_2304_00307.exp_twoByTwo_apply_of_disc_pos`,
  `Papers.arxiv_2304_00307.exp_smul_twoByTwo_of_disc_pos`,
  `Papers.arxiv_2304_00307.exp_smul_twoByTwo_of_disc_pos_of_pos`,
  `Papers.arxiv_2304_00307.exp_smul_twoByTwo_eq_of_disc_pos`,
  `Papers.arxiv_2304_00307.exp_smul_twoByTwo_apply_eq_of_disc_pos`:
  repaired `2 × 2` matrix exponential formula for strictly positive discriminant
  `0 < (a - d) ^ 2 + 4 * b * c` and its time-`t` scaled forms.
- `Papers.arxiv_2304_00307.exp_twoByTwo_of_disc_eq_zero`,
  `Papers.arxiv_2304_00307.exp_smul_twoByTwo_of_disc_eq_zero`,
  `Papers.arxiv_2304_00307.exp_twoByTwo_of_disc_neg`,
  `Papers.arxiv_2304_00307.exp_smul_twoByTwo_of_disc_neg`:
  zero-discriminant (Jordan/scalar) and negative-discriminant (elliptic/rotational) cases
  completing the real `2 × 2` matrix exponential trichotomy.
- `Papers.arxiv_2304_00307.not_magic_formula_identity_finTwo`,
  `Papers.arxiv_2304_00307.not_magic_formula_jordan_finTwo`,
  `Papers.arxiv_2304_00307.exp_rotation_finTwo_apply_zero_zero`,
  `Papers.arxiv_2304_00307.not_magic_formula_rotation_finTwo`,
  `Papers.arxiv_2304_00307.not_forall_magic_formula_of_sq_sum_pos`: counterexamples satisfying the
  standing
  hypothesis `0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2` where `\eqref{magic}` fails.

## Source correspondence

- `error.tex` (`arXiv:2304.00307`), Section 2.3:
  - Numerator matrix: `Papers.arxiv_2304_00307.paperExpTwoNumerator`.
  - Positive-discriminant repair: `Papers.arxiv_2304_00307.exp_twoByTwo_of_disc_pos`,
    `Papers.arxiv_2304_00307.exp_smul_twoByTwo_of_disc_pos`,
    `Papers.arxiv_2304_00307.exp_smul_twoByTwo_of_disc_pos_of_pos`,
    `Papers.arxiv_2304_00307.exp_smul_twoByTwo_eq_of_disc_pos`.
  - Zero- and negative-discriminant extensions:
    `Papers.arxiv_2304_00307.exp_twoByTwo_of_disc_eq_zero`,
    `Papers.arxiv_2304_00307.exp_smul_twoByTwo_of_disc_eq_zero`,
    `Papers.arxiv_2304_00307.exp_twoByTwo_of_disc_neg`,
    `Papers.arxiv_2304_00307.exp_smul_twoByTwo_of_disc_neg`.

## Formalization Notes

In `error.tex` (Section 2.3,
`\eqref{magic}`), the formula `(1 / Δ) • paperExpTwoNumerator a b c d` is stated under only
`a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 > 0`. This requires the stricter discriminant condition
`(a - d) ^ 2 + 4 * b * c > 0`:
1. When `(a - d) ^ 2 + 4 * b * c = 0`, `Δ = 0` so division by `Δ` is undefined; witnesses
   `Papers.arxiv_2304_00307.twoByTwo 1 0 0 1`
   (`Papers.arxiv_2304_00307.not_magic_formula_identity_finTwo`) and
   `Papers.arxiv_2304_00307.twoByTwo 1 1 0 1`
   (`Papers.arxiv_2304_00307.not_magic_formula_jordan_finTwo`) satisfy
   `0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2` while violating the literal formula.
2. When `(a - d) ^ 2 + 4 * b * c < 0`, no real square root `Δ` exists; the rotation generator
   `Papers.arxiv_2304_00307.twoByTwo 0 1 (-1) 0`
   (`Papers.arxiv_2304_00307.not_magic_formula_rotation_finTwo`) satisfies
   `0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2`, has discriminant `-4 < 0`, and has `(0, 0)` exponential
   entry `Real.cos 1 ≠ 0` (`Papers.arxiv_2304_00307.exp_rotation_finTwo_apply_zero_zero`).
- Also note that for `t < 0`, `Real.sqrt ((t * a - t * d) ^ 2 + 4 * (t * b) * (t * c))` equals
  `|t| * Δ`, so scaling `\eqref{magic}` via `paperExpTwoNumerator (t * a) ...` carries `|t| * Δ`
  in general (`Papers.arxiv_2304_00307.exp_smul_twoByTwo_of_disc_pos`) and `t * Δ` for `0 < t`
  (`Papers.arxiv_2304_00307.exp_smul_twoByTwo_of_disc_pos_of_pos`), while
  `Papers.arxiv_2304_00307.exp_smul_twoByTwo_eq_of_disc_pos`
  holds uniformly for all `t : ℝ`.
-/

public section

open Matrix NormedSpace Polynomial
open scoped Matrix

namespace Papers.arxiv_2304_00307

/-! ### Canonical `2 × 2` Real Matrix Constructor and Paper Numerator -/

section Builder

/-- The `2 × 2` real matrix with entries `a, b` in row `0` and `c, d` in row `1`. -/
def twoByTwo (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

/-- Definitional expansion of `twoByTwo`. -/
theorem twoByTwo_def (a b c d : ℝ) :
    twoByTwo a b c d =
      Matrix.of fun
        | 0, 0 => a
        | 0, 1 => b
        | 1, 0 => c
        | 1, 1 => d := by
  rfl

/-- Entrywise evaluation of `twoByTwo`. -/
@[simp, grind =]
theorem twoByTwo_apply (a b c d : ℝ) (i j : Fin 2) :
    twoByTwo a b c d i j =
      (fun
        | 0, 0 => a
        | 0, 1 => b
        | 1, 0 => c
        | 1, 1 => d) i j := by
  rfl

/-- Evaluation of `twoByTwo` at `(0, 0)`. -/
theorem twoByTwo_apply_zero_zero (a b c d : ℝ) : twoByTwo a b c d 0 0 = a := by rfl

/-- Evaluation of `twoByTwo` at `(0, 1)`. -/
theorem twoByTwo_apply_zero_one (a b c d : ℝ) : twoByTwo a b c d 0 1 = b := by rfl

/-- Evaluation of `twoByTwo` at `(1, 0)`. -/
theorem twoByTwo_apply_one_zero (a b c d : ℝ) : twoByTwo a b c d 1 0 = c := by rfl

/-- Evaluation of `twoByTwo` at `(1, 1)`. -/
theorem twoByTwo_apply_one_one (a b c d : ℝ) : twoByTwo a b c d 1 1 = d := by rfl

/-- Trace of `twoByTwo a b c d`. -/
@[simp]
theorem twoByTwo_trace (a b c d : ℝ) : (twoByTwo a b c d).trace = a + d := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Determinant of `twoByTwo a b c d`. -/
@[simp]
theorem twoByTwo_det (a b c d : ℝ) : (twoByTwo a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

/-- Scalar multiplication distributes into `twoByTwo`. -/
@[simp]
theorem twoByTwo_smul (t a b c d : ℝ) :
    t • twoByTwo a b c d = twoByTwo (t * a) (t * b) (t * c) (t * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Characteristic polynomial of `twoByTwo a b c d`. -/
theorem twoByTwo_charpoly (a b c d : ℝ) :
    (twoByTwo a b c d).charpoly =
      X ^ 2 - C (a + d) * X + C (a * d - b * c) := by
  rw [Matrix.charpoly_fin_two, twoByTwo_trace, twoByTwo_det]

private lemma twoByTwo_sub_smul_one (a b c d r : ℝ) :
    twoByTwo a b c d - r • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      twoByTwo (a - r) b c (d - r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma traceless_twoByTwo_sq (a b c d : ℝ) :
    (twoByTwo a b c d - ((a + d) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 =
      (((a - d) ^ 2 + 4 * b * c) / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [twoByTwo_sub_smul_one, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

noncomputable section

/-- Exact numerator matrix `(mᵢⱼ)` appearing in the `2 × 2` real matrix exponential formula. -/
def paperExpTwoNumerator (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Δ : ℝ := Real.sqrt ((a - d) ^ 2 + 4 * b * c)
  twoByTwo
    (Real.exp ((a + d) / 2) * (Δ * Real.cosh (Δ / 2) + (a - d) * Real.sinh (Δ / 2)))
    (2 * b * Real.exp ((a + d) / 2) * Real.sinh (Δ / 2))
    (2 * c * Real.exp ((a + d) / 2) * Real.sinh (Δ / 2))
    (Real.exp ((a + d) / 2) * (Δ * Real.cosh (Δ / 2) + (d - a) * Real.sinh (Δ / 2)))

/-- Definitional expansion of `paperExpTwoNumerator`. -/
theorem paperExpTwoNumerator_def (a b c d : ℝ) :
    paperExpTwoNumerator a b c d =
      let Δ : ℝ := Real.sqrt ((a - d) ^ 2 + 4 * b * c)
      twoByTwo
        (Real.exp ((a + d) / 2) * (Δ * Real.cosh (Δ / 2) + (a - d) * Real.sinh (Δ / 2)))
        (2 * b * Real.exp ((a + d) / 2) * Real.sinh (Δ / 2))
        (2 * c * Real.exp ((a + d) / 2) * Real.sinh (Δ / 2))
        (Real.exp ((a + d) / 2) * (Δ * Real.cosh (Δ / 2) + (d - a) * Real.sinh (Δ / 2))) := by
  rfl

/-- Entrywise evaluation of `paperExpTwoNumerator`. -/
@[simp, grind =]
theorem paperExpTwoNumerator_apply (a b c d : ℝ) (i j : Fin 2) :
    paperExpTwoNumerator a b c d i j =
      (let Δ : ℝ := Real.sqrt ((a - d) ^ 2 + 4 * b * c)
      twoByTwo
        (Real.exp ((a + d) / 2) * (Δ * Real.cosh (Δ / 2) + (a - d) * Real.sinh (Δ / 2)))
        (2 * b * Real.exp ((a + d) / 2) * Real.sinh (Δ / 2))
        (2 * c * Real.exp ((a + d) / 2) * Real.sinh (Δ / 2))
        (Real.exp ((a + d) / 2) * (Δ * Real.cosh (Δ / 2) + (d - a) * Real.sinh (Δ / 2))))
        i j := by
  rfl

end

end Builder

/-! ### Repaired Positive-Discriminant Formula -/

section PositiveDiscriminant

noncomputable section

/-- Explicit matrix exponential formula for `t • twoByTwo a b c d` when
`0 < (a - d) ^ 2 + 4 * b * c`, valid for every `t : ℝ` (including `t = 0` and `t < 0`). -/
theorem exp_smul_twoByTwo_eq_of_disc_pos {a b c d : ℝ}
    (hdisc : 0 < (a - d) ^ 2 + 4 * b * c) (t : ℝ) :
    let Δ : ℝ := Real.sqrt ((a - d) ^ 2 + 4 * b * c)
    NormedSpace.exp (t • twoByTwo a b c d) =
      Δ⁻¹ • twoByTwo
        (Real.exp (t * (a + d) / 2) *
          (Δ * Real.cosh (t * Δ / 2) + (a - d) * Real.sinh (t * Δ / 2)))
        (2 * b * Real.exp (t * (a + d) / 2) * Real.sinh (t * Δ / 2))
        (2 * c * Real.exp (t * (a + d) / 2) * Real.sinh (t * Δ / 2))
        (Real.exp (t * (a + d) / 2) *
          (Δ * Real.cosh (t * Δ / 2) + (d - a) * Real.sinh (t * Δ / 2))) := by
  dsimp only
  set Δ : ℝ := Real.sqrt ((a - d) ^ 2 + 4 * b * c)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc
  have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
  have hΔ_sq : Δ ^ 2 = (a - d) ^ 2 + 4 * b * c := Real.sq_sqrt hdisc.le
  let r₀ : ℝ := (a + d + Δ) / 2
  let r₁ : ℝ := (a + d - Δ) / 2
  let v : Fin 2 → ℝ := ![r₀, r₁]
  have hv : Function.Injective v := by
    intro i j hij
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · rfl
    · exfalso
      simp only [v, cons_val_zero, cons_val_one, r₀, r₁] at hij
      linarith
    · exfalso
      simp only [v, cons_val_zero, cons_val_one, r₀, r₁] at hij
      linarith
    · rfl
  have hroot : ∀ i, (twoByTwo a b c d).charpoly.IsRoot (v i) := by
    intro i
    rw [IsRoot.def, twoByTwo_charpoly]
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [v, cons_val_zero, cons_val_one]
    · linear_combination (1 / 4 : ℝ) * hΔ_sq
    · linear_combination (1 / 4 : ℝ) * hΔ_sq
  have hexp := exp_smul_eq_sum_of_isRoot_charpoly hv hroot t
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [Fin.sum_univ_two] at hexp
  have hv0 : v 0 = r₀ := rfl
  have hv1 : v 1 = r₁ := rfl
  have hP0 : sylvesterProjector Finset.univ v (twoByTwo a b c d) 0 =
      Δ⁻¹ • (twoByTwo a b c d - r₁ • 1) := by
    rw [huniv, sylvesterProjector_pair_left (by decide) (twoByTwo a b c d), hv0, hv1]
    have hdiff : r₀ - r₁ = Δ := by simp only [r₀, r₁]; ring
    rw [hdiff]
  have hP1 : sylvesterProjector Finset.univ v (twoByTwo a b c d) 1 =
      (-Δ)⁻¹ • (twoByTwo a b c d - r₀ • 1) := by
    rw [huniv, sylvesterProjector_pair_right (by decide) (twoByTwo a b c d), hv0, hv1]
    have hdiff : r₁ - r₀ = -Δ := by simp only [r₀, r₁]; ring
    rw [hdiff]
  rw [hexp, hv0, hv1, hP0, hP1, ← Real.exp_eq_exp_ℝ]
  have hexp0 : Real.exp (t * r₀) =
      Real.exp (t * (a + d) / 2) * Real.exp (t * Δ / 2) := by
    rw [← Real.exp_add]
    congr 1
    simp only [r₀]
    ring
  have hexp1 : Real.exp (t * r₁) =
      Real.exp (t * (a + d) / 2) * Real.exp (-(t * Δ / 2)) := by
    rw [← Real.exp_add]
    congr 1
    simp only [r₁]
    ring
  rw [hexp0, hexp1]
  ext i j
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, twoByTwo_apply_zero_zero,
      twoByTwo_apply_zero_one, twoByTwo_apply_one_zero, twoByTwo_apply_one_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul,
      Real.cosh_eq, Real.sinh_eq] <;>
    field_simp [hΔ_ne] <;>
    simp only [r₀, r₁] <;>
    ring

/-- Entrywise matrix exponential formula for `t • twoByTwo a b c d` when
`0 < (a - d) ^ 2 + 4 * b * c`, valid for every `t : ℝ`. -/
theorem exp_smul_twoByTwo_apply_eq_of_disc_pos {a b c d : ℝ}
    (hdisc : 0 < (a - d) ^ 2 + 4 * b * c) (t : ℝ) (i j : Fin 2) :
    let Δ : ℝ := Real.sqrt ((a - d) ^ 2 + 4 * b * c)
    NormedSpace.exp (t • twoByTwo a b c d) i j =
      Δ⁻¹ * twoByTwo
        (Real.exp (t * (a + d) / 2) *
          (Δ * Real.cosh (t * Δ / 2) + (a - d) * Real.sinh (t * Δ / 2)))
        (2 * b * Real.exp (t * (a + d) / 2) * Real.sinh (t * Δ / 2))
        (2 * c * Real.exp (t * (a + d) / 2) * Real.sinh (t * Δ / 2))
        (Real.exp (t * (a + d) / 2) *
          (Δ * Real.cosh (t * Δ / 2) + (d - a) * Real.sinh (t * Δ / 2))) i j := by
  dsimp only
  rw [exp_smul_twoByTwo_eq_of_disc_pos hdisc t, Matrix.smul_apply, smul_eq_mul]

/-- Repaired `2 × 2` real matrix exponential formula: when `0 < (a - d) ^ 2 + 4 * b * c`,
`exp (twoByTwo a b c d) = Δ⁻¹ • paperExpTwoNumerator a b c d`. -/
theorem exp_twoByTwo_of_disc_pos {a b c d : ℝ}
    (hdisc : 0 < (a - d) ^ 2 + 4 * b * c) :
    NormedSpace.exp (twoByTwo a b c d) =
      (Real.sqrt ((a - d) ^ 2 + 4 * b * c))⁻¹ • paperExpTwoNumerator a b c d := by
  simpa only [one_smul, one_mul, paperExpTwoNumerator_def] using
    exp_smul_twoByTwo_eq_of_disc_pos hdisc 1

/-- Entrywise evaluation of the repaired `2 × 2` real matrix exponential formula under
`0 < (a - d) ^ 2 + 4 * b * c`. -/
theorem exp_twoByTwo_apply_of_disc_pos {a b c d : ℝ}
    (hdisc : 0 < (a - d) ^ 2 + 4 * b * c) (i j : Fin 2) :
    NormedSpace.exp (twoByTwo a b c d) i j =
      (Real.sqrt ((a - d) ^ 2 + 4 * b * c))⁻¹ * paperExpTwoNumerator a b c d i j := by
  rw [exp_twoByTwo_of_disc_pos hdisc, Matrix.smul_apply, smul_eq_mul]

/-- Scaled `2 × 2` real matrix exponential formula in terms of `paperExpTwoNumerator`
for any nonzero `t : ℝ` when `0 < (a - d) ^ 2 + 4 * b * c` (the denominator carries `|t| * Δ`). -/
theorem exp_smul_twoByTwo_of_disc_pos {a b c d : ℝ}
    (hdisc : 0 < (a - d) ^ 2 + 4 * b * c) {t : ℝ} (ht : t ≠ 0) :
    let Δ : ℝ := Real.sqrt ((a - d) ^ 2 + 4 * b * c)
    NormedSpace.exp (t • twoByTwo a b c d) =
      (|t| * Δ)⁻¹ • paperExpTwoNumerator (t * a) (t * b) (t * c) (t * d) := by
  dsimp only
  have ht_disc : 0 < (t * a - t * d) ^ 2 + 4 * (t * b) * (t * c) := by
    have hfac : (t * a - t * d) ^ 2 + 4 * (t * b) * (t * c) =
        t ^ 2 * ((a - d) ^ 2 + 4 * b * c) := by ring
    rw [hfac]
    exact mul_pos (sq_pos_of_ne_zero ht) hdisc
  have hsqrt : Real.sqrt ((t * a - t * d) ^ 2 + 4 * (t * b) * (t * c)) =
      |t| * Real.sqrt ((a - d) ^ 2 + 4 * b * c) := by
    have hfac : (t * a - t * d) ^ 2 + 4 * (t * b) * (t * c) =
        t ^ 2 * ((a - d) ^ 2 + 4 * b * c) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
  rw [twoByTwo_smul, exp_twoByTwo_of_disc_pos ht_disc, hsqrt]

/-- Scaled `2 × 2` real matrix exponential formula in terms of `paperExpTwoNumerator`
for `0 < t` when `0 < (a - d) ^ 2 + 4 * b * c`. -/
theorem exp_smul_twoByTwo_of_disc_pos_of_pos {a b c d : ℝ}
    (hdisc : 0 < (a - d) ^ 2 + 4 * b * c) {t : ℝ} (ht : 0 < t) :
    let Δ : ℝ := Real.sqrt ((a - d) ^ 2 + 4 * b * c)
    NormedSpace.exp (t • twoByTwo a b c d) =
      (t * Δ)⁻¹ • paperExpTwoNumerator (t * a) (t * b) (t * c) (t * d) := by
  simpa only [abs_of_pos ht] using exp_smul_twoByTwo_of_disc_pos hdisc ht.ne'

end

end PositiveDiscriminant

/-! ### Zero- and Negative-Discriminant Cases (Complete `2 × 2` Trichotomy) -/

section Trichotomy

noncomputable section

private lemma exp_smul_one_finTwo (r : ℝ) :
    NormedSpace.exp (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [smul_one_eq_diagonal, Matrix.exp_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.diagonal_apply_eq, Pi.coe_exp, Real.exp_eq_exp_ℝ]
  · simp [hij]

private lemma exp_add_trace_split (a b c d t : ℝ) :
    NormedSpace.exp (t • twoByTwo a b c d) =
      Real.exp (t * (a + d) / 2) •
        NormedSpace.exp (t • (twoByTwo a b c d - ((a + d) / 2) • 1)) := by
  set μ : ℝ := (a + d) / 2
  set B : Matrix (Fin 2) (Fin 2) ℝ := twoByTwo a b c d - μ • 1
  have hsplit : t • twoByTwo a b c d = (t * μ) • 1 + t • B := by
    rw [← smul_smul, ← smul_add]
    congr 1
    simp only [B, add_sub_cancel]
  have hcomm : Commute ((t * μ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (t • B) :=
    ((Commute.one_left B).smul_left (t * μ)).smul_right t
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_finTwo, Matrix.smul_mul,
    Matrix.one_mul, mul_div_assoc]

/-- Scaled `2 × 2` real matrix exponential formula in the zero-discriminant (Jordan/scalar) case
`(a - d) ^ 2 + 4 * b * c = 0`, valid for every `t : ℝ`. -/
theorem exp_smul_twoByTwo_of_disc_eq_zero {a b c d : ℝ}
    (hdisc : (a - d) ^ 2 + 4 * b * c = 0) (t : ℝ) :
    NormedSpace.exp (t • twoByTwo a b c d) =
      Real.exp (t * (a + d) / 2) •
        (1 + t • (twoByTwo a b c d - ((a + d) / 2) • 1)) := by
  set B : Matrix (Fin 2) (Fin 2) ℝ := twoByTwo a b c d - ((a + d) / 2) • 1
  have hB2 : B ^ 2 = 0 := by
    rw [traceless_twoByTwo_sq, hdisc, zero_div, zero_smul]
  have hpow : ∀ n : ℕ, 2 ≤ n → (t • B) ^ n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [smul_pow, _root_.pow_add B, hB2, Matrix.zero_mul, smul_zero]
  have hexpB : NormedSpace.exp (t • B) = 1 + t • B := by
    ext i j
    have hsum := Matrix.exp_series_hasSum_exp_apply (t • B) i j
    have hfin : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((t • B) ^ k) i j)
        (∑ k ∈ Finset.range 2, (k.factorial⁻¹ : ℚ) • ((t • B) ^ k) i j) := by
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [hpow k hk, Matrix.zero_apply, smul_zero]
    rw [hsum.unique hfin, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [exp_add_trace_split, hexpB]

/-- Unscaled `2 × 2` real matrix exponential formula in the zero-discriminant case
`(a - d) ^ 2 + 4 * b * c = 0`. -/
theorem exp_twoByTwo_of_disc_eq_zero {a b c d : ℝ}
    (hdisc : (a - d) ^ 2 + 4 * b * c = 0) :
    NormedSpace.exp (twoByTwo a b c d) =
      Real.exp ((a + d) / 2) • (1 + (twoByTwo a b c d - ((a + d) / 2) • 1)) := by
  simpa only [one_smul, one_mul] using exp_smul_twoByTwo_of_disc_eq_zero hdisc 1

/-- Scaled `2 × 2` real matrix exponential formula in the negative-discriminant (rotational) case
`(a - d) ^ 2 + 4 * b * c < 0`, valid for every `t : ℝ`. -/
theorem exp_smul_twoByTwo_of_disc_neg {a b c d : ℝ}
    (hdisc : (a - d) ^ 2 + 4 * b * c < 0) (t : ℝ) :
    let ω : ℝ := Real.sqrt (-((a - d) ^ 2 + 4 * b * c)) / 2
    NormedSpace.exp (t • twoByTwo a b c d) =
      Real.exp (t * (a + d) / 2) •
        (Real.cos (t * ω) • 1 +
          (Real.sin (t * ω) / ω) • (twoByTwo a b c d - ((a + d) / 2) • 1)) := by
  dsimp only
  set ω : ℝ := Real.sqrt (-((a - d) ^ 2 + 4 * b * c)) / 2
  set B : Matrix (Fin 2) (Fin 2) ℝ := twoByTwo a b c d - ((a + d) / 2) • 1
  have hneg_pos : 0 < -((a - d) ^ 2 + 4 * b * c) := neg_pos.mpr hdisc
  have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr hneg_pos) two_pos
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  have hω_sq : ω ^ 2 = -((a - d) ^ 2 + 4 * b * c) / 4 := by
    rw [div_pow, Real.sq_sqrt hneg_pos.le]
    norm_num
  have hB2 : B ^ 2 = (-(ω ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [traceless_twoByTwo_sq, hω_sq]
    congr 1
    ring
  have htB2 : (t • B) ^ 2 = (-(t * ω) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [smul_pow, hB2, smul_smul]
    congr 1
    ring
  have hpow_even (k : ℕ) :
      (t • B) ^ (2 * k) = ((-1 : ℝ) ^ k * (t * ω) ^ (2 * k)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [_root_.pow_mul, htB2, smul_pow, one_pow]
    congr 1
    rw [← neg_one_mul ((t * ω) ^ 2), mul_pow, ← pow_mul]
  have hpow_odd (k : ℕ) :
      (t • B) ^ (2 * k + 1) = ((-1 : ℝ) ^ k * (t * ω) ^ (2 * k + 1) / ω) • B := by
    rw [_root_.pow_succ, hpow_even k, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    congr 1
    rw [_root_.pow_succ]
    field_simp [hω_ne]
  have hexpB : NormedSpace.exp (t • B) =
      Real.cos (t * ω) • 1 + (Real.sin (t * ω) / ω) • B := by
    ext i j
    have hL := Matrix.exp_series_hasSum_exp_apply (t • B) i j
    have heven : HasSum
        (fun k : ℕ ↦ ((2 * k).factorial⁻¹ : ℚ) • ((t • B) ^ (2 * k)) i j)
        (Real.cos (t * ω) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
      have hcos := (Real.hasSum_cos (t * ω)).mul_right ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
      refine hcos.congr_fun fun k ↦ ?_
      rw [hpow_even k, Matrix.smul_apply, smul_eq_mul, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
      ring
    have hodd : HasSum
        (fun k : ℕ ↦ ((2 * k + 1).factorial⁻¹ : ℚ) • ((t • B) ^ (2 * k + 1)) i j)
        ((Real.sin (t * ω) / ω) * B i j) := by
      have hsin := ((Real.hasSum_sin (t * ω)).div_const ω).mul_right (B i j)
      refine hsin.congr_fun fun k ↦ ?_
      rw [hpow_odd k, Matrix.smul_apply, smul_eq_mul, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
      ring
    have hR := HasSum.even_add_odd
        (f := fun n : ℕ ↦ (n.factorial⁻¹ : ℚ) • ((t • B) ^ n) i j) heven hodd
    rw [hL.unique hR, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul]
  rw [exp_add_trace_split, hexpB]

/-- Unscaled `2 × 2` real matrix exponential formula in the negative-discriminant case
`(a - d) ^ 2 + 4 * b * c < 0`. -/
theorem exp_twoByTwo_of_disc_neg {a b c d : ℝ}
    (hdisc : (a - d) ^ 2 + 4 * b * c < 0) :
    let ω : ℝ := Real.sqrt (-((a - d) ^ 2 + 4 * b * c)) / 2
    NormedSpace.exp (twoByTwo a b c d) =
      Real.exp ((a + d) / 2) •
        (Real.cos ω • 1 + (Real.sin ω / ω) • (twoByTwo a b c d - ((a + d) / 2) • 1)) := by
  simpa only [one_smul, one_mul] using exp_smul_twoByTwo_of_disc_neg hdisc 1

end

end Trichotomy

/-! ### Source Erratum Counterexamples -/

section Errata

noncomputable section

/-- Counterexample for zero discriminant (identity matrix): `twoByTwo 1 0 0 1` satisfies
`0 < 1 ^ 2 + 0 ^ 2 + 0 ^ 2 + 1 ^ 2` and has discriminant `0`, so the formula
`(Real.sqrt ((a - d) ^ 2 + 4 * b * c))⁻¹ • paperExpTwoNumerator a b c d` fails. -/
theorem not_magic_formula_identity_finTwo :
    (0 : ℝ) < 1 ^ 2 + 0 ^ 2 + 0 ^ 2 + 1 ^ 2 ∧
      (1 - 1 : ℝ) ^ 2 + 4 * 0 * 0 = 0 ∧
      NormedSpace.exp (twoByTwo 1 0 0 1) ≠
        (Real.sqrt ((1 - 1) ^ 2 + 4 * 0 * 0))⁻¹ • paperExpTwoNumerator 1 0 0 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
  have hexp := exp_twoByTwo_of_disc_eq_zero (a := 1) (b := 0) (c := 0) (d := 1) (by norm_num)
  have hexp00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hexp
  simp only [twoByTwo_apply_zero_zero, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply_eq, smul_eq_mul] at hexp00
  have hzero : (Real.sqrt ((1 - 1 : ℝ) ^ 2 + 4 * 0 * 0))⁻¹ *
      paperExpTwoNumerator 1 0 0 1 0 0 = 0 := by
    norm_num
  rw [hexp00, Matrix.smul_apply, smul_eq_mul, hzero] at h00
  norm_num at h00

/-- Counterexample for zero discriminant (non-diagonalizable Jordan block): `twoByTwo 1 1 0 1`
satisfies `0 < 1 ^ 2 + 1 ^ 2 + 0 ^ 2 + 1 ^ 2` and has discriminant `0`, so the formula
`(Real.sqrt ((a - d) ^ 2 + 4 * b * c))⁻¹ • paperExpTwoNumerator a b c d` fails. -/
theorem not_magic_formula_jordan_finTwo :
    (0 : ℝ) < 1 ^ 2 + 1 ^ 2 + 0 ^ 2 + 1 ^ 2 ∧
      (1 - 1 : ℝ) ^ 2 + 4 * 1 * 0 = 0 ∧
      NormedSpace.exp (twoByTwo 1 1 0 1) ≠
        (Real.sqrt ((1 - 1) ^ 2 + 4 * 1 * 0))⁻¹ • paperExpTwoNumerator 1 1 0 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
  have hexp := exp_twoByTwo_of_disc_eq_zero (a := 1) (b := 1) (c := 0) (d := 1) (by norm_num)
  have hexp01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hexp
  simp only [twoByTwo_apply_zero_one, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul] at hexp01
  have hzero : (Real.sqrt ((1 - 1 : ℝ) ^ 2 + 4 * 1 * 0))⁻¹ *
      paperExpTwoNumerator 1 1 0 1 0 1 = 0 := by
    norm_num
  rw [hexp01, Matrix.smul_apply, smul_eq_mul, hzero] at h01
  norm_num at h01

/-- Exact `(0, 0)` entry of the rotation exponential `exp (twoByTwo 0 1 (-1) 0)`: `Real.cos 1`. -/
theorem exp_rotation_finTwo_apply_zero_zero :
    NormedSpace.exp (twoByTwo 0 1 (-1) 0) 0 0 = Real.cos 1 := by
  have hexp := exp_twoByTwo_of_disc_neg (a := 0) (b := 1) (c := -1) (d := 0) (by norm_num)
  have hω : Real.sqrt (-((0 - 0 : ℝ) ^ 2 + 4 * 1 * (-1))) / 2 = 1 := by
    have h4 : (-((0 - 0 : ℝ) ^ 2 + 4 * 1 * (-1))) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
    norm_num
  have hexp00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hexp
  simp only [hω] at hexp00
  simpa using hexp00

/-- Counterexample for negative discriminant (rotation generator): `twoByTwo 0 1 (-1) 0` satisfies
`0 < 0 ^ 2 + 1 ^ 2 + (-1) ^ 2 + 0 ^ 2` and has discriminant `-4 < 0`, so neither a real square
root `Δ` exists nor does the formula
`(Real.sqrt ((a - d) ^ 2 + 4 * b * c))⁻¹ • paperExpTwoNumerator a b c d` hold
(`(exp (twoByTwo 0 1 (-1) 0)) 0 0 = Real.cos 1 ≠ 0`). -/
theorem not_magic_formula_rotation_finTwo :
    (0 : ℝ) < 0 ^ 2 + 1 ^ 2 + (-1) ^ 2 + 0 ^ 2 ∧
      (0 - 0 : ℝ) ^ 2 + 4 * 1 * (-1) < 0 ∧
      (¬ ∃ Δ : ℝ, Δ ^ 2 = (0 - 0) ^ 2 + 4 * 1 * (-1)) ∧
      NormedSpace.exp (twoByTwo 0 1 (-1) 0) ≠
        (Real.sqrt ((0 - 0) ^ 2 + 4 * 1 * (-1)))⁻¹ • paperExpTwoNumerator 0 1 (-1) 0 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rintro ⟨Δ, hΔ⟩
    nlinarith [sq_nonneg Δ]
  · intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    have hsqrt0 : (Real.sqrt ((0 - 0 : ℝ) ^ 2 + 4 * 1 * (-1)))⁻¹ = 0 := by
      rw [Real.sqrt_eq_zero_of_nonpos (by norm_num)]
      norm_num
    rw [exp_rotation_finTwo_apply_zero_zero, Matrix.smul_apply, smul_eq_mul, hsqrt0,
      zero_mul] at h00
    have hcos_pos : 0 < Real.cos 1 := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · linarith [Real.pi_pos]
      · linarith [Real.pi_gt_three]
    exact hcos_pos.ne' h00

/-- Refutation of the unrestricted `2 × 2` exponential formula under only
`0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2`. -/
theorem not_forall_magic_formula_of_sq_sum_pos :
    ¬ ∀ a b c d : ℝ, 0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 →
      NormedSpace.exp (twoByTwo a b c d) =
        (Real.sqrt ((a - d) ^ 2 + 4 * b * c))⁻¹ • paperExpTwoNumerator a b c d := by
  intro h
  obtain ⟨hpos, _, hne⟩ := not_magic_formula_identity_finTwo
  exact hne (h 1 0 0 1 hpos)

end

end Errata

end Papers.arxiv_2304_00307
