module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stability analysis of
   an implicit and explicit numerical method for Volterra integro-differential equations with
   kernel K(x,y(t),t)", arXiv:2306.12600 (v2), https://arxiv.org/abs/2306.12600, DOI:
   https://doi.org/10.15388/LMR.2025.44494. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous Linear Volterra Test Equation (`Papers.arxiv_2306_12600.TestEquation`)

Formalization of the continuous linear Volterra integro-differential test equation from Section 3
of J. S. C. Prentice, "Stability analysis of an implicit and explicit numerical method for Volterra
integro-differential equations with kernel $K(x,y(t),t)$" (`arXiv:2306.12600` (v1)), under
standard Lean axioms:
$$y'(x) = \lambda (y(x) - 1) + \gamma \int_0^x y(t)\,dt, \qquad y(0) = 2.$$

## Main declarations

- `IsTestEquationSol`, `IsTestEquationSolOnNonneg`: continuous test equation predicates on `ℝ`
  and on `[0, ∞)`.
- `testDiscriminant`, `charRootMinus`, `charRootPlus`, `testSolReal`, `testSolComplex`, `testSol`:
  discriminant `λ² + 4γ`, characteristic roots `m₁, m₂`, real/oscillatory solution formulas, and
  unified exact solution `testSol`.
- `continuous_testSol`, `contDiff_testSol`, `hasDerivAt_testSol_zero`, `isTestEquationSol_testSol`,
  `isTestEquationSolOnNonneg_testSol`: regularity (`C^∞`) and verification that `testSol` solves
  the Volterra test equation everywhere and on `[0, ∞)`.

## Source correspondence

- Section 3: `IsTestEquationSol`, `IsTestEquationSolOnNonneg`,
  `testDiscriminant`, `charRootMinus`, `charRootPlus`, `testSolReal`, `testSolComplex`,
  `testSol`, `isTestEquationSol_testSol`, `isTestEquationSolOnNonneg_testSol`.

## Formalization Notes

- Section 3 states that when `λ > 0` and/or `γ > 0`, `y(x)` is an increasing function of `x` and
  `|y(x)| → ∞` with `x`. This fails both when `λ < 0` with `γ > 0` (initial decrease since
  `y'(0) = λ < 0`, witnessed by `(λ, γ) = (-3, 4)`) and when `λ > 0` with `λ² + 4γ < 0`
  (oscillations vanishing along an unbounded sequence, witnessed by `(λ, γ) = (2, -2)`). See
  `Papers.arxiv_2306_12600.TestEquationAsymptotics` (`strictMonoOn_testSol_iff`,
  `tendsto_abs_testSol_atTop_iff`, and `unbounded_testSol_of_discriminant_neg_of_lam_pos`).
- Section 3 states that `|y(x)| → 0` when `λ ≤ 0` and `γ ≤ 0`, acknowledging only `(λ, γ) = (0, 0)`
  (`y ≡ 2`). On the boundary rays `λ < 0, γ = 0` (`y(x) = e^{λx} + 1 → 1`) and `λ = 0, γ < 0`
  (`y(x) = 2 cos(√|γ| x)`), `|y(x)|` does not converge to `0`. See `tendsto_abs_testSol_zero_iff`
  in `Papers.arxiv_2306_12600.TestEquationAsymptotics`.
-/

public section

namespace Papers.arxiv_2306_12600

open Filter

/-! ### Test equation predicates and exact solution formulas -/

/-- A global continuous solution `y : ℝ → ℝ` to the linear Volterra integro-differential test
equation `y'(x) = λ * (y x - 1) + γ * ∫ t in 0..x, y t` with initial value `y 0 = 2`. -/
@[expose] def IsTestEquationSol (lam gam : ℝ) (y : ℝ → ℝ) : Prop :=
  y 0 = 2 ∧ Continuous y ∧
    ∀ x : ℝ, HasDerivAt y (lam * (y x - 1) + gam * ∫ t in (0 : ℝ)..x, y t) x

/-- A half-line solution `y : ℝ → ℝ` to the linear Volterra integro-differential test equation on
`[0, ∞)`, satisfying `y 0 = 2`, continuity on `[0, ∞)`, and the derivative identity for all
`x > 0`. -/
@[expose] def IsTestEquationSolOnNonneg (lam gam : ℝ) (y : ℝ → ℝ) : Prop :=
  y 0 = 2 ∧ ContinuousOn y (Set.Ici 0) ∧
    ∀ x > (0 : ℝ), HasDerivAt y (lam * (y x - 1) + gam * ∫ t in (0 : ℝ)..x, y t) x

/-- Unfolding lemma for `IsTestEquationSol`. -/
theorem isTestEquationSol_def {lam gam : ℝ} {y : ℝ → ℝ} :
    IsTestEquationSol lam gam y ↔
      y 0 = 2 ∧ Continuous y ∧
        ∀ x : ℝ, HasDerivAt y (lam * (y x - 1) + gam * ∫ t in (0 : ℝ)..x, y t) x :=
  Iff.rfl

/-- Unfolding lemma for `IsTestEquationSolOnNonneg`. -/
theorem isTestEquationSolOnNonneg_def {lam gam : ℝ} {y : ℝ → ℝ} :
    IsTestEquationSolOnNonneg lam gam y ↔
      y 0 = 2 ∧ ContinuousOn y (Set.Ici 0) ∧
        ∀ x > (0 : ℝ), HasDerivAt y (lam * (y x - 1) + gam * ∫ t in (0 : ℝ)..x, y t) x :=
  Iff.rfl

/-- Any global test-equation solution restricts to a solution on `[0, ∞)`. -/
theorem IsTestEquationSol.toOnNonneg {lam gam : ℝ} {y : ℝ → ℝ}
    (hy : IsTestEquationSol lam gam y) : IsTestEquationSolOnNonneg lam gam y :=
  ⟨hy.1, hy.2.1.continuousOn, fun x _ => hy.2.2 x⟩

/-- Initial value at `0` of a global test-equation solution. -/
theorem IsTestEquationSol.eval_zero {lam gam : ℝ} {y : ℝ → ℝ}
    (hy : IsTestEquationSol lam gam y) : y 0 = 2 :=
  hy.1

/-- Initial value at `0` of a half-line test-equation solution. -/
theorem IsTestEquationSolOnNonneg.eval_zero {lam gam : ℝ} {y : ℝ → ℝ}
    (hy : IsTestEquationSolOnNonneg lam gam y) : y 0 = 2 :=
  hy.1

/-- Any global solution of the test equation has derivative `λ` at `0`. -/
theorem IsTestEquationSol.hasDerivAt_zero {lam gam : ℝ} {y : ℝ → ℝ}
    (hy : IsTestEquationSol lam gam y) : HasDerivAt y lam 0 := by
  have h0 := hy.2.2 0
  rwa [hy.1, intervalIntegral.integral_same, mul_zero, add_zero,
    show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at h0

/-- The derivative of a global test-equation solution at `0` equals `λ`. -/
theorem IsTestEquationSol.deriv_zero {lam gam : ℝ} {y : ℝ → ℝ}
    (hy : IsTestEquationSol lam gam y) : deriv y 0 = lam :=
  hy.hasDerivAt_zero.deriv

/-- Explicit formula for the first derivative of a global test-equation solution. -/
theorem IsTestEquationSol.deriv_eq {lam gam : ℝ} {y : ℝ → ℝ}
    (hy : IsTestEquationSol lam gam y) (x : ℝ) :
    deriv y x = lam * (y x - 1) + gam * ∫ t in (0 : ℝ)..x, y t :=
  (hy.2.2 x).deriv

/-- Any global test-equation solution satisfies the second-order linear ODE
`y''(x) = λ * y'(x) + γ * y(x)` everywhere on `ℝ`. -/
theorem IsTestEquationSol.hasDerivAt_deriv {lam gam : ℝ} {y : ℝ → ℝ}
    (hy : IsTestEquationSol lam gam y) (x : ℝ) :
    HasDerivAt (deriv y) (lam * deriv y x + gam * y x) x := by
  have hy_deriv : HasDerivAt y (deriv y x) x := by
    rw [hy.deriv_eq]
    exact hy.2.2 x
  have hint_deriv : HasDerivAt (fun z => ∫ t in (0 : ℝ)..z, y t) (y x) x :=
    intervalIntegral.integral_hasDerivAt_right (hy.2.1.intervalIntegrable _ _)
      (hy.2.1.stronglyMeasurableAtFilter _ _) hy.2.1.continuousAt
  have h1 : HasDerivAt (fun z => lam * (y z - 1)) (lam * deriv y x) x :=
    (hy_deriv.sub_const 1).const_mul lam
  have h2 : HasDerivAt (fun z => gam * ∫ t in (0 : ℝ)..z, y t) (gam * y x) x :=
    hint_deriv.const_mul gam
  exact (h1.fun_add h2).congr_of_eventuallyEq (Eventually.of_forall hy.deriv_eq)

/-- Explicit second-order ODE identity `y''(x) = λ * y'(x) + γ * y(x)` for global solutions. -/
theorem IsTestEquationSol.second_deriv_eq {lam gam : ℝ} {y : ℝ → ℝ}
    (hy : IsTestEquationSol lam gam y) (x : ℝ) :
    deriv (deriv y) x = lam * deriv y x + gam * y x :=
  (hy.hasDerivAt_deriv x).deriv

/-- Characteristic discriminant `λ² + 4γ` of the continuous test equation. -/
@[expose] def testDiscriminant (lam gam : ℝ) : ℝ :=
  lam ^ 2 + 4 * gam

/-- Smaller characteristic root `m₁ = (λ - √(λ² + 4γ)) / 2` in the real-root regime. -/
@[expose] noncomputable def charRootMinus (lam gam : ℝ) : ℝ :=
  (lam - Real.sqrt (testDiscriminant lam gam)) / 2

/-- Larger characteristic root `m₂ = (λ + √(λ² + 4γ)) / 2` in the real-root regime. -/
@[expose] noncomputable def charRootPlus (lam gam : ℝ) : ℝ :=
  (lam + Real.sqrt (testDiscriminant lam gam)) / 2

/-- Real-root branch `e^{m₁ x} + e^{m₂ x}` of the test equation solution. -/
@[expose] noncomputable def testSolReal (lam gam x : ℝ) : ℝ :=
  Real.exp (charRootMinus lam gam * x) + Real.exp (charRootPlus lam gam * x)

/-- Complex-root (oscillatory) branch `2 e^{λ x / 2} cos(√|λ² + 4γ| x / 2)` of the test equation
solution. -/
@[expose] noncomputable def testSolComplex (lam gam x : ℝ) : ℝ :=
  2 * Real.exp (lam * x / 2) * Real.cos (Real.sqrt |testDiscriminant lam gam| / 2 * x)

/-- Exact solution of the continuous linear test equation across all `(λ, γ) ∈ ℝ × ℝ`. -/
@[expose] noncomputable def testSol (lam gam x : ℝ) : ℝ :=
  if 0 ≤ testDiscriminant lam gam then testSolReal lam gam x else testSolComplex lam gam x

/-- Unfolding lemma for `testDiscriminant`. -/
theorem testDiscriminant_def (lam gam : ℝ) : testDiscriminant lam gam = lam ^ 2 + 4 * gam :=
  rfl

/-- Unfolding lemma for `charRootMinus`. -/
theorem charRootMinus_def (lam gam : ℝ) :
    charRootMinus lam gam = (lam - Real.sqrt (testDiscriminant lam gam)) / 2 :=
  rfl

/-- Unfolding lemma for `charRootPlus`. -/
theorem charRootPlus_def (lam gam : ℝ) :
    charRootPlus lam gam = (lam + Real.sqrt (testDiscriminant lam gam)) / 2 :=
  rfl

/-- Unfolding lemma for `testSolReal`. -/
theorem testSolReal_def (lam gam x : ℝ) :
    testSolReal lam gam x =
      Real.exp (charRootMinus lam gam * x) + Real.exp (charRootPlus lam gam * x) :=
  rfl

/-- Unfolding lemma for `testSolComplex`. -/
theorem testSolComplex_def (lam gam x : ℝ) :
    testSolComplex lam gam x =
      2 * Real.exp (lam * x / 2) * Real.cos (Real.sqrt |testDiscriminant lam gam| / 2 * x) :=
  rfl

/-- Unfolding lemma for `testSol`. -/
theorem testSol_def (lam gam x : ℝ) :
    testSol lam gam x =
      if 0 ≤ testDiscriminant lam gam then testSolReal lam gam x else testSolComplex lam gam x :=
  rfl

/-- Specialization of `testSol` when `0 ≤ λ² + 4γ`. -/
theorem testSol_eq_testSolReal_of_nonneg {lam gam : ℝ} (hΔ : 0 ≤ testDiscriminant lam gam)
    (x : ℝ) : testSol lam gam x = testSolReal lam gam x := by
  rw [testSol_def, ite_eq_left_iff]
  exact fun h => absurd hΔ h

/-- Specialization of `testSol` when `λ² + 4γ < 0`. -/
theorem testSol_eq_testSolComplex_of_neg {lam gam : ℝ} (hΔ : testDiscriminant lam gam < 0)
    (x : ℝ) : testSol lam gam x = testSolComplex lam gam x := by
  rw [testSol_def, ite_eq_right_iff]
  exact fun h => absurd h (not_le_of_gt hΔ)

@[simp] theorem testSolReal_zero (lam gam : ℝ) : testSolReal lam gam 0 = 2 := by
  simp [testSolReal]
  norm_num

@[simp] theorem testSolComplex_zero (lam gam : ℝ) : testSolComplex lam gam 0 = 2 := by
  simp [testSolComplex]

@[simp] theorem testSol_zero (lam gam : ℝ) : testSol lam gam 0 = 2 := by
  rw [testSol_def]
  split_ifs <;> simp

/-- When the discriminant vanishes, the real and oscillatory branches coincide and equal
`2 e^{λ x / 2}`. -/
theorem testSolReal_eq_testSolComplex_of_discriminant_eq_zero {lam gam : ℝ}
    (hΔ : testDiscriminant lam gam = 0) (x : ℝ) :
    testSolReal lam gam x = testSolComplex lam gam x := by
  rw [testSolReal, testSolComplex, charRootMinus, charRootPlus, hΔ]
  simp [abs_zero, Real.sqrt_zero, mul_div_right_comm, two_mul]

/-- Repeated-root formula `testSol λ γ x = 2 e^{λ x / 2}` when `λ² + 4γ = 0`. -/
theorem testSol_of_discriminant_eq_zero {lam gam : ℝ} (hΔ : testDiscriminant lam gam = 0)
    (x : ℝ) : testSol lam gam x = 2 * Real.exp (lam * x / 2) := by
  rw [testSol_eq_testSolReal_of_nonneg (le_of_eq hΔ.symm),
    testSolReal_eq_testSolComplex_of_discriminant_eq_zero hΔ, testSolComplex, hΔ]
  simp

/-! ### Characteristic root algebra and ODE/Volterra verification -/

/-- Sum of the two characteristic roots equals `λ`. -/
theorem charRootMinus_add_charRootPlus (lam gam : ℝ) :
    charRootMinus lam gam + charRootPlus lam gam = lam := by
  rw [charRootMinus, charRootPlus]
  ring

/-- Ordering `m₁ ≤ m₂` between the characteristic roots. -/
theorem charRootMinus_le_charRootPlus (lam gam : ℝ) :
    charRootMinus lam gam ≤ charRootPlus lam gam := by
  rw [charRootMinus, charRootPlus]
  have hsqrt : 0 ≤ Real.sqrt (testDiscriminant lam gam) := Real.sqrt_nonneg _
  linarith

/-- Characteristic quadratic identity `m₁² = λ m₁ + γ` when `0 ≤ λ² + 4γ`. -/
theorem charRootMinus_sq_eq {lam gam : ℝ} (hΔ : 0 ≤ testDiscriminant lam gam) :
    charRootMinus lam gam ^ 2 = lam * charRootMinus lam gam + gam := by
  rw [charRootMinus]
  have hsq : Real.sqrt (testDiscriminant lam gam) ^ 2 = lam ^ 2 + 4 * gam := by
    rw [Real.sq_sqrt hΔ, testDiscriminant]
  calc
    ((lam - Real.sqrt (testDiscriminant lam gam)) / 2) ^ 2
        = (lam ^ 2 - 2 * lam * Real.sqrt (testDiscriminant lam gam) +
            Real.sqrt (testDiscriminant lam gam) ^ 2) / 4 := by ring
    _ = lam * ((lam - Real.sqrt (testDiscriminant lam gam)) / 2) + gam := by rw [hsq]; ring

/-- Characteristic quadratic identity `m₂² = λ m₂ + γ` when `0 ≤ λ² + 4γ`. -/
theorem charRootPlus_sq_eq {lam gam : ℝ} (hΔ : 0 ≤ testDiscriminant lam gam) :
    charRootPlus lam gam ^ 2 = lam * charRootPlus lam gam + gam := by
  rw [charRootPlus]
  have hsq : Real.sqrt (testDiscriminant lam gam) ^ 2 = lam ^ 2 + 4 * gam := by
    rw [Real.sq_sqrt hΔ, testDiscriminant]
  calc
    ((lam + Real.sqrt (testDiscriminant lam gam)) / 2) ^ 2
        = (lam ^ 2 + 2 * lam * Real.sqrt (testDiscriminant lam gam) +
            Real.sqrt (testDiscriminant lam gam) ^ 2) / 4 := by ring
    _ = lam * ((lam + Real.sqrt (testDiscriminant lam gam)) / 2) + gam := by rw [hsq]; ring

/-- Vieta product identity `m₁ * m₂ = -γ` when `0 ≤ λ² + 4γ`. -/
theorem charRootMinus_mul_charRootPlus {lam gam : ℝ} (hΔ : 0 ≤ testDiscriminant lam gam) :
    charRootMinus lam gam * charRootPlus lam gam = -gam := by
  rw [charRootMinus, charRootPlus]
  have hsq : Real.sqrt (testDiscriminant lam gam) ^ 2 = lam ^ 2 + 4 * gam := by
    rw [Real.sq_sqrt hΔ, testDiscriminant]
  calc
    (lam - Real.sqrt (testDiscriminant lam gam)) / 2 *
        ((lam + Real.sqrt (testDiscriminant lam gam)) / 2)
        = (lam ^ 2 - Real.sqrt (testDiscriminant lam gam) ^ 2) / 4 := by ring
    _ = -gam := by rw [hsq]; ring

/-- Positive `γ` forces a strictly positive discriminant `λ² + 4γ > 0`, ruling out complex
roots. -/
theorem testDiscriminant_pos_of_gam_pos {lam gam : ℝ} (hgam : 0 < gam) :
    0 < testDiscriminant lam gam := by
  rw [testDiscriminant]
  linarith [sq_nonneg lam]

/-- Whenever `λ > 0` (with real discriminant) or `γ > 0`, the larger root `m₂` is positive. -/
theorem charRootPlus_pos_of_nonneg_of_pos {lam gam : ℝ}
    (hpos : (0 < lam ∧ 0 ≤ testDiscriminant lam gam) ∨ 0 < gam) : 0 < charRootPlus lam gam := by
  rw [charRootPlus]
  rcases hpos with ⟨hlam, _⟩ | hgam
  · linarith [Real.sqrt_nonneg (testDiscriminant lam gam)]
  · have hlt : lam ^ 2 < testDiscriminant lam gam := by rw [testDiscriminant]; linarith
    have hsqrt_gt : |lam| < Real.sqrt (testDiscriminant lam gam) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg lam) hlt
    linarith [neg_le_abs lam]

/-- If `γ > 0`, then `m₂ > 0`. -/
theorem charRootPlus_pos_of_gam_pos {lam gam : ℝ} (hgam : 0 < gam) :
    0 < charRootPlus lam gam :=
  charRootPlus_pos_of_nonneg_of_pos (Or.inr hgam)

/-- If `γ > 0`, then `m₁ < 0`. -/
theorem charRootMinus_neg_of_gam_pos {lam gam : ℝ} (hgam : 0 < gam) :
    charRootMinus lam gam < 0 := by
  rw [charRootMinus]
  have hlt : lam ^ 2 < testDiscriminant lam gam := by rw [testDiscriminant]; linarith
  have hsqrt_gt : |lam| < Real.sqrt (testDiscriminant lam gam) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg lam) hlt
  linarith [le_abs_self lam]

/-- If `λ ≤ 0` and `γ ≤ 0`, then `m₂ ≤ 0`. -/
theorem charRootPlus_nonpos_of_nonpos_of_nonpos {lam gam : ℝ} (hlam : lam ≤ 0) (hgam : gam ≤ 0) :
    charRootPlus lam gam ≤ 0 := by
  rw [charRootPlus]
  have hΔle : testDiscriminant lam gam ≤ lam ^ 2 := by rw [testDiscriminant]; linarith
  have hsqrt_le : Real.sqrt (testDiscriminant lam gam) ≤ |lam| :=
    (Real.sqrt_le_sqrt hΔle).trans_eq (Real.sqrt_sq_eq_abs lam)
  rw [abs_of_nonpos hlam] at hsqrt_le
  linarith

/-- If `λ < 0` and `γ < 0`, then `m₂ < 0`. -/
theorem charRootPlus_neg_of_neg_of_neg {lam gam : ℝ} (hlam : lam < 0) (hgam : gam < 0) :
    charRootPlus lam gam < 0 := by
  rw [charRootPlus]
  have hsqrt_lt : Real.sqrt (testDiscriminant lam gam) < |lam| := by
    by_cases h0 : 0 ≤ testDiscriminant lam gam
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt h0 (by rw [testDiscriminant]; linarith)
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h0)]
      exact abs_pos.mpr hlam.ne
  rw [abs_of_neg hlam] at hsqrt_lt
  linarith

/-- If `λ < 0`, then `m₁ < 0`. -/
theorem charRootMinus_neg_of_lam_neg {lam gam : ℝ} (hlam : lam < 0) :
    charRootMinus lam gam < 0 := by
  rw [charRootMinus]
  linarith [Real.sqrt_nonneg (testDiscriminant lam gam)]

/-- Continuity of the real-root solution branch. -/
theorem continuous_testSolReal (lam gam : ℝ) : Continuous (testSolReal lam gam) := by
  unfold testSolReal
  fun_prop

/-- Continuity of the complex-root solution branch. -/
theorem continuous_testSolComplex (lam gam : ℝ) : Continuous (testSolComplex lam gam) := by
  unfold testSolComplex
  fun_prop

/-- Continuity of `testSol lam gam` on `ℝ`. -/
theorem continuous_testSol (lam gam : ℝ) : Continuous (testSol lam gam) := by
  unfold testSol
  split_ifs
  · exact continuous_testSolReal lam gam
  · exact continuous_testSolComplex lam gam

/-- Smoothness (`C^∞`) of `testSol lam gam` on `ℝ`. -/
theorem contDiff_testSol (lam gam : ℝ) : ContDiff ℝ ⊤ (testSol lam gam) := by
  unfold testSol
  split_ifs
  · unfold testSolReal
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  · unfold testSolComplex
    exact (contDiff_const.mul
        (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).div_const 2))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- First derivative formula for the real-root solution branch `testSolReal`. -/
theorem hasDerivAt_testSolReal (lam gam x : ℝ) :
    HasDerivAt (testSolReal lam gam)
      (charRootMinus lam gam * Real.exp (charRootMinus lam gam * x) +
        charRootPlus lam gam * Real.exp (charRootPlus lam gam * x)) x := by
  have h1 : HasDerivAt (fun z => Real.exp (charRootMinus lam gam * z))
      (charRootMinus lam gam * Real.exp (charRootMinus lam gam * x)) x := by
    have hm : HasDerivAt (fun z => charRootMinus lam gam * z) (charRootMinus lam gam) x := by
      simpa using (hasDerivAt_id x).const_mul (charRootMinus lam gam)
    simpa [mul_comm] using hm.exp
  have h2 : HasDerivAt (fun z => Real.exp (charRootPlus lam gam * z))
      (charRootPlus lam gam * Real.exp (charRootPlus lam gam * x)) x := by
    have hm : HasDerivAt (fun z => charRootPlus lam gam * z) (charRootPlus lam gam) x := by
      simpa using (hasDerivAt_id x).const_mul (charRootPlus lam gam)
    simpa [mul_comm] using hm.exp
  exact h1.fun_add h2

private theorem hasDerivAt_testSolComplex (lam gam x : ℝ) :
    HasDerivAt (testSolComplex lam gam)
      (Real.exp (lam * x / 2) *
        (lam * Real.cos (Real.sqrt |testDiscriminant lam gam| / 2 * x) -
          Real.sqrt |testDiscriminant lam gam| *
            Real.sin (Real.sqrt |testDiscriminant lam gam| / 2 * x))) x := by
  set ω : ℝ := Real.sqrt |testDiscriminant lam gam| / 2
  have hexp : HasDerivAt (fun z => 2 * Real.exp (lam * z / 2))
      (2 * (Real.exp (lam * x / 2) * (lam / 2))) x := by
    have hlin : HasDerivAt (fun z => lam * z / 2) (lam / 2) x := by
      simpa using ((hasDerivAt_id x).const_mul lam).div_const 2
    exact hlin.exp.const_mul 2
  have hcos : HasDerivAt (fun z => Real.cos (ω * z)) (-Real.sin (ω * x) * ω) x := by
    have hlin : HasDerivAt (fun z => ω * z) ω x := by
      simpa using (hasDerivAt_id x).const_mul ω
    exact hlin.cos
  refine (hexp.mul hcos).congr_deriv ?_
  dsimp [ω]
  ring

/-- Derivative of `testSol lam gam` at `0` equals `λ` unconditionally. -/
theorem hasDerivAt_testSol_zero (lam gam : ℝ) : HasDerivAt (testSol lam gam) lam 0 := by
  unfold testSol
  split_ifs
  · simpa [mul_zero, Real.exp_zero, mul_one, charRootMinus_add_charRootPlus] using
      hasDerivAt_testSolReal lam gam 0
  · simpa [mul_zero, zero_div, Real.exp_zero, Real.cos_zero, Real.sin_zero] using
      hasDerivAt_testSolComplex lam gam 0

/-- Verification that `testSolReal` solves the Volterra test equation when `0 ≤ λ² + 4γ`. -/
theorem isTestEquationSol_testSolReal {lam gam : ℝ} (hΔ : 0 ≤ testDiscriminant lam gam) :
    IsTestEquationSol lam gam (testSolReal lam gam) := by
  refine ⟨testSolReal_zero lam gam, continuous_testSolReal lam gam, fun x => ?_⟩
  set y := testSolReal lam gam
  set m₁ := charRootMinus lam gam
  set m₂ := charRootPlus lam gam
  set y' : ℝ → ℝ := fun z => m₁ * Real.exp (m₁ * z) + m₂ * Real.exp (m₂ * z)
  set y'' : ℝ → ℝ := fun z => m₁ ^ 2 * Real.exp (m₁ * z) + m₂ ^ 2 * Real.exp (m₂ * z)
  set res : ℝ → ℝ := fun z => y' z - lam * (y z - 1) - gam * ∫ t in (0 : ℝ)..z, y t
  have hy_deriv : ∀ z, HasDerivAt y (y' z) z := hasDerivAt_testSolReal lam gam
  have hy'_deriv : ∀ z, HasDerivAt y' (y'' z) z := fun z => by
    have h1 : HasDerivAt (fun t => m₁ * Real.exp (m₁ * t)) (m₁ ^ 2 * Real.exp (m₁ * z)) z := by
      have hm : HasDerivAt (fun t => m₁ * t) m₁ z := by simpa using (hasDerivAt_id z).const_mul m₁
      exact (hm.exp.const_mul m₁).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => m₂ * Real.exp (m₂ * t)) (m₂ ^ 2 * Real.exp (m₂ * z)) z := by
      have hm : HasDerivAt (fun t => m₂ * t) m₂ z := by simpa using (hasDerivAt_id z).const_mul m₂
      exact (hm.exp.const_mul m₂).congr_deriv (by ring)
    exact h1.fun_add h2
  have hres_deriv : ∀ z, HasDerivAt res 0 z := fun z => by
    have hint : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, y s) (y z) z :=
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_testSolReal lam gam).intervalIntegrable _ _)
        ((continuous_testSolReal lam gam).stronglyMeasurableAtFilter _ _)
        (continuous_testSolReal lam gam).continuousAt
    refine (((hy'_deriv z).fun_sub (((hy_deriv z).sub_const 1).const_mul lam)).fun_sub
      (hint.const_mul gam)).congr_deriv ?_
    have hm1 : m₁ ^ 2 = lam * m₁ + gam := charRootMinus_sq_eq hΔ
    have hm2 : m₂ ^ 2 = lam * m₂ + gam := charRootPlus_sq_eq hΔ
    dsimp [y, y', y'', testSolReal]
    rw [hm1, hm2]
    ring
  have hres_const := is_const_of_deriv_eq_zero (fun z => (hres_deriv z).differentiableAt)
    (fun z => (hres_deriv z).deriv) x 0
  have hres0 : res 0 = 0 := by
    dsimp [res, y, y', testSolReal]
    simp only [mul_zero, Real.exp_zero, mul_one, add_sub_cancel_right,
      intervalIntegral.integral_same, sub_zero]
    rw [charRootMinus_add_charRootPlus]
    ring
  have hres_eq : y' x = lam * (y x - 1) + gam * ∫ t in (0 : ℝ)..x, y t := by
    have hx0 : res x = 0 := hres_const.trans hres0
    dsimp [res] at hx0
    linarith
  rw [← hres_eq]
  exact hy_deriv x

/-- Verification that `testSolComplex` solves the Volterra test equation when `λ² + 4γ < 0`. -/
theorem isTestEquationSol_testSolComplex {lam gam : ℝ} (hΔ : testDiscriminant lam gam < 0) :
    IsTestEquationSol lam gam (testSolComplex lam gam) := by
  refine ⟨testSolComplex_zero lam gam, continuous_testSolComplex lam gam, fun x => ?_⟩
  set y := testSolComplex lam gam
  set s : ℝ := Real.sqrt |testDiscriminant lam gam|
  set ω : ℝ := s / 2
  set y' : ℝ → ℝ := fun z =>
    Real.exp (lam * z / 2) * (lam * Real.cos (ω * z) - s * Real.sin (ω * z))
  set y'' : ℝ → ℝ := fun z =>
    Real.exp (lam * z / 2) *
      (((lam ^ 2 / 2 - s ^ 2 / 2) * Real.cos (ω * z)) - lam * s * Real.sin (ω * z))
  have hs_sq : s ^ 2 = -(lam ^ 2 + 4 * gam) := by
    rw [show s ^ 2 = Real.sqrt |testDiscriminant lam gam| ^ 2 from rfl,
      Real.sq_sqrt (abs_nonneg _), abs_of_neg hΔ, testDiscriminant]
  have hy_deriv : ∀ z, HasDerivAt y (y' z) z := hasDerivAt_testSolComplex lam gam
  have hy'_deriv : ∀ z, HasDerivAt y' (y'' z) z := fun z => by
    have hexp : HasDerivAt (fun t => Real.exp (lam * t / 2))
        (Real.exp (lam * z / 2) * (lam / 2)) z := by
      have hlin : HasDerivAt (fun t => lam * t / 2) (lam / 2) z := by
        simpa using ((hasDerivAt_id z).const_mul lam).div_const 2
      exact hlin.exp
    have hlinω : HasDerivAt (fun t => ω * t) ω z := by
      simpa using (hasDerivAt_id z).const_mul ω
    have htrig : HasDerivAt (fun t => lam * Real.cos (ω * t) - s * Real.sin (ω * t))
        (lam * (-Real.sin (ω * z) * ω) - s * (Real.cos (ω * z) * ω)) z :=
      (hlinω.cos.const_mul lam).fun_sub (hlinω.sin.const_mul s)
    refine (hexp.mul htrig).congr_deriv ?_
    dsimp [y'', ω]
    ring
  set res : ℝ → ℝ := fun z => y' z - lam * (y z - 1) - gam * ∫ t in (0 : ℝ)..z, y t
  have hres_deriv : ∀ z, HasDerivAt res 0 z := fun z => by
    have hint : HasDerivAt (fun t => ∫ t' in (0 : ℝ)..t, y t') (y z) z :=
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_testSolComplex lam gam).intervalIntegrable _ _)
        ((continuous_testSolComplex lam gam).stronglyMeasurableAtFilter _ _)
        (continuous_testSolComplex lam gam).continuousAt
    refine (((hy'_deriv z).fun_sub (((hy_deriv z).sub_const 1).const_mul lam)).fun_sub
      (hint.const_mul gam)).congr_deriv ?_
    dsimp [y, y', y'', testSolComplex]
    have hcalc : (lam ^ 2 / 2 - s ^ 2 / 2) - lam ^ 2 - 2 * gam = 0 := by rw [hs_sq]; ring
    calc
      Real.exp (lam * z / 2) * ((lam ^ 2 / 2 - s ^ 2 / 2) * Real.cos (ω * z) -
          lam * s * Real.sin (ω * z)) -
        lam * (Real.exp (lam * z / 2) * (lam * Real.cos (ω * z) - s * Real.sin (ω * z))) -
        gam * (2 * Real.exp (lam * z / 2) * Real.cos (ω * z))
          = Real.exp (lam * z / 2) *
              ((lam ^ 2 / 2 - s ^ 2 / 2 - lam ^ 2 - 2 * gam) * Real.cos (ω * z)) := by
            dsimp [ω]; ring
      _ = 0 := by rw [hcalc]; ring
  have hres_const := is_const_of_deriv_eq_zero (fun z => (hres_deriv z).differentiableAt)
    (fun z => (hres_deriv z).deriv) x 0
  have hres0 : res 0 = 0 := by
    dsimp [res, y, y', testSolComplex]
    simp
    ring
  have hres_eq : y' x = lam * (y x - 1) + gam * ∫ t in (0 : ℝ)..x, y t := by
    have hx0 : res x = 0 := hres_const.trans hres0
    dsimp [res] at hx0
    linarith
  rw [← hres_eq]
  exact hy_deriv x

/-- `testSol lam gam` solves the continuous linear Volterra test equation for all `λ, γ : ℝ`. -/
theorem isTestEquationSol_testSol (lam gam : ℝ) : IsTestEquationSol lam gam (testSol lam gam) := by
  by_cases hΔ : 0 ≤ testDiscriminant lam gam
  · rw [show testSol lam gam = testSolReal lam gam from
      funext (testSol_eq_testSolReal_of_nonneg hΔ)]
    exact isTestEquationSol_testSolReal hΔ
  · have hΔneg := lt_of_not_ge hΔ
    rw [show testSol lam gam = testSolComplex lam gam from
      funext (testSol_eq_testSolComplex_of_neg hΔneg)]
    exact isTestEquationSol_testSolComplex hΔneg

/-- `testSol lam gam` solves the half-line test equation on `[0, ∞)` for all `λ, γ : ℝ`. -/
theorem isTestEquationSolOnNonneg_testSol (lam gam : ℝ) :
    IsTestEquationSolOnNonneg lam gam (testSol lam gam) :=
  (isTestEquationSol_testSol lam gam).toOnNonneg

end Papers.arxiv_2306_12600
