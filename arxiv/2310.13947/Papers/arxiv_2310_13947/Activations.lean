module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi'an Li, Jinran Wu, Yujia Huang, Zhe Ding,
   Xin Tai, Liang Liu, You-Gan Wang, "Augmented physics informed extreme learning machine to
   solve the biharmonic equations via Fourier expansions", arXiv:2310.13947,
   https://arxiv.org/abs/2310.13947. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_13947/README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Activation Functions, Smoothness, Lipschitz Continuity, and ELM Interpolation

This module formalizes the activation function calculus, Lipschitz remark analysis, and
single-hidden-layer feedforward network (SLFN) exact $N$-sample interpolation results from
`FELM2Biharmonic.tex` (§2 and §3.2).

## Main declarations

In `Papers.arxiv_2310_13947`:

- **Lipschitz calculus and counterexamples**: `lipschitz_of_abs_deriv_le`,
  `lipschitz_of_abs_deriv_lt_one`, `strict_lipschitz_of_abs_deriv_lt_one`,
  `lipschitz_remark_deriv_diagonal_counterexample`, `not_lipschitz_remark_second_ineq`,
  `lipschitz_remark_deriv_distinct_counterexample`, `not_lipschitz_remark_second_ineq_distinct`.
- **Sigmoid activation**: `contDiff_sigmoid`, `iteratedDeriv_one_sigmoid`,
  `iteratedDeriv_two_sigmoid`, `iteratedDeriv_three_sigmoid`, `iteratedDeriv_four_sigmoid`,
  `abs_sigmoid_lt_one`, `abs_deriv_sigmoid_le`, `lipschitz_sigmoid_quarter`, `lipschitz_sigmoid`,
  `strict_lipschitz_sigmoid`, `abs_deriv_sigmoid_sub_lt`.
- **Gaussian activation**: `gaussianAct`, `contDiff_gaussianAct`, `iteratedDeriv_one_gaussianAct`,
  `iteratedDeriv_two_gaussianAct`, `iteratedDeriv_three_gaussianAct`,
  `iteratedDeriv_four_gaussianAct`, `gaussianAct_zero`, `gaussianAct_fails_strict_value_bound`,
  `abs_deriv_gaussianAct_lt_one`, `lipschitz_gaussianAct`, `strict_lipschitz_gaussianAct`.
- **Hyperbolic tangent activation**: `contDiff_tanh`, `iteratedDeriv_one_tanh`,
  `iteratedDeriv_two_tanh`, `iteratedDeriv_three_tanh`, `iteratedDeriv_four_tanh`,
  `deriv_tanh_zero`, `tanh_fails_strict_deriv_bound`, `lipschitz_tanh`, `strict_lipschitz_tanh`.
- **Sine activation**: `contDiff_sin`, `iteratedDeriv_one_sin`, `iteratedDeriv_two_sin`,
  `iteratedDeriv_three_sin`, `iteratedDeriv_four_sin`, `abs_sin_le_one`, `lipschitz_sin`.
- **SLFN evaluation and exact $N$-sample interpolation**: `slfnEval`, `slfnDesignMatrix`,
  `exists_not_slfn_interpolation_const`, `not_exact_interpolation_const`,
  `exists_not_slfn_interpolation_id`, `not_exact_interpolation_id`,
  `exists_sin_exact_interpolation`, `exists_sin_exact_interpolation_points`.

## Source correspondence

From `FELM2Biharmonic.tex`:

- §2 (`\label{form2elm}` and the SLFN exact-interpolation discussion): `slfnEval`,
  `slfnDesignMatrix`, `exists_not_slfn_interpolation_const`, `not_exact_interpolation_const`,
  `exists_not_slfn_interpolation_id`, `not_exact_interpolation_id`,
  `exists_sin_exact_interpolation`, `exists_sin_exact_interpolation_points`.
- §3.2 (Lipschitz continuity remark): valid implication `lipschitz_of_abs_deriv_lt_one` and
  `strict_lipschitz_of_abs_deriv_lt_one`; counterexamples to the derivative inequality and the
  strict-bound claims for Gaussian and hyperbolic tangent.
- §3.2 (`\label{multi_deri2sigmoid}`,
  and the sine activation in FPIELM): smoothness, exact derivatives through order 4, bounds, and
  Lipschitz properties for `Real.sigmoid`, `gaussianAct`, `Real.tanh`, and `Real.sin`.

## Formalization Notes

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Compiled-source discrepancies documented with formal counterexamples:

1. In §3.2 (Lipschitz continuity remark), the inequality `|\sigma'(x) - \sigma'(y)| < |x - y|`
   fails on the diagonal `x = y` for every function (`0 < 0` is false), and even for distinct
   inputs `x \ne y` it fails for `C^\infty` functions satisfying `|\sigma(x)| < 1` and
   `|\sigma'(x)| < 1`, such as `\sigma(x) = \frac{1}{4}\cos(3x)` at `x = \pi / 6`, `y = 0`.
2. In §3.2, the text states that Gaussian and hyperbolic tangent satisfy both strict bounds
   `|\sigma(x)| < 1` and `|\sigma'(x)| < 1`, whereas `gaussianAct 0 = 1` and
   `deriv Real.tanh 0 = 1` (each still satisfies the non-strict `1`-Lipschitz bound, and even
   strict contraction on distinct pairs).
3. In §2, the claim that *any* infinitely differentiable activation enables an $N$-node SLFN to
   interpolate $N$ distinct samples fails for constant `C^\infty` activations (`\sigma = 1`, at
   `N = 2`) and for non-constant `C^\infty` polynomials (`\sigma = \mathrm{id}`, at `N = 3`).
   By contrast, the Fourier sine activation (`Real.sin`) used in FPIELM achieves exact
   $N$-sample interpolation for every `d` and `N`.
-/

@[expose] public section

namespace Papers.arxiv_2310_13947

open scoped InnerProductSpace

/-! ### Lipschitz Continuity and Remark Counterexamples -/

section LipschitzRemark

/-- Mean-value Lipschitz estimate: if `σ` is differentiable on `ℝ` with `|deriv σ t| ≤ C`
everywhere, then `|σ x - σ y| ≤ C * |x - y|` for all `x, y : ℝ`. -/
theorem lipschitz_of_abs_deriv_le {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {C : ℝ}
    (hC : ∀ t, |deriv σ t| ≤ C) (x y : ℝ) :
    |σ x - σ y| ≤ C * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (σ x) (σ y)]
    exact this y x (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope σ (deriv σ) hlt hσ.continuous.continuousOn
    fun t _ ↦ (hσ t).hasDerivAt
  have hdiff : σ y - σ x = deriv σ c * (y - x) := ((eq_div_iff (sub_pos.mpr hlt).ne').mp hc).symm
  rw [abs_sub_comm (σ x) (σ y), abs_sub_comm x y, hdiff, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
  exact mul_le_mul_of_nonneg_right (hC c) (sub_nonneg.mpr hlt.le)

/-- Lipschitz continuity from a strict derivative bound: if `σ ∈ C¹` and `|deriv σ t| < 1`
everywhere, then `|σ x - σ y| ≤ |x - y|` for all `x, y : ℝ`. -/
theorem lipschitz_of_abs_deriv_lt_one {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hderiv : ∀ t, |deriv σ t| < 1) (x y : ℝ) :
    |σ x - σ y| ≤ |x - y| := by
  simpa only [one_mul] using
    lipschitz_of_abs_deriv_le (hσ.differentiable one_ne_zero) (fun t ↦ (hderiv t).le) x y

/-- Strict contraction on distinct points under `σ ∈ C¹` and `|deriv σ t| < 1` everywhere. -/
theorem strict_lipschitz_of_abs_deriv_lt_one {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hderiv : ∀ t, |deriv σ t| < 1) {x y : ℝ} (hxy : x ≠ y) :
    |σ x - σ y| < |x - y| := by
  wlog hlt : x < y generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (σ x) (σ y)]
    exact this hxy.symm (lt_of_le_of_ne (le_of_not_gt hlt) hxy.symm)
  have hd : Differentiable ℝ σ := hσ.differentiable one_ne_zero
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope σ (deriv σ) hlt hd.continuous.continuousOn
    fun t _ ↦ (hd t).hasDerivAt
  have hdiff : σ y - σ x = deriv σ c * (y - x) := ((eq_div_iff (sub_pos.mpr hlt).ne').mp hc).symm
  rw [abs_sub_comm (σ x) (σ y), abs_sub_comm x y, hdiff, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
  simpa only [one_mul] using mul_lt_mul_of_pos_right (hderiv c) (sub_pos.mpr hlt)

/-- Diagonal counterexample to `|σ'(x) - σ'(y)| < |x - y|`: for every function `σ`, at
`x = y = 0` both sides vanish, so strict `<` is impossible. -/
theorem lipschitz_remark_deriv_diagonal_counterexample (σ : ℝ → ℝ) :
    ¬ (|deriv σ 0 - deriv σ 0| < |0 - (0 : ℝ)|) := by
  simp

/-- Refutation of the universal claim `|σ'(x) - σ'(y)| < |x - y|` for all `x, y : ℝ` under the
hypotheses `σ ∈ C¹`, `|σ| < 1`, and `|σ'| < 1`. -/
theorem not_lipschitz_remark_second_ineq :
    ¬ (∀ σ : ℝ → ℝ, ContDiff ℝ 1 σ → (∀ x, |σ x| < 1) → (∀ x, |deriv σ x| < 1) →
      ∀ x y, |deriv σ x - deriv σ y| < |x - y|) := by
  intro h
  exact lipschitz_remark_deriv_diagonal_counterexample Real.sigmoid
    (h Real.sigmoid (_root_.contDiff_sigmoid.of_le le_top)
      (fun x ↦ by rw [abs_of_pos (Real.sigmoid_pos x)]; exact Real.sigmoid_lt_one x)
      (fun x ↦ by
        rw [Real.deriv_sigmoid, abs_of_pos (mul_pos (Real.sigmoid_pos x)
          (sub_pos.mpr (Real.sigmoid_lt_one x)))]
        nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)])
      0 0)

/-- Distinct-point counterexample to `|σ'(x) - σ'(y)| < |x - y|`: `σ(x) = (1 / 4) * cos (3 * x)`
is `C^∞`, satisfies `|σ(t)| < 1` and `|σ'(t)| < 1` everywhere, yet at `x = π / 6` and `y = 0`
we have `x ≠ y` and `|x - y| < |σ'(x) - σ'(y)|`. -/
theorem lipschitz_remark_deriv_distinct_counterexample :
    ∃ (σ : ℝ → ℝ) (x y : ℝ), ContDiff ℝ ⊤ σ ∧ (∀ t, |σ t| < 1) ∧ (∀ t, |deriv σ t| < 1) ∧
      x ≠ y ∧ |x - y| < |deriv σ x - deriv σ y| := by
  let σ : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * Real.cos (3 * t)
  have hσ_smooth : ContDiff ℝ ⊤ σ :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hderiv : ∀ t, deriv σ t = -(3 / 4 : ℝ) * Real.sin (3 * t) := by
    intro t
    have h1 : HasDerivAt (fun u ↦ (1 / 4 : ℝ) * Real.cos (3 * u))
        ((1 / 4 : ℝ) * (-Real.sin (3 * t) * 3)) t := by
      refine HasDerivAt.const_mul (1 / 4 : ℝ) ?_
      have harg : HasDerivAt (fun u : ℝ ↦ 3 * u) 3 t := by
        simpa using (hasDerivAt_id t).const_mul 3
      exact (Real.hasDerivAt_cos (3 * t)).comp t harg
    exact h1.deriv.trans (by ring)
  refine ⟨σ, Real.pi / 6, 0, hσ_smooth, ?_, ?_, ?_, ?_⟩
  · intro t
    calc |σ t| = |(1 / 4 : ℝ)| * |Real.cos (3 * t)| := abs_mul _ _
      _ ≤ (1 / 4 : ℝ) * 1 := by
        gcongr
        · norm_num
        · exact Real.abs_cos_le_one _
      _ < 1 := by norm_num
  · intro t
    rw [hderiv t]
    calc |-(3 / 4 : ℝ) * Real.sin (3 * t)| = |(3 / 4 : ℝ)| * |Real.sin (3 * t)| := by
          rw [abs_mul, abs_neg]
      _ ≤ (3 / 4 : ℝ) * 1 := by
        gcongr
        · norm_num
        · exact Real.abs_sin_le_one _
      _ < 1 := by norm_num
  · exact div_ne_zero Real.pi_ne_zero (by norm_num)
  · rw [hderiv (Real.pi / 6), hderiv 0]
    have hsin : Real.sin (3 * (Real.pi / 6)) = 1 := by
      rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    simp only [hsin, mul_one, mul_zero, Real.sin_zero, sub_zero, abs_neg]
    have hpi_lt : Real.pi / 6 < 3 / 4 := by linarith [Real.pi_lt_four]
    have hpi_pos : 0 < Real.pi / 6 := div_pos Real.pi_pos (by norm_num)
    rw [abs_of_pos hpi_pos, abs_of_pos (by norm_num)]
    exact hpi_lt

/-- Even restricting to distinct points `x ≠ y`, the inequality `|σ'(x) - σ'(y)| < |x - y|`
does not hold in general under `σ ∈ C¹`, `|σ| < 1`, and `|σ'| < 1`. -/
theorem not_lipschitz_remark_second_ineq_distinct :
    ¬ (∀ σ : ℝ → ℝ, ContDiff ℝ 1 σ → (∀ x, |σ x| < 1) → (∀ x, |deriv σ x| < 1) →
      ∀ x y, x ≠ y → |deriv σ x - deriv σ y| < |x - y|) := by
  intro h
  obtain ⟨σ, x, y, hsmooth, hval, hder, hne, hlt⟩ := lipschitz_remark_deriv_distinct_counterexample
  exact absurd (h σ (hsmooth.of_le le_top) hval hder x y hne) (not_lt_of_ge hlt.le)

end LipschitzRemark

/-! ### Sigmoid Activation Function -/

section SigmoidActivation

private lemma deriv_eval_sigmoid (p : Polynomial ℝ) (x : ℝ) :
    deriv (fun t ↦ p.eval (Real.sigmoid t)) x =
      (p.derivative * (Polynomial.X - Polynomial.X ^ 2)).eval (Real.sigmoid x) := by
  have hd : HasDerivAt (fun t ↦ p.eval (Real.sigmoid t))
      (p.derivative.eval (Real.sigmoid x) * (Real.sigmoid x * (1 - Real.sigmoid x))) x :=
    (p.hasDerivAt (Real.sigmoid x)).comp x (Real.hasDerivAt_sigmoid x)
  refine hd.deriv.trans ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow]
  ring

/-- The real sigmoid function `Real.sigmoid` is smooth (`ContDiff ℝ n`). -/
theorem contDiff_sigmoid {n : WithTop ℕ∞} : ContDiff ℝ n Real.sigmoid :=
  _root_.contDiff_sigmoid.of_le le_top

/-- First derivative of `Real.sigmoid`: `s'(x) = s(x) - s(x)^2`. -/
theorem iteratedDeriv_one_sigmoid (x : ℝ) :
    iteratedDeriv 1 Real.sigmoid x = Real.sigmoid x - Real.sigmoid x ^ 2 := by
  rw [iteratedDeriv_one, Real.deriv_sigmoid]
  ring

/-- Second derivative of `Real.sigmoid`: `s''(x) = s(x) - 3 s(x)^2 + 2 s(x)^3`. -/
theorem iteratedDeriv_two_sigmoid (x : ℝ) :
    iteratedDeriv 2 Real.sigmoid x =
      Real.sigmoid x - 3 * Real.sigmoid x ^ 2 + 2 * Real.sigmoid x ^ 3 := by
  rw [iteratedDeriv_succ]
  have h1 : iteratedDeriv 1 Real.sigmoid =
      fun t ↦ (Polynomial.X - Polynomial.X ^ 2 : Polynomial ℝ).eval (Real.sigmoid t) := by
    ext t
    simpa using iteratedDeriv_one_sigmoid t
  rw [h1, deriv_eval_sigmoid]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_pow,
    Nat.cast_ofNat, Polynomial.C_ofNat, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- Third derivative of `Real.sigmoid`:
`s'''(x) = s(x) - 7 s(x)^2 + 12 s(x)^3 - 6 s(x)^4`. -/
theorem iteratedDeriv_three_sigmoid (x : ℝ) :
    iteratedDeriv 3 Real.sigmoid x =
      Real.sigmoid x - 7 * Real.sigmoid x ^ 2 + 12 * Real.sigmoid x ^ 3 -
        6 * Real.sigmoid x ^ 4 := by
  rw [iteratedDeriv_succ]
  have h2 : iteratedDeriv 2 Real.sigmoid = fun t ↦
      (Polynomial.X - 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 : Polynomial ℝ).eval
        (Real.sigmoid t) := by
    ext t
    simpa using iteratedDeriv_two_sigmoid t
  rw [h2, deriv_eval_sigmoid]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_X, Polynomial.derivative_ofNat, zero_mul, zero_add,
    Polynomial.derivative_pow, Nat.cast_ofNat, Polynomial.C_ofNat, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- Fourth derivative of `Real.sigmoid`:
`s''''(x) = s(x) - 15 s(x)^2 + 50 s(x)^3 - 60 s(x)^4 + 24 s(x)^5`. -/
theorem iteratedDeriv_four_sigmoid (x : ℝ) :
    iteratedDeriv 4 Real.sigmoid x =
      Real.sigmoid x - 15 * Real.sigmoid x ^ 2 + 50 * Real.sigmoid x ^ 3 -
        60 * Real.sigmoid x ^ 4 + 24 * Real.sigmoid x ^ 5 := by
  rw [iteratedDeriv_succ]
  have h3 : iteratedDeriv 3 Real.sigmoid = fun t ↦
      (Polynomial.X - 7 * Polynomial.X ^ 2 + 12 * Polynomial.X ^ 3 -
        6 * Polynomial.X ^ 4 : Polynomial ℝ).eval (Real.sigmoid t) := by
    ext t
    simpa using iteratedDeriv_three_sigmoid t
  rw [h3, deriv_eval_sigmoid]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_X, Polynomial.derivative_ofNat, zero_mul, zero_add,
    Polynomial.derivative_pow, Nat.cast_ofNat, Polynomial.C_ofNat, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- The sigmoid activation satisfies `|Real.sigmoid x| < 1` for all `x : ℝ`. -/
theorem abs_sigmoid_lt_one (x : ℝ) : |Real.sigmoid x| < 1 := by
  rw [abs_of_pos (Real.sigmoid_pos x)]
  exact Real.sigmoid_lt_one x

/-- Sharp derivative bound for `Real.sigmoid`: `|deriv Real.sigmoid x| ≤ 1 / 4` everywhere. -/
theorem abs_deriv_sigmoid_le (x : ℝ) : |deriv Real.sigmoid x| ≤ 1 / 4 := by
  have hpos : 0 < Real.sigmoid x * (1 - Real.sigmoid x) :=
    mul_pos (Real.sigmoid_pos x) (sub_pos.mpr (Real.sigmoid_lt_one x))
  rw [Real.deriv_sigmoid, abs_of_pos hpos]
  nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]

/-- Strict derivative bound `|deriv Real.sigmoid x| < 1` for all `x : ℝ`. -/
theorem abs_deriv_sigmoid_lt_one (x : ℝ) : |deriv Real.sigmoid x| < 1 :=
  (abs_deriv_sigmoid_le x).trans_lt (by norm_num)

/-- Sharp `1/4`-Lipschitz continuity of `Real.sigmoid`. -/
theorem lipschitz_sigmoid_quarter (x y : ℝ) :
    |Real.sigmoid x - Real.sigmoid y| ≤ (1 / 4 : ℝ) * |x - y| :=
  lipschitz_of_abs_deriv_le _root_.differentiable_sigmoid abs_deriv_sigmoid_le x y

/-- Global `1`-Lipschitz continuity of `Real.sigmoid`. -/
theorem lipschitz_sigmoid (x y : ℝ) : |Real.sigmoid x - Real.sigmoid y| ≤ |x - y| :=
  lipschitz_of_abs_deriv_lt_one contDiff_sigmoid abs_deriv_sigmoid_lt_one x y

/-- Strict contraction of `Real.sigmoid` on distinct points `x ≠ y`. -/
theorem strict_lipschitz_sigmoid {x y : ℝ} (hxy : x ≠ y) :
    |Real.sigmoid x - Real.sigmoid y| < |x - y| :=
  strict_lipschitz_of_abs_deriv_lt_one contDiff_sigmoid abs_deriv_sigmoid_lt_one hxy

/-- The second derivative of `Real.sigmoid` satisfies `|iteratedDeriv 2 Real.sigmoid x| ≤ 1 / 4`
(in fact `< 1 / 4`). -/
theorem abs_iteratedDeriv_two_sigmoid_lt_quarter (x : ℝ) :
    |iteratedDeriv 2 Real.sigmoid x| < 1 / 4 := by
  rw [iteratedDeriv_two_sigmoid]
  have hfact : Real.sigmoid x - 3 * Real.sigmoid x ^ 2 + 2 * Real.sigmoid x ^ 3 =
      (Real.sigmoid x * (1 - Real.sigmoid x)) * (1 - 2 * Real.sigmoid x) := by ring
  rw [hfact, abs_mul]
  have hs0 : 0 < Real.sigmoid x := Real.sigmoid_pos x
  have hs1 : Real.sigmoid x < 1 := Real.sigmoid_lt_one x
  have hq : |Real.sigmoid x * (1 - Real.sigmoid x)| ≤ 1 / 4 := by
    rw [abs_of_pos (mul_pos hs0 (sub_pos.mpr hs1))]
    nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]
  have hlin : |1 - 2 * Real.sigmoid x| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hqpos : 0 < |Real.sigmoid x * (1 - Real.sigmoid x)| :=
    abs_pos.mpr (mul_pos hs0 (sub_pos.mpr hs1)).ne'
  calc |Real.sigmoid x * (1 - Real.sigmoid x)| * |1 - 2 * Real.sigmoid x|
      < |Real.sigmoid x * (1 - Real.sigmoid x)| * 1 := mul_lt_mul_of_pos_left hlin hqpos
    _ ≤ 1 / 4 := by linarith

/-- On distinct points `x ≠ y`, the first derivative of `Real.sigmoid` contracts strictly:
`|deriv Real.sigmoid x - deriv Real.sigmoid y| < |x - y|`. -/
theorem abs_deriv_sigmoid_sub_lt {x y : ℝ} (hxy : x ≠ y) :
    |deriv Real.sigmoid x - deriv Real.sigmoid y| < |x - y| := by
  have hdiff : Differentiable ℝ (deriv Real.sigmoid) := by
    rw [← iteratedDeriv_one (f := Real.sigmoid)]
    exact (contDiff_sigmoid (n := ⊤)).differentiable_iteratedDeriv 1 (by simp)
  have hle : ∀ t, |deriv (deriv Real.sigmoid) t| ≤ 1 / 4 := by
    intro t
    rw [← iteratedDeriv_one (f := Real.sigmoid), ← iteratedDeriv_succ]
    exact (abs_iteratedDeriv_two_sigmoid_lt_quarter t).le
  have hlip := lipschitz_of_abs_deriv_le hdiff hle x y
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  linarith

/-- `Real.sigmoid` satisfies both strict bounds `|σ(x)| < 1` and `|σ'(x)| < 1` while failing
the diagonal derivative inequality at `x = y = 0`. -/
theorem lipschitz_remark_sigmoid_witness :
    ContDiff ℝ 1 Real.sigmoid ∧ (∀ x, |Real.sigmoid x| < 1) ∧
      (∀ x, |deriv Real.sigmoid x| < 1) ∧
      ¬ (|deriv Real.sigmoid 0 - deriv Real.sigmoid 0| < |0 - (0 : ℝ)|) :=
  ⟨contDiff_sigmoid, abs_sigmoid_lt_one, abs_deriv_sigmoid_lt_one,
    lipschitz_remark_deriv_diagonal_counterexample Real.sigmoid⟩

end SigmoidActivation

/-! ### Gaussian Activation Function -/

section GaussianActivation

/-- Gaussian activation function `x ↦ exp (-(x ^ 2))`. -/
noncomputable def gaussianAct (x : ℝ) : ℝ := Real.exp (-(x ^ 2))

lemma gaussianAct_def : gaussianAct = fun x ↦ Real.exp (-(x ^ 2)) := rfl

@[simp, grind =]
lemma gaussianAct_apply (x : ℝ) : gaussianAct x = Real.exp (-(x ^ 2)) := rfl

private lemma deriv_poly_mul_gaussian (p : Polynomial ℝ) (x : ℝ) :
    deriv (fun t ↦ p.eval t * Real.exp (-(t ^ 2))) x =
      (p.derivative.eval x - 2 * x * p.eval x) * Real.exp (-(x ^ 2)) := by
  have hsq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).fun_neg).congr_deriv (by ring)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2)))
      (Real.exp (-(x ^ 2)) * (-2 * x)) x := hsq.exp
  refine ((p.hasDerivAt x).mul hexp).deriv.trans ?_
  ring

/-- The Gaussian activation `gaussianAct` is smooth (`ContDiff ℝ n`). -/
theorem contDiff_gaussianAct {n : WithTop ℕ∞} : ContDiff ℝ n gaussianAct := by
  rw [gaussianAct_def]
  exact ((contDiff_id.pow 2).neg).exp

/-- `HasDerivAt` formula for `gaussianAct`. -/
theorem hasDerivAt_gaussianAct (x : ℝ) :
    HasDerivAt gaussianAct (-2 * x * Real.exp (-(x ^ 2))) x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).fun_neg).congr_deriv (by ring)
  exact hsq.exp.congr_deriv (by ring)

/-- Derivative of `gaussianAct`. -/
@[simp]
theorem deriv_gaussianAct (x : ℝ) : deriv gaussianAct x = -2 * x * Real.exp (-(x ^ 2)) :=
  (hasDerivAt_gaussianAct x).deriv

/-- First derivative of `gaussianAct`: `σ'(x) = -2 x e^{-x^2}`. -/
theorem iteratedDeriv_one_gaussianAct (x : ℝ) :
    iteratedDeriv 1 gaussianAct x = -2 * x * Real.exp (-(x ^ 2)) := by
  rw [iteratedDeriv_one, deriv_gaussianAct]

/-- Second derivative of `gaussianAct`: `σ''(x) = -2 e^{-x^2} + 4 x^2 e^{-x^2}`. -/
theorem iteratedDeriv_two_gaussianAct (x : ℝ) :
    iteratedDeriv 2 gaussianAct x =
      -2 * Real.exp (-(x ^ 2)) + 4 * x ^ 2 * Real.exp (-(x ^ 2)) := by
  rw [iteratedDeriv_succ]
  have h1 : iteratedDeriv 1 gaussianAct =
      fun t ↦ ((-2 : Polynomial ℝ) * Polynomial.X).eval t * Real.exp (-(t ^ 2)) := by
    ext t
    rw [iteratedDeriv_one_gaussianAct]
    simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat, Polynomial.eval_X]
  rw [h1, deriv_poly_mul_gaussian]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_neg, Polynomial.derivative_ofNat,
    neg_zero, zero_mul, zero_add, Polynomial.derivative_X, mul_one, Polynomial.eval_neg,
    Polynomial.eval_ofNat, Polynomial.eval_mul, Polynomial.eval_X]
  ring

/-- Third derivative of `gaussianAct`: `σ'''(x) = 12 x e^{-x^2} - 8 x^3 e^{-x^2}`. -/
theorem iteratedDeriv_three_gaussianAct (x : ℝ) :
    iteratedDeriv 3 gaussianAct x =
      12 * x * Real.exp (-(x ^ 2)) - 8 * x ^ 3 * Real.exp (-(x ^ 2)) := by
  rw [iteratedDeriv_succ]
  have h2 : iteratedDeriv 2 gaussianAct = fun t ↦
      ((-2 : Polynomial ℝ) + 4 * Polynomial.X ^ 2).eval t * Real.exp (-(t ^ 2)) := by
    ext t
    rw [iteratedDeriv_two_gaussianAct]
    simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_ofNat, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  rw [h2, deriv_poly_mul_gaussian]
  simp only [Polynomial.derivative_add, Polynomial.derivative_neg, Polynomial.derivative_ofNat,
    neg_zero, zero_add, Polynomial.derivative_mul, zero_mul, Polynomial.derivative_pow,
    Polynomial.derivative_X, mul_one, Nat.cast_ofNat, Polynomial.C_ofNat, Polynomial.eval_add,
    Polynomial.eval_neg, Polynomial.eval_ofNat, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

/-- Fourth derivative of `gaussianAct`:
`σ''''(x) = 12 e^{-x^2} - 48 x^2 e^{-x^2} + 16 x^4 e^{-x^2}`. -/
theorem iteratedDeriv_four_gaussianAct (x : ℝ) :
    iteratedDeriv 4 gaussianAct x =
      12 * Real.exp (-(x ^ 2)) - 48 * x ^ 2 * Real.exp (-(x ^ 2)) +
        16 * x ^ 4 * Real.exp (-(x ^ 2)) := by
  rw [iteratedDeriv_succ]
  have h3 : iteratedDeriv 3 gaussianAct = fun t ↦
      ((12 : Polynomial ℝ) * Polynomial.X - 8 * Polynomial.X ^ 3).eval t *
        Real.exp (-(t ^ 2)) := by
    ext t
    rw [iteratedDeriv_three_gaussianAct]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  rw [h3, deriv_poly_mul_gaussian]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
    zero_mul, zero_add, Polynomial.derivative_X, mul_one, Polynomial.derivative_pow,
    Nat.cast_ofNat, Polynomial.C_ofNat, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- `gaussianAct` is strictly positive everywhere. -/
theorem gaussianAct_pos (x : ℝ) : 0 < gaussianAct x := Real.exp_pos _

/-- `gaussianAct` is bounded above by `1`. -/
theorem gaussianAct_le_one (x : ℝ) : gaussianAct x ≤ 1 := by
  rw [gaussianAct_apply, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (sq_nonneg x))

/-- `gaussianAct 0 = 1`, witnessing that the strict bound `|σ(x)| < 1` fails at `x = 0`. -/
theorem gaussianAct_zero : gaussianAct 0 = 1 := by simp [gaussianAct_apply]

/-- Counterexample showing `gaussianAct` violates the strict bound `|σ(x)| < 1`. -/
theorem gaussianAct_fails_strict_value_bound : ¬ (∀ x : ℝ, |gaussianAct x| < 1) := by
  intro h
  have h0 := h 0
  rw [gaussianAct_zero, abs_one] at h0
  exact lt_irrefl 1 h0

/-- Sharp strict derivative bound `|deriv gaussianAct x| < 1` for all `x : ℝ` (maximum
magnitude `√(2 / e) < 1`). -/
theorem abs_deriv_gaussianAct_lt_one (x : ℝ) : |deriv gaussianAct x| < 1 := by
  rw [deriv_gaussianAct, ← sq_lt_one_iff_abs_lt_one]
  have hsq : (-2 * x * Real.exp (-(x ^ 2))) ^ 2 =
      2 * (2 * x ^ 2) * Real.exp (-(2 * x ^ 2)) := by
    have hexp : Real.exp (-(x ^ 2)) ^ 2 = Real.exp (-(2 * x ^ 2)) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    calc (-2 * x * Real.exp (-(x ^ 2))) ^ 2
        = 4 * x ^ 2 * Real.exp (-(x ^ 2)) ^ 2 := by ring
      _ = 2 * (2 * x ^ 2) * Real.exp (-(2 * x ^ 2)) := by rw [hexp]; ring
  rw [hsq]
  have hlin : 2 * x ^ 2 ≤ Real.exp (2 * x ^ 2 - 1) := by
    linarith [Real.add_one_le_exp (2 * x ^ 2 - 1)]
  have hexp_split : Real.exp (2 * x ^ 2 - 1) * Real.exp (-(2 * x ^ 2)) = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]
    ring_nf
  have hbound : 2 * (2 * x ^ 2) * Real.exp (-(2 * x ^ 2)) ≤ 2 * (Real.exp 1)⁻¹ := by
    calc 2 * (2 * x ^ 2) * Real.exp (-(2 * x ^ 2))
        ≤ 2 * Real.exp (2 * x ^ 2 - 1) * Real.exp (-(2 * x ^ 2)) := by gcongr
      _ = 2 * (Real.exp (2 * x ^ 2 - 1) * Real.exp (-(2 * x ^ 2))) := by ring
      _ = 2 * (Real.exp 1)⁻¹ := by rw [hexp_split]
  have he : 2 * (Real.exp 1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
    exact Real.exp_one_gt_two
  exact hbound.trans_lt he

/-- Global `1`-Lipschitz continuity of `gaussianAct`. -/
theorem lipschitz_gaussianAct (x y : ℝ) : |gaussianAct x - gaussianAct y| ≤ |x - y| :=
  lipschitz_of_abs_deriv_lt_one contDiff_gaussianAct abs_deriv_gaussianAct_lt_one x y

/-- Strict contraction of `gaussianAct` on distinct points `x ≠ y`. -/
theorem strict_lipschitz_gaussianAct {x y : ℝ} (hxy : x ≠ y) :
    |gaussianAct x - gaussianAct y| < |x - y| :=
  strict_lipschitz_of_abs_deriv_lt_one contDiff_gaussianAct abs_deriv_gaussianAct_lt_one hxy

end GaussianActivation

/-! ### Hyperbolic Tangent Activation Function -/

section TanhActivation

private lemma hasDerivAt_tanh_sub_sq (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  simpa only [Real.one_sub_tanh_sq] using Real.hasDerivAt_tanh x

private lemma deriv_eval_tanh (p : Polynomial ℝ) (x : ℝ) :
    deriv (fun t ↦ p.eval (Real.tanh t)) x =
      (p.derivative * (1 - Polynomial.X ^ 2)).eval (Real.tanh x) := by
  have hd := (p.hasDerivAt (Real.tanh x)).comp x (hasDerivAt_tanh_sub_sq x)
  refine hd.deriv.trans ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X]

/-- The real hyperbolic tangent `Real.tanh` is smooth (`ContDiff ℝ n`). -/
theorem contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh :=
  Real.contDiff_tanh

/-- First derivative of `Real.tanh`: `tanh'(x) = 1 - tanh(x)^2`. -/
theorem iteratedDeriv_one_tanh (x : ℝ) :
    iteratedDeriv 1 Real.tanh x = 1 - Real.tanh x ^ 2 := by
  rw [iteratedDeriv_one, (hasDerivAt_tanh_sub_sq x).deriv]

/-- Second derivative of `Real.tanh`: `tanh''(x) = -2 tanh(x) + 2 tanh(x)^3`. -/
theorem iteratedDeriv_two_tanh (x : ℝ) :
    iteratedDeriv 2 Real.tanh x = -2 * Real.tanh x + 2 * Real.tanh x ^ 3 := by
  rw [iteratedDeriv_succ]
  have h1 : iteratedDeriv 1 Real.tanh =
      fun t ↦ (1 - Polynomial.X ^ 2 : Polynomial ℝ).eval (Real.tanh t) := by
    ext t
    simpa using iteratedDeriv_one_tanh t
  rw [h1, deriv_eval_tanh]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub,
    Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, Nat.cast_ofNat,
    Polynomial.C_ofNat, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow]
  ring

/-- Third derivative of `Real.tanh`: `tanh'''(x) = -2 + 8 tanh(x)^2 - 6 tanh(x)^4`. -/
theorem iteratedDeriv_three_tanh (x : ℝ) :
    iteratedDeriv 3 Real.tanh x = -2 + 8 * Real.tanh x ^ 2 - 6 * Real.tanh x ^ 4 := by
  rw [iteratedDeriv_succ]
  have h2 : iteratedDeriv 2 Real.tanh = fun t ↦
      ((-2 : Polynomial ℝ) * Polynomial.X + 2 * Polynomial.X ^ 3).eval (Real.tanh t) := by
    ext t
    rw [iteratedDeriv_two_tanh]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_pow]
  rw [h2, deriv_eval_tanh]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_neg,
    Polynomial.derivative_ofNat, neg_zero, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
    Polynomial.derivative_pow, Nat.cast_ofNat, Polynomial.C_ofNat, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  ring

/-- Fourth derivative of `Real.tanh`:
`tanh''''(x) = (16 tanh(x) - 24 tanh(x)^3) (1 - tanh(x)^2)`. -/
theorem iteratedDeriv_four_tanh (x : ℝ) :
    iteratedDeriv 4 Real.tanh x =
      (16 * Real.tanh x - 24 * Real.tanh x ^ 3) * (1 - Real.tanh x ^ 2) := by
  rw [iteratedDeriv_succ]
  have h3 : iteratedDeriv 3 Real.tanh = fun t ↦
      ((-2 : Polynomial ℝ) + 8 * Polynomial.X ^ 2 - 6 * Polynomial.X ^ 4).eval (Real.tanh t) := by
    ext t
    rw [iteratedDeriv_three_tanh]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg,
      Polynomial.eval_ofNat, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [h3, deriv_eval_tanh]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_neg,
    Polynomial.derivative_ofNat, neg_zero, zero_add, Polynomial.derivative_mul, zero_mul,
    Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, Nat.cast_ofNat,
    Polynomial.C_ofNat, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  ring

/-- Strict magnitude bound `|Real.tanh x| < 1` for all `x : ℝ`. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩

/-- At `x = 0`, `deriv Real.tanh 0 = 1`, witnessing that `|σ'(x)| < 1` fails. -/
theorem deriv_tanh_zero : deriv Real.tanh 0 = 1 := by
  simp [Real.deriv_tanh]

/-- Counterexample showing `Real.tanh` violates the strict bound `|σ'(x)| < 1`. -/
theorem tanh_fails_strict_deriv_bound : ¬ (∀ x : ℝ, |deriv Real.tanh x| < 1) := by
  intro h
  have h0 := h 0
  rw [deriv_tanh_zero, abs_one] at h0
  exact lt_irrefl 1 h0

/-- Non-strict derivative bound `|deriv Real.tanh x| ≤ 1` for all `x : ℝ`. -/
theorem abs_deriv_tanh_le_one (x : ℝ) : |deriv Real.tanh x| ≤ 1 := by
  rw [(hasDerivAt_tanh_sub_sq x).deriv]
  have hsq_nonneg : 0 ≤ Real.tanh x ^ 2 := sq_nonneg _
  have hsq_lt : Real.tanh x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr (abs_tanh_lt_one x)
  rw [abs_of_pos (sub_pos.mpr hsq_lt)]
  linarith

/-- Strict derivative bound `|deriv Real.tanh x| < 1` away from `x = 0`. -/
theorem abs_deriv_tanh_lt_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |deriv Real.tanh x| < 1 := by
  rw [(hasDerivAt_tanh_sub_sq x).deriv]
  have hne : Real.tanh x ≠ 0 :=
    fun h0 ↦ hx (Real.tanh_strictMono.injective (h0.trans Real.tanh_zero.symm))
  have hsq_pos : 0 < Real.tanh x ^ 2 := sq_pos_of_ne_zero hne
  have hsq_lt : Real.tanh x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr (abs_tanh_lt_one x)
  rw [abs_of_pos (sub_pos.mpr hsq_lt)]
  linarith

/-- Global `1`-Lipschitz continuity of `Real.tanh`. -/
theorem lipschitz_tanh (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  simpa only [one_mul] using
    lipschitz_of_abs_deriv_le (contDiff_tanh.differentiable one_ne_zero)
      abs_deriv_tanh_le_one x y

private lemma tanh_sub_lt_of_lt_of_nonneg_or_nonpos {a b : ℝ} (hab : a < b)
    (hsign : (0 ≤ a) ∨ (b ≤ 0)) : Real.tanh b - Real.tanh a < b - a := by
  have hd : Differentiable ℝ Real.tanh := contDiff_tanh.differentiable one_ne_zero
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.tanh (deriv Real.tanh) hab
    hd.continuous.continuousOn fun t _ ↦ (hd t).hasDerivAt
  have hdiff : Real.tanh b - Real.tanh a = deriv Real.tanh c * (b - a) :=
    ((eq_div_iff (sub_pos.mpr hab).ne').mp hslope).symm
  have hc0 : c ≠ 0 := by
    rcases hsign with ha | hb
    · exact (lt_of_le_of_lt ha hc.1).ne'
    · exact (lt_of_lt_of_le hc.2 hb).ne
  have hdc : deriv Real.tanh c < 1 := (abs_lt.mp (abs_deriv_tanh_lt_one_of_ne_zero hc0)).2
  rw [hdiff]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hdc (sub_pos.mpr hab)

/-- Strict contraction `|tanh x - tanh y| < |x - y|` on every pair of distinct points `x ≠ y`. -/
theorem strict_lipschitz_tanh {x y : ℝ} (hxy : x ≠ y) :
    |Real.tanh x - Real.tanh y| < |x - y| := by
  wlog hlt : x < y generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (Real.tanh x) (Real.tanh y)]
    exact this hxy.symm (lt_of_le_of_ne (le_of_not_gt hlt) hxy.symm)
  rw [abs_sub_comm (Real.tanh x) (Real.tanh y), abs_sub_comm x y,
    abs_of_pos (sub_pos.mpr (Real.tanh_strictMono hlt)), abs_of_pos (sub_pos.mpr hlt)]
  rcases le_or_gt 0 x with hx | hx
  · exact tanh_sub_lt_of_lt_of_nonneg_or_nonpos hlt (.inl hx)
  · rcases le_or_gt y 0 with hy | hy
    · exact tanh_sub_lt_of_lt_of_nonneg_or_nonpos hlt (.inr hy)
    · have h1 := tanh_sub_lt_of_lt_of_nonneg_or_nonpos hx (.inr le_rfl)
      have h2 := tanh_sub_lt_of_lt_of_nonneg_or_nonpos hy (.inl le_rfl)
      linarith

end TanhActivation

/-! ### Sine Activation Function -/

section SinActivation

/-- The real sine activation `Real.sin` is smooth (`ContDiff ℝ n`). -/
theorem contDiff_sin {n : WithTop ℕ∞} : ContDiff ℝ n Real.sin :=
  Real.contDiff_sin.of_le le_top

/-- First derivative of `Real.sin`: `sin'(x) = cos x`. -/
theorem iteratedDeriv_one_sin (x : ℝ) : iteratedDeriv 1 Real.sin x = Real.cos x := by
  simp

/-- Second derivative of `Real.sin`: `sin''(x) = -sin x`. -/
theorem iteratedDeriv_two_sin (x : ℝ) : iteratedDeriv 2 Real.sin x = -Real.sin x := by
  simp

/-- Third derivative of `Real.sin`: `sin'''(x) = -cos x`. -/
theorem iteratedDeriv_three_sin (x : ℝ) : iteratedDeriv 3 Real.sin x = -Real.cos x := by
  simp

/-- Fourth derivative of `Real.sin`: `sin''''(x) = sin x`. -/
theorem iteratedDeriv_four_sin (x : ℝ) : iteratedDeriv 4 Real.sin x = Real.sin x := by
  simp

/-- Magnitude bound `|Real.sin x| ≤ 1` for all `x : ℝ`. -/
theorem abs_sin_le_one (x : ℝ) : |Real.sin x| ≤ 1 :=
  Real.abs_sin_le_one x

/-- Global `1`-Lipschitz continuity of `Real.sin`. -/
theorem lipschitz_sin (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| :=
  Real.abs_sin_sub_sin_le x y

end SinActivation

/-! ### SLFN Evaluation and Exact $N$-Sample Interpolation -/

section ELMInterpolation

/-- Evaluation of a scalar-output single-hidden-layer feedforward neural network (SLFN) / ELM
with `N` hidden units on `x ∈ ℝ^d`: `∑ j, β j * σ (⟪W j, x⟫_ℝ + b j)`. -/
noncomputable def slfnEval (σ : ℝ → ℝ) {d N : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d))
    (b β : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin N, β j * σ (⟪W j, x⟫_ℝ + b j)

lemma slfnEval_def (σ : ℝ → ℝ) {d N : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d))
    (b β : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    slfnEval σ W b β x = ∑ j : Fin N, β j * σ (⟪W j, x⟫_ℝ + b j) := rfl

@[simp, grind =]
lemma slfnEval_apply (σ : ℝ → ℝ) {d N : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d))
    (b β : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    slfnEval σ W b β x = ∑ j : Fin N, β j * σ (⟪W j, x⟫_ℝ + b j) := rfl

/-- Hidden-layer design matrix `H i j = σ (⟪W j, x i⟫_ℝ + b j)` for `N` hidden units and `N`
sample points `x : Fin N → ℝ^d`. -/
noncomputable def slfnDesignMatrix (σ : ℝ → ℝ) {d N : ℕ}
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ σ (⟪W j, x i⟫_ℝ + b j)

lemma slfnDesignMatrix_def (σ : ℝ → ℝ) {d N : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d))
    (b : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    slfnDesignMatrix σ W b x = Matrix.of fun i j ↦ σ (⟪W j, x i⟫_ℝ + b j) := rfl

@[simp, grind =]
lemma slfnDesignMatrix_apply (σ : ℝ → ℝ) {d N : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d))
    (b : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    slfnDesignMatrix σ W b x i j = σ (⟪W j, x i⟫_ℝ + b j) := rfl

/-- The SLFN values at sample points `(x i)` equal `slfnDesignMatrix σ W b x *ᵥ β`. -/
theorem slfnEval_eq_mulVec (σ : ℝ → ℝ) {d N : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d))
    (b β : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    slfnEval σ W b β (x i) = (slfnDesignMatrix σ W b x).mulVec β i := by
  simp only [slfnEval_apply, Matrix.mulVec, dotProduct, slfnDesignMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Constant `C^∞` activation counterexample: for every `d > 0`, there exist `N = 2` distinct
samples that no width-2 constant-activated SLFN can interpolate. -/
theorem exists_not_slfn_interpolation_const {d : ℕ} (hd : 0 < d) :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin d)) (y : Fin 2 → ℝ),
      Function.Injective x ∧
      ∀ (W : Fin 2 → EuclideanSpace ℝ (Fin d)) (b β : Fin 2 → ℝ),
        ¬ (∀ i, slfnEval (fun _ ↦ 1) W b β (x i) = y i) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  let x : Fin 2 → EuclideanSpace ℝ (Fin d) := fun i ↦ (i : ℝ) • e
  let y : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  have hx : Function.Injective x := by
    intro i j hij
    have hcoord : (x i) i₀ = (x j) i₀ := congrArg (fun v ↦ v i₀) hij
    simp only [x, e, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one,
      Nat.cast_inj] at hcoord
    exact Fin.ext hcoord
  refine ⟨x, y, hx, fun W b β h ↦ ?_⟩
  have h0 := h 0
  have h1 := h 1
  simp only [slfnEval_apply, mul_one, y, Fin.val_zero, Nat.cast_zero, Fin.val_one,
    Nat.cast_one] at h0 h1
  linarith

/-- Refutation of the universal `C^∞` exact-interpolation claim via `σ = fun _ ↦ 1`. -/
theorem not_exact_interpolation_const :
    ¬ (∀ (σ : ℝ → ℝ), ContDiff ℝ ⊤ σ → ∀ (d N : ℕ), 0 < d →
      ∀ (x : Fin N → EuclideanSpace ℝ (Fin d)), Function.Injective x →
      ∀ (y : Fin N → ℝ),
        ∃ (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ),
          ∀ i, slfnEval σ W b β (x i) = y i) := by
  intro h
  obtain ⟨x, y, hx, hno⟩ := exists_not_slfn_interpolation_const (d := 1) Nat.one_pos
  obtain ⟨W, b, β, hinterp⟩ := h (fun _ ↦ 1) contDiff_const 1 2 Nat.one_pos x hx y
  exact hno W b β hinterp

/-- Non-constant `C^∞` activation counterexample (`σ = id`): for every `d > 0`, there exist
`N = 3` distinct samples that no width-3 identity-activated SLFN can interpolate. -/
theorem exists_not_slfn_interpolation_id {d : ℕ} (hd : 0 < d) :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin d)) (y : Fin 3 → ℝ),
      Function.Injective x ∧
      ∀ (W : Fin 3 → EuclideanSpace ℝ (Fin d)) (b β : Fin 3 → ℝ),
        ¬ (∀ i, slfnEval id W b β (x i) = y i) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  let x : Fin 3 → EuclideanSpace ℝ (Fin d) := fun i ↦ (i : ℝ) • e
  let y : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have hx : Function.Injective x := by
    intro i j hij
    have hcoord : (x i) i₀ = (x j) i₀ := congrArg (fun v ↦ v i₀) hij
    simp only [x, e, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one,
      Nat.cast_inj] at hcoord
    exact Fin.ext hcoord
  refine ⟨x, y, hx, fun W b β h ↦ ?_⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [slfnEval_apply, id_eq, x, y, Fin.val_zero, Nat.cast_zero, zero_smul,
    inner_zero_right, zero_add, Fin.val_one, Nat.cast_one, one_smul, ↓reduceIte, Fin.val_two,
    Nat.cast_ofNat, inner_smul_right, show (0 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 3) ≠ 1 by decide] at h0 h1 h2
  have hrel :
      (∑ j : Fin 3, β j * b j) + ∑ j : Fin 3, β j * (2 * ⟪W j, e⟫_ℝ + b j) =
        2 * ∑ j : Fin 3, β j * (⟪W j, e⟫_ℝ + b j) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Refutation of the universal `C^∞` exact-interpolation claim via `σ = id`. -/
theorem not_exact_interpolation_id :
    ¬ (∀ (σ : ℝ → ℝ), ContDiff ℝ ⊤ σ → ∀ (d N : ℕ), 0 < d →
      ∀ (x : Fin N → EuclideanSpace ℝ (Fin d)), Function.Injective x →
      ∀ (y : Fin N → ℝ),
        ∃ (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ),
          ∀ i, slfnEval σ W b β (x i) = y i) := by
  intro h
  obtain ⟨x, y, hx, hno⟩ := exists_not_slfn_interpolation_id (d := 1) Nat.one_pos
  obtain ⟨W, b, β, hinterp⟩ := h id contDiff_id 1 3 Nat.one_pos x hx y
  exact hno W b β hinterp

private lemma exists_injective_inner {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (hx : Function.Injective x) :
    ∃ α : EuclideanSpace ℝ (Fin d), Function.Injective fun i : Fin N ↦ ⟪α, x i⟫_ℝ := by
  classical
  let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
  let P (p : Fin N × Fin N) : Polynomial ℝ :=
    ∑ k : Fin d, Polynomial.C (x p.1 k - x p.2 k) * Polynomial.X ^ (k : ℕ)
  let Q : Polynomial ℝ := ∏ p ∈ pairs, P p
  have hP_ne : ∀ p ∈ pairs, P p ≠ 0 := by
    intro p hp hP0
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    apply hx.ne hlt.ne
    ext k
    have hcoeff : (P p).coeff (k : ℕ) = 0 := by rw [hP0, Polynomial.coeff_zero]
    have hcoeff_eq : (P p).coeff (k : ℕ) = x p.1 k - x p.2 k := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hm
        split_ifs with hkm
        · exact absurd (Fin.ext hkm).symm hm
        · rfl
      · simp
    linarith [hcoeff, hcoeff_eq]
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr hP_ne
  obtain ⟨t₀, ht₀⟩ := (Polynomial.eventually_eval_ne_zero_cofinite hQ_ne).exists
  let α : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k : Fin d ↦ t₀ ^ (k : ℕ))
  refine ⟨α, fun i j hij ↦ ?_⟩
  have hpair_ne : ∀ p ∈ pairs, ⟪α, x p.1⟫_ℝ ≠ ⟪α, x p.2⟫_ℝ := by
    intro p hp heq
    have hQeval : (∏ q ∈ pairs, (P q).eval t₀) ≠ 0 := by
      simpa [Q, Polynomial.eval_prod] using ht₀
    have hPeval : (P p).eval t₀ ≠ 0 := Finset.prod_ne_zero_iff.mp hQeval p hp
    have hsub : ⟪α, x p.1⟫_ℝ - ⟪α, x p.2⟫_ℝ = (P p).eval t₀ := by
      rw [← inner_sub_right]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, PiLp.inner_apply, PiLp.sub_apply, α,
        RCLike.inner_apply, conj_trivial]
    exact hPeval (by linarith)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (hpair_ne (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  · rfl
  · exact absurd hij.symm (hpair_ne (j, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))

/-- Positive exact $N$-sample interpolation theorem for the Fourier sine activation (`Real.sin`):
for any dimension `d` and any `N` distinct sample points `x : Fin N → ℝ^d`, there exist weights
`W` and biases `b` whose `Real.sin` design matrix `H i j = sin (⟪W j, x i⟫ + b j)` is
invertible, so every target vector `y : Fin N → ℝ` is interpolated by a unique `β`. -/
theorem exists_sin_exact_interpolation {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (hx : Function.Injective x) :
    ∃ (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ),
      IsUnit (slfnDesignMatrix Real.sin W b x) ∧
      ∀ y : Fin N → ℝ, ∃! β : Fin N → ℝ,
        ∀ i : Fin N, slfnEval Real.sin W b β (x i) = y i := by
  obtain ⟨α, hα⟩ := exists_injective_inner x hx
  let M : ℝ := 1 + ∑ i : Fin N, |⟪α, x i⟫_ℝ|
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ i : Fin N, |⟪α, x i⟫_ℝ| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let c : ℝ := (Real.pi / 4) / M
  have hc_pos : 0 < c := div_pos (div_pos Real.pi_pos (by norm_num)) hM_pos
  let α' : EuclideanSpace ℝ (Fin d) := c • α
  let s : ℝ := Real.pi / 2
  let u : Fin N → ℝ := fun i ↦ ⟪α', x i⟫_ℝ + s
  have hu_inj : Function.Injective u := by
    intro i j hij
    apply hα
    have hinner : c * ⟪α, x i⟫_ℝ + s = c * ⟪α, x j⟫_ℝ + s := by
      simpa only [u, α', inner_smul_left, starRingEnd_apply, star_trivial] using hij
    exact mul_left_cancel₀ hc_pos.ne' (add_right_cancel hinner)
  have hu_mem : ∀ i : Fin N, u i ∈ Set.Icc (0 : ℝ) Real.pi := by
    intro i
    have hle : |⟪α, x i⟫_ℝ| ≤ M := by
      have hterm := Finset.single_le_sum (f := fun k ↦ |⟪α, x k⟫_ℝ|)
        (fun k _ ↦ abs_nonneg _) (Finset.mem_univ i)
      linarith
    have hscaled : |⟪α', x i⟫_ℝ| ≤ Real.pi / 4 := by
      rw [show ⟪α', x i⟫_ℝ = c * ⟪α, x i⟫_ℝ by simp [α', inner_smul_left],
        abs_mul, abs_of_pos hc_pos]
      calc c * |⟪α, x i⟫_ℝ| ≤ c * M := mul_le_mul_of_nonneg_left hle hc_pos.le
        _ = Real.pi / 4 := by simp only [c, div_mul_cancel₀ _ hM_pos.ne']
    have hbounds := abs_le.mp hscaled
    dsimp only [u, s]
    refine ⟨?_, ?_⟩ <;> linarith [Real.pi_pos]
  let v : Fin N → ℝ := fun i ↦ Real.cos (u i)
  have hv_inj : Function.Injective v :=
    fun i j hij ↦ hu_inj (Real.strictAntiOn_cos.injOn (hu_mem i) (hu_mem j) hij)
  let W : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ (j : ℝ) • α'
  let b : Fin N → ℝ := fun j ↦ Real.pi / 2 + (j : ℝ) * s
  let H : Matrix (Fin N) (Fin N) ℝ := slfnDesignMatrix Real.sin W b x
  let p : Fin N → Polynomial ℝ := fun j ↦ Polynomial.Chebyshev.T ℝ (j : ℤ)
  have hdeg : ∀ j : Fin N, (p j).natDegree = (j : ℕ) := fun j ↦ by simp [p]
  have hH_eq : H = Matrix.of fun i j : Fin N ↦ (p j).eval (v i) := by
    ext i j
    simp only [H, slfnDesignMatrix_apply, Matrix.of_apply, p, v]
    have harg : ⟪W j, x i⟫_ℝ + b j = ((j : ℤ) : ℝ) * u i + Real.pi / 2 := by
      simp only [W, b, u, inner_smul_left, starRingEnd_apply, star_trivial, Int.cast_natCast]
      ring
    rw [harg, Real.sin_add_pi_div_two, Polynomial.Chebyshev.T_real_cos]
  let C : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j : Fin N ↦ (p j).coeff (i : ℕ)
  have hH_fac : H = Matrix.vandermonde v * C := by
    rw [hH_eq]
    exact Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials v p
      fun j ↦ Nat.le_of_eq (hdeg j)
  have hC_det : C.det ≠ 0 := by
    have hC_tri := Matrix.matrixOfPolynomials_isUpperTriangular p fun j ↦ Nat.le_of_eq (hdeg j)
    rw [Matrix.det_of_isUpperTriangular hC_tri, Finset.prod_ne_zero_iff]
    intro j _
    change C j j ≠ 0
    have hjj : C j j = (2 : ℝ) ^ ((j : ℕ) - 1) := by
      change (p j).coeff (j : ℕ) = _
      rw [← hdeg j, Polynomial.coeff_natDegree]
      simp [p]
    rw [hjj]
    exact pow_ne_zero _ two_ne_zero
  have hH_det : H.det ≠ 0 := by
    rw [hH_fac, Matrix.det_mul]
    exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj) hC_det
  refine ⟨W, b, (Matrix.isUnit_iff_isUnit_det H).mpr (Ne.isUnit hH_det), fun y ↦ ?_⟩
  refine ⟨H⁻¹.mulVec y, ?_, ?_⟩
  · intro i
    rw [slfnEval_eq_mulVec]
    have hmul : H.mulVec (H⁻¹.mulVec y) = y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H (Ne.isUnit hH_det), Matrix.one_mulVec]
    exact congrFun hmul i
  · intro β hβ
    have hvec : H.mulVec β = y := by
      ext i
      rw [← slfnEval_eq_mulVec]
      exact hβ i
    calc β = (1 : Matrix (Fin N) (Fin N) ℝ).mulVec β := (Matrix.one_mulVec β).symm
      _ = (H⁻¹ * H).mulVec β := by rw [Matrix.nonsing_inv_mul H (Ne.isUnit hH_det)]
      _ = H⁻¹.mulVec (H.mulVec β) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = H⁻¹.mulVec y := by rw [hvec]

/-- Target-explicit corollary of `exists_sin_exact_interpolation`: for any `N` distinct samples
`x : Fin N → ℝ^d` and targets `y : Fin N → ℝ`, there exist `W`, `b`, `β` with invertible design
matrix interpolating `y` at all points `x i`. -/
theorem exists_sin_exact_interpolation_points {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (hx : Function.Injective x) (y : Fin N → ℝ) :
    ∃ (W : Fin N → EuclideanSpace ℝ (Fin d)) (b β : Fin N → ℝ),
      IsUnit (slfnDesignMatrix Real.sin W b x) ∧
      ∀ i : Fin N, slfnEval Real.sin W b β (x i) = y i := by
  obtain ⟨W, b, hunit, hsol⟩ := exists_sin_exact_interpolation x hx
  obtain ⟨β, hβ, -⟩ := hsol y
  exact ⟨W, b, β, hunit, hβ⟩

end ELMInterpolation

end Papers.arxiv_2310_13947
