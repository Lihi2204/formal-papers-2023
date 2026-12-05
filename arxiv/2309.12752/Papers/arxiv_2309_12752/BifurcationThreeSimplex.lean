module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Z. Kiss, Iacopo Iacopini, Péter L.
   Simon, Nicos Georgiou, "Insights from exact social contagion dynamics on networks with
   higher-order structures", arXiv:2309.12752 (v1), https://arxiv.org/abs/2309.12752v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2309_12752.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bifurcation Curves and Root Classification on Complete Simplicial 3-Complexes

This module formalizes the steady-state cubic polynomial, parametric discriminant curve, cusp
analysis, tangential property, and root-count conditions for the limiting mean-field ODE of
Susceptible-Infected-Susceptible (SIS) contagion on a complete simplicial `3`-complex, verified
under standard Lean axioms.

## Main declarations

- `threeSimplexCubicFactor`, `threeSimplexCubicDeriv`, `threeSimplexMeanFieldDeriv`: non-trivial
  cubic steady-state polynomial and derivatives of the mean-field drift.
- `discriminantLambda`, `discriminantMu`, `discriminantCurve_iff_doubleRoot`: parametric
  representation of the double-root discriminant curve in the `(λ, μ)` plane.
- `printedDiscriminantMu`, `printed_discriminantMu_counterexample`: verification that the printed
  coefficient `-(θ / 3) * x` in `arXiv:2309.12752v1` Eq. (35) is a typographical slip for
  `-(2 * θ / 3) * x`.
- `discriminantCurve_not_pos_quadrant_of_one_lt`, `discriminantCurve_zero`,
  `discriminantLambda_sub_gamma`, `discriminantLambda_lt_gamma_near_zero`,
  `gamma_lt_discriminantLambda_near_zero`: geometric properties of the discriminant curve.
- `discriminantLambdaDeriv`, `discriminantMuDeriv`, `discriminant_cusp_iff`,
  `exists_pos_cusp_iff`, `discriminant_tangent_above_on_Ioo`: cusp existence for `θ > 6γ` and
  strict concavity of the `(0, 1)` discriminant branch for `θ < 6γ`.
- `tangent_line_iff_cubic_root`, `discriminant_normal_orthogonal`,
  `at_most_two_pos_roots_of_lt_six_mul`: tangential property of the parametric discriminant curve
  and non-existence of three positive steady states when `θ < 6γ` and `μ ≥ 0`.
- `descartes_sign_changes_iff`, `three_pos_roots_necessary_conditions`: Descartes sign-change
  condition `θ > 3μ`, `μ < 2λ`, `λ > γ` for three positive roots.

## Source correspondence

- `arXiv:2309.12752v1`, Section 3.2, Equations `(30)`–`(39)`, Propositions `3.1`–`3.2`, and
  Figures `4`–`6`.

## Formalization Notes

- In `arXiv:2309.12752v1`, Equation `(35)` prints
  `μ = 2γ / (1 - x)^2 - (θ / 3) x`, omitting a factor of `2` in the second term; solving the
  double-root system Equations `(32)`–`(33)` yields `μ = 2γ / (1 - x)^2 - (2θ / 3) x`
  (which matches the numerical bifurcation plots in Figures `4`–`6`).
-/

@[expose] public section

namespace Papers.arxiv_2309_12752

/-! ### Cubic Steady-State Equation and Parametric Discriminant Curve -/

/-- Non-trivial cubic factor `f(x) = λ - γ + (μ/2 - λ)x + (θ/6 - μ/2)x² - (θ/6)x³` of the
complete simplicial `3`-complex steady-state equation (`arXiv:2309.12752v1`, Eq. (30)). -/
noncomputable def threeSimplexCubicFactor (γ lam μ θ x : ℝ) : ℝ :=
  lam - γ + (μ / 2 - lam) * x + (θ / 6 - μ / 2) * x ^ 2 - (θ / 6) * x ^ 3

theorem threeSimplexCubicFactor_apply (γ lam μ θ x : ℝ) :
    threeSimplexCubicFactor γ lam μ θ x =
      lam - γ + (μ / 2 - lam) * x + (θ / 6 - μ / 2) * x ^ 2 - (θ / 6) * x ^ 3 := rfl

/-- Derivative `f'(x) = (μ/2 - λ) + 2(θ/6 - μ/2)x - (θ/2)x²` of `threeSimplexCubicFactor`
with respect to `x` (`arXiv:2309.12752v1`, Eq. (33)). -/
noncomputable def threeSimplexCubicDeriv (lam μ θ x : ℝ) : ℝ :=
  (μ / 2 - lam) + 2 * (θ / 6 - μ / 2) * x - (θ / 2) * x ^ 2

/-- Derivative of the complete simplicial `3`-complex mean-field drift `threeSimplexMeanFieldRhs`
with respect to prevalence `x`. -/
noncomputable def threeSimplexMeanFieldDeriv (γ lam μ θ x : ℝ) : ℝ :=
  (lam - γ) + 2 * (μ / 2 - lam) * x + 3 * (θ / 6 - μ / 2) * x ^ 2 - 4 * (θ / 6) * x ^ 3

theorem hasDerivAt_threeSimplexCubicFactor (γ lam μ θ x : ℝ) :
    HasDerivAt (threeSimplexCubicFactor γ lam μ θ) (threeSimplexCubicDeriv lam μ θ x) x := by
  unfold threeSimplexCubicFactor threeSimplexCubicDeriv
  have h1 : HasDerivAt (fun _ : ℝ => lam - γ) 0 x := hasDerivAt_const x (lam - γ)
  have h2 : HasDerivAt (fun y : ℝ => (μ / 2 - lam) * y) ((μ / 2 - lam) * 1) x :=
    (hasDerivAt_id x).const_mul (μ / 2 - lam)
  have h3 : HasDerivAt (fun y : ℝ => (θ / 6 - μ / 2) * y ^ 2)
      ((θ / 6 - μ / 2) * ((2 : ℕ) * x ^ (2 - 1))) x :=
    ((hasDerivAt_pow 2 x).const_mul (θ / 6 - μ / 2))
  have h4 : HasDerivAt (fun y : ℝ => (θ / 6) * y ^ 3)
      ((θ / 6) * ((3 : ℕ) * x ^ (3 - 1))) x :=
    ((hasDerivAt_pow 3 x).const_mul (θ / 6))
  convert ((h1.add h2).add h3).sub h4 using 1
  norm_num
  ring

theorem hasDerivAt_threeSimplexMeanFieldRhs (γ lam μ θ x : ℝ) :
    HasDerivAt (threeSimplexMeanFieldRhs γ lam μ θ)
      (threeSimplexMeanFieldDeriv γ lam μ θ x) x := by
  have hfun : threeSimplexMeanFieldRhs γ lam μ θ =
      fun y => (lam - γ) * y + (μ / 2 - lam) * y ^ 2 + (θ / 6 - μ / 2) * y ^ 3 -
        (θ / 6) * y ^ 4 :=
    funext (threeSimplexMeanFieldRhs_apply γ lam μ θ)
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ => (lam - γ) * y) ((lam - γ) * 1) x :=
    (hasDerivAt_id x).const_mul (lam - γ)
  have h2 : HasDerivAt (fun y : ℝ => (μ / 2 - lam) * y ^ 2)
      ((μ / 2 - lam) * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (μ / 2 - lam)
  have h3 : HasDerivAt (fun y : ℝ => (θ / 6 - μ / 2) * y ^ 3)
      ((θ / 6 - μ / 2) * ((3 : ℕ) * x ^ (3 - 1))) x :=
    (hasDerivAt_pow 3 x).const_mul (θ / 6 - μ / 2)
  have h4 : HasDerivAt (fun y : ℝ => (θ / 6) * y ^ 4)
      ((θ / 6) * ((4 : ℕ) * x ^ (4 - 1))) x :=
    (hasDerivAt_pow 4 x).const_mul (θ / 6)
  convert ((h1.add h2).add h3).sub h4 using 1
  dsimp [threeSimplexMeanFieldDeriv]
  norm_num
  ring

@[simp]
theorem threeSimplexMeanFieldDeriv_zero (γ lam μ θ : ℝ) :
    threeSimplexMeanFieldDeriv γ lam μ θ 0 = lam - γ := by
  simp [threeSimplexMeanFieldDeriv]

theorem threeSimplexMeanFieldDeriv_eq_mul_cubicDeriv {γ lam μ θ x : ℝ}
    (hx : threeSimplexCubicFactor γ lam μ θ x = 0) :
    threeSimplexMeanFieldDeriv γ lam μ θ x = x * threeSimplexCubicDeriv lam μ θ x := by
  have hpoly : threeSimplexMeanFieldDeriv γ lam μ θ x -
      x * threeSimplexCubicDeriv lam μ θ x = threeSimplexCubicFactor γ lam μ θ x := by
    simp only [threeSimplexMeanFieldDeriv, threeSimplexCubicDeriv, threeSimplexCubicFactor]
    ring
  linarith

/-- Parametric `λ(x)` coordinate of the discriminant curve for the complete simplicial
`3`-complex (`arXiv:2309.12752v1`, Eq. (35)). -/
noncomputable def discriminantLambda (γ θ x : ℝ) : ℝ :=
  (θ / 6) * x ^ 2 + γ * (1 - 2 * x) / (1 - x) ^ 2

/-- Corrected parametric `μ(x)` coordinate of the discriminant curve for the complete simplicial
`3`-complex (`arXiv:2309.12752v1`, Eq. (35) with exact coefficient `-(2θ/3)x`). -/
noncomputable def discriminantMu (γ θ x : ℝ) : ℝ :=
  2 * γ / (1 - x) ^ 2 - (2 * θ / 3) * x

/-- For `x ≠ 1`, the cubic factor `threeSimplexCubicFactor` has a double root at `x` if and only
if `(λ, μ)` lies on the parametric discriminant curve `(discriminantLambda γ θ x,
discriminantMu γ θ x)`. -/
theorem discriminantCurve_iff_doubleRoot {γ lam μ θ x : ℝ} (hx : x ≠ 1) :
    threeSimplexCubicFactor γ lam μ θ x = 0 ∧ threeSimplexCubicDeriv lam μ θ x = 0 ↔
      lam = discriminantLambda γ θ x ∧ μ = discriminantMu γ θ x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1x2 : (1 - x) ^ 2 ≠ 0 := pow_ne_zero 2 h1x
  simp only [threeSimplexCubicFactor, threeSimplexCubicDeriv, discriminantLambda, discriminantMu]
  constructor
  · rintro ⟨hf, hdf⟩
    have hlam : lam * (1 - x) ^ 2 =
        ((θ / 6) * x ^ 2 * (1 - x) ^ 2 + γ * (1 - 2 * x)) := by
      linear_combination (1 - 2 * x) * hf + (x ^ 2 - x) * hdf
    have hmu : μ * (1 - x) ^ 2 = 2 * γ - (2 * θ / 3) * x * (1 - x) ^ 2 := by
      linear_combination 2 * hf + 2 * (1 - x) * hdf
    constructor
    · apply mul_right_cancel₀ h1x2
      calc
        lam * (1 - x) ^ 2 = (θ / 6) * x ^ 2 * (1 - x) ^ 2 + γ * (1 - 2 * x) := hlam
        _ = ((θ / 6) * x ^ 2 + γ * (1 - 2 * x) / (1 - x) ^ 2) * (1 - x) ^ 2 := by
            field_simp
    · apply mul_right_cancel₀ h1x2
      calc
        μ * (1 - x) ^ 2 = 2 * γ - (2 * θ / 3) * x * (1 - x) ^ 2 := hmu
        _ = (2 * γ / (1 - x) ^ 2 - (2 * θ / 3) * x) * (1 - x) ^ 2 := by
            field_simp
  · rintro ⟨rfl, rfl⟩
    constructor
    · field_simp
      ring
    · field_simp
      ring

/-- The literal formula printed in `arXiv:2309.12752v1`, Eq. (35), with `-(θ / 3) * x` in place
of `-(2 * θ / 3) * x`. -/
noncomputable def printedDiscriminantMu (γ θ x : ℝ) : ℝ :=
  2 * γ / (1 - x) ^ 2 - (θ / 3) * x

/-- Counterexample showing that the literal printed formula `printedDiscriminantMu` in
`arXiv:2309.12752v1`, Eq. (35), does not produce a double root of the cubic factor at
`γ = 1, θ = 10, x = 1 / 3`. -/
theorem printed_discriminantMu_counterexample :
    threeSimplexCubicFactor 1 (discriminantLambda 1 10 (1 / 3))
        (printedDiscriminantMu 1 10 (1 / 3)) 10 (1 / 3) ≠ 0 ∧
      threeSimplexCubicDeriv (discriminantLambda 1 10 (1 / 3))
        (printedDiscriminantMu 1 10 (1 / 3)) 10 (1 / 3) ≠ 0 := by
  simp only [threeSimplexCubicFactor, threeSimplexCubicDeriv, discriminantLambda,
    printedDiscriminantMu]
  constructor <;> norm_num

/-! ### Geometry of the Discriminant Curve -/

/-- The branch `x > 1` of the discriminant curve never enters the strictly positive quadrant
`λ > 0, μ > 0` when `γ > 0` and `θ > 0`. -/
theorem discriminantCurve_not_pos_quadrant_of_one_lt {γ θ x : ℝ}
    (_hγ : 0 < γ) (hθ : 0 < θ) (hx : 1 < x) :
    ¬ (0 < discriminantLambda γ θ x ∧ 0 < discriminantMu γ θ x) := by
  rintro ⟨hlam, hmu⟩
  have h1x : 1 - x ≠ 0 := by linarith
  have h1x2 : 0 < (1 - x) ^ 2 := sq_pos_of_ne_zero h1x
  simp only [discriminantLambda, discriminantMu] at hlam hmu
  have h_mu_mul : (2 * θ / 3) * x * (1 - x) ^ 2 < 2 * γ := by
    have h1 : 0 < (2 * γ / (1 - x) ^ 2 - (2 * θ / 3) * x) * (1 - x) ^ 2 := mul_pos hmu h1x2
    have h2 : (2 * γ / (1 - x) ^ 2 - (2 * θ / 3) * x) * (1 - x) ^ 2 =
        2 * γ - (2 * θ / 3) * x * (1 - x) ^ 2 := by field_simp
    linarith
  have h_lam_mul : 0 < (θ / 6) * x ^ 2 * (1 - x) ^ 2 + γ * (1 - 2 * x) := by
    have h1 : 0 < ((θ / 6) * x ^ 2 + γ * (1 - 2 * x) / (1 - x) ^ 2) * (1 - x) ^ 2 :=
      mul_pos hlam h1x2
    calc
      0 < ((θ / 6) * x ^ 2 + γ * (1 - 2 * x) / (1 - x) ^ 2) * (1 - x) ^ 2 := h1
      _ = (θ / 6) * x ^ 2 * (1 - x) ^ 2 + γ * (1 - 2 * x) := by field_simp
  have h2x1 : 0 < 2 * x - 1 := by linarith
  have h_bound : (2 * θ / 3) * x * (2 * x - 1) * (1 - x) ^ 2 < 2 * γ * (2 * x - 1) := by
    calc
      (2 * θ / 3) * x * (2 * x - 1) * (1 - x) ^ 2
          = ((2 * θ / 3) * x * (1 - x) ^ 2) * (2 * x - 1) := by ring
      _ < (2 * γ) * (2 * x - 1) := mul_lt_mul_of_pos_right h_mu_mul h2x1
  have h_neg : (θ / 3) * x * (2 - 3 * x) * (1 - x) ^ 2 < 0 := by
    have h23 : 2 - 3 * x < 0 := by linarith
    have hpos : 0 < (θ / 3) * x * (1 - x) ^ 2 := by positivity
    calc
      (θ / 3) * x * (2 - 3 * x) * (1 - x) ^ 2
          = ((θ / 3) * x * (1 - x) ^ 2) * (2 - 3 * x) := by ring
      _ < 0 := mul_neg_of_pos_of_neg hpos h23
  linarith [show 2 * ((θ / 6) * x ^ 2 * (1 - x) ^ 2 + γ * (1 - 2 * x)) =
      (θ / 3) * x * (2 - 3 * x) * (1 - x) ^ 2 +
        ((2 * θ / 3) * x * (2 * x - 1) * (1 - x) ^ 2 - 2 * γ * (2 * x - 1)) by ring]

/-- At `x = 0`, the discriminant curve passes through `(γ, 2γ)`. -/
@[simp]
theorem discriminantCurve_zero (γ θ : ℝ) :
    discriminantLambda γ θ 0 = γ ∧ discriminantMu γ θ 0 = 2 * γ := by
  simp [discriminantLambda, discriminantMu]

/-- Factorization `λ(x) - γ = x² (θ / 6 - γ / (1 - x)²)` (`arXiv:2309.12752v1`, Eq. (36)). -/
theorem discriminantLambda_sub_gamma {γ θ x : ℝ} (hx : x ≠ 1) :
    discriminantLambda γ θ x - γ = x ^ 2 * (θ / 6 - γ / (1 - x) ^ 2) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  simp only [discriminantLambda]
  field_simp
  ring

/-- When `θ < 6γ` (`0 < γ`), the discriminant curve lies strictly to the left of `λ = γ` for all
sufficiently small `x ≠ 0`. -/
theorem discriminantLambda_lt_gamma_near_zero {γ θ : ℝ} (hγ : 0 < γ) (hθ : θ < 6 * γ) :
    ∃ δ > 0, ∀ x, x ≠ 0 → |x| < δ → discriminantLambda γ θ x < γ := by
  by_cases hθ0 : θ ≤ 0
  · refine ⟨1 / 2, by norm_num, fun x hx0 hx => ?_⟩
    have hx1 : x ≠ 1 := by
      intro h; subst h; norm_num at hx
    have h1x2 : 0 < (1 - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx1.symm)
    rw [← sub_neg, discriminantLambda_sub_gamma hx1]
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    have hfac : θ / 6 - γ / (1 - x) ^ 2 < 0 := by
      have : 0 < γ / (1 - x) ^ 2 := div_pos hγ h1x2
      linarith
    exact mul_neg_of_pos_of_neg hx2 hfac
  · push Not at hθ0
    refine ⟨min (1 / 2) ((6 * γ - θ) / (3 * θ)), by positivity, fun x hx0 hx => ?_⟩
    have hx_half : |x| < 1 / 2 := lt_of_lt_of_le hx (min_le_left _ _)
    have hx_bound : |x| < (6 * γ - θ) / (3 * θ) := lt_of_lt_of_le hx (min_le_right _ _)
    have hx_abs := abs_lt.mp hx_half
    have hx1 : x ≠ 1 := by linarith
    have h1x2 : 0 < (1 - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx1.symm)
    have hsq_le : (1 - x) ^ 2 < 6 * γ / θ := by
      have h1 : (1 - x) ^ 2 ≤ 1 + 3 * |x| := by
        rcases le_total 0 x with hxp | hxn
        · rw [abs_of_nonneg hxp]
          nlinarith
        · rw [abs_of_nonpos hxn]
          nlinarith
      have h2 : 3 * |x| < (6 * γ - θ) / θ := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * θ)).mp hx_bound
        rw [lt_div_iff₀ hθ0]
        linarith
      have h_id : 1 + (6 * γ - θ) / θ = 6 * γ / θ := by
        field_simp [hθ0.ne']
        ring
      linarith
    have hfac : θ / 6 - γ / (1 - x) ^ 2 < 0 := by
      rw [sub_neg, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 6) h1x2]
      have := (lt_div_iff₀ hθ0).mp hsq_le
      linarith
    rw [← sub_neg, discriminantLambda_sub_gamma hx1]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx0) hfac

/-- When `6γ < θ` (`0 < γ`), the discriminant curve lies strictly to the right of `λ = γ` for
all sufficiently small `x ≠ 0`. -/
theorem gamma_lt_discriminantLambda_near_zero {γ θ : ℝ} (hγ : 0 < γ) (hθ : 6 * γ < θ) :
    ∃ δ > 0, ∀ x, x ≠ 0 → |x| < δ → γ < discriminantLambda γ θ x := by
  have hθ0 : 0 < θ := by linarith
  refine ⟨min (1 / 2) ((θ - 6 * γ) / (2 * θ)), by positivity, fun x hx0 hx => ?_⟩
  have hx_half : |x| < 1 / 2 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx_bound : |x| < (θ - 6 * γ) / (2 * θ) := lt_of_lt_of_le hx (min_le_right _ _)
  have hx_abs := abs_lt.mp hx_half
  have hx1 : x ≠ 1 := by linarith
  have h1x2 : 0 < (1 - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx1.symm)
  have hsq_gt : 6 * γ / θ < (1 - x) ^ 2 := by
    have h1 : 1 - 2 * |x| ≤ (1 - x) ^ 2 := by
      rcases le_total 0 x with hxp | hxn
      · rw [abs_of_nonneg hxp]
        nlinarith
      · rw [abs_of_nonpos hxn]
        nlinarith
    have h2 : 2 * |x| < (θ - 6 * γ) / θ := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * θ)).mp hx_bound
      rw [lt_div_iff₀ hθ0]
      linarith
    have h_id : 1 - (θ - 6 * γ) / θ = 6 * γ / θ := by
      field_simp [hθ0.ne']
      ring
    linarith
  have hfac : 0 < θ / 6 - γ / (1 - x) ^ 2 := by
    rw [sub_pos, div_lt_div_iff₀ h1x2 (by norm_num : (0 : ℝ) < 6)]
    have := (div_lt_iff₀ hθ0).mp hsq_gt
    linarith
  rw [← sub_pos, discriminantLambda_sub_gamma hx1]
  exact mul_pos (sq_pos_of_ne_zero hx0) hfac

/-! ### Cusp Point and Concavity of the `(0, 1)` Discriminant Branch -/

/-- Derivative `λ'(x) = x (θ(1 - x)³ - 6γ) / (3(1 - x)³)` of `discriminantLambda`. -/
noncomputable def discriminantLambdaDeriv (γ θ x : ℝ) : ℝ :=
  x * (θ * (1 - x) ^ 3 - 6 * γ) / (3 * (1 - x) ^ 3)

/-- Derivative `μ'(x) = 2 (6γ - θ(1 - x)³) / (3(1 - x)³)` of `discriminantMu`. -/
noncomputable def discriminantMuDeriv (γ θ x : ℝ) : ℝ :=
  2 * (6 * γ - θ * (1 - x) ^ 3) / (3 * (1 - x) ^ 3)

theorem hasDerivAt_discriminantLambda {γ θ x : ℝ} (hx : x ≠ 1) :
    HasDerivAt (discriminantLambda γ θ) (discriminantLambdaDeriv γ θ x) x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1x2 : (1 - x) ^ 2 ≠ 0 := pow_ne_zero 2 h1x
  unfold discriminantLambda discriminantLambdaDeriv
  have hsq : HasDerivAt (fun y : ℝ => (θ / 6) * y ^ 2)
      ((θ / 6) * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (θ / 6)
  have hnum : HasDerivAt (fun y : ℝ => γ * (1 - 2 * y)) (γ * (0 - 2 * 1)) x :=
    (((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 2)).const_mul γ)
  have hden : HasDerivAt (fun y : ℝ => (1 - y) ^ 2)
      ((2 : ℕ) * (1 - x) ^ (2 - 1) * (0 - 1)) x :=
    (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).pow 2)
  convert hsq.add (hnum.div hden h1x2) using 1
  field_simp
  ring

theorem hasDerivAt_discriminantMu {γ θ x : ℝ} (hx : x ≠ 1) :
    HasDerivAt (discriminantMu γ θ) (discriminantMuDeriv γ θ x) x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1x2 : (1 - x) ^ 2 ≠ 0 := pow_ne_zero 2 h1x
  unfold discriminantMu discriminantMuDeriv
  have hnum : HasDerivAt (fun _ : ℝ => 2 * γ) 0 x := hasDerivAt_const x (2 * γ)
  have hden : HasDerivAt (fun y : ℝ => (1 - y) ^ 2)
      ((2 : ℕ) * (1 - x) ^ (2 - 1) * (0 - 1)) x :=
    (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).pow 2)
  have hlin : HasDerivAt (fun y : ℝ => (2 * θ / 3) * y) ((2 * θ / 3) * 1) x :=
    (hasDerivAt_id x).const_mul (2 * θ / 3)
  convert (hnum.div hden h1x2).sub hlin using 1
  field_simp
  ring

/-- For `x ≠ 0, 1`, the discriminant curve has a simultaneous critical point `λ'(x) = 0, μ'(x) = 0`
if and only if `θ (1 - x)³ = 6γ` (`arXiv:2309.12752v1`, Eq. (38)). -/
theorem discriminant_cusp_iff {γ θ x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    discriminantLambdaDeriv γ θ x = 0 ∧ discriminantMuDeriv γ θ x = 0 ↔
      θ * (1 - x) ^ 3 = 6 * γ := by
  have h1x3 : 3 * (1 - x) ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 (sub_ne_zero.mpr hx1.symm))
  simp only [discriminantLambdaDeriv, discriminantMuDeriv, div_eq_zero_iff, h1x3, or_false]
  constructor
  · rintro ⟨h1, _⟩
    rcases mul_eq_zero.mp h1 with rfl | h
    · exact False.elim (hx0 rfl)
    · exact sub_eq_zero.mp h
  · intro h
    refine ⟨mul_eq_zero.mpr (Or.inr (sub_eq_zero.mpr h)), ?_⟩
    rw [h]
    ring

/-- The cusp equation `θ (1 - x)³ = 6γ` admits a positive solution `x > 0` (`x ≠ 1`) if and only
if `6γ < θ` (`arXiv:2309.12752v1`). -/
theorem exists_pos_cusp_iff {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) :
    (∃ x > 0, x ≠ 1 ∧ θ * (1 - x) ^ 3 = 6 * γ) ↔ 6 * γ < θ := by
  constructor
  · rintro ⟨x, hx0, hx1, heq⟩
    have hpow_pos : 0 < (1 - x) ^ 3 := by
      have : 0 < θ * (1 - x) ^ 3 := by linarith
      exact pos_of_mul_pos_right this hθ.le
    have h1x_pos : 0 < 1 - x := (Odd.pow_pos_iff (by decide : Odd 3)).mp hpow_pos
    have h1x_lt : 1 - x < 1 := by linarith
    have hpow_lt : (1 - x) ^ 3 < 1 := pow_lt_one₀ h1x_pos.le h1x_lt (by norm_num)
    calc
      6 * γ = θ * (1 - x) ^ 3 := heq.symm
      _ < θ * 1 := mul_lt_mul_of_pos_left hpow_lt hθ
      _ = θ := mul_one θ
  · intro h6
    have hr_pos : 0 < 6 * γ / θ := div_pos (by positivity) hθ
    have hr_lt : 6 * γ / θ < 1 := (div_lt_one hθ).mpr h6
    set r : ℝ := (6 * γ / θ) ^ ((1 : ℝ) / 3)
    have hr_rpow_pos : 0 < r := Real.rpow_pos_of_pos hr_pos _
    have hr_rpow_lt : r < 1 := Real.rpow_lt_one hr_pos.le hr_lt (by norm_num)
    refine ⟨1 - r, sub_pos.mpr hr_rpow_lt, ?_, ?_⟩
    · linarith
    · have hr3 : r ^ 3 = 6 * γ / θ := by
        have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [← Real.rpow_natCast r 3, ← h3, ← Real.rpow_mul hr_pos.le]
        norm_num
      have h1sub : 1 - (1 - r) = r := by ring
      rw [h1sub, hr3]
      field_simp

/-- When `0 < γ` and `θ < 6γ`, the derivative `λ'(x)` is strictly negative on `(0, 1)`. -/
theorem discriminantLambdaDeriv_neg_of_Ioo {γ θ x : ℝ} (hγ : 0 < γ) (hθ : θ < 6 * γ)
    (hx : x ∈ Set.Ioo 0 1) :
    discriminantLambdaDeriv γ θ x < 0 := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1x3 : 0 < (1 - x) ^ 3 := pow_pos h1x 3
  have h1x3_lt : (1 - x) ^ 3 < 1 := pow_lt_one₀ h1x.le (by linarith [hx.1]) (by norm_num)
  have hnum_neg : θ * (1 - x) ^ 3 - 6 * γ < 0 := by
    by_cases hθ0 : 0 ≤ θ
    · nlinarith
    · push Not at hθ0
      have : θ * (1 - x) ^ 3 < 0 := mul_neg_of_neg_of_pos hθ0 h1x3
      linarith
  unfold discriminantLambdaDeriv
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx.1 hnum_neg) (by positivity)

/-- When `0 < γ` and `θ < 6γ`, `x ↦ discriminantLambda γ θ x` is strictly decreasing on `(0, 1)`. -/
theorem discriminantLambda_strictAntiOn_Ioo {γ θ : ℝ} (hγ : 0 < γ) (hθ : θ < 6 * γ) :
    StrictAntiOn (discriminantLambda γ θ) (Set.Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
  · intro x hx
    exact (hasDerivAt_discriminantLambda hx.2.ne).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_discriminantLambda hx.2.ne).deriv]
    exact discriminantLambdaDeriv_neg_of_Ioo hγ hθ hx

/-- Along `x ∈ (0, 1)` when `0 < γ` and `θ < 6γ`, the slope `μ'(x) / λ'(x)` equals `-2 / x`. -/
theorem discriminant_slope_eq {γ θ x : ℝ} (hγ : 0 < γ) (hθ : θ < 6 * γ)
    (hx : x ∈ Set.Ioo 0 1) :
    discriminantMuDeriv γ θ x / discriminantLambdaDeriv γ θ x = -2 / x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x3 : 3 * (1 - x) ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 (sub_ne_zero.mpr hx.2.ne.symm))
  have hlam_ne : discriminantLambdaDeriv γ θ x ≠ 0 :=
    (discriminantLambdaDeriv_neg_of_Ioo hγ hθ hx).ne
  have hfactor : θ * (1 - x) ^ 3 - 6 * γ ≠ 0 := by
    intro hzero
    apply hlam_ne
    simp [discriminantLambdaDeriv, hzero]
  simp only [discriminantMuDeriv, discriminantLambdaDeriv]
  rw [div_div_div_cancel_right₀ h1x3]
  field_simp [hfactor, hx0]
  ring

/-- Along `x ∈ (0, 1)` when `0 < γ` and `θ < 6γ`, the slope `μ'(x) / λ'(x)` increases strictly
with `x` (and hence decreases strictly with `λ(x)`). -/
theorem discriminant_slope_strictMonoOn_Ioo {γ θ : ℝ} (hγ : 0 < γ) (hθ : θ < 6 * γ) :
    StrictMonoOn (fun x => discriminantMuDeriv γ θ x / discriminantLambdaDeriv γ θ x)
      (Set.Ioo 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  dsimp only
  rw [discriminant_slope_eq hγ hθ hx₁, discriminant_slope_eq hγ hθ hx₂]
  have hdiv : 2 / x₂ < 2 / x₁ := div_lt_div_of_pos_left (by norm_num) hx₁.1 hlt
  simp only [neg_div]
  linarith

/-- Strict concavity of the `(0, 1)` branch of the discriminant curve when `0 < γ` and `θ < 6γ`:
for any distinct `x₀, x ∈ (0, 1)`, the point `(λ(x), μ(x))` lies strictly below the tangent line
at `x₀`. -/
theorem discriminant_tangent_above_on_Ioo {γ θ x₀ x : ℝ} (hγ : 0 < γ) (hθ : θ < 6 * γ)
    (hx₀ : x₀ ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1) (hne : x ≠ x₀) :
    discriminantMu γ θ x <
      discriminantMu γ θ x₀ +
        (discriminantMuDeriv γ θ x₀ / discriminantLambdaDeriv γ θ x₀) *
          (discriminantLambda γ θ x - discriminantLambda γ θ x₀) := by
  let g : ℝ → ℝ := fun y => discriminantMu γ θ y + (2 / x₀) * discriminantLambda γ θ y
  have hg_deriv : ∀ y ∈ Set.Ioo 0 1,
      HasDerivAt g (2 * (x₀ - y) * (6 * γ - θ * (1 - y) ^ 3) / (3 * x₀ * (1 - y) ^ 3)) y := by
    intro y hy
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.2.ne.symm
    have h1y3 : (1 - y) ^ 3 ≠ 0 := pow_ne_zero 3 h1y
    have hx₀0 : x₀ ≠ 0 := hx₀.1.ne'
    convert (hasDerivAt_discriminantMu hy.2.ne).add
      ((hasDerivAt_discriminantLambda hy.2.ne).const_mul (2 / x₀)) using 1
    simp only [discriminantMuDeriv, discriminantLambdaDeriv]
    field_simp
    ring
  have hpos_factor : ∀ y ∈ Set.Ioo 0 1, 0 < 6 * γ - θ * (1 - y) ^ 3 := by
    intro y hy
    have h1y : 0 < 1 - y := sub_pos.mpr hy.2
    have h1y3 : 0 < (1 - y) ^ 3 := pow_pos h1y 3
    have h1y3_lt : (1 - y) ^ 3 < 1 := pow_lt_one₀ h1y.le (by linarith [hy.1]) (by norm_num)
    by_cases hθ0 : 0 ≤ θ
    · nlinarith
    · push Not at hθ0
      have : θ * (1 - y) ^ 3 < 0 := mul_neg_of_neg_of_pos hθ0 h1y3
      linarith
  have hg_lt : g x < g x₀ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : StrictMonoOn g (Set.Icc x x₀) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc x x₀) ?_ ?_
        · intro y hy
          have hy1 : y ≠ 1 := by linarith [hy.2, hx₀.2]
          exact ((hasDerivAt_discriminantMu hy1).add
            ((hasDerivAt_discriminantLambda hy1).const_mul
              (2 / x₀))).continuousAt.continuousWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          have hy_oo : y ∈ Set.Ioo 0 1 := ⟨by linarith [hx.1, hy.1], by linarith [hy.2, hx₀.2]⟩
          rw [(hg_deriv y hy_oo).deriv]
          have h1y3 : 0 < (1 - y) ^ 3 := pow_pos (sub_pos.mpr hy_oo.2) 3
          have hnum : 0 < 2 * (x₀ - y) * (6 * γ - θ * (1 - y) ^ 3) :=
            mul_pos (mul_pos (by norm_num) (sub_pos.mpr hy.2)) (hpos_factor y hy_oo)
          exact div_pos hnum (by positivity [hx₀.1])
      exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    · have hanti : StrictAntiOn g (Set.Icc x₀ x) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc x₀ x) ?_ ?_
        · intro y hy
          have hy1 : y ≠ 1 := by linarith [hy.2, hx.2]
          exact ((hasDerivAt_discriminantMu hy1).add
            ((hasDerivAt_discriminantLambda hy1).const_mul
              (2 / x₀))).continuousAt.continuousWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          have hy_oo : y ∈ Set.Ioo 0 1 := ⟨by linarith [hx₀.1, hy.1], by linarith [hy.2, hx.2]⟩
          rw [(hg_deriv y hy_oo).deriv]
          have h1y3 : 0 < (1 - y) ^ 3 := pow_pos (sub_pos.mpr hy_oo.2) 3
          have hnum : 2 * (x₀ - y) * (6 * γ - θ * (1 - y) ^ 3) < 0 :=
            mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hy.1))
              (hpos_factor y hy_oo)
          exact div_neg_of_neg_of_pos hnum (by positivity [hx₀.1])
      exact hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
  rw [discriminant_slope_eq hγ hθ hx₀]
  dsimp [g] at hg_lt
  linarith [show (-2 / x₀) * (discriminantLambda γ θ x - discriminantLambda γ θ x₀) =
      (2 / x₀) * discriminantLambda γ θ x₀ - (2 / x₀) * discriminantLambda γ θ x by ring]

/-! ### Tangential Property and Non-Existence of Three Positive Roots for `θ < 6γ` -/

/-- Tangential property (`arXiv:2309.12752v1`, Section 3.2): for `x ≠ 1`, `x` is a root of the
cubic steady-state factor at `(λ₀, μ₀)` if and only if `(λ₀, μ₀)` lies on the tangent line to
the discriminant curve at parameter `x`. -/
theorem tangent_line_iff_cubic_root {γ lam₀ μ₀ θ x : ℝ} (hx : x ≠ 1) :
    threeSimplexCubicFactor γ lam₀ μ₀ θ x = 0 ↔
      (x - 1) * (lam₀ - discriminantLambda γ θ x) +
        (1 / 2) * (x ^ 2 - x) * (μ₀ - discriminantMu γ θ x) = 0 := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1x2 : (1 - x) ^ 2 ≠ 0 := pow_ne_zero 2 h1x
  have hid : (x - 1) * (lam₀ - discriminantLambda γ θ x) +
      (1 / 2) * (x ^ 2 - x) * (μ₀ - discriminantMu γ θ x) =
      -threeSimplexCubicFactor γ lam₀ μ₀ θ x := by
    simp only [threeSimplexCubicFactor, discriminantLambda, discriminantMu]
    field_simp
    ring
  rw [hid, neg_eq_zero]

/-- Orthogonality of the tangent vector `(λ'(x), μ'(x))` to the normal `(x - 1, (x² - x)/2)`
of the tangent line along the discriminant curve. -/
theorem discriminant_normal_orthogonal {γ θ x : ℝ} (hx : x ≠ 1) :
    (x - 1) * discriminantLambdaDeriv γ θ x +
      (1 / 2) * (x ^ 2 - x) * discriminantMuDeriv γ θ x = 0 := by
  have h1x3 : 3 * (1 - x) ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 (sub_ne_zero.mpr hx.symm))
  simp only [discriminantLambdaDeriv, discriminantMuDeriv]
  field_simp
  ring

/-- Factorization of `threeSimplexCubicFactor` over three distinct roots `x₁, x₂, x₃` when
`θ ≠ 0`. -/
theorem threeSimplexCubicFactor_eq_vieta_poly {γ lam μ θ x₁ x₂ x₃ : ℝ} (hθ : θ ≠ 0)
    (hr₁ : threeSimplexCubicFactor γ lam μ θ x₁ = 0)
    (hr₂ : threeSimplexCubicFactor γ lam μ θ x₂ = 0)
    (hr₃ : threeSimplexCubicFactor γ lam μ θ x₃ = 0)
    (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃) (x : ℝ) :
    threeSimplexCubicFactor γ lam μ θ x = -(θ / 6) * (x - x₁) * (x - x₂) * (x - x₃) := by
  have h12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx₁₂
  have h13 : x₁ - x₃ ≠ 0 := sub_ne_zero.mpr hx₁₃
  have h23 : x₂ - x₃ ≠ 0 := sub_ne_zero.mpr hx₂₃
  have h_diff12 : (μ / 2 - lam) + (θ / 6 - μ / 2) * (x₁ + x₂) -
      (θ / 6) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) = 0 := by
    have hsub :
        threeSimplexCubicFactor γ lam μ θ x₁ - threeSimplexCubicFactor γ lam μ θ x₂ = 0 := by
      linarith
    have hfac : threeSimplexCubicFactor γ lam μ θ x₁ - threeSimplexCubicFactor γ lam μ θ x₂ =
        (x₁ - x₂) * ((μ / 2 - lam) + (θ / 6 - μ / 2) * (x₁ + x₂) -
          (θ / 6) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2)) := by
      simp only [threeSimplexCubicFactor]
      ring
    exact (mul_eq_zero.mp (hfac ▸ hsub)).resolve_left h12
  have h_diff13 : (μ / 2 - lam) + (θ / 6 - μ / 2) * (x₁ + x₃) -
      (θ / 6) * (x₁ ^ 2 + x₁ * x₃ + x₃ ^ 2) = 0 := by
    have hsub :
        threeSimplexCubicFactor γ lam μ θ x₁ - threeSimplexCubicFactor γ lam μ θ x₃ = 0 := by
      linarith
    have hfac : threeSimplexCubicFactor γ lam μ θ x₁ - threeSimplexCubicFactor γ lam μ θ x₃ =
        (x₁ - x₃) * ((μ / 2 - lam) + (θ / 6 - μ / 2) * (x₁ + x₃) -
          (θ / 6) * (x₁ ^ 2 + x₁ * x₃ + x₃ ^ 2)) := by
      simp only [threeSimplexCubicFactor]
      ring
    exact (mul_eq_zero.mp (hfac ▸ hsub)).resolve_left h13
  have h_sum : (θ / 6 - μ / 2) - (θ / 6) * (x₁ + x₂ + x₃) = 0 := by
    have hfac :
        ((μ / 2 - lam) + (θ / 6 - μ / 2) * (x₁ + x₂) - (θ / 6) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2)) -
        ((μ / 2 - lam) + (θ / 6 - μ / 2) * (x₁ + x₃) - (θ / 6) * (x₁ ^ 2 + x₁ * x₃ + x₃ ^ 2)) =
        (x₂ - x₃) * ((θ / 6 - μ / 2) - (θ / 6) * (x₁ + x₂ + x₃)) := by ring
    have h0 : (x₂ - x₃) * ((θ / 6 - μ / 2) - (θ / 6) * (x₁ + x₂ + x₃)) = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left h23
  have h_c2 : θ / 6 - μ / 2 = (θ / 6) * (x₁ + x₂ + x₃) := sub_eq_zero.mp h_sum
  have h_c1 : μ / 2 - lam = -(θ / 6) * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) := by
    linear_combination h_diff12 - (x₁ + x₂) * h_sum
  have h_c0 : lam - γ = (θ / 6) * (x₁ * x₂ * x₃) := by
    simp only [threeSimplexCubicFactor] at hr₁
    linear_combination hr₁ - x₁ * h_diff12 + (x₁ * x₂) * h_sum
  have _ := hθ
  simp only [threeSimplexCubicFactor]
  rw [h_c0, h_c1, h_c2]
  ring

/-- Vieta's formulas for three distinct roots `x₁, x₂, x₃` of `threeSimplexCubicFactor` when
`θ ≠ 0`. -/
theorem threeSimplexCubicFactor_vieta {γ lam μ θ x₁ x₂ x₃ : ℝ} (hθ : θ ≠ 0)
    (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃)
    (hr₁ : threeSimplexCubicFactor γ lam μ θ x₁ = 0)
    (hr₂ : threeSimplexCubicFactor γ lam μ θ x₂ = 0)
    (hr₃ : threeSimplexCubicFactor γ lam μ θ x₃ = 0) :
    x₁ + x₂ + x₃ = 1 - 3 * μ / θ ∧
      x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = (6 * lam - 3 * μ) / θ ∧
      x₁ * x₂ * x₃ = 6 * (lam - γ) / θ := by
  have hpoly := threeSimplexCubicFactor_eq_vieta_poly hθ hr₁ hr₂ hr₃ hx₁₂ hx₁₃ hx₂₃
  have h0 := hpoly 0
  have h1 := hpoly 1
  have hm1 := hpoly (-1)
  simp only [threeSimplexCubicFactor] at h0 h1 hm1
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hθ
    linarith [show θ * (1 - 3 * μ / θ) = θ - 3 * μ by field_simp]
  · apply mul_left_cancel₀ hθ
    linarith [show θ * ((6 * lam - 3 * μ) / θ) = 6 * lam - 3 * μ by field_simp]
  · apply mul_left_cancel₀ hθ
    linarith [show θ * (6 * (lam - γ) / θ) = 6 * (lam - γ) by field_simp]

/-- When `0 < γ`, `0 < θ`, `θ < 6γ`, and `0 ≤ μ₀` (positive parameter quadrant), the cubic
steady-state factor cannot have three distinct positive roots `0 < x₁ < x₂ < x₃`. -/
theorem at_most_two_pos_roots_of_lt_six_mul {γ lam₀ μ₀ θ x₁ x₂ x₃ : ℝ}
    (_hγ : 0 < γ) (hθ0 : 0 < θ) (hθ : θ < 6 * γ) (hμ₀ : 0 ≤ μ₀)
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    ¬ (threeSimplexCubicFactor γ lam₀ μ₀ θ x₁ = 0 ∧
        threeSimplexCubicFactor γ lam₀ μ₀ θ x₂ = 0 ∧
        threeSimplexCubicFactor γ lam₀ μ₀ θ x₃ = 0) := by
  rintro ⟨hr₁, hr₂, hr₃⟩
  have hpoly1 := threeSimplexCubicFactor_eq_vieta_poly hθ0.ne' hr₁ hr₂ hr₃
    hx₁₂.ne (hx₁₂.trans hx₂₃).ne hx₂₃.ne 1
  have hvieta := threeSimplexCubicFactor_vieta hθ0.ne'
    hx₁₂.ne (hx₁₂.trans hx₂₃).ne hx₂₃.ne hr₁ hr₂ hr₃
  have hsum_le : x₁ + x₂ + x₃ ≤ 1 := by
    rw [hvieta.1]
    have : 0 ≤ 3 * μ₀ / θ := div_nonneg (by positivity) hθ0.le
    linarith
  have hx₃_lt : x₃ < 1 := by linarith
  have h1x₁ : 0 < 1 - x₁ := by linarith
  have h1x₂ : 0 < 1 - x₂ := by linarith
  have h1x₃ : 0 < 1 - x₃ := by linarith
  have hval1 : threeSimplexCubicFactor γ lam₀ μ₀ θ 1 = -γ := by
    simp only [threeSimplexCubicFactor]
    ring
  rw [hval1] at hpoly1
  have hprod_pos : 0 < (θ / 6) * (1 - x₁) * (1 - x₂) * (1 - x₃) := by positivity
  have hprod_le : (θ / 6) * (1 - x₁) * (1 - x₂) * (1 - x₃) ≤ θ / 6 := by
    have hx₂ : 0 < x₂ := hx₁.trans hx₁₂
    have hx₃ : 0 < x₃ := hx₂.trans hx₂₃
    have h1 : (θ / 6) * (1 - x₁) ≤ θ / 6 := mul_le_of_le_one_right (by positivity) (by linarith)
    have h2 : (θ / 6) * (1 - x₁) * (1 - x₂) ≤ (θ / 6) * (1 - x₁) :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    have h3 : (θ / 6) * (1 - x₁) * (1 - x₂) * (1 - x₃) ≤ (θ / 6) * (1 - x₁) * (1 - x₂) :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    linarith
  have hγ_eq : γ = (θ / 6) * (1 - x₁) * (1 - x₂) * (1 - x₃) := by
    calc
      γ = -(-γ) := by ring
      _ = -(-(θ / 6) * (1 - x₁) * (1 - x₂) * (1 - x₃)) := by rw [hpoly1]
      _ = (θ / 6) * (1 - x₁) * (1 - x₂) * (1 - x₃) := by ring
  have h6γ : 6 * γ ≤ θ := by linarith [hprod_le, hγ_eq]
  linarith [hθ, h6γ]

/-! ### Descartes' Rule of Signs Necessary Condition -/

/-- Equivalence between the alternating-sign condition on the cubic coefficients and the
parameter inequalities `θ > 3μ`, `μ < 2λ`, `λ > γ` (`arXiv:2309.12752v1`, Eq. (39)). -/
theorem descartes_sign_changes_iff (γ lam μ θ : ℝ) :
    (θ / 6 - μ / 2 > 0 ∧ μ / 2 - lam < 0 ∧ lam - γ > 0) ↔
      (θ > 3 * μ ∧ μ < 2 * lam ∧ lam > γ) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Any cubic `threeSimplexCubicFactor γ lam μ θ` (`0 < θ`) with three distinct positive roots
`0 < x₁ < x₂ < x₃` necessarily satisfies `3μ < θ`, `μ < 2λ`, and `γ < lam`. -/
theorem three_pos_roots_necessary_conditions {γ lam μ θ x₁ x₂ x₃ : ℝ} (hθ : 0 < θ)
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃)
    (hr₁ : threeSimplexCubicFactor γ lam μ θ x₁ = 0)
    (hr₂ : threeSimplexCubicFactor γ lam μ θ x₂ = 0)
    (hr₃ : threeSimplexCubicFactor γ lam μ θ x₃ = 0) :
    3 * μ < θ ∧ μ < 2 * lam ∧ γ < lam := by
  have hvieta := threeSimplexCubicFactor_vieta hθ.ne'
    hx₁₂.ne (hx₁₂.trans hx₂₃).ne hx₂₃.ne hr₁ hr₂ hr₃
  have hx₂ : 0 < x₂ := hx₁.trans hx₁₂
  have hx₃ : 0 < x₃ := hx₂.trans hx₂₃
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 0 < 1 - 3 * μ / θ := by linarith [hvieta.1]
    have := (mul_lt_mul_iff_of_pos_left hθ).mpr (sub_pos.mp h1)
    rw [mul_one, mul_div_cancel₀ _ hθ.ne'] at this
    exact this
  · have h2 : 0 < (6 * lam - 3 * μ) / θ := by
      rw [← hvieta.2.1]
      positivity
    have := (div_pos_iff_of_pos_right hθ).mp h2
    linarith
  · have h3 : 0 < 6 * (lam - γ) / θ := by
      rw [← hvieta.2.2]
      positivity
    have := (div_pos_iff_of_pos_right hθ).mp h3
    linarith

end Papers.arxiv_2309_12752
