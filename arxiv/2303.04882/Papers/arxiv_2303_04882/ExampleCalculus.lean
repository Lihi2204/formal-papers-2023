module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. S. C. Prentice, "Determining the Rolle function in Hermite interpolatory approximation by
solving an appropriate differential equation", arXiv:2303.04882 (2023-03-08),
https://arxiv.org/abs/2303.04882v1 (DOI: 10.17654/0972087126094; Far East J. Math. Sci. 143(5),
2026, 1623-1633). Original work copyright (c) 2023 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Example Functions, Exact Calculus Identities, and Integrals (`arXiv:2303.04882`)

Definitions, exact symbolic calculus identities, exact definite integrals, and monotonicity of
$f(x) = e^x \sin x$ on $[0, 3\pi/2]$ for Prentice's Section 4 and Section 5 example.

## Main declarations

- **Section 4 example objects**:
  `Papers.arxiv_2303_04882.exampleF`, `Papers.arxiv_2303_04882.exampleX1`,
  `Papers.arxiv_2303_04882.exampleA`, `Papers.arxiv_2303_04882.exampleB`,
  `Papers.arxiv_2303_04882.exampleC`, `Papers.arxiv_2303_04882.exampleD`,
  `Papers.arxiv_2303_04882.exampleH3Poly`, `Papers.arxiv_2303_04882.exampleH3`,
  `Papers.arxiv_2303_04882.examplePolyA`, `Papers.arxiv_2303_04882.examplePolyB`,
  `Papers.arxiv_2303_04882.exampleDelta`, `Papers.arxiv_2303_04882.exampleTargetRatio`.
- **Exact calculus and integral identities**:
  `Papers.arxiv_2303_04882.contDiff_exampleF`,
  `Papers.arxiv_2303_04882.hasDerivAt_exampleF`,
  `Papers.arxiv_2303_04882.iteratedDeriv_one_exampleF`,
  `Papers.arxiv_2303_04882.iteratedDeriv_two_exampleF`,
  `Papers.arxiv_2303_04882.iteratedDeriv_three_exampleF`,
  `Papers.arxiv_2303_04882.iteratedDeriv_four_exampleF`,
  `Papers.arxiv_2303_04882.iteratedDeriv_five_exampleF`,
  `Papers.arxiv_2303_04882.iteratedDeriv_eight_exampleF`,
  `Papers.arxiv_2303_04882.exampleH3_interp_left`,
  `Papers.arxiv_2303_04882.exampleH3_interp_right`,
  `Papers.arxiv_2303_04882.exampleH3_deriv_left`,
  `Papers.arxiv_2303_04882.exampleH3_deriv_right`,
  `Papers.arxiv_2303_04882.hasDerivAt_examplePolyB`,
  `Papers.arxiv_2303_04882.integral_exampleF_eq`,
  `Papers.arxiv_2303_04882.integral_exampleH3_eq`,
  `Papers.arxiv_2303_04882.integral_exampleH3_eq_simplified`,
  `Papers.arxiv_2303_04882.integral_examplePolyB_eq`,
  `Papers.arxiv_2303_04882.strictMonoOn_exampleF_Icc_left`,
  `Papers.arxiv_2303_04882.strictAntiOn_exampleF_Icc_right`.

## Source correspondence

- `arXiv:2303.04882` (2023-03-08), Section 4 & Section 5:
  `Hermite_Rolle_Function_arXiv.tex`, lines 135--368.

## Formalization Notes

None (note: line 145 prints $c^x$ for the linear term $cx$, corrected in lines 180 and 188).
-/

public section

namespace Papers.arxiv_2303_04882

open scoped Polynomial

/-! ### Section 4 Example Definitions -/

/-- Target function $f(x) = e^x \sin x$ from Section 4. -/
noncomputable def exampleF (x : ℝ) : ℝ :=
  Real.exp x * Real.sin x

theorem exampleF_def : exampleF = fun x ↦ Real.exp x * Real.sin x := by rfl

@[simp, grind =]
theorem exampleF_apply (x : ℝ) : exampleF x = Real.exp x * Real.sin x := by rfl

/-- Right interpolation node $x_1 = 3\pi / 2$. -/
noncomputable def exampleX1 : ℝ :=
  3 * Real.pi / 2

theorem exampleX1_def : exampleX1 = 3 * Real.pi / 2 := by rfl

/-- Exact cubic Hermite coefficient $a$ matching $f$ and $f'$ at $0$ and $3\pi/2$. -/
noncomputable def exampleA : ℝ :=
  ((2 - exampleX1) * Real.exp exampleX1 + exampleX1) / exampleX1 ^ 3

theorem exampleA_def :
    exampleA = ((2 - exampleX1) * Real.exp exampleX1 + exampleX1) / exampleX1 ^ 3 := by rfl

/-- Exact quadratic Hermite coefficient $b$ matching $f$ and $f'$ at $0$ and $3\pi/2$. -/
noncomputable def exampleB : ℝ :=
  ((exampleX1 - 3) * Real.exp exampleX1 - 2 * exampleX1) / exampleX1 ^ 2

theorem exampleB_def :
    exampleB = ((exampleX1 - 3) * Real.exp exampleX1 - 2 * exampleX1) / exampleX1 ^ 2 := by rfl

/-- Linear Hermite coefficient $c = 1$. -/
def exampleC : ℝ := 1

theorem exampleC_def : exampleC = 1 := by rfl

/-- Constant Hermite coefficient $d = 0$. -/
def exampleD : ℝ := 0

theorem exampleD_def : exampleD = 0 := by rfl

/-- Cubic Hermite interpolant $H_3(X) = a X^3 + b X^2 + X$ as a polynomial in $\mathbb{R}[X]$. -/
noncomputable def exampleH3Poly : ℝ[X] :=
  Polynomial.C exampleA * Polynomial.X ^ 3 + Polynomial.C exampleB * Polynomial.X ^ 2 +
    Polynomial.X

theorem exampleH3Poly_def :
    exampleH3Poly =
      Polynomial.C exampleA * Polynomial.X ^ 3 + Polynomial.C exampleB * Polynomial.X ^ 2 +
        Polynomial.X := by rfl

/-- Cubic Hermite interpolant $H_3(x) = a x^3 + b x^2 + x$ as a real function. -/
noncomputable def exampleH3 (x : ℝ) : ℝ :=
  exampleA * x ^ 3 + exampleB * x ^ 2 + x

theorem exampleH3_def : exampleH3 = fun x ↦ exampleA * x ^ 3 + exampleB * x ^ 2 + x := by rfl

@[simp, grind =]
theorem exampleH3_apply (x : ℝ) : exampleH3 x = exampleA * x ^ 3 + exampleB * x ^ 2 + x := by rfl

/-- Auxiliary polynomial $A(x) = 4 x^3 - 9\pi x^2 + \frac{9\pi^2}{2} x = B'(x)$. -/
noncomputable def examplePolyA (x : ℝ) : ℝ :=
  4 * x ^ 3 - 9 * Real.pi * x ^ 2 + 9 * Real.pi ^ 2 / 2 * x

theorem examplePolyA_def :
    examplePolyA = fun x ↦ 4 * x ^ 3 - 9 * Real.pi * x ^ 2 + 9 * Real.pi ^ 2 / 2 * x := by rfl

@[simp, grind =]
theorem examplePolyA_apply (x : ℝ) :
    examplePolyA x = 4 * x ^ 3 - 9 * Real.pi * x ^ 2 + 9 * Real.pi ^ 2 / 2 * x := by rfl

/-- Node squared product $B(x) = x^4 - 3\pi x^3 + \frac{9\pi^2}{4} x^2 = x^2(x - 3\pi/2)^2$. -/
noncomputable def examplePolyB (x : ℝ) : ℝ :=
  x ^ 4 - 3 * Real.pi * x ^ 3 + 9 * Real.pi ^ 2 / 4 * x ^ 2

theorem examplePolyB_def :
    examplePolyB = fun x ↦ x ^ 4 - 3 * Real.pi * x ^ 3 + 9 * Real.pi ^ 2 / 4 * x ^ 2 := by rfl

@[simp, grind =]
theorem examplePolyB_apply (x : ℝ) :
    examplePolyB x = x ^ 4 - 3 * Real.pi * x ^ 3 + 9 * Real.pi ^ 2 / 4 * x ^ 2 := by rfl

/-- Pointwise Hermite interpolation error $\Delta(x \mid H_3) = f(x) - H_3(x)$. -/
noncomputable def exampleDelta (x : ℝ) : ℝ :=
  exampleF x - exampleH3 x

theorem exampleDelta_def : exampleDelta = fun x ↦ exampleF x - exampleH3 x := by rfl

@[simp, grind =]
theorem exampleDelta_apply (x : ℝ) : exampleDelta x = exampleF x - exampleH3 x := by rfl

/-- Target value $-6\,\Delta(x) / B(x)$ matched by $e^\xi \sin \xi$ for the Rolle function. -/
noncomputable def exampleTargetRatio (x : ℝ) : ℝ :=
  -6 * exampleDelta x / examplePolyB x

theorem exampleTargetRatio_def :
    exampleTargetRatio = fun x ↦ -6 * exampleDelta x / examplePolyB x := by rfl

@[simp, grind =]
theorem exampleTargetRatio_apply (x : ℝ) :
    exampleTargetRatio x = -6 * exampleDelta x / examplePolyB x := by rfl

theorem exampleH3Poly_eval (x : ℝ) : exampleH3Poly.eval x = exampleH3 x := by
  simp [exampleH3Poly_def, exampleH3_apply]

theorem exampleH3_eq_coeffs (x : ℝ) :
    exampleH3 x = exampleA * x ^ 3 + exampleB * x ^ 2 + exampleC * x + exampleD := by
  simp [exampleH3_apply, exampleC_def, exampleD_def]

/-! ### Exact Calculus and Algebraic Identities -/

/-- `exampleF` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_exampleF : ContDiff ℝ ⊤ exampleF := by
  rw [exampleF_def]
  exact Real.contDiff_exp.mul Real.contDiff_sin

/-- First derivative of `exampleF`: $f'(x) = e^x (\sin x + \cos x)$. -/
theorem hasDerivAt_exampleF (x : ℝ) :
    HasDerivAt exampleF (Real.exp x * (Real.sin x + Real.cos x)) x := by
  rw [exampleF_def]
  have h := (Real.hasDerivAt_exp x).fun_mul (Real.hasDerivAt_sin x)
  convert h using 1
  ring

/-- First iterated derivative of `exampleF`. -/
theorem iteratedDeriv_one_exampleF (x : ℝ) :
    iteratedDeriv 1 exampleF x = Real.exp x * (Real.sin x + Real.cos x) := by
  rw [iteratedDeriv_one]
  exact (hasDerivAt_exampleF x).deriv

/-- Second iterated derivative of `exampleF`: $f''(x) = 2 e^x \cos x$. -/
theorem iteratedDeriv_two_exampleF (x : ℝ) :
    iteratedDeriv 2 exampleF x = 2 * Real.exp x * Real.cos x := by
  rw [iteratedDeriv_succ]
  have hfn : iteratedDeriv 1 exampleF = fun t ↦ Real.exp t * (Real.sin t + Real.cos t) :=
    funext iteratedDeriv_one_exampleF
  rw [hfn]
  have hd : HasDerivAt (fun t ↦ Real.exp t * (Real.sin t + Real.cos t))
      (2 * Real.exp x * Real.cos x) x := by
    have h := (Real.hasDerivAt_exp x).fun_mul
      ((Real.hasDerivAt_sin x).fun_add (Real.hasDerivAt_cos x))
    convert h using 1
    ring
  exact hd.deriv

/-- Third iterated derivative of `exampleF`: $f'''(x) = 2 e^x (\cos x - \sin x)$. -/
theorem iteratedDeriv_three_exampleF (x : ℝ) :
    iteratedDeriv 3 exampleF x = 2 * Real.exp x * (Real.cos x - Real.sin x) := by
  rw [iteratedDeriv_succ]
  have hfn : iteratedDeriv 2 exampleF = fun t ↦ 2 * Real.exp t * Real.cos t :=
    funext iteratedDeriv_two_exampleF
  rw [hfn]
  have hd : HasDerivAt (fun t ↦ 2 * Real.exp t * Real.cos t)
      (2 * Real.exp x * (Real.cos x - Real.sin x)) x := by
    have h := ((Real.hasDerivAt_exp x).const_mul 2).fun_mul (Real.hasDerivAt_cos x)
    convert h using 1
    ring
  exact hd.deriv

/-- Fourth iterated derivative of `exampleF`: $f^{(4)}(x) = -4 e^x \sin x$. -/
theorem iteratedDeriv_four_exampleF (x : ℝ) :
    iteratedDeriv 4 exampleF x = -4 * Real.exp x * Real.sin x := by
  rw [iteratedDeriv_succ]
  have hfn : iteratedDeriv 3 exampleF = fun t ↦ 2 * Real.exp t * (Real.cos t - Real.sin t) :=
    funext iteratedDeriv_three_exampleF
  rw [hfn]
  have hd : HasDerivAt (fun t ↦ 2 * Real.exp t * (Real.cos t - Real.sin t))
      (-4 * Real.exp x * Real.sin x) x := by
    have h := ((Real.hasDerivAt_exp x).const_mul 2).fun_mul
      ((Real.hasDerivAt_cos x).fun_sub (Real.hasDerivAt_sin x))
    convert h using 1
    ring
  exact hd.deriv

/-- Fifth iterated derivative of `exampleF`: $f^{(5)}(x) = -4 e^x (\sin x + \cos x)$. -/
theorem iteratedDeriv_five_exampleF (x : ℝ) :
    iteratedDeriv 5 exampleF x = -4 * Real.exp x * (Real.sin x + Real.cos x) := by
  rw [iteratedDeriv_succ]
  have hfn : iteratedDeriv 4 exampleF = fun t ↦ -4 * Real.exp t * Real.sin t :=
    funext iteratedDeriv_four_exampleF
  rw [hfn]
  have hd : HasDerivAt (fun t ↦ -4 * Real.exp t * Real.sin t)
      (-4 * Real.exp x * (Real.sin x + Real.cos x)) x := by
    have h := ((Real.hasDerivAt_exp x).const_mul (-4)).fun_mul (Real.hasDerivAt_sin x)
    convert h using 1
    ring
  exact hd.deriv

/-- Eighth iterated derivative of `exampleF`: $f^{(8)}(x) = 16 e^x \sin x$. -/
theorem iteratedDeriv_eight_exampleF (x : ℝ) :
    iteratedDeriv 8 exampleF x = 16 * Real.exp x * Real.sin x := by
  have h4 : iteratedDeriv 4 exampleF = fun t ↦ (-4 : ℝ) * exampleF t := by
    ext t
    rw [iteratedDeriv_four_exampleF, exampleF_apply]
    ring
  have h4it : deriv^[4] exampleF = fun t ↦ (-4 : ℝ) * exampleF t := by
    rw [← iteratedDeriv_eq_iterate]
    exact h4
  rw [show (8 : ℕ) = 4 + 4 by rfl, iteratedDeriv_eq_iterate, Function.iterate_add_apply, h4it,
    ← iteratedDeriv_eq_iterate]
  simp_rw [iteratedDeriv_const_mul_field]
  rw [h4]
  simp only [exampleF_apply]
  ring

theorem exampleX1_pos : 0 < exampleX1 := by
  rw [exampleX1_def]
  positivity

theorem exampleX1_ne_zero : exampleX1 ≠ 0 := exampleX1_pos.ne'

@[simp]
theorem sin_exampleX1 : Real.sin exampleX1 = -1 := by
  rw [exampleX1_def, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]

@[simp]
theorem cos_exampleX1 : Real.cos exampleX1 = 0 := by
  rw [exampleX1_def, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
    Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

/-- Derivative of `exampleH3`. -/
theorem hasDerivAt_exampleH3 (x : ℝ) :
    HasDerivAt exampleH3 (3 * exampleA * x ^ 2 + 2 * exampleB * x + 1) x := by
  rw [exampleH3_def]
  have h1 : HasDerivAt (fun t ↦ exampleA * t ^ 3) (3 * exampleA * x ^ 2) x := by
    convert ((hasDerivAt_pow 3 x).const_mul exampleA) using 1
    ring
  have h2 : HasDerivAt (fun t ↦ exampleB * t ^ 2) (2 * exampleB * x) x := by
    convert ((hasDerivAt_pow 2 x).const_mul exampleB) using 1
    ring
  exact (h1.fun_add h2).fun_add (hasDerivAt_id x)

/-- Left value interpolation: $H_3(0) = f(0)$. -/
theorem exampleH3_interp_left : exampleH3 0 = exampleF 0 := by
  simp

/-- Right value interpolation: $H_3(3\pi/2) = f(3\pi/2)$. -/
theorem exampleH3_interp_right : exampleH3 exampleX1 = exampleF exampleX1 := by
  have hx := exampleX1_ne_zero
  simp only [exampleH3_apply, exampleF_apply, sin_exampleX1, mul_neg, mul_one]
  rw [exampleA_def, exampleB_def]
  field_simp [hx]
  ring

/-- Left derivative interpolation: $H_3'(0) = f'(0)$. -/
theorem exampleH3_deriv_left : deriv exampleH3 0 = deriv exampleF 0 := by
  rw [(hasDerivAt_exampleH3 0).deriv, (hasDerivAt_exampleF 0).deriv]
  simp

/-- Right derivative interpolation: $H_3'(3\pi/2) = f'(3\pi/2)$. -/
theorem exampleH3_deriv_right : deriv exampleH3 exampleX1 = deriv exampleF exampleX1 := by
  have hx := exampleX1_ne_zero
  rw [(hasDerivAt_exampleH3 exampleX1).deriv, (hasDerivAt_exampleF exampleX1).deriv]
  simp only [sin_exampleX1, cos_exampleX1, add_zero, mul_neg, mul_one]
  rw [exampleA_def, exampleB_def]
  field_simp [hx]
  ring

/-- Factored form $B(x) = x^2 (x - x_1)^2$. -/
theorem examplePolyB_eq (x : ℝ) : examplePolyB x = x ^ 2 * (x - exampleX1) ^ 2 := by
  rw [examplePolyB_apply, exampleX1_def]
  ring

/-- Derivative relation $B'(x) = A(x)$. -/
theorem hasDerivAt_examplePolyB (x : ℝ) : HasDerivAt examplePolyB (examplePolyA x) x := by
  rw [examplePolyB_def, examplePolyA_apply]
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
    convert hasDerivAt_pow 4 x using 1
  have h2 : HasDerivAt (fun t : ℝ ↦ 3 * Real.pi * t ^ 3) (9 * Real.pi * x ^ 2) x := by
    convert (hasDerivAt_pow 3 x).const_mul (3 * Real.pi) using 1
    ring
  have h3 : HasDerivAt (fun t ↦ 9 * Real.pi ^ 2 / 4 * t ^ 2) (9 * Real.pi ^ 2 / 2 * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (9 * Real.pi ^ 2 / 4) using 1
    ring
  exact (h1.fun_sub h2).fun_add h3

theorem examplePolyA_zero : examplePolyA 0 = 0 := by simp

theorem examplePolyA_right : examplePolyA exampleX1 = 0 := by
  rw [examplePolyA_apply, exampleX1_def]
  ring

theorem examplePolyB_zero : examplePolyB 0 = 0 := by simp

theorem examplePolyB_right : examplePolyB exampleX1 = 0 := by
  rw [examplePolyB_eq, sub_self]
  simp

theorem examplePolyB_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 exampleX1) :
    0 < examplePolyB x := by
  rw [examplePolyB_eq]
  exact mul_pos (sq_pos_of_pos hx.1) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne))

theorem exampleTargetRatio_mul_examplePolyB {x : ℝ} (hx : x ∈ Set.Ioo 0 exampleX1) :
    exampleTargetRatio x * examplePolyB x = -6 * exampleDelta x := by
  rw [exampleTargetRatio_apply, div_mul_cancel₀ _ (examplePolyB_pos_of_mem_Ioo hx).ne']

/-- Exact relation between $\Delta(x)$ and $f^{(4)}(\xi)/24 \cdot B(x)$ when
$f(\xi) = \mathrm{exampleTargetRatio}(x)$. -/
theorem exampleDelta_eq_rolle_rhs {x ξ : ℝ} (hx : x ∈ Set.Ioo 0 exampleX1)
    (hξ : exampleF ξ = exampleTargetRatio x) :
    exampleDelta x = iteratedDeriv 4 exampleF ξ / 24 * examplePolyB x := by
  rw [iteratedDeriv_four_exampleF, show -4 * Real.exp ξ * Real.sin ξ = -4 * exampleF ξ by
    rw [exampleF_apply]; ring, hξ]
  have hm := exampleTargetRatio_mul_examplePolyB hx
  linarith

/-- Exact integral of $f(x) = e^x \sin x$ on $[0, 3\pi/2]$. -/
theorem integral_exampleF_eq :
    ∫ x in (0 : ℝ)..exampleX1, exampleF x = (1 - Real.exp exampleX1) / 2 := by
  let F : ℝ → ℝ := fun x ↦ Real.exp x * (Real.sin x - Real.cos x) / 2
  have hderiv : ∀ x ∈ Set.uIcc 0 exampleX1, HasDerivAt F (exampleF x) x := fun x _ ↦ by
    have h := ((Real.hasDerivAt_exp x).fun_mul
      ((Real.hasDerivAt_sin x).fun_sub (Real.hasDerivAt_cos x))).div_const 2
    convert h using 1
    rw [exampleF_apply]
    ring
  have hint : IntervalIntegrable exampleF MeasureTheory.volume 0 exampleX1 :=
    (contDiff_exampleF.continuous).intervalIntegrable 0 exampleX1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, Real.exp_zero, Real.sin_zero, Real.cos_zero, sin_exampleX1, cos_exampleX1]
  ring

/-- Exact integral of $H_3(x)$ on $[0, 3\pi/2]$ in terms of $a, b, x_1$. -/
theorem integral_exampleH3_eq :
    ∫ x in (0 : ℝ)..exampleX1, exampleH3 x =
      exampleA * exampleX1 ^ 4 / 4 + exampleB * exampleX1 ^ 3 / 3 + exampleX1 ^ 2 / 2 := by
  let G : ℝ → ℝ := fun x ↦ exampleA * x ^ 4 / 4 + exampleB * x ^ 3 / 3 + x ^ 2 / 2
  have hderiv : ∀ x ∈ Set.uIcc 0 exampleX1, HasDerivAt G (exampleH3 x) x := fun x _ ↦ by
    have h1 := ((hasDerivAt_pow 4 x).const_mul exampleA).div_const 4
    have h2 := ((hasDerivAt_pow 3 x).const_mul exampleB).div_const 3
    have h3 := (hasDerivAt_pow 2 x).div_const 2
    have h := (h1.fun_add h2).fun_add h3
    convert h using 1
    rw [exampleH3_apply]
    ring
  have hint : IntervalIntegrable exampleH3 MeasureTheory.volume 0 exampleX1 := by
    have hcont : Continuous exampleH3 := by
      simp_rw [exampleH3_def]
      fun_prop
    exact hcont.intervalIntegrable 0 exampleX1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [G]

/-- Simplified exact integral of $H_3(x)$ on $[0, 3\pi/2]$. -/
theorem integral_exampleH3_eq_simplified :
    ∫ x in (0 : ℝ)..exampleX1, exampleH3 x =
      exampleX1 * (exampleX1 - 6 * Real.exp exampleX1 + exampleX1 * Real.exp exampleX1) / 12 := by
  rw [integral_exampleH3_eq, exampleA_def, exampleB_def]
  have hx := exampleX1_ne_zero
  field_simp [hx]
  ring

/-- Exact integral of $B(x)$ on $[0, 3\pi/2]$. -/
theorem integral_examplePolyB_eq :
    ∫ x in (0 : ℝ)..exampleX1, examplePolyB x = exampleX1 ^ 5 / 30 := by
  let P : ℝ → ℝ := fun x ↦ x ^ 5 / 5 - 3 * Real.pi * x ^ 4 / 4 + 3 * Real.pi ^ 2 / 4 * x ^ 3
  have hderiv : ∀ x ∈ Set.uIcc 0 exampleX1, HasDerivAt P (examplePolyB x) x := fun x _ ↦ by
    have h1 := (hasDerivAt_pow 5 x).div_const 5
    have h2 := ((hasDerivAt_pow 4 x).const_mul (3 * Real.pi)).div_const 4
    have h3 := (hasDerivAt_pow 3 x).const_mul (3 * Real.pi ^ 2 / 4)
    have h := (h1.fun_sub h2).fun_add h3
    convert h using 1
    rw [examplePolyB_apply]
    ring
  have hint : IntervalIntegrable examplePolyB MeasureTheory.volume 0 exampleX1 := by
    have hcont : Continuous examplePolyB := by
      simp_rw [examplePolyB_def]
      fun_prop
    exact hcont.intervalIntegrable 0 exampleX1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [P, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
    sub_self, add_zero, sub_zero]
  rw [exampleX1_def]
  ring

/-- $f(x) = e^x \sin x$ is strictly increasing on $[0, 3\pi/4]$. -/
theorem strictMonoOn_exampleF_Icc_left : StrictMonoOn exampleF (Set.Icc 0 (3 * Real.pi / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_exampleF.continuous.continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rcases hx with ⟨hx0, hx1⟩
  rw [(hasDerivAt_exampleF x).deriv]
  refine mul_pos (Real.exp_pos _) ?_
  rcases le_or_gt x (Real.pi / 2) with hx_le | hx_gt
  · have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
    have hc : 0 ≤ Real.cos x :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hx0], hx_le⟩
    linarith
  · have hcos : Real.cos (Real.pi - x) < Real.cos (x - Real.pi / 2) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [Real.cos_pi_sub, show x - Real.pi / 2 = -(Real.pi / 2 - x) by ring, Real.cos_neg,
      Real.cos_pi_div_two_sub] at hcos
    linarith

/-- $f(x) = e^x \sin x$ is strictly decreasing on $[3\pi/4, 3\pi/2]$. -/
theorem strictAntiOn_exampleF_Icc_right :
    StrictAntiOn exampleF (Set.Icc (3 * Real.pi / 4) exampleX1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_exampleF.continuous.continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rcases hx with ⟨hx0, hx1⟩
  rw [(hasDerivAt_exampleF x).deriv]
  refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
  have hx1' : x < 3 * Real.pi / 2 := by simpa [exampleX1_def] using hx1
  rcases le_or_gt x Real.pi with hx_le | hx_gt
  · have hcos : Real.cos (x - Real.pi / 2) < Real.cos (Real.pi - x) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rw [Real.cos_pi_sub, show x - Real.pi / 2 = -(Real.pi / 2 - x) by ring, Real.cos_neg,
      Real.cos_pi_div_two_sub] at hcos
    linarith
  · have hs : 0 < Real.sin (x - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsin : Real.sin x = -Real.sin (x - Real.pi) := by simp [Real.sin_sub_pi]
    have hcos : Real.cos x ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
    linarith

end Papers.arxiv_2303_04882
