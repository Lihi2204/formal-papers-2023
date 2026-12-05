module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. S. C. Prentice, "Determining the Rolle function in Hermite interpolatory approximation by
solving an appropriate differential equation", arXiv:2303.04882 (2023-03-08),
https://arxiv.org/abs/2303.04882v1 (DOI: 10.17654/0972087126094; Far East J. Math. Sci. 143(5),
2026, 1623-1633). Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
public import PaperLib.NumericalAnalysis.Approximation.Hermite
public import PaperLib.NumericalAnalysis.Approximation.LeastSquares
public import Papers.arxiv_2303_04882.ExampleCalculus
public import Papers.arxiv_2303_04882.ODETheory

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import PaperLib.Analysis.Calculus.HermiteGenocchi.Regularity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Papers.arxiv_2303_04882.ExampleBounds

/-!
# Error-Polynomial Augmentation and Least-Squares Fits (`arXiv:2303.04882`)

This module formalizes Section 5 ("Possible Applications") and the polynomial and least-squares
parts of Section 5.1 ("The error polynomial") of J. S. C. Prentice, `arXiv:2303.04882v1`
(2023-03-08), for $f(x) = e^x \sin x$ interpolated at $\{0, \frac{3\pi}{2}\}$. Clamped cubic
spline bounds and Section 5.2 numerical integration are formalized in
`Papers.arxiv_2303_04882.SplineIntegration`.

## Mathematical overview

1. **Error polynomial $E(x)$ and Hermite preservation (Section 5 & Section 5.1)**:
   Approximating $f^{(4)}(\xi(x))$ by $H_\xi(x)$ produces $E(x) = \frac{H_\xi(x)}{24}\,B(x)$.
   For any nonzero polynomial $p$, $\deg(E) = \deg(p) + 4$, and $H_3(x) + E(x)$ preserves all four
   Hermite endpoint conditions at $0$ and $3\pi/2$.
2. **Smooth Hermite--Genocchi target and $1/70$ fourth-derivative bound**:
   $u(x) = 24\,\mathcal{I}_4(f; 0, 0, x_1, x_1, x)$ satisfies $f(x) - H_3(x) = \frac{u(x)}{24} B(x)$
   on $\mathbb{R}$, agrees with $f^{(4)}(\xi(x))$ off the nodes, and satisfies
   $u^{(4)}(x) = 576\,\mathcal{I}_8(f; 0, 0, x_1, x_1, x, x, x, x, x)$ with
   $|u^{(4)}(x)| \le \frac{1}{70}\,M_8$ on $[0, x_1]$.
3. **Discrete fit variance $V$ and least-squares polynomial fits (Section 5.1)**:
   Grid maximum error of $H_3 + E$ is bounded by $\frac{x_1^4}{384}\,M\,V$, continuous
   $L^2([0, 3\pi/2])$ least-squares polynomials of degree $\le d$ exist uniquely, and both
   continuous $L^2$ error and discrete fit variance $V$ are antitone in $d$.

## Main declarations

* Error polynomial and Hermite condition preservation:
  `Papers.arxiv_2303_04882.exampleErrorTerm`, `Papers.arxiv_2303_04882.exampleErrorPoly`,
  `Papers.arxiv_2303_04882.eval_exampleErrorPoly`,
  `Papers.arxiv_2303_04882.natDegree_exampleErrorPoly_eq`,
  `Papers.arxiv_2303_04882.natDegree_exampleErrorPoly_le`,
  `Papers.arxiv_2303_04882.natDegree_exampleH3Poly_le`,
  `Papers.arxiv_2303_04882.natDegree_exampleH3Poly_add_exampleErrorPoly_eq`,
  `Papers.arxiv_2303_04882.exampleH3_add_errorTerm_zero`,
  `Papers.arxiv_2303_04882.exampleH3_add_errorTerm_right`,
  `Papers.arxiv_2303_04882.hasDerivAt_exampleH3_add_errorTerm`,
  `Papers.arxiv_2303_04882.deriv_exampleH3_add_errorTerm_zero`,
  `Papers.arxiv_2303_04882.deriv_exampleH3_add_errorTerm_right`, and
  `Papers.arxiv_2303_04882.hermite_conditions_exampleH3Poly_add_exampleErrorPoly`.
* Smooth Hermite--Genocchi Rolle fourth-derivative target and `1/70` bound:
  `Papers.arxiv_2303_04882.exampleRolleFourthDeriv`,
  `Papers.arxiv_2303_04882.contDiff_exampleRolleFourthDeriv`,
  `Papers.arxiv_2303_04882.sub_hermiteInterpolant_two_eq_hermiteGenocchi`,
  `Papers.arxiv_2303_04882.exampleF_sub_exampleH3_eq_exampleRolleFourthDeriv`,
  `Papers.arxiv_2303_04882.exampleF_sub_exampleH3_add_errorTerm_eq`,
  `Papers.arxiv_2303_04882.iteratedDeriv_four_hermiteGenocchi_eq`,
  `Papers.arxiv_2303_04882.abs_iteratedDeriv_four_hermiteGenocchi_le`,
  `Papers.arxiv_2303_04882.abs_iteratedDeriv_four_exampleRolleFourthDeriv_le`, and
  `iteratedDeriv_four_eq_exampleRolleFourthDeriv_of_isHermiteRolleResidual`
  (in `Papers.arxiv_2303_04882`).
* Discrete fit variance $V$ and continuous/discrete least-squares polynomial fits:
  `Papers.arxiv_2303_04882.examplePolyB_nonneg`,
  `Papers.arxiv_2303_04882.examplePolyB_le_on_Icc`,
  `Papers.arxiv_2303_04882.discreteGridMaxError`, `Papers.arxiv_2303_04882.discreteFitVariance`,
  `Papers.arxiv_2303_04882.discreteFitVariance_nonneg`,
  `Papers.arxiv_2303_04882.discreteFitVariance_eq_zero_iff`,
  `Papers.arxiv_2303_04882.abs_exampleF_sub_exampleH3_add_errorTerm_le`,
  `Papers.arxiv_2303_04882.discreteGridMaxError_le_discreteFitVariance`,
  `Papers.arxiv_2303_04882.existsUnique_l2LeastSquares_poly_fit`,
  `Papers.arxiv_2303_04882.existsUnique_l2LeastSquares_poly_of_natDegree_le`,
  `Papers.arxiv_2303_04882.existsUnique_l2LeastSquares_exampleRolleFourthDeriv`,
  `Papers.arxiv_2303_04882.l2ApproxError_poly_anti`,
  `Papers.arxiv_2303_04882.exists_discreteLeastSquares_poly_of_natDegree_le`,
  `Papers.arxiv_2303_04882.discreteFitVariance_poly_anti`,
* `Papers.arxiv_2303_04882.abs_exampleF_sub_exampleH3_add_errorTerm_le_of_isHermiteRolleResidual`,
* `Papers.arxiv_2303_04882.discreteGridMaxError_le_discreteFitVariance_of_isHermiteRolleResidual`.

## Source correspondence

* `arXiv:2303.04882v1` (2023-03-08), `Hermite_Rolle_Function_arXiv.tex`, lines 238--322:
  Section 5 and Section 5.1 (Table 1 and preservation of `\label{interp prop f}` and
  `\label{interp prop f'}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_04882

open Filter Function MeasureTheory Polynomial Set
open scoped Nat Polynomial Topology

/-! ### 1. Error Polynomial $E(x)$ and Preservation of Hermite Conditions -/

section ErrorPolynomial

/-- The Section 5.1 error-correction term $E(x) = \frac{H_\xi(x)}{24}\,B(x)$. -/
noncomputable def exampleErrorTerm (Hξ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Hξ x / 24 * examplePolyB x

theorem exampleErrorTerm_def : exampleErrorTerm = fun Hξ x ↦ Hξ x / 24 * examplePolyB x := by rfl

@[simp, grind =]
theorem exampleErrorTerm_apply (Hξ : ℝ → ℝ) (x : ℝ) :
    exampleErrorTerm Hξ x = Hξ x / 24 * examplePolyB x := by rfl

private lemma eval_nodalPoly_exampleNodes (x : ℝ) :
    (nodalPoly ![0, exampleX1]).eval x = x * (x - exampleX1) := by
  rw [eval_nodalPoly, Fin.prod_univ_two]; simp

private lemma nodalPoly_exampleNodes_sq :
    nodalPoly ![0, exampleX1] ^ 2 =
      Polynomial.X ^ 4 - Polynomial.C (3 * Real.pi) * Polynomial.X ^ 3 +
        Polynomial.C (9 * Real.pi ^ 2 / 4) * Polynomial.X ^ 2 := by
  rw [nodalPoly_def, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero,
    sub_zero, exampleX1_def]
  have hpi : Polynomial.C (3 * Real.pi / 2) =
      Polynomial.C (3 / 2 : ℝ) * Polynomial.C Real.pi := by
    rw [← Polynomial.C_mul]; congr 1; ring
  have h3 : Polynomial.C (3 * Real.pi) = Polynomial.C 3 * Polynomial.C Real.pi := by
    rw [← Polynomial.C_mul]
  have h9 : Polynomial.C (9 * Real.pi ^ 2 / 4) =
      Polynomial.C (9 / 4 : ℝ) * Polynomial.C Real.pi ^ 2 := by
    rw [← Polynomial.C_pow, ← Polynomial.C_mul]; congr 1; ring
  have h2 : Polynomial.C (3 / 2 : ℝ) * (2 : ℝ[X]) = Polynomial.C 3 := by
    rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
  have hsq : Polynomial.C (3 / 2 : ℝ) ^ 2 = Polynomial.C (9 / 4 : ℝ) := by
    rw [← Polynomial.C_pow]; norm_num
  rw [hpi, h3, h9]
  linear_combination
    -Polynomial.X ^ 3 * Polynomial.C Real.pi * h2 +
      Polynomial.X ^ 2 * Polynomial.C Real.pi ^ 2 * hsq

/-- Compatibility of `exampleErrorTerm` with `augmentedErrorTerm ![0, exampleX1]`. -/
theorem exampleErrorTerm_eq_augmentedErrorTerm (Hξ : ℝ → ℝ) (x : ℝ) :
    exampleErrorTerm Hξ x = augmentedErrorTerm ![0, exampleX1] Hξ x := by
  have hfac : ((2 * 1 + 2).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [exampleErrorTerm_apply, augmentedErrorTerm_apply, eval_nodalPoly_exampleNodes,
    examplePolyB_eq, hfac]
  ring

/-- The Section 5.1 error polynomial
$E(X) = \frac{1}{24}\,p(X)\left(X^4 - 3\pi X^3 + \frac{9\pi^2}{4}X^2\right) \in \mathbb{R}[X]$. -/
noncomputable def exampleErrorPoly (p : ℝ[X]) : ℝ[X] :=
  Polynomial.C (24 : ℝ)⁻¹ * p *
    (Polynomial.X ^ 4 - Polynomial.C (3 * Real.pi) * Polynomial.X ^ 3 +
      Polynomial.C (9 * Real.pi ^ 2 / 4) * Polynomial.X ^ 2)

theorem exampleErrorPoly_def (p : ℝ[X]) :
    exampleErrorPoly p =
      Polynomial.C (24 : ℝ)⁻¹ * p *
        (Polynomial.X ^ 4 - Polynomial.C (3 * Real.pi) * Polynomial.X ^ 3 +
          Polynomial.C (9 * Real.pi ^ 2 / 4) * Polynomial.X ^ 2) := by rfl

/-- Compatibility of `exampleErrorPoly` with `augmentedErrorPoly ![0, exampleX1]`. -/
theorem exampleErrorPoly_eq_augmentedErrorPoly (p : ℝ[X]) :
    exampleErrorPoly p = augmentedErrorPoly ![0, exampleX1] p := by
  have hfac : ((2 * 1 + 2).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [exampleErrorPoly_def, augmentedErrorPoly_def, nodalPoly_exampleNodes_sq, hfac]

/-- Evaluating `exampleErrorPoly p` at $x$ agrees with `exampleErrorTerm (fun t ↦ p.eval t) x`. -/
@[simp, grind =]
theorem eval_exampleErrorPoly (p : ℝ[X]) (x : ℝ) :
    (exampleErrorPoly p).eval x = exampleErrorTerm (fun t ↦ p.eval t) x := by
  rw [exampleErrorPoly_eq_augmentedErrorPoly, eval_augmentedErrorPoly,
    exampleErrorTerm_eq_augmentedErrorTerm]

/-- For $p \ne 0$, `(exampleErrorPoly p).natDegree = p.natDegree + 4`. -/
theorem natDegree_exampleErrorPoly_eq {p : ℝ[X]} (hp : p ≠ 0) :
    (exampleErrorPoly p).natDegree = p.natDegree + 4 := by
  rw [exampleErrorPoly_eq_augmentedErrorPoly, natDegree_augmentedErrorPoly_eq ![0, exampleX1] hp]
  omega

/-- Degree upper bound `(exampleErrorPoly p).natDegree ≤ p.natDegree + 4`. -/
theorem natDegree_exampleErrorPoly_le (p : ℝ[X]) :
    (exampleErrorPoly p).natDegree ≤ p.natDegree + 4 := by
  rw [exampleErrorPoly_eq_augmentedErrorPoly]
  have h := natDegree_augmentedErrorPoly_le ![0, exampleX1] (le_refl p.natDegree)
  omega

/-- Degree upper bound `exampleH3Poly.natDegree ≤ 3` for the cubic Hermite polynomial. -/
theorem natDegree_exampleH3Poly_le : exampleH3Poly.natDegree ≤ 3 := by
  rw [exampleH3Poly_def]
  have h3 : (Polynomial.C exampleA * Polynomial.X ^ 3).natDegree ≤ 3 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have h2 : (Polynomial.C exampleB * Polynomial.X ^ 2).natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  exact (Polynomial.natDegree_add_le _ _).trans (max_le h3 (by omega))

/-- For $p \ne 0$, `(exampleH3Poly + exampleErrorPoly p).natDegree = p.natDegree + 4`. -/
theorem natDegree_exampleH3Poly_add_exampleErrorPoly_eq {p : ℝ[X]} (hp : p ≠ 0) :
    (exampleH3Poly + exampleErrorPoly p).natDegree = p.natDegree + 4 := by
  have hdegE := natDegree_exampleErrorPoly_eq hp
  have hlt : exampleH3Poly.natDegree < (exampleErrorPoly p).natDegree := by
    have := natDegree_exampleH3Poly_le; omega
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hdegE]

private lemma derivative_exampleH3Poly_eval (x : ℝ) :
    exampleH3Poly.derivative.eval x = deriv exampleH3 x := by
  have heq : (fun t ↦ exampleH3Poly.eval t) = exampleH3 := funext exampleH3Poly_eval
  have hd := exampleH3Poly.hasDerivAt x
  rw [heq] at hd
  exact hd.deriv.symm

private lemma exampleH3Poly_eq_hermiteInterpolant_aux :
    exampleH3Poly =
      Lagrange.hermiteInterpolant ![0, exampleX1] ![exampleF 0, exampleF exampleX1]
        ![deriv exampleF 0, deriv exampleF exampleX1] := by
  have hinj : Function.Injective ![0, exampleX1] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij exampleX1_ne_zero.symm
    · exact absurd hij exampleX1_ne_zero
    · rfl
  refine Lagrange.eq_hermiteInterpolant_of_natDegree_le hinj natDegree_exampleH3Poly_le
    (fun k ↦ ?_) (fun k ↦ ?_)
  · fin_cases k
    · simp [exampleH3Poly_eval]
    · simpa [exampleH3Poly_eval] using exampleH3_interp_right
  · fin_cases k
    · simpa [derivative_exampleH3Poly_eval] using exampleH3_deriv_left
    · simpa [derivative_exampleH3Poly_eval] using exampleH3_deriv_right

/-- Left endpoint value preservation: $H_3(0) + E(0) = f(0)$. -/
theorem exampleH3_add_errorTerm_zero (Hξ : ℝ → ℝ) :
    exampleH3 0 + exampleErrorTerm Hξ 0 = exampleF 0 := by
  rw [exampleErrorTerm_apply, examplePolyB_zero, mul_zero, add_zero, exampleH3_interp_left]

/-- Right endpoint value preservation: $H_3(3\pi/2) + E(3\pi/2) = f(3\pi/2)$. -/
theorem exampleH3_add_errorTerm_right (Hξ : ℝ → ℝ) :
    exampleH3 exampleX1 + exampleErrorTerm Hξ exampleX1 = exampleF exampleX1 := by
  rw [exampleErrorTerm_apply, examplePolyB_right, mul_zero, add_zero, exampleH3_interp_right]

/-- Exact derivative formula $(H_3 + E)'(x) = H_3'(x) + \frac{H_\xi'(x)}{24} B(x) +
\frac{H_\xi(x)}{24} A(x)$ whenever $H_\xi$ is differentiable at $x$. -/
theorem hasDerivAt_exampleH3_add_errorTerm {Hξ : ℝ → ℝ} {x : ℝ}
    (hHξ : DifferentiableAt ℝ Hξ x) :
    HasDerivAt (fun t ↦ exampleH3 t + exampleErrorTerm Hξ t)
      (deriv exampleH3 x + deriv Hξ x / 24 * examplePolyB x + Hξ x / 24 * examplePolyA x) x := by
  have hH3 : HasDerivAt exampleH3 (deriv exampleH3 x) x :=
    (hasDerivAt_exampleH3 x).differentiableAt.hasDerivAt
  have hE : HasDerivAt (exampleErrorTerm Hξ)
      (deriv Hξ x / 24 * examplePolyB x + Hξ x / 24 * examplePolyA x) x :=
    (hHξ.hasDerivAt.div_const 24).fun_mul (hasDerivAt_examplePolyB x)
  exact (hH3.fun_add hE).congr_deriv (by ring)

/-- Left endpoint derivative preservation: $(H_3 + E)'(0) = f'(0)$. -/
theorem deriv_exampleH3_add_errorTerm_zero {Hξ : ℝ → ℝ} (hHξ : DifferentiableAt ℝ Hξ 0) :
    deriv (fun t ↦ exampleH3 t + exampleErrorTerm Hξ t) 0 = deriv exampleF 0 := by
  rw [(hasDerivAt_exampleH3_add_errorTerm hHξ).deriv, examplePolyB_zero, examplePolyA_zero,
    mul_zero, mul_zero, add_zero, add_zero, exampleH3_deriv_left]

/-- Right endpoint derivative preservation: $(H_3 + E)'(3\pi/2) = f'(3\pi/2)$. -/
theorem deriv_exampleH3_add_errorTerm_right {Hξ : ℝ → ℝ}
    (hHξ : DifferentiableAt ℝ Hξ exampleX1) :
    deriv (fun t ↦ exampleH3 t + exampleErrorTerm Hξ t) exampleX1 = deriv exampleF exampleX1 := by
  rw [(hasDerivAt_exampleH3_add_errorTerm hHξ).deriv, examplePolyB_right, examplePolyA_right,
    mul_zero, mul_zero, add_zero, add_zero, exampleH3_deriv_right]

/-- Polynomial specialization: `exampleH3Poly + exampleErrorPoly p` matches `exampleF` and
`deriv exampleF` at both $0$ and $3\pi/2$. -/
theorem hermite_conditions_exampleH3Poly_add_exampleErrorPoly (p : ℝ[X]) :
    (exampleH3Poly + exampleErrorPoly p).eval 0 = exampleF 0 ∧
      (exampleH3Poly + exampleErrorPoly p).eval exampleX1 = exampleF exampleX1 ∧
      (exampleH3Poly + exampleErrorPoly p).derivative.eval 0 = deriv exampleF 0 ∧
      (exampleH3Poly + exampleErrorPoly p).derivative.eval exampleX1 =
        deriv exampleF exampleX1 := by
  have heval : ∀ t, (exampleH3Poly + exampleErrorPoly p).eval t =
      exampleH3 t + exampleErrorTerm (fun s ↦ p.eval s) t := fun t ↦ by
    rw [Polynomial.eval_add, exampleH3Poly_eval, eval_exampleErrorPoly]
  have hfun : (fun t ↦ (exampleH3Poly + exampleErrorPoly p).eval t) =
      fun t ↦ exampleH3 t + exampleErrorTerm (fun s ↦ p.eval s) t := funext heval
  have hd0 := (exampleH3Poly + exampleErrorPoly p).hasDerivAt 0
  have hd1 := (exampleH3Poly + exampleErrorPoly p).hasDerivAt exampleX1
  rw [hfun] at hd0 hd1
  have hp_diff : ∀ x, DifferentiableAt ℝ (fun s ↦ p.eval s) x :=
    fun x ↦ (p.hasDerivAt x).differentiableAt
  exact ⟨by rw [heval, exampleH3_add_errorTerm_zero],
    by rw [heval, exampleH3_add_errorTerm_right],
    hd0.deriv.symm.trans (deriv_exampleH3_add_errorTerm_zero (hp_diff 0)),
    hd1.deriv.symm.trans (deriv_exampleH3_add_errorTerm_right (hp_diff exampleX1))⟩

end ErrorPolynomial

/-! ### 2. Smooth Hermite--Genocchi Rolle Fourth-Derivative Target and $1/70$ Bound -/

section HermiteGenocchiTarget

/-- Smooth extension $u(x) = 24\,\mathcal{I}_4(f; 0, 0, x_1, x_1, x)$ across the interpolation
nodes of $x \mapsto f^{(4)}(\xi(x))$. -/
noncomputable def exampleRolleFourthDeriv (x : ℝ) : ℝ :=
  24 * Lagrange.hermiteGenocchi 4 exampleF ![0, 0, exampleX1, exampleX1, x]

theorem exampleRolleFourthDeriv_def :
    exampleRolleFourthDeriv =
      fun x ↦ 24 * Lagrange.hermiteGenocchi 4 exampleF ![0, 0, exampleX1, exampleX1, x] := by rfl

@[simp, grind =]
theorem exampleRolleFourthDeriv_apply (x : ℝ) :
    exampleRolleFourthDeriv x =
      24 * Lagrange.hermiteGenocchi 4 exampleF ![0, 0, exampleX1, exampleX1, x] := by rfl

private lemma contDiff_snoc_const {m : ℕ} {n : WithTop ℕ∞} (z : Fin m → ℝ) :
    ContDiff ℝ n (fun x : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) z x) :=
  contDiff_pi.mpr fun i ↦ Fin.lastCases (by simp only [Fin.snoc_last]; exact contDiff_id)
    (fun j ↦ by simp only [Fin.snoc_castSucc]; exact contDiff_const) i

/-- `exampleRolleFourthDeriv` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_exampleRolleFourthDeriv :
    ContDiff ℝ (⊤ : ℕ∞) exampleRolleFourthDeriv := by
  rw [exampleRolleFourthDeriv_def]
  have hhg : ContDiff ℝ (⊤ : ℕ∞) (Lagrange.hermiteGenocchi 4 exampleF) :=
    Lagrange.contDiff_hermiteGenocchi (m := 4) (k := ⊤) (contDiff_exampleF.of_le le_top)
  have hpath : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ ↦ (![0, 0, exampleX1, exampleX1, x] : Fin 5 → ℝ)) := by
    have heq : (fun x : ℝ ↦ (![0, 0, exampleX1, exampleX1, x] : Fin 5 → ℝ)) =
        fun x ↦ Fin.snoc (α := fun _ ↦ ℝ) ![0, 0, exampleX1, exampleX1] x := by
      ext x i; fin_cases i <;> rfl
    rw [heq]; exact contDiff_snoc_const _
  exact contDiff_const.mul (hhg.comp hpath)

private lemma sub_mul_hermiteGenocchi_tail_init {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) (z : Fin (m + 2) → ℝ) :
    (z (Fin.last (m + 1)) - z 0) * Lagrange.hermiteGenocchi (m + 1) f z =
      Lagrange.hermiteGenocchi m f (Fin.tail z) - Lagrange.hermiteGenocchi m f (Fin.init z) := by
  have hd : ∀ t : ℝ, HasDerivWithinAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f t) univ t :=
    fun t ↦ by
      have hdiff : DifferentiableAt ℝ (iteratedDeriv m f) t :=
        hf.differentiable_iteratedDeriv m (by norm_cast; omega) t
      rw [iteratedDeriv_succ]; exact hdiff.hasDerivAt.hasDerivWithinAt
  have hcont : ContinuousOn (iteratedDeriv (m + 1) f) (convexHull ℝ (Set.range z)) :=
    (hf.continuous_iteratedDeriv (m + 1) le_rfl).continuousOn
  simpa only [Lagrange.hermiteGenocchi_apply, smul_eq_mul] using
    Lagrange.sub_smul_simplexAverage_deriv_tail_init convex_univ
      (fun _ ↦ Set.mem_univ _) (fun t _ ↦ hd t) hcont

private lemma hasDerivAt_mul_sub_sq_zero {g : ℝ → ℝ} {r : ℝ} (hg : ContinuousAt g r) :
    HasDerivAt (fun t ↦ g t * (t - r) ^ 2) 0 r := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun t : ℝ ↦ t * g (r + t)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t * g (r + t)) 0 :=
      continuousAt_id.mul (hg.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero r))
    simpa using hc.tendsto
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  simp only [smul_eq_mul, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_sub_cancel_left, sub_zero]
  field_simp [ht0]

/-- **Newton--Hermite--Genocchi remainder identity** for two-node cubic Hermite interpolation:
$f(x) - H_3(x) = \mathcal{I}_4(f; a, a, b, b, x)\,(x - a)^2 (x - b)^2$ for all $x \in \mathbb{R}$.
-/
theorem sub_hermiteInterpolant_two_eq_hermiteGenocchi {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    f x - (Lagrange.hermiteInterpolant ![a, b] ![f a, f b] ![deriv f a, deriv f b]).eval x =
      Lagrange.hermiteGenocchi 4 f ![a, a, b, b, x] * ((x - a) ^ 2 * (x - b) ^ 2) := by
  let P : ℝ[X] :=
    Polynomial.C (f b) +
      Polynomial.C (deriv f b) * (Polynomial.X - Polynomial.C b) +
      Polynomial.C (Lagrange.hermiteGenocchi 2 f ![a, b, b]) *
        (Polynomial.X - Polynomial.C b) ^ 2 +
      Polynomial.C (Lagrange.hermiteGenocchi 3 f ![a, a, b, b]) *
        (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) ^ 2
  have hrem : ∀ t : ℝ,
      f t - P.eval t =
        Lagrange.hermiteGenocchi 4 f ![a, a, b, b, t] * ((t - a) ^ 2 * (t - b) ^ 2) := fun t ↦ by
    have h4 : (t - a) * Lagrange.hermiteGenocchi 4 f ![a, a, b, b, t] =
        Lagrange.hermiteGenocchi 3 f ![a, b, b, t] -
          Lagrange.hermiteGenocchi 3 f ![a, a, b, b] := by
      have h := sub_mul_hermiteGenocchi_tail_init (m := 3) hf ![a, a, b, b, t]
      have ht : Fin.tail ![a, a, b, b, t] = ![a, b, b, t] := by ext i; fin_cases i <;> rfl
      have hi : Fin.init ![a, a, b, b, t] = ![a, a, b, b] := by ext i; fin_cases i <;> rfl
      rwa [show (![a, a, b, b, t] : Fin 5 → ℝ) (Fin.last 4) = t from rfl,
        show (![a, a, b, b, t] : Fin 5 → ℝ) 0 = a from rfl, ht, hi] at h
    have h3 : (t - a) * Lagrange.hermiteGenocchi 3 f ![a, b, b, t] =
        Lagrange.hermiteGenocchi 2 f ![b, b, t] - Lagrange.hermiteGenocchi 2 f ![a, b, b] := by
      have h := sub_mul_hermiteGenocchi_tail_init (m := 2) (hf.of_le (by norm_num)) ![a, b, b, t]
      have ht : Fin.tail ![a, b, b, t] = ![b, b, t] := by ext i; fin_cases i <;> rfl
      have hi : Fin.init ![a, b, b, t] = ![a, b, b] := by ext i; fin_cases i <;> rfl
      rwa [show (![a, b, b, t] : Fin 4 → ℝ) (Fin.last 3) = t from rfl,
        show (![a, b, b, t] : Fin 4 → ℝ) 0 = a from rfl, ht, hi] at h
    have h2 : (t - b) * Lagrange.hermiteGenocchi 2 f ![b, b, t] =
        Lagrange.hermiteGenocchi 1 f ![b, t] - deriv f b := by
      have h := sub_mul_hermiteGenocchi_tail_init (m := 1) (hf.of_le (by norm_num)) ![b, b, t]
      have ht : Fin.tail ![b, b, t] = ![b, t] := by ext i; fin_cases i <;> rfl
      have hi : Fin.init ![b, b, t] = (fun _ : Fin 2 ↦ b) := by ext i; fin_cases i <;> rfl
      rw [show (![b, b, t] : Fin 3 → ℝ) (Fin.last 2) = t from rfl,
        show (![b, b, t] : Fin 3 → ℝ) 0 = b from rfl, ht, hi,
        Lagrange.hermiteGenocchi_const_nodes, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
        iteratedDeriv_one] at h
      exact h
    have h1 : (t - b) * Lagrange.hermiteGenocchi 1 f ![b, t] = f t - f b := by
      have h := sub_mul_hermiteGenocchi_tail_init (m := 0) (hf.of_le (by norm_num)) ![b, t]
      have ht : Fin.tail ![b, t] = ![t] := by ext i; fin_cases i; rfl
      have hi : Fin.init ![b, t] = ![b] := by ext i; fin_cases i; rfl
      rw [show (![b, t] : Fin 2 → ℝ) (Fin.last 1) = t from rfl,
        show (![b, t] : Fin 2 → ℝ) 0 = b from rfl, ht, hi, Lagrange.hermiteGenocchi_zero,
        Lagrange.hermiteGenocchi_zero] at h
      exact h
    have hP_eval : P.eval t =
        f b + deriv f b * (t - b) + Lagrange.hermiteGenocchi 2 f ![a, b, b] * (t - b) ^ 2 +
          Lagrange.hermiteGenocchi 3 f ![a, a, b, b] * (t - a) * (t - b) ^ 2 := by simp [P]
    rw [hP_eval]
    linear_combination -((t - a) * (t - b) ^ 2) * h4 - (t - b) ^ 2 * h3 - (t - b) * h2 - h1
  have hP_deg : P.natDegree ≤ 2 * 1 + 1 := by
    dsimp only [P]
    have hxa : (Polynomial.X - Polynomial.C a).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hxb : (Polynomial.X - Polynomial.C b).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hxb2 : ((Polynomial.X - Polynomial.C b) ^ 2).natDegree ≤ 2 :=
      Polynomial.natDegree_pow_le.trans (by omega)
    have ht1 : (Polynomial.C (deriv f b) * (Polynomial.X - Polynomial.C b)).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans hxb
    have ht2 : (Polynomial.C (Lagrange.hermiteGenocchi 2 f ![a, b, b]) *
        (Polynomial.X - Polynomial.C b) ^ 2).natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans hxb2
    have ht3 : (Polynomial.C (Lagrange.hermiteGenocchi 3 f ![a, a, b, b]) *
        (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) ^ 2).natDegree ≤ 3 :=
      Polynomial.natDegree_mul_le.trans (add_le_add
        ((Polynomial.natDegree_C_mul_le _ _).trans hxa) hxb2)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ht3)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by omega))
  have hinj : Function.Injective ![a, b] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab
    · exact absurd hij.symm hab
    · rfl
  have hhg_cont : Continuous (fun t ↦ Lagrange.hermiteGenocchi 4 f ![a, a, b, b, t]) := by
    have hc : ContDiff ℝ (0 : ℕ∞) (Lagrange.hermiteGenocchi 4 f) :=
      Lagrange.contDiff_hermiteGenocchi (m := 4) (k := 0) (by simpa using hf)
    exact hc.continuous.comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hP_eq : P = Lagrange.hermiteInterpolant ![a, b] ![f a, f b] ![deriv f a, deriv f b] := by
    refine Lagrange.eq_hermiteInterpolant_of_natDegree_le hinj hP_deg (fun k ↦ ?_) (fun k ↦ ?_)
    · fin_cases k
      · have h0 := hrem a; simp only [sub_self, sq, mul_zero] at h0; dsimp; linarith
      · have h0 := hrem b; simp only [sub_self, sq, mul_zero] at h0; dsimp; linarith
    · fin_cases k
      · have hga : ContinuousAt
            (fun t ↦ Lagrange.hermiteGenocchi 4 f ![a, a, b, b, t] * (t - b) ^ 2) a :=
          (hhg_cont.mul ((continuous_id.sub (continuous_const (y := b))).pow 2)).continuousAt
        have hd_rem : HasDerivAt (fun t ↦ f t - P.eval t) 0 a :=
          (hasDerivAt_mul_sub_sq_zero hga).congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ by dsimp only; rw [hrem t]; ring)
        have hd_lhs := (hf_diff a).hasDerivAt.fun_sub (P.hasDerivAt a)
        dsimp; linarith [hd_lhs.unique hd_rem]
      · have hgb : ContinuousAt
            (fun t ↦ Lagrange.hermiteGenocchi 4 f ![a, a, b, b, t] * (t - a) ^ 2) b :=
          (hhg_cont.mul ((continuous_id.sub (continuous_const (y := a))).pow 2)).continuousAt
        have hd_rem : HasDerivAt (fun t ↦ f t - P.eval t) 0 b :=
          (hasDerivAt_mul_sub_sq_zero hgb).congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ by dsimp only; rw [hrem t]; ring)
        have hd_lhs := (hf_diff b).hasDerivAt.fun_sub (P.hasDerivAt b)
        dsimp; linarith [hd_lhs.unique hd_rem]
  rw [← hP_eq, hrem x]

/-- Global Hermite--Genocchi identity $f(x) - H_3(x) = \frac{u(x)}{24}\,B(x)$ on $\mathbb{R}$. -/
theorem exampleF_sub_exampleH3_eq_exampleRolleFourthDeriv (x : ℝ) :
    exampleF x - exampleH3 x = exampleRolleFourthDeriv x / 24 * examplePolyB x := by
  have h := sub_hermiteInterpolant_two_eq_hermiteGenocchi
    (contDiff_exampleF.of_le (by norm_num)) exampleX1_ne_zero.symm x
  rw [← exampleH3Poly_eq_hermiteInterpolant_aux, exampleH3Poly_eval] at h
  rw [h, exampleRolleFourthDeriv_apply, examplePolyB_eq]; ring

/-- Exact pointwise residual factorization $f(x) - (H_3(x) + E(x)) = \frac{u(x) - H_\xi(x)}{24}
B(x)$ for every $x \in \mathbb{R}$. -/
theorem exampleF_sub_exampleH3_add_errorTerm_eq (Hξ : ℝ → ℝ) (x : ℝ) :
    exampleF x - (exampleH3 x + exampleErrorTerm Hξ x) =
      (exampleRolleFourthDeriv x - Hξ x) / 24 * examplePolyB x := by
  have h := exampleF_sub_exampleH3_eq_exampleRolleFourthDeriv x
  rw [exampleErrorTerm_apply]; linarith

/-- At every non-nodal point $x \notin \{0, 3\pi/2\}$ where `IsHermiteRolleResidual` holds for
$\xi$, $f^{(4)}(\xi(x)) = \mathrm{exampleRolleFourthDeriv}(x)$. -/
theorem iteratedDeriv_four_eq_exampleRolleFourthDeriv_of_isHermiteRolleResidual
    {ξ : ℝ → ℝ} {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ exampleX1)
    (hres : IsHermiteRolleResidual ![0, exampleX1] exampleF exampleH3Poly ξ x) :
    iteratedDeriv 4 exampleF (ξ x) = exampleRolleFourthDeriv x := by
  rw [isHermiteRolleResidual_iff, exampleH3Poly_eval, eval_nodalPoly_exampleNodes] at hres
  have hsq : (x * (x - exampleX1)) ^ 2 = examplePolyB x := by rw [examplePolyB_eq]; ring
  have hfac : ((2 * 1 + 2).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hsq, hfac] at hres
  have hB_ne : examplePolyB x ≠ 0 := by
    rw [examplePolyB_eq]
    exact mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 (sub_ne_zero.mpr hx1))
  have hdiv := mul_right_cancel₀ hB_ne
    ((exampleF_sub_exampleH3_eq_exampleRolleFourthDeriv x).symm.trans hres)
  linarith

private lemma hasDerivAt_hermiteGenocchi_affine {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (z₀ : Fin (n + 1) → ℝ) (mask : Fin (n + 1) → Bool)
    (hz₀ : ∀ i, mask i = true → z₀ i = 0) (t : ℝ) :
    let v : Fin (n + 1) → ℝ := fun i ↦ if mask i then 1 else 0
    HasDerivAt (fun s ↦ Lagrange.hermiteGenocchi n f (z₀ + s • v))
      (((Finset.univ.filter fun i : Fin (n + 1) ↦ mask i = true).card : ℝ) *
        Lagrange.hermiteGenocchi (n + 1) f (Fin.snoc (z₀ + t • v) t)) t := by
  intro v
  have hcd1 : ContDiff ℝ (1 : ℕ∞) (Lagrange.hermiteGenocchi n f) :=
    Lagrange.contDiff_hermiteGenocchi (m := n) (k := 1) (by exact_mod_cast hf)
  let x : Fin (n + 1) → ℝ := z₀ + t • v
  have hF : HasFDerivAt (Lagrange.hermiteGenocchi n f)
      (fderiv ℝ (Lagrange.hermiteGenocchi n f) x) x :=
    (hcd1.differentiable one_ne_zero x).hasFDerivAt
  have hγ := ((hasDerivAt_id t).smul_const v).const_add z₀
  rw [one_smul] at hγ
  have hcomp : HasDerivAt (fun s ↦ Lagrange.hermiteGenocchi n f (z₀ + s • v))
      ((fderiv ℝ (Lagrange.hermiteGenocchi n f) x) v) t :=
    hF.comp_hasDerivAt t hγ
  have hsingle : ∀ r : Fin (n + 1),
      (fderiv ℝ (Lagrange.hermiteGenocchi n f) x) (Pi.single r 1) =
        Lagrange.hermiteGenocchi (n + 1) f (Fin.snoc x (x r)) := fun r ↦
    (hF.hasLineDerivAt (Pi.single r 1)).unique
      (Lagrange.hasLineDerivAt_hermiteGenocchi_of_contDiff hf x r)
  have hv_eq : v = ∑ r ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ mask i = true),
      Pi.single r (1 : ℝ) := by
    ext i
    rw [Finset.sum_apply]
    simp only [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and, v]
  have hval : (fderiv ℝ (Lagrange.hermiteGenocchi n f) x) v =
      ((Finset.univ.filter fun i : Fin (n + 1) ↦ mask i = true).card : ℝ) *
        Lagrange.hermiteGenocchi (n + 1) f (Fin.snoc x t) := by
    rw [hv_eq, map_sum]
    have hcongr : ∀ r ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ mask i = true),
        (fderiv ℝ (Lagrange.hermiteGenocchi n f) x) (Pi.single r 1) =
          Lagrange.hermiteGenocchi (n + 1) f (Fin.snoc x t) := fun r hr ↦ by
      have hmr : mask r = true := (Finset.mem_filter.mp hr).2
      have hxr : x r = t := by simp [x, v, hmr, hz₀ r hmr]
      rw [hsingle r, hxr]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  rwa [hval] at hcomp

private lemma deriv_mul_hermiteGenocchi_step {n k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (c c' : ℝ) (z₀ : Fin (n + 1) → ℝ)
    (mask : Fin (n + 1) → Bool) (hz₀ : ∀ i, mask i = true → z₀ i = 0)
    {γ : ℝ → Fin (n + 1) → ℝ}
    (hγ : ∀ s i, z₀ i + s * (if mask i then 1 else 0) = γ s i)
    {t : ℝ} {w : Fin (n + 2) → ℝ} (hw_last : t = w (Fin.last (n + 1)))
    (hw_cast : ∀ j : Fin (n + 1), z₀ j + t * (if mask j then 1 else 0) = w j.castSucc)
    (hk : (Finset.univ.filter fun i : Fin (n + 1) ↦ mask i = true).card = k)
    (hc : c * (k : ℝ) = c') :
    deriv (fun s ↦ c * Lagrange.hermiteGenocchi n f (γ s)) t =
      c' * Lagrange.hermiteGenocchi (n + 1) f w := by
  have h := (hasDerivAt_hermiteGenocchi_affine hf z₀ mask hz₀ t).const_mul c
  have heq : (fun s ↦ c * Lagrange.hermiteGenocchi n f (z₀ + s • fun i ↦ if mask i then 1 else 0)) =
      fun s ↦ c * Lagrange.hermiteGenocchi n f (γ s) := by
    ext s; congr 2; ext i; simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hγ s i
  have hw : Fin.snoc (z₀ + t • fun i ↦ if mask i then (1 : ℝ) else 0) t = w := by
    ext i; cases i using Fin.lastCases with
    | last => simpa using hw_last
    | cast j =>
      simpa [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hw_cast j
  rw [heq, hw, hk, ← mul_assoc, hc] at h
  exact h.deriv

/-- Exact fourth derivative
$\frac{d^4}{dx^4}\bigl(24\,\mathcal{I}_4(f; a, a, b, b, x)\bigr) =
576\,\mathcal{I}_8(f; a, a, b, b, x, x, x, x, x)$ for $f \in C^8(\mathbb{R})$. -/
theorem iteratedDeriv_four_hermiteGenocchi_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 8 f)
    (a b x : ℝ) :
    iteratedDeriv 4 (fun t ↦ 24 * Lagrange.hermiteGenocchi 4 f ![a, a, b, b, t]) x =
      576 * Lagrange.hermiteGenocchi 8 f ![a, a, b, b, x, x, x, x, x] := by
  have hd0 : ∀ t, deriv (fun s ↦ 24 * Lagrange.hermiteGenocchi 4 f ![a, a, b, b, s]) t =
      24 * Lagrange.hermiteGenocchi 5 f ![a, a, b, b, t, t] := fun t ↦
    deriv_mul_hermiteGenocchi_step (k := 1) (hf.of_le (by norm_num)) 24 24
      ![a, a, b, b, 0] ![false, false, false, false, true]
      (fun i hi ↦ by fin_cases i <;> simp_all) (fun s i ↦ by fin_cases i <;> simp)
      rfl (fun j ↦ by fin_cases j <;> simp) (by decide) (by norm_num)
  have hd1 : ∀ t, deriv (fun s ↦ 24 * Lagrange.hermiteGenocchi 5 f ![a, a, b, b, s, s]) t =
      48 * Lagrange.hermiteGenocchi 6 f ![a, a, b, b, t, t, t] := fun t ↦
    deriv_mul_hermiteGenocchi_step (k := 2) (hf.of_le (by norm_num)) 24 48
      ![a, a, b, b, 0, 0] ![false, false, false, false, true, true]
      (fun i hi ↦ by fin_cases i <;> simp_all) (fun s i ↦ by fin_cases i <;> simp)
      rfl (fun j ↦ by fin_cases j <;> simp) (by decide) (by norm_num)
  have hd2 : ∀ t, deriv (fun s ↦ 48 * Lagrange.hermiteGenocchi 6 f ![a, a, b, b, s, s, s]) t =
      144 * Lagrange.hermiteGenocchi 7 f ![a, a, b, b, t, t, t, t] := fun t ↦
    deriv_mul_hermiteGenocchi_step (k := 3) (hf.of_le (by norm_num)) 48 144
      ![a, a, b, b, 0, 0, 0] ![false, false, false, false, true, true, true]
      (fun i hi ↦ by fin_cases i <;> simp_all) (fun s i ↦ by fin_cases i <;> simp)
      rfl (fun j ↦ by fin_cases j <;> simp) (by decide) (by norm_num)
  have hd3 : ∀ t, deriv (fun s ↦ 144 * Lagrange.hermiteGenocchi 7 f ![a, a, b, b, s, s, s, s]) t =
      576 * Lagrange.hermiteGenocchi 8 f ![a, a, b, b, t, t, t, t, t] := fun t ↦
    deriv_mul_hermiteGenocchi_step (k := 4) hf 144 576
      ![a, a, b, b, 0, 0, 0, 0] ![false, false, false, false, true, true, true, true]
      (fun i hi ↦ by fin_cases i <;> simp_all) (fun s i ↦ by fin_cases i <;> simp)
      rfl (fun j ↦ by fin_cases j <;> simp) (by decide) (by norm_num)
  rw [iteratedDeriv_eq_iterate]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [funext hd0, funext hd1, funext hd2, hd3]

/-- **Hermite--Genocchi $1/70$ fourth-derivative domination theorem:** for $f \in C^8(\mathbb{R})$,
$a \le b$, and $\max_{[a, b]} |f^{(8)}| \le M_8$, $u(x) = 24\,\mathcal{I}_4(f; a, a, b, b, x)$
belongs to $C^4(\mathbb{R})$ and satisfies $|u^{(4)}(x)| \le \frac{1}{70}\,M_8$ on $[a, b]$. -/
theorem abs_iteratedDeriv_four_hermiteGenocchi_le {f : ℝ → ℝ} (hf : ContDiff ℝ 8 f)
    {a b M₈ : ℝ} (hab : a ≤ b)
    (hM₈ : ∀ y ∈ Set.Icc a b, |iteratedDeriv 8 f y| ≤ M₈) :
    ContDiff ℝ 4 (fun x ↦ 24 * Lagrange.hermiteGenocchi 4 f ![a, a, b, b, x]) ∧
      ∀ x ∈ Set.Icc a b,
        |iteratedDeriv 4 (fun t ↦ 24 * Lagrange.hermiteGenocchi 4 f ![a, a, b, b, t]) x| ≤
          (1 / 70 : ℝ) * M₈ := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have hf8 : ContDiff ℝ (((4 : ℕ) + (4 : ℕ∞) : ℕ∞)) f := hf.of_le (by norm_num)
    have hhg : ContDiff ℝ (4 : ℕ) (Lagrange.hermiteGenocchi 4 f) :=
      Lagrange.contDiff_hermiteGenocchi (m := 4) (k := (4 : ℕ)) hf8
    have hpath : ContDiff ℝ 4 (fun x : ℝ ↦ (![a, a, b, b, x] : Fin 5 → ℝ)) := by
      have heq : (fun x : ℝ ↦ (![a, a, b, b, x] : Fin 5 → ℝ)) =
          fun x ↦ Fin.snoc (α := fun _ ↦ ℝ) ![a, a, b, b] x := by
        ext x i; fin_cases i <;> rfl
      rw [heq]; exact contDiff_snoc_const _
    exact contDiff_const.mul (hhg.comp hpath)
  · rw [iteratedDeriv_four_hermiteGenocchi_eq hf a b x, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 576)]
    let w : Fin 9 → ℝ := ![a, a, b, b, x, x, x, x, x]
    have hw_mem : ∀ i : Fin 9, w i ∈ Set.Icc a b := fun i ↦ by
      fin_cases i
      all_goals first | exact left_mem_Icc.mpr hab | exact right_mem_Icc.mpr hab | exact hx
    have hconv : convexHull ℝ (Set.range w) ⊆ Set.Icc a b :=
      (convex_Icc a b).convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hw_mem)
    have hnorm := Lagrange.norm_hermiteGenocchi_le (m := 8) (f := f) (x := w) (M := M₈)
      fun y hy ↦ by simpa [Real.norm_eq_abs] using hM₈ y (hconv hy)
    rw [Real.norm_eq_abs] at hnorm
    have hfac : ((8 : ℕ).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [hfac] at hnorm
    linarith

/-- Uniform fourth-derivative bound $|\mathrm{exampleRolleFourthDeriv}^{(4)}(x)| \le
\frac{1}{70}\,(16\,e^{3\pi/2})$ on $[0, 3\pi/2]$. -/
theorem abs_iteratedDeriv_four_exampleRolleFourthDeriv_le {x : ℝ}
    (hx : x ∈ Set.Icc 0 exampleX1) :
    |iteratedDeriv 4 exampleRolleFourthDeriv x| ≤
      (1 / 70 : ℝ) * (16 * Real.exp exampleX1) := by
  have hM₈ : ∀ y ∈ Set.Icc 0 exampleX1,
      |iteratedDeriv 8 exampleF y| ≤ 16 * Real.exp exampleX1 := fun y hy ↦
    (max_abs_iteratedDeriv_eight_exampleF y hy).trans abs_iteratedDeriv_eight_exampleF_right.le
  have h := (abs_iteratedDeriv_four_hermiteGenocchi_le
    (contDiff_exampleF.of_le (by norm_num)) exampleX1_pos.le hM₈).2 x hx
  rwa [← exampleRolleFourthDeriv_def] at h

end HermiteGenocchiTarget

/-! ### 3. Discrete Goodness-of-Fit Variance $V$ and Least-Squares Polynomial Fits -/

section LeastSquaresAndVariance

/-- Nonnegativity of $B(x) = x^2 (x - 3\pi/2)^2$ on $\mathbb{R}$. -/
theorem examplePolyB_nonneg (x : ℝ) : 0 ≤ examplePolyB x := by
  rw [examplePolyB_eq]; positivity

/-- Sharp uniform upper bound $B(x) \le x_1^4 / 16$ on $[0, x_1]$. -/
theorem examplePolyB_le_on_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 exampleX1) :
    examplePolyB x ≤ exampleX1 ^ 4 / 16 := by
  rw [examplePolyB_eq, show x ^ 2 * (x - exampleX1) ^ 2 = (x * (exampleX1 - x)) ^ 2 by ring]
  have hnn : 0 ≤ x * (exampleX1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hquad : x * (exampleX1 - x) ≤ exampleX1 ^ 2 / 4 := by
    nlinarith [sq_nonneg (x - exampleX1 / 2)]
  exact (pow_le_pow_left₀ hnn hquad 2).trans_eq (by ring)

/-- Pointwise bound $|f(x) - (H_3(x) + E(x))| \le \frac{x_1^4}{384}\,|f^{(4)}(\xi(x)) - H_\xi(x)|$
on $[0, 3\pi/2]$ under `IsHermiteRolleResidual`. -/
theorem abs_exampleF_sub_exampleH3_add_errorTerm_le_of_isHermiteRolleResidual
    {ξ Hξ : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Icc 0 exampleX1)
    (hres : IsHermiteRolleResidual ![0, exampleX1] exampleF exampleH3Poly ξ x) :
    |exampleF x - (exampleH3 x + exampleErrorTerm Hξ x)| ≤
      (exampleX1 ^ 4 / 384) * |iteratedDeriv 4 exampleF (ξ x) - Hξ x| := by
  have heq := abs_sub_hermite_augmented_eq (Hξ := Hξ) hres
  rw [exampleH3Poly_eval, ← exampleErrorTerm_eq_augmentedErrorTerm,
    eval_nodalPoly_exampleNodes] at heq
  have hsq : (x * (x - exampleX1)) ^ 2 = examplePolyB x := by rw [examplePolyB_eq]; ring
  have hfac : ((2 * 1 + 2).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hsq, hfac] at heq
  rw [heq]
  exact mul_le_mul_of_nonneg_right (by linarith [examplePolyB_le_on_Icc hx]) (abs_nonneg _)

/-- Unconditional pointwise bound
$|f(x) - (H_3(x) + E(x))| \le \frac{x_1^4}{384}\,|u(x) - H_\xi(x)|$ on $[0, 3\pi/2]$. -/
theorem abs_exampleF_sub_exampleH3_add_errorTerm_le {Hξ : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Icc 0 exampleX1) :
    |exampleF x - (exampleH3 x + exampleErrorTerm Hξ x)| ≤
      (exampleX1 ^ 4 / 384) * |exampleRolleFourthDeriv x - Hξ x| := by
  rw [exampleF_sub_exampleH3_add_errorTerm_eq, abs_mul, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_nonneg (examplePolyB_nonneg x),
    show |exampleRolleFourthDeriv x - Hξ x| / 24 * examplePolyB x =
      (examplePolyB x / 24) * |exampleRolleFourthDeriv x - Hξ x| by ring]
  exact mul_le_mul_of_nonneg_right (by linarith [examplePolyB_le_on_Icc hx]) (abs_nonneg _)

/-- Discrete maximum pointwise error $\max_i |f(x_i) - \mathrm{approx}(x_i)|$ (`0 < M`). -/
noncomputable def discreteGridMaxError {M : ℕ} (hM : 0 < M) (nodes : Fin M → ℝ)
    (f approx : ℝ → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
    (fun i ↦ |f (nodes i) - approx (nodes i)|)

theorem discreteGridMaxError_def {M : ℕ} (hM : 0 < M) (nodes : Fin M → ℝ) (f approx : ℝ → ℝ) :
    discreteGridMaxError hM nodes f approx =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
        (fun i ↦ |f (nodes i) - approx (nodes i)|) := by rfl

/-- Nodal error bound $|f(x_i) - \mathrm{approx}(x_i)| \le \mathrm{discreteGridMaxError}$. -/
theorem le_discreteGridMaxError {M : ℕ} (hM : 0 < M) (nodes : Fin M → ℝ)
    (f approx : ℝ → ℝ) (i : Fin M) :
    |f (nodes i) - approx (nodes i)| ≤ discreteGridMaxError hM nodes f approx :=
  Finset.le_sup' (fun j ↦ |f (nodes j) - approx (nodes j)|) (Finset.mem_univ i)

/-- Universal upper-bound characterization of `discreteGridMaxError`. -/
@[simp, grind =]
theorem discreteGridMaxError_le_iff {M : ℕ} (hM : 0 < M) (nodes : Fin M → ℝ)
    (f approx : ℝ → ℝ) {B : ℝ} :
    discreteGridMaxError hM nodes f approx ≤ B ↔
      ∀ i : Fin M, |f (nodes i) - approx (nodes i)| ≤ B := by
  simp [discreteGridMaxError_def]

/-- Nonnegativity of `discreteGridMaxError`. -/
theorem discreteGridMaxError_nonneg {M : ℕ} (hM : 0 < M) (nodes : Fin M → ℝ)
    (f approx : ℝ → ℝ) :
    0 ≤ discreteGridMaxError hM nodes f approx :=
  (abs_nonneg _).trans (le_discreteGridMaxError hM nodes f approx ⟨0, hM⟩)

/-- Discrete goodness-of-fit variance
$V = \frac{1}{M}\sqrt{\sum_i (\mathrm{target}(x_i) - \mathrm{approx}(x_i))^2}$ from Section 5.1. -/
noncomputable def discreteFitVariance {M : ℕ} (nodes : Fin M → ℝ)
    (target approx : ℝ → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin M, (target (nodes i) - approx (nodes i)) ^ 2) / (M : ℝ)

theorem discreteFitVariance_def {M : ℕ} (nodes : Fin M → ℝ) (target approx : ℝ → ℝ) :
    discreteFitVariance nodes target approx =
      Real.sqrt (∑ i : Fin M, (target (nodes i) - approx (nodes i)) ^ 2) / (M : ℝ) := by rfl

/-- Nonnegativity of `discreteFitVariance`. -/
theorem discreteFitVariance_nonneg {M : ℕ} (nodes : Fin M → ℝ) (target approx : ℝ → ℝ) :
    0 ≤ discreteFitVariance nodes target approx :=
  div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg M)

/-- For `0 < M`, `discreteFitVariance = 0` iff `approx` agrees with `target` at every node. -/
theorem discreteFitVariance_eq_zero_iff {M : ℕ} (hM : 0 < M) (nodes : Fin M → ℝ)
    (target approx : ℝ → ℝ) :
    discreteFitVariance nodes target approx = 0 ↔
      ∀ i : Fin M, approx (nodes i) = target (nodes i) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsum_nn : 0 ≤ ∑ i : Fin M, (target (nodes i) - approx (nodes i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [discreteFitVariance_def, div_eq_zero_iff, or_iff_left hM_ne,
    Real.sqrt_eq_zero hsum_nn, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · linarith [sq_eq_zero_iff.mp (h i (Finset.mem_univ i))]
  · rw [h i, sub_self, sq, mul_zero]

/-- Pointwise nodal residual bound $|\mathrm{target}(x_i) - \mathrm{approx}(x_i)| \le M \cdot V$. -/
theorem abs_sub_le_mul_discreteFitVariance {M : ℕ} (nodes : Fin M → ℝ)
    (target approx : ℝ → ℝ) (i : Fin M) :
    |target (nodes i) - approx (nodes i)| ≤
      (M : ℝ) * discreteFitVariance nodes target approx := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  rw [discreteFitVariance_def, mul_div_cancel₀ _ hM_ne, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun j ↦ (target (nodes j) - approx (nodes j)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- **Quantitative relation between `discreteGridMaxError` and `discreteFitVariance`
(`IsHermiteRolleResidual` form):**
$\max_i |f(x_i) - (H_3(x_i) + E(x_i))| \le \frac{x_1^4}{384}\,M\,V$. -/
theorem discreteGridMaxError_le_discreteFitVariance_of_isHermiteRolleResidual
    {M : ℕ} (hM : 0 < M) {nodes : Fin M → ℝ}
    (hnodes : ∀ i : Fin M, nodes i ∈ Set.Icc 0 exampleX1) {ξ : ℝ → ℝ}
    (hres : ∀ i : Fin M,
      IsHermiteRolleResidual ![0, exampleX1] exampleF exampleH3Poly ξ (nodes i))
    (Hξ : ℝ → ℝ) :
    discreteGridMaxError hM nodes exampleF (fun t ↦ exampleH3 t + exampleErrorTerm Hξ t) ≤
      (exampleX1 ^ 4 / 384) * (M : ℝ) *
        discreteFitVariance nodes (fun t ↦ iteratedDeriv 4 exampleF (ξ t)) Hξ := by
  rw [discreteGridMaxError_le_iff]
  intro i
  have h1 := abs_exampleF_sub_exampleH3_add_errorTerm_le_of_isHermiteRolleResidual
    (Hξ := Hξ) (hnodes i) (hres i)
  have h2 := abs_sub_le_mul_discreteFitVariance nodes
    (fun t ↦ iteratedDeriv 4 exampleF (ξ t)) Hξ i
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)

/-- Unconditional quantitative bound between `discreteGridMaxError` and `discreteFitVariance` in
terms of `exampleRolleFourthDeriv`. -/
theorem discreteGridMaxError_le_discreteFitVariance
    {M : ℕ} (hM : 0 < M) {nodes : Fin M → ℝ}
    (hnodes : ∀ i : Fin M, nodes i ∈ Set.Icc 0 exampleX1) (Hξ : ℝ → ℝ) :
    discreteGridMaxError hM nodes exampleF (fun t ↦ exampleH3 t + exampleErrorTerm Hξ t) ≤
      (exampleX1 ^ 4 / 384) * (M : ℝ) *
        discreteFitVariance nodes exampleRolleFourthDeriv Hξ := by
  rw [discreteGridMaxError_le_iff]
  intro i
  have h1 := abs_exampleF_sub_exampleH3_add_errorTerm_le (Hξ := Hξ) (hnodes i)
  have h2 := abs_sub_le_mul_discreteFitVariance nodes exampleRolleFourthDeriv Hξ i
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)

private noncomputable def polyOfCoeffs {d : ℕ} (c : Fin (d + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (d + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private lemma natDegree_polyOfCoeffs_le {d : ℕ} (c : Fin (d + 1) → ℝ) :
    (polyOfCoeffs c).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp; omega)

private lemma eval_polyOfCoeffs {d : ℕ} (c : Fin (d + 1) → ℝ) (x : ℝ) :
    (polyOfCoeffs c).eval x = MeasureTheory.l2Approx (MeasureTheory.monomialBasis (d + 1)) c x := by
  simp [polyOfCoeffs, MeasureTheory.l2Approx_def, MeasureTheory.monomialBasis_apply,
    Polynomial.eval_finsetSum]

private lemma coeff_polyOfCoeffs {d : ℕ} (c : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    (polyOfCoeffs c).coeff (i : ℕ) = c i := by
  rw [polyOfCoeffs, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hji
    have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hji (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma polyOfCoeffs_coeff_eq_self {d : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    polyOfCoeffs (d := d) (fun i : Fin (d + 1) ↦ q.coeff (i : ℕ)) = q := by
  ext k
  by_cases hk : k < d + 1
  · simpa using coeff_polyOfCoeffs (fun i : Fin (d + 1) ↦ q.coeff (i : ℕ)) ⟨k, hk⟩
  · have hk1 : (polyOfCoeffs (d := d) (fun i : Fin (d + 1) ↦ q.coeff (i : ℕ))).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_polyOfCoeffs_le _).trans_lt (by omega))
    rw [hk1, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- **Continuous $L^2([0, 3\pi/2])$ least-squares polynomial existence and uniqueness
(coefficient form).** -/
theorem existsUnique_l2LeastSquares_poly_fit (d : ℕ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 exampleX1)) :
    ∃! c : Fin (d + 1) → ℝ,
      MeasureTheory.IsL2LeastSquaresCoeff 0 exampleX1 u
        (MeasureTheory.monomialBasis (d + 1)) c :=
  MeasureTheory.existsUnique_isL2LeastSquaresCoeff exampleX1_pos hu
    (fun i ↦ MeasureTheory.continuousOn_monomialBasis (d + 1) i _)
    (MeasureTheory.linearIndependent_monomialBasis exampleX1_pos (d + 1))

/-- **Continuous $L^2([0, 3\pi/2])$ least-squares polynomial existence and uniqueness
(`ℝ[X]` form).** -/
theorem existsUnique_l2LeastSquares_poly_of_natDegree_le (d : ℕ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 exampleX1)) :
    ∃! p : ℝ[X], p.natDegree ≤ d ∧
      ∀ q : ℝ[X], q.natDegree ≤ d →
        ∫ x in (0 : ℝ)..exampleX1, (u x - p.eval x) ^ 2 ≤
          ∫ x in (0 : ℝ)..exampleX1, (u x - q.eval x) ^ 2 := by
  obtain ⟨c, hc, hc_uniq⟩ := existsUnique_l2LeastSquares_poly_fit d hu
  refine ⟨polyOfCoeffs c, ⟨natDegree_polyOfCoeffs_le c, fun q hq ↦ ?_⟩, ?_⟩
  · let cq : Fin (d + 1) → ℝ := fun i ↦ q.coeff (i : ℕ)
    have hq_eq : ∀ x, q.eval x =
        MeasureTheory.l2Approx (MeasureTheory.monomialBasis (d + 1)) cq x :=
      fun x ↦ by rw [← polyOfCoeffs_coeff_eq_self hq, eval_polyOfCoeffs]
    simpa only [eval_polyOfCoeffs, hq_eq, ← MeasureTheory.l2ApproxError_def] using
      MeasureTheory.isL2LeastSquaresCoeff_iff.mp hc cq
  · rintro p' ⟨hp'_deg, hp'_min⟩
    let cp' : Fin (d + 1) → ℝ := fun i ↦ p'.coeff (i : ℕ)
    have hp'_eq : polyOfCoeffs cp' = p' := polyOfCoeffs_coeff_eq_self hp'_deg
    have hcp'_ls : MeasureTheory.IsL2LeastSquaresCoeff 0 exampleX1 u
        (MeasureTheory.monomialBasis (d + 1)) cp' := by
      rw [MeasureTheory.isL2LeastSquaresCoeff_iff]
      intro c'
      have hp'_ev : ∀ x, p'.eval x =
          MeasureTheory.l2Approx (MeasureTheory.monomialBasis (d + 1)) cp' x :=
        fun x ↦ by rw [← hp'_eq, eval_polyOfCoeffs]
      simpa only [hp'_ev, eval_polyOfCoeffs, ← MeasureTheory.l2ApproxError_def] using
        hp'_min (polyOfCoeffs c') (natDegree_polyOfCoeffs_le c')
    rw [← hp'_eq, hc_uniq cp' hcp'_ls]

/-- Unconditional $L^2([0, 3\pi/2])$ least-squares existence and uniqueness for
`exampleRolleFourthDeriv` at every degree $d \in \mathbb{N}$ (including $d = 5, 7, 9, 11$). -/
theorem existsUnique_l2LeastSquares_exampleRolleFourthDeriv (d : ℕ) :
    ∃! p : ℝ[X], p.natDegree ≤ d ∧
      (∀ q : ℝ[X], q.natDegree ≤ d →
        ∫ x in (0 : ℝ)..exampleX1, (exampleRolleFourthDeriv x - p.eval x) ^ 2 ≤
          ∫ x in (0 : ℝ)..exampleX1, (exampleRolleFourthDeriv x - q.eval x) ^ 2) ∧
      (exampleErrorPoly p).natDegree ≤ d + 4 := by
  obtain ⟨p, ⟨hp_deg, hp_min⟩, hp_uniq⟩ :=
    existsUnique_l2LeastSquares_poly_of_natDegree_le d
      contDiff_exampleRolleFourthDeriv.continuous.continuousOn
  refine ⟨p, ⟨hp_deg, hp_min, (natDegree_exampleErrorPoly_le p).trans (by omega)⟩,
    fun q ⟨hq_deg, hq_min, _⟩ ↦ hp_uniq q ⟨hq_deg, hq_min⟩⟩

/-- **Degree antitonicity of continuous $L^2$ least-squares polynomial error.** -/
theorem l2ApproxError_poly_anti {a b : ℝ} {u : ℝ → ℝ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (c₁ : Fin (d₁ + 1) → ℝ) {c₂ : Fin (d₂ + 1) → ℝ}
    (hc₂ : MeasureTheory.IsL2LeastSquaresCoeff a b u (MeasureTheory.monomialBasis (d₂ + 1)) c₂) :
    MeasureTheory.l2ApproxError a b u (MeasureTheory.monomialBasis (d₂ + 1)) c₂ ≤
      MeasureTheory.l2ApproxError a b u (MeasureTheory.monomialBasis (d₁ + 1)) c₁ := by
  let c₁' : Fin (d₂ + 1) → ℝ := fun j ↦ (polyOfCoeffs c₁).coeff (j : ℕ)
  have hpoly : polyOfCoeffs c₁' = polyOfCoeffs c₁ :=
    polyOfCoeffs_coeff_eq_self ((natDegree_polyOfCoeffs_le c₁).trans hd)
  have heval : ∀ x : ℝ,
      MeasureTheory.l2Approx (MeasureTheory.monomialBasis (d₂ + 1)) c₁' x =
        MeasureTheory.l2Approx (MeasureTheory.monomialBasis (d₁ + 1)) c₁ x := fun x ↦ by
    rw [← eval_polyOfCoeffs, ← eval_polyOfCoeffs, hpoly]
  have herr : MeasureTheory.l2ApproxError a b u (MeasureTheory.monomialBasis (d₂ + 1)) c₁' =
      MeasureTheory.l2ApproxError a b u (MeasureTheory.monomialBasis (d₁ + 1)) c₁ := by
    simp only [MeasureTheory.l2ApproxError_def, heval]
  rw [← herr]
  exact MeasureTheory.isL2LeastSquaresCoeff_iff.mp hc₂ c₁'

/-- **Existence of discrete least-squares polynomial fits of degree $\le d$** minimizing
`discreteFitVariance`, proved via the discrete normal equations $(A^{\mathsf{T}} A) c =
A^{\mathsf{T}} y$. -/
theorem exists_discreteLeastSquares_poly_of_natDegree_le {M : ℕ}
    (nodes : Fin M → ℝ) (target : ℝ → ℝ) (d : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧
      ∀ q : ℝ[X], q.natDegree ≤ d →
        discreteFitVariance nodes target (fun t ↦ p.eval t) ≤
          discreteFitVariance nodes target (fun t ↦ q.eval t) := by
  let A : Matrix (Fin M) (Fin (d + 1)) ℝ := Matrix.of fun i k ↦ (nodes i) ^ (k : ℕ)
  let y : Fin M → ℝ := fun i ↦ target (nodes i)
  have hle :
      LinearMap.range (A.transpose * A).mulVecLin ≤ LinearMap.range A.transpose.mulVecLin := by
    rintro _ ⟨c, rfl⟩
    exact ⟨A.mulVec c, Matrix.mulVec_mulVec c A.transpose A⟩
  have hfin : Module.finrank ℝ (LinearMap.range (A.transpose * A).mulVecLin) =
      Module.finrank ℝ (LinearMap.range A.transpose.mulVecLin) := by
    change (A.transpose * A).rank = A.transpose.rank
    rw [Matrix.rank_transpose_mul_self, Matrix.rank_transpose]
  have hrange : LinearMap.range (A.transpose * A).mulVecLin =
      LinearMap.range A.transpose.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle hfin
  have hy_mem : A.transpose.mulVec y ∈ LinearMap.range (A.transpose * A).mulVecLin := by
    rw [hrange]
    exact ⟨y, rfl⟩
  obtain ⟨c, hc⟩ := hy_mem
  have hA_eval : ∀ b : Fin (d + 1) → ℝ, ∀ i : Fin M,
      (A.mulVec b) i = (polyOfCoeffs b).eval (nodes i) := fun b i ↦ by
    simp [A, Matrix.mulVec, dotProduct, eval_polyOfCoeffs, MeasureTheory.l2Approx_def,
      MeasureTheory.monomialBasis_apply, mul_comm]
  refine ⟨polyOfCoeffs c, natDegree_polyOfCoeffs_le c, fun q hq ↦ ?_⟩
  let cq : Fin (d + 1) → ℝ := fun k ↦ q.coeff (k : ℕ)
  let δ : Fin (d + 1) → ℝ := cq - c
  let r : Fin M → ℝ := y - A.mulVec c
  have horth : ∑ i : Fin M, r i * (A.mulVec δ) i = 0 := by
    change dotProduct r (A.mulVec δ) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hAtr : A.transpose.mulVec r = 0 := by
      dsimp only [r]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      change A.transpose.mulVec y - (A.transpose * A).mulVecLin c = 0
      rw [hc, sub_self]
    rw [hAtr, zero_dotProduct]
  have hsum_le : ∑ i : Fin M, (target (nodes i) - (polyOfCoeffs c).eval (nodes i)) ^ 2 ≤
      ∑ i : Fin M, (target (nodes i) - q.eval (nodes i)) ^ 2 := by
    have hq_ev : ∀ i : Fin M, q.eval (nodes i) = (A.mulVec cq) i := fun i ↦ by
      rw [hA_eval, polyOfCoeffs_coeff_eq_self hq]
    have hsplit : ∑ i : Fin M, (target (nodes i) - q.eval (nodes i)) ^ 2 =
        ∑ i : Fin M, r i ^ 2 - 2 * ∑ i : Fin M, r i * (A.mulVec δ) i +
          ∑ i : Fin M, ((A.mulVec δ) i) ^ 2 := by
      have hpt : ∀ i : Fin M, (target (nodes i) - q.eval (nodes i)) ^ 2 =
          (r i ^ 2 - 2 * (r i * (A.mulVec δ) i)) + ((A.mulVec δ) i) ^ 2 := fun i ↦ by
        have hδ : (A.mulVec δ) i = (A.mulVec cq) i - (A.mulVec c) i := by
          dsimp only [δ]; rw [Matrix.mulVec_sub]; rfl
        have hr_i : r i = target (nodes i) - (A.mulVec c) i := rfl
        rw [hq_ev i, hr_i, hδ]
        ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc_eq : ∑ i : Fin M, (target (nodes i) - (polyOfCoeffs c).eval (nodes i)) ^ 2 =
        ∑ i : Fin M, r i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hr_i : r i = target (nodes i) - (A.mulVec c) i := rfl
        rw [hr_i, hA_eval]
    have hnn : 0 ≤ ∑ i : Fin M, ((A.mulVec δ) i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  rw [discreteFitVariance_def, discreteFitVariance_def]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hsum_le) (Nat.cast_nonneg M)

/-- **Degree antitonicity of discrete least-squares fit variance $V$.** -/
theorem discreteFitVariance_poly_anti {M : ℕ} {nodes : Fin M → ℝ} {target : ℝ → ℝ}
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {p₁ p₂ : ℝ[X]} (hp₁ : p₁.natDegree ≤ d₁)
    (hp₂ : ∀ q : ℝ[X], q.natDegree ≤ d₂ →
      discreteFitVariance nodes target (fun t ↦ p₂.eval t) ≤
        discreteFitVariance nodes target (fun t ↦ q.eval t)) :
    discreteFitVariance nodes target (fun t ↦ p₂.eval t) ≤
      discreteFitVariance nodes target (fun t ↦ p₁.eval t) :=
  hp₂ p₁ (hp₁.trans hd)

end LeastSquaresAndVariance

end Papers.arxiv_2303_04882
