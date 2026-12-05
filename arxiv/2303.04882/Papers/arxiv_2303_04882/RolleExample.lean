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
public import Papers.arxiv_2303_04882.ExampleCalculus
public import Papers.arxiv_2303_04882.ODETheory

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import PaperLib.Analysis.Calculus.HermiteGenocchi.Regularity
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2303_04882.ExampleBounds

/-!
# Section 4 Numerical Example: Hermite Rolle Differential Equation (`arXiv:2303.04882`)

This module connects the general univariate osculatory Hermite interpolation theory and the general
Rolle ordinary differential equation theory from `Papers.arxiv_2303_04882.ODETheory` to the
concrete Section 4 example $f(x) = e^x \sin x$ on the interpolation nodes
$x_0 = 0, x_1 = 3\pi/2$ in J. S. C. Prentice, `arXiv:2303.04882` (2023-03-08).

Specifically:
1. We identify `Papers.arxiv_2303_04882.exampleH3Poly` with the canonical cubic Hermite
   interpolant `Lagrange.hermiteInterpolant`, verify the $4 \times 4$ cubic Hermite Vandermonde
   linear system and its nonvanishing determinant, and identify the squared nodal polynomial
   $Q_1(x)^2$ with `Papers.arxiv_2303_04882.examplePolyB`.
2. We prove that the general Section 3 vector field `Papers.arxiv_2303_04882.rolleODEVectorField`
   specialized to `(exampleNodes, exampleF, exampleH3Poly)` equals the explicit Section 4
   differential equation vector field `Papers.arxiv_2303_04882.exampleODEVectorField`, and
   rewrite `Papers.arxiv_2303_04882.IsHermiteRolleResidual` in the explicit Section 4 form
   $\Delta(x \mid H_3) = -\frac{1}{6} e^{\xi(x)} \sin(\xi(x))\,B(x)$.
3. Using the coalescent Hermite--Genocchi simplex integral
   `Papers.arxiv_2303_04882.exampleHGTarget`, we prove that the normalized error
   $-6\,\Delta(x)/B(x)$ extends smoothly (and real-analytically) across both interpolation nodes
   $0$ and $3\pi/2$ and maps the entire closed interval $[0, 3\pi/2]$ strictly into
   $(f(3\pi/2), f(3\pi/4))$.
4. We classify all solutions $\xi \in [0, 3\pi/2]$ of the initial residual equation at
   $x_z = 10^{-5}$ into the two unique roots $\xi_1 \in (0.9022, 0.90225)$ and
   $\xi_2 \in (3.0498, 3.04985)$, prove that the ODE branch starting at $\xi_1$ becomes strictly
   negative by $x = 2.75$ (violating $0 < \xi(x) < 3\pi/2$), and construct the globally unique
   acceptable continuous Rolle function `Papers.arxiv_2303_04882.exampleRolleFn` on $[0, 3\pi/2]$
   together with its ODE differentiability on $(0, 3\pi/2)$ and $C^4$ regularity of
   $x \mapsto f^{(4)}(\xi(x))$ on $[0, 3\pi/2]$.

## Main declarations

* **Cubic Hermite interpolation and linear system**:
  `Papers.arxiv_2303_04882.exampleNodes`,
  `Papers.arxiv_2303_04882.strictMono_exampleNodes`,
  `Papers.arxiv_2303_04882.exampleH3Poly_eq_hermiteInterpolant`,
  `Papers.arxiv_2303_04882.hermiteCubicMatrix_mulVec_exampleCoeffs`,
  `Papers.arxiv_2303_04882.det_hermiteCubicMatrix_example_ne_zero`,
  `Papers.arxiv_2303_04882.existsUnique_hermiteCubicMatrix_example`,
  `Papers.arxiv_2303_04882.nodalPoly_exampleNodes_sq_eval`.
* **Section 4 Rolle differential equation**:
  `Papers.arxiv_2303_04882.exampleODEVectorField`,
  `Papers.arxiv_2303_04882.rolleODEVectorField_example_eq`,
  `Papers.arxiv_2303_04882.isHermiteRolleResidual_example_iff`.
* **Smooth Hermite--Genocchi bridge and strict range bounds**:
  `Papers.arxiv_2303_04882.exampleHGTarget`,
  `Papers.arxiv_2303_04882.exampleHGTarget_eq_neg_six_mul_hermiteGenocchi`,
  `Papers.arxiv_2303_04882.contDiff_infty_exampleHGTarget`,
  `Papers.arxiv_2303_04882.contDiff_exampleHGTarget`,
  `Papers.arxiv_2303_04882.exampleDelta_div_examplePolyB_eq_hermiteGenocchi`,
  `Papers.arxiv_2303_04882.exampleTargetRatio_eq_exampleHGTarget`,
  `Papers.arxiv_2303_04882.exampleF_le_threeQuarterPi`,
  `Papers.arxiv_2303_04882.exampleF_right_le`,
  `Papers.arxiv_2303_04882.exampleHGTarget_mem_Ioo`.
* **Initial-value problem classification, branch rejection, and acceptable Rolle function**:
  `Papers.arxiv_2303_04882.example_xz_two_roots`,
  `Papers.arxiv_2303_04882.example_rejected_branch`,
  `Papers.arxiv_2303_04882.exampleRolleFn`,
  `Papers.arxiv_2303_04882.exampleRolleFn_mem_Ioo`,
  `Papers.arxiv_2303_04882.exampleRolleFn_pos_and_lt`,
  `Papers.arxiv_2303_04882.abs_exampleRolleFn_at_xz_sub_lt`,
  `Papers.arxiv_2303_04882.isHermiteRolleResidual_exampleRolleFn`,
  `Papers.arxiv_2303_04882.exampleF_comp_exampleRolleFn`,
  `Papers.arxiv_2303_04882.iteratedDeriv_four_exampleF_comp_exampleRolleFn`,
  `Papers.arxiv_2303_04882.hasDerivAt_exampleRolleFn`,
  `Papers.arxiv_2303_04882.continuousOn_exampleRolleFn`,
  `Papers.arxiv_2303_04882.contDiffOn_exampleRolleFn_iteratedDeriv4`,
  `Papers.arxiv_2303_04882.eqOn_exampleRolleFn_of_isHermiteRolleResidual`.

## Source correspondence

* `arXiv:2303.04882` (2023-03-08), Section 4 (`Hermite_Rolle_Function_arXiv.tex`, lines 135--237),
  including the $4 \times 4$ Hermite linear system (lines 147--175), equation `\label{DE example 1}`
  (lines 187--199), initial root determination at $x_z = 10^{-5}$ (lines 207--223), rejection of
  $\xi_z = 0.9022$ (lines 223--227), and global acceptance of the branch from $\xi_z = 3.0498$
  (lines 227--236).

## Formalization Notes

None (note: line 145 prints $c^x$ for the linear term $cx$, corrected in lines 180 and 188).
-/

public section

namespace Papers.arxiv_2303_04882

open Filter Function MeasureTheory Polynomial Set
open scoped ContDiff Matrix Polynomial Topology

/-! ### 1. Connection to `Lagrange.hermiteInterpolant` and the $4 \times 4$ Cubic System -/

/-- The Section 4 Hermite interpolation node tuple $(x_0, x_1) = (0, 3\pi/2)$. -/
noncomputable def exampleNodes : Fin 2 → ℝ :=
  ![0, exampleX1]

theorem exampleNodes_def : exampleNodes = ![0, exampleX1] := by rfl

@[simp, grind =]
theorem exampleNodes_zero : exampleNodes 0 = 0 := by rfl

@[simp, grind =]
theorem exampleNodes_one : exampleNodes 1 = exampleX1 := by rfl

/-- The Section 4 node tuple $(0, 3\pi/2)$ is strictly increasing. -/
theorem strictMono_exampleNodes : StrictMono exampleNodes := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · simpa using exampleX1_pos
  · exact absurd hij (by decide)
  · exact absurd hij (lt_irrefl _)

private lemma exampleH3Poly_derivative_eval (x : ℝ) :
    exampleH3Poly.derivative.eval x = deriv exampleH3 x := by
  have hfn : (fun t ↦ exampleH3Poly.eval t) = exampleH3 := funext exampleH3Poly_eval
  rw [← (exampleH3Poly.hasDerivAt x).deriv, hfn]

private lemma natDegree_exampleH3Poly_le : exampleH3Poly.natDegree ≤ 3 := by
  rw [exampleH3Poly_def]
  have h1 : (Polynomial.C exampleA * Polynomial.X ^ 3).natDegree ≤ 3 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have h2 : (Polynomial.C exampleB * Polynomial.X ^ 2).natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have h12 :
      (Polynomial.C exampleA * Polynomial.X ^ 3 +
        Polynomial.C exampleB * Polynomial.X ^ 2).natDegree ≤ 3 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le h1 (by omega))
  exact (Polynomial.natDegree_add_le _ _).trans (max_le h12 (by simp))

private lemma fin_two_cases (k : Fin 2) : k = 0 ∨ k = 1 :=
  match k with
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl

/-- `exampleH3Poly` coincides with the canonical osculatory Hermite interpolant
`Lagrange.hermiteInterpolant` of $f(x) = e^x \sin x$ on $(0, 3\pi/2)$. -/
theorem exampleH3Poly_eq_hermiteInterpolant :
    exampleH3Poly =
      Lagrange.hermiteInterpolant exampleNodes
        (exampleF ∘ exampleNodes) (deriv exampleF ∘ exampleNodes) := by
  refine Lagrange.eq_hermiteInterpolant_of_natDegree_le strictMono_exampleNodes.injective
    natDegree_exampleH3Poly_le (fun k ↦ ?_) (fun k ↦ ?_)
  · rcases fin_two_cases k with rfl | rfl
    · rw [exampleNodes_zero, Function.comp_apply, exampleNodes_zero, exampleH3Poly_eval,
        exampleH3_interp_left]
    · rw [exampleNodes_one, Function.comp_apply, exampleNodes_one, exampleH3Poly_eval,
        exampleH3_interp_right]
  · rcases fin_two_cases k with rfl | rfl
    · rw [exampleNodes_zero, Function.comp_apply, exampleNodes_zero, exampleH3Poly_derivative_eval,
        exampleH3_deriv_left]
    · rw [exampleNodes_one, Function.comp_apply, exampleNodes_one, exampleH3Poly_derivative_eval,
        exampleH3_deriv_right]

/-- The cubic coefficient vector `(exampleA, exampleB, exampleC, exampleD)` solves the Section 4
$4 \times 4$ Hermite linear system at $(0, 3\pi/2)$. -/
theorem hermiteCubicMatrix_mulVec_exampleCoeffs :
    Lagrange.hermiteCubicMatrix (0 : ℝ) exampleX1 *ᵥ
        ![exampleA, exampleB, exampleC, exampleD] =
      ![exampleF 0, exampleF exampleX1, deriv exampleF 0, deriv exampleF exampleX1] := by
  rw [Lagrange.hermiteCubicMatrix_mulVec_eq_iff exampleX1_ne_zero.symm]
  have hf_vec : ![exampleF 0, exampleF exampleX1] = exampleF ∘ exampleNodes := by
    ext i; fin_cases i <;> rfl
  have hdf_vec : ![deriv exampleF 0, deriv exampleF exampleX1] = deriv exampleF ∘ exampleNodes := by
    ext i; fin_cases i <;> rfl
  rw [← exampleNodes_def, hf_vec, hdf_vec, ← exampleH3Poly_eq_hermiteInterpolant,
    exampleH3Poly_def, exampleC_def, exampleD_def]
  simp

/-- Nonvanishing of the $4 \times 4$ cubic Hermite matrix determinant at $(0, 3\pi/2)$. -/
theorem det_hermiteCubicMatrix_example_ne_zero :
    (Lagrange.hermiteCubicMatrix (0 : ℝ) exampleX1).det ≠ 0 := by
  rw [Lagrange.det_hermiteCubicMatrix, sub_zero, neg_ne_zero]
  exact pow_ne_zero 4 exampleX1_ne_zero

/-- Unique solvability of the Section 4 $4 \times 4$ cubic Hermite linear system:
`![exampleA, exampleB, exampleC, exampleD]` is the unique coefficient vector satisfying the nodal
value and derivative equations at $(0, 3\pi/2)$. -/
theorem existsUnique_hermiteCubicMatrix_example :
    ∃! v : Fin 4 → ℝ,
      Lagrange.hermiteCubicMatrix (0 : ℝ) exampleX1 *ᵥ v =
        ![exampleF 0, exampleF exampleX1, deriv exampleF 0, deriv exampleF exampleX1] := by
  refine ⟨![exampleA, exampleB, exampleC, exampleD], hermiteCubicMatrix_mulVec_exampleCoeffs, ?_⟩
  intro v hv
  have hv_eta : v = ![v 0, v 1, v 2, v 3] := by
    ext i; fin_cases i <;> rfl
  rw [hv_eta] at hv ⊢
  have hp_v := (Lagrange.hermiteCubicMatrix_mulVec_eq_iff exampleX1_ne_zero.symm
    (exampleF 0) (exampleF exampleX1) (deriv exampleF 0) (deriv exampleF exampleX1)
    (v 0) (v 1) (v 2) (v 3)).mp hv
  have hp_ex := (Lagrange.hermiteCubicMatrix_mulVec_eq_iff exampleX1_ne_zero.symm
    (exampleF 0) (exampleF exampleX1) (deriv exampleF 0) (deriv exampleF exampleX1)
    exampleA exampleB exampleC exampleD).mp hermiteCubicMatrix_mulVec_exampleCoeffs
  have hp_eq := hp_v.trans hp_ex.symm
  have hc3 : v 0 = exampleA := by
    simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using
      congrArg (fun p : ℝ[X] ↦ p.coeff 3) hp_eq
  have hc2 : v 1 = exampleB := by
    simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using
      congrArg (fun p : ℝ[X] ↦ p.coeff 2) hp_eq
  have hc1 : v 2 = exampleC := by
    simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using
      congrArg (fun p : ℝ[X] ↦ p.coeff 1) hp_eq
  have hc0 : v 3 = exampleD := by
    simpa [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using
      congrArg (fun p : ℝ[X] ↦ p.coeff 0) hp_eq
  rw [hc3, hc2, hc1, hc0]

/-- Evaluation of the squared nodal polynomial $Q_1(x)^2 = (x - 0)^2 (x - 3\pi/2)^2$ equals
`examplePolyB x`. -/
theorem nodalPoly_exampleNodes_sq_eval (x : ℝ) :
    ((nodalPoly exampleNodes).eval x) ^ 2 = examplePolyB x := by
  rw [eval_nodalPoly, Fin.prod_univ_two, exampleNodes_zero, exampleNodes_one, sub_zero, mul_pow,
    examplePolyB_eq]

private lemma two_mul_nodalPoly_exampleNodes_deriv_eval (x : ℝ) :
    2 * (nodalPoly exampleNodes).eval x * (nodalPoly exampleNodes).derivative.eval x =
      examplePolyA x := by
  have hp := (nodalPoly exampleNodes).hasDerivAt x
  have hmul : HasDerivAt (fun s ↦ (nodalPoly exampleNodes).eval s * (nodalPoly exampleNodes).eval s)
      ((nodalPoly exampleNodes).derivative.eval x * (nodalPoly exampleNodes).eval x +
        (nodalPoly exampleNodes).eval x * (nodalPoly exampleNodes).derivative.eval x) x :=
    hp.mul hp
  have hfn : (fun s ↦ (nodalPoly exampleNodes).eval s * (nodalPoly exampleNodes).eval s) =
      examplePolyB := by
    ext s
    rw [← sq, nodalPoly_exampleNodes_sq_eval]
  rw [hfn] at hmul
  have huniq := hmul.unique (hasDerivAt_examplePolyB x)
  linarith

/-! ### 2. Exact Section 4 Rolle Differential Equation -/

/-- The explicit Section 4 Rolle differential equation vector field:
$$\frac{18 a x^2 + 12 b x + 6 c - 6 e^x (\sin x + \cos x) - A(x) e^\xi \sin \xi}{
  B(x) e^\xi (\sin \xi + \cos \xi)}.$$ -/
noncomputable def exampleODEVectorField (x ξ : ℝ) : ℝ :=
  (18 * exampleA * x ^ 2 + 12 * exampleB * x + 6 * exampleC -
      6 * Real.exp x * (Real.sin x + Real.cos x) -
      examplePolyA x * Real.exp ξ * Real.sin ξ) /
    (examplePolyB x * Real.exp ξ * (Real.sin ξ + Real.cos ξ))

theorem exampleODEVectorField_def (x ξ : ℝ) :
    exampleODEVectorField x ξ =
      (18 * exampleA * x ^ 2 + 12 * exampleB * x + 6 * exampleC -
          6 * Real.exp x * (Real.sin x + Real.cos x) -
          examplePolyA x * Real.exp ξ * Real.sin ξ) /
        (examplePolyB x * Real.exp ξ * (Real.sin ξ + Real.cos ξ)) := by
  rfl

@[simp, grind =]
theorem exampleODEVectorField_apply (x ξ : ℝ) :
    exampleODEVectorField x ξ =
      (18 * exampleA * x ^ 2 + 12 * exampleB * x + 6 * exampleC -
          6 * Real.exp x * (Real.sin x + Real.cos x) -
          examplePolyA x * Real.exp ξ * Real.sin ξ) /
        (examplePolyB x * Real.exp ξ * (Real.sin ξ + Real.cos ξ)) := by
  rfl

/-- Exact identification of the general `rolleODEVectorField` specialized to
`(exampleNodes, exampleF, exampleH3Poly)` with the explicit Section 4 formula
`exampleODEVectorField`. -/
theorem rolleODEVectorField_example_eq (x ξ : ℝ) :
    rolleODEVectorField exampleNodes exampleF exampleH3Poly x ξ = exampleODEVectorField x ξ := by
  rw [rolleODEVectorField_apply, exampleODEVectorField_apply]
  have hfac : ((2 * 1 + 2).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  have hdf : deriv exampleF x = Real.exp x * (Real.sin x + Real.cos x) :=
    (hasDerivAt_exampleF x).deriv
  have hdH : exampleH3Poly.derivative.eval x = 3 * exampleA * x ^ 2 + 2 * exampleB * x + 1 := by
    rw [exampleH3Poly_derivative_eval, (hasDerivAt_exampleH3 x).deriv]
  have hQprime :
      2 * iteratedDeriv (2 * 1 + 2) exampleF ξ * (nodalPoly exampleNodes).eval x *
          (nodalPoly exampleNodes).derivative.eval x =
        iteratedDeriv 4 exampleF ξ * examplePolyA x := by
    calc
      2 * iteratedDeriv (2 * 1 + 2) exampleF ξ * (nodalPoly exampleNodes).eval x *
            (nodalPoly exampleNodes).derivative.eval x
          = iteratedDeriv 4 exampleF ξ *
              (2 * (nodalPoly exampleNodes).eval x *
                (nodalPoly exampleNodes).derivative.eval x) := by ring
      _ = iteratedDeriv 4 exampleF ξ * examplePolyA x := by
          rw [two_mul_nodalPoly_exampleNodes_deriv_eval]
  rw [hfac, hdf, hdH, hQprime, iteratedDeriv_four_exampleF, nodalPoly_exampleNodes_sq_eval,
    show 2 * 1 + 3 = 5 from rfl, iteratedDeriv_five_exampleF, exampleC_def]
  have hnum :
      (24 : ℝ) * (Real.exp x * (Real.sin x + Real.cos x) -
          (3 * exampleA * x ^ 2 + 2 * exampleB * x + 1)) -
        (-4 * Real.exp ξ * Real.sin ξ) * examplePolyA x =
      (-4 : ℝ) * (18 * exampleA * x ^ 2 + 12 * exampleB * x + 6 * 1 -
          6 * Real.exp x * (Real.sin x + Real.cos x) -
          examplePolyA x * Real.exp ξ * Real.sin ξ) := by
    ring
  have hden :
      examplePolyB x * (-4 * Real.exp ξ * (Real.sin ξ + Real.cos ξ)) =
        (-4 : ℝ) * (examplePolyB x * Real.exp ξ * (Real.sin ξ + Real.cos ξ)) := by
    ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (by norm_num : (-4 : ℝ) ≠ 0)

/-- Characterization of `IsHermiteRolleResidual` on the Section 4 example as
$\Delta(x \mid H_3) = -\frac{1}{6} e^{\xi(x)} \sin(\xi(x))\,B(x)$. -/
theorem isHermiteRolleResidual_example_iff (ξ : ℝ → ℝ) (x : ℝ) :
    IsHermiteRolleResidual exampleNodes exampleF exampleH3Poly ξ x ↔
      exampleDelta x = -(Real.exp (ξ x) * Real.sin (ξ x) / 6) * examplePolyB x := by
  have hfac : ((2 * 1 + 2).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [isHermiteRolleResidual_iff, exampleH3Poly_eval, ← exampleDelta_apply, hfac,
    show 2 * 1 + 2 = 4 from rfl, iteratedDeriv_four_exampleF, nodalPoly_exampleNodes_sq_eval]
  constructor <;> intro h <;> [rw [h]; rw [h]] <;> ring

private lemma normalizedHermiteError_example_eq (x : ℝ) :
    normalizedHermiteError exampleNodes exampleF exampleH3Poly x = -4 * exampleTargetRatio x := by
  have hfac : ((2 * 1 + 2).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [normalizedHermiteError_apply, exampleH3Poly_eval, ← exampleDelta_apply,
    nodalPoly_exampleNodes_sq_eval, exampleTargetRatio_apply, hfac]
  ring

/-! ### 3. Smooth Hermite--Genocchi Bridge and Strict Range Containment -/

/-- Coalescent Hermite--Genocchi simplex representation
$24\,\mathcal{I}_4(f; 0, 0, x_1, x_1, x) = -6\,\mathcal{I}_4(f^{(4)}; 0, 0, x_1, x_1, x)$
providing the global smooth extension of $-6\,\Delta(x)/B(x)$ across $x = 0$ and $x = 3\pi/2$. -/
noncomputable def exampleHGTarget (x : ℝ) : ℝ :=
  24 * Lagrange.simplexAverage exampleF ![0, 0, exampleX1, exampleX1, x]

theorem exampleHGTarget_def :
    exampleHGTarget =
      fun x ↦ 24 * Lagrange.simplexAverage exampleF ![0, 0, exampleX1, exampleX1, x] := by
  rfl

@[simp, grind =]
theorem exampleHGTarget_apply (x : ℝ) :
    exampleHGTarget x = 24 * Lagrange.simplexAverage exampleF ![0, 0, exampleX1, exampleX1, x] := by
  rfl

private lemma hermiteGenocchi_four_exampleF_eq (z : Fin 5 → ℝ) :
    Lagrange.hermiteGenocchi 4 exampleF z = -4 * Lagrange.simplexAverage exampleF z := by
  rw [Lagrange.hermiteGenocchi_apply]
  have hf4 : iteratedDeriv 4 exampleF = fun y ↦ (-4 : ℝ) • exampleF y := by
    ext y
    rw [iteratedDeriv_four_exampleF, exampleF_apply, smul_eq_mul]
    ring
  rw [hf4, Lagrange.simplexAverage_const_smul, smul_eq_mul]

/-- Exact relation
`exampleHGTarget x = -6 * Lagrange.hermiteGenocchi 4 exampleF ![0, 0, exampleX1, exampleX1, x]`. -/
theorem exampleHGTarget_eq_neg_six_mul_hermiteGenocchi (x : ℝ) :
    exampleHGTarget x =
      -6 * Lagrange.hermiteGenocchi 4 exampleF ![0, 0, exampleX1, exampleX1, x] := by
  rw [hermiteGenocchi_four_exampleF_eq, exampleHGTarget_apply]
  ring

/-- Global $C^\infty$ smoothness of `exampleHGTarget` via `Lagrange.contDiff_hermiteGenocchi`. -/
theorem contDiff_infty_exampleHGTarget : ContDiff ℝ (⊤ : ℕ∞) exampleHGTarget := by
  have hnodes : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (![0, 0, exampleX1, exampleX1, x] : Fin 5 → ℝ)) :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i <;> dsimp <;>
        first | exact contDiff_const | exact contDiff_id
  have hhg : ContDiff ℝ (⊤ : ℕ∞) (Lagrange.hermiteGenocchi 4 exampleF) :=
    Lagrange.contDiff_hermiteGenocchi (m := 4) (k := ⊤) (contDiff_exampleF.of_le le_top)
  have heq : exampleHGTarget =
      fun x ↦ -6 * Lagrange.hermiteGenocchi 4 exampleF ![0, 0, exampleX1, exampleX1, x] :=
    funext exampleHGTarget_eq_neg_six_mul_hermiteGenocchi
  rw [heq]
  exact contDiff_const.mul (hhg.comp hnodes)

private lemma exampleDelta_zero : exampleDelta 0 = 0 := by
  rw [exampleDelta_apply, exampleH3_interp_left, sub_self]

private lemma exampleDelta_right : exampleDelta exampleX1 = 0 := by
  rw [exampleDelta_apply, exampleH3_interp_right, sub_self]

private lemma hasDerivAt_exampleDelta_zero : HasDerivAt exampleDelta 0 0 := by
  have hd : HasDerivAt exampleDelta
      (Real.exp 0 * (Real.sin 0 + Real.cos 0) -
        (3 * exampleA * 0 ^ 2 + 2 * exampleB * 0 + 1)) 0 := by
    rw [exampleDelta_def]
    exact (hasDerivAt_exampleF 0).fun_sub (hasDerivAt_exampleH3 0)
  rw [← (hasDerivAt_exampleF 0).deriv, ← (hasDerivAt_exampleH3 0).deriv,
    exampleH3_deriv_left, sub_self] at hd
  exact hd

private lemma hasDerivAt_exampleDelta_right : HasDerivAt exampleDelta 0 exampleX1 := by
  have hd : HasDerivAt exampleDelta
      (Real.exp exampleX1 * (Real.sin exampleX1 + Real.cos exampleX1) -
        (3 * exampleA * exampleX1 ^ 2 + 2 * exampleB * exampleX1 + 1)) exampleX1 := by
    rw [exampleDelta_def]
    exact (hasDerivAt_exampleF exampleX1).fun_sub (hasDerivAt_exampleH3 exampleX1)
  rw [← (hasDerivAt_exampleF exampleX1).deriv, ← (hasDerivAt_exampleH3 exampleX1).deriv,
    exampleH3_deriv_right, sub_self] at hd
  exact hd

private lemma contDiff_exampleDelta (n : WithTop ℕ∞) : ContDiff ℝ n exampleDelta := by
  have hfn : exampleDelta = fun t ↦ exampleF t - exampleH3Poly.eval t := by
    ext t
    rw [exampleDelta_apply, exampleH3Poly_eval]
  rw [hfn]
  exact (contDiff_exampleF.of_le le_top).sub
    (by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      exampleH3Poly.contDiff_aeval (𝕜 := ℝ) n)

private lemma hermiteGenocchi_four_exampleDelta_eq (z : Fin 5 → ℝ) :
    Lagrange.hermiteGenocchi 4 exampleDelta z = Lagrange.hermiteGenocchi 4 exampleF z := by
  rw [Lagrange.hermiteGenocchi_apply, Lagrange.hermiteGenocchi_apply]
  have hiter : iteratedDeriv 4 exampleDelta = iteratedDeriv 4 exampleF := by
    ext t
    have hfn : exampleDelta = fun s ↦ exampleF s - exampleH3Poly.eval s := by
      ext s
      rw [exampleDelta_apply, exampleH3Poly_eval]
    have hp_cd : ContDiff ℝ 4 (fun s : ℝ ↦ exampleH3Poly.eval s) :=
      Lagrange.contDiff_polynomial_eval exampleH3Poly 4
    rw [hfn, iteratedDeriv_fun_sub (contDiff_exampleF.of_le le_top).contDiffAt hp_cd.contDiffAt,
      congrFun (Lagrange.iteratedDeriv_polynomial_eval exampleH3Poly 4) t,
      Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le natDegree_exampleH3Poly_le),
      Polynomial.eval_zero, sub_zero]
  rw [hiter]

private lemma injective_perturbed_nodes {x ε : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ exampleX1)
    (hε0 : 0 < ε) (hε_x1 : ε < exampleX1 / 3) (hε_x : ε < |x| / 2)
    (hε_dx : ε < |x - exampleX1| / 2) :
    Function.Injective (![0, ε, exampleX1 - ε, exampleX1, x] : Fin 5 → ℝ) := by
  have hx_ne_ε : x ≠ ε := by
    intro hEq
    have : |x| = ε := by rw [hEq, abs_of_pos hε0]
    linarith [abs_pos.mpr hx0]
  have hx_ne_sub : x ≠ exampleX1 - ε := by
    intro hEq
    have : |x - exampleX1| = ε := by
      rw [hEq, show exampleX1 - ε - exampleX1 = -ε by ring, abs_neg, abs_of_pos hε0]
    linarith [abs_pos.mpr (sub_ne_zero.mpr hx1)]
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij
  all_goals try rfl
  all_goals exfalso; first
    | linarith [exampleX1_pos]
    | exact hx0 hij.symm
    | exact hx0 hij
    | exact hx1 hij.symm
    | exact hx1 hij
    | exact hx_ne_ε hij.symm
    | exact hx_ne_ε hij
    | exact hx_ne_sub hij.symm
    | exact hx_ne_sub hij

/-- Off the interpolation nodes $0$ and $3\pi/2$, the Hermite remainder ratio
$\Delta(x \mid H_3) / B(x)$ equals the coalescent Hermite--Genocchi operator
`Lagrange.hermiteGenocchi 4 exampleF ![0, 0, exampleX1, exampleX1, x]`. -/
theorem exampleDelta_div_examplePolyB_eq_hermiteGenocchi {x : ℝ} (hx0 : x ≠ 0)
    (hx1 : x ≠ exampleX1) :
    exampleDelta x / examplePolyB x =
      Lagrange.hermiteGenocchi 4 exampleF ![0, 0, exampleX1, exampleX1, x] := by
  let z : ℝ → Fin 5 → ℝ := fun ε ↦ ![0, ε, exampleX1 - ε, exampleX1, x]
  let δ : ℝ := min (exampleX1 / 3) (min (|x| / 2) (|x - exampleX1| / 2))
  have hδ_pos : 0 < δ := by
    refine lt_min (by linarith [exampleX1_pos]) (lt_min ?_ ?_)
    · exact half_pos (abs_pos.mpr hx0)
    · exact half_pos (abs_pos.mpr (sub_ne_zero.mpr hx1))
  have hinj : ∀ ε ∈ Ioo 0 δ, Function.Injective (z ε) := fun ε ⟨hε0, hεδ⟩ ↦
    injective_perturbed_nodes hx0 hx1 hε0 (hεδ.trans_le (min_le_left _ _))
      (hεδ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (hεδ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have htend_z : Tendsto z (𝓝[>] 0) (𝓝 ![0, 0, exampleX1, exampleX1, x]) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    fin_cases i <;> dsimp [z]
    · exact tendsto_const_nhds
    · exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    · have hsub : Tendsto (fun ε : ℝ ↦ exampleX1 - ε) (𝓝 0) (𝓝 (exampleX1 - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hsub
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have hcont_hg : Continuous (Lagrange.hermiteGenocchi 4 exampleF) :=
    (Lagrange.contDiff_hermiteGenocchi (m := 4) (k := 0)
      (contDiff_exampleF.of_le le_top)).continuous
  have htend_rhs : Tendsto (fun ε ↦ Lagrange.hermiteGenocchi 4 exampleF (z ε)) (𝓝[>] 0)
      (𝓝 (Lagrange.hermiteGenocchi 4 exampleF ![0, 0, exampleX1, exampleX1, x])) :=
    hcont_hg.continuousAt.tendsto.comp htend_z
  have hslope0 : Tendsto (fun ε : ℝ ↦ exampleDelta ε * ε⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have hsub_ioi : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun ε (hε : 0 < ε) ↦ hε.ne'
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hasDerivAt_exampleDelta_zero).mono_left
      (nhdsWithin_mono 0 hsub_ioi)
    simpa only [zero_add, exampleDelta_zero, sub_zero, smul_eq_mul, mul_comm] using hs
  have hslope1 : Tendsto (fun ε : ℝ ↦ exampleDelta (exampleX1 - ε) * (-ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hasDerivAt_exampleDelta_right
    have hneg0 : Tendsto (fun ε : ℝ ↦ -ε) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
    have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_nhdsWithin_of_tendsto_nhds hneg0,
          eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ neg_ne_zero.mpr hε.ne'⟩
    have hcomp := hs.comp hneg
    simpa only [Function.comp_def, exampleDelta_right, sub_zero, ← sub_eq_add_neg, smul_eq_mul,
      mul_comm] using hcomp
  have htend_t1 : Tendsto
      (fun ε : ℝ ↦ (exampleDelta ε * ε⁻¹) *
        ((ε - (exampleX1 - ε))⁻¹ * (ε - exampleX1)⁻¹ * (ε - x)⁻¹))
      (𝓝[>] 0) (𝓝 0) := by
    have hfac : Tendsto (fun ε : ℝ ↦ (ε - (exampleX1 - ε))⁻¹ * (ε - exampleX1)⁻¹ * (ε - x)⁻¹)
        (𝓝 0) (𝓝 ((0 - (exampleX1 - 0))⁻¹ * (0 - exampleX1)⁻¹ * (0 - x)⁻¹)) := by
      refine ((Tendsto.mul ?_ ?_).mul ?_)
      · exact (tendsto_id.sub (tendsto_const_nhds.sub tendsto_id)).inv₀
          (by simpa using exampleX1_ne_zero)
      · exact (tendsto_id.sub tendsto_const_nhds).inv₀ (by simpa using exampleX1_ne_zero)
      · exact (tendsto_id.sub tendsto_const_nhds).inv₀ (by simpa using hx0)
    simpa using hslope0.mul (tendsto_nhdsWithin_of_tendsto_nhds hfac)
  have htend_t2 : Tendsto
      (fun ε : ℝ ↦ (exampleDelta (exampleX1 - ε) * (-ε)⁻¹) *
        ((exampleX1 - ε)⁻¹ * (exampleX1 - 2 * ε)⁻¹ * (exampleX1 - ε - x)⁻¹))
      (𝓝[>] 0) (𝓝 0) := by
    have hfac : Tendsto
        (fun ε : ℝ ↦ (exampleX1 - ε)⁻¹ * (exampleX1 - 2 * ε)⁻¹ * (exampleX1 - ε - x)⁻¹)
        (𝓝 0)
        (𝓝 ((exampleX1 - 0)⁻¹ * (exampleX1 - 2 * 0)⁻¹ * (exampleX1 - 0 - x)⁻¹)) := by
      refine ((Tendsto.mul ?_ ?_).mul ?_)
      · exact (tendsto_const_nhds.sub tendsto_id).inv₀ (by simpa using exampleX1_ne_zero)
      · exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)).inv₀
          (by simpa using exampleX1_ne_zero)
      · exact ((tendsto_const_nhds.sub tendsto_id).sub tendsto_const_nhds).inv₀
          (by simpa [sub_eq_zero, eq_comm] using hx1)
    simpa using hslope1.mul (tendsto_nhdsWithin_of_tendsto_nhds hfac)
  have htend_t4 : Tendsto
      (fun ε : ℝ ↦ exampleDelta x *
        (x⁻¹ * (x - ε)⁻¹ * (x - (exampleX1 - ε))⁻¹ * (x - exampleX1)⁻¹))
      (𝓝[>] 0) (𝓝 (exampleDelta x / examplePolyB x)) := by
    have hfac : Tendsto
        (fun ε : ℝ ↦ exampleDelta x *
          (x⁻¹ * (x - ε)⁻¹ * (x - (exampleX1 - ε))⁻¹ * (x - exampleX1)⁻¹))
        (𝓝 0)
        (𝓝 (exampleDelta x *
          (x⁻¹ * (x - 0)⁻¹ * (x - (exampleX1 - 0))⁻¹ * (x - exampleX1)⁻¹))) := by
      refine tendsto_const_nhds.mul (((Tendsto.mul (Tendsto.mul tendsto_const_nhds ?_) ?_).mul
        tendsto_const_nhds))
      · exact (tendsto_const_nhds.sub tendsto_id).inv₀ (by simpa using hx0)
      · exact (tendsto_const_nhds.sub (tendsto_const_nhds.sub tendsto_id)).inv₀
          (by simpa [sub_eq_zero] using hx1)
    have hval : exampleDelta x *
        (x⁻¹ * (x - 0)⁻¹ * (x - (exampleX1 - 0))⁻¹ * (x - exampleX1)⁻¹) =
        exampleDelta x / examplePolyB x := by
      rw [examplePolyB_eq]
      field_simp [hx0, sub_ne_zero.mpr hx1]
      ring
    rw [hval] at hfac
    exact tendsto_nhdsWithin_of_tendsto_nhds hfac
  have htend_lhs : Tendsto (fun ε ↦ Lagrange.dividedDiff (z ε) exampleDelta) (𝓝[>] 0)
      (𝓝 (exampleDelta x / examplePolyB x)) := by
    have hsum := (htend_t1.add htend_t2).add htend_t4
    simp only [add_zero, zero_add] at hsum
    refine hsum.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
    dsimp only
    rw [Lagrange.dividedDiff_apply, Fin.sum_univ_five]
    have he0 : (Finset.univ : Finset (Fin 5)).erase 0 = {1, 2, 3, 4} := by decide
    have he1 : (Finset.univ : Finset (Fin 5)).erase 1 = {0, 2, 3, 4} := by decide
    have he2 : (Finset.univ : Finset (Fin 5)).erase 2 = {0, 1, 3, 4} := by decide
    have he3 : (Finset.univ : Finset (Fin 5)).erase 3 = {0, 1, 2, 4} := by decide
    have he4 : (Finset.univ : Finset (Fin 5)).erase 4 = {0, 1, 2, 3} := by decide
    rw [he0, he1, he2, he3, he4]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton, z, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, exampleDelta_zero, exampleDelta_right, zero_mul, zero_add, add_zero,
      sub_zero]
    have hsub1 : exampleX1 - ε - ε = exampleX1 - 2 * ε := by ring
    have hsub2 : exampleX1 - ε - exampleX1 = -ε := by ring
    rw [hsub1, hsub2]
    ring
  have hev_eq : (fun ε ↦ Lagrange.dividedDiff (z ε) exampleDelta) =ᶠ[𝓝[>] 0]
      (fun ε ↦ Lagrange.hermiteGenocchi 4 exampleF (z ε)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
    rw [Lagrange.dividedDiff_eq_hermiteGenocchi_of_contDiff (contDiff_exampleDelta 4) (hinj ε hε),
      hermiteGenocchi_four_exampleDelta_eq]
  exact tendsto_nhds_unique (htend_lhs.congr' hev_eq) htend_rhs

/-- Off the interpolation nodes $0$ and $3\pi/2$, `exampleTargetRatio x` equals the smooth
Hermite--Genocchi function `exampleHGTarget x`. -/
theorem exampleTargetRatio_eq_exampleHGTarget {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ exampleX1) :
    exampleTargetRatio x = exampleHGTarget x := by
  rw [exampleTargetRatio_apply, exampleHGTarget_eq_neg_six_mul_hermiteGenocchi,
    ← exampleDelta_div_examplePolyB_eq_hermiteGenocchi hx0 hx1]
  ring

/-- Global real-analyticity (`ContDiff ℝ ⊤`) of `exampleHGTarget` across the entire real line,
including the coalescent double nodes $x = 0$ and $x = 3\pi/2$. -/
theorem contDiff_exampleHGTarget : ContDiff ℝ ⊤ exampleHGTarget := by
  let g₀ : ℝ → ℝ := fun x ↦ -6 * exampleDelta x
  let g₁ : ℝ → ℝ := dslope g₀ 0
  let g₂ : ℝ → ℝ := dslope g₁ 0
  let g₃ : ℝ → ℝ := dslope g₂ exampleX1
  let H : ℝ → ℝ := dslope g₃ exampleX1
  have hg₀_cd : ContDiff ℝ ⊤ g₀ := contDiff_const.mul (contDiff_exampleDelta ⊤)
  have hg₀_an : AnalyticOnNhd ℝ g₀ univ := contDiff_omega_iff_analyticOnNhd.mp hg₀_cd
  have hH_an : AnalyticOnNhd ℝ H univ :=
    (((hg₀_an.dslope 0).dslope 0).dslope exampleX1).dslope exampleX1
  have hH_cd : ContDiff ℝ ⊤ H := contDiff_omega_iff_analyticOnNhd.mpr hH_an
  have hg₀_0 : g₀ 0 = 0 := by
    dsimp only [g₀]
    rw [exampleDelta_zero, mul_zero]
  have hg₀_x1 : g₀ exampleX1 = 0 := by
    dsimp only [g₀]
    rw [exampleDelta_right, mul_zero]
  have hg₀_d0 : deriv g₀ 0 = 0 := by
    simpa [g₀] using (hasDerivAt_exampleDelta_zero.const_mul (-6 : ℝ)).deriv
  have hg₁_0 : g₁ 0 = 0 := by simp [g₁, dslope_same, hg₀_d0]
  have hg₂_eq : ∀ y ≠ (0 : ℝ), g₂ y = g₀ y / y ^ 2 := by
    intro y hy
    have h1 := sub_smul_dslope_of_zero hg₀_0 y
    have h2 := sub_smul_dslope_of_zero hg₁_0 y
    simp only [sub_zero, smul_eq_mul] at h1 h2
    change g₂ y = _
    have hprod : y ^ 2 * g₂ y = g₀ y := by
      calc
        y ^ 2 * g₂ y = y * (y * dslope g₁ 0 y) := by ring
        _ = y * g₁ y := by rw [h2]
        _ = g₀ y := h1
    rw [eq_div_iff (pow_ne_zero 2 hy), mul_comm]
    exact hprod
  have hg₂_x1 : g₂ exampleX1 = 0 := by
    rw [hg₂_eq exampleX1 exampleX1_ne_zero, hg₀_x1, zero_div]
  have hg₂_dx1 : deriv g₂ exampleX1 = 0 := by
    have hev : g₂ =ᶠ[𝓝 exampleX1] fun y ↦ g₀ y / y ^ 2 :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds exampleX1_ne_zero) fun y hy ↦ hg₂_eq y hy
    have hd_g₀ : HasDerivAt g₀ 0 exampleX1 := by
      simpa [g₀] using hasDerivAt_exampleDelta_right.const_mul (-6 : ℝ)
    have hd_quot : HasDerivAt (fun y ↦ g₀ y / y ^ 2) 0 exampleX1 := by
      convert hd_g₀.div (hasDerivAt_pow 2 exampleX1) (pow_ne_zero 2 exampleX1_ne_zero) using 1
      rw [hg₀_x1]
      ring
    exact (hd_quot.congr_of_eventuallyEq hev).deriv
  have hg₃_x1 : g₃ exampleX1 = 0 := by simp [g₃, dslope_same, hg₂_dx1]
  have hH_off : ∀ x, x ≠ 0 → x ≠ exampleX1 → H x = exampleHGTarget x := by
    intro x hx0 hx1
    have h3 := sub_smul_dslope_of_zero hg₂_x1 x
    have h4 := sub_smul_dslope_of_zero hg₃_x1 x
    simp only [smul_eq_mul] at h3 h4
    have hprod : (x - exampleX1) ^ 2 * H x = g₂ x := by
      calc
        (x - exampleX1) ^ 2 * H x = (x - exampleX1) * ((x - exampleX1) * dslope g₃ exampleX1 x) :=
          by ring
        _ = (x - exampleX1) * g₃ x := by rw [h4]
        _ = g₂ x := h3
    have hHx : H x = g₀ x / examplePolyB x := by
      rw [hg₂_eq x hx0] at hprod
      rw [examplePolyB_eq, eq_div_iff
        (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 (sub_ne_zero.mpr hx1)))]
      calc
        H x * (x ^ 2 * (x - exampleX1) ^ 2) = ((x - exampleX1) ^ 2 * H x) * x ^ 2 := by ring
        _ = (g₀ x / x ^ 2) * x ^ 2 := by rw [hprod]
        _ = g₀ x := div_mul_cancel₀ _ (pow_ne_zero 2 hx0)
    rw [hHx, ← exampleTargetRatio_eq_exampleHGTarget hx0 hx1, exampleTargetRatio_apply]
  have hH_eq : H = exampleHGTarget := by
    ext x
    let seq : ℕ → ℝ := fun k ↦ x + (|x| + exampleX1 + (k : ℝ) + 1)⁻¹
    have htend : Tendsto seq atTop (𝓝 x) := by
      have hinv : Tendsto (fun k : ℕ ↦ (|x| + exampleX1 + (k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ _
            (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))
      simpa [seq] using tendsto_const_nhds.add hinv
    have hne : ∀ᶠ k : ℕ in atTop, seq k ≠ 0 ∧ seq k ≠ exampleX1 := by
      by_cases hx_eq : x = 0 ∨ x = exampleX1
      · refine Filter.Eventually.of_forall fun k ↦ ?_
        have hden_pos : 0 < |x| + exampleX1 + (k : ℝ) + 1 := by
          linarith [abs_nonneg x, exampleX1_pos, Nat.cast_nonneg (α := ℝ) k]
        have hstep_pos : 0 < (|x| + exampleX1 + (k : ℝ) + 1)⁻¹ := inv_pos.mpr hden_pos
        have hstep_lt : (|x| + exampleX1 + (k : ℝ) + 1)⁻¹ < exampleX1 := by
          have hgt : 1 < exampleX1 * (|x| + exampleX1 + (k : ℝ) + 1) := by
            have hx1_gt : 4 < exampleX1 := lt_trans (by norm_num) exampleX1_gt
            nlinarith [abs_nonneg x, Nat.cast_nonneg (α := ℝ) k]
          exact (inv_lt_iff_one_lt_mul₀ hden_pos).mpr hgt
        rcases hx_eq with rfl | rfl
        · exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
        · exact ⟨by dsimp [seq]; linarith [exampleX1_pos], by dsimp [seq]; linarith⟩
      · have hopen : IsOpen ({0, exampleX1}ᶜ : Set ℝ) :=
          (isClosed_singleton.union isClosed_singleton).isOpen_compl
        have hx_mem : x ∈ ({0, exampleX1}ᶜ : Set ℝ) := by
          simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff] using hx_eq
        filter_upwards [htend.eventually (hopen.mem_nhds hx_mem)] with k hk
        exact ⟨fun h0 ↦ hk (Or.inl h0), fun h1 ↦ hk (Or.inr h1)⟩
    have ht1 : Tendsto (H ∘ seq) atTop (𝓝 (H x)) := hH_cd.continuous.continuousAt.tendsto.comp htend
    have ht2 : Tendsto (exampleHGTarget ∘ seq) atTop (𝓝 (exampleHGTarget x)) :=
      contDiff_infty_exampleHGTarget.continuous.continuousAt.tendsto.comp htend
    exact tendsto_nhds_unique ht1
      (ht2.congr' (hne.mono fun k hk ↦ (hH_off (seq k) hk.1 hk.2).symm))
  rwa [← hH_eq]

/-- Global maximum of $f(y) = e^y \sin y$ on $[0, 3\pi/2]$ is attained at $y = 3\pi/4$. -/
theorem exampleF_le_threeQuarterPi {y : ℝ} (hy : y ∈ Set.Icc 0 exampleX1) :
    exampleF y ≤ exampleF (3 * Real.pi / 4) := by
  rcases le_or_gt y (3 * Real.pi / 4) with h | h
  · exact strictMonoOn_exampleF_Icc_left.monotoneOn ⟨hy.1, h⟩ ⟨by positivity, le_rfl⟩ h
  · exact strictAntiOn_exampleF_Icc_right.antitoneOn
      ⟨le_rfl, by rw [exampleX1_def]; linarith [Real.pi_pos]⟩ ⟨h.le, hy.2⟩ h.le

/-- Global minimum of $f(y) = e^y \sin y$ on $[0, 3\pi/2]$ is attained at $y = 3\pi/2$. -/
theorem exampleF_right_le {y : ℝ} (hy : y ∈ Set.Icc 0 exampleX1) :
    exampleF exampleX1 ≤ exampleF y := by
  rw [exampleF_apply, exampleF_apply, sin_exampleX1]
  have hexp : Real.exp y ≤ Real.exp exampleX1 := Real.exp_le_exp.mpr hy.2
  have hsin : -1 ≤ Real.sin y := Real.neg_one_le_sin y
  nlinarith [Real.exp_pos y]

private lemma setIntegral_fullSimplex_pos_of_nonneg_of_pos_zero {m : ℕ}
    {G : EuclideanSpace ℝ (Fin m) → ℝ} (hG_cont : Continuous G)
    (hG_nonneg : ∀ u ∈ TauCeti.fullSimplex m, 0 ≤ G u) (hG_zero : 0 < G 0) :
    0 < ∫ u in TauCeti.fullSimplex m, G u := by
  have hint : IntegrableOn G (TauCeti.fullSimplex m) :=
    hG_cont.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex m)
  have hae : 0 ≤ᵐ[volume.restrict (TauCeti.fullSimplex m)] G :=
    (ae_restrict_iff' (TauCeti.isClosed_fullSimplex m).measurableSet).mpr
      (Filter.Eventually.of_forall hG_nonneg)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hae hint]
  let W : Set (EuclideanSpace ℝ (Fin m)) :=
    Function.support G ∩
      ({u | ∀ i : Fin m, 0 < u i} ∩ {u | ∑ i : Fin m, u i < 1})
  have hcoord : ∀ i : Fin m, Continuous fun u : EuclideanSpace ℝ (Fin m) ↦ u i :=
    fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous
  have hW_open : IsOpen W := by
    refine hG_cont.isOpen_support.inter (IsOpen.inter ?_ ?_)
    · rw [show {u : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, 0 < u i} =
          ⋂ i : Fin m, {u | 0 < u i} by ext u; simp]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hcoord i)
    · exact isOpen_lt (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin m) ↦ ∑ i, u i)
        continuous_const
  have hW_sub : W ⊆ Function.support G ∩ TauCeti.fullSimplex m := by
    intro u ⟨huG, hu_pos, hu_sum⟩
    exact ⟨huG, TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ (hu_pos i).le, hu_sum.le⟩⟩
  have hW_ne : W.Nonempty := by
    let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ WithLp.toLp 2 (fun _ : Fin m ↦ t)
    have hγ_cont : Continuous γ :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
    have hγ0 : γ 0 ∈ Function.support G := by
      have h0 : γ 0 = 0 := by ext i; simp [γ]
      rw [h0, Function.mem_support]
      exact hG_zero.ne'
    have hpre : γ ⁻¹' Function.support G ∈ 𝓝 (0 : ℝ) :=
      (hG_cont.isOpen_support.preimage hγ_cont).mem_nhds hγ0
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hpre
    let t : ℝ := min (ε / 2) (1 / ((m : ℝ) + 2))
    have ht_pos : 0 < t := lt_min (half_pos hε_pos) (by positivity)
    refine ⟨γ t, ?_, fun _ ↦ ht_pos, ?_⟩
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
    · have hsum : ∑ _i : Fin m, t = (m : ℝ) * t := by simp
      change ∑ _i : Fin m, t < 1
      rw [hsum]
      calc
        (m : ℝ) * t ≤ (m : ℝ) * (1 / ((m : ℝ) + 2)) := by
          gcongr
          exact min_le_right _ _
        _ < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]
          linarith
  exact (hW_open.measure_pos volume hW_ne).trans_le (measure_mono hW_sub)

/-- **Strict range containment of `exampleHGTarget` across all of $[0, 3\pi/2]$:**
for every $x \in [0, 3\pi/2]$, `exampleHGTarget x` lies strictly inside
$(f(3\pi/2), f(3\pi/4))$. -/
theorem exampleHGTarget_mem_Ioo {x : ℝ} (hx : x ∈ Set.Icc 0 exampleX1) :
    exampleHGTarget x ∈ Set.Ioo (exampleF exampleX1) (exampleF (3 * Real.pi / 4)) := by
  let z : Fin 5 → ℝ := ![0, 0, exampleX1, exampleX1, x]
  have hz_mem : ∀ i : Fin 5, z i ∈ Set.Icc 0 exampleX1 := by
    intro i
    fin_cases i <;> dsimp [z]
    · exact ⟨le_rfl, exampleX1_pos.le⟩
    · exact ⟨le_rfl, exampleX1_pos.le⟩
    · exact ⟨exampleX1_pos.le, le_rfl⟩
    · exact ⟨exampleX1_pos.le, le_rfl⟩
    · exact hx
  have hbary_mem : ∀ u ∈ TauCeti.fullSimplex 4,
      Lagrange.simplexBarycenter z u ∈ Set.Icc 0 exampleX1 := fun u hu ↦
    (convex_Icc 0 exampleX1).convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hz_mem)
      (Lagrange.simplexBarycenter_mem_convexHull z hu)
  have hconst24 : ∀ c : ℝ, 24 * Lagrange.simplexAverage (fun _ : ℝ ↦ c) z = c := by
    intro c
    rw [Lagrange.simplexAverage_const]
    norm_num [Nat.factorial, smul_eq_mul]
    ring
  have hbary_cont : Continuous (fun u ↦ exampleF (Lagrange.simplexBarycenter z u)) :=
    contDiff_exampleF.continuous.comp (Lagrange.continuous_simplexBarycenter z)
  have hint_f : IntegrableOn (fun u ↦ exampleF (Lagrange.simplexBarycenter z u))
      (TauCeti.fullSimplex 4) :=
    hbary_cont.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex 4)
  have hint_c : ∀ c : ℝ, IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 4) ↦ c)
      (TauCeti.fullSimplex 4) := fun c ↦
    continuousOn_const.integrableOn_compact (TauCeti.isCompact_fullSimplex 4)
  constructor
  · rw [← sub_pos, exampleHGTarget_apply, ← hconst24 (exampleF exampleX1), ← mul_sub,
      Lagrange.simplexAverage_apply, Lagrange.simplexAverage_apply,
      ← integral_sub hint_f (hint_c _)]
    refine mul_pos (by norm_num)
      (setIntegral_fullSimplex_pos_of_nonneg_of_pos_zero
        (hbary_cont.sub continuous_const)
        (fun u hu ↦ sub_nonneg.mpr (exampleF_right_le (hbary_mem u hu))) ?_)
    rw [Lagrange.simplexBarycenter_zero_left]
    dsimp [z]
    simp only [exampleF_apply, Real.sin_zero, mul_zero, sin_exampleX1, mul_neg, mul_one, zero_sub,
      neg_neg]
    exact Real.exp_pos exampleX1
  · rw [← sub_pos, exampleHGTarget_apply, ← hconst24 (exampleF (3 * Real.pi / 4)), ← mul_sub,
      Lagrange.simplexAverage_apply, Lagrange.simplexAverage_apply,
      ← integral_sub (hint_c _) hint_f]
    refine mul_pos (by norm_num)
      (setIntegral_fullSimplex_pos_of_nonneg_of_pos_zero
        (continuous_const.sub hbary_cont)
        (fun u hu ↦ sub_nonneg.mpr (exampleF_le_threeQuarterPi (hbary_mem u hu))) ?_)
    rw [Lagrange.simplexBarycenter_zero_left]
    dsimp [z]
    have hlt : exampleF 0 < exampleF (3 * Real.pi / 4) :=
      strictMonoOn_exampleF_Icc_left ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩
        (by positivity)
    exact sub_pos.mpr hlt

/-! ### 4. Complete Section 4 Initial-Value Problem Analysis -/

private lemma sin_add_cos_eq_sqrt_two_mul_sin (u : ℝ) :
    Real.sin u + Real.cos u = Real.sqrt 2 * Real.sin (u + Real.pi / 4) := by
  rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -(Real.sin u + Real.cos u) * hsq / 2

private lemma sin_add_cos_pos_of_mem_Ioo {u : ℝ}
    (hu : u ∈ Set.Ioo (-Real.pi / 4) (3 * Real.pi / 4)) :
    0 < Real.sin u + Real.cos u := by
  rw [sin_add_cos_eq_sqrt_two_mul_sin]
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2]))

private lemma sin_add_cos_neg_of_mem_Ioo_right {u : ℝ}
    (hu : u ∈ Set.Ioo (3 * Real.pi / 4) exampleX1) :
    Real.sin u + Real.cos u < 0 := by
  rw [sin_add_cos_eq_sqrt_two_mul_sin]
  have hu1 : u < 3 * Real.pi / 2 := by simpa [exampleX1_def] using hu.2
  have hshift : u + Real.pi / 4 = (u - 3 * Real.pi / 4) + Real.pi := by ring
  rw [hshift, Real.sin_add_pi, mul_neg, neg_lt_zero]
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu1, Real.pi_pos]))

private lemma strictMonoOn_exampleF_negQuarter_threeQuarter :
    StrictMonoOn exampleF (Set.Icc (-Real.pi / 4) (3 * Real.pi / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_exampleF.continuous.continuousOn
    fun u hu ↦ ?_
  rw [interior_Icc] at hu
  rw [(hasDerivAt_exampleF u).deriv]
  exact mul_pos (Real.exp_pos u) (sin_add_cos_pos_of_mem_Ioo hu)

private lemma example_xz_residual_iff (ξ : ℝ) :
    exampleDelta 1e-5 = -(Real.exp ξ * Real.sin ξ / 6) * examplePolyB 1e-5 ↔
      exampleF ξ = exampleTargetRatio 1e-5 := by
  have hxz_mem : (1e-5 : ℝ) ∈ Set.Ioo 0 exampleX1 :=
    ⟨by norm_num, lt_trans (by norm_num) exampleX1_gt⟩
  have hB_ne : examplePolyB 1e-5 ≠ 0 := (examplePolyB_pos_of_mem_Ioo hxz_mem).ne'
  rw [exampleTargetRatio_apply, exampleF_apply]
  constructor
  · intro h
    rw [eq_div_iff hB_ne]
    linarith
  · intro h
    rw [eq_div_iff hB_ne] at h
    linarith

/-- **Exact classification of roots at $x_z = 10^{-5}$:** there exist unique roots
$\xi_1 \in (0.9022, 0.90225)$ and $\xi_2 \in (3.0498, 3.04985)$ in $(0, 3\pi/2)$ of the initial
Hermite residual equation $\Delta(10^{-5} \mid H_3) = -\frac{1}{6} e^\xi \sin\xi\,B(10^{-5})$, and
every solution $\xi \in [0, 3\pi/2]$ equals either $\xi_1$ or $\xi_2$. -/
theorem example_xz_two_roots :
    ∃ ξ₁ ∈ Set.Ioo (0.9022 : ℝ) 0.90225,
      ∃ ξ₂ ∈ Set.Ioo (3.0498 : ℝ) 3.04985,
        ξ₁ ∈ Set.Ioo 0 exampleX1 ∧
        ξ₂ ∈ Set.Ioo 0 exampleX1 ∧
        exampleDelta 1e-5 = -(Real.exp ξ₁ * Real.sin ξ₁ / 6) * examplePolyB 1e-5 ∧
        exampleDelta 1e-5 = -(Real.exp ξ₂ * Real.sin ξ₂ / 6) * examplePolyB 1e-5 ∧
        (∀ η ∈ Set.Icc (0 : ℝ) (3 * Real.pi / 4),
          exampleDelta 1e-5 = -(Real.exp η * Real.sin η / 6) * examplePolyB 1e-5 → η = ξ₁) ∧
        (∀ η ∈ Set.Icc (3 * Real.pi / 4) exampleX1,
          exampleDelta 1e-5 = -(Real.exp η * Real.sin η / 6) * examplePolyB 1e-5 → η = ξ₂) ∧
        ∀ ξ ∈ Set.Icc 0 exampleX1,
          (exampleDelta 1e-5 = -(Real.exp ξ * Real.sin ξ / 6) * examplePolyB 1e-5 ↔
            ξ = ξ₁ ∨ ξ = ξ₂) := by
  obtain ⟨ξ₁, hξ₁_ioo, hξ₁_eq⟩ := exists_root_left_mem_Ioo
  obtain ⟨ξ₂, hξ₂_ioo, hξ₂_eq⟩ := exists_root_right_mem_Ioo
  have hξ₁_icc : ξ₁ ∈ Set.Icc (0 : ℝ) (3 * Real.pi / 4) :=
    ⟨by linarith [hξ₁_ioo.1], by linarith [hξ₁_ioo.2, Real.pi_gt_d6]⟩
  have hξ₂_icc : ξ₂ ∈ Set.Icc (3 * Real.pi / 4) exampleX1 :=
    ⟨by linarith [hξ₂_ioo.1, Real.pi_lt_d6], by linarith [hξ₂_ioo.2, exampleX1_gt]⟩
  have hξ₁_res : exampleDelta 1e-5 = -(Real.exp ξ₁ * Real.sin ξ₁ / 6) * examplePolyB 1e-5 :=
    (example_xz_residual_iff ξ₁).mpr hξ₁_eq
  have hξ₂_res : exampleDelta 1e-5 = -(Real.exp ξ₂ * Real.sin ξ₂ / 6) * examplePolyB 1e-5 :=
    (example_xz_residual_iff ξ₂).mpr hξ₂_eq
  have huniq_left : ∀ η ∈ Set.Icc (0 : ℝ) (3 * Real.pi / 4),
      exampleDelta 1e-5 = -(Real.exp η * Real.sin η / 6) * examplePolyB 1e-5 → η = ξ₁ := by
    intro η hη hres
    exact strictMonoOn_exampleF_Icc_left.injOn hη hξ₁_icc
      (((example_xz_residual_iff η).mp hres).trans hξ₁_eq.symm)
  have huniq_right : ∀ η ∈ Set.Icc (3 * Real.pi / 4) exampleX1,
      exampleDelta 1e-5 = -(Real.exp η * Real.sin η / 6) * examplePolyB 1e-5 → η = ξ₂ := by
    intro η hη hres
    exact strictAntiOn_exampleF_Icc_right.injOn hη hξ₂_icc
      (((example_xz_residual_iff η).mp hres).trans hξ₂_eq.symm)
  refine ⟨ξ₁, hξ₁_ioo, ξ₂, hξ₂_ioo,
    ⟨by linarith [hξ₁_ioo.1], by linarith [hξ₁_ioo.2, exampleX1_gt]⟩,
    ⟨by linarith [hξ₂_ioo.1], by linarith [hξ₂_ioo.2, exampleX1_gt]⟩,
    hξ₁_res, hξ₂_res, huniq_left, huniq_right, ?_⟩
  intro ξ hξ
  constructor
  · intro hres
    rcases le_or_gt ξ (3 * Real.pi / 4) with hle | hgt
    · exact Or.inl (huniq_left ξ ⟨hξ.1, hle⟩ hres)
    · exact Or.inr (huniq_right ξ ⟨hgt.le, hξ.2⟩ hres)
  · rintro (rfl | rfl)
    · exact hξ₁_res
    · exact hξ₂_res

/-- **Rejection of the lower initial root $\xi_z^{(1)} \approx 0.9022$:** there exists a continuous
curve $\xi_1 : \mathbb{R} \to \mathbb{R}$ on $[10^{-5}, 2.75]$ taking values in
$(-\pi/4, 3\pi/4)$ such that $|\xi_1(10^{-5}) - 0.9022| < 5 \times 10^{-5}$, $\xi_1$ solves the
Section 4 Rolle differential equation on $(10^{-5}, 2.75)$ and satisfies `IsHermiteRolleResidual` on
$[10^{-5}, 2.75]$, $\xi_1(2.75) < 0$ (violating the Rolle constraint $0 < \xi(x) < 3\pi/2$), and
every continuous curve on $[10^{-5}, 2.75]$ valued in $(-\pi/4, 3\pi/4)$ that either satisfies
`IsHermiteRolleResidual` or solves the ODE with the initial residual at $10^{-5}$ coincides with
$\xi_1$ throughout $[10^{-5}, 2.75]$. -/
theorem example_rejected_branch :
    ∃ ξ₁ : ℝ → ℝ,
      ContinuousOn ξ₁ (Set.Icc (1e-5 : ℝ) 2.75) ∧
      MapsTo ξ₁ (Set.Icc (1e-5 : ℝ) 2.75) (Set.Ioo (-Real.pi / 4) (3 * Real.pi / 4)) ∧
      |ξ₁ 1e-5 - 0.9022| < 5e-5 ∧
      (∀ x ∈ Set.Ioo (1e-5 : ℝ) 2.75, HasDerivAt ξ₁ (exampleODEVectorField x (ξ₁ x)) x) ∧
      (∀ x ∈ Set.Icc (1e-5 : ℝ) 2.75,
        IsHermiteRolleResidual exampleNodes exampleF exampleH3Poly ξ₁ x) ∧
      ξ₁ 2.75 < 0 ∧
      (∀ ζ : ℝ → ℝ,
        ContinuousOn ζ (Set.Icc (1e-5 : ℝ) 2.75) →
        MapsTo ζ (Set.Icc (1e-5 : ℝ) 2.75) (Set.Ioo (-Real.pi / 4) (3 * Real.pi / 4)) →
        (∀ x ∈ Set.Ioo (1e-5 : ℝ) 2.75, HasDerivAt ζ (exampleODEVectorField x (ζ x)) x) →
        IsHermiteRolleResidual exampleNodes exampleF exampleH3Poly ζ 1e-5 →
        Set.EqOn ζ ξ₁ (Set.Icc (1e-5 : ℝ) 2.75)) := by
  let I : Set ℝ := Set.Icc (1e-5 : ℝ) 2.75
  have hαβ : -Real.pi / 4 < 3 * Real.pi / 4 := by linarith [Real.pi_pos]
  have hnode : Disjoint I (Set.range exampleNodes) := by
    rw [Set.disjoint_left]
    rintro t ⟨ht1, ht2⟩ ⟨k, rfl⟩
    rcases fin_two_cases k with rfl | rfl
    · rw [exampleNodes_zero] at ht1
      norm_num at ht1
    · rw [exampleNodes_one] at ht2
      linarith [exampleX1_gt]
  have hf4_eq : iteratedDeriv (2 * 1 + 2) exampleF = fun u ↦ -4 * exampleF u := by
    ext u
    rw [show 2 * 1 + 2 = 4 from rfl, iteratedDeriv_four_exampleF, exampleF_apply]
    ring
  have hcont4 : ContinuousOn (iteratedDeriv (2 * 1 + 2) exampleF)
      (Set.Icc (-Real.pi / 4) (3 * Real.pi / 4)) := by
    rw [hf4_eq]
    exact continuous_const.continuousOn.mul contDiff_exampleF.continuous.continuousOn
  have hanti4 : StrictAntiOn (iteratedDeriv (2 * 1 + 2) exampleF)
      (Set.Icc (-Real.pi / 4) (3 * Real.pi / 4)) := by
    intro u hu v hv huv
    rw [hf4_eq]
    have hlt := strictMonoOn_exampleF_negQuarter_threeQuarter hu hv huv
    linarith
  have hrange : ∀ t ∈ I,
      normalizedHermiteError exampleNodes exampleF exampleH3Poly t ∈
        Set.Ioo (iteratedDeriv (2 * 1 + 2) exampleF (3 * Real.pi / 4))
          (iteratedDeriv (2 * 1 + 2) exampleF (-Real.pi / 4)) := by
    intro t ⟨ht1, ht2⟩
    rw [normalizedHermiteError_example_eq, hf4_eq]
    have hlo : exampleF (-Real.pi / 4) < exampleTargetRatio t := by
      have h1 := exampleF_negQuarter_lt
      have h2 := exampleTargetRatio_ge_on_Ioc t ⟨by linarith, ht2⟩
      linarith
    have hhi : exampleTargetRatio t < exampleF (3 * Real.pi / 4) := by
      rw [exampleTargetRatio_eq_exampleHGTarget (by linarith) (by linarith [exampleX1_gt])]
      exact (exampleHGTarget_mem_Ioo ⟨by linarith, by linarith [exampleX1_gt]⟩).2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨huniq_pt, ξ₁, hξ₁_maps, hξ₁_res, hξ₁_cont_imp, hξ₁_deriv⟩ :=
    existsUnique_rolle_branch_of_strictAntiOn (H := exampleH3Poly) hαβ hnode hcont4 hanti4 hrange
  have hξ₁_cont : ContinuousOn ξ₁ I := hξ₁_cont_imp contDiff_exampleF.continuous.continuousOn
  have hf5_ne : ∀ u ∈ Set.Ioo (-Real.pi / 4) (3 * Real.pi / 4),
      iteratedDeriv (2 * 1 + 3) exampleF u ≠ 0 := by
    intro u hu
    rw [show 2 * 1 + 3 = 5 from rfl, iteratedDeriv_five_exampleF]
    have hpos := sin_add_cos_pos_of_mem_Ioo hu
    have hexp := Real.exp_pos u
    nlinarith
  have hξ₁_ode : ∀ x ∈ Set.Ioo (1e-5 : ℝ) 2.75,
      HasDerivAt ξ₁ (exampleODEVectorField x (ξ₁ x)) x := by
    intro x hx
    have hx_int : x ∈ interior I := by rwa [interior_Icc]
    have hf_diff : DifferentiableAt ℝ exampleF x := (hasDerivAt_exampleF x).differentiableAt
    have hf4_diff : DifferentiableAt ℝ (iteratedDeriv (2 * 1 + 2) exampleF) (ξ₁ x) := by
      rw [hf4_eq]
      exact (hasDerivAt_exampleF (ξ₁ x)).differentiableAt.const_mul (-4)
    have hd := hξ₁_deriv x hx_int hf_diff hf4_diff
      (hf5_ne (ξ₁ x) (hξ₁_maps (Set.Ioo_subset_Icc_self hx)))
    rwa [rolleODEVectorField_example_eq] at hd
  have hxz_mem : (1e-5 : ℝ) ∈ I := ⟨le_rfl, by norm_num⟩
  have hξ₁_xz_eq : exampleF (ξ₁ 1e-5) = exampleTargetRatio 1e-5 :=
    (example_xz_residual_iff (ξ₁ 1e-5)).mp
      ((isHermiteRolleResidual_example_iff ξ₁ 1e-5).mp (hξ₁_res 1e-5 hxz_mem))
  have hf0 : exampleF 0 = 0 := by simp
  have hξ₁_xz_nonneg : 0 ≤ ξ₁ 1e-5 := by
    by_contra! hneg
    have hu_mem : ξ₁ 1e-5 ∈ Set.Icc (-Real.pi / 4) (3 * Real.pi / 4) :=
      Set.Ioo_subset_Icc_self (hξ₁_maps hxz_mem)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-Real.pi / 4) (3 * Real.pi / 4) :=
      ⟨by linarith [Real.pi_pos], by positivity⟩
    have hlt0 : exampleF (ξ₁ 1e-5) < exampleF 0 :=
      strictMonoOn_exampleF_negQuarter_threeQuarter hu_mem h0_mem hneg
    rw [hf0] at hlt0
    linarith [hξ₁_xz_eq, exampleTargetRatio_at_xz_gt]
  have hξ₁_xz_ioo : ξ₁ 1e-5 ∈ Set.Ioo (0.9022 : ℝ) 0.90225 :=
    root_left_mem_Ioo ⟨hξ₁_xz_nonneg, (hξ₁_maps hxz_mem).2.le⟩ hξ₁_xz_eq
  have h275_mem : (2.75 : ℝ) ∈ I := ⟨by norm_num, le_rfl⟩
  have h275_xz : (2.75 : ℝ) ∈ Set.Ioo 0 exampleX1 := ⟨by norm_num, by linarith [exampleX1_gt]⟩
  have hξ₁_275_eq : exampleF (ξ₁ 2.75) = exampleTargetRatio 2.75 := by
    have hres275 := (isHermiteRolleResidual_example_iff ξ₁ 2.75).mp (hξ₁_res 2.75 h275_mem)
    have hB_ne : examplePolyB 2.75 ≠ 0 := (examplePolyB_pos_of_mem_Ioo h275_xz).ne'
    rw [exampleTargetRatio_apply, exampleF_apply, eq_div_iff hB_ne]
    linarith
  have hξ₁_275_neg : ξ₁ 2.75 < 0 := by
    by_contra! hnonneg
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-Real.pi / 4) (3 * Real.pi / 4) :=
      ⟨by linarith [Real.pi_pos], by positivity⟩
    have hu_mem : ξ₁ 2.75 ∈ Set.Icc (-Real.pi / 4) (3 * Real.pi / 4) :=
      Set.Ioo_subset_Icc_self (hξ₁_maps h275_mem)
    have hge0 : exampleF 0 ≤ exampleF (ξ₁ 2.75) :=
      strictMonoOn_exampleF_negQuarter_threeQuarter.monotoneOn h0_mem hu_mem hnonneg
    rw [hf0] at hge0
    linarith [hξ₁_275_eq, exampleTargetRatio_275_lt_zero]
  refine ⟨ξ₁, hξ₁_cont, hξ₁_maps, abs_root_left_sub_lt hξ₁_xz_ioo, hξ₁_ode, hξ₁_res,
    hξ₁_275_neg, ?_⟩
  intro ζ hζ_cont hζ_maps hζ_ode hζ_init
  have hζ_ode' : ∀ t ∈ Set.Ioo (1e-5 : ℝ) 2.75,
      HasDerivAt ζ (rolleODEVectorField exampleNodes exampleF exampleH3Poly t (ζ t)) t := by
    intro t ht
    rw [rolleODEVectorField_example_eq]
    exact hζ_ode t ht
  have hζ_res : ∀ t ∈ I, IsHermiteRolleResidual exampleNodes exampleF exampleH3Poly ζ t :=
    isHermiteRolleResidual_of_ode_ivp hnode hxz_mem isOpen_Ioo
      (contDiff_exampleF.of_le le_top).contDiffOn hζ_maps
      contDiff_exampleF.continuous.continuousOn
      (fun t _ ↦ (hasDerivAt_exampleF t).differentiableAt)
      hζ_cont hζ_ode'
      (fun t ht ↦ hf5_ne (ζ t) (hζ_maps (Set.Ioo_subset_Icc_self ht)))
      hζ_init
  intro t ht
  obtain ⟨u, ⟨_, _⟩, hu_uniq⟩ := huniq_pt t ht
  have hζ_eq : ζ t = u :=
    hu_uniq (ζ t)
      ⟨Set.Ioo_subset_Icc_self (hζ_maps ht),
        (isHermiteRolleResidual_iff _ _ _ _ _).mp (hζ_res t ht)⟩
  have hξ₁_eq : ξ₁ t = u :=
    hu_uniq (ξ₁ t)
      ⟨Set.Ioo_subset_Icc_self (hξ₁_maps ht),
        (isHermiteRolleResidual_iff _ _ _ _ _).mp (hξ₁_res t ht)⟩
  exact hζ_eq.trans hξ₁_eq.symm

/-! ### 5. Global Acceptable Rolle Function $\xi(x)$ from $\xi_z^{(2)} \approx 3.0498$ -/

private lemma image_exampleF_Ioo_right :
    exampleF '' Set.Ioo (3 * Real.pi / 4) exampleX1 =
      Set.Ioo (exampleF exampleX1) (exampleF (3 * Real.pi / 4)) := by
  have hlt : 3 * Real.pi / 4 < exampleX1 := by rw [exampleX1_def]; linarith [Real.pi_pos]
  have himg_neg :
      (fun u ↦ -exampleF u) '' Set.Ioo (3 * Real.pi / 4) exampleX1 =
        Set.Ioo (-exampleF (3 * Real.pi / 4)) (-exampleF exampleX1) :=
    ContinuousOn.image_Ioo_of_strictMonoOn hlt.le
      contDiff_exampleF.continuous.neg.continuousOn strictAntiOn_exampleF_Icc_right.neg
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hmem : -exampleF u ∈ (fun v ↦ -exampleF v) '' Set.Ioo (3 * Real.pi / 4) exampleX1 :=
      ⟨u, hu, rfl⟩
    rw [himg_neg] at hmem
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  · intro hy
    have hmem : -y ∈ Set.Ioo (-exampleF (3 * Real.pi / 4)) (-exampleF exampleX1) :=
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [← himg_neg] at hmem
    rcases hmem with ⟨u, hu, hu_eq⟩
    exact ⟨u, hu, by linarith⟩

/-- Surjectivity of $f(u) = e^u \sin u$ from $(3\pi/4, 3\pi/2)$ onto
$(f(3\pi/2), f(3\pi/4))$. -/
theorem exists_mem_Ioo_exampleF_eq {y : ℝ}
    (hy : y ∈ Set.Ioo (exampleF exampleX1) (exampleF (3 * Real.pi / 4))) :
    ∃ u ∈ Set.Ioo (3 * Real.pi / 4) exampleX1, exampleF u = y := by
  rw [← image_exampleF_Ioo_right] at hy
  rcases hy with ⟨u, hu, rfl⟩
  exact ⟨u, hu, rfl⟩

/-- The globally acceptable Section 4 Rolle function $\xi : \mathbb{R} \to \mathbb{R}$, defined by
inverting $f$ on $(3\pi/4, 3\pi/2)$ against the smooth Hermite--Genocchi target
`exampleHGTarget` whenever `exampleHGTarget x` belongs to $(f(3\pi/2), f(3\pi/4))$ (which holds on
an open neighborhood of $[0, 3\pi/2]$). -/
noncomputable def exampleRolleFn (x : ℝ) : ℝ :=
  @dite ℝ (exampleHGTarget x ∈ Set.Ioo (exampleF exampleX1) (exampleF (3 * Real.pi / 4)))
    (Classical.dec _)
    (fun hx ↦ (exists_mem_Ioo_exampleF_eq hx).choose)
    (fun _ ↦ exampleX1)

theorem exampleRolleFn_def (x : ℝ) :
    exampleRolleFn x =
      @dite ℝ (exampleHGTarget x ∈ Set.Ioo (exampleF exampleX1) (exampleF (3 * Real.pi / 4)))
        (Classical.dec _)
        (fun hx ↦ (exists_mem_Ioo_exampleF_eq hx).choose)
        (fun _ ↦ exampleX1) := by
  rfl

private lemma exampleRolleFn_spec_of_mem {x : ℝ}
    (hx : exampleHGTarget x ∈ Set.Ioo (exampleF exampleX1) (exampleF (3 * Real.pi / 4))) :
    exampleRolleFn x ∈ Set.Ioo (3 * Real.pi / 4) exampleX1 ∧
      exampleF (exampleRolleFn x) = exampleHGTarget x := by
  have hd : exampleRolleFn x = (exists_mem_Ioo_exampleF_eq hx).choose := by
    simp only [exampleRolleFn_def, dite_eq_left hx]
  rw [hd]
  exact (exists_mem_Ioo_exampleF_eq hx).choose_spec

/-- On the entire closed interval $[0, 3\pi/2]$, `exampleRolleFn x` lies strictly inside
$(3\pi/4, 3\pi/2)$. -/
theorem exampleRolleFn_mem_Ioo {x : ℝ} (hx : x ∈ Set.Icc 0 exampleX1) :
    exampleRolleFn x ∈ Set.Ioo (3 * Real.pi / 4) exampleX1 :=
  (exampleRolleFn_spec_of_mem (exampleHGTarget_mem_Ioo hx)).1

/-- On all of $[0, 3\pi/2]$, `exampleRolleFn` satisfies the strict Rolle node inequality
$0 < \xi(x) < 3\pi/2$. -/
theorem exampleRolleFn_pos_and_lt {x : ℝ} (hx : x ∈ Set.Icc 0 exampleX1) :
    0 < exampleRolleFn x ∧ exampleRolleFn x < exampleX1 := by
  have hmem := exampleRolleFn_mem_Ioo hx
  exact ⟨lt_trans (by positivity) hmem.1, hmem.2⟩

/-- On $[0, 3\pi/2]$, $f(\xi(x))$ coincides identically with `exampleHGTarget x`. -/
theorem exampleF_comp_exampleRolleFn {x : ℝ} (hx : x ∈ Set.Icc 0 exampleX1) :
    exampleF (exampleRolleFn x) = exampleHGTarget x :=
  (exampleRolleFn_spec_of_mem (exampleHGTarget_mem_Ioo hx)).2

/-- On $[0, 3\pi/2]$, the composite fourth derivative $f^{(4)}(\xi(x))$ equals
$-4 \cdot \mathrm{exampleHGTarget}(x)$. -/
theorem iteratedDeriv_four_exampleF_comp_exampleRolleFn {x : ℝ} (hx : x ∈ Set.Icc 0 exampleX1) :
    iteratedDeriv 4 exampleF (exampleRolleFn x) = -4 * exampleHGTarget x := by
  rw [iteratedDeriv_four_exampleF,
    show -4 * Real.exp (exampleRolleFn x) * Real.sin (exampleRolleFn x) =
      -4 * exampleF (exampleRolleFn x) by rw [exampleF_apply]; ring,
    exampleF_comp_exampleRolleFn hx]

/-- On $[0, 3\pi/2]$, $f^{(4)}(\xi(x)) = 24\,\mathcal{I}_4(f^{(4)}; 0, 0, x_1, x_1, x)$. -/
theorem iteratedDeriv_four_comp_exampleRolleFn_eq_hg {x : ℝ} (hx : x ∈ Set.Icc 0 exampleX1) :
    iteratedDeriv 4 exampleF (exampleRolleFn x) =
      24 * Lagrange.hermiteGenocchi 4 exampleF ![0, 0, exampleX1, exampleX1, x] := by
  rw [iteratedDeriv_four_exampleF_comp_exampleRolleFn hx,
    exampleHGTarget_eq_neg_six_mul_hermiteGenocchi]
  ring

/-- Four-decimal-place verification $|\xi(10^{-5}) - 3.0498| < 5 \times 10^{-5}$ for the
acceptable Rolle function at $x_z = 10^{-5}$. -/
theorem abs_exampleRolleFn_at_xz_sub_lt : |exampleRolleFn 1e-5 - 3.0498| < 5e-5 := by
  have hxz_icc : (1e-5 : ℝ) ∈ Set.Icc 0 exampleX1 :=
    ⟨by norm_num, (lt_trans (by norm_num) exampleX1_gt).le⟩
  have hmem := Set.Ioo_subset_Icc_self (exampleRolleFn_mem_Ioo hxz_icc)
  have heq : exampleF (exampleRolleFn 1e-5) = exampleTargetRatio 1e-5 := by
    rw [exampleF_comp_exampleRolleFn hxz_icc,
      exampleTargetRatio_eq_exampleHGTarget (by norm_num)
        ((lt_trans (by norm_num) exampleX1_gt).ne)]
  exact abs_root_right_sub_lt (root_right_mem_Ioo hmem heq)

/-- `exampleRolleFn` satisfies the pointwise Hermite Rolle residual identity across the entire
closed interval $[0, 3\pi/2]$. -/
theorem isHermiteRolleResidual_exampleRolleFn {x : ℝ} (hx : x ∈ Set.Icc 0 exampleX1) :
    IsHermiteRolleResidual exampleNodes exampleF exampleH3Poly exampleRolleFn x := by
  by_cases hx0 : x = 0
  · subst hx0
    exact isHermiteRolleResidual_at_node exampleNodes exampleF exampleH3Poly exampleRolleFn 0
      (by rw [exampleNodes_zero, exampleH3Poly_eval, exampleH3_interp_left])
  · by_cases hx1 : x = exampleX1
    · subst hx1
      exact isHermiteRolleResidual_at_node exampleNodes exampleF exampleH3Poly exampleRolleFn 1
        (by rw [exampleNodes_one, exampleH3Poly_eval, exampleH3_interp_right])
    · rw [isHermiteRolleResidual_example_iff]
      have hx_ioo : x ∈ Set.Ioo 0 exampleX1 :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
      have hf_eq : exampleF (exampleRolleFn x) = exampleTargetRatio x := by
        rw [exampleF_comp_exampleRolleFn hx, exampleTargetRatio_eq_exampleHGTarget hx0 hx1]
      have hd := exampleDelta_eq_rolle_rhs hx_ioo hf_eq
      rw [iteratedDeriv_four_exampleF] at hd
      linarith

/-- Continuity of `exampleRolleFn` across the entire closed interval $[0, 3\pi/2]$, including both
interpolation nodes $0$ and $3\pi/2$. -/
theorem continuousOn_exampleRolleFn : ContinuousOn exampleRolleFn (Set.Icc 0 exampleX1) := by
  let ψ : ℝ → ℝ := fun y ↦
    @dite ℝ (y ∈ Set.Ioo (exampleF exampleX1) (exampleF (3 * Real.pi / 4)))
      (Classical.dec _)
      (fun hy ↦ (exists_mem_Ioo_exampleF_eq hy).choose)
      (fun _ ↦ exampleX1)
  have hψ_spec : ∀ y (hy : y ∈ Set.Ioo (exampleF exampleX1) (exampleF (3 * Real.pi / 4))),
      ψ y ∈ Set.Ioo (3 * Real.pi / 4) exampleX1 ∧ exampleF (ψ y) = y := by
    intro y hy
    have hd : ψ y = (exists_mem_Ioo_exampleF_eq hy).choose := by
      simp only [ψ, dite_eq_left hy]
    rw [hd]
    exact (exists_mem_Ioo_exampleF_eq hy).choose_spec
  have hanti_ψ : StrictAntiOn ψ (Set.Ioo (exampleF exampleX1) (exampleF (3 * Real.pi / 4))) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    obtain ⟨h₁, heq₁⟩ := hψ_spec y₁ hy₁
    obtain ⟨h₂, heq₂⟩ := hψ_spec y₂ hy₂
    by_contra! hle
    rcases hle.eq_or_lt with heq | hgt
    · rw [← heq₁, ← heq₂, heq] at hlt
      exact lt_irrefl _ hlt
    · have := strictAntiOn_exampleF_Icc_right (Set.Ioo_subset_Icc_self h₁)
        (Set.Ioo_subset_Icc_self h₂) hgt
      rw [heq₁, heq₂] at this
      exact not_lt_of_gt hlt this
  have hmono_neg_ψ :
      StrictMonoOn (fun y ↦ -ψ y)
        (Set.Ioo (exampleF exampleX1) (exampleF (3 * Real.pi / 4))) :=
    hanti_ψ.neg
  have hcont_ψ :
      ∀ y ∈ Set.Ioo (exampleF exampleX1) (exampleF (3 * Real.pi / 4)), ContinuousAt ψ y := by
    intro y hy
    obtain ⟨hu, _⟩ := hψ_spec y hy
    have hneg_cont : ContinuousAt (fun z ↦ -ψ z) y := by
      refine hmono_neg_ψ.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hy.1 hy.2) ?_
      have hsub : Set.Ioo (-exampleX1) (-(3 * Real.pi / 4)) ⊆
          (fun z ↦ -ψ z) '' Set.Ioo (exampleF exampleX1) (exampleF (3 * Real.pi / 4)) := by
        intro w hw
        have hv : -w ∈ Set.Ioo (3 * Real.pi / 4) exampleX1 :=
          ⟨by linarith [hw.2], by linarith [hw.1]⟩
        have hfv : exampleF (-w) ∈ Set.Ioo (exampleF exampleX1) (exampleF (3 * Real.pi / 4)) := by
          rw [← image_exampleF_Ioo_right]
          exact ⟨-w, hv, rfl⟩
        obtain ⟨hψ_fv, heq_fv⟩ := hψ_spec (exampleF (-w)) hfv
        have hψ_eq : ψ (exampleF (-w)) = -w :=
          strictAntiOn_exampleF_Icc_right.injOn (Set.Ioo_subset_Icc_self hψ_fv)
            (Set.Ioo_subset_Icc_self hv) heq_fv
        exact ⟨exampleF (-w), hfv, by dsimp only; rw [hψ_eq, neg_neg]⟩
      exact Filter.mem_of_superset
        (Ioo_mem_nhds (neg_lt_neg hu.2) (neg_lt_neg hu.1)) hsub
    simpa using hneg_cont.neg
  have hcomp_eq : exampleRolleFn = ψ ∘ exampleHGTarget := rfl
  rw [hcomp_eq]
  intro x hx
  exact (hcont_ψ (exampleHGTarget x) (exampleHGTarget_mem_Ioo hx)).comp_continuousWithinAt
    (contDiff_exampleHGTarget.continuous.continuousWithinAt)

/-- On $(0, 3\pi/2)$, `exampleRolleFn` is differentiable and satisfies the Section 4 Rolle ordinary
differential equation `HasDerivAt exampleRolleFn (exampleODEVectorField x (exampleRolleFn x)) x`. -/
theorem hasDerivAt_exampleRolleFn {x : ℝ} (hx : x ∈ Set.Ioo 0 exampleX1) :
    HasDerivAt exampleRolleFn (exampleODEVectorField x (exampleRolleFn x)) x := by
  let I : Set ℝ := Set.Ioo 0 exampleX1
  have hαβ : 3 * Real.pi / 4 < exampleX1 := by rw [exampleX1_def]; linarith [Real.pi_pos]
  have hnode : Disjoint I (Set.range exampleNodes) := by
    rw [Set.disjoint_left]
    rintro t ⟨ht1, ht2⟩ ⟨k, rfl⟩
    rcases fin_two_cases k with rfl | rfl
    · rw [exampleNodes_zero] at ht1
      exact lt_irrefl _ ht1
    · rw [exampleNodes_one] at ht2
      exact lt_irrefl _ ht2
  have hf4_eq : iteratedDeriv (2 * 1 + 2) exampleF = fun u ↦ -4 * exampleF u := by
    ext u
    rw [show 2 * 1 + 2 = 4 from rfl, iteratedDeriv_four_exampleF, exampleF_apply]
    ring
  have hcont4 : ContinuousOn (iteratedDeriv (2 * 1 + 2) exampleF)
      (Set.Icc (3 * Real.pi / 4) exampleX1) := by
    rw [hf4_eq]
    exact continuous_const.continuousOn.mul contDiff_exampleF.continuous.continuousOn
  have hmono4 : StrictMonoOn (iteratedDeriv (2 * 1 + 2) exampleF)
      (Set.Icc (3 * Real.pi / 4) exampleX1) := by
    intro u hu v hv huv
    rw [hf4_eq]
    have hlt := strictAntiOn_exampleF_Icc_right hu hv huv
    linarith
  have hrange : ∀ t ∈ I,
      normalizedHermiteError exampleNodes exampleF exampleH3Poly t ∈
        Set.Ioo (iteratedDeriv (2 * 1 + 2) exampleF (3 * Real.pi / 4))
          (iteratedDeriv (2 * 1 + 2) exampleF exampleX1) := by
    intro t ht
    rw [normalizedHermiteError_example_eq, hf4_eq,
      exampleTargetRatio_eq_exampleHGTarget ht.1.ne' ht.2.ne]
    have hmem := exampleHGTarget_mem_Ioo (Set.Ioo_subset_Icc_self ht)
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  obtain ⟨huniq_pt, ξ_ode, hξ_maps, hξ_res, _, hξ_deriv⟩ :=
    existsUnique_rolle_branch_of_strictMonoOn (H := exampleH3Poly) hαβ hnode hcont4 hmono4 hrange
  have heq_on : Set.EqOn ξ_ode exampleRolleFn I := by
    intro t ht
    obtain ⟨u, ⟨_, _⟩, hu_uniq⟩ := huniq_pt t ht
    have h1 : ξ_ode t = u :=
      hu_uniq (ξ_ode t)
        ⟨Set.Ioo_subset_Icc_self (hξ_maps ht),
          (isHermiteRolleResidual_iff _ _ _ _ _).mp (hξ_res t ht)⟩
    have h2 : exampleRolleFn t = u :=
      hu_uniq (exampleRolleFn t)
        ⟨Set.Ioo_subset_Icc_self (exampleRolleFn_mem_Ioo (Set.Ioo_subset_Icc_self ht)),
          (isHermiteRolleResidual_iff _ _ _ _ _).mp
            (isHermiteRolleResidual_exampleRolleFn (Set.Ioo_subset_Icc_self ht))⟩
    exact h1.trans h2.symm
  have hf5_ne : iteratedDeriv (2 * 1 + 3) exampleF (ξ_ode x) ≠ 0 := by
    rw [show 2 * 1 + 3 = 5 from rfl, iteratedDeriv_five_exampleF]
    have hneg := sin_add_cos_neg_of_mem_Ioo_right (hξ_maps hx)
    have hexp := Real.exp_pos (ξ_ode x)
    nlinarith
  have hf4_diff : DifferentiableAt ℝ (iteratedDeriv (2 * 1 + 2) exampleF) (ξ_ode x) := by
    rw [hf4_eq]
    exact (hasDerivAt_exampleF (ξ_ode x)).differentiableAt.const_mul (-4)
  have hd_ode := hξ_deriv x (by rwa [isOpen_Ioo.interior_eq])
    (hasDerivAt_exampleF x).differentiableAt hf4_diff hf5_ne
  rw [rolleODEVectorField_example_eq, heq_on hx] at hd_ode
  exact hd_ode.congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦ (heq_on ht).symm)

/-- Global real-analyticity (`ContDiff ℝ ⊤`) of `-4 * exampleHGTarget`, which represents
$f^{(4)}(\xi(x))$ across $[0, 3\pi/2]$. -/
theorem contDiff_neg_four_mul_exampleHGTarget :
    ContDiff ℝ ⊤ (fun x ↦ -4 * exampleHGTarget x) :=
  contDiff_const.mul contDiff_exampleHGTarget

/-- $C^4$ regularity of the Section 5 target function $x \mapsto f^{(4)}(\xi(x))$ across the entire
closed interval $[0, 3\pi/2]$ (needed for the fourth-order clamped cubic spline error bound). -/
theorem contDiffOn_exampleRolleFn_iteratedDeriv4 :
    ContDiffOn ℝ 4 (fun x ↦ iteratedDeriv 4 exampleF (exampleRolleFn x))
      (Set.Icc 0 exampleX1) :=
  ((contDiff_neg_four_mul_exampleHGTarget.of_le le_top).contDiffOn).congr
    fun _ hx ↦ iteratedDeriv_four_exampleF_comp_exampleRolleFn hx

/-- **Global uniqueness of the acceptable continuous Rolle function on $[0, 3\pi/2]$:**
any continuous function $\xi : \mathbb{R} \to \mathbb{R}$ on $[0, 3\pi/2]$ satisfying the Rolle
node constraint $0 < \xi(x) < 3\pi/2$ and `IsHermiteRolleResidual` on $(0, 3\pi/2)$ coincides
identically with `exampleRolleFn` on all of $[0, 3\pi/2]$. -/
theorem eqOn_exampleRolleFn_of_isHermiteRolleResidual {ξ : ℝ → ℝ}
    (hcont : ContinuousOn ξ (Set.Icc 0 exampleX1))
    (hmem : ∀ x ∈ Set.Ioo 0 exampleX1, ξ x ∈ Set.Ioo 0 exampleX1)
    (hres : ∀ x ∈ Set.Ioo 0 exampleX1,
      IsHermiteRolleResidual exampleNodes exampleF exampleH3Poly ξ x) :
    Set.EqOn ξ exampleRolleFn (Set.Icc 0 exampleX1) := by
  have hf_eq : ∀ x ∈ Set.Ioo 0 exampleX1, exampleF (ξ x) = exampleHGTarget x := by
    intro x hx
    have hr := (isHermiteRolleResidual_example_iff ξ x).mp (hres x hx)
    have hB_ne : examplePolyB x ≠ 0 := (examplePolyB_pos_of_mem_Ioo hx).ne'
    rw [← exampleTargetRatio_eq_exampleHGTarget hx.1.ne' hx.2.ne, exampleTargetRatio_apply,
      exampleF_apply, eq_div_iff hB_ne]
    linarith
  have hne_peak : ∀ x ∈ Set.Ioo 0 exampleX1, ξ x ≠ 3 * Real.pi / 4 := by
    intro x hx hEq
    have hval := hf_eq x hx
    rw [hEq] at hval
    exact (exampleHGTarget_mem_Ioo (Set.Ioo_subset_Icc_self hx)).2.ne hval.symm
  have h275_mem : (2.75 : ℝ) ∈ Set.Ioo 0 exampleX1 :=
    ⟨by norm_num, lt_trans (by norm_num) exampleX1_gt⟩
  have h275_gt : 3 * Real.pi / 4 < ξ 2.75 := by
    by_contra! hle
    have hpos_ξ : 0 < ξ 2.75 := (hmem 2.75 h275_mem).1
    have hsin_pos : 0 < Real.sin (ξ 2.75) :=
      Real.sin_pos_of_pos_of_lt_pi hpos_ξ (by linarith [Real.pi_pos])
    have hf_pos : 0 < exampleF (ξ 2.75) := by
      rw [exampleF_apply]
      exact mul_pos (Real.exp_pos _) hsin_pos
    have hf_neg : exampleF (ξ 2.75) < 0 := by
      rw [hf_eq 2.75 h275_mem,
        ← exampleTargetRatio_eq_exampleHGTarget h275_mem.1.ne' h275_mem.2.ne]
      exact exampleTargetRatio_275_lt_zero
    linarith
  have hgt_all : ∀ x ∈ Set.Ioo 0 exampleX1, 3 * Real.pi / 4 < ξ x := by
    intro x hx
    by_contra! hle
    have huIcc_sub_ioo : Set.uIcc x 2.75 ⊆ Set.Ioo 0 exampleX1 :=
      (convex_Ioo 0 exampleX1).ordConnected.uIcc_subset hx h275_mem
    have hcont_u : ContinuousOn ξ (Set.uIcc x 2.75) :=
      hcont.mono (huIcc_sub_ioo.trans Set.Ioo_subset_Icc_self)
    obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_uIcc hcont_u
      ⟨min_le_of_left_le hle, le_max_of_le_right h275_gt.le⟩
    exact hne_peak c (huIcc_sub_ioo hc_mem) hc_eq
  have heq_ioo : Set.EqOn ξ exampleRolleFn (Set.Ioo 0 exampleX1) := by
    intro x hx
    have hξ_icc : ξ x ∈ Set.Icc (3 * Real.pi / 4) exampleX1 :=
      ⟨(hgt_all x hx).le, (hmem x hx).2.le⟩
    have hr_icc : exampleRolleFn x ∈ Set.Icc (3 * Real.pi / 4) exampleX1 :=
      Set.Ioo_subset_Icc_self (exampleRolleFn_mem_Ioo (Set.Ioo_subset_Icc_self hx))
    exact strictAntiOn_exampleF_Icc_right.injOn hξ_icc hr_icc
      ((hf_eq x hx).trans (exampleF_comp_exampleRolleFn (Set.Ioo_subset_Icc_self hx)).symm)
  have hclos : Set.Icc 0 exampleX1 ⊆ closure (Set.Ioo 0 exampleX1) := by
    rw [closure_Ioo exampleX1_ne_zero.symm]
  exact heq_ioo.of_subset_closure hcont continuousOn_exampleRolleFn Set.Ioo_subset_Icc_self hclos

end Papers.arxiv_2303_04882
