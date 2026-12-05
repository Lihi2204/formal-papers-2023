module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Selçuk Kutluay, Nuri Murat Yağmurlu, Ali Sercan Karakaş, "A Robust Septic Hermite Collocation
technique for Dirichlet Boundary Condition Heat Conduction Equation", arXiv:2312.05042 (v1)
(2023-12-08), https://arxiv.org/abs/2312.05042v1. Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Interpolation.HermiteCollocation.Basis
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Statement Discrepancies, Counterexamples, and Repaired Identities for `arXiv:2312.05042v1`

Formalization of the three formula and derivation discrepancies in Kutluay, Yağmurlu, and Karakaş
(`arXiv:2312.05042v1`), together with concrete counterexamples on the paper's polynomial,
Gauss–Legendre, and shifted Chebyshev collocation carriers and sharp repaired identities:

1. **Sign discrepancy in $B_2(\xi)$** (Section 3, lines 300–301): the printed polynomial
   $B_2(\xi) = h(-240\xi^2 + 900\xi^3 + 1080\xi^4 + 420\xi^5)$ carries $+1080\xi^4$ instead of
   $-1080\xi^4$, differing from the second derivative $H_2''(\xi)$ by $2160 h \xi^4$.
2. **Dirichlet boundary-elimination justification at interior collocation points vs. endpoints**
   (Section 4, lines 417–426): the derivation of $a_1^n = 0$ and $a_{6N+1}^n = 0$ cites
   $H_{m1} = 0$ ($m = 2, \dots, 8$) and $H_{m6} = 0$ ($m \in \{1,2,3,4,5,6,8\}$) at the interior
   collocation indices $i = 1, 6$, whereas $H_7(\xi) > 0$ and $H_1(\xi) > 0$ at every interior point
   $\xi \in (0, 1)$ (in particular at the 6-point Gauss–Legendre and 6-point shifted Chebyshev
   collocation nodes); evaluating at the element endpoints $\xi = 0$ and $\xi = 1$ yields the exact
   boundary elimination $a_1^n = 0$ and $a_{6N+1}^n = 0$.
3. **Local summation upper limit $N + 4$ in Eq. (4) vs. 8 basis functions in Eq. (5)**
   (Section 3, , lines 245–248): the printed upper limit $j = 1, \dots, N + 4$ omits the
   right-endpoint basis terms $H_6, H_7, H_8$ when $N = 1$ (and omits $H_7, H_8$ for $N \le 2$),
   whereas the 8-term local septic Hermite expansion of Eq. (5) reproduces all eight Hermite
   degrees of freedom.

## Main declarations

- **Discrepancy 1 ($B_2(\xi)$ second-derivative sign)**:
  - `PDE.SepticHermiteCollocation.paperB2`,
    `PDE.SepticHermiteCollocation.paperB2_def`,
    `PDE.SepticHermiteCollocation.paperB2_eval`: printed polynomial $B_2(\xi)$.
  - `PDE.SepticHermiteCollocation.paperB2_eval_sub_secondDeriv`,
    `PDE.SepticHermiteCollocation.paperB2_ne_secondDeriv`,
    `PDE.SepticHermiteCollocation.paperB2_eval_one_ne`: exact pointwise residual $2160 h \xi^4$,
    polynomial disequality for $h \ne 0$, and concrete counterexample at $h = 1$, $\xi = 1$.
  - `PDE.SepticHermiteCollocation.repairedB2_eq_secondDeriv`: repaired closed-form second derivative
    identity.
- **Discrepancy 2 (Dirichlet boundary elimination at interior nodes vs. endpoints)**:
  - `PDE.SepticHermiteCollocation.septicBasis_six_eval_pos_of_mem_Ioo`,
    `PDE.SepticHermiteCollocation.septicBasis_six_eval_ne_zero_of_mem_Ioo`,
    `PDE.SepticHermiteCollocation.septicBasis_zero_eval_pos_of_mem_Ioo`,
    `PDE.SepticHermiteCollocation.septicBasis_zero_eval_ne_zero_of_mem_Ioo`: strict positivity and
    nonvanishing of $H_7(\xi)$ and $H_1(\xi)$ across all $\xi \in (0, 1)$ and $h \in \mathbb{R}$.
  - `PDE.SepticHermiteCollocation.septicBasis_six_gaussLegendre_first_ne_zero`,
    `PDE.SepticHermiteCollocation.septicBasis_zero_gaussLegendre_last_ne_zero`: counterexample
    instantiations on the 6-point Gauss–Legendre collocation nodes $\xi_1, \xi_6$.
  - `PDE.SepticHermiteCollocation.shiftedChebyshevSixFirst`,
    `PDE.SepticHermiteCollocation.shiftedChebyshevSixFirst_def`,
    `PDE.SepticHermiteCollocation.shiftedChebyshevSixLast`,
    `PDE.SepticHermiteCollocation.shiftedChebyshevSixLast_def`,
    `PDE.SepticHermiteCollocation.shiftedChebyshevSixFirst_mem_Ioo`,
    `PDE.SepticHermiteCollocation.shiftedChebyshevSixLast_mem_Ioo`,
    `PDE.SepticHermiteCollocation.eval_chebyshev_T_six_shiftedChebyshevSixFirst`,
    `PDE.SepticHermiteCollocation.eval_chebyshev_T_six_shiftedChebyshevSixLast`,
    `PDE.SepticHermiteCollocation.septicBasis_six_shiftedChebyshevSixFirst_ne_zero`,
    `PDE.SepticHermiteCollocation.septicBasis_zero_shiftedChebyshevSixLast_ne_zero`: membership in
    $(0, 1)$, shifted degree-6 Chebyshev root verification, and counterexample instantiations on
    the first and sixth 6-point shifted Chebyshev collocation nodes.
  - `PDE.SepticHermiteCollocation.repaired_boundary_elimination_at_endpoints`: sharp repaired
    endpoint elimination forcing $c_0 = 0$ from $\sum_m c_m H_m(0) = 0$ and $d_6 = 0$ from
    $\sum_m d_m H_m(1) = 0$.
- **Discrepancy 3 (Eq. (4) summation limit $N + 4$ vs. 8-term element expansion)**:
  - `PDE.SepticHermiteCollocation.paperEqFourPartialSum`,
    `PDE.SepticHermiteCollocation.paperEqFourPartialSum_def`,
    `PDE.SepticHermiteCollocation.septicLocalExpansion`,
    `PDE.SepticHermiteCollocation.septicLocalExpansion_def`,
    `PDE.SepticHermiteCollocation.septicLocalExpansion_apply`: printed $(N + 4)$-term sum and
    8-term local septic Hermite expansion.
  - `PDE.SepticHermiteCollocation.paperEqFourPartialSum_one_ne_localExpansion`: concrete $N = 1$,
    $h = 1$, $\xi = 1$ counterexample where Eq. (4) evaluates to $0$ while the 8-term expansion
    evaluates to $1$.
  - `PDE.SepticHermiteCollocation.repaired_eq_four_local_sum`: sharp repaired identity showing that
    truncating at upper limit $8$ (equivalently whenever $N \ge 4$ with vanishing coefficients for
    $j \ge 8$) recovers `septicLocalExpansion`.

## Source correspondence

All references are to compiled `main.tex` (`arXiv:2312.05042v1`):
- Section 3 (`lines 300–301`, closed-form second derivative $B_2(\xi)$):
  `PDE.SepticHermiteCollocation.paperB2`,
  `PDE.SepticHermiteCollocation.paperB2_eval_sub_secondDeriv`,
  `PDE.SepticHermiteCollocation.paperB2_ne_secondDeriv`,
  `PDE.SepticHermiteCollocation.paperB2_eval_one_ne`,
  `PDE.SepticHermiteCollocation.repairedB2_eq_secondDeriv`.
- Section 4 (`lines 417–426`, homogeneous Dirichlet boundary coefficient elimination via
  and ):
  `PDE.SepticHermiteCollocation.septicBasis_six_eval_pos_of_mem_Ioo`,
  `PDE.SepticHermiteCollocation.septicBasis_zero_eval_pos_of_mem_Ioo`,
  `PDE.SepticHermiteCollocation.septicBasis_six_gaussLegendre_first_ne_zero`,
  `PDE.SepticHermiteCollocation.septicBasis_zero_gaussLegendre_last_ne_zero`,
  `PDE.SepticHermiteCollocation.septicBasis_six_shiftedChebyshevSixFirst_ne_zero`,
  `PDE.SepticHermiteCollocation.septicBasis_zero_shiftedChebyshevSixLast_ne_zero`,
  `PDE.SepticHermiteCollocation.repaired_boundary_elimination_at_endpoints`.
- Section 3 ( vs. , `lines 245–248` and `lines 317–333`, local element
  basis summation):
  `PDE.SepticHermiteCollocation.paperEqFourPartialSum`,
  `PDE.SepticHermiteCollocation.septicLocalExpansion`,
  `PDE.SepticHermiteCollocation.paperEqFourPartialSum_one_ne_localExpansion`,
  `PDE.SepticHermiteCollocation.repaired_eq_four_local_sum`.

## Formalization Notes

This module formalizes the counterexamples and repaired statements for the three discrepancies in
`arXiv:2312.05042v1` summarized above and documented in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace PDE.SepticHermiteCollocation

open PaperLib.NumericalAnalysis.HermiteCollocation Polynomial
open scoped Polynomial

/-! ### 1. Sign Discrepancy in $B_2(\xi)$ (Section 3, lines 300–301) -/

section SecondDerivSign

/-- The polynomial $B_2(\xi) = h(-240\xi^2 + 900\xi^3 + 1080\xi^4 + 420\xi^5)$ as printed in
Section 3 (lines 300–301) of `arXiv:2312.05042v1`, with $+1080\xi^4$ in place of $-1080\xi^4$. -/
def paperB2 (h : ℝ) : ℝ[X] :=
  Polynomial.C h *
    (-240 * Polynomial.X ^ 2 + 900 * Polynomial.X ^ 3 +
      1080 * Polynomial.X ^ 4 + 420 * Polynomial.X ^ 5)

/-- Definitional expansion of `paperB2`. -/
theorem paperB2_def (h : ℝ) :
    paperB2 h =
      Polynomial.C h *
        (-240 * Polynomial.X ^ 2 + 900 * Polynomial.X ^ 3 +
          1080 * Polynomial.X ^ 4 + 420 * Polynomial.X ^ 5) := rfl

@[simp, grind =]
theorem paperB2_eval (h ξ : ℝ) :
    (paperB2 h).eval ξ =
      h * (-240 * ξ ^ 2 + 900 * ξ ^ 3 + 1080 * ξ ^ 4 + 420 * ξ ^ 5) := by
  simp [paperB2_def]

/-- Pointwise discrepancy between the printed polynomial `paperB2 h` and the exact second derivative
`(septicBasis h 1).derivative.derivative`: their difference equals `2160 * h * ξ ^ 4`. -/
theorem paperB2_eval_sub_secondDeriv (h ξ : ℝ) :
    (paperB2 h).eval ξ - (septicBasis h 1).derivative.derivative.eval ξ =
      2160 * h * ξ ^ 4 := by
  rw [paperB2_eval, derivative_septicBasis, derivative_septicBasisDeriv,
    septicBasisSecondDeriv_def, septicScalePow_one, pow_one, septicRefBasisSecondDeriv_def]
  simp only [eval_mul, eval_C, eval_add, eval_sub, eval_neg, eval_pow, eval_X, eval_ofNat]
  ring

/-- For every nonzero mesh step `h ≠ 0`, the printed polynomial `paperB2 h` is distinct from the
second derivative `(septicBasis h 1).derivative.derivative` of $H_2$. -/
theorem paperB2_ne_secondDeriv {h : ℝ} (hh : h ≠ 0) :
    paperB2 h ≠ (septicBasis h 1).derivative.derivative := by
  intro heq
  have hdiff := paperB2_eval_sub_secondDeriv h 1
  rw [heq, sub_self] at hdiff
  exact mul_ne_zero (mul_ne_zero (by norm_num) hh) (by norm_num) hdiff.symm

/-- Concrete counterexample at unit step size `h = 1` and right endpoint `ξ = 1`: the printed
`paperB2 1` evaluates to `2160`, whereas `(septicBasis 1 1).derivative.derivative` vanishes at `1`
by the Hermite Kronecker-delta condition. -/
theorem paperB2_eval_one_ne :
    (paperB2 1).eval 1 = 2160 ∧ (septicBasis 1 1).derivative.derivative.eval 1 = 0 := by
  constructor
  · rw [paperB2_eval]
    norm_num
  · simp

/-- Sharp repaired second-derivative identity for $H_2$: the corrected polynomial
`septicBasisSecondDeriv h 1` (with coefficient `-1080 * X ^ 4`) equals the formal second derivative
`(septicBasis h 1).derivative.derivative`. -/
theorem repairedB2_eq_secondDeriv (h : ℝ) :
    septicBasisSecondDeriv h 1 = (septicBasis h 1).derivative.derivative := by
  rw [derivative_septicBasis, derivative_septicBasisDeriv]

end SecondDerivSign

/-! ### 2. Dirichlet Boundary Elimination at Interior Nodes vs. Endpoints (Section 4) -/

section BoundaryElimination

/-- Universal interior positivity of $H_7(\xi) = (\text{septicBasis } h\ 6)(\xi)$: for every step
size `h : ℝ` and every interior point `ξ ∈ Set.Ioo 0 1`, `(septicBasis h 6).eval ξ > 0`. -/
theorem septicBasis_six_eval_pos_of_mem_Ioo (h : ℝ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (septicBasis h 6).eval ξ := by
  rw [septicBasis_def, septicScalePow_six, pow_zero, map_one, one_mul]
  exact septicRefBasis_six_pos_of_mem_Ioo hξ

/-- Universal interior nonvanishing of $H_7(\xi)$ on `(0, 1)`, refuting the claim $H_{71} = 0$ at
any interior collocation point $\xi_1 \in (0, 1)$. -/
theorem septicBasis_six_eval_ne_zero_of_mem_Ioo (h : ℝ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    (septicBasis h 6).eval ξ ≠ 0 :=
  (septicBasis_six_eval_pos_of_mem_Ioo h hξ).ne'

/-- Universal interior positivity of $H_1(\xi) = (\text{septicBasis } h\ 0)(\xi)$: for every step
size `h : ℝ` and every interior point `ξ ∈ Set.Ioo 0 1`, `(septicBasis h 0).eval ξ > 0`. -/
theorem septicBasis_zero_eval_pos_of_mem_Ioo (h : ℝ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (septicBasis h 0).eval ξ := by
  rw [septicBasis_def, septicScalePow_zero, pow_zero, map_one, one_mul]
  exact septicRefBasis_zero_pos_of_mem_Ioo hξ

/-- Universal interior nonvanishing of $H_1(\xi)$ on `(0, 1)`, refuting the claim $H_{16} = 0$ at
any interior collocation point $\xi_6 \in (0, 1)$. -/
theorem septicBasis_zero_eval_ne_zero_of_mem_Ioo (h : ℝ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    (septicBasis h 0).eval ξ ≠ 0 :=
  (septicBasis_zero_eval_pos_of_mem_Ioo h hξ).ne'

/-- At the first 6-point Gauss–Legendre collocation node `ξ₁ = gaussLegendreUnitNodes 5 0`
(Section 3, lines 253–260), $H_{71} = (\text{septicBasis } h\ 6)(\xi_1)$ is strictly positive and
hence nonzero for every `h : ℝ`. -/
theorem septicBasis_six_gaussLegendre_first_ne_zero (h : ℝ) :
    0 < (septicBasis h 6).eval (Quadrature.gaussLegendreUnitNodes 5 0) ∧
      (septicBasis h 6).eval (Quadrature.gaussLegendreUnitNodes 5 0) ≠ 0 := by
  have hpos :=
    septicBasis_six_eval_pos_of_mem_Ioo h (Quadrature.gaussLegendreUnitNodes_mem_Ioo 5 0)
  exact ⟨hpos, hpos.ne'⟩

/-- At the sixth 6-point Gauss–Legendre collocation node `ξ₆ = gaussLegendreUnitNodes 5 5`
(Section 3, lines 253–260), $H_{16} = (\text{septicBasis } h\ 0)(\xi_6)$ is strictly positive and
hence nonzero for every `h : ℝ`. -/
theorem septicBasis_zero_gaussLegendre_last_ne_zero (h : ℝ) :
    0 < (septicBasis h 0).eval (Quadrature.gaussLegendreUnitNodes 5 5) ∧
      (septicBasis h 0).eval (Quadrature.gaussLegendreUnitNodes 5 5) ≠ 0 := by
  have hpos :=
    septicBasis_zero_eval_pos_of_mem_Ioo h (Quadrature.gaussLegendreUnitNodes_mem_Ioo 5 5)
  exact ⟨hpos, hpos.ne'⟩

/-- First node $\xi_1 = (1 - \cos(\pi / 12)) / 2$ of the 6-point shifted Chebyshev collocation grid
on $[0, 1]$ used in SHCM-C. -/
def shiftedChebyshevSixFirst : ℝ :=
  (1 - Real.cos (Real.pi / 12)) / 2

/-- Definitional expansion of `shiftedChebyshevSixFirst`. -/
theorem shiftedChebyshevSixFirst_def :
    shiftedChebyshevSixFirst = (1 - Real.cos (Real.pi / 12)) / 2 := rfl

/-- Sixth node $\xi_6 = (1 - \cos(11\pi / 12)) / 2$ of the 6-point shifted Chebyshev collocation
grid on $[0, 1]$ used in SHCM-C. -/
def shiftedChebyshevSixLast : ℝ :=
  (1 - Real.cos (11 * Real.pi / 12)) / 2

/-- Definitional expansion of `shiftedChebyshevSixLast`. -/
theorem shiftedChebyshevSixLast_def :
    shiftedChebyshevSixLast = (1 - Real.cos (11 * Real.pi / 12)) / 2 := rfl

/-- The first 6-point shifted Chebyshev node `(1 - cos(π / 12)) / 2` lies strictly inside `(0, 1)`.
-/
theorem shiftedChebyshevSixFirst_mem_Ioo :
    shiftedChebyshevSixFirst ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [shiftedChebyshevSixFirst_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_lt_one : Real.cos (Real.pi / 12) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by positivity)
  have hneg_one_lt_cos : -1 < Real.cos (Real.pi / 12) := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- The sixth 6-point shifted Chebyshev node `(1 - cos(11π / 12)) / 2` lies strictly inside
`(0, 1)`. -/
theorem shiftedChebyshevSixLast_mem_Ioo :
    shiftedChebyshevSixLast ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [shiftedChebyshevSixLast_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_lt_one : Real.cos (11 * Real.pi / 12) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by positivity)
  have hneg_one_lt_cos : -1 < Real.cos (11 * Real.pi / 12) := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- `shiftedChebyshevSixFirst` is a root of the shifted degree-6 Chebyshev polynomial
`T_6(2ξ - 1)`. -/
theorem eval_chebyshev_T_six_shiftedChebyshevSixFirst :
    (Polynomial.Chebyshev.T ℝ 6).eval (2 * shiftedChebyshevSixFirst - 1) = 0 := by
  have harg : 2 * shiftedChebyshevSixFirst - 1 = Real.cos (11 * Real.pi / 12) := by
    rw [shiftedChebyshevSixFirst_def]
    have hsub : 11 * Real.pi / 12 = Real.pi - Real.pi / 12 := by ring
    rw [hsub, Real.cos_pi_sub]
    ring
  rw [harg, Polynomial.Chebyshev.T_real_cos]
  have hmul : (6 : ℝ) * (11 * Real.pi / 12) = 5 * Real.pi + Real.pi / 2 := by ring
  rw [show ((6 : ℤ) : ℝ) = 6 by norm_num, hmul, Real.cos_add_pi_div_two,
    show (5 : ℝ) * Real.pi = ((5 : ℤ) : ℝ) * Real.pi by norm_num, Real.sin_int_mul_pi, neg_zero]

/-- `shiftedChebyshevSixLast` is a root of the shifted degree-6 Chebyshev polynomial
`T_6(2ξ - 1)`. -/
theorem eval_chebyshev_T_six_shiftedChebyshevSixLast :
    (Polynomial.Chebyshev.T ℝ 6).eval (2 * shiftedChebyshevSixLast - 1) = 0 := by
  have harg : 2 * shiftedChebyshevSixLast - 1 = Real.cos (Real.pi / 12) := by
    rw [shiftedChebyshevSixLast_def]
    have hsub : 11 * Real.pi / 12 = Real.pi - Real.pi / 12 := by ring
    rw [hsub, Real.cos_pi_sub]
    ring
  rw [harg, Polynomial.Chebyshev.T_real_cos]
  have hmul : ((6 : ℤ) : ℝ) * (Real.pi / 12) = Real.pi / 2 := by
    norm_num
    ring
  rw [hmul, Real.cos_pi_div_two]

/-- At the first 6-point shifted Chebyshev collocation node `(1 - cos(π / 12)) / 2`,
$H_{71} = (\text{septicBasis } h\ 6)(\xi_1)$ is strictly positive and hence nonzero for every
`h : ℝ`. -/
theorem septicBasis_six_shiftedChebyshevSixFirst_ne_zero (h : ℝ) :
    0 < (septicBasis h 6).eval shiftedChebyshevSixFirst ∧
      (septicBasis h 6).eval shiftedChebyshevSixFirst ≠ 0 := by
  have hpos := septicBasis_six_eval_pos_of_mem_Ioo h shiftedChebyshevSixFirst_mem_Ioo
  exact ⟨hpos, hpos.ne'⟩

/-- At the sixth 6-point shifted Chebyshev collocation node `(1 - cos(11π / 12)) / 2`,
$H_{16} = (\text{septicBasis } h\ 0)(\xi_6)$ is strictly positive and hence nonzero for every
`h : ℝ`. -/
theorem septicBasis_zero_shiftedChebyshevSixLast_ne_zero (h : ℝ) :
    0 < (septicBasis h 0).eval shiftedChebyshevSixLast ∧
      (septicBasis h 0).eval shiftedChebyshevSixLast ≠ 0 := by
  have hpos := septicBasis_zero_eval_pos_of_mem_Ioo h shiftedChebyshevSixLast_mem_Ioo
  exact ⟨hpos, hpos.ne'⟩

/-- Sharp repaired Dirichlet boundary-coefficient elimination at the actual element endpoints
`ξ = 0` (left boundary $x_l = x_0$) and `ξ = 1` (right boundary $x_r = x_N$): because
$H_m(0) = \delta_{m, 0}$ and $H_m(1) = \delta_{m, 6}$, the homogeneous boundary conditions
$\sum_m c_m H_m(0) = 0$ and $\sum_m d_m H_m(1) = 0$ force $c_0 = 0$ (i.e. $a_1^n = 0$) and
$d_6 = 0$ (i.e. $a_{6N+1}^n = 0$). -/
theorem repaired_boundary_elimination_at_endpoints (h : ℝ) (c d : Fin 8 → ℝ)
    (hleft : ∑ m : Fin 8, c m * (septicBasis h m).eval 0 = 0)
    (hright : ∑ m : Fin 8, d m * (septicBasis h m).eval 1 = 0) :
    c 0 = 0 ∧ d 6 = 0 := by
  constructor
  · simpa using hleft
  · simpa using hright

end BoundaryElimination

/-! ### 3. Local Summation Upper Limit $N + 4$ in Eq. (4) vs. 8-Term Expansion in Eq. (5) -/

section LocalSummationLimit

/-- The $(N + 4)$-term local sum written in Eq. (4) (, lines 245–248) of
`arXiv:2312.05042v1` (re-indexed to 0-based `j ∈ Finset.range (N + 4)` matching `Fin 8`). -/
def paperEqFourPartialSum (N : ℕ) (h : ℝ) (c : ℕ → ℝ) (ξ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 4), c j * (if hj : j < 8 then (septicBasis h ⟨j, hj⟩).eval ξ else 0)

/-- Definitional expansion of `paperEqFourPartialSum`. -/
theorem paperEqFourPartialSum_def (N : ℕ) (h : ℝ) (c : ℕ → ℝ) (ξ : ℝ) :
    paperEqFourPartialSum N h c ξ =
      ∑ j ∈ Finset.range (N + 4),
        c j * (if hj : j < 8 then (septicBasis h ⟨j, hj⟩).eval ξ else 0) := rfl

/-- The exact 8-term local septic Hermite element expansion $\sum_{m=0}^7 c_m H_{m+1}(\xi)$
used in Eq. (5) (, lines 317–333) of `arXiv:2312.05042v1`. -/
def septicLocalExpansion (h : ℝ) (c : Fin 8 → ℝ) (ξ : ℝ) : ℝ :=
  ∑ m : Fin 8, c m * (septicBasis h m).eval ξ

/-- Definitional expansion of `septicLocalExpansion`. -/
theorem septicLocalExpansion_def (h : ℝ) (c : Fin 8 → ℝ) :
    septicLocalExpansion h c = fun ξ ↦ ∑ m : Fin 8, c m * (septicBasis h m).eval ξ := rfl

@[simp, grind =]
theorem septicLocalExpansion_apply (h : ℝ) (c : Fin 8 → ℝ) (ξ : ℝ) :
    septicLocalExpansion h c ξ = ∑ m : Fin 8, c m * (septicBasis h m).eval ξ := rfl

/-- Concrete counterexample for a single element (`N = 1`, step size `h = 1`, right endpoint
`ξ = 1`, and coefficient sequence `c` selecting $H_7$, i.e. index `6`): the printed $(N + 4)$-term
sum in Eq. (4) sums only indices `0..4` and evaluates to `0`, whereas the 8-term septic Hermite
expansion of Eq. (5) evaluates to `1`. -/
theorem paperEqFourPartialSum_one_ne_localExpansion :
    let c : ℕ → ℝ := fun j ↦ if j = 6 then 1 else 0
    paperEqFourPartialSum 1 1 c 1 = 0 ∧
      septicLocalExpansion 1 (fun m : Fin 8 ↦ c m.1) 1 = 1 ∧
      paperEqFourPartialSum 1 1 c 1 ≠ septicLocalExpansion 1 (fun m : Fin 8 ↦ c m.1) 1 := by
  dsimp only
  have hpartial :
      paperEqFourPartialSum 1 1 (fun j ↦ if j = 6 then 1 else 0) 1 = 0 := by
    rw [paperEqFourPartialSum_def]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj5 : j < 5 := Finset.mem_range.mp hj
    have hj6 : j ≠ 6 := by omega
    simp [hj6]
  have hfull :
      septicLocalExpansion 1 (fun m : Fin 8 ↦ if m.1 = 6 then (1 : ℝ) else 0) 1 = 1 := by
    rw [septicLocalExpansion_apply, Finset.sum_eq_single 6]
    · simp
    · intro m _ hm
      have hm6 : m.1 ≠ 6 := fun hval ↦ hm (Fin.ext hval)
      simp [hm6]
    · simp
  exact ⟨hpartial, hfull, by rw [hpartial, hfull]; exact zero_ne_one⟩

/-- Sharp repaired local element sum identity: replacing the upper summation limit $N + 4$ in
Eq. (4) by the fixed septic basis count $8$ recovers the exact 8-term local septic Hermite
expansion `septicLocalExpansion` for all `h`, `c`, and `ξ` (and hence `paperEqFourPartialSum N`
coincides with `septicLocalExpansion` whenever `4 ≤ N`). -/
theorem repaired_eq_four_local_sum {N : ℕ} (hN : 4 ≤ N) (h : ℝ) (c : ℕ → ℝ) (ξ : ℝ) :
    (∑ j ∈ Finset.range 8, c j * (if hj : j < 8 then (septicBasis h ⟨j, hj⟩).eval ξ else 0)) =
      septicLocalExpansion h (fun m : Fin 8 ↦ c m.1) ξ ∧
      paperEqFourPartialSum N h c ξ = septicLocalExpansion h (fun m : Fin 8 ↦ c m.1) ξ := by
  have h8 :
      (∑ j ∈ Finset.range 8, c j * (if hj : j < 8 then (septicBasis h ⟨j, hj⟩).eval ξ else 0)) =
        septicLocalExpansion h (fun m : Fin 8 ↦ c m.1) ξ := by
    rw [septicLocalExpansion_apply, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [m.isLt]
  refine ⟨h8, ?_⟩
  rw [paperEqFourPartialSum_def, ← h8]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj8 ↦ ?_
  have hnot : ¬ j < 8 := fun hlt ↦ hj8 (Finset.mem_range.mpr hlt)
  simp [hnot]

end LocalSummationLimit

end PDE.SepticHermiteCollocation
