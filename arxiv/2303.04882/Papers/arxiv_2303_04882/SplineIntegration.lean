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

public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Basic
public import Papers.arxiv_2303_04882.Applications

import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Clamped
import PaperLib.NumericalAnalysis.Approximation.CubicSpline.ErrorBound
import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Hermite
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2303_04882.ExampleBounds

/-!
# Clamped Cubic Spline Error Bounds and Numerical Integration (`arXiv:2303.04882`)

This module formalizes the clamped cubic spline error bounds of Section 5.1 ("The error
polynomial") and the quadrature accuracy and polynomial antiderivative results of Section 5.2
("Numerical integration") of J. S. C. Prentice, `arXiv:2303.04882v1` (2023-03-08), for
$f(x) = e^x \sin x$ interpolated at $\{0, \frac{3\pi}{2}\}$.

## Mathematical overview

1. **Clamped cubic spline augmentation and Hall--Meyer $O(h^4)$ bounds (Section 5.1)**:
   For `NumericalAnalysis.clampedCubicSplineFn`, $E(x)$ and $H_3(x) + E(x)$ have degree at most $7$
   on every panel, preserve all four Hermite conditions at $0$ and $3\pi/2$, and satisfy both the
   sharp $\frac{5}{384} \cdot \frac{1}{70} M_8 h^4$ bound and Prentice's
   $\frac{5 M_8}{384} h^4 < 1.15 \times 10^{-16}$ bound on a uniform grid with $N = 100000$.
2. **Numerical integration (Section 5.2)**:
   $|\int_0^{x_1} f - \int_0^{x_1} (H_3 + E)| \le \frac{x_1^5}{720}\,\varepsilon$ (`< 1e-16` for
   the $N = 100000$ clamped cubic spline, strictly improving on $(0.72, 0.73)$ for $H_3$),
   alongside exact global and panelwise polynomial antiderivative formulas.

## Main declarations

* Clamped cubic spline augmentation and Hall--Meyer $O(h^4)$ bounds:
  `Papers.arxiv_2303_04882.exists_poly_natDegree_le_seven_exampleErrorTerm_spline`,
  `Papers.arxiv_2303_04882.exists_poly_natDegree_le_seven_exampleH3_add_errorTerm_spline`,
  `Papers.arxiv_2303_04882.exampleH3_add_splineErrorTerm_zero`,
  `Papers.arxiv_2303_04882.exampleH3_add_splineErrorTerm_right`,
  `Papers.arxiv_2303_04882.deriv_exampleH3_add_splineErrorTerm_zero`,
  `Papers.arxiv_2303_04882.deriv_exampleH3_add_splineErrorTerm_right`,
  `Papers.arxiv_2303_04882.abs_exampleRolleFourthDeriv_sub_clampedCubicSplineFn_le`,
  `Papers.arxiv_2303_04882.abs_exampleRolleFourthDeriv_sub_clampedCubicSplineFn_le_prentice`,
  `Papers.arxiv_2303_04882.abs_exampleF_sub_exampleH3_add_splineErrorTerm_le`,
  `Papers.arxiv_2303_04882.abs_exampleF_sub_exampleH3_add_splineErrorTerm_le_prentice`,
  `Papers.arxiv_2303_04882.uniformExampleGrid`,
  `Papers.arxiv_2303_04882.strictMono_uniformExampleGrid`,
  `Papers.arxiv_2303_04882.uniformExampleGrid_zero`,
  `Papers.arxiv_2303_04882.uniformExampleGrid_last`,
  `Papers.arxiv_2303_04882.uniformExampleGrid_step`,
  `Papers.arxiv_2303_04882.abs_exampleRolleFourthDeriv_sub_uniformSpline_lt`, and
  `Papers.arxiv_2303_04882.abs_exampleF_sub_exampleH3_add_uniformSplineErrorTerm_lt`.
* Section 5.2 numerical integration bounds and exact polynomial antiderivatives:
  `Papers.arxiv_2303_04882.integral_exampleF_sub_exampleH3_add_errorTerm_le`,
  `integral_exampleF_sub_exampleH3_add_errorTerm_le_of_isHermiteRolleResidual`
  (in `Papers.arxiv_2303_04882`),
  `Papers.arxiv_2303_04882.abs_integral_exampleF_sub_splineAugmented_le`,
  `Papers.arxiv_2303_04882.abs_integral_exampleF_sub_splineAugmented_lt_of_mesh_le`,
  `Papers.arxiv_2303_04882.abs_integral_exampleF_sub_uniformSplineAugmented_lt`,
  `Papers.arxiv_2303_04882.polyAntideriv`,
  `Papers.arxiv_2303_04882.derivative_polyAntideriv`,
  `Papers.arxiv_2303_04882.eval_zero_polyAntideriv`,
  `Papers.arxiv_2303_04882.integral_eval_eq_polyAntideriv`,
  `Papers.arxiv_2303_04882.integral_exampleH3Poly_add_exampleErrorPoly_eq`, and
  `Papers.arxiv_2303_04882.integral_exampleH3_add_splineErrorTerm_eq_sum_panels`.

## Source correspondence

* `arXiv:2303.04882v1` (2023-03-08), `Hermite_Rolle_Function_arXiv.tex`, lines 302--368:
  Section 5.1 (clamped cubic spline error bound) and Section 5.2 (numerical integration).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_04882

open Filter Function MeasureTheory Polynomial Set
open scoped Nat Polynomial Topology

/-! ### 1. Clamped Cubic Spline $H_\xi$, Piecewise Degree-7, and Hall--Meyer $O(h^4)$ Bounds -/

section ClampedCubicSplineBounds

/-- **Piecewise degree-7 theorem:** on each subinterval `[grid i.castSucc, grid i.succ]`,
`exampleErrorTerm (clampedCubicSplineFn grid u)` agrees with a polynomial of degree $\le 7$. -/
theorem exists_poly_natDegree_le_seven_exampleErrorTerm_spline {N : ℕ} (hN : 1 ≤ N)
    {grid : Fin (N + 1) → ℝ} (hgrid : StrictMono grid) (u : ℝ → ℝ) (i : Fin N) :
    ∃ P : ℝ[X], P.natDegree ≤ 7 ∧
      ∀ t ∈ Set.Icc (grid i.castSucc) (grid i.succ),
        exampleErrorTerm (NumericalAnalysis.clampedCubicSplineFn grid u) t = P.eval t := by
  have hs := NumericalAnalysis.isClampedCubicSplineOn_clampedCubicSpline hN hgrid
    (u ∘ grid) (deriv u (grid 0)) (deriv u (grid (Fin.last N)))
  rw [NumericalAnalysis.isClampedCubicSplineOn_def] at hs
  obtain ⟨p, hp_deg, hp_eq⟩ := hs.2.1 i
  refine ⟨exampleErrorPoly p, (natDegree_exampleErrorPoly_le p).trans (by omega), fun t ht ↦ ?_⟩
  rw [eval_exampleErrorPoly, exampleErrorTerm_apply, exampleErrorTerm_apply,
    NumericalAnalysis.clampedCubicSplineFn_def, hp_eq t ht]

/-- **Piecewise degree-7 theorem for $H_3 + E$:** on each panel `[grid i.castSucc, grid i.succ]`,
`exampleH3 + exampleErrorTerm (clampedCubicSplineFn grid u)` agrees with a polynomial of degree
$\le 7$. -/
theorem exists_poly_natDegree_le_seven_exampleH3_add_errorTerm_spline {N : ℕ} (hN : 1 ≤ N)
    {grid : Fin (N + 1) → ℝ} (hgrid : StrictMono grid) (u : ℝ → ℝ) (i : Fin N) :
    ∃ Q : ℝ[X], Q.natDegree ≤ 7 ∧
      ∀ t ∈ Set.Icc (grid i.castSucc) (grid i.succ),
        exampleH3 t + exampleErrorTerm (NumericalAnalysis.clampedCubicSplineFn grid u) t =
          Q.eval t := by
  obtain ⟨P, hP_deg, hP_eq⟩ :=
    exists_poly_natDegree_le_seven_exampleErrorTerm_spline hN hgrid u i
  refine ⟨exampleH3Poly + P,
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (natDegree_exampleH3Poly_le.trans (by omega)) hP_deg),
    fun t ht ↦ ?_⟩
  rw [Polynomial.eval_add, exampleH3Poly_eval, hP_eq t ht]

private lemma differentiable_clampedCubicSplineFn {N : ℕ} (hN : 1 ≤ N)
    {grid : Fin (N + 1) → ℝ} (hgrid : StrictMono grid) (u : ℝ → ℝ) :
    Differentiable ℝ (NumericalAnalysis.clampedCubicSplineFn grid u) := by
  rw [NumericalAnalysis.clampedCubicSplineFn_def]
  exact (NumericalAnalysis.contDiff_two_clampedCubicSpline hN hgrid
    (u ∘ grid) (deriv u (grid 0)) (deriv u (grid (Fin.last N)))).differentiable (by norm_num)

/-- Left value Hermite preservation for clamped cubic spline augmentation. -/
theorem exampleH3_add_splineErrorTerm_zero {N : ℕ} (grid : Fin (N + 1) → ℝ) (u : ℝ → ℝ) :
    exampleH3 0 + exampleErrorTerm (NumericalAnalysis.clampedCubicSplineFn grid u) 0 =
      exampleF 0 :=
  exampleH3_add_errorTerm_zero _

/-- Right value Hermite preservation for clamped cubic spline augmentation. -/
theorem exampleH3_add_splineErrorTerm_right {N : ℕ} (grid : Fin (N + 1) → ℝ) (u : ℝ → ℝ) :
    exampleH3 exampleX1 +
        exampleErrorTerm (NumericalAnalysis.clampedCubicSplineFn grid u) exampleX1 =
      exampleF exampleX1 :=
  exampleH3_add_errorTerm_right _

/-- Left derivative Hermite preservation for clamped cubic spline augmentation. -/
theorem deriv_exampleH3_add_splineErrorTerm_zero {N : ℕ} (hN : 1 ≤ N)
    {grid : Fin (N + 1) → ℝ} (hgrid : StrictMono grid) (u : ℝ → ℝ) :
    deriv (fun t ↦ exampleH3 t +
      exampleErrorTerm (NumericalAnalysis.clampedCubicSplineFn grid u) t) 0 =
        deriv exampleF 0 :=
  deriv_exampleH3_add_errorTerm_zero (differentiable_clampedCubicSplineFn hN hgrid u 0)

/-- Right derivative Hermite preservation for clamped cubic spline augmentation. -/
theorem deriv_exampleH3_add_splineErrorTerm_right {N : ℕ} (hN : 1 ≤ N)
    {grid : Fin (N + 1) → ℝ} (hgrid : StrictMono grid) (u : ℝ → ℝ) :
    deriv (fun t ↦ exampleH3 t +
      exampleErrorTerm (NumericalAnalysis.clampedCubicSplineFn grid u) t) exampleX1 =
        deriv exampleF exampleX1 :=
  deriv_exampleH3_add_errorTerm_right (differentiable_clampedCubicSplineFn hN hgrid u exampleX1)

/-- **Sharp Hall--Meyer + Hermite--Genocchi $O(h^4)$ error bound** for `clampedCubicSplineFn`
applied to `exampleRolleFourthDeriv`. -/
theorem abs_exampleRolleFourthDeriv_sub_clampedCubicSplineFn_le {N : ℕ} (hN : 1 ≤ N)
    {grid : Fin (N + 1) → ℝ} (hgrid : StrictMono grid) (h0 : grid 0 = 0)
    (hlast : grid (Fin.last N) = exampleX1) {h : ℝ}
    (hh : ∀ i : Fin N, grid i.succ - grid i.castSucc ≤ h)
    {t : ℝ} (ht : t ∈ Set.Icc 0 exampleX1) :
    |exampleRolleFourthDeriv t -
        NumericalAnalysis.clampedCubicSplineFn grid exampleRolleFourthDeriv t| ≤
      (5 / 384 : ℝ) * ((1 / 70 : ℝ) * (16 * Real.exp exampleX1)) * h ^ 4 := by
  have ht_grid : t ∈ Set.Icc (grid 0) (grid (Fin.last N)) := by rwa [h0, hlast]
  have hM₄ : ∀ z ∈ Set.Icc (grid 0) (grid (Fin.last N)),
      |iteratedDeriv 4 exampleRolleFourthDeriv z| ≤
        (1 / 70 : ℝ) * (16 * Real.exp exampleX1) := fun z hz ↦ by
    rw [h0, hlast] at hz
    exact abs_iteratedDeriv_four_exampleRolleFourthDeriv_le hz
  exact NumericalAnalysis.abs_sub_clampedCubicSplineFn_le_of_contDiff hN hgrid
    (contDiff_exampleRolleFourthDeriv.of_le (by norm_num)) hM₄ hh ht_grid

/-- Consequence matching Prentice's Section 5.1 bound
$\frac{5\,(16 e^{3\pi/2})}{384}\,h^4$. -/
theorem abs_exampleRolleFourthDeriv_sub_clampedCubicSplineFn_le_prentice {N : ℕ} (hN : 1 ≤ N)
    {grid : Fin (N + 1) → ℝ} (hgrid : StrictMono grid) (h0 : grid 0 = 0)
    (hlast : grid (Fin.last N) = exampleX1) {h : ℝ}
    (hh : ∀ i : Fin N, grid i.succ - grid i.castSucc ≤ h)
    {t : ℝ} (ht : t ∈ Set.Icc 0 exampleX1) :
    |exampleRolleFourthDeriv t -
        NumericalAnalysis.clampedCubicSplineFn grid exampleRolleFourthDeriv t| ≤
      5 * (16 * Real.exp exampleX1) / 384 * h ^ 4 := by
  have hsharp := abs_exampleRolleFourthDeriv_sub_clampedCubicSplineFn_le hN hgrid h0 hlast hh ht
  have hh_pos : 0 < h :=
    (sub_pos.mpr (hgrid (⟨0, hN⟩ : Fin N).castSucc_lt_succ)).trans_le (hh ⟨0, hN⟩)
  have hh4 : 0 ≤ h ^ 4 := pow_nonneg hh_pos.le 4
  nlinarith [Real.exp_pos exampleX1]

/-- **Sharp Hall--Meyer + Hermite--Genocchi $O(h^4)$ error bound** for the spline-augmented
approximation $H_3 + E$. -/
theorem abs_exampleF_sub_exampleH3_add_splineErrorTerm_le {N : ℕ} (hN : 1 ≤ N)
    {grid : Fin (N + 1) → ℝ} (hgrid : StrictMono grid) (h0 : grid 0 = 0)
    (hlast : grid (Fin.last N) = exampleX1) {h : ℝ}
    (hh : ∀ i : Fin N, grid i.succ - grid i.castSucc ≤ h)
    {t : ℝ} (ht : t ∈ Set.Icc 0 exampleX1) :
    |exampleF t - (exampleH3 t +
        exampleErrorTerm
          (NumericalAnalysis.clampedCubicSplineFn grid exampleRolleFourthDeriv) t)| ≤
      (exampleX1 ^ 4 / 384) * (5 / 384) * ((1 / 70 : ℝ) * (16 * Real.exp exampleX1)) *
        h ^ 4 := by
  have h1 := abs_exampleF_sub_exampleH3_add_errorTerm_le
    (Hξ := NumericalAnalysis.clampedCubicSplineFn grid exampleRolleFourthDeriv) ht
  have h2 := abs_exampleRolleFourthDeriv_sub_clampedCubicSplineFn_le hN hgrid h0 hlast hh ht
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)

private lemma exampleX1_pow_four_div_lt_one :
    (exampleX1 ^ 4 / 384) * (1 / 70 : ℝ) ≤ 1 := by
  have hp4 : exampleX1 ^ 4 ≤ (4.72 : ℝ) ^ 4 :=
    pow_le_pow_left₀ exampleX1_pos.le (exampleX1_lt.le.trans (by norm_num)) 4
  linarith [show ((4.72 : ℝ) ^ 4 / 384) * (1 / 70 : ℝ) ≤ 1 by norm_num]

/-- Pointwise bound showing $|f(t) - (H_3(t) + E(t))| \le \frac{5\,(16 e^{3\pi/2})}{384}\,h^4$. -/
theorem abs_exampleF_sub_exampleH3_add_splineErrorTerm_le_prentice {N : ℕ} (hN : 1 ≤ N)
    {grid : Fin (N + 1) → ℝ} (hgrid : StrictMono grid) (h0 : grid 0 = 0)
    (hlast : grid (Fin.last N) = exampleX1) {h : ℝ}
    (hh : ∀ i : Fin N, grid i.succ - grid i.castSucc ≤ h)
    {t : ℝ} (ht : t ∈ Set.Icc 0 exampleX1) :
    |exampleF t - (exampleH3 t +
        exampleErrorTerm
          (NumericalAnalysis.clampedCubicSplineFn grid exampleRolleFourthDeriv) t)| ≤
      5 * (16 * Real.exp exampleX1) / 384 * h ^ 4 := by
  have hsharp := abs_exampleF_sub_exampleH3_add_splineErrorTerm_le hN hgrid h0 hlast hh ht
  have hh_pos : 0 < h :=
    (sub_pos.mpr (hgrid (⟨0, hN⟩ : Fin N).castSucc_lt_succ)).trans_le (hh ⟨0, hN⟩)
  have hnonneg : 0 ≤ 5 * (16 * Real.exp exampleX1) / 384 * h ^ 4 := by positivity
  have h1 : |exampleF t - (exampleH3 t +
      exampleErrorTerm
        (NumericalAnalysis.clampedCubicSplineFn grid exampleRolleFourthDeriv) t)| ≤
      ((exampleX1 ^ 4 / 384) * (1 / 70 : ℝ)) *
        (5 * (16 * Real.exp exampleX1) / 384 * h ^ 4) := by linarith
  exact h1.trans ((mul_le_mul_of_nonneg_right exampleX1_pow_four_div_lt_one hnonneg).trans_eq
    (one_mul _))

/-- Canonical uniform grid $x_k = k \cdot \frac{3\pi/2}{N}$ on $[0, 3\pi/2]$. -/
noncomputable def uniformExampleGrid (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  (k : ℝ) * (exampleX1 / (N : ℝ))

theorem uniformExampleGrid_def (N : ℕ) :
    uniformExampleGrid N = fun k : Fin (N + 1) ↦ (k : ℝ) * (exampleX1 / (N : ℝ)) := by rfl

@[simp, grind =]
theorem uniformExampleGrid_apply (N : ℕ) (k : Fin (N + 1)) :
    uniformExampleGrid N k = (k : ℝ) * (exampleX1 / (N : ℝ)) := by rfl

/-- Strict monotonicity of `uniformExampleGrid N` for `1 ≤ N`. -/
theorem strictMono_uniformExampleGrid {N : ℕ} (hN : 1 ≤ N) :
    StrictMono (uniformExampleGrid N) := by
  have hstep : 0 < exampleX1 / (N : ℝ) :=
    div_pos exampleX1_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
  exact fun i j hij ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Fin.lt_def.mp hij)) hstep

/-- Left endpoint of `uniformExampleGrid N` is `0`. -/
theorem uniformExampleGrid_zero (N : ℕ) : uniformExampleGrid N 0 = 0 := by
  simp [uniformExampleGrid_apply]

/-- Right endpoint of `uniformExampleGrid N` is `exampleX1` for `1 ≤ N`. -/
theorem uniformExampleGrid_last {N : ℕ} (hN : 1 ≤ N) :
    uniformExampleGrid N (Fin.last N) = exampleX1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [uniformExampleGrid_apply, Fin.val_last, mul_div_cancel₀ _ hN_ne]

/-- Exact uniform step size `exampleX1 / N`. -/
theorem uniformExampleGrid_step (N : ℕ) (i : Fin N) :
    uniformExampleGrid N i.succ - uniformExampleGrid N i.castSucc = exampleX1 / (N : ℝ) := by
  rw [uniformExampleGrid_apply, uniformExampleGrid_apply, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one]; ring

/-- Uniform $N = 100000$ spline approximation bound $< 1.15 \times 10^{-16}$ for
`exampleRolleFourthDeriv`. -/
theorem abs_exampleRolleFourthDeriv_sub_uniformSpline_lt {t : ℝ}
    (ht : t ∈ Set.Icc 0 exampleX1) :
    |exampleRolleFourthDeriv t -
        NumericalAnalysis.clampedCubicSplineFn (uniformExampleGrid 100000)
          exampleRolleFourthDeriv t| < 1.15e-16 := by
  have hN : 1 ≤ (100000 : ℕ) := by decide
  exact (abs_exampleRolleFourthDeriv_sub_clampedCubicSplineFn_le_prentice hN
    (strictMono_uniformExampleGrid hN) (uniformExampleGrid_zero 100000)
    (uniformExampleGrid_last hN) (h := exampleX1 / 100000)
    (fun i ↦ by rw [uniformExampleGrid_step]; norm_num) ht).trans_lt
    spline_error_bound_mem_Ioo.2

/-- Uniform $N = 100000$ pointwise error bound $< 1.15 \times 10^{-16}$ for $H_3 + E$. -/
theorem abs_exampleF_sub_exampleH3_add_uniformSplineErrorTerm_lt {t : ℝ}
    (ht : t ∈ Set.Icc 0 exampleX1) :
    |exampleF t - (exampleH3 t +
        exampleErrorTerm
          (NumericalAnalysis.clampedCubicSplineFn (uniformExampleGrid 100000)
            exampleRolleFourthDeriv) t)| < 1.15e-16 := by
  have hN : 1 ≤ (100000 : ℕ) := by decide
  exact (abs_exampleF_sub_exampleH3_add_splineErrorTerm_le_prentice hN
    (strictMono_uniformExampleGrid hN) (uniformExampleGrid_zero 100000)
    (uniformExampleGrid_last hN) (h := exampleX1 / 100000)
    (fun i ↦ by rw [uniformExampleGrid_step]; norm_num) ht).trans_lt
    spline_error_bound_mem_Ioo.2

end ClampedCubicSplineBounds

/-! ### 2. Section 5.2 Numerical Integration -/

section NumericalIntegration

private lemma continuous_exampleH3 : Continuous exampleH3 := by rw [exampleH3_def]; fun_prop

private lemma continuous_examplePolyB : Continuous examplePolyB := by
  rw [examplePolyB_def]; fun_prop

private lemma integral_exampleF_sub_exampleH3_add_errorTerm_le_of_Ioo {Hξ : ℝ → ℝ} {ε : ℝ}
    (hHξ_cont : ContinuousOn Hξ (Set.Icc 0 exampleX1))
    (hHξ_err : ∀ t ∈ Set.Ioo 0 exampleX1, |exampleRolleFourthDeriv t - Hξ t| ≤ ε) :
    |(∫ x in (0 : ℝ)..exampleX1, exampleF x) -
        ∫ x in (0 : ℝ)..exampleX1, (exampleH3 x + exampleErrorTerm Hξ x)| ≤
      (exampleX1 ^ 5 / 720) * ε := by
  have hint_f : IntervalIntegrable exampleF volume 0 exampleX1 :=
    contDiff_exampleF.continuous.intervalIntegrable 0 exampleX1
  have hint_aug : IntervalIntegrable (fun x ↦ exampleH3 x + exampleErrorTerm Hξ x)
      volume 0 exampleX1 := by
    rw [exampleErrorTerm_def]
    exact (continuous_exampleH3.continuousOn.add
      ((hHξ_cont.div_const 24).mul continuous_examplePolyB.continuousOn)).intervalIntegrable_of_Icc
      exampleX1_pos.le
  rw [← intervalIntegral.integral_sub hint_f hint_aug,
    funext (exampleF_sub_exampleH3_add_errorTerm_eq Hξ)]
  have hint_abs : IntervalIntegrable
      (fun x ↦ |(exampleRolleFourthDeriv x - Hξ x) / 24 * examplePolyB x|)
      volume 0 exampleX1 :=
    ((((contDiff_exampleRolleFourthDeriv.continuous.continuousOn.sub hHξ_cont).div_const 24).mul
      continuous_examplePolyB.continuousOn).abs).intervalIntegrable_of_Icc exampleX1_pos.le
  have hint_maj : IntervalIntegrable (fun x ↦ (ε / 24) * examplePolyB x) volume 0 exampleX1 :=
    (continuous_const.mul continuous_examplePolyB).intervalIntegrable 0 exampleX1
  refine (intervalIntegral.abs_integral_le_integral_abs exampleX1_pos.le).trans ?_
  refine (intervalIntegral.integral_mono_on exampleX1_pos.le hint_abs hint_maj fun t ht ↦ ?_).trans
    ?_
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [examplePolyB_zero]; simp
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [examplePolyB_right]; simp
      · rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24),
          abs_of_nonneg (examplePolyB_nonneg t)]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (hHξ_err t ⟨ht0, ht1⟩) (by norm_num))
          (examplePolyB_nonneg t)
  · rw [intervalIntegral.integral_const_mul, integral_examplePolyB_eq]; linarith

/-- **Section 5.2 general numerical integration error bound:**
$|\int_0^{3\pi/2} f - \int_0^{3\pi/2} (H_3 + E)| \le \frac{x_1^5}{720}\,\varepsilon$. -/
theorem integral_exampleF_sub_exampleH3_add_errorTerm_le {Hξ : ℝ → ℝ} {ε : ℝ}
    (hHξ_cont : ContinuousOn Hξ (Set.Icc 0 exampleX1))
    (hHξ_err : ∀ t ∈ Set.Icc 0 exampleX1, |exampleRolleFourthDeriv t - Hξ t| ≤ ε) :
    |(∫ x in (0 : ℝ)..exampleX1, exampleF x) -
        ∫ x in (0 : ℝ)..exampleX1, (exampleH3 x + exampleErrorTerm Hξ x)| ≤
      (exampleX1 ^ 5 / 720) * ε :=
  integral_exampleF_sub_exampleH3_add_errorTerm_le_of_Ioo hHξ_cont
    fun t ht ↦ hHξ_err t (Set.Ioo_subset_Icc_self ht)

/-- Companion version of `integral_exampleF_sub_exampleH3_add_errorTerm_le` in terms of any Rolle
branch $\xi$ satisfying `IsHermiteRolleResidual` on $(0, 3\pi/2)$. -/
theorem integral_exampleF_sub_exampleH3_add_errorTerm_le_of_isHermiteRolleResidual
    {ξ Hξ : ℝ → ℝ} {ε : ℝ}
    (hres : ∀ t ∈ Set.Ioo 0 exampleX1,
      IsHermiteRolleResidual ![0, exampleX1] exampleF exampleH3Poly ξ t)
    (hHξ_cont : ContinuousOn Hξ (Set.Icc 0 exampleX1))
    (hHξ_err : ∀ t ∈ Set.Ioo 0 exampleX1, |iteratedDeriv 4 exampleF (ξ t) - Hξ t| ≤ ε) :
    |(∫ x in (0 : ℝ)..exampleX1, exampleF x) -
        ∫ x in (0 : ℝ)..exampleX1, (exampleH3 x + exampleErrorTerm Hξ x)| ≤
      (exampleX1 ^ 5 / 720) * ε :=
  integral_exampleF_sub_exampleH3_add_errorTerm_le_of_Ioo hHξ_cont fun t ht ↦ by
    rw [← iteratedDeriv_four_eq_exampleRolleFourthDeriv_of_isHermiteRolleResidual
      ht.1.ne' ht.2.ne (hres t ht)]
    exact hHξ_err t ht

/-- General $O(h^4)$ numerical integration error bound for clamped cubic spline augmentation. -/
theorem abs_integral_exampleF_sub_splineAugmented_le {N : ℕ} (hN : 1 ≤ N)
    {grid : Fin (N + 1) → ℝ} (hgrid : StrictMono grid) (h0 : grid 0 = 0)
    (hlast : grid (Fin.last N) = exampleX1) {h : ℝ}
    (hh : ∀ i : Fin N, grid i.succ - grid i.castSucc ≤ h) :
    |(∫ x in (0 : ℝ)..exampleX1, exampleF x) -
        ∫ x in (0 : ℝ)..exampleX1,
          (exampleH3 x +
            exampleErrorTerm
              (NumericalAnalysis.clampedCubicSplineFn grid exampleRolleFourthDeriv) x)| ≤
      (exampleX1 ^ 5 / 720) *
        ((5 / 384 : ℝ) * ((1 / 70 : ℝ) * (16 * Real.exp exampleX1)) * h ^ 4) :=
  integral_exampleF_sub_exampleH3_add_errorTerm_le
    ((differentiable_clampedCubicSplineFn hN hgrid
      exampleRolleFourthDeriv).continuous.continuousOn)
    fun _ ht ↦ abs_exampleRolleFourthDeriv_sub_clampedCubicSplineFn_le hN hgrid h0 hlast hh ht

/-- For any grid with mesh size $h \le \frac{3\pi/2}{100000}$, the quadrature error of the spline
augmentation is strictly below $10^{-16}$. -/
theorem abs_integral_exampleF_sub_splineAugmented_lt_of_mesh_le {N : ℕ} (hN : 1 ≤ N)
    {grid : Fin (N + 1) → ℝ} (hgrid : StrictMono grid) (h0 : grid 0 = 0)
    (hlast : grid (Fin.last N) = exampleX1)
    (hh : ∀ i : Fin N, grid i.succ - grid i.castSucc ≤ exampleX1 / 100000) :
    |(∫ x in (0 : ℝ)..exampleX1, exampleF x) -
        ∫ x in (0 : ℝ)..exampleX1,
          (exampleH3 x +
            exampleErrorTerm
              (NumericalAnalysis.clampedCubicSplineFn grid exampleRolleFourthDeriv) x)| <
      1e-16 := by
  have hle := abs_integral_exampleF_sub_splineAugmented_le hN hgrid h0 hlast hh
  have hp5 : exampleX1 ^ 5 ≤ (4.72 : ℝ) ^ 5 :=
    pow_le_pow_left₀ exampleX1_pos.le (exampleX1_lt.le.trans (by norm_num)) 5
  have hsp := spline_error_bound_mem_Ioo.2
  have hsp_nn : 0 ≤ 5 * (16 * Real.exp exampleX1) / 384 * (exampleX1 / 100000) ^ 4 := by positivity
  have hfac : (exampleX1 ^ 5 / 720) * (1 / 70 : ℝ) ≤ 0.05 := by
    linarith [show ((4.72 : ℝ) ^ 5 / 720) * (1 / 70 : ℝ) ≤ 0.05 by norm_num]
  have h1 : |(∫ x in (0 : ℝ)..exampleX1, exampleF x) -
      ∫ x in (0 : ℝ)..exampleX1,
        (exampleH3 x +
          exampleErrorTerm
            (NumericalAnalysis.clampedCubicSplineFn grid exampleRolleFourthDeriv) x)| ≤
      ((exampleX1 ^ 5 / 720) * (1 / 70 : ℝ)) *
        (5 * (16 * Real.exp exampleX1) / 384 * (exampleX1 / 100000) ^ 4) := by linarith
  exact (h1.trans (mul_le_mul_of_nonneg_right hfac hsp_nn)).trans_lt
    ((mul_lt_mul_of_pos_left hsp (by norm_num)).trans (by norm_num))

/-- **Section 5.2 uniform $N = 100000$ quadrature accuracy theorem:** quadrature error $< 10^{-16}$,
strictly improving on $|\int_0^{3\pi/2} f - \int_0^{3\pi/2} H_3| \in (0.72, 0.73)$. -/
theorem abs_integral_exampleF_sub_uniformSplineAugmented_lt :
    |(∫ x in (0 : ℝ)..exampleX1, exampleF x) -
        ∫ x in (0 : ℝ)..exampleX1,
          (exampleH3 x +
            exampleErrorTerm
              (NumericalAnalysis.clampedCubicSplineFn (uniformExampleGrid 100000)
                exampleRolleFourthDeriv) x)| < 1e-16 ∧
      |(∫ x in (0 : ℝ)..exampleX1, exampleF x) -
          ∫ x in (0 : ℝ)..exampleX1,
            (exampleH3 x +
              exampleErrorTerm
                (NumericalAnalysis.clampedCubicSplineFn (uniformExampleGrid 100000)
                  exampleRolleFourthDeriv) x)| <
        |(∫ x in (0 : ℝ)..exampleX1, exampleF x) -
          ∫ x in (0 : ℝ)..exampleX1, exampleH3 x| := by
  have hN : 1 ≤ (100000 : ℕ) := by decide
  have hlt := abs_integral_exampleF_sub_splineAugmented_lt_of_mesh_le hN
    (strictMono_uniformExampleGrid hN) (uniformExampleGrid_zero 100000)
    (uniformExampleGrid_last hN) (fun i ↦ by rw [uniformExampleGrid_step]; norm_num)
  exact ⟨hlt, hlt.trans ((by norm_num : (1e-16 : ℝ) < 0.72).trans
    abs_integral_exampleF_sub_exampleH3_mem_Ioo.1)⟩

/-- Formal polynomial antiderivative $\sum_{i=0}^{\deg q} \frac{q_i}{i+1} X^{i+1}$. -/
noncomputable def polyAntideriv (q : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (q.natDegree + 1),
    Polynomial.C (q.coeff i / (i + 1 : ℝ)) * Polynomial.X ^ (i + 1)

theorem polyAntideriv_def (q : ℝ[X]) :
    polyAntideriv q =
      ∑ i ∈ Finset.range (q.natDegree + 1),
        Polynomial.C (q.coeff i / (i + 1 : ℝ)) * Polynomial.X ^ (i + 1) := by rfl

@[simp, grind =]
theorem derivative_polyAntideriv (q : ℝ[X]) :
    (polyAntideriv q).derivative = q := by
  rw [polyAntideriv_def, Polynomial.derivative_sum]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow q]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (i + 1 : ℝ) ≠ 0 := by positivity
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc,
    ← Polynomial.C_mul, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hi]

@[simp, grind =]
theorem eval_zero_polyAntideriv (q : ℝ[X]) :
    (polyAntideriv q).eval 0 = 0 := by
  rw [polyAntideriv_def, Polynomial.eval_finsetSum]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [zero_pow (Nat.succ_ne_zero i)]

/-- Exact Fundamental Theorem of Calculus formula for $\int_a^b q(x)\,dx$. -/
theorem integral_eval_eq_polyAntideriv (q : ℝ[X]) (a b : ℝ) :
    ∫ x in a..b, q.eval x = (polyAntideriv q).eval b - (polyAntideriv q).eval a := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t ↦ (polyAntideriv q).eval t) (q.eval x) x :=
    fun x _ ↦ by simpa [derivative_polyAntideriv] using (polyAntideriv q).hasDerivAt x
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (q.continuous.intervalIntegrable a b)

/-- **Exact polynomial antiderivative formula** for $\int_0^{3\pi/2} (H_3(x) + E(x))\,dx$
(Section 5.2, lines 366--367). -/
theorem integral_exampleH3Poly_add_exampleErrorPoly_eq (p : ℝ[X]) :
    ∫ x in (0 : ℝ)..exampleX1, (exampleH3Poly + exampleErrorPoly p).eval x =
      (polyAntideriv (exampleH3Poly + exampleErrorPoly p)).eval exampleX1 := by
  rw [integral_eval_eq_polyAntideriv, eval_zero_polyAntideriv, sub_zero]

/-- **Exact panelwise polynomial antiderivative formula** for $\int_0^{3\pi/2} (H_3 + E)\,dx$ when
$H_\xi$ is generated by `NumericalAnalysis.clampedCubicSplineFn`. -/
theorem integral_exampleH3_add_splineErrorTerm_eq_sum_panels {N : ℕ} (hN : 1 ≤ N)
    {grid : Fin (N + 1) → ℝ} (hgrid : StrictMono grid) (h0 : grid 0 = 0)
    (hlast : grid (Fin.last N) = exampleX1) (u : ℝ → ℝ) :
    ∃ Q : Fin N → ℝ[X], (∀ i, (Q i).natDegree ≤ 7) ∧
      ∫ x in (0 : ℝ)..exampleX1,
          (exampleH3 x +
            exampleErrorTerm (NumericalAnalysis.clampedCubicSplineFn grid u) x) =
        ∑ i : Fin N,
          ((polyAntideriv (Q i)).eval (grid i.succ) -
            (polyAntideriv (Q i)).eval (grid i.castSucc)) := by
  choose Q hQ_deg hQ_eq using
    exists_poly_natDegree_le_seven_exampleH3_add_errorTerm_spline hN hgrid u
  refine ⟨Q, hQ_deg, ?_⟩
  let g : ℝ → ℝ := fun x ↦
    exampleH3 x + exampleErrorTerm (NumericalAnalysis.clampedCubicSplineFn grid u) x
  have hg_cont : Continuous g := by
    simp only [g, exampleErrorTerm_def]
    exact continuous_exampleH3.add
      (((differentiable_clampedCubicSplineFn hN hgrid u).continuous.div_const 24).mul
        continuous_examplePolyB)
  have hadj : ∀ (k : ℕ) (hk : k ≤ N),
      ∫ x in grid 0..grid ⟨k, Nat.lt_succ_of_le hk⟩, g x =
        ∑ i : Fin k,
          ∫ x in grid ⟨i.1, Nat.lt_succ_of_le (i.isLt.le.trans hk)⟩..
            grid ⟨i.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le i.isLt hk)⟩, g x := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _),
        ih (Nat.le_of_succ_le hk), Fin.sum_univ_castSucc]
      rfl
  have htot := hadj N le_rfl
  have hlast_idx : (⟨N, Nat.lt_succ_of_le (le_refl N)⟩ : Fin (N + 1)) = Fin.last N := rfl
  rw [hlast_idx, h0, hlast] at htot
  change ∫ x in (0 : ℝ)..exampleX1, g x = _
  rw [htot]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hxi : grid i.castSucc ≤ grid i.succ := (hgrid i.castSucc_lt_succ).le
  have hcast : (⟨i.1, Nat.lt_succ_of_le (i.isLt.le.trans le_rfl)⟩ : Fin (N + 1)) = i.castSucc :=
    Fin.ext rfl
  have hsucc : (⟨i.1 + 1, Nat.succ_lt_succ (lt_of_lt_of_le i.isLt le_rfl)⟩ : Fin (N + 1)) =
      i.succ := Fin.ext rfl
  rw [hcast, hsucc]
  have hcongr : ∫ x in grid i.castSucc..grid i.succ, g x =
      ∫ x in grid i.castSucc..grid i.succ, (Q i).eval x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hxi] at hx
      exact hQ_eq i x hx
  rw [hcongr, integral_eval_eq_polyAntideriv]

end NumericalIntegration

end Papers.arxiv_2303_04882
