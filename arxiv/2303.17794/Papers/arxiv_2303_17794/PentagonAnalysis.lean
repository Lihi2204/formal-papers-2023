module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Balacheff, Gil Solanes, Kroum
   Tzanev, "Projective transformations of convex bodies and volume product", arXiv:2303.17794,
   https://arxiv.org/abs/2303.17794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17794.PentagonCurve

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quantitative Analysis of the Critical Pentagon Family

This module formalizes the analytic computations of Section 4 (`\label{sec:pent}`) of
Balacheff–Solanes–Tzanev (`arXiv:2303.17794`) for the two-parameter pentagon family $P_{q, b}$
and the one-parameter critical curve $b(q) = \mathrm{criticalCurve}(q)$ on
$[-1/\sqrt{2}, 1/\sqrt{2}]$:

1. **Domain helpers for `criticalCurve`**: strict positivity $b(q) > 0$ and membership
   $q \in [-b(q)^{-1}, b(q)]$ for every $q \in [-1/\sqrt{2}, 1/\sqrt{2}]$.
2. **Smooth explicit area, inertia, determinant, and trace functionals**: `pentagonAreaFun`,
   `pentagonIxxFun`, `pentagonIyyFun`, `pentagonS`, and `pentagonT`, together with their
   identification with `volume.real (criticalPentagonSet q b)`,
   `inertiaMatrix (criticalPentagonSet q b)`, and the determinant and half-trace of
   $|P_{q, b}|^2 I_2 - 16 I(P_{q, b})^2$.
3. **Saddle pentagon computations at $(0, 3^{-1/4})$**: exact algebraic evaluations of the area,
   principal inertia moments, the two determinant factors (one strictly positive and one strictly
   negative), and the strict negativity $s(0, b(0)) < 0$.
4. **Equilateral endpoint values and Fréchet derivatives at $(-1/\sqrt{2}, \sqrt{2})$**: exact
   values and Fréchet derivatives of area, $I_{xx}$, $I_{yy}$, and $t(q, b)$, the chain-rule
   derivative $\left.\frac{d}{dq}\right|_{q_0} t(q, b(q)) = -9\sqrt{2}$, and strict negativity
   $t(q, b(q)) < 0$ immediately to the right of $-1/\sqrt{2}$.
5. **Section 4 algebraic errata counterexamples**: formal disproofs of the sign typo in Eq.
   `\label{ixx}` and the factor-of-2 discrepancy in the stated partial derivative
   $\frac{\partial}{\partial b} I_{xx}(P_q)$ at $(-1/\sqrt{2}, \sqrt{2})$.

## Main declarations

- **Domain helpers**: `Papers.«arxiv-2303.17794».criticalCurve_pos`,
  `Papers.«arxiv-2303.17794».mem_Icc_of_mem_criticalCurve_domain`.
- **Smooth functionals and matrix identities**:
  `Papers.«arxiv-2303.17794».pentagonAreaFun`, `Papers.«arxiv-2303.17794».pentagonAreaFun_def`,
  `Papers.«arxiv-2303.17794».pentagonAreaFun_eq_volumeReal`,
  `Papers.«arxiv-2303.17794».pentagonAreaFun_pos`, `Papers.«arxiv-2303.17794».pentagonIxxFun`,
  `Papers.«arxiv-2303.17794».pentagonIxxFun_def`,
  `Papers.«arxiv-2303.17794».pentagonIxxFun_eq_inertiaMatrix`,
  `Papers.«arxiv-2303.17794».pentagonIyyFun`, `Papers.«arxiv-2303.17794».pentagonIyyFun_def`,
  `Papers.«arxiv-2303.17794».pentagonIyyFun_eq_inertiaMatrix`,
  `Papers.«arxiv-2303.17794».inertiaMatrix_criticalPentagonSet`,
  `Papers.«arxiv-2303.17794».pentagonS`, `Papers.«arxiv-2303.17794».pentagonS_def`,
  `Papers.«arxiv-2303.17794».pentagonS_eq_det`, `Papers.«arxiv-2303.17794».pentagonT`,
  `Papers.«arxiv-2303.17794».pentagonT_def`, `Papers.«arxiv-2303.17794».pentagonT_eq_half_trace`.
- **Saddle pentagon at $(0, 3^{-1/4})$**: `Papers.«arxiv-2303.17794».pentagonAreaFun_saddle`,
  `Papers.«arxiv-2303.17794».pentagonIxxFun_saddle`,
  `Papers.«arxiv-2303.17794».pentagonIyyFun_saddle`,
  `Papers.«arxiv-2303.17794».pentagonS_saddle_factors`,
  `Papers.«arxiv-2303.17794».pentagonS_saddle`,
  `Papers.«arxiv-2303.17794».pentagonS_saddle_neg`.
- **Equilateral endpoint derivatives and negativity of $t$**:
  `Papers.«arxiv-2303.17794».pentagonAreaFun_equilateral`,
  `Papers.«arxiv-2303.17794».pentagonIxxFun_equilateral`,
  `Papers.«arxiv-2303.17794».pentagonIyyFun_equilateral`,
  `Papers.«arxiv-2303.17794».pentagonT_equilateral`,
  `Papers.«arxiv-2303.17794».hasFDerivAt_pentagonAreaFun_equilateral`,
  `Papers.«arxiv-2303.17794».hasFDerivAt_pentagonIxxFun_equilateral`,
  `Papers.«arxiv-2303.17794».hasFDerivAt_pentagonIyyFun_equilateral`,
  `Papers.«arxiv-2303.17794».hasFDerivAt_pentagonT_equilateral`,
  `Papers.«arxiv-2303.17794».hasDerivWithinAt_pentagonT_criticalCurve_equilateral`,
  `Papers.«arxiv-2303.17794».exists_pentagonT_criticalCurve_neg_near_equilateral`.
- **Errata counterexamples**: `Papers.«arxiv-2303.17794».inertiaXX_paper_formula_false`,
  `Papers.«arxiv-2303.17794».deriv_pentagonIxxFun_snd_equilateral_paper_formula_false`.

## Source correspondence

Source paper: `arXiv:2303.17794`, Section 4 (`\label{sec:pent}`).

- `\label{area}`: `pentagonAreaFun`, `pentagonAreaFun_eq_volumeReal`.
- `\label{ixx}`: `pentagonIxxFun`, `pentagonIxxFun_eq_inertiaMatrix`,
  `inertiaXX_paper_formula_false`.
- `\label{iyy}`: `pentagonIyyFun`, `pentagonIyyFun_eq_inertiaMatrix`,
  `inertiaMatrix_criticalPentagonSet`.
- Functions $s(q, b)$ and $t(q, b)$: `pentagonS`, `pentagonS_eq_det`, `pentagonT`,
  `pentagonT_eq_half_trace`.
- Saddle-point computation at $(0, 3^{-1/4})$: `pentagonAreaFun_saddle`, `pentagonIxxFun_saddle`,
  `pentagonIyyFun_saddle`, `pentagonS_saddle_factors`, `pentagonS_saddle`, `pentagonS_saddle_neg`.
- Equilateral endpoint derivative computation at $(-1/\sqrt{2}, \sqrt{2})$:
  `pentagonAreaFun_equilateral`, `pentagonIxxFun_equilateral`, `pentagonIyyFun_equilateral`,
  `pentagonT_equilateral`, `hasFDerivAt_pentagonAreaFun_equilateral`,
  `hasFDerivAt_pentagonIxxFun_equilateral`, `hasFDerivAt_pentagonIyyFun_equilateral`,
  `hasFDerivAt_pentagonT_equilateral`, `hasDerivWithinAt_pentagonT_criticalCurve_equilateral`,
  `exists_pentagonT_criticalCurve_neg_near_equilateral`,
  `deriv_pentagonIxxFun_snd_equilateral_paper_formula_false`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2303_17794

open Convex

/-! ### 1. Domain helpers for `Papers.«arxiv-2303.17794».criticalCurve` -/

/-- For every $q \in [-1/\sqrt{2}, 1/\sqrt{2}]$, the critical curve value `criticalCurve q` is
strictly positive. -/
theorem criticalCurve_pos {q : ℝ} (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    0 < criticalCurve q :=
  lt_of_lt_of_le (by positivity) (criticalCurve_mem_Icc hq).1

/-- Every $q \in [-1/\sqrt{2}, 1/\sqrt{2}]$ lies in the admissible pentagon interval
$[-(b(q))^{-1}, b(q)]$ for $b(q) = \mathrm{criticalCurve}(q)$. -/
theorem mem_Icc_of_mem_criticalCurve_domain {q : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    q ∈ Icc (-(criticalCurve q)⁻¹) (criticalCurve q) := by
  have hb := criticalCurve_mem_Icc hq
  have hb_pos : 0 < criticalCurve q := criticalCurve_pos hq
  refine ⟨?_, le_trans hq.2 hb.1⟩
  have hinv : (Real.sqrt 2)⁻¹ ≤ (criticalCurve q)⁻¹ :=
    (inv_le_inv₀ (by positivity) hb_pos).mpr hb.2
  have hneg : -(criticalCurve q)⁻¹ ≤ -1 / Real.sqrt 2 := by
    rw [show (-1 / Real.sqrt 2 : ℝ) = -(Real.sqrt 2)⁻¹ by ring]
    linarith
  exact le_trans hneg hq.1

/-- Erratum counterexample (Section 4, lines 572 and 580): the critical parameter at $q = 0$ is
$b(0) = 3^{-1/4} > 0$, not the printed $-1/\sqrt[4]{3} < 0$. -/
theorem criticalCurve_zero_ne_neg :
    criticalCurve 0 ≠ -(1 / (3 : ℝ) ^ ((1 : ℝ) / 4)) := by
  rw [criticalCurve_zero]
  have hpos : (0 : ℝ) < 1 / (3 : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  linarith

/-! ### 2. Explicit smooth functions for area, inertia, $s(q, b)$, and $t(q, b)$ -/

/-- Smooth explicit formula for the area $|P_{q, b}|$ of the pentagon $P_{q, b}$. -/
noncomputable def pentagonAreaFun (q b : ℝ) : ℝ :=
  pentagonR q / b + (b * pentagonR q - q * pentagonC q b) + b * pentagonC q b

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».pentagonAreaFun`. -/
theorem pentagonAreaFun_def (q b : ℝ) :
    pentagonAreaFun q b =
      pentagonR q / b + (b * pentagonR q - q * pentagonC q b) + b * pentagonC q b := rfl

/-- For $b > 0$ and $q \in [-b^{-1}, b]$, `pentagonAreaFun q b` equals the area
`volume.real (criticalPentagonSet q b)`. -/
theorem pentagonAreaFun_eq_volumeReal {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    pentagonAreaFun q b = volume.real (criticalPentagonSet q b) :=
  (volumeReal_criticalPentagonSet hb hq).symm

/-- For $b > 0$ and $q \in [-b^{-1}, b]$, `pentagonAreaFun q b` is strictly positive. -/
theorem pentagonAreaFun_pos {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    0 < pentagonAreaFun q b := by
  rw [pentagonAreaFun_def]
  have hr := pentagonR_pos q
  have hmid : b * pentagonR q - q * pentagonC q b = (b - q) / pentagonR q := by
    rw [pentagonC_def]
    have hsq := pentagonR_sq q
    field_simp [hr.ne']
    rw [hsq]; ring
  have h1 : 0 < pentagonR q / b := div_pos hr hb
  have h2 : 0 ≤ b * pentagonR q - q * pentagonC q b := by
    rw [hmid]; exact div_nonneg (sub_nonneg.mpr hq.2) hr.le
  have h3 : 0 ≤ b * pentagonC q b := mul_nonneg hb.le (pentagonC_nonneg hb hq)
  linarith

/-- Smooth explicit formula for the $(0, 0)$-entry $I_{xx}(P_{q, b})$ of the inertia matrix of
$P_{q, b}$. -/
noncomputable def pentagonIxxFun (q b : ℝ) : ℝ :=
  (1 / 6) * ((pentagonR q / b) * (b⁻¹ ^ 2 - b⁻¹ * q + q ^ 2) +
    (b * pentagonR q - q * pentagonC q b) * (q ^ 2 + q * b + b ^ 2) +
    (b * pentagonC q b) * (3 * b ^ 2))

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».pentagonIxxFun`. -/
theorem pentagonIxxFun_def (q b : ℝ) :
    pentagonIxxFun q b =
      (1 / 6) * ((pentagonR q / b) * (b⁻¹ ^ 2 - b⁻¹ * q + q ^ 2) +
        (b * pentagonR q - q * pentagonC q b) * (q ^ 2 + q * b + b ^ 2) +
        (b * pentagonC q b) * (3 * b ^ 2)) := rfl

/-- For $b > 0$ and $q \in [-b^{-1}, b]$, `pentagonIxxFun q b` equals the $(0, 0)$-entry of
`inertiaMatrix (criticalPentagonSet q b)`. -/
theorem pentagonIxxFun_eq_inertiaMatrix {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    pentagonIxxFun q b = inertiaMatrix (criticalPentagonSet q b) 0 0 := by
  rw [inertiaMatrix_apply]; exact (inertiaXX_criticalPentagonSet hb hq).symm

/-- Smooth explicit formula for the $(1, 1)$-entry $I_{yy}(P_{q, b})$ of the inertia matrix of
$P_{q, b}$. -/
noncomputable def pentagonIyyFun (q b : ℝ) : ℝ :=
  (1 / 6) * ((pentagonR q / b) * pentagonR q ^ 2 +
    (b * pentagonR q - q * pentagonC q b) *
      (pentagonR q ^ 2 + pentagonR q * pentagonC q b + pentagonC q b ^ 2) +
    (b * pentagonC q b) * pentagonC q b ^ 2)

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».pentagonIyyFun`. -/
theorem pentagonIyyFun_def (q b : ℝ) :
    pentagonIyyFun q b =
      (1 / 6) * ((pentagonR q / b) * pentagonR q ^ 2 +
        (b * pentagonR q - q * pentagonC q b) *
          (pentagonR q ^ 2 + pentagonR q * pentagonC q b + pentagonC q b ^ 2) +
        (b * pentagonC q b) * pentagonC q b ^ 2) := rfl

/-- For $b > 0$ and $q \in [-b^{-1}, b]$, `pentagonIyyFun q b` equals the $(1, 1)$-entry of
`inertiaMatrix (criticalPentagonSet q b)`. -/
theorem pentagonIyyFun_eq_inertiaMatrix {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    pentagonIyyFun q b = inertiaMatrix (criticalPentagonSet q b) 1 1 := by
  rw [inertiaMatrix_apply]; exact (inertiaYY_criticalPentagonSet hb hq).symm

/-- Diagonal form of the inertia matrix of $P_{q, b}$ for $b > 0$ and $q \in [-b^{-1}, b]$. -/
theorem inertiaMatrix_criticalPentagonSet {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    inertiaMatrix (criticalPentagonSet q b) =
      Matrix.diagonal ![pentagonIxxFun q b, pentagonIyyFun q b] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [pentagonIxxFun_eq_inertiaMatrix hb hq]
  · simpa [inertiaMatrix_apply] using integral_zero_one_criticalPentagonSet hb hq
  · simpa [inertiaMatrix_apply, mul_comm] using integral_zero_one_criticalPentagonSet hb hq
  · simp [pentagonIyyFun_eq_inertiaMatrix hb hq]

/-- The determinant functional
$s(q, b) = (|P_{q, b}|^2 - 16 I_{xx}(P_{q, b})^2)(|P_{q, b}|^2 - 16 I_{yy}(P_{q, b})^2)$. -/
noncomputable def pentagonS (q b : ℝ) : ℝ :=
  (pentagonAreaFun q b ^ 2 - 16 * pentagonIxxFun q b ^ 2) *
    (pentagonAreaFun q b ^ 2 - 16 * pentagonIyyFun q b ^ 2)

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».pentagonS`. -/
theorem pentagonS_def (q b : ℝ) :
    pentagonS q b =
      (pentagonAreaFun q b ^ 2 - 16 * pentagonIxxFun q b ^ 2) *
        (pentagonAreaFun q b ^ 2 - 16 * pentagonIyyFun q b ^ 2) := rfl

/-- For $b > 0$ and $q \in [-b^{-1}, b]$, `pentagonS q b` equals
$\det(|P_{q, b}|^2 I_2 - 16 I(P_{q, b})^2)$. -/
theorem pentagonS_eq_det {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    pentagonS q b =
      (pentagonAreaFun q b ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (16 : ℝ) • (inertiaMatrix (criticalPentagonSet q b) ^ 2)).det := by
  rw [pentagonS_def, inertiaMatrix_criticalPentagonSet hb hq, Matrix.det_fin_two]
  simp [sq]

/-- The half-trace functional
$t(q, b) = |P_{q, b}|^2 - 8 (I_{xx}(P_{q, b})^2 + I_{yy}(P_{q, b})^2)$. -/
noncomputable def pentagonT (q b : ℝ) : ℝ :=
  pentagonAreaFun q b ^ 2 - 8 * (pentagonIxxFun q b ^ 2 + pentagonIyyFun q b ^ 2)

/-- Definitional unfolding of `Papers.«arxiv-2303.17794».pentagonT`. -/
theorem pentagonT_def (q b : ℝ) :
    pentagonT q b =
      pentagonAreaFun q b ^ 2 - 8 * (pentagonIxxFun q b ^ 2 + pentagonIyyFun q b ^ 2) := rfl

/-- For $b > 0$ and $q \in [-b^{-1}, b]$, `pentagonT q b` equals
$\frac{1}{2}\mathrm{tr}(|P_{q, b}|^2 I_2 - 16 I(P_{q, b})^2)$. -/
theorem pentagonT_eq_half_trace {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    pentagonT q b =
      (1 / 2) * (pentagonAreaFun q b ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (16 : ℝ) • (inertiaMatrix (criticalPentagonSet q b) ^ 2)).trace := by
  rw [pentagonT_def, inertiaMatrix_criticalPentagonSet hb hq]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, sq]
  ring

/-! ### 3. Saddle pentagon computations at $(0, 3^{-1/4})$ -/

private lemma rpow_quarter_sq : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma rpow_quarter_four : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 3 := by
  calc ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) ^ 2 := by ring
    _ = Real.sqrt 3 ^ 2 := by rw [rpow_quarter_sq]
    _ = 3 := Real.sq_sqrt (by norm_num)

private lemma pentagonR_zero : pentagonR 0 = 1 := by
  simp [pentagonR_def]

private lemma pentagonC_zero (b : ℝ) : pentagonC 0 b = 1 := by
  simp [pentagonC_def, pentagonR_zero]

/-- Area of the saddle pentagon at $(0, 3^{-1/4})$:
$|P_0| = 3^{1/4}(1 + \frac{2}{3}\sqrt{3})$. -/
theorem pentagonAreaFun_saddle :
    pentagonAreaFun 0 (1 / (3 : ℝ) ^ ((1 : ℝ) / 4)) =
      (3 : ℝ) ^ ((1 : ℝ) / 4) * (1 + 2 / 3 * Real.sqrt 3) := by
  set t : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4)
  have ht_pos : 0 < t := by positivity
  have ht4 : t ^ 4 = 3 := rpow_quarter_four
  rw [pentagonAreaFun_def, pentagonR_zero, pentagonC_zero, ← rpow_quarter_sq]
  field_simp [ht_pos.ne']
  linear_combination -2 * ht4

/-- The $xx$-inertia moment of the saddle pentagon at $(0, 3^{-1/4})$:
$I_{xx}(P_0) = 3^{1/4}(\frac{2}{9} + \frac{1}{6}\sqrt{3})$. -/
theorem pentagonIxxFun_saddle :
    pentagonIxxFun 0 (1 / (3 : ℝ) ^ ((1 : ℝ) / 4)) =
      (3 : ℝ) ^ ((1 : ℝ) / 4) * (2 / 9 + 1 / 6 * Real.sqrt 3) := by
  set t : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4)
  have ht_pos : 0 < t := by positivity
  have ht4 : t ^ 4 = 3 := rpow_quarter_four
  rw [pentagonIxxFun_def, pentagonR_zero, pentagonC_zero, ← rpow_quarter_sq]
  field_simp [ht_pos.ne']
  linear_combination -12 * ht4

/-- The $yy$-inertia moment of the saddle pentagon at $(0, 3^{-1/4})$:
$I_{yy}(P_0) = 3^{1/4}(\frac{1}{6} + \frac{2}{9}\sqrt{3})$. -/
theorem pentagonIyyFun_saddle :
    pentagonIyyFun 0 (1 / (3 : ℝ) ^ ((1 : ℝ) / 4)) =
      (3 : ℝ) ^ ((1 : ℝ) / 4) * (1 / 6 + 2 / 9 * Real.sqrt 3) := by
  set t : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4)
  have ht_pos : 0 < t := by positivity
  have ht4 : t ^ 4 = 3 := rpow_quarter_four
  rw [pentagonIyyFun_def, pentagonR_zero, pentagonC_zero, ← rpow_quarter_sq]
  field_simp [ht_pos.ne']
  linear_combination -12 * ht4

private lemma saddle_factor_xx :
    pentagonAreaFun 0 (1 / (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 -
        16 * pentagonIxxFun 0 (1 / (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 =
      (Real.sqrt 3 / 81) * (12 * Real.sqrt 3 + 17) := by
  rw [pentagonAreaFun_saddle, pentagonIxxFun_saddle]
  have hq : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 3 := rpow_quarter_sq
  calc ((3 : ℝ) ^ ((1 : ℝ) / 4) * (1 + 2 / 3 * Real.sqrt 3)) ^ 2 -
        16 * ((3 : ℝ) ^ ((1 : ℝ) / 4) * (2 / 9 + 1 / 6 * Real.sqrt 3)) ^ 2
      = (((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) *
          ((1 + 2 / 3 * Real.sqrt 3) ^ 2 - 16 * (2 / 9 + 1 / 6 * Real.sqrt 3) ^ 2) := by ring
    _ = Real.sqrt 3 *
          ((1 + 2 / 3 * Real.sqrt 3) ^ 2 - 16 * (2 / 9 + 1 / 6 * Real.sqrt 3) ^ 2) := by rw [hq]
    _ = (Real.sqrt 3 / 81) * (12 * Real.sqrt 3 + 17) := by ring

private lemma saddle_factor_yy :
    pentagonAreaFun 0 (1 / (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 -
        16 * pentagonIyyFun 0 (1 / (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 =
      (Real.sqrt 3 / 27) * (4 * Real.sqrt 3 - 13) := by
  rw [pentagonAreaFun_saddle, pentagonIyyFun_saddle]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 3 := rpow_quarter_sq
  calc ((3 : ℝ) ^ ((1 : ℝ) / 4) * (1 + 2 / 3 * Real.sqrt 3)) ^ 2 -
        16 * ((3 : ℝ) ^ ((1 : ℝ) / 4) * (1 / 6 + 2 / 9 * Real.sqrt 3)) ^ 2
      = (((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) *
          ((1 + 2 / 3 * Real.sqrt 3) ^ 2 - 16 * (1 / 6 + 2 / 9 * Real.sqrt 3) ^ 2) := by ring
    _ = Real.sqrt 3 *
          ((1 + 2 / 3 * Real.sqrt 3) ^ 2 - 16 * (1 / 6 + 2 / 9 * Real.sqrt 3) ^ 2) := by rw [hq]
    _ = (Real.sqrt 3 / 27) * (4 * Real.sqrt 3 - 13) := by
          linear_combination -(28 / 81) * Real.sqrt 3 * hsq3

/-- Opposite signs of the two diagonal entries of $|P_0|^2 I_2 - 16 I(P_0)^2$ at the saddle
pentagon $(0, 3^{-1/4})$. -/
theorem pentagonS_saddle_factors :
    0 < pentagonAreaFun 0 (1 / (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 -
        16 * pentagonIxxFun 0 (1 / (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 ∧
      pentagonAreaFun 0 (1 / (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 -
        16 * pentagonIyyFun 0 (1 / (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 < 0 := by
  rw [saddle_factor_xx, saddle_factor_yy]
  have h3 : 0 < Real.sqrt 3 := by positivity
  refine ⟨by positivity, mul_neg_of_pos_of_neg (by positivity) ?_⟩
  have hsq : (4 * Real.sqrt 3) ^ 2 < 13 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith

/-- Exact value of the determinant functional at the saddle pentagon $(0, 3^{-1/4})$:
$s(0, 3^{-1/4}) = \frac{1}{729}(12\sqrt{3} + 17)(4\sqrt{3} - 13)$. -/
theorem pentagonS_saddle :
    pentagonS 0 (1 / (3 : ℝ) ^ ((1 : ℝ) / 4)) =
      (1 / 729) * (12 * Real.sqrt 3 + 17) * (4 * Real.sqrt 3 - 13) := by
  rw [pentagonS_def, saddle_factor_xx, saddle_factor_yy]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination ((12 * Real.sqrt 3 + 17) * (4 * Real.sqrt 3 - 13) / 2187) * hsq3

/-- Strict negativity of $s(0, b(0))$ at the saddle pentagon $q = 0$. -/
theorem pentagonS_saddle_neg : pentagonS 0 (criticalCurve 0) < 0 := by
  rw [criticalCurve_zero, pentagonS_def]
  exact mul_neg_of_pos_of_neg pentagonS_saddle_factors.1 pentagonS_saddle_factors.2

/-! ### 4. Equilateral endpoint values and Fréchet derivatives at $(-1/\sqrt{2}, \sqrt{2})$ -/

private lemma sqrt_six_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]

private lemma sqrt2_pow_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sqrt2_pow_four : Real.sqrt 2 ^ 4 = 4 := by
  rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, sqrt2_pow_two]; norm_num
private lemma sqrt2_pow_six : Real.sqrt 2 ^ 6 = 8 := by
  rw [show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring, sqrt2_pow_two]; norm_num
private lemma sqrt3_pow_two : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sqrt3_pow_three : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, sqrt3_pow_two]

private lemma pentagonR_equilateral : pentagonR (-1 / Real.sqrt 2) = Real.sqrt 3 / Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [pentagonR_def, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1; field_simp [h2]; linarith [sqrt2_pow_two]

private lemma pentagonC_equilateral : pentagonC (-1 / Real.sqrt 2) (Real.sqrt 2) = 0 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [pentagonC_def, show 1 + Real.sqrt 2 * (-1 / Real.sqrt 2) = 0 by field_simp [h2]; ring,
    zero_div]

/-- Area of the degenerate equilateral pentagon at $(-1/\sqrt{2}, \sqrt{2})$:
$|P_{-1/\sqrt{2}}| = \frac{3\sqrt{3}}{2}$. -/
theorem pentagonAreaFun_equilateral :
    pentagonAreaFun (-1 / Real.sqrt 2) (Real.sqrt 2) = 3 * Real.sqrt 3 / 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [pentagonAreaFun_def, pentagonR_equilateral, pentagonC_equilateral]
  field_simp [h2]; ring_nf; rw [sqrt2_pow_two]; ring

/-- The $xx$-inertia moment of the equilateral pentagon at $(-1/\sqrt{2}, \sqrt{2})$:
$I_{xx}(P_{-1/\sqrt{2}}) = \frac{3\sqrt{3}}{8}$. -/
theorem pentagonIxxFun_equilateral :
    pentagonIxxFun (-1 / Real.sqrt 2) (Real.sqrt 2) = 3 * Real.sqrt 3 / 8 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [pentagonIxxFun_def, pentagonR_equilateral, pentagonC_equilateral]
  field_simp [h2]; ring_nf; rw [sqrt2_pow_two, sqrt2_pow_four, sqrt2_pow_six]; ring

/-- The $yy$-inertia moment of the equilateral pentagon at $(-1/\sqrt{2}, \sqrt{2})$:
$I_{yy}(P_{-1/\sqrt{2}}) = \frac{3\sqrt{3}}{8}$. -/
theorem pentagonIyyFun_equilateral :
    pentagonIyyFun (-1 / Real.sqrt 2) (Real.sqrt 2) = 3 * Real.sqrt 3 / 8 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [pentagonIyyFun_def, pentagonR_equilateral, pentagonC_equilateral]
  field_simp [h2]; ring_nf; rw [sqrt2_pow_two, sqrt2_pow_four, sqrt3_pow_three]; ring

/-- Vanishing of the trace functional $t(q, b)$ at the equilateral endpoint
$(-1/\sqrt{2}, \sqrt{2})$. -/
theorem pentagonT_equilateral :
    pentagonT (-1 / Real.sqrt 2) (Real.sqrt 2) = 0 := by
  rw [pentagonT_def, pentagonAreaFun_equilateral, pentagonIxxFun_equilateral,
    pentagonIyyFun_equilateral]
  ring

private noncomputable abbrev eqPt : ℝ × ℝ := (-1 / Real.sqrt 2, Real.sqrt 2)

private lemma hasFDerivAt_fst_eqPt :
    HasFDerivAt (fun v : ℝ × ℝ ↦ v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) eqPt :=
  hasFDerivAt_fst

private lemma hasFDerivAt_snd_eqPt :
    HasFDerivAt (fun v : ℝ × ℝ ↦ v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) eqPt :=
  hasFDerivAt_snd

private lemma hasFDerivAt_pentagonR_equilateral :
    HasFDerivAt (fun v : ℝ × ℝ ↦ pentagonR v.1)
      ((-1 / Real.sqrt 3) • ContinuousLinearMap.fst ℝ ℝ ℝ) eqPt := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hinner : HasFDerivAt (fun v : ℝ × ℝ ↦ 1 + v.1 ^ 2)
      ((2 * (-1 / Real.sqrt 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) eqPt := by
    have h := (hasFDerivAt_const (1 : ℝ) eqPt).add (hasFDerivAt_fst_eqPt.pow 2)
    refine h.congr_fderiv ?_
    ext <;> simp
  have hpos : (1 : ℝ) + (-1 / Real.sqrt 2) ^ 2 ≠ 0 := by positivity
  have hsqrt := (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt eqPt hinner
  refine (hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
    simp [pentagonR_def])).congr_fderiv ?_
  have hr : Real.sqrt (1 + (-1 / Real.sqrt 2) ^ 2) = Real.sqrt 3 / Real.sqrt 2 := by
    simpa [pentagonR_def] using pentagonR_equilateral
  ext
  · simp [hr]; field_simp [h2, h3]
  · simp

private lemma hasFDerivAt_pentagonC_equilateral :
    HasFDerivAt (fun v : ℝ × ℝ ↦ pentagonC v.1 v.2)
      ((2 / Real.sqrt 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-1 / Real.sqrt 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) eqPt := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hnum : HasFDerivAt (fun v : ℝ × ℝ ↦ 1 + v.2 * v.1)
      ((Real.sqrt 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-1 / Real.sqrt 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) eqPt := by
    have h := (hasFDerivAt_const (1 : ℝ) eqPt).add
      (hasFDerivAt_snd_eqPt.mul hasFDerivAt_fst_eqPt)
    refine h.congr_fderiv ?_
    ext <;> simp
  have hr0 : pentagonR eqPt.1 ≠ 0 := (pentagonR_pos _).ne'
  have hinv := (hasDerivAt_inv hr0).comp_hasFDerivAt eqPt hasFDerivAt_pentagonR_equilateral
  have hmul := hnum.mul hinv
  refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
    simp [pentagonC_def, div_eq_mul_inv])).congr_fderiv ?_
  have hnum0 : (1 : ℝ) + Real.sqrt 2 * (-1 / Real.sqrt 2) = 0 := by field_simp [h2]; ring
  ext
  · simp [pentagonR_equilateral, hnum0]; field_simp [h2, h3]; rw [sqrt2_pow_two]
  · simp [pentagonR_equilateral, hnum0]

private lemma hasFDerivAt_area1_equilateral :
    HasFDerivAt (fun v : ℝ × ℝ ↦ pentagonR v.1 / v.2)
      ((-Real.sqrt 6 / 6) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-Real.sqrt 6 / 4) • ContinuousLinearMap.snd ℝ ℝ ℝ) eqPt := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hinv := (hasDerivAt_inv h2).comp_hasFDerivAt eqPt hasFDerivAt_snd_eqPt
  have hmul := hasFDerivAt_pentagonR_equilateral.mul hinv
  refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
    simp [div_eq_mul_inv])).congr_fderiv ?_
  ext
  · simp [pentagonR_equilateral, sqrt_six_eq]; field_simp [h2, h3]; ring_nf
    rw [sqrt2_pow_two, sqrt3_pow_two]; ring
  · simp [pentagonR_equilateral, sqrt_six_eq]; field_simp [h2, h3]; ring_nf
    rw [sqrt2_pow_two]; ring

private lemma hasFDerivAt_area2_equilateral :
    HasFDerivAt (fun v : ℝ × ℝ ↦ v.2 * pentagonR v.1 - v.1 * pentagonC v.1 v.2)
      ((Real.sqrt 6 / 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) eqPt := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h := (hasFDerivAt_snd_eqPt.mul hasFDerivAt_pentagonR_equilateral).sub
    (hasFDerivAt_fst_eqPt.mul hasFDerivAt_pentagonC_equilateral)
  refine h.congr_fderiv ?_
  ext
  · simp [pentagonR_equilateral, pentagonC_equilateral]
    field_simp [h2, h3]; ring_nf; rw [sqrt2_pow_two]; ring
  · simp [pentagonR_equilateral, pentagonC_equilateral, sqrt_six_eq]
    field_simp [h2, h3]; ring_nf; rw [sqrt2_pow_two, sqrt3_pow_two]; ring

private lemma hasFDerivAt_area3_equilateral :
    HasFDerivAt (fun v : ℝ × ℝ ↦ v.2 * pentagonC v.1 v.2)
      ((2 * Real.sqrt 6 / 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-Real.sqrt 6 / 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) eqPt := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h := hasFDerivAt_snd_eqPt.mul hasFDerivAt_pentagonC_equilateral
  refine h.congr_fderiv ?_
  ext
  · simp [pentagonC_equilateral, sqrt_six_eq]; field_simp [h3]; rw [sqrt3_pow_two]
  · simp [pentagonC_equilateral, sqrt_six_eq]; field_simp [h3]; rw [sqrt3_pow_two]

private lemma hasFDerivAt_pentagonC_sq_equilateral :
    HasFDerivAt (fun v : ℝ × ℝ ↦ pentagonC v.1 v.2 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) eqPt := by
  have h := hasFDerivAt_pentagonC_equilateral.pow 2
  refine h.congr_fderiv ?_
  ext <;> simp [pentagonC_equilateral]

/-- Exact Fréchet derivative of `pentagonAreaFun` at $(-1/\sqrt{2}, \sqrt{2})$:
$\frac{\partial}{\partial q}|P| = \frac{\sqrt{6}}{2}$ and
$\frac{\partial}{\partial b}|P| = -\frac{\sqrt{6}}{4}$. -/
theorem hasFDerivAt_pentagonAreaFun_equilateral :
    HasFDerivAt (fun v : ℝ × ℝ ↦ pentagonAreaFun v.1 v.2)
      ((Real.sqrt 6 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-Real.sqrt 6 / 4) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (-1 / Real.sqrt 2, Real.sqrt 2) := by
  have h := (hasFDerivAt_area1_equilateral.add hasFDerivAt_area2_equilateral).add
    hasFDerivAt_area3_equilateral
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
    simp [pentagonAreaFun_def])).congr_fderiv ?_
  ext <;> simp <;> ring

/-- Exact Fréchet derivative of `pentagonIxxFun` at $(-1/\sqrt{2}, \sqrt{2})$:
$\frac{\partial}{\partial q} I_{xx} = \frac{\sqrt{6}}{2}$ and
$\frac{\partial}{\partial b} I_{xx} = -\frac{\sqrt{6}}{8}$. -/
theorem hasFDerivAt_pentagonIxxFun_equilateral :
    HasFDerivAt (fun v : ℝ × ℝ ↦ pentagonIxxFun v.1 v.2)
      ((Real.sqrt 6 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-Real.sqrt 6 / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (-1 / Real.sqrt 2, Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hx1 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.2⁻¹ ^ 2 - v.2⁻¹ * v.1 + v.1 ^ 2)
      ((-3 / Real.sqrt 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-3 / (2 * Real.sqrt 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) eqPt := by
    have hinv : HasFDerivAt (fun v : ℝ × ℝ ↦ v.2⁻¹)
        ((-(Real.sqrt 2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) eqPt :=
      (hasDerivAt_inv h2).comp_hasFDerivAt eqPt hasFDerivAt_snd_eqPt
    have h := ((hinv.pow 2).sub (hinv.mul hasFDerivAt_fst_eqPt)).add (hasFDerivAt_fst_eqPt.pow 2)
    refine h.congr_fderiv ?_
    ext
    · simp; field_simp [h2]; ring
    · simp; field_simp [h2]; ring
  have hx2 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2)
      ((3 / Real.sqrt 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) eqPt := by
    have h := ((hasFDerivAt_fst_eqPt.pow 2).add
      (hasFDerivAt_fst_eqPt.mul hasFDerivAt_snd_eqPt)).add (hasFDerivAt_snd_eqPt.pow 2)
    refine h.congr_fderiv ?_
    ext
    · simp; field_simp [h2]; rw [sqrt2_pow_two]; ring
    · simp; field_simp [h2]; rw [sqrt2_pow_two]; ring
  have hx3 : HasFDerivAt (fun v : ℝ × ℝ ↦ 3 * v.2 ^ 2)
      ((6 * Real.sqrt 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) eqPt := by
    have h := (hasFDerivAt_snd_eqPt.pow 2).const_mul (3 : ℝ)
    refine h.congr_fderiv ?_
    ext <;> simp; ring
  have hsum := (((hasFDerivAt_area1_equilateral.mul hx1).add
    (hasFDerivAt_area2_equilateral.mul hx2)).add
    (hasFDerivAt_area3_equilateral.mul hx3)).const_mul (1 / 6 : ℝ)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
    simp [pentagonIxxFun_def])).congr_fderiv ?_
  ext
  · simp [pentagonR_equilateral, pentagonC_equilateral, sqrt_six_eq]
    field_simp [h2]; ring_nf; rw [sqrt2_pow_two, sqrt2_pow_four]; ring
  · simp [pentagonR_equilateral, pentagonC_equilateral, sqrt_six_eq]
    field_simp [h2]; ring_nf; rw [sqrt2_pow_two, sqrt2_pow_four]; ring

/-- Exact Fréchet derivative of `pentagonIyyFun` at $(-1/\sqrt{2}, \sqrt{2})$:
$\frac{\partial}{\partial q} I_{yy} = -\frac{\sqrt{6}}{8}$ and
$\frac{\partial}{\partial b} I_{yy} = -\frac{\sqrt{6}}{16}$. -/
theorem hasFDerivAt_pentagonIyyFun_equilateral :
    HasFDerivAt (fun v : ℝ × ℝ ↦ pentagonIyyFun v.1 v.2)
      ((-Real.sqrt 6 / 8) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-Real.sqrt 6 / 16) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (-1 / Real.sqrt 2, Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hy1 : HasFDerivAt (fun v : ℝ × ℝ ↦ pentagonR v.1 ^ 2)
      ((-Real.sqrt 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) eqPt := by
    have h := (hasFDerivAt_const (1 : ℝ) eqPt).add (hasFDerivAt_fst_eqPt.pow 2)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
      simp [pentagonR_sq])).congr_fderiv ?_
    ext
    · simp; field_simp [h2]; rw [sqrt2_pow_two]
    · simp
  have hy2 : HasFDerivAt (fun v : ℝ × ℝ ↦
        pentagonR v.1 ^ 2 + pentagonR v.1 * pentagonC v.1 v.2 + pentagonC v.1 v.2 ^ 2)
      ((-1 / Real.sqrt 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) eqPt := by
    have hrc : HasFDerivAt (fun v : ℝ × ℝ ↦ pentagonR v.1 * pentagonC v.1 v.2)
        ((Real.sqrt 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-1 / Real.sqrt 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) eqPt := by
      have h := (hasFDerivAt_const (1 : ℝ) eqPt).add
        (hasFDerivAt_snd_eqPt.mul hasFDerivAt_fst_eqPt)
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
        simp [pentagonR_mul_pentagonC])).congr_fderiv ?_
      ext <;> simp
    have h := (hy1.add hrc).add hasFDerivAt_pentagonC_sq_equilateral
    refine h.congr_fderiv ?_
    ext <;> simp
  have hsum := (((hasFDerivAt_area1_equilateral.mul hy1).add
    (hasFDerivAt_area2_equilateral.mul hy2)).add
    (hasFDerivAt_area3_equilateral.mul hasFDerivAt_pentagonC_sq_equilateral)).const_mul (1 / 6 : ℝ)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
    simp [pentagonIyyFun_def])).congr_fderiv ?_
  ext
  · simp [pentagonR_equilateral, pentagonC_equilateral, sqrt_six_eq]
    field_simp [h2]; ring_nf; rw [sqrt2_pow_two, sqrt3_pow_two]; ring
  · simp [pentagonR_equilateral, pentagonC_equilateral, sqrt_six_eq]
    field_simp [h2]; ring_nf; rw [sqrt2_pow_two, sqrt3_pow_two]; ring

/-- Exact Fréchet derivative of `Papers.«arxiv-2303.17794».pentagonT` at $(-1/\sqrt{2}, \sqrt{2})$:
$\frac{\partial t}{\partial q} = -\frac{9\sqrt{2}}{4}$ and
$\frac{\partial t}{\partial b} = \frac{9\sqrt{2}}{8}$. -/
theorem hasFDerivAt_pentagonT_equilateral :
    HasFDerivAt (fun v : ℝ × ℝ ↦ pentagonT v.1 v.2)
      ((-9 * Real.sqrt 2 / 4) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (9 * Real.sqrt 2 / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (-1 / Real.sqrt 2, Real.sqrt 2) := by
  have h := (hasFDerivAt_pentagonAreaFun_equilateral.pow 2).sub
    (((hasFDerivAt_pentagonIxxFun_equilateral.pow 2).add
      (hasFDerivAt_pentagonIyyFun_equilateral.pow 2)).const_mul (8 : ℝ))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
    simp [pentagonT_def])).congr_fderiv ?_
  ext
  · simp [pentagonAreaFun_equilateral, pentagonIxxFun_equilateral, pentagonIyyFun_equilateral,
      sqrt_six_eq]
    linear_combination -(3 / 4) * Real.sqrt 2 * sqrt3_pow_two
  · simp [pentagonAreaFun_equilateral, pentagonIxxFun_equilateral, pentagonIyyFun_equilateral,
      sqrt_six_eq]
    linear_combination (3 / 8) * Real.sqrt 2 * sqrt3_pow_two

/-- Chain-rule derivative of $q \mapsto t(q, b(q))$ along `criticalCurve` at the
equilateral endpoint $-1/\sqrt{2}$: $\left.\frac{d}{dq}\right|_{-1/\sqrt{2}} t(q, b(q)) =
-9\sqrt{2}$. -/
theorem hasDerivWithinAt_pentagonT_criticalCurve_equilateral :
    HasDerivWithinAt (fun q ↦ pentagonT q (criticalCurve q)) (-9 * Real.sqrt 2)
      (Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) (-1 / Real.sqrt 2) := by
  have hcurve : HasDerivWithinAt (fun q ↦ (q, criticalCurve q)) (1, -6)
      (Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) (-1 / Real.sqrt 2) :=
    (hasDerivWithinAt_id _ _).prodMk hasDerivWithinAt_criticalCurve_neg_inv_sqrt_two
  have hT : HasFDerivAt (fun v : ℝ × ℝ ↦ pentagonT v.1 v.2)
      ((-9 * Real.sqrt 2 / 4) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (9 * Real.sqrt 2 / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (-1 / Real.sqrt 2, criticalCurve (-1 / Real.sqrt 2)) := by
    rw [criticalCurve_neg_inv_sqrt_two]; exact hasFDerivAt_pentagonT_equilateral
  have hcomp := hT.comp_hasDerivWithinAt (-1 / Real.sqrt 2) hcurve
  refine hcomp.congr_deriv ?_
  simp; ring

/-- Strict negativity of $t(q, b(q))$ on a right neighborhood of the equilateral endpoint
$-1/\sqrt{2}$. -/
theorem exists_pentagonT_criticalCurve_neg_near_equilateral :
    ∃ δ > 0, ∀ q ∈ Ioo (-1 / Real.sqrt 2) (-1 / Real.sqrt 2 + δ),
      q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) → pentagonT q (criticalCurve q) < 0 := by
  set q₀ : ℝ := -1 / Real.sqrt 2
  set s : Set ℝ := Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)
  set g : ℝ → ℝ := fun q ↦ pentagonT q (criticalCurve q)
  have hg0 : g q₀ = 0 := by
    simp only [g, q₀, criticalCurve_neg_inv_sqrt_two, pentagonT_equilateral]
  have htend := hasDerivWithinAt_iff_tendsto_slope.mp
    hasDerivWithinAt_pentagonT_criticalCurve_equilateral
  have hneg : (-9 * Real.sqrt 2 : ℝ) < 0 := by
    have h2 : 0 < Real.sqrt 2 := by positivity
    linarith
  have hev : ∀ᶠ q in 𝓝[s \ {q₀}] q₀, slope g q₀ q < 0 :=
    htend.eventually (Iio_mem_nhds hneg)
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun q hq_ioo hq_s ↦ ?_⟩
  have hq_gt : q₀ < q := hq_ioo.1
  have hdist : q ∈ Metric.ball q₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq_gt)]
    linarith [hq_ioo.2]
  have hslope : slope g q₀ q < 0 := hball ⟨hdist, hq_s, ne_of_gt hq_gt⟩
  rw [slope_def_field, hg0, sub_zero] at hslope
  exact ((div_neg_iff.mp hslope).resolve_left fun h ↦ by linarith [h.2]).1

/-! ### 5. Section 4 algebraic errata counterexamples -/

/-- Counterexample to the stray leading minus sign on $b^{-2}$ in the printed formula for
$I_{xx}(P_{q, b})$ in Section 4: at $(0, b(0))$, the actual integral disagrees with the printed
expression. -/
theorem inertiaXX_paper_formula_false :
    ∫ p in criticalPentagonSet 0 (criticalCurve 0), p 0 * p 0 ≠
      (1 / 6) * ((pentagonR 0 / criticalCurve 0) *
          (-(criticalCurve 0)⁻¹ ^ 2 - (criticalCurve 0)⁻¹ * 0 + 0 ^ 2) +
        (criticalCurve 0 * pentagonR 0 - 0 * pentagonC 0 (criticalCurve 0)) *
          (0 ^ 2 + 0 * criticalCurve 0 + criticalCurve 0 ^ 2) +
        (criticalCurve 0 * pentagonC 0 (criticalCurve 0)) * (3 * criticalCurve 0 ^ 2)) := by
  have hq0 : (0 : ℝ) ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) := by
    have h2 : 0 < Real.sqrt 2 := by positivity
    exact ⟨by rw [neg_div]; linarith [div_pos one_pos h2], by positivity⟩
  have hb : 0 < criticalCurve 0 := criticalCurve_pos hq0
  have hq : (0 : ℝ) ∈ Icc (-(criticalCurve 0)⁻¹) (criticalCurve 0) :=
    mem_Icc_of_mem_criticalCurve_domain hq0
  rw [inertiaXX_criticalPentagonSet hb hq]
  have hr : 0 < pentagonR 0 := pentagonR_pos 0
  have hdiff : 0 < (1 / 3 : ℝ) * (pentagonR 0 / criticalCurve 0) * (criticalCurve 0)⁻¹ ^ 2 := by
    positivity
  intro heq
  linarith

/-- Counterexample to the printed partial derivative $\frac{\partial}{\partial b} I_{xx}(P_q) =
-\frac{\sqrt{6}}{4}$ at $(-1/\sqrt{2}, \sqrt{2})$ in Section 4 (the exact value is
$-\frac{\sqrt{6}}{8}$). -/
theorem deriv_pentagonIxxFun_snd_equilateral_paper_formula_false :
    deriv (fun b ↦ pentagonIxxFun (-1 / Real.sqrt 2) b) (Real.sqrt 2) ≠ -Real.sqrt 6 / 4 := by
  have hpath : HasDerivAt (fun b : ℝ ↦ (-1 / Real.sqrt 2, b)) (0, 1) (Real.sqrt 2) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hd : HasDerivAt (fun b ↦ pentagonIxxFun (-1 / Real.sqrt 2) b)
      (-Real.sqrt 6 / 8) (Real.sqrt 2) := by
    have hcomp := hasFDerivAt_pentagonIxxFun_equilateral.comp_hasDerivAt (Real.sqrt 2) hpath
    refine hcomp.congr_deriv ?_
    simp
  rw [hd.deriv]
  have h6 : 0 < Real.sqrt 6 := by positivity
  intro heq
  linarith

end Papers.arxiv_2303_17794
