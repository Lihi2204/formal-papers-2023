module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cella, Ryan Martin,
   "Possibility-theoretic statistical inference offers performance and probativeness
   assurances", arXiv:2304.05740, https://arxiv.org/abs/2304.05740, DOI:
   https://doi.org/10.1016/j.ijar.2023.109060. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05740.LikelihoodIM
public import PaperLib.Probability.Distributions.BivariateGaussian.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Bivariate Normal Correlation Inferential Model (Section 5.3)

Formalization of Section 5.3 of Cella and Martin,
*Possibility-theoretic statistical inference offers performance and probativeness assurances*
(`arXiv:2304.05740`):

1. **Canonical i.i.d. model on $\rho \in [-1, 1]$ and sufficient statistics**: `bivNormModel`,
   `bivNormS11`, `bivNormS22`, `bivNormS12`, and Cauchy–Schwarz (`bivNormS12_sq_le`).
2. **Correlation likelihood and product density**: `bivNormLikelihood`,
   `bivNormSampleLikelihood`, `bivNormLikelihood_pos`,
   `bivNormLikelihood_le_rpow`, and `prod_bivariateStdGaussianPDF_eq`.
3. **Global MLE existence on $[-1, 1]$**: `exists_isMLE_bivNorm_of_pos`, `exists_isMLE_bivNorm`,
   `bivNormMLE`, and unconditional `isMLE_bivNormMLE` for all $n \in \mathbb{N}$ and all samples
   $y$.
4. **Almost-sure sample-regime laws, possibility contour, and strong validity**:
   `bivNormModel_ae_quadSum_pos`, `bivNormModel_ae_strict_cs`, `bivNormRelLikelihood`,
   `bivNormContour`, `isPossibilityContour_bivNormContour`, `aemeasurable_bivNormRelLikelihood`,
   `isStronglyCalibratedContour_bivNormContour`, and `bivNormContour_strong_validity` for all
   $n \in \mathbb{N}$ over $\rho \in [-1, 1]$.
5. **Efron $n = 15$ witness**: `efronSampleWitness`, `efronSampleWitness_strict_cs`,
   `efronSampleWitness_isMLE`, `efronSampleWitness_mle_mem_Ioo`, and
   `efronSampleWitness_isPossibilityContour`.

## Source correspondence

- `extended3.tex` Section 5.3 (lines 740–758; Efron $n = 15$ sample size at line 749, Figure 4).

## Formalization Notes

- The parameter space of `bivNormModel n` is the full closed correlation interval
  $\rho \in [-1, 1]$ (`↥(Icc (-1 : ℝ) 1)`), matching `extended3.tex` line 743. At the singular
  correlation boundaries $\rho = \pm 1$, `bivariateStdNormal (±1)` is concentrated on the
  diagonal/antidiagonal lines $\{p_1 = \pm p_2\}$, where `bivNormSampleLikelihood` evaluates to
  $0$ on non-degenerate samples ($s_{11} + s_{22} - 2 |s_{12}| > 0$) and to the exact boundary
  Dirac indicator on non-zero collinear samples ($y_{1,i} = \pm y_{2,i}$ with $y \ne 0$).
- Because Efron's 15 raw `(LSAT, GPA)` pairs are not tabulated in `extended3.tex` line 749,
  `efronSampleWitness` provides a concrete synthetic non-collinear $n = 15$ witness demonstrating
  non-vacuity of the interior MLE and possibility contour properties.
-/

public section

namespace Papers.arxiv_2304_05740

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal

section ModelAndSufficientStatistics

/-- Canonical i.i.d. model for $n$ pairs from `bivariateStdNormal ρ.1` over $\rho \in [-1, 1]$
(Section 5.3, line 743). -/
noncomputable def bivNormModel (n : ℕ) (ρ : ↥(Icc (-1 : ℝ) 1)) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun _ : Fin n ↦ bivariateStdNormal ρ.1

/-- Definitional unfolding of `bivNormModel`. -/
lemma bivNormModel_def (n : ℕ) :
    bivNormModel n = fun ρ ↦ Measure.pi fun _ : Fin n ↦ bivariateStdNormal ρ.1 := by rfl

/-- Evaluation of `bivNormModel`. -/
@[simp] lemma bivNormModel_apply (n : ℕ) (ρ : ↥(Icc (-1 : ℝ) 1)) :
    bivNormModel n ρ = Measure.pi fun _ : Fin n ↦ bivariateStdNormal ρ.1 := by rfl

/-- `bivNormModel n ρ` is a probability measure. -/
instance instIsProbabilityMeasureBivNormModel (n : ℕ) (ρ : ↥(Icc (-1 : ℝ) 1)) :
    IsProbabilityMeasure (bivNormModel n ρ) := by rw [bivNormModel_apply]; infer_instance

/-- First sample sum of squares $s_{11}(y) = \sum_{i=1}^n y_{1,i}^2$. -/
def bivNormS11 {n : ℕ} (y : Fin n → ℝ × ℝ) : ℝ := ∑ i : Fin n, (y i).1 ^ 2

/-- Definitional unfolding of `bivNormS11`. -/
lemma bivNormS11_def (n : ℕ) :
    (bivNormS11 : (Fin n → ℝ × ℝ) → ℝ) = fun y ↦ ∑ i : Fin n, (y i).1 ^ 2 := by rfl

/-- Evaluation of `bivNormS11`. -/
@[simp] lemma bivNormS11_apply {n : ℕ} (y : Fin n → ℝ × ℝ) :
    bivNormS11 y = ∑ i : Fin n, (y i).1 ^ 2 := by rfl

/-- Second sample sum of squares $s_{22}(y) = \sum_{i=1}^n y_{2,i}^2$. -/
def bivNormS22 {n : ℕ} (y : Fin n → ℝ × ℝ) : ℝ := ∑ i : Fin n, (y i).2 ^ 2

/-- Definitional unfolding of `bivNormS22`. -/
lemma bivNormS22_def (n : ℕ) :
    (bivNormS22 : (Fin n → ℝ × ℝ) → ℝ) = fun y ↦ ∑ i : Fin n, (y i).2 ^ 2 := by rfl

/-- Evaluation of `bivNormS22`. -/
@[simp] lemma bivNormS22_apply {n : ℕ} (y : Fin n → ℝ × ℝ) :
    bivNormS22 y = ∑ i : Fin n, (y i).2 ^ 2 := by rfl

/-- Sample cross-product sum $s_{12}(y) = \sum_{i=1}^n y_{1,i} y_{2,i}$. -/
def bivNormS12 {n : ℕ} (y : Fin n → ℝ × ℝ) : ℝ := ∑ i : Fin n, (y i).1 * (y i).2

/-- Definitional unfolding of `bivNormS12`. -/
lemma bivNormS12_def (n : ℕ) :
    (bivNormS12 : (Fin n → ℝ × ℝ) → ℝ) = fun y ↦ ∑ i : Fin n, (y i).1 * (y i).2 := by rfl

/-- Evaluation of `bivNormS12`. -/
@[simp] lemma bivNormS12_apply {n : ℕ} (y : Fin n → ℝ × ℝ) :
    bivNormS12 y = ∑ i : Fin n, (y i).1 * (y i).2 := by rfl

/-- Nonnegativity of $s_{11}(y)$. -/
lemma bivNormS11_nonneg {n : ℕ} (y : Fin n → ℝ × ℝ) : 0 ≤ bivNormS11 y :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i).1

/-- Nonnegativity of $s_{22}(y)$. -/
lemma bivNormS22_nonneg {n : ℕ} (y : Fin n → ℝ × ℝ) : 0 ≤ bivNormS22 y :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i).2

/-- Sample Cauchy–Schwarz inequality $s_{12}(y)^2 \le s_{11}(y) s_{22}(y)$. -/
theorem bivNormS12_sq_le {n : ℕ} (y : Fin n → ℝ × ℝ) :
    bivNormS12 y ^ 2 ≤ bivNormS11 y * bivNormS22 y :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ (y i).1) (fun i ↦ (y i).2)

private lemma bivNormS11_add_S22_sub_two_S12 {n : ℕ} (y : Fin n → ℝ × ℝ) :
    bivNormS11 y + bivNormS22 y - 2 * bivNormS12 y =
      ∑ i : Fin n, ((y i).1 - (y i).2) ^ 2 := by
  have hexp : ∀ i : Fin n, ((y i).1 - (y i).2) ^ 2 =
      (y i).1 ^ 2 + (y i).2 ^ 2 - 2 * ((y i).1 * (y i).2) := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

private lemma bivNormS11_add_S22_add_two_S12 {n : ℕ} (y : Fin n → ℝ × ℝ) :
    bivNormS11 y + bivNormS22 y + 2 * bivNormS12 y =
      ∑ i : Fin n, ((y i).1 + (y i).2) ^ 2 := by
  have hexp : ∀ i : Fin n, ((y i).1 + (y i).2) ^ 2 =
      (y i).1 ^ 2 + (y i).2 ^ 2 + 2 * ((y i).1 * (y i).2) := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

private lemma bivNormQuadSum_pos_of_witness {n : ℕ} {y : Fin n → ℝ × ℝ} {i₀ i₁ : Fin n}
    (hsub : (y i₀).1 ≠ (y i₀).2) (hadd : (y i₁).1 ≠ -(y i₁).2) :
    0 < bivNormS11 y + bivNormS22 y - 2 * |bivNormS12 y| := by
  have h1 : 0 < bivNormS11 y + bivNormS22 y - 2 * bivNormS12 y := by
    rw [bivNormS11_add_S22_sub_two_S12]
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hsub))
      (Finset.single_le_sum (f := fun i ↦ ((y i).1 - (y i).2) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have h2 : 0 < bivNormS11 y + bivNormS22 y + 2 * bivNormS12 y := by
    rw [bivNormS11_add_S22_add_two_S12]
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (by intro heq; apply hadd; linarith))
      (Finset.single_le_sum (f := fun i ↦ ((y i).1 + (y i).2) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₁))
  rcases le_or_gt 0 (bivNormS12 y) with hs | hs
  · rw [abs_of_nonneg hs]; exact h1
  · rw [abs_of_neg hs]; linarith

/-- Borel measurability of `bivNormS11`. -/
@[fun_prop] lemma measurable_bivNormS11 (n : ℕ) : Measurable (bivNormS11 (n := n)) := by
  rw [bivNormS11_def]; exact (by fun_prop : Continuous _).measurable

/-- Borel measurability of `bivNormS22`. -/
@[fun_prop] lemma measurable_bivNormS22 (n : ℕ) : Measurable (bivNormS22 (n := n)) := by
  rw [bivNormS22_def]; exact (by fun_prop : Continuous _).measurable

/-- Borel measurability of `bivNormS12`. -/
@[fun_prop] lemma measurable_bivNormS12 (n : ℕ) : Measurable (bivNormS12 (n := n)) := by
  rw [bivNormS12_def]; exact (by fun_prop : Continuous _).measurable

end ModelAndSufficientStatistics

section LikelihoodAndDensity

/-- Bivariate normal correlation likelihood formula for $n$ standardized pairs (Section 5.3,
line 743). -/
noncomputable def bivNormLikelihood (n : ℕ) (s11 s22 s12 ρ : ℝ) : ℝ :=
  (1 - ρ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-(s11 - 2 * ρ * s12 + s22) / (2 * (1 - ρ ^ 2)))

/-- Definitional unfolding of `bivNormLikelihood`. -/
lemma bivNormLikelihood_def (n : ℕ) (s11 s22 s12 : ℝ) :
    bivNormLikelihood n s11 s22 s12 = fun ρ ↦
      (1 - ρ ^ 2) ^ (-(n : ℝ) / 2) *
        Real.exp (-(s11 - 2 * ρ * s12 + s22) / (2 * (1 - ρ ^ 2))) := by rfl

/-- Evaluation of `bivNormLikelihood`. -/
@[simp] lemma bivNormLikelihood_apply (n : ℕ) (s11 s22 s12 ρ : ℝ) :
    bivNormLikelihood n s11 s22 s12 ρ =
      (1 - ρ ^ 2) ^ (-(n : ℝ) / 2) *
        Real.exp (-(s11 - 2 * ρ * s12 + s22) / (2 * (1 - ρ ^ 2))) := by rfl

/-- Sample-indexed bivariate normal correlation likelihood extended to all $\rho \in [-1, 1]$:
matches `bivNormLikelihood` on $(-1, 1)$ and $0$ at $\rho = \pm 1$ on non-degenerate samples
($s_{11} + s_{22} - 2|s_{12}| > 0$), and uses the exact singular boundary indicator on collinear
or degenerate samples. -/
noncomputable def bivNormSampleLikelihood (n : ℕ) (y : Fin n → ℝ × ℝ)
    (ρ : ↥(Icc (-1 : ℝ) 1)) : ℝ := by
  classical
  exact if n = 0 then 1
    else if 0 < bivNormS11 y + bivNormS22 y - 2 * |bivNormS12 y| then
      if ρ.1 ∈ Ioo (-1 : ℝ) 1 then
        bivNormLikelihood n (bivNormS11 y) (bivNormS22 y) (bivNormS12 y) ρ.1
      else 0
    else if (∀ i : Fin n, (y i).1 = (y i).2) ∧ ∃ i : Fin n, (y i).1 ≠ 0 then
      if ρ.1 = 1 then 1 else 0
    else if (∀ i : Fin n, (y i).1 = -(y i).2) ∧ ∃ i : Fin n, (y i).1 ≠ 0 then
      if ρ.1 = -1 then 1 else 0
    else if |ρ.1| = 1 then 1 else 0

/-- Definitional unfolding of `bivNormSampleLikelihood`. -/
lemma bivNormSampleLikelihood_def (n : ℕ) (y : Fin n → ℝ × ℝ) (ρ : ↥(Icc (-1 : ℝ) 1)) :
    bivNormSampleLikelihood n y ρ = (by
      classical
      exact if n = 0 then 1
        else if 0 < bivNormS11 y + bivNormS22 y - 2 * |bivNormS12 y| then
          if ρ.1 ∈ Ioo (-1 : ℝ) 1 then
            bivNormLikelihood n (bivNormS11 y) (bivNormS22 y) (bivNormS12 y) ρ.1
          else 0
        else if (∀ i : Fin n, (y i).1 = (y i).2) ∧ ∃ i : Fin n, (y i).1 ≠ 0 then
          if ρ.1 = 1 then 1 else 0
        else if (∀ i : Fin n, (y i).1 = -(y i).2) ∧ ∃ i : Fin n, (y i).1 ≠ 0 then
          if ρ.1 = -1 then 1 else 0
        else if |ρ.1| = 1 then 1 else 0) := by rfl

/-- Evaluation of `bivNormSampleLikelihood` when $n = 0$. -/
@[simp] lemma bivNormSampleLikelihood_zero (y : Fin 0 → ℝ × ℝ) (ρ : ↥(Icc (-1 : ℝ) 1)) :
    bivNormSampleLikelihood 0 y ρ = 1 := by
  classical rw [bivNormSampleLikelihood, ite_eq_left rfl]

/-- Evaluation of `bivNormSampleLikelihood` on non-degenerate samples for $\rho \in (-1, 1)$. -/
lemma bivNormSampleLikelihood_of_pos {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ × ℝ}
    (hpos : 0 < bivNormS11 y + bivNormS22 y - 2 * |bivNormS12 y|) {ρ : ↥(Icc (-1 : ℝ) 1)}
    (hρ : ρ.1 ∈ Ioo (-1 : ℝ) 1) :
    bivNormSampleLikelihood n y ρ =
      bivNormLikelihood n (bivNormS11 y) (bivNormS22 y) (bivNormS12 y) ρ.1 := by
  classical
  rw [bivNormSampleLikelihood, ite_eq_right hn.ne', ite_eq_left hpos, ite_eq_left hρ]

/-- Evaluation of `bivNormSampleLikelihood` on non-degenerate samples at $\rho = \pm 1$. -/
lemma bivNormSampleLikelihood_of_pos_boundary {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ × ℝ}
    (hpos : 0 < bivNormS11 y + bivNormS22 y - 2 * |bivNormS12 y|) {ρ : ↥(Icc (-1 : ℝ) 1)}
    (hρ : ρ.1 ∉ Ioo (-1 : ℝ) 1) :
    bivNormSampleLikelihood n y ρ = 0 := by
  classical
  rw [bivNormSampleLikelihood, ite_eq_right hn.ne', ite_eq_left hpos, ite_eq_right hρ]

private lemma bivNormQuadForm_nonneg {s11 s22 s12 ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (hs11 : 0 ≤ s11) (hs22 : 0 ≤ s22) (hcs : s12 ^ 2 ≤ s11 * s22) :
    0 ≤ s11 - 2 * ρ * s12 + s22 := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  rcases hs11.lt_or_eq with hs11_pos | rfl
  · have hid : s11 * (s11 - 2 * ρ * s12 + s22) =
        (s11 - ρ * s12) ^ 2 + (1 - ρ ^ 2) * s12 ^ 2 + (s11 * s22 - s12 ^ 2) := by ring
    exact nonneg_of_mul_nonneg_right
      (hid ▸ by nlinarith [sq_nonneg (s11 - ρ * s12), sq_nonneg s12]) hs11_pos
  · have hs12_zero : s12 = 0 := by nlinarith [sq_nonneg s12]
    rw [hs12_zero]; linarith

/-- Strict positivity $L_y(\rho) > 0$ on $\rho \in (-1, 1)$. -/
theorem bivNormLikelihood_pos (n : ℕ) {s11 s22 s12 ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    0 < bivNormLikelihood n s11 s22 s12 ρ := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  rw [bivNormLikelihood_apply]
  exact mul_pos (Real.rpow_pos_of_pos h1ρ _) (Real.exp_pos _)

/-- Upper bound $L_y(\rho) \le (1 - \rho^2)^{-n/2}$ on $(-1, 1)$ under Cauchy–Schwarz. -/
theorem bivNormLikelihood_le_rpow (n : ℕ) {s11 s22 s12 ρ : ℝ} (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (hs11 : 0 ≤ s11) (hs22 : 0 ≤ s22) (hcs : s12 ^ 2 ≤ s11 * s22) :
    bivNormLikelihood n s11 s22 s12 ρ ≤ (1 - ρ ^ 2) ^ (-(n : ℝ) / 2) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hexp_nonpos : -(s11 - 2 * ρ * s12 + s22) / (2 * (1 - ρ ^ 2)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (bivNormQuadForm_nonneg hρ hs11 hs22 hcs))
      (by linarith)
  rw [bivNormLikelihood_apply]
  exact mul_le_of_le_one_right (Real.rpow_pos_of_pos h1ρ _).le
    (Real.exp_le_one_iff.mpr hexp_nonpos)

/-- Exact factorization of the product of $n$ standard bivariate normal densities as
$(2\pi)^{-n} L_y(\rho)$ for $\rho \in (-1, 1)$. -/
theorem prod_bivariateStdGaussianPDF_eq (n : ℕ) (y : Fin n → ℝ × ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    ∏ i : Fin n, bivariateStdGaussianPDF (y i).1 (y i).2 ρ =
      (2 * Real.pi) ^ (-(n : ℝ)) *
        bivNormLikelihood n (bivNormS11 y) (bivNormS22 y) (bivNormS12 y) ρ := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have h2π : 0 < 2 * Real.pi := by positivity
  simp_rw [bivariateStdGaussianPDF_of_abs_lt_one (abs_lt.mpr hρ), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  rw [bivNormLikelihood_apply]
  have hconst : ((2 * Real.pi * √(1 - ρ ^ 2))⁻¹) ^ n =
      (2 * Real.pi) ^ (-(n : ℝ)) * (1 - ρ ^ 2) ^ (-(n : ℝ) / 2) := by
    rw [mul_inv, mul_pow, ← Real.rpow_natCast (2 * Real.pi)⁻¹,
      Real.inv_rpow h2π.le, ← Real.rpow_neg h2π.le]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1ρ.le, ← Real.rpow_natCast, ← Real.rpow_mul h1ρ.le]
    congr 1; ring
  have hexp : (∑ i : Fin n,
      -((y i).1 ^ 2 - 2 * ρ * (y i).1 * (y i).2 + (y i).2 ^ 2) / (2 * (1 - ρ ^ 2))) =
      -(bivNormS11 y - 2 * ρ * bivNormS12 y + bivNormS22 y) / (2 * (1 - ρ ^ 2)) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    congr 1
    rw [bivNormS11_apply, bivNormS12_apply, bivNormS22_apply]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc (2 * ρ), ← Finset.mul_sum]
  rw [hconst, hexp, mul_assoc]

/-- Continuity of `bivNormLikelihood n s11 s22 s12` on `Ioo (-1 : ℝ) 1`. -/
lemma continuousOn_bivNormLikelihood (n : ℕ) (s11 s22 s12 : ℝ) :
    ContinuousOn (bivNormLikelihood n s11 s22 s12) (Ioo (-1 : ℝ) 1) := by
  rw [bivNormLikelihood_def]
  exact ContinuousOn.mul
    (ContinuousOn.rpow_const (by fun_prop) fun ρ hρ ↦ Or.inl (by nlinarith [hρ.1, hρ.2]))
    (Real.continuous_exp.comp_continuousOn
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun ρ hρ ↦ by nlinarith [hρ.1, hρ.2]))

/-- Measurability of `Y ↦ bivNormSampleLikelihood n Y ρ` for fixed $\rho \in [-1, 1]$. -/
@[fun_prop] lemma measurable_bivNormSampleLikelihood (n : ℕ) (ρ : ↥(Icc (-1 : ℝ) 1)) :
    Measurable fun Y : Fin n → ℝ × ℝ ↦ bivNormSampleLikelihood n Y ρ := by
  classical
  have hS1 : MeasurableSet {Y : Fin n → ℝ × ℝ |
      0 < bivNormS11 Y + bivNormS22 Y - 2 * |bivNormS12 Y|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hS2 : MeasurableSet {Y : Fin n → ℝ × ℝ |
      (∀ i : Fin n, (Y i).1 = (Y i).2) ∧ ∃ i : Fin n, (Y i).1 ≠ 0} := by
    rw [show {Y : Fin n → ℝ × ℝ |
        (∀ i : Fin n, (Y i).1 = (Y i).2) ∧ ∃ i : Fin n, (Y i).1 ≠ 0} =
      (⋂ i : Fin n, {Y : Fin n → ℝ × ℝ | (Y i).1 = (Y i).2}) ∩
        (⋃ i : Fin n, {Y : Fin n → ℝ × ℝ | (Y i).1 = 0}ᶜ) by ext Y; simp]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
      (f := fun Y : Fin n → ℝ × ℝ ↦ (Y i).1) (g := fun Y ↦ (Y i).2)
      (by fun_prop) (by fun_prop)).inter
      (MeasurableSet.iUnion fun i ↦ (measurableSet_eq_fun
        (f := fun Y : Fin n → ℝ × ℝ ↦ (Y i).1) (g := fun _ ↦ (0 : ℝ))
        (by fun_prop) measurable_const).compl)
  have hS3 : MeasurableSet {Y : Fin n → ℝ × ℝ |
      (∀ i : Fin n, (Y i).1 = -(Y i).2) ∧ ∃ i : Fin n, (Y i).1 ≠ 0} := by
    rw [show {Y : Fin n → ℝ × ℝ |
        (∀ i : Fin n, (Y i).1 = -(Y i).2) ∧ ∃ i : Fin n, (Y i).1 ≠ 0} =
      (⋂ i : Fin n, {Y : Fin n → ℝ × ℝ | (Y i).1 = -(Y i).2}) ∩
        (⋃ i : Fin n, {Y : Fin n → ℝ × ℝ | (Y i).1 = 0}ᶜ) by ext Y; simp]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
      (f := fun Y : Fin n → ℝ × ℝ ↦ (Y i).1) (g := fun Y ↦ -(Y i).2)
      (by fun_prop) (by fun_prop)).inter
      (MeasurableSet.iUnion fun i ↦ (measurableSet_eq_fun
        (f := fun Y : Fin n → ℝ × ℝ ↦ (Y i).1) (g := fun _ ↦ (0 : ℝ))
        (by fun_prop) measurable_const).compl)
  have hb1 : Measurable (fun Y : Fin n → ℝ × ℝ ↦
      if ρ.1 ∈ Ioo (-1 : ℝ) 1 then
        bivNormLikelihood n (bivNormS11 Y) (bivNormS22 Y) (bivNormS12 Y) ρ.1
      else 0) := by
    by_cases hρ : ρ.1 ∈ Ioo (-1 : ℝ) 1
    · simp_rw [ite_eq_left hρ, bivNormLikelihood_apply]; fun_prop
    · simp_rw [ite_eq_right hρ]; exact measurable_const
  by_cases hn : n = 0
  · simp_rw [bivNormSampleLikelihood, ite_eq_left hn]; exact measurable_const
  · simp_rw [bivNormSampleLikelihood, ite_eq_right hn]
    exact Measurable.ite hS1 hb1
      (Measurable.ite hS2 measurable_const (Measurable.ite hS3 measurable_const measurable_const))

end LikelihoodAndDensity

section MLEExistence

private lemma strict_quad_lower_bound {s11 s22 s12 : ℝ} (hs11 : 0 ≤ s11) (hs22 : 0 ≤ s22)
    (hcs : s12 ^ 2 < s11 * s22) : 0 < s11 + s22 - 2 * |s12| := by
  have hsum_pos : 0 < s11 + s22 := by nlinarith [sq_nonneg s12]
  have hid : (s11 + s22) ^ 2 - (2 * |s12|) ^ 2 =
      (s11 - s22) ^ 2 + 4 * (s11 * s22 - s12 ^ 2) := by rw [mul_pow, sq_abs]; ring
  have hsq : (2 * |s12|) ^ 2 < (s11 + s22) ^ 2 := by nlinarith [sq_nonneg (s11 - s22)]
  nlinarith [abs_nonneg s12]

private lemma bivNormLikelihood_tail_bound (n : ℕ) {s11 s22 s12 ρ : ℝ}
    (hc : 0 < s11 + s22 - 2 * |s12|) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    bivNormLikelihood n s11 s22 s12 ρ ≤
      (((n + 1).factorial : ℝ) * (2 / (s11 + s22 - 2 * |s12|)) ^ (n + 1)) * (1 - ρ ^ 2) := by
  set c : ℝ := s11 + s22 - 2 * |s12|
  set t : ℝ := 1 - ρ ^ 2
  have ht_pos : 0 < t := by nlinarith [hρ.1, hρ.2]
  have ht_le : t ≤ 1 := by nlinarith [sq_nonneg ρ]
  have hquad : c ≤ s11 - 2 * ρ * s12 + s22 := by
    have habs : ρ * s12 ≤ |s12| := (le_abs_self _).trans <| by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (abs_lt.mpr hρ).le (abs_nonneg s12)).trans_eq
        (one_mul _)
    dsimp [c]; linarith
  have hexp_le : Real.exp (-(s11 - 2 * ρ * s12 + s22) / (2 * t)) ≤ Real.exp (-c / (2 * t)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hquad) (by linarith))
  have hu : 0 < c / (2 * t) := by positivity
  have hexp_inv : Real.exp (-c / (2 * t)) ≤
      (((n + 1).factorial : ℝ) * (2 / c) ^ (n + 1)) * t ^ (n + 1) := by
    rw [show -c / (2 * t) = -(c / (2 * t)) by ring, Real.exp_neg]
    refine (inv_anti₀ (div_pos (pow_pos hu (n + 1)) (by positivity))
      (Real.pow_div_factorial_le_exp (c / (2 * t)) hu.le (n + 1))).trans_eq ?_
    rw [div_pow, div_pow, mul_pow]; field_simp [hc.ne', ht_pos.ne']
  have hrpow_le : t ^ (-(n : ℝ) / 2) ≤ (t ^ n)⁻¹ := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le (by linarith : -(n : ℝ) ≤ -(n : ℝ) / 2)
    rwa [Real.rpow_neg ht_pos.le, Real.rpow_natCast] at h1
  have hprod : bivNormLikelihood n s11 s22 s12 ρ ≤
      (t ^ n)⁻¹ * ((((n + 1).factorial : ℝ) * (2 / c) ^ (n + 1)) * t ^ (n + 1)) := by
    rw [bivNormLikelihood_apply]
    exact mul_le_mul hrpow_le (hexp_le.trans hexp_inv) (Real.exp_pos _).le (by positivity)
  refine hprod.trans_eq ?_
  rw [pow_succ t n]; field_simp [ht_pos.ne']

/-- Existence of a global MLE $\hat{\rho} \in (-1, 1)$ whenever
$s_{11} + s_{22} - 2|s_{12}| > 0$. -/
theorem exists_isMLE_bivNorm_of_pos (n : ℕ) {s11 s22 s12 : ℝ}
    (hc : 0 < s11 + s22 - 2 * |s12|) :
    ∃ ρhat : ↥(Ioo (-1 : ℝ) 1),
      ∀ ρ : ↥(Ioo (-1 : ℝ) 1),
        bivNormLikelihood n s11 s22 s12 ρ.1 ≤ bivNormLikelihood n s11 s22 s12 ρhat.1 := by
  set c : ℝ := s11 + s22 - 2 * |s12|
  set M : ℝ := ((n + 1).factorial : ℝ) * (2 / c) ^ (n + 1)
  have hM : 0 < M := by positivity
  set L0 : ℝ := bivNormLikelihood n s11 s22 s12 0
  have hL0 : 0 < L0 := bivNormLikelihood_pos n (by norm_num)
  set δ : ℝ := min (1 / 2 : ℝ) (L0 / (2 * M))
  set r : ℝ := 1 - δ / 2
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hr_pos : 0 < r := by dsimp [r]; linarith [min_le_left (1 / 2 : ℝ) (L0 / (2 * M))]
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  have hsub : Icc (-r) r ⊆ Ioo (-1 : ℝ) 1 := fun ρ hρ ↦ ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
  obtain ⟨ρhat, hρhat_mem, hρhat_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0_mem⟩
    ((continuousOn_bivNormLikelihood n s11 s22 s12).mono hsub)
  refine ⟨⟨ρhat, hsub hρhat_mem⟩, fun ρ ↦ ?_⟩
  by_cases hmem : ρ.1 ∈ Icc (-r) r
  · exact hρhat_max hmem
  · have hlt_r : r < |ρ.1| := by by_contra! hle; exact hmem (abs_le.mp hle)
    have hsq_gt : r ^ 2 < ρ.1 ^ 2 := by rw [← sq_abs ρ.1]; nlinarith
    have hr_bound : 1 - r ^ 2 ≤ δ := by dsimp [r]; nlinarith [sq_nonneg δ]
    have hM_lt : M * (1 - ρ.1 ^ 2) < L0 := by
      have h1 : M * (1 - ρ.1 ^ 2) ≤ M * δ := mul_le_mul_of_nonneg_left (by linarith) hM.le
      have h2 : M * δ ≤ L0 / 2 :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le).trans_eq (by field_simp)
      linarith
    exact ((bivNormLikelihood_tail_bound n hc ρ.2).trans hM_lt.le).trans (hρhat_max h0_mem)

/-- Existence of a global MLE $\hat{\rho} \in (-1, 1)$ for non-collinear sufficient
statistics ($s_{11}, s_{22} \ge 0$ and $s_{12}^2 < s_{11} s_{22}$). -/
theorem exists_isMLE_bivNorm (n : ℕ) {s11 s22 s12 : ℝ} (hs11 : 0 ≤ s11) (hs22 : 0 ≤ s22)
    (hcs : s12 ^ 2 < s11 * s22) :
    ∃ ρhat : ↥(Ioo (-1 : ℝ) 1),
      ∀ ρ : ↥(Ioo (-1 : ℝ) 1),
        bivNormLikelihood n s11 s22 s12 ρ.1 ≤ bivNormLikelihood n s11 s22 s12 ρhat.1 :=
  exists_isMLE_bivNorm_of_pos n (strict_quad_lower_bound hs11 hs22 hcs)

/-- Concrete MLE $\hat{\rho}_y \in [-1, 1]$ defined for every $n \in \mathbb{N}$ and every
sample $y : \mathrm{Fin}\, n \to \mathbb{R} \times \mathbb{R}$. -/
noncomputable def bivNormMLE (n : ℕ) (y : Fin n → ℝ × ℝ) : ↥(Icc (-1 : ℝ) 1) := by
  classical
  exact if n = 0 then ⟨0, by norm_num⟩
    else if hpos : 0 < bivNormS11 y + bivNormS22 y - 2 * |bivNormS12 y| then
      let ρhat := Classical.choose (exists_isMLE_bivNorm_of_pos n hpos)
      ⟨ρhat.1, Ioo_subset_Icc_self ρhat.2⟩
    else if (∀ i : Fin n, (y i).1 = (y i).2) ∧ ∃ i : Fin n, (y i).1 ≠ 0 then
      ⟨1, by norm_num⟩
    else if (∀ i : Fin n, (y i).1 = -(y i).2) ∧ ∃ i : Fin n, (y i).1 ≠ 0 then
      ⟨-1, by norm_num⟩
    else ⟨1, by norm_num⟩

/-- Definitional unfolding of `bivNormMLE`. -/
lemma bivNormMLE_def (n : ℕ) (y : Fin n → ℝ × ℝ) :
    bivNormMLE n y = (by
      classical
      exact if n = 0 then ⟨0, by norm_num⟩
        else if hpos : 0 < bivNormS11 y + bivNormS22 y - 2 * |bivNormS12 y| then
          let ρhat := Classical.choose (exists_isMLE_bivNorm_of_pos n hpos)
          ⟨ρhat.1, Ioo_subset_Icc_self ρhat.2⟩
        else if (∀ i : Fin n, (y i).1 = (y i).2) ∧ ∃ i : Fin n, (y i).1 ≠ 0 then
          ⟨1, by norm_num⟩
        else if (∀ i : Fin n, (y i).1 = -(y i).2) ∧ ∃ i : Fin n, (y i).1 ≠ 0 then
          ⟨-1, by norm_num⟩
        else ⟨1, by norm_num⟩) := by rfl

/-- Characterization of `bivNormMLE` on non-degenerate positive samples: its value lies in
$(-1, 1)$ and coincides with `Classical.choose (exists_isMLE_bivNorm_of_pos n hpos)`. -/
lemma bivNormMLE_of_pos {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ × ℝ}
    (hpos : 0 < bivNormS11 y + bivNormS22 y - 2 * |bivNormS12 y|) :
    let ρhat := Classical.choose (exists_isMLE_bivNorm_of_pos n hpos)
    bivNormMLE n y = ⟨ρhat.1, Ioo_subset_Icc_self ρhat.2⟩ := by
  classical
  rw [bivNormMLE, ite_eq_right hn.ne', dite_eq_left hpos]

/-- On non-degenerate positive samples, `bivNormMLE n y` lies in $(-1, 1)$. -/
lemma bivNormMLE_mem_Ioo_of_pos {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ × ℝ}
    (hpos : 0 < bivNormS11 y + bivNormS22 y - 2 * |bivNormS12 y|) :
    (bivNormMLE n y).1 ∈ Ioo (-1 : ℝ) 1 := by
  rw [bivNormMLE_of_pos hn hpos]
  exact (Classical.choose (exists_isMLE_bivNorm_of_pos n hpos)).2

/-- `bivNormMLE n y` is an `IsMLE` of `bivNormSampleLikelihood n` for every $n \in \mathbb{N}$
and every sample $y$. -/
theorem isMLE_bivNormMLE (n : ℕ) (y : Fin n → ℝ × ℝ) :
    IsMLE (bivNormSampleLikelihood n) y (bivNormMLE n y) := by
  classical
  rw [isMLE_iff]
  by_cases hn : n = 0
  · subst hn
    refine ⟨by simp, fun ρ ↦ ⟨by simp, by simp⟩⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    by_cases hpos : 0 < bivNormS11 y + bivNormS22 y - 2 * |bivNormS12 y|
    · have hmle_mem : (bivNormMLE n y).1 ∈ Ioo (-1 : ℝ) 1 :=
        bivNormMLE_mem_Ioo_of_pos hn_pos hpos
      have hmle_pos : 0 < bivNormSampleLikelihood n y (bivNormMLE n y) := by
        rw [bivNormSampleLikelihood_of_pos hn_pos hpos hmle_mem]
        exact bivNormLikelihood_pos n hmle_mem
      refine ⟨hmle_pos, fun ρ ↦ ?_⟩
      by_cases hρ : ρ.1 ∈ Ioo (-1 : ℝ) 1
      · rw [bivNormSampleLikelihood_of_pos hn_pos hpos hρ,
          bivNormSampleLikelihood_of_pos hn_pos hpos hmle_mem,
          bivNormMLE_of_pos hn_pos hpos]
        refine ⟨(bivNormLikelihood_pos n hρ).le, ?_⟩
        exact Classical.choose_spec (exists_isMLE_bivNorm_of_pos n hpos) ⟨ρ.1, hρ⟩
      · rw [bivNormSampleLikelihood_of_pos_boundary hn_pos hpos hρ]
        exact ⟨le_rfl, hmle_pos.le⟩
    · by_cases hdiag : (∀ i : Fin n, (y i).1 = (y i).2) ∧ ∃ i : Fin n, (y i).1 ≠ 0
      · have hL : ∀ r : ↥(Icc (-1 : ℝ) 1), bivNormSampleLikelihood n y r =
            if r.1 = 1 then 1 else 0 := fun r ↦ by
          rw [bivNormSampleLikelihood, ite_eq_right hn, ite_eq_right hpos, ite_eq_left hdiag]
        have hmle : bivNormMLE n y = ⟨1, by norm_num⟩ := by
          rw [bivNormMLE, ite_eq_right hn, dite_eq_right hpos, ite_eq_left hdiag]
        refine ⟨by rw [hL, hmle]; norm_num, fun r ↦ ?_⟩
        rw [hL, hL, hmle]
        dsimp only
        split_ifs <;> norm_num at *
      · by_cases hantidiag : (∀ i : Fin n, (y i).1 = -(y i).2) ∧ ∃ i : Fin n, (y i).1 ≠ 0
        · have hL : ∀ r : ↥(Icc (-1 : ℝ) 1), bivNormSampleLikelihood n y r =
              if r.1 = -1 then 1 else 0 := fun r ↦ by
            rw [bivNormSampleLikelihood, ite_eq_right hn, ite_eq_right hpos,
              ite_eq_right hdiag, ite_eq_left hantidiag]
          have hmle : bivNormMLE n y = ⟨-1, by norm_num⟩ := by
            rw [bivNormMLE, ite_eq_right hn, dite_eq_right hpos, ite_eq_right hdiag,
              ite_eq_left hantidiag]
          refine ⟨by rw [hL, hmle]; norm_num, fun r ↦ ?_⟩
          rw [hL, hL, hmle]
          dsimp only
          split_ifs <;> norm_num at *
        · have hL : ∀ r : ↥(Icc (-1 : ℝ) 1), bivNormSampleLikelihood n y r =
              if |r.1| = 1 then 1 else 0 := fun r ↦ by
            rw [bivNormSampleLikelihood, ite_eq_right hn, ite_eq_right hpos,
              ite_eq_right hdiag, ite_eq_right hantidiag]
          have hmle : bivNormMLE n y = ⟨1, by norm_num⟩ := by
            rw [bivNormMLE, ite_eq_right hn, dite_eq_right hpos, ite_eq_right hdiag,
              ite_eq_right hantidiag]
          refine ⟨by rw [hL, hmle]; norm_num, fun r ↦ ?_⟩
          rw [hL, hL, hmle]
          dsimp only
          split_ifs <;> norm_num at *

end MLEExistence

section AlmostSureValidity

private lemma lagrange_identity {n : ℕ} (a b : Fin n → ℝ) :
    2 * ((∑ i : Fin n, a i ^ 2) * (∑ i : Fin n, b i ^ 2) - (∑ i : Fin n, a i * b i) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (a i * b j - a j * b i) ^ 2 := by
  have hexp : ∀ i j : Fin n, (a i * b j - a j * b i) ^ 2 =
      a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2 - 2 * ((a i * b i) * (a j * b j)) := fun _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, a i ^ 2 * b j ^ 2) =
      (∑ i : Fin n, a i ^ 2) * (∑ j : Fin n, b j ^ 2) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, a j ^ 2 * b i ^ 2) =
      (∑ i : Fin n, a i ^ 2) * (∑ j : Fin n, b j ^ 2) := by
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h3 : (∑ i : Fin n, ∑ j : Fin n, 2 * ((a i * b i) * (a j * b j))) =
      2 * (∑ i : Fin n, a i * b i) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [h1, h2, h3]; ring

private lemma strict_cs_compl_subset_eq_cross {n : ℕ} (hn : 2 ≤ n) :
    {Y : Fin n → ℝ × ℝ | ¬ (bivNormS12 Y ^ 2 < bivNormS11 Y * bivNormS22 Y)} ⊆
      {Y : Fin n → ℝ × ℝ |
        (Y ⟨0, by omega⟩).1 * (Y ⟨1, by omega⟩).2 =
          (Y ⟨1, by omega⟩).1 * (Y ⟨0, by omega⟩).2} := by
  intro Y hY
  have hdiff0 : 2 * (bivNormS11 Y * bivNormS22 Y - bivNormS12 Y ^ 2) = 0 := by
    linarith [not_lt.mp hY, bivNormS12_sq_le Y]
  rw [bivNormS11_apply, bivNormS22_apply, bivNormS12_apply,
    lagrange_identity (fun i ↦ (Y i).1) (fun i ↦ (Y i).2)] at hdiff0
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hterm_le :=
    (Finset.single_le_sum (f := fun j ↦ ((Y i₀).1 * (Y j).2 - (Y j).1 * (Y i₀).2) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₁)).trans
      (Finset.single_le_sum
        (f := fun i ↦ ∑ j : Fin n, ((Y i).1 * (Y j).2 - (Y j).1 * (Y i).2) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hsub0 : (Y i₀).1 * (Y i₁).2 - (Y i₁).1 * (Y i₀).2 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (hterm_le.trans_eq hdiff0) (sq_nonneg _))
  change (Y i₀).1 * (Y i₁).2 = (Y i₁).1 * (Y i₀).2; linarith

private lemma map_pair_pi_eq_prod {n : ℕ} (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) :
    (Measure.pi fun _ : Fin n ↦ μ).map (fun Y ↦ (Y i₀, Y i₁)) = μ.prod μ := by
  symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
  rw [Measure.map_apply (by fun_prop) (hA.prod hB)]
  let f : Fin n → Set (ℝ × ℝ) := fun i ↦ if i = i₀ then A else if i = i₁ then B else Set.univ
  have hpre : ((fun Y : Fin n → ℝ × ℝ ↦ (Y i₀, Y i₁)) ⁻¹' (A ×ˢ B)) = Set.pi Set.univ f := by
    ext Y; simp only [mem_preimage, mem_prod, mem_univ_pi]
    refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨by simpa [f] using h i₀,
      by simpa [f, hne.symm] using h i₁⟩⟩
    by_cases hi0 : i = i₀
    · subst hi0; simpa [f] using h1
    · by_cases hi1 : i = i₁
      · subst hi1; simpa [f, hi0] using h2
      · simp [f, hi0, hi1]
  rw [hpre, Measure.pi_pi]
  have hcompl : ∀ i ∈ Finset.univ, i ∉ ({i₀, i₁} : Finset (Fin n)) → μ (f i) = 1 := by
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [f, hi.1, hi.2, measure_univ]
  rw [← Finset.prod_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin n))) hcompl,
    Finset.prod_pair hne]
  simp [f, hne.symm]

private lemma volume_prod_cross_eq_zero :
    ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ)))
      {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 * p.2.2 = p.2.1 * p.1.2} = 0 := by
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1.1 * p.2.2 = p.2.1 * p.1.2}
  have hS : MeasurableSet S := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  rw [Measure.measure_prod_null hS]
  have hfst_ne : ∀ᵐ q₁ : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), q₁.1 ≠ 0 := by
    rw [ae_iff]
    let Z : Set (ℝ × ℝ) := {q₁ | q₁.1 = 0}
    have hZ : MeasurableSet Z := measurableSet_eq_fun (by fun_prop) measurable_const
    rw [show {a : ℝ × ℝ | ¬ a.1 ≠ 0} = Z by ext a; simp [Z]]
    change (volume : Measure (ℝ × ℝ)) Z = 0
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hZ]
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by rw [ae_iff]; simp] with x hx
    rw [show (Prod.mk x ⁻¹' Z : Set ℝ) = ∅ by ext y; simp [Z, hx], measure_empty]; rfl
  filter_upwards [hfst_ne] with q₁ hq₁
  let T : Set (ℝ × ℝ) := Prod.mk q₁ ⁻¹' S
  have hT : MeasurableSet T := hS.preimage (measurable_const.prodMk measurable_id)
  change (volume : Measure (ℝ × ℝ)) T = 0
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hT]
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have hslice : (Prod.mk x ⁻¹' T : Set ℝ) = {x * q₁.2 / q₁.1} := by
    ext y; simp only [T, S, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h ↦ by field_simp [hq₁]; linarith, fun h ↦ by rw [h]; field_simp [hq₁]⟩
  dsimp only; rw [hslice, Real.volume_singleton]; rfl

/-- Almost-sure strict Cauchy–Schwarz $s_{12}(Y)^2 < s_{11}(Y) s_{22}(Y)$ under
`bivNormModel n ρ` for all $n \ge 2$ and $\rho \in (-1, 1)$. -/
theorem bivNormModel_ae_strict_cs {n : ℕ} (hn : 2 ≤ n) {ρ : ↥(Icc (-1 : ℝ) 1)}
    (hρ : ρ.1 ∈ Ioo (-1 : ℝ) 1) :
    ∀ᵐ Y ∂(bivNormModel n ρ), bivNormS12 Y ^ 2 < bivNormS11 Y * bivNormS22 Y := by
  rw [ae_iff]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let E : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1.1 * p.2.2 = p.2.1 * p.1.2}
  have hE : MeasurableSet E := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hac : bivariateStdNormal ρ.1 ≪ volume := by
    rw [bivariateStdGaussian_eq_withDensity (abs_lt.mpr hρ)]
    exact withDensity_absolutelyContinuous _ _
  have hpre_zero : (bivNormModel n ρ) ((fun Y : Fin n → ℝ × ℝ ↦ (Y i₀, Y i₁)) ⁻¹' E) = 0 := by
    rw [← Measure.map_apply (by fun_prop) hE, bivNormModel_apply,
      map_pair_pi_eq_prod (bivariateStdNormal ρ.1) (by simp [i₀, i₁, Fin.ext_iff])]
    exact (hac.prod hac) volume_prod_cross_eq_zero
  exact measure_mono_null (strict_cs_compl_subset_eq_cross hn) hpre_zero

/-- Almost-sure non-degeneracy $0 < s_{11}(Y) + s_{22}(Y) - 2|s_{12}(Y)|$ under
`bivNormModel n ρ` for all $n \ge 1$ and $\rho \in (-1, 1)$. -/
theorem bivNormModel_ae_quadSum_pos {n : ℕ} (hn : 0 < n) {ρ : ↥(Icc (-1 : ℝ) 1)}
    (hρ : ρ.1 ∈ Ioo (-1 : ℝ) 1) :
    ∀ᵐ Y ∂(bivNormModel n ρ), 0 < bivNormS11 Y + bivNormS22 Y - 2 * |bivNormS12 Y| := by
  have hac : bivariateStdNormal ρ.1 ≪ volume := by
    rw [bivariateStdGaussian_eq_withDensity (abs_lt.mpr hρ)]
    exact withDensity_absolutelyContinuous _ _
  have hcoord : ∀ᵐ p : ℝ × ℝ ∂(bivariateStdNormal ρ.1), p.1 ≠ p.2 ∧ p.1 ≠ -p.2 := by
    rw [ae_iff]
    have hnot : {p : ℝ × ℝ | ¬ (p.1 ≠ p.2 ∧ p.1 ≠ -p.2)} =
        {p : ℝ × ℝ | p.1 = p.2} ∪ {p : ℝ × ℝ | p.1 = -p.2} := by
      ext p; simp only [mem_ofPred_eq, mem_union, not_and, not_not, ne_eq]; tauto
    rw [hnot]
    refine measure_union_null (hac ?_) (hac ?_)
    · let S : Set (ℝ × ℝ) := {p | p.1 = p.2}
      have hS : MeasurableSet S := measurableSet_eq_fun (by fun_prop) (by fun_prop)
      change (volume : Measure (ℝ × ℝ)) S = 0
      rw [Measure.volume_eq_prod, Measure.measure_prod_null hS]
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have hslice : (Prod.mk x ⁻¹' S : Set ℝ) = {x} := by ext y; simp [S, eq_comm]
      dsimp only; rw [hslice, Real.volume_singleton]; rfl
    · let S : Set (ℝ × ℝ) := {p | p.1 = -p.2}
      have hS : MeasurableSet S := measurableSet_eq_fun (by fun_prop) (by fun_prop)
      change (volume : Measure (ℝ × ℝ)) S = 0
      rw [Measure.volume_eq_prod, Measure.measure_prod_null hS]
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have hslice : (Prod.mk x ⁻¹' S : Set ℝ) = {-x} := by
        ext y; simp only [S, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      dsimp only; rw [hslice, Real.volume_singleton]; rfl
  let i₀ : Fin n := ⟨0, hn⟩
  have hY₀ : ∀ᵐ Y ∂(bivNormModel n ρ), (Y i₀).1 ≠ (Y i₀).2 ∧ (Y i₀).1 ≠ -(Y i₀).2 :=
    (measurePreserving_eval (fun _ : Fin n ↦ bivariateStdNormal ρ.1)
      i₀).quasiMeasurePreserving.ae hcoord
  filter_upwards [hY₀] with Y ⟨hsub, hadd⟩
  exact bivNormQuadSum_pos_of_witness hsub hadd

private lemma gaussianReal_zero_one_ae_ne_zero :
    ∀ᵐ x : ℝ ∂(gaussianReal 0 1), x ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  exact (gaussianReal_absolutelyContinuous 0 one_ne_zero) (by simp : (volume : Measure ℝ) {0} = 0)

private lemma bivNormModel_ae_diag {n : ℕ} (hn : 0 < n) {ρ : ↥(Icc (-1 : ℝ) 1)}
    (hρ : ρ.1 = 1) :
    ∀ᵐ Y ∂(bivNormModel n ρ),
      ¬ (0 < bivNormS11 Y + bivNormS22 Y - 2 * |bivNormS12 Y|) ∧
      ((∀ i : Fin n, (Y i).1 = (Y i).2) ∧ ∃ i : Fin n, (Y i).1 ≠ 0) := by
  have hcoord : ∀ᵐ p : ℝ × ℝ ∂(bivariateStdNormal ρ.1), p.1 = p.2 ∧ p.1 ≠ 0 := by
    rw [hρ, bivariateStdGaussian_eq_map_prod_gaussianReal (by norm_num)]
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ≠ 0} := by
      rw [show {p : ℝ × ℝ | p.1 = p.2 ∧ p.1 ≠ 0} =
          {p : ℝ × ℝ | p.1 = p.2} ∩ {p : ℝ × ℝ | p.1 = 0}ᶜ by ext p; simp]
      exact (measurableSet_eq_fun (f := fun p : ℝ × ℝ ↦ p.1) (g := fun p ↦ p.2)
        (by fun_prop) (by fun_prop)).inter
        (measurableSet_eq_fun (f := fun p : ℝ × ℝ ↦ p.1) (g := fun _ ↦ (0 : ℝ))
          (by fun_prop) measurable_const).compl
    rw [ae_map_iff (by fun_prop) hS]
    have hprod : ∀ᵐ q : ℝ × ℝ ∂((gaussianReal 0 1).prod (gaussianReal 0 1)), q.1 ≠ 0 := by
      rw [ae_iff]
      have hZ : MeasurableSet {q : ℝ × ℝ | ¬ q.1 ≠ 0} := by
        rw [show {q : ℝ × ℝ | ¬ q.1 ≠ 0} = {q : ℝ × ℝ | q.1 = 0} by ext q; simp]
        exact measurableSet_eq_fun (f := fun q : ℝ × ℝ ↦ q.1) (g := fun _ ↦ (0 : ℝ))
          (by fun_prop) measurable_const
      rw [Measure.measure_prod_null hZ]
      filter_upwards [gaussianReal_zero_one_ae_ne_zero] with x hx
      rw [show (Prod.mk x ⁻¹' {q : ℝ × ℝ | ¬ q.1 ≠ 0} : Set ℝ) = ∅ by ext y; simp [hx],
        measure_empty]; rfl
    filter_upwards [hprod] with q hq
    refine ⟨?_, hq⟩
    have hsqrt : √(1 - (1 : ℝ) ^ 2) = 0 := by norm_num
    change q.1 = 1 * q.1 + √(1 - 1 ^ 2) * q.2
    rw [hsqrt]; ring
  have hAll : ∀ᵐ Y ∂(bivNormModel n ρ), ∀ i : Fin n, (Y i).1 = (Y i).2 ∧ (Y i).1 ≠ 0 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n ↦ bivariateStdNormal ρ.1)
      i).quasiMeasurePreserving.ae hcoord
  filter_upwards [hAll] with Y hY
  have heq : ∀ i : Fin n, (Y i).1 = (Y i).2 := fun i ↦ (hY i).1
  have hne : ∃ i : Fin n, (Y i).1 ≠ 0 := ⟨⟨0, hn⟩, (hY ⟨0, hn⟩).2⟩
  have hzero : bivNormS11 Y + bivNormS22 Y - 2 * |bivNormS12 Y| = 0 := by
    have hs12 : bivNormS12 Y = bivNormS11 Y := by
      rw [bivNormS12_apply, bivNormS11_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← heq i, sq]
    have hs22 : bivNormS22 Y = bivNormS11 Y := by
      rw [bivNormS22_apply, bivNormS11_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [← heq i]
    rw [hs22, hs12, abs_of_nonneg (bivNormS11_nonneg Y)]
    ring
  exact ⟨by linarith, heq, hne⟩

private lemma bivNormModel_ae_antidiag {n : ℕ} (hn : 0 < n) {ρ : ↥(Icc (-1 : ℝ) 1)}
    (hρ : ρ.1 = -1) :
    ∀ᵐ Y ∂(bivNormModel n ρ),
      ¬ (0 < bivNormS11 Y + bivNormS22 Y - 2 * |bivNormS12 Y|) ∧
      ¬ ((∀ i : Fin n, (Y i).1 = (Y i).2) ∧ ∃ i : Fin n, (Y i).1 ≠ 0) ∧
      ((∀ i : Fin n, (Y i).1 = -(Y i).2) ∧ ∃ i : Fin n, (Y i).1 ≠ 0) := by
  have hcoord : ∀ᵐ p : ℝ × ℝ ∂(bivariateStdNormal ρ.1), p.1 = -p.2 ∧ p.1 ≠ 0 := by
    rw [hρ, bivariateStdGaussian_eq_map_prod_gaussianReal (by norm_num)]
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 = -p.2 ∧ p.1 ≠ 0} := by
      rw [show {p : ℝ × ℝ | p.1 = -p.2 ∧ p.1 ≠ 0} =
          {p : ℝ × ℝ | p.1 = -p.2} ∩ {p : ℝ × ℝ | p.1 = 0}ᶜ by ext p; simp]
      exact (measurableSet_eq_fun (f := fun p : ℝ × ℝ ↦ p.1) (g := fun p ↦ -p.2)
        (by fun_prop) (by fun_prop)).inter
        (measurableSet_eq_fun (f := fun p : ℝ × ℝ ↦ p.1) (g := fun _ ↦ (0 : ℝ))
          (by fun_prop) measurable_const).compl
    rw [ae_map_iff (by fun_prop) hS]
    have hprod : ∀ᵐ q : ℝ × ℝ ∂((gaussianReal 0 1).prod (gaussianReal 0 1)), q.1 ≠ 0 := by
      rw [ae_iff]
      have hZ : MeasurableSet {q : ℝ × ℝ | ¬ q.1 ≠ 0} := by
        rw [show {q : ℝ × ℝ | ¬ q.1 ≠ 0} = {q : ℝ × ℝ | q.1 = 0} by ext q; simp]
        exact measurableSet_eq_fun (f := fun q : ℝ × ℝ ↦ q.1) (g := fun _ ↦ (0 : ℝ))
          (by fun_prop) measurable_const
      rw [Measure.measure_prod_null hZ]
      filter_upwards [gaussianReal_zero_one_ae_ne_zero] with x hx
      rw [show (Prod.mk x ⁻¹' {q : ℝ × ℝ | ¬ q.1 ≠ 0} : Set ℝ) = ∅ by ext y; simp [hx],
        measure_empty]; rfl
    filter_upwards [hprod] with q hq
    refine ⟨?_, hq⟩
    have hsqrt : √(1 - (-1 : ℝ) ^ 2) = 0 := by norm_num
    change q.1 = -(-1 * q.1 + √(1 - (-1) ^ 2) * q.2)
    rw [hsqrt]; ring
  have hAll : ∀ᵐ Y ∂(bivNormModel n ρ), ∀ i : Fin n, (Y i).1 = -(Y i).2 ∧ (Y i).1 ≠ 0 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n ↦ bivariateStdNormal ρ.1)
      i).quasiMeasurePreserving.ae hcoord
  filter_upwards [hAll] with Y hY
  have heq : ∀ i : Fin n, (Y i).1 = -(Y i).2 := fun i ↦ (hY i).1
  have hne : ∃ i : Fin n, (Y i).1 ≠ 0 := ⟨⟨0, hn⟩, (hY ⟨0, hn⟩).2⟩
  have hnot_diag : ¬ ((∀ i : Fin n, (Y i).1 = (Y i).2) ∧ ∃ i : Fin n, (Y i).1 ≠ 0) := by
    rintro ⟨hd, ⟨i, hi⟩⟩
    apply hi
    have h1 := hd i
    have h2 := heq i
    linarith
  have hzero : bivNormS11 Y + bivNormS22 Y - 2 * |bivNormS12 Y| = 0 := by
    have hs12 : bivNormS12 Y = -bivNormS11 Y := by
      rw [bivNormS12_apply, bivNormS11_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (Y i).2 = -(Y i).1 := by linarith [heq i]
      rw [hi]; ring
    have hs22 : bivNormS22 Y = bivNormS11 Y := by
      rw [bivNormS22_apply, bivNormS11_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (Y i).2 = -(Y i).1 := by linarith [heq i]
      rw [hi]; ring
    rw [hs22, hs12, abs_neg, abs_of_nonneg (bivNormS11_nonneg Y)]
    ring
  exact ⟨by linarith, hnot_diag, heq, hne⟩

/-- Relative likelihood $R(y, \rho) = L_y(\rho) / L_y(\hat{\rho}_y)$ (Section 5.3, line 746). -/
noncomputable def bivNormRelLikelihood (n : ℕ) (y : Fin n → ℝ × ℝ)
    (ρ : ↥(Icc (-1 : ℝ) 1)) : ℝ :=
  relativeLikelihood (bivNormSampleLikelihood n) (bivNormMLE n) y ρ

/-- Definitional unfolding of `bivNormRelLikelihood`. -/
lemma bivNormRelLikelihood_def (n : ℕ) :
    bivNormRelLikelihood n =
      relativeLikelihood (bivNormSampleLikelihood n) (bivNormMLE n) := by rfl

/-- Evaluation of `bivNormRelLikelihood`. -/
@[simp] lemma bivNormRelLikelihood_apply (n : ℕ) (y : Fin n → ℝ × ℝ)
    (ρ : ↥(Icc (-1 : ℝ) 1)) :
    bivNormRelLikelihood n y ρ =
      relativeLikelihood (bivNormSampleLikelihood n) (bivNormMLE n) y ρ := by rfl

/-- Relative likelihood normalization $R(y, \hat{\rho}_y) = 1$ for every $n \in \mathbb{N}$
and every sample $y$. -/
lemma bivNormRelLikelihood_mle_eq_one (n : ℕ) (y : Fin n → ℝ × ℝ) :
    bivNormRelLikelihood n y (bivNormMLE n y) = 1 :=
  relativeLikelihood_mle_eq_one (isMLE_bivNormMLE n y)

/-- Likelihood-driven IM possibility contour $\pi_y(\rho)$ (Section 5.3, line 746). -/
noncomputable def bivNormContour (n : ℕ) (y : Fin n → ℝ × ℝ)
    (ρ : ↥(Icc (-1 : ℝ) 1)) : ℝ :=
  likelihoodContour (bivNormModel n) (bivNormSampleLikelihood n) (bivNormMLE n) y ρ

/-- Definitional unfolding of `bivNormContour`. -/
lemma bivNormContour_def (n : ℕ) :
    bivNormContour n =
      likelihoodContour (bivNormModel n) (bivNormSampleLikelihood n) (bivNormMLE n) := by rfl

/-- Evaluation of `bivNormContour`. -/
@[simp] lemma bivNormContour_apply (n : ℕ) (y : Fin n → ℝ × ℝ)
    (ρ : ↥(Icc (-1 : ℝ) 1)) :
    bivNormContour n y ρ =
      likelihoodContour (bivNormModel n) (bivNormSampleLikelihood n) (bivNormMLE n) y ρ := by rfl

/-- Contour normalization $\pi_y(\hat{\rho}_y) = 1$ for every $n \in \mathbb{N}$ and every
sample $y$. -/
theorem bivNormContour_mle_eq_one (n : ℕ) (y : Fin n → ℝ × ℝ) :
    bivNormContour n y (bivNormMLE n y) = 1 := by
  have hy := isMLE_bivNormMLE n y
  have hae : ∀ᵐ Y ∂(bivNormModel n (bivNormMLE n y)),
      IsMLE (bivNormSampleLikelihood n) Y (bivNormMLE n Y) :=
    ae_of_all _ fun Y ↦ isMLE_bivNormMLE n Y
  rw [bivNormContour_apply]
  exact likelihoodContour_eq_one_of_ae_mle (bivNormModel n)
    (bivNormSampleLikelihood n) (bivNormMLE n) hy hae

/-- For every $n \in \mathbb{N}$ and every sample $y$, `bivNormContour n y` is an
`IsPossibilityContour`. -/
theorem isPossibilityContour_bivNormContour (n : ℕ) (y : Fin n → ℝ × ℝ) :
    IsPossibilityContour (bivNormContour n y) := by
  have hbdd : IsBoundedContour (bivNormContour n y) := by
    rw [bivNormContour_def]
    exact isBoundedContour_likelihoodContour (bivNormModel n)
      (bivNormSampleLikelihood n) (bivNormMLE n) y
  exact hbdd.isPossibilityContour_of_eq_one (bivNormContour_mle_eq_one n y)

/-- Almost-everywhere measurability of $Y \mapsto R(Y, \rho)$ under `bivNormModel n ρ₀` for every
$n \in \mathbb{N}$ and all $\rho_0, \rho \in [-1, 1]$. -/
theorem aemeasurable_bivNormRelLikelihood (n : ℕ) (ρ₀ ρ : ↥(Icc (-1 : ℝ) 1)) :
    AEMeasurable (fun Y : Fin n → ℝ × ℝ ↦ bivNormRelLikelihood n Y ρ) (bivNormModel n ρ₀) := by
  classical
  by_cases hn : n = 0
  · subst hn
    refine (measurable_const (a := (1 : ℝ))).aemeasurable.congr (ae_of_all _ fun Y ↦ ?_)
    dsimp only
    rw [bivNormRelLikelihood_apply, relativeLikelihood_def, bivNormSampleLikelihood_zero,
      bivNormSampleLikelihood_zero, div_one]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    by_cases hρ1 : ρ₀.1 = 1
    · refine (measurable_const (a := if ρ.1 = 1 then (1 : ℝ) else 0)).aemeasurable.congr ?_
      filter_upwards [bivNormModel_ae_diag hn_pos hρ1] with Y ⟨hnot, hdiag⟩
      have hL : ∀ r : ↥(Icc (-1 : ℝ) 1), bivNormSampleLikelihood n Y r =
          if r.1 = 1 then 1 else 0 := fun r ↦ by
        rw [bivNormSampleLikelihood, ite_eq_right hn, ite_eq_right hnot, ite_eq_left hdiag]
      have hmle : bivNormMLE n Y = ⟨1, by norm_num⟩ := by
        rw [bivNormMLE, ite_eq_right hn, dite_eq_right hnot, ite_eq_left hdiag]
      rw [bivNormRelLikelihood_apply, relativeLikelihood_def, hL ρ, hL (bivNormMLE n Y), hmle]
      simp
    · by_cases hρm1 : ρ₀.1 = -1
      · refine (measurable_const (a := if ρ.1 = -1 then (1 : ℝ) else 0)).aemeasurable.congr ?_
        filter_upwards [bivNormModel_ae_antidiag hn_pos hρm1] with Y ⟨hnot, hndiag, hanti⟩
        have hL : ∀ r : ↥(Icc (-1 : ℝ) 1), bivNormSampleLikelihood n Y r =
            if r.1 = -1 then 1 else 0 := fun r ↦ by
          rw [bivNormSampleLikelihood, ite_eq_right hn, ite_eq_right hnot,
            ite_eq_right hndiag, ite_eq_left hanti]
        have hmle : bivNormMLE n Y = ⟨-1, by norm_num⟩ := by
          rw [bivNormMLE, ite_eq_right hn, dite_eq_right hnot, ite_eq_right hndiag,
            ite_eq_left hanti]
        rw [bivNormRelLikelihood_apply, relativeLikelihood_def, hL ρ, hL (bivNormMLE n Y), hmle]
        simp
      · have hρ0_int : ρ₀.1 ∈ Ioo (-1 : ℝ) 1 :=
          ⟨lt_of_le_of_ne ρ₀.2.1 (Ne.symm hρm1), lt_of_le_of_ne ρ₀.2.2 hρ1⟩
        let Q := {q : ℚ // (q : ℝ) ∈ Ioo (-1 : ℝ) 1}
        have hneQ : Nonempty Q := ⟨⟨0, by norm_num⟩⟩
        let supLik : (Fin n → ℝ × ℝ) → ℝ :=
          fun Y ↦ ⨆ q : Q, bivNormSampleLikelihood n Y ⟨q.1, Ioo_subset_Icc_self q.2⟩
        have hmeas_rel : Measurable (fun Y : Fin n → ℝ × ℝ ↦
            bivNormSampleLikelihood n Y ρ / supLik Y) :=
          (measurable_bivNormSampleLikelihood n ρ).div
            (Measurable.iSup fun q ↦
              measurable_bivNormSampleLikelihood n ⟨q.1, Ioo_subset_Icc_self q.2⟩)
        refine hmeas_rel.aemeasurable.congr ?_
        filter_upwards [bivNormModel_ae_quadSum_pos hn_pos hρ0_int] with Y hY
        have hle_mle : ∀ r : ↥(Icc (-1 : ℝ) 1),
            bivNormSampleLikelihood n Y r ≤ bivNormSampleLikelihood n Y (bivNormMLE n Y) :=
          fun r ↦ ((isMLE_iff.mp (isMLE_bivNormMLE n Y)).2 r).2
        have hbdd : BddAbove (range fun q : Q ↦
            bivNormSampleLikelihood n Y ⟨q.1, Ioo_subset_Icc_self q.2⟩) :=
          ⟨bivNormSampleLikelihood n Y (bivNormMLE n Y),
            by rintro _ ⟨q, rfl⟩; exact hle_mle ⟨q.1, Ioo_subset_Icc_self q.2⟩⟩
        have hsup_le : supLik Y ≤ bivNormSampleLikelihood n Y (bivNormMLE n Y) :=
          ciSup_le fun q ↦ hle_mle ⟨q.1, Ioo_subset_Icc_self q.2⟩
        have hle_sup : bivNormSampleLikelihood n Y (bivNormMLE n Y) ≤ supLik Y := by
          refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
          let r₀ := (bivNormMLE n Y).1
          have hr₀ : r₀ ∈ Ioo (-1 : ℝ) 1 := bivNormMLE_mem_Ioo_of_pos hn_pos hY
          have hcont := ((continuousOn_bivNormLikelihood n (bivNormS11 Y) (bivNormS22 Y)
            (bivNormS12 Y)).continuousWithinAt hr₀).continuousAt (isOpen_Ioo.mem_nhds hr₀)
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
          obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn
            ((max_lt hr₀.1 (by linarith)).trans (lt_min hr₀.2 (by linarith)) :
              max (-1 : ℝ) (r₀ - δ) < min (1 : ℝ) (r₀ + δ))
          have hq_mem : (q : ℝ) ∈ Ioo (-1 : ℝ) 1 :=
            ⟨lt_of_le_of_lt (le_max_left _ _) hqa, lt_of_lt_of_le hqb (min_le_left _ _)⟩
          have hval := hδ (x := (q : ℝ)) (by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [le_max_right (-1 : ℝ) (r₀ - δ)],
              by linarith [min_le_right (1 : ℝ) (r₀ + δ)]⟩)
          rw [Real.dist_eq, abs_lt] at hval
          have hq_le := le_ciSup hbdd ⟨q, hq_mem⟩
          rw [bivNormSampleLikelihood_of_pos hn_pos hY hq_mem] at hq_le
          rw [bivNormSampleLikelihood_of_pos hn_pos hY hr₀]
          change bivNormLikelihood n (bivNormS11 Y) (bivNormS22 Y) (bivNormS12 Y) r₀ <
            supLik Y + ε
          linarith
        rw [bivNormRelLikelihood_apply, relativeLikelihood_def, le_antisymm hsup_le hle_sup]

/-- Strong calibration of `bivNormContour n` for every $n \in \mathbb{N}$ over $\rho \in [-1, 1]$
(no external measurability or sample-size hypotheses). -/
theorem isStronglyCalibratedContour_bivNormContour (n : ℕ) :
    IsStronglyCalibratedContour (bivNormModel n) (bivNormContour n) := by
  rw [bivNormContour_def]
  exact isStronglyCalibratedContour_likelihoodContour (bivNormModel n)
    (bivNormSampleLikelihood n) (bivNormMLE n)
    fun ρ ↦ aemeasurable_bivNormRelLikelihood n ρ ρ

/-- Strong validity of the bivariate normal correlation IM over $\rho \in [-1, 1]$ for all
$n \in \mathbb{N}$ and $\alpha \in [0, 1]$ (Section 5.3, lines 745–746; Theorem 1). -/
theorem bivNormContour_strong_validity (n : ℕ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ ρ : ↥(Icc (-1 : ℝ) 1),
      (bivNormModel n ρ).real {Y : Fin n → ℝ × ℝ | bivNormContour n Y ρ ≤ α} ≤ α) ∧
    (⨆ ρ : ↥(Icc (-1 : ℝ) 1),
      (bivNormModel n ρ).real {Y : Fin n → ℝ × ℝ | bivNormContour n Y ρ ≤ α}) ≤ α := by
  have hne : Nonempty ↥(Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have hcal := isStronglyCalibratedContour_bivNormContour n
  exact ⟨fun ρ ↦ hcal.measureReal_le hα ρ, ciSup_le fun ρ ↦ hcal.measureReal_le hα ρ⟩

end AlmostSureValidity

section EfronSampleWitness

/-- Concrete synthetic non-collinear sample witness of size $n = 15$ matching the Efron law
school admissions sample size (Section 5.3, line 749). -/
def efronSampleWitness : Fin 15 → ℝ × ℝ :=
  fun i ↦ if i = 0 then (0, 1) else (1, 1)

/-- Definitional unfolding of `efronSampleWitness`. -/
lemma efronSampleWitness_def :
    efronSampleWitness = fun i ↦ if i = 0 then (0, 1) else (1, 1) := by rfl

/-- Strict Cauchy–Schwarz $s_{12}^2 < s_{11} s_{22}$ ($14^2 = 196 < 210 = 14 \cdot 15$) on
`efronSampleWitness`. -/
theorem efronSampleWitness_strict_cs :
    bivNormS12 efronSampleWitness ^ 2 <
      bivNormS11 efronSampleWitness * bivNormS22 efronSampleWitness := by
  have hs11 : bivNormS11 efronSampleWitness = 14 := by
    rw [bivNormS11_apply, Fin.sum_univ_succ]; simp [efronSampleWitness]
  have hs22 : bivNormS22 efronSampleWitness = 15 := by
    rw [bivNormS22_apply, Fin.sum_univ_succ]; simp [efronSampleWitness]; norm_num
  have hs12 : bivNormS12 efronSampleWitness = 14 := by
    rw [bivNormS12_apply, Fin.sum_univ_succ]; simp [efronSampleWitness]
  rw [hs11, hs22, hs12]; norm_num

/-- `bivNormMLE 15 efronSampleWitness` is a genuine MLE on $[-1, 1]$. -/
theorem efronSampleWitness_isMLE :
    IsMLE (bivNormSampleLikelihood 15) efronSampleWitness (bivNormMLE 15 efronSampleWitness) :=
  isMLE_bivNormMLE 15 efronSampleWitness

/-- `bivNormMLE 15 efronSampleWitness` lies in the open interior $(-1, 1)$. -/
theorem efronSampleWitness_mle_mem_Ioo :
    (bivNormMLE 15 efronSampleWitness).1 ∈ Ioo (-1 : ℝ) 1 :=
  bivNormMLE_mem_Ioo_of_pos (by norm_num)
    (strict_quad_lower_bound (bivNormS11_nonneg _) (bivNormS22_nonneg _)
      efronSampleWitness_strict_cs)

/-- The IM contour `bivNormContour 15 efronSampleWitness` is an `IsPossibilityContour`. -/
theorem efronSampleWitness_isPossibilityContour :
    IsPossibilityContour (bivNormContour 15 efronSampleWitness) :=
  isPossibilityContour_bivNormContour 15 efronSampleWitness

end EfronSampleWitness

end Papers.arxiv_2304_05740
