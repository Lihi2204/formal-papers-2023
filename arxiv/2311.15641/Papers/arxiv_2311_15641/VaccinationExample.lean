module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A generalized nonstandard
   finite difference method for a class of autonomous dynamical systems and its applications",
   arXiv:2311.15641 (v1), https://arxiv.org/abs/2311.15641v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15641.Stability
public import Papers.arxiv_2311_15641.Conservation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Gumel–Moghadas Vaccination Model and Generalized NSFD Dynamic Consistency

This module formalizes the three-compartmental Gumel–Moghadas vaccination dynamical system with
nonlinear saturation incidence, its qualitative equilibrium and spectral analysis, two compiled
source discrepancy counterexamples with sharp repairs, and the exact threshold and dynamic
consistency
analysis of the generalized NSFD, nonstandard Euler, and standard Euler schemes from
`arXiv:2311.15641v1` (`Hoang-BookChapter_Finalform.tex`, Section 4, Example 4.3) on
`EuclideanSpace ℝ (Fin 3)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_15641.vaccinationVec`, `Papers.arxiv_2311_15641.vaccinationAlpha`,
  `Papers.arxiv_2311_15641.vaccinationR0`, `Papers.arxiv_2311_15641.vaccinationDFE`,
  `Papers.arxiv_2311_15641.vaccinationJacobian`.
* `Papers.arxiv_2311_15641.vaccinationVec_satisfiesConditionC1`,
  `Papers.arxiv_2311_15641.vaccinationVec_satisfiesGCL`.
* `Papers.arxiv_2311_15641.eigenvalueSet_jacobianMatrix_vaccinationDFE`,
  `Papers.arxiv_2311_15641.vaccinationDFE_isHyperbolic_iff`,
  `Papers.arxiv_2311_15641.vaccinationDFE_las_of_R0_lt_one`,
  `Papers.arxiv_2311_15641.vaccinationDFE_unstable_of_one_lt_R0`.
* `Papers.arxiv_2311_15641.vaccinationVec_equilibriumSetOn_eq_singleton_of_le_mu`,
  `Papers.arxiv_2311_15641.vaccinationVec_satisfiesConditionC2On_of_le_mu`,
  `Papers.arxiv_2311_15641.vaccination_c2_counterexample`.
* `Papers.arxiv_2311_15641.vaccTestVec`, `Papers.arxiv_2311_15641.vaccTestDFE`,
  `Papers.arxiv_2311_15641.vaccTest_R0`, `Papers.arxiv_2311_15641.vaccTest_eigenvalueSet`,
  `Papers.arxiv_2311_15641.vaccTest_mP`, `Papers.arxiv_2311_15641.vaccTest_mSOn`,
  `Papers.arxiv_2311_15641.vaccTest_mGCL`, `Papers.arxiv_2311_15641.vaccTest_threshold_max`.
* `Papers.arxiv_2311_15641.vaccTest_m_098_not_preservesPositivity`,
  `Papers.arxiv_2311_15641.vaccTest_nsfd_dynamic_consistency`,
  `Papers.arxiv_2311_15641.vaccTest_nonstandardEuler_dynamic_consistency`,
  `Papers.arxiv_2311_15641.vaccTest_standardEuler_pathology`.

## Source correspondence

* `Hoang-BookChapter_Finalform.tex` (`arXiv:2311.15641v1`, Example 4.3, lines 1241–1395):
  - `\label{eq:8}` and qualitative properties (lines 1245–1264): `vaccinationVec`,
    `vaccinationAlpha`, `vaccinationR0`, `vaccinationDFE`,
    `vaccinationVec_satisfiesConditionC1`, `vaccinationVec_satisfiesGCL`,
    `vaccinationDFE_isHyperbolic_iff`, `vaccinationVec_satisfiesConditionC2On_of_le_mu`.
  - Numerical benchmark parameters, thresholds, and standard Euler pathology (lines 1265–1310):
    `vaccTestVec`, `vaccTestDFE`, `vaccTest_R0`, `vaccTest_satisfiesConditionC2On`,
    `vaccTest_eigenvalueSet`, `vaccTest_mP`, `vaccTest_mSOn`, `vaccTest_mGCL`,
    `vaccTest_threshold_max`, `vaccTest_nsfd_dynamic_consistency`,
    `vaccTest_nonstandardEuler_dynamic_consistency`, `vaccTest_standardEuler_pathology`.

## Formalization Notes

1. In Example 4.3 (`Hoang-BookChapter_Finalform.tex`, lines 1256–1259, `arXiv:2311.15641v1`),
   $\mathcal{R}_0 \neq 1$ characterizes hyperbolicity of the disease-free equilibrium
   (`vaccinationDFE_isHyperbolic_iff`), but because prophylactic vaccination can induce backward
   saddle-node bifurcation when $c \beta_2 > \mu$, $\mathcal{R}_0 \neq 1$ alone does not imply
   Condition `(C2)` on $\mathbb{R}^3_+$ (`vaccination_c2_counterexample`); Condition `(C2)` on
   $\mathbb{R}^3_+$ holds whenever $c \beta_2 \leq \mu$ and $\mathcal{R}_0 < 1$
   (`vaccinationVec_satisfiesConditionC2On_of_le_mu`), which is satisfied by the benchmark
   parameters.
2. In Example 4.3 (`Hoang-BookChapter_Finalform.tex`, lines 1276 and 1296, `arXiv:2311.15641v1`),
   for the benchmark parameters, the exact Condition `(C1)` threshold is
   $m_P = c \beta_1 + \xi + \mu = 613 / 625 = 0.9808$ (`vaccTest_mP`), whereas at the two-decimal
   rounded value $m = 0.98 = 98 / 100$ with $\varphi(\Delta t) = \Delta t$ positivity preservation
   on $\mathbb{R}^3_+$ fails (`vaccTest_m_098_not_preservesPositivity`). See
   `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_15641

open Filter Matrix Polynomial Set Topology
open scoped ENNReal

/-! ### 1. General Gumel–Moghadas Vaccination Model, Condition `(C1)`, and GCL -/

section GeneralVaccinationModel

/-- Right-hand side vector field on `EuclideanSpace ℝ (Fin 3)` (`0` = `S`, `1` = `V`, `2` = `I`)
of the Gumel–Moghadas vaccination ODE system with parameters `(Pi, c, β₁, β₂, ξ, α*, μ)`. -/
noncomputable def vaccinationVec (Pi c β₁ β₂ ξ αStar μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Pi - c * β₁ * u 2 / (1 + u 2) * u 0 - ξ * u 0 + αStar * u 2 - μ * u 0,
      ξ * u 0 - c * β₂ * u 2 / (1 + u 2) * u 1 - μ * u 1,
      c * β₁ * u 2 / (1 + u 2) * u 0 + c * β₂ * u 2 / (1 + u 2) * u 1 -
        αStar * u 2 - μ * u 2]

theorem vaccinationVec_def (Pi c β₁ β₂ ξ αStar μ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    vaccinationVec Pi c β₁ β₂ ξ αStar μ u = WithLp.toLp 2
      ![Pi - c * β₁ * u 2 / (1 + u 2) * u 0 - ξ * u 0 + αStar * u 2 - μ * u 0,
        ξ * u 0 - c * β₂ * u 2 / (1 + u 2) * u 1 - μ * u 1,
        c * β₁ * u 2 / (1 + u 2) * u 0 + c * β₂ * u 2 / (1 + u 2) * u 1 -
          αStar * u 2 - μ * u 2] := by rfl

@[simp]
theorem vaccinationVec_apply_zero (Pi c β₁ β₂ ξ αStar μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    vaccinationVec Pi c β₁ β₂ ξ αStar μ u 0 =
      Pi - c * β₁ * u 2 / (1 + u 2) * u 0 - ξ * u 0 + αStar * u 2 - μ * u 0 := by rfl

@[simp]
theorem vaccinationVec_apply_one (Pi c β₁ β₂ ξ αStar μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    vaccinationVec Pi c β₁ β₂ ξ αStar μ u 1 =
      ξ * u 0 - c * β₂ * u 2 / (1 + u 2) * u 1 - μ * u 1 := by rfl

@[simp]
theorem vaccinationVec_apply_two (Pi c β₁ β₂ ξ αStar μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    vaccinationVec Pi c β₁ β₂ ξ αStar μ u 2 =
      c * β₁ * u 2 / (1 + u 2) * u 0 + c * β₂ * u 2 / (1 + u 2) * u 1 -
        αStar * u 2 - μ * u 2 := by rfl

/-- Condition `(C1)` constant `α = max(max(c β₁ + ξ + μ, c β₂ + μ), α* + μ)` for the vaccination
system. -/
def vaccinationAlpha (c β₁ β₂ ξ αStar μ : ℝ) : ℝ :=
  max (max (c * β₁ + ξ + μ) (c * β₂ + μ)) (αStar + μ)

theorem vaccinationAlpha_def (c β₁ β₂ ξ αStar μ : ℝ) :
    vaccinationAlpha c β₁ β₂ ξ αStar μ =
      max (max (c * β₁ + ξ + μ) (c * β₂ + μ)) (αStar + μ) := by rfl

theorem vaccinationAlpha_pos {c β₁ β₂ ξ αStar μ : ℝ} (hαStar : 0 < αStar) (hμ : 0 < μ) :
    0 < vaccinationAlpha c β₁ β₂ ξ αStar μ := by
  rw [vaccinationAlpha_def]
  exact (add_pos hαStar hμ).trans_le (le_max_right _ _)

/-- Basic reproduction number
`ℛ₀ = c β₁ Pi / ((μ + α*)(μ + ξ)) + c β₂ Pi ξ / (μ (μ + α*)(μ + ξ))` of the vaccination model. -/
noncomputable def vaccinationR0 (Pi c β₁ β₂ ξ αStar μ : ℝ) : ℝ :=
  c * β₁ * Pi / ((μ + αStar) * (μ + ξ)) +
    c * β₂ * Pi * ξ / (μ * (μ + αStar) * (μ + ξ))

theorem vaccinationR0_def (Pi c β₁ β₂ ξ αStar μ : ℝ) :
    vaccinationR0 Pi c β₁ β₂ ξ αStar μ =
      c * β₁ * Pi / ((μ + αStar) * (μ + ξ)) +
        c * β₂ * Pi * ξ / (μ * (μ + αStar) * (μ + ξ)) := by rfl

theorem vaccinationR0_pos {Pi c β₁ β₂ ξ αStar μ : ℝ}
    (hPi : 0 < Pi) (hc : 0 < c) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hξ : 0 < ξ) (hαStar : 0 < αStar) (hμ : 0 < μ) :
    0 < vaccinationR0 Pi c β₁ β₂ ξ αStar μ := by
  rw [vaccinationR0_def]
  positivity

/-- Disease-free equilibrium `E⁰ = (Pi / (μ + ξ), ξ Pi / (μ (μ + ξ)), 0)` of the vaccination
system. -/
noncomputable def vaccinationDFE (Pi ξ μ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Pi / (μ + ξ), ξ * Pi / (μ * (μ + ξ)), 0]

theorem vaccinationDFE_def (Pi ξ μ : ℝ) :
    vaccinationDFE Pi ξ μ =
      WithLp.toLp 2 ![Pi / (μ + ξ), ξ * Pi / (μ * (μ + ξ)), 0] := by rfl

@[simp]
theorem vaccinationDFE_apply_zero (Pi ξ μ : ℝ) :
    vaccinationDFE Pi ξ μ 0 = Pi / (μ + ξ) := by rfl

@[simp]
theorem vaccinationDFE_apply_one (Pi ξ μ : ℝ) :
    vaccinationDFE Pi ξ μ 1 = ξ * Pi / (μ * (μ + ξ)) := by rfl

@[simp]
theorem vaccinationDFE_apply_two (Pi ξ μ : ℝ) :
    vaccinationDFE Pi ξ μ 2 = 0 := by rfl

/-- The disease-free equilibrium belongs to the nonnegative orthant `ℝ³₊`. -/
theorem vaccinationDFE_mem_nonnegOrthant {Pi ξ μ : ℝ}
    (hPi : 0 < Pi) (hξ : 0 < ξ) (hμ : 0 < μ) :
    vaccinationDFE Pi ξ μ ∈ ODE.nonnegOrthant (Fin 3) := by
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, vaccinationDFE_apply_zero]; positivity
  · simp only [Fin.mk_one, vaccinationDFE_apply_one]; positivity
  · simp only [Fin.reduceFinMk, vaccinationDFE_apply_two, le_rfl]

/-- `vaccinationDFE Pi ξ μ` is an equilibrium point of `vaccinationVec`. -/
@[simp]
theorem vaccinationVec_vaccinationDFE {Pi c β₁ β₂ ξ αStar μ : ℝ}
    (hξ : 0 < ξ) (hμ : 0 < μ) :
    vaccinationVec Pi c β₁ β₂ ξ αStar μ (vaccinationDFE Pi ξ μ) = 0 := by
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hμξ : μ + ξ ≠ 0 := (add_pos hμ hξ).ne'
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, vaccinationVec_apply_zero, vaccinationDFE_apply_zero,
      vaccinationDFE_apply_two, mul_zero, zero_div, zero_mul, sub_zero, add_zero, PiLp.zero_apply]
    field_simp; ring
  · simp only [Fin.mk_one, vaccinationVec_apply_one, vaccinationDFE_apply_zero,
      vaccinationDFE_apply_one, vaccinationDFE_apply_two, mul_zero, zero_div, zero_mul, sub_zero,
      PiLp.zero_apply]
    field_simp; ring
  · simp

theorem vaccinationDFE_mem_equilibriumSetOn {Pi c β₁ β₂ ξ αStar μ : ℝ}
    (hPi : 0 < Pi) (hξ : 0 < ξ) (hμ : 0 < μ) :
    vaccinationDFE Pi ξ μ ∈
      equilibriumSetOn (vaccinationVec Pi c β₁ β₂ ξ αStar μ) (ODE.nonnegOrthant (Fin 3)) :=
  mem_equilibriumSetOn_iff.mpr
    ⟨vaccinationDFE_mem_nonnegOrthant hPi hξ hμ, vaccinationVec_vaccinationDFE hξ hμ⟩

/-- **Condition `(C1)` for the vaccination model**: `vaccinationVec` satisfies
`SatisfiesConditionC1` with `α = vaccinationAlpha c β₁ β₂ ξ αStar μ`. -/
theorem vaccinationVec_satisfiesConditionC1 {Pi c β₁ β₂ ξ αStar μ : ℝ}
    (hPi : 0 < Pi) (hc : 0 < c) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hξ : 0 < ξ) (hαStar : 0 < αStar) :
    SatisfiesConditionC1 (vaccinationVec Pi c β₁ β₂ ξ αStar μ)
      (vaccinationAlpha c β₁ β₂ ξ αStar μ) := by
  rw [satisfiesConditionC1_iff]
  intro u hu i
  have hu0 : 0 ≤ u 0 := hu 0
  have hu1 : 0 ≤ u 1 := hu 1
  have hu2 : 0 ≤ u 2 := hu 2
  have h1u2 : 0 < 1 + u 2 := by linarith
  have hfrac_nonneg : 0 ≤ u 2 / (1 + u 2) := div_nonneg hu2 h1u2.le
  have hfrac_le : u 2 / (1 + u 2) ≤ 1 := (div_le_one h1u2).mpr (by linarith)
  fin_cases i
  · simp only [Fin.zero_eta, vaccinationVec_apply_zero]
    have hα1 : c * β₁ + ξ + μ ≤ vaccinationAlpha c β₁ β₂ ξ αStar μ := by
      rw [vaccinationAlpha_def]; exact (le_max_left _ _).trans (le_max_left _ _)
    have hrate : c * β₁ * u 2 / (1 + u 2) ≤ c * β₁ := by
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right (mul_pos hc hβ₁).le hfrac_le
    nlinarith
  · simp only [Fin.mk_one, vaccinationVec_apply_one]
    have hα2 : c * β₂ + μ ≤ vaccinationAlpha c β₁ β₂ ξ αStar μ := by
      rw [vaccinationAlpha_def]; exact (le_max_right _ _).trans (le_max_left _ _)
    have hrate : c * β₂ * u 2 / (1 + u 2) ≤ c * β₂ := by
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right (mul_pos hc hβ₂).le hfrac_le
    nlinarith
  · simp only [Fin.reduceFinMk, vaccinationVec_apply_two]
    have hα3 : αStar + μ ≤ vaccinationAlpha c β₁ β₂ ξ αStar μ := by
      rw [vaccinationAlpha_def]; exact le_max_right _ _
    have ht1 : 0 ≤ c * β₁ * u 2 / (1 + u 2) * u 0 := by rw [mul_div_assoc]; positivity
    have ht2 : 0 ≤ c * β₂ * u 2 / (1 + u 2) * u 1 := by rw [mul_div_assoc]; positivity
    nlinarith

theorem vaccinationVec_hasConditionC1 {Pi c β₁ β₂ ξ αStar μ : ℝ}
    (hPi : 0 < Pi) (hc : 0 < c) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hξ : 0 < ξ) (hαStar : 0 < αStar) :
    HasConditionC1 (vaccinationVec Pi c β₁ β₂ ξ αStar μ) :=
  hasConditionC1_iff.mpr
    ⟨vaccinationAlpha c β₁ β₂ ξ αStar μ,
      vaccinationVec_satisfiesConditionC1 hPi hc hβ₁ hβ₂ hξ hαStar⟩

/-- **Generalized conservation law (GCL) for the vaccination model**:
`d(S + V + I)/dt = Pi - μ (S + V + I)`, so `SatisfiesGCL` holds with `(Pi, μ)`. -/
theorem vaccinationVec_satisfiesGCL {Pi c β₁ β₂ ξ αStar μ : ℝ}
    (hPi : 0 < Pi) (hμ : 0 < μ) :
    SatisfiesGCL (vaccinationVec Pi c β₁ β₂ ξ αStar μ) Pi μ := by
  rw [satisfiesGCL_iff]
  refine ⟨hPi, hμ, fun u ↦ ?_⟩
  simp only [totalPop_apply, Fin.sum_univ_three, vaccinationVec_apply_zero,
    vaccinationVec_apply_one, vaccinationVec_apply_two]
  ring

end GeneralVaccinationModel

/-! ### 2. Linearization, Disease-Free Spectrum, Sharp Condition `(C2)`, and Counterexample -/

section LinearizationAndC2

/-- Analytic `3 × 3` Jacobian matrix of `vaccinationVec` on `{u | 1 + u 2 ≠ 0}`. -/
noncomputable def vaccinationJacobian (c β₁ β₂ ξ αStar μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(c * β₁ * u 2 / (1 + u 2) + ξ + μ), 0,
      -(c * β₁ * u 0 / (1 + u 2) ^ 2) + αStar;
     ξ, -(c * β₂ * u 2 / (1 + u 2) + μ),
      -(c * β₂ * u 1 / (1 + u 2) ^ 2);
     c * β₁ * u 2 / (1 + u 2), c * β₂ * u 2 / (1 + u 2),
      (c * β₁ * u 0 + c * β₂ * u 1) / (1 + u 2) ^ 2 - (αStar + μ)]

theorem vaccinationJacobian_def (c β₁ β₂ ξ αStar μ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    vaccinationJacobian c β₁ β₂ ξ αStar μ u =
      !![-(c * β₁ * u 2 / (1 + u 2) + ξ + μ), 0,
          -(c * β₁ * u 0 / (1 + u 2) ^ 2) + αStar;
         ξ, -(c * β₂ * u 2 / (1 + u 2) + μ),
          -(c * β₂ * u 1 / (1 + u 2) ^ 2);
         c * β₁ * u 2 / (1 + u 2), c * β₂ * u 2 / (1 + u 2),
          (c * β₁ * u 0 + c * β₂ * u 1) / (1 + u 2) ^ 2 - (αStar + μ)] := by rfl

private lemma euclideanSpace_eq_sum_single_three (v : EuclideanSpace ℝ (Fin 3)) :
    v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; fin_cases j <;> simp [Fin.sum_univ_three]

/-- `vaccinationVec` is `C^∞` at every state `u` with `1 + u 2 ≠ 0`. -/
theorem contDiffAt_vaccinationVec (Pi c β₁ β₂ ξ αStar μ : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : 1 + u 2 ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (vaccinationVec Pi c β₁ β₂ ξ αStar μ) u := by
  have hp0 : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt
  have hp2 : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt
  have hsat : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2 / (1 + z 2)) u :=
    hp2.div (contDiffAt_const.add hp2) hu
  have ht1 : ContDiffAt ℝ n
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ c * β₁ * z 2 / (1 + z 2) * z 0) u := by
    simpa only [mul_div_assoc] using (contDiffAt_const.mul hsat).mul hp0
  have ht2 : ContDiffAt ℝ n
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ c * β₂ * z 2 / (1 + z 2) * z 1) u := by
    simpa only [mul_div_assoc] using (contDiffAt_const.mul hsat).mul hp1
  have hc0 : ContDiffAt ℝ n (fun z ↦ vaccinationVec Pi c β₁ β₂ ξ αStar μ z 0) u :=
    (((contDiffAt_const.sub ht1).sub (contDiffAt_const.mul hp0)).add
      (contDiffAt_const.mul hp2)).sub (contDiffAt_const.mul hp0)
  have hc1 : ContDiffAt ℝ n (fun z ↦ vaccinationVec Pi c β₁ β₂ ξ αStar μ z 1) u :=
    ((contDiffAt_const.mul hp0).sub ht2).sub (contDiffAt_const.mul hp1)
  have hc2 : ContDiffAt ℝ n (fun z ↦ vaccinationVec Pi c β₁ β₂ ξ αStar μ z 2) u :=
    ((ht1.add ht2).sub (contDiffAt_const.mul hp2)).sub (contDiffAt_const.mul hp2)
  have hsum : vaccinationVec Pi c β₁ β₂ ξ αStar μ = fun z ↦
      (vaccinationVec Pi c β₁ β₂ ξ αStar μ z 0) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (vaccinationVec Pi c β₁ β₂ ξ αStar μ z 1) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (vaccinationVec Pi c β₁ β₂ ξ αStar μ z 2) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext z
    simpa only [Fin.sum_univ_three, add_assoc] using
      euclideanSpace_eq_sum_single_three (vaccinationVec Pi c β₁ β₂ ξ αStar μ z)
  rw [hsum]
  exact ((hc0.smul contDiffAt_const).add (hc1.smul contDiffAt_const)).add
    (hc2.smul contDiffAt_const)

private lemma hasFDerivAt_sat_mul_coord {u : EuclideanSpace ℝ (Fin 3)} (hu : 1 + u 2 ≠ 0)
    (c : ℝ) (j : Fin 3) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ c * z 2 / (1 + z 2) * z j)
      ((c * u 2 / (1 + u 2)) • EuclideanSpace.proj (𝕜 := ℝ) j +
        (c * u j / (1 + u 2) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) u := by
  let L2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let Lj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
  have hp2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) L2 u := L2.hasFDerivAt
  have hpj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z j) Lj u := Lj.hasFDerivAt
  have hquot : HasDerivAt (fun s : ℝ ↦ c * s / (1 + s))
      ((c * 1 * (1 + u 2) - c * u 2 * 1) / (1 + u 2) ^ 2) (u 2) :=
    ((hasDerivAt_id (u 2)).const_mul c).fun_div ((hasDerivAt_id (u 2)).const_add 1) hu
  have hdiv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ c * z 2 / (1 + z 2))
      (((c * 1 * (1 + u 2) - c * u 2 * 1) / (1 + u 2) ^ 2) • L2) u :=
    (hquot.comp_hasFDerivAt u hp2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ c * z 2 / (1 + z 2) * z j)
      ((c * u 2 / (1 + u 2)) • Lj +
        u j • (((c * 1 * (1 + u 2) - c * u 2 * 1) / (1 + u 2) ^ 2) • L2)) u :=
    (hdiv.mul hpj).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
      (Pi.mul_apply (fun z : EuclideanSpace ℝ (Fin 3) ↦ c * z 2 / (1 + z 2))
        (fun z ↦ z j) x).symm)
  refine hmul.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, L2, Lj]
  ring

/-- Explicit Fréchet derivative of `vaccinationVec` at any `u` with `1 + u 2 ≠ 0`. -/
theorem hasFDerivAt_vaccinationVec (Pi c β₁ β₂ ξ αStar μ : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : 1 + u 2 ≠ 0) :
    HasFDerivAt (vaccinationVec Pi c β₁ β₂ ξ αStar μ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (vaccinationJacobian c β₁ β₂ ξ αStar μ u)) u := by
  let L0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let L1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  let L2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 2
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) L0 u := L0.hasFDerivAt
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) L1 u := L1.hasFDerivAt
  have hp2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) L2 u := L2.hasFDerivAt
  have hsat0 := hasFDerivAt_sat_mul_coord hu (c * β₁) 0
  have hsat1 := hasFDerivAt_sat_mul_coord hu (c * β₂) 1
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · have hraw : HasFDerivAt (fun z ↦ vaccinationVec Pi c β₁ β₂ ξ αStar μ z 0) _ u :=
      ((((hasFDerivAt_const Pi u).sub hsat0).sub (hp0.const_mul ξ)).add
        (hp2.const_mul αStar)).sub (hp0.const_mul μ)
    refine hraw.congr_fderiv ?_
    ext v
    simp [vaccinationJacobian_def, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, L0, L2]
    ring
  · have hraw : HasFDerivAt (fun z ↦ vaccinationVec Pi c β₁ β₂ ξ αStar μ z 1) _ u :=
      ((hp0.const_mul ξ).sub hsat1).sub (hp1.const_mul μ)
    refine hraw.congr_fderiv ?_
    ext v
    simp [vaccinationJacobian_def, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, L0, L1]
    ring
  · have hraw : HasFDerivAt (fun z ↦ vaccinationVec Pi c β₁ β₂ ξ αStar μ z 2) _ u :=
      ((hsat0.add hsat1).sub (hp2.const_mul αStar)).sub (hp2.const_mul μ)
    refine hraw.congr_fderiv ?_
    ext v
    simp [vaccinationJacobian_def, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, L2]
    ring

/-- Matrix Jacobian identity `jacobianMatrix (vaccinationVec ...) u = vaccinationJacobian ... u`
whenever `1 + u 2 ≠ 0`. -/
theorem jacobianMatrix_vaccinationVec (Pi c β₁ β₂ ξ αStar μ : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : 1 + u 2 ≠ 0) :
    jacobianMatrix (vaccinationVec Pi c β₁ β₂ ξ αStar μ) u =
      vaccinationJacobian c β₁ β₂ ξ αStar μ u :=
  jacobianMatrix_of_hasFDerivAt (hasFDerivAt_vaccinationVec Pi c β₁ β₂ ξ αStar μ hu)

private lemma mem_eigenvalueSet_iff_det_eq_zero_three {M : Matrix (Fin 3) (Fin 3) ℝ} {z : ℂ} :
    z ∈ eigenvalueSet M ↔
      (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - M.map Complex.ofRealHom).det = 0 := by
  rw [mem_eigenvalueSet_iff]
  have haeval : Polynomial.aeval z M.charpoly =
      (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly]
  have hmat : Matrix.scalar (Fin 3) z - M.map (algebraMap ℝ ℂ) =
      z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - M.map Complex.ofRealHom := by
    ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]
  rw [hmat]

private lemma dfe_jacobian_two_two (Pi c β₁ β₂ : ℝ) {ξ αStar μ : ℝ}
    (hξ : 0 < ξ) (hαStar : 0 < αStar) (hμ : 0 < μ) :
    c * β₁ * (Pi / (μ + ξ)) + c * β₂ * (ξ * Pi / (μ * (μ + ξ))) - (αStar + μ) =
      (αStar + μ) * (vaccinationR0 Pi c β₁ β₂ ξ αStar μ - 1) := by
  rw [vaccinationR0_def]
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hμξ : μ + ξ ≠ 0 := (add_pos hμ hξ).ne'
  have hμα : μ + αStar ≠ 0 := (add_pos hμ hαStar).ne'
  field_simp; ring

private lemma vaccinationJacobian_dfe (Pi c β₁ β₂ : ℝ) {ξ αStar μ : ℝ}
    (hξ : 0 < ξ) (hαStar : 0 < αStar) (hμ : 0 < μ) :
    vaccinationJacobian c β₁ β₂ ξ αStar μ (vaccinationDFE Pi ξ μ) =
      !![-(ξ + μ), 0, -(c * β₁ * (Pi / (μ + ξ))) + αStar;
         ξ, -μ, -(c * β₂ * (ξ * Pi / (μ * (μ + ξ))));
         0, 0, (αStar + μ) * (vaccinationR0 Pi c β₁ β₂ ξ αStar μ - 1)] := by
  ext i j
  have h22 := dfe_jacobian_two_two Pi c β₁ β₂ hξ hαStar hμ
  fin_cases i <;> fin_cases j <;> simp [vaccinationJacobian_def, h22]

/-- **Exact eigenvalue set at the disease-free equilibrium**:
`σ(J(E⁰)) = {-(ξ + μ), -μ, (α* + μ)(ℛ₀ - 1)}`. -/
theorem eigenvalueSet_jacobianMatrix_vaccinationDFE (Pi c β₁ β₂ : ℝ) {ξ αStar μ : ℝ}
    (hξ : 0 < ξ) (hαStar : 0 < αStar) (hμ : 0 < μ) :
    eigenvalueSet
        (jacobianMatrix (vaccinationVec Pi c β₁ β₂ ξ αStar μ) (vaccinationDFE Pi ξ μ)) =
      {((-(ξ + μ) : ℝ) : ℂ), ((-μ : ℝ) : ℂ),
        (((αStar + μ) * (vaccinationR0 Pi c β₁ β₂ ξ αStar μ - 1) : ℝ) : ℂ)} := by
  have hu : 1 + vaccinationDFE Pi ξ μ 2 ≠ 0 := by simp
  rw [jacobianMatrix_vaccinationVec Pi c β₁ β₂ ξ αStar μ hu,
    vaccinationJacobian_dfe Pi c β₁ β₂ hξ hαStar hμ]
  ext z
  rw [mem_eigenvalueSet_iff_det_eq_zero_three, mem_insert_iff, mem_insert_iff, mem_singleton_iff]
  have hdet : (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        (!![-(ξ + μ), 0, -(c * β₁ * (Pi / (μ + ξ))) + αStar;
            ξ, -μ, -(c * β₂ * (ξ * Pi / (μ * (μ + ξ))));
            0, 0, (αStar + μ) * (vaccinationR0 Pi c β₁ β₂ ξ αStar μ - 1)] :
          Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofRealHom).det =
      (z - ((-(ξ + μ) : ℝ) : ℂ)) * (z - ((-μ : ℝ) : ℂ)) *
        (z - (((αStar + μ) * (vaccinationR0 Pi c β₁ β₂ ξ αStar μ - 1) : ℝ) : ℂ)) := by
    rw [Matrix.det_fin_three]
    simp
  rw [hdet, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  tauto

/-- **Hyperbolicity characterization of `vaccinationDFE`**: `E⁰` is a hyperbolic equilibrium of
`vaccinationVec` if and only if `vaccinationR0 Pi c β₁ β₂ ξ αStar μ ≠ 1`. -/
theorem vaccinationDFE_isHyperbolic_iff (Pi c β₁ β₂ : ℝ) {ξ αStar μ : ℝ}
    (hξ : 0 < ξ) (hαStar : 0 < αStar) (hμ : 0 < μ) :
    ODE.IsHyperbolicEquilibrium (vaccinationVec Pi c β₁ β₂ ξ αStar μ) (vaccinationDFE Pi ξ μ) ↔
      vaccinationR0 Pi c β₁ β₂ ξ αStar μ ≠ 1 := by
  have hu : 1 + vaccinationDFE Pi ξ μ 2 ≠ 0 := by simp
  have hf0 := vaccinationVec_vaccinationDFE (Pi := Pi) (c := c) (β₁ := β₁) (β₂ := β₂)
    (αStar := αStar) hξ hμ
  have hf' := hasFDerivAt_vaccinationVec Pi c β₁ β₂ ξ αStar μ hu
  rw [ODE.isHyperbolicEquilibrium_euclidean_iff hf0 hf', Matrix.isSpectrallyHyperbolic_iff,
    ← jacobianMatrix_vaccinationVec Pi c β₁ β₂ ξ αStar μ hu]
  have heig := eigenvalueSet_jacobianMatrix_vaccinationDFE Pi c β₁ β₂ hξ hαStar hμ
  have hαμ : 0 < αStar + μ := add_pos hαStar hμ
  have hξμ : 0 < ξ + μ := add_pos hξ hμ
  refine ⟨fun hhyp hR1 ↦ ?_, fun hRne z hz ↦ ?_⟩
  · have hz : (((αStar + μ) * (vaccinationR0 Pi c β₁ β₂ ξ αStar μ - 1) : ℝ) : ℂ) ∈
        eigenvalueSet
          (jacobianMatrix (vaccinationVec Pi c β₁ β₂ ξ αStar μ) (vaccinationDFE Pi ξ μ)) := by
      rw [heig]; simp
    have hre := hhyp _ (mem_eigenvalueSet_iff.mp hz)
    simp [hR1] at hre
  · have hz' : z ∈ eigenvalueSet
        (jacobianMatrix (vaccinationVec Pi c β₁ β₂ ξ αStar μ) (vaccinationDFE Pi ξ μ)) :=
      mem_eigenvalueSet_iff.mpr hz
    rw [heig, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hz'
    rcases hz' with rfl | rfl | rfl
    · simp only [Complex.ofReal_re]; linarith
    · simp only [Complex.ofReal_re]; linarith
    · simp only [Complex.ofReal_re]
      exact mul_ne_zero hαμ.ne' (sub_ne_zero.mpr hRne)

/-- When `vaccinationR0 < 1`, the disease-free equilibrium `vaccinationDFE` is locally
asymptotically stable. -/
theorem vaccinationDFE_las_of_R0_lt_one (Pi c β₁ β₂ : ℝ) {ξ αStar μ : ℝ}
    (hξ : 0 < ξ) (hαStar : 0 < αStar) (hμ : 0 < μ)
    (hR0 : vaccinationR0 Pi c β₁ β₂ ξ αStar μ < 1) :
    ODE.IsLocallyAsymptoticallyStable
      (vaccinationVec Pi c β₁ β₂ ξ αStar μ) (vaccinationDFE Pi ξ μ) := by
  have hu : 1 + vaccinationDFE Pi ξ μ 2 ≠ 0 := by simp
  have hf' : HasFDerivAt (vaccinationVec Pi c β₁ β₂ ξ αStar μ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (jacobianMatrix (vaccinationVec Pi c β₁ β₂ ξ αStar μ) (vaccinationDFE Pi ξ μ)))
      (vaccinationDFE Pi ξ μ) := by
    rw [jacobianMatrix_vaccinationVec Pi c β₁ β₂ ξ αStar μ hu]
    exact hasFDerivAt_vaccinationVec Pi c β₁ β₂ ξ αStar μ hu
  refine continuousIndirectLyapunov_las
    (vaccinationVec_vaccinationDFE hξ hμ) hf' fun z hz ↦ ?_
  rw [eigenvalueSet_jacobianMatrix_vaccinationDFE Pi c β₁ β₂ hξ hαStar hμ,
    mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · simp only [Complex.ofReal_re]; linarith
  · simp only [Complex.ofReal_re]; linarith
  · simp only [Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg (add_pos hαStar hμ) (sub_neg.mpr hR0)

/-- When `1 < vaccinationR0`, the disease-free equilibrium `vaccinationDFE` is Lyapunov unstable. -/
theorem vaccinationDFE_unstable_of_one_lt_R0 (Pi c β₁ β₂ : ℝ) {ξ αStar μ : ℝ}
    (hξ : 0 < ξ) (hαStar : 0 < αStar) (hμ : 0 < μ)
    (hR0 : 1 < vaccinationR0 Pi c β₁ β₂ ξ αStar μ) :
    ¬ ODE.IsLyapunovStable
      (vaccinationVec Pi c β₁ β₂ ξ αStar μ) (vaccinationDFE Pi ξ μ) := by
  have hu : 1 + vaccinationDFE Pi ξ μ 2 ≠ 0 := by simp
  have hf' : HasFDerivAt (vaccinationVec Pi c β₁ β₂ ξ αStar μ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (jacobianMatrix (vaccinationVec Pi c β₁ β₂ ξ αStar μ) (vaccinationDFE Pi ξ μ)))
      (vaccinationDFE Pi ξ μ) := by
    rw [jacobianMatrix_vaccinationVec Pi c β₁ β₂ ξ αStar μ hu]
    exact hasFDerivAt_vaccinationVec Pi c β₁ β₂ ξ αStar μ hu
  refine continuousIndirectLyapunov_unstable (vaccinationVec_vaccinationDFE hξ hμ)
    (contDiffAt_vaccinationVec Pi c β₁ β₂ ξ αStar μ hu) hf'
    ⟨(((αStar + μ) * (vaccinationR0 Pi c β₁ β₂ ξ αStar μ - 1) : ℝ) : ℂ), ?_, ?_⟩
  · rw [eigenvalueSet_jacobianMatrix_vaccinationDFE Pi c β₁ β₂ hξ hαStar hμ]; simp
  · simp only [Complex.ofReal_re]
    exact mul_pos (add_pos hαStar hμ) (sub_pos.mpr hR0)

/-- **Uniqueness of the equilibrium in `ℝ³₊` when `c β₂ ≤ μ` and `ℛ₀ < 1`**: no endemic
equilibrium exists in the nonnegative orthant, so `equilibriumSetOn` equals
`{vaccinationDFE Pi ξ μ}`. -/
theorem vaccinationVec_equilibriumSetOn_eq_singleton_of_le_mu {Pi c β₁ β₂ ξ αStar μ : ℝ}
    (hPi : 0 < Pi) (hc : 0 < c) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hξ : 0 < ξ) (hαStar : 0 < αStar) (hμ : 0 < μ)
    (hle : c * β₂ ≤ μ) (hR0 : vaccinationR0 Pi c β₁ β₂ ξ αStar μ < 1) :
    equilibriumSetOn (vaccinationVec Pi c β₁ β₂ ξ αStar μ) (ODE.nonnegOrthant (Fin 3)) =
      {vaccinationDFE Pi ξ μ} := by
  ext u
  rw [mem_singleton_iff]
  refine ⟨fun hu ↦ ?_,
    fun h ↦ h ▸ vaccinationDFE_mem_equilibriumSetOn hPi hξ hμ⟩
  rcases mem_equilibriumSetOn_iff.mp hu with ⟨hu_orth, hfu⟩
  have hI_nn : 0 ≤ u 2 := hu_orth 2
  have hf0 : vaccinationVec Pi c β₁ β₂ ξ αStar μ u 0 = 0 := by rw [hfu]; rfl
  have hf1 : vaccinationVec Pi c β₁ β₂ ξ αStar μ u 1 = 0 := by rw [hfu]; rfl
  have hf2 : vaccinationVec Pi c β₁ β₂ ξ αStar μ u 2 = 0 := by rw [hfu]; rfl
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · have hI : u 2 = 0 := hI0.symm
    have hμξ_pos : 0 < μ + ξ := add_pos hμ hξ
    simp only [vaccinationVec_apply_zero, hI, mul_zero, zero_div, zero_mul, sub_zero,
      add_zero] at hf0
    have hS : u 0 = Pi / (μ + ξ) := by rw [eq_div_iff hμξ_pos.ne']; linarith
    simp only [vaccinationVec_apply_one, hI, mul_zero, zero_div, zero_mul, sub_zero, hS] at hf1
    have hV : u 1 = ξ * Pi / (μ * (μ + ξ)) := by
      rw [eq_div_iff (mul_pos hμ hμξ_pos).ne']
      have hmul : ξ * (Pi / (μ + ξ)) * (μ + ξ) = μ * u 1 * (μ + ξ) := by
        linear_combination (μ + ξ) * hf1
      rw [mul_assoc, div_mul_cancel₀ _ hμξ_pos.ne'] at hmul
      linarith
    ext i
    fin_cases i
    · simpa only [Fin.zero_eta, vaccinationDFE_apply_zero] using hS
    · simpa only [Fin.mk_one, vaccinationDFE_apply_one] using hV
    · simpa only [Fin.reduceFinMk, vaccinationDFE_apply_two] using hI
  · exfalso
    have h1I : 0 < 1 + u 2 := by linarith
    have hgcl := (satisfiesGCL_iff.mp
      (vaccinationVec_satisfiesGCL (c := c) (β₁ := β₁) (β₂ := β₂) (ξ := ξ) (αStar := αStar)
        hPi hμ)).2.2 u
    rw [hfu] at hgcl
    simp only [totalPop_apply, Fin.sum_univ_three, PiLp.zero_apply, add_zero] at hgcl
    have hSV : μ * (u 0 + u 1) = Pi - μ * u 2 := by linarith
    rw [vaccinationVec_apply_one] at hf1
    have hf1_cleared : ξ * (1 + u 2) * u 0 = ((c * β₂ + μ) * u 2 + μ) * u 1 := by
      have h := congrArg (· * (1 + u 2)) hf1
      simp only [zero_mul] at h
      field_simp [h1I.ne'] at h
      linarith
    rw [vaccinationVec_apply_two] at hf2
    have hf2_cleared : c * β₁ * u 0 + c * β₂ * u 1 = (αStar + μ) * (1 + u 2) := by
      have h := congrArg (· * (1 + u 2)) hf2
      simp only [zero_mul] at h
      field_simp [h1I.ne'] at h
      exact mul_left_cancel₀ hI_pos.ne' (by linarith)
    set DV : ℝ := (c * β₂ + μ) * u 2 + μ
    set W : ℝ := (c * β₂ + μ + ξ) * u 2 + (μ + ξ)
    have hS_rel : μ * W * u 0 = DV * (Pi - μ * u 2) := by
      calc μ * W * u 0
          = μ * (DV * u 0 + ξ * (1 + u 2) * u 0) := by dsimp [W, DV]; ring
        _ = μ * (DV * u 0 + DV * u 1) := by rw [hf1_cleared]
        _ = DV * (μ * (u 0 + u 1)) := by ring
        _ = DV * (Pi - μ * u 2) := by rw [hSV]
    have hV_rel : μ * W * u 1 = ξ * (1 + u 2) * (Pi - μ * u 2) := by
      have hDV_pos : 0 < DV := by dsimp [DV]; positivity
      apply mul_left_cancel₀ hDV_pos.ne'
      calc DV * (μ * W * u 1)
          = μ * W * (DV * u 1) := by ring
        _ = μ * W * (ξ * (1 + u 2) * u 0) := by rw [← hf1_cleared]
        _ = ξ * (1 + u 2) * (μ * W * u 0) := by ring
        _ = ξ * (1 + u 2) * (DV * (Pi - μ * u 2)) := by rw [hS_rel]
        _ = DV * (ξ * (1 + u 2) * (Pi - μ * u 2)) := by ring
    have hquad_eq : (Pi - μ * u 2) * (c * β₁ * DV + c * β₂ * ξ * (1 + u 2)) -
        μ * (αStar + μ) * (1 + u 2) * W = 0 := by
      calc (Pi - μ * u 2) * (c * β₁ * DV + c * β₂ * ξ * (1 + u 2)) -
            μ * (αStar + μ) * (1 + u 2) * W
          = c * β₁ * (DV * (Pi - μ * u 2)) +
              c * β₂ * (ξ * (1 + u 2) * (Pi - μ * u 2)) -
              μ * W * ((αStar + μ) * (1 + u 2)) := by ring
        _ = c * β₁ * (μ * W * u 0) + c * β₂ * (μ * W * u 1) -
              μ * W * (c * β₁ * u 0 + c * β₂ * u 1) := by
            rw [← hS_rel, ← hV_rel, hf2_cleared]
        _ = 0 := by ring
    set K₀ : ℝ := c * β₁ * μ + c * β₂ * ξ
    set K₁ : ℝ := c * β₁ * (c * β₂ + μ) + c * β₂ * ξ
    have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
    have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
    have hR0_ineq : Pi * K₀ < μ * (αStar + μ) * (μ + ξ) := by
      have hden_pos : 0 < μ * (μ + αStar) * (μ + ξ) := by positivity
      have hR0_eq : vaccinationR0 Pi c β₁ β₂ ξ αStar μ =
          Pi * K₀ / (μ * (μ + αStar) * (μ + ξ)) := by
        rw [vaccinationR0_def]; dsimp [K₀]
        have : μ ≠ 0 := hμ.ne'
        have : μ + αStar ≠ 0 := (add_pos hμ hαStar).ne'
        have : μ + ξ ≠ 0 := (add_pos hμ hξ).ne'
        field_simp
      rw [hR0_eq, div_lt_one hden_pos] at hR0
      linarith
    have hK₁_le : K₁ ≤ 2 * K₀ := by
      dsimp [K₁, K₀]
      have hcβ : c * β₁ * (c * β₂) ≤ c * β₁ * μ :=
        mul_le_mul_of_nonneg_left hle (mul_pos hc hβ₁).le
      have hβξ : 0 ≤ c * β₂ * ξ := by positivity
      linarith
    set A₂ : ℝ := -μ * K₁ - μ * (αStar + μ) * (c * β₂ + μ + ξ)
    set A₁ : ℝ := Pi * K₁ - μ * K₀ - μ * (αStar + μ) * (c * β₂ + 2 * (μ + ξ))
    set A₀ : ℝ := Pi * K₀ - μ * (αStar + μ) * (μ + ξ)
    have hpoly : (Pi - μ * u 2) * (c * β₁ * DV + c * β₂ * ξ * (1 + u 2)) -
        μ * (αStar + μ) * (1 + u 2) * W = A₂ * u 2 ^ 2 + A₁ * u 2 + A₀ := by
      dsimp [DV, W, K₀, K₁, A₂, A₁, A₀]; ring
    have hA₂_neg : A₂ < 0 := by
      have : 0 < μ * K₁ + μ * (αStar + μ) * (c * β₂ + μ + ξ) := by positivity
      dsimp [A₂]; linarith
    have hA₁_neg : A₁ < 0 := by
      have hPiK₁ : Pi * K₁ ≤ Pi * (2 * K₀) := mul_le_mul_of_nonneg_left hK₁_le hPi.le
      have hterm : 0 < μ * K₀ + μ * (αStar + μ) * (c * β₂) := by positivity
      dsimp [A₁]; linarith
    have hA₀_neg : A₀ < 0 := by dsimp [A₀]; linarith
    rw [hpoly] at hquad_eq
    have hsq_term : A₂ * u 2 ^ 2 < 0 := mul_neg_of_neg_of_pos hA₂_neg (sq_pos_of_pos hI_pos)
    have hlin_term : A₁ * u 2 < 0 := mul_neg_of_neg_of_pos hA₁_neg hI_pos
    linarith only [hquad_eq, hsq_term, hlin_term, hA₀_neg]

/-- **Sharp Condition `(C2)` on `ℝ³₊` for the vaccination model**: whenever `c β₂ ≤ μ` and
`vaccinationR0 < 1`, `SatisfiesConditionC2On` holds on `ODE.nonnegOrthant (Fin 3)`. -/
theorem vaccinationVec_satisfiesConditionC2On_of_le_mu {Pi c β₁ β₂ ξ αStar μ : ℝ}
    (hPi : 0 < Pi) (hc : 0 < c) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hξ : 0 < ξ) (hαStar : 0 < αStar) (hμ : 0 < μ)
    (hle : c * β₂ ≤ μ) (hR0 : vaccinationR0 Pi c β₁ β₂ ξ αStar μ < 1) :
    SatisfiesConditionC2On (vaccinationVec Pi c β₁ β₂ ξ αStar μ) (ODE.nonnegOrthant (Fin 3)) := by
  rw [satisfiesConditionC2On_iff,
    vaccinationVec_equilibriumSetOn_eq_singleton_of_le_mu hPi hc hβ₁ hβ₂ hξ hαStar hμ hle hR0]
  refine ⟨finite_singleton _, fun y hy ↦ ?_⟩
  rw [mem_singleton_iff.mp hy, vaccinationDFE_isHyperbolic_iff Pi c β₁ β₂ hξ hαStar hμ]
  exact hR0.ne

/-- When `c β₂ ≤ μ` and `vaccinationR0 < 1`, the locally asymptotically stable equilibrium set
of `vaccinationVec` in `ℝ³₊` is `{vaccinationDFE Pi ξ μ}`. -/
theorem vaccinationVec_stableEquilibriumSetOn_of_le_mu {Pi c β₁ β₂ ξ αStar μ : ℝ}
    (hPi : 0 < Pi) (hc : 0 < c) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hξ : 0 < ξ) (hαStar : 0 < αStar) (hμ : 0 < μ)
    (hle : c * β₂ ≤ μ) (hR0 : vaccinationR0 Pi c β₁ β₂ ξ αStar μ < 1) :
    stableEquilibriumSetOn (vaccinationVec Pi c β₁ β₂ ξ αStar μ) (ODE.nonnegOrthant (Fin 3)) =
      {vaccinationDFE Pi ξ μ} := by
  ext y
  rw [mem_stableEquilibriumSetOn_iff, ← mem_equilibriumSetOn_iff,
    vaccinationVec_equilibriumSetOn_eq_singleton_of_le_mu hPi hc hβ₁ hβ₂ hξ hαStar hμ hle hR0,
    mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ vaccinationDFE_las_of_R0_lt_one Pi c β₁ β₂ hξ hαStar hμ hR0⟩⟩

/-- **Counterexample to sufficiency of `ℛ₀ ≠ 1` alone for Condition `(C2)`**: for positive
parameters `(Pi, c, β₁, β₂, ξ, α*, μ) = (4/3, 1, 40, 2, 3, 143/4, 1/4)`, `ℛ₀ = 256 / 351 ≠ 1`
(`< 1`), yet `u_ce = (1, 4, 1/3)` has strictly positive entries, lies in
`equilibriumSetOn f_ce ℝ³₊`, has `det(J(u_ce)) = 0`, is not hyperbolic, and violates both
`SatisfiesConditionC2On` on `ℝ³₊` and global `SatisfiesConditionC2`. -/
theorem vaccination_c2_counterexample :
    let f_ce := vaccinationVec (4 / 3) 1 40 2 3 (143 / 4) (1 / 4)
    let R0_ce := vaccinationR0 (4 / 3) 1 40 2 3 (143 / 4) (1 / 4)
    let u_ce : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 4, 1 / 3]
    R0_ce = 256 / 351 ∧
      R0_ce ≠ 1 ∧
      (∀ i : Fin 3, 0 < u_ce i) ∧
      u_ce ∈ equilibriumSetOn f_ce (ODE.nonnegOrthant (Fin 3)) ∧
      (jacobianMatrix f_ce u_ce).det = 0 ∧
      ¬ ODE.IsHyperbolicEquilibrium f_ce u_ce ∧
      ¬ SatisfiesConditionC2On f_ce (ODE.nonnegOrthant (Fin 3)) ∧
      ¬ SatisfiesConditionC2 f_ce := by
  intro f_ce R0_ce u_ce
  have hR0 : R0_ce = 256 / 351 := by
    dsimp [R0_ce]; rw [vaccinationR0_def]; norm_num
  have hpos : ∀ i : Fin 3, 0 < u_ce i := fun i ↦ by
    fin_cases i <;> dsimp [u_ce] <;> norm_num
  have horth : u_ce ∈ ODE.nonnegOrthant (Fin 3) := fun i ↦ (hpos i).le
  have hfu : f_ce u_ce = 0 := by
    ext i
    fin_cases i <;> simp [f_ce, u_ce] <;> norm_num
  have heqOn : u_ce ∈ equilibriumSetOn f_ce (ODE.nonnegOrthant (Fin 3)) :=
    mem_equilibriumSetOn_iff.mpr ⟨horth, hfu⟩
  have hu2 : 1 + u_ce 2 ≠ 0 := by dsimp [u_ce]; norm_num
  have hdet : (jacobianMatrix f_ce u_ce).det = 0 := by
    dsimp [f_ce]
    rw [jacobianMatrix_vaccinationVec (4 / 3) 1 40 2 3 (143 / 4) (1 / 4) hu2, Matrix.det_fin_three]
    dsimp [vaccinationJacobian, u_ce]
    norm_num
  have hnot_hyp : ¬ ODE.IsHyperbolicEquilibrium f_ce u_ce := by
    intro hhyp
    have hf' : HasFDerivAt f_ce (Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix f_ce u_ce))
        u_ce := by
      dsimp [f_ce]
      rw [jacobianMatrix_vaccinationVec (4 / 3) 1 40 2 3 (143 / 4) (1 / 4) hu2]
      exact hasFDerivAt_vaccinationVec (4 / 3) 1 40 2 3 (143 / 4) (1 / 4) hu2
    have hsh : (jacobianMatrix f_ce u_ce).IsSpectrallyHyperbolic :=
      (ODE.isHyperbolicEquilibrium_euclidean_iff hfu hf').mp hhyp
    have hzero_eig : (0 : ℂ) ∈ eigenvalueSet (jacobianMatrix f_ce u_ce) := by
      dsimp [f_ce]
      rw [mem_eigenvalueSet_iff_det_eq_zero_three,
        jacobianMatrix_vaccinationVec (4 / 3) 1 40 2 3 (143 / 4) (1 / 4) hu2,
        Matrix.det_fin_three]
      simp [vaccinationJacobian, u_ce]
      norm_num
    exact Matrix.isSpectrallyHyperbolic_iff.mp hsh 0 (mem_eigenvalueSet_iff.mp hzero_eig)
      Complex.zero_re
  have hnot_c2On : ¬ SatisfiesConditionC2On f_ce (ODE.nonnegOrthant (Fin 3)) :=
    fun hc2 ↦ hnot_hyp ((satisfiesConditionC2On_iff.mp hc2).2 u_ce heqOn)
  have hnot_c2 : ¬ SatisfiesConditionC2 f_ce :=
    fun hc2 ↦ hnot_hyp ((satisfiesConditionC2_iff.mp hc2).2 u_ce (mem_equilibriumSet_iff.mpr hfu))
  exact ⟨hR0, by rw [hR0]; norm_num, hpos, heqOn, hdet, hnot_hyp, hnot_c2On, hnot_c2⟩

end LinearizationAndC2

/-! ### 3. Concrete Benchmark Parameters, Thresholds, Positivity Counterexample, and NSFD -/

section ConcreteVaccinationBenchmark

/-- Benchmark vaccination vector field for
`(Pi, c, β₁, β₂, ξ, α*, μ) = (700, 8, 10⁻⁴, 10⁻⁶, 95/100, 95/100, 3/100)`. -/
noncomputable def vaccTestVec (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vaccinationVec 700 8 (1 / 10000) (1 / 1000000) (95 / 100) (95 / 100) (3 / 100) u

theorem vaccTestVec_def :
    vaccTestVec =
      vaccinationVec 700 8 (1 / 10000) (1 / 1000000) (95 / 100) (95 / 100) (3 / 100) := by rfl

@[simp]
theorem vaccTestVec_apply (u : EuclideanSpace ℝ (Fin 3)) :
    vaccTestVec u =
      vaccinationVec 700 8 (1 / 10000) (1 / 1000000) (95 / 100) (95 / 100) (3 / 100) u := by rfl

/-- Disease-free equilibrium `E⁰ = (5000/7, 475000/21, 0)` of `vaccTestVec`. -/
noncomputable def vaccTestDFE : EuclideanSpace ℝ (Fin 3) :=
  vaccinationDFE 700 (95 / 100) (3 / 100)

theorem vaccTestDFE_def : vaccTestDFE = vaccinationDFE 700 (95 / 100) (3 / 100) := by rfl

theorem vaccTestDFE_eq :
    vaccTestDFE = WithLp.toLp 2 ![5000 / 7, 475000 / 21, 0] := by
  ext i; fin_cases i <;> simp [vaccTestDFE_def, vaccinationDFE] <;> norm_num

/-- Exact basic reproduction number `ℛ₀ = 790 / 1029` (`< 1`) for the benchmark parameters. -/
theorem vaccTest_R0 :
    vaccinationR0 700 8 (1 / 10000) (1 / 1000000) (95 / 100) (95 / 100) (3 / 100) =
      790 / 1029 := by
  rw [vaccinationR0_def]; norm_num

theorem vaccTest_R0_lt_one :
    vaccinationR0 700 8 (1 / 10000) (1 / 1000000) (95 / 100) (95 / 100) (3 / 100) < 1 := by
  rw [vaccTest_R0]; norm_num

/-- `vaccTestDFE` is the unique equilibrium of `vaccTestVec` in `ℝ³₊`. -/
theorem vaccTest_equilibriumSetOn :
    equilibriumSetOn vaccTestVec (ODE.nonnegOrthant (Fin 3)) = {vaccTestDFE} := by
  rw [vaccTestVec_def, vaccTestDFE_def]
  exact vaccinationVec_equilibriumSetOn_eq_singleton_of_le_mu (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    vaccTest_R0_lt_one

/-- `vaccTestVec` satisfies `SatisfiesConditionC2On` on `ℝ³₊`. -/
theorem vaccTest_satisfiesConditionC2On :
    SatisfiesConditionC2On vaccTestVec (ODE.nonnegOrthant (Fin 3)) := by
  rw [vaccTestVec_def]
  exact vaccinationVec_satisfiesConditionC2On_of_le_mu (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    vaccTest_R0_lt_one

/-- `vaccTestDFE` is locally asymptotically stable for `vaccTestVec`. -/
theorem vaccTestDFE_las : ODE.IsLocallyAsymptoticallyStable vaccTestVec vaccTestDFE := by
  rw [vaccTestVec_def, vaccTestDFE_def]
  exact vaccinationDFE_las_of_R0_lt_one 700 8 (1 / 10000) (1 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) vaccTest_R0_lt_one

/-- The locally asymptotically stable equilibrium set of `vaccTestVec` in `ℝ³₊` is
`{vaccTestDFE}`. -/
theorem vaccTest_stableEquilibriumSetOn :
    stableEquilibriumSetOn vaccTestVec (ODE.nonnegOrthant (Fin 3)) = {vaccTestDFE} := by
  rw [vaccTestVec_def, vaccTestDFE_def]
  exact vaccinationVec_stableEquilibriumSetOn_of_le_mu (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    vaccTest_R0_lt_one

/-- Exact Jacobian eigenvalues `{-49/50, -3/100, -239/1050}` of `vaccTestVec` at `vaccTestDFE`. -/
theorem vaccTest_eigenvalueSet :
    eigenvalueSet (jacobianMatrix vaccTestVec vaccTestDFE) =
      {(-49 / 50 : ℂ), (-3 / 100 : ℂ), (-239 / 1050 : ℂ)} := by
  rw [vaccTestVec_def, vaccTestDFE_def,
    eigenvalueSet_jacobianMatrix_vaccinationDFE 700 8 (1 / 10000) (1 / 1000000)
      (by norm_num) (by norm_num) (by norm_num),
    vaccTest_R0]
  norm_num

/-- Exact Condition `(C1)` constant `α = 613 / 625` (`= 0.9808`) for the benchmark parameters. -/
theorem vaccTest_alpha :
    vaccinationAlpha 8 (1 / 10000) (1 / 1000000) (95 / 100) (95 / 100) (3 / 100) = 613 / 625 := by
  rw [vaccinationAlpha_def]; norm_num

/-- Exact positivity threshold `m_P = 613 / 625` (`= 0.9808`) for the benchmark parameters. -/
theorem vaccTest_mP :
    mP (vaccinationAlpha 8 (1 / 10000) (1 / 1000000) (95 / 100) (95 / 100) (3 / 100)) =
      613 / 625 := by
  rw [mP_apply, vaccTest_alpha]; norm_num

private lemma spectralRatio_ofReal_neg {r : ℝ} (hr : r < 0) :
    -‖(r : ℂ)‖ ^ 2 / (2 * (r : ℂ).re) = -r / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr, Complex.ofReal_re]
  have hr2 : 2 * r ≠ 0 := by linarith
  field_simp

private lemma vaccTest_lasSpectrumOn :
    lasSpectrumOn vaccTestVec (ODE.nonnegOrthant (Fin 3)) =
      {(-49 / 50 : ℂ), (-3 / 100 : ℂ), (-239 / 1050 : ℂ)} := by
  rw [lasSpectrumOn_def, vaccTest_stableEquilibriumSetOn, biUnion_singleton,
    vaccTest_eigenvalueSet]

/-- Exact LAS threshold `m_S(ℝ³₊) = 49 / 100` (`= 0.49`) for `vaccTestVec`. -/
theorem vaccTest_mSOn : mSOn vaccTestVec (ODE.nonnegOrthant (Fin 3)) = 49 / 100 := by
  have hc2 := vaccTest_satisfiesConditionC2On
  refine le_antisymm ?_ ?_
  · rw [mSOn_le_iff hc2 (by norm_num)]
    intro z hz
    rw [vaccTest_lasSpectrumOn, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · have h := spectralRatio_ofReal_neg (show (-49 / 50 : ℝ) < 0 by norm_num)
      push_cast at h; rw [h]; norm_num
    · have h := spectralRatio_ofReal_neg (show (-3 / 100 : ℝ) < 0 by norm_num)
      push_cast at h; rw [h]; norm_num
    · have h := spectralRatio_ofReal_neg (show (-239 / 1050 : ℝ) < 0 by norm_num)
      push_cast at h; rw [h]; norm_num
  · have hz : (-49 / 50 : ℂ) ∈ lasSpectrumOn vaccTestVec (ODE.nonnegOrthant (Fin 3)) := by
      rw [vaccTest_lasSpectrumOn]; simp
    have hle := le_mSOn_of_mem hc2 hz
    have h := spectralRatio_ofReal_neg (show (-49 / 50 : ℝ) < 0 by norm_num)
    push_cast at h; rw [h] at hle; linarith

/-- Exact GCL threshold `m_GCL = 3 / 100` (`= 0.03`) for the benchmark parameters. -/
theorem vaccTest_mGCL : mGCL (3 / 100) = 3 / 100 := by
  rw [mGCL_apply]

/-- Exact combined NSFD threshold `max(max(m_P, m_S(ℝ³₊)), m_GCL) = 613 / 625` (`= 0.9808`). -/
theorem vaccTest_threshold_max :
    max (max
        (mP (vaccinationAlpha 8 (1 / 10000) (1 / 1000000) (95 / 100) (95 / 100) (3 / 100)))
        (mSOn vaccTestVec (ODE.nonnegOrthant (Fin 3))))
      (mGCL (3 / 100)) = 613 / 625 := by
  rw [vaccTest_mP, vaccTest_mSOn, vaccTest_mGCL]; norm_num

/-- **Counterexample to positivity preservation at the rounded parameter `m = 98 / 100` (`0.98`)**:
with standard denominator `φ = id`, initial state `y₀ = (2000000, 0, 1) ∈ ℝ³₊`, and step size
`Δt = 30000 > 0`, the first NSFD step has susceptible component `-971500 / 29401 < 0`, so
`¬ PreservesPositivity (nsfdStep vaccTestVec (98 / 100) id)`. -/
theorem vaccTest_m_098_not_preservesPositivity :
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2000000, 0, 1]
    y₀ ∈ ODE.nonnegOrthant (Fin 3) ∧
      nsfdStep vaccTestVec (98 / 100) id 30000 y₀ 0 = -971500 / 29401 ∧
      nsfdStep vaccTestVec (98 / 100) id 30000 y₀ 0 < 0 ∧
      ¬ PreservesPositivity (nsfdStep vaccTestVec (98 / 100) id) := by
  intro y₀
  have hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin 3) := fun i ↦ by
    fin_cases i <;> dsimp [y₀] <;> norm_num
  have hval : nsfdStep vaccTestVec (98 / 100) id 30000 y₀ 0 = -971500 / 29401 := by
    rw [nsfdStep_apply_coord, vaccTestVec_apply, vaccinationVec_apply_zero]
    dsimp [y₀]; norm_num
  have hneg : nsfdStep vaccTestVec (98 / 100) id 30000 y₀ 0 < 0 := by rw [hval]; norm_num
  refine ⟨hy₀, hval, hneg, fun hpos ↦ ?_⟩
  have hstep := (preservesPositivity_iff.mp hpos) 30000 (by norm_num) y₀ hy₀ 1 0
  rw [Function.iterate_one] at hstep
  linarith

private lemma vaccTest_contDiffAt_on_eq :
    ∀ y ∈ equilibriumSetOn vaccTestVec (ODE.nonnegOrthant (Fin 3)),
      ContDiffAt ℝ 1 vaccTestVec y := by
  intro y hy
  have hy2 : 0 ≤ y 2 := (mem_equilibriumSetOn_iff.mp hy).1 2
  rw [vaccTestVec_def]
  exact contDiffAt_vaccinationVec 700 8 (1 / 10000) (1 / 1000000) (95 / 100) (95 / 100) (3 / 100)
    (by linarith)

/-- **Sharp Simultaneous NSFD Dynamic Consistency for the Benchmark Vaccination Model**:
for every `m ≥ 613 / 625` and every positive denominator function `φ`, `nsfdStep vaccTestVec m φ`
simultaneously preserves positivity on `ℝ³₊`, equilibria and LAS on `ℝ³₊`, and the GCL with
`(Pi, μ) = (700, 3 / 100)`. -/
theorem vaccTest_nsfd_dynamic_consistency {m : ℝ} {phi : ℝ → ℝ}
    (hm : 613 / 625 ≤ m) (hphi : IsPositiveDenominator phi) :
    PreservesPositivity (nsfdStep vaccTestVec m phi) ∧
      PreservesLASOn vaccTestVec (ODE.nonnegOrthant (Fin 3)) (nsfdStep vaccTestVec m phi) ∧
      PreservesGCL 700 (3 / 100) (nsfdStep vaccTestVec m phi) := by
  have hc1 : SatisfiesConditionC1 vaccTestVec
      (vaccinationAlpha 8 (1 / 10000) (1 / 1000000) (95 / 100) (95 / 100) (3 / 100)) := by
    rw [vaccTestVec_def]
    exact vaccinationVec_satisfiesConditionC1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hgcl : SatisfiesGCL vaccTestVec 700 (3 / 100) := by
    rw [vaccTestVec_def]
    exact vaccinationVec_satisfiesGCL (by norm_num) (by norm_num)
  have hm' : max (max
      (mP (vaccinationAlpha 8 (1 / 10000) (1 / 1000000) (95 / 100) (95 / 100) (3 / 100)))
      (mSOn vaccTestVec (ODE.nonnegOrthant (Fin 3)))) (mGCL (3 / 100)) ≤ m := by
    rw [vaccTest_threshold_max]; exact hm
  exact nsfd_simultaneous_dynamic_consistencyOn hc1 vaccTest_satisfiesConditionC2On
    vaccTest_contDiffAt_on_eq hgcl hphi hm'

/-- Specialization of `vaccTest_nsfd_dynamic_consistency` to the standard denominator `φ = id` for
any `m ≥ 613 / 625`. -/
theorem vaccTest_nsfd_id_dynamic_consistency {m : ℝ} (hm : 613 / 625 ≤ m) :
    PreservesPositivity (nsfdStep vaccTestVec m id) ∧
      PreservesLASOn vaccTestVec (ODE.nonnegOrthant (Fin 3)) (nsfdStep vaccTestVec m id) ∧
      PreservesGCL 700 (3 / 100) (nsfdStep vaccTestVec m id) :=
  vaccTest_nsfd_dynamic_consistency hm (isAsymptoticDenominator_iff.mp isAsymptoticDenominator_id).1

/-- **Sharp Nonstandard Euler Dynamic Consistency for `τ ≥ 613 / 625`**:
`nonstandardEulerStep vaccTestVec (expDenominator τ)` simultaneously preserves positivity on
`ℝ³₊`, equilibria and LAS on `ℝ³₊`, and the GCL with `(Pi, μ) = (700, 3 / 100)`. -/
theorem vaccTest_nonstandardEuler_dynamic_consistency_of_ge {τ : ℝ} (hτ : 613 / 625 ≤ τ) :
    PreservesPositivity (nonstandardEulerStep vaccTestVec (expDenominator τ)) ∧
      PreservesLASOn vaccTestVec (ODE.nonnegOrthant (Fin 3))
        (nonstandardEulerStep vaccTestVec (expDenominator τ)) ∧
      PreservesGCL 700 (3 / 100) (nonstandardEulerStep vaccTestVec (expDenominator τ)) := by
  have hτ_pos : 0 < τ := by linarith
  obtain ⟨hasymp, hlt_inv⟩ := isAsymptoticDenominator_expDenominator hτ_pos
  have hphi_pos : IsPositiveDenominator (expDenominator τ) :=
    (isAsymptoticDenominator_iff.mp hasymp).1
  have hinv_le : τ⁻¹ ≤ 625 / 613 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 613 / 625) hτ
    norm_num at h; exact h
  have hc1 : SatisfiesConditionC1 vaccTestVec
      (vaccinationAlpha 8 (1 / 10000) (1 / 1000000) (95 / 100) (95 / 100) (3 / 100)) := by
    rw [vaccTestVec_def]
    exact vaccinationVec_satisfiesConditionC1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hgcl : SatisfiesGCL vaccTestVec 700 (3 / 100) := by
    rw [vaccTestVec_def]
    exact vaccinationVec_satisfiesGCL (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · refine nonstandardEuler_preservesPositivity hc1 hphi_pos fun dt hdt ↦ ?_
    rw [ofReal_lt_phiP_iff, vaccTest_alpha]
    intro _; linarith [hlt_inv dt hdt]
  · refine nonstandardEuler_preservesLASOn vaccTest_satisfiesConditionC2On
      vaccTest_contDiffAt_on_eq hphi_pos fun dt hdt ↦ ?_
    have hne : (lasSpectrumOn vaccTestVec (ODE.nonnegOrthant (Fin 3))).Nonempty := by
      rw [vaccTest_lasSpectrumOn]; exact insert_nonempty _ _
    rw [phiSOn_eq_ofReal_inv_mSOn vaccTest_satisfiesConditionC2On vaccTest_contDiffAt_on_eq hne,
      vaccTest_mSOn, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    linarith [hlt_inv dt hdt]
  · refine nonstandardEuler_preservesGCL hgcl hphi_pos (Or.inl fun dt hdt ↦ ?_)
    rw [phiGCL_apply]; linarith [hlt_inv dt hdt]

/-- **Nonstandard Euler Dynamic Consistency for `τ > 625 / 613` (including `τ = 51 / 50 = 1.02`)**:
for every `τ > 625 / 613`, `nonstandardEulerStep vaccTestVec (expDenominator τ)` simultaneously
preserves positivity on `ℝ³₊`, equilibria and LAS on `ℝ³₊`, and the GCL with
`(Pi, μ) = (700, 3 / 100)`. -/
theorem vaccTest_nonstandardEuler_dynamic_consistency {τ : ℝ} (hτ : 625 / 613 < τ) :
    PreservesPositivity (nonstandardEulerStep vaccTestVec (expDenominator τ)) ∧
      PreservesLASOn vaccTestVec (ODE.nonnegOrthant (Fin 3))
        (nonstandardEulerStep vaccTestVec (expDenominator τ)) ∧
      PreservesGCL 700 (3 / 100) (nonstandardEulerStep vaccTestVec (expDenominator τ)) :=
  vaccTest_nonstandardEuler_dynamic_consistency_of_ge (by linarith)

/-- Concrete `τ = 51 / 50` (`= 1.02 > 625 / 613`) dynamic consistency instance for the
nonstandard Euler scheme. -/
theorem vaccTest_nonstandardEuler_102_dynamic_consistency :
    (625 / 613 : ℝ) < 51 / 50 ∧
      PreservesPositivity (nonstandardEulerStep vaccTestVec (expDenominator (51 / 50))) ∧
      PreservesLASOn vaccTestVec (ODE.nonnegOrthant (Fin 3))
        (nonstandardEulerStep vaccTestVec (expDenominator (51 / 50))) ∧
      PreservesGCL 700 (3 / 100) (nonstandardEulerStep vaccTestVec (expDenominator (51 / 50))) :=
  ⟨by norm_num, vaccTest_nonstandardEuler_dynamic_consistency (by norm_num)⟩

/-- **Standard Euler instability and positivity loss at `Δt = 5 / 2` (`2.5`, Figure 5a)**:
the standard Euler scheme `nonstandardEulerStep vaccTestVec id (5 / 2)` is Lyapunov unstable at
`vaccTestDFE`, and starting from the benchmark initial state `y₀ = (5000, 20000, 1000) ∈ ℝ³₊`
produces a negative susceptible component `-3138125 / 1001 < 0` in one step, violating
`PreservesPositivity`. -/
theorem vaccTest_standardEuler_pathology :
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![5000, 20000, 1000]
    ¬ Dynamics.IsDiscreteLyapunovStable (nonstandardEulerStep vaccTestVec id (5 / 2)) vaccTestDFE ∧
      y₀ ∈ ODE.nonnegOrthant (Fin 3) ∧
      nonstandardEulerStep vaccTestVec id (5 / 2) y₀ 0 = -3138125 / 1001 ∧
      nonstandardEulerStep vaccTestVec id (5 / 2) y₀ 0 < 0 ∧
      ¬ PreservesPositivity (nonstandardEulerStep vaccTestVec id) := by
  intro y₀
  have hdt_ne : (5 / 2 : ℝ) ≠ 0 := by norm_num
  have hu_mem : vaccTestDFE ∈ equilibriumSetOn vaccTestVec (ODE.nonnegOrthant (Fin 3)) := by
    rw [vaccTest_equilibriumSetOn]; exact mem_singleton _
  have hf0 : vaccTestVec vaccTestDFE = 0 := (mem_equilibriumSetOn_iff.mp hu_mem).2
  have hg0 : nonstandardEulerStep vaccTestVec id (5 / 2) vaccTestDFE = vaccTestDFE :=
    (nonstandardEulerStep_eq_self_iff (phi := id) (dt := 5 / 2) hdt_ne).mpr hf0
  have hf_c1 : ContDiffAt ℝ 1 vaccTestVec vaccTestDFE :=
    vaccTest_contDiffAt_on_eq vaccTestDFE hu_mem
  set J : Matrix (Fin 3) (Fin 3) ℝ := jacobianMatrix vaccTestVec vaccTestDFE
  have hfJ : HasFDerivAt vaccTestVec (Matrix.toEuclideanCLM (𝕜 := ℝ) J) vaccTestDFE := by
    rw [toEuclideanCLM_jacobianMatrix]
    exact (hf_c1.differentiableAt one_ne_zero).hasFDerivAt
  have hgJ : HasFDerivAt (nonstandardEulerStep vaccTestVec id (5 / 2))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + id (5 / 2 : ℝ) • J)) vaccTestDFE :=
    hasFDerivAt_nonstandardEulerStep id (5 / 2) hfJ
  have hz₀ : (-49 / 50 : ℂ) ∈ eigenvalueSet J := by
    change (-49 / 50 : ℂ) ∈ eigenvalueSet (jacobianMatrix vaccTestVec vaccTestDFE)
    rw [vaccTest_eigenvalueSet]; simp
  have hμ_mem : 1 + ((5 / 2 : ℝ) : ℂ) * (-49 / 50 : ℂ) ∈
      eigenvalueSet (1 + id (5 / 2 : ℝ) • J) :=
    (mem_eigenvalueSet_iff_one_add_mul_mem (Φ := id (5 / 2 : ℝ)) hdt_ne).mp hz₀
  have hμ_gt : 1 < ‖1 + ((5 / 2 : ℝ) : ℂ) * (-49 / 50 : ℂ)‖ := by
    rw [show (1 : ℂ) + ((5 / 2 : ℝ) : ℂ) * (-49 / 50 : ℂ) = ((-29 / 20 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hunst :
      ¬ Dynamics.IsDiscreteLyapunovStable
          (nonstandardEulerStep vaccTestVec id (5 / 2)) vaccTestDFE :=
    discreteIndirectLyapunov_unstable hg0 hgJ ⟨_, hμ_mem, hμ_gt⟩
  have hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin 3) := fun i ↦ by
    fin_cases i <;> dsimp [y₀] <;> norm_num
  have hval : nonstandardEulerStep vaccTestVec id (5 / 2) y₀ 0 = -3138125 / 1001 := by
    simp only [nonstandardEulerStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, id_eq,
      vaccTestVec_apply, vaccinationVec_apply_zero]
    dsimp [y₀]; norm_num
  have hneg : nonstandardEulerStep vaccTestVec id (5 / 2) y₀ 0 < 0 := by rw [hval]; norm_num
  refine ⟨hunst, hy₀, hval, hneg, fun hpos ↦ ?_⟩
  have hstep := (preservesPositivity_iff.mp hpos) (5 / 2) (by norm_num) y₀ hy₀ 1 0
  rw [Function.iterate_one] at hstep
  linarith

end ConcreteVaccinationBenchmark

end Papers.arxiv_2311_15641
