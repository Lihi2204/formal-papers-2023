module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouar Chorfi, Salem Abdelmalek, Samir
   Bendoukha, "Stability analysis and optimal control of an HIV/AIDS epidemic model",
   arXiv:2304.08251, https://arxiv.org/abs/2304.08251. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08251.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Equilibria, Next-Generation Matrices, and Basic Reproduction Number $R_0$

This module formalizes Section 4 (Theorem 3) of `arXiv:2304.08251v1`
(*Stability analysis and optimal control of an HIV/AIDS epidemic model* by Nouar Chorfi,
Salem Abdelmalek, and Samir Bendoukha):

* Determinant and exact two-sided inverse `nextGenVInv` of the next-generation transition matrix
  $V(E_0)$ (equation (2.11)).
* Explicit counterexample (`nextGenV_mul_nextGenVInvPaper_two_zero`,
  `nextGenV_mul_nextGenVInvPaper_two_one`, `nextGenVInvPaper_mul_ne_one_when_theta_ne_delta`)
  demonstrating the row-3 cofactor typos in the printed inverse display (equation (2.12)), and
  two-sided inverse verification (`nextGenV_mul_nextGenVInv`, `nextGenVInv_mul_nextGenV`) for the
  repaired inverse `nextGenVInv`.
* Spectral characterization of the basic reproduction number $R_0 = \zeta_1 + \zeta_2 + \zeta_3 +
  \zeta_4$ (equation (2.13)) as the $(0, 0)$ entry, trace, and unique non-zero root of the
  characteristic polynomial $X^2(X - R_0)$ of $F(E_0) V(E_0)^{-1}$.
* Complete classification of nonnegative equilibria (Theorem 3): uniqueness of the disease-free
  equilibrium $E_0 = (Q_0 / \mu, 0, 0, 0)$ when $R_0 \le 1$, and existence, strict positivity,
  feasibility, and uniqueness of the endemic equilibrium $E_1$ when $R_0 > 1$.

## Main declarations

* `Papers.arxiv_2304_08251.nextGenV_det`, `Papers.arxiv_2304_08251.nextGenV_det_pos`
* `Papers.arxiv_2304_08251.nextGenV_mul_nextGenVInv`
* `Papers.arxiv_2304_08251.nextGenVInv_mul_nextGenV`
* `Papers.arxiv_2304_08251.nextGenV_mul_nextGenVInvPaper_two_zero`
* `Papers.arxiv_2304_08251.nextGenV_mul_nextGenVInvPaper_two_one`
* `Papers.arxiv_2304_08251.nextGenVInvPaper_mul_ne_one_when_theta_ne_delta`
* `Papers.arxiv_2304_08251.nextGenF_mul_nextGenVInv_zero_zero`
* `Papers.arxiv_2304_08251.trace_nextGenF_mul_nextGenVInv`
* `Papers.arxiv_2304_08251.charpoly_nextGenF_mul_nextGenVInv`
* `Papers.arxiv_2304_08251.hivVectorField_diseaseFreeEq`
* `Papers.arxiv_2304_08251.diseaseFreeEq_mem_feasibleRegion`
* `Papers.arxiv_2304_08251.endemicCoeffB1_pos`
* `Papers.arxiv_2304_08251.endemicCoeffB1_mul_endemicBetaM_add_endemicCoeffB0`
* `Papers.arxiv_2304_08251.endemicBetaM_pos_iff`,
  `Papers.arxiv_2304_08251.endemicBetaM_nonpos_iff`
* `Papers.arxiv_2304_08251.totalPop_endemicEq`,
  `Papers.arxiv_2304_08251.infectionForce_endemicEq`
* `Papers.arxiv_2304_08251.unique_nonneg_equilibrium_of_R0_le_one`
* `Papers.arxiv_2304_08251.endemicEq_is_pos_equilibrium_of_R0_gt_one`
* `Papers.arxiv_2304_08251.equilibria_classification_of_R0_gt_one`

## Source correspondence

* `Corr_paper_ODE.tex` (`arXiv:2304.08251v1`):
  - Section 4, Theorem 3 (L275–409), `\label{2.05}`–`\label{2.08}` (L295–304),
    `\label{2.15}`–`\label{2.18}` (L308–340), `\label{2.10}`–`\label{2.13}` (L360–408):
    `nextGenV_det`, `nextGenV_det_pos`, `nextGenV_mul_nextGenVInv`, `nextGenVInv_mul_nextGenV`,
    `nextGenV_mul_nextGenVInvPaper_two_zero`, `nextGenV_mul_nextGenVInvPaper_two_one`,
    `nextGenVInvPaper_mul_ne_one_when_theta_ne_delta`, `nextGenF_mul_nextGenVInv_zero_zero`,
    `trace_nextGenF_mul_nextGenVInv`, `charpoly_nextGenF_mul_nextGenVInv`,
    `hivVectorField_diseaseFreeEq`, `diseaseFreeEq_mem_feasibleRegion`, `endemicCoeffB1_pos`,
    `endemicCoeffB1_mul_endemicBetaM_add_endemicCoeffB0`, `endemicBetaM_pos_iff`,
    `endemicBetaM_nonpos_iff`, `totalPop_endemicEq`, `infectionForce_endemicEq`,
    `unique_nonneg_equilibrium_of_R0_le_one`, `endemicEq_is_pos_equilibrium_of_R0_gt_one`,
    `equilibria_classification_of_R0_gt_one`.
-/

public section

namespace Papers.arxiv_2304_08251

/-! ### Section 4: Next-Generation Matrices, Source Discrepancy Repair, and Equilibria -/

/-- Determinant of the next-generation transition matrix $V(E_0)$. -/
theorem nextGenV_det (θ π δ α μ : ℝ) :
    (nextGenV θ π δ α μ).det = (θ + δ + μ) * (δ + μ + π) * (α + μ) := by
  rw [nextGenV_def, Matrix.det_fin_three]
  simp

/-- Strict positivity of $\det(V(E_0))$ for nonnegative rates with $\mu > 0$. -/
theorem nextGenV_det_pos {θ π δ α μ : ℝ}
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) :
    0 < (nextGenV θ π δ α μ).det := by
  rw [nextGenV_det]
  positivity

/-- First column of $V(E_0) V(E_0)^{-1}$ (the infectious-entry column multiplying $F(E_0)$)
matches the identity matrix $I_3$ for all nonvanishing transition denominators. -/
theorem nextGenV_mul_nextGenVInv_col_zero {θ π δ α μ : ℝ}
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0) (i : Fin 3) :
    (nextGenV θ π δ α μ * nextGenVInv θ π δ α μ) i 0 =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 := by
  fin_cases i <;>
    simp [nextGenV_def, nextGenVInv_def, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply] <;>
    field_simp [hB, hC, hE] <;> ring

/-- Right inverse identity $V(E_0) V(E_0)^{-1} = I_3$. -/
theorem nextGenV_mul_nextGenVInv {θ π δ α μ : ℝ}
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0) :
    nextGenV θ π δ α μ * nextGenVInv θ π δ α μ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nextGenV_def, nextGenVInv_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hB, hC, hE] <;> ring

/-- Left inverse identity $V(E_0)^{-1} V(E_0) = I_3$. -/
theorem nextGenVInv_mul_nextGenV {θ π δ α μ : ℝ}
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0) :
    nextGenVInv θ π δ α μ * nextGenV θ π δ α μ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nextGenV_def, nextGenVInv_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hB, hC, hE] <;> ring

/-- Entry `(2, 0)` of $V(E_0) V_{\mathrm{paper}}^{-1}$ equals
$\delta(\theta - \delta) / ((\theta + \delta + \mu)(\delta + \mu + \pi))$ rather than $0$,
exposing the cofactor typo $\delta(\theta + \mu + \pi)$ in entry `(2, 0)` of the printed display
of $V^{-1}$ in equation (2.12). -/
theorem nextGenV_mul_nextGenVInvPaper_two_zero {θ π δ α μ : ℝ}
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0) :
    (nextGenV θ π δ α μ * nextGenVInvPaper θ π δ α μ) 2 0 =
      δ * (θ - δ) / ((θ + δ + μ) * (δ + μ + π)) := by
  simp only [nextGenV_def, nextGenVInvPaper_def, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hB, hC, hE]
  ring

/-- Entry `(2, 1)` of $V(E_0) V_{\mathrm{paper}}^{-1}$ equals
$(\delta + \pi)(\pi - \theta) / ((\theta + \delta + \mu)(\delta + \mu + \pi))$ rather than $0$,
exposing the cofactor typo $(\delta + \pi)(\delta + \mu + \pi)$ in entry `(2, 1)` of the printed
display of $V^{-1}$ in equation (2.12). -/
theorem nextGenV_mul_nextGenVInvPaper_two_one {θ π δ α μ : ℝ}
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0) :
    (nextGenV θ π δ α μ * nextGenVInvPaper θ π δ α μ) 2 1 =
      (δ + π) * (π - θ) / ((θ + δ + μ) * (δ + μ + π)) := by
  simp only [nextGenV_def, nextGenVInvPaper_def, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hB, hC, hE]
  ring

/-- Whenever $\delta \ne 0$ and $\theta \ne \delta$ (including the paper's Table 1 parameters
$\theta = 0.015 \ne \delta = 0.1$), the verbatim printed matrix `nextGenVInvPaper` is not the
inverse of `nextGenV`. -/
theorem nextGenVInvPaper_mul_ne_one_when_theta_ne_delta {θ π δ α μ : ℝ}
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0)
    (hδ : δ ≠ 0) (hθδ : θ ≠ δ) :
    nextGenV θ π δ α μ * nextGenVInvPaper θ π δ α μ ≠ 1 := by
  intro h
  have h20 : (nextGenV θ π δ α μ * nextGenVInvPaper θ π δ α μ) 2 0 =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 0 :=
    congrFun (congrFun h 2) 0
  rw [nextGenV_mul_nextGenVInvPaper_two_zero hB hC hE,
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0), div_eq_zero_iff] at h20
  rcases h20 with hmul | hBC0
  · rcases mul_eq_zero.mp hmul with hδ0 | hsub0
    · exact hδ hδ0
    · exact hθδ (sub_eq_zero.mp hsub0)
  · exact mul_ne_zero hB hC hBC0

/-- Entry `(0, 0)` of the next-generation product $F(E_0) V(E_0)^{-1}$ equals
`basicReprodNumber`. -/
theorem nextGenF_mul_nextGenVInv_zero_zero {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0) :
    (nextGenF β₁ β₂ β₃ c₁ c₂ c₃ u₁ * nextGenVInv θ π δ α μ) 0 0 =
      basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
  simp only [nextGenF_def, nextGenVInv_def, basicReprodNumber_def, reprodZeta1_def,
    reprodZeta2_def, reprodZeta3_def, reprodZeta4_def, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hB, hC, hE]
  ring

/-- The trace of $F(E_0) V(E_0)^{-1}$ equals `basicReprodNumber`. -/
theorem trace_nextGenF_mul_nextGenVInv {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0) :
    Matrix.trace (nextGenF β₁ β₂ β₃ c₁ c₂ c₃ u₁ * nextGenVInv θ π δ α μ) =
      basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
  rw [Matrix.trace, Fin.sum_univ_three]
  have h00 := nextGenF_mul_nextGenVInv_zero_zero (β₁ := β₁) (β₂ := β₂) (β₃ := β₃)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (u₁ := u₁) hB hC hE
  have h11 : (nextGenF β₁ β₂ β₃ c₁ c₂ c₃ u₁ * nextGenVInv θ π δ α μ) 1 1 = 0 := by
    simp [nextGenF_def, nextGenVInv_def, Matrix.mul_apply, Fin.sum_univ_three]
  have h22 : (nextGenF β₁ β₂ β₃ c₁ c₂ c₃ u₁ * nextGenVInv θ π δ α μ) 2 2 = 0 := by
    simp [nextGenF_def, nextGenVInv_def, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, h00, h11, h22, add_zero]

/-- The characteristic polynomial of $F(E_0) V(E_0)^{-1}$ factors as
$X^2 (X - R_0)$, confirming that $R_0$ is the spectral radius $\rho(F V^{-1})$. -/
theorem charpoly_nextGenF_mul_nextGenVInv {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0) :
    Matrix.charpoly (nextGenF β₁ β₂ β₃ c₁ c₂ c₃ u₁ * nextGenVInv θ π δ α μ) =
      Polynomial.X ^ 2 *
        (Polynomial.X - Polynomial.C (basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁)) := by
  let M := nextGenF β₁ β₂ β₃ c₁ c₂ c₃ u₁ * nextGenVInv θ π δ α μ
  have h00 : M 0 0 = basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ :=
    nextGenF_mul_nextGenVInv_zero_zero hB hC hE
  have h1 : ∀ j : Fin 3, M 1 j = 0 := fun j ↦ by
    fin_cases j <;> simp [M, nextGenF_def, nextGenVInv_def]
  have h2 : ∀ j : Fin 3, M 2 j = 0 := fun j ↦ by
    fin_cases j <;> simp [M, nextGenF_def, nextGenVInv_def]
  change (Matrix.charmatrix M).det = _
  rw [Matrix.det_fin_three]
  simp [Matrix.charmatrix, h1, h2, ← h00]
  ring

/-- The disease-free state $E_0 = (Q_0 / \mu, 0, 0, 0)$ is an equilibrium of the HIV/AIDS ODE
system. -/
theorem hivVectorField_diseaseFreeEq {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ} (hμ : μ ≠ 0) :
    hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (diseaseFreeEq Q₀ μ) = 0 := by
  ext i
  fin_cases i <;> simp [hivVectorField_def, diseaseFreeEq_def, mul_div_cancel₀ _ hμ]

/-- The disease-free equilibrium $E_0$ belongs to the feasible region $\Upsilon$. -/
theorem diseaseFreeEq_mem_feasibleRegion {Q₀ μ : ℝ} (hQ₀ : 0 ≤ Q₀) (hμ : 0 ≤ μ) :
    diseaseFreeEq Q₀ μ ∈ feasibleRegion Q₀ μ := by
  rw [mem_feasibleRegion_iff, totalPop_diseaseFreeEq]
  refine ⟨fun i ↦ ?_, le_rfl⟩
  fin_cases i <;> simp [diseaseFreeEq_def, div_nonneg hQ₀ hμ]

/-- Strict positivity of the linear equilibrium coefficient $B_1$. -/
theorem endemicCoeffB1_pos {θ π δ α μ : ℝ}
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) :
    0 < endemicCoeffB1 θ π δ α μ := by
  rw [endemicCoeffB1_def]
  positivity

/-- The endemic force of infection $\beta_m^* = -B_0 / B_1$ solves the linear equilibrium equation
$B_1 \beta_m^* + B_0 = 0$. -/
theorem endemicCoeffB1_mul_endemicBetaM_add_endemicCoeffB0
    {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) :
    endemicCoeffB1 θ π δ α μ * endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ +
      endemicCoeffB0 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ = 0 := by
  have hB1 : endemicCoeffB1 θ π δ α μ ≠ 0 := (endemicCoeffB1_pos hθ hπ hδ hα hμ).ne'
  rw [endemicBetaM_def, mul_div_cancel₀ _ hB1, neg_add_cancel]

/-- Strict positivity equivalence: $0 < \beta_m^* \leftrightarrow 1 < R_0$. -/
theorem endemicBetaM_pos_iff {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) :
    0 < endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ ↔
      1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
  have hB1 : 0 < endemicCoeffB1 θ π δ α μ := endemicCoeffB1_pos hθ hπ hδ hα hμ
  have hprod : 0 < (α + μ) * (π + δ + μ) * (δ + θ + μ) := by positivity
  rw [endemicBetaM_def, endemicCoeffB0_def, div_pos_iff_of_pos_right hB1, neg_pos,
    mul_neg_iff, iff_false_intro (not_lt_of_gt hprod), false_and, or_false,
    and_iff_right hprod, sub_neg]

/-- Nonpositivity equivalence: $\beta_m^* \le 0 \leftrightarrow R_0 \le 1$. -/
theorem endemicBetaM_nonpos_iff {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) :
    endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ ≤ 0 ↔
      basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ ≤ 1 := by
  rw [← not_lt, endemicBetaM_pos_iff hθ hπ hδ hα hμ, not_lt]

private theorem hivVectorField_endemicStateOfBeta_coord {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ βm : ℝ}
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0) (hβμ : βm + μ ≠ 0) :
    let x := endemicStateOfBeta Q₀ θ π δ α μ βm
    let βx := infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x
    hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x =
      hivState ((βm - βx) * x 0) ((βx - βm) * x 0) 0 0 := by
  intro x βx
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, hivVectorField_apply_zero, hivState_apply_zero]
    change Q₀ - βx * endemicStateOfBeta Q₀ θ π δ α μ βm 0 -
      μ * endemicStateOfBeta Q₀ θ π δ α μ βm 0 =
        (βm - βx) * endemicStateOfBeta Q₀ θ π δ α μ βm 0
    rw [endemicStateOfBeta_apply_zero]
    field_simp [hβμ]
    ring
  · simp only [Fin.mk_one, Fin.isValue, hivVectorField_apply_one, hivState_apply_one]
    change βx * endemicStateOfBeta Q₀ θ π δ α μ βm 0 -
      (θ + μ + δ) * endemicStateOfBeta Q₀ θ π δ α μ βm 1 =
        (βx - βm) * endemicStateOfBeta Q₀ θ π δ α μ βm 0
    rw [endemicStateOfBeta_apply_zero, endemicStateOfBeta_apply_one]
    field_simp [hB, hβμ]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, hivVectorField_apply_two, hivState_apply_two]
    change θ * endemicStateOfBeta Q₀ θ π δ α μ βm 1 -
      (δ + μ + π) * endemicStateOfBeta Q₀ θ π δ α μ βm 2 = 0
    rw [endemicStateOfBeta_apply_one, endemicStateOfBeta_apply_two]
    field_simp [hB, hC, hβμ]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, hivVectorField_apply_three, hivState_apply_three]
    change δ * endemicStateOfBeta Q₀ θ π δ α μ βm 1 +
      δ * endemicStateOfBeta Q₀ θ π δ α μ βm 2 +
      π * endemicStateOfBeta Q₀ θ π δ α μ βm 2 -
      (α + μ) * endemicStateOfBeta Q₀ θ π δ α μ βm 3 = 0
    rw [endemicStateOfBeta_apply_one, endemicStateOfBeta_apply_two, endemicStateOfBeta_apply_three]
    field_simp [hB, hC, hE, hβμ]
    ring

private theorem totalPop_endemicStateOfBeta_eq {Q₀ θ π δ α μ βm : ℝ}
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0) (hβμ : βm + μ ≠ 0) :
    totalPop (endemicStateOfBeta Q₀ θ π δ α μ βm) =
      Q₀ * (endemicCoeffB1 θ π δ α μ * βm + (α + μ) * (π + δ + μ) * (δ + θ + μ)) /
        ((α + μ) * (θ + δ + μ) * (δ + μ + π) * (βm + μ)) := by
  simp only [totalPop_apply, endemicStateOfBeta_apply_zero, endemicStateOfBeta_apply_one,
    endemicStateOfBeta_apply_two, endemicStateOfBeta_apply_three, endemicCoeffB1_def]
  field_simp [hB, hC, hE, hβμ]
  ring

private theorem totalPop_endemicStateOfBeta_sub_aids {Q₀ θ π δ α μ βm : ℝ}
    (hμ : μ ≠ 0) (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0)
    (hβμ : βm + μ ≠ 0) :
    totalPop (endemicStateOfBeta Q₀ θ π δ α μ βm) =
      (Q₀ - α * endemicStateOfBeta Q₀ θ π δ α μ βm 3) / μ := by
  simp only [totalPop_apply, endemicStateOfBeta_apply_zero, endemicStateOfBeta_apply_one,
    endemicStateOfBeta_apply_two, endemicStateOfBeta_apply_three]
  field_simp [hμ, hB, hC, hE, hβμ]
  ring

private theorem weightedInfectious_endemicStateOfBeta_eq
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ βm : ℝ}
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0) (hβμ : βm + μ ≠ 0) :
    (1 - u₁) * weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ (endemicStateOfBeta Q₀ θ π δ α μ βm) =
      Q₀ * βm * ((α + μ) * (π + δ + μ) * (δ + θ + μ) *
        basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) /
          ((α + μ) * (θ + δ + μ) * (δ + μ + π) * (βm + μ)) := by
  simp only [weightedInfectious_apply, endemicStateOfBeta_apply_one,
    endemicStateOfBeta_apply_two, endemicStateOfBeta_apply_three, basicReprodNumber_def,
    reprodZeta1_def, reprodZeta2_def, reprodZeta3_def, reprodZeta4_def]
  field_simp [hB, hC, hE, hβμ]
  ring

/-- Total population identity $N^* = (Q_0 - \alpha A^*) / \mu$ at the endemic equilibrium $E_1$. -/
theorem totalPop_endemicEq {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hR0 : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    totalPop (endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) =
      (Q₀ - α * endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ 3) / μ := by
  have hβm : 0 < endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ :=
    (endemicBetaM_pos_iff hθ hπ hδ hα hμ).mpr hR0
  rw [endemicEq_def]
  exact totalPop_endemicStateOfBeta_sub_aids hμ.ne' (by positivity) (by positivity)
    (by positivity) (by linarith)

/-- At the endemic equilibrium $E_1$ (for $R_0 > 1$), the force of infection equals $\beta_m^*$. -/
theorem infectionForce_endemicEq {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hQ₀ : 0 < Q₀) (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hR0 : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ (endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) =
      endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
  let βm := endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  have hβm : 0 < βm := (endemicBetaM_pos_iff hθ hπ hδ hα hμ).mpr hR0
  have hB : θ + δ + μ ≠ 0 := by positivity
  have hC : δ + μ + π ≠ 0 := by positivity
  have hE : α + μ ≠ 0 := by positivity
  have hβμ : βm + μ ≠ 0 := by linarith
  have hlin := endemicCoeffB1_mul_endemicBetaM_add_endemicCoeffB0
    (β₁ := β₁) (β₂ := β₂) (β₃ := β₃) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (u₁ := u₁)
    hθ hπ hδ hα hμ
  have hB1_eq : endemicCoeffB1 θ π δ α μ * βm + (α + μ) * (π + δ + μ) * (δ + θ + μ) =
      (α + μ) * (π + δ + μ) * (δ + θ + μ) *
        basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
    rw [endemicCoeffB0_def] at hlin
    dsimp only [βm]
    linarith
  rw [endemicEq_def, infectionForce_apply, ← weightedInfectious_apply,
    weightedInfectious_endemicStateOfBeta_eq hB hC hE hβμ,
    totalPop_endemicStateOfBeta_eq hB hC hE hβμ, hB1_eq]
  have hR0_ne : basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ ≠ 0 := by linarith
  have hP_ne : (α + μ) * (π + δ + μ) * (δ + θ + μ) ≠ 0 := by positivity
  have hQ_ne : Q₀ ≠ 0 := hQ₀.ne'
  field_simp [hB, hC, hE, hβμ, hR0_ne, hP_ne, hQ_ne]
  rfl

private theorem equilibrium_eq_endemicStateOfBeta_and_quad
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hQ₀ : 0 < Q₀) (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ ODE.nonnegOrthant (Fin 4))
    (heq : hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x = 0) :
    let βm := infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x
    0 ≤ βm ∧ x = endemicStateOfBeta Q₀ θ π δ α μ βm ∧
      βm * (endemicCoeffB1 θ π δ α μ * βm +
        endemicCoeffB0 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) = 0 := by
  intro βm
  have h0 : hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 0 = 0 := by rw [heq]; rfl
  have h1 : hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 1 = 0 := by rw [heq]; rfl
  have h2 : hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 2 = 0 := by rw [heq]; rfl
  have h3 : hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 3 = 0 := by rw [heq]; rfl
  simp only [hivVectorField_apply_zero, hivVectorField_apply_one,
    hivVectorField_apply_two, hivVectorField_apply_three] at h0 h1 h2 h3
  have hB_pos : 0 < θ + δ + μ := by positivity
  have hC_pos : 0 < δ + μ + π := by positivity
  have hE_pos : 0 < α + μ := by positivity
  have hβm_x0 : βm * x 0 = (θ + μ + δ) * x 1 := by linarith
  have hβm_x0_nonneg : 0 ≤ βm * x 0 := by
    rw [hβm_x0]
    exact mul_nonneg (by positivity) (hx 1)
  have hQ_eq : Q₀ = βm * x 0 + μ * x 0 := by linarith
  have hx0_pos : 0 < x 0 := by
    by_contra hx0_le
    have hx0_zero : x 0 = 0 := le_antisymm (not_lt.mp hx0_le) (hx 0)
    rw [hx0_zero, mul_zero, mul_zero, add_zero] at hQ_eq
    linarith
  have hβm_nonneg : 0 ≤ βm := nonneg_of_mul_nonneg_left hβm_x0_nonneg hx0_pos
  have hβμ_pos : 0 < βm + μ := by linarith
  have hx0_eq : x 0 = Q₀ / (βm + μ) := by
    rw [eq_div_iff hβμ_pos.ne']
    linarith
  have hx1_eq : x 1 = Q₀ * βm / ((θ + δ + μ) * (βm + μ)) := by
    rw [eq_div_iff (mul_ne_zero hB_pos.ne' hβμ_pos.ne')]
    have : (θ + δ + μ) * x 1 = βm * x 0 := by linarith
    calc x 1 * ((θ + δ + μ) * (βm + μ))
      _ = ((θ + δ + μ) * x 1) * (βm + μ) := by ring
      _ = βm * (x 0 * (βm + μ)) := by rw [this]; ring
      _ = Q₀ * βm := by rw [hx0_eq, div_mul_cancel₀ _ hβμ_pos.ne']; ring
  have hx2_eq : x 2 = Q₀ * βm * θ / ((θ + δ + μ) * (δ + μ + π) * (βm + μ)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hB_pos.ne' hC_pos.ne') hβμ_pos.ne')]
    have : (δ + μ + π) * x 2 = θ * x 1 := by linarith
    calc x 2 * ((θ + δ + μ) * (δ + μ + π) * (βm + μ))
      _ = ((δ + μ + π) * x 2) * ((θ + δ + μ) * (βm + μ)) := by ring
      _ = θ * (x 1 * ((θ + δ + μ) * (βm + μ))) := by rw [this]; ring
      _ = Q₀ * βm * θ := by
          rw [hx1_eq, div_mul_cancel₀ _ (mul_ne_zero hB_pos.ne' hβμ_pos.ne')]
          ring
  have hx3_eq : x 3 = Q₀ * βm * ((π + δ) * (δ + θ) + δ * μ) /
      ((α + μ) * (θ + δ + μ) * (δ + μ + π) * (βm + μ)) := by
    have hD_ne : (α + μ) * (θ + δ + μ) * (δ + μ + π) * (βm + μ) ≠ 0 := by positivity
    rw [eq_div_iff hD_ne]
    have : (α + μ) * x 3 = δ * x 1 + (δ + π) * x 2 := by linarith
    calc x 3 * ((α + μ) * (θ + δ + μ) * (δ + μ + π) * (βm + μ))
      _ = ((α + μ) * x 3) * ((θ + δ + μ) * (δ + μ + π) * (βm + μ)) := by ring
      _ = δ * (x 1 * ((θ + δ + μ) * (βm + μ))) * (δ + μ + π) +
          (δ + π) * (x 2 * ((θ + δ + μ) * (δ + μ + π) * (βm + μ))) := by
            rw [this]; ring
      _ = Q₀ * βm * ((π + δ) * (δ + θ) + δ * μ) := by
          rw [hx1_eq, div_mul_cancel₀ _ (mul_ne_zero hB_pos.ne' hβμ_pos.ne'),
            hx2_eq, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hB_pos.ne' hC_pos.ne') hβμ_pos.ne')]
          ring
  have hx_state : x = endemicStateOfBeta Q₀ θ π δ α μ βm := by
    ext i
    fin_cases i <;> simp [hx0_eq, hx1_eq, hx2_eq, hx3_eq]
  refine ⟨hβm_nonneg, hx_state, ?_⟩
  have hN_pos : 0 < totalPop x := by
    rw [totalPop_apply]
    have h1n := hx 1
    have h2n := hx 2
    have h3n := hx 3
    linarith
  have hβ_def : βm * totalPop x = (1 - u₁) * weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x := by
    dsimp only [βm]
    rw [infectionForce_apply, ← weightedInfectious_apply, div_mul_cancel₀ _ hN_pos.ne']
  rw [hx_state, totalPop_endemicStateOfBeta_eq hB_pos.ne' hC_pos.ne' hE_pos.ne' hβμ_pos.ne',
    weightedInfectious_endemicStateOfBeta_eq hB_pos.ne' hC_pos.ne' hE_pos.ne' hβμ_pos.ne']
    at hβ_def
  have hD_ne : (α + μ) * (θ + δ + μ) * (δ + μ + π) * (βm + μ) ≠ 0 := by positivity
  have hmul : βm * (Q₀ * (endemicCoeffB1 θ π δ α μ * βm +
      (α + μ) * (π + δ + μ) * (δ + θ + μ))) =
      Q₀ * βm * ((α + μ) * (π + δ + μ) * (δ + θ + μ) *
        basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) := by
    rw [← mul_div_assoc] at hβ_def
    exact (div_left_inj₀ hD_ne).mp hβ_def
  have hQ_factor : Q₀ * (βm * (endemicCoeffB1 θ π δ α μ * βm +
      endemicCoeffB0 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁)) = 0 := by
    rw [endemicCoeffB0_def]
    linarith
  exact (mul_eq_zero.mp hQ_factor).resolve_left hQ₀.ne'

/-- **Theorem 3(i)**: When $R_0 \le 1$, the disease-free equilibrium $E_0 = (Q_0 / \mu, 0, 0, 0)$
is the unique nonnegative equilibrium of the HIV/AIDS ODE system. -/
theorem unique_nonneg_equilibrium_of_R0_le_one {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hQ₀ : 0 < Q₀) (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hR0 : basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ ≤ 1)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ ODE.nonnegOrthant (Fin 4))
    (heq : hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x = 0) :
    x = diseaseFreeEq Q₀ μ := by
  obtain ⟨hβm_nonneg, hx_state, hquad⟩ :=
    equilibrium_eq_endemicStateOfBeta_and_quad hQ₀ hθ hπ hδ hα hμ hx heq
  have hβm_zero : infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x = 0 := by
    rcases mul_eq_zero.mp hquad with h0 | hlin
    · exact h0
    · have hB1 : 0 < endemicCoeffB1 θ π δ α μ := endemicCoeffB1_pos hθ hπ hδ hα hμ
      have hβ_eq : infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x =
          endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
        rw [endemicBetaM_def, eq_div_iff hB1.ne']
        linarith
      have hβ_nonpos : endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ ≤ 0 :=
        (endemicBetaM_nonpos_iff hθ hπ hδ hα hμ).mpr hR0
      linarith
  rw [hx_state, hβm_zero]
  ext i
  fin_cases i <;> simp [endemicStateOfBeta_def, diseaseFreeEq_def]

/-- **Theorem 3(ii), existence and positivity**: When $R_0 > 1$, the endemic state $E_1$ has all
four coordinates strictly positive, belongs to the feasible region $\Upsilon$, is an equilibrium
of the HIV/AIDS ODE system, and is distinct from $E_0$. -/
theorem endemicEq_is_pos_equilibrium_of_R0_gt_one {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hQ₀ : 0 < Q₀) (hθ : 0 < θ) (hπ : 0 ≤ π) (hδ : 0 < δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hR0 : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    let E₁ := endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
    (∀ i : Fin 4, 0 < E₁ i) ∧
      E₁ ∈ feasibleRegion Q₀ μ ∧
      hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ E₁ = 0 ∧
      E₁ ≠ diseaseFreeEq Q₀ μ := by
  intro E₁
  let βm := endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  have hβm : 0 < βm := (endemicBetaM_pos_iff hθ.le hπ hδ.le hα hμ).mpr hR0
  have hpos : ∀ i : Fin 4, 0 < E₁ i := by
    intro i
    fin_cases i <;> simp only [E₁, endemicEq_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      endemicStateOfBeta_apply_zero, endemicStateOfBeta_apply_one,
      endemicStateOfBeta_apply_two, endemicStateOfBeta_apply_three] <;> positivity
  have hfeas : E₁ ∈ feasibleRegion Q₀ μ := by
    rw [mem_feasibleRegion_iff]
    refine ⟨fun i ↦ (hpos i).le, ?_⟩
    rw [totalPop_endemicEq hθ.le hπ hδ.le hα hμ hR0]
    have hA_nonneg : 0 ≤ α * E₁ 3 := mul_nonneg hα (hpos 3).le
    exact div_le_div_of_nonneg_right (by linarith) hμ.le
  have heq : hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ E₁ = 0 := by
    have hcoord := hivVectorField_endemicStateOfBeta_coord (Q₀ := Q₀) (β₁ := β₁) (β₂ := β₂)
      (β₃ := β₃) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (u₁ := u₁) (βm := βm)
      (by positivity : θ + δ + μ ≠ 0) (by positivity : δ + μ + π ≠ 0)
      (by positivity : α + μ ≠ 0) (by linarith : βm + μ ≠ 0)
    have hforce : infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ E₁ = βm :=
      infectionForce_endemicEq hQ₀ hθ.le hπ hδ.le hα hμ hR0
    dsimp only [E₁, βm] at hforce ⊢
    rw [endemicEq_def] at hforce ⊢
    rw [hcoord, hforce, sub_self, zero_mul]
    ext i
    fin_cases i <;> simp
  have hne : E₁ ≠ diseaseFreeEq Q₀ μ := by
    intro h
    have h1 := hpos 1
    rw [h, diseaseFreeEq_apply_one] at h1
    exact lt_irrefl 0 h1
  exact ⟨hpos, hfeas, heq, hne⟩

/-- **Theorem 3(ii), classification**: When $R_0 > 1$, every nonnegative equilibrium of the
HIV/AIDS ODE system is either the disease-free equilibrium $E_0$ or the endemic equilibrium
$E_1$. -/
theorem equilibria_classification_of_R0_gt_one {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hQ₀ : 0 < Q₀) (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ ODE.nonnegOrthant (Fin 4))
    (heq : hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x = 0) :
    x = diseaseFreeEq Q₀ μ ∨ x = endemicEq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
  obtain ⟨_, hx_state, hquad⟩ :=
    equilibrium_eq_endemicStateOfBeta_and_quad hQ₀ hθ hπ hδ hα hμ hx heq
  rcases mul_eq_zero.mp hquad with h0 | hlin
  · left
    rw [hx_state, h0]
    ext i
    fin_cases i <;> simp [endemicStateOfBeta_def, diseaseFreeEq_def]
  · right
    have hB1 : 0 < endemicCoeffB1 θ π δ α μ := endemicCoeffB1_pos hθ hπ hδ hα hμ
    have hβ_eq : infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x =
        endemicBetaM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
      rw [endemicBetaM_def, eq_div_iff hB1.ne']
      linarith
    rw [hx_state, hβ_eq, ← endemicEq_def]

end Papers.arxiv_2304_08251
