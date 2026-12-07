module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v2),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.SingleSpinConstants

import Mathlib.Tactic

/-!
# Asymptotic Variance-Covariance Constants, PSD `Sigma_1`, and Consistency Identities

This module defines the asymptotic and $1/N$-scaled variance-covariance constants
(`varA2`..`covC0`, `scaledVarA2`..`scaledCovC0`), proves `claim_T12`, `claim_rel1`, positive
semidefiniteness of `sigma1Matrix` (`posSemidef_sigma1Matrix`), and the coupled recursion
consistency identities (`tkSk_consistency`, `st_consistency`).

## Main declarations

- **Variance/covariance constants & PSD**: `varA2`, `varA1`, `varB1`, `covC1`, `varA0`, `varB0`,
  `covC0`, `scaledVarA2`, `scaledVarA1`, `scaledVarB1`, `scaledCovC1`, `scaledVarA0`,
  `scaledVarB0`, `scaledCovC0`, `claim_T12`, `claim_rel1`, `sigma1Matrix`,
  `posSemidef_sigma1Matrix`, `tkSk_consistency`, `st_consistency`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v2`):
  - Section 3.2 (`\label{claim:T12}`, `\label{thm: variance}`, lines 944–970) and Section 4
    (`\label{thm:peel off T_kS_k}`, `\label{claim:rel1}`, `\label{thm: var ST}`,
    lines 1541–1658, 1895–1960).
-/

@[expose] public section

open Finset Filter MeasureTheory Matrix
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 3. Asymptotic Variance-Covariance Constants and `1/N`-Scaled Versions -/

/-- Asymptotic coefficient $N A_2^2 = \frac{A}{1 - \beta^2 A}$. -/
noncomputable def varA2 (S : ℕ) (β D h : ℝ) : ℝ :=
  constA S β D h / (1 - β ^ 2 * constA S β D h)

theorem varA2_def (S : ℕ) (β D h : ℝ) :
    varA2 S β D h = constA S β D h / (1 - β ^ 2 * constA S β D h) := rfl

/-- Finite-$N$ variance constant $A_2^2 = \frac{A}{N (1 - \beta^2 A)}$ (`\label{lem:var T12}`). -/
noncomputable def scaledVarA2 (N S : ℕ) (β D h : ℝ) : ℝ :=
  varA2 S β D h / (N : ℝ)

theorem scaledVarA2_def (N S : ℕ) (β D h : ℝ) :
    scaledVarA2 N S β D h = varA2 S β D h / (N : ℝ) := rfl

/-- Asymptotic coefficient $N A_1^2 = \frac{G M_2 + \frac{\beta^2}{2} E^2}{M M_3}$. -/
noncomputable def varA1 (S : ℕ) (β D h : ℝ) : ℝ :=
  (constG S β D h * constM2 S β D h + β ^ 2 / 2 * (constE S β D h) ^ 2) /
    (constM S β D h * constM3 S β D h)

theorem varA1_def (S : ℕ) (β D h : ℝ) :
    varA1 S β D h =
      (constG S β D h * constM2 S β D h + β ^ 2 / 2 * (constE S β D h) ^ 2) /
        (constM S β D h * constM3 S β D h) := rfl

/-- Finite-$N$ variance constant $A_1^2$ (`\label{thm: variance}`). -/
noncomputable def scaledVarA1 (N S : ℕ) (β D h : ℝ) : ℝ :=
  varA1 S β D h / (N : ℝ)

theorem scaledVarA1_def (N S : ℕ) (β D h : ℝ) :
    scaledVarA1 N S β D h = varA1 S β D h / (N : ℝ) := rfl

/-- Asymptotic coefficient $N B_1^2 = \frac{D M_1 - 2 \beta^2 E^2}{M}$. -/
noncomputable def varB1 (S : ℕ) (β D h : ℝ) : ℝ :=
  (constD S β D h * constM1 S β D h - 2 * β ^ 2 * (constE S β D h) ^ 2) / constM S β D h

theorem varB1_def (S : ℕ) (β D h : ℝ) :
    varB1 S β D h =
      (constD S β D h * constM1 S β D h - 2 * β ^ 2 * (constE S β D h) ^ 2) /
        constM S β D h := rfl

/-- Finite-$N$ variance constant $B_1^2$ (`\label{thm: variance}`). -/
noncomputable def scaledVarB1 (N S : ℕ) (β D h : ℝ) : ℝ :=
  varB1 S β D h / (N : ℝ)

theorem scaledVarB1_def (N S : ℕ) (β D h : ℝ) :
    scaledVarB1 N S β D h = varB1 S β D h / (N : ℝ) := rfl

/-- Asymptotic coefficient $N C_1^2 = \frac{E}{M}$. -/
noncomputable def covC1 (S : ℕ) (β D h : ℝ) : ℝ :=
  constE S β D h / constM S β D h

theorem covC1_def (S : ℕ) (β D h : ℝ) :
    covC1 S β D h = constE S β D h / constM S β D h := rfl

/-- Finite-$N$ covariance constant $C_1^2 = \frac{E}{N M}$ (`\label{thm: variance}`). -/
noncomputable def scaledCovC1 (N S : ℕ) (β D h : ℝ) : ℝ :=
  covC1 S β D h / (N : ℝ)

theorem scaledCovC1_def (N S : ℕ) (β D h : ℝ) :
    scaledCovC1 N S β D h = covC1 S β D h / (N : ℝ) := rfl

/-- Asymptotic coefficient $N A_0^2$ from `\label{thm: var ST}`. -/
noncomputable def varA0 (S : ℕ) (β D h : ℝ) : ℝ :=
  (β ^ 2 / constM S β D h) * (β ^ 2 * constE S β D h * constK4 S β D h +
      constM2 S β D h * constI5 S β D h) * covC1 S β D h +
    2 * (β ^ 2 / constM S β D h) *
      (β ^ 2 * constE S β D h * (constE S β D h - constK3 S β D h) +
        constM2 S β D h * (2 * constG S β D h - constI3 S β D h)) * varA1 S β D h +
    (β ^ 2 / constM S β D h) * (β ^ 2 * constE S β D h * constK3 S β D h +
      constM2 S β D h * constI3 S β D h) * varA2 S β D h +
    (1 / constM S β D h) * (β ^ 2 * constE S β D h * constK3 S β D h +
      constM2 S β D h * constI3 S β D h)

theorem varA0_def (S : ℕ) (β D h : ℝ) :
    varA0 S β D h =
      (β ^ 2 / constM S β D h) * (β ^ 2 * constE S β D h * constK4 S β D h +
          constM2 S β D h * constI5 S β D h) * covC1 S β D h +
        2 * (β ^ 2 / constM S β D h) *
          (β ^ 2 * constE S β D h * (constE S β D h - constK3 S β D h) +
            constM2 S β D h * (2 * constG S β D h - constI3 S β D h)) * varA1 S β D h +
        (β ^ 2 / constM S β D h) * (β ^ 2 * constE S β D h * constK3 S β D h +
          constM2 S β D h * constI3 S β D h) * varA2 S β D h +
        (1 / constM S β D h) * (β ^ 2 * constE S β D h * constK3 S β D h +
          constM2 S β D h * constI3 S β D h) := rfl

/-- Finite-$N$ variance constant $A_0^2$ (`\label{thm: var ST}` repaired with `1/N` scaling). -/
noncomputable def scaledVarA0 (N S : ℕ) (β D h : ℝ) : ℝ :=
  varA0 S β D h / (N : ℝ)

theorem scaledVarA0_def (N S : ℕ) (β D h : ℝ) :
    scaledVarA0 N S β D h = varA0 S β D h / (N : ℝ) := rfl

/-- Asymptotic coefficient $N B_0^2$ from `\label{thm: var ST}`. -/
noncomputable def varB0 (S : ℕ) (β D h : ℝ) : ℝ :=
  (β ^ 2 / (2 * constM S β D h)) * (constM1 S β D h * constK4 S β D h -
      β ^ 2 * constE S β D h * constI5 S β D h) * varB1 S β D h +
    (β ^ 2 / constM S β D h) *
      (constM1 S β D h * (constE S β D h - constK3 S β D h) -
        constE S β D h * β ^ 2 * (2 * constG S β D h - constI3 S β D h)) * covC1 S β D h +
    (1 / constM S β D h) * (constM1 S β D h * constK4 S β D h -
      β ^ 2 * constE S β D h * constI5 S β D h)

theorem varB0_def (S : ℕ) (β D h : ℝ) :
    varB0 S β D h =
      (β ^ 2 / (2 * constM S β D h)) * (constM1 S β D h * constK4 S β D h -
          β ^ 2 * constE S β D h * constI5 S β D h) * varB1 S β D h +
        (β ^ 2 / constM S β D h) *
          (constM1 S β D h * (constE S β D h - constK3 S β D h) -
            constE S β D h * β ^ 2 * (2 * constG S β D h - constI3 S β D h)) * covC1 S β D h +
        (1 / constM S β D h) * (constM1 S β D h * constK4 S β D h -
          β ^ 2 * constE S β D h * constI5 S β D h) := rfl

/-- Finite-$N$ variance constant $B_0^2$ (`\label{thm: var ST}` repaired with `1/N` scaling). -/
noncomputable def scaledVarB0 (N S : ℕ) (β D h : ℝ) : ℝ :=
  varB0 S β D h / (N : ℝ)

theorem scaledVarB0_def (N S : ℕ) (β D h : ℝ) :
    scaledVarB0 N S β D h = varB0 S β D h / (N : ℝ) := rfl

/-- Asymptotic coefficient $N C_0$ from `\label{thm: var ST}`. -/
noncomputable def covC0 (S : ℕ) (β D h : ℝ) : ℝ :=
  (β ^ 2 / constM S β D h) * (1 / 2 * constM2 S β D h * constI5 S β D h +
      1 / 2 * β ^ 2 * constE S β D h * constK4 S β D h) * varB1 S β D h +
    (β ^ 2 / constM S β D h) *
      (constM2 S β D h * (2 * constG S β D h - constI3 S β D h) +
        β ^ 2 * constE S β D h * (constE S β D h - constK3 S β D h)) * covC1 S β D h +
    (1 / constM S β D h) * (constM2 S β D h * constI5 S β D h +
      β ^ 2 * constE S β D h * constK4 S β D h)

theorem covC0_def (S : ℕ) (β D h : ℝ) :
    covC0 S β D h =
      (β ^ 2 / constM S β D h) * (1 / 2 * constM2 S β D h * constI5 S β D h +
          1 / 2 * β ^ 2 * constE S β D h * constK4 S β D h) * varB1 S β D h +
        (β ^ 2 / constM S β D h) *
          (constM2 S β D h * (2 * constG S β D h - constI3 S β D h) +
            β ^ 2 * constE S β D h * (constE S β D h - constK3 S β D h)) * covC1 S β D h +
        (1 / constM S β D h) * (constM2 S β D h * constI5 S β D h +
          β ^ 2 * constE S β D h * constK4 S β D h) := rfl

/-- Finite-$N$ covariance constant $C_0$ (`\label{thm: var ST}` repaired with `1/N` scaling). -/
noncomputable def scaledCovC0 (N S : ℕ) (β D h : ℝ) : ℝ :=
  covC0 S β D h / (N : ℝ)

theorem scaledCovC0_def (N S : ℕ) (β D h : ℝ) :
    scaledCovC0 N S β D h = covC0 S β D h / (N : ℝ) := rfl

theorem claim_T12 (N S : ℕ) {β : ℝ} (D h : ℝ) (hN : 1 ≤ N)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    β ^ 2 * scaledVarA2 N S β D h + 1 / (N : ℝ) = 1 / ((N : ℝ) * constM3 S β D h) := by
  have hM3 : constM3 S β D h ≠ 0 := (constM3_pos S D h hβ0 hβ).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [scaledVarA2_def, varA2_def]
  have h3 : 1 - β ^ 2 * constA S β D h = constM3 S β D h := by
    rw [constM3_def, ← constA_eq_constF_sub_constG]
  rw [h3]
  field_simp [hM3, hN0]
  rw [← h3]; ring

theorem claim_rel1 (N S : ℕ) {β : ℝ} (D h : ℝ) (hN : 1 ≤ N)
    (hβ0 : 0 < β) (hβ : β < betaTilde S) :
    2 * scaledVarA1 N S β D h - (scaledVarA2 N S β D h + 1 / (β ^ 2 * (N : ℝ))) =
        -(constM2 S β D h / (β ^ 2 * (N : ℝ) * constM S β D h)) ∧
      scaledVarB1 N S β D h / 2 + 1 / (β ^ 2 * (N : ℝ)) =
        constM1 S β D h / (β ^ 2 * constM S β D h * (N : ℝ)) ∧
      constM1 S β D h - constM3 S β D h = 2 * β ^ 2 * constG S β D h := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβne : β ≠ 0 := hβ0.ne'
  have hM3 : constM3 S β D h ≠ 0 := (constM3_pos S D h hβ0.le hβ).ne'
  have hM : constM S β D h ≠ 0 := (constM_pos S D h hβ0.le hβ).ne'
  have h3 : 1 - β ^ 2 * constA S β D h = constM3 S β D h := by
    rw [constM3_def, ← constA_eq_constF_sub_constG]
  have hM_eq : constM S β D h = constM1 S β D h * constM2 S β D h + β ^ 4 * (constE S β D h) ^ 2 :=
    rfl
  have hM13 : constM1 S β D h - constM3 S β D h = 2 * β ^ 2 * constG S β D h := by
    rw [constM1_def, constM3_def]; ring
  refine ⟨?_, ?_, hM13⟩
  · rw [scaledVarA1_def, varA1_def, scaledVarA2_def, varA2_def, h3]
    have hnum : 2 * β ^ 2 * (constG S β D h * constM2 S β D h + β ^ 2 / 2 * (constE S β D h) ^ 2) -
        constM S β D h = -(constM2 S β D h * constM3 S β D h) := by
      rw [hM_eq]
      have hM1_eq : constM1 S β D h = constM3 S β D h + 2 * β ^ 2 * constG S β D h := by
        linarith [hM13]
      rw [hM1_eq]; ring
    field_simp [hN0, hβne, hM3, hM]
    have h1 : β ^ 2 * constA S β D h + constM3 S β D h = 1 := by linarith [h3]
    calc
      β ^ 2 * (2 * constG S β D h * constM2 S β D h + β ^ 2 * constE S β D h ^ 2) -
          constM S β D h * (β ^ 2 * constA S β D h + constM3 S β D h)
        = β ^ 2 * (2 * constG S β D h * constM2 S β D h + β ^ 2 * constE S β D h ^ 2) -
            constM S β D h := by rw [h1, mul_one]
      _ = -(constM2 S β D h * constM3 S β D h) := by linarith [hnum]
  · rw [scaledVarB1_def, varB1_def]
    have hM2 : constM2 S β D h = 1 - β ^ 2 / 2 * constD S β D h := rfl
    field_simp [hN0, hβne, hM]
    rw [hM_eq, hM2]
    ring

/-! ### 4. Positive Semidefiniteness of `sigma1Matrix` and Consistency Identities -/

/-- The $2 \times 2$ asymptotic covariance matrix
$\Sigma_1' = \begin{pmatrix} N A_1^2 & N C_1^2 \\ N C_1^2 & N B_1^2 \end{pmatrix}$ of
$(T_k, S_k)$. -/
noncomputable def sigma1Matrix (S : ℕ) (β D h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![varA1 S β D h, covC1 S β D h], ![covC1 S β D h, varB1 S β D h]]

theorem sigma1Matrix_def (S : ℕ) (β D h : ℝ) :
    sigma1Matrix S β D h =
      Matrix.of ![![varA1 S β D h, covC1 S β D h], ![covC1 S β D h, varB1 S β D h]] := rfl

theorem varA1_nonneg (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    0 ≤ varA1 S β D h := by
  rw [varA1_def]
  exact div_nonneg
    (add_nonneg (mul_nonneg (constG_nonneg S β D h) (constM2_pos S D h hβ0 hβ).le) (by positivity))
    (mul_pos (constM_pos S D h hβ0 hβ) (constM3_pos S D h hβ0 hβ)).le

theorem varB1_nonneg (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    0 ≤ varB1 S β D h := by
  rw [varB1_def]
  refine div_nonneg ?_ (constM_pos S D h hβ0 hβ).le
  have h1 : constM1 S β D h = constM3 S β D h + 2 * β ^ 2 * constG S β D h := by
    rw [constM1_def, constM3_def]; ring
  rw [h1]
  have hcs := constG_mul_constD_sub_sq_nonneg S β D h
  have hD := constD_nonneg S β D h
  have hM3 := (constM3_pos S D h hβ0 hβ).le
  nlinarith [sq_nonneg β]

theorem posSemidef_sigma1Matrix (S : ℕ) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    (sigma1Matrix S β D h).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sigma1Matrix_def]
  · intro x
    have hA1 := varA1_nonneg S D h hβ0 hβ
    have hM := constM_pos S D h hβ0 hβ
    have hM3 := constM3_pos S D h hβ0 hβ
    have hM2 := constM2_pos S D h hβ0 hβ
    have hM1 := constM1_pos S D h hβ0 hβ
    have hdet : 0 ≤ varA1 S β D h * varB1 S β D h - (covC1 S β D h) ^ 2 := by
      have hcs := constG_mul_constD_sub_sq_nonneg S β D h
      rw [varA1_def, varB1_def, covC1_def]
      have hM_eq : constM S β D h =
          constM1 S β D h * constM2 S β D h + β ^ 4 * (constE S β D h) ^ 2 := rfl
      have hM13 : constM1 S β D h = constM3 S β D h + 2 * β ^ 2 * constG S β D h := by
        rw [constM1_def, constM3_def]; ring
      have hM2_eq : constM2 S β D h = 1 - β ^ 2 / 2 * constD S β D h := rfl
      have hident : (constG S β D h * constM2 S β D h + β ^ 2 / 2 * (constE S β D h) ^ 2) *
          (constD S β D h * constM1 S β D h - 2 * β ^ 2 * (constE S β D h) ^ 2) -
          (constE S β D h) ^ 2 * constM3 S β D h =
          constM S β D h * (constG S β D h * constD S β D h - (constE S β D h) ^ 2) := by
        rw [hM_eq, hM13, hM2_eq]; ring
      have hden : 0 < constM S β D h ^ 2 * constM3 S β D h :=
        mul_pos (sq_pos_of_pos hM) hM3
      have hrewrite :
          (constG S β D h * constM2 S β D h + β ^ 2 / 2 * constE S β D h ^ 2) /
              (constM S β D h * constM3 S β D h) *
            ((constD S β D h * constM1 S β D h - 2 * β ^ 2 * constE S β D h ^ 2) /
              constM S β D h) - (constE S β D h / constM S β D h) ^ 2 =
          (constM S β D h * (constG S β D h * constD S β D h - constE S β D h ^ 2)) /
            (constM S β D h ^ 2 * constM3 S β D h) := by
        field_simp [hM.ne', hM3.ne']
        linarith [hident]
      rw [hrewrite]
      exact div_nonneg (mul_nonneg hM.le hcs) hden.le
    have hform : star x ⬝ᵥ (sigma1Matrix S β D h *ᵥ x) =
        varA1 S β D h * (x 0) ^ 2 + 2 * covC1 S β D h * (x 0 * x 1) +
          varB1 S β D h * (x 1) ^ 2 := by
      simp [dotProduct, mulVec, sigma1Matrix_def, Fin.sum_univ_two]
      ring
    rw [hform]
    rcases eq_or_lt_of_le hA1 with hA0 | hApos
    · have hC0 : covC1 S β D h = 0 := by
        have hsq : (covC1 S β D h) ^ 2 ≤ 0 := by rw [← hA0, zero_mul, zero_sub] at hdet; linarith
        nlinarith [sq_nonneg (covC1 S β D h)]
      rw [← hA0, hC0]
      nlinarith [varB1_nonneg S D h hβ0 hβ, sq_nonneg (x 1)]
    · have hcomp : varA1 S β D h * (x 0) ^ 2 + 2 * covC1 S β D h * (x 0 * x 1) +
          varB1 S β D h * (x 1) ^ 2 =
          varA1 S β D h * (x 0 + (covC1 S β D h / varA1 S β D h) * x 1) ^ 2 +
            ((varA1 S β D h * varB1 S β D h - (covC1 S β D h) ^ 2) / varA1 S β D h) *
              (x 1) ^ 2 := by
        field_simp [hApos.ne']; ring
      rw [hcomp]
      exact add_nonneg (mul_nonneg hA1 (sq_nonneg _))
        (mul_nonneg (div_nonneg hdet hA1) (sq_nonneg _))

theorem tkSk_consistency (N S : ℕ) {β : ℝ} (D h : ℝ) (hN : 1 ≤ N)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    let M1 := constM1 S β D h
    let M2 := constM2 S β D h
    let A2sq := scaledVarA2 N S β D h
    let α2 := constG S β D h / M1 * (β ^ 2 * A2sq + 1 / (N : ℝ))
    let α1 := constH S β D h / ((N : ℝ) * M1)
    let α0 := β ^ 2 / (2 * M1) * constH S β D h
    let β2 := constD S β D h / (M2 * (N : ℝ))
    let β1 := constE S β D h / M2 * (β ^ 2 * A2sq + 1 / (N : ℝ))
    let β0 := -(2 * β ^ 2 * constE S β D h / M2)
    α1 + α0 * β2 = β1 + β0 * α2 ∧
      (α2 + α0 * β1) / (1 - α0 * β0) = scaledVarA1 N S β D h ∧
      (β2 + β0 * α1) / (1 - α0 * β0) = scaledVarB1 N S β D h ∧
      (α1 + α0 * β2) / (1 - α0 * β0) = scaledCovC1 N S β D h := by
  intro M1 M2 A2sq α2 α1 α0 β2 β1 β0
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1 := (constM1_pos S D h hβ0 hβ).ne'
  have hM2 := (constM2_pos S D h hβ0 hβ).ne'
  have hM3 := (constM3_pos S D h hβ0 hβ).ne'
  have hM := (constM_pos S D h hβ0 hβ).ne'
  have hEH : constE S β D h = constH S β D h := constE_eq_constH S β D h
  have hT12 : β ^ 2 * A2sq + 1 / (N : ℝ) = 1 / ((N : ℝ) * constM3 S β D h) :=
    claim_T12 N S D h hN hβ0 hβ
  have hM2_eq : constM2 S β D h = 1 - β ^ 2 / 2 * constD S β D h := rfl
  have hM13 : constM1 S β D h - 2 * β ^ 2 * constG S β D h = constM3 S β D h := by
    rw [constM1_def, constM3_def]; ring
  have hden : 1 - α0 * β0 = constM S β D h / (M1 * M2) := by
    dsimp [α0, β0, M1, M2]
    rw [constM_def, hEH]
    field_simp [hM1, hM2]
    ring
  have hcons : α1 + α0 * β2 = constE S β D h / ((N : ℝ) * M1 * M2) := by
    dsimp [α1, α0, β2, M1, M2]
    rw [← hEH]
    field_simp [hN0, hM1, hM2]
    rw [hM2_eq]; ring
  have hcons' : β1 + β0 * α2 = constE S β D h / ((N : ℝ) * M1 * M2) := by
    dsimp [β1, β0, α2, M1, M2]
    rw [hT12]
    field_simp [hN0, hM1, hM2, hM3]
    rw [← hM13]
    ring
  refine ⟨hcons.trans hcons'.symm, ?_, ?_, ?_⟩
  · dsimp [α2, α0, β1, M1, M2]
    rw [hT12, hden, scaledVarA1_def, varA1_def, ← hEH]
    dsimp [M1, M2]
    field_simp [hN0, hM1, hM2, hM3, hM]
  · dsimp [β2, β0, α1, M1, M2]
    rw [hden, scaledVarB1_def, varB1_def, ← hEH]
    dsimp [M1, M2]
    field_simp [hN0, hM1, hM2, hM]
    ring
  · rw [hcons, hden, scaledCovC1_def, covC1_def]
    dsimp [M1, M2]
    field_simp [hN0, hM1, hM2, hM]

theorem st_consistency (N S : ℕ) {β : ℝ} (D h : ℝ) (hN : 1 ≤ N)
    (hβ0 : 0 < β) (hβ : β < betaTilde S) :
    let M1 := constM1 S β D h
    let M2 := constM2 S β D h
    let A2sq := scaledVarA2 N S β D h
    let A1sq := scaledVarA1 N S β D h
    let B1sq := scaledVarB1 N S β D h
    let C1sq := scaledCovC1 N S β D h
    let α2 := (β ^ 2 / M1) * (constI5 S β D h * C1sq +
      2 * (2 * constG S β D h - constI3 S β D h) * A1sq +
      constI3 S β D h * A2sq + 1 / (β ^ 2 * (N : ℝ)) * constI3 S β D h)
    let α1 := (β ^ 2 / M1) * (1 / 2 * constI5 S β D h * B1sq +
      (2 * constG S β D h - constI3 S β D h) * C1sq +
      1 / (β ^ 2 * (N : ℝ)) * constI5 S β D h)
    let α0 := β ^ 2 * constE S β D h / M1
    let β2 := (β ^ 2 / M2) * (1 / 2 * constK4 S β D h * B1sq +
      (constE S β D h - constK3 S β D h) * C1sq + 1 / (β ^ 2 * (N : ℝ)) * constK4 S β D h)
    let β1 := (β ^ 2 / M2) * (constK4 S β D h * C1sq +
      2 * (constE S β D h - constK3 S β D h) * A1sq +
      constK3 S β D h * A2sq + 1 / (β ^ 2 * (N : ℝ)) * constK3 S β D h)
    let β0 := -(β ^ 2 * constE S β D h / M2)
    α1 + α0 * β2 = β1 + β0 * α2 ∧
      (α2 + α0 * β1) / (1 - α0 * β0) = scaledVarA0 N S β D h ∧
      (β2 + β0 * α1) / (1 - α0 * β0) = scaledVarB0 N S β D h ∧
      (α1 + α0 * β2) / (1 - α0 * β0) = scaledCovC0 N S β D h := by
  intro M1 M2 A2sq A1sq B1sq C1sq α2 α1 α0 β2 β1 β0
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβne : β ≠ 0 := hβ0.ne'
  have hM1 := (constM1_pos S D h hβ0.le hβ).ne'
  have hM2 := (constM2_pos S D h hβ0.le hβ).ne'
  have hM3 := (constM3_pos S D h hβ0.le hβ).ne'
  have hM := (constM_pos S D h hβ0.le hβ).ne'
  have hI5K3 : constI5 S β D h = constK3 S β D h := constI5_eq_constK3 S D h hβ0.le hβ
  obtain ⟨hrelA, hrelB, _⟩ := claim_rel1 N S D h hN hβ0 hβ
  have hA2rel : A2sq + 1 / (β ^ 2 * (N : ℝ)) =
      2 * A1sq + M2 / (β ^ 2 * (N : ℝ) * constM S β D h) := by
    linarith
  have hB1rel : 1 / 2 * B1sq + 1 / (β ^ 2 * (N : ℝ)) = M1 / (β ^ 2 * constM S β D h * (N : ℝ)) := by
    linarith
  have hC1 : C1sq = constE S β D h / ((N : ℝ) * constM S β D h) := by
    dsimp [C1sq]; rw [scaledCovC1_def, covC1_def]; ring
  have hden : 1 - α0 * β0 = constM S β D h / (M1 * M2) := by
    dsimp [α0, β0, M1, M2]
    rw [constM_def]
    field_simp [hM1, hM2]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- α1 + α0 * β2 = β1 + β0 * α2
    dsimp [α1, α0, β2, β1, β0]
    have hK4_lhs : β ^ 2 * constE S β D h / M1 *
        (β ^ 2 / M2 * (1 / 2 * B1sq + 1 / (β ^ 2 * (N : ℝ)))) =
        β ^ 2 / M2 * C1sq := by
      rw [hB1rel, hC1]; dsimp [M1, M2]; field_simp [hN0, hβne, hM1, hM2, hM]
    have hK3_lhs : β ^ 2 / M1 * (1 / 2 * B1sq + 1 / (β ^ 2 * (N : ℝ))) -
        β ^ 2 * constE S β D h / M1 * (β ^ 2 / M2 * C1sq) =
        1 / ((N : ℝ) * constM S β D h) * (1 - β ^ 4 * (constE S β D h) ^ 2 / (M1 * M2)) := by
      rw [hB1rel, hC1]; dsimp [M1, M2]; field_simp [hN0, hβne, hM1, hM2, hM]
    have hK3_rhs : β ^ 2 / M2 * (-2 * A1sq + (A2sq + 1 / (β ^ 2 * (N : ℝ)))) -
        β ^ 2 * constE S β D h / M2 * (β ^ 2 / M1 * C1sq) =
        1 / ((N : ℝ) * constM S β D h) * (1 - β ^ 4 * (constE S β D h) ^ 2 / (M1 * M2)) := by
      rw [hA2rel, hC1]; dsimp [M1, M2]; field_simp [hN0, hβne, hM1, hM2, hM]; ring
    have hI3_rhs : -(β ^ 2 * constE S β D h / M2) *
        (β ^ 2 / M1 * (-2 * A1sq + (A2sq + 1 / (β ^ 2 * (N : ℝ))))) =
        -(β ^ 2 / M1 * C1sq) := by
      rw [hA2rel, hC1]; dsimp [M1, M2]; field_simp [hN0, hβne, hM1, hM2, hM]; ring
    have hrem : β ^ 2 / M1 * (2 * constG S β D h * C1sq) +
        β ^ 2 * constE S β D h / M1 * (β ^ 2 / M2 * (constE S β D h * C1sq)) =
        β ^ 2 / M2 * (2 * constE S β D h * A1sq) -
        β ^ 2 * constE S β D h / M2 * (β ^ 2 / M1 * (4 * constG S β D h * A1sq)) := by
      dsimp [A1sq, C1sq, M1, M2]
      rw [scaledVarA1_def, varA1_def, scaledCovC1_def, covC1_def]
      have hM13' : constM1 S β D h - 2 * β ^ 2 * constG S β D h = constM3 S β D h := by
        rw [constM1_def, constM3_def]; ring
      field_simp [hN0, hβne, hM1, hM2, hM3, hM]
      rw [← hM13']
      ring
    have hL : β ^ 2 / M1 * (1 / 2 * constI5 S β D h * B1sq +
          (2 * constG S β D h - constI3 S β D h) * C1sq + 1 / (β ^ 2 * ↑N) * constI5 S β D h) +
        β ^ 2 * constE S β D h / M1 * (β ^ 2 / M2 * (1 / 2 * constK4 S β D h * B1sq +
          (constE S β D h - constK3 S β D h) * C1sq + 1 / (β ^ 2 * ↑N) * constK4 S β D h)) =
        constK4 S β D h * (β ^ 2 * constE S β D h / M1 *
          (β ^ 2 / M2 * (1 / 2 * B1sq + 1 / (β ^ 2 * ↑N)))) +
        constK3 S β D h * (β ^ 2 / M1 * (1 / 2 * B1sq + 1 / (β ^ 2 * ↑N)) -
          β ^ 2 * constE S β D h / M1 * (β ^ 2 / M2 * C1sq)) -
        constI3 S β D h * (β ^ 2 / M1 * C1sq) +
        (β ^ 2 / M1 * (2 * constG S β D h * C1sq) +
          β ^ 2 * constE S β D h / M1 * (β ^ 2 / M2 * (constE S β D h * C1sq))) := by
      rw [hI5K3]; ring
    have hR : β ^ 2 / M2 * (constK4 S β D h * C1sq +
          2 * (constE S β D h - constK3 S β D h) * A1sq + constK3 S β D h * A2sq +
          1 / (β ^ 2 * ↑N) * constK3 S β D h) +
        -(β ^ 2 * constE S β D h / M2) * (β ^ 2 / M1 * (constI5 S β D h * C1sq +
          2 * (2 * constG S β D h - constI3 S β D h) * A1sq + constI3 S β D h * A2sq +
          1 / (β ^ 2 * ↑N) * constI3 S β D h)) =
        constK4 S β D h * (β ^ 2 / M2 * C1sq) +
        constK3 S β D h * (β ^ 2 / M2 * (-2 * A1sq + (A2sq + 1 / (β ^ 2 * ↑N))) -
          β ^ 2 * constE S β D h / M2 * (β ^ 2 / M1 * C1sq)) +
        constI3 S β D h * (-(β ^ 2 * constE S β D h / M2) *
          (β ^ 2 / M1 * (-2 * A1sq + (A2sq + 1 / (β ^ 2 * ↑N))))) +
        (β ^ 2 / M2 * (2 * constE S β D h * A1sq) -
          β ^ 2 * constE S β D h / M2 * (β ^ 2 / M1 * (4 * constG S β D h * A1sq))) := by
      rw [hI5K3]; ring
    rw [hL, hR, hK4_lhs, hK3_lhs, hK3_rhs, hI3_rhs, hrem]; ring
  · dsimp [α2, α0, β1, A2sq, A1sq, C1sq, M1, M2]
    rw [hden, scaledVarA0_def, varA0_def, scaledVarA2_def, scaledVarA1_def, scaledCovC1_def]
    field_simp [hN0, hβne, hM1, hM2, hM]
    ring
  · dsimp [β2, β0, α1, B1sq, C1sq, M1, M2]
    rw [hden, scaledVarB0_def, varB0_def, scaledVarB1_def, scaledCovC1_def]
    field_simp [hN0, hβne, hM1, hM2, hM]
    ring
  · dsimp [α1, α0, β2, B1sq, C1sq, M1, M2]
    rw [hden, scaledCovC0_def, covC0_def, scaledVarB1_def, scaledCovC1_def]
    field_simp [hN0, hβne, hM1, hM2, hM]
    ring

end Papers.arxiv_2312_15774
