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

public import Papers.arxiv_2312_15774.FixedPoint

import Mathlib.Tactic

/-!
# Single-Spin Cavity Constants and Positivity Bounds

This module defines the single-spin cavity constants (`constA`..`constH`, `constI1`..`constI5`,
`constK1`..`constK4`, `constM1`..`constM3`, `constM`) and proves their linear relations
(`claim_constants_ST`), Cauchy-Schwarz inequality (`constG_mul_constD_sub_sq_nonneg`), and
high-temperature positivity (`constM1_pos`, `constM2_pos`, `constM3_pos`, `constM_pos`).

## Main declarations

- **Single-spin cavity constants**: `constA`, `constD`, `constE`, `constF`, `constG`, `constH`,
  `constM1`, `constM2`, `constM3`, `constM`, `constI1`, `constI2`, `constI3`, `constI4`, `constI5`,
  `constK1`, `constK2`, `constK3`, `constK4`, `claim_constants_ST`, `constM1_pos`, `constM2_pos`,
  `constM3_pos`, `constM_pos`, `constG_mul_constD_sub_sq_nonneg`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v2`):
  - Section 3.2 (`\label{constants}`, lines 861–898) and Section 4 (`\label{claim: constants2}`,
    `\label{claim: constants ST}`, lines 1799–1847).

## Formalization notes

None.
-/

@[expose] public section

open Finset Filter MeasureTheory Matrix
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 1. Single-Spin Cavity Constants (`\label{constants}`, `\label{claim: constants2}`) -/

/-- Constant $A = \nu_0((\epsilon_1 - \epsilon_3)(\epsilon_2 - \epsilon_4)\epsilon_{1, 2})$. -/
noncomputable def constA (S : ℕ) (β D h : ℝ) : ℝ :=
  nu0Fixed (S := S) (n := 4) β D h
    (fun s ↦ (Spin.toReal (s 0) - Spin.toReal (s 2)) *
      (Spin.toReal (s 1) - Spin.toReal (s 3)) * (Spin.toReal (s 0) * Spin.toReal (s 1)))

theorem constA_def (S : ℕ) (β D h : ℝ) :
    constA S β D h = nu0Fixed (S := S) (n := 4) β D h
      (fun s ↦ (Spin.toReal (s 0) - Spin.toReal (s 2)) *
        (Spin.toReal (s 1) - Spin.toReal (s 3)) * (Spin.toReal (s 0) * Spin.toReal (s 1))) := rfl

/-- Constant $D = \nu_0((\epsilon_1^2 - \epsilon_2^2)\epsilon_1^2)$. -/
noncomputable def constD (S : ℕ) (β D h : ℝ) : ℝ :=
  nu0Fixed (S := S) (n := 2) β D h
    (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) * (Spin.toReal (s 0)) ^ 2)

theorem constD_def (S : ℕ) (β D h : ℝ) :
    constD S β D h = nu0Fixed (S := S) (n := 2) β D h
      (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) *
        (Spin.toReal (s 0)) ^ 2) := rfl

/-- Constant $E = \nu_0((\epsilon_1^2 - \epsilon_2^2)\epsilon_{1, 3})$. -/
noncomputable def constE (S : ℕ) (β D h : ℝ) : ℝ :=
  nu0Fixed (S := S) (n := 3) β D h
    (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) *
      (Spin.toReal (s 0) * Spin.toReal (s 2)))

theorem constE_def (S : ℕ) (β D h : ℝ) :
    constE S β D h = nu0Fixed (S := S) (n := 3) β D h
      (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) *
        (Spin.toReal (s 0) * Spin.toReal (s 2))) := rfl

/-- Constant $F = \nu_0((\epsilon_{1, 3} - \epsilon_{2, 3})\epsilon_{1, 3})$. -/
noncomputable def constF (S : ℕ) (β D h : ℝ) : ℝ :=
  nu0Fixed (S := S) (n := 3) β D h
    (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 2) - Spin.toReal (s 1) * Spin.toReal (s 2)) *
      (Spin.toReal (s 0) * Spin.toReal (s 2)))

theorem constF_def (S : ℕ) (β D h : ℝ) :
    constF S β D h = nu0Fixed (S := S) (n := 3) β D h
      (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 2) - Spin.toReal (s 1) * Spin.toReal (s 2)) *
        (Spin.toReal (s 0) * Spin.toReal (s 2))) := rfl

/-- Constant $G = \nu_0((\epsilon_{1, 3} - \epsilon_{2, 3})\epsilon_{1, 4})$. -/
noncomputable def constG (S : ℕ) (β D h : ℝ) : ℝ :=
  nu0Fixed (S := S) (n := 4) β D h
    (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 2) - Spin.toReal (s 1) * Spin.toReal (s 2)) *
      (Spin.toReal (s 0) * Spin.toReal (s 3)))

theorem constG_def (S : ℕ) (β D h : ℝ) :
    constG S β D h = nu0Fixed (S := S) (n := 4) β D h
      (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 2) - Spin.toReal (s 1) * Spin.toReal (s 2)) *
        (Spin.toReal (s 0) * Spin.toReal (s 3))) := rfl

/-- Constant $H = \nu_0((\epsilon_{1, 3} - \epsilon_{2, 3})\epsilon_1^2)$. -/
noncomputable def constH (S : ℕ) (β D h : ℝ) : ℝ :=
  nu0Fixed (S := S) (n := 3) β D h
    (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 2) - Spin.toReal (s 1) * Spin.toReal (s 2)) *
      (Spin.toReal (s 0)) ^ 2)

theorem constH_def (S : ℕ) (β D h : ℝ) :
    constH S β D h = nu0Fixed (S := S) (n := 3) β D h
      (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 2) - Spin.toReal (s 1) * Spin.toReal (s 2)) *
        (Spin.toReal (s 0)) ^ 2) := rfl

/-- Normalizing constant $M_1 = 1 - \beta^2 (F - 3 G)$. -/
noncomputable def constM1 (S : ℕ) (β D h : ℝ) : ℝ :=
  1 - β ^ 2 * (constF S β D h - 3 * constG S β D h)

theorem constM1_def (S : ℕ) (β D h : ℝ) :
    constM1 S β D h = 1 - β ^ 2 * (constF S β D h - 3 * constG S β D h) := rfl

/-- Normalizing constant $M_2 = 1 - \frac{\beta^2}{2} D$. -/
noncomputable def constM2 (S : ℕ) (β D h : ℝ) : ℝ :=
  1 - β ^ 2 / 2 * constD S β D h

theorem constM2_def (S : ℕ) (β D h : ℝ) :
    constM2 S β D h = 1 - β ^ 2 / 2 * constD S β D h := rfl

/-- Normalizing constant $M_3 = 1 - \beta^2 (F - G)$. -/
noncomputable def constM3 (S : ℕ) (β D h : ℝ) : ℝ :=
  1 - β ^ 2 * (constF S β D h - constG S β D h)

theorem constM3_def (S : ℕ) (β D h : ℝ) :
    constM3 S β D h = 1 - β ^ 2 * (constF S β D h - constG S β D h) := rfl

/-- Combined normalizing denominator $M = M_1 M_2 + \beta^4 E^2$. -/
noncomputable def constM (S : ℕ) (β D h : ℝ) : ℝ :=
  constM1 S β D h * constM2 S β D h + β ^ 4 * (constE S β D h) ^ 2

theorem constM_def (S : ℕ) (β D h : ℝ) :
    constM S β D h = constM1 S β D h * constM2 S β D h + β ^ 4 * (constE S β D h) ^ 2 := rfl

/-- Constant $I_1 = \nu_0((\epsilon_{1, 2} - q)\epsilon_{1, 2})$. -/
noncomputable def constI1 (S : ℕ) (β D h : ℝ) : ℝ :=
  nu0Fixed (S := S) (n := 2) β D h
    (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
      (Spin.toReal (s 0) * Spin.toReal (s 1)))

theorem constI1_def (S : ℕ) (β D h : ℝ) :
    constI1 S β D h = nu0Fixed (S := S) (n := 2) β D h
      (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
        (Spin.toReal (s 0) * Spin.toReal (s 1))) := rfl

/-- Constant $I_2 = \nu_0((\epsilon_{1, 2} - q)\epsilon_{1, 3})$. -/
noncomputable def constI2 (S : ℕ) (β D h : ℝ) : ℝ :=
  nu0Fixed (S := S) (n := 3) β D h
    (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
      (Spin.toReal (s 0) * Spin.toReal (s 2)))

theorem constI2_def (S : ℕ) (β D h : ℝ) :
    constI2 S β D h = nu0Fixed (S := S) (n := 3) β D h
      (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
        (Spin.toReal (s 0) * Spin.toReal (s 2))) := rfl

/-- Constant $I_3 = \nu_0((\epsilon_{1, 2} - q)\epsilon_{3, 4})$. -/
noncomputable def constI3 (S : ℕ) (β D h : ℝ) : ℝ :=
  nu0Fixed (S := S) (n := 4) β D h
    (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
      (Spin.toReal (s 2) * Spin.toReal (s 3)))

theorem constI3_def (S : ℕ) (β D h : ℝ) :
    constI3 S β D h = nu0Fixed (S := S) (n := 4) β D h
      (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
        (Spin.toReal (s 2) * Spin.toReal (s 3))) := rfl

/-- Constant $I_4 = \nu_0((\epsilon_{1, 2} - q)\epsilon_1^2)$. -/
noncomputable def constI4 (S : ℕ) (β D h : ℝ) : ℝ :=
  nu0Fixed (S := S) (n := 2) β D h
    (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
      (Spin.toReal (s 0)) ^ 2)

theorem constI4_def (S : ℕ) (β D h : ℝ) :
    constI4 S β D h = nu0Fixed (S := S) (n := 2) β D h
      (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
        (Spin.toReal (s 0)) ^ 2) := rfl

/-- Constant $I_5 = \nu_0((\epsilon_{1, 2} - q)\epsilon_3^2)$. -/
noncomputable def constI5 (S : ℕ) (β D h : ℝ) : ℝ :=
  nu0Fixed (S := S) (n := 3) β D h
    (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
      (Spin.toReal (s 2)) ^ 2)

theorem constI5_def (S : ℕ) (β D h : ℝ) :
    constI5 S β D h = nu0Fixed (S := S) (n := 3) β D h
      (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
        (Spin.toReal (s 2)) ^ 2) := rfl

/-- Constant $K_1 = \nu_0((\epsilon_1^2 - p)\epsilon_{1, 2})$. -/
noncomputable def constK1 (S : ℕ) (β D h : ℝ) : ℝ :=
  nu0Fixed (S := S) (n := 2) β D h
    (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - fixedPointP S β D h) *
      (Spin.toReal (s 0) * Spin.toReal (s 1)))

theorem constK1_def (S : ℕ) (β D h : ℝ) :
    constK1 S β D h = nu0Fixed (S := S) (n := 2) β D h
      (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - fixedPointP S β D h) *
        (Spin.toReal (s 0) * Spin.toReal (s 1))) := rfl

/-- Constant $K_2 = \nu_0((\epsilon_1^2 - p)\epsilon_1^2)$. -/
noncomputable def constK2 (S : ℕ) (β D h : ℝ) : ℝ :=
  nu0Fixed (S := S) (n := 1) β D h
    (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - fixedPointP S β D h) * (Spin.toReal (s 0)) ^ 2)

theorem constK2_def (S : ℕ) (β D h : ℝ) :
    constK2 S β D h = nu0Fixed (S := S) (n := 1) β D h
      (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - fixedPointP S β D h) * (Spin.toReal (s 0)) ^ 2) := rfl

/-- Constant $K_3 = \nu_0((\epsilon_1^2 - p)\epsilon_{2, 3})$. -/
noncomputable def constK3 (S : ℕ) (β D h : ℝ) : ℝ :=
  nu0Fixed (S := S) (n := 3) β D h
    (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - fixedPointP S β D h) *
      (Spin.toReal (s 1) * Spin.toReal (s 2)))

theorem constK3_def (S : ℕ) (β D h : ℝ) :
    constK3 S β D h = nu0Fixed (S := S) (n := 3) β D h
      (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - fixedPointP S β D h) *
        (Spin.toReal (s 1) * Spin.toReal (s 2))) := rfl

/-- Constant $K_4 = \nu_0((\epsilon_1^2 - p)\epsilon_2^2)$. -/
noncomputable def constK4 (S : ℕ) (β D h : ℝ) : ℝ :=
  nu0Fixed (S := S) (n := 2) β D h
    (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - fixedPointP S β D h) * (Spin.toReal (s 1)) ^ 2)

theorem constK4_def (S : ℕ) (β D h : ℝ) :
    constK4 S β D h = nu0Fixed (S := S) (n := 2) β D h
      (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - fixedPointP S β D h) * (Spin.toReal (s 1)) ^ 2) := rfl

private lemma singleSpinQuenched_split_two {S n : ℕ} (β D h p q η : ℝ)
    (r₀ r₁ : Fin n) (hne : r₀ ≠ r₁) (f₀ f₁ : Spin S → ℝ) :
    singleSpinQuenched (S := S) (n := n) β D h p q η (fun s ↦ f₀ (s r₀) * f₁ (s r₁)) =
      singleSpinQuenched (S := S) (n := 1) β D h p q η (fun s ↦ f₀ (s 0)) *
        singleSpinQuenched (S := S) (n := 1) β D h p q η (fun s ↦ f₁ (s 0)) := by
  let e₀ : Fin 1 ↪ Fin n := ⟨fun _ ↦ r₀, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let e₁ : Fin 1 ↪ Fin n := ⟨fun _ ↦ r₁, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hdisj : ∀ i j : Fin 1, e₀ i ≠ e₁ j := fun _ _ h0 ↦ hne h0
  exact singleSpinQuenched_mul_of_disjoint β D h p q η e₀ e₁ hdisj
    (fun s ↦ f₀ (s 0)) (fun s ↦ f₁ (s 0))

private lemma singleSpinQuenched_split_three {S n : ℕ} (β D h p q η : ℝ)
    (r₀ r₁ r₂ : Fin n) (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (f₀ f₁ f₂ : Spin S → ℝ) :
    singleSpinQuenched (S := S) (n := n) β D h p q η
        (fun s ↦ f₀ (s r₀) * f₁ (s r₁) * f₂ (s r₂)) =
      singleSpinQuenched (S := S) (n := 1) β D h p q η (fun s ↦ f₀ (s 0)) *
        singleSpinQuenched (S := S) (n := 1) β D h p q η (fun s ↦ f₁ (s 0)) *
        singleSpinQuenched (S := S) (n := 1) β D h p q η (fun s ↦ f₂ (s 0)) := by
  let e01 : Fin 2 ↪ Fin n := ⟨![r₀, r₁], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  let e2 : Fin 1 ↪ Fin n := ⟨fun _ ↦ r₂, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hd : ∀ i : Fin 2, ∀ j : Fin 1, e01 i ≠ e2 j := fun i _ hij ↦ by
    fin_cases i
    · exact h02 hij
    · exact h12 hij
  have hsplit := singleSpinQuenched_mul_of_disjoint (S := S) β D h p q η e01 e2 hd
    (fun s : Fin 2 → Spin S ↦ f₀ (s 0) * f₁ (s 1)) (fun s : Fin 1 → Spin S ↦ f₂ (s 0))
  have h12' := singleSpinQuenched_split_two (S := S) (n := 2) β D h p q η 0 1 (by decide) f₀ f₁
  rw [h12'] at hsplit
  exact hsplit

private lemma singleSpinQuenched_split_four {S n : ℕ} (β D h p q η : ℝ)
    (r₀ r₁ r₂ r₃ : Fin n) (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h03 : r₀ ≠ r₃)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) (f₀ f₁ f₂ f₃ : Spin S → ℝ) :
    singleSpinQuenched (S := S) (n := n) β D h p q η
        (fun s ↦ f₀ (s r₀) * f₁ (s r₁) * f₂ (s r₂) * f₃ (s r₃)) =
      singleSpinQuenched (S := S) (n := 1) β D h p q η (fun s ↦ f₀ (s 0)) *
        singleSpinQuenched (S := S) (n := 1) β D h p q η (fun s ↦ f₁ (s 0)) *
        singleSpinQuenched (S := S) (n := 1) β D h p q η (fun s ↦ f₂ (s 0)) *
        singleSpinQuenched (S := S) (n := 1) β D h p q η (fun s ↦ f₃ (s 0)) := by
  let e012 : Fin 3 ↪ Fin n := ⟨![r₀, r₁, r₂], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  let e3 : Fin 1 ↪ Fin n := ⟨fun _ ↦ r₃, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hd : ∀ i : Fin 3, ∀ j : Fin 1, e012 i ≠ e3 j := fun i _ hij ↦ by
    fin_cases i
    · exact h03 hij
    · exact h13 hij
    · exact h23 hij
  have hsplit := singleSpinQuenched_mul_of_disjoint (S := S) β D h p q η e012 e3 hd
    (fun s : Fin 3 → Spin S ↦ f₀ (s 0) * f₁ (s 1) * f₂ (s 2)) (fun s : Fin 1 → Spin S ↦ f₃ (s 0))
  have h123 := singleSpinQuenched_split_three (S := S) (n := 3) β D h p q η 0 1 2
    (by decide) (by decide) (by decide) f₀ f₁ f₂
  rw [h123] at hsplit
  exact hsplit

private lemma singleSpinQuenched_one_eq_reindex {S : ℕ} (β D h p q η : ℝ) (f : Spin S → ℝ) :
    ∀ {n : ℕ} (r : Fin n),
      singleSpinQuenched (S := S) (n := n) β D h p q η (fun s ↦ f (s r)) =
        singleSpinQuenched (S := S) (n := 1) β D h p q η (fun s ↦ f (s 0)) := by
  intro n r
  let e : Fin 1 ↪ Fin n := ⟨fun _ ↦ r, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  exact singleSpinQuenched_reindex β D h p q η e (fun s ↦ f (s 0))

private noncomputable def b1 (S : ℕ) (β D h η : ℝ) : ℝ :=
  singleSpinQuenched (S := S) (n := 1) β D h (fixedPointP S β D h) (fixedPointQ S β D h) η
    (fun s ↦ Spin.toReal (s 0))

private noncomputable def b2 (S : ℕ) (β D h η : ℝ) : ℝ :=
  singleSpinQuenched (S := S) (n := 1) β D h (fixedPointP S β D h) (fixedPointQ S β D h) η
    (fun s ↦ (Spin.toReal (s 0)) ^ 2)

private noncomputable def b3 (S : ℕ) (β D h η : ℝ) : ℝ :=
  singleSpinQuenched (S := S) (n := 1) β D h (fixedPointP S β D h) (fixedPointQ S β D h) η
    (fun s ↦ (Spin.toReal (s 0)) ^ 3)

private noncomputable def b4 (S : ℕ) (β D h η : ℝ) : ℝ :=
  singleSpinQuenched (S := S) (n := 1) β D h (fixedPointP S β D h) (fixedPointQ S β D h) η
    (fun s ↦ (Spin.toReal (s 0)) ^ 4)

private lemma quenched_constD_integrand (S : ℕ) (β D h η : ℝ) :
    singleSpinQuenched (S := S) (n := 2) β D h (fixedPointP S β D h) (fixedPointQ S β D h) η
        (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) *
          (Spin.toReal (s 0)) ^ 2) =
      b4 S β D h η - (b2 S β D h η) ^ 2 := by
  let p := fixedPointP S β D h
  let q := fixedPointQ S β D h
  have heq : (fun s : Fin 2 → Spin S ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) *
      (Spin.toReal (s 0)) ^ 2) =
      fun s ↦ (Spin.toReal (s 0)) ^ 4 - (Spin.toReal (s 0)) ^ 2 * (Spin.toReal (s 1)) ^ 2 :=
    funext fun s ↦ by ring
  rw [heq, singleSpinQuenched_sub,
    singleSpinQuenched_one_eq_reindex (S := S) β D h p q η (fun x ↦ x.toReal ^ 4) 0,
    singleSpinQuenched_split_two (S := S) β D h p q η 0 1 (by decide)
      (fun x ↦ x.toReal ^ 2) (fun x ↦ x.toReal ^ 2)]
  simp only [b4, b2, sq, p, q]

private lemma quenched_constE_integrand (S : ℕ) (β D h η : ℝ) :
    singleSpinQuenched (S := S) (n := 3) β D h (fixedPointP S β D h) (fixedPointQ S β D h) η
        (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) *
          (Spin.toReal (s 0) * Spin.toReal (s 2))) =
      b3 S β D h η * b1 S β D h η - b2 S β D h η * (b1 S β D h η) ^ 2 := by
  let p := fixedPointP S β D h
  let q := fixedPointQ S β D h
  have heq : (fun s : Fin 3 → Spin S ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) *
      (Spin.toReal (s 0) * Spin.toReal (s 2))) =
      fun s ↦ (Spin.toReal (s 0)) ^ 3 * Spin.toReal (s 2) -
        Spin.toReal (s 0) * (Spin.toReal (s 1)) ^ 2 * Spin.toReal (s 2) :=
    funext fun s ↦ by ring
  rw [heq, singleSpinQuenched_sub,
    singleSpinQuenched_split_two (S := S) β D h p q η 0 2 (by decide)
      (fun x ↦ x.toReal ^ 3) Spin.toReal,
    singleSpinQuenched_split_three (S := S) β D h p q η 0 1 2 (by decide) (by decide) (by decide)
      Spin.toReal (fun x ↦ x.toReal ^ 2) Spin.toReal]
  simp only [b3, b2, b1, sq, p, q]; ring

private lemma quenched_constF_integrand (S : ℕ) (β D h η : ℝ) :
    singleSpinQuenched (S := S) (n := 3) β D h (fixedPointP S β D h) (fixedPointQ S β D h) η
        (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 2) - Spin.toReal (s 1) * Spin.toReal (s 2)) *
          (Spin.toReal (s 0) * Spin.toReal (s 2))) =
      (b2 S β D h η) ^ 2 - (b1 S β D h η) ^ 2 * b2 S β D h η := by
  let p := fixedPointP S β D h
  let q := fixedPointQ S β D h
  have heq : (fun s : Fin 3 → Spin S ↦
      (Spin.toReal (s 0) * Spin.toReal (s 2) - Spin.toReal (s 1) * Spin.toReal (s 2)) *
        (Spin.toReal (s 0) * Spin.toReal (s 2))) =
      fun s ↦ (Spin.toReal (s 0)) ^ 2 * (Spin.toReal (s 2)) ^ 2 -
        Spin.toReal (s 0) * Spin.toReal (s 1) * (Spin.toReal (s 2)) ^ 2 :=
    funext fun s ↦ by ring
  rw [heq, singleSpinQuenched_sub,
    singleSpinQuenched_split_two (S := S) β D h p q η 0 2 (by decide)
      (fun x ↦ x.toReal ^ 2) (fun x ↦ x.toReal ^ 2),
    singleSpinQuenched_split_three (S := S) β D h p q η 0 1 2 (by decide) (by decide) (by decide)
      Spin.toReal Spin.toReal (fun x ↦ x.toReal ^ 2)]
  simp only [b2, b1, sq, p, q]

private lemma quenched_constG_integrand (S : ℕ) (β D h η : ℝ) :
    singleSpinQuenched (S := S) (n := 4) β D h (fixedPointP S β D h) (fixedPointQ S β D h) η
        (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 2) - Spin.toReal (s 1) * Spin.toReal (s 2)) *
          (Spin.toReal (s 0) * Spin.toReal (s 3))) =
      (b1 S β D h η) ^ 2 * (b2 S β D h η - (b1 S β D h η) ^ 2) := by
  let p := fixedPointP S β D h
  let q := fixedPointQ S β D h
  have heq : (fun s : Fin 4 → Spin S ↦
      (Spin.toReal (s 0) * Spin.toReal (s 2) - Spin.toReal (s 1) * Spin.toReal (s 2)) *
        (Spin.toReal (s 0) * Spin.toReal (s 3))) =
      fun s ↦ (Spin.toReal (s 0)) ^ 2 * Spin.toReal (s 2) * Spin.toReal (s 3) -
        Spin.toReal (s 0) * Spin.toReal (s 1) * Spin.toReal (s 2) * Spin.toReal (s 3) :=
    funext fun s ↦ by ring
  rw [heq, singleSpinQuenched_sub,
    singleSpinQuenched_split_three (S := S) β D h p q η 0 2 3 (by decide) (by decide) (by decide)
      (fun x ↦ x.toReal ^ 2) Spin.toReal Spin.toReal,
    singleSpinQuenched_split_four (S := S) β D h p q η 0 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) Spin.toReal Spin.toReal Spin.toReal Spin.toReal]
  simp only [b2, b1, sq, p, q]; ring

private lemma quenched_constA_integrand (S : ℕ) (β D h η : ℝ) :
    singleSpinQuenched (S := S) (n := 4) β D h (fixedPointP S β D h) (fixedPointQ S β D h) η
        (fun s ↦ (Spin.toReal (s 0) - Spin.toReal (s 2)) *
          (Spin.toReal (s 1) - Spin.toReal (s 3)) * (Spin.toReal (s 0) * Spin.toReal (s 1))) =
      (b2 S β D h η - (b1 S β D h η) ^ 2) ^ 2 := by
  let p := fixedPointP S β D h
  let q := fixedPointQ S β D h
  have heq : (fun s : Fin 4 → Spin S ↦
      (Spin.toReal (s 0) - Spin.toReal (s 2)) * (Spin.toReal (s 1) - Spin.toReal (s 3)) *
        (Spin.toReal (s 0) * Spin.toReal (s 1))) =
      fun s ↦ (Spin.toReal (s 0)) ^ 2 * (Spin.toReal (s 1)) ^ 2 -
        (Spin.toReal (s 0)) ^ 2 * Spin.toReal (s 1) * Spin.toReal (s 3) -
        Spin.toReal (s 0) * (Spin.toReal (s 1)) ^ 2 * Spin.toReal (s 2) +
        Spin.toReal (s 0) * Spin.toReal (s 1) * Spin.toReal (s 2) * Spin.toReal (s 3) :=
    funext fun s ↦ by ring
  rw [heq, singleSpinQuenched_add, singleSpinQuenched_sub, singleSpinQuenched_sub,
    singleSpinQuenched_split_two (S := S) β D h p q η 0 1 (by decide)
      (fun x ↦ x.toReal ^ 2) (fun x ↦ x.toReal ^ 2),
    singleSpinQuenched_split_three (S := S) β D h p q η 0 1 3 (by decide) (by decide) (by decide)
      (fun x ↦ x.toReal ^ 2) Spin.toReal Spin.toReal,
    singleSpinQuenched_split_three (S := S) β D h p q η 0 1 2 (by decide) (by decide) (by decide)
      Spin.toReal (fun x ↦ x.toReal ^ 2) Spin.toReal,
    singleSpinQuenched_split_four (S := S) β D h p q η 0 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) Spin.toReal Spin.toReal Spin.toReal Spin.toReal]
  simp only [b2, b1, sq, p, q]; ring

theorem constE_eq_constH (S : ℕ) (β D h : ℝ) : constE S β D h = constH S β D h := by
  rw [constE_def, constH_def, nu0Fixed_def, nu0Fixed_def]
  simp_rw [nu0Single_def]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  have heq1 : (fun s : Fin 3 → Spin S ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) *
      (Spin.toReal (s 0) * Spin.toReal (s 2))) =
      fun s ↦ (Spin.toReal (s 0)) ^ 3 * Spin.toReal (s 2) -
        (Spin.toReal (s 1)) ^ 2 * Spin.toReal (s 0) * Spin.toReal (s 2) :=
    funext fun s ↦ by ring
  have heq2 : (fun s : Fin 3 → Spin S ↦ (Spin.toReal (s 0) * Spin.toReal (s 2) -
      Spin.toReal (s 1) * Spin.toReal (s 2)) * (Spin.toReal (s 0)) ^ 2) =
      fun s ↦ (Spin.toReal (s 0)) ^ 3 * Spin.toReal (s 2) -
        (Spin.toReal (s 0)) ^ 2 * Spin.toReal (s 1) * Spin.toReal (s 2) :=
    funext fun s ↦ by ring
  change singleSpinQuenched β D h (fixedPointP S β D h) (fixedPointQ S β D h) η _ =
    singleSpinQuenched β D h (fixedPointP S β D h) (fixedPointQ S β D h) η _
  rw [heq1, heq2, singleSpinQuenched_sub, singleSpinQuenched_sub]
  congr 1
  let e012 : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  have hsw := singleSpinQuenched_comp_equiv (S := S) β D h
    (fixedPointP S β D h) (fixedPointQ S β D h) η e012
    (fun s : Fin 3 → Spin S ↦ (Spin.toReal (s 1)) ^ 2 * Spin.toReal (s 0) * Spin.toReal (s 2))
  have h2 : e012 2 = 2 := rfl
  have h0 : e012 0 = 1 := rfl
  have h1 : e012 1 = 0 := rfl
  simpa only [Function.comp_apply, h0, h1, h2] using hsw.symm

theorem constA_eq_constF_sub_constG (S : ℕ) (β D h : ℝ) :
    constA S β D h = constF S β D h - constG S β D h := by
  rw [constA_def, constF_def, constG_def, nu0Fixed_def, nu0Fixed_def, nu0Fixed_def]
  simp_rw [nu0Single_def]
  rw [← integral_sub (integrable_singleSpinQuenched _ _ _ _ _ _)
    (integrable_singleSpinQuenched _ _ _ _ _ _)]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  change singleSpinQuenched β D h (fixedPointP S β D h) (fixedPointQ S β D h) η _ =
    singleSpinQuenched β D h (fixedPointP S β D h) (fixedPointQ S β D h) η _ -
      singleSpinQuenched β D h (fixedPointP S β D h) (fixedPointQ S β D h) η _
  rw [quenched_constA_integrand, quenched_constF_integrand, quenched_constG_integrand]
  ring

theorem claim_constants_ST (S : ℕ) (β D h : ℝ) :
    constI1 S β D h - constI2 S β D h = constF S β D h ∧
    constI2 S β D h - constI3 S β D h = constG S β D h ∧
    constI4 S β D h - constI5 S β D h = constE S β D h ∧
    constK1 S β D h - constK3 S β D h = constE S β D h ∧
    constK2 S β D h - constK4 S β D h = constD S β D h := by
  have hint : ∀ {n : ℕ} (F₁ F₂ : (Fin n → Spin S) → ℝ),
      nu0Fixed (S := S) β D h F₁ - nu0Fixed (S := S) β D h F₂ =
        nu0Fixed (S := S) β D h (fun s ↦ F₁ s - F₂ s) := fun F₁ F₂ ↦
    (nu0Single_sub β D h _ _ F₁ F₂).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [constI1_def, constI2_def, constF_def, nu0Fixed_def, nu0Fixed_def]
    let e1 : Fin 2 ↪ Fin 3 := ⟨![0, 2], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    let e2 : Fin 3 ↪ Fin 3 :=
      ⟨![2, 0, 1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    have h1 := (nu0Single_reindex β D h (fixedPointP S β D h) (fixedPointQ S β D h) e1
      (fun s : Fin 2 → Spin S ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
        (Spin.toReal (s 0) * Spin.toReal (s 1)))).symm
    have h2 := (nu0Single_reindex β D h (fixedPointP S β D h) (fixedPointQ S β D h) e2
      (fun s : Fin 3 → Spin S ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
        (Spin.toReal (s 0) * Spin.toReal (s 2)))).symm
    rw [h1, h2]
    change nu0Fixed β D h _ - nu0Fixed β D h _ = _
    rw [hint]
    have he10 : e1 0 = 0 := rfl
    have he11 : e1 1 = 2 := rfl
    have he20 : e2 0 = 2 := rfl
    have he21 : e2 1 = 0 := rfl
    have he22 : e2 2 = 1 := rfl
    have hf : (fun s : Fin 3 → Spin S ↦
        (Spin.toReal ((s ∘ e1) 0) * Spin.toReal ((s ∘ e1) 1) - fixedPointQ S β D h) *
            (Spin.toReal ((s ∘ e1) 0) * Spin.toReal ((s ∘ e1) 1)) -
          (Spin.toReal ((s ∘ e2) 0) * Spin.toReal ((s ∘ e2) 1) - fixedPointQ S β D h) *
            (Spin.toReal ((s ∘ e2) 0) * Spin.toReal ((s ∘ e2) 2))) =
        fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 2) - Spin.toReal (s 1) * Spin.toReal (s 2)) *
          (Spin.toReal (s 0) * Spin.toReal (s 2)) +
          (fixedPointQ S β D h * Spin.toReal (s 1) * Spin.toReal (s 2) -
            fixedPointQ S β D h * Spin.toReal (s 0) * Spin.toReal (s 2)) :=
      funext fun s ↦ by
        simp only [Function.comp_apply, he10, he11, he20, he21, he22]; ring
    rw [hf, nu0Fixed_def, nu0Single_add, nu0Single_sub]
    let e01 : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
    have hsw : nu0Single β D h (fixedPointP S β D h) (fixedPointQ S β D h)
        (fun s : Fin 3 → Spin S ↦ fixedPointQ S β D h * Spin.toReal (s 1) * Spin.toReal (s 2)) =
        nu0Single β D h (fixedPointP S β D h) (fixedPointQ S β D h)
          (fun s : Fin 3 → Spin S ↦
            fixedPointQ S β D h * Spin.toReal (s 0) * Spin.toReal (s 2)) := by
      have h := nu0Single_comp_equiv β D h (fixedPointP S β D h) (fixedPointQ S β D h) e01
        (fun s : Fin 3 → Spin S ↦ fixedPointQ S β D h * Spin.toReal (s 0) * Spin.toReal (s 2))
      have h0 : e01 0 = 1 := rfl
      have h2' : e01 2 = 2 := rfl
      simpa only [Function.comp_apply, h0, h2'] using h
    rw [hsw, sub_self, add_zero]; rfl
  · rw [constI2_def, constI3_def, constG_def, nu0Fixed_def, nu0Fixed_def]
    let e1 : Fin 3 ↪ Fin 4 := ⟨![0, 2, 3], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all⟩
    let e2 : Fin 4 ↪ Fin 4 := ⟨![0, 2, 1, 3], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all⟩
    have h1 := (nu0Single_reindex β D h (fixedPointP S β D h) (fixedPointQ S β D h) e1
      (fun s : Fin 3 → Spin S ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
        (Spin.toReal (s 0) * Spin.toReal (s 2)))).symm
    have h2 := (nu0Single_reindex β D h (fixedPointP S β D h) (fixedPointQ S β D h) e2
      (fun s : Fin 4 → Spin S ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
        (Spin.toReal (s 2) * Spin.toReal (s 3)))).symm
    rw [h1, h2]
    change nu0Fixed β D h _ - nu0Fixed β D h _ = _
    rw [hint]
    have he10 : e1 0 = 0 := rfl
    have he11 : e1 1 = 2 := rfl
    have he12 : e1 2 = 3 := rfl
    have he20 : e2 0 = 0 := rfl
    have he21 : e2 1 = 2 := rfl
    have he22 : e2 2 = 1 := rfl
    have he23 : e2 3 = 3 := rfl
    have hf : (fun s : Fin 4 → Spin S ↦
        (Spin.toReal ((s ∘ e1) 0) * Spin.toReal ((s ∘ e1) 1) - fixedPointQ S β D h) *
            (Spin.toReal ((s ∘ e1) 0) * Spin.toReal ((s ∘ e1) 2)) -
          (Spin.toReal ((s ∘ e2) 0) * Spin.toReal ((s ∘ e2) 1) - fixedPointQ S β D h) *
            (Spin.toReal ((s ∘ e2) 2) * Spin.toReal ((s ∘ e2) 3))) =
        fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 2) - Spin.toReal (s 1) * Spin.toReal (s 2)) *
          (Spin.toReal (s 0) * Spin.toReal (s 3)) +
          (fixedPointQ S β D h * Spin.toReal (s 1) * Spin.toReal (s 3) -
            fixedPointQ S β D h * Spin.toReal (s 0) * Spin.toReal (s 3)) :=
      funext fun s ↦ by
        simp only [Function.comp_apply, he10, he11, he12, he20, he21, he22, he23]; ring
    rw [hf, nu0Fixed_def, nu0Single_add, nu0Single_sub]
    let e01 : Fin 4 ≃ Fin 4 := Equiv.swap 0 1
    have hsw : nu0Single β D h (fixedPointP S β D h) (fixedPointQ S β D h)
        (fun s : Fin 4 → Spin S ↦ fixedPointQ S β D h * Spin.toReal (s 1) * Spin.toReal (s 3)) =
        nu0Single β D h (fixedPointP S β D h) (fixedPointQ S β D h)
          (fun s : Fin 4 → Spin S ↦
            fixedPointQ S β D h * Spin.toReal (s 0) * Spin.toReal (s 3)) := by
      have h := nu0Single_comp_equiv β D h (fixedPointP S β D h) (fixedPointQ S β D h) e01
        (fun s : Fin 4 → Spin S ↦ fixedPointQ S β D h * Spin.toReal (s 0) * Spin.toReal (s 3))
      have h0 : e01 0 = 1 := rfl
      have h3 : e01 3 = 3 := rfl
      simpa only [Function.comp_apply, h0, h3] using h
    rw [hsw, sub_self, add_zero]; rfl
  · rw [constI4_def, constI5_def, constE_def, nu0Fixed_def, nu0Fixed_def]
    let e1 : Fin 2 ↪ Fin 3 := ⟨![0, 2], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    let e2 : Fin 3 ↪ Fin 3 :=
      ⟨![1, 2, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    have h1 := (nu0Single_reindex β D h (fixedPointP S β D h) (fixedPointQ S β D h) e1
      (fun s : Fin 2 → Spin S ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
        (Spin.toReal (s 0)) ^ 2)).symm
    have h2 := (nu0Single_reindex β D h (fixedPointP S β D h) (fixedPointQ S β D h) e2
      (fun s : Fin 3 → Spin S ↦ (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) *
        (Spin.toReal (s 2)) ^ 2)).symm
    rw [h1, h2]
    change nu0Fixed β D h _ - nu0Fixed β D h _ = _
    rw [hint]
    have he10 : e1 0 = 0 := rfl
    have he11 : e1 1 = 2 := rfl
    have he20 : e2 0 = 1 := rfl
    have he21 : e2 1 = 2 := rfl
    have he22 : e2 2 = 0 := rfl
    have hf : (fun s : Fin 3 → Spin S ↦
        (Spin.toReal ((s ∘ e1) 0) * Spin.toReal ((s ∘ e1) 1) - fixedPointQ S β D h) *
            (Spin.toReal ((s ∘ e1) 0)) ^ 2 -
          (Spin.toReal ((s ∘ e2) 0) * Spin.toReal ((s ∘ e2) 1) - fixedPointQ S β D h) *
            (Spin.toReal ((s ∘ e2) 2)) ^ 2) =
        fun s ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) *
          (Spin.toReal (s 0) * Spin.toReal (s 2)) +
          ((Spin.toReal (s 1)) ^ 2 * Spin.toReal (s 0) * Spin.toReal (s 2) -
            (Spin.toReal (s 0)) ^ 2 * Spin.toReal (s 1) * Spin.toReal (s 2)) :=
      funext fun s ↦ by
        simp only [Function.comp_apply, he10, he11, he20, he21, he22]; ring
    rw [hf, nu0Fixed_def, nu0Single_add, nu0Single_sub]
    let e01 : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
    have hsw : nu0Single β D h (fixedPointP S β D h) (fixedPointQ S β D h)
        (fun s : Fin 3 → Spin S ↦ (Spin.toReal (s 1)) ^ 2 * Spin.toReal (s 0) * Spin.toReal (s 2)) =
        nu0Single β D h (fixedPointP S β D h) (fixedPointQ S β D h)
          (fun s : Fin 3 → Spin S ↦
            (Spin.toReal (s 0)) ^ 2 * Spin.toReal (s 1) * Spin.toReal (s 2)) := by
      have h := nu0Single_comp_equiv β D h (fixedPointP S β D h) (fixedPointQ S β D h) e01
        (fun s : Fin 3 → Spin S ↦ (Spin.toReal (s 0)) ^ 2 * Spin.toReal (s 1) * Spin.toReal (s 2))
      have h0 : e01 0 = 1 := rfl
      have h1' : e01 1 = 0 := rfl
      have h2' : e01 2 = 2 := rfl
      simpa only [Function.comp_apply, h0, h1', h2'] using h
    rw [hsw, sub_self, add_zero]; rfl
  · rw [constK1_def, constK3_def, constE_def, nu0Fixed_def, nu0Fixed_def]
    let e1 : Fin 2 ↪ Fin 3 := ⟨![0, 2], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    let e2 : Fin 3 ↪ Fin 3 :=
      ⟨![1, 0, 2], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    have h1 := (nu0Single_reindex β D h (fixedPointP S β D h) (fixedPointQ S β D h) e1
      (fun s : Fin 2 → Spin S ↦ ((Spin.toReal (s 0)) ^ 2 - fixedPointP S β D h) *
        (Spin.toReal (s 0) * Spin.toReal (s 1)))).symm
    have h2 := (nu0Single_reindex β D h (fixedPointP S β D h) (fixedPointQ S β D h) e2
      (fun s : Fin 3 → Spin S ↦ ((Spin.toReal (s 0)) ^ 2 - fixedPointP S β D h) *
        (Spin.toReal (s 1) * Spin.toReal (s 2)))).symm
    rw [h1, h2]
    change nu0Fixed β D h _ - nu0Fixed β D h _ = _
    rw [hint]
    have he10 : e1 0 = 0 := rfl
    have he11 : e1 1 = 2 := rfl
    have he20 : e2 0 = 1 := rfl
    have he21 : e2 1 = 0 := rfl
    have he22 : e2 2 = 2 := rfl
    have hf : (fun s : Fin 3 → Spin S ↦
        ((Spin.toReal ((s ∘ e1) 0)) ^ 2 - fixedPointP S β D h) *
            (Spin.toReal ((s ∘ e1) 0) * Spin.toReal ((s ∘ e1) 1)) -
          ((Spin.toReal ((s ∘ e2) 0)) ^ 2 - fixedPointP S β D h) *
            (Spin.toReal ((s ∘ e2) 1) * Spin.toReal ((s ∘ e2) 2))) =
        fun s ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) *
          (Spin.toReal (s 0) * Spin.toReal (s 2)) :=
      funext fun s ↦ by
        simp only [Function.comp_apply, he10, he11, he20, he21, he22]; ring
    rw [hf]
  · rw [constK2_def, constK4_def, constD_def]
    let e1 : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    let e2 : Fin 2 ↪ Fin 2 := ⟨![1, 0], fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · simp at hij
      · simp at hij
      · rfl⟩
    rw [nu0Fixed_def, nu0Fixed_def]
    have h1 := (nu0Single_reindex β D h (fixedPointP S β D h) (fixedPointQ S β D h) e1
      (fun s : Fin 1 → Spin S ↦ ((Spin.toReal (s 0)) ^ 2 - fixedPointP S β D h) *
        (Spin.toReal (s 0)) ^ 2)).symm
    have h2 := (nu0Single_reindex β D h (fixedPointP S β D h) (fixedPointQ S β D h) e2
      (fun s : Fin 2 → Spin S ↦ ((Spin.toReal (s 0)) ^ 2 - fixedPointP S β D h) *
        (Spin.toReal (s 1)) ^ 2)).symm
    rw [h1, h2]
    change nu0Fixed β D h _ - nu0Fixed β D h _ = _
    rw [hint]
    have he10 : e1 0 = 0 := rfl
    have he20 : e2 0 = 1 := rfl
    have he21 : e2 1 = 0 := rfl
    have hf : (fun s : Fin 2 → Spin S ↦
        ((Spin.toReal ((s ∘ e1) 0)) ^ 2 - fixedPointP S β D h) *
            (Spin.toReal ((s ∘ e1) 0)) ^ 2 -
          ((Spin.toReal ((s ∘ e2) 0)) ^ 2 - fixedPointP S β D h) *
            (Spin.toReal ((s ∘ e2) 1)) ^ 2) =
        fun s ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) * (Spin.toReal (s 0)) ^ 2 :=
      funext fun s ↦ by
        simp only [Function.comp_apply, he10, he20, he21]; ring
    rw [hf]

theorem constI5_eq_constK3 (S : ℕ) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    constI5 S β D h = constK3 S β D h := by
  rw [constI5_def, constK3_def, nu0Fixed_def, nu0Fixed_def]
  have he1 : (fun s : Fin 3 → Spin S ↦
      (Spin.toReal (s 0) * Spin.toReal (s 1) - fixedPointQ S β D h) * (Spin.toReal (s 2)) ^ 2) =
      fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 1) * (Spin.toReal (s 2)) ^ 2 -
        fixedPointQ S β D h * (Spin.toReal (s 2)) ^ 2 := funext fun s ↦ by ring
  have he2 : (fun s : Fin 3 → Spin S ↦
      ((Spin.toReal (s 0)) ^ 2 - fixedPointP S β D h) * (Spin.toReal (s 1) * Spin.toReal (s 2))) =
      fun s ↦ (Spin.toReal (s 0)) ^ 2 * Spin.toReal (s 1) * Spin.toReal (s 2) -
        fixedPointP S β D h * (Spin.toReal (s 1) * Spin.toReal (s 2)) := funext fun s ↦ by ring
  rw [he1, he2, nu0Single_sub, nu0Single_sub, nu0Single_const_mul, nu0Single_const_mul]
  let e012 : Fin 3 ≃ Fin 3 := ⟨![2, 1, 0], ![2, 1, 0],
    fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have h1 : nu0Single (S := S) (n := 3) β D h (fixedPointP S β D h) (fixedPointQ S β D h)
      (fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 1) * (Spin.toReal (s 2)) ^ 2) =
      nu0Single (S := S) (n := 3) β D h (fixedPointP S β D h) (fixedPointQ S β D h)
        (fun s ↦ (Spin.toReal (s 0)) ^ 2 * Spin.toReal (s 1) * Spin.toReal (s 2)) := by
    have hsw := nu0Single_comp_equiv (S := S) β D h (fixedPointP S β D h) (fixedPointQ S β D h) e012
      (fun s : Fin 3 → Spin S ↦ (Spin.toReal (s 0)) ^ 2 * Spin.toReal (s 1) * Spin.toReal (s 2))
    have hfun : (fun s : Fin 3 → Spin S ↦
        (Spin.toReal ((s ∘ e012) 0)) ^ 2 * Spin.toReal ((s ∘ e012) 1) *
          Spin.toReal ((s ∘ e012) 2)) =
        fun s ↦ Spin.toReal (s 0) * Spin.toReal (s 1) * (Spin.toReal (s 2)) ^ 2 :=
      funext fun s ↦ by dsimp [e012]; ring
    rw [← hfun]; exact hsw
  let ep : Fin 1 ↪ Fin 3 := ⟨fun _ ↦ 2, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let eqq : Fin 2 ↪ Fin 3 := ⟨![1, 2], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hp' : nu0Single (S := S) (n := 3) β D h (fixedPointP S β D h) (fixedPointQ S β D h)
      (fun s ↦ (Spin.toReal (s 2)) ^ 2) = fixedPointP S β D h := by
    have hrew := nu0Single_reindex β D h (fixedPointP S β D h) (fixedPointQ S β D h) ep
      (fun s : Fin 1 → Spin S ↦ (Spin.toReal (s 0)) ^ 2)
    have hfun : (fun s : Fin 3 → Spin S ↦ (Spin.toReal ((s ∘ ep) 0)) ^ 2) =
        fun s ↦ (Spin.toReal (s 2)) ^ 2 := rfl
    rw [← hfun, hrew]; exact fixedPointP_eq S D h hβ0 hβ
  have hq' : nu0Single (S := S) (n := 3) β D h (fixedPointP S β D h) (fixedPointQ S β D h)
      (fun s ↦ Spin.toReal (s 1) * Spin.toReal (s 2)) = fixedPointQ S β D h := by
    have hrew := nu0Single_reindex β D h (fixedPointP S β D h) (fixedPointQ S β D h) eqq
      (fun s : Fin 2 → Spin S ↦ Spin.toReal (s 0) * Spin.toReal (s 1))
    have hfun : (fun s : Fin 3 → Spin S ↦ Spin.toReal ((s ∘ eqq) 0) * Spin.toReal ((s ∘ eqq) 1)) =
        fun s ↦ Spin.toReal (s 1) * Spin.toReal (s 2) := rfl
    rw [← hfun, hrew]; exact fixedPointQ_eq S D h hβ0 hβ
  rw [h1, hp', hq', mul_comm (fixedPointQ S β D h) (fixedPointP S β D h)]

theorem constI4_eq_constK1 (S : ℕ) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    constI4 S β D h = constK1 S β D h := by
  have h5 := (claim_constants_ST S β D h).2.2.1
  have h4 := (claim_constants_ST S β D h).2.2.2.1
  have hI5K3 := constI5_eq_constK3 S D h hβ0 hβ
  linarith

/-! ### 2. Nonnegativity, Cauchy-Schwarz (`GD - E² ≥ 0`), and `M` Positivity -/

theorem constA_nonneg (S : ℕ) (β D h : ℝ) : 0 ≤ constA S β D h := by
  rw [constA_def, nu0Fixed_def, nu0Single_def]
  refine integral_nonneg fun η ↦ ?_
  rw [quenched_constA_integrand]
  exact sq_nonneg _

theorem constG_nonneg (S : ℕ) (β D h : ℝ) : 0 ≤ constG S β D h := by
  rw [constG_def, nu0Fixed_def, nu0Single_def]
  refine integral_nonneg fun η ↦ ?_
  rw [quenched_constG_integrand]
  have hvar : 0 ≤ b2 S β D h η - (b1 S β D h η) ^ 2 := by
    have h0 := sq_nonneg (b2 S β D h η - (b1 S β D h η) ^ 2)
    have hint : singleSpinQuenched (S := S) (n := 1) β D h
        (fixedPointP S β D h) (fixedPointQ S β D h) η
        (fun s ↦ (Spin.toReal (s 0) - b1 S β D h η) ^ 2) =
        b2 S β D h η - (b1 S β D h η) ^ 2 := by
      have hexp : (fun s : Fin 1 → Spin S ↦ (Spin.toReal (s 0) - b1 S β D h η) ^ 2) =
          fun s ↦ (Spin.toReal (s 0)) ^ 2 - 2 * b1 S β D h η * Spin.toReal (s 0) +
            (b1 S β D h η) ^ 2 := funext fun s ↦ by ring
      rw [hexp, singleSpinQuenched_add, singleSpinQuenched_sub, singleSpinQuenched_const_mul,
        singleSpinQuenched_const]
      change b2 S β D h η - 2 * b1 S β D h η * b1 S β D h η + (b1 S β D h η) ^ 2 = _
      ring
    rw [← hint]
    exact singleSpinQuenched_nonneg _ _ _ _ _ _ fun _ ↦ sq_nonneg _
  exact mul_nonneg (sq_nonneg _) hvar

theorem constD_nonneg (S : ℕ) (β D h : ℝ) : 0 ≤ constD S β D h := by
  rw [constD_def, nu0Fixed_def, nu0Single_def]
  refine integral_nonneg fun η ↦ ?_
  rw [quenched_constD_integrand]
  have hint : singleSpinQuenched (S := S) (n := 1) β D h
      (fixedPointP S β D h) (fixedPointQ S β D h) η
      (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - b2 S β D h η) ^ 2) =
      b4 S β D h η - (b2 S β D h η) ^ 2 := by
    have hexp : (fun s : Fin 1 → Spin S ↦ ((Spin.toReal (s 0)) ^ 2 - b2 S β D h η) ^ 2) =
        fun s ↦ (Spin.toReal (s 0)) ^ 4 - 2 * b2 S β D h η * (Spin.toReal (s 0)) ^ 2 +
          (b2 S β D h η) ^ 2 := funext fun s ↦ by ring
    rw [hexp, singleSpinQuenched_add, singleSpinQuenched_sub, singleSpinQuenched_const_mul,
      singleSpinQuenched_const]
    change b4 S β D h η - 2 * b2 S β D h η * b2 S β D h η + (b2 S β D h η) ^ 2 = _
    ring
  rw [← hint]
  exact singleSpinQuenched_nonneg _ _ _ _ _ _ fun _ ↦ sq_nonneg _

theorem constF_sub_constG_nonneg (S : ℕ) (β D h : ℝ) : 0 ≤ constF S β D h - constG S β D h := by
  rw [← constA_eq_constF_sub_constG]
  exact constA_nonneg S β D h

theorem constF_nonneg (S : ℕ) (β D h : ℝ) : 0 ≤ constF S β D h := by
  linarith [constF_sub_constG_nonneg S β D h, constG_nonneg S β D h]

theorem constG_mul_constD_sub_sq_nonneg (S : ℕ) (β D h : ℝ) :
    0 ≤ constG S β D h * constD S β D h - (constE S β D h) ^ 2 := by
  let gG : ℝ → ℝ := fun η ↦
    b1 S β D h η ^ 2 * (b2 S β D h η - (b1 S β D h η) ^ 2)
  let gD : ℝ → ℝ := fun η ↦ b4 S β D h η - (b2 S β D h η) ^ 2
  let gE : ℝ → ℝ := fun η ↦ b3 S β D h η * b1 S β D h η - b2 S β D h η * (b1 S β D h η) ^ 2
  have hG : constG S β D h = ∫ η, gG η ∂(gaussianReal 0 1) := by
    rw [constG_def, nu0Fixed_def, nu0Single_def]
    exact integral_congr_ae (Eventually.of_forall fun η ↦ quenched_constG_integrand S β D h η)
  have hD : constD S β D h = ∫ η, gD η ∂(gaussianReal 0 1) := by
    rw [constD_def, nu0Fixed_def, nu0Single_def]
    exact integral_congr_ae (Eventually.of_forall fun η ↦ quenched_constD_integrand S β D h η)
  have hE : constE S β D h = ∫ η, gE η ∂(gaussianReal 0 1) := by
    rw [constE_def, nu0Fixed_def, nu0Single_def]
    exact integral_congr_ae (Eventually.of_forall fun η ↦ quenched_constE_integrand S β D h η)
  have hquenched : ∀ η : ℝ, ∀ t : ℝ, 0 ≤ t ^ 2 * gG η + 2 * t * gE η + gD η := by
    intro η t
    have hid : singleSpinQuenched (S := S) (n := 1) β D h
        (fixedPointP S β D h) (fixedPointQ S β D h) η
        (fun s ↦ (t * b1 S β D h η * (Spin.toReal (s 0) - b1 S β D h η) +
          ((Spin.toReal (s 0)) ^ 2 - b2 S β D h η)) ^ 2) =
        t ^ 2 * gG η + 2 * t * gE η + gD η := by
      have hexp' : (fun s : Fin 1 → Spin S ↦
          (t * b1 S β D h η * (Spin.toReal (s 0) - b1 S β D h η) +
            ((Spin.toReal (s 0)) ^ 2 - b2 S β D h η)) ^ 2) =
          fun s ↦ (Spin.toReal (s 0)) ^ 4 +
            (2 * t * b1 S β D h η) * (Spin.toReal (s 0)) ^ 3 +
            (t ^ 2 * (b1 S β D h η) ^ 2 - 2 * t * (b1 S β D h η) ^ 2 - 2 * b2 S β D h η) *
              (Spin.toReal (s 0)) ^ 2 +
            (-2 * t ^ 2 * (b1 S β D h η) ^ 3 - 2 * t * b1 S β D h η * b2 S β D h η) *
              Spin.toReal (s 0) +
            (t ^ 2 * (b1 S β D h η) ^ 4 + 2 * t * (b1 S β D h η) ^ 2 * b2 S β D h η +
              (b2 S β D h η) ^ 2) := funext fun s ↦ by ring
      rw [hexp', singleSpinQuenched_add, singleSpinQuenched_add, singleSpinQuenched_add,
        singleSpinQuenched_add, singleSpinQuenched_const_mul, singleSpinQuenched_const_mul,
        singleSpinQuenched_const_mul, singleSpinQuenched_const]
      change b4 S β D h η + 2 * t * b1 S β D h η * b3 S β D h η +
          (t ^ 2 * (b1 S β D h η) ^ 2 - 2 * t * (b1 S β D h η) ^ 2 - 2 * b2 S β D h η) *
            b2 S β D h η +
          (-2 * t ^ 2 * (b1 S β D h η) ^ 3 - 2 * t * b1 S β D h η * b2 S β D h η) *
            b1 S β D h η +
          (t ^ 2 * (b1 S β D h η) ^ 4 + 2 * t * (b1 S β D h η) ^ 2 * b2 S β D h η +
            (b2 S β D h η) ^ 2) = t ^ 2 * gG η + 2 * t * gE η + gD η
      dsimp only [gG, gE, gD]
      ring
    rw [← hid]
    exact singleSpinQuenched_nonneg _ _ _ _ _ _ fun _ ↦ sq_nonneg _
  have hbG : Integrable gG (gaussianReal 0 1) := by
    rw [show gG = fun η ↦ singleSpinQuenched (S := S) (n := 4) β D h
        (fixedPointP S β D h) (fixedPointQ S β D h) η
        (fun s ↦ (Spin.toReal (s 0) * Spin.toReal (s 2) - Spin.toReal (s 1) * Spin.toReal (s 2)) *
          (Spin.toReal (s 0) * Spin.toReal (s 3))) from
      funext fun η ↦ (quenched_constG_integrand S β D h η).symm]
    exact integrable_singleSpinQuenched _ _ _ _ _ _
  have hbD : Integrable gD (gaussianReal 0 1) := by
    rw [show gD = fun η ↦ singleSpinQuenched (S := S) (n := 2) β D h
        (fixedPointP S β D h) (fixedPointQ S β D h) η
        (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) *
          (Spin.toReal (s 0)) ^ 2) from
      funext fun η ↦ (quenched_constD_integrand S β D h η).symm]
    exact integrable_singleSpinQuenched _ _ _ _ _ _
  have hbE : Integrable gE (gaussianReal 0 1) := by
    rw [show gE = fun η ↦ singleSpinQuenched (S := S) (n := 3) β D h
        (fixedPointP S β D h) (fixedPointQ S β D h) η
        (fun s ↦ ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2) *
          (Spin.toReal (s 0) * Spin.toReal (s 2))) from
      funext fun η ↦ (quenched_constE_integrand S β D h η).symm]
    exact integrable_singleSpinQuenched _ _ _ _ _ _
  have hquad : ∀ t : ℝ,
      0 ≤ t ^ 2 * constG S β D h + 2 * t * constE S β D h + constD S β D h := fun t ↦ by
    have hint_ge : 0 ≤ ∫ η, (t ^ 2 * gG η + 2 * t * gE η) + gD η ∂(gaussianReal 0 1) :=
      integral_nonneg fun η ↦ hquenched η t
    have hadd2 : ∫ η, (t ^ 2 * gG η + 2 * t * gE η) + gD η ∂(gaussianReal 0 1) =
        (∫ η, t ^ 2 * gG η + 2 * t * gE η ∂(gaussianReal 0 1)) +
          ∫ η, gD η ∂(gaussianReal 0 1) :=
      integral_add ((hbG.const_mul (t ^ 2)).add (hbE.const_mul (2 * t))) hbD
    have hadd1 : ∫ η, t ^ 2 * gG η + 2 * t * gE η ∂(gaussianReal 0 1) =
        (∫ η, t ^ 2 * gG η ∂(gaussianReal 0 1)) + ∫ η, 2 * t * gE η ∂(gaussianReal 0 1) :=
      integral_add (hbG.const_mul (t ^ 2)) (hbE.const_mul (2 * t))
    rw [hG, hE, hD, ← integral_const_mul (t ^ 2), ← integral_const_mul (2 * t)]
    linarith [hadd1, hadd2, hint_ge]
  rcases eq_or_lt_of_le (constG_nonneg S β D h) with hG0 | hGpos
  · have hq' : ∀ t : ℝ, 0 ≤ 2 * t * constE S β D h + constD S β D h := fun t ↦ by
      simpa [← hG0] using hquad t
    have hE0 : constE S β D h = 0 := by
      by_contra hne
      have hbad := hq' (-(constD S β D h + 1) / (2 * constE S β D h))
      have h2ne : 2 * constE S β D h ≠ 0 := mul_ne_zero two_ne_zero hne
      have : 2 * (-(constD S β D h + 1) / (2 * constE S β D h)) * constE S β D h +
          constD S β D h = -1 := by field_simp [h2ne]; ring
      linarith
    rw [← hG0, hE0]; norm_num
  · have hq := hquad (-(constE S β D h / constG S β D h))
    have hGne : constG S β D h ≠ 0 := hGpos.ne'
    have hcalc : (-(constE S β D h / constG S β D h)) ^ 2 * constG S β D h +
        2 * (-(constE S β D h / constG S β D h)) * constE S β D h + constD S β D h =
        (constG S β D h * constD S β D h - (constE S β D h) ^ 2) / constG S β D h := by
      field_simp [hGne]; ring
    rw [hcalc] at hq
    exact (mul_nonneg hq hGpos.le).trans_eq (div_mul_cancel₀ _ hGne)

private lemma abs_nu0Fixed_le_of_bdd {S n : ℕ} (β D h : ℝ) {F : (Fin n → Spin S) → ℝ} {C : ℝ}
    (hF : ∀ s, |F s| ≤ C) :
    |nu0Fixed (S := S) β D h F| ≤ C :=
  abs_nu0Single_le_of_bdd β D h (fixedPointP S β D h) (fixedPointQ S β D h) hF

theorem abs_constA_le (S : ℕ) (β D h : ℝ) : |constA S β D h| ≤ 4 * (S : ℝ) ^ 4 := by
  rw [constA_def]
  refine abs_nu0Fixed_le_of_bdd β D h fun s ↦ ?_
  have hs0 := Spin.abs_toReal_le (s 0)
  have hs1 := Spin.abs_toReal_le (s 1)
  have hs2 := Spin.abs_toReal_le (s 2)
  have hs3 := Spin.abs_toReal_le (s 3)
  have hd02 : |Spin.toReal (s 0) - Spin.toReal (s 2)| ≤ 2 * (S : ℝ) :=
    (abs_sub _ _).trans (by linarith)
  have hd13 : |Spin.toReal (s 1) - Spin.toReal (s 3)| ≤ 2 * (S : ℝ) :=
    (abs_sub _ _).trans (by linarith)
  have hp : |Spin.toReal (s 0) * Spin.toReal (s 1)| ≤ (S : ℝ) ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hs0 hs1 (abs_nonneg _) (Nat.cast_nonneg S)
  rw [abs_mul, abs_mul]
  calc
    |Spin.toReal (s 0) - Spin.toReal (s 2)| * |Spin.toReal (s 1) - Spin.toReal (s 3)| *
        |Spin.toReal (s 0) * Spin.toReal (s 1)|
      ≤ (2 * (S : ℝ)) * (2 * (S : ℝ)) * (S : ℝ) ^ 2 :=
        mul_le_mul (mul_le_mul hd02 hd13 (abs_nonneg _) (by positivity)) hp (abs_nonneg _)
          (by positivity)
    _ = 4 * (S : ℝ) ^ 4 := by ring

theorem abs_constD_le (S : ℕ) (β D h : ℝ) : |constD S β D h| ≤ 2 * (S : ℝ) ^ 4 := by
  rw [constD_def]
  refine abs_nu0Fixed_le_of_bdd β D h fun s ↦ ?_
  have hs0 := Spin.toReal_sq_le (s 0)
  have hs1 := Spin.toReal_sq_le (s 1)
  have hd : |(Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2| ≤ 2 * (S : ℝ) ^ 2 :=
    (abs_sub _ _).trans (by
      rw [abs_sq (Spin.toReal (s 0)), abs_sq (Spin.toReal (s 1))]; linarith)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (Spin.toReal (s 0)))]
  calc
    |(Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2| * (Spin.toReal (s 0)) ^ 2
      ≤ (2 * (S : ℝ) ^ 2) * (S : ℝ) ^ 2 :=
        mul_le_mul hd hs0 (sq_nonneg _) (by positivity)
    _ = 2 * (S : ℝ) ^ 4 := by ring

theorem abs_constF_le (S : ℕ) (β D h : ℝ) : |constF S β D h| ≤ 2 * (S : ℝ) ^ 4 := by
  rw [constF_def]
  refine abs_nu0Fixed_le_of_bdd β D h fun s ↦ ?_
  have hs0 := Spin.abs_toReal_le (s 0)
  have hs1 := Spin.abs_toReal_le (s 1)
  have hs2 := Spin.abs_toReal_le (s 2)
  have hp02 : |Spin.toReal (s 0) * Spin.toReal (s 2)| ≤ (S : ℝ) ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hs0 hs2 (abs_nonneg _) (Nat.cast_nonneg S)
  have hp12 : |Spin.toReal (s 1) * Spin.toReal (s 2)| ≤ (S : ℝ) ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hs1 hs2 (abs_nonneg _) (Nat.cast_nonneg S)
  rw [abs_mul]
  exact (mul_le_mul ((abs_sub _ _).trans (add_le_add hp02 hp12)) hp02 (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem abs_constG_le (S : ℕ) (β D h : ℝ) : |constG S β D h| ≤ 2 * (S : ℝ) ^ 4 := by
  rw [constG_def]
  refine abs_nu0Fixed_le_of_bdd β D h fun s ↦ ?_
  have hs0 := Spin.abs_toReal_le (s 0)
  have hs1 := Spin.abs_toReal_le (s 1)
  have hs2 := Spin.abs_toReal_le (s 2)
  have hs3 := Spin.abs_toReal_le (s 3)
  have hp02 : |Spin.toReal (s 0) * Spin.toReal (s 2)| ≤ (S : ℝ) ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hs0 hs2 (abs_nonneg _) (Nat.cast_nonneg S)
  have hp12 : |Spin.toReal (s 1) * Spin.toReal (s 2)| ≤ (S : ℝ) ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hs1 hs2 (abs_nonneg _) (Nat.cast_nonneg S)
  have hp03 : |Spin.toReal (s 0) * Spin.toReal (s 3)| ≤ (S : ℝ) ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hs0 hs3 (abs_nonneg _) (Nat.cast_nonneg S)
  rw [abs_mul]
  exact (mul_le_mul ((abs_sub _ _).trans (add_le_add hp02 hp12)) hp03 (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

private lemma beta_sq_const_lt_one (S : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    β ^ 2 * (S : ℝ) ^ 4 < 1 / 256 := by
  have hS_lt : (S : ℝ) < (S : ℝ) + 1 := lt_add_one _
  have hβ_lt : β < 1 / (16 * ((S : ℝ) + 1) ^ 2) := by rw [← betaTilde_def]; exact hβ
  have hsq : β ^ 2 < (1 / (16 * ((S : ℝ) + 1) ^ 2)) ^ 2 :=
    pow_lt_pow_left₀ hβ_lt hβ0 (by decide)
  have h4 : (S : ℝ) ^ 4 < ((S : ℝ) + 1) ^ 4 :=
    pow_lt_pow_left₀ hS_lt (Nat.cast_nonneg S) (by decide)
  calc
    β ^ 2 * (S : ℝ) ^ 4 ≤ β ^ 2 * ((S : ℝ) + 1) ^ 4 :=
      mul_le_mul_of_nonneg_left h4.le (sq_nonneg β)
    _ < (1 / (16 * ((S : ℝ) + 1) ^ 2)) ^ 2 * ((S : ℝ) + 1) ^ 4 :=
      mul_lt_mul_of_pos_right hsq (by positivity)
    _ = 1 / 256 := by
      have hne : ((S : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]; ring

theorem constM1_pos (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    0 < constM1 S β D h := by
  rw [constM1_def]
  have hbd := beta_sq_const_lt_one S hβ0 hβ
  have hF : constF S β D h ≤ 2 * (S : ℝ) ^ 4 := (abs_le.mp (abs_constF_le S β D h)).2
  have hG : 0 ≤ constG S β D h := constG_nonneg S β D h
  have hFG : β ^ 2 * (constF S β D h - 3 * constG S β D h) ≤ 2 * (β ^ 2 * (S : ℝ) ^ 4) := by
    calc
      β ^ 2 * (constF S β D h - 3 * constG S β D h) ≤ β ^ 2 * (2 * (S : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg β)
      _ = 2 * (β ^ 2 * (S : ℝ) ^ 4) := by ring
  linarith

theorem constM2_pos (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    0 < constM2 S β D h := by
  rw [constM2_def]
  have hbd := beta_sq_const_lt_one S hβ0 hβ
  have hD : constD S β D h ≤ 2 * (S : ℝ) ^ 4 := (abs_le.mp (abs_constD_le S β D h)).2
  have hle : β ^ 2 / 2 * constD S β D h ≤ β ^ 2 * (S : ℝ) ^ 4 := by
    calc
      β ^ 2 / 2 * constD S β D h ≤ β ^ 2 / 2 * (2 * (S : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      _ = β ^ 2 * (S : ℝ) ^ 4 := by ring
  linarith

theorem constM3_pos (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    0 < constM3 S β D h := by
  rw [constM3_def, ← constA_eq_constF_sub_constG]
  have hbd := beta_sq_const_lt_one S hβ0 hβ
  have hA : constA S β D h ≤ 4 * (S : ℝ) ^ 4 := (abs_le.mp (abs_constA_le S β D h)).2
  have hle : β ^ 2 * constA S β D h ≤ 4 * (β ^ 2 * (S : ℝ) ^ 4) := by
    calc
      β ^ 2 * constA S β D h ≤ β ^ 2 * (4 * (S : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hA (sq_nonneg β)
      _ = 4 * (β ^ 2 * (S : ℝ) ^ 4) := by ring
  linarith

theorem constM_pos (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    0 < constM S β D h := by
  rw [constM_def]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (constM1_pos S D h hβ0 hβ) (constM2_pos S D h hβ0 hβ))
    (by positivity)

theorem constM_le_constM1 (S : ℕ) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    constM S β D h ≤ constM1 S β D h := by
  have hM3 : constM3 S β D h = constM1 S β D h - 2 * β ^ 2 * constG S β D h := by
    rw [constM3_def, constM1_def]; ring
  have hdiff : constM S β D h - constM1 S β D h =
      -(β ^ 2 * constD S β D h / 2) * constM3 S β D h -
        β ^ 4 * (constG S β D h * constD S β D h - (constE S β D h) ^ 2) := by
    rw [constM_def, constM2_def, hM3]; ring
  have hcs := constG_mul_constD_sub_sq_nonneg S β D h
  have hD := constD_nonneg S β D h
  have hM3_pos := (constM3_pos S D h hβ0 hβ).le
  have h1 : 0 ≤ (β ^ 2 * constD S β D h / 2) * constM3 S β D h :=
    mul_nonneg (by positivity) hM3_pos
  have h2 : 0 ≤ β ^ 4 * (constG S β D h * constD S β D h - (constE S β D h) ^ 2) :=
    mul_nonneg (by positivity) hcs
  linarith


end Papers.arxiv_2312_15774
