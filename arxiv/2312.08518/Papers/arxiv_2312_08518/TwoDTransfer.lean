module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ridvan Ozdemir, Junshan Lin, "A rigorous
   mathematical theory for topological phases and edge modes in spring-mass mechanical systems",
   arXiv:2312.08518, https://arxiv.org/abs/2312.08518, DOI:
   https://doi.org/10.1098/rspa.2023.0910. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08518.Defs

import Papers.arxiv_2312_08518.TwoDBandsAndGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Honeycomb Transfer Matrices and Decay Branch Selection

Formalization of the two-dimensional glued honeycomb transfer-matrix eigenvalues and eigenvectors,
eigenpair identities (`transferMatrix2DR_eigen`, `transferMatrix2DL_eigen`), and decay-branch
classification (`remark_evec_xi`). Uses standard Lean axioms.
-/

public section

namespace Papers.arxiv_2312_08518

open Complex Real Matrix

/-! ### 2D Transfer Matrices, Eigenpairs, and Decay Branch Selection -/

/-- Complex discriminant square root `√(ξ² - 4|z|²)` in the 2D transfer-matrix eigenvalues. -/
noncomputable def transferDisc2D (β a kPar ωSq : ℝ) : ℂ :=
  let ξ := xi2D β a kPar ωSq
  let Δ := ξ ^ 2 - 4 * ‖z2D a kPar‖ ^ 2
  if 0 ≤ Δ then (Real.sqrt Δ : ℂ) else Complex.I * (Real.sqrt (-Δ) : ℂ)

lemma transferDisc2D_def (β a kPar ωSq : ℝ) :
    transferDisc2D β a kPar ωSq =
      let ξ := xi2D β a kPar ωSq
      let Δ := ξ ^ 2 - 4 * ‖z2D a kPar‖ ^ 2
      if 0 ≤ Δ then (Real.sqrt Δ : ℂ) else Complex.I * (Real.sqrt (-Δ) : ℂ) := by rfl

/-- Right transfer-matrix eigenvalue `λ_{R,+}`. -/
noncomputable def transferEig2DRPlus (β a kPar ωSq : ℝ) : ℂ :=
  ((xi2D β a kPar ωSq : ℂ) + transferDisc2D β a kPar ωSq) / (2 * star (z2D a kPar))

lemma transferEig2DRPlus_def (β a kPar ωSq : ℝ) :
    transferEig2DRPlus β a kPar ωSq =
      ((xi2D β a kPar ωSq : ℂ) + transferDisc2D β a kPar ωSq) /
        (2 * star (z2D a kPar)) := by rfl

/-- Right transfer-matrix eigenvalue `λ_{R,-}`. -/
noncomputable def transferEig2DRMinus (β a kPar ωSq : ℝ) : ℂ :=
  ((xi2D β a kPar ωSq : ℂ) - transferDisc2D β a kPar ωSq) / (2 * star (z2D a kPar))

lemma transferEig2DRMinus_def (β a kPar ωSq : ℝ) :
    transferEig2DRMinus β a kPar ωSq =
      ((xi2D β a kPar ωSq : ℂ) - transferDisc2D β a kPar ωSq) /
        (2 * star (z2D a kPar)) := by rfl

/-- Left transfer-matrix eigenvalue `λ_{L,+}`. -/
noncomputable def transferEig2DLPlus (β a kPar ωSq : ℝ) : ℂ :=
  ((xi2D β a kPar ωSq : ℂ) + transferDisc2D β a kPar ωSq) / (2 * z2D a kPar)

lemma transferEig2DLPlus_def (β a kPar ωSq : ℝ) :
    transferEig2DLPlus β a kPar ωSq =
      ((xi2D β a kPar ωSq : ℂ) + transferDisc2D β a kPar ωSq) / (2 * z2D a kPar) := by rfl

/-- Left transfer-matrix eigenvalue `λ_{L,-}`. -/
noncomputable def transferEig2DLMinus (β a kPar ωSq : ℝ) : ℂ :=
  ((xi2D β a kPar ωSq : ℂ) - transferDisc2D β a kPar ωSq) / (2 * z2D a kPar)

lemma transferEig2DLMinus_def (β a kPar ωSq : ℝ) :
    transferEig2DLMinus β a kPar ωSq =
      ((xi2D β a kPar ωSq : ℂ) - transferDisc2D β a kPar ωSq) / (2 * z2D a kPar) := by rfl

/-- Right transfer-matrix eigenvector `v_{R,+}`. -/
noncomputable def transferVec2DRPlus (β a kPar ωSq : ℝ) : Fin 2 → ℂ :=
  cvec2 (sigma2D β ωSq : ℂ) (transferEig2DRPlus β a kPar ωSq + z2D a kPar)

lemma transferVec2DRPlus_def (β a kPar ωSq : ℝ) :
    transferVec2DRPlus β a kPar ωSq =
      cvec2 (sigma2D β ωSq : ℂ) (transferEig2DRPlus β a kPar ωSq + z2D a kPar) := by rfl

/-- Right transfer-matrix eigenvector `v_{R,-}`. -/
noncomputable def transferVec2DRMinus (β a kPar ωSq : ℝ) : Fin 2 → ℂ :=
  cvec2 (sigma2D β ωSq : ℂ) (transferEig2DRMinus β a kPar ωSq + z2D a kPar)

lemma transferVec2DRMinus_def (β a kPar ωSq : ℝ) :
    transferVec2DRMinus β a kPar ωSq =
      cvec2 (sigma2D β ωSq : ℂ) (transferEig2DRMinus β a kPar ωSq + z2D a kPar) := by rfl

/-- Left transfer-matrix eigenvector `v_{L,+}`. -/
noncomputable def transferVec2DLPlus (β a kPar ωSq : ℝ) : Fin 2 → ℂ :=
  cvec2 (sigma2D β ωSq : ℂ) (transferEig2DLPlus β a kPar ωSq + star (z2D a kPar))

lemma transferVec2DLPlus_def (β a kPar ωSq : ℝ) :
    transferVec2DLPlus β a kPar ωSq =
      cvec2 (sigma2D β ωSq : ℂ) (transferEig2DLPlus β a kPar ωSq + star (z2D a kPar)) := by rfl

/-- Left transfer-matrix eigenvector `v_{L,-}`. -/
noncomputable def transferVec2DLMinus (β a kPar ωSq : ℝ) : Fin 2 → ℂ :=
  cvec2 (sigma2D β ωSq : ℂ) (transferEig2DLMinus β a kPar ωSq + star (z2D a kPar))

lemma transferVec2DLMinus_def (β a kPar ωSq : ℝ) :
    transferVec2DLMinus β a kPar ωSq =
      cvec2 (sigma2D β ωSq : ℂ) (transferEig2DLMinus β a kPar ωSq + star (z2D a kPar)) := by rfl

private lemma transferDisc2D_sq (β a kPar ωSq : ℝ) :
    (transferDisc2D β a kPar ωSq) ^ 2 =
      ((xi2D β a kPar ωSq ^ 2 - 4 * ‖z2D a kPar‖ ^ 2 : ℝ) : ℂ) := by
  rw [transferDisc2D_def]
  dsimp only
  set Δ := xi2D β a kPar ωSq ^ 2 - 4 * ‖z2D a kPar‖ ^ 2
  split_ifs with hΔ
  · rw [← Complex.ofReal_pow, Real.sq_sqrt hΔ]
  · have hneg : 0 ≤ -Δ := by linarith
    calc
      (Complex.I * (Real.sqrt (-Δ) : ℂ)) ^ 2 =
          Complex.I ^ 2 * ((Real.sqrt (-Δ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = (-1) * ((-Δ : ℝ) : ℂ) := by rw [Complex.I_sq, Real.sq_sqrt hneg]
      _ = (Δ : ℂ) := by push_cast; ring

private lemma mul_star_eq_normSq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply]

/-- Determinant, trace, and eigenpair properties of the right 2D transfer matrix `T_R`. -/
theorem transferMatrix2DR_eigen (β a kPar ωSq : ℝ) (hz : z2D a kPar ≠ 0) :
    (transferMatrix2DR β a kPar ωSq).det = z2D a kPar / star (z2D a kPar) ∧
    transferMatrix2DR β a kPar ωSq *ᵥ transferVec2DRPlus β a kPar ωSq =
      transferEig2DRPlus β a kPar ωSq • transferVec2DRPlus β a kPar ωSq ∧
    transferMatrix2DR β a kPar ωSq *ᵥ transferVec2DRMinus β a kPar ωSq =
      transferEig2DRMinus β a kPar ωSq • transferVec2DRMinus β a kPar ωSq ∧
    transferEig2DRPlus β a kPar ωSq * transferEig2DRMinus β a kPar ωSq =
      (transferMatrix2DR β a kPar ωSq).det ∧
    transferEig2DRPlus β a kPar ωSq + transferEig2DRMinus β a kPar ωSq =
      Matrix.trace (transferMatrix2DR β a kPar ωSq) := by
  set z := z2D a kPar
  set zb := star z
  set τ : ℂ := ((tau2D β ωSq : ℝ) : ℂ)
  set σ : ℂ := ((sigma2D β ωSq : ℝ) : ℂ)
  set ξ : ℝ := xi2D β a kPar ωSq
  set D : ℂ := transferDisc2D β a kPar ωSq
  have hzb : zb ≠ 0 := star_ne_zero.mpr hz
  have hzzb : z * zb = ((‖z‖ ^ 2 : ℝ) : ℂ) := mul_star_eq_normSq z
  have hDsq : D ^ 2 = ((ξ ^ 2 - 4 * ‖z‖ ^ 2 : ℝ) : ℂ) := transferDisc2D_sq β a kPar ωSq
  have hDsq_c : D ^ 2 = (ξ : ℂ) ^ 2 - 4 * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [hDsq]
    push_cast
    ring
  have hξ : (ξ : ℂ) = τ * σ - 1 - ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [ξ, τ, σ]
    rw [xi2D_def]
    push_cast
    ring
  have hτσ0 : τ * σ = (ξ : ℂ) + z * zb + 1 := by linear_combination -hξ - hzzb
  have hdet : (transferMatrix2DR β a kPar ωSq).det = z / zb := by
    rw [transferMatrix2DR_def, Matrix.det_smul, Fintype.card_fin, mat2_det]
    change (1 / zb) ^ 2 * (-((‖z‖ ^ 2 : ℝ) : ℂ) * (τ * σ - 1) - zb * σ * (-z * τ)) = z / zb
    rw [← hzzb]
    field_simp
    ring
  refine ⟨hdet, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · change (transferMatrix2DR β a kPar ωSq *ᵥ transferVec2DRPlus β a kPar ωSq) 0 =
        (transferEig2DRPlus β a kPar ωSq • transferVec2DRPlus β a kPar ωSq) 0
      rw [transferMatrix2DR_def, transferVec2DRPlus_def, transferEig2DRPlus_def]
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mat2_mulVec_zero, cvec2_zero,
        cvec2_one]
      change (1 / zb) * (-((‖z‖ ^ 2 : ℝ) : ℂ) * σ +
          zb * σ * (((ξ : ℂ) + D) / (2 * zb) + z)) =
        (((ξ : ℂ) + D) / (2 * zb)) * σ
      rw [← hzzb]
      field_simp
      ring
    · change (transferMatrix2DR β a kPar ωSq *ᵥ transferVec2DRPlus β a kPar ωSq) 1 =
        (transferEig2DRPlus β a kPar ωSq • transferVec2DRPlus β a kPar ωSq) 1
      rw [transferMatrix2DR_def, transferVec2DRPlus_def, transferEig2DRPlus_def]
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mat2_mulVec_one, cvec2_zero,
        cvec2_one]
      change (1 / zb) * (-z * τ * σ + (τ * σ - 1) * (((ξ : ℂ) + D) / (2 * zb) + z)) =
        (((ξ : ℂ) + D) / (2 * zb)) * (((ξ : ℂ) + D) / (2 * zb) + z)
      rw [mul_assoc (-z) τ σ, hτσ0]
      field_simp
      linear_combination -hDsq_c - 4 * hzzb
  · ext i
    fin_cases i
    · change (transferMatrix2DR β a kPar ωSq *ᵥ transferVec2DRMinus β a kPar ωSq) 0 =
        (transferEig2DRMinus β a kPar ωSq • transferVec2DRMinus β a kPar ωSq) 0
      rw [transferMatrix2DR_def, transferVec2DRMinus_def, transferEig2DRMinus_def]
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mat2_mulVec_zero, cvec2_zero,
        cvec2_one]
      change (1 / zb) * (-((‖z‖ ^ 2 : ℝ) : ℂ) * σ +
          zb * σ * (((ξ : ℂ) - D) / (2 * zb) + z)) =
        (((ξ : ℂ) - D) / (2 * zb)) * σ
      rw [← hzzb]
      field_simp
      ring
    · change (transferMatrix2DR β a kPar ωSq *ᵥ transferVec2DRMinus β a kPar ωSq) 1 =
        (transferEig2DRMinus β a kPar ωSq • transferVec2DRMinus β a kPar ωSq) 1
      rw [transferMatrix2DR_def, transferVec2DRMinus_def, transferEig2DRMinus_def]
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mat2_mulVec_one, cvec2_zero,
        cvec2_one]
      change (1 / zb) * (-z * τ * σ + (τ * σ - 1) * (((ξ : ℂ) - D) / (2 * zb) + z)) =
        (((ξ : ℂ) - D) / (2 * zb)) * (((ξ : ℂ) - D) / (2 * zb) + z)
      rw [mul_assoc (-z) τ σ, hτσ0]
      field_simp
      linear_combination -hDsq_c - 4 * hzzb
  · rw [transferEig2DRPlus_def, transferEig2DRMinus_def, hdet]
    change (((ξ : ℂ) + D) / (2 * zb)) * (((ξ : ℂ) - D) / (2 * zb)) = z / zb
    field_simp
    linear_combination -hDsq_c - 4 * hzzb
  · rw [transferEig2DRPlus_def, transferEig2DRMinus_def, transferMatrix2DR_def, Matrix.trace_smul]
    simp only [Matrix.trace_fin_two, mat2_apply_00, mat2_apply_11, smul_eq_mul]
    change ((ξ : ℂ) + D) / (2 * zb) + ((ξ : ℂ) - D) / (2 * zb) =
      (1 / zb) * (-((‖z‖ ^ 2 : ℝ) : ℂ) + (τ * σ - 1))
    rw [hξ]
    field_simp
    ring

/-- Determinant, trace, and eigenpair properties of the left 2D transfer matrix `T_L`. -/
theorem transferMatrix2DL_eigen (β a kPar ωSq : ℝ) (hz : z2D a kPar ≠ 0) :
    (transferMatrix2DL β a kPar ωSq).det = star (z2D a kPar) / z2D a kPar ∧
    transferMatrix2DL β a kPar ωSq *ᵥ transferVec2DLPlus β a kPar ωSq =
      transferEig2DLPlus β a kPar ωSq • transferVec2DLPlus β a kPar ωSq ∧
    transferMatrix2DL β a kPar ωSq *ᵥ transferVec2DLMinus β a kPar ωSq =
      transferEig2DLMinus β a kPar ωSq • transferVec2DLMinus β a kPar ωSq ∧
    transferEig2DLPlus β a kPar ωSq * transferEig2DLMinus β a kPar ωSq =
      (transferMatrix2DL β a kPar ωSq).det ∧
    transferEig2DLPlus β a kPar ωSq + transferEig2DLMinus β a kPar ωSq =
      Matrix.trace (transferMatrix2DL β a kPar ωSq) := by
  set z := z2D a kPar
  set zb := star z
  set τ : ℂ := ((tau2D β ωSq : ℝ) : ℂ)
  set σ : ℂ := ((sigma2D β ωSq : ℝ) : ℂ)
  set ξ : ℝ := xi2D β a kPar ωSq
  set D : ℂ := transferDisc2D β a kPar ωSq
  have hzzb : z * zb = ((‖z‖ ^ 2 : ℝ) : ℂ) := mul_star_eq_normSq z
  have hDsq : D ^ 2 = ((ξ ^ 2 - 4 * ‖z‖ ^ 2 : ℝ) : ℂ) := transferDisc2D_sq β a kPar ωSq
  have hDsq_c : D ^ 2 = (ξ : ℂ) ^ 2 - 4 * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [hDsq]
    push_cast
    ring
  have hξ : (ξ : ℂ) = τ * σ - 1 - ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [ξ, τ, σ]
    rw [xi2D_def]
    push_cast
    ring
  have hτσ0 : τ * σ = (ξ : ℂ) + z * zb + 1 := by linear_combination -hξ - hzzb
  have hdet : (transferMatrix2DL β a kPar ωSq).det = zb / z := by
    rw [transferMatrix2DL_def, Matrix.det_smul, Fintype.card_fin, mat2_det]
    change (1 / z) ^ 2 * (-((‖z‖ ^ 2 : ℝ) : ℂ) * (τ * σ - 1) - z * σ * (-zb * τ)) = zb / z
    rw [← hzzb]
    field_simp
    ring
  refine ⟨hdet, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · change (transferMatrix2DL β a kPar ωSq *ᵥ transferVec2DLPlus β a kPar ωSq) 0 =
        (transferEig2DLPlus β a kPar ωSq • transferVec2DLPlus β a kPar ωSq) 0
      rw [transferMatrix2DL_def, transferVec2DLPlus_def, transferEig2DLPlus_def]
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mat2_mulVec_zero, cvec2_zero,
        cvec2_one]
      change (1 / z) * (-((‖z‖ ^ 2 : ℝ) : ℂ) * σ +
          z * σ * (((ξ : ℂ) + D) / (2 * z) + zb)) =
        (((ξ : ℂ) + D) / (2 * z)) * σ
      rw [← hzzb]
      field_simp
      ring
    · change (transferMatrix2DL β a kPar ωSq *ᵥ transferVec2DLPlus β a kPar ωSq) 1 =
        (transferEig2DLPlus β a kPar ωSq • transferVec2DLPlus β a kPar ωSq) 1
      rw [transferMatrix2DL_def, transferVec2DLPlus_def, transferEig2DLPlus_def]
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mat2_mulVec_one, cvec2_zero,
        cvec2_one]
      change (1 / z) * (-zb * τ * σ + (τ * σ - 1) * (((ξ : ℂ) + D) / (2 * z) + zb)) =
        (((ξ : ℂ) + D) / (2 * z)) * (((ξ : ℂ) + D) / (2 * z) + zb)
      rw [mul_assoc (-zb) τ σ, hτσ0]
      field_simp
      linear_combination -hDsq_c - 4 * hzzb
  · ext i
    fin_cases i
    · change (transferMatrix2DL β a kPar ωSq *ᵥ transferVec2DLMinus β a kPar ωSq) 0 =
        (transferEig2DLMinus β a kPar ωSq • transferVec2DLMinus β a kPar ωSq) 0
      rw [transferMatrix2DL_def, transferVec2DLMinus_def, transferEig2DLMinus_def]
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mat2_mulVec_zero, cvec2_zero,
        cvec2_one]
      change (1 / z) * (-((‖z‖ ^ 2 : ℝ) : ℂ) * σ +
          z * σ * (((ξ : ℂ) - D) / (2 * z) + zb)) =
        (((ξ : ℂ) - D) / (2 * z)) * σ
      rw [← hzzb]
      field_simp
      ring
    · change (transferMatrix2DL β a kPar ωSq *ᵥ transferVec2DLMinus β a kPar ωSq) 1 =
        (transferEig2DLMinus β a kPar ωSq • transferVec2DLMinus β a kPar ωSq) 1
      rw [transferMatrix2DL_def, transferVec2DLMinus_def, transferEig2DLMinus_def]
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mat2_mulVec_one, cvec2_zero,
        cvec2_one]
      change (1 / z) * (-zb * τ * σ + (τ * σ - 1) * (((ξ : ℂ) - D) / (2 * z) + zb)) =
        (((ξ : ℂ) - D) / (2 * z)) * (((ξ : ℂ) - D) / (2 * z) + zb)
      rw [mul_assoc (-zb) τ σ, hτσ0]
      field_simp
      linear_combination -hDsq_c - 4 * hzzb
  · rw [transferEig2DLPlus_def, transferEig2DLMinus_def, hdet]
    change (((ξ : ℂ) + D) / (2 * z)) * (((ξ : ℂ) - D) / (2 * z)) = zb / z
    field_simp
    linear_combination -hDsq_c - 4 * hzzb
  · rw [transferEig2DLPlus_def, transferEig2DLMinus_def, transferMatrix2DL_def, Matrix.trace_smul]
    simp only [Matrix.trace_fin_two, mat2_apply_00, mat2_apply_11, smul_eq_mul]
    change ((ξ : ℂ) + D) / (2 * z) + ((ξ : ℂ) - D) / (2 * z) =
      (1 / z) * (-((‖z‖ ^ 2 : ℝ) : ℂ) + (τ * σ - 1))
    rw [hξ]
    field_simp
    ring

/-- Decay-branch classification for the 2D transfer-matrix eigenvalues in terms of `ξ`. -/
theorem remark_evec_xi (β a kPar ωSq : ℝ) (hz : z2D a kPar ≠ 0) :
    let ξ := xi2D β a kPar ωSq
    let z := z2D a kPar
    (ξ ^ 2 - 4 * ‖z‖ ^ 2 < 0 →
      ‖transferEig2DRPlus β a kPar ωSq‖ = 1 ∧
      ‖transferEig2DRMinus β a kPar ωSq‖ = 1 ∧
      ‖transferEig2DLPlus β a kPar ωSq‖ = 1 ∧
      ‖transferEig2DLMinus β a kPar ωSq‖ = 1) ∧
    (‖transferEig2DRPlus β a kPar ωSq‖ < 1 ↔ ξ < 0 ∧ 4 * ‖z‖ ^ 2 < ξ ^ 2) ∧
    (‖transferEig2DRMinus β a kPar ωSq‖ < 1 ↔ 0 < ξ ∧ 4 * ‖z‖ ^ 2 < ξ ^ 2) ∧
    (‖transferEig2DLPlus β a kPar ωSq‖ < 1 ↔ ξ < 0 ∧ 4 * ‖z‖ ^ 2 < ξ ^ 2) ∧
    (‖transferEig2DLMinus β a kPar ωSq‖ < 1 ↔ 0 < ξ ∧ 4 * ‖z‖ ^ 2 < ξ ^ 2) ∧
    (4 * ‖z‖ ^ 2 ≤ ξ ^ 2 →
      transferEig2DLPlus β a kPar ωSq = star (transferEig2DRPlus β a kPar ωSq) ∧
      transferEig2DLMinus β a kPar ωSq = star (transferEig2DRMinus β a kPar ωSq)) := by
  intro ξ z
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h2z_pos : 0 < 2 * ‖z‖ := by positivity
  have hnorm_star : ‖star z‖ = ‖z‖ := Complex.norm_conj z
  have hdisc_neg : ∀ hlt : ξ ^ 2 - 4 * ‖z‖ ^ 2 < 0,
      let r := Real.sqrt (4 * ‖z‖ ^ 2 - ξ ^ 2)
      transferDisc2D β a kPar ωSq = Complex.I * (r : ℂ) ∧
      ‖(ξ : ℂ) + Complex.I * (r : ℂ)‖ = 2 * ‖z‖ ∧
      ‖(ξ : ℂ) - Complex.I * (r : ℂ)‖ = 2 * ‖z‖ := by
    intro hlt r
    have hD : transferDisc2D β a kPar ωSq = Complex.I * (r : ℂ) := by
      rw [transferDisc2D_def]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by linarith))]
      have hneg : -(ξ ^ 2 - 4 * ‖z‖ ^ 2) = 4 * ‖z‖ ^ 2 - ξ ^ 2 := by ring
      rw [hneg]
    have hrsq : r ^ 2 = 4 * ‖z‖ ^ 2 - ξ ^ 2 := Real.sq_sqrt (by linarith)
    refine ⟨hD, ?_, ?_⟩
    · rw [← Real.sqrt_sq h2z_pos.le, Complex.norm_eq_sqrt_sq_add_sq]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, one_mul, zero_add]
      congr 1
      linarith
    · rw [← Real.sqrt_sq h2z_pos.le, Complex.norm_eq_sqrt_sq_add_sq]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
        Complex.mul_im, one_mul, zero_add, zero_sub]
      congr 1
      linarith
  have hneg_branch : ξ ^ 2 - 4 * ‖z‖ ^ 2 < 0 →
      ‖transferEig2DRPlus β a kPar ωSq‖ = 1 ∧
      ‖transferEig2DRMinus β a kPar ωSq‖ = 1 ∧
      ‖transferEig2DLPlus β a kPar ωSq‖ = 1 ∧
      ‖transferEig2DLMinus β a kPar ωSq‖ = 1 := by
    intro hlt
    obtain ⟨hD, hnp, hnm⟩ := hdisc_neg hlt
    rw [transferEig2DRPlus_def, transferEig2DRMinus_def, transferEig2DLPlus_def,
      transferEig2DLMinus_def, hD]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [norm_div, norm_mul, Complex.norm_ofNat, hnorm_star]
      exact (div_eq_one_iff_eq h2z_pos.ne').mpr hnp
    · rw [norm_div, norm_mul, Complex.norm_ofNat, hnorm_star]
      exact (div_eq_one_iff_eq h2z_pos.ne').mpr hnm
    · rw [norm_div, norm_mul, Complex.norm_ofNat]
      exact (div_eq_one_iff_eq h2z_pos.ne').mpr hnp
    · rw [norm_div, norm_mul, Complex.norm_ofNat]
      exact (div_eq_one_iff_eq h2z_pos.ne').mpr hnm
  have hplus_iff : ∀ w : ℂ, ‖w‖ = ‖z‖ →
      (‖((ξ : ℂ) + transferDisc2D β a kPar ωSq) / (2 * w)‖ < 1 ↔
        ξ < 0 ∧ 4 * ‖z‖ ^ 2 < ξ ^ 2) := by
    intro w hw
    constructor
    · intro hlt
      have hge : 0 ≤ ξ ^ 2 - 4 * ‖z‖ ^ 2 := by
        by_contra hcon
        obtain ⟨hD, hnp, _⟩ := hdisc_neg (lt_of_not_ge hcon)
        rw [hD, norm_div, norm_mul, Complex.norm_ofNat, hw, hnp, div_self h2z_pos.ne'] at hlt
        linarith
      set s := Real.sqrt (ξ ^ 2 - 4 * ‖z‖ ^ 2)
      have hD : transferDisc2D β a kPar ωSq = (s : ℂ) := by
        rw [transferDisc2D_def]
        dsimp only
        exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hge))
      rw [hD, norm_div, norm_mul, Complex.norm_ofNat, hw] at hlt
      have hreal : ‖(ξ : ℂ) + (s : ℂ)‖ = |ξ + s| := by
        rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
      rw [hreal, div_lt_one h2z_pos] at hlt
      have hsq : (ξ + s) ^ 2 < 4 * ‖z‖ ^ 2 := by
        have h1 : |ξ + s| ^ 2 < (2 * ‖z‖) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (ξ + s)]) hlt
        rw [sq_abs] at h1
        linarith
      have hssq : s ^ 2 = ξ ^ 2 - 4 * ‖z‖ ^ 2 := Real.sq_sqrt hge
      have hfac : 2 * s * (ξ + s) < 0 := by nlinarith
      have hspos : 0 < s := by
        by_contra hle0
        have hs0 : s = 0 := le_antisymm (le_of_not_gt hle0) (Real.sqrt_nonneg _)
        rw [hs0] at hfac
        linarith
      have hΔ : 4 * ‖z‖ ^ 2 < ξ ^ 2 := by nlinarith [sq_pos_of_pos hspos]
      have hξs : ξ + s < 0 := by nlinarith
      exact ⟨by linarith [Real.sqrt_nonneg (ξ ^ 2 - 4 * ‖z‖ ^ 2)], hΔ⟩
    · rintro ⟨hξneg, hΔ⟩
      set s := Real.sqrt (ξ ^ 2 - 4 * ‖z‖ ^ 2)
      have hD : transferDisc2D β a kPar ωSq = (s : ℂ) := by
        rw [transferDisc2D_def]
        dsimp only
        exact ite_eq_left_iff.mpr (fun h ↦ False.elim (by linarith))
      have hssq : s ^ 2 = ξ ^ 2 - 4 * ‖z‖ ^ 2 := Real.sq_sqrt (by linarith)
      have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have hs_lt : s < -ξ :=
        lt_of_sq_lt_sq_nonneg (by nlinarith [sq_pos_of_pos hzpos]) (by linarith)
      rw [hD, norm_div, norm_mul, Complex.norm_ofNat, hw]
      have hreal : ‖(ξ : ℂ) + (s : ℂ)‖ = |ξ + s| := by
        rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
      rw [hreal, div_lt_one h2z_pos]
      have hsq : (ξ + s) ^ 2 < (2 * ‖z‖) ^ 2 := by
        have hfac : (ξ + s) ^ 2 - 4 * ‖z‖ ^ 2 = 2 * s * (ξ + s) := by nlinarith
        have hneg2 : 2 * s * (ξ + s) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
        linarith
      exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq h2z_pos.le)
  have hminus_iff : ∀ w : ℂ, ‖w‖ = ‖z‖ →
      (‖((ξ : ℂ) - transferDisc2D β a kPar ωSq) / (2 * w)‖ < 1 ↔
        0 < ξ ∧ 4 * ‖z‖ ^ 2 < ξ ^ 2) := by
    intro w hw
    constructor
    · intro hlt
      have hge : 0 ≤ ξ ^ 2 - 4 * ‖z‖ ^ 2 := by
        by_contra hcon
        obtain ⟨hD, _, hnm⟩ := hdisc_neg (lt_of_not_ge hcon)
        rw [hD, norm_div, norm_mul, Complex.norm_ofNat, hw, hnm, div_self h2z_pos.ne'] at hlt
        linarith
      set s := Real.sqrt (ξ ^ 2 - 4 * ‖z‖ ^ 2)
      have hD : transferDisc2D β a kPar ωSq = (s : ℂ) := by
        rw [transferDisc2D_def]
        dsimp only
        exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hge))
      rw [hD, norm_div, norm_mul, Complex.norm_ofNat, hw] at hlt
      have hreal : ‖(ξ : ℂ) - (s : ℂ)‖ = |ξ - s| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hreal, div_lt_one h2z_pos] at hlt
      have hsq : (ξ - s) ^ 2 < 4 * ‖z‖ ^ 2 := by
        have h1 : |ξ - s| ^ 2 < (2 * ‖z‖) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (ξ - s)]) hlt
        rw [sq_abs] at h1
        linarith
      have hssq : s ^ 2 = ξ ^ 2 - 4 * ‖z‖ ^ 2 := Real.sq_sqrt hge
      have hfac : -2 * s * (ξ - s) < 0 := by nlinarith
      have hspos : 0 < s := by
        by_contra hle0
        have hs0 : s = 0 := le_antisymm (le_of_not_gt hle0) (Real.sqrt_nonneg _)
        rw [hs0] at hfac
        linarith
      have hΔ : 4 * ‖z‖ ^ 2 < ξ ^ 2 := by nlinarith [sq_pos_of_pos hspos]
      have hξs : 0 < ξ - s := by nlinarith
      exact ⟨by linarith [Real.sqrt_nonneg (ξ ^ 2 - 4 * ‖z‖ ^ 2)], hΔ⟩
    · rintro ⟨hξpos, hΔ⟩
      set s := Real.sqrt (ξ ^ 2 - 4 * ‖z‖ ^ 2)
      have hD : transferDisc2D β a kPar ωSq = (s : ℂ) := by
        rw [transferDisc2D_def]
        dsimp only
        exact ite_eq_left_iff.mpr (fun h ↦ False.elim (by linarith))
      have hssq : s ^ 2 = ξ ^ 2 - 4 * ‖z‖ ^ 2 := Real.sq_sqrt (by linarith)
      have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
      rw [hD, norm_div, norm_mul, Complex.norm_ofNat, hw]
      have hreal : ‖(ξ : ℂ) - (s : ℂ)‖ = |ξ - s| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hreal, div_lt_one h2z_pos]
      have hsq : (ξ - s) ^ 2 < (2 * ‖z‖) ^ 2 := by
        have hs_lt : s < ξ := lt_of_sq_lt_sq_nonneg (by nlinarith [sq_pos_of_pos hzpos]) hξpos.le
        have hfac : (ξ - s) ^ 2 - 4 * ‖z‖ ^ 2 = -2 * s * (ξ - s) := by nlinarith
        have hneg2 : -2 * s * (ξ - s) < 0 := by nlinarith
        linarith
      exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq h2z_pos.le)
  refine ⟨hneg_branch, ?_, ?_, ?_, ?_, ?_⟩
  · rw [transferEig2DRPlus_def]
    exact hplus_iff (star z) hnorm_star
  · rw [transferEig2DRMinus_def]
    exact hminus_iff (star z) hnorm_star
  · rw [transferEig2DLPlus_def]
    exact hplus_iff z rfl
  · rw [transferEig2DLMinus_def]
    exact hminus_iff z rfl
  · intro hle
    have hD : transferDisc2D β a kPar ωSq =
        (Real.sqrt (ξ ^ 2 - 4 * ‖z‖ ^ 2) : ℂ) := by
      rw [transferDisc2D_def]
      dsimp only
      exact ite_eq_left_iff.mpr (fun h ↦ False.elim (by linarith))
    rw [transferEig2DLPlus_def, transferEig2DRPlus_def, transferEig2DLMinus_def,
      transferEig2DRMinus_def, hD]
    change (((ξ : ℂ) + (Real.sqrt (ξ ^ 2 - 4 * ‖z‖ ^ 2) : ℂ)) / (2 * z) =
        (starRingEnd ℂ) (((ξ : ℂ) + (Real.sqrt (ξ ^ 2 - 4 * ‖z‖ ^ 2) : ℂ)) /
          (2 * (starRingEnd ℂ) z))) ∧
      (((ξ : ℂ) - (Real.sqrt (ξ ^ 2 - 4 * ‖z‖ ^ 2) : ℂ)) / (2 * z) =
        (starRingEnd ℂ) (((ξ : ℂ) - (Real.sqrt (ξ ^ 2 - 4 * ‖z‖ ^ 2) : ℂ)) /
          (2 * (starRingEnd ℂ) z)))
    simp only [map_div₀, map_add, map_sub, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_conj]
    exact ⟨trivial, trivial⟩

end Papers.arxiv_2312_08518
