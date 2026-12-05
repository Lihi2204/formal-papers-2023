module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengsheng Liu, Caishi Wang, Jijun Zhao,
   "Stationary Measures of Space-Inhomogeneous Three-State Quantum Walks on Line: Revisited",
   arXiv:2310.08898 (v1), https://arxiv.org/abs/2310.08898v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08898.Walk

import Mathlib.Analysis.Complex.Norm

/-!
# Reduced-Matrix Eigenvalue Formulas for Homogeneous Three-State Quantum Walks

Formalizes the $2 \times 2$ minors $B, C, D, E$ and reduced-matrix eigenvector constructions of
Section 2 of Liu, Wang, and Zhao (`arXiv:2310.08898v1`,
originally due to Kawai, Komatsu, and Konno 2017) under both the Kawai–Komatsu–Konno shift
convention and the shift convention `(2.3)` of `walkStep`.

## Main declarations

- `Papers.arxiv_2310_08898.minorB`, `minorC`, `minorD`, `minorE`: the four $2 \times 2$ minors
  of a $3 \times 3$ matrix $A$ (Section 2, lines 241–257).
- `Papers.arxiv_2310_08898.reducedA1_lem21`, `reducedA2_lem21`, `reducedA1_lem22`,
  `reducedA2_lem22` and their nonvanishing theorems for unitary matrices with nonzero entries.
- `Papers.arxiv_2310_08898.walkStepKKK`: the left-upper / right-lower shift convention of
  Kawai–Komatsu–Konno (2017) under which `\label{lem-2-1}` and `\label{lem-2-2}` hold verbatim.
- `Papers.arxiv_2310_08898.lemma_2_1`, `lemma_2_1_walkStep`: `\label{lem-2-1}` under both shift
  conventions.
- `Papers.arxiv_2310_08898.lemma_2_2`, `lemma_2_2_walkStep`: `\label{lem-2-2}` under both shift
  conventions.

## Source correspondence

- `\label{lem-2-1}`: `reducedA1_lem21`, `reducedA2_lem21`, `eigenvecLem21`, `lemma_2_1`,
  `eigenvecLem21Walk`, `lemma_2_1_walkStep`.
- `\label{lem-2-2}`: `reducedA1_lem22`, `reducedA2_lem22`, `eigenvecLem22`, `lemma_2_2`,
  `eigenvecLem22Walk`, `lemma_2_2_walkStep`.

## Formalization Notes

See `README.md#formalization-notes`: equation `(2.3)` swaps the $x - 1$ and $x + 1$ shifts
relative to Kawai–Komatsu–Konno (2017); `\label{lem-2-1}` and `\label{lem-2-2}` hold verbatim
under `walkStepKKK`, and hold under `walkStep` upon reversing the shift direction in the ansatz
(`lemma_2_1_walkStep`, `lemma_2_2_walkStep`).
-/

public section

namespace Papers.arxiv_2310_08898

open scoped BigOperators Matrix

/-- The $2 \times 2$ minor $B = a_{11} a_{22} - a_{12} a_{21}$ (Section 2, line 242). -/
def minorB (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0

theorem minorB_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    minorB A = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by rfl

/-- The $2 \times 2$ minor $C = a_{12} a_{23} - a_{13} a_{22}$ (Section 2, line 246). -/
def minorC (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  A 0 1 * A 1 2 - A 0 2 * A 1 1

theorem minorC_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    minorC A = A 0 1 * A 1 2 - A 0 2 * A 1 1 := by rfl

/-- The $2 \times 2$ minor $D = a_{21} a_{32} - a_{22} a_{31}$ (Section 2, line 249). -/
def minorD (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  A 1 0 * A 2 1 - A 1 1 * A 2 0

theorem minorD_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    minorD A = A 1 0 * A 2 1 - A 1 1 * A 2 0 := by rfl

/-- The $2 \times 2$ minor $E = a_{22} a_{33} - a_{23} a_{32}$ (Section 2, line 253). -/
def minorE (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  A 1 1 * A 2 2 - A 1 2 * A 2 1

theorem minorE_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    minorE A = A 1 1 * A 2 2 - A 1 2 * A 2 1 := by rfl

/-- Parameter $\tilde{a}_1 = a_{11} - a_{13} a_{21} / a_{23}$. -/
noncomputable def reducedA1_lem21 (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  A 0 0 - A 0 2 * A 1 0 / A 1 2

theorem reducedA1_lem21_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    reducedA1_lem21 A = A 0 0 - A 0 2 * A 1 0 / A 1 2 := by rfl

/-- Parameter $\tilde{a}_2 = a_{33} - a_{23} a_{31} / a_{21}$. -/
noncomputable def reducedA2_lem21 (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  A 2 2 - A 1 2 * A 2 0 / A 1 0

theorem reducedA2_lem21_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    reducedA2_lem21 A = A 2 2 - A 1 2 * A 2 0 / A 1 0 := by rfl

/-- Parameter $\tilde{a}_1 = a_{13} - a_{11} a_{23} / a_{21}$. -/
noncomputable def reducedA1_lem22 (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  A 0 2 - A 0 0 * A 1 2 / A 1 0

theorem reducedA1_lem22_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    reducedA1_lem22 A = A 0 2 - A 0 0 * A 1 2 / A 1 0 := by rfl

/-- Parameter $\tilde{a}_2 = a_{31} - a_{21} a_{33} / a_{23}$. -/
noncomputable def reducedA2_lem22 (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  A 2 0 - A 1 0 * A 2 2 / A 1 2

theorem reducedA2_lem22_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    reducedA2_lem22 A = A 2 0 - A 1 0 * A 2 2 / A 1 2 := by rfl

private theorem unitary_minor_02_ne_zero (A : Matrix.unitaryGroup (Fin 3) ℂ)
    (h_nz : ∀ i j, A.1 i j ≠ 0) :
    A.1 0 0 * A.1 1 2 - A.1 0 2 * A.1 1 0 ≠ 0 := by
  intro h0
  have hmul : A.1 * star A.1 = 1 := Unitary.coe_mul_star_self A
  have h00 : A.1 0 0 * star (A.1 0 0) + A.1 0 1 * star (A.1 0 1) +
      A.1 0 2 * star (A.1 0 2) = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congr_fun (congr_fun hmul 0) 0
  have h10 : A.1 1 0 * star (A.1 0 0) + A.1 1 1 * star (A.1 0 1) +
      A.1 1 2 * star (A.1 0 2) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congr_fun (congr_fun hmul 1) 0
  have h02 : A.1 0 0 * star (A.1 2 0) + A.1 0 1 * star (A.1 2 1) +
      A.1 0 2 * star (A.1 2 2) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congr_fun (congr_fun hmul 0) 2
  have h12 : A.1 1 0 * star (A.1 2 0) + A.1 1 1 * star (A.1 2 1) +
      A.1 1 2 * star (A.1 2 2) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congr_fun (congr_fun hmul 1) 2
  have hC0 : (A.1 0 1 * A.1 1 2 - A.1 0 2 * A.1 1 1) * star (A.1 2 1) = 0 := by
    linear_combination A.1 1 2 * h02 - A.1 0 2 * h12 - star (A.1 2 0) * h0
  have hC : A.1 0 1 * A.1 1 2 - A.1 0 2 * A.1 1 1 = 0 := by
    rcases mul_eq_zero.mp hC0 with h | h
    · exact h
    · exact absurd (star_eq_zero.mp h) (h_nz 2 1)
  have hcontra : A.1 1 2 * (1 : ℂ) = 0 := by
    linear_combination
      -(A.1 1 2 * h00 - A.1 0 2 * h10 - star (A.1 0 0) * h0 - star (A.1 0 1) * hC)
  rw [mul_one] at hcontra
  exact h_nz 1 2 hcontra

private theorem unitary_minor_20_ne_zero (A : Matrix.unitaryGroup (Fin 3) ℂ)
    (h_nz : ∀ i j, A.1 i j ≠ 0) :
    A.1 2 2 * A.1 1 0 - A.1 1 2 * A.1 2 0 ≠ 0 := by
  intro h0
  have hmul : A.1 * star A.1 = 1 := Unitary.coe_mul_star_self A
  have h22 : A.1 2 0 * star (A.1 2 0) + A.1 2 1 * star (A.1 2 1) +
      A.1 2 2 * star (A.1 2 2) = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congr_fun (congr_fun hmul 2) 2
  have h12 : A.1 1 0 * star (A.1 2 0) + A.1 1 1 * star (A.1 2 1) +
      A.1 1 2 * star (A.1 2 2) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congr_fun (congr_fun hmul 1) 2
  have h20 : A.1 2 0 * star (A.1 0 0) + A.1 2 1 * star (A.1 0 1) +
      A.1 2 2 * star (A.1 0 2) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congr_fun (congr_fun hmul 2) 0
  have h10 : A.1 1 0 * star (A.1 0 0) + A.1 1 1 * star (A.1 0 1) +
      A.1 1 2 * star (A.1 0 2) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congr_fun (congr_fun hmul 1) 0
  have hD0 : (A.1 1 0 * A.1 2 1 - A.1 1 1 * A.1 2 0) * star (A.1 0 1) = 0 := by
    linear_combination A.1 1 0 * h20 - A.1 2 0 * h10 - star (A.1 0 2) * h0
  have hD : A.1 1 0 * A.1 2 1 - A.1 1 1 * A.1 2 0 = 0 := by
    rcases mul_eq_zero.mp hD0 with h | h
    · exact h
    · exact absurd (star_eq_zero.mp h) (h_nz 0 1)
  have hcontra : A.1 1 0 * (1 : ℂ) = 0 := by
    linear_combination
      -(A.1 1 0 * h22 - A.1 2 0 * h12 - star (A.1 2 2) * h0 - star (A.1 2 1) * hD)
  rw [mul_one] at hcontra
  exact h_nz 1 0 hcontra

/-- Nonvanishing of $\tilde{a}_1$ in `\label{lem-2-1}` for a unitary matrix with nonzero
entries. -/
theorem reducedA1_lem21_ne_zero (A : Matrix.unitaryGroup (Fin 3) ℂ)
    (h_nz : ∀ i j, A.1 i j ≠ 0) : reducedA1_lem21 A.1 ≠ 0 := by
  rw [reducedA1_lem21, sub_ne_zero]
  intro h
  have h12 : A.1 1 2 ≠ 0 := h_nz 1 2
  apply unitary_minor_02_ne_zero A h_nz
  rw [sub_eq_zero]
  calc A.1 0 0 * A.1 1 2 = (A.1 0 2 * A.1 1 0 / A.1 1 2) * A.1 1 2 := by rw [h]
    _ = A.1 0 2 * A.1 1 0 := div_mul_cancel₀ _ h12

/-- Nonvanishing of $\tilde{a}_2$ in `\label{lem-2-1}` for a unitary matrix with nonzero
entries. -/
theorem reducedA2_lem21_ne_zero (A : Matrix.unitaryGroup (Fin 3) ℂ)
    (h_nz : ∀ i j, A.1 i j ≠ 0) : reducedA2_lem21 A.1 ≠ 0 := by
  rw [reducedA2_lem21, sub_ne_zero]
  intro h
  have h10 : A.1 1 0 ≠ 0 := h_nz 1 0
  apply unitary_minor_20_ne_zero A h_nz
  rw [sub_eq_zero]
  calc A.1 2 2 * A.1 1 0 = (A.1 1 2 * A.1 2 0 / A.1 1 0) * A.1 1 0 := by rw [h]
    _ = A.1 1 2 * A.1 2 0 := div_mul_cancel₀ _ h10

/-- Nonvanishing of $\tilde{a}_1$ in `\label{lem-2-2}` for a unitary matrix with nonzero
entries. -/
theorem reducedA1_lem22_ne_zero (A : Matrix.unitaryGroup (Fin 3) ℂ)
    (h_nz : ∀ i j, A.1 i j ≠ 0) : reducedA1_lem22 A.1 ≠ 0 := by
  rw [reducedA1_lem22, sub_ne_zero]
  intro h
  have h10 : A.1 1 0 ≠ 0 := h_nz 1 0
  apply unitary_minor_02_ne_zero A h_nz
  rw [sub_eq_zero]
  calc A.1 0 0 * A.1 1 2 = (A.1 0 0 * A.1 1 2 / A.1 1 0) * A.1 1 0 :=
        (div_mul_cancel₀ _ h10).symm
    _ = A.1 0 2 * A.1 1 0 := by rw [h]

/-- Nonvanishing of $\tilde{a}_2$ in `\label{lem-2-2}` for a unitary matrix with nonzero
entries. -/
theorem reducedA2_lem22_ne_zero (A : Matrix.unitaryGroup (Fin 3) ℂ)
    (h_nz : ∀ i j, A.1 i j ≠ 0) : reducedA2_lem22 A.1 ≠ 0 := by
  rw [reducedA2_lem22, sub_ne_zero]
  intro h
  have h12 : A.1 1 2 ≠ 0 := h_nz 1 2
  apply unitary_minor_20_ne_zero A h_nz
  rw [sub_eq_zero]
  calc A.1 2 2 * A.1 1 0 = A.1 1 0 * A.1 2 2 := mul_comm _ _
    _ = (A.1 1 0 * A.1 2 2 / A.1 1 2) * A.1 1 2 := (div_mul_cancel₀ _ h12).symm
    _ = A.1 1 2 * A.1 2 0 := by rw [h, mul_comm]

/-- The Kawai–Komatsu–Konno (2017) shift operator on $\mathscr{F}(\mathbb{Z}, \mathbb{C}^3)$,
where upper row entries shift left ($x + 1 \mapsto x$) and lower row entries shift right
($x - 1 \mapsto x$). -/
noncomputable def walkStepKKK (C : CoinFamily) : ConfigSpace →ₗ[ℂ] ConfigSpace where
  toFun Ψ x :=
    applyMat (upperPart (C (x + 1)).1) (Ψ (x + 1)) +
      applyMat (middlePart (C x).1) (Ψ x) +
      applyMat (lowerPart (C (x - 1)).1) (Ψ (x - 1))
  map_add' := fun Ψ₁ Ψ₂ ↦ by
    ext x i
    simp only [Pi.add_apply, applyMat_add_vec, PiLp.add_apply]
    ring
  map_smul' := fun c Ψ ↦ by
    ext x
    simp only [Pi.smul_apply, applyMat_smul, ← smul_add, RingHom.id_apply]

/-- Evaluation of `walkStepKKK C Ψ` at site `x`. -/
theorem walkStepKKK_apply (C : CoinFamily) (Ψ : ConfigSpace) (x : ℤ) :
    walkStepKKK C Ψ x =
      applyMat (upperPart (C (x + 1)).1) (Ψ (x + 1)) +
        applyMat (middlePart (C x).1) (Ψ x) +
        applyMat (lowerPart (C (x - 1)).1) (Ψ (x - 1)) := by rfl

/-- Coordinatewise representation of `walkStepKKK C Ψ x`. -/
theorem walkStepKKK_apply_coords (C : CoinFamily) (Ψ : ConfigSpace) (x : ℤ) :
    walkStepKKK C Ψ x =
      mkState (applyMat (C (x + 1)).1 (Ψ (x + 1)) 0)
        (applyMat (C x).1 (Ψ x) 1)
        (applyMat (C (x - 1)).1 (Ψ (x - 1)) 2) := by
  rw [walkStepKKK_apply, applyMat_upper_apply, applyMat_middle_apply, applyMat_lower_apply]
  ext i
  fin_cases i <;> simp

/-- Eigenvector ansatz of `\label{lem-2-1}` (Section 2, lines 265–269). -/
noncomputable def eigenvecLem21 (A : Matrix (Fin 3) (Fin 3) ℂ) (lam₀ φ₁ φ₃ : ℂ) : ConfigSpace :=
  fun x ↦
    let r₁ := (reducedA1_lem21 A)⁻¹ * lam₀
    let r₂ := reducedA2_lem21 A * lam₀⁻¹
    mkState
      (r₁ ^ x * φ₁)
      (-(A 0 2 / (A 0 1 * A 1 2)) * (A 1 0 * r₁ ^ x * φ₁ + A 1 2 * r₂ ^ x * φ₃))
      (r₂ ^ x * φ₃)

@[simp]
theorem eigenvecLem21_apply (A : Matrix (Fin 3) (Fin 3) ℂ) (lam₀ φ₁ φ₃ : ℂ) (x : ℤ) :
    eigenvecLem21 A lam₀ φ₁ φ₃ x =
      mkState
        (((reducedA1_lem21 A)⁻¹ * lam₀) ^ x * φ₁)
        (-(A 0 2 / (A 0 1 * A 1 2)) *
          (A 1 0 * ((reducedA1_lem21 A)⁻¹ * lam₀) ^ x * φ₁ +
            A 1 2 * (reducedA2_lem21 A * lam₀⁻¹) ^ x * φ₃))
        ((reducedA2_lem21 A * lam₀⁻¹) ^ x * φ₃) := by rfl

/-- Reduced-matrix eigenvector formula (`\label{lem-2-1}`, Kawai–Komatsu–Konno 2017): if $A$ is a
$3 \times 3$ unitary matrix with nonzero entries and $\lambda = -C / a_{13} = -D / a_{31}$
satisfies $|\lambda| = 1$, then `eigenvecLem21 A λ φ₁ φ₃` is an eigenvector of `walkStepKKK`
with eigenvalue $\lambda$. -/
theorem lemma_2_1 (A : Matrix.unitaryGroup (Fin 3) ℂ) (h_nz : ∀ i j, A.1 i j ≠ 0)
    (lam₀ φ₁ φ₃ : ℂ) (hlamC : lam₀ = -minorC A.1 / A.1 0 2)
    (hlamD : lam₀ = -minorD A.1 / A.1 2 0) (hlam_norm : ‖lam₀‖ = 1) :
    walkStepKKK (fun _ : ℤ ↦ A) (eigenvecLem21 A.1 lam₀ φ₁ φ₃) =
      lam₀ • eigenvecLem21 A.1 lam₀ φ₁ φ₃ := by
  have hã1 : reducedA1_lem21 A.1 ≠ 0 := reducedA1_lem21_ne_zero A h_nz
  have hã2 : reducedA2_lem21 A.1 ≠ 0 := reducedA2_lem21_ne_zero A h_nz
  have hm02 : A.1 0 0 * A.1 1 2 - A.1 0 2 * A.1 1 0 ≠ 0 := unitary_minor_02_ne_zero A h_nz
  rcases A with ⟨M, hM⟩
  dsimp only at h_nz hlamC hlamD hã1 hã2 hm02 ⊢
  have hlam0 : lam₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlam_norm
    norm_num at hlam_norm
  have h01 : M 0 1 ≠ 0 := h_nz 0 1
  have h02 : M 0 2 ≠ 0 := h_nz 0 2
  have h10 : M 1 0 ≠ 0 := h_nz 1 0
  have h12 : M 1 2 ≠ 0 := h_nz 1 2
  have h20 : M 2 0 ≠ 0 := h_nz 2 0
  have hC : lam₀ * M 0 2 = -(M 0 1 * M 1 2 - M 0 2 * M 1 1) := by
    rw [hlamC, minorC_def]
    field_simp [h02]
  have hD : lam₀ * M 2 0 = -(M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
    rw [hlamD, minorD_def]
    field_simp [h20]
  have hCD : M 2 0 * M 0 1 * M 1 2 = M 0 2 * M 1 0 * M 2 1 := by
    linear_combination -(M 0 2 * hD - M 2 0 * hC)
  have hrow0_c1 : M 0 0 + M 0 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 0) = reducedA1_lem21 M := by
    rw [reducedA1_lem21_def]
    field_simp [h01, h12]
    ring
  have hrow0_c2 : M 0 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 2) + M 0 2 = 0 := by
    field_simp [h01, h12]
    ring
  have hrow2_c1 : M 2 0 + M 2 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 0) = 0 := by
    field_simp [h01, h12]
    linear_combination hCD
  have hrow2_c2 : M 2 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 2) + M 2 2 = reducedA2_lem21 M := by
    rw [reducedA2_lem21_def]
    field_simp [h01, h10, h12]
    linear_combination hCD
  set r₁ : ℂ := (reducedA1_lem21 M)⁻¹ * lam₀
  set r₂ : ℂ := reducedA2_lem21 M * lam₀⁻¹
  have hr₁0 : r₁ ≠ 0 := mul_ne_zero (inv_ne_zero hã1) hlam0
  have hr₂0 : r₂ ≠ 0 := mul_ne_zero hã2 (inv_ne_zero hlam0)
  funext x
  rw [walkStepKKK_apply_coords, Pi.smul_apply]
  have hp1_add : r₁ ^ (x + 1) = r₁ ^ x * r₁ := zpow_add_one₀ hr₁0 x
  have hp2_add : r₂ ^ (x + 1) = r₂ ^ x * r₂ := zpow_add_one₀ hr₂0 x
  have hp1_sub : r₁ ^ (x - 1) = r₁ ^ x * r₁⁻¹ := zpow_sub_one₀ hr₁0 x
  have hp2_sub : r₂ ^ (x - 1) = r₂ ^ x * r₂⁻¹ := zpow_sub_one₀ hr₂0 x
  simp only [eigenvecLem21_apply, smul_mkState, applyMat_apply, Fin.sum_univ_three,
    mkState_apply_zero, mkState_apply_one, mkState_apply_two]
  change mkState _ _ _ = mkState _ _ _
  rw [mkState_eq_iff]
  change (M 0 0 * (r₁ ^ (x + 1) * φ₁) +
      M 0 1 * (-(M 0 2 / (M 0 1 * M 1 2)) *
        (M 1 0 * r₁ ^ (x + 1) * φ₁ + M 1 2 * r₂ ^ (x + 1) * φ₃)) +
      M 0 2 * (r₂ ^ (x + 1) * φ₃) = lam₀ * (r₁ ^ x * φ₁)) ∧
    (M 1 0 * (r₁ ^ x * φ₁) +
      M 1 1 * (-(M 0 2 / (M 0 1 * M 1 2)) *
        (M 1 0 * r₁ ^ x * φ₁ + M 1 2 * r₂ ^ x * φ₃)) +
      M 1 2 * (r₂ ^ x * φ₃) =
      lam₀ * (-(M 0 2 / (M 0 1 * M 1 2)) *
        (M 1 0 * r₁ ^ x * φ₁ + M 1 2 * r₂ ^ x * φ₃))) ∧
    (M 2 0 * (r₁ ^ (x - 1) * φ₁) +
      M 2 1 * (-(M 0 2 / (M 0 1 * M 1 2)) *
        (M 1 0 * r₁ ^ (x - 1) * φ₁ + M 1 2 * r₂ ^ (x - 1) * φ₃)) +
      M 2 2 * (r₂ ^ (x - 1) * φ₃) = lam₀ * (r₂ ^ x * φ₃))
  rw [hp1_add, hp2_add, hp1_sub, hp2_sub]
  set p₁ : ℂ := r₁ ^ x
  set p₂ : ℂ := r₂ ^ x
  refine ⟨?_, ?_, ?_⟩
  · calc M 0 0 * (p₁ * r₁ * φ₁) +
          M 0 1 * (-(M 0 2 / (M 0 1 * M 1 2)) *
            (M 1 0 * (p₁ * r₁) * φ₁ + M 1 2 * (p₂ * r₂) * φ₃)) +
          M 0 2 * (p₂ * r₂ * φ₃)
      _ = (M 0 0 + M 0 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 0)) * (p₁ * r₁ * φ₁) +
          (M 0 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 2) + M 0 2) * (p₂ * r₂ * φ₃) := by ring
      _ = reducedA1_lem21 M * (p₁ * ((reducedA1_lem21 M)⁻¹ * lam₀) * φ₁) + 0 := by
          rw [hrow0_c1, hrow0_c2, zero_mul]
      _ = (reducedA1_lem21 M * (reducedA1_lem21 M)⁻¹) * (lam₀ * (p₁ * φ₁)) := by ring
      _ = lam₀ * (p₁ * φ₁) := by rw [mul_inv_cancel₀ hã1, one_mul]
  · field_simp [h01, h02, h12]
    linear_combination (M 1 0 * p₁ * φ₁ + M 1 2 * p₂ * φ₃) * hC
  · have hr2_inv : reducedA2_lem21 M * r₂⁻¹ = lam₀ := by
      have h_mul : r₂ * lam₀ = reducedA2_lem21 M := by
        dsimp [r₂]
        rw [mul_assoc, inv_mul_cancel₀ hlam0, mul_one]
      rw [← h_mul, mul_right_comm, mul_inv_cancel₀ hr₂0, one_mul]
    calc M 2 0 * (p₁ * r₁⁻¹ * φ₁) +
          M 2 1 * (-(M 0 2 / (M 0 1 * M 1 2)) *
            (M 1 0 * (p₁ * r₁⁻¹) * φ₁ + M 1 2 * (p₂ * r₂⁻¹) * φ₃)) +
          M 2 2 * (p₂ * r₂⁻¹ * φ₃)
      _ = (M 2 0 + M 2 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 0)) * (p₁ * r₁⁻¹ * φ₁) +
          (M 2 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 2) + M 2 2) * (p₂ * r₂⁻¹ * φ₃) := by ring
      _ = 0 + (reducedA2_lem21 M * r₂⁻¹) * (p₂ * φ₃) := by
          rw [hrow2_c1, zero_mul, hrow2_c2]
          ring
      _ = lam₀ * (p₂ * φ₃) := by rw [zero_add, hr2_inv]

/-- Eigenvector ansatz of `\label{lem-2-1}` adapted to the shift convention `walkStep` of `(2.3)`
(with reciprocal geometric parameters $\tilde{a}_1 \lambda^{-1}$ and $\tilde{a}_2^{-1} \lambda$). -/
noncomputable def eigenvecLem21Walk (A : Matrix (Fin 3) (Fin 3) ℂ) (lam₀ φ₁ φ₃ : ℂ) :
    ConfigSpace :=
  fun x ↦
    let r₁ := reducedA1_lem21 A * lam₀⁻¹
    let r₂ := (reducedA2_lem21 A)⁻¹ * lam₀
    mkState
      (r₁ ^ x * φ₁)
      (-(A 0 2 / (A 0 1 * A 1 2)) * (A 1 0 * r₁ ^ x * φ₁ + A 1 2 * r₂ ^ x * φ₃))
      (r₂ ^ x * φ₃)

@[simp]
theorem eigenvecLem21Walk_apply (A : Matrix (Fin 3) (Fin 3) ℂ) (lam₀ φ₁ φ₃ : ℂ) (x : ℤ) :
    eigenvecLem21Walk A lam₀ φ₁ φ₃ x =
      mkState
        ((reducedA1_lem21 A * lam₀⁻¹) ^ x * φ₁)
        (-(A 0 2 / (A 0 1 * A 1 2)) *
          (A 1 0 * (reducedA1_lem21 A * lam₀⁻¹) ^ x * φ₁ +
            A 1 2 * ((reducedA2_lem21 A)⁻¹ * lam₀) ^ x * φ₃))
        (((reducedA2_lem21 A)⁻¹ * lam₀) ^ x * φ₃) := by rfl

/-- Analogue of `lemma_2_1` under the shift convention `walkStep` of `(2.3)`. -/
theorem lemma_2_1_walkStep (A : Matrix.unitaryGroup (Fin 3) ℂ) (h_nz : ∀ i j, A.1 i j ≠ 0)
    (lam₀ φ₁ φ₃ : ℂ) (hlamC : lam₀ = -minorC A.1 / A.1 0 2)
    (hlamD : lam₀ = -minorD A.1 / A.1 2 0) (hlam_norm : ‖lam₀‖ = 1) :
    walkStep (fun _ : ℤ ↦ A) (eigenvecLem21Walk A.1 lam₀ φ₁ φ₃) =
      lam₀ • eigenvecLem21Walk A.1 lam₀ φ₁ φ₃ := by
  have hã1 : reducedA1_lem21 A.1 ≠ 0 := reducedA1_lem21_ne_zero A h_nz
  have hã2 : reducedA2_lem21 A.1 ≠ 0 := reducedA2_lem21_ne_zero A h_nz
  rcases A with ⟨M, hM⟩
  dsimp only at h_nz hlamC hlamD hã1 hã2 ⊢
  have hlam0 : lam₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlam_norm
    norm_num at hlam_norm
  have h01 : M 0 1 ≠ 0 := h_nz 0 1
  have h02 : M 0 2 ≠ 0 := h_nz 0 2
  have h10 : M 1 0 ≠ 0 := h_nz 1 0
  have h12 : M 1 2 ≠ 0 := h_nz 1 2
  have h20 : M 2 0 ≠ 0 := h_nz 2 0
  have hC : lam₀ * M 0 2 = -(M 0 1 * M 1 2 - M 0 2 * M 1 1) := by
    rw [hlamC, minorC_def]
    field_simp [h02]
  have hD : lam₀ * M 2 0 = -(M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
    rw [hlamD, minorD_def]
    field_simp [h20]
  have hCD : M 2 0 * M 0 1 * M 1 2 = M 0 2 * M 1 0 * M 2 1 := by
    linear_combination -(M 0 2 * hD - M 2 0 * hC)
  have hrow0_c1 : M 0 0 + M 0 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 0) = reducedA1_lem21 M := by
    rw [reducedA1_lem21_def]
    field_simp [h01, h12]
    ring
  have hrow0_c2 : M 0 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 2) + M 0 2 = 0 := by
    field_simp [h01, h12]
    ring
  have hrow2_c1 : M 2 0 + M 2 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 0) = 0 := by
    field_simp [h01, h12]
    linear_combination hCD
  have hrow2_c2 : M 2 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 2) + M 2 2 = reducedA2_lem21 M := by
    rw [reducedA2_lem21_def]
    field_simp [h01, h10, h12]
    linear_combination hCD
  set r₁ : ℂ := reducedA1_lem21 M * lam₀⁻¹
  set r₂ : ℂ := (reducedA2_lem21 M)⁻¹ * lam₀
  have hr₁0 : r₁ ≠ 0 := mul_ne_zero hã1 (inv_ne_zero hlam0)
  have hr₂0 : r₂ ≠ 0 := mul_ne_zero (inv_ne_zero hã2) hlam0
  funext x
  rw [walkStep_apply_coords, Pi.smul_apply]
  have hp1_sub : r₁ ^ (x - 1) = r₁ ^ x * r₁⁻¹ := zpow_sub_one₀ hr₁0 x
  have hp2_sub : r₂ ^ (x - 1) = r₂ ^ x * r₂⁻¹ := zpow_sub_one₀ hr₂0 x
  have hp1_add : r₁ ^ (x + 1) = r₁ ^ x * r₁ := zpow_add_one₀ hr₁0 x
  have hp2_add : r₂ ^ (x + 1) = r₂ ^ x * r₂ := zpow_add_one₀ hr₂0 x
  simp only [eigenvecLem21Walk_apply, smul_mkState, applyMat_apply, Fin.sum_univ_three,
    mkState_apply_zero, mkState_apply_one, mkState_apply_two]
  change mkState _ _ _ = mkState _ _ _
  rw [mkState_eq_iff]
  change (M 0 0 * (r₁ ^ (x - 1) * φ₁) +
      M 0 1 * (-(M 0 2 / (M 0 1 * M 1 2)) *
        (M 1 0 * r₁ ^ (x - 1) * φ₁ + M 1 2 * r₂ ^ (x - 1) * φ₃)) +
      M 0 2 * (r₂ ^ (x - 1) * φ₃) = lam₀ * (r₁ ^ x * φ₁)) ∧
    (M 1 0 * (r₁ ^ x * φ₁) +
      M 1 1 * (-(M 0 2 / (M 0 1 * M 1 2)) *
        (M 1 0 * r₁ ^ x * φ₁ + M 1 2 * r₂ ^ x * φ₃)) +
      M 1 2 * (r₂ ^ x * φ₃) =
      lam₀ * (-(M 0 2 / (M 0 1 * M 1 2)) *
        (M 1 0 * r₁ ^ x * φ₁ + M 1 2 * r₂ ^ x * φ₃))) ∧
    (M 2 0 * (r₁ ^ (x + 1) * φ₁) +
      M 2 1 * (-(M 0 2 / (M 0 1 * M 1 2)) *
        (M 1 0 * r₁ ^ (x + 1) * φ₁ + M 1 2 * r₂ ^ (x + 1) * φ₃)) +
      M 2 2 * (r₂ ^ (x + 1) * φ₃) = lam₀ * (r₂ ^ x * φ₃))
  rw [hp1_sub, hp2_sub, hp1_add, hp2_add]
  set p₁ : ℂ := r₁ ^ x
  set p₂ : ℂ := r₂ ^ x
  refine ⟨?_, ?_, ?_⟩
  · have hr1_inv : reducedA1_lem21 M * r₁⁻¹ = lam₀ := by
      have h_mul : r₁ * lam₀ = reducedA1_lem21 M := by
        dsimp [r₁]
        rw [mul_assoc, inv_mul_cancel₀ hlam0, mul_one]
      rw [← h_mul, mul_right_comm, mul_inv_cancel₀ hr₁0, one_mul]
    calc M 0 0 * (p₁ * r₁⁻¹ * φ₁) +
          M 0 1 * (-(M 0 2 / (M 0 1 * M 1 2)) *
            (M 1 0 * (p₁ * r₁⁻¹) * φ₁ + M 1 2 * (p₂ * r₂⁻¹) * φ₃)) +
          M 0 2 * (p₂ * r₂⁻¹ * φ₃)
      _ = (M 0 0 + M 0 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 0)) * (p₁ * r₁⁻¹ * φ₁) +
          (M 0 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 2) + M 0 2) * (p₂ * r₂⁻¹ * φ₃) := by ring
      _ = (reducedA1_lem21 M * r₁⁻¹) * (p₁ * φ₁) + 0 := by
          rw [hrow0_c1, hrow0_c2, zero_mul]
          ring
      _ = lam₀ * (p₁ * φ₁) := by rw [add_zero, hr1_inv]
  · field_simp [h01, h02, h12]
    linear_combination (M 1 0 * p₁ * φ₁ + M 1 2 * p₂ * φ₃) * hC
  · calc M 2 0 * (p₁ * r₁ * φ₁) +
          M 2 1 * (-(M 0 2 / (M 0 1 * M 1 2)) *
            (M 1 0 * (p₁ * r₁) * φ₁ + M 1 2 * (p₂ * r₂) * φ₃)) +
          M 2 2 * (p₂ * r₂ * φ₃)
      _ = (M 2 0 + M 2 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 0)) * (p₁ * r₁ * φ₁) +
          (M 2 1 * (-(M 0 2 / (M 0 1 * M 1 2)) * M 1 2) + M 2 2) * (p₂ * r₂ * φ₃) := by ring
      _ = 0 + reducedA2_lem21 M * (p₂ * ((reducedA2_lem21 M)⁻¹ * lam₀) * φ₃) := by
          rw [hrow2_c1, zero_mul, hrow2_c2]
      _ = (reducedA2_lem21 M * (reducedA2_lem21 M)⁻¹) * (lam₀ * (p₂ * φ₃)) := by ring
      _ = lam₀ * (p₂ * φ₃) := by rw [mul_inv_cancel₀ hã2, one_mul]

/-- Eigenvector ansatz of `\label{lem-2-2}` (Section 2, lines 283–287). -/
noncomputable def eigenvecLem22 (A : Matrix (Fin 3) (Fin 3) ℂ) (lam₀ : ℂ) (φ : ℤ → ℂ) :
    ConfigSpace :=
  fun x ↦
    let q := (reducedA1_lem22 A)⁻¹ * lam₀
    mkState
      (φ x)
      (-(A 0 0 / (A 0 1 * A 1 0)) * (A 1 0 * φ x + A 1 2 * q * φ (x - 1)))
      (q * φ (x - 1))

@[simp]
theorem eigenvecLem22_apply (A : Matrix (Fin 3) (Fin 3) ℂ) (lam₀ : ℂ) (φ : ℤ → ℂ) (x : ℤ) :
    eigenvecLem22 A lam₀ φ x =
      mkState
        (φ x)
        (-(A 0 0 / (A 0 1 * A 1 0)) *
          (A 1 0 * φ x + A 1 2 * ((reducedA1_lem22 A)⁻¹ * lam₀) * φ (x - 1)))
        (((reducedA1_lem22 A)⁻¹ * lam₀) * φ (x - 1)) := by rfl

/-- Reduced-matrix eigenvector formula (`\label{lem-2-2}`, Kawai–Komatsu–Konno 2017): if $A$ is a
$3 \times 3$ unitary matrix with nonzero entries and $\lambda = B / a_{11} = E / a_{33}$ satisfies
$\lambda^2 = \tilde{a}_1 \tilde{a}_2$, then for any $\varphi \colon \mathbb{Z} \to \mathbb{C}$,
`eigenvecLem22 A λ φ` is an eigenvector of `walkStepKKK` with eigenvalue $\lambda$. -/
theorem lemma_2_2 (A : Matrix.unitaryGroup (Fin 3) ℂ) (h_nz : ∀ i j, A.1 i j ≠ 0)
    (lam₀ : ℂ) (φ : ℤ → ℂ) (hlamB : lam₀ = minorB A.1 / A.1 0 0)
    (hlamE : lam₀ = minorE A.1 / A.1 2 2)
    (hlam_sq : lam₀ ^ 2 = reducedA1_lem22 A.1 * reducedA2_lem22 A.1) :
    walkStepKKK (fun _ : ℤ ↦ A) (eigenvecLem22 A.1 lam₀ φ) =
      lam₀ • eigenvecLem22 A.1 lam₀ φ := by
  have hm02 : A.1 0 0 * A.1 1 2 - A.1 0 2 * A.1 1 0 ≠ 0 := unitary_minor_02_ne_zero A h_nz
  rcases A with ⟨M, hM⟩
  dsimp only at h_nz hlamB hlamE hlam_sq hm02 ⊢
  have h00 : M 0 0 ≠ 0 := h_nz 0 0
  have h01 : M 0 1 ≠ 0 := h_nz 0 1
  have h10 : M 1 0 ≠ 0 := h_nz 1 0
  have h12 : M 1 2 ≠ 0 := h_nz 1 2
  have h22 : M 2 2 ≠ 0 := h_nz 2 2
  have hB : lam₀ * M 0 0 = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    rw [hlamB, minorB_def]
    field_simp
  have hE : lam₀ * M 2 2 = M 1 1 * M 2 2 - M 1 2 * M 2 1 := by
    rw [hlamE, minorE_def]
    field_simp
  have hBE : M 0 0 * M 1 2 * M 2 1 = M 0 1 * M 1 0 * M 2 2 := by
    linear_combination M 0 0 * hE - M 2 2 * hB
  have hsub : M 0 2 * M 1 0 - M 0 0 * M 1 2 ≠ 0 := by
    intro h0
    exact hm02 (by linear_combination -h0)
  have hq : (reducedA1_lem22 M)⁻¹ * lam₀ = lam₀ * M 1 0 / (M 0 2 * M 1 0 - M 0 0 * M 1 2) := by
    have h1 : reducedA1_lem22 M = (M 0 2 * M 1 0 - M 0 0 * M 1 2) / M 1 0 := by
      rw [reducedA1_lem22_def]
      field_simp
    rw [h1, inv_div]
    ring
  have hsq_poly :
      (M 0 2 * M 1 0 - M 0 0 * M 1 2) * (M 2 0 * M 1 2 - M 1 0 * M 2 2) =
        lam₀ ^ 2 * M 1 0 * M 1 2 := by
    have h1 := hlam_sq
    rw [reducedA1_lem22_def, reducedA2_lem22_def] at h1
    field_simp at h1
    linear_combination -h1
  generalize hd : M 0 2 * M 1 0 - M 0 0 * M 1 2 = d at hsub hq hsq_poly
  funext x
  rw [walkStepKKK_apply_coords, Pi.smul_apply]
  simp only [eigenvecLem22_apply, smul_mkState, applyMat_apply, Fin.sum_univ_three,
    mkState_apply_zero, mkState_apply_one, mkState_apply_two, add_sub_cancel_right]
  rw [mkState_eq_iff]
  generalize φ (x + 1) = φp1, φ x = φ0, φ (x - 1) = φm1, φ (x - 1 - 1) = φm2
  refine ⟨?_, ?_, ?_⟩
  · rw [hq]
    field_simp
    linear_combination lam₀ * φ0 * hd
  · rw [hq]
    field_simp
    linear_combination (d * φ0 + M 1 2 * lam₀ * φm1) * hB
  · rw [hq]
    field_simp
    apply mul_left_cancel₀ h12
    linear_combination
      M 0 1 * φm1 * hsq_poly - (d * φm1 + M 1 2 * lam₀ * φm2) * hBE

/-- Eigenvector ansatz of `\label{lem-2-2}` adapted to the shift convention `walkStep` of `(2.3)`
(with $\varphi(x - 1)$ in row `0` and $\varphi(x)$ in row `2`). -/
noncomputable def eigenvecLem22Walk (A : Matrix (Fin 3) (Fin 3) ℂ) (lam₀ : ℂ) (φ : ℤ → ℂ) :
    ConfigSpace :=
  fun x ↦
    let q := (reducedA2_lem22 A)⁻¹ * lam₀
    mkState
      (q * φ (x - 1))
      (-(A 2 2 / (A 2 1 * A 1 2)) * (A 1 0 * q * φ (x - 1) + A 1 2 * φ x))
      (φ x)

@[simp]
theorem eigenvecLem22Walk_apply (A : Matrix (Fin 3) (Fin 3) ℂ) (lam₀ : ℂ) (φ : ℤ → ℂ) (x : ℤ) :
    eigenvecLem22Walk A lam₀ φ x =
      mkState
        (((reducedA2_lem22 A)⁻¹ * lam₀) * φ (x - 1))
        (-(A 2 2 / (A 2 1 * A 1 2)) *
          (A 1 0 * ((reducedA2_lem22 A)⁻¹ * lam₀) * φ (x - 1) + A 1 2 * φ x))
        (φ x) := by rfl

/-- Analogue of `lemma_2_2` under the shift convention `walkStep` of `(2.3)`, together with
stationarity and nontriviality when $|\lambda| = 1$ and $\varphi \ne 0$. -/
theorem lemma_2_2_walkStep (A : Matrix.unitaryGroup (Fin 3) ℂ) (h_nz : ∀ i j, A.1 i j ≠ 0)
    (lam₀ : ℂ) {φ : ℤ → ℂ} (hφ : φ ≠ 0) (hlamB : lam₀ = minorB A.1 / A.1 0 0)
    (hlamE : lam₀ = minorE A.1 / A.1 2 2) (hlam_norm : ‖lam₀‖ = 1)
    (hlam_sq : lam₀ ^ 2 = reducedA1_lem22 A.1 * reducedA2_lem22 A.1) :
    walkStep (fun _ : ℤ ↦ A) (eigenvecLem22Walk A.1 lam₀ φ) =
      lam₀ • eigenvecLem22Walk A.1 lam₀ φ ∧
    positionDensity (eigenvecLem22Walk A.1 lam₀ φ) ∈ StationaryDensities (fun _ : ℤ ↦ A) ∧
    ∃ x : ℤ, 0 < positionDensity (eigenvecLem22Walk A.1 lam₀ φ) x := by
  have hm20 : A.1 2 2 * A.1 1 0 - A.1 1 2 * A.1 2 0 ≠ 0 := unitary_minor_20_ne_zero A h_nz
  rcases A with ⟨M, hM⟩
  dsimp only at h_nz hlamB hlamE hlam_sq hm20 ⊢
  have h00 : M 0 0 ≠ 0 := h_nz 0 0
  have h10 : M 1 0 ≠ 0 := h_nz 1 0
  have h12 : M 1 2 ≠ 0 := h_nz 1 2
  have h21 : M 2 1 ≠ 0 := h_nz 2 1
  have h22 : M 2 2 ≠ 0 := h_nz 2 2
  have hB : lam₀ * M 0 0 = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    rw [hlamB, minorB_def]
    field_simp
  have hE : lam₀ * M 2 2 = M 1 1 * M 2 2 - M 1 2 * M 2 1 := by
    rw [hlamE, minorE_def]
    field_simp
  have hBE : M 0 0 * M 1 2 * M 2 1 = M 0 1 * M 1 0 * M 2 2 := by
    linear_combination M 0 0 * hE - M 2 2 * hB
  have hsub : M 2 0 * M 1 2 - M 1 0 * M 2 2 ≠ 0 := by
    intro h0
    exact hm20 (by linear_combination -h0)
  have hq : (reducedA2_lem22 M)⁻¹ * lam₀ = lam₀ * M 1 2 / (M 2 0 * M 1 2 - M 1 0 * M 2 2) := by
    have h1 : reducedA2_lem22 M = (M 2 0 * M 1 2 - M 1 0 * M 2 2) / M 1 2 := by
      rw [reducedA2_lem22_def]
      field_simp
    rw [h1, inv_div]
    ring
  have hsq_poly :
      (M 0 2 * M 1 0 - M 0 0 * M 1 2) * (M 2 0 * M 1 2 - M 1 0 * M 2 2) =
        lam₀ ^ 2 * M 1 0 * M 1 2 := by
    have h1 := hlam_sq
    rw [reducedA1_lem22_def, reducedA2_lem22_def] at h1
    field_simp at h1
    linear_combination -h1
  generalize hd : M 2 0 * M 1 2 - M 1 0 * M 2 2 = d at hsub hq hsq_poly
  have heig : walkStep (fun _ : ℤ ↦ ⟨M, hM⟩) (eigenvecLem22Walk M lam₀ φ) =
      lam₀ • eigenvecLem22Walk M lam₀ φ := by
    funext x
    rw [walkStep_apply_coords, Pi.smul_apply]
    simp only [eigenvecLem22Walk_apply, smul_mkState, applyMat_apply, Fin.sum_univ_three,
      mkState_apply_zero, mkState_apply_one, mkState_apply_two, add_sub_cancel_right]
    rw [mkState_eq_iff]
    generalize φ (x + 1) = φp1, φ x = φ0, φ (x - 1) = φm1, φ (x - 1 - 1) = φm2
    refine ⟨?_, ?_, ?_⟩
    · rw [hq]
      field_simp
      apply mul_left_cancel₀ h10
      linear_combination
        M 2 1 * φm1 * hsq_poly + (d * φm1 + M 1 0 * lam₀ * φm2) * hBE
    · rw [hq]
      field_simp
      linear_combination
        (M 1 0 * lam₀ * φm1 + d * φ0) * hE
    · rw [hq]
      field_simp
      linear_combination lam₀ * φ0 * hd
  refine ⟨heig, eigenvector_mem_stationaryDensities _ _ _ hlam_norm heig, ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ, φ x ≠ 0 := Function.ne_iff.mp hφ
  refine ⟨x, ?_⟩
  rw [positionDensity_apply, eigenvecLem22Walk_apply, mkState_norm_sq]
  have hpos : 0 < ‖φ x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  linarith [sq_nonneg ‖((reducedA2_lem22 M)⁻¹ * lam₀) * φ (x - 1)‖,
    sq_nonneg ‖-(M 2 2 / (M 2 1 * M 1 2)) *
      (M 1 0 * ((reducedA2_lem22 M)⁻¹ * lam₀) * φ (x - 1) + M 1 2 * φ x)‖]

end Papers.arxiv_2310_08898
