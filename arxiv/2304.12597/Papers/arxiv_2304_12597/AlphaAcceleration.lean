module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Gander, Davide Palitta, "A New
   ParaDiag Time-Parallel Time Integration Method", arXiv:2304.12597,
   https://arxiv.org/abs/2304.12597, DOI: https://doi.org/10.1137/23m1568028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12597.FourierDFT
public import Papers.arxiv_2304_12597.ParaDiagSMW
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import PaperLib.LinearAlgebra.Matrix.Woodbury

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `α`-Accelerated ParaDiag Method (`α`-Circulant Splitting and Algorithm 3)

Formalization of Section 4 (`\alpha`-acceleration) and Section 6 (`U = U_1 + U_2`) of Gander and
Palitta (`arXiv:2304.12597`): `α`-circulant split `Σ₁ = C_α - α e₀ e_{ℓ-1}ᵀ`, scaled DFT
diagonalization `C_α = D_α⁻¹ F⁻¹ Π_α F D_α`, condition number `κ₂(F D_α) = α^{1/ℓ - 1}`,
`α`-accelerated Kronecker SMW operators `P_α`, `J_{ℓ,α}`, Algorithm 3 (`alphaStepL`, `alphaU1`,
`alphaInnerRhs`, `alphaStepW`, `alphaReconU`), `O(α)` residual scaling of `U₁`, and exactness.

## Source correspondence

`paper_revisionI.tex`, lines 623–762 (`\label{alpha_acceleration}`,
`\label{eq:alpha_circulant}`, `\label{eq:SMW_U_alpha}`, `\label{eq:innersystem_alpha}`,
`\label{alg:alpha_paradiag}`) and lines 1204–1235.
-/

public section

namespace Papers.arxiv_2304_12597

open scoped BigOperators Matrix Kronecker

/-! ### 1. `α`-scaling `D_α`, `α`-circulant `C_α`, and scaled DFT diagonalization -/

/-- Real radial diagonal scaling matrix `D_α = diag(α^{k / ℓ})_{k=0}^{ℓ-1}`. -/
noncomputable def alphaScaleDiag (ℓ : ℕ) (α : ℝ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.twistedScaleDiagReal ℓ α
theorem alphaScaleDiag_def (ℓ : ℕ) (α : ℝ) :
    alphaScaleDiag ℓ α = Matrix.twistedScaleDiagReal ℓ α := by rfl
@[simp, grind =] theorem alphaScaleDiag_apply (ℓ : ℕ) (α : ℝ) (i j : Fin ℓ) :
    alphaScaleDiag ℓ α i j = if i = j then α ^ ((i : ℝ) / (ℓ : ℝ)) else 0 := by
  rw [alphaScaleDiag_def, Matrix.twistedScaleDiagReal_apply]

/-- Complex radial diagonal scaling matrix `D_α = (alphaScaleDiag ℓ α).map Complex.ofReal`. -/
noncomputable def alphaScaleDiagC (ℓ : ℕ) (α : ℝ) : Matrix (Fin ℓ) (Fin ℓ) ℂ :=
  Matrix.twistedScaleDiag ℓ α
theorem alphaScaleDiagC_def (ℓ : ℕ) (α : ℝ) :
    alphaScaleDiagC ℓ α = Matrix.twistedScaleDiag ℓ α := by rfl
theorem alphaScaleDiagC_eq_diagonal (ℓ : ℕ) (α : ℝ) : alphaScaleDiagC ℓ α =
    Matrix.diagonal fun k : Fin ℓ ↦ Complex.ofReal (α ^ ((k : ℝ) / (ℓ : ℝ))) :=
  Matrix.twistedScaleDiag_eq_diagonal ℓ α
@[simp, grind =] theorem alphaScaleDiagC_apply (ℓ : ℕ) (α : ℝ) (i j : Fin ℓ) :
    alphaScaleDiagC ℓ α i j = if i = j then Complex.ofReal (α ^ ((i : ℝ) / (ℓ : ℝ))) else 0 := by
  rw [alphaScaleDiagC_def, Matrix.twistedScaleDiag_apply]
@[simp] theorem transpose_alphaScaleDiagC (ℓ : ℕ) (α : ℝ) :
    (alphaScaleDiagC ℓ α)ᵀ = alphaScaleDiagC ℓ α := by
  rw [alphaScaleDiagC_eq_diagonal, Matrix.diagonal_transpose]
theorem isUnit_alphaScaleDiagC {ℓ : ℕ} {α : ℝ} (hα : 0 < α) : IsUnit (alphaScaleDiagC ℓ α) :=
  Matrix.isUnit_twistedScaleDiag hα
theorem inv_alphaScaleDiagC {ℓ : ℕ} {α : ℝ} (hα : 0 < α) : (alphaScaleDiagC ℓ α)⁻¹ =
    Matrix.diagonal fun k : Fin ℓ ↦ Complex.ofReal (α ^ (-((k : ℝ) / (ℓ : ℝ)))) :=
  Matrix.inv_twistedScaleDiag hα

/-- Row-vector action `e₀ᵀ D_α = e₀ᵀ` for `ℓ ≥ 1`. -/
theorem vecMul_single_zero_alphaScaleDiagC (ℓ : ℕ) [NeZero ℓ] (α : ℝ) :
    Pi.single (0 : Fin ℓ) (1 : ℂ) ᵥ* alphaScaleDiagC ℓ α = Pi.single (0 : Fin ℓ) (1 : ℂ) := by
  rw [← Matrix.mulVec_transpose, transpose_alphaScaleDiagC, alphaScaleDiagC_eq_diagonal]
  ext i; rw [Matrix.mulVec_diagonal]; by_cases hi : i = 0 <;> simp [hi]

/-- Last-coordinate rescaling `α • (D_α⁻¹ *ᵥ e_{ℓ-1}) = α^{1/ℓ} • e_{ℓ-1}` for `α > 0`. -/
theorem smul_inv_alphaScaleDiagC_mulVec_single_last (ℓ : ℕ) [NeZero ℓ] {α : ℝ} (hα : 0 < α) :
    (α : ℂ) • ((alphaScaleDiagC ℓ α)⁻¹ *ᵥ
        Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ)) =
      Complex.ofReal (α ^ (1 / (ℓ : ℝ))) •
        Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ) := by
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have h1 : 1 ≤ ℓ := NeZero.pos ℓ; set eLast : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt h1 one_pos⟩
  have hexp : (1 : ℝ) + -(((eLast : ℕ) : ℝ) / (ℓ : ℝ)) = 1 / (ℓ : ℝ) := by
    dsimp [eLast]; rw [Nat.cast_sub h1, Nat.cast_one]; field_simp [hℓ]; ring
  ext i; rw [Pi.smul_apply, Pi.smul_apply, inv_alphaScaleDiagC hα, Matrix.mulVec_diagonal,
    smul_eq_mul, smul_eq_mul]
  by_cases hi : i = eLast
  · subst hi; simp only [Pi.single_eq_same, mul_one]; rw [← Complex.ofReal_mul]; congr 1
    calc α * α ^ (-(((eLast : ℕ) : ℝ) / (ℓ : ℝ)))
        = α ^ (1 : ℝ) * α ^ (-(((eLast : ℕ) : ℝ) / (ℓ : ℝ))) := by rw [Real.rpow_one]
      _ = α ^ (1 / (ℓ : ℝ)) := by rw [← Real.rpow_add hα, hexp]
  · simp [Pi.single_eq_of_ne hi]

/-- The `ℓ × ℓ` `α`-circulant cyclic shift matrix `C_α = Matrix.twistedShift ℓ α`. -/
def alphaCirculant {R : Type*} [Zero R] [One R] (ℓ : ℕ) (α : R) : Matrix (Fin ℓ) (Fin ℓ) R :=
  Matrix.twistedShift ℓ α
theorem alphaCirculant_def {R : Type*} [Zero R] [One R] (ℓ : ℕ) (α : R) :
    alphaCirculant ℓ α = Matrix.twistedShift ℓ α := by rfl
@[simp, grind =] theorem alphaCirculant_apply {R : Type*} [Zero R] [One R] (ℓ : ℕ) (α : R)
    (i j : Fin ℓ) : alphaCirculant ℓ α i j =
      if (i : ℕ) = j + 1 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = ℓ then α else 0 := by
  rw [alphaCirculant_def, Matrix.twistedShift_apply]

/-- `α`-circulant-plus-rank-one split `Σ₁ = C_α - α e₀ e_{ℓ-1}ᵀ` (`eq:alpha_circulant`, `ℓ ≥ 1`). -/
theorem subdiagShift_eq_alphaCirculant_sub {R : Type*} [Ring R] (ℓ : ℕ) [NeZero ℓ] (α : R) :
    (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) R) = alphaCirculant ℓ α -
      α • Matrix.vecMulVec (Pi.single (0 : Fin ℓ) (1 : R))
        (Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : R)) := by
  ext i j; rw [Matrix.subdiagShift_apply, Matrix.sub_apply, alphaCirculant_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]; have hℓ : 1 ≤ ℓ := NeZero.pos ℓ
  by_cases hij : (i : ℕ) = (j : ℕ) + 1
  · simp [hij, show i ≠ 0 from fun h ↦ by subst h; simp at hij]
  · have hi_eq : (i : ℕ) = 0 ↔ i = 0 := ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
    have hj_eq : (j : ℕ) + 1 = ℓ ↔ j = ⟨ℓ - 1, Nat.sub_lt hℓ one_pos⟩ :=
      ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by rw [h]; dsimp; omega⟩
    by_cases hi0 : i = 0 <;> by_cases hj : j = ⟨ℓ - 1, Nat.sub_lt hℓ one_pos⟩ <;>
      simp [hij, hi_eq, hj_eq, hi0, hj, Nat.sub_add_cancel hℓ, (NeZero.ne ℓ).symm]

/-- `α`-circulant rewrite `(1 + τ K) U - U Σ₁ᵀ = (1 + τ K) U - U C_αᵀ + α (U e_{ℓ-1} e₀ᵀ)`. -/
theorem alpha_beAllAtOnce_circulant_rankOne {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) R) (U : Matrix (Fin n) (Fin ℓ) R) (τ α : R) :
    (1 + τ • K) * U - U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) R)ᵀ =
      (1 + τ • K) * U - U * (alphaCirculant ℓ α)ᵀ + α • (U * Matrix.vecMulVec
        (Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : R))
        (Pi.single (0 : Fin ℓ) (1 : R))) := by
  rw [subdiagShift_eq_alphaCirculant_sub (R := R) ℓ α, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.mul_sub, Matrix.mul_smul]; abel

/-- Scaled `α`-circulant eigenvalues `α^{1/ℓ} π_i` forming the diagonal of `Π_α = α^{1/ℓ} Π_1`. -/
noncomputable def alphaEig (ℓ : ℕ) (α : ℝ) (i : Fin ℓ) : ℂ :=
  Complex.ofReal (α ^ (1 / (ℓ : ℝ))) * paradiagEig ℓ i
theorem alphaEig_def (ℓ : ℕ) (α : ℝ) (i : Fin ℓ) :
    alphaEig ℓ α i = Complex.ofReal (α ^ (1 / (ℓ : ℝ))) * paradiagEig ℓ i := by rfl

/-- Scaled FFT eigenvalue formula `α^{1/ℓ} F C_1 e₀ = alphaEig ℓ α` (Algorithm 3 line 1). -/
theorem alphaEig_eq_rpow_smul_fourierMat_mulVec (ℓ : ℕ) [NeZero ℓ] (α : ℝ) :
    Complex.ofReal (α ^ (1 / (ℓ : ℝ))) • (fourierMat ℓ *ᵥ
        ((alphaCirculant ℓ (1 : ℝ)).map Complex.ofReal *ᵥ Pi.single (0 : Fin ℓ) (1 : ℂ))) =
      alphaEig ℓ α := by
  ext i; rw [Pi.smul_apply, smul_eq_mul, alphaCirculant_def,
    fourierMat_mulVec_twistedShift_one_single_zero, alphaEig_def]

/-- Left intertwining relation `F D_α C_α = Π_α F D_α` for `α > 0` and `ℓ ≥ 1`. -/
theorem fourierMat_mul_alphaScaleDiag_mul_alphaCirculant {ℓ : ℕ} [NeZero ℓ] {α : ℝ}
    (hα : 0 < α) :
    fourierMat ℓ * alphaScaleDiagC ℓ α * (alphaCirculant ℓ α).map Complex.ofReal =
      Matrix.diagonal (alphaEig ℓ α) * fourierMat ℓ * alphaScaleDiagC ℓ α := by
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  rw [Matrix.mul_assoc (Matrix.diagonal (alphaEig ℓ α))]; ext k j
  rw [Matrix.mul_apply, Matrix.diagonal_mul]; simp only [alphaScaleDiagC_eq_diagonal,
    Matrix.mul_diagonal, Matrix.map_apply, alphaCirculant_apply]
  by_cases hj : (j : ℕ) + 1 < ℓ
  · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hj⟩]
    · simp only [↓reduceIte, Complex.ofReal_one, mul_one, fourierMat_apply, alphaEig_def,
        paradiagEig_def]
      rw [show Complex.ofReal (α ^ ((((j : ℕ) + 1 : ℕ) : ℝ) / (ℓ : ℝ))) = Complex.ofReal
          (α ^ (1 / (ℓ : ℝ))) * Complex.ofReal (α ^ ((j : ℝ) / (ℓ : ℝ))) by
        rw [← Complex.ofReal_mul, ← Real.rpow_add hα, Nat.cast_add, Nat.cast_one]; congr 2; ring,
        show Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (((j : ℕ) + 1 : ℕ) : ℂ) /
            (ℓ : ℂ)) = Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (ℓ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (ℓ : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
    · intro r _ hr; simp [show (r : ℕ) ≠ (j : ℕ) + 1 from fun h ↦ hr (Fin.ext h),
        show (j : ℕ) + 1 ≠ ℓ by omega]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · have hjN : (j : ℕ) + 1 = ℓ := by have := j.isLt; omega
    rw [Finset.sum_eq_single ⟨0, NeZero.pos ℓ⟩]
    · simp only [hjN, (NeZero.ne ℓ).symm, ↓reduceIte, true_and, fourierMat_apply, Nat.cast_zero,
        mul_zero, zero_div, Complex.exp_zero, Real.rpow_zero, Complex.ofReal_one, mul_one,
        alphaEig_def, paradiagEig_def]
      have hpow : Complex.ofReal (α ^ (1 / (ℓ : ℝ))) * Complex.ofReal (α ^ ((j : ℝ) / (ℓ : ℝ))) =
          (α : ℂ) := by
        have hjR : (j : ℝ) + 1 = ℓ := by exact_mod_cast hjN
        rw [← Complex.ofReal_mul, ← Real.rpow_add hα,
          show 1 / (ℓ : ℝ) + (j : ℝ) / (ℓ : ℝ) = 1 by field_simp [hℓR]; linarith, Real.rpow_one]
      have hjC : (j : ℂ) + 1 = (ℓ : ℂ) := by exact_mod_cast hjN
      have hexp : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (ℓ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (ℓ : ℂ)) = 1 := by
        rw [← Complex.exp_add, show -2 * Real.pi * Complex.I * (k : ℂ) / (ℓ : ℂ) +
            -2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (ℓ : ℂ) =
            ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [hℓ]; linear_combination -(k : ℂ) * hjC,
          Complex.exp_int_mul_two_pi_mul_I]
      calc 1 * (α : ℂ) = (Complex.ofReal (α ^ (1 / (ℓ : ℝ))) *
          Complex.ofReal (α ^ ((j : ℝ) / (ℓ : ℝ)))) *
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / (ℓ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (ℓ : ℂ))) := by
            rw [hpow, hexp]; ring
        _ = _ := by ring
    · intro r _ hr; simp [show (r : ℕ) ≠ (j : ℕ) + 1 by have := r.isLt; omega,
        show (r : ℕ) ≠ 0 from fun h ↦ hr (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Scaled-DFT diagonalization `C_α = D_α⁻¹ F⁻¹ Π_α F D_α` (`α > 0`, `ℓ ≥ 1`). -/
theorem alphaCirculant_diagonalization {ℓ : ℕ} [NeZero ℓ] {α : ℝ} (hα : 0 < α) :
    (alphaCirculant ℓ α).map Complex.ofReal = (alphaScaleDiagC ℓ α)⁻¹ * (fourierMat ℓ)⁻¹ *
      Matrix.diagonal (alphaEig ℓ α) * fourierMat ℓ * alphaScaleDiagC ℓ α := by
  have hFdet := (fourierMat ℓ).isUnit_iff_isUnit_det.mp (isUnit_fourierMat ℓ)
  have hDdet := (alphaScaleDiagC ℓ α).isUnit_iff_isUnit_det.mp (isUnit_alphaScaleDiagC hα)
  calc (alphaCirculant ℓ α).map Complex.ofReal
      = (alphaScaleDiagC ℓ α)⁻¹ * (fourierMat ℓ)⁻¹ *
          (fourierMat ℓ * alphaScaleDiagC ℓ α * (alphaCirculant ℓ α).map Complex.ofReal) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (fourierMat ℓ)⁻¹,
          Matrix.nonsing_inv_mul _ hFdet, Matrix.one_mul,
          ← Matrix.mul_assoc (alphaScaleDiagC ℓ α)⁻¹, Matrix.nonsing_inv_mul _ hDdet,
          Matrix.one_mul]
    _ = _ := by
        rw [fourierMat_mul_alphaScaleDiag_mul_alphaCirculant hα]; simp only [Matrix.mul_assoc]

/-- Transpose relation `C_αᵀ (D_α Fᵀ) = (D_α Fᵀ) Π_α` for `α > 0` and `ℓ ≥ 1`. -/
theorem alphaCirculant_transpose_mul_alphaScaleDiagC_mul_transpose_fourierMat {ℓ : ℕ} [NeZero ℓ]
    {α : ℝ} (hα : 0 < α) :
    ((alphaCirculant ℓ α).map Complex.ofReal)ᵀ * (alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ) =
      (alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ) * Matrix.diagonal (alphaEig ℓ α) := by
  simpa only [Matrix.transpose_mul, Matrix.diagonal_transpose, transpose_alphaScaleDiagC,
    transpose_fourierMat, Matrix.mul_assoc] using
    congrArg Matrix.transpose (fourierMat_mul_alphaScaleDiag_mul_alphaCirculant (ℓ := ℓ) hα)

/-! ### 2. Spectral condition number of `F D_α` -/

section ConditionNumber
open scoped Matrix.Norms.L2Operator

/-- Exact Euclidean condition number `κ₂(F D_α) = α^{1 / ℓ - 1}` for `0 < α ≤ 1` and `ℓ ≥ 1`. -/
theorem l2CondNumber_fourierMat_mul_alphaScaleDiag {ℓ : ℕ} [NeZero ℓ] {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) :
    (fourierMat ℓ * alphaScaleDiagC ℓ α).l2CondNumber = α ^ (1 / (ℓ : ℝ) - 1) := by
  have hsqrt : (Real.sqrt ℓ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos ℓ))).ne'
  rw [fourierMat_def, alphaScaleDiagC_def, Matrix.smul_mul,
    Matrix.l2CondNumber_smul_of_ne_zero _ hsqrt,
    ← Matrix.mul_one (Matrix.dftMatrix ℓ * Matrix.twistedScaleDiag ℓ α),
    Matrix.l2CondNumber_unitary_mul_mul (Matrix.twistedScaleDiag ℓ α)
      (Matrix.dftMatrix_mem_unitaryGroup ℓ) (one_mem _),
    Matrix.l2CondNumber_twistedScaleDiag hα hα1]

theorem l2CondNumber_fourierMat_mul_alphaScaleDiag_eq_rpow_neg {ℓ : ℕ} [NeZero ℓ] {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) :
    (fourierMat ℓ * alphaScaleDiagC ℓ α).l2CondNumber = α ^ (-(((ℓ : ℝ) - 1) / (ℓ : ℝ))) := by
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  rw [l2CondNumber_fourierMat_mul_alphaScaleDiag hα hα1]; congr 1; field_simp [hℓ]; ring

theorem tendsto_l2CondNumber_fourierMat_mul_alphaScaleDiag_atTop {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Filter.Tendsto (fun α : ℝ ↦ (fourierMat ℓ * alphaScaleDiagC ℓ α).l2CondNumber)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have : NeZero ℓ := ⟨by omega⟩
  refine (Matrix.tendsto_rpow_inv_sub_one_nhdsGT_zero hℓ).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with α hα
  exact (l2CondNumber_fourierMat_mul_alphaScaleDiag hα.1 hα.2).symm

end ConditionNumber

/-! ### 3. `α`-accelerated Kronecker SMW operators `P_α`, `J_{ℓ,α}` -/

/-- Shifted complex spatial block `(1 - α^{1/ℓ} π_i) I_n + τ K` on the diagonal of `P_α`. -/
noncomputable def alphaShiftedBlock {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ)
    (α : ℝ) (i : Fin ℓ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 - alphaEig ℓ α i) • (1 : Matrix (Fin n) (Fin n) ℂ) + (τ : ℂ) • K.map Complex.ofReal
theorem alphaShiftedBlock_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) (α : ℝ)
    (i : Fin ℓ) : alphaShiftedBlock K τ ℓ α i = (1 - alphaEig ℓ α i) •
      (1 : Matrix (Fin n) (Fin n) ℂ) + (τ : ℂ) • K.map Complex.ofReal := by rfl
@[simp, grind =] theorem alphaShiftedBlock_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    (ℓ : ℕ) (α : ℝ) (i : Fin ℓ) (a b : Fin n) : alphaShiftedBlock K τ ℓ α i a b =
      (if a = b then 1 - alphaEig ℓ α i else 0) + (τ : ℂ) * (K a b : ℂ) := by
  simp [alphaShiftedBlock_def, Matrix.one_apply]

/-- Block-diagonal Kronecker matrix `P_α = I_ℓ ⊗ (I_n + τ K) - Π_α ⊗ I_n`. -/
noncomputable def alphaBlockP {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) (α : ℝ) :
    Matrix (Fin ℓ × Fin n) (Fin ℓ × Fin n) ℂ :=
  (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ
      ((1 : Matrix (Fin n) (Fin n) ℂ) + (τ : ℂ) • K.map Complex.ofReal) -
    Matrix.diagonal (alphaEig ℓ α) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
theorem alphaBlockP_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) (α : ℝ) :
    alphaBlockP K τ ℓ α = (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) +
      (τ : ℂ) • K.map Complex.ofReal) -
      Matrix.diagonal (alphaEig ℓ α) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by rfl

theorem alphaBlockP_eq_blockDiagLeft {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ)
    (α : ℝ) : alphaBlockP K τ ℓ α = Matrix.blockDiagLeft (alphaShiftedBlock K τ ℓ α) := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [alphaBlockP_def, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.blockDiagLeft_apply, alphaShiftedBlock_apply, smul_eq_mul, Matrix.map_apply]
  by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab]; ring

theorem isUnit_alphaBlockP_iff {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) (α : ℝ) :
    IsUnit (alphaBlockP K τ ℓ α) ↔ ∀ i : Fin ℓ, IsUnit (alphaShiftedBlock K τ ℓ α i) := by
  rw [alphaBlockP_eq_blockDiagLeft, Matrix.isUnit_blockDiagLeft_iff]

theorem inv_alphaBlockP {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) (α : ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (alphaShiftedBlock K τ ℓ α i)) : (alphaBlockP K τ ℓ α)⁻¹ =
      Matrix.blockDiagLeft (fun i ↦ (alphaShiftedBlock K τ ℓ α i)⁻¹) := by
  rw [alphaBlockP_eq_blockDiagLeft, Matrix.inv_blockDiagLeft hP]

/-- `α`-accelerated inner SMW capacitance matrix
`J_{ℓ,α} = I_n + α^{1/ℓ} • ∑ i, γ_i • ((1 - α^{1/ℓ} π_i) I_n + τ K)⁻¹`. -/
noncomputable def alphaInnerOperator {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ)
    (α : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.ofReal (α ^ (1 / (ℓ : ℝ))) •
    ∑ i : Fin ℓ, paradiagGamma ℓ i • (alphaShiftedBlock K τ ℓ α i)⁻¹
theorem alphaInnerOperator_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) (α : ℝ) :
    alphaInnerOperator K τ ℓ α = (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.ofReal (α ^ (1 / (ℓ : ℝ)))
      • ∑ i : Fin ℓ, paradiagGamma ℓ i • (alphaShiftedBlock K τ ℓ α i)⁻¹ := by rfl

theorem paradiagN_transpose_inv_alphaBlockP_mul_M {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ α : ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (alphaShiftedBlock K τ ℓ α i)) :
    (paradiagN ℓ n)ᵀ * (alphaBlockP K τ ℓ α)⁻¹ * paradiagM ℓ n =
      ∑ i : Fin ℓ, paradiagGamma ℓ i • (alphaShiftedBlock K τ ℓ α i)⁻¹ := by
  rw [paradiagN_eq_rankOneBlockLift_gamma, paradiagM_eq_rankOneBlockLift_ones,
    inv_alphaBlockP K τ ℓ α hP, transpose_rankOneBlockLift_mul_blockDiagLeft_mul]
  simp only [mul_one]

theorem one_add_alpha_rpow_smul_paradiagN_transpose_inv_P_mul_M {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ α : ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (alphaShiftedBlock K τ ℓ α i)) :
    (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.ofReal (α ^ (1 / (ℓ : ℝ))) •
        ((paradiagN ℓ n)ᵀ * (alphaBlockP K τ ℓ α)⁻¹ * paradiagM ℓ n) =
      alphaInnerOperator K τ ℓ α := by
  rw [paradiagN_transpose_inv_alphaBlockP_mul_M K τ α hP, alphaInnerOperator_def]

theorem isUnit_alphaBlockP_add_smul_mul_iff {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ α : ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (alphaShiftedBlock K τ ℓ α i)) :
    IsUnit (alphaBlockP K τ ℓ α +
        Complex.ofReal (α ^ (1 / (ℓ : ℝ))) • (paradiagM ℓ n * (paradiagN ℓ n)ᵀ)) ↔
      IsUnit (alphaInnerOperator K τ ℓ α) := by
  rw [← Matrix.smul_mul, Matrix.isUnit_add_mul_iff _ (paradiagN ℓ n)ᵀ
    ((isUnit_alphaBlockP_iff K τ ℓ α).mpr hP), Matrix.mul_smul,
    one_add_alpha_rpow_smul_paradiagN_transpose_inv_P_mul_M K τ α hP]

private lemma transpose_fourierMat_mul_transpose_inv (ℓ : ℕ) [NeZero ℓ] :
    (fourierMat ℓ)ᵀ * (fourierMat ℓ)⁻¹ᵀ = 1 := by
  rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _
    ((fourierMat ℓ).isUnit_iff_isUnit_det.mp (isUnit_fourierMat ℓ)), Matrix.transpose_one]
private lemma transpose_inv_fourierMat_mul_transpose (ℓ : ℕ) [NeZero ℓ] :
    (fourierMat ℓ)⁻¹ᵀ * (fourierMat ℓ)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _
    ((fourierMat ℓ).isUnit_iff_isUnit_det.mp (isUnit_fourierMat ℓ)), Matrix.transpose_one]
private lemma cancel_right_alphaScaleDiagC_mul_transpose_fourierMat {n ℓ : ℕ} [NeZero ℓ]
    {α : ℝ} (hα : 0 < α) {A B : Matrix (Fin n) (Fin ℓ) ℂ}
    (h : A * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ = B * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ) :
    A = B := by
  have hDdet := (alphaScaleDiagC ℓ α).isUnit_iff_isUnit_det.mp (isUnit_alphaScaleDiagC hα)
  simpa only [Matrix.mul_assoc, transpose_fourierMat_mul_transpose_inv, Matrix.mul_one,
    Matrix.mul_nonsing_inv _ hDdet] using
    congrArg (· * (fourierMat ℓ)⁻¹ᵀ * (alphaScaleDiagC ℓ α)⁻¹) h
private lemma map_ofReal_beOp {n ℓ : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin ℓ) ℝ) (τ : ℝ) :
    ((1 + τ • K) * U -
        U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ)ᵀ).map Complex.ofReal =
      (1 + (τ : ℂ) • K.map Complex.ofReal) * U.map Complex.ofReal -
        U.map Complex.ofReal * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ := by
  ext a j; simp [Matrix.mul_apply, Matrix.one_apply, TauCeti.superdiagonalShift_apply,
    apply_ite Complex.ofReal]

private lemma alpha_beAllAtOnce_mul_alphaScaleDiagC_mul_transpose_fourierMat
    {n ℓ : ℕ} [NeZero ℓ] (K : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin ℓ) ℂ)
    (τ : ℝ) {α : ℝ} (hα : 0 < α) :
    ((1 + (τ : ℂ) • K.map Complex.ofReal) * U -
        U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ) *
        alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ =
      (1 + (τ : ℂ) • K.map Complex.ofReal) * (U * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ) -
        (U * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ) * Matrix.diagonal (alphaEig ℓ α) +
        Complex.ofReal (α ^ (1 / (ℓ : ℝ))) •
          ((U * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ) * (fourierMat ℓ)⁻¹ᵀ * Matrix.vecMulVec
            (Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ))
            (Pi.single (0 : Fin ℓ) (1 : ℂ)) * (fourierMat ℓ)ᵀ) := by
  let e0 : Fin ℓ → ℂ := Pi.single (0 : Fin ℓ) (1 : ℂ)
  let eLast : Fin ℓ → ℂ := Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ)
  have hDdet := (alphaScaleDiagC ℓ α).isUnit_iff_isUnit_det.mp (isUnit_alphaScaleDiagC hα)
  have hC_eq : (alphaCirculant ℓ (α : ℂ))ᵀ = ((alphaCirculant ℓ α).map Complex.ofReal)ᵀ := by
    congr 1; ext i j; simp only [Matrix.map_apply, alphaCirculant_apply]; split_ifs <;> simp
  have hDvec : (α : ℂ) • Matrix.vecMulVec eLast e0 =
      Complex.ofReal (α ^ (1 / (ℓ : ℝ))) • (alphaScaleDiagC ℓ α * Matrix.vecMulVec eLast e0) := by
    have h1 := congrArg (fun v ↦ Matrix.vecMulVec v e0)
      (smul_inv_alphaScaleDiagC_mulVec_single_last ℓ hα)
    simp only [Matrix.smul_vecMulVec, ← Matrix.mul_vecMulVec] at h1
    simpa only [Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hDdet, Matrix.one_mul] using congrArg (alphaScaleDiagC ℓ α * ·) h1
  rw [alpha_beAllAtOnce_circulant_rankOne (K.map Complex.ofReal) U (τ : ℂ) (α : ℂ),
    Matrix.add_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul, hC_eq]
  simp only [Matrix.mul_assoc, alphaCirculant_transpose_mul_alphaScaleDiagC_mul_transpose_fourierMat
    (ℓ := ℓ) hα]
  congr 1
  calc ((α : ℂ) • (U * Matrix.vecMulVec eLast e0)) * (alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ)
      = (α : ℂ) • (U * (Matrix.vecMulVec eLast e0 * alphaScaleDiagC ℓ α) * (fourierMat ℓ)ᵀ) := by
        simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = (U * ((α : ℂ) • Matrix.vecMulVec eLast e0)) * (fourierMat ℓ)ᵀ := by
        rw [Matrix.vecMulVec_mul, vecMul_single_zero_alphaScaleDiagC, Matrix.mul_smul,
          Matrix.smul_mul]
    _ = Complex.ofReal (α ^ (1 / (ℓ : ℝ))) • (U * alphaScaleDiagC ℓ α *
          ((fourierMat ℓ)ᵀ * (fourierMat ℓ)⁻¹ᵀ) * Matrix.vecMulVec eLast e0 * (fourierMat ℓ)ᵀ) := by
        rw [hDvec, Matrix.mul_smul, Matrix.smul_mul, transpose_fourierMat_mul_transpose_inv,
          Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [← Matrix.mul_assoc]; rfl

/-- Kronecker system equivalence for `α`-circulant splitting (`0 < α`, `ℓ ≥ 1`). -/
theorem kronecker_alpha_beAllAtOnce_eq {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) {α : ℝ} (hα : 0 < α)
    (U R : Matrix (Fin n) (Fin ℓ) ℂ) :
    (alphaBlockP K τ ℓ α +
        Complex.ofReal (α ^ (1 / (ℓ : ℝ))) • (paradiagM ℓ n * (paradiagN ℓ n)ᵀ)) *ᵥ
        (U * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ).vec =
      (R * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ).vec ↔
      (1 + (τ : ℂ) • K.map Complex.ofReal) * U -
        U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ = R := by
  have hmul : (alphaBlockP K τ ℓ α + Complex.ofReal (α ^ (1 / (ℓ : ℝ))) •
        (paradiagM ℓ n * (paradiagN ℓ n)ᵀ)) *ᵥ (U * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ).vec =
      (((1 + (τ : ℂ) • K.map Complex.ofReal) * U -
          U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ) *
          alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ).vec := by
    rw [Matrix.add_mulVec, alphaBlockP_def, Matrix.sub_mulVec, Matrix.kronecker_mulVec_vec,
      Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
      Matrix.diagonal_transpose, Matrix.smul_mulVec, paradiagM_mul_transpose_paradiagN,
      Matrix.kronecker_mulVec_vec, Matrix.one_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_vecMulVec, ← Matrix.vec_sub, ← Matrix.vec_smul, ← Matrix.vec_add]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (1 + (τ : ℂ) • K.map Complex.ofReal) U (alphaScaleDiagC ℓ α),
      Matrix.mul_assoc (1 + (τ : ℂ) • K.map Complex.ofReal) (U * alphaScaleDiagC ℓ α)
        (fourierMat ℓ)ᵀ,
      ← alpha_beAllAtOnce_mul_alphaScaleDiagC_mul_transpose_fourierMat K U τ hα]
  rw [hmul, Matrix.vec_inj]
  exact ⟨cancel_right_alphaScaleDiagC_mul_transpose_fourierMat hα, fun h ↦ by rw [h]⟩

/-! ### 4. Algorithm 3 (`alg:alpha_paradiag`), `U₁` `O(α)` residual, and exactness -/

/-- First parallel-in-time block solve in Algorithm 3: column `i` of `L` is
`((1 - α^{1/ℓ} π_i) I_n + τ K)⁻¹ (R D_α Fᵀ)_i`. -/
noncomputable def alphaStepL {n ℓ : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ α : ℝ)
    (R : Matrix (Fin n) (Fin ℓ) ℝ) : Matrix (Fin n) (Fin ℓ) ℂ :=
  Matrix.of fun a i ↦ ((alphaShiftedBlock K τ ℓ α i)⁻¹ *ᵥ
    fun b ↦ (R.map Complex.ofReal * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ) b i) a
theorem alphaStepL_def {n ℓ : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ α : ℝ)
    (R : Matrix (Fin n) (Fin ℓ) ℝ) : alphaStepL K τ α R = Matrix.of fun a i ↦
      ((alphaShiftedBlock K τ ℓ α i)⁻¹ *ᵥ
        fun b ↦ (R.map Complex.ofReal * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ) b i) a := by rfl
@[simp, grind =] theorem alphaStepL_apply {n ℓ : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ α : ℝ)
    (R : Matrix (Fin n) (Fin ℓ) ℝ) (a : Fin n) (i : Fin ℓ) : alphaStepL K τ α R a i =
      ((alphaShiftedBlock K τ ℓ α i)⁻¹ *ᵥ
        fun b ↦ (R.map Complex.ofReal * alphaScaleDiagC ℓ α * fourierMat ℓ) b i) a := by
  rw [alphaStepL_def, Matrix.of_apply, transpose_fourierMat]

/-- First-term approximation `U₁ = L F⁻ᵀ D_α⁻¹` in Algorithm 3. -/
noncomputable def alphaU1 {n ℓ : ℕ} (L : Matrix (Fin n) (Fin ℓ) ℂ) (α : ℝ) :
    Matrix (Fin n) (Fin ℓ) ℂ := L * (fourierMat ℓ)⁻¹ᵀ * (alphaScaleDiagC ℓ α)⁻¹
theorem alphaU1_def {n ℓ : ℕ} (L : Matrix (Fin n) (Fin ℓ) ℂ) (α : ℝ) :
    alphaU1 L α = L * (fourierMat ℓ)⁻¹ᵀ * (alphaScaleDiagC ℓ α)⁻¹ := by rfl

/-- Second-term correction `U₂ = -α^{1/ℓ} W F⁻ᵀ D_α⁻¹` in `U = U₁ + U₂`. -/
noncomputable def alphaU2 {n ℓ : ℕ} (W : Matrix (Fin n) (Fin ℓ) ℂ) (α : ℝ) :
    Matrix (Fin n) (Fin ℓ) ℂ :=
  -(Complex.ofReal (α ^ (1 / (ℓ : ℝ))) • (W * (fourierMat ℓ)⁻¹ᵀ * (alphaScaleDiagC ℓ α)⁻¹))
theorem alphaU2_def {n ℓ : ℕ} (W : Matrix (Fin n) (Fin ℓ) ℂ) (α : ℝ) : alphaU2 W α =
    -(Complex.ofReal (α ^ (1 / (ℓ : ℝ))) • (W * (fourierMat ℓ)⁻¹ᵀ * (alphaScaleDiagC ℓ α)⁻¹)) := by
  rfl

/-- Inner right-hand side `b = L F⁻ᵀ e_{ℓ-1}` in Algorithm 3 (`[NeZero ℓ]`). -/
noncomputable def alphaInnerRhs {n ℓ : ℕ} [NeZero ℓ] (L : Matrix (Fin n) (Fin ℓ) ℂ) : Fin n → ℂ :=
  L *ᵥ ((fourierMat ℓ)⁻¹ᵀ *ᵥ
    Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ))
theorem alphaInnerRhs_def {n ℓ : ℕ} [NeZero ℓ] (L : Matrix (Fin n) (Fin ℓ) ℂ) :
    alphaInnerRhs L = L *ᵥ ((fourierMat ℓ)⁻¹ᵀ *ᵥ
      Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ)) := by rfl
theorem alphaInnerRhs_eq_mulVec_paradiagGamma {n ℓ : ℕ} [NeZero ℓ]
    (L : Matrix (Fin n) (Fin ℓ) ℂ) : alphaInnerRhs L = L *ᵥ paradiagGamma ℓ := by
  rw [alphaInnerRhs_def, ← paradiagInnerRhs_def, paradiagInnerRhs_eq_mulVec_paradiagGamma]
theorem alphaInnerRhs_eq_transpose_paradiagN_mulVec {n ℓ : ℕ} [NeZero ℓ]
    (L : Matrix (Fin n) (Fin ℓ) ℂ) : alphaInnerRhs L = (paradiagN ℓ n)ᵀ *ᵥ L.vec := by
  rw [alphaInnerRhs_def, ← paradiagInnerRhs_def, paradiagInnerRhs_eq_transpose_paradiagN_mulVec]

/-- Second parallel-in-time block solve in Algorithm 3: column `i` of `W` is
`((1 - α^{1/ℓ} π_i) I_n + τ K)⁻¹ *ᵥ x`. -/
noncomputable def alphaStepW {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) (α : ℝ)
    (x : Fin n → ℂ) : Matrix (Fin n) (Fin ℓ) ℂ :=
  Matrix.of fun a i ↦ ((alphaShiftedBlock K τ ℓ α i)⁻¹ *ᵥ x) a
theorem alphaStepW_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ) (α : ℝ)
    (x : Fin n → ℂ) : alphaStepW K τ ℓ α x =
      Matrix.of fun a i ↦ ((alphaShiftedBlock K τ ℓ α i)⁻¹ *ᵥ x) a := by rfl
@[simp, grind =] theorem alphaStepW_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (ℓ : ℕ)
    (α : ℝ) (x : Fin n → ℂ) (a : Fin n) (i : Fin ℓ) :
    alphaStepW K τ ℓ α x a i = ((alphaShiftedBlock K τ ℓ α i)⁻¹ *ᵥ x) a := by rfl

/-- Final reconstruction `U = U₁ - α^{1/ℓ} W F⁻ᵀ D_α⁻¹` in Algorithm 3. -/
noncomputable def alphaReconU {n ℓ : ℕ} (L W : Matrix (Fin n) (Fin ℓ) ℂ) (α : ℝ) :
    Matrix (Fin n) (Fin ℓ) ℂ := alphaU1 L α -
  Complex.ofReal (α ^ (1 / (ℓ : ℝ))) • (W * (fourierMat ℓ)⁻¹ᵀ * (alphaScaleDiagC ℓ α)⁻¹)
theorem alphaReconU_def {n ℓ : ℕ} (L W : Matrix (Fin n) (Fin ℓ) ℂ) (α : ℝ) : alphaReconU L W α =
    alphaU1 L α - Complex.ofReal (α ^ (1 / (ℓ : ℝ))) •
      (W * (fourierMat ℓ)⁻¹ᵀ * (alphaScaleDiagC ℓ α)⁻¹) := by rfl
theorem alphaReconU_eq_alphaU1_add_alphaU2 {n ℓ : ℕ} (L W : Matrix (Fin n) (Fin ℓ) ℂ) (α : ℝ) :
    alphaReconU L W α = alphaU1 L α + alphaU2 W α := by
  rw [alphaReconU_def, alphaU2_def, sub_eq_add_neg]

theorem alphaReconU_mul_alphaScaleDiagC_mul_transpose_fourierMat {n ℓ : ℕ} [NeZero ℓ]
    (L W : Matrix (Fin n) (Fin ℓ) ℂ) {α : ℝ} (hα : 0 < α) :
    alphaReconU L W α * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ =
      L - Complex.ofReal (α ^ (1 / (ℓ : ℝ))) • W := by
  have hDdet := (alphaScaleDiagC ℓ α).isUnit_iff_isUnit_det.mp (isUnit_alphaScaleDiagC hα)
  rw [alphaReconU_def, alphaU1_def, ← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.sub_mul,
    ← Matrix.sub_mul, Matrix.mul_assoc _ (alphaScaleDiagC ℓ α)⁻¹ (alphaScaleDiagC ℓ α),
    Matrix.nonsing_inv_mul _ hDdet, Matrix.mul_one, Matrix.mul_assoc,
    transpose_inv_fourierMat_mul_transpose, Matrix.mul_one]

theorem alphaU1_mul_alphaScaleDiagC_mul_transpose_fourierMat {n ℓ : ℕ} [NeZero ℓ]
    (L : Matrix (Fin n) (Fin ℓ) ℂ) {α : ℝ} (hα : 0 < α) :
    alphaU1 L α * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ = L := by
  have hDdet := (alphaScaleDiagC ℓ α).isUnit_iff_isUnit_det.mp (isUnit_alphaScaleDiagC hα)
  rw [alphaU1_def, Matrix.mul_assoc _ (alphaScaleDiagC ℓ α)⁻¹ (alphaScaleDiagC ℓ α),
    Matrix.nonsing_inv_mul _ hDdet, Matrix.mul_one, Matrix.mul_assoc,
    transpose_inv_fourierMat_mul_transpose, Matrix.mul_one]

private lemma blockDiagLeft_mulVec_vec {n ℓ : ℕ}
    (B : Fin ℓ → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin ℓ) ℂ) :
    Matrix.blockDiagLeft B *ᵥ X.vec = (Matrix.of fun a i ↦ (B i *ᵥ fun b ↦ X b i) a).vec := by
  ext ⟨i, a⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [Matrix.blockDiagLeft_apply, ↓reduceIte, Matrix.vec, Matrix.of_apply]; rfl
  · intro j _ hj; exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hj]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

private lemma alphaBlockP_mulVec_stepL {n ℓ : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (τ α : ℝ)
    (R : Matrix (Fin n) (Fin ℓ) ℝ) (hP : ∀ i : Fin ℓ, IsUnit (alphaShiftedBlock K τ ℓ α i)) :
    alphaBlockP K τ ℓ α *ᵥ (alphaStepL K τ α R).vec =
      (R.map Complex.ofReal * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ).vec := by
  rw [alphaBlockP_eq_blockDiagLeft, blockDiagLeft_mulVec_vec, Matrix.vec_inj]; ext a i
  have hdet := (alphaShiftedBlock K τ ℓ α i).isUnit_iff_isUnit_det.mp (hP i)
  have hcol : (fun b ↦ alphaStepL K τ α R b i) = (alphaShiftedBlock K τ ℓ α i)⁻¹ *ᵥ
      fun b ↦ (R.map Complex.ofReal * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ) b i := rfl
  rw [Matrix.of_apply, hcol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma alphaBlockP_mulVec_stepW {n ℓ : ℕ} [NeZero ℓ] (K : Matrix (Fin n) (Fin n) ℝ)
    (τ α : ℝ) (x : Fin n → ℂ) (hP : ∀ i : Fin ℓ, IsUnit (alphaShiftedBlock K τ ℓ α i)) :
    alphaBlockP K τ ℓ α *ᵥ (alphaStepW K τ ℓ α x).vec = paradiagM ℓ n *ᵥ x := by
  rw [alphaBlockP_eq_blockDiagLeft, blockDiagLeft_mulVec_vec,
    paradiagM_eq_rankOneBlockLift_ones, rankOneBlockLift_mulVec, Matrix.vec_inj]; ext a i
  have hdet := (alphaShiftedBlock K τ ℓ α i).isUnit_iff_isUnit_det.mp (hP i)
  have hcol : (fun b ↦ alphaStepW K τ ℓ α x b i) = (alphaShiftedBlock K τ ℓ α i)⁻¹ *ᵥ x := rfl
  rw [Matrix.of_apply, Matrix.of_apply, mul_one, hcol, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma transpose_paradiagN_mulVec_alphaStepW {n ℓ : ℕ} [NeZero ℓ]
    (K : Matrix (Fin n) (Fin n) ℝ) (τ α : ℝ) (x : Fin n → ℂ) :
    Complex.ofReal (α ^ (1 / (ℓ : ℝ))) • ((paradiagN ℓ n)ᵀ *ᵥ (alphaStepW K τ ℓ α x).vec) =
      alphaInnerOperator K τ ℓ α *ᵥ x - x := by
  rw [paradiagN_eq_rankOneBlockLift_gamma, transpose_rankOneBlockLift_mulVec_vec]; ext a
  rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, alphaInnerOperator_def, Matrix.add_mulVec,
    Pi.add_apply, Matrix.one_mulVec, add_sub_cancel_left, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, Matrix.sum_mulVec, Finset.sum_apply, Matrix.mulVec, dotProduct]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, alphaStepW_apply, mul_comm]

/-- Woodbury formula on the vectorized `α`-accelerated system (`eq:SMW_U_alpha`). -/
theorem alpha_smw_woodbury_vec {n ℓ : ℕ} [NeZero ℓ] (K : Matrix (Fin n) (Fin n) ℝ) (τ α : ℝ)
    (R : Matrix (Fin n) (Fin ℓ) ℝ) (hP : ∀ i : Fin ℓ, IsUnit (alphaShiftedBlock K τ ℓ α i))
    (hJ : IsUnit (alphaInnerOperator K τ ℓ α)) :
    let L := alphaStepL K τ α R
    let W := alphaStepW K τ ℓ α ((alphaInnerOperator K τ ℓ α)⁻¹ *ᵥ alphaInnerRhs L)
    (alphaBlockP K τ ℓ α +
        Complex.ofReal (α ^ (1 / (ℓ : ℝ))) • (paradiagM ℓ n * (paradiagN ℓ n)ᵀ))⁻¹ *ᵥ
      (R.map Complex.ofReal * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ).vec =
        (L - Complex.ofReal (α ^ (1 / (ℓ : ℝ))) • W).vec := by
  dsimp only; set c : ℂ := Complex.ofReal (α ^ (1 / (ℓ : ℝ)))
  set P := alphaBlockP K τ ℓ α; set L := alphaStepL K τ α R
  have hPunit : IsUnit P := (isUnit_alphaBlockP_iff K τ ℓ α).mpr hP
  have hPdet := P.isUnit_iff_isUnit_det.mp hPunit
  have hCeq : (1 : Matrix (Fin n) (Fin n) ℂ) + (paradiagN ℓ n)ᵀ * P⁻¹ * (c • paradiagM ℓ n) =
      alphaInnerOperator K τ ℓ α := by
    rw [Matrix.mul_smul, one_add_alpha_rpow_smul_paradiagN_transpose_inv_P_mul_M K τ α hP]
  have hCunit : IsUnit ((1 : Matrix (Fin n) (Fin n) ℂ) +
      (paradiagN ℓ n)ᵀ * P⁻¹ * (c • paradiagM ℓ n)) := by rwa [hCeq]
  rw [show P + c • (paradiagM ℓ n * (paradiagN ℓ n)ᵀ) = P + (c • paradiagM ℓ n) * (paradiagN ℓ n)ᵀ
      by rw [Matrix.smul_mul], Matrix.woodbury_inv_add_mul hPunit hCunit, hCeq, Matrix.sub_mulVec]
  simp only [← Matrix.mulVec_mulVec]
  rw [← alphaBlockP_mulVec_stepL K τ α R hP, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPdet,
    Matrix.one_mulVec, ← alphaInnerRhs_eq_transpose_paradiagN_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_smul, ← alphaBlockP_mulVec_stepW K τ α
      ((alphaInnerOperator K τ ℓ α)⁻¹ *ᵥ alphaInnerRhs L) hP,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mulVec,
    Matrix.vec_sub, Matrix.vec_smul]

/-- `U₁` solves the `α`-circulant problem `(I + τ K) U₁ - U₁ C_αᵀ = R`. -/
theorem alpha_U1_circulant_eq {n ℓ : ℕ} [NeZero ℓ] (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    {α : ℝ} (hα : 0 < α) (R : Matrix (Fin n) (Fin ℓ) ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (alphaShiftedBlock K τ ℓ α i)) :
    let U₁ := alphaU1 (alphaStepL K τ α R) α
    (1 + (τ : ℂ) • K.map Complex.ofReal) * U₁ -
        U₁ * ((alphaCirculant ℓ α).map Complex.ofReal)ᵀ = R.map Complex.ofReal := by
  dsimp only; set L := alphaStepL K τ α R; set U₁ := alphaU1 L α
  have hPL := alphaBlockP_mulVec_stepL K τ α R hP
  rw [alphaBlockP_def, Matrix.sub_mulVec, Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec,
    Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.diagonal_transpose,
    ← Matrix.vec_sub, Matrix.vec_inj] at hPL
  have hL : U₁ * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ = alphaStepL K τ α R :=
    alphaU1_mul_alphaScaleDiagC_mul_transpose_fourierMat L hα
  rw [← hL] at hPL
  refine cancel_right_alphaScaleDiagC_mul_transpose_fourierMat hα ?_
  rw [Matrix.sub_mul, Matrix.sub_mul]
  simpa only [Matrix.mul_assoc,
    alphaCirculant_transpose_mul_alphaScaleDiagC_mul_transpose_fourierMat (ℓ := ℓ) hα] using hPL

/-- Exact `O(α)` residual scaling of `U₁` (`paper_revisionI.tex`, line 1234):
`(I + τ K) U₁ - U₁ Σ₁ᵀ - R = α (U₁ e_{ℓ-1} e₀ᵀ)`. -/
theorem alpha_U1_residual {n ℓ : ℕ} [NeZero ℓ] (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    {α : ℝ} (hα : 0 < α) (R : Matrix (Fin n) (Fin ℓ) ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (alphaShiftedBlock K τ ℓ α i)) :
    let U₁ := alphaU1 (alphaStepL K τ α R) α
    (1 + (τ : ℂ) • K.map Complex.ofReal) * U₁ -
        U₁ * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ - R.map Complex.ofReal =
      (α : ℂ) • (U₁ * Matrix.vecMulVec
        (Pi.single (⟨ℓ - 1, Nat.sub_lt (NeZero.pos ℓ) one_pos⟩ : Fin ℓ) (1 : ℂ))
        (Pi.single (0 : Fin ℓ) (1 : ℂ))) := by
  dsimp only; set U₁ := alphaU1 (alphaStepL K τ α R) α
  have hC : ((alphaCirculant ℓ α).map Complex.ofReal)ᵀ = (alphaCirculant ℓ (α : ℂ))ᵀ := by
    congr 1; ext i j; simp only [Matrix.map_apply, alphaCirculant_apply]; split_ifs <;> simp
  rw [alpha_beAllAtOnce_circulant_rankOne (K.map Complex.ofReal) U₁ (τ : ℂ) (α : ℂ), ← hC]
  have hcirc := alpha_U1_circulant_eq K τ hα R hP; dsimp only at hcirc
  rw [add_sub_right_comm, hcirc, sub_self, zero_add]

/-- Exact all-at-once residual for Algorithm 3: for any `x_m` with `r_m = J_{ℓ,α} x_m - b`,
`U = U₁ - α^{1/ℓ} W F⁻ᵀ D_α⁻¹` satisfies `(I + τ K) U - U Σ₁ᵀ - R = - α^{1/ℓ} r_m e₀ᵀ`. -/
theorem alpha_paradiag_residual {n ℓ : ℕ} [NeZero ℓ] (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    {α : ℝ} (hα : 0 < α) (R : Matrix (Fin n) (Fin ℓ) ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (alphaShiftedBlock K τ ℓ α i)) (x_m : Fin n → ℂ) :
    let L := alphaStepL K τ α R
    let r_m := alphaInnerOperator K τ ℓ α *ᵥ x_m - alphaInnerRhs L
    let U := alphaReconU L (alphaStepW K τ ℓ α x_m) α
    (1 + (τ : ℂ) • K.map Complex.ofReal) * U -
        U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ - R.map Complex.ofReal =
      -(Complex.ofReal (α ^ (1 / (ℓ : ℝ))) •
        Matrix.vecMulVec r_m (Pi.single (0 : Fin ℓ) (1 : ℂ))) := by
  dsimp only; set L := alphaStepL K τ α R; set b := alphaInnerRhs L
  set r_m := alphaInnerOperator K τ ℓ α *ᵥ x_m - b
  set W := alphaStepW K τ ℓ α x_m; set U := alphaReconU L W α
  have hMr : paradiagM ℓ n *ᵥ r_m = (Matrix.vecMulVec r_m (Pi.single (0 : Fin ℓ) (1 : ℂ)) *
        alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ).vec := by
    rw [paradiagM_eq_rankOneBlockLift_ones, rankOneBlockLift_mulVec, Matrix.vecMulVec_mul,
      vecMul_single_zero_alphaScaleDiagC, Matrix.vecMulVec_mul,
      vecMul_single_zero_fourierMat_transpose]; rfl
  have hKron : (alphaBlockP K τ ℓ α + Complex.ofReal (α ^ (1 / (ℓ : ℝ))) •
        (paradiagM ℓ n * (paradiagN ℓ n)ᵀ)) *ᵥ (U * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ).vec =
      ((R.map Complex.ofReal - Complex.ofReal (α ^ (1 / (ℓ : ℝ))) •
          Matrix.vecMulVec r_m (Pi.single (0 : Fin ℓ) (1 : ℂ))) *
        alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ).vec := by
    rw [alphaReconU_mul_alphaScaleDiagC_mul_transpose_fourierMat L W hα, Matrix.sub_mul,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
    simp only [Matrix.vec_sub, Matrix.vec_smul, ← hMr, Matrix.add_mulVec, Matrix.mulVec_sub,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_smul (alphaBlockP K τ ℓ α), Matrix.mulVec_smul (paradiagN ℓ n)ᵀ,
      alphaBlockP_mulVec_stepL K τ α R hP, alphaBlockP_mulVec_stepW K τ α x_m hP,
      ← alphaInnerRhs_eq_transpose_paradiagN_mulVec, transpose_paradiagN_mulVec_alphaStepW]
    dsimp only [b, r_m]; simp only [Matrix.mulVec_sub, smul_sub]; abel
  rw [(kronecker_alpha_beAllAtOnce_eq K τ hα U _).mp hKron]; abel

/-- Exactness and uniqueness of Algorithm 3 (`alg:alpha_paradiag`): under block invertibility and
`J_{ℓ,α}` invertibility, for `J_{ℓ,α} x = b`, `U = U₁ - α^{1/ℓ} W F⁻ᵀ D_α⁻¹` is the unique
solution to `(I + τ K) U - U Σ₁ᵀ = R`. -/
theorem alpha_paradiag_exact {n ℓ : ℕ} [NeZero ℓ] (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    {α : ℝ} (hα : 0 < α) (R : Matrix (Fin n) (Fin ℓ) ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (alphaShiftedBlock K τ ℓ α i))
    (hJ : IsUnit (alphaInnerOperator K τ ℓ α)) {x : Fin n → ℂ}
    (hx : alphaInnerOperator K τ ℓ α *ᵥ x = alphaInnerRhs (alphaStepL K τ α R)) :
    let U := alphaReconU (alphaStepL K τ α R) (alphaStepW K τ ℓ α x) α
    ((1 + (τ : ℂ) • K.map Complex.ofReal) * U -
        U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ = R.map Complex.ofReal) ∧
      ∀ U' : Matrix (Fin n) (Fin ℓ) ℂ,
        (1 + (τ : ℂ) • K.map Complex.ofReal) * U' -
            U' * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ = R.map Complex.ofReal →
          U' = U := by
  dsimp only; set U := alphaReconU (alphaStepL K τ α R) (alphaStepW K τ ℓ α x) α
  have hres := alpha_paradiag_residual K τ hα R hP x; dsimp only at hres
  rw [sub_eq_zero.mpr hx, Matrix.zero_vecMulVec, smul_zero, neg_zero] at hres
  have hsol : (1 + (τ : ℂ) • K.map Complex.ofReal) * U -
      U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ = R.map Complex.ofReal :=
    sub_eq_zero.mp hres
  refine ⟨hsol, fun U' hU' ↦ ?_⟩
  have hK : (alphaBlockP K τ ℓ α + Complex.ofReal (α ^ (1 / (ℓ : ℝ))) •
        (paradiagM ℓ n * (paradiagN ℓ n)ᵀ)) *ᵥ (U' * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ).vec =
      (alphaBlockP K τ ℓ α + Complex.ofReal (α ^ (1 / (ℓ : ℝ))) •
        (paradiagM ℓ n * (paradiagN ℓ n)ᵀ)) *ᵥ (U * alphaScaleDiagC ℓ α * (fourierMat ℓ)ᵀ).vec := by
    rw [(kronecker_alpha_beAllAtOnce_eq K τ hα U' (R.map Complex.ofReal)).mpr hU',
      (kronecker_alpha_beAllAtOnce_eq K τ hα U (R.map Complex.ofReal)).mpr hsol]
  have hdet := (alphaBlockP K τ ℓ α + Complex.ofReal (α ^ (1 / (ℓ : ℝ))) •
      (paradiagM ℓ n * (paradiagN ℓ n)ᵀ)).isUnit_iff_isUnit_det.mp
    ((isUnit_alphaBlockP_add_smul_mul_iff K τ α hP).mpr hJ)
  have hvec := congrArg ((alphaBlockP K τ ℓ α + Complex.ofReal (α ^ (1 / (ℓ : ℝ))) •
      (paradiagM ℓ n * (paradiagN ℓ n)ᵀ))⁻¹ *ᵥ ·) hK
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hvec
  exact cancel_right_alphaScaleDiagC_mul_transpose_fourierMat hα (Matrix.vec_inj.mp hvec)

/-- Explicit `U = U₁ + U₂` decomposition (`eq:SMW_U_alpha`, lines 663–675 and 1204–1209). -/
theorem alpha_beAllAtOnce_smw_U {n ℓ : ℕ} [NeZero ℓ] (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    {α : ℝ} (hα : 0 < α) (R : Matrix (Fin n) (Fin ℓ) ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (alphaShiftedBlock K τ ℓ α i))
    (hJ : IsUnit (alphaInnerOperator K τ ℓ α)) {U : Matrix (Fin n) (Fin ℓ) ℂ}
    (hU : (1 + (τ : ℂ) • K.map Complex.ofReal) * U -
        U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ = R.map Complex.ofReal) :
    let L := alphaStepL K τ α R
    let W := alphaStepW K τ ℓ α ((alphaInnerOperator K τ ℓ α)⁻¹ *ᵥ alphaInnerRhs L)
    U = alphaU1 L α + alphaU2 W α := by
  dsimp only; have hx : alphaInnerOperator K τ ℓ α *ᵥ
      ((alphaInnerOperator K τ ℓ α)⁻¹ *ᵥ alphaInnerRhs (alphaStepL K τ α R)) =
      alphaInnerRhs (alphaStepL K τ α R) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((alphaInnerOperator K τ ℓ α).isUnit_iff_isUnit_det.mp hJ), Matrix.one_mulVec]
  rw [(alpha_paradiag_exact K τ hα R hP hJ hx).2 U hU, alphaReconU_eq_alphaU1_add_alphaU2]

/-- Real-valued solution corollary: under `alpha_paradiag_exact`, `U` has zero imaginary part
and `U.map Complex.re` is the unique real solution to `(1 + τ K) U - U Σ₁ᵀ = R`. -/
theorem alpha_paradiag_exact_real {n ℓ : ℕ} [NeZero ℓ] (K : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
    {α : ℝ} (hα : 0 < α) (R : Matrix (Fin n) (Fin ℓ) ℝ)
    (hP : ∀ i : Fin ℓ, IsUnit (alphaShiftedBlock K τ ℓ α i))
    (hJ : IsUnit (alphaInnerOperator K τ ℓ α)) {x : Fin n → ℂ}
    (hx : alphaInnerOperator K τ ℓ α *ᵥ x = alphaInnerRhs (alphaStepL K τ α R)) :
    let U := alphaReconU (alphaStepL K τ α R) (alphaStepW K τ ℓ α x) α
    let Ureal : Matrix (Fin n) (Fin ℓ) ℝ := U.map Complex.re
    U = Ureal.map Complex.ofReal ∧
      ((1 + τ • K) * Ureal - Ureal * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ)ᵀ = R) ∧
      ∀ U' : Matrix (Fin n) (Fin ℓ) ℝ,
        (1 + τ • K) * U' - U' * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ)ᵀ = R →
          U' = Ureal := by
  set U := alphaReconU (alphaStepL K τ α R) (alphaStepW K τ ℓ α x) α
  obtain ⟨hsol, huniq⟩ := alpha_paradiag_exact K τ hα R hP hJ hx
  change (1 + (τ : ℂ) • K.map Complex.ofReal) * U -
      U * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ = R.map Complex.ofReal at hsol
  change ∀ U' : Matrix (Fin n) (Fin ℓ) ℂ, (1 + (τ : ℂ) • K.map Complex.ofReal) * U' -
      U' * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℂ)ᵀ = R.map Complex.ofReal →
    U' = U at huniq
  have hreal : U = (U.map Complex.re).map Complex.ofReal := by
    have hU_conj := huniq (U.map (starRingEnd ℂ)) (by
      ext a j; simpa [Matrix.mul_apply, Matrix.one_apply, TauCeti.superdiagonalShift_apply,
        apply_ite (starRingEnd ℂ)] using congrArg star (congrFun (congrFun hsol a) j))
    ext a j; exact (Complex.conj_eq_iff_re.mp (congrFun (congrFun hU_conj a) j)).symm
  have hre_sol : (1 + τ • K) * U.map Complex.re -
      U.map Complex.re * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ)ᵀ = R := by
    rw [hreal] at hsol; have hmap : ((1 + τ • K) * U.map Complex.re -
        U.map Complex.re * (Matrix.subdiagShift ℓ : Matrix (Fin ℓ) (Fin ℓ) ℝ)ᵀ).map
        Complex.ofReal = R.map Complex.ofReal := by rw [map_ofReal_beOp, hsol]
    ext a j; exact Complex.ofReal_inj.mp (congrFun (congrFun hmap a) j)
  refine ⟨hreal, hre_sol, fun U' hU' ↦ ?_⟩
  have heq := huniq (U'.map Complex.ofReal) (by rw [← map_ofReal_beOp, hU'])
  rw [hreal] at heq; ext a j; exact Complex.ofReal_inj.mp (congrFun (congrFun heq a) j)

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Positive `n = 2, ℓ = 2, α = 1 / 4` witness verifying conditioning `κ₂(F D_{1/4}) = 2`,
block/inner invertibility, exact real reconstruction, and strict nonzero `O(α)` residual of `U₁`.
-/
theorem alpha_paradiag_fin_two_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ (i : ℝ) + 1
    let R := beRhs (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
      (fun (_ _ : Fin 2) ↦ (0 : ℝ)) (1 : ℝ)
    let U₁ := alphaU1 (alphaStepL K 1 (1 / 4) R) (1 / 4)
    (fourierMat 2 * alphaScaleDiagC 2 (1 / 4)).l2CondNumber = 2 ∧
      (∀ i : Fin 2, IsUnit (alphaShiftedBlock K 1 2 (1 / 4) i)) ∧
      IsUnit (alphaInnerOperator K 1 2 (1 / 4)) ∧
      ((1 + (1 : ℂ) • K.map Complex.ofReal) * U₁ -
        U₁ * (Matrix.subdiagShift 2 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ - R.map Complex.ofReal ≠ 0) ∧
      ∃ U : Matrix (Fin 2) (Fin 2) ℝ, U ≠ 0 ∧
        (1 + (1 : ℝ) • K) * U - U * (Matrix.subdiagShift 2 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = R := by
  dsimp only; set K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ (i : ℝ) + 1
  set R := beRhs (fun i : Fin 2 ↦ if i = 0 then 1 else 0) (fun (_ _ : Fin 2) ↦ (0 : ℝ)) (1 : ℝ)
  have hα : (0 : ℝ) < 1 / 4 := by norm_num
  have hsqrt : (1 / 4 : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hcond : (fourierMat 2 * alphaScaleDiagC 2 (1 / 4)).l2CondNumber = 2 := by
    rw [l2CondNumber_fourierMat_mul_alphaScaleDiag hα (by norm_num),
      show 1 / ((2 : ℕ) : ℝ) - 1 = -(1 / ((2 : ℕ) : ℝ)) by norm_num, Real.rpow_neg hα.le, hsqrt]
    norm_num
  have hpi1 : paradiagEig 2 1 = -1 := by
    rw [paradiagEig_def, Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat,
      show -2 * (Real.pi : ℂ) * Complex.I / 2 = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hB (i : Fin 2) : alphaShiftedBlock K 1 2 (1 / 4) i =
      Matrix.diagonal (fun a : Fin 2 ↦ (a : ℂ) + if i = 0 then 3 / 2 else 5 / 2) := by
    ext a b; rw [alphaShiftedBlock_apply, alphaEig_def, hsqrt]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [K, hpi1] <;> norm_num
  have hBinv (i : Fin 2) : (alphaShiftedBlock K 1 2 (1 / 4) i)⁻¹ =
      Matrix.diagonal (fun a : Fin 2 ↦ ((a : ℂ) + if i = 0 then 3 / 2 else 5 / 2)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_; rw [hB i, Matrix.diagonal_mul_diagonal]
    ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp <;> norm_num
  have hP : ∀ i : Fin 2, IsUnit (alphaShiftedBlock K 1 2 (1 / 4) i) := fun i ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, hB i, Matrix.det_diagonal, Fin.prod_univ_two]
    fin_cases i <;> norm_num
  have hJ : IsUnit (alphaInnerOperator K 1 2 (1 / 4)) := by
    have hJ_eq : alphaInnerOperator K 1 2 (1 / 4) = Matrix.diagonal (fun i : Fin 2 ↦
        1 + (1 / 2 : ℂ) * ((2 : ℂ)⁻¹ * ((i : ℂ) + 3 / 2)⁻¹ -
          (2 : ℂ)⁻¹ * ((i : ℂ) + 5 / 2)⁻¹)) := by
      rw [alphaInnerOperator_def, hsqrt, Fin.sum_univ_two, paradiagGamma_def, paradiagGamma_def,
        paradiagEig_zero, hpi1, hBinv 0, hBinv 1]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [Matrix.isUnit_iff_isUnit_det, hJ_eq, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  set L := alphaStepL K 1 (1 / 4) R; set U₁ := alphaU1 L (1 / 4)
  have hU1_ne : (1 + (1 : ℂ) • K.map Complex.ofReal) * U₁ -
      U₁ * (Matrix.subdiagShift 2 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ - R.map Complex.ofReal ≠ 0 := by
    have hres := alpha_U1_residual K 1 hα R hP; have hcirc := alpha_U1_circulant_eq K 1 hα R hP
    change _ = _ at hres; change _ = _ at hcirc
    have hK0 : K 0 0 = 1 ∧ K 0 1 = 0 := by simp [K]
    have hR0 : R 0 0 = 1 ∧ R 0 1 = 0 := by simp [R]
    have h00 := congrFun (congrFun hcirc 0) 0; have h01 := congrFun (congrFun hcirc 0) 1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.transpose_apply, Matrix.map_apply, alphaCirculant_apply,
      Fin.sum_univ_two, hK0.1, hK0.2, hR0.1, hR0.2] at h00 h01
    intro h0; rw [Complex.ofReal_one, h0] at hres
    have hr := congrFun (congrFun hres 0) 0
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_two, smul_eq_mul] at hr
    norm_num at h00 h01 hr; rw [hr] at h00 h01
    have hbot : (1 : ℂ) = 0 := by linear_combination -h00 - 2 * h01
    norm_num at hbot
  have hx : alphaInnerOperator K 1 2 (1 / 4) *ᵥ
      ((alphaInnerOperator K 1 2 (1 / 4))⁻¹ *ᵥ alphaInnerRhs L) = alphaInnerRhs L := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((alphaInnerOperator K 1 2 (1 / 4)).isUnit_iff_isUnit_det.mp hJ), Matrix.one_mulVec]
  obtain ⟨_, hre, _⟩ := alpha_paradiag_exact_real K 1 hα R hP hJ hx
  refine ⟨hcond, hP, hJ, hU1_ne, _, fun h0 ↦ ?_, hre⟩
  rw [h0, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hre
  have hR00 := congrFun (congrFun hre 0) 0; simp [R] at hR00

/-- Sharpness witness at `α = 0`: `alphaScaleDiagC 2 0` is singular (`det = 0`, `¬ IsUnit`), so
`F D_0` is singular and `l2CondNumber` degenerates to `0`. -/
theorem alphaScaleDiagC_fin_two_zero_singular_witness :
    ¬ IsUnit (alphaScaleDiagC 2 0) ∧ (fourierMat 2 * alphaScaleDiagC 2 0).det = 0 ∧
      (fourierMat 2 * alphaScaleDiagC 2 0).l2CondNumber = 0 := by
  have hD : alphaScaleDiagC 2 0 = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hdetD : (alphaScaleDiagC 2 0).det = 0 := by
    rw [hD, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  have hdetF : (fourierMat 2 * alphaScaleDiagC 2 0).det = 0 := by
    rw [Matrix.det_mul, hdetD, mul_zero]
  refine ⟨fun hu ↦ absurd hdetD (isUnit_iff_ne_zero.mp
    ((alphaScaleDiagC 2 0).isUnit_iff_isUnit_det.mp hu)),
    hdetF, Matrix.l2CondNumber_eq_zero_of_det_eq_zero hdetF⟩

end Papers.arxiv_2304_12597
