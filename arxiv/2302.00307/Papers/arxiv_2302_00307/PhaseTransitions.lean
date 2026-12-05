module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wu, "Topological invariant of multilayer
   Haldane models with irregular stackings", arXiv:2302.00307 (v1),
   https://arxiv.org/abs/2302.00307v1, DOI: https://doi.org/10.1088/1361-648X/acdbf6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00307.Models
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Topological Phase Transitions and Large-Coupling Asymptotics

Formalizes Sections 4 and 5 of `arXiv:2302.00307v1` under standard Lean axioms:
1. Bilayer AA-stacked Haldane Hamiltonian, its unitary block-diagonalization via
   `S = (1 / √2) (I - i σ₂) ⊗ I`, exact dispersion `± t ± √(h₁² + h₂² + h₃²)`, and band-closing
   locus `|t| = √(h₁² + h₂² + h₃²)`.
2. Bilayer `αβ&βα`-stacked Haldane Hamiltonian, its quartic characteristic polynomial and spectrum,
   the gap-closing conditions `u v = h₁² - h₂²`, `h₁ h₂ = 0`, `h₃ = 0`, and the Wilson fermion
   topological phase diagram across `(m, u, v)`.
3. Large-interlayer-hopping asymptotic gap closing: the effective `2 × 2` ABC chiral Hamiltonian
   `H_{J_i}` with eigenvalue magnitude `√(h₁² + h₂²)^J / t_⊥^(J - 1) → 0` (`J ≥ 2`) as
   `t_⊥ → ∞`, and explicit normalized low-energy states showing
   `‖ℍ^G_n(t_⊥) ψ‖ ≤ (h₁² + h₂²) / t_⊥` for every `n ≥ 2` and every irregular stacking sequence.

## Main declarations

* `aaBilayerHaldane`, `aaBilayerHaldane_eq_kronecker`, `aaSimilarityMatrix`,
  `conjTranspose_mul_aaBilayerHaldane_mul_aaSimilarityMatrix`, `det_aaBilayerHaldane_sub_smul_one`,
  `mem_spectrum_real_aaBilayerHaldane_iff`, `zero_mem_spectrum_real_aaBilayerHaldane_iff`:
  AA-stacked bilayer Haldane Hamiltonian, block-diagonalization, and gap-closing locus.
* `abbaBilayerHaldane`, `abbaBilayerHaldane_eq_kronecker`, `abbaBilayerHaldane_u_zero`,
  `abbaBilayerHaldane_v_zero`, `det_abbaBilayerHaldane_sub_smul_one`,
  `mem_spectrum_real_abbaBilayerHaldane_iff`, `abbaDiscriminant`, `abbaDiscriminant_eq`,
  `zero_mem_spectrum_real_abbaBilayerHaldane_iff`: `αβ&βα`-stacked bilayer Haldane model.
* `wilsonFermion`, `exists_wilson_abba_gap_close_iff`, `wilson_abba_gapped_topological_region`,
  `wilson_abba_gapped_topological_region_one`: Wilson fermion realization and phase boundaries.
* `abcEffectiveHam`, `mem_spectrum_real_abcEffectiveHam_iff`,
  `tendsto_abcEffectiveEigenvalue_atTop`, `exists_unit_vec_multilayerGraphene_norm_le`:
  large-`t_⊥` effective ABC eigenvalues and general irregular-stacking asymptotic gap closing.

## Source correspondence

* , : `aaBilayerHaldane`, `aaBilayerHaldane_eq_kronecker`,
  `aaSimilarityMatrix`, `conjTranspose_mul_aaBilayerHaldane_mul_aaSimilarityMatrix`,
  `mem_spectrum_real_aaBilayerHaldane_iff`, `zero_mem_spectrum_real_aaBilayerHaldane_iff`.
* , , , , :
  `abbaBilayerHaldane`, `abbaBilayerHaldane_eq_kronecker`, `abbaBilayerHaldane_u_zero`,
  `abbaBilayerHaldane_v_zero`, `det_abbaBilayerHaldane_sub_smul_one`,
  `mem_spectrum_real_abbaBilayerHaldane_iff`, `abbaDiscriminant_eq`,
  `zero_mem_spectrum_real_abbaBilayerHaldane_iff`, `wilsonFermion`,
  `exists_wilson_abba_gap_close_iff`, `wilson_abba_gapped_topological_region`.
* , : `abcEffectiveHam`, `mem_spectrum_real_abcEffectiveHam_iff`,
  `tendsto_abcEffectiveEigenvalue_atTop`, `exists_unit_vec_multilayerGraphene_norm_le`.

## Formalization Notes

* In  (compiled Eq. (48)), `S H^2_{AA} S⁻¹` with `S = (1 / √2) (I - i σ₂) ⊗ I` produces
  `diag(H_1 - t I, H_1 + t I)` rather than `diag(H_1 + t I, H_1 - t I)`, whereas
  `S⁻¹ H^2_{AA} S = Sᴴ H^2_{AA} S = diag(H_1 + t I, H_1 - t I)`.
* In  (compiled Eq. (63)), the large-coupling limit is `t_⊥ → ∞` (not `t_⊥ → 0`).
-/

public section

namespace Papers.arxiv_2302_00307

open Complex Filter Matrix
open scoped BigOperators Kronecker Matrix Topology

/-! ### 1. Bilayer AA-Stacked Haldane Model (Section 4.1) -/

/-- Bilayer AA-stacked Haldane Hamiltonian `H^2_{AA}` with uniform interlayer hopping `t • I₂`. -/
def aaBilayerHaldane (h₁ h₂ h₃ t : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  multilayerHaldane 2 h₁ h₂ h₃ (fun _ ↦ (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem aaBilayerHaldane_def (h₁ h₂ h₃ t : ℝ) :
    aaBilayerHaldane h₁ h₂ h₃ t =
      multilayerHaldane 2 h₁ h₂ h₃ (fun _ ↦ (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rfl

theorem isHermitian_aaBilayerHaldane (h₁ h₂ h₃ t : ℝ) :
    (aaBilayerHaldane h₁ h₂ h₃ t).IsHermitian := by
  refine isHermitian_multilayerHaldane h₁ h₂ h₃ fun _ ↦ ?_
  ext a b; fin_cases a <;> fin_cases b <;> simp

private lemma tridiagUnit_two_eq_sigma1 : tridiagUnit ℂ 2 = sigma1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.tridiagUnit_apply]

/-- Kronecker decomposition `H^2_{AA} = ∑_{i=1}^3 h_i (I₂ ⊗ σ_i) + t (σ₁ ⊗ I₂)`. -/
theorem aaBilayerHaldane_eq_kronecker (h₁ h₂ h₃ t : ℝ) :
    aaBilayerHaldane h₁ h₂ h₃ t =
      (h₁ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ sigma1) +
        (h₂ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ sigma2) +
        (h₃ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ sigma3) +
        (t : ℂ) • (sigma1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [aaBilayerHaldane_def, multilayerHaldane_eq_sum_sigma_add, tridiagHoppingMatrix_const_one,
    tridiagUnit_two_eq_sigma1, Matrix.smul_kronecker]

/-- Unitary similarity transformation `S = (1 / √2) (I₂ - i σ₂) ⊗ I₂` block-diagonalizing
`H^2_{AA}`. -/
noncomputable def aaSimilarityMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - I • sigma2)) ⊗ₖ
    (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem aaSimilarityMatrix_def :
    aaSimilarityMatrix =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - I • sigma2)) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rfl

private noncomputable def aaLeftUnit : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • !![(1 : ℂ), -1; 1, 1]

private lemma aaLeftUnit_eq :
    aaLeftUnit = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - I • sigma2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aaLeftUnit, sigma2_apply]

private lemma kronecker_conjTranspose {m n p q : Type*}
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.conjTranspose_apply]

private lemma complex_sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma complex_sqrt2_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

private lemma aaLeftUnit_mul_conjTranspose : aaLeftUnit * aaLeftUnitᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [aaLeftUnit, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, Complex.star_def,
      map_mul, map_inv₀, map_neg, map_one, Complex.conj_ofReal];
     field_simp [complex_sqrt2_ne_zero];
     first | linear_combination complex_sqrt2_sq | linear_combination -complex_sqrt2_sq | ring)

private lemma conjTranspose_mul_aaLeftUnit : aaLeftUnitᴴ * aaLeftUnit = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [aaLeftUnit, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, Complex.star_def,
      map_mul, map_inv₀, map_neg, map_one, Complex.conj_ofReal];
     field_simp [complex_sqrt2_ne_zero];
     first | linear_combination complex_sqrt2_sq | linear_combination -complex_sqrt2_sq | ring)

/-- Right unitarity `S * Sᴴ = 1` of `aaSimilarityMatrix`. -/
theorem aaSimilarityMatrix_mul_conjTranspose :
    aaSimilarityMatrix * aaSimilarityMatrixᴴ = 1 := by
  rw [aaSimilarityMatrix_def, ← aaLeftUnit_eq, kronecker_conjTranspose, ← Matrix.mul_kronecker_mul,
    aaLeftUnit_mul_conjTranspose, Matrix.conjTranspose_one, one_mul, Matrix.one_kronecker_one]

/-- Left unitarity `Sᴴ * S = 1` of `aaSimilarityMatrix`. -/
theorem conjTranspose_mul_aaSimilarityMatrix :
    aaSimilarityMatrixᴴ * aaSimilarityMatrix = 1 := by
  rw [aaSimilarityMatrix_def, ← aaLeftUnit_eq, kronecker_conjTranspose, ← Matrix.mul_kronecker_mul,
    conjTranspose_mul_aaLeftUnit, Matrix.conjTranspose_one, one_mul, Matrix.one_kronecker_one]

/-- `aaSimilarityMatrix` is invertible (`IsUnit`), with inverse `aaSimilarityMatrixᴴ`. -/
theorem aaSimilarityMatrix_isUnit : IsUnit aaSimilarityMatrix :=
  ⟨⟨aaSimilarityMatrix, aaSimilarityMatrixᴴ, aaSimilarityMatrix_mul_conjTranspose,
    conjTranspose_mul_aaSimilarityMatrix⟩, rfl⟩

/-- Explicit inverse `S⁻¹ = Sᴴ` of `aaSimilarityMatrix`. -/
theorem inv_aaSimilarityMatrix : aaSimilarityMatrix⁻¹ = aaSimilarityMatrixᴴ :=
  Matrix.inv_eq_right_inv aaSimilarityMatrix_mul_conjTranspose

private lemma conjTranspose_aaLeftUnit_mul_sigma1_mul_aaLeftUnit :
    aaLeftUnitᴴ * sigma1 * aaLeftUnit = sigma3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [aaLeftUnit, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      sigma1_apply, sigma3_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, Complex.star_def, map_mul, map_inv₀, map_neg, map_one, Complex.conj_ofReal];
     field_simp [complex_sqrt2_ne_zero];
     first | linear_combination complex_sqrt2_sq | linear_combination -complex_sqrt2_sq | ring)

private lemma aaLeftUnit_mul_sigma1_mul_conjTranspose :
    aaLeftUnit * sigma1 * aaLeftUnitᴴ = -sigma3 := by
  rw [sigma1_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [aaLeftUnit, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      sigma3_apply, Matrix.neg_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, Complex.star_def, map_mul, map_inv₀, map_neg, map_one, Complex.conj_ofReal];
     field_simp [complex_sqrt2_ne_zero];
     first | linear_combination complex_sqrt2_sq | linear_combination -complex_sqrt2_sq | ring)

private lemma sigma3_kronecker_one_eq_blockDiagLayers (t : ℂ) :
    (t • sigma3) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      blockDiagLayers
        ![t • (1 : Matrix (Fin 2) (Fin 2) ℂ), -t • (1 : Matrix (Fin 2) (Fin 2) ℂ)] := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp

/-- Exact block-diagonalization `Sᴴ H^2_{AA} S = diag(H_1 + t I₂, H_1 - t I₂)`. -/
theorem conjTranspose_mul_aaBilayerHaldane_mul_aaSimilarityMatrix (h₁ h₂ h₃ t : ℝ) :
    aaSimilarityMatrixᴴ * aaBilayerHaldane h₁ h₂ h₃ t * aaSimilarityMatrix =
      blockDiagLayers ![monolayerHaldane h₁ h₂ h₃ + (t : ℂ) • 1,
        monolayerHaldane h₁ h₂ h₃ - (t : ℂ) • 1] := by
  rw [aaBilayerHaldane_eq_kronecker, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
    Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]
  have hcomm (M : Matrix (Fin 2) (Fin 2) ℂ) :
      aaSimilarityMatrixᴴ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * aaSimilarityMatrix =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M := by
    rw [aaSimilarityMatrix_def, ← aaLeftUnit_eq, kronecker_conjTranspose,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
      one_mul, mul_one, conjTranspose_mul_aaLeftUnit, mul_one]
  have hhop :
      aaSimilarityMatrixᴴ * ((t : ℂ) • (sigma1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) *
        aaSimilarityMatrix =
        ((t : ℂ) • sigma3) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, aaSimilarityMatrix_def, ← aaLeftUnit_eq,
      kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, one_mul, one_mul,
      conjTranspose_aaLeftUnit_mul_sigma1_mul_aaLeftUnit, Matrix.smul_kronecker]
  rw [Matrix.mul_smul, Matrix.smul_mul, hcomm,
    Matrix.mul_smul, Matrix.smul_mul, hcomm,
    Matrix.mul_smul, Matrix.smul_mul, hcomm, hhop,
    ← Matrix.kronecker_smul, ← Matrix.kronecker_smul, ← Matrix.kronecker_smul,
    ← Matrix.kronecker_add, ← Matrix.kronecker_add, ← monolayerHaldane_eq_smul_sigma,
    ← blockDiagLayers_const, sigma3_kronecker_one_eq_blockDiagLayers, ← blockDiagLayers_add]
  congr 1; funext i; fin_cases i <;> simp [sub_eq_add_neg]

/-- Reversed similarity conjugation `S H^2_{AA} Sᴴ = diag(H_1 - t I₂, H_1 + t I₂)`. -/
theorem aaSimilarityMatrix_mul_aaBilayerHaldane_mul_conjTranspose (h₁ h₂ h₃ t : ℝ) :
    aaSimilarityMatrix * aaBilayerHaldane h₁ h₂ h₃ t * aaSimilarityMatrixᴴ =
      blockDiagLayers ![monolayerHaldane h₁ h₂ h₃ - (t : ℂ) • 1,
        monolayerHaldane h₁ h₂ h₃ + (t : ℂ) • 1] := by
  rw [aaBilayerHaldane_eq_kronecker, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
    Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]
  have hcomm (M : Matrix (Fin 2) (Fin 2) ℂ) :
      aaSimilarityMatrix * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M) * aaSimilarityMatrixᴴ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M := by
    rw [aaSimilarityMatrix_def, ← aaLeftUnit_eq, kronecker_conjTranspose,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
      one_mul, mul_one, aaLeftUnit_mul_conjTranspose, mul_one]
  have hhop :
      aaSimilarityMatrix * ((t : ℂ) • (sigma1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) *
        aaSimilarityMatrixᴴ =
        ((-(t : ℂ)) • sigma3) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, aaSimilarityMatrix_def, ← aaLeftUnit_eq,
      kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, one_mul, one_mul,
      aaLeftUnit_mul_sigma1_mul_conjTranspose, ← Matrix.smul_kronecker, smul_neg, ← neg_smul]
  rw [Matrix.mul_smul, Matrix.smul_mul, hcomm,
    Matrix.mul_smul, Matrix.smul_mul, hcomm,
    Matrix.mul_smul, Matrix.smul_mul, hcomm, hhop,
    ← Matrix.kronecker_smul, ← Matrix.kronecker_smul, ← Matrix.kronecker_smul,
    ← Matrix.kronecker_add, ← Matrix.kronecker_add, ← monolayerHaldane_eq_smul_sigma,
    ← blockDiagLayers_const, sigma3_kronecker_one_eq_blockDiagLayers, ← blockDiagLayers_add]
  congr 1; funext i; fin_cases i <;> simp [sub_eq_add_neg]

private lemma det_blockDiagLayers_two (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (blockDiagLayers ![A, B]).det = A.det * B.det := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2 :=
    { toFun := fun | Sum.inl a => (0, a) | Sum.inr a => (1, a)
      invFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      left_inv := fun x => by rcases x with a | a <;> simp
      right_inv := fun ⟨i, a⟩ => by fin_cases i <;> simp }
  have hsub : (blockDiagLayers ![A, B]).submatrix e e = Matrix.fromBlocks A 0 0 B := by
    ext (a | a) (b | b) <;> simp [e]
  rw [← Matrix.det_submatrix_equiv_self e (blockDiagLayers ![A, B]), hsub,
    Matrix.det_fromBlocks_zero₁₂]

private lemma det_monolayerHaldane_add_smul_one (h₁ h₂ h₃ c : ℝ) :
    (monolayerHaldane h₁ h₂ h₃ + (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (((c ^ 2 - (h₁ ^ 2 + h₂ ^ 2 + h₃ ^ 2) : ℝ)) : ℂ) := by
  rw [monolayerHaldane_eq, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
    zero_ne_one, one_ne_zero]
  push_cast
  linear_combination ((h₂ : ℂ) ^ 2) * Complex.I_sq

/-- Exact characteristic polynomial of the AA-stacked bilayer Haldane Hamiltonian. -/
theorem det_aaBilayerHaldane_sub_smul_one (h₁ h₂ h₃ t E : ℝ) :
    (aaBilayerHaldane h₁ h₂ h₃ t - (E : ℂ) • 1).det =
      (((E - t) ^ 2 - (h₁ ^ 2 + h₂ ^ 2 + h₃ ^ 2) : ℝ) : ℂ) *
        (((E + t) ^ 2 - (h₁ ^ 2 + h₂ ^ 2 + h₃ ^ 2) : ℝ) : ℂ) := by
  have hdet_unit : aaSimilarityMatrixᴴ.det * aaSimilarityMatrix.det = 1 := by
    rw [← Matrix.det_mul, conjTranspose_mul_aaSimilarityMatrix, Matrix.det_one]
  have hnegE : -((E : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) =
      blockDiagLayers (fun _ : Fin 2 ↦ (-E : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij; by_cases hab : a = b <;> simp [hab]
    · simp [hij]
  have hconj :
      aaSimilarityMatrixᴴ * (aaBilayerHaldane h₁ h₂ h₃ t - (E : ℂ) • 1) * aaSimilarityMatrix =
        blockDiagLayers ![monolayerHaldane h₁ h₂ h₃ + ((t - E : ℝ) : ℂ) • 1,
          monolayerHaldane h₁ h₂ h₃ + ((-t - E : ℝ) : ℂ) • 1] := by
    rw [Matrix.mul_sub, Matrix.sub_mul,
      conjTranspose_mul_aaBilayerHaldane_mul_aaSimilarityMatrix, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, conjTranspose_mul_aaSimilarityMatrix,
      sub_eq_add_neg, hnegE, ← blockDiagLayers_add]
    congr 1; funext i; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_sub, Complex.ofReal_neg];
       module)
  have hdet :
      (aaSimilarityMatrixᴴ * (aaBilayerHaldane h₁ h₂ h₃ t - (E : ℂ) • 1) *
        aaSimilarityMatrix).det = (aaBilayerHaldane h₁ h₂ h₃ t - (E : ℂ) • 1).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    calc
      aaSimilarityMatrixᴴ.det * (aaBilayerHaldane h₁ h₂ h₃ t - (E : ℂ) • 1).det *
          aaSimilarityMatrix.det =
        (aaSimilarityMatrixᴴ.det * aaSimilarityMatrix.det) *
          (aaBilayerHaldane h₁ h₂ h₃ t - (E : ℂ) • 1).det := by ring
      _ = (aaBilayerHaldane h₁ h₂ h₃ t - (E : ℂ) • 1).det := by rw [hdet_unit, one_mul]
  rw [← hdet, hconj, det_blockDiagLayers_two, det_monolayerHaldane_add_smul_one,
    det_monolayerHaldane_add_smul_one]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- Exact four-band dispersion `E = ± t ± √(h₁² + h₂² + h₃²)` of `aaBilayerHaldane`. -/
theorem mem_spectrum_real_aaBilayerHaldane_iff (h₁ h₂ h₃ t E : ℝ) :
    E ∈ spectrum ℝ (aaBilayerHaldane h₁ h₂ h₃ t) ↔
      ∃ (s₁ s₂ : ℝ), (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        E = s₁ * t + s₂ * Real.sqrt (h₁ ^ 2 + h₂ ^ 2 + h₃ ^ 2) := by
  rw [mem_spectrum_real_iff_det_sub_eq_zero, det_aaBilayerHaldane_sub_smul_one, mul_eq_zero]
  simp only [Complex.ofReal_eq_zero, sub_eq_zero]
  set R : ℝ := Real.sqrt (h₁ ^ 2 + h₂ ^ 2 + h₃ ^ 2)
  have hsq : h₁ ^ 2 + h₂ ^ 2 + h₃ ^ 2 = R ^ 2 := (Real.sq_sqrt (by positivity)).symm
  rw [hsq, sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro ((h | h) | (h | h))
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by linarith⟩
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by linarith⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by linarith⟩
    · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by linarith⟩
  · rintro ⟨s₁, s₂, rfl | rfl, rfl | rfl, rfl⟩
    · left; left; ring
    · left; right; ring
    · right; left; ring
    · right; right; ring

/-- Exact band-closing condition `|t| = √(h₁² + h₂² + h₃²)` for `aaBilayerHaldane`. -/
theorem zero_mem_spectrum_real_aaBilayerHaldane_iff (h₁ h₂ h₃ t : ℝ) :
    0 ∈ spectrum ℝ (aaBilayerHaldane h₁ h₂ h₃ t) ↔ |t| = Real.sqrt (h₁ ^ 2 + h₂ ^ 2 + h₃ ^ 2) := by
  rw [mem_spectrum_real_aaBilayerHaldane_iff]
  have hr : 0 ≤ Real.sqrt (h₁ ^ 2 + h₂ ^ 2 + h₃ ^ 2) := Real.sqrt_nonneg _
  constructor
  · rintro ⟨s₁, s₂, rfl | rfl, rfl | rfl, hE⟩
    · have : t = -Real.sqrt (h₁ ^ 2 + h₂ ^ 2 + h₃ ^ 2) := by linarith
      rw [this, abs_neg, abs_of_nonneg hr]
    · have : t = Real.sqrt (h₁ ^ 2 + h₂ ^ 2 + h₃ ^ 2) := by linarith
      rw [this, abs_of_nonneg hr]
    · have : t = Real.sqrt (h₁ ^ 2 + h₂ ^ 2 + h₃ ^ 2) := by linarith
      rw [this, abs_of_nonneg hr]
    · have : t = -Real.sqrt (h₁ ^ 2 + h₂ ^ 2 + h₃ ^ 2) := by linarith
      rw [this, abs_neg, abs_of_nonneg hr]
  · intro habs
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht] at habs
      exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by linarith⟩
    · rw [abs_of_neg ht] at habs
      exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by linarith⟩

/-! ### 2. Bilayer `αβ&βα`-Stacked Haldane Model & Wilson Fermion (Section 4.2) -/

/-- Bilayer `αβ&βα`-stacked Haldane Hamiltonian `H^2_{αβ&βα}` with simultaneous `α → β` (`u`)
and `β → α` (`v`) interlayer hoppings. -/
def abbaBilayerHaldane (h₁ h₂ h₃ u v : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  multilayerHaldane 2 h₁ h₂ h₃ (fun _ ↦ interlayerHopping (u : ℂ) (v : ℂ))

theorem abbaBilayerHaldane_def (h₁ h₂ h₃ u v : ℝ) :
    abbaBilayerHaldane h₁ h₂ h₃ u v =
      multilayerHaldane 2 h₁ h₂ h₃ (fun _ ↦ interlayerHopping (u : ℂ) (v : ℂ)) := by
  rfl

theorem isHermitian_abbaBilayerHaldane (h₁ h₂ h₃ u v : ℝ) :
    (abbaBilayerHaldane h₁ h₂ h₃ u v).IsHermitian := by
  refine isHermitian_multilayerHaldane h₁ h₂ h₃ fun _ ↦ ?_
  ext a b; fin_cases a <;> fin_cases b <;> simp [interlayerHopping_def]

/-- Kronecker expansion `H^2_{αβ&βα} = ∑ h_i (I₂ ⊗ σ_i) + ((u+v)/2)(σ₁ ⊗ σ₁) + ((u-v)/2)(σ₂ ⊗ σ₂)`.
-/
theorem abbaBilayerHaldane_eq_kronecker (h₁ h₂ h₃ u v : ℝ) :
    let t₁ := (u + v) / 2
    let t₂ := (u - v) / 2
    abbaBilayerHaldane h₁ h₂ h₃ u v =
      (h₁ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ sigma1) +
        (h₂ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ sigma2) +
        (h₃ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ sigma3) +
        (t₁ : ℂ) • (sigma1 ⊗ₖ sigma1) +
        (t₂ : ℂ) • (sigma2 ⊗ₖ sigma2) := by
  dsimp only
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp only [abbaBilayerHaldane_def, multilayerHaldane_eq_sum_sigma_add,
      tridiagHoppingMatrix_apply, interlayerHopping_def,
      Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, sigma1_apply, sigma2_apply, sigma3_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, Fin.isValue,
      Complex.coe_smul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_ofNat, smul_eq_mul, ↓reduceDIte, ↓reduceIte,
      zero_ne_one, one_ne_zero, Nat.reduceAdd, Nat.reduceEqDiff, one_mul, mul_zero, zero_mul,
      add_zero, zero_add, Complex.I_mul_I, neg_mul, mul_neg, neg_neg] <;> ring

/-- Reduction of `abbaBilayerHaldane` at `u = 0` to chiral `βα` bilayer stacking. -/
theorem abbaBilayerHaldane_u_zero (h₁ h₂ h₃ v : ℝ) :
    abbaBilayerHaldane h₁ h₂ h₃ 0 v =
      multilayerHaldane 2 h₁ h₂ h₃ (fun _ ↦ stackingHopping false (v : ℂ)) := by
  rw [abbaBilayerHaldane_def]; congr 1; funext _; simp [stackingHopping_def]

/-- Reduction of `abbaBilayerHaldane` at `v = 0` to chiral `αβ` bilayer stacking. -/
theorem abbaBilayerHaldane_v_zero (h₁ h₂ h₃ u : ℝ) :
    abbaBilayerHaldane h₁ h₂ h₃ u 0 =
      multilayerHaldane 2 h₁ h₂ h₃ (fun _ ↦ stackingHopping true (u : ℂ)) := by
  rw [abbaBilayerHaldane_def]; congr 1; funext _; simp [stackingHopping_def]

private lemma det_fromBlocks_antidiag (A : Matrix (Fin 2) (Fin 2) ℂ) (u v : ℂ) :
    (Matrix.fromBlocks A !![0, v; u, 0] !![0, u; v, 0] A).det =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 -
        (u ^ 2 + v ^ 2) * (A 0 0 * A 1 1) +
        u ^ 2 * v ^ 2 - u * v * (A 0 1 ^ 2 + A 1 0 ^ 2) := by
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]
      invFun := fun | Sum.inl a => a.castAdd 2 | Sum.inr a => a.natAdd 2
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by rcases x with a | a <;> fin_cases a <;> rfl }
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    (Matrix.fromBlocks A !![0, v; u, 0] !![0, u; v, 0] A).submatrix e e
  have hM : (Matrix.fromBlocks A !![0, v; u, 0] !![0, u; v, 0] A).det = M.det :=
    (Matrix.det_submatrix_equiv_self e _).symm
  rw [hM, Matrix.det_succ_row_zero]
  simp only [M, e, Equiv.coe_fn_mk, Fin.sum_univ_four, Fin.isValue, Matrix.submatrix_apply,
    Matrix.det_fin_three, Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  simp only [Fin.succAbove, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.fromBlocks_apply₁₁]
  norm_num
  ring

/-- Exact quartic characteristic polynomial of `abbaBilayerHaldane`. -/
theorem det_abbaBilayerHaldane_sub_smul_one (h₁ h₂ h₃ u v E : ℝ) :
    let t₁ := (u + v) / 2
    let t₂ := (u - v) / 2
    (abbaBilayerHaldane h₁ h₂ h₃ u v - (E : ℂ) • 1).det =
      (((E ^ 2 - (h₃ ^ 2 + h₁ ^ 2 + h₂ ^ 2 + t₁ ^ 2 + t₂ ^ 2)) ^ 2 -
        4 * (h₁ ^ 2 * t₁ ^ 2 + h₂ ^ 2 * t₂ ^ 2 + t₁ ^ 2 * t₂ ^ 2) : ℝ) : ℂ) := by
  dsimp only
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2 :=
    { toFun := fun | Sum.inl a => (0, a) | Sum.inr a => (1, a)
      invFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      left_inv := fun x => by rcases x with a | a <;> simp
      right_inv := fun ⟨i, a⟩ => by fin_cases i <;> simp }
  let A : Matrix (Fin 2) (Fin 2) ℂ := monolayerHaldane h₁ h₂ h₃ - (E : ℂ) • 1
  have hsub : (abbaBilayerHaldane h₁ h₂ h₃ u v - (E : ℂ) • 1).submatrix e e =
      Matrix.fromBlocks A !![0, (v : ℂ); (u : ℂ), 0] !![0, (u : ℂ); (v : ℂ), 0] A := by
    ext (a | a) (b | b) <;>
      (fin_cases a <;> fin_cases b <;>
        simp [e, A, abbaBilayerHaldane_def, multilayerHaldane_def,
          multilayerHaldaneGen_def, multilayerBlockHam_apply, blockDiagLayers_apply,
          tridiagHoppingMatrix_apply, monolayerHaldane_eq, interlayerHopping_def])
  rw [← Matrix.det_submatrix_equiv_self e (abbaBilayerHaldane h₁ h₂ h₃ u v - (E : ℂ) • 1),
    hsub, det_fromBlocks_antidiag]
  dsimp only [A]
  simp only [Matrix.sub_apply, monolayerHaldane_eq, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero]
  push_cast
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI4 : (I : ℂ) ^ 4 = 1 := by linear_combination ((I : ℂ) ^ 2 - 1) * hI2
  linear_combination
    (2 * ((h₂ : ℂ) ^ 2 * ((E : ℂ) ^ 2 - (h₁ : ℂ) ^ 2 - (h₃ : ℂ) ^ 2)) -
      2 * (h₂ : ℂ) ^ 2 * (u : ℂ) * (v : ℂ)) * hI2 +
    (h₂ : ℂ) ^ 4 * hI4

/-- Exact four-band spectrum of `abbaBilayerHaldane`. -/
theorem mem_spectrum_real_abbaBilayerHaldane_iff (h₁ h₂ h₃ u v E : ℝ) :
    let t₁ := (u + v) / 2
    let t₂ := (u - v) / 2
    let R := Real.sqrt (h₁ ^ 2 * t₁ ^ 2 + h₂ ^ 2 * t₂ ^ 2 + t₁ ^ 2 * t₂ ^ 2)
    E ∈ spectrum ℝ (abbaBilayerHaldane h₁ h₂ h₃ u v) ↔
      (E ^ 2 = h₃ ^ 2 + h₁ ^ 2 + h₂ ^ 2 + t₁ ^ 2 + t₂ ^ 2 + 2 * R ∨
        E ^ 2 = h₃ ^ 2 + h₁ ^ 2 + h₂ ^ 2 + t₁ ^ 2 + t₂ ^ 2 - 2 * R) := by
  dsimp only
  rw [mem_spectrum_real_iff_det_sub_eq_zero, det_abbaBilayerHaldane_sub_smul_one,
    Complex.ofReal_eq_zero, sub_eq_zero]
  set R : ℝ := Real.sqrt (h₁ ^ 2 * ((u + v) / 2) ^ 2 + h₂ ^ 2 * ((u - v) / 2) ^ 2 +
    ((u + v) / 2) ^ 2 * ((u - v) / 2) ^ 2)
  have h4R : 4 * (h₁ ^ 2 * ((u + v) / 2) ^ 2 + h₂ ^ 2 * ((u - v) / 2) ^ 2 +
      ((u + v) / 2) ^ 2 * ((u - v) / 2) ^ 2) = (2 * R) ^ 2 := by
    have hsq : R ^ 2 = h₁ ^ 2 * ((u + v) / 2) ^ 2 + h₂ ^ 2 * ((u - v) / 2) ^ 2 +
        ((u + v) / 2) ^ 2 * ((u - v) / 2) ^ 2 := Real.sq_sqrt (by positivity)
    linarith [show (2 * R) ^ 2 = 4 * R ^ 2 by ring]
  rw [h4R, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> (rintro (h | h) <;> [left; right] <;> linarith)

/-- Discriminant function `f(h₁, h₂, t₁, t₂)` governing zero-energy modes of
`abbaBilayerHaldane`. -/
noncomputable def abbaDiscriminant (h₁ h₂ u v : ℝ) : ℝ :=
  let t₁ := (u + v) / 2
  let t₂ := (u - v) / 2
  (h₁ ^ 2 + h₂ ^ 2 + t₁ ^ 2 + t₂ ^ 2) ^ 2 -
    4 * (h₁ ^ 2 * t₁ ^ 2 + h₂ ^ 2 * t₂ ^ 2 + t₁ ^ 2 * t₂ ^ 2)

/-- Sum-of-squares identity `f = (h₁² - h₂² - t₁² + t₂²)² + 4 h₁² h₂²`. -/
theorem abbaDiscriminant_eq (h₁ h₂ u v : ℝ) :
    let t₁ := (u + v) / 2
    let t₂ := (u - v) / 2
    abbaDiscriminant h₁ h₂ u v =
      (h₁ ^ 2 - h₂ ^ 2 - t₁ ^ 2 + t₂ ^ 2) ^ 2 + 4 * h₁ ^ 2 * h₂ ^ 2 := by
  dsimp only [abbaDiscriminant]; ring

/-- Exact gap-closing condition `u v = h₁² - h₂² ∧ h₁ h₂ = 0 ∧ h₃ = 0` for
`abbaBilayerHaldane`. -/
theorem zero_mem_spectrum_real_abbaBilayerHaldane_iff (h₁ h₂ h₃ u v : ℝ) :
    0 ∈ spectrum ℝ (abbaBilayerHaldane h₁ h₂ h₃ u v) ↔
      u * v = h₁ ^ 2 - h₂ ^ 2 ∧ h₁ * h₂ = 0 ∧ h₃ = 0 := by
  have hspec := mem_spectrum_real_abbaBilayerHaldane_iff h₁ h₂ h₃ u v 0
  dsimp only at hspec
  rw [hspec]
  set t₁ : ℝ := (u + v) / 2
  set t₂ : ℝ := (u - v) / 2
  set A : ℝ := h₁ ^ 2 + h₂ ^ 2 + t₁ ^ 2 + t₂ ^ 2
  set Q : ℝ := h₁ ^ 2 * t₁ ^ 2 + h₂ ^ 2 * t₂ ^ 2 + t₁ ^ 2 * t₂ ^ 2
  set R : ℝ := Real.sqrt Q
  have hA : 0 ≤ A := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg Q
  have hR2 : R ^ 2 = Q := Real.sq_sqrt hQ
  have hdisc : A ^ 2 - 4 * Q = (h₁ ^ 2 - h₂ ^ 2 - u * v) ^ 2 + 4 * h₁ ^ 2 * h₂ ^ 2 := by
    dsimp only [A, Q, t₁, t₂]; ring
  constructor
  · rintro (hplus | hminus)
    · have hh3 : h₃ = 0 := by nlinarith
      have hA0 : A = 0 := by nlinarith
      have hR0 : R = 0 := by nlinarith
      have hQ0 : Q = 0 := by nlinarith
      have hsum : (h₁ ^ 2 - h₂ ^ 2 - u * v) ^ 2 + 4 * h₁ ^ 2 * h₂ ^ 2 = 0 := by nlinarith
      have h12 : h₁ * h₂ = 0 := by
        have hpos1 : 0 ≤ (h₁ ^ 2 - h₂ ^ 2 - u * v) ^ 2 := by positivity
        have hpos2 : 0 ≤ 4 * h₁ ^ 2 * h₂ ^ 2 := by positivity
        have hsq : (2 * (h₁ * h₂)) ^ 2 = 0 := by
          linarith [show (2 * (h₁ * h₂)) ^ 2 = 4 * h₁ ^ 2 * h₂ ^ 2 by ring]
        have h2 : 2 * (h₁ * h₂) = 0 := sq_eq_zero_iff.mp hsq
        linarith
      have huv : u * v = h₁ ^ 2 - h₂ ^ 2 := by
        have hpos2 : 0 ≤ 4 * h₁ ^ 2 * h₂ ^ 2 := by positivity
        have hsq : (h₁ ^ 2 - h₂ ^ 2 - u * v) ^ 2 = 0 := by
          linarith [sq_nonneg (h₁ ^ 2 - h₂ ^ 2 - u * v)]
        linarith [sq_eq_zero_iff.mp hsq]
      exact ⟨huv, h12, hh3⟩
    · have hrel : h₃ ^ 2 + A = 2 * R := by linarith
      have hsq : (h₃ ^ 2 + A) ^ 2 = 4 * Q := by
        calc
          (h₃ ^ 2 + A) ^ 2 = (2 * R) ^ 2 := by rw [hrel]
          _ = 4 * R ^ 2 := by ring
          _ = 4 * Q := by rw [hR2]
      have hsum : h₃ ^ 4 + 2 * h₃ ^ 2 * A +
          ((h₁ ^ 2 - h₂ ^ 2 - u * v) ^ 2 + 4 * h₁ ^ 2 * h₂ ^ 2) = 0 := by
        have hbin : (h₃ ^ 2 + A) ^ 2 = h₃ ^ 4 + 2 * h₃ ^ 2 * A + A ^ 2 := by ring
        linarith [hdisc, hsq, hbin]
      have hp1 : 0 ≤ h₃ ^ 4 := by positivity
      have hp2 : 0 ≤ 2 * h₃ ^ 2 * A := by positivity
      have hp3 : 0 ≤ (h₁ ^ 2 - h₂ ^ 2 - u * v) ^ 2 := by positivity
      have hp4 : 0 ≤ 4 * h₁ ^ 2 * h₂ ^ 2 := by positivity
      have hh3sq : (h₃ ^ 2) ^ 2 = 0 := by
        linarith [show (h₃ ^ 2) ^ 2 = h₃ ^ 4 by ring]
      have hh3 : h₃ = 0 := sq_eq_zero_iff.mp (sq_eq_zero_iff.mp hh3sq)
      have h12 : h₁ * h₂ = 0 := by
        have h4 : (2 * (h₁ * h₂)) ^ 2 = 0 := by
          linarith [show (2 * (h₁ * h₂)) ^ 2 = 4 * h₁ ^ 2 * h₂ ^ 2 by ring]
        have h2 : 2 * (h₁ * h₂) = 0 := sq_eq_zero_iff.mp h4
        linarith
      have huv : u * v = h₁ ^ 2 - h₂ ^ 2 := by
        linarith [sq_eq_zero_iff.mp (by linarith : (h₁ ^ 2 - h₂ ^ 2 - u * v) ^ 2 = 0)]
      exact ⟨huv, h12, hh3⟩
  · rintro ⟨huv, h12, hh3⟩
    right
    have hA2 : A ^ 2 = 4 * Q := by
      have h0 : h₁ ^ 2 - h₂ ^ 2 - u * v = 0 := by linarith
      have h1 : 4 * h₁ ^ 2 * h₂ ^ 2 = 0 := by
        calc
          4 * h₁ ^ 2 * h₂ ^ 2 = 4 * (h₁ * h₂) ^ 2 := by ring
          _ = 0 := by rw [h12]; ring
      rw [h0] at hdisc
      linarith
    have hAeq : A = 2 * R := by nlinarith
    rw [hh3]; linarith

/-- Two-dimensional Wilson fermion / QWZ monolayer Hamiltonian
`H_W(m, p₁, p₂) = sin p₁ σ₁ + sin p₂ σ₂ + (m + cos p₁ + cos p₂) σ₃`. -/
noncomputable def wilsonFermion (m p₁ p₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  monolayerHaldane (Real.sin p₁) (Real.sin p₂) (m + Real.cos p₁ + Real.cos p₂)

theorem wilsonFermion_def (m p₁ p₂ : ℝ) :
    wilsonFermion m p₁ p₂ =
      monolayerHaldane (Real.sin p₁) (Real.sin p₂) (m + Real.cos p₁ + Real.cos p₂) := by
  rfl

private lemma exists_cos_sin_sq_of_sq_le_one {c r : ℝ} (hr0 : 0 ≤ r) (hc : c ^ 2 = 1 - r) :
    ∃ p : ℝ, Real.cos p = c ∧ Real.sin p ^ 2 = r := by
  have hc1 : -1 ≤ c ∧ c ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (c + 1), sq_nonneg (c - 1)]
  refine ⟨Real.arccos c, Real.cos_arccos hc1.1 hc1.2, ?_⟩
  have hsc : Real.sin (Real.arccos c) ^ 2 + Real.cos (Real.arccos c) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  rw [Real.cos_arccos hc1.1 hc1.2] at hsc
  linarith

/-- Exact Brillouin-zone gap-closing characterization for the bilayer `αβ&βα` Wilson fermion. -/
theorem exists_wilson_abba_gap_close_iff (m u v : ℝ) :
    (∃ p₁ p₂ : ℝ, 0 ∈ spectrum ℝ
      (abbaBilayerHaldane (Real.sin p₁) (Real.sin p₂) (m + Real.cos p₁ + Real.cos p₂) u v)) ↔
      ((0 < u * v ∧ u * v ≤ 1 ∧ (u * v = 1 - (1 + m) ^ 2 ∨ u * v = 1 - (1 - m) ^ 2)) ∨
        (u * v < 0 ∧ -1 ≤ u * v ∧ (-u * v = 1 - (1 + m) ^ 2 ∨ -u * v = 1 - (1 - m) ^ 2)) ∨
        (u * v = 0 ∧ (m = -2 ∨ m = 0 ∨ m = 2))) := by
  simp only [zero_mem_spectrum_real_abbaBilayerHaldane_iff]
  constructor
  · rintro ⟨p₁, p₂, huv, hsin, hcos⟩
    rcases lt_trichotomy (u * v) 0 with hlt | heq | hgt
    · right; left
      have hs1 : Real.sin p₁ = 0 := by
        rcases mul_eq_zero.mp hsin with h1 | h2
        · exact h1
        · exfalso; rw [h2] at huv; nlinarith [sq_nonneg (Real.sin p₁)]
      have hs2 : Real.sin p₂ ^ 2 = -u * v := by rw [hs1] at huv; linarith
      have hle : -1 ≤ u * v := by
        have : Real.sin p₂ ^ 2 ≤ 1 := Real.sin_sq_le_one p₂
        linarith
      have hc1 : Real.cos p₁ = 1 ∨ Real.cos p₁ = -1 := by
        have hsc : Real.sin p₁ ^ 2 + Real.cos p₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq p₁
        rw [hs1] at hsc
        exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
      have hc2 : Real.cos p₂ ^ 2 = 1 - (-u * v) := by
        have hsc : Real.sin p₂ ^ 2 + Real.cos p₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq p₂
        linarith
      refine ⟨hlt, hle, ?_⟩
      rcases hc1 with hc1 | hc1
      · left
        have : Real.cos p₂ = -(1 + m) := by linarith
        rw [this] at hc2; linarith [show (-(1 + m)) ^ 2 = (1 + m) ^ 2 by ring]
      · right
        have : Real.cos p₂ = 1 - m := by linarith
        rw [this] at hc2; linarith
    · right; right
      have hs1 : Real.sin p₁ = 0 := by
        rcases mul_eq_zero.mp hsin with h1 | h2
        · exact h1
        · rw [h2] at huv; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            sub_zero, heq] at huv
          exact sq_eq_zero_iff.mp huv.symm
      have hs2 : Real.sin p₂ = 0 := by
        rw [hs1, heq] at huv
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
          zero_eq_neg] at huv
        exact sq_eq_zero_iff.mp huv
      have hc1 : Real.cos p₁ = 1 ∨ Real.cos p₁ = -1 := by
        have hsc : Real.sin p₁ ^ 2 + Real.cos p₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq p₁
        rw [hs1] at hsc
        exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
      have hc2 : Real.cos p₂ = 1 ∨ Real.cos p₂ = -1 := by
        have hsc : Real.sin p₂ ^ 2 + Real.cos p₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq p₂
        rw [hs2] at hsc
        exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
      refine ⟨heq, ?_⟩
      rcases hc1 with hc1 | hc1 <;> rcases hc2 with hc2 | hc2
      · left; linarith
      · right; left; linarith
      · right; left; linarith
      · right; right; linarith
    · left
      have hs2 : Real.sin p₂ = 0 := by
        rcases mul_eq_zero.mp hsin with h1 | h2
        · exfalso; rw [h1] at huv; nlinarith [sq_nonneg (Real.sin p₂)]
        · exact h2
      have hs1 : Real.sin p₁ ^ 2 = u * v := by rw [hs2] at huv; linarith
      have hle : u * v ≤ 1 := by
        have : Real.sin p₁ ^ 2 ≤ 1 := Real.sin_sq_le_one p₁
        linarith
      have hc2 : Real.cos p₂ = 1 ∨ Real.cos p₂ = -1 := by
        have hsc : Real.sin p₂ ^ 2 + Real.cos p₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq p₂
        rw [hs2] at hsc
        exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
      have hc1 : Real.cos p₁ ^ 2 = 1 - u * v := by
        have hsc : Real.sin p₁ ^ 2 + Real.cos p₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq p₁
        linarith
      refine ⟨hgt, hle, ?_⟩
      rcases hc2 with hc2 | hc2
      · left
        have : Real.cos p₁ = -(1 + m) := by linarith
        rw [this] at hc1; linarith [show (-(1 + m)) ^ 2 = (1 + m) ^ 2 by ring]
      · right
        have : Real.cos p₁ = 1 - m := by linarith
        rw [this] at hc1; linarith
  · rintro (⟨hgt, _, hbranch⟩ | ⟨hlt, _, hbranch⟩ | ⟨heq, hm⟩)
    · rcases hbranch with hbranch | hbranch
      · obtain ⟨p₁, hc1, hs1⟩ := exists_cos_sin_sq_of_sq_le_one hgt.le
          (show (-(1 + m)) ^ 2 = 1 - u * v by linarith [show (-(1 + m)) ^ 2 = (1 + m) ^ 2 by ring])
        exact ⟨p₁, 0, by simp [hs1], by simp, by rw [hc1]; simp⟩
      · obtain ⟨p₁, hc1, hs1⟩ := exists_cos_sin_sq_of_sq_le_one hgt.le
          (show (1 - m) ^ 2 = 1 - u * v by linarith)
        exact ⟨p₁, Real.pi, by simp [hs1], by simp, by rw [hc1]; simp⟩
    · rcases hbranch with hbranch | hbranch
      · obtain ⟨p₂, hc2, hs2⟩ := exists_cos_sin_sq_of_sq_le_one (by linarith)
          (show (-(1 + m)) ^ 2 = 1 - (-u * v) by
            linarith [show (-(1 + m)) ^ 2 = (1 + m) ^ 2 by ring])
        exact ⟨0, p₂, by simp [hs2], by simp, by rw [hc2]; simp; ring⟩
      · obtain ⟨p₂, hc2, hs2⟩ := exists_cos_sin_sq_of_sq_le_one (by linarith)
          (show (1 - m) ^ 2 = 1 - (-u * v) by linarith)
        exact ⟨Real.pi, p₂, by simp [hs2], by simp, by rw [hc2]; simp; ring⟩
    · rcases hm with rfl | rfl | rfl
      · exact ⟨0, 0, by simp [heq], by simp, by simp; ring⟩
      · exact ⟨0, Real.pi, by simp [heq], by simp, by simp⟩
      · exact ⟨Real.pi, Real.pi, by simp [heq], by simp, by simp; ring⟩

/-- Topological gapped regime (`0 < |m| < 2` and `|u v| < 1 - (|m| - 1)²`) where the bilayer
`αβ&βα` Wilson fermion remains gapped across the entire Brillouin zone. -/
theorem wilson_abba_gapped_topological_region {m u v : ℝ}
    (hm0 : 0 < |m|) (hm2 : |m| < 2) (huv : |u * v| < 1 - (|m| - 1) ^ 2) (p₁ p₂ : ℝ) :
    0 ∉ spectrum ℝ
      (abbaBilayerHaldane (Real.sin p₁) (Real.sin p₂) (m + Real.cos p₁ + Real.cos p₂) u v) := by
  intro hmem
  have hex : ∃ q₁ q₂ : ℝ, 0 ∈ spectrum ℝ
      (abbaBilayerHaldane (Real.sin q₁) (Real.sin q₂) (m + Real.cos q₁ + Real.cos q₂) u v) :=
    ⟨p₁, p₂, hmem⟩
  rw [exists_wilson_abba_gap_close_iff] at hex
  have hbranch_bound : ∀ r : ℝ, (0 : ℝ) < r →
      (r = 1 - (1 + m) ^ 2 ∨ r = 1 - (1 - m) ^ 2) →
      1 - (|m| - 1) ^ 2 ≤ r := by
    intro r hr0 hr
    by_cases hm : (0 : ℝ) ≤ m
    · rw [abs_of_nonneg hm] at hm0 ⊢
      rcases hr with rfl | rfl
      · exfalso; nlinarith
      · linarith [show (m - 1) ^ 2 = (1 - m) ^ 2 by ring]
    · push Not at hm
      rw [abs_of_neg hm] at hm0 ⊢
      rcases hr with rfl | rfl
      · linarith [show (-m - 1) ^ 2 = (1 + m) ^ 2 by ring]
      · exfalso; nlinarith
  rcases hex with ⟨hgt, _, hbr⟩ | ⟨hlt, _, hbr⟩ | ⟨_, hm⟩
  · have hle := hbranch_bound (u * v) hgt hbr
    rw [abs_of_pos hgt] at huv
    linarith
  · have hle := hbranch_bound (-u * v) (by linarith) hbr
    rw [abs_of_neg hlt] at huv
    linarith
  · rcases hm with rfl | rfl | rfl
    · norm_num at hm2
    · norm_num at hm0
    · norm_num at hm2

/-- Specialization of `wilson_abba_gapped_topological_region` at `m = 1` (`|u v| < 1`). -/
theorem wilson_abba_gapped_topological_region_one {u v : ℝ}
    (hu : -1 < u * v) (hv : u * v < 1) (p₁ p₂ : ℝ) :
    0 ∉ spectrum ℝ
      (abbaBilayerHaldane (Real.sin p₁) (Real.sin p₂) (1 + Real.cos p₁ + Real.cos p₂) u v) := by
  refine wilson_abba_gapped_topological_region (by norm_num) (by norm_num) ?_ p₁ p₂
  have h1 : 1 - (|(1 : ℝ)| - 1) ^ 2 = 1 := by norm_num
  rw [h1, abs_lt]
  exact ⟨hu, hv⟩

/-! ### 3. Large-`t_⊥` Asymptotic Gap Closing (Section 5) -/

/-- Effective `2 × 2` chiral Hamiltonian `H_{J}` for a `J`-layer ABC segment at large uniform
interlayer hopping `t_⊥`. -/
noncomputable def abcEffectiveHam (J : ℕ) (h₁ h₂ t_perp : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -((t_perp ^ (J - 1) : ℝ) : ℂ)⁻¹ •
    !![0, ((h₁ : ℂ) - I * h₂) ^ J; ((h₁ : ℂ) + I * h₂) ^ J, 0]

theorem abcEffectiveHam_def (J : ℕ) (h₁ h₂ t_perp : ℝ) :
    abcEffectiveHam J h₁ h₂ t_perp =
      -((t_perp ^ (J - 1) : ℝ) : ℂ)⁻¹ •
        !![0, ((h₁ : ℂ) - I * h₂) ^ J; ((h₁ : ℂ) + I * h₂) ^ J, 0] := by
  rfl

theorem isHermitian_abcEffectiveHam (J : ℕ) (h₁ h₂ t_perp : ℝ) :
    (abcEffectiveHam J h₁ h₂ t_perp).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [abcEffectiveHam_def, Matrix.conjTranspose_apply, Complex.conj_I, Complex.conj_ofReal,
      sub_eq_add_neg]

/-- Exact characteristic polynomial of `abcEffectiveHam J h₁ h₂ t_perp` for `t_perp ≠ 0`. -/
theorem det_abcEffectiveHam_sub_smul_one (J : ℕ) (h₁ h₂ t_perp E : ℝ) (ht : t_perp ≠ 0) :
    (abcEffectiveHam J h₁ h₂ t_perp - (E : ℂ) • 1).det =
      ((E ^ 2 - (Real.sqrt (h₁ ^ 2 + h₂ ^ 2) ^ J / t_perp ^ (J - 1)) ^ 2 : ℝ) : ℂ) := by
  have htpow : ((t_perp ^ (J - 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero (J - 1) ht
  have hprod : (((h₁ : ℂ) - I * h₂) * ((h₁ : ℂ) + I * h₂)) =
      ((Real.sqrt (h₁ ^ 2 + h₂ ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    linear_combination -((h₂ : ℂ) ^ 2) * Complex.I_sq
  have hpowJ : ((h₁ : ℂ) - I * h₂) ^ J * ((h₁ : ℂ) + I * h₂) ^ J =
      ((Real.sqrt (h₁ ^ 2 + h₂ ^ 2) ^ (2 * J) : ℝ) : ℂ) := by
    rw [← mul_pow, hprod, ← Complex.ofReal_pow, ← pow_mul, mul_comm 2 J]
  rw [abcEffectiveHam_def, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
    zero_ne_one, one_ne_zero]
  have hprod_term :
      (-((t_perp ^ (J - 1) : ℝ) : ℂ)⁻¹ * 0 - (E : ℂ) * 1) *
          (-((t_perp ^ (J - 1) : ℝ) : ℂ)⁻¹ * 0 - (E : ℂ) * 1) -
        (-((t_perp ^ (J - 1) : ℝ) : ℂ)⁻¹ * ((h₁ : ℂ) - I * h₂) ^ J - (E : ℂ) * 0) *
          (-((t_perp ^ (J - 1) : ℝ) : ℂ)⁻¹ * ((h₁ : ℂ) + I * h₂) ^ J - (E : ℂ) * 0) =
        ((E ^ 2 - (Real.sqrt (h₁ ^ 2 + h₂ ^ 2) ^ J / t_perp ^ (J - 1)) ^ 2 : ℝ) : ℂ) := by
    calc
      (-((t_perp ^ (J - 1) : ℝ) : ℂ)⁻¹ * 0 - (E : ℂ) * 1) *
            (-((t_perp ^ (J - 1) : ℝ) : ℂ)⁻¹ * 0 - (E : ℂ) * 1) -
          (-((t_perp ^ (J - 1) : ℝ) : ℂ)⁻¹ * ((h₁ : ℂ) - I * h₂) ^ J - (E : ℂ) * 0) *
            (-((t_perp ^ (J - 1) : ℝ) : ℂ)⁻¹ * ((h₁ : ℂ) + I * h₂) ^ J - (E : ℂ) * 0) =
        (E : ℂ) ^ 2 - (((t_perp ^ (J - 1) : ℝ) : ℂ)⁻¹) ^ 2 *
          (((h₁ : ℂ) - I * h₂) ^ J * ((h₁ : ℂ) + I * h₂) ^ J) := by ring
      _ = (E : ℂ) ^ 2 - (((t_perp ^ (J - 1) : ℝ) : ℂ)⁻¹) ^ 2 *
            ((Real.sqrt (h₁ ^ 2 + h₂ ^ 2) ^ (2 * J) : ℝ) : ℂ) := by rw [hpowJ]
      _ = ((E ^ 2 - (Real.sqrt (h₁ ^ 2 + h₂ ^ 2) ^ J / t_perp ^ (J - 1)) ^ 2 : ℝ) : ℂ) := by
            push_cast
            rw [div_pow, ← pow_mul, mul_comm J 2]
            field_simp [htpow]
  exact hprod_term

/-- Exact eigenvalues `± √(h₁² + h₂²)^J / t_⊥^(J - 1)` of `abcEffectiveHam J h₁ h₂ t_perp`. -/
theorem mem_spectrum_real_abcEffectiveHam_iff (J : ℕ) (h₁ h₂ t_perp E : ℝ) (ht : t_perp ≠ 0) :
    E ∈ spectrum ℝ (abcEffectiveHam J h₁ h₂ t_perp) ↔
      E = Real.sqrt (h₁ ^ 2 + h₂ ^ 2) ^ J / t_perp ^ (J - 1) ∨
        E = -(Real.sqrt (h₁ ^ 2 + h₂ ^ 2) ^ J / t_perp ^ (J - 1)) := by
  rw [mem_spectrum_real_iff_det_sub_eq_zero, det_abcEffectiveHam_sub_smul_one J h₁ h₂ t_perp E ht,
    Complex.ofReal_eq_zero, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

/-- Asymptotic gap closing `√(h₁² + h₂²)^J / t_⊥^(J - 1) → 0` as `t_⊥ → ∞` for `J ≥ 2`. -/
theorem tendsto_abcEffectiveEigenvalue_atTop (J : ℕ) (h₁ h₂ : ℝ) (hJ : 2 ≤ J) :
    Tendsto (fun t_perp : ℝ ↦ Real.sqrt (h₁ ^ 2 + h₂ ^ 2) ^ J / t_perp ^ (J - 1))
      atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))

private lemma multilayerGraphene_mulVec_apply (n : ℕ) (h₁ h₂ : ℝ)
    (t : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin n × Fin 2 → ℂ) (i : Fin n) (a : Fin 2) :
    (multilayerGraphene n h₁ h₂ t *ᵥ φ) (i, a) =
      (∑ b : Fin 2, monolayerHaldane h₁ h₂ 0 a b * φ (i, b)) +
        (if h₁' : 1 ≤ (i : ℕ) then
          ∑ b : Fin 2, t ⟨(i : ℕ) - 1, by omega⟩ a b * φ (⟨(i : ℕ) - 1, by omega⟩, b)
        else 0) +
        (if h₂' : (i : ℕ) + 1 < n then
          ∑ b : Fin 2, (t ⟨(i : ℕ), by omega⟩)ᵀ a b * φ (⟨(i : ℕ) + 1, h₂'⟩, b)
        else 0) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [multilayerGraphene_def, multilayerGrapheneGen_def, multilayerBlockHam_apply,
    blockDiagLayers_apply, tridiagHoppingMatrix_apply, add_mul]
  simp_rw [Finset.sum_add_distrib]
  have hdiag : (∑ x : Fin n, ∑ y : Fin 2,
      (if i = x then monolayerHaldane h₁ h₂ 0 a y else 0) * φ (x, y)) =
      ∑ b : Fin 2, monolayerHaldane h₁ h₂ 0 a b * φ (i, b) := by
    rw [Finset.sum_eq_single i] <;>
      [simp; (intro x _ hxi; simp [Ne.symm hxi]); (intro hi; exact absurd (Finset.mem_univ i) hi)]
  have hop : (∑ x : Fin n, ∑ y : Fin 2,
      (if hlo : (x : ℕ) + 1 = (i : ℕ) then
        t ⟨(x : ℕ), (Nat.lt_sub_iff_add_lt).mpr (hlo ▸ i.isLt)⟩ a y
      else if hhi : (i : ℕ) + 1 = (x : ℕ) then
        (t ⟨(i : ℕ), (Nat.lt_sub_iff_add_lt).mpr (hhi ▸ x.isLt)⟩)ᵀ a y
      else 0) * φ (x, y)) =
      (if h₁' : 1 ≤ (i : ℕ) then
        ∑ b : Fin 2, t ⟨(i : ℕ) - 1, by omega⟩ a b * φ (⟨(i : ℕ) - 1, by omega⟩, b)
      else 0) +
      (if h₂' : (i : ℕ) + 1 < n then
        ∑ b : Fin 2, (t ⟨(i : ℕ), by omega⟩)ᵀ a b * φ (⟨(i : ℕ) + 1, h₂'⟩, b)
      else 0) := by
    by_cases h₁' : 1 ≤ (i : ℕ) <;> by_cases h₂' : (i : ℕ) + 1 < n
    · let f : Fin n → ℂ := fun x ↦ ∑ y : Fin 2,
          (if hlo : (x : ℕ) + 1 = (i : ℕ) then
            t ⟨(x : ℕ), (Nat.lt_sub_iff_add_lt).mpr (hlo ▸ i.isLt)⟩ a y
          else if hhi : (i : ℕ) + 1 = (x : ℕ) then
            (t ⟨(i : ℕ), (Nat.lt_sub_iff_add_lt).mpr (hhi ▸ x.isLt)⟩)ᵀ a y
          else 0) * φ (x, y)
      let ilo : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      let ihi : Fin n := ⟨(i : ℕ) + 1, h₂'⟩
      have hne : ilo ≠ ihi :=
        fun h ↦ by have := congrArg Fin.val h; dsimp [ilo, ihi] at this; omega
      change ∑ x : Fin n, f x = _
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ilo),
        ← Finset.add_sum_erase (Finset.univ.erase ilo) f
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ihi⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase ilo).erase ihi, f x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx1 : x ≠ ihi := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ ilo := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hlo : ¬ ((x : ℕ) + 1 = (i : ℕ)) := fun h ↦ hx0 (Fin.ext (by dsimp [ilo]; omega))
        have hhi : ¬ ((i : ℕ) + 1 = (x : ℕ)) := fun h ↦ hx1 (Fin.ext (by dsimp [ihi]; omega))
        simp [f, hlo, hhi]
      have hlo_eq : (ilo : ℕ) + 1 = (i : ℕ) := by dsimp [ilo]; omega
      have hhi_eq : (i : ℕ) + 1 = (ihi : ℕ) := by dsimp [ihi]
      have hhi_lt : (ihi : ℕ) < n := ihi.isLt
      have hhi_not_lo : ¬ ((ihi : ℕ) + 1 = (i : ℕ)) := by dsimp [ihi]; omega
      rw [hrest, add_zero]
      simp only [f, h₁', hhi_lt, ↓reduceDIte, hlo_eq, hhi_eq, hhi_not_lo]
      rfl
    · let f : Fin n → ℂ := fun x ↦ ∑ y : Fin 2,
          (if hlo : (x : ℕ) + 1 = (i : ℕ) then
            t ⟨(x : ℕ), (Nat.lt_sub_iff_add_lt).mpr (hlo ▸ i.isLt)⟩ a y
          else if hhi : (i : ℕ) + 1 = (x : ℕ) then
            (t ⟨(i : ℕ), (Nat.lt_sub_iff_add_lt).mpr (hhi ▸ x.isLt)⟩)ᵀ a y
          else 0) * φ (x, y)
      let ilo : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      change ∑ x : Fin n, f x = _
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ilo)]
      have hrest : ∑ x ∈ Finset.univ.erase ilo, f x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx0 : x ≠ ilo := (Finset.mem_erase.mp hx).1
        have hlo : ¬ ((x : ℕ) + 1 = (i : ℕ)) := fun h ↦ hx0 (Fin.ext (by dsimp [ilo]; omega))
        have hhi : ¬ ((i : ℕ) + 1 = (x : ℕ)) := fun h ↦ h₂' (h ▸ x.isLt)
        simp [f, hlo, hhi]
      have hlo_eq : (ilo : ℕ) + 1 = (i : ℕ) := by dsimp [ilo]; omega
      rw [hrest, add_zero]
      simp only [f, h₁', h₂', ↓reduceDIte, hlo_eq, add_zero]
      rfl
    · let f : Fin n → ℂ := fun x ↦ ∑ y : Fin 2,
          (if hlo : (x : ℕ) + 1 = (i : ℕ) then
            t ⟨(x : ℕ), (Nat.lt_sub_iff_add_lt).mpr (hlo ▸ i.isLt)⟩ a y
          else if hhi : (i : ℕ) + 1 = (x : ℕ) then
            (t ⟨(i : ℕ), (Nat.lt_sub_iff_add_lt).mpr (hhi ▸ x.isLt)⟩)ᵀ a y
          else 0) * φ (x, y)
      let ihi : Fin n := ⟨(i : ℕ) + 1, h₂'⟩
      change ∑ x : Fin n, f x = _
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ihi)]
      have hrest : ∑ x ∈ Finset.univ.erase ihi, f x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx1 : x ≠ ihi := (Finset.mem_erase.mp hx).1
        have hlo : ¬ ((x : ℕ) + 1 = (i : ℕ)) := fun h ↦ h₁' (by omega)
        have hhi : ¬ ((i : ℕ) + 1 = (x : ℕ)) := fun h ↦ hx1 (Fin.ext (by dsimp [ihi]; omega))
        simp [f, hlo, hhi]
      have hhi_eq : (i : ℕ) + 1 = (ihi : ℕ) := by dsimp [ihi]
      have hhi_lt : (ihi : ℕ) < n := ihi.isLt
      have hhi_not_lo : ¬ ((ihi : ℕ) + 1 = (i : ℕ)) := by dsimp [ihi]; omega
      rw [hrest, add_zero]
      simp only [f, h₁', hhi_lt, ↓reduceDIte, hhi_eq, hhi_not_lo, zero_add]
    · simp only [h₁', h₂', ↓reduceDIte, add_zero]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hlo : ¬ ((x : ℕ) + 1 = (i : ℕ)) := fun h ↦ h₁' (by omega)
      have hhi : ¬ ((i : ℕ) + 1 = (x : ℕ)) := fun h ↦ h₂' (h ▸ x.isLt)
      simp [hlo, hhi]
  rw [hdiag, hop, add_assoc]

private lemma exists_longest_uniform_prefix {m : ℕ} (hm : 1 ≤ m) (f : Fin m → Bool) :
    ∃ (J : ℕ) (_ : 2 ≤ J) (_ : J ≤ m + 1),
      (∀ (j : ℕ) (hj : j < J - 1), f ⟨j, by omega⟩ = f ⟨0, by omega⟩) ∧
      (∀ (hJ : J < m + 1), f ⟨J - 1, by omega⟩ = !(f ⟨0, by omega⟩)) := by
  have hm0 : 0 < m := by omega
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ f i ≠ f ⟨0, hm0⟩
  by_cases hS : S.Nonempty
  · let i₀ : Fin m := S.min' hS
    have hi₀_lt : (i₀ : ℕ) < m := i₀.isLt
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS
    have hi₀_ne : f i₀ ≠ f ⟨0, hm0⟩ := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_pos : 1 ≤ (i₀ : ℕ) := by
      by_contra h0
      have heq0 : i₀ = ⟨0, hm0⟩ := Fin.ext (by dsimp [i₀]; omega)
      exact hi₀_ne (congrArg f heq0)
    refine ⟨(i₀ : ℕ) + 1, by omega, by omega, ?_, ?_⟩
    · intro j hj
      by_contra hne
      have hmem : (⟨j, by omega⟩ : Fin m) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hle : (i₀ : ℕ) ≤ j := Finset.min'_le S _ hmem
      omega
    · intro _
      have heq : (⟨(i₀ : ℕ) + 1 - 1, by omega⟩ : Fin m) = i₀ := Fin.ext (by dsimp [i₀])
      rw [heq]
      cases h0 : f ⟨0, hm0⟩ <;> cases h1 : f i₀ <;>
        simp [h0, h1] at hi₀_ne ⊢
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨m + 1, by omega, le_rfl, ?_, fun hJ ↦ by omega⟩
    intro j hj
    by_contra hne
    have hmem : (⟨j, by omega⟩ : Fin m) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hS] at hmem
    exact Finset.notMem_empty _ hmem

private lemma exists_low_energy_trial_vec {n : ℕ} (hn : 2 ≤ n) (h₁ h₂ t_perp : ℝ)
    (ht : 0 < t_perp) (isAB : Fin (n - 1) → Bool) :
    ∃ φ : Fin n × Fin 2 → ℂ,
      1 ≤ ∑ x, ‖φ x‖ ^ 2 ∧
      ∑ x, ‖(multilayerGraphene n h₁ h₂
        (fun i ↦ stackingHopping (isAB i) (t_perp : ℂ)) *ᵥ φ) x‖ ^ 2 ≤
        ((h₁ ^ 2 + h₂ ^ 2) / t_perp) ^ 2 := by
  let H := multilayerGraphene n h₁ h₂ (fun i ↦ stackingHopping (isAB i) (t_perp : ℂ))
  have hm0 : monolayerHaldane h₁ h₂ 0 =
      !![(0 : ℂ), (h₁ : ℂ) - (h₂ : ℂ) * I; (h₁ : ℂ) + (h₂ : ℂ) * I, 0] := by
    rw [monolayerHaldane_eq]; simp
  let b : Bool := isAB ⟨0, by omega⟩
  let sub0 : Fin 2 := if b then 1 else 0
  let sub1 : Fin 2 := if b then 0 else 1
  let z : ℂ := if b then (h₁ : ℂ) - (h₂ : ℂ) * I else (h₁ : ℂ) + (h₂ : ℂ) * I
  have hz_norm : ‖z‖ ^ 2 = h₁ ^ 2 + h₂ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [z]; split_ifs <;> simp <;> ring
  have hm0_col : ∀ a : Fin 2, monolayerHaldane h₁ h₂ 0 a sub0 = if a = sub1 then z else 0 := by
    intro a; rw [hm0]; dsimp only [sub0, sub1, z]; by_cases hb : b <;> fin_cases a <;> simp [hb]
  have shop_col : ∀ (c : Bool) (a : Fin 2),
      stackingHopping c (t_perp : ℂ) a sub0 = if c = b ∧ a = sub1 then (t_perp : ℂ) else 0 := by
    intro c a; dsimp only [sub0, sub1]
    by_cases hb : b <;> cases c <;> fin_cases a <;> simp [hb]
  have shopT_col : ∀ (c : Bool) (a : Fin 2),
      (stackingHopping c (t_perp : ℂ))ᵀ a sub0 =
        if c = !b ∧ a = sub1 then (t_perp : ℂ) else 0 := by
    intro c a; dsimp only [sub0, sub1]
    by_cases hb : b <;> cases c <;> fin_cases a <;> simp [hb]
  by_cases ht_small : t_perp ≤ Real.sqrt (h₁ ^ 2 + h₂ ^ 2)
  · let idx0 : Fin n := ⟨0, by omega⟩
    let φ : Fin n × Fin 2 → ℂ := fun p ↦ if p = (idx0, sub1) then 1 else 0
    refine ⟨φ, ?_, ?_⟩
    · rw [Finset.sum_eq_single (idx0, sub1)]
      · simp [φ]
      · intro p _ hp; simp [φ, hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hsingle : ∀ p : Fin n × Fin 2, p ≠ (idx0, sub0) → (H *ᵥ φ) p = 0 := by
        rintro ⟨i, a⟩ hp
        dsimp only [H]
        rw [multilayerGraphene_mulVec_apply, hm0]
        simp only [Fin.sum_univ_two, Fin.isValue]
        have hdiag0 : !![(0 : ℂ), (h₁ : ℂ) - (h₂ : ℂ) * I;
              (h₁ : ℂ) + (h₂ : ℂ) * I, 0] a 0 * φ (i, 0) +
            !![(0 : ℂ), (h₁ : ℂ) - (h₂ : ℂ) * I;
              (h₁ : ℂ) + (h₂ : ℂ) * I, 0] a 1 * φ (i, 1) = 0 := by
          by_cases hi : i = idx0
          · subst hi
            have ha : a = sub1 := by
              fin_cases a <;> cases hb : b <;> simp [sub0, sub1, idx0, hb] at hp ⊢
            subst ha
            dsimp only [sub1, φ]; by_cases hb : b <;> simp [hb]
          · simp [φ, hi]
        have hlo0 : (if h₁' : 1 ≤ (i : ℕ) then
            stackingHopping (isAB ⟨(i : ℕ) - 1, by omega⟩) (t_perp : ℂ) a 0 *
                φ (⟨(i : ℕ) - 1, by omega⟩, 0) +
              stackingHopping (isAB ⟨(i : ℕ) - 1, by omega⟩) (t_perp : ℂ) a 1 *
                φ (⟨(i : ℕ) - 1, by omega⟩, 1)
          else 0) = 0 := by
          split_ifs with h1
          · by_cases hi1 : (i : ℕ) = 1
            · have heq0 : (⟨(i : ℕ) - 1, by omega⟩ : Fin n) = idx0 :=
                Fin.ext (by dsimp [idx0]; omega)
              have hb0 : isAB ⟨(i : ℕ) - 1, by omega⟩ = b := by
                have hidx : (⟨(i : ℕ) - 1, by omega⟩ : Fin (n - 1)) = ⟨0, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx]
              rw [heq0, hb0]
              dsimp only [sub1, φ]
              by_cases hb : b <;> fin_cases a <;> simp [hb]
            · have hne0 : (⟨(i : ℕ) - 1, by omega⟩ : Fin n) ≠ idx0 :=
                fun h ↦ by have := congrArg Fin.val h; dsimp [idx0] at this; omega
              simp [φ, hne0]
          · rfl
        have hhi0 : (if h₂' : (i : ℕ) + 1 < n then
            (stackingHopping (isAB ⟨(i : ℕ), by omega⟩) (t_perp : ℂ))ᵀ a 0 *
                φ (⟨(i : ℕ) + 1, h₂'⟩, 0) +
              (stackingHopping (isAB ⟨(i : ℕ), by omega⟩) (t_perp : ℂ))ᵀ a 1 *
                φ (⟨(i : ℕ) + 1, h₂'⟩, 1)
          else 0) = 0 := by
          split_ifs with h2
          · have hne0 : (⟨(i : ℕ) + 1, h2⟩ : Fin n) ≠ idx0 :=
              fun h ↦ by have := congrArg Fin.val h; dsimp [idx0] at this; omega
            simp [φ, hne0]
          · rfl
        rw [hdiag0, hlo0, hhi0, add_zero, add_zero]
      rw [Finset.sum_eq_single (idx0, sub0)]
      · rw [multilayerGraphene_mulVec_apply, hm0]
        simp only [Fin.sum_univ_two, Fin.isValue]
        have hnot1 : ¬ (1 ≤ (idx0 : ℕ)) := by dsimp [idx0]; omega
        have hhi0 : (if h₂' : (idx0 : ℕ) + 1 < n then
            (stackingHopping (isAB ⟨(idx0 : ℕ), by omega⟩) (t_perp : ℂ))ᵀ sub0 0 *
                φ (⟨(idx0 : ℕ) + 1, h₂'⟩, 0) +
              (stackingHopping (isAB ⟨(idx0 : ℕ), by omega⟩) (t_perp : ℂ))ᵀ sub0 1 *
                φ (⟨(idx0 : ℕ) + 1, h₂'⟩, 1)
          else 0) = 0 := by
          split_ifs with h2
          · have hne0 : (⟨(idx0 : ℕ) + 1, h2⟩ : Fin n) ≠ idx0 :=
              fun h ↦ by have := congrArg Fin.val h; dsimp [idx0] at this; omega
            simp [φ, hne0]
          · rfl
        simp only [hnot1, ↓reduceDIte, hhi0, add_zero]
        have hval_norm : ‖!![(0 : ℂ), (h₁ : ℂ) - (h₂ : ℂ) * I;
              (h₁ : ℂ) + (h₂ : ℂ) * I, 0] sub0 0 * φ (idx0, 0) +
            !![(0 : ℂ), (h₁ : ℂ) - (h₂ : ℂ) * I;
              (h₁ : ℂ) + (h₂ : ℂ) * I, 0] sub0 1 * φ (idx0, 1)‖ ^ 2 = h₁ ^ 2 + h₂ ^ 2 := by
          have h0 : φ (idx0, 0) = (if (0 : Fin 2) = sub1 then 1 else 0) := by
            simp [φ, Prod.mk.injEq]
          have h1 : φ (idx0, 1) = (if (1 : Fin 2) = sub1 then 1 else 0) := by
            simp [φ, Prod.mk.injEq]
          rw [h0, h1]
          dsimp only [sub0, sub1]
          by_cases hb : b <;> simp [hb, Complex.sq_norm, Complex.normSq_apply] <;> ring
        rw [hval_norm]
        have hsq_le : t_perp ^ 2 ≤ h₁ ^ 2 + h₂ ^ 2 := by
          have hsq := pow_le_pow_left₀ ht.le ht_small 2
          rwa [Real.sq_sqrt (by positivity)] at hsq
        have h1_le : 1 ≤ (h₁ ^ 2 + h₂ ^ 2) / t_perp ^ 2 :=
          (one_le_div (pow_pos ht 2)).mpr hsq_le
        calc
          h₁ ^ 2 + h₂ ^ 2 = (h₁ ^ 2 + h₂ ^ 2) * 1 := (mul_one _).symm
          _ ≤ (h₁ ^ 2 + h₂ ^ 2) * ((h₁ ^ 2 + h₂ ^ 2) / t_perp ^ 2) :=
              mul_le_mul_of_nonneg_left h1_le (by positivity)
          _ = ((h₁ ^ 2 + h₂ ^ 2) / t_perp) ^ 2 := by ring
      · intro p _ hp; rw [hsingle p hp, norm_zero]; norm_num
      · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at ht_small
    obtain ⟨J, hJ2, hJn, hpref, hend⟩ := exists_longest_uniform_prefix (by omega : 1 ≤ n - 1) isAB
    let r : ℂ := -z / (t_perp : ℂ)
    let φ : Fin n × Fin 2 → ℂ := fun p ↦
      if p.2 = sub0 ∧ (p.1 : ℕ) < J then r ^ (J - 1 - (p.1 : ℕ)) else 0
    have hφ_sub1 : ∀ i : Fin n, φ (i, sub1) = 0 := by
      intro i
      have hne : sub1 ≠ sub0 := by dsimp only [sub0, sub1]; by_cases hb : b <;> simp [hb]
      simp [φ, hne]
    have hsum2_sub0 : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2) (i : Fin n),
        (∑ y : Fin 2, M a y * φ (i, y)) = M a sub0 * φ (i, sub0) := by
      intro M a i
      rw [Fin.sum_univ_two]
      dsimp only [sub0, sub1] at hφ_sub1 ⊢
      cases hb : b
      · have h1 := hφ_sub1 i; simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1
        simp [h1]
      · have h0 := hφ_sub1 i; simp only [hb, ↓reduceIte] at h0
        simp [h0]
    let idxLast : Fin n := ⟨J - 1, by omega⟩
    refine ⟨φ, ?_, ?_⟩
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (idxLast, sub0))]
      have h0 : ‖φ (idxLast, sub0)‖ ^ 2 = 1 := by
        have hlt : (idxLast : ℕ) < J := by dsimp [idxLast]; omega
        have hsub : J - 1 - (idxLast : ℕ) = 0 := by dsimp [idxLast]; omega
        simp [φ, hlt, hsub]
      rw [h0]
      linarith [Finset.sum_nonneg (s := Finset.univ.erase (idxLast, sub0))
        (f := fun x ↦ ‖φ x‖ ^ 2) (fun _ _ ↦ sq_nonneg _)]
    · have htne : (t_perp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hsingle : ∀ p : Fin n × Fin 2, p ≠ (⟨0, by omega⟩, sub1) → (H *ᵥ φ) p = 0 := by
        rintro ⟨i, a⟩ hp
        dsimp only [H]
        rw [multilayerGraphene_mulVec_apply, hsum2_sub0]
        by_cases ha : a = sub0
        · subst ha
          rw [hm0_col]
          have hne_s : sub0 ≠ sub1 := by dsimp only [sub0, sub1]; by_cases hb : b <;> simp [hb]
          simp only [hne_s, ↓reduceIte, zero_mul, zero_add]
          have hlo0 : (if h₁' : 1 ≤ (i : ℕ) then
              ∑ y : Fin 2, stackingHopping (isAB ⟨(i : ℕ) - 1, by omega⟩) (t_perp : ℂ) sub0 y *
                φ (⟨(i : ℕ) - 1, by omega⟩, y)
            else 0) = 0 := by
            split_ifs with h1
            · rw [hsum2_sub0, shop_col]
              simp [hne_s]
            · rfl
          have hhi0 : (if h₂' : (i : ℕ) + 1 < n then
              ∑ y : Fin 2, (stackingHopping (isAB ⟨(i : ℕ), by omega⟩) (t_perp : ℂ))ᵀ sub0 y *
                φ (⟨(i : ℕ) + 1, h₂'⟩, y)
            else 0) = 0 := by
            split_ifs with h2
            · rw [hsum2_sub0, shopT_col]
              simp [hne_s]
            · rfl
          rw [hlo0, hhi0, add_zero]
        · have ha1 : a = sub1 := by
            dsimp only [sub0, sub1] at ha ⊢; fin_cases a <;> cases hb : b <;> simp [hb] at ha ⊢
          subst ha1
          have hi_pos : 1 ≤ (i : ℕ) := by
            by_contra h0
            exact hp (by simp [Prod.mk.injEq, Fin.ext_iff, show (i : ℕ) = 0 by omega])
          have hhi0 : (if h₂' : (i : ℕ) + 1 < n then
              ∑ y : Fin 2, (stackingHopping (isAB ⟨(i : ℕ), by omega⟩) (t_perp : ℂ))ᵀ sub1 y *
                φ (⟨(i : ℕ) + 1, h₂'⟩, y)
            else 0) = 0 := by
            split_ifs with h2
            · rw [hsum2_sub0, shopT_col]
              by_cases hiJ : (i : ℕ) + 1 < J
              · have hb_eq : isAB ⟨(i : ℕ), by omega⟩ = b := hpref (i : ℕ) (by omega)
                have hne_nb : isAB ⟨(i : ℕ), by omega⟩ ≠ !b := by
                  rw [hb_eq]; cases hb : b <;> simp
                simp [hne_nb]
              · simp [φ, hiJ]
            · rfl
          rw [hhi0, add_zero]
          simp only [hi_pos, ↓reduceDIte, hsum2_sub0, hm0_col, shop_col, ↓reduceIte]
          by_cases hiJ : (i : ℕ) < J
          · have hb_eq : isAB ⟨(i : ℕ) - 1, by omega⟩ = b := hpref ((i : ℕ) - 1) (by omega)
            have hprev_lt : (i : ℕ) - 1 < J := by omega
            simp only [hb_eq, and_self, ↓reduceIte, φ, hiJ, hprev_lt]
            have hexp : J - 1 - ((i : ℕ) - 1) = (J - 1 - (i : ℕ)) + 1 := by omega
            rw [hexp, pow_succ']
            dsimp only [r]
            field_simp [htne]
            ring
          · have hnot_lt : ¬ ((i : ℕ) < J) := hiJ
            simp only [φ, hnot_lt, and_false, ↓reduceIte, mul_zero, zero_add]
            by_cases hi_eqJ : (i : ℕ) = J
            · have hb_not : isAB ⟨(i : ℕ) - 1, by omega⟩ = !b := by
                have hidx : (⟨(i : ℕ) - 1, by omega⟩ : Fin (n - 1)) = ⟨J - 1, by omega⟩ :=
                  Fin.ext (by dsimp [idxLast]; omega)
                rw [hidx]; exact hend (by omega)
              have hne_b : isAB ⟨(i : ℕ) - 1, by omega⟩ ≠ b := by
                rw [hb_not]; cases hb : b <;> simp
              simp [hne_b]
            · have hprev_not : ¬ ((i : ℕ) - 1 < J) := by omega
              simp [hprev_not]
      rw [Finset.sum_eq_single (⟨0, by omega⟩, sub1)]
      · rw [multilayerGraphene_mulVec_apply]
        have hnot1 : ¬ (1 ≤ (0 : ℕ)) := by omega
        simp only [hnot1, ↓reduceDIte, zero_add]
        rw [hsum2_sub0, hm0_col]
        simp only [↓reduceIte]
        have hhi0 : (if h₂' : (0 : ℕ) + 1 < n then
            ∑ y : Fin 2, (stackingHopping (isAB ⟨0, by omega⟩) (t_perp : ℂ))ᵀ sub1 y *
              φ (⟨1, h₂'⟩, y)
          else 0) = 0 := by
          split_ifs with h2
          · rw [hsum2_sub0, shopT_col]
            have hne_nb : isAB ⟨0, by omega⟩ ≠ !b := by
              cases hb : isAB ⟨0, by omega⟩ <;> simp [b, hb]
            simp [hne_nb]
          · rfl
        simp only [hhi0, add_zero]
        have h0_lt : (0 : ℕ) < J := by omega
        simp only [φ, h0_lt, and_self, ↓reduceIte, Nat.sub_zero]
        have hr_norm : ‖r‖ ^ 2 = (h₁ ^ 2 + h₂ ^ 2) / t_perp ^ 2 := by
          dsimp only [r]
          rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le, div_pow, hz_norm]
        have hr_le : ‖r‖ ^ 2 ≤ 1 := by
          rw [hr_norm, div_le_one (pow_pos ht 2)]
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht_small.le 2
          rwa [Real.sq_sqrt (by positivity)] at hsq
        have hpow_le : (‖r‖ ^ 2) ^ (J - 2) ≤ 1 := pow_le_one₀ (sq_nonneg _) hr_le
        rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm (J - 1) 2, pow_mul, hz_norm, hr_norm]
        have hexp : J - 1 = 1 + (J - 2) := by omega
        rw [hexp, pow_add, pow_one]
        calc
          (h₁ ^ 2 + h₂ ^ 2) * (((h₁ ^ 2 + h₂ ^ 2) / t_perp ^ 2) *
              ((h₁ ^ 2 + h₂ ^ 2) / t_perp ^ 2) ^ (J - 2)) ≤
            (h₁ ^ 2 + h₂ ^ 2) * (((h₁ ^ 2 + h₂ ^ 2) / t_perp ^ 2) * 1) := by
              gcongr
              rwa [← hr_norm]
          _ = ((h₁ ^ 2 + h₂ ^ 2) / t_perp) ^ 2 := by ring
      · intro p _ hp; rw [hsingle p hp, norm_zero]; norm_num
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Large-`t_⊥` asymptotic gap closing for EVERY `n ≥ 2` and EVERY irregular stacking sequence
`isAB : Fin (n - 1) → Bool`: there exists a unit vector `ψ` with
`‖ℍ^G_n(t_⊥) *ᵥ ψ‖ ≤ (h₁² + h₂²) / t_⊥`. -/
theorem exists_unit_vec_multilayerGraphene_norm_le {n : ℕ} (hn : 2 ≤ n)
    (h₁ h₂ t_perp : ℝ) (ht : 0 < t_perp) (isAB : Fin (n - 1) → Bool) :
    ∃ ψ : Fin n × Fin 2 → ℂ,
      (∑ x, ‖ψ x‖ ^ 2 = 1) ∧
      ‖multilayerGraphene n h₁ h₂
        (fun i ↦ stackingHopping (isAB i) (t_perp : ℂ)) *ᵥ ψ‖ ≤
        (h₁ ^ 2 + h₂ ^ 2) / t_perp := by
  obtain ⟨φ, hφ_norm, hφ_act⟩ := exists_low_energy_trial_vec hn h₁ h₂ t_perp ht isAB
  let N : ℝ := Real.sqrt (∑ x, ‖φ x‖ ^ 2)
  have hN1 : 1 ≤ N := by
    have : Real.sqrt 1 ≤ Real.sqrt (∑ x, ‖φ x‖ ^ 2) := Real.sqrt_le_sqrt hφ_norm
    simpa [N] using this
  have hN0 : 0 < N := by linarith
  have hNsq : N ^ 2 = ∑ x, ‖φ x‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let ψ : Fin n × Fin 2 → ℂ := ((N⁻¹ : ℝ) : ℂ) • φ
  refine ⟨ψ, ?_, ?_⟩
  · have hsum : ∑ x, ‖ψ x‖ ^ 2 = (N ^ 2)⁻¹ * ∑ x, ‖φ x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [ψ, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hN0.le), mul_pow, inv_pow]
    rw [hsum, ← hNsq, inv_mul_cancel₀ (pow_ne_zero 2 hN0.ne')]
  · have hvec : multilayerGraphene n h₁ h₂
        (fun i ↦ stackingHopping (isAB i) (t_perp : ℂ)) *ᵥ ψ =
        ((N⁻¹ : ℝ) : ℂ) • (multilayerGraphene n h₁ h₂
          (fun i ↦ stackingHopping (isAB i) (t_perp : ℂ)) *ᵥ φ) :=
      Matrix.mulVec_smul _ _ _
    rw [hvec, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hN0.le)]
    have hcomp : ∀ x : Fin n × Fin 2,
        ‖(multilayerGraphene n h₁ h₂
          (fun i ↦ stackingHopping (isAB i) (t_perp : ℂ)) *ᵥ φ) x‖ ≤
          (h₁ ^ 2 + h₂ ^ 2) / t_perp := by
      intro x
      have hle_sum : ‖(multilayerGraphene n h₁ h₂
          (fun i ↦ stackingHopping (isAB i) (t_perp : ℂ)) *ᵥ φ) x‖ ^ 2 ≤
          ((h₁ ^ 2 + h₂ ^ 2) / t_perp) ^ 2 :=
        le_trans (Finset.single_le_sum
          (f := fun y : Fin n × Fin 2 ↦
            ‖(multilayerGraphene n h₁ h₂
              (fun i ↦ stackingHopping (isAB i) (t_perp : ℂ)) *ᵥ φ) y‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x)) hφ_act
      have hrhs_nn : 0 ≤ (h₁ ^ 2 + h₂ ^ 2) / t_perp := by positivity
      nlinarith [norm_nonneg ((multilayerGraphene n h₁ h₂
        (fun i ↦ stackingHopping (isAB i) (t_perp : ℂ)) *ᵥ φ) x)]
    have hpi : ‖multilayerGraphene n h₁ h₂
        (fun i ↦ stackingHopping (isAB i) (t_perp : ℂ)) *ᵥ φ‖ ≤
        (h₁ ^ 2 + h₂ ^ 2) / t_perp :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr hcomp
    calc
      N⁻¹ * ‖multilayerGraphene n h₁ h₂
          (fun i ↦ stackingHopping (isAB i) (t_perp : ℂ)) *ᵥ φ‖ ≤
        N⁻¹ * ((h₁ ^ 2 + h₂ ^ 2) / t_perp) :=
          mul_le_mul_of_nonneg_left hpi (inv_nonneg.mpr hN0.le)
      _ ≤ 1 * ((h₁ ^ 2 + h₂ ^ 2) / t_perp) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hN1) (by positivity)
      _ = (h₁ ^ 2 + h₂ ^ 2) / t_perp := one_mul _

end Papers.arxiv_2302_00307
