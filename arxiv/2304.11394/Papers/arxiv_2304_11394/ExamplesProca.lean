module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Feng, "Spin Statistics and Field
   Equations for any Spin", arXiv:2304.11394 (v1), https://arxiv.org/abs/2304.11394v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2304_11394.FieldEquations

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Massive Spin-1 (Proca Equation) Example

This module formalizes the massive spin-1 example from Section 4.2 (`L1069–L1199`) of Zixuan Feng,
*Spin Statistics and Field Equations for any Spin* (`arXiv:2304.11394v1`):
the explicit equivalence `(1/2, 1/2) ≅ vec` between `D^{1/2, 1/2}` and `lorentzMatrix`, the `su(2)`
spin-1 and 4-vector generators, angular-momentum eigenvectors, the isometric polarization matrix
`u(0)` with `u(0) u(0)ᴴ = diag(0, 1, 1, 1)`, the repaired symmetric traceless Lorentz-covariant
rank-2 tensor `vecGamma2`, the spin-1 mass-shell polynomial differing from `δ^ν_σ + m⁻² p^ν p_σ`
by a Klein–Gordon multiple, the derivation of the Lorenz condition `∂_μ B^μ = 0`, and the repaired
equivalence between the Proca equation and Klein–Gordon plus Lorenz in signature `(-, +, +, +)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Matrix Complex TauCeti
open scoped Matrix ComplexConjugate Kronecker ContDiff

namespace Papers.arxiv_2304_11394

/-! ### 3. Equivalence of `(1/2, 1/2)` and the 4-Vector Representation -/

/-- Explicit intertwining matrix from the 4-vector representation to `(1/2, 1/2)`, mapping `e_μ`
to the flattened matrix `σ̄^μ J` (`J = [[0, 1], [-1, 0]]`). -/
def vecToHalfHalf : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ :=
  Matrix.of fun p μ ↦
    (vecToHermitian (Pi.single μ (1 : ℝ)) * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) p.1 p.2

/-- Definitional unfolding of `vecToHalfHalf`. -/
theorem vecToHalfHalf_def :
    vecToHalfHalf = Matrix.of fun p μ ↦
      (vecToHermitian (Pi.single μ (1 : ℝ)) *
        (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) p.1 p.2 := by rfl

@[simp]
theorem vecToHalfHalf_apply (p : Fin 2 × Fin 2) (μ : Fin 4) :
    vecToHalfHalf p μ = (sigmaBar4 μ * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) p.1 p.2 := by
  rw [vecToHalfHalf_def, Matrix.of_apply, vecToHermitian_single]

/-- Explicit inverse `(1/2) vecToHalfHalfᴴ` mapping `(1/2, 1/2)` back to 4-vectors. -/
def halfHalfToVec : Matrix (Fin 4) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • vecToHalfHalfᴴ

/-- Definitional unfolding of `halfHalfToVec`. -/
theorem halfHalfToVec_def : halfHalfToVec = (1 / 2 : ℂ) • vecToHalfHalfᴴ := by rfl

@[simp]
theorem halfHalfToVec_apply (μ : Fin 4) (p : Fin 2 × Fin 2) :
    halfHalfToVec μ p = (1 / 2 : ℂ) * star (vecToHalfHalf p μ) := by rfl

/-- Left inverse identity `halfHalfToVec * vecToHalfHalf = 1`. -/
theorem halfHalfToVec_mul_vecToHalfHalf : halfHalfToVec * vecToHalfHalf = 1 := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, pauli_apply,
      Complex.ext_iff] <;>
    norm_num

/-- Right inverse identity `vecToHalfHalf * halfHalfToVec = 1`. -/
theorem vecToHalfHalf_mul_halfHalfToVec : vecToHalfHalf * halfHalfToVec = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, pauli_apply,
      Complex.ext_iff] <;>
    norm_num

/-- Explicit representation equivalence `(1/2, 1/2) ≅ vec` (`L1072`):
`D^{1/2, 1/2}(Λ) * vecToHalfHalf = vecToHalfHalf * Λ`. -/
theorem repABMatrix_one_one_intertwines_lorentzMatrix
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    repABMatrix 1 1 Λ * vecToHalfHalf =
      vecToHalfHalf * (lorentzMatrix Λ).map Complex.ofReal := by
  have hJ : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
        ((conjTransposeInvSL Λ : Matrix (Fin 2) (Fin 2) ℂ))ᵀ =
      (Λ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![0, 1; -1, 0] := by
    have hcoe : (conjTransposeInvSL Λ : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.adjugate (Λ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      rw [conjTransposeInvSL_apply, Matrix.SpecialLinearGroup.coe_inv, coe_conjTransposeSL]
    rw [hcoe]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.trace_fin_two]
  ext ⟨a, b⟩ μ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∑ x : Fin 2 × Fin 2, repABMatrix 1 1 Λ (a, b) x * vecToHalfHalf x μ =
      ((Λ : Matrix (Fin 2) (Fin 2) ℂ) * sigmaBar4 μ * (Λ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) a b := by
    have hcalc : (Λ : Matrix (Fin 2) (Fin 2) ℂ) * sigmaBar4 μ * (Λ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
          (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
        (Λ : Matrix (Fin 2) (Fin 2) ℂ) *
          (sigmaBar4 μ * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) *
          ((conjTransposeInvSL Λ : Matrix (Fin 2) (Fin 2) ℂ))ᵀ := by
      calc (Λ : Matrix (Fin 2) (Fin 2) ℂ) * sigmaBar4 μ * (Λ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
            (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
          = (Λ : Matrix (Fin 2) (Fin 2) ℂ) * sigmaBar4 μ *
              ((Λ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) := by
            simp only [Matrix.mul_assoc]
        _ = (Λ : Matrix (Fin 2) (Fin 2) ℂ) * sigmaBar4 μ *
              ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
                ((conjTransposeInvSL Λ : Matrix (Fin 2) (Fin 2) ℂ))ᵀ) := by
            rw [← hJ]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hcalc, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, repABMatrix_apply,
      Matrix.kroneckerMap_apply, repSpinMatrix_one, vecToHalfHalf_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [hL, mul_sigmaBar4_mul_conjTranspose Λ μ, Finset.sum_mul]
  simp only [Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply, Matrix.map_apply,
    vecToHalfHalf_apply, smul_eq_mul, mul_comm]

/-! ### 4. Spin-1 `su(2)` Generators, Eigenvectors, `u(0)`, and `π(0)` -/

/-- Spin-1 generator `J_z` on `ℂ³` (`L1076–L1080`). -/
def spin1Jz : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 0, 0; 0, 0, -1]

/-- Definitional unfolding of `spin1Jz`. -/
theorem spin1Jz_def : spin1Jz = !![1, 0, 0; 0, 0, 0; 0, 0, -1] := by rfl

/-- Spin-1 raising generator `J_+` on `ℂ³` normalized so `[J_+, J_-] = J_z` (consistent with
`vecJPlus` and `uVec0`). -/
def spin1JPlus : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 0, 0, 1; 0, 0, 0]

/-- Definitional unfolding of `spin1JPlus`. -/
theorem spin1JPlus_def : spin1JPlus = !![0, 1, 0; 0, 0, 1; 0, 0, 0] := by rfl

/-- Spin-1 lowering generator `J_-` on `ℂ³` normalized so `[J_+, J_-] = J_z` (consistent with
`vecJMinus` and `uVec0`). -/
def spin1JMinus : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; 1, 0, 0; 0, 1, 0]

/-- Definitional unfolding of `spin1JMinus`. -/
theorem spin1JMinus_def : spin1JMinus = !![0, 0, 0; 1, 0, 0; 0, 1, 0] := by rfl

/-- 4-vector representation `su(2)` generator `J_z` (`L1096–L1101`). -/
def vecJz : Matrix (Fin 4) (Fin 4) ℂ :=
  (-Complex.I) • !![0, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, 0]

/-- Definitional unfolding of `vecJz`. -/
theorem vecJz_def :
    vecJz = (-Complex.I) • !![0, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, 0] := by rfl

/-- 4-vector representation raising generator `J_+ = (J_x + i J_y) / √2` (`L1103–L1108`). -/
def vecJPlus : Matrix (Fin 4) (Fin 4) ℂ :=
  (-Complex.I / (Real.sqrt 2 : ℂ)) •
    !![0, 0, 0, 0; 0, 0, 0, -Complex.I; 0, 0, 0, 1; 0, Complex.I, -1, 0]

/-- Definitional unfolding of `vecJPlus`. -/
theorem vecJPlus_def :
    vecJPlus = (-Complex.I / (Real.sqrt 2 : ℂ)) •
      !![0, 0, 0, 0; 0, 0, 0, -Complex.I; 0, 0, 0, 1; 0, Complex.I, -1, 0] := by rfl

/-- 4-vector representation lowering generator `J_- = (J_x - i J_y) / √2` (`L1103–L1108`). -/
def vecJMinus : Matrix (Fin 4) (Fin 4) ℂ :=
  (-Complex.I / (Real.sqrt 2 : ℂ)) •
    !![0, 0, 0, 0; 0, 0, 0, Complex.I; 0, 0, 0, 1; 0, -Complex.I, -1, 0]

/-- Definitional unfolding of `vecJMinus`. -/
theorem vecJMinus_def :
    vecJMinus = (-Complex.I / (Real.sqrt 2 : ℂ)) •
      !![0, 0, 0, 0; 0, 0, 0, Complex.I; 0, 0, 0, 1; 0, -Complex.I, -1, 0] := by rfl

private lemma real_sqrt2_div_two : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
  field_simp
  exact Real.sq_sqrt (by norm_num)

private lemma neg_one_div_sqrt2 : (-1 : ℝ) / Real.sqrt 2 = -(Real.sqrt 2)⁻¹ := by
  rw [neg_div, one_div]

/-- `[spin1Jz, spin1JPlus] = spin1JPlus`. -/
theorem spin1Jz_comm_spin1JPlus :
    spin1Jz * spin1JPlus - spin1JPlus * spin1Jz = spin1JPlus := by
  ext i j
  rw [spin1Jz_def, spin1JPlus_def]
  fin_cases i <;> fin_cases j <;> simp

/-- `[spin1Jz, spin1JMinus] = -spin1JMinus`. -/
theorem spin1Jz_comm_spin1JMinus :
    spin1Jz * spin1JMinus - spin1JMinus * spin1Jz = -spin1JMinus := by
  ext i j
  rw [spin1Jz_def, spin1JMinus_def]
  fin_cases i <;> fin_cases j <;> simp

/-- `[spin1JPlus, spin1JMinus] = spin1Jz`. -/
theorem spin1JPlus_comm_spin1JMinus :
    spin1JPlus * spin1JMinus - spin1JMinus * spin1JPlus = spin1Jz := by
  ext i j
  rw [spin1JPlus_def, spin1JMinus_def, spin1Jz_def]
  fin_cases i <;> fin_cases j <;> simp

private lemma inv_sqrt2_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

/-- `[vecJz, vecJPlus] = vecJPlus`. -/
theorem vecJz_comm_vecJPlus :
    vecJz * vecJPlus - vecJPlus * vecJz = vecJPlus := by
  ext i j
  rw [vecJz_def, vecJPlus_def]
  fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

/-- `[vecJz, vecJMinus] = -vecJMinus`. -/
theorem vecJz_comm_vecJMinus :
    vecJz * vecJMinus - vecJMinus * vecJz = -vecJMinus := by
  ext i j
  rw [vecJz_def, vecJMinus_def]
  fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

/-- `[vecJPlus, vecJMinus] = vecJz`. -/
theorem vecJPlus_comm_vecJMinus :
    vecJPlus * vecJMinus - vecJMinus * vecJPlus = vecJz := by
  ext i j
  rw [vecJPlus_def, vecJMinus_def, vecJz_def]
  fin_cases i <;> fin_cases j <;>
    simp [Complex.ext_iff, neg_one_div_sqrt2, inv_sqrt2_mul_self] <;> norm_num

/-- Spin-1 `J_z`-eigenvector `e₀ = (0, 0, 0, 1)ᵀ` (`L1112–L1117`). -/
def vecE0 : Fin 4 → ℂ := ![0, 0, 0, 1]

/-- Definitional unfolding of `vecE0`. -/
theorem vecE0_def : vecE0 = ![0, 0, 0, 1] := by rfl

/-- Spin-1 `J_z`-eigenvector `e_+ = -(1/√2)(0, 1, i, 0)ᵀ` (`L1119–L1124`). -/
def vecEPlus : Fin 4 → ℂ :=
  ![0, -(1 / (Real.sqrt 2 : ℂ)), -(Complex.I / (Real.sqrt 2 : ℂ)), 0]

/-- Definitional unfolding of `vecEPlus`. -/
theorem vecEPlus_def :
    vecEPlus = ![0, -(1 / (Real.sqrt 2 : ℂ)), -(Complex.I / (Real.sqrt 2 : ℂ)), 0] := by rfl

/-- Spin-1 `J_z`-eigenvector `e_- = (1/√2)(0, 1, -i, 0)ᵀ` (`L1126–L1131`). -/
def vecEMinus : Fin 4 → ℂ :=
  ![0, 1 / (Real.sqrt 2 : ℂ), -(Complex.I / (Real.sqrt 2 : ℂ)), 0]

/-- Definitional unfolding of `vecEMinus`. -/
theorem vecEMinus_def :
    vecEMinus = ![0, 1 / (Real.sqrt 2 : ℂ), -(Complex.I / (Real.sqrt 2 : ℂ)), 0] := by rfl

/-- `vecJz *ᵥ vecE0 = 0`. -/
theorem vecJz_mulVec_vecE0 : vecJz *ᵥ vecE0 = 0 := by
  ext i; rw [vecJz_def, vecE0_def]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `vecJPlus *ᵥ vecE0 = vecEPlus`. -/
theorem vecJPlus_mulVec_vecE0 : vecJPlus *ᵥ vecE0 = vecEPlus := by
  ext i; rw [vecJPlus_def, vecE0_def, vecEPlus_def]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.ext_iff, real_sqrt2_div_two,
      neg_one_div_sqrt2]

/-- `vecJMinus *ᵥ vecE0 = vecEMinus`. -/
theorem vecJMinus_mulVec_vecE0 : vecJMinus *ᵥ vecE0 = vecEMinus := by
  ext i; rw [vecJMinus_def, vecE0_def, vecEMinus_def]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.ext_iff, real_sqrt2_div_two,
      neg_one_div_sqrt2]

/-- `vecJz *ᵥ vecEPlus = vecEPlus`. -/
theorem vecJz_mulVec_vecEPlus : vecJz *ᵥ vecEPlus = vecEPlus := by
  ext i; rw [vecJz_def, vecEPlus_def]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.ext_iff, real_sqrt2_div_two]

/-- `vecJz *ᵥ vecEMinus = -vecEMinus`. -/
theorem vecJz_mulVec_vecEMinus : vecJz *ᵥ vecEMinus = -vecEMinus := by
  ext i; rw [vecJz_def, vecEMinus_def]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.ext_iff, real_sqrt2_div_two]

/-- Rest-frame spin-1 vector polarization matrix `u(0)` with columns `(e_+, e_0, e_-)`
(`L1135–L1141`). -/
def uVec0 : Matrix (Fin 4) (Fin 3) ℂ :=
  Matrix.of fun μ σ ↦ match σ with
    | 0 => vecEPlus μ
    | 1 => vecE0 μ
    | 2 => vecEMinus μ

/-- Definitional unfolding of `uVec0`. -/
theorem uVec0_def :
    uVec0 = Matrix.of fun μ σ ↦ match σ with
      | 0 => vecEPlus μ
      | 1 => vecE0 μ
      | 2 => vecEMinus μ := by rfl

/-- `uVec0` intertwines `spin1Jz` with `vecJz`. -/
theorem vecJz_mul_uVec0 : vecJz * uVec0 = uVec0 * spin1Jz := by
  ext μ σ
  rw [vecJz_def, uVec0_def, spin1Jz_def, vecEPlus_def, vecE0_def, vecEMinus_def]
  fin_cases μ <;> fin_cases σ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Complex.ext_iff,
      real_sqrt2_div_two]

/-- `uVec0` intertwines `spin1JPlus` with `vecJPlus`. -/
theorem vecJPlus_mul_uVec0 : vecJPlus * uVec0 = uVec0 * spin1JPlus := by
  ext μ σ
  rw [vecJPlus_def, uVec0_def, spin1JPlus_def, vecEPlus_def, vecE0_def, vecEMinus_def]
  fin_cases μ <;> fin_cases σ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Complex.ext_iff,
      real_sqrt2_div_two, neg_one_div_sqrt2, inv_sqrt2_mul_self]
  norm_num

/-- `uVec0` intertwines `spin1JMinus` with `vecJMinus`. -/
theorem vecJMinus_mul_uVec0 : vecJMinus * uVec0 = uVec0 * spin1JMinus := by
  ext μ σ
  rw [vecJMinus_def, uVec0_def, spin1JMinus_def, vecEPlus_def, vecE0_def, vecEMinus_def]
  fin_cases μ <;> fin_cases σ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Complex.ext_iff,
      real_sqrt2_div_two, neg_one_div_sqrt2, inv_sqrt2_mul_self]
  norm_num

/-- Orthonormality `uVec0ᴴ * uVec0 = 1`. -/
theorem conjTranspose_uVec0_mul_self : uVec0ᴴ * uVec0 = 1 := by
  ext σ τ
  rw [uVec0_def, vecEPlus_def, vecE0_def, vecEMinus_def]
  fin_cases σ <;> fin_cases τ <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, Complex.ext_iff,
      real_sqrt2_div_two, neg_one_div_sqrt2, inv_sqrt2_mul_self] <;> norm_num

/-- Rest-frame spin-1 projector `uVec0 * uVec0ᴴ = diag(0, 1, 1, 1)` (`L1144–L1150`). -/
theorem uVec0_mul_conjTranspose :
    uVec0 * uVec0ᴴ = Matrix.diagonal (![0, 1, 1, 1] : Fin 4 → ℂ) := by
  ext μ ν
  rw [uVec0_def, vecEPlus_def, vecE0_def, vecEMinus_def]
  fin_cases μ <;> fin_cases ν <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, Complex.ext_iff,
      real_sqrt2_div_two, neg_one_div_sqrt2, inv_sqrt2_mul_self] <;> norm_num

/-- Counterexample witnessing the normalization inconsistency between the printed `1 / √2`-scaled
3×3 spin-1 raising matrix and the 4-vector raising generator `vecJPlus` via `uVec0`: scaling
`spin1JPlus` by `1 / √2` fails to intertwine with `vecJPlus`. -/
theorem erratum_spin1_ladder_inconsistent :
    vecJPlus * uVec0 ≠ uVec0 * ((1 / (Real.sqrt 2 : ℂ)) • spin1JPlus) := by
  intro h
  have h1 : uVec0 * spin1JPlus = (1 / (Real.sqrt 2 : ℂ)) • (uVec0 * spin1JPlus) :=
    calc uVec0 * spin1JPlus
        = vecJPlus * uVec0 := vecJPlus_mul_uVec0.symm
      _ = uVec0 * ((1 / (Real.sqrt 2 : ℂ)) • spin1JPlus) := h
      _ = (1 / (Real.sqrt 2 : ℂ)) • (uVec0 * spin1JPlus) := Matrix.mul_smul _ _ _
  have h2 : spin1JPlus = (1 / (Real.sqrt 2 : ℂ)) • spin1JPlus := by
    have hm := congrArg (fun M ↦ uVec0ᴴ * M) h1
    simpa [← Matrix.mul_assoc, conjTranspose_uVec0_mul_self, Matrix.mul_smul] using hm
  have he := congrFun₂ h2 0 1
  simp [spin1JPlus_def] at he

/-! ### 5. Repaired Symmetric Traceless Rank-2 Tensor and Spin-1 Polynomial -/

/-- Repaired symmetric traceless Lorentz-covariant rank-2 tensor (`L1153` repaired):
`S^{μρ; ν}_σ = (1/2)(g^{μν} δ^ρ_σ + g^{ρν} δ^μ_σ) - (1/4) g^{μρ} δ^ν_σ`. -/
def vecGamma2 (μ ρ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun ν σ ↦
    (1 / 2 : ℂ) * ((minkowskiMetric μ ν : ℂ) * (if ρ = σ then 1 else 0) +
      (minkowskiMetric ρ ν : ℂ) * (if μ = σ then 1 else 0)) -
    (1 / 4 : ℂ) * (minkowskiMetric μ ρ : ℂ) * (if ν = σ then 1 else 0)

/-- Definitional unfolding of `vecGamma2`. -/
theorem vecGamma2_def (μ ρ : Fin 4) :
    vecGamma2 μ ρ = Matrix.of fun ν σ ↦
      (1 / 2 : ℂ) * ((minkowskiMetric μ ν : ℂ) * (if ρ = σ then 1 else 0) +
        (minkowskiMetric ρ ν : ℂ) * (if μ = σ then 1 else 0)) -
      (1 / 4 : ℂ) * (minkowskiMetric μ ρ : ℂ) * (if ν = σ then 1 else 0) := by rfl

@[simp]
theorem vecGamma2_apply (μ ρ ν σ : Fin 4) :
    vecGamma2 μ ρ ν σ =
      (1 / 2 : ℂ) * ((minkowskiMetric μ ν : ℂ) * (if ρ = σ then 1 else 0) +
        (minkowskiMetric ρ ν : ℂ) * (if μ = σ then 1 else 0)) -
      (1 / 4 : ℂ) * (minkowskiMetric μ ρ : ℂ) * (if ν = σ then 1 else 0) := by rfl

/-- Symmetry `vecGamma2 μ ρ = vecGamma2 ρ μ`. -/
theorem vecGamma2_symm (μ ρ : Fin 4) : vecGamma2 μ ρ = vecGamma2 ρ μ := by
  ext ν σ
  simp only [vecGamma2_apply, minkowskiMetric_apply, TauCeti.minkowskiDual_symm μ ρ]
  ring

/-- Minkowski tracelessness `∑ μ, g_{μμ} vecGamma2 μ μ = 0`. -/
theorem vecGamma2_traceless :
    ∑ μ : Fin 4, (minkowskiMetric μ μ : ℂ) • vecGamma2 μ μ = 0 := by
  ext ν σ
  fin_cases ν <;> fin_cases σ <;>
    simp [Matrix.sum_apply, Fin.sum_univ_four, minkowskiMetric_apply,
      TauCeti.minkowskiDual_def] <;> norm_num

private lemma lorentzMatrix_mul_metric_mul_transpose (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    lorentzMatrix Λ * minkowskiMetric * (lorentzMatrix Λ)ᵀ = minkowskiMetric := by
  have h1 := lorentzMatrix_inv Λ
  have hinv : lorentzMatrix Λ * lorentzMatrix Λ⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  calc lorentzMatrix Λ * minkowskiMetric * (lorentzMatrix Λ)ᵀ
      = lorentzMatrix Λ * (minkowskiMetric * (lorentzMatrix Λ)ᵀ * minkowskiMetric) *
          minkowskiMetric := by
        simp only [Matrix.mul_assoc, minkowskiMetric_mul_self, Matrix.mul_one]
    _ = (lorentzMatrix Λ * lorentzMatrix Λ⁻¹) * minkowskiMetric := by rw [← h1, Matrix.mul_assoc]
    _ = minkowskiMetric := by rw [hinv, Matrix.one_mul]

/-- Lorentz covariance of `vecGamma2` (`L1157`):
`L * vecGamma2 a b * L⁻¹ = ∑ μ ρ, (L⁻¹ a μ * L⁻¹ b ρ) • vecGamma2 μ ρ`. -/
theorem vecGamma2_covariant (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a b : Fin 4) :
    (lorentzMatrix Λ).map Complex.ofReal * vecGamma2 a b *
        (lorentzMatrix Λ⁻¹).map Complex.ofReal =
      ∑ μ : Fin 4, ∑ ρ : Fin 4,
        ((lorentzMatrix Λ⁻¹ a μ : ℂ) * (lorentzMatrix Λ⁻¹ b ρ : ℂ)) • vecGamma2 μ ρ := by
  set L : Matrix (Fin 4) (Fin 4) ℂ := (lorentzMatrix Λ).map Complex.ofReal
  set Linv : Matrix (Fin 4) (Fin 4) ℂ := (lorentzMatrix Λ⁻¹).map Complex.ofReal
  have hLinv_mul : L * Linv = 1 := by
    have hR : lorentzMatrix Λ * lorentzMatrix Λ⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    ext i j
    have hij := congrFun₂ hR i j
    simp only [Matrix.mul_apply, Matrix.one_apply] at hij
    simp only [L, Linv, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, hij]
    split_ifs <;> simp
  have hLg : ∀ ν c : Fin 4,
      ∑ α : Fin 4, L ν α * (minkowskiMetric c α : ℂ) =
        ∑ μ : Fin 4, (lorentzMatrix Λ⁻¹ c μ : ℂ) * (minkowskiMetric μ ν : ℂ) := by
    intro ν c
    have hR' : lorentzMatrix Λ * minkowskiMetric = minkowskiMetric * (lorentzMatrix Λ⁻¹)ᵀ := by
      have hi := lorentzMatrix_inv Λ⁻¹
      rw [inv_inv] at hi
      calc lorentzMatrix Λ * minkowskiMetric
          = (minkowskiMetric * (lorentzMatrix Λ⁻¹)ᵀ * minkowskiMetric) * minkowskiMetric := by
            rw [hi]
        _ = minkowskiMetric * (lorentzMatrix Λ⁻¹)ᵀ := by
            rw [Matrix.mul_assoc, minkowskiMetric_mul_self, Matrix.mul_one]
    have hEntry := congrFun₂ (congrArg (Matrix.map · Complex.ofReal) hR') ν c
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Complex.ofReal_sum, Complex.ofReal_mul] at hEntry
    convert hEntry using 1
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [minkowskiMetric_apply, minkowskiMetric_apply, TauCeti.minkowskiDual_symm c α]; rfl
    · refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [minkowskiMetric_apply, minkowskiMetric_apply, TauCeti.minkowskiDual_symm μ ν]; ring
  have hmetric : ∑ μ : Fin 4, ∑ ρ : Fin 4,
      (lorentzMatrix Λ⁻¹ a μ : ℂ) * (lorentzMatrix Λ⁻¹ b ρ : ℂ) * (minkowskiMetric μ ρ : ℂ) =
      (minkowskiMetric a b : ℂ) := by
    have hR := congrFun₂ (congrArg (Matrix.map · Complex.ofReal)
      (lorentzMatrix_mul_metric_mul_transpose Λ⁻¹)) a b
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul] at hR
    rw [← hR]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ρ _ ↦ ?_
    ring
  ext ν σ
  have hterm1 : ∑ α : Fin 4, ∑ β : Fin 4,
      L ν α * ((minkowskiMetric a α : ℂ) * (if b = β then 1 else 0)) * Linv β σ =
      ∑ μ : Fin 4, ∑ ρ : Fin 4,
        (lorentzMatrix Λ⁻¹ a μ : ℂ) * (lorentzMatrix Λ⁻¹ b ρ : ℂ) *
          ((minkowskiMetric μ ν : ℂ) * (if ρ = σ then 1 else 0)) := by
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, ← Finset.sum_mul]
    rw [hLg ν a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Linv, Matrix.map_apply]
    ring
  have hterm2 : ∑ α : Fin 4, ∑ β : Fin 4,
      L ν α * ((minkowskiMetric b α : ℂ) * (if a = β then 1 else 0)) * Linv β σ =
      ∑ μ : Fin 4, ∑ ρ : Fin 4,
        (lorentzMatrix Λ⁻¹ a μ : ℂ) * (lorentzMatrix Λ⁻¹ b ρ : ℂ) *
          ((minkowskiMetric ρ ν : ℂ) * (if μ = σ then 1 else 0)) := by
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, ← Finset.sum_mul]
    rw [hLg ν b, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Linv, Matrix.map_apply]
    ring
  have hterm3 : ∑ α : Fin 4, ∑ β : Fin 4,
      L ν α * ((minkowskiMetric a b : ℂ) * (if α = β then 1 else 0)) * Linv β σ =
      ∑ μ : Fin 4, ∑ ρ : Fin 4,
        (lorentzMatrix Λ⁻¹ a μ : ℂ) * (lorentzMatrix Λ⁻¹ b ρ : ℂ) *
          ((minkowskiMetric μ ρ : ℂ) * (if ν = σ then 1 else 0)) := by
    have hL1 : ∑ α : Fin 4, L ν α * Linv α σ = if ν = σ then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hLinv_mul ν σ
    calc ∑ α : Fin 4, ∑ β : Fin 4,
          L ν α * ((minkowskiMetric a b : ℂ) * (if α = β then 1 else 0)) * Linv β σ
        = (minkowskiMetric a b : ℂ) * ∑ α : Fin 4, L ν α * Linv α σ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          ring
      _ = (minkowskiMetric a b : ℂ) * (if ν = σ then 1 else 0) := by rw [hL1]
      _ = (∑ μ : Fin 4, ∑ ρ : Fin 4,
            (lorentzMatrix Λ⁻¹ a μ : ℂ) * (lorentzMatrix Λ⁻¹ b ρ : ℂ) *
              (minkowskiMetric μ ρ : ℂ)) * (if ν = σ then 1 else 0) := by rw [hmetric]
      _ = _ := by
          simp only [Finset.sum_mul, mul_assoc]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecGamma2_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have hLHS : ∑ α : Fin 4, ∑ β : Fin 4,
      L ν α * ((1 / 2 : ℂ) * ((minkowskiMetric a α : ℂ) * (if b = β then 1 else 0) +
        (minkowskiMetric b α : ℂ) * (if a = β then 1 else 0)) -
        (1 / 4 : ℂ) * (minkowskiMetric a b : ℂ) * (if α = β then 1 else 0)) * Linv β σ =
      (1 / 2 : ℂ) * (∑ α : Fin 4, ∑ β : Fin 4,
          L ν α * ((minkowskiMetric a α : ℂ) * (if b = β then 1 else 0)) * Linv β σ) +
      (1 / 2 : ℂ) * (∑ α : Fin 4, ∑ β : Fin 4,
          L ν α * ((minkowskiMetric b α : ℂ) * (if a = β then 1 else 0)) * Linv β σ) -
      (1 / 4 : ℂ) * (∑ α : Fin 4, ∑ β : Fin 4,
          L ν α * ((minkowskiMetric a b : ℂ) * (if α = β then 1 else 0)) * Linv β σ) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    ring
  have hRHS : ∑ μ : Fin 4, ∑ ρ : Fin 4,
      (lorentzMatrix Λ⁻¹ a μ : ℂ) * (lorentzMatrix Λ⁻¹ b ρ : ℂ) *
        ((1 / 2 : ℂ) * ((minkowskiMetric μ ν : ℂ) * (if ρ = σ then 1 else 0) +
          (minkowskiMetric ρ ν : ℂ) * (if μ = σ then 1 else 0)) -
          (1 / 4 : ℂ) * (minkowskiMetric μ ρ : ℂ) * (if ν = σ then 1 else 0)) =
      (1 / 2 : ℂ) * (∑ μ : Fin 4, ∑ ρ : Fin 4,
          (lorentzMatrix Λ⁻¹ a μ : ℂ) * (lorentzMatrix Λ⁻¹ b ρ : ℂ) *
            ((minkowskiMetric μ ν : ℂ) * (if ρ = σ then 1 else 0))) +
      (1 / 2 : ℂ) * (∑ μ : Fin 4, ∑ ρ : Fin 4,
          (lorentzMatrix Λ⁻¹ a μ : ℂ) * (lorentzMatrix Λ⁻¹ b ρ : ℂ) *
            ((minkowskiMetric ρ ν : ℂ) * (if μ = σ then 1 else 0))) -
      (1 / 4 : ℂ) * (∑ μ : Fin 4, ∑ ρ : Fin 4,
          (lorentzMatrix Λ⁻¹ a μ : ℂ) * (lorentzMatrix Λ⁻¹ b ρ : ℂ) *
            ((minkowskiMetric μ ρ : ℂ) * (if ν = σ then 1 else 0))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ρ _ ↦ ?_
    ring
  rw [hLHS, hRHS, hterm1, hterm2, hterm3]

/-- Rest-frame decomposition `diag(0, 1, 1, 1) = (3/4) I₄ + vecGamma2 0 0` (`L1168–L1176`
repaired). -/
theorem piVec0_decomp :
    Matrix.diagonal (![0, 1, 1, 1] : Fin 4 → ℂ) =
      (3 / 4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + vecGamma2 0 0 := by
  ext ν σ
  fin_cases ν <;> fin_cases σ <;>
    simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def] <;> norm_num

/-- Vector twisted spin-sum polynomial `(3/4) I₄ + m⁻² p_μ p_ρ vecGamma2 μ ρ`. -/
def vecTwistedPoly (m : ℝ) : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℂ) :=
  Matrix.of fun ν σ ↦
    MvPolynomial.C ((3 / 4 : ℂ) * (if ν = σ then 1 else 0)) +
      ∑ μ : Fin 4, ∑ ρ : Fin 4,
        MvPolynomial.C (((m : ℂ) ^ 2)⁻¹ * (minkowskiMetric μ μ : ℂ) *
          (minkowskiMetric ρ ρ : ℂ) * vecGamma2 μ ρ ν σ) *
          (MvPolynomial.X μ * MvPolynomial.X ρ)

/-- Definitional unfolding of `vecTwistedPoly`. -/
theorem vecTwistedPoly_def (m : ℝ) :
    vecTwistedPoly m = Matrix.of fun ν σ ↦
      MvPolynomial.C ((3 / 4 : ℂ) * (if ν = σ then 1 else 0)) +
        ∑ μ : Fin 4, ∑ ρ : Fin 4,
          MvPolynomial.C (((m : ℂ) ^ 2)⁻¹ * (minkowskiMetric μ μ : ℂ) *
            (minkowskiMetric ρ ρ : ℂ) * vecGamma2 μ ρ ν σ) *
            (MvPolynomial.X μ * MvPolynomial.X ρ) := by rfl

/-- Proca four-momentum polynomial `δ^ν_σ + m⁻² p^ν p_σ`. -/
def vecProcaPoly (m : ℝ) : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℂ) :=
  Matrix.of fun ν σ ↦
    MvPolynomial.C (if ν = σ then 1 else 0) +
      MvPolynomial.C (((m : ℂ) ^ 2)⁻¹ * (minkowskiMetric σ σ : ℂ)) *
        (MvPolynomial.X ν * MvPolynomial.X σ)

/-- Definitional unfolding of `vecProcaPoly`. -/
theorem vecProcaPoly_def (m : ℝ) :
    vecProcaPoly m = Matrix.of fun ν σ ↦
      MvPolynomial.C (if ν = σ then 1 else 0) +
        MvPolynomial.C (((m : ℂ) ^ 2)⁻¹ * (minkowskiMetric σ σ : ℂ)) *
          (MvPolynomial.X ν * MvPolynomial.X σ) := by rfl

private lemma minkowskiMetric_eq_ite (μ ν : Fin 4) :
    (minkowskiMetric μ ν : ℂ) = if μ = ν then (minkowskiMetric μ μ : ℂ) else 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def]

private lemma minkowskiMetric_diag_sq_complex (μ : Fin 4) :
    (minkowskiMetric μ μ : ℂ) * (minkowskiMetric μ μ : ℂ) = 1 := by
  fin_cases μ <;> simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def]

private lemma minkowskiMetric_diag_mul_eq (v : Fin 4 → ℝ) (μ : Fin 4) :
    (minkowskiMetric μ μ : ℂ) * (v μ : ℂ) = (lowerIndex v μ : ℂ) := by
  fin_cases μ <;> simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def, lowerIndex_apply]

/-- Exact polynomial identity: `vecTwistedPoly m` differs from `vecProcaPoly m` by
`-(1/4) m⁻² kleinGordonPoly m • I₄`. -/
theorem vecTwistedPoly_eq_vecProcaPoly_sub_kleinGordon {m : ℝ} (hm : m ≠ 0) (ν σ : Fin 4) :
    vecTwistedPoly m ν σ =
      vecProcaPoly m ν σ -
        MvPolynomial.C ((1 / 4 : ℂ) * ((m : ℂ) ^ 2)⁻¹ * (if ν = σ then 1 else 0)) *
          kleinGordonPoly m := by
  set c : ℂ := ((m : ℂ) ^ 2)⁻¹
  set δ : ℂ := if ν = σ then 1 else 0
  have hm2 : (m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hm)
  have hcm2 : c * (m : ℂ) ^ 2 = 1 := inv_mul_cancel₀ hm2
  have hS1 : ∑ μ : Fin 4, ∑ ρ : Fin 4,
      MvPolynomial.C (c * (minkowskiMetric μ μ : ℂ) * (minkowskiMetric ρ ρ : ℂ) *
          ((minkowskiMetric μ ν : ℂ) * (if ρ = σ then 1 else 0))) *
        (MvPolynomial.X μ * MvPolynomial.X ρ) =
      MvPolynomial.C (c * (minkowskiMetric σ σ : ℂ)) * (MvPolynomial.X ν * MvPolynomial.X σ) := by
    have hinner (μ : Fin 4) : ∑ ρ : Fin 4,
        MvPolynomial.C (c * (minkowskiMetric μ μ : ℂ) * (minkowskiMetric ρ ρ : ℂ) *
            ((minkowskiMetric μ ν : ℂ) * (if ρ = σ then 1 else 0))) *
          (MvPolynomial.X μ * MvPolynomial.X ρ) =
        if μ = ν then MvPolynomial.C (c * (minkowskiMetric σ σ : ℂ)) *
          (MvPolynomial.X μ * MvPolynomial.X σ) else 0 := by
      simp_rw [minkowskiMetric_eq_ite μ ν]
      by_cases hμν : μ = ν
      · subst hμν
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single σ]
        · simp only [↓reduceIte, mul_one]
          have hsq := minkowskiMetric_diag_sq_complex μ
          have hcoeff : c * (minkowskiMetric μ μ : ℂ) * (minkowskiMetric σ σ : ℂ) *
              (minkowskiMetric μ μ : ℂ) = c * (minkowskiMetric σ σ : ℂ) := by
            linear_combination c * (minkowskiMetric σ σ : ℂ) * hsq
          rw [hcoeff]
        · intro ρ _ hρσ; simp [hρσ]
        · intro h; exact (h (Finset.mem_univ σ)).elim
      · simp [hμν]
    simp_rw [hinner]
    simp
  have hS2 : ∑ μ : Fin 4, ∑ ρ : Fin 4,
      MvPolynomial.C (c * (minkowskiMetric μ μ : ℂ) * (minkowskiMetric ρ ρ : ℂ) *
          ((minkowskiMetric ρ ν : ℂ) * (if μ = σ then 1 else 0))) *
        (MvPolynomial.X μ * MvPolynomial.X ρ) =
      MvPolynomial.C (c * (minkowskiMetric σ σ : ℂ)) * (MvPolynomial.X ν * MvPolynomial.X σ) := by
    rw [Finset.sum_comm]
    have hinner (ρ : Fin 4) : ∑ μ : Fin 4,
        MvPolynomial.C (c * (minkowskiMetric μ μ : ℂ) * (minkowskiMetric ρ ρ : ℂ) *
            ((minkowskiMetric ρ ν : ℂ) * (if μ = σ then 1 else 0))) *
          (MvPolynomial.X μ * MvPolynomial.X ρ) =
        if ρ = ν then MvPolynomial.C (c * (minkowskiMetric σ σ : ℂ)) *
          (MvPolynomial.X ν * MvPolynomial.X σ) else 0 := by
      simp_rw [minkowskiMetric_eq_ite ρ ν]
      by_cases hρν : ρ = ν
      · subst hρν
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single σ]
        · simp only [↓reduceIte, mul_one]
          have hsq := minkowskiMetric_diag_sq_complex ρ
          have hcoeff : c * (minkowskiMetric σ σ : ℂ) * (minkowskiMetric ρ ρ : ℂ) *
              (minkowskiMetric ρ ρ : ℂ) = c * (minkowskiMetric σ σ : ℂ) := by
            linear_combination c * (minkowskiMetric σ σ : ℂ) * hsq
          rw [hcoeff, mul_comm (MvPolynomial.X σ)]
        · intro μ _ hμσ; simp [hμσ]
        · intro h; exact (h (Finset.mem_univ σ)).elim
      · simp [hρν]
    simp_rw [hinner]
    simp
  have hS3 : ∑ μ : Fin 4, ∑ ρ : Fin 4,
      MvPolynomial.C (c * (minkowskiMetric μ μ : ℂ) * (minkowskiMetric ρ ρ : ℂ) *
          ((minkowskiMetric μ ρ : ℂ) * δ)) *
        (MvPolynomial.X μ * MvPolynomial.X ρ) =
      MvPolynomial.C (c * δ) * (kleinGordonPoly m - MvPolynomial.C ((m : ℂ) ^ 2)) := by
    have hinner (μ : Fin 4) : ∑ ρ : Fin 4,
        MvPolynomial.C (c * (minkowskiMetric μ μ : ℂ) * (minkowskiMetric ρ ρ : ℂ) *
            ((minkowskiMetric μ ρ : ℂ) * δ)) *
          (MvPolynomial.X μ * MvPolynomial.X ρ) =
        MvPolynomial.C (c * δ) *
          (MvPolynomial.C (minkowskiMetric μ μ : ℂ) * (MvPolynomial.X μ) ^ 2) := by
      rw [Finset.sum_eq_single μ]
      · have hsq := minkowskiMetric_diag_sq_complex μ
        have hcoeff : c * (minkowskiMetric μ μ : ℂ) * (minkowskiMetric μ μ : ℂ) *
            ((minkowskiMetric μ μ : ℂ) * δ) =
            (c * δ) * (minkowskiMetric μ μ : ℂ) := by
          linear_combination c * δ * (minkowskiMetric μ μ : ℂ) * hsq
        rw [hcoeff, map_mul, pow_two]
        ring
      · intro ρ _ hρμ
        rw [minkowskiMetric_eq_ite μ ρ]
        simp [Ne.symm hρμ]
      · intro h; exact (h (Finset.mem_univ μ)).elim
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_four, kleinGordonPoly_def]
    have hm0 : (minkowskiMetric 0 0 : ℂ) = -1 := by
      simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def]
    have hm1 : (minkowskiMetric 1 1 : ℂ) = 1 := by
      simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def]
    have hm2' : (minkowskiMetric 2 2 : ℂ) = 1 := by
      simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def]
    have hm3 : (minkowskiMetric 3 3 : ℂ) = 1 := by
      simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def]
    rw [hm0, hm1, hm2', hm3]
    simp only [map_neg, map_one]
    ring
  rw [vecTwistedPoly_def, vecProcaPoly_def]
  simp only [Matrix.of_apply, vecGamma2_apply]
  have hsplit : ∑ μ : Fin 4, ∑ ρ : Fin 4,
      MvPolynomial.C (c * (minkowskiMetric μ μ : ℂ) * (minkowskiMetric ρ ρ : ℂ) *
        ((1 / 2 : ℂ) * ((minkowskiMetric μ ν : ℂ) * (if ρ = σ then 1 else 0) +
          (minkowskiMetric ρ ν : ℂ) * (if μ = σ then 1 else 0)) -
          (1 / 4 : ℂ) * (minkowskiMetric μ ρ : ℂ) * δ)) *
        (MvPolynomial.X μ * MvPolynomial.X ρ) =
      MvPolynomial.C (1 / 2 : ℂ) * (∑ μ : Fin 4, ∑ ρ : Fin 4,
          MvPolynomial.C (c * (minkowskiMetric μ μ : ℂ) * (minkowskiMetric ρ ρ : ℂ) *
            ((minkowskiMetric μ ν : ℂ) * (if ρ = σ then 1 else 0))) *
            (MvPolynomial.X μ * MvPolynomial.X ρ)) +
      MvPolynomial.C (1 / 2 : ℂ) * (∑ μ : Fin 4, ∑ ρ : Fin 4,
          MvPolynomial.C (c * (minkowskiMetric μ μ : ℂ) * (minkowskiMetric ρ ρ : ℂ) *
            ((minkowskiMetric ρ ν : ℂ) * (if μ = σ then 1 else 0))) *
            (MvPolynomial.X μ * MvPolynomial.X ρ)) -
      MvPolynomial.C (1 / 4 : ℂ) * (∑ μ : Fin 4, ∑ ρ : Fin 4,
          MvPolynomial.C (c * (minkowskiMetric μ μ : ℂ) * (minkowskiMetric ρ ρ : ℂ) *
            ((minkowskiMetric μ ρ : ℂ) * δ)) *
            (MvPolynomial.X μ * MvPolynomial.X ρ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp only [← mul_assoc, ← MvPolynomial.C_mul, ← add_mul, ← sub_mul, ← MvPolynomial.C_add,
      ← MvPolynomial.C_sub]
    congr 3
    ring
  rw [hsplit, hS1, hS2, hS3]
  have hC1 : MvPolynomial.C ((3 / 4 : ℂ) * δ) +
      MvPolynomial.C (1 / 4 : ℂ) * MvPolynomial.C (c * δ) * MvPolynomial.C ((m : ℂ) ^ 2) =
      (MvPolynomial.C δ : MvPolynomial (Fin 4) ℂ) := by
    simp only [← MvPolynomial.C_mul, ← MvPolynomial.C_add]
    congr 1
    linear_combination (1 / 4 : ℂ) * δ * hcm2
  have hC2 : MvPolynomial.C (1 / 2 : ℂ) + MvPolynomial.C (1 / 2 : ℂ) =
      (1 : MvPolynomial (Fin 4) ℂ) := by
    rw [← MvPolynomial.C_add]
    norm_num
  have hC3 : MvPolynomial.C (1 / 4 : ℂ) * MvPolynomial.C (c * δ) =
      (MvPolynomial.C ((1 / 4 : ℂ) * c * δ) : MvPolynomial (Fin 4) ℂ) := by
    rw [← MvPolynomial.C_mul, mul_assoc]
  change MvPolynomial.C ((3 / 4 : ℂ) * δ) + _ =
    MvPolynomial.C δ +
      MvPolynomial.C (c * (minkowskiMetric σ σ : ℂ)) * (MvPolynomial.X ν * MvPolynomial.X σ) -
      MvPolynomial.C ((1 / 4 : ℂ) * c * δ) * kleinGordonPoly m
  linear_combination hC1 +
    (MvPolynomial.C (c * (minkowskiMetric σ σ : ℂ)) * (MvPolynomial.X ν * MvPolynomial.X σ)) * hC2 -
    kleinGordonPoly m * hC3

/-- On the mass shell, `vecTwistedPoly m` evaluates to `δ^ν_σ + m⁻² p^ν p_σ` (matching
`vecProcaPoly m`). -/
theorem vecSpinSumPoly_on_massShell {m : ℝ} (hm : m ≠ 0) (p : Fin 3 → ℝ) (ν σ : Fin 4) :
    MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ)) (vecTwistedPoly m ν σ) =
      (if ν = σ then 1 else 0) +
        ((m : ℂ) ^ 2)⁻¹ * (massShellVec m p ν : ℂ) * (lowerIndex (massShellVec m p) σ : ℂ) := by
  rw [vecTwistedPoly_eq_vecProcaPoly_sub_kleinGordon hm ν σ, map_sub, map_mul,
    eval_kleinGordonPoly_massShellVec, mul_zero, sub_zero, vecProcaPoly_def, Matrix.of_apply]
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [← minkowskiMetric_diag_mul_eq]
  ring

/-! ### 6. Lorenz Condition and Repaired Proca Equation -/

/-- Contravariant partial derivative `∂^μ f = g^{μμ} ∂_μ f`. -/
def upperPartialDeriv (μ : Fin 4) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  (minkowskiMetric μ μ : ℂ) * partialDeriv μ f x

/-- Definitional unfolding of `upperPartialDeriv`. -/
theorem upperPartialDeriv_def (μ : Fin 4) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    upperPartialDeriv μ f x = (minkowskiMetric μ μ : ℂ) * partialDeriv μ f x := by rfl

/-- Minkowski d'Alembertian `□ f = ∑ μ, ∂_μ ∂^μ f = -∂_0² f + ∇² f` in signature `(-, +, +, +)`.
-/
def dalembertian (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  ∑ μ : Fin 4, partialDeriv μ (upperPartialDeriv μ f) x

/-- Definitional unfolding of `dalembertian`. -/
theorem dalembertian_def (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    dalembertian f x = ∑ μ : Fin 4, partialDeriv μ (upperPartialDeriv μ f) x := by rfl

/-- Four-divergence `∂_μ B^μ` of a complex 4-vector field `B`. -/
def fourDiv (B : (Fin 4 → ℝ) → Fin 4 → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  ∑ μ : Fin 4, partialDeriv μ (fun y ↦ B y μ) x

/-- Definitional unfolding of `fourDiv`. -/
theorem fourDiv_def (B : (Fin 4 → ℝ) → Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    fourDiv B x = ∑ μ : Fin 4, partialDeriv μ (fun y ↦ B y μ) x := by rfl

/-- On an on-shell plane wave `c e^{i p·x}` (`p = massShellVec m k`),
`□(c e^{i p·x}) = m² c e^{i p·x}` in `(-, +, +, +)` signature. -/
theorem dalembertian_exp_pos (m : ℝ) (k : Fin 3 → ℝ) (c : ℂ) (x : Fin 4 → ℝ) :
    dalembertian (fun y ↦ c * Complex.exp (Complex.I * (minkowskiDot (massShellVec m k) y : ℂ))) x =
      (m : ℂ) ^ 2 * (c * Complex.exp (Complex.I * (minkowskiDot (massShellVec m k) x : ℂ))) := by
  rw [dalembertian_def]
  have hterm (μ : Fin 4) :
      partialDeriv μ
          (upperPartialDeriv μ
            (fun y ↦ c * Complex.exp (Complex.I * (minkowskiDot (massShellVec m k) y : ℂ)))) x =
        -(minkowskiMetric μ μ : ℂ) * (massShellVec m k μ : ℂ) ^ 2 *
          (c * Complex.exp (Complex.I * (minkowskiDot (massShellVec m k) x : ℂ))) := by
    have hfn : upperPartialDeriv μ
          (fun y ↦ c * Complex.exp (Complex.I * (minkowskiDot (massShellVec m k) y : ℂ))) =
        fun y ↦ ((minkowskiMetric μ μ : ℂ) *
            (Complex.I * (minkowskiMetric μ μ * massShellVec m k μ : ℂ)) * c) *
          Complex.exp (Complex.I * (minkowskiDot (massShellVec m k) y : ℂ)) := by
      funext y
      rw [upperPartialDeriv_def, partialDeriv_exp_pos]
      ring
    rw [hfn, partialDeriv_exp_pos]
    have hg : (minkowskiMetric μ μ : ℂ) * (minkowskiMetric μ μ : ℂ) = 1 := by
      fin_cases μ <;> simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc Complex.I * (minkowskiMetric μ μ * (massShellVec m k μ : ℂ)) *
          ((minkowskiMetric μ μ : ℂ) *
            (Complex.I * (minkowskiMetric μ μ * (massShellVec m k μ : ℂ))) * c *
            Complex.exp (Complex.I * (minkowskiDot (massShellVec m k) x : ℂ)))
        = (Complex.I * Complex.I) * ((minkowskiMetric μ μ : ℂ) * (minkowskiMetric μ μ : ℂ)) *
            (minkowskiMetric μ μ : ℂ) * (massShellVec m k μ : ℂ) ^ 2 *
            (c * Complex.exp (Complex.I * (minkowskiDot (massShellVec m k) x : ℂ))) := by ring
      _ = -(minkowskiMetric μ μ : ℂ) * (massShellVec m k μ : ℂ) ^ 2 *
            (c * Complex.exp (Complex.I * (minkowskiDot (massShellVec m k) x : ℂ))) := by
          rw [hI2, hg]; ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, Fin.sum_univ_four]
  have hkg := eval_kleinGordonPoly_massShellVec m k
  rw [kleinGordonPoly_def] at hkg
  simp only [map_add, map_neg, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    massShellVec_zero_coord] at hkg
  have hsum : -(minkowskiMetric 0 0 : ℂ) * (massShellVec m k 0 : ℂ) ^ 2 +
      -(minkowskiMetric 1 1 : ℂ) * (massShellVec m k 1 : ℂ) ^ 2 +
      -(minkowskiMetric 2 2 : ℂ) * (massShellVec m k 2 : ℂ) ^ 2 +
      -(minkowskiMetric 3 3 : ℂ) * (massShellVec m k 3 : ℂ) ^ 2 = (m : ℂ) ^ 2 := by
    simp only [minkowskiMetric_apply, TauCeti.minkowskiDual_def]
    norm_num
    linear_combination -hkg
  rw [hsum]

private lemma partialDeriv_eq_fderiv {f : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (μ : Fin 4) :
    partialDeriv μ f x = fderiv ℝ f x (Pi.single μ 1) := by
  rw [partialDeriv_def]
  let g : ℝ → (Fin 4 → ℝ) := fun t ↦ x + (t - x μ) • (Pi.single μ (1 : ℝ) : Fin 4 → ℝ)
  have hupd : (fun t : ℝ ↦ f (Function.update x μ t)) = f ∘ g := by
    funext t
    congr 1
    ext ν
    by_cases hν : ν = μ
    · subst hν; simp [g, Function.update_self]
    · simp [g, Function.update_of_ne hν, Pi.single_eq_of_ne hν]
  have hg : HasDerivAt g (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) (x μ) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - x μ) • (Pi.single μ (1 : ℝ) : Fin 4 → ℝ))
        (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) (x μ) := by
      simpa using ((hasDerivAt_id (x μ)).sub_const (x μ)).smul_const
        (Pi.single μ (1 : ℝ) : Fin 4 → ℝ)
    simpa [g] using h1.const_add x
  have hgx : g (x μ) = x := by simp [g]
  have hcomp : HasDerivAt (f ∘ g) (fderiv ℝ f x (Pi.single μ 1)) (x μ) := by
    have hf' : HasFDerivAt f (fderiv ℝ f x) (g (x μ)) := by rw [hgx]; exact hf.hasFDerivAt
    exact hf'.comp_hasDerivAt (x μ) hg
  rw [hupd, hcomp.deriv]

private lemma contDiff_partialDeriv {f : (Fin 4 → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (μ : Fin 4) : ContDiff ℝ ∞ (partialDeriv μ f) := by
  have heq : partialDeriv μ f =
      fun x ↦ ContinuousLinearMap.apply ℝ ℂ (Pi.single μ (1 : ℝ)) (fderiv ℝ f x) := by
    funext x
    exact partialDeriv_eq_fderiv (hf.differentiable (by simp) x) μ
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single μ (1 : ℝ))).contDiff.comp
    (hf.fderiv_right (m := ∞) (by simp))

private lemma contDiff_upperPartialDeriv {f : (Fin 4 → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (μ : Fin 4) : ContDiff ℝ ∞ (upperPartialDeriv μ f) := by
  change ContDiff ℝ ∞ (fun x ↦ (minkowskiMetric μ μ : ℂ) * partialDeriv μ f x)
  exact contDiff_const.mul (contDiff_partialDeriv hf μ)

private lemma contDiff_dalembertian {f : (Fin 4 → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dalembertian f) := by
  change ContDiff ℝ ∞ (fun x ↦ ∑ μ : Fin 4, partialDeriv μ (upperPartialDeriv μ f) x)
  exact ContDiff.sum fun μ _ ↦ contDiff_partialDeriv (contDiff_upperPartialDeriv hf μ) μ

private lemma contDiff_fourDiv {B : (Fin 4 → ℝ) → Fin 4 → ℂ}
    (hB : ∀ ν, ContDiff ℝ ∞ (fun x ↦ B x ν)) :
    ContDiff ℝ ∞ (fourDiv B) := by
  change ContDiff ℝ ∞ (fun x ↦ ∑ μ : Fin 4, partialDeriv μ (fun y ↦ B y μ) x)
  exact ContDiff.sum fun μ _ ↦ contDiff_partialDeriv (hB μ) μ

private lemma partialDeriv_add {f g : (Fin 4 → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ f y + g y) x = partialDeriv μ f x + partialDeriv μ g x := by
  rw [partialDeriv_eq_fderiv ((hf.add hg).differentiable (by simp) x),
    partialDeriv_eq_fderiv (hf.differentiable (by simp) x),
    partialDeriv_eq_fderiv (hg.differentiable (by simp) x),
    fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private lemma partialDeriv_sub {f g : (Fin 4 → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ f y - g y) x = partialDeriv μ f x - partialDeriv μ g x := by
  rw [partialDeriv_eq_fderiv ((hf.sub hg).differentiable (by simp) x),
    partialDeriv_eq_fderiv (hf.differentiable (by simp) x),
    partialDeriv_eq_fderiv (hg.differentiable (by simp) x),
    fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private lemma partialDeriv_const_mul {f : (Fin 4 → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) (c : ℂ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ c * f y) x = c * partialDeriv μ f x := by
  have hfn : (fun y ↦ c * f y) = c • f := funext fun y ↦ (smul_eq_mul c (f y)).symm
  have hsmul : DifferentiableAt ℝ (c • f) x := (hf.const_smul c).differentiable (by simp) x
  rw [hfn, partialDeriv_eq_fderiv hsmul, partialDeriv_eq_fderiv (hf.differentiable (by simp) x)]
  have h := fderiv_const_smul (hf.differentiable (by simp) x) c
  simpa [smul_eq_mul] using congrArg (fun L ↦ L (Pi.single μ (1 : ℝ))) h

private lemma partialDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin 4 → ℝ) → ℂ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialDeriv μ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [partialDeriv_def]
  | insert a s ha ih =>
    have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ ∞ (fun y ↦ ∑ i ∈ s, f i y) :=
      ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      funext y; exact Finset.sum_insert ha
    rw [hfn, partialDeriv_add hfa hfs μ x, Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Schwarz symmetry of mixed coordinate partial derivatives for smooth `C^∞` functions on `ℝ⁴`. -/
theorem partialDeriv_comm {f : (Fin 4 → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (partialDeriv ν f) x = partialDeriv ν (partialDeriv μ f) x := by
  have heq (α : Fin 4) : partialDeriv α f =
      fun y ↦ ContinuousLinearMap.apply ℝ ℂ (Pi.single α (1 : ℝ)) (fderiv ℝ f y) := by
    funext y; exact partialDeriv_eq_fderiv (hf.differentiable (by simp) y) α
  have h2 (α β : Fin 4) :
      partialDeriv α (partialDeriv β f) x =
        fderiv ℝ (fderiv ℝ f) x (Pi.single α 1) (Pi.single β 1) := by
    rw [partialDeriv_eq_fderiv ((contDiff_partialDeriv hf β).differentiable (by simp) x), heq β]
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    have hcomp := (ContinuousLinearMap.apply ℝ ℂ (Pi.single β (1 : ℝ))).hasFDerivAt.comp x
      hfd.hasFDerivAt
    exact congrArg (fun L ↦ L (Pi.single α (1 : ℝ))) hcomp.fderiv
  rw [h2 μ ν, h2 ν μ]
  have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  exact hsym.eq (Pi.single μ 1) (Pi.single ν 1)

private lemma dalembertian_fourDiv_eq {B : (Fin 4 → ℝ) → Fin 4 → ℂ}
    (hB : ∀ ν, ContDiff ℝ ∞ (fun x ↦ B x ν)) (x : Fin 4 → ℝ) :
    dalembertian (fourDiv B) x =
      ∑ ν : Fin 4, partialDeriv ν (dalembertian (fun y ↦ B y ν)) x := by
  rw [dalembertian_def]
  have hfd : fourDiv B = fun z ↦ ∑ ν : Fin 4, partialDeriv ν (fun w ↦ B w ν) z :=
    funext (fourDiv_def B)
  have hL (μ : Fin 4) :
      partialDeriv μ (upperPartialDeriv μ (fourDiv B)) x =
        ∑ ν : Fin 4, partialDeriv μ (upperPartialDeriv μ (fun y ↦ partialDeriv ν (fun z ↦ B z ν) y))
          x := by
    have hup : upperPartialDeriv μ (fourDiv B) =
        fun y ↦ ∑ ν : Fin 4, upperPartialDeriv μ (fun z ↦ partialDeriv ν (fun w ↦ B w ν) z) y := by
      funext y
      rw [upperPartialDeriv_def, hfd, partialDeriv_sum Finset.univ
        (fun ν _ ↦ contDiff_partialDeriv (hB ν) ν) μ y, Finset.mul_sum]
      rfl
    rw [hup, partialDeriv_sum Finset.univ
      (fun ν _ ↦ contDiff_upperPartialDeriv (contDiff_partialDeriv (hB ν) ν) μ)]
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [show dalembertian (fun y ↦ B y ν) =
      fun y ↦ ∑ μ : Fin 4, partialDeriv μ (upperPartialDeriv μ (fun z ↦ B z ν)) y from rfl,
    partialDeriv_sum Finset.univ
      (fun μ _ ↦ contDiff_partialDeriv (contDiff_upperPartialDeriv (hB ν) μ) μ)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hup1 : upperPartialDeriv μ (fun y ↦ partialDeriv ν (fun z ↦ B z ν) y) =
      fun y ↦ (minkowskiMetric μ μ : ℂ) * partialDeriv μ (partialDeriv ν (fun z ↦ B z ν)) y := rfl
  have hup2 : partialDeriv μ (upperPartialDeriv μ (fun z ↦ B z ν)) =
      fun y ↦ (minkowskiMetric μ μ : ℂ) * partialDeriv μ (partialDeriv μ (fun z ↦ B z ν)) y := by
    funext y
    exact partialDeriv_const_mul (contDiff_partialDeriv (hB ν) μ) (minkowskiMetric μ μ : ℂ) μ y
  rw [hup1, hup2,
    partialDeriv_const_mul (contDiff_partialDeriv (contDiff_partialDeriv (hB ν) ν) μ),
    partialDeriv_const_mul (contDiff_partialDeriv (contDiff_partialDeriv (hB ν) μ) μ)]
  congr 1
  have hinner : partialDeriv μ (partialDeriv ν (fun z ↦ B z ν)) =
      partialDeriv ν (partialDeriv μ (fun z ↦ B z ν)) := by
    funext y; exact partialDeriv_comm (hB ν) μ ν y
  rw [hinner, partialDeriv_comm (contDiff_partialDeriv (hB ν) μ) μ ν x]

private lemma covMomentumOp_comm {f : (Fin 4 → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    covMomentumOp μ (covMomentumOp ν f) x =
      -(minkowskiMetric μ μ : ℂ) * (minkowskiMetric ν ν : ℂ) *
        partialDeriv μ (partialDeriv ν f) x := by
  have hfn : covMomentumOp ν f =
      fun y ↦ ((-Complex.I) * (minkowskiMetric ν ν : ℂ)) * partialDeriv ν f y :=
    funext fun y ↦ covMomentumOp_def ν f y
  rw [covMomentumOp_def, hfn, partialDeriv_const_mul (contDiff_partialDeriv hf ν)]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (minkowskiMetric μ μ : ℂ) * (minkowskiMetric ν ν : ℂ) *
    partialDeriv μ (partialDeriv ν f) x * hI2

private lemma monomialDiffOp_pair {f : (Fin 4 → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (ν σ : Fin 4) (x : Fin 4 → ℝ) :
    monomialDiffOp (Finsupp.single ν 1 + Finsupp.single σ 1) f x =
      -(minkowskiMetric ν ν : ℂ) * (minkowskiMetric σ σ : ℂ) *
        partialDeriv ν (partialDeriv σ f) x := by
  have hiter2 (α : Fin 4) (g : (Fin 4 → ℝ) → ℂ) (hg : ContDiff ℝ ∞ g) (y : Fin 4 → ℝ) :
      (covMomentumOp α)^[2] g y =
        -(minkowskiMetric α α : ℂ) * (minkowskiMetric α α : ℂ) *
          partialDeriv α (partialDeriv α g) y := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    exact covMomentumOp_comm hg α α y
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := fun i ↦ by fin_cases i <;> decide
  rw [monomialDiffOp_def]
  rcases h4 ν with rfl | rfl | rfl | rfl <;> rcases h4 σ with rfl | rfl | rfl | rfl <;>
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add, Function.iterate_zero, Function.iterate_one, id_eq]
  all_goals
    first
    | exact hiter2 _ f hf x
    | exact covMomentumOp_comm hf _ _ x
    | (rw [covMomentumOp_comm hf _ _ x, partialDeriv_comm hf _ _ x]; ring)

private lemma evalDiffOp_const_add_quad {f : (Fin 4 → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (a c : ℂ) (ν σ : Fin 4) (x : Fin 4 → ℝ) :
    evalDiffOp (MvPolynomial.C a + MvPolynomial.C c * (MvPolynomial.X ν * MvPolynomial.X σ)) f x =
      a * f x - c * (minkowskiMetric ν ν : ℂ) * (minkowskiMetric σ σ : ℂ) *
        partialDeriv ν (partialDeriv σ f) x := by
  set s₂ : Fin 4 →₀ ℕ := Finsupp.single ν 1 + Finsupp.single σ 1
  set P : MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.C a + MvPolynomial.C c * (MvPolynomial.X ν * MvPolynomial.X σ)
  have hs₂_ne : s₂ ≠ 0 := by
    intro h
    have := congrArg (fun d : Fin 4 →₀ ℕ ↦ d ν) h
    simp [s₂] at this
  have hXmul : MvPolynomial.X ν * MvPolynomial.X σ = (MvPolynomial.monomial s₂ (1 : ℂ)) := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hP : P = MvPolynomial.C a + MvPolynomial.monomial s₂ c := by
    dsimp only [P]
    rw [hXmul, MvPolynomial.C_mul_monomial, mul_one]
  have hcoeff_add (p q : MvPolynomial (Fin 4) ℂ) (s : Fin 4 →₀ ℕ) :
      (p + q).coeff s = p.coeff s + q.coeff s :=
    DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) s
  have hsub : P.support ⊆ ({0, s₂} : Finset (Fin 4 →₀ ℕ)) := by
    intro s hs
    rw [MvPolynomial.mem_support_iff, hP, hcoeff_add, MvPolynomial.coeff_C,
      MvPolynomial.coeff_monomial] at hs
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot.1 h.symm).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hnot.2 h.symm).elim), add_zero] at hs
    exact hs rfl
  rw [evalDiffOp_def, Finset.sum_subset hsub]
  · rw [Finset.sum_pair hs₂_ne.symm, hP, hcoeff_add, hcoeff_add, MvPolynomial.coeff_C,
      MvPolynomial.coeff_C, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp only [↓reduceIte, hs₂_ne, hs₂_ne.symm, add_zero, zero_add]
    rw [monomialDiffOp_pair hf ν σ x]
    have hm0 : monomialDiffOp 0 f x = f x := by simp [monomialDiffOp_def]
    rw [hm0]; ring
  · intro s _ hs; simp [MvPolynomial.notMem_support_iff.mp hs]

/-- Action of the Proca differential operator `vecProcaPoly m` on any smooth 4-vector field `B`:
`((vecProcaPoly m)(-i∂) B)^ν = B^ν - m⁻² ∂^ν (∂_σ B^σ)` (`L1179–L1187`). -/
theorem evalMatrixDiffOp_vecProcaPoly_eq {m : ℝ} {B : (Fin 4 → ℝ) → Fin 4 → ℂ}
    (hB : ∀ ν, ContDiff ℝ ∞ (fun x ↦ B x ν)) (x : Fin 4 → ℝ) (ν : Fin 4) :
    evalMatrixDiffOp (vecProcaPoly m) B x ν =
      B x ν - ((m : ℂ) ^ 2)⁻¹ * upperPartialDeriv ν (fourDiv B) x := by
  rw [evalMatrixDiffOp_def]
  simp only [vecProcaPoly_def, Matrix.of_apply]
  have hterm (σ : Fin 4) :
      evalDiffOp (MvPolynomial.C (if ν = σ then 1 else 0) +
          MvPolynomial.C (((m : ℂ) ^ 2)⁻¹ * (minkowskiMetric σ σ : ℂ)) *
            (MvPolynomial.X ν * MvPolynomial.X σ)) (fun y ↦ B y σ) x =
        (if ν = σ then 1 else 0) * B x σ -
          ((m : ℂ) ^ 2)⁻¹ * (minkowskiMetric ν ν : ℂ) *
            partialDeriv ν (partialDeriv σ (fun y ↦ B y σ)) x := by
    rw [evalDiffOp_const_add_quad (hB σ)]
    have hg : (minkowskiMetric σ σ : ℂ) * (minkowskiMetric σ σ : ℂ) = 1 := by
      fin_cases σ <;> simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def]
    calc (if ν = σ then (1 : ℂ) else 0) * B x σ -
          ((m : ℂ) ^ 2)⁻¹ * (minkowskiMetric σ σ : ℂ) * (minkowskiMetric ν ν : ℂ) *
            (minkowskiMetric σ σ : ℂ) * partialDeriv ν (partialDeriv σ (fun y ↦ B y σ)) x
        = (if ν = σ then (1 : ℂ) else 0) * B x σ -
          ((m : ℂ) ^ 2)⁻¹ * (minkowskiMetric ν ν : ℂ) *
            ((minkowskiMetric σ σ : ℂ) * (minkowskiMetric σ σ : ℂ)) *
            partialDeriv ν (partialDeriv σ (fun y ↦ B y σ)) x := by ring
      _ = _ := by rw [hg]; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ σ : Fin 4, (if ν = σ then (1 : ℂ) else 0) * B x σ = B x ν := by
    simp
  have h2 : ∑ σ : Fin 4, ((m : ℂ) ^ 2)⁻¹ * (minkowskiMetric ν ν : ℂ) *
        partialDeriv ν (partialDeriv σ (fun y ↦ B y σ)) x =
      ((m : ℂ) ^ 2)⁻¹ * upperPartialDeriv ν (fourDiv B) x := by
    rw [upperPartialDeriv_def, show fourDiv B = fun y ↦ ∑ σ : Fin 4,
        partialDeriv σ (fun z ↦ B z σ) y from rfl,
      partialDeriv_sum Finset.univ (fun σ _ ↦ contDiff_partialDeriv (hB σ) σ) ν x,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  rw [h1, h2]

/-- Derivation of the Lorenz condition `∂_μ B^μ = 0` from Klein–Gordon and the spin-1 field
equation `∂^ν (∂_μ B^μ) = 0` (`L1187–L1192`). -/
theorem proca_lorenz_of_field_eq_and_kg {m : ℝ} (hm : m ≠ 0)
    {B : (Fin 4 → ℝ) → Fin 4 → ℂ} (hB : ∀ ν, ContDiff ℝ ∞ (fun x ↦ B x ν))
    (hkg : ∀ x ν, dalembertian (fun y ↦ B y ν) x = (m : ℂ) ^ 2 * B x ν)
    (hfe : ∀ x ν, upperPartialDeriv ν (fourDiv B) x = 0) :
    ∀ x, fourDiv B x = 0 := by
  intro x
  have hdal0 : dalembertian (fourDiv B) x = 0 := by
    rw [dalembertian_def]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    have hzero : upperPartialDeriv ν (fourDiv B) = fun _ ↦ 0 := funext fun y ↦ hfe y ν
    rw [hzero, partialDeriv_def]
    simp
  have hdal_eq : dalembertian (fourDiv B) x = (m : ℂ) ^ 2 * fourDiv B x := by
    rw [dalembertian_fourDiv_eq hB x, fourDiv_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hfn : dalembertian (fun y ↦ B y ν) = fun y ↦ (m : ℂ) ^ 2 * B y ν :=
      funext fun y ↦ hkg y ν
    rw [hfn, partialDeriv_const_mul (hB ν)]
  have hm2 : (m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hm)
  exact (mul_eq_zero.mp (hdal_eq.symm.trans hdal0)).resolve_left hm2

/-- Repaired Proca equation equivalence in signature `(-, +, +, +)` (`L1193–L1196`): for `m ≠ 0`
and any smooth 4-vector field `B`, the Proca equation `∂_μ (∂^μ B^ν - ∂^ν B^μ) - m² B^ν = 0` is
equivalent to Klein–Gordon `□ B^ν - m² B^ν = 0` together with the Lorenz condition `∂_μ B^μ = 0`.
-/
theorem proca_iff_kg_and_lorenz {m : ℝ} (hm : m ≠ 0)
    {B : (Fin 4 → ℝ) → Fin 4 → ℂ} (hB : ∀ ν, ContDiff ℝ ∞ (fun x ↦ B x ν)) :
    (∀ x ν,
        (∑ μ : Fin 4, partialDeriv μ
          (fun y ↦ upperPartialDeriv μ (fun z ↦ B z ν) y -
            upperPartialDeriv ν (fun z ↦ B z μ) y) x) -
        (m : ℂ) ^ 2 * B x ν = 0) ↔
      (∀ x ν, dalembertian (fun y ↦ B y ν) x - (m : ℂ) ^ 2 * B x ν = 0) ∧
      (∀ x, fourDiv B x = 0) := by
  have hrewrite (x : Fin 4 → ℝ) (ν : Fin 4) :
      (∑ μ : Fin 4, partialDeriv μ
          (fun y ↦ upperPartialDeriv μ (fun z ↦ B z ν) y -
            upperPartialDeriv ν (fun z ↦ B z μ) y) x) =
        dalembertian (fun y ↦ B y ν) x - upperPartialDeriv ν (fourDiv B) x := by
    have hsplit (μ : Fin 4) :
        partialDeriv μ (fun y ↦ upperPartialDeriv μ (fun z ↦ B z ν) y -
            upperPartialDeriv ν (fun z ↦ B z μ) y) x =
          partialDeriv μ (upperPartialDeriv μ (fun z ↦ B z ν)) x -
            (minkowskiMetric ν ν : ℂ) * partialDeriv ν (partialDeriv μ (fun z ↦ B z μ)) x := by
      rw [partialDeriv_sub (contDiff_upperPartialDeriv (hB ν) μ)
        (contDiff_upperPartialDeriv (hB μ) ν) μ x]
      congr 1
      change partialDeriv μ (fun y ↦ (minkowskiMetric ν ν : ℂ) * partialDeriv ν (fun z ↦ B z μ) y) x
        = _
      rw [partialDeriv_const_mul (contDiff_partialDeriv (hB μ) ν), partialDeriv_comm (hB μ) μ ν x]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← dalembertian_def, upperPartialDeriv_def,
      show fourDiv B = fun y ↦ ∑ μ : Fin 4, partialDeriv μ (fun z ↦ B z μ) y from rfl,
      partialDeriv_sum Finset.univ (fun μ _ ↦ contDiff_partialDeriv (hB μ) μ) ν x, Finset.mul_sum]
  constructor
  · intro hproca
    have hlor : ∀ x, fourDiv B x = 0 := by
      intro x
      have hdiv0 : ∑ ν : Fin 4, partialDeriv ν
          (fun y ↦ dalembertian (fun z ↦ B z ν) y -
            upperPartialDeriv ν (fourDiv B) y - (m : ℂ) ^ 2 * B y ν) x = 0 := by
        refine Finset.sum_eq_zero fun ν _ ↦ ?_
        have hzero : (fun y ↦ dalembertian (fun z ↦ B z ν) y -
            upperPartialDeriv ν (fourDiv B) y - (m : ℂ) ^ 2 * B y ν) = fun _ ↦ 0 := by
          funext y; rw [← hrewrite y ν]; exact hproca y ν
        rw [hzero, partialDeriv_def]; simp
      have hexp : ∑ ν : Fin 4, partialDeriv ν
          (fun y ↦ dalembertian (fun z ↦ B z ν) y -
            upperPartialDeriv ν (fourDiv B) y - (m : ℂ) ^ 2 * B y ν) x =
          -(m : ℂ) ^ 2 * fourDiv B x := by
        have hsub (ν : Fin 4) :
            partialDeriv ν (fun y ↦ dalembertian (fun z ↦ B z ν) y -
                upperPartialDeriv ν (fourDiv B) y - (m : ℂ) ^ 2 * B y ν) x =
              partialDeriv ν (dalembertian (fun z ↦ B z ν)) x -
                partialDeriv ν (upperPartialDeriv ν (fourDiv B)) x -
                (m : ℂ) ^ 2 * partialDeriv ν (fun z ↦ B z ν) x := by
          have h1 := contDiff_dalembertian (hB ν)
          have h2 := contDiff_upperPartialDeriv (contDiff_fourDiv hB) ν
          have h3 : ContDiff ℝ ∞ (fun y ↦ (m : ℂ) ^ 2 * B y ν) :=
            contDiff_const.mul (hB ν)
          rw [partialDeriv_sub (h1.sub h2) h3 ν x, partialDeriv_sub h1 h2 ν x,
            partialDeriv_const_mul (hB ν)]
        simp_rw [hsub]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← dalembertian_fourDiv_eq hB x,
          ← dalembertian_def, ← Finset.mul_sum, ← fourDiv_def]
        ring
      have hm2 : (m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hm)
      have hneg : -((m : ℂ) ^ 2) * fourDiv B x = 0 := by
        simpa [neg_mul] using hexp.symm.trans hdiv0
      exact (mul_eq_zero.mp hneg).resolve_left (neg_ne_zero.mpr hm2)
    refine ⟨fun x ν ↦ ?_, hlor⟩
    have hup0 : upperPartialDeriv ν (fourDiv B) x = 0 := by
      have hzero : fourDiv B = fun _ ↦ 0 := funext hlor
      rw [upperPartialDeriv_def, hzero, partialDeriv_def]; simp
    have hp := hproca x ν
    rw [hrewrite x ν, hup0, sub_zero] at hp
    exact hp
  · rintro ⟨hkg, hlor⟩ x ν
    have hup0 : upperPartialDeriv ν (fourDiv B) x = 0 := by
      have hzero : fourDiv B = fun _ ↦ 0 := funext hlor
      rw [upperPartialDeriv_def, hzero, partialDeriv_def]; simp
    rw [hrewrite x ν, hup0, sub_zero]
    exact hkg x ν

end Papers.arxiv_2304_11394
