module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Doliwa, "B\"{a}cklund transformations
   as integrable discretization. The geometric approach", arXiv:2308.15959 (v3),
   https://arxiv.org/abs/2308.15959v3, DOI: https://doi.org/10.46298/ocnmp.12215. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15959.FundamentalTransform
public import Papers.arxiv_2308_15959.DiscreteConjugateNets
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Superpositions of Fundamental Transformations and Multidimensional Lattices

This module formalizes the continuous superposition theory of Section 3.4 of Adam Doliwa,
*"Bäcklund transformations as integrable discretization. The geometric approach"*,
`arXiv:2308.15959v3`, under standard Lean axioms.

## Main declarations

* `splitVecData`, `splitVecE`, `splitBlockMatrix`, `schurAdjData`, `schurLinData`, `schurColPot`,
  `schurMatPot`, `schurVecPot`, `isUnit_splitBlockMatrix_iff`,
  `fundamentalTransformSuperposition_eq`: vectorial block-splitting and Schur-complement
  superposition theorem.
* `schurLinData_eq`, `schurAdjData_eq`, `schurColPot_isColPotentialOn`,
  `schurMatPot_isMatrixPotentialOn`, `schurVecPot_isVecPotentialOn`,
  `schurPotentials_unique_on_box`, `schurPotentials_eq_of_eq_at`: differential potential
  consistency and box uniqueness fixing integration constants.
* `fundamentalTransformR_sumComm`, `fundamentalTransformH_sumComm`,
  `fundamentalTransformX_sumComm`, `fundRotationCoeff_sumComm`,
  `fundamentalTransformSuperposition_comm`: order independence of partial fundamental
  transformations.
* `fundSuperposition2R`, `fundSuperposition2R_eq_vectorial`, `fundSuperposition2R_laplace_eq`,
  `fundSuperposition2R_mem_affineSpan`, `fundSuperposition2R_coplanar`,
  `fundSuperposition2R_realizes_affine`, `fundSuperposition2R_affine_coeffs_of_invertible`:
  two-transformation superposition, coplanarity, discrete Laplace equation, and
  integration-constant freedom.

## Source correspondence

Corresponds to `OCNMP_Special_1_Doliwa.tex` (Section 3.4 continuous
theory, lines 681–748):
* `\label{th:vect-fund}`, Eqs. (3.27)–(3.33), and Remarks (lines
  719–724): block splitting, Schur-reduced superposition, differential consistency, box uniqueness,
  and order independence.
* Eqs. (3.34)–(3.38) and `\label{fig:fund-quad}`:
  $K = 2$ coplanarity, discrete Laplace equation, and integration-constant freedom.

(See `FundamentalPermutability.lean` for lines 751–764: $K = 3$ extended permutability and
the discrete reduction `eq:fund-Xa-b`.)

## Formalization Notes

None.
-/

public section

open Filter Function Matrix Set
open scoped Affine ContDiff Matrix.Norms.Operator Topology

namespace Papers.arxiv_2308_15959

open CoordPartial

/-! ### 1. Vectorial Block Splitting and Superposition Theorem -/

section BlockSplitting

variable {N : ℕ} {Ka Kb : Type*}

/-- Block-splitting combinator combining `{a}`- and `{b}`-indexed vector data on `Ka ⊕ Kb`. -/
def splitVecData {α : Type*} (Ya : Fin N → (Fin N → ℝ) → Ka → α)
    (Yb : Fin N → (Fin N → ℝ) → Kb → α) (i : Fin N) (x : Fin N → ℝ) : Ka ⊕ Kb → α :=
  Sum.elim (Ya i x) (Yb i x)
/-- Definitional unfolding of `splitVecData`. -/
theorem splitVecData_def {α : Type*} (Ya : Fin N → (Fin N → ℝ) → Ka → α)
    (Yb : Fin N → (Fin N → ℝ) → Kb → α) (i : Fin N) (x : Fin N → ℝ) :
    splitVecData Ya Yb i x = Sum.elim (Ya i x) (Yb i x) := by rfl
/-- Pointwise evaluation of `splitVecData`. -/
@[simp, grind =] theorem splitVecData_apply {α : Type*} (Ya : Fin N → (Fin N → ℝ) → Ka → α)
    (Yb : Fin N → (Fin N → ℝ) → Kb → α) (i : Fin N) (x : Fin N → ℝ) :
    splitVecData Ya Yb i x = Sum.elim (Ya i x) (Yb i x) := by rfl

/-- Block-splitting combinator combining `{a}`- and `{b}`-indexed potential data on `Ka ⊕ Kb`. -/
def splitVecE {α : Type*} (Ωa : (Fin N → ℝ) → Ka → α) (Ωb : (Fin N → ℝ) → Kb → α)
    (x : Fin N → ℝ) : Ka ⊕ Kb → α := Sum.elim (Ωa x) (Ωb x)
/-- Definitional unfolding of `splitVecE`. -/
theorem splitVecE_def {α : Type*} (Ωa : (Fin N → ℝ) → Ka → α) (Ωb : (Fin N → ℝ) → Kb → α)
    (x : Fin N → ℝ) : splitVecE Ωa Ωb x = Sum.elim (Ωa x) (Ωb x) := by rfl
/-- Pointwise evaluation of `splitVecE`. -/
@[simp, grind =] theorem splitVecE_apply {α : Type*} (Ωa : (Fin N → ℝ) → Ka → α)
    (Ωb : (Fin N → ℝ) → Kb → α) (x : Fin N → ℝ) :
    splitVecE Ωa Ωb x = Sum.elim (Ωa x) (Ωb x) := by rfl

/-- Block-matrix combinator assembling `Θaa, Θab, Θba, Θbb` on `(Ka ⊕ Kb) × (Ka ⊕ Kb)`. -/
def splitBlockMatrix {α : Type*} (Θaa : (Fin N → ℝ) → Matrix Ka Ka α)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb α) (Θba : (Fin N → ℝ) → Matrix Kb Ka α)
    (Θbb : (Fin N → ℝ) → Matrix Kb Kb α) (x : Fin N → ℝ) : Matrix (Ka ⊕ Kb) (Ka ⊕ Kb) α :=
  Matrix.fromBlocks (Θaa x) (Θab x) (Θba x) (Θbb x)
/-- Definitional unfolding of `splitBlockMatrix`. -/
theorem splitBlockMatrix_def {α : Type*} (Θaa : (Fin N → ℝ) → Matrix Ka Ka α)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb α) (Θba : (Fin N → ℝ) → Matrix Kb Ka α)
    (Θbb : (Fin N → ℝ) → Matrix Kb Kb α) (x : Fin N → ℝ) :
    splitBlockMatrix Θaa Θab Θba Θbb x = Matrix.fromBlocks (Θaa x) (Θab x) (Θba x) (Θbb x) := by
  rfl
/-- Pointwise evaluation of `splitBlockMatrix`. -/
@[simp, grind =] theorem splitBlockMatrix_apply {α : Type*} (Θaa : (Fin N → ℝ) → Matrix Ka Ka α)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb α) (Θba : (Fin N → ℝ) → Matrix Kb Ka α)
    (Θbb : (Fin N → ℝ) → Matrix Kb Kb α) (x : Fin N → ℝ) :
    splitBlockMatrix Θaa Θab Θba Θbb x = Matrix.fromBlocks (Θaa x) (Θab x) (Θba x) (Θbb x) := by
  rfl

variable [Fintype Ka] [DecidableEq Ka]

/-- Schur-reduced adjoint eigenfunctions `Y_b^{*{a}} = Y^*_b - Y^*_a Θ_{aa}⁻¹ Θ_{ab}`. -/
noncomputable def schurAdjData (Ysb : Fin N → (Fin N → ℝ) → Kb → ℝ)
    (Ysa : Fin N → (Fin N → ℝ) → Ka → ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (i : Fin N) (x : Fin N → ℝ) : Kb → ℝ :=
  Ysb i x - (Ysa i x ᵥ* (Θaa x)⁻¹) ᵥ* Θab x
/-- Definitional unfolding of `schurAdjData`. -/
theorem schurAdjData_def (Ysb : Fin N → (Fin N → ℝ) → Kb → ℝ)
    (Ysa : Fin N → (Fin N → ℝ) → Ka → ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (i : Fin N) (x : Fin N → ℝ) :
    schurAdjData Ysb Ysa Θaa Θab i x = Ysb i x - (Ysa i x ᵥ* (Θaa x)⁻¹) ᵥ* Θab x := by rfl
/-- Pointwise evaluation of `schurAdjData`. -/
@[simp, grind =] theorem schurAdjData_apply (Ysb : Fin N → (Fin N → ℝ) → Kb → ℝ)
    (Ysa : Fin N → (Fin N → ℝ) → Ka → ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (i : Fin N) (x : Fin N → ℝ) :
    schurAdjData Ysb Ysa Θaa Θab i x = Ysb i x - (Ysa i x ᵥ* (Θaa x)⁻¹) ᵥ* Θab x := by rfl

/-- Schur-reduced linear eigenfunctions `Y_b^{{a}} = Y_b - Θ_{ba} Θ_{aa}⁻¹ Y_a`. -/
noncomputable def schurLinData (Yb : Fin N → (Fin N → ℝ) → Kb → ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Ya : Fin N → (Fin N → ℝ) → Ka → ℝ) (i : Fin N) (x : Fin N → ℝ) : Kb → ℝ :=
  Yb i x - Θba x *ᵥ ((Θaa x)⁻¹ *ᵥ Ya i x)
/-- Definitional unfolding of `schurLinData`. -/
theorem schurLinData_def (Yb : Fin N → (Fin N → ℝ) → Kb → ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Ya : Fin N → (Fin N → ℝ) → Ka → ℝ) (i : Fin N) (x : Fin N → ℝ) :
    schurLinData Yb Θba Θaa Ya i x = Yb i x - Θba x *ᵥ ((Θaa x)⁻¹ *ᵥ Ya i x) := by rfl
/-- Pointwise evaluation of `schurLinData`. -/
@[simp, grind =] theorem schurLinData_apply (Yb : Fin N → (Fin N → ℝ) → Kb → ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Ya : Fin N → (Fin N → ℝ) → Ka → ℝ) (i : Fin N) (x : Fin N → ℝ) :
    schurLinData Yb Θba Θaa Ya i x = Yb i x - Θba x *ᵥ ((Θaa x)⁻¹ *ᵥ Ya i x) := by rfl

/-- Schur-reduced column potential `φ_b^{{a}} = φ_b - Θ_{ba} Θ_{aa}⁻¹ φ_a`. -/
noncomputable def schurColPot (φb : (Fin N → ℝ) → Kb → ℝ) (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (φa : (Fin N → ℝ) → Ka → ℝ) (x : Fin N → ℝ) : Kb → ℝ :=
  φb x - Θba x *ᵥ ((Θaa x)⁻¹ *ᵥ φa x)
/-- Definitional unfolding of `schurColPot`. -/
theorem schurColPot_def (φb : (Fin N → ℝ) → Kb → ℝ) (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (φa : (Fin N → ℝ) → Ka → ℝ) (x : Fin N → ℝ) :
    schurColPot φb Θba Θaa φa x = φb x - Θba x *ᵥ ((Θaa x)⁻¹ *ᵥ φa x) := by rfl
/-- Pointwise evaluation of `schurColPot`. -/
@[simp, grind =] theorem schurColPot_apply (φb : (Fin N → ℝ) → Kb → ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (φa : (Fin N → ℝ) → Ka → ℝ) (x : Fin N → ℝ) :
    schurColPot φb Θba Θaa φa x = φb x - Θba x *ᵥ ((Θaa x)⁻¹ *ᵥ φa x) := by rfl

/-- Schur-reduced matrix potential `Θ_{bb}^{{a}} = Θ_{bb} - Θ_{ba} Θ_{aa}⁻¹ Θ_{ab}`. -/
noncomputable def schurMatPot (Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (x : Fin N → ℝ) : Matrix Kb Kb ℝ :=
  Θbb x - Θba x * (Θaa x)⁻¹ * Θab x
/-- Definitional unfolding of `schurMatPot`. -/
theorem schurMatPot_def (Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (x : Fin N → ℝ) :
    schurMatPot Θbb Θba Θaa Θab x = Θbb x - Θba x * (Θaa x)⁻¹ * Θab x := by rfl
/-- Pointwise evaluation of `schurMatPot`. -/
@[simp, grind =] theorem schurMatPot_apply (Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (x : Fin N → ℝ) :
    schurMatPot Θbb Θba Θaa Θab x = Θbb x - Θba x * (Θaa x)⁻¹ * Θab x := by rfl

/-- Schur-reduced vector potential `Ω_b^{{a}} = Ω_b - Ω_a Θ_{aa}⁻¹ Θ_{ab}`. -/
noncomputable def schurVecPot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ωb : (Fin N → ℝ) → Kb → E) (Ωa : (Fin N → ℝ) → Ka → E)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ)
    (x : Fin N → ℝ) (q : Kb) : E :=
  Ωb x q - ∑ p : Ka, ((Θaa x)⁻¹ * Θab x) p q • Ωa x p
/-- Definitional unfolding of `schurVecPot`. -/
theorem schurVecPot_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ωb : (Fin N → ℝ) → Kb → E) (Ωa : (Fin N → ℝ) → Ka → E)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ)
    (x : Fin N → ℝ) (q : Kb) :
    schurVecPot Ωb Ωa Θaa Θab x q = Ωb x q - ∑ p : Ka, ((Θaa x)⁻¹ * Θab x) p q • Ωa x p := by
  rfl
/-- Pointwise evaluation of `schurVecPot`. -/
@[simp, grind =] theorem schurVecPot_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ωb : (Fin N → ℝ) → Kb → E) (Ωa : (Fin N → ℝ) → Ka → E)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ)
    (x : Fin N → ℝ) (q : Kb) :
    schurVecPot Ωb Ωa Θaa Θab x q = Ωb x q - ∑ p : Ka, ((Θaa x)⁻¹ * Θab x) p q • Ωa x p := by
  rfl

variable [Fintype Kb] [DecidableEq Kb]

/-- Block invertibility equivalence via the Schur complement: when `Θaa x` is invertible, the
full block matrix `splitBlockMatrix Θaa Θab Θba Θbb x` is invertible if and only if the Schur
complement `schurMatPot Θbb Θba Θaa Θab x` is invertible. -/
theorem isUnit_splitBlockMatrix_iff (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ)
    (Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ) {x : Fin N → ℝ} (hΘaa : IsUnit (Θaa x)) :
    IsUnit (splitBlockMatrix Θaa Θab Θba Θbb x) ↔ IsUnit (schurMatPot Θbb Θba Θaa Θab x) := by
  cases hΘaa.nonempty_invertible
  simpa [splitBlockMatrix_apply, schurMatPot_apply, invOf_eq_nonsing_inv] using
    (Matrix.isUnit_fromBlocks_iff_of_invertible₁₁ (A := Θaa x) (B := Θab x)
      (C := Θba x) (D := Θbb x))

private lemma block_inv_mulVec (A : Matrix Ka Ka ℝ) (B : Matrix Ka Kb ℝ)
    (C : Matrix Kb Ka ℝ) (D : Matrix Kb Kb ℝ) (hA : IsUnit A) (hS : IsUnit (D - C * A⁻¹ * B))
    (ya : Ka → ℝ) (yb : Kb → ℝ) :
    let S := D - C * A⁻¹ * B
    (Matrix.fromBlocks A B C D)⁻¹ *ᵥ Sum.elim ya yb =
      Sum.elim (A⁻¹ *ᵥ ya - (A⁻¹ * B) *ᵥ (S⁻¹ *ᵥ (yb - C *ᵥ (A⁻¹ *ᵥ ya))))
        (S⁻¹ *ᵥ (yb - C *ᵥ (A⁻¹ *ᵥ ya))) := by
  cases hA.nonempty_invertible; rw [← invOf_eq_nonsing_inv A] at hS; cases hS.nonempty_invertible
  let := Matrix.fromBlocks₁₁Invertible A B C D; have hinv := Matrix.invOf_fromBlocks₁₁_eq A B C D
  rw [← invOf_eq_nonsing_inv (Matrix.fromBlocks A B C D), hinv]
  simp only [invOf_eq_nonsing_inv, Matrix.fromBlocks_mulVec]
  rw [show (Sum.elim ya yb) ∘ Sum.inl = ya from rfl,
    show (Sum.elim ya yb) ∘ Sum.inr = yb from rfl]
  congr 1
  · ext p; simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring
  · ext q; simp only [Matrix.neg_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring

private lemma block_sum_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Matrix Ka Ka ℝ) (B : Matrix Ka Kb ℝ) (C : Matrix Kb Ka ℝ) (D : Matrix Kb Kb ℝ)
    (hA : IsUnit A) (hS : IsUnit (D - C * A⁻¹ * B)) (ya : Ka → ℝ) (yb : Kb → ℝ)
    (ωa : Ka → E) (ωb : Kb → E) :
    let S := D - C * A⁻¹ * B
    ∑ k : Ka ⊕ Kb, ((Matrix.fromBlocks A B C D)⁻¹ *ᵥ Sum.elim ya yb) k • Sum.elim ωa ωb k =
      ∑ p : Ka, (A⁻¹ *ᵥ ya) p • ωa p + ∑ q : Kb, (S⁻¹ *ᵥ (yb - C *ᵥ (A⁻¹ *ᵥ ya))) q •
        (ωb q - ∑ p : Ka, (A⁻¹ * B) p q • ωa p) := by
  dsimp only; rw [block_inv_mulVec A B C D hA hS ya yb, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, smul_sub]
  have hcross : ∑ p : Ka, ((A⁻¹ * B) *ᵥ ((D - C * A⁻¹ * B)⁻¹ *ᵥ (yb - C *ᵥ (A⁻¹ *ᵥ ya)))) p •
        ωa p = ∑ q : Kb, ((D - C * A⁻¹ * B)⁻¹ *ᵥ (yb - C *ᵥ (A⁻¹ *ᵥ ya))) q •
          ∑ p : Ka, (A⁻¹ * B) p q • ωa p := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  rw [hcross]; module

private lemma block_dotProduct (A : Matrix Ka Ka ℝ) (B : Matrix Ka Kb ℝ)
    (C : Matrix Kb Ka ℝ) (D : Matrix Kb Kb ℝ) (hA : IsUnit A) (hS : IsUnit (D - C * A⁻¹ * B))
    (ysa ya : Ka → ℝ) (ysb yb : Kb → ℝ) :
    let S := D - C * A⁻¹ * B
    dotProduct (Sum.elim ysa ysb) ((Matrix.fromBlocks A B C D)⁻¹ *ᵥ Sum.elim ya yb) =
      dotProduct ysa (A⁻¹ *ᵥ ya) +
        dotProduct (ysb - (ysa ᵥ* A⁻¹) ᵥ* B) (S⁻¹ *ᵥ (yb - C *ᵥ (A⁻¹ *ᵥ ya))) := by
  dsimp only; rw [block_inv_mulVec A B C D hA hS ya yb, Matrix.dotProduct_block]
  change dotProduct ysa (A⁻¹ *ᵥ ya - (A⁻¹ * B) *ᵥ ((D - C * A⁻¹ * B)⁻¹ *ᵥ
      (yb - C *ᵥ (A⁻¹ *ᵥ ya)))) + dotProduct ysb ((D - C * A⁻¹ * B)⁻¹ *ᵥ
        (yb - C *ᵥ (A⁻¹ *ᵥ ya))) = _
  rw [dotProduct_sub, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    sub_dotProduct]; ring

/-- **Algebraic superposition equivalence**: under invertibility of `Θaa x` and the Schur
complement `schurMatPot Θbb Θba Θaa Θab x`, the simultaneous `(Ka ⊕ Kb)` vectorial fundamental
transformation coincides with applying first the `{a}`-step and then the `{b}`-step with
Schur-reduced data (`r`, `h`, `X`, and `β`). -/
theorem fundamentalTransformSuperposition_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r : (Fin N → ℝ) → E) (X : Fin N → (Fin N → ℝ) → E)
    (h : Fin N → (Fin N → ℝ) → ℝ) (β : Fin N → Fin N → (Fin N → ℝ) → ℝ)
    (Ya Ysa : Fin N → (Fin N → ℝ) → Ka → ℝ) (Yb Ysb : Fin N → (Fin N → ℝ) → Kb → ℝ)
    (Ωa : (Fin N → ℝ) → Ka → E) (Ωb : (Fin N → ℝ) → Kb → E)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ)
    (φa : (Fin N → ℝ) → Ka → ℝ) (φb : (Fin N → ℝ) → Kb → ℝ) {x : Fin N → ℝ}
    (hΘaa : IsUnit (Θaa x)) (hS : IsUnit (schurMatPot Θbb Θba Θaa Θab x)) :
    (fundamentalTransformR r (splitVecE Ωa Ωb) (splitBlockMatrix Θaa Θab Θba Θbb)
        (splitVecE φa φb) x =
      fundamentalTransformR (fundamentalTransformR r Ωa Θaa φa) (schurVecPot Ωb Ωa Θaa Θab)
        (schurMatPot Θbb Θba Θaa Θab) (schurColPot φb Θba Θaa φa) x) ∧
    (∀ i, fundamentalTransformH h (splitVecData Ysa Ysb) (splitBlockMatrix Θaa Θab Θba Θbb)
        (splitVecE φa φb) i x =
      fundamentalTransformH (fundamentalTransformH h Ysa Θaa φa) (schurAdjData Ysb Ysa Θaa Θab)
        (schurMatPot Θbb Θba Θaa Θab) (schurColPot φb Θba Θaa φa) i x) ∧
    (∀ i, fundamentalTransformX X (splitVecE Ωa Ωb) (splitBlockMatrix Θaa Θab Θba Θbb)
        (splitVecData Ya Yb) i x =
      fundamentalTransformX (fundamentalTransformX X Ωa Θaa Ya) (schurVecPot Ωb Ωa Θaa Θab)
        (schurMatPot Θbb Θba Θaa Θab) (schurLinData Yb Θba Θaa Ya) i x) ∧
    (∀ i j, fundRotationCoeff β (splitVecData Ya Yb) (splitVecData Ysa Ysb)
        (splitBlockMatrix Θaa Θab Θba Θbb) i j x =
      fundRotationCoeff (fundRotationCoeff β Ya Ysa Θaa) (schurLinData Yb Θba Θaa Ya)
        (schurAdjData Ysb Ysa Θaa Θab) (schurMatPot Θbb Θba Θaa Θab) i j x) := by
  rw [schurMatPot_apply] at hS; refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · simp only [fundamentalTransformR_apply, splitVecE_apply, splitBlockMatrix_apply,
      schurVecPot_apply, schurMatPot_apply, schurColPot_apply]
    rw [block_sum_smul (Θaa x) (Θab x) (Θba x) (Θbb x) hΘaa hS (φa x) (φb x) (Ωa x) (Ωb x)]
    module
  · simp only [fundamentalTransformH_apply, splitVecData_apply, splitBlockMatrix_apply,
      splitVecE_apply, schurAdjData_apply, schurMatPot_apply, schurColPot_apply]
    rw [block_dotProduct (Θaa x) (Θab x) (Θba x) (Θbb x) hΘaa hS (Ysa i x) (φa x) (Ysb i x) (φb x)]
    ring
  · simp only [fundamentalTransformX_apply, splitVecE_apply, splitBlockMatrix_apply,
      splitVecData_apply, schurVecPot_apply, schurMatPot_apply, schurLinData_apply]
    rw [block_sum_smul (Θaa x) (Θab x) (Θba x) (Θbb x) hΘaa hS (Ya i x) (Yb i x) (Ωa x) (Ωb x)]
    module
  · simp only [fundRotationCoeff_apply, splitVecData_apply, splitBlockMatrix_apply,
      schurLinData_apply, schurAdjData_apply, schurMatPot_apply]
    rw [block_dotProduct (Θaa x) (Θab x) (Θba x) (Θbb x) hΘaa hS (Ysa j x) (Ya i x)
      (Ysb j x) (Yb i x)]; ring

end BlockSplitting

section DifferentialConsistency

variable {N : ℕ} {Ka Kb : Type*} [Fintype Ka] [DecidableEq Ka] [Fintype Kb]

private noncomputable def matEntryCLM {K L : Type*} [Fintype K] [Fintype L]
    (p : K) (q : L) : Matrix K L ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M p q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun M ↦ by change ‖M p q‖ ≤ 1 * ‖M‖; simpa using Matrix.norm_apply_le_linfty_opNorm M p q

private lemma contDiffOn_matEntry {K L : Type*} [Fintype K] [Fintype L] {n : WithTop ℕ∞}
    {U : Set (Fin N → ℝ)} {B : (Fin N → ℝ) → Matrix K L ℝ}
    (hB : ContDiffOn ℝ n B U) (p : K) (q : L) : ContDiffOn ℝ n (fun y ↦ B y p q) U :=
  (matEntryCLM p q).contDiff.comp_contDiffOn hB

private lemma contDiffOn_matOf {K L : Type*} [Fintype K] [Fintype L] {n : WithTop ℕ∞}
    {U : Set (Fin N → ℝ)} {F : (Fin N → ℝ) → K → L → ℝ}
    (hF : ∀ p q, ContDiffOn ℝ n (fun y ↦ F y p q) U) :
    ContDiffOn ℝ n (fun y ↦ Matrix.of (F y)) U := by
  let matOf : (K → L → ℝ) →L[ℝ] Matrix K L ℝ := LinearMap.mkContinuous
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Fintype.card L) fun f ↦ by
      have hsup : ((Finset.univ : Finset K).sup fun k ↦ ∑ l : L, ‖f k l‖₊) ≤
          (Fintype.card L : NNReal) * ‖f‖₊ :=
        Finset.sup_le fun k _ ↦ (Finset.sum_le_sum fun l _ ↦
          (nnNorm_le_pi_nnNorm (f k) l).trans (nnNorm_le_pi_nnNorm f k)).trans (by simp)
      change ‖Matrix.of f‖ ≤ (Fintype.card L : ℝ) * ‖f‖
      rw [Matrix.linfty_opNorm_def]; exact_mod_cast hsup
  exact matOf.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun p ↦ contDiffOn_pi.mpr fun q ↦ hF p q)

private lemma contDiffOn_finsetProd {ι : Type*} {n : WithTop ℕ∞}
    {U : Set (Fin N → ℝ)} (s : Finset ι) {f : ι → (Fin N → ℝ) → ℝ}
    (hf : ∀ a ∈ s, ContDiffOn ℝ n (f a) U) : ContDiffOn ℝ n (fun y ↦ ∏ a ∈ s, f a y) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffOn_const : ContDiffOn ℝ n (fun _ : Fin N → ℝ ↦ (1 : ℝ)) U)
  | insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma contDiffOn_matDet {K : Type*} [Fintype K] [DecidableEq K] {n : WithTop ℕ∞}
    {U : Set (Fin N → ℝ)} {B : (Fin N → ℝ) → Matrix K K ℝ} (hB : ContDiffOn ℝ n B U) :
    ContDiffOn ℝ n (fun y ↦ (B y).det) U := by
  rw [show (fun y ↦ (B y).det) =
      fun y ↦ ∑ σ : Equiv.Perm K, (Equiv.Perm.sign σ : ℝ) * ∏ p : K, B y (σ p) p
    from funext fun y ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul
    (contDiffOn_finsetProd Finset.univ fun p _ ↦ contDiffOn_matEntry hB (σ p) p)

private lemma contDiffOn_matInv {K : Type*} [Fintype K] [DecidableEq K] {n : WithTop ℕ∞}
    {U : Set (Fin N → ℝ)} {B : (Fin N → ℝ) → Matrix K K ℝ}
    (hB : ContDiffOn ℝ n B U) (hunit : ∀ y ∈ U, IsUnit (B y)) :
    ContDiffOn ℝ n (fun y ↦ (B y)⁻¹) U := by
  have hdet_ne : ∀ y ∈ U, (B y).det ≠ 0 :=
    fun y hy ↦ ((Matrix.isUnit_iff_isUnit_det (B y)).mp (hunit y hy)).ne_zero
  have hadj : ContDiffOn ℝ n (fun y ↦ (B y).adjugate) U := by
    refine contDiffOn_matOf fun p q ↦ ?_
    have heq : (fun y ↦ (B y).adjugate p q) = fun y ↦ (Matrix.of fun r s ↦
        if r = q then (Pi.single p (1 : ℝ) : K → ℝ) s else B y r s).det := by
      ext y; rw [Matrix.adjugate_apply]; congr 1; ext r s; by_cases hrq : r = q <;> simp [hrq]
    change ContDiffOn ℝ n (fun y ↦ (B y).adjugate p q) U; rw [heq]
    refine contDiffOn_matDet (contDiffOn_matOf fun r s ↦ ?_)
    by_cases hrq : r = q
    · simpa [hrq] using (contDiffOn_const :
        ContDiffOn ℝ n (fun _ : Fin N → ℝ ↦ (Pi.single p (1 : ℝ) : K → ℝ) s) U)
    · simpa [hrq] using contDiffOn_matEntry hB r s
  exact (((contDiffOn_matDet hB).inv hdet_ne).smul hadj).congr fun y _ ↦ by
    change (B y)⁻¹ = (B y).det⁻¹ • (B y).adjugate; rw [Matrix.inv_def, Ring.inverse_eq_inv']

private lemma contDiffOn_matMul {K L M : Type*} [Fintype K] [Fintype L] [Fintype M]
    {n : WithTop ℕ∞} {U : Set (Fin N → ℝ)} {A : (Fin N → ℝ) → Matrix K L ℝ}
    {B : (Fin N → ℝ) → Matrix L M ℝ} (hA : ContDiffOn ℝ n A U) (hB : ContDiffOn ℝ n B U) :
    ContDiffOn ℝ n (fun y ↦ A y * B y) U :=
  contDiffOn_matOf fun p q ↦ ContDiffOn.sum fun l _ ↦
    (contDiffOn_matEntry hA p l).mul (contDiffOn_matEntry hB l q)

private lemma contDiffOn_mulVecApply {K L : Type*} [Fintype K] [Fintype L] {n : WithTop ℕ∞}
    {U : Set (Fin N → ℝ)} {B : (Fin N → ℝ) → Matrix K L ℝ} {v : (Fin N → ℝ) → L → ℝ}
    (hB : ContDiffOn ℝ n B U) (hv : ∀ l, ContDiffOn ℝ n (fun y ↦ v y l) U) (p : K) :
    ContDiffOn ℝ n (fun y ↦ (B y *ᵥ v y) p) U :=
  ContDiffOn.sum fun l _ ↦ (contDiffOn_matEntry hB p l).mul (hv l)

private lemma contDiffOn_vecMulApply {K L : Type*} [Fintype K] [Fintype L] {n : WithTop ℕ∞}
    {U : Set (Fin N → ℝ)} {w : (Fin N → ℝ) → K → ℝ} {B : (Fin N → ℝ) → Matrix K L ℝ}
    (hw : ∀ k, ContDiffOn ℝ n (fun y ↦ w y k) U) (hB : ContDiffOn ℝ n B U) (q : L) :
    ContDiffOn ℝ n (fun y ↦ (w y ᵥ* B y) q) U :=
  ContDiffOn.sum fun k _ ↦ (hw k).mul (contDiffOn_matEntry hB k q)

private lemma coordPartial_matApply {K L : Type*} [Fintype K] [Fintype L]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {B : (Fin N → ℝ) → Matrix K L ℝ}
    (hB : ContDiffOn ℝ 1 B U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) (p : K) (q : L) :
    coordPartial (fun y ↦ B y p q) i x = coordPartial B i x p q := by
  rw [coordPartial_def, coordPartial_def]
  exact ((matEntryCLM p q).hasFDerivAt.comp_hasDerivAt (x i)
    (hB.differentiableAt_update hU le_rfl hx i).hasDerivAt).deriv

private lemma coordPartial_mulVecApply {K L : Type*} [Fintype K] [Fintype L]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {B : (Fin N → ℝ) → Matrix K L ℝ}
    {v : (Fin N → ℝ) → L → ℝ} (hB : ContDiffOn ℝ 1 B U)
    (hv : ∀ l, ContDiffOn ℝ 1 (fun y ↦ v y l) U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N)
    (q : K) :
    coordPartial (fun y ↦ (B y *ᵥ v y) q) i x =
      (coordPartial B i x *ᵥ v x) q +
        (B x *ᵥ fun p ↦ coordPartial (fun y ↦ v y p) i x) q := by
  rw [coordPartial_def]
  have hd : HasDerivAt (fun t ↦ ∑ p : L, B (Function.update x i t) q p *
        v (Function.update x i t) p)
      (∑ p : L, (coordPartial (fun y ↦ B y q p) i x * v x p +
        B x q p * coordPartial (fun y ↦ v y p) i x)) (x i) := by
    refine HasDerivAt.fun_sum fun p _ ↦ ?_
    have h1 := ((contDiffOn_matEntry hB q p).differentiableAt_update hU le_rfl hx i).hasDerivAt
    have h2 := ((hv p).differentiableAt_update hU le_rfl hx i).hasDerivAt
    simpa [coordPartial_def, Function.update_eq_self] using h1.fun_mul h2
  change deriv (fun t ↦ ∑ p : L, B (Function.update x i t) q p *
      v (Function.update x i t) p) (x i) = _
  rw [hd.deriv, Finset.sum_add_distrib]
  exact congrArg (· + _) (Finset.sum_congr rfl fun p _ ↦
    by rw [coordPartial_matApply hU hB hx i q p])

private lemma coordPartial_vecMulApply {K L : Type*} [Fintype K] [Fintype L]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {w : (Fin N → ℝ) → K → ℝ}
    {B : (Fin N → ℝ) → Matrix K L ℝ} (hw : ∀ k, ContDiffOn ℝ 1 (fun y ↦ w y k) U)
    (hB : ContDiffOn ℝ 1 B U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) (q : L) :
    coordPartial (fun y ↦ (w y ᵥ* B y) q) i x =
      ((fun p ↦ coordPartial (fun y ↦ w y p) i x) ᵥ* B x) q +
        (w x ᵥ* coordPartial B i x) q := by
  rw [coordPartial_def]
  have hd : HasDerivAt (fun t ↦ ∑ p : K, w (Function.update x i t) p *
        B (Function.update x i t) p q)
      (∑ p : K, (coordPartial (fun y ↦ w y p) i x * B x p q +
        w x p * coordPartial (fun y ↦ B y p q) i x)) (x i) := by
    refine HasDerivAt.fun_sum fun p _ ↦ ?_
    have h1 := ((hw p).differentiableAt_update hU le_rfl hx i).hasDerivAt
    have h2 := ((contDiffOn_matEntry hB p q).differentiableAt_update hU le_rfl hx i).hasDerivAt
    simpa [coordPartial_def, Function.update_eq_self] using h1.fun_mul h2
  change deriv (fun t ↦ ∑ p : K, w (Function.update x i t) p *
      B (Function.update x i t) p q) (x i) = _
  rw [hd.deriv, Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun p _ ↦
    by rw [coordPartial_matApply hU hB hx i p q])

private lemma coordPartial_sumSmul {K : Type*} [Fintype K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {c : (Fin N → ℝ) → K → ℝ} {v : (Fin N → ℝ) → K → E}
    (hc : ∀ p, ContDiffOn ℝ 1 (fun y ↦ c y p) U)
    (hv : ∀ p, ContDiffOn ℝ 1 (fun y ↦ v y p) U) {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) :
    coordPartial (fun y ↦ ∑ p : K, c y p • v y p) i x =
      ∑ p : K, (coordPartial (fun y ↦ c y p) i x • v x p +
        c x p • coordPartial (fun y ↦ v y p) i x) := by
  rw [coordPartial_def]; refine (HasDerivAt.fun_sum fun p _ ↦ ?_).deriv
  have hcp := ((hc p).differentiableAt_update hU le_rfl hx i).hasDerivAt
  have hvp := ((hv p).differentiableAt_update hU le_rfl hx i).hasDerivAt
  simpa [coordPartial_def, Function.update_eq_self, add_comm] using hcp.fun_smul hvp

private lemma outer_mulVec_gen {K L : Type*} [Fintype L] (u : K → ℝ) (v w : L → ℝ) :
    (Matrix.of fun p q ↦ u p * v q) *ᵥ w = dotProduct v w • u := by
  ext p; simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecMul_outer_gen {K L : Type*} [Fintype K] (w u : K → ℝ) (v : L → ℝ) :
    w ᵥ* (Matrix.of fun p q ↦ u p * v q) = dotProduct w u • v := by
  ext q; simp only [Matrix.vecMul, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma outer_mul_mat {K L M : Type*} [Fintype L] (u : K → ℝ) (v : L → ℝ)
    (A : Matrix L M ℝ) :
    (Matrix.of fun p q ↦ u p * v q) * A = Matrix.of fun p r ↦ u p * (v ᵥ* A) r := by
  ext p r; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mat_mul_outer {K L M : Type*} [Fintype L] (A : Matrix K L ℝ) (u : L → ℝ)
    (v : M → ℝ) :
    A * (Matrix.of fun p q ↦ u p * v q) = Matrix.of fun p r ↦ (A *ᵥ u) p * v r := by
  ext p r; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma coordPartial_invMulVec_phi {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {Ya Ysa : Fin N → (Fin N → ℝ) → Ka → ℝ} {h : Fin N → (Fin N → ℝ) → ℝ}
    {Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ} {φa : (Fin N → ℝ) → Ka → ℝ}
    (hΘaa_cd : ContDiffOn ℝ 1 Θaa U) (hΘaa_unit : ∀ y ∈ U, IsUnit (Θaa y))
    (hφa_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ φa y p) U)
    (hΘaa : IsMatrixPotentialOn U Ya Ysa Θaa) (hφa : IsColPotentialOn U Ya h φa)
    (i : Fin N) (p : Ka) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fun y ↦ ((Θaa y)⁻¹ *ᵥ φa y) p) i x =
      fundamentalTransformH h Ysa Θaa φa i x * ((Θaa x)⁻¹ *ᵥ Ya i x) p := by
  rw [isColPotentialOn_def] at hφa; rw [isMatrixPotentialOn_def] at hΘaa
  have hφ_i : (fun l ↦ coordPartial (fun y ↦ φa y l) i x) = h i x • Ya i x := by
    ext l; rw [hφa i l x hx, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [coordPartial_mulVecApply hU (contDiffOn_matInv hΘaa_cd hΘaa_unit) hφa_cd hx i p,
    coordPartial_matrix_inv hU hΘaa_cd hx (hΘaa_unit x hx) i, hΘaa i x hx, hφ_i,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.neg_mulVec, Pi.neg_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, outer_mulVec_gen, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    fundamentalTransformH_apply]
  ring

/-- **Differential consistency (linear system)**: Schur-reduced column eigenfunctions
`schurLinData Yb Θba Θaa Ya` satisfy the linear Darboux PDE for the `{a}`-transformed rotation
coefficients `fundRotationCoeff β Ya Ysa Θaa`. -/
theorem schurLinData_eq {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    {Ya Ysa : Fin N → (Fin N → ℝ) → Ka → ℝ} {Yb : Fin N → (Fin N → ℝ) → Kb → ℝ}
    {Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ} {Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ}
    (hYa : ∀ m p, ContDiffOn ℝ 1 (fun y ↦ Ya m y p) U)
    (hYb : ∀ m q, ContDiffOn ℝ 1 (fun y ↦ Yb m y q) U)
    (hΘaa_cd : ContDiffOn ℝ 1 Θaa U) (hΘba_cd : ContDiffOn ℝ 1 Θba U)
    (hΘaa_unit : ∀ y ∈ U, IsUnit (Θaa y))
    (hΘaa : IsMatrixPotentialOn U Ya Ysa Θaa) (hΘba : IsMatrixPotentialOn U Yb Ysa Θba)
    (hYa_eq : ∀ m n, m ≠ n → ∀ p, ∀ y ∈ U,
      coordPartial (fun z ↦ Ya m z p) n y = β m n y * Ya n y p)
    (hYb_eq : ∀ m n, m ≠ n → ∀ q, ∀ y ∈ U,
      coordPartial (fun z ↦ Yb m z q) n y = β m n y * Yb n y q)
    {i j : Fin N} (hij : i ≠ j) (q : Kb) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fun y ↦ schurLinData Yb Θba Θaa Ya i y q) j x =
      fundRotationCoeff β Ya Ysa Θaa i j x * schurLinData Yb Θba Θaa Ya j x q := by
  rw [isMatrixPotentialOn_def] at hΘba
  have hsol_cd : ∀ p : Ka, ContDiffOn ℝ 1 (fun y ↦ ((Θaa y)⁻¹ *ᵥ Ya i y) p) U :=
    contDiffOn_mulVecApply (contDiffOn_matInv hΘaa_cd hΘaa_unit) (hYa i)
  have hprod_cd : ContDiffOn ℝ 1 (fun y ↦ (Θba y *ᵥ ((Θaa y)⁻¹ *ᵥ Ya i y)) q) U :=
    contDiffOn_mulVecApply hΘba_cd hsol_cd q
  nth_rw 1 [show (fun y ↦ schurLinData Yb Θba Θaa Ya i y q) =
      fun y ↦ Yb i y q - (Θba y *ᵥ ((Θaa y)⁻¹ *ᵥ Ya i y)) q from
    funext fun y ↦ by rw [schurLinData_apply, Pi.sub_apply]]
  rw [coordPartial_sub ((hYb i q).differentiableAt_update hU le_rfl hx j)
      (hprod_cd.differentiableAt_update hU le_rfl hx j),
    coordPartial_mulVecApply hU hΘba_cd hsol_cd hx j q, hYb_eq i j hij q x hx,
    hΘba j x hx, outer_mulVec_gen]
  have hsol_eq : (fun p ↦ coordPartial (fun y ↦ ((Θaa y)⁻¹ *ᵥ Ya i y) p) j x) =
      fundRotationCoeff β Ya Ysa Θaa i j x • ((Θaa x)⁻¹ *ᵥ Ya j x) := by
    ext p
    have hs := fundLinearSol_eq hU hYa hΘaa_cd hΘaa_unit hΘaa hYa_eq hij p hx
    simp only [fundLinearSol_apply] at hs; exact hs
  rw [hsol_eq, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    fundRotationCoeff_apply, schurLinData_apply, Pi.sub_apply]
  ring

/-- **Differential consistency (adjoint linear system)**: Schur-reduced adjoint eigenfunctions
`schurAdjData Ysb Ysa Θaa Θab` satisfy the adjoint linear Darboux PDE for the `{a}`-transformed
rotation coefficients `fundRotationCoeff β Ya Ysa Θaa`. -/
theorem schurAdjData_eq {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    {Ya Ysa : Fin N → (Fin N → ℝ) → Ka → ℝ} {Ysb : Fin N → (Fin N → ℝ) → Kb → ℝ}
    {Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ} {Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ}
    (hYsa : ∀ m p, ContDiffOn ℝ 1 (fun y ↦ Ysa m y p) U)
    (hYsb : ∀ m q, ContDiffOn ℝ 1 (fun y ↦ Ysb m y q) U)
    (hΘaa_cd : ContDiffOn ℝ 1 Θaa U) (hΘab_cd : ContDiffOn ℝ 1 Θab U)
    (hΘaa_unit : ∀ y ∈ U, IsUnit (Θaa y))
    (hΘaa : IsMatrixPotentialOn U Ya Ysa Θaa) (hΘab : IsMatrixPotentialOn U Ya Ysb Θab)
    (hYsa_eq : ∀ m n, m ≠ n → ∀ p, ∀ y ∈ U,
      coordPartial (fun z ↦ Ysa n z p) m y = β m n y * Ysa m y p)
    (hYsb_eq : ∀ m n, m ≠ n → ∀ q, ∀ y ∈ U,
      coordPartial (fun z ↦ Ysb n z q) m y = β m n y * Ysb m y q)
    {i j : Fin N} (hij : i ≠ j) (q : Kb) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (fun y ↦ schurAdjData Ysb Ysa Θaa Θab j y q) i x =
      fundRotationCoeff β Ya Ysa Θaa i j x * schurAdjData Ysb Ysa Θaa Θab i x q := by
  rw [isMatrixPotentialOn_def] at hΘab
  have hadj_cd : ∀ p : Ka, ContDiffOn ℝ 1 (fun y ↦ (Ysa j y ᵥ* (Θaa y)⁻¹) p) U :=
    contDiffOn_vecMulApply (hYsa j) (contDiffOn_matInv hΘaa_cd hΘaa_unit)
  have hprod_cd : ContDiffOn ℝ 1 (fun y ↦ ((Ysa j y ᵥ* (Θaa y)⁻¹) ᵥ* Θab y) q) U :=
    contDiffOn_vecMulApply hadj_cd hΘab_cd q
  nth_rw 1 [show (fun y ↦ schurAdjData Ysb Ysa Θaa Θab j y q) =
      fun y ↦ Ysb j y q - ((Ysa j y ᵥ* (Θaa y)⁻¹) ᵥ* Θab y) q from
    funext fun y ↦ by rw [schurAdjData_apply, Pi.sub_apply]]
  rw [coordPartial_sub ((hYsb j q).differentiableAt_update hU le_rfl hx i)
      (hprod_cd.differentiableAt_update hU le_rfl hx i),
    coordPartial_vecMulApply hU hadj_cd hΘab_cd hx i q, hYsb_eq i j hij q x hx,
    hΘab i x hx, vecMul_outer_gen]
  have hadj_eq : (fun p ↦ coordPartial (fun y ↦ (Ysa j y ᵥ* (Θaa y)⁻¹) p) i x) =
      fundRotationCoeff β Ya Ysa Θaa i j x • (Ysa i x ᵥ* (Θaa x)⁻¹) := by
    ext p
    have ha := fundAdjointSol_eq hU hYsa hΘaa_cd hΘaa_unit hΘaa hYsa_eq hij p hx
    simp only [fundAdjointSol_apply] at ha; exact ha
  rw [hadj_eq, Matrix.smul_vecMul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ← Matrix.dotProduct_mulVec, fundRotationCoeff_apply, schurAdjData_apply, Pi.sub_apply]
  ring

/-- **Differential consistency (column potential)**: `schurColPot φb Θba Θaa φa` is a column
potential `Θ[Y_b^{{a}}, h^{{a}}]` on `U`. -/
theorem schurColPot_isColPotentialOn {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {h : Fin N → (Fin N → ℝ) → ℝ}
    {Ya Ysa : Fin N → (Fin N → ℝ) → Ka → ℝ} {Yb : Fin N → (Fin N → ℝ) → Kb → ℝ}
    {Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ} {Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ}
    {φa : (Fin N → ℝ) → Ka → ℝ} {φb : (Fin N → ℝ) → Kb → ℝ}
    (hΘaa_cd : ContDiffOn ℝ 1 Θaa U) (hΘba_cd : ContDiffOn ℝ 1 Θba U)
    (hΘaa_unit : ∀ y ∈ U, IsUnit (Θaa y))
    (hφa_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ φa y p) U)
    (hφb_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ φb y q) U)
    (hΘaa : IsMatrixPotentialOn U Ya Ysa Θaa) (hΘba : IsMatrixPotentialOn U Yb Ysa Θba)
    (hφa : IsColPotentialOn U Ya h φa) (hφb : IsColPotentialOn U Yb h φb) :
    IsColPotentialOn U (schurLinData Yb Θba Θaa Ya) (fundamentalTransformH h Ysa Θaa φa)
      (schurColPot φb Θba Θaa φa) := by
  rw [isColPotentialOn_def]; rw [isColPotentialOn_def] at hφb; rw [isMatrixPotentialOn_def] at hΘba
  intro i q x hx
  have hc_cd : ∀ p : Ka, ContDiffOn ℝ 1 (fun y ↦ ((Θaa y)⁻¹ *ᵥ φa y) p) U :=
    contDiffOn_mulVecApply (contDiffOn_matInv hΘaa_cd hΘaa_unit) hφa_cd
  have hprod_cd : ContDiffOn ℝ 1 (fun y ↦ (Θba y *ᵥ ((Θaa y)⁻¹ *ᵥ φa y)) q) U :=
    contDiffOn_mulVecApply hΘba_cd hc_cd q
  nth_rw 1 [show (fun y ↦ schurColPot φb Θba Θaa φa y q) =
      fun y ↦ φb y q - (Θba y *ᵥ ((Θaa y)⁻¹ *ᵥ φa y)) q from
    funext fun y ↦ by rw [schurColPot_apply, Pi.sub_apply]]
  rw [coordPartial_sub ((hφb_cd q).differentiableAt_update hU le_rfl hx i)
      (hprod_cd.differentiableAt_update hU le_rfl hx i),
    coordPartial_mulVecApply hU hΘba_cd hc_cd hx i q, hφb i q x hx, hΘba i x hx, outer_mulVec_gen]
  have hc_eq : (fun p ↦ coordPartial (fun y ↦ ((Θaa y)⁻¹ *ᵥ φa y) p) i x) =
      fundamentalTransformH h Ysa Θaa φa i x • ((Θaa x)⁻¹ *ᵥ Ya i x) := by
    ext p; exact coordPartial_invMulVec_phi hU hΘaa_cd hΘaa_unit hφa_cd hΘaa hφa i p hx
  rw [hc_eq, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    fundamentalTransformH_apply, schurLinData_apply, Pi.sub_apply]
  ring

/-- **Differential consistency (matrix potential)**: `schurMatPot Θbb Θba Θaa Θab` is a matrix
potential `Θ[Y_b^{{a}}, Y_b^{*{a}}]` on `U`. -/
theorem schurMatPot_isMatrixPotentialOn {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {Ya Ysa : Fin N → (Fin N → ℝ) → Ka → ℝ} {Yb Ysb : Fin N → (Fin N → ℝ) → Kb → ℝ}
    {Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ} {Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ}
    {Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ} {Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ}
    (hΘaa_cd : ContDiffOn ℝ 1 Θaa U) (hΘab_cd : ContDiffOn ℝ 1 Θab U)
    (hΘba_cd : ContDiffOn ℝ 1 Θba U) (hΘbb_cd : ContDiffOn ℝ 1 Θbb U)
    (hΘaa_unit : ∀ y ∈ U, IsUnit (Θaa y))
    (hΘaa : IsMatrixPotentialOn U Ya Ysa Θaa) (hΘab : IsMatrixPotentialOn U Ya Ysb Θab)
    (hΘba : IsMatrixPotentialOn U Yb Ysa Θba) (hΘbb : IsMatrixPotentialOn U Yb Ysb Θbb) :
    IsMatrixPotentialOn U (schurLinData Yb Θba Θaa Ya) (schurAdjData Ysb Ysa Θaa Θab)
      (schurMatPot Θbb Θba Θaa Θab) := by
  rw [isMatrixPotentialOn_def]
  rw [isMatrixPotentialOn_def] at hΘaa hΘab hΘba hΘbb
  intro i x hx
  have hinv_cd := contDiffOn_matInv hΘaa_cd hΘaa_unit
  have hbainv_cd := contDiffOn_matMul hΘba_cd hinv_cd
  have hprod_cd := contDiffOn_matMul hbainv_cd hΘab_cd
  have hba_d := hΘba_cd.differentiableAt_update hU le_rfl hx i
  have hinv_d := hinv_cd.differentiableAt_update hU le_rfl hx i
  have hbainv_d := hbainv_cd.differentiableAt_update hU le_rfl hx i
  have hab_d := hΘab_cd.differentiableAt_update hU le_rfl hx i
  nth_rw 1 [show schurMatPot Θbb Θba Θaa Θab =
      fun y ↦ Θbb y - Θba y * (Θaa y)⁻¹ * Θab y from funext fun y ↦ by rw [schurMatPot_apply]]
  rw [coordPartial_sub (hΘbb_cd.differentiableAt_update hU le_rfl hx i)
      (hprod_cd.differentiableAt_update hU le_rfl hx i),
    coordPartial_matrix_mul hbainv_d hab_d, coordPartial_matrix_mul hba_d hinv_d,
    coordPartial_matrix_inv hU hΘaa_cd hx (hΘaa_unit x hx) i,
    hΘbb i x hx, hΘba i x hx, hΘaa i x hx, hΘab i x hx]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, mat_mul_outer, outer_mul_mat,
    ← Matrix.mulVec_mulVec]
  ext p q
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply,
    schurLinData_apply, schurAdjData_apply, Pi.sub_apply]
  ring

/-- **Differential consistency (vector potential)**: `schurVecPot Ωb Ωa Θaa Θab` is a vector
potential `Θ[X^{{a}}, Y_b^{*{a}}]` on `U`. -/
theorem schurVecPot_isVecPotentialOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {X : Fin N → (Fin N → ℝ) → E}
    {Ya Ysa : Fin N → (Fin N → ℝ) → Ka → ℝ} {Ysb : Fin N → (Fin N → ℝ) → Kb → ℝ}
    {Ωa : (Fin N → ℝ) → Ka → E} {Ωb : (Fin N → ℝ) → Kb → E}
    {Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ} {Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ}
    (hΩa_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ Ωa y p) U)
    (hΩb_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ Ωb y q) U)
    (hΘaa_cd : ContDiffOn ℝ 1 Θaa U) (hΘab_cd : ContDiffOn ℝ 1 Θab U)
    (hΘaa_unit : ∀ y ∈ U, IsUnit (Θaa y))
    (hΩa : IsVecPotentialOn U X Ysa Ωa) (hΩb : IsVecPotentialOn U X Ysb Ωb)
    (hΘaa : IsMatrixPotentialOn U Ya Ysa Θaa) (hΘab : IsMatrixPotentialOn U Ya Ysb Θab) :
    IsVecPotentialOn U (fundamentalTransformX X Ωa Θaa Ya) (schurAdjData Ysb Ysa Θaa Θab)
      (schurVecPot Ωb Ωa Θaa Θab) := by
  rw [isVecPotentialOn_def]; rw [isVecPotentialOn_def] at hΩa hΩb
  rw [isMatrixPotentialOn_def] at hΘaa hΘab
  intro i q x hx
  have hinv_cd := contDiffOn_matInv hΘaa_cd hΘaa_unit
  have hmat_cd := contDiffOn_matMul hinv_cd hΘab_cd
  have hc_cd : ∀ p : Ka, ContDiffOn ℝ 1 (fun y ↦ ((Θaa y)⁻¹ * Θab y) p q) U :=
    fun p ↦ contDiffOn_matEntry hmat_cd p q
  have hsum_cd : ContDiffOn ℝ 1 (fun y ↦ ∑ p : Ka, ((Θaa y)⁻¹ * Θab y) p q • Ωa y p) U :=
    ContDiffOn.sum fun p _ ↦ (hc_cd p).smul (hΩa_cd p)
  nth_rw 1 [show (fun y ↦ schurVecPot Ωb Ωa Θaa Θab y q) =
      fun y ↦ Ωb y q - ∑ p : Ka, ((Θaa y)⁻¹ * Θab y) p q • Ωa y p from
    funext fun y ↦ by rw [schurVecPot_apply]]
  rw [coordPartial_sub ((hΩb_cd q).differentiableAt_update hU le_rfl hx i)
      (hsum_cd.differentiableAt_update hU le_rfl hx i),
    coordPartial_sumSmul hU hc_cd hΩa_cd hx i, hΩb i q x hx, Finset.sum_add_distrib]
  have hmat_part : coordPartial (fun y ↦ (Θaa y)⁻¹ * Θab y) i x =
      Matrix.of fun p r ↦ ((Θaa x)⁻¹ *ᵥ Ya i x) p * schurAdjData Ysb Ysa Θaa Θab i x r := by
    rw [coordPartial_matrix_mul (hinv_cd.differentiableAt_update hU le_rfl hx i)
        (hΘab_cd.differentiableAt_update hU le_rfl hx i),
      coordPartial_matrix_inv hU hΘaa_cd hx (hΘaa_unit x hx) i, hΘaa i x hx, hΘab i x hx]
    simp only [Matrix.neg_mul, mat_mul_outer, outer_mul_mat]
    ext p r
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.of_apply, schurAdjData_apply,
      Pi.sub_apply]
    ring
  have hterm1 : (∑ p : Ka, coordPartial (fun y ↦ ((Θaa y)⁻¹ * Θab y) p q) i x • Ωa x p) =
      schurAdjData Ysb Ysa Θaa Θab i x q • ∑ p : Ka, ((Θaa x)⁻¹ *ᵥ Ya i x) p • Ωa x p := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coordPartial_matApply hU hmat_cd hx i p q, hmat_part, Matrix.of_apply, smul_smul, mul_comm]
  have hterm2 : (∑ p : Ka, ((Θaa x)⁻¹ * Θab x) p q • coordPartial (fun y ↦ Ωa y p) i x) =
      ((Ysa i x ᵥ* (Θaa x)⁻¹) ᵥ* Θab x) q • X i x := by
    simp_rw [hΩa _ _ x hx, smul_smul, ← Finset.sum_smul]
    congr 1; simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hterm1, hterm2, fundamentalTransformX_apply, schurAdjData_apply, Pi.sub_apply]; module

/-- **Integration-constant uniqueness on open convex boxes**: any `C¹` potentials `(φb', Θbb', Ωb')`
for the `{a}`-transformed data `(Yb^{a}, Ysb^{a}, h^{a}, X^{a})` on an open convex box
`Set.univ.pi I` differ from `(schurColPot, schurMatPot, schurVecPot)` by constant shifts. -/
theorem schurPotentials_unique_on_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Fin N → Set ℝ} (hI : ∀ m : Fin N, IsOpen (I m) ∧ Convex ℝ (I m))
    {X : Fin N → (Fin N → ℝ) → E} {h : Fin N → (Fin N → ℝ) → ℝ}
    {Ya Ysa : Fin N → (Fin N → ℝ) → Ka → ℝ} {Yb Ysb : Fin N → (Fin N → ℝ) → Kb → ℝ}
    {Ωa : (Fin N → ℝ) → Ka → E} {Ωb Ωb' : (Fin N → ℝ) → Kb → E}
    {Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ} {Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ}
    {Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ} {Θbb Θbb' : (Fin N → ℝ) → Matrix Kb Kb ℝ}
    {φa : (Fin N → ℝ) → Ka → ℝ} {φb φb' : (Fin N → ℝ) → Kb → ℝ}
    (hΘaa_cd : ContDiffOn ℝ 1 Θaa (Set.univ.pi I)) (hΘab_cd : ContDiffOn ℝ 1 Θab (Set.univ.pi I))
    (hΘba_cd : ContDiffOn ℝ 1 Θba (Set.univ.pi I)) (hΘbb_cd : ContDiffOn ℝ 1 Θbb (Set.univ.pi I))
    (hΘbb'_cd : ContDiffOn ℝ 1 Θbb' (Set.univ.pi I))
    (hφa_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ φa y p) (Set.univ.pi I))
    (hφb_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ φb y q) (Set.univ.pi I))
    (hφb'_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ φb' y q) (Set.univ.pi I))
    (hΩa_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ Ωa y p) (Set.univ.pi I))
    (hΩb_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ Ωb y q) (Set.univ.pi I))
    (hΩb'_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ Ωb' y q) (Set.univ.pi I))
    (hΘaa_unit : ∀ y ∈ Set.univ.pi I, IsUnit (Θaa y))
    (hΘaa : IsMatrixPotentialOn (Set.univ.pi I) Ya Ysa Θaa)
    (hΘab : IsMatrixPotentialOn (Set.univ.pi I) Ya Ysb Θab)
    (hΘba : IsMatrixPotentialOn (Set.univ.pi I) Yb Ysa Θba)
    (hΘbb : IsMatrixPotentialOn (Set.univ.pi I) Yb Ysb Θbb)
    (hφa : IsColPotentialOn (Set.univ.pi I) Ya h φa)
    (hφb : IsColPotentialOn (Set.univ.pi I) Yb h φb)
    (hΩa : IsVecPotentialOn (Set.univ.pi I) X Ysa Ωa)
    (hΩb : IsVecPotentialOn (Set.univ.pi I) X Ysb Ωb)
    (hφb' : IsColPotentialOn (Set.univ.pi I) (schurLinData Yb Θba Θaa Ya)
      (fundamentalTransformH h Ysa Θaa φa) φb')
    (hΘbb' : IsMatrixPotentialOn (Set.univ.pi I) (schurLinData Yb Θba Θaa Ya)
      (schurAdjData Ysb Ysa Θaa Θab) Θbb')
    (hΩb' : IsVecPotentialOn (Set.univ.pi I) (fundamentalTransformX X Ωa Θaa Ya)
      (schurAdjData Ysb Ysa Θaa Θab) Ωb') :
    ∃ (cφ : Kb → ℝ) (cΘ : Matrix Kb Kb ℝ) (cΩ : Kb → E), ∀ x ∈ Set.univ.pi I,
      φb' x = schurColPot φb Θba Θaa φa x + cφ ∧
      Θbb' x = schurMatPot Θbb Θba Θaa Θab x + cΘ ∧
      Ωb' x = schurVecPot Ωb Ωa Θaa Θab x + cΩ := by
  let U := Set.univ.pi I
  rcases U.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · exact ⟨0, 0, 0, fun x hx ↦ by simp [U, hemp] at hx⟩
  · have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun m _ ↦ (hI m).1
    have hinv_cd := contDiffOn_matInv hΘaa_cd hΘaa_unit
    have hsc_col := schurColPot_isColPotentialOn hU hΘaa_cd hΘba_cd hΘaa_unit hφa_cd hφb_cd
      hΘaa hΘba hφa hφb
    have hsc_mat := schurMatPot_isMatrixPotentialOn hU hΘaa_cd hΘab_cd hΘba_cd hΘbb_cd hΘaa_unit
      hΘaa hΘab hΘba hΘbb
    have hsc_vec := schurVecPot_isVecPotentialOn hU hΩa_cd hΩb_cd hΘaa_cd hΘab_cd hΘaa_unit
      hΩa hΩb hΘaa hΘab
    rw [isColPotentialOn_def] at hφb' hsc_col; rw [isMatrixPotentialOn_def] at hΘbb' hsc_mat
    rw [isVecPotentialOn_def] at hΩb' hsc_vec
    have hcol_cd : ∀ q : Kb, ContDiffOn ℝ 1 (fun y ↦ schurColPot φb Θba Θaa φa y q) U :=
      fun q ↦ (hφb_cd q).sub (contDiffOn_mulVecApply hΘba_cd
        (contDiffOn_mulVecApply hinv_cd hφa_cd) q)
    have hmat_cd : ContDiffOn ℝ 1 (schurMatPot Θbb Θba Θaa Θab) U :=
      hΘbb_cd.sub (contDiffOn_matMul (contDiffOn_matMul hΘba_cd hinv_cd) hΘab_cd)
    have hvec_cd : ∀ q : Kb, ContDiffOn ℝ 1 (fun y ↦ schurVecPot Ωb Ωa Θaa Θab y q) U :=
      fun q ↦ (hΩb_cd q).sub (ContDiffOn.sum fun p _ ↦
        (contDiffOn_matEntry (contDiffOn_matMul hinv_cd hΘab_cd) p q).smul (hΩa_cd p))
    refine ⟨φb' x₀ - schurColPot φb Θba Θaa φa x₀, Θbb' x₀ - schurMatPot Θbb Θba Θaa Θab x₀,
      Ωb' x₀ - schurVecPot Ωb Ωa Θaa Θab x₀, fun x hx ↦ ⟨?_, ?_, ?_⟩⟩
    · ext q; rw [Pi.add_apply, Pi.sub_apply]
      refine (eq_add_of_sub_eq (eq_const_of_forall_coordPartial_eq_zero hI
        ((hφb'_cd q).sub (hcol_cd q)) (fun i y hy ↦ ?_) hx hx₀)).trans (add_comm _ _)
      rw [coordPartial_sub ((hφb'_cd q).differentiableAt_update hU le_rfl hy i)
          ((hcol_cd q).differentiableAt_update hU le_rfl hy i),
        hφb' i q y hy, hsc_col i q y hy, sub_self]
    · refine (eq_add_of_sub_eq (eq_const_of_forall_coordPartial_eq_zero hI (hΘbb'_cd.sub hmat_cd)
        (fun i y hy ↦ ?_) hx hx₀)).trans (add_comm _ _)
      rw [coordPartial_sub (hΘbb'_cd.differentiableAt_update hU le_rfl hy i)
          (hmat_cd.differentiableAt_update hU le_rfl hy i), hΘbb' i y hy, hsc_mat i y hy, sub_self]
    · ext q; rw [Pi.add_apply, Pi.sub_apply]
      refine (eq_add_of_sub_eq (eq_const_of_forall_coordPartial_eq_zero hI
        ((hΩb'_cd q).sub (hvec_cd q)) (fun i y hy ↦ ?_) hx hx₀)).trans (add_comm _ _)
      rw [coordPartial_sub ((hΩb'_cd q).differentiableAt_update hU le_rfl hy i)
          ((hvec_cd q).differentiableAt_update hU le_rfl hy i),
        hΩb' i q y hy, hsc_vec i q y hy, sub_self]

/-- Pointed integration-constant uniqueness on an open convex box: matching the Schur formulas at
one base point `x₀` determines `φb', Θbb', Ωb'` identically on `Set.univ.pi I`. -/
theorem schurPotentials_eq_of_eq_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Fin N → Set ℝ} (hI : ∀ m : Fin N, IsOpen (I m) ∧ Convex ℝ (I m))
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I)
    {X : Fin N → (Fin N → ℝ) → E} {h : Fin N → (Fin N → ℝ) → ℝ}
    {Ya Ysa : Fin N → (Fin N → ℝ) → Ka → ℝ} {Yb Ysb : Fin N → (Fin N → ℝ) → Kb → ℝ}
    {Ωa : (Fin N → ℝ) → Ka → E} {Ωb Ωb' : (Fin N → ℝ) → Kb → E}
    {Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ} {Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ}
    {Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ} {Θbb Θbb' : (Fin N → ℝ) → Matrix Kb Kb ℝ}
    {φa : (Fin N → ℝ) → Ka → ℝ} {φb φb' : (Fin N → ℝ) → Kb → ℝ}
    (hΘaa_cd : ContDiffOn ℝ 1 Θaa (Set.univ.pi I)) (hΘab_cd : ContDiffOn ℝ 1 Θab (Set.univ.pi I))
    (hΘba_cd : ContDiffOn ℝ 1 Θba (Set.univ.pi I)) (hΘbb_cd : ContDiffOn ℝ 1 Θbb (Set.univ.pi I))
    (hΘbb'_cd : ContDiffOn ℝ 1 Θbb' (Set.univ.pi I))
    (hφa_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ φa y p) (Set.univ.pi I))
    (hφb_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ φb y q) (Set.univ.pi I))
    (hφb'_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ φb' y q) (Set.univ.pi I))
    (hΩa_cd : ∀ p, ContDiffOn ℝ 1 (fun y ↦ Ωa y p) (Set.univ.pi I))
    (hΩb_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ Ωb y q) (Set.univ.pi I))
    (hΩb'_cd : ∀ q, ContDiffOn ℝ 1 (fun y ↦ Ωb' y q) (Set.univ.pi I))
    (hΘaa_unit : ∀ y ∈ Set.univ.pi I, IsUnit (Θaa y))
    (hΘaa : IsMatrixPotentialOn (Set.univ.pi I) Ya Ysa Θaa)
    (hΘab : IsMatrixPotentialOn (Set.univ.pi I) Ya Ysb Θab)
    (hΘba : IsMatrixPotentialOn (Set.univ.pi I) Yb Ysa Θba)
    (hΘbb : IsMatrixPotentialOn (Set.univ.pi I) Yb Ysb Θbb)
    (hφa : IsColPotentialOn (Set.univ.pi I) Ya h φa)
    (hφb : IsColPotentialOn (Set.univ.pi I) Yb h φb)
    (hΩa : IsVecPotentialOn (Set.univ.pi I) X Ysa Ωa)
    (hΩb : IsVecPotentialOn (Set.univ.pi I) X Ysb Ωb)
    (hφb' : IsColPotentialOn (Set.univ.pi I) (schurLinData Yb Θba Θaa Ya)
      (fundamentalTransformH h Ysa Θaa φa) φb')
    (hΘbb' : IsMatrixPotentialOn (Set.univ.pi I) (schurLinData Yb Θba Θaa Ya)
      (schurAdjData Ysb Ysa Θaa Θab) Θbb')
    (hΩb' : IsVecPotentialOn (Set.univ.pi I) (fundamentalTransformX X Ωa Θaa Ya)
      (schurAdjData Ysb Ysa Θaa Θab) Ωb')
    (hφ₀ : φb' x₀ = schurColPot φb Θba Θaa φa x₀)
    (hΘ₀ : Θbb' x₀ = schurMatPot Θbb Θba Θaa Θab x₀)
    (hΩ₀ : Ωb' x₀ = schurVecPot Ωb Ωa Θaa Θab x₀) :
    ∀ x ∈ Set.univ.pi I,
      φb' x = schurColPot φb Θba Θaa φa x ∧
      Θbb' x = schurMatPot Θbb Θba Θaa Θab x ∧
      Ωb' x = schurVecPot Ωb Ωa Θaa Θab x := by
  obtain ⟨cφ, cΘ, cΩ, hc⟩ := schurPotentials_unique_on_box hI hΘaa_cd hΘab_cd hΘba_cd hΘbb_cd
    hΘbb'_cd hφa_cd hφb_cd hφb'_cd hΩa_cd hΩb_cd hΩb'_cd hΘaa_unit hΘaa hΘab hΘba hΘbb hφa hφb
    hΩa hΩb hφb' hΘbb' hΩb'
  obtain ⟨hcφ, hcΘ, hcΩ⟩ := hc x₀ hx₀
  have h1 : cφ = 0 := by rw [hφ₀] at hcφ; exact add_eq_left.mp hcφ.symm
  have h2 : cΘ = 0 := by rw [hΘ₀] at hcΘ; exact add_eq_left.mp hcΘ.symm
  have h3 : cΩ = 0 := by rw [hΩ₀] at hcΩ; exact add_eq_left.mp hcΩ.symm
  intro x hx; simpa [h1, h2, h3] using hc x hx

end DifferentialConsistency

/-! ### 2. Order Independence of Partial Transformations -/

section OrderIndependence

variable {N : ℕ}

private lemma inv_submatrix_equiv_mulVec {K K' : Type*} [Fintype K] [Fintype K']
    [DecidableEq K] [DecidableEq K'] (e : K' ≃ K) (M : Matrix K K ℝ) (v : K → ℝ) :
    (M.submatrix e e)⁻¹ *ᵥ (v ∘ e) = (M⁻¹ *ᵥ v) ∘ e := by
  ext p; rw [Matrix.inv_submatrix_equiv]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_def]
  exact e.sum_comp fun k ↦ M⁻¹ (e p) k * v k

/-- Reindexing `fundamentalTransformR` along `e : K' ≃ K` leaves it invariant. -/
theorem fundamentalTransformR_submatrix_equiv {K K' E : Type*} [Fintype K] [Fintype K']
    [DecidableEq K] [DecidableEq K'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : K' ≃ K) (r : (Fin N → ℝ) → E) (ΩX : (Fin N → ℝ) → K → E)
    (Θ : (Fin N → ℝ) → Matrix K K ℝ) (φh : (Fin N → ℝ) → K → ℝ) (x : Fin N → ℝ) :
    fundamentalTransformR r (fun y ↦ ΩX y ∘ e) (fun y ↦ (Θ y).submatrix e e)
        (fun y ↦ φh y ∘ e) x = fundamentalTransformR r ΩX Θ φh x := by
  simp only [fundamentalTransformR_apply, inv_submatrix_equiv_mulVec]
  congr 1; exact e.sum_comp fun p ↦ ((Θ x)⁻¹ *ᵥ φh x) p • ΩX x p

/-- Reindexing `fundamentalTransformH` along `e : K' ≃ K` leaves it invariant. -/
theorem fundamentalTransformH_submatrix_equiv {K K' : Type*} [Fintype K] [Fintype K']
    [DecidableEq K] [DecidableEq K'] (e : K' ≃ K) (h : Fin N → (Fin N → ℝ) → ℝ)
    (Ystar : Fin N → (Fin N → ℝ) → K → ℝ) (Θ : (Fin N → ℝ) → Matrix K K ℝ)
    (φh : (Fin N → ℝ) → K → ℝ) (i : Fin N) (x : Fin N → ℝ) :
    fundamentalTransformH h (fun m y ↦ Ystar m y ∘ e) (fun y ↦ (Θ y).submatrix e e)
        (fun y ↦ φh y ∘ e) i x = fundamentalTransformH h Ystar Θ φh i x := by
  rw [fundamentalTransformH_apply, fundamentalTransformH_apply, inv_submatrix_equiv_mulVec]
  simp only [dotProduct, Function.comp_def]
  congr 1; exact e.sum_comp fun p ↦ Ystar i x p * ((Θ x)⁻¹ *ᵥ φh x) p

/-- Reindexing `fundamentalTransformX` along `e : K' ≃ K` leaves it invariant. -/
theorem fundamentalTransformX_submatrix_equiv {K K' E : Type*} [Fintype K] [Fintype K']
    [DecidableEq K] [DecidableEq K'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : K' ≃ K) (X : Fin N → (Fin N → ℝ) → E) (ΩX : (Fin N → ℝ) → K → E)
    (Θ : (Fin N → ℝ) → Matrix K K ℝ) (Y : Fin N → (Fin N → ℝ) → K → ℝ)
    (i : Fin N) (x : Fin N → ℝ) :
    fundamentalTransformX X (fun y ↦ ΩX y ∘ e) (fun y ↦ (Θ y).submatrix e e)
        (fun m y ↦ Y m y ∘ e) i x = fundamentalTransformX X ΩX Θ Y i x := by
  simp only [fundamentalTransformX_apply, inv_submatrix_equiv_mulVec]
  congr 1; exact e.sum_comp fun p ↦ ((Θ x)⁻¹ *ᵥ Y i x) p • ΩX x p

/-- Reindexing `fundRotationCoeff` along `e : K' ≃ K` leaves it invariant. -/
theorem fundRotationCoeff_submatrix_equiv {K K' : Type*} [Fintype K] [Fintype K']
    [DecidableEq K] [DecidableEq K'] (e : K' ≃ K) (β : Fin N → Fin N → (Fin N → ℝ) → ℝ)
    (Y Ystar : Fin N → (Fin N → ℝ) → K → ℝ) (Θ : (Fin N → ℝ) → Matrix K K ℝ)
    (i j : Fin N) (x : Fin N → ℝ) :
    fundRotationCoeff β (fun m y ↦ Y m y ∘ e) (fun m y ↦ Ystar m y ∘ e)
        (fun y ↦ (Θ y).submatrix e e) i j x = fundRotationCoeff β Y Ystar Θ i j x := by
  rw [fundRotationCoeff_apply, fundRotationCoeff_apply, inv_submatrix_equiv_mulVec]
  simp only [dotProduct, Function.comp_def]
  congr 1; exact e.sum_comp fun p ↦ Ystar j x p * ((Θ x)⁻¹ *ᵥ Y i x) p

private lemma sum_elim_comp_swap {α β γ : Type*} (f : α → γ) (g : β → γ) :
    (Sum.elim f g) ∘ (Equiv.sumComm β α) = Sum.elim g f := by
  ext x; cases x <;> rfl

variable {Ka Kb : Type*} [Fintype Ka] [Fintype Kb] [DecidableEq Ka] [DecidableEq Kb]

omit [Fintype Ka] [Fintype Kb] [DecidableEq Ka] [DecidableEq Kb] in
private lemma splitBlockMatrix_sumComm (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ)
    (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ) (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ)
    (Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ) (x : Fin N → ℝ) :
    (splitBlockMatrix Θaa Θab Θba Θbb x).submatrix
        (Equiv.sumComm Kb Ka) (Equiv.sumComm Kb Ka) =
      splitBlockMatrix Θbb Θba Θab Θaa x := by
  simp [splitBlockMatrix_apply]

/-- Swap symmetry (`Equiv.sumComm`) of `fundamentalTransformR` on block-split data. -/
theorem fundamentalTransformR_sumComm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : (Fin N → ℝ) → E) (Ωa : (Fin N → ℝ) → Ka → E) (Ωb : (Fin N → ℝ) → Kb → E)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ)
    (φa : (Fin N → ℝ) → Ka → ℝ) (φb : (Fin N → ℝ) → Kb → ℝ) (x : Fin N → ℝ) :
    fundamentalTransformR r (splitVecE Ωb Ωa) (splitBlockMatrix Θbb Θba Θab Θaa)
        (splitVecE φb φa) x =
      fundamentalTransformR r (splitVecE Ωa Ωb) (splitBlockMatrix Θaa Θab Θba Θbb)
        (splitVecE φa φb) x := by
  have h := fundamentalTransformR_submatrix_equiv (Equiv.sumComm Kb Ka) r (splitVecE Ωa Ωb)
    (splitBlockMatrix Θaa Θab Θba Θbb) (splitVecE φa φb) x
  simpa [splitVecE_apply, splitBlockMatrix_sumComm, sum_elim_comp_swap] using h

/-- Swap symmetry (`Equiv.sumComm`) of `fundamentalTransformH` on block-split data. -/
theorem fundamentalTransformH_sumComm (h : Fin N → (Fin N → ℝ) → ℝ)
    (Ysa : Fin N → (Fin N → ℝ) → Ka → ℝ) (Ysb : Fin N → (Fin N → ℝ) → Kb → ℝ)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ)
    (φa : (Fin N → ℝ) → Ka → ℝ) (φb : (Fin N → ℝ) → Kb → ℝ) (i : Fin N) (x : Fin N → ℝ) :
    fundamentalTransformH h (splitVecData Ysb Ysa) (splitBlockMatrix Θbb Θba Θab Θaa)
        (splitVecE φb φa) i x =
      fundamentalTransformH h (splitVecData Ysa Ysb) (splitBlockMatrix Θaa Θab Θba Θbb)
        (splitVecE φa φb) i x := by
  have h0 := fundamentalTransformH_submatrix_equiv (Equiv.sumComm Kb Ka) h (splitVecData Ysa Ysb)
    (splitBlockMatrix Θaa Θab Θba Θbb) (splitVecE φa φb) i x
  simpa [splitVecData_apply, splitVecE_apply, splitBlockMatrix_sumComm, sum_elim_comp_swap] using h0

/-- Swap symmetry (`Equiv.sumComm`) of `fundamentalTransformX` on block-split data. -/
theorem fundamentalTransformX_sumComm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Fin N → (Fin N → ℝ) → E) (Ωa : (Fin N → ℝ) → Ka → E) (Ωb : (Fin N → ℝ) → Kb → E)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ)
    (Ya : Fin N → (Fin N → ℝ) → Ka → ℝ) (Yb : Fin N → (Fin N → ℝ) → Kb → ℝ)
    (i : Fin N) (x : Fin N → ℝ) :
    fundamentalTransformX X (splitVecE Ωb Ωa) (splitBlockMatrix Θbb Θba Θab Θaa)
        (splitVecData Yb Ya) i x =
      fundamentalTransformX X (splitVecE Ωa Ωb) (splitBlockMatrix Θaa Θab Θba Θbb)
        (splitVecData Ya Yb) i x := by
  have h0 := fundamentalTransformX_submatrix_equiv (Equiv.sumComm Kb Ka) X (splitVecE Ωa Ωb)
    (splitBlockMatrix Θaa Θab Θba Θbb) (splitVecData Ya Yb) i x
  simpa [splitVecE_apply, splitVecData_apply, splitBlockMatrix_sumComm, sum_elim_comp_swap] using h0

/-- Swap symmetry (`Equiv.sumComm`) of `fundRotationCoeff` on block-split data. -/
theorem fundRotationCoeff_sumComm (β : Fin N → Fin N → (Fin N → ℝ) → ℝ)
    (Ya Ysa : Fin N → (Fin N → ℝ) → Ka → ℝ) (Yb Ysb : Fin N → (Fin N → ℝ) → Kb → ℝ)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ)
    (i j : Fin N) (x : Fin N → ℝ) :
    fundRotationCoeff β (splitVecData Yb Ya) (splitVecData Ysb Ysa)
        (splitBlockMatrix Θbb Θba Θab Θaa) i j x =
      fundRotationCoeff β (splitVecData Ya Yb) (splitVecData Ysa Ysb)
        (splitBlockMatrix Θaa Θab Θba Θbb) i j x := by
  have h0 := fundRotationCoeff_submatrix_equiv (Equiv.sumComm Kb Ka) β (splitVecData Ya Yb)
    (splitVecData Ysa Ysb) (splitBlockMatrix Θaa Θab Θba Θbb) i j x
  simpa [splitVecData_apply, splitBlockMatrix_sumComm, sum_elim_comp_swap] using h0

/-- **Order independence (permutability)** of partial vectorial fundamental transformations:
applying `{a}` then `{b}` yields the exact same `(r, h, X, β)` as applying `{b}` then `{a}`
whenever `Θaa x`, `Θbb x`, and the full block matrix `splitBlockMatrix Θaa Θab Θba Θbb x` are
invertible. -/
theorem fundamentalTransformSuperposition_comm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r : (Fin N → ℝ) → E) (X : Fin N → (Fin N → ℝ) → E)
    (h : Fin N → (Fin N → ℝ) → ℝ) (β : Fin N → Fin N → (Fin N → ℝ) → ℝ)
    (Ya Ysa : Fin N → (Fin N → ℝ) → Ka → ℝ) (Yb Ysb : Fin N → (Fin N → ℝ) → Kb → ℝ)
    (Ωa : (Fin N → ℝ) → Ka → E) (Ωb : (Fin N → ℝ) → Kb → E)
    (Θaa : (Fin N → ℝ) → Matrix Ka Ka ℝ) (Θab : (Fin N → ℝ) → Matrix Ka Kb ℝ)
    (Θba : (Fin N → ℝ) → Matrix Kb Ka ℝ) (Θbb : (Fin N → ℝ) → Matrix Kb Kb ℝ)
    (φa : (Fin N → ℝ) → Ka → ℝ) (φb : (Fin N → ℝ) → Kb → ℝ) {x : Fin N → ℝ}
    (hΘaa : IsUnit (Θaa x)) (hΘbb : IsUnit (Θbb x))
    (hfull : IsUnit (splitBlockMatrix Θaa Θab Θba Θbb x)) :
    (fundamentalTransformR (fundamentalTransformR r Ωa Θaa φa) (schurVecPot Ωb Ωa Θaa Θab)
        (schurMatPot Θbb Θba Θaa Θab) (schurColPot φb Θba Θaa φa) x =
      fundamentalTransformR (fundamentalTransformR r Ωb Θbb φb) (schurVecPot Ωa Ωb Θbb Θba)
        (schurMatPot Θaa Θab Θbb Θba) (schurColPot φa Θab Θbb φb) x) ∧
    (∀ i, fundamentalTransformH (fundamentalTransformH h Ysa Θaa φa)
        (schurAdjData Ysb Ysa Θaa Θab) (schurMatPot Θbb Θba Θaa Θab)
        (schurColPot φb Θba Θaa φa) i x =
      fundamentalTransformH (fundamentalTransformH h Ysb Θbb φb)
        (schurAdjData Ysa Ysb Θbb Θba) (schurMatPot Θaa Θab Θbb Θba)
        (schurColPot φa Θab Θbb φb) i x) ∧
    (∀ i, fundamentalTransformX (fundamentalTransformX X Ωa Θaa Ya) (schurVecPot Ωb Ωa Θaa Θab)
        (schurMatPot Θbb Θba Θaa Θab) (schurLinData Yb Θba Θaa Ya) i x =
      fundamentalTransformX (fundamentalTransformX X Ωb Θbb Yb) (schurVecPot Ωa Ωb Θbb Θba)
        (schurMatPot Θaa Θab Θbb Θba) (schurLinData Ya Θab Θbb Yb) i x) ∧
    (∀ i j, fundRotationCoeff (fundRotationCoeff β Ya Ysa Θaa) (schurLinData Yb Θba Θaa Ya)
        (schurAdjData Ysb Ysa Θaa Θab) (schurMatPot Θbb Θba Θaa Θab) i j x =
      fundRotationCoeff (fundRotationCoeff β Yb Ysb Θbb) (schurLinData Ya Θab Θbb Yb)
        (schurAdjData Ysa Ysb Θbb Θba) (schurMatPot Θaa Θab Θbb Θba) i j x) := by
  have hSab : IsUnit (schurMatPot Θbb Θba Θaa Θab x) :=
    (isUnit_splitBlockMatrix_iff Θaa Θab Θba Θbb hΘaa).mp hfull
  have hfull_swap : IsUnit (splitBlockMatrix Θbb Θba Θab Θaa x) := by
    rw [← splitBlockMatrix_sumComm Θaa Θab Θba Θbb x]
    exact (Matrix.isUnit_submatrix_equiv (Equiv.sumComm Kb Ka) (Equiv.sumComm Kb Ka)).mpr hfull
  have hSba : IsUnit (schurMatPot Θaa Θab Θbb Θba x) :=
    (isUnit_splitBlockMatrix_iff Θbb Θba Θab Θaa hΘbb).mp hfull_swap
  have hab := fundamentalTransformSuperposition_eq r X h β Ya Ysa Yb Ysb Ωa Ωb
    Θaa Θab Θba Θbb φa φb hΘaa hSab
  have hba := fundamentalTransformSuperposition_eq r X h β Yb Ysb Ya Ysa Ωb Ωa
    Θbb Θba Θab Θaa φb φa hΘbb hSba
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [← hab.1, ← hba.1, fundamentalTransformR_sumComm]
  · rw [← hab.2.1 i, ← hba.2.1 i, fundamentalTransformH_sumComm]
  · rw [← hab.2.2.1 i, ← hba.2.2.1 i, fundamentalTransformX_sumComm]
  · rw [← hab.2.2.2 i j, ← hba.2.2.2 i j, fundRotationCoeff_sumComm]

end OrderIndependence

/-! ### 3. Case `K = 2` Superposition, Coplanarity, Discrete Laplace Equation, and Arbitrariness -/

section SuperpositionK2

variable {N : ℕ}

/-- Scalar Schur-reduced potential `φb^{{a}} = φb - (θba / θaa) * φa`. -/
noncomputable def schurScalarPot (φb θba θaa φa : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  φb x - (θba x / θaa x) * φa x

/-- Definitional unfolding of `schurScalarPot`. -/
theorem schurScalarPot_def (φb θba θaa φa : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    schurScalarPot φb θba θaa φa x = φb x - (θba x / θaa x) * φa x := by rfl

/-- Pointwise evaluation of `schurScalarPot`. -/
@[simp, grind =]
theorem schurScalarPot_apply (φb θba θaa φa : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    schurScalarPot φb θba θaa φa x = φb x - (θba x / θaa x) * φa x := by rfl

/-- Explicit `K = 2` scalar-pair fundamental superposition `r^{{a,b}}`. -/
noncomputable def fundSuperposition2R {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb : (Fin N → ℝ) → E) (θa θb θaa θab θba θbb : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : E :=
  let d := θaa x * θbb x - θab x * θba x
  r x - ((θbb x * θa x - θab x * θb x) / d) • Xa x -
    ((θaa x * θb x - θba x * θa x) / d) • Xb x

/-- Definitional unfolding of `fundSuperposition2R`. -/
theorem fundSuperposition2R_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb : (Fin N → ℝ) → E) (θa θb θaa θab θba θbb : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundSuperposition2R r Xa Xb θa θb θaa θab θba θbb x =
      r x - ((θbb x * θa x - θab x * θb x) / (θaa x * θbb x - θab x * θba x)) • Xa x -
        ((θaa x * θb x - θba x * θa x) / (θaa x * θbb x - θab x * θba x)) • Xb x := by rfl

/-- Pointwise evaluation of `fundSuperposition2R`. -/
@[simp, grind =]
theorem fundSuperposition2R_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb : (Fin N → ℝ) → E) (θa θb θaa θab θba θbb : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    fundSuperposition2R r Xa Xb θa θb θaa θab θba θbb x =
      r x - ((θbb x * θa x - θab x * θb x) / (θaa x * θbb x - θab x * θba x)) • Xa x -
        ((θaa x * θb x - θba x * θa x) / (θaa x * θbb x - θab x * θba x)) • Xb x := by rfl

/-- Explicit `K = 2` superposition `fundSuperposition2R` agrees with `Fin 2`
`fundamentalTransformR` when `θaa x * θbb x - θab x * θba x ≠ 0`. -/
theorem fundSuperposition2R_eq_vectorial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb : (Fin N → ℝ) → E) (θa θb θaa θab θba θbb : (Fin N → ℝ) → ℝ) {x : Fin N → ℝ}
    (hdet : θaa x * θbb x - θab x * θba x ≠ 0) :
    fundSuperposition2R r Xa Xb θa θb θaa θab θba θbb x =
      fundamentalTransformR r (fun y ↦ ![Xa y, Xb y])
        (fun y ↦ Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => θaa y | 0, 1 => θab y | 1, 0 => θba y | 1, 1 => θbb y)
        (fun y ↦ ![θa y, θb y]) x := by
  rw [fundSuperposition2R_apply, fundamentalTransformR_apply, Matrix.inv_def, Ring.inverse_eq_inv',
    Matrix.adjugate_fin_two, Matrix.det_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul]
  have hc1 : (θaa x * θbb x - θab x * θba x)⁻¹ * θbb x * θa x +
      (θaa x * θbb x - θab x * θba x)⁻¹ * -θab x * θb x =
      (θbb x * θa x - θab x * θb x) / (θaa x * θbb x - θab x * θba x) := by
    field_simp; ring
  have hc2 : (θaa x * θbb x - θab x * θba x)⁻¹ * -θba x * θa x +
      (θaa x * θbb x - θab x * θba x)⁻¹ * θaa x * θb x =
      (θaa x * θb x - θba x * θa x) / (θaa x * θbb x - θab x * θba x) := by
    field_simp; ring
  rw [hc1, hc2]; module

/-- Discrete Laplace equation satisfied by the `K = 2` superposition vertices
`r, r^{a}, r^{b}, r^{a,b}`. -/
theorem fundSuperposition2R_laplace_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb : (Fin N → ℝ) → E) (θa θb θaa θab θba θbb : (Fin N → ℝ) → ℝ) {x : Fin N → ℝ}
    (hθa : θa x ≠ 0) (hθb : θb x ≠ 0) (hθaa : θaa x ≠ 0) (hθbb : θbb x ≠ 0)
    (hdet : θaa x * θbb x - θab x * θba x ≠ 0) :
    fundSuperposition2R r Xa Xb θa θb θaa θab θba θbb x - r x =
      (schurScalarPot θa θab θbb θb x * θaa x /
          (schurScalarPot θaa θab θbb θba x * θa x)) •
        (scalarFundamentalTransformR r Xa θa θaa x - r x) +
      (schurScalarPot θb θba θaa θa x * θbb x /
          (schurScalarPot θbb θba θaa θab x * θb x)) •
        (scalarFundamentalTransformR r Xb θb θbb x - r x) := by
  have h1 : schurScalarPot θaa θab θbb θba x ≠ 0 := by
    rw [schurScalarPot_apply]; intro h; apply hdet; field_simp at h; linear_combination h
  have h2 : schurScalarPot θbb θba θaa θab x ≠ 0 := by
    rw [schurScalarPot_apply]; intro h; apply hdet; field_simp at h; linear_combination h
  rw [fundSuperposition2R_apply, scalarFundamentalTransformR_apply,
    scalarFundamentalTransformR_apply]
  simp only [schurScalarPot_apply] at h1 h2 ⊢
  rw [sub_sub_cancel_left, sub_sub_cancel_left, smul_neg, smul_neg, smul_smul, smul_smul]
  have hc1 : (θa x - θab x / θbb x * θb x) * θaa x / ((θaa x - θab x / θbb x * θba x) * θa x) *
      (θa x / θaa x) = (θbb x * θa x - θab x * θb x) / (θaa x * θbb x - θab x * θba x) := by
    field_simp
  have hc2 : (θb x - θba x / θaa x * θa x) * θbb x / ((θbb x - θba x / θaa x * θab x) * θb x) *
      (θb x / θbb x) = (θaa x * θb x - θba x * θa x) / (θaa x * θbb x - θab x * θba x) := by
    field_simp
  rw [hc1, hc2]; module

/-- `r^{a,b}` lies in the affine plane spanned by `r, r^{a}, r^{b}`. -/
theorem fundSuperposition2R_mem_affineSpan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb : (Fin N → ℝ) → E) (θa θb θaa θab θba θbb : (Fin N → ℝ) → ℝ) {x : Fin N → ℝ}
    (hθa : θa x ≠ 0) (hθb : θb x ≠ 0) (hθaa : θaa x ≠ 0) (hθbb : θbb x ≠ 0)
    (hdet : θaa x * θbb x - θab x * θba x ≠ 0) :
    fundSuperposition2R r Xa Xb θa θb θaa θab θba θbb x ∈
      affineSpan ℝ ({r x, scalarFundamentalTransformR r Xa θa θaa x,
        scalarFundamentalTransformR r Xb θb θbb x} : Set E) := by
  let S : Set E := {r x, scalarFundamentalTransformR r Xa θa θaa x,
    scalarFundamentalTransformR r Xb θb θbb x}
  have hr : r x ∈ affineSpan ℝ S := mem_affineSpan ℝ (by simp [S])
  have hra : scalarFundamentalTransformR r Xa θa θaa x ∈ affineSpan ℝ S :=
    mem_affineSpan ℝ (by simp [S])
  have hrb : scalarFundamentalTransformR r Xb θb θbb x ∈ affineSpan ℝ S :=
    mem_affineSpan ℝ (by simp [S])
  have hv : fundSuperposition2R r Xa Xb θa θb θaa θab θba θbb x -ᵥ r x ∈
      (affineSpan ℝ S).direction := by
    change fundSuperposition2R r Xa Xb θa θb θaa θab θba θbb x - r x ∈ (affineSpan ℝ S).direction
    rw [fundSuperposition2R_laplace_eq r Xa Xb θa θb θaa θab θba θbb hθa hθb hθaa hθbb hdet]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hra hr))
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hrb hr))
  simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv hr

/-- Coplanarity of the elementary superposition quadrilateral `{r, r^{a}, r^{b}, r^{a,b}}`. -/
theorem fundSuperposition2R_coplanar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb : (Fin N → ℝ) → E) (θa θb θaa θab θba θbb : (Fin N → ℝ) → ℝ) {x : Fin N → ℝ}
    (hθa : θa x ≠ 0) (hθb : θb x ≠ 0) (hθaa : θaa x ≠ 0) (hθbb : θbb x ≠ 0)
    (hdet : θaa x * θbb x - θab x * θba x ≠ 0) :
    Coplanar ℝ ({r x, scalarFundamentalTransformR r Xa θa θaa x,
      scalarFundamentalTransformR r Xb θb θbb x,
      fundSuperposition2R r Xa Xb θa θb θaa θab θba θbb x} : Set E) := by
  let p₀ := r x
  let p₁ := scalarFundamentalTransformR r Xa θa θaa x
  let p₂ := scalarFundamentalTransformR r Xb θb θbb x
  let p₃ := fundSuperposition2R r Xa Xb θa θb θaa θab θba θbb x
  have hp₃ := fundSuperposition2R_mem_affineSpan r Xa Xb θa θb θaa θab θba θbb
    hθa hθb hθaa hθbb hdet
  have hset : ({p₀, p₁, p₂, p₃} : Set E) = insert p₃ ({p₀, p₁, p₂} : Set E) := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  change Coplanar ℝ ({p₀, p₁, p₂, p₃} : Set E)
  rw [hset, coplanar_insert_iff_of_mem_affineSpan hp₃]
  exact (collinear_pair ℝ p₁ p₂).coplanar_insert p₀

/-- **Integration-constant freedom for `K = 2`**: any affine combination
`r + ca • (r^{a} - r) + cb • (r^{b} - r)` with `ca ≠ 0`, `cb ≠ 0`, and `ca + cb ≠ 1` is realized
by unique off-diagonal constants `(cab, cba)` with invertible `2 × 2` matrix when `Xa x, Xb x`
are linearly independent. -/
theorem fundSuperposition2R_realizes_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r Xa Xb : (Fin N → ℝ) → E) (θa θb θaa θbb : (Fin N → ℝ) → ℝ) {x : Fin N → ℝ}
    (hθa : θa x ≠ 0) (hθb : θb x ≠ 0) (hθaa : θaa x ≠ 0) (hθbb : θbb x ≠ 0)
    (hli : LinearIndependent ℝ ![Xa x, Xb x]) {ca cb : ℝ}
    (hca : ca ≠ 0) (hcb : cb ≠ 0) (hsum : ca + cb ≠ 1) :
    ∃! p : ℝ × ℝ, θaa x * θbb x - p.1 * p.2 ≠ 0 ∧
      fundSuperposition2R r Xa Xb θa θb θaa (fun _ ↦ p.1) (fun _ ↦ p.2) θbb x =
        r x + ca • (scalarFundamentalTransformR r Xa θa θaa x - r x) +
          cb • (scalarFundamentalTransformR r Xb θb θbb x - r x) := by
  let cab := ((1 - ca) / cb) * (θbb x * θa x / θb x)
  let cba := ((1 - cb) / ca) * (θaa x * θb x / θa x)
  have hsum1 : ca + cb - 1 ≠ 0 := sub_ne_zero.mpr hsum
  have hfac : θaa x * θbb x - cab * cba = θaa x * θbb x * ((ca + cb - 1) / (ca * cb)) := by
    dsimp [cab, cba]; field_simp; ring
  have hdet_w : θaa x * θbb x - cab * cba ≠ 0 := by
    rw [hfac]; exact mul_ne_zero (mul_ne_zero hθaa hθbb) (div_ne_zero hsum1 (mul_ne_zero hca hcb))
  refine ⟨(cab, cba), ⟨hdet_w, ?_⟩, ?_⟩
  · rw [fundSuperposition2R_apply, scalarFundamentalTransformR_apply,
      scalarFundamentalTransformR_apply, sub_sub_cancel_left, sub_sub_cancel_left, smul_neg,
      smul_neg, smul_smul, smul_smul]
    have ha : (θbb x * θa x - cab * θb x) / (θaa x * θbb x - cab * cba) = ca * (θa x / θaa x) := by
      rw [hfac]; dsimp [cab]; field_simp; ring
    have hb : (θaa x * θb x - cba * θa x) / (θaa x * θbb x - cab * cba) = cb * (θb x / θbb x) := by
      rw [hfac]; dsimp [cba]; field_simp; ring
    rw [ha, hb]; module
  · rintro ⟨p1, p2⟩ ⟨hpdet, hpeq⟩
    dsimp only at hpdet hpeq
    rw [fundSuperposition2R_apply, scalarFundamentalTransformR_apply,
      scalarFundamentalTransformR_apply, sub_sub_cancel_left, sub_sub_cancel_left, smul_neg,
      smul_neg, smul_smul, smul_smul] at hpeq
    have hzero : (-((θbb x * θa x - p1 * θb x) / (θaa x * θbb x - p1 * p2)) +
          ca * (θa x / θaa x)) • Xa x +
        (-((θaa x * θb x - p2 * θa x) / (θaa x * θbb x - p1 * p2)) +
          cb * (θb x / θbb x)) • Xb x = 0 := by
      calc (-((θbb x * θa x - p1 * θb x) / (θaa x * θbb x - p1 * p2)) +
            ca * (θa x / θaa x)) • Xa x +
          (-((θaa x * θb x - p2 * θa x) / (θaa x * θbb x - p1 * p2)) +
            cb * (θb x / θbb x)) • Xb x
        _ = (r x - ((θbb x * θa x - p1 * θb x) / (θaa x * θbb x - p1 * p2)) • Xa x -
            ((θaa x * θb x - p2 * θa x) / (θaa x * θbb x - p1 * p2)) • Xb x) -
            (r x + -((ca * (θa x / θaa x)) • Xa x) + -((cb * (θb x / θbb x)) • Xb x)) := by module
        _ = 0 := sub_eq_zero.mpr hpeq
    have hlin := Fintype.linearIndependent_iff.mp hli
      ![-((θbb x * θa x - p1 * θb x) / (θaa x * θbb x - p1 * p2)) + ca * (θa x / θaa x),
        -((θaa x * θb x - p2 * θa x) / (θaa x * θbb x - p1 * p2)) + cb * (θb x / θbb x)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hlin
    have h0 := hlin hzero 0; have h1 := hlin hzero 1; dsimp at h0 h1
    have hc1 : (θbb x * θa x - p1 * θb x) / (θaa x * θbb x - p1 * p2) = ca * (θa x / θaa x) := by
      linarith
    have hc2 : (θaa x * θb x - p2 * θa x) / (θaa x * θbb x - p1 * p2) = cb * (θb x / θbb x) := by
      linarith
    have hpdet' : θbb x * θaa x - p1 * p2 ≠ 0 := by intro h; apply hpdet; linarith
    have hpdet'' : θaa x * θbb x - p2 * p1 ≠ 0 := by intro h; apply hpdet; linarith
    let u := p1 * θb x / (θbb x * θa x)
    let v := p2 * θa x / (θaa x * θb x)
    have huv_ne : 1 - u * v ≠ 0 := by
      intro h; apply hpdet; dsimp [u, v] at h; field_simp at h; linear_combination h
    have h1uv' : 1 - u * v = (θaa x * θbb x - p1 * p2) / (θaa x * θbb x) := by
      dsimp [u, v]; field_simp
    have hu1 : ca * (1 - u * v) = 1 - u := by
      rw [h1uv']; dsimp [u]; field_simp [hpdet'] at hc1 ⊢; linear_combination -hc1
    have hv1 : cb * (1 - u * v) = 1 - v := by
      rw [h1uv']; dsimp [v]; field_simp [hpdet''] at hc2 ⊢; linear_combination -hc2
    have huv_eq : (ca + cb - 1) * (1 - u * v) = ca * cb * (1 - u * v) ^ 2 := by
      calc (ca + cb - 1) * (1 - u * v)
        _ = ca * (1 - u * v) + cb * (1 - u * v) - (1 - u * v) := by ring
        _ = (1 - u) + (1 - v) - (1 - u * v) := by rw [hu1, hv1]
        _ = (1 - u) * (1 - v) := by ring
        _ = (ca * (1 - u * v)) * (cb * (1 - u * v)) := by rw [← hu1, ← hv1]
        _ = ca * cb * (1 - u * v) ^ 2 := by ring
    have h1uv : 1 - u * v = (ca + cb - 1) / (ca * cb) := by
      have hdiv := mul_right_cancel₀ huv_ne (by linear_combination huv_eq :
        (ca + cb - 1) * (1 - u * v) = (ca * cb * (1 - u * v)) * (1 - u * v))
      field_simp; linear_combination -hdiv
    have hu : u = (1 - ca) / cb := by
      have h' : ca * ((ca + cb - 1) / (ca * cb)) = 1 - u := by rwa [h1uv] at hu1
      have h'' : cb * (1 - u) = ca + cb - 1 := by field_simp at h'; linear_combination -h'
      field_simp; linarith
    have hv : v = (1 - cb) / ca := by
      have h' : cb * ((ca + cb - 1) / (ca * cb)) = 1 - v := by rwa [h1uv] at hv1
      have h'' : ca * (1 - v) = ca + cb - 1 := by field_simp at h'; linear_combination -h'
      field_simp; linarith
    ext
    · change p1 = cab; dsimp [cab, u] at hu ⊢; field_simp at hu ⊢; linear_combination hu
    · change p2 = cba; dsimp [cba, v] at hv ⊢; field_simp at hv ⊢; linear_combination hv

/-- Converse integration-constant characterization for `K = 2`: when the `2 × 2` matrix is
invertible and both reduced potentials `θ^{a{b}}, θ^{b{a}}` are nonzero, `r^{a,b}` expresses as
`r + ca • (r^{a} - r) + cb • (r^{b} - r)` with `ca ≠ 0`, `cb ≠ 0`, and `ca + cb ≠ 1`. -/
theorem fundSuperposition2R_affine_coeffs_of_invertible {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r Xa Xb : (Fin N → ℝ) → E)
    (θa θb θaa θab θba θbb : (Fin N → ℝ) → ℝ) {x : Fin N → ℝ}
    (hθa : θa x ≠ 0) (hθb : θb x ≠ 0) (hθaa : θaa x ≠ 0) (hθbb : θbb x ≠ 0)
    (hdet : θaa x * θbb x - θab x * θba x ≠ 0)
    (hsa : schurScalarPot θa θab θbb θb x ≠ 0)
    (hsb : schurScalarPot θb θba θaa θa x ≠ 0) :
    ∃ ca cb : ℝ, ca ≠ 0 ∧ cb ≠ 0 ∧ ca + cb ≠ 1 ∧
      fundSuperposition2R r Xa Xb θa θb θaa θab θba θbb x =
        r x + ca • (scalarFundamentalTransformR r Xa θa θaa x - r x) +
          cb • (scalarFundamentalTransformR r Xb θb θbb x - r x) := by
  have h1 : schurScalarPot θaa θab θbb θba x ≠ 0 := by
    rw [schurScalarPot_apply]; intro h; apply hdet; field_simp at h; linear_combination h
  have h2 : schurScalarPot θbb θba θaa θab x ≠ 0 := by
    rw [schurScalarPot_apply]; intro h; apply hdet; field_simp at h; linear_combination h
  let ca := schurScalarPot θa θab θbb θb x * θaa x / (schurScalarPot θaa θab θbb θba x * θa x)
  let cb := schurScalarPot θb θba θaa θa x * θbb x / (schurScalarPot θbb θba θaa θab x * θb x)
  refine ⟨ca, cb, div_ne_zero (mul_ne_zero hsa hθaa) (mul_ne_zero h1 hθa),
    div_ne_zero (mul_ne_zero hsb hθbb) (mul_ne_zero h2 hθb), ?_, ?_⟩
  · intro hsum
    have hdet' : θbb x * θaa x - θab x * θba x ≠ 0 := by intro h; apply hdet; linarith
    have hprod : (ca + cb - 1) * (θa x * θb x * (θbb x * θaa x - θab x * θba x)) =
        (θa x * θbb x - θab x * θb x) * (θb x * θaa x - θba x * θa x) := by
      dsimp [ca, cb]; simp only [schurScalarPot_apply] at h1 h2 ⊢; field_simp [hdet']; ring
    rw [hsum, sub_self, zero_mul] at hprod
    simp only [schurScalarPot_apply] at hsa hsb
    have ha0 : θa x * θbb x - θab x * θb x ≠ 0 := by
      intro h; apply hsa; field_simp; linear_combination h
    have hb0 : θb x * θaa x - θba x * θa x ≠ 0 := by
      intro h; apply hsb; field_simp; linear_combination h
    exact (mul_ne_zero ha0 hb0) hprod.symm
  · have hlap := fundSuperposition2R_laplace_eq r Xa Xb θa θb θaa θab θba θbb
      hθa hθb hθaa hθbb hdet
    rw [add_assoc]
    exact (eq_add_of_sub_eq hlap).trans (add_comm _ _)

end SuperpositionK2

end Papers.arxiv_2308_15959
