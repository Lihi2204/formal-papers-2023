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

public import Papers.arxiv_2304_11394.FieldEquations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Massive Spin-1/2 (Weyl and Dirac Equations) Example

This module formalizes the massive spin-1/2 example from Section 4.2 (`L985–L1054`, `L1241`) of
Zixuan Feng, *Spin Statistics and Field Equations for any Spin* (`arXiv:2304.11394v1`):
explicit rest-frame intertwiners `u^{1/2, 0}(0)` and `u^{0, 1/2}(0)`, all four blocks of the
momentum-dependent spin sum `π^{AB, CD}(p)`, the trivial self-coupling identities, the coupled
massive Weyl equations `m φ = i σ^μ ∂_μ χ` and `m χ = i σ̄^μ ∂_μ φ`, and the equivalent
4-component massive Dirac equation in the Weyl basis with Clifford anticommutation relations.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Matrix Complex TauCeti
open scoped Matrix ComplexConjugate Kronecker

namespace Papers.arxiv_2304_11394

/-! ### 1. Massive Spin-1/2 Rest-Frame Intertwiners and Spin Sums -/

/-- Rest-frame `(1/2, 0)` polarization matrix `u^{1/2, 0}(0) = I₂` indexed by `Fin 2 × Fin 1`. -/
def uHalfZero : Matrix (Fin 2 × Fin 1) (Fin 2) ℂ :=
  Matrix.of fun a σ ↦ if a.1 = σ then 1 else 0

/-- Definitional unfolding of `uHalfZero`. -/
theorem uHalfZero_def :
    uHalfZero = Matrix.of fun a σ ↦ if a.1 = σ then 1 else 0 := by rfl

@[simp]
theorem uHalfZero_apply (a : Fin 2 × Fin 1) (σ : Fin 2) :
    uHalfZero a σ = if a.1 = σ then 1 else 0 := by rfl

/-- Rest-frame `(0, 1/2)` polarization matrix `u^{0, 1/2}(0) = I₂` indexed by `Fin 1 × Fin 2`. -/
def uZeroHalf : Matrix (Fin 1 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a σ ↦ if a.2 = σ then 1 else 0

/-- Definitional unfolding of `uZeroHalf`. -/
theorem uZeroHalf_def :
    uZeroHalf = Matrix.of fun a σ ↦ if a.2 = σ then 1 else 0 := by rfl

@[simp]
theorem uZeroHalf_apply (a : Fin 1 × Fin 2) (σ : Fin 2) :
    uZeroHalf a σ = if a.2 = σ then 1 else 0 := by rfl

/-- `uHalfZero` is an isometric rest-frame `SU(2)`-intertwiner for `(1/2, 0)` spin `1/2`. -/
theorem isIsometricRestIntertwiner_uHalfZero : IsIsometricRestIntertwiner 1 0 1 uHalfZero := by
  refine ⟨fun U ↦ ?_, ?_⟩
  · ext ⟨i, k⟩ σ
    fin_cases k; fin_cases i <;> fin_cases σ <;>
      simp [Matrix.mul_apply, repABMatrix_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  · ext σ τ
    fin_cases σ <;> fin_cases τ <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]

/-- `uZeroHalf` is an isometric rest-frame `SU(2)`-intertwiner for `(0, 1/2)` spin `1/2`. -/
theorem isIsometricRestIntertwiner_uZeroHalf : IsIsometricRestIntertwiner 0 1 1 uZeroHalf := by
  refine ⟨fun U ↦ ?_, ?_⟩
  · ext ⟨k, i⟩ σ
    fin_cases k; fin_cases i <;> fin_cases σ <;>
      simp [Matrix.mul_apply, repABMatrix_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  · ext σ τ
    fin_cases σ <;> fin_cases τ <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]

/-- `Ω_{1/2, 0} u^{1/2, 0}(0) = u^{0, 1/2}(0)`. -/
theorem swapIntertwiner_mul_uHalfZero : swapIntertwiner 1 0 * uHalfZero = uZeroHalf := by
  ext ⟨k, i⟩ σ
  obtain rfl : k = 0 := Fin.ext (by omega)
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum1 (g : Fin (0 + 1) → ℂ) : ∑ b : Fin (0 + 1), g b = g 0 := Fin.sum_univ_one g
  simp only [hsum1]
  fin_cases i <;> fin_cases σ <;> simp

/-- `Ω_{0, 1/2} u^{0, 1/2}(0) = u^{1/2, 0}(0)`. -/
theorem swapIntertwiner_mul_uZeroHalf : swapIntertwiner 0 1 * uZeroHalf = uHalfZero := by
  ext ⟨i, k⟩ σ
  fin_cases k; fin_cases i <;> fin_cases σ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type]

/-- Rest-frame spin sum `π^{1/2, 0; 1/2, 0}(0) = 2 m σ⁰`. -/
theorem spinSum_uHalfZero_uHalfZero_zero {m : ℝ} (hm : 0 < m) (i j : Fin 2) :
    spinSum hm uHalfZero uHalfZero 0 (i, 0) (j, 0) = (2 * m : ℂ) * sigma4 0 i j := by
  rw [spinSum_zero]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Rest-frame spin sum `π^{0, 1/2; 0, 1/2}(0) = 2 m σ̄⁰`. -/
theorem spinSum_uZeroHalf_uZeroHalf_zero {m : ℝ} (hm : 0 < m) (i j : Fin 2) :
    spinSum hm uZeroHalf uZeroHalf 0 (0, i) (0, j) = (2 * m : ℂ) * sigmaBar4 0 i j := by
  rw [spinSum_zero]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Rest-frame spin sum `π^{1/2, 0; 0, 1/2}(0) = 2 m I₂`. -/
theorem spinSum_uHalfZero_uZeroHalf_zero {m : ℝ} (hm : 0 < m) (i j : Fin 2) :
    spinSum hm uHalfZero uZeroHalf 0 (i, 0) (0, j) =
      (2 * m : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  rw [spinSum_zero]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Rest-frame spin sum `π^{0, 1/2; 1/2, 0}(0) = 2 m I₂`. -/
theorem spinSum_uZeroHalf_uHalfZero_zero {m : ℝ} (hm : 0 < m) (i j : Fin 2) :
    spinSum hm uZeroHalf uHalfZero 0 (0, i) (j, 0) =
      (2 * m : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  rw [spinSum_zero]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma conjTransposeSL_pureBoost {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    conjTransposeSL (pureBoost hm p) = pureBoost hm p := by
  apply Subtype.ext
  rw [coe_conjTransposeSL]
  exact (isHermitian_pureBoost hm p).eq

private lemma sum_sigma4_eq_neg_sum_lower_sigmaBar4 (v : Fin 4 → ℝ) :
    ∑ μ : Fin 4, (v μ : ℂ) • sigma4 μ = -∑ μ : Fin 4, (lowerIndex v μ : ℂ) • sigmaBar4 μ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [lowerIndex_apply, pauli_apply] <;> ring

private lemma pureBoost_inv_mul_self {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    (((pureBoost hm p)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        (((pureBoost hm p)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) =
      ((m⁻¹ : ℝ) : ℂ) • (-∑ μ : Fin 4, (lowerIndex (massShellVec m p) μ : ℂ) • sigmaBar4 μ) := by
  let g : Matrix.SpecialLinearGroup (Fin 2) ℂ := (pureBoost hm p)⁻¹
  have hsq : g * g = (pureBoost hm p * pureBoost hm p)⁻¹ := by
    simp only [g, _root_.mul_inv_rev]
  have hcoe : (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.adjugate (((pureBoost hm p : Matrix (Fin 2) (Fin 2) ℂ) *
        (pureBoost hm p : Matrix (Fin 2) (Fin 2) ℂ))) := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, hsq, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.SpecialLinearGroup.coe_mul]
  change (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [hcoe, pureBoost_mul_self hm p, Matrix.adjugate_smul, Fintype.card_fin, pow_one,
    adjugate_vecToHermitian_eq_sum_sigma4, sum_sigma4_eq_neg_sum_lower_sigmaBar4]

/-- Momentum-dependent spin sum `π^{1/2, 0; 1/2, 0}(p) = -2 p_μ σ^μ`. -/
theorem spinSum_uHalfZero_uHalfZero {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) (i j : Fin 2) :
    spinSum hm uHalfZero uHalfZero p (i, 0) (j, 0) =
      2 * (-∑ μ : Fin 4, (lowerIndex (massShellVec m p) μ : ℂ) * sigma4 μ i j) := by
  have hprod : uHalfZero * uHalfZeroᴴ = 1 := by
    ext ⟨a, k⟩ ⟨b, l⟩; fin_cases k; fin_cases l; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [spinSum_eq_boost, hprod, Matrix.mul_one, ← repABMatrix_conjTransposeSL,
    conjTransposeSL_pureBoost hm p, ← map_mul]
  simp only [Matrix.smul_apply, repABMatrix_apply, Matrix.kroneckerMap_apply, repSpinMatrix_one,
    repSpinMatrix_zero, Matrix.one_apply_eq, mul_one, smul_eq_mul,
    Matrix.SpecialLinearGroup.coe_mul, pureBoost_mul_self hm p,
    vecToHermitian_eq_neg_sum_lower_sigma4, Matrix.neg_apply, Matrix.sum_apply]
  have h2m : (2 * m : ℂ) * ((m⁻¹ : ℝ) : ℂ) = 2 := by
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    rw [Complex.ofReal_inv]
    field_simp [hmC]
  calc (2 * m : ℂ) * (((m⁻¹ : ℝ) : ℂ) * -∑ x : Fin 4,
          (lowerIndex (massShellVec m p) x : ℂ) * sigma4 x i j)
      = ((2 * m : ℂ) * ((m⁻¹ : ℝ) : ℂ)) *
          (-∑ x : Fin 4, (lowerIndex (massShellVec m p) x : ℂ) * sigma4 x i j) := by ring
    _ = 2 * (-∑ μ : Fin 4, (lowerIndex (massShellVec m p) μ : ℂ) * sigma4 μ i j) := by rw [h2m]

/-- Momentum-dependent spin sum `π^{0, 1/2; 0, 1/2}(p) = -2 p_μ σ̄^μ`. -/
theorem spinSum_uZeroHalf_uZeroHalf {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) (i j : Fin 2) :
    spinSum hm uZeroHalf uZeroHalf p (0, i) (0, j) =
      2 * (-∑ μ : Fin 4, (lowerIndex (massShellVec m p) μ : ℂ) * sigmaBar4 μ i j) := by
  have hprod : uZeroHalf * uZeroHalfᴴ = 1 := by
    ext ⟨k, a⟩ ⟨l, b⟩; fin_cases k; fin_cases l; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [spinSum_eq_boost, hprod, Matrix.mul_one, ← repABMatrix_conjTransposeSL,
    conjTransposeSL_pureBoost hm p, ← map_mul]
  have hci : conjTransposeInvSL (pureBoost hm p * pureBoost hm p) =
      (pureBoost hm p)⁻¹ * (pureBoost hm p)⁻¹ := by
    rw [map_mul, conjTransposeInvSL_apply, conjTransposeSL_pureBoost hm p]
  simp only [Matrix.smul_apply, repABMatrix_apply, Matrix.kroneckerMap_apply, repSpinMatrix_one,
    repSpinMatrix_zero, Matrix.one_apply_eq, one_mul, smul_eq_mul, hci,
    Matrix.SpecialLinearGroup.coe_mul, pureBoost_inv_mul_self hm p, Matrix.neg_apply,
    Matrix.sum_apply]
  have h2m : (2 * m : ℂ) * ((m⁻¹ : ℝ) : ℂ) = 2 := by
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    rw [Complex.ofReal_inv]
    field_simp [hmC]
  calc (2 * m : ℂ) * (((m⁻¹ : ℝ) : ℂ) * -∑ x : Fin 4,
          (lowerIndex (massShellVec m p) x : ℂ) * sigmaBar4 x i j)
      = ((2 * m : ℂ) * ((m⁻¹ : ℝ) : ℂ)) *
          (-∑ x : Fin 4, (lowerIndex (massShellVec m p) x : ℂ) * sigmaBar4 x i j) := by ring
    _ = 2 * (-∑ μ : Fin 4, (lowerIndex (massShellVec m p) μ : ℂ) * sigmaBar4 μ i j) := by rw [h2m]

/-- Momentum-dependent off-diagonal spin sum `π^{1/2, 0; 0, 1/2}(p) = 2 m I₂`. -/
theorem spinSum_uHalfZero_uZeroHalf {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) (i j : Fin 2) :
    spinSum hm uHalfZero uZeroHalf p (i, 0) (0, j) =
      (2 * m : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  have hprod : uHalfZero * uZeroHalfᴴ = swapIntertwiner 0 1 := by
    ext ⟨a, k⟩ ⟨l, b⟩; fin_cases k; fin_cases l; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [spinSum_eq_boost, hprod, ← repABMatrix_conjTransposeSL]
  have hswap : repABMatrix 1 0 (pureBoost hm p) * swapIntertwiner 0 1 *
      repABMatrix 0 1 (conjTransposeSL (pureBoost hm p)) = swapIntertwiner 0 1 := by
    have h1 := repABMatrix_conjTransposeInvSL_mul_swapIntertwiner 0 1
      (conjTransposeSL (pureBoost hm p))
    rw [conjTransposeInvSL_apply, conjTransposeSL_conjTransposeSL] at h1
    have h2 : repABMatrix 1 0 (pureBoost hm p) *
        (repABMatrix 1 0 (pureBoost hm p)⁻¹ * swapIntertwiner 0 1) =
        repABMatrix 1 0 (pureBoost hm p) *
          (swapIntertwiner 0 1 * repABMatrix 0 1 (conjTransposeSL (pureBoost hm p))) :=
      congrArg (repABMatrix 1 0 (pureBoost hm p) * ·) h1
    rw [← Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul,
      ← Matrix.mul_assoc] at h2
    exact h2.symm
  rw [hswap]
  simp [Matrix.one_apply]

/-- Momentum-dependent off-diagonal spin sum `π^{0, 1/2; 1/2, 0}(p) = 2 m I₂`. -/
theorem spinSum_uZeroHalf_uHalfZero {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) (i j : Fin 2) :
    spinSum hm uZeroHalf uHalfZero p (0, i) (j, 0) =
      (2 * m : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  have hprod : uZeroHalf * uHalfZeroᴴ = swapIntertwiner 1 0 := by
    ext ⟨k, a⟩ ⟨b, l⟩; fin_cases k; fin_cases l; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [spinSum_eq_boost, hprod, ← repABMatrix_conjTransposeSL]
  have hswap : repABMatrix 0 1 (pureBoost hm p) * swapIntertwiner 1 0 *
      repABMatrix 1 0 (conjTransposeSL (pureBoost hm p)) = swapIntertwiner 1 0 := by
    have h1 := repABMatrix_conjTransposeInvSL_mul_swapIntertwiner 1 0
      (conjTransposeSL (pureBoost hm p))
    rw [conjTransposeInvSL_apply, conjTransposeSL_conjTransposeSL] at h1
    have h2 : repABMatrix 0 1 (pureBoost hm p) *
        (repABMatrix 0 1 (pureBoost hm p)⁻¹ * swapIntertwiner 1 0) =
        repABMatrix 0 1 (pureBoost hm p) *
          (swapIntertwiner 1 0 * repABMatrix 1 0 (conjTransposeSL (pureBoost hm p))) :=
      congrArg (repABMatrix 0 1 (pureBoost hm p) * ·) h1
    rw [← Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul,
      ← Matrix.mul_assoc] at h2
    exact h2.symm
  rw [hswap]
  simp [Matrix.one_apply]

/-! ### 2. Massive Weyl Equations and 4-Component Dirac Equation -/

/-- Four-momentum polynomial matrix for `π^{1/2, 0; 1/2, 0}(p) = -2 p_μ σ^μ`. -/
def weylPolyLL : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) (MvPolynomial (Fin 4) ℂ) :=
  Matrix.of fun a b ↦
    ∑ μ : Fin 4, MvPolynomial.C (-2 * (minkowskiMetric μ μ : ℂ) * sigma4 μ a.1 b.1) *
      MvPolynomial.X μ

/-- Definitional unfolding of `weylPolyLL`. -/
theorem weylPolyLL_def :
    weylPolyLL = Matrix.of fun a b ↦
      ∑ μ : Fin 4, MvPolynomial.C (-2 * (minkowskiMetric μ μ : ℂ) * sigma4 μ a.1 b.1) *
        MvPolynomial.X μ := by rfl

/-- Four-momentum polynomial matrix for `π^{0, 1/2; 0, 1/2}(p) = -2 p_μ σ̄^μ`. -/
def weylPolyRR : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (MvPolynomial (Fin 4) ℂ) :=
  Matrix.of fun a b ↦
    ∑ μ : Fin 4, MvPolynomial.C (-2 * (minkowskiMetric μ μ : ℂ) * sigmaBar4 μ a.2 b.2) *
      MvPolynomial.X μ

/-- Definitional unfolding of `weylPolyRR`. -/
theorem weylPolyRR_def :
    weylPolyRR = Matrix.of fun a b ↦
      ∑ μ : Fin 4, MvPolynomial.C (-2 * (minkowskiMetric μ μ : ℂ) * sigmaBar4 μ a.2 b.2) *
        MvPolynomial.X μ := by rfl

/-- Constant four-momentum polynomial matrix for `π^{1/2, 0; 0, 1/2}(p) = 2 m I₂`. -/
def weylPolyLR (m : ℝ) : Matrix (Fin 2 × Fin 1) (Fin 1 × Fin 2) (MvPolynomial (Fin 4) ℂ) :=
  Matrix.of fun a b ↦ MvPolynomial.C ((2 * m : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a.1 b.2)

/-- Definitional unfolding of `weylPolyLR`. -/
theorem weylPolyLR_def (m : ℝ) :
    weylPolyLR m = Matrix.of fun a b ↦
      MvPolynomial.C ((2 * m : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a.1 b.2) := by rfl

/-- Constant four-momentum polynomial matrix for `π^{0, 1/2; 1/2, 0}(p) = 2 m I₂`. -/
def weylPolyRL (m : ℝ) : Matrix (Fin 1 × Fin 2) (Fin 2 × Fin 1) (MvPolynomial (Fin 4) ℂ) :=
  Matrix.of fun a b ↦ MvPolynomial.C ((2 * m : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a.2 b.1)

/-- Definitional unfolding of `weylPolyRL`. -/
theorem weylPolyRL_def (m : ℝ) :
    weylPolyRL m = Matrix.of fun a b ↦
      MvPolynomial.C ((2 * m : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a.2 b.1) := by rfl

private lemma minkowskiMetric_diag_mul_eq (v : Fin 4 → ℝ) (μ : Fin 4) :
    (minkowskiMetric μ μ : ℂ) * (v μ : ℂ) = (lowerIndex v μ : ℂ) := by
  fin_cases μ <;> simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def, lowerIndex_apply]

/-- `weylPolyLL` evaluates to `π^{1/2, 0; 1/2, 0}(p)` on the mass shell. -/
theorem weylPolyLL_eval_massShellVec {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    weylPolyLL.map (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) =
      spinSum hm uHalfZero uHalfZero p := by
  ext ⟨i, k⟩ ⟨j, l⟩
  obtain rfl : k = 0 := Subsingleton.elim k 0
  obtain rfl : l = 0 := Subsingleton.elim l 0
  rw [weylPolyLL_def, Matrix.map_apply, Matrix.of_apply, spinSum_uHalfZero_uHalfZero hm p i j,
    map_sum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, ← minkowskiMetric_diag_mul_eq]
  ring

/-- `weylPolyRR` evaluates to `π^{0, 1/2; 0, 1/2}(p)` on the mass shell. -/
theorem weylPolyRR_eval_massShellVec {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    weylPolyRR.map (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) =
      spinSum hm uZeroHalf uZeroHalf p := by
  ext ⟨k, i⟩ ⟨l, j⟩
  obtain rfl : k = 0 := Subsingleton.elim k 0
  obtain rfl : l = 0 := Subsingleton.elim l 0
  rw [weylPolyRR_def, Matrix.map_apply, Matrix.of_apply, spinSum_uZeroHalf_uZeroHalf hm p i j,
    map_sum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, ← minkowskiMetric_diag_mul_eq]
  ring

/-- `weylPolyLR m` evaluates to `π^{1/2, 0; 0, 1/2}(p)` on the mass shell. -/
theorem weylPolyLR_eval_massShellVec {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    (weylPolyLR m).map (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) =
      spinSum hm uHalfZero uZeroHalf p := by
  ext ⟨i, k⟩ ⟨l, j⟩
  obtain rfl : k = 0 := Subsingleton.elim k 0
  obtain rfl : l = 0 := Subsingleton.elim l 0
  rw [weylPolyLR_def, Matrix.map_apply, Matrix.of_apply, MvPolynomial.eval_C,
    spinSum_uHalfZero_uZeroHalf hm p i j]

/-- `weylPolyRL m` evaluates to `π^{0, 1/2; 1/2, 0}(p)` on the mass shell. -/
theorem weylPolyRL_eval_massShellVec {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    (weylPolyRL m).map (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) =
      spinSum hm uZeroHalf uHalfZero p := by
  ext ⟨k, i⟩ ⟨j, l⟩
  obtain rfl : k = 0 := Subsingleton.elim k 0
  obtain rfl : l = 0 := Subsingleton.elim l 0
  rw [weylPolyRL_def, Matrix.map_apply, Matrix.of_apply, MvPolynomial.eval_C,
    spinSum_uZeroHalf_uHalfZero hm p i j]

/-- Twisted spin-sum relation `Π^{1/2, 0; 0, 1/2}(p) = (2 m)⁻¹ π^{1/2, 0; 1/2, 0}(p) Ω_{1/2, 0}ᴴ`.
-/
theorem twistedSpinSum_uHalfZero_uZeroHalf_eq {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    twistedSpinSum hm uHalfZero uZeroHalf p =
      ((2 * m : ℂ)⁻¹) • (spinSum hm uHalfZero uHalfZero p * (swapIntertwiner 1 0)ᴴ) :=
  twistedSpinSum_eq_spinSum_mul_swap_of_eq hm uHalfZero swapIntertwiner_mul_uHalfZero p

/-- Twisted spin-sum relation `Π^{0, 1/2; 1/2, 0}(p) = (2 m)⁻¹ π^{0, 1/2; 0, 1/2}(p) Ω_{0, 1/2}ᴴ`.
-/
theorem twistedSpinSum_uZeroHalf_uHalfZero_eq {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    twistedSpinSum hm uZeroHalf uHalfZero p =
      ((2 * m : ℂ)⁻¹) • (spinSum hm uZeroHalf uZeroHalf p * (swapIntertwiner 0 1)ᴴ) :=
  twistedSpinSum_eq_spinSum_mul_swap_of_eq hm uZeroHalf swapIntertwiner_mul_uZeroHalf p

/-- Twisted spin-sum relation `Π^{1/2, 0; 1/2, 0}(p) = (2 m)⁻¹ π^{1/2, 0; 0, 1/2}(p) Ω_{0, 1/2}ᴴ`.
-/
theorem twistedSpinSum_uHalfZero_uHalfZero_eq {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    twistedSpinSum hm uHalfZero uHalfZero p =
      ((2 * m : ℂ)⁻¹) • (spinSum hm uHalfZero uZeroHalf p * (swapIntertwiner 0 1)ᴴ) :=
  twistedSpinSum_eq_spinSum_mul_swap_of_eq hm uHalfZero swapIntertwiner_mul_uZeroHalf p

/-- Twisted spin-sum relation `Π^{0, 1/2; 0, 1/2}(p) = (2 m)⁻¹ π^{0, 1/2; 1/2, 0}(p) Ω_{1/2, 0}ᴴ`.
-/
theorem twistedSpinSum_uZeroHalf_uZeroHalf_eq {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    twistedSpinSum hm uZeroHalf uZeroHalf p =
      ((2 * m : ℂ)⁻¹) • (spinSum hm uZeroHalf uHalfZero p * (swapIntertwiner 1 0)ᴴ) :=
  twistedSpinSum_eq_spinSum_mul_swap_of_eq hm uZeroHalf swapIntertwiner_mul_uHalfZero p

private lemma evalDiffOp_C (c : ℂ) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    evalDiffOp (MvPolynomial.C c) f x = c * f x := by
  rw [evalDiffOp_def]
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (MvPolynomial.C c : MvPolynomial (Fin 4) ℂ).support = {0} := by
      ext s
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, Finset.mem_singleton]
      constructor
      · intro h; by_contra hne
        exact h (ite_eq_right_iff.mpr fun hEq ↦ absurd hEq.symm hne)
      · rintro rfl; simpa using hc
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_C, monomialDiffOp_def]
    simp

private lemma evalDiffOp_linear_sum (c : Fin 4 → ℂ) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    evalDiffOp (∑ μ : Fin 4, MvPolynomial.C (c μ) * MvPolynomial.X μ) f x =
      ∑ μ : Fin 4, c μ * covMomentumOp μ f x := by
  set P : MvPolynomial (Fin 4) ℂ := ∑ μ : Fin 4, MvPolynomial.C (c μ) * MvPolynomial.X μ
  have hcoeff (s : Fin 4 →₀ ℕ) :
      P.coeff s = ∑ μ : Fin 4, if Finsupp.single μ 1 = s then c μ else 0 := by
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    split_ifs <;> simp
  have hsub : P.support ⊆ Finset.univ.image (fun μ : Fin 4 ↦ Finsupp.single μ 1) := by
    intro s hs
    rw [MvPolynomial.mem_support_iff, hcoeff] at hs
    by_contra hnot
    apply hs
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    refine ite_eq_right_iff.mpr fun hEq ↦ absurd ?_ hnot
    exact Finset.mem_image.mpr ⟨μ, Finset.mem_univ μ, hEq⟩
  rw [evalDiffOp_def, Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Finsupp.single_left_injective one_ne_zero h)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hcμ : P.coeff (Finsupp.single μ 1) = c μ := by
      rw [hcoeff, Finset.sum_eq_single μ]
      · simp
      · intro ν _ hν
        exact ite_eq_right_iff.mpr fun hEq ↦
          absurd (Finsupp.single_left_injective one_ne_zero hEq) hν
      · intro hm; exact absurd (Finset.mem_univ μ) hm
    have hmon : monomialDiffOp (Finsupp.single μ 1) f x = covMomentumOp μ f x := by
      rw [monomialDiffOp_def]
      fin_cases μ <;> simp
    rw [hcμ, hmon]
  · intro s _ hs; simp [MvPolynomial.notMem_support_iff.mp hs]

private lemma partialDeriv_exp_neg (μ : Fin 4) (c : ℂ) (p x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ c * Complex.exp (-Complex.I * (minkowskiDot p y : ℂ))) x =
      -Complex.I * (minkowskiMetric μ μ * p μ : ℂ) *
        (c * Complex.exp (-Complex.I * (minkowskiDot p x : ℂ))) := by
  have h := covMomentumOp_exp_neg μ c p x
  rw [covMomentumOp_def] at h
  have hg : (minkowskiMetric μ μ : ℂ) * (minkowskiMetric μ μ : ℂ) = 1 := by
    fin_cases μ <;> simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def]
  have hmul := congrArg (fun z ↦ Complex.I * (minkowskiMetric μ μ : ℂ) * z) h
  have hL : Complex.I * (minkowskiMetric μ μ : ℂ) *
      (-Complex.I * (minkowskiMetric μ μ : ℂ) *
        partialDeriv μ (fun y ↦ c * Complex.exp (-Complex.I * (minkowskiDot p y : ℂ))) x) =
      partialDeriv μ (fun y ↦ c * Complex.exp (-Complex.I * (minkowskiDot p y : ℂ))) x := by
    calc Complex.I * (minkowskiMetric μ μ : ℂ) *
          (-Complex.I * (minkowskiMetric μ μ : ℂ) *
            partialDeriv μ (fun y ↦ c * Complex.exp (-Complex.I * (minkowskiDot p y : ℂ))) x)
        = (-(Complex.I * Complex.I)) *
            ((minkowskiMetric μ μ : ℂ) * (minkowskiMetric μ μ : ℂ)) *
            partialDeriv μ (fun y ↦ c * Complex.exp (-Complex.I * (minkowskiDot p y : ℂ))) x := by
          ring
      _ = partialDeriv μ (fun y ↦ c * Complex.exp (-Complex.I * (minkowskiDot p y : ℂ))) x := by
          rw [Complex.I_mul_I, hg]; ring
  rw [hL] at hmul
  rw [hmul]; ring

private lemma partialDeriv_add_of_hasDerivAt {μ : Fin 4} {f g : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    {df dg : ℂ}
    (hf : HasDerivAt (fun t ↦ f (Function.update x μ t)) df (x μ))
    (hg : HasDerivAt (fun t ↦ g (Function.update x μ t)) dg (x μ)) :
    partialDeriv μ (fun y ↦ f y + g y) x = partialDeriv μ f x + partialDeriv μ g x := by
  rw [partialDeriv_def, partialDeriv_def, partialDeriv_def, hf.deriv, hg.deriv,
    (hf.fun_add hg).deriv]

private lemma hasDerivAt_exp_update (c α : ℂ) (p x : Fin 4 → ℝ) (μ : Fin 4) :
    HasDerivAt
      (fun t : ℝ ↦ c * Complex.exp (α * (minkowskiDot p (Function.update x μ t) : ℂ)))
      (α * (minkowskiMetric μ μ * p μ : ℂ) *
        (c * Complex.exp (α * (minkowskiDot p x : ℂ)))) (x μ) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ minkowskiDot p (Function.update x μ t))
      (minkowskiMetric μ μ * p μ) (x μ) := by
    have hfn : (fun t : ℝ ↦ minkowskiDot p (Function.update x μ t)) =
        fun t : ℝ ↦ ∑ ν : Fin 4, lowerIndex p ν * Function.update x μ t ν := by
      funext t; exact minkowskiDot_eq_sum_lower p (Function.update x μ t)
    have hdiag : minkowskiMetric μ μ * p μ = lowerIndex p μ := by
      fin_cases μ <;> simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def, lowerIndex_apply]
    rw [hfn, hdiag]
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ ν : Fin 4, lowerIndex p ν * Function.update x μ t ν)
        (∑ ν : Fin 4, if ν = μ then lowerIndex p ν else 0) (x μ) := by
      refine HasDerivAt.fun_sum fun ν _ ↦ ?_
      by_cases hν : ν = μ
      · subst hν; simpa using (hasDerivAt_id (x ν)).const_mul (lowerIndex p ν)
      · have hconst : (fun t : ℝ ↦ lowerIndex p ν * Function.update x μ t ν) =
            fun _ ↦ lowerIndex p ν * x ν := by funext t; simp [Function.update_of_ne hν]
        rw [hconst, ite_eq_right_iff.mpr (fun h ↦ absurd h hν)]
        exact hasDerivAt_const (x μ) (lowerIndex p ν * x ν)
    simpa [Finset.sum_ite_eq'] using hsum
  have hd := ((hlin.ofReal_comp.const_mul α).cexp).const_mul c
  simp only [Function.update_eq_self] at hd
  convert hd using 1
  push_cast; ring

/-- First trivial equation (`L1041–L1042`): applying `(2m)⁻¹ π^{1/2, 0; 0, 1/2}(-i∂) Ω_{0, 1/2}ᴴ`
to `φ = ψ^{1/2, 0}` returns `φ`. -/
theorem weyl_trivial_eq_left {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ)
    (ampPos ampNeg : Fin 2 → ℂ) (x : Fin 4 → ℝ) :
    evalMatrixDiffOp
        (Matrix.of fun a b ↦
          MvPolynomial.C ((2 * m : ℂ)⁻¹) *
            ∑ c : Fin 1 × Fin 2,
              weylPolyLR m a c * MvPolynomial.C ((swapIntertwiner 0 1)ᴴ c b))
        (freeFieldMode hm uHalfZero p ampPos ampNeg) x =
      freeFieldMode hm uHalfZero p ampPos ampNeg x := by
  have h2m : (2 * m : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * m := by positivity
    exact_mod_cast this.ne'
  ext ⟨i, k⟩
  obtain rfl : k = 0 := Subsingleton.elim k 0
  rw [evalMatrixDiffOp_def]
  simp only [Matrix.of_apply]
  have hentry (b : Fin 2 × Fin 1) :
      MvPolynomial.C ((2 * m : ℂ)⁻¹) *
          ∑ c : Fin 1 × Fin 2,
            weylPolyLR m (i, 0) c * MvPolynomial.C ((swapIntertwiner 0 1)ᴴ c b) =
        MvPolynomial.C (if (i, 0) = b then 1 else 0) := by
    rcases b with ⟨j, l⟩
    obtain rfl : l = 0 := Subsingleton.elim l 0
    rw [weylPolyLR_def, Fintype.sum_prod_type, Fin.sum_univ_one]
    simp only [Matrix.of_apply]
    have hsum : ∑ c : Fin 2,
        (MvPolynomial.C ((2 * m : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i c) :
            MvPolynomial (Fin 4) ℂ) *
          MvPolynomial.C ((swapIntertwiner 0 1)ᴴ (0, c) (j, 0)) =
        MvPolynomial.C ((2 * m : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum, ← map_mul]
    congr 1
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, mul_one, inv_mul_cancel₀ h2m]; simp
    · simp [hij]
  have hfinal : ∑ b : Fin 2 × Fin 1,
      evalDiffOp (MvPolynomial.C ((2 * m : ℂ)⁻¹) *
          ∑ c : Fin 1 × Fin 2,
            weylPolyLR m (i, 0) c * MvPolynomial.C ((swapIntertwiner 0 1)ᴴ c b))
        (fun y ↦ freeFieldMode hm uHalfZero p ampPos ampNeg y b) x =
      freeFieldMode hm uHalfZero p ampPos ampNeg x (i, 0) := by
    simp only [hentry, evalDiffOp_C]
    simp only [Fintype.sum_prod_type]
    have hsum1 (g : Fin 1 → ℂ) : ∑ l : Fin 1, g l = g 0 := Fin.sum_univ_one g
    simp only [hsum1]
    simp
  exact hfinal

/-- Second trivial equation (`L1043–L1044`): applying `(2m)⁻¹ π^{0, 1/2; 1/2, 0}(-i∂) Ω_{1/2, 0}ᴴ`
to `χ = ψ^{0, 1/2}` returns `χ`. -/
theorem weyl_trivial_eq_right {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ)
    (ampPos ampNeg : Fin 2 → ℂ) (x : Fin 4 → ℝ) :
    evalMatrixDiffOp
        (Matrix.of fun a b ↦
          MvPolynomial.C ((2 * m : ℂ)⁻¹) *
            ∑ c : Fin 2 × Fin 1,
              weylPolyRL m a c * MvPolynomial.C ((swapIntertwiner 1 0)ᴴ c b))
        (freeFieldMode hm uZeroHalf p ampPos ampNeg) x =
      freeFieldMode hm uZeroHalf p ampPos ampNeg x := by
  have h2m : (2 * m : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * m := by positivity
    exact_mod_cast this.ne'
  ext ⟨k, i⟩
  obtain rfl : k = 0 := Subsingleton.elim k 0
  rw [evalMatrixDiffOp_def]
  simp only [Matrix.of_apply]
  have hentry (b : Fin 1 × Fin 2) :
      MvPolynomial.C ((2 * m : ℂ)⁻¹) *
          ∑ c : Fin 2 × Fin 1,
            weylPolyRL m (0, i) c * MvPolynomial.C ((swapIntertwiner 1 0)ᴴ c b) =
        MvPolynomial.C (if (0, i) = b then 1 else 0) := by
    rcases b with ⟨l, j⟩
    obtain rfl : l = 0 := Subsingleton.elim l 0
    rw [weylPolyRL_def, Fintype.sum_prod_type]
    have hsum1 (g : Fin 1 → MvPolynomial (Fin 4) ℂ) : ∑ a : Fin 1, g a = g 0 := Fin.sum_univ_one g
    simp only [hsum1, Matrix.of_apply]
    have hsum : ∑ c : Fin 2,
        (MvPolynomial.C ((2 * m : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i c) :
            MvPolynomial (Fin 4) ℂ) *
          MvPolynomial.C ((swapIntertwiner 1 0)ᴴ (c, 0) (0, j)) =
        MvPolynomial.C ((2 * m : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum, ← map_mul]
    congr 1
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, mul_one, inv_mul_cancel₀ h2m]; simp
    · simp [hij]
  have hfinal : ∑ b : Fin 1 × Fin 2,
      evalDiffOp (MvPolynomial.C ((2 * m : ℂ)⁻¹) *
          ∑ c : Fin 2 × Fin 1,
            weylPolyRL m (0, i) c * MvPolynomial.C ((swapIntertwiner 1 0)ᴴ c b))
        (fun y ↦ freeFieldMode hm uZeroHalf p ampPos ampNeg y b) x =
      freeFieldMode hm uZeroHalf p ampPos ampNeg x (0, i) := by
    simp only [hentry, evalDiffOp_C]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one]
    simp
  exact hfinal

private lemma partialDeriv_freeFieldMode {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) (ampPos ampNeg : Fin (dj + 1) → ℂ)
    (x : Fin 4 → ℝ) (a : Fin (dA + 1) × Fin (dB + 1)) (μ : Fin 4) :
    partialDeriv μ (fun y ↦ freeFieldMode hm u p ampPos ampNeg y a) x =
      Complex.I * (lowerIndex (massShellVec m p) μ : ℂ) * posFreqMode hm u p ampPos x a -
      Complex.I * (lowerIndex (massShellVec m p) μ : ℂ) * negFreqMode hm u p ampNeg x a := by
  have hfn : (fun y ↦ freeFieldMode hm u p ampPos ampNeg y a) =
      fun y ↦ ((boostedU hm u p *ᵥ ampPos) a *
          Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) y : ℂ))) +
        (((-1 : ℂ) ^ dB * (boostedV hm (conjRestIntertwinerOf u) p *ᵥ ampNeg) a) *
          Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) y : ℂ))) := by
    funext y; rw [freeFieldMode_def, posFreqMode_def, negFreqMode_def]; ring
  rw [hfn, partialDeriv_add_of_hasDerivAt (hasDerivAt_exp_update _ _ _ _ _)
    (hasDerivAt_exp_update _ _ _ _ _), partialDeriv_exp_pos, partialDeriv_exp_neg,
    posFreqMode_def, negFreqMode_def]
  have hdiag : (minkowskiMetric μ μ * massShellVec m p μ : ℂ) =
      (lowerIndex (massShellVec m p) μ : ℂ) := by
    simpa [Complex.ofReal_mul] using minkowskiMetric_diag_mul_eq (massShellVec m p) μ
  rw [hdiag]; ring

/-- First massive Weyl equation (`L1049`): `m φ = i σ^μ ∂_μ χ`. -/
theorem massive_weyl_eq_left {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ)
    (ampPos ampNeg : Fin 2 → ℂ) (x : Fin 4 → ℝ) (i : Fin 2) :
    (m : ℂ) * freeFieldMode hm uHalfZero p ampPos ampNeg x (i, 0) =
      Complex.I * ∑ μ : Fin 4, ∑ j : Fin 2, sigma4 μ i j *
        partialDeriv μ (fun y ↦ freeFieldMode hm uZeroHalf p ampPos ampNeg y (0, j)) x := by
  have hmulU : twistedSpinSum hm uHalfZero uZeroHalf p *ᵥ (boostedU hm uZeroHalf p *ᵥ ampPos) =
      boostedU hm uHalfZero p *ᵥ ampPos := by
    rw [Matrix.mulVec_mulVec,
      twistedSpinSum_mul_boostedU hm uHalfZero isIsometricRestIntertwiner_uZeroHalf.2 p]
  have hmulV : twistedSpinSum hm uHalfZero uZeroHalf p *ᵥ
        (boostedV hm (conjRestIntertwinerOf uZeroHalf) p *ᵥ ampNeg) =
      boostedV hm (conjRestIntertwinerOf uHalfZero) p *ᵥ ampNeg := by
    rw [Matrix.mulVec_mulVec,
      twistedSpinSum_mul_boostedV hm uHalfZero isIsometricRestIntertwiner_uZeroHalf.2 p]
  have htw (j : Fin 2) :
      twistedSpinSum hm uHalfZero uZeroHalf p (i, 0) (0, j) =
        ((m : ℂ)⁻¹) * (-∑ μ : Fin 4, (lowerIndex (massShellVec m p) μ : ℂ) * sigma4 μ i j) := by
    rw [twistedSpinSum_uHalfZero_uZeroHalf_eq hm p, Matrix.smul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type]
    have hsum1 (g : Fin (0 + 1) → ℂ) : ∑ b : Fin (0 + 1), g b = g 0 := Fin.sum_univ_one g
    simp only [hsum1]
    have hsum : ∑ a : Fin 2,
        spinSum hm uHalfZero uHalfZero p (i, 0) (a, 0) * (swapIntertwiner 1 0)ᴴ (a, 0) (0, j) =
        spinSum hm uHalfZero uHalfZero p (i, 0) (j, 0) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [smul_eq_mul, hsum, spinSum_uHalfZero_uHalfZero hm p]
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    field_simp [hmC]
  have hU : (m : ℂ) * (boostedU hm uHalfZero p *ᵥ ampPos) (i, 0) =
      ∑ j : Fin 2, (-∑ μ : Fin 4, (lowerIndex (massShellVec m p) μ : ℂ) * sigma4 μ i j) *
        (boostedU hm uZeroHalf p *ᵥ ampPos) (0, j) := by
    have h1 := congrFun hmulU (i, 0)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one] at h1
    have h2 := congrArg ((m : ℂ) * ·) h1.symm
    rw [Finset.mul_sum] at h2
    refine h2.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [htw j]
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    field_simp [hmC]
  have hV : (m : ℂ) * (boostedV hm (conjRestIntertwinerOf uHalfZero) p *ᵥ ampNeg) (i, 0) =
      ∑ j : Fin 2, (-∑ μ : Fin 4, (lowerIndex (massShellVec m p) μ : ℂ) * sigma4 μ i j) *
        (boostedV hm (conjRestIntertwinerOf uZeroHalf) p *ᵥ ampNeg) (0, j) := by
    have h1 := congrFun hmulV (i, 0)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one] at h1
    have h2 := congrArg ((m : ℂ) * ·) h1.symm
    rw [Finset.mul_sum] at h2
    refine h2.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [htw j]
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    field_simp [hmC]
  simp_rw [partialDeriv_freeFieldMode hm uZeroHalf p ampPos ampNeg x _ _]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hR : ∑ j : Fin 2, Complex.I * ∑ μ : Fin 4, sigma4 μ i j *
        (Complex.I * (lowerIndex (massShellVec m p) μ : ℂ) *
            posFreqMode hm uZeroHalf p ampPos x (0, j) -
          Complex.I * (lowerIndex (massShellVec m p) μ : ℂ) *
            negFreqMode hm uZeroHalf p ampNeg x (0, j)) =
      (∑ j : Fin 2, (-∑ μ : Fin 4, (lowerIndex (massShellVec m p) μ : ℂ) * sigma4 μ i j) *
          (boostedU hm uZeroHalf p *ᵥ ampPos) (0, j)) *
        Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) +
      (∑ j : Fin 2, (-∑ μ : Fin 4, (lowerIndex (massShellVec m p) μ : ℂ) * sigma4 μ i j) *
          (boostedV hm (conjRestIntertwinerOf uZeroHalf) p *ᵥ ampNeg) (0, j)) *
        Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [posFreqMode_def, negFreqMode_def, Finset.mul_sum]
    simp only [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination
      (lowerIndex (massShellVec m p) μ : ℂ) * sigma4 μ i j *
        (boostedU hm uZeroHalf p *ᵥ ampPos) (0, j) *
        Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) * hI2 +
      (lowerIndex (massShellVec m p) μ : ℂ) * sigma4 μ i j *
        (boostedV hm (conjRestIntertwinerOf uZeroHalf) p *ᵥ ampNeg) (0, j) *
        Complex.exp (-(Complex.I * (minkowskiDot (massShellVec m p) x : ℂ))) * hI2
  rw [hR, ← hU, ← hV, freeFieldMode_def, posFreqMode_def, negFreqMode_def]
  ring

/-- Second massive Weyl equation (`L1050`): `m χ = i σ̄^μ ∂_μ φ`. -/
theorem massive_weyl_eq_right {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ)
    (ampPos ampNeg : Fin 2 → ℂ) (x : Fin 4 → ℝ) (i : Fin 2) :
    (m : ℂ) * freeFieldMode hm uZeroHalf p ampPos ampNeg x (0, i) =
      Complex.I * ∑ μ : Fin 4, ∑ j : Fin 2, sigmaBar4 μ i j *
        partialDeriv μ (fun y ↦ freeFieldMode hm uHalfZero p ampPos ampNeg y (j, 0)) x := by
  have hmulU : twistedSpinSum hm uZeroHalf uHalfZero p *ᵥ (boostedU hm uHalfZero p *ᵥ ampPos) =
      boostedU hm uZeroHalf p *ᵥ ampPos := by
    rw [Matrix.mulVec_mulVec,
      twistedSpinSum_mul_boostedU hm uZeroHalf isIsometricRestIntertwiner_uHalfZero.2 p]
  have hmulV : twistedSpinSum hm uZeroHalf uHalfZero p *ᵥ
        (boostedV hm (conjRestIntertwinerOf uHalfZero) p *ᵥ ampNeg) =
      boostedV hm (conjRestIntertwinerOf uZeroHalf) p *ᵥ ampNeg := by
    rw [Matrix.mulVec_mulVec,
      twistedSpinSum_mul_boostedV hm uZeroHalf isIsometricRestIntertwiner_uHalfZero.2 p]
  have htw (j : Fin 2) :
      twistedSpinSum hm uZeroHalf uHalfZero p (0, i) (j, 0) =
        ((m : ℂ)⁻¹) * (-∑ μ : Fin 4, (lowerIndex (massShellVec m p) μ : ℂ) * sigmaBar4 μ i j) := by
    rw [twistedSpinSum_uZeroHalf_uHalfZero_eq hm p, Matrix.smul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_one]
    have hsum : ∑ a : Fin 2,
        spinSum hm uZeroHalf uZeroHalf p (0, i) (0, a) * (swapIntertwiner 0 1)ᴴ (0, a) (j, 0) =
        spinSum hm uZeroHalf uZeroHalf p (0, i) (0, j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [smul_eq_mul, hsum, spinSum_uZeroHalf_uZeroHalf hm p]
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    field_simp [hmC]
  have hU : (m : ℂ) * (boostedU hm uZeroHalf p *ᵥ ampPos) (0, i) =
      ∑ j : Fin 2, (-∑ μ : Fin 4, (lowerIndex (massShellVec m p) μ : ℂ) * sigmaBar4 μ i j) *
        (boostedU hm uHalfZero p *ᵥ ampPos) (j, 0) := by
    have h1 := congrFun hmulU (0, i)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h1
    have hsum1 (g : Fin (0 + 1) → ℂ) : ∑ b : Fin (0 + 1), g b = g 0 := Fin.sum_univ_one g
    simp only [hsum1] at h1
    have h2 := congrArg ((m : ℂ) * ·) h1.symm
    rw [Finset.mul_sum] at h2
    refine h2.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [htw j]
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    field_simp [hmC]
  have hV : (m : ℂ) * (boostedV hm (conjRestIntertwinerOf uZeroHalf) p *ᵥ ampNeg) (0, i) =
      ∑ j : Fin 2, (-∑ μ : Fin 4, (lowerIndex (massShellVec m p) μ : ℂ) * sigmaBar4 μ i j) *
        (boostedV hm (conjRestIntertwinerOf uHalfZero) p *ᵥ ampNeg) (j, 0) := by
    have h1 := congrFun hmulV (0, i)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h1
    have hsum1 (g : Fin (0 + 1) → ℂ) : ∑ b : Fin (0 + 1), g b = g 0 := Fin.sum_univ_one g
    simp only [hsum1] at h1
    have h2 := congrArg ((m : ℂ) * ·) h1.symm
    rw [Finset.mul_sum] at h2
    refine h2.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [htw j]
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    field_simp [hmC]
  simp_rw [partialDeriv_freeFieldMode hm uHalfZero p ampPos ampNeg x _ _]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hR : ∑ j : Fin 2, Complex.I * ∑ μ : Fin 4, sigmaBar4 μ i j *
        (Complex.I * (lowerIndex (massShellVec m p) μ : ℂ) *
            posFreqMode hm uHalfZero p ampPos x (j, 0) -
          Complex.I * (lowerIndex (massShellVec m p) μ : ℂ) *
            negFreqMode hm uHalfZero p ampNeg x (j, 0)) =
      (∑ j : Fin 2, (-∑ μ : Fin 4, (lowerIndex (massShellVec m p) μ : ℂ) * sigmaBar4 μ i j) *
          (boostedU hm uHalfZero p *ᵥ ampPos) (j, 0)) *
        Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) -
      (∑ j : Fin 2, (-∑ μ : Fin 4, (lowerIndex (massShellVec m p) μ : ℂ) * sigmaBar4 μ i j) *
          (boostedV hm (conjRestIntertwinerOf uHalfZero) p *ᵥ ampNeg) (j, 0)) *
        Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) := by
    simp only [sub_eq_add_neg, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [posFreqMode_def, negFreqMode_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination
      (lowerIndex (massShellVec m p) μ : ℂ) * sigmaBar4 μ i j *
        (boostedU hm uHalfZero p *ᵥ ampPos) (j, 0) *
        Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) * hI2 -
      (lowerIndex (massShellVec m p) μ : ℂ) * sigmaBar4 μ i j *
        (boostedV hm (conjRestIntertwinerOf uHalfZero) p *ᵥ ampNeg) (j, 0) *
        Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) * hI2
  rw [hR, ← hU, ← hV, freeFieldMode_def, posFreqMode_def, negFreqMode_def]
  ring

/-- Weyl-basis Dirac gamma matrices `γ^μ = [[0, σ^μ], [σ̄^μ, 0]]` on `Fin 4`. -/
def diracGammaWeyl (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun α β ↦
    if hα : α.val < 2 then
      if hβ : 2 ≤ β.val then sigma4 μ ⟨α.val, hα⟩ ⟨β.val - 2, by omega⟩ else 0
    else
      if hβ : β.val < 2 then sigmaBar4 μ ⟨α.val - 2, by omega⟩ ⟨β.val, hβ⟩ else 0

/-- Definitional unfolding of `diracGammaWeyl`. -/
theorem diracGammaWeyl_def (μ : Fin 4) :
    diracGammaWeyl μ = Matrix.of fun α β ↦
      if hα : α.val < 2 then
        if hβ : 2 ≤ β.val then sigma4 μ ⟨α.val, hα⟩ ⟨β.val - 2, by omega⟩ else 0
      else
        if hβ : β.val < 2 then sigmaBar4 μ ⟨α.val - 2, by omega⟩ ⟨β.val, hβ⟩ else 0 := by rfl

private lemma sigma4_mul_sigmaBar4_add (μ ν : Fin 4) (i j : Fin 2) :
    (sigma4 μ * sigmaBar4 ν + sigma4 ν * sigmaBar4 μ) i j =
      ((-2 * minkowskiMetric μ ν : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j := by
  fin_cases μ <;> fin_cases ν <;> fin_cases i <;> fin_cases j <;>
    simp [pauli_apply, minkowskiMetric_apply, TauCeti.minkowskiDual_def] <;> ring

private lemma sigmaBar4_mul_sigma4_add (μ ν : Fin 4) (i j : Fin 2) :
    (sigmaBar4 μ * sigma4 ν + sigmaBar4 ν * sigma4 μ) i j =
      ((-2 * minkowskiMetric μ ν : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j := by
  fin_cases μ <;> fin_cases ν <;> fin_cases i <;> fin_cases j <;>
    simp [pauli_apply, minkowskiMetric_apply, TauCeti.minkowskiDual_def] <;> ring

/-- Clifford anticommutation relation `{γ^μ, γ^ν} = -2 g^{μν} I₄` in signature `(-, +, +, +)`. -/
theorem diracGammaWeyl_anticomm (μ ν : Fin 4) :
    diracGammaWeyl μ * diracGammaWeyl ν + diracGammaWeyl ν * diracGammaWeyl μ =
      (-2 * minkowskiMetric μ ν : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext α β
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, diracGammaWeyl_def,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hα : α.val < 2 <;> by_cases hβ : β.val < 2
  · have h := sigma4_mul_sigmaBar4_add μ ν ⟨α.val, hα⟩ ⟨β.val, hβ⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Fin.mk.injEq] at h
    have hnot : ¬ 2 ≤ β.val := by omega
    have hEq : (α = β) ↔ (α.val = β.val) := Fin.ext_iff
    simp [hα, hβ, hnot, hEq]
    simpa [Fin.zero_eta, Fin.mk_one] using h
  · have hge : 2 ≤ β.val := by omega
    have hne : α ≠ β := fun h ↦ hβ (h ▸ hα)
    simp [hα, hβ, hge, hne]
  · have hnot : ¬ 2 ≤ β.val := by omega
    have hne : α ≠ β := fun h ↦ hα (h.symm ▸ hβ)
    simp [hα, hβ, hnot, hne]
  · have h := sigmaBar4_mul_sigma4_add μ ν ⟨α.val - 2, by omega⟩ ⟨β.val - 2, by omega⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Fin.mk.injEq] at h
    have hge : 2 ≤ β.val := by omega
    have hEq : (α = β) ↔ (α.val - 2 = β.val - 2) := by
      rw [Fin.ext_iff]; omega
    simp [hα, hβ, hge, hEq]
    simpa [Fin.zero_eta, Fin.mk_one] using h

/-- Combined 4-component Dirac free-field mode `ψ = (φ, χ)` in the Weyl basis. -/
def diracFreeMode {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ)
    (ampPos ampNeg : Fin 2 → ℂ) (x : Fin 4 → ℝ) (α : Fin 4) : ℂ :=
  if hα : α.val < 2 then
    freeFieldMode hm uHalfZero p ampPos ampNeg x (⟨α.val, hα⟩, 0)
  else
    freeFieldMode hm uZeroHalf p ampPos ampNeg x (0, ⟨α.val - 2, by omega⟩)

/-- Definitional unfolding of `diracFreeMode`. -/
theorem diracFreeMode_def {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ)
    (ampPos ampNeg : Fin 2 → ℂ) (x : Fin 4 → ℝ) (α : Fin 4) :
    diracFreeMode hm p ampPos ampNeg x α =
      if hα : α.val < 2 then
        freeFieldMode hm uHalfZero p ampPos ampNeg x (⟨α.val, hα⟩, 0)
      else
        freeFieldMode hm uZeroHalf p ampPos ampNeg x (0, ⟨α.val - 2, by omega⟩) := by rfl

/-- The 4-component massive Dirac equation `(i γ^μ ∂_μ - m) ψ = 0` (`L985`, `L1241`). -/
theorem massive_dirac_eq {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ)
    (ampPos ampNeg : Fin 2 → ℂ) (x : Fin 4 → ℝ) (α : Fin 4) :
    Complex.I * ∑ μ : Fin 4, ∑ β : Fin 4, diracGammaWeyl μ α β *
        partialDeriv μ (fun y ↦ diracFreeMode hm p ampPos ampNeg y β) x -
      (m : ℂ) * diracFreeMode hm p ampPos ampNeg x α = 0 := by
  fin_cases α
  · have h := massive_weyl_eq_left hm p ampPos ampNeg x 0
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, diracGammaWeyl_def, diracFreeMode_def,
      Matrix.of_apply] at h ⊢
    simpa [sub_eq_zero] using h.symm
  · have h := massive_weyl_eq_left hm p ampPos ampNeg x 1
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, diracGammaWeyl_def, diracFreeMode_def,
      Matrix.of_apply] at h ⊢
    simpa [sub_eq_zero] using h.symm
  · have h := massive_weyl_eq_right hm p ampPos ampNeg x 0
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, diracGammaWeyl_def, diracFreeMode_def,
      Matrix.of_apply] at h ⊢
    simpa [sub_eq_zero] using h.symm
  · have h := massive_weyl_eq_right hm p ampPos ampNeg x 1
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, diracGammaWeyl_def, diracFreeMode_def,
      Matrix.of_apply] at h ⊢
    simpa [sub_eq_zero] using h.symm


end Papers.arxiv_2304_11394
