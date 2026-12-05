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

public import PaperLib.RepresentationTheory.SU2.ClebschGordan
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RepresentationTheory.Invariants
public import Papers.arxiv_2304_11394.SL2CRep
public import Papers.arxiv_2304_11394.Spacetime

import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpecialLinear
import TauCeti.LinearAlgebra.SymmetricPower.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.RepresentationTheory.ClassicalGroups.Determinant
import TauCeti.RepresentationTheory.ClassicalGroups.Rational
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.SU2.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Generalized Gamma Tensors and Low-Spin Pauli Examples

This module formalizes the definition and core properties of generalized gamma matrices
`${}^{ABCD}_K T^{\mu_1 \cdots \mu_{2K}}`, the fundamental symmetric traceless tensor
`symSigma4Matrix`, and the spin-`1/2` Pauli examples of Section 2 of Zixuan Feng,
*Spin Statistics and Field Equations for any Spin* (`arXiv:2304.11394v1`). General existence and
the `SU(2)`-invariant subspace basis theorem are formalized in `GammaBasis.lean`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsSymmetricTensor`, `IsMinkowskiTraceless`, `IsSpinSumCovariantTensor`,
  `IsGeneralizedGammaMatrix`: the symmetry, Minkowski tracelessness, and `SL(2, ℂ)`-covariance
  conditions of Section 2.1.
* `evalCovariantTensor`, `evalCovariantPoly`: contraction of a spin-sum covariant tensor with
  lowered four-momenta `p_μ`, establishing `SL(2, ℂ)`-covariance, parity `(-1)^r`, and rest-frame
  normalization.
* `symSigma4Matrix`: the fundamental `(r/2, r/2)` symmetric traceless rank-`r` tensor of
  `(r + 1) × (r + 1)` matrices built by symmetrizing `r`-fold products of `sigma4`, with rest-frame
  value `1`.
* `sigma4Gamma`, `isGeneralizedGammaMatrix_sigma4`, `sigmaBar4Gamma`,
  `isGeneralizedGammaMatrix_sigmaBar4`, `lorentzGenHalfZero`,
  `lorentzGenHalfZero_sesquilinear_sigma4`: the spin-`1/2` Pauli examples and sesquilinear
  infinitesimal covariance law of Section 2.2.

## Source correspondence

* `main.tex` (`arXiv:2304.11394v1`):
  * Section 2.1 (`L309–L356`): existence of symmetric traceless covariant tensors
    `${}^{ABCD}_K T^{\mu_1 \cdots \mu_{2K}}` for admissible `(A, B, C, D, K)`.
  * Section 2.2 (`L373–L421`): Pauli four-matrices `σ^μ` and `σ̄^μ` as spin-`1/2` examples and
    infinitesimal covariance under `(1/2, 0)` generators `J^{μν}`.
  * Section 3 (`L557–L585`): basis of the `SU(2)`-invariant subspace formed by rest-frame values
    `T^{0 \cdots 0}` and polynomial momentum contraction.

## Formalization Notes

* Section 2.2 (`L405`): the stated commutator law `i [J^{μν}, σ^ρ] = -g^{ρμ} σ^ν + g^{ρν} σ^μ`
  fails for boost generators; the true infinitesimal law proved here is the sesquilinear identity
  `i (J^{μν} σ^ρ - σ^ρ (J^{μν})ᴴ) = -g^{ρμ} σ^ν + g^{ρν} σ^μ`
  (`lorentzGenHalfZero_sesquilinear_sigma4`).
-/

public section

noncomputable section

open Matrix Complex TauCeti
open scoped Matrix ComplexConjugate Kronecker TensorProduct DirectSum

namespace Papers.arxiv_2304_11394

/-! ### 1. Symmetric Traceless Covariant Tensors and Momentum Contraction -/

/-- A rank-`r` Minkowski tensor `T : (Fin r → Fin 4) → α` is symmetric under coordinate
permutations. -/
@[expose] def IsSymmetricTensor {r : ℕ} {α : Type*} (T : (Fin r → Fin 4) → α) : Prop :=
  ∀ (σ : Equiv.Perm (Fin r)) (μ : Fin r → Fin 4), T (μ ∘ σ) = T μ

theorem isSymmetricTensor_def {r : ℕ} {α : Type*} (T : (Fin r → Fin 4) → α) :
    IsSymmetricTensor T = ∀ (σ : Equiv.Perm (Fin r)) (μ : Fin r → Fin 4), T (μ ∘ σ) = T μ :=
  rfl

@[simp] theorem isSymmetricTensor_iff {r : ℕ} {α : Type*} {T : (Fin r → Fin 4) → α} :
    IsSymmetricTensor T ↔ ∀ (σ : Equiv.Perm (Fin r)) (μ : Fin r → Fin 4), T (μ ∘ σ) = T μ :=
  Iff.rfl

/-- A rank-`r` Minkowski tensor is Minkowski-traceless if contracting indices `0, 1` with
`minkowskiMetric` vanishes whenever `2 ≤ r`. -/
@[expose] def IsMinkowskiTraceless {r : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (T : (Fin r → Fin 4) → M) : Prop :=
  ∀ (h : 2 ≤ r) (μ : Fin r → Fin 4),
    ∑ α : Fin 4, ∑ β : Fin 4, (minkowskiMetric α β : ℂ) •
      T (Function.update (Function.update μ ⟨0, by omega⟩ α) ⟨1, by omega⟩ β) = 0

theorem isMinkowskiTraceless_def {r : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (T : (Fin r → Fin 4) → M) :
    IsMinkowskiTraceless T = ∀ (h : 2 ≤ r) (μ : Fin r → Fin 4),
      ∑ α : Fin 4, ∑ β : Fin 4, (minkowskiMetric α β : ℂ) •
        T (Function.update (Function.update μ ⟨0, by omega⟩ α) ⟨1, by omega⟩ β) = 0 := rfl

@[simp] theorem isMinkowskiTraceless_iff {r : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {T : (Fin r → Fin 4) → M} :
    IsMinkowskiTraceless T ↔ ∀ (h : 2 ≤ r) (μ : Fin r → Fin 4),
      ∑ α : Fin 4, ∑ β : Fin 4, (minkowskiMetric α β : ℂ) •
        T (Function.update (Function.update μ ⟨0, by omega⟩ α) ⟨1, by omega⟩ β) = 0 := Iff.rfl

/-- The spin-sum `SL(2, ℂ)`-covariance law for a rank-`r` matrix-valued tensor:
`D^{AB}(Λ) T^{μ₁…μ_r} D^{CD}(Λ)ᴴ = ∑ ν, (∏ k, (Λ⁻¹)^{μ_k}_{ν_k}) T^{ν₁…ν_r}`. -/
@[expose] def IsSpinSumCovariantTensor (dA dB dC dD r : ℕ)
    (T : (Fin r → Fin 4) →
      Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ) : Prop :=
  ∀ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (μ : Fin r → Fin 4),
    repABMatrix dA dB Λ * T μ * (repABMatrix dC dD Λ)ᴴ =
      ∑ ν : Fin r → Fin 4, (∏ k : Fin r, (lorentzMatrix Λ⁻¹ (μ k) (ν k) : ℂ)) • T ν

theorem isSpinSumCovariantTensor_def (dA dB dC dD r : ℕ)
    (T : (Fin r → Fin 4) →
      Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ) :
    IsSpinSumCovariantTensor dA dB dC dD r T =
      ∀ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (μ : Fin r → Fin 4),
        repABMatrix dA dB Λ * T μ * (repABMatrix dC dD Λ)ᴴ =
          ∑ ν : Fin r → Fin 4, (∏ k : Fin r, (lorentzMatrix Λ⁻¹ (μ k) (ν k) : ℂ)) • T ν := rfl

@[simp] theorem isSpinSumCovariantTensor_iff {dA dB dC dD r : ℕ}
    {T : (Fin r → Fin 4) →
      Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ} :
    IsSpinSumCovariantTensor dA dB dC dD r T ↔
      ∀ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (μ : Fin r → Fin 4),
        repABMatrix dA dB Λ * T μ * (repABMatrix dC dD Λ)ᴴ =
          ∑ ν : Fin r → Fin 4, (∏ k : Fin r, (lorentzMatrix Λ⁻¹ (μ k) (ν k) : ℂ)) • T ν :=
  Iff.rfl

/-- Predicate bundling symmetry, Minkowski tracelessness, and spin-sum `SL(2, ℂ)`-covariance. -/
@[expose] def IsGeneralizedGammaMatrix (dA dB dC dD r : ℕ)
    (T : (Fin r → Fin 4) →
      Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ) : Prop :=
  IsSymmetricTensor T ∧ IsMinkowskiTraceless T ∧ IsSpinSumCovariantTensor dA dB dC dD r T

theorem isGeneralizedGammaMatrix_def (dA dB dC dD r : ℕ)
    (T : (Fin r → Fin 4) →
      Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ) :
    IsGeneralizedGammaMatrix dA dB dC dD r T =
      (IsSymmetricTensor T ∧ IsMinkowskiTraceless T ∧
        IsSpinSumCovariantTensor dA dB dC dD r T) := rfl

@[simp] theorem isGeneralizedGammaMatrix_iff {dA dB dC dD r : ℕ}
    {T : (Fin r → Fin 4) →
      Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ} :
    IsGeneralizedGammaMatrix dA dB dC dD r T ↔
      IsSymmetricTensor T ∧ IsMinkowskiTraceless T ∧
        IsSpinSumCovariantTensor dA dB dC dD r T := Iff.rfl

/-- Contraction of a rank-`r` tensor `T` with `r` copies of the lowered four-momentum `p_μ`. -/
def evalCovariantTensor {r : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (T : (Fin r → Fin 4) → M) (p : Fin 4 → ℝ) : M :=
  ∑ μ : Fin r → Fin 4, (∏ k : Fin r, (lowerIndex p (μ k) : ℂ)) • T μ

@[simp] theorem evalCovariantTensor_apply {r : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (T : (Fin r → Fin 4) → M) (p : Fin 4 → ℝ) :
    evalCovariantTensor T p =
      ∑ μ : Fin r → Fin 4, (∏ k : Fin r, (lowerIndex p (μ k) : ℂ)) • T μ := by rfl

/-- Mass-normalized covariant momentum polynomial `∑ μ, (∏ k, (-m)⁻¹ p_{μ_k}) T^μ`. -/
def evalCovariantPoly {r : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (T : (Fin r → Fin 4) → M) (m : ℝ) (p : Fin 4 → ℝ) : M :=
  ∑ μ : Fin r → Fin 4, (∏ k : Fin r, (((-m)⁻¹ : ℝ) * lowerIndex p (μ k) : ℂ)) • T μ

@[simp] theorem evalCovariantPoly_apply {r : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (T : (Fin r → Fin 4) → M) (m : ℝ) (p : Fin 4 → ℝ) :
    evalCovariantPoly T m p =
      ∑ μ : Fin r → Fin 4,
        (∏ k : Fin r, (((-m)⁻¹ : ℝ) * lowerIndex p (μ k) : ℂ)) • T μ := by rfl

private lemma lowerIndex_eq_mulVec (p : Fin 4 → ℝ) : lowerIndex p = minkowskiMetric *ᵥ p := by
  ext μ; fin_cases μ <;> simp [lowerIndex_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    minkowskiMetric_apply, TauCeti.minkowskiDual_def]

private lemma sum_lowerIndex_mul_lorentzMatrix_inv (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : Fin 4 → ℝ) (β : Fin 4) :
    ∑ α : Fin 4, lowerIndex p α * lorentzMatrix Λ⁻¹ α β =
      lowerIndex (lorentzMatrix Λ *ᵥ p) β := by
  have hL : ∑ α : Fin 4, lowerIndex p α * lorentzMatrix Λ⁻¹ α β =
      ((lorentzMatrix Λ⁻¹)ᵀ *ᵥ lowerIndex p) β := by
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
      Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  rw [hL, lorentzMatrix_inv Λ, Matrix.transpose_mul, Matrix.transpose_mul,
    minkowskiMetric_transpose, Matrix.transpose_transpose, lowerIndex_eq_mulVec,
    lowerIndex_eq_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, minkowskiMetric_mul_self, Matrix.mul_one]

/-- `SL(2, ℂ)`-covariance of `evalCovariantTensor`. -/
theorem evalCovariantTensor_lorentzMatrix {dA dB dC dD r : ℕ}
    {T : (Fin r → Fin 4) →
      Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ}
    (hT : IsSpinSumCovariantTensor dA dB dC dD r T)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : Fin 4 → ℝ) :
    evalCovariantTensor T (lorentzMatrix Λ *ᵥ p) =
      repABMatrix dA dB Λ * evalCovariantTensor T p * (repABMatrix dC dD Λ)ᴴ := by
  simp only [evalCovariantTensor_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  have hstep :
      ∑ μ : Fin r → Fin 4, (∏ k : Fin r, (lowerIndex p (μ k) : ℂ)) •
        (repABMatrix dA dB Λ * T μ * (repABMatrix dC dD Λ)ᴴ) =
      ∑ ν : Fin r → Fin 4, (∑ μ : Fin r → Fin 4, ∏ k : Fin r,
        ((lowerIndex p (μ k) : ℂ) * (lorentzMatrix Λ⁻¹ (μ k) (ν k) : ℂ))) • T ν := by
    simp_rw [hT Λ _, Finset.smul_sum, smul_smul, Finset.prod_mul_distrib]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_smul.symm
  rw [hstep]; refine Finset.sum_congr rfl fun ν _ ↦ ?_; congr 1; rw [eq_comm]
  have hprod : ∏ k : Fin r, (lowerIndex (lorentzMatrix Λ *ᵥ p) (ν k) : ℂ) =
      ∏ k : Fin r, ∑ α : Fin 4,
        (lowerIndex p α : ℂ) * (lorentzMatrix Λ⁻¹ α (ν k) : ℂ) :=
    Finset.prod_congr rfl fun k _ ↦ by
      exact_mod_cast (sum_lowerIndex_mul_lorentzMatrix_inv Λ p (ν k)).symm
  rw [hprod, Fintype.prod_sum]

/-- Momentum parity of `evalCovariantTensor`: negating `p` multiplies by `(-1)^r`. -/
theorem evalCovariantTensor_neg {r : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (T : (Fin r → Fin 4) → M) (p : Fin 4 → ℝ) :
    evalCovariantTensor T (-p) = (-1 : ℂ) ^ r • evalCovariantTensor T p := by
  rw [evalCovariantTensor_apply, evalCovariantTensor_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hlow (α : Fin 4) : (lowerIndex (-p) α : ℂ) = (-1 : ℂ) * (lowerIndex p α : ℂ) := by
    fin_cases α <;> simp [lowerIndex_apply]
  rw [smul_smul, Finset.prod_congr rfl fun k _ ↦ hlow (μ k), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Rest-frame evaluation of `evalCovariantTensor` at `(m, 0, 0, 0)` for `0 ≤ m`. -/
theorem evalCovariantTensor_restMomentum {r : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (T : (Fin r → Fin 4) → M) {m : ℝ} (hm : 0 ≤ m) :
    evalCovariantTensor T (restMomentum m) = ((-m : ℂ) ^ r) • T (fun _ ↦ 0) := by
  have hrm : restMomentum m = ![m, 0, 0, 0] := by
    rw [← massShellVec_zero hm]; ext μ; fin_cases μ
    · simp [massShellVec_zero_coord, massShellEnergy_zero hm]
    · exact (spatialPart_apply_zero _).symm.trans (congrFun (spatialPart_massShellVec m 0) 0)
    · exact (spatialPart_apply_one _).symm.trans (congrFun (spatialPart_massShellVec m 0) 1)
    · exact (spatialPart_apply_two _).symm.trans (congrFun (spatialPart_massShellVec m 0) 2)
  rw [evalCovariantTensor_apply, hrm, Finset.sum_eq_single (fun _ : Fin r ↦ (0 : Fin 4))]
  · simp [lowerIndex_zero]
  · intro μ _ hμ
    obtain ⟨k, hk⟩ : ∃ k : Fin r, μ k ≠ 0 := by by_contra h; push Not at h; exact hμ (funext h)
    have hzero : ∏ j : Fin r, (lowerIndex (![m, 0, 0, 0]) (μ j) : ℂ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) <| by
        rw [lowerIndex_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
        obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hk; fin_cases j <;> simp [hj]
    rw [hzero, zero_smul]
  · exact fun hm' ↦ absurd (Finset.mem_univ _) hm'

/-- Relation between `evalCovariantPoly` and `evalCovariantTensor`. -/
theorem evalCovariantPoly_eq_smul_evalCovariantTensor {r : ℕ} {M : Type*} [AddCommMonoid M]
    [Module ℂ M] (T : (Fin r → Fin 4) → M) (m : ℝ) (p : Fin 4 → ℝ) :
    evalCovariantPoly T m p = (((-m)⁻¹ : ℝ) : ℂ) ^ r • evalCovariantTensor T p := by
  rw [evalCovariantPoly_apply, evalCovariantTensor_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [smul_smul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `SL(2, ℂ)`-covariance of `evalCovariantPoly`. -/
theorem evalCovariantPoly_lorentzMatrix {dA dB dC dD r : ℕ}
    {T : (Fin r → Fin 4) →
      Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ}
    (hT : IsSpinSumCovariantTensor dA dB dC dD r T) (m : ℝ)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : Fin 4 → ℝ) :
    evalCovariantPoly T m (lorentzMatrix Λ *ᵥ p) =
      repABMatrix dA dB Λ * evalCovariantPoly T m p * (repABMatrix dC dD Λ)ᴴ := by
  rw [evalCovariantPoly_eq_smul_evalCovariantTensor, evalCovariantPoly_eq_smul_evalCovariantTensor,
    evalCovariantTensor_lorentzMatrix hT Λ p, Matrix.mul_smul, Matrix.smul_mul]

/-- Rest-frame normalization `evalCovariantPoly T m (restMomentum m) = T (fun _ ↦ 0)` for
`0 < m`. -/
theorem evalCovariantPoly_restMomentum {r : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (T : (Fin r → Fin 4) → M) {m : ℝ} (hm : 0 < m) :
    evalCovariantPoly T m (restMomentum m) = T (fun _ ↦ 0) := by
  rw [evalCovariantPoly_eq_smul_evalCovariantTensor, evalCovariantTensor_restMomentum T hm.le,
    smul_smul, ← mul_pow]
  have hmul : (((-m)⁻¹ : ℝ) : ℂ) * (-m : ℂ) = 1 := by
    simp only [Complex.ofReal_inv, Complex.ofReal_neg]
    exact inv_mul_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hm.ne'))
  rw [hmul, one_pow, one_smul]

/-- Every spin-sum covariant tensor has an `SU(2)`-invariant rest-frame component. -/
theorem rest_su2_invariant_of_isSpinSumCovariantTensor {dA dB dC dD r : ℕ}
    {T : (Fin r → Fin 4) →
      Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ}
    (hT : IsSpinSumCovariantTensor dA dB dC dD r T) (U : TauCeti.SU2) :
    repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) * T (fun _ ↦ 0) *
        (repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL U))ᴴ =
      T (fun _ ↦ 0) := by
  have h := evalCovariantPoly_lorentzMatrix hT 1 (Matrix.specialUnitaryGroup.toSL U)
    (restMomentum 1)
  rw [lorentzMatrix_toSL_restMomentum U 1, evalCovariantPoly_restMomentum T zero_lt_one] at h
  exact h.symm

/-! ### 2. The Fundamental `(r/2, r/2)` Tensor `symSigma4Matrix` -/

private def symSigma4Lin (r : ℕ) (μ : Fin r → Fin 4) :
    Sym[ℂ]^r(Fin 2 → ℂ) →ₗ[ℂ] Sym[ℂ]^r(Fin 2 → ℂ) :=
  (((r.factorial : ℂ)⁻¹) • (SymmetricPower.mk ℂ (Fin r) (Fin 2 → ℂ) ∘ₗ
    PiTensorProduct.map (fun k : Fin r ↦ Matrix.toLin' (sigma4 (μ k))) ∘ₗ
    SymmetricPower.toTensorPower ℂ (Fin r) (Fin 2 → ℂ)))

private theorem symSigma4Lin_tprod (r : ℕ) (μ : Fin r → Fin 4) (v : Fin r → Fin 2 → ℂ) :
    symSigma4Lin r μ (⨂ₛ[ℂ] k, v k) =
      ((r.factorial : ℂ)⁻¹) • ∑ τ : Equiv.Perm (Fin r), ⨂ₛ[ℂ] k, sigma4 (μ k) *ᵥ v (τ k) := by
  simp only [symSigma4Lin, LinearMap.smul_apply, LinearMap.comp_apply,
    SymmetricPower.toTensorPower_tprod, map_sum, PiTensorProduct.map_tprod, Matrix.toLin'_apply]
  congr 1

private theorem symSigma4Lin_comp_perm (r : ℕ) (σ : Equiv.Perm (Fin r)) (μ : Fin r → Fin 4) :
    symSigma4Lin r (μ ∘ σ) = symSigma4Lin r μ := by
  refine SymmetricPower.ext fun v ↦ ?_; rw [symSigma4Lin_tprod, symSigma4Lin_tprod]; congr 1
  refine Fintype.sum_bijective (fun τ : Equiv.Perm (Fin r) ↦ τ * σ⁻¹)
    (Group.mulRight_bijective _) _ _ fun τ ↦ ?_
  simpa [Function.comp_apply, Equiv.Perm.mul_apply] using
    (SymmetricPower.tprod_equiv (R := ℂ) σ.symm (fun k ↦ sigma4 (μ (σ k)) *ᵥ v (τ k))).symm

private theorem symSigma4Lin_zero (r : ℕ) : symSigma4Lin r (fun _ ↦ 0) = LinearMap.id := by
  refine SymmetricPower.ext fun v ↦ ?_; rw [symSigma4Lin_tprod]
  have hterm (τ : Equiv.Perm (Fin r)) : (⨂ₛ[ℂ] k, sigma4 0 *ᵥ v (τ k)) = ⨂ₛ[ℂ] k, v k := by
    simp only [sigma4_zero, Matrix.one_mulVec]; exact SymmetricPower.tprod_equiv τ v
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    LinearMap.id_apply, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), one_smul]

private lemma sum_minkowski_sigma4_antisymm (a b c d : Fin 2) :
    ∑ α : Fin 4, ∑ β : Fin 4,
      (minkowskiMetric α β : ℂ) * (sigma4 α a c * sigma4 β b d + sigma4 α b c * sigma4 β a d) =
      0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_four, minkowskiMetric_apply, TauCeti.minkowskiDual_def, sigma4_zero,
      sigma4_one, sigma4_two, sigma4_three, pauli_apply]

private lemma tprod_minkowski_sigma4_pair_zero {r : ℕ} {i0 i1 : Fin r} (h01 : i0 ≠ i1)
    (w : Fin r → Fin 2 → ℂ) (u0 u1 : Fin 2 → ℂ) :
    ∑ α : Fin 4, ∑ β : Fin 4, (minkowskiMetric α β : ℂ) •
      (⨂ₛ[ℂ] k, Function.update (Function.update w i0 (sigma4 α *ᵥ u0)) i1
        (sigma4 β *ᵥ u1) k) = 0 := by
  let B (a b : Fin 2) := ⨂ₛ[ℂ] k, Function.update (Function.update w i0
    (Pi.basisFun ℂ (Fin 2) a)) i1 (Pi.basisFun ℂ (Fin 2) b) k
  have hvec (u : Fin 2 → ℂ) : u = ∑ a : Fin 2, u a • Pi.basisFun ℂ (Fin 2) a := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_two, Pi.basisFun_apply]
  have hexp (α β : Fin 4) :
      (⨂ₛ[ℂ] k, Function.update (Function.update w i0 (sigma4 α *ᵥ u0)) i1
        (sigma4 β *ᵥ u1) k) =
      ∑ a : Fin 2, ∑ b : Fin 2, ((sigma4 α *ᵥ u0) a * (sigma4 β *ᵥ u1) b) • B a b := by
    conv_lhs => rw [hvec (sigma4 β *ᵥ u1), MultilinearMap.map_update_sum]
    simp_rw [MultilinearMap.map_update_smul, RingHom.id_apply, Function.update_comm h01]
    conv_lhs => arg 2; ext b; rw [hvec (sigma4 α *ᵥ u0), MultilinearMap.map_update_sum,
      Finset.smul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [MultilinearMap.map_update_smul, RingHom.id_apply, Function.update_comm h01.symm,
      smul_smul, mul_comm]
  have hsym (a b : Fin 2) : B b a = B a b := by
    refine (SymmetricPower.tprod_equiv (R := ℂ) (Equiv.swap i0 i1) _).symm.trans ?_
    congr 1; funext k
    rcases eq_or_ne k i0 with rfl | hk0
    · simp [Function.update_of_ne h01]
    · rcases eq_or_ne k i1 with rfl | hk1
      · simp [Function.update_of_ne h01]
      · simp [Equiv.swap_apply_of_ne_of_ne hk0 hk1, Function.update_of_ne hk0,
          Function.update_of_ne hk1]
  have hcoeff (a b : Fin 2) :
      ∑ α : Fin 4, ∑ β : Fin 4, (minkowskiMetric α β : ℂ) *
        ((sigma4 α *ᵥ u0) a * (sigma4 β *ᵥ u1) b +
         (sigma4 α *ᵥ u0) b * (sigma4 β *ᵥ u1) a) = 0 := by
    have hre :
        (∑ α : Fin 4, ∑ β : Fin 4, (minkowskiMetric α β : ℂ) *
          ((sigma4 α *ᵥ u0) a * (sigma4 β *ᵥ u1) b +
           (sigma4 α *ᵥ u0) b * (sigma4 β *ᵥ u1) a)) =
        ∑ c : Fin 2, ∑ d : Fin 2, (u0 c * u1 d) * ∑ α : Fin 4, ∑ β : Fin 4,
          (minkowskiMetric α β : ℂ) * (sigma4 α a c * sigma4 β b d +
            sigma4 α b c * sigma4 β a d) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
        minkowskiMetric_apply, TauCeti.minkowskiDual_def]; ring
    rw [hre]; exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by
      rw [sum_minkowski_sigma4_antisymm, mul_zero]
  simp_rw [hexp, Finset.smul_sum]
  conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; arg 2; ext α; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  simp_rw [smul_smul, ← Finset.sum_smul]
  have hdiag (a : Fin 2) : (∑ α : Fin 4, ∑ β : Fin 4,
      (minkowskiMetric α β : ℂ) * ((sigma4 α *ᵥ u0) a * (sigma4 β *ᵥ u1) a)) = 0 := by
    have h2 : (2 : ℂ) * ∑ α : Fin 4, ∑ β : Fin 4,
        (minkowskiMetric α β : ℂ) * ((sigma4 α *ᵥ u0) a * (sigma4 β *ᵥ u1) a) = 0 := by
      rw [← hcoeff a a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by rw [Finset.mul_sum]; congr 1; ext β; ring
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  simp only [Fin.sum_univ_two, hdiag, zero_smul, zero_add, add_zero, hsym 0 1, ← add_smul]
  have h01sum := hcoeff 0 1
  simp only [mul_add, Finset.sum_add_distrib] at h01sum; rw [h01sum, zero_smul]

private theorem symSigma4Lin_traceless {r : ℕ} (hr : 2 ≤ r) (μ : Fin r → Fin 4) :
    ∑ α : Fin 4, ∑ β : Fin 4, (minkowskiMetric α β : ℂ) •
      symSigma4Lin r (Function.update (Function.update μ ⟨0, by omega⟩ α) ⟨1, by omega⟩ β) =
      0 := by
  refine SymmetricPower.ext fun v ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, symSigma4Lin_tprod,
    Finset.smul_sum]
  conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun τ _ ↦ ?_
  simp_rw [smul_comm (minkowskiMetric _ _ : ℂ) (r.factorial : ℂ)⁻¹, ← Finset.smul_sum]
  refine smul_eq_zero_of_right _ ?_
  let i0 : Fin r := ⟨0, by omega⟩; let i1 : Fin r := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by simp [i0, i1] at h
  let w : Fin r → Fin 2 → ℂ := fun k ↦ sigma4 (μ k) *ᵥ v (τ k)
  have hupd (α β : Fin 4) :
      (fun k ↦ sigma4 (Function.update (Function.update μ i0 α) i1 β k) *ᵥ v (τ k)) =
        Function.update (Function.update w i0 (sigma4 α *ᵥ v (τ i0))) i1
          (sigma4 β *ᵥ v (τ i1)) := by
    funext k; by_cases hk1 : k = i1 <;> [subst hk1; by_cases hk0 : k = i0] <;> simp_all [w]
  change ∑ α : Fin 4, ∑ β : Fin 4, (minkowskiMetric α β : ℂ) •
      (⨂ₛ[ℂ] k, sigma4 (Function.update (Function.update μ i0 α) i1 β k) *ᵥ v (τ k)) = 0
  simp_rw [hupd]; exact tprod_minkowski_sigma4_pair_zero h01 w (v (τ i0)) (v (τ i1))

private theorem symSigma4Lin_covariant (r : ℕ) (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (μ : Fin r → Fin 4) :
    repSpin r Λ ∘ₗ symSigma4Lin r μ ∘ₗ repSpin r (conjTransposeSL Λ) =
      ∑ ν : Fin r → Fin 4,
        (∏ k : Fin r, (lorentzMatrix Λ⁻¹ (μ k) (ν k) : ℂ)) • symSigma4Lin r ν := by
  refine SymmetricPower.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  have hright : repSpin r (conjTransposeSL Λ) (⨂ₛ[ℂ] k, v k) =
      ⨂ₛ[ℂ] k, (Λ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *ᵥ v k := by
    rw [repSpin_apply, TauCeti.symPowerRep, Representation.symmetricPower_apply_tprod]
    congr 1; ext k; simp
  rw [hright, symSigma4Lin_tprod, map_smul, map_sum]
  have hleft (τ : Equiv.Perm (Fin r)) :
      repSpin r Λ (⨂ₛ[ℂ] k, sigma4 (μ k) *ᵥ ((Λ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *ᵥ v (τ k))) =
        ∑ ν : Fin r → Fin 4, (∏ k : Fin r, (lorentzMatrix Λ⁻¹ (μ k) (ν k) : ℂ)) •
          ⨂ₛ[ℂ] k, sigma4 (ν k) *ᵥ v (τ k) := by
    rw [repSpin_apply, TauCeti.symPowerRep, Representation.symmetricPower_apply_tprod]
    have hvec (k : Fin r) :
        TauCeti.stdRep ℂ 2 (Matrix.SpecialLinearGroup.toGL Λ)
          (sigma4 (μ k) *ᵥ ((Λ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *ᵥ v (τ k))) =
        ∑ α : Fin 4, (lorentzMatrix Λ⁻¹ (μ k) α : ℂ) • (sigma4 α *ᵥ v (τ k)) := by
      rw [TauCeti.stdRep_apply_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_sigma4_mul_conjTranspose Λ (μ k)]
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
    simp_rw [hvec]; rw [MultilinearMap.map_sum_finset]; simp only [Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun ν _ ↦ MultilinearMap.map_smul_univ (SymmetricPower.tprod ℂ)
      (fun k ↦ (lorentzMatrix Λ⁻¹ (μ k) (ν k) : ℂ)) (fun k ↦ sigma4 (ν k) *ᵥ v (τ k))
  simp_rw [hleft]; rw [Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [symSigma4Lin_tprod, ← Finset.smul_sum, smul_comm]

private theorem repSpinMatrix_eq_toMatrix (d : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    repSpinMatrix d A =
      LinearMap.toMatrix (unitaryWeightBasis d) (unitaryWeightBasis d) (repSpin d A) := by
  ext i j
  rw [repSpinMatrix_apply, LinearMap.toMatrix_apply, unitaryWeightBasis_repr_eq_symPowerHermForm]

/-- The fundamental symmetric traceless rank-`r` tensor of `(r + 1) × (r + 1)` matrices, defined
as the matrix of `symSigma4Lin r μ` in the orthonormal basis `unitaryWeightBasis r`. -/
def symSigma4Matrix (r : ℕ) (μ : Fin r → Fin 4) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  LinearMap.toMatrix (unitaryWeightBasis r) (unitaryWeightBasis r) (symSigma4Lin r μ)

theorem symSigma4Matrix_symm (r : ℕ) : IsSymmetricTensor (symSigma4Matrix r) := fun σ μ ↦ by
  simp only [symSigma4Matrix, symSigma4Lin_comp_perm]

theorem symSigma4Matrix_traceless (r : ℕ) : IsMinkowskiTraceless (symSigma4Matrix r) := fun hr μ ↦
  by simp only [symSigma4Matrix, ← map_smul, ← map_sum, symSigma4Lin_traceless hr μ, map_zero]

@[simp] theorem symSigma4Matrix_zero (r : ℕ) : symSigma4Matrix r (fun _ ↦ 0) = 1 := by
  simp [symSigma4Matrix, symSigma4Lin_zero]

theorem symSigma4Matrix_covariant (r : ℕ) (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (μ : Fin r → Fin 4) :
    repSpinMatrix r Λ * symSigma4Matrix r μ * (repSpinMatrix r Λ)ᴴ =
      ∑ ν : Fin r → Fin 4,
        (∏ k : Fin r, (lorentzMatrix Λ⁻¹ (μ k) (ν k) : ℂ)) • symSigma4Matrix r ν := by
  rw [← repSpinMatrix_conjTransposeSL]
  have h1 :
      repSpinMatrix r Λ * symSigma4Matrix r μ * repSpinMatrix r (conjTransposeSL Λ) =
        LinearMap.toMatrix (unitaryWeightBasis r) (unitaryWeightBasis r)
          (repSpin r Λ ∘ₗ symSigma4Lin r μ ∘ₗ repSpin r (conjTransposeSL Λ)) := by
    rw [repSpinMatrix_eq_toMatrix, repSpinMatrix_eq_toMatrix, symSigma4Matrix,
      LinearMap.toMatrix_comp (unitaryWeightBasis r) (unitaryWeightBasis r) (unitaryWeightBasis r),
      LinearMap.toMatrix_comp (unitaryWeightBasis r) (unitaryWeightBasis r) (unitaryWeightBasis r),
      Matrix.mul_assoc]
  rw [h1, symSigma4Lin_covariant, map_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_smul, symSigma4Matrix]


/-! ### 6. Section 2.2 Examples: Pauli Four-Matrices and Infinitesimal Covariance -/

/-- The Pauli four-matrices `σ^μ` packaged as a `(1/2, 0, 1/2, 0)` rank-1 generalized gamma
tensor (`L376–L402` of `arXiv:2304.11394v1`). -/
def sigma4Gamma (μ : Fin 1 → Fin 4) : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
  Matrix.of fun p q ↦ sigma4 (μ 0) p.1 q.1

@[simp]
theorem sigma4Gamma_apply (μ : Fin 1 → Fin 4) (p q : Fin 2 × Fin 1) :
    sigma4Gamma μ p q = sigma4 (μ 0) p.1 q.1 := by rfl

/-- `sigma4Gamma` satisfies `IsGeneralizedGammaMatrix 1 0 1 0 1`. -/
theorem isGeneralizedGammaMatrix_sigma4 :
    IsGeneralizedGammaMatrix 1 0 1 0 1 sigma4Gamma := by
  refine ⟨fun σ μ ↦ by ext p q; simp [sigma4Gamma_apply, Subsingleton.elim (σ 0) 0],
    fun hr ↦ by omega, fun Λ μ ↦ ?_⟩
  ext p q
  have hsum :
      (∑ ν : Fin 1 → Fin 4,
        ((∏ k : Fin 1, (lorentzMatrix Λ⁻¹ (μ k) (ν k) : ℂ)) • sigma4Gamma ν) p q) =
      ∑ α : Fin 4, (lorentzMatrix Λ⁻¹ (μ 0) α : ℂ) * sigma4 α p.1 q.1 :=
    Fintype.sum_bijective (fun ν : Fin 1 → Fin 4 ↦ ν 0)
      ⟨fun ν₁ ν₂ h ↦ funext fun k ↦ by fin_cases k; exact h, fun α ↦ ⟨fun _ ↦ α, rfl⟩⟩ _ _
      fun ν ↦ by simp [sigma4Gamma_apply]
  simp only [Matrix.sum_apply]; rw [hsum]
  simp only [Matrix.mul_apply, repABMatrix_apply, Matrix.kroneckerMap_apply, repSpinMatrix_zero,
    repSpinMatrix_one, Matrix.conjTranspose_apply, Matrix.one_apply, sigma4Gamma_apply,
    Fintype.sum_prod_type, Fin.eq_zero, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.zero_add, one_nsmul]
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] using congrFun₂ (mul_sigma4_mul_conjTranspose Λ (μ 0)) p.1 q.1

/-- The barred Pauli four-matrices `σ̄^μ` packaged as a `(0, 1/2, 0, 1/2)` rank-1 generalized gamma
tensor (`L420` of `arXiv:2304.11394v1`). -/
def sigmaBar4Gamma (μ : Fin 1 → Fin 4) : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ sigmaBar4 (μ 0) p.2 q.2

@[simp]
theorem sigmaBar4Gamma_apply (μ : Fin 1 → Fin 4) (p q : Fin 1 × Fin 2) :
    sigmaBar4Gamma μ p q = sigmaBar4 (μ 0) p.2 q.2 := by rfl

/-- `sigmaBar4Gamma` satisfies `IsGeneralizedGammaMatrix 0 1 0 1 1`. -/
theorem isGeneralizedGammaMatrix_sigmaBar4 :
    IsGeneralizedGammaMatrix 0 1 0 1 1 sigmaBar4Gamma := by
  refine ⟨fun σ μ ↦ by ext p q; simp [sigmaBar4Gamma_apply, Subsingleton.elim (σ 0) 0],
    fun hr ↦ by omega, fun Λ μ ↦ ?_⟩
  ext p q
  have hinv_coe :
      ((conjTransposeInvSL Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        ((Λ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)⁻¹ := by
    rw [conjTransposeInvSL_apply, Matrix.SpecialLinearGroup.coe_inv, coe_conjTransposeSL,
      Matrix.inv_def, Matrix.det_conjTranspose, Λ.2, star_one, Ring.inverse_one, one_smul]
  have hinv_conj :
      ((conjTransposeInvSL Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        (Λ : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
    have h := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
        (g : Matrix (Fin 2) (Fin 2) ℂ)) (conjTransposeSL_conjTransposeInvSL Λ)
    rw [← coe_conjTransposeSL, h, Matrix.SpecialLinearGroup.coe_inv, Matrix.inv_def, Λ.2,
      Ring.inverse_one, one_smul]
  have hsum :
      (∑ ν : Fin 1 → Fin 4,
        ((∏ k : Fin 1, (lorentzMatrix Λ⁻¹ (μ k) (ν k) : ℂ)) • sigmaBar4Gamma ν) p q) =
      ∑ α : Fin 4, (lorentzMatrix Λ⁻¹ (μ 0) α : ℂ) * sigmaBar4 α p.2 q.2 :=
    Fintype.sum_bijective (fun ν : Fin 1 → Fin 4 ↦ ν 0)
      ⟨fun ν₁ ν₂ h ↦ funext fun k ↦ by fin_cases k; exact h, fun α ↦ ⟨fun _ ↦ α, rfl⟩⟩ _ _
      fun ν ↦ by simp [sigmaBar4Gamma_apply]
  simp only [Matrix.sum_apply]; rw [hsum]
  simp only [Matrix.mul_apply, repABMatrix_apply, Matrix.kroneckerMap_apply, repSpinMatrix_zero,
    repSpinMatrix_one, Matrix.conjTranspose_apply, Matrix.one_apply, sigmaBar4Gamma_apply,
    Fintype.sum_prod_type, Fin.eq_zero, ↓reduceIte, one_mul]
  have hcov := congrFun₂ (inv_conjTranspose_mul_sigmaBar4_mul_inv Λ (μ 0)) p.2 q.2
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hcov
  rw [← hcov, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hright : star ((conjTransposeInvSL Λ : Matrix (Fin 2) (Fin 2) ℂ) q.2 r) =
      (Λ : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ r q.2 := by
    simpa [Matrix.conjTranspose_apply] using congrFun₂ hinv_conj r q.2
  rw [hright, Fin.sum_univ_one]
  congr 1; exact Finset.sum_congr rfl fun s _ ↦ by rw [hinv_coe]

/-- The `(1/2, 0)` Lorentz-algebra generators `J^{μν}` (`L409–L416` of `arXiv:2304.11394v1`):
rotations `J^{12} = (1/2) σ_3`, `J^{23} = (1/2) σ_1`, `J^{31} = (1/2) σ_2` and boosts
`J^{0k} = -(i/2) σ_k`, extended antisymmetrically (`J^{νμ} = -J^{μν}`). -/
def lorentzGenHalfZero (μ ν : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match μ.val, ν.val with
  | 0, 1 => (-(Complex.I / 2)) • sigma4 1
  | 0, 2 => (-(Complex.I / 2)) • sigma4 2
  | 0, 3 => (-(Complex.I / 2)) • sigma4 3
  | 1, 0 => (Complex.I / 2) • sigma4 1
  | 2, 0 => (Complex.I / 2) • sigma4 2
  | 3, 0 => (Complex.I / 2) • sigma4 3
  | 1, 2 => ((1 : ℂ) / 2) • sigma4 3
  | 2, 1 => (-((1 : ℂ) / 2)) • sigma4 3
  | 2, 3 => ((1 : ℂ) / 2) • sigma4 1
  | 3, 2 => (-((1 : ℂ) / 2)) • sigma4 1
  | 3, 1 => ((1 : ℂ) / 2) • sigma4 2
  | 1, 3 => (-((1 : ℂ) / 2)) • sigma4 2
  | _, _ => 0

/-- Antisymmetry of the `(1/2, 0)` Lorentz generators `J^{νμ} = -J^{μν}`. -/
theorem lorentzGenHalfZero_antisymm (μ ν : Fin 4) :
    lorentzGenHalfZero ν μ = -lorentzGenHalfZero μ ν := by
  fin_cases μ <;> fin_cases ν <;> simp [lorentzGenHalfZero]

/-- **Sesquilinear infinitesimal covariance of Pauli four-matrices** (repairing the commutator
form printed at `L405` of `arXiv:2304.11394v1`, which fails for boost generators):
`i (J^{μν} σ^ρ - σ^ρ (J^{μν})ᴴ) = -g^{ρμ} σ^ν + g^{ρν} σ^μ`. -/
theorem lorentzGenHalfZero_sesquilinear_sigma4 (μ ν ρ : Fin 4) :
    Complex.I • (lorentzGenHalfZero μ ν * sigma4 ρ - sigma4 ρ * (lorentzGenHalfZero μ ν)ᴴ) =
      -(minkowskiMetric ρ μ : ℂ) • sigma4 ν + (minkowskiMetric ρ ν : ℂ) • sigma4 μ := by
  have hp0 (i j : Fin 2) : pauli (Pi.single 0 1) i j = !![0, 1; 1, 0] i j := by
    fin_cases i <;> fin_cases j <;> simp [pauli_apply]
  have hp1 (i j : Fin 2) : pauli (Pi.single 1 1) i j = !![0, -I; I, 0] i j := by
    fin_cases i <;> fin_cases j <;> simp [pauli_apply]
  have hp2 (i j : Fin 2) : pauli (Pi.single 2 1) i j = !![1, 0; 0, -1] i j := by
    fin_cases i <;> fin_cases j <;> simp [pauli_apply]
  have h1 : ∀ (a b c : Fin 4), a < b →
      Complex.I • (lorentzGenHalfZero a b * sigma4 c - sigma4 c * (lorentzGenHalfZero a b)ᴴ) =
        -(minkowskiMetric c a : ℂ) • sigma4 b + (minkowskiMetric c b : ℂ) • sigma4 a := by
    intro a b c hab
    fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
    all_goals fin_cases c <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [lorentzGenHalfZero, sigma4_zero, sigma4_one, sigma4_two, sigma4_three,
        minkowskiMetric_apply, TauCeti.minkowskiDual_def, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, hp0, hp1, hp2] <;>
      ring_nf <;> simp [Complex.I_sq])
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · exact h1 μ ν ρ hlt
  · fin_cases μ <;> simp [lorentzGenHalfZero]
  · have hsw :
        Complex.I • (lorentzGenHalfZero μ ν * sigma4 ρ - sigma4 ρ * (lorentzGenHalfZero μ ν)ᴴ) =
          -(Complex.I •
            (lorentzGenHalfZero ν μ * sigma4 ρ - sigma4 ρ * (lorentzGenHalfZero ν μ)ᴴ)) := by
      rw [lorentzGenHalfZero_antisymm μ ν, Matrix.neg_mul, Matrix.conjTranspose_neg,
        Matrix.mul_neg, ← smul_neg]
      congr 1; simp [sub_eq_add_neg, add_comm]
    rw [hsw, h1 ν μ ρ hgt]; module

end Papers.arxiv_2304_11394

