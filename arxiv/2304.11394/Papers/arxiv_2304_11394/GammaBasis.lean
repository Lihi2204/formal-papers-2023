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
public import Papers.arxiv_2304_11394.GammaTensors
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
# Generalized Gamma Tensor Construction and `SU(2)`-Invariant Subspace Basis

This module constructs the canonical generalized gamma tensors
`${}^{ABCD}_K T^{\mu_1 \cdots \mu_{2K}}` via `SL(2, ℂ)` Clebsch–Gordan intertwiners and proves
that their rest-frame matrices form a basis of the `SU(2)`-invariant matrix subspace (Section 2.1
and Section 3 of Zixuan Feng, *Spin Statistics and Field Equations for any Spin*,
`arXiv:2304.11394v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `gammaMatrix`, `isGeneralizedGammaMatrix_gammaMatrix`, `gammaMatrix_rest_ne_zero`,
  `exists_generalizedGammaMatrix`, `exists_generalizedGammaMatrix_rest_ne_zero`: unconditional
  existence and explicit construction of generalized gamma tensors for every admissible
  `(dA, dB, dC, dD, dK)`.
* `su2InvariantMatrices`, `admissibleGammaDegrees`: the `SU(2)`-invariant subspace and finite set
  of admissible doubled degrees.
* `linearIndependent_gammaMatrix_rest`, `finrank_su2InvariantMatrices`,
  `span_gammaMatrix_rest_eq_su2InvariantMatrices`, `exists_unique_su2Invariant_expansion`:
  the rest-frame matrices `gammaMatrix dA dB dC dD dK (fun _ ↦ 0)` form a basis of
  `su2InvariantMatrices dA dB dC dD`.

## Source correspondence

* `main.tex` (`arXiv:2304.11394v1`):
  * Section 2.1 (`L309–L356`): existence of symmetric traceless covariant tensors
    `${}^{ABCD}_K T^{\mu_1 \cdots \mu_{2K}}` for admissible `(A, B, C, D, K)`.
  * Section 3 (`L557–L574`): basis of the `SU(2)`-invariant subspace formed by rest-frame values
    `T^{0 \cdots 0}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Complex TauCeti
open scoped Matrix ComplexConjugate Kronecker TensorProduct DirectSum

namespace Papers.arxiv_2304_11394

/-! ### 3. Self-Duality, Transpose Law, and `SL(2, ℂ)` Clebsch–Gordan Intertwiners -/

private def sympJ : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

private theorem sympJ_mul_mul_inv (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ((sympJ * A * sympJ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)ᵀ := by
  have hJinv : ((sympJ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![0, -1; 1, 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hJinv,
    Matrix.SpecialLinearGroup.coe_inv A]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sympJ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.trace_fin_two]

private def entryConjSL (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨(A : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ), by
    simpa [Matrix.det_fin_two, map_sub, map_mul] using
      congrArg (starRingEnd ℂ) ((Matrix.det_fin_two A.1).symm.trans A.2)⟩

private def transposeSL (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨(A : Matrix (Fin 2) (Fin 2) ℂ)ᵀ, (Matrix.det_transpose _).trans A.2⟩

private theorem transposeSL_eq_conjTransposeSL_entryConjSL
    (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    transposeSL A = conjTransposeSL (entryConjSL A) := by
  apply Subtype.ext; rw [coe_conjTransposeSL]; ext i j
  simp [transposeSL, entryConjSL, Matrix.conjTranspose_apply]

private theorem sympJ_conj_conjTransposeSL (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sympJ * conjTransposeSL A * sympJ⁻¹ = transposeSL (conjTransposeInvSL A) :=
  Subtype.ext <| by rw [sympJ_mul_mul_inv]; rfl

private lemma repSpinMatrix_entry_formula (d : ℕ) (B : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (i j : Fin (d + 1)) : repSpinMatrix d B i j =
      ((Real.sqrt (Nat.choose d j.val : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt (Nat.choose d i.val : ℝ) : ℝ) : ℂ))⁻¹ *
        (TauCeti.SU2.weightBasis d).repr
          (repSpin d B (TauCeti.SU2.weightBasis d j.rev)) i.rev := by
  rw [repSpinMatrix_apply, unitaryWeightBasis_apply, unitaryWeightBasis_apply,
    symPowerHermForm_smul_left, map_smul, symPowerHermForm_smul_right]
  have hsum : symPowerHermForm d (TauCeti.SU2.weightBasis d i.rev)
        (repSpin d B (TauCeti.SU2.weightBasis d j.rev)) =
      ((TauCeti.SU2.weightBasis d).repr (repSpin d B (TauCeti.SU2.weightBasis d j.rev)) i.rev) *
        ((Nat.choose d i.rev.val : ℝ)⁻¹ : ℂ) := by
    conv_lhs => arg 3; rw [← (TauCeti.SU2.weightBasis d).sum_repr
      (repSpin d B (TauCeti.SU2.weightBasis d j.rev))]
    rw [symPowerHermForm_sum_right]
    simp only [symPowerHermForm_smul_right, symPowerHermForm_weightBasis]
    rw [Finset.sum_eq_single i.rev (fun a _ ha ↦ by simp [ha.symm])
      (fun hm ↦ absurd (Finset.mem_univ i.rev) hm)]
    simp
  have hi : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
  have hch : Nat.choose d i.rev.val = Nat.choose d i.val := by
    have := Fin.val_rev i; rw [show i.rev.val = d - i.val by omega, Nat.choose_symm hi]
  have hpos : (0 : ℝ) < Nat.choose d i.val := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have hsq : Real.sqrt (Nat.choose d i.val : ℝ) * (Nat.choose d i.rev.val : ℝ)⁻¹ =
      (Real.sqrt (Nat.choose d i.val : ℝ))⁻¹ := by
    have hne : Real.sqrt (Nat.choose d i.val : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [hch]
    field_simp [hne]
    exact Real.sq_sqrt hpos.le
  have hsqC : ((Real.sqrt (Nat.choose d i.val : ℝ) : ℝ) : ℂ) *
      ((Nat.choose d i.rev.val : ℝ)⁻¹ : ℂ) =
      (((Real.sqrt (Nat.choose d i.val : ℝ) : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hsq, Complex.ofReal_inv]
  rw [hsum, Complex.star_def, Complex.conj_ofReal]
  calc ((Real.sqrt (Nat.choose d i.val : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt (Nat.choose d j.val : ℝ) : ℝ) : ℂ) *
          ((TauCeti.SU2.weightBasis d).repr
              (repSpin d B (TauCeti.SU2.weightBasis d j.rev)) i.rev *
            ((Nat.choose d i.rev.val : ℝ)⁻¹ : ℂ)))
      = ((Real.sqrt (Nat.choose d j.val : ℝ) : ℝ) : ℂ) *
          (((Real.sqrt (Nat.choose d i.val : ℝ) : ℝ) : ℂ) *
            ((Nat.choose d i.rev.val : ℝ)⁻¹ : ℂ)) *
          (TauCeti.SU2.weightBasis d).repr
            (repSpin d B (TauCeti.SU2.weightBasis d j.rev)) i.rev := by ring
    _ = _ := by rw [hsqC]

private theorem repSpinMatrix_entryConjSL (d : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (i j : Fin (d + 1)) : repSpinMatrix d (entryConjSL A) i j = star (repSpinMatrix d A i j) := by
  have hrepr_conj (B : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a b : Fin (d + 1)) :
      (TauCeti.SU2.weightBasis d).repr (repSpin d (entryConjSL B) (TauCeti.SU2.weightBasis d b)) a =
        star ((TauCeti.SU2.weightBasis d).repr (repSpin d B (TauCeti.SU2.weightBasis d b)) a) := by
    obtain ⟨fb, hfb⟩ := TauCeti.SU2.exists_weightBasis_eq_tprod d b
    have hact (C : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        repSpin d C (TauCeti.SU2.weightBasis d b) = ∑ τ : Fin d → Fin 2,
          (∏ k : Fin d, (C : Matrix (Fin 2) (Fin 2) ℂ) (τ k) (fb k)) •
            ⨂ₛ[ℂ] k, Pi.basisFun ℂ (Fin 2) (τ k) := by
      rw [hfb, repSpin_apply, TauCeti.symPowerRep, Representation.symmetricPower_apply_tprod]
      have hvec (k : Fin d) : TauCeti.stdRep ℂ 2 (Matrix.SpecialLinearGroup.toGL C)
            (Pi.basisFun ℂ (Fin 2) (fb k)) = ∑ i2 : Fin 2,
              (C : Matrix (Fin 2) (Fin 2) ℂ) i2 (fb k) • Pi.basisFun ℂ (Fin 2) i2 := by
        rw [TauCeti.stdRep_apply_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
        ext p; fin_cases p <;> simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
      simp_rw [hvec]; rw [MultilinearMap.map_sum_finset]; simp only [Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun τ _ ↦ MultilinearMap.map_smul_univ (SymmetricPower.tprod ℂ)
        (fun k ↦ (C : Matrix (Fin 2) (Fin 2) ℂ) (τ k) (fb k)) _
    have hbasis_real (τ : Fin d → Fin 2) :
        ((TauCeti.SU2.weightBasis d).repr (⨂ₛ[ℂ] k, Pi.basisFun ℂ (Fin 2) (τ k)) a : ℂ) =
          if TauCeti.symFinTwoEquiv d (Sym.ofFn τ) = a then 1 else 0 := by
      have h1 : (⨂ₛ[ℂ] k, Pi.basisFun ℂ (Fin 2) (τ k)) =
          TauCeti.SU2.weightBasis d (TauCeti.symFinTwoEquiv d (Sym.ofFn τ)) := by
        rw [TauCeti.SU2.weightBasis_apply, Module.Basis.symmetricPower_apply,
          Equiv.symm_apply_apply, SymmetricPower.tprodOfSym_ofFn]
      rw [h1, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [hact, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      hbasis_real, star_sum, star_mul']
    refine Finset.sum_congr rfl fun τ _ ↦ congrArg₂ (· * ·) ?_ (by split_ifs <;> simp)
    rw [star_prod]; exact Finset.prod_congr rfl fun k _ ↦ by simp [entryConjSL]
  rw [repSpinMatrix_entry_formula d (entryConjSL A), repSpinMatrix_entry_formula d A,
    hrepr_conj, star_mul', star_mul']
  simp only [Complex.star_def, Complex.conj_inv, Complex.conj_ofReal]

private theorem repSpinMatrix_transposeSL (d : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    repSpinMatrix d (transposeSL A) = (repSpinMatrix d A)ᵀ := by
  rw [transposeSL_eq_conjTransposeSL_entryConjSL, repSpinMatrix_conjTransposeSL]
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, repSpinMatrix_entryConjSL, star_star]

private theorem repSpinMatrix_sympJ_conj_conjTranspose (d : ℕ)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    repSpinMatrix d sympJ * (repSpinMatrix d Λ)ᴴ * repSpinMatrix d sympJ⁻¹ =
      (repSpinMatrix d (conjTransposeInvSL Λ))ᵀ := by
  rw [← repSpinMatrix_conjTransposeSL, ← map_mul, ← map_mul, sympJ_conj_conjTransposeSL,
    repSpinMatrix_transposeSL]

private def matHomRepSL (d₁ d₂ : ℕ) :
    Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ)
      (Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ) where
  toFun A :=
    { toFun := fun X ↦ repSpinMatrix d₁ A * X * repSpinMatrix d₂ A⁻¹
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  map_one' := by ext X i j; simp
  map_mul' A B := by
    ext X i j
    change (repSpinMatrix d₁ (A * B) * X * repSpinMatrix d₂ (A * B)⁻¹) i j =
      (repSpinMatrix d₁ A * (repSpinMatrix d₁ B * X * repSpinMatrix d₂ B⁻¹) *
        repSpinMatrix d₂ A⁻¹) i j
    rw [_root_.mul_inv_rev, map_mul, map_mul]; simp only [Matrix.mul_assoc]

private lemma repSpin_unitaryWeightBasis (d : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (i : Fin (d + 1)) :
    repSpin d A (unitaryWeightBasis d i) =
      ∑ a : Fin (d + 1), repSpinMatrix d A a i • unitaryWeightBasis d a := by
  conv_lhs => rw [← (unitaryWeightBasis d).sum_repr (repSpin d A (unitaryWeightBasis d i))]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [unitaryWeightBasis_repr_eq_symPowerHermForm, repSpinMatrix_apply]

private lemma tprod_sum_matrix_conj_eq {d₁ d₂ : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : Fin (d₁ + 1) → V) (g : Fin (d₂ + 1) → W)
    (M : Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ)
    (L : Matrix (Fin (d₁ + 1)) (Fin (d₁ + 1)) ℂ)
    (R : Matrix (Fin (d₂ + 1)) (Fin (d₂ + 1)) ℂ) :
    (∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1), M i j •
      ((∑ a : Fin (d₁ + 1), L a i • f a) ⊗ₜ[ℂ] (∑ b : Fin (d₂ + 1), R b j • g b))) =
      ∑ a : Fin (d₁ + 1), ∑ b : Fin (d₂ + 1), (L * M * Rᵀ) a b • (f a ⊗ₜ[ℂ] g b) := by
  have h0 (i : Fin (d₁ + 1)) (j : Fin (d₂ + 1)) :
      M i j • ((∑ a, L a i • f a) ⊗ₜ[ℂ] (∑ b, R b j • g b)) =
        ∑ a : Fin (d₁ + 1), ∑ b : Fin (d₂ + 1), (M i j * L a i * R b j) • (f a ⊗ₜ[ℂ] g b) := by
    rw [TensorProduct.sum_tmul]; simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [mul_comm (R b j) (L a i), mul_assoc]
  simp_rw [h0]
  have hswap : (∑ i, ∑ j, ∑ a, ∑ b, (M i j * L a i * R b j) • (f a ⊗ₜ[ℂ] g b)) =
      ∑ a, ∑ b, ∑ i, ∑ j, (M i j * L a i * R b j) • (f a ⊗ₜ[ℂ] g b) := by
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]; arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [hswap]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [← Finset.sum_smul]; congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private def matHomEquivTprodSL (d₁ d₂ : ℕ) :
    (matHomRepSL d₁ d₂).Equiv ((repSpin d₁).tprod (repSpin d₂)) := by
  let invBil : Sym[ℂ]^d₁(Fin 2 → ℂ) →ₗ[ℂ] Sym[ℂ]^d₂(Fin 2 → ℂ) →ₗ[ℂ]
      Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ :=
    { toFun := fun v ↦
        { toFun := fun w ↦ Matrix.of (fun i j ↦
            (unitaryWeightBasis d₁).repr v i * (unitaryWeightBasis d₂).repr w j) *
            repSpinMatrix d₂ sympJ
          map_add' := fun w₁ w₂ ↦ by rw [← Matrix.add_mul]; congr 1; ext i j; simp [mul_add]
          map_smul' := fun c w ↦ by
            rw [← Matrix.smul_mul]; congr 1; ext i j; simp [mul_left_comm] }
      map_add' := fun v₁ v₂ ↦ by ext w i j; simp [Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext w i j; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, map_smul, Finsupp.smul_apply,
          smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }
  let fwd : Matrix (Fin (d₁ + 1)) (Fin (d₂ + 1)) ℂ →ₗ[ℂ]
      Sym[ℂ]^d₁(Fin 2 → ℂ) ⊗[ℂ] Sym[ℂ]^d₂(Fin 2 → ℂ) :=
    { toFun := fun X ↦ ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
        (X * repSpinMatrix d₂ sympJ⁻¹) i j • (unitaryWeightBasis d₁ i ⊗ₜ[ℂ] unitaryWeightBasis d₂ j)
      map_add' := fun X Y ↦ by
        simp only [Matrix.add_mul, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  let bwd := TensorProduct.lift invBil
  have hleft : bwd.comp fwd = LinearMap.id := by
    ext X a b
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, map_smul, TensorProduct.lift.tmul, invBil, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply, Module.Basis.repr_self,
      Finsupp.single_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
      (fun hm ↦ absurd (Finset.mem_univ a) hm)]
    simp only [↓reduceIte]
    simpa [Matrix.mul_apply] using congrFun₂
      (show (X * repSpinMatrix d₂ sympJ⁻¹) * repSpinMatrix d₂ sympJ = X by
        rw [Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]) a b
  have hright : fwd.comp bwd = LinearMap.id := by
    apply LinearMap.ext; intro z; induction z using TensorProduct.inductionOn with
    | tmul v w =>
      change fwd (bwd (v ⊗ₜ[ℂ] w)) = v ⊗ₜ[ℂ] w; dsimp only [fwd, bwd, invBil]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul, Matrix.mul_assoc,
        ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one, Matrix.of_apply]
      conv_rhs => rw [← (unitaryWeightBasis d₁).sum_repr v, ← (unitaryWeightBasis d₂).sum_repr w]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
    | add x y hx hy => simp only [map_add, LinearMap.id_apply, hx, hy]
  refine Representation.Equiv.mk (LinearEquiv.ofLinearMap fwd bwd hright hleft) fun A ↦ ?_
  ext X; change fwd (matHomRepSL d₁ d₂ A X) = ((repSpin d₁).tprod (repSpin d₂) A) (fwd X)
  have hJ : repSpinMatrix d₂ A⁻¹ * repSpinMatrix d₂ sympJ⁻¹ =
      repSpinMatrix d₂ sympJ⁻¹ * (repSpinMatrix d₂ A)ᵀ := by
    rw [← repSpinMatrix_transposeSL, ← map_mul, ← map_mul]; congr 1
    have hsub : sympJ * A⁻¹ * sympJ⁻¹ = transposeSL A :=
      Subtype.ext <| by simpa [inv_inv, transposeSL] using sympJ_mul_mul_inv A⁻¹
    calc A⁻¹ * sympJ⁻¹ = sympJ⁻¹ * (sympJ * A⁻¹ * sympJ⁻¹) := by group
      _ = sympJ⁻¹ * transposeSL A := by rw [hsub]
  dsimp only [fwd, matHomRepSL, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Representation.tprod_apply, map_sum]
  simp_rw [map_sum, map_smul, TensorProduct.map_tmul, repSpin_unitaryWeightBasis]
  rw [tprod_sum_matrix_conj_eq]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    simp only [Matrix.mul_assoc, hJ]

private lemma exists_circle_smul_su2 (u : Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (z : Circle) (s : TauCeti.SU2), Unitary.toUnits u =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Circle.toUnits z) * TauCeti.SU2.toGL s := by
  have hdet_norm : ‖(u : Matrix (Fin 2) (Fin 2) ℂ).det‖ = 1 := by
    have hd := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.mp u.2)
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one]
      at hd
    have hns : Complex.normSq (u : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
      rw [← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj, mul_comm, ← Complex.star_def,
        hd, Complex.one_re]
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg (u : Matrix (Fin 2) (Fin 2) ℂ).det]
  obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_pow_nat_eq (u : Matrix (Fin 2) (Fin 2) ℂ).det
    (by decide : 0 < 2)
  have hz0_norm : ‖z0‖ = 1 := by
    have hsq : ‖z0‖ ^ 2 = 1 := by rw [← norm_pow, hz0, hdet_norm]
    nlinarith [norm_nonneg z0]
  have hz0_ne : z0 ≠ 0 := by intro h; simp [h] at hz0_norm
  let z : Circle := ⟨z0, _root_.mem_sphere_zero_iff_norm.mpr hz0_norm⟩
  let Smat : Matrix (Fin 2) (Fin 2) ℂ := (z0⁻¹ : ℂ) • (u : Matrix (Fin 2) (Fin 2) ℂ)
  have hSunit : Smat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hzm : z0⁻¹ * star z0⁻¹ = 1 := by
      have h1 : z0 * star z0 = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz0_norm]; simp
      rw [star_inv₀, ← mul_inv, h1, inv_one]
    change Smatᴴ * Smat = 1
    simp only [Smat, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzm,
      one_smul]
    exact Matrix.mem_unitaryGroup_iff'.mp u.2
  have hSdet : Smat.det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hz0]
    exact inv_mul_cancel₀ (by intro h; simp [h] at hdet_norm)
  let s : TauCeti.SU2 := ⟨Smat, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hSunit, hSdet⟩⟩
  refine ⟨z, s, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  have hcz : (Circle.toUnits z : ℂ) = z0 := rfl
  simp only [Unitary.val_toUnits_apply, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, TauCeti.SU2.coe_toGL, s, Smat, Matrix.diagonal_mul, Matrix.smul_apply,
    smul_eq_mul, hcz, ← mul_assoc, mul_inv_cancel₀ hz0_ne, one_mul]

private theorem isIntertwiningMap_sl2_of_su2_clebschGordan {d₁ d₂ dK : ℕ}
    (hcg : IsClebschGordanHalfInt d₁ d₂ dK)
    (φ : Sym[ℂ]^dK(Fin 2 → ℂ) →ₗ[ℂ] Sym[ℂ]^d₁(Fin 2 → ℂ) ⊗[ℂ] Sym[ℂ]^d₂(Fin 2 → ℂ))
    (hφ : Representation.IsIntertwiningMap (TauCeti.SU2.symPower dK)
      ((TauCeti.SU2.symPower d₁).tprod (TauCeti.SU2.symPower d₂)) φ) :
    Representation.IsIntertwiningMap (repSpin dK) ((repSpin d₁).tprod (repSpin d₂)) φ := by
  have hle := (isClebschGordanHalfInt_iff.mp hcg).2.2.1
  obtain ⟨t, ht⟩ := (isClebschGordanHalfInt_iff.mp hcg).2.2.2
  let m := t - dK
  have hm : d₁ + d₂ = dK + 2 * m := by omega
  let detChar : GL (Fin 2) ℂ →* ℂˣ :=
    (Matrix.GeneralLinearGroup.det : GL (Fin 2) ℂ →* ℂˣ) ^ (m : ℤ)
  let ρGL := Representation.charTwist detChar (TauCeti.symPowerRep ℂ 2 dK)
  let σGL := (TauCeti.symPowerRep ℂ 2 d₁).tprod (TauCeti.symPowerRep ℂ 2 d₂)
  have hρGL_rat : TauCeti.IsRationalRep ρGL := by
    have htp : TauCeti.IsRationalRep
        ((TauCeti.detPowerRep ℂ 2 (m : ℤ)).tprod (TauCeti.symPowerRep ℂ 2 dK)) :=
      (TauCeti.isRationalRep_detPowerRep (n := 2) (m : ℤ)).tprod
        (TauCeti.isPolynomialRep_symPowerRep (n := 2) (d := dK)).isRationalRep
    rw [TauCeti.detPowerRep_def] at htp
    have heq := Representation.tprodEquivCharTwist detChar (TauCeti.symPowerRep ℂ 2 dK)
    exact htp.of_surjective heq.toIntertwiningMap heq.surjective
  have hσGL_rat : TauCeti.IsRationalRep σGL :=
    (TauCeti.isPolynomialRep_symPowerRep (n := 2) (d := d₁)).isRationalRep.tprod
      (TauCeti.isPolynomialRep_symPowerRep (n := 2) (d := d₂)).isRationalRep
  have hscalar_sym (d : ℕ) (z : ℂˣ) (v : Sym[ℂ]^d(Fin 2 → ℂ)) :
      TauCeti.symPowerRep ℂ 2 d (Matrix.GeneralLinearGroup.scalar (Fin 2) z) v =
        ((z : ℂ) ^ d) • v := by
    have hlin : TauCeti.symPowerRep ℂ 2 d (Matrix.GeneralLinearGroup.scalar (Fin 2) z) =
        ((z : ℂ) ^ d) • LinearMap.id := by
      refine SymmetricPower.ext fun f ↦ ?_
      rw [TauCeti.symPowerRep, Representation.symmetricPower_apply_tprod]
      have hstd (k : Fin d) : TauCeti.stdRep ℂ 2 (Matrix.GeneralLinearGroup.scalar (Fin 2) z)
          (f k) = (z : ℂ) • f k := by
        rw [TauCeti.stdRep_apply_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
        ext i; simp [Matrix.mulVec_diagonal, smul_eq_mul]
      simp_rw [hstd]
      rw [MultilinearMap.map_smul_univ (SymmetricPower.tprod ℂ) (fun _ : Fin d ↦ (z : ℂ)) f]; simp
    exact LinearMap.congr_fun hlin v
  have hU2 : Representation.IsIntertwiningMap
      (ρGL.comp (Unitary.toUnits : Matrix.unitaryGroup (Fin 2) ℂ →* GL (Fin 2) ℂ))
      (σGL.comp (Unitary.toUnits : Matrix.unitaryGroup (Fin 2) ℂ →* GL (Fin 2) ℂ)) φ := by
    refine ⟨fun u v ↦ ?_⟩; obtain ⟨z, s, hus⟩ := exists_circle_smul_su2 u
    simp only [MonoidHom.comp_apply, hus, map_mul, mul_apply_eq_comp]
    have hs_eq : ρGL (TauCeti.SU2.toGL s) = TauCeti.SU2.symPower dK s := by
      apply LinearMap.ext; intro w
      have hdet1 : Matrix.GeneralLinearGroup.det (TauCeti.SU2.toGL s) = 1 := Units.ext (by
        simpa [TauCeti.SU2.coe_toGL] using (Matrix.mem_specialUnitaryGroup_iff.mp s.2).2)
      simp only [ρGL, detChar, Representation.charTwist_apply, MonoidHom.zpow_apply, hdet1,
        _root_.one_zpow, Units.val_one, one_smul, TauCeti.SU2.symPower_apply]
    have hσs_eq : σGL (TauCeti.SU2.toGL s) =
        ((TauCeti.SU2.symPower d₁).tprod (TauCeti.SU2.symPower d₂)) s := by
      apply LinearMap.ext; intro x; induction x using TensorProduct.inductionOn with
      | tmul w₁ w₂ => simp [σGL, TauCeti.SU2.symPower_apply]
      | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
    have hcz : (Circle.toUnits z : ℂ) = (z : ℂ) := rfl
    have hρz : ρGL (Matrix.GeneralLinearGroup.scalar (Fin 2) (Circle.toUnits z)) =
        ((z : ℂ) ^ (d₁ + d₂)) • LinearMap.id := by
      apply LinearMap.ext; intro w
      simp only [ρGL, detChar, Representation.charTwist_apply, LinearMap.smul_apply,
        MonoidHom.zpow_apply, hscalar_sym, smul_smul, Matrix.GeneralLinearGroup.det_scalar,
        Fintype.card_fin, LinearMap.id_apply]
      congr 1
      have hcast : (((Circle.toUnits z ^ (2 : ℕ) : ℂˣ) ^ (m : ℤ) : ℂˣ) : ℂ) =
          (z : ℂ) ^ (2 * m) := by
        rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, hcz, zpow_natCast, ← pow_mul]
      rw [hcast, hcz, hm, pow_add, mul_comm]
    have hσz : σGL (Matrix.GeneralLinearGroup.scalar (Fin 2) (Circle.toUnits z)) =
        ((z : ℂ) ^ (d₁ + d₂)) • LinearMap.id := by
      apply LinearMap.ext; intro x; induction x using TensorProduct.inductionOn with
      | tmul w₁ w₂ =>
        simp only [σGL, Representation.tprod_apply, TensorProduct.map_tmul, hscalar_sym, hcz,
          TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, LinearMap.smul_apply,
          LinearMap.id_apply, ← pow_add, add_comm d₂ d₁]
      | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.smul_apply, hx₁, hx₂]
    rw [hs_eq, hσs_eq, hρz, hσz]; simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    congr 1; exact hφ.isIntertwining s v
  have hGL := hρGL_rat.isIntertwiningMap_of_comp_toUnits hσGL_rat hU2
  refine ⟨fun A v ↦ ?_⟩
  have hA := hGL.isIntertwining (Matrix.SpecialLinearGroup.toGL A) v
  simp only [ρGL, σGL, detChar, Representation.charTwist_apply, MonoidHom.zpow_apply,
    Matrix.SpecialLinearGroup.coeToGL_det A, _root_.one_zpow, Units.val_one, one_smul] at hA
  exact hA

private theorem exists_inj_intertwiner_matHomSL {d₁ d₂ dK : ℕ}
    (hcg : IsClebschGordanHalfInt d₁ d₂ dK) :
    ∃ Φ : Representation.IntertwiningMap (repSpin dK) (matHomRepSL d₁ d₂),
      Function.Injective Φ := by
  obtain ⟨k, hk_le, hk_eq⟩ := TauCeti.SU2.isClebschGordanTriple_iff_exists_sub.mp hcg; subst hk_eq
  let eCG := (TauCeti.SU2.nonempty_clebschGordanEquiv d₁ d₂).some
  let kFin : Fin (min d₁ d₂ + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
  let M : Fin (min d₁ d₂ + 1) → Type := fun j ↦ Sym[ℂ]^(d₁ + d₂ - 2 * j.val)(Fin 2 → ℂ)
  let inclDS := DirectSum.lof ℂ (Fin (min d₁ d₂ + 1)) M kFin
  have hincl_inter : Representation.IsIntertwiningMap
      (TauCeti.SU2.symPower (d₁ + d₂ - 2 * kFin.val))
      (Representation.directSum fun j : Fin (min d₁ d₂ + 1) ↦
        TauCeti.SU2.symPower (d₁ + d₂ - 2 * j.val)) inclDS := by
    refine ⟨fun U v ↦ ?_⟩
    simp only [inclDS, DirectSum.lof_eq_of, Representation.directSum_apply]
    change (DirectSum.of M kFin) ((TauCeti.SU2.symPower (d₁ + d₂ - 2 * kFin.val) U) v) = _
    rw [DirectSum.lmap_of]
  let φTprod := eCG.symm.toLinearMap ∘ₗ inclDS
  have hφTprod_su2 : Representation.IsIntertwiningMap (TauCeti.SU2.symPower (d₁ + d₂ - 2 * k))
      ((TauCeti.SU2.symPower d₁).tprod (TauCeti.SU2.symPower d₂)) φTprod := by
    refine ⟨fun U v ↦ ?_⟩; simp only [φTprod, LinearMap.comp_apply]
    have h2 := hincl_inter.isIntertwining U v
    have h3 := LinearMap.congr_fun (eCG.symm.toIntertwiningMap.isIntertwining' U) (inclDS v)
    change eCG.symm (inclDS (TauCeti.SU2.symPower (d₁ + d₂ - 2 * kFin.val) U v)) = _
    rw [h2]; exact h3
  have hφTprod_sl2 := isIntertwiningMap_sl2_of_su2_clebschGordan hcg φTprod hφTprod_su2
  have hφTprod_inj : Function.Injective φTprod := eCG.symm.injective.comp <| by
    have hof : (inclDS : M kFin → ⨁ j, M j) = DirectSum.of M kFin :=
      funext fun v ↦ DirectSum.lof_eq_of ℂ _ M kFin v
    change Function.Injective (inclDS : M kFin → ⨁ j, M j)
    rw [hof]; exact DirectSum.of_injective (β := M) kFin
  exact ⟨(matHomEquivTprodSL d₁ d₂).symm.toIntertwiningMap.comp
      (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ φTprod hφTprod_sl2.isIntertwining),
    (matHomEquivTprodSL d₁ d₂).symm.injective.comp hφTprod_inj⟩

private def cgIntertwiner {d₁ d₂ dK : ℕ} (hcg : IsClebschGordanHalfInt d₁ d₂ dK) :
    Representation.IntertwiningMap (repSpin dK) (matHomRepSL d₁ d₂) :=
  (exists_inj_intertwiner_matHomSL hcg).choose

private theorem cgIntertwiner_injective {d₁ d₂ dK : ℕ} (hcg : IsClebschGordanHalfInt d₁ d₂ dK) :
    Function.Injective (cgIntertwiner hcg) :=
  (exists_inj_intertwiner_matHomSL hcg).choose_spec

private theorem cgIntertwiner_intertwines {d₁ d₂ dK : ℕ} (hcg : IsClebschGordanHalfInt d₁ d₂ dK)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v : Sym[ℂ]^dK(Fin 2 → ℂ)) :
    cgIntertwiner hcg (repSpin dK Λ v) =
      repSpinMatrix d₁ Λ * cgIntertwiner hcg v * repSpinMatrix d₂ Λ⁻¹ :=
  LinearMap.congr_fun ((cgIntertwiner hcg).isIntertwining' Λ) v

/-! ### 4. Index-Rearrangement Equiv and Construction of `gammaMatrix` -/

private def rearrangeMatEquiv (dA dB dC dD : ℕ) :
    Matrix (Fin (dA + 1)) (Fin (dD + 1)) ℂ ⊗[ℂ] Matrix (Fin (dB + 1)) (Fin (dC + 1)) ℂ ≃ₗ[ℂ]
      Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun X ↦
          { toFun := fun Y ↦ Matrix.of fun p q ↦ X p.1 q.2 * Y p.2 q.1
            map_add' := fun Y₁ Y₂ ↦ by ext p q; simp [mul_add]
            map_smul' := fun c Y ↦ by ext p q; simp [mul_left_comm] }
        map_add' := fun X₁ X₂ ↦ by ext Y p q; simp [add_mul]
        map_smul' := fun c X ↦ by ext Y p q; simp [mul_assoc] })
    { toFun := fun M ↦ ∑ a, ∑ d, ∑ b, ∑ c,
        M (a, b) (c, d) • (Matrix.single a d (1 : ℂ) ⊗ₜ[ℂ] Matrix.single b c (1 : ℂ))
      map_add' := fun M N ↦ by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r M ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum, RingHom.id_apply] }
    (by
      ext M p q
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        map_sum, map_smul, TensorProduct.lift.tmul, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single p.1 _ (fun hm ↦ absurd (Finset.mem_univ p.1) hm),
          Finset.sum_eq_single q.2 _ (fun hm ↦ absurd (Finset.mem_univ q.2) hm),
          Finset.sum_eq_single p.2 _ (fun hm ↦ absurd (Finset.mem_univ p.2) hm),
          Finset.sum_eq_single q.1 _ (fun hm ↦ absurd (Finset.mem_univ q.1) hm)]
      · simp
      · intro c _ hc; simp [hc]
      · intro b _ hb; exact Finset.sum_eq_zero fun c _ ↦ by simp [hb]
      · intro d _ hd; exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hd]
      · intro a _ ha; exact Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun c _ ↦ by simp [ha])
    (by
      apply LinearMap.ext; intro z; induction z using TensorProduct.inductionOn with
      | tmul X Y =>
        change (∑ a : Fin (dA + 1), ∑ d : Fin (dD + 1), ∑ b : Fin (dB + 1), ∑ c : Fin (dC + 1),
            (X a d * Y b c) • (Matrix.single a d (1 : ℂ) ⊗ₜ[ℂ] Matrix.single b c (1 : ℂ))) =
          X ⊗ₜ[ℂ] Y
        have hX : X = ∑ a, ∑ d, X a d • Matrix.single a d (1 : ℂ) := by
          conv_lhs => rw [Matrix.matrix_eq_sum_single X]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ by
            rw [Matrix.smul_single, smul_eq_mul, mul_one]
        have hY : Y = ∑ b, ∑ c, Y b c • Matrix.single b c (1 : ℂ) := by
          conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by
            rw [Matrix.smul_single, smul_eq_mul, mul_one]
        have hinner (a : Fin (dA + 1)) (d : Fin (dD + 1)) :
            (∑ b, ∑ c, (X a d * Y b c) •
              (Matrix.single a d (1 : ℂ) ⊗ₜ[ℂ] Matrix.single b c (1 : ℂ))) =
            (X a d • Matrix.single a d (1 : ℂ)) ⊗ₜ[ℂ] Y := by
          conv_rhs => rw [hY]
          rw [TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
        simp_rw [hinner, ← TensorProduct.sum_tmul, ← hX]
      | add x y hx hy => simp only [map_add, LinearMap.id_apply, hx, hy])

private theorem rearrangeMatEquiv_tmul (dA dB dC dD : ℕ)
    (X : Matrix (Fin (dA + 1)) (Fin (dD + 1)) ℂ) (Y : Matrix (Fin (dB + 1)) (Fin (dC + 1)) ℂ)
    (p : Fin (dA + 1) × Fin (dB + 1)) (q : Fin (dC + 1) × Fin (dD + 1)) :
    rearrangeMatEquiv dA dB dC dD (X ⊗ₜ[ℂ] Y) p q = X p.1 q.2 * Y p.2 q.1 := rfl

private theorem repABMatrix_mul_rearrangeMatEquiv_tmul (dA dB dC dD : ℕ)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : Matrix (Fin (dA + 1)) (Fin (dD + 1)) ℂ) (Y : Matrix (Fin (dB + 1)) (Fin (dC + 1)) ℂ) :
    repABMatrix dA dB Λ * rearrangeMatEquiv dA dB dC dD (X ⊗ₜ[ℂ] Y) * (repABMatrix dC dD Λ)ᴴ =
      rearrangeMatEquiv dA dB dC dD ((repSpinMatrix dA Λ * X * repSpinMatrix dD Λ⁻¹) ⊗ₜ[ℂ]
        (repSpinMatrix dB (conjTransposeInvSL Λ) * Y *
          repSpinMatrix dC (conjTransposeInvSL Λ)⁻¹)) := by
  have hCD : (repABMatrix dC dD Λ)ᴴ =
      repSpinMatrix dC (conjTransposeInvSL Λ)⁻¹ ⊗ₖ repSpinMatrix dD Λ⁻¹ := by
    rw [← repABMatrix_conjTransposeSL, repABMatrix_apply, conjTransposeInvSL_apply,
      conjTransposeSL_conjTransposeSL]
    congr 2
    rw [conjTransposeInvSL_apply, inv_inv]
  ext p q; rw [hCD, repABMatrix_apply, rearrangeMatEquiv_tmul]
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, rearrangeMatEquiv_tmul,
    Fintype.sum_prod_type]
  have hterm (x : Fin (dC + 1)) (y : Fin (dD + 1)) :
      (∑ a : Fin (dA + 1), ∑ b : Fin (dB + 1),
        (repSpinMatrix dA Λ p.1 a * repSpinMatrix dB (conjTransposeInvSL Λ) p.2 b) *
          (X a y * Y b x)) *
      (repSpinMatrix dC (conjTransposeInvSL Λ)⁻¹ x q.1 * repSpinMatrix dD Λ⁻¹ y q.2) =
      ((∑ a : Fin (dA + 1), repSpinMatrix dA Λ p.1 a * X a y) * repSpinMatrix dD Λ⁻¹ y q.2) *
        ((∑ b : Fin (dB + 1), repSpinMatrix dB (conjTransposeInvSL Λ) p.2 b * Y b x) *
          repSpinMatrix dC (conjTransposeInvSL Λ)⁻¹ x q.1) := by
    simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hterm]; rw [Finset.sum_comm, ← Finset.sum_mul_sum]

private def gammaEmbed {dA dB dC dD dK : ℕ} (h : IsAdmissibleGammaDegree dA dB dC dD dK) :
    Matrix (Fin (dK + 1)) (Fin (dK + 1)) ℂ →ₗ[ℂ]
      Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ :=
  (rearrangeMatEquiv dA dB dC dD).toLinearMap ∘ₗ
    TensorProduct.map (cgIntertwiner h.1).toLinearMap (cgIntertwiner h.2).toLinearMap ∘ₗ
    { toFun := fun M ↦ ∑ i, ∑ j, (M * repSpinMatrix dK sympJ⁻¹) i j •
        (unitaryWeightBasis dK i ⊗ₜ[ℂ] unitaryWeightBasis dK j)
      map_add' := fun M N ↦ by
        simp only [Matrix.add_mul, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by
        simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum,
          RingHom.id_apply] }

private theorem gammaEmbed_apply {dA dB dC dD dK : ℕ}
    (h : IsAdmissibleGammaDegree dA dB dC dD dK) (M : Matrix (Fin (dK + 1)) (Fin (dK + 1)) ℂ) :
    gammaEmbed h M = rearrangeMatEquiv dA dB dC dD (∑ i, ∑ j,
      (M * repSpinMatrix dK sympJ⁻¹) i j • (cgIntertwiner h.1 (unitaryWeightBasis dK i) ⊗ₜ[ℂ]
        cgIntertwiner h.2 (unitaryWeightBasis dK j))) := by
  simp only [gammaEmbed, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_mk,
    AddHom.coe_mk, map_sum, map_smul, TensorProduct.map_tmul]; rfl

private theorem gammaEmbed_injective {dA dB dC dD dK : ℕ}
    (h : IsAdmissibleGammaDegree dA dB dC dD dK) : Function.Injective (gammaEmbed h) := by
  have hcomp : TensorProduct.map (cgIntertwiner h.1).toLinearMap (cgIntertwiner h.2).toLinearMap =
      (cgIntertwiner h.2).toLinearMap.lTensor _ ∘ₗ (cgIntertwiner h.1).toLinearMap.rTensor _ := by
    ext x y; simp
  have h2 : Function.Injective
      (TensorProduct.map (cgIntertwiner h.1).toLinearMap (cgIntertwiner h.2).toLinearMap) := by
    rw [hcomp]
    exact (Module.Flat.lTensor_preserves_injective_linearMap _ (cgIntertwiner_injective h.2)).comp
      (Module.Flat.rTensor_preserves_injective_linearMap _ (cgIntertwiner_injective h.1))
  have h3 : Function.Injective fun M : Matrix (Fin (dK + 1)) (Fin (dK + 1)) ℂ ↦ ∑ i, ∑ j,
      (M * repSpinMatrix dK sympJ⁻¹) i j •
        (unitaryWeightBasis dK i ⊗ₜ[ℂ] unitaryWeightBasis dK j) := by
    intro M₁ M₂ heq
    let hb := (unitaryWeightBasis dK).tensorProduct (unitaryWeightBasis dK)
    have hcoef (i j : Fin (dK + 1)) :
        (M₁ * repSpinMatrix dK sympJ⁻¹) i j = (M₂ * repSpinMatrix dK sympJ⁻¹) i j := by
      have hrepr := congrArg (fun z ↦ hb.repr z (i, j)) heq
      have hval (a b : Fin (dK + 1)) :
          hb.repr (unitaryWeightBasis dK a ⊗ₜ[ℂ] unitaryWeightBasis dK b) (i, j) =
            if (a, b) = (i, j) then 1 else 0 := by
        rw [← Module.Basis.tensorProduct_apply (unitaryWeightBasis dK) (unitaryWeightBasis dK) a b,
          Module.Basis.repr_self, Finsupp.single_apply]
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, hval,
        mul_ite, mul_one, mul_zero] at hrepr
      rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
        (fun hm ↦ absurd (Finset.mem_univ i) hm),
        Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb])
        (fun hm ↦ absurd (Finset.mem_univ j) hm),
        Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
        (fun hm ↦ absurd (Finset.mem_univ i) hm),
        Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb])
        (fun hm ↦ absurd (Finset.mem_univ j) hm)] at hrepr
      simpa using hrepr
    calc M₁ = (M₁ * repSpinMatrix dK sympJ⁻¹) * repSpinMatrix dK sympJ := by
          rw [Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
      _ = (M₂ * repSpinMatrix dK sympJ⁻¹) * repSpinMatrix dK sympJ := by rw [Matrix.ext hcoef]
      _ = M₂ := by rw [Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
  exact (rearrangeMatEquiv dA dB dC dD).injective.comp (h2.comp h3)

private theorem gammaEmbed_intertwines {dA dB dC dD dK : ℕ}
    (h : IsAdmissibleGammaDegree dA dB dC dD dK)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (M : Matrix (Fin (dK + 1)) (Fin (dK + 1)) ℂ) :
    repABMatrix dA dB Λ * gammaEmbed h M * (repABMatrix dC dD Λ)ᴴ =
      gammaEmbed h (repSpinMatrix dK Λ * M * (repSpinMatrix dK Λ)ᴴ) := by
  rw [gammaEmbed_apply, map_sum]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hterm (i j : Fin (dK + 1)) :
      repABMatrix dA dB Λ * rearrangeMatEquiv dA dB dC dD (cgIntertwiner h.1
        (unitaryWeightBasis dK i) ⊗ₜ[ℂ] cgIntertwiner h.2 (unitaryWeightBasis dK j)) *
          (repABMatrix dC dD Λ)ᴴ =
        rearrangeMatEquiv dA dB dC dD
          (cgIntertwiner h.1 (repSpin dK Λ (unitaryWeightBasis dK i)) ⊗ₜ[ℂ]
            cgIntertwiner h.2 (repSpin dK (conjTransposeInvSL Λ) (unitaryWeightBasis dK j))) := by
    rw [repABMatrix_mul_rearrangeMatEquiv_tmul, cgIntertwiner_intertwines h.1 Λ,
      cgIntertwiner_intertwines h.2 (conjTransposeInvSL Λ)]
  simp_rw [hterm, ← map_smul, ← map_sum]; rw [gammaEmbed_apply]; congr 1
  simp_rw [repSpin_unitaryWeightBasis dK, map_sum, map_smul]; rw [tprod_sum_matrix_conj_eq]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hJ : (repSpinMatrix dK Λ)ᴴ * repSpinMatrix dK sympJ⁻¹ =
      repSpinMatrix dK sympJ⁻¹ * (repSpinMatrix dK (conjTransposeInvSL Λ))ᵀ := by
    calc (repSpinMatrix dK Λ)ᴴ * repSpinMatrix dK sympJ⁻¹
        = repSpinMatrix dK sympJ⁻¹ *
            (repSpinMatrix dK sympJ * (repSpinMatrix dK Λ)ᴴ * repSpinMatrix dK sympJ⁻¹) := by
          simp only [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
      _ = repSpinMatrix dK sympJ⁻¹ * (repSpinMatrix dK (conjTransposeInvSL Λ))ᵀ := by
          rw [repSpinMatrix_sympJ_conj_conjTranspose]
  simp only [Matrix.mul_assoc, hJ]

/-- The canonical generalized gamma tensor `${}^{ABCD}_K T^{\mu_1 \cdots \mu_{2K}}`. -/
def gammaMatrix (dA dB dC dD dK : ℕ) (h : IsAdmissibleGammaDegree dA dB dC dD dK)
    (μ : Fin dK → Fin 4) :
    Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ :=
  gammaEmbed h (symSigma4Matrix dK μ)

/-- `gammaMatrix` satisfies all three generalized gamma-matrix axioms of Section 2.1. -/
theorem isGeneralizedGammaMatrix_gammaMatrix {dA dB dC dD dK : ℕ}
    (h : IsAdmissibleGammaDegree dA dB dC dD dK) :
    IsGeneralizedGammaMatrix dA dB dC dD dK (gammaMatrix dA dB dC dD dK h) := by
  refine ⟨fun σ μ ↦ by simp only [gammaMatrix, symSigma4Matrix_symm dK σ μ],
    fun hr μ ↦ by simp only [gammaMatrix, ← map_smul, ← map_sum,
      symSigma4Matrix_traceless dK hr μ, map_zero],
    fun Λ μ ↦ ?_⟩
  rw [gammaMatrix, gammaEmbed_intertwines h Λ (symSigma4Matrix dK μ),
    symSigma4Matrix_covariant dK Λ μ, map_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_smul, gammaMatrix]

/-- The rest-frame value `gammaMatrix dA dB dC dD dK h (fun _ ↦ 0)` is nonzero. -/
theorem gammaMatrix_rest_ne_zero {dA dB dC dD dK : ℕ}
    (h : IsAdmissibleGammaDegree dA dB dC dD dK) :
    gammaMatrix dA dB dC dD dK h (fun _ ↦ 0) ≠ 0 := by
  rw [gammaMatrix, symSigma4Matrix_zero]; intro hzero
  have h1 : (1 : Matrix (Fin (dK + 1)) (Fin (dK + 1)) ℂ) = 0 :=
    gammaEmbed_injective h (hzero.trans (map_zero _).symm)
  simpa using congrFun₂ h1 0 0

/-- **Section 2.1 Existence Theorem (rest-frame nonzero form)**. -/
theorem exists_generalizedGammaMatrix_rest_ne_zero {dA dB dC dD dK : ℕ}
    (h : IsAdmissibleGammaDegree dA dB dC dD dK) :
    ∃ T : (Fin dK → Fin 4) →
        Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ,
      IsGeneralizedGammaMatrix dA dB dC dD dK T ∧ T (fun _ ↦ 0) ≠ 0 :=
  ⟨gammaMatrix dA dB dC dD dK h, isGeneralizedGammaMatrix_gammaMatrix h,
    gammaMatrix_rest_ne_zero h⟩

/-- **Section 2.1 Existence Theorem**: for every admissible `(dA, dB, dC, dD, dK)`, there exists a
nonzero generalized gamma tensor. -/
theorem exists_generalizedGammaMatrix {dA dB dC dD dK : ℕ}
    (h : IsAdmissibleGammaDegree dA dB dC dD dK) :
    ∃ T : (Fin dK → Fin 4) →
        Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ,
      IsGeneralizedGammaMatrix dA dB dC dD dK T ∧ T ≠ 0 := by
  obtain ⟨T, hT, hne⟩ := exists_generalizedGammaMatrix_rest_ne_zero h
  exact ⟨T, hT, fun h0 ↦ hne (by simp [h0])⟩

/-! ### 5. The `SU(2)`-Invariant Subspace and Basis Theorem (Section 3) -/

/-- The `SU(2)`-invariant subspace of matrices `M` with `D^{AB}(U) M D^{CD}(U)ᴴ = M`. -/
def su2InvariantMatrices (dA dB dC dD : ℕ) :
    Submodule ℂ (Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ) where
  carrier := {M | ∀ U : TauCeti.SU2, repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) * M *
    (repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL U))ᴴ = M}
  zero_mem' := fun U ↦ by simp
  add_mem' := fun {M₁ M₂} h₁ h₂ U ↦ by rw [Matrix.mul_add, Matrix.add_mul, h₁ U, h₂ U]
  smul_mem' := fun c {M} hM U ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, hM U]

@[simp]
theorem mem_su2InvariantMatrices_iff {dA dB dC dD : ℕ}
    {M : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ} :
    M ∈ su2InvariantMatrices dA dB dC dD ↔ ∀ U : TauCeti.SU2,
      repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) * M *
        (repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL U))ᴴ = M := Iff.rfl

/-- The finite set of admissible doubled degrees `dK = 2K` for `(dA, dB, dC, dD)`. -/
def admissibleGammaDegrees (dA dB dC dD : ℕ) : Finset ℕ :=
  (Finset.range (min (dA + dD) (dB + dC) + 1)).filter
    (fun dK ↦ IsAdmissibleGammaDegree dA dB dC dD dK)

@[simp]
theorem mem_admissibleGammaDegrees_iff {dA dB dC dD dK : ℕ} :
    dK ∈ admissibleGammaDegrees dA dB dC dD ↔ IsAdmissibleGammaDegree dA dB dC dD dK := by
  simp only [admissibleGammaDegrees, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h; have := (isClebschGordanHalfInt_iff.mp h.1).2.2.1
  have := (isClebschGordanHalfInt_iff.mp h.2).2.2.1; omega

/-- Every rest-frame matrix `gammaMatrix ... (fun _ ↦ 0)` lies in `su2InvariantMatrices`. -/
theorem gammaMatrix_rest_mem_su2InvariantMatrices {dA dB dC dD dK : ℕ}
    (h : IsAdmissibleGammaDegree dA dB dC dD dK) :
    gammaMatrix dA dB dC dD dK h (fun _ ↦ 0) ∈ su2InvariantMatrices dA dB dC dD :=
  rest_su2_invariant_of_isSpinSumCovariantTensor (isGeneralizedGammaMatrix_gammaMatrix h).2.2

private def spinSumRepSU2 (dA dB dC dD : ℕ) :
    Representation ℂ TauCeti.SU2
      (Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ) where
  toFun U :=
    { toFun := fun M ↦ repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) * M *
        (repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL U))ᴴ
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  map_one' := by ext M p q; simp
  map_mul' U V := by
    ext M p q
    change (repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL (U * V)) * M *
        (repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL (U * V)))ᴴ) p q =
      (repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) *
        (repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL V) * M *
          (repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL V))ᴴ) *
        (repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL U))ᴴ) p q
    simp only [map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem invariants_spinSumRepSU2 (dA dB dC dD : ℕ) :
    (spinSumRepSU2 dA dB dC dD).invariants = su2InvariantMatrices dA dB dC dD := by
  ext M; simp [Representation.mem_invariants, spinSumRepSU2]

private lemma repSpin_tprod_comp_toSL (d₁ d₂ : ℕ) :
    (((repSpin d₁).tprod (repSpin d₂)).comp Matrix.specialUnitaryGroup.toSL) =
      (TauCeti.SU2.symPower d₁).tprod (TauCeti.SU2.symPower d₂) := by
  refine MonoidHom.ext fun U ↦ LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul v w =>
    have h1 (d : ℕ) : repSpin d (Matrix.specialUnitaryGroup.toSL U) = TauCeti.SU2.symPower d U :=
      congrArg (fun r : Representation ℂ TauCeti.SU2 _ ↦ r U) (repSpin_comp_toSL d)
    simp only [MonoidHom.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
      h1 d₁, h1 d₂]
  | add x y hx hy => simp only [map_add, hx, hy]

private def matHomSU2EquivTprod (d₁ d₂ : ℕ) :
    Representation.Equiv ((matHomRepSL d₁ d₂).comp Matrix.specialUnitaryGroup.toSL :
        Representation ℂ TauCeti.SU2 _)
      ((TauCeti.SU2.symPower d₁).tprod (TauCeti.SU2.symPower d₂)) :=
  repSpin_tprod_comp_toSL d₁ d₂ ▸ (matHomEquivTprodSL d₁ d₂).res Matrix.specialUnitaryGroup.toSL

private def spinSumRepSU2Equiv (dA dB dC dD : ℕ) :
    (spinSumRepSU2 dA dB dC dD).Equiv
      (((TauCeti.SU2.symPower dA).tprod (TauCeti.SU2.symPower dD)).tprod
        ((TauCeti.SU2.symPower dB).tprod (TauCeti.SU2.symPower dC))) := by
  let ρL : Representation ℂ TauCeti.SU2 (Matrix (Fin (dA + 1)) (Fin (dD + 1)) ℂ) :=
    (matHomRepSL dA dD).comp Matrix.specialUnitaryGroup.toSL
  let ρR : Representation ℂ TauCeti.SU2 (Matrix (Fin (dB + 1)) (Fin (dC + 1)) ℂ) :=
    (matHomRepSL dB dC).comp Matrix.specialUnitaryGroup.toSL
  let e1 : (spinSumRepSU2 dA dB dC dD).Equiv (ρL.tprod ρR) := by
    refine Representation.Equiv.mk (rearrangeMatEquiv dA dB dC dD).symm fun U ↦ ?_
    ext M; apply (rearrangeMatEquiv dA dB dC dD).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    have hM : ∀ z, spinSumRepSU2 dA dB dC dD U (rearrangeMatEquiv dA dB dC dD z) =
        rearrangeMatEquiv dA dB dC dD ((ρL.tprod ρR) U z) := by
      intro z; induction z using TensorProduct.inductionOn with
      | tmul X Y =>
        simpa only [spinSumRepSU2, ρL, ρR, matHomRepSL, MonoidHom.comp_apply,
          Representation.tprod_apply, TensorProduct.map_tmul, conjTransposeInvSL_toSL,
          MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] using
          repABMatrix_mul_rearrangeMatEquiv_tmul dA dB dC dD (Matrix.specialUnitaryGroup.toSL U) X Y
      | add x y hx hy => simp only [map_add, hx, hy]
    simpa only [LinearEquiv.apply_symm_apply] using hM ((rearrangeMatEquiv dA dB dC dD).symm M)
  exact e1.trans ((matHomSU2EquivTprod dA dD).tprod (matHomSU2EquivTprod dB dC))

private lemma finrank_invariants_tprod_symPower (m n : ℕ) :
    Module.finrank ℂ (((TauCeti.SU2.symPower m).tprod (TauCeti.SU2.symPower n)).invariants) =
      if m = n then 1 else 0 := by
  let ρ : Representation ℂ TauCeti.SU2 (Matrix (Fin (m + 1)) (Fin (n + 1)) ℂ) :=
    (matHomRepSL m n).comp Matrix.specialUnitaryGroup.toSL
  have eB : ρ.Equiv (Representation.linHom (TauCeti.SU2.symPower n) (TauCeti.SU2.symPower m)) := by
    refine Representation.Equiv.mk
      (LinearMap.toMatrix (unitaryWeightBasis n) (unitaryWeightBasis m)).symm fun U ↦ ?_
    apply LinearMap.ext; intro X
    apply (LinearMap.toMatrix (unitaryWeightBasis n) (unitaryWeightBasis m)).injective
    have h1 (d : ℕ) (g : TauCeti.SU2) :
        TauCeti.SU2.symPower d g = repSpin d (Matrix.specialUnitaryGroup.toSL g) :=
      (congrArg (fun r : Representation ℂ TauCeti.SU2 _ ↦ r g) (repSpin_comp_toSL d)).symm
    change (LinearMap.toMatrix (unitaryWeightBasis n) (unitaryWeightBasis m))
        ((LinearMap.toMatrix (unitaryWeightBasis n) (unitaryWeightBasis m)).symm (ρ U X)) =
      (LinearMap.toMatrix (unitaryWeightBasis n) (unitaryWeightBasis m))
        ((TauCeti.SU2.symPower m U ∘ₗ
          (LinearMap.toMatrix (unitaryWeightBasis n) (unitaryWeightBasis m)).symm X) ∘ₗ
          TauCeti.SU2.symPower n U⁻¹)
    have htoMat (d : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        repSpinMatrix d A =
          LinearMap.toMatrix (unitaryWeightBasis d) (unitaryWeightBasis d) (repSpin d A) := by
      ext i j
      rw [repSpinMatrix_apply, LinearMap.toMatrix_apply,
        unitaryWeightBasis_repr_eq_symPowerHermForm]
    rw [LinearEquiv.apply_symm_apply, h1 m U, h1 n U⁻¹,
      LinearMap.toMatrix_comp (unitaryWeightBasis n) (unitaryWeightBasis n) (unitaryWeightBasis m),
      LinearMap.toMatrix_comp (unitaryWeightBasis n) (unitaryWeightBasis m) (unitaryWeightBasis m),
      LinearEquiv.apply_symm_apply, ← htoMat, ← htoMat,
      map_inv]
    simp [ρ, matHomRepSL, Matrix.mul_assoc]
  have hinv := ((matHomSU2EquivTprod m n).symm.trans eB).invariantsLinearEquiv.trans
    (Representation.invariantsEquivIntertwiningMap
      (TauCeti.SU2.symPower n) (TauCeti.SU2.symPower m))
  rw [hinv.finrank_eq, (Representation.IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq]
  have : IsSimpleModule (MonoidAlgebra ℂ TauCeti.SU2) (TauCeti.SU2.symPower n).asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp
      (TauCeti.SU2.isIrreducible_symPower n)
  have : IsSimpleModule (MonoidAlgebra ℂ TauCeti.SU2) (TauCeti.SU2.symPower m).asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp
      (TauCeti.SU2.isIrreducible_symPower m)
  by_cases hmn : m = n
  · subst hmn; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact (LinearEquiv.refl (MonoidAlgebra ℂ TauCeti.SU2)
      (TauCeti.SU2.symPower m).asModule).finrank_linearMap_eq_one
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn)]
    exact TauCeti.finrank_linearMap_eq_zero_of_isEmpty_linearEquiv (k := ℂ) ⟨fun e ↦ hmn
      ((TauCeti.SU2.nonempty_equiv_symPower_iff n m).mp
        ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv e⟩).symm⟩

/-- Linear independence of `gammaMatrix ... (fun _ ↦ 0)` over all `admissibleGammaDegrees`. -/
theorem linearIndependent_gammaMatrix_rest (dA dB dC dD : ℕ) :
    LinearIndependent ℂ (fun k : admissibleGammaDegrees dA dB dC dD ↦
      gammaMatrix dA dB dC dD k.1 (mem_admissibleGammaDegrees_iff.mp k.2) (fun _ ↦ 0)) := by
  let eL := (TauCeti.SU2.nonempty_clebschGordanEquiv dA dD).some
  let equivL := (matHomSU2EquivTprod dA dD).trans eL
  let proj : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ →ₗ[ℂ]
      ⨁ (j : Fin (min dA dD + 1)),
        Sym[ℂ]^(dA + dD - 2 * j.val)(Fin 2 → ℂ) ⊗[ℂ] Matrix (Fin (dB + 1)) (Fin (dC + 1)) ℂ :=
    (TensorProduct.directSumLeft ℂ ℂ
      (fun j : Fin (min dA dD + 1) ↦ Sym[ℂ]^(dA + dD - 2 * j.val)(Fin 2 → ℂ))
      (Matrix (Fin (dB + 1)) (Fin (dC + 1)) ℂ)).toLinearMap ∘ₗ
    equivL.toLinearEquiv.toLinearMap.rTensor _ ∘ₗ (rearrangeMatEquiv dA dB dC dD).symm.toLinearMap
  have hproj_inj : Function.Injective proj := (TensorProduct.directSumLeft ℂ ℂ _ _).injective.comp
    ((Module.Flat.rTensor_preserves_injective_linearMap _ equivL.injective).comp
      (rearrangeMatEquiv dA dB dC dD).symm.injective)
  have hcomp_zero {dK : ℕ} (h : IsAdmissibleGammaDegree dA dB dC dD dK)
      (j : Fin (min dA dD + 1)) (hne : dA + dD - 2 * j.val ≠ dK) (v : Sym[ℂ]^dK(Fin 2 → ℂ)) :
      equivL (cgIntertwiner h.1 v) j = 0 := by
    let ψ : Representation.IntertwiningMap (TauCeti.SU2.symPower dK)
        (TauCeti.SU2.symPower (dA + dD - 2 * j.val)) :=
      LinearMap.intertwiningMap_of_isIntertwiningMap _ _
        { toFun := fun w ↦ equivL (cgIntertwiner h.1 w) j
          map_add' := fun x y ↦ by simp
          map_smul' := fun c x ↦ by simp only [map_smul, DirectSum.smul_apply, RingHom.id_apply] }
        fun U w ↦ by
          have h1 : repSpin dK (Matrix.specialUnitaryGroup.toSL U) w =
              TauCeti.SU2.symPower dK U w :=
            congrArg (fun r : Representation ℂ TauCeti.SU2 _ ↦ r U w) (repSpin_comp_toSL dK)
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [← h1, cgIntertwiner_intertwines h.1 (Matrix.specialUnitaryGroup.toSL U) w]
          have h2j := congrArg (fun x ↦ x j)
            (LinearMap.congr_fun (equivL.toIntertwiningMap.isIntertwining' U)
              (cgIntertwiner h.1 w))
          rw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.directSum_apply,
            DirectSum.lmap_apply] at h2j
          exact h2j
    have : IsSimpleModule (MonoidAlgebra ℂ TauCeti.SU2) (TauCeti.SU2.symPower dK).asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule _).mp
        (TauCeti.SU2.isIrreducible_symPower dK)
    have : IsSimpleModule (MonoidAlgebra ℂ TauCeti.SU2)
        (TauCeti.SU2.symPower (dA + dD - 2 * j.val)).asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule _).mp
        (TauCeti.SU2.isIrreducible_symPower (dA + dD - 2 * j.val))
    have hempty : IsEmpty ((TauCeti.SU2.symPower dK).asModule ≃ₗ[MonoidAlgebra ℂ TauCeti.SU2]
        (TauCeti.SU2.symPower (dA + dD - 2 * j.val)).asModule) :=
      ⟨fun e ↦ hne.symm ((TauCeti.SU2.nonempty_equiv_symPower_iff dK _).mp
        ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv e⟩)⟩
    have hψ0 : ψ = 0 := (Representation.IntertwiningMap.equivLinearMapAsModule _ _).injective
      ((TauCeti.hom_eq_zero_of_isEmpty_linearEquiv hempty
        (Representation.IntertwiningMap.equivLinearMapAsModule _ _ ψ)).trans (map_zero _).symm)
    exact congrArg (fun f : Representation.IntertwiningMap _ _ ↦ f v) hψ0
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hk_adm := mem_admissibleGammaDegrees_iff.mp k.2
  obtain ⟨j0, hj0_le, hj0_eq⟩ := TauCeti.SU2.isClebschGordanTriple_iff_exists_sub.mp hk_adm.1
  let jFin : Fin (min dA dD + 1) := ⟨j0, Nat.lt_succ_of_le hj0_le⟩
  have hcomp_eq := congrArg (fun z ↦ z jFin) (show proj (∑ k' : admissibleGammaDegrees dA dB dC dD,
    c k' • gammaMatrix dA dB dC dD k'.1 (mem_admissibleGammaDegrees_iff.mp k'.2)
      (fun _ ↦ 0)) = 0 by rw [hc, map_zero])
  simp only [map_sum, map_smul, DirectSum.zero_apply, DirectSum.sum_apply, DirectSum.smul_apply]
    at hcomp_eq
  have hproj_gamma (k' : admissibleGammaDegrees dA dB dC dD) (j : Fin (min dA dD + 1))
      (hne : dA + dD - 2 * j.val ≠ k'.1) :
      proj (gammaMatrix dA dB dC dD k'.1 (mem_admissibleGammaDegrees_iff.mp k'.2)
        (fun _ ↦ 0)) j = 0 := by
    have hadm' := mem_admissibleGammaDegrees_iff.mp k'.2
    rw [gammaMatrix, symSigma4Matrix_zero, gammaEmbed_apply]
    simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      map_sum, map_smul, LinearMap.rTensor_tmul, DirectSum.sum_apply, DirectSum.smul_apply,
      TensorProduct.directSumLeft_tmul]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    change _ • ((equivL ((cgIntertwiner hadm'.1) (unitaryWeightBasis k'.1 a))) j ⊗ₜ[ℂ] _) = 0
    rw [hcomp_zero hadm' j hne, TensorProduct.zero_tmul, smul_zero]
  rw [Finset.sum_eq_single k] at hcomp_eq
  · have hproj_ne : proj (gammaMatrix dA dB dC dD k.1 hk_adm (fun _ ↦ 0)) jFin ≠ 0 := by
      intro hzero; apply gammaMatrix_rest_ne_zero hk_adm; apply hproj_inj; rw [map_zero]; ext j
      by_cases hj : j = jFin
      · subst hj; exact hzero
      · have := le_min_iff.mp hj0_le; have := le_min_iff.mp (Nat.lt_succ_iff.mp j.isLt)
        exact hproj_gamma k j (fun heq ↦ hj (Fin.ext (show j.val = j0 by omega)))
    exact (smul_eq_zero.mp hcomp_eq).resolve_right hproj_ne
  · intro k' _ hk'
    rw [hproj_gamma k' jFin (fun heq ↦ hk' (Subtype.ext (heq.symm.trans hj0_eq.symm))), smul_zero]
  · intro hm; exact absurd (Finset.mem_univ k) hm

/-- Dimension of `su2InvariantMatrices dA dB dC dD` equals
`(admissibleGammaDegrees dA dB dC dD).card`. -/
theorem finrank_su2InvariantMatrices (dA dB dC dD : ℕ) :
    Module.finrank ℂ (su2InvariantMatrices dA dB dC dD) =
      (admissibleGammaDegrees dA dB dC dD).card := by
  rw [← invariants_spinSumRepSU2]
  let eL := (TauCeti.SU2.nonempty_clebschGordanEquiv dA dD).some
  let eR := (TauCeti.SU2.nonempty_clebschGordanEquiv dB dC).some
  let ι₁ := Fin (min dA dD + 1); let ι₂ := Fin (min dB dC + 1)
  let d₁ : ι₁ → ℕ := fun i ↦ dA + dD - 2 * i.val
  let d₂ : ι₂ → ℕ := fun j ↦ dB + dC - 2 * j.val
  let M₁ : ι₁ → Type := fun i ↦ Sym[ℂ]^(d₁ i)(Fin 2 → ℂ)
  let M₂ : ι₂ → Type := fun j ↦ Sym[ℂ]^(d₂ j)(Fin 2 → ℂ)
  let ρ₁ := fun i : ι₁ ↦ TauCeti.SU2.symPower (d₁ i)
  let ρ₂ := fun j : ι₂ ↦ TauCeti.SU2.symPower (d₂ j)
  let ρP := fun p : ι₁ × ι₂ ↦ (ρ₁ p.1).tprod (ρ₂ p.2)
  let V : ι₁ × ι₂ → Type := fun p ↦ M₁ p.1 ⊗[ℂ] M₂ p.2
  let eDS : ((Representation.directSum ρ₁).tprod (Representation.directSum ρ₂)).Equiv
      (Representation.directSum ρP) := by
    refine Representation.Equiv.mk (TensorProduct.directSum ℂ ℂ M₁ M₂) fun U ↦ ?_
    apply LinearMap.ext; intro z; induction z using TensorProduct.inductionOn with
    | tmul x y =>
      induction x using DirectSum.induction_on with
      | zero => simp
      | of i v =>
        induction y using DirectSum.induction_on with
        | zero => simp
        | of j w =>
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.tprod_apply,
            TensorProduct.map_tmul, Representation.directSum_apply, DirectSum.lmap_of]
          change (TensorProduct.directSum ℂ ℂ M₁ M₂)
              ((DirectSum.of M₁ i (ρ₁ i U v)) ⊗ₜ[ℂ] (DirectSum.of M₂ j (ρ₂ j U w))) =
            (DirectSum.lmap fun x ↦ ρP x U) ((TensorProduct.directSum ℂ ℂ M₁ M₂)
              ((DirectSum.of M₁ i v) ⊗ₜ[ℂ] (DirectSum.of M₂ j w)))
          simp_rw [← DirectSum.lof_eq_of ℂ ι₁ M₁, ← DirectSum.lof_eq_of ℂ ι₂ M₂]
          rw [TensorProduct.directSum_lof_tmul_lof, TensorProduct.directSum_lof_tmul_lof,
            DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lmap_of]; rfl
        | add y₁ y₂ h₁ h₂ => simp only [LinearMap.comp_apply, TensorProduct.tmul_add, map_add, h₁,
          h₂]
      | add x₁ x₂ h₁ h₂ => simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add, h₁,
        h₂]
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [(((spinSumRepSU2Equiv dA dB dC dD).trans (eL.tprod eR)).trans
    eDS).invariantsLinearEquiv.finrank_eq]
  let invEquiv : (Representation.directSum ρP).invariants ≃ₗ[ℂ] ∀ p : ι₁ × ι₂, (ρP p).invariants :=
    { toFun := fun z p ↦ ⟨z.1 p, fun U ↦ by
        simpa [Representation.directSum_apply, DirectSum.lmap_apply] using congrArg (fun w ↦ w p)
          (z.2 U)⟩
      invFun := fun f ↦
        ⟨(DirectSum.linearEquivFunOnFintype ℂ (ι₁ × ι₂) V).symm (fun p ↦ (f p).1), fun U ↦ by
          ext p; rw [Representation.directSum_apply, DirectSum.lmap_apply]
          have h1 := congrFun ((DirectSum.linearEquivFunOnFintype ℂ (ι₁ × ι₂) V).apply_symm_apply
            (fun q ↦ (f q).1)) p
          rw [DirectSum.linearEquivFunOnFintype_apply] at h1; rw [h1]; exact (f p).2 U⟩
      map_add' := fun x y ↦ by ext p; rfl
      map_smul' := fun c x ↦ by ext p; rfl
      left_inv := fun z ↦ Subtype.ext
        ((DirectSum.linearEquivFunOnFintype ℂ (ι₁ × ι₂) V).symm_apply_apply z.1)
      right_inv := fun f ↦ by
        ext p; exact congrFun ((DirectSum.linearEquivFunOnFintype ℂ (ι₁ × ι₂) V).apply_symm_apply
          (fun q ↦ (f q).1)) p }
  rw [invEquiv.finrank_eq, Module.finrank_pi_fintype]
  have hterm (p : ι₁ × ι₂) :
      Module.finrank ℂ (ρP p).invariants = if d₁ p.1 = d₂ p.2 then 1 else 0 :=
    finrank_invariants_tprod_symPower (d₁ p.1) (d₂ p.2)
  simp_rw [hterm]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine Finset.card_bij (fun p _ ↦ d₁ p.1) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [mem_admissibleGammaDegrees_iff]
    exact ⟨TauCeti.SU2.isClebschGordanTriple_iff_exists_sub.mpr
        ⟨p.1.val, Nat.lt_succ_iff.mp p.1.2, rfl⟩,
      TauCeti.SU2.isClebschGordanTriple_iff_exists_sub.mpr
        ⟨p.2.val, Nat.lt_succ_iff.mp p.2.2, hp⟩⟩
  · intro p hp q hq heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have := le_min_iff.mp (Nat.lt_succ_iff.mp p.1.2)
    have := le_min_iff.mp (Nat.lt_succ_iff.mp q.1.2)
    have := le_min_iff.mp (Nat.lt_succ_iff.mp p.2.2)
    have := le_min_iff.mp (Nat.lt_succ_iff.mp q.2.2)
    have h2 : d₂ p.2 = d₂ q.2 := hp.symm.trans (heq.trans hq)
    exact Prod.ext (Fin.ext (by dsimp [d₁] at heq; omega)) (Fin.ext (by dsimp [d₂] at h2; omega))
  · intro dK hdK; rw [mem_admissibleGammaDegrees_iff] at hdK
    obtain ⟨i, hi_le, hi_eq⟩ := TauCeti.SU2.isClebschGordanTriple_iff_exists_sub.mp hdK.1
    obtain ⟨j, hj_le, hj_eq⟩ := TauCeti.SU2.isClebschGordanTriple_iff_exists_sub.mp hdK.2
    refine ⟨(⟨i, Nat.lt_succ_of_le hi_le⟩, ⟨j, Nat.lt_succ_of_le hj_le⟩), ?_, hi_eq.symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, d₁, d₂]; exact hi_eq.symm.trans hj_eq

/-- The rest-frame matrices `gammaMatrix ... (fun _ ↦ 0)` span `su2InvariantMatrices`. -/
theorem span_gammaMatrix_rest_eq_su2InvariantMatrices (dA dB dC dD : ℕ) :
    Submodule.span ℂ (Set.range fun k : admissibleGammaDegrees dA dB dC dD ↦
        gammaMatrix dA dB dC dD k.1 (mem_admissibleGammaDegrees_iff.mp k.2) (fun _ ↦ 0)) =
      su2InvariantMatrices dA dB dC dD := by
  have hle : Submodule.span ℂ (Set.range fun k : admissibleGammaDegrees dA dB dC dD ↦
        gammaMatrix dA dB dC dD k.1 (mem_admissibleGammaDegrees_iff.mp k.2) (fun _ ↦ 0)) ≤
      su2InvariantMatrices dA dB dC dD := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    exact gammaMatrix_rest_mem_su2InvariantMatrices (mem_admissibleGammaDegrees_iff.mp k.2)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_span_eq_card (linearIndependent_gammaMatrix_rest dA dB dC dD),
    finrank_su2InvariantMatrices, Fintype.card_coe]

/-- Every `SU(2)`-invariant matrix admits a unique expansion in the rest-frame generalized gamma
matrices (`L557–L574` of `arXiv:2304.11394v1`). -/
theorem exists_unique_su2Invariant_expansion {dA dB dC dD : ℕ}
    {M : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ}
    (hM : M ∈ su2InvariantMatrices dA dB dC dD) :
    ∃! ξ : admissibleGammaDegrees dA dB dC dD → ℂ,
      M = ∑ k : admissibleGammaDegrees dA dB dC dD,
        ξ k • gammaMatrix dA dB dC dD k.1 (mem_admissibleGammaDegrees_iff.mp k.2) (fun _ ↦ 0) := by
  let v : admissibleGammaDegrees dA dB dC dD →
      Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ :=
    fun k ↦ gammaMatrix dA dB dC dD k.1 (mem_admissibleGammaDegrees_iff.mp k.2) (fun _ ↦ 0)
  have hli := linearIndependent_gammaMatrix_rest dA dB dC dD
  have hmem : M ∈ Submodule.span ℂ (Set.range v) :=
    (span_gammaMatrix_rest_eq_su2InvariantMatrices dA dB dC dD).symm ▸ hM
  obtain ⟨ξ, hξ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  refine ⟨ξ, hξ.symm, fun ξ' hξ' ↦ funext fun k ↦ sub_eq_zero.mp ?_⟩
  have hdiff : ∑ k : admissibleGammaDegrees dA dB dC dD, (ξ' k - ξ k) • v k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]; rw [← hξ', hξ, sub_self]
  exact (Fintype.linearIndependent_iff.mp hli) (fun j ↦ ξ' j - ξ j) hdiff k


end Papers.arxiv_2304_11394
