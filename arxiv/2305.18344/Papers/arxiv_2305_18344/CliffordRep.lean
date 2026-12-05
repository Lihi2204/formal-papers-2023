/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Neg

/-!
# Clifford Algebra and `Spin(4)` Matrix Representation

This module formalizes the explicit `4 × 4` complex gamma-matrix representation of `Cl(0, 4)`,
together with its Clifford algebra homomorphism, skew-Hermiticity on `ℂ⁴`, unitary `Spin(4)`
representation via `TauCeti`'s `realCliffordSpinGroupEquivNeg`, and bivector and Dirac-row
identities.

## Main declarations

* `gammaMat`: the four `4 × 4` complex gamma matrices representing `e₁, e₂, e₃, e₄`, indexed by
  `Fin 4`.
* `cliffordAction`, `cliffordActionCLM`: the corresponding `ℂ`-linear and continuous `ℂ`-linear
  Clifford actions on `Fin 4 → ℂ`.
* `gammaMat_mul_add_gammaMat_mul`, `gammaMat_mul_self`, `gammaMat_anticomm`,
  `gammaMat_conjTranspose`: Clifford anticommutation relations and skew-Hermiticity of `gammaMat`.
* `cliffordAction_self`, `cliffordAction_anticomm`, `dotProduct_star_cliffordAction`,
  `inner_cliffordAction_left`: Clifford relations and skew-Hermiticity on `ℂ⁴`.
* `gammaMat_0_mul_1_sub_2_mul_3_mulVec`, `gammaMat_0_mul_2_add_1_mul_3_mulVec`,
  `gammaMat_0_mul_3`, `gammaMat_1_mul_2`, `bivector03_12_mulVec`, `cliffordSum_mulVec_apply_0`–`3`:
  explicit bivector actions and Dirac operator row combinations.
* `cliffordVector`, `cliffordVector_sq`: Clifford multiplication by vectors in `ℝ⁴`.
* `cliffordAlgHom`, `cliffordAlgHom_ι`, `cliffordAlgHom_ι_single`, `cliffordAlgHom_star`: the
  `ℝ`-algebra homomorphism `Cl(0, 4) →ₐ[ℝ] M₄(ℂ)` compatible with `star`.
* `spinNegRep`, `spinRep`, `cliffordVector_spinVectorAction`: the unitary representation of
  `Spin(4)` (`CliffordAlgebra.realCliffordSpinGroup 4 0`) on `ℂ⁴` and covariance with
  `CliffordAlgebra.spinVectorAction`.

## Source correspondence

Correspondence with `main.tex` (`arXiv:2305.18344v1`):
* `(\ref{repn})` (lines 243–276): `gammaMat`, `cliffordAction`, `cliffordActionCLM`,
  `cliffordAlgHom`, `spinRep`, `cliffordVector_spinVectorAction`.
* `(\ref{spin d})` and `(\ref{eqn3.4})`–`(\ref{eqn3.6})` (lines 234–240, 292–336):
  `gammaMat_0_mul_1_sub_2_mul_3_mulVec`, `gammaMat_0_mul_2_add_1_mul_3_mulVec`,
  `gammaMat_0_mul_3`, `gammaMat_1_mul_2`, `bivector03_12_mulVec`.
* `(\ref{DE1})` (lines 436–446): `cliffordSum_mulVec_apply_0` through `cliffordSum_mulVec_apply_3`.
-/

@[expose] public section

namespace Papers.arxiv_2305_18344

open CliffordAlgebra TauCeti
open scoped Matrix

/-! ### Gamma matrices and Clifford actions on `ℂ⁴` -/

/-- The `4 × 4` complex gamma matrices representing the orthonormal frame vectors `e₁, e₂, e₃, e₄`
on the complex spinor space `ℂ⁴` (`0 ↔ e₁`, `1 ↔ e₂`, `2 ↔ e₃`, `3 ↔ e₄`). -/
noncomputable def gammaMat (a : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r c : Fin 4 ↦
    match a with
    | 0 =>
      match r, c with
      | 0, 2 => 1
      | 1, 3 => 1
      | 2, 0 => -1
      | 3, 1 => -1
      | _, _ => 0
    | 1 =>
      match r, c with
      | 0, 3 => Complex.I
      | 1, 2 => Complex.I
      | 2, 1 => Complex.I
      | 3, 0 => Complex.I
      | _, _ => 0
    | 2 =>
      match r, c with
      | 0, 3 => -1
      | 1, 2 => 1
      | 2, 1 => -1
      | 3, 0 => 1
      | _, _ => 0
    | 3 =>
      match r, c with
      | 0, 2 => Complex.I
      | 1, 3 => -Complex.I
      | 2, 0 => Complex.I
      | 3, 1 => -Complex.I
      | _, _ => 0

/-- Unfolding identity for `gammaMat`. -/
theorem gammaMat_def (a : Fin 4) :
    gammaMat a = Matrix.of fun r c : Fin 4 ↦
      match a with
      | 0 =>
        match r, c with
        | 0, 2 => 1
        | 1, 3 => 1
        | 2, 0 => -1
        | 3, 1 => -1
        | _, _ => 0
      | 1 =>
        match r, c with
        | 0, 3 => Complex.I
        | 1, 2 => Complex.I
        | 2, 1 => Complex.I
        | 3, 0 => Complex.I
        | _, _ => 0
      | 2 =>
        match r, c with
        | 0, 3 => -1
        | 1, 2 => 1
        | 2, 1 => -1
        | 3, 0 => 1
        | _, _ => 0
      | 3 =>
        match r, c with
        | 0, 2 => Complex.I
        | 1, 3 => -Complex.I
        | 2, 0 => Complex.I
        | 3, 1 => -Complex.I
        | _, _ => 0 :=
  rfl

@[simp, grind =]
theorem gammaMat_apply (a r c : Fin 4) :
    gammaMat a r c =
      match a with
      | 0 =>
        match r, c with
        | 0, 2 => 1
        | 1, 3 => 1
        | 2, 0 => -1
        | 3, 1 => -1
        | _, _ => 0
      | 1 =>
        match r, c with
        | 0, 3 => Complex.I
        | 1, 2 => Complex.I
        | 2, 1 => Complex.I
        | 3, 0 => Complex.I
        | _, _ => 0
      | 2 =>
        match r, c with
        | 0, 3 => -1
        | 1, 2 => 1
        | 2, 1 => -1
        | 3, 0 => 1
        | _, _ => 0
      | 3 =>
        match r, c with
        | 0, 2 => Complex.I
        | 1, 3 => -Complex.I
        | 2, 0 => Complex.I
        | 3, 1 => -Complex.I
        | _, _ => 0 :=
  rfl

@[simp, grind =]
theorem gammaMat_0_mulVec (Φ : Fin 4 → ℂ) :
    gammaMat 0 *ᵥ Φ = ![Φ 2, Φ 3, -Φ 0, -Φ 1] := by
  ext r
  fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp, grind =]
theorem gammaMat_1_mulVec (Φ : Fin 4 → ℂ) :
    gammaMat 1 *ᵥ Φ =
      ![Complex.I * Φ 3, Complex.I * Φ 2, Complex.I * Φ 1, Complex.I * Φ 0] := by
  ext r
  fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp, grind =]
theorem gammaMat_2_mulVec (Φ : Fin 4 → ℂ) :
    gammaMat 2 *ᵥ Φ = ![-Φ 3, Φ 2, -Φ 1, Φ 0] := by
  ext r
  fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp, grind =]
theorem gammaMat_3_mulVec (Φ : Fin 4 → ℂ) :
    gammaMat 3 *ᵥ Φ =
      ![Complex.I * Φ 2, -Complex.I * Φ 3, Complex.I * Φ 0, -Complex.I * Φ 1] := by
  ext r
  fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Clifford multiplication by the `a`-th frame vector as a `ℂ`-linear map on `Fin 4 → ℂ`. -/
noncomputable def cliffordAction (a : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  Matrix.toLin' (gammaMat a)

/-- Unfolding identity for `cliffordAction`. -/
theorem cliffordAction_def (a : Fin 4) : cliffordAction a = Matrix.toLin' (gammaMat a) :=
  rfl

@[simp, grind =]
theorem cliffordAction_apply (a : Fin 4) (Φ : Fin 4 → ℂ) :
    cliffordAction a Φ = gammaMat a *ᵥ Φ :=
  rfl

/-- Clifford multiplication by the `a`-th frame vector as a continuous `ℂ`-linear map on
`Fin 4 → ℂ`. -/
noncomputable def cliffordActionCLM (a : Fin 4) : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  (cliffordAction a).toContinuousLinearMap

/-- Unfolding identity for `cliffordActionCLM`. -/
theorem cliffordActionCLM_def (a : Fin 4) :
    cliffordActionCLM a = (cliffordAction a).toContinuousLinearMap :=
  rfl

@[simp, grind =]
theorem cliffordActionCLM_toLinearMap (a : Fin 4) :
    (cliffordActionCLM a : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) = cliffordAction a :=
  rfl

@[simp, grind =]
theorem cliffordActionCLM_apply (a : Fin 4) (Φ : Fin 4 → ℂ) :
    cliffordActionCLM a Φ = gammaMat a *ᵥ Φ :=
  rfl

/-! ### Algebraic Clifford identities and skew-Hermiticity -/

/-- The Clifford anticommutation relation `γₐ γ_b + γ_b γₐ = -2 δ_{ab} I` for `gammaMat`. -/
theorem gammaMat_mul_add_gammaMat_mul (a b : Fin 4) :
    gammaMat a * gammaMat b + gammaMat b * gammaMat a =
      (if a = b then (-2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun Φ ↦ ?_
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Matrix.toLin'_apply,
    Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    ext r
    fin_cases a <;> fin_cases r <;>
      simp only [Fin.isValue, gammaMat_0_mulVec, gammaMat_1_mulVec, gammaMat_2_mulVec,
        gammaMat_3_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        neg_neg, mul_neg, neg_mul, ← mul_assoc, Complex.I_mul_I] <;> ring
  · rw [ite_eq_right hab, zero_smul]
    ext r
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | fin_cases r <;>
      simp only [Fin.isValue, gammaMat_0_mulVec, gammaMat_1_mulVec, gammaMat_2_mulVec,
        gammaMat_3_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.zero_apply,
        neg_neg, mul_neg, neg_mul, ← mul_assoc, Complex.I_mul_I] <;> ring

/-- Each gamma matrix squares to `-1`. -/
@[simp, grind =]
theorem gammaMat_mul_self (a : Fin 4) : gammaMat a * gammaMat a = -1 := by
  have h := gammaMat_mul_add_gammaMat_mul a a
  simp only [↓reduceIte, ← two_smul ℂ (gammaMat a * gammaMat a)] at h
  have h' := congrArg ((1 / 2 : ℂ) • ·) h
  simpa [smul_smul] using h'

/-- Distinct gamma matrices anticommute. -/
theorem gammaMat_anticomm {a b : Fin 4} (hab : a ≠ b) :
    gammaMat a * gammaMat b = -(gammaMat b * gammaMat a) := by
  have h := gammaMat_mul_add_gammaMat_mul a b
  rw [ite_eq_right hab, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Each gamma matrix is skew-Hermitian: `γₐᴴ = -γₐ`. -/
@[simp, grind =]
theorem gammaMat_conjTranspose (a : Fin 4) : (gammaMat a)ᴴ = -gammaMat a := by
  ext r c
  fin_cases a <;> fin_cases r <;> fin_cases c <;> simp [Matrix.conjTranspose_apply]

/-- Applying `cliffordAction a` twice negates any spinor. -/
theorem cliffordAction_self (a : Fin 4) (Φ : Fin 4 → ℂ) :
    cliffordAction a (cliffordAction a Φ) = -Φ := by
  rw [cliffordAction_apply, cliffordAction_apply, Matrix.mulVec_mulVec, gammaMat_mul_self,
    Matrix.neg_mulVec, Matrix.one_mulVec]

/-- The linear-map composition `cliffordAction a ∘ₗ cliffordAction a` equals `-id`. -/
theorem cliffordAction_comp_self (a : Fin 4) :
    cliffordAction a ∘ₗ cliffordAction a = -LinearMap.id :=
  LinearMap.ext fun Φ ↦ cliffordAction_self a Φ

/-- Distinct Clifford actions anticommute on spinors. -/
theorem cliffordAction_anticomm {a b : Fin 4} (hab : a ≠ b) (Φ : Fin 4 → ℂ) :
    cliffordAction a (cliffordAction b Φ) = -cliffordAction b (cliffordAction a Φ) := by
  rw [cliffordAction_apply, cliffordAction_apply, cliffordAction_apply, cliffordAction_apply,
    Matrix.mulVec_mulVec, gammaMat_anticomm hab, Matrix.neg_mulVec, Matrix.mulVec_mulVec]

/-- The linear-map compositions of distinct Clifford actions anticommute. -/
theorem cliffordAction_comp_anticomm {a b : Fin 4} (hab : a ≠ b) :
    cliffordAction a ∘ₗ cliffordAction b = -(cliffordAction b ∘ₗ cliffordAction a) :=
  LinearMap.ext fun Φ ↦ cliffordAction_anticomm hab Φ

/-- Applying `cliffordActionCLM a` twice negates any spinor. -/
theorem cliffordActionCLM_self (a : Fin 4) (Φ : Fin 4 → ℂ) :
    cliffordActionCLM a (cliffordActionCLM a Φ) = -Φ :=
  cliffordAction_self a Φ

/-- Distinct continuous Clifford actions anticommute on spinors. -/
theorem cliffordActionCLM_anticomm {a b : Fin 4} (hab : a ≠ b) (Φ : Fin 4 → ℂ) :
    cliffordActionCLM a (cliffordActionCLM b Φ) = -cliffordActionCLM b (cliffordActionCLM a Φ) :=
  cliffordAction_anticomm hab Φ

/-- `cliffordAction a` is skew-Hermitian with respect to the Hermitian dot product on
`Fin 4 → ℂ`. -/
theorem dotProduct_star_cliffordAction (a : Fin 4) (u v : Fin 4 → ℂ) :
    star (cliffordAction a u) ⬝ᵥ v = -(star u ⬝ᵥ cliffordAction a v) := by
  rw [cliffordAction_apply, cliffordAction_apply, Matrix.star_mulVec, gammaMat_conjTranspose,
    Matrix.vecMul_neg, neg_dotProduct, Matrix.dotProduct_mulVec]

/-- `cliffordAction a` is skew-Hermitian in the second slot of the dot product on `Fin 4 → ℂ`. -/
theorem dotProduct_cliffordAction_star (a : Fin 4) (u v : Fin 4 → ℂ) :
    cliffordAction a u ⬝ᵥ star v = -(u ⬝ᵥ star (cliffordAction a v)) := by
  rw [dotProduct_comm, dotProduct_comm u, dotProduct_star_cliffordAction, neg_neg]

/-- `cliffordAction a` is skew-Hermitian with respect to the `ℂ`-inner product on
`EuclideanSpace ℂ (Fin 4)`. -/
theorem inner_cliffordAction_left (a : Fin 4) (u v : EuclideanSpace ℂ (Fin 4)) :
    inner ℂ (WithLp.toLp 2 (cliffordAction a u.ofLp)) v =
      -inner ℂ u (WithLp.toLp 2 (cliffordAction a v.ofLp)) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_comm v.ofLp, dotProduct_star_cliffordAction, dotProduct_comm]

/-! ### Bivector matrices and Dirac row combinations -/

/-- Action of the self-dual bivector `e₁ · e₂ - e₃ · e₄` on a 4-spinor. -/
theorem gammaMat_0_mul_1_sub_2_mul_3_mulVec (Φ : Fin 4 → ℂ) :
    (gammaMat 0 * gammaMat 1 - gammaMat 2 * gammaMat 3) *ᵥ Φ =
      ![0, 0, -2 * Complex.I * Φ 3, -2 * Complex.I * Φ 2] := by
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  ext r
  fin_cases r <;> simp [gammaMat_0_mulVec, gammaMat_1_mulVec, gammaMat_2_mulVec,
    gammaMat_3_mulVec] <;> ring

/-- Action of the self-dual bivector `e₁ · e₃ + e₂ · e₄` on a 4-spinor. -/
theorem gammaMat_0_mul_2_add_1_mul_3_mulVec (Φ : Fin 4 → ℂ) :
    (gammaMat 0 * gammaMat 2 + gammaMat 1 * gammaMat 3) *ᵥ Φ =
      ![0, 0, 2 * Φ 3, -2 * Φ 2] := by
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  ext r
  fin_cases r <;>
    simp only [Fin.isValue, gammaMat_0_mulVec, gammaMat_1_mulVec, gammaMat_2_mulVec,
      gammaMat_3_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Pi.add_apply,
      neg_neg, mul_neg, neg_mul, ← mul_assoc, Complex.I_mul_I] <;> ring

/-- Explicit diagonal form of `e₁ · e₄`. -/
theorem gammaMat_0_mul_3 :
    gammaMat 0 * gammaMat 3 =
      Matrix.diagonal ![Complex.I, -Complex.I, -Complex.I, Complex.I] := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun Φ ↦ ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  ext r
  rw [Matrix.mulVec_diagonal]
  fin_cases r <;> simp [gammaMat_0_mulVec, gammaMat_3_mulVec]

/-- Explicit diagonal form of `e₂ · e₃`. -/
theorem gammaMat_1_mul_2 :
    gammaMat 1 * gammaMat 2 =
      Matrix.diagonal ![Complex.I, -Complex.I, Complex.I, -Complex.I] := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun Φ ↦ ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  ext r
  rw [Matrix.mulVec_diagonal]
  fin_cases r <;> simp [gammaMat_1_mulVec, gammaMat_2_mulVec]

/-- Spinor action of any linear combination `a (e₁ · e₄) + b (e₂ · e₃)`. -/
theorem bivector03_12_mulVec (a b : ℂ) (Φ : Fin 4 → ℂ) :
    (a • (gammaMat 0 * gammaMat 3) + b • (gammaMat 1 * gammaMat 2)) *ᵥ Φ =
      ![(a + b) * Complex.I * Φ 0, -(a + b) * Complex.I * Φ 1,
        -(a - b) * Complex.I * Φ 2, (a - b) * Complex.I * Φ 3] := by
  ext r
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    gammaMat_0_mul_3, gammaMat_1_mul_2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  fin_cases r <;> simp <;> ring

/-- Row 0 of the Clifford sum `∑ k, eₖ · vₖ`. -/
theorem cliffordSum_mulVec_apply_0 (v0 v1 v2 v3 : Fin 4 → ℂ) :
    (gammaMat 0 *ᵥ v0 + gammaMat 1 *ᵥ v1 + gammaMat 2 *ᵥ v2 + gammaMat 3 *ᵥ v3) 0 =
      v0 2 + Complex.I * v1 3 - v2 3 + Complex.I * v3 2 := by
  simp [gammaMat_0_mulVec, gammaMat_1_mulVec, gammaMat_2_mulVec, gammaMat_3_mulVec]
  ring

/-- Row 1 of the Clifford sum `∑ k, eₖ · vₖ`. -/
theorem cliffordSum_mulVec_apply_1 (v0 v1 v2 v3 : Fin 4 → ℂ) :
    (gammaMat 0 *ᵥ v0 + gammaMat 1 *ᵥ v1 + gammaMat 2 *ᵥ v2 + gammaMat 3 *ᵥ v3) 1 =
      v0 3 + Complex.I * v1 2 + v2 2 - Complex.I * v3 3 := by
  simp [gammaMat_0_mulVec, gammaMat_1_mulVec, gammaMat_2_mulVec, gammaMat_3_mulVec]
  ring

/-- Row 2 of the Clifford sum `∑ k, eₖ · vₖ`. -/
theorem cliffordSum_mulVec_apply_2 (v0 v1 v2 v3 : Fin 4 → ℂ) :
    (gammaMat 0 *ᵥ v0 + gammaMat 1 *ᵥ v1 + gammaMat 2 *ᵥ v2 + gammaMat 3 *ᵥ v3) 2 =
      -v0 0 + Complex.I * v1 1 - v2 1 + Complex.I * v3 0 := by
  simp [gammaMat_0_mulVec, gammaMat_1_mulVec, gammaMat_2_mulVec, gammaMat_3_mulVec]
  ring

/-- Row 3 of the Clifford sum `∑ k, eₖ · vₖ`. -/
theorem cliffordSum_mulVec_apply_3 (v0 v1 v2 v3 : Fin 4 → ℂ) :
    (gammaMat 0 *ᵥ v0 + gammaMat 1 *ᵥ v1 + gammaMat 2 *ᵥ v2 + gammaMat 3 *ᵥ v3) 3 =
      -v0 1 + Complex.I * v1 0 + v2 0 - Complex.I * v3 1 := by
  simp [gammaMat_0_mulVec, gammaMat_1_mulVec, gammaMat_2_mulVec, gammaMat_3_mulVec]
  ring

/-! ### Clifford algebra homomorphism and `Spin(4)` unitary representation -/

/-- Matrix representation of Clifford multiplication by a real vector `v : Fin 4 → ℝ`. -/
noncomputable def cliffordVector (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ a : Fin 4, (v a : ℂ) • gammaMat a

/-- Unfolding identity for `cliffordVector`. -/
theorem cliffordVector_def (v : Fin 4 → ℝ) :
    cliffordVector v = ∑ a : Fin 4, (v a : ℂ) • gammaMat a :=
  rfl

@[simp, grind =]
theorem cliffordVector_zero : cliffordVector 0 = 0 := by
  simp [cliffordVector_def]

@[simp, grind =]
theorem cliffordVector_add (u v : Fin 4 → ℝ) :
    cliffordVector (u + v) = cliffordVector u + cliffordVector v := by
  simp [cliffordVector_def, add_smul, Finset.sum_add_distrib]

@[simp, grind =]
theorem cliffordVector_smul (r : ℝ) (v : Fin 4 → ℝ) :
    cliffordVector (r • v) = (r : ℂ) • cliffordVector v := by
  simp [cliffordVector_def, Finset.smul_sum, mul_smul]

@[simp, grind =]
theorem cliffordVector_single (a : Fin 4) (r : ℝ) :
    cliffordVector (Pi.single a r) = (r : ℂ) • gammaMat a := by
  rw [cliffordVector_def, Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [Pi.single_eq_of_ne hba]
  · simp

/-- `cliffordVector v` is skew-Hermitian for every real vector `v : Fin 4 → ℝ`. -/
@[simp, grind =]
theorem cliffordVector_conjTranspose (v : Fin 4 → ℝ) :
    (cliffordVector v)ᴴ = -cliffordVector v := by
  rw [cliffordVector_def]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, gammaMat_conjTranspose, smul_neg, Finset.sum_neg_distrib]

/-- For every `v : Fin 4 → ℝ`, `cliffordVector v` squares to `(realCliffordForm 0 4 v : ℂ) • 1`. -/
theorem cliffordVector_sq (v : Fin 4 → ℝ) :
    cliffordVector v * cliffordVector v =
      (TauCeti.realCliffordForm 0 4 v : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [cliffordVector_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsum :
      (∑ a : Fin 4, ∑ b : Fin 4, ((v a : ℂ) * (v b : ℂ)) • (gammaMat a * gammaMat b)) =
        ∑ a : Fin 4, ((v a : ℂ) * (v a : ℂ)) • (-1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    simp only [Fin.sum_univ_four]
    have h01 := gammaMat_anticomm (by decide : (0 : Fin 4) ≠ 1)
    have h02 := gammaMat_anticomm (by decide : (0 : Fin 4) ≠ 2)
    have h03 := gammaMat_anticomm (by decide : (0 : Fin 4) ≠ 3)
    have h12 := gammaMat_anticomm (by decide : (1 : Fin 4) ≠ 2)
    have h13 := gammaMat_anticomm (by decide : (1 : Fin 4) ≠ 3)
    have h23 := gammaMat_anticomm (by decide : (2 : Fin 4) ≠ 3)
    simp only [gammaMat_mul_self, h01, h02, h03, h12, h13, h23, smul_neg]
    module
  rw [hsum, realCliffordForm_apply]
  have hwt : ∀ i : Fin 4, realCliffordWeight 0 4 i = -1 := fun i ↦
    realCliffordWeight_of_le (Nat.zero_le i.1)
  simp only [hwt, neg_one_mul, Finset.sum_neg_distrib, Complex.ofReal_neg, Complex.ofReal_sum,
    Complex.ofReal_mul, neg_smul, smul_neg, Finset.sum_smul]

/-- `cliffordVector` bundled as an `ℝ`-linear map into `M₄(ℂ)`. -/
noncomputable def cliffordVectorLinear :
    (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun := cliffordVector
  map_add' := cliffordVector_add
  map_smul' r v := by simp

@[simp, grind =]
theorem cliffordVectorLinear_apply (v : Fin 4 → ℝ) :
    cliffordVectorLinear v = cliffordVector v :=
  rfl

/-- Compatibility of `cliffordVectorLinear` with the Clifford quadratic condition. -/
theorem cliffordVectorLinear_sq (v : Fin 4 → ℝ) :
    cliffordVectorLinear v * cliffordVectorLinear v =
      algebraMap ℝ (Matrix (Fin 4) (Fin 4) ℂ) (TauCeti.realCliffordForm 0 4 v) := by
  rw [cliffordVectorLinear_apply, cliffordVector_sq, Algebra.algebraMap_eq_smul_one]
  rfl

/-- The `ℝ`-algebra homomorphism `Cl(realCliffordForm 0 4) →ₐ[ℝ] M₄(ℂ)` lifting
`cliffordVector`. -/
noncomputable def cliffordAlgHom :
    CliffordAlgebra (TauCeti.realCliffordForm 0 4) →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  CliffordAlgebra.lift (TauCeti.realCliffordForm 0 4)
    ⟨cliffordVectorLinear, cliffordVectorLinear_sq⟩

/-- Unfolding identity for `cliffordAlgHom`. -/
theorem cliffordAlgHom_def :
    cliffordAlgHom =
      CliffordAlgebra.lift (TauCeti.realCliffordForm 0 4)
        ⟨cliffordVectorLinear, cliffordVectorLinear_sq⟩ :=
  rfl

/-- Evaluating `cliffordAlgHom` on a Clifford generator recovers `cliffordVector`. -/
@[simp, grind =]
theorem cliffordAlgHom_ι (v : Fin 4 → ℝ) :
    cliffordAlgHom (CliffordAlgebra.ι (TauCeti.realCliffordForm 0 4) v) = cliffordVector v :=
  CliffordAlgebra.lift_ι_apply _ _ v

/-- Evaluating `cliffordAlgHom` on the `a`-th coordinate generator recovers `gammaMat a`. -/
theorem cliffordAlgHom_ι_single (a : Fin 4) :
    cliffordAlgHom (CliffordAlgebra.ι (TauCeti.realCliffordForm 0 4) (Pi.single a 1)) =
      gammaMat a := by
  rw [cliffordAlgHom_ι, cliffordVector_single, Complex.ofReal_one, one_smul]

/-- `cliffordAlgHom` intertwines Clifford `star` (`reverse ∘ involute`) with matrix conjugate
transpose. -/
@[simp, grind =]
theorem cliffordAlgHom_star (x : CliffordAlgebra (TauCeti.realCliffordForm 0 4)) :
    cliffordAlgHom (star x) = (cliffordAlgHom x)ᴴ := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
      rw [CliffordAlgebra.star_algebraMap, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      simp [Matrix.conjTranspose_smul]
  | ι v =>
      rw [CliffordAlgebra.star_ι, map_neg, cliffordAlgHom_ι, cliffordVector_conjTranspose]
  | mul x y hx hy =>
      rw [star_mul, map_mul, hx, hy, map_mul, Matrix.conjTranspose_mul]
  | add x y hx hy =>
      rw [star_add, map_add, hx, hy, map_add, Matrix.conjTranspose_add]

/-- `cliffordAlgHom` sends `CliffordAlgebra.reverse (CliffordAlgebra.involute x)` to the matrix
conjugate transpose `(cliffordAlgHom x)ᴴ`. -/
theorem cliffordAlgHom_reverse_involute (x : CliffordAlgebra (TauCeti.realCliffordForm 0 4)) :
    cliffordAlgHom (CliffordAlgebra.reverse (CliffordAlgebra.involute x)) =
      (cliffordAlgHom x)ᴴ := by
  rw [← CliffordAlgebra.star_def, cliffordAlgHom_star]

/-- Every element of `spinGroup (realCliffordForm 0 4)` maps under `cliffordAlgHom` into
`Matrix.unitaryGroup (Fin 4) ℂ`. -/
theorem cliffordAlgHom_mem_unitaryGroup (s : spinGroup (TauCeti.realCliffordForm 0 4)) :
    cliffordAlgHom (s : CliffordAlgebra (TauCeti.realCliffordForm 0 4)) ∈
      Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change cliffordAlgHom (s : CliffordAlgebra (TauCeti.realCliffordForm 0 4)) *
      (cliffordAlgHom (s : CliffordAlgebra (TauCeti.realCliffordForm 0 4)))ᴴ = 1
  rw [← cliffordAlgHom_star, ← map_mul, spinGroup.mul_star_self_of_mem s.2, map_one]

/-- The unitary representation `spinGroup (realCliffordForm 0 4) →* Matrix.unitaryGroup (Fin 4) ℂ`
obtained by restricting `cliffordAlgHom`. -/
noncomputable def spinNegRep :
    spinGroup (TauCeti.realCliffordForm 0 4) →* Matrix.unitaryGroup (Fin 4) ℂ where
  toFun s := ⟨cliffordAlgHom (s : CliffordAlgebra (TauCeti.realCliffordForm 0 4)),
    cliffordAlgHom_mem_unitaryGroup s⟩
  map_one' := Subtype.ext (map_one cliffordAlgHom)
  map_mul' _ _ := Subtype.ext (map_mul cliffordAlgHom _ _)

/-- Underlying matrix of `spinNegRep s`. -/
@[simp, grind =]
theorem coe_spinNegRep_apply (s : spinGroup (TauCeti.realCliffordForm 0 4)) :
    (spinNegRep s : Matrix (Fin 4) (Fin 4) ℂ) =
      cliffordAlgHom (s : CliffordAlgebra (TauCeti.realCliffordForm 0 4)) :=
  rfl

/-- The unitary representation of `Spin(4)` (`CliffordAlgebra.realCliffordSpinGroup 4 0`) on `ℂ⁴`,
defined by composing `spinNegRep` with `CliffordAlgebra.realCliffordSpinGroupEquivNeg 4 0`. -/
noncomputable def spinRep :
    CliffordAlgebra.realCliffordSpinGroup 4 0 →* Matrix.unitaryGroup (Fin 4) ℂ :=
  spinNegRep.comp (CliffordAlgebra.realCliffordSpinGroupEquivNeg 4 0).toMonoidHom

/-- Unfolding identity for `spinRep`. -/
theorem spinRep_def :
    spinRep = spinNegRep.comp (CliffordAlgebra.realCliffordSpinGroupEquivNeg 4 0).toMonoidHom :=
  rfl

@[simp, grind =]
theorem spinRep_apply (s : CliffordAlgebra.realCliffordSpinGroup 4 0) :
    spinRep s = spinNegRep (CliffordAlgebra.realCliffordSpinGroupEquivNeg 4 0 s) :=
  rfl

/-- Underlying matrix of `spinRep s` in terms of `TauCeti.CliffordAlgebra.realCliffordEvenToNeg`. -/
theorem coe_spinRep_apply (s : CliffordAlgebra.realCliffordSpinGroup 4 0) :
    (spinRep s : Matrix (Fin 4) (Fin 4) ℂ) =
      cliffordAlgHom
        (TauCeti.CliffordAlgebra.realCliffordEvenToNeg 4 0
          (CliffordAlgebra.spinGroupToEven (TauCeti.realCliffordForm 4 0) s)) := by
  rw [spinRep_apply, coe_spinNegRep_apply,
    CliffordAlgebra.coe_realCliffordSpinGroupEquivNeg_apply]

/-- `spinRep` sends the central element `-1` of `Spin(4)` to `-1`. -/
theorem spinRep_negOne :
    spinRep (spinGroup.negOne (TauCeti.realCliffordForm 4 0)
        (TauCeti.nondegenerate_realCliffordForm 4 0).ne_zero) = -1 := by
  apply Subtype.ext
  rw [Unitary.coe_neg, OneMemClass.coe_one, spinRep_apply,
    CliffordAlgebra.realCliffordSpinGroupEquivNeg_negOne, coe_spinNegRep_apply,
    spinGroup.coe_negOne, map_neg, map_one]

/-- Covariance of `cliffordVector` under `spinNegRep` and `spinVectorAction` on signature
`(0, 4)`. -/
theorem cliffordVector_spinNegVectorAction (s : spinGroup (TauCeti.realCliffordForm 0 4))
    (v : Fin 4 → ℝ) :
    cliffordVector (CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm 0 4) s v) =
      (spinNegRep s : Matrix (Fin 4) (Fin 4) ℂ) * cliffordVector v *
        (spinNegRep s : Matrix (Fin 4) (Fin 4) ℂ)ᴴ := by
  rw [← cliffordAlgHom_ι, CliffordAlgebra.ι_spinVectorAction_apply, map_mul, map_mul,
    cliffordAlgHom_ι, cliffordAlgHom_star, coe_spinNegRep_apply]

private theorem realCliffordFormNegIsometry_four_zero_apply (v : Fin 4 → ℝ) :
    TauCeti.realCliffordFormNegIsometry 4 0 v = v := by
  ext i
  rw [TauCeti.realCliffordFormNegIsometry_apply]
  congr 1
  ext
  simpa using congrArg Fin.val (finAddFlip_apply_natAdd i 0)

/-- Covariance of `cliffordVector` under the `Spin(4)` representation `spinRep` and
`CliffordAlgebra.spinVectorAction`. -/
theorem cliffordVector_spinVectorAction (s : CliffordAlgebra.realCliffordSpinGroup 4 0)
    (v : Fin 4 → ℝ) :
    cliffordVector (CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm 4 0) s v) =
      (spinRep s : Matrix (Fin 4) (Fin 4) ℂ) * cliffordVector v *
        (spinRep s : Matrix (Fin 4) (Fin 4) ℂ)ᴴ := by
  have hact := CliffordAlgebra.spinVectorAction_realCliffordSpinGroupEquivNeg 4 0 s v
  rw [realCliffordFormNegIsometry_four_zero_apply,
    realCliffordFormNegIsometry_four_zero_apply] at hact
  rw [← hact, cliffordVector_spinNegVectorAction]
  rfl

end Papers.arxiv_2305_18344
