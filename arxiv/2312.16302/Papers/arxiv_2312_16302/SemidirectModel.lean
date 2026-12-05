/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bonorino, Giovanni Nunes, Álvaro
   Ramos, Jaime Ripoll, Lisandra Sauer, Miriam Telichevesky, "On the non-parabolicity of
   $Sol_3$", arXiv:2312.16302, https://arxiv.org/abs/2312.16302. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.MetricLieGroup.SemidirectProduct
public import TauCeti.Geometry.Manifold.Riemannian.Sol.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Semidirect-Product Models of `Sol_3`

This module formalizes the semidirect-product models `ℝ² ⋊_{A(a)} ℝ` (`TauCeti.SemidirectR2R`)
from Section 2 of Bonorino–Nunes–Ramos–Ripoll–Sauer–Telichevesky (`arXiv:2312.16302`), using only
standard Lean axioms:

* `solMatrix`, `meeksPerezMatrix`: the upper-triangular family `A(a) = !![1, a; 0, -1]` (Eq. (3))
  and Meeks–Pérez's matrices `B(c₁) = !![0, c₁; c₁⁻¹, 0]` (Remark 1).
* `expOp_solMatrix_eq`, `expOp_solMatrix_apply_zero`, `expOp_solMatrix_apply_one`: closed-form
  exponential `exp(z • A(a)) = !![exp z, a * sinh z; 0, exp (-z)]`.
* `solMatrix_mul_x`, `solMatrix_mul_y`, `solMatrix_mul_z`,
  `solMatrix_mulInvariantVectorField_{zero,one,two}`, `solMatrix_inner_coord`: coordinate group
  law, left-invariant orthonormal frame `(E₁, E₂, E₃)` (Definition 1), and exact canonical
  left-invariant metric on `SemidirectR2R (solMatrix a)`.
* `meeksPerezOrthMatrix`, `meeksPerez_orthConj_solMatrix`, `semidirect_meeksPerez_iso`,
  `semidirect_meeksPerez_iso_mul`: orthogonal congruence `O B(c₁) Oᵀ = A((c₁² - 1) / c₁)` and the
  induced isometric Lie group isomorphism (Remark 1).
* `semidirectZero_iso_tauCetiSol`, `semidirectZero_iso_tauCetiSol_mul`: isometric Lie group
  isomorphism between `SemidirectR2R (solMatrix 0)` and `TauCeti.Sol`.
* `solMatrix_offDiag_not_polynomial`, `solMatrix_printedMetric_ne_actual`,
  `solMatrix_printedMetric_not_posDef`: counterexamples to the two typographical misstatements in
  the general `a > 0` display of `sol.tex`.
-/

public section

open Bundle Manifold
open scoped ContDiff Matrix InnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_16302

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "J3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

/-! ### Chart transport helpers on `TauCeti.SemidirectR2R` -/

/-- A map `f : SemidirectR2R B → SemidirectR2R A` whose coordinate expression in `toVec` is smooth
(`C^∞`) is smooth as a map of manifolds. -/
theorem contMDiff_semidirect_of_toVec {A B : Matrix (Fin 2) (Fin 2) ℝ}
    {f : TauCeti.SemidirectR2R B → TauCeti.SemidirectR2R A} {g : E3 → E3}
    (hf : f = (TauCeti.SemidirectR2R.toVec A).symm ∘ g ∘ TauCeti.SemidirectR2R.toVec B)
    (hg : ContDiff ℝ ∞ g) :
    ContMDiff J3 J3 ∞ f := by
  have hfeq : f = (TauCeti.SemidirectR2R.toVecDiffeomorph A).symm ∘ g ∘
      TauCeti.SemidirectR2R.toVecDiffeomorph B := by
    rw [hf, TauCeti.SemidirectR2R.coe_toVecDiffeomorph,
      TauCeti.SemidirectR2R.coe_toVecDiffeomorph_symm]
  rw [hfeq]
  exact (((TauCeti.SemidirectR2R.toVecDiffeomorph A).symm.contMDiff).comp
    hg.contMDiff).comp (TauCeti.SemidirectR2R.toVecDiffeomorph B).contMDiff

/-- The manifold differential of `f = (toVec A).symm ∘ g ∘ toVec B` at `p`, viewed in the model
space `E3`, agrees with the Fréchet derivative of `g` at `toVec B p`. -/
theorem tangentSpaceCastModel_mfderiv_semidirect_of_hasFDerivAt
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    {f : TauCeti.SemidirectR2R B → TauCeti.SemidirectR2R A} {g : E3 → E3}
    {L : E3 →L[ℝ] E3} {p : TauCeti.SemidirectR2R B}
    (hf : f = (TauCeti.SemidirectR2R.toVec A).symm ∘ g ∘ TauCeti.SemidirectR2R.toVec B)
    (hL : HasFDerivAt g L (TauCeti.SemidirectR2R.toVec B p))
    (v : TangentSpace J3 p) :
    tangentSpaceCastModel J3 (f p) (mfderiv J3 J3 f p v) =
      L (tangentSpaceCastModel J3 p v) := by
  have hfeq : f = (TauCeti.SemidirectR2R.toVecDiffeomorph A).symm ∘ (g ∘
      TauCeti.SemidirectR2R.toVecDiffeomorph B) := by
    rw [hf, TauCeti.SemidirectR2R.coe_toVecDiffeomorph,
      TauCeti.SemidirectR2R.coe_toVecDiffeomorph_symm]
  have hmd_toVec : MDifferentiableAt J3 J3 (TauCeti.SemidirectR2R.toVecDiffeomorph B) p :=
    (TauCeti.SemidirectR2R.toVecDiffeomorph B).mdifferentiable (by simp) p
  have hmd_g : MDifferentiableAt J3 J3 g (TauCeti.SemidirectR2R.toVecDiffeomorph B p) := by
    rw [TauCeti.SemidirectR2R.coe_toVecDiffeomorph]
    exact hL.hasMFDerivAt.mdifferentiableAt
  have hmd_symm : MDifferentiableAt J3 J3 (TauCeti.SemidirectR2R.toVecDiffeomorph A).symm
      (g (TauCeti.SemidirectR2R.toVecDiffeomorph B p)) :=
    (TauCeti.SemidirectR2R.toVecDiffeomorph A).symm.mdifferentiable (by simp) _
  have h1 := mfderiv_comp_apply p hmd_symm (hmd_g.comp p hmd_toVec) v
  have h2 := mfderiv_comp_apply p hmd_g hmd_toVec v
  have h3 : mfderiv J3 J3 g (TauCeti.SemidirectR2R.toVecDiffeomorph B p) = L := by
    rw [TauCeti.SemidirectR2R.coe_toVecDiffeomorph]
    exact hL.hasMFDerivAt.mfderiv
  rw [hfeq]
  dsimp only [Function.comp_apply]
  rw [h1, h2, h3, TauCeti.SemidirectR2R.mfderiv_toVecDiffeomorph]
  exact TauCeti.SemidirectR2R.tangentSpaceCastModel_mfderiv_toVecDiffeomorph_symm _ _

private lemma toVec_eq_horiz_add_vert {A : Matrix (Fin 2) (Fin 2) ℝ}
    (p : TauCeti.SemidirectR2R A) :
    TauCeti.SemidirectR2R.toVec A p =
      TauCeti.SemidirectR2R.horizEmbedCLM p.horiz + TauCeti.SemidirectR2R.vertEmbedCLM p.vert := by
  rw [← TauCeti.SemidirectR2R.toVec_mkHorizVert, TauCeti.SemidirectR2R.mkHorizVert_horiz_vert]

private lemma horizCLM_toVec {A : Matrix (Fin 2) (Fin 2) ℝ} (p : TauCeti.SemidirectR2R A) :
    TauCeti.SemidirectR2R.horizCLM (TauCeti.SemidirectR2R.toVec A p) = p.horiz := by
  rw [toVec_eq_horiz_add_vert]; simp

private lemma toVec_apply_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (p : TauCeti.SemidirectR2R A) :
    (TauCeti.SemidirectR2R.toVec A p) 0 = p.x := by
  rw [toVec_eq_horiz_add_vert]; simp [TauCeti.SemidirectR2R.horiz_apply_zero]

private lemma toVec_apply_one {A : Matrix (Fin 2) (Fin 2) ℝ} (p : TauCeti.SemidirectR2R A) :
    (TauCeti.SemidirectR2R.toVec A p) 1 = p.y := by
  rw [toVec_eq_horiz_add_vert]; simp [TauCeti.SemidirectR2R.horiz_apply_one]

private lemma toVec_apply_two {A : Matrix (Fin 2) (Fin 2) ℝ} (p : TauCeti.SemidirectR2R A) :
    (TauCeti.SemidirectR2R.toVec A p) 2 = p.vert := by
  rw [toVec_eq_horiz_add_vert]; simp

/-! ### Matrices `A(a)` and `B(c₁)` and the closed-form exponential `exp(z • A(a))` -/

/-- The upper-triangular `2 × 2` generator matrix `A(a) = !![1, a; 0, -1]` for the semidirect
product `ℝ² ⋊_A ℝ`. -/
def solMatrix (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, a; 0, -1]

/-- Definitional formula for `solMatrix`. -/
theorem solMatrix_def (a : ℝ) : solMatrix a = !![1, a; 0, -1] := by rfl

/-- The `(0, 0)` entry of `solMatrix a` is `1`. -/
@[simp] theorem solMatrix_zero_zero (a : ℝ) : solMatrix a 0 0 = 1 := by simp [solMatrix]

/-- The `(0, 1)` entry of `solMatrix a` is `a`. -/
@[simp] theorem solMatrix_zero_one (a : ℝ) : solMatrix a 0 1 = a := by simp [solMatrix]

/-- The `(1, 0)` entry of `solMatrix a` is `0`. -/
@[simp] theorem solMatrix_one_zero (a : ℝ) : solMatrix a 1 0 = 0 := by simp [solMatrix]

/-- The `(1, 1)` entry of `solMatrix a` is `-1`. -/
@[simp] theorem solMatrix_one_one (a : ℝ) : solMatrix a 1 1 = -1 := by simp [solMatrix]

/-- The anti-diagonal generator matrix `B(c₁) = !![0, c₁; c₁⁻¹, 0]` from Meeks–Pérez. -/
def meeksPerezMatrix (c₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, c₁; c₁⁻¹, 0]

/-- Definitional formula for `meeksPerezMatrix`. -/
theorem meeksPerezMatrix_def (c₁ : ℝ) : meeksPerezMatrix c₁ = !![0, c₁; c₁⁻¹, 0] := by rfl

/-- The `(0, 0)` entry of `meeksPerezMatrix c₁` is `0`. -/
@[simp] theorem meeksPerezMatrix_zero_zero (c₁ : ℝ) : meeksPerezMatrix c₁ 0 0 = 0 := by
  simp [meeksPerezMatrix]

/-- The `(0, 1)` entry of `meeksPerezMatrix c₁` is `c₁`. -/
@[simp] theorem meeksPerezMatrix_zero_one (c₁ : ℝ) : meeksPerezMatrix c₁ 0 1 = c₁ := by
  simp [meeksPerezMatrix]

/-- The `(1, 0)` entry of `meeksPerezMatrix c₁` is `c₁⁻¹`. -/
@[simp] theorem meeksPerezMatrix_one_zero (c₁ : ℝ) : meeksPerezMatrix c₁ 1 0 = c₁⁻¹ := by
  simp [meeksPerezMatrix]

/-- The `(1, 1)` entry of `meeksPerezMatrix c₁` is `0`. -/
@[simp] theorem meeksPerezMatrix_one_one (c₁ : ℝ) : meeksPerezMatrix c₁ 1 1 = 0 := by
  simp [meeksPerezMatrix]

/-- `A(a)` is an involution: `A(a)² = I` for every `a : ℝ`. -/
theorem solMatrix_sq (a : ℝ) : solMatrix a * solMatrix a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `A(a)` is traceless (so `ℝ² ⋊_{A(a)} ℝ` is unimodular). -/
theorem solMatrix_trace (a : ℝ) : Matrix.trace (solMatrix a) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- `A(a)` has determinant `-1`. -/
theorem solMatrix_det (a : ℝ) : Matrix.det (solMatrix a) = -1 := by
  simp [Matrix.det_fin_two]

/-- The induced linear operator `Aop (solMatrix a)` on `ℝ²` satisfies `(Aop (solMatrix a))² = 1`. -/
theorem Aop_solMatrix_sq (a : ℝ) :
    TauCeti.SemidirectR2R.Aop (solMatrix a) * TauCeti.SemidirectR2R.Aop (solMatrix a) = 1 := by
  ext u i
  change TauCeti.SemidirectR2R.Aop (solMatrix a) (TauCeti.SemidirectR2R.Aop (solMatrix a) u) i = u i
  fin_cases i <;> simp [TauCeti.SemidirectR2R.Aop_apply, Fin.sum_univ_two]

private theorem expOp_eq_cosh_add_sinh_of_sq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : TauCeti.SemidirectR2R.Aop M * TauCeti.SemidirectR2R.Aop M = 1) (z : ℝ) :
    TauCeti.SemidirectR2R.expOp M z =
      Real.cosh z • (1 : E2 →L[ℝ] E2) + Real.sinh z • TauCeti.SemidirectR2R.Aop M := by
  let A := TauCeti.SemidirectR2R.Aop M
  let c : ℝ → E2 →L[ℝ] E2 := fun t ↦ Real.cosh t • (1 : E2 →L[ℝ] E2) + Real.sinh t • A
  let g : ℝ → E2 →L[ℝ] E2 := fun t ↦ TauCeti.SemidirectR2R.expOp M (-t) * c t
  have hc_deriv : ∀ t : ℝ, HasDerivAt c (c t * A) t := fun t ↦ by
    have h1 := (Real.hasDerivAt_cosh t).smul_const (1 : E2 →L[ℝ] E2)
    have h2 := (Real.hasDerivAt_sinh t).smul_const A
    convert h1.add h2 using 1
    simp only [c, A, add_mul, smul_mul_assoc, one_mul, hM, add_comm]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ TauCeti.SemidirectR2R.expOp M (-s))
        ((-1 : ℝ) • (TauCeti.SemidirectR2R.expOp M (-t) * A)) t :=
      (TauCeti.SemidirectR2R.hasDerivAt_expOp M (-t)).scomp t (hasDerivAt_id t).neg
    convert hexp.mul (hc_deriv t) using 1
    have hAc : c t * A = A * c t := by
      simp only [c, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [hAc, neg_one_smul, neg_mul, mul_assoc, neg_add_cancel]
  have hg_const : TauCeti.SemidirectR2R.expOp M (-z) * c z = 1 := by
    simpa [g, c] using is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
      (fun t ↦ (hg_deriv t).deriv) z 0
  calc
    TauCeti.SemidirectR2R.expOp M z
      = TauCeti.SemidirectR2R.expOp M z * (TauCeti.SemidirectR2R.expOp M (-z) * c z) := by
        rw [hg_const, mul_one]
    _ = (TauCeti.SemidirectR2R.expOp M z * TauCeti.SemidirectR2R.expOp M (-z)) * c z := by
        rw [mul_assoc]
    _ = c z := by rw [TauCeti.SemidirectR2R.expOp_mul_neg, one_mul]

/-- Because `A(a)² = I`, the one-parameter exponential group `exp(z • A(a))` equals
`cosh(z) I + sinh(z) A(a)`. -/
theorem expOp_solMatrix_eq (a z : ℝ) :
    TauCeti.SemidirectR2R.expOp (solMatrix a) z =
      Real.cosh z • (1 : E2 →L[ℝ] E2) + Real.sinh z • TauCeti.SemidirectR2R.Aop (solMatrix a) :=
  expOp_eq_cosh_add_sinh_of_sq (Aop_solMatrix_sq a) z

/-- First coordinate of `exp(z • A(a)) u`: `exp(z) * u₀ + a * sinh(z) * u₁`. -/
@[simp] theorem expOp_solMatrix_apply_zero (a z : ℝ) (u : E2) :
    TauCeti.SemidirectR2R.expOp (solMatrix a) z u 0 =
      Real.exp z * u 0 + a * Real.sinh z * u 1 := by
  rw [expOp_solMatrix_eq]
  have hcs : Real.cosh z + Real.sinh z = Real.exp z := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, TauCeti.SemidirectR2R.Aop_apply_zero, solMatrix_zero_zero,
    solMatrix_zero_one, one_mul]
  linear_combination u 0 * hcs

/-- Second coordinate of `exp(z • A(a)) u`: `exp(-z) * u₁`. -/
@[simp] theorem expOp_solMatrix_apply_one (a z : ℝ) (u : E2) :
    TauCeti.SemidirectR2R.expOp (solMatrix a) z u 1 = Real.exp (-z) * u 1 := by
  rw [expOp_solMatrix_eq]
  have hcs : Real.cosh z - Real.sinh z = Real.exp (-z) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, TauCeti.SemidirectR2R.Aop_apply_one, solMatrix_one_zero,
    solMatrix_one_one, zero_mul, neg_one_mul, zero_add]
  linear_combination u 1 * hcs

/-! ### Coordinate multiplication, left-invariant frame, and metric on `ℝ² ⋊_{A(a)} ℝ` -/

/-- First coordinate of multiplication in `SemidirectR2R (solMatrix a)`. -/
theorem solMatrix_mul_x {a : ℝ} (p q : TauCeti.SemidirectR2R (solMatrix a)) :
    (p * q).x = p.x + Real.exp p.z * q.x + a * Real.sinh p.z * q.y := by
  rw [← TauCeti.SemidirectR2R.horiz_apply_zero, TauCeti.SemidirectR2R.horiz_mul]
  simp only [PiLp.add_apply, TauCeti.SemidirectR2R.horiz_apply_zero,
    TauCeti.SemidirectR2R.horiz_apply_one, TauCeti.SemidirectR2R.vert_eq_z,
    expOp_solMatrix_apply_zero]
  ring

/-- Second coordinate of multiplication in `SemidirectR2R (solMatrix a)`. -/
theorem solMatrix_mul_y {a : ℝ} (p q : TauCeti.SemidirectR2R (solMatrix a)) :
    (p * q).y = p.y + Real.exp (-p.z) * q.y := by
  rw [← TauCeti.SemidirectR2R.horiz_apply_one, TauCeti.SemidirectR2R.horiz_mul]
  simp [TauCeti.SemidirectR2R.vert_eq_z]

/-- Third coordinate of multiplication in `SemidirectR2R (solMatrix a)`. -/
theorem solMatrix_mul_z {a : ℝ} (p q : TauCeti.SemidirectR2R (solMatrix a)) :
    (p * q).z = p.z + q.z :=
  TauCeti.SemidirectR2R.z_mul p q

/-- Coordinate formula for the first left-invariant basis vector field `E₁ = e^z ∂_x` on
`SemidirectR2R (solMatrix a)`. -/
theorem solMatrix_mulInvariantVectorField_zero (a : ℝ)
    (p : TauCeti.SemidirectR2R (solMatrix a)) :
    tangentSpaceCastModel J3 p
        (mulInvariantVectorField (TauCeti.SemidirectR2R.stdBasis (solMatrix a) 0) p) =
      WithLp.toLp 2 ![Real.exp p.z, 0, 0] := by
  rw [TauCeti.SemidirectR2R.tangentSpaceCastModel_mulInvariantVectorField]
  ext i; fin_cases i <;> simp [TauCeti.SemidirectR2R.vert_eq_z]

/-- Coordinate formula for the second left-invariant basis vector field
`E₂ = a sinh(z) ∂_x + e^{-z} ∂_y` on `SemidirectR2R (solMatrix a)`. -/
theorem solMatrix_mulInvariantVectorField_one (a : ℝ)
    (p : TauCeti.SemidirectR2R (solMatrix a)) :
    tangentSpaceCastModel J3 p
        (mulInvariantVectorField (TauCeti.SemidirectR2R.stdBasis (solMatrix a) 1) p) =
      WithLp.toLp 2 ![a * Real.sinh p.z, Real.exp (-p.z), 0] := by
  rw [TauCeti.SemidirectR2R.tangentSpaceCastModel_mulInvariantVectorField]
  ext i; fin_cases i <;> simp [TauCeti.SemidirectR2R.vert_eq_z]

/-- Coordinate formula for the third left-invariant basis vector field `E₃ = ∂_z` on
`SemidirectR2R (solMatrix a)`. -/
theorem solMatrix_mulInvariantVectorField_two (a : ℝ)
    (p : TauCeti.SemidirectR2R (solMatrix a)) :
    tangentSpaceCastModel J3 p
        (mulInvariantVectorField (TauCeti.SemidirectR2R.stdBasis (solMatrix a) 2) p) =
      WithLp.toLp 2 ![0, 0, 1] := by
  rw [TauCeti.SemidirectR2R.tangentSpaceCastModel_mulInvariantVectorField]
  ext i; fin_cases i <;> simp

/-- Exact coordinate formula for the canonical left-invariant Riemannian inner product on
`SemidirectR2R (solMatrix a)`:
`ds² = e^{-2z} dx² + ((a sinh z)² + e^{2z}) dy² + dz² - 2 a e^{-z} sinh(z) dx dy`. -/
theorem solMatrix_inner_coord (a : ℝ) (p : TauCeti.SemidirectR2R (solMatrix a))
    (v w : TangentSpace J3 p) :
    let vm := tangentSpaceCastModel J3 p v
    let wm := tangentSpaceCastModel J3 p w
    inner ℝ v w =
      Real.exp (-2 * p.z) * vm 0 * wm 0 +
        ((a * Real.sinh p.z) ^ 2 + Real.exp (2 * p.z)) * vm 1 * wm 1 +
        vm 2 * wm 2 -
        a * Real.exp (-p.z) * Real.sinh p.z * (vm 0 * wm 1 + vm 1 * wm 0) := by
  dsimp only
  rw [TauCeti.SemidirectR2R.inner_apply]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    TauCeti.SemidirectR2R.horizCLM_apply, TauCeti.SemidirectR2R.vertCLM_apply,
    Fin.castSucc_zero, Fin.castSucc_one, expOp_solMatrix_apply_zero, expOp_solMatrix_apply_one,
    TauCeti.SemidirectR2R.vert_eq_z, Real.sinh_neg, neg_neg]
  have hexp_neg2 : Real.exp (-p.z) * Real.exp (-p.z) = Real.exp (-2 * p.z) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_pos2 : Real.exp p.z * Real.exp p.z = Real.exp (2 * p.z) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination
    (tangentSpaceCastModel J3 p v 0 * tangentSpaceCastModel J3 p w 0) * hexp_neg2 +
      (tangentSpaceCastModel J3 p v 1 * tangentSpaceCastModel J3 p w 1) * hexp_pos2

/-! ### Meeks–Pérez orthogonal conjugation `O B(c₁) Oᵀ = A(a)` -/

/-- Orthogonal matrix `O = (c₁² + 1)^{-1/2} !![c₁, 1; -1, c₁] ∈ SO(2)` conjugating Meeks–Pérez's
matrix `B(c₁)` to `A(a)` with `a = (c₁² - 1) / c₁`. -/
def meeksPerezOrthMatrix (c₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (c₁ ^ 2 + 1))⁻¹ • !![c₁, 1; -1, c₁]

/-- Definitional formula for `meeksPerezOrthMatrix`. -/
theorem meeksPerezOrthMatrix_def (c₁ : ℝ) :
    meeksPerezOrthMatrix c₁ = (Real.sqrt (c₁ ^ 2 + 1))⁻¹ • !![c₁, 1; -1, c₁] := by rfl

private lemma meeksPerezOrthMatrix_00 (c₁ : ℝ) :
    meeksPerezOrthMatrix c₁ 0 0 = (Real.sqrt (c₁ ^ 2 + 1))⁻¹ * c₁ := by simp [meeksPerezOrthMatrix]

private lemma meeksPerezOrthMatrix_01 (c₁ : ℝ) :
    meeksPerezOrthMatrix c₁ 0 1 = (Real.sqrt (c₁ ^ 2 + 1))⁻¹ := by simp [meeksPerezOrthMatrix]

private lemma meeksPerezOrthMatrix_10 (c₁ : ℝ) :
    meeksPerezOrthMatrix c₁ 1 0 = -(Real.sqrt (c₁ ^ 2 + 1))⁻¹ := by simp [meeksPerezOrthMatrix]

private lemma meeksPerezOrthMatrix_11 (c₁ : ℝ) :
    meeksPerezOrthMatrix c₁ 1 1 = (Real.sqrt (c₁ ^ 2 + 1))⁻¹ * c₁ := by simp [meeksPerezOrthMatrix]

/-- `meeksPerezOrthMatrix c₁` is orthogonal: `O * Oᵀ = I`. -/
theorem meeksPerezOrthMatrix_mul_transpose (c₁ : ℝ) :
    meeksPerezOrthMatrix c₁ * (meeksPerezOrthMatrix c₁)ᵀ = 1 := by
  have hpos : 0 < c₁ ^ 2 + 1 := by positivity
  have hsq : Real.sqrt (c₁ ^ 2 + 1) ^ 2 = c₁ ^ 2 + 1 := Real.sq_sqrt hpos.le
  have hsne : Real.sqrt (c₁ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero,
      meeksPerezOrthMatrix_00, meeksPerezOrthMatrix_01, meeksPerezOrthMatrix_10,
      meeksPerezOrthMatrix_11]
  · field_simp [hsne]; rw [hsq]
  · ring
  · ring
  · field_simp [hsne]; rw [hsq]; ring

/-- Orthogonal congruence between Meeks–Pérez's matrix `B(c₁)` and `A(a)` for
`a = (c₁² - 1) / c₁`. -/
theorem meeksPerez_orthConj_solMatrix {c₁ : ℝ} (hc₁ : c₁ ≠ 0) :
    meeksPerezOrthMatrix c₁ * meeksPerezMatrix c₁ * (meeksPerezOrthMatrix c₁)ᵀ =
      solMatrix ((c₁ ^ 2 - 1) / c₁) := by
  have hpos : 0 < c₁ ^ 2 + 1 := by positivity
  have hsq : Real.sqrt (c₁ ^ 2 + 1) ^ 2 = c₁ ^ 2 + 1 := Real.sq_sqrt hpos.le
  have hsne : Real.sqrt (c₁ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, meeksPerezOrthMatrix_00, meeksPerezOrthMatrix_01,
      meeksPerezOrthMatrix_10, meeksPerezOrthMatrix_11, meeksPerezMatrix_zero_zero,
      meeksPerezMatrix_zero_one, meeksPerezMatrix_one_zero, meeksPerezMatrix_one_one,
      solMatrix_zero_zero, solMatrix_zero_one, solMatrix_one_zero, solMatrix_one_one]
  · field_simp [hc₁, hsne]; rw [hsq]; ring
  · field_simp [hc₁, hsne]; rw [hsq]; ring
  · field_simp [hc₁, hsne]; ring
  · field_simp [hc₁, hsne]; rw [hsq]; ring

private def orthCLE2 (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1) : E2 ≃ₗᵢ[ℝ] E2 where
  toLinearEquiv :=
    { toFun := fun u ↦ WithLp.toLp 2 (O.mulVec u.ofLp)
      invFun := fun u ↦ WithLp.toLp 2 (Oᵀ.mulVec u.ofLp)
      left_inv := fun u ↦ by
        have hOT : Oᵀ * O = 1 := mul_eq_one_comm.mp hO
        ext i; simp [Matrix.mulVec_mulVec, hOT]
      right_inv := fun u ↦ by ext i; simp [Matrix.mulVec_mulVec, hO]
      map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r u ↦ by ext i; simp [Matrix.mulVec_smul] }
  norm_map' u := by
    have hOT : Oᵀ * O = 1 := mul_eq_one_comm.mp hO
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change (O.mulVec u.ofLp 0) ^ 2 + (O.mulVec u.ofLp 1) ^ 2 = u 0 ^ 2 + u 1 ^ 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h00 : O 0 0 * O 0 0 + O 1 0 * O 1 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hOT 0) 0
    have h01 : O 0 0 * O 0 1 + O 1 0 * O 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hOT 0) 1
    have h11 : O 0 1 * O 0 1 + O 1 1 * O 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hOT 1) 1
    linear_combination u 0 ^ 2 * h00 + 2 * u 0 * u 1 * h01 + u 1 ^ 2 * h11

private lemma orthCLE2_apply (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1) (u : E2) (i : Fin 2) :
    orthCLE2 O hO u i = O.mulVec u.ofLp i := rfl

private theorem meeksPerez_orthCLE2_conj {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (u : E2) :
    orthCLE2 (meeksPerezOrthMatrix c₁) (meeksPerezOrthMatrix_mul_transpose c₁)
        (TauCeti.SemidirectR2R.Aop (meeksPerezMatrix c₁) u) =
      TauCeti.SemidirectR2R.Aop (solMatrix ((c₁ ^ 2 - 1) / c₁))
        (orthCLE2 (meeksPerezOrthMatrix c₁) (meeksPerezOrthMatrix_mul_transpose c₁) u) := by
  let O := meeksPerezOrthMatrix c₁
  let B := meeksPerezMatrix c₁
  let A := solMatrix ((c₁ ^ 2 - 1) / c₁)
  have hOT : Oᵀ * O = 1 := mul_eq_one_comm.mp (meeksPerezOrthMatrix_mul_transpose c₁)
  have hOT_O : Oᵀ.mulVec (O.mulVec u.ofLp) = u.ofLp := by
    rw [Matrix.mulVec_mulVec, hOT, Matrix.one_mulVec]
  ext i
  rw [orthCLE2_apply, TauCeti.SemidirectR2R.Aop_apply]
  have hBu : (TauCeti.SemidirectR2R.Aop B u).ofLp = B.mulVec u.ofLp :=
    funext fun j ↦ TauCeti.SemidirectR2R.Aop_apply B u j
  have hmat := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.mulVec (O.mulVec u.ofLp) i)
    (meeksPerez_orthConj_solMatrix hc₁)
  rw [hBu, show ∑ j : Fin 2, A i j * orthCLE2 O (meeksPerezOrthMatrix_mul_transpose c₁) u j =
      A.mulVec (O.mulVec u.ofLp) i from by simp only [Matrix.mulVec, dotProduct, orthCLE2_apply]]
  rw [← hmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hOT_O]

private theorem meeksPerez_orthCLE2_exp {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (t : ℝ) (u : E2) :
    orthCLE2 (meeksPerezOrthMatrix c₁) (meeksPerezOrthMatrix_mul_transpose c₁)
        (TauCeti.SemidirectR2R.expOp (meeksPerezMatrix c₁) t u) =
      TauCeti.SemidirectR2R.expOp (solMatrix ((c₁ ^ 2 - 1) / c₁)) t
        (orthCLE2 (meeksPerezOrthMatrix c₁) (meeksPerezOrthMatrix_mul_transpose c₁) u) := by
  have hB_sq : TauCeti.SemidirectR2R.Aop (meeksPerezMatrix c₁) *
      TauCeti.SemidirectR2R.Aop (meeksPerezMatrix c₁) = 1 := by
    ext v i
    change TauCeti.SemidirectR2R.Aop (meeksPerezMatrix c₁)
      (TauCeti.SemidirectR2R.Aop (meeksPerezMatrix c₁) v) i = v i
    fin_cases i <;> simp [TauCeti.SemidirectR2R.Aop_apply, Fin.sum_univ_two, hc₁]
  rw [expOp_eq_cosh_add_sinh_of_sq hB_sq t, expOp_solMatrix_eq]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, map_add, map_smul,
    meeksPerez_orthCLE2_conj hc₁]

/-- Isometric Lie group isomorphism between Meeks–Pérez's model
`SemidirectR2R (meeksPerezMatrix c₁)` and `SemidirectR2R (solMatrix ((c₁² - 1) / c₁))`. -/
def semidirect_meeksPerez_iso {c₁ : ℝ} (hc₁ : c₁ ≠ 0) :
    TauCeti.RiemannianIsometry J3 J3
      (TauCeti.SemidirectR2R (meeksPerezMatrix c₁))
      (TauCeti.SemidirectR2R (solMatrix ((c₁ ^ 2 - 1) / c₁))) := by
  let B := meeksPerezMatrix c₁
  let A := solMatrix ((c₁ ^ 2 - 1) / c₁)
  let Q := orthCLE2 (meeksPerezOrthMatrix c₁) (meeksPerezOrthMatrix_mul_transpose c₁)
  let Φf : TauCeti.SemidirectR2R B → TauCeti.SemidirectR2R A :=
    fun p ↦ TauCeti.SemidirectR2R.mkHorizVert (Q p.horiz) p.vert
  let Φg : TauCeti.SemidirectR2R A → TauCeti.SemidirectR2R B :=
    fun p ↦ TauCeti.SemidirectR2R.mkHorizVert (Q.symm p.horiz) p.vert
  let ΦCLM : E3 →L[ℝ] E3 :=
    TauCeti.SemidirectR2R.horizEmbedCLM.comp
        (Q.toContinuousLinearMap.comp TauCeti.SemidirectR2R.horizCLM) +
      TauCeti.SemidirectR2R.vertEmbedCLM.comp TauCeti.SemidirectR2R.vertCLM
  let ΨCLM : E3 →L[ℝ] E3 :=
    TauCeti.SemidirectR2R.horizEmbedCLM.comp
        (Q.symm.toContinuousLinearMap.comp TauCeti.SemidirectR2R.horizCLM) +
      TauCeti.SemidirectR2R.vertEmbedCLM.comp TauCeti.SemidirectR2R.vertCLM
  have hΦ_eq :
      Φf = (TauCeti.SemidirectR2R.toVec A).symm ∘ ΦCLM ∘ TauCeti.SemidirectR2R.toVec B := by
    funext p
    apply (TauCeti.SemidirectR2R.toVec A).injective
    simp [Φf, ΦCLM, TauCeti.SemidirectR2R.toVec_mkHorizVert, horizCLM_toVec, toVec_apply_two]
  have hΨ_eq :
      Φg = (TauCeti.SemidirectR2R.toVec B).symm ∘ ΨCLM ∘ TauCeti.SemidirectR2R.toVec A := by
    funext p
    apply (TauCeti.SemidirectR2R.toVec B).injective
    simp [Φg, ΨCLM, TauCeti.SemidirectR2R.toVec_mkHorizVert, horizCLM_toVec, toVec_apply_two]
  exact
    { toFun := Φf
      invFun := Φg
      left_inv := fun p ↦ by apply TauCeti.SemidirectR2R.ext_horiz_vert <;> simp [Φf, Φg]
      right_inv := fun p ↦ by apply TauCeti.SemidirectR2R.ext_horiz_vert <;> simp [Φf, Φg]
      contMDiff_toFun := contMDiff_semidirect_of_toVec hΦ_eq ΦCLM.contDiff
      contMDiff_invFun := contMDiff_semidirect_of_toVec hΨ_eq ΨCLM.contDiff
      inner_mfderiv' := fun p v w ↦ by
        have hderiv : ∀ u : TangentSpace J3 p,
            tangentSpaceCastModel J3 (Φf p) (mfderiv J3 J3 Φf p u) =
              ΦCLM (tangentSpaceCastModel J3 p u) := fun u ↦
          tangentSpaceCastModel_mfderiv_semidirect_of_hasFDerivAt hΦ_eq ΦCLM.hasFDerivAt u
        change inner ℝ (mfderiv J3 J3 Φf p v) (mfderiv J3 J3 Φf p w) = inner ℝ v w
        rw [TauCeti.SemidirectR2R.inner_apply, TauCeti.SemidirectR2R.inner_apply,
          hderiv v, hderiv w]
        have hhoriz : ∀ u : E3,
            TauCeti.SemidirectR2R.expOp A (-(Φf p).vert)
                (TauCeti.SemidirectR2R.horizCLM (ΦCLM u)) =
              Q (TauCeti.SemidirectR2R.expOp B (-p.vert) (TauCeti.SemidirectR2R.horizCLM u)) :=
          fun u ↦ by
            simp only [Φf, ΦCLM, TauCeti.SemidirectR2R.vert_mkHorizVert, add_apply,
              ContinuousLinearMap.comp_apply, map_add, TauCeti.SemidirectR2R.horizCLM_horizEmbedCLM,
              TauCeti.SemidirectR2R.horizCLM_vertEmbedCLM, add_zero]
            exact (meeksPerez_orthCLE2_exp hc₁ (-p.vert)
              (TauCeti.SemidirectR2R.horizCLM u)).symm
        rw [hhoriz, hhoriz, Q.inner_map_map]
        simp [ΦCLM]
        rfl }

private lemma horiz_semidirect_meeksPerez_iso {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    (p : TauCeti.SemidirectR2R (meeksPerezMatrix c₁)) :
    (semidirect_meeksPerez_iso hc₁ p).horiz =
      orthCLE2 (meeksPerezOrthMatrix c₁) (meeksPerezOrthMatrix_mul_transpose c₁) p.horiz :=
  TauCeti.SemidirectR2R.horiz_mkHorizVert _ _

private lemma vert_semidirect_meeksPerez_iso {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    (p : TauCeti.SemidirectR2R (meeksPerezMatrix c₁)) :
    (semidirect_meeksPerez_iso hc₁ p).vert = p.vert :=
  TauCeti.SemidirectR2R.vert_mkHorizVert _ _

/-- `semidirect_meeksPerez_iso` is also a group isomorphism. -/
theorem semidirect_meeksPerez_iso_mul {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    (p q : TauCeti.SemidirectR2R (meeksPerezMatrix c₁)) :
    semidirect_meeksPerez_iso hc₁ (p * q) =
      semidirect_meeksPerez_iso hc₁ p * semidirect_meeksPerez_iso hc₁ q := by
  apply TauCeti.SemidirectR2R.ext_horiz_vert
  · rw [horiz_semidirect_meeksPerez_iso, TauCeti.SemidirectR2R.horiz_mul,
      TauCeti.SemidirectR2R.horiz_mul, map_add, meeksPerez_orthCLE2_exp hc₁,
      horiz_semidirect_meeksPerez_iso, horiz_semidirect_meeksPerez_iso,
      vert_semidirect_meeksPerez_iso]
  · rw [vert_semidirect_meeksPerez_iso, TauCeti.SemidirectR2R.vert_mul,
      TauCeti.SemidirectR2R.vert_mul, vert_semidirect_meeksPerez_iso,
      vert_semidirect_meeksPerez_iso]

/-! ### Isometric Lie group isomorphism between `SemidirectR2R (solMatrix 0)` and `TauCeti.Sol` -/

private lemma tangentSpaceCastModel_mfderiv_semidirect_to_sol
    {f : TauCeti.SemidirectR2R (solMatrix 0) → TauCeti.Sol} {L : E3 →L[ℝ] ℝ × ℝ × ℝ}
    (hf : f = TauCeti.Sol.toProdDiffeomorph.symm ∘ L ∘
      TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0))
    (p : TauCeti.SemidirectR2R (solMatrix 0)) (u : TangentSpace J3 p) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (f p) (mfderiv J3 𝓘(ℝ, ℝ × ℝ × ℝ) f p u) =
      L (tangentSpaceCastModel J3 p u) := by
  subst hf
  have hmd1 : MDifferentiableAt J3 J3 (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0)) p :=
    (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0)).mdifferentiable (by simp) p
  have hmd2 : MDifferentiableAt J3 𝓘(ℝ, ℝ × ℝ × ℝ) L
      (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0) p) :=
    L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hmd3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Sol.toProdDiffeomorph.symm
      (L (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0) p)) :=
    TauCeti.Sol.toProdDiffeomorph.symm.mdifferentiable (by simp) _
  have h1 := mfderiv_comp_apply p hmd3 (hmd2.comp p hmd1) u
  have h2 := mfderiv_comp_apply p hmd2 hmd1 u
  dsimp only [Function.comp_apply] at h1 ⊢
  rw [h1, h2, L.hasFDerivAt.hasMFDerivAt.mfderiv, TauCeti.SemidirectR2R.mfderiv_toVecDiffeomorph,
    TauCeti.Sol.coe_toProdDiffeomorph_symm]
  exact TauCeti.Sol.tangentSpaceCastModel_mfderiv_toProd_symm _ _

/-- The coordinate map `(x, y, z) ↦ (x, y, -z)` identifying `SemidirectR2R (solMatrix 0)`
(with metric `e^{-2z} dx² + e^{2z} dy² + dz²`) and `TauCeti.Sol`
(with metric `e^{2z} dx² + e^{-2z} dy² + dz²`). -/
def semidirectZero_iso_tauCetiSol :
    TauCeti.RiemannianIsometry J3 𝓘(ℝ, ℝ × ℝ × ℝ)
      (TauCeti.SemidirectR2R (solMatrix 0)) TauCeti.Sol := by
  let L : E3 →L[ℝ] ℝ × ℝ × ℝ :=
    { toLinearMap :=
        { toFun := fun v ↦ (v 0, v 1, -v 2)
          map_add' := fun u v ↦ by ext <;> simp [add_comm]
          map_smul' := fun r v ↦ by ext <;> simp }
      cont := by fun_prop }
  let Linv : (ℝ × ℝ × ℝ) →L[ℝ] E3 :=
    { toLinearMap :=
        { toFun := fun v ↦ WithLp.toLp 2 ![v.1, v.2.1, -v.2.2]
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
          map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
      cont := by fun_prop }
  have hΦ : (fun p : TauCeti.SemidirectR2R (solMatrix 0) ↦ TauCeti.Sol.mk p.x p.y (-p.z)) =
      TauCeti.Sol.toProdDiffeomorph.symm ∘ L ∘
        TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0) := by
    funext p
    apply TauCeti.Sol.toProd.injective
    rw [Function.comp_apply, Function.comp_apply, TauCeti.Sol.coe_toProdDiffeomorph_symm,
      Equiv.apply_symm_apply, TauCeti.SemidirectR2R.coe_toVecDiffeomorph, TauCeti.Sol.toProd_mk]
    simp [L, toVec_apply_zero, toVec_apply_one, toVec_apply_two, TauCeti.SemidirectR2R.vert_eq_z]
  have hΨ : (fun q : TauCeti.Sol ↦ TauCeti.SemidirectR2R.mk (A := solMatrix 0) q.x q.y (-q.z)) =
      (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0)).symm ∘ Linv ∘
        TauCeti.Sol.toProdDiffeomorph := by
    funext q
    apply (TauCeti.SemidirectR2R.toVec (solMatrix 0)).injective
    rw [Function.comp_apply, Function.comp_apply, TauCeti.SemidirectR2R.coe_toVecDiffeomorph_symm,
      Equiv.apply_symm_apply, TauCeti.Sol.coe_toProdDiffeomorph, TauCeti.SemidirectR2R.toVec_mk]
    ext i
    fin_cases i <;> simp [Linv, TauCeti.Sol.fst_toProd, TauCeti.Sol.fst_snd_toProd,
      TauCeti.Sol.snd_snd_toProd]
  exact
    { toFun := fun p ↦ TauCeti.Sol.mk p.x p.y (-p.z)
      invFun := fun q ↦ TauCeti.SemidirectR2R.mk q.x q.y (-q.z)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp
      contMDiff_toFun := by
        change ContMDiff J3 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          (fun p : TauCeti.SemidirectR2R (solMatrix 0) ↦ TauCeti.Sol.mk p.x p.y (-p.z))
        rw [hΦ]
        exact (TauCeti.Sol.toProdDiffeomorph.symm.contMDiff.comp L.contDiff.contMDiff).comp
          (TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0)).contMDiff
      contMDiff_invFun := by
        change ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J3 ∞
          (fun q : TauCeti.Sol ↦ TauCeti.SemidirectR2R.mk (A := solMatrix 0) q.x q.y (-q.z))
        rw [hΨ]
        exact ((TauCeti.SemidirectR2R.toVecDiffeomorph (solMatrix 0)).symm.contMDiff.comp
          Linv.contDiff.contMDiff).comp TauCeti.Sol.toProdDiffeomorph.contMDiff
      inner_mfderiv' := fun p v w ↦ by
        change inner ℝ
            (mfderiv J3 𝓘(ℝ, ℝ × ℝ × ℝ)
              (fun q : TauCeti.SemidirectR2R (solMatrix 0) ↦ TauCeti.Sol.mk q.x q.y (-q.z)) p v)
            (mfderiv J3 𝓘(ℝ, ℝ × ℝ × ℝ)
              (fun q : TauCeti.SemidirectR2R (solMatrix 0) ↦ TauCeti.Sol.mk q.x q.y (-q.z)) p w) =
          inner ℝ v w
        rw [TauCeti.Sol.inner_def,
          tangentSpaceCastModel_mfderiv_semidirect_to_sol hΦ p v,
          tangentSpaceCastModel_mfderiv_semidirect_to_sol hΦ p w,
          solMatrix_inner_coord]
        simp [L] }

/-- Explicit formula for `semidirectZero_iso_tauCetiSol`. -/
@[simp] theorem semidirectZero_iso_tauCetiSol_apply (p : TauCeti.SemidirectR2R (solMatrix 0)) :
    semidirectZero_iso_tauCetiSol p = TauCeti.Sol.mk p.x p.y (-p.z) := by rfl

/-- Explicit formula for `semidirectZero_iso_tauCetiSol.symm`. -/
@[simp] theorem semidirectZero_iso_tauCetiSol_symm_apply (q : TauCeti.Sol) :
    semidirectZero_iso_tauCetiSol.symm q = TauCeti.SemidirectR2R.mk q.x q.y (-q.z) := by
  rw [TauCeti.RiemannianIsometry.coe_symm]
  rfl

/-- `semidirectZero_iso_tauCetiSol` is a group isomorphism. -/
theorem semidirectZero_iso_tauCetiSol_mul
    (p q : TauCeti.SemidirectR2R (solMatrix 0)) :
    semidirectZero_iso_tauCetiSol (p * q) =
      semidirectZero_iso_tauCetiSol p * semidirectZero_iso_tauCetiSol q := by
  ext <;> simp [solMatrix_mul_x, solMatrix_mul_y] <;> ring

/-! ### Counterexamples to two typographical misstatements in the general `a > 0` display -/

private lemma iteratedDeriv_polynomial_eval (P : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun z : ℝ ↦ P.eval z) =
      fun z : ℝ ↦ (Polynomial.derivative^[n] P).eval z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    rw [Polynomial.deriv, Function.iterate_succ_apply']

/-- For every `a > 0`, the off-diagonal entry `z ↦ a * sinh z` of `exp(z • A(a))` is not
represented by any real polynomial `P : Polynomial ℝ`. -/
theorem solMatrix_offDiag_not_polynomial {a : ℝ} (ha : 0 < a) (P : Polynomial ℝ) :
    ∃ z : ℝ, a * Real.sinh z ≠ P.eval z := by
  by_contra h
  push Not at h
  have hfun : (fun z : ℝ ↦ a * Real.sinh z) = fun z : ℝ ↦ P.eval z := funext h
  let n : ℕ := P.natDegree + 1
  have hlhs : iteratedDeriv (2 * n) (fun z : ℝ ↦ a * Real.sinh z) 1 = a * Real.sinh 1 := by
    rw [iteratedDeriv_const_mul_field, Real.iteratedDeriv_even_sinh]
  have hrhs : iteratedDeriv (2 * n) (fun z : ℝ ↦ P.eval z) 1 = 0 := by
    rw [iteratedDeriv_polynomial_eval]
    have hgt : P.natDegree < 2 * n := by dsimp [n]; omega
    simp [Polynomial.iterate_derivative_eq_zero hgt]
  have hzero : a * Real.sinh 1 = 0 := by rw [← hlhs, hfun, hrhs]
  have hpos : 0 < a * Real.sinh 1 := mul_pos ha (Real.sinh_pos_iff.mpr zero_lt_one)
  linarith

/-- For every `a > 0`, the actual canonical left-invariant metric on `SemidirectR2R (solMatrix a)`
at `p = (0, 0, 1)` on the tangent vector `(1, 1, 0)` differs from the printed expression with
cross term `p(-z) e^z dx dy`. -/
theorem solMatrix_printedMetric_ne_actual {a : ℝ} (ha : 0 < a) :
    let p : TauCeti.SemidirectR2R (solMatrix a) := TauCeti.SemidirectR2R.mk 0 0 1
    let v : TangentSpace J3 p := (tangentSpaceCastModel J3 p).symm (WithLp.toLp 2 ![1, 1, 0])
    inner ℝ v v ≠
      Real.exp (-2 * (1 : ℝ)) + ((a * Real.sinh (-1)) ^ 2 + Real.exp (2 * (1 : ℝ))) +
        (a * Real.sinh (-1)) * Real.exp 1 := by
  dsimp only
  rw [solMatrix_inner_coord]
  simp only [Fin.isValue, TauCeti.SemidirectR2R.z_mk, mul_one,
    ContinuousLinearEquiv.apply_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, add_zero, Real.sinh_neg, mul_neg, even_two, Even.neg_pow,
    neg_mul, ne_eq]
  intro heq
  have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hdiff : 0 < Real.exp 1 - 2 * Real.exp (-1) := by
    have hsq : 2 < Real.exp 1 * Real.exp 1 := by nlinarith
    have h1 : Real.exp 1 * (Real.exp 1 - 2 * Real.exp (-1)) = Real.exp 1 * Real.exp 1 - 2 := by
      linear_combination -2 * hmul
    nlinarith
  have hprod : a * Real.sinh 1 * (Real.exp 1 - 2 * Real.exp (-1)) = 0 := by linarith
  have hpos : 0 < a * Real.sinh 1 * (Real.exp 1 - 2 * Real.exp (-1)) :=
    mul_pos (mul_pos ha hsinh) hdiff
  linarith

/-- For every `a > 0`, the printed quadratic form
`e^{-2z} dx² + ((a sinh(-z))² + e^{2z}) dy² + (a sinh(-z)) e^z dx dy` fails to be positive
definite. -/
theorem solMatrix_printedMetric_not_posDef {a : ℝ} (ha : 0 < a) :
    ∃ z vx vy : ℝ,
      Real.exp (-2 * z) * vx ^ 2 +
          ((a * Real.sinh (-z)) ^ 2 + Real.exp (2 * z)) * vy ^ 2 +
          (a * Real.sinh (-z)) * Real.exp z * vx * vy < 0 := by
  let M : ℝ := max 4 (4 / a)
  have hM4 : 4 ≤ M := le_max_left 4 (4 / a)
  have hMa : 4 / a ≤ M := le_max_right 4 (4 / a)
  have hM_pos : 0 < M := by linarith
  let z : ℝ := Real.log M
  have hez : Real.exp z = M := Real.exp_log hM_pos
  have henegz : Real.exp (-z) = M⁻¹ := by rw [Real.exp_neg, hez]
  have he2z : Real.exp (2 * z) = M ^ 2 := by
    rw [show 2 * z = z + z by ring, Real.exp_add, hez, sq]
  have heneg2z : Real.exp (-2 * z) = (M ^ 2)⁻¹ := by
    rw [show -2 * z = -(2 * z) by ring, Real.exp_neg, he2z]
  let s : ℝ := a * Real.sinh z
  have hsinh : Real.sinh z = (M - M⁻¹) / 2 := by rw [Real.sinh_eq, hez, henegz]
  have hMinv : M⁻¹ ≤ M / 2 := by
    have h1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hs_ge : 1 ≤ s := by
    have h1 : a * (M / 4) ≤ s := by dsimp [s]; rw [hsinh]; nlinarith
    have h2 : 1 ≤ a * (M / 4) := by
      have := mul_le_mul_of_nonneg_left hMa ha.le
      rw [mul_div_cancel₀ _ ha.ne'] at this
      linarith
    linarith
  refine ⟨z, s * M ^ 3 / 2, 1, ?_⟩
  rw [Real.sinh_neg, heneg2z, he2z, hez]
  have hval :
      (M ^ 2)⁻¹ * (s * M ^ 3 / 2) ^ 2 + ((a * -Real.sinh z) ^ 2 + M ^ 2) * 1 ^ 2 +
          a * -Real.sinh z * M * (s * M ^ 3 / 2) * 1 =
        s ^ 2 + M ^ 2 - s ^ 2 * M ^ 4 / 4 := by
    have hneg : a * -Real.sinh z = -s := by dsimp [s]; ring
    rw [hneg]
    field_simp [hM_pos.ne']
    ring
  rw [hval]
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hM2 : 16 ≤ M ^ 2 := by nlinarith
  have hM4 : 16 * M ^ 2 ≤ M ^ 4 := by nlinarith
  nlinarith

end Papers.arxiv_2312_16302

end
