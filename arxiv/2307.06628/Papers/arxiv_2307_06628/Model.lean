/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Kaslik, Emanuel-Attila Kokovics, Anca
   Radulescu, "Stability of coupled Wilson-Cowan systems with distributed delays",
   arXiv:2307.06628, https://arxiv.org/abs/2307.06628. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2307_06628.DelayKernels

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import PaperLib.Analysis.ODE.QuarticRouthHurwitz

/-!
# Coupled Wilson–Cowan Model, Linearization, and Four Connectivity Schemes

This module formalizes the four-unit Wilson–Cowan integro-differential system, equilibria,
Jacobian linearization, distributed-delay exponential modes, and the characteristic determinant
reduction across all four coupling schemes in Section 2 and Table 1 of Kaslik–Kökövics–Rădulescu
(`arXiv:2307.06628`).

## Main declarations

* `wcNoDelayField`, `wcDelayRHS`, `IsWcEquilibrium`, `wcJacobian`, `hasFDerivAt_wcNoDelayField`.
* `wcCharMatrix`, `wcCharDet`, `wcReducedCharExpr`, `IsDistDelayLinearSol`,
  `isDistDelayLinearSol_rexp_iff`.
* `schemeAMatrix`, `schemeBMatrix`, `schemeCMatrix`, `schemeDMatrix`, `wcCharDet_schemeA`,
  `wcCharDet_schemeB`, `wcCharDet_schemeC`, `wcCharDet_schemeD`, `schemeC_sign_iff`,
  `model_nonvacuity_witness`.

## Source correspondence

- `main2.tex` lines 97–198.

## Formalization Notes

- Equation `\eqref{sys.laplace.matrix}` (line 130) omits `1 / \overline{\tau}` before
  `H(z) C_\Phi`, which is present in lines 114, 124, and 160 (`\mathcal{J}`). `wcCharMatrix`
  includes the exact `τbar⁻¹` factor.
-/

public section

namespace Papers.arxiv_2307_06628

open Complex MeasureTheory Matrix Set

/-! ### 1. Nonlinear Wilson–Cowan Vector Field, Equilibria, and Jacobian -/

/-- The no-delay four-unit coupled Wilson–Cowan vector field
`X ↦ τbar⁻¹ • (-X j + F j ((C *ᵥ X) j + P j))` on `Fin 4 → ℝ`. -/
@[expose] noncomputable def wcNoDelayField (τbar : ℝ) (F : Fin 4 → ℝ → ℝ)
    (C : Matrix (Fin 4) (Fin 4) ℝ) (P : Fin 4 → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun j ↦ τbar⁻¹ * (-x j + F j ((C *ᵥ x) j + P j))

/-- Definitional unfolding of `wcNoDelayField`. -/
lemma wcNoDelayField_def (τbar : ℝ) (F : Fin 4 → ℝ → ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (P : Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    wcNoDelayField τbar F C P x = fun j ↦ τbar⁻¹ * (-x j + F j ((C *ᵥ x) j + P j)) := rfl

/-- Component evaluation of `wcNoDelayField`. -/
@[simp, grind =]
lemma wcNoDelayField_apply (τbar : ℝ) (F : Fin 4 → ℝ → ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (P : Fin 4 → ℝ) (x : Fin 4 → ℝ) (j : Fin 4) :
    wcNoDelayField τbar F C P x j = τbar⁻¹ * (-x j + F j ((C *ᵥ x) j + P j)) := rfl

/-- Distributed-delay nonlinear Wilson–Cowan right-hand side for a trajectory `X : ℝ → Fin 4 → ℝ`
and delay measure `μ : Measure ℝ` at time `t`. -/
@[expose] noncomputable def wcDelayRHS (τbar : ℝ) (F : Fin 4 → ℝ → ℝ)
    (C : Matrix (Fin 4) (Fin 4) ℝ) (P : Fin 4 → ℝ) (μ : Measure ℝ)
    (X : ℝ → Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  fun j ↦ τbar⁻¹ * (-X t j + F j ((∫ s : ℝ, (C *ᵥ X (t - s)) j ∂μ) + P j))

/-- Definitional unfolding of `wcDelayRHS`. -/
lemma wcDelayRHS_def (τbar : ℝ) (F : Fin 4 → ℝ → ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (P : Fin 4 → ℝ) (μ : Measure ℝ) (X : ℝ → Fin 4 → ℝ) (t : ℝ) :
    wcDelayRHS τbar F C P μ X t =
      fun j ↦ τbar⁻¹ * (-X t j + F j ((∫ s : ℝ, (C *ᵥ X (t - s)) j ∂μ) + P j)) := rfl

/-- Component evaluation of `wcDelayRHS`. -/
@[simp, grind =]
lemma wcDelayRHS_apply (τbar : ℝ) (F : Fin 4 → ℝ → ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (P : Fin 4 → ℝ) (μ : Measure ℝ) (X : ℝ → Fin 4 → ℝ) (t : ℝ) (j : Fin 4) :
    wcDelayRHS τbar F C P μ X t j =
      τbar⁻¹ * (-X t j + F j ((∫ s : ℝ, (C *ᵥ X (t - s)) j ∂μ) + P j)) := rfl

/-- An equilibrium point `xStar : Fin 4 → ℝ` of the coupled Wilson–Cowan system satisfies
`-xStar j + F j ((C *ᵥ xStar) j + P j) = 0` for all `j : Fin 4`. -/
def IsWcEquilibrium (F : Fin 4 → ℝ → ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (P xStar : Fin 4 → ℝ) : Prop :=
  ∀ j : Fin 4, -xStar j + F j ((C *ᵥ xStar) j + P j) = 0

/-- Equivalence characterization of `IsWcEquilibrium`. -/
@[simp]
lemma isWcEquilibrium_iff {F : Fin 4 → ℝ → ℝ} {C : Matrix (Fin 4) (Fin 4) ℝ}
    {P xStar : Fin 4 → ℝ} :
    IsWcEquilibrium F C P xStar ↔ ∀ j : Fin 4, F j ((C *ᵥ xStar) j + P j) = xStar j := by
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · linarith [h j]
  · linarith [h j]

/-- Any equilibrium makes `wcNoDelayField` vanish. -/
lemma wcNoDelayField_eq_zero_of_isWcEquilibrium {τbar : ℝ} {F : Fin 4 → ℝ → ℝ}
    {C : Matrix (Fin 4) (Fin 4) ℝ} {P xStar : Fin 4 → ℝ}
    (hx : IsWcEquilibrium F C P xStar) :
    wcNoDelayField τbar F C P xStar = 0 := by
  ext j
  simp [wcNoDelayField_apply, hx j]

/-- Constant trajectory `fun _ ↦ xStar` has vanishing `wcDelayRHS` at every probability measure. -/
lemma wcDelayRHS_const_eq_zero {τbar : ℝ} {F : Fin 4 → ℝ → ℝ}
    {C : Matrix (Fin 4) (Fin 4) ℝ} {P xStar : Fin 4 → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hx : IsWcEquilibrium F C P xStar) (t : ℝ) :
    wcDelayRHS τbar F C P μ (fun _ ↦ xStar) t = 0 := by
  ext j
  simp [wcDelayRHS_apply, integral_const, probReal_univ, hx j]

/-- Linearization Jacobian matrix `τbar⁻¹ • (-1 + Matrix.diagonal φ * C)` at an equilibrium with
activation derivatives `φ j = F' j ((C *ᵥ xStar) j + P j)`. -/
@[expose] noncomputable def wcJacobian (τbar : ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (φ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  τbar⁻¹ • (-1 + Matrix.diagonal φ * C)

/-- Definitional unfolding of `wcJacobian`. -/
lemma wcJacobian_def (τbar : ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ) (φ : Fin 4 → ℝ) :
    wcJacobian τbar C φ = τbar⁻¹ • (-1 + Matrix.diagonal φ * C) := rfl

/-- Entrywise formula for `wcJacobian`. -/
@[simp, grind =]
lemma wcJacobian_apply (τbar : ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ) (φ : Fin 4 → ℝ)
    (i j : Fin 4) :
    wcJacobian τbar C φ i j =
      τbar⁻¹ * (-(if i = j then 1 else 0) + φ i * C i j) := by
  simp [wcJacobian_def, Matrix.one_apply, Matrix.diagonal_mul]

/-- Fréchet differentiability of `wcNoDelayField` at `xStar` with Jacobian `wcJacobian τbar C φ`
whenever each `F j` is differentiable at `(C *ᵥ xStar) j + P j` with derivative `φ j`. -/
theorem hasFDerivAt_wcNoDelayField {τbar : ℝ} {F : Fin 4 → ℝ → ℝ}
    {C : Matrix (Fin 4) (Fin 4) ℝ} {P xStar φ : Fin 4 → ℝ}
    (hF : ∀ j : Fin 4, HasDerivAt (F j) (φ j) ((C *ᵥ xStar) j + P j)) :
    HasFDerivAt (wcNoDelayField τbar F C P)
      (LinearMap.toContinuousLinearMap (wcJacobian τbar C φ).mulVecLin) xStar := by
  let rowCLM (j : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (C *ᵥ v) j
        map_add' := fun u v ↦ by simp [Matrix.mulVec_add]
        map_smul' := fun r v ↦ by simp [Matrix.mulVec_smul] }
  let Lcomp (j : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    τbar⁻¹ • (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j) +
      (φ j) • rowCLM j)
  have hpi : HasFDerivAt (fun x : Fin 4 → ℝ ↦ fun j : Fin 4 ↦ wcNoDelayField τbar F C P x j)
      (ContinuousLinearMap.pi Lcomp) xStar := by
    rw [hasFDerivAt_pi]
    intro j
    have hrow : HasFDerivAt (fun x : Fin 4 → ℝ ↦ (C *ᵥ x) j + P j) (rowCLM j) xStar :=
      (rowCLM j).hasFDerivAt.add_const (P j)
    have hcomp : HasFDerivAt (fun x : Fin 4 → ℝ ↦ F j ((C *ᵥ x) j + P j))
        ((φ j) • rowCLM j) xStar := by
      have hsmul : (φ j) • rowCLM j =
          ContinuousLinearMap.toSpanSingleton ℝ (φ j) ∘L rowCLM j := by
        ext v
        simp [smul_eq_mul, mul_comm]
      rw [hsmul]
      exact (hF j).hasFDerivAt.comp xStar hrow
    have hcoord : HasFDerivAt (fun x : Fin 4 → ℝ ↦ -x j)
        (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j)) xStar :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j).hasFDerivAt.neg
    convert (hcoord.add hcomp).const_mul τbar⁻¹ using 1
    ext v
    simp
  have hfn : (fun x : Fin 4 → ℝ ↦ fun j : Fin 4 ↦ wcNoDelayField τbar F C P x j) =
      wcNoDelayField τbar F C P := rfl
  rw [hfn] at hpi
  convert hpi using 1
  ext v j
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, wcJacobian_apply, ContinuousLinearMap.pi_apply, Lcomp, smul_apply, add_apply,
    neg_apply, ContinuousLinearMap.proj_apply, rowCLM, LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  have hdiag : ∑ k : Fin 4, (τbar⁻¹ * -(if j = k then (1 : ℝ) else 0)) * v k =
      -(τbar⁻¹ * v j) := by
    simp [Finset.sum_ite_eq]
  have hoff : ∑ k : Fin 4, (τbar⁻¹ * (φ j * C j k)) * v k =
      τbar⁻¹ * (φ j * ∑ k : Fin 4, C j k * v k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiag, hoff]
  ring

/-! ### 2. Characteristic Matrix and Linearized Distributed-Delay Exponential Modes -/

/-- Characteristic matrix `(z + τbar⁻¹) I - τbar⁻¹ H C_Φ` of the linearized coupled
Wilson–Cowan system. -/
@[expose] noncomputable def wcCharMatrix (τbar : ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (φ : Fin 4 → ℝ) (H z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (z + (τbar⁻¹ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
    ((τbar⁻¹ : ℂ) * H) • (Matrix.diagonal φ * C).map (algebraMap ℝ ℂ)

/-- Characteristic determinant `det (wcCharMatrix τbar C φ H z)`. -/
@[expose] noncomputable def wcCharDet (τbar : ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (φ : Fin 4 → ℝ) (H z : ℂ) : ℂ :=
  (wcCharMatrix τbar C φ H z).det

/-- Definitional unfolding of `wcCharMatrix`. -/
lemma wcCharMatrix_def (τbar : ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ) (φ : Fin 4 → ℝ) (H z : ℂ) :
    wcCharMatrix τbar C φ H z =
      (z + (τbar⁻¹ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        ((τbar⁻¹ : ℂ) * H) • (Matrix.diagonal φ * C).map (algebraMap ℝ ℂ) := rfl

/-- Definitional unfolding of `wcCharDet`. -/
lemma wcCharDet_def (τbar : ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ) (φ : Fin 4 → ℝ) (H z : ℂ) :
    wcCharDet τbar C φ H z = (wcCharMatrix τbar C φ H z).det := rfl

/-- Reduced characteristic expression
`(z + τbar⁻¹)⁴ - α (z + τbar⁻¹)² (τbar⁻¹ H)² + β (τbar⁻¹ H)⁴` (`\eqref{chareq_general}`). -/
@[expose] noncomputable def wcReducedCharExpr (τbar α β : ℝ) (H z : ℂ) : ℂ :=
  (z + (τbar⁻¹ : ℂ)) ^ 4 - (α : ℂ) * (z + (τbar⁻¹ : ℂ)) ^ 2 * ((τbar⁻¹ : ℂ) * H) ^ 2 +
    (β : ℂ) * ((τbar⁻¹ : ℂ) * H) ^ 4

/-- Definitional unfolding of `wcReducedCharExpr`. -/
lemma wcReducedCharExpr_def (τbar α β : ℝ) (H z : ℂ) :
    wcReducedCharExpr τbar α β H z =
      (z + (τbar⁻¹ : ℂ)) ^ 4 - (α : ℂ) * (z + (τbar⁻¹ : ℂ)) ^ 2 * ((τbar⁻¹ : ℂ) * H) ^ 2 +
        (β : ℂ) * ((τbar⁻¹ : ℂ) * H) ^ 4 := rfl

/-- Real exponential mode solution predicate for the linearized distributed-delay Wilson–Cowan
system `X'(t) = τbar⁻¹ (-X(t) + diagonal φ * ∫ C *ᵥ X(t - s) dμ(s))`. -/
def IsDistDelayLinearSol (τbar : ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ) (φ : Fin 4 → ℝ)
    (μ : Measure ℝ) (X : ℝ → Fin 4 → ℝ) : Prop :=
  (∀ t : ℝ, Integrable (fun s : ℝ ↦ C *ᵥ X (t - s)) μ) ∧
    ∀ t : ℝ, HasDerivAt X (fun j ↦ τbar⁻¹ * (-X t j + φ j * ∫ s : ℝ, (C *ᵥ X (t - s)) j ∂μ)) t

/-- Unfolding lemma for `IsDistDelayLinearSol`. -/
@[simp]
lemma isDistDelayLinearSol_iff {τbar : ℝ} {C : Matrix (Fin 4) (Fin 4) ℝ} {φ : Fin 4 → ℝ}
    {μ : Measure ℝ} {X : ℝ → Fin 4 → ℝ} :
    IsDistDelayLinearSol τbar C φ μ X ↔
      (∀ t : ℝ, Integrable (fun s : ℝ ↦ C *ᵥ X (t - s)) μ) ∧
      ∀ t : ℝ, HasDerivAt X
        (fun j ↦ τbar⁻¹ * (-X t j + φ j * ∫ s : ℝ, (C *ᵥ X (t - s)) j ∂μ)) t :=
  Iff.rfl

private lemma wcCharMatrix_mulVec_ofReal (τbar r : ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (φ v : Fin 4 → ℝ) (H : ℝ) (j : Fin 4) :
    (wcCharMatrix τbar C φ (H : ℂ) (r : ℂ) *ᵥ fun k ↦ (v k : ℂ)) j =
      (((r + τbar⁻¹) * v j - τbar⁻¹ * H * (φ j * (C *ᵥ v) j) : ℝ) : ℂ) := by
  simp only [wcCharMatrix_def, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, Matrix.diagonal_mul, smul_eq_mul, Complex.coe_algebraMap,
    sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum :
      ∑ x : Fin 4, ((τbar : ℂ)⁻¹ * (H : ℂ) * ((φ j * C j x : ℝ) : ℂ)) * (v x : ℂ) =
        ((τbar⁻¹ * H * (φ j * (C *ᵥ v) j) : ℝ) : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_sum]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_inv, Complex.ofReal_sum]

/-- A real exponential mode `t ↦ Real.exp (r * t) • v` (`r ≥ 0`) solves the linearized
distributed-delay equation if and only if the characteristic matrix kills `v`. -/
theorem isDistDelayLinearSol_rexp_iff {τbar r : ℝ} (hr : 0 ≤ r) {C : Matrix (Fin 4) (Fin 4) ℝ}
    {φ : Fin 4 → ℝ} {μ : Measure ℝ} (hμ : IsDelayKernel μ) (v : Fin 4 → ℝ) :
    IsDistDelayLinearSol τbar C φ μ (fun t ↦ Real.exp (r * t) • v) ↔
      wcCharMatrix τbar C φ (laplaceTransform μ (r : ℂ)) (r : ℂ) *ᵥ
        (fun j ↦ (v j : ℂ)) = 0 := by
  have hprob : IsProbabilityMeasure μ := (isDelayKernel_iff.mp hμ).1
  have hreal := laplaceTransform_ofReal_pos hμ hr
  have hL_cast : laplaceTransform μ (r : ℂ) = (((laplaceTransform μ (r : ℂ)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [hreal.1]
  have hint_exp : Integrable (fun s : ℝ ↦ Real.exp (-r * s)) μ := by
    refine Integrable.of_bound
      (Continuous.aestronglyMeasurable
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))) 1 ?_
    filter_upwards [hμ.ae_nonneg] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hr hs)
  have hint_vec : ∀ t : ℝ, Integrable (fun s : ℝ ↦ C *ᵥ (Real.exp (r * (t - s)) • v)) μ := by
    intro t
    have hfun : (fun s : ℝ ↦ C *ᵥ (Real.exp (r * (t - s)) • v)) =
        fun s : ℝ ↦ (Real.exp (r * t) * Real.exp (-r * s)) • (C *ᵥ v) := by
      ext s j
      simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [show r * (t - s) = r * t + -r * s by ring, Real.exp_add, mul_assoc]
    rw [hfun]
    exact (hint_exp.const_mul (Real.exp (r * t))).smul_const (C *ᵥ v)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ Real.exp (r * τ) • v)
      ((r * Real.exp (r * t)) • v) t := by
    intro t
    rw [hasDerivAt_pi]
    intro j
    simpa [smul_eq_mul, mul_comm, mul_assoc] using
      (((hasDerivAt_id t).const_mul r).exp).mul_const (v j)
  have hint_eq : ∀ t : ℝ, ∀ j : Fin 4,
      (∫ s : ℝ, (C *ᵥ (Real.exp (r * (t - s)) • v)) j ∂μ) =
        Real.exp (r * t) * (C *ᵥ v) j * (laplaceTransform μ (r : ℂ)).re := by
    intro t j
    have hfun : (fun s : ℝ ↦ (C *ᵥ (Real.exp (r * (t - s)) • v)) j) =
        fun s : ℝ ↦ (Real.exp (r * t) * (C *ᵥ v) j) * Real.exp (-r * s) := by
      ext s
      simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [show r * (t - s) = r * t + -r * s by ring, Real.exp_add]
      ring
    have hre_lap : (laplaceTransform μ (r : ℂ)).re = ∫ s : ℝ, Real.exp (-r * s) ∂μ := by
      rw [laplaceTransform_def]
      have hcast_exp : (fun s : ℝ ↦ Complex.exp (-(r : ℂ) * (s : ℂ))) =
          fun s : ℝ ↦ ((Real.exp (-r * s) : ℝ) : ℂ) := by
        ext s
        rw [show (-(r : ℂ) * (s : ℂ)) = ((-r * s : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp]
      rw [hcast_exp, integral_complex_ofReal, Complex.ofReal_re]
    rw [hfun, integral_const_mul, hre_lap]
  rw [isDistDelayLinearSol_iff]
  constructor
  · rintro ⟨_, hd⟩
    have hd0 := (hd 0).unique (hderiv 0)
    ext j
    have hj := congrFun hd0 j
    simp only [mul_zero, Real.exp_zero, Pi.smul_apply, smul_eq_mul, mul_one, one_mul,
      hint_eq 0 j] at hj
    rw [hL_cast, wcCharMatrix_mulVec_ofReal, Pi.zero_apply, Complex.ofReal_eq_zero]
    linarith [hj]
  · intro hmul
    refine ⟨hint_vec, fun t ↦ ?_⟩
    have hd_eq : (fun j : Fin 4 ↦ τbar⁻¹ * (-(Real.exp (r * t) • v) j +
        φ j * ∫ s : ℝ, (C *ᵥ (Real.exp (r * (t - s)) • v)) j ∂μ)) =
        (r * Real.exp (r * t)) • v := by
      ext j
      have hj := congrFun hmul j
      rw [hL_cast, wcCharMatrix_mulVec_ofReal, Pi.zero_apply, Complex.ofReal_eq_zero] at hj
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hint_eq t j]
      have heq : r * v j =
          τbar⁻¹ * (-v j + φ j * ((C *ᵥ v) j * (laplaceTransform μ (r : ℂ)).re)) := by
        linarith [hj]
      calc τbar⁻¹ * (-(Real.exp (r * t) * v j) +
            φ j * (Real.exp (r * t) * (C *ᵥ v) j * (laplaceTransform μ (r : ℂ)).re))
          = Real.exp (r * t) *
              (τbar⁻¹ * (-v j + φ j * ((C *ᵥ v) j * (laplaceTransform μ (r : ℂ)).re))) := by ring
        _ = Real.exp (r * t) * (r * v j) := by rw [heq]
        _ = r * Real.exp (r * t) * v j := by ring
    rw [hd_eq]
    exact hderiv t

/-! ### 3. Four Coupling Schemes (Figure 1 and Table 1) -/

/-- Coupling matrix for Scheme A (`E₁ ↔ E₂`, Figure 1A). -/
@[expose] def schemeAMatrix (wE1I1 wI1E1 wE2I2 wI2E2 wE1E2 wE2E1 : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => wE1I1 | 0, 2 => wE1E2
    | 1, 0 => wI1E1
    | 2, 0 => wE2E1 | 2, 3 => wE2I2
    | 3, 2 => wI2E2
    | _, _ => 0

/-- Scheme A parameter `α` from Table 1. -/
@[expose] def schemeAAlpha (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 wE1E2 wE2E1 : ℝ) : ℝ :=
  φ3 * φ4 * wE2I2 * wI2E2 + φ1 * φ3 * wE1E2 * wE2E1 + φ1 * φ2 * wE1I1 * wI1E1

/-- Definitional unfolding of `schemeAAlpha`. -/
lemma schemeAAlpha_def (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 wE1E2 wE2E1 : ℝ) :
    schemeAAlpha φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 wE1E2 wE2E1 =
      φ3 * φ4 * wE2I2 * wI2E2 + φ1 * φ3 * wE1E2 * wE2E1 + φ1 * φ2 * wE1I1 * wI1E1 := rfl

/-- Scheme A parameter `β` from Table 1. -/
@[expose] def schemeABeta (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 : ℝ) : ℝ :=
  φ1 * φ2 * φ3 * φ4 * wE1I1 * wI1E1 * wE2I2 * wI2E2

/-- Definitional unfolding of `schemeABeta`. -/
lemma schemeABeta_def (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 : ℝ) :
    schemeABeta φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 =
      φ1 * φ2 * φ3 * φ4 * wE1I1 * wI1E1 * wE2I2 * wI2E2 := rfl

/-- Coupling matrix for Scheme B (`I₁ ↔ I₂`, Figure 1B). -/
@[expose] def schemeBMatrix (wE1I1 wI1E1 wE2I2 wI2E2 wI1I2 wI2I1 : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => wE1I1
    | 1, 0 => wI1E1 | 1, 3 => wI1I2
    | 2, 3 => wE2I2
    | 3, 1 => wI2I1 | 3, 2 => wI2E2
    | _, _ => 0

/-- Scheme B parameter `α` from Table 1. -/
@[expose] def schemeBAlpha (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 wI1I2 wI2I1 : ℝ) : ℝ :=
  φ3 * φ4 * wE2I2 * wI2E2 + φ2 * φ4 * wI1I2 * wI2I1 + φ1 * φ2 * wE1I1 * wI1E1

/-- Definitional unfolding of `schemeBAlpha`. -/
lemma schemeBAlpha_def (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 wI1I2 wI2I1 : ℝ) :
    schemeBAlpha φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 wI1I2 wI2I1 =
      φ3 * φ4 * wE2I2 * wI2E2 + φ2 * φ4 * wI1I2 * wI2I1 + φ1 * φ2 * wE1I1 * wI1E1 := rfl

/-- Scheme B parameter `β` from Table 1. -/
@[expose] def schemeBBeta (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 : ℝ) : ℝ :=
  φ1 * φ2 * φ3 * φ4 * wE1I1 * wI1E1 * wE2I2 * wI2E2

/-- Definitional unfolding of `schemeBBeta`. -/
lemma schemeBBeta_def (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 : ℝ) :
    schemeBBeta φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 =
      φ1 * φ2 * φ3 * φ4 * wE1I1 * wI1E1 * wE2I2 * wI2E2 := rfl

/-- Coupling matrix for Scheme C (`E₁ → I₂, E₂ → I₁`, Figure 1C). -/
@[expose] def schemeCMatrix (wE1I1 wI1E1 wE2I2 wI2E2 wI1E2 wI2E1 : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => wE1I1
    | 1, 0 => wI1E1 | 1, 2 => wI1E2
    | 2, 3 => wE2I2
    | 3, 0 => wI2E1 | 3, 2 => wI2E2
    | _, _ => 0

/-- Scheme C parameter `α` from Table 1. -/
@[expose] def schemeCAlpha (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 : ℝ) : ℝ :=
  φ3 * φ4 * wE2I2 * wI2E2 + φ1 * φ2 * wE1I1 * wI1E1

/-- Definitional unfolding of `schemeCAlpha`. -/
lemma schemeCAlpha_def (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 : ℝ) :
    schemeCAlpha φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 =
      φ3 * φ4 * wE2I2 * wI2E2 + φ1 * φ2 * wE1I1 * wI1E1 := rfl

/-- Scheme C parameter `β` from Table 1. -/
@[expose] def schemeCBeta (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 wI1E2 wI2E1 : ℝ) : ℝ :=
  φ1 * φ2 * φ3 * φ4 * wE2I2 * wE1I1 * (wI1E1 * wI2E2 - wI1E2 * wI2E1)

/-- Definitional unfolding of `schemeCBeta`. -/
lemma schemeCBeta_def (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 wI1E2 wI2E1 : ℝ) :
    schemeCBeta φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 wI1E2 wI2E1 =
      φ1 * φ2 * φ3 * φ4 * wE2I2 * wE1I1 * (wI1E1 * wI2E2 - wI1E2 * wI2E1) := rfl

/-- Coupling matrix for Scheme D (`I₁ → E₂, I₂ → E₁`, Figure 1D). -/
@[expose] def schemeDMatrix (wE1I1 wI1E1 wE2I2 wI2E2 wE1I2 wE2I1 : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => wE1I1 | 0, 3 => wE1I2
    | 1, 0 => wI1E1
    | 2, 1 => wE2I1 | 2, 3 => wE2I2
    | 3, 2 => wI2E2
    | _, _ => 0

/-- Scheme D parameter `α` from Table 1. -/
@[expose] def schemeDAlpha (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 : ℝ) : ℝ :=
  φ3 * φ4 * wE2I2 * wI2E2 + φ1 * φ2 * wE1I1 * wI1E1

/-- Definitional unfolding of `schemeDAlpha`. -/
lemma schemeDAlpha_def (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 : ℝ) :
    schemeDAlpha φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 =
      φ3 * φ4 * wE2I2 * wI2E2 + φ1 * φ2 * wE1I1 * wI1E1 := rfl

/-- Scheme D parameter `β` from Table 1. -/
@[expose] def schemeDBeta (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 wE1I2 wE2I1 : ℝ) : ℝ :=
  φ1 * φ2 * φ3 * φ4 * wI2E2 * wI1E1 * (wE1I1 * wE2I2 - wE2I1 * wE1I2)

/-- Definitional unfolding of `schemeDBeta`. -/
lemma schemeDBeta_def (φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 wE1I2 wE2I1 : ℝ) :
    schemeDBeta φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 wE1I2 wE2I1 =
      φ1 * φ2 * φ3 * φ4 * wI2E2 * wI1E1 * (wE1I1 * wE2I2 - wE2I1 * wE1I2) := rfl

/-- Characteristic determinant identity `\eqref{chareq_general}` for Scheme A (`E₁ ↔ E₂`). -/
theorem wcCharDet_schemeA (τbar : ℝ) (φ : Fin 4 → ℝ)
    (wE1I1 wI1E1 wE2I2 wI2E2 wE1E2 wE2E1 : ℝ) (H z : ℂ) :
    wcCharDet τbar (schemeAMatrix wE1I1 wI1E1 wE2I2 wI2E2 wE1E2 wE2E1) φ H z =
      wcReducedCharExpr τbar
        (schemeAAlpha (φ 0) (φ 1) (φ 2) (φ 3) wE1I1 wI1E1 wE2I2 wI2E2 wE1E2 wE2E1)
        (schemeABeta (φ 0) (φ 1) (φ 2) (φ 3) wE1I1 wI1E1 wE2I2 wI2E2) H z := by
  rw [wcCharDet_def, Matrix.det_fin_four_quartic_routh_hurwitz]
  simp only [wcCharMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, Matrix.diagonal_mul, schemeAMatrix, Matrix.of_apply, smul_eq_mul,
    Complex.coe_algebraMap, schemeAAlpha, schemeABeta, wcReducedCharExpr_def]
  norm_num
  ring

/-- Characteristic determinant identity `\eqref{chareq_general}` for Scheme B (`I₁ ↔ I₂`). -/
theorem wcCharDet_schemeB (τbar : ℝ) (φ : Fin 4 → ℝ)
    (wE1I1 wI1E1 wE2I2 wI2E2 wI1I2 wI2I1 : ℝ) (H z : ℂ) :
    wcCharDet τbar (schemeBMatrix wE1I1 wI1E1 wE2I2 wI2E2 wI1I2 wI2I1) φ H z =
      wcReducedCharExpr τbar
        (schemeBAlpha (φ 0) (φ 1) (φ 2) (φ 3) wE1I1 wI1E1 wE2I2 wI2E2 wI1I2 wI2I1)
        (schemeBBeta (φ 0) (φ 1) (φ 2) (φ 3) wE1I1 wI1E1 wE2I2 wI2E2) H z := by
  rw [wcCharDet_def, Matrix.det_fin_four_quartic_routh_hurwitz]
  simp only [wcCharMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, Matrix.diagonal_mul, schemeBMatrix, Matrix.of_apply, smul_eq_mul,
    Complex.coe_algebraMap, schemeBAlpha, schemeBBeta, wcReducedCharExpr_def]
  norm_num
  ring

/-- Characteristic determinant identity `\eqref{chareq_general}` for Scheme C
(`E₁ → I₂, E₂ → I₁`). -/
theorem wcCharDet_schemeC (τbar : ℝ) (φ : Fin 4 → ℝ)
    (wE1I1 wI1E1 wE2I2 wI2E2 wI1E2 wI2E1 : ℝ) (H z : ℂ) :
    wcCharDet τbar (schemeCMatrix wE1I1 wI1E1 wE2I2 wI2E2 wI1E2 wI2E1) φ H z =
      wcReducedCharExpr τbar
        (schemeCAlpha (φ 0) (φ 1) (φ 2) (φ 3) wE1I1 wI1E1 wE2I2 wI2E2)
        (schemeCBeta (φ 0) (φ 1) (φ 2) (φ 3) wE1I1 wI1E1 wE2I2 wI2E2 wI1E2 wI2E1) H z := by
  rw [wcCharDet_def, Matrix.det_fin_four_quartic_routh_hurwitz]
  simp only [wcCharMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, Matrix.diagonal_mul, schemeCMatrix, Matrix.of_apply, smul_eq_mul,
    Complex.coe_algebraMap, schemeCAlpha, schemeCBeta, wcReducedCharExpr_def]
  norm_num
  ring

/-- Characteristic determinant identity `\eqref{chareq_general}` for Scheme D
(`I₁ → E₂, I₂ → E₁`). -/
theorem wcCharDet_schemeD (τbar : ℝ) (φ : Fin 4 → ℝ)
    (wE1I1 wI1E1 wE2I2 wI2E2 wE1I2 wE2I1 : ℝ) (H z : ℂ) :
    wcCharDet τbar (schemeDMatrix wE1I1 wI1E1 wE2I2 wI2E2 wE1I2 wE2I1) φ H z =
      wcReducedCharExpr τbar
        (schemeDAlpha (φ 0) (φ 1) (φ 2) (φ 3) wE1I1 wI1E1 wE2I2 wI2E2)
        (schemeDBeta (φ 0) (φ 1) (φ 2) (φ 3) wE1I1 wI1E1 wE2I2 wI2E2 wE1I2 wE2I1) H z := by
  rw [wcCharDet_def, Matrix.det_fin_four_quartic_routh_hurwitz]
  simp only [wcCharMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, Matrix.diagonal_mul, schemeDMatrix, Matrix.of_apply, smul_eq_mul,
    Complex.coe_algebraMap, schemeDAlpha, schemeDBeta, wcReducedCharExpr_def]
  norm_num
  ring

/-- Sign characterization for Scheme C (`main2.tex` line 197): under traditional E/I signs
(`φ_j > 0`, `w_{I₁E₁}, w_{I₂E₂} > 0`, `w_{E₁I₁}, w_{E₂I₂} < 0`), `α_C < 0`, and `β_C < 0` if
and only if `w_{I₁E₁} * w_{I₂E₂} < w_{I₂E₁} * w_{I₁E₂}`. -/
theorem schemeC_sign_iff {φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 wI1E2 wI2E1 : ℝ}
    (hφ1 : 0 < φ1) (hφ2 : 0 < φ2) (hφ3 : 0 < φ3) (hφ4 : 0 < φ4)
    (hw12 : wE1I1 < 0) (hw21 : 0 < wI1E1) (hw34 : wE2I2 < 0) (hw43 : 0 < wI2E2) :
    schemeCAlpha φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 < 0 ∧
      (schemeCBeta φ1 φ2 φ3 φ4 wE1I1 wI1E1 wE2I2 wI2E2 wI1E2 wI2E1 < 0 ↔
        wI1E1 * wI2E2 < wI2E1 * wI1E2) := by
  refine ⟨?_, ?_⟩
  · dsimp [schemeCAlpha]
    have h34 : 0 < φ3 * φ4 := mul_pos hφ3 hφ4
    have hw34' : wE2I2 * wI2E2 < 0 := mul_neg_of_neg_of_pos hw34 hw43
    have h12 : 0 < φ1 * φ2 := mul_pos hφ1 hφ2
    have hw12' : wE1I1 * wI1E1 < 0 := mul_neg_of_neg_of_pos hw12 hw21
    have hterm1 : (φ3 * φ4) * (wE2I2 * wI2E2) < 0 := mul_neg_of_pos_of_neg h34 hw34'
    have hterm2 : (φ1 * φ2) * (wE1I1 * wI1E1) < 0 := mul_neg_of_pos_of_neg h12 hw12'
    linarith
  · dsimp [schemeCBeta]
    have hpos : 0 < φ1 * φ2 * φ3 * φ4 * wE2I2 * wE1I1 := by
      have hp1 : 0 < φ1 * φ2 * φ3 * φ4 := by positivity
      have hp2 : 0 < wE2I2 * wE1I1 := mul_pos_of_neg_of_neg hw34 hw12
      calc φ1 * φ2 * φ3 * φ4 * wE2I2 * wE1I1
          = (φ1 * φ2 * φ3 * φ4) * (wE2I2 * wE1I1) := by ring
        _ > 0 := mul_pos hp1 hp2
    rw [mul_neg_iff]
    constructor
    · rintro (⟨_, hlt⟩ | ⟨hneg, _⟩)
      · linarith
      · linarith
    · intro hlt
      exact Or.inl ⟨hpos, by linarith⟩

/-- Non-vacuity witness instantiating a concrete coupled Wilson–Cowan equilibrium and evaluating
the scheme determinant reduction and weak Gamma kernel Laplace transform. -/
theorem model_nonvacuity_witness :
    ∃ (τbar τ : ℝ) (F : Fin 4 → ℝ → ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
      (P xStar φ : Fin 4 → ℝ),
      0 < τbar ∧ 0 < τ ∧
      IsWcEquilibrium F C P xStar ∧
      (∀ j : Fin 4, HasDerivAt (F j) (φ j) ((C *ᵥ xStar) j + P j) ∧ 0 < φ j) ∧
      IsDelayKernel (weakGammaMeasure τ) ∧
      normLaplaceTransform (weakGammaMeasure τ) τ 0 = 1 := by
  let F : Fin 4 → ℝ → ℝ := fun _ u ↦ (1 + Real.exp (-u))⁻¹ - 1 / 2
  let C : Matrix (Fin 4) (Fin 4) ℝ := schemeAMatrix (-2) 1 (-2) 1 1 1
  have hWG : IsDelayKernel (weakGammaMeasure 4) := isDelayKernel_weakGammaMeasure (by norm_num)
  have hprob : IsProbabilityMeasure (weakGammaMeasure 4) := (isDelayKernel_iff.mp hWG).1
  refine ⟨15, 4, F, C, 0, 0, fun _ ↦ 1 / 4, by norm_num, by norm_num, ?_, ?_, hWG, ?_⟩
  · rw [isWcEquilibrium_iff]
    intro j
    simp [F]
    norm_num
  · intro j
    have hpt : (C *ᵥ (0 : Fin 4 → ℝ)) j + (0 : Fin 4 → ℝ) j = 0 := by simp
    rw [hpt]
    refine ⟨?_, by norm_num⟩
    have hexp : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (-u)) (-1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).neg.exp).const_add 1)
    have hinv : HasDerivAt (fun u : ℝ ↦ (1 + Real.exp (-u))⁻¹) (1 / 4) 0 := by
      convert HasDerivAt.inv hexp (by norm_num) using 1
      norm_num
    convert hinv.sub_const (1 / 2 : ℝ) using 1
  · exact normLaplaceTransform_zero (weakGammaMeasure 4) 4

end Papers.arxiv_2307_06628
