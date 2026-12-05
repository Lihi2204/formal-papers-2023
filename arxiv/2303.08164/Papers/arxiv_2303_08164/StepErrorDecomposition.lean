module

/- Source paper attribution (adapted work):
   Authors: Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala.
   Title: An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
     Distribution Networks.
   Source: arXiv:2303.08164 (v1, 2023-03-14; https://arxiv.org/abs/2303.08164).
   Copyright © 2023 Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala (rights retained by the authors).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Notice: The source work is provided without warranty (see CC BY 4.0 Section 5). These
     Lean 4 formalization modules and accompanying documentation are an AI-generated adapted
     work derived from the source preprint. This adaptation does not imply endorsement by the
     authors or licensors. -/

public import Papers.arxiv_2303_08164.FeedbackController
public import Papers.arxiv_2303_08164.ProblemFormulation
public import Papers.arxiv_2303_08164.WlsEstimator

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Taylor Expansion, Step Error Decomposition, and Excitation Bridge

Formalization of the Section IV/VI Taylor-series affine reductions, controller step-error
decomposition, and Section V-to-Section IV orthogonal-complement persistent-excitation bridge
from Domínguez-García, Zholbaryssov, Amuda, and Ajala, *An Online Feedback Optimization Approach
to Voltage Regulation in Inverter-Based Power Distribution Networks* (`arXiv:2303.08164v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section IV and Section VI Taylor expansions and affine reduction** (eqs (15)–(16), (34)–(36)):
   `Papers.arxiv_2303_08164.muShift`, `Papers.arxiv_2303_08164.linearVoltageMap_muShift_self`,
   `Papers.arxiv_2303_08164.taylorRemainder`,
   `Papers.arxiv_2303_08164.exogenousModel_eq_linearVoltageMap_add_taylorRemainder`,
   `Papers.arxiv_2303_08164.exogenousModel_affine_eq_linearVoltageMap`,
   `Papers.arxiv_2303_08164.taylorRemainder_isLittleO`, and
   `Papers.arxiv_2303_08164.deltaV_taylor_isLittleO`.
2. **Step error and gradient decomposition** (eq (38), lines 488–492):
   `Papers.arxiv_2303_08164.feedbackStepError`,
   `Papers.arxiv_2303_08164.feedbackStepLinear_eq`,
   `Papers.arxiv_2303_08164.modifiedStep_eq_boxClamp_grad_add_error`, and
   `Papers.arxiv_2303_08164.onlineFeedbackNext_true_eq_boxClamp_grad_add_error`.
3. **Modification M3 orthogonal-complement excitation bridge**:
   `Papers.arxiv_2303_08164.wlsGram_posDef_of_rowSpace_add_nullSpace_span` and
   `Papers.arxiv_2303_08164.wlsGram_posDef_of_rowSpace_span_add_nullSpace_step`.
4. **Multi-bus non-vacuity witness**:
   `Papers.arxiv_2303_08164.exists_feedbackController_nontrivial_witness`.

## Main declarations

- `Papers.arxiv_2303_08164.muShift`, `muShift_def`, `muShift_apply`, `muShift_self`,
  `linearVoltageMap_muShift_self`.
- `Papers.arxiv_2303_08164.taylorRemainder`, `taylorRemainder_def`,
  `exogenousModel_eq_linearVoltageMap_add_taylorRemainder`,
  `exogenousModel_affine_eq_linearVoltageMap`, `taylorRemainder_isLittleO`,
  `deltaV_taylor_isLittleO`.
- `Papers.arxiv_2303_08164.feedbackStepError`, `feedbackStepError_def`,
  `feedbackStepError_apply`, `feedbackStepError_zero_alpha`, `feedbackStepLinear_eq`,
  `modifiedStep_eq_boxClamp_grad_add_error`,
  `onlineFeedbackNext_true_eq_boxClamp_grad_add_error`.
- `Papers.arxiv_2303_08164.wlsGram_posDef_of_rowSpace_add_nullSpace_span`,
  `Papers.arxiv_2303_08164.wlsGram_posDef_of_rowSpace_span_add_nullSpace_step`.
- `Papers.arxiv_2303_08164.exists_feedbackController_nontrivial_witness`.

## Source correspondence

Anchored to `ACC_2023_Extended_Voltage_control.tex` (`v1`):

- Section IV (eqs (15)–(16)): `deltaV_taylor_isLittleO`.
- Section V (lines 376–391): `wlsGram_posDef_of_rowSpace_add_nullSpace_span`,
  `wlsGram_posDef_of_rowSpace_span_add_nullSpace_step`.
- Section VI (lines 408–422, eqs (34)–(36)): `muShift`, `linearVoltageMap_muShift_self`,
  `taylorRemainder`, `exogenousModel_eq_linearVoltageMap_add_taylorRemainder`,
  `exogenousModel_affine_eq_linearVoltageMap`, `taylorRemainder_isLittleO`.
- Section VI (lines 486–492, eq (38)): `feedbackStepError`,
  `feedbackStepLinear_eq`, `modifiedStep_eq_boxClamp_grad_add_error`,
  `onlineFeedbackNext_true_eq_boxClamp_grad_add_error`.
-/

public section

open Filter Finset Matrix Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2303_08164

/-! ### 1. Section VI Taylor Expansion and Affine Reduction -/

section TaylorExpansion

variable {n m d : ℕ}

/-- Operating-point shift `μ_k = v^* - Sφ q₀ + Sw (w_k^∘ - w₀^∘)` in the Section VI
linearized voltage model (eq (36)). -/
@[expose] noncomputable def muShift (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (Sw : Matrix (Fin n) (Fin d) ℝ) (vStar : EuclideanSpace ℝ (Fin n))
    (q₀ : EuclideanSpace ℝ (Fin m)) (w₀ wCirc : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) :=
  vStar - Sφ.toEuclideanLin q₀ + Sw.toEuclideanLin (wCirc - w₀)

/-- Definitional unfolding of `muShift`. -/
theorem muShift_def (Sφ : Matrix (Fin n) (Fin m) ℝ) (Sw : Matrix (Fin n) (Fin d) ℝ)
    (vStar : EuclideanSpace ℝ (Fin n)) (q₀ : EuclideanSpace ℝ (Fin m))
    (w₀ wCirc : EuclideanSpace ℝ (Fin d)) :
    muShift Sφ Sw vStar q₀ w₀ wCirc =
      vStar - Sφ.toEuclideanLin q₀ + Sw.toEuclideanLin (wCirc - w₀) := by
  rfl

/-- Coordinatewise evaluation of `muShift`. -/
@[simp, grind =]
theorem muShift_apply (Sφ : Matrix (Fin n) (Fin m) ℝ) (Sw : Matrix (Fin n) (Fin d) ℝ)
    (vStar : EuclideanSpace ℝ (Fin n)) (q₀ : EuclideanSpace ℝ (Fin m))
    (w₀ wCirc : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    muShift Sφ Sw vStar q₀ w₀ wCirc i =
      vStar i - Sφ.toEuclideanLin q₀ i + Sw.toEuclideanLin (wCirc - w₀) i := by
  rfl

/-- Specialization of `muShift` when the nominal exogenous input `wCirc` equals `w₀`. -/
@[simp]
theorem muShift_self (Sφ : Matrix (Fin n) (Fin m) ℝ) (Sw : Matrix (Fin n) (Fin d) ℝ)
    (vStar : EuclideanSpace ℝ (Fin n)) (q₀ : EuclideanSpace ℝ (Fin m))
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    muShift Sφ Sw vStar q₀ w₀ w₀ = vStar - Sφ.toEuclideanLin q₀ := by
  simp [muShift_def]

/-- Evaluating `linearVoltageMap` at the nominal operating point `(q₀, 0)` with
`μ₀ = muShift Sφ Sw vStar q₀ w₀ w₀` recovers `vStar` (Section II eq (6) and Section VI
eqs (35)–(36) at `k = 0`). -/
theorem linearVoltageMap_muShift_self (Sφ : Matrix (Fin n) (Fin m) ℝ)
    (Sw : Matrix (Fin n) (Fin d) ℝ) (vStar : EuclideanSpace ℝ (Fin n))
    (q₀ : EuclideanSpace ℝ (Fin m)) (w₀ : EuclideanSpace ℝ (Fin d)) :
    linearVoltageMap Sφ Sw (muShift Sφ Sw vStar q₀ w₀ w₀) q₀ 0 = vStar := by
  simp [linearVoltageMap_apply, muShift_self]

/-- Higher-order Taylor remainder `η_k = h_k(q, ξ) - (Sφ q + Sw ξ + μ_k)` between
`exogenousModel` and `linearVoltageMap` around `(q₀, w₀)` (eq (35)). -/
@[expose] noncomputable def taylorRemainder
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (Sφ : Matrix (Fin n) (Fin m) ℝ) (Sw : Matrix (Fin n) (Fin d) ℝ)
    (vStar : EuclideanSpace ℝ (Fin n)) (q₀ : EuclideanSpace ℝ (Fin m))
    (w₀ wCirc : EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  exogenousModel h wCirc q ξ -
    linearVoltageMap Sφ Sw (muShift Sφ Sw vStar q₀ w₀ wCirc) q ξ

/-- Definitional unfolding of `taylorRemainder`. -/
theorem taylorRemainder_def
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (Sφ : Matrix (Fin n) (Fin m) ℝ) (Sw : Matrix (Fin n) (Fin d) ℝ)
    (vStar : EuclideanSpace ℝ (Fin n)) (q₀ : EuclideanSpace ℝ (Fin m))
    (w₀ wCirc : EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    taylorRemainder h Sφ Sw vStar q₀ w₀ wCirc q ξ =
      exogenousModel h wCirc q ξ -
        linearVoltageMap Sφ Sw (muShift Sφ Sw vStar q₀ w₀ wCirc) q ξ := by
  rfl

/-- Exact decomposition `exogenousModel h wCirc q ξ = linearVoltageMap Sφ Sw μ_k q ξ + η_k`
(eq (35)). -/
theorem exogenousModel_eq_linearVoltageMap_add_taylorRemainder
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (Sφ : Matrix (Fin n) (Fin m) ℝ) (Sw : Matrix (Fin n) (Fin d) ℝ)
    (vStar : EuclideanSpace ℝ (Fin n)) (q₀ : EuclideanSpace ℝ (Fin m))
    (w₀ wCirc : EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    exogenousModel h wCirc q ξ =
      linearVoltageMap Sφ Sw (muShift Sφ Sw vStar q₀ w₀ wCirc) q ξ +
        taylorRemainder h Sφ Sw vStar q₀ w₀ wCirc q ξ := by
  rw [taylorRemainder_def]
  abel

/-- When `h` is globally affine around `(q₀, w₀)` with value `vStar` and Jacobians `Sφ`, `Sw`,
`exogenousModel h wCirc q ξ` coincides with `linearVoltageMap Sφ Sw (muShift ...) q ξ`
(i.e., `taylorRemainder = 0`). -/
theorem exogenousModel_affine_eq_linearVoltageMap
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {Sφ : Matrix (Fin n) (Fin m) ℝ} {Sw : Matrix (Fin n) (Fin d) ℝ}
    {vStar : EuclideanSpace ℝ (Fin n)} {q₀ : EuclideanSpace ℝ (Fin m)}
    {w₀ : EuclideanSpace ℝ (Fin d)} (wCirc : EuclideanSpace ℝ (Fin d))
    (hh : ∀ q w, h q w = vStar + Sφ.toEuclideanLin (q - q₀) + Sw.toEuclideanLin (w - w₀))
    (q : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin d)) :
    exogenousModel h wCirc q ξ =
      linearVoltageMap Sφ Sw (muShift Sφ Sw vStar q₀ w₀ wCirc) q ξ := by
  rw [exogenousModel_apply, hh q (wCirc + ξ), linearVoltageMap_apply, muShift_def]
  have hq : Sφ.toEuclideanLin (q - q₀) = Sφ.toEuclideanLin q - Sφ.toEuclideanLin q₀ :=
    map_sub Sφ.toEuclideanLin q q₀
  have hw : Sw.toEuclideanLin (wCirc + ξ - w₀) =
      Sw.toEuclideanLin ξ + Sw.toEuclideanLin (wCirc - w₀) := by
    rw [show wCirc + ξ - w₀ = ξ + (wCirc - w₀) by abel, map_add]
  rw [hq, hw]
  abel

/-- First-order Taylor remainder bound: when `h` is Fréchet differentiable at `(q₀, w₀)` with
value `vStar` and partial derivatives `Sφ`, `Sw`, the remainder at `wCirc = w₀` satisfies
`taylorRemainder h Sφ Sw vStar q₀ w₀ w₀ p.1 p.2 = o(p - (q₀, 0))` as `p → (q₀, 0)`. -/
theorem taylorRemainder_isLittleO
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {Sφ : Matrix (Fin n) (Fin m) ℝ} {Sw : Matrix (Fin n) (Fin d) ℝ}
    {vStar : EuclideanSpace ℝ (Fin n)} {q₀ : EuclideanSpace ℝ (Fin m)}
    {w₀ : EuclideanSpace ℝ (Fin d)} (hvStar : h q₀ w₀ = vStar)
    (hh : HasFDerivAt (Function.uncurry h)
      (Sφ.toEuclideanLin.toContinuousLinearMap.coprod Sw.toEuclideanLin.toContinuousLinearMap)
      (q₀, w₀)) :
    Asymptotics.IsLittleO (𝓝 (q₀, (0 : EuclideanSpace ℝ (Fin d))))
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦
        taylorRemainder h Sφ Sw vStar q₀ w₀ w₀ p.1 p.2)
      (fun p ↦ p - (q₀, (0 : EuclideanSpace ℝ (Fin d)))) := by
  let E := EuclideanSpace ℝ (Fin m)
  let F := EuclideanSpace ℝ (Fin d)
  let L₁ : E →L[ℝ] EuclideanSpace ℝ (Fin n) := Sφ.toEuclideanLin.toContinuousLinearMap
  let L₂ : F →L[ℝ] EuclideanSpace ℝ (Fin n) := Sw.toEuclideanLin.toContinuousLinearMap
  have hshift : HasFDerivAt (fun p : E × F ↦ (p.1, w₀ + p.2))
      ((ContinuousLinearMap.fst ℝ E F).prod (ContinuousLinearMap.snd ℝ E F))
      (q₀, (0 : F)) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_add w₀)
  have hh0 : HasFDerivAt (Function.uncurry h) (L₁.coprod L₂)
      ((fun p : E × F ↦ (p.1, w₀ + p.2)) (q₀, (0 : F))) := by
    simpa [add_zero] using hh
  have hcomp := (hh0.comp (q₀, (0 : F)) hshift).isLittleO
  have hfun : (fun p : E × F ↦
      (Function.uncurry h ∘ fun p : E × F ↦ (p.1, w₀ + p.2)) p -
        (Function.uncurry h ∘ fun p : E × F ↦ (p.1, w₀ + p.2)) (q₀, (0 : F)) -
        ((L₁.coprod L₂).comp
          ((ContinuousLinearMap.fst ℝ E F).prod (ContinuousLinearMap.snd ℝ E F)))
          (p - (q₀, (0 : F)))) =
      fun p : E × F ↦ taylorRemainder h Sφ Sw vStar q₀ w₀ w₀ p.1 p.2 := by
    ext p i
    simp only [Function.comp_apply, Function.uncurry_apply_pair, add_zero, hvStar,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coprod_apply, LinearMap.coe_toContinuousLinearMap', L₁, L₂,
      taylorRemainder_def, exogenousModel_apply, linearVoltageMap_apply, muShift_self,
      map_sub, map_zero, PiLp.sub_apply, PiLp.add_apply]
    ring
  rw [hfun] at hcomp
  exact hcomp

/-- First-order incremental Taylor remainder bound around `(qPrev, ξPrev)` (Section IV eqs
(15)–(16)): when `h` is Fréchet differentiable at `(qPrev, ξPrev)` with partial Jacobians `S` and
`Sw`, the incremental remainder
`Δv - S Δq - Sw Δξ = h (qPrev + Δq) (ξPrev + Δξ) - h qPrev ξPrev - S Δq - Sw Δξ` is
`o((Δq, Δξ))` as `(Δq, Δξ) → (0, 0)`. -/
theorem deltaV_taylor_isLittleO
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin m) ℝ} {Sw : Matrix (Fin n) (Fin d) ℝ}
    {qPrev : EuclideanSpace ℝ (Fin m)} {ξPrev : EuclideanSpace ℝ (Fin d)}
    (hh : HasFDerivAt (Function.uncurry h)
      (S.toEuclideanLin.toContinuousLinearMap.coprod Sw.toEuclideanLin.toContinuousLinearMap)
      (qPrev, ξPrev)) :
    Asymptotics.IsLittleO (𝓝 ((0 : EuclideanSpace ℝ (Fin m)), (0 : EuclideanSpace ℝ (Fin d))))
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦
        h (qPrev + p.1) (ξPrev + p.2) - h qPrev ξPrev -
          S.toEuclideanLin p.1 - Sw.toEuclideanLin p.2)
      (fun p ↦ p) := by
  let E := EuclideanSpace ℝ (Fin m)
  let F := EuclideanSpace ℝ (Fin d)
  let L₁ : E →L[ℝ] EuclideanSpace ℝ (Fin n) := S.toEuclideanLin.toContinuousLinearMap
  let L₂ : F →L[ℝ] EuclideanSpace ℝ (Fin n) := Sw.toEuclideanLin.toContinuousLinearMap
  have hshift : HasFDerivAt (fun p : E × F ↦ (qPrev + p.1, ξPrev + p.2))
      ((ContinuousLinearMap.fst ℝ E F).prod (ContinuousLinearMap.snd ℝ E F))
      ((0 : E), (0 : F)) :=
    (hasFDerivAt_fst.const_add qPrev).prodMk (hasFDerivAt_snd.const_add ξPrev)
  have hh0 : HasFDerivAt (Function.uncurry h) (L₁.coprod L₂)
      ((fun p : E × F ↦ (qPrev + p.1, ξPrev + p.2)) ((0 : E), (0 : F))) := by
    simpa [add_zero] using hh
  have hcomp := (hh0.comp ((0 : E), (0 : F)) hshift).isLittleO
  have hfun : (fun p : E × F ↦
      (Function.uncurry h ∘ fun p : E × F ↦ (qPrev + p.1, ξPrev + p.2)) p -
        (Function.uncurry h ∘ fun p : E × F ↦ (qPrev + p.1, ξPrev + p.2)) ((0 : E), (0 : F)) -
        ((L₁.coprod L₂).comp
          ((ContinuousLinearMap.fst ℝ E F).prod (ContinuousLinearMap.snd ℝ E F)))
          (p - ((0 : E), (0 : F)))) =
      fun p : E × F ↦
        h (qPrev + p.1) (ξPrev + p.2) - h qPrev ξPrev -
          S.toEuclideanLin p.1 - Sw.toEuclideanLin p.2 := by
    ext p i
    simp only [Function.comp_apply, Function.uncurry_apply_pair, add_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coprod_apply, Prod.fst_sub, Prod.snd_sub, sub_zero,
      LinearMap.coe_toContinuousLinearMap', L₁, L₂, PiLp.sub_apply, PiLp.add_apply]
    ring
  have hid : (fun p : E × F ↦ p - ((0 : E), (0 : F))) = fun p : E × F ↦ p := by
    ext p <;> simp
  rw [hfun, hid] at hcomp
  exact hcomp

end TaylorExpansion

/-! ### 2. Step Error and Gradient Decomposition -/

section StepErrorDecomposition

variable {n m d : ℕ}

/-- Controller step perturbation `ζ` (line 492 (eq (38))):
`Sφᵀ (Sw ξ) + Sφᵀ η + (Sφ - Shat)ᵀ (vStar - v) - α • ν`. -/
@[expose] noncomputable def feedbackStepError (Sφ Shat : Matrix (Fin n) (Fin m) ℝ)
    (Sw : Matrix (Fin n) (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (η vStar v : EuclideanSpace ℝ (Fin n)) (α : ℝ) (ν : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  Sφᵀ.toEuclideanLin (Sw.toEuclideanLin ξ) + Sφᵀ.toEuclideanLin η +
    (Sφ - Shat)ᵀ.toEuclideanLin (vStar - v) - α • ν

/-- Definitional unfolding of `feedbackStepError`. -/
theorem feedbackStepError_def (Sφ Shat : Matrix (Fin n) (Fin m) ℝ)
    (Sw : Matrix (Fin n) (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (η vStar v : EuclideanSpace ℝ (Fin n)) (α : ℝ) (ν : EuclideanSpace ℝ (Fin m)) :
    feedbackStepError Sφ Shat Sw ξ η vStar v α ν =
      Sφᵀ.toEuclideanLin (Sw.toEuclideanLin ξ) + Sφᵀ.toEuclideanLin η +
        (Sφ - Shat)ᵀ.toEuclideanLin (vStar - v) - α • ν := by
  rfl

/-- Coordinatewise evaluation of `feedbackStepError`. -/
@[simp, grind =]
theorem feedbackStepError_apply (Sφ Shat : Matrix (Fin n) (Fin m) ℝ)
    (Sw : Matrix (Fin n) (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (η vStar v : EuclideanSpace ℝ (Fin n)) (α : ℝ) (ν : EuclideanSpace ℝ (Fin m))
    (i : Fin m) :
    feedbackStepError Sφ Shat Sw ξ η vStar v α ν i =
      Sφᵀ.toEuclideanLin (Sw.toEuclideanLin ξ) i + Sφᵀ.toEuclideanLin η i +
        (Sφ - Shat)ᵀ.toEuclideanLin (vStar - v) i - α * ν i := by
  rfl

/-- Specialization of `feedbackStepError` at `α = 0` (`pe = true`), where the null-space
perturbation vanishes. -/
@[simp]
theorem feedbackStepError_zero_alpha (Sφ Shat : Matrix (Fin n) (Fin m) ℝ)
    (Sw : Matrix (Fin n) (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (η vStar v : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin m)) :
    feedbackStepError Sφ Shat Sw ξ η vStar v 0 ν =
      Sφᵀ.toEuclideanLin (Sw.toEuclideanLin ξ) + Sφᵀ.toEuclideanLin η +
        (Sφ - Shat)ᵀ.toEuclideanLin (vStar - v) := by
  simp [feedbackStepError_def]

/-- Linear step error decomposition (eq (38) (lines 488–490)): when
`v = Sφ q + Sw ξ + μc + η`, the unprojected controller step
`q + γ • Shatᵀ (vStar - v) + (γ * α) • ν` equals
`q - γ • (voltageRegGrad Sφ μc vStar q + feedbackStepError Sφ Shat Sw ξ η vStar v α ν)`. -/
theorem feedbackStepLinear_eq (γ : ℝ) (Sφ Shat : Matrix (Fin n) (Fin m) ℝ)
    (Sw : Matrix (Fin n) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin d)) (μc η vStar v : EuclideanSpace ℝ (Fin n))
    (α : ℝ) (ν : EuclideanSpace ℝ (Fin m))
    (hv : v = Sφ.toEuclideanLin q + Sw.toEuclideanLin ξ + μc + η) :
    q + γ • Shatᵀ.toEuclideanLin (vStar - v) + (γ * α) • ν =
      q - γ • (voltageRegGrad Sφ μc vStar q +
        feedbackStepError Sφ Shat Sw ξ η vStar v α ν) := by
  have hsub : (Sφ - Shat)ᵀ.toEuclideanLin (vStar - v) =
      Sφᵀ.toEuclideanLin (vStar - v) - Shatᵀ.toEuclideanLin (vStar - v) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.transpose_sub]
  have hresid : vStar - v = (vStar - (Sφ.toEuclideanLin q + μc)) - (Sw.toEuclideanLin ξ + η) := by
    rw [hv]
    abel
  have hSφ : Sφᵀ.toEuclideanLin (vStar - v) =
      -(voltageRegGrad Sφ μc vStar q) -
        (Sφᵀ.toEuclideanLin (Sw.toEuclideanLin ξ) + Sφᵀ.toEuclideanLin η) := by
    rw [hresid, map_sub, map_add, voltageRegGrad_apply, neg_neg]
  have hgrad_err : voltageRegGrad Sφ μc vStar q + feedbackStepError Sφ Shat Sw ξ η vStar v α ν =
      -(Shatᵀ.toEuclideanLin (vStar - v)) - α • ν := by
    rw [feedbackStepError_def, hsub, hSφ]
    abel
  rw [hgrad_err, smul_sub, smul_neg, smul_smul]
  abel

/-- Box-projected gradient-plus-error decomposition matching eq (38) (lines 488–490). -/
theorem modifiedStep_eq_boxClamp_grad_add_error (γ : ℝ) (Sφ Shat : Matrix (Fin n) (Fin m) ℝ)
    (Sw : Matrix (Fin n) (Fin d) ℝ) (q l u ηLo ηHi : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin d)) (μc η vStar v : EuclideanSpace ℝ (Fin n))
    (α : ℝ) (ν : EuclideanSpace ℝ (Fin m))
    (hv : v = Sφ.toEuclideanLin q + Sw.toEuclideanLin ξ + μc + η) :
    boxClamp (l + ηLo) (u - ηHi) (q + γ • Shatᵀ.toEuclideanLin (vStar - v) + (γ * α) • ν) =
      boxClamp (l + ηLo) (u - ηHi)
        (q - γ • (voltageRegGrad Sφ μc vStar q +
          feedbackStepError Sφ Shat Sw ξ η vStar v α ν)) := by
  rw [feedbackStepLinear_eq γ Sφ Shat Sw q ξ μc η vStar v α ν hv]

/-- Exact gradient-plus-error identity for `onlineFeedbackNext` in the persistently-exciting
branch (`pe = true`) with `c = 0`. -/
theorem onlineFeedbackNext_true_eq_boxClamp_grad_add_error (γ : ℝ)
    (Sφ Shat : Matrix (Fin n) (Fin m) ℝ) (Sw : Matrix (Fin n) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (q l u ηLo ηHi : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin d)) (μc η vStar v : EuclideanSpace ℝ (Fin n))
    (α : ℝ) (ν : EuclideanSpace ℝ (Fin m))
    (hv : v = Sφ.toEuclideanLin q + Sw.toEuclideanLin ξ + μc + η) :
    onlineFeedbackNext true γ 0 Shat (vStar - v) z q l u ηLo ηHi α ν =
      boxClamp (l + ηLo) (u - ηHi)
        (q - γ • (voltageRegGrad Sφ μc vStar q +
          feedbackStepError Sφ Shat Sw ξ η vStar v 0 ν)) := by
  rw [onlineFeedbackNext_true, modifiedStepTilde_eq_sub, zero_smul, add_zero]
  have hlin := feedbackStepLinear_eq γ Sφ Shat Sw q ξ μc η vStar v 0 ν hv
  rw [mul_zero, zero_smul, add_zero] at hlin
  rw [hlin]

end StepErrorDecomposition

/-! ### 3. Modification M3 Orthogonal-Complement Excitation Bridge -/

section ExcitationBridge

/-- If the past reactive-power increments `{dq l | l ∈ Icc 1 k}` span both `rowSpace S` and
`nullSpace S` in `EuclideanSpace ℝ (Fin m)` and `0 < lam`, then `wlsGram lam dq k` is positive
definite. -/
theorem wlsGram_posDef_of_rowSpace_add_nullSpace_span {m n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {S : Matrix (Fin n) (Fin m) ℝ} {dq : ℕ → Fin m → ℝ} {k : ℕ}
    (hrow : rowSpace S ≤ Submodule.span ℝ (WithLp.toLp 2 '' (dq '' (Finset.Icc 1 k : Set ℕ))))
    (hnull : nullSpace S ≤ Submodule.span ℝ (WithLp.toLp 2 '' (dq '' (Finset.Icc 1 k : Set ℕ)))) :
    (wlsGram lam dq k).PosDef := by
  have htop : Submodule.span ℝ (WithLp.toLp 2 '' (dq '' (Finset.Icc 1 k : Set ℕ))) = ⊤ := by
    rw [← top_le_iff, ← rowSpace_sup_nullSpace_eq_top S]
    exact sup_le hrow hnull
  let ofLpLM : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := WithLp.ofLp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hspan : Submodule.span ℝ (dq '' (Finset.Icc 1 k : Set ℕ)) = ⊤ := by
    have hmap := congrArg (Submodule.map ofLpLM) htop
    rw [Submodule.map_span] at hmap
    have himg : ofLpLM '' (WithLp.toLp 2 '' (dq '' (Finset.Icc 1 k : Set ℕ))) =
        dq '' (Finset.Icc 1 k : Set ℕ) := by
      ext v
      constructor
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
        exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨WithLp.toLp 2 (dq a), ⟨dq a, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    have hrange : Submodule.map ofLpLM (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin m))) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      exact ⟨WithLp.toLp 2 v, trivial, rfl⟩
    rw [himg, hrange] at hmap
    exact hmap
  exact wlsGram_posDef_of_span_eq_top hlam hspan

/-- One-step Modification M3 null-space excitation bridge: if `{dq l | l ∈ Icc 1 k}` already
spans `rowSpace S`, `nullSpace S = Submodule.span ℝ {ν}` has dimension `1`, and step `k + 1`
satisfies `WithLp.toLp 2 (dq (k + 1)) = u + c • ν` with `u ∈ rowSpace S` and `c ≠ 0`, then
`wlsGram lam dq (k + 1)` is positive definite for `0 < lam`. -/
theorem wlsGram_posDef_of_rowSpace_span_add_nullSpace_step {m n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {S : Matrix (Fin n) (Fin m) ℝ} {dq : ℕ → Fin m → ℝ} {k : ℕ}
    (hrow : rowSpace S ≤ Submodule.span ℝ (WithLp.toLp 2 '' (dq '' (Finset.Icc 1 k : Set ℕ))))
    {ν u : EuclideanSpace ℝ (Fin m)} (hnull : nullSpace S = Submodule.span ℝ {ν})
    (hu : u ∈ rowSpace S) {c : ℝ} (hc : c ≠ 0)
    (hdq : WithLp.toLp 2 (dq (k + 1)) = u + c • ν) :
    (wlsGram lam dq (k + 1)).PosDef := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    Submodule.span ℝ (WithLp.toLp 2 '' (dq '' (Finset.Icc 1 (k + 1) : Set ℕ)))
  have hsub_set : (Finset.Icc 1 k : Set ℕ) ⊆ (Finset.Icc 1 (k + 1) : Set ℕ) := by
    intro l hl
    rw [Finset.mem_coe, Finset.mem_Icc] at hl ⊢
    exact ⟨hl.1, hl.2.trans (Nat.le_succ k)⟩
  have hmono : Submodule.span ℝ (WithLp.toLp 2 '' (dq '' (Finset.Icc 1 k : Set ℕ))) ≤ W :=
    Submodule.span_mono (Set.image_mono (Set.image_mono hsub_set))
  have hrow' : rowSpace S ≤ W := hrow.trans hmono
  have huW : u ∈ W := hrow' hu
  have hk1_mem : k + 1 ∈ (Finset.Icc 1 (k + 1) : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩)
  have hdqW : u + c • ν ∈ W := by
    rw [← hdq]
    exact Submodule.subset_span ⟨dq (k + 1), ⟨k + 1, hk1_mem, rfl⟩, rfl⟩
  have hsmulW : c • ν ∈ W := by
    have hsub : (u + c • ν) - u ∈ W := Submodule.sub_mem W hdqW huW
    simpa using hsub
  have hνW : ν ∈ W := (W.smul_mem_iff hc).mp hsmulW
  have hnull' : nullSpace S ≤ W := by
    rw [hnull, Submodule.span_singleton_le_iff_mem]
    exact hνW
  exact wlsGram_posDef_of_rowSpace_add_nullSpace_span hlam hrow' hnull'

end ExcitationBridge

/-! ### 4. Multi-Bus Non-Vacuity Witness -/

section Witnesses

private def witnessShat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private noncomputable def witnessSφ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else if i = j then 1 else 0

private lemma witnessShat_toEuclideanLin (x : EuclideanSpace ℝ (Fin 2)) :
    witnessShat.toEuclideanLin x = !₂[x 0, 0] := by
  ext i
  fin_cases i <;>
  · simp [witnessShat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma witnessShatTranspose_toEuclideanLin (y : EuclideanSpace ℝ (Fin 2)) :
    witnessShatᵀ.toEuclideanLin y = !₂[y 0, 0] := by
  ext i
  fin_cases i <;>
  · simp [witnessShat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Non-vacuity witness on a two-bus, two-DER (`n = 2, m = 2, d = 2`) system with rank-one
estimate `Shat = [[1, 0], [0, 0]]`, non-diagonal true sensitivity `Sφ = [[1, 1/2], [0, 1]]`,
nontrivial `nullSpace Shat` spanned by `!₂[0, 1]`, orthogonal decomposition of `!₂[3, -2]`,
Modification M1 `m1Disturbance` perturbation, Section VI operating-point shift `muShift` and
affine reduction `exogenousModel_affine_eq_linearVoltageMap`, M2/M3 box feasibility with
`a₂ = 1 / 2`, `uPert = 1 / 2 ∈ (0, 1)`, `b = 1 / 2`, `α = -1 / 4`, nontrivial step-error
decomposition via `feedbackStepLinear_eq`, and positive definiteness of `wlsGram lam dq 2` via
`wlsGram_posDef_of_rowSpace_span_add_nullSpace_step`. -/
theorem exists_feedbackController_nontrivial_witness :
    ∃ (Shat Sφ Sw : Matrix (Fin 2) (Fin 2) ℝ)
      (l u qPrev ηLo ηHi ν x uRow vNull : EuclideanSpace ℝ (Fin 2))
      (vStar μc ξ η v z w₀ wCirc : EuclideanSpace ℝ (Fin 2))
      (dq : ℕ → Fin 2 → ℝ)
      (γ c uPert a₂ b α lam : ℝ),
      Shat 0 0 = 1 ∧ Shat 0 1 = 0 ∧ Shat 1 0 = 0 ∧ Shat 1 1 = 0 ∧
      Sφ 0 0 = 1 ∧ Sφ 0 1 = (1 / 2 : ℝ) ∧ Sφ 1 0 = 0 ∧ Sφ 1 1 = 1 ∧ Sw = 1 ∧
      l = !₂[-1, -1] ∧ u = !₂[1, 1] ∧ qPrev = !₂[0, 0] ∧
      w₀ = !₂[1, 1] ∧ wCirc = !₂[2, 1] ∧
      ν = !₂[0, 1] ∧ ν ≠ 0 ∧ nullSpace Shat = Submodule.span ℝ {ν} ∧
      x = !₂[3, -2] ∧ uRow ∈ rowSpace Shat ∧ vNull ∈ nullSpace Shat ∧
      x = uRow + vNull ∧ ⟪uRow, vNull⟫_ℝ = 0 ∧
      m1Disturbance true uPert (vStar - v) = 0 ∧
      0 < uPert ∧ uPert < 1 ∧ z = m1Disturbance false uPert (vStar - v) ∧ z ≠ 0 ∧
      muShift Sφ Sw vStar qPrev w₀ wCirc = !₂[2, 1] ∧
      muShift Sφ Sw vStar qPrev w₀ w₀ = vStar - Sφ.toEuclideanLin qPrev ∧
      exogenousModel (fun q w ↦ vStar + Sφ.toEuclideanLin (q - qPrev) +
        Sw.toEuclideanLin (w - w₀)) wCirc qPrev ξ =
        linearVoltageMap Sφ Sw (muShift Sφ Sw vStar qPrev w₀ wCirc) qPrev ξ ∧
      a₂ = (1 / 2 : ℝ) ∧ b = (1 / 2 : ℝ) ∧ α = -(1 / 4 : ℝ) ∧ 0 < γ ∧ 0 < lam ∧
      qPrev ∈ reactivePowerBox l u ∧
      (∀ i, 0 ≤ ηLo i ∧ ηLo i ≤ a₂ * |l i - qPrev i|) ∧
      (∀ i, 0 ≤ ηHi i ∧ ηHi i ≤ a₂ * |u i - qPrev i|) ∧
      modifiedStepTilde γ c Shat (vStar - v) z qPrev l u ηLo ηHi + (γ * b) • ν ∈
        reactivePowerBox (l - qPrev) (u - qPrev) ∧
      modifiedStepTilde γ c Shat (vStar - v) z qPrev l u ηLo ηHi - (γ * b) • ν ∈
        reactivePowerBox (l - qPrev) (u - qPrev) ∧
      onlineFeedbackNext true γ c Shat (vStar - v) z qPrev l u ηLo ηHi α ν ∈
        reactivePowerBox l u ∧
      onlineFeedbackNext false γ c Shat (vStar - v) z qPrev l u ηLo ηHi α ν ∈
        reactivePowerBox l u ∧
      onlineFeedbackNext false γ c Shat (vStar - v) z qPrev l u ηLo ηHi α ν ≠
        onlineFeedbackNext true γ c Shat (vStar - v) z qPrev l u ηLo ηHi α ν ∧
      v = Sφ.toEuclideanLin qPrev + Sw.toEuclideanLin ξ + μc + η ∧
      qPrev + γ • Shatᵀ.toEuclideanLin (vStar - v) + (γ * α) • ν =
        qPrev - γ • (voltageRegGrad Sφ μc vStar qPrev +
          feedbackStepError Sφ Shat Sw ξ η vStar v α ν) ∧
      feedbackStepError Sφ Shat Sw ξ η vStar v α ν ≠ 0 ∧
      rowSpace Shat ≤ Submodule.span ℝ (WithLp.toLp 2 '' (dq '' (Finset.Icc 1 1 : Set ℕ))) ∧
      WithLp.toLp 2 (dq 2) =
        onlineFeedbackNext false γ c Shat (vStar - v) z qPrev l u ηLo ηHi α ν - qPrev ∧
      (wlsGram lam dq 2).PosDef := by
  let Sw : Matrix (Fin 2) (Fin 2) ℝ := 1
  let l : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
  let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let qPrev : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let ηLo : EuclideanSpace ℝ (Fin 2) := !₂[1 / 4, 1 / 4]
  let ηHi : EuclideanSpace ℝ (Fin 2) := !₂[1 / 4, 1 / 4]
  let ν : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let x : EuclideanSpace ℝ (Fin 2) := !₂[3, -2]
  let uRow : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
  let vNull : EuclideanSpace ℝ (Fin 2) := !₂[0, -2]
  let vStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let μc : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let ξ : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]
  let η : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
  let v : EuclideanSpace ℝ (Fin 2) :=
    witnessSφ.toEuclideanLin qPrev + Sw.toEuclideanLin ξ + μc + η
  let w₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let wCirc : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
  let γ : ℝ := 1 / 2
  let c : ℝ := 1 / 2
  let uPert : ℝ := 1 / 2
  let a₂ : ℝ := 1 / 2
  let b : ℝ := 1 / 2
  let α : ℝ := -(1 / 4)
  let lam : ℝ := 1 / 2
  let z : EuclideanSpace ℝ (Fin 2) := m1Disturbance false uPert (vStar - v)
  let qNext : EuclideanSpace ℝ (Fin 2) :=
    onlineFeedbackNext false γ c witnessShat (vStar - v) z qPrev l u ηLo ηHi α ν
  let dq : ℕ → Fin 2 → ℝ := fun t ↦ if t = 1 then ![1, 0] else (qNext - qPrev).ofLp
  have hShat_entries :
      witnessShat 0 0 = 1 ∧ witnessShat 0 1 = 0 ∧ witnessShat 1 0 = 0 ∧ witnessShat 1 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [witnessShat]
  have hSφ_entries :
      witnessSφ 0 0 = 1 ∧ witnessSφ 0 1 = (1 / 2 : ℝ) ∧
      witnessSφ 1 0 = 0 ∧ witnessSφ 1 1 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [witnessSφ]
  have hν_ne : ν ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun t : EuclideanSpace ℝ (Fin 2) ↦ t 1) h0
    simp [ν] at h1
  have hν_mem : ν ∈ nullSpace witnessShat := by
    rw [mem_nullSpace_iff, witnessShat_toEuclideanLin]
    ext i
    fin_cases i <;> simp [ν]
  have hnull_span : nullSpace witnessShat = Submodule.span ℝ {ν} := by
    apply le_antisymm
    · intro w hw
      rw [mem_nullSpace_iff, witnessShat_toEuclideanLin] at hw
      have hw0 : w 0 = 0 := by
        simpa using congr_arg (fun t : EuclideanSpace ℝ (Fin 2) ↦ t 0) hw
      have hw_eq : w = w 1 • ν := by
        ext i
        fin_cases i <;> simp [ν, hw0]
      rw [hw_eq]
      exact Submodule.smul_mem _ (w 1) (Submodule.subset_span (Set.mem_singleton ν))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hν_mem
  have huRow_mem : uRow ∈ rowSpace witnessShat := by
    rw [mem_rowSpace_iff]
    refine ⟨uRow, ?_⟩
    rw [witnessShatTranspose_toEuclideanLin]
    ext i
    fin_cases i <;> simp [uRow]
  have hvNull_mem : vNull ∈ nullSpace witnessShat := by
    rw [mem_nullSpace_iff, witnessShat_toEuclideanLin]
    ext i
    fin_cases i <;> simp [vNull]
  have hx_eq : x = uRow + vNull := by
    ext i
    fin_cases i <;> simp [x, uRow, vNull]
  have hinner : ⟪uRow, vNull⟫_ℝ = 0 :=
    inner_eq_zero_of_mem_rowSpace_of_mem_nullSpace huRow_mem hvNull_mem
  have hv_val : v = !₂[-1, 1] := by
    ext i
    fin_cases i <;>
    · simp [v, witnessSφ, Sw, qPrev, ξ, μc, η, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hz_val : z = !₂[-1, 0] := by
    ext i
    fin_cases i
    · simp [z, m1Disturbance_false, uPert, vStar, hv_val]
      norm_num
    · simp [z, m1Disturbance_false, uPert, vStar, hv_val]
  have hz_ne : z ≠ 0 := by
    intro h0
    have h0' : (-1 : ℝ) = 0 := by
      calc (-1 : ℝ) = z 0 := by simp [hz_val]
        _ = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
          congr_arg (fun t : EuclideanSpace ℝ (Fin 2) ↦ t 0) h0
        _ = 0 := by simp
    norm_num at h0'
  have hmu_val : muShift witnessSφ Sw vStar qPrev w₀ wCirc = !₂[2, 1] := by
    ext i
    fin_cases i <;>
    · simp [muShift_apply, witnessSφ, Sw, vStar, qPrev, w₀, wCirc,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have haff_ex :
      exogenousModel (fun q w ↦ vStar + witnessSφ.toEuclideanLin (q - qPrev) +
        Sw.toEuclideanLin (w - w₀)) wCirc qPrev ξ =
        linearVoltageMap witnessSφ Sw (muShift witnessSφ Sw vStar qPrev w₀ wCirc) qPrev ξ :=
    exogenousModel_affine_eq_linearVoltageMap wCirc (fun _ _ ↦ rfl) qPrev ξ
  have hqPrev_box : qPrev ∈ reactivePowerBox l u := by
    rw [mem_reactivePowerBox_iff]
    intro i
    fin_cases i <;> norm_num [l, u, qPrev]
  have hηLo_bnd : ∀ i, 0 ≤ ηLo i ∧ ηLo i ≤ a₂ * |l i - qPrev i| := by
    intro i
    fin_cases i <;> norm_num [ηLo, a₂, l, qPrev]
  have hηHi_bnd : ∀ i, 0 ≤ ηHi i ∧ ηHi i ≤ a₂ * |u i - qPrev i| := by
    intro i
    fin_cases i <;> norm_num [ηHi, a₂, u, qPrev]
  have htilde_val : modifiedStepTilde γ c witnessShat (vStar - v) z qPrev l u ηLo ηHi =
      !₂[3 / 4, 0] := by
    ext i
    rw [modifiedStepTilde_apply, witnessShatTranspose_toEuclideanLin, hv_val, hz_val]
    fin_cases i
    · simp [γ, c, vStar, l, u, qPrev, ηLo, ηHi]
      norm_num
    · simp [γ, c, vStar, l, u, qPrev, ηLo, ηHi]
      norm_num
  have hpos_mem : modifiedStepTilde γ c witnessShat (vStar - v) z qPrev l u ηLo ηHi +
      (γ * b) • ν ∈ reactivePowerBox (l - qPrev) (u - qPrev) := by
    rw [htilde_val, mem_reactivePowerBox_iff]
    intro i
    fin_cases i <;>
    · simp [γ, b, ν, l, u, qPrev]
      norm_num
  have hneg_mem : modifiedStepTilde γ c witnessShat (vStar - v) z qPrev l u ηLo ηHi -
      (γ * b) • ν ∈ reactivePowerBox (l - qPrev) (u - qPrev) := by
    rw [htilde_val, mem_reactivePowerBox_iff]
    intro i
    fin_cases i <;>
    · simp [γ, b, ν, l, u, qPrev]
      norm_num
  have htrue_mem : onlineFeedbackNext true γ c witnessShat (vStar - v) z qPrev l u ηLo ηHi α ν ∈
      reactivePowerBox l u :=
    onlineFeedbackNext_true_mem_box γ c witnessShat (vStar - v) z α ν hqPrev_box
      (by norm_num [a₂]) hηLo_bnd hηHi_bnd
  have hfalse_mem :
      onlineFeedbackNext false γ c witnessShat (vStar - v) z qPrev l u ηLo ηHi α ν ∈
        reactivePowerBox l u :=
    onlineFeedbackNext_false_mem_box γ c witnessShat (vStar - v) z
      (by norm_num [b]) (by norm_num [α, b]) hpos_mem hneg_mem
  have hpe_ne :
      onlineFeedbackNext false γ c witnessShat (vStar - v) z qPrev l u ηLo ηHi α ν ≠
        onlineFeedbackNext true γ c witnessShat (vStar - v) z qPrev l u ηLo ηHi α ν := by
    intro heq
    have h1 := congr_arg (fun t : EuclideanSpace ℝ (Fin 2) ↦ t 1) heq
    simp only [onlineFeedbackNext_false, onlineFeedbackNext_true, htilde_val, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, γ, α, ν] at h1
    norm_num at h1
  have hlin : qPrev + γ • witnessShatᵀ.toEuclideanLin (vStar - v) + (γ * α) • ν =
      qPrev - γ • (voltageRegGrad witnessSφ μc vStar qPrev +
        feedbackStepError witnessSφ witnessShat Sw ξ η vStar v α ν) :=
    feedbackStepLinear_eq γ witnessSφ witnessShat Sw qPrev ξ μc η vStar v α ν rfl
  have herr_ne : feedbackStepError witnessSφ witnessShat Sw ξ η vStar v α ν ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun t : EuclideanSpace ℝ (Fin 2) ↦ t 1) h0
    simp [feedbackStepError_apply, witnessSφ, witnessShat, Sw, ξ, η, vStar, hv_val, α, ν,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail,
      Function.swap] at h1
    norm_num at h1
  have hrow_span :
      rowSpace witnessShat ≤
        Submodule.span ℝ (WithLp.toLp 2 '' (dq '' (Finset.Icc 1 1 : Set ℕ))) := by
    intro w hw
    rw [mem_rowSpace_iff] at hw
    rcases hw with ⟨y, rfl⟩
    rw [witnessShatTranspose_toEuclideanLin]
    have hdq1 : WithLp.toLp 2 (dq 1) = !₂[1, 0] := by
      ext i
      fin_cases i <;> simp [dq]
    have hmem1 :
        WithLp.toLp 2 (dq 1) ∈ WithLp.toLp 2 '' (dq '' (Finset.Icc 1 1 : Set ℕ)) :=
      ⟨dq 1, ⟨1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩), rfl⟩, rfl⟩
    have hsmul : y 0 • WithLp.toLp 2 (dq 1) ∈
        Submodule.span ℝ (WithLp.toLp 2 '' (dq '' (Finset.Icc 1 1 : Set ℕ))) :=
      Submodule.smul_mem _ (y 0) (Submodule.subset_span hmem1)
    have heq_y : !₂[y 0, 0] = y 0 • WithLp.toLp 2 (dq 1) := by
      rw [hdq1]
      ext i
      fin_cases i <;> simp
    rwa [heq_y]
  have hdq2_eq : WithLp.toLp 2 (dq 2) = qNext - qPrev := by
    ext i
    fin_cases i <;> simp [dq]
  have huStep_mem :
      modifiedStepTilde γ c witnessShat (vStar - v) z qPrev l u ηLo ηHi ∈ rowSpace witnessShat := by
    rw [mem_rowSpace_iff]
    refine ⟨!₂[3 / 4, 0], ?_⟩
    rw [witnessShatTranspose_toEuclideanLin, htilde_val]
    ext i
    fin_cases i <;> simp
  have hdq2_decomp : WithLp.toLp 2 (dq 2) =
      modifiedStepTilde γ c witnessShat (vStar - v) z qPrev l u ηLo ηHi + (γ * α) • ν := by
    rw [hdq2_eq]
    simp only [qNext, onlineFeedbackNext_false]
    abel
  have hgram_pd : (wlsGram lam dq 2).PosDef :=
    wlsGram_posDef_of_rowSpace_span_add_nullSpace_step (by norm_num [lam]) hrow_span
      hnull_span huStep_mem (by norm_num [γ, α]) hdq2_decomp
  exact ⟨witnessShat, witnessSφ, Sw, l, u, qPrev, ηLo, ηHi, ν, x, uRow, vNull,
    vStar, μc, ξ, η, v, z, w₀, wCirc, dq, γ, c, uPert, a₂, b, α, lam,
    hShat_entries.1, hShat_entries.2.1, hShat_entries.2.2.1, hShat_entries.2.2.2,
    hSφ_entries.1, hSφ_entries.2.1, hSφ_entries.2.2.1, hSφ_entries.2.2.2, rfl,
    rfl, rfl, rfl, rfl, rfl,
    rfl, hν_ne, hnull_span, rfl, huRow_mem, hvNull_mem, hx_eq, hinner,
    m1Disturbance_true uPert (vStar - v), by norm_num [uPert], by norm_num [uPert], rfl, hz_ne,
    hmu_val, muShift_self witnessSφ Sw vStar qPrev w₀, haff_ex,
    rfl, rfl, rfl, by norm_num [γ], by norm_num [lam],
    hqPrev_box, hηLo_bnd, hηHi_bnd, hpos_mem, hneg_mem,
    htrue_mem, hfalse_mem, hpe_ne, rfl, hlin, herr_ne, hrow_span, hdq2_eq, hgram_pd⟩

end Witnesses

end Papers.arxiv_2303_08164

end
