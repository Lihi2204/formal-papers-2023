module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Mikhail V. Inyakin,
   "Properties of moments of density for nonlocal mean field game equations with a quadratic cost
   function", arXiv:2301.07076, https://arxiv.org/abs/2301.07076. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2301.07076/README.md.
-/

public import Papers.arxiv_2301_07076.Defs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Fourier Transform of the KFFP Equation and Characteristic-Flow Solution

This module formalizes Section 3 (`\label{m1}`–`\label{mhat}`) of Olga S. Rozanova and
Mikhail V. Inyakin, *Properties of moments of density for nonlocal mean field game equations with a
quadratic cost function* (`arXiv:2301.07076`, `main.tex`).

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2301.07076»`:

- **KFFP expansion and dimensional drift witness (`\label{m1}`, `\label{FS}`)**:
  `pointwiseDiv_smul_gradient_quadValueFun`,
  `isClassicalKFFPSolOn_quadValueFun_iff_isQuadDriftKFFPSolOn`, `isJumpDensity_gaussianFundSol`,
  `not_isClassicalKFFPSolOn_of_isOneDimDriftKFFPSolOn_fin_two`.
- **Fourier transform regularity and operational identities**: `contDiff_measureMfgFourier`,
  `IsJumpDensity.contDiff_mfgFourier`, `IsJumpDensity.differentiable_mfgFourier`,
  `mfgFourier_convolution_eq`, `mfgFourier_drift_eq`, `mfgFourier_linear_drift_eq`,
  `mfgFourier_laplacian_eq`, `isCharFunPDESolOn_mfgFourier_of_isQuadDriftKFFPSolOn`.
- **Characteristic-flow solution (`\label{mhat}`) and uniqueness (`\label{meq}`)**:
  `hasFDerivAt_fundCharFun`, `hasDerivWithinAt_fundCharFun`, `isCharFunPDESolOn_fundCharFun`,
  `isCharFunPDESolOn_fundCharFun_mul`, `isCharFunPDESolOn_solCharFun`,
  `eqOn_solCharFun_of_isCharFunPDESolOn`, `eqOn_solCharFun_of_measureMfgFourier`, and the
  concrete witness `isCharFunPDESolOn_fundCharFun_witness_fin_two`.

## Source correspondence

- `\label{m1}` (`main.tex`, lines 213–216):
  `pointwiseDiv_smul_gradient_quadValueFun`,
  `isClassicalKFFPSolOn_quadValueFun_iff_isQuadDriftKFFPSolOn`,
  `not_isClassicalKFFPSolOn_of_isOneDimDriftKFFPSolOn_fin_two`.
- `\label{FS}` (`main.tex`, lines 217–221):
  `isCharFunPDESolOn_fundCharFun`.
- `\label{meq}` (`main.tex`, lines 232–237):
  `isCharFunPDESolOn_mfgFourier_of_isQuadDriftKFFPSolOn`,
  `eqOn_solCharFun_of_isCharFunPDESolOn`.
- `\label{mhat}` (`main.tex`, lines 239–248):
  `hasFDerivAt_fundCharFun`, `hasDerivWithinAt_fundCharFun`, `isCharFunPDESolOn_fundCharFun`,
  `isCharFunPDESolOn_solCharFun`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_07076

open Filter MeasureTheory
open scoped InnerProductSpace Gradient Laplacian FourierTransform Convolution Interval Topology

/-! ### 1. KFFP drift-divergence expansion and `n = 2` witness -/

section KFFPExpansion

/-- Pointwise divergence expansion of `y ↦ f y • ∇ (quadValueFun A B C t) y` at any point `x`
where `f` is differentiable:
$\mathrm{div}(f \nabla \Phi) = \langle 2 A(t) x + B(t), \nabla f(x) \rangle + 2 n A(t) f(x)$. -/
theorem pointwiseDiv_smul_gradient_quadValueFun {n : ℕ} (A : ℝ → ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin n)) (C : ℝ → ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ f y • ∇ (quadValueFun A B C t) y) x =
      ⟪(2 * A t) • x + B t, ∇ f x⟫_ℝ + 2 * (n : ℝ) * A t * f x := by
  have hgrad_fun : (fun y ↦ f y • ∇ (quadValueFun A B C t) y) =
      fun y ↦ f y • ((2 * A t) • y + B t) := by
    ext y
    rw [gradient_quadValueFun]
  have hdrift : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 * A t) • y + B t)
      ((2 * A t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    ((hasFDerivAt_id x).const_smul (2 * A t)).add_const (B t)
  have hprod : fderiv ℝ (fun y ↦ f y • ((2 * A t) • y + B t)) x =
      f x • ((2 * A t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) +
        (fderiv ℝ f x).smulRight ((2 * A t) • x + B t) :=
    (hf.hasFDerivAt.smul hdrift).fderiv
  rw [hgrad_fun, TauCeti.PDE.pointwiseDiv_apply, hprod, ContinuousLinearMap.toLinearMap_add,
    LinearMap.map_add, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_id, LinearMap.map_smul, LinearMap.map_smul, LinearMap.trace_id,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight, smul_eq_mul, smul_eq_mul,
    finrank_euclideanSpace_fin, ContinuousLinearMap.coe_coe, ← inner_gradient_left,
    real_inner_comm]
  ring

/-- Equivalence between the classical divergence-form KFFP equation with `quadValueFun A B C` and
the expanded quadratic-drift KFFP equation `IsQuadDriftKFFPSolOn A B`. -/
theorem isClassicalKFFPSolOn_quadValueFun_iff_isQuadDriftKFFPSolOn {n : ℕ}
    (A : ℝ → ℝ) (B : ℝ → EuclideanSpace ℝ (Fin n)) (C : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam : ℝ) (I : Set ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsClassicalKFFPSolOn (quadValueFun A B C) p δ lam I m ↔
      IsQuadDriftKFFPSolOn A B p δ lam I m := by
  rw [isClassicalKFFPSolOn_iff, isQuadDriftKFFPSolOn_iff]
  refine ⟨fun hm t ht ↦ ?_, fun hm t ht ↦ ?_⟩
  · obtain ⟨hcm, _, hpt⟩ := hm t ht
    refine ⟨hcm, fun x ↦ ⟨(hpt x).1, (hpt x).2.congr_deriv ?_⟩⟩
    rw [pointwiseDiv_smul_gradient_quadValueFun A B C ((hcm.differentiable (by decide)) x)]
    ring
  · obtain ⟨hcm, hpt⟩ := hm t ht
    refine ⟨hcm, contDiff_quadValueFun A B C t 2, fun x ↦ ⟨(hpt x).1, (hpt x).2.congr_deriv ?_⟩⟩
    rw [pointwiseDiv_smul_gradient_quadValueFun A B C ((hcm.differentiable (by decide)) x)]
    ring

/-- For `0 < v`, the isotropic Gaussian density `gaussianFundSol n v μ` satisfies
`IsJumpDensity`. -/
theorem isJumpDensity_gaussianFundSol {n : ℕ} {v : ℝ} (hv : 0 < v)
    (μ : EuclideanSpace ℝ (Fin n)) :
    IsJumpDensity (gaussianFundSol n v μ) := by
  have hv2 : 0 < v / 2 := half_pos hv
  have hK : ∀ x : EuclideanSpace ℝ (Fin n),
      gaussianFundSol n v μ x = TauCeti.heatKernel (v / 2) (x - μ) :=
    gaussianFundSol_eq_heatKernel hv μ
  refine ⟨fun x ↦ (gaussianFundSol_pos hv μ x).le, ?_, ?_, ?_⟩
  · exact ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) hv2).comp_sub_right
      μ).congr (Filter.Eventually.of_forall fun x ↦ (hK x).symm)
  · simp_rw [hK, integral_sub_right_eq_self (fun y : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.heatKernel (v / 2) y) μ, TauCeti.integral_heatKernel hv2]
  · obtain ⟨C, hC0, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_heatKernel_le
      (E := EuclideanSpace ℝ (Fin n)) hv2 2
    have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (2 * C) * TauCeti.heatKernel (2 * (v / 2)) (x - μ) +
        (2 * ‖μ‖ ^ 2) * TauCeti.heatKernel (v / 2) (x - μ)) :=
      (((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n))
        (by positivity)).comp_sub_right μ).const_mul (2 * C)).add
        (((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n))
          hv2).comp_sub_right μ).const_mul (2 * ‖μ‖ ^ 2))
    refine hdom.mono ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖x‖ ^ 2 * gaussianFundSol n v μ x) := by
        simp_rw [hK]
        exact (continuous_norm.pow 2).mul
          ((TauCeti.contDiff_heatKernel (k := ⊤) (v / 2)).continuous.comp
            (continuous_id.sub continuous_const))
      exact hcont.aestronglyMeasurable
    · have hKx : 0 ≤ gaussianFundSol n v μ x := (gaussianFundSol_pos hv μ x).le
      have hK1 : 0 ≤ TauCeti.heatKernel (v / 2) (x - μ) :=
        (TauCeti.heatKernel_pos hv2 (x - μ)).le
      have hK2 : 0 ≤ TauCeti.heatKernel (2 * (v / 2)) (x - μ) :=
        (TauCeti.heatKernel_pos (by positivity) (x - μ)).le
      have hsq : ‖x‖ ^ 2 ≤ 2 * ‖x - μ‖ ^ 2 + 2 * ‖μ‖ ^ 2 := by
        have htri : ‖x‖ ≤ ‖x - μ‖ + ‖μ‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - μ) μ
        have htri_sq : ‖x‖ ^ 2 ≤ (‖x - μ‖ + ‖μ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        linarith [sq_nonneg (‖x - μ‖ - ‖μ‖)]
      have h1 : ‖x - μ‖ ^ 2 ≤ (1 + ‖x - μ‖) ^ 2 := by
        have : 0 ≤ ‖x - μ‖ := norm_nonneg _
        nlinarith
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hKx),
        Real.norm_of_nonneg (add_nonneg (mul_nonneg (by positivity) hK2)
          (mul_nonneg (by positivity) hK1)), hK x]
      have hC' := mul_le_mul_of_nonneg_left (hC (x - μ)) zero_le_two
      have h1' := mul_le_mul_of_nonneg_right h1 hK1
      have hsq' := mul_le_mul_of_nonneg_right hsq hK1
      linarith

/-- Witness for the `n = 2` KFFP drift-divergence discrepancy: the Gaussian density
`m t x = gaussianFundSol 2 (5 / 4 * Real.exp (4 * t) - 1 / 4) 0 x` is a classical solution of both
`IsClassicalKFFPSolOn (quadValueFun A B C) p 1 0 (Set.Icc 0 1)` and
`IsQuadDriftKFFPSolOn A B p 1 0 (Set.Icc 0 1)` for `A ≡ 1`, `B ≡ 0`, `C ≡ 0`, yet fails the
one-dimensional drift equation `IsOneDimDriftKFFPSolOn A B p 1 0 (Set.Icc 0 1)`. -/
theorem not_isClassicalKFFPSolOn_of_isOneDimDriftKFFPSolOn_fin_two :
    let A : ℝ → ℝ := fun _ ↦ 1
    let B : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let C : ℝ → ℝ := fun _ ↦ 0
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := TauCeti.heatKernel (1 / 2)
    let m : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦
      gaussianFundSol 2 (5 / 4 * Real.exp (4 * t) - 1 / 4) 0 x
    IsClassicalKFFPSolOn (quadValueFun A B C) p 1 0 (Set.Icc 0 1) m ∧
      IsQuadDriftKFFPSolOn A B p 1 0 (Set.Icc 0 1) m ∧
      ¬ IsOneDimDriftKFFPSolOn A B p 1 0 (Set.Icc 0 1) m := by
  intro A B C p m
  set v : ℝ → ℝ := fun t ↦ 5 / 4 * Real.exp (4 * t) - 1 / 4
  have hv_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < v t := fun t ht ↦ by
    have hexp : (1 : ℝ) ≤ Real.exp (4 * t) := Real.one_le_exp (by linarith [ht.1])
    dsimp only [v]; linarith
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (4 * v t + 1) t := fun t ↦ by
    refine (((((hasDerivAt_id' t).const_mul 4).exp).const_mul (5 / 4)).sub_const
      (1 / 4)).congr_deriv ?_
    dsimp only [v]; ring
  have hm_eq_hk : ∀ {s : ℝ} (hs : 0 < v s) (y : EuclideanSpace ℝ (Fin 2)),
      m s y = TauCeti.heatKernel (v s / 2) y := fun hs y ↦ by
    simpa [m, v] using gaussianFundSol_eq_heatKernel hs 0 y
  have hm_quad : IsQuadDriftKFFPSolOn A B p 1 0 (Set.Icc 0 1) m := by
    rw [isQuadDriftKFFPSolOn_iff]
    intro t ht
    have hvt : 0 < v t := hv_pos t ht
    have hm_fun : m t = TauCeti.heatKernel (v t / 2) := funext (hm_eq_hk hvt)
    have hcm : ContDiff ℝ 2 (m t) := by rw [hm_fun]; exact TauCeti.contDiff_heatKernel (v t / 2)
    refine ⟨hcm, fun x ↦ ⟨?_, ?_⟩⟩
    · set K₀ : ℝ :=
        (4 * Real.pi * (v t / 2)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2)
      refine ((isJumpDensity_heatKernel_half 2).integrable.const_mul K₀).mono ?_
        (Filter.Eventually.of_forall fun z ↦ ?_)
      · exact ((hcm.continuous.comp (continuous_const.sub continuous_id)).mul
          (TauCeti.contDiff_heatKernel (k := ⊤) (1 / 2 : ℝ)).continuous).aestronglyMeasurable
      · have hKxz_le : m t (x - z) ≤ K₀ := by
          rw [hm_eq_hk hvt]; exact TauCeti.heatKernel_le (half_pos hvt) (x - z)
        have hpz : 0 ≤ p z := (TauCeti.heatKernel_pos (by norm_num) z).le
        rw [Real.norm_of_nonneg (mul_nonneg (gaussianFundSol_pos hvt 0 (x - z)).le hpz),
          Real.norm_of_nonneg (mul_nonneg (by positivity) hpz)]
        exact mul_le_mul_of_nonneg_right hKxz_le hpz
    · have hm_ev : (fun s ↦ m s x) =ᶠ[nhds t] fun s ↦ TauCeti.heatKernel (v s / 2) x :=
        ((hv_deriv t).continuousAt.eventually (Ioi_mem_nhds hvt)).mono fun s hs ↦ hm_eq_hk hs x
      have hdt : HasDerivWithinAt (fun s ↦ m s x)
          (Δ (TauCeti.heatKernel (v t / 2) : EuclideanSpace ℝ (Fin 2) → ℝ) x *
            ((4 * v t + 1) / 2)) (Set.Icc 0 1) t :=
        ((HasDerivAt.comp t (TauCeti.hasDerivAt_heatKernel (half_pos hvt) x)
          ((hv_deriv t).div_const 2)).congr_of_eventuallyEq hm_ev).hasDerivWithinAt
      have hgrad_m : ∇ (m t) x = (-1 / v t * m t x) • x := by
        have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -‖y‖ ^ 2 / (2 * v t))
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((-1 / v t) • x)) x := by
          have hns : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -1 / (2 * v t) * ‖y‖ ^ 2)
              ((-1 / (2 * v t)) • (2 • innerSL ℝ x)) x :=
            (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-1 / (2 * v t))
          refine (hns.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
            dsimp only; ring)).congr_fderiv ?_
          ext w
          simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
            real_inner_smul_left, smul_eq_mul]
          field_simp [hvt.ne']
          ring
        have hfull : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
              (Real.sqrt (2 * Real.pi * v t))⁻¹ ^ 2 * Real.exp (-‖y‖ ^ 2 / (2 * v t)))
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((-1 / v t * m t x) • x)) x := by
          refine ((HasFDerivAt.exp harg).const_mul _).congr_fderiv ?_
          ext w
          simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
            real_inner_smul_left, m, v, gaussianFundSol_apply, sub_zero]
          ring
        have hfull' : HasFDerivAt (m t)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((-1 / v t * m t x) • x)) x :=
          hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [m, v])
        exact (hasGradientAt_iff_hasFDerivAt.mpr hfull').gradient
      have hΔ : Δ (m t) x = (‖x‖ ^ 2 / v t ^ 2 - 2 / v t) * m t x := by
        rw [hm_fun, TauCeti.laplacian_heatKernel, finrank_euclideanSpace_fin, ← hm_eq_hk hvt]
        field_simp [hvt.ne']; ring
      refine hdt.congr_deriv ?_
      rw [← hm_fun, hΔ, hgrad_m]
      simp only [A, B, Nat.cast_ofNat, zero_mul, add_zero, one_pow, mul_one,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hvt.ne']; ring
  refine ⟨(isClassicalKFFPSolOn_quadValueFun_iff_isQuadDriftKFFPSolOn A B C p 1 0
    (Set.Icc 0 1) m).mpr hm_quad, hm_quad, fun h1d ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h_uniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 := uniqueDiffOn_Icc zero_lt_one 0 h0_mem
  have heq := (((hm_quad 0 h0_mem).2 0).2.derivWithin h_uniq).symm.trans
    (((h1d 0 h0_mem).2 0).2.derivWithin h_uniq)
  have hm00 : 0 < m 0 0 := gaussianFundSol_pos (hv_pos 0 h0_mem) 0 0
  simp only [A, B, smul_zero, inner_zero_left, neg_zero, mul_one, one_pow, zero_mul,
    add_zero] at heq
  linarith

end KFFPExpansion

/-! ### 2. Fourier transform regularity, convolution, and differential identities -/

section FourierBridge

private lemma integrable_complex_ofReal {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f) : Integrable (fun x ↦ (f x : ℂ)) :=
  Complex.ofRealCLM.integrable_comp hf

private lemma integrable_norm_mul_complex_ofReal {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hxf : Integrable (fun x ↦ ‖x‖ * |f x|)) :
    Integrable (fun x ↦ ‖x‖ * ‖(f x : ℂ)‖) :=
  hxf.congr (Filter.Eventually.of_forall fun x ↦ by simp [Complex.norm_real])

private lemma integrable_fderiv_complex_ofReal {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf' : Integrable (fderiv ℝ f)) :
    Integrable (fderiv ℝ (fun x ↦ (f x : ℂ))) := by
  have hcomp : fderiv ℝ (fun x ↦ (f x : ℂ)) =
      fun x ↦ (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) ℝ ℂ Complex.ofRealCLM)
        (fderiv ℝ f x) := by
    ext x v
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ ↦ L v)
      (Complex.ofRealCLM.hasFDerivAt.comp x (hf_diff x).hasFDerivAt).fderiv
  rw [hcomp]
  exact ContinuousLinearMap.integrable_comp _ hf'

private lemma integrable_cexp_neg_inner_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f) (ω : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (f x : ℂ)) := by
  have h := (Real.fourierIntegral_convergent_iff ((2 * Real.pi)⁻¹ • ω)).2
    (integrable_complex_ofReal hf)
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, real_inner_smul_right, smul_eq_mul]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  congr 2
  push_cast
  field_simp [hpi]

private lemma mfgFourier_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f) (hg : Integrable g) (ω : EuclideanSpace ℝ (Fin n)) :
    mfgFourier (fun x ↦ f x + g x) ω = mfgFourier f ω + mfgFourier g ω := by
  rw [mfgFourier_apply, mfgFourier_apply, mfgFourier_apply,
    ← integral_add (integrable_cexp_neg_inner_mul hf ω) (integrable_cexp_neg_inner_mul hg ω)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by push_cast; ring)

private lemma mfgFourier_sub {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f) (hg : Integrable g) (ω : EuclideanSpace ℝ (Fin n)) :
    mfgFourier (fun x ↦ f x - g x) ω = mfgFourier f ω - mfgFourier g ω := by
  rw [mfgFourier_apply, mfgFourier_apply, mfgFourier_apply,
    ← integral_sub (integrable_cexp_neg_inner_mul hf ω) (integrable_cexp_neg_inner_mul hg ω)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by push_cast; ring)

private lemma mfgFourier_const_mul {n : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (ω : EuclideanSpace ℝ (Fin n)) :
    mfgFourier (fun x ↦ c * f x) ω = (c : ℂ) * mfgFourier f ω := by
  rw [mfgFourier_apply, mfgFourier_apply, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by push_cast; ring)

/-- If a finite measure `μ` has finite `k`-th moment (`MemLp id k μ`), then its Fourier transform
`measureMfgFourier μ` is `C^k`. -/
theorem contDiff_measureMfgFourier {n k : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ] (hμ : MemLp id k μ) :
    ContDiff ℝ k (measureMfgFourier μ) := by
  have hfun : measureMfgFourier μ = fun ω ↦ MeasureTheory.charFun μ (-ω) :=
    funext fun ω ↦ measureMfgFourier_apply μ ω
  rw [hfun]
  exact (contDiff_charFun hμ).comp contDiff_neg

/-- The Fourier transform `mfgFourier p` of any jump probability density `p` is `C²`. -/
theorem IsJumpDensity.contDiff_mfgFourier {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) : ContDiff ℝ 2 (mfgFourier p) := by
  have hfun : mfgFourier p = measureMfgFourier (jumpMeasure p) :=
    funext fun ω ↦ mfgFourier_eq_measureMfgFourier_jumpMeasure hp ω
  rw [hfun]
  have hprob : IsProbabilityMeasure (jumpMeasure p) := isProbabilityMeasure_jumpMeasure hp
  have hmeas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (p z)) volume :=
    hp.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hsq : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) (jumpMeasure p) := by
    rw [jumpMeasure_def, integrable_withDensity_iff_integrable_smul₀' hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hp.integrable_norm_sq_mul.congr (Filter.Eventually.of_forall fun z ↦ by
      simp [ENNReal.toReal_ofReal (hp.nonneg z), smul_eq_mul, mul_comm])
  exact contDiff_measureMfgFourier ((memLp_two_iff_integrable_sq_norm
    (continuous_id.aestronglyMeasurable (μ := jumpMeasure p))).2 hsq)

/-- The Fourier transform `mfgFourier p` of any jump probability density `p` is globally
differentiable. -/
theorem IsJumpDensity.differentiable_mfgFourier {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p) : Differentiable ℝ (mfgFourier p) :=
  hp.contDiff_mfgFourier.differentiable (by decide)

/-- Convolution theorem for `mfgFourier`: for integrable `f` and a jump density `p`,
`mfgFourier (fun x ↦ ∫ z, f (x - z) * p z) ω = mfgFourier f ω * mfgFourier p ω`. -/
theorem mfgFourier_convolution_eq {n : ℕ} {f p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f) (hp : IsJumpDensity p) (ω : EuclideanSpace ℝ (Fin n)) :
    mfgFourier (fun x ↦ ∫ z, f (x - z) * p z) ω = mfgFourier f ω * mfgFourier p ω := by
  rw [mfgFourier_eq_fourierIntegral, mfgFourier_eq_fourierIntegral,
    mfgFourier_eq_fourierIntegral]
  have hae := hp.integrable.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hf
  have hcongr : (fun x ↦ ((∫ z, f (x - z) * p z : ℝ) : ℂ)) =ᵐ[volume]
      ((fun z ↦ (p z : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] fun y ↦ (f y : ℂ)) := by
    filter_upwards [hae] with x hx
    have hx' : Integrable (fun z ↦ f (x - z) * p z) volume := by
      have hx0 : Integrable (fun z ↦ p z * f (x - z)) volume := hx
      simpa [mul_comm] using hx0
    rw [MeasureTheory.convolution_def, ← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm hx']
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp [mul_comm])
  rw [Real.fourier_congr_ae hcongr, Real.fourier_mul_convolution_eq
    (integrable_complex_ofReal hp.integrable) (integrable_complex_ofReal hf), mul_comm]

/-- Constant-direction drift identity for `mfgFourier`:
`mfgFourier (fun x ↦ ⟪v, ∇ f x⟫_ℝ) ω = Complex.I * ⟪v, ω⟫_ℝ * mfgFourier f ω`. -/
theorem mfgFourier_drift_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f) (hf_diff : Differentiable ℝ f) (hf' : Integrable (fderiv ℝ f))
    (v ω : EuclideanSpace ℝ (Fin n)) :
    mfgFourier (fun x ↦ ⟪v, ∇ f x⟫_ℝ) ω = Complex.I * (⟪v, ω⟫_ℝ : ℂ) * mfgFourier f ω := by
  let fc : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (f x : ℂ)
  have hfc : Integrable fc := integrable_complex_ofReal hf
  have hfc_diff : Differentiable ℝ fc := Complex.ofRealCLM.differentiable.comp hf_diff
  have hfc' : Integrable (fderiv ℝ fc) := integrable_fderiv_complex_ofReal hf_diff hf'
  have hcongr : (fun x ↦ (⟪v, ∇ f x⟫_ℝ : ℂ)) = fun x ↦ fderiv ℝ fc x v := by
    ext x
    have hfderiv_x : fderiv ℝ fc x = Complex.ofRealCLM.comp (fderiv ℝ f x) :=
      (Complex.ofRealCLM.hasFDerivAt.comp x (hf_diff x).hasFDerivAt).fderiv
    rw [hfderiv_x, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      real_inner_comm, inner_gradient_left]
  rw [mfgFourier_eq_fourierIntegral, mfgFourier_eq_fourierIntegral, hcongr,
    ← Real.fourier_continuousLinearMap_apply hfc', Real.fourier_fderiv hfc hfc_diff hfc']
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply, Complex.real_smul]
  rw [innerSL_apply_apply, real_inner_smul_left, real_inner_comm ω v]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  dsimp only [fc]
  rw [smul_eq_mul]
  push_cast
  field_simp [hpi]

/-- Linear-drift divergence identity for `mfgFourier`:
`mfgFourier (fun x ↦ ⟪x, ∇ f x⟫_ℝ + (n : ℝ) * f x) ω = -(fderiv ℝ (mfgFourier f) ω ω)`. -/
theorem mfgFourier_linear_drift_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f) (hxf : Integrable (fun x ↦ ‖x‖ * |f x|))
    (hf_diff : Differentiable ℝ f) (hxf' : Integrable (fun x ↦ ‖x‖ * ‖fderiv ℝ f x‖))
    (ω : EuclideanSpace ℝ (Fin n)) :
    mfgFourier (fun x ↦ ⟪x, ∇ f x⟫_ℝ + (n : ℝ) * f x) ω = -(fderiv ℝ (mfgFourier f) ω ω) := by
  let fc : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (f x : ℂ)
  let ξ : EuclideanSpace ℝ (Fin n) := (2 * Real.pi)⁻¹ • ω
  have hfc : Integrable fc := integrable_complex_ofReal hf
  have hxfc : Integrable (fun x ↦ ‖x‖ * ‖fc x‖) := integrable_norm_mul_complex_ofReal hxf
  have hmfg_fderiv : HasFDerivAt (mfgFourier f)
      ((𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) fc) ξ).comp
        ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) ω := by
    rw [show mfgFourier f = fun ω' ↦ 𝓕 fc ((2 * Real.pi)⁻¹ • ω') from
      funext fun ω' ↦ mfgFourier_eq_fourierIntegral f ω']
    exact (Real.hasFDerivAt_fourier hfc hxfc ξ).comp ω
      ((hasFDerivAt_id ω).const_smul (2 * Real.pi)⁻¹)
  have hF'_int : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) fc) := by
    refine (hxfc.const_mul
      (2 * Real.pi * ‖innerSL ℝ (E := EuclideanSpace ℝ (Fin n))‖)).mono'
      hfc.aestronglyMeasurable.fourierSMulRight (Filter.Eventually.of_forall fun x ↦ ?_)
    simpa only [← mul_assoc] using VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) fc x
  have hfderiv_eval : fderiv ℝ (mfgFourier f) ω ω =
      ∫ x, Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) *
        (-Complex.I * (⟪x, ω⟫_ℝ : ℂ) * (f x : ℂ)) := by
    rw [hmfg_fderiv.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, Real.fourier_continuousLinearMap_apply hF'_int,
      Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [VectorFourier.fourierSMulRight_apply, Complex.real_smul, smul_eq_mul, fc, ξ]
    rw [innerSL_apply_apply, real_inner_smul_right]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    push_cast; field_simp [hpi]
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let h : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ ⟪x, b i⟫_ℝ * f x
  have hh_int : ∀ i, Integrable (h i) := fun i ↦ hxf.mono
    ((continuous_id.inner continuous_const).mul hf_diff.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (by positivity)]
      have hcs : |⟪x, b i⟫_ℝ| ≤ ‖x‖ := by
        simpa [b.orthonormal.norm_eq_one i] using abs_real_inner_le_norm x (b i)
      exact mul_le_mul_of_nonneg_right hcs (abs_nonneg _))
  have hh_diff : ∀ i, Differentiable ℝ (h i) := fun i ↦
    (differentiable_id.inner ℝ (differentiable_const (b i))).mul hf_diff
  have hh_fderiv_eq : ∀ i x, fderiv ℝ (h i) x =
      ⟪x, b i⟫_ℝ • fderiv ℝ f x + f x • innerSL ℝ (b i) := fun i x ↦ by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, b i⟫_ℝ) (innerSL ℝ (b i)) x := by
      rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, b i⟫_ℝ) = innerSL ℝ (b i) from
        funext fun y ↦ by rw [innerSL_apply_apply, real_inner_comm] ]
      exact (innerSL ℝ (b i)).hasFDerivAt
    exact (h1.mul (hf_diff x).hasFDerivAt).fderiv
  have hh_fderiv_int : ∀ i, Integrable (fderiv ℝ (h i)) := fun i ↦
    (hxf'.add hf.norm).mono (measurable_fderiv ℝ (h i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [hh_fderiv_eq]
        have hbi : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
        have hcs : |⟪x, b i⟫_ℝ| ≤ ‖x‖ := by simpa [hbi] using abs_real_inner_le_norm x (b i)
        have hsl : ‖innerSL ℝ (b i)‖ ≤ 1 := by simp [hbi]
        calc ‖⟪x, b i⟫_ℝ • fderiv ℝ f x + f x • innerSL ℝ (b i)‖
            ≤ ‖⟪x, b i⟫_ℝ • fderiv ℝ f x‖ + ‖f x • innerSL ℝ (b i)‖ := norm_add_le _ _
          _ = |⟪x, b i⟫_ℝ| * ‖fderiv ℝ f x‖ + |f x| * ‖innerSL ℝ (b i)‖ := by simp [norm_smul]
          _ ≤ ‖x‖ * ‖fderiv ℝ f x‖ + |f x| * 1 := by gcongr
          _ = ‖‖x‖ * ‖fderiv ℝ f x‖ + ‖f x‖‖ := by
              simp only [mul_one, Real.norm_eq_abs, abs_of_nonneg (add_nonneg
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _))])
  have hsum_lhs : ∀ x, ⟪x, ∇ f x⟫_ℝ + (n : ℝ) * f x = ∑ i : Fin n, ⟪b i, ∇ (h i) x⟫_ℝ := fun x ↦ by
    have hterm : ∀ i : Fin n, ⟪b i, ∇ (h i) x⟫_ℝ = ⟪x, b i⟫_ℝ * ⟪b i, ∇ f x⟫_ℝ + f x := fun i ↦ by
      rw [inner_gradient_right, RCLike.conj_to_real, hh_fderiv_eq, add_apply, smul_apply,
        smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
        smul_eq_mul, smul_eq_mul, mul_one, ← inner_gradient_left, real_inner_comm (∇ f x) (b i)]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      b.sum_inner_mul_inner x (∇ f x)]
  have hterm_int : ∀ i : Fin n, Integrable (fun x ↦ Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) *
      ((⟪b i, ∇ (h i) x⟫_ℝ : ℝ) : ℂ)) := fun i ↦
    integrable_cexp_neg_inner_mul (((hh_fderiv_int i).apply_continuousLinearMap (b i)).congr
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp; rw [inner_gradient_right, RCLike.conj_to_real])) ω
  have hrhs_int : ∀ i : Fin n, Integrable (fun x ↦ Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) *
      (Complex.I * (⟪b i, ω⟫_ℝ : ℂ) * (h i x : ℂ))) := fun i ↦
    (integrable_cexp_neg_inner_mul (hh_int i) ω).const_mul (Complex.I * (⟪b i, ω⟫_ℝ : ℂ))
      |>.congr (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [mfgFourier_apply]
  simp_rw [hsum_lhs, Complex.ofReal_sum, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ hterm_int i]
  have hstep : ∀ i : Fin n,
      (∫ x, Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * ((⟪b i, ∇ (h i) x⟫_ℝ : ℝ) : ℂ)) =
        ∫ x, Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) *
          (Complex.I * (⟪b i, ω⟫_ℝ : ℂ) * (h i x : ℂ)) := fun i ↦ by
    have hd := mfgFourier_drift_eq (hh_int i) (hh_diff i) (hh_fderiv_int i) (b i) ω
    rw [mfgFourier_apply, mfgFourier_apply, ← integral_const_mul] at hd
    rw [hd]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  simp_rw [hstep, ← integral_finsetSum _ fun i _ ↦ hrhs_int i, hfderiv_eval, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hsum_inner : ∑ i : Fin n, Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) *
      (Complex.I * (⟪b i, ω⟫_ℝ : ℂ) * (h i x : ℂ)) =
      Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) *
        (Complex.I * ((∑ i : Fin n, ⟪x, b i⟫_ℝ * ⟪b i, ω⟫_ℝ : ℝ) : ℂ) * (f x : ℂ)) := by
    simp only [h, Complex.ofReal_mul, Complex.ofReal_sum]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  dsimp only
  rw [hsum_inner, b.sum_inner_mul_inner x ω]
  ring

/-- Laplacian identity for `mfgFourier`:
`mfgFourier (Δ f) ω = -(‖ω‖ ^ 2 : ℂ) * mfgFourier f ω`. -/
theorem mfgFourier_laplacian_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cd : ContDiff ℝ 2 f) (hf : Integrable f) (hf' : Integrable (fderiv ℝ f))
    (hf'' : Integrable (iteratedFDeriv ℝ 2 f)) (ω : EuclideanSpace ℝ (Fin n)) :
    mfgFourier (Δ f) ω = -(‖ω‖ ^ 2 : ℂ) * mfgFourier f ω := by
  let fc : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (f x : ℂ)
  let ξ : EuclideanSpace ℝ (Fin n) := (2 * Real.pi)⁻¹ • ω
  have hfc_cd : ContDiff ℝ 2 fc := Complex.ofRealCLM.contDiff.comp hf_cd
  have hfc : Integrable fc := integrable_complex_ofReal hf
  have hfc' : Integrable (fderiv ℝ fc) :=
    integrable_fderiv_complex_ofReal (hf_cd.differentiable (by decide)) hf'
  have hfc'' : Integrable (iteratedFDeriv ℝ 2 fc) := by
    refine hf''.norm.mono (hfc_cd.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hcomp : iteratedFDeriv ℝ 2 fc x =
        Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 f x) :=
      Complex.ofRealCLM.iteratedFDeriv_comp_left hf_cd.contDiffAt (by norm_num)
    rw [hcomp, Real.norm_of_nonneg (norm_nonneg _)]
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
    simpa [Complex.norm_real] using (iteratedFDeriv ℝ 2 f x).le_opNorm m
  have hiter_int : ∀ (k : ℕ), (k : ℕ∞) ≤ 2 → Integrable (iteratedFDeriv ℝ k fc) := by
    intro k hk
    rcases k with _ | _ | _ | k
    · have h0 : iteratedFDeriv ℝ 0 fc =
          fun x ↦ (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) ℂ).symm (fc x) := by
        ext x m; simp [iteratedFDeriv_zero_apply]
      rw [h0]
      exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) ℂ
        ).symm.toContinuousLinearMap.integrable_comp hfc
    · have h1 : iteratedFDeriv ℝ 1 fc = fun x ↦
          (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℂ).symm (fderiv ℝ fc x) := by
        ext x m; simp [iteratedFDeriv_one_apply]
      rw [h1]
      exact (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℂ
        ).symm.toContinuousLinearMap.integrable_comp hfc'
    · exact hfc''
    · norm_cast at hk
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hΔ_eq : (fun x ↦ (Δ f x : ℂ)) =
      fun x ↦ ∑ i : Fin n, iteratedFDeriv ℝ 2 fc x ![b i, b i] := by
    ext x
    have hcomp : iteratedFDeriv ℝ 2 fc x =
        Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 f x) :=
      Complex.ofRealCLM.iteratedFDeriv_comp_left hf_cd.contDiffAt (by norm_num)
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    simp only [Complex.ofReal_sum, hcomp, ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply, Complex.ofRealCLM_apply]
  have hterm_four : ∀ i : Fin n,
      Integrable (fun x ↦ Real.fourierChar (-⟪x, ξ⟫_ℝ) • iteratedFDeriv ℝ 2 fc x ![b i, b i]) :=
    fun i ↦ (Real.fourierIntegral_convergent_iff ξ).2
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℂ
        ![b i, b i]).integrable_comp hfc'')
  rw [mfgFourier_eq_fourierIntegral, mfgFourier_eq_fourierIntegral, hΔ_eq, Real.fourier_eq]
  change (∫ x, Real.fourierChar (-⟪x, ξ⟫_ℝ) •
      ∑ i : Fin n, iteratedFDeriv ℝ 2 fc x ![b i, b i]) = -(‖ω‖ ^ 2 : ℂ) * 𝓕 fc ξ
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum _ fun i _ ↦ hterm_four i]
  have hfour_term : ∀ i : Fin n,
      (∫ x, Real.fourierChar (-⟪x, ξ⟫_ℝ) • iteratedFDeriv ℝ 2 fc x ![b i, b i]) =
        -((⟪b i, ω⟫_ℝ : ℂ) ^ 2) * 𝓕 fc ξ := fun i ↦ by
    change 𝓕 (fun x ↦ iteratedFDeriv ℝ 2 fc x ![b i, b i]) ξ = -((⟪b i, ω⟫_ℝ : ℂ) ^ 2) * 𝓕 fc ξ
    rw [← Real.fourier_continuousMultilinearMap_apply hfc'',
      Real.fourier_iteratedFDeriv (hfc_cd.of_le (by simp)) hiter_int (by simp)]
    simp only [VectorFourier.fourierPowSMulRight_apply, neg_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul, smul_eq_mul, ξ]
    rw [innerSL_apply_apply, real_inner_smul_left, real_inner_comm ω (b i)]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast; field_simp [hpi]; rw [hI]; ring
  simp_rw [hfour_term, ← Finset.sum_mul, Finset.sum_neg_distrib]
  congr 1
  norm_cast
  congr 1
  simpa only [real_inner_comm ω] using b.sum_sq_inner_left ω

/-- Fourier transform bridge: if `m` solves the quadratic-drift KFFP equation
`IsQuadDriftKFFPSolOn A B p δ lam (Set.Icc 0 T) m` and satisfies `L¹`, first-moment, and
derivative integrability together with a uniform integrable dominating bound on `∂_t m`, then
`t ↦ mfgFourier (m t)` solves `IsCharFunPDESolOn A B p δ lam (mfgFourier (m 0)) (Set.Icc 0 T)`. -/
theorem isCharFunPDESolOn_mfgFourier_of_isQuadDriftKFFPSolOn {n : ℕ}
    {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T : ℝ} {m : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsJumpDensity p)
    (hm : IsQuadDriftKFFPSolOn A B p δ lam (Set.Icc 0 T) m)
    (hm_int : ∀ t ∈ Set.Icc 0 T, Integrable (m t))
    (hm_mom : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ ‖x‖ * |m t x|))
    (hm_fderiv : ∀ t ∈ Set.Icc 0 T, Integrable (fderiv ℝ (m t)))
    (hm_xm_fderiv : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ ‖x‖ * ‖fderiv ℝ (m t) x‖))
    (hm_fderiv2 : ∀ t ∈ Set.Icc 0 T, Integrable (iteratedFDeriv ℝ 2 (m t)))
    (hm_dt_bound : ∃ bound : EuclideanSpace ℝ (Fin n) → ℝ, Integrable bound ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x,
        |-⟪(2 * A t) • x + B t, ∇ (m t) x⟫_ℝ - 2 * (n : ℝ) * A t * m t x +
          δ ^ 2 / 2 * Δ (m t) x + lam * ((∫ z, m t (x - z) * p z) - m t x)| ≤ bound x) :
    IsCharFunPDESolOn A B p δ lam (mfgFourier (m 0)) (Set.Icc 0 T) (fun t ↦ mfgFourier (m t)) := by
  rw [isCharFunPDESolOn_iff]
  refine ⟨fun t ht ↦ ⟨?_, fun ω ↦ ?_⟩, fun _ _ ↦ rfl⟩
  · rw [show mfgFourier (m t) = fun ω ↦ 𝓕 (fun x ↦ (m t x : ℂ)) ((2 * Real.pi)⁻¹ • ω) from
      funext fun ω ↦ mfgFourier_eq_fourierIntegral (m t) ω]
    exact (Real.differentiable_fourier (integrable_complex_ofReal (hm_int t ht))
      (integrable_norm_mul_complex_ofReal (hm_mom t ht))).comp
      (differentiable_id.const_smul (2 * Real.pi)⁻¹)
  · obtain ⟨bound, hbound_int, hbound⟩ := hm_dt_bound
    let kffpRhs : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦
      -⟪(2 * A s) • x + B s, ∇ (m s) x⟫_ℝ - 2 * (n : ℝ) * A s * m s x +
        δ ^ 2 / 2 * Δ (m s) x + lam * ((∫ z, m s (x - z) * p z) - m s x)
    have hlin_int : Integrable (fun x ↦ ⟪x, ∇ (m t) x⟫_ℝ + (n : ℝ) * m t x) :=
      (((hm_xm_fderiv t ht).mono
        (continuous_id.inner ((hm t ht).1.continuous_gradient (by decide))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
            ← TauCeti.norm_gradient_eq_norm_fderiv]
          exact abs_real_inner_le_norm x (∇ (m t) x))).add ((hm_int t ht).const_mul (n : ℝ)))
    have hB_int : Integrable (fun x ↦ ⟪B t, ∇ (m t) x⟫_ℝ) :=
      ((hm_fderiv t ht).norm.const_mul ‖B t‖).mono
        (continuous_const.inner ((hm t ht).1.continuous_gradient (by decide))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
            ← TauCeti.norm_gradient_eq_norm_fderiv]
          exact abs_real_inner_le_norm (B t) (∇ (m t) x))
    have hΔ_int : Integrable (Δ (m t)) := by
      let b := EuclideanSpace.basisFun (Fin n) ℝ
      refine ((hm_fderiv2 t ht).norm.const_mul (n : ℝ)).mono
        (hm t ht).1.continuous_laplacian.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (m t) b, Real.norm_eq_abs,
        Real.norm_of_nonneg (by positivity)]
      calc |∑ i : Fin n, iteratedFDeriv ℝ 2 (m t) x ![b i, b i]|
          ≤ ∑ i : Fin n, |iteratedFDeriv ℝ 2 (m t) x ![b i, b i]| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, ‖iteratedFDeriv ℝ 2 (m t) x‖ := Finset.sum_le_sum fun i _ ↦ by
            simpa [b.orthonormal.norm_eq_one i] using
              (iteratedFDeriv ℝ 2 (m t) x).le_opNorm ![b i, b i]
        _ = (n : ℝ) * ‖iteratedFDeriv ℝ 2 (m t) x‖ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hconv_int : Integrable (fun x ↦ ∫ z, m t (x - z) * p z) :=
      (hp.integrable.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (hm_int t ht)).congr
        (Filter.Eventually.of_forall fun x ↦ by
          rw [MeasureTheory.convolution_def]
          exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp [mul_comm]))
    have hrhs_eq : kffpRhs t = fun x ↦
        (-(2 * A t) * (⟪x, ∇ (m t) x⟫_ℝ + (n : ℝ) * m t x) - ⟪B t, ∇ (m t) x⟫_ℝ) +
          (δ ^ 2 / 2) * Δ (m t) x + lam * ((∫ z, m t (x - z) * p z) - m t x) := by
      ext x; simp only [kffpRhs, real_inner_smul_left, inner_add_left]; ring
    have hm_diff_t : Differentiable ℝ (m t) := (hm t ht).1.differentiable (by decide)
    have hfour_rhs : mfgFourier (kffpRhs t) ω =
        2 * (A t : ℂ) * fderiv ℝ (mfgFourier (m t)) ω ω -
          ((δ ^ 2 / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ) + Complex.I * (⟪B t, ω⟫_ℝ : ℂ) -
            (mfgFourier p ω - 1) * (lam : ℂ)) * mfgFourier (m t) ω := by
      have h1_int : Integrable (fun x ↦ -(2 * A t) * (⟪x, ∇ (m t) x⟫_ℝ + (n : ℝ) * m t x)) :=
        hlin_int.const_mul (-(2 * A t))
      have h2_int : Integrable (fun x ↦
          -(2 * A t) * (⟪x, ∇ (m t) x⟫_ℝ + (n : ℝ) * m t x) - ⟪B t, ∇ (m t) x⟫_ℝ) :=
        h1_int.sub hB_int
      have h3_int : Integrable (fun x ↦ δ ^ 2 / 2 * Δ (m t) x) :=
        hΔ_int.const_mul (δ ^ 2 / 2)
      have h23_int : Integrable (fun x ↦
          (-(2 * A t) * (⟪x, ∇ (m t) x⟫_ℝ + (n : ℝ) * m t x) - ⟪B t, ∇ (m t) x⟫_ℝ) +
            δ ^ 2 / 2 * Δ (m t) x) :=
        h2_int.add h3_int
      have hdiff_int : Integrable (fun x ↦ (∫ z, m t (x - z) * p z) - m t x) :=
        hconv_int.sub (hm_int t ht)
      have h4_int : Integrable (fun x ↦ lam * ((∫ z, m t (x - z) * p z) - m t x)) :=
        hdiff_int.const_mul lam
      rw [hrhs_eq, mfgFourier_add h23_int h4_int,
        mfgFourier_add h2_int h3_int, mfgFourier_sub h1_int hB_int,
        mfgFourier_const_mul (-(2 * A t)), mfgFourier_const_mul (δ ^ 2 / 2),
        mfgFourier_const_mul lam, mfgFourier_sub hconv_int (hm_int t ht),
        mfgFourier_linear_drift_eq (hm_int t ht) (hm_mom t ht) hm_diff_t (hm_xm_fderiv t ht) ω,
        mfgFourier_drift_eq (hm_int t ht) hm_diff_t (hm_fderiv t ht) (B t) ω,
        mfgFourier_laplacian_eq (hm t ht).1 (hm_int t ht) (hm_fderiv t ht) (hm_fderiv2 t ht) ω,
        mfgFourier_convolution_eq (hm_int t ht) hp ω]
      push_cast; ring
    rw [← hfour_rhs, hasDerivWithinAt_iff_tendsto_slope]
    let F : ℝ → EuclideanSpace ℝ (Fin n) → ℂ := fun s x ↦
      Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * ((slope (fun r ↦ m r x) t s : ℝ) : ℂ)
    have hslope_eq : ∀ᶠ s in 𝓝[(Set.Icc 0 T) \ {t}] t,
        slope (fun r ↦ mfgFourier (m r) ω) t s = ∫ x, F s x := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [slope_def_module, mfgFourier_apply, mfgFourier_apply,
        ← integral_sub (integrable_cexp_neg_inner_mul (hm_int s hs.1) ω)
          (integrable_cexp_neg_inner_mul (hm_int t ht) ω), ← integral_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [F, slope_def_field, Complex.real_smul]; push_cast; ring
    refine Tendsto.congr' (EventuallyEq.symm hslope_eq) ?_
    rw [mfgFourier_apply]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hcont_m : Continuous (fun x ↦ slope (fun r ↦ m r x) t s) :=
        continuous_const.mul ((hm s hs.1).1.continuous.sub (hm t ht).1.continuous)
      have hcont_exp : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).neg.mul
            continuous_const)
      exact (hcont_exp.mul (Complex.continuous_ofReal.comp hcont_m)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have hmvt : |m s x - m t x| ≤ bound x * |s - t| := by
        simpa [Real.norm_eq_abs] using
          (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun r hr ↦ ((hm r hr).2 x).2)
            (fun r hr ↦ by simpa [Real.norm_eq_abs] using hbound r hr x) ht hs.1
      have hexp_norm : ‖Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
        rw [show -(⟪x, ω⟫_ℝ : ℂ) * Complex.I = ((-(⟪x, ω⟫_ℝ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, slope_def_field,
        abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hs.2))]
      simpa [mul_comm] using hmvt
    · exact Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (hasDerivWithinAt_iff_tendsto_slope.mp ((hm t ht).2 x).2))

end FourierBridge

/-! ### 3. Characteristic-flow solution (`\label{mhat}`) and uniqueness (`\label{meq}`) -/

section CharacteristicSolution

private lemma hasDerivWithinAt_integral_of_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {g : ℝ → F} {a T t : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) (ha : a ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun u ↦ ∫ τ in a..u, g τ) (g t) (Set.Icc 0 T) t := by
  have hunion : Set.Icc 0 T = (Set.Icc 0 T ∩ Set.Ici t) ∪ (Set.Icc 0 T ∩ Set.Iic t) :=
    Set.ext fun x ↦ ⟨fun hx ↦ (le_total t x).imp (⟨hx, ·⟩) (⟨hx, ·⟩), (·.elim And.left And.left)⟩
  have hint : IntervalIntegrable g volume a t :=
    (hg.mono (Set.ordConnected_Icc.uIcc_subset ha ht)).intervalIntegrable
  have hsing : HasDerivWithinAt (fun u ↦ ∫ τ in a..u, g τ) (g t) {t} t := by
    rw [hasDerivWithinAt_iff_isLittleO]; simp [nhdsWithin_singleton]
  have hicc {u v : ℝ} (hsub : Set.Icc u v ⊆ Set.Icc 0 T) (hmem : t ∈ Set.Icc u v) :
      HasDerivWithinAt (fun r ↦ ∫ τ in a..r, g τ) (g t) (Set.Icc u v) t :=
    have : Fact (t ∈ Set.Icc u v) := ⟨hmem⟩
    intervalIntegral.integral_hasDerivWithinAt_right hint
      ((hg.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hg t ht).mono hsub)
  have hright : HasDerivWithinAt (fun u ↦ ∫ τ in a..u, g τ) (g t)
      (Set.Icc 0 T ∩ Set.Ici t) t := by
    by_cases hex : ∃ b ∈ Set.Icc 0 T, t < b
    · obtain ⟨b, hb, htb⟩ := hex
      exact ((hicc (Set.ordConnected_Icc.out ht hb) ⟨le_rfl, htb.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE htb)).mono Set.inter_subset_right
    · push Not at hex
      exact hsing.mono fun x ⟨hx, htx⟩ ↦ Set.mem_singleton_iff.mpr (le_antisymm (hex x hx) htx)
  have hleft : HasDerivWithinAt (fun u ↦ ∫ τ in a..u, g τ) (g t)
      (Set.Icc 0 T ∩ Set.Iic t) t := by
    by_cases hex : ∃ c ∈ Set.Icc 0 T, c < t
    · obtain ⟨c, hc, hct⟩ := hex
      exact ((hicc (Set.ordConnected_Icc.out hc ht) ⟨hct.le, le_rfl⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE hct)).mono Set.inter_subset_right
    · push Not at hex
      exact hsing.mono fun x ⟨hx, hxt⟩ ↦ Set.mem_singleton_iff.mpr (le_antisymm hxt (hex x hx))
  exact hunion ▸ hright.union hleft

private def mfgSymbolDeriv {n : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (δ lam η : ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
  (δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ r) +
    Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ (B η)) -
    (lam : ℂ) • fderiv ℝ (mfgFourier p) r

private lemma hasFDerivAt_mfgSymbol {n : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsJumpDensity p) (δ lam η : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (mfgSymbol B p δ lam η) (mfgSymbolDeriv B p δ lam η r) r := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (δ ^ 2 / 2 : ℂ) * (‖y‖ ^ 2 : ℂ))
      ((δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ r)) r := by
    have hns := (Complex.ofRealCLM.hasFDerivAt.comp r
      (hasStrictFDerivAt_norm_sq r).hasFDerivAt).const_mul (δ ^ 2 / 2 : ℂ)
    refine (hns.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [Function.comp_def, Complex.ofRealCLM_apply]
      push_cast; ring)).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul]
    push_cast; ring
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Complex.I * (⟪B η, y⟫_ℝ : ℂ))
      (Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ (B η))) r := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ (B η))
    rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ Complex.I * (⟪B η, y⟫_ℝ : ℂ)) = ⇑L from
      funext fun y ↦ by
        simp only [L, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
          innerSL_apply_apply, smul_eq_mul] ]
    exact L.hasFDerivAt
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (mfgFourier p y - 1) * (lam : ℂ))
      ((lam : ℂ) • fderiv ℝ (mfgFourier p) r) r :=
    (((hp.differentiable_mfgFourier r).hasFDerivAt.sub_const 1).mul_const (lam : ℂ)).congr_fderiv
      (by ext v; simp only [smul_apply, smul_eq_mul])
  rw [show mfgSymbol B p δ lam η = fun y ↦ (δ ^ 2 / 2 : ℂ) * (‖y‖ ^ 2 : ℂ) +
      Complex.I * (⟪B η, y⟫_ℝ : ℂ) - (mfgFourier p y - 1) * (lam : ℂ) from
    funext fun y ↦ mfgSymbol_apply B p δ lam η y]
  exact (h1.add h2).sub h3

private lemma continuousOn_mfgSymbol_comp {n : ℕ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (δ lam : ℝ) {T : ℝ} {X : Type*} [TopologicalSpace X]
    {s : Set X} {τ : X → ℝ} {g : X → EuclideanSpace ℝ (Fin n)}
    (hB : ContinuousOn B (Set.Icc 0 T)) (hp : IsJumpDensity p)
    (hτ_mem : ∀ x ∈ s, τ x ∈ Set.Icc 0 T) (hτ : ContinuousOn τ s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ mfgSymbol B p δ lam (τ x) (g x)) s := by
  have hfun : (fun x ↦ mfgSymbol B p δ lam (τ x) (g x)) = fun x ↦
      (δ ^ 2 / 2 : ℂ) * (‖g x‖ ^ 2 : ℂ) + Complex.I * (⟪B (τ x), g x⟫_ℝ : ℂ) -
        (mfgFourier p (g x) - 1) * (lam : ℂ) :=
    funext fun x ↦ mfgSymbol_apply B p δ lam (τ x) (g x)
  rw [hfun]
  have h1 : ContinuousOn (fun x ↦ (δ ^ 2 / 2 : ℂ) * (‖g x‖ ^ 2 : ℂ)) s :=
    continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hg.norm).pow 2)
  have hB_comp : ContinuousOn (fun x ↦ B (τ x)) s := hB.comp hτ hτ_mem
  have h2 : ContinuousOn (fun x ↦ Complex.I * (⟪B (τ x), g x⟫_ℝ : ℂ)) s :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hB_comp.inner hg))
  have h3 : ContinuousOn (fun x ↦ (mfgFourier p (g x) - 1) * (lam : ℂ)) s :=
    (((hp.contDiff_mfgFourier.continuous.comp_continuousOn hg).sub continuousOn_const).mul
      continuousOn_const)
  exact (h1.add h2).sub h3

private lemma continuousOn_mfgSymbolDeriv_comp {n : ℕ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (δ lam : ℝ) {T : ℝ} {X : Type*} [TopologicalSpace X]
    {s : Set X} {τ : X → ℝ} {g : X → EuclideanSpace ℝ (Fin n)}
    (hB : ContinuousOn B (Set.Icc 0 T)) (hp : IsJumpDensity p)
    (hτ_mem : ∀ x ∈ s, τ x ∈ Set.Icc 0 T) (hτ : ContinuousOn τ s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ mfgSymbolDeriv B p δ lam (τ x) (g x)) s := by
  have hB_comp : ContinuousOn (fun x ↦ B (τ x)) s := hB.comp hτ hτ_mem
  let post := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) ℝ ℂ Complex.ofRealCLM
  have hinner_cont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦
      Complex.ofRealCLM ∘L innerSL ℝ v) :=
    post.continuous.comp (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous
  have h1 : ContinuousOn (fun x ↦ (δ ^ 2 : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ (g x))) s :=
    (hinner_cont.comp_continuousOn hg).const_smul (δ ^ 2 : ℂ)
  have h2 : ContinuousOn (fun x ↦ Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ (B (τ x)))) s :=
    (hinner_cont.comp_continuousOn hB_comp).const_smul Complex.I
  have h3 : ContinuousOn (fun x ↦ (lam : ℂ) • fderiv ℝ (mfgFourier p) (g x)) s :=
    ((hp.contDiff_mfgFourier.continuous_fderiv (by decide)).comp_continuousOn hg).const_smul
      (lam : ℂ)
  exact (h1.add h2).sub h3

private lemma riccatiExponent_eq_integral_sub {A : ℝ → ℝ} {T t η : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) (hη : η ∈ Set.Icc 0 T) :
    riccatiExponent A t η = (∫ τ in (0 : ℝ)..t, A τ) - ∫ τ in (0 : ℝ)..η, A τ := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  rw [riccatiExponent_apply, ← intervalIntegral.integral_interval_sub_left
    ((hA.mono (Set.ordConnected_Icc.uIcc_subset h0 ht)).intervalIntegrable)
    ((hA.mono (Set.ordConnected_Icc.uIcc_subset h0 hη)).intervalIntegrable)]

private lemma charFlow_eq_exp_smul_exp {n : ℕ} {A : ℝ → ℝ} {T t η : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) (hη : η ∈ Set.Icc 0 T)
    (ω : EuclideanSpace ℝ (Fin n)) :
    charFlow A t η ω =
      Real.exp (-2 * ∫ τ in (0 : ℝ)..η, A τ) • (Real.exp (2 * ∫ τ in (0 : ℝ)..t, A τ) • ω) := by
  rw [charFlow_apply, riccatiExponent_eq_integral_sub hA ht hη, smul_smul, ← Real.exp_add]
  congr 2; ring

private lemma continuousOn_charFlow {n : ℕ} {A : ℝ → ℝ} {T t : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T)
    (ω : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun η ↦ charFlow A t η ω) (Set.Icc 0 T) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hα : ContinuousOn (fun η ↦ ∫ τ in (0 : ℝ)..η, A τ) (Set.Icc 0 T) := fun η hη ↦
    (hasDerivWithinAt_integral_of_Icc hA h0 hη).continuousWithinAt
  exact ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hα)).smul
    continuousOn_const).congr fun η hη ↦ charFlow_eq_exp_smul_exp hA ht hη ω

private lemma continuousOn_scaledSymbol {n : ℕ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (δ lam : ℝ) {T : ℝ} {α : ℝ → ℝ}
    (hB : ContinuousOn B (Set.Icc 0 T)) (hp : IsJumpDensity p)
    (hα : ContinuousOn α (Set.Icc 0 T)) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        mfgSymbol B p δ lam q.2 (Real.exp (-2 * α q.2) • q.1))
      (Set.univ ×ˢ Set.Icc 0 T) := by
  have hexp : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ Real.exp (-2 * α q.2))
      (Set.univ ×ˢ Set.Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hα.comp continuousOn_snd
        fun _ (hq : _ ∈ Set.univ ×ˢ Set.Icc 0 T) ↦ hq.2))
  exact continuousOn_mfgSymbol_comp δ lam hB hp (fun _ hq ↦ hq.2) continuousOn_snd
    (hexp.smul continuousOn_fst)

private lemma continuousOn_scaledSymbolDeriv {n : ℕ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (δ lam : ℝ) {T : ℝ} {α : ℝ → ℝ}
    (hB : ContinuousOn B (Set.Icc 0 T)) (hp : IsJumpDensity p)
    (hα : ContinuousOn α (Set.Icc 0 T)) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Real.exp (-2 * α q.2) • mfgSymbolDeriv B p δ lam q.2 (Real.exp (-2 * α q.2) • q.1))
      (Set.univ ×ˢ Set.Icc 0 T) := by
  have hexp : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ Real.exp (-2 * α q.2))
      (Set.univ ×ˢ Set.Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hα.comp continuousOn_snd
        fun _ (hq : _ ∈ Set.univ ×ˢ Set.Icc 0 T) ↦ hq.2))
  exact hexp.smul (continuousOn_mfgSymbolDeriv_comp δ lam hB hp (fun _ hq ↦ hq.2)
    continuousOn_snd (hexp.smul continuousOn_fst))

private lemma hasFDerivAt_scaledSymbol {n : ℕ} (B : ℝ → EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : IsJumpDensity p) (δ lam : ℝ) (α : ℝ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    HasFDerivAt (fun y ↦ mfgSymbol B p δ lam η (Real.exp (-2 * α η) • y))
      (Real.exp (-2 * α η) • mfgSymbolDeriv B p δ lam η (Real.exp (-2 * α η) • ξ)) ξ := by
  refine ((hasFDerivAt_mfgSymbol B hp δ lam η _).comp ξ
    ((hasFDerivAt_id ξ).const_smul (Real.exp (-2 * α η)))).congr_fderiv ?_
  ext v; simp [smul_apply]

private lemma hasFDerivAt_integral_scaledSymbol {n : ℕ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (δ lam : ℝ) {T : ℝ} {α : ℝ → ℝ}
    (hB : ContinuousOn B (Set.Icc 0 T)) (hp : IsJumpDensity p)
    (hα : ContinuousOn α (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun ζ ↦ ∫ η in (0 : ℝ)..t, mfgSymbol B p δ lam η (Real.exp (-2 * α η) • ζ))
      (∫ η in (0 : ℝ)..t,
        Real.exp (-2 * α η) • mfgSymbolDeriv B p δ lam η (Real.exp (-2 * α η) • ξ))
      ξ := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.ordConnected_Icc.uIcc_subset h0 ht
  let F : EuclideanSpace ℝ (Fin n) → ℝ → ℂ :=
    fun ζ η ↦ mfgSymbol B p δ lam η (Real.exp (-2 * α η) • ζ)
  have hF₁ : ContinuousOn F.uncurry (Set.univ ×ˢ Set.uIcc 0 t) :=
    (continuousOn_scaledSymbol δ lam hB hp hα).mono (Set.prod_mono_right hsub)
  have hF₂ : ∀ η ∈ Set.uIcc 0 t, DifferentiableOn ℝ (fun ζ ↦ F ζ η) Set.univ := fun η _ ζ _ ↦
    (hasFDerivAt_scaledSymbol B hp δ lam α ζ η).differentiableAt.differentiableWithinAt
  have hF₃ : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      fderiv ℝ (fun y ↦ F y q.2) q.1) (Set.univ ×ˢ Set.uIcc 0 t) :=
    ((continuousOn_scaledSymbolDeriv δ lam hB hp hα).mono (Set.prod_mono_right hsub)).congr
      fun q _ ↦ (hasFDerivAt_scaledSymbol B hp δ lam α q.1 q.2).fderiv
  have hint := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (f := F) Filter.univ_mem hF₁ hF₂ hF₃ (x₀ := ξ)
  rwa [intervalIntegral.integral_congr fun η _ ↦ (hasFDerivAt_scaledSymbol B hp δ lam α ξ η).fderiv]
    at hint

/-- Spatial Fréchet differentiability of the fundamental characteristic function
`fundCharFun A B p δ lam t` for `t ∈ Set.Icc 0 T` when `A, B` are continuous on `Set.Icc 0 T`
and `p` is a jump density. -/
theorem hasFDerivAt_fundCharFun {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (ω : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fundCharFun A B p δ lam t)
      (-(fundCharFun A B p δ lam t ω) •
        ∫ η in (0 : ℝ)..t,
          Real.exp (2 * riccatiExponent A t η) •
            fderiv ℝ (mfgSymbol B p δ lam η) (charFlow A t η ω))
      ω := by
  let α : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, A τ
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hα_cont : ContinuousOn α (Set.Icc 0 T) := fun s hs ↦
    (hasDerivWithinAt_integral_of_Icc hA h0 hs).continuousWithinAt
  have hsub_uIcc : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.ordConnected_Icc.uIcc_subset h0 ht
  let ξ₀ : EuclideanSpace ℝ (Fin n) := Real.exp (2 * α t) • ω
  have hexp_comp := (((hasFDerivAt_integral_scaledSymbol δ lam hB hp hα_cont ht
    ξ₀).comp ω ((hasFDerivAt_id ω).const_smul (Real.exp (2 * α t)))).neg).cexp
  have hfun_eq : ∀ ω', Complex.exp ((-(fun ζ ↦ ∫ η in (0 : ℝ)..t,
      mfgSymbol B p δ lam η (Real.exp (-2 * α η) • ζ)) ∘ (Real.exp (2 * α t) • id)) ω') =
      fundCharFun A B p δ lam t ω' := fun ω' ↦ by
    dsimp only [Function.comp_def, Pi.neg_apply, Pi.smul_apply, id_eq]
    rw [fundCharFun_apply]
    congr 2
    exact intervalIntegral.integral_congr fun η hη ↦ by
      rw [charFlow_eq_exp_smul_exp hA ht (hsub_uIcc hη) ω']
  have hcomp_eq : ((∫ η in (0 : ℝ)..t, Real.exp (-2 * α η) •
        mfgSymbolDeriv B p δ lam η (Real.exp (-2 * α η) • ξ₀)).comp
      (Real.exp (2 * α t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) =
      ∫ η in (0 : ℝ)..t, Real.exp (2 * riccatiExponent A t η) •
        fderiv ℝ (mfgSymbol B p δ lam η) (charFlow A t η ω) := by
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
      ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun η hη ↦ ?_
    have hηI : η ∈ Set.Icc 0 T := hsub_uIcc hη
    have hfderiv_eq : fderiv ℝ (mfgSymbol B p δ lam η) (charFlow A t η ω) =
        mfgSymbolDeriv B p δ lam η (Real.exp (-2 * α η) • ξ₀) := by
      rw [← charFlow_eq_exp_smul_exp hA ht hηI ω]
      exact (hasFDerivAt_mfgSymbol B hp δ lam η _).fderiv
    rw [hfderiv_eq, riccatiExponent_eq_integral_sub hA ht hηI, smul_smul, ← Real.exp_add]
    dsimp only [α]
    congr 2; ring
  have hcongr : HasFDerivAt (fundCharFun A B p δ lam t)
      (Complex.exp ((-(fun ζ ↦ ∫ η in (0 : ℝ)..t,
        mfgSymbol B p δ lam η (Real.exp (-2 * α η) • ζ)) ∘ (Real.exp (2 * α t) • id)) ω) •
        -(∫ η in (0 : ℝ)..t, Real.exp (-2 * α η) •
          mfgSymbolDeriv B p δ lam η (Real.exp (-2 * α η) • ξ₀)).comp
        (Real.exp (2 * α t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) ω :=
    hexp_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ω' ↦ (hfun_eq ω').symm)
  refine hcongr.congr_fderiv ?_
  rw [hfun_eq ω, hcomp_eq, smul_neg, neg_smul]

/-- Time derivative within `Set.Icc 0 T` of `s ↦ fundCharFun A B p δ lam s ω` solving the
characteristic-function transport PDE. -/
theorem hasDerivWithinAt_fundCharFun {n : ℕ} {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ lam T : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (ω : EuclideanSpace ℝ (Fin n)) :
    HasDerivWithinAt (fun s ↦ fundCharFun A B p δ lam s ω)
      (2 * (A t : ℂ) * fderiv ℝ (fundCharFun A B p δ lam t) ω ω -
        mfgSymbol B p δ lam t ω * fundCharFun A B p δ lam t ω)
      (Set.Icc 0 T) t := by
  let α : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, A τ
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hα_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt α (A s) (Set.Icc 0 T) s :=
    fun s hs ↦ hasDerivWithinAt_integral_of_Icc hA h0 hs
  have hα_cont : ContinuousOn α (Set.Icc 0 T) := fun s hs ↦ (hα_deriv s hs).continuousWithinAt
  let F : EuclideanSpace ℝ (Fin n) → ℝ → ℂ :=
    fun ξ η ↦ mfgSymbol B p δ lam η (Real.exp (-2 * α η) • ξ)
  let ξ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ Real.exp (2 * α s) • ω
  have hξ_deriv : HasDerivWithinAt ξ ((2 * A t) • ξ t) (Set.Icc 0 T) t := by
    refine (((hα_deriv t ht).const_mul 2).exp.smul_const ω).congr_deriv ?_
    simp [ξ, mul_comm, smul_smul]
  have hξ_cont := hξ_deriv.continuousWithinAt
  let H : ℝ → EuclideanSpace ℝ (Fin n) → ℂ := fun s ζ ↦ -∫ η in (0 : ℝ)..s, F ζ η
  have hfund_eq : ∀ s ∈ Set.Icc 0 T, fundCharFun A B p δ lam s ω = Complex.exp (H s (ξ s)) := by
    intro s hs; rw [fundCharFun_apply]; congr 2
    exact intervalIntegral.integral_congr fun η hη ↦ by
      rw [charFlow_eq_exp_smul_exp hA hs ((Set.ordConnected_Icc.uIcc_subset h0 hs) hη) ω]
  have hF_slice_cont : ∀ ζ, ContinuousOn (fun η ↦ F ζ η) (Set.Icc 0 T) := fun ζ ↦
    continuousOn_mfgSymbol_comp δ lam hB hp (fun _ hη ↦ hη) continuousOn_id
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hα_cont)).smul
        continuousOn_const)
  have hH1 : HasDerivWithinAt (fun s ↦ H s (ξ t)) (-F (ξ t) t) (Set.Icc 0 T) t :=
    (hasDerivWithinAt_integral_of_Icc (hF_slice_cont (ξ t)) h0 ht).neg
  let D_spat : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ := ∫ η in (0 : ℝ)..t,
    Real.exp (-2 * α η) • mfgSymbolDeriv B p δ lam η (Real.exp (-2 * α η) • ξ t)
  have hH2 : HasDerivWithinAt (fun s ↦ H t (ξ s) - H t (ξ t)) (-D_spat ((2 * A t) • ξ t))
      (Set.Icc 0 T) t :=
    (((hasFDerivAt_integral_scaledSymbol δ lam hB hp hα_cont ht
      (ξ t)).neg).comp_hasDerivWithinAt t hξ_deriv).sub_const (H t (ξ t))
  let R : ℝ → ℂ := fun s ↦ -(∫ η in t..s, (F (ξ s) η - F (ξ t) η))
  have hR_deriv : HasDerivWithinAt R 0 (Set.Icc 0 T) t := by
    rw [hasDerivWithinAt_iff_isLittleO]
    simp only [R, intervalIntegral.integral_same, neg_zero, sub_zero, smul_zero,
      Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨M, hM⟩ :=
      ((isCompact_closedBall (ξ t) 1).prod isCompact_Icc).exists_bound_of_continuousOn
        ((continuousOn_scaledSymbolDeriv δ lam hB hp hα_cont).mono
          (Set.prod_mono_left (Set.subset_univ _)))
    let M₀ : ℝ := max M 1
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hev_ball := hξ_cont (Metric.closedBall_mem_nhds (ξ t) zero_lt_one)
    have hξ_tendsto : Tendsto (fun s ↦ ‖ξ s - ξ t‖) (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
      simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hξ_cont
    have hev_small : ∀ᶠ s in 𝓝[Set.Icc 0 T] t, ‖ξ s - ξ t‖ ≤ c / M₀ :=
      hξ_tendsto (Iic_mem_nhds (div_pos hc hM₀_pos))
    filter_upwards [self_mem_nhdsWithin, hev_ball, hev_small] with s hsI hs_ball hs_small
    have hlip : ∀ η ∈ Set.uIoc t s, ‖F (ξ s) η - F (ξ t) η‖ ≤ M₀ * ‖ξ s - ξ t‖ := fun η hη ↦
      (convex_closedBall (ξ t) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun ζ ↦ F ζ η)
        (f' := fun ζ ↦
          Real.exp (-2 * α η) • mfgSymbolDeriv B p δ lam η (Real.exp (-2 * α η) • ζ))
        (fun ζ _ ↦ (hasFDerivAt_scaledSymbol B hp δ lam α ζ η).hasFDerivWithinAt)
        (fun ζ hζ ↦ (hM (ζ, η) ⟨hζ, (Set.ordConnected_Icc.uIcc_subset ht hsI)
          (Set.uIoc_subset_uIcc hη)⟩).trans (le_max_left M 1))
        (Metric.mem_closedBall_self zero_le_one) hs_ball
    calc ‖-(∫ η in t..s, (F (ξ s) η - F (ξ t) η))‖
        = ‖∫ η in t..s, (F (ξ s) η - F (ξ t) η)‖ := norm_neg _
      _ ≤ (M₀ * ‖ξ s - ξ t‖) * |s - t| := intervalIntegral.norm_integral_le_of_norm_le_const hlip
      _ ≤ (M₀ * (c / M₀)) * ‖s - t‖ := by rw [Real.norm_eq_abs]; gcongr
      _ = c * ‖s - t‖ := by field_simp [hM₀_pos.ne']
  have hH_decomp : Set.EqOn (fun s ↦ H s (ξ s))
      (fun s ↦ H s (ξ t) + (H t (ξ s) - H t (ξ t)) + R s) (Set.Icc 0 T) := fun s hs ↦ by
    have hi_s1 : IntervalIntegrable (fun η ↦ F (ξ s) η) volume 0 t :=
      ((hF_slice_cont (ξ s)).mono (Set.ordConnected_Icc.uIcc_subset h0 ht)).intervalIntegrable
    have hi_s2 : IntervalIntegrable (fun η ↦ F (ξ s) η) volume t s :=
      ((hF_slice_cont (ξ s)).mono (Set.ordConnected_Icc.uIcc_subset ht hs)).intervalIntegrable
    have hi_t1 : IntervalIntegrable (fun η ↦ F (ξ t) η) volume 0 t :=
      ((hF_slice_cont (ξ t)).mono (Set.ordConnected_Icc.uIcc_subset h0 ht)).intervalIntegrable
    have hi_t2 : IntervalIntegrable (fun η ↦ F (ξ t) η) volume t s :=
      ((hF_slice_cont (ξ t)).mono (Set.ordConnected_Icc.uIcc_subset ht hs)).intervalIntegrable
    dsimp only [H, R]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_s1 hi_s2,
      ← intervalIntegral.integral_add_adjacent_intervals hi_t1 hi_t2,
      intervalIntegral.integral_sub hi_s2 hi_t2]
    ring
  refine ((((hH1.add hH2).add hR_deriv).congr hH_decomp (hH_decomp ht)).cexp.congr hfund_eq
    (hfund_eq t ht)).congr_deriv ?_
  have hFt_eq : F (ξ t) t = mfgSymbol B p δ lam t ω := by
    dsimp only [F, ξ]; rw [← charFlow_eq_exp_smul_exp hA ht ht ω, charFlow_self]
  have hsub_uIcc : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.ordConnected_Icc.uIcc_subset h0 ht
  have hfderiv_fund_eval : fderiv ℝ (fundCharFun A B p δ lam t) ω ω =
      -(fundCharFun A B p δ lam t ω) * D_spat (ξ t) := by
    rw [(hasFDerivAt_fundCharFun hA hB hp ht ω).fderiv, smul_apply, smul_eq_mul]
    congr 1
    have hmap_int : IntervalIntegrable (fun η ↦ Real.exp (2 * riccatiExponent A t η) •
          fderiv ℝ (mfgSymbol B p δ lam η) (charFlow A t η ω)) volume 0 t := by
      have hexp_t : ContinuousOn (fun η ↦ Real.exp (2 * (α t - α η))) (Set.uIcc 0 t) :=
        Real.continuous_exp.comp_continuousOn
          ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.uIcc 0 t)).mul
            ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ α t) (Set.uIcc 0 t)).sub
              (hα_cont.mono hsub_uIcc)))
      exact ((hexp_t.smul (continuousOn_mfgSymbolDeriv_comp δ lam hB hp (fun _ hη ↦ hsub_uIcc hη)
        continuousOn_id ((continuousOn_charFlow hA ht ω).mono hsub_uIcc))).congr
        fun η hη ↦ by
          rw [riccatiExponent_eq_integral_sub hA ht (hsub_uIcc hη),
            (hasFDerivAt_mfgSymbol B hp δ lam η _).fderiv]; rfl).intervalIntegrable
    have hmap_D : IntervalIntegrable (fun η ↦ Real.exp (-2 * α η) •
          mfgSymbolDeriv B p δ lam η (Real.exp (-2 * α η) • ξ t)) volume 0 t := by
      have hexp_s : ContinuousOn (fun η ↦ Real.exp (-2 * α η)) (Set.uIcc 0 t) :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hα_cont.mono hsub_uIcc))
      exact (hexp_s.smul (continuousOn_mfgSymbolDeriv_comp δ lam hB hp (fun _ hη ↦ hsub_uIcc hη)
        continuousOn_id (hexp_s.smul continuousOn_const))).intervalIntegrable
    rw [ContinuousLinearMap.intervalIntegral_apply hmap_int,
      show D_spat (ξ t) = (∫ η in (0 : ℝ)..t, Real.exp (-2 * α η) •
        mfgSymbolDeriv B p δ lam η (Real.exp (-2 * α η) • ξ t)) (ξ t) from rfl,
      ContinuousLinearMap.intervalIntegral_apply hmap_D]
    refine intervalIntegral.integral_congr fun η hη ↦ ?_
    have hηI : η ∈ Set.Icc 0 T := hsub_uIcc hη
    rw [(hasFDerivAt_mfgSymbol B hp δ lam η _).fderiv,
      ← charFlow_eq_exp_smul_exp hA ht hηI ω, riccatiExponent_eq_integral_sub hA ht hηI]
    simp only [smul_apply, ContinuousLinearMap.map_smul, smul_smul, ξ, α]
    congr 2; rw [← Real.exp_add]; congr 1; ring
  rw [← hfund_eq t ht, hFt_eq, hfderiv_fund_eval,
    show D_spat ((2 * A t) • ξ t) = (2 * (A t : ℂ)) * D_spat (ξ t) by
      rw [map_smul, Complex.real_smul]; push_cast; ring]
  ring

/-- The fundamental characteristic function `fundCharFun A B p δ lam` solves the
characteristic-function transport PDE `IsCharFunPDESolOn A B p δ lam (fun _ ↦ 1)` on
`Set.Icc 0 T`. -/
theorem isCharFunPDESolOn_fundCharFun {n : ℕ} (A : ℝ → ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ lam T : ℝ) (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) :
    IsCharFunPDESolOn A B p δ lam (fun _ ↦ 1) (Set.Icc 0 T) (fundCharFun A B p δ lam) := by
  rw [isCharFunPDESolOn_iff]
  refine ⟨fun t ht ↦ ⟨fun ω ↦ (hasFDerivAt_fundCharFun hA hB hp ht ω).differentiableAt,
    fun ω ↦ ?_⟩, fun _ ω ↦ fundCharFun_zero A B p δ lam ω⟩
  simpa only [mfgSymbol_apply] using hasDerivWithinAt_fundCharFun hA hB hp ht ω

/-- Any differentiable initial characteristic function `u₀` propagated along the characteristic
flow as `t ω ↦ fundCharFun A B p δ lam t ω * u₀ (charFlow A t 0 ω)` solves
`IsCharFunPDESolOn A B p δ lam u₀ (Set.Icc 0 T)`. -/
theorem isCharFunPDESolOn_fundCharFun_mul {n : ℕ} (A : ℝ → ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ lam T : ℝ) {u₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) (hu₀ : Differentiable ℝ u₀) :
    IsCharFunPDESolOn A B p δ lam u₀ (Set.Icc 0 T)
      (fun t ω ↦ fundCharFun A B p δ lam t ω * u₀ (charFlow A t 0 ω)) := by
  have hfund := isCharFunPDESolOn_fundCharFun A B p δ lam T hA hB hp
  rw [isCharFunPDESolOn_iff] at hfund ⊢
  refine ⟨fun t ht ↦ ?_, fun _ ω ↦ by rw [fundCharFun_zero, charFlow_self, one_mul]⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hu_t : Differentiable ℝ (fun ω ↦ u₀ (charFlow A t 0 ω)) := fun ω ↦
    (hu₀ (charFlow A t 0 ω)).comp ω
      (differentiableAt_id.const_smul (Real.exp (2 * riccatiExponent A t 0)))
  refine ⟨(hfund.1 t ht).1.mul hu_t, fun ω ↦ ?_⟩
  have hflow_eq : Set.EqOn (fun s ↦ charFlow A s 0 ω)
      (fun s ↦ Real.exp (2 * ∫ τ in (0 : ℝ)..s, A τ) • ω) (Set.Icc 0 T) := fun s _ ↦ by
    simp [charFlow_apply, riccatiExponent_apply]
  have hflow_deriv : HasDerivWithinAt (fun s ↦ charFlow A s 0 ω)
      ((2 * A t) • charFlow A t 0 ω) (Set.Icc 0 T) t := by
    refine ((((hasDerivWithinAt_integral_of_Icc hA h0 ht).const_mul 2).exp.smul_const ω).congr
      hflow_eq (hflow_eq ht)).congr_deriv ?_
    simp [charFlow_apply, riccatiExponent_apply, smul_smul, mul_comm]
  have hu₀_t_deriv : HasDerivWithinAt (fun s ↦ u₀ (charFlow A s 0 ω))
      (2 * (A t : ℂ) * fderiv ℝ u₀ (charFlow A t 0 ω) (charFlow A t 0 ω)) (Set.Icc 0 T) t := by
    refine ((hu₀ (charFlow A t 0 ω)).hasFDerivAt.comp_hasDerivWithinAt t hflow_deriv).congr_deriv ?_
    rw [ContinuousLinearMap.map_smul, Complex.real_smul]; push_cast; ring
  have hfderiv_prod :
      fderiv ℝ (fun ω' ↦ fundCharFun A B p δ lam t ω' * u₀ (charFlow A t 0 ω')) ω ω =
        fderiv ℝ (fundCharFun A B p δ lam t) ω ω * u₀ (charFlow A t 0 ω) +
          fundCharFun A B p δ lam t ω *
            fderiv ℝ u₀ (charFlow A t 0 ω) (charFlow A t 0 ω) := by
    have hf2 : HasFDerivAt (fun ω' ↦ u₀ (charFlow A t 0 ω'))
        ((fderiv ℝ u₀ (charFlow A t 0 ω)).comp (Real.exp (2 * riccatiExponent A t 0) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) ω :=
      (hu₀ (charFlow A t 0 ω)).hasFDerivAt.comp ω
        ((hasFDerivAt_id ω).const_smul (Real.exp (2 * riccatiExponent A t 0)))
    have hprod : fderiv ℝ (fun ω' ↦ fundCharFun A B p δ lam t ω' * u₀ (charFlow A t 0 ω')) ω =
        fundCharFun A B p δ lam t ω •
          ((fderiv ℝ u₀ (charFlow A t 0 ω)).comp (Real.exp (2 * riccatiExponent A t 0) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) +
          u₀ (charFlow A t 0 ω) • fderiv ℝ (fundCharFun A B p δ lam t) ω :=
      (((hfund.1 t ht).1 ω).hasFDerivAt.mul hf2).fderiv
    rw [hprod]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, ← charFlow_apply]
    ring
  refine (((hfund.1 t ht).2 ω).mul hu₀_t_deriv).congr_deriv ?_
  rw [hfderiv_prod]; ring

/-- For any probability measure `μ₀` with finite first moment `MemLp id 1 μ₀`, the explicit
solution `solCharFun A B p δ lam μ₀` solves
`IsCharFunPDESolOn A B p δ lam (measureMfgFourier μ₀) (Set.Icc 0 T)`. -/
theorem isCharFunPDESolOn_solCharFun {n : ℕ} (A : ℝ → ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ lam T : ℝ) (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ₀]
    (hμ₀ : MemLp id 1 μ₀) :
    IsCharFunPDESolOn A B p δ lam (measureMfgFourier μ₀) (Set.Icc 0 T)
      (solCharFun A B p δ lam μ₀) := by
  have hfun : solCharFun A B p δ lam μ₀ =
      fun t ω ↦ fundCharFun A B p δ lam t ω * measureMfgFourier μ₀ (charFlow A t 0 ω) := by
    ext t ω; exact solCharFun_apply A B p δ lam μ₀ t ω
  rw [hfun]
  have hμ₀' : MemLp id ((1 : ℕ) : ENNReal) μ₀ := Nat.cast_one (R := ENNReal) ▸ hμ₀
  exact isCharFunPDESolOn_fundCharFun_mul A B p δ lam T hA hB hp
    ((contDiff_measureMfgFourier hμ₀').differentiable (by decide))

/-- Uniqueness along characteristics: if `u` is jointly differentiable on
`Set.Icc 0 T ×ˢ Set.univ` and solves `IsCharFunPDESolOn A B p δ lam u₀ (Set.Icc 0 T) u`, then
for every `t ∈ Set.Icc 0 T` and every `ω`,
`u t ω = fundCharFun A B p δ lam t ω * u₀ (charFlow A t 0 ω)`. -/
theorem eqOn_solCharFun_of_isCharFunPDESolOn {n : ℕ}
    {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T : ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℂ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p)
    (hu_diff : DifferentiableOn ℝ (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hu : IsCharFunPDESolOn A B p δ lam u₀ (Set.Icc 0 T) u) :
    ∀ t ∈ Set.Icc 0 T, ∀ ω,
      u t ω = fundCharFun A B p δ lam t ω * u₀ (charFlow A t 0 ω) := by
  rw [isCharFunPDESolOn_iff] at hu
  intro t ht ω
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with hT0 | hT_pos
  · have ht0 : t = 0 := le_antisymm (hT0 ▸ ht.2) ht.1
    subst ht0
    rw [hu.2 h0 ω, fundCharFun_zero, charFlow_self, one_mul]
  · let α : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, A τ
    have hα_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt α (A s) (Set.Icc 0 T) s :=
      fun s hs ↦ hasDerivWithinAt_integral_of_Icc hA h0 hs
    let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin n) := fun s ↦ (s, charFlow A t s ω)
    have hγ_maps : Set.MapsTo γ (Set.Icc 0 T) (Set.Icc 0 T ×ˢ Set.univ) :=
      fun s hs ↦ ⟨hs, trivial⟩
    have hγ_deriv : ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt γ (1, (-2 * A s) • charFlow A t s ω) (Set.Icc 0 T) s := fun s hs ↦ by
      have hchar_eq : Set.EqOn (fun r ↦ charFlow A t r ω)
          (fun r ↦ Real.exp (2 * (α t - α r)) • ω) (Set.Icc 0 T) := fun r hr ↦ by
        dsimp only
        rw [charFlow_apply, riccatiExponent_eq_integral_sub hA ht hr]
      have hexp_deriv : HasDerivWithinAt (fun r ↦ Real.exp (2 * (α t - α r)) • ω)
          ((Real.exp (2 * (α t - α s)) * (-2 * A s)) • ω) (Set.Icc 0 T) s :=
        ((((hasDerivWithinAt_const s _ (α t)).sub (hα_deriv s hs)).const_mul 2).exp.congr_deriv
          (by simp only [Pi.sub_apply]; ring)).smul_const ω
      refine (hasDerivWithinAt_id s (Set.Icc 0 T)).prodMk
        ((hexp_deriv.congr hchar_eq (hchar_eq hs)).congr_deriv ?_)
      have hcs : charFlow A t s ω = Real.exp (2 * (α t - α s)) • ω := hchar_eq hs
      rw [hcs, smul_smul, mul_comm]
    let w : ℝ → ℂ := fun s ↦ u s (charFlow A t s ω)
    have hw_deriv : ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt w (-(mfgSymbol B p δ lam s (charFlow A t s ω)) * w s)
          (Set.Icc 0 T) s := fun s hs ↦ by
      let x := charFlow A t s ω
      let D := fderivWithin ℝ (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) (s, x)
      have hu_fderiv : HasFDerivWithinAt (Function.uncurry u) D (Set.Icc 0 T ×ˢ Set.univ) (s, x) :=
        (hu_diff (s, x) ⟨hs, trivial⟩).hasFDerivWithinAt
      have hD_time : D (1, 0) = 2 * (A s : ℂ) * fderiv ℝ (u s) x x -
          mfgSymbol B p δ lam s x * u s x := by
        have hpair_deriv : HasDerivWithinAt (fun r ↦ (r, x))
            ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) (Set.Icc 0 T) s :=
          (hasDerivWithinAt_id s (Set.Icc 0 T)).prodMk (hasDerivWithinAt_const s _ x)
        have hdt_1' := hu_fderiv.comp_hasDerivWithinAt s hpair_deriv
          (fun _ hr ↦ Set.mk_mem_prod hr (Set.mem_univ x))
        have hdt_1 : HasDerivWithinAt (fun r ↦ u r x) (D (1, 0)) (Set.Icc 0 T) s := hdt_1'
        have hdt_2 := (hu.1 s hs).2 x
        rw [← mfgSymbol_apply] at hdt_2
        exact (hdt_1.derivWithin (uniqueDiffOn_Icc hT_pos s hs)).symm.trans
          (hdt_2.derivWithin (uniqueDiffOn_Icc hT_pos s hs))
      have hD_space : D (0, x) = fderiv ℝ (u s) x x := by
        have hdx_1 : HasFDerivAt (u s)
            (D.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) x :=
          hasFDerivWithinAt_univ.mp (hu_fderiv.comp x
            (hasFDerivAt_prodMk_right s x).hasFDerivWithinAt (fun _ _ ↦ ⟨hs, trivial⟩))
        exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ ↦ L x)
          (hdx_1.unique ((hu.1 s hs).1 x).hasFDerivAt)
      have hsplit : ((1 : ℝ), (-2 * A s) • x) =
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) + (-2 * A s) • ((0 : ℝ), x) := by
        ext <;> simp
      refine (hu_fderiv.comp_hasDerivWithinAt s (hγ_deriv s hs) hγ_maps).congr_deriv ?_
      rw [hsplit, map_add, map_smul, hD_time, hD_space, Complex.real_smul]
      push_cast; dsimp only [w, x]; ring
    let E : ℝ → ℂ := fun s ↦
      Complex.exp (∫ η in (0 : ℝ)..s, mfgSymbol B p δ lam η (charFlow A t η ω))
    have hE_deriv : ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt E (E s * mfgSymbol B p δ lam s (charFlow A t s ω)) (Set.Icc 0 T) s :=
      fun s hs ↦ (hasDerivWithinAt_integral_of_Icc
        (continuousOn_mfgSymbol_comp δ lam hB hp (fun _ hη ↦ hη) continuousOn_id
          (continuousOn_charFlow hA ht ω)) h0 hs).cexp
    have hconst : E t * w t = E 0 * w 0 := by
      have h := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ ((hE_deriv s hs).mul (hw_deriv s hs)).congr_deriv (by ring))
        (C := 0) (fun _ _ ↦ norm_zero.le) h0 ht
      rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    have hmul_inv : fundCharFun A B p δ lam t ω * E t = 1 := by
      rw [fundCharFun_apply]; dsimp only [E]
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc u t ω = 1 * w t := by simp [w]
      _ = (fundCharFun A B p δ lam t ω * E t) * w t := by rw [hmul_inv]
      _ = fundCharFun A B p δ lam t ω * (E 0 * w 0) := by rw [← hconst]; ring
      _ = fundCharFun A B p δ lam t ω * u₀ (charFlow A t 0 ω) := by
          dsimp only [E, w]
          simp [hu.2 h0]

/-- Uniqueness corollary for initial measure characteristic functions `u₀ = measureMfgFourier μ₀`:
any jointly differentiable solution `u` of `IsCharFunPDESolOn A B p δ lam (measureMfgFourier μ₀)
(Set.Icc 0 T)` equals `solCharFun A B p δ lam μ₀` on `Set.Icc 0 T`. -/
theorem eqOn_solCharFun_of_measureMfgFourier {n : ℕ}
    {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T : ℝ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℂ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p)
    (hu_diff : DifferentiableOn ℝ (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hu : IsCharFunPDESolOn A B p δ lam (measureMfgFourier μ₀) (Set.Icc 0 T) u) :
    ∀ t ∈ Set.Icc 0 T, ∀ ω, u t ω = solCharFun A B p δ lam μ₀ t ω := fun t ht ω ↦ by
  rw [solCharFun_apply]
  exact eqOn_solCharFun_of_isCharFunPDESolOn hA hB hp hu_diff hu t ht ω

end CharacteristicSolution

/-! ### 4. Non-vacuous `n = 2` witness -/

section Witness

/-- Non-vacuous `n = 2` witness verifying `isCharFunPDESolOn_fundCharFun` on concrete coefficients
`A ≡ 1`, `B ≡ e₀`, `p = TauCeti.heatKernel (1 / 2)`, `δ = 1`, `lam = 1`, `T = 1`, together with
nontrivial attenuation `‖fundCharFun A B p 1 1 1 e₀‖ < 1` and `fundCharFun A B p 1 1 1 e₀ ≠ 1`. -/
theorem isCharFunPDESolOn_fundCharFun_witness_fin_two :
    let A : ℝ → ℝ := fun _ ↦ 1
    let B : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := TauCeti.heatKernel (1 / 2)
    let ω₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    IsCharFunPDESolOn A B p 1 1 (fun _ ↦ 1) (Set.Icc 0 1) (fundCharFun A B p 1 1) ∧
      ‖fundCharFun A B p 1 1 1 ω₀‖ < 1 ∧
      fundCharFun A B p 1 1 1 ω₀ ≠ 1 := by
  intro A B p ω₀
  have hp : IsJumpDensity p := isJumpDensity_heatKernel_half 2
  have hsol := isCharFunPDESolOn_fundCharFun A B p 1 1 1 continuousOn_const continuousOn_const hp
  have hfour_p : ∀ r : EuclideanSpace ℝ (Fin 2),
      mfgFourier p r = (Real.exp (-‖r‖ ^ 2 / 2) : ℂ) := fun r ↦ by
    rw [mfgFourier_eq_fourierIntegral, TauCeti.fourier_heatKernel (by norm_num)]
    congr 2
    have hnorm : ‖(2 * Real.pi)⁻¹ • r‖ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * ‖r‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (mul_pos two_pos Real.pi_pos), mul_pow]
    rw [hnorm]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsym_cont : ContinuousOn (fun η ↦ mfgSymbol B p 1 1 η (charFlow A 1 η ω₀))
      (Set.Icc 0 1) :=
    continuousOn_mfgSymbol_comp 1 1 continuousOn_const hp (fun _ hη ↦ hη) continuousOn_id
      (continuousOn_charFlow continuousOn_const h1_mem ω₀)
  have hre_ge : ∀ η ∈ Set.Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) ≤ (mfgSymbol B p 1 1 η (charFlow A 1 η ω₀)).re := by
    intro η hη
    have hric : (0 : ℝ) ≤ riccatiExponent A 1 η := by
      rw [riccatiExponent_apply]
      simp only [A, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      linarith [hη.2]
    have hnorm_ge : (1 : ℝ) ≤ ‖charFlow A 1 η ω₀‖ ^ 2 := by
      rw [charFlow_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      have hω₀ : ‖ω₀‖ = 1 := by simp [ω₀]
      rw [hω₀, one_pow, mul_one]
      exact one_le_pow₀ (Real.one_le_exp (by linarith))
    have hsym_eq : mfgSymbol B p 1 1 η (charFlow A 1 η ω₀) =
        ((‖charFlow A 1 η ω₀‖ ^ 2 / 2 + 1 - Real.exp (-‖charFlow A 1 η ω₀‖ ^ 2 / 2) : ℝ) : ℂ) +
          (⟪B η, charFlow A 1 η ω₀⟫_ℝ : ℂ) * Complex.I := by
      rw [mfgSymbol_apply, hfour_p]
      push_cast; ring
    rw [hsym_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero]
    have hexp_le : Real.exp (-‖charFlow A 1 η ω₀‖ ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        zero_le_two)
    linarith
  have hre_int : IntervalIntegrable
      (fun η ↦ (mfgSymbol B p 1 1 η (charFlow A 1 η ω₀)).re) volume 0 1 := by
    have h := (Complex.reCLM.continuous.comp_continuousOn hsym_cont).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
    simpa only [Function.comp_def, Complex.reCLM_apply] using h
  have hcomm : (∫ η in (0 : ℝ)..1, mfgSymbol B p 1 1 η (charFlow A 1 η ω₀)).re =
      ∫ η in (0 : ℝ)..1, (mfgSymbol B p 1 1 η (charFlow A 1 η ω₀)).re := by
    have h := Complex.reCLM.intervalIntegral_comp_comm
      (hsym_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    simpa only [Complex.reCLM_apply] using h.symm
  have hint_re : (1 / 2 : ℝ) ≤
      (∫ η in (0 : ℝ)..1, mfgSymbol B p 1 1 η (charFlow A 1 η ω₀)).re := by
    rw [hcomm]
    have hconst_int : ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) = (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    rw [← hconst_int]
    exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hre_int hre_ge
  have hnorm_lt : ‖fundCharFun A B p 1 1 1 ω₀‖ < 1 := by
    rw [fundCharFun_apply, Complex.norm_exp, Complex.neg_re]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨hsol, hnorm_lt, fun h1 ↦ ?_⟩
  rw [h1, norm_one] at hnorm_lt
  exact lt_irrefl 1 hnorm_lt

end Witness

end Papers.arxiv_2301_07076

end
