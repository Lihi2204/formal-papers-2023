module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hajłasz, Armin Schikorra, "On the
   Gromov non-embedding theorem", arXiv:2303.12960, https://arxiv.org/abs/2303.12960, DOI:
   https://doi.org/10.1090/proc/17688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12960.Defs

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2303_12960.MetricComparison
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Mollifier Pullback Estimates (Lemmas 2.1 and 2.2)

This module formalizes:
* smoothness, derivative formulas, and uniform convergence on compacts for `mollify`;
* the derivative bound `‖Df_ε‖_{L^∞(B(x₀, r))} ≤ ‖Dφ‖₁ [f]_{γ, ε, B(x₀, 2r)} ε^{γ - 1}`;
* **Lemma 2.1 (`T5`)**: pullback bound for `f_ε^* κ` with `f ∈ C^{0,γ}(U, ℝ^d)` and
  `κ ∈ Ω^k L^∞(ℝ^d)`;
* **Lemma 2.2 (`T7`)**: contact-form pullback bound
  `‖f_ε^* α‖_{L^∞(B(x₀, r))} ≤ 4^γ ‖Dφ‖₁ [f]^2_{γ, 2ε, B(x₀, 2r)} ε^{2γ - 1}`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology Filter
open scoped ContDiff NNReal Convolution

namespace Papers.arxiv_2303_12960

/-! ### Helper Lemmas for Rescaled Mollifier Derivatives -/

section MollifierHelpers

variable {m : ℕ}

private theorem contDiff_of_isStandardMollifier {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) : ContDiff ℝ ∞ φ :=
  ((isStandardMollifier_def φ).1 hφ).1

private theorem tsupport_subset_of_isStandardMollifier {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) : tsupport φ ⊆ Metric.ball 0 1 :=
  ((isStandardMollifier_def φ).1 hφ).2.1

private theorem continuous_fderiv_mollifier_scale {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) (ε : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ fderiv ℝ φ (ε⁻¹ • z) v) := by
  have hcd1 : ContDiff ℝ 1 φ := (contDiff_of_isStandardMollifier hφ).of_le (by simp)
  have h1 : Continuous (fun z ↦ fderiv ℝ φ z) := hcd1.continuous_fderiv one_ne_zero
  exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp h1).comp (continuous_const_smul ε⁻¹)

private theorem hasCompactSupport_fderiv_mollifier_scale {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε) (v : EuclideanSpace ℝ (Fin m)) :
    HasCompactSupport (fun z : EuclideanSpace ℝ (Fin m) ↦ fderiv ℝ φ (ε⁻¹ • z) v) := by
  have hcs1 : HasCompactSupport (fun z : EuclideanSpace ℝ (Fin m) ↦ fderiv ℝ φ z v) :=
    (hφ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : _ →L[ℝ] ℝ ↦ L v) rfl
  exact hcs1.comp_homeomorph (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne'))

private theorem continuous_norm_fderiv_mollifier_scale {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) (ε : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖fderiv ℝ φ (ε⁻¹ • z)‖) := by
  have hcd1 : ContDiff ℝ 1 φ := (contDiff_of_isStandardMollifier hφ).of_le (by simp)
  exact (hcd1.continuous_fderiv one_ne_zero).norm.comp (continuous_const_smul ε⁻¹)

private theorem hasCompactSupport_norm_fderiv_mollifier_scale {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖fderiv ℝ φ (ε⁻¹ • z)‖) :=
  ((hφ.hasCompactSupport.fderiv ℝ).norm).comp_homeomorph
    (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne'))

private theorem fderiv_mollifier_scale_eq_zero_of_not_lt {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε) {z : EuclideanSpace ℝ (Fin m)}
    (hz : ¬ ‖z‖ < ε) :
    fderiv ℝ φ (ε⁻¹ • z) = 0 := by
  have hnotmem : ε⁻¹ • z ∉ tsupport φ := by
    intro hmem
    have hball := tsupport_subset_of_isStandardMollifier hφ hmem
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε] at hball
    exact hz (((inv_mul_lt_iff₀ hε).1 hball).trans_eq (mul_one ε))
  exact image_eq_zero_of_notMem_tsupport fun h ↦ hnotmem (tsupport_fderiv_subset ℝ h)

private theorem integral_norm_fderiv_mollifier_scale {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {ε : ℝ} (hε : 0 < ε) :
    ∫ z : EuclideanSpace ℝ (Fin m), ‖fderiv ℝ φ (ε⁻¹ • z)‖ =
      ε ^ (m : ℝ) * ∫ z, ‖fderiv ℝ φ z‖ := by
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦ ‖fderiv ℝ φ u‖
  change ∫ z : EuclideanSpace ℝ (Fin m), g (ε⁻¹ • z) = _
  rw [Measure.integral_comp_smul]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
  rw [hdim, smul_eq_mul, abs_of_pos (inv_pos.2 (pow_pos (inv_pos.2 hε) m)), inv_pow, inv_inv,
    Real.rpow_natCast]

end MollifierHelpers

/-! ### Smoothness, Derivatives, and Uniform Convergence of `mollify` -/

section MollifierCalculus

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `mollify φ ε f` equals the Mathlib convolution `mollifierScale φ ε ⋆[lsmul ℝ ℝ, volume] f`. -/
private theorem mollify_eq_convolution (φ : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → F) :
    mollify φ ε f =
      (mollifierScale φ ε) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  ext x
  rw [mollify_apply, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply]

/-- Mollification of a continuous map by a standard mollifier is `C^∞`. -/
theorem contDiff_mollify {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin m) → F} (hf : Continuous f) :
    ContDiff ℝ ∞ (mollify φ ε f) := by
  rw [mollify_eq_convolution]
  exact (hasCompactSupport_mollifierScale hφ hε).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_mollifierScale hφ ε) hf.locallyIntegrable

/-- The rescaled mollifier has directional derivative
`D(φ_ε)(z)(v) = ε^{-m - 1} Dφ(ε⁻¹ • z)(v)`. -/
private theorem fderiv_mollifierScale_apply {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (z v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (mollifierScale φ ε) z v =
      ε ^ (-(m : ℝ) - 1) * fderiv ℝ φ (ε⁻¹ • z) v := by
  have hdiffφ : DifferentiableAt ℝ φ (ε⁻¹ • z) :=
    (contDiff_of_isStandardMollifier hφ).differentiable (by simp) (ε⁻¹ • z)
  let S : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ε⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))
  have hcomp : HasFDerivAt (fun y ↦ φ (S y)) ((fderiv ℝ φ (S z)).comp S) z :=
    hdiffφ.hasFDerivAt.comp z S.hasFDerivAt
  have hfun : mollifierScale φ ε = fun y ↦ ε ^ (-(m : ℝ)) * φ (S y) := by
    ext y; simp [mollifierScale_apply, S]
  rw [hfun]
  have hhas : HasFDerivAt (fun y ↦ ε ^ (-(m : ℝ)) * φ (S y))
      (ε ^ (-(m : ℝ)) • ((fderiv ℝ φ (S z)).comp S)) z :=
    hcomp.const_mul (ε ^ (-(m : ℝ)))
  rw [hhas.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, S,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  rw [show ε ^ (-(m : ℝ) - 1) = ε ^ (-(m : ℝ)) * ε⁻¹ by
    rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_neg_one]]
  ring

/-- Raw directional derivative formula for `mollify`:
`Df_ε(x)(v) = ε^{-m-1} ∫ (Dφ(z/ε)(v)) • f(x - z) dz`. -/
theorem fderiv_mollify_eq_raw {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin m) → F} (hf : Continuous f)
    (x v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (mollify φ ε f) x v =
      ε ^ (-(m : ℝ) - 1) • ∫ z, (fderiv ℝ φ (ε⁻¹ • z) v) • f (x - z) := by
  rw [mollify_eq_convolution]
  have hc := hasCompactSupport_mollifierScale hφ hε
  have hcd : ContDiff ℝ 1 (mollifierScale φ ε) := (contDiff_mollifierScale hφ ε).of_le (by simp)
  have hhas := hc.hasFDerivAt_convolution_left (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
    hcd hf.locallyIntegrable x
  have hconv : fderiv ℝ ((mollifierScale φ ε) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x v =
      ∫ z, (fderiv ℝ (mollifierScale φ ε) z v) • f (x - z) := by
    rw [hhas.fderiv, convolution_def]
    have hint : Integrable (fun z ↦
        (ContinuousLinearMap.lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin m))
          (fderiv ℝ (mollifierScale φ ε) z) (f (x - z))) volume := by
      have hcont : Continuous (fun z ↦
          (ContinuousLinearMap.lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin m))
            (fderiv ℝ (mollifierScale φ ε) z) (f (x - z))) := by
        have h1 : Continuous (fun z ↦ fderiv ℝ (mollifierScale φ ε) z) :=
          hcd.continuous_fderiv one_ne_zero
        have h2 : Continuous (fun z ↦ f (x - z)) := hf.comp (continuous_const.sub continuous_id)
        exact ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin m))).continuous₂.comp
          (h1.prodMk h2)
      refine hcont.integrable_of_hasCompactSupport ?_
      refine (hc.fderiv ℝ).mono ?_
      intro z hz
      simp only [Function.mem_support, ne_eq] at hz ⊢
      intro h0
      apply hz
      simp [h0]
    rw [ContinuousLinearMap.integral_apply hint v]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [ContinuousLinearMap.precompL]
  rw [hconv, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [fderiv_mollifierScale_apply hφ hε z v, mul_smul]

/-- The directional derivative of `φ(ε⁻¹ • ·)` integrates to `0`. -/
private theorem integral_fderiv_mollifier_scale_eq_zero {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) {ε : ℝ} (v : EuclideanSpace ℝ (Fin m)) :
    ∫ z, fderiv ℝ φ (ε⁻¹ • z) v = 0 := by
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦ fderiv ℝ φ u v
  change ∫ z, g (ε⁻¹ • z) = 0
  rw [Measure.integral_comp_smul]
  have hzero : ∫ z, fderiv ℝ φ z v = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      ((contDiff_of_isStandardMollifier hφ).of_le (by simp)) hφ.hasCompactSupport v
  change |((ε⁻¹ : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))⁻¹| •
      ∫ z, fderiv ℝ φ z v = 0
  rw [hzero, smul_zero]

/-- Subtracted derivative formula (`main.tex:314`):
`Df_ε(x)(v) = ε^{-m-1} ∫ (Dφ(z/ε)(v)) • (f(x - z) - f(x)) dz`. -/
theorem fderiv_mollify_eq [CompleteSpace F] {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin m) → F} (hf : Continuous f)
    (x v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (mollify φ ε f) x v =
      ε ^ (-(m : ℝ) - 1) • ∫ z, (fderiv ℝ φ (ε⁻¹ • z) v) • (f (x - z) - f x) := by
  rw [fderiv_mollify_eq_raw hφ hε hf x v]
  congr 1
  have hcont_dφ := continuous_fderiv_mollifier_scale hφ ε v
  have hcs_dφ := hasCompactSupport_fderiv_mollifier_scale hφ hε v
  have hint1 : Integrable (fun z ↦ (fderiv ℝ φ (ε⁻¹ • z) v) • f (x - z)) volume :=
    (hcont_dφ.smul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hcs_dφ.smul_right
  have hint2 : Integrable (fun z ↦ (fderiv ℝ φ (ε⁻¹ • z) v) • f x) volume :=
    (hcont_dφ.smul continuous_const).integrable_of_hasCompactSupport hcs_dφ.smul_right
  have hsub : (fun z ↦ (fderiv ℝ φ (ε⁻¹ • z) v) • (f (x - z) - f x)) =
      fun z ↦ (fderiv ℝ φ (ε⁻¹ • z) v) • f (x - z) - (fderiv ℝ φ (ε⁻¹ • z) v) • f x := by
    ext z; rw [smul_sub]
  rw [hsub, integral_sub hint1 hint2, integral_smul_const,
    integral_fderiv_mollifier_scale_eq_zero hφ v, zero_smul, sub_zero]

/-- Radial retraction of `ℝ^m` onto `closedBall x₀ ρ`. -/
private def ballRetract {m : ℕ} (x₀ : EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  x₀ + ρ • (radialRetract m (ρ⁻¹ • (y - x₀))).1

private theorem lipschitzWith_ballRetract {m : ℕ} (x₀ : EuclideanSpace ℝ (Fin m)) {ρ : ℝ}
    (hρ : 0 < ρ) : LipschitzWith 1 (ballRetract x₀ ρ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  simp only [NNReal.coe_one, one_mul, ballRetract, dist_eq_norm, add_sub_add_left_eq_sub,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
  have h1 : ‖(radialRetract m (ρ⁻¹ • (y - x₀))).1 - (radialRetract m (ρ⁻¹ • (z - x₀))).1‖ ≤
      ‖ρ⁻¹ • (y - x₀) - ρ⁻¹ • (z - x₀)‖ := by
    simpa only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using
      (lipschitzWith_radialRetract m).dist_le_mul (ρ⁻¹ • (y - x₀)) (ρ⁻¹ • (z - x₀))
  calc ρ * ‖(radialRetract m (ρ⁻¹ • (y - x₀))).1 - (radialRetract m (ρ⁻¹ • (z - x₀))).1‖
      ≤ ρ * ‖ρ⁻¹ • (y - x₀) - ρ⁻¹ • (z - x₀)‖ := by gcongr
    _ = ρ * (ρ⁻¹ * ‖y - z‖) := by
        rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hρ)]
    _ = ‖y - z‖ := by rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]

private theorem ballRetract_mem_closedBall {m : ℕ} (x₀ : EuclideanSpace ℝ (Fin m)) {ρ : ℝ}
    (hρ : 0 < ρ) (y : EuclideanSpace ℝ (Fin m)) :
    ballRetract x₀ ρ y ∈ Metric.closedBall x₀ ρ := by
  rw [mem_closedBall, dist_eq_norm, ballRetract, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hρ]
  have hle : ‖(radialRetract m (ρ⁻¹ • (y - x₀))).1‖ ≤ 1 := by
    simpa only [mem_closedBall_zero_iff] using (radialRetract m (ρ⁻¹ • (y - x₀))).2
  nlinarith

private theorem ballRetract_eq_self {m : ℕ} {x₀ y : EuclideanSpace ℝ (Fin m)} {ρ : ℝ}
    (hρ : 0 < ρ) (hy : y ∈ Metric.closedBall x₀ ρ) :
    ballRetract x₀ ρ y = y := by
  have hmem : ρ⁻¹ • (y - x₀) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
    rw [mem_closedBall, dist_eq_norm] at hy
    exact (inv_mul_le_iff₀ hρ).2 (by simpa only [mul_one] using hy)
  have hfix := radialRetract_of_mem_closedBall m ⟨ρ⁻¹ • (y - x₀), hmem⟩
  simp only [ballRetract, hfix, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]

private theorem holderWith_comp_ballRetract {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    {C γ : ℝ≥0} {U : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → X}
    (hf : HolderOnWith C γ f U) {x₀ : EuclideanSpace ℝ (Fin m)} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : Metric.closedBall x₀ ρ ⊆ U) :
    HolderWith C γ (f ∘ ballRetract x₀ ρ) := by
  intro y z
  calc edist (f (ballRetract x₀ ρ y)) (f (ballRetract x₀ ρ z))
      ≤ C * edist (ballRetract x₀ ρ y) (ballRetract x₀ ρ z) ^ (γ : ℝ) :=
        hf _ (hsub (ballRetract_mem_closedBall x₀ hρ y)) _
          (hsub (ballRetract_mem_closedBall x₀ hρ z))
    _ ≤ C * edist y z ^ (γ : ℝ) := by
        gcongr
        simpa using (lipschitzWith_ballRetract x₀ hρ) y z

private theorem localHolderSeminorm_comp_ballRetract_le {m : ℕ} {X : Type*} [PseudoMetricSpace X]
    {C γ : ℝ≥0} {U : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → X}
    (hf : HolderOnWith C γ f U) {x₀ : EuclideanSpace ℝ (Fin m)} {r ρ δ : ℝ}
    (hU : Metric.ball x₀ (2 * r) ⊆ U) (hρ : 0 < ρ) (hρr : ρ < 2 * r) :
    localHolderSeminorm (γ : ℝ) δ (Metric.ball x₀ (2 * r)) (f ∘ ballRetract x₀ ρ) ≤
      localHolderSeminorm (γ : ℝ) δ (Metric.ball x₀ (2 * r)) f := by
  refine localHolderSeminorm_le_of_forall (localHolderSeminorm_nonneg _ _ _ _)
    fun a _ b _ _ hab ↦ ?_
  have ha' : ballRetract x₀ ρ a ∈ Metric.ball x₀ (2 * r) :=
    closedBall_subset_ball hρr (ballRetract_mem_closedBall x₀ hρ a)
  have hb' : ballRetract x₀ ρ b ∈ Metric.ball x₀ (2 * r) :=
    closedBall_subset_ball hρr (ballRetract_mem_closedBall x₀ hρ b)
  have hlip : ‖ballRetract x₀ ρ a - ballRetract x₀ ρ b‖ ≤ ‖a - b‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      (lipschitzWith_ballRetract x₀ hρ).dist_le_mul a b
  have hM := localHolderSeminorm_nonneg (γ : ℝ) δ (Metric.ball x₀ (2 * r)) f
  calc dist (f (ballRetract x₀ ρ a)) (f (ballRetract x₀ ρ b))
      ≤ localHolderSeminorm (γ : ℝ) δ (Metric.ball x₀ (2 * r)) f *
          ‖ballRetract x₀ ρ a - ballRetract x₀ ρ b‖ ^ (γ : ℝ) :=
        dist_le_localHolderSeminorm (hf.mono hU) ha' hb' (hlip.trans hab)
    _ ≤ localHolderSeminorm (γ : ℝ) δ (Metric.ball x₀ (2 * r)) f * ‖a - b‖ ^ (γ : ℝ) := by
        gcongr

private theorem mollify_eventuallyEq_comp_ballRetract {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : IsStandardMollifier φ)
    {f : EuclideanSpace ℝ (Fin m) → E} {x₀ x : EuclideanSpace ℝ (Fin m)} {ε ρ : ℝ}
    (hε : 0 < ε) (hρ : ‖x - x₀‖ + ε < ρ) :
    mollify φ ε f =ᶠ[𝓝 x] mollify φ ε (f ∘ ballRetract x₀ ρ) := by
  have hρ_pos : 0 < ρ := by linarith [norm_nonneg (x - x₀)]
  have hη : 0 < ρ - (‖x - x₀‖ + ε) := sub_pos.2 hρ
  filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hη)] with y hy
  simp only [mollify_apply]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ tsupport (mollifierScale φ ε)
  · have hz_ball : ‖z‖ < ε := by
      simpa only [mem_ball_zero_iff] using tsupport_mollifierScale_subset hφ hε hz
    have hy_ball : ‖y - x‖ < ρ - (‖x - x₀‖ + ε) := by
      simpa only [mem_ball, dist_eq_norm] using hy
    have hyz : y - z ∈ Metric.closedBall x₀ ρ := by
      rw [mem_closedBall, dist_eq_norm]
      have hdecomp : y - z - x₀ = (y - x) + (x - x₀) - z := by abel
      rw [hdecomp]
      calc ‖(y - x) + (x - x₀) - z‖
          ≤ ‖(y - x) + (x - x₀)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ ‖y - x‖ + ‖x - x₀‖ + ‖z‖ := by linarith [norm_add_le (y - x) (x - x₀)]
        _ ≤ ρ := by linarith
    simp only [Function.comp_apply, ballRetract_eq_self hρ_pos hyz]
  · have hz0 : mollifierScale φ ε z = 0 := image_eq_zero_of_notMem_tsupport hz
    rw [mollifierScale_apply, Real.rpow_neg hε.le, Real.rpow_natCast] at hz0
    simp [hz0]

/-- Derivative norm estimate for globally continuous maps. -/
private theorem norm_fderiv_mollify_le_of_continuous [CompleteSpace F]
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : IsStandardMollifier φ) {C γ : ℝ≥0}
    {U : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → F}
    (hf_cont : Continuous f) (hf : HolderOnWith C γ f U)
    {x₀ : EuclideanSpace ℝ (Fin m)} {r ε : ℝ}
    (hU : Metric.ball x₀ (2 * r) ⊆ U) (hε : 0 < ε) (hεr : ε < r)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Metric.ball x₀ r) :
    ‖fderiv ℝ (mollify φ ε f) x‖ ≤
      (∫ z, ‖fderiv ℝ φ z‖) * localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f *
        ε ^ ((γ : ℝ) - 1) := by
  have hM_nonneg : 0 ≤ localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f :=
    localHolderSeminorm_nonneg _ _ _ _
  have hI_nonneg : 0 ≤ ∫ z, ‖fderiv ℝ φ z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_mollify_eq hφ hε hf_cont x v, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hε _)]
  have hdom_int : Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
      (‖fderiv ℝ φ (ε⁻¹ • z)‖ * ‖v‖) *
        (localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f * ε ^ (γ : ℝ))) volume :=
    (((continuous_norm_fderiv_mollifier_scale hφ ε).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_fderiv_mollifier_scale hφ hε)).mul_const ‖v‖).mul_const _
  have hpt : ∀ z : EuclideanSpace ℝ (Fin m),
      ‖(fderiv ℝ φ (ε⁻¹ • z) v) • (f (x - z) - f x)‖ ≤
        (‖fderiv ℝ φ (ε⁻¹ • z)‖ * ‖v‖) *
          (localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f * ε ^ (γ : ℝ)) := by
    intro z
    by_cases hz : ‖z‖ < ε
    · have hxz_mem : x - z ∈ Metric.ball x₀ (2 * r) := by
        rw [mem_ball, dist_eq_norm] at hx ⊢
        calc ‖x - z - x₀‖ = ‖(x - x₀) - z‖ := by congr 1; abel
          _ ≤ ‖x - x₀‖ + ‖z‖ := norm_sub_le _ _
          _ < r + ε := add_lt_add hx hz
          _ < 2 * r := by linarith
      have hx_mem : x ∈ Metric.ball x₀ (2 * r) :=
        Metric.ball_subset_ball (by linarith) hx
      have hdist : ‖f (x - z) - f x‖ ≤
          localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f * ε ^ (γ : ℝ) := by
        have h1 := dist_le_localHolderSeminorm (hf.mono hU) hxz_mem hx_mem
          (by simpa [sub_sub_cancel_left, norm_neg] using hz.le)
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg] at h1
        calc ‖f (x - z) - f x‖
            ≤ localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f * ‖z‖ ^ (γ : ℝ) := h1
          _ ≤ localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f * ε ^ (γ : ℝ) := by
              gcongr
      rw [norm_smul, Real.norm_eq_abs]
      have hop : |fderiv ℝ φ (ε⁻¹ • z) v| ≤ ‖fderiv ℝ φ (ε⁻¹ • z)‖ * ‖v‖ :=
        (fderiv ℝ φ (ε⁻¹ • z)).le_opNorm v
      exact mul_le_mul hop hdist (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · have hzero := fderiv_mollifier_scale_eq_zero_of_not_lt hφ hε hz
      simp [hzero]
  have hle_int := norm_integral_le_of_norm_le hdom_int (Eventually.of_forall hpt)
  have hscale := integral_norm_fderiv_mollifier_scale (φ := φ) hε
  calc ε ^ (-(m : ℝ) - 1) * ‖∫ z, (fderiv ℝ φ (ε⁻¹ • z) v) • (f (x - z) - f x)‖
      ≤ ε ^ (-(m : ℝ) - 1) * ∫ z, (‖fderiv ℝ φ (ε⁻¹ • z)‖ * ‖v‖) *
          (localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f * ε ^ (γ : ℝ)) := by
        gcongr
    _ = ε ^ (-(m : ℝ) - 1) * ((∫ z, ‖fderiv ℝ φ (ε⁻¹ • z)‖) * ‖v‖ *
          (localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f * ε ^ (γ : ℝ))) := by
        rw [integral_mul_const, integral_mul_const]
    _ = (ε ^ (-(m : ℝ) - 1) * ε ^ (m : ℝ) * ε ^ (γ : ℝ)) *
          ((∫ z, ‖fderiv ℝ φ z‖) *
            localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f * ‖v‖) := by
        rw [hscale]; ring
    _ = (∫ z, ‖fderiv ℝ φ z‖) * localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f *
          ε ^ ((γ : ℝ) - 1) * ‖v‖ := by
        have hpow : ε ^ (-(m : ℝ) - 1) * ε ^ (m : ℝ) * ε ^ (γ : ℝ) = ε ^ ((γ : ℝ) - 1) := by
          rw [← Real.rpow_add hε, ← Real.rpow_add hε]
          congr 1; ring
        rw [hpow]; ring

/-- Derivative norm estimate (`main.tex:316`):
`‖Df_ε(x)‖ ≤ ‖Dφ‖₁ [f]_{γ, ε, B(x₀, 2r)} ε^{γ - 1}` for `f ∈ C^{0,γ}(U, F)` with `γ > 0`,
`B(x₀, 2r) ⊆ U`, `0 < ε < r`, and `x ∈ B(x₀, r)`. -/
theorem norm_fderiv_mollify_le [CompleteSpace F] {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) {C γ : ℝ≥0} (hγ : 0 < γ)
    {U : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → F}
    (hf : HolderOnWith C γ f U) {x₀ : EuclideanSpace ℝ (Fin m)} {r ε : ℝ}
    (hU : Metric.ball x₀ (2 * r) ⊆ U) (hε : 0 < ε) (hεr : ε < r)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Metric.ball x₀ r) :
    ‖fderiv ℝ (mollify φ ε f) x‖ ≤
      (∫ z, ‖fderiv ℝ φ z‖) * localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f *
        ε ^ ((γ : ℝ) - 1) := by
  have hx_lt : ‖x - x₀‖ < r := by simpa only [mem_ball, dist_eq_norm] using hx
  let ρ : ℝ := (‖x - x₀‖ + ε + 2 * r) / 2
  have hρ_gt : ‖x - x₀‖ + ε < ρ := by dsimp only [ρ]; linarith
  have hρ_lt : ρ < 2 * r := by dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := by linarith [norm_nonneg (x - x₀)]
  have hsub : Metric.closedBall x₀ ρ ⊆ U := (closedBall_subset_ball hρ_lt).trans hU
  let g := f ∘ ballRetract x₀ ρ
  have hg_hold : HolderWith C γ g := holderWith_comp_ballRetract hf hρ_pos hsub
  have hev := mollify_eventuallyEq_comp_ballRetract hφ (f := f) hε hρ_gt
  have hI_nonneg : 0 ≤ ∫ z, ‖fderiv ℝ φ z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  calc ‖fderiv ℝ (mollify φ ε f) x‖
      = ‖fderiv ℝ (mollify φ ε g) x‖ := by rw [hev.fderiv_eq]
    _ ≤ (∫ z, ‖fderiv ℝ φ z‖) * localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) g *
          ε ^ ((γ : ℝ) - 1) :=
        norm_fderiv_mollify_le_of_continuous hφ (hg_hold.continuous hγ)
          (hg_hold.holderOnWith U) hU hε hεr hx
    _ ≤ (∫ z, ‖fderiv ℝ φ z‖) * localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f *
          ε ^ ((γ : ℝ) - 1) := by
        gcongr
        exact localHolderSeminorm_comp_ballRetract_le hf hU hρ_pos hρ_lt

/-- Uniform convergence on compact sets of mollifications `mollify φ (s i) f → f` as `s i → 0⁺`. -/
theorem tendstoUniformlyOn_mollify [CompleteSpace F] {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) {f : EuclideanSpace ℝ (Fin m) → F} (hf : Continuous f)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) {s : ℕ → ℝ}
    (hs_pos : ∀ i, 0 < s i) (hs_lim : Tendsto s atTop (𝓝 0)) :
    TendstoUniformlyOn (fun i ↦ mollify φ (s i) f) f atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hK1 : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  have huc : UniformContinuousOn f (Metric.cthickening 1 K) :=
    hK1.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδf⟩ := huc (η / 2) (half_pos hη)
  have hev : ∀ᶠ i in atTop, s i < min δ 1 := by
    have hlt := (Metric.tendsto_nhds.1 hs_lim) (min δ 1) (lt_min hδ one_pos)
    filter_upwards [hlt] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_pos (hs_pos i)] at hi
    exact hi
  filter_upwards [hev] with i hi x hx
  have hsi : 0 < s i := hs_pos i
  have hsub : f x - mollify φ (s i) f x =
      ∫ z, mollifierScale φ (s i) z • (f x - f (x - z)) := by
    have hcs := hasCompactSupport_mollifierScale hφ hsi
    have hcont_m := (contDiff_mollifierScale hφ (s i)).continuous
    have hint1 : Integrable (fun z ↦ mollifierScale φ (s i) z • f x) volume :=
      (hcont_m.smul continuous_const).integrable_of_hasCompactSupport hcs.smul_right
    have hint2 : Integrable (fun z ↦ mollifierScale φ (s i) z • f (x - z)) volume :=
      (hcont_m.smul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        hcs.smul_right
    have hfx : f x = ∫ z, mollifierScale φ (s i) z • f x := by
      rw [integral_smul_const, integral_mollifierScale hφ hsi, one_smul]
    calc f x - mollify φ (s i) f x
        = (∫ z, mollifierScale φ (s i) z • f x) -
            ∫ z, mollifierScale φ (s i) z • f (x - z) := by
          rw [← hfx, mollify_apply]
      _ = ∫ z, (mollifierScale φ (s i) z • f x - mollifierScale φ (s i) z • f (x - z)) :=
          (integral_sub hint1 hint2).symm
      _ = ∫ z, mollifierScale φ (s i) z • (f x - f (x - z)) :=
          integral_congr_ae (Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm)
  rw [dist_eq_norm, hsub]
  have hdom : Integrable (fun z ↦ mollifierScale φ (s i) z * (η / 2)) volume :=
    ((contDiff_mollifierScale hφ (s i)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierScale hφ hsi)).mul_const (η / 2)
  have hpt : ∀ z, ‖mollifierScale φ (s i) z • (f x - f (x - z))‖ ≤
      mollifierScale φ (s i) z * (η / 2) := by
    intro z
    by_cases hz : ‖z‖ < s i
    · have hx_in : x ∈ Metric.cthickening 1 K := Metric.self_subset_cthickening (E := K) hx
      have hxz_in : x - z ∈ Metric.cthickening 1 K := by
        refine Metric.mem_cthickening_of_dist_le (x - z) x 1 K hx ?_
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact (hz.trans_le (hi.le.trans (min_le_right _ _))).le
      have hdist_lt : dist x (x - z) < δ := by
        rw [dist_eq_norm, sub_sub_cancel]
        exact hz.trans (hi.trans_le (min_le_left _ _))
      have hfbound : ‖f x - f (x - z)‖ < η / 2 := by
        simpa only [dist_eq_norm] using hδf x hx_in (x - z) hxz_in hdist_lt
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mollifierScale_nonneg hφ hsi z)]
      exact mul_le_mul_of_nonneg_left hfbound.le (mollifierScale_nonneg hφ hsi z)
    · have hm0 : mollifierScale φ (s i) z = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hz ?_
        simpa only [mem_ball_zero_iff] using tsupport_mollifierScale_subset hφ hsi hmem
      rw [hm0]; simp
  calc ‖∫ z, mollifierScale φ (s i) z • (f x - f (x - z))‖
      ≤ ∫ z, mollifierScale φ (s i) z * (η / 2) :=
        norm_integral_le_of_norm_le hdom (Eventually.of_forall hpt)
    _ = (∫ z, mollifierScale φ (s i) z) * (η / 2) := integral_mul_const _ _
    _ = η / 2 := by rw [integral_mollifierScale hφ hsi, one_mul]
    _ < η := half_lt_self hη

end MollifierCalculus

/-! ### Lemma 2.1 (`T5`): Pullback Norm Estimate for Mollified Maps -/

section LemmaT5

/-- **Lemma 2.1 (`T5`)**: If `f ∈ C^{0,γ}(U, ℝ^d)` with `γ > 0`, `B(x₀, 2r) ⊆ U`, and
`κ ∈ Ω^k L^∞(ℝ^d)` has `‖κ(y)‖ ≤ Mκ` everywhere, then for `0 < ε < r` and `x ∈ B(x₀, r)`:
`‖(f_ε^* κ)_x‖ ≤ Mκ ‖Dφ‖₁^k [f]^k_{γ, ε, B(x₀, 2r)} ε^{k(γ - 1)}`. -/
theorem norm_formPullback_mollify_le {m d k : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : IsStandardMollifier φ)
    {C γ : ℝ≥0} (hγ : 0 < γ) {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hf : HolderOnWith C γ f U)
    {x₀ : EuclideanSpace ℝ (Fin m)} {r ε : ℝ}
    (hU : Metric.ball x₀ (2 * r) ⊆ U) (hε : 0 < ε) (hεr : ε < r)
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ}
    {Mκ : ℝ} (hκ : ∀ y, ‖κ y‖ ≤ Mκ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Metric.ball x₀ r) :
    ‖formPullback (mollify φ ε f) κ x‖ ≤
      Mκ * (∫ z, ‖fderiv ℝ φ z‖) ^ k *
        localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f ^ k *
        ε ^ ((k : ℝ) * ((γ : ℝ) - 1)) := by
  have hMκ : 0 ≤ Mκ := (norm_nonneg (κ 0)).trans (hκ 0)
  have hdf := norm_fderiv_mollify_le hφ hγ hf hU hε hεr hx
  calc ‖formPullback (mollify φ ε f) κ x‖
      ≤ ‖κ (mollify φ ε f x)‖ * ‖fderiv ℝ (mollify φ ε f) x‖ ^ k :=
        norm_formPullback_le _ _ _
    _ ≤ Mκ * ((∫ z, ‖fderiv ℝ φ z‖) *
          localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f *
          ε ^ ((γ : ℝ) - 1)) ^ k := by
        gcongr
        exact hκ _
    _ = Mκ * (∫ z, ‖fderiv ℝ φ z‖) ^ k *
          localHolderSeminorm (γ : ℝ) ε (Metric.ball x₀ (2 * r)) f ^ k *
          ε ^ ((k : ℝ) * ((γ : ℝ) - 1)) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (ε ^ ((γ : ℝ) - 1)) k,
          ← Real.rpow_mul hε.le, mul_comm ((γ : ℝ) - 1) (k : ℝ)]
        ring

end LemmaT5

/-! ### Lemma 2.2 (`T7`): Contact Form Pullback Estimate -/

section LemmaT7

/-- Finite-sum integrability of real-valued functions. -/
private theorem integrable_finset_sum' {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hga : Integrable (g a) μ := hg a (Finset.mem_insert_self a t)
    have hgt : ∀ i ∈ t, Integrable (g i) μ := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a t, g i x) = fun x ↦ g a x + ∑ i ∈ t, g i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact hga.add (ih hgt)

/-- Finite-sum linearity of Bochner integrals of real-valued functions. -/
private theorem sum_integral_eq_integral_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∑ i ∈ s, ∫ x, g i x ∂μ = ∫ x, ∑ i ∈ s, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hga : Integrable (g a) μ := hg a (Finset.mem_insert_self a t)
    have hgt : ∀ i ∈ t, Integrable (g i) μ := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [ih hgt, ← integral_add hga (integrable_finset_sum' t hgt)]

/-- Coordinate extraction commutes with `mollify` for `f : ℝ^m → ℝ^d`. -/
private theorem mollify_coord {m d : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hφ : IsStandardMollifier φ) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin d) :
    mollify φ ε f x i = ∫ z, mollifierScale φ ε z * f (x - z) i := by
  rw [mollify_apply]
  have hint : Integrable (fun z ↦ mollifierScale φ ε z • f (x - z)) volume :=
    ((contDiff_mollifierScale hφ ε).continuous.smul
      (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierScale hφ hε).smul_right
  have := (EuclideanSpace.proj i).integral_comp_comm hint
  simpa [EuclideanSpace.proj, smul_eq_mul] using this.symm

/-- Coordinate extraction commutes with `fderiv ℝ (mollify φ ε f) x v`. -/
private theorem fderiv_mollify_coord {m d : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hφ : IsStandardMollifier φ) (hε : 0 < ε)
    (x v : EuclideanSpace ℝ (Fin m)) (i : Fin d) :
    fderiv ℝ (mollify φ ε f) x v i =
      ε ^ (-(m : ℝ) - 1) * ∫ z, fderiv ℝ φ (ε⁻¹ • z) v * f (x - z) i := by
  rw [fderiv_mollify_eq_raw hφ hε hf x v, PiLp.smul_apply, smul_eq_mul]
  congr 1
  have hint : Integrable (fun z ↦ (fderiv ℝ φ (ε⁻¹ • z) v) • f (x - z)) volume :=
    ((continuous_fderiv_mollifier_scale hφ ε v).smul
      (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_mollifier_scale hφ hε v).smul_right
  have := (EuclideanSpace.proj i).integral_comp_comm hint
  simpa [EuclideanSpace.proj, smul_eq_mul] using this.symm

/-- Contact form pullback estimate for globally continuous maps. -/
private theorem norm_contactForm_pullback_mollify_le_of_continuous {m n : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : IsStandardMollifier φ)
    {C γ : ℝ≥0} {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → CRHeisenberg n}
    (hf_cont : Continuous f) (hf : HolderOnWith C γ f U)
    {x₀ : EuclideanSpace ℝ (Fin m)} {r ε : ℝ}
    (hU : Metric.ball x₀ (2 * r) ⊆ U) (hε : 0 < ε) (hεr : ε < r)
    {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ Metric.ball x₀ r) :
    ‖formPullback (mollify φ ε (CRHeisenberg.euclidCoords n ∘ f)) (contactForm n) p‖ ≤
      (4 : ℝ) ^ (γ : ℝ) * (∫ z, ‖fderiv ℝ φ z‖) *
        localHolderSeminorm (γ : ℝ) (2 * ε) (Metric.ball x₀ (2 * r)) f ^ 2 *
        ε ^ (2 * (γ : ℝ) - 1) := by
  set fE : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    CRHeisenberg.euclidCoords n ∘ f with hfE_def
  have hfE_cont : Continuous fE := (CRHeisenberg.euclidCoords n).continuous.comp hf_cont
  have hM_nonneg : 0 ≤ localHolderSeminorm (γ : ℝ) (2 * ε) (Metric.ball x₀ (2 * r)) f :=
    localHolderSeminorm_nonneg _ _ _ _
  have hI_nonneg : 0 ≤ ∫ z, ‖fderiv ℝ φ z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun vec ↦ ?_
  set v : EuclideanSpace ℝ (Fin m) := vec 0
  have hprod_v : ∏ i : Fin 1, ‖vec i‖ = ‖v‖ := by simp [v]
  rw [hprod_v, formPullback_apply_vec, contactForm_apply, Real.norm_eq_abs]
  have hcont_dφ := continuous_fderiv_mollifier_scale hφ ε v
  have hcs_dφ := hasCompactSupport_fderiv_mollifier_scale hφ hε v
  have hcs_m := hasCompactSupport_mollifierScale hφ hε
  have hcont_m := (contDiff_mollifierScale hφ ε).continuous
  have hint_coord (i : Fin (2 * n + 1)) :
      Integrable (fun z ↦ fderiv ℝ φ (ε⁻¹ • z) v * fE (p - z) i) volume :=
    (hcont_dφ.mul ((PiLp.continuous_apply 2 _ i).comp
      (hfE_cont.comp (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport
      hcs_dφ.mul_right
  have hint_m_coord (i : Fin (2 * n + 1)) :
      Integrable (fun w ↦ mollifierScale φ ε w * fE (p - w) i) volume :=
    (hcont_m.mul ((PiLp.continuous_apply 2 _ i).comp
      (hfE_cont.comp (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport
      hcs_m.mul_right
  have hint_const (c : ℝ) :
      Integrable (fun z ↦ fderiv ℝ φ (ε⁻¹ • z) v * c) volume :=
    (hcont_dφ.mul continuous_const).integrable_of_hasCompactSupport hcs_dφ.mul_right
  have hint_m_const (c : ℝ) :
      Integrable (fun w ↦ mollifierScale φ ε w * c) volume :=
    (hcont_m.mul continuous_const).integrable_of_hasCompactSupport hcs_m.mul_right
  have hint_j_z (j : Fin n) : Integrable (fun z ↦ fderiv ℝ φ (ε⁻¹ • z) v *
      (mollify φ ε fE p (heisXIdx n j) * fE (p - z) (heisYIdx n j) -
        mollify φ ε fE p (heisYIdx n j) * fE (p - z) (heisXIdx n j))) volume := by
    have ha := (hint_coord (heisYIdx n j)).const_mul (mollify φ ε fE p (heisXIdx n j))
    have hb := (hint_coord (heisXIdx n j)).const_mul (mollify φ ε fE p (heisYIdx n j))
    exact (ha.sub hb).congr (Eventually.of_forall fun z ↦ by simp only [Pi.sub_apply]; ring)
  have hdouble :
      fderiv ℝ (mollify φ ε fE) p v (heisTIdx n) +
        2 * ∑ j : Fin n,
          (mollify φ ε fE p (heisXIdx n j) * fderiv ℝ (mollify φ ε fE) p v (heisYIdx n j) -
            mollify φ ε fE p (heisYIdx n j) * fderiv ℝ (mollify φ ε fE) p v (heisXIdx n j)) =
      ε ^ (-(m : ℝ) - 1) * ∫ z, fderiv ℝ φ (ε⁻¹ • z) v *
        (∫ w, mollifierScale φ ε w * heisPhase (f (p - z)) (f (p - w))) := by
    simp only [fderiv_mollify_coord φ ε hfE_cont hφ hε p v]
    have hpull (j : Fin n) :
        mollify φ ε fE p (heisXIdx n j) *
            (ε ^ (-(m : ℝ) - 1) * ∫ z, fderiv ℝ φ (ε⁻¹ • z) v * fE (p - z) (heisYIdx n j)) -
          mollify φ ε fE p (heisYIdx n j) *
            (ε ^ (-(m : ℝ) - 1) * ∫ z, fderiv ℝ φ (ε⁻¹ • z) v * fE (p - z) (heisXIdx n j)) =
        ε ^ (-(m : ℝ) - 1) * ∫ z, fderiv ℝ φ (ε⁻¹ • z) v *
          (mollify φ ε fE p (heisXIdx n j) * fE (p - z) (heisYIdx n j) -
            mollify φ ε fE p (heisYIdx n j) * fE (p - z) (heisXIdx n j)) := by
      rw [mul_left_comm (mollify φ ε fE p (heisXIdx n j)),
        mul_left_comm (mollify φ ε fE p (heisYIdx n j)), ← mul_sub, ← integral_const_mul,
        ← integral_const_mul, ← integral_sub
          ((hint_coord (heisYIdx n j)).const_mul _) ((hint_coord (heisXIdx n j)).const_mul _)]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
    simp_rw [hpull]
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc, ← mul_add]
    congr 1
    rw [sum_integral_eq_integral_sum _ (fun j _ ↦ hint_j_z j), ← integral_const_mul]
    have hzero_t : ∫ z, fderiv ℝ φ (ε⁻¹ • z) v * mollify φ ε fE p (heisTIdx n) = 0 := by
      rw [integral_mul_const, integral_fderiv_mollifier_scale_eq_zero hφ v, zero_mul]
    have hint_sub_z : Integrable (fun z ↦
        fderiv ℝ φ (ε⁻¹ • z) v * fE (p - z) (heisTIdx n) -
          fderiv ℝ φ (ε⁻¹ • z) v * mollify φ ε fE p (heisTIdx n)) volume :=
      (hint_coord (heisTIdx n)).sub (hint_const _)
    rw [← sub_zero (∫ z, fderiv ℝ φ (ε⁻¹ • z) v * fE (p - z) (heisTIdx n)), ← hzero_t,
      ← integral_sub (hint_coord (heisTIdx n)) (hint_const _),
      ← integral_add hint_sub_z ((integrable_finset_sum' _ (fun j _ ↦ hint_j_z j)).const_mul 2)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hfac :
        fderiv ℝ φ (ε⁻¹ • z) v * fE (p - z) (heisTIdx n) -
            fderiv ℝ φ (ε⁻¹ • z) v * mollify φ ε fE p (heisTIdx n) +
          2 * ∑ j : Fin n, fderiv ℝ φ (ε⁻¹ • z) v *
            (mollify φ ε fE p (heisXIdx n j) * fE (p - z) (heisYIdx n j) -
              mollify φ ε fE p (heisYIdx n j) * fE (p - z) (heisXIdx n j)) =
        fderiv ℝ φ (ε⁻¹ • z) v *
          (fE (p - z) (heisTIdx n) - mollify φ ε fE p (heisTIdx n) +
            2 * ∑ j : Fin n,
              (mollify φ ε fE p (heisXIdx n j) * fE (p - z) (heisYIdx n j) -
                mollify φ ε fE p (heisYIdx n j) * fE (p - z) (heisXIdx n j))) := by
      rw [← Finset.mul_sum]; ring
    rw [hfac]; congr 1
    simp_rw [heisPhase_eq_sum]
    have hfE_t : fE (p - z) (heisTIdx n) =
        ∫ w, mollifierScale φ ε w * fE (p - z) (heisTIdx n) := by
      rw [integral_mul_const, integral_mollifierScale hφ hε, one_mul]
    have hterm_j (j : Fin n) :
        mollify φ ε fE p (heisXIdx n j) * fE (p - z) (heisYIdx n j) -
          mollify φ ε fE p (heisYIdx n j) * fE (p - z) (heisXIdx n j) =
        ∫ w, mollifierScale φ ε w *
          (fE (p - w) (heisXIdx n j) * fE (p - z) (heisYIdx n j) -
            fE (p - z) (heisXIdx n j) * fE (p - w) (heisYIdx n j)) := by
      rw [mollify_coord φ ε hfE_cont hφ hε p (heisXIdx n j),
        mollify_coord φ ε hfE_cont hφ hε p (heisYIdx n j),
        ← integral_mul_const, ← integral_mul_const,
        ← integral_sub ((hint_m_coord (heisXIdx n j)).mul_const _)
          ((hint_m_coord (heisYIdx n j)).mul_const _)]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ by ring)
    have hint_j_w (j : Fin n) : Integrable (fun w ↦ mollifierScale φ ε w *
        (fE (p - w) (heisXIdx n j) * fE (p - z) (heisYIdx n j) -
          fE (p - z) (heisXIdx n j) * fE (p - w) (heisYIdx n j))) volume :=
      (((hint_m_coord (heisXIdx n j)).mul_const (fE (p - z) (heisYIdx n j))).sub
        ((hint_m_coord (heisYIdx n j)).mul_const (fE (p - z) (heisXIdx n j)))).congr
        (Eventually.of_forall fun w ↦ by simp only [Pi.sub_apply]; ring)
    have hint_sub_w : Integrable (fun w ↦
        mollifierScale φ ε w * fE (p - z) (heisTIdx n) -
          mollifierScale φ ε w * fE (p - w) (heisTIdx n)) volume :=
      (hint_m_const _).sub (hint_m_coord (heisTIdx n))
    conv_lhs => rw [hfE_t]
    rw [mollify_coord φ ε hfE_cont hφ hε p (heisTIdx n),
      ← integral_sub (hint_m_const _) (hint_m_coord (heisTIdx n))]
    simp_rw [hterm_j]
    rw [sum_integral_eq_integral_sum _ (fun j _ ↦ hint_j_w j), ← integral_const_mul,
      ← integral_add hint_sub_w ((integrable_finset_sum' _ (fun j _ ↦ hint_j_w j)).const_mul 2)]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    simp only [hfE_def, Function.comp_apply]
    rw [← Finset.mul_sum]; ring
  rw [hdouble, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _)]
  set B : ℝ := localHolderSeminorm (γ : ℝ) (2 * ε) (Metric.ball x₀ (2 * r)) f ^ 2 *
    (2 * ε) ^ (2 * (γ : ℝ)) with hB_def
  have hB_nonneg : 0 ≤ B := by positivity
  have hinner_le (z : EuclideanSpace ℝ (Fin m)) (hz : ‖z‖ < ε) :
      |∫ w, mollifierScale φ ε w * heisPhase (f (p - z)) (f (p - w))| ≤ B := by
    have hdom_w : Integrable (fun w ↦ mollifierScale φ ε w * B) volume :=
      (hcont_m.integrable_of_hasCompactSupport hcs_m).mul_const B
    have hpt_w : ∀ w, ‖mollifierScale φ ε w * heisPhase (f (p - z)) (f (p - w))‖ ≤
        mollifierScale φ ε w * B := by
      intro w
      by_cases hw : ‖w‖ < ε
      · have hpz : p - z ∈ Metric.ball x₀ (2 * r) := by
          rw [mem_ball, dist_eq_norm] at hp ⊢
          calc ‖p - z - x₀‖ = ‖(p - x₀) - z‖ := by congr 1; abel
            _ ≤ ‖p - x₀‖ + ‖z‖ := norm_sub_le _ _
            _ < r + ε := add_lt_add hp hz
            _ < 2 * r := by linarith
        have hpw : p - w ∈ Metric.ball x₀ (2 * r) := by
          rw [mem_ball, dist_eq_norm] at hp ⊢
          calc ‖p - w - x₀‖ = ‖(p - x₀) - w‖ := by congr 1; abel
            _ ≤ ‖p - x₀‖ + ‖w‖ := norm_sub_le _ _
            _ < r + ε := add_lt_add hp hw
            _ < 2 * r := by linarith
        have hzw : ‖(p - z) - (p - w)‖ ≤ 2 * ε := by
          calc ‖(p - z) - (p - w)‖ = ‖w - z‖ := by congr 1; abel
            _ ≤ ‖w‖ + ‖z‖ := norm_sub_le _ _
            _ ≤ ε + ε := add_le_add hw.le hz.le
            _ = 2 * ε := by ring
        have hdist : dist (f (p - z)) (f (p - w)) ≤
            localHolderSeminorm (γ : ℝ) (2 * ε) (Metric.ball x₀ (2 * r)) f *
              (2 * ε) ^ (γ : ℝ) := by
          calc dist (f (p - z)) (f (p - w))
              ≤ localHolderSeminorm (γ : ℝ) (2 * ε) (Metric.ball x₀ (2 * r)) f *
                  ‖(p - z) - (p - w)‖ ^ (γ : ℝ) :=
                dist_le_localHolderSeminorm (hf.mono hU) hpz hpw hzw
            _ ≤ localHolderSeminorm (γ : ℝ) (2 * ε) (Metric.ball x₀ (2 * r)) f *
                  (2 * ε) ^ (γ : ℝ) := by gcongr
        have hphase : |heisPhase (f (p - z)) (f (p - w))| ≤ B := by
          calc |heisPhase (f (p - z)) (f (p - w))|
              ≤ dist (f (p - z)) (f (p - w)) ^ 2 := abs_heisPhase_le_dist_sq _ _
            _ ≤ (localHolderSeminorm (γ : ℝ) (2 * ε) (Metric.ball x₀ (2 * r)) f *
                  (2 * ε) ^ (γ : ℝ)) ^ 2 := by gcongr
            _ = B := by
                rw [hB_def, mul_pow, ← Real.rpow_natCast ((2 * ε) ^ (γ : ℝ)) 2,
                  ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * ε)]
                push_cast; ring_nf
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifierScale_nonneg hφ hε w)]
        exact mul_le_mul_of_nonneg_left hphase (mollifierScale_nonneg hφ hε w)
      · have hm0 : mollifierScale φ ε w = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hw ?_
          simpa only [mem_ball_zero_iff] using tsupport_mollifierScale_subset hφ hε hmem
        rw [hm0]; simp
    calc |∫ w, mollifierScale φ ε w * heisPhase (f (p - z)) (f (p - w))|
        = ‖∫ w, mollifierScale φ ε w * heisPhase (f (p - z)) (f (p - w))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ w, mollifierScale φ ε w * B :=
          norm_integral_le_of_norm_le hdom_w (Eventually.of_forall hpt_w)
      _ = (∫ w, mollifierScale φ ε w) * B := integral_mul_const _ _
      _ = B := by rw [integral_mollifierScale hφ hε, one_mul]
  have hdom_z : Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
      (‖fderiv ℝ φ (ε⁻¹ • z)‖ * ‖v‖) * B) volume :=
    (((continuous_norm_fderiv_mollifier_scale hφ ε).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_fderiv_mollifier_scale hφ hε)).mul_const ‖v‖).mul_const B
  have hpt_z : ∀ z : EuclideanSpace ℝ (Fin m),
      ‖fderiv ℝ φ (ε⁻¹ • z) v *
        (∫ w, mollifierScale φ ε w * heisPhase (f (p - z)) (f (p - w)))‖ ≤
      (‖fderiv ℝ φ (ε⁻¹ • z)‖ * ‖v‖) * B := by
    intro z
    by_cases hz : ‖z‖ < ε
    · rw [Real.norm_eq_abs, abs_mul]
      have hop : |fderiv ℝ φ (ε⁻¹ • z) v| ≤ ‖fderiv ℝ φ (ε⁻¹ • z)‖ * ‖v‖ :=
        (fderiv ℝ φ (ε⁻¹ • z)).le_opNorm v
      exact mul_le_mul hop (hinner_le z hz) (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · have hzero := fderiv_mollifier_scale_eq_zero_of_not_lt hφ hε hz
      simp [hzero]
  have hscale := integral_norm_fderiv_mollifier_scale (φ := φ) hε
  calc ε ^ (-(m : ℝ) - 1) *
        |∫ z, fderiv ℝ φ (ε⁻¹ • z) v *
          (∫ w, mollifierScale φ ε w * heisPhase (f (p - z)) (f (p - w)))|
      = ε ^ (-(m : ℝ) - 1) *
        ‖∫ z, fderiv ℝ φ (ε⁻¹ • z) v *
          (∫ w, mollifierScale φ ε w * heisPhase (f (p - z)) (f (p - w)))‖ := by
        rw [Real.norm_eq_abs]
    _ ≤ ε ^ (-(m : ℝ) - 1) * ∫ z, (‖fderiv ℝ φ (ε⁻¹ • z)‖ * ‖v‖) * B := by
        gcongr
        exact norm_integral_le_of_norm_le hdom_z (Eventually.of_forall hpt_z)
    _ = ε ^ (-(m : ℝ) - 1) * ((∫ z, ‖fderiv ℝ φ (ε⁻¹ • z)‖) * ‖v‖ * B) := by
        rw [integral_mul_const, integral_mul_const]
    _ = (4 : ℝ) ^ (γ : ℝ) * (∫ z, ‖fderiv ℝ φ z‖) *
          localHolderSeminorm (γ : ℝ) (2 * ε) (Metric.ball x₀ (2 * r)) f ^ 2 *
          ε ^ (2 * (γ : ℝ) - 1) * ‖v‖ := by
        rw [hscale, hB_def, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hε.le]
        have h4 : (2 : ℝ) ^ (2 * (γ : ℝ)) = (4 : ℝ) ^ (γ : ℝ) := by
          rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        have hpow : ε ^ (-(m : ℝ) - 1) * ε ^ (m : ℝ) * ε ^ (2 * (γ : ℝ)) =
            ε ^ (2 * (γ : ℝ) - 1) := by
          rw [← Real.rpow_add hε, ← Real.rpow_add hε]
          congr 1; ring
        rw [h4]
        calc ε ^ (-(m : ℝ) - 1) * (ε ^ (m : ℝ) * (∫ z, ‖fderiv ℝ φ z‖) * ‖v‖ *
              (localHolderSeminorm (γ : ℝ) (2 * ε) (Metric.ball x₀ (2 * r)) f ^ 2 *
                ((4 : ℝ) ^ (γ : ℝ) * ε ^ (2 * (γ : ℝ)))))
            = (ε ^ (-(m : ℝ) - 1) * ε ^ (m : ℝ) * ε ^ (2 * (γ : ℝ))) *
                ((4 : ℝ) ^ (γ : ℝ) * (∫ z, ‖fderiv ℝ φ z‖) *
                  localHolderSeminorm (γ : ℝ) (2 * ε) (Metric.ball x₀ (2 * r)) f ^ 2 * ‖v‖) := by
              ring
          _ = _ := by rw [hpow]; ring

/-- **Lemma 2.2 (`T7`)**: If `f ∈ C^{0,γ}(U, ℍ^n)` with `γ > 0` and `B(x₀, 2r) ⊆ U`, then for
`0 < ε < r` and `p ∈ B(x₀, r)`:
`‖(f_ε^* α)_p‖ ≤ 4^γ ‖Dφ‖₁ [f]^2_{γ, 2ε, B(x₀, 2r)} ε^{2γ - 1}`. -/
theorem norm_contactForm_pullback_mollify_le {m n : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : IsStandardMollifier φ)
    {C γ : ℝ≥0} (hγ : 0 < γ) {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → CRHeisenberg n}
    (hf : HolderOnWith C γ f U)
    {x₀ : EuclideanSpace ℝ (Fin m)} {r ε : ℝ}
    (hU : Metric.ball x₀ (2 * r) ⊆ U) (hε : 0 < ε) (hεr : ε < r)
    {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ Metric.ball x₀ r) :
    ‖formPullback (mollify φ ε (CRHeisenberg.euclidCoords n ∘ f)) (contactForm n) p‖ ≤
      (4 : ℝ) ^ (γ : ℝ) * (∫ z, ‖fderiv ℝ φ z‖) *
        localHolderSeminorm (γ : ℝ) (2 * ε) (Metric.ball x₀ (2 * r)) f ^ 2 *
        ε ^ (2 * (γ : ℝ) - 1) := by
  have hp_lt : ‖p - x₀‖ < r := by simpa only [mem_ball, dist_eq_norm] using hp
  let ρ : ℝ := (‖p - x₀‖ + ε + 2 * r) / 2
  have hρ_gt : ‖p - x₀‖ + ε < ρ := by dsimp only [ρ]; linarith
  have hρ_lt : ρ < 2 * r := by dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := by linarith [norm_nonneg (p - x₀)]
  have hsub : Metric.closedBall x₀ ρ ⊆ U := (closedBall_subset_ball hρ_lt).trans hU
  let g := f ∘ ballRetract x₀ ρ
  have hg_hold : HolderWith C γ g := holderWith_comp_ballRetract hf hρ_pos hsub
  have hev : mollify φ ε (CRHeisenberg.euclidCoords n ∘ f) =ᶠ[𝓝 p]
      mollify φ ε (CRHeisenberg.euclidCoords n ∘ g) :=
    mollify_eventuallyEq_comp_ballRetract hφ (f := CRHeisenberg.euclidCoords n ∘ f) hε hρ_gt
  have hpb_eq : formPullback (mollify φ ε (CRHeisenberg.euclidCoords n ∘ f)) (contactForm n) p =
      formPullback (mollify φ ε (CRHeisenberg.euclidCoords n ∘ g)) (contactForm n) p := by
    simp only [formPullback_apply, hev.eq_of_nhds, hev.fderiv_eq]
  have hI_nonneg : 0 ≤ ∫ z, ‖fderiv ℝ φ z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hMg_nonneg : 0 ≤ localHolderSeminorm (γ : ℝ) (2 * ε) (Metric.ball x₀ (2 * r)) g :=
    localHolderSeminorm_nonneg _ _ _ _
  calc ‖formPullback (mollify φ ε (CRHeisenberg.euclidCoords n ∘ f)) (contactForm n) p‖
      = ‖formPullback (mollify φ ε (CRHeisenberg.euclidCoords n ∘ g)) (contactForm n) p‖ := by
        rw [hpb_eq]
    _ ≤ (4 : ℝ) ^ (γ : ℝ) * (∫ z, ‖fderiv ℝ φ z‖) *
          localHolderSeminorm (γ : ℝ) (2 * ε) (Metric.ball x₀ (2 * r)) g ^ 2 *
          ε ^ (2 * (γ : ℝ) - 1) :=
        norm_contactForm_pullback_mollify_le_of_continuous hφ (hg_hold.continuous hγ)
          (hg_hold.holderOnWith U) hU hε hεr hp
    _ ≤ (4 : ℝ) ^ (γ : ℝ) * (∫ z, ‖fderiv ℝ φ z‖) *
          localHolderSeminorm (γ : ℝ) (2 * ε) (Metric.ball x₀ (2 * r)) f ^ 2 *
          ε ^ (2 * (γ : ℝ) - 1) := by
        gcongr
        exact localHolderSeminorm_comp_ballRetract_le hf hU hρ_pos hρ_lt

end LemmaT7

end Papers.arxiv_2303_12960
