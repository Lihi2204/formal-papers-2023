module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "HWI
   inequalities in discrete spaces via couplings", arXiv:2312.01368,
   https://arxiv.org/abs/2312.01368, DOI: https://doi.org/10.1214/24-ecp595. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Standard Gaussian Measure, Weak Gradients, and Relative Fisher Information

This module provides the standard Gaussian measure infrastructure and the weak-gradient formulation
of relative Fisher information `gaussianRelFisherInfo` (together with Stampacchia's theorem) for
Section 2 of Courtade–Fathi (`arXiv:2312.01368`).

## Main declarations

* `Papers.arxiv_2312_01368.stdGaussianMeasure`, `Papers.arxiv_2312_01368.stdGaussianDensity`,
  `Papers.arxiv_2312_01368.stdGaussianMeasure_eq_withDensity`: standard Gaussian `γ` and density.
* `Papers.arxiv_2312_01368.HasWeakGradient`, `Papers.arxiv_2312_01368.HasWeakGradient.ae_eq`,
  `Papers.arxiv_2312_01368.HasWeakGradient.ae_eq_zero_of_eq_zero`: weak gradient and Stampacchia's
  theorem on `{x | ρ x = 0}`.
* `Papers.arxiv_2312_01368.gaussianRelFisherInfo`,
  `Papers.arxiv_2312_01368.gaussianRelFisherInfo_withDensity_of_hasWeakGradient`,
  `Papers.arxiv_2312_01368.gaussianRelFisherInfo_withDensity`:
  relative Fisher information `I(ν | γ)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace NNReal Pointwise
  RealInnerProductSpace Topology

namespace Papers.arxiv_2312_01368

/-! ### Part 1: Standard Gaussian Measure and Density on `EuclideanSpace ℝ (Fin d)` -/

/-- The standard `d`-dimensional Gaussian measure `γ` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def stdGaussianMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)).map
    (WithLp.equiv 2 (Fin d → ℝ)).symm

/-- Definitional unfolding of `stdGaussianMeasure`. -/
theorem stdGaussianMeasure_def (d : ℕ) :
    stdGaussianMeasure d =
      (Measure.pi (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)).map
        (WithLp.equiv 2 (Fin d → ℝ)).symm := rfl

/-- `stdGaussianMeasure d` coincides with Mathlib's `ProbabilityTheory.stdGaussian`. -/
theorem stdGaussianMeasure_eq_stdGaussian (d : ℕ) :
    stdGaussianMeasure d = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [stdGaussianMeasure_def, WithLp.equiv_symm_apply]
  exact ProbabilityTheory.map_pi_eq_stdGaussian

/-- `stdGaussianMeasure d` is a probability measure for every `d : ℕ`. -/
instance instIsProbabilityMeasureStdGaussianMeasure (d : ℕ) :
    IsProbabilityMeasure (stdGaussianMeasure d) := by
  rw [stdGaussianMeasure_eq_stdGaussian]; infer_instance

/-- The standard Gaussian Lebesgue density `(2π)^(-d/2) exp(-‖x‖² / 2)` on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def stdGaussianDensity (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

/-- Definitional unfolding of `stdGaussianDensity`. -/
theorem stdGaussianDensity_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdGaussianDensity d x = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := rfl

/-- Pointwise evaluation of `stdGaussianDensity`. -/
@[simp, grind =]
theorem stdGaussianDensity_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdGaussianDensity d x = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := rfl

/-- `stdGaussianDensity d` equals `InformationTheory.isotropicGaussianPDF 1` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem stdGaussianDensity_eq_isotropicGaussianPDF (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdGaussianDensity d x = InformationTheory.isotropicGaussianPDF 1 x := by
  rw [stdGaussianDensity_apply, InformationTheory.isotropicGaussianPDF_apply zero_lt_one x,
    finrank_euclideanSpace_fin]
  congr 2 <;> ring

/-- Strict positivity of `stdGaussianDensity d x` for all `x`. -/
theorem stdGaussianDensity_pos (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < stdGaussianDensity d x := by
  rw [stdGaussianDensity_eq_isotropicGaussianPDF]
  exact InformationTheory.isotropicGaussianPDF_pos zero_lt_one x

/-- Nonnegativity of `stdGaussianDensity d x` for all `x`. -/
theorem stdGaussianDensity_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ stdGaussianDensity d x := (stdGaussianDensity_pos d x).le

/-- Measurability of `stdGaussianDensity d`. -/
@[fun_prop]
theorem measurable_stdGaussianDensity (d : ℕ) : Measurable (stdGaussianDensity d) := by
  unfold stdGaussianDensity; fun_prop

/-- Lebesgue integrability of `stdGaussianDensity d`. -/
theorem integrable_stdGaussianDensity (d : ℕ) : Integrable (stdGaussianDensity d) volume :=
  (funext (stdGaussianDensity_eq_isotropicGaussianPDF d) :
      stdGaussianDensity d = InformationTheory.isotropicGaussianPDF 1) ▸
    InformationTheory.integrable_isotropicGaussianPDF 1

/-- `stdGaussianDensity d` integrates to `1` with respect to Lebesgue measure. -/
theorem integral_stdGaussianDensity (d : ℕ) : ∫ x, stdGaussianDensity d x = 1 :=
  (funext (stdGaussianDensity_eq_isotropicGaussianPDF d) :
      stdGaussianDensity d = InformationTheory.isotropicGaussianPDF 1) ▸
    InformationTheory.integral_isotropicGaussianPDF zero_lt_one

/-- `stdGaussianMeasure d` has Lebesgue density `stdGaussianDensity d`. -/
theorem stdGaussianMeasure_eq_withDensity (d : ℕ) :
    stdGaussianMeasure d = volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianDensity d x) := by
  rw [stdGaussianMeasure_eq_stdGaussian, TauCeti.Probability.stdGaussian_eq_withDensity,
    Fintype.card_fin]
  rfl

/-- Relative entropy of a probability measure with integrable density `ρ` with respect to
`stdGaussianMeasure d` equals `ENNReal.ofReal (∫ x, ρ x * Real.log (ρ x) ∂(stdGaussianMeasure d))`.
-/
theorem klDiv_stdGaussianMeasure_withDensity {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ (stdGaussianMeasure d))
    (hρ_one : ∫ x, ρ x ∂(stdGaussianMeasure d) = 1)
    (hρ_log : Integrable (fun x ↦ ρ x * Real.log (ρ x)) (stdGaussianMeasure d)) :
    InformationTheory.klDiv
        ((stdGaussianMeasure d).withDensity fun x ↦ ENNReal.ofReal (ρ x))
        (stdGaussianMeasure d) =
      ENNReal.ofReal (∫ x, ρ x * Real.log (ρ x) ∂(stdGaussianMeasure d)) := by
  set γ := stdGaussianMeasure d
  set ρ' : EuclideanSpace ℝ (Fin d) → ℝ := hρ_int.1.mk ρ
  have hρ_ae : ρ =ᵐ[γ] ρ' := hρ_int.1.ae_eq_mk
  have hρ'_nn : ∀ᵐ x ∂γ, 0 ≤ ρ' x := hρ_ae.mono fun x hx ↦ hx ▸ hρ_nn x
  have hdens_eq : (γ.withDensity fun x ↦ ENNReal.ofReal (ρ x)) =
      γ.withDensity fun x ↦ ENNReal.ofReal (ρ' x) :=
    withDensity_congr_ae (hρ_ae.mono fun x hx ↦ congrArg ENNReal.ofReal hx)
  rw [hdens_eq]
  set ν := γ.withDensity fun x ↦ ENNReal.ofReal (ρ' x)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hρ_int.congr hρ_ae) hρ'_nn,
      ← integral_congr_ae hρ_ae, hρ_one, ENNReal.ofReal_one]⟩
  have hγ_sigma : SigmaFinite γ := by dsimp [γ]; infer_instance
  have hac : ν ≪ γ := withDensity_absolutelyContinuous _ _
  have hrn_toReal : (fun x ↦ (ν.rnDeriv γ x).toReal) =ᵐ[γ] ρ := by
    filter_upwards [Measure.rnDeriv_withDensity γ hρ_int.1.measurable_mk.ennreal_ofReal,
      hρ_ae, hρ'_nn] with x hx hxeq hxnn
    rw [hx, ENNReal.toReal_ofReal hxnn, hxeq]
  have hllr_γ : (fun x ↦ (ν.rnDeriv γ x).toReal * llr ν γ x) =ᵐ[γ]
      fun x ↦ ρ x * Real.log (ρ x) := hrn_toReal.mono fun x hx ↦ by simp only [llr, hx]
  have hint_llr : Integrable (llr ν γ) ν := by
    rw [← integrable_rnDeriv_mul_log_iff hac]
    exact hρ_log.congr hllr_γ.symm
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint_llr]
  have hint_eq : ∫ x, llr ν γ x ∂ν = ∫ x, ρ x * Real.log (ρ x) ∂γ := by
    rw [← MeasureTheory.integral_rnDeriv_smul hac]
    exact integral_congr_ae (hllr_γ.mono fun x hx ↦ by simpa [smul_eq_mul] using hx)
  simp [hint_eq]

/-! ### Part 2: Weak Gradient, Stampacchia's Lemma, and Relative Fisher Information -/

/-- `g` is a weak gradient of `ρ` with respect to Lebesgue measure on `EuclideanSpace ℝ (Fin d)`.
-/
@[expose] def HasWeakGradient {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  LocallyIntegrable ρ volume ∧
    LocallyIntegrable g volume ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, ρ x • ∇ φ x = -∫ x, φ x • g x

/-- Definitional unfolding of `HasWeakGradient`. -/
theorem hasWeakGradient_def {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasWeakGradient ρ g =
      (LocallyIntegrable ρ volume ∧
        LocallyIntegrable g volume ∧
        ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          ∫ x, ρ x • ∇ φ x = -∫ x, φ x • g x) := rfl

private lemma stdGaussianMeasure_absolutelyContinuous_volume (d : ℕ) :
    stdGaussianMeasure d ≪ volume := by
  rw [stdGaussianMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

private lemma volume_absolutelyContinuous_stdGaussianMeasure (d : ℕ) :
    volume ≪ stdGaussianMeasure d := by
  rw [stdGaussianMeasure_eq_withDensity]
  refine Measure.AbsolutelyContinuous.mk fun s hs hγs ↦ ?_
  rw [withDensity_apply _ hs] at hγs
  have hae : ∀ᵐ x ∂volume.restrict s, ENNReal.ofReal (stdGaussianDensity d x) = 0 :=
    (lintegral_eq_zero_iff (measurable_stdGaussianDensity d).ennreal_ofReal).1 hγs
  have hnull : ∀ᵐ x ∂volume.restrict s, False := hae.mono fun x hx ↦
    (ENNReal.ofReal_pos.2 (stdGaussianDensity_pos d x)).ne' hx
  simpa [Measure.restrict_apply_univ] using ae_iff.1 hnull

private lemma integrable_smul_of_locallyIntegrable_hasCompactSupport {d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : LocallyIntegrable u volume)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) (hcpt : HasCompactSupport φ) :
    Integrable (fun x ↦ φ x • u x) volume := by
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hφ.continuousOn
  have hdom : Integrable (fun x ↦ max C 0 * ‖(tsupport φ).indicator u x‖) volume :=
    ((integrable_indicator_iff measurableSet_closure).mpr
      (hu.integrableOn_isCompact hcpt)).norm.const_mul (max C 0)
  refine hdom.mono' (hφ.aestronglyMeasurable.smul hu.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ tsupport φ
  · rw [norm_smul, Real.norm_eq_abs, indicator_of_mem hx]
    exact mul_le_mul ((hC x hx).trans (le_max_left _ _)) le_rfl (norm_nonneg _) (le_max_right _ _)
  · have h0 : φ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    simp only [h0, zero_smul, norm_zero, indicator_of_notMem hx, mul_zero]
    exact le_rfl

private lemma integrable_smul_gradient_of_locallyIntegrable {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : LocallyIntegrable ρ volume)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) (hcpt : HasCompactSupport φ) :
    Integrable (fun x ↦ ρ x • ∇ φ x) volume := by
  have hgrad_cont : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hgrad_cont.continuousOn
  have hρ_on : IntegrableOn ρ (tsupport φ) volume := hρ.integrableOn_isCompact hcpt
  have hind : Integrable (fun x ↦ max C 0 * ‖(tsupport φ).indicator ρ x‖) volume :=
    ((integrable_indicator_iff measurableSet_closure).mpr hρ_on).norm.const_mul (max C 0)
  refine hind.mono' (hρ.aestronglyMeasurable.smul hgrad_cont.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ tsupport φ
  · rw [norm_smul, indicator_of_mem hx, Real.norm_eq_abs]
    calc |ρ x| * ‖∇ φ x‖ ≤ |ρ x| * max C 0 :=
          mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left _ _)) (abs_nonneg _)
      _ = max C 0 * |ρ x| := mul_comm _ _
  · have hgrad0 : ∇ φ x = 0 := by
      simp [gradient, (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]
    simp [hgrad0, indicator_of_notMem hx]

private lemma locallyIntegrable_innerSL_comp {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : LocallyIntegrable g volume) :
    LocallyIntegrable (fun x ↦ innerSL ℝ (g x)) volume := fun x₀ ↦
  ⟨Metric.closedBall x₀ 1, Metric.closedBall_mem_nhds x₀ zero_lt_one,
    (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp
      (hg.integrableOn_isCompact (isCompact_closedBall x₀ 1))⟩

private lemma hasWeakFDerivOn_of_hasWeakGradient {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : HasWeakGradient ρ g)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    TauCeti.HasWeakFDerivOn volume Ω ρ (fun x ↦ innerSL ℝ (g x)) := by
  refine TauCeti.hasWeakFDerivOn_of_forall_integral_fderiv_smul hg.1
    (locallyIntegrable_innerSL_comp hg.2.1) ?_ Ω
  intro φ hφ hcpt v
  have hint1 := integrable_smul_gradient_of_locallyIntegrable hg.1 hφ hcpt
  have hint2 := integrable_smul_of_locallyIntegrable_hasCompactSupport hg.2.1 hφ.continuous hcpt
  have hibp : ⟪v, ∫ x, ρ x • ∇ φ x⟫_ℝ = ⟪v, -∫ x, φ x • g x⟫_ℝ :=
    congrArg (fun u ↦ ⟪v, u⟫_ℝ) (hg.2.2 φ hφ hcpt)
  have h1 : ⟪v, ∫ x, ρ x • ∇ φ x⟫_ℝ = ∫ x, fderiv ℝ φ x v • ρ x := by
    rw [← innerSL_apply_apply (𝕜 := ℝ) v (∫ x, ρ x • ∇ φ x),
      ← (innerSL ℝ v).integral_comp_comm hint1]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change ⟪v, ρ x • ∇ φ x⟫_ℝ = fderiv ℝ φ x v * ρ x
    rw [inner_smul_right, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, mul_comm]
  have h2 : ⟪v, -∫ x, φ x • g x⟫_ℝ = -∫ x, φ x • innerSL ℝ (g x) v := by
    rw [inner_neg_right, ← innerSL_apply_apply (𝕜 := ℝ) v (∫ x, φ x • g x),
      ← (innerSL ℝ v).integral_comp_comm hint2]
    refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    change ⟪v, φ x • g x⟫_ℝ = φ x * ⟪g x, v⟫_ℝ
    rw [inner_smul_right, real_inner_comm]
  linarith [hibp, h1, h2]

/-- A weak gradient is unique `volume`-almost everywhere. -/
theorem HasWeakGradient.ae_eq {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h₁ : HasWeakGradient ρ g₁) (h₂ : HasWeakGradient ρ g₂) : g₁ =ᵐ[volume] g₂ := by
  have hae := (hasWeakFDerivOn_of_hasWeakGradient h₁ ⊤).ae_eq
    (hasWeakFDerivOn_of_hasWeakGradient h₂ ⊤)
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hae
  refine hae.mono fun x hx ↦ ext_inner_right ℝ fun v ↦ ?_
  simpa using congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ f v) hx

/-- Congruence of `HasWeakGradient` under `volume`-almost-everywhere equality. -/
theorem HasWeakGradient.congr_ae {d : ℕ} {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h₁ : HasWeakGradient ρ₁ g₁) (hρ : ρ₁ =ᵐ[volume] ρ₂) (hg : g₁ =ᵐ[volume] g₂) :
    HasWeakGradient ρ₂ g₂ := by
  refine ⟨h₁.1.congr hρ, h₁.2.1.congr hg, fun φ hφ hcpt ↦ ?_⟩
  have hl : ∫ x, ρ₂ x • ∇ φ x = ∫ x, ρ₁ x • ∇ φ x :=
    integral_congr_ae (hρ.mono fun x hx ↦ by dsimp only; rw [hx])
  have hr : ∫ x, φ x • g₂ x = ∫ x, φ x • g₁ x :=
    integral_congr_ae (hg.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hl, hr]
  exact h₁.2.2 φ hφ hcpt

/-- A nonnegative everywhere differentiable function with finite Fisher integral against
`stdGaussianMeasure d` has `∇ ρ` as its weak gradient. -/
theorem HasWeakGradient.of_differentiable {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_diff : Differentiable ℝ ρ)
    (hρ_int : Integrable (fun x ↦ ‖fderiv ℝ ρ x‖ ^ 2 / ρ x) (stdGaussianMeasure d)) :
    HasWeakGradient ρ (∇ ρ) := by
  have hρ_cont : Continuous ρ := hρ_diff.continuous
  have hgrad_meas : Measurable (∇ ρ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ ρ)
  have hgrad_bound : ∀ x, ‖∇ ρ x‖ ≤ (1 / 2 : ℝ) * (ρ x + ‖fderiv ℝ ρ x‖ ^ 2 / ρ x) := by
    intro x
    have hnorm_eq : ‖∇ ρ x‖ = ‖fderiv ℝ ρ x‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    rcases eq_or_lt_of_le (hρ_nn x) with hx0 | hxpos
    · have hmin : IsLocalMin ρ x := Filter.Eventually.of_forall fun y ↦ hx0 ▸ hρ_nn y
      have hfd0 : fderiv ℝ ρ x = 0 := hmin.fderiv_eq_zero
      rw [hnorm_eq, hfd0]
      simp [hρ_nn x]
    · rw [hnorm_eq]
      have hsq : 0 ≤ (ρ x - ‖fderiv ℝ ρ x‖) ^ 2 := sq_nonneg _
      have hmul : 2 * ρ x * ‖fderiv ℝ ρ x‖ ≤ ρ x ^ 2 + ‖fderiv ℝ ρ x‖ ^ 2 := by nlinarith
      have hdiv : ‖fderiv ℝ ρ x‖ ≤ (ρ x ^ 2 + ‖fderiv ℝ ρ x‖ ^ 2) / (2 * ρ x) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc ‖fderiv ℝ ρ x‖ ≤ (ρ x ^ 2 + ‖fderiv ℝ ρ x‖ ^ 2) / (2 * ρ x) := hdiv
        _ = (1 / 2 : ℝ) * (ρ x + ‖fderiv ℝ ρ x‖ ^ 2 / ρ x) := by
          field_simp [hxpos.ne']
  have hfish_vol : Integrable (fun x ↦ stdGaussianDensity d x * (‖fderiv ℝ ρ x‖ ^ 2 / ρ x))
      volume := by
    rw [stdGaussianMeasure_eq_withDensity] at hρ_int
    have h1 := (integrable_withDensity_iff_integrable_smul'
      (measurable_stdGaussianDensity d).ennreal_ofReal
      (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)).mp hρ_int
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg d x), smul_eq_mul]
  have hgrad_loc : LocallyIntegrable (∇ ρ) volume := by
    intro x₀
    refine ⟨Metric.closedBall x₀ 1, Metric.closedBall_mem_nhds x₀ zero_lt_one, ?_⟩
    have hK_cpt : IsCompact (Metric.closedBall x₀ (1 : ℝ)) := isCompact_closedBall x₀ 1
    have hK_ne : (Metric.closedBall x₀ (1 : ℝ)).Nonempty :=
      ⟨x₀, Metric.mem_closedBall_self zero_le_one⟩
    have hstd_cont : Continuous (stdGaussianDensity d) := by
      unfold stdGaussianDensity; fun_prop
    obtain ⟨xmin, hxmin, hmin⟩ := hK_cpt.exists_isMinOn hK_ne hstd_cont.continuousOn
    set c : ℝ := stdGaussianDensity d xmin
    have hc_pos : 0 < c := stdGaussianDensity_pos d xmin
    have hfish_on : IntegrableOn (fun x ↦ ‖fderiv ℝ ρ x‖ ^ 2 / ρ x)
        (Metric.closedBall x₀ 1) volume := by
      refine (hfish_vol.integrableOn.const_mul c⁻¹).mono'
        (by
          have hf_meas : Measurable (fun x ↦ ‖fderiv ℝ ρ x‖ ^ 2 / ρ x) :=
            ((measurable_fderiv ℝ ρ).norm.pow_const 2).div hρ_cont.measurable
          exact hf_meas.aestronglyMeasurable.restrict)
        (ae_restrict_of_forall_mem measurableSet_closedBall fun x hx ↦ ?_)
      have hmin_x : c ≤ stdGaussianDensity d x := hmin hx
      have hpos_val : 0 ≤ ‖fderiv ℝ ρ x‖ ^ 2 / ρ x := div_nonneg (sq_nonneg _) (hρ_nn x)
      rw [Real.norm_eq_abs, abs_of_nonneg hpos_val]
      have hmul : c * (‖fderiv ℝ ρ x‖ ^ 2 / ρ x) ≤
          stdGaussianDensity d x * (‖fderiv ℝ ρ x‖ ^ 2 / ρ x) :=
        mul_le_mul_of_nonneg_right hmin_x hpos_val
      have heq : c⁻¹ * (c * (‖fderiv ℝ ρ x‖ ^ 2 / ρ x)) = ‖fderiv ℝ ρ x‖ ^ 2 / ρ x := by
        field_simp [hc_pos.ne']
      calc ‖fderiv ℝ ρ x‖ ^ 2 / ρ x = c⁻¹ * (c * (‖fderiv ℝ ρ x‖ ^ 2 / ρ x)) := heq.symm
        _ ≤ c⁻¹ * (stdGaussianDensity d x * (‖fderiv ℝ ρ x‖ ^ 2 / ρ x)) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc_pos.le)
    have hρ_on : IntegrableOn ρ (Metric.closedBall x₀ 1) volume :=
      hρ_cont.locallyIntegrable.integrableOn_isCompact hK_cpt
    refine ((hρ_on.add hfish_on).const_mul (1 / 2 : ℝ)).mono'
      hgrad_meas.aestronglyMeasurable.restrict (ae_of_all _ fun x ↦ ?_)
    have hb := hgrad_bound x
    have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * (ρ x + ‖fderiv ℝ ρ x‖ ^ 2 / ρ x) :=
      mul_nonneg (by positivity) (add_nonneg (hρ_nn x) (div_nonneg (sq_nonneg _) (hρ_nn x)))
    simpa [Real.norm_eq_abs, abs_of_nonneg hrhs_nn] using hb
  refine ⟨hρ_cont.locallyIntegrable, hgrad_loc, fun φ hφ hcpt ↦ ?_⟩
  have hint_l : Integrable (fun x ↦ ρ x • ∇ φ x) volume :=
    integrable_smul_gradient_of_locallyIntegrable hρ_cont.locallyIntegrable hφ hcpt
  have hint_r : Integrable (fun x ↦ φ x • ∇ ρ x) volume :=
    integrable_smul_of_locallyIntegrable_hasCompactSupport hgrad_loc hφ.continuous hcpt
  ext i
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  have hl : (∫ x, ρ x • ∇ φ x) i = ∫ x, ρ x * fderiv ℝ φ x e := by
    have h2' : (∫ x, ρ x • ∇ φ x) i = innerSL ℝ e (∫ x, ρ x • ∇ φ x) := by
      dsimp only [e]
      rw [innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [h2', ← (innerSL ℝ e).integral_comp_comm hint_l]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change ⟪e, ρ x • ∇ φ x⟫_ℝ = ρ x * fderiv ℝ φ x e
    rw [inner_smul_right, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  have hr : (-∫ x, φ x • ∇ ρ x) i = -∫ x, fderiv ℝ ρ x e * φ x := by
    have h2' : (-∫ x, φ x • ∇ ρ x) i = -(innerSL ℝ e (∫ x, φ x • ∇ ρ x)) := by
      change -((∫ x, φ x • ∇ ρ x) i) = _
      dsimp only [e]
      rw [innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [h2', ← (innerSL ℝ e).integral_comp_comm hint_r]
    refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    change ⟪e, φ x • ∇ ρ x⟫_ℝ = fderiv ℝ ρ x e * φ x
    rw [inner_smul_right, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, mul_comm]
  rw [hl, hr]
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ ↦ hρ_diff x) (fun x _ ↦ hφ.differentiable one_ne_zero x)
  · have h := (innerSL ℝ e).integrable_comp hint_r
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    change ⟪e, φ x • ∇ ρ x⟫_ℝ = fderiv ℝ ρ x e * φ x
    rw [inner_smul_right, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, mul_comm]
  · have h := (innerSL ℝ e).integrable_comp hint_l
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    change ⟪e, ρ x • ∇ φ x⟫_ℝ = ρ x * fderiv ℝ φ x e
    rw [inner_smul_right, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  · refine (integrable_smul_of_locallyIntegrable_hasCompactSupport
      hρ_cont.locallyIntegrable hφ.continuous hcpt).congr (ae_of_all _ fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]

private lemma tendstoInMeasure_of_tendsto_lintegral_enorm {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {f : ℕ → α → E} {g : α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (htend : Tendsto (fun n ↦ ∫⁻ x, ‖f n x - g x‖ₑ ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop g := by
  intro ε hε
  by_cases htop : ε = ⊤
  · subst htop; simp
  · have hmul : Tendsto (fun n ↦ ε⁻¹ * ∫⁻ x, ‖f n x - g x‖ₑ ∂μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := ε⁻¹) htend
        (Or.inr (ENNReal.inv_ne_top.mpr hε.ne'))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ bot_le)
      fun n ↦ ?_
    have hle : ε * μ {x | ε ≤ edist (f n x) (g x)} ≤ ∫⁻ x, ‖f n x - g x‖ₑ ∂μ := by
      calc ε * μ {x | ε ≤ edist (f n x) (g x)}
          = ε * μ {x | ε ≤ ‖f n x - g x‖ₑ} := by simp_rw [eDist_eq_eNorm_sub]
        _ ≤ ∫⁻ x, ‖f n x - g x‖ₑ ∂μ := mul_meas_ge_le_lintegral₀ ((hf n).sub hg).eNorm ε
    have hε0 : ε ≠ 0 := hε.ne'
    calc μ {x | ε ≤ edist (f n x) (g x)}
        = ε⁻¹ * (ε * μ {x | ε ≤ edist (f n x) (g x)}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hε0 htop, one_mul]
      _ ≤ ε⁻¹ * ∫⁻ x, ‖f n x - g x‖ₑ ∂μ := by gcongr

private lemma stampacchia_ibp_eps_on_ball {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : HasWeakGradient ρ g)
    (R : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψ_sub : tsupport ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1))
    (v : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, fderiv ℝ ψ x v * (Real.sqrt (ρ x ^ 2 + ε ^ 2) - ε) +
      ψ x * (ρ x / Real.sqrt (ρ x ^ 2 + ε ^ 2)) * ⟪g x, v⟫_ℝ = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let Ω : TopologicalSpace.Opens E := ⟨Metric.ball 0 (R + 2), Metric.isOpen_ball⟩
  let V : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (R + 1)
  have hV_cpt : IsCompact (closure V) := isCompact_closedBall 0 (R + 1) |>.of_isClosed_subset
    isClosed_closure (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have hV_sub : closure V ⊆ Ω := fun x hx ↦ by
    have h1 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2)
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hW := hasWeakFDerivOn_of_hasWeakGradient hg Ω
  let ρext := (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ρ
  let Gext := (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator (fun x ↦ innerSL ℝ (g x))
  have hρ_on : IntegrableOn ρ Ω volume :=
    (hg.1.integrableOn_isCompact (isCompact_closedBall 0 (R + 2))).mono_set
      Metric.ball_subset_closedBall
  have hG_on : IntegrableOn (fun x ↦ innerSL ℝ (g x)) Ω volume :=
    ((locallyIntegrable_innerSL_comp hg.2.1).integrableOn_isCompact
      (isCompact_closedBall 0 (R + 2))).mono_set Metric.ball_subset_closedBall
  have hρext_int : Integrable ρext volume := by
    rwa [integrable_indicator_iff Ω.isOpen.measurableSet]
  have hGext_int : Integrable Gext volume := by
    rwa [integrable_indicator_iff Ω.isOpen.measurableSet]
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ContDiffBump.shrinking (one_pos)
  have hφ_rOut : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  let ρn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρext
  let Gn : ℕ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Gext
  have hρn_cont : ∀ n, Continuous (ρn n) := fun n ↦
    (φ n).hasCompactSupport_normed.continuous_convolution_left _ (φ n).continuous_normed
      hρext_int.locallyIntegrable
  have hGn_cont : ∀ n, Continuous (Gn n) := fun n ↦
    (φ n).hasCompactSupport_normed.continuous_convolution_left _ (φ n).continuous_normed
      hGext_int.locallyIntegrable
  have hderiv_n : ∀ n, ∀ x ∈ V, HasFDerivAt (ρn n) (Gn n x) x := by
    intro n x hx
    have hx_ball : Metric.closedBall x (φ n).rOut ⊆ Ω := fun y hy ↦ by
      have hr : (φ n).rOut ≤ 1 := by
        simp only [φ, ContDiffBump.rOut_shrinking]
        exact div_le_self zero_le_one (by linarith [n.cast_nonneg' (α := ℝ)])
      have hx' : dist x 0 < (R : ℝ) + 1 := Metric.mem_ball.mp hx
      have hy' : dist y x ≤ 1 := (Metric.mem_closedBall.mp hy).trans hr
      change y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2)
      rw [Metric.mem_ball]
      linarith [dist_triangle y x 0]
    have h := hW.hasFDerivAt_indicator_convolution_normed (p := 1) (q := 1)
      (memLp_one_iff_integrable.mpr hρ_on) (memLp_one_iff_integrable.mpr hG_on)
      le_rfl le_rfl (φ n) x hx_ball
    simpa only [MeasureTheory.convolution_flip] using h
  have htend_ρ : Tendsto (fun n ↦ ∫⁻ x, ‖ρn n x - ρext x‖ₑ ∂volume) atTop (𝓝 0) :=
    TauCeti.tendsto_lintegral_enorm_normed_convolution_sub hφ_rOut hρext_int
  have htend_G : Tendsto (fun n ↦ ∫⁻ x, ‖Gn n x - Gext x‖ₑ ∂volume) atTop (𝓝 0) :=
    TauCeti.tendsto_lintegral_enorm_normed_convolution_sub hφ_rOut hGext_int
  have hρn_int : ∀ n, Integrable (ρn n) volume := fun n ↦
    ((φ n).integrable_normed).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hρext_int
  have hGn_int : ∀ n, Integrable (Gn n) volume := fun n ↦
    ((φ n).integrable_normed).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hGext_int
  have htend_pair : Tendsto (fun n ↦
      ∫⁻ x, ‖(ρn n x, Gn n x) - (ρext x, Gext x)‖ₑ ∂volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htend_ρ.add htend_G) (fun _ ↦ bot_le) fun n ↦ ?_
    have hm1 : AEMeasurable (fun x ↦ ‖ρn n x - ρext x‖ₑ) volume :=
      ((hρn_int n).sub hρext_int).1.eNorm
    rw [← lintegral_add_left' hm1]
    refine lintegral_mono fun x ↦ ?_
    change max ‖ρn n x - ρext x‖ₑ ‖Gn n x - Gext x‖ₑ ≤ _
    exact max_le (le_add_right le_rfl) (le_add_left le_rfl)
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_lintegral_enorm
      (fun n ↦ (hρn_int n).1.prodMk (hGn_int n).1)
      (hρext_int.1.prodMk hGext_int.1) htend_pair).exists_seq_tendsto_ae
  have hρn_ae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ ρn (ns k) x) atTop (𝓝 (ρext x)) :=
    hns_ae.mono fun x hx ↦ (continuous_fst.continuousAt.tendsto.comp hx)
  have hGn_ae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ Gn (ns k) x) atTop (𝓝 (Gext x)) :=
    hns_ae.mono fun x hx ↦ (continuous_snd.continuousAt.tendsto.comp hx)
  have hψ_cpt : HasCompactSupport ψ :=
    hV_cpt.of_isClosed_subset (isClosed_tsupport _) (hψ_sub.trans subset_closure)
  exact by
        let F : ℝ → ℝ := fun t ↦ Real.sqrt (t ^ 2 + ε ^ 2) - ε
        let F' : ℝ → ℝ := fun t ↦ t / Real.sqrt (t ^ 2 + ε ^ 2)
        have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
          have hpos : 0 < t ^ 2 + ε ^ 2 := by positivity
          have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + ε ^ 2) (2 * t) t := by
            simpa using ((hasDerivAt_pow 2 t).add_const (ε ^ 2))
          have h2 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + ε ^ 2))
              ((2 * t) / (2 * Real.sqrt (t ^ 2 + ε ^ 2))) t :=
            h1.sqrt hpos.ne'
          simpa [F, F', mul_div_mul_left _ _ (two_ne_zero (α := ℝ))] using h2.sub_const ε
        have hF'_abs : ∀ t : ℝ, |F' t| ≤ 1 := fun t ↦ by
          have hpos : 0 < Real.sqrt (t ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
          rw [abs_div, abs_of_pos hpos, div_le_one hpos]
          calc |t| = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
            _ ≤ Real.sqrt (t ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        have hF_abs : ∀ t s : ℝ, |F t - F s| ≤ |t - s| := fun t s ↦ by
          have hlip : LipschitzWith 1 F := lipschitzWith_of_nnNorm_deriv_le
            (fun r ↦ (hF_deriv r).differentiableAt) fun r ↦ by
              rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hF_deriv r).deriv,
                Real.norm_eq_abs]
              exact hF'_abs r
          simpa [Real.dist_eq] using hlip.dist_le_mul t s
        have hF_le : ∀ t : ℝ, |F t| ≤ |t| := fun t ↦ by
          simpa [F, Real.sqrt_sq hε.le] using hF_abs t 0
        have h_n : ∀ n : ℕ,
            ∫ x, fderiv ℝ ψ x v * F (ρn n x) + ψ x * F' (ρn n x) * Gn n x v = 0 := by
          classical
          intro n
          have hint_prod : Integrable (fun x ↦ ψ x * F (ρn n x)) volume := by
            have hcont : Continuous (fun x ↦ ψ x * F (ρn n x)) :=
              hψ.continuous.mul ((continuous_iff_continuousAt.mpr fun t ↦
                (hF_deriv t).continuousAt).comp (hρn_cont n))
            refine hcont.integrable_of_hasCompactSupport ?_
            exact hψ_cpt.mul_right
          have hcomp_deriv : ∀ x, HasFDerivAt (fun y ↦ ψ y * F (ρn n y))
              (F (ρn n x) • fderiv ℝ ψ x +
                (ψ x * F' (ρn n x)) • (if x ∈ V then Gn n x else 0)) x := by
            intro x
            by_cases hx : x ∈ V
            · have h1 := (hψ.differentiable one_ne_zero x).hasFDerivAt
              have h2 := ((hF_deriv (ρn n x)).comp_hasFDerivAt x (hderiv_n n x hx))
              refine (h1.mul h2).congr_fderiv ?_
              ext y; simp [hx]; ring
            · have hnot : x ∉ tsupport ψ := fun hmem ↦ hx (hψ_sub hmem)
              have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
              have hzero : (fun y ↦ ψ y * F (ρn n y)) =ᶠ[𝓝 x] 0 :=
                hev.mono fun y hy ↦ by simp [hy]
              have hψx : ψ x = 0 := hev.eq_of_nhds
              have hfdψ : fderiv ℝ ψ x = 0 := by simpa using hev.fderiv_eq
              simpa [hψx, hfdψ] using (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hzero
          have hderiv_eq : ∀ x, fderiv ℝ (fun y ↦ ψ y * F (ρn n y)) x v =
              fderiv ℝ ψ x v * F (ρn n x) + ψ x * F' (ρn n x) * Gn n x v := by
            intro x
            by_cases hx : x ∈ V
            · rw [(hcomp_deriv x).fderiv]
              simp [hx]; ring
            · have hnot : x ∉ tsupport ψ := fun hmem ↦ hx (hψ_sub hmem)
              have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
              have hzero : (fun y ↦ ψ y * F (ρn n y)) =ᶠ[𝓝 x] 0 :=
                hev.mono fun y hy ↦ by simp [hy]
              rw [hzero.fderiv_eq, hev.fderiv_eq]
              simp [hev.eq_of_nhds]
          have hderiv_cont : Continuous (fun x ↦ fderiv ℝ ψ x v * F (ρn n x) +
              ψ x * F' (ρn n x) * Gn n x v) := by
            have hF_c : Continuous F := continuous_iff_continuousAt.mpr fun t ↦
              (hF_deriv t).continuousAt
            have hF'_c : Continuous F' := by
              unfold F'
              exact continuous_id.div (Continuous.sqrt (by fun_prop)) fun t ↦
                (Real.sqrt_pos.mpr (by positivity)).ne'
            exact (((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
              (hF_c.comp (hρn_cont n))).add
              ((hψ.continuous.mul (hF'_c.comp (hρn_cont n))).mul
                ((hGn_cont n).clm_apply continuous_const))
          have hderiv_cpt : HasCompactSupport (fun x ↦ fderiv ℝ ψ x v * F (ρn n x) +
              ψ x * F' (ρn n x) * Gn n x v) := by
            refine hψ_cpt.of_isClosed_subset (isClosed_tsupport _)
              (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _))
            by_contra hnot
            have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
            have hψx : ψ x = 0 := hev.eq_of_nhds
            have hfd : fderiv ℝ ψ x = 0 := by simpa using hev.fderiv_eq
            simp [hψx, hfd] at hx
          have hderiv_int : Integrable (fun x ↦ fderiv ℝ (fun y ↦ ψ y * F (ρn n y)) x v) volume :=
            (hderiv_cont.integrable_of_hasCompactSupport hderiv_cpt).congr
              (ae_of_all _ fun x ↦ (hderiv_eq x).symm)
          have hzero_int : ∫ x, fderiv ℝ (fun y ↦ ψ y * F (ρn n y)) x v = 0 := by
            have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
              (μ := volume) (f := fun _ : E ↦ (1 : ℝ)) (g := fun y ↦ ψ y * F (ρn n y))
              (v := v) (by simp) (by simpa using hderiv_int) (by simpa using hint_prod)
              (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ (hcomp_deriv x).differentiableAt)
            simpa using h1
          simpa only [hderiv_eq] using hzero_int
        have hF_c : Continuous F := continuous_iff_continuousAt.mpr fun t ↦
          (hF_deriv t).continuousAt
        have hF'_c : Continuous F' := by
          unfold F'
          exact continuous_id.div (Continuous.sqrt (by fun_prop)) fun t ↦
            (Real.sqrt_pos.mpr (by positivity)).ne'
        have h_lim_l : Tendsto (fun k ↦ ∫ x, fderiv ℝ ψ x v * F (ρn (ns k) x)) atTop
            (𝓝 (∫ x, fderiv ℝ ψ x v * F (ρ x))) := by
          obtain ⟨Cψ, hCψ⟩ := hψ_cpt.exists_bound_of_continuousOn
            ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
          set C := max Cψ 0
          have hC : ∀ x, ‖fderiv ℝ ψ x v‖ ≤ C := fun x ↦ by
            by_cases hx : x ∈ tsupport ψ
            · exact (hCψ x hx).trans (le_max_left _ _)
            · have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
              have hfd : fderiv ℝ ψ x = 0 := by simpa using hev.fderiv_eq
              rw [hfd, zero_apply, norm_zero]
              exact le_max_right Cψ 0
          have hC_nn : 0 ≤ C := le_max_right _ _
          have hint_F : Integrable (fun x ↦ fderiv ℝ ψ x v * F (ρ x)) volume := by
            have hind : Integrable (fun x ↦ C * ‖(tsupport ψ).indicator ρ x‖) volume :=
              ((integrable_indicator_iff measurableSet_closure).mpr
                (hg.1.integrableOn_isCompact hψ_cpt)).norm.const_mul C
            refine hind.mono'
              ((((hψ.continuous_fderiv one_ne_zero).clm_apply
                continuous_const).aestronglyMeasurable).mul
                (hF_c.comp_aestronglyMeasurable hg.1.aestronglyMeasurable))
              (ae_of_all _ fun x ↦ ?_)
            by_cases hx : x ∈ tsupport ψ
            · rw [Real.norm_eq_abs, abs_mul, indicator_of_mem hx, Real.norm_eq_abs]
              exact mul_le_mul (hC x) (hF_le (ρ x)) (abs_nonneg _) hC_nn
            · have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
              have hfd : fderiv ℝ ψ x = 0 := by simpa using hev.fderiv_eq
              rw [hfd, zero_apply, zero_mul, norm_zero]
              positivity
          have hint_Fn : ∀ n, Integrable (fun x ↦ fderiv ℝ ψ x v * F (ρn n x)) volume := fun n ↦
            (((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
              (hF_c.comp (hρn_cont n))).integrable_of_hasCompactSupport
              (by
                refine hψ_cpt.of_isClosed_subset (isClosed_tsupport _)
                  (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _))
                by_contra hnot
                have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
                simp [hev.fderiv_eq] at hx)
          have hρn_int : ∀ n, Integrable (ρn n) volume := fun n ↦
            ((φ n).integrable_normed).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
              hρext_int
          have h_bound : ∀ n, ‖(∫ x, fderiv ℝ ψ x v * F (ρn n x)) -
              ∫ x, fderiv ℝ ψ x v * F (ρ x)‖ ≤
              C * (∫⁻ x, ‖ρn n x - ρext x‖ₑ ∂volume).toReal := by
            intro n
            rw [← integral_sub (hint_Fn n) hint_F]
            refine (norm_integral_le_integral_norm _).trans ?_
            have hsub_int : Integrable (fun x ↦ C * ‖ρn n x - ρext x‖) volume :=
              ((hρn_int n).sub hρext_int).norm.const_mul C
            have hle_pt : ∀ x, ‖fderiv ℝ ψ x v * F (ρn n x) - fderiv ℝ ψ x v * F (ρ x)‖ ≤
                C * ‖ρn n x - ρext x‖ := fun x ↦ by
              by_cases hx : x ∈ tsupport ψ
              · have hxΩ : x ∈ (Ω : Set E) := hV_sub (subset_closure (hψ_sub hx))
                have hρx : ρext x = ρ x := indicator_of_mem hxΩ ρ
                rw [← mul_sub, Real.norm_eq_abs, abs_mul, hρx, Real.norm_eq_abs]
                exact mul_le_mul (hC x) (hF_abs (ρn n x) (ρ x)) (abs_nonneg _) hC_nn
              · have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
                have hfd : fderiv ℝ ψ x = 0 := by simpa using hev.fderiv_eq
                rw [hfd, zero_apply, zero_mul, zero_mul, sub_self, norm_zero]
                exact mul_nonneg hC_nn (abs_nonneg _)
            calc ∫ x, ‖fderiv ℝ ψ x v * F (ρn n x) - fderiv ℝ ψ x v * F (ρ x)‖
                ≤ ∫ x, C * ‖ρn n x - ρext x‖ :=
                  integral_mono ((hint_Fn n).sub hint_F).norm hsub_int hle_pt
              _ = C * ∫ x, ‖ρn n x - ρext x‖ := integral_const_mul C _
              _ = C * (∫⁻ x, ‖ρn n x - ρext x‖ₑ ∂volume).toReal := by
                  congr 1
                  have heq_sub : (fun x ↦ ‖ρn n x - ρext x‖) = (fun x ↦ ‖(ρn n - ρext) x‖) := rfl
                  have heq_e : (fun x ↦ ‖ρn n x - ρext x‖ₑ) = (fun x ↦ ‖(ρn n - ρext) x‖ₑ) := rfl
                  rw [heq_sub, heq_e,
                    ← ofReal_integral_norm_eq_lintegral_eNorm ((hρn_int n).sub hρext_int),
                    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
          have htend_zero : Tendsto (fun k ↦ C * (∫⁻ x, ‖ρn (ns k) x - ρext x‖ₑ ∂volume).toReal)
              atTop (𝓝 0) := by
            have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
              (htend_ρ.comp hns_mono.tendsto_atTop)
            simpa using ht.const_mul C
          exact tendsto_iff_norm_sub_tendsto_zero.mpr
            (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ h_bound (ns k)) htend_zero)
        have h_lim_r : Tendsto (fun k ↦ ∫ x, ψ x * F' (ρn (ns k) x) * Gn (ns k) x v) atTop
            (𝓝 (∫ x, ψ x * F' (ρ x) * ⟪g x, v⟫_ℝ)) := by
          obtain ⟨C0, hC0⟩ := hψ_cpt.exists_bound_of_continuousOn hψ.continuous.continuousOn
          set C := max C0 0
          have hC : ∀ x, ‖ψ x‖ ≤ C := fun x ↦ by
            by_cases hx : x ∈ tsupport ψ
            · exact (hC0 x hx).trans (le_max_left _ _)
            · have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
              have hx0 : ψ x = 0 := hev.eq_of_nhds
              rw [hx0, norm_zero]
              exact le_max_right C0 0
          have hC_nn : 0 ≤ C := le_max_right _ _
          have hint_R : Integrable (fun x ↦ ψ x * F' (ρ x) * ⟪g x, v⟫_ℝ) volume := by
            have hind : Integrable (fun x ↦ C * ‖v‖ * ‖(tsupport ψ).indicator g x‖) volume :=
              ((integrable_indicator_iff measurableSet_closure).mpr
                (hg.2.1.integrableOn_isCompact hψ_cpt)).norm.const_mul (C * ‖v‖)
            refine hind.mono'
              (((hψ.continuous.aestronglyMeasurable.mul
                (hF'_c.comp_aestronglyMeasurable hg.1.aestronglyMeasurable)).mul
                ((continuous_id.inner continuous_const).comp_aestronglyMeasurable
                  hg.2.1.aestronglyMeasurable)))
              (ae_of_all _ fun x ↦ ?_)
            by_cases hx : x ∈ tsupport ψ
            · rw [Real.norm_eq_abs, abs_mul, abs_mul, indicator_of_mem hx]
              calc |ψ x| * |F' (ρ x)| * |⟪g x, v⟫_ℝ|
                  ≤ C * 1 * (‖g x‖ * ‖v‖) := by
                    gcongr
                    · exact hC x
                    · exact hF'_abs (ρ x)
                    · exact abs_real_inner_le_norm (g x) v
                _ = C * ‖v‖ * ‖g x‖ := by ring
            · have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
              have hx0 : ψ x = 0 := hev.eq_of_nhds
              rw [hx0, zero_mul, zero_mul, norm_zero]
              positivity
          have hint_Rn : ∀ n, Integrable (fun x ↦ ψ x * F' (ρn n x) * Gn n x v) volume :=
            fun n ↦ (((hψ.continuous.mul (hF'_c.comp (hρn_cont n))).mul
              ((hGn_cont n).clm_apply continuous_const))).integrable_of_hasCompactSupport
              hψ_cpt.mul_right.mul_right
          have hGn_int : ∀ n, Integrable (Gn n) volume := fun n ↦
            ((φ n).integrable_normed).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
              hGext_int
          have hint_mid : ∀ k, Integrable (fun x ↦ ψ x * F' (ρn (ns k) x) * ⟪g x, v⟫_ℝ) volume :=
            fun k ↦ by
              have hind : Integrable (fun x ↦ C * ‖v‖ * ‖(tsupport ψ).indicator g x‖) volume :=
                ((integrable_indicator_iff measurableSet_closure).mpr
                  (hg.2.1.integrableOn_isCompact hψ_cpt)).norm.const_mul (C * ‖v‖)
              refine hind.mono'
                (((hψ.continuous.aestronglyMeasurable.mul
                  (hF'_c.comp (hρn_cont (ns k))).aestronglyMeasurable).mul
                  ((continuous_id.inner continuous_const).comp_aestronglyMeasurable
                    hg.2.1.aestronglyMeasurable)))
                (ae_of_all _ fun x ↦ ?_)
              by_cases hx : x ∈ tsupport ψ
              · rw [Real.norm_eq_abs, abs_mul, abs_mul, indicator_of_mem hx]
                calc |ψ x| * |F' (ρn (ns k) x)| * |⟪g x, v⟫_ℝ|
                    ≤ C * 1 * (‖g x‖ * ‖v‖) := by
                      gcongr
                      · exact hC x
                      · exact hF'_abs _
                      · exact abs_real_inner_le_norm _ _
                  _ = C * ‖v‖ * ‖g x‖ := by ring
              · have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
                have hx0 : ψ x = 0 := hev.eq_of_nhds
                rw [hx0, zero_mul, zero_mul, norm_zero]
                positivity
          have h_part1 : Tendsto (fun k ↦
              (∫ x, ψ x * F' (ρn (ns k) x) * Gn (ns k) x v) -
                ∫ x, ψ x * F' (ρn (ns k) x) * ⟪g x, v⟫_ℝ) atTop (𝓝 0) := by
            have hbound : ∀ k, ‖(∫ x, ψ x * F' (ρn (ns k) x) * Gn (ns k) x v) -
                ∫ x, ψ x * F' (ρn (ns k) x) * ⟪g x, v⟫_ℝ‖ ≤
                (C * ‖v‖) * (∫⁻ x, ‖Gn (ns k) x - Gext x‖ₑ ∂volume).toReal := by
              intro k
              rw [← integral_sub (hint_Rn (ns k)) (hint_mid k)]
              refine (norm_integral_le_integral_norm _).trans ?_
              have hsub_int : Integrable (fun x ↦ C * ‖v‖ * ‖Gn (ns k) x - Gext x‖) volume :=
                ((hGn_int (ns k)).sub hGext_int).norm.const_mul (C * ‖v‖)
              have hle_pt : ∀ x, ‖ψ x * F' (ρn (ns k) x) * Gn (ns k) x v -
                  ψ x * F' (ρn (ns k) x) * ⟪g x, v⟫_ℝ‖ ≤
                  C * ‖v‖ * ‖Gn (ns k) x - Gext x‖ := fun x ↦ by
                by_cases hx : x ∈ tsupport ψ
                · have hxΩ : x ∈ (Ω : Set E) := hV_sub (subset_closure (hψ_sub hx))
                  have hGx : Gext x = innerSL ℝ (g x) := indicator_of_mem hxΩ _
                  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul, hGx]
                  rw [show Gn (ns k) x v - ⟪g x, v⟫_ℝ = (Gn (ns k) x - innerSL ℝ (g x)) v from rfl]
                  calc |ψ x| * |F' (ρn (ns k) x)| * |((Gn (ns k) x - innerSL ℝ (g x)) v)|
                      ≤ C * 1 * (‖Gn (ns k) x - innerSL ℝ (g x)‖ * ‖v‖) := by
                        gcongr
                        · exact hC x
                        · exact hF'_abs _
                        · exact (Gn (ns k) x - innerSL ℝ (g x)).le_opNorm v
                    _ = C * ‖v‖ * ‖Gn (ns k) x - innerSL ℝ (g x)‖ := by ring
                · have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
                  have hx0 : ψ x = 0 := hev.eq_of_nhds
                  rw [hx0, zero_mul, zero_mul, zero_mul, sub_self, norm_zero]
                  positivity
              calc ∫ x, ‖ψ x * F' (ρn (ns k) x) * Gn (ns k) x v -
                      ψ x * F' (ρn (ns k) x) * ⟪g x, v⟫_ℝ‖
                  ≤ ∫ x, C * ‖v‖ * ‖Gn (ns k) x - Gext x‖ :=
                    integral_mono ((hint_Rn (ns k)).sub (hint_mid k)).norm hsub_int hle_pt
                _ = C * ‖v‖ * ∫ x, ‖Gn (ns k) x - Gext x‖ := integral_const_mul _ _
                _ = C * ‖v‖ * (∫⁻ x, ‖Gn (ns k) x - Gext x‖ₑ ∂volume).toReal := by
                    congr 1
                    have heq_sub : (fun x ↦ ‖Gn (ns k) x - Gext x‖) =
                        (fun x ↦ ‖(Gn (ns k) - Gext) x‖) := rfl
                    have heq_e : (fun x ↦ ‖Gn (ns k) x - Gext x‖ₑ) =
                        (fun x ↦ ‖(Gn (ns k) - Gext) x‖ₑ) := rfl
                    rw [heq_sub, heq_e,
                      ← ofReal_integral_norm_eq_lintegral_eNorm ((hGn_int (ns k)).sub hGext_int),
                      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
            have htend_zero : Tendsto (fun k ↦
                C * ‖v‖ * (∫⁻ x, ‖Gn (ns k) x - Gext x‖ₑ ∂volume).toReal) atTop (𝓝 0) := by
              have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
                (htend_G.comp hns_mono.tendsto_atTop)
              simpa using ht.const_mul (C * ‖v‖)
            exact tendsto_iff_norm_sub_tendsto_zero.mpr
              (squeeze_zero (fun _ ↦ norm_nonneg _)
                (fun k ↦ by simpa only [sub_zero] using hbound k) htend_zero)
          have h_part2 : Tendsto (fun k ↦ ∫ x, ψ x * F' (ρn (ns k) x) * ⟪g x, v⟫_ℝ) atTop
              (𝓝 (∫ x, ψ x * F' (ρ x) * ⟪g x, v⟫_ℝ)) := by
            have hdom_int : Integrable (fun x ↦ C * ‖v‖ * ‖(tsupport ψ).indicator g x‖) volume :=
              ((integrable_indicator_iff measurableSet_closure).mpr
                (hg.2.1.integrableOn_isCompact hψ_cpt)).norm.const_mul (C * ‖v‖)
            refine tendsto_integral_of_dominated_convergence _ (fun k ↦ (hint_mid k).1)
              hdom_int (fun k ↦ ae_of_all _ fun x ↦ ?_) ?_
            · by_cases hx : x ∈ tsupport ψ
              · rw [Real.norm_eq_abs, abs_mul, abs_mul, indicator_of_mem hx]
                calc |ψ x| * |F' (ρn (ns k) x)| * |⟪g x, v⟫_ℝ|
                    ≤ C * 1 * (‖g x‖ * ‖v‖) := by
                      gcongr
                      · exact hC x
                      · exact hF'_abs _
                      · exact abs_real_inner_le_norm _ _
                  _ = C * ‖v‖ * ‖g x‖ := by ring
              · have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
                have hx0 : ψ x = 0 := hev.eq_of_nhds
                rw [hx0, zero_mul, zero_mul, norm_zero]
                positivity
            · filter_upwards [hρn_ae] with x hx
              by_cases hmem : x ∈ (Ω : Set E)
              · have hρx : ρext x = ρ x := indicator_of_mem hmem ρ
                rw [hρx] at hx
                exact (tendsto_const_nhds.mul (hF'_c.continuousAt.tendsto.comp hx)).mul
                  tendsto_const_nhds
              · have hnot : x ∉ tsupport ψ := fun hm ↦ hmem (hV_sub (subset_closure (hψ_sub hm)))
                have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
                simp [hev.eq_of_nhds]
          have hsum := h_part1.add h_part2
          simpa using hsum
        have h_lim := h_lim_l.add h_lim_r
        have hint_Ln : ∀ n, Integrable (fun x ↦ fderiv ℝ ψ x v * F (ρn n x)) volume := fun n ↦
          (((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            (hF_c.comp (hρn_cont n))).integrable_of_hasCompactSupport
            (by
              refine hψ_cpt.of_isClosed_subset (isClosed_tsupport _)
                (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _))
              by_contra hnot
              have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
              simp [hev.fderiv_eq] at hx)
        have hint_Rn' : ∀ n, Integrable (fun x ↦ ψ x * F' (ρn n x) * Gn n x v) volume :=
          fun n ↦ (((hψ.continuous.mul (hF'_c.comp (hρn_cont n))).mul
            ((hGn_cont n).clm_apply continuous_const))).integrable_of_hasCompactSupport
            hψ_cpt.mul_right.mul_right
        have h_lim_eq0 : Tendsto (fun k ↦
            (∫ x, fderiv ℝ ψ x v * F (ρn (ns k) x)) +
              ∫ x, ψ x * F' (ρn (ns k) x) * Gn (ns k) x v) atTop (𝓝 0) := by
          have hzero : (fun k ↦ (∫ x, fderiv ℝ ψ x v * F (ρn (ns k) x)) +
              ∫ x, ψ x * F' (ρn (ns k) x) * Gn (ns k) x v) = fun _ ↦ 0 := by
            ext k
            rw [← integral_add (hint_Ln (ns k)) (hint_Rn' (ns k))]
            exact h_n (ns k)
          rw [hzero]
          exact tendsto_const_nhds
        have hint_F' : Integrable (fun x ↦ fderiv ℝ ψ x v * F (ρ x)) volume := by
          obtain ⟨Cψ, hCψ⟩ := hψ_cpt.exists_bound_of_continuousOn
            ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
          set C := max Cψ 0
          have hind : Integrable (fun x ↦ C * ‖(tsupport ψ).indicator ρ x‖) volume :=
            ((integrable_indicator_iff measurableSet_closure).mpr
              (hg.1.integrableOn_isCompact hψ_cpt)).norm.const_mul C
          refine hind.mono'
            ((((hψ.continuous_fderiv one_ne_zero).clm_apply
              continuous_const).aestronglyMeasurable).mul
              (hF_c.comp_aestronglyMeasurable hg.1.aestronglyMeasurable))
            (ae_of_all _ fun x ↦ ?_)
          by_cases hx : x ∈ tsupport ψ
          · rw [Real.norm_eq_abs, abs_mul, indicator_of_mem hx, Real.norm_eq_abs]
            exact mul_le_mul ((hCψ x hx).trans (le_max_left _ _)) (hF_le (ρ x))
              (abs_nonneg _) (le_max_right _ _)
          · have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
            have hfd : fderiv ℝ ψ x = 0 := by simpa using hev.fderiv_eq
            rw [hfd, zero_apply, zero_mul, norm_zero]
            positivity
        have hint_R' : Integrable (fun x ↦ ψ x * F' (ρ x) * ⟪g x, v⟫_ℝ) volume := by
          obtain ⟨C0, hC0⟩ := hψ_cpt.exists_bound_of_continuousOn hψ.continuous.continuousOn
          set C := max C0 0
          have hind : Integrable (fun x ↦ C * ‖v‖ * ‖(tsupport ψ).indicator g x‖) volume :=
            ((integrable_indicator_iff measurableSet_closure).mpr
              (hg.2.1.integrableOn_isCompact hψ_cpt)).norm.const_mul (C * ‖v‖)
          refine hind.mono'
            (((hψ.continuous.aestronglyMeasurable.mul
              (hF'_c.comp_aestronglyMeasurable hg.1.aestronglyMeasurable)).mul
              ((continuous_id.inner continuous_const).comp_aestronglyMeasurable
                hg.2.1.aestronglyMeasurable)))
            (ae_of_all _ fun x ↦ ?_)
          by_cases hx : x ∈ tsupport ψ
          · rw [Real.norm_eq_abs, abs_mul, abs_mul, indicator_of_mem hx]
            calc |ψ x| * |F' (ρ x)| * |⟪g x, v⟫_ℝ|
                ≤ C * 1 * (‖g x‖ * ‖v‖) := by
                  gcongr
                  · exact (hC0 x hx).trans (le_max_left _ _)
                  · exact hF'_abs (ρ x)
                  · exact abs_real_inner_le_norm (g x) v
              _ = C * ‖v‖ * ‖g x‖ := by ring
          · have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
            have hx0 : ψ x = 0 := hev.eq_of_nhds
            rw [hx0, zero_mul, zero_mul, norm_zero]
            positivity
        have h_eq0 : (∫ x, fderiv ℝ ψ x v * F (ρ x)) + ∫ x, ψ x * F' (ρ x) * ⟪g x, v⟫_ℝ = 0 :=
          tendsto_nhds_unique (h_lim_l.add h_lim_r) h_lim_eq0
        rw [← integral_add hint_F' hint_R'] at h_eq0
        exact h_eq0

private lemma stampacchia_ibp_pos_on_ball {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hg : HasWeakGradient ρ g)
    (R : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψ_sub : tsupport ψ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1))
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, fderiv ℝ ψ x v * ρ x + ψ x * (if 0 < ρ x then 1 else 0) * ⟪g x, v⟫_ℝ = 0 := by
  let V : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (R + 1)
  have hV_cpt : IsCompact (closure V) := isCompact_closedBall 0 (R + 1) |>.of_isClosed_subset
    isClosed_closure (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have hψ_cpt : HasCompactSupport ψ :=
    hV_cpt.of_isClosed_subset (isClosed_tsupport _) (hψ_sub.trans subset_closure)
  let eps : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have heps_pos : ∀ k, 0 < eps k := fun k ↦ by positivity
  have heps_tend : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨Cψ, hCψ⟩ := hψ_cpt.exists_bound_of_continuousOn
    ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  obtain ⟨C0, hC0⟩ := hψ_cpt.exists_bound_of_continuousOn hψ.continuous.continuousOn
  set C1 := max Cψ 0
  set C2 := max C0 0
  have hint_dom : Integrable (fun x ↦
      C1 * ‖(tsupport ψ).indicator ρ x‖ + C2 * ‖v‖ * ‖(tsupport ψ).indicator g x‖) volume :=
    (((integrable_indicator_iff measurableSet_closure).mpr
      (hg.1.integrableOn_isCompact hψ_cpt)).norm.const_mul C1).add
      (((integrable_indicator_iff measurableSet_closure).mpr
        (hg.2.1.integrableOn_isCompact hψ_cpt)).norm.const_mul (C2 * ‖v‖))
  have hint_lim : Integrable
      (fun x ↦ fderiv ℝ ψ x v * ρ x + ψ x * (if 0 < ρ x then 1 else 0) * ⟪g x, v⟫_ℝ) volume := by
    refine hint_dom.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · have h1 := ((hψ.continuous_fderiv one_ne_zero).clm_apply
        (continuous_const (y := v))).aestronglyMeasurable.mul hg.1.aestronglyMeasurable
      have hind_meas : AEStronglyMeasurable (fun x ↦ if 0 < ρ x then (1 : ℝ) else 0) volume :=
        ((Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
          measurable_const).comp_aemeasurable hg.1.aestronglyMeasurable.aemeasurable)
          |>.aestronglyMeasurable
      have h2 := (hψ.continuous.aestronglyMeasurable.mul hind_meas).mul
        ((continuous_id.inner (continuous_const (y := v))).comp_aestronglyMeasurable
          hg.2.1.aestronglyMeasurable)
      exact h1.add h2
    · by_cases hx : x ∈ tsupport ψ
      · rw [Real.norm_eq_abs, indicator_of_mem hx, indicator_of_mem hx, Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul ((hCψ x hx).trans (le_max_left _ _)) le_rfl (abs_nonneg _)
            (le_max_right _ _)
        · rw [abs_mul, abs_mul]
          have hind1 : |(if 0 < ρ x then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
          calc |ψ x| * |(if 0 < ρ x then (1 : ℝ) else 0)| * |⟪g x, v⟫_ℝ|
              ≤ C2 * 1 * (‖g x‖ * ‖v‖) := by
                gcongr
                · exact (hC0 x hx).trans (le_max_left _ _)
                · exact abs_real_inner_le_norm (g x) v
            _ = C2 * ‖v‖ * ‖g x‖ := by ring
      · have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
        have hx0 : ψ x = 0 := hev.eq_of_nhds
        have hfd : fderiv ℝ ψ x = 0 := by simpa using hev.fderiv_eq
        rw [hx0, hfd, zero_apply, zero_mul, zero_mul, zero_mul, add_zero, norm_zero]
        positivity
  have hdct : Tendsto (fun k ↦ ∫ x, fderiv ℝ ψ x v * (Real.sqrt (ρ x ^ 2 + eps k ^ 2) - eps k) +
      ψ x * (ρ x / Real.sqrt (ρ x ^ 2 + eps k ^ 2)) * ⟪g x, v⟫_ℝ) atTop
      (𝓝 (∫ x, fderiv ℝ ψ x v * ρ x + ψ x * (if 0 < ρ x then 1 else 0) * ⟪g x, v⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun k ↦ ?_) hint_dom
      (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · have h1 := ((hψ.continuous_fderiv one_ne_zero).clm_apply
        (continuous_const (y := v))).aestronglyMeasurable.mul
        ((((continuous_pow 2).add (continuous_const (y := eps k ^ 2))).sqrt.sub
          (continuous_const (y := eps k))).comp_aestronglyMeasurable hg.1.aestronglyMeasurable)
      have h2 := (hψ.continuous.aestronglyMeasurable.mul
        ((continuous_id.div (((continuous_pow 2).add (continuous_const (y := eps k ^ 2))).sqrt)
          fun t ↦ (Real.sqrt_pos.mpr (by positivity :
            0 < t ^ 2 + eps k ^ 2)).ne').comp_aestronglyMeasurable
          hg.1.aestronglyMeasurable)).mul
        ((continuous_id.inner (continuous_const (y := v))).comp_aestronglyMeasurable
          hg.2.1.aestronglyMeasurable)
      exact h1.add h2
    · by_cases hx : x ∈ tsupport ψ
      · rw [Real.norm_eq_abs, indicator_of_mem hx, indicator_of_mem hx, Real.norm_eq_abs]
        have hF_b : |Real.sqrt (ρ x ^ 2 + eps k ^ 2) - eps k| ≤ |ρ x| := by
          have h1 : Real.sqrt (ρ x ^ 2 + eps k ^ 2) ≤ |ρ x| + eps k := by
            rw [← Real.sqrt_sq_eq_abs (ρ x)]
            have hs : ρ x ^ 2 + eps k ^ 2 ≤ (Real.sqrt (ρ x ^ 2) + eps k) ^ 2 := by
              rw [add_sq, Real.sq_sqrt (sq_nonneg _)]
              nlinarith [Real.sqrt_nonneg (ρ x ^ 2), heps_pos k]
            exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq (by positivity))
          have h2 : 0 ≤ Real.sqrt (ρ x ^ 2 + eps k ^ 2) - eps k := by
            have : eps k ^ 2 ≤ ρ x ^ 2 + eps k ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
            linarith [Real.sqrt_le_sqrt this |>.trans_eq' (Real.sqrt_sq (heps_pos k).le)]
          rw [abs_of_nonneg h2]; linarith
        have hF'_b : |ρ x / Real.sqrt (ρ x ^ 2 + eps k ^ 2)| ≤ 1 := by
          have hpos : 0 < Real.sqrt (ρ x ^ 2 + eps k ^ 2) :=
            Real.sqrt_pos.mpr (by positivity : 0 < ρ x ^ 2 + eps k ^ 2)
          rw [abs_div, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs (ρ x)]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (eps k)])
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul ((hCψ x hx).trans (le_max_left _ _)) hF_b (abs_nonneg _)
            (le_max_right _ _)
        · rw [abs_mul, abs_mul]
          calc |ψ x| * |ρ x / Real.sqrt (ρ x ^ 2 + eps k ^ 2)| * |⟪g x, v⟫_ℝ|
              ≤ C2 * 1 * (‖g x‖ * ‖v‖) := by
                gcongr
                · exact (hC0 x hx).trans (le_max_left _ _)
                · exact abs_real_inner_le_norm (g x) v
            _ = C2 * ‖v‖ * ‖g x‖ := by ring
      · have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
        have hx0 : ψ x = 0 := hev.eq_of_nhds
        have hfd : fderiv ℝ ψ x = 0 := by simpa using hev.fderiv_eq
        rw [hx0, hfd, zero_apply, zero_mul, zero_mul, zero_mul, add_zero, norm_zero]
        positivity
    · have h1 : Tendsto (fun k ↦ Real.sqrt (ρ x ^ 2 + eps k ^ 2) - eps k) atTop (𝓝 (ρ x)) := by
        have hsq : Tendsto (fun k ↦ Real.sqrt (ρ x ^ 2 + eps k ^ 2)) atTop
            (𝓝 (Real.sqrt (ρ x ^ 2 + 0 ^ 2))) :=
          (continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (heps_tend.pow 2))
        have hlim := hsq.sub heps_tend
        simpa [Real.sqrt_sq (hρ_nn x)] using hlim
      have h2 : Tendsto (fun k ↦ ρ x / Real.sqrt (ρ x ^ 2 + eps k ^ 2)) atTop
          (𝓝 (if 0 < ρ x then (1 : ℝ) else 0)) := by
        rcases eq_or_lt_of_le (hρ_nn x) with hx0 | hxpos
        · simp [← hx0]
        · simp only [hxpos, ↓reduceIte]
          have hsq : Tendsto (fun k ↦ Real.sqrt (ρ x ^ 2 + eps k ^ 2)) atTop (𝓝 (ρ x)) := by
            have hlim : Tendsto (fun k ↦ Real.sqrt (ρ x ^ 2 + eps k ^ 2)) atTop
                (𝓝 (Real.sqrt (ρ x ^ 2 + 0 ^ 2))) :=
              (continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (heps_tend.pow 2))
            simpa [Real.sqrt_sq hxpos.le] using hlim
          have hdiv : Tendsto (fun k ↦ ρ x / Real.sqrt (ρ x ^ 2 + eps k ^ 2)) atTop
              (𝓝 (ρ x / ρ x)) := tendsto_const_nhds.div hsq hxpos.ne'
          rwa [div_self hxpos.ne'] at hdiv
      exact ((tendsto_const_nhds.mul h1).add
        ((tendsto_const_nhds.mul h2).mul tendsto_const_nhds))
  refine tendsto_nhds_unique hdct ?_
  have hzeros : (fun k ↦ ∫ x, fderiv ℝ ψ x v * (Real.sqrt (ρ x ^ 2 + eps k ^ 2) - eps k) +
      ψ x * (ρ x / Real.sqrt (ρ x ^ 2 + eps k ^ 2)) * ⟪g x, v⟫_ℝ) = fun _ ↦ 0 :=
    funext fun k ↦ stampacchia_ibp_eps_on_ball hg R ψ hψ hψ_sub v (heps_pos k)
  rw [hzeros]
  exact tendsto_const_nhds

private lemma stampacchia_ae_ball {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hg : HasWeakGradient ρ g) (R : ℕ) :
    ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R),
      ρ x = 0 → g x = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let V : Set E := Metric.ball 0 (R + 1)
  have hV_cpt : IsCompact (closure V) := isCompact_closedBall 0 (R + 1) |>.of_isClosed_subset
    isClosed_closure (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  let φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking (one_pos)
  have hφ_rOut : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have hibp_ψ : ∀ (ψ : E → ℝ), ContDiff ℝ 1 ψ → tsupport ψ ⊆ V →
      ∀ v : E, ∫ x, fderiv ℝ ψ x v * ρ x + ψ x * (if 0 < ρ x then 1 else 0) * ⟪g x, v⟫_ℝ = 0 :=
    fun ψ hψ hψ_sub v ↦ stampacchia_ibp_pos_on_ball hρ_nn hg R ψ hψ hψ_sub v
  exact by
    obtain ⟨c_cut, _, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := E)
    obtain ⟨χ, hχ_smooth, hχ_range, hχ_one, hχ_supp, _, _⟩ :=
      hcut 0 (r := (R : ℝ)) (R := (R : ℝ) + 1 / 2) (Nat.cast_nonneg R) (by linarith)
    have hχ_sub : tsupport χ ⊆ V := fun x hx ↦ by
      have hx' := hχ_supp hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx'
      change x ∈ Metric.ball (0 : E) (R + 1)
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hχ_cpt : HasCompactSupport χ :=
      isCompact_closedBall (0 : E) ((R : ℝ) + 1 / 2) |>.of_isClosed_subset (isClosed_tsupport _)
        hχ_supp
    have h_ae_ball : ∀ v : E, ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : E) R),
        ρ x = 0 → ⟪g x, v⟫_ℝ = 0 := by
      intro v
      let u : E → ℝ := fun x ↦ χ x * (if ρ x = 0 then 1 else 0) * ⟪g x, v⟫_ℝ
      have hu_int : Integrable u volume := by
        obtain ⟨C0, hC0⟩ := hχ_cpt.exists_bound_of_continuousOn hχ_smooth.continuous.continuousOn
        set C := max C0 0
        have hind : Integrable (fun x ↦ C * ‖v‖ * ‖(tsupport χ).indicator g x‖) volume :=
          ((integrable_indicator_iff measurableSet_closure).mpr
            (hg.2.1.integrableOn_isCompact hχ_cpt)).norm.const_mul (C * ‖v‖)
        refine hind.mono' ?_ (ae_of_all _ fun x ↦ ?_)
        · have hind_meas : AEStronglyMeasurable (fun x ↦ if ρ x = 0 then (1 : ℝ) else 0) volume :=
            ((Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
              measurable_const).comp_aemeasurable hg.1.aestronglyMeasurable.aemeasurable)
              |>.aestronglyMeasurable
          exact ((hχ_smooth.continuous.aestronglyMeasurable.mul hind_meas).mul
            ((continuous_id.inner continuous_const).comp_aestronglyMeasurable
              hg.2.1.aestronglyMeasurable))
        · dsimp only [u]
          by_cases hx : x ∈ tsupport χ
          · rw [Real.norm_eq_abs, abs_mul, abs_mul, indicator_of_mem hx]
            have hind1 : |(if ρ x = 0 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
            calc |χ x| * |(if ρ x = 0 then (1 : ℝ) else 0)| * |⟪g x, v⟫_ℝ|
                ≤ C * 1 * (‖g x‖ * ‖v‖) := by
                  gcongr
                  · exact (hC0 x hx).trans (le_max_left _ _)
                  · exact abs_real_inner_le_norm (g x) v
              _ = C * ‖v‖ * ‖g x‖ := by ring
          · have hev : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
            have hx0 : χ x = 0 := hev.eq_of_nhds
            rw [hx0, zero_mul, zero_mul, norm_zero]
            positivity
      have hu_zero : u =ᵐ[volume] 0 := by
        refine hu_int.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero
          fun f hf_cont hf_cpt ↦ ?_
        let fn : ℕ → E → ℝ := fun n ↦
          (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
        have hfn_smooth : ∀ n, ContDiff ℝ 1 (fn n) := fun n ↦
          (φ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
            ((φ n).contDiff_normed (n := 1)) hf_cont.locallyIntegrable
        obtain ⟨Cf, hCf⟩ := hf_cpt.exists_bound_of_continuousOn hf_cont.continuousOn
        set Mf := max Cf 0
        have hMf : ∀ x, |f x| ≤ Mf := fun x ↦ by
          by_cases hx : x ∈ tsupport f
          · exact (hCf x hx).trans (le_max_left _ _)
          · have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
            have hx0 : f x = 0 := hev.eq_of_nhds
            rw [hx0, abs_zero]
            exact le_max_right Cf 0
        have hfn_bound : ∀ n x, |fn n x| ≤ Mf := fun n x ↦ by
          dsimp only [fn, MeasureTheory.convolution_def]
          calc |∫ t, (φ n).normed volume t * f (x - t)|
              = ‖∫ t, (φ n).normed volume t * f (x - t)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ t, ‖(φ n).normed volume t * f (x - t)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ t, (φ n).normed volume t * Mf := by
                refine integral_mono ?_ ((φ n).integrable_normed.mul_const Mf) fun t ↦ ?_
                · refine ((φ n).integrable_normed.mul_const Mf).mono' ?_ (ae_of_all _ fun t ↦ ?_)
                  · exact ((φ n).continuous_normed.mul (hf_cont.comp
                      (continuous_const.sub continuous_id))).norm.aestronglyMeasurable
                  · rw [norm_norm, Real.norm_eq_abs, abs_mul,
                      abs_of_nonneg ((φ n).nonneg_normed t)]
                    exact mul_le_mul_of_nonneg_left (hMf (x - t)) ((φ n).nonneg_normed t)
                · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((φ n).nonneg_normed t)]
                  exact mul_le_mul_of_nonneg_left (hMf (x - t)) ((φ n).nonneg_normed t)
            _ = (∫ t, (φ n).normed volume t) * Mf := integral_mul_const _ _
            _ = Mf := by rw [(φ n).integral_normed, one_mul]
        have hfn_tend : ∀ x, Tendsto (fun n ↦ fn n x) atTop (𝓝 (f x)) := fun x ↦ by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := x))
            (ε / 2) (half_pos hε)
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_rOut δ hδ
          refine ⟨N, fun n hn ↦ ?_⟩
          have hr : (φ n).rOut < δ := by
            simpa [Real.dist_eq, abs_of_pos (φ n).rOut_pos] using hN n hn
          have hsub : fn n x - f x = ∫ t, (φ n).normed volume t * (f (x - t) - f x) := by
            dsimp only [fn, MeasureTheory.convolution_def]
            have hprod_int : Integrable (fun t ↦ (φ n).normed volume t * f (x - t)) volume :=
              ((φ n).integrable_normed.mul_const Mf).mono'
                (((φ n).continuous_normed (μ := volume)).mul
                  (hf_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
                (ae_of_all _ fun t ↦ by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((φ n).nonneg_normed t)]
                  exact mul_le_mul_of_nonneg_left (hMf (x - t)) ((φ n).nonneg_normed t))
            have hconv_eq : (∫ t, (ContinuousLinearMap.lsmul ℝ ℝ ((φ n).normed volume t))
                (f (x - t))) = ∫ t, (φ n).normed volume t * f (x - t) := rfl
            rw [hconv_eq]
            calc (∫ t, (φ n).normed volume t * f (x - t)) - f x
                = (∫ t, (φ n).normed volume t * f (x - t)) -
                    ∫ t, (φ n).normed volume t * f x := by
                  rw [integral_mul_const, (φ n).integral_normed, one_mul]
              _ = ∫ t, (φ n).normed volume t * (f (x - t) - f x) := by
                  rw [← integral_sub hprod_int ((φ n).integrable_normed.mul_const (f x))]
                  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
                  ring
          rw [Real.dist_eq, hsub]
          calc |∫ t, (φ n).normed volume t * (f (x - t) - f x)|
              = ‖∫ t, (φ n).normed volume t * (f (x - t) - f x)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ t, ‖(φ n).normed volume t * (f (x - t) - f x)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ t, (φ n).normed volume t * (ε / 2) := by
                refine integral_mono ?_ ((φ n).integrable_normed.mul_const (ε / 2)) fun t ↦ ?_
                · refine ((φ n).integrable_normed.mul_const (2 * Mf)).mono'
                    ((((φ n).continuous_normed (μ := volume)).mul ((hf_cont.comp
                      (continuous_const.sub continuous_id)).sub continuous_const))
                      |>.aestronglyMeasurable.norm)
                    (ae_of_all _ fun t ↦ ?_)
                  rw [norm_norm, Real.norm_eq_abs, abs_mul,
                    abs_of_nonneg ((φ n).nonneg_normed t)]
                  exact mul_le_mul_of_nonneg_left
                    ((abs_sub _ _).trans (by linarith [hMf (x - t), hMf x]))
                    ((φ n).nonneg_normed t)
                · by_cases ht : t ∈ tsupport ((φ n).normed volume)
                  · rw [(φ n).tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right] at ht
                    have hxt : dist (x - t) x < δ := by
                      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
                      exact ht.trans_lt hr
                    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((φ n).nonneg_normed t)]
                    exact mul_le_mul_of_nonneg_left (hδf hxt).le ((φ n).nonneg_normed t)
                  · have h0 : (φ n).normed volume t = 0 :=
                      (notMem_tsupport_iff_eventuallyEq.mp ht).eq_of_nhds
                    simp [h0]
            _ = (∫ t, (φ n).normed volume t) * (ε / 2) := integral_mul_const _ _
            _ = ε / 2 := by rw [(φ n).integral_normed, one_mul]
            _ < ε := half_lt_self hε
        have hu_n : ∀ n, ∫ x, fn n x • u x = 0 := fun n ↦ by
          let ψ : E → ℝ := fun x ↦ χ x * fn n x
          have hψ_smooth : ContDiff ℝ 1 ψ :=
            (hχ_smooth.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).mul (hfn_smooth n)
          have hψ_sub : tsupport ψ ⊆ V :=
            (tsupport_mul_subset_left (f := χ) (g := fn n)).trans hχ_sub
          have hψ_cpt : HasCompactSupport ψ :=
            hV_cpt.of_isClosed_subset (isClosed_tsupport _) (hψ_sub.trans subset_closure)
          have h1 := hibp_ψ ψ hψ_smooth hψ_sub v
          have h2 : ∫ x, fderiv ℝ ψ x v * ρ x + ψ x * ⟪g x, v⟫_ℝ = 0 := by
            have hint_l := integrable_smul_gradient_of_locallyIntegrable hg.1 hψ_smooth hψ_cpt
            have hint_r := integrable_smul_of_locallyIntegrable_hasCompactSupport
              hg.2.1 hψ_smooth.continuous hψ_cpt
            have hcomm := congrArg (fun w : E ↦ ⟪w, v⟫_ℝ) (hg.2.2 ψ hψ_smooth hψ_cpt)
            have hA : ⟪∫ x, ρ x • ∇ ψ x, v⟫_ℝ = ∫ x, fderiv ℝ ψ x v * ρ x := by
              rw [real_inner_comm,
                ← innerSL_apply_apply (𝕜 := ℝ) v (∫ x, ρ x • ∇ ψ x),
                ← (innerSL ℝ v).integral_comp_comm hint_l]
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              change ⟪v, ρ x • ∇ ψ x⟫_ℝ = fderiv ℝ ψ x v * ρ x
              rw [inner_smul_right, real_inner_comm, gradient,
                InnerProductSpace.toDual_symm_apply, mul_comm]
            have hB : ⟪-∫ x, ψ x • g x, v⟫_ℝ = -∫ x, ψ x * ⟪g x, v⟫_ℝ := by
              rw [inner_neg_left, real_inner_comm,
                ← innerSL_apply_apply (𝕜 := ℝ) v (∫ x, ψ x • g x),
                ← (innerSL ℝ v).integral_comp_comm hint_r]
              refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
              change ⟪v, ψ x • g x⟫_ℝ = ψ x * ⟪g x, v⟫_ℝ
              rw [inner_smul_right, real_inner_comm]
            have hint_l' : Integrable (fun x ↦ fderiv ℝ ψ x v * ρ x) volume := by
              have h := (innerSL ℝ v).integrable_comp hint_l
              refine h.congr (ae_of_all _ fun x ↦ ?_)
              change ⟪v, ρ x • ∇ ψ x⟫_ℝ = fderiv ℝ ψ x v * ρ x
              rw [inner_smul_right, real_inner_comm, gradient,
                InnerProductSpace.toDual_symm_apply, mul_comm]
            have hint_r' : Integrable (fun x ↦ ψ x * ⟪g x, v⟫_ℝ) volume := by
              have h := (innerSL ℝ v).integrable_comp hint_r
              refine h.congr (ae_of_all _ fun x ↦ ?_)
              change ⟪v, ψ x • g x⟫_ℝ = ψ x * ⟪g x, v⟫_ℝ
              rw [inner_smul_right, real_inner_comm]
            rw [integral_add hint_l' hint_r']
            linarith [hcomm, hA, hB]
          have hsub_int1 : Integrable (fun x ↦ fderiv ℝ ψ x v * ρ x + ψ x * ⟪g x, v⟫_ℝ) volume := by
            have hint_l := integrable_smul_gradient_of_locallyIntegrable hg.1 hψ_smooth hψ_cpt
            have hint_r := integrable_smul_of_locallyIntegrable_hasCompactSupport
              hg.2.1 hψ_smooth.continuous hψ_cpt
            exact ((innerSL ℝ v).integrable_comp hint_l |>.congr (ae_of_all _ fun x ↦ by
              change ⟪v, ρ x • ∇ ψ x⟫_ℝ = fderiv ℝ ψ x v * ρ x
              rw [inner_smul_right, real_inner_comm, gradient,
                InnerProductSpace.toDual_symm_apply, mul_comm])).add
              ((innerSL ℝ v).integrable_comp hint_r |>.congr (ae_of_all _ fun x ↦ by
                change ⟪v, ψ x • g x⟫_ℝ = ψ x * ⟪g x, v⟫_ℝ
                rw [inner_smul_right, real_inner_comm]))
          have hfn_u_int : Integrable (fun x ↦ fn n x * u x) volume :=
            (hu_int.norm.const_mul Mf).mono'
              ((hfn_smooth n).continuous.aestronglyMeasurable.mul hu_int.1)
              (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
                exact mul_le_mul (hfn_bound n x) le_rfl (abs_nonneg _) (by positivity))
          have hfn_u_eq : ∀ x, fn n x • u x =
              (fderiv ℝ ψ x v * ρ x + ψ x * ⟪g x, v⟫_ℝ) -
                (fderiv ℝ ψ x v * ρ x + ψ x * (if 0 < ρ x then 1 else 0) * ⟪g x, v⟫_ℝ) := by
            intro x
            dsimp only [u, ψ, smul_eq_mul]
            rcases eq_or_lt_of_le (hρ_nn x) with hx0 | hxpos
            · simp only [← hx0, lt_self_iff_false, ↓reduceIte, mul_one, mul_zero]; ring
            · simp [hxpos, hxpos.ne']
          have hsub_int2 : Integrable
              (fun x ↦ fderiv ℝ ψ x v * ρ x + ψ x * (if 0 < ρ x then 1 else 0) * ⟪g x, v⟫_ℝ)
              volume := by
            refine (hsub_int1.sub hfn_u_int).congr (ae_of_all _ fun x ↦ ?_)
            change _ - fn n x • u x = _
            rw [hfn_u_eq x]; ring
          calc ∫ x, fn n x • u x
              = ∫ x, (fderiv ℝ ψ x v * ρ x + ψ x * ⟪g x, v⟫_ℝ) -
                  (fderiv ℝ ψ x v * ρ x + ψ x * (if 0 < ρ x then 1 else 0) * ⟪g x, v⟫_ℝ) :=
                integral_congr_ae (ae_of_all _ hfn_u_eq)
            _ = (∫ x, fderiv ℝ ψ x v * ρ x + ψ x * ⟪g x, v⟫_ℝ) -
                  ∫ x, fderiv ℝ ψ x v * ρ x + ψ x * (if 0 < ρ x then 1 else 0) * ⟪g x, v⟫_ℝ :=
                integral_sub hsub_int1 hsub_int2
            _ = 0 := by rw [h1, h2, sub_self]
        have hdct_u : Tendsto (fun n ↦ ∫ x, fn n x • u x) atTop (𝓝 (∫ x, f x • u x)) := by
          refine tendsto_integral_of_dominated_convergence (fun x ↦ Mf * ‖u x‖)
            (fun n ↦ ((hfn_smooth n).continuous.aestronglyMeasurable.smul hu_int.1))
            (hu_int.norm.const_mul Mf)
            (fun n ↦ ae_of_all _ fun x ↦ ?_)
            (ae_of_all _ fun x ↦ (hfn_tend x).smul_const (u x))
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hfn_bound n x) (norm_nonneg _)
        refine tendsto_nhds_unique hdct_u ?_
        simp_rw [hu_n]; exact tendsto_const_nhds
      have hu_ball : ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : E) R),
          ρ x = 0 → ⟪g x, v⟫_ℝ = 0 := by
        filter_upwards [ae_restrict_of_ae hu_zero,
          ae_restrict_mem (μ := volume) measurableSet_closedBall]
          with x hx hmem hρ0
        have hχx : χ x = 1 := hχ_one hmem
        have hx0 : u x = 0 := hx
        dsimp only [u] at hx0
        simpa [hχx, hρ0] using hx0
      exact hu_ball
    have h_basis : ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : E) R),
        ∀ i : Fin d, ρ x = 0 → ⟪g x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 0 :=
      ae_all_iff.mpr fun i ↦ h_ae_ball (EuclideanSpace.single i (1 : ℝ))
    refine h_basis.mono fun x hx hρ0 ↦ ?_
    ext i
    have hi := hx i hρ0
    simpa [EuclideanSpace.inner_single_right] using hi

/-- **Stampacchia's theorem**: if `ρ ≥ 0` has weak gradient `g`, then `g = 0` `volume`-almost
everywhere on `{x | ρ x = 0}`. -/
theorem HasWeakGradient.ae_eq_zero_of_eq_zero {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hg : HasWeakGradient ρ g) :
    ∀ᵐ x ∂volume, ρ x = 0 → g x = 0 := by
  have huniv : (⋃ R : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, hn.le⟩
  rw [ae_iff]
  have hset : {x | ¬(ρ x = 0 → g x = 0)} =
      ⋃ R : ℕ, ({x | ¬(ρ x = 0 → g x = 0)} ∩
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
    rw [← Set.inter_iUnion, huniv, Set.inter_univ]
  rw [hset, measure_iUnion_null_iff]
  intro R
  have hR := ae_iff.mp (stampacchia_ae_ball hρ_nn hg R)
  rwa [Measure.restrict_apply' measurableSet_closedBall] at hR

/-- Relative Fisher information `I(ν | γ) = ∫ ‖∇ρ‖² / ρ dγ` when `dν = ρ dγ` with `ρ ≥ 0`
weakly differentiable and `‖∇ρ‖² / ρ` integrable with respect to `γ`, and `⊤` otherwise. -/
@[expose] def gaussianRelFisherInfo (d : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  by
    classical
    exact if h : ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ, ∃ g : EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d),
        (∀ x, 0 ≤ ρ x) ∧ HasWeakGradient ρ g ∧
          ν = (stdGaussianMeasure d).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ∧
          Integrable (fun x ↦ ‖g x‖ ^ 2 / ρ x) (stdGaussianMeasure d)
      then ENNReal.ofReal
        (∫ x, ‖h.choose_spec.choose x‖ ^ 2 / h.choose x ∂(stdGaussianMeasure d))
      else ⊤

/-- Definitional unfolding of `gaussianRelFisherInfo`. -/
theorem gaussianRelFisherInfo_def (d : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    gaussianRelFisherInfo d ν =
      by
        classical
        exact if h : ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ, ∃ g : EuclideanSpace ℝ (Fin d) →
              EuclideanSpace ℝ (Fin d),
            (∀ x, 0 ≤ ρ x) ∧ HasWeakGradient ρ g ∧
              ν = (stdGaussianMeasure d).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ∧
              Integrable (fun x ↦ ‖g x‖ ^ 2 / ρ x) (stdGaussianMeasure d)
          then ENNReal.ofReal
            (∫ x, ‖h.choose_spec.choose x‖ ^ 2 / h.choose x ∂(stdGaussianMeasure d))
          else ⊤ := rfl

private lemma ae_volume_eq_of_withDensity_stdGaussianMeasure_eq {d : ℕ}
    {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h1_nn : ∀ x, 0 ≤ ρ₁ x) (h1_meas : AEMeasurable ρ₁ (stdGaussianMeasure d))
    (h2_nn : ∀ x, 0 ≤ ρ₂ x) (h2_meas : AEMeasurable ρ₂ (stdGaussianMeasure d))
    (heq : (stdGaussianMeasure d).withDensity (fun x ↦ ENNReal.ofReal (ρ₁ x)) =
      (stdGaussianMeasure d).withDensity (fun x ↦ ENNReal.ofReal (ρ₂ x))) :
    ρ₁ =ᵐ[volume] ρ₂ := by
  have hae_γ := (withDensity_eq_iff_of_sigmaFinite h1_meas.ennreal_ofReal
    h2_meas.ennreal_ofReal).mp heq
  have hae_γ' : ρ₁ =ᵐ[stdGaussianMeasure d] ρ₂ := hae_γ.mono fun x hx ↦
    (ENNReal.ofReal_eq_ofReal_iff (h1_nn x) (h2_nn x)).mp hx
  exact (volume_absolutelyContinuous_stdGaussianMeasure d).ae_le hae_γ'

/-- Closed-form evaluation of `gaussianRelFisherInfo` for any measure given by a weakly
differentiable density `ρ` with weak gradient `g` with respect to `stdGaussianMeasure d`. -/
theorem gaussianRelFisherInfo_withDensity_of_hasWeakGradient {d : ℕ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hg : HasWeakGradient ρ g)
    (hint : Integrable (fun x ↦ ‖g x‖ ^ 2 / ρ x) (stdGaussianMeasure d)) :
    gaussianRelFisherInfo d
        ((stdGaussianMeasure d).withDensity fun x ↦ ENNReal.ofReal (ρ x)) =
      ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 / ρ x ∂(stdGaussianMeasure d)) := by
  classical
  have hex : ∃ ρ' : EuclideanSpace ℝ (Fin d) → ℝ, ∃ g' : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d),
      (∀ x, 0 ≤ ρ' x) ∧ HasWeakGradient ρ' g' ∧
        (stdGaussianMeasure d).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) =
          (stdGaussianMeasure d).withDensity (fun x ↦ ENNReal.ofReal (ρ' x)) ∧
        Integrable (fun x ↦ ‖g' x‖ ^ 2 / ρ' x) (stdGaussianMeasure d) :=
    ⟨ρ, g, hρ_nn, hg, rfl, hint⟩
  simp only [gaussianRelFisherInfo_def, hex, ↓reduceDIte]
  obtain ⟨h1_nn, h1_wg, h1_eq, _⟩ := hex.choose_spec.choose_spec
  have hae_ρ : hex.choose =ᵐ[volume] ρ :=
    ae_volume_eq_of_withDensity_stdGaussianMeasure_eq h1_nn
      (h1_wg.1.aestronglyMeasurable.aemeasurable.mono_ac
        (stdGaussianMeasure_absolutelyContinuous_volume d))
      hρ_nn
      (hg.1.aestronglyMeasurable.aemeasurable.mono_ac
        (stdGaussianMeasure_absolutelyContinuous_volume d))
      h1_eq.symm
  have h1_wg' : HasWeakGradient ρ hex.choose_spec.choose :=
    h1_wg.congr_ae hae_ρ EventuallyEq.rfl
  have hae_g : hex.choose_spec.choose =ᵐ[volume] g := h1_wg'.ae_eq hg
  have hae_ρ_γ : hex.choose =ᵐ[stdGaussianMeasure d] ρ :=
    (stdGaussianMeasure_absolutelyContinuous_volume d).ae_le hae_ρ
  have hae_g_γ : hex.choose_spec.choose =ᵐ[stdGaussianMeasure d] g :=
    (stdGaussianMeasure_absolutelyContinuous_volume d).ae_le hae_g
  congr 1
  exact integral_congr_ae (hae_ρ_γ.mp (hae_g_γ.mono fun x hgx hρx ↦ by dsimp only; rw [hgx, hρx]))

/-- Closed-form evaluation of `gaussianRelFisherInfo` for any measure given by a differentiable
density `ρ` with respect to `stdGaussianMeasure d`. -/
theorem gaussianRelFisherInfo_withDensity {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_diff : Differentiable ℝ ρ)
    (hρ_int : Integrable (fun x ↦ ‖fderiv ℝ ρ x‖ ^ 2 / ρ x) (stdGaussianMeasure d)) :
    gaussianRelFisherInfo d
        ((stdGaussianMeasure d).withDensity fun x ↦ ENNReal.ofReal (ρ x)) =
      ENNReal.ofReal (∫ x, ‖fderiv ℝ ρ x‖ ^ 2 / ρ x ∂(stdGaussianMeasure d)) := by
  have hwg := HasWeakGradient.of_differentiable hρ_nn hρ_diff hρ_int
  have hnorm : (fun x ↦ ‖∇ ρ x‖ ^ 2 / ρ x) = fun x ↦ ‖fderiv ℝ ρ x‖ ^ 2 / ρ x := by
    ext x; rw [gradient, LinearIsometryEquiv.norm_map]
  rw [gaussianRelFisherInfo_withDensity_of_hasWeakGradient hρ_nn hwg (hnorm ▸ hρ_int), hnorm]

/-- The standard Gaussian measure has zero relative Fisher information with respect to itself. -/
@[simp]
theorem gaussianRelFisherInfo_stdGaussianMeasure (d : ℕ) :
    gaussianRelFisherInfo d (stdGaussianMeasure d) = 0 := by
  have hdens : stdGaussianMeasure d =
      (stdGaussianMeasure d).withDensity (fun _ ↦ ENNReal.ofReal 1) := by simp
  rw [hdens, gaussianRelFisherInfo_withDensity (fun _ ↦ zero_le_one)
    (differentiable_const (1 : ℝ)) (by simp)]
  simp

end Papers.arxiv_2312_01368
