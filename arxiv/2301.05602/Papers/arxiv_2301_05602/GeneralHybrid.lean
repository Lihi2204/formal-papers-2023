module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, Fabián Ramírez, Emilio
   Porcu, "Hybrid Parametric Classes of Isotropic Covariance Functions for Spatial Random
   Fields", arXiv:2301.05602, https://arxiv.org/abs/2301.05602. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05602.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Bochner.Gaussian.Basic

/-!
# General Hybrid Parametric Covariance Constructions

This module formalizes Section 3.1 (`\label{expresion10}`, lines 271–306) of Alegría, Ramírez,
and Porcu
(`arXiv:2301.05602`):

1. **Piecewise mixing density & Hybrid Gaussian mixture**: `hybridMixingDensity`,
`hybridGaussianProfile`,
   `hybridGaussianKernel`, reduction to `gaussianMixtureProfile`, continuity, all-dimension
   positive definiteness, Schoenberg Laplace representation, the local/global regularity
   separation (`isMeanSquareDifferentiable_hybridGaussian_iff`), and exponential tail dominance by
   `g₁` (`abs_hybridGaussianTail_le`, `tendsto_pow_mul_hybridGaussianProfile_sub_head`).
2. **General hybrid kernel construction**: `hybridGeneralKernel`,
   dominated-convergence continuity, sufficiency for `d ≤ min d₁' d₂'`, and an explicit `ℝ²`
   counterexample refuting necessity in the line-292 equivalence claim.
3. **Bridge and superposition limits**: diagonal limits `ξ → 0+` and
   `ξ → ∞`, overlap decomposition for `ξ₂ < ξ₁`, and maximal superposition limit.

## Source correspondence & errata

* `ARP2022-updated.tex`, Section 3.1, lines 271–306.
* **Erratum (line 292)**: The paper claims that if `ϕᵢ` is valid in `ℝ^d` for `d ≤ dᵢ'`
  (`i = 1, 2`), then `hybridGeneralKernel` is valid in `ℝ^d` *if and only if* `d ≤ min(d₁', d₂')`.
  Sufficiency holds unconditionally (`isPositiveDefiniteSub_hybridGeneralKernel_euclidean`), whereas
  necessity fails at `d = 2 > min 1 4` (`not_hybridGeneralKernel_pd_iff_min_dim`).
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder FourierTransform InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2301_05602

/-! ### 1. Piecewise Mixing Density and Hybrid Gaussian Mixture -/

section HybridGaussianMixture

/-- Piecewise mixing density `g̃(u) = ω₁ g₁(u) 1_{[0, ξ₁)}(u) + ω₂ g₂(u) 1_{[ξ₂, ∞)}(u)`. -/
def hybridMixingDensity (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (g₁ g₂ : ℝ → ℝ) (u : ℝ) : ℝ :=
  (if u ∈ Ico 0 ξ₁ then ω₁ * g₁ u else 0) + (if u ∈ Ici ξ₂ then ω₂ * g₂ u else 0)

/-- Definitional expansion of `hybridMixingDensity`. -/
theorem hybridMixingDensity_def (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (g₁ g₂ : ℝ → ℝ) (u : ℝ) :
    hybridMixingDensity ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ u =
      (if u ∈ Ico 0 ξ₁ then ω₁ * g₁ u else 0) + (if u ∈ Ici ξ₂ then ω₂ * g₂ u else 0) := by rfl

/-- Pointwise nonnegativity of `hybridMixingDensity`. -/
theorem hybridMixingDensity_nonneg {ω₁ ω₂ ξ₁ ξ₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hg₁ : ∀ u ∈ Ico 0 ξ₁, 0 ≤ g₁ u)
    (hg₂ : ∀ u ∈ Ici ξ₂, 0 ≤ g₂ u) (u : ℝ) :
    0 ≤ hybridMixingDensity ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ u :=
  add_nonneg (by split_ifs with h <;> [exact mul_nonneg hω₁ (hg₁ u h); exact le_rfl])
    (by split_ifs with h <;> [exact mul_nonneg hω₂ (hg₂ u h); exact le_rfl])

private def hybridMixingCore (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (g₁ g₂ : ℝ → ℝ) (u : ℝ) : ℝ :=
  (if u ∈ Ioc 0 ξ₁ then ω₁ * g₁ u else 0) + (if u ∈ Ioi ξ₂ then ω₂ * g₂ u else 0)

/-- Almost-everywhere agreement on `(0, ∞)` between `hybridMixingDensity` and its `(0, ξ₁]`,
`(ξ₂, ∞)` core. -/
theorem hybridMixingDensity_ae_eq_Ioc_Ioi (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (g₁ g₂ : ℝ → ℝ) :
    hybridMixingDensity ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ =ᵐ[volume.restrict (Ioi 0)]
      fun u ↦ (if u ∈ Ioc 0 ξ₁ then ω₁ * g₁ u else 0) +
        (if u ∈ Ioi ξ₂ then ω₂ * g₂ u else 0) := by
  have hne : ∀ c : ℝ, ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), u ≠ c := fun c ↦
    ae_iff.mpr (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (by simp)) bot_le)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hne ξ₁, hne ξ₂] with u hu0 h1 h2
  have hc1 : (u ∈ Ico 0 ξ₁) ↔ (u ∈ Ioc 0 ξ₁) :=
    ⟨fun h ↦ ⟨hu0, h.2.le⟩, fun h ↦ ⟨hu0.le, lt_of_le_of_ne h.2 h1⟩⟩
  have hc2 : (u ∈ Ici ξ₂) ↔ (u ∈ Ioi ξ₂) :=
    ⟨fun h ↦ lt_of_le_of_ne h h2.symm, fun h ↦ h.le⟩
  simp [hybridMixingDensity_def, hc1, hc2]

private lemma integrableOn_indicator_of_subset {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Ioi 0) {f : ℝ → ℝ} (hf : IntegrableOn f s) :
    IntegrableOn (s.indicator f) (Ioi 0) := by
  rw [IntegrableOn, integrable_indicator_iff hs]
  simpa [IntegrableOn, Measure.restrict_restrict hs, inter_eq_left.mpr hsub] using hf

private lemma integrableOn_ite_of_subset {s : Set ℝ} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) (hsub : s ⊆ Ioi 0) {f : ℝ → ℝ} (hf : IntegrableOn f s) :
    IntegrableOn (fun u ↦ if u ∈ s then f u else 0) (Ioi 0) := by
  simpa only [← Set.indicator_apply] using integrableOn_indicator_of_subset hs hsub hf

private lemma hybridMixingCore_nonneg {ω₁ ω₂ ξ₁ ξ₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hg₁ : ∀ u ∈ Ioc 0 ξ₁, 0 ≤ g₁ u)
    (hg₂ : ∀ u ∈ Ioi ξ₂, 0 ≤ g₂ u) (u : ℝ) :
    0 ≤ hybridMixingCore ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ u :=
  add_nonneg (by split_ifs with h <;> [exact mul_nonneg hω₁ (hg₁ u h); exact le_rfl])
    (by split_ifs with h <;> [exact mul_nonneg hω₂ (hg₂ u h); exact le_rfl])

private lemma integrableOn_hybridMixingCore (ω₁ ω₂ : ℝ) {ξ₁ ξ₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hξ₂ : 0 ≤ ξ₂) (hg₁ : IntegrableOn g₁ (Ioc 0 ξ₁)) (hg₂ : IntegrableOn g₂ (Ioi ξ₂)) :
    IntegrableOn (hybridMixingCore ω₁ ω₂ ξ₁ ξ₂ g₁ g₂) (Ioi 0) :=
  (integrableOn_ite_of_subset measurableSet_Ioc Ioc_subset_Ioi_self (hg₁.const_mul ω₁)).add
    (integrableOn_ite_of_subset measurableSet_Ioi (Ioi_subset_Ioi hξ₂) (hg₂.const_mul ω₂))

/-- Hybrid mixing density is integrable on `(0, ∞)` when `g₁` is integrable on `(0, ξ₁]` and
`g₂` is integrable on `(ξ₂, ∞)`. -/
theorem integrableOn_hybridMixingDensity_Ioi {ω₁ ω₂ ξ₁ ξ₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hξ₂ : 0 ≤ ξ₂) (hg₁ : IntegrableOn g₁ (Ioc 0 ξ₁)) (hg₂ : IntegrableOn g₂ (Ioi ξ₂)) :
    IntegrableOn (hybridMixingDensity ω₁ ω₂ ξ₁ ξ₂ g₁ g₂) (Ioi 0) :=
  (integrableOn_hybridMixingCore ω₁ ω₂ hξ₂ hg₁ hg₂).congr
    (hybridMixingDensity_ae_eq_Ioc_Ioi ω₁ ω₂ ξ₁ ξ₂ g₁ g₂).symm

/-- Radial hybrid Gaussian scale-mixture covariance profile. -/
def hybridGaussianProfile (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (g₁ g₂ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ω₁ * (∫ u in Ioc 0 ξ₁, Real.exp (-u * r ^ 2) * g₁ u) +
    ω₂ * (∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) * g₂ u)

/-- Definitional expansion of `hybridGaussianProfile`. -/
theorem hybridGaussianProfile_def (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (g₁ g₂ : ℝ → ℝ) (r : ℝ) :
    hybridGaussianProfile ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ r =
      ω₁ * (∫ u in Ioc 0 ξ₁, Real.exp (-u * r ^ 2) * g₁ u) +
        ω₂ * (∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) * g₂ u) := by rfl

/-- Symmetry of `hybridGaussianProfile`. -/
@[simp, grind =]
theorem hybridGaussianProfile_neg (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (g₁ g₂ : ℝ → ℝ) (r : ℝ) :
    hybridGaussianProfile ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ (-r) =
      hybridGaussianProfile ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ r := by simp [hybridGaussianProfile_def]

/-- Isotropic hybrid Gaussian scale-mixture covariance kernel on a normed additive group `E`. -/
def hybridGaussianKernel {E : Type*} [NormedAddCommGroup E] (ω₁ ω₂ ξ₁ ξ₂ : ℝ)
    (g₁ g₂ : ℝ → ℝ) (h : E) : ℝ :=
  hybridGaussianProfile ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ ‖h‖

/-- Definitional expansion of `hybridGaussianKernel`. -/
theorem hybridGaussianKernel_def {E : Type*} [NormedAddCommGroup E] (ω₁ ω₂ ξ₁ ξ₂ : ℝ)
    (g₁ g₂ : ℝ → ℝ) (h : E) :
    hybridGaussianKernel ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ h =
      ω₁ * (∫ u in Ioc 0 ξ₁, Real.exp (-u * ‖h‖ ^ 2) * g₁ u) +
        ω₂ * (∫ u in Ioi ξ₂, Real.exp (-u * ‖h‖ ^ 2) * g₂ u) := by rfl

/-- Identification of `hybridGaussianKernel` with `hybridGaussianProfile` at `‖h‖`. -/
@[simp, grind =]
theorem hybridGaussianKernel_eq_profile {E : Type*} [NormedAddCommGroup E] (ω₁ ω₂ ξ₁ ξ₂ : ℝ)
    (g₁ g₂ : ℝ → ℝ) (h : E) :
    hybridGaussianKernel ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ h =
      hybridGaussianProfile ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ ‖h‖ := by rfl

/-- Symmetry of `hybridGaussianKernel`. -/
theorem hybridGaussianKernel_neg {E : Type*} [NormedAddCommGroup E] (ω₁ ω₂ ξ₁ ξ₂ : ℝ)
    (g₁ g₂ : ℝ → ℝ) (h : E) :
    hybridGaussianKernel ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ (-h) =
      hybridGaussianKernel ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ h := by simp [hybridGaussianKernel_eq_profile]

private lemma integrableOn_exp_neg_mul {s : Set ℝ} (hs : MeasurableSet s)
    (hs_nn : ∀ u ∈ s, 0 ≤ u) {g : ℝ → ℝ} (hg : IntegrableOn g s) (r : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (-u * r ^ 2) * g u) s :=
  hg.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable)
    (ae_restrict_of_forall_mem hs fun u hu ↦ by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hs_nn u hu, sq_nonneg r])))

private lemma hybridGaussianProfile_eq_gaussianMixtureCore {ω₁ ω₂ ξ₁ ξ₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hξ₂ : 0 ≤ ξ₂) (hg₁ : IntegrableOn g₁ (Ioc 0 ξ₁)) (hg₂ : IntegrableOn g₂ (Ioi ξ₂))
    (r : ℝ) :
    hybridGaussianProfile ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ r =
      gaussianMixtureProfile (hybridMixingCore ω₁ ω₂ ξ₁ ξ₂ g₁ g₂) r := by
  rw [gaussianMixtureProfile_def, hybridGaussianProfile_def]
  have hae : (fun u ↦ Real.exp (-u * r ^ 2) * hybridMixingCore ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ u) =
      fun u ↦ (Ioc 0 ξ₁).indicator (fun v ↦ ω₁ * (Real.exp (-v * r ^ 2) * g₁ v)) u +
        (Ioi ξ₂).indicator (fun v ↦ ω₂ * (Real.exp (-v * r ^ 2) * g₂ v)) u := by
    ext u; simp only [hybridMixingCore, Set.indicator_apply]; split_ifs <;> ring
  have h1 := (integrableOn_exp_neg_mul measurableSet_Ioc (fun _ h ↦ h.1.le) hg₁ r).const_mul ω₁
  have h2 := (integrableOn_exp_neg_mul measurableSet_Ioi
    (fun _ h ↦ hξ₂.trans h.le) hg₂ r).const_mul ω₂
  rw [integral_congr_ae (ae_of_all _ (congrFun hae)),
    MeasureTheory.integral_add
      (integrableOn_indicator_of_subset measurableSet_Ioc Ioc_subset_Ioi_self h1)
      (integrableOn_indicator_of_subset measurableSet_Ioi (Ioi_subset_Ioi hξ₂) h2),
    setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr Ioc_subset_Ioi_self, inter_eq_right.mpr (Ioi_subset_Ioi hξ₂),
    integral_const_mul, integral_const_mul]

/-- The hybrid Gaussian profile equals the Gaussian scale-mixture profile of
`hybridMixingDensity`. -/
theorem hybridGaussianProfile_eq_gaussianMixtureProfile {ω₁ ω₂ ξ₁ ξ₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hξ₂ : 0 ≤ ξ₂) (hg₁ : IntegrableOn g₁ (Ioc 0 ξ₁)) (hg₂ : IntegrableOn g₂ (Ioi ξ₂))
    (r : ℝ) :
    hybridGaussianProfile ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ r =
      gaussianMixtureProfile (hybridMixingDensity ω₁ ω₂ ξ₁ ξ₂ g₁ g₂) r := by
  rw [hybridGaussianProfile_eq_gaussianMixtureCore hξ₂ hg₁ hg₂ r,
    gaussianMixtureProfile_def, gaussianMixtureProfile_def]
  refine integral_congr_ae ?_
  filter_upwards [hybridMixingDensity_ae_eq_Ioc_Ioi ω₁ ω₂ ξ₁ ξ₂ g₁ g₂] with u hu
  rw [hybridMixingCore, ← hu]

/-- The hybrid Gaussian kernel equals the Gaussian scale-mixture kernel of
`hybridMixingDensity`. -/
theorem hybridGaussianKernel_eq_gaussianMixtureKernel {E : Type*} [NormedAddCommGroup E]
    {ω₁ ω₂ ξ₁ ξ₂ : ℝ} {g₁ g₂ : ℝ → ℝ} (hξ₂ : 0 ≤ ξ₂) (hg₁ : IntegrableOn g₁ (Ioc 0 ξ₁))
    (hg₂ : IntegrableOn g₂ (Ioi ξ₂)) (h : E) :
    hybridGaussianKernel ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ h =
      gaussianMixtureKernel (hybridMixingDensity ω₁ ω₂ ξ₁ ξ₂ g₁ g₂) h := by
  rw [hybridGaussianKernel_eq_profile, gaussianMixtureKernel_eq_profile,
    hybridGaussianProfile_eq_gaussianMixtureProfile hξ₂ hg₁ hg₂]

/-- Continuity of `hybridGaussianProfile` under integrability on `(0, ξ₁]` and `(ξ₂, ∞)`. -/
theorem continuous_hybridGaussianProfile {ω₁ ω₂ ξ₁ ξ₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hξ₂ : 0 ≤ ξ₂) (hg₁ : IntegrableOn g₁ (Ioc 0 ξ₁)) (hg₂ : IntegrableOn g₂ (Ioi ξ₂)) :
    Continuous (hybridGaussianProfile ω₁ ω₂ ξ₁ ξ₂ g₁ g₂) := by
  rw [show hybridGaussianProfile ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ =
      gaussianMixtureProfile (hybridMixingDensity ω₁ ω₂ ξ₁ ξ₂ g₁ g₂) from
    funext (hybridGaussianProfile_eq_gaussianMixtureProfile hξ₂ hg₁ hg₂)]
  exact continuous_gaussianMixtureProfile (integrableOn_hybridMixingDensity_Ioi hξ₂ hg₁ hg₂)

/-- Continuity of `hybridGaussianKernel` on any real normed group `E`. -/
theorem continuous_hybridGaussianKernel {E : Type*} [NormedAddCommGroup E]
    {ω₁ ω₂ ξ₁ ξ₂ : ℝ} {g₁ g₂ : ℝ → ℝ} (hξ₂ : 0 ≤ ξ₂)
    (hg₁ : IntegrableOn g₁ (Ioc 0 ξ₁)) (hg₂ : IntegrableOn g₂ (Ioi ξ₂)) :
    Continuous (hybridGaussianKernel ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ : E → ℝ) :=
  (continuous_hybridGaussianProfile hξ₂ hg₁ hg₂).comp continuous_norm

/-- Any bounded continuous function on `[0, ξ₁)` is integrable on `(0, ξ₁]`. -/
theorem integrableOn_Ioc_of_continuousOn_bounded {ξ₁ M : ℝ} {g₁ : ℝ → ℝ}
    (hg₁_cont : ContinuousOn g₁ (Ico 0 ξ₁)) (hg₁_bdd : ∀ u ∈ Ico 0 ξ₁, |g₁ u| ≤ M) :
    IntegrableOn g₁ (Ioc 0 ξ₁) := by
  have hsub : Ioo 0 ξ₁ ⊆ Ico 0 ξ₁ := fun _ hu ↦ ⟨hu.1.le, hu.2⟩
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) ξ₁)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  refine IntegrableOn.congr_set_ae ?_ Ioo_ae_eq_Ioc.symm
  refine (integrable_const M).mono' ((hg₁_cont.mono hsub).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs]; exact hg₁_bdd u (hsub hu)

/-- Continuity of `hybridGaussianKernel` when `g₁` is continuous and bounded on `[0, ξ₁)` and
`g₂` is integrable on `(ξ₂, ∞)`. -/
theorem continuous_hybridGaussianKernel_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {ω₁ ω₂ ξ₁ ξ₂ M : ℝ} {g₁ g₂ : ℝ → ℝ} (hξ₂ : 0 ≤ ξ₂)
    (hg₁_cont : ContinuousOn g₁ (Ico 0 ξ₁)) (hg₁_bdd : ∀ u ∈ Ico 0 ξ₁, |g₁ u| ≤ M)
    (hg₂ : IntegrableOn g₂ (Ioi ξ₂)) :
    Continuous (hybridGaussianKernel ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ : E → ℝ) :=
  continuous_hybridGaussianKernel hξ₂
    (integrableOn_Ioc_of_continuousOn_bounded hg₁_cont hg₁_bdd) hg₂

/-- Positive definiteness (`TauCeti.IsPositiveDefiniteSub`) of `hybridGaussianKernel` on any
real inner-product space `E`. -/
theorem isPositiveDefiniteSub_hybridGaussianKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ω₁ ω₂ ξ₁ ξ₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hξ₂ : 0 ≤ ξ₂)
    (hg₁_nn : ∀ u ∈ Ioc 0 ξ₁, 0 ≤ g₁ u) (hg₂_nn : ∀ u ∈ Ioi ξ₂, 0 ≤ g₂ u)
    (hg₁_int : IntegrableOn g₁ (Ioc 0 ξ₁)) (hg₂_int : IntegrableOn g₂ (Ioi ξ₂)) :
    TauCeti.IsPositiveDefiniteSub
      (fun h : E ↦ (hybridGaussianKernel ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ h : ℂ)) := by
  have heq : (fun h : E ↦ (hybridGaussianKernel ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ h : ℂ)) =
      fun h ↦ (gaussianMixtureKernel (hybridMixingCore ω₁ ω₂ ξ₁ ξ₂ g₁ g₂) h : ℂ) := by
    ext h; rw [hybridGaussianKernel_eq_profile, gaussianMixtureKernel_eq_profile,
      hybridGaussianProfile_eq_gaussianMixtureCore hξ₂ hg₁_int hg₂_int]
  rw [heq]
  exact isPositiveDefiniteSub_gaussianMixtureKernel
    (fun u _ ↦ hybridMixingCore_nonneg hω₁ hω₂ hg₁_nn hg₂_nn u)
    (integrableOn_hybridMixingCore ω₁ ω₂ hξ₂ hg₁_int hg₂_int)

/-- Covariance-kernel validity of `hybridGaussianKernel` on any real inner-product space `E`. -/
theorem isCovarianceKernel_hybridGaussianKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ω₁ ω₂ ξ₁ ξ₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hξ₂ : 0 ≤ ξ₂)
    (hg₁_nn : ∀ u ∈ Ioc 0 ξ₁, 0 ≤ g₁ u) (hg₂_nn : ∀ u ∈ Ioi ξ₂, 0 ≤ g₂ u)
    (hg₁_int : IntegrableOn g₁ (Ioc 0 ξ₁)) (hg₂_int : IntegrableOn g₂ (Ioi ξ₂)) :
    IsCovarianceKernel (fun x y : E ↦ hybridGaussianKernel ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ (x - y)) :=
  isCovarianceKernel_radial_of_isPositiveDefiniteSub (by
    simpa [hybridGaussianKernel_eq_profile] using
      isPositiveDefiniteSub_hybridGaussianKernel (E := E) hω₁ hω₂ hξ₂ hg₁_nn hg₂_nn
        hg₁_int hg₂_int)

/-- Existence and uniqueness of the Schoenberg finite Borel measure on `ℝ≥0` representing the
hybrid Gaussian scale mixture as a Laplace transform. -/
theorem existsUnique_representsLaplace_hybridGaussian {ω₁ ω₂ ξ₁ ξ₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hξ₂ : 0 ≤ ξ₂)
    (hg₁_nn : ∀ u ∈ Ioc 0 ξ₁, 0 ≤ g₁ u) (hg₂_nn : ∀ u ∈ Ioi ξ₂, 0 ≤ g₂ u)
    (hg₁_int : IntegrableOn g₁ (Ioc 0 ξ₁)) (hg₂_int : IntegrableOn g₂ (Ioi ξ₂)) :
    ∃! μ : Measure ℝ≥0, TauCeti.RepresentsLaplace μ
      (fun t : ℝ ↦ ω₁ * (∫ u in Ioc 0 ξ₁, Real.exp (-u * t) * g₁ u) +
        ω₂ * (∫ u in Ioi ξ₂, Real.exp (-u * t) * g₂ u)) := by
  let f : ℝ → ℝ := fun t ↦ ω₁ * (∫ u in Ioc 0 ξ₁, Real.exp (-u * t) * g₁ u) +
    ω₂ * (∫ u in Ioi ξ₂, Real.exp (-u * t) * g₂ u)
  refine (schoenberg_isotropic_measure_iff f).mp fun d ↦ ?_
  have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦ f (‖x‖ ^ 2)) =
      hybridGaussianKernel ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ := rfl
  rw [hfn]
  exact ⟨continuous_hybridGaussianKernel hξ₂ hg₁_int hg₂_int,
    isPositiveDefiniteSub_hybridGaussianKernel hω₁ hω₂ hξ₂ hg₁_nn hg₂_nn hg₁_int hg₂_int⟩

/-- Bounded-interval moment finiteness: if `g₁` is integrable on `(0, ξ₁]`, then `u ^ κ * g₁ u`
is automatically integrable on `(0, ξ₁]` for every `κ : ℕ`. -/
theorem integrableOn_pow_mul_Ioc {ξ₁ : ℝ} {g₁ : ℝ → ℝ}
    (hg₁ : IntegrableOn g₁ (Ioc 0 ξ₁)) (κ : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ κ * g₁ u) (Ioc 0 ξ₁) := by
  refine (hg₁.norm.const_mul (ξ₁ ^ κ)).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg₁.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hu.1.le κ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.1.le hu.2 κ) (norm_nonneg _)

/-- **Local vs. global regularity separation**: for a stationary square-integrable field `Z` with
hybrid Gaussian mixture covariance (`0 ≤ ω₁`, `0 < ω₂`), `Z` is `κ`-times mean-square
differentiable if and only if the `κ`-th moment of `g₂` on `(ξ₂, ∞)` is finite. -/
theorem isMeanSquareDifferentiable_hybridGaussian_iff {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {Z : E → Ω → ℝ} {κ : ℕ} (hZ : ∀ x, MemLp (Z x) 2 P) {m : ℝ}
    (hm : ∀ x, ∫ ω, Z x ω ∂P = m) {ω₁ ω₂ ξ₁ ξ₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 < ω₂) (hξ₂ : 0 ≤ ξ₂)
    (hg₁_nn : ∀ u ∈ Ioc 0 ξ₁, 0 ≤ g₁ u) (hg₂_nn : ∀ u ∈ Ioi ξ₂, 0 ≤ g₂ u)
    (hg₁_int : IntegrableOn g₁ (Ioc 0 ξ₁)) (hg₂_int : IntegrableOn g₂ (Ioi ξ₂))
    (hcov : ∀ x y, cov[Z x, Z y; P] = hybridGaussianKernel ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ (x - y)) :
    IsMeanSquareDifferentiable P Z κ ↔ IntegrableOn (fun u : ℝ ↦ u ^ κ * g₂ u) (Ioi ξ₂) := by
  have hcore_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ hybridMixingCore ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ u :=
    fun u _ ↦ hybridMixingCore_nonneg hω₁ hω₂.le hg₁_nn hg₂_nn u
  have hcore_int := integrableOn_hybridMixingCore ω₁ ω₂ hξ₂ hg₁_int hg₂_int
  have hcov' : ∀ x y, cov[Z x, Z y; P] =
      gaussianMixtureKernel (hybridMixingCore ω₁ ω₂ ξ₁ ξ₂ g₁ g₂) (x - y) := fun x y ↦ by
    rw [hcov x y, hybridGaussianKernel_eq_profile, gaussianMixtureKernel_eq_profile,
      hybridGaussianProfile_eq_gaussianMixtureCore hξ₂ hg₁_int hg₂_int]
  rw [isMeanSquareDifferentiable_iff_gaussianMixture hZ hm hcore_nn hcore_int hcov']
  constructor
  · intro hmix
    have hdom : IntegrableOn (fun u : ℝ ↦ ω₂ * (u ^ κ * g₂ u)) (Ioi ξ₂) := by
      refine (hmix.mono_set (Ioi_subset_Ioi hξ₂)).norm.mono'
        (((Continuous.aestronglyMeasurable (by fun_prop)).mul
          hg₂_int.aestronglyMeasurable).const_mul ω₂) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := lt_of_le_of_lt hξ₂ hu
      have h1 : 0 ≤ (if u ∈ Ioc 0 ξ₁ then ω₁ * g₁ u else 0) := by
        split_ifs with hmem <;> [exact mul_nonneg hω₁ (hg₁_nn u hmem); exact le_rfl]
      have h2 : 0 ≤ ω₂ * (u ^ κ * g₂ u) :=
        mul_nonneg hω₂.le (mul_nonneg (pow_nonneg hu0.le κ) (hg₂_nn u hu))
      rw [Real.norm_of_nonneg h2, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu0.le κ)
        (hcore_nn u hu0)), hybridMixingCore, ite_eq_left_iff.mpr fun hn ↦ (hn hu).elim, mul_add]
      linarith [mul_nonneg (pow_nonneg hu0.le κ) h1]
    exact IntegrableOn.congr_fun (hdom.const_mul ω₂⁻¹) (fun u _ ↦ by field_simp [hω₂.ne'])
      measurableSet_Ioi
  · intro htail
    have hsplit : (fun u : ℝ ↦ u ^ κ * hybridMixingCore ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ u) =
        fun u ↦ (Ioc 0 ξ₁).indicator (fun v ↦ ω₁ * (v ^ κ * g₁ v)) u +
          (Ioi ξ₂).indicator (fun v ↦ ω₂ * (v ^ κ * g₂ v)) u := by
      ext u; simp only [hybridMixingCore, Set.indicator_apply]; split_ifs <;> ring
    rw [hsplit]
    exact (integrableOn_indicator_of_subset measurableSet_Ioc Ioc_subset_Ioi_self
      ((integrableOn_pow_mul_Ioc hg₁_int κ).const_mul ω₁)).add
      (integrableOn_indicator_of_subset measurableSet_Ioi (Ioi_subset_Ioi hξ₂)
        (htail.const_mul ω₂))

/-- Exponential bound on the `g₂`-tail contribution to `hybridGaussianProfile`. -/
theorem abs_hybridGaussianTail_le (ω₂ : ℝ) {ξ₂ : ℝ} (hξ₂ : 0 ≤ ξ₂) {g₂ : ℝ → ℝ}
    (hg₂ : IntegrableOn g₂ (Ioi ξ₂)) (r : ℝ) :
    |ω₂ * ∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) * g₂ u| ≤
      |ω₂| * Real.exp (-ξ₂ * r ^ 2) * ∫ u in Ioi ξ₂, ‖g₂ u‖ := by
  have hint := integrableOn_exp_neg_mul measurableSet_Ioi (fun _ h ↦ hξ₂.trans h.le) hg₂ r
  have hmono : ‖∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) * g₂ u‖ ≤
      Real.exp (-ξ₂ * r ^ 2) * ∫ u in Ioi ξ₂, ‖g₂ u‖ := by
    rw [← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint.norm
      (hg₂.norm.const_mul _) measurableSet_Ioi fun u hu ↦ by
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [hu.out, sq_nonneg r])) (norm_nonneg _))
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hmono) (abs_nonneg _)

/-- **Long-term dominance of `g₁`**: for `0 < ξ₂`, the difference between
`hybridGaussianProfile` and its `(0, ξ₁]` component decays faster than any power `r ^ p` as
`r → ∞`. -/
theorem tendsto_pow_mul_hybridGaussianProfile_sub_head (ω₁ ω₂ ξ₁ : ℝ) {ξ₂ : ℝ} (hξ₂ : 0 < ξ₂)
    (g₁ : ℝ → ℝ) {g₂ : ℝ → ℝ} (hg₂ : IntegrableOn g₂ (Ioi ξ₂)) (p : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ p * (hybridGaussianProfile ω₁ ω₂ ξ₁ ξ₂ g₁ g₂ r -
        ω₁ * ∫ u in Ioc 0 ξ₁, Real.exp (-u * r ^ 2) * g₁ u))
      atTop (𝓝 0) := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hξ₂)
  have h1 : Tendsto (fun r : ℝ ↦ r ^ (2 * p) * Real.exp (-ξ₂ * r ^ 2)) atTop (𝓝 0) := by
    simpa [mul_zero] using (h0.const_mul (ξ₂ ^ p)⁻¹).congr'
      (Eventually.of_forall fun r ↦ by
        simp only [Function.comp_def, mul_pow, pow_mul']; field_simp [hξ₂.ne']; ring)
  have hpow_exp : Tendsto (fun r : ℝ ↦ r ^ p * Real.exp (-ξ₂ * r ^ 2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr; positivity)
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by omega)) (Real.exp_pos _).le)
  have hC : Tendsto (fun r : ℝ ↦
      (|ω₂| * ∫ u in Ioi ξ₂, ‖g₂ u‖) * (r ^ p * Real.exp (-ξ₂ * r ^ 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow_exp.const_mul (|ω₂| * ∫ u in Ioi ξ₂, ‖g₂ u‖)
  refine squeeze_zero_norm' ?_ hC
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [hybridGaussianProfile_def, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg hr p)]
  calc r ^ p * |ω₂ * ∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) * g₂ u|
      ≤ r ^ p * (|ω₂| * Real.exp (-ξ₂ * r ^ 2) * ∫ u in Ioi ξ₂, ‖g₂ u‖) :=
        mul_le_mul_of_nonneg_left (abs_hybridGaussianTail_le ω₂ hξ₂.le hg₂ r) (pow_nonneg hr p)
    _ = (|ω₂| * ∫ u in Ioi ξ₂, ‖g₂ u‖) * (r ^ p * Real.exp (-ξ₂ * r ^ 2)) := by ring

end HybridGaussianMixture

/-! ### 2. General Hybrid Construction and Counterexample to Necessity -/

section GeneralHybridConstruction

/-- General hybrid kernel mixture with segment-dependent kernels `ϕ₁, ϕ₂`. -/
def hybridGeneralKernel {E : Type*} (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (ϕ₁ ϕ₂ : E → ℝ → ℝ)
    (g₁ g₂ : ℝ → ℝ) (h : E) : ℝ :=
  ω₁ * (∫ u in Ioc 0 ξ₁, ϕ₁ h u * g₁ u) + ω₂ * (∫ u in Ioi ξ₂, ϕ₂ h u * g₂ u)

/-- Definitional expansion of `hybridGeneralKernel`. -/
theorem hybridGeneralKernel_def {E : Type*} (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (ϕ₁ ϕ₂ : E → ℝ → ℝ)
    (g₁ g₂ : ℝ → ℝ) (h : E) :
    hybridGeneralKernel ω₁ ω₂ ξ₁ ξ₂ ϕ₁ ϕ₂ g₁ g₂ h =
      ω₁ * (∫ u in Ioc 0 ξ₁, ϕ₁ h u * g₁ u) + ω₂ * (∫ u in Ioi ξ₂, ϕ₂ h u * g₂ u) := by rfl

/-- Continuity of `hybridGeneralKernel` via dominated convergence on `(0, ξ₁]` and `(ξ₂, ∞)`. -/
theorem continuous_hybridGeneralKernel {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {ω₁ ω₂ ξ₁ ξ₂ : ℝ} {ϕ₁ ϕ₂ : E → ℝ → ℝ} {g₁ g₂ B₁ B₂ : ℝ → ℝ}
    (hm₁ : ∀ x : E, AEStronglyMeasurable (fun u : ℝ ↦ ϕ₁ x u * g₁ u) (volume.restrict (Ioc 0 ξ₁)))
    (hm₂ : ∀ x : E, AEStronglyMeasurable (fun u : ℝ ↦ ϕ₂ x u * g₂ u) (volume.restrict (Ioi ξ₂)))
    (hB₁ : IntegrableOn B₁ (Ioc 0 ξ₁)) (hB₂ : IntegrableOn B₂ (Ioi ξ₂))
    (hbound₁ : ∀ x : E, ∀ᵐ u ∂(volume.restrict (Ioc 0 ξ₁)), ‖ϕ₁ x u * g₁ u‖ ≤ B₁ u)
    (hbound₂ : ∀ x : E, ∀ᵐ u ∂(volume.restrict (Ioi ξ₂)), ‖ϕ₂ x u * g₂ u‖ ≤ B₂ u)
    (hcont₁ : ∀ᵐ u ∂(volume.restrict (Ioc 0 ξ₁)), Continuous (fun x : E ↦ ϕ₁ x u * g₁ u))
    (hcont₂ : ∀ᵐ u ∂(volume.restrict (Ioi ξ₂)), Continuous (fun x : E ↦ ϕ₂ x u * g₂ u)) :
    Continuous (hybridGeneralKernel ω₁ ω₂ ξ₁ ξ₂ ϕ₁ ϕ₂ g₁ g₂) := by
  have hc₁ := continuous_of_dominated hm₁ hbound₁ hB₁ hcont₁
  have hc₂ := continuous_of_dominated hm₂ hbound₂ hB₂ hcont₂
  rw [show hybridGeneralKernel ω₁ ω₂ ξ₁ ξ₂ ϕ₁ ϕ₂ g₁ g₂ =
      fun x : E ↦ ω₁ * (∫ u in Ioc 0 ξ₁, ϕ₁ x u * g₁ u) +
        ω₂ * (∫ u in Ioi ξ₂, ϕ₂ x u * g₂ u) from
    funext (hybridGeneralKernel_def ω₁ ω₂ ξ₁ ξ₂ ϕ₁ ϕ₂ g₁ g₂)]
  exact (hc₁.const_mul ω₁).add (hc₂.const_mul ω₂)

private lemma isPositiveDefiniteSub_setIntegral {E : Type*} [AddCommGroup E]
    {s : Set ℝ} (hs : MeasurableSet s) {ϕ : E → ℝ → ℝ} {g : ℝ → ℝ}
    (hg_nn : ∀ u ∈ s, 0 ≤ g u)
    (hpd : ∀ u ∈ s, TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (ϕ h u : ℂ)))
    (hint : ∀ h : E, IntegrableOn (fun u : ℝ ↦ ϕ h u * g u) s) :
    TauCeti.IsPositiveDefiniteSub (fun h : E ↦ ((∫ u in s, ϕ h u * g u : ℝ) : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  have hint_c : ∀ h : E, IntegrableOn (fun u : ℝ ↦ (ϕ h u : ℂ) * (g u : ℂ)) s := fun h ↦ by
    have hc : IntegrableOn (fun u : ℝ ↦ ((ϕ h u * g u : ℝ) : ℂ)) s := (hint h).ofReal
    simpa only [Complex.ofReal_mul] using hc
  have hker : ∀ h : E, ((∫ u in s, ϕ h u * g u : ℝ) : ℂ) =
      ∫ u in s, (ϕ h u : ℂ) * (g u : ℂ) := fun h ↦ by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun hs fun u _ ↦ Complex.ofReal_mul _ _
  have hint_pair : ∀ i j : Fin n, IntegrableOn
      (fun u : ℝ ↦ c i * conj (c j) * ((ϕ (v i - v j) u : ℂ) * (g u : ℂ))) s :=
    fun i j ↦ (hint_c (v i - v j)).const_mul _
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, c i * conj (c j) * ((∫ u in s, ϕ (v i - v j) u * g u : ℝ) : ℂ)) =
      ∫ u in s, ∑ j : Fin n, c i * conj (c j) * ((ϕ (v i - v j) u : ℂ) * (g u : ℂ)) :=
    fun i ↦ by
      simp_rw [hker, ← integral_const_mul]
      exact (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_pair i j).symm
  have hsum_eq : ∑ i : Fin n, ∑ j : Fin n,
        c i * conj (c j) * ((∫ u in s, ϕ (v i - v j) u * g u : ℝ) : ℂ) =
      ∫ u in s, ∑ i : Fin n, ∑ j : Fin n,
        c i * conj (c j) * ((ϕ (v i - v j) u : ℂ) * (g u : ℂ)) := by
    simp_rw [hinner]
    exact (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_pair i j).symm
  have hpt : ∀ u ∈ s, 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      c i * conj (c j) * ((ϕ (v i - v j) u : ℂ) * (g u : ℂ)) := fun u hu ↦ by
    have hq := (TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mp (hpd u hu)) n c v
    have hrew : (∑ i : Fin n, ∑ j : Fin n,
          c i * conj (c j) * ((ϕ (v i - v j) u : ℂ) * (g u : ℂ))) =
        (∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * (ϕ (v i - v j) u : ℂ)) * (g u : ℂ) := by
      simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    exact mul_nonneg hq (Complex.nonneg_iff.mpr ⟨hg_nn u hu, (Complex.ofReal_im (g u)).symm⟩)
  have hre : ∫ u in s, ∑ i : Fin n, ∑ j : Fin n,
        c i * conj (c j) * ((ϕ (v i - v j) u : ℂ) * (g u : ℂ)) =
      ((∫ u in s, (∑ i : Fin n, ∑ j : Fin n,
        c i * conj (c j) * ((ϕ (v i - v j) u : ℂ) * (g u : ℂ))).re : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun hs fun u hu ↦
      Complex.ext rfl (Complex.nonneg_iff.mp (hpt u hu)).2.symm
  rw [hsum_eq, hre]
  exact Complex.nonneg_iff.mpr
    ⟨setIntegral_nonneg hs fun u hu ↦ (Complex.nonneg_iff.mp (hpt u hu)).1,
      (Complex.ofReal_im _).symm⟩

private lemma isCovarianceKernel_of_isPositiveDefiniteSub_real {E : Type*} [AddCommGroup E]
    {K : E → ℝ} (hpd : TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (K h : ℂ))) :
    IsCovarianceKernel (fun x y : E ↦ K (x - y)) := by
  rw [isCovarianceKernel_iff]; intro I
  have hpsd : (Matrix.of fun i j : I ↦ (K (i.1 - j.1) : ℂ)).PosSemidef :=
    hpd.posSemidef.submatrix (fun i : I ↦ i.1)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    have hij := hpsd.isHermitian.apply j i
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
      Complex.conj_ofReal] at hij ⊢
    exact Complex.ofReal_injective hij.symm
  · have hnn := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (fun i : I ↦ (v i : ℂ)))).1
    have hre : (star (fun i : I ↦ (v i : ℂ)) ⬝ᵥ
        ((Matrix.of fun i j : I ↦ (K (i.1 - j.1) : ℂ)).mulVec (fun i : I ↦ (v i : ℂ)))).re =
        star v ⬝ᵥ ((Matrix.of fun i j : I ↦ K (i.1 - j.1)).mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
        Complex.conj_ofReal, star_trivial, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        Complex.ofReal_re]
    linarith

/-- Positive definiteness (`TauCeti.IsPositiveDefiniteSub`) of `hybridGeneralKernel` on any
additive commutative group `E` when both segment kernels are positive definite. -/
theorem isPositiveDefiniteSub_hybridGeneralKernel {E : Type*} [AddCommGroup E]
    {ω₁ ω₂ ξ₁ ξ₂ : ℝ} {ϕ₁ ϕ₂ : E → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ}
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (hg₁_nn : ∀ u ∈ Ioc 0 ξ₁, 0 ≤ g₁ u) (hg₂_nn : ∀ u ∈ Ioi ξ₂, 0 ≤ g₂ u)
    (hpd₁ : ∀ u ∈ Ioc 0 ξ₁, TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (ϕ₁ h u : ℂ)))
    (hpd₂ : ∀ u ∈ Ioi ξ₂, TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (ϕ₂ h u : ℂ)))
    (hint₁ : ∀ h : E, IntegrableOn (fun u : ℝ ↦ ϕ₁ h u * g₁ u) (Ioc 0 ξ₁))
    (hint₂ : ∀ h : E, IntegrableOn (fun u : ℝ ↦ ϕ₂ h u * g₂ u) (Ioi ξ₂)) :
    TauCeti.IsPositiveDefiniteSub
      (fun h : E ↦ (hybridGeneralKernel ω₁ ω₂ ξ₁ ξ₂ ϕ₁ ϕ₂ g₁ g₂ h : ℂ)) := by
  have hp₁ := (isPositiveDefiniteSub_setIntegral measurableSet_Ioc hg₁_nn hpd₁ hint₁).const_mul
    (Complex.nonneg_iff.mpr ⟨hω₁, (Complex.ofReal_im ω₁).symm⟩)
  have hp₂ := (isPositiveDefiniteSub_setIntegral measurableSet_Ioi hg₂_nn hpd₂ hint₂).const_mul
    (Complex.nonneg_iff.mpr ⟨hω₂, (Complex.ofReal_im ω₂).symm⟩)
  simpa [hybridGeneralKernel_def, Complex.ofReal_add, Complex.ofReal_mul] using hp₁.add hp₂

/-- Covariance-kernel validity of `hybridGeneralKernel` on any additive commutative group `E`. -/
theorem isCovarianceKernel_hybridGeneralKernel {E : Type*} [AddCommGroup E]
    {ω₁ ω₂ ξ₁ ξ₂ : ℝ} {ϕ₁ ϕ₂ : E → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ}
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (hg₁_nn : ∀ u ∈ Ioc 0 ξ₁, 0 ≤ g₁ u) (hg₂_nn : ∀ u ∈ Ioi ξ₂, 0 ≤ g₂ u)
    (hpd₁ : ∀ u ∈ Ioc 0 ξ₁, TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (ϕ₁ h u : ℂ)))
    (hpd₂ : ∀ u ∈ Ioi ξ₂, TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (ϕ₂ h u : ℂ)))
    (hint₁ : ∀ h : E, IntegrableOn (fun u : ℝ ↦ ϕ₁ h u * g₁ u) (Ioc 0 ξ₁))
    (hint₂ : ∀ h : E, IntegrableOn (fun u : ℝ ↦ ϕ₂ h u * g₂ u) (Ioi ξ₂)) :
    IsCovarianceKernel
      (fun x y : E ↦ hybridGeneralKernel ω₁ ω₂ ξ₁ ξ₂ ϕ₁ ϕ₂ g₁ g₂ (x - y)) :=
  isCovarianceKernel_of_isPositiveDefiniteSub_real
    (isPositiveDefiniteSub_hybridGeneralKernel hω₁ hω₂ hg₁_nn hg₂_nn hpd₁ hpd₂ hint₁ hint₂)

/-- Euclidean sufficiency: if `ϕᵢ` is positive definite on `ℝ^d` for `d ≤ dᵢ'` (`i = 1, 2`),
then `hybridGeneralKernel` is positive definite on `ℝ^d` whenever `d ≤ min d₁' d₂'`. -/
theorem isPositiveDefiniteSub_hybridGeneralKernel_euclidean {d d₁' d₂' : ℕ}
    (hd : d ≤ min d₁' d₂') {ω₁ ω₂ ξ₁ ξ₂ : ℝ}
    {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ}
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂)
    (hg₁_nn : ∀ u ∈ Ioc 0 ξ₁, 0 ≤ g₁ u) (hg₂_nn : ∀ u ∈ Ioi ξ₂, 0 ≤ g₂ u)
    (hpd₁ : d ≤ d₁' → ∀ u ∈ Ioc 0 ξ₁,
      TauCeti.IsPositiveDefiniteSub (fun h : EuclideanSpace ℝ (Fin d) ↦ (ϕ₁ h u : ℂ)))
    (hpd₂ : d ≤ d₂' → ∀ u ∈ Ioi ξ₂,
      TauCeti.IsPositiveDefiniteSub (fun h : EuclideanSpace ℝ (Fin d) ↦ (ϕ₂ h u : ℂ)))
    (hint₁ : ∀ h, IntegrableOn (fun u : ℝ ↦ ϕ₁ h u * g₁ u) (Ioc 0 ξ₁))
    (hint₂ : ∀ h, IntegrableOn (fun u : ℝ ↦ ϕ₂ h u * g₂ u) (Ioi ξ₂)) :
    TauCeti.IsPositiveDefiniteSub
      (fun h : EuclideanSpace ℝ (Fin d) ↦
        (hybridGeneralKernel ω₁ ω₂ ξ₁ ξ₂ ϕ₁ ϕ₂ g₁ g₂ h : ℂ)) :=
  isPositiveDefiniteSub_hybridGeneralKernel hω₁ hω₂ hg₁_nn hg₂_nn
    (hpd₁ (le_trans hd (min_le_left d₁' d₂')))
    (hpd₂ (le_trans hd (min_le_right d₁' d₂'))) hint₁ hint₂

section Counterexample

/-- First counterexample segment kernel: `ϕ₁(h; u) = 2 exp(-3 u ‖h‖²) - exp(-u ‖h‖²)`. -/
def counterexamplePhi1 {E : Type*} [NormedAddCommGroup E] (h : E) (u : ℝ) : ℝ :=
  2 * Real.exp (-3 * u * ‖h‖ ^ 2) - Real.exp (-u * ‖h‖ ^ 2)

/-- Definitional expansion of `counterexamplePhi1`. -/
theorem counterexamplePhi1_def {E : Type*} [NormedAddCommGroup E] (h : E) (u : ℝ) :
    counterexamplePhi1 h u = 2 * Real.exp (-3 * u * ‖h‖ ^ 2) - Real.exp (-u * ‖h‖ ^ 2) := by rfl

/-- Normalization `counterexamplePhi1 0 u = 1`. -/
@[simp, grind =]
theorem counterexamplePhi1_zero {E : Type*} [NormedAddCommGroup E] (u : ℝ) :
    counterexamplePhi1 (0 : E) u = 1 := by simp [counterexamplePhi1_def]; norm_num

/-- Second counterexample segment kernel:
`ϕ₂(h; u) = (4/3) exp(-2 u ‖h‖²) - (1/3) exp(-u ‖h‖²)`. -/
def counterexamplePhi2 {E : Type*} [NormedAddCommGroup E] (h : E) (u : ℝ) : ℝ :=
  (4 / 3 : ℝ) * Real.exp (-2 * u * ‖h‖ ^ 2) - (1 / 3 : ℝ) * Real.exp (-u * ‖h‖ ^ 2)

/-- Definitional expansion of `counterexamplePhi2`. -/
theorem counterexamplePhi2_def {E : Type*} [NormedAddCommGroup E] (h : E) (u : ℝ) :
    counterexamplePhi2 h u =
      (4 / 3 : ℝ) * Real.exp (-2 * u * ‖h‖ ^ 2) - (1 / 3 : ℝ) * Real.exp (-u * ‖h‖ ^ 2) := by rfl

/-- Normalization `counterexamplePhi2 0 u = 1`. -/
@[simp, grind =]
theorem counterexamplePhi2_zero {E : Type*} [NormedAddCommGroup E] (u : ℝ) :
    counterexamplePhi2 (0 : E) u = 1 := by simp [counterexamplePhi2_def]; norm_num

/-- First counterexample probability density `g₁(u) = 2 u` on `[0, 1)`. -/
def counterexampleG1 (u : ℝ) : ℝ := 2 * u

/-- Definitional expansion of `counterexampleG1`. -/
theorem counterexampleG1_def (u : ℝ) : counterexampleG1 u = 2 * u := by rfl

/-- Second counterexample probability density `g₂(u) = exp(-(u - 4))` on `[4, ∞)`. -/
def counterexampleG2 (u : ℝ) : ℝ := Real.exp (-(u - 4))

/-- Definitional expansion of `counterexampleG2`. -/
theorem counterexampleG2_def (u : ℝ) : counterexampleG2 u = Real.exp (-(u - 4)) := by rfl

/-- Probability normalization `∫ u in Ioc 0 1, counterexampleG1 u = 1`. -/
theorem integral_counterexampleG1_Ioc_eq_one :
    ∫ u in Ioc (0 : ℝ) 1, counterexampleG1 u = 1 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ u ^ 2) (f' := fun u : ℝ ↦ 2 * u)
    (fun u _ ↦ (hasDerivAt_pow 2 u).congr_deriv (by simp))
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
  rw [show ∫ u in Ioc (0 : ℝ) 1, counterexampleG1 u = ∫ u in (0 : ℝ)..1, 2 * u by
    rw [intervalIntegral.integral_of_le zero_le_one]; rfl, hftc]
  norm_num

private lemma hasDerivAt_neg_exp_sub4 (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-(t - 4))) (counterexampleG2 u) u := by
  rw [counterexampleG2_def]
  exact (((hasDerivAt_id u).sub_const 4).neg.exp.neg).congr_deriv (by simp)

private lemma tendsto_neg_exp_sub4_atTop :
    Tendsto (fun t : ℝ ↦ -Real.exp (-(t - 4))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ -(t - 4)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add tendsto_const_nhds)
  simpa using (Real.tendsto_exp_atBot.comp h1).neg

/-- Integrability of `counterexampleG2` on `(4, ∞)`. -/
theorem integrableOn_counterexampleG2_Ioi : IntegrableOn counterexampleG2 (Ioi 4) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun u _ ↦ hasDerivAt_neg_exp_sub4 u)
    (fun _ _ ↦ (Real.exp_pos _).le) tendsto_neg_exp_sub4_atTop

/-- Probability normalization `∫ u in Ioi 4, counterexampleG2 u = 1`. -/
theorem integral_counterexampleG2_Ioi_eq_one :
    ∫ u in Ioi (4 : ℝ), counterexampleG2 u = 1 := by
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hasDerivAt_neg_exp_sub4 u)
    integrableOn_counterexampleG2_Ioi tendsto_neg_exp_sub4_atTop

private lemma cexp_neg_mul_sq_norm_eq_fourier {d : ℕ} {b : ℝ} (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin d)) :
    Complex.exp (-(b * ‖x‖ ^ 2 : ℝ)) =
      ∫ q : EuclideanSpace ℝ (Fin d), TauCeti.fourierAtom x q *
        (((Real.pi / b) ^ ((d : ℝ) / 2) *
          Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / b) : ℝ) : ℂ) := by
  let a : ℝ := Real.pi ^ 2 / b
  have ha : 0 < a := by positivity
  have hft := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin d))
    (b := (a : ℂ)) (by simpa using ha) x
  rw [TauCeti.fourier_eq_integral_fourierAtom_mul] at hft
  have hrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℂ) / 2 =
      (((d : ℝ) / 2 : ℝ) : ℂ) := by rw [finrank_euclideanSpace_fin]; push_cast; rfl
  have hpi_a : ((Real.pi / (a : ℂ)) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) / 2 : ℂ)) =
      (((b / Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [hrank, ← Complex.ofReal_div, ← Complex.ofReal_cpow (by positivity)]
    congr 2; dsimp [a]; field_simp [Real.pi_ne_zero, hb.ne']
  have hexp_a : Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2 / (a : ℂ)) =
      Complex.exp (-(b * ‖x‖ ^ 2 : ℝ)) := by
    congr 1; dsimp [a]; push_cast; field_simp [Real.pi_ne_zero, hb.ne']
  have hconst : (((Real.pi / b) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      (((b / Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.mul_rpow (by positivity) (by positivity),
      show (Real.pi / b) * (b / Real.pi) = 1 by field_simp [Real.pi_ne_zero, hb.ne'],
      Real.one_rpow, Complex.ofReal_one]
  have heq_integrand : (fun q : EuclideanSpace ℝ (Fin d) ↦ TauCeti.fourierAtom x q *
        (((Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / b) : ℝ) : ℂ)) =
      fun q ↦ (((Real.pi / b) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        (TauCeti.fourierAtom x q * Complex.exp (-(a : ℂ) * (‖q‖ : ℂ) ^ 2)) := by
    ext q
    rw [Complex.ofReal_mul, Complex.ofReal_exp,
      show Complex.exp ((-Real.pi ^ 2 * ‖q‖ ^ 2 / b : ℝ) : ℂ) =
        Complex.exp (-(a : ℂ) * (‖q‖ : ℂ) ^ 2) by congr 1; dsimp [a]; push_cast; ring]
    ring
  rw [heq_integrand, integral_const_mul, hft, hpi_a, hexp_a, ← mul_assoc, hconst, one_mul]

private lemma integrable_rexp_neg_sq_norm_div {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / c)) := by
  refine (TauCeti.integrable_cexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d))
    (by positivity : 0 < Real.pi ^ 2 / c)).norm.congr (ae_of_all _ fun q ↦ ?_)
  dsimp only; rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]; congr 1; ring

private lemma fourier_difference_gaussian_zero {d : ℕ} {A B a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦
        ((A * Real.exp (-a * ‖x‖ ^ 2) - B * Real.exp (-b * ‖x‖ ^ 2) : ℝ) : ℂ)) 0).re =
      A * (Real.pi / a) ^ ((d : ℝ) / 2) - B * (Real.pi / b) ^ ((d : ℝ) / 2) := by
  have hint : ∀ c : ℝ, 0 < c → Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(c : ℂ) * (‖x‖ : ℂ) ^ 2)) := fun c hc ↦ by
    simpa [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow] using
      (TauCeti.integrable_cexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) hc)
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ((A * Real.exp (-a * ‖x‖ ^ 2) - B * Real.exp (-b * ‖x‖ ^ 2) : ℝ) : ℂ)) =
      fun x ↦ (A : ℂ) * Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) -
        (B : ℂ) * Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x; simp [Complex.ofReal_exp, neg_mul]
  have hsmul : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ,
      (fun x ↦ Real.fourierChar (-inner ℝ x (0 : EuclideanSpace ℝ (Fin d))) • f x) = f :=
    fun f ↦ funext fun x ↦ by simp
  have hft_sub : 𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦
        (A : ℂ) * Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) -
          (B : ℂ) * Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2)) 0 =
      (A : ℂ) * 𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)) 0 -
      (B : ℂ) * 𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2)) 0 := by
    simp only [Real.fourier_eq, hsmul]
    rw [integral_sub ((hint a ha).const_mul (A : ℂ)) ((hint b hb).const_mul (B : ℂ)),
      integral_const_mul, integral_const_mul]
  have hrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℂ) / 2 =
      (((d : ℝ) / 2 : ℝ) : ℂ) := by rw [finrank_euclideanSpace_fin]; push_cast; rfl
  rw [hfun, hft_sub, fourier_gaussian_innerProductSpace (by simpa using ha) 0,
    fourier_gaussian_innerProductSpace (by simpa using hb) 0]
  simp only [norm_zero, hrank, ← Complex.ofReal_div,
    ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ Real.pi / a),
    ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ Real.pi / b)]
  norm_num

private lemma isPositiveDefiniteSub_diff_gaussian_iff {d : ℕ} {A B a b : ℝ}
    (hB : 0 ≤ B) (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a) :
    TauCeti.IsPositiveDefiniteSub (fun h : EuclideanSpace ℝ (Fin d) ↦
        ((A * Real.exp (-a * ‖h‖ ^ 2) - B * Real.exp (-b * ‖h‖ ^ 2) : ℝ) : ℂ)) ↔
      B * (Real.pi / b) ^ ((d : ℝ) / 2) ≤ A * (Real.pi / a) ^ ((d : ℝ) / 2) := by
  constructor
  · intro hpd
    have hcont : Continuous (fun h : EuclideanSpace ℝ (Fin d) ↦
        ((A * Real.exp (-a * ‖h‖ ^ 2) - B * Real.exp (-b * ‖h‖ ^ 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (by fun_prop)
    have hre := TauCeti.fourier_re_nonneg_of_posSemidef _ hpd.posSemidef hcont 0
    rw [fourier_difference_gaussian_zero ha hb] at hre; linarith
  · intro hcoef
    let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      A * (Real.pi / a) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / a) -
        B * (Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / b)
    have hΦ_nn : ∀ q, 0 ≤ Φ q := fun q ↦ by
      have hexp_le : Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / b) ≤
          Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / a) := by
        refine Real.exp_le_exp.mpr ?_
        have hle := mul_le_mul_of_nonneg_left ((inv_le_inv₀ ha hb).mpr hab)
          (by positivity : 0 ≤ Real.pi ^ 2 * ‖q‖ ^ 2)
        rw [div_eq_mul_inv, div_eq_mul_inv]; linarith
      have h1 := mul_le_mul_of_nonneg_left hexp_le
        (mul_nonneg hB (Real.rpow_nonneg (div_nonneg Real.pi_pos.le hb.le) ((d : ℝ) / 2)))
      have h2 := mul_le_mul_of_nonneg_right hcoef (Real.exp_pos (-Real.pi ^ 2 * ‖q‖ ^ 2 / a)).le
      dsimp [Φ]; linarith
    have hint_Φ : Integrable Φ := ((integrable_rexp_neg_sq_norm_div (d := d) ha).const_mul _).sub
      ((integrable_rexp_neg_sq_norm_div (d := d) hb).const_mul _)
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity (fun q ↦ ENNReal.ofReal (Φ q))
    have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hint_Φ.hasFiniteIntegral
    refine (TauCeti.continuous_and_isPositiveDefiniteSub_of_integral_fourierAtom_eq μ fun x ↦ ?_).2
    have hmeas : AEMeasurable (fun q ↦ ENNReal.ofReal (Φ q)) volume :=
      (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous Φ).measurable).aemeasurable
    rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hrew : (fun q : EuclideanSpace ℝ (Fin d) ↦
          (ENNReal.ofReal (Φ q)).toReal • TauCeti.fourierAtom x q) =
        fun q ↦ (A : ℂ) * (TauCeti.fourierAtom x q *
            (((Real.pi / a) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / a) : ℝ) : ℂ)) -
          (B : ℂ) * (TauCeti.fourierAtom x q *
            (((Real.pi / b) ^ ((d : ℝ) / 2) *
              Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / b) : ℝ) : ℂ)) := by
      ext q; rw [ENNReal.toReal_ofReal (hΦ_nn q), Complex.real_smul]; dsimp [Φ]; push_cast; ring
    have hint_term : ∀ C c : ℝ, 0 < c → Integrable (fun q : EuclideanSpace ℝ (Fin d) ↦
        (C : ℂ) * (TauCeti.fourierAtom x q *
          (((Real.pi / c) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / c) : ℝ) : ℂ))) :=
      fun C c hc ↦ ((integrable_rexp_neg_sq_norm_div hc).const_mul
        (|C| * (Real.pi / c) ^ ((d : ℝ) / 2))).mono'
        (((TauCeti.continuous_fourierAtom x).mul
          (Complex.continuous_ofReal.comp (by fun_prop))).const_mul (C : ℂ)).aestronglyMeasurable
        (ae_of_all _ fun q ↦ by
          rw [norm_mul, norm_mul, TauCeti.norm_fourierAtom, one_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Real.exp_pos _).le)]
          exact (le_of_eq (by ring)))
    rw [hrew, integral_sub (hint_term A a ha) (hint_term B b hb), integral_const_mul,
      integral_const_mul, ← cexp_neg_mul_sq_norm_eq_fourier ha x,
      ← cexp_neg_mul_sq_norm_eq_fourier hb x]
    simp [Complex.ofReal_exp, neg_mul]

/-- Exact dimension range for `counterexamplePhi1`: valid on `ℝ^d` iff `d ≤ 1`. -/
theorem isPositiveDefiniteSub_counterexamplePhi1_iff {u : ℝ} (hu : 0 < u) (d : ℕ) :
    TauCeti.IsPositiveDefiniteSub
      (fun h : EuclideanSpace ℝ (Fin d) ↦ (counterexamplePhi1 h u : ℂ)) ↔ d ≤ 1 := by
  have heq : (fun h : EuclideanSpace ℝ (Fin d) ↦ (counterexamplePhi1 h u : ℂ)) =
      fun h ↦ ((2 * Real.exp (-(3 * u) * ‖h‖ ^ 2) - 1 * Real.exp (-u * ‖h‖ ^ 2) : ℝ) : ℂ) := by
    ext h; simp [counterexamplePhi1_def, neg_mul]
  rw [heq, isPositiveDefiniteSub_diff_gaussian_iff zero_le_one (by positivity) hu (by linarith),
    show Real.pi / (3 * u) = (Real.pi / u) * (3 : ℝ)⁻¹ by field_simp [hu.ne'],
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num)]
  have hpos : 0 < (Real.pi / u) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  constructor
  · intro hle; by_contra hd
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    have hpow : (3 : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) / 2) :=
      (Real.rpow_one 3).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (1 : ℝ) ≤ (d : ℝ) / 2 by linarith))
    have hlt : 2 * ((3 : ℝ) ^ ((d : ℝ) / 2))⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
    nlinarith
  · intro hd
    have hd1 : (d : ℝ) ≤ 1 := by exact_mod_cast hd
    have hpow : (3 : ℝ) ^ ((d : ℝ) / 2) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (show (d : ℝ) / 2 ≤ 1 / 2 by linarith)).trans
        (by rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num)
    have hge : 1 ≤ 2 * ((3 : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    nlinarith

/-- Exact dimension range for `counterexamplePhi2`: valid on `ℝ^d` iff `d ≤ 4`. -/
theorem isPositiveDefiniteSub_counterexamplePhi2_iff {u : ℝ} (hu : 0 < u) (d : ℕ) :
    TauCeti.IsPositiveDefiniteSub
      (fun h : EuclideanSpace ℝ (Fin d) ↦ (counterexamplePhi2 h u : ℂ)) ↔ d ≤ 4 := by
  have heq : (fun h : EuclideanSpace ℝ (Fin d) ↦ (counterexamplePhi2 h u : ℂ)) =
      fun h ↦ (((4 / 3 : ℝ) * Real.exp (-(2 * u) * ‖h‖ ^ 2) -
        (1 / 3 : ℝ) * Real.exp (-u * ‖h‖ ^ 2) : ℝ) : ℂ) := by
    ext h; simp [counterexamplePhi2_def, neg_mul]
  rw [heq, isPositiveDefiniteSub_diff_gaussian_iff (by norm_num) (by positivity) hu (by linarith),
    show Real.pi / (2 * u) = (Real.pi / u) * (2 : ℝ)⁻¹ by field_simp [hu.ne'],
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num)]
  have hpos : 0 < (Real.pi / u) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  constructor
  · intro hle; by_contra hd
    have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast (by omega : 5 ≤ d)
    have hpow : (4 : ℝ) < (2 : ℝ) ^ ((d : ℝ) / 2) :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)).trans_lt
        (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (show (2 : ℝ) < (d : ℝ) / 2 by linarith))
    have hlt : (4 / 3 : ℝ) * ((2 : ℝ) ^ ((d : ℝ) / 2))⁻¹ < 1 / 3 := by
      rw [mul_inv_lt_iff₀ (by positivity)]; linarith
    nlinarith
  · intro hd
    have hd4 : (d : ℝ) ≤ 4 := by exact_mod_cast hd
    have hpow : (2 : ℝ) ^ ((d : ℝ) / 2) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (show (d : ℝ) / 2 ≤ 2 by linarith)).trans (by norm_num)
    have hge : 1 / 3 ≤ (4 / 3 : ℝ) * ((2 : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity)]; linarith
    nlinarith

private def fin2Spec (c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (u : ℝ) : ℝ :=
  if 0 < u then (Real.pi / (c * u)) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / (c * u)) else 0

private lemma fin2Spec_of_pos {c : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {u : ℝ} (hu : 0 < u) :
    fin2Spec c q u = (Real.pi / (c * u)) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / (c * u)) :=
  ite_eq_left_iff.mpr fun h ↦ (h hu).elim

private lemma measurable_fin2Spec_snd {c : ℝ} {q : EuclideanSpace ℝ (Fin 2)} :
    Measurable (fin2Spec c q) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const

private lemma fourierAtom_hybrid_gaussian_term {c : ℝ} (hc : 0 < c) {s : Set ℝ}
    (hs_meas : MeasurableSet s) (hs_pos : s ⊆ Ioi 0) {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ u ∈ s, 0 ≤ w u) (hw_int : IntegrableOn w s) :
    Measurable (fun q : EuclideanSpace ℝ (Fin 2) ↦ ∫ u in s, fin2Spec c q u * w u) ∧
      Integrable (fun q : EuclideanSpace ℝ (Fin 2) ↦ ∫ u in s, fin2Spec c q u * w u) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        ∫ q : EuclideanSpace ℝ (Fin 2), TauCeti.fourierAtom x q *
            ((∫ u in s, fin2Spec c q u * w u : ℝ) : ℂ) =
          ((∫ u in s, Real.exp (-c * u * ‖x‖ ^ 2) * w u : ℝ) : ℂ) := by
  let F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ fin2Spec c p.1 p.2 * w p.2
  have hspec_meas : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ fin2Spec c p.1 p.2) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((measurable_const.div (measurable_const.mul measurable_snd)).mul
        (((measurable_const.mul (continuous_norm.measurable.comp measurable_fst |>.pow_const 2)).div
          (measurable_const.mul measurable_snd)).exp))
      measurable_const
  have hF_meas : Measurable F := hspec_meas.mul (hw_meas.comp measurable_snd)
  have hF_prod_int : Integrable F ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod
      (volume.restrict s)) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hs_meas] with u hu
      have hu0 : 0 < u := hs_pos hu
      rw [show (fun q : EuclideanSpace ℝ (Fin 2) ↦ F (q, u)) = fun q ↦
          (Real.pi / (c * u) * w u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / (c * u)) from
        funext fun q ↦ by dsimp [F]; rw [fin2Spec_of_pos hu0]; ring]
      exact (integrable_rexp_neg_sq_norm_div (by positivity)).const_mul _
    · refine hw_int.congr_fun (fun u hu ↦ ?_) hs_meas
      have hu0 : 0 < u := hs_pos hu
      have hnn : ∀ q : EuclideanSpace ℝ (Fin 2), 0 ≤ F (q, u) := fun q ↦ by
        dsimp [F]; rw [fin2Spec_of_pos hu0]
        exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (hw_nn u hu)
      have hint_q : ∫ q : EuclideanSpace ℝ (Fin 2),
            Real.exp (-(Real.pi ^ 2 / (c * u)) * ‖q‖ ^ 2) = (c * u) / Real.pi := by
        rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
          finrank_euclideanSpace_fin]
        norm_num; field_simp [Real.pi_ne_zero, hc.ne', hu0.ne']
      symm
      calc ∫ q : EuclideanSpace ℝ (Fin 2), ‖F (q, u)‖
          = ∫ q : EuclideanSpace ℝ (Fin 2), F (q, u) :=
            integral_congr_ae (ae_of_all _ fun q ↦ Real.norm_of_nonneg (hnn q))
        _ = (Real.pi / (c * u) * w u) *
              ∫ q : EuclideanSpace ℝ (Fin 2), Real.exp (-(Real.pi ^ 2 / (c * u)) * ‖q‖ ^ 2) := by
            rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun q ↦ by
              dsimp [F]; rw [fin2Spec_of_pos hu0]; ring_nf)
        _ = w u := by rw [hint_q]; field_simp [Real.pi_ne_zero, hc.ne', hu0.ne']
  refine ⟨(hF_meas.stronglyMeasurable.integral_prod_right' (ν := volume.restrict s)).measurable,
    hF_prod_int.integral_prod_left, fun x ↦ ?_⟩
  have hFc_int : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        TauCeti.fourierAtom x p.1 * (F p : ℂ))
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume.restrict s)) :=
    hF_prod_int.norm.mono' (((TauCeti.continuous_fourierAtom x).comp
        continuous_fst).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.measurable.comp hF_meas).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by rw [norm_mul, TauCeti.norm_fourierAtom, one_mul, Complex.norm_real])
  have hinner_u : ∀ u ∈ s,
      (∫ q : EuclideanSpace ℝ (Fin 2), TauCeti.fourierAtom x q * (F (q, u) : ℂ)) =
        ((Real.exp (-c * u * ‖x‖ ^ 2) * w u : ℝ) : ℂ) := fun u hu ↦ by
    have hu0 : 0 < u := hs_pos hu
    have hfour := cexp_neg_mul_sq_norm_eq_fourier (d := 2) (b := c * u) (by positivity) x
    rw [show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at hfour
    have heq_q : (fun q : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.fourierAtom x q * (F (q, u) : ℂ)) =
        fun q ↦ (w u : ℂ) * (TauCeti.fourierAtom x q *
          (((Real.pi / (c * u)) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / (c * u)) : ℝ) : ℂ)) := by
      ext q; dsimp [F]; rw [fin2Spec_of_pos hu0]; push_cast; ring
    rw [heq_q, integral_const_mul, ← hfour, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, mul_comm, show -(c * u * ‖x‖ ^ 2) = -c * u * ‖x‖ ^ 2 by ring]
  calc ∫ q : EuclideanSpace ℝ (Fin 2), TauCeti.fourierAtom x q * ((∫ u in s, F (q, u) : ℝ) : ℂ)
      = ∫ q : EuclideanSpace ℝ (Fin 2), ∫ u in s, TauCeti.fourierAtom x q * (F (q, u) : ℂ) :=
        integral_congr_ae (ae_of_all _ fun q ↦ by
          dsimp only; rw [← integral_complex_ofReal, ← integral_const_mul])
    _ = ∫ u in s, ∫ q : EuclideanSpace ℝ (Fin 2), TauCeti.fourierAtom x q * (F (q, u) : ℂ) :=
        integral_integral_swap hFc_int
    _ = ((∫ u in s, Real.exp (-c * u * ‖x‖ ^ 2) * w u : ℝ) : ℂ) := by
        rw [setIntegral_congr_fun hs_meas hinner_u, integral_complex_ofReal]

private lemma integrableOn_fin2Spec_mul_G1 {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (fun u : ℝ ↦ fin2Spec c q u * counterexampleG1 u) (Ioc 0 1) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hm : Measurable (fun u : ℝ ↦ fin2Spec c q u * counterexampleG1 u) :=
    measurable_fin2Spec_snd.mul (continuous_const.mul continuous_id).measurable
  refine (integrable_const (2 * Real.pi / c)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu0 : 0 < u := hu.1
  rw [fin2Spec_of_pos hu0, counterexampleG1_def,
    show Real.pi / (c * u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / (c * u)) * (2 * u) =
      (2 * Real.pi / c) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / (c * u)) by
    field_simp [hc.ne', hu0.ne'], Real.norm_of_nonneg (mul_nonneg (by positivity)
      (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖q‖])
      (by positivity)))

private lemma integrableOn_fin2Spec_mul_G2 {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (fun u : ℝ ↦ fin2Spec c q u * counterexampleG2 u) (Ioi 4) := by
  have hc2 : Measurable counterexampleG2 := by
    simp only [funext counterexampleG2_def]; exact (by fun_prop : Continuous _).measurable
  refine (integrableOn_counterexampleG2_Ioi.const_mul (Real.pi / (4 * c))).mono'
    (measurable_fin2Spec_snd.mul hc2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := lt_trans (by norm_num) hu
  have hg2 : 0 ≤ counterexampleG2 u := by rw [counterexampleG2_def]; exact (Real.exp_pos _).le
  rw [fin2Spec_of_pos hu0, Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hg2)]
  have h1 : Real.pi / (c * u) ≤ Real.pi / (4 * c) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by nlinarith [hu.out])
  have h2 : Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / (c * u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖q‖])
      (by positivity))
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) h2).trans h1) hg2

private lemma counterexample_D_lower (q : EuclideanSpace ℝ (Fin 2)) {u : ℝ} (hu : 0 < u) :
    Real.pi / (3 * u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / (2 * u)) * counterexampleG2 u ≤
      (4 / 3 : ℝ) * (fin2Spec 2 q u * counterexampleG2 u) -
        (1 / 3 : ℝ) * (fin2Spec 1 q u * counterexampleG2 u) := by
  rw [fin2Spec_of_pos hu, fin2Spec_of_pos hu, one_mul]
  have hexp : Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) ≤
      Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / (2 * u)) := by
    refine Real.exp_le_exp.mpr ?_
    have hinv : (2 * u)⁻¹ ≤ u⁻¹ := (inv_le_inv₀ (by positivity) hu).mpr (by linarith)
    have hle := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ Real.pi ^ 2 * ‖q‖ ^ 2)
    rw [div_eq_mul_inv, div_eq_mul_inv]; linarith
  have hg2 : 0 ≤ counterexampleG2 u := by rw [counterexampleG2_def]; exact (Real.exp_pos _).le
  have hmul : (1 / 3 : ℝ) * (Real.pi / u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) *
        counterexampleG2 u ≤
      (1 / 3 : ℝ) * (Real.pi / u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / (2 * u)) *
        counterexampleG2 u := by gcongr
  have halg : (4 / 3 : ℝ) * (Real.pi / (2 * u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / (2 * u)) *
        counterexampleG2 u) -
      (1 / 3 : ℝ) * (Real.pi / u * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / (2 * u)) *
        counterexampleG2 u) =
      Real.pi / (3 * u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / (2 * u)) * counterexampleG2 u := by
    field_simp [hu.ne']; ring
  linarith

private lemma fin2_head_lower (q : EuclideanSpace ℝ (Fin 2)) :
    -2 * Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2) ≤
      2 * (∫ u in Ioc 0 1, fin2Spec 3 q u * counterexampleG1 u) -
        ∫ u in Ioc 0 1, fin2Spec 1 q u * counterexampleG1 u := by
  have hi1 := integrableOn_fin2Spec_mul_G1 (c := 3) (by norm_num) q
  have hi2 := integrableOn_fin2Spec_mul_G1 (c := 1) one_pos q
  have hconst : ∫ _ in Ioc (0 : ℝ) 1, (-2 * Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2)) =
      -2 * Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2) := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one]; norm_num
  rw [← hconst, ← integral_const_mul, ← MeasureTheory.integral_sub (hi1.const_mul 2) hi2]
  refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
    ((hi1.const_mul 2).sub hi2) measurableSet_Ioc fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have hpos1 : 0 ≤ 2 * (fin2Spec 3 q u * counterexampleG1 u) := by
    rw [fin2Spec_of_pos hu0, counterexampleG1_def]; positivity
  have hexp : Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) ≤ Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hle := mul_le_mul_of_nonneg_left ((one_le_inv₀ hu0).mpr hu.2)
      (by positivity : 0 ≤ Real.pi ^ 2 * ‖q‖ ^ 2)
    rw [div_eq_mul_inv]; linarith
  have hterm2 : fin2Spec 1 q u * counterexampleG1 u ≤
      2 * Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2) := by
    rw [fin2Spec_of_pos hu0, counterexampleG1_def,
      show Real.pi / (1 * u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / (1 * u)) * (2 * u) =
        2 * Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) by field_simp [hu0.ne']]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  linarith

private lemma fin2_tail_lower (q : EuclideanSpace ℝ (Fin 2)) :
    20 * Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / 8) * Real.exp (-1) ≤
      300 * ((4 / 3 : ℝ) * (∫ u in Ioi 4, fin2Spec 2 q u * counterexampleG2 u) -
        (1 / 3 : ℝ) * (∫ u in Ioi 4, fin2Spec 1 q u * counterexampleG2 u)) := by
  have hi3 := integrableOn_fin2Spec_mul_G2 (c := 2) (by norm_num) q
  have hi4 := integrableOn_fin2Spec_mul_G2 (c := 1) one_pos q
  let D : ℝ → ℝ := fun u ↦ (4 / 3 : ℝ) * (fin2Spec 2 q u * counterexampleG2 u) -
    (1 / 3 : ℝ) * (fin2Spec 1 q u * counterexampleG2 u)
  have hD_int : IntegrableOn D (Ioi 4) := (hi3.const_mul (4 / 3)).sub (hi4.const_mul (1 / 3))
  have heq_sub : (4 / 3 : ℝ) * (∫ u in Ioi 4, fin2Spec 2 q u * counterexampleG2 u) -
      (1 / 3 : ℝ) * (∫ u in Ioi 4, fin2Spec 1 q u * counterexampleG2 u) =
      ∫ u in Ioi (4 : ℝ), D u := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← MeasureTheory.integral_sub (hi3.const_mul (4 / 3)) (hi4.const_mul (1 / 3))]
  have hD_nn : ∀ u ∈ Ioi (4 : ℝ), 0 ≤ D u := fun u hu ↦ by
    have hu0 : 0 < u := lt_trans (by norm_num) hu
    have hg2 : 0 ≤ counterexampleG2 u := by rw [counterexampleG2_def]; exact (Real.exp_pos _).le
    exact le_trans (by positivity) (counterexample_D_lower q hu0)
  have hconst : ∫ _ in Ioc (4 : ℝ) 5,
        ((Real.pi / 15) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / 8) * Real.exp (-1)) =
      (Real.pi / 15) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / 8) * Real.exp (-1) := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
  have hmono : ∫ _ in Ioc (4 : ℝ) 5,
        ((Real.pi / 15) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / 8) * Real.exp (-1)) ≤
      ∫ u in Ioc (4 : ℝ) 5, D u := by
    refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
      (hD_int.mono_set fun u hu ↦ hu.1) measurableSet_Ioc fun u hu ↦ ?_
    have hu0 : 0 < u := lt_trans (by norm_num) hu.1
    have hpi_ge : Real.pi / 15 ≤ Real.pi / (3 * u) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith [hu.2])
    have hexp_ge : Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / 8) ≤
        Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / (2 * u)) := by
      refine Real.exp_le_exp.mpr ?_
      have hinv : (2 * u)⁻¹ ≤ (8 : ℝ)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by norm_num)).mpr (by linarith [hu.1])
      have hle := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ Real.pi ^ 2 * ‖q‖ ^ 2)
      rw [div_eq_mul_inv, div_eq_mul_inv]; linarith
    have hg2_ge : Real.exp (-1) ≤ counterexampleG2 u := by
      rw [counterexampleG2_def]; exact Real.exp_le_exp.mpr (by linarith [hu.2])
    exact (mul_le_mul (mul_le_mul hpi_ge hexp_ge (Real.exp_pos _).le (by positivity)) hg2_ge
      (Real.exp_pos _).le (mul_nonneg (by positivity) (Real.exp_pos _).le)).trans
      (counterexample_D_lower q hu0)
  have htot := (hconst.symm.trans_le hmono).trans
    (setIntegral_mono_set hD_int (ae_restrict_of_forall_mem measurableSet_Ioi hD_nn)
      (Eventually.of_forall fun _ hu ↦ hu.1))
  rw [heq_sub]; linarith

private lemma integrableOn_exp_const_mul {s : Set ℝ} (hs : MeasurableSet s)
    (hs_nn : ∀ u ∈ s, 0 ≤ u) {g : ℝ → ℝ} (hg : IntegrableOn g s) (c : ℝ) (hc : 0 ≤ c) (r : ℝ) :
    IntegrableOn (fun u ↦ Real.exp (-c * u * r ^ 2) * g u) s :=
  IntegrableOn.congr_fun (integrableOn_exp_neg_mul hs hs_nn hg (Real.sqrt c * r))
    (fun u _ ↦ by
      rw [mul_pow, Real.sq_sqrt hc, show -u * (c * r ^ 2) = -c * u * r ^ 2 by ring]) hs

/-- **Counterexample positive definiteness in `ℝ²`**: with `ω₁ = 1, ω₂ = 300, ξ₁ = 1, ξ₂ = 4`,
`g₁(u) = 2 u`, `g₂(u) = exp(-(u - 4))`, `ϕ₁` valid iff `d ≤ 1`, and `ϕ₂` valid iff `d ≤ 4`,
the hybrid kernel `hybridGeneralKernel` IS positive definite in `ℝ²` (`d = 2 > min 1 4`). -/
theorem isPositiveDefiniteSub_counterexampleHybrid_fin_two :
    TauCeti.IsPositiveDefiniteSub
      (fun h : EuclideanSpace ℝ (Fin 2) ↦
        (hybridGeneralKernel 1 300 1 4 counterexamplePhi1 counterexamplePhi2
          counterexampleG1 counterexampleG2 h : ℂ)) := by
  have hg₁_meas : Measurable counterexampleG1 := (continuous_const.mul continuous_id).measurable
  have hg₁_int : IntegrableOn counterexampleG1 (Ioc 0 1) :=
    ((continuous_const.mul continuous_id).continuousOn).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hg₂_meas : Measurable counterexampleG2 := by
    have hc : Continuous counterexampleG2 := by simp only [funext counterexampleG2_def]; fun_prop
    exact hc.measurable
  have ht1 := fourierAtom_hybrid_gaussian_term (c := 3) (by norm_num) measurableSet_Ioc
    (fun _ hu ↦ hu.1) hg₁_meas (fun _ hu ↦ by rw [counterexampleG1_def]; linarith [hu.1]) hg₁_int
  have ht2 := fourierAtom_hybrid_gaussian_term (c := 1) one_pos measurableSet_Ioc
    (fun _ hu ↦ hu.1) hg₁_meas (fun _ hu ↦ by rw [counterexampleG1_def]; linarith [hu.1]) hg₁_int
  have ht3 := fourierAtom_hybrid_gaussian_term (c := 2) (by norm_num) measurableSet_Ioi
    (fun _ hu ↦ lt_trans (by norm_num) hu) hg₂_meas
    (fun _ _ ↦ by rw [counterexampleG2_def]; exact (Real.exp_pos _).le)
    integrableOn_counterexampleG2_Ioi
  have ht4 := fourierAtom_hybrid_gaussian_term (c := 1) one_pos measurableSet_Ioi
    (fun _ hu ↦ lt_trans (by norm_num) hu) hg₂_meas
    (fun _ _ ↦ by rw [counterexampleG2_def]; exact (Real.exp_pos _).le)
    integrableOn_counterexampleG2_Ioi
  let T₁ := fun q ↦ ∫ u in Ioc 0 1, fin2Spec 3 q u * counterexampleG1 u
  let T₂ := fun q ↦ ∫ u in Ioc 0 1, fin2Spec 1 q u * counterexampleG1 u
  let T₃ := fun q ↦ ∫ u in Ioi 4, fin2Spec 2 q u * counterexampleG2 u
  let T₄ := fun q ↦ ∫ u in Ioi 4, fin2Spec 1 q u * counterexampleG2 u
  let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦
    1 * (2 * T₁ q - T₂ q) + 300 * ((4 / 3 : ℝ) * T₃ q - (1 / 3 : ℝ) * T₄ q)
  have hΦ_meas : Measurable Φ :=
    (((ht1.1.const_mul 2).sub ht2.1).const_mul 1).add
      ((((ht3.1.const_mul (4 / 3)).sub (ht4.1.const_mul (1 / 3)))).const_mul 300)
  have hΦ_int : Integrable Φ :=
    (((ht1.2.1.const_mul 2).sub ht2.2.1).const_mul 1).add
      ((((ht3.2.1.const_mul (4 / 3)).sub (ht4.2.1.const_mul (1 / 3)))).const_mul 300)
  have hΦ_nn : ∀ q : EuclideanSpace ℝ (Fin 2), 0 ≤ Φ q := fun q ↦ by
    have hexp_cmp : Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2) ≤ Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / 8) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg Real.pi, sq_nonneg ‖q‖])
    have hexp1 : (1 : ℝ) ≤ 10 * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos 1)]
      exact (Real.exp_one_lt_d9.trans (by norm_num)).le
    have hcmp : 2 * Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2) ≤
        20 * Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / 8) * Real.exp (-1) :=
      calc 2 * Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2)
          ≤ (2 * Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / 8)) * 1 := by
            rw [mul_one]; gcongr
        _ ≤ (2 * Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / 8)) * (10 * Real.exp (-1)) :=
            mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = 20 * Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / 8) * Real.exp (-1) := by ring
    dsimp [Φ]; linarith [fin2_head_lower q, fin2_tail_lower q]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.withDensity (fun q ↦ ENNReal.ofReal (Φ q))
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hΦ_int.hasFiniteIntegral
  refine (TauCeti.continuous_and_isPositiveDefiniteSub_of_integral_fourierAtom_eq μ fun x ↦ ?_).2
  have hmeas : AEMeasurable (fun q ↦ ENNReal.ofReal (Φ q)) volume :=
    (ENNReal.measurable_ofReal.comp hΦ_meas).aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew : (fun q : EuclideanSpace ℝ (Fin 2) ↦
        (ENNReal.ofReal (Φ q)).toReal • TauCeti.fourierAtom x q) =
      fun q ↦ (1 : ℂ) * ((2 : ℂ) * (TauCeti.fourierAtom x q * (T₁ q : ℂ)) -
          TauCeti.fourierAtom x q * (T₂ q : ℂ)) +
        (300 : ℂ) * ((4 / 3 : ℂ) * (TauCeti.fourierAtom x q * (T₃ q : ℂ)) -
          (1 / 3 : ℂ) * (TauCeti.fourierAtom x q * (T₄ q : ℂ))) := by
    ext q; rw [ENNReal.toReal_ofReal (hΦ_nn q), Complex.real_smul]; dsimp [Φ]; push_cast; ring
  have hint_c : ∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ}, Measurable f → Integrable f →
      Integrable (fun q ↦ TauCeti.fourierAtom x q * (f q : ℂ)) := fun {f} hm hf ↦
    hf.norm.mono' ((TauCeti.continuous_fourierAtom x).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ by rw [norm_mul, TauCeti.norm_fourierAtom, one_mul, Complex.norm_real])
  have hc1 := hint_c ht1.1 ht1.2.1; have hc2 := hint_c ht2.1 ht2.2.1
  have hc3 := hint_c ht3.1 ht3.2.1; have hc4 := hint_c ht4.1 ht4.2.1
  have hpart1 : Integrable (fun q ↦ (1 : ℂ) * ((2 : ℂ) * (TauCeti.fourierAtom x q * (T₁ q : ℂ)) -
      TauCeti.fourierAtom x q * (T₂ q : ℂ))) := ((hc1.const_mul 2).sub hc2).const_mul 1
  have hpart2 : Integrable (fun q ↦ (300 : ℂ) * ((4 / 3 : ℂ) *
      (TauCeti.fourierAtom x q * (T₃ q : ℂ)) -
      (1 / 3 : ℂ) * (TauCeti.fourierAtom x q * (T₄ q : ℂ)))) :=
    ((hc3.const_mul (4 / 3)).sub (hc4.const_mul (1 / 3))).const_mul 300
  rw [hrew, MeasureTheory.integral_add hpart1 hpart2, integral_const_mul, integral_const_mul,
    MeasureTheory.integral_sub (hc1.const_mul 2) hc2,
    MeasureTheory.integral_sub (hc3.const_mul (4 / 3)) (hc4.const_mul (1 / 3)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    ht1.2.2 x, ht2.2.2 x, ht3.2.2 x, ht4.2.2 x]
  have hi_g1_3 := integrableOn_exp_const_mul measurableSet_Ioc (fun _ h ↦ h.1.le) hg₁_int
    3 (by norm_num) ‖x‖
  have hi_g1_1 := integrableOn_exp_const_mul measurableSet_Ioc (fun _ h ↦ h.1.le) hg₁_int
    1 zero_le_one ‖x‖
  have hi_g2_2 := integrableOn_exp_const_mul measurableSet_Ioi (fun _ h ↦ by linarith [h.out])
    integrableOn_counterexampleG2_Ioi 2 zero_le_two ‖x‖
  have hi_g2_1 := integrableOn_exp_const_mul measurableSet_Ioi (fun _ h ↦ by linarith [h.out])
    integrableOn_counterexampleG2_Ioi 1 zero_le_one ‖x‖
  have heq1 : (∫ u in Ioc (0 : ℝ) 1, counterexamplePhi1 x u * counterexampleG1 u) =
      2 * (∫ u in Ioc (0 : ℝ) 1, Real.exp (-3 * u * ‖x‖ ^ 2) * counterexampleG1 u) -
        (∫ u in Ioc (0 : ℝ) 1, Real.exp (-1 * u * ‖x‖ ^ 2) * counterexampleG1 u) := by
    rw [← integral_const_mul, ← MeasureTheory.integral_sub (hi_g1_3.const_mul 2) hi_g1_1]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    rw [counterexamplePhi1_def, show -u * ‖x‖ ^ 2 = -1 * u * ‖x‖ ^ 2 by ring]; ring
  have heq2 : (∫ u in Ioi (4 : ℝ), counterexamplePhi2 x u * counterexampleG2 u) =
      (4 / 3 : ℝ) * (∫ u in Ioi (4 : ℝ), Real.exp (-2 * u * ‖x‖ ^ 2) * counterexampleG2 u) -
        (1 / 3 : ℝ) * (∫ u in Ioi (4 : ℝ), Real.exp (-1 * u * ‖x‖ ^ 2) * counterexampleG2 u) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← MeasureTheory.integral_sub (hi_g2_2.const_mul (4 / 3)) (hi_g2_1.const_mul (1 / 3))]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [counterexamplePhi2_def, show -u * ‖x‖ ^ 2 = -1 * u * ‖x‖ ^ 2 by ring]; ring
  rw [hybridGeneralKernel_def, heq1, heq2]; push_cast; ring

/-- Covariance-kernel validity in `ℝ²` for the counterexample hybrid kernel (`d = 2 > min 1 4`). -/
theorem isCovarianceKernel_counterexampleHybrid_fin_two :
    IsCovarianceKernel (fun x y : EuclideanSpace ℝ (Fin 2) ↦
      hybridGeneralKernel 1 300 1 4 counterexamplePhi1 counterexamplePhi2
        counterexampleG1 counterexampleG2 (x - y)) :=
  isCovarianceKernel_of_isPositiveDefiniteSub_real
    isPositiveDefiniteSub_counterexampleHybrid_fin_two

/-- **Erratum / disproof of literal necessity**: even under positivity of all weights and
disjoint cutoffs, continuous bounded probability densities `g₁, g₂`, normalized continuous
isotropic segment kernels `ϕ₁, ϕ₂`, segment integrability in all dimensions, and sharp maximal
positive-definiteness dimensions `d₁', d₂' ≥ 1`, the equivalence "`hybridGeneralKernel` is
positive definite in `ℝ^d` iff `d ≤ min d₁' d₂'`" fails at `d = 2 > min 1 4`. -/
theorem not_hybridGeneralKernel_pd_iff_min_dim :
    ¬ (∀ (ω₁ ω₂ ξ₁ ξ₂ : ℝ) (d₁' d₂' : ℕ)
        (ϕ₁ ϕ₂ : ∀ {d : ℕ}, EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (g₁ g₂ : ℝ → ℝ),
        0 < ω₁ → 0 < ω₂ → 0 < ξ₁ → 0 < ξ₂ → ξ₁ < ξ₂ → 1 ≤ d₁' → 1 ≤ d₂' →
        (∀ u ∈ Ico 0 ξ₁, 0 ≤ g₁ u) → (∀ u ∈ Ici ξ₂, 0 ≤ g₂ u) →
        ContinuousOn g₁ (Ico 0 ξ₁) → ContinuousOn g₂ (Ici ξ₂) →
        (∃ M₁, ∀ u ∈ Ico 0 ξ₁, |g₁ u| ≤ M₁) → (∃ M₂, ∀ u ∈ Ici ξ₂, |g₂ u| ≤ M₂) →
        IntegrableOn g₂ (Ioi ξ₂) →
        (∫ u in Ioc 0 ξ₁, g₁ u = 1) → (∫ u in Ioi ξ₂, g₂ u = 1) →
        (∀ {d : ℕ} (u : ℝ), 0 < u → Continuous (fun h : EuclideanSpace ℝ (Fin d) ↦ ϕ₁ h u)) →
        (∀ {d : ℕ} (u : ℝ), 0 < u → Continuous (fun h : EuclideanSpace ℝ (Fin d) ↦ ϕ₂ h u)) →
        (∀ {d : ℕ} (u : ℝ), 0 < u → ϕ₁ (0 : EuclideanSpace ℝ (Fin d)) u = 1) →
        (∀ {d : ℕ} (u : ℝ), 0 < u → ϕ₂ (0 : EuclideanSpace ℝ (Fin d)) u = 1) →
        (∀ {d₁ d₂ : ℕ} (u : ℝ) {h₁ : EuclideanSpace ℝ (Fin d₁)}
          {h₂ : EuclideanSpace ℝ (Fin d₂)}, 0 < u → ‖h₁‖ = ‖h₂‖ → ϕ₁ h₁ u = ϕ₁ h₂ u) →
        (∀ {d₁ d₂ : ℕ} (u : ℝ) {h₁ : EuclideanSpace ℝ (Fin d₁)}
          {h₂ : EuclideanSpace ℝ (Fin d₂)}, 0 < u → ‖h₁‖ = ‖h₂‖ → ϕ₂ h₁ u = ϕ₂ h₂ u) →
        (∀ {d : ℕ} (h : EuclideanSpace ℝ (Fin d)),
          IntegrableOn (fun u : ℝ ↦ ϕ₁ h u * g₁ u) (Ioc 0 ξ₁)) →
        (∀ {d : ℕ} (h : EuclideanSpace ℝ (Fin d)),
          IntegrableOn (fun u : ℝ ↦ ϕ₂ h u * g₂ u) (Ioi ξ₂)) →
        (∀ (d : ℕ) (u : ℝ), 0 < u →
          (TauCeti.IsPositiveDefiniteSub
            (fun h : EuclideanSpace ℝ (Fin d) ↦ (ϕ₁ h u : ℂ)) ↔ d ≤ d₁')) →
        (∀ (d : ℕ) (u : ℝ), 0 < u →
          (TauCeti.IsPositiveDefiniteSub
            (fun h : EuclideanSpace ℝ (Fin d) ↦ (ϕ₂ h u : ℂ)) ↔ d ≤ d₂')) →
        ∀ d : ℕ,
          TauCeti.IsPositiveDefiniteSub
            (fun h : EuclideanSpace ℝ (Fin d) ↦
              (hybridGeneralKernel ω₁ ω₂ ξ₁ ξ₂ ϕ₁ ϕ₂ g₁ g₂ h : ℂ)) ↔ d ≤ min d₁' d₂') := by
  intro hall
  have hcG2 : Continuous counterexampleG2 := by simp only [funext counterexampleG2_def]; fun_prop
  have hg₁_int : IntegrableOn counterexampleG1 (Ioc 0 1) :=
    ((continuous_const.mul continuous_id).continuousOn).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hspec := hall 1 300 1 4 1 4
    (fun {d} h u ↦ counterexamplePhi1 (E := EuclideanSpace ℝ (Fin d)) h u)
    (fun {d} h u ↦ counterexamplePhi2 (E := EuclideanSpace ℝ (Fin d)) h u)
    counterexampleG1 counterexampleG2
    one_pos (by norm_num) one_pos (by norm_num) (by norm_num) le_rfl (by norm_num)
    (fun u hu ↦ by rw [counterexampleG1_def]; linarith [hu.1])
    (fun u _ ↦ by rw [counterexampleG2_def]; exact (Real.exp_pos _).le)
    ((continuous_const.mul continuous_id).continuousOn) hcG2.continuousOn
    ⟨2, fun u hu ↦ by
      rw [counterexampleG1_def, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]⟩
    ⟨1, fun u hu ↦ by
      rw [counterexampleG2_def, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      linarith [mem_Ici.mp hu]⟩
    integrableOn_counterexampleG2_Ioi
    integral_counterexampleG1_Ioc_eq_one integral_counterexampleG2_Ioi_eq_one
    (fun {d} u _ ↦ by
      simp only [funext (fun h ↦ counterexamplePhi1_def (E := EuclideanSpace ℝ (Fin d)) h u)]
      fun_prop)
    (fun {d} u _ ↦ by
      simp only [funext (fun h ↦ counterexamplePhi2_def (E := EuclideanSpace ℝ (Fin d)) h u)]
      fun_prop)
    (fun {d} u _ ↦ counterexamplePhi1_zero u) (fun {d} u _ ↦ counterexamplePhi2_zero u)
    (fun u h₁ h₂ _ hh ↦ by simp [counterexamplePhi1_def, hh])
    (fun u h₁ h₂ _ hh ↦ by simp [counterexamplePhi2_def, hh])
    (fun {d} h ↦ by
      have hi3 := integrableOn_exp_const_mul measurableSet_Ioc (fun _ hu ↦ hu.1.le) hg₁_int
        3 (by norm_num) ‖h‖
      have hi1 := integrableOn_exp_neg_mul measurableSet_Ioc (fun _ hu ↦ hu.1.le) hg₁_int ‖h‖
      exact IntegrableOn.congr_fun ((hi3.const_mul 2).sub hi1)
        (fun u _ ↦ by simp [counterexamplePhi1_def]; ring) measurableSet_Ioc)
    (fun {d} h ↦ by
      have hi2 := integrableOn_exp_const_mul measurableSet_Ioi (fun _ hu ↦ by linarith [hu.out])
        integrableOn_counterexampleG2_Ioi 2 zero_le_two ‖h‖
      have hi1 := integrableOn_exp_neg_mul measurableSet_Ioi (fun _ hu ↦ by linarith [hu.out])
        integrableOn_counterexampleG2_Ioi ‖h‖
      exact IntegrableOn.congr_fun ((hi2.const_mul (4 / 3)).sub (hi1.const_mul (1 / 3)))
        (fun u _ ↦ by simp [counterexamplePhi2_def]; ring) measurableSet_Ioi)
    (fun d u hu ↦ isPositiveDefiniteSub_counterexamplePhi1_iff hu d)
    (fun d u hu ↦ isPositiveDefiniteSub_counterexamplePhi2_iff hu d) 2
  have hle : 2 ≤ min 1 4 := hspec.mp isPositiveDefiniteSub_counterexampleHybrid_fin_two
  omega

end Counterexample

end GeneralHybridConstruction

/-! ### 3. Continuous Bridge and Superposition Limits -/

section BridgeAndSuperposition

private lemma tendsto_setIntegral_indicator_Ioi (l : Filter ℝ) [l.IsCountablyGenerated]
    {f : ℝ → ℝ} (g : ℝ → ℝ) (hf : IntegrableOn f (Ioi 0)) (S : ℝ → Set ℝ)
    (hS_meas : ∀ ξ, MeasurableSet (S ξ)) (hS_sub : ∀ᶠ ξ in l, S ξ ⊆ Ioi 0)
    (hlim : ∀ᵐ u ∂(volume.restrict (Ioi 0)),
      Tendsto (fun ξ ↦ (S ξ).indicator f u) l (𝓝 (g u))) :
    Tendsto (fun ξ : ℝ ↦ ∫ u in S ξ, f u) l (𝓝 (∫ u in Ioi 0, g u)) := by
  classical
  have heq : (fun ξ : ℝ ↦ ∫ u in S ξ, f u) =ᶠ[l]
      fun ξ ↦ ∫ u in Ioi 0, (S ξ).indicator f u := by
    filter_upwards [hS_sub] with ξ hsub
    rw [setIntegral_indicator (hS_meas ξ), inter_eq_right.mpr hsub]
  rw [tendsto_congr' heq]
  exact tendsto_integral_filter_of_dominated_convergence (l := l) (fun u ↦ ‖f u‖)
    (Eventually.of_forall fun ξ ↦ hf.aestronglyMeasurable.indicator (hS_meas ξ))
    (Eventually.of_forall fun ξ ↦ ae_of_all _ fun u ↦ by
      rw [Set.indicator_apply]; split_ifs <;> simp)
    hf.norm hlim

private lemma tendsto_setIntegral_Ioc_zero_nhdsGT_zero {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun ξ : ℝ ↦ ∫ u in Ioc 0 ξ, f u) (𝓝[>] 0) (𝓝 0) := by
  rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ)) by simp]
  refine tendsto_setIntegral_indicator_Ioi (𝓝[>] 0) (fun _ ↦ 0) hf (Ioc 0)
    (fun _ ↦ measurableSet_Ioc) (Eventually.of_forall fun _ ↦ Ioc_subset_Ioi_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with ξ (hξ : ξ < u)
  simp [mem_Ioc, not_le_of_gt hξ]

private lemma tendsto_setIntegral_Ioc_zero_atTop {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun ξ : ℝ ↦ ∫ u in Ioc 0 ξ, f u) atTop (𝓝 (∫ u in Ioi 0, f u)) := by
  refine tendsto_setIntegral_indicator_Ioi atTop f hf (Ioc 0) (fun _ ↦ measurableSet_Ioc)
    (Eventually.of_forall fun _ ↦ Ioc_subset_Ioi_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop u] with ξ (hξ : u ≤ ξ)
  simp [mem_Ioc, hu, hξ]

private lemma tendsto_setIntegral_Ioi_nhdsGT_zero {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun ξ : ℝ ↦ ∫ u in Ioi ξ, f u) (𝓝[>] 0) (𝓝 (∫ u in Ioi 0, f u)) := by
  refine tendsto_setIntegral_indicator_Ioi (𝓝[>] 0) f hf Ioi (fun _ ↦ measurableSet_Ioi)
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ (hξ : 0 < _) ↦ Ioi_subset_Ioi hξ.le) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with ξ (hξ : ξ < u)
  simp [mem_Ioi, hξ]

private lemma tendsto_setIntegral_Ioi_atTop {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun ξ : ℝ ↦ ∫ u in Ioi ξ, f u) atTop (𝓝 0) := by
  rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ)) by simp]
  refine tendsto_setIntegral_indicator_Ioi atTop (fun _ ↦ 0) hf Ioi (fun _ ↦ measurableSet_Ioi)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hξ ↦ Ioi_subset_Ioi hξ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop u] with ξ (hξ : u ≤ ξ)
  simp [mem_Ioi, not_lt_of_ge hξ]

/-- Diagonal bridge limit as `ξ → 0+`: when `ξ₁ = ξ₂ = ξ → 0+`, `hybridGeneralKernel`
converges to the second marginal model `ω₂ ∫_0^∞ ϕ₂(h; u) g₂(u) du`. -/
theorem tendsto_hybridGeneralKernel_diag_nhdsGT_zero {E : Type*} (ω₁ ω₂ : ℝ)
    {ϕ₁ ϕ₂ : E → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} (h : E)
    (hint₁ : IntegrableOn (fun u : ℝ ↦ ϕ₁ h u * g₁ u) (Ioi 0))
    (hint₂ : IntegrableOn (fun u : ℝ ↦ ϕ₂ h u * g₂ u) (Ioi 0)) :
    Tendsto (fun ξ : ℝ ↦ hybridGeneralKernel ω₁ ω₂ ξ ξ ϕ₁ ϕ₂ g₁ g₂ h)
      (𝓝[>] 0) (𝓝 (ω₂ * ∫ u in Ioi (0 : ℝ), ϕ₂ h u * g₂ u)) := by
  simpa [hybridGeneralKernel_def] using
    ((tendsto_setIntegral_Ioc_zero_nhdsGT_zero hint₁).const_mul ω₁).add
      ((tendsto_setIntegral_Ioi_nhdsGT_zero hint₂).const_mul ω₂)

/-- Diagonal bridge limit as `ξ → ∞`: when `ξ₁ = ξ₂ = ξ → ∞`, `hybridGeneralKernel`
converges to the first marginal model `ω₁ ∫_0^∞ ϕ₁(h; u) g₁(u) du`. -/
theorem tendsto_hybridGeneralKernel_diag_atTop {E : Type*} (ω₁ ω₂ : ℝ)
    {ϕ₁ ϕ₂ : E → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} (h : E)
    (hint₁ : IntegrableOn (fun u : ℝ ↦ ϕ₁ h u * g₁ u) (Ioi 0))
    (hint₂ : IntegrableOn (fun u : ℝ ↦ ϕ₂ h u * g₂ u) (Ioi 0)) :
    Tendsto (fun ξ : ℝ ↦ hybridGeneralKernel ω₁ ω₂ ξ ξ ϕ₁ ϕ₂ g₁ g₂ h)
      atTop (𝓝 (ω₁ * ∫ u in Ioi (0 : ℝ), ϕ₁ h u * g₁ u)) := by
  simpa [hybridGeneralKernel_def] using
    ((tendsto_setIntegral_Ioc_zero_atTop hint₁).const_mul ω₁).add
      ((tendsto_setIntegral_Ioi_atTop hint₂).const_mul ω₂)

/-- Overlap superposition identity: for `0 ≤ ξ₂ ≤ ξ₁`, `hybridGeneralKernel` decomposes into
the `(0, ξ₂]` first-model region, the `(ξ₂, ξ₁]` superposition region, and the `(ξ₁, ∞)`
second-model region. -/
theorem hybridGeneralKernel_superposition_eq {E : Type*} (ω₁ ω₂ : ℝ) {ξ₁ ξ₂ : ℝ}
    (hξ₂ : 0 ≤ ξ₂) (hξ : ξ₂ ≤ ξ₁) {ϕ₁ ϕ₂ : E → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} (h : E)
    (hint₁ : IntegrableOn (fun u : ℝ ↦ ϕ₁ h u * g₁ u) (Ioc 0 ξ₁))
    (hint₂ : IntegrableOn (fun u : ℝ ↦ ϕ₂ h u * g₂ u) (Ioi ξ₂)) :
    hybridGeneralKernel ω₁ ω₂ ξ₁ ξ₂ ϕ₁ ϕ₂ g₁ g₂ h =
      ω₁ * (∫ u in Ioc 0 ξ₂, ϕ₁ h u * g₁ u) +
        (∫ u in Ioc ξ₂ ξ₁, (ω₁ * ϕ₁ h u * g₁ u + ω₂ * ϕ₂ h u * g₂ u)) +
        ω₂ * (∫ u in Ioi ξ₁, ϕ₂ h u * g₂ u) := by
  rw [hybridGeneralKernel_def]
  have hsplit1 : ∫ u in Ioc 0 ξ₁, ϕ₁ h u * g₁ u =
      (∫ u in Ioc 0 ξ₂, ϕ₁ h u * g₁ u) + ∫ u in Ioc ξ₂ ξ₁, ϕ₁ h u * g₁ u := by
    rw [← Ioc_union_Ioc_eq_Ioc hξ₂ hξ]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint₁.mono_set (Ioc_subset_Ioc_right hξ)) (hint₁.mono_set (Ioc_subset_Ioc_left hξ₂))
  have hsplit2 : ∫ u in Ioi ξ₂, ϕ₂ h u * g₂ u =
      (∫ u in Ioc ξ₂ ξ₁, ϕ₂ h u * g₂ u) + ∫ u in Ioi ξ₁, ϕ₂ h u * g₂ u := by
    rw [← Ioc_union_Ioi_eq_Ioi hξ]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint₂.mono_set Ioc_subset_Ioi_self) (hint₂.mono_set (Ioi_subset_Ioi hξ))
  have hint_mid1 : IntegrableOn (fun u : ℝ ↦ ω₁ * ϕ₁ h u * g₁ u) (Ioc ξ₂ ξ₁) :=
    IntegrableOn.congr_fun ((hint₁.mono_set (Ioc_subset_Ioc_left hξ₂)).const_mul ω₁)
      (fun u _ ↦ by ring) measurableSet_Ioc
  have hint_mid2 : IntegrableOn (fun u : ℝ ↦ ω₂ * ϕ₂ h u * g₂ u) (Ioc ξ₂ ξ₁) :=
    IntegrableOn.congr_fun ((hint₂.mono_set Ioc_subset_Ioi_self).const_mul ω₂)
      (fun u _ ↦ by ring) measurableSet_Ioc
  have hmid : ∫ u in Ioc ξ₂ ξ₁, (ω₁ * ϕ₁ h u * g₁ u + ω₂ * ϕ₂ h u * g₂ u) =
      ω₁ * (∫ u in Ioc ξ₂ ξ₁, ϕ₁ h u * g₁ u) + ω₂ * (∫ u in Ioc ξ₂ ξ₁, ϕ₂ h u * g₂ u) := by
    rw [MeasureTheory.integral_add hint_mid1 hint_mid2]
    congr 1 <;> [rw [← integral_const_mul]; rw [← integral_const_mul]] <;>
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by ring
  rw [hsplit1, hsplit2, hmid]; ring

/-- Maximal superposition limit: as `ξ₁ → ∞` and `ξ₂ → 0+`, `hybridGeneralKernel` converges to
the full linear combination of both marginal models. -/
theorem tendsto_hybridGeneralKernel_superposition {E : Type*} (ω₁ ω₂ : ℝ)
    {ϕ₁ ϕ₂ : E → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} (h : E)
    (hint₁ : IntegrableOn (fun u : ℝ ↦ ϕ₁ h u * g₁ u) (Ioi 0))
    (hint₂ : IntegrableOn (fun u : ℝ ↦ ϕ₂ h u * g₂ u) (Ioi 0)) :
    Tendsto (fun p : ℝ × ℝ ↦ hybridGeneralKernel ω₁ ω₂ p.1 p.2 ϕ₁ ϕ₂ g₁ g₂ h)
      (atTop ×ˢ 𝓝[>] 0)
      (𝓝 (ω₁ * (∫ u in Ioi (0 : ℝ), ϕ₁ h u * g₁ u) +
        ω₂ * (∫ u in Ioi (0 : ℝ), ϕ₂ h u * g₂ u))) := by
  simpa [hybridGeneralKernel_def] using
    (((tendsto_setIntegral_Ioc_zero_atTop hint₁).comp tendsto_fst).const_mul ω₁).add
      (((tendsto_setIntegral_Ioi_nhdsGT_zero hint₂).comp tendsto_snd).const_mul ω₂)

end BridgeAndSuperposition

end Papers.arxiv_2301_05602

end
