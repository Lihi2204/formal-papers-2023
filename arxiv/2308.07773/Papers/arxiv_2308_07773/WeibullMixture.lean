module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex E. Kossovsky, Wayne M. Lawton, "A
   Mathematical Analysis of Benford's Law and its Generalization", arXiv:2308.07773 (v1),
   https://arxiv.org/abs/2308.07773. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2308_07773.Distributions
public import Mathlib.Probability.Distributions.Exponential
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
public import TauCeti.Probability.Distributions.Weibull.Basic
public import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
public import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Weibull Exponential Characterization and Mixture Representation

This module formalizes Section 5, Second Lemma of Kossovsky and Lawton, *A Mathematical Analysis
of Benford's Law and its Generalization* (`arXiv:2308.07773v1`), characterizing when a Weibull law
with shape `k = 1 / β` is exponential (`β = 1`), constructing an explicit continuous strictly
positive exponential-mixture density for every `β > 1` via the positive stable subordinator
density, proving almost-everywhere uniqueness of representing densities, and establishing sharp
nonexistence at `β = 1` (atomic Dirac mixture) and for every `0 < β < 1` (non-monotone Weibull
density), yielding the complete `1 < β` equivalence.

## Main definitions

* `Papers.arxiv_2308_07773.weibullMixtureDensity`: the explicit continuous probability density
  `y ↦ ProbabilityTheory.stableSubDensity (2 / β) (lam ^ (-(1 / β))) y` on `(0, ∞)` whose
  exponential mixture reproduces the Weibull density `weibullPDFReal (1 / β) lam` for `β > 1`.

## Main results

* `Papers.arxiv_2308_07773.weibullMeasure_inv_eq_expMeasure_iff`,
  `Papers.arxiv_2308_07773.weibullPDFReal_inv_eq_exp_density_iff`,
  `Papers.arxiv_2308_07773.exists_expMeasure_eq_weibullMeasure_inv_iff`, and
  `Papers.arxiv_2308_07773.exists_exp_density_eq_weibullPDFReal_inv_iff`: for `β > 0`, the
  Weibull distribution with shape `1 / β` and scale `e^{-μ}` is exponential (with rate `e^μ` or
  any positive rate `r > 0`) if and only if `β = 1`.
* `Papers.arxiv_2308_07773.existsUnique_weibull_survival_laplace_measure`,
  `Papers.arxiv_2308_07773.weibull_exp_mixture_laplace_eq_survival`, and
  `Papers.arxiv_2308_07773.weibull_exp_mixture_density_unique_ae`: for `1 ≤ β` and `0 < lam`,
  the Weibull survival function `x ↦ exp (-(x / lam)^{1 / β})` has a unique Laplace-representing
  probability measure on `ℝ≥0`, and any representing density `f` on `(0, ∞)` is unique almost
  everywhere.
* `Papers.arxiv_2308_07773.continuous_weibullMixtureDensity`,
  `Papers.arxiv_2308_07773.weibullMixtureDensity_pos`,
  `Papers.arxiv_2308_07773.integral_weibullMixtureDensity_Ioi`,
  `Papers.arxiv_2308_07773.laplace_weibullMixtureDensity`,
  `Papers.arxiv_2308_07773.weibullPDFReal_eq_exp_mixture_weibullMixtureDensity`, and
  `Papers.arxiv_2308_07773.exists_weibull_exp_mixture_density`: for every `1 < β` and `0 < lam`,
  `weibullMixtureDensity β lam` is a continuous, strictly positive probability density on `(0, ∞)`
  representing `weibullPDFReal (1 / β) lam` as an exponential mixture, unique almost everywhere.
* `Papers.arxiv_2308_07773.not_exists_weibull_exp_mixture_density_one`: at `β = 1`, no Lebesgue
  density represents the exponential distribution as a mixture (the unique representing measure is
  the Dirac mass at `lam⁻¹`).
* `Papers.arxiv_2308_07773.not_exists_weibull_exp_mixture_of_lt_one`,
  `Papers.arxiv_2308_07773.counterexample_weibull_exp_mixture_beta_lt_one`, and
  `Papers.arxiv_2308_07773.exists_weibull_exp_mixture_density_iff`: for every `0 < β < 1` and
  `0 < lam`, no nonnegative function `f` represents `weibullPDFReal (1 / β) lam` as an exponential
  mixture; consequently, a measurable nonnegative probability density representing
  `weibullPDFReal (1 / β) lam` as an exponential mixture exists if and only if `1 < β`.

## Source correspondence

* Section 5, Lemma 4 and Equation (23) (lines 551--560): `weibullMeasure_inv_eq_expMeasure_iff`,
  `weibullPDFReal_inv_eq_exp_density_iff`, `exists_expMeasure_eq_weibullMeasure_inv_iff`,
  `exists_exp_density_eq_weibullPDFReal_inv_iff`,
  `existsUnique_weibull_survival_laplace_measure`, `weibull_exp_mixture_laplace_eq_survival`,
  `weibull_exp_mixture_density_unique_ae`, `weibullMixtureDensity`, `weibullMixtureDensity_def`,
  `continuous_weibullMixtureDensity`, `measurable_weibullMixtureDensity`,
  `weibullMixtureDensity_pos`, `integral_weibullMixtureDensity_Ioi`,
  `laplace_weibullMixtureDensity`, `weibullPDFReal_eq_exp_mixture_weibullMixtureDensity`,
  `exists_weibull_exp_mixture_density`, `not_exists_weibull_exp_mixture_density_one`,
  `not_exists_weibull_exp_mixture_of_lt_one`, `counterexample_weibull_exp_mixture_beta_lt_one`,
  `exists_weibull_exp_mixture_density_iff`.

## Implementation notes

All proofs in this module are unconditionally verified under standard Lean axioms by reusing the
Weibull, Hausdorff--Bernstein--Widder, Laplace-determinacy, and positive stable-subordinator
theories from `Mathlib`, `TauCeti`, and `PaperLib`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_07773

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Exponential Characterization of Weibull Laws -/

/-- For `β > 0`, the Weibull law with shape `1 / β` and scale `e^{-μ}` equals the exponential law
with rate `e^μ` if and only if `β = 1`. -/
theorem weibullMeasure_inv_eq_expMeasure_iff {μ β : ℝ} (hβ : 0 < β) :
    TauCeti.Probability.weibullMeasure (1 / β) (Real.exp (-μ)) =
      ProbabilityTheory.expMeasure (Real.exp μ) ↔ β = 1 := by
  have hexp : ProbabilityTheory.expMeasure (Real.exp μ) =
      TauCeti.Probability.weibullMeasure 1 (Real.exp (-μ)) := by
    rw [TauCeti.Probability.weibullMeasure_one_eq_expMeasure, Real.exp_neg, inv_inv]
  constructor
  · intro h
    rw [hexp] at h
    have hk : 0 < 1 / β := one_div_pos.mpr hβ
    have hlam : 0 < Real.exp (-μ) := Real.exp_pos (-μ)
    let x₀ : ℝ := Real.exp 1 * Real.exp (-μ)
    have hx₀ : 0 < x₀ := mul_pos (Real.exp_pos 1) hlam
    have htail := congrArg (fun ν : Measure ℝ ↦ ν.real (Set.Ioi x₀)) h
    rw [TauCeti.Probability.measureReal_Ioi_weibullMeasure hk hlam hx₀,
      TauCeti.Probability.measureReal_Ioi_weibullMeasure one_pos hlam hx₀] at htail
    have hdiv : x₀ / Real.exp (-μ) = Real.exp 1 := mul_div_cancel_right₀ _ hlam.ne'
    rw [hdiv, Real.rpow_one, ← Real.exp_mul, one_mul] at htail
    have h1 : 1 / β = 1 := Real.exp_injective (neg_injective (Real.exp_injective htail))
    exact ((div_eq_one_iff_eq hβ.ne').mp h1).symm
  · rintro rfl
    rw [div_self one_ne_zero, hexp]

/-- For `β > 0`, the Weibull density with shape `1 / β` and scale `e^{-μ}` agrees on `(0, ∞)` with
the exponential density `x ↦ e^μ exp(-e^μ x)` if and only if `β = 1`. -/
theorem weibullPDFReal_inv_eq_exp_density_iff {μ β : ℝ} (hβ : 0 < β) :
    (∀ x > 0, TauCeti.Probability.weibullPDFReal (1 / β) (Real.exp (-μ)) x =
      Real.exp μ * Real.exp (-Real.exp μ * x)) ↔ β = 1 := by
  have hk : 0 < 1 / β := one_div_pos.mpr hβ
  have hlam : 0 < Real.exp (-μ) := Real.exp_pos (-μ)
  constructor
  · intro h
    have hx₀ := h (Real.exp (-μ)) hlam
    rw [TauCeti.Probability.weibullPDFReal_of_pos hk hlam hlam, div_self hlam.ne',
      Real.one_rpow, Real.one_rpow, mul_one, div_eq_mul_inv (1 / β), Real.exp_neg, inv_inv,
      neg_mul, mul_inv_cancel₀ (Real.exp_ne_zero μ)] at hx₀
    have hpos : 0 < Real.exp μ * Real.exp (-1) := by positivity
    have h1 : 1 / β = 1 := by nlinarith
    exact ((div_eq_one_iff_eq hβ.ne').mp h1).symm
  · rintro rfl x hx
    rw [div_self one_ne_zero, TauCeti.Probability.weibullPDFReal_of_pos one_pos hlam hx,
      sub_self, Real.rpow_zero, mul_one, Real.rpow_one, one_div, Real.exp_neg, inv_inv,
      div_eq_mul_inv, inv_inv, neg_mul, mul_comm x (Real.exp μ)]

/-- For `β > 0`, the Weibull law with shape `1 / β` and scale `e^{-μ}` equals some exponential
law `ProbabilityTheory.expMeasure r` (`r > 0`) if and only if `β = 1`. -/
theorem exists_expMeasure_eq_weibullMeasure_inv_iff {μ β : ℝ} (hβ : 0 < β) :
    (∃ r : ℝ, 0 < r ∧
      TauCeti.Probability.weibullMeasure (1 / β) (Real.exp (-μ)) =
        ProbabilityTheory.expMeasure r) ↔ β = 1 := by
  constructor
  · rintro ⟨r, hr, h⟩
    have hexp : ProbabilityTheory.expMeasure r = TauCeti.Probability.weibullMeasure 1 r⁻¹ := by
      rw [TauCeti.Probability.weibullMeasure_one_eq_expMeasure, inv_inv]
    have hk : 0 < 1 / β := one_div_pos.mpr hβ
    have hlam : 0 < Real.exp (-μ) := Real.exp_pos (-μ)
    have htail := congrArg (fun ν : Measure ℝ ↦ ν.real (Set.Ioi (Real.exp (-μ)))) (h.trans hexp)
    rw [TauCeti.Probability.measureReal_Ioi_weibullMeasure hk hlam hlam,
      TauCeti.Probability.measureReal_Ioi_weibullMeasure one_pos (inv_pos.mpr hr) hlam,
      div_self hlam.ne', Real.one_rpow, Real.rpow_one, div_inv_eq_mul] at htail
    have hmul : Real.exp (-μ) * r = 1 := (neg_injective (Real.exp_injective htail)).symm
    have hr_eq : r = Real.exp μ := by
      have h1 := congrArg (Real.exp μ * ·) hmul
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at h1
      exact h1
    rw [hr_eq] at h
    exact (weibullMeasure_inv_eq_expMeasure_iff hβ).mp h
  · rintro rfl
    exact ⟨Real.exp μ, Real.exp_pos μ, (weibullMeasure_inv_eq_expMeasure_iff hβ).mpr rfl⟩

/-- For `β > 0`, the Weibull density with shape `1 / β` and scale `e^{-μ}` agrees on `(0, ∞)` with
some exponential density `x ↦ r * exp (-r * x)` (`r > 0`) if and only if `β = 1`. -/
theorem exists_exp_density_eq_weibullPDFReal_inv_iff {μ β : ℝ} (hβ : 0 < β) :
    (∃ r : ℝ, 0 < r ∧
      ∀ x > 0, TauCeti.Probability.weibullPDFReal (1 / β) (Real.exp (-μ)) x =
        r * Real.exp (-r * x)) ↔ β = 1 := by
  constructor
  · rintro ⟨r, hr, h⟩
    have hmeas : TauCeti.Probability.weibullMeasure (1 / β) (Real.exp (-μ)) =
        ProbabilityTheory.expMeasure r := by
      have hexp : ProbabilityTheory.expMeasure r = TauCeti.Probability.weibullMeasure 1 r⁻¹ := by
        rw [TauCeti.Probability.weibullMeasure_one_eq_expMeasure, inv_inv]
      rw [hexp, TauCeti.Probability.weibullMeasure_def, TauCeti.Probability.weibullMeasure_def]
      refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
      rw [TauCeti.Probability.weibullPDF_eq_ofReal, TauCeti.Probability.weibullPDF_eq_ofReal]
      by_cases hx : 0 < x
      · rw [h x hx, TauCeti.Probability.weibullPDFReal_of_pos one_pos (inv_pos.mpr hr) hx,
          sub_self, Real.rpow_zero, mul_one, Real.rpow_one, one_div, inv_inv, div_inv_eq_mul,
          neg_mul, mul_comm x r]
      · rw [TauCeti.Probability.weibullPDFReal_of_nonpos (le_of_not_gt hx),
          TauCeti.Probability.weibullPDFReal_of_nonpos (le_of_not_gt hx)]
    exact (exists_expMeasure_eq_weibullMeasure_inv_iff hβ).mp ⟨r, hr, hmeas⟩
  · rintro rfl
    exact ⟨Real.exp μ, Real.exp_pos μ, (weibullPDFReal_inv_eq_exp_density_iff hβ).mpr rfl⟩

/-! ### Hausdorff--Bernstein--Widder Laplace Representation and Uniqueness -/

private lemma isContinuousCompletelyMonotoneOnIoi_weibull_survival {β lam : ℝ}
    (hβ : 1 ≤ β) (hlam : 0 < lam) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun x : ℝ ↦ Real.exp (-(x / lam) ^ (1 / β))) := by
  have hs0 : 0 ≤ 1 / β := by positivity
  have hs1 : 1 / β ≤ 1 := div_le_one_of_le₀ hβ (by positivity)
  have hc : 0 ≤ (lam ^ (1 / β))⁻¹ := by positivity
  have hcm := TauCeti.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow hc hs0 hs1
  refine hcm.congr fun x hx ↦ ?_
  dsimp only
  rw [Real.div_rpow (Set.mem_Ici.mp hx) hlam.le, div_eq_inv_mul, neg_mul]

private lemma hasDerivAt_weibull_survival {β lam x : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t / lam) ^ (1 / β)))
      (-TauCeti.Probability.weibullPDFReal (1 / β) lam x) x := by
  have hk : 0 < 1 / β := one_div_pos.mpr hβ
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / lam) (1 / lam) x := by
    simpa using (hasDerivAt_id x).div_const lam
  have hrpow : HasDerivAt (fun t : ℝ ↦ (t / lam) ^ (1 / β))
      (1 / β * (x / lam) ^ (1 / β - 1) * (1 / lam)) x := by
    have h0 := hdiv.rpow_const (p := 1 / β) (Or.inl (div_pos hx hlam).ne')
    exact h0.congr_deriv (by ring)
  have hneg : HasDerivAt (fun t : ℝ ↦ -(t / lam) ^ (1 / β))
      (-(1 / β * (x / lam) ^ (1 / β - 1) * (1 / lam))) x := hrpow.neg
  refine hneg.exp.congr_deriv ?_
  rw [TauCeti.Probability.weibullPDFReal_of_pos hk hlam hx]
  ring

private lemma hasDerivAt_laplaceTransform_of_pos (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (TauCeti.laplaceTransform ν)
      (-∫ y : ℝ≥0, (y : ℝ) * Real.exp (-(x * (y : ℝ))) ∂ν) x := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ interior (integrableExpSet (fun y : ℝ≥0 ↦ -(y : ℝ)) ν) := by
    have h1 : Set.Ioi (0 : ℝ) ⊆ integrableExpSet (fun y : ℝ≥0 ↦ -(y : ℝ)) ν := fun u hu ↦ by
      have hint := TauCeti.integrable_exp_neg_mul ν (Set.mem_Ioi.mp hu).le
      simpa [integrableExpSet, mul_neg] using hint
    intro u hu
    exact interior_mono h1 (by rwa [interior_Ioi])
  have hmgf := ProbabilityTheory.hasDerivAt_mgf (hsub (Set.mem_Ioi.mpr hx))
  rw [← TauCeti.laplaceTransform_eq_mgf] at hmgf
  refine hmgf.congr_deriv ?_
  simp only [mul_neg, neg_mul, MeasureTheory.integral_neg]

/-- For `1 ≤ β` (so the Weibull shape `k = 1 / β` satisfies `0 < k ≤ 1`) and scale `lam > 0`, there
exists a unique finite measure `ν` on `ℝ≥0` representing the Weibull survival function
`x ↦ exp (-(x / lam)^{1 / β})` via the Laplace transform on `[0, ∞)`. Moreover, `ν` is a
probability measure and for every `x > 0`,
`weibullPDFReal (1 / β) lam x = -deriv (laplaceTransform ν) x = ∫ y, y * exp (-(x * y)) ∂ν`. -/
theorem existsUnique_weibull_survival_laplace_measure {β lam : ℝ} (hβ : 1 ≤ β) (hlam : 0 < lam) :
    (∃! ν : Measure ℝ≥0,
      TauCeti.RepresentsLaplace ν (fun x : ℝ ↦ Real.exp (-(x / lam) ^ (1 / β)))) ∧
    ∀ ν : Measure ℝ≥0,
      TauCeti.RepresentsLaplace ν (fun x : ℝ ↦ Real.exp (-(x / lam) ^ (1 / β))) →
        IsProbabilityMeasure ν ∧
        ∀ x > 0,
          TauCeti.Probability.weibullPDFReal (1 / β) lam x =
            -deriv (TauCeti.laplaceTransform ν) x ∧
          TauCeti.Probability.weibullPDFReal (1 / β) lam x =
            ∫ y : ℝ≥0, (y : ℝ) * Real.exp (-(x * (y : ℝ))) ∂ν := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hk_ne : (1 / β : ℝ) ≠ 0 := one_div_ne_zero hβ_pos.ne'
  refine ⟨(TauCeti.hausdorff_bernstein_widder_existsUnique _).mp
    (isContinuousCompletelyMonotoneOnIoi_weibull_survival hβ hlam), fun ν hν ↦ ?_⟩
  have : IsFiniteMeasure ν := hν.isFiniteMeasure
  have hprob : IsProbabilityMeasure ν := by
    rw [isProbabilityMeasure_iff_real]
    have h0 := hν.apply_zero
    simp only [zero_div, Real.zero_rpow hk_ne, neg_zero, Real.exp_zero] at h0
    exact h0.symm
  refine ⟨hprob, fun x hx ↦ ?_⟩
  have hderiv_lap : deriv (TauCeti.laplaceTransform ν) x =
      -∫ y : ℝ≥0, (y : ℝ) * Real.exp (-(x * (y : ℝ))) ∂ν :=
    (hasDerivAt_laplaceTransform_of_pos ν hx).deriv
  have heq_nhds : TauCeti.laplaceTransform ν =ᶠ[𝓝 x]
      fun t : ℝ ↦ Real.exp (-(t / lam) ^ (1 / β)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (hν.eq_laplaceTransform (Set.mem_Ioi.mp ht).le).symm
  have hderiv_surv : deriv (TauCeti.laplaceTransform ν) x =
      -TauCeti.Probability.weibullPDFReal (1 / β) lam x := by
    rw [heq_nhds.deriv_eq, (hasDerivAt_weibull_survival hβ_pos hlam hx).deriv]
  exact ⟨by linarith, by linarith⟩

private def densityLaplaceMeasure (f : ℝ → ℝ) : Measure ℝ≥0 :=
  ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun y ↦ ENNReal.ofReal (f y))).map Real.toNNReal

private lemma isFiniteMeasure_densityLaplaceMeasure {f : ℝ → ℝ}
    (hf_nonneg : ∀ y > 0, 0 ≤ f y)
    (hf_prob : ∫ y in Set.Ioi (0 : ℝ), f y = 1) :
    IsFiniteMeasure (densityLaplaceMeasure f) := by
  have hint : IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
    apply Integrable.of_integral_ne_zero
    rw [hf_prob]
    exact one_ne_zero
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using hf_nonneg y hy
  have hmass : ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      (fun y ↦ ENNReal.ofReal (f y))) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint hnn, hf_prob, ENNReal.ofReal_one]
  have : IsFiniteMeasure ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      (fun y ↦ ENNReal.ofReal (f y))) := ⟨by rw [hmass]; exact ENNReal.one_lt_top⟩
  unfold densityLaplaceMeasure
  exact Measure.isFiniteMeasure_map _ _

private lemma laplaceTransform_densityLaplaceMeasure {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ y > 0, 0 ≤ f y) (x : ℝ) :
    TauCeti.laplaceTransform (densityLaplaceMeasure f) x =
      ∫ y in Set.Ioi (0 : ℝ), f y * Real.exp (-y * x) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using hf_nonneg y hy
  rw [TauCeti.laplaceTransform_apply, densityLaplaceMeasure,
    MeasureTheory.integral_map measurable_real_toNNReal.aemeasurable (by fun_prop),
    TauCeti.Probability.integral_withDensity_ofReal hf_meas.aemeasurable hnn]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [smul_eq_mul, Real.coe_toNNReal y (Set.mem_Ioi.mp hy).le]
  congr 2
  ring

private lemma deriv_laplaceTransform_densityLaplaceMeasure {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ y > 0, 0 ≤ f y)
    (hf_prob : ∫ y in Set.Ioi (0 : ℝ), f y = 1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (TauCeti.laplaceTransform (densityLaplaceMeasure f))
      (-∫ y in Set.Ioi (0 : ℝ), y * f y * Real.exp (-y * x)) x := by
  have := isFiniteMeasure_densityLaplaceMeasure hf_nonneg hf_prob
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using hf_nonneg y hy
  refine (hasDerivAt_laplaceTransform_of_pos (densityLaplaceMeasure f) hx).congr_deriv ?_
  congr 1
  rw [densityLaplaceMeasure,
    MeasureTheory.integral_map measurable_real_toNNReal.aemeasurable (by fun_prop),
    TauCeti.Probability.integral_withDensity_ofReal hf_meas.aemeasurable hnn]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [smul_eq_mul, Real.coe_toNNReal y (Set.mem_Ioi.mp hy).le]
  have hexp : Real.exp (-(x * y)) = Real.exp (-y * x) := by
    congr 1
    ring
  rw [hexp]
  ring

private lemma map_coe_densityLaplaceMeasure (g : ℝ → ℝ) :
    (densityLaplaceMeasure g).map (fun z : ℝ≥0 ↦ (z : ℝ)) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (g y)) := by
  unfold densityLaplaceMeasure
  rw [Measure.map_map (by fun_prop) measurable_real_toNNReal]
  have hae : ((fun z : ℝ≥0 ↦ (z : ℝ)) ∘ Real.toNNReal) =ᵐ[
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (g y))] id := by
    refine withDensity_absolutelyContinuous _ _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact Real.coe_toNNReal y (Set.mem_Ioi.mp hy).le
  rw [Measure.map_congr hae, Measure.map_id]

/-- If `f : ℝ → ℝ` is a measurable nonnegative probability density on `(0, ∞)` representing the
Weibull density `weibullPDFReal (1 / β) lam` (`1 ≤ β`, `0 < lam`) as an exponential mixture
`q(x) = ∫_0^∞ y f(y) e^{-y x} dy` for `x > 0`, then its Laplace transform on `[0, ∞)` is the
Weibull survival function `exp (-(x / lam)^{1 / β})`. -/
theorem weibull_exp_mixture_laplace_eq_survival {β lam : ℝ} (hβ : 1 ≤ β) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y > 0, 0 ≤ f y)
    (hf_prob : ∫ y in Set.Ioi (0 : ℝ), f y = 1)
    (hf_mix : ∀ x > 0, TauCeti.Probability.weibullPDFReal (1 / β) lam x =
      ∫ y in Set.Ioi (0 : ℝ), y * f y * Real.exp (-y * x)) :
    ∀ x ≥ 0, ∫ y in Set.Ioi (0 : ℝ), f y * Real.exp (-y * x) =
      Real.exp (-(x / lam) ^ (1 / β)) := by
  have := isFiniteMeasure_densityLaplaceMeasure hf_nonneg hf_prob
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  let L := TauCeti.laplaceTransform (densityLaplaceMeasure f)
  let S := fun x : ℝ ↦ Real.exp (-(x / lam) ^ (1 / β))
  have hL_cont : ContinuousOn L (Set.Ici 0) :=
    TauCeti.continuousOn_Ici_laplaceTransform (densityLaplaceMeasure f)
  have hS_cont : ContinuousOn S (Set.Ici 0) :=
    (isContinuousCompletelyMonotoneOnIoi_weibull_survival hβ hlam).continuousOn
  have hderiv1 : ∀ u > 0, HasDerivAt (fun t ↦ L t - S t) 0 u := fun u hu ↦ by
    have h1 := deriv_laplaceTransform_densityLaplaceMeasure hf_meas hf_nonneg hf_prob hu
    have h2 := hasDerivAt_weibull_survival hβ_pos hlam hu
    exact (h1.sub h2).congr_deriv (by rw [hf_mix u hu]; ring)
  have hderiv2 : ∀ u > 0, HasDerivAt (fun t ↦ S t - L t) 0 u := fun u hu ↦ by
    have h1 := deriv_laplaceTransform_densityLaplaceMeasure hf_meas hf_nonneg hf_prob hu
    have h2 := hasDerivAt_weibull_survival hβ_pos hlam hu
    exact (h2.sub h1).congr_deriv (by rw [hf_mix u hu]; ring)
  have hanti1 : AntitoneOn (fun t ↦ L t - S t) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (hL_cont.sub hS_cont) ?_ ?_
    · rw [interior_Ici]
      exact fun u hu ↦ (hderiv1 u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      exact fun u hu ↦ by rw [(hderiv1 u hu).deriv]
  have hanti2 : AntitoneOn (fun t ↦ S t - L t) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (hS_cont.sub hL_cont) ?_ ?_
    · rw [interior_Ici]
      exact fun u hu ↦ (hderiv2 u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      exact fun u hu ↦ by rw [(hderiv2 u hu).deriv]
  have h0 : L 0 = S 0 := by
    dsimp [L, S]
    rw [laplaceTransform_densityLaplaceMeasure hf_meas hf_nonneg 0]
    simp only [mul_zero, Real.exp_zero, mul_one, hf_prob, zero_div,
      Real.zero_rpow (one_div_ne_zero hβ_pos.ne'), neg_zero]
  intro x hx
  rw [← laplaceTransform_densityLaplaceMeasure hf_meas hf_nonneg x]
  have hle1 := hanti1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hle2 := hanti2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only at hle1 hle2
  linarith

/-- If `f₁` and `f₂` are measurable nonnegative probability densities on `(0, ∞)` representing the
Weibull density `weibullPDFReal (1 / β) lam` (`1 ≤ β`, `0 < lam`) as an exponential mixture, then
their induced measures on `(0, ∞)` coincide and `f₁ =ᵐ[volume.restrict (Set.Ioi 0)] f₂`. -/
theorem weibull_exp_mixture_density_unique_ae {β lam : ℝ} (hβ : 1 ≤ β) (hlam : 0 < lam)
    {f₁ f₂ : ℝ → ℝ} (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hf₁_nonneg : ∀ y > 0, 0 ≤ f₁ y) (hf₂_nonneg : ∀ y > 0, 0 ≤ f₂ y)
    (hf₁_prob : ∫ y in Set.Ioi (0 : ℝ), f₁ y = 1)
    (hf₂_prob : ∫ y in Set.Ioi (0 : ℝ), f₂ y = 1)
    (hf₁_mix : ∀ x > 0, TauCeti.Probability.weibullPDFReal (1 / β) lam x =
      ∫ y in Set.Ioi (0 : ℝ), y * f₁ y * Real.exp (-y * x))
    (hf₂_mix : ∀ x > 0, TauCeti.Probability.weibullPDFReal (1 / β) lam x =
      ∫ y in Set.Ioi (0 : ℝ), y * f₂ y * Real.exp (-y * x)) :
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (f₁ y)) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (f₂ y)) ∧
    f₁ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f₂ := by
  have := isFiniteMeasure_densityLaplaceMeasure hf₁_nonneg hf₁_prob
  have := isFiniteMeasure_densityLaplaceMeasure hf₂_nonneg hf₂_prob
  have hlap1 := weibull_exp_mixture_laplace_eq_survival hβ hlam hf₁_meas hf₁_nonneg hf₁_prob hf₁_mix
  have hlap2 := weibull_exp_mixture_laplace_eq_survival hβ hlam hf₂_meas hf₂_nonneg hf₂_prob hf₂_mix
  have hmeas_eq : densityLaplaceMeasure f₁ = densityLaplaceMeasure f₂ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    simp_rw [neg_mul, ← TauCeti.laplaceTransform_apply,
      laplaceTransform_densityLaplaceMeasure hf₁_meas hf₁_nonneg t,
      laplaceTransform_densityLaplaceMeasure hf₂_meas hf₂_nonneg t, hlap1 t ht, hlap2 t ht]
  have hwith : (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (f₁ y)) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun y ↦ ENNReal.ofReal (f₂ y)) := by
    rw [← map_coe_densityLaplaceMeasure f₁, ← map_coe_densityLaplaceMeasure f₂, hmeas_eq]
  refine ⟨hwith, ?_⟩
  have haeENN := (withDensity_eq_iff_of_sigmaFinite
    hf₁_meas.ennreal_ofReal.aemeasurable hf₂_meas.ennreal_ofReal.aemeasurable).mp hwith
  filter_upwards [haeENN, ae_restrict_mem measurableSet_Ioi] with y hy hy_pos
  exact (ENNReal.ofReal_eq_ofReal_iff (hf₁_nonneg y hy_pos) (hf₂_nonneg y hy_pos)).mp hy

/-! ### Constructive Exponential-Mixture Density for `β > 1` -/

/-- Explicit continuous exponential-mixture density representing `weibullPDFReal (1 / β) lam` for
`β > 1` and `lam > 0`, constructed from the positive `(1 / β)`-stable subordinator density. -/
def weibullMixtureDensity (β lam y : ℝ) : ℝ :=
  ProbabilityTheory.stableSubDensity (2 / β) (lam ^ (-(1 / β))) y

/-- Definitional unfolding of `weibullMixtureDensity`. -/
theorem weibullMixtureDensity_def (β lam y : ℝ) :
    weibullMixtureDensity β lam y =
      ProbabilityTheory.stableSubDensity (2 / β) (lam ^ (-(1 / β))) y := by rfl

/-- `weibullMixtureDensity β lam` is continuous on `ℝ`. -/
theorem continuous_weibullMixtureDensity (β lam : ℝ) : Continuous (weibullMixtureDensity β lam) :=
  ProbabilityTheory.continuous_stableSubDensity (2 / β) (lam ^ (-(1 / β)))

/-- `weibullMixtureDensity β lam` is measurable on `ℝ`. -/
theorem measurable_weibullMixtureDensity (β lam : ℝ) : Measurable (weibullMixtureDensity β lam) :=
  ProbabilityTheory.measurable_stableSubDensity (2 / β) (lam ^ (-(1 / β)))

/-- For `1 < β` and `0 < lam`, `weibullMixtureDensity β lam` is strictly positive on `(0, ∞)`. -/
theorem weibullMixtureDensity_pos {β lam y : ℝ} (hβ : 1 < β) (hlam : 0 < lam) (hy : 0 < y) :
    0 < weibullMixtureDensity β lam y := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  exact (ProbabilityTheory.stableSubDensity_pos_iff (by positivity)
    ((div_lt_iff₀ hβ0).mpr (by linarith)) (Real.rpow_pos_of_pos hlam _)).mpr hy

/-- For `1 < β` and `0 < lam`, `weibullMixtureDensity β lam` integrates to `1` over `(0, ∞)`. -/
theorem integral_weibullMixtureDensity_Ioi {β lam : ℝ} (hβ : 1 < β) (hlam : 0 < lam) :
    ∫ y in Set.Ioi (0 : ℝ), weibullMixtureDensity β lam y = 1 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  exact ProbabilityTheory.setIntegral_stableSubDensity_Ioi (by positivity)
    ((div_lt_iff₀ hβ0).mpr (by linarith)) (Real.rpow_pos_of_pos hlam _)

/-- For `1 < β`, `0 < lam`, and `0 ≤ x`, the Laplace transform of `weibullMixtureDensity β lam`
equals the Weibull survival function `exp (-(x / lam)^{1 / β})`. -/
theorem laplace_weibullMixtureDensity {β lam x : ℝ} (hβ : 1 < β) (hlam : 0 < lam) (hx : 0 ≤ x) :
    ∫ y in Set.Ioi (0 : ℝ), weibullMixtureDensity β lam y * Real.exp (-y * x) =
      Real.exp (-(x / lam) ^ (1 / β)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hlap := ProbabilityTheory.laplace_stableSubDensity
    (α := 2 / β) (t := lam ^ (-(1 / β))) (by positivity)
    ((div_lt_iff₀ hβ0).mpr (by linarith)) (Real.rpow_pos_of_pos hlam _) hx
  have hcongr : (∫ y in Set.Ioi (0 : ℝ), weibullMixtureDensity β lam y * Real.exp (-y * x)) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(x * s)) *
        ProbabilityTheory.stableSubDensity (2 / β) (lam ^ (-(1 / β))) s := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [weibullMixtureDensity_def, mul_comm]; congr 2; ring
  rw [hcongr, hlap, show (2 / β) / 2 = 1 / β by ring, Real.rpow_neg hlam.le,
    Real.div_rpow hx hlam.le]
  congr 1; ring

/-- For `1 < β`, `0 < lam`, and `0 < x`, the Weibull density `weibullPDFReal (1 / β) lam x` is
represented as the exponential mixture of `weibullMixtureDensity β lam`. -/
theorem weibullPDFReal_eq_exp_mixture_weibullMixtureDensity {β lam x : ℝ} (hβ : 1 < β)
    (hlam : 0 < lam) (hx : 0 < x) :
    TauCeti.Probability.weibullPDFReal (1 / β) lam x =
      ∫ y in Set.Ioi (0 : ℝ), y * weibullMixtureDensity β lam y * Real.exp (-y * x) := by
  have hmeas := measurable_weibullMixtureDensity β lam
  have hnn : ∀ y > 0, 0 ≤ weibullMixtureDensity β lam y := fun y hy ↦
    (weibullMixtureDensity_pos hβ hlam hy).le
  have hderiv1 := deriv_laplaceTransform_densityLaplaceMeasure hmeas hnn
    (integral_weibullMixtureDensity_Ioi hβ hlam) hx
  have hderiv2 := hasDerivAt_weibull_survival (zero_lt_one.trans hβ) hlam hx
  have heq : TauCeti.laplaceTransform (densityLaplaceMeasure (weibullMixtureDensity β lam)) =ᶠ[𝓝 x]
      fun t : ℝ ↦ Real.exp (-(t / lam) ^ (1 / β)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [laplaceTransform_densityLaplaceMeasure hmeas hnn t,
      laplace_weibullMixtureDensity hβ hlam (Set.mem_Ioi.mp ht).le]
  have hEqDeriv := heq.deriv_eq
  rw [hderiv1.deriv, hderiv2.deriv] at hEqDeriv
  linarith

/-- For every `1 < β` and `0 < lam`, there exists a continuous strictly positive probability
density `f` on `(0, ∞)` representing `weibullPDFReal (1 / β) lam` as an exponential mixture
`q(x) = ∫_0^∞ y f(y) e^{-y x} dy`, and any measurable nonnegative representing density agrees with
`f` almost everywhere on `(0, ∞)`. -/
theorem exists_weibull_exp_mixture_density {β lam : ℝ} (hβ : 1 < β) (hlam : 0 < lam) :
    ∃ f : ℝ → ℝ,
      Continuous f ∧
      (∀ y > 0, 0 < f y) ∧
      (∫ y in Set.Ioi (0 : ℝ), f y = 1) ∧
      (∀ x > 0, TauCeti.Probability.weibullPDFReal (1 / β) lam x =
        ∫ y in Set.Ioi (0 : ℝ), y * f y * Real.exp (-y * x)) ∧
      ∀ g : ℝ → ℝ, Measurable g → (∀ y > 0, 0 ≤ g y) →
        (∫ y in Set.Ioi (0 : ℝ), g y = 1) →
        (∀ x > 0, TauCeti.Probability.weibullPDFReal (1 / β) lam x =
          ∫ y in Set.Ioi (0 : ℝ), y * g y * Real.exp (-y * x)) →
        g =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
  refine ⟨weibullMixtureDensity β lam, continuous_weibullMixtureDensity β lam,
    fun y hy ↦ weibullMixtureDensity_pos hβ hlam hy,
    integral_weibullMixtureDensity_Ioi hβ hlam,
    fun x hx ↦ weibullPDFReal_eq_exp_mixture_weibullMixtureDensity hβ hlam hx,
    fun g hg_meas hg_nn hg_prob hg_mix ↦
      (weibull_exp_mixture_density_unique_ae hβ.le hlam hg_meas
        (measurable_weibullMixtureDensity β lam) hg_nn
        (fun y hy ↦ (weibullMixtureDensity_pos hβ hlam hy).le)
        hg_prob (integral_weibullMixtureDensity_Ioi hβ hlam) hg_mix
        (fun x hx ↦ weibullPDFReal_eq_exp_mixture_weibullMixtureDensity hβ hlam hx)).2⟩

/-! ### Sharp Nonexistence of Mixture Densities at `β = 1` and `β < 1` -/

/-- At `β = 1` (`k = 1`), the unique probability measure on `ℝ≥0` representing the exponential
survival function `exp (-x / lam)` as a Laplace transform is the Dirac mass at `lam⁻¹`, so no
measurable nonnegative Lebesgue density `f` on `(0, ∞)` can represent `weibullPDFReal (1 / 1) lam`
as an exponential mixture. -/
theorem not_exists_weibull_exp_mixture_density_one {lam : ℝ} (hlam : 0 < lam) :
    ¬ ∃ f : ℝ → ℝ,
      Measurable f ∧
      (∀ y > 0, 0 ≤ f y) ∧
      (∫ y in Set.Ioi (0 : ℝ), f y = 1) ∧
      (∀ x > 0, TauCeti.Probability.weibullPDFReal (1 / 1) lam x =
        ∫ y in Set.Ioi (0 : ℝ), y * f y * Real.exp (-y * x)) := by
  rintro ⟨f, hf_meas, hf_nn, hf_prob, hf_mix⟩
  have := isFiniteMeasure_densityLaplaceMeasure hf_nn hf_prob
  have hlap := weibull_exp_mixture_laplace_eq_survival le_rfl hlam hf_meas hf_nn hf_prob hf_mix
  let a : ℝ≥0 := ⟨lam⁻¹, (inv_pos.mpr hlam).le⟩
  have hmeas_eq : densityLaplaceMeasure f = Measure.dirac a := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    simp_rw [neg_mul, ← TauCeti.laplaceTransform_apply,
      laplaceTransform_densityLaplaceMeasure hf_meas hf_nn t, hlap t ht,
      TauCeti.laplaceTransform_apply, MeasureTheory.integral_dirac]
    simp only [a, div_self one_ne_zero, Real.rpow_one, div_eq_mul_inv]; rfl
  have hpush := congrArg (Measure.map (fun z : ℝ≥0 ↦ (z : ℝ))) hmeas_eq
  rw [map_coe_densityLaplaceMeasure f, Measure.map_dirac a] at hpush
  have hsing := congrArg (fun ν : Measure ℝ ↦ ν {lam⁻¹}) hpush
  have hzero : ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      (fun y ↦ ENNReal.ofReal (f y))) {lam⁻¹} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton _)]
    have hvol : (volume.restrict (Set.Ioi (0 : ℝ))) {lam⁻¹} = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
    rw [setLIntegral_measure_zero _ _ hvol]
  rw [hzero, Measure.dirac_apply_of_mem (show (a : ℝ) ∈ ({lam⁻¹} : Set ℝ) from rfl)] at hsing
  exact zero_ne_one hsing

/-- At `β = 1 / 2 ∈ (0, 1)` and scale `λ = 1` (`μ = 0`), the Weibull shape is `k = 1 / β = 2 > 1`
and the Weibull density satisfies `q(1 / 4) < q(1 / 2)`, whereas any nonnegative exponential
mixture `∫_0^∞ y f(y) e^{-y x} dy` with `f ≥ 0` on `(0, ∞)` is antitone on `(0, ∞)`. Hence no
nonnegative density `f` can represent `weibullPDFReal (1 / (1 / 2)) 1` on `(0, ∞)`. -/
theorem counterexample_weibull_exp_mixture_beta_lt_one :
    ¬ ∃ f : ℝ → ℝ, (∀ y > 0, 0 ≤ f y) ∧
      (∀ x > 0, IntegrableOn (fun y ↦ y * f y * Real.exp (-y * x)) (Set.Ioi 0)) ∧
      (∀ x > 0, TauCeti.Probability.weibullPDFReal (1 / (1 / 2 : ℝ)) 1 x =
        ∫ y in Set.Ioi 0, y * f y * Real.exp (-y * x)) := by
  rintro ⟨f, hf_nonneg, hf_int, hf_eq⟩
  have hmono : ∫ y in Set.Ioi 0, y * f y * Real.exp (-y * (1 / 2 : ℝ)) ≤
      ∫ y in Set.Ioi 0, y * f y * Real.exp (-y * (1 / 4 : ℝ)) := by
    refine MeasureTheory.setIntegral_mono_on (hf_int (1 / 2) (by norm_num))
      (hf_int (1 / 4) (by norm_num)) measurableSet_Ioi fun y hy ↦ ?_
    have hy_pos : 0 < y := Set.mem_Ioi.mp hy
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (mul_nonneg hy_pos.le (hf_nonneg y hy_pos))
  rw [← hf_eq (1 / 2) (by norm_num), ← hf_eq (1 / 4) (by norm_num),
    show (1 / (1 / 2 : ℝ)) = 2 by norm_num,
    TauCeti.Probability.weibullPDFReal_of_pos (by norm_num) one_pos (by norm_num),
    TauCeti.Probability.weibullPDFReal_of_pos (by norm_num) one_pos (by norm_num)] at hmono
  have h14 : (2 / 1 : ℝ) * (1 / 4 / 1) ^ (2 - 1 : ℝ) * Real.exp (-(1 / 4 / 1) ^ (2 : ℝ)) =
      (1 / 2 : ℝ) * Real.exp (-(1 / 16 : ℝ)) := by norm_num
  have h12 : (2 / 1 : ℝ) * (1 / 2 / 1) ^ (2 - 1 : ℝ) * Real.exp (-(1 / 2 / 1) ^ (2 : ℝ)) =
      Real.exp (-(1 / 4 : ℝ)) := by norm_num
  rw [h14, h12] at hmono
  have hexp16 : Real.exp (-(1 / 16 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hexp4 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.one_sub_le_exp_neg (1 / 4 : ℝ)]
  linarith

/-- For every `0 < β < 1` (so the Weibull shape `k = 1 / β > 1`) and `0 < lam`, the Weibull
density `weibullPDFReal (1 / β) lam` fails to be antitone on `(0, ∞)` (specifically
`q(exp (-2 / (1 / β - 1)) * lam) < q(lam)`), whereas any nonnegative exponential mixture
`∫_0^∞ y f(y) e^{-y x} dy` is antitone on `(0, ∞)`. Hence no nonnegative function `f` on `(0, ∞)`
can represent `weibullPDFReal (1 / β) lam` as an exponential mixture. -/
theorem not_exists_weibull_exp_mixture_of_lt_one {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) :
    ¬ ∃ f : ℝ → ℝ, (∀ y > 0, 0 ≤ f y) ∧
      ∀ x > 0, TauCeti.Probability.weibullPDFReal (1 / β) lam x =
        ∫ y in Set.Ioi (0 : ℝ), y * f y * Real.exp (-y * x) := by
  rintro ⟨f, hf_nonneg, hf_eq⟩
  let k : ℝ := 1 / β
  have hk1 : 1 < k := one_lt_one_div hβ0 hβ1
  have hk0 : 0 < k := zero_lt_one.trans hk1
  have hk_sub : 0 < k - 1 := sub_pos.mpr hk1
  let r : ℝ := Real.exp (-2 / (k - 1))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hk_sub)
  let x₁ : ℝ := r * lam
  have hx₁ : 0 < x₁ := mul_pos hr0 hlam
  have hx₁_lt : x₁ < lam := mul_lt_of_lt_one_left hlam hr1
  have hint : ∀ x > 0, IntegrableOn (fun y ↦ y * f y * Real.exp (-y * x)) (Set.Ioi 0) := by
    intro x hx
    refine Integrable.of_integral_ne_zero ?_
    rw [← hf_eq x hx, TauCeti.Probability.weibullPDFReal_of_pos hk0 hlam hx]
    positivity
  have hmono : ∫ y in Set.Ioi (0 : ℝ), y * f y * Real.exp (-y * lam) ≤
      ∫ y in Set.Ioi (0 : ℝ), y * f y * Real.exp (-y * x₁) := by
    refine MeasureTheory.setIntegral_mono_on (hint lam hlam) (hint x₁ hx₁) measurableSet_Ioi
      fun y hy ↦ ?_
    have hy_pos : 0 < y := Set.mem_Ioi.mp hy
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (mul_nonneg hy_pos.le (hf_nonneg y hy_pos))
  rw [← hf_eq lam hlam, ← hf_eq x₁ hx₁,
    TauCeti.Probability.weibullPDFReal_of_pos hk0 hlam hlam,
    TauCeti.Probability.weibullPDFReal_of_pos hk0 hlam hx₁] at hmono
  have hdiv₁ : x₁ / lam = r := mul_div_cancel_right₀ r hlam.ne'
  have hdiv₂ : lam / lam = 1 := div_self hlam.ne'
  rw [hdiv₁, hdiv₂, Real.one_rpow, Real.one_rpow, mul_one] at hmono
  have hrpow : r ^ (k - 1) = Real.exp (-2) := by
    dsimp [r]
    rw [← Real.exp_mul, div_mul_cancel₀ _ hk_sub.ne']
  have hexp_rk : Real.exp (-(r ^ k)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hr0.le k))
  have hbound₁ : k / lam * r ^ (k - 1) * Real.exp (-(r ^ k)) ≤ k / lam * Real.exp (-2) := by
    rw [hrpow]
    exact mul_le_of_le_one_right (mul_nonneg (div_pos hk0 hlam).le (Real.exp_pos _).le) hexp_rk
  have hlt : Real.exp (-2 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  have hlt_kl : k / lam * Real.exp (-2) < k / lam * Real.exp (-1) :=
    mul_lt_mul_of_pos_left hlt (div_pos hk0 hlam)
  linarith

/-- For `β > 0` and `lam > 0`, the Weibull density `weibullPDFReal (1 / β) lam` is represented
as an exponential mixture `q(x) = ∫_0^∞ y f(y) e^{-y x} dy` (`x > 0`) for some measurable
nonnegative probability density `f` on `(0, ∞)` if and only if `1 < β`. -/
theorem exists_weibull_exp_mixture_density_iff {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) :
    (∃ f : ℝ → ℝ,
      Measurable f ∧
      (∀ y > 0, 0 ≤ f y) ∧
      (∫ y in Set.Ioi (0 : ℝ), f y = 1) ∧
      (∀ x > 0, TauCeti.Probability.weibullPDFReal (1 / β) lam x =
        ∫ y in Set.Ioi (0 : ℝ), y * f y * Real.exp (-y * x))) ↔ 1 < β := by
  constructor
  · rintro ⟨f, hf_meas, hf_nn, hf_prob, hf_mix⟩
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | rfl
    · exact not_exists_weibull_exp_mixture_of_lt_one hβ hlt hlam ⟨f, hf_nn, hf_mix⟩
    · exact not_exists_weibull_exp_mixture_density_one hlam ⟨f, hf_meas, hf_nn, hf_prob, hf_mix⟩
  · intro hgt
    rcases exists_weibull_exp_mixture_density hgt hlam with
      ⟨f, hf_cont, hf_pos, hf_prob, hf_mix, -⟩
    exact ⟨f, hf_cont.measurable, fun y hy ↦ (hf_pos y hy).le, hf_prob, hf_mix⟩

end Papers.arxiv_2308_07773
