module

/- Source paper attribution (adapted work):
   Adapted from: Pavlina K. Jordanova, Mladen Savov, Assen Tchorbadjieff, and Milan Stehlík,
   "Mixed Poisson process with Stacy mixing variable - Working version",
   arXiv:2303.10226 (v1), https://arxiv.org/abs/2303.10226.
   Copyright (c) 2023 Pavlina K. Jordanova, Mladen Savov, Assen Tchorbadjieff, Milan Stehlík,
   licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: provided "as-is" without warranties of any kind (CC BY 4.0, Sec. 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Analysis.SpecialFunctions.KratzelFunction.Basic
public import TauCeti.Probability.Distributions.GeneralizedGamma.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic

import PaperLib.Analysis.SpecialFunctions.KratzelFunction.MellinLaplace
import PaperLib.Probability.Distributions.ConjugateDisintegration
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.GeneralizedGamma.PDF
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Mixed Poisson-Stacy Laws, Ordered/Increment Vector Laws, and Bayes Posteriors

Discrete probability laws and Bayesian posterior kernels from Section 3 of Jordanova, Savov,
Tchorbadjieff, and Stehlík (`arXiv:2303.10226v1`):

1. **Mixed Poisson-Stacy univariate law** (`mpStacyPMFReal`, `mpStacyMeasure`): Krätzel-function
   probability mass function, representation as `TauCeti.Probability.mixedPoissonMeasure` mixed by
   `TauCeti.Probability.generalizedGammaMeasure α c β⁻¹` (and under positive rate scaling `u > 0`),
   normalization to a probability measure, and specialization at `c = 1` to
   `TauCeti.Probability.negativeBinomialMeasure α (β / (u + β))`.
2. **Ordered ($O_{PS}$) and Mixed ($M_{PS}$) Poisson-Stacy vector laws**
   (`poissonIncrementStep`, `mixedPoissonStacyVecPMFReal`, `mixedPoissonStacyVecNatMeasure`,
   `mixedPoissonStacyVecMeasure`, `orderedPoissonStacyNatPMFReal`, `orderedPoissonStacyPMFReal`,
   `orderedPoissonStacyNatMeasure`, `orderedPoissonStacyMeasure`): multivariate joint count and
   increment laws on `Fin n → ℕ` and `Fin n → ℤ`, together with the generalized-Gamma mixture
   representation of independent Poisson increments.
3. **Cumulative-sum and adjacent-difference equivalence** (`diffVec`, `partialSumVec`,
   `natDiffVec`, `natPartialSumVec`): linear bijection between ordered count vectors (`O_{PS}`) and
   increment vectors (`M_{PS}`) on both `Fin n → ℤ` and `Fin n → ℕ`.
4. **Discrete-observation Bayes posterior kernel** (`clampedScaledPoissonKernel`,
   `mpStacyPosteriorPDFReal`, `mpStacyPosteriorKernel`): Markov posterior kernel, joint Bayes
   composition-product reversal, and closed-form posterior mean in terms of `Real.kratzel`.

## Main declarations

* `Papers.arxiv_2303_10226.mpStacyPMFReal`, `Papers.arxiv_2303_10226.mpStacyMeasure`,
  `Papers.arxiv_2303_10226.mpStacyMeasure_eq_mixedPoissonMeasure`,
  `Papers.arxiv_2303_10226.isProbabilityMeasure_mpStacyMeasure`,
  `Papers.arxiv_2303_10226.mpStacyMeasure_one_eq_negativeBinomialMeasure`
* `Papers.arxiv_2303_10226.poissonIncrementStep`,
  `Papers.arxiv_2303_10226.mixedPoissonStacyVecPMFReal`,
  `Papers.arxiv_2303_10226.mixedPoissonStacyVecNatMeasure`,
  `Papers.arxiv_2303_10226.mixedPoissonStacyVecMeasure`,
  `Papers.arxiv_2303_10226.orderedPoissonStacyPMFReal`,
  `Papers.arxiv_2303_10226.orderedPoissonStacyNatMeasure`,
  `Papers.arxiv_2303_10226.orderedPoissonStacyMeasure`
* `Papers.arxiv_2303_10226.diffVec`, `Papers.arxiv_2303_10226.partialSumVec`,
  `Papers.arxiv_2303_10226.map_diffVec_orderedPoissonStacyMeasure`,
  `Papers.arxiv_2303_10226.map_partialSumVec_mixedPoissonStacyVecMeasure`
* `Papers.arxiv_2303_10226.clampedScaledPoissonKernel`,
  `Papers.arxiv_2303_10226.mpStacyPosteriorPDFReal`,
  `Papers.arxiv_2303_10226.mpStacyPosteriorKernel`,
  `Papers.arxiv_2303_10226.map_swap_compProd_mpStacyPosteriorKernel`,
  `Papers.arxiv_2303_10226.integral_id_mpStacyPosteriorKernel`

## Source correspondence

* `arXiv_2023.tex`, Section 3:
  - `\label{Def:5}`, `\label{MixedPoissonStacy}` (lines 312–316) and Note 2 (line 348):
    `mpStacyPMFReal`, `mpStacyMeasure`, `mpStacyMeasure_eq_mixedPoissonMeasure`,
    `mpStacyPMFReal_one`, `mpStacyMeasure_one_eq_negativeBinomialMeasure`.
  - `\label{Def:7}` (lines 350–353) and `\label{Def:8}` (lines 356–359):
    `orderedPoissonStacyNatPMFReal`, `orderedPoissonStacyPMFReal`,
    `orderedPoissonStacyNatMeasure`, `orderedPoissonStacyMeasure`,
    `mixedPoissonStacyVecPMFReal`, `mixedPoissonStacyVecNatMeasure`,
    `mixedPoissonStacyVecMeasure`, `bind_generalizedGammaMeasure_pi_poissonMeasure`.
  - Propositions 1 and 2 (lines 362–366): `map_diffVec_orderedPoissonStacyMeasure`,
    `hasLaw_diffVec_of_orderedPoissonStacyMeasure`,
    `hasLaw_natDiffVec_of_orderedPoissonStacyNatMeasure`,
    `map_partialSumVec_mixedPoissonStacyVecMeasure`,
    `hasLaw_partialSumVec_of_mixedPoissonStacyVecMeasure`,
    `hasLaw_natPartialSumVec_of_mixedPoissonStacyVecNatMeasure`.
  - Conditional posterior density and regression (lines 380–383):
    `mpStacyPosteriorPDFReal`, `mpStacyPosteriorKernel`,
    `map_swap_compProd_mpStacyPosteriorKernel`, `integral_id_mpStacyPosteriorKernel`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_10226

open ProbabilityTheory

/-! ### Shared Stacy generalized-Gamma density and Krätzel domain helpers -/

private lemma stacy_kratzel_domain {α c m : ℝ} (hα : 0 < α) (hc : c ≠ 0) (hm : 0 ≤ m) :
    0 < -c ∨ -c * α - m < 0 := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · exact Or.inl (neg_pos.mpr hc_neg)
  · have hca : 0 < c * α := mul_pos hc_pos hα
    exact Or.inr (by linarith)

private lemma stacy_laplace_domain {α c : ℝ} (hα : 0 < α) (hc : c ≠ 0) (k : ℕ) :
    c < 0 ∨ 0 < c * α + (k : ℝ) := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · exact Or.inl hneg
  · have : 0 < c * α := mul_pos hpos hα
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact Or.inr (by linarith)

private lemma generalizedGammaPDFReal_stacy_eq {α β c x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hx : 0 < x) :
    TauCeti.Probability.generalizedGammaPDFReal α c β⁻¹ x =
      |c| * β ^ (c * α) / Real.Gamma α * x ^ (c * α - 1) * Real.exp (-((β * x) ^ c)) := by
  rw [TauCeti.Probability.generalizedGammaPDFReal_of_pos hα hc (inv_pos.mpr hβ) hx,
    div_inv_eq_mul, mul_comm x β, mul_comm α c, Real.mul_rpow hβ.le hx.le]
  have hb : (|c| / (β⁻¹ * Real.Gamma α)) * β ^ (c * α - 1) = |c| * β ^ (c * α) / Real.Gamma α := by
    have hpow : β * β ^ (c * α - 1) = β ^ (c * α) := by
      calc β * β ^ (c * α - 1) = β ^ (1 : ℝ) * β ^ (c * α - 1) := by rw [Real.rpow_one]
        _ = β ^ (c * α) := by rw [← Real.rpow_add hβ]; ring_nf
    calc (|c| / (β⁻¹ * Real.Gamma α)) * β ^ (c * α - 1)
        = |c| * (β * β ^ (c * α - 1)) / Real.Gamma α := by field_simp [hβ.ne']
      _ = |c| * β ^ (c * α) / Real.Gamma α := by rw [hpow]
  linear_combination Real.exp (-((β * x) ^ c)) * x ^ (c * α - 1) * hb

/-! ### 1. Mixed Poisson-Stacy Univariate Distribution (Definition 5) -/

/-- Probability mass function of the Mixed Poisson-Stacy law `MPStacy(α, β, c)` at `n : ℕ`
(zero outside the valid parameter domain `0 < α ∧ 0 < β ∧ c ≠ 0`). -/
def mpStacyPMFReal (α β c : ℝ) (n : ℕ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ c ≠ 0 then
    |c| / ((n.factorial : ℝ) * β ^ n * Real.Gamma α) *
      Real.kratzel (-c) (-c * α - (n : ℝ)) (1 / β)
  else 0

theorem mpStacyPMFReal_def (α β c : ℝ) (n : ℕ) :
    mpStacyPMFReal α β c n =
      if 0 < α ∧ 0 < β ∧ c ≠ 0 then
        |c| / ((n.factorial : ℝ) * β ^ n * Real.Gamma α) *
          Real.kratzel (-c) (-c * α - (n : ℝ)) (1 / β)
      else 0 := by rfl

@[simp, grind =]
theorem mpStacyPMFReal_of_valid {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (n : ℕ) :
    mpStacyPMFReal α β c n =
      |c| / ((n.factorial : ℝ) * β ^ n * Real.Gamma α) *
        Real.kratzel (-c) (-c * α - (n : ℝ)) (1 / β) := by
  rw [mpStacyPMFReal_def, ite_eq_left ⟨hα, hβ, hc⟩]

/-- Nonnegativity of `mpStacyPMFReal` for all parameters and counts. -/
theorem mpStacyPMFReal_nonneg (α β c : ℝ) (n : ℕ) : 0 ≤ mpStacyPMFReal α β c n := by
  rw [mpStacyPMFReal_def]
  split_ifs with h
  · obtain ⟨hα, hβ, _⟩ := h
    exact mul_nonneg (div_nonneg (abs_nonneg c)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ.le n))
        (Real.Gamma_pos_of_pos hα).le))
      (Real.kratzel_nonneg _ _ _)
  · exact le_rfl

/-- Strict positivity of `mpStacyPMFReal α β c n` on the valid parameter domain. -/
theorem mpStacyPMFReal_pos {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (n : ℕ) :
    0 < mpStacyPMFReal α β c n := by
  rw [mpStacyPMFReal_of_valid hα hβ hc]
  have hden : 0 < (n.factorial : ℝ) * β ^ n * Real.Gamma α :=
    mul_pos (mul_pos (Nat.cast_pos.mpr n.factorial_pos) (pow_pos hβ n)) (Real.Gamma_pos_of_pos hα)
  exact mul_pos (div_pos (abs_pos.mpr hc) hden)
    (Real.kratzel_pos_of_pos (one_div_pos.mpr hβ) (stacy_kratzel_domain hα hc (Nat.cast_nonneg n)))

/-- Mixed Poisson-Stacy measure on `ℕ` with point masses `mpStacyPMFReal α β c n`. -/
def mpStacyMeasure (α β c : ℝ) : Measure ℕ :=
  Measure.sum (fun n : ℕ ↦ ENNReal.ofReal (mpStacyPMFReal α β c n) • Measure.dirac n)

theorem mpStacyMeasure_def (α β c : ℝ) :
    mpStacyMeasure α β c =
      Measure.sum (fun n : ℕ ↦ ENNReal.ofReal (mpStacyPMFReal α β c n) • Measure.dirac n) := by rfl

@[simp]
theorem mpStacyMeasure_singleton (α β c : ℝ) (n : ℕ) :
    mpStacyMeasure α β c {n} = ENNReal.ofReal (mpStacyPMFReal α β c n) := by
  rw [mpStacyMeasure_def, Measure.sum_smul_dirac_singleton]

@[simp]
theorem mpStacyMeasure_real_singleton (α β c : ℝ) (n : ℕ) :
    (mpStacyMeasure α β c).real {n} = mpStacyPMFReal α β c n := by
  rw [measureReal_def, mpStacyMeasure_singleton,
    ENNReal.toReal_ofReal (mpStacyPMFReal_nonneg _ _ _ _)]

/-- Mixture representation: for `0 < α`, `0 < β`, and `c ≠ 0`, `mpStacyMeasure α β c` coincides
with `TauCeti.Probability.mixedPoissonMeasure` mixed by the Stacy law
`(TauCeti.Probability.generalizedGammaMeasure α c β⁻¹).map Real.toNNReal`. -/
theorem mpStacyMeasure_eq_mixedPoissonMeasure {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    mpStacyMeasure α β c =
      TauCeti.Probability.mixedPoissonMeasure
        ((TauCeti.Probability.generalizedGammaMeasure α c β⁻¹).map Real.toNNReal) := by
  rw [mpStacyMeasure_def,
    ← Measure.sum_smul_dirac (TauCeti.Probability.mixedPoissonMeasure
      ((TauCeti.Probability.generalizedGammaMeasure α c β⁻¹).map Real.toNNReal))]
  congr 1; funext n; congr 1
  rw [TauCeti.Probability.mixedPoissonMeasure_singleton,
    lintegral_map (by fun_prop) measurable_real_toNNReal,
    TauCeti.Probability.generalizedGammaMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _
      (TauCeti.Probability.measurable_generalizedGammaPDF α c β⁻¹) (by fun_prop)]
  have hsupp : (∫⁻ x : ℝ, (TauCeti.Probability.generalizedGammaPDF α c β⁻¹ * fun (x : ℝ) ↦
        ENNReal.ofReal (Real.exp (-(x.toNNReal : ℝ)) * (x.toNNReal : ℝ) ^ n / n.factorial)) x) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal
        ((|c| * β ^ (c * α) / ((n.factorial : ℝ) * Real.Gamma α)) *
          (x ^ (c * α + (n : ℝ) - 1) * Real.exp (-((β * x) ^ c) - 1 * x))) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply, TauCeti.Probability.generalizedGammaPDF_eq_ofReal]
    by_cases hx : 0 < x
    · rw [indicator_of_mem hx, generalizedGammaPDFReal_stacy_eq hα hβ hc hx,
        Real.coe_toNNReal x hx.le,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ |c| * β ^ (c * α) / Real.Gamma α *
          x ^ (c * α - 1) * Real.exp (-((β * x) ^ c)))]
      congr 1
      have hpow : x ^ (c * α - 1) * x ^ n = x ^ (c * α + (n : ℝ) - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hx]; congr 1; ring
      have hexp : Real.exp (-((β * x) ^ c)) * Real.exp (-x) =
          Real.exp (-((β * x) ^ c) - 1 * x) := by
        rw [← Real.exp_add]; congr 1; ring
      calc |c| * β ^ (c * α) / Real.Gamma α * x ^ (c * α - 1) * Real.exp (-((β * x) ^ c)) *
            (Real.exp (-x) * x ^ n / n.factorial)
          = (|c| * β ^ (c * α) / ((n.factorial : ℝ) * Real.Gamma α)) *
              ((x ^ (c * α - 1) * x ^ n) * (Real.exp (-((β * x) ^ c)) * Real.exp (-x))) := by ring
        _ = _ := by rw [hpow, hexp]
    · rw [indicator_of_notMem hx,
        TauCeti.Probability.generalizedGammaPDFReal_of_nonpos (not_lt.mp hx),
        ENNReal.ofReal_zero, zero_mul]
  have hint := (Real.integrableOn_rpow_mul_exp_neg_rpow_sub_mul hβ hc zero_lt_one
    (stacy_laplace_domain hα hc n)).const_mul
      (|c| * β ^ (c * α) / ((n.factorial : ℝ) * Real.Gamma α))
  rw [hsupp, ← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_const_mul, Real.integral_Ioi_stacy_laplace_nat hα hβ hc n zero_lt_one,
      mpStacyPMFReal_of_valid hα hβ hc]
    have hb : β ^ (c * α) * β ^ (-(c * α + (n : ℝ))) = (β ^ n)⁻¹ := by
      rw [← Real.rpow_add hβ, show c * α + -(c * α + (n : ℝ)) = -(n : ℝ) by ring,
        Real.rpow_neg hβ.le, Real.rpow_natCast]
    symm
    calc |c| * β ^ (c * α) / ((n.factorial : ℝ) * Real.Gamma α) *
          (β ^ (-(c * α + (n : ℝ))) * Real.kratzel (-c) (-c * α - (n : ℝ)) (1 / β))
        = |c| * (β ^ (c * α) * β ^ (-(c * α + (n : ℝ)))) /
            ((n.factorial : ℝ) * Real.Gamma α) *
            Real.kratzel (-c) (-c * α - (n : ℝ)) (1 / β) := by ring
      _ = |c| / ((n.factorial : ℝ) * β ^ n * Real.Gamma α) *
            Real.kratzel (-c) (-c * α - (n : ℝ)) (1 / β) := by
          rw [hb]; field_simp [hβ.ne']
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x (hx : 0 < x) ↦ mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_pos_of_pos hx _).le (Real.exp_pos _).le)

/-- For `0 < α`, `0 < β`, and `c ≠ 0`, `mpStacyMeasure α β c` is a probability measure. -/
theorem isProbabilityMeasure_mpStacyMeasure {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    IsProbabilityMeasure (mpStacyMeasure α β c) := by
  rw [mpStacyMeasure_eq_mixedPoissonMeasure hα hβ hc]
  have : IsProbabilityMeasure (TauCeti.Probability.generalizedGammaMeasure α c β⁻¹) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure hα hc (inv_pos.mpr hβ)
  have : IsProbabilityMeasure
      ((TauCeti.Probability.generalizedGammaMeasure α c β⁻¹).map Real.toNNReal) :=
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  infer_instance

/-- The Mixed Poisson-Stacy PMF sums to `1` on the valid parameter domain. -/
theorem tsum_mpStacyPMFReal {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) :
    ∑' n : ℕ, mpStacyPMFReal α β c n = 1 := by
  have : IsProbabilityMeasure (mpStacyMeasure α β c) :=
    isProbabilityMeasure_mpStacyMeasure hα hβ hc
  have huniv : mpStacyMeasure α β c Set.univ = 1 := measure_univ
  rw [mpStacyMeasure_def, Measure.sum_apply _ MeasurableSet.univ] at huniv
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one] at huniv
  have htr := congrArg ENNReal.toReal huniv
  rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top, ENNReal.toReal_one] at htr
  simpa [ENNReal.toReal_ofReal (mpStacyPMFReal_nonneg α β c _)] using htr

/-- Scaled-rate mixture identity: scaling the Stacy rate by `0 < u` produces
`mpStacyMeasure α (β / u) c`. -/
theorem mixedPoissonMeasure_map_mul_generalizedGammaMeasure {α β c u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hu : 0 < u) :
    TauCeti.Probability.mixedPoissonMeasure
        ((TauCeti.Probability.generalizedGammaMeasure α c β⁻¹).map (fun x ↦ (x * u).toNNReal)) =
      mpStacyMeasure α (β / u) c := by
  rw [mpStacyMeasure_eq_mixedPoissonMeasure hα (div_pos hβ hu) hc]
  congr 1
  have hcomp : (fun x : ℝ ↦ (x * u).toNNReal) = Real.toNNReal ∘ (fun x ↦ u * x) := by
    ext x; simp [mul_comm]
  rw [hcomp, ← Measure.map_map measurable_real_toNNReal (measurable_const_mul u),
    TauCeti.Probability.generalizedGammaMeasure_map_const_mul hu, inv_div, div_eq_mul_inv]

/-- Negative Binomial specialization (`c = 1`): `mpStacyMeasure α (β / u) 1` equals
`TauCeti.Probability.negativeBinomialMeasure α (β / (u + β))` for `0 < α`, `0 < β`, `0 < u`. -/
theorem mpStacyMeasure_one_eq_negativeBinomialMeasure {α β u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hu : 0 < u) :
    mpStacyMeasure α (β / u) 1 =
      TauCeti.Probability.negativeBinomialMeasure α (β / (u + β)) := by
  have hub : 0 < u + β := add_pos hu hβ
  have hp : 0 < β / (u + β) := div_pos hβ hub
  have hp1 : β / (u + β) < 1 := (div_lt_one hub).mpr (by linarith)
  have hrate : (β / (u + β)) / (1 - β / (u + β)) = β / u := by
    field_simp [hub.ne', hu.ne']; ring
  rw [mpStacyMeasure_eq_mixedPoissonMeasure hα (div_pos hβ hu) one_ne_zero,
    TauCeti.Probability.generalizedGammaMeasure_one hα (inv_pos.mpr (div_pos hβ hu)), inv_inv,
    ← hrate, TauCeti.Probability.mixedPoissonMeasure_map_toNNReal_gammaMeasure hα hp hp1]

/-- Negative Binomial PMF specialization (`c = 1`, Section 3 Note 2): for `0 < α`, `0 < β`,
`0 < u`, `mpStacyPMFReal α (β / u) 1 n` equals the Pólya / Negative Binomial mass. -/
theorem mpStacyPMFReal_one {α β u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hu : 0 < u) (n : ℕ) :
    mpStacyPMFReal α (β / u) 1 n =
      Real.Gamma ((n : ℝ) + α) / ((n.factorial : ℝ) * Real.Gamma α) *
        (u / (u + β)) ^ n * (β / (u + β)) ^ α := by
  have hub : 0 < u + β := add_pos hu hβ
  have hp : 0 < β / (u + β) := div_pos hβ hub
  have hp1 : β / (u + β) ≤ 1 := ((div_lt_one hub).mpr (by linarith)).le
  have h1mp : 1 - β / (u + β) = u / (u + β) := by field_simp [hub.ne']; ring
  have heq := congrArg (fun μ : Measure ℕ ↦ μ.real {n})
    (mpStacyMeasure_one_eq_negativeBinomialMeasure hα hβ hu)
  rw [mpStacyMeasure_real_singleton, measureReal_def,
    TauCeti.Probability.negativeBinomialMeasure_singleton hα.le hp hp1 n,
    TauCeti.Probability.negativeBinomialWeight_toReal hα.le hp.le hp1 n,
    TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hα.ne' n, h1mp,
    Real.rpow_eq_pow] at heq
  rw [heq]; ring

/-! ### 2. Ordered ($O_{PS}$) and Mixed ($M_{PS}$) Poisson-Stacy Vector Laws (Definitions 7 & 8) -/

/-- Adjacent rate increments `λ₁, λ₂ - λ₁, ..., λₙ - λₙ₋₁` of `lam : Fin n → ℝ`. -/
def poissonIncrementStep {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  if _ : (i : ℕ) = 0 then lam i else lam i - lam ⟨(i : ℕ) - 1, by omega⟩

theorem poissonIncrementStep_def {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) :
    poissonIncrementStep lam i =
      if _ : (i : ℕ) = 0 then lam i else lam i - lam ⟨(i : ℕ) - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem poissonIncrementStep_zero {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) :
    poissonIncrementStep lam ⟨0, hn⟩ = lam ⟨0, hn⟩ := by
  simp [poissonIncrementStep_def]

theorem poissonIncrementStep_pos {n : ℕ} {lam : Fin n → ℝ} {hn : 0 < n}
    (h0 : 0 < lam ⟨0, hn⟩) (hmono : StrictMono lam) (i : Fin n) :
    0 < poissonIncrementStep lam i := by
  rw [poissonIncrementStep_def]
  split_ifs with hi
  · rwa [show i = ⟨0, hn⟩ from Fin.ext hi]
  · exact sub_pos.mpr (hmono (Fin.lt_def.mpr (by dsimp; omega)))

theorem poissonIncrementStep_nonneg {n : ℕ} {lam : Fin n → ℝ} {hn : 0 < n}
    (h0 : 0 ≤ lam ⟨0, hn⟩) (hmono : Monotone lam) (i : Fin n) :
    0 ≤ poissonIncrementStep lam i := by
  rw [poissonIncrementStep_def]
  split_ifs with hi
  · rwa [show i = ⟨0, hn⟩ from Fin.ext hi]
  · exact sub_nonneg.mpr (hmono (Fin.le_def.mpr (by dsimp; omega)))

/-- Telescoping partial sums of `poissonIncrementStep lam` recover `lam`. -/
theorem sum_poissonIncrementStep_le {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n with j ≤ i, poissonIncrementStep lam j) = lam i := by
  obtain ⟨r, hr⟩ := i
  induction r with
  | zero =>
    have hset : ({j : Fin n | j ≤ ⟨0, hr⟩} : Finset (Fin n)) = {⟨0, hr⟩} := by
      ext j; simp [Fin.ext_iff, Fin.le_def]
    rw [hset, Finset.sum_singleton, poissonIncrementStep_zero hr]
  | succ r ih =>
    have hr' : r < n := Nat.lt_of_succ_lt hr
    have hset : ({j : Fin n | j ≤ ⟨r + 1, hr⟩} : Finset (Fin n)) =
        insert ⟨r + 1, hr⟩ ({j : Fin n | j ≤ ⟨r, hr'⟩} : Finset (Fin n)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.le_def]; omega
    have hnot : (⟨r + 1, hr⟩ : Fin n) ∉ ({j : Fin n | j ≤ ⟨r, hr'⟩} : Finset (Fin n)) := by
      simp [Fin.le_def]
    rw [hset, Finset.sum_insert hnot, ih hr', poissonIncrementStep_def,
      dite_eq_right (Nat.succ_ne_zero r)]
    simp

/-- Full sum of `poissonIncrementStep lam` over `Fin n` (`0 < n`) equals `lam ⟨n - 1, _⟩`. -/
theorem sum_poissonIncrementStep {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) :
    ∑ i : Fin n, poissonIncrementStep lam i = lam ⟨n - 1, by omega⟩ := by
  have huniv : (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨n - 1, by omega⟩) := by
    ext j; simp [Fin.le_def]; omega
  calc ∑ i : Fin n, poissonIncrementStep lam i
      = ∑ j ∈ (Finset.univ : Finset (Fin n)), poissonIncrementStep lam j := rfl
    _ = ∑ j : Fin n with j ≤ ⟨n - 1, by omega⟩, poissonIncrementStep lam j := by rw [← huniv]
    _ = lam ⟨n - 1, by omega⟩ := sum_poissonIncrementStep_le lam ⟨n - 1, by omega⟩

/-- Joint probability mass function of the Mixed Poisson-Stacy increment vector law
`M_PS(α, β, c; λ₁, ..., λₙ)` on `Fin n → ℕ` (`\label{Def:8}`). -/
def mixedPoissonStacyVecPMFReal (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) (m : Fin n → ℕ) : ℝ :=
  if hn : 0 < n then
    if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < lam ⟨0, hn⟩ ∧ StrictMono lam then
      |c| * (∏ i : Fin n, poissonIncrementStep lam i ^ m i) /
        (β ^ (∑ i : Fin n, m i) * (∏ i : Fin n, ((m i).factorial : ℝ)) * Real.Gamma α) *
        Real.kratzel (-c) (-c * α - ∑ i : Fin n, (m i : ℝ)) (lam ⟨n - 1, by omega⟩ / β)
    else 0
  else 0

theorem mixedPoissonStacyVecPMFReal_def (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ)
    (m : Fin n → ℕ) :
    mixedPoissonStacyVecPMFReal n α β c lam m =
      if hn : 0 < n then
        if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < lam ⟨0, hn⟩ ∧ StrictMono lam then
          |c| * (∏ i : Fin n, poissonIncrementStep lam i ^ m i) /
            (β ^ (∑ i : Fin n, m i) * (∏ i : Fin n, ((m i).factorial : ℝ)) * Real.Gamma α) *
            Real.kratzel (-c) (-c * α - ∑ i : Fin n, (m i : ℝ)) (lam ⟨n - 1, by omega⟩ / β)
        else 0
      else 0 := by rfl

@[simp, grind =]
theorem mixedPoissonStacyVecPMFReal_of_valid {n : ℕ} (hn : 0 < n) {α β c : ℝ} {lam : Fin n → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam0 : 0 < lam ⟨0, hn⟩) (hmono : StrictMono lam)
    (m : Fin n → ℕ) :
    mixedPoissonStacyVecPMFReal n α β c lam m =
      |c| * (∏ i : Fin n, poissonIncrementStep lam i ^ m i) /
        (β ^ (∑ i : Fin n, m i) * (∏ i : Fin n, ((m i).factorial : ℝ)) * Real.Gamma α) *
        Real.kratzel (-c) (-c * α - ∑ i : Fin n, (m i : ℝ)) (lam ⟨n - 1, by omega⟩ / β) := by
  rw [mixedPoissonStacyVecPMFReal_def, dite_eq_left hn, ite_eq_left ⟨hα, hβ, hc, hlam0, hmono⟩]

theorem mixedPoissonStacyVecPMFReal_nonneg (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ)
    (m : Fin n → ℕ) : 0 ≤ mixedPoissonStacyVecPMFReal n α β c lam m := by
  rw [mixedPoissonStacyVecPMFReal_def]
  split_ifs with hn hv
  · obtain ⟨hα, hβ, _, hlam0, hmono⟩ := hv
    exact mul_nonneg (div_nonneg
      (mul_nonneg (abs_nonneg c) (Finset.prod_nonneg fun i _ ↦
        pow_nonneg (poissonIncrementStep_pos hlam0 hmono i).le _))
      (mul_nonneg (mul_nonneg (pow_nonneg hβ.le _)
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)) (Real.Gamma_pos_of_pos hα).le))
      (Real.kratzel_nonneg _ _ _)
  · exact le_rfl
  · exact le_rfl

/-- `ℕ`-valued Mixed Poisson-Stacy increment vector measure on `Fin n → ℕ`. -/
def mixedPoissonStacyVecNatMeasure (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) : Measure (Fin n → ℕ) :=
  Measure.sum (fun m : Fin n → ℕ ↦
    ENNReal.ofReal (mixedPoissonStacyVecPMFReal n α β c lam m) • Measure.dirac m)

theorem mixedPoissonStacyVecNatMeasure_def (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) :
    mixedPoissonStacyVecNatMeasure n α β c lam =
      Measure.sum (fun m : Fin n → ℕ ↦
        ENNReal.ofReal (mixedPoissonStacyVecPMFReal n α β c lam m) • Measure.dirac m) := by rfl

@[simp]
theorem mixedPoissonStacyVecNatMeasure_singleton (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ)
    (m : Fin n → ℕ) :
    mixedPoissonStacyVecNatMeasure n α β c lam {m} =
      ENNReal.ofReal (mixedPoissonStacyVecPMFReal n α β c lam m) := by
  rw [mixedPoissonStacyVecNatMeasure_def, Measure.sum_smul_dirac_singleton]

/-- `ℤ`-valued Mixed Poisson-Stacy increment vector measure on `Fin n → ℤ` (`\label{Def:8}`),
assigning mass `mixedPoissonStacyVecPMFReal` on `∀ i, 0 ≤ k i` and `0` otherwise. -/
def mixedPoissonStacyVecMeasure (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) : Measure (Fin n → ℤ) :=
  Measure.sum (fun k : Fin n → ℤ ↦
    ENNReal.ofReal (if ∀ i, 0 ≤ k i then
      mixedPoissonStacyVecPMFReal n α β c lam (fun i ↦ (k i).natAbs) else 0) • Measure.dirac k)

theorem mixedPoissonStacyVecMeasure_def (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) :
    mixedPoissonStacyVecMeasure n α β c lam =
      Measure.sum (fun k : Fin n → ℤ ↦
        ENNReal.ofReal (if ∀ i, 0 ≤ k i then
          mixedPoissonStacyVecPMFReal n α β c lam (fun i ↦ (k i).natAbs) else 0) •
          Measure.dirac k) := by rfl

@[simp]
theorem mixedPoissonStacyVecMeasure_singleton (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ)
    (k : Fin n → ℤ) :
    mixedPoissonStacyVecMeasure n α β c lam {k} =
      ENNReal.ofReal (if ∀ i, 0 ≤ k i then
        mixedPoissonStacyVecPMFReal n α β c lam (fun i ↦ (k i).natAbs) else 0) := by
  rw [mixedPoissonStacyVecMeasure_def, Measure.sum_smul_dirac_singleton]

/-- Pushing `mixedPoissonStacyVecNatMeasure` forward along coordinatewise `ℕ → ℤ` coercion yields
`mixedPoissonStacyVecMeasure`. -/
theorem map_natCast_mixedPoissonStacyVecNatMeasure (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) :
    (mixedPoissonStacyVecNatMeasure n α β c lam).map (fun (m : Fin n → ℕ) (i : Fin n) ↦ (m i : ℤ)) =
      mixedPoissonStacyVecMeasure n α β c lam := by
  let castVec : (Fin n → ℕ) → (Fin n → ℤ) := fun m i ↦ (m i : ℤ)
  rw [← Measure.sum_smul_dirac ((mixedPoissonStacyVecNatMeasure n α β c lam).map castVec),
    mixedPoissonStacyVecMeasure_def]
  congr 1; funext k; congr 1
  rw [Measure.map_apply (.of_discrete) (measurableSet_singleton k)]
  by_cases hk : ∀ i, 0 ≤ k i
  · rw [ite_eq_left hk]
    have hpre : castVec ⁻¹' {k} = {fun i ↦ (k i).natAbs} := by
      ext m; simp only [mem_preimage, mem_singleton_iff, funext_iff, castVec]
      exact ⟨fun h i ↦ by rw [← h i, Int.natAbs_natCast],
        fun h i ↦ by rw [h i, Int.natAbs_of_nonneg (hk i)]⟩
    rw [hpre, mixedPoissonStacyVecNatMeasure_singleton]
  · rw [ite_eq_right hk, ENNReal.ofReal_zero]
    have hpre : castVec ⁻¹' {k} = ∅ := by
      ext m; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h; exact hk fun i ↦ h ▸ Nat.cast_nonneg (m i)
    simp [hpre]

private lemma measurable_pi_poisson_step {n : ℕ} (lam : Fin n → ℝ) :
    Measurable (fun x : ℝ ↦
      Measure.pi fun i : Fin n ↦ poissonMeasure (x * poissonIncrementStep lam i).toNNReal) := by
  let ν (i : Fin n) (x : ℝ) : ProbabilityMeasure ℕ :=
    ⟨poissonMeasure (x * poissonIncrementStep lam i).toNNReal, inferInstance⟩
  have hν (i : Fin n) : Measurable (ν i) :=
    (TauCeti.Probability.measurable_poissonMeasure.comp
      (measurable_real_toNNReal.comp (measurable_id.mul_const _))).subtype_mk
  exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure ν hν

/-- Relaxed-monotonicity singleton mass of the Stacy-mixed independent Poisson increment product:
for `0 < n`, `0 < α`, `0 < β`, `c ≠ 0`, `0 ≤ lam ⟨0, hn⟩`, `Monotone lam`, and
`0 < lam ⟨n - 1, _⟩`, the singleton mass at `m : Fin n → ℕ` evaluates to the Krätzel formula. -/
theorem bind_generalizedGammaMeasure_pi_poissonMeasure_singleton_of_monotone
    {n : ℕ} (hn : 0 < n) {α β c : ℝ} {lam : Fin n → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hlam0 : 0 ≤ lam ⟨0, hn⟩) (hmono : Monotone lam)
    (hlast : 0 < lam ⟨n - 1, by omega⟩) (m : Fin n → ℕ) :
    ((TauCeti.Probability.generalizedGammaMeasure α c β⁻¹).bind
      (fun x ↦ Measure.pi fun i : Fin n ↦
        poissonMeasure (x * poissonIncrementStep lam i).toNNReal)) {m} =
      ENNReal.ofReal (|c| * (∏ i : Fin n, poissonIncrementStep lam i ^ m i) /
        (β ^ (∑ i : Fin n, m i) * (∏ i : Fin n, ((m i).factorial : ℝ)) * Real.Gamma α) *
        Real.kratzel (-c) (-c * α - ∑ i : Fin n, (m i : ℝ)) (lam ⟨n - 1, by omega⟩ / β)) := by
  have hmeas := measurable_pi_poisson_step lam
  have heval_meas : Measurable (fun x : ℝ ↦
      (Measure.pi fun i : Fin n ↦
        poissonMeasure (x * poissonIncrementStep lam i).toNNReal) {m}) :=
    (Measure.measurable_coe (measurableSet_singleton m)).comp hmeas
  rw [Measure.bind_apply (measurableSet_singleton m) hmeas.aemeasurable,
    TauCeti.Probability.generalizedGammaMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _
      (TauCeti.Probability.measurable_generalizedGammaPDF α c β⁻¹) heval_meas]
  let C : ℝ := |c| * β ^ (c * α) * (∏ i : Fin n, poissonIncrementStep lam i ^ m i) /
    ((∏ i : Fin n, ((m i).factorial : ℝ)) * Real.Gamma α)
  have hC_nonneg : 0 ≤ C := div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg c)
    (Real.rpow_pos_of_pos hβ _).le) (Finset.prod_nonneg fun i _ ↦
      pow_nonneg (poissonIncrementStep_nonneg hlam0 hmono i) _))
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Real.Gamma_pos_of_pos hα).le)
  have hsupp : (∫⁻ x : ℝ, (TauCeti.Probability.generalizedGammaPDF α c β⁻¹ * fun x ↦
        (Measure.pi fun i : Fin n ↦
          poissonMeasure (x * poissonIncrementStep lam i).toNNReal) {m}) x) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal
        (C * (x ^ (c * α + ((∑ i : Fin n, m i : ℕ) : ℝ) - 1) *
          Real.exp (-((β * x) ^ c) - lam ⟨n - 1, by omega⟩ * x))) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply, TauCeti.Probability.generalizedGammaPDF_eq_ofReal]
    by_cases hx : 0 < x
    · rw [indicator_of_mem hx, generalizedGammaPDFReal_stacy_eq hα hβ hc hx]
      have hsing : (Measure.pi fun i : Fin n ↦
            poissonMeasure (x * poissonIncrementStep lam i).toNNReal) {m} =
          ENNReal.ofReal ((∏ i : Fin n, poissonIncrementStep lam i ^ m i) /
            (∏ i : Fin n, ((m i).factorial : ℝ)) *
            (x ^ (∑ i : Fin n, m i) * Real.exp (-(lam ⟨n - 1, by omega⟩ * x)))) := by
        rw [show ({m} : Set (Fin n → ℕ)) = Set.univ.pi (fun i ↦ {m i}) by
            ext v; simp [funext_iff],
          Measure.pi_pi]
        have hfac (i : Fin n) : poissonMeasure (x * poissonIncrementStep lam i).toNNReal {m i} =
            ENNReal.ofReal (Real.exp (-(x * poissonIncrementStep lam i)) *
              (x * poissonIncrementStep lam i) ^ m i / (m i).factorial) := by
          rw [poissonMeasure_singleton, Real.coe_toNNReal _
            (mul_nonneg hx.le (poissonIncrementStep_nonneg hlam0 hmono i))]
        simp_rw [hfac, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ div_nonneg
          (mul_nonneg (Real.exp_pos _).le (pow_nonneg
            (mul_nonneg hx.le (poissonIncrementStep_nonneg hlam0 hmono i)) _))
          (Nat.cast_nonneg _))]
        congr 1
        simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, mul_pow,
          Finset.prod_pow_eq_pow_sum, ← Real.exp_sum]
        have hexp_sum : (∑ i : Fin n, -(x * poissonIncrementStep lam i)) =
            -(lam ⟨n - 1, by omega⟩ * x) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum, sum_poissonIncrementStep hn, mul_comm]
        rw [hexp_sum]; ring
      rw [hsing, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow : x ^ (c * α - 1) * x ^ (∑ i : Fin n, m i) =
          x ^ (c * α + ((∑ i : Fin n, m i : ℕ) : ℝ) - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hx]; congr 1; ring
      have hexp : Real.exp (-((β * x) ^ c)) * Real.exp (-(lam ⟨n - 1, by omega⟩ * x)) =
          Real.exp (-((β * x) ^ c) - lam ⟨n - 1, by omega⟩ * x) := by
        rw [← Real.exp_add]; ring_nf
      calc |c| * β ^ (c * α) / Real.Gamma α * x ^ (c * α - 1) * Real.exp (-((β * x) ^ c)) *
            ((∏ i : Fin n, poissonIncrementStep lam i ^ m i) /
              (∏ i : Fin n, ((m i).factorial : ℝ)) *
              (x ^ (∑ i : Fin n, m i) * Real.exp (-(lam ⟨n - 1, by omega⟩ * x))))
          = C * ((x ^ (c * α - 1) * x ^ (∑ i : Fin n, m i)) *
              (Real.exp (-((β * x) ^ c)) * Real.exp (-(lam ⟨n - 1, by omega⟩ * x)))) := by
              dsimp only [C]; ring
        _ = _ := by rw [hpow, hexp]
    · rw [indicator_of_notMem hx,
        TauCeti.Probability.generalizedGammaPDFReal_of_nonpos (not_lt.mp hx),
        ENNReal.ofReal_zero, zero_mul]
  have hint := (Real.integrableOn_rpow_mul_exp_neg_rpow_sub_mul hβ hc hlast
    (stacy_laplace_domain hα hc (∑ i : Fin n, m i))).const_mul C
  rw [hsupp, ← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_const_mul,
      Real.integral_Ioi_stacy_laplace_nat hα hβ hc (∑ i : Fin n, m i) hlast]
    have hb : β ^ (c * α) * β ^ (-(c * α + ((∑ i : Fin n, m i : ℕ) : ℝ))) =
        (β ^ (∑ i : Fin n, m i))⁻¹ := by
      rw [← Real.rpow_add hβ, show c * α + -(c * α + ((∑ i : Fin n, m i : ℕ) : ℝ)) =
        -((∑ i : Fin n, m i : ℕ) : ℝ) by ring, Real.rpow_neg hβ.le, Real.rpow_natCast]
    have hsum_cast : ((∑ i : Fin n, m i : ℕ) : ℝ) = ∑ i : Fin n, (m i : ℝ) := Nat.cast_sum _ _
    dsimp only [C]
    calc |c| * β ^ (c * α) * (∏ i : Fin n, poissonIncrementStep lam i ^ m i) /
          ((∏ i : Fin n, ((m i).factorial : ℝ)) * Real.Gamma α) *
          (β ^ (-(c * α + ((∑ i : Fin n, m i : ℕ) : ℝ))) *
            Real.kratzel (-c) (-c * α - ((∑ i : Fin n, m i : ℕ) : ℝ))
              (lam ⟨n - 1, by omega⟩ / β))
        = |c| * (β ^ (c * α) * β ^ (-(c * α + ((∑ i : Fin n, m i : ℕ) : ℝ)))) *
            (∏ i : Fin n, poissonIncrementStep lam i ^ m i) /
            ((∏ i : Fin n, ((m i).factorial : ℝ)) * Real.Gamma α) *
            Real.kratzel (-c) (-c * α - ∑ i : Fin n, (m i : ℝ))
              (lam ⟨n - 1, by omega⟩ / β) := by rw [hsum_cast]; ring
      _ = _ := by rw [hb]; field_simp [hβ.ne']
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x (hx : 0 < x) ↦
      mul_nonneg hC_nonneg (mul_nonneg (Real.rpow_pos_of_pos hx _).le (Real.exp_pos _).le)

/-- Exact Stacy mixture representation of `mixedPoissonStacyVecNatMeasure`: mixing the independent
Poisson increment product over `generalizedGammaMeasure α c β⁻¹` produces
`mixedPoissonStacyVecNatMeasure n α β c lam`. -/
theorem bind_generalizedGammaMeasure_pi_poissonMeasure
    {n : ℕ} (hn : 0 < n) {α β c : ℝ} {lam : Fin n → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hlam0 : 0 < lam ⟨0, hn⟩) (hmono : StrictMono lam) :
    (TauCeti.Probability.generalizedGammaMeasure α c β⁻¹).bind
        (fun x ↦ Measure.pi fun i : Fin n ↦
          poissonMeasure (x * poissonIncrementStep lam i).toNNReal) =
      mixedPoissonStacyVecNatMeasure n α β c lam := by
  have hlast : 0 < lam ⟨n - 1, by omega⟩ :=
    hlam0.trans_le (hmono.monotone (Fin.le_def.mpr (Nat.zero_le _)))
  rw [← Measure.sum_smul_dirac ((TauCeti.Probability.generalizedGammaMeasure α c β⁻¹).bind _),
    mixedPoissonStacyVecNatMeasure_def]
  congr 1; funext m; congr 1
  rw [bind_generalizedGammaMeasure_pi_poissonMeasure_singleton_of_monotone hn hα hβ hc
    hlam0.le hmono.monotone hlast m,
    mixedPoissonStacyVecPMFReal_of_valid hn hα hβ hc hlam0 hmono m]

/-- `mixedPoissonStacyVecNatMeasure` is a probability measure on its valid parameter domain. -/
theorem isProbabilityMeasure_mixedPoissonStacyVecNatMeasure
    {n : ℕ} (hn : 0 < n) {α β c : ℝ} {lam : Fin n → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hlam0 : 0 < lam ⟨0, hn⟩) (hmono : StrictMono lam) :
    IsProbabilityMeasure (mixedPoissonStacyVecNatMeasure n α β c lam) := by
  rw [← bind_generalizedGammaMeasure_pi_poissonMeasure hn hα hβ hc hlam0 hmono]
  have : IsProbabilityMeasure (TauCeti.Probability.generalizedGammaMeasure α c β⁻¹) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure hα hc (inv_pos.mpr hβ)
  exact isProbabilityMeasure_bind (measurable_pi_poisson_step lam).aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

/-- `mixedPoissonStacyVecMeasure` is a probability measure on its valid parameter domain. -/
theorem isProbabilityMeasure_mixedPoissonStacyVecMeasure
    {n : ℕ} (hn : 0 < n) {α β c : ℝ} {lam : Fin n → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hlam0 : 0 < lam ⟨0, hn⟩) (hmono : StrictMono lam) :
    IsProbabilityMeasure (mixedPoissonStacyVecMeasure n α β c lam) := by
  rw [← map_natCast_mixedPoissonStacyVecNatMeasure]
  have := isProbabilityMeasure_mixedPoissonStacyVecNatMeasure hn hα hβ hc hlam0 hmono
  exact (Measure.isProbabilityMeasure_map_iff (.of_discrete)).mpr inferInstance

/-! ### 3. Ordered Vector Law ($O_{PS}$) and Propositions 1 & 2 (`diffVec`, `partialSumVec`) -/

/-- Adjacent integer difference operator `(k₀, k₁ - k₀, ..., kₙ₋₁ - kₙ₋₂)` on `Fin n → ℤ`. -/
def diffVec {n : ℕ} (k : Fin n → ℤ) (i : Fin n) : ℤ :=
  if _ : (i : ℕ) = 0 then k i else k i - k ⟨(i : ℕ) - 1, by omega⟩

theorem diffVec_def {n : ℕ} (k : Fin n → ℤ) (i : Fin n) :
    diffVec k i = if _ : (i : ℕ) = 0 then k i else k i - k ⟨(i : ℕ) - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem diffVec_zero {n : ℕ} (hn : 0 < n) (k : Fin n → ℤ) :
    diffVec k ⟨0, hn⟩ = k ⟨0, hn⟩ := by simp [diffVec_def]

/-- Cumulative partial-sum operator `(m₀, m₀ + m₁, ..., m₀ + ⋯ + mₙ₋₁)` on `Fin n → ℤ`. -/
def partialSumVec {n : ℕ} (m : Fin n → ℤ) (i : Fin n) : ℤ :=
  ∑ j : Fin n with j ≤ i, m j

theorem partialSumVec_def {n : ℕ} (m : Fin n → ℤ) (i : Fin n) :
    partialSumVec m i = ∑ j : Fin n with j ≤ i, m j := by rfl

/-- `partialSumVec` is the left inverse of `diffVec` on `Fin n → ℤ`. -/
@[simp]
theorem partialSumVec_diffVec {n : ℕ} (k : Fin n → ℤ) : partialSumVec (diffVec k) = k := by
  funext ⟨r, hr⟩
  rw [partialSumVec_def]
  induction r with
  | zero =>
    have hset : ({j : Fin n | j ≤ ⟨0, hr⟩} : Finset (Fin n)) = {⟨0, hr⟩} := by
      ext j; simp [Fin.ext_iff, Fin.le_def]
    rw [hset, Finset.sum_singleton, diffVec_zero hr]
  | succ r ih =>
    have hr' : r < n := Nat.lt_of_succ_lt hr
    have hset : ({j : Fin n | j ≤ ⟨r + 1, hr⟩} : Finset (Fin n)) =
        insert ⟨r + 1, hr⟩ ({j : Fin n | j ≤ ⟨r, hr'⟩} : Finset (Fin n)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.le_def]; omega
    have hnot : (⟨r + 1, hr⟩ : Fin n) ∉ ({j : Fin n | j ≤ ⟨r, hr'⟩} : Finset (Fin n)) := by
      simp [Fin.le_def]
    rw [hset, Finset.sum_insert hnot, ih hr', diffVec_def,
      dite_eq_right (Nat.succ_ne_zero r)]
    have hidx : (⟨(⟨r + 1, hr⟩ : Fin n) - 1, by omega⟩ : Fin n) = ⟨r, hr'⟩ := rfl
    rw [hidx, sub_add_cancel]

/-- `diffVec` is the left inverse of `partialSumVec` on `Fin n → ℤ`. -/
@[simp]
theorem diffVec_partialSumVec {n : ℕ} (m : Fin n → ℤ) : diffVec (partialSumVec m) = m := by
  funext i
  rw [diffVec_def]
  split_ifs with hi
  · have hn0 : 0 < n := hi ▸ i.2
    have hi0 : i = ⟨0, hn0⟩ := Fin.ext hi
    rw [hi0, partialSumVec_def]
    have hset : ({j : Fin n | j ≤ ⟨0, hn0⟩} : Finset (Fin n)) = {⟨0, hn0⟩} := by
      ext j; simp [Fin.ext_iff, Fin.le_def]
    rw [hset, Finset.sum_singleton]
  · rw [partialSumVec_def, partialSumVec_def]
    have hset : ({j : Fin n | j ≤ i} : Finset (Fin n)) =
        insert i ({j : Fin n | j ≤ ⟨(i : ℕ) - 1, by omega⟩} : Finset (Fin n)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.le_def]; omega
    have hnot : i ∉ ({j : Fin n | j ≤ ⟨(i : ℕ) - 1, by omega⟩} : Finset (Fin n)) := by
      simp [Fin.le_def]; omega
    rw [hset, Finset.sum_insert hnot, add_sub_cancel_right]

/-- Nonnegative monotone vectors in `Fin n → ℤ` correspond under `diffVec` to coordinatewise
nonnegative vectors. -/
theorem nonneg_and_monotone_iff_diffVec_nonneg {n : ℕ} (hn : 0 < n) (k : Fin n → ℤ) :
    (0 ≤ k ⟨0, hn⟩ ∧ Monotone k) ↔ ∀ i : Fin n, 0 ≤ diffVec k i := by
  refine ⟨fun ⟨h0, hmono⟩ i ↦ ?_, fun hd ↦ ?_⟩
  · rw [diffVec_def]
    split_ifs with hi
    · rwa [show i = ⟨0, hn⟩ from Fin.ext hi]
    · exact sub_nonneg.mpr (hmono (Fin.le_def.mpr (by dsimp; omega)))
  · rw [← partialSumVec_diffVec k]
    refine ⟨?_, fun a b hab ↦ ?_⟩
    · have hset : ({j : Fin n | j ≤ ⟨0, hn⟩} : Finset (Fin n)) = {⟨0, hn⟩} := by
        ext j; simp [Fin.ext_iff, Fin.le_def]
      rw [partialSumVec_def, hset, Finset.sum_singleton]; exact hd ⟨0, hn⟩
    · rw [partialSumVec_def, partialSumVec_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans hab)
        (fun j _ _ ↦ hd j)

/-- Adjacent difference operator on `Fin n → ℕ` (exact on monotone tuples). -/
def natDiffVec {n : ℕ} (k : Fin n → ℕ) (i : Fin n) : ℕ :=
  if _ : (i : ℕ) = 0 then k i else k i - k ⟨(i : ℕ) - 1, by omega⟩

/-- Cumulative partial-sum operator on `Fin n → ℕ`. -/
def natPartialSumVec {n : ℕ} (m : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ j : Fin n with j ≤ i, m j

theorem natPartialSumVec_monotone {n : ℕ} (m : Fin n → ℕ) : Monotone (natPartialSumVec m) :=
  fun _ _ hab ↦ Finset.sum_le_sum_of_subset fun _ hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans hab

@[simp]
theorem natDiffVec_natPartialSumVec {n : ℕ} (m : Fin n → ℕ) :
    natDiffVec (natPartialSumVec m) = m := by
  have hcast : (fun i : Fin n ↦ ((natDiffVec (natPartialSumVec m) i : ℕ) : ℤ)) =
      diffVec (partialSumVec (fun i ↦ (m i : ℤ))) := by
    funext i; simp only [natDiffVec, diffVec]
    split_ifs with hi
    · simp [natPartialSumVec, partialSumVec]
    · rw [Int.ofNat_sub (natPartialSumVec_monotone m (Fin.le_def.mpr (by dsimp; omega)))]
      simp [natPartialSumVec, partialSumVec]
  rw [diffVec_partialSumVec] at hcast
  funext i; exact Int.ofNat_inj.mp (congrFun hcast i)

theorem natPartialSumVec_natDiffVec {n : ℕ} {k : Fin n → ℕ} (hk : Monotone k) :
    natPartialSumVec (natDiffVec k) = k := by
  have hcast : (fun i : Fin n ↦ ((natPartialSumVec (natDiffVec k) i : ℕ) : ℤ)) =
      partialSumVec (diffVec (fun i ↦ (k i : ℤ))) := by
    funext i; simp only [natPartialSumVec, partialSumVec, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [natDiffVec, diffVec]
    split_ifs with hj
    · rfl
    · exact Int.ofNat_sub (hk (Fin.le_def.mpr (by dsimp; omega)))
  rw [partialSumVec_diffVec] at hcast
  funext i; exact Int.ofNat_inj.mp (congrFun hcast i)

theorem sum_natDiffVec {n : ℕ} (hn : 0 < n) {k : Fin n → ℕ} (hk : Monotone k) :
    ∑ i : Fin n, natDiffVec k i = k ⟨n - 1, by omega⟩ := by
  have huniv : (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨n - 1, by omega⟩) := by
    ext j; simp [Fin.le_def]; omega
  calc ∑ i : Fin n, natDiffVec k i
      = ∑ j ∈ (Finset.univ : Finset (Fin n)), natDiffVec k j := rfl
    _ = natPartialSumVec (natDiffVec k) ⟨n - 1, by omega⟩ := by
        rw [natPartialSumVec, ← huniv]
    _ = k ⟨n - 1, by omega⟩ := congrFun (natPartialSumVec_natDiffVec hk) ⟨n - 1, by omega⟩

/-- Probability mass function of the Ordered Poisson-Stacy vector law `O_PS(α, β, c; λ₁, ..., λₙ)`
on `Fin n → ℕ` (`\label{Def:7}`, lines 350–353). -/
def orderedPoissonStacyNatPMFReal (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) (k : Fin n → ℕ) : ℝ :=
  if hn : 0 < n then
    if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < lam ⟨0, hn⟩ ∧ StrictMono lam ∧ Monotone k then
      |c| * (∏ i : Fin n, poissonIncrementStep lam i ^ natDiffVec k i) /
        (β ^ k ⟨n - 1, by omega⟩ * (∏ i : Fin n, ((natDiffVec k i).factorial : ℝ)) * Real.Gamma α) *
        Real.kratzel (-c) (-c * α - (k ⟨n - 1, by omega⟩ : ℝ)) (lam ⟨n - 1, by omega⟩ / β)
    else 0
  else 0

theorem orderedPoissonStacyNatPMFReal_def (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ)
    (k : Fin n → ℕ) :
    orderedPoissonStacyNatPMFReal n α β c lam k =
      if hn : 0 < n then
        if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < lam ⟨0, hn⟩ ∧ StrictMono lam ∧ Monotone k then
          |c| * (∏ i : Fin n, poissonIncrementStep lam i ^ natDiffVec k i) /
            (β ^ k ⟨n - 1, by omega⟩ * (∏ i : Fin n, ((natDiffVec k i).factorial : ℝ)) *
              Real.Gamma α) *
            Real.kratzel (-c) (-c * α - (k ⟨n - 1, by omega⟩ : ℝ)) (lam ⟨n - 1, by omega⟩ / β)
        else 0
      else 0 := by rfl

@[simp, grind =]
theorem orderedPoissonStacyNatPMFReal_of_valid {n : ℕ} (hn : 0 < n) {α β c : ℝ} {lam : Fin n → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam0 : 0 < lam ⟨0, hn⟩) (hmono : StrictMono lam)
    {k : Fin n → ℕ} (hk : Monotone k) :
    orderedPoissonStacyNatPMFReal n α β c lam k =
      |c| * (∏ i : Fin n, poissonIncrementStep lam i ^ natDiffVec k i) /
        (β ^ k ⟨n - 1, by omega⟩ * (∏ i : Fin n, ((natDiffVec k i).factorial : ℝ)) * Real.Gamma α) *
        Real.kratzel (-c) (-c * α - (k ⟨n - 1, by omega⟩ : ℝ)) (lam ⟨n - 1, by omega⟩ / β) := by
  rw [orderedPoissonStacyNatPMFReal_def, dite_eq_left hn,
    ite_eq_left ⟨hα, hβ, hc, hlam0, hmono, hk⟩]

theorem orderedPoissonStacyNatPMFReal_eq_mixed (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ)
    {k : Fin n → ℕ} (hk : Monotone k) :
    orderedPoissonStacyNatPMFReal n α β c lam k =
      mixedPoissonStacyVecPMFReal n α β c lam (natDiffVec k) := by
  rw [orderedPoissonStacyNatPMFReal_def, mixedPoissonStacyVecPMFReal_def]
  by_cases hn : 0 < n
  · rw [dite_eq_left hn, dite_eq_left hn]
    by_cases hv : 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < lam ⟨0, hn⟩ ∧ StrictMono lam
    · rw [ite_eq_left ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2, hk⟩, ite_eq_left hv,
        ← sum_natDiffVec hn hk, Nat.cast_sum]
    · rw [ite_eq_right (fun h ↦ hv ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩), ite_eq_right hv]
  · rw [dite_eq_right hn, dite_eq_right hn]

/-- Probability mass function of `O_PS(α, β, c; λ₁, ..., λₙ)` on `Fin n → ℤ` (`\label{Def:7}`),
supported on `0 ≤ k₀ ≤ k₁ ≤ ⋯ ≤ kₙ₋₁` and `0` otherwise. -/
def orderedPoissonStacyPMFReal (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) (k : Fin n → ℤ) : ℝ :=
  if ∀ i, 0 ≤ k i then orderedPoissonStacyNatPMFReal n α β c lam (fun i ↦ (k i).natAbs) else 0

theorem orderedPoissonStacyPMFReal_def (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) (k : Fin n → ℤ) :
    orderedPoissonStacyPMFReal n α β c lam k =
      if ∀ i, 0 ≤ k i then orderedPoissonStacyNatPMFReal n α β c lam (fun i ↦ (k i).natAbs)
      else 0 := by rfl

@[simp, grind =]
theorem orderedPoissonStacyPMFReal_of_valid {n : ℕ} (hn : 0 < n) {α β c : ℝ} {lam : Fin n → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hlam0 : 0 < lam ⟨0, hn⟩) (hmono : StrictMono lam)
    {k : Fin n → ℤ} (hk0 : 0 ≤ k ⟨0, hn⟩) (hk : Monotone k) :
    orderedPoissonStacyPMFReal n α β c lam k =
      |c| * (∏ i : Fin n, poissonIncrementStep lam i ^ (diffVec k i).natAbs) /
        (β ^ (k ⟨n - 1, by omega⟩).natAbs *
          (∏ i : Fin n, (((diffVec k i).natAbs).factorial : ℝ)) * Real.Gamma α) *
        Real.kratzel (-c) (-c * α - (k ⟨n - 1, by omega⟩ : ℝ)) (lam ⟨n - 1, by omega⟩ / β) := by
  have hall : ∀ i : Fin n, 0 ≤ k i := fun i ↦ hk0.trans (hk (Fin.le_def.mpr (Nat.zero_le _)))
  have hk_nat : Monotone (fun i : Fin n ↦ (k i).natAbs) := fun a b hab ↦ Int.ofNat_le.mp
    (by rw [Int.natAbs_of_nonneg (hall a), Int.natAbs_of_nonneg (hall b)]; exact hk hab)
  have hdiff (i : Fin n) : natDiffVec (fun j ↦ (k j).natAbs) i = (diffVec k i).natAbs := by
    simp only [natDiffVec, diffVec]
    split_ifs with hi
    · rfl
    · have hle : k ⟨(i : ℕ) - 1, by omega⟩ ≤ k i := hk (Fin.le_def.mpr (by dsimp; omega))
      apply Int.ofNat_inj.mp
      rw [Int.ofNat_sub (hk_nat (Fin.le_def.mpr (by dsimp; omega))),
        Int.natAbs_of_nonneg (hall i), Int.natAbs_of_nonneg (hall _),
        Int.natAbs_of_nonneg (sub_nonneg.mpr hle)]
  rw [orderedPoissonStacyPMFReal_def, ite_eq_left hall,
    orderedPoissonStacyNatPMFReal_of_valid hn hα hβ hc hlam0 hmono hk_nat]
  simp_rw [hdiff]
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (hall _)]

/-- `ℕ`-valued Ordered Poisson-Stacy vector measure on `Fin n → ℕ`. -/
def orderedPoissonStacyNatMeasure (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) : Measure (Fin n → ℕ) :=
  Measure.sum (fun k : Fin n → ℕ ↦
    ENNReal.ofReal (orderedPoissonStacyNatPMFReal n α β c lam k) • Measure.dirac k)

theorem orderedPoissonStacyNatMeasure_def (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) :
    orderedPoissonStacyNatMeasure n α β c lam =
      Measure.sum (fun k : Fin n → ℕ ↦
        ENNReal.ofReal (orderedPoissonStacyNatPMFReal n α β c lam k) • Measure.dirac k) := by rfl

@[simp]
theorem orderedPoissonStacyNatMeasure_singleton (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ)
    (k : Fin n → ℕ) :
    orderedPoissonStacyNatMeasure n α β c lam {k} =
      ENNReal.ofReal (orderedPoissonStacyNatPMFReal n α β c lam k) := by
  rw [orderedPoissonStacyNatMeasure_def, Measure.sum_smul_dirac_singleton]

/-- `ℤ`-valued Ordered Poisson-Stacy vector measure on `Fin n → ℤ` (`\label{Def:7}`). -/
def orderedPoissonStacyMeasure (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) : Measure (Fin n → ℤ) :=
  Measure.sum (fun k : Fin n → ℤ ↦
    ENNReal.ofReal (orderedPoissonStacyPMFReal n α β c lam k) • Measure.dirac k)

theorem orderedPoissonStacyMeasure_def (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) :
    orderedPoissonStacyMeasure n α β c lam =
      Measure.sum (fun k : Fin n → ℤ ↦
        ENNReal.ofReal (orderedPoissonStacyPMFReal n α β c lam k) • Measure.dirac k) := by rfl

@[simp]
theorem orderedPoissonStacyMeasure_singleton (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ)
    (k : Fin n → ℤ) :
    orderedPoissonStacyMeasure n α β c lam {k} =
      ENNReal.ofReal (orderedPoissonStacyPMFReal n α β c lam k) := by
  rw [orderedPoissonStacyMeasure_def, Measure.sum_smul_dirac_singleton]

/-- Pushing `orderedPoissonStacyNatMeasure` forward along `ℕ → ℤ` coercion yields
`orderedPoissonStacyMeasure`. -/
theorem map_natCast_orderedPoissonStacyNatMeasure (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) :
    (orderedPoissonStacyNatMeasure n α β c lam).map (fun (k : Fin n → ℕ) (i : Fin n) ↦ (k i : ℤ)) =
      orderedPoissonStacyMeasure n α β c lam := by
  let castVec : (Fin n → ℕ) → (Fin n → ℤ) := fun k i ↦ (k i : ℤ)
  rw [← Measure.sum_smul_dirac ((orderedPoissonStacyNatMeasure n α β c lam).map castVec),
    orderedPoissonStacyMeasure_def]
  congr 1; funext k; congr 1
  rw [Measure.map_apply (.of_discrete) (measurableSet_singleton k), orderedPoissonStacyPMFReal_def]
  by_cases hk : ∀ i, 0 ≤ k i
  · rw [ite_eq_left hk]
    have hpre : castVec ⁻¹' {k} = {fun i ↦ (k i).natAbs} := by
      ext m; simp only [mem_preimage, mem_singleton_iff, funext_iff, castVec]
      exact ⟨fun h i ↦ by rw [← h i, Int.natAbs_natCast],
        fun h i ↦ by rw [h i, Int.natAbs_of_nonneg (hk i)]⟩
    rw [hpre, orderedPoissonStacyNatMeasure_singleton]
  · rw [ite_eq_right hk, ENNReal.ofReal_zero]
    have hpre : castVec ⁻¹' {k} = ∅ := by
      ext m; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h; exact hk fun i ↦ h ▸ Nat.cast_nonneg (m i)
    simp [hpre]

/-- **Proposition 2 (`ℕ` measure form)**: cumulative partial sums push
`mixedPoissonStacyVecNatMeasure` to `orderedPoissonStacyNatMeasure`. -/
theorem map_natPartialSumVec_mixedPoissonStacyVecNatMeasure
    (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) :
    (mixedPoissonStacyVecNatMeasure n α β c lam).map natPartialSumVec =
      orderedPoissonStacyNatMeasure n α β c lam := by
  rw [← Measure.sum_smul_dirac ((mixedPoissonStacyVecNatMeasure n α β c lam).map natPartialSumVec),
    orderedPoissonStacyNatMeasure_def]
  congr 1; funext k; congr 1
  rw [Measure.map_apply (.of_discrete) (measurableSet_singleton k)]
  by_cases hk : Monotone k
  · have hpre : natPartialSumVec ⁻¹' {k} = {natDiffVec k} := by
      ext m; simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← h, natDiffVec_natPartialSumVec],
        fun h ↦ by rw [h, natPartialSumVec_natDiffVec hk]⟩
    rw [hpre, mixedPoissonStacyVecNatMeasure_singleton,
      orderedPoissonStacyNatPMFReal_eq_mixed n α β c lam hk]
  · have hpre : natPartialSumVec ⁻¹' {k} = ∅ := by
      ext m; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h; exact hk (h ▸ natPartialSumVec_monotone m)
    have hzero : orderedPoissonStacyNatPMFReal n α β c lam k = 0 := by
      rw [orderedPoissonStacyNatPMFReal_def]; split_ifs with hn hv
      · exact False.elim (hk hv.2.2.2.2.2)
      · rfl
      · rfl
    simp [hpre, hzero]

/-- **Proposition 1 (`ℕ` measure form)**: adjacent differences push
`orderedPoissonStacyNatMeasure` to `mixedPoissonStacyVecNatMeasure`. -/
theorem map_natDiffVec_orderedPoissonStacyNatMeasure
    (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) :
    (orderedPoissonStacyNatMeasure n α β c lam).map natDiffVec =
      mixedPoissonStacyVecNatMeasure n α β c lam := by
  rw [← map_natPartialSumVec_mixedPoissonStacyVecNatMeasure,
    Measure.map_map (.of_discrete) (.of_discrete)]
  have hcomp : natDiffVec ∘ natPartialSumVec = (id : (Fin n → ℕ) → Fin n → ℕ) :=
    funext natDiffVec_natPartialSumVec
  rw [hcomp, Measure.map_id]

/-- **Proposition 2 (`ℤ` measure form, line 365)**: cumulative partial sums push
`mixedPoissonStacyVecMeasure` to `orderedPoissonStacyMeasure`. -/
theorem map_partialSumVec_mixedPoissonStacyVecMeasure
    (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) :
    (mixedPoissonStacyVecMeasure n α β c lam).map partialSumVec =
      orderedPoissonStacyMeasure n α β c lam := by
  let castVec : (Fin n → ℕ) → (Fin n → ℤ) := fun m i ↦ (m i : ℤ)
  rw [← map_natCast_mixedPoissonStacyVecNatMeasure, ← map_natCast_orderedPoissonStacyNatMeasure,
    ← map_natPartialSumVec_mixedPoissonStacyVecNatMeasure,
    Measure.map_map (.of_discrete) (.of_discrete), Measure.map_map (.of_discrete) (.of_discrete)]
  congr 1; funext m i; simp [partialSumVec, natPartialSumVec]

/-- **Proposition 1 (`ℤ` measure form, line 362)**: adjacent differences push
`orderedPoissonStacyMeasure` to `mixedPoissonStacyVecMeasure`. -/
theorem map_diffVec_orderedPoissonStacyMeasure
    (n : ℕ) (α β c : ℝ) (lam : Fin n → ℝ) :
    (orderedPoissonStacyMeasure n α β c lam).map diffVec =
      mixedPoissonStacyVecMeasure n α β c lam := by
  rw [← map_partialSumVec_mixedPoissonStacyVecMeasure,
    Measure.map_map (.of_discrete) (.of_discrete),
    show diffVec ∘ partialSumVec = (id : (Fin n → ℤ) → Fin n → ℤ) from funext diffVec_partialSumVec,
    Measure.map_id]

/-- `orderedPoissonStacyNatMeasure` is a probability measure on its valid parameter domain. -/
theorem isProbabilityMeasure_orderedPoissonStacyNatMeasure
    {n : ℕ} (hn : 0 < n) {α β c : ℝ} {lam : Fin n → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hlam0 : 0 < lam ⟨0, hn⟩) (hmono : StrictMono lam) :
    IsProbabilityMeasure (orderedPoissonStacyNatMeasure n α β c lam) := by
  rw [← map_natPartialSumVec_mixedPoissonStacyVecNatMeasure]
  have := isProbabilityMeasure_mixedPoissonStacyVecNatMeasure hn hα hβ hc hlam0 hmono
  exact (Measure.isProbabilityMeasure_map_iff (.of_discrete)).mpr inferInstance

/-- `orderedPoissonStacyMeasure` is a probability measure on its valid parameter domain. -/
theorem isProbabilityMeasure_orderedPoissonStacyMeasure
    {n : ℕ} (hn : 0 < n) {α β c : ℝ} {lam : Fin n → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (hlam0 : 0 < lam ⟨0, hn⟩) (hmono : StrictMono lam) :
    IsProbabilityMeasure (orderedPoissonStacyMeasure n α β c lam) := by
  rw [← map_partialSumVec_mixedPoissonStacyVecMeasure]
  have := isProbabilityMeasure_mixedPoissonStacyVecMeasure hn hα hβ hc hlam0 hmono
  exact (Measure.isProbabilityMeasure_map_iff (.of_discrete)).mpr inferInstance

/-- **Proposition 1 (`ℤ` random-vector form)**: if `N` has law `orderedPoissonStacyMeasure`, then
`(N₁, N₂ - N₁, ..., Nₙ - Nₙ₋₁)` has law `mixedPoissonStacyVecMeasure`. -/
theorem hasLaw_diffVec_of_orderedPoissonStacyMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {α β c : ℝ} {lam : Fin n → ℝ}
    {N : Fin n → Ω → ℤ}
    (hN : HasLaw (fun ω i ↦ N i ω) (orderedPoissonStacyMeasure n α β c lam) P) :
    HasLaw (fun ω i ↦ diffVec (fun j ↦ N j ω) i) (mixedPoissonStacyVecMeasure n α β c lam) P := by
  refine ⟨(Measurable.of_discrete (f := diffVec)).aemeasurable.comp_aemeasurable
    hN.aemeasurable, ?_⟩
  rw [show (fun ω i ↦ diffVec (fun j ↦ N j ω) i) = diffVec ∘ (fun ω i ↦ N i ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (.of_discrete) hN.aemeasurable, hN.map_eq,
    map_diffVec_orderedPoissonStacyMeasure]

/-- Almost-sure sample monotonicity of an `orderedPoissonStacyNatMeasure` random vector. -/
theorem ae_monotone_of_hasLaw_orderedPoissonStacyNatMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {α β c : ℝ} {lam : Fin n → ℝ}
    {N : Fin n → Ω → ℕ}
    (hN : HasLaw (fun ω i ↦ N i ω) (orderedPoissonStacyNatMeasure n α β c lam) P) :
    ∀ᵐ ω ∂P, Monotone (fun i ↦ N i ω) := by
  have hae_meas : ∀ᵐ k ∂(orderedPoissonStacyNatMeasure n α β c lam), Monotone k := by
    rw [ae_iff, orderedPoissonStacyNatMeasure_def, Measure.sum_apply _ (.of_discrete)]
    refine tsum_eq_zero_iff.mpr fun k ↦ ?_
    simp only [smul_apply, Measure.dirac_apply' _ (.of_discrete), smul_eq_mul]
    by_cases hk : Monotone k
    · simp [hk]
    · have hz : orderedPoissonStacyNatPMFReal n α β c lam k = 0 := by
        rw [orderedPoissonStacyNatPMFReal_def]; split_ifs with hn hv
        · exact False.elim (hk hv.2.2.2.2.2)
        · rfl
        · rfl
      simp [hz]
  exact (ae_map_iff hN.aemeasurable (.of_discrete)).mp (hN.map_eq.symm ▸ hae_meas)

/-- **Proposition 1 (`ℕ` random-vector form)**: if `N : Fin n → Ω → ℕ` has law
`orderedPoissonStacyNatMeasure`, then its adjacent differences have law
`mixedPoissonStacyVecNatMeasure` (and their `ℤ`-differences have law
`mixedPoissonStacyVecMeasure`). -/
theorem hasLaw_natDiffVec_of_orderedPoissonStacyNatMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {α β c : ℝ} {lam : Fin n → ℝ}
    {N : Fin n → Ω → ℕ}
    (hN : HasLaw (fun ω i ↦ N i ω) (orderedPoissonStacyNatMeasure n α β c lam) P) :
    HasLaw (fun ω (i : Fin n) ↦
        if _ : (i : ℕ) = 0 then N i ω else N i ω - N ⟨(i : ℕ) - 1, by omega⟩ ω)
      (mixedPoissonStacyVecNatMeasure n α β c lam) P ∧
      HasLaw (fun ω i ↦ diffVec (fun j ↦ (N j ω : ℤ)) i)
        (mixedPoissonStacyVecMeasure n α β c lam) P := by
  refine ⟨⟨(Measurable.of_discrete (f := natDiffVec)).aemeasurable.comp_aemeasurable
    hN.aemeasurable, ?_⟩, ?_⟩
  · rw [show (fun ω (i : Fin n) ↦
          if _ : (i : ℕ) = 0 then N i ω else N i ω - N ⟨(i : ℕ) - 1, by omega⟩ ω) =
        natDiffVec ∘ (fun ω i ↦ N i ω) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (.of_discrete) hN.aemeasurable, hN.map_eq,
      map_natDiffVec_orderedPoissonStacyNatMeasure]
  · have hZ : HasLaw (fun ω i ↦ (N i ω : ℤ)) (orderedPoissonStacyMeasure n α β c lam) P := by
      let castVec : (Fin n → ℕ) → (Fin n → ℤ) := fun k i ↦ (k i : ℤ)
      refine ⟨(Measurable.of_discrete (f := castVec)).aemeasurable.comp_aemeasurable
        hN.aemeasurable, ?_⟩
      rw [show (fun ω i ↦ (N i ω : ℤ)) = castVec ∘ (fun ω i ↦ N i ω) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable (.of_discrete) hN.aemeasurable, hN.map_eq,
        map_natCast_orderedPoissonStacyNatMeasure]
    exact hasLaw_diffVec_of_orderedPoissonStacyMeasure hZ

/-- **Proposition 2 (`ℤ` random-vector form)**: if `N` has law `mixedPoissonStacyVecMeasure`, then
its cumulative partial sums have law `orderedPoissonStacyMeasure`. -/
theorem hasLaw_partialSumVec_of_mixedPoissonStacyVecMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {α β c : ℝ} {lam : Fin n → ℝ}
    {N : Fin n → Ω → ℤ}
    (hN : HasLaw (fun ω i ↦ N i ω) (mixedPoissonStacyVecMeasure n α β c lam) P) :
    HasLaw (fun ω i ↦ partialSumVec (fun j ↦ N j ω) i)
      (orderedPoissonStacyMeasure n α β c lam) P := by
  refine ⟨(Measurable.of_discrete (f := partialSumVec)).aemeasurable.comp_aemeasurable
    hN.aemeasurable, ?_⟩
  rw [show (fun ω i ↦ partialSumVec (fun j ↦ N j ω) i) = partialSumVec ∘ (fun ω i ↦ N i ω)
      from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (.of_discrete) hN.aemeasurable, hN.map_eq,
    map_partialSumVec_mixedPoissonStacyVecMeasure]

/-- **Proposition 2 (`ℕ` random-vector form)**: if `N : Fin n → Ω → ℕ` has law
`mixedPoissonStacyVecNatMeasure`, then `(∑ j ≤ i, N j ω)` has law
`orderedPoissonStacyNatMeasure`. -/
theorem hasLaw_natPartialSumVec_of_mixedPoissonStacyVecNatMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {α β c : ℝ} {lam : Fin n → ℝ}
    {N : Fin n → Ω → ℕ}
    (hN : HasLaw (fun ω i ↦ N i ω) (mixedPoissonStacyVecNatMeasure n α β c lam) P) :
    HasLaw (fun ω (i : Fin n) ↦ ∑ j : Fin n with j ≤ i, N j ω)
      (orderedPoissonStacyNatMeasure n α β c lam) P := by
  refine ⟨(Measurable.of_discrete (f := natPartialSumVec)).aemeasurable.comp_aemeasurable
    hN.aemeasurable, ?_⟩
  rw [show (fun ω (i : Fin n) ↦ ∑ j : Fin n with j ≤ i, N j ω) =
      natPartialSumVec ∘ (fun ω i ↦ N i ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (.of_discrete) hN.aemeasurable, hN.map_eq,
    map_natPartialSumVec_mixedPoissonStacyVecNatMeasure]

/-! ### 4. Discrete-Observation Bayes Posterior Kernel (Theorem 3(d, e)) -/

/-- Clamped scaled Poisson likelihood kernel sending `x > 0` to `poissonMeasure (x * u).toNNReal`
and `x ≤ 0` to `Measure.dirac 0`. -/
def clampedScaledPoissonKernel (u : ℝ) : Kernel ℝ ℕ where
  toFun x := if 0 < x then poissonMeasure (x * u).toNNReal else Measure.dirac 0
  measurable' := Measurable.ite measurableSet_Ioi
    (TauCeti.Probability.measurable_poissonMeasure.comp
      (measurable_real_toNNReal.comp (measurable_id.mul_const u)))
    measurable_const

theorem clampedScaledPoissonKernel_def (u x : ℝ) :
    clampedScaledPoissonKernel u x =
      if 0 < x then poissonMeasure (x * u).toNNReal else Measure.dirac 0 := by rfl

@[simp, grind =]
theorem clampedScaledPoissonKernel_of_pos (u : ℝ) {x : ℝ} (hx : 0 < x) :
    clampedScaledPoissonKernel u x = poissonMeasure (x * u).toNNReal := by
  rw [clampedScaledPoissonKernel_def, ite_eq_left hx]

@[simp, grind =]
theorem clampedScaledPoissonKernel_of_nonpos (u : ℝ) {x : ℝ} (hx : x ≤ 0) :
    clampedScaledPoissonKernel u x = Measure.dirac 0 := by
  rw [clampedScaledPoissonKernel_def, ite_eq_right (not_lt.mpr hx)]

/-- `clampedScaledPoissonKernel u` is a Markov kernel for every `u : ℝ`. -/
instance instIsMarkovKernelClampedScaledPoissonKernel (u : ℝ) :
    IsMarkovKernel (clampedScaledPoissonKernel u) :=
  ⟨fun x ↦ by
    by_cases hx : 0 < x
    · rw [clampedScaledPoissonKernel_of_pos u hx]; infer_instance
    · rw [clampedScaledPoissonKernel_of_nonpos u (not_lt.mp hx)]; infer_instance⟩

/-- Posterior Lebesgue density of the Stacy mixing variable given count `N(t) = n` at time-change
value `u = λ(t) > 0` (lines 380–381 of `arXiv:2303.10226`). -/
def mpStacyPosteriorPDFReal (α β c u : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < u ∧ 0 < x then
    β ^ (c * α + (n : ℝ)) * x ^ (c * α + (n : ℝ) - 1) /
      Real.kratzel (-c) (-c * α - (n : ℝ)) (u / β) *
      Real.exp (-u * x - (β * x) ^ c)
  else 0

theorem mpStacyPosteriorPDFReal_def (α β c u : ℝ) (n : ℕ) (x : ℝ) :
    mpStacyPosteriorPDFReal α β c u n x =
      if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < u ∧ 0 < x then
        β ^ (c * α + (n : ℝ)) * x ^ (c * α + (n : ℝ) - 1) /
          Real.kratzel (-c) (-c * α - (n : ℝ)) (u / β) *
          Real.exp (-u * x - (β * x) ^ c)
      else 0 := by rfl

@[simp, grind =]
theorem mpStacyPosteriorPDFReal_of_pos {α β c u x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hu : 0 < u) (hx : 0 < x) (n : ℕ) :
    mpStacyPosteriorPDFReal α β c u n x =
      β ^ (c * α + (n : ℝ)) * x ^ (c * α + (n : ℝ) - 1) /
        Real.kratzel (-c) (-c * α - (n : ℝ)) (u / β) *
        Real.exp (-u * x - (β * x) ^ c) := by
  rw [mpStacyPosteriorPDFReal_def, ite_eq_left ⟨hα, hβ, hc, hu, hx⟩]

theorem mpStacyPosteriorPDFReal_nonneg (α β c u : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ mpStacyPosteriorPDFReal α β c u n x := by
  rw [mpStacyPosteriorPDFReal_def]
  split_ifs with h
  · obtain ⟨_, hβ, _, _, hx⟩ := h
    exact mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hβ _).le
      (Real.rpow_pos_of_pos hx _).le) (Real.kratzel_nonneg _ _ _)) (Real.exp_pos _).le
  · exact le_rfl

@[fun_prop]
theorem measurable_mpStacyPosteriorPDFReal (α β c u : ℝ) (n : ℕ) :
    Measurable (mpStacyPosteriorPDFReal α β c u n) := by
  unfold mpStacyPosteriorPDFReal
  refine Measurable.ite ?_ ?_ measurable_const
  · by_cases hv : 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < u
    · rw [show {x : ℝ | 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < u ∧ 0 < x} = Ioi 0 by
        ext x; simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]]
      exact measurableSet_Ioi
    · rw [show {x : ℝ | 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < u ∧ 0 < x} = ∅ by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hx
        exact hv ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩]
      exact MeasurableSet.empty
  · fun_prop

private lemma lintegral_mpStacyPosteriorPDFReal_eq_one {α β c u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hu : 0 < u) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (mpStacyPosteriorPDFReal α β c u n x) = 1 := by
  let Z := Real.kratzel (-c) (-c * α - (n : ℝ)) (u / β)
  have hZ : 0 < Z :=
    Real.kratzel_pos_of_pos (div_pos hu hβ) (stacy_kratzel_domain hα hc (Nat.cast_nonneg n))
  have hsupp : (∫⁻ x : ℝ, ENNReal.ofReal (mpStacyPosteriorPDFReal α β c u n x)) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((β ^ (c * α + (n : ℝ)) / Z) *
        (x ^ (c * α + (n : ℝ) - 1) * Real.exp (-((β * x) ^ c) - u * x))) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : 0 < x
    · rw [indicator_of_mem hx, mpStacyPosteriorPDFReal_of_pos hα hβ hc hu hx]
      congr 1
      have hexp : Real.exp (-u * x - (β * x) ^ c) = Real.exp (-((β * x) ^ c) - u * x) := by
        congr 1; ring
      rw [hexp]; dsimp only [Z]; ring
    · simp [mpStacyPosteriorPDFReal_def, hx]
  have hint := (Real.integrableOn_rpow_mul_exp_neg_rpow_sub_mul hβ hc hu
    (stacy_laplace_domain hα hc n)).const_mul (β ^ (c * α + (n : ℝ)) / Z)
  rw [hsupp, ← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_const_mul, Real.integral_Ioi_stacy_laplace_nat hα hβ hc n hu]
    have hb : β ^ (c * α + (n : ℝ)) * β ^ (-(c * α + (n : ℝ))) = 1 := by
      rw [← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero]
    have hval : (β ^ (c * α + (n : ℝ)) / Z) * (β ^ (-(c * α + (n : ℝ))) * Z) = 1 := by
      calc (β ^ (c * α + (n : ℝ)) / Z) * (β ^ (-(c * α + (n : ℝ))) * Z)
          = (β ^ (c * α + (n : ℝ)) * β ^ (-(c * α + (n : ℝ)))) * (Z / Z) := by ring
        _ = 1 := by rw [hb, div_self hZ.ne', one_mul]
    rw [hval, ENNReal.ofReal_one]
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x (hx : 0 < x) ↦ mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hβ _).le
      hZ.le) (mul_nonneg (Real.rpow_pos_of_pos hx _).le (Real.exp_pos _).le)

/-- Posterior Markov kernel `ℕ ⇝ ℝ` for the Stacy mixing rate given an observed count `n` at
time-change value `u > 0` (clamped to `Measure.dirac 0` outside valid parameters). -/
def mpStacyPosteriorKernel (α β c u : ℝ) : Kernel ℕ ℝ where
  toFun n :=
    if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < u then
      volume.withDensity (fun x ↦ ENNReal.ofReal (mpStacyPosteriorPDFReal α β c u n x))
    else Measure.dirac 0
  measurable' := Measurable.of_discrete

theorem mpStacyPosteriorKernel_def (α β c u : ℝ) (n : ℕ) :
    mpStacyPosteriorKernel α β c u n =
      if 0 < α ∧ 0 < β ∧ c ≠ 0 ∧ 0 < u then
        volume.withDensity (fun x ↦ ENNReal.ofReal (mpStacyPosteriorPDFReal α β c u n x))
      else Measure.dirac 0 := by rfl

@[simp, grind =]
theorem mpStacyPosteriorKernel_of_valid {α β c u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hu : 0 < u) (n : ℕ) :
    mpStacyPosteriorKernel α β c u n =
      volume.withDensity (fun x ↦ ENNReal.ofReal (mpStacyPosteriorPDFReal α β c u n x)) := by
  rw [mpStacyPosteriorKernel_def, ite_eq_left ⟨hα, hβ, hc, hu⟩]

/-- `mpStacyPosteriorKernel α β c u` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelMpStacyPosteriorKernel (α β c u : ℝ) :
    IsMarkovKernel (mpStacyPosteriorKernel α β c u) :=
  ⟨fun n ↦ by
    rw [mpStacyPosteriorKernel_def]
    split_ifs with hv
    · obtain ⟨hα, hβ, hc, hu⟩ := hv
      exact ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_mpStacyPosteriorPDFReal_eq_one hα hβ hc hu n]⟩
    · infer_instance⟩

/-- Exact Bayes composition-product reversal for Stacy-mixed scaled Poisson observations:
reversing `(generalizedGammaMeasure α c β⁻¹) ⊗ₘ clampedScaledPoissonKernel u` gives
`mpStacyMeasure α (β / u) c ⊗ₘ mpStacyPosteriorKernel α β c u`. -/
theorem map_swap_compProd_mpStacyPosteriorKernel {α β c u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hu : 0 < u) :
    ((TauCeti.Probability.generalizedGammaMeasure α c β⁻¹) ⊗ₘ
        clampedScaledPoissonKernel u).map Prod.swap =
      mpStacyMeasure α (β / u) c ⊗ₘ mpStacyPosteriorKernel α β c u := by
  have : IsProbabilityMeasure (mpStacyMeasure α (β / u) c) :=
    isProbabilityMeasure_mpStacyMeasure hα (div_pos hβ hu) hc
  rw [map_swap_compProd_eq_compProd_iff]
  intro n A hA
  have hmeas_k : Measurable (fun x : ℝ ↦ clampedScaledPoissonKernel u x {n}) :=
    Kernel.measurable_coe _ (measurableSet_singleton n)
  rw [TauCeti.Probability.generalizedGammaMeasure_eq_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (TauCeti.Probability.measurable_generalizedGammaPDF α c β⁻¹) hmeas_k hA,
    mpStacyMeasure_singleton, mpStacyPMFReal_of_valid hα (div_pos hβ hu) hc n,
    mpStacyPosteriorKernel_of_valid hα hβ hc hu n, withDensity_apply _ hA,
    ← lintegral_const_mul _ (measurable_mpStacyPosteriorPDFReal α β c u n).ennreal_ofReal]
  refine setLIntegral_congr_fun hA fun x _ ↦ ?_
  simp only [Pi.mul_apply, TauCeti.Probability.generalizedGammaPDF_eq_ofReal]
  by_cases hx : 0 < x
  · let Z := Real.kratzel (-c) (-c * α - (n : ℝ)) (u / β)
    have hZ : 0 < Z :=
      Real.kratzel_pos_of_pos (div_pos hu hβ) (stacy_kratzel_domain hα hc (Nat.cast_nonneg n))
    rw [generalizedGammaPDFReal_stacy_eq hα hβ hc hx, clampedScaledPoissonKernel_of_pos u hx,
      poissonMeasure_singleton, Real.coe_toNNReal _ (mul_pos hx hu).le,
      mpStacyPosteriorPDFReal_of_pos hα hβ hc hu hx n, one_div_div,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : x ^ (c * α - 1) * (x * u) ^ n = u ^ n * x ^ (c * α + (n : ℝ) - 1) := by
      calc x ^ (c * α - 1) * (x * u) ^ n
          = u ^ n * (x ^ (c * α - 1) * x ^ (n : ℝ)) := by rw [mul_pow, Real.rpow_natCast]; ring
        _ = u ^ n * x ^ (c * α + (n : ℝ) - 1) := by rw [← Real.rpow_add hx]; congr 2; ring
    have hexp : Real.exp (-((β * x) ^ c)) * Real.exp (-(x * u)) =
        Real.exp (-u * x - (β * x) ^ c) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb : β ^ (c * α + (n : ℝ)) / (β / u) ^ n = u ^ n * β ^ (c * α) := by
      rw [Real.rpow_add hβ, Real.rpow_natCast, div_pow]
      field_simp [hβ.ne', hu.ne']
    change _ = |c| / ((n.factorial : ℝ) * (β / u) ^ n * Real.Gamma α) * Z *
      (β ^ (c * α + (n : ℝ)) * x ^ (c * α + (n : ℝ) - 1) / Z *
        Real.exp (-u * x - (β * x) ^ c))
    calc |c| * β ^ (c * α) / Real.Gamma α * x ^ (c * α - 1) * Real.exp (-((β * x) ^ c)) *
          (Real.exp (-(x * u)) * (x * u) ^ n / n.factorial)
        = |c| * β ^ (c * α) / ((n.factorial : ℝ) * Real.Gamma α) *
            (x ^ (c * α - 1) * (x * u) ^ n) *
            (Real.exp (-((β * x) ^ c)) * Real.exp (-(x * u))) := by ring
      _ = |c| * (u ^ n * β ^ (c * α)) / ((n.factorial : ℝ) * Real.Gamma α) *
            x ^ (c * α + (n : ℝ) - 1) * Real.exp (-u * x - (β * x) ^ c) := by
            rw [hpow, hexp]; ring
      _ = |c| / ((n.factorial : ℝ) * (β / u) ^ n * Real.Gamma α) * Z *
            (β ^ (c * α + (n : ℝ)) * x ^ (c * α + (n : ℝ) - 1) / Z *
              Real.exp (-u * x - (β * x) ^ c)) := by
            rw [← hb]; field_simp [hZ.ne', hβ.ne', hu.ne']
  · rw [TauCeti.Probability.generalizedGammaPDFReal_of_nonpos (not_lt.mp hx),
      ENNReal.ofReal_zero, zero_mul]
    simp [mpStacyPosteriorPDFReal_def, hx]

/-- Integrability of the identity under `mpStacyPosteriorKernel α β c u n` for valid parameters. -/
theorem integrable_id_mpStacyPosteriorKernel {α β c u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hu : 0 < u) (n : ℕ) :
    Integrable id (mpStacyPosteriorKernel α β c u n) := by
  rw [mpStacyPosteriorKernel_of_valid hα hβ hc hu,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_mpStacyPosteriorPDFReal α β c u n).aemeasurable
      (ae_of_all _ (mpStacyPosteriorPDFReal_nonneg α β c u n))]
  let Z := Real.kratzel (-c) (-c * α - (n : ℝ)) (u / β)
  have hdom : Integrable ((Ioi (0 : ℝ)).indicator fun x ↦
      (β ^ (c * α + (n : ℝ)) / Z) *
        (x ^ (c * α + ((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-((β * x) ^ c) - u * x))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((Real.integrableOn_rpow_mul_exp_neg_rpow_sub_mul hβ hc hu
        (stacy_laplace_domain hα hc (n + 1))).const_mul (β ^ (c * α + (n : ℝ)) / Z))
  refine hdom.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : 0 < x
  · rw [indicator_of_mem hx, mpStacyPosteriorPDFReal_of_pos hα hβ hc hu hx n]
    simp only [id_eq, smul_eq_mul]
    have hpow : x ^ (c * α + (n : ℝ) - 1) * x = x ^ (c * α + ((n + 1 : ℕ) : ℝ) - 1) := by
      rw [← Real.rpow_add_one hx.ne']; congr 1; push_cast; ring
    have hexp : Real.exp (-u * x - (β * x) ^ c) = Real.exp (-((β * x) ^ c) - u * x) := by
      congr 1; ring
    rw [hexp]; dsimp only [Z]
    linear_combination (β ^ (c * α + (n : ℝ)) / Z) * Real.exp (-((β * x) ^ c) - u * x) * hpow.symm
  · simp [mpStacyPosteriorPDFReal_def, hx]

/-- Closed-form posterior mean under `mpStacyPosteriorKernel α β c u n` (Theorem 3(e), line 382). -/
theorem integral_id_mpStacyPosteriorKernel {α β c u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0) (hu : 0 < u) (n : ℕ) :
    ∫ x, x ∂(mpStacyPosteriorKernel α β c u n) =
      Real.kratzel (-c) (-c * α - (n : ℝ) - 1) (u / β) /
        (β * Real.kratzel (-c) (-c * α - (n : ℝ)) (u / β)) := by
  let Z := Real.kratzel (-c) (-c * α - (n : ℝ)) (u / β)
  have hZ : 0 < Z :=
    Real.kratzel_pos_of_pos (div_pos hu hβ) (stacy_kratzel_domain hα hc (Nat.cast_nonneg n))
  rw [mpStacyPosteriorKernel_of_valid hα hβ hc hu,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_mpStacyPosteriorPDFReal α β c u n).aemeasurable
      (ae_of_all _ (mpStacyPosteriorPDFReal_nonneg α β c u n))]
  have hind : (fun x : ℝ ↦ mpStacyPosteriorPDFReal α β c u n x • x) =
      (Ioi (0 : ℝ)).indicator (fun x ↦ (β ^ (c * α + (n : ℝ)) / Z) *
        (x ^ (c * α + ((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-((β * x) ^ c) - u * x))) := by
    funext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem hx, mpStacyPosteriorPDFReal_of_pos hα hβ hc hu hx n, smul_eq_mul]
      have hpow : x ^ (c * α + (n : ℝ) - 1) * x = x ^ (c * α + ((n + 1 : ℕ) : ℝ) - 1) := by
        rw [← Real.rpow_add_one hx.ne']; congr 1; push_cast; ring
      have hexp : Real.exp (-u * x - (β * x) ^ c) = Real.exp (-((β * x) ^ c) - u * x) := by
        congr 1; ring
      rw [hexp]; dsimp only [Z]
      linear_combination (β ^ (c * α + (n : ℝ)) / Z) * Real.exp (-((β * x) ^ c) - u * x) * hpow
    · simp [mpStacyPosteriorPDFReal_def, hx]
  rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul,
    Real.integral_Ioi_stacy_laplace_nat hα hβ hc (n + 1) hu]
  have hb : β ^ (c * α + (n : ℝ)) * β ^ (-(c * α + ((n + 1 : ℕ) : ℝ))) = β⁻¹ := by
    rw [← Real.rpow_add hβ, show c * α + (n : ℝ) + -(c * α + ((n + 1 : ℕ) : ℝ)) = -1 by
      push_cast; ring, Real.rpow_neg_one]
  have hord : -c * α - ((n + 1 : ℕ) : ℝ) = -c * α - (n : ℝ) - 1 := by push_cast; ring
  rw [hord]; dsimp only [Z]
  calc (β ^ (c * α + (n : ℝ)) / Z) *
        (β ^ (-(c * α + ((n + 1 : ℕ) : ℝ))) *
          Real.kratzel (-c) (-c * α - (n : ℝ) - 1) (u / β))
      = (β ^ (c * α + (n : ℝ)) * β ^ (-(c * α + ((n + 1 : ℕ) : ℝ)))) *
          Real.kratzel (-c) (-c * α - (n : ℝ) - 1) (u / β) / Z := by ring
    _ = Real.kratzel (-c) (-c * α - (n : ℝ) - 1) (u / β) / (β * Z) := by
          rw [hb]; field_simp [hβ.ne', hZ.ne']

end Papers.arxiv_2303_10226

