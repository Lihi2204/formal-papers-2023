module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyung-Joo Moon, Chan-Byoung Chae,
   Mohamed-Slim Alouini, "Performance Analysis of Passive Retro-Reflector Based Tracking in
   Free-Space Optical Communications with Pointing Errors", arXiv:2303.09151 (v1),
   https://arxiv.org/abs/2303.09151, DOI: https://doi.org/10.1109/TVT.2023.3255894. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09151.SystemModel
public import PaperLib.Probability.Distributions.Rayleigh

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.NoncentralChi.Basic

/-!
# Even Rayleigh Moments, Cosine Product Integrals, and Gaussian Beam Taylor Approximation

This module formalizes the foundational analytic ingredients of Section III-C
and Appendix B of `arXiv:2303.09151v1` under standard Lean axioms:

- **Even Rayleigh Moments (`\label{rayleighmoment}`, Eq. (30))**: closed-form formula
  $\mu_{\sigma_s}^{(2\nu)} = 2^\nu \nu!\, \sigma_s^{2\nu}$, measure-theoretic bridge to
  `ProbabilityTheory.rayleighMeasure σ_s`, $(0, \infty)$ density integral derivation, and
  pushforward norm identification from `beamDisplacementMeasure σ_s 0` to `rayleighMeasure σ_s`.
- **Cosine Product Integral (`\label{cosintegral}`, Eq. (31))**: $2\ell$-factor definite integral
  $\mathcal{C}(\eta_1, \dots, \eta_{2\ell}) = \int_0^{2\pi} \prod_{i=1}^{2\ell}
  \cos(\theta - \eta_i)\, d\theta$, odd-order vanishing, $\binom{2\ell}{\ell}$-subset formula, and
  repaired symmetric-group permutation sum over $S_{2\ell}$.
- **Second-Order Taylor Approximation of Gaussian Beam Profile (`\label{dbeamapprox}`, Appendix B,
  Eq. (33))**: vector and polar second-order Taylor approximations around $\mathbf{d} = 0$,
  agreement of zeroth, first, and second radial derivatives at $\delta = 0$, and the full
  two-dimensional remainder bound $Z_i(\mathbf{s}_i + \mathbf{d}) -
  Z_{i,\mathrm{approx}}(\mathbf{s}_i, \mathbf{d}) = o(\|\mathbf{d}\|^2)$ as $\mathbf{d} \to 0$.

## Main declarations

- `rayleighEvenMoment`, `rayleighEvenMoment_def`, `rayleighEvenMoment_zero`,
  `rayleighEvenMoment_one`, `integral_pow_rayleighMeasure_eq_rayleighEvenMoment`,
  `integral_rayleigh_even_moment`, `map_norm_beamDisplacementMeasure_zero_eq_rayleighMeasure`,
  `integral_norm_pow_beamDisplacementMeasure_zero`: Eq. (30).
- `cosProductIntegral`, `cosProductIntegral_def`, `cosProductIntegral_zero`,
  `integral_eq_zero_of_add_pi_eq_neg`, `odd_cosProductIntegral_eq_zero`,
  `cosProductIntegral_eq_sum_powersetCard`, `firstHalfIdx`, `firstHalfIdx_def`,
  `val_firstHalfIdx`, `secondHalfIdx`, `secondHalfIdx_def`, `val_secondHalfIdx`,
  `cosProductIntegral_eq_sum_perm`: Eq. (31).
- `approxBeamPointingLossVec`, `approxBeamPointingLossVec_def`, `approxBeamPointingLossPolar`,
  `approxBeamPointingLossPolar_def`, `approxBeamPointingLossVec_eq_polar`,
  `approxBeamPointingLossPolar_zero_eq`, `deriv_gaussianBeamPointingLoss_polar_zero_eq`,
  `deriv_deriv_gaussianBeamPointingLoss_polar_zero_eq`,
  `gaussianBeamPointingLoss_sub_approx_isLittleO`: Appendix B, Eq. (33).

## Formalization Notes

Printed Eq. (31) omits the permutation subscript $k$ inside the cosine
argument, writing $\cos(\sum_{j=1}^\ell (\eta_j - \eta_{\ell+j}))$ instead of
$\cos(\sum_{j=1}^\ell (\eta_{k_j} - \eta_{k_{\ell+j}}))$; `cosProductIntegral_eq_sum_perm` proves
the repaired identity (see `Papers/arxiv_2303_09151/README.md` and `NumericalAnalysis.lean`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace Papers.arxiv_2303_09151

/-! ### Even Rayleigh Moments (`\label{rayleighmoment}`, Eq. (30)) -/

/-- The $2\nu$-th moment of the Rayleigh distribution with scale parameter $\sigma_s$:
$\mu_{\sigma_s}^{(2\nu)} = 2^\nu \nu!\, \sigma_s^{2\nu}$ (`\label{rayleighmoment}`, Eq. (30)). -/
def rayleighEvenMoment (σ_s : ℝ) (ν : ℕ) : ℝ :=
  2 ^ ν * (ν.factorial : ℝ) * σ_s ^ (2 * ν)

theorem rayleighEvenMoment_def (σ_s : ℝ) (ν : ℕ) :
    rayleighEvenMoment σ_s ν = 2 ^ ν * (ν.factorial : ℝ) * σ_s ^ (2 * ν) := by rfl

@[simp]
theorem rayleighEvenMoment_zero (σ_s : ℝ) : rayleighEvenMoment σ_s 0 = 1 := by
  simp [rayleighEvenMoment]

@[simp]
theorem rayleighEvenMoment_one (σ_s : ℝ) : rayleighEvenMoment σ_s 1 = 2 * σ_s ^ 2 := by
  simp [rayleighEvenMoment]

/-- Measure-theoretic even moment identity bridging `ProbabilityTheory.rayleighMeasure σ_s`
to `rayleighEvenMoment σ_s ν` (`\label{rayleighmoment}`, Eq. (30)):
$\int \delta^{2\nu}\, d\mathrm{Rayleigh}(\sigma_s) = 2^\nu \nu!\, \sigma_s^{2\nu}$. -/
theorem integral_pow_rayleighMeasure_eq_rayleighEvenMoment {σ_s : ℝ} (hσ : 0 < σ_s) (ν : ℕ) :
    ∫ δ, δ ^ (2 * ν) ∂ProbabilityTheory.rayleighMeasure σ_s = rayleighEvenMoment σ_s ν := by
  rw [ProbabilityTheory.integral_pow_rayleighMeasure hσ (2 * ν)]
  have hdiv : 1 + ((2 * ν : ℕ) : ℝ) / 2 = (ν : ℝ) + 1 := by
    push_cast
    ring
  have hpow : (√2 * σ_s) ^ (2 * ν) = 2 ^ ν * σ_s ^ (2 * ν) := by
    rw [mul_pow, pow_mul (√2) 2 ν, Real.sq_sqrt two_pos.le]
  rw [hdiv, Real.Gamma_nat_eq_factorial ν, hpow, rayleighEvenMoment_def]
  ring

/-- Exact integral derivation of the $2\nu$-th Rayleigh moment (`\label{rayleighmoment}`, Eq. (30)):
for $\sigma_s > 0$ and $\nu \in \mathbb{N}$,
$\int_0^\infty \delta^{2\nu} \frac{\delta}{\sigma_s^2} e^{-\frac{\delta^2}{2\sigma_s^2}}\, d\delta
  = 2^\nu \nu!\, \sigma_s^{2\nu}$. -/
theorem integral_rayleigh_even_moment {σ_s : ℝ} (hσ : 0 < σ_s) (ν : ℕ) :
    ∫ δ in Ioi (0 : ℝ),
        δ ^ (2 * ν) * (δ / σ_s ^ 2 * Real.exp (-δ ^ 2 / (2 * σ_s ^ 2))) =
      rayleighEvenMoment σ_s ν := by
  rw [← integral_pow_rayleighMeasure_eq_rayleighEvenMoment hσ ν,
    ProbabilityTheory.integral_rayleighMeasure_eq, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun δ ↦ ?_)
  dsimp only
  by_cases hδ : 0 < δ
  · rw [indicator_of_mem hδ, ProbabilityTheory.rayleighPDFReal_of_pos hσ hδ, smul_eq_mul]
    ring
  · rw [indicator_of_notMem hδ,
      ProbabilityTheory.rayleighPDFReal_of_nonpos (not_lt.mp hδ), zero_smul]

/-- At zero boresight offset $\mathbf{s}_i = 0$, the Euclidean norm $\|\mathbf{d}\|$ of the
bivariate Gaussian beam displacement $\mathbf{d} \sim \mathcal{N}(0, \sigma_s^2 I_2)$ has exact
law `ProbabilityTheory.rayleighMeasure σ_s`. -/
theorem map_norm_beamDisplacementMeasure_zero_eq_rayleighMeasure {σ_s : ℝ} (hσ : 0 < σ_s) :
    (beamDisplacementMeasure σ_s 0).map (fun d ↦ ‖d‖) =
      ProbabilityTheory.rayleighMeasure σ_s := by
  rw [map_norm_beamDisplacementMeasure hσ 0, nnNorm_zero, zero_div,
    TauCeti.Probability.noncentralChiMeasure_zero_noncentrality,
    ProbabilityTheory.rayleighMeasure_eq_chiMeasure hσ]

/-- Even moments of $\|\mathbf{d}\|$ under the centered bivariate Gaussian displacement law
$\mathcal{N}(0, \sigma_s^2 I_2)$ equal `rayleighEvenMoment σ_s ν`. -/
theorem integral_norm_pow_beamDisplacementMeasure_zero {σ_s : ℝ} (hσ : 0 < σ_s) (ν : ℕ) :
    ∫ d : EuclideanSpace ℝ (Fin 2), ‖d‖ ^ (2 * ν) ∂beamDisplacementMeasure σ_s 0 =
      rayleighEvenMoment σ_s ν := by
  rw [← integral_pow_rayleighMeasure_eq_rayleighEvenMoment hσ ν,
    ← map_norm_beamDisplacementMeasure_zero_eq_rayleighMeasure hσ,
    integral_map continuous_norm.aemeasurable (by fun_prop)]

/-! ### Definite Integral of a Product of Cosine Functions (`\label{cosintegral}`, Eq. (31)) -/

/-- Definite integral of a product of $2\ell$ shifted cosine functions (`\label{cosintegral}`,
Eq. (31)):
$\mathcal{C}(\eta_1, \dots, \eta_{2\ell}) =
  \int_0^{2\pi} \prod_{i=1}^{2\ell} \cos(\theta - \eta_i)\, d\theta$. -/
def cosProductIntegral (ℓ : ℕ) (η : Fin (2 * ℓ) → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), ∏ i : Fin (2 * ℓ), Real.cos (θ - η i)

theorem cosProductIntegral_def (ℓ : ℕ) (η : Fin (2 * ℓ) → ℝ) :
    cosProductIntegral ℓ η =
      ∫ θ in (0 : ℝ)..(2 * π), ∏ i : Fin (2 * ℓ), Real.cos (θ - η i) := by rfl

@[simp]
theorem cosProductIntegral_zero (η : Fin (2 * 0) → ℝ) :
    cosProductIntegral 0 η = 2 * π := by
  simp [cosProductIntegral]

/-- Any continuous function $f : \mathbb{R} \to \mathbb{R}$ that changes sign under translation by
$\pi$ ($f(\theta + \pi) = -f(\theta)$) has vanishing integral over $[0, 2\pi]$. -/
theorem integral_eq_zero_of_add_pi_eq_neg {f : ℝ → ℝ} (hf : Continuous f)
    (hanti : ∀ θ : ℝ, f (θ + π) = -f θ) :
    ∫ θ in (0 : ℝ)..(2 * π), f θ = 0 := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 π) (hf.intervalIntegrable π (2 * π))).symm
  have hshift : ∫ θ in π..(2 * π), f θ = ∫ θ in (0 : ℝ)..π, f (θ + π) := by
    have h2 : (0 : ℝ) + π = π := zero_add π
    have h2pi : π + π = 2 * π := (two_mul π).symm
    simpa only [h2, h2pi] using
      (intervalIntegral.integral_comp_add_right f π (a := (0 : ℝ)) (b := π)).symm
  rw [hsplit, hshift]
  simp_rw [hanti, intervalIntegral.integral_neg, add_neg_cancel]

/-- The integral over $[0, 2\pi]$ of a product of an odd number $2\ell + 1$ of shifted cosine
functions vanishes identically. -/
theorem odd_cosProductIntegral_eq_zero (ℓ : ℕ) (η : Fin (2 * ℓ + 1) → ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), (∏ i : Fin (2 * ℓ + 1), Real.cos (θ - η i)) = 0 := by
  refine integral_eq_zero_of_add_pi_eq_neg (by fun_prop) fun θ ↦ ?_
  have hcos : ∀ i : Fin (2 * ℓ + 1), Real.cos (θ + π - η i) = -Real.cos (θ - η i) := fun i ↦ by
    rw [show θ + π - η i = (θ - η i) + π by ring, Real.cos_add_pi]
  simp_rw [hcos]
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hodd : (-1 : ℝ) ^ (2 * ℓ + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  rw [hodd, neg_one_mul]

private lemma point_prod_cos_eq_sum_powerset {m : ℕ} (η : Fin m → ℝ) (θ : ℝ) :
    (∏ i : Fin m, Real.cos (θ - η i)) =
      (1 / 2 ^ m : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        Real.cos (∑ i ∈ S, (θ - η i) - ∑ i ∈ Finset.univ \ S, (θ - η i)) := by
  have hC :
      ((∏ i : Fin m, Real.cos (θ - η i) : ℝ) : ℂ) =
        ((1 / 2 ^ m : ℝ) : ℂ) * ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
          Complex.exp
            (((∑ i ∈ S, (θ - η i) - ∑ i ∈ Finset.univ \ S, (θ - η i) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_prod]
    have hfac : ∀ i : Fin m, (Real.cos (θ - η i) : ℂ) =
        (1 / 2 : ℂ) * (Complex.exp (((θ - η i : ℝ) : ℂ) * Complex.I) +
          Complex.exp ((-((θ - η i : ℝ) : ℂ)) * Complex.I)) := fun i ↦ by
      rw [Complex.ofReal_cos, Complex.cos, neg_mul]; ring
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      one_div_pow, Finset.prod_add]
    congr 1
    · push_cast; ring
    · refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      simp only [← Finset.sum_mul, Finset.sum_neg_distrib, Complex.ofReal_sub,
        Complex.ofReal_sum]
      ring
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum] at hre
  rw [hre]; congr 1; exact Finset.sum_congr rfl fun S _ ↦ Complex.exp_ofReal_mul_I_re _

private lemma integral_cos_int_mul_sub (k : ℤ) (α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * θ - α) =
      if k = 0 then 2 * π * Real.cos α else 0 := by
  split_ifs with hk
  · subst hk; simp [Real.cos_neg]
  · have hkne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    let F : ℝ → ℝ := fun θ ↦ Real.sin ((k : ℝ) * θ - α) / (k : ℝ)
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt F (Real.cos ((k : ℝ) * θ - α)) θ :=
      fun θ _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t - α) (k : ℝ) θ := by
          simpa using ((hasDerivAt_id θ).const_mul (k : ℝ)).sub_const α
        convert (h1.sin.div_const (k : ℝ)) using 1; field_simp [hkne]
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ - α)) volume 0 (2 * π) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ - α)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : F (2 * π) = F 0 := by
      dsimp [F]; rw [mul_zero, zero_sub, show (k : ℝ) * (2 * π) - α = -α + k * (2 * π) by ring,
        Real.sin_add_int_mul_two_pi]
    rw [hper, sub_self]

/-- Subset-sum representation of `cosProductIntegral`:
$\int_0^{2\pi} \prod_{i=1}^{2\ell} \cos(\theta - \eta_i)\, d\theta
  = \frac{2\pi}{2^{2\ell}} \sum_{|S| = \ell}
    \cos\left(\sum_{i \in S} \eta_i - \sum_{i \notin S} \eta_i\right)$. -/
theorem cosProductIntegral_eq_sum_powersetCard (ℓ : ℕ) (η : Fin (2 * ℓ) → ℝ) :
    cosProductIntegral ℓ η =
      (2 * π / 2 ^ (2 * ℓ)) *
        ∑ S ∈ Finset.powersetCard ℓ (Finset.univ : Finset (Fin (2 * ℓ))),
          Real.cos (∑ i ∈ S, η i - ∑ i ∈ Finset.univ \ S, η i) := by
  rw [cosProductIntegral]; simp_rw [point_prod_cos_eq_sum_powerset η]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_finsetSum]
  · simp_rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin (2 * ℓ))).powerset,
        (∫ θ in (0 : ℝ)..(2 * π),
          Real.cos (∑ i ∈ S, (θ - η i) - ∑ i ∈ Finset.univ \ S, (θ - η i))) =
        if S.card = ℓ then 2 * π * Real.cos (∑ i ∈ S, η i - ∑ i ∈ Finset.univ \ S, η i) else 0 := by
      intro S _
      have hcard_compl : (Finset.univ \ S).card = 2 * ℓ - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hle : S.card ≤ 2 * ℓ := by simpa using Finset.card_le_univ S
      let k : ℤ := (S.card : ℤ) - ((Finset.univ \ S).card : ℤ)
      have hrew : ∀ θ : ℝ,
          (∑ i ∈ S, (θ - η i) - ∑ i ∈ Finset.univ \ S, (θ - η i)) =
            (k : ℝ) * θ - (∑ i ∈ S, η i - ∑ i ∈ Finset.univ \ S, η i) := fun θ ↦ by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, k, Int.cast_sub,
          Int.cast_natCast]; ring
      simp_rw [hrew]; rw [integral_cos_int_mul_sub]
      have hk0 : k = 0 ↔ S.card = ℓ := by dsimp [k]; rw [hcard_compl]; omega
      by_cases hS : S.card = ℓ
      · rw [ite_eq_left (hk0.mpr hS), ite_eq_left hS]
      · rw [ite_eq_right (mt hk0.mp hS), ite_eq_right hS]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.powersetCard_eq_filter,
      ← Finset.mul_sum]; ring
  · intro S _
    exact (by fun_prop : Continuous fun θ : ℝ ↦
      Real.cos (∑ i ∈ S, (θ - η i) - ∑ i ∈ Finset.univ \ S, (θ - η i))).integrableOn_Ioc

/-- Embedding of the first $\ell$ indices $\{0, \dots, \ell - 1\}$ into $\mathrm{Fin}(2\ell)$. -/
def firstHalfIdx (ℓ : ℕ) (j : Fin ℓ) : Fin (2 * ℓ) := ⟨j.1, by omega⟩

theorem firstHalfIdx_def (ℓ : ℕ) (j : Fin ℓ) :
    firstHalfIdx ℓ j = ⟨j.1, by omega⟩ := by rfl

@[simp]
theorem val_firstHalfIdx (ℓ : ℕ) (j : Fin ℓ) :
    (firstHalfIdx ℓ j).val = j.val := by rfl

/-- Embedding of the second $\ell$ indices $\{\ell, \dots, 2\ell - 1\}$ into
$\mathrm{Fin}(2\ell)$. -/
def secondHalfIdx (ℓ : ℕ) (j : Fin ℓ) : Fin (2 * ℓ) := ⟨ℓ + j.1, by omega⟩

theorem secondHalfIdx_def (ℓ : ℕ) (j : Fin ℓ) :
    secondHalfIdx ℓ j = ⟨ℓ + j.1, by omega⟩ := by rfl

@[simp]
theorem val_secondHalfIdx (ℓ : ℕ) (j : Fin ℓ) :
    (secondHalfIdx ℓ j).val = ℓ + j.val := by rfl

private lemma firstHalfIdx_injective (ℓ : ℕ) : Function.Injective (firstHalfIdx ℓ) :=
  fun _ _ h ↦ Fin.ext (by simpa [firstHalfIdx] using congrArg Fin.val h)

private lemma secondHalfIdx_injective (ℓ : ℕ) : Function.Injective (secondHalfIdx ℓ) :=
  fun _ _ h ↦ Fin.ext (by simpa [secondHalfIdx] using congrArg Fin.val h)

private def permFirstHalf (ℓ : ℕ) (σ : Equiv.Perm (Fin (2 * ℓ))) : Finset (Fin (2 * ℓ)) :=
  Finset.univ.image (σ ∘ firstHalfIdx ℓ)

private def permSecondHalf (ℓ : ℕ) (σ : Equiv.Perm (Fin (2 * ℓ))) : Finset (Fin (2 * ℓ)) :=
  Finset.univ.image (σ ∘ secondHalfIdx ℓ)

private lemma permFirstHalf_mem_powersetCard (ℓ : ℕ) (σ : Equiv.Perm (Fin (2 * ℓ))) :
    permFirstHalf ℓ σ ∈ Finset.powersetCard ℓ (Finset.univ : Finset (Fin (2 * ℓ))) := by
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ _, ?_⟩
  rw [permFirstHalf,
    Finset.card_image_of_injective _ (σ.injective.comp (firstHalfIdx_injective ℓ)),
    Finset.card_univ, Fintype.card_fin]

private lemma compl_permFirstHalf_eq_permSecondHalf (ℓ : ℕ) (σ : Equiv.Perm (Fin (2 * ℓ))) :
    Finset.univ \ permFirstHalf ℓ σ = permSecondHalf ℓ σ := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, permFirstHalf, permSecondHalf,
    Finset.mem_image, Function.comp_apply]
  constructor
  · intro hx
    let u := σ.symm x
    by_cases hu : u.1 < ℓ
    · exfalso; apply hx; refine ⟨⟨u.1, hu⟩, ?_⟩
      have heq : firstHalfIdx ℓ ⟨u.1, hu⟩ = u := Fin.ext rfl
      rw [heq]; exact σ.apply_symm_apply x
    · have hge : ℓ ≤ u.1 := Nat.le_of_not_lt hu
      have hlt : u.1 - ℓ < ℓ := by omega
      refine ⟨⟨u.1 - ℓ, hlt⟩, ?_⟩
      have heq : secondHalfIdx ℓ ⟨u.1 - ℓ, hlt⟩ = u := Fin.ext (by dsimp [secondHalfIdx]; omega)
      rw [heq]; exact σ.apply_symm_apply x
  · rintro ⟨j2, rfl⟩ ⟨j1, hj1⟩
    have heq := congrArg Fin.val (σ.injective hj1)
    dsimp [firstHalfIdx, secondHalfIdx] at heq; omega

private lemma exists_perm_image_eq (ℓ : ℕ)
    {S_1 S_2 : Finset (Fin (2 * ℓ))} (hcard : S_1.card = S_2.card) :
    ∃ τ : Equiv.Perm (Fin (2 * ℓ)), S_1.image τ = S_2 := by
  let e1 : S_1 ≃ S_2 := Fintype.equivOfCardEq (by simpa using hcard)
  let e2 : (S_1ᶜ : Finset (Fin (2 * ℓ))) ≃ (S_2ᶜ : Finset (Fin (2 * ℓ))) :=
    Fintype.equivOfCardEq (by simp [hcard])
  let s1 : Equiv.Perm (Fin (2 * ℓ)) :=
    { toFun := fun x ↦ if hx : x ∈ S_1 then (e1 ⟨x, hx⟩ : Fin (2 * ℓ))
        else (e2 ⟨x, Finset.mem_compl.mpr hx⟩ : Fin (2 * ℓ))
      invFun := fun y ↦ if hy : y ∈ S_2 then (e1.symm ⟨y, hy⟩ : Fin (2 * ℓ))
        else (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩ : Fin (2 * ℓ))
      left_inv := fun x ↦ by
        by_cases hx : x ∈ S_1 <;> simp [hx, (e1 ⟨x, _⟩).2,
          Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr _⟩).2]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ S_2 <;> simp [hy, (e1.symm ⟨y, _⟩).2,
          Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr _⟩).2] }
  refine ⟨s1, ?_⟩
  ext y; simp only [Finset.mem_image]
  refine ⟨?_, fun hy ↦ ⟨s1.symm y, ?_, s1.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    change (if hx : x ∈ S_1 then (e1 ⟨x, hx⟩ : Fin (2 * ℓ))
      else (e2 ⟨x, Finset.mem_compl.mpr hx⟩ : Fin (2 * ℓ))) ∈ S_2
    rw [dite_eq_left hx]; exact (e1 ⟨x, hx⟩).2
  · change (if hy : y ∈ S_2 then (e1.symm ⟨y, hy⟩ : Fin (2 * ℓ))
      else (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩ : Fin (2 * ℓ))) ∈ S_1
    rw [dite_eq_left hy]; exact (e1.symm ⟨y, hy⟩).2

private lemma card_permFirstHalf_fiber_eq (ℓ : ℕ) {S : Finset (Fin (2 * ℓ))}
    (hS : S ∈ Finset.powersetCard ℓ (Finset.univ : Finset (Fin (2 * ℓ)))) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * ℓ)) ↦ permFirstHalf ℓ σ = S).card =
      ℓ.factorial * ℓ.factorial := by
  let fiber : Finset (Fin (2 * ℓ)) → Finset (Equiv.Perm (Fin (2 * ℓ))) :=
    fun T ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * ℓ)) ↦ permFirstHalf ℓ σ = T
  have hperm_image : ∀ (σ ρ : Equiv.Perm (Fin (2 * ℓ))),
      permFirstHalf ℓ (σ.trans ρ) = (permFirstHalf ℓ σ).image ρ := fun σ ρ ↦ by
    ext y; simp [permFirstHalf]
  have hfiber_eq : ∀ T ∈ Finset.powersetCard ℓ (Finset.univ : Finset (Fin (2 * ℓ))),
      (fiber T).card = (fiber S).card := by
    intro T hT
    obtain ⟨τ, hτ⟩ := exists_perm_image_eq ℓ
      ((Finset.mem_powersetCard.mp hS).2.trans (Finset.mem_powersetCard.mp hT).2.symm)
    refine Finset.card_bij (fun σ _ ↦ σ.trans τ.symm) ?_ ?_ ?_
    · intro σ hσ; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [hperm_image, hσ, ← hτ]; ext x; simp
    · intro σ_1 _ σ_2 _ h12
      exact Equiv.Perm.ext fun x ↦ τ.symm.injective (Equiv.Perm.ext_iff.mp h12 x)
    · intro σ hσ; refine ⟨σ.trans τ, ?_, by ext x; simp⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [hperm_image, hσ, hτ]
  have hsum :
      (∑ T ∈ Finset.powersetCard ℓ (Finset.univ : Finset (Fin (2 * ℓ))), (fiber T).card) =
        (2 * ℓ).factorial := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := permFirstHalf ℓ)
      (s := (Finset.univ : Finset (Equiv.Perm (Fin (2 * ℓ)))))
      (t := Finset.powersetCard ℓ (Finset.univ : Finset (Fin (2 * ℓ))))
      (fun σ _ ↦ permFirstHalf_mem_powersetCard ℓ σ)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1; exact h1.symm
  rw [Finset.sum_congr rfl hfiber_eq, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : ℓ ≤ 2 * ℓ)
  rw [show 2 * ℓ - ℓ = ℓ by omega, mul_assoc] at hchoose
  exact Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (by omega)) (hsum.trans hchoose.symm)

/-- **Repaired Cosine Product Integral Identity** (`\label{cosintegral}`, Eq. (31)):
For every $\ell \in \mathbb{N}$ and $\eta : \mathrm{Fin}(2\ell) \to \mathbb{R}$,
$\mathcal{C}(\eta_1, \dots, \eta_{2\ell}) =
  \int_0^{2\pi} \prod_{i=1}^{2\ell} \cos(\theta - \eta_i)\, d\theta
  = \frac{2\pi}{2^{2\ell}(\ell!)^2} \sum_{\sigma \in S_{2\ell}}
    \cos\left(\sum_{j=1}^\ell (\eta_{\sigma(j)} - \eta_{\sigma(\ell+j)})\right)$. -/
theorem cosProductIntegral_eq_sum_perm (ℓ : ℕ) (η : Fin (2 * ℓ) → ℝ) :
    cosProductIntegral ℓ η =
      (2 * π / (2 ^ (2 * ℓ) * (ℓ.factorial : ℝ) ^ 2)) *
        ∑ σ : Equiv.Perm (Fin (2 * ℓ)),
          Real.cos (∑ j : Fin ℓ, (η (σ (firstHalfIdx ℓ j)) - η (σ (secondHalfIdx ℓ j)))) := by
  rw [cosProductIntegral_eq_sum_powersetCard]
  have hperm_sum :
      (∑ σ : Equiv.Perm (Fin (2 * ℓ)),
          Real.cos (∑ j : Fin ℓ, (η (σ (firstHalfIdx ℓ j)) - η (σ (secondHalfIdx ℓ j))))) =
        (ℓ.factorial : ℝ) ^ 2 *
          ∑ S ∈ Finset.powersetCard ℓ (Finset.univ : Finset (Fin (2 * ℓ))),
            Real.cos (∑ i ∈ S, η i - ∑ i ∈ Finset.univ \ S, η i) := by
    have hterm : ∀ σ : Equiv.Perm (Fin (2 * ℓ)),
        Real.cos (∑ j : Fin ℓ, (η (σ (firstHalfIdx ℓ j)) - η (σ (secondHalfIdx ℓ j)))) =
          Real.cos (∑ i ∈ permFirstHalf ℓ σ, η i -
            ∑ i ∈ Finset.univ \ permFirstHalf ℓ σ, η i) := fun σ ↦ by
      rw [compl_permFirstHalf_eq_permSecondHalf, permFirstHalf, permSecondHalf,
        Finset.sum_image (fun _ _ _ _ h ↦ (σ.injective.comp (firstHalfIdx_injective ℓ)) h),
        Finset.sum_image (fun _ _ _ _ h ↦ (σ.injective.comp (secondHalfIdx_injective ℓ)) h),
        ← Finset.sum_sub_distrib]; rfl
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (fun σ _ ↦ permFirstHalf_mem_powersetCard ℓ σ),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hconst :
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * ℓ)) ↦ permFirstHalf ℓ σ = S),
            Real.cos (∑ i ∈ permFirstHalf ℓ σ, η i -
              ∑ i ∈ Finset.univ \ permFirstHalf ℓ σ, η i)) =
          ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * ℓ)) ↦ permFirstHalf ℓ σ = S),
            Real.cos (∑ i ∈ S, η i - ∑ i ∈ Finset.univ \ S, η i) :=
      Finset.sum_congr rfl fun _ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, card_permFirstHalf_fiber_eq ℓ hS,
      Nat.cast_mul, sq]
  rw [hperm_sum]
  have hfac : (ℓ.factorial : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ))
  field_simp [hfac]

/-! ### Second-Order Taylor Approximation of Gaussian Beam Profile (`\label{dbeamapprox}`,
  Eq. (33)) -/

/-- Second-order Taylor approximation of the Gaussian beam pointing loss $Z_i$ around the CCR
position vector $\mathbf{s}_i \in \mathbb{R}^2$ for beam displacement vector
$\mathbf{d} \in \mathbb{R}^2$ (`\label{dbeamapprox}`, Appendix B, Eq. (33)):
$Z_i \approx A_0 e^{-\frac{2\|\mathbf{s}_i\|^2}{w^2}}
  \left\{1 - \frac{4}{w^2}\mathbf{s}_i^T\mathbf{d} +
    \frac{1}{2}\left(\frac{16}{w^4}(\mathbf{s}_i^T\mathbf{d})^2 -
      \frac{4}{w^2}\|\mathbf{d}\|^2\right)\right\}$. -/
def approxBeamPointingLossVec (A_0 w : ℝ) (s_i d : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  A_0 * Real.exp (-2 * ‖s_i‖ ^ 2 / w ^ 2) *
    (1 - 4 / w ^ 2 * @inner ℝ _ _ s_i d +
      (1 / 2 : ℝ) * (16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 - 4 / w ^ 2 * ‖d‖ ^ 2))

theorem approxBeamPointingLossVec_def (A_0 w : ℝ) (s_i d : EuclideanSpace ℝ (Fin 2)) :
    approxBeamPointingLossVec A_0 w s_i d =
      A_0 * Real.exp (-2 * ‖s_i‖ ^ 2 / w ^ 2) *
        (1 - 4 / w ^ 2 * @inner ℝ _ _ s_i d +
          (1 / 2 : ℝ) * (16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 - 4 / w ^ 2 * ‖d‖ ^ 2)) := by rfl

/-- Polar form of the second-order Taylor approximated Gaussian beam pointing loss $Z_i$ for
$\mathbf{s}_i = (s_i\cos\phi_i, s_i\sin\phi_i)$ and
$\mathbf{d} = (\delta\cos\theta, \delta\sin\theta)$ appearing inside Eq. (34):
$A_0 e^{-\frac{2s_i^2}{w^2}} \left(1 - \frac{4s_i}{w^2}\delta\cos(\phi_i - \theta)
  + \frac{8s_i^2}{w^4}\delta^2\cos^2(\phi_i - \theta) - \frac{2}{w^2}\delta^2\right)$. -/
def approxBeamPointingLossPolar (A_0 w s_i φ_i δ θ : ℝ) : ℝ :=
  A_0 * Real.exp (-2 * s_i ^ 2 / w ^ 2) *
    (1 - 4 * s_i / w ^ 2 * δ * Real.cos (φ_i - θ) +
      8 * s_i ^ 2 / w ^ 4 * δ ^ 2 * Real.cos (φ_i - θ) ^ 2 - 2 / w ^ 2 * δ ^ 2)

theorem approxBeamPointingLossPolar_def (A_0 w s_i φ_i δ θ : ℝ) :
    approxBeamPointingLossPolar A_0 w s_i φ_i δ θ =
      A_0 * Real.exp (-2 * s_i ^ 2 / w ^ 2) *
        (1 - 4 * s_i / w ^ 2 * δ * Real.cos (φ_i - θ) +
          8 * s_i ^ 2 / w ^ 4 * δ ^ 2 * Real.cos (φ_i - θ) ^ 2 - 2 / w ^ 2 * δ ^ 2) := by rfl

/-- In polar coordinates $\mathbf{s}_i = \mathrm{polarVec}(s_i, \phi_i)$ and
$\mathbf{d} = \mathrm{polarVec}(\delta, \theta)$, the vector Taylor approximation
`approxBeamPointingLossVec` coincides identically with the polar
expression `approxBeamPointingLossPolar` in `\label{jointmomentproof}`. -/
theorem approxBeamPointingLossVec_eq_polar (A_0 w s_i φ_i δ θ : ℝ) :
    approxBeamPointingLossVec A_0 w (polarVec s_i φ_i) (polarVec δ θ) =
      approxBeamPointingLossPolar A_0 w s_i φ_i δ θ := by
  rw [approxBeamPointingLossVec, approxBeamPointingLossPolar, norm_polarVec_sq, norm_polarVec_sq,
    inner_polarVec]
  ring

/-- At zero displacement ($\delta = 0$), the exact Gaussian beam profile and its second-order
Taylor approximation agree (`\label{dbeamapprox}`, Eq. (33)). -/
theorem approxBeamPointingLossPolar_zero_eq (A_0 w s_i φ_i θ : ℝ) :
    approxBeamPointingLossPolar A_0 w s_i φ_i 0 θ =
      gaussianBeamPointingLoss A_0 w (superpositionVec (polarVec s_i φ_i) (polarVec 0 θ)) := by
  rw [gaussianBeamPointingLoss_polar, approxBeamPointingLossPolar]
  ring_nf

private lemma hasDerivAt_gaussianBeamPointingLoss_polar (A_0 w s_i φ_i θ δ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        gaussianBeamPointingLoss A_0 w (superpositionVec (polarVec s_i φ_i) (polarVec t θ)))
      (A_0 * Real.exp (-2 * (s_i ^ 2 + δ ^ 2 + 2 * s_i * δ * Real.cos (φ_i - θ)) / w ^ 2) *
        ((-4 * δ - 4 * s_i * Real.cos (φ_i - θ)) / w ^ 2)) δ := by
  simp_rw [gaussianBeamPointingLoss_polar]
  have hq : HasDerivAt
      (fun t : ℝ ↦ -2 * (s_i ^ 2 + t ^ 2 + 2 * s_i * t * Real.cos (φ_i - θ)) / w ^ 2)
      ((-4 * δ - 4 * s_i * Real.cos (φ_i - θ)) / w ^ 2) δ := by
    have hp : HasDerivAt
        (fun t : ℝ ↦ s_i ^ 2 + t ^ 2 + 2 * s_i * t * Real.cos (φ_i - θ))
        (0 + 2 * δ ^ (2 - 1) * 1 + 2 * s_i * 1 * Real.cos (φ_i - θ)) δ :=
      ((hasDerivAt_const δ (s_i ^ 2)).add ((hasDerivAt_id δ).pow 2)).add
        (((hasDerivAt_id δ).const_mul (2 * s_i)).mul_const (Real.cos (φ_i - θ)))
    convert (hp.const_mul (-2 : ℝ)).div_const (w ^ 2) using 1; ring
  convert hq.exp.const_mul A_0 using 1; ring

private lemma hasDerivAt_approxBeamPointingLossPolar (A_0 w s_i φ_i θ δ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ approxBeamPointingLossPolar A_0 w s_i φ_i t θ)
      (A_0 * Real.exp (-2 * s_i ^ 2 / w ^ 2) *
        (-4 * s_i / w ^ 2 * Real.cos (φ_i - θ) +
          16 * s_i ^ 2 / w ^ 4 * δ * Real.cos (φ_i - θ) ^ 2 - 4 / w ^ 2 * δ)) δ := by
  unfold approxBeamPointingLossPolar
  have hp : HasDerivAt
      (fun t : ℝ ↦ 1 - 4 * s_i / w ^ 2 * t * Real.cos (φ_i - θ) +
        8 * s_i ^ 2 / w ^ 4 * t ^ 2 * Real.cos (φ_i - θ) ^ 2 - 2 / w ^ 2 * t ^ 2)
      ((0 - 4 * s_i / w ^ 2 * 1 * Real.cos (φ_i - θ) +
        8 * s_i ^ 2 / w ^ 4 * (2 * δ ^ (2 - 1) * 1) * Real.cos (φ_i - θ) ^ 2) -
        2 / w ^ 2 * (2 * δ ^ (2 - 1) * 1)) δ :=
    (((hasDerivAt_const δ (1 : ℝ)).sub
      (((hasDerivAt_id δ).const_mul (4 * s_i / w ^ 2)).mul_const (Real.cos (φ_i - θ)))).add
      ((((hasDerivAt_id δ).pow 2).const_mul (8 * s_i ^ 2 / w ^ 4)).mul_const
        (Real.cos (φ_i - θ) ^ 2))).sub (((hasDerivAt_id δ).pow 2).const_mul (2 / w ^ 2))
  convert hp.const_mul (A_0 * Real.exp (-2 * s_i ^ 2 / w ^ 2)) using 1; ring

/-- At zero displacement ($\delta = 0$), the first radial derivative of the exact Gaussian beam
profile along direction $\theta$ coincides with that of `approxBeamPointingLossPolar`
(`\label{dbeamapprox}`, Eq. (33)). -/
theorem deriv_gaussianBeamPointingLoss_polar_zero_eq (A_0 w s_i φ_i θ : ℝ) :
    deriv (fun δ : ℝ ↦
        gaussianBeamPointingLoss A_0 w (superpositionVec (polarVec s_i φ_i) (polarVec δ θ))) 0 =
      deriv (fun δ : ℝ ↦ approxBeamPointingLossPolar A_0 w s_i φ_i δ θ) 0 := by
  rw [(hasDerivAt_gaussianBeamPointingLoss_polar A_0 w s_i φ_i θ 0).deriv,
    (hasDerivAt_approxBeamPointingLossPolar A_0 w s_i φ_i θ 0).deriv]
  ring_nf

/-- At zero displacement ($\delta = 0$), the second radial derivative of the exact Gaussian beam
profile along direction $\theta$ coincides with that of `approxBeamPointingLossPolar`
(`\label{dbeamapprox}`, Eq. (33)). -/
theorem deriv_deriv_gaussianBeamPointingLoss_polar_zero_eq (A_0 w s_i φ_i θ : ℝ) :
    deriv (deriv (fun δ : ℝ ↦
        gaussianBeamPointingLoss A_0 w (superpositionVec (polarVec s_i φ_i) (polarVec δ θ)))) 0 =
      deriv (deriv (fun δ : ℝ ↦ approxBeamPointingLossPolar A_0 w s_i φ_i δ θ)) 0 := by
  have h1_fun : deriv (fun δ : ℝ ↦
      gaussianBeamPointingLoss A_0 w (superpositionVec (polarVec s_i φ_i) (polarVec δ θ))) =
      fun δ : ℝ ↦
        A_0 * Real.exp (-2 * (s_i ^ 2 + δ ^ 2 + 2 * s_i * δ * Real.cos (φ_i - θ)) / w ^ 2) *
          ((-4 * δ - 4 * s_i * Real.cos (φ_i - θ)) / w ^ 2) :=
    funext fun δ ↦ (hasDerivAt_gaussianBeamPointingLoss_polar A_0 w s_i φ_i θ δ).deriv
  have h2_fun : deriv (fun δ : ℝ ↦ approxBeamPointingLossPolar A_0 w s_i φ_i δ θ) =
      fun δ : ℝ ↦
        A_0 * Real.exp (-2 * s_i ^ 2 / w ^ 2) *
          (-4 * s_i / w ^ 2 * Real.cos (φ_i - θ) +
            16 * s_i ^ 2 / w ^ 4 * δ * Real.cos (φ_i - θ) ^ 2 - 4 / w ^ 2 * δ) :=
    funext fun δ ↦ (hasDerivAt_approxBeamPointingLossPolar A_0 w s_i φ_i θ δ).deriv
  rw [h1_fun, h2_fun]
  have hd1 : HasDerivAt
      (fun δ : ℝ ↦
        A_0 * Real.exp (-2 * (s_i ^ 2 + δ ^ 2 + 2 * s_i * δ * Real.cos (φ_i - θ)) / w ^ 2) *
          ((-4 * δ - 4 * s_i * Real.cos (φ_i - θ)) / w ^ 2))
      (A_0 * Real.exp (-2 * s_i ^ 2 / w ^ 2) *
        (16 * s_i ^ 2 / w ^ 4 * Real.cos (φ_i - θ) ^ 2 - 4 / w ^ 2)) 0 := by
    have hleft := hasDerivAt_gaussianBeamPointingLoss_polar A_0 w s_i φ_i θ 0
    simp_rw [gaussianBeamPointingLoss_polar] at hleft
    have hright : HasDerivAt
        (fun δ : ℝ ↦ (-4 * δ - 4 * s_i * Real.cos (φ_i - θ)) / w ^ 2) (-4 / w ^ 2) 0 := by
      have hp : HasDerivAt (fun δ : ℝ ↦ -4 * δ - 4 * s_i * Real.cos (φ_i - θ)) (-4 * 1 - 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul (-4 : ℝ)).sub
          (hasDerivAt_const (0 : ℝ) (4 * s_i * Real.cos (φ_i - θ)))
      convert hp.div_const (w ^ 2) using 1; ring
    convert hleft.mul hright using 1; ring_nf
  have hd2 : HasDerivAt
      (fun δ : ℝ ↦
        A_0 * Real.exp (-2 * s_i ^ 2 / w ^ 2) *
          (-4 * s_i / w ^ 2 * Real.cos (φ_i - θ) +
            16 * s_i ^ 2 / w ^ 4 * δ * Real.cos (φ_i - θ) ^ 2 - 4 / w ^ 2 * δ))
      (A_0 * Real.exp (-2 * s_i ^ 2 / w ^ 2) *
        (16 * s_i ^ 2 / w ^ 4 * Real.cos (φ_i - θ) ^ 2 - 4 / w ^ 2)) 0 := by
    have hp : HasDerivAt
        (fun δ : ℝ ↦ -4 * s_i / w ^ 2 * Real.cos (φ_i - θ) +
          16 * s_i ^ 2 / w ^ 4 * δ * Real.cos (φ_i - θ) ^ 2 - 4 / w ^ 2 * δ)
        ((0 + 16 * s_i ^ 2 / w ^ 4 * 1 * Real.cos (φ_i - θ) ^ 2) - 4 / w ^ 2 * 1) 0 :=
      ((hasDerivAt_const (0 : ℝ) (-4 * s_i / w ^ 2 * Real.cos (φ_i - θ))).add
        (((hasDerivAt_id (0 : ℝ)).const_mul (16 * s_i ^ 2 / w ^ 4)).mul_const
          (Real.cos (φ_i - θ) ^ 2))).sub ((hasDerivAt_id (0 : ℝ)).const_mul (4 / w ^ 2))
    convert hp.const_mul (A_0 * Real.exp (-2 * s_i ^ 2 / w ^ 2)) using 1; ring
  rw [hd1.deriv, hd2.deriv]

/-- Two-dimensional second-order Taylor remainder theorem for the Gaussian beam pointing loss
(`\label{dbeamapprox}`, Appendix B, Eq. (33)): as $\mathbf{d} \to 0$ in $\mathbb{R}^2$,
$Z_i(\mathbf{s}_i + \mathbf{d}) - Z_{i,\mathrm{approx}}(\mathbf{s}_i, \mathbf{d})
  = o(\|\mathbf{d}\|^2)$. -/
theorem gaussianBeamPointingLoss_sub_approx_isLittleO (A_0 w : ℝ)
    (s_i : EuclideanSpace ℝ (Fin 2)) :
    (fun d : EuclideanSpace ℝ (Fin 2) ↦
        gaussianBeamPointingLoss A_0 w (superpositionVec s_i d) -
          approxBeamPointingLossVec A_0 w s_i d) =o[𝓝 0]
      fun d ↦ ‖d‖ ^ 2 := by
  let C : ℝ := A_0 * Real.exp (-2 * ‖s_i‖ ^ 2 / w ^ 2)
  let u : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun d ↦ -2 * (2 * @inner ℝ _ _ s_i d + ‖d‖ ^ 2) / w ^ 2
  have hu_tendsto : Tendsto u (𝓝 0) (𝓝 0) := by
    have hcont : Continuous u := by dsimp [u]; fun_prop
    have h0 : u 0 = 0 := by simp [u]
    exact h0 ▸ hcont.continuousAt (x := 0)
  have hu_bigO : u =O[𝓝 0] fun d ↦ ‖d‖ := by
    refine Asymptotics.isBigO_iff.mpr ⟨(4 * ‖s_i‖ + 2) / w ^ 2, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one] with d hd
    have hd1 : ‖d‖ ≤ 1 := (mem_ball_zero_iff.mp hd).le
    have hinner : |@inner ℝ _ _ s_i d| ≤ ‖s_i‖ * ‖d‖ := abs_real_inner_le_norm s_i d
    have hnum : |-2 * (2 * @inner ℝ _ _ s_i d + ‖d‖ ^ 2)| ≤ (4 * ‖s_i‖ + 2) * ‖d‖ := by
      rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      calc 2 * |2 * @inner ℝ _ _ s_i d + ‖d‖ ^ 2|
          ≤ 2 * (|2 * @inner ℝ _ _ s_i d| + |‖d‖ ^ 2|) := by gcongr; exact abs_add_le _ _
        _ ≤ 2 * (2 * (‖s_i‖ * ‖d‖) + 1 * ‖d‖) := by
            rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_nonneg (sq_nonneg ‖d‖),
              sq, mul_comm ‖d‖ ‖d‖]
            gcongr
        _ = (4 * ‖s_i‖ + 2) * ‖d‖ := by ring
    dsimp [u]
    simp only [abs_div, abs_of_nonneg (sq_nonneg w), abs_of_nonneg (norm_nonneg d)]
    calc |-2 * (2 * @inner ℝ _ _ s_i d + ‖d‖ ^ 2)| / w ^ 2
        ≤ ((4 * ‖s_i‖ + 2) * ‖d‖) / w ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg w)
      _ = (4 * ‖s_i‖ + 2) / w ^ 2 * ‖d‖ := by ring
  have hexp_o :
      (fun d : EuclideanSpace ℝ (Fin 2) ↦
          Real.exp (u d) - (1 + u d + (1 / 2 : ℝ) * u d ^ 2)) =o[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
    have h1 := (Real.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto hu_tendsto
    have hpoly :
        (fun d ↦ Real.exp (u d) - ∑ i ∈ Finset.range 3, u d ^ i / (Nat.factorial i : ℝ)) =
          fun d ↦ Real.exp (u d) - (1 + u d + (1 / 2 : ℝ) * u d ^ 2) := by
      ext d; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num; ring
    rw [Function.comp_def, hpoly] at h1
    exact h1.trans_isBigO (hu_bigO.pow 2)
  have hpoly_o :
      (fun d : EuclideanSpace ℝ (Fin 2) ↦
          (1 / 2 : ℝ) * u d ^ 2 - (1 / 2 : ℝ) * (4 * @inner ℝ _ _ s_i d / w ^ 2) ^ 2) =o[𝓝 0]
        fun d ↦ ‖d‖ ^ 2 := by
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun d ↦ (8 * @inner ℝ _ _ s_i d + 2 * ‖d‖ ^ 2) / w ^ 4
    have hg_tendsto : Tendsto g (𝓝 0) (𝓝 0) := by
      have hcont : Continuous g := by dsimp [g]; fun_prop
      have h0 : g 0 = 0 := by simp [g]
      exact h0 ▸ hcont.continuousAt (x := 0)
    have heq :
        (fun d : EuclideanSpace ℝ (Fin 2) ↦
            (1 / 2 : ℝ) * u d ^ 2 - (1 / 2 : ℝ) * (4 * @inner ℝ _ _ s_i d / w ^ 2) ^ 2) =
          fun d ↦ g d * ‖d‖ ^ 2 := by
      ext d; dsimp [u, g]; simp only [div_eq_mul_inv, mul_pow, inv_pow, ← pow_mul]; ring
    rw [heq]
    have hgo : g =o[𝓝 0] (fun _ ↦ (1 : ℝ)) := (Asymptotics.isLittleO_one_iff ℝ).mpr hg_tendsto
    simpa only [one_mul] using hgo.mul_isBigO (Asymptotics.isBigO_refl _ _)
  have hdecomp :
      (fun d : EuclideanSpace ℝ (Fin 2) ↦
          gaussianBeamPointingLoss A_0 w (superpositionVec s_i d) -
            approxBeamPointingLossVec A_0 w s_i d) =
        fun d ↦
          C * ((Real.exp (u d) - (1 + u d + (1 / 2 : ℝ) * u d ^ 2)) +
            ((1 / 2 : ℝ) * u d ^ 2 - (1 / 2 : ℝ) * (4 * @inner ℝ _ _ s_i d / w ^ 2) ^ 2)) := by
    ext d
    have hG : gaussianBeamPointingLoss A_0 w (superpositionVec s_i d) = C * Real.exp (u d) := by
      rw [gaussianBeamPointingLoss_def, superpositionVec_def,
        @norm_add_sq_real (EuclideanSpace ℝ (Fin 2))]
      dsimp [C, u]; rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [div_eq_mul_inv]; ring
    have hA : approxBeamPointingLossVec A_0 w s_i d =
        C * (1 + u d + (1 / 2 : ℝ) * (4 * @inner ℝ _ _ s_i d / w ^ 2) ^ 2) := by
      rw [approxBeamPointingLossVec_def]; dsimp [C, u]; congr 1
      simp only [div_eq_mul_inv, mul_pow, inv_pow]; ring
    rw [hG, hA]; ring
  rw [hdecomp]
  exact (hexp_o.add hpoly_o).const_mul_left C

/-- First Fréchet derivative at $\mathbf{d} = 0$ of
$\mathbf{d} \mapsto Z_i(\mathbf{s}_i + \mathbf{d})$ (`Eq. (33)`):
the linear term in `approxBeamPointingLossVec` equals the Fréchet derivative at `0`. -/
theorem hasFDerivAt_gaussianBeamPointingLoss_zero (A_0 w : ℝ)
    (s_i : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun d : EuclideanSpace ℝ (Fin 2) ↦
        gaussianBeamPointingLoss A_0 w (superpositionVec s_i d))
      ((A_0 * Real.exp (-2 * ‖s_i‖ ^ 2 / w ^ 2) * (-4 / w ^ 2)) •
        (innerSL ℝ s_i)) 0 := by
  let C : ℝ := A_0 * Real.exp (-2 * ‖s_i‖ ^ 2 / w ^ 2)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (C * (-4 / w ^ 2)) • innerSL ℝ s_i
  have h1 : ∀ d : EuclideanSpace ℝ (Fin 2),
      gaussianBeamPointingLoss A_0 w (superpositionVec s_i (0 + d)) -
        gaussianBeamPointingLoss A_0 w (superpositionVec s_i 0) - L d =
      (gaussianBeamPointingLoss A_0 w (superpositionVec s_i d) -
        approxBeamPointingLossVec A_0 w s_i d) +
      C * ((1 / 2 : ℝ) * (16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 -
        4 / w ^ 2 * ‖d‖ ^ 2)) := by
    intro d
    change gaussianBeamPointingLoss A_0 w (superpositionVec s_i (0 + d)) -
        gaussianBeamPointingLoss A_0 w (superpositionVec s_i 0) -
        (C * (-4 / w ^ 2)) * @inner ℝ _ _ s_i d =
      (gaussianBeamPointingLoss A_0 w (superpositionVec s_i d) -
        approxBeamPointingLossVec A_0 w s_i d) +
      C * ((1 / 2 : ℝ) * (16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 - 4 / w ^ 2 * ‖d‖ ^ 2))
    simp only [gaussianBeamPointingLoss_def, superpositionVec_def, zero_add, add_zero,
      approxBeamPointingLossVec_def, C]
    ring
  have hsq_o : (fun d : EuclideanSpace ℝ (Fin 2) ↦ ‖d‖ ^ 2) =o[𝓝 0] fun d ↦ d := by
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with d hd
    have hlt : ‖d‖ < c := mem_ball_zero_iff.mp hd
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖d‖), sq]
    exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg d)
  have h2 : (fun d : EuclideanSpace ℝ (Fin 2) ↦
      C * ((1 / 2 : ℝ) * (16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 -
        4 / w ^ 2 * ‖d‖ ^ 2))) =o[𝓝 0] fun d ↦ d := by
    let M_const : ℝ := |C| * ((1 / 2 : ℝ) * (16 / w ^ 4 * ‖s_i‖ ^ 2 + 4 / w ^ 2))
    have hbig : (fun d : EuclideanSpace ℝ (Fin 2) ↦
        C * ((1 / 2 : ℝ) * (16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 -
          4 / w ^ 2 * ‖d‖ ^ 2))) =O[𝓝 0] fun d ↦ ‖d‖ ^ 2 := by
      refine Asymptotics.isBigO_iff.mpr ⟨M_const, ?_⟩
      filter_upwards with d
      have hinner : (@inner ℝ _ _ s_i d) ^ 2 ≤ ‖s_i‖ ^ 2 * ‖d‖ ^ 2 := by
        have h := abs_real_inner_le_norm s_i d
        have hsq : |@inner ℝ _ _ s_i d| ^ 2 ≤ (‖s_i‖ * ‖d‖) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (@inner ℝ _ _ s_i d)]) h
        rwa [sq_abs, mul_pow] at hsq
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖d‖)]
      have habs_half :
          |(1 / 2 : ℝ) * (16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 - 4 / w ^ 2 * ‖d‖ ^ 2)| =
            (1 / 2 : ℝ) * |16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 - 4 / w ^ 2 * ‖d‖ ^ 2| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      have hterm1 : |16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2| =
          16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 := abs_of_nonneg (by positivity)
      have hterm2 : |4 / w ^ 2 * ‖d‖ ^ 2| = 4 / w ^ 2 * ‖d‖ ^ 2 := abs_of_nonneg (by positivity)
      calc |C| * |(1 / 2 : ℝ) * (16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 - 4 / w ^ 2 * ‖d‖ ^ 2)|
          = |C| * ((1 / 2 : ℝ) * |16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 -
              4 / w ^ 2 * ‖d‖ ^ 2|) := by rw [habs_half]
        _ ≤ |C| * ((1 / 2 : ℝ) * (|16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2| +
              |4 / w ^ 2 * ‖d‖ ^ 2|)) := by
            gcongr; exact abs_sub _ _
        _ = |C| * ((1 / 2 : ℝ) * (16 / w ^ 4 * (@inner ℝ _ _ s_i d) ^ 2 +
              4 / w ^ 2 * ‖d‖ ^ 2)) := by rw [hterm1, hterm2]
        _ ≤ |C| * ((1 / 2 : ℝ) * (16 / w ^ 4 * (‖s_i‖ ^ 2 * ‖d‖ ^ 2) +
              4 / w ^ 2 * ‖d‖ ^ 2)) := by
            gcongr
        _ = M_const * ‖d‖ ^ 2 := by dsimp [M_const]; ring
    exact hbig.trans_isLittleO hsq_o
  have ho1 : (fun d : EuclideanSpace ℝ (Fin 2) ↦
      gaussianBeamPointingLoss A_0 w (superpositionVec s_i d) -
        approxBeamPointingLossVec A_0 w s_i d) =o[𝓝 0] fun d ↦ d :=
    (gaussianBeamPointingLoss_sub_approx_isLittleO A_0 w s_i).trans hsq_o
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  exact (ho1.add h2).congr_left fun d ↦ (h1 d).symm

end Papers.arxiv_2303_09151

end
