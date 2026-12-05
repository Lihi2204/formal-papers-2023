module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Huo, Yasutaka Shimizu, "A tail estimate
   for empirical processes of multivariate Gaussian under general dependence", arXiv:2303.11635,
   https://arxiv.org/abs/2303.11635. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.HermiteLpNorm
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.LongRangeDependence.HermiteChaos
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis
import TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# Properties of Normalized Hermite Polynomials under Scaled and Bivariate Gaussians

This module formalizes in Lean with standard axioms the Hermite polynomial foundations from
Wen Huo and Yasutaka Shimizu, *A tail estimate for empirical processes of multivariate Gaussian
under general dependence* (`arXiv:2303.11635`).

Starting from the normalized probabilists' Hermite polynomials
`ProbabilityTheory.normHermite k t = H_k(t) / √(k!)`, we establish:
1. The Rodrigues derivative identity expressing `normHermite k t` via the `k`-th derivative of
   `s ↦ exp (-s² / 2)` and its inverted Gaussian-derivative form.
2. The exponential generating function `exp (λ t - λ² / 2) = ∑' k, (1 / √(k!)) h_k(t) λ^k` in
   both `HasSum` and `tsum` forms, together with its scale-substituted counterpart.
3. The centered Gaussian measure `scaledGaussianMeasure σ = gaussianReal 0 ⟨σ², _⟩`, its explicit
   Lebesgue density `(1 / (√(2π) σ)) exp (-t² / (2σ²))` for `σ > 0`, the Hilbert basis
   `scaledHermiteHilbertBasis hσ` of `L²(scaledGaussianMeasure σ)` with almost-everywhere
   representatives `t ↦ normHermite k (t / σ)`, orthonormality, integral orthogonality, coordinate
   formulas, and Parseval identity.
4. Mehler's bivariate Hermite expectation identity
   `𝔼[h_k(U / √σ₁₁) h_l(V / √σ₂₂)] = δ_{k,l} (σ₁₂ / √(σ₁₁ σ₂₂))^k` both for general jointly
   Gaussian pairs `(U, V)` via `HasGaussianLaw` and for explicit `2 × 2` positive semidefinite
   covariance matrices via `ProbabilityTheory.multivariateGaussian`, together with a concrete
   equicorrelated bivariate Gaussian witness.

## Main declarations

* `Papers.arxiv_2303_11635.normHermite_eq_rodrigues`: Rodrigues derivative formula for
  `ProbabilityTheory.normHermite`.
* `Papers.arxiv_2303_11635.hasSum_normHermite_generating`,
  `Papers.arxiv_2303_11635.exp_eq_tsum_normHermite`: exponential generating function of
  `ProbabilityTheory.normHermite`.
* `Papers.arxiv_2303_11635.scaledGaussianMeasure`,
  `Papers.arxiv_2303_11635.scaledGaussianMeasure_eq_withDensity`: centered Gaussian measure of
  standard deviation `σ` and its explicit Lebesgue density.
* `Papers.arxiv_2303_11635.scaledHermiteHilbertBasis`,
  `Papers.arxiv_2303_11635.coeFn_scaledHermiteHilbertBasis`,
  `Papers.arxiv_2303_11635.orthonormal_scaledHermiteHilbertBasis`,
  `Papers.arxiv_2303_11635.integral_normHermite_div_mul_scaledGaussianMeasure`: orthonormal
  Hilbert basis `{t ↦ normHermite k (t / σ)}` of `L²(scaledGaussianMeasure σ)` and its integral
  orthogonality and Parseval API.
* `Papers.arxiv_2303_11635.integral_normHermite_bivariate_of_hasGaussianLaw`,
  `Papers.arxiv_2303_11635.integral_normHermite_bivariate_multivariateGaussian`: bivariate
  Gaussian Hermite covariance formula.

## Source correspondence

* `main.tex`, Section 2, Definition 2.2 (lines 89–91) and Appendix
  (lines 267–273): `normHermite_eq_rodrigues`, `iteratedDeriv_gaussian_eq_normHermite`.
* `main.tex`, Section 3, Theorem 3.1 (`\label{pro1}`, lines
  103–105) and Appendix (lines 267–282): `hasSum_normHermite_generating`,
  `summable_normHermite_generating`, `exp_eq_tsum_normHermite`,
  `hasSum_normHermite_scaled_generating`.
* `main.tex`, Section 3, Theorem 3.2 (`\label{pro2}`, lines
  107–109) and Appendix (lines 285–305): `scaledGaussianMeasure`, `scaledGaussianMeasure_def`,
  `scaledGaussianMeasure_eq_withDensity`, `scaledHermiteHilbertBasis`,
  `coeFn_scaledHermiteHilbertBasis`, `orthonormal_scaledHermiteHilbertBasis`,
  `integral_normHermite_div_mul_scaledGaussianMeasure`, `scaledHermiteHilbertBasis_repr_apply`,
  `scaledHermiteHilbertBasis_repr_zero`, `tsum_sq_scaledHermiteHilbertBasis_repr`,
  `hasSum_scaledHermiteHilbertBasis_expansion`.
* `main.tex`, Section 3, Theorem 3.3 (`\label{pro3}`, lines
  111–124) and Appendix (lines 307–309): `integral_normHermite_bivariate_of_hasGaussianLaw`,
  `integral_normHermite_bivariate_multivariateGaussian`, `bivarCorrMatrix`,
  `posSemidef_bivarCorrMatrix`, `integral_normHermite_bivarCorrMatrix`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Polynomial Real
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2303_11635

/-! ### 1. Rodrigues Characterization of Normalized Hermite Polynomials -/

/-- Rodrigues derivative representation of the `k`-th normalized probabilists' Hermite polynomial:
`h_k(t) = ((-1)^k / √(k!)) exp(t² / 2) (d^k / dt^k) exp(-t² / 2)`. -/
theorem normHermite_eq_rodrigues (k : ℕ) (t : ℝ) :
    ProbabilityTheory.normHermite k t =
      (-1 : ℝ) ^ k / Real.sqrt (k.factorial : ℝ) *
        Real.exp (t ^ 2 / 2) * deriv^[k] (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2))) t := by
  rw [ProbabilityTheory.normHermite_def, Polynomial.hermite_eq_deriv_gaussian']
  ring

/-- Inverted Rodrigues formula expressing the `k`-th derivative of the standard Gaussian kernel
`s ↦ exp(-s² / 2)` in terms of `ProbabilityTheory.normHermite k`. -/
theorem iteratedDeriv_gaussian_eq_normHermite (k : ℕ) (t : ℝ) :
    deriv^[k] (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2))) t =
      (-1 : ℝ) ^ k * Real.sqrt (k.factorial : ℝ) *
        ProbabilityTheory.normHermite k t * Real.exp (-(t ^ 2 / 2)) := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have hsqrt : Real.sqrt (k.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfac).ne'
  rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian, ProbabilityTheory.normHermite_def]
  field_simp [hsqrt]

/-! ### 2. Exponential Generating Function -/

private lemma term_normHermite_generating_eq (lam t : ℝ) (k : ℕ) :
    1 / Real.sqrt (k.factorial : ℝ) * ProbabilityTheory.normHermite k t * lam ^ k =
      Polynomial.aeval t (Polynomial.hermite k) * lam ^ k / (k.factorial : ℝ) := by
  have hnn : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg k.factorial
  calc
    1 / Real.sqrt (k.factorial : ℝ) * ProbabilityTheory.normHermite k t * lam ^ k
      = Polynomial.aeval t (Polynomial.hermite k) * lam ^ k /
          (Real.sqrt (k.factorial : ℝ) * Real.sqrt (k.factorial : ℝ)) := by
        rw [ProbabilityTheory.normHermite_def]
        ring
    _ = Polynomial.aeval t (Polynomial.hermite k) * lam ^ k / (k.factorial : ℝ) := by
        rw [Real.mul_self_sqrt hnn]

/-- Summable exponential generating function for the normalized Hermite polynomials:
`∑_{k ≥ 0} (1 / √(k!)) h_k(t) λ^k` converges to `exp(λ t - λ² / 2)`. -/
theorem hasSum_normHermite_generating (lam t : ℝ) :
    HasSum
      (fun k : ℕ ↦ 1 / Real.sqrt (k.factorial : ℝ) * ProbabilityTheory.normHermite k t * lam ^ k)
      (Real.exp (lam * t - lam ^ 2 / 2)) := by
  have hreal : HasSum
      (fun k : ℕ ↦ Polynomial.aeval t (Polynomial.hermite k) * lam ^ k / (k.factorial : ℝ))
      (Real.exp (t * lam - lam ^ 2 / 2)) := by
    refine Complex.hasSum_ofReal.mp ?_
    convert Polynomial.hasSum_hermite_generating_function (t : ℂ) (lam : ℂ) using 1
    · ext k
      push_cast
      congr 2
      exact (Polynomial.aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℤ) t
        (Polynomial.hermite k)).symm
    · push_cast
      rfl
  rw [mul_comm lam t]
  exact hreal.congr_fun fun k ↦ term_normHermite_generating_eq lam t k

/-- Summability of the normalized Hermite exponential generating series for all `lam, t : ℝ`. -/
theorem summable_normHermite_generating (lam t : ℝ) :
    Summable
      (fun k : ℕ ↦ 1 / Real.sqrt (k.factorial : ℝ) * ProbabilityTheory.normHermite k t * lam ^ k) :=
  (hasSum_normHermite_generating lam t).summable

/-- Closed-form `tsum` identity for the exponential generating function of normalized Hermite
polynomials: `exp(λ t - λ² / 2) = ∑' k, (1 / √(k!)) h_k(t) λ^k`. -/
theorem exp_eq_tsum_normHermite (lam t : ℝ) :
    Real.exp (lam * t - lam ^ 2 / 2) =
      ∑' k : ℕ, 1 / Real.sqrt (k.factorial : ℝ) * ProbabilityTheory.normHermite k t * lam ^ k :=
  (hasSum_normHermite_generating lam t).tsum_eq.symm

/-- Scale-substituted generating series for `h_k(t / σ)` with parameter `σ * λ`:
`∑_{k ≥ 0} (1 / √(k!)) h_k(t / σ) (λ σ)^k` converges to `exp(λ t - λ² σ² / 2)` when `σ ≠ 0`. -/
theorem hasSum_normHermite_scaled_generating {σ : ℝ} (hσ : σ ≠ 0) (lam t : ℝ) :
    HasSum
      (fun k : ℕ ↦
        1 / Real.sqrt (k.factorial : ℝ) * ProbabilityTheory.normHermite k (t / σ) * (lam * σ) ^ k)
      (Real.exp (lam * t - lam ^ 2 * σ ^ 2 / 2)) := by
  have heq : (lam * σ) * (t / σ) - (lam * σ) ^ 2 / 2 = lam * t - lam ^ 2 * σ ^ 2 / 2 := by
    field_simp [hσ]
  rw [← heq]
  exact hasSum_normHermite_generating (lam * σ) (t / σ)

/-! ### 3. Scaled Gaussian Measure and Orthonormal Hermite Basis of `L²(γ)` -/

/-- The centered real Gaussian measure `N(0, σ²)` on `ℝ` with standard deviation parameter `σ`. -/
noncomputable def scaledGaussianMeasure (σ : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))

/-- Unfolding identity for `scaledGaussianMeasure`. -/
theorem scaledGaussianMeasure_def (σ : ℝ) :
    scaledGaussianMeasure σ = ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) :=
  by rfl

/-- `scaledGaussianMeasure σ` is a probability measure on `ℝ` for every `σ : ℝ`. -/
instance isProbabilityMeasure_scaledGaussianMeasure (σ : ℝ) :
    IsProbabilityMeasure (scaledGaussianMeasure σ) := by
  rw [scaledGaussianMeasure_def]
  infer_instance

private lemma nnreal_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := by
  intro h
  have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
  exact pow_ne_zero 2 hσ.ne' h0

/-- For `σ > 0`, `scaledGaussianMeasure σ` has Lebesgue density
`t ↦ (1 / (√(2π) σ)) exp(-t² / (2σ²))`. -/
theorem scaledGaussianMeasure_eq_withDensity {σ : ℝ} (hσ : 0 < σ) :
    scaledGaussianMeasure σ =
      volume.withDensity (fun t : ℝ ↦
        ENNReal.ofReal
          (1 / (Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(t ^ 2 / (2 * σ ^ 2))))) := by
  rw [scaledGaussianMeasure_def,
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (nnreal_sq_ne_zero hσ),
    ProbabilityTheory.gaussianPDF_def]
  congr 1
  funext t
  congr 1
  rw [ProbabilityTheory.gaussianPDFReal_def]
  dsimp only [NNReal.coe_mk]
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  rw [Real.sqrt_mul h2pi, Real.sqrt_sq hσ.le, one_div, sub_zero, neg_div]

/-- Mean of the identity under `scaledGaussianMeasure σ` is `0`. -/
@[simp, grind =]
theorem integral_id_scaledGaussianMeasure (σ : ℝ) :
    ∫ t : ℝ, t ∂scaledGaussianMeasure σ = 0 := by
  rw [scaledGaussianMeasure_def, ProbabilityTheory.integral_id_gaussianReal]

/-- Variance of the identity under `scaledGaussianMeasure σ` is `σ²`. -/
@[simp, grind =]
theorem variance_id_scaledGaussianMeasure (σ : ℝ) :
    ProbabilityTheory.variance (fun t : ℝ ↦ t) (scaledGaussianMeasure σ) = σ ^ 2 := by
  rw [scaledGaussianMeasure_def, ProbabilityTheory.variance_fun_id_gaussianReal]
  rfl

/-- Dividing by `σ > 0` pushes `scaledGaussianMeasure σ` forward to the standard Gaussian
`gaussianReal 0 1`. -/
theorem measurePreserving_div_scaledGaussianMeasure {σ : ℝ} (hσ : 0 < σ) :
    MeasurePreserving (fun t : ℝ ↦ t / σ) (scaledGaussianMeasure σ)
      (ProbabilityTheory.gaussianReal 0 1) where
  measurable := by fun_prop
  map_eq := by
    rw [scaledGaussianMeasure_def, ProbabilityTheory.gaussianReal_map_div_const, zero_div,
      div_self (nnreal_sq_ne_zero hσ)]

private lemma measurePreserving_mul_scaledGaussianMeasure (σ : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ σ * s) (ProbabilityTheory.gaussianReal 0 1)
      (scaledGaussianMeasure σ) where
  measurable := by fun_prop
  map_eq := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one,
      ← scaledGaussianMeasure_def]

private noncomputable def scaledGaussianLpEquiv {σ : ℝ} (hσ : 0 < σ) :
    Lp ℝ 2 (ProbabilityTheory.gaussianReal 0 1) ≃ₗᵢ[ℝ] Lp ℝ 2 (scaledGaussianMeasure σ) :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℝ
    (measurePreserving_div_scaledGaussianMeasure hσ)
    (measurePreserving_mul_scaledGaussianMeasure σ)
    (Filter.Eventually.of_forall fun s ↦ mul_div_cancel_left₀ s hσ.ne')

/-- Every dilated normalized Hermite polynomial `t ↦ normHermite k (t / σ)` belongs to
`Lᵖ(scaledGaussianMeasure σ)` for `σ > 0` and finite `p ≠ ∞`. -/
theorem memLp_normHermite_div_scaledGaussianMeasure {σ : ℝ} (hσ : 0 < σ) (k : ℕ)
    {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun t : ℝ ↦ ProbabilityTheory.normHermite k (t / σ)) p (scaledGaussianMeasure σ) :=
  (ProbabilityTheory.memLp_normHermite_gaussianReal k hp).comp_measurePreserving
    (measurePreserving_div_scaledGaussianMeasure hσ)

/-- The Hilbert basis `{t ↦ normHermite k (t / σ) : k ∈ ℕ}` of `L²(scaledGaussianMeasure σ)` for
`σ > 0`, obtained by transporting `TauCeti.gaussianHermiteHilbertBasis ℝ` along the isometric
pullback `t ↦ t / σ`. -/
noncomputable def scaledHermiteHilbertBasis {σ : ℝ} (hσ : 0 < σ) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (scaledGaussianMeasure σ)) :=
  (TauCeti.gaussianHermiteHilbertBasis ℝ).mapₗᵢ (scaledGaussianLpEquiv hσ)

/-- Anti-vacuity representative pin: the `k`-th basis vector of `scaledHermiteHilbertBasis hσ`
agrees `scaledGaussianMeasure σ`-almost everywhere with `t ↦ normHermite k (t / σ)`. -/
theorem coeFn_scaledHermiteHilbertBasis {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ⇑(scaledHermiteHilbertBasis hσ k) =ᵐ[scaledGaussianMeasure σ]
      fun t : ℝ ↦ ProbabilityTheory.normHermite k (t / σ) := by
  rw [scaledHermiteHilbertBasis, HilbertBasis.mapₗᵢ_apply]
  have hcomp := MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ
    (measurePreserving_div_scaledGaussianMeasure hσ)
    (measurePreserving_mul_scaledGaussianMeasure σ)
    (Filter.Eventually.of_forall fun s ↦ mul_div_cancel_left₀ s hσ.ne')
    (TauCeti.gaussianHermiteHilbertBasis ℝ k)
  have hbase : ⇑(TauCeti.gaussianHermiteHilbertBasis ℝ k) =ᵐ[ProbabilityTheory.gaussianReal 0 1]
      ProbabilityTheory.normHermite k := by
    filter_upwards [TauCeti.coeFn_gaussianHermiteHilbertBasis ℝ k] with x hx
    simpa [ProbabilityTheory.normHermite_def] using hx
  exact hcomp.trans
    ((measurePreserving_div_scaledGaussianMeasure hσ).quasiMeasurePreserving.ae_eq_comp hbase)

/-- The dilated normalized Hermite basis `scaledHermiteHilbertBasis hσ` is orthonormal in
`L²(scaledGaussianMeasure σ)`. -/
theorem orthonormal_scaledHermiteHilbertBasis {σ : ℝ} (hσ : 0 < σ) :
    Orthonormal ℝ (scaledHermiteHilbertBasis hσ) :=
  (scaledHermiteHilbertBasis hσ).orthonormal

/-- Integral orthonormality of the dilated normalized Hermite polynomials under
`scaledGaussianMeasure σ` for `σ > 0`. -/
theorem integral_normHermite_div_mul_scaledGaussianMeasure {σ : ℝ} (hσ : 0 < σ) (k l : ℕ) :
    ∫ t, ProbabilityTheory.normHermite k (t / σ) *
        ProbabilityTheory.normHermite l (t / σ) ∂scaledGaussianMeasure σ =
      if k = l then 1 else 0 := by
  have hmp := measurePreserving_div_scaledGaussianMeasure hσ
  have hcont : Continuous (fun x : ℝ ↦
      ProbabilityTheory.normHermite k x * ProbabilityTheory.normHermite l x) :=
    (ProbabilityTheory.continuous_normHermite k).mul (ProbabilityTheory.continuous_normHermite l)
  calc
    ∫ t, ProbabilityTheory.normHermite k (t / σ) *
        ProbabilityTheory.normHermite l (t / σ) ∂scaledGaussianMeasure σ
      = ∫ x, ProbabilityTheory.normHermite k x *
          ProbabilityTheory.normHermite l x ∂((scaledGaussianMeasure σ).map (fun t : ℝ ↦ t / σ)) :=
        (integral_map hmp.aemeasurable hcont.aestronglyMeasurable).symm
    _ = ∫ x, ProbabilityTheory.normHermite k x *
          ProbabilityTheory.normHermite l x ∂ProbabilityTheory.gaussianReal 0 1 := by
        rw [hmp.map_eq]
    _ = if k = l then 1 else 0 :=
        ProbabilityTheory.integral_normHermite_mul_normHermite_gaussianReal k l

/-- Coordinate formula for `scaledHermiteHilbertBasis hσ`: the `k`-th Hermite coefficient of
`f ∈ L²(scaledGaussianMeasure σ)` is `∫ t, normHermite k (t / σ) * f t ∂scaledGaussianMeasure σ`. -/
@[simp]
theorem scaledHermiteHilbertBasis_repr_apply {σ : ℝ} (hσ : 0 < σ)
    (f : Lp ℝ 2 (scaledGaussianMeasure σ)) (k : ℕ) :
    (scaledHermiteHilbertBasis hσ).repr f k =
      ∫ t, ProbabilityTheory.normHermite k (t / σ) * f t ∂scaledGaussianMeasure σ := by
  rw [(scaledHermiteHilbertBasis hσ).repr_apply_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scaledHermiteHilbertBasis hσ k] with t ht
  rw [ht, real_inner_comm]
  rfl

/-- The `0`-th coordinate of `f ∈ L²(scaledGaussianMeasure σ)` in `scaledHermiteHilbertBasis hσ`
equals the expectation `∫ t, f t ∂scaledGaussianMeasure σ`. -/
theorem scaledHermiteHilbertBasis_repr_zero {σ : ℝ} (hσ : 0 < σ)
    (f : Lp ℝ 2 (scaledGaussianMeasure σ)) :
    (scaledHermiteHilbertBasis hσ).repr f 0 = ∫ t, f t ∂scaledGaussianMeasure σ := by
  simp [scaledHermiteHilbertBasis_repr_apply]

/-- Parseval's identity for `scaledHermiteHilbertBasis hσ` on `L²(scaledGaussianMeasure σ)`. -/
theorem tsum_sq_scaledHermiteHilbertBasis_repr {σ : ℝ} (hσ : 0 < σ)
    (f : Lp ℝ 2 (scaledGaussianMeasure σ)) :
    (∑' k : ℕ, (∫ t, ProbabilityTheory.normHermite k (t / σ) * f t ∂scaledGaussianMeasure σ) ^ 2) =
      ‖f‖ ^ 2 := by
  simpa only [← HilbertBasis.repr_apply_apply, scaledHermiteHilbertBasis_repr_apply,
    Real.norm_eq_abs, sq_abs] using (scaledHermiteHilbertBasis hσ).tsum_norm_sq_inner f

/-- Every `f ∈ L²(scaledGaussianMeasure σ)` expands unconditionally in `scaledHermiteHilbertBasis`.
-/
theorem hasSum_scaledHermiteHilbertBasis_expansion {σ : ℝ} (hσ : 0 < σ)
    (f : Lp ℝ 2 (scaledGaussianMeasure σ)) :
    HasSum
      (fun k : ℕ ↦
        (∫ t, ProbabilityTheory.normHermite k (t / σ) * f t ∂scaledGaussianMeasure σ) •
          scaledHermiteHilbertBasis hσ k)
      f := by
  simpa only [scaledHermiteHilbertBasis_repr_apply] using
    (scaledHermiteHilbertBasis hσ).hasSum_repr f

/-! ### 4. Bivariate Gaussian Hermite Expectation (Mehler Orthogonality) -/

/-- Bivariate Gaussian Hermite covariance identity: for any centered jointly Gaussian real pair
`(U, V)` with positive variances `σ₁₁, σ₂₂` and covariance `σ₁₂`,
`∫ ω, h_k(U ω / √σ₁₁) * h_l(V ω / √σ₂₂) ∂P = if k = l then (σ₁₂ / √(σ₁₁ * σ₂₂)) ^ k else 0`. -/
theorem integral_normHermite_bivariate_of_hasGaussianLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U V : Ω → ℝ} {σ₁₁ σ₁₂ σ₂₂ : ℝ}
    (hUV : ProbabilityTheory.HasGaussianLaw (fun ω ↦ (U ω, V ω)) P)
    (hU0 : ∫ ω, U ω ∂P = 0) (hV0 : ∫ ω, V ω ∂P = 0)
    (hσ₁₁ : 0 < σ₁₁) (hσ₂₂ : 0 < σ₂₂)
    (hVarU : ProbabilityTheory.variance U P = σ₁₁)
    (hVarV : ProbabilityTheory.variance V P = σ₂₂)
    (hCov : ProbabilityTheory.covariance U V P = σ₁₂) (k l : ℕ) :
    ∫ ω, ProbabilityTheory.normHermite k (U ω / Real.sqrt σ₁₁) *
        ProbabilityTheory.normHermite l (V ω / Real.sqrt σ₂₂) ∂P =
      if k = l then (σ₁₂ / Real.sqrt (σ₁₁ * σ₂₂)) ^ k else 0 := by
  have : IsProbabilityMeasure P := hUV.isProbabilityMeasure
  have hU_mem : MemLp U 2 P := hUV.fst.memLp_two
  have hV_mem : MemLp V 2 P := hUV.snd.memLp_two
  let W : Fin 2 → Ω → ℝ := fun i ω ↦
    if i = 0 then U ω / Real.sqrt σ₁₁ else V ω / Real.sqrt σ₂₂
  let L : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i ↦
    if i = 0 then (Real.sqrt σ₁₁)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ
    else (Real.sqrt σ₂₂)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hW_gauss : ProbabilityTheory.HasGaussianLaw (fun ω i ↦ W i ω) P := by
    have hmap := hUV.map_fun L
    have heq : (fun ω ↦ L (U ω, V ω)) = fun ω i ↦ W i ω := by
      ext ω i
      exact Fin.cases (by simp [L, W, div_eq_inv_mul])
        (fun j ↦ by simp [L, W, Fin.succ_ne_zero, div_eq_inv_mul]) i
    rwa [heq] at hmap
  have hW0 : ∀ ω, W 0 ω = U ω / Real.sqrt σ₁₁ := fun ω ↦ by
    dsimp only [W]
    exact ite_eq_left rfl
  have hW1 : ∀ (j : Fin 1) (ω : Ω), W j.succ ω = V ω / Real.sqrt σ₂₂ := fun j ω ↦ by
    dsimp only [W]
    exact ite_eq_right (Fin.succ_ne_zero j)
  have hmean : ∀ i : Fin 2, ∫ ω, W i ω ∂P = 0 :=
    Fin.cases
      (by simp_rw [hW0]; rw [integral_div, hU0, zero_div])
      (fun j ↦ by simp_rw [hW1 j]; rw [integral_div, hV0, zero_div])
  have hU_sq : ∫ ω, U ω ^ 2 ∂P = σ₁₁ := by
    rw [← ProbabilityTheory.variance_of_integral_eq_zero hU_mem.aemeasurable hU0, hVarU]
  have hV_sq : ∫ ω, V ω ^ 2 ∂P = σ₂₂ := by
    rw [← ProbabilityTheory.variance_of_integral_eq_zero hV_mem.aemeasurable hV0, hVarV]
  have hvar : ∀ i : Fin 2, ∫ ω, (W i ω) ^ 2 ∂P = 1 :=
    Fin.cases
      (by
        simp_rw [hW0, div_pow, Real.sq_sqrt hσ₁₁.le]
        rw [integral_div, hU_sq, div_self hσ₁₁.ne'])
      (fun j ↦ by
        simp_rw [hW1 j, div_pow, Real.sq_sqrt hσ₂₂.le]
        rw [integral_div, hV_sq, div_self hσ₂₂.ne'])
  have hUV_int : ∫ ω, U ω * V ω ∂P = σ₁₂ := by
    have hcov_sub := ProbabilityTheory.covariance_eq_sub hU_mem hV_mem
    change ProbabilityTheory.covariance U V P =
      (∫ ω, U ω * V ω ∂P) - (∫ ω, U ω ∂P) * (∫ ω, V ω ∂P) at hcov_sub
    rw [hCov, hU0, hV0, mul_zero, sub_zero] at hcov_sub
    exact hcov_sub.symm
  have hcorr : ∫ ω, W 0 ω * W 1 ω ∂P = σ₁₂ / Real.sqrt (σ₁₁ * σ₂₂) := by
    have hfun : (fun ω ↦ W 0 ω * W 1 ω) =
        fun ω ↦ (U ω * V ω) / Real.sqrt (σ₁₁ * σ₂₂) := by
      ext ω
      dsimp only [W]
      rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), div_mul_div_comm,
        Real.sqrt_mul hσ₁₁.le]
    rw [hfun, integral_div, hUV_int]
  have hrew : (fun ω ↦ ProbabilityTheory.normHermite k (U ω / Real.sqrt σ₁₁) *
        ProbabilityTheory.normHermite l (V ω / Real.sqrt σ₂₂)) =
      fun ω ↦ (Real.sqrt (k.factorial : ℝ) * Real.sqrt (l.factorial : ℝ))⁻¹ *
        (Polynomial.aeval (W 0 ω) (Polynomial.hermite k) *
          Polynomial.aeval (W 1 ω) (Polynomial.hermite l)) := by
    ext ω
    dsimp only [W]
    rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
      ProbabilityTheory.normHermite_def, ProbabilityTheory.normHermite_def]
    ring
  rw [hrew, integral_const_mul, ProbabilityTheory.integral_hermite_mul_two hW_gauss hmean hvar k l,
    hcorr]
  split_ifs with hkl
  · subst hkl
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    rw [Real.mul_self_sqrt hfac.le, ← mul_assoc, inv_mul_cancel₀ hfac.ne', one_mul]
  · simp

/-- Explicit `2 × 2` covariance-matrix version of bivariate Hermite orthogonality: for a random
vector `Z : Ω → EuclideanSpace ℝ (Fin 2)` with law `multivariateGaussian 0 S` where `S` is
positive semidefinite with `S 0 0 > 0` and `S 1 1 > 0`,
`∫ ω, h_k(Z ω 0 / √(S 0 0)) * h_l(Z ω 1 / √(S 1 1)) ∂P = δ_{k,l} (S 0 1 / √(S 0 0 * S 1 1))^k`. -/
theorem integral_normHermite_bivariate_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin 2)} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (h00 : 0 < S 0 0) (h11 : 0 < S 1 1)
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.multivariateGaussian 0 S) P)
    (k l : ℕ) :
    ∫ ω, ProbabilityTheory.normHermite k (Z ω 0 / Real.sqrt (S 0 0)) *
        ProbabilityTheory.normHermite l (Z ω 1 / Real.sqrt (S 1 1)) ∂P =
      if k = l then (S 0 1 / Real.sqrt (S 0 0 * S 1 1)) ^ k else 0 := by
  have hZ_gauss : ProbabilityTheory.HasGaussianLaw Z P := hZ.hasGaussianLaw
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    ContinuousLinearMap.prod (EuclideanSpace.proj 0) (EuclideanSpace.proj 1)
  have hUV : ProbabilityTheory.HasGaussianLaw (fun ω ↦ (Z ω 0, Z ω 1)) P :=
    hZ_gauss.map_fun L
  have hproj_cont : ∀ i : Fin 2, Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  have hmean_coord : ∀ i : Fin 2, ∫ ω, Z ω i ∂P = 0 := fun i ↦ by
    have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS (i := i)
    have hmap_int : ∫ x : EuclideanSpace ℝ (Fin 2), x i ∂(P.map Z) = ∫ ω, Z ω i ∂P :=
      integral_map hZ.aemeasurable (hproj_cont i).aestronglyMeasurable
    rw [← hmap_int, hZ.map_eq]
    have hmp_int : ∫ y : ℝ, y ∂((ProbabilityTheory.multivariateGaussian 0 S).map (fun x ↦ x i)) =
        ∫ x : EuclideanSpace ℝ (Fin 2), x i ∂ProbabilityTheory.multivariateGaussian 0 S :=
      integral_map hmp.aemeasurable continuous_id.aestronglyMeasurable
    rw [← hmp_int, hmp.map_eq]
    simp
  have hvar_coord : ∀ i : Fin 2, ProbabilityTheory.variance (fun ω ↦ Z ω i) P = S i i := fun i ↦ by
    have hmap_var : ProbabilityTheory.variance (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) (P.map Z) =
        ProbabilityTheory.variance (fun ω ↦ Z ω i) P :=
      ProbabilityTheory.variance_map (X := fun x : EuclideanSpace ℝ (Fin 2) ↦ x i)
        (hproj_cont i).measurable.aemeasurable hZ.aemeasurable
    rw [← hmap_var, hZ.map_eq]
    exact ProbabilityTheory.variance_eval_multivariateGaussian hS i
  have hcov : ProbabilityTheory.covariance (fun ω ↦ Z ω 0) (fun ω ↦ Z ω 1) P = S 0 1 := by
    have hmap_cov : ProbabilityTheory.covariance (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (P.map Z) =
        ProbabilityTheory.covariance (fun ω ↦ Z ω 0) (fun ω ↦ Z ω 1) P :=
      ProbabilityTheory.covariance_map_fun
        (X := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
        (Y := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
        (hproj_cont 0).aestronglyMeasurable (hproj_cont 1).aestronglyMeasurable hZ.aemeasurable
    rw [← hmap_cov, hZ.map_eq]
    exact ProbabilityTheory.covariance_eval_multivariateGaussian hS 0 1
  exact integral_normHermite_bivariate_of_hasGaussianLaw hUV (hmean_coord 0) (hmean_coord 1)
    h00 h11 (hvar_coord 0) (hvar_coord 1) hcov k l

/-! ### 5. Non-Vacuity Witness: Correlated `2 × 2` Bivariate Gaussian -/

/-- The `2 × 2` equicorrelated covariance matrix with unit diagonal entries and off-diagonal
correlation `ρ`. -/
def bivarCorrMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

/-- Unfolding identity for `bivarCorrMatrix`. -/
theorem bivarCorrMatrix_def (ρ : ℝ) :
    bivarCorrMatrix ρ = Matrix.of fun i j ↦ if i = j then 1 else ρ :=
  by rfl

/-- Entrywise evaluation of `bivarCorrMatrix`. -/
@[simp, grind =]
theorem bivarCorrMatrix_apply (ρ : ℝ) (i j : Fin 2) :
    bivarCorrMatrix ρ i j = if i = j then 1 else ρ :=
  by rfl

/-- `bivarCorrMatrix ρ` is positive semidefinite whenever `|ρ| ≤ 1`. -/
theorem posSemidef_bivarCorrMatrix {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (bivarCorrMatrix ρ).PosSemidef := by
  have hsq : ρ ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, bivarCorrMatrix_apply, eq_comm]
  · have hinner : ∀ (i : Fin 2) (xi : ℝ),
        (x.sum fun j xj ↦ star xi * bivarCorrMatrix ρ i j * xj) =
          ∑ j : Fin 2, star xi * bivarCorrMatrix ρ i j * x j :=
      fun i xi ↦ Finsupp.sum_fintype x _ (fun _ ↦ mul_zero _)
    simp_rw [hinner]
    rw [Finsupp.sum_fintype x _
      (fun _ ↦ by simp only [star_zero, zero_mul, Finset.sum_const_zero])]
    simp only [Fin.sum_univ_two, bivarCorrMatrix_apply, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, star_trivial]
    nlinarith [sq_nonneg (x 0 + ρ * x 1), sq_nonneg (x 1)]

/-- Concrete Mehler orthogonality witness on the canonical bivariate Gaussian measure
`multivariateGaussian 0 (bivarCorrMatrix ρ)` for any correlation `|ρ| ≤ 1`. -/
theorem integral_normHermite_bivarCorrMatrix {ρ : ℝ} (hρ : |ρ| ≤ 1) (k l : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        ProbabilityTheory.normHermite k (x 0) * ProbabilityTheory.normHermite l (x 1)
          ∂ProbabilityTheory.multivariateGaussian 0 (bivarCorrMatrix ρ) =
      if k = l then ρ ^ k else 0 := by
  have hlaw : ProbabilityTheory.HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ProbabilityTheory.multivariateGaussian 0 (bivarCorrMatrix ρ))
      (ProbabilityTheory.multivariateGaussian 0 (bivarCorrMatrix ρ)) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have h := integral_normHermite_bivariate_multivariateGaussian
    (posSemidef_bivarCorrMatrix hρ) (by simp) (by simp) hlaw k l
  simpa [show (0 : Fin 2) ≠ 1 by decide] using h

end Papers.arxiv_2303_11635
