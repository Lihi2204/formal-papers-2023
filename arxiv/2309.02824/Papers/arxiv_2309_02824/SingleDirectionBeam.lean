module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bedin, Andrea Zanella, "Geometry and
   Wideband Performance of a Maximal Ratio Combining Beam", arXiv:2309.02824 (v1),
   https://arxiv.org/abs/2309.02824. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Extropy.OrderStatistics
public import PaperLib.Probability.Distributions.MonotonePushforward
public import PaperLib.Probability.Distributions.RayleighFading.Beamforming
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2309_02824.SystemModel

import PaperLib.InformationTheory.Entropy.CumulativeEntropy.OrderStatMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Single-Direction Beamforming Performance and Exponential Maximum Order Statistics

Formalization of Section 4.2 (`Single-direction beam performance`, Eqs. (37)-(47)) of Andrea
Bedin and Andrea Zanella, "Geometry and Wideband Performance of a Maximal Ratio Combining Beam"
(`arXiv:2309.02824v1`).

## Main declarations

* `Papers.arxiv_2309_02824.singleDirWeight` — single-direction beamforming weights
  $\beta_n^{(\mathrm{Sing})} = \frac{1}{N} e^{-j \phi_{n, \vec{k}_1}}$.
* `Papers.arxiv_2309_02824.singleDirChannelResponse`,
  `Papers.arxiv_2309_02824.singleDirChannelResponse_eq` — combined channel response and exact
  component-alignment decomposition.
* `Papers.arxiv_2309_02824.singleDirNoiseVariance`,
  `Papers.arxiv_2309_02824.singleDirNoiseVariance_eq`,
  `Papers.arxiv_2309_02824.integral_singleDir_noise_sq` — deterministic and complex Gaussian
  combined noise variance $\sigma_{n_0}^2 / N$.
* `Papers.arxiv_2309_02824.cdf_max_expMeasure_one`,
  `Papers.arxiv_2309_02824.hasLaw_finset_sup_norm_sq_stdComplexGaussian`,
  `Papers.arxiv_2309_02824.hasDerivAt_cdf_max_expMeasure_one`,
  `Papers.arxiv_2309_02824.max_expMeasure_one_eq_withDensity`,
  `Papers.arxiv_2309_02824.integral_max_expMeasure_one_eq_harmonic`,
  `Papers.arxiv_2309_02824.integral_Ioi_maxExpPDF_eq_harmonic` — CDF, PDF, and harmonic-number
  expectation $H_M$ of the maximum of $M$ i.i.d. unit-rate exponential powers
  $\max_m |\alpha_m|^2$.
* `Papers.arxiv_2309_02824.integral_max_add_rest_expMeasure` — exact conditional channel power
  expectation $H_M + q (M - H_M)$ without neglecting the distribution of the non-maximal paths.
* `Papers.arxiv_2309_02824.singleDirASANRApprox`,
  `Papers.arxiv_2309_02824.singleDirASANRApprox_div`,
  `Papers.arxiv_2309_02824.tendsto_singleDirASANRApprox_div_mrc`,
  `Papers.arxiv_2309_02824.tendsto_singleDirASANR_exact_div_mrc` — average-signal-to-average-noise
  ratio approximation and asymptotic ratio limit $1$ relative to wideband MRC.

## Source correspondence

* `MRC_arxiv.tex:407-415` (Section 4.2, Eqs. (37)-(38)): `singleDirWeight`,
  `singleDirWeight_def`, `norm_singleDirWeight`,
  `singleDirArrayFactor_eq_componentArrayFactor`, `singleDirChannelResponse`,
  `singleDirChannelResponse_def`, `singleDirChannelResponse_eq_sum`,
  `singleDirChannelResponse_eq`.
* `MRC_arxiv.tex:416-428` (Eqs. (39)-(41)): `cdf_max_expMeasure_one`,
  `hasLaw_finset_sup_norm_sq_stdComplexGaussian`, `hasDerivAt_cdf_max_expMeasure_one`,
  `max_expMeasure_one_eq_withDensity`, `integral_max_expMeasure_one_eq_harmonic`,
  `integral_Ioi_maxExpPDF_eq_harmonic`, `tendsto_harmonic_sub_log_gamma`.
* `MRC_arxiv.tex:429-436` (Eqs. (42)-(43)): `integral_max_add_rest_expMeasure`,
  `singleDirNoiseVariance`, `singleDirNoiseVariance_def`, `singleDirNoiseVariance_eq`,
  `integral_singleDir_noise_sq`.
* `MRC_arxiv.tex:437-451` (Eqs. (44)-(47)): `singleDirASANRApprox`,
  `singleDirASANRApprox_def`, `singleDirASANRApprox_div`,
  `tendsto_singleDirASANRApprox_div_mrc`, `tendsto_singleDirASANR_exact_div_mrc`.

## Formalization Notes

None. (In `MRC_arxiv.tex:429-432`, the text explicitly notes that neglecting the change in
distribution of the non-maximal amplitudes yields the approximation `log M + γ + (M - 1) * a^2`;
we prove both the exact identity `H_M + q * (M - H_M)` and the paper's asymptotic limit `1` for
both formulas.)
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.InformationTheory
  PaperLib.ProbabilityTheory ProbabilityTheory Real
open scoped ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2309_02824

section BeamWeightsAndChannel

variable {d N M : ℕ}

/-- Single-direction beamforming weight `β_n^(Sing) = N⁻¹ * exp (-j φ_{n, k₁})` steered toward
direction `k₁`. -/
def singleDirWeight (k₁ : EuclideanSpace ℝ (Fin d)) (A : Fin N → EuclideanSpace ℝ (Fin d))
    (wl : ℝ) (n : Fin N) : ℂ :=
  ((N : ℂ)⁻¹) * Complex.exp (-Complex.I * (antennaPhase A n wl k₁ : ℂ))

/-- Definitional expansion of `singleDirWeight`. -/
theorem singleDirWeight_def (k₁ : EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (n : Fin N) :
    singleDirWeight k₁ A wl n =
      ((N : ℂ)⁻¹) * Complex.exp (-Complex.I * (antennaPhase A n wl k₁ : ℂ)) := (rfl)

/-- Each single-direction beamforming weight has modulus `N⁻¹`. -/
theorem norm_singleDirWeight (k₁ : EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (n : Fin N) :
    ‖singleDirWeight k₁ A wl n‖ = (N : ℝ)⁻¹ := by
  rw [singleDirWeight_def, norm_mul, norm_inv, Complex.norm_natCast,
    show (-Complex.I * (antennaPhase A n wl k₁ : ℂ)) =
      ((-antennaPhase A n wl k₁ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The array factor of the single-direction beam pointed at `k₁` equals the component array
factor `F₁(r)`. -/
theorem singleDirArrayFactor_eq_componentArrayFactor
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (k₁ r : EuclideanSpace ℝ (Fin d)) :
    arrayFactor (singleDirWeight k₁ A wl) A wl r = componentArrayFactor A wl k₁ r := by
  rw [arrayFactor_def, componentArrayFactor_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [singleDirWeight_def]; ring

/-- Combined frequency-domain channel response `H^(Sing)(f)` for a single-direction beam steered
toward multipath component `h`. -/
def singleDirChannelResponse (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (τ : Fin M → ℝ) (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl f : ℝ) (h : Fin M) : ℂ :=
  ∑ n : Fin N, singleDirWeight (k h) A wl n * channelResponse α k τ A wl f n

/-- Definitional expansion of `singleDirChannelResponse`. -/
theorem singleDirChannelResponse_def (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (τ : Fin M → ℝ) (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl f : ℝ) (h : Fin M) :
    singleDirChannelResponse α k τ A wl f h =
      ∑ n : Fin N, singleDirWeight (k h) A wl n * channelResponse α k τ A wl f n := (rfl)

/-- Expansion of `singleDirChannelResponse` as a sum over multipath components weighted by
component array factors `componentArrayFactor A wl (k h) (k m)`. -/
theorem singleDirChannelResponse_eq_sum (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (τ : Fin M → ℝ) (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl f : ℝ) (h : Fin M) :
    singleDirChannelResponse α k τ A wl f h =
      ∑ m : Fin M,
        α m * Complex.exp (-Complex.I * (2 * Real.pi * f * τ m : ℂ)) *
          componentArrayFactor A wl (k h) (k m) := by
  rw [singleDirChannelResponse_def]
  simp_rw [singleDirWeight_def, channelResponse_def, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))
    (t := (Finset.univ : Finset (Fin M)))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [componentArrayFactor_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Exact alignment decomposition of `singleDirChannelResponse` isolating the coherent target
component `h` from the remaining sidelobe-weighted components `m ≠ h`. -/
theorem singleDirChannelResponse_eq (hN : 0 < N) (α : Fin M → ℂ)
    (k : Fin M → EuclideanSpace ℝ (Fin d)) (τ : Fin M → ℝ)
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl f : ℝ) (h : Fin M) :
    singleDirChannelResponse α k τ A wl f h =
      α h * Complex.exp (-Complex.I * (2 * Real.pi * f * τ h : ℂ)) +
        ∑ m ∈ Finset.univ.erase h,
          α m * Complex.exp (-Complex.I * (2 * Real.pi * f * τ m : ℂ)) *
            componentArrayFactor A wl (k h) (k m) := by
  rw [singleDirChannelResponse_eq_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h),
    componentArrayFactor_self hN, mul_one]

end BeamWeightsAndChannel

section NoisePower

variable {d N : ℕ}

/-- Combined noise variance `σ₀^2 * ∑ n, ‖β n‖^2` induced by beamforming weights `β` and
per-antenna noise standard deviation `σ₀`. -/
def singleDirNoiseVariance (β : Fin N → ℂ) (σ₀ : ℝ) : ℝ :=
  σ₀ ^ 2 * ∑ n : Fin N, ‖β n‖ ^ 2

/-- Definitional expansion of `singleDirNoiseVariance`. -/
theorem singleDirNoiseVariance_def (β : Fin N → ℂ) (σ₀ : ℝ) :
    singleDirNoiseVariance β σ₀ = σ₀ ^ 2 * ∑ n : Fin N, ‖β n‖ ^ 2 := (rfl)

/-- For `0 < N`, the combined noise variance under single-direction beamforming equals
`σ₀^2 / N`. -/
theorem singleDirNoiseVariance_eq (hN : 0 < N) (k₁ : EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl σ₀ : ℝ) :
    singleDirNoiseVariance (singleDirWeight k₁ A wl) σ₀ = σ₀ ^ 2 / N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [singleDirNoiseVariance_def]
  simp_rw [norm_singleDirWeight, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp

private lemma posSemidef_ofReal_smul_one_one {v : ℝ} (hv : 0 ≤ v) :
    ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
  rw [show ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ (v : ℂ)) by ext i j; fin_cases i; fin_cases j; simp]
  exact Matrix.PosSemidef.diagonal fun _ ↦ Complex.zero_le_real.mpr hv

private lemma memLp_id_complexScalarRayleighLaw (v : ℝ) :
    MemLp (id : ℂ → ℂ) 2 (complexScalarRayleighLaw v) := by
  rw [complexScalarRayleighLaw_def, memLp_map_measure_iff aestronglyMeasurable_id
    (by fun_prop : Measurable fun w : Fin 1 → ℂ ↦ w 0).aemeasurable]
  exact TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) ((v : ℂ) • 1) 0 2 (by simp)

private lemma integral_id_complexScalarRayleighLaw (v : ℝ) :
    ∫ z : ℂ, z ∂(complexScalarRayleighLaw v) = 0 := by
  have hmap_neg : (complexScalarRayleighLaw v).map (fun z : ℂ ↦ -z) =
      complexScalarRayleighLaw v := by
    rw [complexScalarRayleighLaw_def,
      Measure.map_map (by fun_prop : Measurable fun z : ℂ ↦ -z)
        (by fun_prop : Measurable fun w : Fin 1 → ℂ ↦ w 0)]
    have hcomp : ((fun z : ℂ ↦ -z) ∘ fun w : Fin 1 → ℂ ↦ w 0) =
        (fun w : Fin 1 → ℂ ↦ w 0) ∘ fun w : Fin 1 → ℂ ↦ (-1 : ℂ) • w := by ext w; simp
    rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun w : Fin 1 → ℂ ↦ w 0)
        (by fun_prop : Measurable fun w : Fin 1 → ℂ ↦ (-1 : ℂ) • w),
      TauCeti.Probability.properComplexGaussianMeasure_centered_rotation _ (by simp)]
  have hneg : ∫ z : ℂ, -z ∂(complexScalarRayleighLaw v) =
      ∫ z : ℂ, z ∂(complexScalarRayleighLaw v) := by
    have h1 := integral_map (φ := fun z : ℂ ↦ -z) (f := fun z : ℂ ↦ z)
      (μ := complexScalarRayleighLaw v) (by fun_prop) (by fun_prop)
    rw [hmap_neg] at h1; exact h1.symm
  rw [integral_neg] at hneg
  have h2 : (2 : ℂ) * ∫ z : ℂ, z ∂(complexScalarRayleighLaw v) = 0 := by linear_combination -hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma integral_norm_sq_complexScalarRayleighLaw {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂(complexScalarRayleighLaw v) = v := by
  rw [complexScalarRayleighLaw_def,
    integral_map (φ := fun w : Fin 1 → ℂ ↦ w 0) (f := fun z : ℂ ↦ ‖z‖ ^ 2)
      (by fun_prop : Measurable fun w : Fin 1 → ℂ ↦ w 0).aemeasurable (by fun_prop)]
  simpa using TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) (posSemidef_ofReal_smul_one_one hv) 0

/-- Expected combined noise power under independent circularly symmetric complex Gaussian antenna
noise `ν n ~ CN(0, σ₀^2)` equals `σ₀^2 / N` for `0 < N`. -/
theorem integral_singleDir_noise_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hN : 0 < N) (k₁ : EuclideanSpace ℝ (Fin d)) (A : Fin N → EuclideanSpace ℝ (Fin d))
    (wl σ₀ : ℝ) {ν : Fin N → Ω → ℂ} (hind : iIndepFun ν P)
    (hlaw : ∀ n : Fin N, HasLaw (ν n) (complexScalarRayleighLaw (σ₀ ^ 2)) P) :
    ∫ ω, ‖∑ n : Fin N, singleDirWeight k₁ A wl n * ν n ω‖ ^ 2 ∂P = σ₀ ^ 2 / N := by
  let _ : IsProbabilityMeasure P := (hlaw ⟨0, hN⟩).isProbabilityMeasure
  let β : Fin N → ℂ := singleDirWeight k₁ A wl
  have hmem2 : ∀ n : Fin N, MemLp (ν n) 2 P := fun n ↦
    (hlaw n).memLp (memLp_id_complexScalarRayleighLaw (σ₀ ^ 2))
  have hint_zero : ∀ n : Fin N, ∫ ω, ν n ω ∂P = 0 := fun n ↦
    (hlaw n).integral_eq.trans (integral_id_complexScalarRayleighLaw (σ₀ ^ 2))
  have hsq : ∀ n : Fin N, ∫ ω, ‖ν n ω‖ ^ 2 ∂P = σ₀ ^ 2 := fun n ↦
    ((hlaw n).integral_comp (continuous_norm.pow 2).aestronglyMeasurable).trans
      (integral_norm_sq_complexScalarRayleighLaw (sq_nonneg σ₀))
  have hpair_int : ∀ n m : Fin N,
      Integrable (fun ω ↦ (β n * ν n ω) * star (β m * ν m ω)) P := fun n m ↦
    ((hmem2 n).const_mul (β n)).integrable_mul ((hmem2 m).const_mul (β m)).star
  have hpair_re : ∀ n m : Fin N, Integrable (fun ω ↦ ((β n * ν n ω) * star (β m * ν m ω)).re) P :=
    fun n m ↦ by simpa only [RCLike.re_eq_complex_re] using (hpair_int n m).re
  have hnorm_expand : ∀ ω, ‖∑ n : Fin N, β n * ν n ω‖ ^ 2 =
      ∑ n : Fin N, ∑ m : Fin N, ((β n * ν n ω) * star (β m * ν m ω)).re := fun ω ↦ by
    have hmul : ((‖∑ n : Fin N, β n * ν n ω‖ ^ 2 : ℝ) : ℂ) =
        (∑ n : Fin N, β n * ν n ω) * star (∑ m : Fin N, β m * ν m ω) := by
      rw [Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    have hre := congrArg Complex.re hmul
    rw [Complex.ofReal_re, Finset.sum_mul, star_sum, Complex.re_sum] at hre
    exact hre.trans (Finset.sum_congr rfl fun n _ ↦ by rw [Finset.mul_sum, Complex.re_sum])
  change ∫ ω, ‖∑ n : Fin N, β n * ν n ω‖ ^ 2 ∂P = σ₀ ^ 2 / N
  simp_rw [hnorm_expand]
  rw [integral_finsetSum Finset.univ fun n _ ↦
    integrable_finsetSum Finset.univ fun m _ ↦ hpair_re n m]
  have hdiag : ∀ n : Fin N, (∑ m : Fin N, ∫ ω, ((β n * ν n ω) * star (β m * ν m ω)).re ∂P) =
      σ₀ ^ 2 * ‖β n‖ ^ 2 := fun n ↦ by
    have hterm : ∀ m : Fin N, ∫ ω, ((β n * ν n ω) * star (β m * ν m ω)).re ∂P =
        if m = n then σ₀ ^ 2 * ‖β n‖ ^ 2 else 0 := fun m ↦ by
      by_cases hmn : m = n
      · subst hmn
        have hre : ∀ ω, ((β m * ν m ω) * star (β m * ν m ω)).re = ‖β m‖ ^ 2 * ‖ν m ω‖ ^ 2 :=
          fun ω ↦ by rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq, norm_mul, mul_pow]
        simp_rw [hre, integral_const_mul, hsq m]; simp [mul_comm]
      · simp only [hmn, ↓reduceIte]
        have hind_nm : IndepFun (fun ω ↦ β n * ν n ω) (fun ω ↦ star (β m * ν m ω)) P :=
          (hind.indepFun (Ne.symm hmn)).comp (by fun_prop : Measurable fun z : ℂ ↦ β n * z)
            (by fun_prop : Measurable fun z : ℂ ↦ star (β m * z))
        have hmul_c : ∫ ω, (β n * ν n ω) * star (β m * ν m ω) ∂P = 0 := by
          rw [hind_nm.integral_fun_mul_eq_mul_integral
              (((hmem2 n).const_mul (β n)).aestronglyMeasurable)
              (((hmem2 m).const_mul (β m)).star.aestronglyMeasurable),
            integral_const_mul, hint_zero n, mul_zero, zero_mul]
        have hre_c := congrArg Complex.re hmul_c
        rw [← RCLike.re_eq_complex_re, ← integral_re (hpair_int n m)] at hre_c
        simpa using hre_c
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [integral_finsetSum Finset.univ fun m _ ↦ hpair_re _ m, hdiag, ← Finset.mul_sum]
  rw [← singleDirNoiseVariance_def]; exact singleDirNoiseVariance_eq hN k₁ A wl σ₀

end NoisePower

section MaxExponentialOrderStat

variable {M : ℕ}

/-- Cumulative distribution function of the maximum of `M ≥ 1` i.i.d. unit-rate exponential
variables on `0 ≤ x`: `(1 - exp (-x)) ^ M`. -/
theorem cdf_max_expMeasure_one (hM : 1 ≤ M) {x : ℝ} (hx : 0 ≤ x) :
    cdf (maxOrderStatMeasure M (expMeasure 1)) x = (1 - Real.exp (-x)) ^ M := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  rw [cdf_maxOrderStatMeasure hM, cdf_expMeasure_eq one_pos, ite_eq_left hx, one_mul]

/-- The maximum squared amplitude `max_m ‖α_m‖^2` of `M` i.i.d. standard complex Gaussian variables
has law `maxOrderStatMeasure M (expMeasure 1)`. -/
theorem hasLaw_finset_sup_norm_sq_stdComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NeZero M] {α : Fin M → Ω → ℂ} (hind : iIndepFun α P)
    (hlaw : ∀ m : Fin M, HasLaw (α m) stdComplexGaussianMeasure P) :
    HasLaw (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖α m ω‖ ^ 2)
      (maxOrderStatMeasure M (expMeasure 1)) P := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  have hord := (HasLaw.mk (TauCeti.measurable_orderStatistic (Fin.last n)).aemeasurable
    rfl).fun_comp (hind.comp (fun _ z ↦ ‖z‖ ^ 2) (fun _ ↦ by fun_prop) |>.hasLaw_pi fun m ↦
      (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable
        map_norm_sq_stdComplexGaussianMeasure).fun_comp (hlaw m))
  have hmeas : maxOrderStatMeasure (n + 1) (expMeasure 1) =
      (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).map
        (TauCeti.orderStatistic (Fin.last n)) := by
    rw [maxOrderStatMeasure_eq_orderStatMeasure (Nat.succ_pos n), orderStatMeasure_def]; rfl
  rw [hmeas]
  exact hord.congr (ae_of_all _ fun ω ↦ (TauCeti.orderStatistic_last (fun m ↦ ‖α m ω‖ ^ 2)).symm)

/-- Derivative of the cumulative distribution function `x ↦ (1 - exp (-x)) ^ M` of the maximum
of `M ≥ 1` unit-rate exponentials at any `x > 0`. -/
theorem hasDerivAt_cdf_max_expMeasure_one (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cdf (maxOrderStatMeasure M (expMeasure 1)))
      ((M : ℝ) * Real.exp (-x) * (1 - Real.exp (-x)) ^ (M - 1)) x := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ M)
      ((M : ℝ) * Real.exp (-x) * (1 - Real.exp (-x)) ^ (M - 1)) x := by
    refine (((hasDerivAt_neg x).exp.const_sub (1 : ℝ)).fun_pow M).congr_deriv ?_; ring
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact cdf_max_expMeasure_one hM ht.le

/-- Lebesgue density presentation of `maxOrderStatMeasure M (expMeasure 1)` for `1 ≤ M`:
its density is `M * exp (-x) * (1 - exp (-x)) ^ (M - 1)` on `(0, ∞)` and `0` elsewhere. -/
theorem max_expMeasure_one_eq_withDensity (hM : 1 ≤ M) :
    maxOrderStatMeasure M (expMeasure 1) =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (if 0 < x then (M : ℝ) * Real.exp (-x) * (1 - Real.exp (-x)) ^ (M - 1) else 0) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hexp : expMeasure (1 : ℝ) =
      volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal 1 x) := rfl
  rw [maxOrderStatMeasure_eq_withDensity hM hexp (measurable_exponentialPDFReal 1).aemeasurable
    (ae_of_all _ (exponentialPDFReal_nonneg one_pos))]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx0
  have hpdf : exponentialPDFReal 1 x = if 0 ≤ x then Real.exp (-x) else 0 := by
    rw [exponentialPDFReal, gammaPDFReal]
    simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one, one_mul]
  rw [cdf_expMeasure_eq one_pos, hpdf]
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · simp [hx.asymm, not_le.mpr hx]
  · simp only [hx, hx.le, ite_true]; congr 1; ring

/-- Expectation of `maxOrderStatMeasure M (expMeasure 1)` equals the `M`-th harmonic number
`harmonic M` (for `1 ≤ M`), proved via quantile representation and integration by parts. -/
theorem integral_max_expMeasure_one_eq_harmonic (hM : 1 ≤ M) :
    ∫ x, x ∂maxOrderStatMeasure M (expMeasure 1) = (harmonic M : ℝ) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hint_exp : Integrable id (expMeasure (1 : ℝ)) :=
    (TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two
  rw [integral_maxOrderStatMeasure_eq_integral_quantile hM (expMeasure 1) hint_exp]
  have hq : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (M - 1) * (expMeasure 1).quantile u =
      ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (M - 1) * (-Real.log (1 - u)) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [TauCeti.Probability.quantile_expMeasure one_pos hu, div_one]
  have hsub : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (M - 1) * (-Real.log (1 - u)) =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (M - 1) * (-Real.log t) := by
    have heq : (fun u : ℝ ↦ u ^ (M - 1) * (-Real.log (1 - u))) =
        fun u ↦ (1 - (1 - u)) ^ (M - 1) * (-Real.log (1 - u)) := funext fun u ↦ by simp
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, heq,
      intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ (1 - t) ^ (M - 1) * (-Real.log t)) 1]
    simp only [sub_self, sub_zero]
  rw [hq, hsub, ← intervalIntegral.integral_const_mul]
  let S : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range M, (1 - t) ^ k
  let F : ℝ → ℝ := fun t ↦
    (1 - (1 - t) ^ M) * (-Real.log t) - ∑ k ∈ Finset.range M, (1 - t) ^ (k + 1) / ((k : ℝ) + 1)
  have hgeom : ∀ t : ℝ, 1 - (1 - t) ^ M = t * S t := fun t ↦ by
    have hmul : S t * (-t) = (1 - t) ^ M - 1 := by simpa [S] using geom_sum_mul (1 - t) M
    linarith
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F ((M : ℝ) * ((1 - t) ^ (M - 1) * (-Real.log t))) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - (1 - x) ^ M) ((M : ℝ) * (1 - t) ^ (M - 1)) t :=
      ((((hasDerivAt_id' t).const_sub (1 : ℝ)).fun_pow M).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hsum : HasDerivAt (fun x : ℝ ↦ ∑ k ∈ Finset.range M, (1 - x) ^ (k + 1) / ((k : ℝ) + 1))
        (-S t) t := by
      have hterm : ∀ k ∈ Finset.range M,
          HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (k + 1) / ((k : ℝ) + 1)) (-(1 - t) ^ k) t :=
        fun k _ ↦ by
          have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
          refine ((((hasDerivAt_id' t).const_sub (1 : ℝ)).fun_pow
            (k + 1)).div_const ((k : ℝ) + 1)).congr_deriv ?_
          push_cast; field_simp
      simpa [S, Finset.sum_neg_distrib] using HasDerivAt.fun_sum hterm
    refine ((h1.mul (Real.hasDerivAt_log ht.1.ne').fun_neg).sub hsum).congr_deriv ?_
    rw [hgeom t]; have ht0 : t ≠ 0 := ht.1.ne'; field_simp; ring
  have hint_f : IntervalIntegrable
      (fun t : ℝ ↦ (M : ℝ) * ((1 - t) ^ (M - 1) * (-Real.log t))) volume 0 1 := by
    have heq : (fun t : ℝ ↦ (M : ℝ) * ((1 - t) ^ (M - 1) * (-Real.log t))) =
        fun t ↦ ((M : ℝ) * (1 - t) ^ (M - 1)) * (-Real.log t) := funext fun _ ↦ by ring
    rw [heq]
    exact IntervalIntegrable.continuousOn_mul
      (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).neg (by fun_prop)
  have hF_eq : F = fun t ↦ (-(t * Real.log t)) * S t -
      ∑ k ∈ Finset.range M, (1 - t) ^ (k + 1) / ((k : ℝ) + 1) := by
    ext t; dsimp [F]; rw [hgeom t]; ring
  have hcont_G : Continuous (fun t ↦ (-(t * Real.log t)) * S t -
      ∑ k ∈ Finset.range M, (1 - t) ^ (k + 1) / ((k : ℝ) + 1)) := by dsimp [S]; fun_prop
  have hval0 : (-(0 * Real.log 0)) * S 0 -
      ∑ k ∈ Finset.range M, (1 - (0 : ℝ)) ^ (k + 1) / ((k : ℝ) + 1) = -(harmonic M : ℝ) := by
    simp only [zero_mul, neg_zero, sub_zero, one_pow, zero_sub]
    rw [harmonic]; push_cast; simp_rw [one_div]
  have hval1 : (-(1 * Real.log 1)) * S 1 -
      ∑ k ∈ Finset.range M, (1 - (1 : ℝ)) ^ (k + 1) / ((k : ℝ) + 1) = 0 := by simp
  have ha : Tendsto F (𝓝[>] 0) (𝓝 (-(harmonic M : ℝ))) := by
    rw [hF_eq, ← hval0]; exact (hcont_G.tendsto 0).mono_left nhdsWithin_le_nhds
  have hb : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    rw [hF_eq, ← hval1]; exact (hcont_G.tendsto 1).mono_left nhdsWithin_le_nhds
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint_f ha hb]
  ring

/-- Explicit Lebesgue integral formula over `(0, ∞)` for the expectation of the maximum of `M ≥ 1`
unit-rate exponential variables: `∫ x in Ioi 0, M * x * exp (-x) * (1 - exp (-x)) ^ (M - 1) =
harmonic M`. -/
theorem integral_Ioi_maxExpPDF_eq_harmonic (hM : 1 ≤ M) :
    ∫ x in Set.Ioi (0 : ℝ),
        (M : ℝ) * x * Real.exp (-x) * (1 - Real.exp (-x)) ^ (M - 1) = (harmonic M : ℝ) := by
  let g : ℝ → ℝ := fun x ↦
    if 0 < x then (M : ℝ) * Real.exp (-x) * (1 - Real.exp (-x)) ^ (M - 1) else 0
  have hg_meas : AEMeasurable g volume :=
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).aemeasurable
  have hg_nn : 0 ≤ᵐ[volume] g := ae_of_all _ fun x ↦ by
    dsimp [g]; split_ifs with hx
    · have hexp : 0 ≤ 1 - Real.exp (-x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      positivity
    · exact le_rfl
  have hint := integral_max_expMeasure_one_eq_harmonic hM
  rw [max_expMeasure_one_eq_withDensity hM,
    TauCeti.Probability.integral_withDensity_ofReal hg_meas hg_nn] at hint
  simp_rw [smul_eq_mul] at hint
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))
    (fun x hx ↦ by simp [g, Set.mem_Ioi.not.mp hx])] at hint
  refine (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_).trans hint
  simp only [g, Set.mem_Ioi.mp hx, ite_true]; ring

/-- Asymptotic difference `(harmonic M : ℝ) - (Real.log M + Real.eulerMascheroniConstant) → 0`. -/
theorem tendsto_harmonic_sub_log_gamma :
    Tendsto (fun M : ℕ ↦ (harmonic M : ℝ) - (Real.log M + Real.eulerMascheroniConstant))
      atTop (𝓝 0) := by
  have h := Real.tendsto_harmonic_sub_log.sub
    (tendsto_const_nhds (x := Real.eulerMascheroniConstant))
  rw [sub_self] at h; exact h.congr fun M ↦ by ring

end MaxExponentialOrderStat

section SingleDirectionASANR

variable {M N : ℕ}

/-- Integrability of the maximum squared amplitude `max_m ‖α_m‖^2` for `M ≥ 1` i.i.d. standard
complex Gaussian variables. -/
theorem integrable_finset_sup_norm_sq_stdComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NeZero M] {α : Fin M → Ω → ℂ} (hind : iIndepFun α P)
    (hlaw : ∀ m : Fin M, HasLaw (α m) stdComplexGaussianMeasure P) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun m ↦ ‖α m ω‖ ^ 2) P := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  exact (hasLaw_finset_sup_norm_sq_stdComplexGaussian hind hlaw).integrable
    (integrable_id_maxOrderStatMeasure M
      ((TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two))

/-- Expected maximum squared amplitude `E[max_m ‖α_m‖^2] = harmonic M` for `M ≥ 1` i.i.d.
standard complex Gaussian variables. -/
theorem integral_finset_sup_norm_sq_stdComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NeZero M] {α : Fin M → Ω → ℂ} (hind : iIndepFun α P)
    (hlaw : ∀ m : Fin M, HasLaw (α m) stdComplexGaussianMeasure P) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun m ↦ ‖α m ω‖ ^ 2) ∂P =
      (harmonic M : ℝ) :=
  (hasLaw_finset_sup_norm_sq_stdComplexGaussian hind hlaw).integral_eq.trans
    (integral_max_expMeasure_one_eq_harmonic (NeZero.one_le))

/-- Exact conditional sum identity for the expected channel power gain under single-direction
beamforming toward the strongest path:
`E[max_m ‖α_m‖^2] + q * E[∑_m ‖α_m‖^2 - max_m ‖α_m‖^2] = harmonic M + q * (M - harmonic M)`. -/
theorem integral_max_add_rest_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NeZero M] {α : Fin M → Ω → ℂ} (hind : iIndepFun α P)
    (hlaw : ∀ m : Fin M, HasLaw (α m) stdComplexGaussianMeasure P) (q : ℝ) :
    (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun m ↦ ‖α m ω‖ ^ 2) ∂P) +
        q * ∫ ω, ((∑ m : Fin M, ‖α m ω‖ ^ 2) -
          Finset.univ.sup' Finset.univ_nonempty (fun m ↦ ‖α m ω‖ ^ 2)) ∂P =
      (harmonic M : ℝ) + q * ((M : ℝ) - (harmonic M : ℝ)) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hint_m : ∀ m : Fin M, Integrable (fun ω ↦ ‖α m ω‖ ^ 2) P := fun m ↦
    ((HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable
      map_norm_sq_stdComplexGaussianMeasure).fun_comp (hlaw m)).integrable
      ((TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two)
  have hint_tot : Integrable (fun ω ↦ ∑ m : Fin M, ‖α m ω‖ ^ 2) P :=
    integrable_finsetSum Finset.univ fun m _ ↦ hint_m m
  have htot : ∫ ω, (∑ m : Fin M, ‖α m ω‖ ^ 2) ∂P = (M : ℝ) := by
    rw [integral_finsetSum Finset.univ fun m _ ↦ hint_m m]
    trans ∑ _m : Fin M, (1 : ℝ)
    · exact Finset.sum_congr rfl fun m _ ↦ ((hlaw m).integral_comp
        (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable).trans
          integral_norm_sq_stdComplexGaussianMeasure
    · simp
  rw [integral_sub hint_tot (integrable_finset_sup_norm_sq_stdComplexGaussian hind hlaw), htot,
    integral_finset_sup_norm_sq_stdComplexGaussian hind hlaw]

/-- Approximated single-direction average-signal-to-average-noise ratio
`N * (log M + γ + (M - 1) * q) / σ₀^2` with `q = a^2`. -/
def singleDirASANRApprox (N M : ℕ) (σ₀ q : ℝ) : ℝ :=
  (N : ℝ) * (Real.log M + Real.eulerMascheroniConstant + ((M : ℝ) - 1) * q) / σ₀ ^ 2

/-- Definitional expansion of `singleDirASANRApprox`. -/
theorem singleDirASANRApprox_def (N M : ℕ) (σ₀ q : ℝ) :
    singleDirASANRApprox N M σ₀ q =
      (N : ℝ) * (Real.log M + Real.eulerMascheroniConstant + ((M : ℝ) - 1) * q) /
        σ₀ ^ 2 := (rfl)

/-- Ratio of the approximated single-direction ASANR to the wideband MRC ASANR
`N * (2 + (M - 1) * q) / σ₀^2`. -/
theorem singleDirASANRApprox_div (hN : 0 < N) {σ₀ q : ℝ} (hσ : σ₀ ≠ 0) (hq : 0 ≤ q)
    (hM : 1 ≤ M) :
    singleDirASANRApprox N M σ₀ q / ((N : ℝ) * (2 + ((M : ℝ) - 1) * q) / σ₀ ^ 2) =
      (Real.log M + Real.eulerMascheroniConstant + ((M : ℝ) - 1) * q) /
        (2 + ((M : ℝ) - 1) * q) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hM)
  have hden : 2 + ((M : ℝ) - 1) * q ≠ 0 := by positivity
  rw [singleDirASANRApprox_def]; field_simp

private lemma tendsto_log_div_nat_atTop :
    Tendsto (fun M : ℕ ↦ Real.log M / (M : ℝ)) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero

private lemma tendsto_const_div_nat_add (c q : ℝ) :
    Tendsto (fun M : ℕ ↦ c / (M : ℝ) + q) atTop (𝓝 q) := by
  simpa using ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop).add
    (tendsto_const_nhds (x := q))

private lemma tendsto_harmonic_div_nat_atTop :
    Tendsto (fun M : ℕ ↦ (harmonic M : ℝ) / (M : ℝ)) atTop (𝓝 0) := by
  have h1 := tendsto_harmonic_sub_log_gamma.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun M : ℕ ↦ (Real.log M + Real.eulerMascheroniConstant) / (M : ℝ))
      atTop (𝓝 0) := by
    simpa [add_div] using tendsto_log_div_nat_atTop.add
      ((tendsto_const_nhds (x := Real.eulerMascheroniConstant)).div_atTop
        tendsto_natCast_atTop_atTop)
  simpa [sub_div, add_div] using h1.add h2

/-- Asymptotic limit `1` for the approximated single-direction-to-MRC ASANR ratio when `0 < q`. -/
theorem tendsto_singleDirASANRApprox_div_mrc {q : ℝ} (hq : 0 < q) :
    Tendsto (fun M : ℕ ↦
        (Real.log M + Real.eulerMascheroniConstant + ((M : ℝ) - 1) * q) /
          (2 + ((M : ℝ) - 1) * q))
      atTop (𝓝 1) := by
  have hnum : Tendsto (fun M : ℕ ↦
      Real.log M / (M : ℝ) + ((Real.eulerMascheroniConstant - q) / (M : ℝ) + q)) atTop (𝓝 q) := by
    simpa using tendsto_log_div_nat_atTop.add
      (tendsto_const_div_nat_add (Real.eulerMascheroniConstant - q) q)
  rw [← div_self hq.ne']
  refine (hnum.div (tendsto_const_div_nat_add (2 - q) q) hq.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp; field_simp; ring

/-- Asymptotic limit `1` for the exact (unapproximated) single-direction-to-MRC ASANR ratio when
`0 < q`. -/
theorem tendsto_singleDirASANR_exact_div_mrc {q : ℝ} (hq : 0 < q) :
    Tendsto (fun M : ℕ ↦
        ((harmonic M : ℝ) + q * ((M : ℝ) - (harmonic M : ℝ))) / (2 + ((M : ℝ) - 1) * q))
      atTop (𝓝 1) := by
  have hnum : Tendsto (fun M : ℕ ↦ (1 - q) * ((harmonic M : ℝ) / (M : ℝ)) + q) atTop (𝓝 q) := by
    simpa using ((tendsto_const_nhds (x := 1 - q)).mul tendsto_harmonic_div_nat_atTop).add
      (tendsto_const_nhds (x := q))
  rw [← div_self hq.ne']
  refine (hnum.div (tendsto_const_div_nat_add (2 - q) q) hq.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp; field_simp; ring

end SingleDirectionASANR

end Papers.arxiv_2309_02824
