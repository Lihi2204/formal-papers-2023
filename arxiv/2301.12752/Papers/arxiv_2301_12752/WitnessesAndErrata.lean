module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "A Stochastic Differential
   Equation For Laser Propagation In Medias With Random Gaussian Absorption Coefficients: A
   Modified Beer's Law Solution Via A Van Kampen Cluster Expansion", arXiv:2301.12752 (v2),
   https://arxiv.org/abs/2301.12752. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12752.BargmannFockField
public import Papers.arxiv_2301_12752.ModifiedBeersLaw

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Non-Vacuity Witnesses and Formalization-Note Counterexamples

This module provides:

1. **Intended-domain non-vacuity witnesses**:
   - `cosineGaussianField` and `isCenteredGaussianField_cosine`: a concrete sample-continuous
     centered Gaussian random field `G(Z, ω) = cos(Z) * ω` on `(ℝ, gaussianReal 0 1)` with
     non-constant, jointly continuous, symmetric two-point covariance
     `corr(Z₁, Z₂) = cos(Z₁) * cos(Z₂)` (`exists_isCenteredGaussianField_nonconstant`), together
     with explicit verification that the stochastic average beam intensity strictly exceeds
     deterministic Beer's law (`deterministicBeerIntensity 10 1 (π / 2) < E[I(π / 2)]`).
   - `modifiedBeersLaw_benchmark_witness`: joint satisfaction of all hypotheses and conclusions of
     `modifiedBeerLaw` (`Theorem 3.8`) and `deterministicBeerIntensity_lt_modifiedBeerIntensity`
     on the benchmark parameter regime `I₀ = 10`, `sigmaA = 1`, `alpha = 1/2`, `C = 1`, `zeta = 1`,
     `Z = 1`.
   - `modifiedBeersLaw_unit_benchmark_witness`: unit-incident-intensity (`ψ_o = I₀ = 1`,
     `Section 3.2`, `LASERTEXNTNUPDATE.tex:623`) analogue of
     `modifiedBeersLaw_benchmark_witness` with `I₀ = 1`, `sigmaA = 1`, `alpha = 1/2`, `C = 1`,
     `zeta = 1`, `Z = 1`.
   - `modifiedBeersLaw_bargmannFock_witness`: concrete realization of `modifiedBeerLaw`
     (`Theorem 3.8`) and `deterministicBeerIntensity_lt_modifiedBeerIntensity` on the explicit
     Bargmann–Fock Gaussian field `bargmannFockField 1 1` over `(ℕ → ℝ, bargmannFockMeasure)`
     with Gaussian decay correlation `gaussianCorrelationKernel 1 1` (`ξ = zeta = 1`) in the
     benchmark regime.
   - `not_integrable_stochasticMFP_bargmannFock_witness`: concrete standing-hypothesis non-vacuity
     witness instantiating `not_integrable_stochasticMFP` on `bargmannFockField 1 1` with
     `gaussianCorrelationKernel 1 1` over `bargmannFockMeasure`.
2. **Compiling Lean counterexamples for mathematical discrepancies in `arXiv:2301.12752v2`**:
   - `erratum_mfp_not_integrable` and `not_integrable_stochasticMFP` (`Section 2, Lemma 2.3`,
     Equations (2.21)–(2.25)): both for the concrete standard normal absorption coefficient
     `A(Z) = 1 + (1/2) * G(Z)` and universally for every centered Gaussian field `G`, every depth
     `Z` with `0 < corr Z Z`, and all `sigmaA ≠ 0`, `alpha ≠ 0`, the stochastic mean free path
     `|A(Z)|⁻¹` has a non-integrable pole at `G(Z) = -1 / alpha` and is not Lebesgue integrable
     (`¬ Integrable ...`).
   - `not_summable_stochasticMFP_even_series` (`Section 2, Lemma 2.3`, Equations (2.23)–(2.25)):
     the corrected even-term Taylor series `∑' k, alpha^(2k) * C^k * (2k - 1)‼` diverges for
     every `alpha ≠ 0` and `0 < C`.
   - `erratum_fourth_moment_ne_sq` (`Section 2, Lemma 2.3`, Equation (2.25)): for
     `G(Z) ~ N(0, 1)`, `E[|G(Z)|^4] = 3`, whereas Equation (2.25)'s moment formula
     `(1/2) * [C^(Q/2) + (-1)^Q * C^(Q/2)]` evaluates to `1` (omitting the Gaussian double
     factorial `(Q - 1)‼`).
   - `erratum_odd_abs_moment_pos` (`Section 2, Lemma 2.3`, Equation (2.25)): for
     `G(Z) ~ N(0, 1)`, `E[|G(Z)|^1] = √2 / √π > 0`, whereas Equation (2.25)'s moment formula
     `(1/2) * [C^(Q/2) + (-1)^Q * C^(Q/2)]` evaluates to `0` at `Q = 1`.
   - `erratum_modifiedBeer_prefactor_half_vs_quarter` (`Abstract` display,
     `LASERTEXNTNUPDATE.tex:60-63`; `Section 3.1`, Equation (3.31); `Lemma 3.7`, Equation (3.38);
     `Theorem 3.8`, Equation (3.42); `Section 3.2`, Equation (3.43); `Section 3.3`, Equation
     (3.47)): the closed-form expression with prefactor `1/4` in the exponent (and correlation
     length `ξ = zeta`) is strictly smaller than the exact expectation `modifiedBeerIntensity`
     (whose exponent prefactor is `1/2`).
   - `erratum_modifiedBeer_duplicated_C` (`Abstract` display, `LASERTEXNTNUPDATE.tex:60-63`;
     `Section 3.1`, Equation (3.31); `Theorem 3.8`, Equation (3.42); `Section 3.3`, Equation
     (3.47)): those displays retain an extra factor `C` outside the double integral of
     `ϕ(z₁, z₂; ξ) = C * exp(-|z₁ - z₂|^2 / ξ^2)`, giving `C^2` alongside the `1/4` prefactor
     (differing from `modifiedBeerIntensity` for `C ≠ 2`, and with the `1/2` prefactor differing
     from `modifiedBeerIntensity` for `C ≠ 1`).

## Source correspondence

- `LASERTEXNTNUPDATE.tex` (`arXiv:2301.12752v2`):
  - Abstract (`LASERTEXNTNUPDATE.tex:51-65`, Abstract display):
    `erratum_modifiedBeer_prefactor_half_vs_quarter`, `erratum_modifiedBeer_duplicated_C`.
  - Section 2, Definition 2.1, Proposition 2.2, Lemma 2.3, Equations (2.21)–(2.25)
    (`LASERTEXNTNUPDATE.tex:182-336`): `isCenteredGaussianField_cosine`,
    `exists_isCenteredGaussianField_nonconstant`, `erratum_mfp_not_integrable`,
    `not_integrable_stochasticMFP`, `not_integrable_stochasticMFP_bargmannFock_witness`,
    `not_summable_stochasticMFP_even_series`, `erratum_fourth_moment_ne_sq`,
    `erratum_odd_abs_moment_pos`.
  - Section 3.1, Lemma 3.7, Theorem 3.8, Equations (3.31), (3.38), (3.42), and Section 3.2,
    Plots, Equation (3.43) (`LASERTEXNTNUPDATE.tex:542-629`):
    `modifiedBeersLaw_benchmark_witness`, `modifiedBeersLaw_unit_benchmark_witness`,
    `modifiedBeersLaw_bargmannFock_witness`, `erratum_modifiedBeer_prefactor_half_vs_quarter`,
    `erratum_modifiedBeer_duplicated_C`.
  - Section 3.3, Equation (3.47) (`LASERTEXNTNUPDATE.tex:630-650`):
    `erratum_modifiedBeer_prefactor_half_vs_quarter`, `erratum_modifiedBeer_duplicated_C`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Interval Real NNReal Nat

namespace Papers.arxiv_2301_12752

/-! ### 1. Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete one-mode cosine Gaussian random field `G(Z, ω) = cos(Z) * ω` on
`(ℝ, gaussianReal 0 1)`. -/
def cosineGaussianField (Z : ℝ) (ω : ℝ) : ℝ :=
  Real.cos Z * ω

/-- Two-point covariance kernel `corr(Z₁, Z₂) = cos(Z₁) * cos(Z₂)` of `cosineGaussianField`. -/
def cosineCorrelationKernel (Z₁ Z₂ : ℝ) : ℝ :=
  Real.cos Z₁ * Real.cos Z₂

/-- `cosineGaussianField` is a genuine sample-continuous centered Gaussian random field on
`(ℝ, gaussianReal 0 1)` with spatially varying covariance `cosineCorrelationKernel`. -/
theorem isCenteredGaussianField_cosine :
    IsCenteredGaussianField cosineGaussianField cosineCorrelationKernel (gaussianReal 0 1) where
  isGaussianProcess := {
    hasGaussianLaw := fun I ↦ by
      let L : ℝ →L[ℝ] (I → ℝ) := {
        toFun := fun x i ↦ Real.cos i.1 * x
        map_add' := fun x y ↦ by ext i; simp; ring
        map_smul' := fun c x ↦ by ext i; simp; ring
      }
      have hid : HasGaussianLaw (id : ℝ → ℝ) (gaussianReal 0 1) :=
        ⟨aemeasurable_id, by rw [Measure.map_id]; infer_instance⟩
      have hmap : HasGaussianLaw (fun ω : ℝ ↦ L ω) (gaussianReal 0 1) := hid.map L
      exact hmap
  }
  mean_zero := fun Z ↦ by
    simp only [cosineGaussianField]
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  cov_eq := fun Z₁ Z₂ ↦ by
    have hsq : ∫ ω : ℝ, ω ^ 2 ∂gaussianReal 0 1 = 1 := by
      have hv := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral aemeasurable_id] at hv
      simp only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
      exact hv
    have hrew :
        (∫ ω : ℝ, cosineGaussianField Z₁ ω * cosineGaussianField Z₂ ω ∂gaussianReal 0 1) =
          (Real.cos Z₁ * Real.cos Z₂) * ∫ ω : ℝ, ω ^ 2 ∂gaussianReal 0 1 := by
      rw [← integral_const_mul]
      congr 1 with ω
      simp only [cosineGaussianField]
      ring
    rw [hrew, hsq, mul_one, cosineCorrelationKernel]
  continuous_sample := fun ω ↦ by
    unfold cosineGaussianField
    fun_prop

/-- Non-vacuity witness for `IsCenteredGaussianField` and
`integral_stochasticBeerIntensity_eq_averaged`: there exists a probability space `(Ω, mΩ, P)`, a
sample-continuous centered Gaussian field `G`, and a jointly continuous symmetric non-constant
covariance kernel `corr` (`corr 0 0 ≠ corr 0 (π / 2)`) for which the stochastic average beam
intensity at depth `π / 2` strictly exceeds the deterministic Beer's law intensity. -/
theorem exists_isCenteredGaussianField_nonconstant :
    ∃ (G : ℝ → ℝ → ℝ) (corr : ℝ → ℝ → ℝ) (P : Measure ℝ),
      IsCenteredGaussianField G corr P ∧
        Continuous (fun p : ℝ × ℝ ↦ corr p.1 p.2) ∧
        (∀ x y : ℝ, corr x y = corr y x) ∧
        corr 0 0 ≠ corr 0 (π / 2) ∧
        deterministicBeerIntensity 10 1 (π / 2) <
          ∫ ω, stochasticBeerIntensity 10 1 (1 / 2) G (π / 2) ω ∂P := by
  refine ⟨cosineGaussianField, cosineCorrelationKernel, gaussianReal 0 1,
    isCenteredGaussianField_cosine, ?_, ?_, ?_, ?_⟩
  · unfold cosineCorrelationKernel
    fun_prop
  · intro x y
    simp only [cosineCorrelationKernel, mul_comm]
  · simp [cosineCorrelationKernel]
  · have hcont : Continuous (fun p : ℝ × ℝ ↦ cosineCorrelationKernel p.1 p.2) := by
      unfold cosineCorrelationKernel; fun_prop
    rw [integral_stochasticBeerIntensity_eq_averaged isCenteredGaussianField_cosine hcont,
      averagedBeerIntensity_def]
    have hdbl : doubleCorrelationIntegral cosineCorrelationKernel (π / 2) = 1 := by
      simp only [doubleCorrelationIntegral_def, cosineCorrelationKernel,
        intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi_div_two, Real.sin_zero,
        sub_zero, mul_one]
    rw [hdbl]
    have hexp_gt : 1 < Real.exp ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 * 1 ^ 2 * 1) := by
      rw [Real.one_lt_exp_iff]
      norm_num
    calc
      deterministicBeerIntensity 10 1 (π / 2) =
          deterministicBeerIntensity 10 1 (π / 2) * 1 := (mul_one _).symm
      _ < deterministicBeerIntensity 10 1 (π / 2) *
            Real.exp ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 * 1 ^ 2 * 1) :=
        mul_lt_mul_of_pos_left hexp_gt (deterministicBeerIntensity_pos (by norm_num) 1 (π / 2))

/-- Joint non-vacuity and benchmark witness for `modifiedBeerLaw` (`Theorem 3.8`) and
`deterministicBeerIntensity_lt_modifiedBeerIntensity` on the paper's benchmark regime
`I₀ = 10`, `sigmaA = 1`, `alpha = 1/2`, `C = 1`, `zeta = 1`, `Z = 1`:
- the Gaussian correlation kernel `gaussianCorrelationKernel 1 1` is jointly continuous, symmetric,
  and strictly positive;
- the closed-form `modifiedBeerIntensity 10 1 (1 / 2) 1 1 1` strictly exceeds deterministic Beer's
  law `deterministicBeerIntensity 10 1 1`;
- for any centered Gaussian random field `G` with covariance `gaussianCorrelationKernel 1 1`, the
  hypotheses of `modifiedBeerLaw` hold and yield
  `deterministicBeerIntensity 10 1 1 < ∫ ω, stochasticBeerIntensity 10 1 (1 / 2) G 1 ω ∂P`. -/
theorem modifiedBeersLaw_benchmark_witness :
    Continuous (fun p : ℝ × ℝ ↦ gaussianCorrelationKernel 1 1 p.1 p.2) ∧
      (∀ x y : ℝ, gaussianCorrelationKernel 1 1 x y = gaussianCorrelationKernel 1 1 y x) ∧
      0 < gaussianCorrelationKernel 1 1 0 0 ∧
      deterministicBeerIntensity 10 1 1 < modifiedBeerIntensity 10 1 (1 / 2) 1 1 1 ∧
      ∀ {Ω : Type*} {_mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ} {P : Measure Ω},
        IsCenteredGaussianField G (gaussianCorrelationKernel 1 1) P →
          deterministicBeerIntensity 10 1 1 <
            ∫ ω, stochasticBeerIntensity 10 1 (1 / 2) G 1 ω ∂P := by
  have hlt : deterministicBeerIntensity 10 1 1 < modifiedBeerIntensity 10 1 (1 / 2) 1 1 1 :=
    deterministicBeerIntensity_lt_modifiedBeerIntensity
      (by norm_num) one_ne_zero (by norm_num) one_pos one_pos one_pos
  refine ⟨continuous_gaussianCorrelationKernel 1 1, gaussianCorrelationKernel_comm 1 1,
    gaussianCorrelationKernel_pos one_pos 1 0 0, hlt, ?_⟩
  intro Ω _mΩ G P hG
  rw [(modifiedBeerLaw hG one_pos 10 1 (1 / 2) zero_le_one).2]
  exact hlt

/-- Unit-incident-intensity (`ψ_o = I₀ = 1`, `Section 3.2`, `LASERTEXNTNUPDATE.tex:623`)
joint non-vacuity and benchmark witness for `modifiedBeerLaw` (`Theorem 3.8`) and
`deterministicBeerIntensity_lt_modifiedBeerIntensity` on the parameter regime
`I₀ = 1`, `sigmaA = 1`, `alpha = 1/2`, `C = 1`, `zeta = 1`, `Z = 1`. -/
theorem modifiedBeersLaw_unit_benchmark_witness :
    Continuous (fun p : ℝ × ℝ ↦ gaussianCorrelationKernel 1 1 p.1 p.2) ∧
      (∀ x y : ℝ, gaussianCorrelationKernel 1 1 x y = gaussianCorrelationKernel 1 1 y x) ∧
      0 < gaussianCorrelationKernel 1 1 0 0 ∧
      deterministicBeerIntensity 1 1 1 < modifiedBeerIntensity 1 1 (1 / 2) 1 1 1 ∧
      ∀ {Ω : Type*} {_mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ} {P : Measure Ω},
        IsCenteredGaussianField G (gaussianCorrelationKernel 1 1) P →
          deterministicBeerIntensity 1 1 1 <
            ∫ ω, stochasticBeerIntensity 1 1 (1 / 2) G 1 ω ∂P := by
  have hlt : deterministicBeerIntensity 1 1 1 < modifiedBeerIntensity 1 1 (1 / 2) 1 1 1 :=
    deterministicBeerIntensity_lt_modifiedBeerIntensity
      one_pos one_ne_zero (by norm_num) one_pos one_pos one_pos
  refine ⟨continuous_gaussianCorrelationKernel 1 1, gaussianCorrelationKernel_comm 1 1,
    gaussianCorrelationKernel_pos one_pos 1 0 0, hlt, ?_⟩
  intro Ω _mΩ G P hG
  rw [(modifiedBeerLaw hG one_pos 1 1 (1 / 2) zero_le_one).2]
  exact hlt

/-- Explicit Bargmann–Fock benchmark witness for `modifiedBeerLaw` (`Theorem 3.8`) and
`deterministicBeerIntensity_lt_modifiedBeerIntensity`: the concrete sample-continuous field
`bargmannFockField 1 1` on `(ℕ → ℝ, bargmannFockMeasure)` is a centered Gaussian random field with
covariance `gaussianCorrelationKernel 1 1`, its stochastic average beam intensity at `Z = 1`
equals `modifiedBeerIntensity 10 1 (1 / 2) 1 1 1`, and this strictly exceeds deterministic
Beer's law `deterministicBeerIntensity 10 1 1`. -/
theorem modifiedBeersLaw_bargmannFock_witness :
    IsCenteredGaussianField (bargmannFockField 1 1) (gaussianCorrelationKernel 1 1)
        bargmannFockMeasure ∧
      (∫ ω, stochasticBeerIntensity 10 1 (1 / 2) (bargmannFockField 1 1) 1 ω
        ∂bargmannFockMeasure) = modifiedBeerIntensity 10 1 (1 / 2) 1 1 1 ∧
      deterministicBeerIntensity 10 1 1 <
        ∫ ω, stochasticBeerIntensity 10 1 (1 / 2) (bargmannFockField 1 1) 1 ω
          ∂bargmannFockMeasure := by
  have hbf :
      IsCenteredGaussianField (bargmannFockField 1 1) (gaussianCorrelationKernel 1 1)
        bargmannFockMeasure :=
    isCenteredGaussianField_bargmannFock zero_le_one 1
  have heq :
      (∫ ω, stochasticBeerIntensity 10 1 (1 / 2) (bargmannFockField 1 1) 1 ω
        ∂bargmannFockMeasure) = modifiedBeerIntensity 10 1 (1 / 2) 1 1 1 :=
    (modifiedBeerLaw hbf one_pos 10 1 (1 / 2) zero_le_one).2
  have hlt :
      deterministicBeerIntensity 10 1 1 <
        ∫ ω, stochasticBeerIntensity 10 1 (1 / 2) (bargmannFockField 1 1) 1 ω
          ∂bargmannFockMeasure := by
    rw [heq]
    exact deterministicBeerIntensity_lt_modifiedBeerIntensity
      (by norm_num) one_ne_zero (by norm_num) one_pos one_pos one_pos
  exact ⟨hbf, heq, hlt⟩

/-! ### 2. Compiling Counterexamples for Mathematical Discrepancies -/

private lemma not_integrableOn_Ioo_inv : ¬ IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo 0 1) volume := by
  intro hint
  have hnonneg : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, x⁻¹ :=
    setIntegral_nonneg measurableSet_Ioo fun x hx ↦ inv_nonneg.mpr hx.1.le
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x in Ioo (0 : ℝ) 1, x⁻¹) / Real.log 2)
  let ε : ℝ := (1 / 2 : ℝ) ^ (N + 2)
  have hε_pos : 0 < ε := by positivity
  have hε_lt_half : ε < (1 / 2 : ℝ) := by
    have hp : (1 / 2 : ℝ) ^ (N + 2) < (1 / 2 : ℝ) ^ 1 :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    simpa [ε] using hp
  have hsub : Ioc ε (1 / 2 : ℝ) ⊆ Ioo 0 1 := fun x hx ↦
    ⟨lt_trans hε_pos hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  have hmono : (∫ x in ε..(1 / 2 : ℝ), x⁻¹) ≤ ∫ x in Ioo (0 : ℝ) 1, x⁻¹ := by
    rw [intervalIntegral.integral_of_le hε_lt_half.le]
    exact setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ inv_nonneg.mpr hx.1.le)
      (Eventually.of_forall hsub)
  have hftc : (∫ x in ε..(1 / 2 : ℝ), x⁻¹) = ((N + 1 : ℕ) : ℝ) * Real.log 2 := by
    have hderiv : ∀ x ∈ [[ε, (1 / 2 : ℝ)]], HasDerivAt Real.log x⁻¹ x := by
      intro x hx
      rw [uIcc_of_le hε_lt_half.le] at hx
      exact Real.hasDerivAt_log (lt_of_lt_of_le hε_pos hx.1).ne'
    have hint_inv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume ε (1 / 2 : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hε_lt_half.le]
      exact continuousOn_inv₀.mono fun x hx hx0 ↦ by
        subst hx0
        linarith [hx.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
    simp only [ε, one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  rw [hftc] at hmono
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN' : (∫ x in Ioo (0 : ℝ) 1, x⁻¹) < (N : ℝ) * Real.log 2 :=
    (div_lt_iff₀ hlog2).mp hN
  have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hmono
  nlinarith

/-- **Formalization Note 1a (`Section 2, Lemma 2.3`, Equations (2.21)–(2.25))**:
for a non-degenerate Gaussian absorption coefficient `A(Z) = 1 + (1/2) * G(Z)` with
`G(Z) ~ N(0, 1)`, the stochastic mean free path `stochasticMFP 1 (1 / 2) G 0` is **not**
Lebesgue integrable over the probability space (`¬ Integrable ...`), refuting the claim in
Equations (2.21)–(2.25) that its expectation is finite (`A(1 + |S|)` / `A⁻¹(1 + S)`). -/
theorem erratum_mfp_not_integrable :
    ¬ Integrable (stochasticMFP 1 (1 / 2) (fun _ ω : ℝ ↦ ω) 0) (gaussianReal 0 1) := by
  intro hint
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hint
  have hint_real :
      Integrable (fun ω : ℝ ↦ gaussianPDFReal 0 1 ω *
        stochasticMFP 1 (1 / 2) (fun _ x : ℝ ↦ x) 0 ω) volume := by
    refine hint.congr (ae_of_all _ fun ω ↦ ?_)
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 ω), mul_comm]
  let c : ℝ := 2 * ((√(2 * π))⁻¹ * Real.exp (-2))
  have hc_pos : 0 < c := by positivity
  have hdom : IntegrableOn (fun ω : ℝ ↦ c * (ω + 2)⁻¹) (Ioo (-2 : ℝ) (-1)) volume := by
    have hcont_on : ContinuousOn (fun ω : ℝ ↦ c * (ω + 2)⁻¹) (Ioo (-2 : ℝ) (-1)) :=
      continuousOn_const.mul
        (continuousOn_inv₀.comp (continuousOn_id.add continuousOn_const) fun ω hω h0 ↦ by
          have hω1 : -2 < ω := hω.1
          rw [mem_singleton_iff] at h0
          linarith)
    refine Integrable.mono' (hint_real.integrableOn (s := Ioo (-2 : ℝ) (-1)))
      (hcont_on.aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun ω hω ↦ ?_)
    have hω1 : -2 < ω := hω.1
    have hω2 : ω < -1 := hω.2
    have hpos_shift : 0 < ω + 2 := by linarith
    have habs_A :
        |stochasticAbsorption 1 (1 / 2) (fun _ x : ℝ ↦ x) 0 ω| = (1 / 2 : ℝ) * (ω + 2) := by
      simp only [stochasticAbsorption_def]
      rw [abs_of_pos (by linarith)]
      ring
    have hmfp : stochasticMFP 1 (1 / 2) (fun _ x : ℝ ↦ x) 0 ω = 2 * (ω + 2)⁻¹ := by
      simp only [stochasticMFP_def, habs_A, mul_inv]
      norm_num
    have hsq_le : ω ^ 2 ≤ 4 := by nlinarith
    have hpdf_ge : (√(2 * π))⁻¹ * Real.exp (-2) ≤ gaussianPDFReal 0 1 ω := by
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.exp_le_exp]
      linarith
    rw [Real.norm_of_nonneg (by positivity), hmfp]
    calc
      c * (ω + 2)⁻¹ = ((√(2 * π))⁻¹ * Real.exp (-2)) * (2 * (ω + 2)⁻¹) := by
        simp only [c]; ring
      _ ≤ gaussianPDFReal 0 1 ω * (2 * (ω + 2)⁻¹) :=
        mul_le_mul_of_nonneg_right hpdf_ge (by positivity)
  have hinv_shift : IntegrableOn (fun ω : ℝ ↦ (ω + 2)⁻¹) (Ioo (-2 : ℝ) (-1)) volume := by
    have hmul : IntegrableOn (fun ω : ℝ ↦ c⁻¹ * (c * (ω + 2)⁻¹)) (Ioo (-2 : ℝ) (-1)) volume :=
      hdom.const_mul c⁻¹
    refine hmul.congr_fun (fun ω _ ↦ ?_) measurableSet_Ioo
    simp only [c]
    field_simp [hc_pos.ne']
  have hinv_Ioo : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo (0 : ℝ) 1) volume := by
    have hmp : MeasurePreserving (fun x : ℝ ↦ x - 2) volume volume :=
      measurePreserving_sub_right volume 2
    have hcomp :=
      (hmp.integrableOn_comp_preimage (measurableEmbedding_subRight (2 : ℝ))).mpr hinv_shift
    have hpre : (fun x : ℝ ↦ x - 2) ⁻¹' Ioo (-2 : ℝ) (-1) = Ioo (0 : ℝ) 1 := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    simp [Function.comp_apply]
  exact not_integrableOn_Ioo_inv hinv_Ioo

/-- **Universal Formalization Note 1a (`Section 2, Lemma 2.3`, Equations (2.21)–(2.25))**:
for **every** centered Gaussian random field `G` with covariance `corr`, **every** depth `Z` with
strictly positive variance `0 < corr Z Z`, and **all** nonzero `sigmaA ≠ 0` and `alpha ≠ 0`, the
stochastic mean free path `stochasticMFP sigmaA alpha G Z` is not Lebesgue integrable over `P`. -/
theorem not_integrable_stochasticMFP {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P) {Z : ℝ} (hvar : 0 < corr Z Z)
    {sigmaA alpha : ℝ} (hSigma : sigmaA ≠ 0) (halpha : alpha ≠ 0) :
    ¬ Integrable (stochasticMFP sigmaA alpha G Z) P := by
  intro hint
  let v : ℝ≥0 := ⟨corr Z Z, hG.diag_nonneg Z⟩
  have hv_pos : (0 : ℝ) < (v : ℝ) := hvar
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
  have hlaw : P.map (G Z) = gaussianReal 0 v := hG.law_eval Z
  have hae_G : AEMeasurable (G Z) P := (hG.hasGaussianLaw_eval Z).aemeasurable
  let f : ℝ → ℝ := fun x ↦ |sigmaA + alpha * sigmaA * x|⁻¹
  have hf_meas : Measurable f := by fun_prop
  have hf_comp : f ∘ G Z = stochasticMFP sigmaA alpha G Z := by
    ext ω
    simp [f, stochasticMFP_def, stochasticAbsorption_def]
  have hint_map : Integrable f (gaussianReal 0 v) := by
    rw [← hlaw, integrable_map_measure hf_meas.aestronglyMeasurable hae_G]
    rwa [hf_comp]
  rw [gaussianReal_of_var_ne_zero 0 hv_ne,
    integrable_withDensity_iff (measurable_gaussianPDF 0 v)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hint_map
  have hint_real : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 v x * f x) volume := by
    refine hint_map.congr (ae_of_all _ fun x ↦ ?_)
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x), mul_comm]
  let a : ℝ := -1 / alpha
  have hfac : ∀ x : ℝ, |sigmaA + alpha * sigmaA * x| = |alpha| * |sigmaA| * |x - a| := fun x ↦ by
    have hrew : sigmaA + alpha * sigmaA * x = alpha * sigmaA * (x - a) := by
      simp only [a]
      field_simp [halpha]
      ring
    rw [hrew, abs_mul, abs_mul]
  let M : ℝ := (|a| + 1) ^ 2
  have hM_nonneg : 0 ≤ M := sq_nonneg _
  let gmin : ℝ := (√(2 * π * (v : ℝ)))⁻¹ * Real.exp (-M / (2 * (v : ℝ)))
  have hgmin_pos : 0 < gmin := by positivity
  let c : ℝ := gmin * (|alpha| * |sigmaA|)⁻¹
  have hc_pos : 0 < c := by positivity
  have hpdf_lower : ∀ x : ℝ, |x - a| < 1 → gmin ≤ gaussianPDFReal 0 v x := by
    intro x hx
    have hx_abs : |x| ≤ |a| + 1 := by
      calc
        |x| = |(x - a) + a| := by ring_nf
        _ ≤ |x - a| + |a| := abs_add_le _ _
        _ ≤ 1 + |a| := by linarith
        _ = |a| + 1 := by ring
    have hx_sq : x ^ 2 ≤ M := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    simp only [gaussianPDFReal_def, sub_zero, gmin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.exp_le_exp]
    have h2v : (0 : ℝ) < 2 * (v : ℝ) := by positivity
    exact div_le_div_of_nonneg_right (neg_le_neg hx_sq) h2v.le
  have hIoo_bound : ∀ x ∈ Ioo a (a + 1), c * (x - a)⁻¹ ≤ gaussianPDFReal 0 v x * f x := by
    intro x hx
    have hx1 : a < x := hx.1
    have hx2 : x < a + 1 := hx.2
    have hxa_pos : 0 < x - a := by linarith
    have habs_lt : |x - a| < 1 := by
      rw [abs_of_pos hxa_pos]
      linarith
    have hg : gmin ≤ gaussianPDFReal 0 v x := hpdf_lower x habs_lt
    have hf_eq : f x = (|alpha| * |sigmaA|)⁻¹ * (x - a)⁻¹ := by
      simp only [f, hfac x, abs_of_pos hxa_pos, mul_inv]
    rw [hf_eq]
    calc
      c * (x - a)⁻¹ = gmin * ((|alpha| * |sigmaA|)⁻¹ * (x - a)⁻¹) := by
        simp only [c]; ring
      _ ≤ gaussianPDFReal 0 v x * ((|alpha| * |sigmaA|)⁻¹ * (x - a)⁻¹) :=
        mul_le_mul_of_nonneg_right hg (by positivity)
  have hdom : IntegrableOn (fun x : ℝ ↦ c * (x - a)⁻¹) (Ioo a (a + 1)) volume := by
    have hcont_on : ContinuousOn (fun x : ℝ ↦ c * (x - a)⁻¹) (Ioo a (a + 1)) :=
      continuousOn_const.mul
        (continuousOn_inv₀.comp (continuousOn_id.sub continuousOn_const) fun x hx h0 ↦ by
          have hx1 : a < x := hx.1
          rw [mem_singleton_iff] at h0
          linarith)
    refine Integrable.mono' (hint_real.integrableOn (s := Ioo a (a + 1)))
      (hcont_on.aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx ↦ ?_)
    have hxa_pos : 0 < x - a := by linarith [hx.1]
    rw [Real.norm_of_nonneg (by positivity)]
    exact hIoo_bound x hx
  have hinv_shift : IntegrableOn (fun x : ℝ ↦ (x - a)⁻¹) (Ioo a (a + 1)) volume := by
    have hmul : IntegrableOn (fun x : ℝ ↦ c⁻¹ * (c * (x - a)⁻¹)) (Ioo a (a + 1)) volume :=
      hdom.const_mul c⁻¹
    refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    simp only [c]
    field_simp [hc_pos.ne']
  have hinv_Ioo : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Ioo (0 : ℝ) 1) volume := by
    have hmp : MeasurePreserving (fun y : ℝ ↦ y + a) volume volume :=
      measurePreserving_add_right volume a
    have hcomp :=
      (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight a)).mpr hinv_shift
    have hpre : (fun y : ℝ ↦ y + a) ⁻¹' Ioo a (a + 1) = Ioo (0 : ℝ) 1 := by
      ext y; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun y _ ↦ ?_) measurableSet_Ioo
    simp [Function.comp_apply]
  exact not_integrableOn_Ioo_inv hinv_Ioo

/-- Concrete standing-hypothesis non-vacuity witness for `not_integrable_stochasticMFP`
(`Section 2, Lemma 2.3`, Equations (2.21)–(2.25)): instantiates `IsCenteredGaussianField` on the
explicit Bargmann–Fock random field `bargmannFockField 1 1` with covariance
`gaussianCorrelationKernel 1 1` over `bargmannFockMeasure`, verifies strict positivity of the
diagonal variance `0 < gaussianCorrelationKernel 1 1 0 0`, and concludes
`¬ Integrable (stochasticMFP 1 (1 / 2) (bargmannFockField 1 1) 0) bargmannFockMeasure`. -/
theorem not_integrable_stochasticMFP_bargmannFock_witness :
    IsCenteredGaussianField (bargmannFockField 1 1) (gaussianCorrelationKernel 1 1)
        bargmannFockMeasure ∧
      0 < gaussianCorrelationKernel 1 1 0 0 ∧
      ¬ Integrable (stochasticMFP 1 (1 / 2) (bargmannFockField 1 1) 0) bargmannFockMeasure := by
  have hbf :
      IsCenteredGaussianField (bargmannFockField 1 1) (gaussianCorrelationKernel 1 1)
        bargmannFockMeasure :=
    isCenteredGaussianField_bargmannFock zero_le_one 1
  have hvar : 0 < gaussianCorrelationKernel 1 1 0 0 :=
    gaussianCorrelationKernel_pos one_pos 1 0 0
  exact ⟨hbf, hvar, not_integrable_stochasticMFP hbf hvar one_ne_zero (by norm_num)⟩

/-- **Universal Formalization Note 1b (`Section 2, Lemma 2.3`, Equations (2.23)–(2.25))**:
the corrected even-moment series `∑' k : ℕ, alpha^(2k) * C^k * (2k - 1)‼` diverges for **every**
`alpha ≠ 0` and `0 < C` because its terms do not converge to `0` (`(2k - 1)‼` grows
super-exponentially). -/
theorem not_summable_stochasticMFP_even_series {alpha C : ℝ}
    (halpha : alpha ≠ 0) (hC : 0 < C) :
    ¬ Summable (fun k : ℕ ↦ alpha ^ (2 * k) * C ^ k * ((2 * k - 1 : ℕ)‼ : ℝ)) := by
  intro hsum
  let a : ℕ → ℝ := fun k ↦ alpha ^ (2 * k) * C ^ k * ((2 * k - 1 : ℕ)‼ : ℝ)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by
    have ha2 : 0 < alpha ^ (2 * k) := pow_pos (sq_pos_of_ne_zero halpha) k |>.trans_eq (by
      rw [← pow_mul, mul_comm])
    have hCk : 0 < C ^ k := pow_pos hC k
    have hdf : (0 : ℝ) < ((2 * k - 1 : ℕ)‼ : ℝ) :=
      Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
    exact mul_pos (mul_pos ha2 hCk) hdf
  have hstep : ∀ k : ℕ, a (k + 1) = alpha ^ 2 * C * ((2 * k + 1 : ℕ) : ℝ) * a k := fun k ↦ by
    have hdf_eq : ((2 * (k + 1) - 1 : ℕ)‼ : ℝ) =
        ((2 * k + 1 : ℕ) : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) := by
      cases k with
      | zero => simp
      | succ m =>
        have h1 : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
        have h2 : (2 * (m + 1) - 1) + 2 = 2 * (m + 1) + 1 := by omega
        rw [h1, Nat.doubleFactorial_add_two, h2]
        push_cast
        ring
    simp only [a, hdf_eq]
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, pow_succ]
    ring
  have ha2C : 0 < alpha ^ 2 * C := mul_pos (sq_pos_of_ne_zero halpha) hC
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (alpha ^ 2 * C))
  have hN_ge : 1 ≤ alpha ^ 2 * C * ((2 * N + 1 : ℕ) : ℝ) := by
    have h1 : 1 < alpha ^ 2 * C * (N : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ ha2C).mp hN
    have hN_le : (N : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N ≤ 2 * N + 1)
    nlinarith
  have hmono : ∀ k : ℕ, N ≤ k → a N ≤ a k := by
    intro k hk
    induction k with
    | zero =>
      have hN0 : N = 0 := by omega
      subst hN0
      exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact le_rfl
      · have hk_le : N ≤ k := by omega
        have ih' := ih hk_le
        have hfactor_ge : 1 ≤ alpha ^ 2 * C * ((2 * k + 1 : ℕ) : ℝ) := by
          have hk_cast : ((2 * N + 1 : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * N + 1 ≤ 2 * k + 1)
          nlinarith
        calc
          a N ≤ a k := ih'
          _ = 1 * a k := (one_mul _).symm
          _ ≤ (alpha ^ 2 * C * ((2 * k + 1 : ℕ) : ℝ)) * a k :=
            mul_le_mul_of_nonneg_right hfactor_ge (ha_pos k).le
          _ = a (k + 1) := (hstep k).symm
  have htend : Tendsto a atTop (𝓝 0) := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend (a N) (ha_pos N)
  let M := max N K
  have hdist := hK M (le_max_right N K)
  have hle := hmono M (le_max_left N K)
  rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos M)] at hdist
  linarith

/-- **Formalization Note 1c (`Section 2, Lemma 2.3`, Equation (2.25))**:
for `G(Z) ~ N(0, 1)` (`C = 1`, `Q = 4`), `E[|G(Z)|^4] = 3`, whereas Equation (2.25)'s moment
formula `(1/2) * [C^(Q/2) + (-1)^Q * C^(Q/2)]` evaluates to `1` (omitting the double factorial
`3‼ = 3`). -/
theorem erratum_fourth_moment_ne_sq :
    (∫ x : ℝ, |x| ^ (4 : ℕ) ∂gaussianReal 0 1) = 3 ∧
      (1 / 2 : ℝ) *
        ((1 : ℝ) ^ ((4 : ℝ) / 2) + (-1 : ℝ) ^ (4 : ℕ) * (1 : ℝ) ^ ((4 : ℝ) / 2)) = 1 := by
  refine ⟨?_, by norm_num⟩
  have hmom := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 2
  have hrew : (fun x : ℝ ↦ |x| ^ (4 : ℕ)) = (fun x : ℝ ↦ (x - 0) ^ (2 * 2)) := by
    ext x
    rw [sub_zero, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [hrew, hmom]
  norm_num [Nat.doubleFactorial]

/-- **Formalization Note 1d (`Section 2, Lemma 2.3`, Equation (2.25))**:
for `G(Z) ~ N(0, 1)` (`C = 1`, `Q = 1`), `E[|G(Z)|^1] = √2 / √π > 0`, whereas Equation (2.25)'s
expression `(1/2) * [C^(Q/2) + (-1)^Q * C^(Q/2)]` evaluates to `0` at `Q = 1` (with `C = 1`,
written `(1 : ℝ)` for `C` and `(1 : ℝ) / 2`, `(1 : ℕ)` for `Q / 2`, `Q`). -/
theorem erratum_odd_abs_moment_pos :
    (∫ x : ℝ, |x| ^ (1 : ℕ) ∂gaussianReal 0 1) = √2 / √π ∧
      0 < (∫ x : ℝ, |x| ^ (1 : ℕ) ∂gaussianReal 0 1) ∧
      (1 / 2 : ℝ) *
        ((1 : ℝ) ^ ((1 : ℝ) / 2) + (-1 : ℝ) ^ (1 : ℕ) * (1 : ℝ) ^ ((1 : ℝ) / 2)) = 0 := by
  have habs := TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 1 1
  simp only [sub_zero, NNReal.coe_one, Nat.cast_one] at habs
  have h22 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [h22, Real.Gamma_one, mul_one, ← Real.sqrt_eq_rpow, mul_one] at habs
  refine ⟨habs, ?_, by norm_num⟩
  rw [habs]
  positivity

/-- **Formalization Note 2a (`Abstract` display, `LASERTEXNTNUPDATE.tex:60-63`; `Section 3.1`,
Equation (3.31); `Lemma 3.7`, Equation (3.38); `Theorem 3.8`, Equation (3.42); `Section 3.2`,
Equation (3.43); `Section 3.3`, Equation (3.47))**:
the closed-form expression written with prefactor `1/4` in the exponent (using `ψ_o = I₀` and
`ξ = zeta`) is strictly smaller than the exact expectation `modifiedBeerIntensity` (whose exponent
prefactor is `1/2`) whenever `I₀ > 0`, `sigmaA ≠ 0`, `alpha ≠ 0`, `C > 0`, `zeta > 0`, and
`Z > 0`. -/
theorem erratum_modifiedBeer_prefactor_half_vs_quarter
    {I₀ sigmaA alpha C zeta Z : ℝ}
    (hI₀ : 0 < I₀) (hSigma : sigmaA ≠ 0) (halpha : alpha ≠ 0)
    (hC : 0 < C) (hzeta : 0 < zeta) (hZ : 0 < Z) :
    deterministicBeerIntensity I₀ sigmaA Z *
        Real.exp ((1 / 4 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C * zeta *
          (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
            (√π * Z * TauCeti.Real.erf (Z / zeta) *
              Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta)) <
      modifiedBeerIntensity I₀ sigmaA alpha C zeta Z := by
  have hbracket :
      (1 / 2 : ℝ) * zeta *
        (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
          (√π * Z * TauCeti.Real.erf (Z / zeta) *
            Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta) =
        outerGaussianCorrelationIntegral zeta Z :=
    (outerGaussianCorrelationIntegral_eq_bracketed hzeta.ne' Z).symm
  have hYpos : 0 < outerGaussianCorrelationIntegral zeta Z :=
    outerGaussianCorrelationIntegral_pos hzeta hZ
  have ha2 : 0 < alpha ^ 2 := sq_pos_of_ne_zero halpha
  have hs2 : 0 < sigmaA ^ 2 := sq_pos_of_ne_zero hSigma
  have hexp_lt :
      (1 / 4 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C * zeta *
        (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
          (√π * Z * TauCeti.Real.erf (Z / zeta) *
            Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta) <
      (1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C * zeta *
        (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
          (√π * Z * TauCeti.Real.erf (Z / zeta) *
            Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta) := by
    have hq :
        (1 / 4 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C * zeta *
          (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
            (√π * Z * TauCeti.Real.erf (Z / zeta) *
              Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta) =
          (1 / 2 : ℝ) * (alpha ^ 2 * sigmaA ^ 2 * C * outerGaussianCorrelationIntegral zeta Z) := by
      rw [← hbracket]; ring
    have hh :
        (1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C * zeta *
          (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
            (√π * Z * TauCeti.Real.erf (Z / zeta) *
              Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta) =
          alpha ^ 2 * sigmaA ^ 2 * C * outerGaussianCorrelationIntegral zeta Z := by
      rw [← hbracket]; ring
    rw [hq, hh]
    have hprod_pos : 0 < alpha ^ 2 * sigmaA ^ 2 * C * outerGaussianCorrelationIntegral zeta Z := by
      positivity
    linarith
  rw [modifiedBeerIntensity_def]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp_lt)
    (deterministicBeerIntensity_pos hI₀ sigmaA Z)

/-- **Formalization Note 2b (`Abstract` display, `LASERTEXNTNUPDATE.tex:60-63`; `Section 3.1`,
Equation (3.31); `Theorem 3.8`, Equation (3.42); `Section 3.3`, Equation (3.47))**:
in those displays, an extra factor `C` sits outside the double simplex integral of
`ϕ(z₁, z₂; ξ) = C * exp(-|z₁ - z₂|^2 / ξ^2)` (with `ψ_o = I₀` and `ξ = zeta`), carrying `C^2`
instead of `C`:
1. The literal `C * ∫ z₁ in 0..Z, |∫ z₂ in 0..z₁, ϕ(z₁, z₂; ξ)|` expression with prefactor
   `1/2` evaluates to the closed form with exponent `(1/4) * α^2 * σ_A^2 * C^2 * ξ * [...]`.
2. Whenever `C ≠ 2`, this literal display differs from
   `modifiedBeerIntensity I₀ sigmaA alpha C zeta Z`.
3. Even with the exact `1/2` closed-form prefactor, duplicating `C` into `C^2` differs from
   `modifiedBeerIntensity I₀ sigmaA alpha C zeta Z` whenever `C ≠ 1`. -/
theorem erratum_modifiedBeer_duplicated_C
    {I₀ sigmaA alpha C zeta Z : ℝ}
    (hI₀ : 0 < I₀) (hSigma : sigmaA ≠ 0) (halpha : alpha ≠ 0)
    (hC : 0 < C) (hzeta : 0 < zeta) (hZ : 0 < Z) :
    (deterministicBeerIntensity I₀ sigmaA Z *
        Real.exp ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C *
          ∫ z₁ in (0 : ℝ)..Z, |∫ z₂ in (0 : ℝ)..z₁,
            gaussianCorrelationKernel C zeta z₁ z₂|) =
      deterministicBeerIntensity I₀ sigmaA Z *
        Real.exp ((1 / 4 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C ^ 2 * zeta *
          (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
            (√π * Z * TauCeti.Real.erf (Z / zeta) *
              Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta))) ∧
      (C ≠ 2 →
        deterministicBeerIntensity I₀ sigmaA Z *
          Real.exp ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C *
            ∫ z₁ in (0 : ℝ)..Z, |∫ z₂ in (0 : ℝ)..z₁,
              gaussianCorrelationKernel C zeta z₁ z₂|) ≠
          modifiedBeerIntensity I₀ sigmaA alpha C zeta Z) ∧
      (C ≠ 1 →
        deterministicBeerIntensity I₀ sigmaA Z *
          Real.exp ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C ^ 2 * zeta *
            (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
              (√π * Z * TauCeti.Real.erf (Z / zeta) *
                Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta)) ≠
          modifiedBeerIntensity I₀ sigmaA alpha C zeta Z) := by
  have hbracket :
      (1 / 2 : ℝ) * zeta *
        (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
          (√π * Z * TauCeti.Real.erf (Z / zeta) *
            Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta) =
        outerGaussianCorrelationIntegral zeta Z :=
    (outerGaussianCorrelationIntegral_eq_bracketed hzeta.ne' Z).symm
  have hYpos : 0 < outerGaussianCorrelationIntegral zeta Z :=
    outerGaussianCorrelationIntegral_pos hzeta hZ
  have hdet_pos : 0 < deterministicBeerIntensity I₀ sigmaA Z :=
    deterministicBeerIntensity_pos hI₀ sigmaA Z
  have ha2 : 0 < alpha ^ 2 := sq_pos_of_ne_zero halpha
  have hs2 : 0 < sigmaA ^ 2 := sq_pos_of_ne_zero hSigma
  have hint_eq :
      (∫ z₁ in (0 : ℝ)..Z, |∫ z₂ in (0 : ℝ)..z₁,
          gaussianCorrelationKernel C zeta z₁ z₂|) =
        C * outerGaussianCorrelationIntegral zeta Z := by
    have hnonneg :
        (∫ z₁ in (0 : ℝ)..Z, |∫ z₂ in (0 : ℝ)..z₁,
            gaussianCorrelationKernel C zeta z₁ z₂|) =
          ∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in (0 : ℝ)..z₁,
            gaussianCorrelationKernel C zeta z₁ z₂ := by
      refine intervalIntegral.integral_congr fun z₁ hz₁ ↦ ?_
      rw [uIcc_of_le hZ.le] at hz₁
      exact abs_of_nonneg (intervalIntegral.integral_nonneg hz₁.1 fun z₂ _ ↦
        gaussianCorrelationKernel_nonneg hC.le zeta z₁ z₂)
    have havg_eq :=
      (averagedBeerIntensity_eq_simplex (continuous_gaussianCorrelationKernel C zeta)
        (gaussianCorrelationKernel_comm C zeta) 1 1 1 Z).symm.trans
        (averagedBeerIntensity_gaussianKernel_eq hzeta.ne' 1 1 1 Z)
    rw [modifiedBeerIntensity_def] at havg_eq
    have hexp := Real.exp_injective
      (mul_left_cancel₀ (deterministicBeerIntensity_pos one_pos 1 Z).ne' havg_eq)
    rw [hnonneg]
    calc
      ∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in (0 : ℝ)..z₁, gaussianCorrelationKernel C zeta z₁ z₂
          = 1 ^ 2 * 1 ^ 2 *
              ∫ z₁ in (0 : ℝ)..Z, ∫ z₂ in (0 : ℝ)..z₁, gaussianCorrelationKernel C zeta z₁ z₂ := by
            ring
      _ = (1 / 2 : ℝ) * 1 ^ 2 * 1 ^ 2 * C * zeta *
            (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
              (√π * Z * TauCeti.Real.erf (Z / zeta) *
                Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta) := hexp
      _ = C * ((1 / 2 : ℝ) * zeta *
            (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
              (√π * Z * TauCeti.Real.erf (Z / zeta) *
                Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta)) := by ring
      _ = C * outerGaussianCorrelationIntegral zeta Z := by rw [hbracket]
  have heq :
      deterministicBeerIntensity I₀ sigmaA Z *
          Real.exp ((1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C *
            ∫ z₁ in (0 : ℝ)..Z, |∫ z₂ in (0 : ℝ)..z₁,
              gaussianCorrelationKernel C zeta z₁ z₂|) =
        deterministicBeerIntensity I₀ sigmaA Z *
          Real.exp ((1 / 4 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C ^ 2 * zeta *
            (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
              (√π * Z * TauCeti.Real.erf (Z / zeta) *
                Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta)) := by
    congr 2
    rw [hint_eq]
    calc
      (1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C * (C * outerGaussianCorrelationIntegral zeta Z) =
          (1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C ^ 2 *
            ((1 / 2 : ℝ) * zeta *
              (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
                (√π * Z * TauCeti.Real.erf (Z / zeta) *
                  Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta)) := by
        rw [hbracket]; ring
      _ = (1 / 4 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C ^ 2 * zeta *
            (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
              (√π * Z * TauCeti.Real.erf (Z / zeta) *
                Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta) := by
        ring
  refine ⟨heq, ?_, ?_⟩
  · intro hC2 hfalse
    rw [heq, modifiedBeerIntensity_def] at hfalse
    have hexp := Real.exp_injective (mul_left_cancel₀ hdet_pos.ne' hfalse)
    have hq :
        (1 / 4 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C ^ 2 * zeta *
          (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
            (√π * Z * TauCeti.Real.erf (Z / zeta) *
              Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta) =
          (1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C ^ 2 *
            outerGaussianCorrelationIntegral zeta Z := by
      rw [← hbracket]; ring
    have hh :
        (1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C * zeta *
          (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
            (√π * Z * TauCeti.Real.erf (Z / zeta) *
              Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta) =
          alpha ^ 2 * sigmaA ^ 2 * C * outerGaussianCorrelationIntegral zeta Z := by
      rw [← hbracket]; ring
    rw [hq, hh] at hexp
    have hfac :
        ((1 / 2 : ℝ) * C - 1) *
            (alpha ^ 2 * sigmaA ^ 2 * C * outerGaussianCorrelationIntegral zeta Z) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · apply hC2; linarith
    · exact (mul_pos (mul_pos (mul_pos ha2 hs2) hC) hYpos).ne' h0
  · intro hC1 hfalse
    rw [modifiedBeerIntensity_def] at hfalse
    have hexp := Real.exp_injective (mul_left_cancel₀ hdet_pos.ne' hfalse)
    have h1 :
        (1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C ^ 2 * zeta *
          (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
            (√π * Z * TauCeti.Real.erf (Z / zeta) *
              Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta) =
          alpha ^ 2 * sigmaA ^ 2 * C ^ 2 * outerGaussianCorrelationIntegral zeta Z := by
      rw [← hbracket]; ring
    have h2 :
        (1 / 2 : ℝ) * alpha ^ 2 * sigmaA ^ 2 * C * zeta *
          (Real.exp (-Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) *
            (√π * Z * TauCeti.Real.erf (Z / zeta) *
              Real.exp (Z ^ (2 : ℕ) / zeta ^ (2 : ℕ)) + zeta) - zeta) =
          alpha ^ 2 * sigmaA ^ 2 * C * outerGaussianCorrelationIntegral zeta Z := by
      rw [← hbracket]; ring
    rw [h1, h2] at hexp
    have hfac :
        (C - 1) * (alpha ^ 2 * sigmaA ^ 2 * C * outerGaussianCorrelationIntegral zeta Z) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · apply hC1; linarith
    · exact (mul_pos (mul_pos (mul_pos ha2 hs2) hC) hYpos).ne' h0

end Papers.arxiv_2301_12752
