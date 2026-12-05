module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Drent, Melvin Drent, Joachim Arts,
   "Condition-Based Production for Stochastically Deteriorating Systems: Optimal Policies and
   Learning", arXiv:2308.07507, https://arxiv.org/abs/2308.07507. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2308_07507.BangBangAndMaintenance
public import TauCeti.Probability.Distributions.Gamma.Poisson

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Bayesian Base-Rate Learning, Certainty-Equivalent Control, Multi-System HJB, and Discretization

Formalization of Gamma–Poisson Bayesian base-rate learning under general production effort,
certainty-equivalent (CE) phase policies and bang-bang regime invariance, the $N$-system
joint-demand HJB equation and its $N = 1$ reduction, and global $O(\Delta t)$ convergence of
forward-Euler finite-difference dynamic programming.

## Main declarations

- **Bayesian base-rate learning**:
  - `Papers.arxiv_2308_07507.cumulativeEffort`,
  - `Papers.arxiv_2308_07507.bayesUnnormalizedDensity`,
  - `Papers.arxiv_2308_07507.bayesPosteriorMeasure`,
  - `Papers.arxiv_2308_07507.bayesUnnormalizedDensity_eq`,
  - `Papers.arxiv_2308_07507.lintegral_bayesUnnormalizedDensity`,
  - `Papers.arxiv_2308_07507.bayesPosteriorMeasure_eq_gammaMeasure`,
  - `Papers.arxiv_2308_07507.gammaPoissonMarginal_eq_negativeBinomial`,
  - `Papers.arxiv_2308_07507.bayesPosteriorMean`,
  - `Papers.arxiv_2308_07507.bayesPosteriorMean_monotone_y`,
  - `Papers.arxiv_2308_07507.bayesPosteriorMean_antitoneOn_effort`.
- **Certainty-equivalent policies and robustness**:
  - `Papers.arxiv_2308_07507.ceEpoch`,
  - `Papers.arxiv_2308_07507.ceRateEstimate`,
  - `Papers.arxiv_2308_07507.cePhasePolicy`,
  - `Papers.arxiv_2308_07507.cePiecewisePolicy`,
  - `Papers.arxiv_2308_07507.cePiecewisePolicy_apply_of_mem_epoch`,
  - `Papers.arxiv_2308_07507.isAdmissibleFeedback_cePiecewisePolicy`,
  - `Papers.arxiv_2308_07507.ceBangBangPhasePolicy`,
  - `Papers.arxiv_2308_07507.isBangBangPolicy_ceBangBangPhasePolicy`,
  - `Papers.arxiv_2308_07507.bangbang_regime_independent_of_lam`.
- **Multi-system HJB extension**:
  - `Papers.arxiv_2308_07507.MultiSystemParams`,
  - `Papers.arxiv_2308_07507.IsMultiSystemAssumptions`,
  - `Papers.arxiv_2308_07507.multiDemandRevenue`,
  - `Papers.arxiv_2308_07507.multiHjbStage`, `Papers.arxiv_2308_07507.multiHjbHam`,
  - `Papers.arxiv_2308_07507.multiHjbField`,
  - `Papers.arxiv_2308_07507.lipschitzWith_multiHjbField`,
  - `Papers.arxiv_2308_07507.multiHjbVec`, `Papers.arxiv_2308_07507.multiHjbValue`,
  - `Papers.arxiv_2308_07507.hasDerivAt_multiHjbValue`,
  - `Papers.arxiv_2308_07507.multiHjbValue_toMulti_eq_hjbValue`.
- **Finite-difference Euler DP convergence**:
  - `Papers.arxiv_2308_07507.hjbEulerStep`, `Papers.arxiv_2308_07507.eulerHjbVec`,
  - `Papers.arxiv_2308_07507.dist_eulerHjbVec_sub_hjbVec_le`,
  - `Papers.arxiv_2308_07507.dist_eulerHjbVec_sub_hjbVec_gronwall`.

## Source correspondence

- `\label{sec:heterogenous}`, and `\label{appendixProcedure}` in `settings.tex`
  (lines 713–838, 1221–1299).

## Formalization Notes

- Appendix B (`settings.tex` line 1237) writes $n$ for the upper index limit $N$ in equation
  `\eqref{eq:objectiveMultiple}`, and uses the linear surplus/shortfall revenue
  $r(\mathbf{s}) = b (\sum_{i=1}^N s_i - D)^+ - p (D - \sum_{i=1}^N s_i)^+$ inside
  `\eqref{HJBMultiple}` (which is formulated for continuous increasing
  $r : [0,\bar{s}]^N \to \mathbb{R}$).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2308_07507

section BayesianLearning

/-- Cumulative deterioration-weighted production effort $\int_0^t f(s_u)\,du$ over $[0, t]$
under a production rate trajectory `s : ℝ → ℝ`. -/
noncomputable def cumulativeEffort (f s : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, f (s u)

theorem cumulativeEffort_def (f s : ℝ → ℝ) (t : ℝ) :
    cumulativeEffort f s t = ∫ u in (0 : ℝ)..t, f (s u) := rfl

/-- Nonnegativity of `cumulativeEffort` for nonnegative `f ∘ s` and `t ≥ 0`. -/
theorem cumulativeEffort_nonneg {f s : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : ∀ u, 0 ≤ f (s u)) :
    0 ≤ cumulativeEffort f s t :=
  intervalIntegral.integral_nonneg ht fun u _ ↦ hf u

/-- Monotonicity of `cumulativeEffort` in the horizon `t` for nonnegative `f ∘ s`. -/
theorem cumulativeEffort_mono_t {f s : ℝ → ℝ}
    (hf_int : ∀ a b, IntervalIntegrable (f ∘ s) volume a b)
    (hf_nn : ∀ u, 0 ≤ f (s u)) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    cumulativeEffort f s t₁ ≤ cumulativeEffort f s t₂ := by
  have hdiff : cumulativeEffort f s t₂ - cumulativeEffort f s t₁ = ∫ u in t₁..t₂, f (s u) := by
    rw [cumulativeEffort_def, cumulativeEffort_def]
    exact intervalIntegral.integral_interval_sub_left (hf_int 0 t₂) (hf_int 0 t₁)
  have hnn : 0 ≤ ∫ u in t₁..t₂, f (s u) := intervalIntegral.integral_nonneg ht fun u _ ↦ hf_nn u
  linarith

/-- Unnormalized Bayes posterior density combining a Poisson likelihood at count `y : ℕ`
with mean `λ * S` and a `gammaPDFReal α₀ β₀ λ` prior. -/
noncomputable def bayesUnnormalizedDensity (α₀ β₀ S : ℝ) (y : ℕ) (lam : ℝ) : ℝ :=
  if 0 ≤ lam then
    (Real.exp (-(lam * S)) * (lam * S) ^ y / (y.factorial : ℝ)) *
      ProbabilityTheory.gammaPDFReal α₀ β₀ lam
  else 0

theorem bayesUnnormalizedDensity_def (α₀ β₀ S : ℝ) (y : ℕ) (lam : ℝ) :
    bayesUnnormalizedDensity α₀ β₀ S y lam =
      if 0 ≤ lam then
        (Real.exp (-(lam * S)) * (lam * S) ^ y / (y.factorial : ℝ)) *
          ProbabilityTheory.gammaPDFReal α₀ β₀ lam
      else 0 := rfl

/-- Nonnegativity of `bayesUnnormalizedDensity` for positive Gamma prior parameters. -/
theorem bayesUnnormalizedDensity_nonneg {α₀ β₀ S : ℝ} (hα : 0 < α₀) (hβ : 0 < β₀) (hS : 0 ≤ S)
    (y : ℕ) (lam : ℝ) :
    0 ≤ bayesUnnormalizedDensity α₀ β₀ S y lam := by
  rw [bayesUnnormalizedDensity_def]
  split_ifs with hlam
  · have h1 : 0 ≤ Real.exp (-(lam * S)) * (lam * S) ^ y / (y.factorial : ℝ) :=
      div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (mul_nonneg hlam hS) _))
        (Nat.cast_nonneg _)
    exact mul_nonneg h1 (ProbabilityTheory.gammaPDFReal_nonneg hα hβ lam)
  · exact le_rfl

/-- Exact algebraic factorization of the Poisson likelihood times Gamma prior into a marginal
normalizing constant times the shifted Gamma kernel `x ^ (α₀ + y - 1) * exp (-((β₀ + S) * x))`.
-/
theorem bayesUnnormalizedDensity_eq (α₀ β₀ S : ℝ) (y : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    bayesUnnormalizedDensity α₀ β₀ S y lam =
      (β₀ ^ α₀ * S ^ y / (Real.Gamma α₀ * (y.factorial : ℝ))) *
        (lam ^ (α₀ + (y : ℝ) - 1) * Real.exp (-((β₀ + S) * lam))) := by
  rw [bayesUnnormalizedDensity_def, ite_eq_left hlam,
    TauCeti.Probability.gammaPDFReal_of_nonneg hlam]
  have h1 := Real.gammaKernel_mul_prod_exp_mul_pow_div_factorial β₀ α₀
    (fun _ : Unit ↦ S) (fun _ : Unit ↦ y) lam
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_unit, pow_one,
    Finset.sum_const, nsmul_eq_mul, Nat.cast_one, one_mul] at h1
  calc (Real.exp (-(lam * S)) * (lam * S) ^ y / (y.factorial : ℝ)) *
        (β₀ ^ α₀ / Real.Gamma α₀ * lam ^ (α₀ - 1) * Real.exp (-(β₀ * lam)))
    _ = β₀ ^ α₀ / Real.Gamma α₀ * lam ^ (α₀ - 1) * Real.exp (-(β₀ * lam)) *
          (Real.exp (-(S * lam)) * (S * lam) ^ y / (y.factorial : ℝ)) := by
          rw [mul_comm lam S]; ring
    _ = (β₀ ^ α₀ / Real.Gamma α₀ * S ^ y / (y.factorial : ℝ)) *
          (lam ^ (α₀ + (y : ℝ) - 1) * Real.exp (-((β₀ + S) * lam))) := h1
    _ = _ := by ring

/-- Exact proportionality of `bayesUnnormalizedDensity α₀ β₀ S y` to the updated Gamma density
`gammaPDFReal (α₀ + y) (β₀ + S)` on `ℝ`. -/
theorem bayesUnnormalizedDensity_eq_const_mul_gammaPDFReal {α₀ β₀ S : ℝ} (hα : 0 < α₀)
    (hβ : 0 < β₀) (hS : 0 ≤ S) (y : ℕ) (lam : ℝ) :
    bayesUnnormalizedDensity α₀ β₀ S y lam =
      (β₀ ^ α₀ * S ^ y * Real.Gamma (α₀ + y) /
          (Real.Gamma α₀ * (y.factorial : ℝ) * (β₀ + S) ^ (α₀ + (y : ℝ)))) *
        ProbabilityTheory.gammaPDFReal (α₀ + y) (β₀ + S) lam := by
  by_cases hlam : 0 ≤ lam
  · rw [bayesUnnormalizedDensity_eq α₀ β₀ S y hlam,
      TauCeti.Probability.gammaPDFReal_of_nonneg hlam]
    have hGa : Real.Gamma α₀ ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hGay : Real.Gamma (α₀ + y) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hBS : (β₀ + S) ^ (α₀ + (y : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hfac : ((y.factorial : ℝ)) ≠ 0 := by positivity
    field_simp
  · rw [bayesUnnormalizedDensity_def, ite_eq_right hlam,
      ProbabilityTheory.gammaPDFReal, ite_eq_right hlam, mul_zero]

/-- Normalized Bayes posterior probability measure given prior `Gamma(α₀, β₀)`, observed
deterioration count `y : ℕ`, and cumulative effort `S = ∫ u in 0..t, f(s u)`. -/
noncomputable def bayesPosteriorMeasure (α₀ β₀ S : ℝ) (y : ℕ) : Measure ℝ :=
  let Z := ∫⁻ lam, ENNReal.ofReal (bayesUnnormalizedDensity α₀ β₀ S y lam)
  Z⁻¹ • volume.withDensity (fun lam ↦ ENNReal.ofReal (bayesUnnormalizedDensity α₀ β₀ S y lam))

theorem bayesPosteriorMeasure_def (α₀ β₀ S : ℝ) (y : ℕ) :
    bayesPosteriorMeasure α₀ β₀ S y =
      (∫⁻ lam, ENNReal.ofReal (bayesUnnormalizedDensity α₀ β₀ S y lam))⁻¹ •
        volume.withDensity
          (fun lam ↦ ENNReal.ofReal (bayesUnnormalizedDensity α₀ β₀ S y lam)) := rfl

/-- Marginal normalizing constant (Negative Binomial predictive mass) of the Gamma-Poisson
update. -/
theorem lintegral_bayesUnnormalizedDensity {α₀ β₀ S : ℝ} (hα : 0 < α₀) (hβ : 0 < β₀)
    (hS : 0 ≤ S) (y : ℕ) :
    ∫⁻ lam, ENNReal.ofReal (bayesUnnormalizedDensity α₀ β₀ S y lam) =
      ENNReal.ofReal (β₀ ^ α₀ * S ^ y * Real.Gamma (α₀ + y) /
        (Real.Gamma α₀ * (y.factorial : ℝ) * (β₀ + S) ^ (α₀ + (y : ℝ)))) := by
  let Z : ℝ := β₀ ^ α₀ * S ^ y * Real.Gamma (α₀ + y) /
    (Real.Gamma α₀ * (y.factorial : ℝ) * (β₀ + S) ^ (α₀ + (y : ℝ)))
  have hZ : 0 ≤ Z := by
    have hGa : 0 < Real.Gamma α₀ := Real.Gamma_pos_of_pos hα
    have hGay : 0 < Real.Gamma (α₀ + y) := Real.Gamma_pos_of_pos (by positivity)
    have hBS : 0 < (β₀ + S) ^ (α₀ + (y : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hcongr : (fun lam ↦ ENNReal.ofReal (bayesUnnormalizedDensity α₀ β₀ S y lam)) =
      fun lam ↦ ENNReal.ofReal Z *
        ENNReal.ofReal (ProbabilityTheory.gammaPDFReal (α₀ + y) (β₀ + S) lam) := by
    ext lam
    rw [bayesUnnormalizedDensity_eq_const_mul_gammaPDFReal hα hβ hS y lam,
      ENNReal.ofReal_mul hZ]
  have h1 : ∫⁻ lam, ENNReal.ofReal (ProbabilityTheory.gammaPDFReal (α₀ + y) (β₀ + S) lam) = 1 :=
    ProbabilityTheory.lintegral_gammaPDF_eq_one (by positivity) (by positivity)
  rw [hcongr, lintegral_const_mul _
      (ProbabilityTheory.measurable_gammaPDFReal (α₀ + y) (β₀ + S)).ennreal_ofReal, h1, mul_one]

/-- Conjugacy theorem: normalizing the `Poisson(λ S)` likelihood times `Gamma(α₀, β₀)` prior gives
`gammaMeasure (α₀ + y) (β₀ + S)` whenever `S > 0` or `y = 0`. -/
theorem bayesPosteriorMeasure_eq_gammaMeasure {α₀ β₀ S : ℝ} (hα : 0 < α₀) (hβ : 0 < β₀)
    (hS : 0 ≤ S) {y : ℕ} (hpos : 0 < S ∨ y = 0) :
    bayesPosteriorMeasure α₀ β₀ S y =
      ProbabilityTheory.gammaMeasure (α₀ + y) (β₀ + S) := by
  let Z : ℝ := β₀ ^ α₀ * S ^ y * Real.Gamma (α₀ + y) /
    (Real.Gamma α₀ * (y.factorial : ℝ) * (β₀ + S) ^ (α₀ + (y : ℝ)))
  have hZ_pos : 0 < Z := by
    have hGa : 0 < Real.Gamma α₀ := Real.Gamma_pos_of_pos hα
    have hGay : 0 < Real.Gamma (α₀ + y) := Real.Gamma_pos_of_pos (by positivity)
    have hBS : 0 < (β₀ + S) ^ (α₀ + (y : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    rcases hpos with hS_pos | rfl
    · positivity
    · dsimp only [Z]
      norm_num
      positivity
  have hlint := lintegral_bayesUnnormalizedDensity hα hβ hS y
  have hmeas_g : Measurable (fun lam ↦ ENNReal.ofReal (ProbabilityTheory.gammaPDFReal (α₀ + y)
      (β₀ + S) lam)) :=
    (ProbabilityTheory.measurable_gammaPDFReal (α₀ + y) (β₀ + S)).ennreal_ofReal
  have hcongr : (fun lam ↦ ENNReal.ofReal (bayesUnnormalizedDensity α₀ β₀ S y lam)) =
      ENNReal.ofReal Z •
        fun lam ↦ ENNReal.ofReal (ProbabilityTheory.gammaPDFReal (α₀ + y) (β₀ + S) lam) := by
    ext lam
    rw [bayesUnnormalizedDensity_eq_const_mul_gammaPDFReal hα hβ hS y lam,
      ENNReal.ofReal_mul hZ_pos.le, Pi.smul_apply, smul_eq_mul]
  rw [bayesPosteriorMeasure_def, hlint, hcongr, withDensity_smul _ hmeas_g, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ_pos).ne' ENNReal.ofReal_ne_top, one_smul]
  exact (TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal (α₀ + y) (β₀ + S)).symm

/-- Marginal predictive distribution of Poisson count under `Λ ~ Gamma(α₀, β₀)` and cumulative
effort `S`: Negative Binomial `(α₀, β₀ / (β₀ + S))`. -/
theorem gammaPoissonMarginal_eq_negativeBinomial {α₀ β₀ S : ℝ} (hα : 0 < α₀) (hβ : 0 < β₀)
    (hS : 0 ≤ S) :
    (ProbabilityTheory.gammaMeasure α₀ β₀).bind
        (fun lam ↦ poissonMeasure (S.toNNReal * lam.toNNReal)) =
      TauCeti.Probability.negativeBinomialMeasure α₀ (β₀ / (β₀ + S)) :=
  TauCeti.Probability.bind_gammaMeasure_poissonMeasure_mul_toNNReal hα hβ S.toNNReal |>.trans
    (by rw [Real.coe_toNNReal S hS])

/-- Posterior mean `(α₀ + y) / (β₀ + S)` of `bayesPosteriorMeasure α₀ β₀ S y`. -/
noncomputable def bayesPosteriorMean (α₀ β₀ S : ℝ) (y : ℕ) : ℝ :=
  (α₀ + y) / (β₀ + S)

theorem bayesPosteriorMean_def (α₀ β₀ S : ℝ) (y : ℕ) :
    bayesPosteriorMean α₀ β₀ S y = (α₀ + y) / (β₀ + S) := rfl

/-- The expectation of `id` under `bayesPosteriorMeasure α₀ β₀ S y` equals
`bayesPosteriorMean α₀ β₀ S y`. -/
theorem integral_id_bayesPosteriorMeasure {α₀ β₀ S : ℝ} (hα : 0 < α₀) (hβ : 0 < β₀)
    (hS : 0 ≤ S) {y : ℕ} (hpos : 0 < S ∨ y = 0) :
    ∫ lam, lam ∂(bayesPosteriorMeasure α₀ β₀ S y) = bayesPosteriorMean α₀ β₀ S y := by
  rw [bayesPosteriorMeasure_eq_gammaMeasure hα hβ hS hpos,
    TauCeti.Probability.integral_id_gammaMeasure (by positivity) (by positivity),
    bayesPosteriorMean_def]

/-- Monotonicity of `bayesPosteriorMean` in the observed deterioration count `y`. -/
theorem bayesPosteriorMean_monotone_y {α₀ β₀ S : ℝ} (hβ : 0 < β₀) (hS : 0 ≤ S) :
    Monotone (bayesPosteriorMean α₀ β₀ S) := by
  intro y₁ y₂ hy
  dsimp only [bayesPosteriorMean]
  gcongr

/-- Antitonicity of `bayesPosteriorMean` in the cumulative production effort `S ≥ 0`. -/
theorem bayesPosteriorMean_antitoneOn_effort {α₀ β₀ : ℝ} (hα : 0 < α₀) (hβ : 0 < β₀) (y : ℕ) :
    AntitoneOn (fun S ↦ bayesPosteriorMean α₀ β₀ S y) (Ici 0) := by
  intro S₁ hS₁ S₂ _ hS
  change (α₀ + y) / (β₀ + S₂) ≤ (α₀ + y) / (β₀ + S₁)
  have h1 : 0 < β₀ + S₁ := add_pos_of_pos_of_nonneg hβ hS₁
  have hnum : 0 ≤ α₀ + (y : ℝ) := by positivity
  exact div_le_div_of_nonneg_left hnum h1 (by linarith)

end BayesianLearning

section CertaintyEquivalentPolicy

/-- Re-optimization epoch `t_k = k * T / (N_opt + 1)` for `k ≤ N_opt + 1` in the
certainty-equivalent (CE) policy. -/
noncomputable def ceEpoch (T : ℝ) (Nopt k : ℕ) : ℝ :=
  (k : ℝ) * T / ((Nopt : ℝ) + 1)

theorem ceEpoch_def (T : ℝ) (Nopt k : ℕ) :
    ceEpoch T Nopt k = (k : ℝ) * T / ((Nopt : ℝ) + 1) := rfl

/-- Initial re-optimization epoch `ceEpoch T Nopt 0 = 0`. -/
theorem ceEpoch_zero (T : ℝ) (Nopt : ℕ) : ceEpoch T Nopt 0 = 0 := by
  simp [ceEpoch]

/-- Terminal re-optimization epoch `ceEpoch T Nopt (Nopt + 1) = T`. -/
theorem ceEpoch_top (T : ℝ) (Nopt : ℕ) : ceEpoch T Nopt (Nopt + 1) = T := by
  have hden : ((Nopt : ℝ) + 1) ≠ 0 := by positivity
  rw [ceEpoch_def, Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ hden]

/-- Monotonicity of `ceEpoch T Nopt` in the epoch index for `T ≥ 0`. -/
theorem ceEpoch_monotone {T : ℝ} (hT : 0 ≤ T) (Nopt : ℕ) : Monotone (ceEpoch T Nopt) := by
  intro k₁ k₂ hk
  dsimp only [ceEpoch]
  gcongr

/-- Certainty-equivalent base-rate estimate `\hat{\lambda} = (α₀ + y) / (β₀ + S)` computed at a
re-optimization epoch from observed deterioration `y : ℕ` and cumulative effort `S`. -/
noncomputable def ceRateEstimate (α₀ β₀ S : ℝ) (y : ℕ) : ℝ :=
  bayesPosteriorMean α₀ β₀ S y

/-- Identification of `ceRateEstimate` with `bayesPosteriorMean`. -/
theorem ceRateEstimate_eq_bayesPosteriorMean (α₀ β₀ S : ℝ) (y : ℕ) :
    ceRateEstimate α₀ β₀ S y = bayesPosteriorMean α₀ β₀ S y := rfl

/-- Within any CE phase where the frozen estimate is `ceRateEstimate`, the CE phase policy
prescribes `optFeedbackMax P hA (ceRateEstimate α₀ β₀ S y)`. -/
noncomputable def cePhasePolicy (P : SystemParams) (hA : IsAssumptionOne P)
    (α₀ β₀ S : ℝ) (y : ℕ) : FeedbackPolicy P.xi :=
  optFeedbackMax P hA (ceRateEstimate α₀ β₀ S y)

theorem cePhasePolicy_def (P : SystemParams) (hA : IsAssumptionOne P) (α₀ β₀ S : ℝ) (y : ℕ) :
    cePhasePolicy P hA α₀ β₀ S y = optFeedbackMax P hA (ceRateEstimate α₀ β₀ S y) := rfl

/-- Admissibility of every single-phase CE policy `cePhasePolicy`. -/
theorem isAdmissibleFeedback_cePhasePolicy (P : SystemParams) (hA : IsAssumptionOne P)
    (α₀ β₀ S : ℝ) (y : ℕ) :
    IsAdmissibleFeedback P (cePhasePolicy P hA α₀ β₀ S y) :=
  isAdmissibleFeedback_optFeedbackMax P hA _

/-- Piecewise CE feedback policy over a partitioned horizon `[0, T]` with phase estimates
`lamHat : ℕ → ℝ` indexed by phase `k` (`ceEpoch T Nopt k ≤ elapsed < ceEpoch T Nopt (k + 1)`). -/
noncomputable def cePiecewisePolicy (P : SystemParams) (hA : IsAssumptionOne P)
    (T : ℝ) (Nopt : ℕ) (lamHat : ℕ → ℝ) : FeedbackPolicy P.xi :=
  fun x rem ↦
    let elapsed := T - rem
    let k := min Nopt (Nat.floor (elapsed * ((Nopt : ℝ) + 1) / T))
    optFeedbackMax P hA (lamHat k) x rem

theorem cePiecewisePolicy_def (P : SystemParams) (hA : IsAssumptionOne P)
    (T : ℝ) (Nopt : ℕ) (lamHat : ℕ → ℝ) (x : Fin (P.xi + 1)) (rem : ℝ) :
    cePiecewisePolicy P hA T Nopt lamHat x rem =
      optFeedbackMax P hA
        (lamHat (min Nopt (Nat.floor ((T - rem) * ((Nopt : ℝ) + 1) / T)))) x rem := rfl

/-- Within phase `k ≤ Nopt`, `cePiecewisePolicy` agrees with `optFeedbackMax P hA (lamHat k)`. -/
theorem cePiecewisePolicy_apply_of_mem_epoch (P : SystemParams) (hA : IsAssumptionOne P)
    {T : ℝ} (hT : 0 < T) (Nopt : ℕ) (lamHat : ℕ → ℝ) {k : ℕ} (hk : k ≤ Nopt)
    (x : Fin (P.xi + 1)) {rem : ℝ}
    (h1 : ceEpoch T Nopt k ≤ T - rem) (h2 : T - rem < ceEpoch T Nopt (k + 1)) :
    cePiecewisePolicy P hA T Nopt lamHat x rem = optFeedbackMax P hA (lamHat k) x rem := by
  rw [cePiecewisePolicy_def]
  have hden : (0 : ℝ) < (Nopt : ℝ) + 1 := by positivity
  have hk_le : (k : ℝ) ≤ (T - rem) * ((Nopt : ℝ) + 1) / T := by
    rw [ceEpoch_def] at h1
    rw [le_div_iff₀ hT]
    exact (div_le_iff₀ hden).mp h1
  have hk_lt : (T - rem) * ((Nopt : ℝ) + 1) / T < (k : ℝ) + 1 := by
    rw [ceEpoch_def, Nat.cast_add, Nat.cast_one] at h2
    rw [div_lt_iff₀ hT]
    exact (lt_div_iff₀ hden).mp h2
  have hk_nn : 0 ≤ (T - rem) * ((Nopt : ℝ) + 1) / T := (Nat.cast_nonneg k).trans hk_le
  have hfl : Nat.floor ((T - rem) * ((Nopt : ℝ) + 1) / T) = k :=
    (Nat.floor_eq_iff hk_nn).mpr ⟨hk_le, hk_lt⟩
  rw [hfl, Nat.min_eq_right hk]

/-- Admissibility (measurability, box bounds, and failure shutdown) of `cePiecewisePolicy`. -/
theorem isAdmissibleFeedback_cePiecewisePolicy (P : SystemParams) (hA : IsAssumptionOne P)
    (T : ℝ) (Nopt : ℕ) (lamHat : ℕ → ℝ) :
    IsAdmissibleFeedback P (cePiecewisePolicy P hA T Nopt lamHat) := by
  refine ⟨fun x U hU ↦ ?_, fun x rem ↦ optRateMax_mem_Icc P hA _ x.val rem, fun rem ↦ ?_⟩
  · let kFun : ℝ → ℕ := fun rem ↦ min Nopt (Nat.floor ((T - rem) * ((Nopt : ℝ) + 1) / T))
    have hk_meas : Measurable kFun :=
      (measurable_of_countable (min Nopt)).comp
        (Nat.measurable_floor.comp
          (((measurable_const.sub measurable_id).mul measurable_const).div_const T))
    have heq : (fun rem ↦ cePiecewisePolicy P hA T Nopt lamHat x rem) ⁻¹' U =
        ⋃ k ∈ Finset.range (Nopt + 1),
          (kFun ⁻¹' {k}) ∩ ((fun rem ↦ optFeedbackMax P hA (lamHat k) x rem) ⁻¹' U) := by
      ext rem
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff,
        Set.mem_singleton_iff, exists_prop]
      constructor
      · intro hmem
        refine ⟨kFun rem, Nat.lt_succ_of_le (min_le_left _ _), rfl, ?_⟩
        simpa only [cePiecewisePolicy_def] using hmem
      · rintro ⟨k, _, rfl, hmem⟩
        simpa only [cePiecewisePolicy_def] using hmem
    rw [heq]
    refine Finset.measurableSet_biUnion (Finset.range (Nopt + 1)) fun k _ ↦ ?_
    exact (hk_meas (measurableSet_singleton k)).inter
      ((isAdmissibleFeedback_optFeedbackMax P hA (lamHat k)).1 x hU)
  · exact (isAdmissibleFeedback_optFeedbackMax P hA _).2.2 rem

/-- Bang-bang phase policy evaluated at the certainty-equivalent base-rate estimate. -/
noncomputable def ceBangBangPhasePolicy (P : SystemParams) (hA : IsAssumptionOne P)
    (α₀ β₀ S : ℝ) (y : ℕ) : FeedbackPolicy P.xi :=
  bangbangFeedbackPolicy P hA (ceRateEstimate α₀ β₀ S y)

theorem ceBangBangPhasePolicy_def (P : SystemParams) (hA : IsAssumptionOne P)
    (α₀ β₀ S : ℝ) (y : ℕ) :
    ceBangBangPhasePolicy P hA α₀ β₀ S y =
      bangbangFeedbackPolicy P hA (ceRateEstimate α₀ β₀ S y) := rfl

/-- `ceBangBangPhasePolicy` always takes values in `{0, P.sBar}`. -/
theorem isBangBangPolicy_ceBangBangPhasePolicy (P : SystemParams) (hA : IsAssumptionOne P)
    (α₀ β₀ S : ℝ) (y : ℕ) :
    IsBangBangPolicy P (ceBangBangPhasePolicy P hA α₀ β₀ S y) :=
  isBangBangPolicy_bangbangFeedbackPolicy P hA _

/-- Base-rate invariance of the bang-bang optimality criterion: when `r 0 = 0`, `f sBar > 0`, and
`r s * f sBar ≤ r sBar * f s` on `(0, sBar)`, both `bangbangFeedbackPolicy P hA lamTrue` and every
certainty-equivalent phase policy `ceBangBangPhasePolicy P hA α₀ β₀ S y` are bang-bang and achieve
the exact HJB value at their respective base rates. -/
theorem bangbang_regime_independent_of_lam {P : SystemParams} (hA : IsAssumptionOne P)
    (hr0 : P.r 0 = 0) (hf_pos : 0 < P.f P.sBar)
    (hratio : ∀ s ∈ Ioo 0 P.sBar, P.r s * P.f P.sBar ≤ P.r P.sBar * P.f s)
    {lamTrue α₀ β₀ S T : ℝ} (hlamTrue : 0 ≤ lamTrue) (hα : 0 < α₀) (hβ : 0 < β₀)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (y : ℕ) (x₀ : Fin (P.xi + 1)) :
    IsBangBangPolicy P (bangbangFeedbackPolicy P hA lamTrue) ∧
      IsBangBangPolicy P (ceBangBangPhasePolicy P hA α₀ β₀ S y) ∧
      feedbackProfit P lamTrue (bangbangFeedbackPolicy P hA lamTrue) x₀ T =
        hjbValue P hA lamTrue x₀.val T ∧
      feedbackProfit P (ceRateEstimate α₀ β₀ S y)
          (ceBangBangPhasePolicy P hA α₀ β₀ S y) x₀ T =
        hjbValue P hA (ceRateEstimate α₀ β₀ S y) x₀.val T := by
  have hlamCE : 0 ≤ ceRateEstimate α₀ β₀ S y := by
    rw [ceRateEstimate_eq_bayesPosteriorMean, bayesPosteriorMean_def]
    positivity
  exact ⟨isBangBangPolicy_bangbangFeedbackPolicy P hA lamTrue,
    isBangBangPolicy_ceBangBangPhasePolicy P hA α₀ β₀ S y,
    feedbackProfit_bangbangFeedbackPolicy hA hr0 hf_pos hratio hlamTrue x₀ hT,
    feedbackProfit_bangbangFeedbackPolicy hA hr0 hf_pos hratio hlamCE x₀ hT⟩

end CertaintyEquivalentPolicy

section MultiSystemExtension

/-- Parameters of the `N`-system extension: shared threshold `xi`, maximum rate `sBar`,
heterogeneous deterioration functions `f : Fin N → ℝ → ℝ`, joint revenue function
`r : (Fin N → ℝ) → ℝ`, and maintenance cost function `cm : ℕ → ℝ`. -/
@[ext]
structure MultiSystemParams where
  /-- Number of parallel production systems $N$. -/
  N : ℕ
  /-- Common failure threshold $\xi \in \mathbb{N}$. -/
  xi : ℕ
  /-- Common maximum production rate $\bar{s} > 0$. -/
  sBar : ℝ
  /-- Individual deterioration rate multipliers $f_i : [0, \bar{s}] \to \mathbb{R}_+$. -/
  f : Fin N → ℝ → ℝ
  /-- Joint revenue function $r : [0, \bar{s}]^N \to \mathbb{R}$. -/
  r : (Fin N → ℝ) → ℝ
  /-- Scheduled maintenance cost $c_m : \{0, \dots, \xi\} \to \mathbb{R}_+$ per unit. -/
  cm : ℕ → ℝ

/-- Standing regularity assumptions for `MultiSystemParams`: `0 < sBar`, each `f i` is continuous
and monotone on `[0, sBar]` with `f i 0 = 0`, and `r` is continuous on the product hypercube
`∀ i, s i ∈ [0, sBar]`. -/
def IsMultiSystemAssumptions (M : MultiSystemParams) : Prop :=
  0 < M.sBar ∧
    (∀ i, ContinuousOn (M.f i) (Icc 0 M.sBar)) ∧
    (∀ i, MonotoneOn (M.f i) (Icc 0 M.sBar)) ∧
    (∀ i, M.f i 0 = 0) ∧
    ContinuousOn M.r (Set.pi Set.univ fun _ ↦ Icc 0 M.sBar)

theorem isMultiSystemAssumptions_def (M : MultiSystemParams) :
    IsMultiSystemAssumptions M ↔
      0 < M.sBar ∧ (∀ i, ContinuousOn (M.f i) (Icc 0 M.sBar)) ∧
        (∀ i, MonotoneOn (M.f i) (Icc 0 M.sBar)) ∧ (∀ i, M.f i 0 = 0) ∧
        ContinuousOn M.r (Set.pi Set.univ fun _ ↦ Icc 0 M.sBar) := Iff.rfl

/-- Multi-system joint demand revenue `r(s) = b * (∑ i, s_i - D)^+ - p * (D - ∑ i, s_i)^+`. -/
def multiDemandRevenue (N : ℕ) (b p D : ℝ) (s : Fin N → ℝ) : ℝ :=
  b * max ((∑ i : Fin N, s i) - D) 0 - p * max (D - ∑ i : Fin N, s i) 0

theorem multiDemandRevenue_def (N : ℕ) (b p D : ℝ) (s : Fin N → ℝ) :
    multiDemandRevenue N b p D s =
      b * max ((∑ i : Fin N, s i) - D) 0 - p * max (D - ∑ i : Fin N, s i) 0 := rfl

/-- Continuity of `multiDemandRevenue N b p D`. -/
theorem continuous_multiDemandRevenue (N : ℕ) (b p D : ℝ) :
    Continuous (multiDemandRevenue N b p D) := by
  rw [show multiDemandRevenue N b p D = fun s ↦
      b * max ((∑ i : Fin N, s i) - D) 0 - p * max (D - ∑ i : Fin N, s i) 0 from
    funext (multiDemandRevenue_def N b p D)]
  have hsum : Continuous (fun s : Fin N → ℝ ↦ ∑ i : Fin N, s i) :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i
  exact (continuous_const.mul ((hsum.sub continuous_const).max continuous_const)).sub
    (continuous_const.mul ((continuous_const.sub hsum).max continuous_const))

/-- State-dependent feasible control set `S(x) = {s : Fin N → ℝ | ∀ i, s i ∈ [0, sBar] ∧
((x i).val = xi → s i = 0)}`. -/
def multiAdmissibleSet (M : MultiSystemParams) (x : Fin M.N → Fin (M.xi + 1)) :
    Set (Fin M.N → ℝ) :=
  {s | ∀ i, s i ∈ Icc 0 M.sBar ∧ ((x i).val = M.xi → s i = 0)}

theorem multiAdmissibleSet_def (M : MultiSystemParams) (x : Fin M.N → Fin (M.xi + 1)) :
    multiAdmissibleSet M x = {s | ∀ i, s i ∈ Icc 0 M.sBar ∧ ((x i).val = M.xi → s i = 0)} := rfl

/-- Zero production rate is always admissible in `multiAdmissibleSet M x`. -/
theorem zero_mem_multiAdmissibleSet {M : MultiSystemParams} (hM : IsMultiSystemAssumptions M)
    (x : Fin M.N → Fin (M.xi + 1)) :
    (0 : Fin M.N → ℝ) ∈ multiAdmissibleSet M x :=
  fun _ ↦ ⟨⟨le_rfl, hM.1.le⟩, fun _ ↦ rfl⟩

private lemma isCompact_multiAdmissibleSet {M : MultiSystemParams}
    (x : Fin M.N → Fin (M.xi + 1)) :
    IsCompact (multiAdmissibleSet M x) := by
  have heq : multiAdmissibleSet M x = Set.pi Set.univ fun i ↦
      if (x i).val = M.xi then {(0 : ℝ)} ∩ Icc 0 M.sBar else Icc 0 M.sBar := by
    ext s
    simp only [multiAdmissibleSet, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine forall_congr' fun i ↦ ?_
    split_ifs with hi
    · simp [hi, and_comm]
    · simp [hi]
  rw [heq]
  refine isCompact_univ_pi fun i ↦ ?_
  split_ifs
  · exact isCompact_singleton.inter_right isClosed_Icc
  · exact isCompact_Icc

/-- Multi-system HJB stage objective `r(s) - ∑ i, λ_i * f_i(s_i) * d_i`. -/
def multiHjbStage (M : MultiSystemParams) (lam d s : Fin M.N → ℝ) : ℝ :=
  M.r s - ∑ i : Fin M.N, lam i * M.f i (s i) * d i

theorem multiHjbStage_def (M : MultiSystemParams) (lam d s : Fin M.N → ℝ) :
    multiHjbStage M lam d s = M.r s - ∑ i : Fin M.N, lam i * M.f i (s i) * d i := rfl

private lemma continuousOn_multiHjbStage {M : MultiSystemParams}
    (hM : IsMultiSystemAssumptions M) (x : Fin M.N → Fin (M.xi + 1)) (lam d : Fin M.N → ℝ) :
    ContinuousOn (multiHjbStage M lam d) (multiAdmissibleSet M x) := by
  have hsub : multiAdmissibleSet M x ⊆ Set.pi Set.univ fun _ ↦ Icc 0 M.sBar := fun s hs i _ ↦
    (hs i).1
  have hr := hM.2.2.2.2.mono hsub
  have hsum : ContinuousOn (fun s ↦ ∑ i : Fin M.N, lam i * M.f i (s i) * d i)
      (multiAdmissibleSet M x) := by
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hf_cont : ContinuousOn (fun s : Fin M.N → ℝ ↦ M.f i (s i))
        (multiAdmissibleSet M x) :=
      (hM.2.1 i).comp (continuous_apply i).continuousOn fun s hs ↦ (hs i).1
    exact (continuousOn_const.mul hf_cont).mul continuousOn_const
  exact hr.sub hsum

/-- Multi-system HJB Hamiltonian `sup_{s ∈ S(x)} multiHjbStage M lam d s`. -/
noncomputable def multiHjbHam (M : MultiSystemParams) (x : Fin M.N → Fin (M.xi + 1))
    (lam d : Fin M.N → ℝ) : ℝ :=
  sSup ((multiHjbStage M lam d) '' multiAdmissibleSet M x)

theorem multiHjbHam_def (M : MultiSystemParams) (x : Fin M.N → Fin (M.xi + 1))
    (lam d : Fin M.N → ℝ) :
    multiHjbHam M x lam d = sSup ((multiHjbStage M lam d) '' multiAdmissibleSet M x) := rfl

/-- Compact attainment of the multi-system HJB stage maximum on `multiAdmissibleSet M x`. -/
theorem exists_isMaxOn_multiHjbStage {M : MultiSystemParams} (hM : IsMultiSystemAssumptions M)
    (x : Fin M.N → Fin (M.xi + 1)) (lam d : Fin M.N → ℝ) :
    ∃ s ∈ multiAdmissibleSet M x,
      IsMaxOn (multiHjbStage M lam d) (multiAdmissibleSet M x) s ∧
      multiHjbHam M x lam d = multiHjbStage M lam d s := by
  have hne : (multiAdmissibleSet M x).Nonempty := ⟨0, zero_mem_multiAdmissibleSet hM x⟩
  have hcomp := isCompact_multiAdmissibleSet (M := M) x
  obtain ⟨s, hs, hmax⟩ := hcomp.exists_isMaxOn hne (continuousOn_multiHjbStage hM x lam d)
  have hbdd : BddAbove ((multiHjbStage M lam d) '' multiAdmissibleSet M x) :=
    (hcomp.image_of_continuousOn (continuousOn_multiHjbStage hM x lam d)).bddAbove
  refine ⟨s, hs, hmax, le_antisymm ?_ (le_csSup hbdd ⟨s, hs, rfl⟩)⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨s', hs', rfl⟩
  exact hmax hs'

/-- Forward-stepped deterioration vector `x + e_i` (clamped at `xi` when `(x i).val = xi`). -/
def stepState {N xi : ℕ} (x : Fin N → Fin (xi + 1)) (i : Fin N) : Fin N → Fin (xi + 1) :=
  Function.update x i ⟨min ((x i).val + 1) xi, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Stepping coordinate `i` advances `(x i).val` by `1`, clamped at `xi`. -/
@[simp]
theorem stepState_apply_self {N xi : ℕ} (x : Fin N → Fin (xi + 1)) (i : Fin N) :
    stepState x i i = ⟨min ((x i).val + 1) xi, Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
  Function.update_self i _ x

/-- Stepping coordinate `i` leaves coordinates `j ≠ i` unchanged. -/
@[simp]
theorem stepState_apply_ne {N xi : ℕ} (x : Fin N → Fin (xi + 1)) {i j : Fin N} (hij : j ≠ i) :
    stepState x i j = x j :=
  Function.update_of_ne hij _ x

/-- Multi-system HJB vector field on the finite state lattice `Fin M.N → Fin (M.xi + 1)`. -/
noncomputable def multiHjbField (M : MultiSystemParams) (lam : Fin M.N → ℝ)
    (v : (Fin M.N → Fin (M.xi + 1)) → ℝ) (x : Fin M.N → Fin (M.xi + 1)) : ℝ :=
  multiHjbHam M x lam (fun i ↦ v x - v (stepState x i))

theorem multiHjbField_def (M : MultiSystemParams) (lam : Fin M.N → ℝ)
    (v : (Fin M.N → Fin (M.xi + 1)) → ℝ) (x : Fin M.N → Fin (M.xi + 1)) :
    multiHjbField M lam v x = multiHjbHam M x lam (fun i ↦ v x - v (stepState x i)) := rfl

private lemma multiHjbHam_lipschitzWith_const {M : MultiSystemParams}
    (hM : IsMultiSystemAssumptions M) (x : Fin M.N → Fin (M.xi + 1)) (lam : Fin M.N → ℝ)
    (C : Fin M.N → ℝ) (hC_nn : ∀ i, 0 ≤ C i)
    (hC_bd : ∀ i, ∀ s ∈ Icc 0 M.sBar, |M.f i s| ≤ C i) :
    LipschitzWith ((∑ i : Fin M.N, |lam i| * C i).toNNReal) (multiHjbHam M x lam) := by
  let K : ℝ≥0 := (∑ i : Fin M.N, |lam i| * C i).toNNReal
  refine LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ ?_
  have hle_both : ∀ a b : Fin M.N → ℝ,
      multiHjbHam M x lam a - multiHjbHam M x lam b ≤ (K : ℝ) * dist a b := by
    intro a b
    obtain ⟨s, hs, _, heq⟩ := exists_isMaxOn_multiHjbStage hM x lam a
    have hcomp_c := isCompact_multiAdmissibleSet (M := M) x
    have hbdd : BddAbove ((multiHjbStage M lam b) '' multiAdmissibleSet M x) :=
      (hcomp_c.image_of_continuousOn (continuousOn_multiHjbStage hM x lam b)).bddAbove
    have hsb : multiHjbStage M lam b s ≤ multiHjbHam M x lam b := le_csSup hbdd ⟨s, hs, rfl⟩
    rw [heq]
    have hdiff : multiHjbStage M lam a s - multiHjbStage M lam b s =
        ∑ i : Fin M.N, lam i * M.f i (s i) * (b i - a i) := by
      simp only [multiHjbStage_def]
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hbd_sum : ∑ i : Fin M.N, lam i * M.f i (s i) * (b i - a i) ≤ (K : ℝ) * dist a b := by
      calc ∑ i : Fin M.N, lam i * M.f i (s i) * (b i - a i)
        _ ≤ ∑ i : Fin M.N, |lam i * M.f i (s i) * (b i - a i)| :=
            Finset.sum_le_sum fun i _ ↦ le_abs_self _
        _ = ∑ i : Fin M.N, |lam i| * |M.f i (s i)| * |a i - b i| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_mul, abs_sub_comm]
        _ ≤ ∑ i : Fin M.N, |lam i| * C i * dist a b := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 : |M.f i (s i)| ≤ C i := hC_bd i (s i) (hs i).1
            have h2 : |a i - b i| ≤ dist a b := by
              rw [← Real.dist_eq]
              exact dist_le_pi_dist a b i
            have hlam_C : 0 ≤ |lam i| * C i := mul_nonneg (abs_nonneg _) (hC_nn i)
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2
              (abs_nonneg _) hlam_C
        _ = (∑ i : Fin M.N, |lam i| * C i) * dist a b := by rw [← Finset.sum_mul]
        _ = (K : ℝ) * dist a b := by
            rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ ↦
              mul_nonneg (abs_nonneg _) (hC_nn i))]
    linarith
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hle_both d₁ d₂, by rw [dist_comm]; exact hle_both d₂ d₁⟩

/-- Global Lipschitz bound for `d ↦ multiHjbHam M x lam d`. -/
theorem lipschitzWith_multiHjbHam {M : MultiSystemParams} (hM : IsMultiSystemAssumptions M)
    (x : Fin M.N → Fin (M.xi + 1)) (lam : Fin M.N → ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (multiHjbHam M x lam) := by
  have hbound : ∀ i : Fin M.N, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 M.sBar, |M.f i s| ≤ C := fun i ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM.2.1 i)
    exact ⟨max B 0, le_max_right B 0,
      fun s hs ↦ (Real.norm_eq_abs _ ▸ hB s hs).trans (le_max_left _ _)⟩
  exact ⟨_, multiHjbHam_lipschitzWith_const hM x lam (fun i ↦ (hbound i).choose)
    (fun i ↦ (hbound i).choose_spec.1) (fun i ↦ (hbound i).choose_spec.2)⟩

/-- Global Lipschitz bound for `multiHjbField M lam`. -/
theorem lipschitzWith_multiHjbField {M : MultiSystemParams} (hM : IsMultiSystemAssumptions M)
    (lam : Fin M.N → ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (multiHjbField M lam) := by
  have hbound : ∀ i : Fin M.N, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 M.sBar, |M.f i s| ≤ C := fun i ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM.2.1 i)
    exact ⟨max B 0, le_max_right B 0,
      fun s hs ↦ (Real.norm_eq_abs _ ▸ hB s hs).trans (le_max_left _ _)⟩
  let K₀ : ℝ≥0 := (∑ i : Fin M.N, |lam i| * (hbound i).choose).toNNReal
  have hK₀ : ∀ x : Fin M.N → Fin (M.xi + 1), LipschitzWith K₀ (multiHjbHam M x lam) := fun x ↦
    multiHjbHam_lipschitzWith_const hM x lam (fun i ↦ (hbound i).choose)
      (fun i ↦ (hbound i).choose_spec.1) (fun i ↦ (hbound i).choose_spec.2)
  refine ⟨2 * K₀, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_pi_le_iff (by positivity)]
  intro x
  rw [multiHjbField_def, multiHjbField_def]
  calc dist (multiHjbHam M x lam fun i ↦ v x - v (stepState x i))
        (multiHjbHam M x lam fun i ↦ w x - w (stepState x i))
    _ ≤ (K₀ : ℝ) * dist (fun i ↦ v x - v (stepState x i))
          (fun i ↦ w x - w (stepState x i)) := (hK₀ x).dist_le_mul _ _
    _ ≤ (K₀ : ℝ) * (2 * dist v w) := by
        gcongr
        rw [dist_pi_le_iff (by positivity)]
        intro i
        rw [Real.dist_eq]
        calc |(v x - v (stepState x i)) - (w x - w (stepState x i))|
          _ = |(v x - w x) - (v (stepState x i) - w (stepState x i))| := by ring_nf
          _ ≤ |v x - w x| + |v (stepState x i) - w (stepState x i)| := abs_sub _ _
          _ ≤ dist v w + dist v w := by
              gcongr
              · rw [← Real.dist_eq]; exact dist_le_pi_dist v w x
              · rw [← Real.dist_eq]; exact dist_le_pi_dist v w (stepState x i)
          _ = 2 * dist v w := by ring
    _ = ((2 * K₀ : ℝ≥0) : ℝ) * dist v w := by push_cast; ring

/-- Global $C^1$ value function vector `multiHjbVec` solving the multi-system HJB ODE with
boundary condition `J^*_{\lambda}(x, 0) = -∑ i, cm (x i)`. -/
noncomputable def multiHjbVec (M : MultiSystemParams) (hM : IsMultiSystemAssumptions M)
    (lam : Fin M.N → ℝ) (t : ℝ) : (Fin M.N → Fin (M.xi + 1)) → ℝ :=
  ODE.globalSolution (multiHjbField M lam) (lipschitzWith_multiHjbField hM lam).choose_spec
    (fun x ↦ - ∑ i : Fin M.N, M.cm (x i).val) t

theorem multiHjbVec_def (M : MultiSystemParams) (hM : IsMultiSystemAssumptions M)
    (lam : Fin M.N → ℝ) (t : ℝ) :
    multiHjbVec M hM lam t =
      ODE.globalSolution (multiHjbField M lam) (lipschitzWith_multiHjbField hM lam).choose_spec
        (fun x ↦ - ∑ i : Fin M.N, M.cm (x i).val) t := rfl

/-- Scalar multi-system HJB value function $J^*_{\lambda}(x, t)$. -/
noncomputable def multiHjbValue (M : MultiSystemParams) (hM : IsMultiSystemAssumptions M)
    (lam : Fin M.N → ℝ) (x : Fin M.N → Fin (M.xi + 1)) (t : ℝ) : ℝ :=
  multiHjbVec M hM lam t x

theorem multiHjbValue_def (M : MultiSystemParams) (hM : IsMultiSystemAssumptions M)
    (lam : Fin M.N → ℝ) (x : Fin M.N → Fin (M.xi + 1)) (t : ℝ) :
    multiHjbValue M hM lam x t = multiHjbVec M hM lam t x := rfl

/-- Terminal boundary condition `multiHjbValue M hM lam x 0 = -∑ i, M.cm (x i).val`. -/
@[simp]
theorem multiHjbValue_zero (M : MultiSystemParams) (hM : IsMultiSystemAssumptions M)
    (lam : Fin M.N → ℝ) (x : Fin M.N → Fin (M.xi + 1)) :
    multiHjbValue M hM lam x 0 = - ∑ i : Fin M.N, M.cm (x i).val := by
  simp only [multiHjbValue_def, multiHjbVec_def, ODE.globalSolution_zero]

/-- Multi-system HJB ODE identity: for every state `x : Fin M.N → Fin (M.xi + 1)` and remaining
time `t : ℝ`,
`∂_t J^*(x, t) = max_{s ∈ S(x)} [r(s) - ∑ i, λ_i f_i(s_i) (J^*(x, t) - J^*(x + e_i, t))]`. -/
theorem hasDerivAt_multiHjbValue (M : MultiSystemParams) (hM : IsMultiSystemAssumptions M)
    (lam : Fin M.N → ℝ) (x : Fin M.N → Fin (M.xi + 1)) (t : ℝ) :
    HasDerivAt (fun u ↦ multiHjbValue M hM lam x u)
      (multiHjbHam M x lam
        (fun i ↦ multiHjbValue M hM lam x t - multiHjbValue M hM lam (stepState x i) t)) t := by
  have hvec : HasDerivAt (multiHjbVec M hM lam)
      (multiHjbField M lam (multiHjbVec M hM lam t)) t :=
    ODE.hasDerivAt_globalSolution (multiHjbField M lam)
      (lipschitzWith_multiHjbField hM lam).choose_spec _ t
  have hproj := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin M.N → Fin (M.xi + 1) ↦ ℝ) x).hasFDerivAt.comp_hasDerivAt t hvec
  refine hproj.congr_deriv ?_
  rw [ContinuousLinearMap.proj_apply, multiHjbField_def]
  rfl

/-- Bridge from single-unit `SystemParams` to `MultiSystemParams` with `N = 1`. -/
@[reducible] def SystemParams.toMulti (P : SystemParams) : MultiSystemParams where
  N := 1
  xi := P.xi
  sBar := P.sBar
  f := fun _ ↦ P.f
  r := fun s ↦ P.r (s 0)
  cm := P.cm

/-- Embedding a single-unit `IsAssumptionOne` system via `toMulti` satisfies
`IsMultiSystemAssumptions`. -/
theorem isMultiSystemAssumptions_toMulti {P : SystemParams} (hA : IsAssumptionOne P) :
    IsMultiSystemAssumptions P.toMulti := by
  refine ⟨hA.sBar_pos, fun _ ↦ hA.continuousOn_f, fun _ ↦ hA.monotoneOn_f, fun _ ↦ hA.f_zero, ?_⟩
  change ContinuousOn (fun s : Fin 1 → ℝ ↦ P.r (s 0)) (Set.pi Set.univ fun _ ↦ Icc 0 P.sBar)
  exact hA.continuousOn_r.comp (continuous_apply (0 : Fin 1)).continuousOn
    fun s hs ↦ hs (0 : Fin 1) (mem_univ _)

/-- Exact single-system reduction: for `N = 1` and `P.r 0 = 0`, `multiHjbValue P.toMulti ...`
equals `hjbValue P hA` at every state and time. -/
theorem multiHjbValue_toMulti_eq_hjbValue {P : SystemParams} (hA : IsAssumptionOne P)
    (hr0 : P.r 0 = 0) (lam : ℝ) (x : Fin (P.xi + 1)) (t : ℝ) :
    multiHjbValue P.toMulti (isMultiSystemAssumptions_toMulti hA) (fun _ ↦ lam) (fun _ ↦ x) t =
      hjbValue P hA lam x.val t := by
  let W : ℝ → (Fin 1 → Fin (P.xi + 1)) → ℝ := fun u y ↦ hjbVec P hA lam u (y 0)
  have hW0 : W 0 = fun y ↦ - ∑ i : Fin 1, P.cm (y i).val := by
    ext y
    simp only [W, hjbVec_zero, Fin.sum_univ_one]
  have hW_deriv : ∀ u : ℝ,
      HasDerivAt W (multiHjbField P.toMulti (fun _ ↦ lam) (W u)) u := by
    intro u
    refine hasDerivAt_pi.mpr fun y ↦ ?_
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (P.xi + 1) ↦ ℝ)
      (y 0)).hasFDerivAt.comp_hasDerivAt u (ODE.hasDerivAt_globalSolution (hjbField P lam)
        (lipschitzWith_hjbField P hA lam).choose_spec (fun z ↦ -P.cm z.val) u)
    refine hcomp.congr_deriv ?_
    dsimp only [ContinuousLinearMap.proj_apply]
    change hjbField P lam (hjbVec P hA lam u) (y 0) =
      multiHjbHam P.toMulti y (fun _ ↦ lam) fun i ↦ W u y - W u (stepState y i)
    rw [hjbField_def, multiHjbHam_def]
    by_cases hy : (y 0).val < P.xi
    · rw [dite_eq_left hy, hjbHam_def]
      congr 1
      ext v
      simp only [Set.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨fun _ ↦ s, fun i ↦ ⟨hs, fun htop ↦ by
          rw [Fin.eq_zero i] at htop; exact absurd htop hy.ne⟩, ?_⟩
        simp only [multiHjbStage_def, Fin.sum_univ_one, Fin.isValue, hjbStage_def, W,
          stepState_apply_self, Nat.min_eq_left (Nat.succ_le_of_lt hy)]
      · rintro ⟨s, hs, rfl⟩
        refine ⟨s 0, (hs 0).1, ?_⟩
        simp only [multiHjbStage_def, Fin.sum_univ_one, Fin.isValue, hjbStage_def, W,
          stepState_apply_self, Nat.min_eq_left (Nat.succ_le_of_lt hy)]
    · have hy_eq : (y 0).val = P.xi := by omega
      rw [dite_eq_right hy]
      have hset : multiAdmissibleSet P.toMulti y = {0} := by
        ext s
        simp only [multiAdmissibleSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro hs; ext i; rw [Fin.eq_zero i]; exact (hs 0).2 hy_eq
        · rintro rfl _; exact ⟨⟨le_rfl, hA.sBar_nonneg⟩, fun _ ↦ rfl⟩
      rw [hset, Set.image_singleton, csSup_singleton, multiHjbStage_def]
      simp [hr0, hA.f_zero]
  have hW_eq := ODE.eq_globalSolution (multiHjbField P.toMulti (fun _ ↦ lam))
    (lipschitzWith_multiHjbField (isMultiSystemAssumptions_toMulti hA) (fun _ ↦ lam)).choose_spec
    hW_deriv
  rw [hW0] at hW_eq
  have heval := congrArg (fun F ↦ F t (fun _ ↦ x)) hW_eq
  dsimp only [W] at heval
  change hjbVec P hA lam t x = multiHjbValue P.toMulti (isMultiSystemAssumptions_toMulti hA)
    (fun _ ↦ lam) (fun _ ↦ x) t at heval
  rw [← heval, hjbValue_def]
  congr 1; ext; simp [Nat.min_eq_left (Nat.le_of_lt_succ x.isLt)]

end MultiSystemExtension

section FiniteDifferenceDP

/-- One explicit forward-Euler step of size `dt` for the finite-state HJB ODE:
`v ↦ v + dt • hjbField P lam v`. -/
noncomputable def hjbEulerStep (P : SystemParams) (lam dt : ℝ)
    (v : Fin (P.xi + 1) → ℝ) : Fin (P.xi + 1) → ℝ :=
  v + dt • hjbField P lam v

theorem hjbEulerStep_apply (P : SystemParams) (lam dt : ℝ)
    (v : Fin (P.xi + 1) → ℝ) (x : Fin (P.xi + 1)) :
    hjbEulerStep P lam dt v x =
      if h : x.val < P.xi then
        v x + dt * hjbHam P.r P.f P.sBar lam (v x - v ⟨x.val + 1, by omega⟩)
      else v x := by
  rw [hjbEulerStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hjbField_def]
  split_ifs <;> ring

/-- Finite-difference DP recursion iterated `m` times from the terminal boundary `-P.cm` with
step size `dt`. -/
noncomputable def eulerHjbVec (P : SystemParams) (lam dt : ℝ) (m : ℕ) :
    Fin (P.xi + 1) → ℝ :=
  (hjbEulerStep P lam dt)^[m] (fun x ↦ -P.cm x.val)

/-- Initial step `eulerHjbVec P lam dt 0 = fun x ↦ -P.cm x.val`. -/
theorem eulerHjbVec_zero (P : SystemParams) (lam dt : ℝ) :
    eulerHjbVec P lam dt 0 = fun x ↦ -P.cm x.val := rfl

/-- One-step recurrence
`eulerHjbVec P lam dt (m + 1) = hjbEulerStep P lam dt (eulerHjbVec P lam dt m)`. -/
theorem eulerHjbVec_succ (P : SystemParams) (lam dt : ℝ) (m : ℕ) :
    eulerHjbVec P lam dt (m + 1) = hjbEulerStep P lam dt (eulerHjbVec P lam dt m) :=
  Function.iterate_succ_apply' (hjbEulerStep P lam dt) m _

private lemma hjbVec_sub_hjbVec_eq_integral (P : SystemParams) (hA : IsAssumptionOne P)
    (lam a b : ℝ) :
    hjbVec P hA lam b - hjbVec P hA lam a =
      ∫ s in a..b, hjbField P lam (hjbVec P hA lam s) := by
  let Knn : ℝ≥0 := (lipschitzWith_hjbField P hA lam).choose
  have hKnn : LipschitzWith Knn (hjbField P lam) := (lipschitzWith_hjbField P hA lam).choose_spec
  have hcont : Continuous (fun s ↦ hjbField P lam (hjbVec P hA lam s)) :=
    hKnn.continuous.comp (ODE.continuous_globalSolution_apply (hjbField P lam) hKnn _)
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (hjbVec P hA lam) (hjbField P lam (hjbVec P hA lam s)) s := fun s _ ↦
    ODE.hasDerivAt_globalSolution (hjbField P lam) hKnn (fun x ↦ -P.cm x.val) s
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable a b)).symm

private lemma continuousOn_hjbField_hjbVec (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    (T : ℝ) :
    ContinuousOn (fun s ↦ hjbField P lam (hjbVec P hA lam s)) (Icc 0 T) :=
  ((lipschitzWith_hjbField P hA lam).choose_spec.continuous.comp
    (ODE.continuous_globalSolution_apply (hjbField P lam)
      (lipschitzWith_hjbField P hA lam).choose_spec _)).continuousOn

/-- Global $O(\Delta t)$ convergence (geometric-sum form) of the explicit Euler finite-difference
DP recursion to the exact continuous-time HJB solution `hjbVec`: for any speed bound `M_V` on
`[0, T]`, after `m` steps of size `dt ≥ 0` with `m * dt ≤ T`,
`‖eulerHjbVec P lam dt m - hjbVec P hA lam (m * dt)‖ ≤ (K * M_V * dt^2) * ∑_{j < m} (1 + dt * K)^j`.
-/
theorem dist_eulerHjbVec_sub_hjbVec_le {P : SystemParams} (hA : IsAssumptionOne P) (lam : ℝ)
    {T dt M_V : ℝ} (hdt : 0 ≤ dt) {m : ℕ} (hm : (m : ℝ) * dt ≤ T)
    (hM_V : ∀ s ∈ Icc 0 T, ‖hjbField P lam (hjbVec P hA lam s)‖ ≤ M_V) :
    let K : ℝ := (lipschitzWith_hjbField P hA lam).choose
    ‖eulerHjbVec P lam dt m - hjbVec P hA lam (m * dt)‖ ≤
      (K * M_V * dt ^ 2) * ∑ j ∈ Finset.range m, (1 + dt * K) ^ j := by
  let Knn : ℝ≥0 := (lipschitzWith_hjbField P hA lam).choose
  have hKnn : LipschitzWith Knn (hjbField P lam) := (lipschitzWith_hjbField P hA lam).choose_spec
  let K : ℝ := Knn
  have hK_nn : 0 ≤ K := Knn.coe_nonneg
  have hcont_v : Continuous (fun s ↦ hjbField P lam (hjbVec P hA lam s)) :=
    hKnn.continuous.comp (ODE.continuous_globalSolution_apply (hjbField P lam) hKnn _)
  have hstab : ∀ u v : Fin (P.xi + 1) → ℝ,
      ‖hjbEulerStep P lam dt u - hjbEulerStep P lam dt v‖ ≤ (1 + dt * K) * ‖u - v‖ := by
    intro u v
    have hsplit : hjbEulerStep P lam dt u - hjbEulerStep P lam dt v =
        (u - v) + dt • (hjbField P lam u - hjbField P lam v) := by
      simp only [hjbEulerStep, smul_sub]; abel
    have hlip := hKnn.norm_sub_le u v
    calc ‖hjbEulerStep P lam dt u - hjbEulerStep P lam dt v‖
      _ ≤ ‖u - v‖ + ‖dt • (hjbField P lam u - hjbField P lam v)‖ := hsplit ▸ norm_add_le _ _
      _ = ‖u - v‖ + dt * ‖hjbField P lam u - hjbField P lam v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt]
      _ ≤ ‖u - v‖ + dt * (K * ‖u - v‖) := by gcongr
      _ = (1 + dt * K) * ‖u - v‖ := by ring
  have hloc : ∀ k < m,
      ‖hjbEulerStep P lam dt (hjbVec P hA lam (k * dt)) -
          hjbVec P hA lam (((k : ℝ) + 1) * dt)‖ ≤
        K * M_V * dt ^ 2 := by
    intro k hk
    have hk_nn : 0 ≤ (k : ℝ) * dt := mul_nonneg (Nat.cast_nonneg k) hdt
    have hk1_le : ((k : ℝ) + 1) * dt ≤ T := by
      have hk1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hk
      exact (mul_le_mul_of_nonneg_right hk1 hdt).trans hm
    have h0T : 0 ≤ T := (mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) hdt).trans hk1_le
    have hint_vec : hjbVec P hA lam (((k : ℝ) + 1) * dt) - hjbVec P hA lam (k * dt) =
        ∫ s in ((k : ℝ) * dt)..(((k : ℝ) + 1) * dt), hjbField P lam (hjbVec P hA lam s) :=
      hjbVec_sub_hjbVec_eq_integral P hA lam (k * dt) (((k : ℝ) + 1) * dt)
    have hdt_int : dt • hjbField P lam (hjbVec P hA lam (k * dt)) =
        ∫ _s in ((k : ℝ) * dt)..(((k : ℝ) + 1) * dt),
          hjbField P lam (hjbVec P hA lam (k * dt)) := by
      rw [intervalIntegral.integral_const, show ((k : ℝ) + 1) * dt - k * dt = dt by ring]
    have hdiff_eq : hjbEulerStep P lam dt (hjbVec P hA lam (k * dt)) -
          hjbVec P hA lam (((k : ℝ) + 1) * dt) =
        ∫ s in ((k : ℝ) * dt)..(((k : ℝ) + 1) * dt),
          (hjbField P lam (hjbVec P hA lam (k * dt)) - hjbField P lam (hjbVec P hA lam s)) := by
      have hc : IntervalIntegrable
          (fun _s : ℝ ↦ hjbField P lam (hjbVec P hA lam (k * dt)))
          volume ((k : ℝ) * dt) (((k : ℝ) + 1) * dt) :=
        intervalIntegrable_const
      have hsub := intervalIntegral.integral_sub hc
        (hcont_v.intervalIntegrable ((k : ℝ) * dt) (((k : ℝ) + 1) * dt))
      rw [← hdt_int, ← hint_vec] at hsub
      rw [hjbEulerStep, hsub]
      abel
    rw [hdiff_eq]
    have hle_end : (k : ℝ) * dt ≤ ((k : ℝ) + 1) * dt := by linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * M_V * dt)
        fun s hs ↦ ?_).trans ?_
    · rw [uIoc_of_le hle_end] at hs
      have hdist_sol : ‖hjbVec P hA lam (k * dt) - hjbVec P hA lam s‖ ≤ M_V * dt := by
        have hsol_diff : hjbVec P hA lam s - hjbVec P hA lam (k * dt) =
            ∫ u in ((k : ℝ) * dt)..s, hjbField P lam (hjbVec P hA lam u) :=
          hjbVec_sub_hjbVec_eq_integral P hA lam (k * dt) s
        rw [norm_sub_rev, hsol_diff]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_V)
            fun u hu ↦ ?_).trans ?_
        · rw [uIoc_of_le hs.1.le] at hu
          exact hM_V u ⟨hk_nn.trans hu.1.le, hu.2.trans (hs.2.trans hk1_le)⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
          have hM_nn : 0 ≤ M_V := (norm_nonneg _).trans (hM_V 0 ⟨le_rfl, h0T⟩)
          have hsub_le : s - (k : ℝ) * dt ≤ dt := by linarith [hs.2]
          exact mul_le_mul_of_nonneg_left hsub_le hM_nn
      have hlip_s :
          ‖hjbField P lam (hjbVec P hA lam (k * dt)) -
              hjbField P lam (hjbVec P hA lam s)‖ ≤
            K * ‖hjbVec P hA lam (k * dt) - hjbVec P hA lam s‖ :=
        hKnn.norm_sub_le (hjbVec P hA lam (k * dt)) (hjbVec P hA lam s)
      exact hlip_s.trans ((mul_le_mul_of_nonneg_left hdist_sol hK_nn).trans_eq (by ring))
    · rw [show ((k : ℝ) + 1) * dt - k * dt = dt by ring, abs_of_nonneg hdt]
      ring_nf; exact le_rfl
  intro K'
  change ‖eulerHjbVec P lam dt m - hjbVec P hA lam (m * dt)‖ ≤
    (K * M_V * dt ^ 2) * ∑ j ∈ Finset.range m, (1 + dt * K) ^ j
  induction m with
  | zero =>
      simp [eulerHjbVec, hjbVec_zero]
  | succ k ih =>
      have hk_le : (k : ℝ) * dt ≤ T := by
        have hk1 : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
        exact (mul_le_mul_of_nonneg_right hk1 hdt).trans hm
      have ih' := ih hk_le (fun j hj ↦ hloc j (Nat.lt_succ_of_lt hj))
      rw [eulerHjbVec_succ, Nat.cast_add, Nat.cast_one]
      have hsplit : hjbEulerStep P lam dt (eulerHjbVec P lam dt k) -
            hjbVec P hA lam (((k : ℝ) + 1) * dt) =
          (hjbEulerStep P lam dt (eulerHjbVec P lam dt k) -
            hjbEulerStep P lam dt (hjbVec P hA lam (k * dt))) +
          (hjbEulerStep P lam dt (hjbVec P hA lam (k * dt)) -
            hjbVec P hA lam (((k : ℝ) + 1) * dt)) := by abel
      calc ‖hjbEulerStep P lam dt (eulerHjbVec P lam dt k) -
              hjbVec P hA lam (((k : ℝ) + 1) * dt)‖
        _ ≤ ‖hjbEulerStep P lam dt (eulerHjbVec P lam dt k) -
                hjbEulerStep P lam dt (hjbVec P hA lam (k * dt))‖ +
              ‖hjbEulerStep P lam dt (hjbVec P hA lam (k * dt)) -
                hjbVec P hA lam (((k : ℝ) + 1) * dt)‖ := hsplit ▸ norm_add_le _ _
        _ ≤ (1 + dt * K) * ‖eulerHjbVec P lam dt k - hjbVec P hA lam (k * dt)‖ +
              K * M_V * dt ^ 2 :=
            add_le_add (hstab _ _) (hloc k (Nat.lt_succ_self k))
        _ ≤ (1 + dt * K) * ((K * M_V * dt ^ 2) *
                ∑ j ∈ Finset.range k, (1 + dt * K) ^ j) + K * M_V * dt ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left ih' (by positivity)) le_rfl
        _ = (K * M_V * dt ^ 2) * ∑ j ∈ Finset.range (k + 1), (1 + dt * K) ^ j := by
            rw [Finset.sum_range_succ']
            simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
            ring

/-- Grönwall envelope convergence theorem: for `T ≥ 0`, there exists an explicit horizon speed
bound `M_V ≥ 0` such that the explicit Euler finite-difference DP satisfies
`‖eulerHjbVec P lam dt m - hjbVec P hA lam (m * dt)‖ ≤ (K * M_V * gronwallEnvelope K (m * dt)) * dt`
for all `m : ℕ` and `dt ≥ 0` with `m * dt ≤ T`. -/
theorem dist_eulerHjbVec_sub_hjbVec_gronwall {P : SystemParams} (hA : IsAssumptionOne P)
    (lam : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    let K : ℝ := (lipschitzWith_hjbField P hA lam).choose
    ∃ M_V : ℝ, 0 ≤ M_V ∧ ∀ {dt : ℝ}, 0 ≤ dt → ∀ {m : ℕ}, (m : ℝ) * dt ≤ T →
      ‖eulerHjbVec P lam dt m - hjbVec P hA lam (m * dt)‖ ≤
        (K * M_V * gronwallEnvelope K (m * dt)) * dt := by
  intro K
  obtain ⟨M_V, hM_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_hjbField_hjbVec P hA lam T)
  have hM_nn : 0 ≤ M_V := (norm_nonneg _).trans (hM_bd 0 ⟨le_rfl, hT⟩)
  refine ⟨M_V, hM_nn, fun {dt} hdt {m} hm ↦ ?_⟩
  have hK_nn : 0 ≤ K := (lipschitzWith_hjbField P hA lam).choose.coe_nonneg
  have hsum : dt * ∑ j ∈ Finset.range m, (1 + dt * K) ^ j ≤ gronwallEnvelope K (m * dt) := by
    have hm_nn : 0 ≤ (m : ℝ) * dt := mul_nonneg (Nat.cast_nonneg m) hdt
    rcases hK_nn.eq_or_lt with hK0 | hK_pos
    · rw [← hK0, gronwallEnvelope_zero_left]
      simp [mul_comm]
    · rcases hdt.eq_or_lt with rfl | hdt_pos
      · simp
      · have hdtK : 0 < dt * K := mul_pos hdt_pos hK_pos
        rw [geom_sum_eq (by linarith), gronwallEnvelope_of_ne_zero hK_pos.ne']
        have hpow : (1 + dt * K) ^ m ≤ Real.exp (K * ((m : ℝ) * dt)) := calc
          (1 + dt * K) ^ m ≤ (Real.exp (dt * K)) ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (dt * K)]) m
          _ = Real.exp (K * ((m : ℝ) * dt)) := by rw [← Real.exp_nat_mul]; ring_nf
        have hident : dt * (((1 + dt * K) ^ m - 1) / (1 + dt * K - 1)) =
            ((1 + dt * K) ^ m - 1) / K := by
          have := hdt_pos.ne'; have := hK_pos.ne'; field_simp; ring
        rw [hident]
        exact div_le_div_of_nonneg_right (by linarith) hK_nn
  have hraw := dist_eulerHjbVec_sub_hjbVec_le hA lam hdt hm hM_bd
  calc ‖eulerHjbVec P lam dt m - hjbVec P hA lam (m * dt)‖
    _ ≤ (K * M_V * dt ^ 2) * ∑ j ∈ Finset.range m, (1 + dt * K) ^ j := hraw
    _ = K * M_V * (dt * ∑ j ∈ Finset.range m, (1 + dt * K) ^ j) * dt := by ring
    _ ≤ (K * M_V * gronwallEnvelope K (m * dt)) * dt :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum (mul_nonneg hK_nn hM_nn)) hdt

end FiniteDifferenceDP

end Papers.arxiv_2308_07507
