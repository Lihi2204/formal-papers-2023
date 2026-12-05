module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Celia García-Pareja, Fabio Nobile,
   "Unbiased likelihood estimation of Wright-Fisher diffusion processes", arXiv:2303.05390,
   https://arxiv.org/abs/2303.05390. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05390.Defs
public import PaperLib.Statistics.Asymptotic.UniformSLLN
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Beta–Binomial Neutral Transition Density, Unbiased Likelihood Estimators, and MLE Consistency

This module formalizes the neutral Wright–Fisher Beta–Binomial transition density estimator
(Section 3.2) and the Banach-space Strong Law of Large Numbers, uniform likelihood convergence,
and Monte Carlo maximum likelihood estimator (MC-MLE) consistency theorems (Section 3.3) of
García-Pareja and Nobile, *Unbiased likelihood estimation of Wright-Fisher diffusion processes*:

1. **Neutral Wright–Fisher transition density and Beta–Binomial Monte Carlo estimator**:
   spectral Beta–Binomial expansion $p(x, y; t) = \sum_{m=0}^{\infty} q_m^{\theta}(t)
   \mathbb{E}_{L \sim \mathrm{Bin}(m, x)}[\mathcal{D}_{\theta, L}(y)]$, Griffiths–Tavaré
   series coefficients $b_k^{(t, \theta)}(m)$, and unbiased Monte Carlo estimator
   $p(M, x, y; t) = \frac{1}{N}\sum_{j=1}^N p(M^j, x, y; t)$.
2. **Single-interval and multi-interval unbiased likelihood estimators**:
   single-sample likelihood contribution $L(\Lambda, \vartheta)$, single-interval Monte Carlo
   average $L_N(\vartheta)$, and full $n$-interval product likelihood estimator
   $\mathcal{L}_N^n(\vartheta) = \prod_{i=1}^n \frac{1}{N} \sum_{j=1}^N L^i(\Lambda^{i,j},
   \vartheta)$, proved unbiased via Lemma 1 (`wfTransitionDensity_eq_neutral_mul_bridgeExp`)
   and independence across neutral/bridge components and across observation intervals.
3. **Strong consistency of the Monte Carlo MLE**:
   * Theorem 1: almost-sure Strong Law of Large Numbers in any
     separable Banach space via `ProbabilityTheory.strong_law_ae`.
   * Corollary 1: almost-sure uniform convergence of $L_N(\vartheta)$
     and $\mathcal{L}_N^n(\vartheta)$ in the separable Banach space $C(K, \mathbb{R})$ on a
     compact metric parameter space $K$.
   * Corollary 2: almost-sure strong consistency $\lim_{N \to \infty} \vartheta_N^n = \vartheta^n$
     for empirical maximizers when $\mathcal{L}^n(\vartheta)$ has a unique maximizer on $K$.

## Source correspondence

From `UnbiasedEstimation_CWFd.tex` (`arXiv:2303.05390`, Sections 3.2
and 3.3):
* `\label{eq:pxyt}`, `\label{eq:expect_pxyt}`: `wfBetaDensity`, `neutralSampleKernel`,
  `neutralSampleKernel_eq_integral_binomial`, `neutralDensitySeries`, `griffithsTavareCoeff`.
* `\label{eq:MC_pxyt}`: `neutralMCEstimator`, `integral_neutralMCEstimator_eq`.
* `\label{eq:likelihood_contr}`, `\label{eq:Lik_MC_estim_complete}`:
  `intervalLikelihoodFactor`, `intervalLikelihoodSingle`, `intervalLikelihoodMC`,
  `fullLikelihoodMC`, `integral_intervalLikelihoodSingle_eq`, `integral_intervalLikelihoodMC_eq`,
  `integral_fullLikelihoodMC_eq`.
* `\label{GaNo:SecTheory}`, `\label{th:SLLNBanach}`: `banach_strong_law_ae`,
  `banach_strong_law_ae_of_mean_zero`.
* Corollary 1 & `\label{eq:Uniform_Conv}`: `ae_uniform_tendsto_intervalLikelihood`,
  `ae_uniform_tendsto_intervalLikelihood_eval`, `ae_uniform_tendsto_fullLikelihood`.
* Corollary 2: `ae_tendsto_mcMLE_of_unique_maximizer`.

## Formalization Notes

In the proof of Corollary 1, the paper writes $|L(\Lambda, \vartheta)| \le \kappa$ with
$\kappa = \sup_{\vartheta \in \Theta} \exp(A(y; \vartheta) - A(x; \vartheta) - t\phi^-(\vartheta))$,
omitting the $\vartheta$-independent factor $p(M, x, y; t) \ge 0$ (whose expectation is
$p(x, y; t) < \infty$). Lemma `integrable_continuousMap_of_norm_bound` accommodates any integrable
random domination envelope $\kappa(\omega)$, including $p(M(\omega), x, y; t) \cdot C_{\Theta}$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_05390

/-! ### 1. Neutral Wright–Fisher Density & Beta–Binomial Monte Carlo Estimator -/

/-- Beta probability density $\mathcal{D}_{\theta, l}(y)$ with shape parameters $\theta_a + l$
and $\theta_A + m - l$ appearing in the spectral expansion of the neutral Wright–Fisher transition
density. -/
noncomputable def wfBetaDensity (θa θA : ℝ) (m l : ℕ) (y : ℝ) : ℝ :=
  ProbabilityTheory.betaPDFReal (θa + (l : ℝ)) (θA + ((m - l : ℕ) : ℝ)) y

/-- Definitional unfolding for `wfBetaDensity`. -/
theorem wfBetaDensity_def (θa θA : ℝ) (m l : ℕ) (y : ℝ) :
    wfBetaDensity θa θA m l y =
      ProbabilityTheory.betaPDFReal (θa + (l : ℝ)) (θA + ((m - l : ℕ) : ℝ)) y := rfl

/-- Pointwise evaluation for `wfBetaDensity`. -/
@[simp, grind =]
theorem wfBetaDensity_apply (θa θA : ℝ) (m l : ℕ) (y : ℝ) :
    wfBetaDensity θa θA m l y =
      ProbabilityTheory.betaPDFReal (θa + (l : ℝ)) (θA + ((m - l : ℕ) : ℝ)) y := rfl

/-- Nonnegativity of `wfBetaDensity` when $\theta_a, \theta_A > 0$. -/
theorem wfBetaDensity_nonneg {θa θA : ℝ} (hθa : 0 < θa) (hθA : 0 < θA) (m l : ℕ) (y : ℝ) :
    0 ≤ wfBetaDensity θa θA m l y := by
  by_cases hy : 0 < y ∧ y < 1
  · exact (ProbabilityTheory.betaPDFReal_pos hy.1 hy.2 (by positivity) (by positivity)).le
  · simp [ProbabilityTheory.betaPDFReal, hy]

/-- Single-sample Beta–Binomial kernel
$$p(m, x, y; t) = \sum_{l=0}^{m} \binom{m}{l} x^l (1 - x)^{m - l} \mathcal{D}_{\theta, l}(y)$$
conditional on ancestral lineage count $M = m$. -/
noncomputable def neutralSampleKernel (θa θA : ℝ) (m : ℕ) (x y : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (m + 1),
    (m.choose l : ℝ) * x ^ l * (1 - x) ^ (m - l) * wfBetaDensity θa θA m l y

/-- Definitional unfolding for `neutralSampleKernel`. -/
theorem neutralSampleKernel_def (θa θA : ℝ) (m : ℕ) (x y : ℝ) :
    neutralSampleKernel θa θA m x y =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℝ) * x ^ l * (1 - x) ^ (m - l) * wfBetaDensity θa θA m l y := rfl

/-- Pointwise evaluation for `neutralSampleKernel`. -/
@[simp, grind =]
theorem neutralSampleKernel_apply (θa θA : ℝ) (m : ℕ) (x y : ℝ) :
    neutralSampleKernel θa θA m x y =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℝ) * x ^ l * (1 - x) ^ (m - l) * wfBetaDensity θa θA m l y := rfl

/-- Nonnegativity of `neutralSampleKernel` for $x \in [0, 1]$ and $\theta_a, \theta_A > 0$. -/
theorem neutralSampleKernel_nonneg {θa θA : ℝ} (hθa : 0 < θa) (hθA : 0 < θA) (m : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    0 ≤ neutralSampleKernel θa θA m x y := by
  rw [neutralSampleKernel_def]
  refine Finset.sum_nonneg fun l _ ↦ ?_
  have h1 : 0 ≤ (m.choose l : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ x ^ l := pow_nonneg hx.1 l
  have h3 : 0 ≤ (1 - x) ^ (m - l) := pow_nonneg (sub_nonneg.mpr hx.2) (m - l)
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (wfBetaDensity_nonneg hθa hθA m l y)

/-- Inner Binomial expectation identity:
$\mathbb{E}_{L \sim \mathrm{Bin}(m, x)}[\mathcal{D}_{\theta, L}(y)] = p(m, x, y; t)$. -/
theorem neutralSampleKernel_eq_integral_binomial (θa θA : ℝ) (m : ℕ)
    (x : Set.Icc (0 : ℝ) 1) (y : ℝ) :
    neutralSampleKernel θa θA m (x : ℝ) y =
      ∫ l, wfBetaDensity θa θA m l y ∂ProbabilityTheory.binomial m x := by
  rw [ProbabilityTheory.integral_binomial, ← Nat.range_succ_eq_Iic, neutralSampleKernel_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [smul_eq_mul]

/-- Spectral Beta–Binomial series representation of the neutral Wright–Fisher transition density
$p(x, y; t) = \sum_{m=0}^{\infty} q_m^{\theta}(t)\, p(m, x, y; t)$. -/
noncomputable def neutralDensitySeries (θa θA : ℝ) (q : ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑' m : ℕ, q m * neutralSampleKernel θa θA m x y

/-- Definitional unfolding for `neutralDensitySeries`. -/
theorem neutralDensitySeries_def (θa θA : ℝ) (q : ℕ → ℝ) (x y : ℝ) :
    neutralDensitySeries θa θA q x y = ∑' m : ℕ, q m * neutralSampleKernel θa θA m x y := rfl

/-- Pointwise evaluation for `neutralDensitySeries`. -/
@[simp, grind =]
theorem neutralDensitySeries_apply (θa θA : ℝ) (q : ℕ → ℝ) (x y : ℝ) :
    neutralDensitySeries θa θA q x y = ∑' m : ℕ, q m * neutralSampleKernel θa θA m x y := rfl

/-- Griffiths–Tavaré ancestral-lineage series coefficient
$$b_k^{(t, \theta)}(m) = \frac{\theta + 2k - 1}{m!(k - m)!}
  \frac{\Gamma(\theta + m + k - 1)}{\Gamma(\theta + m)}
  \exp\!\left(-\frac{k(k + \theta - 1)t}{2}\right)$$
for total mutation rate $\theta = \theta_a + \theta_A$. -/
noncomputable def griffithsTavareCoeff (θ t : ℝ) (m k : ℕ) : ℝ :=
  ((θ + 2 * (k : ℝ) - 1) / ((m.factorial : ℝ) * ((k - m).factorial : ℝ))) *
    (Real.Gamma (θ + (m : ℝ) + (k : ℝ) - 1) / Real.Gamma (θ + (m : ℝ))) *
    Real.exp (-((k : ℝ) * ((k : ℝ) + θ - 1) * t / 2))

/-- Definitional unfolding for `griffithsTavareCoeff`. -/
theorem griffithsTavareCoeff_def (θ t : ℝ) (m k : ℕ) :
    griffithsTavareCoeff θ t m k =
      ((θ + 2 * (k : ℝ) - 1) / ((m.factorial : ℝ) * ((k - m).factorial : ℝ))) *
        (Real.Gamma (θ + (m : ℝ) + (k : ℝ) - 1) / Real.Gamma (θ + (m : ℝ))) *
        Real.exp (-((k : ℝ) * ((k : ℝ) + θ - 1) * t / 2)) := rfl

/-- Pointwise evaluation for `griffithsTavareCoeff`. -/
@[simp, grind =]
theorem griffithsTavareCoeff_apply (θ t : ℝ) (m k : ℕ) :
    griffithsTavareCoeff θ t m k =
      ((θ + 2 * (k : ℝ) - 1) / ((m.factorial : ℝ) * ((k - m).factorial : ℝ))) *
        (Real.Gamma (θ + (m : ℝ) + (k : ℝ) - 1) / Real.Gamma (θ + (m : ℝ))) *
        Real.exp (-((k : ℝ) * ((k : ℝ) + θ - 1) * t / 2)) := rfl

/-- Nonnegativity of `griffithsTavareCoeff` for $\theta > 0$ and $k \ge 1$. -/
theorem griffithsTavareCoeff_nonneg {θ : ℝ} (hθ : 0 < θ) (t : ℝ) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ griffithsTavareCoeff θ t m k := by
  rw [griffithsTavareCoeff_def]
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have h1 : 0 < θ + 2 * (k : ℝ) - 1 := by linarith
  have h2 : 0 < θ + (m : ℝ) + (k : ℝ) - 1 := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have h3 : 0 < θ + (m : ℝ) := by positivity
  exact mul_nonneg
    (mul_nonneg (div_nonneg h1.le (by positivity))
      (div_nonneg (Real.Gamma_pos_of_pos h2).le (Real.Gamma_pos_of_pos h3).le))
    (Real.exp_pos _).le

/-- Monte Carlo estimator of the neutral Wright–Fisher transition density
$p(M, x, y; t) = \frac{1}{N} \sum_{j=1}^{N} p(M^j, x, y; t)$. -/
noncomputable def neutralMCEstimator (θa θA : ℝ) (N : ℕ) (M : Fin N → ℕ) (x y : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, neutralSampleKernel θa θA (M j) x y

/-- Definitional unfolding for `neutralMCEstimator`. -/
theorem neutralMCEstimator_def (θa θA : ℝ) (N : ℕ) (M : Fin N → ℕ) (x y : ℝ) :
    neutralMCEstimator θa θA N M x y =
      (N : ℝ)⁻¹ * ∑ j : Fin N, neutralSampleKernel θa θA (M j) x y := rfl

/-- Pointwise evaluation for `neutralMCEstimator`. -/
@[simp, grind =]
theorem neutralMCEstimator_apply (θa θA : ℝ) (N : ℕ) (M : Fin N → ℕ) (x y : ℝ) :
    neutralMCEstimator θa θA N M x y =
      (N : ℝ)⁻¹ * ∑ j : Fin N, neutralSampleKernel θa θA (M j) x y := rfl

/-- Nonnegativity of `neutralMCEstimator` for $x \in [0, 1]$ and $\theta_a, \theta_A > 0$. -/
theorem neutralMCEstimator_nonneg {θa θA : ℝ} (hθa : 0 < θa) (hθA : 0 < θA) (N : ℕ)
    (M : Fin N → ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    0 ≤ neutralMCEstimator θa θA N M x y := by
  rw [neutralMCEstimator_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun j _ ↦ neutralSampleKernel_nonneg hθa hθA (M j) hx y)

/-- Linearity of Bochner integration for finite sums of real-valued integrable functions. -/
private lemma integral_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs_int : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi)
      have hsum_int : ∀ (t : Finset ι), (∀ i ∈ t, Integrable (f i) μ) →
          Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | @insert b t hb iht =>
            intro ht
            simp only [Finset.sum_insert hb]
            exact (ht b (Finset.mem_insert_self b t)).add
              (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
      simp only [Finset.sum_insert ha, integral_add ha_int (hsum_int s hs_int), ih hs_int]

/-- **Unbiasedness of `neutralMCEstimator`**: for $N \ge 1$ and Monte Carlo
samples $M_j \sim q$ on $[0, 1]$ with $\sum_{m=0}^{\infty} q_m p(m, x, y; t) < \infty$,
$\mathbb{E}[p(M, x, y; t)] = \sum_{m=0}^{\infty} q_m\, p(m, x, y; t)$. -/
theorem integral_neutralMCEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θa θA : ℝ} (hθa : 0 < θa) (hθA : 0 < θA)
    {N : ℕ} (hN : 0 < N) {M : Fin N → Ω → ℕ} {q : ℕ → ℝ}
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (y : ℝ)
    (hM_meas : ∀ j, Measurable (M j))
    (hM_pmf : ∀ j m, (μ.map (M j)).real {m} = q m)
    (hsum : Summable (fun m ↦ q m * neutralSampleKernel θa θA m x y)) :
    ∫ ω, neutralMCEstimator θa θA N (fun j ↦ M j ω) x y ∂μ =
      neutralDensitySeries θa θA q x y := by
  let g : ℕ → ℝ := fun m ↦ neutralSampleKernel θa θA m x y
  have hg_nonneg : ∀ m, 0 ≤ g m := fun m ↦ neutralSampleKernel_nonneg hθa hθA m hx y
  have hg_int_map : ∀ j, Integrable g (μ.map (M j)) := by
    intro j
    rw [← Measure.sum_smul_dirac (μ.map (M j)),
      integrable_sum_dirac_iff (fun m ↦ measure_ne_top _ _)]
    refine hsum.congr fun m ↦ ?_
    rw [← measureReal_def, hM_pmf j m, Real.norm_of_nonneg (hg_nonneg m)]
  have hg_int : ∀ j, Integrable (fun ω ↦ g (M j ω)) μ := fun j ↦
    (hg_int_map j).comp_measurable (hM_meas j)
  have hg_exp : ∀ j, ∫ ω, g (M j ω) ∂μ = neutralDensitySeries θa θA q x y := by
    intro j
    rw [← integral_map (hM_meas j).aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      MeasureTheory.integral_countable (hg_int_map j), neutralDensitySeries_def]
    refine tsum_congr fun m ↦ ?_
    rw [hM_pmf j m, smul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  calc
    ∫ ω, neutralMCEstimator θa θA N (fun j ↦ M j ω) x y ∂μ
      = (N : ℝ)⁻¹ * ∫ ω, ∑ j : Fin N, g (M j ω) ∂μ := by
          simp only [neutralMCEstimator_def, integral_const_mul, g]
    _ = (N : ℝ)⁻¹ * ∑ j : Fin N, ∫ ω, g (M j ω) ∂μ := by
          rw [integral_finset_sum_apply Finset.univ fun j _ ↦ hg_int j]
    _ = (N : ℝ)⁻¹ * ∑ _ : Fin N, neutralDensitySeries θa θA q x y := by
          simp only [hg_exp]
    _ = (N : ℝ)⁻¹ * ((N : ℝ) * neutralDensitySeries θa θA q x y) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = neutralDensitySeries θa θA q x y := inv_mul_cancel_left₀ hN_ne _

/-! ### 2. Single-Interval and Multi-Interval Unbiased Likelihood Estimators -/

/-- Deterministic Girsanov–bridge prefactor
$\exp(A(y; \vartheta) - A(x; \vartheta) - t\phi^-(\vartheta))$
in. -/
noncomputable def intervalLikelihoodFactor {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) (t x y : ℝ) (ϑ : Θ) : ℝ :=
  Real.exp (h.antideriv y ϑ - h.antideriv x ϑ - t * h.phiLower ϑ)

/-- Definitional unfolding for `intervalLikelihoodFactor`. -/
theorem intervalLikelihoodFactor_def {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) (t x y : ℝ) (ϑ : Θ) :
    intervalLikelihoodFactor h t x y ϑ =
      Real.exp (h.antideriv y ϑ - h.antideriv x ϑ - t * h.phiLower ϑ) := rfl

/-- Pointwise evaluation for `intervalLikelihoodFactor`. -/
@[simp, grind =]
theorem intervalLikelihoodFactor_apply {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) (t x y : ℝ) (ϑ : Θ) :
    intervalLikelihoodFactor h t x y ϑ =
      Real.exp (h.antideriv y ϑ - h.antideriv x ϑ - t * h.phiLower ϑ) := rfl

/-- Strict positivity of `intervalLikelihoodFactor`. -/
theorem intervalLikelihoodFactor_pos {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) (t x y : ℝ) (ϑ : Θ) :
    0 < intervalLikelihoodFactor h t x y ϑ :=
  Real.exp_pos _

/-- Parameter continuity of `intervalLikelihoodFactor` when $x, y \in [0, 1]$. -/
theorem continuous_intervalLikelihoodFactor {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) (t : ℝ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (intervalLikelihoodFactor h t x y) := by
  have heq : intervalLikelihoodFactor h t x y = fun ϑ ↦
      Real.exp (girsanovAntideriv (fun z ↦ h.η z ϑ) y -
        girsanovAntideriv (fun z ↦ h.η z ϑ) x - t * h.phiLower ϑ) := by
    ext ϑ
    rw [intervalLikelihoodFactor_def, WFAssumptions.antideriv_def, WFAssumptions.antideriv_def]
  rw [heq]
  exact Real.continuous_exp.comp
    (((h.continuous_antideriv_snd y hy).sub (h.continuous_antideriv_snd x hx)).sub
      (continuous_const.mul h.continuous_phiLower))

/-- Single-sample unbiased likelihood contribution estimator
$$L(\Lambda, \vartheta) =
  \exp\big(A(y; \vartheta) - A(x; \vartheta) - t\phi^-(\vartheta)\big)\,
  p_{\mathrm{est}}\, a_{\mathrm{est}}$$
from, combining a neutral transition-density estimator
$p_{\mathrm{est}}$ and a bridge acceptance estimator $a_{\mathrm{est}}$. -/
noncomputable def intervalLikelihoodSingle {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) (t x y pEst aEst : ℝ) (ϑ : Θ) : ℝ :=
  intervalLikelihoodFactor h t x y ϑ * (pEst * aEst)

/-- Definitional unfolding for `intervalLikelihoodSingle`. -/
theorem intervalLikelihoodSingle_def {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) (t x y pEst aEst : ℝ) (ϑ : Θ) :
    intervalLikelihoodSingle h t x y pEst aEst ϑ =
      intervalLikelihoodFactor h t x y ϑ * (pEst * aEst) := rfl

/-- Pointwise evaluation for `intervalLikelihoodSingle`. -/
@[simp, grind =]
theorem intervalLikelihoodSingle_apply {Θ : Type*} [TopologicalSpace Θ]
    (h : WFAssumptions Θ) (t x y pEst aEst : ℝ) (ϑ : Θ) :
    intervalLikelihoodSingle h t x y pEst aEst ϑ =
      intervalLikelihoodFactor h t x y ϑ * (pEst * aEst) := rfl

/-- **Unbiasedness of `intervalLikelihoodSingle`**: if the neutral
density estimator $p_{\mathrm{est}}$ and bridge acceptance estimator $a_{\mathrm{est}}$ are
independent with $\mathbb{E}[p_{\mathrm{est}}] = p_0$ and
$\mathbb{E}[a_{\mathrm{est}}] = a(x, y; \vartheta)$, then by Lemma 1
(`wfTransitionDensity_eq_neutral_mul_bridgeExp`),
$\mathbb{E}[L(\Lambda, \vartheta)] = p_{\vartheta}(x, y; t)$. -/
theorem integral_intervalLikelihoodSingle_eq {Ω Θ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace Θ] (h : WFAssumptions Θ) (ϑ : Θ) {t x y p₀ pϑ : ℝ} (ht : 0 ≤ t)
    (hpϑ : 0 < pϑ) (μBridge μNeutralBridge : Measure (WFPathSpace t))
    [IsProbabilityMeasure μBridge] [IsProbabilityMeasure μNeutralBridge]
    (hsupp : ∀ᵐ ω ∂μNeutralBridge,
      (∀ s : Set.Icc (0 : ℝ) t, ω s ∈ Set.Icc (0 : ℝ) 1) ∧
        ω ⟨0, left_mem_Icc.mpr ht⟩ = x ∧ ω ⟨t, right_mem_Icc.mpr ht⟩ = y)
    (hrn : μBridge = μNeutralBridge.withDensity (fun ω ↦ ENNReal.ofReal
      ((p₀ / pϑ) *
        Real.exp (h.antideriv (clampUnit (ω ⟨t, right_mem_Icc.mpr ht⟩)) ϑ -
          h.antideriv (clampUnit (ω ⟨0, left_mem_Icc.mpr ht⟩)) ϑ) *
        Real.exp (-∫ s in (0 : ℝ)..t,
          h.potential (clampUnit (ω (clampHorizon ht s))) ϑ))))
    {pEst aEst : Ω → ℝ} (hindep : pEst ⟂ᵢ[μ] aEst)
    (hp_int : Integrable pEst μ) (ha_int : Integrable aEst μ)
    (hp_exp : ∫ ω, pEst ω ∂μ = p₀)
    (ha_exp : ∫ ω, aEst ω ∂μ = bridgeAcceptance h ht μNeutralBridge ϑ) :
    ∫ ω, intervalLikelihoodSingle h t x y (pEst ω) (aEst ω) ϑ ∂μ = pϑ := by
  have hbridge := wfTransitionDensity_eq_neutral_mul_bridgeExp h ϑ ht hpϑ
    μBridge μNeutralBridge hsupp hrn
  have hprod : ∫ ω, pEst ω * aEst ω ∂μ = (∫ ω, pEst ω ∂μ) * (∫ ω, aEst ω ∂μ) :=
    hindep.integral_fun_mul_eq_mul_integral hp_int.aestronglyMeasurable ha_int.aestronglyMeasurable
  calc
    ∫ ω, intervalLikelihoodSingle h t x y (pEst ω) (aEst ω) ϑ ∂μ
      = intervalLikelihoodFactor h t x y ϑ * ∫ ω, pEst ω * aEst ω ∂μ := by
          simp only [intervalLikelihoodSingle_def, integral_const_mul]
    _ = intervalLikelihoodFactor h t x y ϑ * (p₀ * bridgeAcceptance h ht μNeutralBridge ϑ) := by
          rw [hprod, hp_exp, ha_exp]
    _ = pϑ := by
          rw [hbridge, intervalLikelihoodFactor_def]
          ring

/-- Monte Carlo estimator of a single transition likelihood contribution
$L_N(\vartheta) = \frac{1}{N} \sum_{j=1}^{N} L(\Lambda^j, \vartheta)$. -/
noncomputable def intervalLikelihoodMC {Λ Θ : Type*} (L : Λ → Θ → ℝ) (N : ℕ)
    (samples : Fin N → Λ) (ϑ : Θ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, L (samples j) ϑ

/-- Definitional unfolding for `intervalLikelihoodMC`. -/
theorem intervalLikelihoodMC_def {Λ Θ : Type*} (L : Λ → Θ → ℝ) (N : ℕ)
    (samples : Fin N → Λ) (ϑ : Θ) :
    intervalLikelihoodMC L N samples ϑ = (N : ℝ)⁻¹ * ∑ j : Fin N, L (samples j) ϑ := rfl

/-- Pointwise evaluation for `intervalLikelihoodMC`. -/
@[simp, grind =]
theorem intervalLikelihoodMC_apply {Λ Θ : Type*} (L : Λ → Θ → ℝ) (N : ℕ)
    (samples : Fin N → Λ) (ϑ : Θ) :
    intervalLikelihoodMC L N samples ϑ = (N : ℝ)⁻¹ * ∑ j : Fin N, L (samples j) ϑ := rfl

/-- **Unbiasedness of `intervalLikelihoodMC`**: for $N \ge 1$, if each
Monte Carlo replicate $L(\Lambda^j, \vartheta)$ is integrable with expectation `target`, then
$\mathbb{E}[L_N(\vartheta)] = \mathrm{target}$. -/
theorem integral_intervalLikelihoodMC_eq {Ω Λ Θ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : Λ → Θ → ℝ} {N : ℕ} (hN : 0 < N) {samples : Fin N → Ω → Λ} (ϑ : Θ) {target : ℝ}
    (hint : ∀ j, Integrable (fun ω ↦ L (samples j ω) ϑ) μ)
    (hunbiased : ∀ j, ∫ ω, L (samples j ω) ϑ ∂μ = target) :
    ∫ ω, intervalLikelihoodMC L N (fun j ↦ samples j ω) ϑ ∂μ = target := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  calc
    ∫ ω, intervalLikelihoodMC L N (fun j ↦ samples j ω) ϑ ∂μ
      = (N : ℝ)⁻¹ * ∫ ω, ∑ j : Fin N, L (samples j ω) ϑ ∂μ := by
          simp only [intervalLikelihoodMC_def, integral_const_mul]
    _ = (N : ℝ)⁻¹ * ∑ j : Fin N, ∫ ω, L (samples j ω) ϑ ∂μ := by
          rw [integral_finset_sum_apply Finset.univ fun j _ ↦ hint j]
    _ = (N : ℝ)⁻¹ * ((N : ℝ) * target) := by
          simp [hunbiased, Finset.sum_const, nsmul_eq_mul]
    _ = target := inv_mul_cancel_left₀ hN_ne _

/-- Full multi-interval Monte Carlo likelihood estimator across $n$ observation intervals
$\mathcal{L}_N^n(\vartheta) =
  \prod_{i=1}^{n} \frac{1}{N} \sum_{j=1}^{N} L^i(\Lambda^{i,j}, \vartheta)$. -/
noncomputable def fullLikelihoodMC {Λ Θ : Type*} (n : ℕ) (L : Fin n → Λ → Θ → ℝ) (N : ℕ)
    (samples : Fin n → Fin N → Λ) (ϑ : Θ) : ℝ :=
  ∏ i : Fin n, intervalLikelihoodMC (L i) N (samples i) ϑ

/-- Definitional unfolding for `fullLikelihoodMC`. -/
theorem fullLikelihoodMC_def {Λ Θ : Type*} (n : ℕ) (L : Fin n → Λ → Θ → ℝ) (N : ℕ)
    (samples : Fin n → Fin N → Λ) (ϑ : Θ) :
    fullLikelihoodMC n L N samples ϑ =
      ∏ i : Fin n, intervalLikelihoodMC (L i) N (samples i) ϑ := rfl

/-- Pointwise evaluation for `fullLikelihoodMC`. -/
@[simp, grind =]
theorem fullLikelihoodMC_apply {Λ Θ : Type*} (n : ℕ) (L : Fin n → Λ → Θ → ℝ) (N : ℕ)
    (samples : Fin n → Fin N → Λ) (ϑ : Θ) :
    fullLikelihoodMC n L N samples ϑ =
      ∏ i : Fin n, intervalLikelihoodMC (L i) N (samples i) ϑ := rfl

/-- **Unbiasedness of `fullLikelihoodMC`**: when the
interval estimators $L_N^i(\vartheta)$ are mutually independent across observation intervals
$i \in \{0, \dots, n-1\}$ and each replicate $L^i(\Lambda^{i,j}, \vartheta)$ has expectation
$\mathrm{target}_i$,
$\mathbb{E}[\mathcal{L}_N^n(\vartheta)] = \prod_{i=0}^{n-1} \mathrm{target}_i$. -/
theorem integral_fullLikelihoodMC_eq {Ω Λ Θ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n N : ℕ} (hN : 0 < N) {L : Fin n → Λ → Θ → ℝ} {samples : Fin n → Fin N → Ω → Λ}
    (ϑ : Θ) {target : Fin n → ℝ}
    (hindep : iIndepFun
      (fun i ω ↦ intervalLikelihoodMC (L i) N (fun j ↦ samples i j ω) ϑ) μ)
    (hint : ∀ i j, Integrable (fun ω ↦ L i (samples i j ω) ϑ) μ)
    (hunbiased : ∀ i j, ∫ ω, L i (samples i j ω) ϑ ∂μ = target i) :
    ∫ ω, fullLikelihoodMC n L N (fun i j ↦ samples i j ω) ϑ ∂μ = ∏ i : Fin n, target i := by
  have hmeas : ∀ i, AEStronglyMeasurable
      (fun ω ↦ intervalLikelihoodMC (L i) N (fun j ↦ samples i j ω) ϑ) μ :=
    fun i ↦ ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hint i j).aestronglyMeasurable).const_mul (N : ℝ)⁻¹)
  calc
    ∫ ω, fullLikelihoodMC n L N (fun i j ↦ samples i j ω) ϑ ∂μ
      = ∏ i : Fin n, ∫ ω, intervalLikelihoodMC (L i) N (fun j ↦ samples i j ω) ϑ ∂μ :=
          hindep.integral_fun_prod_eq_prod_integral hmeas
    _ = ∏ i : Fin n, target i :=
          Finset.prod_congr rfl fun i _ ↦
            integral_intervalLikelihoodMC_eq hN ϑ (hint i) (hunbiased i)

/-! ### 3. Theoretical Guarantees: Banach SLLN, Uniform Convergence, and MC-MLE Consistency -/

/-- **Theorem 1**: Strong Law of Large Numbers in a separable Banach
space $E$. For pairwise independent, identically distributed integrable random elements
$(X_j)_{j \in \mathbb{N}}$ in $E$ with Bochner expectation $\mathbb{E}[X_0]$,
$\lim_{N \to \infty} \left\|\frac{1}{N} \sum_{j=0}^{N-1} X_j - \mathbb{E}[X_0]\right\| = 0$
almost surely. -/
theorem banach_strong_law_ae {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} (hint : Integrable (X 0) μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ‖(N : ℝ)⁻¹ • (∑ j ∈ Finset.range N, X j ω) - μ[X 0]‖)
      atTop (𝓝 0) := by
  let _ := ‹SeparableSpace E›
  filter_upwards [ProbabilityTheory.strong_law_ae X hint hindep hident] with ω hω
  exact tendsto_iff_norm_sub_tendsto_zero.mp hω

/-- Zero-mean specialization of Theorem 1: when $\mathbb{E}[X_0] = 0$,
$\lim_{N \to \infty} \left\|\frac{1}{N} \sum_{j=0}^{N-1} X_j\right\| = 0$ almost surely. -/
theorem banach_strong_law_ae_of_mean_zero {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} (hint : Integrable (X 0) μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hmean : μ[X 0] = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ‖(N : ℝ)⁻¹ • (∑ j ∈ Finset.range N, X j ω)‖)
      atTop (𝓝 0) := by
  filter_upwards [banach_strong_law_ae hint hindep hident] with ω hω
  simpa only [hmean, sub_zero] using hω

/-- Bochner expectation in $C(K, \mathbb{R})$ commutes with pointwise evaluation at
$\vartheta \in K$: $(\mathbb{E}[L])(\vartheta) = \mathbb{E}[L(\vartheta)]$. -/
theorem expectation_continuousMap_apply {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace K] [CompactSpace K] {L : Ω → C(K, ℝ)} (hf : Integrable L μ) (ϑ : K) :
    (∫ ω, L ω ∂μ) ϑ = ∫ ω, L ω ϑ ∂μ := by
  change (ContinuousMap.evalCLM ℝ ϑ) (∫ ω, L ω ∂μ) =
    ∫ ω, (ContinuousMap.evalCLM ℝ ϑ) (L ω) ∂μ
  exact ((ContinuousMap.evalCLM ℝ ϑ).integral_comp_comm hf).symm

/-- Integrability in $C(K, \mathbb{R})$ from almost-sure strong measurability and domination by
an integrable real-valued envelope $\kappa(\omega) \ge 0$ (accommodating the factor
$p(M, x, y; t)$ in Corollary 1). -/
theorem integrable_continuousMap_of_norm_bound {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace K] [CompactSpace K] {L : Ω → C(K, ℝ)} {κ : Ω → ℝ}
    (hL_meas : AEStronglyMeasurable L μ) (hκ_int : Integrable κ μ)
    (hκ_nonneg : ∀ᵐ ω ∂μ, 0 ≤ κ ω)
    (hbound : ∀ᵐ ω ∂μ, ∀ ϑ : K, |L ω ϑ| ≤ κ ω) :
    Integrable L μ := by
  refine hκ_int.mono' hL_meas ?_
  filter_upwards [hκ_nonneg, hbound] with ω hκ0 hb
  exact (ContinuousMap.norm_le (L ω) hκ0).mpr fun ϑ ↦ by
    simpa only [Real.norm_eq_abs] using hb ϑ

/-- **Corollary 1 (single-interval uniform SLLN in $C(K, \mathbb{R})$)**: on a compact metric
parameter space $K$, the Monte Carlo likelihood estimator $L_N(\cdot) \in C(K, \mathbb{R})$
converges almost surely in supremum norm to $L(\cdot) = \mathbb{E}[L(\Lambda, \cdot)]$. -/
theorem ae_uniform_tendsto_intervalLikelihood {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MetricSpace K] [CompactSpace K]
    {L : Ω → C(K, ℝ)} {LSeq : ℕ → Ω → C(K, ℝ)}
    (hint : Integrable L μ)
    (hindep : Pairwise fun i j ↦ IndepFun (LSeq i) (LSeq j) μ)
    (hident : ∀ j, IdentDistrib (LSeq j) L μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦
      ‖(N : ℝ)⁻¹ • (∑ j ∈ Finset.range N, LSeq j ω) - ∫ ω', L ω' ∂μ‖) atTop (𝓝 0) := by
  have _ : SeparableSpace C(K, ℝ) := ContinuousMap.instSeparableSpace
  have hint0 : Integrable (LSeq 0) μ := (hident 0).integrable_iff.mpr hint
  have hmean0 : μ[LSeq 0] = ∫ ω', L ω' ∂μ := (hident 0).integral_eq
  filter_upwards [banach_strong_law_ae hint0 hindep fun j ↦ (hident j).trans (hident 0).symm]
    with ω hω
  simpa only [hmean0] using hω

/-- Pointwise-supremum form of Corollary 1: almost surely, for every $\varepsilon > 0$ and all
sufficiently large $N$,
$\sup_{\vartheta \in K} \left|\frac{1}{N}\sum_{j=0}^{N-1} L(\Lambda^j, \vartheta) -
  \mathbb{E}[L(\Lambda, \vartheta)]\right| < \varepsilon$. -/
theorem ae_uniform_tendsto_intervalLikelihood_eval {Ω K : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [MetricSpace K] [CompactSpace K]
    {L : Ω → C(K, ℝ)} {LSeq : ℕ → Ω → C(K, ℝ)}
    (hint : Integrable L μ)
    (hindep : Pairwise fun i j ↦ IndepFun (LSeq i) (LSeq j) μ)
    (hident : ∀ j, IdentDistrib (LSeq j) L μ μ) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ ϑ : K,
      |(N : ℝ)⁻¹ * (∑ j ∈ Finset.range N, LSeq j ω ϑ) - ∫ ω', L ω' ϑ ∂μ| < ε := by
  filter_upwards [ae_uniform_tendsto_intervalLikelihood hint hindep hident] with ω hω ε hε
  filter_upwards [hω.eventually (gt_mem_nhds hε)] with N hN ϑ
  have hpt :
      |(N : ℝ)⁻¹ * (∑ j ∈ Finset.range N, LSeq j ω ϑ) - ∫ ω', L ω' ϑ ∂μ| =
        ‖((N : ℝ)⁻¹ • (∑ j ∈ Finset.range N, LSeq j ω) - ∫ ω', L ω' ∂μ) ϑ‖ := by
    rw [Real.norm_eq_abs, ← expectation_continuousMap_apply hint ϑ]
    simp [ContinuousMap.coe_smul, ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]
  rw [hpt]
  exact (ContinuousMap.norm_coe_le_norm _ ϑ).trans_lt hN

/-- Convergence of finite products in a topological ring along a sequence. -/
private lemma tendsto_finset_prod_seq {ι R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (s : Finset ι) {f : ι → ℕ → R} {g : ι → R}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun N : ℕ ↦ ∏ i ∈ s, f i N) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Uniform convergence of the full $n$-interval Monte Carlo likelihood**:
$$\lim_{N \to \infty} \sup_{\vartheta \in K} |\mathcal{L}_N^n(\vartheta) - \mathcal{L}^n(\vartheta)|
  = 0 \quad \text{a.s.},$$
where $\mathcal{L}_N^n(\vartheta) = \prod_{i=0}^{n-1} L_N^i(\vartheta)$ and
$\mathcal{L}^n(\vartheta) = \prod_{i=0}^{n-1} \mathbb{E}[L^i(\Lambda^i, \vartheta)]$. -/
theorem ae_uniform_tendsto_fullLikelihood {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MetricSpace K] [CompactSpace K] {n : ℕ}
    {L : Fin n → Ω → C(K, ℝ)} {LSeq : Fin n → ℕ → Ω → C(K, ℝ)}
    (hint : ∀ i, Integrable (L i) μ)
    (hindep : ∀ i, Pairwise fun j₁ j₂ ↦ IndepFun (LSeq i j₁) (LSeq i j₂) μ)
    (hident : ∀ i j, IdentDistrib (LSeq i j) (L i) μ μ) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ ϑ : K,
      |(∏ i : Fin n, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, LSeq i j ω ϑ) -
        (∏ i : Fin n, ∫ ω', L i ω' ϑ ∂μ)| < ε := by
  have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n,
      Tendsto (fun N : ℕ ↦
        (N : ℝ)⁻¹ • (∑ j ∈ Finset.range N, LSeq i j ω)) atTop (𝓝 (∫ ω', L i ω' ∂μ)) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [ae_uniform_tendsto_intervalLikelihood (hint i) (hindep i) (hident i)]
      with ω hω
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hω
  filter_upwards [hall] with ω hω ε hε
  have hprod :
      Tendsto (fun N : ℕ ↦ ∏ i : Fin n, (N : ℝ)⁻¹ • (∑ j ∈ Finset.range N, LSeq i j ω))
        atTop (𝓝 (∏ i : Fin n, ∫ ω', L i ω' ∂μ)) :=
    tendsto_finset_prod_seq Finset.univ fun i _ ↦ hω i
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hprod
  filter_upwards [hnorm.eventually (gt_mem_nhds hε)] with N hN ϑ
  have hpt :
      |(∏ i : Fin n, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, LSeq i j ω ϑ) -
        (∏ i : Fin n, ∫ ω', L i ω' ϑ ∂μ)| =
        ‖((∏ i : Fin n, (N : ℝ)⁻¹ • (∑ j ∈ Finset.range N, LSeq i j ω)) -
          (∏ i : Fin n, ∫ ω', L i ω' ∂μ)) ϑ‖ := by
    rw [Real.norm_eq_abs]
    simp [ContinuousMap.coe_prod, ContinuousMap.coe_smul, ContinuousMap.coe_sum,
      Finset.sum_apply, smul_eq_mul, expectation_continuousMap_apply (hint _)]
  rw [hpt]
  exact (ContinuousMap.norm_coe_le_norm _ ϑ).trans_lt hN

/-- **Corollary 2 (strong consistency of the Monte Carlo MLE)**: on a compact metric parameter
space $K$, if $\vartheta^n \in K$ is the unique maximizer of the exact $n$-interval likelihood
$\mathcal{L}^n(\vartheta) = \prod_{i=0}^{n-1} \mathbb{E}[L^i(\Lambda^i, \vartheta)]$ on $K$,
and $(\vartheta_N^n)_{N \in \mathbb{N}}$ is any sequence of empirical maximizers of
$\mathcal{L}_N^n(\vartheta)$ on $K$, then $\lim_{N \to \infty} \vartheta_N^n = \vartheta^n$
almost surely. -/
theorem ae_tendsto_mcMLE_of_unique_maximizer {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MetricSpace K] [CompactSpace K] {n : ℕ}
    {L : Fin n → Ω → C(K, ℝ)} {LSeq : Fin n → ℕ → Ω → C(K, ℝ)}
    {ϑStar : K} {ϑHat : ℕ → Ω → K}
    (hint : ∀ i, Integrable (L i) μ)
    (hindep : ∀ i, Pairwise fun j₁ j₂ ↦ IndepFun (LSeq i j₁) (LSeq i j₂) μ)
    (hident : ∀ i j, IdentDistrib (LSeq i j) (L i) μ μ)
    (hunique : ∀ ϑ : K, ϑ ≠ ϑStar →
      (∏ i : Fin n, ∫ ω', L i ω' ϑ ∂μ) < ∏ i : Fin n, ∫ ω', L i ω' ϑStar ∂μ)
    (hmax : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop,
      IsEmpiricalMaximizerOn Set.univ
        (fun ϑ : K ↦ ∏ i : Fin n, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, LSeq i j ω ϑ)
        (ϑHat N ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ϑHat N ω) atTop (𝓝 ϑStar) := by
  let Q : K → ℝ := fun ϑ ↦ ∏ i : Fin n, ∫ ω', L i ω' ϑ ∂μ
  have hQ_cont : ContinuousOn Q Set.univ := by
    have hc : Continuous Q := by
      have hprod_eq : Q = fun ϑ ↦ ∏ i ∈ Finset.univ, (∫ ω', L i ω' ∂μ) ϑ := by
        ext ϑ
        simp only [Q]
        exact Finset.prod_congr rfl fun i _ ↦ (expectation_continuousMap_apply (hint i) ϑ).symm
      rw [hprod_eq]
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
          simp only [Finset.prod_insert ha]
          exact (∫ ω', L a ω' ∂μ).continuous.mul ih
    exact hc.continuousOn
  have hQ_ident : IsKLIdentifiableOn Set.univ Q ϑStar :=
    ⟨Set.mem_univ ϑStar, fun ϑ _ hne ↦ hunique ϑ hne⟩
  have hunif : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ ϑ ∈ (Set.univ : Set K),
      |(∏ i : Fin n, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, LSeq i j ω ϑ) - Q ϑ| < ε := by
    filter_upwards [ae_uniform_tendsto_fullLikelihood hint hindep hident] with ω hω ε hε
    filter_upwards [hω ε hε] with N hN ϑ _
    exact hN ϑ
  exact ProbabilityTheory.ae_tendsto_of_ae_uniform_tendsto_of_isEmpiricalMaximizerOn
    isCompact_univ hQ_cont hQ_ident hunif hmax

/-! ### 4. Non-Vacuous MC-MLE Consistency Witness on `[-1, 1]` -/

/-- Concrete strictly log-concave likelihood curve $\vartheta \mapsto \exp(-\vartheta^2)$
in $C([-1, 1], \mathbb{R})$ attaining its unique global maximum at $\vartheta^* = 0$. -/
noncomputable def gaussianBumpLikelihoodCurve : C(Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun ϑ := Real.exp (-((ϑ : ℝ) ^ 2))
  continuous_toFun := by fun_prop

/-- Non-vacuity witness showing that the hypotheses of `ae_uniform_tendsto_fullLikelihood` and
`ae_tendsto_mcMLE_of_unique_maximizer` are jointly inhabited on the nontrivial compact parameter
space $K = [-1, 1]$ with unique maximizer $\vartheta^* = 0$. -/
theorem exists_mcMLE_consistency_witness :
    ∃ (L : Fin 1 → Unit → C(Set.Icc (-1 : ℝ) 1, ℝ))
      (LSeq : Fin 1 → ℕ → Unit → C(Set.Icc (-1 : ℝ) 1, ℝ))
      (ϑStar : Set.Icc (-1 : ℝ) 1) (ϑHat : ℕ → Unit → Set.Icc (-1 : ℝ) 1),
      (∀ i, Integrable (L i) (Measure.dirac ())) ∧
      (∀ i, Pairwise fun j₁ j₂ ↦ IndepFun (LSeq i j₁) (LSeq i j₂) (Measure.dirac ())) ∧
      (∀ i j, IdentDistrib (LSeq i j) (L i) (Measure.dirac ()) (Measure.dirac ())) ∧
      (∀ ϑ : Set.Icc (-1 : ℝ) 1, ϑ ≠ ϑStar →
        (∏ i : Fin 1, ∫ ω', L i ω' ϑ ∂Measure.dirac ()) <
          ∏ i : Fin 1, ∫ ω', L i ω' ϑStar ∂Measure.dirac ()) ∧
      (∀ᵐ ω ∂Measure.dirac (), Tendsto (fun N : ℕ ↦ ϑHat N ω) atTop (𝓝 ϑStar)) := by
  let L : Fin 1 → Unit → C(Set.Icc (-1 : ℝ) 1, ℝ) := fun _ _ ↦ gaussianBumpLikelihoodCurve
  let LSeq : Fin 1 → ℕ → Unit → C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    fun _ _ _ ↦ gaussianBumpLikelihoodCurve
  let ϑStar : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let ϑHat : ℕ → Unit → Set.Icc (-1 : ℝ) 1 := fun _ _ ↦ ϑStar
  have hint : ∀ i, Integrable (L i) (Measure.dirac ()) := fun _ ↦ integrable_const _
  have hindep :
      ∀ i, Pairwise fun j₁ j₂ ↦ IndepFun (LSeq i j₁) (LSeq i j₂) (Measure.dirac ()) :=
    fun _ _ _ _ ↦ ProbabilityTheory.indepFun_const_left _ _
  have hident : ∀ i j, IdentDistrib (LSeq i j) (L i) (Measure.dirac ()) (Measure.dirac ()) :=
    fun _ _ ↦ IdentDistrib.refl aemeasurable_const
  have hunique : ∀ ϑ : Set.Icc (-1 : ℝ) 1, ϑ ≠ ϑStar →
      (∏ i : Fin 1, ∫ ω', L i ω' ϑ ∂Measure.dirac ()) <
        ∏ i : Fin 1, ∫ ω', L i ω' ϑStar ∂Measure.dirac () := by
    intro ϑ hne
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, integral_dirac,
      L, gaussianBumpLikelihoodCurve, ContinuousMap.coe_mk, ϑStar, neg_zero, sq, mul_zero,
      Real.exp_zero, Real.exp_lt_one_iff, Left.neg_neg_iff]
    have hval : (ϑ : ℝ) ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
    exact mul_self_pos.mpr hval
  have hmax : ∀ᵐ ω ∂Measure.dirac (), ∀ᶠ N : ℕ in atTop,
      IsEmpiricalMaximizerOn Set.univ
        (fun ϑ : Set.Icc (-1 : ℝ) 1 ↦
          ∏ i : Fin 1, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, LSeq i j ω ϑ)
        (ϑHat N ω) := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N _
    refine ⟨Set.mem_univ _, fun ϑ _ ↦ ?_⟩
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, LSeq, gaussianBumpLikelihoodCurve, ContinuousMap.coe_mk,
      ϑHat, ϑStar, sq, mul_zero, neg_zero, Real.exp_zero]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)) hN_nonneg
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_self_nonneg (ϑ : ℝ)])
  exact ⟨L, LSeq, ϑStar, ϑHat, hint, hindep, hident, hunique,
    ae_tendsto_mcMLE_of_unique_maximizer hint hindep hident hunique hmax⟩

end Papers.arxiv_2303_05390
