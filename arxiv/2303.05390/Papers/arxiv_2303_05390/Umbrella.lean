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
public import Papers.arxiv_2303_05390.ErrataCounterexamples
public import Papers.arxiv_2303_05390.ExamplesAndMultidim
public import Papers.arxiv_2303_05390.LikelihoodConsistency
public import Papers.arxiv_2303_05390.RejectionSampling

/-!
# Unbiased Likelihood Estimation of Wright–Fisher Diffusion Processes (`arXiv:2303.05390`)

Root module for the Lean 4 formalization of Celia García-Pareja and Fabio Nobile,
*Unbiased likelihood estimation of Wright-Fisher diffusion processes* (`arXiv:2303.05390`,
compiled source `UnbiasedEstimation_CWFd.tex`).

## Formalized Modules

* `Papers.arxiv_2303_05390.Defs`: scalar Wright–Fisher drift decomposition, Itô–Girsanov
  potential $\phi(x; \vartheta)$ and antiderivative $A(x; \vartheta)$, standing regularity
  assumptions (1–4), Itô–Girsanov generator identity, diffusion-bridge transition density
  factorization (Lemma 1), and a non-neutral bridge witness.
* `Papers.arxiv_2303_05390.RejectionSampling`: marked Poisson point processes on
  $[0, t] \times [0, 1]$, exact rejection acceptance indicator (Algorithm `\label{alg:CWFdiff}`),
  Rao–Blackwellized conditional estimator, and Simultaneous Acceptance
  Method (SAM) thinned indicator and multi-sample estimator.
* `Papers.arxiv_2303_05390.LikelihoodConsistency`: neutral Beta–Binomial transition density and
  Monte Carlo estimator, single- and $n$-interval
  unbiased likelihood estimators,
  separable Banach-space Strong Law of Large Numbers (Theorem 1),
  almost-sure uniform convergence in $C(K, \mathbb{R})$ (Corollary 1),
  and strong consistency of the Monte Carlo MLE (Corollary 2).
* `Papers.arxiv_2303_05390.ExamplesAndMultidim`: diploid and haploid Wright–Fisher specialization
  with exact quadratic envelopes (Section 4) and multidimensional
  coupled Wright–Fisher diffusion on $[0, 1]^L$ (Section 5).
* `Papers.arxiv_2303_05390.ErrataCounterexamples`: compiling counterexamples on canonical
  carriers for the four source discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2303_05390.wf_end_to_end_unbiased_consistent_mcMLE`: unified end-to-end
  theorem composing Beta–Binomial neutral density estimation, SAM bridge acceptance estimation,
  Lemma 1 bridge factorization, uniform likelihood convergence in $C(K, \mathbb{R})$, and strong
  consistency of the Monte Carlo maximum likelihood estimator under standard Lean axioms.

## Source correspondence

Covers all compiled mathematical definitions, lemmas, algorithms, theorems, corollaries, and
model instantiations of `UnbiasedEstimation_CWFd.tex`
(`arXiv:2303.05390`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers.arxiv_2303_05390.ErrataCounterexamples`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2303_05390

/-- **End-to-end unbiasedness and strong consistency of the Wright–Fisher Monte Carlo MLE**:
combining the Beta–Binomial neutral density estimator (`neutralSampleKernel`), the SAM bridge
acceptance estimator (`samSingleEstimator`), and Lemma 1
(`wfTransitionDensity_eq_neutral_mul_bridgeExp`), each single-sample interval estimator has
expectation equal to the true transition density $p_\vartheta(x_i, y_i; t_i)$, the $n$-interval
product Monte Carlo likelihood
$\mathcal{L}_N^n(\vartheta) = \prod_{i=0}^{n-1} \frac{1}{N} \sum_{j=0}^{N-1} L^i(\Lambda^{i,j},
\vartheta)$ converges uniformly on compact $K$ to $\mathcal{L}^n(\vartheta)$ almost surely, and
any sequence of empirical maximizers $\vartheta_N^n$ converges almost surely to the unique
maximum likelihood parameter $\vartheta^n \in K$. -/
theorem wf_end_to_end_unbiased_consistent_mcMLE {Ω K : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [MetricSpace K] [CompactSpace K]
    (h : WFAssumptions K) {n : ℕ}
    {t x y p₀ : Fin n → ℝ} {pϑ : Fin n → K → ℝ}
    (ht : ∀ i, 0 < t i)
    (hpϑ : ∀ i ϑ, 0 < pϑ i ϑ)
    (μBridge : ∀ i : Fin n, K → Measure (WFPathSpace (t i)))
    (μNeutralBridge : ∀ i : Fin n, Measure (WFPathSpace (t i)))
    [∀ i ϑ, IsProbabilityMeasure (μBridge i ϑ)]
    [∀ i, IsProbabilityMeasure (μNeutralBridge i)]
    (hsupp : ∀ i, ∀ᵐ ω ∂(μNeutralBridge i),
      (∀ s : Set.Icc (0 : ℝ) (t i), ω s ∈ Set.Icc (0 : ℝ) 1) ∧
        ω ⟨0, left_mem_Icc.mpr (ht i).le⟩ = x i ∧
        ω ⟨t i, right_mem_Icc.mpr (ht i).le⟩ = y i)
    (hrn : ∀ i ϑ, μBridge i ϑ = (μNeutralBridge i).withDensity (fun ω ↦ ENNReal.ofReal
      ((p₀ i / pϑ i ϑ) *
        Real.exp (h.antideriv (clampUnit (ω ⟨t i, right_mem_Icc.mpr (ht i).le⟩)) ϑ -
          h.antideriv (clampUnit (ω ⟨0, left_mem_Icc.mpr (ht i).le⟩)) ϑ) *
        Real.exp (-∫ s in (0 : ℝ)..(t i),
          h.potential (clampUnit (ω (clampHorizon (ht i).le s))) ϑ))))
    {L : Fin n → Ω → C(K, ℝ)} {LSeq : Fin n → ℕ → Ω → C(K, ℝ)}
    {ϑStar : K} {ϑHat : ℕ → Ω → K}
    (hint : ∀ i, Integrable (L i) μ)
    (hindep : ∀ i, Pairwise fun j₁ j₂ ↦ IndepFun (LSeq i j₁) (LSeq i j₂) μ)
    (hident : ∀ i j, IdentDistrib (LSeq i j) (L i) μ μ)
    (hunbiased : ∀ i ϑ, (∫ ω', L i ω' ϑ ∂μ) = pϑ i ϑ)
    (hunique : ∀ ϑ : K, ϑ ≠ ϑStar →
      (∏ i : Fin n, pϑ i ϑ) < ∏ i : Fin n, pϑ i ϑStar)
    (hmax : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop,
      IsEmpiricalMaximizerOn Set.univ
        (fun ϑ : K ↦ ∏ i : Fin n, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, LSeq i j ω ϑ)
        (ϑHat N ω)) :
    (∀ i ϑ, pϑ i ϑ = p₀ i *
      Real.exp (h.antideriv (y i) ϑ - h.antideriv (x i) ϑ - t i * h.phiLower ϑ) *
      bridgeAcceptance h (ht i).le (μNeutralBridge i) ϑ) ∧
    (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ ϑ : K,
      |(∏ i : Fin n, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, LSeq i j ω ϑ) -
        ∏ i : Fin n, pϑ i ϑ| < ε) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ϑHat N ω) atTop (𝓝 ϑStar)) := by
  have hbridge : ∀ i ϑ, pϑ i ϑ = p₀ i *
      Real.exp (h.antideriv (y i) ϑ - h.antideriv (x i) ϑ - t i * h.phiLower ϑ) *
      bridgeAcceptance h (ht i).le (μNeutralBridge i) ϑ :=
    fun i ϑ ↦ wfTransitionDensity_eq_neutral_mul_bridgeExp h ϑ (ht i).le (hpϑ i ϑ)
      (μBridge i ϑ) (μNeutralBridge i) (hsupp i) (hrn i ϑ)
  have hunif_raw := ae_uniform_tendsto_fullLikelihood hint hindep hident
  have hunif : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ ϑ : K,
      |(∏ i : Fin n, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, LSeq i j ω ϑ) -
        ∏ i : Fin n, pϑ i ϑ| < ε := by
    filter_upwards [hunif_raw] with ω hω ε hε
    filter_upwards [hω ε hε] with N hN ϑ
    have hprod_eq : (∏ i : Fin n, ∫ ω', L i ω' ϑ ∂μ) = ∏ i : Fin n, pϑ i ϑ :=
      Finset.prod_congr rfl fun i _ ↦ hunbiased i ϑ
    simpa only [hprod_eq] using hN ϑ
  have hunique_exp : ∀ ϑ : K, ϑ ≠ ϑStar →
      (∏ i : Fin n, ∫ ω', L i ω' ϑ ∂μ) < ∏ i : Fin n, ∫ ω', L i ω' ϑStar ∂μ := by
    intro ϑ hne
    have h1 : (∏ i : Fin n, ∫ ω', L i ω' ϑ ∂μ) = ∏ i : Fin n, pϑ i ϑ :=
      Finset.prod_congr rfl fun i _ ↦ hunbiased i ϑ
    have h2 : (∏ i : Fin n, ∫ ω', L i ω' ϑStar ∂μ) = ∏ i : Fin n, pϑ i ϑStar :=
      Finset.prod_congr rfl fun i _ ↦ hunbiased i ϑStar
    rw [h1, h2]
    exact hunique ϑ hne
  exact ⟨hbridge, hunif,
    ae_tendsto_mcMLE_of_unique_maximizer hint hindep hident hunique_exp hmax⟩

end Papers.arxiv_2303_05390
