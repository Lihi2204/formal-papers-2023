# Formalization of *A Brief Introduction To Splitting Of Primes Over Number Fields* (`arXiv:2307.12175v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Subham De's expository and analytic-algebraic number theory paper on Dirichlet series, Dedekind zeta functions, polar density, and the splitting of primes in finite extensions of number fields.

## Formalization Notes

The notes below record two localized proof-step inaccuracies in Subham De, *"A Brief Introduction To Splitting Of Primes Over Number Fields"*, `arXiv:2307.12175v2` (`main.tex`). Both affected statements (`thm3` and `lemma3`) remain true and are proved in full in [`SplittingDensity.lean`](Papers/arxiv_2307_12175/SplittingDensity.lean).

---

### 1. Proof of Theorem 4.2.1 (`\label{thm3}`, `main.tex:473–476`)

#### Source location & claim
In Section 4.2, proof of Theorem 4.2.1 (`arXiv:2307.12175v2`, `main.tex:443–445`, `473–476`), the paper defines
$$\mathcal{A} = \{\mathfrak{p} \subset \mathcal{O}_K \mid \mathfrak{p} \text{ is prime and splits completely in } L\}, \qquad \mathcal{B} = \{\wp \subset \mathcal{O}_L \mid \wp \mid \mathfrak{p} \text{ for some } \mathfrak{p} \in \mathcal{A}\},$$
and then writes:
> *"Here, we clearly observe that, $\wp \in \mathcal{B} \implies \mathcal{N}(\wp)$ is prime, and this statement holds for all primes $\wp$ except finitely many, which are ramified over $K$."*

#### Note
This assertion conflates unramified primes with primes of prime norm (or primes lying over $\mathcal{A}$). There are infinitely many primes $\wp \subset \mathcal{O}_L$ that are unramified over $K$ yet lie outside $\mathcal{B}$ (and have composite norm $\mathcal{N}(\wp) = \mathcal{N}(\mathfrak{p})^{f(\wp/\mathfrak{p})}$ whenever the inertia degree $f(\wp/\mathfrak{p}) > 1$).

Specifically, take $K = \mathbb{Q}$ and $L = \mathbb{Q}(\zeta_4) = \mathbb{Q}(i)$. Any prime ideal $\wp \subset \mathcal{O}_L$ lying over $(3) \subset \mathbb{Z}$ is unramified over $\mathbb{Q}$ because $3 \nmid 4$, yet $3 \equiv 3 \not\equiv 1 \pmod{4}$ remains inert in $\mathbb{Q}(i)$ with inertia degree $f(\wp/(3)) = 2$ and norm $\mathcal{N}(\wp) = 9$, so $\wp \notin \mathcal{B}$.

#### Lean counterexample & repaired proof
- **Counterexample**: `Papers.arxiv_2307_12175.erratum_thm3_proof_counterexample` in [`SplittingDensity.lean`](Papers/arxiv_2307_12175/SplittingDensity.lean) constructs an explicit height-one prime `wp` of `𝓞 (CyclotomicField 4 ℚ)` lying over `(3 : ℤ)` and proves both `Algebra.IsUnramifiedAt (𝓞 ℚ) wp.asIdeal` and `wp ∉ primesOverSet ℚ (CyclotomicField 4 ℚ) (splitsCompletelyPrimes ℚ (CyclotomicField 4 ℚ))`.
- **Amended proof**: If $\wp \subset \mathcal{O}_L$ lies over $\mathfrak{p} \subset \mathcal{O}_K$ and $\wp \notin \mathcal{B}$, then either $\mathfrak{p}$ is ramified in $L$ (finitely many primes) or $\mathfrak{p}$ is unramified in $L$ without splitting completely, in which case its common inertia degree $f(\wp/\mathfrak{p})$ in the Galois extension $L/K$ satisfies $f(\wp/\mathfrak{p}) \ge 2$, so $\mathcal{N}(\wp) = \mathcal{N}(\mathfrak{p})^{f(\wp/\mathfrak{p})}$ is not prime. By Remark 4.1.4 (`rmk8`, `hasPolarDensity_iff_of_symmDiff_subset_not_prime_absNorm` in [`PolarDensity.lean`](Papers/arxiv_2307_12175/PolarDensity.lean)), removing primes of non-prime norm does not change polar density, so $\mathcal{B}$ has polar density $1$ in $L$ and $\mathcal{A}$ has polar density $1 / [L : K]$ in $K$ (`hasPolarDensity_splitsCompletelyPrimes_of_normal` in [`SplittingDensity.lean`](Papers/arxiv_2307_12175/SplittingDensity.lean)).

---

### 2. Proof of Lemma 4.3.2 (`\label{lemma3}`, `main.tex:508–510`)

#### Source location & claim
In Section 4.3, proof of Lemma 4.3.2 (`arXiv:2307.12175v2`, `main.tex:508–510`), for a finite extension $L/K$ with normal closure $M$, the paper writes:
> *"We know that, the normal closure is the composite field of subfields $\sigma L$, where, $\sigma \in \operatorname{Gal}(M/L)$, i.e., $M = \prod_{\sigma \in \operatorname{Gal}(M/L)} \sigma L$."*

#### Note
Every $\sigma \in \operatorname{Gal}(M/L)$ fixes $L$ pointwise, so $\sigma L = L$ for all $\sigma \in \operatorname{Gal}(M/L)$ and $\prod_{\sigma \in \operatorname{Gal}(M/L)} \sigma L = L$. Whenever $L/K$ is not normal, $L \subsetneq M$, so this compositum does not equal the normal closure $M$. The normal closure is instead the compositum over $\sigma \in \operatorname{Gal}(M/K)$ (or over all $K$-embeddings $\sigma : L \hookrightarrow M$).

#### Lean counterexample & repaired proof
- **Counterexample**: `Papers.arxiv_2307_12175.erratum_lemma3_proof_counterexample` in [`SplittingDensity.lean`](Papers/arxiv_2307_12175/SplittingDensity.lean) proves that for any field extension $M/K$ and intermediate field $E$ with `normalClosure K E M ≠ E`, the compositum `⨆ σ : M ≃ₐ[E] M, E.map ((σ.restrictScalars K : M ≃ₐ[K] M) : M →ₐ[K] M)` is strictly unequal to `normalClosure K E M`.
- **Amended proof**: Taking the compositum over $\sigma \in \operatorname{Gal}(M/K)$ (via `IntermediateField.normalClosure_def''` and `Ideal.ncard_primesOver_normalClosure_eq_finrank_iff` / `Ideal.isUnramifiedIn_normalClosure_iff` in [`SplittingDensity.lean`](Papers/arxiv_2307_12175/SplittingDensity.lean)), a prime $\mathfrak{p}$ of $\mathcal{O}_K$ is unramified (respectively, splits completely) in $L$ if and only if it is unramified (respectively, splits completely) in the normal closure $M$.

## Source & Attribution

- **Title**: *A Brief Introduction To Splitting Of Primes Over Number Fields*
- **Author(s)**: Subham De
- **Copyright**: Copyright © 2023 Subham De (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.12175 (`arXiv:2307.12175v2`); DOI: https://doi.org/10.33140/JMTCM.02.09.02; Jour. of Math. Techniques and Computational Math. (JMTCM) Vol. 2, Issue 9 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formalizable definitions, lemmas, propositions, theorems, corollaries, and mathematical remarks across Sections 2, 3, and 4 of `arXiv:2307.12175v2` (`main.tex`) are formalized. Section 1 (introductory motivation mentioning the Generalized Riemann Hypothesis) and Remarks 4.3.5–4.3.7 (`rmk9`, `rmk10`, `rmk11`, prose remarks mentioning the Class Number Formula and Artin's conjecture on L-series) are expository commentary and contain no theorems proved in the paper.

## Module Map & Source Correspondence

| Module | Source Section (`arXiv:2307.12175v2`) | Key Lean Declarations (`Papers.arxiv_2307_12175`) |
| --- | --- | --- |
| [`DirichletSeries.lean`](Papers/arxiv_2307_12175/DirichletSeries.lean) | §2.2: `def1`, `thm1`, `lemma1`, `rmk1` | `isHolomorphic_iff_analyticOnNhd`, `weierstrass_analyticOnNhd_of_tendstoUniformlyOn`, `dirichletSeries_tendsto_and_analyticOnNhd`, `riemannZeta_tendsto_and_analyticOnNhd` |
| [`DedekindZeta.lean`](Papers/arxiv_2307_12175/DedekindZeta.lean) | §3.1–3.3: `def2`, `thm2`, `rmk2`, `lemma2`, `rmk3`, `def3`, `rmk4`, `def4`, `rmk5`, `rmk6`, `prop1` | `dedekindZetaCoeff_eq_ncard_nonzero`, `idealClassNormCount_isBigO`, `dedekindZeta_tendsto_and_analyticOnNhd`, `dedekindZeta_meromorphicOn_and_simplePole`, `dedekindZeta_definitions_equiv` |
| [`PolarDensity.lean`](Papers/arxiv_2307_12175/PolarDensity.lean) | §4.1: `def5`, Polar Density def., `rmk7`, `rmk8` | `partialDedekindZeta`, `HasPolarDensity`, `hasPolarDensity_unique`, `hasPolarDensity_finite`, `hasPolarDensity_compl_finite`, `hasPolarDensity_iff_of_symmDiff_subset_not_prime_absNorm` |
| [`SplittingDensity.lean`](Papers/arxiv_2307_12175/SplittingDensity.lean) | §4.2–4.3: `thm3`, `lemma3`, `cor1` | `splitsCompletelyPrimes`, `hasPolarDensity_splitsCompletelyPrimes_of_normal`, `isUnramifiedIn_normalClosure_iff_paper`, `splitsCompletelyPrimes_normalClosure`, `hasPolarDensity_splitsCompletelyPrimes_of_normalClosure` |
| [`SplittingApplications.lean`](Papers/arxiv_2307_12175/SplittingApplications.lean) | §4.3: `cor2`, `cor3`, `cor4` | `splitsModPrimes`, `hasPolarDensity_splitsModPrimes`, `primesCongruentSubgroup`, `hasPolarDensity_primesCongruentSubgroup`, `normal_eq_of_splitsCompletelyPrimes_eq`, `le_iff_splitsCompletelyPrimes_subset` |
