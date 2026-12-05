# Unbiased Likelihood Estimation of Wright–Fisher Diffusion Processes (`arXiv:2303.05390`)

Lean 4 formalization of Celia García-Pareja and Fabio Nobile, *"Unbiased likelihood estimation of Wright-Fisher diffusion processes"* (`arXiv:2303.05390`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Formalization notes comparing the compiled LaTeX source (`UnbiasedEstimation_CWFd.tex`, `arXiv:2303.05390`) against the Lean 4 formalization in `Papers/arxiv_2303_05390/`. Compiling counterexamples on canonical carriers are proved in `Papers/arxiv_2303_05390/ErrataCounterexamples.lean`.

### 1. Poisson Intensity in `\label{eq:Po_Prob}` and Algorithm `\label{alg:CWFdiff}`

- **Source location**: `UnbiasedEstimation_CWFd.tex`, Section 3.1, lines 191 and 206.
- **Source statement**: The marked Poisson process $\Phi$ on $[0, t] \times [0, 1]$ is stated to have rate $\phi^+(\vartheta)$, with thinning ratio $g(\omega_s; \vartheta) = \frac{\phi(\omega_s; \vartheta) - \phi^-(\vartheta)}{\phi^+(\vartheta) - \phi^-(\vartheta)}$.
- **Note**: For a marked Poisson process on $[0, t] \times [0, 1]$ with intensity $\lambda$, the probability that no point falls below the graph of $s \mapsto g(\omega_s; \vartheta)$ is $\exp\!\big(-\frac{\lambda}{\phi^+(\vartheta) - \phi^-(\vartheta)} \int_0^t (\phi(\omega_s; \vartheta) - \phi^-(\vartheta))\,\mathrm{d}s\big)$. Thus $\lambda$ must equal the potential oscillation $\phi^+(\vartheta) - \phi^-(\vartheta)$ (as in Beskos et al., 2006, and consistent with the paper's own SAM thinning probability $(\phi^+(\vartheta) - \phi^-(\vartheta)) / \phi^+$ on line 233); using $\phi^+(\vartheta)$ introduces an exponential bias whenever $\phi^-(\vartheta) \ne 0$ (and is non-positive if $\phi^+(\vartheta) \le 0$).
- **Counterexample (`erratum1_poisson_rate_bias_counterexample`)**: On a valid `WFAssumptions Unit` model with $\phi(x; ()) = 0$ and envelopes $\phi^-() = -1$, $\phi^+() = 1$ on $t = 1$, the true bridge acceptance is $e^{-1}$, whereas simulating $\Phi$ at rate $\phi^+() = 1$ yields expectation $e^{-1/2} \ne e^{-1}$.

### 2. Complement Sign in the Simultaneous Acceptance Method (SAM) Thinning Indicator

- **Source location**: `UnbiasedEstimation_CWFd.tex`, Section 3.1, line 236.
- **Source statement**: The thinned acceptance indicator is written as
  $$I(x, y, \vartheta, \Phi_+, \omega, U) = \prod_{i=1}^K \mathbb{I}\!\left[1 - \mathbb{I}\!\left[U_i < \frac{\phi^+(\vartheta) - \phi^-(\vartheta)}{\phi^+}\right] \frac{\phi(\omega_{t_i}; \vartheta) - \phi^-(\vartheta)}{\phi^+(\vartheta) - \phi^-(\vartheta)} \le \psi_i\right].$$
- **Note**: Because $\psi_i \sim \mathrm{Unif}[0, 1]$ is accepted when it lies *above* the thinned threshold $\mathbb{I}[U_i < r]\,g(\omega_{t_i}; \vartheta)$, the leading `$1 -$` inverts the threshold and changes the per-point acceptance probability over $(U_i, \psi_i) \sim \mathrm{Unif}([0, 1]^2)$ from $1 - r\,g(\omega_{t_i}; \vartheta)$ to $r\,g(\omega_{t_i}; \vartheta)$. The corrected indicator is $\prod_{i=1}^K \mathbb{I}\!\left[\mathbb{I}[U_i < r]\,g(\omega_{t_i}; \vartheta) \le \psi_i\right]$.
- **Counterexample (`erratum2_sam_thinning_complement_counterexample`)**: For $K = 1$, $g = 1/4$, and $r = 1/2$ on `uniformUnitMeasure.prod uniformUnitMeasure`, the paper's formula integrates to $1/8$, whereas the corrected indicator integrates to $7/8 \ne 1/8$.

### 3. Omitted Neutral Density Factor in the Proof of Corollary 1

- **Source location**: `UnbiasedEstimation_CWFd.tex`, Section 3.3, line 343.
- **Source statement**: In the proof of Corollary 1, the single-interval likelihood estimator $L(\Lambda, \vartheta) = \exp\{A(y; \vartheta) - A(x; \vartheta) - t\phi^-(\vartheta)\} p(M, x, y, t) a(\Upsilon_+, \omega, x, y; \vartheta)$ is bounded via $|L(\Lambda, \vartheta)| \le \kappa < \infty$ with $\kappa = \sup_{\vartheta \in \Theta} \exp\{A(y; \vartheta) - A(x; \vartheta) - t\phi^-(\vartheta)\}$.
- **Note**: Because $p(M, x, y, t) \ge 0$ is a $\vartheta$-independent random variable with finite expectation $p(x, y, t) < \infty$ rather than a quantity bounded by $1$, the uniform norm bound is $\|L(\Lambda, \cdot)\|_\infty \le \kappa \cdot p(M, x, y, t)$, which remains Bochner-integrable with $\mathbb{E}[\|L(\Lambda, \cdot)\|_\infty] \le \kappa \cdot p(x, y, t) < \infty$.
- **Counterexample (`erratum3_likelihood_sup_bound_counterexample`)**: Whenever $p(M, x, y, t) = 2$ and $a = 1$, $|L(\Lambda, \vartheta)| = 2\kappa > \kappa$ for every $\kappa > 0$.

### 4. Boundary Constant, Summation Range, and Interaction Symmetry for the Coupled Potential $\tilde{A}$

- **Source location**: `UnbiasedEstimation_CWFd.tex`, Section 5, item (ii), lines 440–445.
- **Source statement**: The potential $\tilde{A}(X_t; \vartheta)$ is written as $\int_0^t V(X_s)\,\mathrm{d}X_s = \sum_{k=1}^L \big(K_s^k X_t^k + \sum_{l=1}^L K_l^k X_t^k + \sum_{l=k+1}^L K_{lr}^{kj} X_t^k X_t^l\big)$ without stating the interaction symmetry condition.
- **Note**:
  1. By Itô's formula (with vanishing second-order diagonal derivatives $\partial_{x^k}^2 \tilde{A} = 0$), $\int_0^t V(X_s) \cdot \mathrm{d}X_s = \tilde{A}(X_t; \vartheta) - \tilde{A}(X_0; \vartheta)$.
  2. The potential $\tilde{A}(x; \vartheta) = \sum_{k=1}^L c_k x^k + \sum_{k=1}^L \sum_{l=k+1}^L J_{kl} x^k x^l$ with $c_k = s^{k1} - s^{k2} + \sum_{l \ne k} (h^{kl}_{12} - h^{kl}_{22})$ and $J_{kl} = h^{kl}_{11} - h^{kl}_{12} - h^{kl}_{21} + h^{kl}_{22}$ satisfies $\partial_{x^k}\tilde{A}(x; \vartheta) = V^k(x; \vartheta)$ if and only if the pairwise epistasis coefficients are symmetric ($J_{kl} = J_{lk}$ for all $k \ne l$).
- **Counterexample (`erratum4_nonconservative_selection_counterexample`)**: For $L = 2$ with $J_{0,1} = 1 \ne 0 = J_{1,0}$, the circulation of $V(x; \vartheta)$ around the boundary of $[0, 1]^2$ equals $-1 \ne 0$, proving that no function $\tilde{A} : (\mathrm{Fin}\ 2 \to \mathbb{R}) \to \mathbb{R}$ satisfies $\partial_{x^0}\tilde{A} = V^0$ and $\partial_{x^1}\tilde{A} = V^1$ everywhere on $[0, 1]^2$.

## Source & Attribution

- **Title**: *Unbiased likelihood estimation of Wright-Fisher diffusion processes*
- **Author(s)**: Celia García-Pareja, Fabio Nobile
- **Copyright**: Copyright © 2023 Celia García-Pareja, Fabio Nobile (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.05390 (`arXiv:2303.05390`); arXiv math.ST (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalized Results

This formalization covers all compiled mathematical definitions, lemmas, algorithms, theorems, corollaries, and model instantiations of `UnbiasedEstimation_CWFd.tex` (`arXiv:2303.05390`) under standard Lean axioms:

1. **Wright–Fisher Drift Decomposition, Potentials, and Bridge Factorization (`Papers.arxiv_2303_05390.Defs`, Section 2)**:
   - Neutral mutation drift $\alpha(x) = \frac{1}{2}(\theta_a - (\theta_a + \theta_A)x)$ (`neutralDrift`), full Wright–Fisher drift $\gamma(x; \vartheta) = \alpha(x) + x(1 - x)\eta(x; \vartheta)$ (`wfDrift`), Itô–Girsanov potential $\phi(x; \vartheta)$ (`girsanovPotential`), and antiderivative $A(x; \vartheta) = \int_0^x \eta(z; \vartheta)\,\mathrm{d}z$ (`girsanovAntideriv`).
   - Exact Itô–Girsanov generator differential identity `itoGirsanov_generator_identity`.
   - Standing regularity and envelope assumptions (Assumptions 1–4, `WFAssumptions`).
   - **Lemma 1**: `wfTransitionDensity_eq_neutral_mul_bridgeExp` proves the transition density factorization $p_\vartheta(x, y; t) = p(x, y, t)\exp(A(y; \vartheta) - A(x; \vartheta) - t\phi^-(\vartheta)) a(x, y; \vartheta)$ from the Girsanov–Bayes bridge Radon–Nikodým density on the continuous path space `WFPathSpace t := C(Set.Icc 0 t, ℝ)`, accompanied by the non-neutral bridge witness `exists_nonneutral_wfBridge_witness`.

2. **Exact Rejection Sampling and Simultaneous Acceptance Method (`Papers.arxiv_2303_05390.RejectionSampling`, Section 3.1)**:
   - Constructive marked Poisson point process probability measures `markedPoissonMeasure` and `samPoissonMeasure` on $[0, t] \times [0, 1]$.
   - Unbiasedness of the Algorithm 1 acceptance indicator (`rejectionIndicator`, `integral_rejectionIndicator_eq_bridgeAcceptance`) and Rao–Blackwellized conditional point estimator (`rejectionPointEstimator`, `integral_rejectionPointEstimator_eq_bridgeAcceptance`) under the oscillation intensity $\phi^+(\vartheta) - \phi^-(\vartheta)$.
   - Unbiasedness, $[0, 1]$ bounds, and parameter continuity of the Simultaneous Acceptance Method (SAM) thinned indicator (`samThinningIndicator`), single-sample estimator (`samSingleEstimator`), and $N$-sample estimator (`samEstimator`, `integral_samEstimator_eq_bridgeAcceptance`).

3. **Beta–Binomial Neutral Density Estimator, Unbiased Likelihood, and MC-MLE Consistency (`Papers.arxiv_2303_05390.LikelihoodConsistency`, Sections 3.2–3.3)**:
   - Neutral Wright–Fisher Beta–Binomial kernel (`wfBetaDensity`, `neutralSampleKernel`), spectral series (`neutralDensitySeries`), Griffiths–Tavaré coefficients (`griffithsTavareCoeff`), and unbiased Monte Carlo estimator (`neutralMCEstimator`, `integral_neutralMCEstimator_eq`).
   - Single-interval and $n$-interval product likelihood estimators (`intervalLikelihoodSingle`, `intervalLikelihoodMC`, `fullLikelihoodMC`) and unbiasedness (`integral_intervalLikelihoodSingle_eq`, `integral_fullLikelihoodMC_eq`).
   - **Theorem 1**: `banach_strong_law_ae` (almost-sure Strong Law of Large Numbers in separable Banach spaces).
   - **Corollary 1**: `ae_uniform_tendsto_intervalLikelihood` and `ae_uniform_tendsto_fullLikelihood` in the separable Banach space $C(K, \mathbb{R})$ on compact metric parameter spaces $K$.
   - **Corollary 2**: `ae_tendsto_mcMLE_of_unique_maximizer` (strong consistency $\lim_{N \to \infty} \vartheta_N^n = \vartheta^n$ almost surely when $\vartheta^n$ is the unique maximizer of $\mathcal{L}^n$ on $K$), plus the non-vacuity witness `exists_mcMLE_consistency_witness`.

4. **Haploid Specialization and Multidimensional Coupled Wright–Fisher Diffusion (`Papers.arxiv_2303_05390.ExamplesAndMultidim`, Sections 4–5)**:
   - Diploid-to-haploid reduction ($h = 1/2$, `diploidEta_half`), exact complete-square upper bound `haploidBoundK1_sub_potential`, endpoint lower bound `haploidPhiMinus_le_potential`, concrete `haploidWFAssumptions`, and strong consistency `haploid_mcMLE_strong_consistency` on $[-c, c]$.
   - Multidimensional $L$-locus coupled Wright–Fisher model (`CoupledWFParams L`) on $[0, 1]^L$, partial-derivative potential identity `CoupledWFParams.hasDerivAt_antideriv_update` under symmetric epistasis $J_{kl} = J_{lk}$, multidimensional Itô–Girsanov generator identity, product neutral density estimator (`integral_coupledNeutralProductEstimator_eq_prod`), coupled likelihood unbiasedness (`integral_coupledIntervalLikelihood_eq`), and MC-MLE strong consistency (`coupled_mcMLE_strong_consistency`).

5. **End-to-End Composition & Formal Counterexamples (`Papers/arxiv_2303_05390.lean`, `Papers.arxiv_2303_05390.ErrataCounterexamples`)**:
   - `wf_end_to_end_unbiased_consistent_mcMLE` composes the bridge factorization, unbiased likelihood estimation, uniform convergence in $C(K, \mathbb{R})$, and MC-MLE consistency.
   - Numerical simulation tables and plots in Section 4 (`Table 1`, `Fig. 1`) are empirical Monte Carlo benchmarks and are outside the scope of deductive proof.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2303_05390.lean` | Root re-export module and unified end-to-end consistency theorem |
| `Papers/arxiv_2303_05390/Defs.lean` | Drift decomposition, potentials, Assumptions 1–4, Lemma 1, bridge witness |
| `Papers/arxiv_2303_05390/RejectionSampling.lean` | Marked Poisson measures, Algorithm 1 rejection indicator, Rao–Blackwell and SAM estimators |
| `Papers/arxiv_2303_05390/LikelihoodConsistency.lean` | Beta–Binomial neutral density estimator, unbiased likelihoods, Banach SLLN, uniform convergence, MC-MLE consistency |
| `Papers/arxiv_2303_05390/ExamplesAndMultidim.lean` | Section 4 haploid model with quadratic envelopes and Section 5 coupled $L$-locus model |
| `Papers/arxiv_2303_05390/ErrataCounterexamples.lean` | Compiling counterexamples for the four statement discrepancies in `## Formalization Notes` |
| `## Formalization Notes` | Statement discrepancies and formalization notes |
