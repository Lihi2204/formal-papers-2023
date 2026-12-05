# Asymptotics for Power Posterior Mean Estimation (`arXiv:2310.07900v1`)

Lean 4 formalization of Ruchira Ray, Marco Avella Medina, and Cynthia Rush, *Asymptotics for power posterior mean estimation* (`arXiv:2310.07900v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Compiled source: `conference_101719.tex` (`arXiv:2310.07900v1`).

1. **Extraneous $n^{-p/2}$ factor in the $h$-scale limiting Gaussian density (Eq. (6), line 149 vs. Remark 1, line 165)**:
   - *Source statement*: Eq. (6) defines $\phi_n(h) \equiv n^{-p/2} \phi(h \mid \sqrt{n}(\hat{\theta}^{ML} - \theta^*), V_{\theta^*}^{-1}/\alpha)$, while Remark 1 states that $\int \phi_n(h)\,dh = 1$ via the change of variables $h = \sqrt{n}(\theta - \theta^*)$ to $\phi(\theta \mid \hat{\theta}^{ML}, V_{\theta^*}^{-1}/(n\alpha))$.
   - *Discrepancy*: Because $\phi(\cdot \mid \sqrt{n}(\hat{\theta}^{ML} - \theta^*), V_{\theta^*}^{-1}/\alpha)$ is already a normalized probability density on the $h$-scale, multiplying by $n^{-p/2}$ scales its integral to $n^{-p/2} \ne 1$ whenever $n \ge 2$ and $p \ge 1$ (whereas on the $\theta$-scale, $\phi(\theta \mid \hat{\theta}^{ML}, V_{\theta^*}^{-1}/(n\alpha)) = n^{p/2}\phi(\sqrt{n}(\theta - \theta^*) \mid \sqrt{n}(\hat{\theta}^{ML} - \theta^*), V_{\theta^*}^{-1}/\alpha)$).
   - *Counterexample & formalization*: `Papers.«arxiv-2310.07900».erratum_eq5_scaled_gaussian_integral_ne_one` (`WitnessesAndErrata.lean`) proves that for $p = 1$, $n = 2$, $\alpha = 1$, $\hat{\theta}^{ML} = \theta^* = 0$, and $V_{\theta^*} = I_1$, the integral with the extra factor $2^{-1/2}$ equals $2^{-1/2} \ne 1$. `scaledLimitingGaussianDensity` (`Defs.lean`) omits the extraneous $n^{-p/2}$ factor, matching Remark 1 (`integral_scaledLimitingGaussianDensity_eq_one`) and Eq. (16).

2. **Omitted relative mass-mismatch term on $K$ in Lemma 1 (Lemma 1, line 466 and unnumbered display in proof, line 526)**:
   - *Source statement*: For densities $\varphi_n, \psi_n$ positive on a compact set $K \subseteq \mathbb{R}^p$ and any $s(h) \ge 0$, Lemma 1 states
     $$\int_{\mathbb{R}^p} s(h)|\varphi_n(h) - \psi_n(h)|\,dh \le \Bigl[\sup_{g,h \in K} \tilde{f}_n^+(g,h)\Bigr] \int_{\mathbb{R}^p} s(h)\psi_n(h)\,dh + \Bigl[\sup_{g,h \in K} \tilde{f}_n^-(g,h)\Bigr] \int_{\mathbb{R}^p} s(h)\varphi_n(h)\,dh + \int_{\mathbb{R}^p \setminus K} s(h)(\psi_n(h) + \varphi_n(h))\,dh.$$
   - *Discrepancy*: Both $\tilde{f}_n^+(g,h) = \{1 - \frac{\varphi_n(h)\psi_n(g)}{\psi_n(h)\varphi_n(g)}\}^+$ and $\tilde{f}_n^-(g,h) = \{\frac{\psi_n(h)\varphi_n(g)}{\varphi_n(h)\psi_n(g)} - 1\}^-$ are invariant under multiplying $\varphi_n$ on $K$ by any constant $c > 0$. In the proof (line 526), assuming $a_n \ge b_n$ (so $\int_K \psi_n \le \int_K \varphi_n$), the identity $\{\psi_n(h) - \varphi_n(h)\}^- = \{\frac{\psi_n(h)}{\varphi_n(h)} - 1\}^- \varphi_n(h)$ replaces $\psi_n(h) - \varphi_n(h) = (\psi_n(h) - \frac{b_n}{a_n}\varphi_n(h)) - (1 - \frac{b_n}{a_n})\varphi_n(h)$ without accounting for the residual $(1 - \frac{b_n}{a_n})\varphi_n(h)$ when $\int_K \varphi_n \ne \int_K \psi_n$.
   - *Counterexample & repair*: `Papers.«arxiv-2310.07900».erratum_lemma1_without_mass_mismatch_false` (`WitnessesAndErrata.lean`) proves that for $p = 1$, $K = \overline{B_0(1)}$, $s \equiv 1$, $\varphi = 2\mathbbm{1}_K$, and $\psi = \mathbbm{1}_K$, all hypotheses of Lemma 1 hold, the right-hand side without the mass-mismatch term is $0$, and the left-hand side is $2$. `Papers.«arxiv-2310.07900».momentTVbound` (`TechnicalLemmas.lean`) proves the sharp inequality including $\frac{|\int_K \varphi - \int_K \psi|}{\max(\int_K \varphi, \int_K \psi)} \int_K s(h)\max(\varphi(h), \psi(h))\,dh$, and `momentTVbound_of_integral_eq` recovers the exact original bound when $\int_K \varphi = \int_K \psi$.

3. **Uniform-in-$n$ moment boundedness required in Lemma 2 (Lemma 2, line 556 and Eq. (32), line 631)**:
   - *Source statement*: Lemma 2 assumes $\mathbb{E}_{f_{0,n}}[\mathbb{E}[\|Z\|_2^{k(1+\gamma)}]] < \infty$ (pointwise finiteness for each $n$) and concludes in Eq. (32) that $\frac{\gamma+1}{\gamma r_n^\gamma} \mathbb{E}_{f_{0,n}}[\mathbb{E}[\|Z\|_2^{k(1+\gamma)}]] < \varepsilon$ for large $n$ whenever $r_n \to \infty$.
   - *Discrepancy*: Pointwise finiteness for each $n$ allows $\mathbb{E}_{f_{0,n}}[\mathbb{E}[\|Z_n\|_2^{k(1+\gamma)}]]$ to grow faster than $r_n^\gamma$ as $n \to \infty$. In the application to Theorem 1 (line 350), uniform boundedness $\sup_n \mathbb{E}_{f_{0,n}}[\mathbb{E}[\|Z_n\|_2^{k(1+\gamma)}]] \le M < \infty$ is supplied by Assumption `(A3)`.
   - *Counterexample & repair*: `Papers.«arxiv-2310.07900».erratum_lemma2_nonuniform_moment_counterexample` (`WitnessesAndErrata.lean`) proves that for $p = 1$, $k = 1$, $\gamma = 1$, $r_n = n + 1 \to \infty$, and $f_{Z,n}(z) = \frac{1}{2(r_n+1)}\mathbbm{1}_{[r_n+1, 3(r_n+1)]}(z)$, the $(1+\gamma)$-th moment is finite for every $n$, yet $\int_{\|z\|_2 > r_n} \|z\|_2 f_{Z,n}(z)\,dz \ge r_n + 1 \ge 1$ for all $n$. `Papers.«arxiv-2310.07900».tendsto_expectation_tail_moment` (`TechnicalLemmas.lean`) makes the uniform bound $\sup_n \mathbb{E}_{P_{0,n}}[\int \|z\|_2^{k(1+\gamma)} f_{Z,n}(z)\,dz] \le M$ explicit.

## Source & Attribution

- **Title**: *Asymptotics for power posterior mean estimation*
- **Author(s)**: Ruchira Ray, Marco Avella Medina, Cynthia Rush
- **Copyright**: Copyright © 2023 Ruchira Ray, Marco Avella Medina, Cynthia Rush (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.07900 (`arXiv:2310.07900v1`); DOI: https://doi.org/10.1109/Allerton58177.2023.10313460; 2023 59th Annual Allerton Conference on Communication, Control, and Computing (Allerton), Monticello, IL, USA, 2023, pp. 1–8
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, technical lemmas, intermediate LAN/Gaussian bounds, and main theorems (Theorem 1, Remark 1, Remark 2, Theorem 2, and Remark 3) from `conference_101719.tex` (`arXiv:2310.07900v1`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including an unconditional proof of the uniform likelihood-ratio ball-control step (`[MORV22, Lemma 5]`) and a concrete conjugate Gaussian location model jointly satisfying all standing assumptions `(A0)`–`(A3)`. Three minor statement discrepancies in the source preprint are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map

- `Papers/arxiv-2310.07900.lean`: top-level umbrella module exporting all paper declarations.
- `Papers/arxiv-2310.07900/Defs.lean`: $\alpha$-posterior normalizing constant and density (`Eq. 1`), LAN-scaled densities (`Eq. 6`) and unit-integral properties (`Remark 1`), tensor $1$-norm (`Eq. 5`) and Euclidean bound (`Eq. 8`), Bayes estimator centering (`Eq. 23`), likelihood-ratio discrepancies (`Eqs. 10–11`, `21–22`), and Assumptions `(A0)`–`(A3)`.
- `Papers/arxiv-2310.07900/TechnicalLemmas.lean`: weighted moment/total-variation comparison bound (`Lemma 1`, sharp amended form and equal-mass corollary), expected tail moment decay (`Lemma 2`), and $\sqrt{n}$-posterior concentration under `(A3)` (`Eq. 3`).
- `Papers/arxiv-2310.07900/LikelihoodRatioLAN.lean`: algebraic LAN likelihood-ratio cancellation, uniform likelihood-ratio control on growing balls (`[MORV22, Lemma 5]`), shifted Gaussian moment and tail bounds (`Eqs. 16–20`), and tightness of scaled MLE fluctuations under `(A0)`.
- `Papers/arxiv-2310.07900/MomentConvergence.lean`: uniform $(1+\gamma)$-th moment bounds (`Section V-A`), restricted $L^1(P_{0,n})$ moment-difference convergence (`Eqs. 13–22`), and convergence in $P_{0,n}$-probability of the $k$-th tensor moment discrepancy for $1 \le k \le k_0$ (`Theorem 1`).
- `Papers/arxiv-2310.07900/MainTheorems.lean`: unscaled first and second moment convergence when $k_0 \ge 2$ (`Remark 2`), asymptotic equivalence $\sqrt{n}(\hat{\theta}^B - \hat{\theta}^{ML}_n) = o_{P_{0,n}}(1)$ (`Eq. 23`), asymptotic normality $\sqrt{n}(\hat{\theta}^B - \theta^*) \xrightarrow{d} \mathcal{N}(0, \tilde{V}_{\theta^*})$ (`Theorem 2`), and the misspecified sandwich covariance specialization (`Remark 3`).
- `Papers/arxiv-2310.07900/WitnessesAndErrata.lean`: 1-dimensional conjugate Gaussian location model jointly satisfying model regularity and `(A0)`–`(A3)`, plus compiling counterexamples for the three source discrepancies in `## Formalization Notes`.
- `## Formalization Notes`: statement discrepancies in `arXiv:2310.07900v1` and their formal repairs.
