# Exact Positive Cubature Formulas via Generalized Sampling on Combinatorial Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following minor inconsistencies and typographical slips appear in the compiled LaTeX source of Isaac Pesenson, *Exact positive cubature formulas via generalized sampling on combinatorial graphs* (`arXiv:2307.14610v2`, `main.tex` lines 1–862) and are resolved in the formalization:

1. **Conjugate-linearity convention in $\Psi(f) = \langle \psi, f\rangle$ (`arXiv:2307.14610v2`, Section 2 line 103 vs. Section 3 line 166, Corollary 3.1, Section 6, and Section 7.1)**
   - **Note**: Section 2 (line 103) defines the complex inner product on $\ell^2(G)$ as $\langle f, g\rangle = \sum_{v \in V} f(v)\overline{g(v)}$, which is conjugate-linear in the second argument $g$. In Section 3 (line 166), Section 6 (lines 552, 562), and Section 7.1 (line 700), the functional $\Psi(f) = \langle \psi, f\rangle$ (and $\langle \zeta_j, f\rangle$) is treated as $\mathbb{C}$-linear in $f$, whereas $\langle \psi, f\rangle = \sum_v \psi(v)\overline{f(v)}$ is conjugate-linear in $f$ while $\langle f, \psi\rangle$ is $\mathbb{C}$-linear in $f$.
   - **Resolution**: For real-valued vectors $\psi_j$ and real-valued signals $f$ (the setting of Section 6's positive functionals), $\langle \psi, f\rangle = \langle f, \psi\rangle$. In the complex-valued statements (`norm_sub_proj_sq_le` in [`SpectralPoincare.lean`](Papers/arxiv_2307_14610/SpectralPoincare.lean), `cluster_poincare_l2_bound` in [`ClusterPoincare.lean`](Papers/arxiv_2307_14610/ClusterPoincare.lean), and `exists_positive_cubature_weights` in [`Cubature.lean`](Papers/arxiv_2307_14610/Cubature.lean)), the projection and cubature formulas are stated with the exact conjugate-linear / $\mathbb{C}$-linear pairing matching the inner product definition.

2. **Typographical misprints in $\theta_j$ and $\zeta_j$ (`arXiv:2307.14610v2`, Section 4 lines 302 and 312)**
   - **Note**: In Section 4 (line 302), $\theta_j$ is printed as $\langle \psi_j, f\rangle / \langle \psi_j, \varphi_{0,j}\rangle$ (depending on $f$) rather than the cluster Poincaré ratio $\|\psi_j\|^2 / |\langle \psi_j, \varphi_{0,j}\rangle|^2$ defined in Section 3 (line 181). In addition, line 312 defines $\zeta_j = \frac{1}{\sqrt{|S_j|}\langle \psi_j, \varphi_{0,j}\rangle}\psi_j$ without complex conjugation on the scalar denominator $\langle \psi_j, \varphi_{0,j}\rangle$, which is needed so that $\langle \zeta_j, \chi_{S_j}\rangle = 1$ under conjugate-linearity in the first argument.
   - **Resolution**: Formalized using `clusterPoincareRatio` (`‖ψ_j‖^2 / |⟪ψ_j, φ_{0,j}⟫|^2`) and `normalizedSampleVec` with `star` on the reciprocal denominator in [`ClusterPoincare.lean`](Papers/arxiv_2307_14610/ClusterPoincare.lean), establishing `inner_normalizedSampleVec_clusterIndicator` ($\langle \zeta_j, \chi_{S_j}\rangle = 1$).

3. **Unnormalized frame constants $a$ and $c$ in Corollary 4.1 (`arXiv:2307.14610v2`, Section 4 lines 341 and 349, Eq. (4.7))**
   - **Note**: Corollary 4.1 defines $\zeta_j$ normalized so that $\langle \zeta_j, \chi_{S_j}\rangle = 1$ (invariant under positive scalar rescaling $\psi_j \mapsto \alpha\psi_j$, $\alpha > 0$), yet states the $\ell^2$ Plancherel–Pólya bounds (Eq. (4.7)) with $a = \max_{j \in J} |\Psi_j(\varphi_{0,j})|^{-2}$ and $c = \max_{j \in J} \|\psi_j\|^2$, both of which scale with $\alpha$ while $\sum_{j \in J} |\langle \zeta_j, f\rangle|^2$ remains unchanged. On the connected two-vertex graph $K_2$ with a single cluster $S_0 = V$ and $f = \varphi_0 \in \mathbf{E}_0(K_2)$ ($\|f\|_2 = 1$, $\sum_j |\langle \zeta_j, f\rangle|^2 = 1/2$), choosing $\psi_0 = \frac{1}{2}\varphi_{0,0}$ gives $c\|f\|_2^2 = 1/4 < 1/2$ (violating the upper bound), and choosing $\psi_0 = 2\varphi_{0,0}$ with $\omega = 0, \tau = 1$ ($\mu = 0$) gives $\frac{(1-\mu)\tau}{(1+\tau)a}\|f\|_2^2 = 2 > 1/2$ (violating the lower bound).
   - **Counterexamples & Resolution**: Both violations are formalized on $K_2$ in [`ClusterPoincare.lean`](Papers/arxiv_2307_14610/ClusterPoincare.lean) (`counterexample_corollary_pp2_upper_bound` and `counterexample_corollary_pp2_lower_bound`). Replacing $a$ by $a' = \max_{j \in J} |S_j|$ (since $|\langle \zeta_j, \varphi_{0,j}\rangle|^{-2} = |S_j|$) and $c$ by $c' = \max_{j \in J} \|\zeta_j\|^2$ yields the scale-invariant inequalities proved in `plancherel_polya_frame_bounds` in [`ClusterPoincare.lean`](Papers/arxiv_2307_14610/ClusterPoincare.lean).

4. **Missing absolute-value bar in Lemma 5.2 (`arXiv:2307.14610v2`, Section 5 line 460, Eq. (5.6))**
   - **Note**: In Eq. (5.6) (line 460), the middle term is printed as $\sum_{j \in J} \langle \zeta_j, f\rangle | |S_j|$ (omitting the opening vertical bar around $\langle \zeta_j, f\rangle$), whereas lines 482 and 494 in its proof write $\sum_{j \in J} |\langle \zeta_j, f\rangle| |S_j|$.
   - **Resolution**: Formalized with `‖⟪ζ_j, f⟫_ℂ‖ * |S_j|` in `l1_plancherel_polya_bounds` in [`L1EstimatesAndCommunity.lean`](Papers/arxiv_2307_14610/L1EstimatesAndCommunity.lean).

5. **Exponent of $\lambda_1$ in Lemma 3.2 (`arXiv:2307.14610v2`, Section 3 line 211 vs. line 221 and Appendix Section 7.1 line 725)**
   - **Note**: The statement of Lemma 3.2 (line 211) prints $\lambda_1$ in place of $\lambda_1^2$, whereas its Appendix proof (line 725) derives $\lambda_1^2$ and Section 3 (line 221) applies Lemma 3.2 to $L^{1/2}$ with eigenvalues $\lambda_k^{1/2}$ to obtain $\lambda_1$ in Theorem 3.1.
   - **Resolution**: Formalized in `spectral_poincare_orth_of_eigenbasis` in [`SpectralPoincare.lean`](Papers/arxiv_2307_14610/SpectralPoincare.lean) for a bounded linear operator `T : H →L[ℂ] H` and an arbitrary orthonormal Hilbert basis `b : HilbertBasis ι ℂ H` with `lam1 ^ 2`.

6. **Lower bound in Lemma 6.2 (`arXiv:2307.14610v2`, Section 6 line 581 vs. line 628)**
   - **Note**: Lemma 6.2 (line 581) states the lower bound $\Theta(\mathcal{F} \cap (\mathcal{U} + \mathcal{C})) > \frac{2\gamma}{\gamma - 1} = -\frac{2\gamma}{1 - \gamma}$ for $0 < \gamma < 1/2$, while the final line of its proof (line 628) weakens $\gamma$ to $1$ to write $-\frac{2}{1 - \gamma}$.
   - **Resolution**: `cubatureDefect_bddBelow_on_closedBall_add_cone` in [`Cubature.lean`](Papers/arxiv_2307_14610/Cubature.lean) proves the tighter bound `-(2 * γ / (1 - γ)) ≤ Θ(y)` for all $0 \le \gamma < 1/2$ (using `≤` since $\mathcal{U}$ is the closed unit ball $|||g||| \le 1$ and the $\gamma = 0$ boundary case $\Theta(0) = 0$ is included).

## Source & Attribution

- **Title**: *Exact positive cubature formulas via generalized sampling on combinatorial graphs*
- **Author(s)**: Isaac Pesenson
- **Copyright**: Copyright © 2023 Isaac Pesenson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.14610 (`arXiv:2307.14610v2`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This repository directory provides a complete, `sorry`-free Lean 4 formalization of Isaac Pesenson's paper *Exact positive cubature formulas via generalized sampling on combinatorial graphs* (`arXiv:2307.14610v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Every compiled section (`Sections 1–7`) of the preprint is formalized faithfully:
- **Section 1 (Introduction & sampling examples)**: Dirac cluster sampling and cluster-subset average sampling, together with a complete concrete witness on a connected two-community graph.
- **Section 2 (`Analysis of graph signals`)**: finite symmetric nonnegative weighted graphs, $\ell^1(G)$ and $\ell^2(G)$ norms, weighted gradient energy $\|\nabla f\|_{\ell^2(G)}^2$, the weighted combinatorial Laplacian $L$ and discrete Green identity $\operatorname{Re}\langle Lf, f\rangle = \|\nabla f\|_{\ell^2(G)}^2$, Paley–Wiener bandlimited spaces $\mathbf{E}_\omega(G)$, Bernstein gradient inequality, and variation sublevel sets $\mathcal{X}_\tau(G)$.
- **Section 3 (`A Poincare-type inequality for finite graphs`) & Section 7 (`Appendix`)**: abstract Hilbert-space spectral Poincaré inequality via orthonormal Hilbert bases (`HilbertBasis ι ℂ H`), positivity of the first nonzero Laplacian eigenvalue $\lambda_1(G)$ on connected graphs with $|V| \ge 2$, global $\ell^2$ Poincaré bounds, arbitrary-index Hilbert and Parseval frames (reusing `PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame`) with dual-frame and Parseval reconstruction, and the three-vector Parseval frame in $\mathbb{R}^2$.
- **Section 4 (`Generalized Poincare-type inequalities for finite and infinite graphs and sampling theorems`)**: cluster partitions $V = \bigsqcup_{j \in J} S_j$ with $|S_j| \ge 2$, local-to-global gradient decomposition, $\ell^2$ cluster Poincaré theorem, repaired $\ell^2$ Plancherel–Pólya frame bounds, and explicit $K_2$ counterexamples to the unnormalized constants printed in Corollary 4.1.
- **Section 5 (`Inequalities in the \ell^1(G) norm`)**: $\ell^1(G)$ cluster Poincaré bounds on $\mathcal{X}_\omega(G)$ and $\mathbf{E}_\omega(G)$, weighted sample space $(\mathbb{R}^{|J|}, |||\cdot|||)$, $\ell^1$ Plancherel–Pólya norm equivalence and sampling injectivity, inter-cluster edge invariance of $C_\Xi$, and construction of connected community graphs with arbitrarily many Laplacian eigenvalues in $[0, \rho)$.
- **Section 6 (`A positive cubature formula`)**: the Bauer–Namioka continuous positive linear extension theorem (formalized in `PaperLib.Analysis.Normed.BanachLattice.BauerNamioka`), lower bound $-\frac{2\gamma}{1-\gamma}$ on the cubature defect functional $\Theta$ on $\mathcal{F} \cap (\mathcal{U} + \mathcal{C})$, and existence of strictly positive cubature weights $\varpi_j \in \left[\frac{1-2\gamma}{1-\gamma}|S_j|, \frac{3-2\gamma}{1-\gamma}|S_j|\right]$ exact for all complex-valued $f \in \mathbf{E}_\omega(G)$.

## Module Structure

| Module | Paper Section | Contents |
| --- | --- | --- |
| [`PaperLib.Analysis.Normed.BanachLattice.BauerNamioka`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Normed/BanachLattice/BauerNamioka.lean) | Section 6 (Theorem 6.1) | Locally convex and quantitative norm-bounded Bauer–Namioka continuous positive linear extension theorems. |
| [`PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SeipSamplingInterpolation/HilbertFrame.lean) | Section 7.2 | Arbitrary-index Hilbert frames, Parseval frames, Bessel operators, and canonical dual-frame reconstruction. |
| [`Papers.arxiv_2307_14610.GraphSignals`](Papers/arxiv_2307_14610/GraphSignals.lean) | Section 2 | `WeightedGraph`, `l1Norm`, `gradEnergy`, `gradNorm`, `laplacian`, `paleyWiener`, Bernstein bound, and `variationSublevel`. |
| [`Papers.arxiv_2307_14610.SpectralPoincare`](Papers/arxiv_2307_14610/SpectralPoincare.lean) | Section 3 & Section 7 | `spectral_poincare_orth_of_eigenbasis`, `firstNonzeroEigenvalue`, Theorems 3.1 & 3.3, Corollary 3.1, Lemma 3.2, `IsHilbertFrame`, `IsParsevalFrame`, and `mercedesBenzFrame`. |
| [`Papers.arxiv_2307_14610.ClusterPoincare`](Papers/arxiv_2307_14610/ClusterPoincare.lean) | Section 4 | `ClusterPartition`, `ClusterSampling`, `normalizedSampleVec`, Theorem 4.1 (`cluster_poincare_l2_bound`), amended Corollary 4.1 (`plancherel_polya_frame_bounds`), and $K_2$ counterexamples. |
| [`Papers.arxiv_2307_14610.L1EstimatesAndCommunity`](Papers/arxiv_2307_14610/L1EstimatesAndCommunity.lean) | Section 5 | `clusterL1Const`, Theorem 5.1, Corollary 5.1, `weightedSampleL1Norm`, Lemma 5.2 (`l1_plancherel_polya_bounds`), Remark 5.3, and Lemma 5.4 (`exists_communityGraph_many_small_eigenvalues`). |
| [`Papers.arxiv_2307_14610.Cubature`](Papers/arxiv_2307_14610/Cubature.lean) | Section 6 | `IsNonnegClusterSampling`, `SampleVec`, `nonnegSampleCone`, `cubatureDefectFunctional`, Lemma 6.2, Theorem 6.3 (`exists_positive_cubature_weights`), and cutoff bound (Eq. (1.1)). |
| [`Papers.arxiv_2307_14610.SamplingExamples`](Papers/arxiv_2307_14610/SamplingExamples.lean) | Section 1 & Section 6 | `diracClusterSampling`, `subsetAverageClusterSampling`, and `exists_concrete_community_cubature_witness`. |

## Key Formalized Results

- `WeightedGraph.re_inner_laplacian_self_eq_gradEnergy` (Eq. (2.3)): discrete Green identity $\operatorname{Re}\langle Lf, f\rangle_{\ell^2(G)} = \|\nabla f\|_{\ell^2(G)}^2$.
- `WeightedGraph.gradNorm_le_sqrt_mul_norm_of_mem_paleyWiener` (Eq. (2.4)): Bernstein gradient inequality $\|\nabla f\|_{\ell^2(G)} \le \sqrt{\omega}\,\|f\|_{\ell^2(G)}$ for $f \in \mathbf{E}_\omega(G)$.
- `WeightedGraph.norm_sq_le_of_inner_eq_zero` (Theorem 3.1), `WeightedGraph.norm_sub_proj_sq_le` (Corollary 3.1), `spectral_poincare_orth_of_eigenbasis` (Lemma 3.2), and `WeightedGraph.norm_sq_le_gradNorm_sq_add_inner_sq` (Theorem 3.3).
- `cluster_poincare_l2_bound` (Theorem 4.1): $\ell^2$ cluster Poincaré inequality $\sum_{j \in J} \|f|_{S_j} - \langle \zeta_j, f\rangle \chi_{S_j}\|^2 \le \Theta_\Xi \|\nabla f\|_{\ell^2(G)}^2$.
- `plancherel_polya_frame_bounds` (Corollary 4.1, repaired): $\ell^2$ Plancherel–Pólya frame bounds on $\mathbf{E}_\omega(G)$.
- `cluster_poincare_l1_variation` (Theorem 5.1) and `cluster_poincare_l1_paleyWiener` (Corollary 5.1): $\ell^1(G)$ cluster Poincaré bounds with $C_\Xi = \sqrt{|J| \max_{j \in J}(|S_j|\Theta_j)}$.
- `l1_plancherel_polya_bounds` (Lemma 5.2): $(1 - \gamma)\|f\|_{\ell^1(G)} \le \sum_{j \in J} |\langle \zeta_j, f\rangle| |S_j| \le (1 + \gamma)\|f\|_{\ell^1(G)}$ for $\gamma = \sqrt{\omega}\,C_\Xi$.
- `exists_communityGraph_many_small_eigenvalues` (Lemma 5.4): construction of connected community graphs with at least $N$ Laplacian eigenvalues in $[0, \rho)$.
- `cubatureDefect_bddBelow_on_closedBall_add_cone` (Lemma 6.2) and `exists_positive_cubature_weights` (Theorem 6.3): exact positive cubature formula $\sum_{v \in V} f(v) = \sum_{j \in J} \varpi_j \langle \zeta_j, f\rangle$ for all $f \in \mathbf{E}_\omega(G)$ when $\gamma = \sqrt{\omega}\,C_\Xi < 1/2$.
