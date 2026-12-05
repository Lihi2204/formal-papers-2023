# Algebraic Connectivity Characterization of Ensemble Random Hypergraphs (`arXiv:2310.08700v2`)

Complete Lean 4 formalization of Shih-Yu Chang, *Algebraic Connectivity Characterization of Ensemble Random Hypergraphs* (`arXiv:2310.08700v2`, `TenConHypergraph_v2.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or `sorry`s.

## Formalization Notes

All line and label references below refer to the compiled LaTeX source `TenConHypergraph_v2.tex` (`arXiv:2310.08700v2`).

### 1. Missing Diagonal Kronecker Delta in Degree Tensor (Section 3.1, Equation (25), line 388)

- **Source statement**: Equation (25) defines the degree tensor $\mathcal{D}_{\mathscr{G}} \in \mathbb{R}^{m^{2M}}$ by
  $$(\mathcal{D}_{\mathscr{G}})_{(i_1,\dots,i_M),(j_1,\dots,j_M)} = \sum_{k_1,\dots,k_M} w_{(i_1,\dots,i_M),(k_1,\dots,k_M)}$$
  without a diagonal Kronecker delta $\delta_{(i_1,\dots,i_M),(j_1,\dots,j_M)}$.
- **Note**: Without the diagonal indicator, $\mathcal{D}_{\mathscr{G}}$ is constant across columns $(j_1,\dots,j_M)$ for each row $(i_1,\dots,i_M)$, so $\mathcal{L}_{\mathscr{G}} = \mathcal{D}_{\mathscr{G}} - \mathcal{A}_{\mathscr{G}}$ is neither symmetric nor positive semidefinite and fails to annihilate the all-ones tensor $\mathbf{1}$ (which is required in Section 3.2, Equation (29), and Gu–Wei Lemma 3.1).
- **Formalized repair & counterexample witness**: `degreeTensor` in `Papers/arxiv-2310.08700/HypergraphLaplacian.lean` includes the canonical diagonal Kronecker delta `Matrix.diagonal fun i ↦ ∑ j, G.weight i j`. In `Papers/arxiv-2310.08700/EnsembleHypergraphBounds.lean`, `erratum_degreeTensor_offDiagonal_nonzero` exhibits a `2`-uniform hypergraph (`M = 1, m = 2`) with distinct multi-indices `i₀ ≠ j₀` where the un-Kronecker-delta degree sum equals `1 ≠ 0` while `degreeTensor G i₀ j₀ = 0`.

### 2. Omitted Uniform Upper Bound, Lower-Tail Sign Typo, and Parameter Range in Chernoff Bounds (Section 5.1, Theorem 4, Equations (54)–(55), lines 684–703)

- **Source statement**: Theorem 4 assumes only that $\{\mathcal{L}_i\}$ are independent positive-semidefinite Laplacian tensors with $\nu_{\overline{\mathscr{G}}} = \lambda_{\frac{m!}{(m-M)!}-1}(\sum_{i=1}^N \mathbb{E}\mathcal{L}_i)$ (Equation (53)), and states:
  - Equation (54): $\mathrm{Pr}(\alpha(\overline{\mathscr{G}}) \geq (1+\theta)\nu_{\overline{\mathscr{G}}}) \leq \left(m^M - \frac{m!}{(m-M)!} + 2\right)\left[\frac{e^\theta}{(1+\theta)^{1+\theta}}\right]^{\nu_{\overline{\mathscr{G}}}}$ for $\theta > 1$;
  - Equation (55): $\mathrm{Pr}(\alpha(\overline{\mathscr{G}}) \leq (1+\theta)\nu_{\overline{\mathscr{G}}}) \leq \left(\frac{m!}{(m-M)!} - 1\right)\left[\frac{e^{-\theta}}{(1-\theta)^{1-\theta}}\right]^{\nu_{\overline{\mathscr{G}}}}$ for $0 \leq \theta < 1$.
- **Discrepancies**:
  1. **Omitted upper bound $\lambda_{\max}(\mathcal{L}_i) \leq 1$ a.s.**: Applying Lemma 6 of Chang (2022) ($\mathbb{E}\exp(t\mathcal{L}_i) \preceq \exp((e^t - 1)\mathbb{E}\mathcal{L}_i)$) requires $0 \preceq \mathcal{L}_i$ and $\lambda_{\max}(\mathcal{L}_i) \leq 1$ almost surely (paralleling Theorem 5, line 757). Without an upper bound on $\lambda_{\max}(\mathcal{L}_i)$, scaling $\mathcal{L}_i$ by a large constant violates Equation (54).
  2. **Sign typo in Equation (55)**: The left-hand side of Equation (55) writes $(1 + \theta)\nu_{\overline{\mathscr{G}}}$ instead of $(1 - \theta)\nu_{\overline{\mathscr{G}}}$; the proof in Equation (58) (line 732) explicitly bounds $\mathrm{Pr}(\alpha(\overline{\mathscr{G}}) \leq (1 - \theta)\nu_{\overline{\mathscr{G}}})$.
  3. **Parameter range in Equation (54)**: Equation (54) restricts $\theta > 1$, whereas the proof in Equation (57) holds for all $\theta > 0$ (since $t = \log(1 + \theta) > 0$ whenever $\theta > 0$).
- **Formalized repair & counterexample witness**: `ensemble_hypergraph_chernoff_upper` and `ensemble_hypergraph_chernoff_lower` in `Papers/arxiv-2310.08700/EnsembleHypergraphBounds.lean` assume `‖L i ω‖ ≤ 1` (`λ_{\max}(ℒ_i) ≤ 1`) a.s., prove the upper tail for all `0 < θ`, and formalize the true lower tail `(1 - θ) ν` for `0 ≤ θ < 1`. `erratum_chernoff_requires_upper_bound` proves that without `‖ℒ_i‖ ≤ 1`, a random PSD hypergraph Laplacian `ℒ` equal to `10 • ℒ_{G_{1/2}}` with probability `1 / 10` and `0` with probability `9 / 10` (`𝔼 ℒ = ℒ_{G_{1/2}}`, `ν = λ₁(𝔼 ℒ) = 1`, `θ = 4 > 1`) satisfies `Pr(α(ℒ) ≥ (1 + 4) ν) = 1 / 10 = 0.1` while the unnormalized bound `2 (e^4 / 5^5)^1` is strictly less than `0.06 < 1 / 10`.

### 3. Variance Parameter Definition in Bernstein Bound (Section 5.3, Theorem 6, Equation (64), line 809)

- **Source statement**: Theorem 6 assumes $\mathbb{E}(\mathcal{L}_i^p) \preceq \frac{p!\mathcal{A}_i^2}{2}$ for $p \geq 2$ (Equation (63)) and defines $\sigma^2_{\overline{\mathscr{G}}}$ in Equation (64) using $\sum_{i=1}^N \mathbb{E}\mathcal{L}_i^2$ rather than $\sum_{i=1}^N \mathcal{A}_i^2$.
- **Note**: In Equation (67) (line 833), the subexponential MGF bound $\mathbb{E}\exp(t\mathcal{L}_i) \preceq \exp\left(\frac{t^2}{2(1-t)}\mathcal{A}_i^2\right)$ yields $\sum_{i=1}^N \mathcal{A}_i^2$ inside the trace exponential, not $\sum_{i=1}^N \mathbb{E}\mathcal{L}_i^2$ (since $\mathbb{E}\mathcal{L}_i^2$ can be strictly smaller than $\mathcal{A}_i^2$).
- **Formalized repair & counterexample witness**: `ensemble_hypergraph_bernstein_upper` defines `σSq` via `∑ i, A i ^ 2` from Equation (63). `erratum_bernstein_requires_dominating_square` constructs a centered two-point random Laplacian `ℒ = X • ℒ_{G_{1/2}}` with `Pr(X = 14) = 1 / 197` and `Pr(X = -1 / 14) = 196 / 197` (`𝔼 ℒ = 0`, `σ² = λ₁(𝔼 ℒ²) = 1`), and proves `Pr(α(ℒ) ≥ 14) ≥ 1 / 197 > 2 exp(-14² / (2 (14 + 1)))`.

### 4. Minor Display-Equation Typographical Slips

- **Theorem 3, Equation (52) (line 660)**: The left-hand side prints $\mathrm{Pr}\left(\lambda_k\left(\sum_{i=1}^N\right) \geq \theta\right)$, omitting the summand $\mathcal{X}_i$ from Equation (51).
- **Equations (24)–(25) (lines 384 and 388)**: The index ranges write $i_1, \dots, i_m$ (lowercase $m$) instead of $i_1, \dots, i_M$ (uppercase $M$).

## Source & Attribution

- **Title**: *Algebraic Connectivity Characterization of Ensemble Random Hypergraphs*
- **Author**: Shih-Yu Chang
- **arXiv identifier & version**: `arXiv:2310.08700v2` (`https://arxiv.org/abs/2310.08700`)
- **Compiled TeX source**: `TenConHypergraph_v2.tex`
- **Original copyright & license**: Copyright (c) 2023 Shih-Yu Chang. Licensed under the Creative Commons Attribution 4.0 International License (`CC BY 4.0`, `https://creativecommons.org/licenses/by/4.0/`, legal code `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Adaptation notice**: This Lean 4 formalization is an AI-generated translation and formalization of the mathematical definitions, lemmas, theorems, and proofs of the source paper, provided without warranties under CC BY 4.0; no endorsement by the original author is implied.

## Module Architecture

- `Papers/arxiv-2310.08700.lean`: Root module re-exporting all five formalization submodules.
- `Papers/arxiv-2310.08700/TensorOps.lean`: Multi-index tensor carriers (`MultiIndex`, `SquareTensor`, `UniformTensor`), Einstein product `⋆_M` (`einsteinMul`), unitary and inverse tensors (`IsUnitaryTensor`, `IsInverseTensor`), inner product and Frobenius norm (`tensorInner`, `tensorFrobNorm`), `k`-th largest Hermitian eigenvalue (`kthEigenvalue`), and tensor functional calculus (`tensorFunc`, `tensorExp`, `tensorLog`), including trace-exponential monotonicity/convexity and operator logarithm monotonicity/concavity.
- `Papers/arxiv-2310.08700/HypergraphLaplacian.lean`: Tensor expectation (`tensorExpVal`), Loewner monotonicity (`loewner_mono_tensorExpVal`), operator Jensen inequality for squares (`operator_jensen_sq`), tensor moment- and cumulant-generating functions (`tensorMGF`, `tensorCGF`, `tensorCumulant1`, `tensorCumulant2`), weighted symmetric `2M`-uniform hypergraphs (`WeightedUniformHypergraph`), adjacency/degree/Laplacian tensors (`adjacencyTensor`, `degreeTensor`, `laplacianTensor`, `posSemidef_laplacianTensor`), ensemble Laplacian (`ensembleLaplacian`), `M`-paths and `M`-connectivity (`IsMPath`, `IsMConnected`), the structural zero-eigenvalue subspace `ℰ` (`zeroEigenSubspace`, `finrank_zeroEigenSubspace`, `finrank_zeroEigenSubspace_orthogonal`), algebraic connectivity (`algebraicConnectivity`, `algebraicConnectivity_nonneg`), and Gu–Wei Lemma 3.1 (`algebraicConnectivity_eq_kthEigenvalue`).
- `Papers/arxiv-2310.08700/TensorCourantFischer.lean`: Courant–Fischer max–min and min–max variational characterizations (Theorem 1: `courantFischer_maxMin`, `courantFischer_minMax`), Poincaré isometric compression (`kthEigenvalue_le_kthEigenvalue_one_conjTranspose_mul_mul`), exact isometric attainment (`exists_isometry_kthEigenvalue_one_eq`), and the single random tensor `k`-th eigenvalue Laplace tail bound (Lemma 1: `prob_kthEigenvalue_ge_le`).
- `Papers/arxiv-2310.08700/TensorLiebConcentration.lean`: Concavity of `A ↦ Tr exp(H + log A)` and Lieb–Seiringer joint concavity (Theorem 2: `concaveOn_re_trace_exp_add_conjTranspose_cfc_log`, `liebSeiringer_jointConcavity`, `integral_trace_exp_add_conjTranspose_le`), iterated trace-exponential subadditivity for independent random tensors (Lemma 2: `integral_trace_exp_sum_conjTranspose_le`), and the independent random tensor sum tail bound (Theorem 3: `prob_kthEigenvalue_sum_ge_le`).
- `Papers/arxiv-2310.08700/EnsembleHypergraphBounds.lean`: Upper and lower Chernoff bounds (Theorem 4: `ensemble_hypergraph_chernoff_upper`, `ensemble_hypergraph_chernoff_lower`), Bennett bound (Theorem 5: `ensemble_hypergraph_bennett_upper`), and Bernstein bound (Theorem 6: `ensemble_hypergraph_bernstein_upper`) for the algebraic connectivity of ensemble random hypergraphs, along with formal counterexample witnesses (`erratum_degreeTensor_offDiagonal_nonzero`, `erratum_chernoff_requires_upper_bound`, `erratum_bernstein_requires_dominating_square`) for the formalization notes in `## Formalization Notes`.

## Source-to-Lean Correspondence

| Source Reference (`TenConHypergraph_v2.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2.1, Eq. (4) (Einstein product `⋆_M`) | `einsteinMul`, `einsteinMul_apply` |
| Section 2.1, Eqs. (5)–(10) (unitary, inverse, inner product, Frobenius norm) | `IsUnitaryTensor`, `IsInverseTensor`, `tensorInner`, `tensorFrobNorm`, `tensorFrobNorm_sq` |
| Section 2.1, Eqs. (11)–(18) (Hermitian eigenvalues, functional calculus, `exp`, `log`) | `kthEigenvalue`, `tensorFunc`, `tensorExp`, `tensorLog`, `convexOn_re_tensorTrace_tensorExp`, `tensorLog_mono`, `tensorLog_concave` |
| Section 2.2, Eqs. (19)–(23) (moments, operator Jensen, MGF, CGF, cumulants) | `tensorExpVal`, `loewner_mono_tensorExpVal`, `operator_jensen_sq`, `tensorMGF`, `tensorCGF`, `tensorCumulant1`, `tensorCumulant2` |
| Section 3.1, Eqs. (24)–(26) (adjacency, degree, and Laplacian tensors), Eq. (2) (ensemble Laplacian) | `WeightedUniformHypergraph`, `adjacencyTensor`, `degreeTensor`, `laplacianTensor`, `posSemidef_laplacianTensor`, `ensembleLaplacian` |
| Section 3.2, Eqs. (27)–(30) (`M`-connectivity, algebraic connectivity, Gu–Wei Lemma 3.1) | `IsMPath`, `IsMConnected`, `zeroEigenSubspace`, `algebraicConnectivity`, `algebraicConnectivity_nonneg`, `algebraicConnectivity_eq_kthEigenvalue` |
| Section 4.1, Theorem 1 (Courant–Fischer Theorem for Tensors, Eq. (31)) | `courantFischer_maxMin`, `courantFischer_minMax`, `kthEigenvalue_le_kthEigenvalue_one_conjTranspose_mul_mul`, `exists_isometry_kthEigenvalue_one_eq` |
| Section 4.2, Lemma 1 (Single random tensor `k`-th eigenvalue bound, Eq. (38)) | `prob_kthEigenvalue_ge_le` |
| Section 4.3, Theorem 2 (Lieb–Seiringer Joint Concavity for Tensors, Eqs. (40)–(41)) | `concaveOn_re_trace_exp_add_conjTranspose_cfc_log`, `liebSeiringer_jointConcavity`, `integral_trace_exp_add_conjTranspose_le` |
| Section 4.3, Lemma 2 (Subadditivity of projected tensor CGF, Eqs. (48)–(49)) | `integral_trace_exp_sum_conjTranspose_le` |
| Section 4.4, Theorem 3 (Min–max Laplace transform bound, Eqs. (51)–(52)) | `prob_kthEigenvalue_sum_ge_le` |
| Section 5.1, Theorem 4 (Chernoff Bounds, Eqs. (53)–(55)) | `ensemble_hypergraph_chernoff_upper`, `ensemble_hypergraph_chernoff_lower` |
| Section 5.2, Theorem 5 (Bennett Bounds, Eqs. (59)–(60)) | `ensemble_hypergraph_bennett_upper` |
| Section 5.3, Theorem 6 (Bernstein Bounds, Eqs. (63)–(65)) | `ensemble_hypergraph_bernstein_upper` |
