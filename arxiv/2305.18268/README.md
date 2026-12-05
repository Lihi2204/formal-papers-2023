# Formalization of *Efficiency of reversible MCMC methods: elementary derivations and applications to composite methods* (`arXiv:2305.18268`)

## Source & Attribution

- **Title**: *Efficiency of reversible MCMC methods: elementary derivations and applications to composite methods*
- **Author(s)**: Radford M. Neal, Jeffrey S. Rosenthal
- **Copyright**: Copyright © 2024 Radford M. Neal, Jeffrey S. Rosenthal (arXiv:2305.18268v2, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.18268 (`arXiv:2305.18268v2`, revised March 2024); DOI: https://doi.org/10.1017/jpr.2024.48; *Journal of Applied Probability* 62 (2025), 188–208
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, intermediate lemmas, propositions, theorems, corollaries, and counterexamples across Sections 1–8 of `main.tex` (`arXiv:2305.18268v2`, revised March 2024; published in *Journal of Applied Probability* 62 (2025), 188–208). Theorem, proposition, lemma, and corollary numbers below follow the shared sequential counter (1–24) of `main.tex`. Every proof is verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all declarations are isolated inside `namespace Papers.arxiv_2305_18268`.

- **Root module**: `Papers/arxiv_2305_18268.lean` (re-exports all seven sub-modules below).
- **Formalization notes**: See `## Formalization Notes` below.

## Module Organization & Source Correspondence

### 1. `Papers/arxiv_2305_18268/Preliminaries.lean` — Markov Chains, Reversibility, and $L^2(\pi)$ (Section 2)

| Paper Reference | Description | Lean Declaration(s) |
|---|---|---|
| Section 2 (`main.tex:182–255`) | Positive stationary distribution $\pi$, transition matrix $P$, stationarity $\pi P = \pi$, reversibility $\pi(x) P(x, y) = \pi(y) P(y, x)$, and similarity conjugation $D^{1/2} P D^{-1/2}$ | `IsPosProbDist`, `IsTransitionMatrix`, `IsStationary`, `IsReversible`, `sqrtConjMatrix`, `isHermitian_sqrtConjMatrix_iff` |
| Section 2 (`main.tex:256–325`) | Weighted Hilbert space $L^2(\pi)$, zero-mean subspace $L^2_0(\pi)$, centering projection, and self-adjoint transition operator on $L^2(\pi)$ and $L^2_0(\pi)$ | `WeightedL2`, `l2ZeroSubspace`, `WeightedL2.center`, `WeightedL2.matrixOp`, `WeightedL2.matrixOpZero`, `WeightedL2.isSymmetric_matrixOp_of_isReversible`, `WeightedL2.isSymmetric_matrixOpZero` |
| Lemma 1 & Section 2 (`main.tex:254–375`) | Real spectrum, orthogonal real eigenvectors, eigenvalue bounds $[-1, 1]$, strict inequality $\lambda < 1$ on $L^2_0(\pi)$ for irreducible chains, period-2 bipartite structure when $-1$ is an eigenvalue, and i.i.d. sampler $\Pi(x, y) = \pi(y)$ | `reversible_eigenvalue_real`, `reversible_real_eigenvector`, `reversible_eigenvector_orthogonal`, `reversible_eigenvalue_mem_Icc`, `eigenvalue_lt_one_on_l2Zero`, `IsPeriodicPartition`, `IsAperiodicMatrix`, `period_eq_two_of_isReversible`, `isAperiodicMatrix_iff_neg_one_not_eigenvalue`, `abs_eigenvalue_lt_one_on_l2Zero`, `iidMatrix` |

### 2. `Papers/arxiv_2305_18268/AsymptoticVariance.lean` — Path Law, Autocovariances, and Efficiency Dominance (Sections 1–2)

| Paper Reference | Description | Lean Declaration(s) |
|---|---|---|
| Equation (1) (`main.tex:123–153`) | Stationary Markov chain path law, finite-sample variance $N \mathrm{Var}_{\pi, P}(\bar{f}_N)$, limiting asymptotic variance $v(f, P)$, and efficiency dominance $v(f, P) \le v(f, Q)$ | `stationaryPathLaw`, `finiteSampleVar`, `asymptoticVariance`, `EfficiencyDominates` |
| Section 2 (`main.tex:368–408`) | Mean-centering invariance of $v(f, P)$, stationary two-time expectation $\mathbb{E}[f(X_t)g(X_{t+k})] = \langle f, P^k g \rangle_\pi$, lag-$k$ autocovariance $\gamma_k = \langle f, P^k f \rangle_\pi$, and eigenbasis expansion $\gamma_k = \sum_{i=2}^n a_i^2 \lambda_i^k$ | `finiteSampleVar_eq_center`, `asymptoticVariance_eq_center`, `efficiencyDominates_iff_l2Zero`, `expectation_prod_eq_l2Inner`, `lagAutocov`, `lagAutocov_eq_expectation`, `lagAutocov_eq_inner_pow`, `lagAutocov_eq_sum_eigenbasis` |
| Section 3 (`main.tex:454–467`) | Finite-sample variance expansion in terms of lag autocovariances | `finiteSampleVar_eq_sum_lagAutocov` |

### 3. `Papers/arxiv_2305_18268/SpectralVariance.lean` — Spectral and Autocovariance Variance Formulas (Section 3)

| Paper Reference | Description | Lean Declaration(s) |
|---|---|---|
| Proposition 2 (`main.tex:431–447`) | Existence of $v(f, P)$ for every irreducible reversible chain (including periodic chains with $\lambda_n = -1$) and $v(f, P) = \sum_{i=2}^n a_i^2 + 2 \sum_{i=2}^n a_i^2 \frac{\lambda_i}{1 - \lambda_i} = \sum_{i=2}^n a_i^2 \frac{1 + \lambda_i}{1 - \lambda_i}$ | `tendsto_finiteSampleVar_l2Zero`, `asymptoticVariance_eq_sum_l2Zero`, `asymptoticVariance_eq_add_two_mul_sum_l2Zero`, `exists_sorted_eigenbasis_weightedL2`, `vevalform` |
| Section 3 (`main.tex:414–419, 584–589`) | Zero asymptotic variance on alternating period-2 eigenvectors $P f = -f$; i.i.d. asymptotic variance $v(f, \Pi) = \langle f, f \rangle_\pi$ | `asymptoticVariance_eq_zero_of_neg_one_eigenvector`, `asymptoticVariance_iidMatrix` |
| Proposition 3 (`main.tex:598–612`) | Summability of $\gamma_k$ and $v(f, P) = \gamma_0 + 2 \sum_{k=1}^\infty \gamma_k$ (Equation (3)) when $P$ is irreducible, aperiodic, and reversible | `summable_lagAutocov`, `onelagproposition` |

### 4. `Papers/arxiv_2305_18268/SpectralCalculus.lean` — Resolvent Operator $(I - P)^{-1}$ on $L^2_0(\pi)$ (Section 3)

| Paper Reference | Description | Lean Declaration(s) |
|---|---|---|
| Section 3 (`main.tex:633–670`) | Spectral functional calculus on self-adjoint operators, spectral inverse, and $(I - P)^{-1}$ on $L^2_0(\pi)$ | `symmOpFunc`, `symmInv`, `oneSubInv`, `isSymmetric_oneSubInv`, `id_sub_comp_oneSubInv`, `oneSubInv_comp_id_sub` |
| Proposition 4 (`main.tex:673–688`) | Operator form $v(f, P) = 2 \langle f, (I - P)^{-1} f \rangle_\pi - \langle f, f \rangle_\pi = \langle f, f \rangle_\pi + 2 \langle f, P(I - P)^{-1} f \rangle_\pi$ on $L^2_0(\pi)$, and non-invertibility of $I - P$ on full $L^2(\pi)$ | `vprop`, `not_injective_id_sub_matrixOp` |

### 5. `Papers/arxiv_2305_18268/OperatorOrder.lean` — Operator-Monotone Inverse and Efficiency Characterizations (Sections 8 & 4)

| Paper Reference | Description | Lean Declaration(s) |
|---|---|---|
| Lemma 22 (`main.tex:1589–1596`) | Congruence monotonicity $\langle f, X f \rangle \le \langle f, Y f \rangle \implies \langle f, Z X Z f \rangle \le \langle f, Z Y Z f \rangle$ for self-adjoint $Z$ | `Zlemma` |
| Lemma 23 (`main.tex:1621–1630`) | Operator-antitone inversion $J \le K \implies K^{-1} \le J^{-1}$ for strictly positive self-adjoint $J, K$ via $K^{1/2}, K^{-1/2}$ | `IsStrictlyPositiveOp`, `symmSqrt`, `symmInvSqrt`, `inverselemmaoneway` |
| Section 8 (`main.tex:1688–1691`) | $2 \times 2$ diagonal counterexample $J = I$, $K = \mathrm{diag}(5, 1/5)$, $f = (1, 1)$ showing inversion inequality fails for a single vector | `not_pointwise_inverselemmaoneway` |
| Lemma 24 (`main.tex:1739–1745`) | Equivalence $J \le K \iff K^{-1} \le J^{-1}$ for strictly positive self-adjoint $J, K$ | `inverselemma` |
| Proposition 5 (`main.tex:697–705`) | Efficiency dominance iff $\langle f, P(I - P)^{-1} f \rangle_\pi \le \langle f, Q(I - Q)^{-1} f \rangle_\pi$ on $L^2_0(\pi)$ | `pinvprop` |
| Lemma 6 (`main.tex:709–717, 1781–1807`) | Equivalence $\langle f, P(I - P)^{-1} f \rangle_\pi \le \langle f, Q(I - Q)^{-1} f \rangle_\pi \iff \langle f, P f \rangle_\pi \le \langle f, Q f \rangle_\pi$ on $L^2_0(\pi)$ | `effequivlemma` |
| Theorem 7 (`main.tex:735–750`) | Covariance dominance characterization $\langle f, P f \rangle_\pi \le \langle f, Q f \rangle_\pi$ on $L^2_0(\pi)$ and on full $L^2(\pi)$ | `linprop`, `linprop_iff_fullSpace` |
| Lemma 8 (`main.tex:766–772`) | Self-adjoint $J$ satisfies $\langle f, J f \rangle_\pi \ge 0$ iff $J$ (equivalently $D J$) has non-negative eigenvalues | `poslemma` |
| Theorem 9 (`main.tex:800–806`) | $P$ efficiency-dominates $Q$ iff $Q - P$ (equivalently $D(Q - P)$) has all non-negative eigenvalues | `eigenthm`, `eigenthm_iff_op_eigenvalues` |
| Theorem 10 (`main.tex:832–869`) | Reflexivity, antisymmetry (for reversible irreducible chains), and transitivity of efficiency dominance, plus 3-cycle non-reversible counterexample to antisymmetry | `partialord_refl`, `partialord_antisymm`, `partialord_trans`, `not_antisymm_without_reversible` |

### 6. `Papers/arxiv_2305_18268/CombinedAndPeskun.lean` — Combined Chains, Gibbs Samplers, and Peskun's Theorem (Sections 5 & 7)

| Paper Reference | Description | Lean Declaration(s) |
|---|---|---|
| Theorem 11 (`main.tex:891–911`) | $P'$ efficiency-dominates $P$ iff $a P' + (1 - a) Q$ efficiency-dominates $a P + (1 - a) Q$ for $0 < a < 1$ | `efficiencyDominates_convexComb_iff` |
| Theorem 12 (`main.tex:919–950`) | Componentwise improvement for convex combinations $\sum_k a_k P_k$ of reversible (not necessarily irreducible) operators | `gibbsthm` |
| Section 5 (`main.tex:952–1050`) | Block-diagonal Gibbs update improvement and concrete $6 \times 6$ two-component Gibbs example where efficiency dominance holds without Peskun dominance | `blockDiagMatrix`, `blockDiagonal_gibbs_improvement`, `gibbs_six_by_six_example` |
| Lemma 21 (`main.tex:1456–1484`) | Non-negativity of real eigenvalues for matrices with non-negative diagonal, non-positive off-diagonal, and zero row sums | `rowsumlemma` |
| Proposition 20 (`main.tex:1448–1451, 1486–1494`) | Peskun dominance $P(x, y) \ge Q(x, y)$ ($x \ne y$) implies efficiency dominance for irreducible reversible chains | `PeskunDominates`, `peskunprop` |
| Section 7 (`main.tex:1513–1533`) | $3 \times 3$ converse counterexample showing efficiency dominance does not imply Peskun dominance | `not_peskunDominates_of_efficiencyDominates` |

### 7. `Papers/arxiv_2305_18268/EigenResults.lean` — Eigenvalue Dominance, Trace Bounds, and Non-Dominated Chains (Section 6)

| Paper Reference | Description | Lean Declaration(s) |
|---|---|---|
| Proposition 13 (`main.tex:1061–1098`) | Sorted eigenvalue ordering (`EigenDominates`) and proof that efficiency dominance implies eigen-dominance | `eigenvalues_unique_of_antitone`, `EigenDominates`, `eigenefprop` |
| Section 6 (`main.tex:1100–1155`) | $3 \times 3$ counterexamples $P, Q, R$ ($e = 1/20$) showing eigen-dominance (even strict) does not imply efficiency dominance | `not_efficiencyDominates_of_eigenDominates` |
| Theorem 14 (`main.tex:1161–1199`) | Spectral separation $\max_{i \ge 2} \lambda_i(P) \le \min_{j \ge 2} \lambda_j(Q)$ implies $P$ efficiency-dominates $Q$ | `minmaxeigen` |
| Corollary 15 (`main.tex:1206–1223`) | Antithetic chains ($\lambda_2, \ldots, \lambda_n \le 0$) efficiency-dominate i.i.d. sampling $\Pi$ | `antitheticcor` |
| Theorem 16 (`main.tex:1283–1301`) & Corollary 17 (`main.tex:1303–1316`) | Strict trace inequality $\mathrm{tr}(P) < \mathrm{tr}(Q)$ when $P \ne Q$ efficiency-dominates $Q$, and non-comparability of distinct isospectral chains | `tracesame`, `eigensame` |
| Lemma 18 (`main.tex:1324–1356`) | Minimal trace bound $\mathrm{tr}(P) \ge \max(0, (2\pi_{\max} - 1)/\pi_{\max})$ and uniqueness of any nonzero diagonal entry at equality | `eigensum`, `eigensum_at_most_one_diag_nonzero` |
| Theorem 19 (`main.tex:1370–1399`) | Minimal-trace reversible irreducible chains cannot be efficiency-dominated by any other reversible chain, with concrete $3 \times 3$ example $P_1$ | `nodom`, `nodom_example_P1` |

## Formalization Notes

None. All 24 numbered statements (Lemma 1 through Lemma 24 in the shared LaTeX counter of `main.tex`) and accompanying examples and counterexamples are formalized directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
