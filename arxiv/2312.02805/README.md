# Formalization of *Limiting Spectra of inhomogeneous random graphs* (`arXiv:2312.02805v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries, and examples from:

- **Title**: *Limiting Spectra of inhomogeneous random graphs*
- **Authors**: Luca Avena, Rajat Subhra Hazra, Nandan Malhotra
- **Source**: `arXiv:2312.02805v1` (`2023-12-05`)

All declarations are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no extra axioms, and no external conjecture assumptions, inside `namespace Papers.arxiv_2312_02805` under [`Papers/arxiv_2312_02805/`](Papers/arxiv_2312_02805/).

## Source & Attribution

- **Title**: *Limiting Spectra of inhomogeneous random graphs*
- **Author(s)**: Luca Avena, Rajat Subhra Hazra, Nandan Malhotra
- **Copyright**: Copyright © 2023 Luca Avena, Rajat Subhra Hazra, Nandan Malhotra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.02805 (`arXiv:2312.02805v1`, 2023-12-05); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- Every mathematical definition, lemma, proposition, theorem, corollary, fact, and example compiled in `main.tex` is formalized in Lean 4.
- Background motivational remarks in Sections 1 and 2.2 summarizing local weak convergence (Benjamini–Schramm / Galton–Watson tree resolvent distributional equations of Bordenave–Lelarge) are not re-proved, as the paper itself explicitly proves all main results without relying on local weak convergence.
- Empirical simulation plots (Figures 1–3) are outside the scope of formal proof; however, the underlying rank-2 connectivity kernel $f(x,y) = \frac{x}{1+x}\frac{y}{1+y} + xy$ on $[0,1]^2$ from Figure 3 is formalized as `figRankTwoKernel` and serves as a joint non-vacuity witness (`main_theorems_joint_nonvacuity_witness`) satisfying all headline theorems simultaneously.
- Where literal statements or equations in `arXiv:2312.02805v1` require adjusted hypotheses, signs, or ambient spaces (notably replacing the non-complete space of analytic functions in Appendix Proposition 0.3 with the Banach space `WeightedContSpace` of weighted bounded continuous functions while independently establishing holomorphy in $z \in \mathbb{C}^+$ via Vitali's theorem), both the compiling counterexample to the literal text and the repaired theorem are provided and recorded under `## Formalization Notes` below.

## Module Map

### Combinatorics, Partition Graphs & Model Setup
- [`SpecialPartitions.lean`](Papers/arxiv_2312_02805/SpecialPartitions.lean): cyclic shift `cyclicShiftPerm`, block permutation `partPerm`, cycle-orbit partition `gammaPi`, closed-walk graph `walkGraph` and collapsed partition graph `partitionGraph` (Definition 2.3), special symmetric partitions `SS(k)` (`IsSpecialSymmetricPartition`, `specialSymmetricFinset`, Definition 2.1), noncrossing pairings `NC_2(k)` (`noncrossingPairingFinset`), low-order characterizations (`m ≤ 3`), crossing witness at `k = 8`, and Kreweras complement equivalence on `NC_2(2m)`.
- [`PartitionTreeBijection.lean`](Papers/arxiv_2312_02805/PartitionTreeBijection.lean): Section 3.1 Remark 1.3 (`not_isTree_walkGraph_of_unique_step`), Properties 1–3, Lemma 1.4 (`even_length_of_isLooplessWalk_isTree`, `even_card_of_isLooplessWalk_isTree`), Proposition 1.6 (`isTree_partitionGraph`, `gammaPiEquivLooplessTreeWalk`), vertex degrees of `partitionGraph` on `NC_2(2m)`, and isomorphism to `ClosedTreeWalk` / rooted planar trees.
- [`ModelDefs.lean`](Papers/arxiv_2312_02805/ModelDefs.lean): kernel assumptions `IsIERKernel` (A.1) and `IsLipschitzIERKernel` (A.4), scaling predicates `IsSparseScaling` (A.2) and `IsDenseScaling`, empirical weight measures and `HasLimitingWeightLaw` (A.3), bounded-Lipschitz discrepancy `blDiscrepancy`, homomorphism density `ierHomDensity`, symmetric Bernoulli matrix ensembles `IsSymmetricBernoulliMatrix` / `IsIERAdjacencyEnsemble`, and canonical product Bernoulli realization.
- [`SpectralCoupling.lean`](Papers/arxiv_2312_02805/SpectralCoupling.lean): Hoffman–Wielandt cubic Lévy bound (`levyDist_spectralMeasure_pow_three_le_trace_sq`), Bernoulli coupling realization (`exists_coupled_symmetricBernoulliMatrix`), quantile weight arrays, and diagonal/centering spectral invariance reductions (Lemma 0.4 via `tendstoSpectralDistributionInProb_zeroDiag_sparseScaledAdj_iff`, and matrix centering).

### Method of Moments (Sections 2.1, 2.2, 3)
- [`MomentSequences.lean`](Papers/arxiv_2312_02805/MomentSequences.lean): sparse and dense limiting moment sequences `sparseMomentSeq` and `denseMomentSeq`, finite-`N` partition sums `empiricalPartitionSum`, and $\lambda \to \infty$ moment asymptotics.
- [`WalkCombinatorics.lean`](Papers/arxiv_2312_02805/WalkCombinatorics.lean): normalized matrix trace expansion over closed walks, edge-multiplicity bounds, and injective fiber embeddings.
- [`ExpectedMoments.lean`](Papers/arxiv_2312_02805/ExpectedMoments.lean): expected sparse moments (Section 3.1 Lemma 1.1 via `expected_moment_sparseScaledAdj_sub_isBigO` and `tendsto_expected_moment_sparseScaledAdj_sub_zero`), general sparse asymptotic limits, vanishing odd moments (Corollary 1.5), and sharpness counterexample for the $\mathrm{O}(N^{-1})$ rate under general $N\varepsilon_N \to \lambda$.
- [`WalkMomentBounds.lean`](Papers/arxiv_2312_02805/WalkMomentBounds.lean): homomorphism integral limits for $\pi \in SS(k)$ (Lemma 1.7) and centered multi-edge moment helpers.
- [`TraceConcentration.lean`](Papers/arxiv_2312_02805/TraceConcentration.lean): sparse expected moments, $\mathrm{O}((\lambda N)^{-1})$ trace variance concentration (Section 3.2 Lemma 2.1), and convergence in probability of normalized traces.
- [`DenseMoments.lean`](Papers/arxiv_2312_02805/DenseMoments.lean): centered zero-diagonal expected moment limits and $L^2$ trace concentration in the dense regime ($\varepsilon_N \to 0$, $N\varepsilon_N \to \infty$).
- [`MomentMethod.lean`](Papers/arxiv_2312_02805/MomentMethod.lean): Carleman uniqueness (Section 3.2 Lemma 2.2), Hankel positive semidefiniteness, limiting measures `sparseLSD` ($\mu_\lambda$) and `denseLSD` ($\mu_f$, with compact support), Theorem 2.7(a,b) (`tendstoSpectralDistributionInProb_sparseScaledAdj`), Theorem 1.1 (`tendstoSpectralDistributionInProb_denseScaledAdj`), Proposition 1.2(a), and Remark 2.8.

### Analytic Resolvent & Stieltjes Transform Approach (Sections 2.1, 2.2, 4, Appendix)
- [`ResolventFoundations.lean`](Papers/arxiv_2312_02805/ResolventFoundations.lean): Banach space `WeightedContSpace` (Eq. (2.10), Appendix Proposition 0.3 with non-completeness counterexample for analytic slices), dominated parametric differentiation `leibniz_hasDerivAt` and `leibniz_contDiffOn` (Appendix Theorem 0.4), matrix resolvent bounds (`differentiableOn_matResolvent`, `l2_opNorm_matResolvent_le`, `im_matResolvent_self_pos`, Section 4.1 Lemma 1.1), Ward's identity (`ward_identity`, `ward_offDiag_le`, Section 4.1 Lemma 1.2), Schur leave-one-out `zeroRowCol`, and exponential Lipschitz bounds (`norm_exp_I_mul_sub_le`, `norm_exp_sub_exp_le`).
- [`KhorunzhyFixedPoint.lean`](Papers/arxiv_2312_02805/KhorunzhyFixedPoint.lean): Bessel–Khorunzhy transform `besselTransform`, expected degree `degreeFn`, contraction operator `khorunzhyOp` on `WeightedContSpace` with uniqueness of holomorphic solutions on $\mathbb{C}^+$, and dense Stieltjes contraction `denseStieltjesOp` with sign counterexample.
- [`ResolventFunctionals.lean`](Papers/arxiv_2312_02805/ResolventFunctionals.lean): Stieltjes transform convergence equivalence (`tendstoInProb_probabilityMeasure_iff_tendstoInProb_resolventTransform`, Section 4.1 Lemma 1.3), functionals `resolventFunctionalG`, `weightedResolventElem`, `constResolventElem`, and canonical Bernoulli transfer.
- [`ResolventConcentration.lean`](Papers/arxiv_2312_02805/ResolventConcentration.lean): Efron–Stein variance bounds for `resolventFunctionalG` and Banach-norm concentration (`tendsto_sq_norm_*`).
- [`DiagonalResolventStep.lean`](Papers/arxiv_2312_02805/DiagonalResolventStep.lean), [`DiagonalResolventApprox.lean`](Papers/arxiv_2312_02805/DiagonalResolventApprox.lean), [`DiagonalResolventRate.lean`](Papers/arxiv_2312_02805/DiagonalResolventRate.lean): Bessel–diagonal resolvent approximation (`prop_analyticStep1_exact_rate`, `prop_analyticStep1_sparse`, Section 4.1 Proposition 1.4) under both exact $\varepsilon_N = \lambda/N$ and general sparse scaling, plus Proposition 1.4 counterexamples.
- [`WeightedResolventBounds.lean`](Papers/arxiv_2312_02805/WeightedResolventBounds.lean): derivative-free Lipschitz bounds for `khorunzhyOp` integrands (Section 4.1 Lemma 1.6) and non-differentiable Lipschitz kernel witness.
- [`ConstKhorunzhyOp.lean`](Papers/arxiv_2312_02805/ConstKhorunzhyOp.lean) and [`WeightedResolventApprox.lean`](Papers/arxiv_2312_02805/WeightedResolventApprox.lean): slice operator `constKhorunzhyOp` and vanishing Banach-norm residuals for $\mathbb{E}[g_N]$ and $\mathbb{E}[G_N]$.
- [`KhorunzhyGlobal.lean`](Papers/arxiv_2312_02805/KhorunzhyGlobal.lean): Vitali normal-families extension from high imaginary part to all of $\mathbb{C}^+$, yielding the global holomorphic fixed point `khorunzhyFixedPoint`.
- [`ResolventMethod.lean`](Papers/arxiv_2312_02805/ResolventMethod.lean): Banach concentration and convergence (Section 4.1 Proposition 1.7), analytic functional limit (`theorem_analyticResolventFunctional`, Theorem 2.9), and Moore–Osgood $u \to 0^+$ derivative limit (Section 4.2 Proposition 2.1).
- [`StieltjesTransform.lean`](Papers/arxiv_2312_02805/StieltjesTransform.lean): Section 4.2 Claim 2.2 exponential bound, sparse Stieltjes representation (Corollary 2.10), `sparseStieltjesKernel` Herglotz/holomorphy properties, and the homogeneous case (Remark 2.12).
- [`DenseStieltjesLip.lean`](Papers/arxiv_2312_02805/DenseStieltjesLip.lean) and [`DenseStieltjes.lean`](Papers/arxiv_2312_02805/DenseStieltjes.lean): $\lambda \to \infty$ Stieltjes limit for Lipschitz and general continuous bounded kernels (Proposition 1.2(b), Corollary 2.11 via `tendsto_sparseStieltjesKernel_atTop`).

### Examples & Joint Non-Vacuity (Section 2.1, Section 2.3)
- [`RankOneExamples.lean`](Papers/arxiv_2312_02805/RankOneExamples.lean): homogeneous Erdős–Rényi semicircle limit (Example 1) and rank-1 multiplicative kernel identification $\mu_f = \mu_s \boxtimes \mu_{r(W)}$ via free product states (Example 1.3).
- [`GraphExamples.lean`](Papers/arxiv_2312_02805/GraphExamples.lean): Chung–Lu random graphs and Kreweras even-moment formula (Example 2), Generalized Random Graph and Norros–Reittu spectral coupling convergence (Examples 3–4), uniform-grid IER graphs (Example 5), and `main_theorems_joint_nonvacuity_witness` on `figRankTwoKernel`.

## Formalization Notes

Literal statement discrepancies identified during the Lean 4 formalization of `arXiv:2312.02805v1` (`main.tex`), together with compiling Lean counterexamples under the paper's stated assumptions and the corresponding repaired formulations proved in `Papers.arxiv_2312_02805`:

### 1. Special Symmetric Partitions & Chung–Lu Moments

#### Definition 2.1 (`main.tex:418–431`): special symmetric partitions $SS(k)$
- **Literal statement**: Definition 2.1 (`main.tex:423–429`) requires that between successive elements $a < b$ of a block $V \in \pi$ with $b > a + 1$, "between $a$ and $b$ there are sub-blocks of even size", written as $\{a_{i_1}, a_{i_1+1}, \ldots, a_{i_1+k_1}\} \in V_1, \ldots, \{a_{i_l}, \ldots, a_{i_l+k_l}\} \in V_l$ with $k_1, \ldots, k_l$ even.
- **Discrepancy**: First, $\{a_{i_1}, a_{i_1+1}, \ldots, a_{i_1+k_1}\}$ has $k_1 + 1$ elements, which is odd when $k_1$ is even; second, even if read as requiring every maximal consecutive sub-block of any block $W$ inside $(a, b)$ to have even cardinality, for $\pi = \{\{0, 5\}, \{1, 4\}, \{2, 3\}\} \in NC_2(6) \subset SS(6)$ (on $\{0, \dots, 5\}$), between $a = 0$ and $b = 5$ the block $W = \{1, 4\}$ has maximal consecutive sub-blocks $\{1\}$ and $\{4\}$ of odd size $1$ (separated by $2 \notin W$), whereas its total intersection $W \cap (0, 5) = \{1, 4\}$ has even cardinality $2$. The exact condition characterizing loopless closed tree walks (`gammaPiEquivLooplessTreeWalk`) is total intersection parity $\lvert W \cap (a, b) \rvert \equiv 0 \pmod 2$.
- **Witness**: `specialSymmetric_six_nonconsecutive_subblock_witness` in [`SpecialPartitions.lean`](Papers/arxiv_2312_02805/SpecialPartitions.lean).
- **Repair**: `IsSpecialSymmetricPartition` enforces `Even #(W.filter fun x => a < x ∧ x < b)`, preserving the exact bijection with loopless closed tree walks (`gammaPiEquivLooplessTreeWalk`).

#### Remark 2.2(2) (`main.tex:442`): $SS(2k) = NC(2k)$ for $1 \le k \le 3$
- **Literal statement**: Remark 2.2(2) asserts $SS(2k) = NC(2k)$ for $1 \le k \le 3$.
- **Discrepancy**: Definition 2.1 (`main.tex:421`) requires every block of a special symmetric partition to have even size, whereas $NC(2k)$ includes partitions with odd-sized blocks (such as the discrete partition $\perp = \{\{1\}, \{2\}\} \in NC(2) \setminus SS(2)$).
- **Counterexample**: `noncrossing_not_specialSymmetric_counterexample` in [`SpecialPartitions.lean`](Papers/arxiv_2312_02805/SpecialPartitions.lean).
- **Repair**: Restricting $NC(2k)$ to partitions whose blocks all have even size yields exact equality with $SS(2k)$ for $k \le 3$, proved in `specialSymmetricFinset_eq_filter_even_of_le_three`.

#### Example 2 (`main.tex:744, 746, 758`): Chung–Lu moment weights use block sizes instead of vertex degrees
- **Literal statement**: In the moment expansion for the Chung–Lu model, `main.tex:744, 758` replaces $t(G_{\gamma\pi}, f, \mu_w)$ by $\prod_{j=1}^{\#(\gamma\pi)} \int_{\mathbb{R}} x^{b_j(\gamma\pi)} \mu_w(\mathrm{d}x)$, where $b_j(\sigma)$ is defined at `main.tex:746` as the size of the $j$-th block of $\sigma$.
- **Discrepancy**: On $NC_2(2k)$, each block $U \in \gamma\pi = K(\pi)$ has size equal to its vertex degree in $G_{\gamma\pi}$ (`degree_partitionGraph_eq_card_of_mem_noncrossingPairingFinset`). However, for $\pi \in SS(2k) \setminus NC_2(2k)$ this equality fails: for $k = 2$ ($2k = 4$) and $\pi = \{\{1, 2, 3, 4\}\} \in SS_1(4)$, $\gamma\pi = \{\{1, 3\}, \{2, 4\}\}$ has two blocks of size $2$, while $G_{\gamma\pi} \cong K_2$ gives each vertex degree $1$. With $\mu_w = \delta_{1/2}$, $t(G_{\gamma\pi}, f, \mu_w) = 1/4 \ne 1/16$.
- **Counterexample**: `chungLu_blockSize_vs_degree_counterexample` in [`GraphExamples.lean`](Papers/arxiv_2312_02805/GraphExamples.lean).
- **Repair**: `integral_pow_two_mul_sparseLSD_chungLu` uses the vertex degree `(partitionGraph π).degree U` in $G_{\gamma\pi}$ for all $\pi \in SS(2m)$, matching both the Kreweras/free-multiplicative term on $NC_2(2m)$ and the subleading $\lambda^{\ell - m}$ terms.

### 2. Moment Rates Under General Sparse Scaling

#### Section 3.1 Lemma 1.1 (`main.tex:1063–1067`): $\mathrm{O}(\lambda^{k/2} N^{-1})$ remainder under $N \varepsilon_N \to \lambda$
- **Literal statement**: Section 3.1 Lemma 1.1 states an $\mathrm{O}(\lambda^{k/2} N^{-1})$ error term under Assumption A.2 ($N \varepsilon_N \to \lambda$).
- **Discrepancy**: When $N \varepsilon_N \to \lambda$ slowly—for instance, $\varepsilon_N = \min(1, (1 + N^{-1/2})/N)$ with $\lambda = 1$—the edge-probability difference $\varepsilon_N - \lambda / N$ contributes a $\Theta(N^{-1/2})$ discrepancy to the expected second moment ($k = 2$), which is not $\mathrm{O}(N^{-1})$.
- **Counterexample**: `expected_moment_sparse_rate_counterexample` in [`ExpectedMoments.lean`](Papers/arxiv_2312_02805/ExpectedMoments.lean).
- **Repair**: `expected_moment_sparseScaledAdj_sub_isBigO` establishes the $\mathrm{O}(N^{-1})$ rate when $\varepsilon_N = \lambda / N$, while `tendsto_expected_moment_sparseScaledAdj_sub_zero` proves $o(1)$ convergence under general `IsSparseScaling` ($N\varepsilon_N \to \lambda$).

### 3. Dense and Sparse Stieltjes Equations & Fixed-Point Signs

#### Proposition 1.2(b) / Eq. `(2.5)` (`main.tex:322–324`): sign in the dense Stieltjes equation and Herglotz uniqueness
- **Literal statement**: Under the convention $S_\mu(z) = \int_{\mathbb{R}} (x - z)^{-1} \mu(\mathrm{d}x)$ (`main.tex:308`), Eq. `(2.5)` writes $z \mathcal{H}(z, x) = 1 + \mathcal{H}(z, x) \int_0^\infty \mathcal{H}(z, y) f(x, y) \mu_w(\mathrm{d}y)$ and asserts uniqueness of the solution $\mathcal{H}$ without explicitly stating the Herglotz sign condition $\operatorname{Im}(\mathcal{H}(z, x)) > 0$.
- **Discrepancy**: With $S_\mu(z) = \int (x - z)^{-1} \mu(\mathrm{d}x)$, the Stieltjes transform maps $\mathbb{C}^+$ into $\mathbb{C}^+$; for $f \equiv 1$ at $z = i$, $S_{\mu_s}(i) = \frac{\sqrt{5}-1}{2} i$ satisfies $i s = -1 - s^2$, not $i s = 1 + s^2$ (as reflected later in `main.tex:2329`). Moreover, without the Herglotz positivity condition $\operatorname{Im}(\mathcal{H}(z, x)) > 0$, even the corrected equation admits the non-Herglotz holomorphic branch $\mathcal{H}_-(z, x) = -z - \mathcal{H}(z, 0)$ when $f \equiv 1$.
- **Counterexamples**: `dense_stieltjes_literal_sign_counterexample` in [`KhorunzhyFixedPoint.lean`](Papers/arxiv_2312_02805/KhorunzhyFixedPoint.lean) and `denseStieltjes_nonherglotz_counterexample` in [`DenseStieltjes.lean`](Papers/arxiv_2312_02805/DenseStieltjes.lean).
- **Repair**: `denseStieltjesKernel_eq` in [`DenseStieltjes.lean`](Papers/arxiv_2312_02805/DenseStieltjes.lean) establishes the consistent equation $z \mathcal{H}(z, x) = -1 - \mathcal{H}(z, x) \int f(x, y) \mathcal{H}(z, y)\,\mu_w(\mathrm{d}y)$ for $z \in \mathbb{C}^+$ and $x \ge 0$, and `denseStieltjesKernel_unique` / `denseStieltjes_unique` explicitly require `0 < (H z x).im`.

#### Remark 2.12 (`main.tex:670`): duplicate $\sqrt{u}$ factor in the homogeneous substitution
- **Literal statement**: Substituting $f \equiv 1$ into Eq. `(2.14)` yields a $\sqrt{u}$ factor outside the Khorunzhy integral $\sqrt{u} \int_0^\infty \frac{J_1(2\sqrt{uv})}{\sqrt{v}} \cdots$, which already expands with $\sqrt{u}$, giving overall factor $u$ instead of $\sqrt{u}$ (unlike Eq. `(2.19)` at `main.tex:673`).
- **Discrepancy**: With an overall factor $u$ multiplying the bounded integral, the right-hand side has right derivative $0$ at $u = 0$, whereas $\phi^*(0, \cdot)$ has nonzero right derivative $i S_{\mu_\lambda}(z)$ at $u = 0$.
- **Counterexample**: `homogeneous_khorunzhy_double_sqrt_counterexample` in [`StieltjesTransform.lean`](Papers/arxiv_2312_02805/StieltjesTransform.lean).
- **Repair**: `khorunzhyFixedPoint_const_one_eq` proves the single-$\sqrt{u}$ equation corresponding to Eq. `(2.19)`.

#### Theorem 2.9 / Eq. `(4.4)` / Section 4.2 Proposition 2.1 (`main.tex:615, 1644, 2133`): missing $i$ factor in $\partial_u G_N(0, z)$
- **Literal statement**: `main.tex:615, 1644, 2133` write $\left.\frac{\partial G_N(u, z)}{\partial u}\right|_{u=0} = S_{A_N}(z)$ (or $\mathbb{E}[\mathrm{tr}\, R_{A_N}(z)]$) without $i$.
- **Discrepancy**: Since $G_N(u, z) = N^{-1}\sum_{j=1}^N e^{i u r_{jj}^N(z)}$, differentiating at $u = 0$ produces $i \cdot \mathrm{tr}\, R_{A_N}(z)$ (used correctly at `main.tex:2145`). At $N = 1$, $A = 0$, $z = i$, $S_A(i) = i$ whereas $\partial_u G_1(0, i) = -1$.
- **Counterexample**: `resolventFunctionalG_deriv_missing_I_counterexample` in [`ResolventMethod.lean`](Papers/arxiv_2312_02805/ResolventMethod.lean).
- **Repair**: `hasDerivAt_mean_resolventFunctionalG_zero` and `hasDerivWithinAt_constKhorunzhyOp_khorunzhyFixedPoint_zero` retain the exact factor $i$.

#### Corollary 2.10 / Example 1 (`main.tex:699, 2197`): $-\iota$ sign in the sparse Stieltjes formula
- **Literal statement**: `main.tex:699` and the final expression of `main.tex:2197` carry a $-\iota$ prefix instead of $+\iota$ (compare Eq. `(2.16)` at `main.tex:650`).
- **Discrepancy**: In `main.tex:2197`, dividing $\iota S_{\mu_\lambda}(z) = -\int_0^\infty e^{-\lambda d_f(y)} I_0(y)\,\mu_w(\mathrm{d}y)$ by $\iota$ gives $+\iota \int_0^\infty \dots$, not $-\iota \int_0^\infty \dots$.
- **Counterexample**: `sparseStieltjes_literal_neg_I_counterexample` in [`StieltjesTransform.lean`](Papers/arxiv_2312_02805/StieltjesTransform.lean).
- **Repair**: `resolventTransform_sparseLSD` and `resolventTransform_sparseLSD_const_one` prove the $+\iota$ formula matching Eq. `(2.16)` and Remark 2.12.

### 4. Resolvent Inequalities, Section 4.1 Proposition 1.4, Lemma 1.6, and Appendix Analysis

#### Section 4.1 Lemma 1.1(i) (`main.tex:1532`): off-diagonal resolvent entries need not map $\mathbb{C}^+$ to $\mathbb{C}^+$
- **Literal statement**: Section 4.1 Lemma 1.1(i) states that for all $1 \le i, j \le N$, $z \mapsto R_A(z)(i,j)$ maps $\mathbb{C}^+ \to \mathbb{C}^+$.
- **Discrepancy**: While diagonal entries $i = j$ have positive imaginary part (`im_matResolvent_self_pos`), off-diagonal entries can have negative imaginary part: for $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and $z = -1 + i$, $\operatorname{Im}(R_A(z)_{0,1}) = -2/5 < 0$.
- **Counterexample**: `matResolvent_offDiag_im_neg_counterexample` in [`ResolventFoundations.lean`](Papers/arxiv_2312_02805/ResolventFoundations.lean).

#### Section 4.1 Lemma 1.2 (`main.tex:1550`): missing diagonal term in Ward's identity
- **Literal statement**: Section 4.1 Lemma 1.2 states $\sum_{l \ne k} |R_A(l,k)|^2 = \eta^{-1} \operatorname{Im}(R_A(k,k))$.
- **Discrepancy**: The equality requires summing over all $l$, including $l = k$; for $A = 0$ ($2\times 2$) and $z = i$, the off-diagonal sum is $0$ while $\operatorname{Im}(R_A(i)_{0,0}) / \operatorname{Im}(i) = 1$.
- **Counterexample**: `ward_offDiag_eq_counterexample` in [`ResolventFoundations.lean`](Papers/arxiv_2312_02805/ResolventFoundations.lean).
- **Repair**: `ward_identity` proves the full sum equality and `ward_offDiag_le` proves the $\le$ inequality used in the proof of Section 4.1 Proposition 1.4.

#### Section 4.1 Proposition 1.4 (`main.tex:1660, 1662`): missing $i u$ in Eq. `(4.7)` and remainder rate under $N \varepsilon_N \to \lambda$
- **Literal statements**: Eq. `(4.7)` (`main.tex:1660`) omits $i u$ on the left-hand side ($\mathbb{E}[e^{r^N_{jj}}]$ instead of $\mathbb{E}[e^{i u r^N_{jj}}]$), and `main.tex:1662` states $q_{N,\lambda}(u,z) = \mathrm{O}(\lambda \sqrt{u} / (\eta^{5/2}\sqrt{N}))$ under Assumption A.2 ($N \varepsilon_N \to \lambda$).
- **Discrepancies**: At $u = 0$ with $f \equiv 1, \lambda = 1, \varepsilon_N = 1/N, z = 2i$, the right-hand side is $1$ while $\mathbb{E}[e^{r^N_{00}}]$ stays bounded away from $1$; and under $N\varepsilon_N = 1 + N^{-1/4}$, the approximation error is $\Theta(N^{-1/4})$ rather than $\mathrm{O}(N^{-1/2})$.
- **Counterexamples**: `analyticStep1_missing_iu_counterexample` and `analyticStep1_slow_scaling_rate_counterexample` in [`DiagonalResolventRate.lean`](Papers/arxiv_2312_02805/DiagonalResolventRate.lean).
- **Repairs**: `prop_analyticStep1_exact_rate` (explicit $\mathrm{O}(N^{-1/2})$ rate for $\varepsilon_N = \lambda/N$) and `prop_analyticStep1_sparse` ($o(1)$ uniformly on compact $u$-intervals for general `IsSparseScaling`) in [`DiagonalResolventApprox.lean`](Papers/arxiv_2312_02805/DiagonalResolventApprox.lean).

#### Exponential Inequality Fact (`main.tex:1666–1668`): missing sign condition $a \ge 0$
- **Literal statement**: `main.tex:1666–1668` asserts $|e^{a\iota z_1} - e^{a\iota z_2}| \le |a|\,|z_1 - z_2|$ for all $a \in \mathbb{R}$ and $z_1, z_2 \in \mathbb{C}^+$.
- **Discrepancy**: For $a < 0$, $\operatorname{Re}(a\iota z) = -a \operatorname{Im}(z) > 0$, so $e^{a\iota z}$ grows exponentially; at $a = -1, z_1 = i, z_2 = 2i$, $|e^1 - e^2| > 1 = |-1|\,|i - 2i|$.
- **Counterexample**: `exp_I_mul_sub_neg_counterexample` in [`ResolventFoundations.lean`](Papers/arxiv_2312_02805/ResolventFoundations.lean).
- **Repair**: `norm_exp_I_mul_sub_le` assumes $0 \le a$ (as satisfied whenever $a = v \ge 0$ in Section 4.1 Proposition 1.4).

#### Proof of Section 4.1 Lemma 1.6 (`main.tex:1882–1885`): differentiability under Lipschitz Assumption A.4
- **Literal statement**: The proof of Section 4.1 Lemma 1.6 assumes Assumption A.4 (Lipschitz in one coordinate) guarantees everywhere existence of $\partial_y f(x, y)$ and constant $\partial_y f(x,y)$.
- **Discrepancy**: Lipschitz functions need not be everywhere differentiable (for example, $f(x,y) = \max(1 - |x-1| - |y-1|, 0)$ satisfies `IsLipschitzIERKernel` yet is not differentiable in $y$ at $(1,1)$).
- **Witness**: `lipschitzIERKernel_not_differentiableAt_witness` in [`WeightedResolventBounds.lean`](Papers/arxiv_2312_02805/WeightedResolventBounds.lean).
- **Repair**: All Lipschitz bounds in [`WeightedResolventBounds.lean`](Papers/arxiv_2312_02805/WeightedResolventBounds.lean) and [`WeightedResolventApprox.lean`](Papers/arxiv_2312_02805/WeightedResolventApprox.lean) are proved without taking derivatives of $f$.

#### Theorem 2.9 & Appendix Proposition 0.3 (`main.tex:602, 620–642, 2841–2894`): Banach completeness fails for analytic functions and high-$\operatorname{Im}(z)$ uniqueness bound
- **Literal statement**: $\mathcal{B}$ (Eq. `(2.10)`) is defined as *analytic* functions $\phi : [0,\infty)^2 \to \mathbb{C}$ with finite weighted supremum norm $\sup_{x,y \ge 0} |\phi(x,y)| / \sqrt{1+y}$, and Appendix Proposition 0.3 asserts completeness of $(\mathcal{B}, \|\cdot\|_{\mathcal{B}})$. Moreover, Theorem 2.9 states uniqueness of the fixed point $\phi^*$ on $\mathbb{C}^+$ implicitly assuming membership in the uniform norm ball at large $\operatorname{Im}(z)$.
- **Discrepancy**: The weighted supremum norm does not preserve real-analyticity under Cauchy limits: `analyticCauchySeq n (x, y) = √((y - 1)² + (n + 1)⁻²) / (1 + y)` is real-analytic for every $n$ and Cauchy in $\|\cdot\|_{\mathcal{B}}$, yet converges in norm to $|y - 1| / (1 + y)$, which is not differentiable at $y = 1$.
- **Counterexample**: `not_differentiableAt_limitNonAnalytic` in [`ResolventFoundations.lean`](Papers/arxiv_2312_02805/ResolventFoundations.lean).
- **Repair**: The fixed-point theory is carried out in the complete normed space `WeightedContSpace` of bounded-weighted *continuous* functions `[0, ∞)² → ℂ`, while holomorphy in $z \in \mathbb{C}^+$ is established separately on all of $\mathbb{C}^+$ via Vitali's theorem (`KhorunzhyGlobal.lean`). In `theorem_analyticResolventFunctional` (`ResolventMethod.lean`), global uniqueness on $\mathbb{C}^+$ explicitly includes the high-$\operatorname{Im}(z)$ norm bound `∃ η > 0, ∃ R ≥ 0, ∀ z, η ≤ z.im → ‖φ z‖ ≤ R` (satisfied by `khorunzhyFixedPoint` via `norm_khorunzhyFixedPoint_le`).

#### Appendix Theorem 0.4 (`main.tex:2896–2905`): $C^1$ conclusion without continuity of $\partial_x f$
- **Literal statement**: Appendix Theorem 0.4 assumes only continuity of $x \mapsto f(x, \omega)$, existence of $\partial_x f$, and local integrable domination of $|\partial_x f|$, and concludes that $g(x) = \int_\Omega f(x, \omega)\,\mu(\mathrm{d}\omega)$ is *continuously* differentiable.
- **Discrepancy**: Taking $(\Omega, \mu) = (\mathrm{Unit}, \delta_{()})$ and $f(x, ()) = x^2 \sin(1/x)$ ($0$ at $x=0$) satisfies all stated hypotheses everywhere on $\mathbb{R}$, yet $g$ is not $C^1$ at $0$.
- **Counterexample**: `leibniz_not_contDiff_one_counterexample` in [`ResolventFoundations.lean`](Papers/arxiv_2312_02805/ResolventFoundations.lean).
- **Repair**: `leibniz_hasDerivAt` establishes differentiability under the stated hypotheses, and `leibniz_contDiffOn` adds almost-everywhere continuity of $x \mapsto \partial_x f(x, \omega)$ to conclude `ContDiffOn ℝ 1`.

### 5. Formalization Note on Simple vs. Multigraph Convention in Section 3.1

- **Property 1 (`main.tex:1140`)**: Property 1 states that if $G_{\gamma\pi}$ is a tree then every block of $\gamma\pi$ has constant parity. In `main.tex:1145`, the proof explicitly excludes walks containing a step between two indices in the same block of $\gamma\pi$ as forming a "self-loop". Because Mathlib's `SimpleGraph` is irreflexive, collapsing steps into `partitionGraph π` automatically discards self-loops unless the loopless condition `IsLooplessWalk (gammaPi π)` is stated alongside `(partitionGraph π).IsTree`. This necessity is recorded in `loopless_needed_for_parity_counterexample` in [`PartitionTreeBijection.lean`](Papers/arxiv_2312_02805/PartitionTreeBijection.lean), and `parity_eq_of_isLooplessWalk_isTree` carries `IsLooplessWalk (gammaPi π)` explicitly (matching the paper's self-loop convention).
