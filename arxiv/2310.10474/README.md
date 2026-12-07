# Optimal Transport for Some Symmetric, Multidimensional Integer Partitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Owusu Adu and Daniel Keliher, *"Optimal transport for some symmetric, multidimensional integer partitions"* (`arXiv:2310.10474v1`).

## Formalization Notes

Source: Daniel Owusu Adu and Daniel Keliher, *"Optimal transport for some symmetric, multidimensional integer partitions"* (`arXiv:2310.10474v1`, `main.tex`).

### 1. Definition 2.2: Rectangular-Box Indexing and Non-Closure

- **Source location**: Section 2, `main.tex` lines 186–188.
- **Note**: Definition 2.2 defines an $m$-dimensional partition of $n$ as an array $n_{i_1,\dots,i_m} \in \mathbb{N}$ indexed over a full rectangular box $1 \le i_j \le k_j$ ($1 \le k_j \le n$) with $\min n_{i_1,\dots,i_m} \ge 1$ and total sum $n$. Under this literal phrasing, non-rectangular staircase arrays cannot be represented: in particular, the paper's own first example in Eq. (2.1) ($n = 4$ with top-left entry $2$ and support shape $\{(0,0),(0,1),(1,0)\}$) fails to fit any full $k_1 \times k_2$ box with positive entries, because any $2 \times 2$ positive array with $a(0,0) \ge 2$ has sum $\ge 5 > 4$. Moreover, full positive rectangular arrays are not closed under coordinate-permutation symmetry $\mathrm{sym}_\sigma$ (Definition 2.4): swapping coordinates turns the $2 \times 1$ rectangular partition $a(0,0)=2, a(1,0)=1$ of $3$ into an L-shaped staircase array with $a'(1,1) = 0$.
- **Compiling Lean counterexamples**:
  - `erratum_defMultipart_twoByTwo_sum_ge_four` and `erratum_defMultipart_twoByTwo_not_four` ([`Partitions.lean`](Papers/arxiv_2310_10474/Partitions.lean))
  - `erratum_defMultipart_example21Left_not_fullBox` ([`Partitions.lean`](Papers/arxiv_2310_10474/Partitions.lean))
  - `erratum_defMultipart_not_closed_under_symm` ([`Partitions.lean`](Papers/arxiv_2310_10474/Partitions.lean))
- **Formal repair**: Model $m$-dimensional partitions of $n$ as finite downward-closed lattice cell sets in $\mathbb{N}^{m+1}$ of volume $n$ (`MultiDimPartition m n` over `MultidimYoungDiagram (m + 1)`), proved equivalent via `multiDimPartitionEquivArray` to finitely supported coordinatewise-antitone arrays (`MultiDimArray m n`, allowing trailing zero entries outside a downward-closed support).

### 2. Section 3, Eq. (3.2) and Section 4, Eq. (4.1): Discrete Plan Dimension

- **Source location**: Section 3, `main.tex` lines 361–376; Section 4, `main.tex` lines 428–431.
- **Note**: Eq. (3.2) and Eq. (4.1) formulate $\Pi(\delta_\pi, \delta_{\mathrm{sym}_\sigma(\pi)})$ as $(m+1) \times (m+1)$ matrices $\gamma \in \mathbb{R}^{(m+1) \times (m+1)}$ with scalar index cost $c_{ij} = |i - j|^2$ ($1 \le i,j \le m+1$). However, for $\pi \in \mathcal{P}_m(n)$, the empirical measure $\delta_\pi$ in Eq. (2.3) is uniformly supported on the $n$ lattice points of $\pi$ in $\mathbb{R}^{m+1}$ rather than on $m+1$ scalar points (e.g. for `fig3Partition` with $m = 2$ and $n = 6$, the support size is $6 \neq 2 + 1$).
- **Compiling Lean counterexample**:
  - `erratum_kantorovich_matrix_dim_mismatch` ([`OptimalTransport.lean`](Papers/arxiv_2310_10474/OptimalTransport.lean))
- **Formal repair**: Formulate discrete Kantorovich plans as $n \times n$ nonnegative transportation matrices (`PartitionTransportPlan π₁ π₂ := TauCeti.TransportMatrix (cellUniformPMF π₁) (cellUniformPMF π₂)`) paired with couplings of empirical probability measures in $\mathbb{R}^{m+1}$ under Euclidean ground costs `sqEuclidCost (m + 1)` ($W_2^2$) and `euclidCost (m + 1)` ($W_1$).

### 3. Theorem 4.1: Global Linear Map, Non-Involutions, and Cost/Dimension Restrictions

- **Source location**: Section 4, `main.tex` lines 433–438.
- **Note**: Theorem 4.1 states unconditionally for all $\pi \in \mathcal{P}_m(n)$ and $\sigma \in S_{m+1}$ that $T_\sigma$ induces the optimal plan in Eq. (4.1) and that the piecewise map equal to the identity on $\mathrm{spt}(\delta_\pi) \cap \mathrm{spt}(\delta_{\mathrm{sym}_\sigma(\pi)})$ and $T_\sigma$ elsewhere is optimal for $\delta_\pi$ and $\delta_{\mathrm{sym}_\sigma(\pi)}$. Four distinct obstructions occur without further hypotheses:
  1. The global linear map $T_\sigma$ transports points inside the common support and fails optimality even for $\sigma$-self-symmetric $\pi$ (e.g. $\pi = \{(0,0), (1,0), (0,1)\}$ with $\sigma = (0\;1)$, where $T_\sigma$ has squared cost $4/3 > 0 = W_2^2$).
  2. When $\sigma^2 \neq 1$, the piecewise map need not push $\delta_\pi$ forward to $\delta_{\mathrm{sym}_\sigma(\pi)}$ (e.g. $\pi = \{(0,0,0),(1,0,0),(0,1,0)\}$ under a $3$-cycle).
  3. For squared Euclidean cost ($W_2^2$), even when $\sigma$ is a transposition, the piecewise map can fail optimality because two moved cells at larger squared distance can be re-routed through shifted common cells at lower total squared distance — including on Figure 1 (`fig1Partition`, $(4, 2) \in \mathcal{P}_1(6)$, where piecewise reflection has squared cost $13/3 > 7/3$).
  4. For Euclidean distance ($W_1$), even when $\sigma$ is a transposition, the piecewise map can fail optimality when $\pi \setminus \mathrm{sym}_\sigma(\pi)$ contains non-adjacent cross-diagonal cells, both in $m \ge 2$ ($\sqrt{2}/2 > \sqrt{2}/3$) and in $m = 1$ (on $\lambda = (3, 3, 1, 1)$, $\sqrt{2}/2 > \sqrt{2}/4$). (By contrast, on Figure 1, $\pi \setminus \mathrm{sym}_\sigma(\pi)$ is one-sided, so the piecewise map is optimal for Euclidean distance $W_1 = 5\sqrt{2}/6$: `fig1_piecewiseSymmMap_optimal_euclid`.)
- **Compiling Lean counterexamples**:
  - `erratum_thmMain_linearMap_not_optimal` ([`Counterexamples.lean`](Papers/arxiv_2310_10474/Counterexamples.lean))
  - `erratum_thmMain_piecewiseMap_not_transportMap_of_nonInvolution` ([`Counterexamples.lean`](Papers/arxiv_2310_10474/Counterexamples.lean))
  - `erratum_thmMain_piecewiseMap_not_optimal_transposition` ([`Counterexamples.lean`](Papers/arxiv_2310_10474/Counterexamples.lean))
  - `erratum_thmMain_piecewiseMap_not_optimal_fig1` ([`Counterexamples.lean`](Papers/arxiv_2310_10474/Counterexamples.lean))
  - `erratum_thmMain_piecewiseMap_not_optimal_l2` ([`Counterexamples.lean`](Papers/arxiv_2310_10474/Counterexamples.lean))
  - `erratum_thmMain_piecewiseMap_not_optimal_l2_dim1` ([`Counterexamples.lean`](Papers/arxiv_2310_10474/Counterexamples.lean))
- **Formal repair**: Prove sharp optimality for both squared Euclidean cost (`sqEuclidCost`) and Euclidean distance (`euclidCost`) whenever $\sigma^2 = 1$ and every moved cell $c \in \pi \setminus \mathrm{sym}_\sigma(\pi)$ lies at the minimal lattice distance $\|c - T_\sigma c\|^2 = 2$ (`isOptimalCoupling_piecewiseSymmMap_of_unitBand`, `isKantorovichOptimalTransportMap_piecewiseSymmMap_of_unitBand`, `isMongeMinimizer_piecewiseSymmMap_of_unitBand`, `piecewiseSymmPlan_optimal_of_unitBand`, `isOptimalCoupling_piecewiseSymmMap_of_swap_unitDiff`), which applies in particular to Example 4.1 / Figure 4 (`example41_piecewiseSymmMap_optimal`). For Euclidean distance (`euclidCost`) alone under a transposition $\sigma = \mathrm{swap}\;a\;b$, prove sharp optimality under the weaker one-sidedness condition that either $c_a \le c_b$ for all $c \in \pi \setminus \mathrm{sym}_\sigma(\pi)$ or $c_b \le c_a$ for all $c \in \pi \setminus \mathrm{sym}_\sigma(\pi)$ (`isOptimalCoupling_euclid_piecewiseSymmMap_of_swap_oneSided`, `isKantorovichOptimalTransportMap_euclid_piecewiseSymmMap_of_swap_oneSided`, `isMongeMinimizer_euclid_piecewiseSymmMap_of_swap_oneSided`, `piecewiseSymmPlan_euclid_optimal_of_swap_oneSided`, `wassersteinEDist_one_eq_of_swap_oneSided`), which covers Figure 1 (`fig1_piecewiseSymmMap_optimal_euclid`). Theorem 4.2 is proved unconditionally (`isSelfSymmetric_iff_wassersteinEDist_eq_zero`, `isSelfSymmetric_iff_exists_zero_cost_partitionTransportPlan`).

## Source & Attribution

- **Title**: *Optimal transport for some symmetric, multidimensional integer partitions*
- **Author(s)**: Daniel Owusu Adu, Daniel Keliher
- **Copyright**: Copyright © 2023 Daniel Owusu Adu, Daniel Keliher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.10474 (`arXiv:2310.10474v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalizable compiled definitions, propositions, examples, and theorems from `main.tex` are formalized inside `namespace Papers.arxiv_2310_10474` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three statements in the source manuscript required formal repairs or explicit qualification (documented with compiling counterexamples in `## Formalization Notes`):

1. **Multidimensional partition arrays (Definition 2.2)**: modeled as finite downward-closed lattice cell sets (`MultidimYoungDiagram (m + 1)` of volume `n`, equivalent to finitely supported coordinatewise-antitone arrays `MultiDimArray m n`) so staircase examples from Eq. (2.1) are included and the class is closed under coordinate permutation `symmPartition`.
2. **Discrete plan dimension (Section 3, Eq. (3.2) and Section 4, Eq. (4.1))**: modeled as `n × n` doubly stochastic transportation matrices (`PartitionTransportPlan π₁ π₂` over `cellUniformPMF`) matching the `n`-point support of `partitionMeasure π` in `ℝ^{m+1}`.
3. **Theorem 4.1**: proved sharply under the involution (`σ * σ = 1`) and unit-band (`dist (cellPoint c) (T_σ (cellPoint c)) ^ 2 = 2` on `π \ sym_σ(π)`) hypotheses for both `sqEuclidCost` (`W₂²`) and `euclidCost` (`W₁`), and for `euclidCost` (`W₁`) alone under any transposition `Equiv.swap a b` whenever `π \ sym_σ(π)` is one-sided (`c a ≤ c b` everywhere on `π \ sym_σ(π)`, or `c b ≤ c a` everywhere), across Kantorovich couplings, Monge/Kantorovich transport maps, and discrete plans; counterexamples cover all unamended variants. Theorem 4.2 holds unconditionally for all `m`, `n`, `σ`, and `p ∈ (0, ∞)`.

**Coordinate convention**: Following Eq. (2.3) and Figures 2–4, `MultiDimPartition m n` orders coordinates via `Fin.snoc u α` (array coordinates `0 .. m - 1` followed by height coordinate `m`), matching `MultidimYoungDiagram (m + 1)` up to cyclic coordinate relabeling relative to Eq. (2.2).

## Module Guide

| Paper section / item | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2 Definitions 2.2–2.4 | [`Defs.lean`](Papers/arxiv_2310_10474/Defs.lean) | `MultiDimPartition`, `MultiDimArray`, `multiDimPartitionEquivArray`, `youngDiagram`, `cellPoint`, `partitionMeasure`, `symmLinearIso`, `symmPartition`, `IsSelfSymmetric` |
| §2 Definition 2.1, Eq. (2.1), Definition 2.2 notes | [`Partitions.lean`](Papers/arxiv_2310_10474/Partitions.lean) | `oneDimPartitionCount`, `oneDimPartitions_four`, `oneDimPartitionCount_four`, `oneDimPartitionEquivMultiDimPartition`, `isSelfSymmetric_swap01_iff_isSelfConjugate`, `IsFullBoxArray`, `example21Left`, `example21Right`, `erratum_defMultipart_*` |
| §1 Fig. 1, §2 Definition 2.3, Eq. (2.3), Definition 2.4, Fig. 3 | [`Symmetry.lean`](Papers/arxiv_2310_10474/Symmetry.lean) | `youngDiagram_nonempty`, `isCompact_youngDiagram`, `youngDiagram_injective`, `isProbabilityMeasure_partitionMeasure`, `support_partitionMeasure`, `partitionMeasure_injective`, `youngDiagram_symmPartition_eq`, `partitionMeasure_symmPartition_eq`, `isSelfSymmetric_iff_youngDiagram`, `isSelfSymmetric_iff_partitionMeasure`, `fig1Partition`, `fig3Partition`, `symmPartition_fig1`, `symmPartition_fig3` |
| §3 Optimal transport, Theorem 3.1, lower bounds | [`OptimalTransport.lean`](Papers/arxiv_2310_10474/OptimalTransport.lean) | `cellUniformPMF`, `PartitionTransportPlan`, `exists_optimal_partitionTransportPlan`, `kantorovich_optimal_support_cyclicallyMonotone`, `partitionTransportPlan_optimal_cyclicallyMonotone`, `inducedBijectionCoupling`, `inducedBijectionCoupling_eq_graphPlan`, `wassersteinEDist_partitionMeasure_sq_eq_iInf_bij`, `wassersteinEDist_partitionMeasure_one_eq_iInf_bij`, `two_mul_card_sdiff_div_le_wassersteinEDist_sq`, `two_mul_card_sdiff_div_le_partitionTransportPlan_cost_sq`, `erratum_kantorovich_matrix_dim_mismatch` |
| §4 Theorem 4.1 (repaired), Theorem 4.2, Example 4.1 / Fig. 4 | [`MainResults.lean`](Papers/arxiv_2310_10474/MainResults.lean) | `piecewiseSymmMap`, `piecewiseSymmEquiv`, `piecewiseSymmPlan`, `isOptimalCoupling_piecewiseSymmMap_of_unitBand`, `isKantorovichOptimalTransportMap_piecewiseSymmMap_of_unitBand`, `isMongeMinimizer_piecewiseSymmMap_of_unitBand`, `piecewiseSymmPlan_optimal_of_unitBand`, `isOptimalCoupling_euclid_piecewiseSymmMap_of_swap_oneSided`, `isKantorovichOptimalTransportMap_euclid_piecewiseSymmMap_of_swap_oneSided`, `isMongeMinimizer_euclid_piecewiseSymmMap_of_swap_oneSided`, `piecewiseSymmPlan_euclid_optimal_of_swap_oneSided`, `wassersteinEDist_one_eq_of_swap_oneSided`, `isSelfSymmetric_iff_wassersteinEDist_eq_zero`, `isSelfSymmetric_iff_exists_zero_cost_partitionTransportPlan`, `example41_piecewiseSymmMap_optimal`, `intendedDomainWitness_selfSymmetric` |
| §1 Fig. 1 & §4 Theorem 4.1 counterexamples | [`Counterexamples.lean`](Papers/arxiv_2310_10474/Counterexamples.lean) | `erratum_thmMain_linearMap_not_optimal`, `erratum_thmMain_piecewiseMap_not_transportMap_of_nonInvolution`, `erratum_thmMain_piecewiseMap_not_optimal_transposition`, `erratum_thmMain_piecewiseMap_not_optimal_fig1`, `erratum_thmMain_piecewiseMap_not_optimal_l2`, `erratum_thmMain_piecewiseMap_not_optimal_l2_dim1`, `fig1_piecewiseSymmMap_optimal_euclid` |
