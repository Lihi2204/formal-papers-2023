# Formalization of *An Improved Drift Theorem for Balanced Allocations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Paper: *An Improved Drift Theorem for Balanced Allocations*, by Dimitrios Los and Thomas Sauerwald (`main.tex`; `arXiv:2308.11083v1`, ACM Transactions on Algorithms, Publication Date `2024-10-11`, DOI `10.1145/3673900`).

### 1. Missing positive lower cutoff in Lemma 7.7

- **Compiled location**: `main.tex`, Section 7 (*Lower Bounds*), Lemma 7.7, lines 1462–1510.
- **Note**: The lemma asserts that under constants $c \in (0, 1]$ and $c_{\max} \ge 1$ (with at least one ball allocated uniformly with probability $q \ge c/n$ and at most $c_{\max}$ balls per round), there exist constants $c_1, c_2 > 0$ such that *for every* $z \in (0, c_1 \log n)$ and $m := n \cdot z$,
  $$\mathbb{P}\!\left(|\{i \in [n] : y_i^m \ge z\}| \ge \frac{1}{2} n \cdot e^{-c_2 z}\right) \ge 1 - \frac{1}{2} e^{-1/8}.$$
  In the proof (line 1496), small values $z \in (0, c_3)$ below a constant threshold $c_3 > 0$ are dismissed by *"considering the bins with normalized load at least $c_3$ (and a smaller $c_2$)"*. However, the total ball budget $m := n \cdot z$ scales with $z$ itself rather than remaining $n \cdot c_3$. In particular, for any fixed $c_1, c_2 > 0$ and all sufficiently large $n$, taking $z = 1/n \in (0, c_1 \log n)$ gives $m = n \cdot z = 1$ unit-weight ball in `OneChoice` ($c = 1$, $c_{\max} = 1$). After allocating $1$ ball, at most $1$ bin can have positive normalized load $1 - 1/n \ge 1/n$ (deterministically, $|\{i \in [n] : y_i^1 \ge 1/n\}| \le 1$), while $\frac{1}{2} n \cdot e^{-c_2 / n} > 1$, so the stated event occurs with probability $0 < 1 - \frac{1}{2} e^{-1/8}$.
- **Formal counterexample**: [`Papers.arxiv_2308_11083.oneChoice_overload_count_counterexample`](Papers/arxiv_2308_11083/LowerBounds.lean) proves for all `c₁ > 0` and `c₂ > 0` that for all sufficiently large `n`, setting `z = 1 / n` and `m = 1 = n * z` gives `z ∈ Set.Ioo 0 (c₁ * Real.log n)` while the overload-count probability for unit-weight `OneChoice` is strictly less than `1 - (1 / 2) * Real.exp (-1 / 8)` (in fact `0`).
- **Formalization**: Assuming any fixed positive lower cutoff $z_0 > 0$ and stating the conclusion over $z \in [z_0, c_1 \log n)$ (with $m$ within $1$ of $n \cdot z$, accommodating integer rounding), the bound holds with probability at least $\max\{1 - 4/\sqrt{n},\, 1 - \frac{1}{2} e^{-1/8}\}$. This amended theorem is proved in general form in [`Papers.arxiv_2308_11083.exists_overload_count_lower_bound`](Papers/arxiv_2308_11083/MultinomialTail.lean) and instantiated for $\mathrm{OneChoice}$, $(1+\beta)$, $\mathrm{Quantile}(\delta)$, $\mathrm{TwinningWithQuantile}(\delta)$, $\mathrm{QuantileWithPenalty}(\delta)$, and $\mathrm{ResetMemory}$ in [`LowerBounds.lean`](Papers/arxiv_2308_11083/LowerBounds.lean) (`oneChoice_overload_count_lower_bound`, `onePlusBeta_overload_count_lower_bound`, `quantile_overload_count_lower_bound`, `twinningWithQuantile_overload_count_lower_bound`, `quantileWithPenalty_overload_count_lower_bound`, `resetMemory_overload_count_lower_bound`).

## Source & Attribution

- **Title**: *An Improved Drift Theorem for Balanced Allocations*
- **Author(s)**: Dimitrios Los, Thomas Sauerwald
- **Copyright**: Copyright © 2024 Dimitrios Los, Thomas Sauerwald (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.11083 (`arXiv:2308.11083v1`); DOI: https://doi.org/10.1145/3673900; ACM Transactions on Algorithms
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of every original definition, construction, lemma, proposition, claim, theorem, corollary, and proof in Dimitrios Los and Thomas Sauerwald, *An Improved Drift Theorem for Balanced Allocations* (`main.tex`; `arXiv:2308.11083v1`, ACM Transactions on Algorithms, Publication Date `2024-10-11`, DOI `10.1145/3673900`).

All proofs are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

### Notes on Mathematical Scope

1. **Quantile non-degeneracy ($n \cdot \delta \ge 1$)**: Throughout the paper (Section 2, footnote on $\mathcal{C}_1$, and Section 6.3), quantiles are considered in the non-degenerate regime $n \cdot \delta \ge 1$ (including discrete grid quantiles $\delta \in \{1/n, \dots, (n-1)/n\}$); when $\delta < 1/n$, the predicate $\mathrm{Rank}^t(i) > n \delta$ holds vacuously for every bin and reduces $\mathrm{Quantile}(\delta)$ to $\mathrm{OneChoice}$, whose gap grows unboundedly in $m$ rather than remaining $O(\log n / \delta)$. The upper-bound theorems for $\mathrm{Quantile}(\delta)$, $\mathrm{TwinningWithQuantile}(\delta)$, $\mathrm{QuantileWithPenalty}(\delta)$, the $b$-batched setting, and Appendix B state $1/n \le \delta$ explicitly.
2. **Lemma 7.7**: As stated with $z \in (0, c_1 \log n)$ and $m = n z$, the unguarded claim fails near $z = 1/n$ (where $m = 1$). Both the explicit counterexample (`oneChoice_overload_count_counterexample`) and the amended theorems for $z \in [z_0, c_1 \log n)$ (for any fixed $z_0 > 0$) are formalized and detailed in [Formalization Notes](#formalization-notes).
3. **External literature remark (Section 6.1)**: Section 6.1 includes a remark citing an external $\Omega(\log n / \beta)$ lower bound from Peres, Talwar, and Wieder (RSA 2015, Section 4) for $(1+\beta)$; all theorems, lemmas, corollaries, and proved remarks of the paper itself (including the matching overload/underload tail-count bounds and Section 7 lower bounds) are fully formalized under standard Lean axioms.

## Module Map

The umbrella [`Papers.arxiv_2308_11083`](Papers/arxiv_2308_11083/) exports all 16 leaf modules strictly inside `namespace Papers.arxiv_2308_11083`:

| Module | Summary | Source Correspondence |
|:--- |:--- |:--- |
| [`ExponentialMoments.lean`](Papers/arxiv_2308_11083/ExponentialMoments.lean) | Taylor estimates, 4th-moment bound, finite-MGF weight laws (`IsFiniteMgfZeta`, `IsFiniteMgfWeight`), `dirac 1` and `expMeasure 1` instances | Section 2.2 (Lemma 2.2), Appendix A.1 (Lemma A.2) |
| [`StochasticTools.lean`](Papers/arxiv_2308_11083/StochasticTools.lean) | Geometric-arithmetic recurrences, binomial Chernoff, bounded independent differences, countable i.i.d. spaces (`iidMeasure`, `iidFiltration`, `iidTraj`) | Appendix A.1 (Lemma A.1), Appendix A.3 (Lemmas A.5, A.6) |
| [`Defs.lean`](Papers/arxiv_2308_11083/Defs.lean) | Normalized/sorted loads, bin rank, tie-breaking choice, gap, hyperbolic cosine potentials, prefix majorization, Abel summation | Section 2.1, Section 3 (hyperbolic cosine potential), Appendix A.2 (Lemmas A.3, A.4) |
| [`ProbConditions.lean`](Papers/arxiv_2308_11083/ProbConditions.lean) | Conditions $\mathcal{D}_0, \mathcal{D}_1, \mathcal{C}_1, \mathcal{C}_2$, grid rounding `gridQuantileOf`, worst-case vector `worstCaseProbVec` | Section 2.3 (Proposition 2.3), Appendix B (Claim B.1) |
| [`ProbVectors.lean`](Papers/arxiv_2308_11083/ProbVectors.lean) | Probability vectors for $\mathrm{OneChoice}$, $\mathrm{TwoChoice}$, $d\text{-}\mathrm{Choice}$, $(1+\beta)$, $\mathrm{Quantile}(\delta)$, and random tie-breaking averaging | Section 2.3 (Propositions 2.4–2.6, random tie-breaking) |
| [`GraphicalConductance.lean`](Papers/arxiv_2308_11083/GraphicalConductance.lean) | Regular graph conductance, edge-counting expansion bounds, complete-graph witness | Section 2.3 ($\mathrm{Graphical}(G)$), Section 6.2 (Lemma 6.4) |
| [`MajorizationCoupling.lean`](Papers/arxiv_2308_11083/MajorizationCoupling.lean) | Inverse-CDF coupling on $[0,1]$, discrete integer sorting lemma, pathwise majorization for sequential unit-weight processes | Section 2.1 (Theorem 2.1), Appendix B (Claim B.1) |
| [`Processes.lean`](Papers/arxiv_2308_11083/Processes.lean) | Uniform/Bernoulli/edge measures, potential integrability, disintegration, all process trajectories and moment identities | Sections 2.2–2.3 (Figures 1–3) |
| [`DriftKeyLemma.lean`](Papers/arxiv_2308_11083/DriftKeyLemma.lean) | Deterministic linear hyperbolic cosine potential drift bound on grid and real quantiles via dominant-change and symmetry cases | Section 3 (Lemma 3.4), Section 4 (Claim 4.1, Figures 4–7) |
| [`DriftTools.lean`](Papers/arxiv_2308_11083/DriftTools.lean) | Step-level potential decompositions, Taylor/MGF estimates for bounded or finite-MGF steps | Section 5 (Lemmas 5.1, 5.4, 5.5) |
| [`DriftTheorem.lean`](Papers/arxiv_2308_11083/DriftTheorem.lean) | Improved hyperbolic cosine drift theorem, Markov gap/tail extraction, weighted sequential corollary, random tie-breaking invariance, PTW-style theorem without $\mathcal{C}_2$ | Sections 3–5 (Theorems 3.1, 3.3, 4.2; Corollaries 3.2, 5.2; random tie-breaking remark) |
| [`MultinomialFKG.lean`](Papers/arxiv_2308_11083/MultinomialFKG.lean) | Thinned multinomial negative association via 3-chain FKG (`ProbabilityTheory.fkg_sum_monotone`), overload variance bound, adapted thinning domination | Section 7 (Lemmas 7.1, 7.7) |
| [`MultinomialTail.lean`](Papers/arxiv_2308_11083/MultinomialTail.lean) | Binomial point-mass lower bounds, $\Omega(\log n)$ multinomial gap, $[z_0, c_1 \log n)$ overload counts, $\mathsf{Exp}(1)$ heavy-ball gap, unsampled-bin bounded differences | Section 7 (Lemmas 7.1, 7.7, 7.8; weighted lower-bound and coupon-collector remarks) |
| [`Applications.lean`](Papers/arxiv_2308_11083/Applications.lean) | Gap & tail-count bounds for $(1+\beta)$, $d$-Choice, weighted $\mathrm{Graphical}(G)$, $\mathrm{Quantile}(\delta)$, $\mathrm{TwinningWithQuantile}(\delta)$, $\mathrm{QuantileWithPenalty}(\delta)$, and $\mathcal{D}_0/\mathcal{D}_1$ processes | Sections 6.1–6.5 (Theorems 6.1, 6.5–6.8), Appendix B |
| [`BatchedApplications.lean`](Papers/arxiv_2308_11083/BatchedApplications.lean) | Weighted $\mathrm{ResetMemory}$, $b$-batched upper bound, and $n = 8$ joint intended-domain non-vacuity checks | Sections 6.6–6.7 (Theorems 6.9, 6.10) |
| [`LowerBounds.lean`](Papers/arxiv_2308_11083/LowerBounds.lean) | Process specializations of Section 7 lower bounds, Section 7 remarks, `oneChoice_overload_count_counterexample`, and repaired overload bin-count theorems | Section 7 (Lemmas 7.1, 7.7, 7.8; Corollaries 7.2–7.4; Remarks) |

## Shared Carriers Reused

The formalization builds directly on canonical shared carriers and results from `Mathlib`, `TauCeti`, and `PaperLib`:
- Sorted tuples and majorization: `PaperLib.Analysis.Convex.Majorization` (`Tuple.sortDesc`, `Tuple.majorizedBy`).
- Discrete product FKG correlation inequality: `PaperLib.Probability.StatisticalMechanics.LatticeCorrelation` (`ProbabilityTheory.fkg_sum_monotone`).
- Bounded-differences concentration: `PaperLib.Probability.Concentration.BoundedDifferences` (`HasBoundedDifferences`, McDiarmid's inequality).
- Exponential distributions and conditional law disintegration: `TauCeti.Probability.Distributions.Exponential.Basic` (`expMeasure`), `TauCeti.MeasureTheory.MeasurableSpace.Option`, `PaperLib.Probability.Kernel.LawSlice`.
- Infinite product filtrations, simple graphs, and Bochner conditional expectation from `Mathlib`.
