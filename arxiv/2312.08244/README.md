# Capacity of the Treelike Sign Perceptrons Neural Networks with One Hidden Layer – RDT Based Upper Bounds

Formalization in Lean 4 of Mihailo Stojnic, *"Capacity of the treelike sign perceptrons neural networks with one hidden layer – RDT based upper bounds"*, `arXiv:2312.08244` (`arXiv:2312.08244v1`, published in *IEEE Transactions on Information Theory*, DOI `10.1109/tit.2026.3732615`).

## Source & Attribution

- **Title**: *Capacity of the treelike sign perceptrons neural networks with one hidden layer – RDT based upper bounds*
- **Author(s)**: Mihailo Stojnic
- **Copyright**: Copyright © 2023 Mihailo Stojnic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.08244 (`arXiv:2312.08244`); DOI: https://doi.org/10.1109/tit.2026.3732615; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All compiled definitions, lemmas, and theorems in `arXiv:2312.08244v1` are formalized in `namespace Papers.arxiv_2312_08244` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, together with the reusable separable topological Gordon minimax tail comparison module `PaperLib/Probability/RandomMatrix/GordonMinimaxTail.lean`.

### Formalization Fidelity Table

| Source Item | Source Location (`arXiv:2312.08244v1`) | Lean 4 Declaration (`Papers.arxiv_2312_08244`) | Status |
|---|---|---|---|
| Feedforward & 1-hidden-layer TCM SPNN | Section 1.1, Eqs. (1)–(3) | `FeedforwardNet`, `evalFeedforward`, `committeeFeedforwardNet`, `committeeOutput`, `IsTreelikeWeight`, `SphericalTcmWeights`, `tcmWeightMatrix`, `MemorizesData`, `MemorizesAllOnes` | Proved |
| $n$-scaled memory capacity $c(d; \mathrm{sign})$ | Eq. (4) | `stdGaussianStream`, `memoryCapacity`, `stdGaussianScaleArray`, `asymptoticScaledCapacity` | Proved |
| Algebraic representation & **Lemma 1** | Eqs. (12)–(17), Lemma 1 | `signDiscrepancy`, `primalLagrangian`, `randomPrimal`, `memorizesAllOnes_iff_randomPrimal_eq_zero`, `lemma_one_not_memorizes_of_randomPrimal_pos` | Proved |
| Random dual & **Theorem 1** | Section 2.1, Eqs. (21)–(22), Theorem 1 | `randomDualObj`, `randomDual`, `measureReal_randomDual_gt_le_randomPrimal_pos_add`, `theorem_one_random_dual`, `theorem_one_random_dual_binary_labels` | Proved |
| Exact inner saddle point & subcritical limit | Eqs. (24)–(38), (43) | `dualColumnResidual`, `iInf_iSup_randomDualObj_eq`, `randomDual_eq_inf_columnResidual`, `asymptoticDualLimit`, `tendsto_integral_randomDual`, `tendsto_integral_randomDual_of_ge`, `tendsto_integral_randomDual_three_of_ge` | Proved (with repair noted below) |
| **Lemma 2** ($d = 3$ capacity upper bound) | Eqs. (39)–(40), Lemma 2 | `phiGOne`, `phiGTwo`, `rdtCapacityUpperBoundThree`, `rdtCapacityUpperBound_three_eq`, `tendsto_memorizesAllOnes_compl_three_of_gt`, `tendsto_memorizesData_compl_three_of_gt`, `ae_asymptoticScaledCapacity_three_le`, `measureReal_asymptoticScaledCapacity_three_le_eq_one` | Proved (with sharp $\le$ repair noted below) |
| Order-statistic formula & **Theorem 2** (general odd $d$) | Eqs. (44)–(47), Theorem 2 | `orderStatSqMoment`, `phiOneIntegral`, `orderStatSqMoment_eq_phiOneIntegral`, `rdtCapacityUpperBound`, `tendsto_memorizesAllOnes_compl_of_gt`, `tendsto_memorizesData_compl_of_gt`, `ae_asymptoticScaledCapacity_le`, `measureReal_asymptoticScaledCapacity_le_eq_one` | Proved (with sharp $\le$ repair noted below) |
| Non-vacuity witness ($d = 3$, $m(\delta) = 150\delta$) | Lemma 2, Theorem 2 | `one_lt_rdtCapacityUpperBoundThree`, `rdtCapacityUpperBoundThree_lt_fifty`, `capacityBounds_three_nonvacuity_witness` | Proved |

## Modules

- `Papers/arxiv_2312_08244/Umbrella.lean` — Top-level umbrella module re-exporting the formalization.
- `Papers/arxiv_2312_08244/Defs.lean` — Feedforward & spherical treelike committee architectures, `signDiscrepancy`, `randomPrimal`, `randomDual`, `memoryCapacity`, `asymptoticScaledCapacity`, `orderStatSqMoment`, `phiOneIntegral`, `rdtCapacityUpperBound`, `rdtCapacityUpperBoundThree`, and Lemma 1.
- `Papers/arxiv_2312_08244/RowSignProjection.lean` — Rowwise sign-projection squared distance `rowSignDistSq`, Frobenius decoupling, $d = 3$ orthant decompositions, odd-$d$ sign-flip order-statistic expectation identity, and measurable equivariant approximate row minimizers `optRowQ`.
- `Papers/arxiv_2312_08244/OrderStatistics.lean` — Closed-form one-dimensional integral evaluation `orderStatSqMoment_eq_phiOneIntegral`, reciprocal identity `rdtCapacityUpperBound_eq_inv_integral_rowSignDistSq`, exact $d = 1$ and $d = 3$ formulas, positivity of `rdtCapacityUpperBound d`, and the numerical bracket `1 < rdtCapacityUpperBoundThree < 50`.
- `Papers/arxiv_2312_08244/RandomDualComparison.lean` — Borel measurability of memorization sets, binary-label symmetry, Gordon minimax comparison between `randomDual` and `randomPrimal`, and Lipschitz continuity of `randomDual`.
- `Papers/arxiv_2312_08244/RandomDual.lean` — Gaussian Poincaré variance bound, Gaussian log-Sobolev concentration, finite-scale exponential failure bound, and Theorem 1.
- `Papers/arxiv_2312_08244/SingleNeuronLowerBound.lean` — Gordan–Farkas hemisphere duality and Borel–Cantelli almost-sure capacity lower bound `2 ≤ asymptoticScaledCapacity 1 ω` for a single perceptron ($d = 1$).
- `Papers/arxiv_2312_08244/DualExpectationLimit.lean` — Exact inner saddle-point evaluation of `randomDual`, counterexamples to the un-truncated square root in Eq. (24) and subcritical formula in Eq. (38), and exact piecewise limit of `𝔼[randomDual]` for all $\alpha \ge 0$.
- `Papers/arxiv_2312_08244/CapacityBounds.lean` — Lemma 2, Theorem 2, $d = 1$ sharpness counterexample refuting strict `<` in Eq. (47), and concrete $d = 3$ non-vacuity witness.
- `PaperLib/Probability/RandomMatrix/GordonMinimaxTail.lean` — Reusable finite-index and separable topological Gordon minimax Gaussian tail comparison theorems under standard Lean axioms.

## Formalization Notes

Three local algebraic/asymptotic slips in `arXiv:2312.08244v1` were identified, refuted by explicit Lean counterexamples, and sharply repaired so that all main capacity theorems hold unconditionally:

1. **Truncation of negative column residuals in Eq. (24)**: When solving the inner maximization over unit-Frobenius-norm multipliers $\Lambda \in \mathbb{R}^{m \times d}$ in `randomDual`, the paper replaces $\sum_j \|\Lambda_{:,j}\|_2 r_j$ (where $r_j = \|(G - Q)_{:,j}\|_2 - \|H_{:,j}\|_2$) by $\sqrt{\sum_j r_j^2}$ without truncating negative residuals. When all columns satisfy $r_j < 0$ (e.g., $d = 3, \delta = 1, m = 1$ with all-ones matrices $G, H$), Cauchy–Schwarz on nonnegative weights $\|\Lambda_{:,j}\|_2 \ge 0$ yields $\max_j r_j < 0$ rather than $+\sqrt{\sum_j r_j^2} \ge 0$. Formalized in `Papers.arxiv_2312_08244.iInf_iSup_randomDualObj_eq`, `Papers.arxiv_2312_08244.randomDual_eq_inf_columnResidual`, and the explicit counterexample `Papers.arxiv_2312_08244.exists_matrices_randomDual_ne_ta18_formula`.
2. **Subcritical scaling factor $1/\sqrt{d}$ in Eqs. (38) and (43)**: Because negative column residuals maximize over $\Lambda_{:,j} \ge 0$ via $\max_j r_j$ rather than $-\sqrt{\sum_j r_j^2}$, in the subcritical regime $\alpha < \hat{c}(d; \mathrm{sign})$ where $r_j \approx \sqrt{\alpha / \hat{c}} \sqrt{\delta} - \sqrt{\delta} < 0$, the expected random dual converges to $(\sqrt{\alpha / \hat{c}(d; \mathrm{sign})} - 1) / \sqrt{d}$ rather than $\sqrt{\alpha / \hat{c}(d; \mathrm{sign})} - 1$. In the supercritical/critical regime $\alpha \ge \hat{c}(d; \mathrm{sign})$ (which governs Theorem 1, Lemma 2, and Theorem 2), the positive-part $\ell^2$ norm recovers $\sqrt{\alpha / \hat{c}(d; \mathrm{sign})} - 1$ verbatim. Formalized in `Papers.arxiv_2312_08244.asymptoticDualLimit`, `Papers.arxiv_2312_08244.tendsto_integral_randomDual`, `Papers.arxiv_2312_08244.tendsto_integral_randomDual_of_ge`, and the subcritical counterexample `Papers.arxiv_2312_08244.tendsto_integral_randomDual_three_alpha_one_ne_ta28`.
3. **Non-strict inequality in Eqs. (40) and (47)**: Eqs. (39) and (46) establish memorization failure with probability $\to 1$ whenever $\alpha > \hat{c}(d; \mathrm{sign})$, which yields the almost-sure non-strict upper bound $c(d; \mathrm{sign}) \le \hat{c}(d; \mathrm{sign})$ rather than strict inequality $c(d; \mathrm{sign}) < \hat{c}(d; \mathrm{sign})$ in Eqs. (40) and (47). For $d = 1$ ($\hat{c}(1; \mathrm{sign}) = 2$), Gordan–Farkas hemisphere duality gives $c(1; \mathrm{sign}) \ge 2$ almost surely, so $c(1; \mathrm{sign}) = 2$ almost surely and $\mathbb{P}(c(1; \mathrm{sign}) < \hat{c}(1; \mathrm{sign})) = 0$. Formalized in `Papers.arxiv_2312_08244.ae_asymptoticScaledCapacity_le`, `Papers.arxiv_2312_08244.ae_asymptoticScaledCapacity_one_eq_two`, `Papers.arxiv_2312_08244.not_ae_asymptoticScaledCapacity_lt_one`, and `Papers.arxiv_2312_08244.measureReal_asymptoticScaledCapacity_lt_one_eq_zero`.
4. **Numerical table estimates (Table 1)**: The decimal approximations $\hat{c}(3; \mathrm{sign}) \approx 4.025$ and $\hat{c}(5; \mathrm{sign}) \approx 5.769$ in Table 1 are floating-point quadrature values; in Lean we prove exact closed-form integral formulas `rdtCapacityUpperBound_three_eq`, `orderStatSqMoment_eq_phiOneIntegral`, and the rigorous analytical bracket `1 < rdtCapacityUpperBoundThree < 50` (`one_lt_rdtCapacityUpperBoundThree`, `rdtCapacityUpperBoundThree_lt_fifty`).
