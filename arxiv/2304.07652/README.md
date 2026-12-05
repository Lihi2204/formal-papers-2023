# Learned Interpolation for Better Streaming Quantile Approximation with Worst-Case Guarantees

Complete Lean 4 (`v4.36.0`) formalization of Nicholas Schiefer, Justin Y. Chen, Piotr Indyk, Shyam Narayanan, Sandeep Silwal, and Tal Wagner, *"Learned Interpolation for Better Streaming Quantile Approximation with Worst-Case Guarantees"* (`arXiv:2304.07652`). Every definition, lemma, proposition, theorem, and counterexample is proved with zero `sorry` under standard Lean axioms.

## Source & Attribution

- **Title**: *Learned Interpolation for Better Streaming Quantile Approximation with Worst-Case Guarantees*
- **Author(s)**: Nicholas Schiefer, Justin Y. Chen, Piotr Indyk, Shyam Narayanan, Sandeep Silwal, Tal Wagner
- **Copyright**: Copyright © 2023 Nicholas Schiefer, Justin Y. Chen, Piotr Indyk, Shyam Narayanan, Sandeep Silwal, Tal Wagner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.07652 (`arXiv:2304.07652`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All six numbered theoretical claims in `main.tex` (plus the piecewise-linear rank formula `eq:rank` and KLL prefix invariance `S'_b(X) = S_b(X)`) are formalized in `namespace Papers.arxiv_2304_07652`:

| Paper Item | Source Anchor (`arXiv:2304.07652`) | Lean Declaration(s) | Status |
|---|---|---|---|
| Piecewise-linear rank `eq:rank` | `main.tex:198-202` | `LinearCompactor.rankFn`, `LinearCompactor.rankFn_on_segment` | Exact |
| KLL prefix invariance `S'_b(X) = S_b(X)` | `main.tex:264-265` | `Kll.kllStreamRun_prefix_eq`, `linearCompactorSketch_prefix_eq_kll` | Exact |
| Lemma 1 (`lma:displaced-weight`) | `main.tex:295-312` | `LinearCompactor.displaced_weight_literal_counterexample` (disproof), `LinearCompactor.displaced_weight_repaired` (sharp repair) | Case-1 repaired (see below) |
| Lemma 2 (`lma:discarded-endpoints`) | `main.tex:316-345` | `LinearCompactor.exists_discarded_endpoint_eq_sup_error` | Exact (with endpoint retention) |
| Lemma 3 (`lma:compactor-weight-bound`) | `main.tex:349-367` | `LinearCompactor.compactor_weight_bound`, `LinearCompactor.compactor_weight_bound_full` | Exact |
| Theorem 2 (`thm:kll-analysis`, restating Theorem 3 in [KLL16]) | `main.tex:273-279` | `Kll.kll_analysis_literal_sum_to_H_counterexample`, `Kll.kll_analysis_literal_double_exp_counterexample` (disproofs); `Kll.kll_analysis_geometric`, `Kll.kll_analysis_top_fixed` (repairs) | Case-1 repaired (see below) |
| Theorem 3 (`thm:single-linear-compaction`) | `main.tex:372-397` | `LinearCompactor.single_linear_compaction_error`, `LinearCompactor.single_linear_compaction_error_weight` | Exact bound proved via greedy knot selection |
| Theorem 1 (`thm:main`) | `main.tex:244-246`, `404-443` | `linear_compactor_sketch_main`, `linear_compactor_sketch_main_asymptotic` | Exact (`O((1/ε) log² log(1/δ))` space, `≥ 1 - δ` accuracy) |
| Non-vacuity witnesses | — | `nonvacuity_main_theorem`, `nonvacuity_linear_compactor_theorems`, `nonvacuity_kll_analysis` | Concrete non-degenerate instances |

## Module Structure

- `Papers/arxiv_2304_07652.lean` — root umbrella exporting all submodules.
- `Papers/arxiv_2304_07652/LinearCompactor.lean` — `LinearCompactor m`, piecewise-linear rank function `rankFn`, valid/optimal compactions, `lma:discarded-endpoints`, and `lma:displaced-weight` (counterexample and sharp repair).
- `Papers/arxiv_2304_07652/LinearCompactorMerge.lean` — uniform-point compactor construction and merging of a compacted piecewise-linear table with newly arrived items (`2 w₀` smoothing bound).
- `Papers/arxiv_2304_07652/LinearCompactorAnalysis.lean` — `lma:compactor-weight-bound`, greedy knot selection (`exists_compaction_supError_le`), `thm:single-linear-compaction`, and dynamic multi-compaction analysis (`DynLinearCompactor`).
- `Papers/arxiv_2304_07652/KllSketch.lean` — even/odd KLL compaction (`compactHalf`), `O(1)`-space block reservoir sampler with two-sided Hoeffding concentration (`sampler_hoeffding_le`), one-pass streaming vs. level-by-level KLL equivalence, and prefix invariance (`kllStreamRun_prefix_eq`).
- `Papers/arxiv_2304_07652/KllAnalysis.lean` — sequential fair-coin Azuma–Hoeffding martingale analysis (`kll_levels_azuma_le`), deterministic top-levels bound (`kll_top_levels_det_le`), and repaired `thm:kll-analysis` (`kll_analysis_geometric` and `kll_analysis_top_fixed`).
- `Papers/arxiv_2304_07652/KllCounterexamples.lean` — compiling counterexamples to both transcription issues in literal `main.tex:277`.
- `Papers/arxiv_2304_07652/MainTheorem.lean` — genuine one-pass streaming `Cslib.Streaming.Randomized` implementation (`linearCompactorAlg`, `linearCompactorRandomizedAlg`) and `thm:main` (`linear_compactor_sketch_main`, `linear_compactor_sketch_main_asymptotic`).
- `Papers/arxiv_2304_07652/NonVacuity.lean` — unconditional non-degenerate joint-hypothesis witnesses for the headline theorems.

## Upstream Reuse

The formalization builds directly on `Mathlib`, `Cslib`, and `CslibFrontier`:

- **Streaming model**: `Cslib.Streaming.Algorithm`, `Cslib.Streaming.Randomized`, `Cslib.Streaming.Randomized.errorProb` (`CslibFrontier.Computability.Streaming.Basic`).
- **Discrete probability and concentration**: `PMF` (`Cslib.Probability.PMF`), `Cslib.Probability.PMF.seqProcess` and `seqProcess_abs_sub_ge_le` (`CslibFrontier.Probability.Azuma`), `Cslib.Probability.HasBoundedDifferences` and `pi_abs_sub_mean_ge` (`CslibFrontier.Probability.BoundedDifferences`), `Cslib.Probability.PMF.uniformOfFintype` and `uniformOfFintype_pi_map_comp_embedding` (`CslibFrontier.Probability.PMF.Uniform`), `Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le` (`CslibFrontier.Probability.PMF.EventBind`), and `CslibFrontier.Probability.PMF.{Event,ToReal}`.

## Formalization Notes

During formal verification of `main.tex` (`arXiv:2304.07652`), we found two repairable statement discrepancies in intermediate lemmas (`lma:displaced-weight` and the restated `thm:kll-analysis`). Neither affects the main theorem (`thm:main`) or the single-compaction theorem (`thm:single-linear-compaction`), both of which hold with their claimed bounds.

1. **Lemma `lma:displaced-weight` (`main.tex:295-312`, `arXiv:2304.07652`)**:
   - *Literal statement discrepancy*: The stated bound $\sup_{z \in Z} |f(z) - f'(z)| \le \max_i F_i$ (where $F_i = \sum_{j = a_i + 1}^{b_i - 1} w(z_j)$ sums only the discarded interior endpoints between adjacent retained knots $z_{a_i}, z_{b_i} \in Z'$) does not hold as written because the inequality at `main.tex:309` omits the retained right-endpoint weight $w(z_{b_i})$ from $f(z_{b_i}) - f(z_{a_i}) = \sum_{j = a_i + 1}^{b_i} w(z_j)$.
   - *Counterexample*: `Papers.arxiv_2304_07652.LinearCompactor.displaced_weight_literal_counterexample` proves under standard Lean axioms a concrete 6-point compactor `[0, 99/100, 1, 3/2, 2, 3]` with weights `[1, 1, 100, 1, 1, 1]` compacted to `{0, 2, 5}`, where $\max_i F_i = 2$ while $|f(z_1) - f'(z_1)| = 98.99 > 2$.
   - *Sharp repair and downstream preservation*: `Papers.arxiv_2304_07652.LinearCompactor.displaced_weight_repaired` proves the exact bound $|f(z_j) - f'(z_j)| \le F_i + w(z_{b_i}) = f(z_{b_i}) - f(z_{a_i})$. Because the original proof of `thm:single-linear-compaction` (`main.tex:382-389`) relied on the literal bound, we prove `thm:single-linear-compaction` directly via greedy knot selection (`LinearCompactor.exists_compaction_supError_le`), establishing the paper's exact bound $(c + 2) \cdot 2^{H - t + 1}$ in `LinearCompactor.single_linear_compaction_error` (for `4 ∣ tk`).

2. **Theorem `thm:kll-analysis` (`main.tex:273-279`, `arXiv:2304.07652`, restating Theorem 3 in [KLL16])**:
   - *Literal statement discrepancies*: The display at `main.tex:277` contains two transcription discrepancies relative to [KLL16]:
     1. The left-hand side sums $\sum_{h = 1}^H \mathrm{err}(S, x, h)$ up to the full height $H$ rather than stopping at the cutoff height $H' < H$ (making the event independent of $H'$ while the right-hand side decays doubly exponentially in $H - H'$). `Papers.arxiv_2304_07652.Kll.kll_analysis_literal_sum_to_H_counterexample` refutes this for every $C > 0$ and $c \in (1/2, 1)$ on strictly distinct streams of exact KLL length $n = k 2^{H - 1}$.
     2. Even after restricting the left-hand side sum to $h < H'$, the second exponential writes $2^{2(H - H')}$ instead of $(2c)^{H - H'}$ (under geometric capacities $k_h \ge k c^{H - h}$) or $2^{H - H'}$ (when the top $s = H - H'$ levels have fixed capacity $k$ and levels below $H'$ decay geometrically). `Papers.arxiv_2304_07652.Kll.kll_analysis_literal_double_exp_counterexample` refutes the $2^{2(H - H')}$ exponent for every $C > 0$ and $c \in (1/2, 1)$ via a finite Paley–Zygmund lower bound on Rademacher sums (`≥ 3/32`).
   - *Repairs and downstream preservation*: `Papers.arxiv_2304_07652.Kll.kll_analysis_geometric` (base $(2c)^{H - H'}$) and `Papers.arxiv_2304_07652.Kll.kll_analysis_top_fixed` (base $2^{H - H'}$) prove the sharp Azuma–Hoeffding bounds unconditionally, and `linear_compactor_sketch_main` derives the paper's full Theorem 1 space complexity $O((1/\varepsilon) \log^2 \log(1/\delta))$ from the repaired bound.

## Implementation Notes

- In `LinearCompactor.exists_discarded_endpoint_eq_sup_error` (`lma:discarded-endpoints`, `main.tex:316-345`), endpoint retention `RetainsEndpoints` ($z_1, z_{tk} \in Z'$, used at `main.tex:333`) is stated explicitly.
- In the dynamic linear-compactor error analysis (`DynLinearCompactor.cumulative_error_le`, `main.tex:431-436`), using the defining lower bound $k 2^H \ge n$ directly bounds the cumulative compaction error by $12 n^2 / ((tk)^2 2^{H - t}) \le (\varepsilon / 4) n$, accounting for the $2 w_0$ smoothing error when merging newly arrived items below the minimum retained knot (`LinearCompactor.merge_rankFn_sub_step_le`).
