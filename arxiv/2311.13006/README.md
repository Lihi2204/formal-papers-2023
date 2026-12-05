# Learning-Augmented Dynamic Submodular Maximization (`arXiv:2311.13006`)

Lean 4 (`v4.36.0`) formalization of the compiled mathematical results in
`main.tex` for *Learning-Augmented Dynamic Submodular
Maximization* by Arpit Agarwal and Eric Balkanski (`arXiv:2311.13006`). All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top
of `Mathlib`, `Cslib`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *Learning-Augmented Dynamic Submodular Maximization*
- **Author(s)**: Arpit Agarwal, Eric Balkanski
- **Copyright**: Copyright © 2023 Arpit Agarwal, Eric Balkanski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.13006 (`arXiv:2311.13006`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

In the staged LaTeX source (`main.tex`), Sections 1–6 have empty
section bodies and the six `thm-restate` statement macros (`\lemstreamrobust*`, `\robustwu*`,
`\combinedsol*`, `\sizeA*`, `\dynamicthres*`, `\robustfromdynamic*`) are invoked in Appendices
A–C without their defining `\begin{restatable}` blocks; additionally, lines 679–723 lie inside
an uncompiled `\if 0 ... \fi` block. This formalization proves **100% of the compiled
mathematical content present in `main.tex`**:

1. **Appendix A (`WarmUp.lean`, `main.tex:541-632`)**: the stream window deletion bound
   (`stream_robust_card_sdiff_le`), the warm-up component approximation lemma
   (`robust_wu_approx`), the explicitly stated partition approximation lemma
   (`Lemma~\ref{lem:partition_approx_wu}` → `partition_approx_wu` and
   `partition_approx_wu_expect`), the combined warm-up approximation guarantee
   (`combined_sol_approx`), and the unpredicted-stream insertion bounds
   (`unpredicted_insertions_le_two_mul_error`, `unpredicted_inserted_elems_le_error`).
2. **Appendix B (`UpdateSol.lean`, `main.tex:635-676`)**: both parts of the dynamic threshold
   solution invariant (`sequential_threshold_lower_bound`,
   `dynamic_sol_value_ge_card_mul_threshold`, `dynamic_threshold_marginal_upper_bound`),
   together with the threshold-greedy completion subroutine (`thresholdComplete`).
3. **Appendix C (`Precomp.lean`, `main.tex:725-903`)**: Algorithm 1
   (`\textsc{Robust1FromDynamic}` → `BucketHierarchy`, `robust1Q`, `robust1R`), all three
   properties proved for `\robustfromdynamic*` (Size: `robust1FromDynamic_size_Q`,
   `robust1FromDynamic_size_R`; Value: `robust1FromDynamic_value_lower`,
   `robust1FromDynamic_value_marginal`; Probabilistic Robustness via a genuine adaptive
   uniform-peeling `PMF`: `peelingPMF`, `peelingPMF_robustness`, `peelingPMF_robustness_linear`),
   plus the end-to-end deletion-robust `(1/2 - O(ε))`-approximation theorem
   (`robust_threshold_completion_pointwise`, `robust_threshold_completion_approx`) combining
   `Robust1FromDynamic` with `thresholdComplete`.

## Modules & Correspondence

All declarations live in `namespace Papers.arxiv_2311_13006` and are re-exported by
`Papers/arxiv_2311_13006.lean`.

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Core definitions (`OPT`, `f_S(T)`, `E`, `η`, `V_t`, `V̂_t`, `V_t^1`, `V_t^2`) | `Defs.lean` | `optVal`, `setMarginalGain`, `pmfExpect`, `PredictedStream`, `telescoping_sdiff_eq_sum` |
| `\lemstreamrobust*` (`main.tex:545-568`) | `WarmUp.lean` | `stream_robust_card_sdiff_le` |
| `\robustwu*` (`main.tex:571-582`) | `WarmUp.lean` | `DeletionRobustAlg`, `DynamicSubmodularAlg`, `robust_wu_approx` |
| `Lemma~\ref{lem:partition_approx_wu}` (`main.tex:584-600`) | `WarmUp.lean` | `partition_approx_wu`, `partition_approx_wu_expect` |
| `\combinedsol*` (`main.tex:602-604`) | `WarmUp.lean` | `combineDist`, `combined_sol_approx` |
| `\sizeA*` (`main.tex:606-632`) | `WarmUp.lean` | `unpredictedInsEvents`, `unpredicted_insertions_le_two_mul_error`, `unpredicted_inserted_elems_le_error` |
| `\dynamicthres*` (`main.tex:638-676`) | `UpdateSol.lean` | `sequential_threshold_lower_bound`, `dynamic_sol_value_ge_card_mul_threshold`, `dynamic_threshold_marginal_upper_bound`, `thresholdComplete` |
| `Algorithm~\ref{alg:robustone}` (`main.tex:760-788`) | `Precomp.lean` | `BucketHierarchy`, `robust1Q`, `robust1R` |
| `\robustfromdynamic*` Size (`main.tex:796-816`) | `Precomp.lean` | `robust1FromDynamic_size_Q`, `robust1FromDynamic_size_R` |
| `\robustfromdynamic*` Value (`main.tex:831-865`) | `Precomp.lean` | `robust1FromDynamic_value_lower`, `robust1FromDynamic_value_marginal` |
| `\robustfromdynamic*` Robustness (`main.tex:879-901`) | `Precomp.lean` | `PeelingOracle`, `peelingPMF`, `peelingPMF_gain_robustness`, `peelingPMF_robustness`, `peelingPMF_robustness_linear` |
| End-to-end deletion-robust `(1/2 - O(ε))` completion | `Precomp.lean` | `robust_threshold_completion_pointwise`, `robust_threshold_completion_approx` |
| Joint non-vacuity witnesses | `WarmUp.lean`, `UpdateSol.lean`, `Precomp.lean` | `warmup_nonvacuity_witness`, `updatesol_nonvacuity_witness`, `precomp_nonvacuity_witness` |

## Upstream Reuse

This formalization directly reuses upstream definitions and theorems from `Cslib` and
`CslibFrontier` rather than duplicating them:

- `CslibFrontier.Algorithms.Lean.Submodular.Basic`: `IsSubmodular`, `marginalGain`,
  `IsSubmodular.marginalGain_le`, `IsSubmodular.marginalGain_le_of_monotone`,
  `IsSubmodular.sub_le_sum_marginalGain_sdiff`, `nonneg_of_empty_nonneg_of_monotone`,
  `modularSum`, `weightedCoverage`.
- `CslibFrontier.Algorithms.Lean.Submodular.Greedy`: `submodularGreedy`,
  `card_submodularGreedy_le`, `mem_of_mem_submodularGreedy`,
  `one_sub_exp_neg_one_mul_le_submodularGreedy` (used in `warmup_nonvacuity_witness`).
- `Cslib.Probability.PMF` and `CslibFrontier.Probability.PMF.Expect`: `uniformOfFinset`,
  `sum_map_mul`, `sum_bind_mul`, `sum_affine`.

## Formalization Notes

All notes below refer to `main.tex` (`arXiv:2311.13006`), and
every mathematical discrepancy is accompanied by a compiling counterexample theorem proved under
standard Lean axioms:

1. **Staged source scope (`main.tex:498-522`, `545`, `571`, `604`, `606`, `638`, `679-723`,
   `729`)**: In `main.tex`, Sections 1–6 have empty bodies and
   the six `thm-restate` macros are referenced without their defining blocks; statements are
   reconstructed directly from the compiled proofs in Appendices A–C. The `\if 0 ... \fi` block
   at `main.tex:679-723` is uncompiled and omitted.
2. **Window lower-bound strictness in `\lemstreamrobust*` (`main.tex:554` vs. `main.tex:559,566`)**:
   Line 554 writes the inclusive inequality `t̂_a^- ≥ t - w` for `V̂_t`, whereas the window-union
   interpretation (`V̂_t = ⋃_{i ∈ [t-w, t+w]} V̂_i`) and lines 559 and 566 use the strict
   inequality `t̂_a^- > t - w`. Under the inclusive bound `t̂_a^- ≥ t - w`, `|V̂_t \ V_t|` can
   reach `η + 2w + 1` even when `η = 0`, as verified by
   `Papers.arxiv_2311_13006.counterexample_inclusive_predWindowSet`. Using the strict bound
   `t̂_a^- > t - w` (`PredictedStream.predWindowSet`), `stream_robust_card_sdiff_le` proves
   `|V̂_t \ V_t| ≤ η + 2w` unconditionally.
3. **Nonnegativity standing assumption in `Lemma~\ref{lem:partition_approx_wu}`
   (`main.tex:584-587`)**: While the proof at line 592 implicitly uses `f(∅) = 0` (standard for
   nonnegative submodular maximization), the literal statement omits `0 ≤ f(∅)`. Without
   nonnegativity, `f(S) = |S| - 1` on `Fin 2` violates the claimed bound
   (`Papers.arxiv_2311_13006.counterexample_partition_approx_wu_neg`). Adding `0 ≤ f ∅`,
   `partition_approx_wu` holds for all real `α₁, α₂`.
4. **Slack factor in `\dynamicthres*` (`main.tex:649` vs. `672`) and `\robustfromdynamic*`
   (`main.tex:845` vs. `861`)**: Lines 649 and 845 state additive slack `ε · γ`, whereas the
   compiled proofs at lines 672 and 861 derive `ε · ((1 + ε)/(1 - ε)) · γ`. Under the exact
   snapshot hypotheses of lines 660–675, `ε · γ` can be exceeded
   (`Papers.arxiv_2311_13006.counterexample_dynamic_threshold_slack`), while the proved bound
   `ε · ((1 + ε)/(1 - ε)) · γ` holds unconditionally (`dynamic_threshold_marginal_upper_bound`,
   `robust1FromDynamic_value_marginal`) and is equivalent up to rescaling `ε`.
5. **Level-index direction in the Size proof of `\robustfromdynamic*` (`main.tex:802,807,812`)**:
   Algorithm 1 (`main.tex:772-775`) places levels with `n / 2^l ≤ d/ε + k` (i.e., `l > l̄`) into
   `R`, whereas lines 802, 807, and 812 print `l < l̄`, for which the geometric sum
   `∑_{l < l̄} n / 2^l` exceeds `2 n / 2^(l̄ - 1)`
   (`Papers.arxiv_2311_13006.counterexample_size_R_flipped_index`). Following Algorithm 1's
   `n / 2^l ≤ d/ε + k` condition directly, `robust1FromDynamic_size_R` proves
   `|R| ≤ 2(numThresh + 1)(d/ε + k)`.
6. **Sign-swap typo in the Robustness proof of `\robustfromdynamic*` (`main.tex:889,899-900`)**:
   Line 889 prints `∑ |S_{i,l}| τ_i ≥ f(Q) ≤ (1 + ε) ∑ |S_{i,l}| τ_i` (intending `≤ f(Q) ≤`),
   and lines 899–900 swap `+` and `-`, printing `(1 + ε)` and `((1 + ε)/(1 - ε)) f(Q)` instead
   of `(1 - ε)` and `((1 - ε)/(1 + ε)) f(Q)`. Whenever `𝔼[f(Q)] > 0` and `ε ∈ (0, 1)`, the
   literal printed bound `𝔼[f(Q \ D)] ≥ ((1 + ε)/(1 - ε)) 𝔼[f(Q)]` is strictly impossible by
   monotonicity (`Papers.arxiv_2311_13006.counterexample_robustness_sign_swap`). The exact
   ratio `((1 - ε)/(1 + ε))` (and hence `1 - 2ε`) is proved in `peelingPMF_robustness` and
   `peelingPMF_robustness_linear`.
