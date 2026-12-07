# Extracting Mergers and Projections of Partitions (`arXiv:2306.16915v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Swastik Kopparty and Vishvajeet N, *"Extracting Mergers and Projections of Partitions"* (`arXiv:2306.16915v1`), covering all definitions, theorems, lemmas, and corollaries across Sections 2–6.

## Formalization Notes

All items below refer strictly to the compiled LaTeX source (`main.tex` and its included sections, `arXiv:2306.16915v1`, submitted `2023-06-29`, `CC BY 4.0`).

### 1. Zero-Entropy-Loss Truncation and `+ Ω(1)` in Section 3 (`mergerupperbound.tex`, `results.tex`)

- **Statement discrepancy (Theorem 2, `mergerupperbound.tex`, lines 6–55)**: The theorem takes any integer `m ≤ n` and proves existence of an `ε`-extracting merger `E : ({0,1}^n)^t × {0,1}^d → {0,1}^m` (defined as strong in Definition 4, `mergerdefs.tex`, lines 42–52) by truncating each input block `x_i` to its first `m` bits (producing an `(m · t)`-bit source of min-entropy `m`) and applying a strong `(m, ε)`-extractor `Ext₀ : {0,1}^{mt} × {0,1}^d → {0,1}^m` with zero entropy loss.
  - **Counterexamples in Lean**:
    - `Papers.arxiv_2306_16915.not_exists_strongExtractingMerger_n_one_t_two` ([`MergerUpperBounds.lean`](Papers/arxiv_2306_16915/MergerUpperBounds.lean)): for `n = m = 1`, `t = 2`, any seed length `d`, and `ε < 1 / 3`, no strong `ε`-extracting merger `({0,1}^1)^2 × {0,1}^d → {0,1}^1` exists.
    - `Papers.arxiv_2306_16915.not_exists_zero_loss_paper_extractor` (`ε < 1 / 12`) and `Papers.arxiv_2306_16915.not_exists_zero_loss_paper_avgExtractor` (`ε < 1 / 6`): for `t ≥ 2`, `m ≥ 1`, and any `d`, no zero-entropy-loss strong or average-case strong `(m, ε)`-extractor `{0,1}^{mt} × {0,1}^d → {0,1}^m` exists.
  - **Formalization**:
    - For **weak** extracting mergers and multimergers, truncating directly to `m` (respectively `a`) bits works for every `m ≤ n` (respectively `a ≤ n`, `m = s · a`) with zero entropy-loss slack via `exists_bitstring_isWeakExtractor`, giving seed length `d ≤ log₂((t - 1) m + 1) + 2 log₂(1 / ε) + 3` (`exists_isWeakExtractingMerger_of_le`) and `d ≤ log₂((t - s) a + 1) + 2 log₂(1 / ε) + 3` (`exists_isWeakExtractingMultimerger_mul_of_le`). Average-case-strong-backed constructions also hold for any `b ≤ n` with `b ≥ m + 2 log₂(1 / ε) + 1` (`exists_isWeakExtractingMerger_upper`, `exists_isWeakExtractingMultimerger_upper`).
    - For **strong** extracting mergers and multimergers, truncate each `x_i` to `b ≤ n` bits satisfying `b ≥ m + 4 log₂(1 / ε) + 1`, yielding seed length `d ≤ log₂((t - 1) b + 1) + 4 log₂(1 / ε) + 3` (`exists_isStrongExtractingMerger_upper`, `exists_isStrongExtractingMultimerger_upper`), where Markov conversion from average-case strong extractors accounts for the `4 log₂(1 / ε)` term.
- **Minor notation discrepancy (Theorem 3, `mergerupperbound.tex`, lines 76–83)**: For strong extracting multimergers, the upper bound requires the same truncation slack `b ≥ a + 4 log₂(1 / ε) + 1` (`b ≥ a + 2 log₂(1 / ε) + 1` via average-case strong extractors, whereas `exists_isWeakExtractingMultimerger_mul_of_le` needs only `a ≤ n`), and line 80 writes `+ Ω(1)` in the seed-length upper bound rather than `+ O(1)` (`exists_isWeakExtractingMultimerger_upper`, `exists_isStrongExtractingMultimerger_upper`, `exists_isWeakExtractingMultimerger_mul`, `exists_isStrongExtractingMultimerger_mul`).
- **Quantifier order for random-`E` failure (`mergerupperbound.tex`, lines 59–64)**: For each fixed `(j, x)`, defining `f_j(x)` produces a function varying with the seed `j`, whereas the merger property requires a single somewhere-random source independent of `j`. Fixing `y` uniformly across all `j` (`∀ x, ∃ y, ∀ j, E(x, y, j) = 0`) yields a single source `pairFirstSource f` simultaneously refuting both weak and strong extracting mergers with probability at least `1 - 2^n (1 - 2^{-2^d})^{2^n}` (`measureReal_not_isWeakExtractingMerger_ge`, `measureReal_not_isStrongExtractingMerger_ge`).
- **Minor typo (`results.tex`, line 23)**: `"Pick one such x and call it g(x)"` should read `g(y)`.

### 2. Inequality Direction and Unsplit Case in Section 4 (`mergerlowerbound.tex`)

- **Reversed auxiliary inequalities (`mergerlowerbound.tex`, line 162 footnote)**: The footnote states `(1 - D / ((1 - λ) M)) < e^{-2D / ((1 - λ) M)} < e^{-4D / M}` from `1 - x < e^{-2x}` for `x < 1 / 2`. Both inequalities and the auxiliary inequality have reversed signs:
  - `Papers.arxiv_2306_16915.not_footnote_one_sub_lt_exp_neg_two` ([`MergerLowerBounds.lean`](Papers/arxiv_2306_16915/MergerLowerBounds.lean)): refutes `∀ x ∈ (0, 1 / 2), 1 - x < exp (-2x)` at `x = 1 / 4`.
  - `Papers.arxiv_2306_16915.not_footnote_exp_lt_exp`: proves `exp (-4D / M) < exp (-2D / ((1 - λ) M))` whenever `D, M > 0` and `λ < 1 / 2`.
  - **Formalization**: On `[0, 1 / 2]`, the true lower bound is `exp (-2x) ≤ 1 - x` (`one_sub_ge_exp_neg_two`), which gives `exp (-4kD / M) ≤ choose (M - D) k / choose M k` whenever `D ≤ M / 4` and `M / 2 < M - i` for all `i < k`.
- **Unsplit `Pr[A_x] ≥ e^{-4λD}` step (`mergerlowerbound.tex`, line 162)**: Before splitting off large `D`, the proof writes `Pr[A_x] ≥ choose (M - D) (λM) / choose M (λM) ≥ e^{-4λD}`, which fails when `D > (1 - λ) M` because `S \ B` hits every vertex `j ∈ [D]`.
  - **Counterexample in Lean**: `Papers.arxiv_2306_16915.exists_abnormal_conductor_prob_miss_lt_exp` witnesses `C(x, j) = j` on `Fin 2 × Fin 8 → Fin 8` (`ε = 1 / 100`, `γ = 1 / 100`, `λ = 1 / 4`) satisfying every hypothesis of Lemma 2 with `B = ∅`, while `totallyMisses C S 0` has probability `0 < exp (-4 λ D)`.
  - **Formalization**: Split off `D > M / 4` first, where `D > (1 / 7) (λ γ M)^{1/4}` holds directly (`conductor_seed_lower_bound_of_isAbnormalConductor_log`).
- **Parameter-order typo (`mergerlowerbound.tex`, line 227)**: `"(λ, γ)-abnormal"` is a parameter-order typo for `(γ, λ)-abnormal`.

### 3. Factor-of-2 Normalization in Section 5 (`projpart.tex`)

- **Statement discrepancy (Theorem 5, `projpart.tex`, lines 37–59, 67–73)**: The theorem relating 1-bit seedless `(ε, s)`-extracting multimergers to 2-partitions of `[N]^t` states the `s`-dimensional projection upper bound as `(1 + ε) / 2 · N^s` instead of `(1 / 2 + ε) N^s = (1 + 2ε) / 2 · N^s`. This reflects a missing factor of `2` relative to the total-variation normalization `(1 / 2) ∑ |p - q| ≤ ε`, which requires each outcome probability to lie in `[1 / 2 - ε, 1 / 2 + ε]`.
  - **Counterexample in Lean**: At `n = 1, t = 3, s = 2, ε = 1 / 3`, `discreteMaj3` is a strong `(1 / 3, 2)`-extracting multimerger (`Papers.arxiv_2306_16915.exists_strongExtractingMultimerger_oneThird_two` in [`CubePartitionTwo.lean`](Papers/arxiv_2306_16915/CubePartitionTwo.lean)), whereas by `two_part_cube_proj_ge` at `N = 2` every 2-partition of `{0,1}^3` has a 2-dimensional projection of cardinality at least `3 > (1 + 1 / 3) / 2 · 4 = 8 / 3` (`not_exists_partition_unrepaired_oneThird`, `not_paper_seedless_multimerger_iff_unrepaired`).
  - **Formalization**: Replace `(1 + ε) / 2` with `1 / 2 + ε` in both directions (`seedless_multimerger_oneBit_iff_partition`, `seedless_strong_multimerger_oneBit_iff_partition`).

### 4. Golden-Ratio Definition, Threshold Equation, and LP Claim in Section 6 (`partition-multiple.tex`)

- **Piecewise formula vs Figure 2 (Definition 9, Lemma 4, `partition-multiple.tex`, lines 18–36)**: The literal piecewise formula assigns `0` when `|x| > u ∧ |y| > u`, `1` when `|x| ≤ u ∧ |y| ≤ u ∧ |z| ≤ 1 / 2`, and `2` otherwise. On `[0, 1]^3`, the `XY`-projection of part `2` omits only `(u, 1]^2` and has area `1 - (1 - u)^2 > 0.619`.
  - **Counterexample in Lean**: `Papers.arxiv_2306_16915.CubePartitionThree.gr3Raw_projXY_part2_gt` ([`CubePartitionThree.lean`](Papers/arxiv_2306_16915/CubePartitionThree.lean)) computes `volume (projXY {x ∈ unitCube3 | gr3Raw x = 2}) = ENNReal.ofReal (1 - (1 - goldenRatioU)^2)` and proves `0.619 < 1 - (1 - goldenRatioU)^2`.
  - **Formalization**: Formalized Figure 2 (`gr3Repaired`, assigning `0` when `1 - u < x ∧ z ≤ u`, else `1` when `y ≤ 1 / 2`, else `2`), for which all nine 2-dimensional projection areas are bounded by `goldenRatioU ≤ 0.619` (`gr3Repaired_proj_volume_le`).
- **Threshold equation typo (Theorem 7, `partition-multiple.tex`, lines 104–108, 269, 369)**: The RHS is printed as `(1 / 6)(4 - η₀)` instead of `4 - 6η₀` (the defining equation for `λ^* = 4 - 6η₀` from line 269). Solving the printed equation over `[0.5, 1]` yields a root `η > 3 / 4`, at which the discrete 3-partition bound on `[2]^3` and the open 3-cover corollary on `[0, 1]^3` fail.
  - **Counterexample in Lean**: `Papers.arxiv_2306_16915.CubePartitionThree.exists_paper_eta_equation_gt_three_fourths` proves both existence of a root `η ∈ (3 / 4, 1)` to the printed equation and failure of the discrete `[2]^3` bound and open `[0, 1]^3` cover bound for every `η > 3 / 4`.
  - **Formalization**: Replacing `(1 / 6)(4 - η)` by `4 - 6η` gives the unique root `etaStar ∈ [0.5237, 0.524]` (`exists_etaStar`, `etaStar_unique`), for which `thm_three_part_cube_proj` and `open_cover_three_part_cube_proj` hold unconditionally.
- **Optimization maximum (`partition-multiple.tex`, lines 364–370)**: At `η = 0.5264`, the feasible assignment `q = 0`, `q_X = 3η - 1`, `q_Y = 2 - 3η`, `g_X = 1`, `g_Y = 2η + u(η) - 1` satisfies all stated constraints `g_X + g_Y ≤ 2η + u(η)`, `q_X, q_Y ≤ 3η - 1`, and `q + q_X + q_Y ≤ 1` while making the objective strictly greater than `4 - 6η`.
  - **Counterexample in Lean**: `Papers.arxiv_2306_16915.CubePartitionThree.paper_opt_claim_counterexample` proves every constraint and strict exceedance `4 - 6η < q u(η) + q_X min(g_X, 1) + q_Y min(g_Y, 1)` at `η = 0.5264`.
  - **Formalization**: Since `3η - 1 > 1 / 2` for `η > 1 / 2`, the true worst case puts `q_X = 3η - 1`, `q_Y = 2 - 3η`, `q = 0`, yielding the tight LP bound `4 - 6 · etaStar` (`opt_core`).

## Source & Attribution

- **Title**: Extracting Mergers and Projections of Partitions
- **Authors**: Swastik Kopparty, Vishvajeet N
- **Source**: [arXiv:2306.16915v1](https://arxiv.org/abs/2306.16915v1) (`https://arxiv.org/abs/2306.16915v1`; submitted `2023-06-29`)
- **Copyright**: Copyright © 2023 Swastik Kopparty and Vishvajeet N (retained under the source license)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [License Deed](https://creativecommons.org/licenses/by/4.0/) (`https://creativecommons.org/licenses/by/4.0/`) and [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode) (`https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Warranty Disclaimer**: As provided under CC BY 4.0 Section 5, the source work and this adapted formalization are provided "as-is" without warranties of any kind.
- **Modifications / Adaptation Notice**: This AI-generated Lean 4 formalization (`Papers/arxiv_2306_16915/*.lean`), along with `README.md`, is adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors is implied.

## Scope

- **Formalized Scope**: Complete coverage of the compiled LaTeX source (`main.tex` through `partition-multiple.tex`, stopping before the bibliography), including both weak and strong extracting mergers/multimergers (Sections 2–4), seedless 1-bit multimerger / projection equivalences and 2-part cube projections (Section 5), and 3-part cube projections with open-cover corollaries (Section 6). Informal narrative remarks in the Introduction and Section 5 (e.g., general-parameter observations linking BKKKL to threshold partitions) are contextual commentary rather than proved theorems; Section 3.4's generalization to general resilient functions is noted alongside the proved explicit bound for majority (`seedlessMaj`).
- **Discrepancy Repairs**: The localized statement/proof discrepancies identified in the source text are accompanied by explicit Lean counterexamples and amended statements documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Reusable Extractor Foundations | `PaperLib/InformationTheory/Extractor/Basic.lean`, `PaperLib/InformationTheory/Extractor/Existence.lean` | `IsKSource`, `IsFlatKSource`, `IsWeakExtractor`, `IsAvgStrongExtractor`, `IsStrongExtractor`, `exists_bitstring_isWeakExtractor`, `exists_bitstring_isAvgStrongExtractor`, `exists_bitstring_isStrongExtractor`, `not_exists_bitstring_isStrongExtractor_eq` |
| §2 Sources and Mergers | [`Defs.lean`](Papers/arxiv_2306_16915/Defs.lean) | `IsSomewhereRandomSource`, `IsSWhereRandomSource`, `IsStrongExtractingMerger`, `IsWeakExtractingMerger`, `IsStrongExtractingMultimerger`, `IsWeakExtractingMultimerger`, `transportMerger`, `prefixTrunc` |
| §3.1 No Seedless Mergers | [`MergerUpperBounds.lean`](Papers/arxiv_2306_16915/MergerUpperBounds.lean) | `not_isWeakExtractingMerger_seed_zero`, `not_isStrongExtractingMerger_seed_zero`, `not_isWeakExtractingMerger_of_seed_zero`, `not_isStrongExtractingMerger_of_seed_zero` |
| §3.2–3.3 Upper Bounds & Random `E` | [`MergerUpperBounds.lean`](Papers/arxiv_2306_16915/MergerUpperBounds.lean) | `exists_isWeakExtractingMerger_of_le`, `exists_isWeakExtractingMultimerger_mul_of_le`, `exists_isWeakExtractingMerger_upper`, `exists_isStrongExtractingMerger_upper`, `exists_isWeakExtractingMultimerger_upper`, `exists_isStrongExtractingMultimerger_upper`, `uniformMergerMeasure`, `measureReal_not_isWeakExtractingMerger_ge`, `measureReal_not_isStrongExtractingMerger_ge` |
| §3.4 Seedless Majority | [`MergerUpperBounds.lean`](Papers/arxiv_2306_16915/MergerUpperBounds.lean) | `seedlessMaj`, `isStrongExtractingMultimerger_seedlessMaj_odd`, `isStrongExtractingMultimerger_seedlessMaj`, `isWeakExtractingMultimerger_seedlessMaj` |
| §4.1–4.3 Lower Bounds | [`MergerLowerBounds.lean`](Papers/arxiv_2306_16915/MergerLowerBounds.lean) | `totallyMisses`, `mostlyMisses`, `IsAbnormalConductor`, `exists_slice_isAbnormalConductor`, `conductor_seed_lower_bound_of_isAbnormalConductor`, `merger_lower_bound_weak`, `merger_lower_bound_strong`, `merger_lower_bound_weak_of_two_le`, `merger_lower_bound_strong_of_two_le` |
| §5.2 Seedless Multimergers ↔ Partitions | [`CubePartitionTwo.lean`](Papers/arxiv_2306_16915/CubePartitionTwo.lean) | `seedless_multimerger_oneBit_iff_partition`, `seedless_strong_multimerger_oneBit_iff_partition`, `discreteMaj3` |
| §5.3 2-Part Cube Projections | [`CubePartitionTwo.lean`](Papers/arxiv_2306_16915/CubePartitionTwo.lean) | `unitCube3`, `maj3`, `maj3_proj_volume_eq`, `maj3_proj_volume_le`, `two_part_cube_proj_ge`, `open_cover_two_part_cube_proj` |
| §6 3-Part Cube Projections | [`CubePartitionThree.lean`](Papers/arxiv_2306_16915/CubePartitionThree.lean) | `goldenRatioU`, `gr3Repaired`, `gr3Repaired_proj_volume_le`, `set_intersection_inequality`, `etaStar`, `threePartSupport`, `lambda_avg_le`, `qX_add_lambdaY_le_one`, `thm_three_part_cube_proj`, `open_cover_three_part_cube_proj` |

## Modules

Import the formalization modules directly:

```lean
import Papers.arxiv_2306_16915.Defs
import Papers.arxiv_2306_16915.MergerUpperBounds
import Papers.arxiv_2306_16915.MergerLowerBounds
import Papers.arxiv_2306_16915.CubePartitionTwo
import Papers.arxiv_2306_16915.CubePartitionThree
```
