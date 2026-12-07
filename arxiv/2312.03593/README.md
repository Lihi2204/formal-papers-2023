# Streaming Algorithms for the $k$-Submodular Cover Problem (`arXiv:2312.03593v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Streaming Algorithms for the $k$-Submodular Cover Problem*
- **Author(s)**: Wenqi Wang, Gregory Gutin, Yaping Mao, Donglei Du, Xiaoyan Zhang
- **Copyright**: Copyright © 2023 Wenqi Wang, Gregory Gutin, Yaping Mao, Donglei Du, Xiaoyan Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.03593 (`arXiv:2312.03593v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, streaming algorithms, lemmas, and theorems of `arXiv:2312.03593v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing the deterministic streaming abstractions `Cslib.Streaming.Algorithm` (`CslibFrontier.Computability.Streaming.Basic`) and `Cslib.Streaming.MultiPass` (`CslibFrontier.Computability.Streaming.MultiPass`), the value-query monad `Cslib.FreeM` (`Cslib.Algorithms.Lean.Query.FreeM`), and connecting the $k = 1$ special case to `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and `TauCeti.IsSubmodular`.

## Structure & Main Results

| Source item (`main.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2312_03593`) | Summary |
| :--- | :--- | :--- |
| Definition 1 (`Pro1`, L268–277) | `KSet`, `IsKSubmodular`, `IsFeasible`, `IsOptimalCover`, `exists_optimalCover`, `IsBicriteriaApprox` | Weighted $k$-Submodular Cover problem and $(\alpha, \beta)$-bicriteria approximation |
| Preliminaries (`k = 1`, L252, L315–323) | `IsKSubmodular.orthant_submodular`, `IsKSubmodular.pairwise_monotone`, `isKSubmodular_one_iff_cslib`, `isKSubmodular_one_iff_tauCeti` | Orthant submodularity, pairwise monotonicity, and $k = 1$ submodularity bridge |
| Lemma 1 (`lem1`, L325–331) | `lemma1_ksubmodular_upper`, `ksubmodular_le_sum_singletons`, `ksubmodular_le_kappa_mul_weight` | Upper bound by sum of marginal gains over `E(t) \ E(s)` |
| Theorem 1 (Preliminaries, L333–336) | `crawford_reduction`, `crawford_reduction_sub_eps`, `crawford_reduction_calls_eq`, `crawford_exact_beta_counterexample` | $(\alpha, \beta)$-bicriteria $k$-SC to $\frac{\beta}{1+\epsilon}$ / $(\beta - \epsilon)$-approx U$k$-SM reduction |
| Algorithm 1 (`AL1`, L386–411) | `alg1Streaming`, `alg1StepQueryWithSingleton`, `alg1StepQuery`, `eval_alg1StepQuery` | One-pass streaming algorithm with known guess $\overline{w(\mathbf{v})}$ |
| Lemma 2 (`lem2`, L435–458) | `lemma2_monotone`, `lemma2_nonmonotone`, `alg1_of_exists_big` | Guarantee when the output contains a `big` element |
| Lemma 3 (`lem3`, L473–485) | `lemma3_monotone`, `lemma3_nonmonotone`, `lemma3_nonmonotone_k1_counterexample` | Greedy override bound `g(v) - g(v^m) ≤ g(x)` (monotone) and `≤ 2 g(x)` (non-monotone, `k ≥ 2`) |
| Lemma 4 (`lem4`, L514–585) | `lemma4_monotone`, `lemma4_nonmonotone`, `alg1_suffix_utility_ge` | Utility lower bound when no `big` element exists |
| Theorem 2 (`thm1`, L587–600) | `theorem1_monotone`, `theorem1_nonmonotone` | Cost and utility bounds for Algorithm 1 |
| Algorithm 2 (`AL2`, L615–649) & Theorem 3 (`thm2`, L650–666) | `alg2MultiPass`, `theorem2_monotone`, `theorem2_nonmonotone`, `theorem2_memory_le`, `theorem2_queries_per_elem_le` | 2-pass streaming bicriteria ratios, memory, and per-element oracle query bounds |
| Algorithm 3 (`AL3`, L679–731) & Theorem 4 (`thm3`, L734–749) | `alg3Streaming`, `theorem3_monotone`, `theorem3_nonmonotone`, `theorem3_memory_le`, `theorem3_queries_per_elem_le`, `alg3_guess_count_off_by_one` | Single-pass streaming bicriteria ratios, memory, and per-element oracle query bounds |
| Joint non-vacuity witnesses | `monotone_joint_nonvacuity`, `nonmonotone_joint_nonvacuity` | Non-degenerate `Fin 3`, `k = 2` monotone (non-additive) and non-monotone instances |

## Formalization Notes

1. **Theorem 1 (Preliminaries, `main.tex:334–336`, citing Crawford 2023):** Line 333 states that an $(\alpha, \beta)$-bicriteria algorithm for $k$-SC yields a $(\beta - \epsilon)$-approximation for unconstrained $k$-submodular maximization (U$k$-SM), whereas the theorem statement at line 335 writes "For any $\epsilon > 0$, ... a $\beta$-approximation" (omitting "$-\epsilon$"). We prove the sharp reduction `Papers.arxiv_2312_03593.crawford_reduction` (giving factor $\beta / (1 + \epsilon)$) and `Papers.arxiv_2312_03593.crawford_reduction_sub_eps` (giving factor $\beta - \epsilon$ for $0 \le \beta \le 1$) in $\lfloor \log_{1+\epsilon} n \rfloor + 1$ calls, together with `Papers.arxiv_2312_03593.crawford_exact_beta_counterexample` verifying that no finite multiplicative threshold grid can guarantee an exact $\beta$-approximation against a black-box $(1, \beta)$-bicriteria algorithm.
2. **Algorithm 3 initialization, loop ordering, and Theorem 4 constants (`main.tex:685–749`):**
   - Algorithm 3 line 2 (`main.tex:685`, `main.tex:721`) initializes $L := -\infty$; with $L = -\infty$ the update test $L > \epsilon \tau w(x) / g((x, i'))$ (`main.tex:722`) never fires and $\Lambda$ is infinite. Following the proof (`main.tex:739–748`), we initialize $L = +\infty$ (via running maximum density $\kappa_{\mathrm{curr}} = 0$), which decreases monotonically to $L = \epsilon \tau / \kappa$ at termination.
   - Inside the inner loop (`main.tex:695–709`), the index $i'$ from line 4 is preserved separately from the per-guess marginal-gain maximizer at line 14, guesses are scanned in increasing $j$ (decreasing $\lambda_j = (1 - \epsilon)^j B$) so $U$ is non-increasing (`main.tex:729`), and guesses exceeding $U$ are pruned from $\Lambda$ before the final $\arg\max$ (`main.tex:731`).
   - Theorem 4 (`main.tex:735`) writes the utility threshold $(1 - \epsilon)\tau / r$ in the second bicriteria slot (corresponding to bicriteria utility ratio $\beta = (1 - \epsilon) / r$ per `main.tex:284`) and omits the $+1$ from $j = 0 \in \mathbb{N}$ as well as the $O(\cdot)$ and "per element" qualifiers (cf. Theorem 3 at `main.tex:651` and the Conclusion at `main.tex:754`). We prove the exact bounds $|\Lambda| \le \lfloor \ln(\epsilon \tau / (B \kappa)) / \ln(1 - \epsilon) \rfloor + 1$, memory $\le n(\ln(\epsilon \tau / (B \kappa)) / \ln(1 - \epsilon) + 1)$, and per-element queries $\le k(\ln(\epsilon \tau / (B \kappa)) / \ln(1 - \epsilon) + 2)$, together with the explicit witness `Papers.arxiv_2312_03593.alg3_guess_count_off_by_one` showing $|\Lambda| = 2 > 1 = \ln(\epsilon \tau / (B \kappa)) / \ln(1 - \epsilon)$ at $\tau = B = \kappa = 1, \epsilon = 1/2$.
3. **Clarified standing conventions:**
   - The standing condition $k \ge 2$ (`main.tex:203`) is required for the non-monotone results (witnessed by `Papers.arxiv_2312_03593.lemma3_nonmonotone_k1_counterexample` at $k = 1$), while the monotone results hold for all $k \ge 1$.
   - Positive weights $w(x) > 0$ and threshold $\tau > 0$ are assumed so divisions by $w(x)$, $\gamma = w_{\min} / w_{\max}$, $\ln(\gamma / n)$, and $\kappa = \max_{x,i} g((x,i))/w(x)$ are well-defined and $w(\mathbf{v}) \ge w_{\min} > 0$. Theorems 3 and 4 take $\epsilon \in (0, 1)$, while Algorithm 1 / Theorem 2 allow $\epsilon \in (0, 1]$.
   - Pass 1 of Algorithm 2 computes exact $w_{\min} = \min_{x \in \mathcal{X}} w(x)$ and $w_{\max} = \max_{x \in \mathcal{X}} w(x)$ as stated at `main.tex:640` (updating both independently rather than via `elseif` at `main.tex:624`).
