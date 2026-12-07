# RSK-complete Cycle Decompositions (`arXiv:2301.07216`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Agastya Goel and Simon Rubinstein-Salzedo, *RSK-complete Cycle Decompositions* (`arXiv:2301.07216`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three boundary conditions in `main.tex` (`arXiv:2301.07216`) where the compiled statement or proof omits a small-parameter or tail-lower-bound hypothesis. Each item includes a compiling Lean counterexample on genuine permutation and partition types satisfying all standing assumptions of the paper, followed by the sharp amended theorem.

### 1. Tail lower bound `n ≤ σ_{n+k}` in `(n, k)`-tail-monotone concatenation (Section 2)

- **Source location**: `main.tex` (`arXiv:2301.07216`, Section 2 `sec:prelim`, Definition 2.12 at lines 183–190, Theorem 2.13 `Descending Sequence Concatenation` at lines 192–196, and Lemma 2.15 `Displacement Path Expansion` at lines 217–230).
- **Note**: Definition 2.12 defines $\sigma \in S_{n+k}$ to be $(n, k)$-tail-monotone when $\sigma[n+1, n+k]$ is decreasing, $\sigma_{n+1} = n + k$, and $\#\{i \le n : \sigma_i > n\} \le 1$. Line 229 of the proof of `Displacement Path Expansion` asserts that there is at most one $1 \le p \le n$ with $\sigma_p > \sigma_{n+z}$. When $\sigma_{n+k} < n$, multiple prefix entries in $\{1, \dots, n\}$ can exceed $\sigma_{n+z}$ and cause $\sigma_{n+z}$ to bump an extra row.
- **Counterexample (`Papers.arxiv_2301_07216.isTailMonotone_counterexample_five`)**: In $S_5$, the cyclic permutation $\sigma = (3, 4, 2, 5, 1)$ is $(3, 2)$-tail-monotone (with $\sigma_4 = 5$, $\sigma[4, 5] = (5, 1)$ decreasing, and only $\sigma_2 = 4 > 3$), yet $|\Delta(\sigma_5)| = 3 \ne 2$ and $\Gamma(P(\sigma)) = (3, 1, 1) \ne (3, 2) = \Gamma(P(\sigma[1, 3])) + (1, 1)$.
- **Formalized statement**: Adding the hypothesis $n \le \sigma_{n+k}$ (which holds in every application of Theorem 2.13 in Sections 3–4, where $\sigma_{n+k} = n$) restores both `Displacement Path Expansion` (`Papers.arxiv_2301_07216.length_displacementPath_tailMonotone_succ`) and `Descending Sequence Concatenation` (`Papers.arxiv_2301_07216.rowLens_ofPartition_rskShape_tailMonotone`).

### 2. Unique `n = 3` exception for the RSK shape of `D'(n)` (Section 4)

- **Source location**: `main.tex` (`arXiv:2301.07216`, Section 4 `sec:almost`, Definition 4.9 at lines 543–547 and Lemma 4.11 `Almost Cyclic Base Case Variation` at lines 558–565).
- **Note**: For $n > 1$, Definition 4.9 defines $D'(n) = (w) \oplus L'(n)$ where $w = \lfloor n/2 \rfloor + 2(n \bmod 2)$, and Lemma 4.11 states that $\Gamma(P(D'(n))) = (2, 1, \dots, 1)$. At $n = 3$, $w = \lfloor 3/2 \rfloor + 2 = 3 = n$, so $D'(3) = (3, 2, 1)$ is strictly decreasing and has RSK shape $(1, 1, 1)$ rather than $(2, 1)$.
- **Counterexample (`Papers.arxiv_2301_07216.hookTwoAlmostCyclic_three_counterexample`)**: In $S_3$, $D'(3) = (3, 2, 1)$ is almost cyclic (cycle type $(2, 1)$) but satisfies $\Gamma(P(D'(3))) = (1, 1, 1) \ne (2, 1)$.
- **Formalized statement**: For every $n \ge 2$ with $n \ne 3$, $w < n$ and $\Gamma(P(D'(n))) = (2, 1^{n-2})$ holds (`Papers.arxiv_2301_07216.rskShape_hookTwoAlmostCyclicPerm`; at $n = 2$, $D'(2) = (1, 2)$ has shape $(2)$), while at $n = 3$ the unique non-trivial partition $(2, 1)$ is achieved by the almost cyclic permutation $(2, 1, 3) \in S_3$ (`Papers.arxiv_2301_07216.exists_isAlmostCyclicPerm_rskShape_eq`).

### 3. Degenerate `n = 2` case in the converse classification (Section 5)

- **Source location**: `main.tex` (`arXiv:2301.07216`, Section 5 `sec:converse`, Theorem 5.1 `Converse` at lines 584–587).
- **Note**: Theorem 5.1 states without restriction on $n$ that for even $n$, the only RSK-complete cycle decomposition is $(n)$. At $n = 2$, the only partitions of $2$ are $(2)$ and $(1, 1)$, both of which are excluded as trivial by Definition 2.6; hence every cycle decomposition of $2$—including $(1, 1) \ne (2)$—is vacuously RSK-complete (whereas Section 4, line 431, explicitly restricts to even $n > 2$).
- **Counterexample (`Papers.arxiv_2301_07216.isRSKCompleteCycleType_ones_two`)**: At $n = 2$, the partition $(1, 1)$ satisfies $(1, 1) \ne (2)$ and `IsRSKCompleteCycleType (1, 1)`.
- **Formalized statement**: Restricting even $n$ to $n \ne 2$ yields the exact characterization (`Papers.arxiv_2301_07216.isRSKCompleteCycleType_iff_of_even` and `Papers.arxiv_2301_07216.isRSKCompleteCycleType_iff_of_ne_two`).

## Source & Attribution

- **Title**: *RSK-complete Cycle Decompositions*
- **Author(s)**: Agastya Goel, Simon Rubinstein-Salzedo
- **Copyright**: Copyright © 2023 Agastya Goel, Simon Rubinstein-Salzedo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.07216 (`arXiv:2301.07216v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Under the Robinson--Schensted--Knuth (RSK) correspondence, a permutation $\sigma \in S_n$ maps to a pair of standard Young tableaux $(P(\sigma), Q(\sigma))$ of common partition shape $\Gamma(P(\sigma)) \vdash n$. Excluding the two trivial partitions $(n)$ and $(1^n)$—uniquely realized by the identity permutation and the reverse permutation, respectively—a subset $S \subseteq S_n$ or cycle decomposition $\lambda \vdash n$ is called **RSK-complete** if every remaining partition of $n$ occurs as $\Gamma(P(\sigma))$ for some $\sigma$ in that class.

The formalization proves the main classification theorem of Goel and Rubinstein-Salzedo unconditionally under standard Lean axioms:

- **Cyclic permutations (`(n)`)**: RSK-complete for every $n \in \mathbb{N}$ (`isRSKCompleteCycleType_indiscrete`).
- **Almost cyclic permutations (`(n - 1, 1)`)**: realize every non-trivial partition of $n$ when $n$ is odd (`isRSKCompleteCycleType_twoRow_one_of_odd`), and every non-trivial partition except $(n/2, n/2)$ when $n$ is even (`exists_isAlmostCyclicPerm_rskShape_eq`, `not_exists_rskShape_half_twoRow_of_one_mem_cyclePartition`).
- **Complete characterization of RSK-complete cycle decompositions**: for $n \ne 2$, a cycle decomposition $\lambda \vdash n$ is RSK-complete if and only if $\lambda = (n)$, or $n$ is odd and $\lambda = (n - 1, 1)$ (`isRSKCompleteCycleType_iff_of_ne_two`).

All mathematical statements and proofs in Sections 2–5 of `main.tex` are formalized with three minor boundary hypotheses made explicit and documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

| Source section (`main.tex`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 2 (`sec:prelim`): Young tableaux, Schensted's theorem, RSK-completeness, cycles, paths | `Papers.arxiv_2301_07216.Defs` | `addRowLens`, `addRows`, `shiftSeq`, `rskShape`, `oneLineWord`, `ofOneLineWord`, `exists_sortedLT_sublist_oneLineWord_iff`, `exists_sortedGT_sublist_oneLineWord_iff`, `rskShape_eq_indiscrete_iff`, `rskShape_eq_ones_iff`, `cyclePartition`, `IsRSKCompleteSet`, `IsRSKCompleteCycleType`, `IsCyclicPerm`, `IsAlmostCyclicPerm`, `IsSeqPath`, `IsShiftedPath` |
| Section 2 (`sec:prelim`): Displacement paths $\Delta_{\mathfrak{T}}(x)$, $\Lambda_{\mathfrak{T}}(x)$, $(n, k)$-tail-monotone concatenation | `Papers.arxiv_2301_07216.TailMonotone` | `displacementPath`, `displacedElems`, `displacementPath_rowInsert_le_of_lt`, `IsTailMonotone`, `displacementPath_tailMonotone_le`, `isTailMonotone_counterexample_five`, `length_displacementPath_tailMonotone_succ`, `rowLens_ofPartition_rskShape_tailMonotone` |
| Sections 3–4 (`sec:cyclic`, `sec:almost`): Gap paths $L(n)$, $L'(n)$, and $k$-column splicing $A(\sigma, k)$ | `Papers.arxiv_2301_07216.PathSplice` | `descGapSeq`, `isSeqPath_descGapSeq`, `almostCyclicGapSeq`, `almostCyclicGapSeq_fixed_and_path`, `kAddPerm`, `isShiftedPath_kAddWord`, `isCyclicPerm_kAddPerm`, `isAlmostCyclicPerm_kAddPerm`, `rowLens_ofPartition_rskShape_kAddPerm` |
| Section 3 (`sec:cyclic`): Cyclic base cases $B(m, n)$, $B'(m, n)$, and RSK-completeness of $(n)$ | `Papers.arxiv_2301_07216.Cyclic` | `hookCyclicPerm`, `isCyclicPerm_hookCyclicPerm`, `rskShape_hookCyclicPerm`, `twoColCyclicPerm`, `isCyclicPerm_twoColCyclicPerm`, `rskShape_twoColCyclicPerm`, `kAdd_twoColCyclic_two_five_three`, `exists_isCyclicPerm_rskShape_eq`, `isRSKCompleteCycleType_indiscrete` |
| Section 4 (`sec:almost`): Almost cyclic base cases $D(m, n)$, $D'(n)$, and RSK-completeness of $(n - 1, 1)$ | `Papers.arxiv_2301_07216.AlmostCyclic` | `twoColAlmostCyclicPerm`, `isAlmostCyclicPerm_twoColAlmostCyclicPerm`, `rskShape_twoColAlmostCyclicPerm`, `hookTwoAlmostCyclicPerm`, `hookTwoAlmostCyclic_three_counterexample`, `rskShape_hookTwoAlmostCyclicPerm`, `exists_isAlmostCyclicPerm_rskShape_eq`, `isRSKCompleteCycleType_twoRow_one_of_odd` |
| Section 5 (`sec:converse`) & Remark 4.3: Operation $R(\sigma, f)$, shape $(n - 1, 1)$, fixed-point gap bound, Converse theorem | `Papers.arxiv_2301_07216.Converse` | `removeAndShift`, `oneLineWord_predAbove_succAbove_eq_removeAndShift`, `cyclePartition_eq_hook_of_rskShape_eq_twoRow_one`, `apply_lt_of_apply_eq_self_of_colLen_eq_two`, `rowLen_one_add_fixedCount_le_rowLen_zero`, `not_exists_rskShape_half_twoRow_of_one_mem_cyclePartition`, `isRSKCompleteCycleType_ones_two`, `isRSKCompleteCycleType_iff_of_even`, `isRSKCompleteCycleType_iff_of_odd`, `isRSKCompleteCycleType_iff_of_ne_two` |
| Umbrella re-export | `Papers.arxiv_2301_07216` | Re-exports all six modules above |
