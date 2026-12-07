# An Algorithm for the Constrained Longest Common Subsequence and Substring Problem (`arXiv:2308.01322v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Algorithm for the Constrained Longest Common Subsequence and Substring Problem*
- **Author(s)**: Rao Li, Jyotishmoy Deka, Kaushik Deka, Dorothy Li
- **Copyright**: Copyright © 2023 Rao Li, Jyotishmoy Deka, Kaushik Deka, Dorothy Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.01322v1 (`arXiv:2308.01322v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, dynamic-programming recursions, algorithm
correctness results, and `O((m + 1)(n + 1)(r + 1))` / `O(m n r)` time and space complexity
bounds from Rao Li, Jyotishmoy Deka, Kaushik Deka, and Dorothy Li, *An Algorithm for the Constrained
Longest Common Subsequence and Substring Problem* (`arXiv:2308.01322v1`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given strings $X = x_1 \dots x_m$, $Y = y_1 \dots y_n$, and a constraint string
$P = p_1 \dots p_r$ over an arbitrary alphabet $\Sigma$ (`α : Type u`), the Constrained Longest
Common Subsequence and Substring (CLCSSeqSStr) problem asks for a longest string $Z$ that is a
subsequence of $X$ (`List.Sublist`), a substring of $Y$ (`List.IsInfix`), and has $P$ as a
subsequence. During formalization we identified and resolved two statement discrepancies in the
source preprint (Claim 2 Case 5 and the Section 3 `i < r` or `j < r` boundary remark); both are
documented below with compiling counterexamples and sharp repairs.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2308_01322.Defs` | Problem definitions (`IsCommonSubseqSubstr`, `IsOptimalCLCSSeqSStr`, `IsSuffixCandidate`, `IsOptimalSuffix`), semantic optimal lengths (`optSuffixLen`, `optCLCSSeqSStrLen` in `WithBot ℕ`), uniqueness of `Z[i, j, k]`, and list prefix/suffix/subsequence lemmas. |
| `Papers.arxiv_2308_01322.Recursions` | Section 2 Claim 1, Claim 2 Cases 1–4, Claim 3 Cases [1]–[4], counterexamples and sharp repairs for Claim 2 Case 5 and Section 3's `i < r ∨ j < r` remark, and all Section 3 boundary and `k = 0` (LCSSeqSStr) recurrences. |
| `Papers.arxiv_2308_01322.Algorithm` | Repaired 3D DP recurrence (`dpCell`), finite-sentinel integer DP (`dpCellInt`, `C > max(|X|, |Y|)`), failure counterexamples for the unrepaired transitions, bottom-up 3D `Array` DP (`buildDPTableTimeM`) instrumented with `Cslib.Algorithms.Lean.TimeM`, full solver `clcsSeqSStr`, the paper's `maxLength`/`lastIndexOnY` loop `clcsSeqSStrLoop`, exact time/space bounds, and non-degenerate witnesses. |
| `Papers.arxiv_2308_01322` | Public umbrella exporting `Defs`, `Recursions`, and `Algorithm`. |

## Formalized Results

All declarations live in `namespace Papers.arxiv_2308_01322`.

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| CLCSSeqSStr problem (`main.tex:42-44, 84-86`) | `IsCommonSubseqSubstr`, `IsOptimalCLCSSeqSStr`, `optCLCSSeqSStrLen` | Faithful |
| `Z[i, j, k]` conditions (1)–(4) (`main.tex:102-106`) | `IsSuffixCandidate`, `IsOptimalSuffix`, `optSuffixLen`, `isOptimalSuffix_unique` | Faithful |
| Claim 1 (`main.tex:108-117`) | `claim1`, `claim1_witness`, `optCLCSSeqSStrLen_take_eq_sup_pos`, `optCLCSSeqSStrLen_take_eq_sup` | Faithful |
| Claim 2, Cases 1–4 (`main.tex:119-128, 136-187`) | `claim2_case_partition`, `claim2_case1`, `claim2_case2`, `claim2_ne` | Faithful / Generalizes Cases 3–4 |
| Claim 2, Case 5 (`main.tex:130, 189-191`) | `claim2_case5_counterexample`, `not_claim2_case5_impossible`, `claim2_ne`, `claim2_repaired` | Repaired (see Formalization Notes) |
| Claim 3, [1]–[4] (`main.tex:198-234`) | `claim3_case1`, `claim3_case2`, `claim3_ne` | Faithful / Generalizes [3]–[4] + Case 5 |
| Section 3 boundary conditions (`main.tex:243-260`) | `optSuffixLen_zero_left_zero`, `optSuffixLen_zero_right_zero`, `optSuffixLen_zero_left_pos`, `optSuffixLen_zero_right_pos`, `section3_lt_r_counterexample`, `optSuffixLen_eq_bot_of_lt_k` | Repaired `i < r ∨ j < r` to `i < k ∨ j < k` |
| Section 3 `k = 0` LCSSeqSStr recurrence (`main.tex:251-253`) | `optSuffixLen_k_zero_eq`, `optSuffixLen_k_zero_ne` | Proved unconditionally |
| Section 3 finite sentinel `-∞ = -C` (`main.tex:243-244`) | `dpCellInt`, `dpCellInt_eq_of_optSuffixLen_coe`, `dpCellInt_neg_of_optSuffixLen_bot` | Faithful |
| Section 3 3D DP table & solver (`main.tex:240-282`) | `dpCell`, `dpCell_eq_optSuffixLen`, `buildDPTableTimeM`, `buildDPTable_getElem`, `clcsSeqSStr_isSome_iff`, `clcsSeqSStr_spec`, `clcsSeqSStrLoop_spec`, `unrepairedDP_fails_counterexample`, `unrepairedDP_infeasible_counterexample`, `unrepairedLtRDP_fails_counterexample` | Repaired & verified |
| Section 3 time & space complexity (`main.tex:282`) | `buildDPTableTimeM_time`, `clcsSeqSStrTimeM_time`, `clcsSeqSStrTimeM_time_le`, `clcsSeqSStrTimeM_time_le_mnr`, `clcsSeqSStrTimeM_time_bigO`, `tableCellCount_buildDPTable`, `tableCellCount_buildDPTable_le_mnr` | Faithful |
| Non-degenerate intended-domain witnesses | `witness_feasible_nontrivial`, `witness_infeasible_nontrivial`, `witness_empty_constraint` | Verified |

## Formalization Notes

1. **Claim 2, Case 5 (`main.tex:130, 189-191`) and Section 3 DP transitions (`main.tex:264-273`):**
   In `arXiv:2308.01322v1`, Claim 2 Case 5 (`x_i ≠ y_j`, `x_i = p_k`, `y_j ≠ p_k`) asserts that
   this case cannot occur when `Z[i, j, k]` exists, reasoning that because `z_a = y_j ≠ x_i = p_k`,
   the character `p_k` cannot appear in `z_1 ... z_a`. However, the letter equal to `p_k` may occur
   at an earlier position in `X_i` (before index `i`). The theorem `claim2_case5_counterexample`
   (and `not_claim2_case5_impossible`) witnesses this on `X = [0, 1, 0]`, `Y = [0, 1]`, `P = [0]`
   at `(i, j, k) = (3, 2, 1)`, where `x_3 = 0 ≠ 1 = y_2`, `x_3 = 0 = p_1`, `y_2 = 1 ≠ 0 = p_1`,
   and `Z = [0, 1]` is an optimal suffix of length `2`.

   Because Section 3 (`main.tex:191, 264-273`) omits Case 5 from the DP table rules, leaving Case 5
   cells at either `-∞` (`⊥`) or `0` causes the algorithm to compute an incorrect optimum on
   `X = [0, 1, 0, 2]`, `Y = [0, 1, 2]`, `P = [0]` (returning length `2` instead of `3`, proved in
   `unrepairedDP_fails_counterexample`) and to miss the unique solution `[0, 1, 2]` altogether on
   `X = [0, 1, 0, 2]`, `Y = [0, 1, 2]`, `P = [0, 2]` (`unrepairedDP_infeasible_counterexample`).

   **Sharp repair:** Whenever `x_i ≠ y_j`, regardless of `p_k`, `z_a = y_j ≠ x_i` implies that
   `Z[i, j, k]` cannot use `x_i` and hence satisfies the exact same recurrence
   `|Z[i, j, k]| = |Z[i - 1, j, k]|` as Cases 3 and 4 (`claim2_ne`, `claim3_ne`,
   `claim2_repaired`). Including this transition makes the 3D DP algorithm
   completely sound and optimal (`dpCell_eq_optSuffixLen`, `clcsSeqSStr_spec`,
   `clcsSeqSStrLoop_spec`) without changing the `O((m + 1)(n + 1)(r + 1))` time or space
   complexity.

2. **Section 3 boundary condition `i < r` or `j < r` (`main.tex:243`):**
   Line 243 of `arXiv:2308.01322v1` states that *"If either `i < r` or `j < r`, there is not a string
   which is a subsequence of `X_i`, a suffix of `Y_j`, and has `P_k` as a subsequence."* Since the
   constraint prefix at cell `(i, j, k)` is `P_k` of length `k` rather than `P` of length `r`, this
   statement does not hold for `k < r`: `section3_lt_r_counterexample` exhibits `X = Y = P = [0, 1]`
   (`r = 2`) at `(i, j, k) = (1, 1, 1)` where `i < r` and `j < r` yet `Z = [0]` is optimal, and
   `unrepairedLtRDP_fails_counterexample` shows that forcing `M[i][j][k] = -∞` whenever
   `i < r ∨ j < r` yields `⊥` on `X = Y = P = [0, 1]`.

   **Sharp repair:** The sharp infeasibility condition is `i < k ∨ j < k`
   (`optSuffixLen_eq_bot_of_lt_k`), which follows automatically from the `i = 0` and `j = 0`
   boundary initializations (`main.tex:256, 259`).

3. **Empty-suffix convention (`main.tex:100, 247-248`) and complexity notation (`main.tex:282`):**
   Line 100 lists the `l` nonempty suffixes of a string of length `l`, whereas lines 247–248
   include the empty string of length `0` when `k = 0`. Using standard `List.IsSuffix` includes `[]`
   uniformly and agrees identically with nonempty suffixes whenever `1 ≤ k ≤ |P|`
   (`IsSuffixCandidate.ne_nil_of_pos`). For complexity (`main.tex:282`), `O((m + 1)(n + 1)(r + 1))`
   holds unconditionally for all `m, n, r ≥ 0` (`clcsSeqSStrTimeM_time_le`,
   `clcsSeqSStrTimeM_time_bigO`), and simplifies to `O(m n r)` when `m, n, r ≥ 1`
   (`clcsSeqSStrTimeM_time_le_mnr`, `tableCellCount_buildDPTable_le_mnr`).
