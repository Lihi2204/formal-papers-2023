# Arndt and De Morgan Integer Compositions (`arXiv:2307.12434`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Brian Hopkins and Aram Tangboonduangjit, *Arndt and De Morgan Integer Compositions* (`arXiv:2307.12434`, `main.tex`).

All statements of Theorems 2.1, 3.1, 3.4, 4.2, 4.4, 4.5, Propositions 3.3 and 3.5, and Corollary 4.6 hold as claimed (with the standard composition-sum domain restrictions `n ≥ 1`, `n ≥ 4`, `n ≥ 5`, `n ≥ 3` matching the initial values) and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Below are three minor source discrepancies encountered in proof prose and an example table during formalization.

---

### 1. Proof of Theorem 3.4 (`main.tex:339-343`): Terminal run-of-ones convention in the inverse of $V$

* **Source claim**: The proof of Theorem 3.4 states that for the inverse of $V$, a composition is partitioned into runs `(1^j, ℓ)` with `j ≥ 0` and `ℓ ≥ 2` where "a terminal `1^j` is treated as `(1^{j-1}, 1)`" (the same convention used for $U$ in Theorem 3.1, `main.tex:236`), followed by applying the three-case formula
  $$(1^j, \ell) \mapsto \begin{cases} (j+m, m) & \text{if } \ell = 2m, \\ (k+1, k+2m-2) & \text{if } j = 2k \text{ and } \ell = 2m-1, \\ (k, k+2m-2) & \text{if } j = 2k-1 \text{ and } \ell = 2m-1. \end{cases}$$
* **Counterexample**: Under `oneRunsU`, the terminal run `[1, 1]` of `n = 2` becomes `(1, 1)` (`j = 1, ℓ = 1`, so `k = 1, m = 1`), which the third branch maps to `(1, 1)` (`[1, 1]`) rather than `(2, 0)` (`[2]`), even though `V([2]) = [1, 1]` and `V([1, 1]) = [2]`. Moreover, `[2]` decomposes as `(0, 2)` and also maps to `(1, 1)` (`[1, 1]`), so this literal candidate fails both to invert `permV` and to be injective (`PermutationV.lean`, `exists_counterexample_permV_literal_paper_inv`).
* **Formalization**: Encode any terminal run `1^j` as `(1^j, 0)` (`oneRunsV` in `RunDecomp.lean`). Then `ℓ = 0 = 2 · 0` selects the first branch `(j + m, m) = (j, 0)`, which unpads to `[j]` and recovers the exact two-sided inverse `permV` (`PermutationV.lean`).

---

### 2. Table 8 (, `main.tex:392-407`): Incorrect entries for $C^V(6)$ and $C^V(8)$

* **Source claim**: Table 8 (`main.tex:392-407`) is captioned "The correspondence between two copies of $C^V(6)$ and $C^V(8)$ from Proposition 3.5" (`2 C^V(6) ↦ C^V(8)`) and lists four entries in $C^V(6)$ (`15`, `1311`, `1^3 3`, `1^6`) mapping to eight entries in $C^V(8)$ (`17`, `1313`, `1^3 5`, `1^5 3`, `1511`, `131^4`, `1^3 311`, `1^8`).
* **Note**: By Proposition 3.5 (`main.tex:351, 379-386`) and Table 7 (, `main.tex:367, 369`), $C^V(6) = \{15\}$ has cardinality `1`, $C^V(4) = \{13\}$ has cardinality `1`, and $C^V(8) = \{17, 1313\}$ has cardinality `2`. Proposition 3.5's bijection is $C^V(8) \cong C^V(6) \cup C^V(4)$, not $C^V(8) \cong 2 C^V(6)$. Furthermore, the three additional entries `1311`, `1^3 3`, and `1^6` listed for $C^V(6)$ violate the even-indexed part condition $c_{2i} \ge 3$ and are not fixed by $V$ (`FixedPointsV.lean`, `vFixedFinset_six_and_eight_discrepancy`).
* **Formalization**: Table 7 and Proposition 3.5 already contain the true fixed-point sets and bijection $C^V(2j) \cong C^V(2j - 2) \cup C^V(2j - 4)$ (`vFixedEvenStepEquiv` in `FixedPointsV.lean`), under which `15 ∈ C^V(6)` gives `17 ∈ C^V(8)` and `13 ∈ C^V(4)` gives `1313 ∈ C^V(8)`.

---

### 3. Proof of Corollary 4.6 (`main.tex:569`): Swapped parameter indices in proof prose

* **Source claim**: In the proof of Corollary 4.6 (`main.tex:569`), the prose writes: "Theorems \ref{oddsmalleven} and \ref{evensmallodd} connect $c_\text{odd}^{2k}(n)$ and $c_\text{even}^{2k+1}(n)$ to $a(n, -2k - 1)$ and $a(n, -2k)$, respectively."
* **Counterexample**: At `n = 4, k = 1`, we have $c_{\mathrm{odd}}^2(4) = 7 \ne 8 = a(4, -3)$ and $c_{\mathrm{even}}^3(4) = 8 \ne 7 = a(4, -2)$ (`ParityCompositions.lean`, `erratum_cor_4_6_swapped_pairing`).
* **Formalization**: Theorem 4.4 pairs $c_{\mathrm{odd}}^{2k}(n) = a(n, -2k)$ (`genArndtCount_neg_two_mul`) and Theorem 4.5 pairs $c_{\mathrm{even}}^{2k+1}(n) = a(n, -2k - 1)$ (`genArndtCount_neg_two_mul_sub_one`). With that pairing (which matches the displayed recurrence formulas in Corollary 4.6, `main.tex:563-564`), both recurrences follow directly from Theorem 4.2 (`parityBoundedCount_rec_of_pos`, `oddBoundedEvenCount_rec`, `evenBoundedOddCount_rec`, valid for `3 ≤ n`).

## Source & Attribution

- **Title**: *Arndt and De Morgan Integer Compositions*
- **Author(s)**: Brian Hopkins, Aram Tangboonduangjit
- **Copyright**: Copyright © 2023 Brian Hopkins, Aram Tangboonduangjit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.12434 (`arXiv:2307.12434v1`); DOI: https://doi.org/10.5281/zenodo.20597443; Integers 26 (2026) A64
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

Lean 4 formalization of Brian Hopkins and Aram Tangboonduangjit, *Arndt and De Morgan Integer Compositions* (`arXiv:2307.12434`, `main.tex`). All declarations live inside `namespace Papers.arxiv_2307_12434`, build directly on Mathlib's canonical `Composition n` (`Mathlib.Combinatorics.Enumerative.Composition`) and `Nat.fib` (`Mathlib.Data.Nat.Fib.Basic`), and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Conventions & Normalization

* **Compositions of `0`**: In Mathlib, `Composition 0` contains the unique empty composition `Composition.ones 0` (`blocks = []`), whereas Section 1 of the paper defines compositions for positive integers `n ≥ 1`. Accordingly:
  * Theorems indexed by `n : ℕ` that match Fibonacci/Padovan counts or pairwise-difference maxima state explicit positivity hypotheses (`1 ≤ n`, `4 ≤ n`, `5 ≤ n`, `3 ≤ n`).
  * Integer-indexed counts (`genArndtCount`, `oddBoundedEvenCount`, `evenBoundedOddCount`) return `1` at `n = 0` (the single empty composition, which is required for the Theorem 4.2 and Corollary 4.6 recurrences to hold down to `n = 3`) and `0` for `n < 0`.
* **Parity-bounded classes**: `oddBoundedEvenFinset n j` / `oddBoundedEvenCount n j` encode $C_{\mathrm{odd}}^{2j}(n)$ / $c_{\mathrm{odd}}^{2j}(n)$, and `evenBoundedOddFinset n j` / `evenBoundedOddCount n j` encode $C_{\mathrm{even}}^{2j+1}(n)$ / $c_{\mathrm{even}}^{2j+1}(n)$.
* **Indexing**: Lean's `List` indexing is 0-based, so `c.blocks[2 * i]` and `c.blocks[2 * i + 1]` correspond to the paper's 1-based $c_{2i-1}$ and $c_{2i}$.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2307_12434`](Papers/arxiv_2307_12434/) | Root export barrel importing all submodules |
| [`Defs`](Papers/arxiv_2307_12434/Defs.lean) | Even-padded pairs, $A(n)$, $C_{\mathrm{odd}}(n)$, $h(c)$ (Def. 3.2), $A(n, k)$ (Def. 4.1), $C_{\mathrm{odd}}^{2k}(n)$ and $C_{\mathrm{even}}^{2k+1}(n)$ (Def. 4.3) |
| [`RunDecomp`](Papers/arxiv_2307_12434/RunDecomp.lean) | `expandRun`, `expandRuns`, $U$-run decomposition `oneRunsU`, and $V$-run decomposition `oneRunsV` |
| [`ArndtDeMorgan`](Papers/arxiv_2307_12434/ArndtDeMorgan.lean) | De Morgan's 1846 step bijection (`oddPartsStepEquiv`, `card_oddPartsFinset`), Theorem 2.1 (`arndtEquivOddParts`), Arndt's observation (`card_arndtFinset`), Fig. 1 & Table 1 checks |
| [`PermutationU`](Papers/arxiv_2307_12434/PermutationU.lean) | Permutation $U$ (Theorem 3.1, `permU`), $h$-statistic / parity characterizations, and Table 3 checks |
| [`FixedPointsU`](Papers/arxiv_2307_12434/FixedPointsU.lean) | $U$-fixed points $C^U(n)$ (Proposition 3.3, `permU_eq_self_iff`, `uFixedEquiv`, `card_uFixedFinset_rec`) and Table 4 checks |
| [`PermutationV`](Papers/arxiv_2307_12434/PermutationV.lean) | Permutation $V$ (Theorem 3.4, `permV`), $h$-statistic / parity characterizations, Table 6 checks, and Note 1 witness |
| [`FixedPointsV`](Papers/arxiv_2307_12434/FixedPointsV.lean) | $V$-fixed points $C^V(n)$ (Proposition 3.5, `permV_eq_self_iff`, `vFixedOddEquivEven`, `vFixedEvenStepEquiv`, duplicated Fibonacci formulas), Table 7 checks, and Table 8 witness (Note 2) |
| [`GenArndtRecurrence`](Papers/arxiv_2307_12434/GenArndtRecurrence.lean) | Generalized Arndt bijections and piecewise recurrence `genArndtCount_rec` (Theorem 4.2, both $k \le 0$ and $k \ge 0$), Tables 9–11 checks |
| [`ParityCompositions`](Papers/arxiv_2307_12434/ParityCompositions.lean) | Theorem 4.4 (`genArndtEquivOddBoundedEven`), Theorem 4.5 (`genArndtEquivEvenBoundedOdd`), Corollary 4.6 (`oddBoundedEvenCount_rec`, `evenBoundedOddCount_rec`, `parityBoundedCount_rec_of_pos`), `n = 5` checks, and Note 3 witness |

## Paper-to-Lean Correspondence

* **Definition 1.1 (`main.tex:64-66`)**: `IsArndt`, `arndtFinset`.
* **Arndt's observation (`main.tex:68, 191`) & Table 1 (`main.tex:70-84`)**: `card_arndtFinset`, `card_arndtFinset_seven`.
* **Definition 1.2 (`main.tex:88-90`) & De Morgan (1846, `main.tex:92-96`)**: `HasOddParts`, `oddPartsFinset`, `oddPartsStepEquiv`, `card_oddPartsFinset`.
* **Theorem 2.1 (, `main.tex:104-170`) & Figure 1 (, `main.tex:111-165`)**: `arndtEquivOddParts`, `card_arndtFinset_eq_card_oddPartsFinset`, `exists_arndt_fig1`, `blocks_arndtEquivOddParts_fig1`, `blocks_arndtEquivOddParts_symm_fig1`.
* **Theorem 3.1 (, `main.tex:203-241`) & Table 3 (`main.tex:211-227`)**: `permUPair`, `permURunInv`, `permU`, `blocks_permU_five_23`, `blocks_permU_five_131`, `blocks_permU_five_14`.
* **Definition 3.2 (, `main.tex:245-251`)**: `maxPairwiseDiff`, `hasOddParts_permU_of_maxPairwiseDiff_lt_zero`, `hasOddOrBoundedEvenParts_permU_of_maxPairwiseDiff_eq`, `two_mul_mem_blocks_permU_of_maxPairwiseDiff_eq`.
* **Proposition 3.3 (, `main.tex:255-291`) & Table 4 (`main.tex:262-279`)**: `IsUFixedShape`, `uFixedFinset`, `permU_eq_self_iff`, `uFixedEquiv`, `blocks_uFixedEquiv_symm_inr`, `card_uFixedFinset_rec`, `card_uFixedFinset_{one,two,three,ten}`.
* **Theorem 3.4 (, `main.tex:311-346`) & Table 6 (`main.tex:319-336`)**: `permVPair`, `permVRunInv`, `permV`, `hasEvenOrBoundedOddParts_permV_iff`, `hasEvenOrBoundedOddParts_permV_of_maxPairwiseDiff_eq`, `two_mul_add_one_mem_blocks_permV_of_maxPairwiseDiff_eq`, `permV_table6_checks`, `exists_counterexample_permV_literal_paper_inv`.
* **Proposition 3.5 (, `main.tex:350-388`), Table 7 (`main.tex:357-374`), & Table 8 (`main.tex:392-407`)**: `IsVFixedShape`, `vFixedFinset`, `permV_eq_self_iff`, `vFixedOddEquivEven`, `vFixedEvenStepEquiv`, `card_vFixedFinset_rec`, `card_vFixedFinset_two_mul`, `card_vFixedFinset_two_mul_add_one`, `card_vFixedFinset_ten`, `vFixedFinset_six_and_eight_discrepancy`.
* **Definition 4.1 (, `main.tex:413-415`) & Table 9 (`main.tex:419-433`)**: `IsGenArndt`, `genArndtFinset`, `genArndtOddFinset`, `genArndtEvenFinset`, `genArndtCount`, `genArndtCount_four_neg_one`, `genArndtCount_five_neg_two`, `genArndtCount_six_one`.
* **Theorem 4.2 (, `main.tex:438-503`) & Tables 10–11 (`main.tex:463-526`)**: `genArndtOddEquiv`, `card_genArndtOddFinset`, `genArndtEvenSumEquiv`, `genArndtEvenEquivDouble`, `card_genArndtEvenFinset_of_neg`, `card_genArndtEvenFinset_of_nonneg`, `genArndtCount_rec`, `genArndtOddEquiv_example_{411,312}`, `genArndtEvenSumEquiv_example_{51,3111,21}`.
* **Definition 4.3 (`main.tex:530-534`)**: `HasOddOrBoundedEvenParts`, `oddBoundedEvenFinset`, `oddBoundedEvenCount`, `oddBoundedEvenFinset_eq_univ_of_le`, `HasEvenOrBoundedOddParts`, `evenBoundedOddFinset`, `evenBoundedOddCount`, `evenBoundedOddFinset_eq_univ_of_le`.
* **Theorem 4.4 (, `main.tex:536-546`)**: `genArndtEquivOddBoundedEven`, `card_genArndtFinset_neg_two_mul`, `genArndtCount_neg_two_mul`, `genArndtCount_of_neg_even`.
* **Theorem 4.5 (, `main.tex:548-556`)**: `genArndtEquivEvenBoundedOdd`, `card_genArndtFinset_neg_two_mul_sub_one`, `genArndtCount_neg_two_mul_sub_one`, `genArndtCount_of_neg_odd`.
* **Corollary 4.6 (`main.tex:560-570`) & `n = 5` checks (`main.tex:546, 556`)**: `oddBoundedEvenCount_rec`, `evenBoundedOddCount_rec`, `parityBoundedCount_rec_of_pos`, `oddBoundedEvenCount_rec_false_at_zero_and_two`, `erratum_cor_4_6_swapped_pairing`, `parityBoundedCount_five_checks`.
