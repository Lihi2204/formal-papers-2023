# Large Convex Sets in Difference Sets (`arXiv:2309.07527`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

> **Krishnendu Bhowmick, Ben Lund, and Oliver Roche-Newton**,
> *Large convex sets in difference sets*,
> *Mathematika* (2024), DOI: `10.1112/mtk.12263`, [`arXiv:2309.07527`](https://arxiv.org/abs/2309.07527).

Staged source: `main.tex` (arXiv version number is not recorded in
the staged `NOTICE` file; all line citations refer to this staged `main.tex`).

## Formalization Notes

All source citations below refer to the staged compiled LaTeX file
`main.tex` (the staged `NOTICE` file identifies `arXiv:2309.07527`
without recording a version suffix).

### 1. Implicit Positivity Convention in the Block-Counting Inequality and Theorem 1.3

- **Source locations**:
  - Section 1, lines 231–240 (`A -_M A` and `CM(A)` defined for matchings `M ⊂ A × A`)
  - Section 1, Theorem 1.3 (lines 250–252)
  - Section 3, the block-counting inequality `|S| ≤ |K(S)| + 1` (line 812) and the concluding step
    of the proof of Theorem 1.3 (lines 864–868)

- **Note**:
  In Section 3 (lines 584–605), the proof of Theorem 1.3 constructs the convex set
  `A = {a_1 < ⋯ < a_n}` with
  $$a_j = \sum_{r=0}^{j-1} (j - r)(2n)^{n - r}$$
  and partitions only the *positive* differences `a_{j+k} - a_j` (`1 ≤ k ≤ n - 1`, `1 ≤ j ≤ n - k`)
  into the blocks `D_k`, defining the indexing set `K(S) = {k ∈ ℕ : |S ∩ D_k| ≥ 1}` (line 699).
  While all four intermediate claims (Claims 3.1, 3.2, 3.3, and 3.4) hold unconditionally for any
  convex `S ⊆ A - A` (or `S = A -_M A`), the bound `|S| ≤ |K(S)| + 1` (Section 3, line 812) and
  the conclusion `|M| ≪ √n` for `A` in Theorem 1.3 omit the negative differences `a_i - a_j`
  (`i < j`).

  Specifically, for this radix construction `A = Papers.arxiv_2309_07527.radixConvexSet n`, the
  first differences `d_j = a_{j+1} - a_j` (`1 ≤ j ≤ n - 1`) are strictly increasing with *strictly
  decreasing* second differences `d_{j+1} - d_j = (2n)^{n - j - 1}`. Negating them reverses the
  ordering so that `-d_{n-1} < -d_{n-2} < ⋯ < -d_1` has strictly *increasing* consecutive
  differences:
  1. For every `n ≥ 3`, the set `S = -D_1 = {-d_j : 1 ≤ j ≤ n - 1} ⊆ A - A` is additively convex
     with `|S| = n - 1`, whereas every element of `S` is negative and every block `D_k` consists of
     positive reals, so `K(S) = ∅` and `|S| = n - 1 > 1 = |K(S)| + 1`, violating
     `|S| ≤ |K(S)| + 1`.
  2. For every `n ∈ ℕ`, the adjacent reversed-pair matching
     $$M = \{(a_{2r+1}, a_{2r+2}) : 0 \le r < \lfloor n / 2 \rfloor\} \subset A \times A$$
     has pairwise disjoint pairs, cardinality `|M| = ⌊n / 2⌋`, and convex restricted difference set
     `A -_M A = {-d_{2r+1} : 0 ≤ r < ⌊n / 2⌋}`, showing that the construction `A` does not satisfy
     `|M| ≪ √n` unless pairs are oriented to produce positive differences (`a > b`).

- **Compiled Lean counterexamples** (`Papers/arxiv_2309_07527/MatchingUpperBound.lean`):
  - `Papers.arxiv_2309_07527.radixConvex_sbound_counterexample`: for every `n ≥ 3`, exhibits
    `S = (radixConvexDiffBlock n 1).image (- ·) ⊆ radixConvexSet n - radixConvexSet n` with
    `S.IsAddConvex`, `#S = n - 1`, `#(radixConvexIndexSet n S) = 0`, and
    `¬ (#S ≤ #(radixConvexIndexSet n S) + 1)`.
  - `Papers.arxiv_2309_07527.radixConvex_signed_matching_counterexample`: for every `n : ℕ`, exhibits
    a matching `M` with `IsPairMatching (radixConvexSet n) M`, `#M = n / 2`, and
    `(matchingDiff M).IsAddConvex`.
  - `Papers.arxiv_2309_07527.not_radixConvex_signed_matching_sqrt_bound`: deduces that no constant
    `C > 0` satisfies `#M ≤ C * √n` over all signed convex-difference matchings `M` on
    `radixConvexSet n`.

- **Amended statements formalized** (`Papers/arxiv_2309_07527/MatchingUpperBound.lean`):
  - `Papers.arxiv_2309_07527.radixConvex_card_pos_le_indexSet_add_one`: for every convex
    `S ⊆ radixConvexSet n - radixConvexSet n`, the positive part satisfies
    `#{x ∈ S | 0 < x} ≤ #(radixConvexIndexSet n S) + 1`.
  - `Papers.arxiv_2309_07527.radixConvex_card_filter_pos_le_of_isPairMatching`: for any signed
    matching `M` on `radixConvexSet n` with convex `matchingDiff M`, the positively oriented
    submatching has size at most `5 * √n`.
  - `Papers.arxiv_2309_07527.exists_addConvex_posPairMatching_card_le_sqrt` and
    `Papers.arxiv_2309_07527.exists_addConvex_maxPosMatchingConvexCard_le_sqrt`: for
    positive-difference matchings (`IsPosPairMatching`, where `p.2 < p.1` for all `p ∈ M` — the
    same positive-difference convention used in Theorem 1.2's matching construction), there exists
    `C > 0` (explicitly `C = 5`) such that for every `n : ℕ`, `A = radixConvexSet n` is convex of
    size `n` and every positive-difference matching `M` on `A` with convex `A -_M A` satisfies
    `#M ≤ C * √n`.

### 2. Minor Typographical Notes in Proofs (Resolved Directly in Formalization)

The following minor typos in intermediate proof lines do not affect any theorem statement and are
resolved directly in the Lean proofs:

- `main.tex`, line 396 (Eq. (4), defining `d_{max}^{(k)}`): writes `d_{max}^{(k)} = d_{0.99n}^{(k+1)}`
  instead of `d_{0.99n}^{(k)}`; the expanded right-hand side on the same line is correctly
  `d_{0.99n}^{(k)}`.
- `main.tex`, line 545 (proof of Theorem 1.2): writes `(a_{k+1}, a_{k+2}), (a_k, a_{k+4}), ...` and
  line 546 writes `(a_{k+1-i}, a_{k+1+i(i+1)/2})` while defining `e_i = a_{k+1+i(i+1)/2} - a_{k+1-i}`
  (line 552) with the coordinates reversed; the first entry on line 545 (`a_{k+1}`) also has an
  off-by-one shift relative to line 546 (`a_{k+1-1} = a_k`). Formalizing with pairs
  `(a_{k+1+i(i+1)/2}, a_{k+1-i})` aligns `p.1 - p.2 = e_i > 0` and lowers the explicit threshold
  from `n ≥ 36` to `n ≥ 28` (`Papers.arxiv_2309_07527.exists_posPairMatching_addConvex_of_ge_28`).
- `main.tex`, line 568 (proof of Theorem 1.2): writes `d_{k + i(i+1)/2 + 2}` instead of
  `d_{k + i(i-1)/2 + 2}` inside the expansion of `e_i - e_{i-1}`; the pairing identity on lines
  572–573 uses the correct range.
- `main.tex`, line 826 (proof of Claim 3.4): writes `e_3 = d_{j_4}^{(k+3t)} - d_{j_2}^{(k+2t)}`
  instead of `d_{j_3}^{(k+2t)}`.

## Source & Attribution

- **Title**: *Large Convex sets in Difference sets*
- **Author(s)**: Krishnendu Bhowmick, Ben Lund, Oliver Roche-Newton
- **Copyright**: Copyright © 2023 Krishnendu Bhowmick, Ben Lund, Oliver Roche-Newton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.07527 (`arXiv:2309.07527v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and no additional axioms.

Every formalizable theorem, lemma, claim, and remark from the compiled LaTeX source is formalized.
As documented in `## Formalization Notes`, the radix construction in Section 3 yields all four
structural claims unconditionally, while the block-counting inequality `|S| ≤ |K(S)| + 1` (Section 3,
line 812) and Theorem 1.3 require restricting to positive-difference matchings (`a > b` for each
`(a, b) ∈ M`); under unrestricted signed pairs the same construction admits convex matching
difference sets of size `⌊n / 2⌋`. Both the repaired positive-difference theorems and compiling Lean
counterexamples to the unsigned statements are included in `MatchingUpperBound.lean`.

## Module Structure

| Module | Paper Section | Key Declarations (`namespace Papers.arxiv_2309_07527`) |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2309_07527/Basic.lean) | Sections 1, 2, 3 | `maxAddConvexCard`, `IsAddConvex.card_le_maxAddConvexCard_sub` (Eq. (1)), `maxAddConvexCard_sq_sub_le`, `IsPairMatching`, `IsPosPairMatching`, `matchingDiff`, `matchingSum`, `maxMatchingConvexCard`, `maxPosMatchingConvexCard`, `IsWeaklyAddConvex`, `HasFourConsecAP`, `IsWeaklyAddConvex.card_le_two_mul_sqrt_add_two`, `IsAddConvex.glue_ruzsaZhelezov` (Lemma 2.1) |
| [`LargeConvexDifference.lean`](Papers/arxiv_2309_07527/LargeConvexDifference.lean) | Section 2 | `cubicConvexElem`, `cubicConvexSet`, `cubicConvexDiff`, `cubicConvexDiffBlock`, `cubicConvex_exists_overlap_bracket` (Claim 2.2), `cubicConvex_card_exclusive_ge` (Claim 2.3), `exists_addConvex_sub_large_addConvex` (Theorem 1.1), `exists_addConvex_maxAddConvexCard_sub_ge` |
| [`MatchingLowerAndSums.lean`](Papers/arxiv_2309_07527/MatchingLowerAndSums.lean) | Sections 3, 4 | `IsAddConvex.exists_posPairMatching_addConvex_of_triangular`, `exists_posPairMatching_addConvex_of_ge_28`, `exists_pairMatching_addConvex_sqrt` (Theorem 1.2), `sqrt_le_maxPosMatchingConvexCard_of_ge_28`, `sqrt_le_maxMatchingConvexCard_of_ge_28`, `exists_pairMatching_addConvex_sum` (Theorem 4.1) |
| [`MatchingUpperBound.lean`](Papers/arxiv_2309_07527/MatchingUpperBound.lean) | Section 3 | `radixConvexElem`, `radixConvexSet`, `radixConvexDiff`, `radixConvexDiffBlock`, `radixConvexIndexSet`, `radixConvex_at_most_one_multiblock` (Claim 3.1), `radixConvex_isWeaklyAddConvex_indexSet` (Claim 3.2), `radixConvex_card_inter_block_le_two` (Claim 3.3), `radixConvex_not_hasFourConsecAP_indexSet` (Claim 3.4), `radixConvex_card_pos_le_indexSet_add_one` (repaired `|S| ≤ |K(S)| + 1`), `exists_addConvex_posPairMatching_card_le_sqrt` (repaired Theorem 1.3), `radixConvex_sbound_counterexample`, `radixConvex_signed_matching_counterexample`, `not_radixConvex_signed_matching_sqrt_bound` |

## Dependencies

This formalization builds on `Mathlib` and the reusable additive-convexity module
`PaperLib.Combinatorics.Additive.ConvexFinset` (`Finset.IsAddConvex`, affine invariance, block
gluing `Finset.IsAddConvex.union_of_lt_gaps`, and `Finset.geomTwoFinset`).

## Building

```bash
lake build
```
