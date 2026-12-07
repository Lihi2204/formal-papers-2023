# The Girth, Odd Girth, Distance Function, and Diameter of Generalized Johnson Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of John S. Caughman, Ari J. Herman, and Taiyo S. Terada,
*The girth, odd girth, distance function, and diameter of generalized Johnson graphs*
(*Discrete Mathematics*, Vol. 341, Issue 1, 2018, pp. 138–142; DOI
[`10.1016/j.disc.2017.08.022`](https://doi.org/10.1016/j.disc.2017.08.022);
[`arXiv:2304.02864`](https://arxiv.org/abs/2304.02864), deposit date 2023-04-06).

## Formalization Notes

Reference source: John S. Caughman, Ari J. Herman, and Taiyo S. Terada, *The girth, odd girth,
distance function, and diameter of generalized Johnson graphs*, *Discrete Mathematics* 341(1)
(2018), pp. 138–142 (`arXiv:2304.02864`; compiled TeX body of
`main.tex`, lines
78–766 up to `\end{document}`).

None.

Every definition, lemma, theorem, and corollary in the compiled article holds as stated under the
paper's standing hypotheses (`i < k`, `2 * k ≤ Fintype.card V`, and
`¬ (Fintype.card V = 2 * k ∧ i = 0)`), and all results are formalized directly without
modification or counterexamples.

## Source & Attribution

- **Title**: *The girth, odd girth, distance function, and diameter of generalized Johnson graphs*
- **Author(s)**: John S. Caughman, Ari J. Herman, Taiyo S. Terada
- **Copyright**: Copyright © 2023 John S. Caughman, Ari J. Herman, Taiyo S. Terada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.02864 (`arXiv:2304.02864v2`); DOI: https://doi.org/10.1016/j.disc.2017.08.022; Discrete Mathematics, Volume 341, Issue 1, 2018, Pages 138-142
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source scope**: Covers every compiled definition, remark, lemma, theorem, and corollary in the body of
  `main.tex`
  (lines 78–766 up to `\end{document}`), excluding `%`-commented draft blocks that are not part
  of the compiled article. All paper-specific declarations reside in
  `namespace Papers.arxiv_2304_02864`.
- **Canonical carriers**: Generalized Johnson graphs are modeled directly by
  `SimpleGraph.generalizedJohnsonGraph V k i` on `{s : Finset V // s.card = k}` in
  `PaperLib.Combinatorics.SimpleGraph.GeneralizedJohnson`, with `egirth`/`girth` from
  `Mathlib.Combinatorics.SimpleGraph.Girth`, `edist`/`dist`/`ediam`/`diam` from `Mathlib`, and
  `eoddGirth`/`oddGirth` from `PaperLib.Combinatorics.SimpleGraph.OddGirth`.

## Standing Parameter Regime

Throughout Sections 2–5, for a finite type `V` (`[Fintype V] [DecidableEq V]`)
and `k, i : ℕ`, the paper assumes:
- `i < k` (`hik`),
- `2 * k ≤ Fintype.card V` (`h2k`),
- `¬ (Fintype.card V = 2 * k ∧ i = 0)` (`hne`),

with abbreviation `Δ = Fintype.card V - 2 * k + 2 * i`.

## Section-to-Module Mapping

All declarations below are exported in `namespace Papers.arxiv_2304_02864`:

| Source Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2304_02864.*`) |
|:--- |:--- |:--- |
| Sec. 1 & Def. `\label{global}` (graph definition, degenerate regimes, complement isomorphism) | [`PaperLib.Combinatorics.SimpleGraph.GeneralizedJohnson`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/GeneralizedJohnson.lean), [`CommonNeighbor.lean`](Papers/arxiv_2304_02864/CommonNeighbor.lean) | `generalizedJohnsonGraph_eq_bot_of_eq`, `generalizedJohnsonGraph_eq_bot_of_card_eq`, `exists_iso_disjointUnion_K2_of_two_mul_zero`, `complIso_generalizedJohnsonGraph`, `gjParamDelta_pos`, `gjParamDelta_gt_one_iff`, `gjVertices_nonempty`, `gjVertices_nontrivial` |
| Sec. 2, Lemma `\label{dist2-lem}` (common neighbors) | [`CommonNeighbor.lean`](Papers/arxiv_2304_02864/CommonNeighbor.lean) | `exists_commonNeighbor_generalizedJohnsonGraph_iff`, `commonNeighbors_nonempty_generalizedJohnsonGraph_iff`, `edist_generalizedJohnsonGraph_le_two_of_le`, `edist_generalizedJohnsonGraph_eq_two_iff`, `two_lt_edist_generalizedJohnsonGraph_iff` |
| Sec. 2, Lemmas `\label{girth3-lem}`, `\label{girth4-lem}` & Theorem `\label{girth-thm}` | [`GirthBounds.lean`](Papers/arxiv_2304_02864/GirthBounds.lean), [`Girth.lean`](Papers/arxiv_2304_02864/Girth.lean) | `egirth_generalizedJohnsonGraph_eq_three_iff`, `girth_generalizedJohnsonGraph_eq_three_iff`, `exists_four_cycle_generalizedJohnsonGraph`, `egirth_generalizedJohnsonGraph_le_four`, `egirth_petersen_eq_five`, `egirth_oddGraph_of_two_lt`, `egirth_generalizedJohnsonGraph`, `girth_generalizedJohnsonGraph`, `girth_generalizedJohnsonGraph_eq_four_iff` |
| Sec. 3, Lemmas `\label{dist3-lem}`, `\label{dist-path}` & Theorem `\label{dist-thm}` | [`Distance.lean`](Papers/arxiv_2304_02864/Distance.lean) | `edist_generalizedJohnsonGraph_of_inter_lt`, `dist_generalizedJohnsonGraph_of_inter_lt`, `ceilDiv_le_of_walk_length_eq_two_mul`, `card_inter_le_of_odd_walk`, `ceilDiv_le_of_walk_length_eq_two_mul_add_one`, `edist_generalizedJohnsonGraph_of_lt_inter`, `dist_generalizedJohnsonGraph_of_lt_inter`, `edist_generalizedJohnsonGraph`, `dist_generalizedJohnsonGraph`, `connected_generalizedJohnsonGraph` |
| Sec. 4, Corollaries `\label{johnson}`, Lemma `\label{max-lem}` & general diameter theorem | [`Diameter.lean`](Papers/arxiv_2304_02864/Diameter.lean) | `ediam_generalizedJohnsonGraph_of_succ`, `diam_generalizedJohnsonGraph_of_succ`, `isGreatest_maxDistExpr_generalizedJohnsonGraph`, `sup'_Icc_maxDistExpr_generalizedJohnsonGraph`, `ediam_generalizedJohnsonGraph_zero`, `diam_generalizedJohnsonGraph_zero`, `ediam_kneserGraph`, `diam_kneserGraph`, `ediam_generalizedJohnsonGraph`, `diam_generalizedJohnsonGraph` |
| Sec. 5, Lemma `\label{poljakLem}` (odd graphs) | [`OddGraphGirth.lean`](Papers/arxiv_2304_02864/OddGraphGirth.lean) | `not_isBipartite_oddGraph`, `eoddGirth_oddGraph`, `oddGirth_oddGraph` |
| Sec. 5, Eq. `\label{DeltaBd}`, Lemmas `\label{g4-lem}`, Theorem `\label{wow-thm}` & non-vacuity witnesses | [`OddGirth.lean`](Papers/arxiv_2304_02864/OddGirth.lean) | `one_lt_gjParamDelta_and_lt_sub_of_girth_eq_four`, `dist_generalizedJohnsonGraph_of_girth_eq_four_odd`, `dist_generalizedJohnsonGraph_of_girth_eq_four_even`, `eoddGirth_generalizedJohnsonGraph_ge`, `oddGirth_generalizedJohnsonGraph_of_girth_eq_four`, `not_isBipartite_generalizedJohnsonGraph`, `eoddGirth_generalizedJohnsonGraph`, `oddGirth_generalizedJohnsonGraph`, `witness_generalizedJohnsonGraph_8_3_0`, `witness_generalizedJohnsonGraph_8_4_1`, `witness_generalizedJohnsonGraph_12_6_1`, `witness_generalizedJohnsonGraph_7_3_0` |

Note that `Papers.arxiv_2304_02864.eoddGirth_generalizedJohnsonGraph_ge` (corresponding to Lemma
`\label{fancy-LB}`) is proved for all parameters satisfying `Definition \label{global}`, strictly
generalizing the paper's `g(X) = 4` hypothesis.

## Verification Commands

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2304_02864'
```
