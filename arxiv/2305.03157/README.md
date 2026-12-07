# Good Will Hunting's Problem: Counting Homeomorphically Irreducible Trees (`arXiv:2305.03157v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ira M. Gessel, *Good Will Hunting's Problem: Counting Homeomorphically Irreducible Trees*, `arXiv:2305.03157v1`.

## Formalization Notes

Statement discrepancies noted during formalization of Ira M. Gessel, *Good Will Hunting's Problem: Counting Homeomorphically Irreducible Trees*, `arXiv:2305.03157v1`:

1. **Section 5, Footnote 5 (`hunting-5-2-23-for_arXiv.tex`, lines 560–562, `arXiv:2305.03157v1`)**:
   Footnote 5 rewrites the $S$-tree functional equation
   $$s(x) = x\bigl(h[s(x)] - s(x)\bigr)$$
   as
   $$s(x) = \frac{x}{1 + x}\, h[s(x)]$$
   and remarks that comparing this equation with the rooted-tree functional equation $r(x) = x h[r(x)]$ gives $s(x) = r\bigl(x / (1 + x)\bigr)$ (also citing Section 4.2 rather than Section 4.1).

   - **Valid algebraic step**: The rewritten equation $s(x) = \bigl(x / (1 + x)\bigr) h[s(x)]$ holds identically in $\mathbb{Q}\llbracket X \rrbracket$, formalized as `Papers.arxiv_2305_03157.sTreeSeries_eq_xDivOneAddX_mul_homogSymmTotal` in `Papers/arxiv_2305_03157/RootedGenerating.lean`.
   - **Why the composition claim does not hold**: The plethystic symmetric operator $h[f(x)] = \exp\!\bigl(\sum_{k=1}^\infty f(x^k) / k\bigr)$ evaluates Adams operations $x \mapsto x^k$ on the argument series, which do not commute with formal substitution $x \mapsto u(x) := x / (1 + x)$ for $k \ge 2$. In particular, for $k = 2$, $u(x)^2 = x^2 - 2 x^3 + 3 x^4 - \cdots$ differs already at degree $3$ from $u(x^2) = x^2 - x^4 + \cdots$, so $r\bigl(u(x)\bigr) = u(x) \exp\!\bigl(\sum_{k=1}^\infty r(u(x)^k) / k\bigr)$ does not satisfy $f(x) = u(x) h[f(x)]$.
   - **Agreement through degree $3$ and degree-$4$ counterexample**: In `Papers/arxiv_2305_03157/RootedGenerating.lean`, we prove that $s(x)$ and $r\bigl(x / (1 + x)\bigr)$ agree in degrees $0, 1, 2, 3$ (`Papers.arxiv_2305_03157.coeff_sTreeSeries_eq_subst_xDivOneAddX_of_le_three`, both expanding as $x + x^3 + O(x^4)$), and diverge at degree $4$:
     - On $4$ vertices, the $3$-leaf star graph `SimpleGraph.clawGraph 3` rooted at its center `none` has root degree $3 \neq 1$ and three leaves of degree $1 \neq 2$, hence is a genuine $4$-vertex $S$-tree (`Papers.arxiv_2305_03157.isSTree_clawGraph_three`), and `[X^4] s(X) = 1` (`Papers.arxiv_2305_03157.coeff_four_sTreeSeries`).
     - By contrast, formal substitution into $r(X) = X + X^2 + 2 X^3 + 4 X^4 + O(X^5)$ gives `[X^4] r(X / (1 + X)) = 0` (`Papers.arxiv_2305_03157.coeff_four_rootedTreeSeries_subst_xDivOneAddX`), yielding `sTreeSeries ≠ rootedTreeSeries.subst xDivOneAddX` (`Papers.arxiv_2305_03157.sTreeSeries_ne_rootedTreeSeries_subst_xDivOneAddX`).
   - **Impact on main results**: None. Footnote 5 is an aside; all main theorems in Section 5 use Equation (4), $s(x) = x\bigl(h[s(x)] - s(x)\bigr)$, directly (`Papers.arxiv_2305_03157.sTreeSeries_eq_X_mul_homogSymmTotal_sub` and `Papers.arxiv_2305_03157.sTreeSeries_eq_X_mul_exp_tsum_sub`), and hold verbatim.

## Source & Attribution

- **Title**: *Good Will Hunting's Problem: Counting Homeomorphically Irreducible Trees*
- **Author(s)**: Ira M. Gessel
- **Copyright**: Copyright © 2023 Ira M. Gessel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.03157 (`arXiv:2305.03157v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, construction, lemma, theorem, worked example, figure benchmark, and numerical enumeration table in `arXiv:2305.03157v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture hypotheses. All declarations in `Papers/arxiv_2305_03157/` reside inside `namespace Papers.arxiv_2305_03157` and are stated on canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.IsTree`, `PowerSeries`).

One minor aside in Section 5, Footnote 5 (claiming $s(x) = r(x / (1 + x))$) is documented in `## Formalization Notes`: the valid rewritten identity $s(x) = \bigl(x / (1 + x)\bigr) h[s(x)]$ holds identically, $s(x)$ and $r(x / (1 + x))$ agree through degree $3$, and they diverge at degree $4$ (`[X^4] s(X) = 1` vs. `[X^4] r(X / (1 + X)) = 0`). Footnote 5 is unused in the main theorems of Section 5, which hold verbatim.

## Section-to-Module Mapping

| Paper Section (`arXiv:2305.03157v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (lines 109–232) | `Papers/arxiv_2305_03157/Dissymmetry.lean`, `Papers/arxiv_2305_03157/UnrootedDecomp.lean` | `IsHomeomorphicallyIrreducible`, `isHomeomorphicallyIrreducible_iff_degree_ne_two`, `iso_isHomeomorphicallyIrreducible_iff`, Figures 1 & 2 (`figOneGraph`, `figTwoReducibleTree`, `figTwoReducedTree`), `UnlabeledTree` |
| Section 2.1 (lines 233–294) | `Papers/arxiv_2305_03157/RootedDecomp.lean` | `UnlabeledRootedTree`, `graftRootedTrees`, `graftSectorSubtreesIso`, `unlabeledRootedTreeEquivMultiset`, `size_eq_one_add_multisetSize_decomp`, Figure 4 (`figFourTree`) |
| Section 3 (lines 295–373) & Eq. (3) (lines 401–407) | `Papers/arxiv_2305_03157/MultisetGenerating.lean` | `HasFiniteSizeFibers`, `sizeGeneratingSeries`, `multisetSize`, `homogSymmTwo`, `homogSymmTotal`, Lemma 3.1 (`sizeGeneratingSeries_multiset_card_two`), Eq. (1) & Lemma 3.2 (`hasProd_sizeGeneratingSeries_multiset`, `sizeGeneratingSeries_multiset_eq_exp_tsum`), dice examples, `mul_coeff_succ_eq_sum_of_eq_subst_exp` |
| Section 4.1 (lines 379–423) | `Papers/arxiv_2305_03157/RootedGenerating.lean` | `rootedTreeSeries`, Theorem 4.1 (`rootedTreeSeries_eq_X_mul_homogSymmTotal`, `rootedTreeSeries_eq_X_mul_exp_tsum`), successive substitution (`coeff_succ_rootedTreeSeries_eq_exp_sum_trunc`), Otter–Cayley recurrence (`mul_natCard_unlabeledRootedTree_succ_succ`), `rootedTreeCount`, OEIS A000081 ($n \le 21$) |
| Section 4.2a (lines 424–488) | `Papers/arxiv_2305_03157/Dissymmetry.lean` | `VertexEdgeRooting`, Jordan's center (`existsUnique_center_vertex_or_edge`, `treeCenter`, `treeCenter_fixed_of_aut`), Leroux's dissymmetry theorem (`dissymmetryEquiv`, `dissymmetryEquiv_naturality`, `dissymmetryOrbitEquiv`), Figure 5 (`figFiveTree`) |
| Section 4.2b, Theorem 4.3 (lines 491–505, 523–531) | `Papers/arxiv_2305_03157/UnrootedDecomp.lean` | `UnlabeledEdgeRootedTree`, `UnlabeledVertexEdgeRootedTree`, `unlabeledDissymmetryEquiv`, Theorem 4.3 (`sizeGeneratingSeries_unlabeledTree_eq_sub`, `sizeGeneratingSeries_inTreeClass_eq_sub`), `unlabeledEdgeRootedTreeEquivMultisetTwo`, `unlabeledVertexEdgeRootedTreeEquivProd` |
| Section 4.2b, Theorem 4.4 (lines 507–548) | `Papers/arxiv_2305_03157/UnrootedGenerating.lean` | `unrootedTreeSeries`, Theorem 4.4 (`unrootedTreeSeries_eq_rootedTreeSeries_sub`, `unrootedTreeSeries_and_rootedTreeSeries_eq`), `unrootedTreeCount`, OEIS A000055 ($n \le 21$) |
| Section 5 (lines 549–623) | `Papers/arxiv_2305_03157/RootedDecomp.lean`, `Papers/arxiv_2305_03157/RootedGenerating.lean`, `Papers/arxiv_2305_03157/UnrootedDecomp.lean`, `Papers/arxiv_2305_03157/UnrootedGenerating.lean` | `IsSTree`, `UnlabeledSTree`, `sTreeSeries`, Eq. (4) (`sTreeSeries_eq_X_mul_exp_tsum_sub`), Footnote 5 analysis, `hiTreeSeries`, Section 5 Theorem (`hiTreeSeries_eq`, `hiTreeSeries_and_sTreeSeries_eq`), `hiTreeCount`, OEIS A000014 ($n \le 21$), $n = 10$ ($10$), $n = 100$ ($76{,}119{,}905{,}667{,}088{,}547{,}333{,}499{,}833{,}156$) |
