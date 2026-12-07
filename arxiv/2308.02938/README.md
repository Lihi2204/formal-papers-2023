# Fundamental Groups of Hamming Graphs (`arXiv:2308.02938v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Lemma 4.5 (`Template.tex` lines 914–922, `arXiv:2308.02938v3`)**:
   - **Statement in source**: If walks $W, W'$ in $H(d, q)$ differ by a spider move at the $k$-th vertex ($v_k$ vs. $v'_k$) and both $v_{k-1}, v_k$ and $v_k, v_{k+1}$ differ in the same coordinate $i$, then $v'_k$ also differs from $v_{k-1}$ and $v_{k+1}$ in coordinate $i$.
   - **Note**: When $v_{k-1} = v_{k+1}$ (so $v_{k-1} \to v_k \to v_{k-1}$ is a $2$-step backtrack in coordinate $i$) and $d \ge 2$, $q \ge 2$, any neighbor $v'_k$ of $v_{k-1}$ differing from $v_{k-1}$ in a *different* coordinate $j \neq i$ is adjacent to both $v_{k-1}$ and $v_{k+1} = v_{k-1}$ and satisfies $v'_k \neq v_k$, giving a valid spider move whose new steps change coordinate $j$ rather than $i$.
   - **Lean counterexample and amended statement**: `Papers.arxiv_2308_02938.allowedSpider_sameCoord_counterexample` (`Papers/arxiv_2308_02938/GroundWalks.lean`) exhibits $W = ((0, 0), (1, 0), (0, 0))$ and $W' = ((0, 0), (0, 1), (0, 0))$ in $H(2, 3)$, which differ by a spider move at index $1$ with both steps of $W$ in coordinate $0$ and both steps of $W'$ in coordinate $1$. `Papers.arxiv_2308_02938.allowedSpider_sameCoord` proves Case 1 under the added hypothesis $v_{k-1} \neq v_{k+1}$. Notably, the downstream parity invariance in Lemma 4.7 remains valid unconditionally (`Papers.arxiv_2308_02938.Walk.XHomotopic.coordStepCount_mod_two_eq`) because when $v_{k-1} = v_{k+1}$, both $W$ and $W'$ contribute $+2 \equiv 0 \pmod{2}$ to their respective coordinates.

2. **Theorem 4.14 (`Template.tex` lines 1378–1388, `arXiv:2308.02938v3`)**:
   - **Statement in source**: $\Pi(H(d, 3)) \cong \mathbb{Z}^d$, and $\Pi(H(d, q)) \cong \mathbb{Z}_2^d$ when $q \neq 3$.
   - **Note**: Section 4 carries the header $q \neq 2$ (`Template.tex` line 784), and the conclusion of Section 5 (`Template.tex` line 2088) summarizes the cases as trivial for $q = 2$, $\mathbb{Z}^d$ for $q = 3$, and $\mathbb{Z}_2^d$ for $q > 3$. In Theorem 4.14 itself, writing $q \neq 3$ instead of $q > 3$ ($q \ge 4$) omits the exclusion of $q = 1$ and $q = 2$: for $d \ge 1$, both $H(d, 1)$ (a single vertex) and $H(d, 2)$ (Corollary 3.7) have trivial fundamental group of cardinality $1 \neq 2^d$. (By contrast, Lemma 4.13 holds as written because the existence of a ground walk $U_i$ already forces $q \ge 3$.)
   - **Lean counterexamples and amended statement**: `Papers.arxiv_2308_02938.not_mulEquiv_hammingOne_zmodTwo` and `Papers.arxiv_2308_02938.not_mulEquiv_hammingTwo_zmodTwo` (`Papers/arxiv_2308_02938/FundamentalGroups.lean`) prove that for every $d \ge 1$, neither $\Pi(H(d, 1), \mathbf{0})$ nor $\Pi(H(d, 2), \mathbf{0})$ is isomorphic to $(\mathbb{Z}/2\mathbb{Z})^d$. `Papers.arxiv_2308_02938.timesFundamentalGroupHammingGeFourMulEquiv` proves $\Pi(H(d, q), \mathbf{0}) \simeq^* (\mathrm{Fin}\,d \to \mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z}))$ for all $q \ge 4$.

## Source & Attribution

- **Title**: *Fundamental Groups of Hamming Graphs*
- **Author(s)**: Keira Behal, Tien Chih
- **Copyright**: Copyright © 2023–2025 Keira Behal, Tien Chih (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.02938 (`arXiv:2308.02938v3`); arXiv math.CO (2023; v3 revised April 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2308.02938v3` in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or conditional hypotheses.

All results are stated on canonical `SimpleGraph` and `SimpleGraph.uniformHammingGraph` carriers:

- Shared graph $\times$-homotopy, pleats, walk prunes/spider moves, $\times$-homotopy fundamental groups $\Pi(G, v_0)$, and complete-graph fundamental groups $\Pi(K_n)$ (Proposition 2.26) live in `PaperLib/Combinatorics/SimpleGraph/TimesHomotopy.lean`.
- Shared graph covering maps, extended $2$-neighborhoods $N_2(v)$, homotopy covering maps (Definition 2.16, Observation 2.17), universal homotopy covers (Definition 2.21), deck actions, subgroup quotients, connected-cover classification (Proposition 2.23), and fiber-index equivalences (Proposition 2.24) live in `PaperLib/Combinatorics/SimpleGraph/HomotopyCovering.lean`.
- All definitions, constructions, lemmas, propositions, theorems, corollaries, remarks, and worked diagram examples of Behal and Chih (`arXiv:2308.02938v3`) live inside `namespace Papers.arxiv_2308_02938`.

Two boundary hypotheses in Section 4 (Lemma 4.5 Case 1 and the $q \neq 3$ clause of Theorem 4.14) are refined to match their mathematical range of validity, accompanied by concrete counterexamples documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`Template.tex`) | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | `PaperLib/Combinatorics/SimpleGraph/{TimesHomotopy,HomotopyCovering}.lean`, `Papers/arxiv_2308_02938/Covers.lean` | Spider pairs, walk prunes and spider moves, $\times$-homotopy rel endpoints, pleats (Definition 2.13), covering and homotopy covering maps (Definitions 2.14–2.16, Observation 2.17), $\Pi(G, v_0)$ (Definition 2.19), universal cover and cover classification (Definition 2.21, Propositions 2.23–2.24), $\Pi(K_n)$ (Proposition 2.26), and worked Examples 2.11 and 2.18. |
| Section 4 setup (Definition 4.1) | `Papers/arxiv_2308_02938/Basic.lean` | Origin basepoint `origin`, edge coordinate difference `diffCoord`, walk coordinate-step counts `coordStepCount`, coordinate-slice embeddings `coordSliceHom`, and ground walks `groundWalkOf`, `IsGroundWalk`, `groundWalk`, `groundWalkClass`. |
| Section 3 ($H(d, 2)$) | `Papers/arxiv_2308_02938/BinaryHamming.lean` | Non-pleat witness for $H(2, 2)$ (`not_isPleat_uniformHammingGraph_two_two`), pleat characterization `(uniformHammingGraph d q).IsPleat ↔ ¬ (d = 2 ∧ q = 2)` (`isPleat_uniformHammingGraph_iff`, Lemma 3.1), dimension reduction of closed walks in $H(d + 1, 2)$ (`binaryHamming_dimensionReduction`, Lemma 3.4), null-homotopy of closed walks in $H(d, 2)$ (`binaryHamming_closedWalk_xHomotopic_nil`, Proposition 3.6), and triviality $\Pi(H(d, 2)) \simeq^* 1$ (`timesFundamentalGroupBinaryHammingMulEquiv`, Corollary 3.7). |
| Section 4 Part 1 ($H(d, q)$, generation & independence) | `Papers/arxiv_2308_02938/GroundWalks.lean` | Ground-walk uniqueness and homotopy (Remark 4.2), non-triviality in $H(2, 3)$ (Example 4.3), commutativity of ground walks (`groundWalk_commute`, Lemma 4.4), allowed spider moves (`allowedSpider_sameCoord`, `allowedSpider_diffCoord`, Lemma 4.5), coordinate-step parity homomorphisms and independence (`groundWalk_not_mem_closure_other`, Lemma 4.7), conjugated $3$-walk retraction (`threeWalkRetract`, Proposition 4.8), consecutive coordinate-change swap (`reorderConsecutiveChanges`, Lemma 4.9), and generation of $\Pi(H(d, q))$ by ground walks (`exists_prod_groundWalks_xHomotopic`, `mem_closure_groundWalks`, Theorem 4.11). |
| Section 4 Part 2 ($H(d, q)$, fundamental groups & universal covers) | `Papers/arxiv_2308_02938/FundamentalGroups.lean` | Abelianness of $\Pi(H(d, q))$, explicit strip homotopy covers $C_i \to H(d, 3)$ and coordinate winding homomorphisms `coordWindingHom`, ground-walk orders (`orderOf_groundWalk_eq_zero_of_three`, `orderOf_groundWalk_eq_two_of_ne_three`, Lemma 4.13), $\Pi(H(d, 3)) \simeq^* (\mathrm{Fin}\,d \to \mathrm{Multiplicative}\,\mathbb{Z})$ (`timesFundamentalGroupHammingThreeMulEquiv`) and $\Pi(H(d, q)) \simeq^* (\mathrm{Fin}\,d \to \mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z}))$ for $q \ge 4$ (`timesFundamentalGroupHammingGeFourMulEquiv`, Theorem 4.14), and universal-cover fiber/cardinality properties (Corollary 4.16). |
| Section 4 Part 3 ($H(2, 3)$ & $H(2, 4)$ cover examples) | `Papers/arxiv_2308_02938/Covers.lean` | Explicit universal cover of $H(2, 3)$ (`hammingTwoThreeUniversalIso`), finite torus covers $U / \langle U_1^m, U_2^n \rangle$ (`hammingTwoThreeTorusIso`, `example_twoHorizontal_iso`, `example_twoVertical_iso`, `example_threeHorizTwoVert_iso`), and the $64$-vertex universal cover of $H(2, 4)$ (`hammingTwoFourUniversalIso`, `card_hammingTwoFourUniversal`). |
