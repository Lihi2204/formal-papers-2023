# Formalization of *A study of 2-ended graphs via harmonic functions* (`arXiv:2304.13317v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of all compiled mathematical definitions, lemmas, propositions, theorems, and corollaries in Agelos Georgakopoulos and Alex Wendland, *"A study of 2-ended graphs via harmonic functions"* (`arXiv:2304.13317v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2304_13317`.

## Formalization Notes

The notes below record discrepancies between the compiled statements in Agelos Georgakopoulos and Alex Wendland, *"A study of 2-ended graphs via harmonic functions"* (`arXiv:2304.13317v1`, `2-ended.tex`), and the exact mathematical statements verified in Lean 4.

### 1. Maximum/Minimum Principle on Proper Subsets (`\label{max prin}`, `2-ended.tex:209–211`)

- **Source statement (`arXiv:2304.13317v1`, Proposition `\label{max prin}`, `2-ended.tex:209–211`)**:
  > Suppose $G$ is finite and connected, and $u : V \to \mathbb{R}$ is harmonic at every vertex of $V' \subset V$. If the maximum or minimum of $u$ is achieved at some vertex of $V'$, then $u$ is constant.

- **Note**:
  Without requiring $G[V']$ to be connected and every vertex of $V \setminus V'$ to be adjacent to $V'$ (or equivalently, considering a connected component of $V'$ together with its boundary), $u$ can be harmonic on $V'$ and attain its global maximum on $V'$ without being constant on $V$. For example, on the $6$-cycle $C_6$ (`cycleGraph 6`), take $V' = \{1\}$ and $u = (1, 1, 1, 0, 0, 0)$. Since the neighbors of $1$ are $0$ and $2$, $u(1) = 1 = \frac{1}{2}(u(0) + u(2))$, so $u$ is harmonic at every vertex of $V'$, $V'$ is connected, and $u$ attains its global maximum $1$ at $1 \in V'$, yet $u(1) = 1 \ne 0 = u(4)$.

- **Formalized counterexample and amended theorems (`ElectricalNetworks.lean`)**:
  - Counterexample: `exists_counterexample_max_prin` exhibits $V' = \{1\} \subset \mathrm{Fin}\ 6$ and $u = (1, 1, 1, 0, 0, 0)$ on `cycleGraph 6` satisfying every hypothesis of `\label{max prin}` while $u(1) \ne u(4)$.
  - Sharp amended statements:
    - `eq_const_of_isHarmonicAtVertex_of_isMaxOn` and `eq_const_of_isHarmonicAtVertex_of_isMinOn`: if $G[V']$ is preconnected, every vertex outside $V'$ is adjacent to $V'$, and $u$ is harmonic on $V'$ and attains its global maximum (or minimum) on $V'$, then $u$ is constant on $V$.
    - `exists_mem_compl_le_and_ge_of_isHarmonicAtVertex`: for any proper subset $V' \subsetneq V$ of a finite connected graph $G$ and any $u : V \to \mathbb{R}$ harmonic on $V'$, the maximum and minimum of $u$ are attained on $V \setminus V'$.

### 2. Degree-$\ge 3$ Hypothesis in the Connective Constant Lower Bound (`\label{muphi}`, `2-ended.tex:107–109`)

- **Source statement (`arXiv:2304.13317v1`, Theorem `\label{muphi}`, `2-ended.tex:107–109`)**:
  > Every 2-ended vertex-transitive graph $G$ satisfies $\mu(G) \ge \phi$, where $\phi := \frac{1+\sqrt{5}}{2}$ is the golden mean.

- **Note**:
  In Section 4.1 (`2-ended.tex:346`), the text notes the restriction to cubic (or degree $\ge 3$) graphs, whereas the formal display statement of Theorem `\label{muphi}` in Section 1 (`2-ended.tex:107–109`) omits the degree hypothesis. Without excluding the $2$-regular bi-infinite path $G = \mathrm{hasse}\ \mathbb{Z}$, $G$ is connected, locally finite, $2$-ended, and vertex-transitive, yet from any starting vertex $v \in \mathbb{Z}$ there are exactly $c_n(v) = 2$ self-avoiding walks of length $n \ge 1$, giving $\mu(\mathrm{hasse}\ \mathbb{Z}) = \lim_{n \to \infty} 2^{1/n} = 1 < \frac{1+\sqrt{5}}{2} = \phi$.

- **Formalized counterexample and amended theorems (`ConnectiveConstant.lean`, `TransitiveApplications.lean`)**:
  - Counterexample: `exists_counterexample_muphi` (together with `sawCount_hasse_int`, `connectiveConstant_hasse_int`, and `connectiveConstant_hasse_int_lt_goldenRatio`) proves that `SimpleGraph.hasse ℤ` is connected, $2$-ended, and vertex-transitive with `connectiveConstant (hasse ℤ) = 1 < Real.goldenRatio`.
  - Sharp amended statements:
    - `goldenRatio_le_connectiveConstant_of_endCount_eq_two_of_isVertexTransitive`: adds the sharp degree condition `∀ v : V, 3 ≤ G.degree v`.
    - `goldenRatio_le_connectiveConstant_of_endCount_eq_two_of_exists_degree_ge_three`: adds the equivalent condition `∃ v : V, 3 ≤ G.degree v`.

### 3. The conjecture at the end of Section 3 fails for graphs of unbounded degree (`2-ended.tex:334–336`)

- **Source statement (`arXiv:2304.13317v1`, conjecture after `\label{lem const}`, `2-ended.tex:334–336`)**:
  > Let $G=(V,E)$ be a locally finite, recurrent graph which is quasi-isometric to $\mathbb{R}$. Let $h$ be a harmonic function on $G$, and suppose that for some finite cut $E(X,Y)$ separating the two ends of $G$ we have $\partial h(X,Y)= 0$. Then $h$ is either constant or grows exponentially, i.e. there is a constant $c>1$ and a sequence of vertices $(v_n)$ such that $|h(v_n)-h(v_0)|>c^{d(v_n,v_0)}$.

- **Note**:
  This is a conjecture, not a result of the paper, so no statement of the formalization is affected. As stated, for locally finite graphs, it is false. Take two rails of clusters $V_{n,i}$ ($n \in \mathbb{Z}$, $i \in \{0,1\}$) of size $m_{|n|} = \lfloor\sqrt{|n|}\rfloor + 1$, join consecutive clusters of a rail completely and $V_{n,0}$, $V_{n,1}$ by a perfect matching, and let $h = \pm a_{|n|}$ (sign by rail) with $a_0 = 1$, $m_1(a_1 - a_0) = a_0$, $m_{j+2}(a_{j+2} - a_{j+1}) = 2a_{j+1} + m_j(a_{j+1} - a_j)$. The graph is recurrent and quasi-isometric to $\mathbb{R}$, $h$ is harmonic and non-constant, the flux through the finite cut between levels $\le 0$ and $\ge 1$ vanishes by the rail symmetry, and $h$ grows subexponentially: for every $c > 1$ and every vertex $w$, only finitely many $v$ satisfy $|h(v)-h(w)| > c^{d(v,w)}$. "Grows exponentially" is read as: some $c > 1$ and an injective sequence $(v_n)$ with the inequality for all $n \ge 1$ (at $n = 0$ it cannot hold, and a repeated vertex would trivialize it); the finiteness statement above also excludes any reading that needs infinitely many vertices. The degrees of the example are unbounded, so the conjecture remains open for graphs of bounded degree (where, by the paper's remark at `2-ended.tex:76`, recurrence follows from the quasi-isometry to $\mathbb{R}$).

- **Formalized counterexample (`UnboundedDegreeCounterexample.lean`)**, against this package's notions (`SimpleGraph.IsHarmonic`, `ohmDual`, `cutFlow`, `IsFiniteCut`, `SimpleGraph.GraphEnd.LivesIn`, `IsRecurrent`, `Metric.IsQuasiIsometric`):
  - `UnboundedDegree.georgakopoulos_wendland_conjecture_false`: the graph, the harmonic function, the cut, and two distinct ends living on either side, with every hypothesis of the conjecture, `h` non-constant, `¬ UnboundedDegree.GrowsExponentially`, the finiteness statement, and unbounded degree.
  - The counterexample was found and formalized with AI assistance (Claude) and is not part of the paper.

## Source & Attribution

- **Title**: *A study of 2-ended graphs via harmonic functions*
- **Author(s)**: Agelos Georgakopoulos, Alex Wendland
- **Copyright**: Copyright © 2023 Agelos Georgakopoulos, Alex Wendland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.13317 (`arXiv:2304.13317v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2304.13317v1` (`2-ended.tex`).
- **Scope**: Formalizes all mathematical results of Sections 1–5 of `2-ended.tex` (`\label{prop QI}`, and `\label{nonCay}` together with all supporting claims in Section 5). Section 6 contains only open questions and conjectures without theorems to prove, and `\comment{...}` draft blocks in `2-ended.tex` are omitted.
- **Sharpness refinements**: Two compiled statements in `arXiv:2304.13317v1` omit hypotheses needed for unconditional truth (`\label{max prin}` and `\label{muphi}`); see `## Formalization Notes` for the formal counterexamples and sharp amended theorems.

## Module Overview

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`ElectricalNetworks.lean`](Papers/arxiv_2304_13317/ElectricalNetworks.lean) | Section 3.1 (`\label{def KNL}`–`\label{prop leq1}`) | Antisymmetric flows, Kirchhoff's node and cycle laws, Ohm's law and Ohm duality (`isHarmonicAtVertex_iff_isKirchhoffNodeAt_of_isOhmPair`, `exists_isOhmPair_iff_isKirchhoffCycle`), maximum/minimum principles (`eq_const_of_isHarmonicAtVertex_of_isMaxOn`, `exists_mem_compl_le_and_ge_of_isHarmonicAtVertex`, `exists_counterexample_max_prin`), and unit-current branch bound (`abs_le_one_of_isElectricalCurrent_one`). |
| [`HarmonicExistence.lean`](Papers/arxiv_2304_13317/HarmonicExistence.lean) | Sections 2, 3.2, 3.3 | Ends living in vertex subsets, finite cuts, quasi-isometry invariance of `endCount` (`endCount_eq_of_isQuasiIsometric_graph`, `endCount_eq_two_of_isQuasiIsometric_real`), existence of non-constant Lipschitz harmonic functions on multi-ended graphs (`exists_nonconst_lipschitzHarmonic_of_one_lt_endCount`), one-ended sharpness on `hasse ℕ`, and cut-flow invariance (`cutFlow_eq_mul_sign_of_isSourcelessFlow`). |
| [`RecurrentGraphs.lean`](Papers/arxiv_2304_13317/RecurrentGraphs.lean) | Sections 1, 3.3, 4 | Recurrence via effective conductance from infinity (`IsRecurrent`), Liouville theorem for bounded-below harmonic functions (`eq_const_of_isRecurrent_of_isHarmonic_of_bddBelow`), recurrence of bounded-degree graphs quasi-isometric to `ℝ` (`isRecurrent_of_bddDegree_of_isQuasiIsometric_real`), and quasi-isometry to `ℝ` and recurrence of `2`-ended quasi-/vertex-/edge-transitive graphs. |
| [`LipHarmonicDim.lean`](Papers/arxiv_2304_13317/LipHarmonicDim.lean) | Sections 3.3, 3.4 | Zero-cut-flow constancy (`eq_const_of_isRecurrent_of_isQuasiIsometric_real_of_cutFlow_ohmDual_eq_zero`), `Module.finrank ℝ (LipschitzHarmonic G) = 2` (`finrank_lipschitzHarmonic_eq_two`, `finrank_lipschitzHarmonic_eq_two_of_bddDegree`), and basis representation (`exists_unique_smul_add_const_of_mem_lipschitzHarmonic`). |
| [`ConnectiveConstant.lean`](Papers/arxiv_2304_13317/ConnectiveConstant.lean) | Sections 1, 4.1 | Connective constant `connectiveConstant G`, Fekete submultiplicativity, exact value `connectiveConstant (hasse ℤ) = 1 < Real.goldenRatio` (`exists_counterexample_muphi`), skew-difference-invariance (`IsSkewDiffInvariant`), and Grimmett--Li's golden mean bound (`goldenRatio_le_connectiveConstant_of_isSkewDiffInvariant`). |
| [`TransitiveApplications.lean`](Papers/arxiv_2304_13317/TransitiveApplications.lean) | Sections 1, 4.1–4.3 | Skew-difference-invariance of non-constant Lipschitz harmonic functions (`exists_nonconst_lipschitzHarmonic_isSkewDiffInvariant`), golden mean bound `φ ≤ μ(G)` for `2`-ended vertex-transitive graphs of degree `≥ 3` (`goldenRatio_le_connectiveConstant_of_endCount_eq_two_of_isVertexTransitive`), Watkins's even-degree theorem (`even_degree_of_endCount_eq_two_of_isEdgeTransitive`), and `3`-edge-colorability and decomposition into three perfect matchings (`exists_isProperEdgeColoring_fin_three_of_cubic_endCount_eq_two_of_isVertexTransitive`, `isKFactorable_one_three_of_cubic_endCount_eq_two_of_isVertexTransitive`, `exists_three_isPerfectMatching_of_cubic_endCount_eq_two_of_isVertexTransitive`). |
| [`WatkinsGraph.lean`](Papers/arxiv_2304_13317/WatkinsGraph.lean) | Sections 1, 5 | Construction of `watkinsGraph` on `ℤ × ZMod 10`, `3`-regularity, connectedness, quasi-isometry to `ℝ`, `endCount = 2`, explicit Lipschitz harmonic function `watkinsHarmonic`, automorphism subgroup `watkinsSubgroup`, and layer rigidity. |
| [`WatkinsNonCayley.lean`](Papers/arxiv_2304_13317/WatkinsNonCayley.lean) | Sections 1, 5 | Point stabilizer `ℤ/2ℤ` (`stabilizerWatkinsZeroZeroMulEquiv`), non-edge-transitivity (`not_isEdgeTransitive_watkinsGraph`), Sabidussi's regular-action criterion (`isCayleyGraph_iff_exists_isRegular`), bi-Cayley property (`isBiCayley_watkinsGraph`), and proof that `watkinsGraph` is not isomorphic to any Cayley graph (`not_isCayleyGraph_watkinsGraph`, `exists_cubic_twoEnded_vertexTransitive_not_isCayleyGraph`). |
| [`UnboundedDegreeCounterexample.lean`](Papers/arxiv_2304_13317/UnboundedDegreeCounterexample.lean) | Section 3.4 (conjecture, `2-ended.tex:334–336`) | Counterexample of unbounded degree to the conjecture (`UnboundedDegree.georgakopoulos_wendland_conjecture_false`); see `## Formalization Notes` item 3 |
