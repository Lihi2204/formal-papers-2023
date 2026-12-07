# Construction of Linear Codes from the Unit Graph $G(\mathbb{Z}_n)$ (`arXiv:2307.05169`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled source `Construction_code_unit_graphs_2.tex` (`arXiv:2307.05169`).

1. **Section 2, Theorem 2.15, Part 1 (`Construction_code_unit_graphs_2.tex`, line 126, citing Su–Zhou 2014)**:
   - **Preprint statement**: For any ring $R$ with $|U(R)| = 2$, the girth satisfies $g_r(G(R)) \in \{3, 4, 6\}$.
   - **Note**: When $G(R)$ is acyclic (for instance, the finite ring $R = \mathbb{Z}_3$, where $|U(\mathbb{Z}_3)| = 2$ and $G(\mathbb{Z}_3) \cong P_3$ is a path of length $2$, or $R = \mathbb{Z}$, where $G(\mathbb{Z})$ is a bi-infinite path), $G(R)$ contains no cycles, so its extended girth is $\infty$ (`girth = 0 ∉ {3, 4, 6}`).
   - **Counterexample witness**: `Papers.arxiv_2307_05169.erratum_thm7_part1_zmod3` (`Papers/arxiv_2307_05169/ErrataWitnesses.lean`), proving `Nat.card (ZMod 3)ˣ = 2`, `(unitGraph (ZMod 3)).IsAcyclic`, `(unitGraph (ZMod 3)).egirth = ⊤`, and `(unitGraph (ZMod 3)).girth ∉ {3, 4, 6}`.
   - **Formalized statement**: Assuming additionally that $G(R)$ contains a cycle (`¬ (unitGraph R).IsAcyclic`), the girth satisfies $g_r(G(R)) \in \{4, 6\} \subseteq \{3, 4, 6\}$ (`Papers.arxiv_2307_05169.unitGraph_girth_of_card_units_eq_two` in `Papers/arxiv_2307_05169/Section2.lean`).

2. **Section 2, Theorem 2.18 (`Construction_code_unit_graphs_2.tex`, lines 139–141, citing Dankelmann–Key–Rodrigues 2013)**:
   - **Preprint statement**: For any connected graph $G$ with incidence matrix $H$, prime $q$, and dual code $C_q(H)^\perp$, if $q = 2$ or $g_r(G)$ is even then $d^\perp = g_r(G)$.
   - **Note**: When $G$ is a finite tree (such as $G(\mathbb{Z}_2) \cong K_2$ or $G(\mathbb{Z}_3) \cong P_3$), the incidence matrix has rank $|V| - 1 = |E|$, so $C_q(H) = \mathbb{F}_q^{|E|}$ and $C_q(H)^\perp = \{0\}$ has minimum distance $0$, whereas $G$ is acyclic (`egirth = ⊤`, `girth = 0` is even). Moreover, when $q \neq 2$ and $G$ is odd-unicyclic (e.g., $K_3$ over $\mathbb{F}_3$), $C_q(H)^\perp = \{0\}$ as well.
   - **Counterexample witness**: `Papers.arxiv_2307_05169.erratum_thm6_zmod3_tree` (`Papers/arxiv_2307_05169/ErrataWitnesses.lean`), proving on the finite tree `unitGraph (ZMod 3)` that `(unitGraph (ZMod 3)).Connected`, `(unitGraph (ZMod 3)).egirth = ⊤`, `((unitGraph (ZMod 3)).incidenceCode (ZMod q)).euclideanDual = ⊥`, and minimum distance `0` for every prime `q` (including `q = 2`).
   - **Formalized statement**: Assuming additionally that $G$ contains a cycle (`¬ G.IsAcyclic`), $q = 2$ or `Even G.girth` implies $d(C_q(H)^\perp) = g_r(G)$ (`Papers.arxiv_2307_05169.dual_incidenceCode_hammingMinDist` in `Papers/arxiv_2307_05169/Section2.lean`).

3. **Section 3, Corollary 3.8, Part 2 (`Construction_code_unit_graphs_2.tex`, line 229)**:
   - **Preprint statement**: For $G(\mathbb{Z}_{2^n})$ and $q$-ary incidence code $C_q(H)$, the dual code has parameters $C_q^\perp = [2^{2(n-1)}, 2^n(2^{n-2}-1)+1, 4]_q$, without stating $n \ge 2$ (unlike Part 1, which explicitly specifies $p^n \neq 3$).
   - **Note**: At $n = 1$, $G(\mathbb{Z}_2) \cong K_2$ is a tree with $|V| = 2$ and $|E| = 1$, so $C_q(H) = \mathbb{F}_q^1$ and $C_q^\perp = \{0\}$ has parameters $[1, 0, 0]_q$ with minimum distance $0 \neq 4$ (and no cycles exist, so $g_r(G(\mathbb{Z}_2)) \neq 4$).
   - **Counterexample witness**: `Papers.arxiv_2307_05169.erratum_sec3_dual_two_pow_one` (`Papers/arxiv_2307_05169/ErrataWitnesses.lean`), proving for `n = 1` and any prime `q` that `unitGraph (ZMod (2 ^ 1))` is connected and bipartite with `|E| = 1 = 2 ^ (2 * (1 - 1))`, while its dual incidence code is `⊥` and has minimum distance `0 ≠ 4`.
   - **Formalized statement**: Restricting to $2 \le n$, the dual code of $C_q(H)$ for $G(\mathbb{Z}_{2^n})$ has parameters $[2^{2(n-1)}, 2^n(2^{n-2}-1)+1, 4]_q$ (`Papers.arxiv_2307_05169.dual_incidenceCode_twoPow_parameters` in `Papers/arxiv_2307_05169/PrimePower.lean`).

## Source & Attribution

- **Title**: *Construction of Linear Codes from the Unit Graph $G(\mathbb{Z}_{n})$*
- **Author(s)**: Rupali S. Jain, B. Surendranath Reddy, Wajid M. Shaikh
- **Copyright**: Copyright © 2023 Rupali S. Jain, B. Surendranath Reddy, Wajid M. Shaikh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.05169 (`arXiv:2307.05169v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, theorems, lemmas, corollaries, and both
concluding conjectures from `Construction_code_unit_graphs_2.tex`
(`arXiv:2307.05169`), all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Graph & code carriers**: `SimpleGraph.unitGraph R` on a ring `R` (specialized to `ZMod n`),
  the vertex-edge incidence matrix `SimpleGraph.edgeIncMatrix F G` (`V × G.edgeFinset`, avoiding
  zero columns), the linear incidence code `SimpleGraph.incidenceCode F G`, and its Euclidean dual
  `(G.incidenceCode F).euclideanDual`.
- **Concluding conjectures proved unconditionally**: Both **Conjecture I** (connectivity and
  `diam ≤ 2` when `2 ∈ U(ℤ_n)`, `diam ≤ 3` when `2 ∉ U(ℤ_n)`) and **Conjecture II** (primal
  binary and `q`-ary incidence-code parameters `[|E|, n - 1, λ(G)]` for any prime `q`) are proved
  in full for every positive integer `n ≥ 1` via the Chinese Remainder Theorem, Chartrand's
  theorem, and the Plesník–Znám theorem.
- **Boundary refinements**: Three statements in the preprint omit standard non-acyclicity / small-`n`
  hypotheses (`|U(R)| = 2` girth classification on `ZMod 3`, dual girth on trees such as
  `unitGraph (ZMod 3)`, and the `2 ^ n` dual-code corollary at `n = 1` where `unitGraph (ZMod 2) ≅ K₂`);
  each is documented in `## Formalization Notes` with compiling counterexamples and amended statements.

## Section-to-Module Mapping

| Preprint Section | Lean Module | Key Declarations (`Papers.arxiv_2307_05169`) |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | `Papers/arxiv_2307_05169/Section2.lean` | `HasCodeParameters`, `dual_finrank_eq`, `chartrand_edgeConnectivity`, `plesnikZnam_edgeConnectivity`, `unitGraph_regular_of_not_isUnit_two`, `unitGraph_degrees_of_isUnit_two`, `unitGraph_girth_of_card_units_eq_two`, `unitGraph_girth_of_three_le_encard_units`, `unitGraph_girth_of_three_le_card_units`, `binary_incidenceCode_parameters`, `bipartite_incidenceCode_parameters`, `dual_incidenceCode_hammingMinDist` |
| Section 3 (`G(ℤ_{p^n})`) | `Papers/arxiv_2307_05169/PrimePower.lean` | `unitGraph_primePow_connected_card`, `unitGraph_primePow_diam_and_edgeConnectivity`, `unitGraph_primePow_girth`, `unitGraph_twoPow_adj_iff`, `unitGraph_twoPow_completeBipartite`, `unitGraph_twoPow_card_edgeConnectivity`, `unitGraph_twoPow_girth`, `incidenceCode_primePow_parameters`, `incidenceCode_twoPow_parameters`, `dual_incidenceCode_primePow_parameters`, `dual_incidenceCode_twoPow_parameters` |
| Section 4 (`G(ℤ_{p₁^{n₁}p₂^{n₂}})`) | `Papers/arxiv_2307_05169/TwoPrimes.lean` | `unitGraph_zmod_isBipartite_of_not_isUnit_two`, `unitGraph_twoOddPrimes_connected_diam`, `unitGraph_twoOddPrimes_girth`, `unitGraph_twoOddPrimes_card_edgeConnectivity`, `unitGraph_twoPowOddPrime_connected_diam`, `unitGraph_twoPowOddPrime_girth_ne_six`, `unitGraph_twoPowOddPrime_girth_eq_six`, `unitGraph_twoPowOddPrime_card_edgeConnectivity`, `incidenceCode_twoPrimes_binary`, `incidenceCode_twoPrimes_qary`, `dual_incidenceCode_twoOddPrimes_parameters`, `dual_incidenceCode_twoPowOddPrime_parameters` |
| Section 5 (`G(ℤ_{p₁^{n₁}p₂^{n₂}p₃^{n₃}})`, Conjectures I & II) | `Papers/arxiv_2307_05169/ThreePrimesAndConjectures.lean` | `unitGraph_threeOddPrimes_connected_diam`, `unitGraph_threeOddPrimes_girth`, `unitGraph_threeOddPrimes_card_edgeConnectivity`, `unitGraph_twoPowTwoOddPrimes_connected_diam`, `unitGraph_twoPowTwoOddPrimes_girth`, `unitGraph_twoPowTwoOddPrimes_card_edgeConnectivity`, `incidenceCode_threePrimes_binary`, `incidenceCode_threePrimes_qary`, `dual_incidenceCode_threeOddPrimes_parameters`, `dual_incidenceCode_twoPowTwoOddPrimes_parameters`, `unitGraph_zmod_card_edges_of_isUnit_two`, `unitGraph_zmod_card_edges_of_not_isUnit_two`, `conjectureI_unitGraph_zmod`, `conjectureII_unitGraph_zmod_binary`, `conjectureII_unitGraph_zmod_qary` |
| Boundary Counterexamples | `Papers/arxiv_2307_05169/ErrataWitnesses.lean` | `erratum_thm7_part1_zmod3`, `erratum_thm6_zmod3_tree`, `erratum_sec3_dual_two_pow_one` |

Reusable unit-graph, edge-connectivity diameter-bound, and graph-incidence coding infrastructure
built alongside this paper resides in `PaperLib.Combinatorics.SimpleGraph.UnitGraph`,
`PaperLib.Combinatorics.SimpleGraph.UnitGraph.Metric`,
`PaperLib.Combinatorics.EdgeConnectivity.DiamBound`, and
`PaperLib.InformationTheory.Coding.GraphIncidence`.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2307_05169
lake exe axioms --module Papers.arxiv_2307_05169
```
