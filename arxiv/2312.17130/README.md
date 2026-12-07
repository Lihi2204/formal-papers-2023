# Hadwiger's Conjecture and Topological Bounds (`arXiv:2312.17130v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raphael Steiner, *"Hadwiger’s conjecture and topological bounds"*, `arXiv:2312.17130v2`. All definitions, lemmas, propositions, claims, theorems, and corollaries of the paper are formalized in `namespace Papers.arxiv_2312_17130` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom or external axioms.

## Formalization Notes

We record one domain-boundary clarification on the empty hyperedge when stating Definition 3, the Dol'nikov–Kříž theorem (Theorem 1), and Theorem 3 of `main.tex` (`arXiv:2312.17130v2`) on the upstream `Hypergraph V` carrier:

1. **Exclusion of the empty hyperedge (`∅ ∉ E(H)`) in Definition 3, the Dol'nikov–Kříž theorem (Theorem 1, `main.tex:125–136`), and Theorem 3 (`main.tex:157–159`; `arXiv:2312.17130v2`)**:
   - In hypergraph Kneser and colorability-defect theory, hyperedges are implicitly nonempty subsets of the ground set $V$. On the upstream carrier `Hypergraph V` (`TauCeti.Combinatorics.Hypergraph.Basic`), the empty set $\emptyset$ may belong to $E(\mathcal{H})$.
   - If $\emptyset \in E(\mathcal{H})$, then for every deletion set $U \subseteq V$, the induced subhypergraph $\mathcal{H} - U = (V \setminus U, \{e \in E : e \cap U = \emptyset\})$ still contains $\emptyset$, which cannot contain vertices of both colors under any $2$-coloring; thus $\{U \subseteq V : \mathcal{H} - U \text{ is } 2\text{-colorable}\}$ is empty and `twoColorabilityDefect H = ⊤` in `ℕ∞`. On $V = \mathrm{Fin}\,1$ with $E(\mathcal{H}) = \{\emptyset\}$, $\mathrm{KG}(\mathcal{H}) \cong K_1$ has $\chi(K_1) = 1 < \top = \mathrm{cd}(\mathcal{H})$ and satisfies $2 \le \mathrm{cd}(\mathcal{H})$ while lacking a $K_2$-minor.
   - This compiling counterexample (`twoColorabilityDefect H = ⊤`, `¬ (twoColorabilityDefect H ≤ (completeGraph (Fin 1)).chromaticNumber)`, and `(2 : ℕ∞) ≤ twoColorabilityDefect H ∧ ¬ (completeGraph (Fin 1)).HasCliqueMinor 2`) is proved in `Papers.arxiv_2312_17130.exists_empty_hyperedge_not_twoColorableAfterDeletion` (`Papers/arxiv_2312_17130/Defs.lean`), while `exists_kneserRepresentation_nonempty_edges` verifies that every simple graph $G$ admits a Kneser representation satisfying `∅ ∉ E(H)`, and `dolnikov_kriz_colorable`, `dolnikov_kriz_chromaticNumber`, and `hasCliqueMinor_of_le_twoColorabilityDefect` include `(hH : ∅ ∉ E(H))` explicitly.

## Source & Attribution

- **Title**: *Hadwiger’s conjecture and topological bounds*
- **Author(s)**: Raphael Steiner
- **Copyright**: Copyright © 2024 Raphael Steiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.17130 (`arXiv:2312.17130v2`); DOI: https://doi.org/10.1016/j.ejc.2024.104033; *European Journal of Combinatorics* (2024), 104033.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Structure

Every result is proved under standard Lean axioms:

- **Conjectures & odd graph minors (`PaperLib.Combinatorics.GraphImmersion.Conjectures`, `PaperLib.Combinatorics.GraphMinor.OddMinor`, `PaperLib.Combinatorics.GraphMinor.OddHadwiger`, `Papers/arxiv_2312_17130/Defs.lean`)**:
  - Hadwiger's conjecture (Conjecture 1): canonical `SimpleGraph.HadwigerConjecture` and positive-integer equivalence `hadwigerConjecture_iff_ge_one`.
  - Gerards–Seymour Odd Hadwiger's conjecture (Conjecture 2): canonical `SimpleGraph.OddHadwigerConjecture`, `SimpleGraph.oddHadwigerConjecture_iff_ge_one`, `SimpleGraph.OddHadwigerConjecture.hadwigerConjecture`, and unconditional low-order cases $t \le 3$ (`SimpleGraph.oddHadwiger_of_le_three`).
  - Edge-cut odd minors, branch-set odd minor models, and spanning-tree odd $K_k$-expansions (`SimpleGraph.IsOddMinor`, `SimpleGraph.IsEdgeCutOddMinor`, `SimpleGraph.isOddMinor_iff_isEdgeCutOddMinor`, `SimpleGraph.IsOddCliqueExpansion`, `SimpleGraph.hasOddCliqueMinor_iff_exists_isOddCliqueExpansion`), together with the bipartite obstruction (`SimpleGraph.IsBipartite.not_hasOddCliqueMinor_three`).
- **Box complexes, zig-zag number & Kneser representations (`Papers/arxiv_2312_17130/Defs.lean`, `Papers/arxiv_2312_17130/DolnikovKriz.lean`)**:
  - Box complexes $\mathsf{B}_0(G)$ and $\mathsf{B}(G)$ (`boxComplexZero`, `boxComplexPre` on arbitrary simple graphs, `boxComplex` on graphs without isolated vertices for `AbstractSimplicialComplex.singleton_mem`, and `boxComplex_le_boxComplexZero`).
  - $\mathbb{N}\cup\{\infty\}$-valued zig-zag number $\mathrm{zig}(G)$ (`IsZigzag`, `maxZigzagLength`, `zigZagNumber`), $\mathrm{zig}(G) \le \chi(G)$ (`zigZagNumber_le_chromaticNumber`), and the Simonyi–Tardos $K_{\lfloor t/2\rfloor, \lceil t/2\rceil}$ subgraph and $K_{\lfloor t/2\rfloor + 1}$ minor bounds (`simonyiTardos_bipartite_and_minor_of_le_zigZagNumber`).
  - Hypergraph Kneser graphs $\mathrm{KG}(\mathcal{H})$, Kneser representations, existence of Kneser representations for all simple graphs (`exists_kneserRepresentation_nonempty_edges`, `exists_kneserRepresentation`), $\mathbb{N}\cup\{\infty\}$-valued $2$-colorability defect $\mathrm{cd}(\mathcal{H})$ (`twoColorabilityDefect`), and the Dol'nikov–Kříž bound $\chi(G) \ge \mathrm{cd}(\mathcal{H})$ (`dolnikov_kriz_colorable`, `dolnikov_kriz_chromaticNumber`) proved via the octahedral Tucker lemma.
- **Connected bipartite decomposition & zig-zag odd clique minors (`Papers/arxiv_2312_17130/BipartiteDecomp.lean`, `Papers/arxiv_2312_17130/ZigzagOddMinor.lean`)**:
  - Connected bipartite vertex decomposition (Lemma 5, `exists_bipartite_connected_partition`) and Claim $(\ast)$ (`exists_mono_adj_between_bipartite_parts`, `exists_mono_adj_between_spanning_trees`).
  - Main odd-minor theorem (Theorem 2, `hasOddCliqueMinor_of_le_zigZagNumber`): every finite simple graph $G$ with $\mathrm{zig}(G) \ge t \ge 1$ contains $K_{\lfloor t/2\rfloor + 1}$ as an odd minor.
  - Affirmative resolution of the Simonyi–Zsbán problem with $c = 1/2$ (`simonyi_zsban_problem_one`), plus concrete $K_4$ witnesses (`zigZagNumber_completeGraph_fin4`, `hasOddCliqueMinor_three_completeGraph_fin4`).
- **Dol'nikov–Kříž clique minor bound (`Papers/arxiv_2312_17130/DolnikovMinor.lean`)**:
  - Crown graphs $K_{n,n}^*$ (`SimpleGraph.crownGraph`), Claim 1 (`exists_hyperedge_subset_colorClass_insert`), Claim 2 (`crownGraph_hasCliqueMinor`, `hasCliqueMinor_completeJoin_completeGraph_crownGraph`), the Dol'nikov–Kříž clique-minor theorem (Theorem 3, `hasCliqueMinor_of_le_twoColorabilityDefect`), tightness corollary (`hasCliqueMinor_of_chromaticNumber_eq_twoColorabilityDefect`), and the Petersen graph $K(5, 2)$ witness on `(TauCeti.UniformHypergraph.complete 2 (Fin 5)).toHypergraph` (`kneserGraph_fin_five_two_hasCliqueMinor_three`).
- **Odd Hadwiger's conjecture for Schrijver and Kneser graphs (`Papers/arxiv_2312_17130/SchrijverCycle.lean`, `Papers/arxiv_2312_17130/SchrijverOddMinor.lean`)**:
  - Odd-cycle isomorphism $C_{2k-1} \simeq_g S(2k-1, k-1)$ (`schrijverOddCycleIso`), explicit odd $K_{n-2k+2}$-expansion (`schrijverGraph_isOddCliqueExpansion`), odd $K_{n-2k+2}$-minors and Odd Hadwiger's conjecture for all $S(n, k)$ and $K(n, k)$ (Theorem 4, `schrijverGraph_hasOddCliqueMinor`, `kneserGraph_hasOddCliqueMinor`, `oddHadwiger_for_schrijverGraph`, `oddHadwiger_for_kneserGraph`), and Figure 2 witness on $S(14, 4)$ (`schrijverGraph_fourteen_four_hasOddCliqueMinor_eight`).
