# Parallel Greedy Spanners (`arXiv:2304.08892v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Bernhard Haeupler, D Ellis Hershkowitz, and Zihan Tan, *Parallel Greedy Spanners* (`arXiv:2304.08892v4`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Parallel Greedy Spanners*
- **Author(s)**: Bernhard Haeupler, D Ellis Hershkowitz, Zihan Tan
- **Copyright**: Copyright © 2023 Bernhard Haeupler, D Ellis Hershkowitz, Zihan Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.08892 (`arXiv:2304.08892v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on canonical Mathlib, CslibFrontier, and PaperLib declarations:

- `SimpleGraph.IsMultSpanner` from `PaperLib.Combinatorics.SimpleGraph.Spanner.Basic` (recalled as `Papers.arxiv_2304_08892.IsSpanner`).
- `Matrix.not_exists_mulVec_le_iff` (Farkas' lemma) from `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas` to prove the flow–cut routing characterization (`routing_characterization`).
- `Cslib.Algorithms.Lean.Matroid.exists_partition_indep_const_iff` (Edmonds' matroid covering theorem) from `CslibFrontier.Algorithms.Lean.Matroid.Union` to prove Nash–Williams' arboricity theorem (`arboricity_le_iff_forall_induce_edges_le`) on the graphic matroid.
- `Finset.all_card_le_biUnion_card_iff_existsInjective'` (Hall's marriage theorem) from `Mathlib.Combinatorics.Hall.Finite` for the matching decomposition used in `not_linked_expander_decomposition_as_stated`.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2304_08892` across `Papers/arxiv_2304_08892/*.lean`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1 (`main.tex:228-230`) | `parallel_greedy_spanner_sparse`, `isSpanner_of_no_unspanned_edges` | `MainResults.lean` |
| Figure 2 girth-4 observation (`main.tex:237-254`) | `parallel_greedy_girth_four_witness` | `MainResults.lean` |
| Lemma 1 (`main.tex:297-304`) | `exists_highMinDeg_routable_subgraph` | `RoutableSubgraph.lean` |
| Theorem 2 (`main.tex:363-369`) | `routing_characterization`, `exists_not_isRoutable_of_not_isLengthExpander`, `isRoutable_of_isLengthExpander` | `FlowRouting.lean` |
| Theorem 3 (`main.tex:404-409`) | `exists_linked_expander_decomposition` (repaired), `exists_linked_expander_decomposition_unit_const`, `not_linked_expander_decomposition_as_stated` (disproof of literal `ℓ` bound) | `ExpanderDecomp.lean`, `RoutableSubgraph.lean`, `Counterexample.lean` |
| Section 4.2 Claims 1–2 (`main.tex:420-450`) | `claim1_expProb_overlap`, `claim2_sparse_wrt_exp` (untruncated), `not_claim1_truncated` (disproof of truncated cutoff) | `ExpanderDecomp.lean`, `Counterexample.lean` |
| Theorem 4 (`main.tex:621-623`) | `t_pg_arboricity_bound` | `Arboricity.lean` |
| Lemma 2 (`main.tex:634-636`) | `exists_induce_minDeg_ge_half_arboricity` | `NashWilliams.lean` |
| Theorem 5 / Nash–Williams (`main.tex:640-645`) | `arboricity_le_iff_forall_induce_edges_le` | `NashWilliams.lean` |
| Lemma 3 (`main.tex:647-649`) | `connected_card_edges_add_one_ge` | `NashWilliams.lean` |
| Lemma 4 (`main.tex:653-655`) | `exists_induce_minDeg_ge_half_avg` | `NashWilliams.lean` |
| Lemma 5 (`main.tex:694-697`) | `IsPGGraph.subgraph`, `IsPGGraph.induce`, `IsPGGraph.of_le` | `Arboricity.lean` |
| Joint-hypothesis non-vacuity witnesses | `parallel_greedy_proper_spanner_witness`, `routable_subgraph_nonvacuity_witness`, `length_expander_nonvacuity_witness`, `non_length_expander_nonvacuity_witness`, `linked_expander_decomp_nonvacuity_witness` | `MainResults.lean` |

## Formalization Notes

All headline results of the paper — Theorem 1 (`main.tex:228-230`), Theorem 2 (`main.tex:363-369`), Theorem 4 (`main.tex:621-623`), Theorem 5 (`main.tex:640-645`), and Lemmas 1–5 — hold unconditionally as stated in `arXiv:2304.08892v4` and are proved with exact matching leading constants (including leading coefficient `1` in `t_pg_arboricity_bound` and `parallel_greedy_spanner_sparse`, and explicit universal constants `flowRoutingConst = 100`, `expanderDecompConst = 40000`, `pgArboricityConst = 200000000`).

During formalization of Section 4.2 (`arXiv:2304.08892v4`, `main.tex:404-469`), two intermediate statements required minor quantitative adjustments to be valid; both literal discrepancies are documented by compiling counterexample theorems under standard Lean axioms, and their sharpened repairs suffice unconditionally for all downstream results in the paper:

1. **Linkedness upper bound in Theorem 3 (`main.tex:404-409, 454-458`)**:
   - In the potential-function analysis at `main.tex:454`, each edge (including added self-loops) carries potential $\ln(w(e)) \cdot 4 h s n^{4/s}$, so adding $\ell \cdot |\bar C| \le \ell \cdot h s |C|$ self-loops increases the potential by at most $4 h s n^{4/s} \cdot h s |C| \cdot \ell \ln n$, whereas `main.tex:457` omits the factor $4 h s n^{4/s}$ and states the linkedness hypothesis as $\ell \le 1 / (100 \phi \log n)$.
   - As proved in `Papers.arxiv_2304_08892.not_linked_expander_decomposition_as_stated` (`Counterexample.lean`), the literal bound $\ell \le 1 / (100 \phi \log n)$ cannot hold for any real constant $C_{\mathrm{ED}}$ even on unit-length graphs with $h = 1$, $s \ge 100$, $0 < \phi < 1$, and positive integer $\ell \ge 1$ divisible by $h$ (satisfying all standing conventions of `main.tex:392, 407`): a layered clique-blowup cascade on high-girth regular bipartite graphs (constructed via bipartite Erdős–Sachs and Hall's marriage decomposition in `HighGirthRegular.lean`) forces every layer to be cut, yielding $|C| \ge |E(G)| / 3$ while $s \cdot n^{C_{\mathrm{ED}}/s} \log n \cdot \phi \to 0$.
   - Restoring the factor $h s n^{O(1/s)}$ in the denominator — specifically $\ell \le 1 / (64 h s n^{32/s} \phi \log n)$ — yields the unconditionally valid theorem `Papers.arxiv_2304_08892.exists_linked_expander_decomposition` (`ExpanderDecomp.lean`) and unit-coefficient slack corollary `exists_linked_expander_decomposition_unit_const` (`RoutableSubgraph.lean`), which directly implies Lemma 1 (`main.tex:297-304`) as literally stated (since Lemma 1 only requires $\ell = 2$ and $\phi = 1 / (2 t n^{C_{\mathrm{ED}}/t} \log n)$).

2. **Cutoff truncation in Claim 1 (`main.tex:416, 420-422`)**:
   - At `main.tex:416`, the exponential edge weight is defined with a hard cutoff $w(e, e') = 0$ for $\operatorname{dist}(e, e') > sh/2$, whereas the proof of Claim 1 at `main.tex:425` applies $w(e', e'') \ge n^{-2/s} w(e, e'')$ uniformly without accounting for edges $e''$ satisfying $\operatorname{dist}(e', e'') \le sh/2 < \operatorname{dist}(e, e'')$.
   - As proved in `Papers.arxiv_2304_08892.not_claim1_truncated` (`Counterexample.lean`), at $h = 1, s = 100$ on a $551$-vertex broom-clique graph (a $50$-edge path attached to $K_{500}$), the adjacent edges $e = \{v_0, v_1\}$ and $e' = \{v_1, v_2\}$ satisfy $\operatorname{dist}(e, e') = 1 \le h$ while $\sum_{e''} \min(D(e, e''), D(e', e'')) < 1/4 < 551^{-4/100}$.
   - Removing the hard cutoff (defining the vertex-based kernel $w(u, v) = n^{-\operatorname{dist}(u, v)/(sh/2)}$ for all finite distances) makes the triangle inequality hold uniformly; `ExpanderDecomp.lean` proves the resulting untruncated Claims 1–2 (`claim1_expProb_overlap`, `claim2_sparse_wrt_exp`) and uses a potential-drop argument accounting for the small tail beyond distance $sh/2$ to establish `exists_linked_expander_decomposition`.

3. **Notational and domain clarifications**:
   - At `main.tex:285`, the prose defines a unit demand using $\mathrm{load}(D) \le \deg(v)$, while the paper's proofs (`main.tex:516`) use the standard per-vertex condition $\max(\sum_u D(u, v), \sum_u D(v, u)) \le \deg(v)$ for every $v \in V$ (captured by `Demand.IsUnit`).
   - By `main.tex:272`, unspecified edge lengths default to `1` (`unitLen`), and Theorem 2 (`main.tex:363-369`, citing Lemma 3.16 of Haeupler–Hershkowitz–Saranurak 2022) applies to discretized `(h * s)`-length moving cuts whose minimum nonzero step `1 / (h * s)` matches lengths `1 ≤ len e` (allowing arbitrary sub-unit positive edge lengths introduces the $\Omega(\sqrt{n})$ integrality gap of length-bounded cuts at $h = s = 1$). Accordingly, `routing_characterization` (`FlowRouting.lean`) and `exists_linked_expander_decomposition_unit_const` (`RoutableSubgraph.lean`) assume `1 ≤ len e`, while `exists_linked_expander_decomposition` (`ExpanderDecomp.lean`) holds for all nonnegative edge lengths `0 ≤ len e`. The standard positivity and nontriviality guards `0 < φ` (preventing division by zero in `1 / φ`) and `2 ≤ |V|` (ensuring `Real.log n > 0`) are stated explicitly.
   - Throughout the formalization, `Real.log` denotes the natural logarithm; since $\ln n$ and $\log_2 n$ differ by the constant factor $\ln 2$, all asymptotic bounds and universal constants (`flowRoutingConst`, `expanderDecompConst`, `pgArboricityConst`) apply equivalently.
