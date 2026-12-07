# A Note on Hadwiger's Conjecture: Every 4-Chromatic Graph Has a $K_4$ Minor (`arXiv:2308.05277`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Cooper McDonald's direct coloring proof that every simple graph $G$ with $\chi(G) \ge 4$ contains $K_4$ as a graph minor.

## Formalization Notes

Source: Daniel Cooper McDonald, *A note on Hadwiger's conjecture: Another proof that every $4$-chromatic graph has a $K_4$ minor*, `arXiv:2308.05277` (`main.tex`).

### Note

None. Theorem 1 (`main.tex:74-76`, formalized as `Papers.arxiv_2308_05277.hadwiger_four`) holds faithfully as stated for both finite and arbitrary infinite simple graphs (extended to infinite graphs via De Bruijn–Erdős compactness).

### Minor Proof Presentation Notes

1. **Parenthetical set complement in constructing $\rho$ (`main.tex:83`)**: In explaining why any odd cycle of $H - \rho_2$ must meet a component of $H - \rho_1$ containing a vertex from an odd cycle in $H - \rho_3$, the text writes "any odd cycle contained in $H - (\rho_2 \cup (\rho_3 - \pi_3))$ would have been an odd cycle in $H - \pi_3$." Since $\rho_3 \setminus \pi_3 = \pi_2 \cap \{\text{swapped components}\}$ while $\rho_3 \cap \pi_3 = \pi_3 \cap \{\text{unswapped components}\}$, the complement whose vertices lie inside $V(H - \pi_3) = \pi_1 \cup \pi_2$ is $H - (\rho_2 \cup (\rho_3 \cap \pi_3))$ (removing $\rho_2$ together with the vertices of $\rho_3$ from unswapped components, leaving $\rho_1 \cup (\rho_3 \setminus \pi_3) \subseteq \pi_1 \cup \pi_2$). The underlying claim proved in `exists_shared_component_odd_cycles` is unaffected.
2. **Cycle name in the second branch-set case (`main.tex:87`)**: In the case where $w$ and $z$ lie in the same component of $C_2 - \{xy, u\}$, the text writes "assume the vertices $x, w, z, u, y$ appear in that order (not necessarily all consecutively or distinctly) in $C3$" before selecting an edge $e$ between $w$ and $z$ and forming the two components $H_3, H_4$ of $C_2 - \{e, u\}$. As shown in the remainder of the paragraph and in Figure 1(b), and since $u \notin C_3$ was established on line 85, the intended cycle ordering is along $C_2$ rather than $C_3$. This is formalized directly in `exists_cycle_branchSets`.

## Source & Attribution

- **Title**: *A note on Hadwiger's conjecture: Another proof that every $4$-chromatic graph has a $K_4$ minor*
- **Author(s)**: Daniel Cooper McDonald
- **Copyright**: Copyright © 2023 Daniel Cooper McDonald (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.05277 (`arXiv:2308.05277v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Generality**: Theorem 1 (`Papers.arxiv_2308_05277.hadwiger_four`) is proved for any simple graph `G : SimpleGraph V` on an arbitrary universe-polymorphic vertex type `V : Type*`, covering finite graphs directly via McDonald's proof and arbitrary infinite graphs via De Bruijn–Erdős compactness (`SimpleGraph.colorable_iff_forall_induce_finset`).

## Modules & Main Declarations

1. [`Papers/arxiv_2308_05277/CriticalColoring.lean`](Papers/arxiv_2308_05277/CriticalColoring.lean):
   - `exists_edgeCritical_four_le_subgraph`: reduces any non-3-colorable finite graph to a 4-edge-chromatic-critical spanning subgraph `H`.
   - `exists_almost_threeColoring`: extracts an edge `s(x, y)` with `(H.deleteEdges {s(x, y)}).chromaticNumber = 3` and a 3-coloring `π` of `H - s(x, y)` with `π x = π y = 0`.
   - `nonempty_edgeSet_induce_color_ne_zero`, `exists_odd_cycle_induce_color_ne`, `edge_mem_edges_of_odd_walk_induce`: verifies edges in `H - π₁`, odd cycles in `H - π₃` and `H - π₂`, and that every odd closed walk in `H - c₃` or `H - c₂` traverses `s(x, y)`.
   - `recolorComponents`, `exists_shared_component_odd_cycles`: swaps colors `1 ↔ 2` on components of `H - π₁` not meeting an odd cycle of `H - π₃` to obtain `ρ`, and finds odd cycles `C₂` in `H - ρ₃` and `C₃` in `H - ρ₂` meeting the same component of `H - ρ₁`.
2. [`Papers/arxiv_2308_05277/CycleBridge.lean`](Papers/arxiv_2308_05277/CycleBridge.lean):
   - `connected_induce_support`, `exists_isPath_of_isCycle_mem_edges`: walk connectivity and cycle-to-path extraction.
   - `exists_closest_odd_cycle_path`: chooses closest vertices `u ∈ C₂`, `v ∈ C₃` in `H - ρ₁` via shortest path `P` and builds `H₂ = P - {v}`.
   - `exists_bridge_path_in_C3`: extracts `C₃ - {xy}` and the shortest `C₂`-bridge `Q` through `v` with distinct endpoints `w, z ∈ V(C₂)`, building `H₁ = Q - {w, z}`.
3. [`Papers/arxiv_2308_05277/MinorConstruction.lean`](Papers/arxiv_2308_05277/MinorConstruction.lean):
   - `exists_cycle_branchSets`: constructs `H₃` and `H₄` from `C₂ - {e, u}` for both cases (`w, z` in separate components of `C₂ - {xy, u}` and `w, z` in the same component).
   - `hasCliqueMinor_four_of_branchSets`, `hadwiger_four_of_not_colorable_three_finite`, `hadwiger_four_of_not_colorable_three`, `hadwiger_four`: verifies the `K_4`-minor model `{H₁, H₂, H₃, H₄}` and establishes `4 ≤ G.chromaticNumber → G.HasCliqueMinor 4`.
   - `completeGraph_fin4_hadwiger_four_witness`: concrete non-vacuity witness on `completeGraph (Fin 4)`.
