# Optimal In-Place Compaction of Sliding Cubes (`arXiv:2312.15096`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Optimal In-Place Compaction of Sliding Cubes* by Irina Kostitsyna, Tim Ophelders, Irene Parada, Tom Peters, Willem Sonke, and Bettina Speckmann (`arXiv:2312.15096`).

## Overview and Formalization Scope

This formalization verifies **all ten sound structural lemmas and corollaries** (Lemmas 1, 2, 3, 5, 6, 8, 10 and Corollaries 4, 7, 9), **explicit valid move sequences for local operations (a)–(e)**, the **short and linear-time safe pillar shove constructions** (`main.tex:313-342`), the **worst-case optimality lower bound** (`main.tex:595-599`), and **sharp repairs** for the unlocking potential (`main.tex:573`) and Operation (h) (`main.tex:517-519`), entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

During formalization, two key lemmas required for the paper's main compaction algorithm — **Lemma 11** (`lem:pillar_surrounded`, `main.tex:506-514`) and **Lemma 12** (`lem:j_sum_of_coords`, `main.tex:577-592`, together with its low-component size claim at `main.tex:589`) — were found to be false as stated even under all standing and local hypotheses of the paper. Both are refuted unconditionally by public `0-sorry` theorems under standard Lean axioms. Consequently, the strictly dependent downstream algorithmic termination and $O(X_\mathcal{C} + Y_\mathcal{C} + Z_\mathcal{C})$ compaction upper-bound claims (`main.tex:69`, `main.tex:112`, `main.tex:226`, `main.tex:553-560`, `main.tex:594`) are omitted rather than wrapped conditionally on refuted statements.

## Source & Attribution

- **Title**: *Optimal In-Place Compaction of Sliding Cubes*
- **Author(s)**: Irina Kostitsyna, Tim Ophelders, Irene Parada, Tom Peters, Willem Sonke, Bettina Speckmann
- **Copyright**: Copyright (c) 2023 Irina Kostitsyna, Tim Ophelders, Irene Parada, Tom Peters, Willem Sonke, and Bettina Speckmann
- **Source**: https://arxiv.org/abs/2312.15096 (`arXiv:2312.15096v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Unlocking moves and the potential function (`main.tex:573`, `arXiv:2312.15096`, repaired).**
   When a locked pillar $P$ with $z_t \ge 2$ is unlocked by sliding its head horizontally in the $+y$ direction before lowering it in $z$, the paper's potential $\Pi_c = w_c (c_x + 2 c_y + 4 c_z)$ can remain unchanged rather than strictly decreasing. `Papers.arxiv_2312_15096.counterexample_unlock_potential_unchanged` exhibits a concrete 3-cube valid configuration where Operation (d) on a locked pillar takes 2 moves, lowers $Z_\mathcal{C}$ by $1$, and leaves `configPotential` unchanged (`configPotential C' = configPotential C`). Replacing the linear coefficients $(1, 2, 4)$ by $(1, 3, 9)$ yields the linearly equivalent repaired potential `repairedConfigPotential` ($\tilde\Pi_c = w_c (c_x + 3 c_y + 9 c_z)$), which strictly decreases on every local operation (a)–(d) (`operationA_move`–`operationD_move`), Operation (e) (`operationE_move`), pillar shove (`pillar_shove_reachable`), and repaired Operation (h) (`operationH_repaired_move`).

2. **Target-cell condition in Operation (h) (`enum:pillar_i`, `main.tex:517-519`, `arXiv:2312.15096`, repaired).**
   Operation (h) specifies choosing an empty cell $e = (e_x, e_y, 0)$ in the bounding box satisfying the disjunctive condition $e_x < x \lor e_y < y$ maximizing $(e_y, e_x)$ lexicographically. When $y = 0$, the disjunction allows $e_y > 0$ as long as $e_x < x$. `Papers.arxiv_2312_15096.counterexample_operationH_literal_increases_potential` constructs an 83-cube valid configuration `opHStrictCounterexample` admitting none of operations (a)–(g) (under either `configPotential` or `repairedConfigPotential`) in which $P = \langle 5, 0, 1, 1 \rangle$ is the clearing pillar of a clear low component $L$ with full clearing neighborhood $N \subseteq \mathcal{C}$, yet the unique maximizing cell $e$ with $e_x < 5 \lor e_y < 0$ is $e = (4, 9, 0)$, which strictly increases both `configPotential` and `repairedConfigPotential`. Restricting $e$ to the conjunctive rectangle $[0, x] \times [0, y] \setminus \{(x, y)\}$ under $(0, 0, 0) \in \mathcal{C}$ and $N \subseteq \mathcal{C}$ (from which non-cutness of $(x, y, 0)$ follows automatically via `isConnected_erase_of_clearingNeighborhood`) yields a valid safe move sequence of exact length $(x - e_x) + (y - e_y)$ reducing both potentials by at least the number of moves (`Papers.arxiv_2312_15096.operationH_repaired_move`, witnessed minimally on the 7-cube `opHCounterexample`).

3. **Minor index ordering in the prose proof of Lemma 8 (`main.tex:442`, `arXiv:2312.15096`).**
   The proof text of Lemma 8 writes a coordinate decrement along $x$ and $y$ in a slightly transposed order; the statement of Lemma 8 itself holds without modification and is proved in full in `Papers.arxiv_2312_15096.lemma_high_component_finished`.

4. **Irreparable obstruction to Lemma 11 (`lem:pillar_surrounded`, `main.tex:506-514`, `arXiv:2312.15096`, refuted).**
   Lemma 11 claimed that whenever no operations (a)–(g) apply, the clearing neighborhood $N$ of a clearing pillar $P$ of a clear low component $L$ is either completely full or completely empty. Its proof (`main.tex:509-514`) claims that when $N$ contains both an occupied cell and an empty cell, the cube $(x, y, 2)$ of the clearing pillar $P$ itself can perform a potential-reducing move of type (f). However, $P$ need not contain $(x, y, 2)$ (it can have height $1$), and even when $(x, y, 2)$ or cubes in $N \cap \mathcal{C}$ exist, cubes adjacent to $P$ can be articulation points of $\mathcal{C}$. On the 12-cube path `Papers.arxiv_2312_15096.counterexample12`, no operations (a)–(g) apply under any potential function (for (f)) or under either the paper's potential $\Pi_\mathcal{C}$ or the repaired potential $\tilde\Pi_\mathcal{C}$ (for (g)), yet under all standing and local hypotheses the clearing pillar $P = \langle 2, 1, 1, 1 \rangle$ (height $1$, so $(2, 1, 2) \notin \mathcal{C}$) of the clear low component $L$ has both an occupied cell and an empty cell in $N$ (`Papers.arxiv_2312_15096.disproof_lemma_pillar_surrounded`). Moreover, for any clearing pillar of height 1, $N \cap \mathcal{C}$ is always nonempty (`Papers.arxiv_2312_15096.height_one_clearing_pillar_neighborhood_nonempty`), which rules out the empty-$N$ case for height-1 clearing pillars (`main.tex:548`, Fig. 7 right).

5. **Irreparable obstruction to Lemma 12 (`lem:j_sum_of_coords`, `main.tex:577-592`, `arXiv:2312.15096`, refuted).**
   Lemma 12 claimed that Operation (i) (`enum:pillar_j`, `main.tex:521`) is safe, relying on the assertion at `main.tex:589` that a clear low component $L$ that does not reach the origin has size $|L| = O(c_x + c_y)$, where $c = (c_x, c_y, c_z)$ is the head of its clearing pillar $P$. In fact, $L$ can extend arbitrarily far in the $+x$ direction away from the origin without increasing $(c_x, c_y, c_z)$ and without admitting any local move (a)–(g). For every $M \ge 6$, `Papers.arxiv_2312_15096.counterexampleFamily` (`counterexampleFamily M`) is a simple path of $13 + M$ cubes satisfying all standing and local hypotheses (including clearing-pillar height $\ge 4$ and empty clearing neighborhood $N$) whose clearing pillar $P = \langle 2, 0, 1, 4 \rangle$ has fixed coordinates $(2, 0, 4)$, height $4$, and empty clearing neighborhood $N$, while $|L| = M - 1$ (`Papers.arxiv_2312_15096.disproof_low_component_size_bound`). Because every cube of $L$ except its far endpoint $(M, 0, 0)$ is a cut cube of $\mathcal{C}$, any origin-preserving move sequence implementing `shove C P 2 1` must peel back the tail from $(M, 0, 0)$ and therefore requires at least $(M - 4) / 2$ moves, whereas the potential drop of `shove C P 2 1` (for both potentials $\Pi_\mathcal{C}$ and $\tilde\Pi_\mathcal{C}$) is bounded by a constant independent of $M$ (`Papers.arxiv_2312_15096.disproof_lemma_j_sum_of_coords`).

6. **Downstream results not formalized.**
   Because Lemma 11 (`lem:pillar_surrounded`) and Lemma 12 (`lem:j_sum_of_coords`) are refuted as stated, strictly dependent downstream results are not formalized and no conditional wrappers assuming Lemma 11 or Lemma 12 are declared: the universal existence of a safe move sequence for every unfinished configuration (`main.tex:226`), termination of the full 3D-then-2D compaction algorithm into a finished configuration (`main.tex:553-560`), and the resulting $O(\Pi_\mathcal{C}) = O(X_\mathcal{C} + Y_\mathcal{C} + Z_\mathcal{C})$ worst-case upper bound on compaction moves (`main.tex:69`, `main.tex:112`, `main.tex:594`).

## Declaration Map

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2312_15096.*`) | Status |
| :--- | :--- | :--- |
| Operations (a)–(d) (`main.tex:251-294`) | `operationA_move`, `operationB_move`, `operationC_move`, `operationD_move` (`LocalMoves.lean`) | Proved (with repaired potential note) |
| Unlocking potential claim (`main.tex:573`) | `counterexample_unlock_potential_unchanged` (`LocalMoves.lean`), `repairedConfigPotential` (`Defs.lean`) | Counterexample + sharp repair |
| **Lemma 1** (`lem:moves-a-d`, `main.tex:295-297`) | `lemma_moves_a_d` (`LocalReduction.lean`) | Proved |
| Pillar shove & Operation (e) (`main.tex:313-342`) | `pillar_shove_short_reachable` (`PillarShoveShort.lean`), `pillar_shove_reachable`, `operationE_move` (`PillarShove.lean`) | Proved |
| **Lemma 2** (`main.tex:344-346`) | `lemma_no_higher_adj_pillar` (`LocalReduction.lean`) | Proved |
| **Lemma 3** (`lem:single_pillar_component`, `main.tex:366-368`) | `lemma_single_pillar_component` (`LocalReduction.lean`) | Proved |
| **Corollary 4** (`main.tex:379-381`) | `corollary_at_most_one_single_pillar_component` (`LocalReduction.lean`) | Proved |
| **Lemma 5** (`lem:common_non_cut`, `main.tex:397-400`) | `lemma_common_non_cut` (`GraphHelpers.lean`) | Proved |
| **Lemma 6** (`main.tex:413-415`) | `lemma_high_component_pillar_non_cut` (`LowHighComponents.lean`) | Proved |
| **Corollary 7** (`col:z=0`, `main.tex:426-428`) | `corollary_high_component_pillar_starts_at_zero` (`LowHighComponents.lean`) | Proved |
| **Lemma 8** (`main.tex:430-432`) | `lemma_high_component_finished` (`LowHighComponents.lean`) | Proved |
| **Corollary 9** (`main.tex:444-446`) | `corollary_high_component_finished_contains_origin_up`, `corollary_at_most_one_finished_high_component` (`LowHighComponents.lean`) | Proved |
| **Lemma 10** (`lem:clear_low_component`, `main.tex:469-471`) | `lemma_clear_low_component`, `exists_clear_low_of_two_le_maxDist` (`LowHighComponents.lean`) | Proved |
| **Lemma 11** (`lem:pillar_surrounded`, `main.tex:506-514`) | `disproof_lemma_pillar_surrounded`, `height_one_clearing_pillar_neighborhood_nonempty` (`Refutations.lean`) | Refuted |
| Operation (h) (`enum:pillar_i`, `main.tex:517-519`) | `counterexample_operationH_literal_increases_potential` (`OperationH.lean`), `isConnected_erase_of_clearingNeighborhood`, `operationH_repaired_move` (`Refutations.lean`) | Counterexample + sharp repair |
| **Lemma 12** (`lem:j_sum_of_coords`, `main.tex:577-592`) & `main.tex:589` | `disproof_lemma_j_sum_of_coords`, `disproof_low_component_size_bound` (`RefuteLemma12.lean`) | Refuted |
| Compaction upper bound (`main.tex:69, 112, 226, 553-560, 594`) | *(not formalized — depends on refuted Lemmas 11 and 12)* | Downstream of refuted Lemmas 11–12 |
| Worst-case optimality lower bound (`main.tex:595-599`) | `lower_bound_compaction_moves`, `exists_lower_bound_config` (`BoundsAndWitnesses.lean`) | Proved |
| Non-vacuity witnesses | `witness_lemma_moves_a_d_and_no_higher`, `witness_operations_a_to_d`, `witness_pillar_shove`, `witness_operationE_move`, `witness_lemma_common_non_cut`, `witness_high_component_theorems`, `witness_lemma_clear_low_component`, `witness_operationH_repaired_move` (`BoundsAndWitnesses.lean`) | Proved |

## Module Structure

- `Papers/arxiv_2312_15096/Defs.lean` — core model definitions, potentials, operations, and low-high graph.
- `Papers/arxiv_2312_15096/GraphHelpers.lean` — graph connectivity, pillar-graph lemmas, and Lemma 5.
- `Papers/arxiv_2312_15096/LocalReduction.lean` — Lemmas 1–3 and Corollary 4.
- `Papers/arxiv_2312_15096/LocalMoves.lean` — explicit move sequences for operations (a)–(d) and unlocking potential witness.
- `Papers/arxiv_2312_15096/PillarShoveShort.lean` — `shove` algebra, column-sliding macros, and quadratic single-side shove.
- `Papers/arxiv_2312_15096/PillarShove.lean` — linear-time safe caterpillar pillar shove and Operation (e) move sequence.
- `Papers/arxiv_2312_15096/LowHighComponents.lean` — Lemmas 6, 8, 10 and Corollaries 7, 9.
- `Papers/arxiv_2312_15096/OperationH.lean` — path-cut helpers and 83-cube strict Operation (h) counterexample.
- `Papers/arxiv_2312_15096/Refutations.lean` — sharp Operation (h) repair, height-1 obstruction, and Lemma 11 disproof (re-exporting `OperationH.lean`).
- `Papers/arxiv_2312_15096/RefuteLemma12.lean` — low-component size bound and Lemma 12 disproofs.
- `Papers/arxiv_2312_15096/BoundsAndWitnesses.lean` — worst-case optimality lower bound and non-vacuity witnesses.
