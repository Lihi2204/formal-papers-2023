# An Improved PTAS for Covering Targets with Mobile Sensors

Lean 4 formalization of Nonthaphat Wongwattanakij, Nattawut Phetmak, Chaiporn Jaikaeo, and
Jittat Fakcharoenphol, *An Improved PTAS for Covering Targets with Mobile Sensors*
(`arXiv:2305.03946`).

All definitions, lemmas, theorems, and counterexamples live inside
`namespace Papers.arxiv_2305_03946` and are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Improved PTAS for Covering Targets with Mobile Sensors*
- **Author(s)**: Nonthaphat Wongwattanakij, Nattawut Phetmak, Chaiporn Jaikaeo, Jittat Fakcharoenphol
- **Copyright**: Copyright © 2023 Nonthaphat Wongwattanakij, Nattawut Phetmak, Chaiporn Jaikaeo, Jittat Fakcharoenphol (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.03946 (`arXiv:2305.03946`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

In the $k$-Sink Minimum Movement Target Coverage ($k$-MMTC) problem, we are given a
nonempty finite set of $k$ base stations $P \subset \mathbb{R}^2$, a finite set of $n$ target
points $T \subset \mathbb{R}^2$, and a sensing radius $r > 0$. A feasible solution is a finite
set $S \subset \mathbb{R}^2$ of final sensor locations such that every target $t \in T$ lies
within distance $r$ of some $s \in S$, minimizing the total movement cost
$\sum_{s \in S} \min_{p \in P} \|s - p\|$.

The formalization is organized into six submodules under `Papers/arxiv_2305_03946/` and exported
by `Papers/arxiv_2305_03946.lean`:

- **`Defs.lean`**: Euclidean plane carrier (`Point2 := EuclideanSpace ℝ (Fin 2)`), `MMTCInstance`,
  `stationDist`, feasibility/optimality (`IsFeasible`, `totalCost`, `IsOptimal`), detection cycles
  and minimal subareas (`detectionCycle`, `coveredSet`, `minimalSubareas`, `subareaWeight`,
  `optimal_cost_eq_subarea_cost`), and axis-aligned squares, strips, and shifted grid cells.
- **`Subareas.lean`**: Lemma 3.1 (`card_minimalSubareas_le`, at most $28n^2$ minimal subareas)
  and the Appendix A counterexample to the unconditional $O(m^2)$ cell sensor bound
  (`counterexample_gao_sensor_bound`).
- **`GeometricLemmas.lean`**: planar rigid motions, Lemma 5.4 (`ring_sensor_bound`, $\le 24$
  sensors per geometric ring), Lemma 5.5 (`one_circle_coverage`), Lemma B.1
  (`intersect_coordinate`, `intersect_coordinate_norm_gt_two_delta`,
  `norm_gt_two_delta_of_mem_feasibleRegion`, plus `counterexample_intersect_coordinate_closest`),
  and Lemma 5.6 (`two_regions_close`).
- **`CloseSensors.lean`**: Lemma 5.7 (`additional_angles`) and Lemma 5.3 (`close_sensor_bound`,
  at most $193$ close sensors per station).
- **`SensorBounds.lean`**: Lemma 5.2 (`far_sensor_bound`, $\le 126$ far sensors in any
  $(r/\sqrt{2}) \times (r/\sqrt{2})$ square, plus `counterexample_sqrt_r_over_2_side_length`),
  Lemma 5.1 (`square_sensor_bound`, `strip_sensor_bound`), `expanded_strip_sensor_bound`, and
  repaired Lemma 3.2 (`cell_sensor_bound`, `expanded_cell_sensor_bound`).
- **`ShiftingDP.lean`**: Section 4.1 dynamic programming (`dpB`, `dpA`, `dpA_optimal`,
  `dp_transition_count_bound`, plus `counterexample_width_r_strip_separation`), Section 4.2
  shifting and Theorem 4.1 (`shifting_average_bound`, `shifting_performance_guarantee`, plus
  `counterexample_unscaled_shift`), Section 4.3 PTAS analysis (`ptas_approximation_and_complexity`),
  and the concrete joint witness (`nonvacuity_mmtc_instance`).

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2305_03946.*`) | Summary |
| :--- | :--- | :--- |
| Section 3.3.1–3.3.2 (`main.tex:268-313`) | `MMTCInstance`, `minimalSubareas`, `exists_optimal_solution`, `optimal_cost_eq_subarea_cost` | Continuous $k$-MMTC and combinatorial minimal-subarea equivalence |
| Lemma 3.1 (`lemma:subareas`, `main.tex:304-306`) | `card_minimalSubareas_le` | At most $28 n^2$ minimal subareas |
| Lemma 3.2 (`lemma:box`, `main.tex:314-316`, repaired) | `cell_sensor_bound`, `expanded_cell_sensor_bound` | At most $1134 m^2 + 193 k$ sensors in a $2mr \times 2mr$ cell |
| Appendix A (`sect:counter`, `main.tex:319-321, 798-855`) | `counterexample_gao_sensor_bound` | Arbitrary $k$ sensors required in a $2mr \times 2mr$ cell |
| Section 4.1 (`sect:dp`, `main.tex:387-450`) | `dpB`, `dpA`, `dpA_optimal`, `dp_transition_count_bound`, `counterexample_width_r_strip_separation` | Exact width-$2r$ strip DP and $m (28 n^2 + 1)^{2L}$ transition bound |
| Theorem 4.1 (`thm:perf`, `main.tex:451-512`) | `shifting_average_bound`, `shifting_performance_guarantee`, `counterexample_unscaled_shift` | $(1 + 3/m) \le (1 + 4/m)$ approximation via $(2fr, 2fr)$ shifting |
| Section 4.3 (`sect:running-time`, `main.tex:514-524`) | `ptas_approximation_and_complexity`, `nonvacuity_mmtc_instance` | Combined $(1 + \varepsilon)$ PTAS guarantee and DP complexity |
| Lemma 5.1 (`lemma:sensor-bound`, `main.tex:534-537`) | `square_sensor_bound`, `strip_sensor_bound`, `expanded_strip_sensor_bound` | $\le 126 + 193k$ per $(r/\sqrt{2})$-square; $\le 756m + 193k$ per $r \times 2mr$ strip |
| Lemma 5.2 (`lemma:far-sensor-bound`, `main.tex:542-579`) | `far_sensor_bound`, `counterexample_sqrt_r_over_2_side_length` | At most $126$ far sensors in any $(r/\sqrt{2})$-square |
| Lemma 5.3 (`lemma:close-sensor-bound`, `main.tex:582-585, 739-758`) | `close_sensor_bound`, `total_close_sensor_bound` | At most $193$ close sensors per station ($193k$ total) |
| Lemma 5.4 (`lemma:ring-sensor-bound`, `main.tex:595-611`) | `ring_sensor_bound` | At most $24$ sensors per dyadic ring $[a/2, a]$ |
| Lemma 5.5 (`lemma:one-circle-coverage`, `main.tex:625-649`) | `one_circle_coverage` | Angular coverage at radius $r + a'/2$ for $\lvert \theta \rvert \le \arccos(13/20)$ |
| Lemma 5.6 (`lemma:two-regions-close`, `main.tex:662-666, 919-1067`) | `two_regions_close` | Disconnected residual region lies within radius $r + a'/2$ |
| Lemma 5.7 (`lemma:additional-angles`, `main.tex:732-735, 1070-1083`) | `additional_angles`, `arccos_le_coveredHalfAngle` | Single-region residual and $\ge \arccos(13/20)$ additional angle |
| Lemma B.1 (`lemma:intersect-coordinate`, `main.tex:980-1014`) | `intersect_coordinate`, `intersect_coordinate_norm_gt_two_delta`, `norm_gt_two_delta_of_mem_feasibleRegion`, `counterexample_intersect_coordinate_closest` | Reflection intersection $(2a, -2y)$ and $\|q\| > 2\delta$ on $C_{t_1} \cap C_{t_2}$ |

## Formalization Notes

During formalization of `arXiv:2305.03946`, four small scaling or geometric imprecisions in the
compiled manuscript were identified, witnessed by formal counterexamples under standard Lean
axioms, and resolved with sharp repairs so that all main results hold unconditionally:

1. **Square side length $\sqrt{r/2}$ vs. $r/\sqrt{2}$ (Lemmas 5.1–5.2, `main.tex:536, 542`)**:
   The text states a square of side length $\sqrt{r/2}$ (which coincides with $r/\sqrt{2}$ when
   $r = 1$, where the diagonal is $r$). For general $r > 0$, a square of side $\sqrt{r/2}$ can
   contain arbitrarily many optimal far sensors as $r \to 0^+$, witnessed by
   `Papers.arxiv_2305_03946.counterexample_sqrt_r_over_2_side_length`. Replacing the side
   length by $r/\sqrt{2}$ restores diagonal $r$; in the proof of Lemma 5.2 (`main.tex:547, 577`),
   the movement increase across the $20$ neighboring squares is bounded by
   $\sqrt{4.25}\,r < \frac{5}{2}r$ (rather than $r$), yielding the explicit bound $126$ in
   `Papers.arxiv_2305_03946.far_sensor_bound`.

2. **Closest-point wording in Lemma B.1 (`main.tex:981-985, 988-1014`)**:
   The intersection region $R_f = C_{t_1} \cap C_{t_2}$ is printed as $C_{t_1} \cup C_{t_2}$ at
   `main.tex:981-983`, and the reflected boundary intersection $s^* = (2a, -2y)$ is described as
   the point in $R_f$ closest to $p$. While `Papers.arxiv_2305_03946.intersect_coordinate` and
   `Papers.arxiv_2305_03946.intersect_coordinate_norm_gt_two_delta` confirm that
   $s^* \in \partial C_{t_1} \cap \partial C_{t_2}$ satisfies $\|s^*\| > 2\delta$, the point
   $s^*$ need not minimize distance to $p$ in $R_f$ (for instance at $r = 1$, $a = 1/10$,
   $\delta = 1/40$, the point $(a, 0) \in R_f$ is strictly closer to $p$; see
   `Papers.arxiv_2305_03946.counterexample_intersect_coordinate_closest`). The geometric
   property actually needed for Lemma 5.6 holds for every point of $C_{t_1} \cap C_{t_2}$
   (`Papers.arxiv_2305_03946.norm_gt_two_delta_of_mem_feasibleRegion`), keeping
   `Papers.arxiv_2305_03946.two_regions_close` completely intact.

3. **Dynamic programming strip width $r$ vs. $2r$ (Section 4.1, `main.tex:394, 442`)**:
   Line 442 states that with vertical strips of width $r$, a subarea covering a target in
   $H_{i-2}$ cannot also cover a target in $H_i$. Because a detection disk of radius $r$ has
   diameter $2r$, a single sensor at $(1.5r, 0)$ covers targets at $(0.9r, 0) \in H_1$ and
   $(2.1r, 0) \in H_3$ (`Papers.arxiv_2305_03946.counterexample_width_r_strip_separation`).
   Partitioning each $2mr \times 2mr$ cell into $m$ vertical strips of width $2r$ ensures strict
   separation between $H_i$ and $H_j$ whenever $\lvert i - j \rvert \ge 2$
   (`Papers.arxiv_2305_03946.stripSubareas_disjoint_of_gap`), preserving exact DP optimality
   (`Papers.arxiv_2305_03946.dpA_optimal`) with per-strip sensor bound
   $L = 2268(m + 1) + 193k = O(m + k)$ (`Papers.arxiv_2305_03946.expanded_strip_sensor_bound`).

4. **Shifted grid offset $(2f, 2f)$ vs. $(2fr, 2fr)$ (Section 4.2 / Theorem 4.1, `main.tex:454`)**:
   Line 454 translates the bounding grid to lower-left corner $(2f, 2f)$ (coinciding with
   $(2fr, 2fr)$ when $r = 1$). For general $r > 0$ (e.g., $r = 2m$, $m \ge 5$), unscaled shifts
   can split a single optimal disk across cell boundaries in every round $0 \le f < m$, giving
   ratio exceeding $1 + 4/m$ (`Papers.arxiv_2305_03946.counterexample_unscaled_shift`). Using
   scaled shifts $(2fr, 2fr)$, each sensor disk straddles at most one vertical and one horizontal
   grid line across all $m$ rounds, yielding the sharp average bound $(1 + 3/m)\,\mathrm{OPT} \le
   (1 + 4/m)\,\mathrm{OPT}$ (`Papers.arxiv_2305_03946.shifting_performance_guarantee`).
