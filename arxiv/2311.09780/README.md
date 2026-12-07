# Model Checking for Closed-Loop Robot Reactive Planning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Model Checking for Closed-Loop Robot Reactive Planning* by Christopher
Chandler, Bernd Porr, Alice Miller, and Giulia Lafratta, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Model Checking for Closed-Loop Robot Reactive Planning*
- **Author(s)**: Christopher Chandler, Bernd Porr, Alice Miller, Giulia Lafratta
- **Copyright**: Copyright © 2023 Christopher Chandler, Bernd Porr, Alice Miller, Giulia Lafratta
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.09780 (`arXiv:2311.09780v1`); DOI:
  https://doi.org/10.4204/EPTCS.395.6; EPTCS 395, 2023, pp. 77-94
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, regular-safety specifications, product
automaton reductions, point-cloud abstraction update rules, forward depth-first search (f-DFS)
synthesis, and discrete cul-de-sac comparison results in `main.tex`
(`arXiv:2311.09780`), all proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) without external axiom pillars or unproven hypotheses.

Two boundaries of the staged source are explicitly documented:

1. **Transition-system reconstruction from text and captions**: The external PDF figure files
   (`figs/concept.pdf`, `figs/overview.pdf`, `figs/abstract.pdf`, `figs/states.pdf`,
   `figs/sets.pdf`, `figs/culdesacB.pdf`, `figs/culdesacC.pdf`) are not included in the staged
   source tarball. Accordingly, the 15-state reasoning tree `taskDrivenSucc` (and its symmetric
   right-turnaround extension `taskDrivenSymmSucc` adding `s2 --TR--> s13`) is reconstructed directly
   from the text, equations, state partitions ($S_{\mathrm{left}}$, $S_{\mathrm{right}}$), and
   figure captions in `main.tex`.
2. **Empirical hardware and timing remarks**: Physical robot hardware descriptions, C++ threading
   implementation details, Raspberry Pi timing measurements (9.22 ms and 10.87 ms), and physical
   Box2D benchmark commentary in Sections 3–5 are empirical engineering observations outside the
   formal mathematical claims and are not modeled as formal theorems.

## Module Overview & Source Correspondence

| Source (`main.tex`) | Module | Formalized Content |
|:--- |:--- |:--- |
| Section 2, `\label{sect:model}` | `Papers.arxiv_2311_09780.Defs` | `PlannerParams`, `ControlTask`, `RobotProp`, `horizonStates`, `leftStates`, `rightStates`, `fixedStates`, `taskDrivenSucc`, `taskDrivenTSOfSafe`, determinism (`taskDrivenTSOfSafe_trans_deterministic`), `extractPlan`, `taskDrivenSymmSucc`, `taskDrivenSymmTSOfSafe`. |
| Section 2.2, Eqs. (3)–(9) | `Papers.arxiv_2311_09780.PointCloud` | `longOffset`, `shiftPoint`, `reflectXAxis`, `reflectYAxis`, `forwardSimX`, one-step lateral sets `leftLateralSet` ($o_1$) and `rightLateralSet` ($o_2$), nearest lateral disturbances $D^+_y, D^-_y$ and offsets $\Delta^+_y, \Delta^-_y$, three-step bands `posFrontSet` ($o_3$), `negFrontSet` ($o_4$), `posBackSet` ($o_5$), `negBackSet` ($o_6$), mutual disjointness, and reflection symmetry. |
| Section 2.2, `\label{sect:results}` | `Papers.arxiv_2311_09780.HorizonUpdate` | `safeHorizonStates`, exact one-/two-/three-step regime characterizations (`mem_safeHorizonStates_iff`, `safeHorizonStates_subset_horizon`, `safeHorizonStates_eq_empty_iff`), reflection equivariance theorems, and cul-de-sac non-vacuity witnesses (`safeHorizonStates_empty_cloud`, `safeHorizonStates_boxedIn_witness`, `safeHorizonStates_threeStep_witness`, `safeHorizonStates_left_empty_witness`, `safeHorizonStates_right_empty_witness`, `safeHorizonStates_blocked_threeStep_empty_witness`). |
| Sections 2.1.1, 2.1.3, 3, 4, Eqs. (1)–(2) | `Papers.arxiv_2311_09780.ModelChecking` | `robotInvariant`, `robotSafety`, `robotSolutionProp`, `robotInvariantNFA`, `robotFirstViolationNFA`, `taskDrivenProdNFA`, `taskDrivenFirstProdNFA`, trace/reachability reductions (`disjoint_tracesFin_taskDrivenTS_iff`, `reachable_taskDrivenFirstProdNFA_accept_iff`, `reachable_taskDrivenProdNFA_accept_iff`), computable f-DFS planner `runModelChecker` with completeness (`runModelChecker_eq_none_iff_safeHorizonStates`), soundness (`runModelChecker_sound`), and reflection invariance (`runModelChecker_reflectXAxis_isSome_iff`), closed-loop trigger `disturbanceWithinSafeZone` (`longOffset_eq_zero_of_disturbanceWithinSafeZone`), one-step baseline `runOneStepModelChecker`, and cul-de-sac comparisons (`comparison1_threeStep_culDeSac`, `comparison2_boxedIn_culDeSac`, `blocked_threeStep_no_plan`). |
| Umbrella export | `Papers.arxiv_2311_09780` | Re-exports `Defs`, `PointCloud`, `HorizonUpdate`, and `ModelChecking`. |
