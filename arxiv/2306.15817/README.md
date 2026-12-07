# Randomized vs. Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Huacheng Yu and Wei Zhan, *"Randomized vs. Deterministic Separation in
Time-Space Tradeoffs of Multi-Output Functions"* (`arXiv:2306.15817v1`, 2023), verified with zero
`sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Randomized vs. Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions*
- **Author(s)**: Huacheng Yu, Wei Zhan
- **Copyright**: Copyright © 2023 Huacheng Yu, Wei Zhan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.15817 (`arXiv:2306.15817v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results and Module Structure

All paper declarations reside in `namespace Papers.arxiv_2306_15817` and are re-exported by
`Papers/arxiv_2306_15817.lean`. Reusable textbook foundations reside in `PaperLib` under
`namespace PaperLib`:

- `PaperLib/Computability/Circuit/LayeredBranchingProgram.lean`: deterministic, randomized,
  oblivious, and one-way-randomness layered multi-output and terminal/decision branching programs,
  Borodin–Cook stage decomposition, Yao's averaging principle, and compilation of finite-state
  adaptive query machines.
- `PaperLib/Combinatorics/SimpleGraph/ParvareshVardyExpander.lean`: bipartite `(k, a)`-vertex
  expanders, Hall matchings, lexicographically smallest matchings and their partial inverses, and
  the explicit Parvaresh–Vardy / Guruswami–Umans–Vadhan `(k, 1)`-expander family over binary
  extension fields with `|Γ_{α, n, k}| = Õ(n)` and `m = Õ(k^(1 + α))`.

This formalization also reuses upstream streaming and algebraic primitives from `Cslib` and
`CslibFrontier`, including `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Streaming.Algorithm`
(with `SpaceLE` and `spaceLE_of_card_le`), and the Schwartz–Zippel polynomial zero bound
`MvPolynomial.card_filter_eval_eq_zero_mul_card_le`.

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Definition 1 (`(n, p)`-NOE) & NOE (`114-120`, `128`) | `Defs.lean` | `npNonOccurringElements`, `nonOccurringElements`, `AllCountsMultipleOf`, `AllCountsZeroOrGe` |
| Open Problem `⋆` (`135-137`) | `Defs.lean` | `ResolvesDecisionTimeSpaceOpenProblem` |
| Coordinate-decision to multi-output (`259`) | `Defs.lean` | `exists_multiOutput_of_coord_decision` |
| Definitions 2 & 3 (`2-PC`) & adaptive upper bound (`142-145`, `264-268`) | `Defs.lean` | `twoStepPointerChasing`, `exists_det_adaptive_twoStepPointerChasing` |
| Definitions 4 & 5 (`(k, a)`-expander, `(α, n, k)`-ExpanderMatching, `276-288`) | `Defs.lean` | `IsBipartiteExpander`, `expanderMatching`, `ComputesExpanderMatching` |
| Definitions 6 & 7 (`ED`, `SetCollision`, `330-340`) | `Defs.lean` | `elementDistinctness`, `setCollision`, `card_setCollision_le`, `ComputesSetCollision` |
| Definitions 8 & 9 (`LD`, `k`-ListCollision, `n`-Collision, `406-422`) | `Defs.lean` | `listDistinctness`, `IsKListCollisionOutput`, `allSelfCollisions`, `IsNCollisionOutput`, `SolvesNCollision` |
| Lemma 3.1 (`201-209`) | `PromiseSampling.lean` | `lemma_promise` |
| Lemma 3.2 (`211-225`) | `PromiseSampling.lean` | `lemma_noe` |
| Lemma 3.3 (Subsection 3.2 deterministic lower bound, `228-256`) | `DeterministicLower.lean` | `time_ge_of_det_oblivious_npNOE`, `det_oblivious_lower_bound_npNOE` |
| Theorem 1.1 (`122-128`) & prime-square separation | `Separation.lean` | `rand_oblivious_upper_bound_npNOE`, `thm_main`, `thm_main_prime_sq_separation`, `thm_main_nonvacuity` |
| Proposition 4.1 (`269-271`) | `PointerChasingCount.lean`, `PointerChasingLower.lean` | `det_avg_lower_bound_twoStepPointerChasing`, `prop_2pc` |
| Theorem 4.2 (GUV expander, `280-282`) | `PointerChasing.lean` | `thm_guv` |
| Theorem 4.3 (Algorithm 1, `290-324`) | `PointerChasing.lean` | `exists_oblivious_twoPC_of_expanderMatching`, `thm_2pc`, `thm_2pc_separation_barrier`, `thm_2pc_nonvacuity` |
| Algorithms 2 & 3 & `k`-ListCollision (`348-400`, `422`) | `ListCollision.lean`, `ParallelCollisionDefs.lean`, `ParallelCollision.lean`, `Collision.lean` | `alg3Machine`, `exists_alg2_dyadic_machine`, `exists_alg3_dyadic_machine`, `exists_kListCollision_machine_adaptive`, `exists_kListCollision_machine_oblivious` |
| Theorem 4.4 (`342-402`) | `Collision.lean` | `HasPolylogDetED`, `thm_ed` |
| Theorem 4.5 (`418-435`) & collision witness | `NCollision.lean` | `HasPolylogDetLD`, `thm_ld`, `thm_ed_ld_nonvacuity` |
