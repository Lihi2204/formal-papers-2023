# From Bit-Parallelism to Quantum String Matching for Labelled Graphs

Lean 4 (`v4.36.0`) formalization of Massimo Equi, Arianne Meijer - van de Griend, and Veli
Mäkinen, *From Bit-Parallelism to Quantum String Matching for Labelled Graphs* (`arXiv:2302.02848`),
built on `Mathlib` and `CslibFrontier` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *From Bit-Parallelism to Quantum String Matching for Labelled Graphs*
- **Author(s)**: Massimo Equi, Arianne Meijer - van de Griend, Veli Mäkinen
- **Copyright**: \Copyright{Massimo Equi, Arianne Meijer - van de Griend and Veli M\"akinen}
- **Source**: https://arxiv.org/abs/2302.02848 (`arXiv:2302.02848`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

All sound definitions, reversible state-preparation circuits, loop invariants, classical Shift-And
algorithms, power-of-two reductions, and space/preparation-time bounds of `arXiv:2302.02848` are
proved under standard Lean axioms: Problem 1 (SMLG), classical Shift-And for plain text and level
DAGs (§5.2), Algorithm 1's state-preparation circuit and Lemma 1 (`lemma:PlainTextInvariant`),
Algorithm 2 and Appendix B's reversible Word-QRAM state-preparation circuit, Lemma 2
(`lemma:forinvariant-Vi`), Lemma 3 (`lemma:forinvariant-Ri`), Appendix A's plain-text,
padded-QRAM, and classical `$`-padding reductions, and Theorem 3's `O(|E| + |V|)` space and
single-pass state-preparation time bounds.

By contrast, the paper's headline claims that a single pass of state preparation followed by a
post-preparation Grover search achieves probability `> 1 - (7/8)^c` in additive time
`O(c (|P| + √|T|))` (Theorem 1, `main.tex:185–187`) or `O(|E| + |V| + √|P|)` (Theorem 2,
`main.tex:513–516`; Theorem 3, `main.tex:524–526`) are mathematically false as stated. We prove
explicit, axiom-free counterexamples and universal post-preparation indistinguishability
impossibility bounds (both one-sided and two-sided) refuting the claimed single-pass additive
architectures, and we prove repaired versions of Theorems 1, 2, and 3 replacing post-preparation
Grover with genuine Brassard–Høyer–Mosca–Tapp amplitude amplification and BBHT random iteration
counts (`O(c · |P| · √|T|)` and `O(c · (|E| + |V|) · √|P|)`).

## Axioms

- **Lean core axioms**: `propext`, `Classical.choice`, `Quot.sound` (standard Lean axioms).

## Refuted Key Results

- **Theorem 1** (`main.tex:185–187`, `arXiv:2302.02848`): refuted by `Papers.arxiv_2302_02848.theorem_plainText_naiveGrover_refutation` (decoupled `I`-only Grover gives `p = 1/32`), `Papers.arxiv_2302_02848.theorem_plainText_singlePass_refutation` (universal one-sided single-pass impossibility `p ≤ 1/16`), `Papers.arxiv_2302_02848.theorem_plainText_singlePass_twoSided_refutation` (universal two-sided `c = 6` impossibility on `2^18`), and `Papers.arxiv_2302_02848.theorem_plainText_bbbv_query_lower_bound` (BBBV query lower bound via `Cslib.Quantum.card_sub_two_le`); repaired multiplicative `O(c · |P| · √|T|)` theorems are proved in `Papers.arxiv_2302_02848.theorem_plainText_repaired_no_match`, `Papers.arxiv_2302_02848.theorem_plainText_repaired_has_match`, and `Papers.arxiv_2302_02848.theorem_plainText_repaired_time_bound`.
- **Theorem 2 (`theorem:QuantumSMLGCorrectness`)** (`main.tex:513–516`, `arXiv:2302.02848`) and **Theorem 3 (additive time bound)** (`main.tex:524–526`, `arXiv:2302.02848`): refuted by `Papers.arxiv_2302_02848.theorem_quantumSMLG_naiveGrover_refutation` (decoupled `J`-only Grover gives `p = 1/32`), `Papers.arxiv_2302_02848.theorem_quantumSMLG_singlePass_refutation` (universal one-sided single-pass impossibility `p ≤ 1/16`), `Papers.arxiv_2302_02848.theorem_quantumSMLG_singlePass_twoSided_refutation` (universal two-sided `c = 6` impossibility on `2^18`), and `Papers.arxiv_2302_02848.theorem_quantumSMLG_uniformGuess_refutation` (uniform solution-count guess `< 1/8` at `N = 1024, M = 1`); repaired multiplicative `O(c · (|E| + |V|) · √|P|)` theorems are proved in `Papers.arxiv_2302_02848.theorem_quantumSMLG_repaired_no_match`, `Papers.arxiv_2302_02848.theorem_quantumSMLG_repaired_has_match`, and `Papers.arxiv_2302_02848.theorem_quantumSMLG_repairedTimeComplexity`.

Downstream results not formalized (depend on refuted Theorem 1, Theorem 2, and Theorem 3 additive time claims): the claimed additive `O(c (|P| + √|T|))` and `O(|E| + |V| + √|P|)` combined correctness-and-time guarantees as stated in `main.tex:185–187`, `main.tex:513–516`, and `main.tex:524–526`. All sound upstream lemmas, state-preparation circuits, space bounds, and repaired multiplicative-time theorems are formalized and proved under standard Lean axioms.

## Formalization Notes

1. **Single-pass state preparation vs. amplitude amplification (`main.tex:185–187, 347, 513–533`,
   `arXiv:2302.02848`)**: Both Algorithm 1 and Algorithm 2 prepare an entangled superposition
   `(1 / √N) ∑_j |j⟩ |w(j)⟩ |flag_j⟩` in a single pass (`O(|P|)` resp. `O(|E| + |V|)`) and then
   apply Grover's search using `flag_j` as the oracle without reflecting about the prepared state.
   Because the index register `j` is entangled with the ancilla workspace `|w(j)⟩ |flag_j⟩`, a
   diffusion operator acting only on the index register preserves the `flag = 1` subspace and yields
   zero amplification (`theorem_plainText_naiveGrover_refutation`,
   `theorem_quantumSMLG_naiveGrover_refutation`). More generally, on pairs of instances whose
   single-pass prepared states agree on `N - 1` of the `N` branches (squared Hilbert-space distance
   `2 / N`), no instance-independent post-preparation unitary can distinguish them with constant
   advantage (`theorem_plainText_singlePass_refutation`,
   `theorem_plainText_singlePass_twoSided_refutation`,
   `theorem_quantumSMLG_singlePass_refutation`,
   `theorem_quantumSMLG_singlePass_twoSided_refutation`). Replacing post-preparation Grover by
   genuine Brassard–Høyer–Mosca–Tapp amplitude amplification (`U_prep S_0 U_prep† S_flag`) with
   BBHT random iteration counts restores the `> 1 - (7/8)^c` probability bound at multiplicative
   cost `O(c · |P| · √|T|)` and `O(c · (|E| + |V|) · √|P|)`.
2. **Uniform solution-count guess vs. BBHT random iteration count (`main.tex:242, 388–389, 640`,
   `arXiv:2302.02848`)**: The pseudocode of Algorithms 1 and 2 samples a solution-count guess
   `K` uniformly from `[0, N]` and runs `⌊(π/4) √(N/K)⌋` iterations, whereas Appendix C
   (`main.tex:640`) relies on the BBHT random-iteration-count procedure (`k` uniform in
   `{0, ..., ⌊√N⌋}`). Sampling `K` uniformly biases the iteration count toward `O(1)`, yielding
   single-trial success probability `< 1/8` for every `N ≥ 1024, M = 1`
   (`uniformSolutionGuessProb_lt_one_eighth`, `theorem_quantumSMLG_uniformGuess_refutation`).
   The repaired theorems use the Appendix C BBHT sampling procedure bridged to
   `Cslib.Quantum.randomGrover_search`.
3. **Prose level-DAG condition vs. graded layered DAG (`main.tex:110, 285`, `arXiv:2302.02848`)**:
   The prose defines a level DAG by requiring every path between any two vertices `v` and `w` to
   have the same length. As witnessed by the 5-vertex DAG `unbalancedEqualPathDigraph`
   (`not_exists_layeredDigraph_of_equalPathLengths`), that pairwise condition does not imply the
   existence of a global layer grading `layer : V → ℕ` with `layer v = layer u + 1` on every edge,
   which Algorithm 2 requires for its level partition `L_0, ..., L_{L-1}`. We formalize level DAGs
   using `Cslib.LayeredDigraph` via `IndexedLevelDAG`.
4. **Plain-text cyclic boundary wrap-around (`main.tex:170–173, 214–238`, `arXiv:2302.02848`)**:
   Incrementing register `I` modulo `|T|` in Algorithm 1 causes branches starting at `i > |T| - |P|`
   to wrap around to index `0` and detect cyclic occurrences
   (`plainText_wraparound_counterexample`). Lemma 1 holds exactly for cyclic matching
   (`lemma_plainTextInvariant`) and matches non-cyclic occurrences on indices `i + j < n`
   (`lemma_plainTextInvariant_noncyclic`); appending `|P| - 1` sentinel symbols removes wrap-around
   matches (`plainText_padded_exact_iff`).
5. **Minor pseudocode details**: In Algorithm 1, line 238 writes `i ⊕ 1` for modular increment
   `i + 1 mod n` and line 243 writes `R_{n-1}` for the final qubit `A_{m-1}`. In Algorithm 2,
   `main.tex:305` writes `2^{|P|}` where the pattern-index modulus is `N_sup` (`|P|` or `2^x`),
   `OperationOne` (`main.tex:408`) contains an extra `For |L_l| times` wrapper around the already
   per-node middle loop, and Lemma 2 (`main.tex:467`) writes `t = |L_0| + x - 1` for the current
   topological index `levelPrefixCount G l + x`. All circuits and invariants are formalized with
   the mathematically consistent indexing used in the proofs.

## Module Structure & Theorem Map

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2302_02848.*`) | Notes |
|---|---|---|
| Problem 1: SMLG (`133–136`) | `LabeledDigraph`, `HasGraphMatch`, `HasGraphMatchEndingAt` (`Defs.lean`) | Built on `Mathlib.Combinatorics.Digraph` |
| Level DAG (`110, 285, 305`) | `IndexedLevelDAG`, `not_exists_layeredDigraph_of_equalPathLengths` (`Defs.lean`) | Extends `Cslib.LayeredDigraph` |
| Classical Shift-And (§5.2, `264–282`) | `classicalShiftAndText_correct`, `classicalShiftAndDAG_correct` (`Defs.lean`) | Plain text and level DAGs |
| Amplitude amplification & BBHT (App. C, `635–652`) | `measureProb_ampAmpRun`, `bbhtSingleTrialProb_ge_quarter_of_exists`, `bbhtRepeatedProb_gt_one_sub_seven_eighths_pow` (`AmplitudeAmplification.lean`) | Bridges to `Cslib.Quantum.grover` & `randomGrover_search` |
| Algorithm 1 & Lemma 1 (`170–180, 192–248`) | `ptLoopUnitary`, `lemma_plainTextInvariant`, `lemma_plainTextInvariant_noncyclic`, `plainText_wraparound_counterexample`, `plainText_padded_exact_iff` (`PlainText.lean`) | Exact 11-op reversible iteration |
| Appendix A plain-text reduction (`540–541`) | `plainText_powerOfTwo_reduction` (`PlainText.lean`) | `$`-padding to `2^x` |
| Theorem 1 refutations & repair (`185–190`) | `theorem_plainText_naiveGrover_refutation`, `theorem_plainText_singlePass_refutation`, `theorem_plainText_singlePass_twoSided_refutation`, `theorem_plainText_bbbv_query_lower_bound`, `theorem_plainText_repaired_*` (`PlainText.lean`) | Refuted additive claim; proved `O(c · |P| · √|T|)` repair |
| Algorithm 2 & App. B (`350–458, 548–632`) | `SMLGConfig`, `smlgSourceNodesInit`, `smlgOperationOne`–`Three`, `smlgIncreaseI`, `smlgIncreaseJ`, `smlgPrepUnitary`, `smlgPrepState` (`LevelDAG.lean`) | Exact reversible Word-QRAM circuit |
| Lemma 2: Invariant 1 (`465–496`) | `lemma_forinvariant_Vi` (`LevelDAG.lean`) | Holds before `OperationThree` |
| Lemma 3: Invariant 2 (`499–510`) | `lemma_forinvariant_Ri`, `smlg_final_flag_iff_hasMatch` (`LevelDAG.lean`) | Both directions `↔` |
| Appendix A level-DAG reductions (`543–546`) | `smlg_paddedQRAM_correctness` (`LevelDAG.lean`), `smlg_dollarPadding_reduction`, `card_dollarPadLabeled` (`MainResults.lean`) | Both padded-QRAM and `$`-padding |
| Theorem 2 refutations & repair (`513–521`) | `theorem_quantumSMLG_naiveGrover_refutation`, `theorem_quantumSMLG_singlePass_refutation`, `theorem_quantumSMLG_singlePass_twoSided_refutation`, `theorem_quantumSMLG_uniformGuess_refutation`, `theorem_quantumSMLG_repaired_no_match`, `theorem_quantumSMLG_repaired_has_match` (`MainResults.lean`) | Refuted single-pass claim; proved BBHT repair |
| Theorem 3 complexity (`524–533`) | `theorem_quantumSMLG_spaceComplexity`, `theorem_quantumSMLG_prepTimeComplexity`, `theorem_quantumSMLG_prepTimeComplexity_nonemptyLevels`, `theorem_quantumSMLG_repairedTimeComplexity` (`MainResults.lean`) | `O(|E| + |V|)` space & prep; `O(c · (|E| + |V|) · √|P|)` repaired time |
| Joint non-vacuity witnesses | `plainText_nonvacuity` (`PlainText.lean`), `smlg_nonvacuity` (`MainResults.lean`) | Concrete multi-branch 5-vertex, 3-level DAG over `Fin 3` |

## Upstream Reuse

- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`)
- `CslibFrontier.Foundations.Combinatorics.Digraph.Layered` (`Cslib.LayeredDigraph`, `Cslib.LayeredDigraph.Path.layer_end`)
- `CslibFrontier.Foundations.Quantum.Measurement` (`Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`)
- `CslibFrontier.Computability.QueryComplexity.Quantum.Search` (`Cslib.Quantum.State`, `phaseOracle`, `run`, `regProb`, `card_sub_two_le`)
- `CslibFrontier.Computability.QueryComplexity.Quantum.Grover` (`Cslib.Quantum.grover`, `uniform`, `diffusion`, `searchAngle`, `run_grover_of_weight`)
- `CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch` (`Cslib.Quantum.randomGrover`, `sum_regProb_run_grover`, `randomGrover_search`)
