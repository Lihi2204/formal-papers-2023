# Quantum Graph-State Synthesis with SAT (`arXiv:2309.03593`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sebastiaan Brand, Tim Coopmans, and Alfons Laarman, *Quantum Graph-State Synthesis with SAT* (`arXiv:2309.03593v1`, 14th Pragmatics of SAT international workshop, POS 2023).

All mathematical definitions, quantum circuit correspondences, Bouchet's (1991, §4) local-complementation diameter bound (`bouchet_lc_length_bound`, proved unconditionally with no external hypothesis), the LC+VD completeness threshold (`lcvd_completeness_threshold`, `lcvd_completeness_threshold_steps`), binary comparison CNF encodings, syntactic CNF bounded model checking (BMC) soundness and completeness theorems (formalized over `Cslib.Logic.PL.CNF` clause lists rather than semantic `Prop` predicates), and the decision reduction of LC+VD graph-state synthesis to `Cslib.Complexity.SAT` (Sections 2–3 and Appendix A) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The empirical SAT-solver runtime evaluations and plots in Section 4 (Glucose 4 and Kissat experiments on random graphs and the 14-node quantum network) are computational benchmarks outside the scope of this formalization.

## Source & Attribution

- **Title**: *Quantum Graph-State Synthesis with SAT*
- **Author(s)**: Sebastiaan Brand, Tim Coopmans, Alfons Laarman
- **Venue**: 14th Pragmatics of SAT international workshop (POS 2023)
- **Copyright**: Copyright © 2023 Sebastiaan Brand, Tim Coopmans, Alfons Laarman
- **Source**: https://arxiv.org/abs/2309.03593 (`arXiv:2309.03593v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache-2.0
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2309_03593/`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Standing Hypotheses and Source Parity

- **Unconditional Bouchet bound:** Bouchet's (1991, §4) local-complementation diameter bound `M = 3(|V| - (|V| mod 2))/2` is proved unconditionally in `Papers/arxiv_2309_03593/BouchetBound.lean` (`bouchet_lc_length_bound`, with `bouchetBound_eq` establishing `bouchetBound n = 3 * (n / 2)`), without assuming an external hypothesis or custom axiom.
- **Syntactic CNF encoding:** All single-operation and global BMC transition relations (`vdCNF`, `lcCNF`, `efCNF`, `idCNF`, `rGlobalCNF`, `bmcCNF`, `bmcSAT`, `bmcLCVDSAT`) are formalized as syntactic CNF clause lists (`Cslib.Logic.PL.CNF`) in `SatEncoding.lean` and `BoundedModelChecking.lean`, with exact semantic equivalence theorems and exact clause/variable counts.
- **Non-emptiness domain hypotheses (`hn : 0 < n` / `hn : 1 ≤ n`):** The BMC soundness/completeness theorems `bmcCNF_satisfiable_iff`, `bmcSAT_mem_SAT_iff`, and `bmcLCVDSAT_mem_SAT_iff` require `hn : 0 < n` because `rangeConstraintCNF` enforces `bitsToNat y < n` on the identity transition branch (`z = 3`), which is uninhabited when `n = 0`. Likewise, `rangeConstraintCNF_length_le`, `rGlobalCNF_length_eq`, and `rGlobalCNF_length_le` assume `hn : 1 ≤ n` (at `n = 0, |D| = 0`, `m = 0` and `rangeConstraintCNF` has `3 > 3m + 1` clauses).
- **LaTeX parity verification:** Against the full `main.tex` source, `bouchetBound n = 3 * (n - n % 2) / 2 = 3 * (n / 2)` matches Section 3.2 Observation 1 verbatim; `bitWidth n dLen = Nat.clog 2 (max n dLen + 1)` matches `⌈log₂(max(|V|, |D|) + 1)⌉` in Section 3.1 verbatim; `secretSharingSource` and `secretSharingTarget` match the 6-node TikZ graphs of Example 2.1 (nodes `0, 1=C, 2=B, 3=A, 4, 5=D`); and Equations (1)–(8) and Appendix A Equations (9)–(20) are aligned as detailed below.

### Minor Source Discrepancies and Repairs

During formalization of `arXiv:2309.03593v1` (`main.tex`), five minor statement discrepancies were identified in the compiled LaTeX source. In each case, a compiling counterexample under standard Lean axioms is included in the package alongside the sharpened repair used for the main theorems:

1. **Section 3.2, Observation 2 — Exact vs. upper-bound count of vertex deletions:**
   The text states that if `G_s` (assumed without isolated vertices) transforms into `G_t` under LC+VD, then vertex deletion needs to be performed on *exactly* the `Δ` vertices isolated in `G_t`. Because deleting one vertex can simultaneously isolate a degree-1 neighbor, strictly fewer than `Δ` vertex deletions can suffice: `Papers.arxiv_2309_03593.obs2_literal_counterexample` verifies that for `G_s = K_2` (no isolated vertices) and `G_t = ⊥` (`Δ = 2`), the single deletion `[VD₀]` already yields `G_t`.
   *Repair:* Deleting all `Δ` isolated vertices of `G_t` always *suffices* (`lcvd_completeness_exact_isolated_vd`), and at most `Δ` vertex deletions are needed (`lcvd_completeness_threshold`), so the completeness threshold `M + Δ` (`lcvd_completeness_threshold_steps`) holds without assuming `G_s` has no isolated vertices.

2. **Section 3.1, Equation (8) — Off-by-one step count in BMC unrolling:**
   Equation (8) unrolls `S(x_1) ∧ ⋀_{i=1}^{d-1} R_global(x_i, x_{i+1}) ∧ T(x_d)` over `d` state vectors (`d - 1` transitions), while the following sentence states satisfiability holds iff a sequence of at most `d` operations exists. `Papers.arxiv_2309_03593.bmc_eq8_depth_counterexample` shows that for `d = 1`, `G_s = K_2`, and `G_t = ⊥`, a 1-step transformation exists while the `0`-transition formula `S(x_1) ∧ T(x_1)` is unsatisfiable.
   *Repair:* Unrolling `d` transitions across `d + 1` state vectors `x_0, …, x_d` (`bmcCNF`) yields exact equivalence with reachability in at most `d` steps (`bmcCNF_satisfiable_iff`, `bmcSAT_mem_SAT_iff`).

3. **Section 3.1, Equations (6) & (7) — 1-indexed `D` vs. 0-indexed range constraint `C`:**
   `R_EF` indexes `D` over `i ∈ {1, …, |D|}`, whereas `C = (y < |V| ∨ z = 2) ∧ (y < |D| ∨ z ≠ 2)` enforces a 0-indexed upper bound `< |D|`. Under literal 1-indexing with `|D| ≥ 1`, `(z = 2, y = 0)` satisfies `C` while triggering no operation clause, allowing arbitrary single-step transitions (`Papers.arxiv_2309_03593.one_indexed_D_range_counterexample` exhibits a satisfying assignment mapping `⊥` to edge `(1, 2)` on `n = 3` when `D = [(0, 1)]`).
   *Repair:* Indexing both `V` (`Fin n`) and `D` (`Fin D.length`) consistently from `0` yields exact step soundness and completeness (`eval_rGlobalCNF_iff`), with the standing requirement `hn : 0 < n` on `bmcCNF_satisfiable_iff`, `bmcSAT_mem_SAT_iff`, and `bmcLCVDSAT_mem_SAT_iff` so the identity branch `(z = 3, y < n)` is inhabited.

4. **Appendix A, Equations (9)–(10), (16), and (19)–(20) (`C^CNF`) — CNF index set, `+1` vs. `-1` bound, and `z`-bit polarity:**
   - Equations (9) and (10) index `VD_k^CNF` and `LC_k^CNF` over `(u, v) ∈ E` rather than `(u, v) ∈ 𝕌` (Equation (16) also writes `EF_k^CNF` inside an `i`-conjunction); the formalization indexes all pair conjunctions over `𝕌` (`EdgePair n`).
   - Equation (19) writes `y ≤ |V| + 1` and `y ≤ |D| + 1` instead of `y ≤ |V| - 1` and `y ≤ |D| - 1`; `Papers.arxiv_2309_03593.appendix_C_plus_one_counterexample` shows that `y = 2 ≤ 2 + 1` with `z = 0` on `n = 2, D = []` leaves all transition clauses vacuously satisfied and allows `⊥ → K_2`.
   - Equation (20) expands `c ∨ z = 2` as `(c ∨ z₀) ∧ (c ∨ z₁)` and `c ∨ z ≠ 2` as `c ∨ ¬z₀ ∨ ¬z₁`, which encode `z = 3` and `z ≠ 3` under either bit ordering of `(z₀, z₁)` (`Papers.arxiv_2309_03593.appendix_C_cnf_z_bits_counterexample`).
   *Repair:* `rangeConstraintCNF` uses bounds `n - 1` and `|D| - 1` (with `z ≠ 2` directly when `|D| = 0`) and encodes `z = 2` as `¬z₀ ∧ z₁` under little-endian `z = z₀ + 2 z₁` (`eval_rangeConstraintCNF_iff`).

5. **Section 3.1 — CNF variable count and clause upper bound:**
   Section 3.1 (immediately preceding Equation (7)) states that `R_global^CNF` has `m + n(n - 1)` variables and at most `3.5 n³ + 2 m n² + 0.5 n² + 0.5 |D| n²` clauses. Including the `2` selector variables `z`, the exact variable count is `n(n - 1) + m + 2` (`card_stepVar`). Because each biconditional/XOR contributes `2` clauses in CNF, the exact clause count for `n ≥ 1` is `4 n³ - 8 n² + 4 n + |D| n (n - 1) + |C^CNF|` (`rGlobalCNF_length_eq`), bounded above by `4 n³ + |D| n² + 3 m + 1` (`rGlobalCNF_length_le`). `Papers.arxiv_2309_03593.clause_bound_counterexample` verifies that at `n = 42, D = []` (`m = 6`), the actual CNF formula has at least `282,408` clauses, exceeding the stated bound `281,358`.

## Module Structure & Source Correspondence

| Source item | Module (`Papers/arxiv_2309_03593/`) | Lean declaration(s) |
| :--- | :--- | :--- |
| §2.1 Quantum states, Bell entanglement, `SWAP`–`CZ` identity | `QuantumGraphStates.lean` | `phaseS`, `czGate`, `swapGate`, `singleQubitCliffordGroup`, `bell_entangled`, `cz_nonadjacent_eq_swap` |
| §2.1 Fig. 1 2-qubit circuit | `QuantumGraphStates.lean` | `fig1Circuit`, `fig1Circuit_eval` |
| §2.2 Graph states `\|G⟩` & Fig. 2 | `GraphOps.lean`, `QuantumGraphStates.lean` | `graphStateCircuit`, `graphState`, `graphState_apply`, `norm_graphState`, `fig2_lc_example`, `fig2_vd_example`, `fig2_quantum_example` |
| §2.2 `LC`, `VD`, `EF` graph ops & quantum semantics | `GraphOps.lean`, `QuantumGraphStates.lean` | `localComp`, `vertexDelete`, `edgeFlip`, `lcCircuit_eval_graphState`, `lcReachable_implies_sqcReachable`, `graphState_measureQubitProb`, `vdCorrectionCircuit_eval_postMeasure`, `cz_eval_graphState` |
| §2.2 Example 2.1 6-node secret sharing | `GraphOps.lean`, `BoundedModelChecking.lean` | `secretSharingSource`, `secretSharingTarget`, `secretSharing_synthesizable`, `secretSharing_bmcLCVDSAT_mem_SAT` |
| §2.2 Definition 2.1 Graph-state synthesis | `GraphOps.lean` | `GraphOp`, `SynthReachable`, `SynthReachableIn`, `synthReachable_all_edgeFlips` |
| §3 Definition 3.1 Graph encoding | `SatEncoding.lean` | `EdgePair`, `card_edgePair`, `decodeGraph`, `encodeGraphCNF`, `eval_encodeGraphCNF_iff` |
| §3.1 Eqs. (1)–(3) & App. A Eqs. (9)–(11) `VD^CNF`, `LC^CNF`, `EF^CNF`, `g` | `SatEncoding.lean` | `vdCNF`, `eval_vdCNF_iff`, `lcAuxCNF`, `eval_lcAuxCNF_iff_eq2`, `lcCNF`, `eval_lcCNF_iff`, `efCNF`, `eval_efCNF_iff`, `idCNF`, `eval_idCNF_iff` |
| App. A Eqs. (12)–(13) `f_≠`, `f_≤` | `BinaryEncoding.lean` | `bitsToNat`, `natToBits`, `cnfNeq`, `eval_cnfNeq_iff`, `cnfLeq`, `eval_cnfLeq_iff`, `cnfLeq_length_le` |
| §3.1 Eqs. (4)–(8) & App. A Eqs. (14)–(20) `R_global`, clause/var bounds, BMC | `SatEncoding.lean`, `BoundedModelChecking.lean` | `rGlobalCNF`, `eval_rGlobalCNF_iff`, `rGlobalCNF_length_eq`, `rGlobalCNF_length_le`, `card_stepVar`, `bmcCNF_satisfiable_iff`, `bmcSAT_mem_SAT_iff`, `bmcLCVDSAT_mem_SAT_iff` |
| §3.2 Observations 1–4 & Completeness threshold | `GraphOps.lean`, `BouchetBound.lean` | `localComp_vertexDelete_self`, `localComp_vertexDelete_comm`, `lcvd_postpone_vertexDelete`, `bouchetBound`, `bouchet_lc_length_bound`, `lcvd_completeness_threshold`, `lcvd_completeness_threshold_steps`, `lcvd_completeness_exact_isolated_vd` |

## Upstream Libraries Used

- **Mathlib**: `SimpleGraph`, `SimpleGraph.adjMatrix`, `ZMod`, `Matrix.diagonal`, `Nat.clog`, `Nat.pair`, `Subgroup.closure`.
- **CslibFrontier**: `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.Clause`, `Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.CNF.eval`, `Cslib.Logic.PL.CNF.Satisfiable`, `Cslib.Logic.PL.CNF.relabel`, `Cslib.Complexity.SAT`, `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.phaseT`, `Cslib.Quantum.Gate.pauliZ`, `Cslib.Quantum.Gate.controlled`, `Cslib.Quantum.Gate.not`, `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.prodState`, `Cslib.Quantum.bell`.
