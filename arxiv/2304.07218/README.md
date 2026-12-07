# QuACS: Variational Quantum Algorithm for Coalition Structure Generation in Induced Subgraph Games

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Supreeth Mysore Venkatesh, Antonio Macaluso, and Matthias
Klusch, *QuACS: Variational Quantum Algorithm for Coalition Structure Generation in Induced
Subgraph Games* (`arXiv:2304.07218`).

All mathematical definitions, QUBO/Ising reductions, genuine unitary $p$-layered QAOA circuit
constructions, recursive and iterative specifications of Algorithm 1, anytime and termination
invariants, Lemma 1 (qubit complexity), Lemma 2 (gate complexity), Eq. (3) classical runtime,
quantum runtime bounds, and the worked 4-agent example (Table 1) are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. The
empirical IBM Qiskit `aer_simulator` benchmark experiments in Section 4.2 (`main.tex:318–352`,
Figures 1–2) are experimental measurements outside the scope of formal proof.

## Source & Attribution

- **Title**: *QuACS: Variational Quantum Algorithm for Coalition Structure Generation in Induced Subgraph Games*
- **Author(s)**: Supreeth Mysore Venkatesh, Antonio Macaluso, Matthias Klusch
- **Copyright**: Copyright © 2023 Supreeth Mysore Venkatesh, Antonio Macaluso, Matthias Klusch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.07218 (`arXiv:2304.07218v1`); arXiv:2304.07218
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2304_07218.Defs` | Induced Subgraph Games (`InducedSubgraphGame`), characteristic function bridge to `Cslib.GameTheory.CooperativeGame`, coalition structures (`Finpartition`), Eq. (1) social welfare & optimality, split–min-cut equivalence via `Cslib.WeightedCut.cutWeight`, partition–cut conservation, and relative approximation error `approxError`. |
| `Papers.arxiv_2304_07218.QUBO` | Min-cut QUBO matrix (`minCutQubo`), exact QUBO-to-Ising Hamiltonian reduction (`isingHamiltonian_eq_pauliZ_sum` via `Cslib.Quantum.pauliZPow`), and unitary $p$-layered QAOA circuits (`qaoaCircuit`) on `Cslib.Quantum.Circuit` with exact basis-state semantics and single/two-qubit gate counts. |
| `Papers.arxiv_2304_07218.Algorithm` | Recursive split-tree (`quacsTree`) and iterative worklist (`QuacsState.step`) formalizations of Algorithm 1 (`alg:cap`), anytime valid-partition and welfare-monotonicity invariants, Eq. (2) termination condition, local multi-way optimality, and superadditive optimality. |
| `Papers.arxiv_2304_07218.Complexity` | Exact tree-extremality bounds, Lemma 1 (`lemma_qubit_complexity`), Lemma 2 (`lemma_gate_complexity`), Eq. (3) classical runtime (`classical_runtime_eq3_isBigO` and `classical_runtime_isBigO_two_pow`), quantum runtime (`quantum_runtime_isBigO`, `quantum_runtime_p_one_isBigO`), and worst-case `factorialISG` cumulative gate analysis. |
| `Papers.arxiv_2304_07218.Examples` | Full Table 1 verification (`exampleISG_table1_values`), 3-step QuACS trace & global optimality of `{{a₁, a₃}, {a₂}, {a₄}}`, concrete 1-layer QAOA circuit statistics, 4-agent strict-suboptimality witness (`suboptimalISG_quacs_strictly_suboptimal`), and unconditional joint non-vacuity witness. |
| `Papers.arxiv_2304_07218` | Root re-export umbrella importing all five modules. |

## Upstream Library Reuse

- **`Mathlib`**: `Finpartition` (`Mathlib.Order.Partition.Finpartition`) for complete set partitions (coalition structures), `Asymptotics.IsBigO`, `Matrix`, `Finset`, and binomial/factorial combinatorics.
- **`CslibFrontier`**:
  - `Cslib.GameTheory.CooperativeGame` (`CslibFrontier.GameTheory.Cooperative.Basic`) as the canonical Characteristic Function Game (CFG) carrier.
  - `Cslib.WeightedCut.cutWeight` and `Cslib.WeightedCut.IsNonTrivialCut` (`CslibFrontier.Foundations.Combinatorics.WeightedCut`) for real-valued weighted cuts.
  - `Cslib.Quantum.Qubits`, `Gate`, `PlacedGate`, `Circuit`, `Gate.hadamard`, `Gate.cnot`, `Circuit.eval` (`CslibFrontier.Computability.Circuit.Quantum.Basic`) and `Cslib.Quantum.pauliZPow` (`CslibFrontier.Foundations.Quantum.PauliTwirl`) for the unitary QAOA circuit and Ising cost Hamiltonian.
  - `Cslib.CostIsBigO` (`CslibFrontier.Foundations.Analysis.Asymptotics.CostBound`) for univariate and multivariate asymptotic resource bounds.

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1, CFG & ISG definitions (`main.tex:155–160`) | `InducedSubgraphGame`, `InducedSubgraphGame.toCooperativeGame`, `CoalitionStructure` |
| Section 1, Eq. (1) `eq: CSG on ISG` (`main.tex:162–164`) | `socialWelfare`, `IsOptimalCoalitionStructure`, `exists_optimal_coalitionStructure` |
| Section 4, superadditive grand-coalition optimality (`main.tex:200, 304`) | `InducedSubgraphGame.isOptimal_grandCoalition_of_hasNonnegEdges`, `quacsTree_of_pos_cuts`, `quacsCoalitionStructure_optimal_of_hasNonnegEdges` |
| Section 4, Eq. (2) termination condition (`main.tex:205–208`) | `quacsTree_termination_eq2`, `quacsTree_leaves_locally_optimal` |
| Section 4, optimal split ↔ weighted min-cut (`main.tex:209–213`) | `InducedSubgraphGame.val_split_add_splitCutWeight`, `InducedSubgraphGame.isOptimalSplit_iff_isMinCut` |
| Section 4, QUBO & Ising Hamiltonian formulation (`main.tex:213, 226–228`) | `minCutQubo`, `quboEval_minCutQubo`, `isingEnergy_eq_quboEval`, `isingHamiltonian_eq_pauliZ_sum` |
| Section 4, Algorithm 1 `alg:cap` (`main.tex:219–238`) | `quacsTree`, `quacsCoalitionStructure`, `QuacsState.step`, `QuacsState.iterate_step_terminates_eq_quacsTree` |
| Section 4, 4-agent Example & Table 1 (`main.tex:240–276`) | `exampleISG`, `exampleISG_table1_values`, `exampleISG_quacs_result`, `exampleISG_quacs_globally_optimal`, `exampleISG_qaoa_circuit_stats` |
| Section 4.1, Lemma 1 `lemma:qubit complexity` (`main.tex:282–289`) | `quacs_step_qubits_le`, `quacs_subsequent_qubits_lt`, `quacsPeakQubits_le`, `quacsPeakQubits_eq_of_two_le`, `lemma_qubit_complexity` |
| Section 4.1, Lemma 2 `lemma:gate complexity` (`main.tex:291–302`) | `qaoaCircuit`, `eval_hadamardLayer_zero`, `eval_zzBlock_ket`, `eval_costLayer_ket`, `qaoaCircuit_arity_le_two`, `qaoaCircuit_length`, `quacs_step_qaoaCircuit_length_le`, `lemma_gate_complexity`, `lemma_gate_complexity_fixed_p` |
| Section 4.1, Eq. (3) classical runtime (`main.tex:306–313`) | `SplitTree.IsValid.queriedCoalitions_length_le`, `SplitTree.IsValid.sum_queried_two_pow_le`, `sum_Icc_two_pow`, `classical_runtime_isBigO_two_pow`, `classical_runtime_eq3_isBigO` |
| Section 4.1, quantum runtime `O(n^2)` (`main.tex:315–316`) | `SplitTree.IsValid.sum_queried_card_le`, `quantum_runtime_isBigO`, `quantum_runtime_p_one_isBigO` |
| Section 4.2, relative approximation error & suboptimality (`main.tex:334–337`) | `approxError`, `approxError_mem_Icc`, `suboptimalISG_quacs_strictly_suboptimal` |
| Section 5, anytime valid-partition invariant (`main.tex:357`) | `QuacsState.step_isValid`, `QuacsState.step_welfare_mono`, `quacsTree_isValid` |

## Formalization Notes

1. **Proper bipartitions in Eq. (2) and Algorithm 1 (`main.tex:206, 229`)**:
   In Eq. (2) (`v(S) > v(C) + v(\overline{C})`) and the split test of Algorithm 1
   (`v(C) + v(\overline{C}) \ge v(S)`), the bipartition `(C, \overline{C})` must be restricted to
   *proper* nonempty subsets (`InducedSubgraphGame.IsProperSplit`), since the trivial split
   `(\emptyset, S)` always satisfies `v(\emptyset) + v(S) = v(S)` and would prevent termination or
   introduce empty coalitions into `CS^*`. With proper splits and the `≥` split test of
   Algorithm 1, termination guarantees Eq. (2) strictly for every proper split
   (`quacsTree_termination_eq2`), and on superadditive ISGs (`HasNonnegEdges`) QuACS still
   produces a globally optimal coalition structure (`quacsCoalitionStructure_optimal_of_hasNonnegEdges`),
   returning the grand coalition in a single step whenever all proper cuts are strictly positive
   (`quacsTree_of_pos_cuts`).

2. **Lemma 2 (`lemma:gate complexity`, `main.tex:291–302`): exact gate formula and per-circuit vs. cumulative gate counts**:
   - In the proof of Lemma 2 (`main.tex:297–301`), each of the `p` QAOA layers applies `3` gates
     (`2` CNOTs and `1` `R_Z`) per nonzero off-diagonal QUBO interaction (`n(n - 1)/2` pairs on a
     complete graph), plus `n` local `R_Z` gates and `n` local `R_X` gates, after `n` initial
     Hadamard gates. The exact worst-case gate count for an `n`-qubit `p`-layer circuit is
     therefore `qaoaMaxGateCount n p = n + p * (3 * n.choose 2 + 2 * n)`, which equals
     `n + p * (n^2 + n) + p * n.choose 2` (`qaoaMaxGateCount_eq_paperFormula_add`) and strictly
     exceeds the simplified intermediate formula `n + p * (n^2 + n)` printed on `main.tex:301`
     whenever `n ≥ 2` and `p ≥ 1` (`paperFormula_lt_qaoaMaxGateCount`). Both formulas are
     `Θ(n^2 p)`, so Lemma 2's asymptotic conclusion `O(n^2 p)` holds unconditionally for every
     QAOA circuit invoked by QuACS (`lemma_gate_complexity`, `lemma_gate_complexity_fixed_p`).
   - Lemma 2's proof (`main.tex:296–302`) bounds the **per-circuit (peak)** gate requirement of
     the largest QAOA circuit (matching Lemma 1's peak qubit reuse across sequential calls). If
     gate counts are instead summed **cumulatively** over all sequential QAOA calls across an
     entire QuACS execution, the exact worst-case bound is `O(n^3 p)` (`quacsTotalGates_isBigO_cube`)
     and is **not** `O(n^2 p)` for any `p ≥ 1` (`not_isBigO_quacsTotalGates_sq`), as witnessed by
     the complete strictly-negative ISG family `factorialISG n` (`w_{ij} = -(max i j)!` for
     `i ≠ j`), on which every exact min-cut oracle peels off one agent at a time
     (`factorialISG_queried_cards`, `factorialISG_totalGates_ge`).

3. **Equation (3) (`eqn:complexity classical`, `main.tex:308–313`)**:
   For every valid split tree on `n` agents, the sum of `2^|S|` over all explored coalitions
   satisfies `∑ 2^|S| ≤ 2^(n + 1) - 4 = ∑_{k = 2}^n 2^k` (`SplitTree.IsValid.sum_queried_two_pow_le`,
   `sum_Icc_two_pow`). Thus the classical runtime obeys the tighter bound `O(2^n)`
   (`classical_runtime_isBigO_two_pow`), which in particular implies the paper's `O(n 2^n)` bound
   in Eq. (3) (`classical_runtime_eq3_isBigO`).

4. **Empirical simulations and approximate optimality (Section 4.2, `main.tex:318–352`)**:
   The empirical Qiskit `aer_simulator` plots (Figures 1–2) and average `92%` benchmark
   approximation ratio are experimental measurements outside the scope of formal proof. To
   confirm mathematically that greedy top-down QuACS is strictly an approximate solver on general
   signed ISGs (`main.tex:334–336, 358`), `suboptimalISG_quacs_strictly_suboptimal` constructs a
   4-agent signed ISG on which every exact min-cut oracle yields social welfare `3` against the
   global optimum `5` (`suboptimalISG_globalOpt_isOptimal`), giving exact relative error
   `approxError 5 3 = 2 / 5`.
