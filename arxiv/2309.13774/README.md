# Combinatorial Summation of Feynman Diagrams: Equation of State of the 2D $SU(N)$ Hubbard Model

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Evgeny Kozik, *"Combinatorial summation of Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model"* (`arXiv:2309.13774v4`, *Nature Communications* **15**, 7916 (2024), DOI `10.1038/s41467-024-52000-6`).

## Source & Attribution

- **Title**: *Combinatorial summation of Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model*
- **Author(s)**: Evgeny Kozik
- **Copyright**: Copyright © 2023 Evgeny Kozik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.13774 (`arXiv:2309.13774v4`); DOI: https://doi.org/10.1038/s41467-024-52000-6; Nature Communications 15, 7916 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- All definitions, constructions, algebraic identities, graph evaluations, sign-reversing involutions, node/edge complexity upper bounds, Hilbert-space reductions, orbit factorizations, Hubbard Hamiltonian commutators/contractions, and Dlog-Padé singularity reconstructions are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), strictly inside `namespace Papers.arxiv_2309_13774`.
- **Empirical and Monte Carlo boundary**: The Monte Carlo integration data over space–imaginary-time vertex coordinates, statistical variance/error-bar estimates, empirical FLOP plots (`Fig_FLOP.pdf`, `Fig_FLOP_orderedV.pdf`), and the plotted 2D $SU(6)$ Hubbard equation-of-state / critical-coupling curves in Section 3 (`Fig_partial_sum.pdf`, `Fig_EOS.pdf`) are stochastic numerical outputs rather than deductive theorems; the algebraic Hamiltonian, spin-tensor contractions, and formal Dlog-Padé reconstruction underlying Section 3 are proved in [`Results.lean`](Papers/arxiv_2309_13774/Results.lean).
- Four statement discrepancies in `arXiv:2309.13774v4` (in `Fig_graphs.pdf` panel b and `main.tex:47, 80, 126, 128`) are documented with compiling Lean counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source section | Key declarations & results |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2309_13774/Defs.lean) | Sec. II.A–B, Fig. 1b–c | `Pairing`, `canonicalPairing`, `CycleCover`, `spinColorings`, `spinMultiplicity`, `LayeredDAG`, `LayeredDAG.totalVal_eq_sum_paths`, `LayeredDAG.merge_nodes_invariant` |
| [`Determinant.lean`](Papers/arxiv_2309_13774/Determinant.lean) | Sec. II.A (Eq. 2), Fig. 1b | `det_eq_sum_cycleCover`, `spinColorings_k3`, `spinMultiplicity_k3`, `spinColorings_doubleEdgePath`, `spinMultiplicity_doubleEdgePath`, `exampleCycleCover4` |
| [`MahajanVinayDAG.lean`](Papers/arxiv_2309_13774/MahajanVinayDAG.lean) | Sec. II.A, Fig. 1c | `MVNode`, `mvGraph`, `mvGraph_node_card_le`, `mvGraph_total_nodes`, `mvGraph_nonzero_edges_le` ($\mathcal{O}(n^3)$ nodes, $\mathcal{O}(n^4)$ edges) |
| [`MahajanVinayPaths.lean`](Papers/arxiv_2309_13774/MahajanVinayPaths.lean) | Sec. II.A (`main.tex:68-70`) | `ClowSeq`, `clowSeq_pathWeight`, `mvGraph_eval_eq_sum_clowSeq`, `loopWeight_rotate`, `loopWeight_splice` |
| [`MahajanVinayInvolution.lean`](Papers/arxiv_2309_13774/MahajanVinayInvolution.lean) | Sec. II.A, Fig. 1c | `mvInvolution`, `mvInvolution_involutive`, `mvInvolution_sign`, `mvGraph_eval_eq_det`, `mvGraph_n2_blockDiag_eval`, `fig1cDisconnectedPath_weight` |
| [`CycleWalks.lean`](Papers/arxiv_2309_13774/CycleWalks.lean) | Sec. II.B–C | `IsConnectedPerm`, `permCycles`, `permNumCycles`, `IsCanonicalCycleList`, `cycleCover_isConnected_iff`, `cycleListPerm_permCycles` |
| [`WalkDAG.lean`](Papers/arxiv_2309_13774/WalkDAG.lean) | Sec. II.B–C | `WalkStepSeq`, `walkCycles`, `evalStepSeq`, `optionDAG_totalVal_eq_sum_walks`, `optionDAG_totalVal_eq_sum_walks_weighted` |
| [`CoS1.lean`](Papers/arxiv_2309_13774/CoS1.lean) | Sec. II.B, Fig. 1d | `CoS1State`, `cos1Graph`, `cos1Graph_eval_eq_connected_sum`, `cos1Graph_n2_splitting_example`, `cos1MultGraph_eval_eq_sum`, `spinMultiplicity_su2_twoLoop_ne_one` |
| [`CoS2.lean`](Papers/arxiv_2309_13774/CoS2.lean) | Sec. II.C | `CoS2State`, `cos2NextHead?`, `cos2Graph`, `cos2Graph_eval_eq_connected_sum`, `cos2Graph_reachable_nodes_le`, `cos2Graph_reachable_edges_le`, `cos2Graph_unprunable` ($\mathcal{O}(n^3 4^n)$) |
| [`CoSGW.lean`](Papers/arxiv_2309_13774/CoSGW.lean) | Sec. II.C, Fig. 2b | `IsGIrreducible`, `IsWIrreducible`, `IsSkeletonPerm`, `cosGWGraph`, `cosGWGraph_eval_eq_skeleton_sum`, `cosGWGraph_n2_eval` |
| [`CoS2ThreeState.lean`](Papers/arxiv_2309_13774/CoS2ThreeState.lean) | Sec. II.C (`main.tex:102`) | `CoS2ThreeState`, `cos2ThreeStep`, `cos2ThreeGraph`, `cos2ThreeGraph_totalVal_eq_sum_walks`, `singleCycleWeight_splice` |
| [`CoS2ThreePool.lean`](Papers/arxiv_2309_13774/CoS2ThreePool.lean) | Sec. II.C (`main.tex:102`) | `splitAtElem`, `rotateTo`, `findFirstBadAux`, `schedulePool`, `schedulePool_weight`, `tail_prefix_step` |
| [`CoS2ThreeInvolution.lean`](Papers/arxiv_2309_13774/CoS2ThreeInvolution.lean) | Sec. II.C (`main.tex:102`) | `cos2ThreeInvolution`, `cos2ThreeInvolution_involutive`, `cos2ThreeInvolution_fixed_iff`, `cos2ThreeInvolution_weight`, `cos2ThreeInvolution_length` |
| [`CoS2ThreeEval.lean`](Papers/arxiv_2309_13774/CoS2ThreeEval.lean) | Sec. II.C, Fig. 2a | `cos2ThreeNextVert?`, `cos2ThreeGraph_eval_eq_connected_sum`, `cos2ThreeGraph_reachable_nodes_le`, `cos2ThreeGraph_reachable_edges_le` ($\mathcal{O}(n^3 3^n)$) |
| [`VectorCoS2.lean`](Papers/arxiv_2309_13774/VectorCoS2.lean) | Sec. II.D (Eqs. 3–4) | `proj0Op`, `proj1Op`, `flip01Op`, `flip10Op`, `hadamardBasis`, `vecCos2_eval_eq_cos2Graph`, `qubitCos2_eval_eq_cos2Graph`, `qubitCos2_eval_inner_allOnes`, `vecCos2_classical_ops_le` |
| [`NonsymmetrisedSum.lean`](Papers/arxiv_2309_13774/NonsymmetrisedSum.lean) | Sec. II.E | `hyperoctahedralVertAction`, `hyperoctahedralConj`, `stabZeroHom`, `baseStabZeroHom`, `PrefixOrderedEnds`, `PrefixOrderedVerts`, `cos2WalkCycles`, `lockstep_prefix` |
| [`GuardedCoS2.lean`](Papers/arxiv_2309_13774/GuardedCoS2.lean) | Sec. II.E | `OrderedEndsP`, `OrderedAllP`, `guardedCoS2Graph`, `guardedCoS2Graph_eval_eq_sum`, `orbit_equiv_of_free_unique`, `connectedPerms_card_and_sum_of_free_unique` |
| [`OrderedEnds.lean`](Papers/arxiv_2309_13774/OrderedEnds.lean) | Sec. I, II.E, Fig. 3 | `cos2OrderedEndsGraph_eval_eq_sum`, `cos2OrderedEnds_reachable_edges_le` ($\mathcal{O}(n^3 3^n)$), `orderedEnds_orbit_equiv`, `orderedEnds_card_and_sum`, `orderedEnds_n2_same_base_orbit_counterexample` |
| [`OrderedAll.lean`](Papers/arxiv_2309_13774/OrderedAll.lean) | Sec. II.E, Fig. 3 | `cos2OrderedAllGraph_eval_eq_sum`, `cos2OrderedAll_reachable_nodes_le` ($\mathcal{O}(n 2^n)$), `cos2OrderedAll_reachable_edges_le` ($\mathcal{O}(n^2 2^n)$), `orderedAll_orbit_equiv`, `orderedAll_n2_same_orbit_counterexample` |
| [`Results.lean`](Papers/arxiv_2309_13774/Results.lean) | Sec. II (Eq. 1), Sec. III | `hubbardHamiltonian`, `commute_hubbardHamiltonian_hubbardTotalNumber`, `fockSpinEquiv_conj_hubbardHamiltonian`, `hubbardInteractionTensor_loop_sum`, `dlogSeries`, `HasSimpleAlgSingularity`, `isBakerPadeApprox_dlogSeries_of_algSingularity`, `padeDenPoly_dlogSeries_root_eq` |

## Upstream Carrier Reuse

- [`Hyperoctahedral n`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RepresentationTheory/WreathProduct/Hyperoctahedral/Basic.lean) (`PaperLib.RepresentationTheory.Hyperoctahedral.Basic`) for the $B_n$ vertex-pair symmetry group of order $2^n n!$, base subgroup embeddings, and sign flips.
- [`QuantumInformation.QubitSpace`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/QuantumInformation/Defs.lean) (`PaperLib.LinearAlgebra.QuantumInformation.Defs`) for the $2^{2n}$-dimensional qubit Hilbert space, computational-basis kets, and Pauli operators.
- [`PowerSeries.IsBakerPadeApprox`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/PadeToeplitz.lean) and [`PowerSeries.padeDenPoly`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/PadeToeplitz.lean) (`PaperLib.NumericalAnalysis.Approximation.PadeToeplitz`) for formal Padé approximants and Cramer–Toeplitz denominator polynomials.
- `TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates` (`Module.Basis.exteriorCreation`, `Module.Basis.exteriorContraction`) for fermionic Fock-space creation and annihilation operators.
- `Mathlib` matrices, determinants, permutations, simple graph connectivity, and formal power series.

## Build and Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2309_13774
```

## Formalization Notes

This note records four mathematical discrepancies identified while formalizing Evgeny Kozik, *"Combinatorial summation of Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model"* (`arXiv:2309.13774v4`, compiled source `main.tex` and `Fig_graphs.pdf`). Each entry cites the exact source location and provides the compiling Lean 4 witness and repaired statement inside `namespace Papers.arxiv_2309_13774`.

### 1. Spin-multiplicity denominators in Fig. 1b (`Fig_graphs.pdf` panel b, `main.tex:39, 78`)

- **Source statement**: `Fig_graphs.pdf` panel b labels two 3-loop diagrams—a triangle graph $K_3$ with three interaction lines and a 3-loop path with one single edge and one double edge ($P_3$)—with spin multiplicities $\times \frac{N(N-1)(N-2)}{2}$ and $\times \frac{N(N-1)^2}{2}$, respectively.
- **Discrepancy**: In `main.tex:78`, the spin multiplicity of a diagram with $m$ fermionic loops and interaction edges $E$ is defined as
  $$M = \sum_{\sigma_1, \ldots, \sigma_m \in \{1,\dots,N\}} \prod_{(i,j) \in E} \frac{1 - \delta_{\sigma_i, \sigma_j}}{2}.$$
  Because each diagram in Fig. 1b has $|E| = 3$ interaction lines, each factor contributes $1/2$, so the exact denominator is $2^3 = 8$ rather than $2$.
- **Lean witness & repair ([`Determinant.lean`](Papers/arxiv_2309_13774/Determinant.lean))**:
  - `spinMultiplicity_k3`: `spinMultiplicity N 3 [(0, 1), (1, 2), (0, 2)] = (N * (N - 1) * (N - 2) : ℚ) / 8`, with counterexample `spinMultiplicity_k3_ne_fig1b` showing inequality with `/ 2` for all `N ≥ 3`.
  - `spinMultiplicity_doubleEdgePath`: `spinMultiplicity N 3 [(0, 1), (1, 2), (1, 2)] = (N * (N - 1) ^ 2 : ℚ) / 8`, with counterexample `spinMultiplicity_doubleEdgePath_ne_fig1b` showing inequality with `/ 2` for all `N ≥ 2`.

### 2. $SU(2)$ spin multiplicity asserted equal to `1` (`main.tex:80`)

- **Source statement**: Section II.B (`main.tex:80`) states: *"For the $SU(2)$ Hubbard model, where each diagram has multiplicity $M=1$..."*.
- **Discrepancy**: Evaluating the formula from `main.tex:78` at $N = 2$ does not produce $M = 1$ for diagrams with $n \ge 2$ interaction lines (except by rescaling the interaction coupling $U \mapsto 2U$ or omitting the $1/2$ prefactors per interaction line). Under `main.tex:78` literally:
  - A 2-loop diagram with 2 opposite-spin interactions has 2 valid colorings out of $2^2 = 4$, giving $M = 1/2$.
  - The 3-loop triangle $K_3$ has $0$ proper 2-colorings, giving $M = 0$.
  - The 3-loop double-edge path $P_3$ has $2$ proper 2-colorings out of $2^3 = 8$, giving $M = 1/4$.
- **Lean witnesses ([`CoS1.lean`](Papers/arxiv_2309_13774/CoS1.lean), [`Determinant.lean`](Papers/arxiv_2309_13774/Determinant.lean))**:
  - `spinMultiplicity_su2_twoLoop` and `spinMultiplicity_su2_twoLoop_ne_one` (`CoS1.lean`): prove `spinMultiplicity 2 2 [(0, 1), (0, 1)] = 1 / 2` and `≠ 1`.
  - `spinMultiplicity_k3_su2` (`Determinant.lean`): proves `spinMultiplicity 2 3 [(0, 1), (1, 2), (0, 2)] = 0`.
  - `spinMultiplicity_doubleEdgePath_su2` (`Determinant.lean`): proves `spinMultiplicity 2 3 [(0, 1), (1, 2), (1, 2)] = 1 / 4`.

### 3. Residual symmetry under complete vertex ordering (`main.tex:128`)

- **Source statement**: Section II.E (`main.tex:128`) states that the CoS-2 layered graph with complete vertex ordering *"generates a single instance of each diagram topology"* (suppressing the full $2^n n!$ permutation-and-endpoint symmetrisation of the hyperoctahedral group $B_n$).
- **Discrepancy**: In the CoS-2 walk, vertex `0` is pinned as the starting head of the first cycle. Enforcing that interaction endpoints $i$ precede $i + n$ and lower vertices $0, 1, \dots, n - 1$ appear in order breaks only the action on interaction pair `0`: it canonically selects one representative per orbit of the stabilizer subgroup `stabZeroHom n : Hyperoctahedral (n - 1) →* Hyperoctahedral n` (of order $2^{n-1}(n-1)!$), rather than per $B_n$-orbit (of order $2^n n!$). Consequently, each diagram topology still appears multiple times in general (a residual factor dividing by `2 * n`, i.e., $2$ copies at $n = 2$ on average across $B_2$-orbits).
- **Lean repair & witness ([`OrderedAll.lean`](Papers/arxiv_2309_13774/OrderedAll.lean))**:
  - `orderedAll_orbit_equiv` and `orderedAll_card_and_sum`: prove the exact bijection between `Hyperoctahedral (n - 1)` orbits (`stabZeroHom n`) on connected permutations and `OrderedAllP n`, factoring the connected sum by `2 ^ (n - 1) * (n - 1)!`.
  - `orderedAll_n2_card_eq_ten`: at $n = 2$, proves there are `10` connected permutations satisfying `OrderedAllP 2` (out of `20` total connected permutations, spanning the `5` `Hyperoctahedral 2`-orbits).
  - `orderedAll_n2_same_orbit_counterexample`: exhibits the distinct connected permutations $\sigma_1 = (0)(2\,1\,3)$ and $\sigma_2 = (0\,1\,3)(2)$, proves both satisfy `OrderedAllP 2`, and proves $\sigma_2$ is conjugate to $\sigma_1$ under `Hyperoctahedral.signFlip 0` (swapping $0 \leftrightarrow 2$).

### 4. Symmetry reduction factor under ordered interaction ends (`main.tex:47, 126`)

- **Source statement**: The Introduction (`main.tex:47`) and Section II.E (`main.tex:126`) describe the symmetrised sum as containing $2^n$ inversions of interaction end points, and state that requiring endpoint $e$ (`< n`) to be visited before its partner $\bar{e}$ (`= e + n`) suppresses this $2^n$ symmetrisation over exchanges of interaction end points.
- **Discrepancy**: Because the CoS-2 walk already starts at vertex `0`, the condition that `0` precedes `0 + n` holds automatically on every walk without restricting any surviving permutation. Ordering `i` before `i + n` for all `i ∈ {0, ..., n - 1}` therefore acts freely on the connected permutations via the subgroup `baseStabZeroHom n : (Fin (n - 1) → Equiv.Perm Bool) →* Hyperoctahedral n` of order $2^{n-1}$ rather than $2^n$, reducing the count of connected permutations by $2^{n-1}$.
- **Lean repair & witnesses ([`OrderedEnds.lean`](Papers/arxiv_2309_13774/OrderedEnds.lean))**:
  - `orderedEnds_orbit_equiv` and `orderedEnds_card_and_sum`: prove the exact bijection between $(\mathbb{Z}/2)^{n-1}$ orbits (`baseStabZeroHom n`) on connected permutations and `OrderedEndsP n`, factoring the connected sum by `2 ^ (n - 1)`.
  - `orderedEnds_n1_card_eq_two`: at $n = 1$, both connected permutations satisfy `OrderedEndsP 1` (`2` of `2`, factor $1 = 2^0$ rather than $2^1 = 2$).
  - `orderedEnds_n2_card_eq_ten`: at $n = 2$, `10` of the `20` connected permutations satisfy `OrderedEndsP 2` (factor $2 = 2^1$ rather than $2^2 = 4$).
  - `orderedEnds_n2_same_base_orbit_counterexample`: exhibits $\sigma_1 = (0)(2\,1\,3)$ and $\sigma_2 = (0\,1\,3)(2)$, proves both satisfy `OrderedEndsP 2`, and proves $\sigma_2$ is the conjugate of $\sigma_1$ by the pure endpoint exchange `Hyperoctahedral.inclBase 2 f₀ = Hyperoctahedral.signFlip 0`.
