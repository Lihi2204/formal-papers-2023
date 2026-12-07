# A Note on Quantum Phase Estimation (`arXiv:2304.02241`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes Yao-Ting Lin, *A Note on Quantum Phase Estimation* (`arXiv:2304.02241`),
in Lean 4 (`v4.36.0`) under `namespace Papers.arxiv_2304_02241`. Every compiled definition,
lemma, proposition, theorem, corollary, remark, and fact in `main.tex`
is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s, including a sharp repair (with compiling counterexample) for a boundary case in
Lemma 2.7 (`lem:red_2`) and an explicit formalization of the Section 4 quantum phase estimation
algorithm showing exact `(q + 1) / N` tightness of the main bound for every `0 ≤ q < N`.

## Source & Attribution

- **Title**: *A Note on Quantum Phase Estimation*
- **Author(s)**: Yao-Ting Lin
- **Copyright**: Copyright © 2023 Yao-Ting Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.02241 (`arXiv:2304.02241v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on Mathlib, Cslib, and CslibFrontier quantum and probabilistic
primitives rather than duplicating them:

- `Cslib.Quantum.qft` (`CslibFrontier.Foundations.Quantum.Fourier`) — quantum Fourier transform
  over `ZMod N`, recalled directly as `Papers.arxiv_2304_02241.qft`.
- `Cslib.Quantum.maxEntangled` (`CslibFrontier.Foundations.Quantum.Bell`) — high-dimensional EPR
  state `N⁻¹/² ∑_y |y⟩|y⟩` used in Fact 4.1 and Section 4.
- `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.measureOut`
  (`CslibFrontier.Foundations.Quantum.Measurement`, `Measurement.Readout`) — computational basis
  states and classical-readout projective measurement distributions.
- `Cslib.Quantum.prodState`, `Cslib.Quantum.onFirst`, `Cslib.Quantum.onSecond`
  (`CslibFrontier.Foundations.Quantum.Bipartite`, `Register`) — bipartite product states and local
  register unitaries.
- `Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self`
  (`CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2`) — norm preservation of isometries.
- `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.toOuterMeasure_le_one`
  (`Cslib.Probability.PMF`, `CslibFrontier.Probability.PMF.Event`) — uniform finite distributions
  and PMF event bounds.

## Modules and Source Mapping

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2304_02241.*`) | Module |
| :--- | :--- | :--- |
| Definition 2.1 (`L853-868`) | `qft`, `fourierKet`, `fourierKetConj`, `orthonormal_fourierKet`, QFT diagram lemmas | `Fourier.lean` |
| Lemma 2.9 (`lem:CS_ineq`, `L963-976`) | `norm_sum_smul_sq_le` | `Fourier.lean` |
| Fact 4.1 (`fact:EPR`, `L1088-1103`) | `maxEntangled_eq_sum_fourier` | `Fourier.lean` |
| Controlled unitary (`L882`) | `controlledUnitary`, `controlledUnitary_eq_proj_add`, `oracleOp` | `Defs.lean` |
| Definition 2.2 (`L870-880`) | `OracleQuantumAlgorithm`, `evalAt`, `OracleQuantumAlgorithm.finalState` | `Defs.lean` |
| Definition 2.3 (`def:PE`, `L883-892`) | `IsPhaseEigenstate`, `EstimatesPhase` | `Defs.lean` |
| Definition 2.4 (`L899-909`) | `IsSupportedOnEigenstate`, `avgEstProb`, `AvgEstimatesPhase` | `Defs.lean` |
| Definition 2.5 (`def:PD`, `L913-937`) | `phaseUnitary`, `phaseUnitary_eq_eigenbasis_sum`, `pdSuccessProb`, `SolvesPD` | `Defs.lean` |
| Definition 2.8 (`L948-957`) | `coherentOracle`, `purifiedInitState`, `purifiedFinalState`, `pdSuccessProb_eq_purified` | `Defs.lean` |
| Lemma 3.5 (`lem:sparse`, `L1033-1058`) | `coherentOracle_apply_one_eigen`, `purifiedFinalState_sparse` | `MainTheorem.lean` |
| Remark 3.6 (`L1060-1062`) | `coherentPowerOracle`, `reachableModes`, `purifiedPowerFinalState_sparse`, `pdPowerSuccessProb_le` | `MainTheorem.lean` |
| Theorem 3.2 (`thm:main`, `L1016-1019`) | `pdSuccessProb_le`, `queries_ge_of_solvesPD`, `queries_omega_of_solvesPD` | `MainTheorem.lean` |
| Lemma 2.6 (`lem:red_1`, `L940-942`) | `avgEstimatesPhase_of_estimatesPhase`, `lemma_red_1_floor` | `Reductions.lean` |
| Lemma 2.7 (`lem:red_2`, `L944-946`) | `lem_red_2_literal_counterexample`, `solvesPD_of_avgEstimatesPhase`, `solvesPD_phaseGridSize_of_avgEstimatesPhase`, `solvesPD_floor_of_avgEstimatesPhase` | `Reductions.lean` |
| Corollary 3.4 (`cor:AvPE`, `L1026-1028`) | `cor_avPE_tradeoff`, `cor_avPE_omega` | `Reductions.lean` |
| Corollary 3.3 (`cor:PE`, `L1022-1024`), Theorem 1.1 (`thm:main:restated:1`, `L796-799`) | `cor_PE_tradeoff`, `cor_PE_omega` | `Reductions.lean` |
| Theorem 1.2 (`L804-806`) | `thm_tradeoff_pos` | `Reductions.lean` |
| Theorem 3.1 (`thm:PE_lower`, `L1008-1010`) | `thm_PE_lower_nayak_wu` | `Reductions.lean` |
| Section 4 QPE algorithm (`L1115-1132`) | `qpeAlg`, `qpeAlg_purifiedFinalState`, `qpeAlg_full_purifiedFinalState_eq_maxEntangled`, `qpeAlg_pdSuccessProb`, `qpeAlg_full_solvesPD_one` | `Interpretation.lean` |

## Formalization Notes

- **Boundary condition in Lemma 2.7 (`lem:red_2`, `main.tex:944-946`, `arXiv:2304.02241`)**:
  Immediately before Lemma 2.6 (`main.tex:939`), the paper notes that rounding an
  `ε`-approximation to the closest `y / N` solves `PD_N` whenever `ε < 1 / (2N)`. Lemma 2.7 then
  sets `N := ⌊1 / (2ε)⌋`, which yields `ε = 1 / (2N)` rather than `ε < 1 / (2N)` whenever
  `1 / (2ε)` is an integer `≥ 2` (and `N = 0` for `ε > 1 / 2`). In the integer boundary case, the
  literal statement of Lemma 2.7 does not hold: `Papers.arxiv_2304_02241.lem_red_2_literal_counterexample`
  shows under standard Lean axioms that for `ε = 1 / 4`, `p = 1`, and `N = ⌊1 / (2ε)⌋ = 2`, a
  `0`-query algorithm deterministically outputting `1 / 4` achieves `(1 / 4, 1)`-average phase
  estimation under the uniform distribution over `{U_0, U_1}` (since `|1 / 4 - 0| = |1 / 4 - 1 / 2| = 1 / 4`),
  whereas by Theorem 3.2 no `0`-query algorithm (and hence no rounding of its output) can `1`-solve
  `PD_2` (the maximum `0`-query success probability is `1 / 2`).
  The sharp repair `Papers.arxiv_2304_02241.solvesPD_of_avgEstimatesPhase` requires `ε < 1 / (2N)`
  and explicitly applies the rounding postprocessing `roundPhase N est = (⌊N * est + 1 / 2⌋ : ZMod N)`
  while preserving the query count `q`. Instantiating at `N = phaseGridSize ε = ⌈1 / (2ε)⌉ - 1`
  for `0 < ε < 1 / 2` (`solvesPD_phaseGridSize_of_avgEstimatesPhase`) satisfies both `ε < 1 / (2N)`
  and `N ≥ 1 / (4ε)`, recovering Corollaries 3.3 and 3.4 with explicit constants (`p / (4ε) ≤ q + 1`
  for all `ε > 0, p ∈ ℝ, q ≥ 0`, and `q ≥ (1 / 8) · (p / ε)` whenever `p / ε ≥ 8`). When
  `0 < ε < 1 / 2` and `1 / (2ε) ∉ ℕ`, the paper's exact choice `N = ⌊1 / (2ε)⌋` also satisfies
  `ε < 1 / (2N)` (`solvesPD_floor_of_avgEstimatesPhase`).
- **Explicit non-asymptotic bounds and Section 4 query count**:
  All asymptotic `Ω(·)` and `O(·)` statements in Theorem 1.1, Theorem 1.2, Theorem 3.1,
  Theorem 3.2, Corollary 3.3, and Corollary 3.4 are formalized with explicit constants and
  non-asymptotic companion bounds (`p * N - 1 ≤ q`, `p / ε ≤ 4 * (q + 1)` for all `q ≥ 0`, and
  `p / ε ≤ 8 * q` for `q ≥ 1`). In Section 4 (`main.tex:1115-1132`), implementing the
  controlled-add `∑_{y ∈ [N]} |y⟩⟨y|_O ⊗ (c-U)^y` uses `q = N - 1` oracle queries (since
  `y ≤ N - 1`), matching Theorem 3.2's tight bound `(q + 1) / N = 1` with exact probability `1`
  (`qpeAlg_pdSuccessProb` and `qpeAlg_full_solvesPD_one`).
