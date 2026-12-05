# Quantum Solutions to the Privacy vs. Utility Tradeoff (`arXiv:2307.03118`)

Lean 4 formalization of Sagnik Chatterjee and Vyacheslav Kungurtsev, *Quantum Solutions to the
Privacy vs. Utility Tradeoff* (`arXiv:2307.03118`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) inside namespace `Papers.arxiv_2307_03118`.

## Source & Attribution

- **Title**: *Quantum Solutions to the Privacy vs. Utility Tradeoff*
- **Author(s)**: Sagnik Chatterjee, Vyacheslav Kungurtsev
- **Copyright**: Copyright © 2023 Sagnik Chatterjee, Vyacheslav Kungurtsev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.03118 (`arXiv:2307.03118`, version `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0) for the Lean 4 formalization code and documentation.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Modules

The formalization models $n$-qubit quantum states on the canonical `PaperLib` computational-basis
Hilbert space `InformationTheory.Coding.QubitHilbert (Fin n)` (`EuclideanSpace ℂ (Fin n → ZMod 2)`)
and multi-qubit Pauli operators via `InformationTheory.Coding.PauliOp (Fin n)`, paired with
`TauCeti.Analysis.Matrix.EuclideanLin` (`Matrix.UnitaryGroup.toLinearIsometryEquiv`) and Mathlib's
Bochner integral and Haar measure on `Matrix.unitaryGroup (Fin n → ZMod 2) ℂ`.

- `Papers/arxiv_2307_03118/Defs.lean`: $n$-qubit state space `QubitState`, unit-state predicate
  `IsQuantumState`, computational basis `ket`, uniform superposition `plusState`, diagonal unitary
  constructor `diagUnitary`, binary phase oracle `phaseOracle`, binary phase state `phaseState`,
  Walsh--Hadamard unitary `hadamardOp`, quantum distinguishability measures (`pureFidelity`,
  `pureTraceDistance`, `swapTestProb`, `IsUnitarilyInvariantDistinguishability`), and unitary
  invariance theorems.
- `Papers/arxiv_2307_03118/PhaseConstructions.lean`: $Z$-twirl operator `zTwirl` (proved equal to
  `(InformationTheory.Coding.PauliOp.pauliZ x).toLin`), **Definition 1**
  (`QuantumTrapdoorFunction` and canonical QPRF instantiation `qprfQTF` with exact inversion),
  **Construction 1** (`peprsState`, commutation with `zTwirl`, and distinguishability preservation),
  and **Construction 2** (`rzTwirl`, `ppeprsState`, commutation with `phaseOracle`, closed-form
  feature-weighted inner product and fidelity $\prod_{i : x_i \neq x'_i} \cos^2(\theta_i / 2)$,
  and exact recovery of Construction 1 at $\theta_i = \pi$).
- `Papers/arxiv_2307_03118/BasisConstruction.lean`: unitary lifting `pauliLinearIsometryEquiv`
  of `InformationTheory.Coding.PauliOp`, global $n$-qubit Pauli alphabet
  $\mathcal{O} = \{I_n, X_n, Y_n, Z_n\}$ (`globalPauliOp`, `globalPauliUnitary`), Equation `(1)`
  (`beprsUnitary`, `beprsState`, `beprsBasisState`), and **Construction 3** distinguishability
  preservation.
- `Papers/arxiv_2307_03118/Security.lean`: unitarily invariant Haar state measures pushed forward
  from $U(2^n)$ (`haarStateMeasure`, `isUnitarilyInvariantMeasure_haarStateMeasure`), unitary
  invariance of PRS ensembles (`isPRS_map_unitary`), PRS security and single-state message hiding
  for Constructions 1--2 (`peprs_isPRS_of_base_isPRS`, `peprs_single_state_indistinguishable`,
  `ppeprs_isPRS_of_base_isPRS`, `ppeprs_single_state_indistinguishable`), single-unitary ($T = 0$)
  PRU-to-PRS reduction (`isPRS_of_isPRU`), exact same-key SWAP-test gap analysis for Remark 1
  (`same_key_swapTest_gap`), and unconditional non-degenerate 2-qubit joint-hypothesis witnesses
  (`witness_two_qubit_all_constructions`, `witness_prs_security_nonvacuity`).
- `Papers/arxiv_2307_03118.lean`: root re-export module.

## Source Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2307_03118.*`) |
| :--- | :--- |
| Section 2 (`main.tex:297-300`): $n$-qubit state, Haar measure, phase state $\ket{\psi}_r$ | `QubitState`, `IsQuantumState`, `phaseState`, `phaseState_eq_sum`, `isQuantumState_phaseState`, `haarStateMeasure`, `isUnitarilyInvariantMeasure_haarStateMeasure` |
| Section 2 (`main.tex:303-306`): PRS and PRU security predicates | `distinguishAdvantage`, `IsIndistinguishable`, `IsPRS`, `IsPRU` |
| Section 3 (`main.tex:311-321`): Unitary preservation of fidelity and distinguishability $\mathbb{D}$ | `pureFidelity`, `pureTraceDistance`, `IsUnitarilyInvariantDistinguishability`, `unitary_inner_eq`, `pureFidelity_unitary`, `pureTraceDistance_unitary`, `unitary_preserves_distinguishability` |
| Remark 1 (`main.tex:322-324`): CPA / encrypted-pair security boundary | `indistinguishable_of_isPRS`, `peprs_single_state_indistinguishable`, `ppeprs_single_state_indistinguishable`, `same_key_swapTest_gap` |
| Definition 1 (`main.tex:328-331`): Quantum Trapdoor Function (QTF) | `QuantumTrapdoorFunction`, `zTwirl`, `zTwirl_eq_pauliOp_toLin`, `qprfQTF`, `peprs_invert` |
| Construction 1 (`main.tex:332-341`): Phase-Encoded PRS | `phaseEncodedState`, `peprsState`, `phaseEncodedState_eq_hadamardOp_ket`, `peprsState_eq_zTwirl_phaseState`, `peprs_preserves_distinguishability`, `peprs_isPRS_of_base_isPRS` |
| Construction 2 (`main.tex:343-352`): Parameterized Phase-Encoded PRS | `rzTwirl`, `paramPhaseEncodedState`, `ppeprsState`, `rzTwirl_comm_phaseOracle`, `ppeprsState_eq_rzTwirl_phaseState`, `ppeprs_preserves_distinguishability`, `inner_ppeprsState`, `pureFidelity_ppeprsState`, `pureFidelity_ppeprsState_pi`, `ppeprs_isPRS_of_base_isPRS` |
| Equation `(1)` (`main.tex:354-356`) & Construction 3 (`main.tex:357-365`): Basis-Encoded PRS | `globalPauliOp`, `globalPauliUnitary`, `beprsUnitary`, `beprsState`, `beprsBasisState`, `beprsState_zero`, `beprsState_succ`, `beprs_preserves_distinguishability`, `beprsBasis_preserves_distinguishability`, `isPRS_of_isPRU` |

## Formalization Notes

- **Scope of compiled source & PRU-to-PRS reduction (`isPRS_of_isPRU`)**: The compiled preprint
  `main.tex` (374 lines, with an empty appendix section) presents its results in prose around
  Definition 1, Constructions 1--3, Equation `(1)`, and Remark 1 without formal `theorem` or
  `proof` environments. All mathematical objects, algebraic identities, unitary
  distinguishability-preservation claims, exact QTF inversion, and single-state PRS security
  transfers stated in the compiled text are formalized under standard Lean axioms. For
  Equation `(1)` (`main.tex:353-356`), `isPRS_of_isPRU` proves the single-unitary ($T = 0$)
  PRU-to-PRS reduction ($U \ket{\phi}$ for a single PRU $U$), whereas the multi-round ($T \ge 1$)
  black-box-oracle PRS reduction for `beprsUnitary U T k` is an external result cited from
  Bouland et al. (2019) that is not proved in the paper and is not formalized here. Empirical
  training loops (step 4 of Constructions 1--3: training a discriminator and generator) and
  informal complexity remarks are outside the mathematical theorem scope.
- **Quantum Trapdoor Function convention (Definition 1, `main.tex:328-331`)**: In
  `Papers/arxiv_2307_03118/PhaseConstructions.lean`, `QuantumTrapdoorFunction` models `genTR : Tr`
  as a deterministic trapdoor value (rather than a randomized key-generation algorithm) and
  specializes `eval` to the $Z$-twirl operator `zTwirl`. The pseudorandom-state (PRS) security
  property of `genEV` is proved separately in `Papers/arxiv_2307_03118/Security.lean` rather than
  bundled inside the `QuantumTrapdoorFunction` structure.
- **Remark 1 and same-key unitary encryption (`main.tex:311-324`)**: Individual encrypted states
  $\ket{\mathrm{PRS}(x, k)}$ and $\ket{\mathrm{PRS}(x, k, \theta)}$ are proved $2\varepsilon$-indistinguishable
  across arbitrary inputs $x, x'$ whenever the base state is an $\varepsilon$-PRS
  (`peprs_single_state_indistinguishable`, `ppeprs_single_state_indistinguishable`). At the same
  time, because any same-key unitary encryption preserves inner products, the quantum SWAP test on
  a same-key pair $(U \ket{x_0}, U \ket{x_b})$ yields acceptance probability $1$ for $x_b = x_0$
  and $1/2$ for $x_b \neq x_0$ (`same_key_swapTest_gap`). This formalizes why Remark 1 restricts
  the discriminator to the encrypted pair $(\ket{g(x)}, \ket{g(x')})$ without a same-key
  chosen-plaintext encryption oracle.
- **Phase convention and Step 3 notation in Construction 2 (`main.tex:343-352`)**: The single-qubit
  rotation gate is modeled with the standard symmetric diagonal convention
  $RZ(\theta) = \mathrm{diag}(e^{-i\theta/2}, e^{i\theta/2})$, which commutes with every diagonal
  phase oracle (`rzTwirl_comm_phaseOracle`), yields real feature-weighted overlap
  $\prod_{i : x_i \neq x'_i} \cos(\theta_i / 2)$ (`inner_ppeprsState`), and specializes to
  Construction 1's pure-state fidelity at $\theta_i = \pi$ (`pureFidelity_ppeprsState_pi`). In
  addition, Step 3 of Construction 2 (`main.tex:349`) contains a minor typographical slip writing
  $\ket{\phi_x}$ and $\ket{\phi_{x'}}$ in place of the parameterized states $\ket{\phi_{x,\theta}}$
  and $\ket{\phi_{x',\theta}}$ prepared in Step 1; `ppeprsState` applies `phaseOracle f_k` to
  `paramPhaseEncodedState θ x` ($\ket{\phi_{x,\theta}}$) to produce $\ket{\mathrm{PRS}(x, k, \theta)}$.
- **Indistinguishability notion in Section 2 (`main.tex:303`)**: While the prose in `main.tex:303`
  briefly writes "information-theoretically indistinguishable" before immediately defining PRS
  indistinguishability against polynomially bounded quantum adversaries, `IsPRS` parameterizes
  indistinguishability over an explicit measurable distinguisher class `𝒜`, accommodating both
  computationally bounded and unbounded distinguisher families uniformly.
