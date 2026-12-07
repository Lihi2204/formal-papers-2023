# Efficient Application of the Factorized Unitary Coupled-Cluster Ansatz via LCU (`arXiv:2302.08679`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical identities, Jordan–Wigner Pauli expansions,
`Prepare` and `Select(U)` quantum circuits, Pauli-group structure, oblivious amplitude
amplification (OAA) analysis, and cubic CNOT gate-count scaling from Luogen Xu and J. K.
Freericks, *Efficient application of the factorized form of the unitary coupled-cluster ansatz
for the variational quantum eigensolver algorithm by using linear combination of unitaries*
(`arXiv:2302.08679`).

## Source & Attribution

- **Title**: *Efficient application of the factorized form of the unitary coupled-cluster ansatz for the variational quantum eigensolver algorithm by using linear combination of unitaries*
- **Author(s)**: Luogen Xu, J. K. Freericks
- **Copyright**: Copyright © 2023 Luogen Xu, J. K. Freericks (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.08679 (`arXiv:2302.08679v1`); DOI: https://doi.org/10.3390/sym15071429
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on canonical `Mathlib`, `CslibFrontier`, and `PaperLib` carriers:

- Quantum circuits, gates, Pauli matrices, tensor products, and LCU primitives:
  `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`,
  `Cslib.Quantum.Circuit.matrix`, `Cslib.Quantum.Circuit.eval`, `Cslib.Quantum.Circuit.run`,
  `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.not`, `Cslib.Quantum.Gate.pauliZ`,
  `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.ket`,
  `PaperLib.QuantumInformation.piKronecker` (`Cslib.Tensor.piKronecker`),
  `PaperLib.QuantumInformation.qubitEmbedMat`, `PaperLib.QuantumInformation.lcuSelect`, and
  `Matrix.IsHermitian.mem_unitaryGroup_of_mul_self` (via
  `CslibFrontier.Computability.Circuit.Quantum.{Basic,PhaseGates}`,
  `CslibFrontier.Foundations.Quantum.{Pauli,Clifford,Measurement}`,
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup`, and
  `PaperLib.LinearAlgebra.QuantumInformation.{QubitGates,LinearCombinationUnitaries}`).
- Matrix exponential, unitary groups, Kronecker products, and finite-dimensional algebra:
  `NormedSpace.exp`, `Matrix.unitaryGroup`, `Matrix.kroneckerMap`.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2302_08679` under
[`Papers/arxiv_2302_08679/`](Papers/arxiv_2302_08679/):

| Module | Paper Section | Key Formalized Results |
|---|---|---|
| `SU2Identity.lean` | Sec. 2.1 (Eqs. 13–17) | `FermionicCAR`, `uccGenerator_sq`, `uccGenerator_cube`, `su2_commutator_{xy,yz,zx}`, `uccFactor_exp_eq`, `uccFactor_exp_add`, `uccFactor_exp_periodic`, `uccFactor_mem_unitaryGroup` |
| `JordanWigner.lean` | Sec. 2.2 (Eqs. 18–20) | `pauliY`, `PauliLetter`, `tensorMat`, `pauliStringMat`, `pauliXOp`, `pauliYOp`, `pauliZOp`, `jwCAR`, `jwNumber_eq`, `uccGenerator_cube_literal_ne` |
| `PauliExpansion.lean` | Sec. 2.2 (Eq. 21 & rank `n`) | `jwRankN_generator_eq_sum`, `jwRankN_projector_eq_sum`, `jwRankN_uccFactor_eq_sum`, `jwUCCD_eq_eq17` |
| `PauliNorms.lean` | Secs. 2.2–2.3, 3.1 | `uccPauliCoeff`, `uccPauliL1Norm`, `uccPauliCoeff_l2_norm_sq`, `uccPauliL1Norm_eq`, `uccPauliL1Norm_double_pi_div_two_gt_two`, `uccPauliL1Norm_le_two_of_abs_le_pi_div_four`, `uccPauliL1Norm_le_two_add_sqrt_two` |
| `LCU.lean` | Sec. 2.3 (Eqs. 22–25) | `lcuSelectMatrix_mulVec_ket`, `lcuWalk_blockEncode`, `lcuWalk_symm_blockEncode`, `oaa_oneStep_matrix_eq`, `oaa_oneStep_exact_of_eq_two`, `oaa_oneStep_literal_s_le_two_false`, `oaa_padded_oneStep_exact` |
| `PrepareGates.lean` | Sec. 3.1 (Tables 2–3) | `gateRX`, `gateRY`, `multiCtrlGate`, `ctrlHadamardLayer`, `prepareModule`, `hierarchicalPrepareCircuit`, `hierarchicalPrepareCircuit_run_zero` |
| `PrepareCircuit.lean` | Sec. 3.1 (Eqs. 26–31, Tables 1–3) | `paperPrepareAngles_double_eq`, `paperPrepareCircuit_run_zero`, `paperPrepare_symmetric_lcu_ne_ucc`, `lcuPrepareCircuitL`, `lcuPrepareCircuitR`, `lcuPrepareCircuit_conj_mul_eq` |
| `PauliGroups.lean` | Sec. 3.3 (Eqs. 33–48, Tables 8–12) | `pauliGroupG1_card`, `pauliGroupG2_card`, `pauliGroup_commute_same`, `pauliGroup_anticommute_cross`, `adjacentZDiff_occ_parity`, `adjacentZDiff_vir_parity`, `adjacentZDiff_bijective`, `doubleGroup_projective_relations`, `doubleGroupPrime_eq28_eq30_literal_ne`, `tripleGroup_eq11_eq12_literal_false`, `tripleGroup_repaired_relations` |
| `ArbitraryOrbitals.lean` | Secs. 2.2, 3.2 (general orbitals) | `activeOfOccVir`, `isOccMask`, `occVirPhaseBool`, `jwRankN_generator_eq_sum_of_disjoint`, `jwRankN_projector_eq_sum_of_disjoint`, `jwRankN_uccFactor_eq_sum_of_disjoint`, `rankNIZSignGen_adjacentZDiff`, `rankNXYSignGen_flip0` |
| `SelectCircuit.lean` | Sec. 3.2 (Eq. 32, Tables 4–7) | `paperSelectDoubleCircuit`, `paperSelectDouble_table7_eval`, `paperSelectDouble_mismatch_eq17`, `selectRankNCircuit`, `selectRankNCircuit_matrix_eq_lcuSelect`, `selectRankNCircuitGen`, `selectRankNCircuitGen_matrix_eq_lcuSelect` |
| `LCUUCC.lean` | Secs. 2–3 (end-to-end) | `sum_uccPauliCoeff_smul_rankNSelect`, `ucc_lcu_blockEncoding`, `ucc_lcu_oaa_exact_small_angle`, `ucc_lcu_oaa_exact_all_angles`, `ucc_lcu_oaa_circuit_all_angles`, `*_of_disjoint` |
| `GateCounts.lean` | Secs. 3.1 & 3.4 (Eq. 49) | `prepareCnotSum_eq_closedForm`, `totalLcuCnot_eq_closedForm`, `totalLcuCnot_lt_exp_of_ge_nine`, `totalLcuCnot_gt_exp_eight`, `prepareCircuit_arity_gate_counts`, `selectRankNCircuit_gate_counts`, `selectRankNCircuitGen_gate_counts`, `ucc_lcu_nondegenerate_witness`, `ucc_lcu_nonHF_witness` |

## Formalization Notes

During formal verification of `main.tex` (`arXiv:2302.08679v1`),
five localized discrepancies were identified in intermediate identities and explicit circuit
tables. In every case, the paper's underlying mathematical framework is sound: we formalize
both a compiling counterexample to the literal statement and a sharp repair that yields an
exact end-to-end LCU-UCC quantum circuit for arbitrary rank `n ≥ 1` and arbitrary injective
mutually disjoint occupied and virtual orbital tuples `occ, vir : Fin n → Fin N` (including
non-Hartree–Fock interleaved orbital orderings, verified end-to-end in `ucc_lcu_nonHF_witness`).

1. **Sign in the cubic UCC generator identity (Sec. 2.1, Eq. (15), `main.tex:142`)**:
   The text displays $(\hat{A} - \hat{A}^\dagger)^3 = \hat{A} - \hat{A}^\dagger$, omitting the
   minus sign needed for Eq. (17) to produce $\sin\theta$ rather than
   $\sinh\theta$. We disprove the unsigned equation on the concrete 2-orbital Jordan–Wigner
   realization (`Papers.arxiv_2302_08679.uccGenerator_cube_literal_ne`) and prove the corrected
   identity $(\hat{A} - \hat{A}^\dagger)^3 = -(\hat{A} - \hat{A}^\dagger)$ for all ranks `n ≥ 1`
   (`Papers.arxiv_2302_08679.FermionicCAR.uccGenerator_cube`), from which Eq. (17) follows verbatim
   (`Papers.arxiv_2302_08679.FermionicCAR.uccFactor_exp_eq`).

2. **Single-step OAA exactness and the Pauli $\ell_1$-norm bound (Sec. 2.3, Eq. (24),
   `main.tex:192–195`)**:
   - The unpadded single-step OAA operator $-WRW^\dagger RW$ implements $U$ exactly when $s = 2$
     (`Papers.arxiv_2302_08679.oaa_oneStep_exact_of_eq_two`), but fails for $0 < s < 2$ (e.g.,
     at $s = 1$ it outputs $-U$ rather than $+U$, proved in
     `Papers.arxiv_2302_08679.oaa_oneStep_literal_s_le_two_false`). Adding one padding ancilla
     qubit rotated by `paddingRotation s` restores exact single-step OAA for every $0 < s \le 2$
     (`Papers.arxiv_2302_08679.oaa_padded_oneStep_exact`).
   - The exact Pauli $\ell_1$-norm of a rank-$n$ UCC factor is
     $s_{\mathrm{Pauli}}(n,\theta) = 1 + (1 - 2^{-(2n-2)})(1 - \cos\theta) + |\sin\theta|$
     (`Papers.arxiv_2302_08679.uccPauliL1Norm_eq`), rather than $\cos\theta + \sin\theta \le 2$.
     At $n = 2, \theta = \pi/2$ we have $s_{\mathrm{Pauli}} = 11/4 > 2$
     (`Papers.arxiv_2302_08679.uccPauliL1Norm_double_pi_div_two_gt_two`). We prove the sharp
     small-angle bound $s_{\mathrm{Pauli}}(n,\theta) \le 2$ for $|\theta| \le \pi/4$
     (`Papers.arxiv_2302_08679.uccPauliL1Norm_le_two_of_abs_le_pi_div_four`), the global bound
     $s_{\mathrm{Pauli}}(n,\theta) \le 2 + \sqrt{2}$
     (`Papers.arxiv_2302_08679.uccPauliL1Norm_le_two_add_sqrt_two`), exact 1-step padded OAA
     for $|\theta| \le \pi/4$ (`Papers.arxiv_2302_08679.ucc_lcu_oaa_exact_small_angle` and
     `Papers.arxiv_2302_08679.ucc_lcu_oaa_exact_small_angle_of_disjoint`), and exact 4-step
     `OAA^4` composition via 4-fold angle splitting for arbitrary $\theta \in \mathbb{R}$
     (`Papers.arxiv_2302_08679.ucc_lcu_oaa_exact_all_angles`,
     `Papers.arxiv_2302_08679.ucc_lcu_oaa_circuit_all_angles`, and
     `Papers.arxiv_2302_08679.ucc_lcu_oaa_exact_all_angles_of_disjoint`).

3. **`Prepare` amplitudes versus Eq. (22) (Secs. 2.3 & 3.1, Tables 1–3, Eqs. (26)–(31),
   `main.tex:184, 207–242`)**:
   The circuit of Tables 1–3 with rotation angles Eqs. (26)–(31) prepares the linear amplitudes
   $\sum_x \alpha_x \ket{x}$ (`Papers.arxiv_2302_08679.paperPrepareCircuit_run_zero`) rather than
   the square-root amplitudes $\sum_x \sqrt{\alpha_x / s}\ket{x}$ required by Eq. (22). Inserting
   it into the symmetric walk $(B^\dagger \otimes I)\,\mathrm{Select}(U)\,(B \otimes I)$ produces
   real weights $|\alpha_x|^2 = 1/64$ instead of $(i/8)/s$ on the $XY$ terms
   (`Papers.arxiv_2302_08679.paperPrepare_symmetric_lcu_ne_ucc`). Using the exact same Table 2–3
   hierarchical circuit architecture with square-root angles (`lcuPrepareCircuitL` and
   `lcuPrepareCircuitR`) recovers $\overline{(B_L)_{x,0}}(B_R)_{x,0} = \alpha_x / s_{\mathrm{Pauli}}$
   for all `n ≥ 1` and `θ ∈ ℝ` (`Papers.arxiv_2302_08679.lcuPrepareCircuit_conj_mul_eq`).
   Minor exposition notes: the abstract (`main.tex:66`) mentions $n + 2$ ancillas while the body
   (`main.tex:238, 477`) uses $2n$ ancillas (coinciding at $n = 2$), and the $k = 1$ summand in
   `main.tex:244` writes $2n$ (counting the $2n$ 1-controlled gates, whereas $2n - 1$ `CH` gates
   at 1 CNOT plus 1 `CR_Y` gate at 2 CNOTs equals $2n + 1$).

4. **Literal rank-2 `Select(U)` index and sign alignment (Sec. 3.2, Tables 4, 6, 7, `main.tex:286–361`)**:
   The literal Tables 4 and 6 circuit generates all 16 unsigned Pauli strings listed in Table 7
   (`Papers.arxiv_2302_08679.paperSelectDouble_table7_eval`), except that $\ket{0000}$ maps to
   $+IZZI \neq IIII$ (placing $IIII$ on $\ket{0100}$ rather than $\ket{0000}$, where `Prepare`
   encodes $1 + (\cos\theta - 1)/8$) and $\ket{1000}$ maps to $+YXXX$ rather than $-YXXX$ in Eq.
   (21) (`Papers.arxiv_2302_08679.paperSelectDouble_mismatch_eq17`). Our general rank-$n$
   circuit `Papers.arxiv_2302_08679.selectRankNCircuit` (and its arbitrary-orbital generalization
   `Papers.arxiv_2302_08679.selectRankNCircuitGen`) removes the redundant anti-controlled
   $IZ$ initialization and appends single-qubit ancilla $Z$ gates at occupied/virtual parity
   boundaries (collapsing to wire $n$ for Hartree–Fock ordering, zero extra CNOTs), realizing all
   $2^{2n}$ signed Pauli strings in both the $IZ$ and $XY$ sectors exactly for arbitrary disjoint
   occupied and virtual orbital tuples
   (`Papers.arxiv_2302_08679.selectRankNCircuit_matrix_eq_lcuSelect`,
   `Papers.arxiv_2302_08679.selectRankNCircuitGen_matrix_eq_lcuSelect`,
   `Papers.arxiv_2302_08679.ucc_lcu_blockEncoding`,
   `Papers.arxiv_2302_08679.ucc_lcu_blockEncoding_of_disjoint`, and
   `Papers.arxiv_2302_08679.selectRankNCircuitGen_gate_counts`).

5. **Pauli-group index typos in Section 3.3 (Eqs. (34), (36), (42), (44), `main.tex:367–371, 407–409, 441`)**:
   - At rank 2, with $G'_{11} = IZ$, $G'_{12} = ZI$, $G'_{21} = II$, $G'_{22} = ZZ$, Eqs. (34) and
     (36) swap the roles of $G'_{21}$ and $G'_{22}$
     (`Papers.arxiv_2302_08679.doubleGroupPrime_eq28_eq30_literal_ne`).
   - At rank 3, literal Eqs. (42) and (44) violate $(ZZI)^2 = (IZZ)^2 = I$
     for distinct group elements (`Papers.arxiv_2302_08679.tripleGroup_eq11_eq12_literal_false`);
     swapping the reversed arrow directions restores all 24 projective relations simultaneously on
     `tripleG` (`Papers.arxiv_2302_08679.tripleGroup_repaired_relations`).
   - Minor exposition notes: Table 11 (`main.tex:441`) prints $G'_{13} G'_{23}$ in row $G'_{13}$,
     column $G'_{12}$ (a typo for $G'_{13} G'_{12}$), and `main.tex:477` indexes the inter-pair JW
     gap sum up to $2n - 2$ (coinciding with the $n$ odd-parity gaps at $n = 2$) while omitting
     the reflection $R$ gates from the displayed CNOT sum.
