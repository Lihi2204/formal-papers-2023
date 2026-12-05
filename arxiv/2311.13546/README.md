# Enigma: Application-Layer Privacy for Quantum Optimization on Untrusted Computers

Lean 4 (`v4.36.0`) formalization of the mathematical theory of **Enigma** (Enigma-I, Enigma-II,
and Enigma-III) from `arXiv:2311.13546` (`main.tex`). All
declarations reside in `namespace Papers.arxiv_2311_13546` and are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Enigma: Application-Layer Privacy for Quantum Optimization on Untrusted Computers*
- **Author(s)**: Ramin Ayanzadeh, Ahmad Mousavi, Amirhossein Basareh, Narges Alavisamani, Kazem Taram
- **Copyright**: Copyright © 2023 Ramin Ayanzadeh, Ahmad Mousavi, Amirhossein Basareh, Narges Alavisamani, Kazem Taram (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.13546 (`arXiv:2311.13546`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical models, equivalence transformations, recovery guarantees,
regularization theorems, and keyspace/overhead bounds presented in Sections 2–6 of
`main.tex` (`arXiv:2311.13546`). Empirical hardware and simulator
benchmarks on IBM Brisbane / Qiskit (`fig:e1_trainability_fidelity`, `fig:e2_circ_prop`,
`fig:e2_trainability_fidelity`, `fig:e3_circ_prop`, `fig:e3_trainability_fidelity`) are
experimental measurements outside the formal proof scope.

Upstream libraries reused directly:
- `Mathlib.Combinatorics.SimpleGraph.{Basic,Finite,DegreeSum}` (`SimpleGraph`, `IsRegularOfDegree`, `sum_degrees_eq_twice_card_edges`)
- `Mathlib.Data.Matrix.Block` (`Matrix.fromBlocks`, `Matrix.dotProduct_block`, `Matrix.fromBlocks_mulVec`)
- `Mathlib.LinearAlgebra.Matrix.Permutation` (`Equiv.Perm.permMatrix`)
- `PaperLib.LinearAlgebra.Matrix.NonnegCyclic` (`Matrix.IsPermutationMatrix`)
- `PaperLib.Combinatorics.SimpleGraph.ErdosGallai` (`SimpleGraph.IsErdosGallai`, `SimpleGraph.isErdosGallai_iff_isGraphical`)

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2311_13546.lean](Papers/arxiv_2311_13546/) | Public re-export umbrella for the package |
| [Defs.lean](Papers/arxiv_2311_13546/Defs.lean) | Spin/binary vectors, Ising Hamiltonian (`eqn:Ising`), QUBO quadratic form (`eqn:x_A_x`), spectral gap, AR & RAR (`eqn:AR`, `eqn:RAR`) |
| [EnigmaI.lean](Papers/arxiv_2311_13546/EnigmaI.lean) | Enigma-I spin flips & stretching (`sec:e1`, `eqn:e2_stretching`), spectrum/minima/gap/AR preservation, keyspace (`eqn:e1_attack_complexity`), zero-field remark |
| [IsingQubo.lean](Papers/arxiv_2311_13546/IsingQubo.lean) | Bidirectional linear equivalence and round-trip identities between canonical Ising Hamiltonians and symmetric QUBO matrices (`sec:e2`, `sec:qubo_to_ising`) |
| [EnigmaII.lean](Papers/arxiv_2311_13546/EnigmaII.lean) | Block-matrix decoy augmentation (`eqn:A_tilde`), recovery conditions (`sec:successful_recovery`), permutation invariance, end-to-end Enigma-II recovery, roulette-wheel weights (`sec:decoy_weights`), keyspace (`eqn:e2_attack_complexity`), complete-graph preservation, `m / n → 0` |
| [EnigmaIII.lean](Papers/arxiv_2311_13546/EnigmaIII.lean) | Full Erdős–Kelly (1963) necessary & sufficient regularization theorem (`sect:enigma_3`), minimal decoy count & `m ≤ n` bound, residual-risk degree bound, end-to-end Enigma-III regularization & recovery, 4-qubit Dragon-graph non-vacuity witness (`fig:e3_example`) |

## Main Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2311_13546.*`) |
| :--- | :--- |
| Eq. (1) `eqn:Ising` (`main.tex:275-281`) | `IsingHamiltonian`, `IsingHamiltonian.eval`, `IsingHamiltonian.problemGraph` |
| Eqs. (2)–(3) `eqn:AR`, `eqn:RAR` (`main.tex:420-432`) | `approxRatio_le_one`, `approxRatio_eq_one_iff`, `restrictedApproxRatio_le_one` |
| Section 4.3 Spin flips (`main.tex:520-541`) | `enigmaIFlip`, `eval_enigmaIFlip`, `energyMultiset_enigmaIFlip`, `isGlobalMin_enigmaIFlip_iff` |
| Section 4.4 Stretching `eqn:e2_stretching` (`main.tex:558-570`) | `enigmaI`, `isGlobalMin_enigmaI_iff`, `spectralGap_enigmaI`, `spectralGap_le_enigmaI_defaultScale` |
| Section 4.5 Decryption `sec:e1_decoding` (`main.tex:575-579`) | `decryptDist`, `expectedEnergy_enigmaI_eq_mul_decryptDist`, `approxRatio_enigmaI` |
| Section 4.7–4.8 Keyspace & `h = 0` (`main.tex:603-625`) | `card_targetSubsets_of_card`, `card_targetSubsets`, `enigmaI_linear_zero_eq_zero` |
| Section 5.2 & 5.7 Ising ↔ QUBO (`main.tex:761-771`, `921-925`) | `eval_ising_eq_quboEval`, `eval_quboToIsing`, `isGlobalMin_ising_iff_qubo`, `quboToIsing_isingToQubo`, `isingToQuboMatrix_quboToIsing` |
| Section 5.3–5.4 Decoy augmentation & recovery (`eqn:A_tilde`, `sec:successful_recovery`, `main.tex:785-853`) | `quboEval_augmentMatrix`, `isQuboGlobalMin_augmentMatrix_of_sufficient`, `isQuboGlobalMin_primary_of_augmentMatrix`, `isQuboGlobalMin_augmentMatrix_nonneg_recovery`, `isQuboGlobalMin_decoy_eq_zero_of_pos_diag` |
| Section 5.5 Roulette-wheel weights (`sec:decoy_weights`, `main.tex:883-888`) | `rouletteInverseWeight`, `rouletteInverseProb`, `rouletteInverseProb_spec` |
| Section 5.6–5.8 Permutation & end-to-end Enigma-II (`main.tex:893-938`) | `permMatrix_isPermutationMatrix`, `quboEval_permuteQubo`, `isQuboGlobalMin_permuteQubo_iff`, `enigmaII_recovery`, `enigmaII_encode_isGlobalMin` |
| Section 5.10–5.12 Keyspace, complete graph, `m / n → 0` (`eqn:e2_attack_complexity`, `main.tex:959-992`) | `card_enigmaII_keyspace`, `enigmaII_complete_graph_preserved`, `enigmaII_relative_overhead_tendsto_zero` |
| Section 6.2–6.3 Erdős–Kelly regularization (`sect:enigma_3`, `main.tex:1097-1130`) | `erdos_kelly_regularization_iff`, `isErdosKellyAdmissible_int_iff`, `minRegularizationDecoys_le_card`, `minRegularizationDecoys_maxDegree_le_card`, `enigmaIII_regular_and_recovery` |
| Section 6.7 Residual-risk degree bound (`main.tex:1218`) | `degree_le_of_hasRegularExtension`, `maxDegree_le_of_hasRegularExtension` |
| Figure 12 Dragon-graph benchmark & joint non-vacuity (`fig:e3_example`, `main.tex:1090`) | `dragonGraph`, `dragonGraph_minRegularizationDecoys`, `enigma_nonvacuity_witness` |

## Formalization Notes

1. **Enigma-I stretching precision count (`main.tex:614-616`, `arXiv:2311.13546`)**:
   In Section 4.7, after observing that most stretching values `τ` fall in `[1, 4]` (interval
   length `4 - 1 = 3`), the text prints the precision-`α` search count as `1 / (3 * α)` while
   immediately evaluating `α = 1% = 1/100` as `300` combinations. Dividing an interval of length
   `3` into step size `α` gives `(4 - 1) / α = 3 / α` (which equals `300` at `α = 1/100`), whereas
   `1 / (3 * α)` evaluates to `100 / 3 ≠ 300` at `α = 1/100` and differs from `(4 - 1) / α` for
   all `α > 0`. This discrepancy and corrected formula are formally witnessed in
   `Papers.arxiv_2311_13546.enigmaI_precision_formula_discrepancy`.

2. **Enigma-III linear search range `[0, n]` (`main.tex:1121`, `arXiv:2311.13546`)**:
   Section 6.2 states that linear search over `m ∈ [0, n]` finds the minimal admissible decoy
   count. We prove that this upper bound `minRegularizationDecoys G d* ≤ n` holds unconditionally
   whenever `d* < n`, and in particular for the canonical target degree `d* = Δ(G)` on any
   nonempty graph (`minRegularizationDecoys_le_card`, `minRegularizationDecoys_maxDegree_le_card`).
   For an arbitrary target degree `d* ≥ n`, the minimal decoy count can strictly exceed `n`
   (witnessed by `minRegularizationDecoys_gt_card_example` on the 1-vertex edgeless graph with
   `d* = 2`, where `m_min = 2 > 1`), while an admissible `m ≤ max(n, d* + 1) + 1` always exists
   (`exists_isErdosKellyAdmissible`).

3. **Decoy-variable optimality under `B ≥ 0, C ≥ 0` (`main.tex:844-853`, `arXiv:2311.13546`)**:
   Nonnegativity of `B` and `C` suffices for `y* = 0` to satisfy the sufficient conditions of
   Section 5.4 and guarantees that every global minimizer `[x̂; ŷ]` of the augmented QUBO recovers
   an optimal primary assignment `x̂` (`isQuboGlobalMin_augmentMatrix_nonneg_recovery`). If `C`
   further has strictly positive diagonal entries (`∀ j, 0 < C j j`), then `ŷ = 0` is enforced
   uniquely across all global minimizers (`isQuboGlobalMin_decoy_eq_zero_of_pos_diag`).
