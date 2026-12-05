# Coded Matrix Computations for D2D-enabled Linearized Federated Learning (`arXiv:2302.12305v1`)

## Formalization Notes

1. **Algorithm 1, Line 4 (`icassp_sub_edited.tex`, line 260, )**:
   - **Compiled text**: Line 4 of Algorithm 1 defines the index set for active client $W_i$ ($0 \le i \le k_A - 1$) as
     $$T_i = \{i + 1, \dots, i + \omega_A - 1\} \pmod{k_A},$$
     which has cardinality $\omega_A - 1 = s$ and omits client $W_i$'s own locally generated block-column index $i$.
   - **Mathematical issue**: With this literal $s$-element set, every submatrix $\tilde{\mathbf{A}}_j$ has weight $s$ rather than $\omega_A = s + 1$. When $s = 0$, $T_i = \emptyset$, so no client computes anything; when $k_A = 2$ active clients and $s = 1$ passive client ($n = 3$, $\omega_A = 2$), active client $W_0$ and passive client $W_2$ both have literal window $T_0^{\mathrm{lit}} = T_2^{\mathrm{lit}} = \{1\}$, so the surviving subset $\mathcal{C} = \{W_0, W_2\}$ of size $k_A = 2$ has $|T_0^{\mathrm{lit}} \cup T_2^{\mathrm{lit}}| = |\{1\}| = 1 < 2$, violating Hall's marriage condition (`Papers.arxiv_2302_12305.literalSupportWindow_hall_fails_example`).
   - **Resolution**: In the surrounding prose (`icassp_sub_edited.tex`, lines 273 and 291) and in Example 1 (`homogen_12_edited.tex`, Fig. 1), active client $W_i$ receives $\mathbf{A}_j$ from $W_j$ for $j \in \{i + 1, \dots, i + \omega_A - 1\} \pmod{k_A}$ and combines them with its own local block-column $\mathbf{A}_i$, so the full support window is
     $$T_i = \{i, i + 1, \dots, i + \omega_A - 1\} \pmod{k_A}$$
     of cardinality $\omega_A = s + 1$ (`Papers.arxiv_2302_12305.supportWindow`).

## Source & Attribution

- **Title**: *Coded Matrix Computations for D2D-enabled Linearized Federated Learning*
- **Author(s)**: Anindya Bijoy Das, Aditya Ramamoorthy, David J. Love, Christopher G. Brinton
- **Copyright**: Copyright © 2023 Anindya Bijoy Das, Aditya Ramamoorthy, David J. Love, Christopher G. Brinton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.12305 (`arXiv:2302.12305v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, constructions, lemmas, remarks, examples, and theorems in `arXiv:2302.12305v1` (`icassp_sub_edited.tex` and included TikZ figures `homogen_12_edited.tex` and `hetero_7_edited.tex`), placed inside `namespace Papers.arxiv_2302_12305` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Homogeneous D2D coded matrix-vector multiplication (Section 3)**: Cyclic support windows $T_i = \{i, i+1, \dots, i+s\} \bmod k_A$ of weight $\omega_A = s + 1$, D2D fan-out $s$, block-access fraction $(s+1)/k_A$, cyclic interval union bound, Hall's marriage condition and perfect matching for any $k_A$ responding clients, Algorithm 1 encoding/decoding, Schwartz–Zippel straggler resilience over finite alphabets and infinite fields including $\mathbb{R}$ (Theorem 1), and the $n = 12, k_A = 10, s = 2$ system (Example 1 / Fig. 1).
- **Heterogeneous D2D coded matrix-vector multiplication (Section 4)**: Virtual-client splitting of heterogeneous nodes with capabilities $c_{ij} \ge 1$ into $\bar{k}_A = \sum_{i=0}^{k_A-1} c_{ij}$ virtual active and $\bar{s} = \sum_{i=k_A}^{n-1} c_{ij}$ virtual passive clients, processing-time equalization, transpose matrix-vector product equivalence (Theorem 2(a)), straggler resilience to any $\bar{s}$ virtual client failures (Theorem 2(b)), physical straggler tolerance bounds (Remark 2), and the $n = 7$ heterogeneous system (Example 2 / Fig. 2).
- **Formalization notes**: An off-by-one index omission in Algorithm 1 line 4 (`T_i = {i+1, ..., i + \omega_A - 1} (mod k_A)` instead of `{i, ..., i + \omega_A - 1} (mod k_A)`) is documented in `## Formalization Notes` together with a formal counterexample (`literalSupportWindow_hall_fails_example`).
- **Empirical experiments (Section 5)**: The wall-clock execution times measured on Amazon EC2 instances in Section 5 / Fig. 3 are empirical hardware benchmark curves rather than formal mathematical propositions; the theoretical data-access fractions (`3/10`, `4/7`, `3/7`) and straggler-tolerance guarantees associated with those systems are formally proved.

## Module Map

| Module | Source Correspondence | Main Declarations (`Papers.arxiv_2302_12305`) |
|:--- |:--- |:--- |
| [`Papers/arxiv_2302_12305.lean`](Papers/arxiv_2302_12305/) | Root export umbrella | Re-exports `CyclicWindow`, `HomogeneousScheme`, and `HeterogeneousScheme` |
| [`CyclicWindow.lean`](Papers/arxiv_2302_12305/CyclicWindow.lean) | Sec. 3 cyclic support windows $T_i$, fan-out, Hall matching, Alg. 1 line 4 typo | `windowWeight`, `supportWindow`, `card_supportWindow`, `card_activeReceiversOfBlock_eq`, `client_block_access_fraction`, `card_biUnion_supportWindow_ge`, `hall_cond_kA_clients`, `exists_bijective_matching_kA_clients`, `literalSupportWindow_hall_fails_example` |
| [`HomogeneousScheme.lean`](Papers/arxiv_2302_12305/HomogeneousScheme.lean) | Eq. (1), Alg. 1, Theorem 1 (`thm:matvec`), Example 1 / Fig. 1 | `assembleBlockColumns`, `encodingMatrix`, `subEncodingMatrix`, `decodeBlockProducts_eq_uncoded`, `recover_assembleBlockColumns_transpose_mulVec`, `det_subEncodingMatrixPoly_ne_zero`, `exists_straggler_resilient_coding`, `exists_straggler_resilient_coding_infinite`, `example_homogeneous_12` |
| [`HeterogeneousScheme.lean`](Papers/arxiv_2302_12305/HeterogeneousScheme.lean) | Sec. 4, Theorem 2 (`thm:hetero`), Remark 2, Example 2 (`exmpl:hetero`) / Fig. 2 | `weightedFinEquiv`, `virtualActiveCount`, `virtualPassiveCount`, `hetero_processing_time_eq`, `assembleHeteroBlocks`, `heteroColumnEquiv`, `elementaryBlockColumns`, `hetero_transpose_mulVec_equiv`, `hetero_straggler_resilience`, `hetero_straggler_resilience_infinite`, `physical_straggler_tolerance_of_weight_le`, `example_hetero_7` |
