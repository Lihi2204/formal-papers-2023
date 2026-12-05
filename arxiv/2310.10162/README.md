# Bent functions satisfying the dual bent condition and permutations with the $(\mathcal{A}_m)$ property (`arXiv:2310.10162v1`)

Lean 4 formalization of *Bent functions satisfying the dual bent condition and permutations with the $(\mathcal{A}_m)$ property* (`arXiv:2310.10162v1`) in `namespace Papers.«arxiv-2310.10162»` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Bent functions satisfying the dual bent condition and permutations with the $(\mathcal{A}_m)$ property*
- **Author(s)**: Alexandr Polujan, Enes Pasalic, Sadmir Kudin, Fengrong Zhang
- **Copyright**: Copyright © 2023 Alexandr Polujan, Enes Pasalic, Sadmir Kudin, Fengrong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.10162 (`arXiv:2310.10162v1`); arXiv math.CO (2023-10-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Notes

- All numbered definitions, lemmas, propositions, theorems, examples, and mathematical claims of `final_v3_dual-bent_CCDS-BFA_submission.tex` (`arXiv:2310.10162v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with five verified statement discrepancies repaired and witnessed by compiling counterexamples (see `## Formalization Notes` below).
- In Example 3, bentness and non-membership in $\mathcal{M}^{\#}$ (as well as the exact 40-monomial ANF match) are proved in Lean (`example45_gf8`, `example45_gf8_anf_matches_printed`); the parenthetical computer-algebra remark referencing [PPKZ2023] that $f \notin \mathcal{PS}^{\#}$ is not formalized (partial-spread $\mathcal{PS}^{\#}$ classification is not developed in this paper).
- Open Problems 1–4 and the three research questions in Section 6 are unsolved open problems rather than theorems and are not formalized as results.
- Remark 3(1) cites [Seberry94] for non-existence of quadratic APN permutations in even dimension (not needed for the proofs of Theorems 4.1–4.3); Remark 3(2) is heuristic commentary.

## Module Map

- **`Papers/arxiv-2310.10162.lean`**: Top-level umbrella re-exporting all ten modules.
- **`Papers/arxiv-2310.10162/Defs.lean`**: Canonical 4-concatenation (`concat4`, Eq. (1.1)), dual bent characterization (`isBentZMod2_concat4_iff`, [HPZ2019, Theorem III.1]), Definition 1 (`HasAmProperty`), Definition 2 (`HasPropertyP1`, `HasStrongPropertyP1`), component linear-structure predicates (`HasNoComponentLinearStructure`, `HasNoComponentLinearStructureField`), and homogeneous algebraic normal form degree (`IsHomogeneousOfDegree`, `IsWeaklyHomogeneousOfDegree`, `IsLinearZMod`, `isLinearZMod_iff_isWeaklyHomogeneous_one`).
- **`Papers/arxiv-2310.10162/MSubspace.lean`**: Lemma 1 (`dillon_criterion_mmCompletedClass`), canonical $\mathcal{M}$-subspace uniqueness under $(P_1)$ (`eq_canonicalMSubspace_of_hasPropertyP1`, [PPKZ2023, Theorem 3.1]), Proposition 3 (`exists_common_isMSubspace_of_concat4`), and Theorem 1.2 (`not_mem_mmCompletedClass_concat4_of_common_subspace_cond`, `not_mem_mmCompletedClass_concat4_of_sharing_subspace`).
- **`Papers/arxiv-2310.10162/SecondaryConstructions.lean`**: Lemma 2 (`piecewisePerm`, `piecewisePerm_symm`), Proposition 1 (`hasAmProperty_piecewisePerm`), Remark 2 (`hasAmProperty_iterPiecewise`), Theorem 1.1 (`isBentZMod2_concat4_maioranaMcFarlandField_zero_shift`), Theorem 2.1 (`isBentZMod2_concat4_equalMMForm_of_sum_eq_one`, `isBentZMod2_concat4_maioranaMcFarlandField_of_sum_eq_one`), and Proposition 2 (`sum_piecewiseBoolFun_piecewisePerm_symm`, `isBentZMod2_piecewise_equalMMForm_and_concat4`).
- **`Papers/arxiv-2310.10162/OutsideMM.lean`**: Repaired Theorem 3.1 (`not_mem_mmCompletedClass_concat4_equalMMForm`, `not_mem_mmCompletedClass_concat4_maioranaMcFarlandField`, and zero-shift specializations `not_mem_mmCompletedClass_concat4_equalMMForm_zero_shift`, `not_mem_mmCompletedClass_concat4_maioranaMcFarlandField_zero_shift`).
- **`Papers/arxiv-2310.10162/MonomialBent.lean`**: Theorem 4.1 (`monomialInvolution`, `hasAmProperty_monomialInvolution`), Proposition 4 (`isBentZMod2_concat4_monomialInvolution`), Theorem 4.2 (`trace_monomial_quad_*`, `trace_monomial_quad_has_nonzero_linearStructure_iff`), and Theorem 4.3 (`not_mem_mmCompletedClass_concat4_monomialInvolution`).
- **`Papers/arxiv-2310.10162/HomogeneousCubic.lean`**: Exact ANF coefficients of 4-concatenation (`anfCoeff_concat4`), Eq. (5.1) decomposition (`concat4_add_eq`), and Proposition 5 (`isHomogeneous_cubic_and_isBentZMod2_concat4_iff`, `isHomogeneous_cubic_and_isBentZMod2_concat4_iff_of_isHomogeneous`).
- **`Papers/arxiv-2310.10162/InversionAndErrata.lean`**: Algebraic $(P_1)$ and strong $(P_1)$ properties of finite-field inversion $y \mapsto y^{2^m - 2}$ (`hasPropertyP1_inv_pow`, `hasStrongPropertyP1_inv_pow`) and compiling counterexamples to unamended Theorem 3.1 on $\mathbb{F}_{2^5}$ (`theorem33_counterexample_gf32`) and Theorem 4.2's first sentence on $\mathbb{F}_{2^4}$ (`theorem43_counterexample_gf16`).
- **`Papers/arxiv-2310.10162/FieldExamples.lean`**: Repaired Example 2 on $\mathbb{F}_{2^4}$ (`example34_gf16_repaired`, `example34_gf16_printed_fails_dualBent`), Example 3 on $\mathbb{F}_{2^3}$ (`example45_gf8`, `example45_gf8_printed_coeffs_fail_dualBent`, `ex45PrintedANF`, `example45_gf8_anf_matches_printed`), and joint satisfiability of Theorem 1.2 (`theorem14_joint_satisfiability_example45_gf8`).
- **`Papers/arxiv-2310.10162/VectorExamples.lean`**: Example 1 (`example23_hasAm_and_bent`, `ex23S_ne_zero`), Remark 1 and direct proof of non-membership in $\mathcal{M}^{\#}$ (`remark25_unique_canonical_mSubspace`, `remark25_matrices_common_isMSubspace`, `remark25_theorem14_cond3_counterexample`, `example23_not_mem_mmCompletedClass`), and Remark 2 iterated family (`example23_iterPiecewise_family`).
- **`Papers/arxiv-2310.10162/HomogeneousCubicExample.lean`**: Example 4 (`ex52F1`, `ex52Q2`, `ex52Q3`, `ex52S`, `ex52MatrixA`, `ex52MatrixAInv`, `example52_homogeneous_cubic_bent`, `example52_not_mem_mmCompletedClass`).

### Shared `PaperLib` Prerequisites

- `PaperLib/Combinatorics/BooleanFunction/DirectionalDerivative.lean`: Boolean/vectorial derivatives, linear structures, $\mathcal{M}$-subspaces, integer Walsh–Hadamard transform, bent functions/duality, and extended-affine equivalence.
- `PaperLib/Combinatorics/BooleanFunction/MaioranaMcFarland.lean`: `equalBlockEquiv`, Maiorana–McFarland construction, $\mathcal{M}$ and $\mathcal{M}^{\#}$, and Dillon's criterion.
- `PaperLib/Combinatorics/BooleanFunction/TraceBridge.lean`: nondegeneracy of the finite-field trace over $\mathbb{F}_2$, trace-dual linear equivalence, and the finite-field Maiorana–McFarland bridge.
- `PaperLib/Combinatorics/BooleanFunction/CyclicSubgroupRigidity.lean`: binary popcount identities and cyclic subgroup-minus-one rigidity.
- `PaperLib/Combinatorics/BooleanFunction/MonomialLinearStructure.lean`: Charpin–Kyureghyan classification of linear structures of trace monomials over $\mathbb{F}_{2^m}$.

## Formalization Notes

Five statement discrepancies in `final_v3_dual-bent_CCDS-BFA_submission.tex` (`arXiv:2310.10162v1`) were identified during formalization, verified with compiling counterexamples under standard Lean axioms, and repaired with full proofs of all downstream results:

1. **Theorem 3.1 (`final_v3_dual-bent_CCDS-BFA_submission.tex:657`, `arXiv:2310.10162v1`)**:
   - *Note*: Theorem 3.1 assumes that $m > 3$, $\pi_1, \pi_2, \pi_3$ satisfy $(\mathcal{A}_m)$, $\pi_1, \pi_2, \pi_3$ and $\pi_1 + \pi_2$ have property $(P_1)$, the components of $\pi_1 + \pi_2$ admit no nonzero linear structures, and $h_1, h_2, h_3, s$ satisfy the dual bent condition, concluding $f = f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \notin \mathcal{M}^{\#}$. Without requiring $\pi_1 \ne \pi_3$ and $\pi_2 \ne \pi_3$, an $(m+1)$-dimensional $\mathcal{M}$-subspace of $f$ can contain an element $(v_1, 0, c_1, c_2)$ with $c_1 \ne 0$ and force $f \in \mathcal{M}^{\#}$.
   - *Counterexample*: On $F = \mathbb{F}_{2^5}$ ($m = 5 > 3$), take $\pi_1(y) = \pi_3(y) = y^{30}$, $\pi_2(y) = a y^{30}$ for $a \in \mathbb{F}_{2^5} \setminus \{0, 1\}$, $h_1 = h_2 = 0$, $h_3 = 1$, and $s = 1$ (so $\pi_4 = \pi_2$ and $h_4 = 0$). All stated hypotheses hold (including pointwise strong $(P_1)$ on $\pi_1, \pi_2, \pi_3, \pi_1 + \pi_2$), while $f \in \mathcal{M}^{\#}$ via the $6$-dimensional $\mathcal{M}$-subspace $(\mathbb{F}_2^5 \times \{0\} \times \{(0, 0)\}) \oplus \langle (0, 0, 1, 0) \rangle$. Formalized in `Papers.«arxiv-2310.10162».theorem33_counterexample_gf32` (`Papers/arxiv-2310.10162/InversionAndErrata.lean`).
   - *Repair*: Adding $\pi_1 \ne \pi_3$ and $\pi_2 \ne \pi_3$ yields the repaired statement proved in `Papers.«arxiv-2310.10162».not_mem_mmCompletedClass_concat4_equalMMForm` and its finite-field and zero-shift variants (`Papers/arxiv-2310.10162/OutsideMM.lean`).

2. **Example 2 (`final_v3_dual-bent_CCDS-BFA_submission.tex:731`, `arXiv:2310.10162v1`)**:
   - *Note*: Over $\mathbb{F}_{2^4}$ with $a^4 + a + 1 = 0$, $d = 14$, $\alpha_1 = a$, $\alpha_2 = a^2$, $\alpha_3 = a^4$, $\alpha_4 = a^8$, $h_1(y) = 0$, $h_2(y) = \mathrm{Tr}(y)$, and $h_3(y) = \mathrm{Tr}(a y)$, the printed formula $h_4(y) = \mathrm{Tr}(a^{13} y) + 1$ (giving $s(y) = \mathrm{Tr}(a^{11} y) + 1$) violates the dual bent inverse-sum condition $h_1(\pi_1^{-1}(y)) + h_2(\pi_2^{-1}(y)) + h_3(\pi_3^{-1}(y)) + h_4(\pi_4^{-1}(y)) = 1$.
   - *Counterexample*: Evaluating at $y = 1$ gives $\mathrm{Tr}(a^2 + a^5 + a^6) + 1 = \mathrm{Tr}(a^3 + a^2 + a) + 1 = 1 + 1 = 0 \ne 1$. Formalized in `Papers.«arxiv-2310.10162».example34_gf16_printed_fails_dualBent` (`Papers/arxiv-2310.10162/FieldExamples.lean`).
   - *Repair*: Replacing $a^{13}$ by $a^8$, i.e. $h_4(y) = \mathrm{Tr}(a^8 y) + 1$ (and $s(y) = \mathrm{Tr}(a^5 y) + 1$), satisfies $a^2 + a^5 + a^{16} = 0$ and gives a bent 10-variable function outside $\mathcal{M}^{\#}$ (`Papers.«arxiv-2310.10162».example34_gf16_repaired` in `Papers/arxiv-2310.10162/FieldExamples.lean`).

3. **Theorem 4.2 (`final_v3_dual-bent_CCDS-BFA_submission.tex:775`, `arXiv:2310.10162v1`)**:
   - *Note*: The first sentence of Theorem 4.2 (citing Charpin and Kyureghyan 2010, Theorem 5) states that for $\mathrm{wt}_H(s) = 2$ and nonzero $f(x) = \mathrm{Tr}(\delta x^s)$ on $\mathbb{F}_{2^m}$, $f$ has a nonzero linear structure if and only if $s = 2^j (2^i + 1)$ with $0 \le i, j \le m - 1$ and $i \notin \{0, m/2\}$, omitting the condition (stated in the second sentence of Theorem 4.2) that $\delta$ must also be a $(2^i + 1)$-th power in $\mathbb{F}_{2^m}$.
   - *Counterexample*: Over $\mathbb{F}_{2^4}$ ($a^4 + a + 1 = 0$), taking $s = 3 = 2^0(2^1 + 1)$ ($i = 1 \notin \{0, 2\}$) and $\delta = a$ (a non-cube since $a^5 \ne 1$), the function $x \mapsto \mathrm{Tr}(a x^3)$ is nonzero yet has linear space $\Lambda = \{0\}$. Formalized in `Papers.«arxiv-2310.10162».theorem43_counterexample_gf16` (`Papers/arxiv-2310.10162/InversionAndErrata.lean`).
   - *Repair*: Including the $(2^i + 1)$-th power condition on $\delta$ gives the exact equivalence proved in `Papers.«arxiv-2310.10162».trace_monomial_quad_has_nonzero_linearStructure_iff` (`Papers/arxiv-2310.10162/MonomialBent.lean`).

4. **Example 3, Eq. (4.3) (`final_v3_dual-bent_CCDS-BFA_submission.tex:878`, `arXiv:2310.10162v1`)**:
   - *Note*: Over $\mathbb{F}_{2^3}$ ($a^3 + a + 1 = 0$, $d = 6$, $\alpha = (a, a^4, a^6, 1)$, $k = 3$, $\sigma = \mathrm{id}$), Eq. (4.3) prints the coefficients $(\beta_1, \beta_2, \beta_3, \beta_4) = (a^3, a^2, a, 1)$, which violate the dual bent condition for $\pi_i(y) = \alpha_i y^6$.
   - *Counterexample*: At $y = a^5$, the printed coefficients give $\sum_{i=1}^4 h_i(\pi_i(a^5)) = \mathrm{Tr}(1) + 1 = 0 \ne 1$. Formalized in `Papers.«arxiv-2310.10162».example45_gf8_printed_coeffs_fail_dualBent` (`Papers/arxiv-2310.10162/FieldExamples.lean`).
   - *Repair*: Evaluating Proposition 4 directly yields $(\beta_1, \beta_2, \beta_3, \beta_4) = (a, a, a^3, a)$, which satisfies the dual bent condition, gives a bent function outside $\mathcal{M}^{\#}$ (`Papers.«arxiv-2310.10162».example45_gf8`), and matches the 40-monomial ANF in Example 3 under the basis $(1, a, a^2)$ and its trace-dual basis $(1, a^2, a)$ (`Papers.«arxiv-2310.10162».example45_gf8_anf_matches_printed` in `Papers/arxiv-2310.10162/FieldExamples.lean`).

5. **Remark 1 (`final_v3_dual-bent_CCDS-BFA_submission.tex:393`, `arXiv:2310.10162v1`)**:
   - *Note*: Remark 1 asserts that every $3$-dimensional common $\mathcal{M}$-subspace $V$ of the four Example 1 functions $f_1, f_2, f_3, f_4 \in \mathcal{B}_8$ satisfies the three conditions of Theorem 1.2, deducing from Theorem 1.2 that $f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \notin \mathcal{M}^{\#}$. In fact, Condition 3 fails on a subspace of the canonical $\mathcal{M}$-subspace $U_0 = \mathbb{F}_2^4 \times \{0_4\}$.
   - *Counterexample*: For $V = \langle (e_0, 0), (e_1, 0), (e_2 + e_3, 0) \rangle \le U_0$ ($\dim V = 3$) and shift $v = (0, (1, 1, 0, 1)) \in \mathbb{F}_2^8$, both $D_u f_2(x) + D_u f_3(x + v) = 0$ and $D_u f_1(x) + D_u f_4(x + v) = 0$ hold for every $u \in V$ and $x \in \mathbb{F}_2^8$. Formalized in `Papers.«arxiv-2310.10162».remark25_theorem14_cond3_counterexample` (`Papers/arxiv-2310.10162/VectorExamples.lean`).
   - *Status of target claim*: The conclusion $f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \notin \mathcal{M}^{\#}$ itself remains true and is proved directly from Dillon's criterion (`Papers.«arxiv-2310.10162».example23_not_mem_mmCompletedClass` in `Papers/arxiv-2310.10162/VectorExamples.lean`).
