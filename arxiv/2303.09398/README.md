# Formalization of *Cycle matrices: A combinatorial approach to the solutions of Quantum Yang-Baxter Equations* (`arXiv:2303.09398v1`)

## Source & Attribution

- **Title**: *Cycle matrices: A combinatorial approach to the solutions of Quantum Yang-Baxter Equations* (arXiv metadata title: *Cycle matrices: A combinatorial approach to the set-theoretic solutions of the Quantum Yang-Baxter Equation*)
- **Authors**: Arpan Kanrar and Saikat Panja
- **Source**: https://arxiv.org/abs/2303.09398 (`arXiv:2303.09398v1`, March 15, 2023)
- **Copyright**: Copyright © 2023 Arpan Kanrar, Saikat Panja (retained under the source license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Consistent with Section 5 of CC BY 4.0, the source work and this adaptation are provided "as-is" and without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2303_09398/`, the umbrella module `Papers/arxiv_2303_09398.lean`, and the accompanying `README.md` are an AI-generated formalization adapted from `arXiv:2303.09398v1`. No endorsement by the original authors is implied.

---

## Mathematical Overview and Scope

This directory formalizes all five sections of `arXiv:2303.09398v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatic pillars. All paper-specific declarations are scoped inside `namespace Papers.arxiv_2303_09398` and built on canonical `PaperLib` carriers (`YangBaxter.CycleSet`, `YangBaxter.NondegenerateCycleSet`, `YangBaxter.InvolutiveNondegenerateYBESolution`).

An $n \times n$ matrix $M = (m_{ij})$ with entries in $U_n = \{1, 2, \ldots, n\}$ is a **cycle matrix** (`Papers.arxiv_2303_09398.CycleMatrix n`) when $i \cdot j = m_{ij}$ defines a non-degenerate Rump cycle set on $U_n$: every row $j \mapsto m_{ij}$ is a permutation, the principal diagonal $i \mapsto m_{ii}$ is a permutation, and Rump's cycloid identity
$$(i \cdot j) \cdot (i \cdot k) = (j \cdot i) \cdot (j \cdot k)$$
holds for all $i, j, k$. Via Rump's correspondence, $n \times n$ cycle matrices correspond bijectively to finite involutive non-degenerate set-theoretic solutions of the Yang--Baxter equation on an $n$-element set.

Every definition, lemma, proposition, theorem, corollary, remark, and concrete matrix example in the compiled `arXiv:2303.09398v1` preprint is formalized. Four minor statement discrepancies identified during formalization (together with a notation note for Proposition 4.8) are documented with compiling counterexamples and sharp repaired theorems under [Formalization Notes](#formalization-notes).

---

## Section-to-Module Mapping

| Paper Section (`arXiv:2303.09398v1`) | Lean Module | Mathematical Contents |
| :--- | :--- | :--- |
| Core Definitions | `Papers/arxiv_2303_09398/Defs.lean` | `IsCycleMatrix`, `CycleMatrix n`, $1$-indexed `intMatrix`, `IsIntCycleMatrix`, `UnitaryNondegenerateQYBESolution`, and `IntervalPartition`. |
| Section 1 (`sec_introduction.tex`) & Section 2 Preliminaries | `Papers/arxiv_2303_09398/Basic.lean` | Bijections with non-degenerate cycle sets and Yang--Baxter solutions, `ofPerm`, `trivial`, `IsIsomorphic`, `IsPermutation`, `IsSquareFree`, `IsTranspose`, `IsIndecomposable`, `IsDecomposable`, equality of right-component and cycle-set permutation group orbits, equivalence of indecomposability with absence of invariant partitions $U_n = X_1 \sqcup X_2$, and `blockMatrix2x2`. |
| Section 2 Part 1 (`sec_gen_results.tex`, L25--89) | `Papers/arxiv_2303_09398/GeneralResults.lean` | Prescribed diagonal permutations, strict off-diagonal asymmetry ($m_{ij} \neq m_{ji}$ for $i \neq j$), vanishing of multivariate polynomial determinants for intransitive permutation subgroups over arbitrary commutative rings, non-zero determinant criterion for indecomposability, and $8 \times 8$ benchmarks ($\det = 0$ and $\det = -147456$). |
| Section 2 Part 2 (`sec_gen_results.tex`, L91--228) | `Papers/arxiv_2303_09398/ProductTranspose.lean` | Row-major relabeled products vs. Kronecker products, column-reachability and product indecomposability (with $3 \times 3$ counterexample), transpose cycle matrices, irretractability, $4 \times 4$ transpose examples, and infinite $4^{k+1} \times 4^{k+1}$ transpose towers. |
| Section 3 Part 1 (`sec_Sn_action.tex`, L1--133) | `Papers/arxiv_2303_09398/SymmetricAction.lean` | Left conjugation action of $\mathfrak{S}_n$ on $\mathscr{C}_n$, $3 \times 3$ and $6 \times 6$ benchmarks, orbit-isomorphism and stabilizer-automorphism theorems, and bijections between $\mathscr{C}_n / \mathfrak{S}_n$ and isomorphism classes of braid and unitary QYBE solutions. |
| Section 3 Part 2 (`sec_Sn_action.tex`, L134--192) | `Papers/arxiv_2303_09398/PermutationSolutions.lean` | Row cycle-decomposition multiset invariant and $4 \times 4$ counterexample to its converse (including non-isomorphic permutation groups), row-conjugation automorphism criterion, centralizer isomorphism $\mathrm{Aut}(U_n, \cdot_\sigma) \cong \mathcal{Z}_{\mathfrak{S}_n}(\sigma)$, and partition-number count $\lvert \mathrm{IsoPerm}(n) \rvert = \mathscr{P}(n)$. |
| Section 4 Part 1 (`sec_construction.tex`, L30--155) | `Papers/arxiv_2303_09398/Constructions.lean` | Concrete $5 \times 5$ block example, partitioned trivial extensions by commuting permutations, exact criterion for multipermutation level $2$, and realization of every finite abelian group as the permutation group of a finite cycle matrix. |
| Section 4 Part 2 (`sec_construction.tex`, L157--419) | `Papers/arxiv_2303_09398/BlockConstructions.lean` | Coupled unions $X_1 \cup_{\alpha_1, \alpha_2} X_2$, iterated telescopes (`TelescopedUnion`), $k \times k$ $\Theta$-coupled block cycle matrices (`thetaBlockCycleMatrix`), $3 \times 3$ specializations, and non-isomorphic $9 \times 9$ benchmarks. |
| Section 5 Part 1 (`sec_multiperm.tex`) | `Papers/arxiv_2303_09398/DyadicTower.lean` | Size-cast transport (`CycleMatrix.cast`), dyadic half-swap involutions $\sigma_{2^m} = \prod_{i=1}^{2^{m-1}} (i, i + 2^{m-1})$, recursive dyadic cycle matrices $X_{2^m}$, and explicit $4 \times 4$ and $8 \times 8$ benchmarks. |
| Section 5 Part 2 (`sec_multiperm.tex`) | `Papers/arxiv_2303_09398/Multipermutation.lean` | Level-$2$ base case (`proposition_multiperm_two`), canonical retraction isomorphism $\mathrm{Ret}(X_{2^{m+1}}) \simeq X_{2^m}$, exact multipermutation level $m + 1$ of $X_{2^{m+1}}$ for all $m \ge 1$, and existence of finite multipermutation solutions of level $r$ for every $r \ge 1$. |
| Umbrella Export | `Papers/arxiv_2303_09398.lean` | Re-exports all modules for `arXiv:2303.09398v1`. |

---

## Selected Main Declarations

- **Cycle matrices and determinant criterion**:
  - `Papers.arxiv_2303_09398.CycleMatrix` (`Defs.lean`): finite $n \times n$ cycle matrices over `Fin n`, with $1$-indexed integer representation `Papers.arxiv_2303_09398.CycleMatrix.intMatrix`.
  - `Papers.arxiv_2303_09398.det_mvPolynomial_eq_zero_of_not_isPretransitive` (`GeneralResults.lean`): for any commutative ring $R$ and any subgroup $G \le \mathfrak{S}_n$ acting intransitively on $\{1, \ldots, n\}$, every $n \times n$ matrix whose rows are permutations from $G$ applied to $(X_1, \ldots, X_n)$ has determinant $0$ in $R[X_1, \ldots, X_n]$.
  - `Papers.arxiv_2303_09398.CycleMatrix.isIndecomposable_of_det_ne_zero` (`GeneralResults.lean`): for $n \ge 1$, every cycle matrix with $\det(M) \neq 0$ gives an indecomposable solution.
  - `Papers.arxiv_2303_09398.CycleMatrix.product`, `Papers.arxiv_2303_09398.CycleMatrix.IsTranspose.product` (`ProductTranspose.lean`): row-major product cycle matrices and closure of transpose cycle matrices under products.
- **Symmetric group orbits and partition enumeration**:
  - `Papers.arxiv_2303_09398.orbitCycleMatrixEquivIsoYBE` and `Papers.arxiv_2303_09398.orbitCycleMatrixEquivIsoQYBE` (`SymmetricAction.lean`): bijections between $\mathscr{C}_n / \mathfrak{S}_n$ and isomorphism classes of finite non-degenerate solutions.
  - `Papers.arxiv_2303_09398.CycleMatrix.ofPermAutMulEquivCentralizer` and `Papers.arxiv_2303_09398.isoPermCycleMatrixEquivPartition` (`PermutationSolutions.lean`): $\mathrm{Aut}(U_n, \cdot_\sigma) \cong \mathcal{Z}_{\mathfrak{S}_n}(\sigma)$ and bijection between isomorphism classes of size-$n$ permutation solutions and integer partitions of $n$.
- **Finite abelian groups and arbitrary multipermutation levels**:
  - `Papers.arxiv_2303_09398.CycleMatrix.exists_cycleMatrix_permGroup_mulEquiv_of_commGroup` (`Constructions.lean`): every finite commutative group $G$ is isomorphic to the permutation group of an explicit finite cycle matrix.
  - `Papers.arxiv_2303_09398.CycleMatrix.thetaBlockCycleMatrix` (`BlockConstructions.lean`): general $k \times k$ $\Theta$-coupled block construction of cycle matrices.
  - `Papers.arxiv_2303_09398.retDyadicMultipermEquiv` and `Papers.arxiv_2303_09398.isMultipermutationOfLevel_dyadicMultipermMatrix_succ` (`Multipermutation.lean`): $\mathrm{Ret}(X_{2^{m+1}}) \simeq X_{2^m}$ and proof that $X_{2^{m+1}}$ has exact multipermutation level $m + 1$ for every $m \ge 1$.

---

## Formalization Notes

Each note below records a minor discrepancy between a stated formulation in `arXiv:2303.09398v1` and what holds literally under the paper's definitions; in every case, both a standard-Lean-axioms counterexample and the sharp repaired theorem (together with all downstream results) are formalized:

1. **Product of cycle matrices vs. multiplicative Kronecker product** (`sec_gen_results.tex:95-115`, , Proposition 2.9 in `arXiv:2303.09398v1`): Lines 95--98 define $(A \otimes B)_{ij} = (a_{ij} B)$ as the multiplicative Kronecker block matrix, and Proposition 2.9 states that $A \otimes B \in \mathscr{C}_{mn}$. However, for all $m, n \ge 2$, every row of `kroneckerIntMatrix A B` repeats $1 \cdot 2 = 2 = 2 \cdot 1$ (`Papers.arxiv_2303_09398.not_isIntCycleMatrix_kroneckerIntMatrix`, `Papers.arxiv_2303_09398.not_isIntCycleMatrix_kronecker_trivial_two`). As shown in the proof on lines 105--114 via $\varphi(i, j) = (i - 1)n + j$, the intended cycle matrix has $(i, k)$-block $(a_{ik} - 1)n \mathbf{J}_n + B$, formalized and verified downstream in `Papers.arxiv_2303_09398.CycleMatrix.product`, `CycleMatrix.intMatrix_product_apply`, and `CycleMatrix.productCycleSetEquiv` (`ProductTranspose.lean`).
2. **Transpose vs. square-free phrasing in the $4 \times 4$ example** (`sec_gen_results.tex:182-198`, Example 2.13 in `arXiv:2303.09398v1`): Line 183 introduces the two $4 \times 4$ matrices as *"two non-isomorphic square-free cycle sets"*, whereas their $1$-indexed diagonals $(1, 3, 2, 4)$ and $(4, 1, 2, 3)$ are not the identity (`Papers.arxiv_2303_09398.not_isSquareFree_exampleFourTranspose₁`, `Papers.arxiv_2303_09398.not_isSquareFree_exampleFourTranspose₂`). Both are instead non-isomorphic *transpose* cycle matrices illustrating Definition 2.12 (`isTranspose_exampleFourTranspose₁`, `isTranspose_exampleFourTranspose₂`, `not_isIsomorphic_exampleFourTranspose₁_exampleFourTranspose₂` in `ProductTranspose.lean`).
3. **Coordinate twist and isomorphism quotient in the cycle-matrix correspondence** (`sec_introduction.tex:3-10, 31`; `sec_Sn_action.tex:74-79`, , Theorem 3.2 in `arXiv:2303.09398v1`): (a) Combining the untwisted QYBE $R^{12} R^{13} R^{23} = R^{23} R^{13} R^{12}$ with $R^2 = \mathrm{Id}$ and left-right non-degeneracy forces $R = \mathrm{Prod.swap}$ on $U_2$ (`Papers.arxiv_2303_09398.eq_swap_of_isQYBESolution_involutive_leftRight_fin_two`, `isEmpty_orbitCycleMatrix_two_equiv_untwistedQYBE`, `isEmpty_orbitCycleMatrix_two_equiv_isoUntwistedQYBE`), whereas Rump's correspondence pairs non-degenerate cycle sets with involutive left-right non-degenerate solutions of the *braid* equation (or equivalently, via $R \mapsto \tau \circ R$, unitary right-left non-degenerate QYBE solutions). (b) Theorem 3.2's statement omits *"isomorphism classes of"* before *"solutions"* (though line 78 of its proof identifies $\mathscr{C}_n / \mathfrak{S}_n$ with non-isomorphic cycle sets), and raw solutions on $U_3$ outnumber orbits (`isEmpty_orbitCycleMatrix_three_equiv_rawYBE`). Both repaired correspondences `orbitCycleMatrixEquivIsoYBE` and `orbitCycleMatrixEquivIsoQYBE` are formalized in `SymmetricAction.lean`.
4. **Exact multipermutation level $2$ criterion for partitioned trivial extensions** (`sec_construction.tex:143-148`, , Corollary 4.3 in `arXiv:2303.09398v1`): Corollary 4.3 states unconditionally that $\mathbb{M}_{(X_i), (\alpha_i), (), [k]}$ has multipermutation level $2$, whereas Theorem 4.2 allows all ${}^i\alpha_1$ and ${}^i\alpha_2$ to be the identity, yielding a trivial solution of exact level $1$ (`Papers.arxiv_2303_09398.CycleMatrix.not_isMultipermutationOfLevel_two_single_identity`). In general `Ret(M)` is trivial so the level is $\le 2$ (`isMultipermutation_partitionTrivialCycleMatrix`), and for nonempty $X_1, X_2$ and surjective partition blocks, exact level $2$ holds iff at least one permutation is non-identity (`isMultipermutationOfLevel_two_partitionTrivialCycleMatrix_iff`, `IntervalPartition.isMultipermutationOfLevel_two_iff` in `Constructions.lean`).
5. **Block placement label in Proposition 4.8** (`sec_construction.tex:297-316`, , Proposition 4.8 in `arXiv:2303.09398v1`): The second displayed $3 \times 3$ block matrix places $\alpha_2$ in block $(1, 2)$ and $\alpha_1$ in block $(3, 1)$ (corresponding to $\Theta : 1 \mapsto 2, 2 \mapsto 2, 3 \mapsto 1$ rather than the transposition $(1\,2)$). Both the literal transposition construction (`CycleMatrix.block3x3SwapCycleMatrix`) and the displayed matrix (`CycleMatrix.block3x3PrintedSecondCycleMatrix`) are proved to be cycle matrices in `BlockConstructions.lean`.
