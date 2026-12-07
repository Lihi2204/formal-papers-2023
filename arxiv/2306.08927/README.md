# Digital signature schemes using non-square matrices or scrap automorphisms

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the algebraic constructions, correctness proofs, key-generation algorithms,
forgery analysis, and parameter bounds from Jiale Chen, Dima Grigoriev, and Vladimir Shpilrain,
*Digital signature schemes using non-square matrices or scrap automorphisms* (`arXiv:2306.08927v2`).

## Formalization Notes

1. **Monomial count in 32 variables of degree at most 3 (Section 11.5, line 555)**:
   - **Source statement**: The preprint states that the number of monomials of degree $d \le 3$ in $32$ variables is $\binom{34}{3} + \binom{33}{2} + \binom{31}{1} = 6{,}543$.
   - **Note**: In $n = 32$ variables, the number of monomials of degree $d$ is $\binom{32 + d - 1}{d} = \binom{31 + d}{d}$. For $d = 1$, this equals $\binom{32}{1} = 32$ rather than $\binom{31}{1} = 31$, and for $d = 0$ (the constant monomial $1$), this equals $\binom{31}{0} = 1$. Consequently, the exact count is $\binom{34}{3} + \binom{33}{2} + \binom{32}{1} = 6{,}544$ for positive degrees $1 \le d \le 3$, and $\binom{35}{3} = 6{,}545$ for all degrees $0 \le d \le 3$.
   - **Formalization**: Verified in `Papers.arxiv_2306_08927.scrap_monomials_pos_deg_le_three`, `Papers.arxiv_2306_08927.scrap_monomials_deg_le_three`, and `Papers.arxiv_2306_08927.scrap_monomials_erratum_counterexample`. The arithmetic keyspace lower bound $\binom{N}{3} \cdot 5^3 > 2^{42}$ holds for $N = 6{,}543$, $N = 6{,}544$, and $N = 6{,}545$ (`Papers.arxiv_2306_08927.scrap_keyspace_lower_bound`). Genuine set-cardinality (`Nat.card`) lower bounds are also proved for $3$-sparse polynomials of degree $\le 3$ over $\mathbb{Z}_6[x_1, \dots, x_{32}]$ (`scrap_sparse_poly_card_lower_bound`, at least $\binom{6545}{3} \cdot 5^3 > 2^{42}$), shear polynomials avoiding $x_k$ (`scrap_shear_poly_card_lower_bound`, at least $\binom{5983}{3} \cdot 5^3 > 2^{42}$), elementary triangular automorphisms (`scrap_elementary_auto_card_lower_bound`, strictly exceeding $2^{47}$), and $16$-step sequences of elementary automorphisms (`scrap_keyspace_16_steps_card_lower_bound`, strictly exceeding $(2^{47})^{16} > 2^{672}$). Because commuting elementary shears on the same variable compose identically in either order (`composeSteps_not_injective`), the bound $(2^{42})^{16} = 2^{672}$ (or $(2^{47})^{16}$) counts $16$-step sequences rather than distinct elements of $\mathrm{Aut}(K)$ under `composeSteps`.

2. **Codomain of the 6-bit variable index map (Section 3.4, lines 219–221, 243)**:
   - **Source statement**: Step (2) partitions 300 bits into fifty 6-bit blocks and states that each 6-bit block determines a map from $\{x_1, \dots, x_{50}\}$ to $\{x_1, \dots, x_{63}\}$, while Section 4 (line 243) sets the number of variables to $n = 64$.
   - **Note**: A 6-bit unsigned integer takes $2^6 = 64$ distinct values in $\{0, 1, \dots, 63\}$, matching the $n = 64$ variables $x_1, \dots, x_{64}$ (rather than $63$ variables, which would leave `000000` unassigned).
   - **Formalization**: In `Papers.arxiv_2306_08927.decodeVarIndex` (`Papers/arxiv_2306_08927/SparsePoly.lean`), each 6-bit block maps directly into `Fin 64`, covering all $n = 64$ variables without index truncation (`decodeVarIndex_all_false`, `decodeVarIndex_surjective`).

3. **Sparsity of the hash-to-polynomial-vector output (Section 3.4, lines 212, 232)**:
   - **Source statement**: Section 3.4 claims that the 512-bit digest conversion produces a vector $(P_1, \dots, P_5)$ of $4$-sparse polynomials, where each 3-bit coefficient block is converted to an integer in $\{0, \dots, 7\}$ and reduced modulo $6$.
   - **Note**: Because the 3-bit blocks `000` ($0$) and `110` ($6$) reduce to $0 \in \mathbb{Z}_6$ (vanishing terms), and because non-injectivity of the variable map in Step (2) or identical 10-bit blocks in Step (3) can cause decoded monomials to coincide and merge or cancel, each $P_r$ unconditionally has support cardinality at most $4$ (`support.card ≤ 4`) and is literally $4$-sparse (`IsTSparse 4`) precisely when the four decoded monomials are pairwise distinct and all four coefficients are nonzero in $\mathbb{Z}_q$.
   - **Formalization**: `hashToPolyVec_support_card_le` proves `(hashToPolyVec q B r).support.card ≤ 4` for arbitrary digests, `hashToPolyVec_isTSparse_four` proves exact `IsTSparse 4` under monomial distinctness and nonzero coefficients, `hashToPolyVec_not_isTSparse_four_zero_coeff` and `hashToPolyVec_not_isTSparse_four_collision` witness both failure modes over $\mathbb{Z}_6$, and `hashToPolyVec_isTSparse_four_witness` exhibits a concrete digest achieving exact `IsTSparse 4`.

## Source & Attribution

- **Title**: *Digital signature schemes using non-square matrices or scrap automorphisms*
- **Author(s)**: Jiale Chen, Dima Grigoriev, Vladimir Shpilrain
- **Copyright**: Copyright © 2023 Jiale Chen, Dima Grigoriev, Vladimir Shpilrain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.08927 (`arXiv:2306.08927v2`); arXiv cs.CR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2306_08927` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`Papers/arxiv_2306_08927/SparsePoly.lean`](Papers/arxiv_2306_08927/SparsePoly.lean):
  - $t$-sparse polynomials (`IsTSparse`, `isTSparse_monomial`, `support_card_sum_monomial_le`, `isTSparse_sum_monomial_of_inj`, `totalDegree_sum_monomial_le`, Section 3.1).
  - Deterministic 512-bit digest conversion to a 5-component vector of sparse polynomials of total degree at most 10 over $\mathbb{Z}_q[x_1, \dots, x_{64}]$ (`decodeVarIndex`, `decodeVarIndex_all_false`, `decodeVarIndex_surjective`, `decodeHashMonomial`, `decodeHashExponent`, `decodeHashCoeff`, `hashToPolyVec`, `hashToPolyVec_support_card_le`, `hashToPolyVec_totalDegree_le`, `hashToPolyVec_isTSparse_four`, `hashToPolyVec_not_isTSparse_four_zero_coeff`, `hashToPolyVec_not_isTSparse_four_collision`, `hashToPolyVec_isTSparse_four_witness`, Section 3.4).
  - Exact monomial counting (`card_monomials_of_degree`, `multichoose_eq_choose`) and parameter bounds (`matrix_attack_monomial_bound`, `matrix_attack_unknowns_bound`, `scrap_monomials_pos_deg_le_three`, `scrap_monomials_31_pos_deg_le_three`, `scrap_monomials_deg_le_three`, `scrap_monomials_erratum_counterexample`, `scrap_keyspace_lower_bound`, `scrap_sparse_poly_card_lower_bound`, `scrap_shear_poly_card_lower_bound`, Sections 4, 7, and 11.5).
- [`Papers/arxiv_2306_08927/MatrixScheme.lean`](Papers/arxiv_2306_08927/MatrixScheme.lean):
  - Non-square matrix digital signature scheme (`matrixSign`, `matrixVerify`) and verification correctness (`matrixVerify_matrixSign`, Section 2).
  - Numerical evaluation verification variant (`evalVec`, `evalMat`, `numericalVerify`, `numericalVerify_of_matrixVerify`, `numericalVerify_of_matrixSign`, Remark 1).
  - Key generation via upper and lower unitriangular products of elementary transvections, permutation matrices, explicit square inverse $S^{-1} = P_2^{-1} K^{-1} P_1^{-1} U^{-1}$, and column/row submatrix extraction yielding $L M = I_l$ (`transvectionProd_upper_unitriangular`, `transvectionProd_lower_unitriangular`, `squareKeyInvMatrix_mul`, `submatrixRows_mul_submatrixCols`, `keyGenLeftInverse_spec`, Sections 3.2–3.3).
  - Multi-signature linearity forgery (`linearity_forgery_valid`, Section 7.1).
  - Dual public-key encryption scheme and decryption correctness (`pkeEncrypt`, `pkeDecrypt`, `pkeDecrypt_pkeEncrypt`, Section 10).
  - Non-vacuous concrete instantiation over $\mathbb{Z}_6[x_1, x_2, x_3]$ (`sampleKeys_left_inverse`, `sampleSignature_valid`, `samplePke_roundtrip`).
- [`Papers/arxiv_2306_08927/ScrapAutomorphism.lean`](Papers/arxiv_2306_08927/ScrapAutomorphism.lean):
  - Scrap automorphism digital signature scheme (`scrapPublicPolys`, `scrapChallenge`, `scrapSign`, `scrapVerify`) and verification correctness (`scrapChallenge_eq_alpha_rename`, `scrapSign_scrapChallenge_eq_rename`, `scrapVerify_scrapSign`, `scrapVerify_scrapSign_challenge`, Section 11).
  - Elementary triangular (shear) algebra automorphisms $x_k \mapsto x_k + h$ ($k \notin \mathrm{vars}(h)$), variable permutation automorphisms, and reverse-order inversion $(\varepsilon_1 \cdots \varepsilon_r)^{-1} = \varepsilon_r^{-1} \cdots \varepsilon_1^{-1}$ (`triangularAlgEquiv`, `triangularAlgEquiv_eq_imp`, `permAlgEquiv`, `ElementaryStep`, `composeSteps_symm`, Sections 11.1–11.2).
  - Genuine Section 11.5 keyspace cardinality bounds (`IsScrapElementaryAuto`, `scrap_elementary_auto_card_lower_bound`, `scrap_keyspace_16_steps_card_lower_bound`) and non-injectivity witness (`composeSteps_not_injective`).
  - Non-vacuous concrete instantiation over $\mathbb{Z}_6[x_1, \dots, x_4]$ with $k = 2 < 4$ (`demo_scheme_valid`).

## Scope Notes

All algebraic and combinatorial constructions, correctness theorems, key-generation and inversion identities, linearity forgery guarantees, and parameter inequalities from `arXiv:2306.08927v2` are formalized under standard Lean axioms. Informal security heuristics, computational complexity conjectures (such as post-quantum hardness and Gr\"obner-basis or Quillen–Suslin algorithmic complexity remarks in Sections 1, 5, 8, and 9), and experimental timing/memory measurements (Section 6) are prose commentary rather than proved mathematical theorems and are not asserted as axioms.
