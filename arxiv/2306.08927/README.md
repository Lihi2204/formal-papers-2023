# Digital signature schemes using non-square matrices or scrap automorphisms

Formalization in Lean 4 of the algebraic constructions, correctness proofs, key-generation algorithms,
forgery analysis, and parameter bounds from Jiale Chen, Dima Grigoriev, and Vladimir Shpilrain,
*Digital signature schemes using non-square matrices or scrap automorphisms* (`arXiv:2306.08927v1`).

## Formalization Notes

1. **Monomial count in 32 variables of degree at most 3 (Section 11.5, line 555)**:
   - **Source statement**: The preprint states that the number of monomials of degree $d \le 3$ in $32$ variables is $\binom{34}{3} + \binom{33}{2} + \binom{31}{1} = 6{,}543$.
   - **Note**: In $n = 32$ variables, the number of monomials of degree $d$ is $\binom{32 + d - 1}{d} = \binom{31 + d}{d}$. For $d = 1$, this equals $\binom{32}{1} = 32$ rather than $\binom{31}{1} = 31$, and for $d = 0$ (the constant monomial $1$), this equals $\binom{31}{0} = 1$. Consequently, the exact count is $\binom{34}{3} + \binom{33}{2} + \binom{32}{1} = 6{,}544$ for positive degrees $1 \le d \le 3$, and $\binom{35}{3} = 6{,}545$ for all degrees $0 \le d \le 3$.
   - **Formalization**: Verified in `Papers.arxiv_2306_08927.scrap_monomials_pos_deg_le_three`, `Papers.arxiv_2306_08927.scrap_monomials_deg_le_three`, and `Papers.arxiv_2306_08927.scrap_monomials_erratum_counterexample`. The downstream keyspace lower bound $\binom{N}{3} \cdot 5^3 > 2^{42}$ holds for $N = 6{,}543$, $N = 6{,}544$, and $N = 6{,}545$ (`Papers.arxiv_2306_08927.scrap_keyspace_lower_bound`).

2. **Codomain of the 6-bit variable index map (Section 3.4, lines 219–221)**:
   - **Source statement**: Step (2) partitions 300 bits into fifty 6-bit blocks and states that each 6-bit block determines a map from $\{x_1, \dots, x_{50}\}$ to $\{x_1, \dots, x_{63}\}$, while Section 4 (`\label{parameters}`, line 243) sets the number of variables to $n = 64$.
   - **Note**: A 6-bit unsigned integer takes $2^6 = 64$ distinct values in $\{0, 1, \dots, 63\}$, matching the $n = 64$ variables $x_1, \dots, x_{64}$ (rather than $63$ variables, which would leave `000000` unassigned).
   - **Formalization**: In `Papers.arxiv_2306_08927.decodeVarIndex` (`Papers/arxiv_2306_08927/SparsePoly.lean`), each 6-bit block maps directly into `Fin 64`, covering all $n = 64$ variables without index truncation.

## Source & Attribution

- **Title**: *Digital signature schemes using non-square matrices or scrap automorphisms*
- **Author(s)**: Jiale Chen, Dima Grigoriev, Vladimir Shpilrain
- **Copyright**: Copyright © 2023 Jiale Chen, Dima Grigoriev, Vladimir Shpilrain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.08927 (`arXiv:2306.08927v1`); arXiv cs.CR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2306_08927` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`Papers/arxiv_2306_08927.lean`](Papers/arxiv_2306_08927/): Top-level module re-exporting all three formalization components.
- [`Papers/arxiv_2306_08927/SparsePoly.lean`](Papers/arxiv_2306_08927/SparsePoly.lean):
  - $t$-sparse polynomials (`IsTSparse`, `isTSparse_monomial`, `support_card_sum_monomial_le`, `isTSparse_sum_monomial_of_inj`, `totalDegree_sum_monomial_le`, Section 3.1).
  - Deterministic 512-bit digest conversion to a 5-component vector of 4-sparse polynomials of total degree at most 10 over $\mathbb{Z}_q[x_1, \dots, x_{64}]$ (`decodeVarIndex`, `decodeHashMonomial`, `decodeHashCoeff`, `hashToPolyVec`, `hashToPolyVec_support_card_le`, `hashToPolyVec_totalDegree_le`, Section 3.4).
  - Exact monomial counting (`card_monomials_of_degree`, `multichoose_eq_choose`) and parameter bounds (`matrix_attack_monomial_bound`, `matrix_attack_unknowns_bound`, `scrap_monomials_pos_deg_le_three`, `scrap_monomials_deg_le_three`, `scrap_keyspace_lower_bound`, Sections 4, 7, and 11.5).
- [`Papers/arxiv_2306_08927/MatrixScheme.lean`](Papers/arxiv_2306_08927/MatrixScheme.lean):
  - Non-square matrix digital signature scheme (`matrixSign`, `matrixVerify`) and verification correctness (`matrixVerify_matrixSign`, Section 2).
  - Numerical evaluation verification variant (`evalVec`, `evalMat`, `numericalVerify`, `numericalVerify_of_matrixVerify`, `numericalVerify_of_matrixSign`, Remark 1).
  - Key generation via upper and lower unitriangular products of elementary transvections, permutation matrices, explicit square inverse $S^{-1} = P_2^{-1} K^{-1} P_1^{-1} U^{-1}$, and column/row submatrix extraction yielding $L M = I_l$ (`transvectionProd_upper_unitriangular`, `transvectionProd_lower_unitriangular`, `squareKeyInvMatrix_mul`, `submatrixRows_mul_submatrixCols`, `keyGenLeftInverse_spec`, Sections 3.2–3.3).
  - Multi-signature linearity forgery (`linearity_forgery_valid`, Section 7.1).
  - Dual public-key encryption scheme and decryption correctness (`pkeEncrypt`, `pkeDecrypt`, `pkeDecrypt_pkeEncrypt`, Section 10).
  - Non-vacuous concrete instantiation over $\mathbb{Z}_6[x_1, x_2, x_3]$ (`sampleKeys_left_inverse`, `sampleSignature_valid`, `samplePke_roundtrip`).
- [`Papers/arxiv_2306_08927/ScrapAutomorphism.lean`](Papers/arxiv_2306_08927/ScrapAutomorphism.lean):
  - Scrap automorphism digital signature scheme (`scrapPublicPolys`, `scrapChallenge`, `scrapSign`, `scrapVerify`) and verification correctness (`scrapChallenge_eq_alpha_rename`, `scrapSign_scrapChallenge_eq_rename`, `scrapVerify_scrapSign`, `scrapVerify_scrapSign_challenge`, Section 11).
  - Elementary triangular (shear) algebra automorphisms $x_k \mapsto x_k + h$ ($k \notin \mathrm{vars}(h)$), variable permutation automorphisms, and reverse-order inversion $(\varepsilon_1 \cdots \varepsilon_r)^{-1} = \varepsilon_r^{-1} \cdots \varepsilon_1^{-1}$ (`triangularAlgEquiv`, `permAlgEquiv`, `ElementaryStep`, `composeSteps_symm`, Sections 11.1–11.2).
  - Non-vacuous concrete instantiation over $\mathbb{Z}_6[x_1, \dots, x_4]$ with $k = 2 < 4$ (`demo_scheme_valid`).

## Scope Notes

All algebraic and combinatorial constructions, correctness theorems, key-generation and inversion identities, linearity forgery guarantees, and parameter inequalities from `arXiv:2306.08927v1` are formalized under standard Lean axioms. Informal security heuristics, computational complexity conjectures (such as post-quantum hardness and Gr\"obner-basis or Quillen–Suslin algorithmic complexity remarks in Sections 1, 5, 8, and 9), and experimental timing/memory measurements (Section 6) are prose commentary rather than proved mathematical theorems and are not asserted as axioms.
