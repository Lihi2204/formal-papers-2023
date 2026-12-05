# Outsourced Analysis of Encrypted Graphs in the Cloud with Privacy Protection (`arXiv:2304.10833`)

Lean 4 (`v4.36.0`) formalization of the mathematical identities, algebraic deductions, and
cryptographic properties in D. Selvaraj, S. M. Udhaya Sankar, D. Dhinakaran, and T. P. Anish,
*Outsourced Analysis of Encrypted Graphs in the Cloud with Privacy Protection* (`arXiv:2304.10833`).

All definitions and theorems live in `namespace Papers.arxiv_2304_10833` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `CslibFrontier`
and `Mathlib` carriers.

## Source & Attribution

- **Title**: *Outsourced Analysis of Encrypted Graphs in the Cloud with Privacy Protection*
- **Author(s)**: D. Selvaraj, S. M. Udhaya Sankar, D. Dhinakaran, T. P. Anish
- **Copyright**: Copyright © 2023 D. Selvaraj, S. M. Udhaya Sankar, D. Dhinakaran, T. P. Anish (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.10833 (`arXiv:2304.10833`); DOI: https://doi.org/10.14445/23488379/IJEEE-V10I1P105
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Overview

This package formalizes the explicit mathematical equations, deduced linear-algebraic homomorphic
operations, sparse fictitious-edge invariance properties, and degree-2 somewhat homomorphic
encryption (SDHE) separation and expansion properties stated in `paper.md`
(Sections 1, 2, and 3). As documented under `## Formalization Notes` below, concrete protocol
internals omitted by the manuscript and empirical plots in Section 4 are out of scope.

| Module | Source Coverage | Main Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2304_10833.ASHE` | §3.1 Eqs. (1)–(2), inline Paillier identity, pseudo-homomorphic dot product / MVM / MMM, CPA privacy (`paper.md:57, 70-82`) | `ashe_add_eq`, `ashe_mul_eq_sum_left`, `ashe_mul_sum_symm`, `paillier_additive_hom_decrypt`, `paillier_additive_hom_dist`, `paillier_decrypt_pow`, `paillier_decrypt_zpow`, `paillier_decryptNat_pow_mod`, `paillier_decrypt_scaleCiphertext`, `paillierDecrypt_dotProduct`, `paillierDecrypt_mulVecLeft`, `paillierDecrypt_mulVecRight`, `paillierDecrypt_matMulLeft`, `paillierDecrypt_matMulRight`, `eval_paillierRerandomize`, `paillier_cpa_advantage_le_dcr`, `paillier_indcpa_of_dcr`, `paillier_not_indcca2` |
| `Papers.arxiv_2304_10833.SparseGraph` | §1 & §3 sparse graph encoding, fictitious encrypted-`0` edge insertion, spectral and power-iteration invariance (`paper.md:23-24, 55`) | `sparseRowEntries`, `IsSparseEncryption`, `insertFictitiousEdges`, `isSparseEncryption_insertFictitiousEdges`, `sparsePaillierMulVecLeft`, `paillierDecrypt_sparseMulVecLeft`, `paillierDecrypt_sparseMulVecLeft_insertFictitiousEdges`, `sparsePaillierMatMulLeft`, `paillierDecrypt_sparseMatMulLeft`, `paillierDecrypt_sparseMatMulLeft_insertFictitiousEdges`, `decryptSparseMatrix_insertFictitiousEdges`, `eigenspace_decryptSparseMatrix_insertFictitiousEdges`, `hasEigenvalue_decryptSparseMatrix_insertFictitiousEdges`, `outsourcedPowerIter_eq_pow_mulVec`, `outsourcedPowerIter_insertFictitiousEdges` |
| `Papers.arxiv_2304_10833.SDHE` | §2 & §3.2 degree-2 SDHE, multiplicative depth vs. polynomial degree, `(n₁+n₂)(n₃+n₄)+(n₅+n₆)(n₇+n₈)` vs. `n₁ n₂ n₃`, Catalano–Fiore MVM & `k ^ 2` expansion (`paper.md:37, 84-88`) | `ArithExpr`, `ArithExpr.mulDepth`, `ArithExpr.toMvPolynomial`, `ArithExpr.totalDegree_toMvPolynomial_le_two_pow_mulDepth`, `sdheExampleExpr_mulDepth`, `tripleProductExpr_mulDepth`, `tripleProduct_not_mulDepth_le_one`, `Degree2SHE`, `Degree2SHE.dec₂_evalDepthOne`, `Degree2SHE.dec₂_sdheExampleExpr`, `catalanoFioreSHE`, `cfDec₂_cfMulVec`, `cfMulVec_totalQuadTerms_eq_sq` |
| `Papers.arxiv_2304_10833.Witnesses` | Intended-domain joint non-vacuity at Paillier semiprime modulus `N = 35 = 5 * 7` | `paillier_modulus_35_coprime`, `witness_sparseGraph_fictitiousEdges`, `witness_catalanoFiore_sdhe` |
| `Papers.arxiv_2304_10833` | Umbrella re-export | Imports all four submodules |

## Upstream Libraries Reused

- **`CslibFrontier.Crypto.Computational.Paillier.Finite`**: `paillierEncrypt`, `paillierDecrypt`,
  `paillierDecrypt_of_mem_support`, `paillierDecrypt_mul`, `eval_mul_paillierEncrypt`,
  `eval_paillierEncrypt_mul_paillierEncrypt`, `paillierCPAAdvantage_le_dcrAdvantage`.
- **`CslibFrontier.Crypto.Computational.Paillier`** (and `.Algebra`, `.Security`, `.Malleability`):
  `ciphertext`, `decryptNat`, `decryptNat_eq`, `keyGen`, `encrypt`, `decrypt`, `addCiphertexts`,
  `decrypt_addCiphertexts`, `coprime_totient`, `oneAddPowHom`, `powSelfHom`, `DCR.indcpaOn_paillier`,
  `not_indcca2On_paillier`.
- **`Mathlib`**: `Matrix`, `dotProduct`, `Matrix.mulVec`, `Module.End.eigenspace`,
  `Module.End.HasEigenvalue`, `MvPolynomial`, `MvPolynomial.totalDegree`.

## Formalization Notes

1. **Additive vs. multiplicative ciphertext notation (§3.1, `paper.md:72-82`):** Equations (1)
   and (2) write ciphertext composition additively (`E_n(x+y) = E_n(x) + E_n(y)` and
   `E_n(xy) = ∑ E_n(x)`), while the Paillier instantiation on line 82 uses multiplicative ciphertext
   composition modulo `P_k^2` (`E_n(xy) = E_n(x)^y mod P_k^2`). Both are formalized faithfully:
   abstract additive homomorphisms (`M →+ C`) for Equations (1)–(2) and concrete Paillier
   multiplicative composition (`(ZMod (N ^ 2))ˣ` and natural-number/bitstring arithmetic modulo
   `N ^ 2`) for the Paillier operations.
2. **Scope of omitted protocol details (§1, §3.2, §4, §5):** The source manuscript is a short
   architectural and empirical paper without formal theorem/proof environments. Section 3.2
   explicitly omits concrete RLWE/masking protocol specifications (*"We omit the specifics among
   these techniques owing to space constraints"*, `paper.md:88`), and Section 1 mentions adding
   encrypted-`0` fictitious edges for differential privacy without specifying a randomized edge
   sampling distribution or `(ε, δ)` privacy budget. Accordingly, this formalization proves the
   algebraic correctness, sparse fictitious-zero-edge invariance, DCR-based IND-CPA security,
   degree-2 multiplicative-depth separation, and Catalano–Fiore `N ^ 2` ciphertext-expansion
   properties that are mathematically stated in the paper, without fabricating unspecified RLWE,
   differential-privacy, or Section 4 benchmark algorithms.
