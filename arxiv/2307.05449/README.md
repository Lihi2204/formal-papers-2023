# On the Hull and Complementarity of One Generator Quasi-Cyclic Codes and Four-Circulant Codes

## Source & Attribution

- **Title**: *On the hull and complementarity of one generator quasi-cyclic codes and four-circulant codes*
- **Author(s)**: Zohreh Aliabadi, Cem Güneri, Tekgül Kalaycı
- **Copyright**: Copyright © 2023 Zohreh Aliabadi, Cem Güneri, Tekgül Kalaycı (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.05449 (`arXiv:2307.05449v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, corollaries,
remarks, and concrete algebraic examples of `arXiv:2307.05449v1` inside
`namespace Papers.arxiv_2307_05449`. All declarations are verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

The computational minimum-distance survey tables (Tables 1–8) obtained via Magma random/exhaustive
search are represented by verified algebraic witnesses from the tables confirming the maximality,
hull dimension, LCD, and LCP properties of concrete table rows (`table1_m3_binary_isLCD`,
`table2_m4_ternary_isLCD`, `table3_m4_ternary_isLCP`, `table4_m3_binary_hullDim_one`,
`table5_m4_quinary_hullDim_one`, `table6_m3_binary_fc_isLCD`, `table7_m4_ternary_fc_isLCD`).

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Formalized Content |
|:--- |:--- |:--- |
| Section 2 (Part 1) | `Papers/arxiv_2307_05449/Preliminaries.lean` | Euclidean and Hermitian hulls (`Submodule.euclideanHull`, `Submodule.hullDim`, `hermitianHull`, `hermitianHullDim`), Gram-matrix rank formulas (Equations (1)–(2) and (12)), LCD codes and linear complementary pairs (`IsLCP`, `lcpSecurityParam`), `ℓ`-quasi-cyclic codes on `Fin m × Fin l → F` (`IsQCCode`, `IsQCCode.euclideanDual`), quotient ring `Rm F m`, polynomial-module isomorphism `qcPolyEquiv`, and the Ling–Solé correspondence |
| Section 2 (Part 2) | `Papers/arxiv_2307_05449/QuasiCyclicPairing.lean` | Monic reciprocal polynomial `monicReciprocal`, `IsSelfReciprocal`, substitution `polyInvSubst` (`f(X^{m-1})`), Euclidean-to-`Rm` dot-product pairing (`dotProduct_eq_rmCoeffZero_sum`, `forall_dotProduct_smul_eq_zero_iff_dvd_sum`), ideal annihilator dimension formula (`finrank_ker_rmMulRightLinearMap`), `2 × 2` matrix kernel criterion over `Rm F m` (`rmMatrix2x2_ker_eq_bot_iff`), degree parity of self-reciprocal irreducible factors, and constituent LCP/hull formulas (Equations (4)–(9)) |
| Section 3 (Part 1a) | `Papers/arxiv_2307_05449/OneGeneratorQC.lean` | 1-generator `ℓ`-QC codes (`oneGenQCCode`), generator polynomial `g(x)` (`oneGenGenPoly`), parity-check polynomial `h(x)` (`oneGenParityPoly`), least-degree annihilator characterization (`dvd_oneGenParityPoly_iff_forall_dvd_mul`), dimension formula `dim C = m - deg g(x) = deg h(x)` (`finrank_oneGenQCCode`), maximality (`IsMaximalOneGenQC`), **Theorem 3.1** (`hullDim_oneGenQCCode`), and **Corollary 3.2** (`isLCD_oneGenQCCode_iff`) |
| Section 3 (Part 1b) | `Papers/arxiv_2307_05449/OneGeneratorLCP.lean` | **Proposition 3.3** (`isSelfReciprocal_oneGenGenPoly_of_isLCD`, `isSelfReciprocal_oneGenParityPoly_of_isLCD`), **Remark 3.4** (`remark3_4_counterexample`), Table 1–2 LCD witnesses (`table1_m3_binary_isLCD`, `table2_m4_ternary_isLCD`), **Lemma 3.5** (`lcp_oneGenQCCode_index_eq_two_and_maximal`), and **Proposition 3.6** (`isLCP_oneGenQCCode_two_iff`) |
| Section 3 (Part 2) | `Papers/arxiv_2307_05449/DoubleCirculant.lean` | Double-circulant codes (`doubleCirculantCode`), maximality and dimension `dim C = m`, hull dimension formula (`hullDim_doubleCirculantCode`), LCD and LCP criteria, self-reciprocity (`isSelfReciprocal_dcHullGcd`), constituent lemmas, **Theorem 3.7(i) & (ii)** (`exists_doubleCirculantCode_hullDim_one_iff`, `odd_hullDim_doubleCirculantCode_imp`), explicit hull-1 constructions (`dcHullOnePoly`, `dcHullOnePolyOddChar`, `dcHullOnePolyEvenChar`), **Example 3.8** (`example3_8_q4_m9`, `example3_8_q5_m8`), and Tables 3–5 witnesses |
| Section 4 | `Papers/arxiv_2307_05449/FourCirculant.lean` | Four-circulant codes (`fourCirculantCode`), dimension `dim C = 2m` (`finrank_fourCirculantCode`), constituent `2 × 4` generator matrices and Gram identity (`fcConstituentMatrix_mul_transpose`), **Theorem 4.1** (`hullDim_fourCirculantCode`, `even_hullDim_fourCirculantCode`, `not_odd_hullDim_fourCirculantCode`), **Corollary 4.2** (`isLCD_fourCirculantCode_iff`), **Theorem 4.3** (`isLCP_fourCirculantCode_iff`, `det_fcStackedConstituentMatrix`), and Tables 6–7 witnesses |
| Umbrella | `Papers/arxiv_2307_05449.lean` | Re-exports all modules of the formalization |

## Formalization Notes

- **Non-cyclic hypothesis in Lemma 3.5 (`lcp_oneGenQCCode_index_eq_two_and_maximal`)**: Section 2 of the paper includes cyclic codes as `1`-QC codes (`l = 1`), for which an LCP of 1-generator `1`-QC codes need not satisfy `l = 2` or have maximal dimension `m` (for instance, over `𝔽₂` with `l = 1`, `a = ![1]` and `b = ![0]` form an LCP). To reflect the intended non-cyclic setting, `lcp_oneGenQCCode_index_eq_two_and_maximal` includes the hypothesis `2 ≤ l`, while `lcp_oneGenQCCode_index_le_two` establishes the unconditional bound `l ≤ 2` (and `lcp_oneGenQCCode_eq_two_and_maximal` establishes maximality for `l = 2`).
