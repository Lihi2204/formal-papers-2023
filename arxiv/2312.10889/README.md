# Generating Functions for the Quotients of Numerical Semigroups

Lean 4 formalization of Feihu Liu, *Generating functions for the quotients of numerical semigroups* (`arXiv:2312.10889`, *Bull. Aust. Math. Soc.* 110 (2024) 427–438).

## Source & Attribution

- **Title**: *Generating functions for the quotients of numerical semigroups*
- **Author(s)**: Feihu Liu
- **Copyright**: Copyright © 2023 Feihu Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.10889 (`arXiv:2312.10889`, source dated December 18, 2023); DOI: https://doi.org/10.1017/S0004972724000054; *Bull. Aust. Math. Soc.* 110 (2024) 427–438
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, worked example, and table entry in `arXiv:2312.10889` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2312_10889` and are stated directly on canonical `Mathlib` and `TauCeti` carriers (`AddSubmonoid ℕ`, `AddSubmonoid.IsNumericalSemigroup`, `AddSubmonoid.numericalFrobenius`, `FrobeniusNumber`, `Nat.setGcd`, `PowerSeries ℚ`, `LaurentSeries ℚ`, and `RatFunc (LaurentSeries ℚ)`).

## Module & Section Mapping

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2312_10889.lean` | Umbrella export | Public re-export of all paper modules |
| `Papers/arxiv_2312_10889/Basic.lean` | Section 1 & Remark 2.2 | `quotientBy`, `denumerant`, `rgf`, `prod_one_sub_X_pow_mul_rgf_one`, `quotientBy_eq_closure_of_rgf_mul`, `rgf_two_pair_odd`, `quotientBy_closure_pair_two_of_odd`, `frobeniusNumber_quotientBy_iff_rgf`, `numericalFrobenius_quotientBy_eq_natCast_iff_rgf` |
| `Papers/arxiv_2312_10889/QuotientGenerators.lean` | Theorem 1.1 & Section 3 (Eq. 10, Corollaries 3.1–3.3, Table 1) | `residueTuples`, `quotientGeneratorSet`, `generalQuotiA`, `generalQuotiA_isNumericalSemigroup`, `quotientBy_closure_split_dvd`, `cor_three_generators`, `cor_rosales_two_even_odd`, `cor_rosales_two_odd_odd`, `cor_rosales_three_one_one`, `cor_rosales_three_two_two`, `cor_rosales_three_one_two`, `table1_p2_*`, `table1_p3_*` |
| `Papers/arxiv_2312_10889/ConstantTerm.lean` | Section 2.1 (Definition 2.1, Equation 2) | `DoubleLaurentSeries`, `embedX`, `monomialKL`, `constTermLambda`, `IsSmallMonomial`, `IsLargeMonomial`, `inv_one_sub_monomialKL_of_small`, `inv_one_sub_monomialKL_of_large`, `rgf_eq_constTermLambda` |
| `Papers/arxiv_2312_10889/PartialFraction.lean` | Section 2.1 (Proposition 2.3, Theorems 2.4–2.5, Lemma 2.6) | `toDoubleLaurent`, `constTermLambda_partialFraction`, `partialFraction_num_unique`, `exists_partialFraction_proper`, `elliott_proper_constant_term`, `sum_elliottCoeff_eq_zero` |
| `Papers/arxiv_2312_10889/Examples.lean` | Section 2.2 (Propositions 2.7–2.8 & Half-line Frobenius number) | `rgf_three_3122`, `prop_example3122`, `prop_example3122_isNumericalSemigroup`, `rgf_halfline_odd`, `rgf_halfline_even`, `prop_halfline_odd`, `prop_halfline_even`, `frobeniusNumber_halfline`, `numericalFrobenius_halfline` |
