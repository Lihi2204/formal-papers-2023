# Sum-free sets in $\mathbb{Z}_5^n$ (`arXiv:2301.06750v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vsevolod F. Lev, *Sum-free sets in $\mathbb{Z}_5^n$* (`arXiv:2301.06750v2`, submitted 2023-01-17, revised 2023-03-02).

## Source & Attribution

- **Title**: *Sum-free sets in $Z_5^n$*
- **Author(s)**: Vsevolod F. Lev
- **Copyright**: Copyright © 2023 Vsevolod F. Lev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.06750 (`arXiv:2301.06750v2`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2301.06750v2` (`main.tex`).
- **Scope**: Formalizes all definitions, original results, and Section 2 ingredients of `arXiv:2301.06750v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:
  - **Periodicity and coset structure (`Defs`)**: $H$-periodicity (`IsSubgroupPeriodic`), characterization as quotient preimages (`isSubgroupPeriodic_iff_exists_preimage`), classification of maximal proper subgroups of $\mathbb{Z}_5^n$, and coset fiber decomposition (`cosetFiber`).
  - **Main stability result (`Theorem 3`, )**: proved in full for all $n \ge 1$ (`Papers.arxiv_2301_06750.exists_coset_union_neg_of_isSumFree`, plus `exists_coset_union_neg_of_isSumFree_card` giving $|H| = 5^{n-1}$ as in the Abstract and `exists_coset_union_neg_of_isSumFree_set`).
  - **Sharpness construction (`Example 1`, )**: for all $n \ge 3$, an index-$5$ subgroup $H < \mathbb{Z}_5^n$, $e \notin H$, and $S \subseteq H$ partitioning $H \setminus \{0\}$ as $S \cup (-S)$, `Papers.arxiv_2301_06750.example1Set e S` is sum-free (`isSumFree_example1Set`), has size $5^{n-1} + 1 > 5^{n-1}$ (`ncard_example1Set`), and is not contained in two cosets of any proper subgroup $F < \mathbb{Z}_5^n$ (`not_subset_two_cosets_example1Set`), with unconditional existence witnesses (`exists_nonvacuous_example1`, `exists_nonvacuous_example1_rank_three`).
  - **Section 2 building blocks**: $k$-fold Kneser addition theorem (`Theorem 4`, ), two-coset containment (`Lemma 1`, ), three-coset obstruction (`Proposition 1`, ), heavy-coset bound (`Proposition 2`, ), three-set density inequality (`Lemma 2`, ), and rich-coset uniqueness (`Proposition 3`, ) are proved in both coset-fiber and coordinate-free quotient forms, accompanied by joint non-vacuity witnesses.
  - Section 1 also cites prior results of Davydov–Tombak (`Theorem 1`, `Theorem 1'`, `Corollary 1`) and Lev (`Theorem 2`) for historical motivation; those background citations are neither proved nor invoked in `arXiv:2301.06750v2` and lie outside the dependency chain of this formalization.

## Formalization Notes

None.

## Module Overview

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2301_06750.Defs` | Section 1–2 | `IsSubgroupPeriodic`, `isSubgroupPeriodic_iff_exists_preimage`, `isSumFree_preimage_quotient_iff`, `isMaximalSumFree_preimage_quotient_iff`, `stabilizer_preimage_quotient_eq`, `natCard_addSubgroup_eq_five_pow`, `isCoatom_iff_natCard_eq_five_pow`, `isCoatom_iff_index_eq_five`, `nonempty_addEquiv_fin_sub_one_of_isCoatom`, `cosetFiber`, `existsUnique_coset_decomp`, `disjoint_add_cosetFiber_of_isSumFree` |
| `Papers.arxiv_2301_06750.Examples` | Section 1 | `example1Set`, `example1Set_def`, `mem_example1Set_iff`, `isSumFree_example1Set`, `ncard_example1Set`, `five_pow_lt_ncard_example1Set`, `not_subset_two_cosets_example1Set`, `exists_nonvacuous_example1`, `exists_nonvacuous_example1_rank_three` |
| `Papers.arxiv_2301_06750.CosetStructure` | Section 2 | `kneser_sum_finset`, `kneser_sum_finset_sub` (`Theorem 4`), `subset_coset_union_neg_of_two_cosets` (`Lemma 1`), `not_card_three_cosets_of_isSumFree`, `not_card_image_quotient_eq_three` (`Proposition 1`), `card_nonempty_cosets_le_three_of_exists_gt_half`, `card_image_quotient_le_three_of_exists_gt_half` (`Proposition 2`) |
| `Papers.arxiv_2301_06750.RichCosets` | Section 2 | `card_add_card_add_two_mul_card_le`, `card_add_card_add_two_mul_card_le_of_isCoatom` (`Lemma 2`), `card_rich_cosets_le_one`, `card_rich_quotient_cosets_le_one` (`Proposition 3`), `exists_nonvacuous_lemma_two`, `exists_nonvacuous_prop_three` |
| `Papers.arxiv_2301_06750.FourierAnalysis` | Section 2 | `zeta5`, `zeta5_pow_five`, `zeta5_pow_four`, `zmod5Char`, `zmod5Char_re_zero`, `zmod5Char_re_one`, `zmod5Char_re_two`, `zmod5Char_re_three`, `zmod5Char_re_four`, `charFn`, `fourierCoeff`, `sum_charFn`, `fourierCoeff_zero`, `sum_normSq_fourierCoeff`, `sum_cubic_fourierCoeff_of_isSumFree`, `exists_ne_zero_fourierCoeff_re_le`, `real_trig_contradiction` |
| `Papers.arxiv_2301_06750.MainTheorem` | Abstract, Section 1–2 | `exists_coset_union_neg_of_isSumFree` (`Theorem 3`), `exists_coset_union_neg_of_isSumFree_card`, `exists_coset_union_neg_of_isSumFree_set`, `exists_nonvacuous_main_theorem` |
| `Papers.arxiv_2301_06750` | Umbrella | Re-exports all modules above |

## Result-to-Theorem Mapping

- **$H$-periodicity (lines 110–116)**: `Papers.arxiv_2301_06750.IsSubgroupPeriodic`, `Papers.arxiv_2301_06750.isSubgroupPeriodic_iff_exists_preimage`
- **Theorem 3 (, Abstract lines 65–68, lines 158–162)**: `Papers.arxiv_2301_06750.exists_coset_union_neg_of_isSumFree`, `Papers.arxiv_2301_06750.exists_coset_union_neg_of_isSumFree_card`, `Papers.arxiv_2301_06750.exists_coset_union_neg_of_isSumFree_set`, `Papers.arxiv_2301_06750.exists_nonvacuous_main_theorem`
- **Example 1 (, lines 164–182)**: `Papers.arxiv_2301_06750.example1Set`, `Papers.arxiv_2301_06750.isSumFree_example1Set`, `Papers.arxiv_2301_06750.ncard_example1Set`, `Papers.arxiv_2301_06750.five_pow_lt_ncard_example1Set`, `Papers.arxiv_2301_06750.not_subset_two_cosets_example1Set`, `Papers.arxiv_2301_06750.exists_nonvacuous_example1`, `Papers.arxiv_2301_06750.exists_nonvacuous_example1_rank_three`
- **Theorem 4 (, lines 191–195)**: `Papers.arxiv_2301_06750.kneser_sum_finset`, `Papers.arxiv_2301_06750.kneser_sum_finset_sub`
- **Lemma 1 (, lines 202–207)**: `Papers.arxiv_2301_06750.subset_coset_union_neg_of_two_cosets`
- **Proposition 1 (, lines 225–229)**: `Papers.arxiv_2301_06750.not_card_three_cosets_of_isSumFree`, `Papers.arxiv_2301_06750.not_card_image_quotient_eq_three`
- **Proposition 2 (, lines 280–285)**: `Papers.arxiv_2301_06750.card_nonempty_cosets_le_three_of_exists_gt_half`, `Papers.arxiv_2301_06750.card_image_quotient_le_three_of_exists_gt_half`
- **Lemma 2 (, lines 301–305)**: `Papers.arxiv_2301_06750.card_add_card_add_two_mul_card_le`, `Papers.arxiv_2301_06750.card_add_card_add_two_mul_card_le_of_isCoatom`, `Papers.arxiv_2301_06750.exists_nonvacuous_lemma_two`
- **Proposition 3 (, lines 327–333)**: `Papers.arxiv_2301_06750.card_rich_cosets_le_one`, `Papers.arxiv_2301_06750.card_rich_quotient_cosets_le_one`, `Papers.arxiv_2301_06750.exists_nonvacuous_prop_three`
- **Fourier-analytic proof of Theorem 3 (lines 368–420)**: `Papers.arxiv_2301_06750.zeta5`, `Papers.arxiv_2301_06750.zmod5Char`, `Papers.arxiv_2301_06750.charFn`, `Papers.arxiv_2301_06750.fourierCoeff`, `Papers.arxiv_2301_06750.sum_charFn`, `Papers.arxiv_2301_06750.fourierCoeff_zero`, `Papers.arxiv_2301_06750.sum_normSq_fourierCoeff`, `Papers.arxiv_2301_06750.sum_cubic_fourierCoeff_of_isSumFree`, `Papers.arxiv_2301_06750.exists_ne_zero_fourierCoeff_re_le`, `Papers.arxiv_2301_06750.real_trig_contradiction`
