# Formalization of *A conjecture by Bienvenu and Geroldinger on power monoids*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A conjecture by Bienvenu and Geroldinger on power monoids*
- **Author(s)**: Salvatore Tringali, Weihao Yan
- **Journal / Publication Reference**: *Proceedings of the American Mathematical Society* (published 2025-01-21), DOI: https://doi.org/10.1090/proc/16732
- **Source Preprint**: `arXiv:2310.17713v2` — https://arxiv.org/abs/2310.17713v2
- **Copyright**: Copyright © 2023–2025 Salvatore Tringali and Weihao Yan (retained by the authors under the license below)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`, see `formalization.yaml`)
- **Disclaimer of Warranties**: The source paper and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated formalization adapted from the source preprint (`arXiv:2310.17713v2`): mathematical definitions, theorem statements, and proofs have been translated and formalized in Lean 4 on top of `Mathlib`, `TauCeti`, and `PaperLib` (from `formal-papers`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This is a complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all formalizable results in `main.tex` (`sect_1.tex` and `sect_2.tex`). All external ingredients cited in the proof—Nathanson's 1972 sumset structure theorem and Higgins' 1969 isomorphism rigidity theorem for numerical semigroups—are proved unconditionally from standard axioms in `PaperLib`.

## Module Mapping

| Paper Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Remark `rem:iso-implies-ISO` | `Papers.arxiv_2310_17713.Counterexamples` | `Papers.arxiv_2310_17713.ReducedFinPowerMonoid.mapOfMonoidHom`, `Papers.arxiv_2310_17713.ReducedFinPowerMonoid.equivOfBijectiveMonoidHom` |
| Section 1, Example `exa:(1)` | `Papers.arxiv_2310_17713.Counterexamples` | `Papers.arxiv_2310_17713.Monoid.binaryMulSubmonoid`, `Papers.arxiv_2310_17713.Monoid.twoElem_classify`, `Papers.arxiv_2310_17713.ReducedFinPowerMonoid.card_two_idem_equiv`, `Papers.arxiv_2310_17713.Monoid.not_equiv_zmod_two_binaryMulSubmonoid` |
| Section 1, Example `exa:(2)` | `Papers.arxiv_2310_17713.Counterexamples` | `Papers.arxiv_2310_17713.Monoid.IsBreakable`, `Papers.arxiv_2310_17713.ReducedFinPowerMonoid.coe_mul_eq_union_of_isBreakable`, `Papers.arxiv_2310_17713.Monoid.LeftZeroUnitization`, `Papers.arxiv_2310_17713.ReducedFinPowerMonoid.leftZeroUnitizationMulEquiv`, `Papers.arxiv_2310_17713.Monoid.LeftZeroUnitization.nonempty_equiv_mulOpposite_iff` |
| Section 1, Example `exa:(3)` | `Papers.arxiv_2310_17713.Counterexamples` | `Papers.arxiv_2310_17713.ReducedFinPowerMonoid.exists_non_iso_same_card_iso`, `Papers.arxiv_2310_17713.ReducedFinPowerMonoid.CancellativeIsomorphismQuestion` |
| Section 2, Theorem `thm:FTAC` | `PaperLib.Combinatorics.Additive.NathansonStructure`, `Papers.arxiv_2310_17713.SumsetStabilization` | `Finset.exists_nathanson_sumset_decomp`, `Papers.arxiv_2310_17713.Nat.nathanson_FTAC` |
| Section 2, Lemma `lem:FTAC-decomposition` | `Papers.arxiv_2310_17713.SumsetStabilization` | `Papers.arxiv_2310_17713.NNRat.exists_clear_den_nsmul_eq`, `Papers.arxiv_2310_17713.ReducedFinAddPowerMonoid.eventually_succ_nsmul_eq_add_pair_maxElem`, `Papers.arxiv_2310_17713.ReducedFinAddPowerMonoid.eventually_succ_nsmul_eq_add_pair_maxElem_submonoid` |
| Section 2, Lemma `lem:2-element-sets-to-2-elements-sets` | `Papers.arxiv_2310_17713.MainTheorem` | `Papers.arxiv_2310_17713.ReducedFinAddPowerMonoid.equiv_pair_eq_pair_of_ne_zero`, `Papers.arxiv_2310_17713.ReducedFinAddPowerMonoid.equiv_ncard_eq_two` |
| Section 2, Lemma `lem:max-is-homomorphism` | `Papers.arxiv_2310_17713.MainTheorem` | `Papers.arxiv_2310_17713.ReducedFinAddPowerMonoid.equiv_pair_add_eq`, `Papers.arxiv_2310_17713.ReducedFinAddPowerMonoid.equiv_pair_add_of_eq`, `Papers.arxiv_2310_17713.ReducedFinAddPowerMonoid.addEquivOfPowerEquiv` |
| Section 2, Theorem `thm:Bienvenu-Geroldinger-conjecture` | `Papers.arxiv_2310_17713.MainTheorem` | `Papers.arxiv_2310_17713.AddSubmonoid.puiseux_reducedFinAddPowerMonoid_equiv_iff` |
| Section 2, Numerical-monoid Corollary | `PaperLib.NumberTheory.NumericalSemigroup.Rigidity`, `Papers.arxiv_2310_17713.MainTheorem` | `AddSubmonoid.IsNumericalSemigroup.nonempty_addEquiv_iff`, `Papers.arxiv_2310_17713.AddSubmonoid.IsNumericalSemigroup.reducedFinAddPowerMonoid_equiv_iff` |

## Upstream Reusable Components

- `PaperLib.Combinatorics.Additive.NathansonStructure`: Nathanson's 1972 sumset structure theorem (`Finset.exists_nathanson_sumset_decomp`, `Finset.exists_nathanson_sumset_decomp_nat`, `ReducedFinAddPowerMonoid.exists_nathanson_sumset_decomp`) and asymptotic sumset stabilization in $\mathbb{N}$ (`Finset.eventually_succ_nsmul_eq_add_pair_max_nat`).
- `PaperLib.NumberTheory.NumericalSemigroup.Rigidity`: Higgins' 1969 rigidity theorem for numerical semigroups (`AddSubmonoid.IsNumericalSemigroup.eq_of_surjective_addHom`, `AddSubmonoid.IsNumericalSemigroup.eq_of_addEquiv`, `AddSubmonoid.IsNumericalSemigroup.nonempty_addEquiv_iff`, `AddSubmonoid.IsNumericalSemigroup.subsingleton_addAut`).
- `PaperLib.Algebra.Group.Pointwise.PowerMonoid`: reduced finitary power monoid carriers `ReducedFinPowerMonoid` and `ReducedFinAddPowerMonoid`, elementary pairs, and functorial pushforwards.
- `TauCeti.NumberTheory.NumericalSemigroup.Basic`: numerical semigroups `AddSubmonoid.IsNumericalSemigroup`, conductors, and Frobenius numbers.
