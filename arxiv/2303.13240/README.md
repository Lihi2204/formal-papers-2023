# Equations over Solvable Groups (`arXiv:2303.13240v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Anton A. Klyachko, Mikhail A. Mikheenko, and Vitaly A. Roman'kov,
*Equations over solvable groups* (`arXiv:2303.13240v3`, *Journal of Algebra*, 638 (2024), 739–750),
carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Equations over solvable groups*
- **Author(s)**: Anton A. Klyachko, Mikhail A. Mikheenko, Vitaly A. Roman'kov
- **Copyright**: Copyright © 2023 Anton A. Klyachko, Mikhail A. Mikheenko, Vitaly A. Roman'kov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.13240 (`arXiv:2303.13240v3`); DOI: https://doi.org/10.1016/j.jalgebra.2023.10.004; Journal of Algebra, 638 (2024), 739-750
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Complete formalization of every definition, lemma, proposition, main theorem (both simplified and
full forms), remark, and corollary in `RAZR-U-E.TEX`
(`arXiv:2303.13240v3`).

## Module Map (`Papers.arxiv_2303_13240`)

| Paper Section & Result | Lean Module | Key Declarations (`Papers.arxiv_2303_13240.*`) |
| :--- | :--- | :--- |
| §0 & §3, Main Theorem (full form) | `Papers/arxiv_2303_13240/MainTheorem.lean` | `isHowieQuasivariety_classExtension_torsionFreeAbelian` |
| §0, Solvable subnormal-series corollaries & separation witness | `Papers/arxiv_2303_13240/MainTheorem.lean` | `HasAbelianSubnormalSeries`, `HasTorsionFreeAbelianSubnormalSeries`, `isHowieQuasivariety_hasAbelianSubnormalSeries`, `isHowieQuasivariety_hasTorsionFreeAbelianSubnormalSeries`, `isSolvableInClass_hasAbelianSubnormalSeries`, `isSolvableInClass_hasTorsionFreeAbelianSubnormalSeries`, `derivedLength_le_of_hasAbelianSubnormalSeries`, `derivedLength_le_of_hasTorsionFreeAbelianSubnormalSeries`, `isMulTorsionFree_of_hasTorsionFreeAbelianSubnormalSeries`, `hasAbelianSubnormalSeries_two_not_torsionFree_witness` |
| §1, Lemma 1 (metabelian obstruction) | `Papers/arxiv_2303_13240/MetabelianWitnesses.lean` | `isMetabelian_conj_prod_eq_one` |
| §1, Witness groups for Proposition 1(a) & 1(b) | `Papers/arxiv_2303_13240/MetabelianWitnesses.lean` | `affine7A`, `affine7C`, `natCard_affineGroup_zmod_seven`, `MetabelianShiftGroup`, `TorsionFreeMetabelianWitness`, `derivedLength_torsionFreeMetabelianWitness`, `tfWitnessSub1`, `tfWitnessSub2` |
| §0 & §1, Proposition 1(a), Proposition 1(b), derived-length vs. series-length separation, & non-Howie metabelian variety | `Papers/arxiv_2303_13240/DiscouragingExamples.lean` | `metabelianObstructionWord`, `exists_finite_metabelian_unimodular_not_solvable`, `hasTorsionFreeAbelianSubnormalSeries_three_tfWitness`, `exists_torsionFree_metabelian_unimodular_not_solvable_solvable_in_three_step`, `not_hasAbelianSubnormalSeries_two_tfWitness`, `not_hasTorsionFreeAbelianSubnormalSeries_two_tfWitness`, `derivedLength_lt_min_abelianSubnormalSeries_witness`, `not_isHowieClass_isMetabelian`, `not_isHowieQuasivariety_isMetabelian`, `howieSubClass_isMetabelian_strict_witness` |
| §2, Proposition 2, Consequence 1, & Consequence 2 | `Papers/arxiv_2303_13240/QuasivarietyHowie.lean` | `howieSubClass_eq_howieFinSubClass`, `isQuasivariety_howieSubClass`, `isQuasivariety_howieFinSubClass`, `howieSubClass_qvar_mem_eq`, `isHowieQuasivariety_qvar_mem`, `isHowieClass_iff_le_howieFinSubClass`, `isHowieClass_iff_forall_finite` |
| §3, Main Theorem (simplified form) | `Papers/arxiv_2303_13240/MainTheorem.lean` | `mainTheorem_simplified` |
| §3, Key observation $(*)$ & split-extension construction | `Papers/arxiv_2303_13240/SemidirectNonsingular.lean` | `augmentationIdeal`, `isPrime_augmentationIdeal`, `finsuppProdEquivFinsuppMonoidAlgebra`, `isNonsingular_orbit_of_isNonsingular`, `semidirectBaseOvergroup`, `exists_semidirect_solution_of_trivial_quotient` |
| §3, Lemma 2 (prime-ideal descent of linear dependence) | `Papers/arxiv_2303_13240/PrimeLinearDependence.lean` | `not_linearIndependent_quotient_of_not_linearIndependent`, `not_linearIndependent_quotient_of_not_linearIndependent_fin`, `linearIndependent_of_linearIndependent_quotient` |

## Supporting General Infrastructure (`PaperLib`)

- `PaperLib/GroupTheory/Variety/Quasivariety.lean`: group quasivarieties (`Group.Quasivariety`,
  `Group.IsQuasivariety`, `Group.qvar`), Mal'cev's reduced-product characterization
  (`Group.isQuasivariety_iff_closed`), extension products (`Group.ClassExtension`), and Mal'cev's
  product theorem (`Group.isQuasivariety_classExtension`).
- `PaperLib/GroupTheory/GroupExtension/KaloujnineKrasner.lean`: Kaloujnine–Krasner wreath
  embedding (`RegularWreathProduct.kaloujnineKrasnerSubgroupHom`), quotient functoriality
  (`RegularWreathProduct.mapRightOfInjective`), regular wreath semidirect equivalence
  (`RegularWreathProduct.mulEquivSemidirectProduct`), semidirect free-product decomposition
  (`SemidirectProduct.coprodFreeGroupMulEquiv`), and domain property for torsion-free commutative
  group rings (`MonoidAlgebra.isDomain_of_isMulTorsionFree`).
- `PaperLib/GroupTheory/Equations/Nonsingular.lean`: exponent-sum homomorphisms, nonsingular and
  unimodular systems (`TauCeti.GroupAlgGeom.IsNonsingular`, `TauCeti.GroupAlgGeom.IsUnimodular`),
  solvability in a class (`TauCeti.GroupAlgGeom.IsSolvableInClass`), Howie classes and
  quasivarieties (`TauCeti.GroupAlgGeom.IsHowieClass`, `TauCeti.GroupAlgGeom.IsHowieQuasivariety`),
  and unconditional proofs that trivial, torsion-free abelian, and arbitrary abelian groups form
  Howie quasivarieties.

## Formalization Notes

All formalizable definitions, lemmas, propositions, main theorems, and corollaries in the compiled
source `RAZR-U-E.TEX` (`arXiv:2303.13240v3`, *Equations over solvable
groups* by Anton A. Klyachko, Mikhail A. Mikheenko, and Vitaly A. Roman'kov) are mathematically
sound and were formalized directly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### Routine Formalization Conventions

- **Universe polymorphism**: Classes of groups are formalized at an arbitrary fixed universe `u`
  (`K : ∀ (G : Type u) [Group G], Prop`), matching the universe-relative formulation of Mal'cev's
  characterization and product theorems for quasivarieties.
- **Indexing of subnormal series**: A subnormal series of length $n$ is indexed by `Fin (n + 1)` as
  a chain of subgroups $G = H_0 \ge H_1 \ge \dots \ge H_n = \bot$ with $(H_{i+1}).\mathrm{subgroupOf}\ H_i \trianglelefteq H_i$.
