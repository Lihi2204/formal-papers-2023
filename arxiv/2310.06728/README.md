# Fuzzy Semigroups via Semigroups (`arXiv:2310.06728v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Fuzzy semigroups via semigroups*
- **Author(s)**: Anjeza Krakulli, Elton Pasku
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2310.06728 (`arXiv:2310.06728v1`); arXiv math.GM (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, lemmas, propositions, and theorems of `arXiv:2310.06728v1`, including full proofs of the classical semigroup theorems cited in the paper (Steinfeld 1978 Theorem 9.3, Saito 1973, and Howie 1995 Proposition 4.1.2 and Theorem 4.1.3). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

## Module Structure and Source Mapping

| Source section & items (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction; Steinfeld Thm 9.3, Saito Thm `\label{tsaito}`) | `PaperLib.GroupTheory.Semigroup.QuasiIdeal`, `PaperLib.GroupTheory.Semigroup.SemilatticeDecomposition`, `Papers.arxiv_2310_06728.Defs` | `Semigroup.IsQuasiIdeal`, `Semigroup.isRegular_tfae`, `Semigroup.saito_tfae`, `fuzzyComp`, `IsFuzzySubsemigroup`, `IsFuzzyLeftIdeal`, `IsFuzzyRightIdeal`, `IsFuzzyQuasiIdeal`, `fuzzyChar`, `levelCut` |
| Section 2 (Prop `\label{fs=s}`, reverse map $\tilde{\Psi}$) | `Papers.arxiv_2310_06728.Correspondence` | `psi`, `psi_bijective`, `psiEquiv`, `psiTilde`, `subset_hypograph_psiTilde`, `psiTilde_psi`, `psiTilde_surjective`, `not_injective_psiTilde` |
| Section 3 (Prop `\label{fl=l}`, Prop `\label{fr=r}`, Lemma `\label{lm}`, quasi-ideal bijection) | `Papers.arxiv_2310_06728.Correspondence` | `psiLeft_bijective`, `psiRight_bijective`, `IsFuzzyQuasiIdeal.le_of_mul_eq_family`, `isQuasiIdeal_hypograph`, `psiQuasi_bijective` |
| Section 4 (Lemma `\label{comp}`, Thm `\label{osreg}`) | `Papers.arxiv_2310_06728.RegularSemigroups` | `fuzzyComp_fuzzyChar`, `isRegular_fuzzy_tfae`, `fuzzyQuasiIdealSemigroup`, `isRegular_fuzzyQuasiIdeal` |
| Section 5 (Def `\label{fsl}`, Prop `\label{sd-fsd}`, Prop `\label{f2s}`, Def `\label{flsimp}`, Thm `\label{tsaito+fuzzy}`, Def `\label{fcs}`, Thm 5.2) | `Papers.arxiv_2310_06728.SemilatticeDecompositions`, `PaperLib.GroupTheory.Semigroup.SemilatticeDecomposition` | `IsFuzzySemilatticeFamily`, `isFuzzySemilatticeOfSubsemigroups_of_hasFullSemilatticeDecomp`, `isSemilatticePartition_levelSlice`, `IsLeftSimpleFuzzySubsemigroup`, `isFuzzySemilatticeOfLeftSimple_iff_isSemilatticeOfLeftSimple`, `saito_fuzzy_tfae`, `IsCompletelySimpleFuzzySubsemigroup`, `isUnionOfGroups_iff_isFuzzySemilatticeOfCompletelySimple`, `isFuzzySemilatticeOfCompletelySimple_of_isUnionOfGroups` |

## Shared Semigroup Background

The classical semigroup characterizations invoked by the paper are formalized as paper-independent modules:

- `PaperLib.GroupTheory.Semigroup.QuasiIdeal`: semigroup quasi-ideals (`Semigroup.IsQuasiIdeal`, `Semigroup.QuasiIdeal`), direct-product regularity, and Steinfeld's five-way regularity characterization (`Semigroup.isRegular_tfae`).
- `PaperLib.GroupTheory.Semigroup.SemilatticeDecomposition`: left regular semigroups (`Semigroup.IsLeftRegularSemigroup`), Saito's characterization of semilattices of left simple semigroups (`Semigroup.saito_tfae`), and the Clifford–Howie characterization of completely regular semigroups (`Semigroup.IsCompletelySimple.isUnionOfGroups`, `Semigroup.isUnionOfGroups_iff_isSemilatticeOfCompletelySimple`).
