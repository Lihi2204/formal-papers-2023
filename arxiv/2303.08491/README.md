# Many subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$ (`arXiv:2303.08491v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Klaas Pieter Hart, *Many subalgebras of
$\mathcal{P}(\omega)/\mathit{fin}$*, `arXiv:2303.08491v4` (dated 2026-04-06 in
`many-subalgebras.tex`; published in *Topology and its
Applications* 365 (2025), 109280).

## Source & Attribution

- **Title**: *Many subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$*
- **Author(s)**: Klaas Pieter Hart
- **Copyright**: Copyright © 2023 Klaas Pieter Hart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.08491 (`arXiv:2303.08491v4`); DOI: https://doi.org/10.1016/j.topol.2025.109280; *Topology and its Applications* 365 (2025), 109280
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in the compiled source
(`many-subalgebras.tex`) are formalized inside
`namespace Papers.arxiv_2303_08491`:

- **Sections 1–4 and general Section 5 constructions** ([DoubleArrow.lean](Papers/arxiv_2303_08491/DoubleArrow.lean),
  [DoubleArrowMaps.lean](Papers/arxiv_2303_08491/DoubleArrowMaps.lean), [AnalyticMaps.lean](Papers/arxiv_2303_08491/AnalyticMaps.lean),
  [CocountableSections.lean](Papers/arxiv_2303_08491/CocountableSections.lean),
  [BernsteinRecursion.lean](Papers/arxiv_2303_08491/BernsteinRecursion.lean), [BernsteinFamily.lean](Papers/arxiv_2303_08491/BernsteinFamily.lean),
  [NonSurjectivity.lean](Papers/arxiv_2303_08491/NonSurjectivity.lean), [Main.lean](Papers/arxiv_2303_08491/Main.lean),
  [BellSpaces.lean](Papers/arxiv_2303_08491/BellSpaces.lean), and the general $F$-space and $\omega^*$-surjection
  theorems in [MurrayBell.lean](Papers/arxiv_2303_08491/MurrayBell.lean)): formalized strictly under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`). Under Stone duality,
  $\mathcal{P}(\omega)/\mathit{fin}$ is realized as `(Order.Ideal.finiteIdeal ℕ).BooleanQuotient`,
  its Stone space is `{U : Ultrafilter ℕ // U.IsFree}` ($\omega^*$), and the main family
  $\{\mathcal{B}_X : X \subseteq \mathfrak{c}\}$ is `pwModFinSubalgebra X`.
- **Section 5 instantiation via Murray Bell (1983)** ([MurrayBell.lean](Papers/arxiv_2303_08491/MurrayBell.lean)):
  instantiates the spaces `bellSpace n` and subalgebras `bellModFinSubalgebra n` using Murray
  Bell's (1983) separating ccc and $\sigma$-$n$-linked subalgebras of
  $\mathcal{P}(\omega)/\mathit{fin}$, backed by one allowlisted published `megatheorem`
  (`Order.Ideal.bell_1983_exists_ccc_not_isSigmaLinked_two`) in
  `PaperLib.Order.BooleanAlgebra.BellSubalgebras` (the $n \ge 2$ $\sigma$-$n$-linked hierarchy
  `Order.Ideal.bell_1983_exists_isSigmaLinked_not_succ` is proved there under standard Lean axioms).
- **Statement note**: one minor statement discrepancy in `arXiv:2303.08491v4`
  (`C(f) ⊆ dom f`) is resolved with an explicit counterexample and repaired formulation in
  [Errata.lean](Papers/arxiv_2303_08491/Errata.lean) and documented under `## Formalization Notes` below.

## Formalization Notes

1. **Domain of the chosen section $C(f)$ (`many-subalgebras.tex:234-235, 297`, `arXiv:2303.08491v4`)**:
   Prior to Proposition 3.1, $C(f)$ is specified only as a subset of
   $\mathrm{dom}\,f$ such that $f : C(f) \to f[S(f)]$ is a bijection, while line 297 uses
   $u_{\alpha,\beta} = f_{\alpha,\beta}(a_{\alpha,\beta}) \neq a_{\alpha,\beta}$ for
   $a_{\alpha,\beta} \in C(f_{\alpha,\beta})$. For the tent map
   `Papers.arxiv_2303_08491.errataTentMap` ($x \mapsto \min(x, 1 - x)$ on $[0, 1]$),
   `Papers.arxiv_2303_08491.errataTentMap_unrestricted_section_fixes_all` shows that
   $C = f[S(f)] = [0, 1/2) \subseteq \mathrm{dom}\,f$ bijects onto $f[S(f)]$ of cardinality
   $\mathfrak{c}$ yet satisfies $f(a) = a$ everywhere on $C$. Selecting $C(f) \subseteq S(f)$ via
   `Papers.arxiv_2303_08491.CocountableIntervalMap.chosenSection` preserves the bijection onto
   $f[S(f)]$ while guaranteeing $f(a) \neq a$ on $C(f)$
   (`Papers.arxiv_2303_08491.cocountableIntervalMap_chosenSection_repaired`, formalized in
   [Errata.lean](Papers/arxiv_2303_08491/Errata.lean) and
   [CocountableSections.lean](Papers/arxiv_2303_08491/CocountableSections.lean)).
2. **Excluded set typo in transfinite recursion (`many-subalgebras.tex:299`, `arXiv:2303.08491v4`)**:
   In the proof of Proposition 3.1, the finite set avoided when choosing $b_{\alpha,\beta}$ and
   $v_{\alpha,\beta}$ is printed as $P \cup \{a_{\alpha,\beta}, v_{\alpha,\beta}\}$, a minor
   typographical slip for $P \cup \{a_{\alpha,\beta}, u_{\alpha,\beta}\}$;
   [BernsteinRecursion.lean](Papers/arxiv_2303_08491/BernsteinRecursion.lean) excludes
   $P \cup \{a_{\alpha,\beta}, u_{\alpha,\beta}\}$ as intended.

## Source-to-Module Mapping

| Paper Section | Source Lines | Lean Module(s) | Key Declarations (`Papers.arxiv_2303_08491`) |
| :--- | :--- | :--- | :--- |
| Abstract & Introduction | `many-subalgebras.tex:49-110` | [Main.lean](Papers/arxiv_2303_08491/Main.lean) | `pwModFinSubalgebra`, `exists_subalgebra_family_pwModFin`, `exists_decreasing_nat_chain_pwModFin`, `exists_decreasing_continuum_chain_pwModFin`, `exists_decreasing_real_chain_pwModFin` |
| Section 1 (Preliminaries: Stone duality, Bernstein sets, $\omega^*$ images) | `many-subalgebras.tex:125-154` | `PaperLib.Topology.Compactification.UltrafilterRemainder`, `PaperLib.SetTheory.Descriptive.BernsteinSet`, [AnalyticMaps.lean](Papers/arxiv_2303_08491/AnalyticMaps.lean) | `Order.Ideal.finiteQuotientOrderIsoClopens`, `TopologicalSpace.exists_continuous_surjective_ultrafilterRemainder_nat`, `StoneSpectrum.exists_continuous_surjective_iff_exists_injective_boundedLatticeHom`, `Descriptive.IsBernsteinSet`, `isBernsteinSet_iff_forall_isClosed_countable` |
| Section 2 (The spaces $\mathbb{A}_X$, quotient maps, embeddings) | `many-subalgebras.tex:155-217` | [DoubleArrow.lean](Papers/arxiv_2303_08491/DoubleArrow.lean), [DoubleArrowMaps.lean](Papers/arxiv_2303_08491/DoubleArrowMaps.lean), [NonSurjectivity.lean](Papers/arxiv_2303_08491/NonSurjectivity.lean), [Main.lean](Papers/arxiv_2303_08491/Main.lean) | `SplitDoubleArrow`, `SplitDoubleArrow.zeroDimensionalSpace_of_dense_Ioo_compl`, `SplitDoubleArrow.mapOfSubset`, `SplitDoubleArrow.embedOfSubset`, `SplitDoubleArrow.unitIntervalHomeomorph`, `exists_continuous_surjective_ultrafilterRemainder_doubleArrow`, `FamilySpace`, `familyQuotientMap` |
| Section 3 (The family $\mathcal{F}$ and Bernstein sets $\{V\} \cup \{A_\alpha\}$) | `many-subalgebras.tex:218-341` | [AnalyticMaps.lean](Papers/arxiv_2303_08491/AnalyticMaps.lean), [CocountableSections.lean](Papers/arxiv_2303_08491/CocountableSections.lean), [BernsteinRecursion.lean](Papers/arxiv_2303_08491/BernsteinRecursion.lean), [BernsteinFamily.lean](Papers/arxiv_2303_08491/BernsteinFamily.lean) | `CocountableIntervalMap`, `CocountableIntervalMap.exists_nat_bool_embedding_of_not_countable_imageS`, `CocountableIntervalMap.chosenSection`, `card_cocountableIntervalMap`, `bernsteinFamilyV`, `bernsteinFamilyA`, `exists_pairwiseDisjoint_bernstein_family` |
| Section 4 (Non-existence of continuous surjections) | `many-subalgebras.tex:342-442` | [NonSurjectivity.lean](Papers/arxiv_2303_08491/NonSurjectivity.lean), [CocountableSections.lean](Papers/arxiv_2303_08491/CocountableSections.lean) | `countable_range_continuousMap_doubleArrow`, `not_exists_continuous_surjective_familySpace`, `exists_cocountableIntervalMap_of_isBernsteinSet` |
| Section 5 (Murray Bell's answer: $X_n$, $\sigma$-$n$-linked $C_n$, $\omega^* \twoheadrightarrow X_1$, $F$-space) | `many-subalgebras.tex:444-509` | [BellSpaces.lean](Papers/arxiv_2303_08491/BellSpaces.lean), [MurrayBell.lean](Papers/arxiv_2303_08491/MurrayBell.lean) | `BellTailSum`, `BellCompactSpace`, `clopenSlice`, `isSigmaLinked_clopens_bellCompactSpace`, `bellQuotientMap`, `isFSpace_ultrafilterRemainder`, `bellFirstRemainderSurjection`, `bellRemainderSurjection`, `bellModFinSubalgebra`, `bellModFinSubalgebra_antitone`, `not_exists_injective_boundedLatticeHom_bellModFinSubalgebra`, `isSigmaLinked_bellModFinSubalgebra`, `not_isSigmaLinked_succ_bellModFinSubalgebra`, `exists_bell_decreasing_nat_chain_pwModFin` |
| Statement notes & repair | `many-subalgebras.tex:234-235, 297` | [Errata.lean](Papers/arxiv_2303_08491/Errata.lean) | `errataTentMap`, `errataTentMap_unrestricted_section_fixes_all`, `cocountableIntervalMap_chosenSection_repaired` |

## Build

From the repository root:

```bash
lake build
lake exe PaperLib/axioms --root Papers
lake exe PaperLib/runLinter --no-build
```
