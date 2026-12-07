# The History of the General Adjoint Functor Theorem (`arXiv:2310.19528`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hans-E. Porst, *The history of the General Adjoint Functor Theorem* (`arXiv:2310.19528`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on statement discrepancies encountered while formalizing the staged LaTeX source of Hans-E. Porst, *The history of the General Adjoint Functor Theorem* (`arXiv:2310.19528`, `main.tex`).

### 1. Appendix Remark 6 and Section 2.1: Limit Creation and Reflection of Isomorphisms on `TSet`

- **Source location (`arXiv:2310.19528`)**:
  - Appendix, Remark 6 (`main.tex`, lines 598–602):
    > *"These axioms imply that $T$-sets and $T$-mappings form a complete concrete category $\mathcal{T}$, with limits created by the forgetful functor. Indeed, the forgetful functor creates products by axioms $\mathbf{P}_1$ and $\mathbf{P}_2$ and it creates equalizers and intersections by Axioms $\mathbf{S}_1$ and $\mathbf{S}_2$ in connection with Axiom $\mathbf{I}_2$. Hence, isomorphisms are reflected by the forgetful functor $\lvert - \rvert$ (see e.g [AHS, 17.14.]) as stated in Section 2.1."*
  - Section 2.1, *Properties of $\mathcal{T}$* (`main.tex`, line 314):
    > *"The forgetful functor $\mathcal{T} \xrightarrow{\lvert - \rvert} \mathit{Set}$ creates products, equalizers, and intersections and reflects isomorphisms."*
  - Appendix Example (`main.tex`, line 545):
    > *"EXAMPLE. If $T$ is the structure of group the $T$-mappings are the homomorphisms; if $T$ is the structure of topological space the $T$-mappings are the continuous ones."*

- **Mathematical analysis**:
  Samuel's axioms `A₁`–`A₃`, `I₁`–`I₂`, `S₁`–`S₂`, and `P₁`–`P₂` (`IsSamuelStructure T`) guarantee that `TSet T` has all small limits (`TSet.hasLimitsOfSize`) and that the forgetful functor `forget (TSet T)` **preserves** (and lifts) products, equalizers, and intersections (`TSet.preservesLimitsOfSize`). However, in the standard categorical sense of limit creation (`CategoryTheory.CreatesLimitsOfSize`, matching Adámek–Herrlich–Strecker [AHS, Definition 13.17 & Proposition 13.14 / 17.14]), creating limits requires **reflecting** limits as well—and in particular requires `(forget (TSet T)).ReflectsIsomorphisms` (every bijective `T`-mapping is a `T`-isomorphism).

  Samuel's Appendix explicitly includes the structure `Top` of topological spaces and continuous maps (`main.tex`, line 545). Every subset of a topological space carries an induced subspace topology satisfying `I₁`–`I₂`, and arbitrary products carry the Tychonoff product topology satisfying `P₁`–`P₂`, so `Top` satisfies all of Samuel's axioms `A₁`–`A₃`, `I₁`–`I₂`, `S₁`–`S₂`, `P₁`–`P₂`, and `S₃`. Yet on the two-point set `Bool`, the identity map from the discrete topology `⊥` to the indiscrete topology `⊤` is a continuous bijection whose inverse is not continuous, so `forget Top` neither reflects isomorphisms nor creates limits (for instance, on the `Discrete PUnit` diagram mapping to `(Bool, ⊤)`, the non-isomorphic cone `(Bool, ⊥) ⟶ (Bool, ⊤)` maps to a limit cone in `Set` without being a limit cone in `Top`).

- **Compiling Lean counterexamples and exact characterization**:
  In `Papers/arxiv_2310_19528/ConcreteLimits.lean` and `Papers/arxiv_2310_19528/TopologicalExamples.lean` (inside `namespace Papers.arxiv_2310_19528`):
  - `topStructureKind`, `instIsTransportableTopStructureKind`, `instIsSamuelStructureTopStructureKind`, and `hasSizeBound_topStructureKind` verify that topological spaces satisfy all of Samuel's axioms.
  - `topStructureKind_not_reflectsIsomorphisms` and `topStructureKind_not_createsLimitsOfSize` (together with `topCat_not_reflectsIsomorphisms` and `topCat_not_createsLimitsOfSize` on Mathlib's `TopCat`) prove that the forgetful functor on `Top` neither reflects isomorphisms nor creates small limits.
  - Likewise, Hausdorff topological groups (`hausTopGrpStructureKind`, Samuel's motivating example from Section 1.3) satisfy `IsTransportable`, `IsSamuelStructure`, and `HasSizeBound`, yet `hausTopGrpStructureKind_not_reflectsIsomorphisms` and `hausTopGrpStructureKind_not_createsLimitsOfSize` (witnessed by `id : (Multiplicative ℝ, ⊥) ⟶ (Multiplicative ℝ, Euclidean)`) show that `forget (TSet hausTopGrpStructureKind)` also neither reflects isomorphisms nor creates small limits.
  - `TSet.hasLimitsOfSize` and `TSet.preservesLimitsOfSize` prove unconditional small-completeness and limit preservation under `IsSamuelStructure T`.
  - `TSet.nonempty_createsLimitsOfSize_iff_reflectsIsomorphisms` proves the exact characterization: under `IsSamuelStructure T`, `Nonempty (CreatesLimitsOfSize.{u, u} (forget (TSet T))) ↔ (forget (TSet T)).ReflectsIsomorphisms` (which holds for `grpStructureKind` and `compHausStructureKind`). Notably, Samuel's two-step universal mapping theorem (`samuel_universalMapping_of_hasSizeBound`, `compHaus_universal_via_samuel`, `hausTopGrp_universal_via_samuel`) only requires `IsTransportable` and `IsSamuelStructure` on the codomain `T` together with `(S-T)₃`—applying directly even when neither domain `Top` nor codomain `HausTopGrp` reflects isomorphisms or creates limits.

### 2. Section 1.2 Prose Note: Direction of the Inclusion Functor for Stone–Čech Compactification

- **Source location (`arXiv:2310.19528`)**:
  Section 1.2, *The Stone–Čech-compactification* (`main.tex`, line 255):
  > *"He then proves ... that the embedding of $S$ into $\beta(S)$ is $E$-universal for the functor $E$ embedding the category completely regular spaces into the category of compact Hausdorff spaces and that this property characterizes $\beta(S)$."*

- **Formalization note**:
  For $\eta_S \colon S \to E(\beta(S))$ to be an $E$-universal arrow (matching Section 2.2, line 391, where $E \colon \mathcal{T} \to \mathcal{S}$ goes from the target structure $\mathcal{T}$ to the base structure $\mathcal{S}$), $E$ is the full inclusion functor from compact Hausdorff spaces **into** completely regular (or topological) spaces (`compHausToTop : CompHaus.{u} ⥤ TopCat.{u}`), rather than in the opposite direction. In `Papers/arxiv_2310_19528/TopologicalExamples.lean`, `stoneCech_isUniversal` and `stoneCech_t35_isDenseEmbedding_and_characterization` formalize the universal property and uniqueness characterization along `compHausToTop`.

## Source & Attribution

- **Title**: *The history of the General Adjoint Functor Theorem*
- **Author(s)**: Hans-E. Porst
- **Copyright**: Copyright © 2023 Hans-E. Porst (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.19528 (`arXiv:2310.19528v2`); arXiv math.CT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, remarks, facts, propositions, proof steps, and concrete historical examples in the compiled LaTeX source (`arXiv:2310.19528`) are formalized in Lean 4 inside `namespace Papers.arxiv_2310_19528` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or unproved external pillars. Biographical and bibliographic commentary in Section 4.2 is non-mathematical narrative prose; Section 4.1's mathematical observation (Mac Lane's profunctorial interpretation of `(S-T)`-mappings) is formalized in `concreteFunHom_precomp_mem` and `concreteFunHom_comp_mem`.

Note on source versioning: the staged source `SOURCE_LICENSE.txt` records `arXiv:2310.19528` without an explicit `vN` suffix (`Publication Date: 2023-10-30`, with header comment `%As of 2024/05/12 (submitted to arXiv)` in `main.tex`). All references correspond to the staged `main.tex`.

## Mathematical Summary & Module Map

Porst analyzes Pierre Samuel's 1948 paper *On universal mappings and free topological groups* alongside the classical universal constructions of the 1920s–1940s and Peter Freyd's 1960/1964 General Adjoint Functor Theorem (GAFT), showing that Samuel axiomatized concrete categories over `Set` and proved the universal-arrow core of GAFT fifteen years before Freyd's publication.

| Module | Contents | Key Declarations (in `Papers.arxiv_2310_19528`) |
|:--- |:--- |:--- |
| `SamuelStructures.lean` | Bourbaki/Samuel structure kinds (`A₁`–`A₃`), `T`-sets, fiber-smallness and transportability, induced structures (`I₁`–`I₂`), `T`-closed subsets and `T`-closure, axioms `S₁`, `S₂`, `P₁`, `P₂`, `Axiom S₃`, Fact 1, `(S-T)`-mappings, equivalence `(S-T)₃ ↔ (S-T)₃'`, and Remark 2 independence witness (`ℤ ↪ ℚ`) | `StructureKind`, `TSet`, `FiberSmall`, `IsTransportable`, `IsInduced`, `IsTClosed`, `closure`, `IsSamuelStructure`, `HasSizeBound`, `fact_hasSizeBound`, `fact_hasSizeBound_isoClassOver`, `STMapping`, `STMapping.hasSubobjectCorestriction_iff_hasIntersectionCorestriction`, `STMapping.closure_corestriction_mem`, `exists_stMapping_not_hasSubobjectCorestriction` |
| `ConcreteLimits.lean` | Completeness and limit preservation of `TSet T`, equivalence of limit creation and isomorphism reflection on `TSet T`, the `Top` counterexample to Appendix Remark 6, concrete limit preservation, Remark 4 characterization of `(S-T)₂` and `(S-T)₃`, and Section 4.1 profunctoriality | `TSet.hasLimitsOfSize`, `TSet.preservesLimitsOfSize`, `TSet.nonempty_createsLimitsOfSize_iff_reflectsIsomorphisms`, `topStructureKind`, `topStructureKind_not_reflectsIsomorphisms`, `topStructureKind_not_createsLimitsOfSize`, `preservesLimitsOfSize_of_concrete`, `preservesLimitsOfSize_of_concreteFunHom_two_three`, `concreteFunHom_rem_two_iff`, `concreteFunHom_rem_two_automatic`, `concreteFunHom_precomp_mem` |
| `ConcreteConverse.lean` | Converse of Appendix Remark 6: categorical `A₃`, `P₁`–`P₂`, `S₁`–`S₂`, `I₁`–`I₂` for any concrete category whose forgetful functor creates small limits, plus reconstruction of a transportable `IsSamuelStructure` (`structureKindOfConcreteCategory hSmall`) and concrete equivalence `TSet ≌ C` under strict-fiber smallness and transportability along bijections | `isIso_iff_bijective_and_inv_hom_of_createsLimits`, `structureKindOfConcreteCategory`, `isTransportable_structureKindOfConcreteCategory`, `isSamuelStructure_structureKindOfConcreteCategory`, `reflectsIsomorphisms_structureKindOfConcreteCategory`, `equivalenceOfStructureKindOfConcreteCategory` |
| `UniversalMappings.lean` | Universal mapping problem, Freyd's small-category observation (`SmallComplete`), Samuel's two-step product-and-closure construction, Condition `SolSet` and equivalence with `SolutionSetCondition`, Proposition 5, and the Samuel–Freyd GAFT + Kan's passage to left adjoints | `IsUniversalSTMapping`, `small_category_universal_arrow`, `STMapping.HasSolSet`, `HasObjectSolSet`, `hasObjectSolSet_iff_solutionSetCondition`, `samuel_step2_equalizer_diagram`, `samuel_universalMapping_of_solSet`, `samuel_universalMapping_of_hasSizeBound`, `prop_one_tSet`, `prop_one_concrete`, `gaft_of_hasObjectSolSet`, `isRightAdjoint_iff_preservesLimits_and_hasObjectSolSet` |
| `FreeGroupExample.lean` | Free groups (Section 1.1), the paradigmatic group structure `T_Grp` (Section 2.1, Appendix), word-union `Axiom S₃` bound, Kakutani's `max (#X) ℵ₀` subgroup bound, and concrete instantiations of Proposition 5 | `setStructureKind`, `grpStructureKind`, `closure_grpStructureKind`, `card_subgroup_closure_le_words`, `card_subgroup_closure_le_max_aleph0`, `grpWordKappa`, `hasSizeBound_grpStructureKind`, `freeGroup_isUniversal`, `grp_universal_via_prop_one_tSet`, `grp_universal_via_prop_one_concrete` |
| `TopologicalExamples.lean` | Stone–Čech compactification (Section 1.2) and Markov/Kakutani free Hausdorff topological groups (Section 1.3), realized both on Mathlib/`PaperLib` carriers and as Samuel structures with ultrafilter and Kakutani cardinal bounds | `stoneCech_isUniversal`, `stoneCech_dense_and_bounded_real_extension`, `stoneCech_t35_isDenseEmbedding_and_characterization`, `compHausStructureKind`, `hasSizeBound_compHausStructureKind`, `compHaus_universal_via_samuel`, `hausTopGrpStructureKind`, `hasSizeBound_hausTopGrpStructureKind`, `hausTopGrpStructureKind_not_reflectsIsomorphisms`, `hausTopGrp_universal_via_samuel`, `markovFreeTopologicalGroup_isUniversal_and_embedding` |

See `## Formalization Notes` for statement notes on Appendix Remark 6 / Section 2.1 (limit creation vs. limit preservation for `Top` and `HausTopGrp`) and Section 1.2 (inclusion direction prose).
