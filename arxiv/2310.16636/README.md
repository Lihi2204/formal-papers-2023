# Strict Monadic Topology II: Descent for Closure Spaces (`arXiv:2310.16636v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of George Janelidze and Manuela Sobral, *"Strict monadic topology II: descent for closure spaces"* (`arXiv:2310.16636v1`).

## Formalization Notes

The following two items record minor edge-case discrepancies identified when formalizing George Janelidze and Manuela Sobral, *"Strict monadic topology II: descent for closure spaces"* (`arXiv:2310.16636v1`, `main.tex`).

### 1. Zero-indexed union in Proposition 2.7 (`main.tex`, lines 183–212)

- **Source location**: `main.tex` (`arXiv:2310.16636v1`), lines 183–188 and Proposition 2.7 (lines 189–212).
- **Note**: The preprint defines $p_0(X) = X$, $p_{\lambda+1}(X) = p(\overline{p^{-1}(p_\lambda(X))})$, $p_\mu(X) = \bigcup_{\lambda < \mu} p_\lambda(X)$ for limit ordinals $\mu$, and sets $p_\infty(X) = \bigcup_\lambda p_\lambda(X)$ including $\lambda = 0$. It then asserts at lines 186 and 208 that $p_\infty(X) \subseteq p(E)$ for every $X \subseteq B$, deducing that $\overline{X} \subseteq p_\infty(X)$ for all $X \subseteq B$ implies $B = \overline{B} \subseteq p_\infty(B) \subseteq p(E)$ and hence surjectivity of $p$. When $E = \emptyset$ and $B = \{*\}$ is the one-point discrete closure space, the unique map $p : \emptyset \to \{*\}$ satisfies $p_0(X) = X$ and $p_\lambda(X) = \emptyset$ for every $\lambda \ge 1$, so $\bigcup_{\lambda \ge 0} p_\lambda(X) = X = \overline{X}$ for all $X \subseteq B$, while $\bigcup_{\lambda \ge 0} p_\lambda(B) = B \not\subseteq \emptyset = p(E)$ and $p$ is neither surjective nor a regular epimorphism.
- **Lean counterexample**: `Papers.arxiv_2310_16636.ClosureSpaceCat.prop_2_7_zero_indexed_counterexample` in `Papers/arxiv_2310_16636/ClosureSpaces.lean` (lines 958–995).
- **Formalized statement**: Define $p_\infty^+(X) = \bigcup_\lambda p_{\lambda+1}(X)$ over successor ordinals (`ClosureSpaceCat.transfiniteClosure`), so $p_\infty^+(X) \subseteq p(E)$ holds unconditionally (`ClosureSpaceCat.transfiniteClosure_subset_range`). With this definition, Proposition 2.7 holds verbatim (`ClosureSpaceCat.isRegularEpi_tfae_transfinite` and `ClosureSpaceCat.isRegularEpi_iff_closure_eq_transfiniteClosure`).

### 2. Omitted surjectivity hypothesis in Proposition 2.10(d) (`main.tex`, lines 234–242)

- **Source location**: `main.tex` (`arXiv:2310.16636v1`), Proposition 2.10(d) (line 240).
- **Note**: Proposition 2.10 lists four conditions on a morphism $p : E \to B$ in $\mathbf{CLS}$ as equivalent:
  - (a) $p$ is a pullback-stable regular epimorphism;
  - (b) $\overline{X} \subseteq p(\overline{p^{-1}(X)})$ for every $X \subseteq B$;
  - (c) $\overline{X} = p(\overline{p^{-1}(X)})$ for every $X \subseteq B$;
  - (d) $p(\overline{p^{-1}(X)})$ is closed for every $X \subseteq B$.

  In general, (d) does not imply surjectivity of $p$. Let $E = \{*\}$ be the one-point discrete closure space, let $B = \{\mathrm{false}, \mathrm{true}\}$ carry the closure space structure whose closed sets are $\{\emptyset, \{\mathrm{true}\}, B\}$, and let $p : E \to B$ be the constant map $p(*) = \mathrm{true}$. For every $X \subseteq B$, the image $p(\overline{p^{-1}(X)})$ is either $\{\mathrm{true}\}$ (if $\mathrm{true} \in X$) or $\emptyset$ (if $\mathrm{true} \notin X$), both of which are closed in $B$, so (d) holds; however, $p$ is not surjective, not a descent morphism, and $\overline{\{\mathrm{false}\}} = B \not\subseteq \emptyset = p(\overline{p^{-1}(\{\mathrm{false}\})})$.
- **Lean counterexample**: `Papers.arxiv_2310_16636.ClosureSpaceCat.prop_2_10_d_counterexample` in `Papers/arxiv_2310_16636/ClosureSpaces.lean` (lines 1315–1383).
- **Formalized statement**: Condition (d) is augmented with surjectivity of $p$ (`Function.Surjective (ClosureSpaceCat.toFun p) ∧ ∀ X : Set B, ClosureSpace.IsClosed (ClosureSpaceCat.toFun p '' ClosureSpace.closure (ClosureSpaceCat.toFun p ⁻¹' X))`), under which all four conditions (a)–(d) are equivalent (`ClosureSpaceCat.isDescentMorphism_tfae_cls`).

## Source & Attribution

- **Title**: *Strict monadic topology II: descent for closure spaces*
- **Author(s)**: George Janelidze, Manuela Sobral
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2310.16636 (`arXiv:2310.16636v1`); arXiv math.CT (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, propositions, lemmas, theorems, counterexamples, and remarks across Sections 1–7 of `main.tex` (`arXiv:2310.16636v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2310_16636`:

- **Shared mathematical carriers**:
  - `PaperLib.Topology.ClosureSpace.Basic`: universe-polymorphic `ClosureSpace` (closed-set / Moore-family structure), closure operator `ClosureSpace.closure`, equivalence with `ClosureOperator` (`ClosureSpace.equivClosureOperator`), closure-preserving maps (`ClosureSpace.IsClosureMap`), closed/open maps (`ClosureSpace.IsClosedMap`, `ClosureSpace.IsOpenMap`), and embeddings from `TopologicalSpace` and `Preorder`.
  - `PaperLib.CategoryTheory.EffectiveEpi.Descent` and `PaperLib.CategoryTheory.EffectiveEpi.DescentMorphism`: descent data (`DescentCategory`), descent morphisms (`DescentCategory.IsDescentMorphism`), effective descent morphisms (`DescentCategory.HasEffectiveDescent`), comparison adjunction (`DescentCategory.comparisonAdjunction`), internal equivalence relations (`DiscreteFibEqRel`), and universal effective epimorphisms (`UniversalEffectiveEpi`).
- **Paper modules (`Papers.arxiv_2310_16636`)**:
  - All categorical and closure-theoretic constructions, proofs, and worked examples of Sections 1–7, together with formal disproofs and adjusted formulations for two minor edge-case omissions in Propositions 2.7 and 2.10(d) (documented in `## Formalization Notes`).

## Section-to-Module Mapping

| Source section (`main.tex`) | Lean module | Main formalized declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction, lines 76–96) | `Papers/arxiv_2310_16636/ClosureSpaces.lean` | `ClosureSpace`, `ClosureSpace.closure`, `ClosureSpace.equivClosureOperator` |
| Section 2 (Category $\mathbf{CLS}$ & descent morphisms, lines 97–267) | `Papers/arxiv_2310_16636/ClosureSpaces.lean` | `ClosureSpaceCat`, `instIsTopologicalFunctorForget`, `isPullback_iff_cls`, `isColimit_cofork_iff_cls`, `isRegularEpi_iff_cls` (Cor. 2.3), `hom_tfae_cls` (Prop. 2.4), `isClosedMap_tfae_cls` (Prop. 2.5), `isOpenMap_tfae_cls` (Prop. 2.6), `transfiniteClosure`, `isRegularEpi_tfae_transfinite` (Prop. 2.7), `closure_pullbackObj_eq` (Prop. 2.8), `isPullback_subspace_inclusion` (Prop. 2.9), `isDescentMorphism_tfae_cls` (Prop. 2.10) |
| Section 3 (General remarks on descent, lines 268–308) | `Papers/arxiv_2310_16636/FiniteDescent.lean` | `rem_3_2_a_equiv_discreteFibEqRel`, `rem_3_2_b_comparisonAdjunction`, `rem_3_2_b_coequalizer_desc`, `rem_3_2_c_hasEffectiveDescent_iff`, `rem_3_2_d_isDescentMorphism_iff`, `rem_3_2_e_forall_isDescentMorphism_hasEffectiveDescent_iff`, `rem_3_2_f_hasEffectiveDescent_iff_cls` (Remarks 3.2(a)–(f)) |
| Section 4 (Effective descent in $\mathbf{FinCLS}$, lines 310–362) | `Papers/arxiv_2310_16636/FiniteDescent.lean` | `lem_4_1_tfae` (Lemma 4.1), `lem_4_2_strictly_larger_closed`, `lem_4_2_infinite_of_ne` (Lemma 4.2), `FinClosureSpaceCat`, `every_isDescentMorphism_hasEffectiveDescent_fincls` (Theorem 4.3) |
| Section 5 (Preorders as closure spaces, lines 363–420) | `Papers/arxiv_2310_16636/PreorderDescent.lean` | `preordToTopCat`, `topCatToClosureSpaceCat`, `preordToClosureSpaceCat`, `isDescentMorphism_preord_iff`, `isDescentMorphism_preord_iff_cls` (Prop. 5.1), `Sec5Base`, `Sec5Total`, `sec5Proj`, `sec5DescentDatum`, `not_hasEffectiveDescent_sec5Proj`, `not_isClosed_sec5ClsPullback`, `not_isClosureMap_sec5ClsFst`, `isEmpty_sec5ClsDescentDatum`, `closure_sec5SetU_union_sec5SetV_ne` |
| Section 6 (Effective descent of closed and open maps, lines 421–486) | `Papers/arxiv_2310_16636/ClosedOpenDescent.lean` | `hasEffectiveDescent_of_faithful_exact_coequalizer` (Theorem 6.1), `ClosureSpaceCat.closedMaps_isStableUnderBaseChange` (Prop. 6.2), `ClosureSpaceCat.surjectiveClosedMaps_isStableUnderBaseChange`, `ClosureSpaceCat.surjectiveOpenMaps_isStableUnderBaseChange` (Prop. 6.3), `ClosureSpaceCat.surjectiveClosedMaps_closed_under_exact_coequalizer`, `ClosureSpaceCat.surjectiveOpenMaps_closed_under_exact_coequalizer` (Prop. 6.4), `HasEffectiveDescent.of_surjective_isClosedMap`, `HasEffectiveDescent.of_surjective_isOpenMap` (Theorem 6.5) |
| Section 7 (Final remarks, lines 487–514) | `Papers/arxiv_2310_16636/ClosedOpenDescent.lean` | `IsSaturated`, `remark_7_1_d_imp_c`, `remark_7_1_c_imp_b`, `remark_7_1_b_imp_a`, `remark_7_1_not_a_imp_b`, `remark_7_1_not_c_imp_d` (Remark 7.1), `monadAlgebraClosureSpace`, `monadAlgebraToCLS`, `monadAlgebraToCLS_map_isClosedMap`, `monadAlgebraToCLS_effectiveDescent_of_surjective`, `monadAlgebraToCLS_not_preserves_kernelPair` (Remark 7.2), `remark_7_3_effective_descent_descends`, `remark_7_3_open_not_pullback_stable` (Remark 7.3) |
