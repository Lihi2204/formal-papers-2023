# Weakly Markov Categories and Weakly Affine Monads (`arXiv:2303.14049`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tobias Fritz, Fabio Gadducci, Paolo Perrone, and Davide Trotta, *Weakly Markov categories and weakly affine monads*, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Tobias Fritz, Fabio Gadducci, Paolo Perrone, Davide Trotta, *Weakly Markov categories and weakly affine monads*, `arXiv:2303.14049v2` (`main2.tex`, CALCO 2023, DOI `10.4230/LIPIcs.CALCO.2023.16`).

- **Proposition 4.5 (`exhibitsCondIndep_iff_effectEquiv_marginals`) and Example 4.4 (`exhibitsCondIndep_zeroMeasureKleisli`)**: Expressions of the form $X_1 \otimes \dots \otimes X_n$ with at least one factor carry an explicit `[NeZero n]` assumption; the `n = 0` boundary behavior of Example 4.4 is also recorded explicitly in `not_exhibitsCondIndep_zero_zeroMeasure`.
- **Example 4.9 (`not_isPullback_measureMonad_assoc`)**: Assumes `[Nonempty X] [Nonempty Y] [Nonempty Z]` so that non-zero measures on $X \times Y$ and $Y \times Z$ exist.

## Source & Attribution

- **Title**: *Weakly Markov categories and weakly affine monads*
- **Author(s)**: Tobias Fritz, Fabio Gadducci, Paolo Perrone, Davide Trotta
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (Tobias Fritz, Fabio Gadducci, Paolo Perrone, and Davide Trotta).
- **Source**: https://arxiv.org/abs/2303.14049 (`arXiv:2303.14049`, compiled source `main2.tex`); DOI: https://doi.org/10.4230/LIPIcs.CALCO.2023.16; 10th Conference on Algebra and Coalgebra in Computer Science (CALCO 2023), 16:1–16:17
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, remark, and concrete example in the compiled TeX source (`main2.tex`, Sections 2–5 up to `\end{document}`, excluding `%`-commented draft material) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2303_14049`, building directly on Mathlib's `CategoryTheory.CopyDiscardCategory`, `CategoryTheory.MarkovCategory`, `CategoryTheory.MonObj`/`GrpObj`, `CategoryTheory.Kleisli`, `CategoryTheory.Functor.LaxBraided`, `CategoryTheory.RelCat`, `Finsupp`, and `FreeAbelianGroup`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2303.14049/Background.lean` | Proposition 2.1, Remark 2.2 (internal monoids/groups and Yoneda), Example 2.6 (`RelCat` gs-monoidal structure). |
| `Papers/arxiv-2303.14049/CopyDiscard.lean` | Copyable/discardable morphisms (Def. 2.5), Fox's cartesian characterization (Rem. 2.7), Markov equivalences (Def. 2.10), effects, actions, weakly Markov categories (Sec. 3.1–3.2, Prop. 3.4), and `n`-ary conditional independence (Def. 4.1). |
| `Papers/arxiv-2303.14049/MeasureMonad.lean` | Measure monad `M`, distribution submonad `D` (Def. 2.3), lax braided monoidal structures, and Kleisli matrix equivalences (Ex. 2.9). |
| `Papers/arxiv-2303.14049/ConcreteMonads.lean` | Non-zero measure monad `M*`, action monad `T_A`, free abelian group monad `F`, and canonical unit-object monoids `T(1)`. |
| `Papers/arxiv-2303.14049/CommutativeMonad.lean` | Commutative monads, Kock tensorial strengths, `CopyDiscardCategory (Kleisli T)` (Prop. 2.8), affine/weakly affine monads (Def. 2.11, Prop. 2.12, Def. 3.5, Prop. 3.6), and Kleisli conditional independence (Prop. 4.3). |
| `Papers/arxiv-2303.14049/ConditionalIndependence.lean` | Markov and weakly Markov product-of-marginals characterizations (Prop. 4.5, Rem. 4.6) and the localised independence property (Lem. 4.8). |
| `Papers/arxiv-2303.14049/MainTheorem.lean` | Theorem 4.7 (`weaklyAffine_tfae`), recovery of Prop. 2.1 via `actionMonad A`, joint instantiation on `M*`, and Section 5 strongly affine and positive monads. |
| `Papers/arxiv-2303.14049/WeaklyAffineExamples.lean` | Concrete examples/counterexamples in `RelCat`, `Kleisli M`, `Kleisli D`, `Kleisli M*`, `Kleisli T_A`, and `Kleisli F` (Ex. 2.6, 2.9, 2.13, Rem. 3.1, Ex. 3.7–3.9). |
| `Papers/arxiv-2303.14049/MeasureIndependence.lean` | Conditional independence in `Kleisli D` (Ex. 4.2), zero-measure independence in `Kleisli M` (Ex. 4.4), failure of the associativity pullback for `M` (Ex. 4.9), and `HasLocalisedIndependence` in `Kleisli M` (Rem. 4.10). |

## Source Correspondence

| Paper Item | Lean Declaration(s) |
|:--- |:--- |
| Prop. 2.1 | `exists_group_eq_toMonoid_iff_forall_isUnit`, `isPullback_mul_assoc_iff_isGroup`, `isPullback_mul_assoc_right_iff_isGroup` |
| Rem. 2.2 | `monObjEquivNaturalHomMonoid`, `exists_grpObj_eq_toMonObj_iff_forall_hom_isUnit`, `isPullback_internal_assoc_iff_exists_grpObj` |
| Def. 2.3 | `measureMonad`, `distMonad`, `distToMeasure`, lax braided & monoidal instances |
| Def. 2.4–2.5 | `CategoryTheory.CopyDiscardCategory`, `IsCopyable`, `IsDiscardable`, `isCopyable_and_isDiscardable_iff_deterministic` |
| Ex. 2.6 | `instCopyDiscardCategoryRelCat`, `relCat_isCopyable_iff`, `relCat_isDiscardable_iff`, `relCat_deterministic_iff`, `not_isWeaklyMarkov_relCat` |
| Rem. 2.7 | `exists_cartesianMonoidalCategory_iff_forall_isCopyable_and_isDiscardable`, `exists_cartesianMonoidalCategory_iff_copy_and_discard_natural` |
| Prop. 2.8 | `instMonoidalCategoryKleisli`, `instSymmetricCategoryKleisli`, `instCopyDiscardCategoryKleisli` |
| Ex. 2.9 | `kleisliMeasureMatrixEquiv`, `kleisliDistMatrixEquiv`, `kleisliMeasureMatrixEquiv_tensorHom`, `kleisliDistMatrixEquiv_tensorHom` |
| Def. 2.10 | `exists_markovCategory_iff_forall_isDiscardable`, `exists_markovCategory_iff_isTerminal_unit`, `exists_markovCategory_iff_discard_natural` |
| Def. 2.11, Prop. 2.12 | `IsAffineMonad`, `markovCategoryKleisliOfIsAffineMonad`, `kleisli_markovCategory_iff_isAffineMonad` |
| Ex. 2.13 | `isAffineMonad_distMonad`, `markovCategoryKleisliDistMonad`, `not_isAffineMonad_measureMonad`, `not_markovCategory_kleisli_measureMonad` |
| Sec. 3.1, Rem. 3.1 | `Effect`, `Effect.precompMonoidHom`, `kleisliEffectMulEquiv`, `kleisliMeasureEffectMulEquiv`, `effect_precomp_isMonoidHom_of_cartesian`, `exists_precomp_mul_ne_nonZeroMeasure`, `exists_precomp_mul_ne_relCat` |
| Def. 3.2–3.3, Prop. 3.4 | `IsWeaklyMarkov`, `EffectEquiv`, `mass`, `smul_effect_injective`, `normalize`, `existsUnique_isDiscardable_and_effectEquiv` |
| Def. 3.5, Prop. 3.6 | `IsWeaklyAffineMonad`, `IsAffineMonad.isWeaklyAffineMonad`, `isWeaklyMarkov_kleisli_iff_isWeaklyAffineMonad`, `kleisli_effect_inv_of_grpObj` |
| Ex. 3.7 | `nonZeroMeasureMonad`, `isWeaklyAffineMonad_nonZeroMeasureMonad`, `not_isAffineMonad_nonZeroMeasureMonad`, `not_isWeaklyAffineMonad_measureMonad` |
| Ex. 3.8 | `actionMonad`, `isWeaklyAffineMonad_actionMonad_iff`, `isAffineMonad_actionMonad_iff` |
| Ex. 3.9 | `freeAbelianGroupMonad`, `freeAbelianGroupMonadUnitMulEquiv`, `not_isWeaklyAffineMonad_freeAbelianGroupMonad` |
| Def. 4.1 | `tensorTuple`, `copyProdTuple`, `marginal`, `ExhibitsCondIndep`, `exhibitsCondIndep_iff_eq_copyProdTuple_marginal` |
| Ex. 4.2 | `exhibitsCondIndep₂_kleisli_distMonad_iff`, `exhibitsCondIndep₂_kleisli_distMonad_iff_apply` |
| Prop. 4.3 | `fanTuple`, `laxProdTuple`, `exhibitsCondIndep_kleisli_iff`, `exhibitsCondIndep₂_kleisli_iff`, `exhibitsCondIndep₃_kleisli_iff` |
| Ex. 4.4 | `zeroMeasureKleisli`, `exhibitsCondIndep_zeroMeasureKleisli`, `zeroMeasureKleisli_pair_eq_copyProd_any`, `zeroMeasureKleisli_dirac_factor_ne_marginalSnd` |
| Prop. 4.5, Rem. 4.6 | `exhibitsCondIndep_iff_effectEquiv_marginals`, `exhibitsCondIndep₂_iff_mass_smul_eq`, `exhibitsCondIndep₂_iff_diagram` |
| Thm. 4.7 | `weaklyAffine_tfae`, `isWeaklyAffineMonad_iff_forall_assoc_isPullback`, `isWeaklyMarkov_kleisli_iff_forall_assoc_isPullback`, `commMonoid_assoc_isPullback_iff_isGroup`, `nonZeroMeasureMonad_assoc_isPullback` |
| Lem. 4.8 | `HasLocalisedIndependence`, `localised_independence`, `hasLocalisedIndependence_of_isWeaklyMarkov` |
| Ex. 4.9, Rem. 4.10 | `not_isPullback_measureMonad_assoc`, `measureProd_eq_ternary_of_bipartite`, `hasLocalisedIndependence_kleisli_measureMonad` |
| Sec. 5 (Positivity) | `IsStronglyAffineMonad`, `IsStronglyAffineMonad.isAffineMonad`, `measureMonad_strength_diagram_ne`, `IsPositiveMonad`, `isPositiveMonad_iff_isStronglyAffineMonad_of_isAffineMonad` |
