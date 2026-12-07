# Formalization of `arXiv:2304.11544v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title:** A Short Note on Coproducts of Abelian pro-Lie Groups
- **Authors:** Wolfgang Herfort, Karl H. Hofmann, Francesco G. Russo
- **Source:** `arXiv:2304.11544v1` (`cond-3.tex`, dated 2023-04-23; published DOI `10.1007/s00605-023-01915-1`)
- **Umbrella module:** `Papers.arxiv_2304_11544`

## Source & Attribution

- **Title**: *A short note on coproducts of abelian pro-Lie groups*
- **Author(s)**: Wolfgang Herfort, Karl H. Hofmann, Francesco G. Russo
- **Copyright**: Copyright © 2023 Wolfgang Herfort, Karl H. Hofmann, Francesco G. Russo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.11544 (`arXiv:2304.11544v1`); DOI: https://doi.org/10.1007/s00605-023-01915-1; arXiv math.GR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled mathematical definition, example, lemma, proposition, and
theorem strictly before `\end{document}` in `cond-3.tex`
(`arXiv:2304.11544v1`). The commented-out `\label{l:barbar}` block (`cond-3.tex:203-209`) and the
discursive closing notes (`cond-3.tex:370-427`) are excluded. Every declaration is placed inside
`namespace Papers.arxiv_2304_11544` and proved unconditionally under standard Lean axioms with
zero `sorry`s.

## Source Mapping

| Source item (`cond-3.tex`) | Module | Principal Lean declarations (`Papers.arxiv_2304_11544.*`) |
| :--- | :--- | :--- |
| Definition `\label{d:convergent}` (`138-148`) | `Defs.lean`, `ConvergentFamily.lean` | `IsConvergentFamily`, `IsConvergentInTopGrp`, `IsConvergentInSub`, `IsConvergentInAbProLie`, `isConvergentFamily_iff_finite_not_mem`, `isConvergentFamily_iff_eventually_cofinite`, `IsConvergentFamily.comp_right`, `IsConvergentFamily.comp_left`, `IsConvergentFamily.comp_reindex` |
| Example `\label{ex:P-convergent}` (`150-167`) | `ConvergentFamily.lean` | `isConvergentFamily_mulSingle`, `isConvergentInAbProLie_piEmbedding` |
| Definition `\label{d:condprod}` (`174-184`) | `Defs.lean`, `ConditionalCoproduct.lean` | `IsConditionalCoproductOfSub`, `IsConditionalCoproductSub`, `IsConditionalCoproductOf`, `IsConditionalCoproduct`, `isConditionalCoproductOf_iff_sub`, `isConditionalCoproduct_iff_sub` |
| Proposition `\label{p:condprodunique}` (`217-260`) | `ConditionalCoproduct.lean` | `conditionalCoproductSubIso`, `isConditionalCoproductOfSub_unique_iso`, `isConditionalCoproductSub_nonempty_iso`, `conditionalCoproductSubContinuousMulEquiv`, `conditionalCoproductIso`, `isConditionalCoproductOf_unique_iso`, `isConditionalCoproduct_nonempty_iso`, `conditionalCoproductContinuousMulEquiv` |
| Lemma `\label{l:JN-finite}` (`285-303`) | `MainTheorem.lean` | `IsConvergentFamily.finite_not_subset_of_isClosedLieKernel`, `IsConvergentInAbProLie.finite_not_subset_of_isClosedLieKernel` |
| Theorem `\label{t:tychonov}` (`191-200`, `307-366`) | `MainTheorem.lean` | `continuousMonoidHom_pi_eq_of_comp_mulSingle_eq`, `existsUnique_continuousMonoidHom_pi_of_isConvergentFamily`, `piObj_isConditionalCoproductOf`, `piObj_isConditionalCoproduct`, `piObj_isConditionalCoproductOfSub`, `piObj_isConditionalCoproductSub`, `piObj_unique_iso_of_isConditionalCoproductOf`, `piObj_nonempty_iso_of_isConditionalCoproduct`, `piObj_continuousMulEquiv_of_isConditionalCoproductOf` |

## Intended-Domain Witnesses and Sharpness

- Infinite-dimensional compact non-Lie product: `Papers.arxiv_2304_11544.piObj_nat_circle_isConditionalCoproduct` (`ℕ → Circle`, together with `AbProLieGrpCat.natCircle_not_isFiniteDimRealLieGroup`).
- Profinite non-Lie product: `Papers.arxiv_2304_11544.piObj_nat_cantorGroup_isConditionalCoproduct` (`ℕ → CantorGroup`).
- Non-compact connected product: `Papers.arxiv_2304_11544.piObj_nat_multiplicativeReal_isConditionalCoproduct` (`ℕ → Multiplicative ℝ`).
- Explicit lift verification: `Papers.arxiv_2304_11544.lift_natCircle_projZero`.
- Sharpness of convergence: `Papers.arxiv_2304_11544.not_exists_continuousMonoidHom_lift_const_id_circle` and `Papers.arxiv_2304_11544.not_exists_morphism_lift_const_id_circle` show that dropping convergence produces a family on `ℕ → Circle` admitting no continuous homomorphism lift `ℕ → Circle →ₜ* Circle`.
