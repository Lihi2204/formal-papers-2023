# On a Fallacy Concerning I-Am-Unprovable Sentences: What to Take Home from Gödel's Introduction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kaave Lajevardi and Saeed Salehi, *On a fallacy concerning I-am-unprovable
sentences: what to take home from Gödel's introduction* (`arXiv:2311.06568v1`).

## Source & Attribution

- **Title**: *On a fallacy concerning I-am-unprovable sentences: what to take home from Gödel's
  introduction*
- **Authors**: Kaave Lajevardi and Saeed Salehi
- **Copyright**: Copyright © 2023 Kaave Lajevardi and Saeed Salehi (retained under the Creative
  Commons Attribution 4.0 International License)
- **Source**: https://arxiv.org/abs/2311.06568 (`arXiv:2311.06568v1`, 11 November 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical URL: https://creativecommons.org/licenses/by/4.0/ ; legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The source preprint is provided on an "as-is" and "as-available"
  basis without representations or warranties of any kind, as set forth in Section 5 (*Disclaimer
  of Warranties and Limitation of Liability*) of the Creative Commons Attribution 4.0 International
  Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2311_06568/`,
  together with `README.md`, constitute an AI-generated formalization adapted from the source
  preprint `arXiv:2311.06568v1` by translating and formalizing its definitions, lemmas,
  propositions, theorems, corollaries, and counterexamples in Lean 4. No endorsement by, or
  affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2311_06568` and cover every definition, lemma,
proposition, theorem, corollary, counterexample, and worked example across Sections 1–6 and
Appendices A–C of `arXiv:2311.06568v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses:

1. **Indirect and Direct Self-Reference (`Defs.lean`)**:
   - Indirect self-attribution `SaysAboutSelf T A F` (`T ⊨ᵇ (A ⇔ substNumeral F (encodeSentence A))`)
     over `FirstOrder.Language.arithmetic`, and soundness validity of the `(1)-(2)-(3)` and
     `(1')-(2')-(3')` schemes when `ℕ ⊨ T`.
   - Direct syntactic self-reference `SaysAboutSelfDirectly name A F` (`(1'')`), unconditional
     validity of `(1'')-(2)-(3)` in every structure, and explicit injective Gödel coding
     `encodeSentenceWithConst` and injective Kripke–Visser naming `kripkeVisserName` in
     `Language.arithmetic[[Unit]]`.
   - Gödelian sentences `IsGodelianSentence` and self-fulfilling / self-falsifying predicates
     `IsSelfFulfilling` / `IsSelfFalsifying`.
2. **Invalidation of `(1)-(2)-(3)` and `(1')-(2')-(3')` (`Invalidation.lean`)**:
   - Section 3 Step 1 (`exists_saysAboutSelf_and_iff_not_of_unsound`, `(*)` and `(**)`) over any
     unsound extension of Robinson's arithmetic `robinsonQ`, and Footnote 7's one-breath
     disjunctive invalidation (`invalidation_scheme123_or_scheme123Prime`).
   - Section 3 Step 2 explicit counterexamples to `(1)-(2)-(3)` for tautological `x = x`,
     provability `Pr_T(x)` (via Löb's theorem), and unprovability `¬Pr_T(x)` (via Gödel's First
     Incompleteness argument).
   - Subsection 3.1 explicit invalidation of `(1')-(2')-(3')` via `ψ := ∼φ` and the
     consistency-with predicate `¬Pr_T(#¬x)` (`consistentWithFormula`).
   - Joint non-vacuous instantiation on `PA + ¬Con(PA)` (`paAddNotConPresentation`).
3. **Gödel's 1931 Argument and $\omega$-Consistency (`GodelAndOmega.lean`)**:
   - Subsections 4.1–4.2: Gödel's `(4)` and `(5)` for consistent extensions of `robinsonQ`, and
     derivation of `(6)` under soundness (`realize_godel_6_of_sound`).
   - Subsection 4.3: strict separation of soundness (`ℕ ⊨ T`), `T.OmegaConsistent`, and
     `T.IsSyntacticallyConsistent` via `PA`, `PA + kreiselSentence`, and `PA + ¬Con(PA)`;
     invalidation of `(1)-(2)-(3)` under $\omega$-consistency using Kreisel's false $\Sigma_3$
     sentence `kreiselSentence` and `x = #K`; and validity of `(1)-(2)-(3)` and `(4)-(5)-(6)` under
     $\omega$-consistency when `A` and `F` are syntactic $\Pi_1$ (`IsArithPi 1`).
   - Subsection 4.4: semantic realization of Kripke–Visser direct self-reference `(1'')-(2)-(3)`
     for unprovability (`provWithConstFormula`) over an expansion of `ℕ`.
4. **Gödelian Sentences and Soundness (`GodelianSentences.lean`)**:
   - Section 5.2.2 Lemma 1 (`IsGodelianSentence.inf_of_models`) and Theorem 1
     (`models_nat_iff_forall_isGodelianSentence`: `P` is sound in `ℕ` iff all Gödelian sentences of
     `P` are true in `ℕ`), stated directly under Löb's derivability conditions HBL 1 and HBL 2
     (plus existence of a Gödelian sentence for Theorem 1), alongside `*_of_robinsonQ` and
     `*_of_peano` specializations.
   - Section 5.2.1 coexistence of `P`-equivalent true and false Gödelian sentences for every
     consistent unsound theory entailing `robinsonQ` and HBL 2
     (`exists_true_and_false_godelianSentence`, with `exists_true_and_false_godelianSentence_of_peano`).
   - Section 5.2.3(ii) (Lajevardi–Salehi 2021, Theorem 3.3): `ℕ ⊨ G ↔ P.theory.IsSyntacticallyConsistent`
     whenever the Gödelian biconditional holds in `ℕ` (satisfied automatically by diagonal-lemma
     fixed points).
5. **Appendices A, B, and C (`Appendices.lean`)**:
   - **Appendix A**: self-fulfillingness of `x = x`, `Pr_P`, `¬Pr_P`, and axiomatic decidability
     `Pr_P(x) ∨ Pr_P(#¬x)` (`models_of_saysAboutSelf_decidableFormula` and
     `isSelfFulfilling_decidableFormula` via Gödel's Second Incompleteness Theorem);
     self-falsifyingness of refutability `Pr_P(#¬x)` and consistency-with `¬Pr_P(#¬x)`; Proposition 1
     (`tfae_sound_selfFulfilling_selfFalsifying`); and non-examples (`universalSentenceFormula`,
     `existentialSentenceFormula`).
   - **Appendix B**: Proposition 2 (`unprovable_iff_exists_consistent_ext_godelian_provFormula`
     for any `P` whose theory entails `robinsonQ`, using `P'.provFormula`; and
     `unprovable_iff_exists_consistent_ext_godelian` for `IsGodelianSentence` /
     `P'.provSigma1Formula` when `P.theory` entails `peanoTheory`) and Corollary 1
     (`exists_consistent_ext_godelian_of_sound_of_false`: every false sentence is a Gödelian
     sentence of a consistent extension of every sound theory `S`).
   - **Appendix C & Section 6**: Proposition 3 (`pi3_soundness_and_godelian_of_omegaConsistent`:
     $\Pi_3$-soundness and truth of $\Pi_3$ Gödelian sentences for $\omega$-consistent extensions
     of `robinsonQ`), sharpness via a false $\Sigma_3$ Gödelian sentence `kreiselSentence ⊓ γ` of
     `PA + kreiselSentence` (`exists_omegaConsistent_false_sigma3_godelianSentence`), and
     redundancy of premise `(5)` in `(4)-(5)-(6)` (`godel_5_and_6_of_4_of_omegaConsistent`).

## Section-to-Module Mapping

| Paper section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sections 1–2, 4.4 `(1'')`, 5.2.1 Def., App. A defs | `Papers/arxiv_2311_06568/Defs.lean` | `SaysAboutSelf`, `SaysAboutSelfDirectly`, `IsGodelianSentence`, `IsSelfFulfilling`, `IsSelfFalsifying` |
| Section 3 (Steps 1–2) & Subsection 3.1 | `Papers/arxiv_2311_06568/Invalidation.lean` | `exists_saysAboutSelf_and_iff_not_of_unsound`, `exists_counterexample_scheme123_provable`, `exists_counterexample_scheme123_unprovable`, `exists_counterexample_scheme123Prime`, `paAddNotCon_counterexamples_scheme123_and_scheme123Prime` |
| Section 4 (Subsections 4.1–4.4) | `Papers/arxiv_2311_06568/GodelAndOmega.lean` | `exists_godel_4_5_of_consistent`, `realize_godel_6_of_sound`, `sound_omegaConsistent_consistent_strict_hierarchy`, `invalidation_scheme123_omegaConsistent`, `realize_of_saysAboutSelf_isArithPi_one_of_omegaConsistent`, `exists_direct_unprovable_scheme_valid` |
| Section 5 (Subsections 5.2.1–5.2.3) | `Papers/arxiv_2311_06568/GodelianSentences.lean` | `IsGodelianSentence.inf_of_models`, `models_nat_iff_forall_isGodelianSentence`, `exists_true_and_false_godelianSentence`, `realize_godelian_iff_consistent_of_realize_iff` |
| Section 6 & Appendices A, B, C | `Papers/arxiv_2311_06568/Appendices.lean` | `isSelfFulfilling_decidableFormula`, `isSelfFalsifying_consistentWithFormula`, `tfae_sound_selfFulfilling_selfFalsifying`, `neither_selfFulfilling_nor_selfFalsifying_universalSentenceFormula`, `unprovable_iff_exists_consistent_ext_godelian_provFormula`, `unprovable_iff_exists_consistent_ext_godelian`, `pi3_soundness_and_godelian_of_omegaConsistent`, `exists_omegaConsistent_false_sigma3_godelianSentence`, `godel_5_and_6_of_4_of_omegaConsistent` |

## Formalization Notes

- **Section 5.2.1–5.2.2 (`GodelianSentences.lean`)**: `IsGodelianSentence.inf_of_models` (Lemma 1)
  and `models_nat_iff_forall_isGodelianSentence` (Theorem 1) assume only Löb's derivability
  conditions HBL 1 and HBL 2 (plus existence of a Gödelian sentence for Theorem 1), without
  requiring `peanoTheory ⊆ P.theory`. Likewise, `exists_true_and_false_godelianSentence` assumes
  only semantic entailment of `robinsonQ` and HBL 2 (alongside consistency and unsoundness).
  Specializations (`*_of_robinsonQ`, `*_of_peano`) are also provided.
- **Appendix B (`Appendices.lean`)**: Proposition 2 is formalized in two complementary forms:
  `unprovable_iff_exists_consistent_ext_godelian_provFormula` assumes only that `P.theory` entails
  Robinson's arithmetic (`∀ σ ∈ robinsonQ, P.theory ⊨ᵇ σ`) and constructs `P'` satisfying the
  Gödelian biconditional with respect to `P'.provFormula`;
  `unprovable_iff_exists_consistent_ext_godelian` gives the `IsGodelianSentence`
  (`P'.provSigma1Formula`) form under `∀ σ ∈ peanoTheory, P.theory ⊨ᵇ σ`, since `PaperLib`'s
  syntactic $\Sigma_1$ provability predicate `P.provSigma1Formula` and parameterized provability
  `P.provAddCodeSigma1Formula` are reduced to $\Sigma_1$ normal form over `peanoTheory`.
  Corollary 1 (`exists_consistent_ext_godelian_of_sound_of_false`) requires no base-theory hypothesis
  on `S`.
- **Intensional Axiom Inclusion for Löb's Theorem and G2IT (`Invalidation.lean`, `Appendices.lean`)**:
  In `exists_counterexample_scheme123_provable`, `isSelfFulfilling_provSigma1Formula`,
  `isSelfFalsifying_consistentWithFormula`, `models_of_saysAboutSelf_decidableFormula`, and
  `isSelfFulfilling_decidableFormula`, the formalization includes the standard intensional
  axiom-inclusion hypothesis `peanoTheory ⊨ᵇ ∀' (peanoAxiomFormula ⟹ P.axiomFormula)` alongside
  `peanoTheory ⊆ P.theory` required by arithmetized Löb's Theorem and Gödel's Second
  Incompleteness Theorem.
