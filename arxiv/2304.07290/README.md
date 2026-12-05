# Constructive Semigroups with Apartness (`arXiv:2304.07290v1`)

## Source & Attribution

- **Title**: *Constructive semigroups with apartness -- a state of the art*
- **Author(s)**: Melanija Mitrovic, Mahouton Norbert Hounkonnou, Paula Catarino
- **Copyright**: Copyright © 2023 Melanija Mitrovic, Mahouton Norbert Hounkonnou, Paula Catarino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.07290 (`arXiv:2304.07290v1`, compiled file `Chapter_II_Mitrovic_Hkn_Paula_April_24_2023_sent.tex`); arXiv math.LO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all formal mathematical definitions, lemmas, propositions, theorems,
examples, and Brouwerian reversals in Sections 2, 3, and 4 (and their proofs in the Appendix) of
`arXiv:2304.07290v1`, within `namespace Papers.arxiv_2304_07290`:

- **Constructive vs. classical axiom discipline**: Every theorem holds under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. All constructive
  Bishop-style (**BISH**) definitions, lemmas, theorems, examples, and Brouwerian reversals
  outside the classical Section 2 modules (`ClassicalRelations.lean`, `ClassicalSemigroups.lean`,
  and Example 1 / classical Section 2 counterexamples in `ExamplesAndErrata.lean`) are tagged with
  `@[constructive_zf]` and checked to depend solely on `{propext, Quot.sound}` (zero
  `Classical.choice`).
- **Constructive real-line reversals (`ch-msa-3`, `ch-msa-311`, `senegcom`, `ch-msa-4`)**:
  `ConstructiveReversals.lean` uses the constructive Bishop real numbers `BishopReal`
  (`PaperLib.Analysis.BishopReal.Omniscience`) equipped with canonical tight apartness
  `bishopRealApart` (`instIsTightApartnessBishopReal`), proving constructive `↔` equivalences
  under `{propext, Quot.sound}` alone:
  - `bishopReal_apart_zero_decidable_iff_lpo` (`(∀ x : BishopReal, x ≈ 0 ∨ (x, 0) ∈ bishopRealApart) ↔ LPO`)
  - `bishopReal_not_equiv_zero_imp_apart_iff_mp` (`(∀ x : BishopReal, ¬ (x ≈ 0) → (x, 0) ∈ bishopRealApart) ↔ MarkovPrinciple`)
  - `bishopReal_subset_seMap_iff_mp` (strong extensionality of all extensional maps from Bishop
    subsets `Σ y : BishopReal, P y` into `BishopReal` is equivalent to `MarkovPrinciple`)
  - Full constructive `↔ LPO` and `↔ MarkovPrinciple` equivalences for the real-line reversals
    of `senegcom` (`bishopReal_singletonApartCompl_zero_sd_iff_lpo`,
    `bishopReal_singletonApartCompl_zero_d_iff_lpo`,
    `bishopReal_pair_dSubset_imp_qdSubset_iff_mp`, `bishopReal_singleton_zero_qd_iff_lpo`) and
    Sections 3.1.3 / 4 (`bishopReal_irrefl_imp_stronglyIrrefl_iff_mp`,
    `bishopReal_compl_subset_apartCompl_iff_mp`, `bishopReal_apartCompl_eq_compl_iff_mp`),
    alongside universe-polymorphic reversals over general tight apartness sets with extensional
    subsets (`IsExtSubset`) and extensional relations (`IsRelExtensional`).
- **Statement repairs and counterexamples**: Seven Case-1 statement discrepancies in the source
  preprint are documented under `## Formalization Notes` below, verified with compiling
  counterexamples on genuine structures in `ExamplesAndErrata.lean`, and proved in sharp repaired
  form in the main modules (`lemma_rel_structure_repaired`, `thm_d_msart_112_repaired`,
  `thm_d_msart_3_111_repaired`, `coComp`, `thm_ch_msa_basicfactor_repaired`,
  `thm_ch_msa_cqo12_repaired`, `thm_ch_msa_basicfactor1_repaired`, `thm_ch_msa_cp12_repaired`,
  and `thm_ch_msa_cqo_semigroup_repaired`).
- **Expository sections**: Sections 1 (Introduction), 2.3/2.4 (classical notes), 3.3/3.4
  (constructive notes), and 5 (Concluding remarks) are historical/narrative discussions without
  formal theorem statements.

## Formalization Notes

All references below are to the compiled LaTeX source
`Chapter_II_Mitrovic_Hkn_Paula_April_24_2023_sent.tex` (`arXiv:2304.07290v1`). Each item is paired
with a compiling counterexample on genuine structures in `ExamplesAndErrata.lean` and a sharp
repaired theorem under standard Lean axioms (and `{propext, Quot.sound}` alone for the
constructive Bishop-style items):

1. **Lemma `\ref{rel-structure}` (`Chapter_II_Mitrovic_Hkn_Paula_April_24_2023_sent.tex:560`, `arXiv:2304.07290v1`)**:
   Under the existential quotient relation `quotientRelExist` (`\Theta_\rho`, lines 644–648),
   reflexivity (`quotientRelExist_isRefl`) and symmetry (`quotientRelExist_isSymm`) are preserved
   unconditionally, whereas antisymmetry and transitivity require equivalence-invariance of `\rho`
   under `\varepsilon` (`IsRelInvariant ε ρ`, as also illustrated in Example 1 at lines 631–653).
   Counterexamples: `erratum_rel_structure_not_antisymm` (via `ex1_quotient_not_antisymm` on
   `Fin 5`) and `erratum_rel_structure_not_trans` (on `Fin 4`). Sharp repair:
   `lemma_rel_structure_repaired` in `ClassicalRelations.lean`.
2. **Theorems `\ref{d-msart-112}` (ii) (`Chapter_II_Mitrovic_Hkn_Paula_April_24_2023_sent.tex:676`) and `\ref{d-msart-3-111}` (ii) (`Chapter_II_Mitrovic_Hkn_Paula_April_24_2023_sent.tex:919`, `arXiv:2304.07290v1`)**:
   The inclusion `\rho \subseteq \eta_f` yields `\varepsilon_\rho \subseteq \ker f` (part (i)),
   which gives well-definedness and uniqueness of `\varphi : S/\varepsilon_\rho \to T`, but does
   not force the reverse inclusion `\ker f \subseteq \varepsilon_\rho` required for injectivity
   (and `\ref{d-msart-3-111}` writes "ordered sets" as a minor typo for "ordered semigroups").
   Counterexample: `erratum_d_msart_112_and_3_111_not_inj` (`(Fin 2, min, SetRel.id)` to
   `(Fin 1, const 0, SetRel.id)` via `f _ = 0`). Sharp repairs: `thm_d_msart_112_repaired`
   (`ClassicalRelations.lean`) and `thm_d_msart_3_111_repaired` (`ClassicalSemigroups.lean`),
   including `Function.Injective φ ↔ Setoid.ker f ≤ birkhoffSetoid ρ` (resp. `Con.ker f ≤
   birkhoffCon ρ hρ`).
3. **Co-composition `\alpha * \beta` (`Chapter_II_Mitrovic_Hkn_Paula_April_24_2023_sent.tex:1371`) vs. Lemma `\ref{ch-msa-pl2}` (`Chapter_II_Mitrovic_Hkn_Paula_April_24_2023_sent.tex:1411`, `arXiv:2304.07290v1`)**:
   The main text at line 1371 prints an existential quantifier in `\alpha * \beta`
   (`coCompExists`), whereas the Appendix proofs of `\ref{ch-msa-*properties}` and `\ref{ch-msa-pl2}`
   (lines 3014–3054) use the intended universal quantifier (`coComp`). Counterexample under the
   existential definition: `erratum_coCompExists_refutes_pl2` on `(Fin 2, eqSetoid _, finNeApart 2)`.
   Repaired statements using `coComp`: `lemma_ch_msa_coComp_mono` and `lemma_ch_msa_pl2` in
   `ApartnessSets.lean`.
4. **Theorem `\ref{ch-msa-basicfactor}` (iii) (`Chapter_II_Mitrovic_Hkn_Paula_April_24_2023_sent.tex:1567`, `arXiv:2304.07290v1`)**:
   Under `\kappa \cap \ker f = \emptyset` alone, the induced map `\varphi : S/\ker f \to T` is
   setoid-injective (`IsSetoidInj`), whereas strong extensionality and a-injectivity depend on the
   additional inclusions in parts (iv) (`\mathrm{coker}\, f \subseteq \kappa`) and (v)
   (`\kappa \subseteq \mathrm{coker}\, f`). Counterexample: `erratum_basicfactor_iii` on `Fin 2`.
   Sharp repairs: `thm_ch_msa_basicfactor_repaired` and `thm_ch_msa_basicfactor_eq_repaired` in
   `ApartnessQuotients.lean`.
5. **Theorem `\ref{ch-msa-cqo12}` (`Chapter_II_Mitrovic_Hkn_Paula_April_24_2023_sent.tex:1645`) and Final Theorem of Section 3.2.4 (`Chapter_II_Mitrovic_Hkn_Paula_April_24_2023_sent.tex:1970`, `arXiv:2304.07290v1`)**:
   Well-definedness of `\varphi : S/\kappa_\tau^c \to T` from `\mu_f \subseteq \tau` requires
   `\sigma` to be a co-order (`IsCoorder` / `IsCoorderedSemigroup`), as used via
   `\ref{ch-msa-cp11}` (iii) in the Appendix proof at line 3423, rather than merely a
   co-quasiorder. Counterexample: `erratum_cqo12_and_semigroup_final_not_wellDefined` on
   `(Fin 2, +, finNeApart 2)` with `\tau = \sigma = \emptyset`. Sharp repairs:
   `thm_ch_msa_cqo12_repaired` (`ApartnessQuotients.lean`) and
   `thm_ch_msa_cqo_semigroup_repaired` (`CoorderedSemigroups.lean`).
6. **Theorem `\ref{ch-msa-basicfactor1}` (i)–(ii) (`Chapter_II_Mitrovic_Hkn_Paula_April_24_2023_sent.tex:1892`, `arXiv:2304.07290v1`)**:
   Part (i) requires `f : S \to T` to be a setoid homomorphism (`IsSetoidHom`) into a set with
   extensional multiplication so `\ker f` is a congruence; part (ii) requires
   `\mathrm{coker}\, f \subseteq \kappa` for strong extensionality of `\varphi`. Counterexample:
   `erratum_basicfactor1_i_and_ii`. Sharp repairs: `thm_ch_msa_basicfactor1_repaired` and
   `thm_ch_msa_basicfactor1_eq_repaired` in `ApartnessSemigroups.lean`.
7. **Theorem `\ref{ch-msa-cp12}` (i), (ii), (v) (`Chapter_II_Mitrovic_Hkn_Paula_April_24_2023_sent.tex:1947`, `arXiv:2304.07290v1`)**:
   Strengthens `f` from an se-mapping (`IsSEMap`) to an se-homomorphism (`IsSEHom`) so that
   `\mu_f` is co-compatible and `\kappa_f` is a co-congruence, and corrects the codomain typo
   `S/\kappa_\sigma^c` to `T/\kappa_\sigma^c` in part (v). Counterexample:
   `erratum_cp12_not_coCompat_and_not_hom`. Sharp repair: `thm_ch_msa_cp12_repaired` in
   `CoorderedSemigroups.lean`.

## Module-to-Section Mapping

| Module | Source sections | Summary of contents |
| :--- | :--- | :--- |
| `ClassicalRelations.lean` | §2.1 (`ch-msa-212`, `ch-msa-213`), App. §2 | Relational properties, set & ordered-set isomorphism theorems, Birkhoff's lemma (`msart-bl`, `d-msart-11`, repaired `rel-structure`, `d-msart-112`) |
| `ClassicalSemigroups.lean` | §2.2 (`ch-msa-221`, `ch-msa-222`, `ch-msa-224`), App. §2 | Monoid `(SetRel X X, ○)`, Cayley embeddings for groups/semigroups, congruence & ordered-semigroup isomorphism theorems (`sth21`, `sth2-n`, `msart-3-bl`, `d-msart-3-11`, repaired `d-msart-3-111`) |
| `ApartnessSets.lean` | §3.1.1–§3.1.3 (`ch-msa-311`–`ch-msa-313`), App. §3 | Bishop sets with apartness (`IsApartness`, `IsTightApartness`), `SEMap`, `prodApart`, `subtypeSetoid`, `apartCompl`, `IsExtSubset`/`IsDSubset`/`IsSDSubset`/`IsQDSubset`, forward `senegcom`, co-composition `coComp`, co-quasiorders, co-equivalences, co-orders (`@[constructive_zf]`) |
| `ConstructiveReversals.lean` | §3 (`ch-msa-3`, `senegcom`), §3.1.3, §4 (`ch-msa-4`) | Brouwerian reversals (`LPO`, `MarkovPrinciple`, `LEM`, `DeMorganLaw`), Cantor-space tight apartness, weak vs. strong co-quasiorders, `BishopReal` tight apartness `bishopRealApart`, and choice-free real-line equivalences (`@[constructive_zf]`) |
| `ApartnessQuotients.lean` | §3.1.4–§3.1.5 (`ch-msa-314`, `ch-msa-315`), App. §3 | `(Ap 6)`/`(Ap 6')` (`lemma_ch_msa_l2b`), co-equivalence quotients (`ch-msa-t-coe`), set apartness isomorphism theorems (`ch-msa-cmrth2`, `ch-msa-BHM-1`, repaired `ch-msa-basicfactor`), constructive Birkhoff's lemma (`ch-msa-cbl`), pullbacks (`ch-msa-cp11`, repaired `ch-msa-cqo12`) (`@[constructive_zf]`) |
| `ApartnessSemigroups.lean` | §3.2.1–§3.2.3 (`ch-msa-321`–`ch-msa-323`), App. §3 | `IsApartSemigroup`, morphism hierarchy, `SEMap` semigroup (`ch-msa-evid`), `WithOne` apartness and constructive Cayley's theorem (`ch-msa-Cayley`), co-compatibility (`ch-msa-lrc`), co-congruence quotients and isomorphism theorems (`ch-msa-sap2`, `ch-msa-cmrth22`, `ch-msa-cmrth3`, repaired `ch-msa-basicfactor1`) (`@[constructive_zf]`) |
| `CoorderedSemigroups.lean` | §3.2.4 (`ch-msa-324`), App. §3 | `IsCoquasiorderedSemigroup`, `IsCoorderedSemigroup`, semigroup Birkhoff's lemma (`ch-msa-cb2`), repaired pullback factorization (`ch-msa-cp12`, final theorem of §3.2.4) (`@[constructive_zf]`) |
| `ExamplesAndErrata.lean` | Examples 1–6 (§2.1.3, §3.1.2, §3.1.3, §3.2.1, §3.2.2) | Formalization of Examples 1–6, non-degenerate finite intended-domain models (including non-discrete Bishop setoid `fin4HalfSetoid`), and compiling counterexamples for all seven documented statement discrepancies |

## Build Verification

```bash
lake build
lake exe runLinter --no-build
```
