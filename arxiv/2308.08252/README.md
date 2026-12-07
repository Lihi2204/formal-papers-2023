# Description Logics Go Second-Order -- Extending EL with Universally Quantified Concepts

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joshua Hirschbrunn and Yevgeny Kazakov, *"Description Logics Go Second-Order -- Extending EL with Universally Quantified Concepts"* (`arXiv:2308.08252`), in `namespace Papers.arxiv_2308_08252`.

Every compiled definition, lemma, theorem, corollary, example, and Section 5 expressivity and generalization claim in `main.tex` is proved unconditionally under standard Lean axioms with zero `sorry` and zero megatheorem axioms—including full self-contained proofs of the classical `EL` polynomial-time completion algorithm (Baader, Brandt, and Lutz 2005) and undecidability of `EL` with role-value-maps (Baader 2003).

## Source & Attribution

- **Title**: *Description Logics Go Second-Order -- Extending EL with Universally Quantified Concepts*
- **Author(s)**: Joshua Hirschbrunn, Yevgeny Kazakov
- **Copyright**: \copyrightyear{2023}
- **Source**: https://arxiv.org/abs/2308.08252 (`arXiv:2308.08252`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2308_08252.Syntax` | `ELX` and `ALCX` syntax, substitutions, ground instances, linearity, safety, `ELX_F1`, `ELX_F2` |
| `Papers.arxiv_2308_08252.Semantics` | Interpretations, valuations, schema & second-order semantics, Lemma 1, Examples 1–4 |
| `Papers.arxiv_2308_08252.Coincidence` | Singleton valuations, Lemmas 2–5, Theorem 1, canonical models, Corollaries 1–2, Example 5, Theorems 2–3 |
| `Papers.arxiv_2308_08252.Encoding` | Prefix-free Polish token encodings, `Primcodable` instances, binary multi-tape TM encodings & poly-time primitives |
| `Papers.arxiv_2308_08252.Undecidability` | Role-value-maps, Lemma 6, semi-Thue/universal-`TM0` undecidability of `EL + RVM` and `ELX_F1` (Theorem 4), Example 6 |
| `Papers.arxiv_2308_08252.ELCompletion` | Six-rule classical `EL` completion algorithm and unconditional `ELEntailment ∈ Cslib.Complexity.P` |
| `Papers.arxiv_2308_08252.PolynomialTime` | Lemma 7 (`lem:domainsEqual`), `V ≤ 1` normalization, finite expansion, and Theorem 5 (`ELXF2Entailment ∈ P`) |
| `Papers.arxiv_2308_08252.Expressivity` | Section 5 expressivity of `ELX_F2`, fresh-atom generalizations of Theorems 3 & 5 to non-ground queries, non-vacuity witnesses |

## Upstream Libraries Reused

- **Computability & Undecidability**: `Mathlib.Computability.Halting`, `Mathlib.Computability.Reduce`, `Mathlib.Computability.RE`, `CslibFrontier.Computability.PostCorrespondence.{Basic,Rewrite,OfTM0}`, and `CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal`.
- **Complexity Class `P`**: `CslibFrontier.Computability.Complexity.Classes.P` (`Cslib.Complexity.P`), `CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime` (`Turing.MultiTapeTM.ComputableInPolyTime`), and multi-tape binary encodings (`encNat`, `encBool`, `encList`, `encPair`, `encSum`, `encOption`, `encUnary`).

## Correspondence with `arXiv:2308.08252`

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2308_08252.*`) |
| :--- | :--- |
| Definition 1: Syntax (`L258-272`) | `ELXConcept`, `ELXAxiom`, `ELXOntology`, `ELXConcept.subconcepts`, `ELXConcept.vars`, `ELXConcept.IsGround`, `ELXConcept.subst`, `ALCXConcept`, `ALCXAxiom` |
| Example 1 (`example:syntax`, `L277-296`) | `example1_syntax_facts` |
| Definition 2: Schema Semantics (`def:semantics:schema`, `L306-317`) | `ELXAxiom.instances`, `ELXOntology.instances`, `SchemaEntails`, `ELSchemaEntails`, `ALCXSchemaEntails` |
| Example 2 (`ex:schema:conservativity`, `L321-365`) | `example2_beta_entails_alpha`, `example2_alpha_entails_beta_of_or_closed`, `example2_kb_beta_entails`, `example2_kb_alpha_not_elSchemaEntails`, `example2_kb_alpha_soEntails` |
| Definition 3: Second-Order Semantics (`def:semantics:second-order`, `L371-381`) | `Interp`, `Valuation`, `ELXConcept.eval`, `ModelsAt`, `ModelsSO`, `ModelsSOOntology`, `SOEntails`, `soEntails_of_schemaEntails` |
| Example 3 (`ex:not-range-restricted`, `L393-409`) | `example3_soEntails`, `example3_not_elSchemaEntails` |
| Lemma 1 (`lem:emptyEta`, `L415-419`) | `ELXConcept.eval_eq_empty_of_valuation_empty`, `eval_lhs_eq_empty_of_not_rangeRestricted` |
| Example 4 (`ex:not-safe`, `L457-484`) | `example4_soEntails`, `example4_not_elSchemaEntails` |
| Definition 4: Safe Concept (`def:safeConcepts`, `L492-498`) | `ELXConcept.IsSafe` |
| Definition 5: `ELX_F1` (`def:sensibleGel`, `L509-516`) | `ELXAxiom.IsRangeRestricted`, `ELXConcept.IsLinear`, `ELXAxiom.IsELXF1`, `ELXOntology.IsELXF1` |
| Definition 6: Singleton Valuation (`L521-525`) | `IsSingletonValuation`, `isSingletonValuation_iff_encard_eq_one` |
| Lemma 2 (`lem:shrinkEta`, `L527-530`) | `exists_singleton_valuation_subset` |
| Lemma 3 (`lem:growEta`, `L557-562`) | `eval_mono_valuation` |
| Theorem 1: Singleton Property (`thm:singletonModel`, `L582-585`) | `modelsSO_of_singleton` |
| Definition 7: Canonical Interpretation (`def:canonicalModel`, `L606-613`) | `canonicalInterp`, `canonicalElem`, `canonicalConcept` |
| Definition 8: Canonical Substitution (`def:canonical:substitution`, `L621-625`) | `IsCanonicalSubst`, `canonicalSubst`, `isCanonicalSubst_canonicalSubst` |
| Lemma 4 (`lem:singletonInSaturation`, `L629-641`) | `eval_canonicalInterp_subset`, `subset_eval_canonicalInterp_of_isSafe` |
| Example 5 (`L673-679`) | `example5_unsafe_canonical_strict` |
| Corollary 1 (`cor:canonical:entail`, `L684-689`) | `groundEntails_of_models_canonicalInterp` |
| Corollary 2 (`cor:canonical:model`, `L702-707`) | `modelsSO_canonicalInterp_of_isELXF1` |
| Definition 9: Expansion & Expansion Base (`def:expansionBase`, `L727-732`) | `expansionBaseZero`, `expansionBaseStep`, `expansionBaseIter`, `expansionBase`, `expansion` |
| Lemma 5 (`lem:Fixpoint`, `L736-740`) | `conceptInstances_subset_expansionBase` |
| Theorem 2 (`thm:canonicalModelK`, `L753-757`) | `groundEntails_expansion_of_soEntails` |
| Theorem 3 (`thm:SemanticsCoincide`, `L772-775`) | `soEntails_iff_elSchemaEntails`, `coincidence_nonvacuity_witness` |
| Definition 10: Role-Value-Maps (`def:roleValueMap`, `L807-814`) | `RoleValueMap`, `relComp`, `ModelsRVM` |
| Lemma 6 (`lem:roleValueMapEmulation`, `L816-822`) | `modelsSO_existsChain_iff_relComp_subset`, `modelsSO_toELXAxiom_iff_modelsRVM` |
| Theorem 4 (`L928-930`) & Baader (2003) | `not_computablePred_elRVMEntailment`, `not_computablePred_elxF1Entailment`, `not_computablePred_of_agrees_elxF1Entailment`, `not_computablePred_elxF1SchemaEntailment` |
| Example 6 (`L940-948`) | `example6_infinite_expansionBase` |
| Definition 11: `ELX_F2` (`def:restriction:decidability`, `L952-956`) | `ELXAxiom.IsELXF2`, `ELXOntology.IsELXF2` |
| Lemma 7 (`lem:domainsEqual`, `L958-962`) | `expansionBase_eq_of_isELXF2` |
| Theorem 5 (`thm:polynomial`, `L977-981`) & Baader–Brandt–Lutz (2005) | `elEntailment_mem_P`, `elxF2Entailment_mem_P`, `exists_polyTime_decider_elxF2`, `elxF2SchemaEntailment_mem_P`, `length_elxF2BaseTokens_le`, `length_elxF2ToELTokens_le` |
| Section 5: Expressivity of `ELX_F2` (`L1017-1050`, eq. `ax:generalized`) | `isELXF2_roleChain`, `modelsSO_roleChain_iff`, `isELXF2_selfRestriction`, `modelsSO_selfRestriction_iff`, `isELXF2_localRoleValueMap`, `modelsSO_localRoleValueMap_iff`, `isELXF2_generalizedChain`, `modelsSO_generalizedChain_iff` |
| Section 5: Non-Ground `ELX` Query Generalizations (`L1052-1056`) | `soEntails_iff_soEntails_freshAtoms`, `elSchemaEntails_iff_elSchemaEntails_freshAtoms`, `soEntails_iff_elSchemaEntails_general`, `elxF2GeneralEntailment_mem_P`, `elxF2_nonvacuity_witness` |
