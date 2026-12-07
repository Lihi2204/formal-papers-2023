# Merging two Hierarchies of Internal Contextual Grammars with Subregular Selection (`arXiv:2309.08724`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Merging two Hierarchies of Internal Contextual Grammars with Subregular Selection*
- **Author(s)**: Bianca Truthe
- **Copyright**: Copyright © 2023 Bianca Truthe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.08724 (`arXiv:2309.08724v1`); DOI: https://doi.org/10.4204/EPTCS.388.12; EPTCS 388, 2023, pp. 125-139
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This package formalizes all definitions, lemmas, theorems, and hierarchy diagrams (Figures 1, 2,
and 3) of Bianca Truthe's paper `arXiv:2309.08724` in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Reusable textbook automata and subregular language theory (right-linear grammars, equivalence with
finite automata, descriptional resource bounds `RL_n^V`, `RL_n^P`, `REG_n^Z`, ordered automata,
union-free decompositions on top of `Cslib.Computability.Languages.RegularLanguage`, and subregular
inclusions and separations) is formalized in `PaperLib.Computability.Automata.*`, while
subalphabet-relativized internal contextual grammars and all paper-specific hierarchy results live
under `namespace Papers.arxiv_2309_08724`.

- **Union-free regular expressions (`UF`)**: Following standard conventions consistent with Figure 1
  (`REG_1^Z ⊂ UF` and `RL_1^P ⊂ UF` in `ic-hier-comp-rev.tex`, lines 394–401), union-free regular
  expressions (`PaperLib.RegularExpression.IsUnionFree`) include the atomic constants `0` (`∅`) and
  `1` (`{λ}`) alongside single-letter symbols, concatenation, and Kleene star, excluding only binary
  union (`+`).
- **Open problems noted by the author in Section 2.4, Theorem 3.15, and Section 4**: As stated in
  `ic-hier-comp-rev.tex` (lines 520–521, 1124, 1195–1202, and 1211–1226), strictness of the dashed
  inclusion `\mathcal{IC}(\mathit{ORD}) \subseteq \mathcal{IC}(\mathit{NC})` and the relations of
  `\mathcal{IC}(\mathit{SUF})` to `\mathcal{IC}(\mathit{ORD})`, `\mathcal{IC}(\mathit{NC})`,
  `\mathcal{IC}(\mathit{RL}_n^V)` (`n \ge 1`), `\mathcal{IC}(\mathit{REG}_n^Z)` (`n \ge 2`), and of
  `\mathcal{IC}(\mathit{REG}_{n+1}^Z)` to `\mathcal{IC}(\mathit{RL}_n^V)` (`n \ge 1`) are left open
  in the source paper; Theorem 3.15 (`th_ec_comp`) accordingly proves `cIC .ord ⊆ cIC .nc`, every
  solid arrow `Fig3SolidArrow X Y` as a proper inclusion, and all proved incomparability families.

## Theorem & Module Correspondence

| Source item (`ic-hier-comp-rev.tex`) | Lean declaration (`Papers.arxiv_2309_08724.*`) | Module |
| :--- | :--- | :--- |
| Section 2.1–2.2 families (`\mathfrak{F}`, `REG`) | `LanguageFamily.{fin,mon,nil,comb,def_,suf,ord,comm,circ,nc,ps,uf,reg,rlV,rlP,regZ}`, `LanguageFamily.subregularFamilies` | `Defs.lean` |
| Section 2.4 internal contextual grammars (`\mathcal{IC}(\mathcal{F})`) | `SelectionPair`, `ContextualGrammar`, `ContextualGrammar.InternalStep`, `ContextualGrammar.internalLanguage`, `cIC` | `Defs.lean` |
| Theorem 2.1 & Figure 1 | `SubregEntry`, `Fig1Arrow`, `Fig1Arrow.ssubset`, `fig1_subset_iff_path`, `th_subreg_hier` | `SubregularHierarchy.lean` |
| Lemma 2.2 | `l_context_gramm_monoton` | `Defs.lean` |
| Lemma 3.1 | `ic_comp_l1` | `PowerWitness.lean` |
| Lemma 3.2 | `ic_comp_l2` | `RuleWitnesses.lean` |
| Lemma 3.3 | `ic_comp_l3` | `RuleWitnesses.lean` |
| Lemma 3.4 | `ic_comp_l4` | `VariableWitness.lean` |
| Lemma 3.5 | `ic_comp_l6` | `StateWitnesses.lean` |
| Lemma 3.6 | `ic_comp_l7` | `StateWitnesses.lean` |
| Lemma 3.7 | `ic_l_P1_FIN` | `MergedHierarchy.lean` |
| Lemma 3.8 | `ic_incomp_P2_mon_ps_circ` | `MergedHierarchy.lean` |
| Lemma 3.9 | `ic_comp_mon_Z1` | `MergedHierarchy.lean` |
| Lemma 3.10 | `ic_comp_comb_Z2` | `MergedHierarchy.lean` |
| Lemma 3.11 | `ic_incomp_Z2_fin_ps` | `MergedHierarchy.lean` |
| Lemma 3.12 | `ic_incomp_Z2_comm_circ` | `MergedHierarchy.lean` |
| Lemma 3.13 | `ic_comp_def_V1` | `MergedHierarchy.lean` |
| Lemma 3.14 | `ic_incomp_V1_ord_ps_comm_circ` | `MergedHierarchy.lean` |
| Theorem 3.15, Figure 2, Figure 3 | `Fig3Entry`, `Fig3SolidArrow`, `Fig3SolidArrow.ssubset`, `fig2_resource_ssubsets`, `th_ec_comp` | `MergedHierarchy.lean` |
