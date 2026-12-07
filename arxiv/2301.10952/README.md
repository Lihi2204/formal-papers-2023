# Unlimited Category Theories for Mathematics are Inconsistent (`arXiv:2301.10952v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of William H. Wheeler's expository and foundational paper presenting Michael
Ernst's theorem on the inconsistency of unlimited category theories satisfying Solomon Feferman's
requirements `(R1)`–`(R3)`.

## Source & Attribution

- **Title**: *Unlimited Category Theories for Mathematics are Inconsistent: A Discussion of Michael Ernst's "The Prospects for Unlimited Category Theory: Doing What Remains to be Done"*
- **Author(s)**: William H. Wheeler
- **Copyright**: Copyright © 2023 William H. Wheeler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.10952 (`arXiv:2301.10952v1`, formalized version `arXiv:2301.10952v1`); arXiv math.CT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, proposition, lemma, principle, observation, and theorem in
Sections 1 and 2 of `Ernst.tex` (`arXiv:2301.10952v1`) is formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms
or external megatheorems. Section 3 (*Going Forward*) consists purely of philosophical commentary on
foundations and mathematical scaffolds without formal mathematical statements.

A domain-nonemptiness note on Principle 2.11 and a note on the semantic formulation of
Feferman's informal requirements `(R1)`–`(R3)` and Theorems 2.1 / 2.23 are documented in
[Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper section (`Ernst.tex`) | Lean module | Main formalized content |
| :--- | :--- | :--- |
| Section 1 (lines 117–149) & Subsection 2.1 (Theorem 2.2, lines 164–201) | [`Papers/arxiv_2301_10952/SetParadoxAndFeferman.lean`](Papers/arxiv_2301_10952/SetParadoxAndFeferman.lean) | Cantor diagonal non-surjectivity step (`cantor_step1_not_surjective`), universal characteristic surjection (`cantor_step2_surjective`), and `noSetOfAllSets` on Mathlib's `ZFSet.{u}`; Feferman's collection operations `(R3)` (`HasFefermanR3`), derived subset separation (`sepV`), canonical quotient collection and projection (`quotientV`, `mem_quotientV`, `exists_quotientProj_of_hasFefermanR3`), impossibility of a universal collection under `(R3)` (`noUniversalCollection_of_hasFefermanR3`), `instHasFefermanR3ZFSet`, and internal categories and reflexive directed graphs (`InternalCat`, `InternalRGraph`) with full and faithful realizations into `Cat` and `ReflQuiv`. |
| Subsections 2.2 & 2.3 (Definition 2.3–Observation 2.16, lines 205–337) | [`Papers/arxiv_2301_10952/RGraphTopos.lean`](Papers/arxiv_2301_10952/RGraphTopos.lean) | Reflexive directed graphs `RGraph.{u} := CategoryTheory.ReflQuiv.{u, u}`, edge bundle `RGraphEdge`, self-enrichment `rgraphAsRGraph`, terminal and initial rgraphs (`terminalRGraph`, `emptyRGraph`), global-element correspondence (`globalElementEquiv`), walking edge `walkingEdgeRGraph` and `walkingEdgeHomEquiv`, complete / tournament / discrete rgraphs (`IsComplete`, `IsTournament`, `IsDiscrete`, `isDiscrete_iff_eq_distinguishedEdge`, `discreteTwoRGraph`), choice for discrete codomains (`axiomOfChoiceForDiscrete`, `axiomOfChoiceForDiscrete_of_imp`, `axiomOfChoiceForDiscrete_iff`, `axiomOfChoiceForDiscrete_nondegenerate_witness`) and empty-domain counterexample (`not_axiomOfChoiceForDiscrete_emptyRGraph`), small products and limits (`rgraph_hasProducts`), exponentials (`expRGraph`, `rgraph_hasExponentials`), the 2-vertex 5-edge truth-value rgraph and subobject classifier (`truthValueRGraph`, `truthValueClassifier`), and `rgraph_isElementaryTopos : CategoryTheory.IsElementaryTopos RGraph.{u}`. |
| Subsection 2.4 (Definition 2.17–Lemma 2.22, lines 339–414) | [`Papers/arxiv_2301_10952/ErnstContradiction.lean`](Papers/arxiv_2301_10952/ErnstContradiction.lean) | Complete two-vertex rgraph `graphK2`, global-element surjectivity (`IsOntoForGlobalElements`), Lawvere's diagonal theorem in any elementary topos (`lawvere_topos_no_onto_global_elements`) and any Cartesian closed category (`lawvere_no_onto_global_elements_cartesianClosed`), vertex swap `swapK2`, exponential completeness (`exponentialCompleteness`), closed-initial-segment tournament sub-rgraphs (`tournamentSubrgraph`, `tournament_lemma`) and pairwise non-isomorphism (`tournamentSubrgraph_not_iso`), `strengthenedTournamentMap` / `strengthenedTournament`, and `theContradiction` / `not_exists_representsAllRGraphs`. |
| Section 1 (`(R1)`–`(R3)`) & Subsection 2.4 (Theorem 2.1 & Theorem 2.23, lines 156–158, 416–425) | [`Papers/arxiv_2301_10952/UnlimitedInconsistency.lean`](Papers/arxiv_2301_10952/UnlimitedInconsistency.lean) | Feferman's categorical requirements `HasFefermanR2` and `HasFefermanR1`, concrete consistency models for `(R2) + (R3)` (`zfSet_cat_satisfies_R2_and_R3`) and `(R1) + (R2)` (`unitCollection_satisfies_R1_and_R2_not_R3`), derivation of $\neg \varphi \wedge \varphi$ (`feferman_contradiction`), the main inconsistency theorem `noUnlimitedCategoryTheory`, and `not_hasFefermanR1_zfSet_cat`. |

## Formalization Notes

This file records the formalization notes encountered when formalizing William H. Wheeler,
*Unlimited Category Theories for Mathematics are Inconsistent: A Discussion of Michael Ernst's
"The Prospects for Unlimited Category Theory: Doing What Remains to be Done"*, `arXiv:2301.10952v1`
(version `arXiv:2301.10952v1`).

### 1. Nonemptiness of the Domain in Principle 2.11

- **Compiled source location**: `Ernst.tex`, lines 307–310
  (`arXiv:2301.10952v1`, Subsection 2.3, Principle 2.11).
- **Source statement**:
  > If $f$ is an rgraph morphism from $G$ into a discrete rgraph $D$, then there is an rgraph
  > morphism [h] from $D$ into $G$ such that $f \circ h \circ f = f$.
- **Mathematical note**:
  Because the category $\mathbf{RGraph}$ of reflexive, directed graphs has pullbacks, a subobject
  classifier (Lemma 2.15), and is an elementary topos (Observation 2.16), $\mathbf{RGraph}$
  necessarily contains the initial empty rgraph $0$ (`emptyRGraph`, with empty vertex and edge
  collections, e.g. the pullback of $\mathit{false} : 1 \to \Omega$ along
  $\mathit{true} : 1 \to \Omega$). Meanwhile, the terminal rgraph $1$ (`terminalRGraph`, Lemma 2.7)
  is discrete under Definition 2.10(3), since its sole edge is the
  distinguished loop at $!_1$. For the unique rgraph morphism $!_0 : 0 \to 1$, no rgraph morphism
  $h : 1 \to 0$ exists because $0$ has no vertex to receive $!_1$. (In Colin McLarty's
  *Elementary Categories, Elementary Toposes* and Michael Ernst's 2015 formulation of categorical
  choice via $f \circ h \circ f = f$, the domain $G$ is required to be non-initial, i.e., to possess
  at least one vertex / global element.)
- **Formalized counterexample**:
  `Papers.arxiv_2301_10952.not_axiomOfChoiceForDiscrete_emptyRGraph` in
  `Papers/arxiv_2301_10952/RGraphTopos.lean` proves:
  `IsDiscrete terminalRGraph ∧ ∃ f : emptyRGraph ⟶ terminalRGraph, ¬ ∃ h : terminalRGraph ⟶ emptyRGraph, f ≫ h ≫ f = f`.
- **Repaired formal statements**:
  `Papers.arxiv_2301_10952.axiomOfChoiceForDiscrete` (assuming `[Nonempty G]`),
  `Papers.arxiv_2301_10952.axiomOfChoiceForDiscrete_of_imp` (assuming `Nonempty D → Nonempty G`,
  which also covers empty discrete codomains), and the exact necessary-and-sufficient biconditional
  `Papers.arxiv_2301_10952.axiomOfChoiceForDiscrete_iff` in
  `Papers/arxiv_2301_10952/RGraphTopos.lean`, all proved under standard Lean axioms.

### 2. Semantic Formulation of Feferman's Requirements `(R1)`–`(R3)` and Theorems 2.1 / 2.23

- **Compiled source locations**: `Ernst.tex`, lines 117–138 (requirements `(R1)`–`(R3)`),
  lines 156–158 (Theorem 2.1), and lines 416–425 (Theorem 2.23).
- **Mathematical note**:
  Because `Ernst.tex` presents Feferman's requirements `(R1)`–`(R3)` and the inconsistency
  theorems informally for an unspecified axiomatic theory of categories without fixing a syntactic
  first-order signature or proof calculus, the formalization captures `(R1)`–`(R3)` semantically
  over an extensional universe of collections `(V : Type u) [SetLike V V]` (`HasFefermanR3`),
  a category of categories `(CatUniv : Type u₂) [Category.{v₂} CatUniv]` (`HasFefermanR2`), and
  a full and faithful internal-category realization functor `realizeCat : InternalCat V ⥤ CatUniv`
  (`HasFefermanR1`). This preserves the exact Lawvere + tournament `¬ φ ∧ φ` contradiction proof
  (`feferman_contradiction`, `noUnlimitedCategoryTheory` in
  `Papers/arxiv_2301_10952/UnlimitedInconsistency.lean`), and non-vacuity / load-bearingness are
  verified concretely by `(ZFSet, Cat, InternalCat.toCatFunctor)` satisfying `(R2) + (R3)`
  (`zfSet_cat_satisfies_R2_and_R3`) and `(UnitCollection, Discrete (ULift Unit), unitRealizeCat)`
  satisfying `(R1) + (R2)` while refuting `(R3)` (`unitCollection_satisfies_R1_and_R2_not_R3`).
