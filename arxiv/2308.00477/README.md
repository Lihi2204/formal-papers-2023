# A Many-Sorted Epistemic Logic for Chromatic Hypergraphs (`arXiv:2308.00477v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"A many-sorted epistemic logic for chromatic hypergraphs"* by Eric Goubault, Roman Kniazev, and Jérémy Ledent (`arXiv:2308.00477v1`).

## Formalization Notes

Formalization notes and minor statement discrepancies observed in the compiled preprint `arxiv.tex` (`arXiv:2308.00477v1`, *A many-sorted epistemic logic for chromatic hypergraphs* by Eric Goubault, Roman Kniazev, and Jérémy Ledent, compiled up to `\end{document}` at line 1259). All counterexamples and repairs below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2308_00477`.

### 1. Modal monotonicity rules `RM` and `RM'` (`arxiv.tex:644–650, 661`, `arXiv:2308.00477v1`)

- **Statement in source**: In Section 3 (Table 1, `arxiv.tex:644–650`), rule `RM` has premise $\vdash_e \Phi \to \Psi$ and conclusion $\vdash_a \heartsuit \Phi \to \heartsuit \Psi$, while rule `RM'` has premise $\vdash_a \varphi \to \psi$ and conclusion $\vdash_e \heartsuit \varphi \to \heartsuit \psi$. However, the accompanying side condition (`arxiv.tex:661`) writes $\heartsuit \in \{\mathsf{E}_a, \mathsf{A}_a\}$ for `RM` and $\heartsuit \in \{\widehat{\mathsf{K}}_a, \mathsf{K}_a\}$ for `RM'`.
- **Note**: In the two-level syntax, $\mathsf{E}_a$ and $\mathsf{A}_a$ map agent formulas of sort $a$ to world formulas, whereas $\widehat{\mathsf{K}}_a$ and $\mathsf{K}_a$ map world formulas to agent formulas of sort $a$. Thus the modality lists at `arxiv.tex:661` are swapped across `RM` and `RM'`.
- **Formalization repair**: `Papers/arxiv_2308_00477/ProofSystem.lean` formalizes the unique sort-consistent rules `ProvableAgent.rm_diaWorld` and `ProvableAgent.rm_boxWorld` ($\{\widehat{\mathsf{K}}_a, \mathsf{K}_a\}$) and `ProvableWorld.rm_existsAgent` and `ProvableWorld.rm_forallAgent` ($\{\mathsf{E}_a, \mathsf{A}_a\}$).

### 2. Direction of conjunction distribution in Appendix A.1 (`arxiv.tex:1199`, `arXiv:2308.00477v1`)

- **Statement in source**: In the proof of Proposition 13 (`arxiv.tex:1194–1200`), after establishing $\spadesuit(\heartsuit \xi \land \heartsuit \eta) \to \xi \land \eta$, the text applies adjunction and writes *"Applying the adjunction rule, we get that $\heartsuit(\xi \land \eta) \to \heartsuit\xi \land \heartsuit\eta$, which is the right-to-left direction."*
- **Note**: Applying the adjunction rule to $\spadesuit(\heartsuit \xi \land \heartsuit \eta) \to \xi \land \eta$ produces $(\heartsuit \xi \land \heartsuit \eta) \to \heartsuit(\xi \land \eta)$ (the right-to-left direction needed immediately afterward at `arxiv.tex:1203`), whereas $\heartsuit(\xi \land \eta) \to \heartsuit\xi \land \heartsuit\eta$ is the left-to-right direction already proved at `arxiv.tex:1191–1193`.
- **Formalization repair**: `Papers/arxiv_2308_00477/ProofSystem.lean` proves the exact bi-implication in both sorts (`provable_forallAgent_conj_iff` and `provable_boxWorld_conj_iff`) and derives `provable_K_forallAgent` and `provable_K_boxWorld` from it.

### 3. Categorical equivalence vs. strict isomorphism (`arxiv.tex:391, 871, 890`, `arXiv:2308.00477v1`)

- **Statement in source**: While `arxiv.tex:857` describes $\eta$ and $\kappa$ as giving an *equivalence of categories*, the introduction (`arxiv.tex:391`), Theorem 25 (`arxiv.tex:871`), and Corollary 26 (`arxiv.tex:890`) assert an *isomorphism* of categories.
- **Note**: The functor $\kappa$ discards the concrete carrier type `H.View a` of each chromatic hypergraph $H$ (so $\eta \circ \kappa$ replaces `H.View a` with the quotient `EquivClass`). Whenever `Nonempty A`, distinct chromatic hypergraphs whose `View a` projections differ by an involution (such as `flipTrueFalseLeft` and `flipTrueFalseRight` on `ULift Bool`) have identical $\kappa$-images. Hence $\kappa$ is not injective on objects, $\eta(\kappa(H)) \neq H$ in general, and $\eta \circ \kappa \neq \mathrm{id}$ (with `etaFunctor` and `kappaFunctor` composed in `CategoryTheory` functor-composition order `kappaFunctor ⋙ etaFunctor ≠ 𝟭 _`). Moreover, in Corollary 26, dropping the assumption that agent atomic proposition types `Ap a` are empty breaks equivalence itself: `etaModel` assigns empty valuations to all agent atoms (`kappaModel_collapses_nonempty_ap`).
- **Disproofs (`Papers/arxiv_2308_00477/FrameEquivalence.lean`)**:
  - Frame level: `flipTrueFalseLeft_ne_right`, `kappaObj_flipTrueFalseLeft_eq_right`, `kappaObj_non_injective`, `exists_etaObj_kappaObj_ne`, and `kappaFunctor_comp_etaFunctor_ne_id`.
  - Model level: `flipTrueFalseLeftModel_ne_right`, `kappaModel_flipTrueFalseLeftModel_eq_right`, `kappaModel_non_injective`, `kappaModel_non_injective_of_isEmpty`, `exists_etaModel_kappaModel_ne_general`, `exists_etaModel_kappaModel_ne`, `kappaModelFunctorOfIsEmpty_comp_etaModelFunctorOfIsEmpty_ne_id`, `kappaModelFunctor_comp_etaModelFunctor_ne_id`, and `kappaModel_collapses_nonempty_ap`.
- **Formalization repair**: `Papers/arxiv_2308_00477/FrameEquivalence.lean` proves categorical equivalences (`CategoryTheory.Equivalence`) for frames (`partialEpistemicFrameEquivalence`) and for models (`partialEpistemicModelEquivalenceOfIsEmpty` under `[∀ a : A, IsEmpty (Ap a)]`, and `partialEpistemicModelEquivalence` at `Ap := fun _ => Empty`), together with objectwise natural isomorphisms `kappaEtaIso`, `etaKappaIso`, `kappaEtaModelIso`, and `etaKappaModelIso`.

### 4. Modal axioms for safe knowledge $K_a^{\mathrm{safe}} = \mathsf{E}_a \mathsf{K}_a$ (`arxiv.tex:944`, `arXiv:2308.00477v1`)

- **Statement in source**: In Section 4.2, Remark 30 (`arxiv.tex:944`) states: *"We can show that the safe knowledge modality satisfies axioms $\mathsf{K}$, $\mathsf{T}$, and $\mathsf{B}$, but not $\mathsf{4}$."*
- **Note**: In $\mathsf{2CH}$, the statuses of $\mathsf{4}$ and $\mathsf{B}$ for $K_a^{\mathrm{safe}} \Phi := \mathsf{E}_a \mathsf{K}_a \Phi$ are reversed:
  1. Axiom $\mathsf{4}$ ($K_a^{\mathrm{safe}} \Phi \to K_a^{\mathrm{safe}} K_a^{\mathrm{safe}} \Phi$) holds unconditionally in $\mathsf{2CH}$, via `provable_boxWorld_imp_boxWorld_existsAgent_boxWorld` and monotonicity of $\mathsf{E}_a$.
  2. Unrelativized axiom $\mathsf{B}$ ($\Phi \to K_a^{\mathrm{safe}} \neg K_a^{\mathrm{safe}} \neg \Phi$) fails whenever there are at least two distinct agents (`a ≠ b`): in a world where agent $a$ is dead and agent $b$ is alive, $\top$ holds while $K_a^{\mathrm{safe}} \Psi$ fails for every $\Psi$. Concretely, in `exampleM1` at hyperedge `exampleH1Ab = {a, b}`, agent $c$ is dead, giving a counterexample to both $K_c^{\mathrm{safe}} \top$ and $\top \to K_c^{\mathrm{safe}} \neg K_c^{\mathrm{safe}} \neg \top$.
- **Disproofs and repairs (`Papers/arxiv_2308_00477/KB4Translation.lean`)**:
  - Valid unconditional axioms: `provableWorld_safeKnowledge_K` ($\mathsf{K}$), `provableWorld_safeKnowledge_T` ($\mathsf{T}$), and `provableWorld_safeKnowledge_four` ($\mathsf{4}$).
  - Refutations of unrelativized $\mathsf{B}$ (and necessitation): `not_provableWorld_safeKnowledge_top_of_ne`, `not_provableWorld_safeKnowledge_B_top_of_ne`, `not_satisfiesWorld_exampleM1_safeKnowledge_top`, `not_provableWorld_exampleM1_safeKnowledge_top`, `not_satisfiesWorld_exampleM1_safeKnowledge_B_top`, and `not_provableWorld_exampleM1_safeKnowledge_B_top`.
  - Adjusted formulations of $\mathsf{B}$: alive-relativized $\mathsf{alive}(a) \to (\Phi \to K_a^{\mathrm{safe}} \neg K_a^{\mathrm{safe}} \neg \Phi)$ (`provableWorld_alive_imp_safeKnowledge_B`) and single-agent unconditional $\mathsf{B}$ under `[Finite A] [Subsingleton A]` (`provableWorld_safeKnowledge_B_of_finite_subsingleton`).

### 5. Shared-memory state notation (`arxiv.tex:999`, `arXiv:2308.00477v1`)

- **Statement in source**: In Section 4.3 (`arxiv.tex:999`), the shared-memory example prints *"In our example, the hyperedge/state $s = (0, a)$ contains two vertices of agent $a$: $(a, L, 0)$ and $(a, R, 1)$."*
- **Note**: $s = (0, a)$ is a typographical slip for the binary memory state $s = (0, 1)$, matching `arxiv.tex:979–982`.
- **Formalization repair**: `Papers/arxiv_2308_00477/Neighborhoods.lean` formalizes the example with `SharedMemoryState := Bool × Bool` and verifies the corrected state `(false, true)` (`(0, 1)`) via `sharedMemoryHypergraph_inc_both_iff`, `not_sharedMemoryHypergraph_inc_false_false_right_true`, `sharedMemoryHypergraph_inc_false_true_iff`, and `sharedMemoryHypergraph_nbhd_false_true`.

### 6. Primitive falsum `.bot` in `2CH` syntax (`arxiv.tex:414–437, 568, 670, 891`, `arXiv:2308.00477v1`)

- **Statement in source**: Definition 5 (`arxiv.tex:414–434`) defines the grammars of $\varphi_a$ and $\Phi$ without primitive $\bot$ or $\top$, introducing $\top$ as a derived propositional connective (`arxiv.tex:436`) and assuming $\mathrm{AP}_\ast \neq \varnothing$ in Example 10 (`arxiv.tex:568`) to set $\top := p \lor \neg p$. At the same time, the non-emptiness axiom (`arxiv.tex:670`) uses $\mathsf{E}_a \top$, and Corollary 26 (`arxiv.tex:890–892`) takes $\mathrm{AP}_a = \varnothing$ for every agent $a$.
- **Note**: When $\mathrm{AP}_a = \varnothing$ (and similarly if $\mathrm{AP}_e = \varnothing$), a grammar with only variables, $\neg$, $\land$, and modalities lacks an agent-sort atomic base case unless $\mathrm{AP}_e \neq \varnothing$, and lacks $\top := p \lor \neg p$ in sort $a$ whenever $\mathrm{AP}_a = \varnothing$.
- **Formalization repair**: `Papers/arxiv_2308_00477/Syntax.lean` includes primitive `.bot` in both `AgentFormula` and `WorldFormula` (with derived `.top := .neg .bot`), so `WorldFormula.alive`, `ProvableWorld.ax_nonemptiness`, and Corollary 26 (`Ap := fun _ => Empty`) remain well-formed for arbitrary atomic proposition types, while remaining semantically and provably equivalent to $p \land \neg p$ (resp. $p \lor \neg p$ for `.top`) whenever atomic proposition types are nonempty (`satisfiesAgent_bot_iff_var_conj_neg`, `satisfiesWorld_bot_iff_var_conj_neg`, `provableAgent_bot_biImp_var_conj_neg`, `provableWorld_bot_biImp_var_conj_neg`, `provableAgent_top_biImp_var_disj_neg`, `provableWorld_top_biImp_var_disj_neg`).

## Source & Attribution

- **Title**: *A many-sorted epistemic logic for chromatic hypergraphs*
- **Author(s)**: Eric Goubault, Roman Kniazev, Jérémy Ledent
- **Copyright**: © Éric Goubault, Roman Kniazev, Jérémy Ledent
- **Source**: https://arxiv.org/abs/2308.00477 (`arXiv:2308.00477v1`); arXiv cs.LO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, constructions, examples, lemmas, propositions, theorems, and corollaries across Sections 1–4 and Appendix A of the compiled preprint `arxiv.tex` (`arXiv:2308.00477v1`, up to `\end{document}` at line 1259; post-`\end{document}` draft notes are uncompiled and excluded), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2308_00477` on canonical `Mathlib` (`Hypergraph`, `AbstractSimplicialComplex`, `Category`, `Equivalence`) and `PaperLib` (`MultiModal.Formula`, `KripkeSatisfies`, `NeighborhoodFrame`, `NeighborhoodFrame.IsReflexive`) carriers:

1. **Kripke, Simplicial, and Hypergraph Models (`SimplicialModels.lean`, Section 1)**:
   - Multi-agent $\mathsf{S5}_n$ Kripke models (`S5KripkeModel`) evaluated over `MultiModal.Formula` via `MultiModal.Formula.KripkeSatisfies` (`S5KripkeModel.satisfies`, `S5KripkeModel.satisfies_box_iff`).
   - Pure chromatic simplicial models of dimension $n$ (`PureSimplicialModel`) built over `AbstractSimplicialComplex`, facets (`IsFacet`, `Facet`), agent-view sharing (`SharesAgentView`), equivalence under $|A| = n + 1$, translation to `S5KripkeModel` (`toS5KripkeModel`, `toS5KripkeModel_satisfies_iff`), and box satisfaction (`satisfies_box_iff_finsetInter`).
   - Downward closure of Mathlib `Hypergraph` (`hypergraphIsDownwardClosed`, `hypergraphIsDownwardClosedNonempty`, `hypergraphDownClosure`, `hypergraphDownClosureHypergraph`, `hypergraphSimplicialComplex`).

2. **Two-Level Chromatic Hypergraph Logic $\mathsf{2CH}$ (`Syntax.lean`, Section 2.1, 2.2, 2.4)**:
   - Mutual syntax of agent formulas $\varphi_a$ and world formulas $\Phi$ (`AgentFormula`, `WorldFormula`), derived connectives, dual universal modalities `AgentFormula.boxWorld` ($\mathsf{K}_a$) and `WorldFormula.forallAgent` ($\mathsf{A}_a$), and presence formula `WorldFormula.alive`.
   - Chromatic hypergraphs `ChromaticHypergraph` (with `IsAlive`, `IsDead`, `MemView`, `edgeVertices`, `toHypergraph`), models `ChromaticHypergraphModel`, mutual satisfaction (`satisfiesAgent`, `satisfiesWorld`), and validity (`ValidAgent`, `ValidWorld`).
   - Safe knowledge $K_a^{\mathrm{safe}} \Phi := \mathsf{E}_a \mathsf{K}_a \Phi$ (`WorldFormula.safeKnowledge`) and unsafe knowledge $K_a^{\mathrm{unsafe}} \Phi := \mathsf{A}_a \mathsf{K}_a \Phi$ (`WorldFormula.unsafeKnowledge`), behavior on dead agents (`not_satisfiesWorld_safeKnowledge_of_isDead`, `satisfiesWorld_unsafeKnowledge_of_isDead`), and agreement on alive agents (`satisfiesWorld_safeKnowledge_iff_unsafeKnowledge_of_isAlive`).

3. **Concrete Models and Examples (`Examples.lean`, Section 1 & Section 2.3)**:
   - 3-agent 4-card deal (`ThreeAgent`, `CardDeal`, `card_cardDeal`, `cardIndist`, `card_cardDeal_agent_card`, `cardDealKripkeModel`, `cardDealKripkeModel_knows_own_card`, `cardDealSimplicialModel`, `card_cardDealSimplicialModel_facets`, `cardDealKripkeModel_satisfies_iff_cardDealSimplicialModel`).
   - Figure 1 hypergraph (`fig1Hypergraph`, `not_hypergraphIsDownwardClosed_fig1`, `not_hypergraphIsDownwardClosedNonempty_fig1`, `pair_one_two_mem_fig1SimplicialComplex`).
   - Figure 2 / Examples 8 and 10 three-agent hypergraphs (`exampleH1`, `exampleH2`, `exampleH3`, `exampleM1`, `exampleM2`, `exampleM3` and all claims of Example 10).
   - Example 11 two-agent binary input model with solo executions (`TwoAgent`, `BinarySoloEdge`, `binarySoloHypergraph`, `binarySoloModel` and all satisfaction claims at $0_a$).

4. **Hilbert Axiomatics, Soundness, and Derived Modal Principles (`ProofSystem.lean`, Section 3 & Appendices A.1–A.2)**:
   - Propositional evaluation and tautologies (`AgentFormula.propEval`, `AgentFormula.IsTautology`, `WorldFormula.propEval`, `WorldFormula.IsTautology`).
   - Mutual Hilbert derivability (`ProvableAgent`, `ProvableWorld`), adjunction equivalences (`provable_adj1_iff`, `provable_adj2_iff`), soundness (Proposition 12: `ProvableAgent.sound`, `ProvableWorld.sound`), and consistency (`not_provableWorld_bot`, `not_provableAgent_bot`, `provableWorld_bot_of_isEmpty`).
   - Conjunction distribution and axiom $\mathsf{K}_\heartsuit$ (Proposition 13 & Appendix A.1: `provable_forallAgent_conj_iff`, `provable_boxWorld_conj_iff`, `provable_K_forallAgent`, `provable_K_boxWorld`), derived modal principles (Proposition 14 & Appendix A.2), and locality (Proposition 15: `provable_locality`, `provable_locality_var`).

5. **Canonical Model and Completeness of $\mathsf{2CH}$ (`Completeness.lean`, Section 3.2)**:
   - Syntactic consequence and maximal consistent sets (`DerivesAgent`, `DerivesWorld`, `IsConsistentAgent`, `IsConsistentWorld`, `IsMCSAgent`, `IsMCSWorld`, `AgentMCS`, `WorldMCS`), Lindenbaum's lemma (`exists_mcsAgent_superset`, `exists_mcsWorld_superset`), and empty-context consistency (`nonempty_worldMCS`, `nonempty_agentMCS`).
   - Canonical relation and model (`canonicalRel`, `canonicalRel_iff_forall_boxWorld`, `canonicalRel_unique`, `canonicalRel_surj`, `exists_canonicalRel_of_alive_mem`, `canonicalRel_exists_agent`, `canonicalProj`, `canonicalHypergraph`, `canonicalModel`), the Truth Lemma (`canonicalModel_satisfiesAgent_iff`, `canonicalModel_satisfiesWorld_iff`), and completeness (Theorem 22: `provableWorld_iff_valid`, `provableAgent_iff_valid`).

6. **Partial Epistemic Frames and Categorical Equivalence (`PartialFrames.lean`, `FrameEquivalence.lean`, Section 4.1 & Appendix A.3)**:
   - Categories of partial epistemic frames (`PartialEpistemicFrame`, `PartialEpistemicFrame.Hom`), chromatic hypergraphs (`ChromaticHypergraph.Hom`), partial epistemic models over `MultiModal.Formula` (`PartialEpistemicModel`, `PartialEpistemicModel.Hom`), and chromatic hypergraph models (`ChromaticHypergraphModel.Hom`).
   - Duality functors `etaFunctor` and `kappaFunctor`, natural object isomorphisms (`kappaEtaIso`, `etaKappaIso`), categorical frame equivalence (Theorem 25: `partialEpistemicFrameEquivalence`), Figure 4 calculations on `exampleH1` (`card_kappaObj_exampleH1_world`, `card_kappaObj_exampleH1_aliveWorld`, `uniqueKappaObjExampleH1EquivClass`), and model-level equivalences (Corollary 26: `partialEpistemicModelEquivalenceOfIsEmpty`, `partialEpistemicModelEquivalence`).
   - Machine-checked disproofs showing Theorem 25 and Corollary 26 yield equivalences (`≌`) rather than strict isomorphisms (`kappaObj_non_injective`, `kappaFunctor_comp_etaFunctor_ne_id`, `kappaModel_non_injective_of_isEmpty`, `kappaModelFunctor_comp_etaModelFunctor_ne_id`, plus `kappaModel_collapses_nonempty_ap`).

7. **Multi-Agent Neighborhood Frames (`Neighborhoods.lean`, Section 4.3)**:
   - Multi-agent neighborhood frames (`MultiAgentNeighborhoodFrame`) bridged to `PaperLib`'s `_root_.NeighborhoodFrame` (`toAgentNeighborhoodFrame`), equivalence of `IsWorldInAllNeighborhoods` with per-agent reflexivity (`NeighborhoodFrame.IsReflexive`).
   - Generalized chromatic hypergraphs (`GeneralizedChromaticHypergraph`, `ChromaticHypergraph.toGeneralized`), dual neighborhood construction `toMultiAgentNeighborhoodFrame`, proof of reflexivity and counterexample for non-reflexive frames (`exists_multiAgentNeighborhoodFrame_not_from_hypergraph`), and the 2-cell binary shared-memory example (`MemoryCell`, `SharedMemoryState`, `SharedMemoryView`, `sharedMemoryHypergraph`, `sharedMemoryHypergraph_nbhd_false_true`).

8. **$\mathsf{KB4}_n + \mathsf{NE}$ Completeness, Translation, and Safe Knowledge (`KB4System.lean`, `KB4Translation.lean`, Section 4.2)**:
   - Hilbert system `KB4NEProvable` over `MultiModal.Formula`, soundness (`KB4NEProvable.sound`), non-vacuity (`not_kb4NEProvable_bot`), MCS/Lindenbaum construction (`KB4NEMCS`, `exists_kb4nemcs_superset`), and canonical completeness (`kb4NECanonicalModel_satisfies_iff`, `kb4NEProvable_iff_validInAllModels`).
   - Translation `translateKB4` via unsafe knowledge, pointwise and model/frame validity equivalences (Proposition 27 & Corollary 28), conservative extension (Theorem 29: `kb4NEProvable_iff_provableWorld_translateKB4`), derived rules $\mathsf{K}$, $\mathsf{B}$, $\mathsf{4}$ for unsafe knowledge, and safe-knowledge axioms, $\mathsf{alive}(a)$-relativized / single-agent $\mathsf{B}$ repairs, and countermodels for Remark 30.

## Section-to-Module Mapping

| Paper Section | Lean Module |
|:--- |:--- |
| Section 1 (Kripke, simplicial, and hypergraph foundations) | `Papers/arxiv_2308_00477/SimplicialModels.lean` |
| Section 2.1, 2.2, 2.4 (Syntax, semantics, and safe/unsafe knowledge) | `Papers/arxiv_2308_00477/Syntax.lean` |
| Section 1 & Section 2.3 (Card deal, Fig. 1, Examples 8, 10, 11) | `Papers/arxiv_2308_00477/Examples.lean` |
| Section 3 & Appendices A.1–A.2 (Hilbert system, soundness, derived laws) | `Papers/arxiv_2308_00477/ProofSystem.lean` |
| Section 3.2 (MCS, Lindenbaum, canonical model, completeness) | `Papers/arxiv_2308_00477/Completeness.lean` |
| Section 4.1 (Partial epistemic frames, models, and morphism categories) | `Papers/arxiv_2308_00477/PartialFrames.lean` |
| Section 4.1 & Appendix A.3 (Functors $\eta, \kappa$, equivalences, Fig. 4, disproofs) | `Papers/arxiv_2308_00477/FrameEquivalence.lean` |
| Section 4.3 (Multi-agent neighborhood frames & shared memory) | `Papers/arxiv_2308_00477/Neighborhoods.lean` |
| Section 4.2 ($\mathsf{KB4}_n + \mathsf{NE}$ proof system & completeness) | `Papers/arxiv_2308_00477/KB4System.lean` |
| Section 4.2 (Translation, Prop. 27, Cor. 28, Thm. 29, Remark 30) | `Papers/arxiv_2308_00477/KB4Translation.lean` |
