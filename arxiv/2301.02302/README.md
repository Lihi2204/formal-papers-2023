# Proof-theoretic Semantics and Tactical Proof (`arXiv:2301.02302`)

Lean 4 (`v4.36.0`) formalization of Alexander V. Gheorghiu and David J. Pym,
*"Proof-theoretic Semantics and Tactical Proof"* (`arXiv:2301.02302`), verified entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All sound definitions, upstream and independent results (including Gentzen's cut admissibility for
`LJ`, Gentzen's `NJ`–`LJ` equivalence, Prawitz normalization, Dummett–Prawitz–Schroeder-Heister
proof-theoretic validity for IPL, Milner's theory of tactics, tacticals, and synthesizers, and
generalized argument spaces / logical argument spaces) are formalized in full. For Corollary 37
(the Soundness Corollary, `main.tex:849-851`), we provide a machine-checked refutation under all
standing and local hypotheses (see `## Refuted Key Results`), together with sharp repairs and
counterexamples for Theorem 36, Corollary 19, the Section 2 admissibility observation, and
Figure 1's omission of `⊥_L` (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Proof-theoretic Semantics and Tactical Proof*
- **Author(s)**: Alexander V. Gheorghiu, David J. Pym
- **Copyright**: Copyright © 2023 Alexander V. Gheorghiu, David J. Pym (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.02302 (`arXiv:2301.02302`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Corollary 37 (`main.tex:849-851`, `arXiv:2301.02302`)** ("Calculus $\mathsf{L}$ is sound for $\mathcal{L}$"):
  Refuted under all standing and local hypotheses (and even under the strengthened hypotheses
  `RightUniqueAchievement`, `Interpretation.IsExact`, bijective goal interpretation, and the
  literal conclusion of Theorem 36 on a non-degenerate logical argument space) by
  `Papers.arxiv_2301_02302.corollary_soundness_refuted`.
  - Downstream results not formalized (depend on refuted Corollary 37): None.
  - Non-vacuity of the ambient framework on an intended-domain sound IPL instance is established
    by `Papers.arxiv_2301_02302.coherence_repaired_nonvacuous_ipl_witness`.
  - Structural incompatibility between unconditional coherence and achievement soundness on any
    logical argument space with an unprovable goal is proved in
    `Papers.arxiv_2301_02302.coherence_incompatible_with_sound_achievement`, and a separate
    positive soundness criterion is proved in
    `Papers.arxiv_2301_02302.isSoundForLAS_of_achievement_sound_and_covered`.

## Formalization Notes

1. **Corollary 37 (`main.tex:849-851`, `arXiv:2301.02302`)**: In the setting of Theorem 36, none
   of the hypotheses constrain the validity components $(\mathbb{P}, \mathcal{J}, \mathcal{C})$ of
   the logical argument space $\mathcal{L}$. As shown by
   `Papers.arxiv_2301_02302.corollary_soundness_refuted`, a calculus $\mathsf{L}$ can satisfy all
   hypotheses and the literal conclusion of Theorem 36 while proving a sequent not in
   $\vdash_{\mathcal{L}}$ (while sound intended-domain instances also inhabit the framework, as
   witnessed on IPL by `Papers.arxiv_2301_02302.coherence_repaired_nonvacuous_ipl_witness`).
   Moreover, `Papers.arxiv_2301_02302.coherence_incompatible_with_sound_achievement` shows that
   requiring all achieving events to be $\mathcal{L}$-valid is incompatible with the unconditional
   coherence condition $\forall G,\ \mathsf{e}\llbracket G \rrbracket \propto G$ whenever an
   unprovable goal exists. Under sound achievement and rule coverage by valid tactics, soundness
   of $\mathsf{L}$ for $\mathcal{L}$ holds
   (`Papers.arxiv_2301_02302.isSoundForLAS_of_achievement_sound_and_covered`, inhabited on IPL by
   `Papers.arxiv_2301_02302.positive_soundness_criterion_nonvacuous_ipl_witness`).
2. **Theorem 36 (`main.tex:836-845`, `arXiv:2301.02302`)**: Two clarifying conditions are needed
   for the literal conclusion:
   - Without right-uniqueness of achievement (`RightUniqueAchievement`), tactic validity and
     $\mathsf{e}\llbracket G_i \rrbracket \propto G_i$ guarantee an $\mathsf{L}$-rule concluding
     some $s \propto G$ (`Papers.arxiv_2301_02302.coherence_exists_achieving`), not necessarily
     $s = \mathsf{e}\llbracket G \rrbracket$
     (`Papers.arxiv_2301_02302.coherence_literal_counterexample`).
   - Because Definition 34 (`main.tex:797-802`) states only the forward implication from
     $\tau(G)$ to $\llbracket \tau \rrbracket(\llbracket G \rrbracket)$, inferring an
     $\mathsf{L}$-rule from $\llbracket \tau \rrbracket(\llbracket G \rrbracket)$ requires
     exactness of the interpretation (`Interpretation.IsExact`), as witnessed by
     `Papers.arxiv_2301_02302.coherence_interpretation_converse_counterexample`.
   Adding right-uniqueness (and exactness) recovers the literal inference conclusion in
   `Papers.arxiv_2301_02302.coherence_repaired_of_tactic` and
   `Papers.arxiv_2301_02302.coherence_repaired`.
3. **Corollary 19 (`main.tex:464-466`, `arXiv:2301.02302`)**: As written for arbitrary contexts
   $\Gamma$, a provable sequent $\Gamma \triangleright \phi$ need not admit a canonical
   $\mathsf{NJ}$-derivation ending in an introduction rule, both for atomic conclusions
   (`Papers.arxiv_2301_02302.corollary_intro_counterexample_atom`, `{p} ▷ p`) and for compound
   disjunctions (`Papers.arxiv_2301_02302.corollary_intro_counterexample_complex`,
   `{p ∨ q} ▷ q ∨ p`). Restricting to closed derivations ($\Gamma = \emptyset$, matching the
   surrounding discussion of canonical proofs) yields the sharp repair
   `Papers.arxiv_2301_02302.corollary_intro_closed_repair` (via
   `Papers.arxiv_2301_02302.nj_closed_canonical_endsWithIntro`).
4. **Section 2 admissibility observation (`main.tex:254`, `arXiv:2301.02302`)**: Soundness of a
   calculus $\mathsf{L}$ for $\vdash$ alone does not imply that every rule of $\mathsf{L}$ is
   admissible for $\vdash$ (`Papers.arxiv_2301_02302.sound_not_implies_rules_admissible`).
   Admissibility of all rules holds when $\mathsf{L}$ is both sound and complete
   (`Papers.arxiv_2301_02302.isAdmissibleFor_of_isSound_isComplete`), and conversely
   admissibility of all rules implies soundness
   (`Papers.arxiv_2301_02302.isSound_of_rules_admissible`).
5. **Figure 1 (`main.tex:263-310`) and Figure 2 (`main.tex:363-387`)**:
   Figure 1 omits a left falsum rule ($\bot_L$) although Example 2 includes $\bot$
   in the formula grammar; `Papers.arxiv_2301_02302.ljFig1_not_provable_bot_atom` proves that
   the literal 15-rule calculus cannot derive `[⊥] ▷ p`. Adding the standard `botL : [⊥] ▷ ∅` rule
   gives `LJProof` / `ljCalculus`, which characterizes IPL and admits `cut`
   (`Papers.arxiv_2301_02302.lj_cut_admissible`). In Figure 2, the displayed $\to_I$ and $\to_E$
   schemas have typographical swaps corrected in the paper's own detour examples
   (`main.tex:414-435`); the formalization reuses standard Gentzen `NJ` from
   `Cslib.Logic.PL.NaturalDeduction.Derivation`.
6. **Definition 28 (`main.tex:708-715`)**: The `closure` clause in `IsArgValid`
   guards against vacuous validity on closed arguments by requiring `∃ c ∈ A.closures, a ∈ c.Dom`.
   All counterexamples and refutations take `closures = {PFun.id}`, so their validity sets are
   independent of this guard.

## Modules & Correspondence

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2301_02302/SequentCalculus.lean` | §2 (`main.tex:179-255`) | `Consequence`, `Rule`, `Calculus`, `SequentTree`, `IsProof`, `Provable`, `IsSound`, `IsComplete`, `IsAdmissibleIn`, `IsAdmissibleFor`, `isSound_of_rules_admissible`, `isAdmissibleFor_of_isSound_isComplete`, `sound_not_implies_rules_admissible` |
| `Papers/arxiv_2301_02302/IPLSequent.lean` | §2 (Examples 2 & 8, Figure 1) | `IPLFormula`, `LJFig1Proof`, `ljFig1_not_provable_bot_atom`, `LJProof`, `ljCalculus`, `G3ip`, `g3ip_cut`, `lj_cut_admissible`, `lj_cut_isAdmissibleIn` |
| `Papers/arxiv_2301_02302/NaturalDeduction.lean` | §3.1 (`main.tex:320-474`) | `NDArgument`, `NJDerivation`, `njIsCanonical`, `DetourRed`, `normal_detourRed_iff_njIsCanonical`, `proposition_nj`, `proposition_normal`, `corollary_intro_counterexample_atom`, `corollary_intro_counterexample_complex`, `corollary_intro_closed_repair` |
| `Papers/arxiv_2301_02302/IPLValidity.lean` | §3.2 & §5.1 (Definitions 20–22, Example 29) | `AtomicRule`, `AtomicBase`, `BaseDerivation`, `NJBaseDerivation`, `ClosedCanonicalValid`, `ClosedValid`, `BaseValid`, `IPLValid`, `baseValid_of_closed_base`, `iplValid_imp_self`, `baseValid_vixen_example`, `njLAS`, `njLAS_consequence_iff_g3ip` |
| `Papers/arxiv_2301_02302/TacticalProof.lean` | §4 (`main.tex:528-650`) | `ReductionOp`, `Procedure`, `Achievement`, `Tactic`, `IsValidTactic`, `Tactical`, `IsValidTactical`, `TacticalSystem`, `IsSynthesizer`, `thenListTactical_valid`, `thenAllTactical_valid`, `iplAchievement`, `iplTacticAndI_valid`, `iplTacticImpI_valid`, `iplTacticAndImp_valid` |
| `Papers/arxiv_2301_02302/ArgumentSpace.lean` | §5.1 (`main.tex:692-818`) | `ArgumentSpace`, `IsArgValid`, `Ergo`, `LogicalArgumentSpace`, `IsSoundForLAS`, `IsCompleteForLAS`, `ARO`, `Interpretation`, `Interpretation.IsExact` |
| `Papers/arxiv_2301_02302/Coherence.lean` | §5.2 (`main.tex:819-859`) | `Coherent`, `RightUniqueAchievement`, `coherence_exists_achieving`, `coherence_repaired`, `coherence_literal_counterexample`, `coherence_interpretation_converse_counterexample`, `corollary_soundness_refuted`, `coherence_incompatible_with_sound_achievement`, `isSoundForLAS_of_achievement_sound_and_covered`, `coherence_repaired_nonvacuous_ipl_witness`, `positive_soundness_criterion_nonvacuous_ipl_witness` |

## Upstream Libraries Reused

- `Cslib.Logics.Propositional.Defs` (`Cslib.Logic.PL.Proposition`, `Cslib.Logic.PL.IPL`)
- `Cslib.Logics.Propositional.NaturalDeduction.Basic` (`Cslib.Logic.PL.NaturalDeduction.Derivation`, `Ctx`, `Sequent`, `ND`)
- `Cslib.Foundations.Logic.InferenceSystem.Defs` (`Cslib.Logic.InferenceSystem.DerivableIn`)
- `Cslib.Foundations.Relation.Defs` (`Relation.Normal`, `Relation.Reducible`)
- `Mathlib.Data.PFun` (`PFun`, `PFun.id`, `Part`)
- `Mathlib.Logic.Relation` (`Relation.ReflTransGen`)
