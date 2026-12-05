# Calculational Proofs in ACL2s (`arXiv:2307.12224`)

## Source & Attribution

- **Title**: *Calculational Proofs in ACL2s*
- **Author(s)**: Andrew T. Walter, Ankit Kumar, Panagiotis Manolios
- **Copyright**: \Copyright{Andrew T. Walter and Ankit Kumar and Panagiotis Manolios}
- **Source**: https://arxiv.org/abs/2307.12224v1 (`arXiv:2307.12224v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, worked calculational proofs, proof
format grammar, ACL2 theory and hint-effect semantics, Phase I checking algorithms
(Algorithm 1 `CheckProofStep`, Algorithm 2 `CheckNonInductiveProof`, and inductive obligation
bijection checking), Phase II proof-builder operational semantics and instruction generation,
and soundness results from Andrew T. Walter, Ankit Kumar, and Panagiotis Manolios,
*Calculational Proofs in ACL2s* (`arXiv:2307.12224`).

All proofs are verified unconditionally in Lean 4 (`v4.36.0`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), building directly on Mathlib's sorting and
ordered-field libraries (`Mathlib.Data.List.Sort`, `Mathlib.Algebra.Order.Field.Basic`) and
CSLib's propositional natural deduction framework (`Cslib.Logics.Propositional.Defs`,
`Cslib.Logics.Propositional.NaturalDeduction.Basic`).

Sections 5–7 of the source paper describe the Xtext/Eclipse IDE plugin, XML backend
architecture, teaching experience in CS2800, and related work, and introduce no additional
formal theorems beyond the proof format, checking algorithms, and soundness claims formalized
here.

## Module Structure

- `Papers/arxiv-2307.12224.lean`: Top-level re-export module (`Papers.«arxiv-2307.12224»`).
- `Papers/arxiv-2307.12224/Sorting.lean`: Section 2.1 sorting example (`qsort = isort`,
  discovered lemmas, and exact 6-step calculational induction step).
- `Papers/arxiv-2307.12224/Mediant.lean`: Section 2.2 Dijkstra EWD-1297 mediant theorems,
  generalization to linearly ordered fields (`EWD-1297-5`, `EWD-1297-6`, `EWD-1297-gen2`),
  and guard/sharpness counterexamples.
- `Papers/arxiv-2307.12224/Syntax.lean`: Section 3 grammar (Figure `fig:grm`), Section 4
  ACL2 theories and theory expressions, Table `tab:hints` hint-effect map, and syntactic
  exportation (`export(E)`).
- `Papers/arxiv-2307.12224/Semantics.lean`: Boolean valuation semantics, soundness of
  `Cslib.Logic.PL.NaturalDeduction`, and natural-deduction API for conjunctions, exportation,
  and bi-implication chains.
- `Papers/arxiv-2307.12224/Checker.lean`: Phase I Algorithms 1 and 2 (`CheckProofStep`,
  `CheckNonInductiveProof`), inductive proof bijection checker (`CheckInductiveProof`),
  soundness theorems, and compiling counterexamples for the formalization notes below.
- `Papers/arxiv-2307.12224/ProofBuilder.lean`: Phase II ACL2 proof-builder goal-stack
  machine, `:retain-or-skip`, soundness reduction (`proofBuilderRun_empty_sound`), and
  completeness of `nonInductiveGenerate`.
- `Papers/arxiv-2307.12224/Witnesses.lean`: End-to-end concrete instantiations of both
  Section 2 proofs (`EWD-1297-5` and `qsort = isort`) inside the Phase I and Phase II
  checkers, with all theory axioms proved sound over `ℚ` and `List ℕ`.

## Correspondence with Source Paper

| Source item (`main.tex`) | Lean 4 declaration(s) (`namespace Papers.«arxiv-2307.12224»`) |
| :--- | :--- |
| §2.1 `definec less`, `notless`, `qsort` (`lst:isortqsortdefs`, L358–392) | `less`, `notless`, `qsort` (reusing Mathlib `List.orderedInsert`, `List.insertionSort`, `List.Pairwise`) |
| §2.1 `isort-ordered` (`lst:isortqsortdefs`, L405–406) | `isort_ordered` |
| §2.1 `isort-less` (`lst:isortqsortdefs`, L408–410) | `isort_less` |
| §2.1 `isort-notless` (`lst:isortqsortdefs`, L412–414) | `isort_notless` |
| §2.1 `app-less-not-less` (`lst:isortqsortdefs`, L416–420) | `app_less_notless` |
| §2.1 Induction Step (`lst:isortqsortproof`, L425–492) | `qsort_eq_isort_step` |
| §2.1 `property qsort=isort` (`lst:isortqsortconjecture`, L347–348) | `qsort_eq_isort`, `qsort_ordered`, `qsort_perm`, `qsort_eq_isort_witness` |
| §2.2 `multiply-<-fractions` & denominator guards (L603, L653–663) | `pos_mul_imp_denoms_ne_zero`, `multiply_lt_fractions` |
| §2.2 Original EWD-1297 (`lst:hpc-ewd1297`, L593–631) | `ewd_1297_1_pos`, `ewd_1297_2_pos`, `ewd_1297_pos` |
| §2.2 Guard & sharpness counterexamples (L645–663) | `ewd_1297_guard_counterexample`, `ewd_1297_opposite_sign_counterexample` |
| §2.2 `Conjecture EWD-1297-5` (`lst:ewd-1297-gen`, L673–701) | `ewd_1297_5` |
| §2.2 `Conjecture EWD-1297-6` (`lst:ewd-1297-gen`, L703–731) | `ewd_1297_6` |
| §2.2 `Conjecture EWD-1297-gen2` & ACL2s property (`lst:ewd-1297-gen-full`, `lst:ewd-1297-thm`, L739–777) | `ewd_1297_gen2`, `ewd_1297_gen2_rat`, `ewd_1297_neg_denom_witness` |
| §3 Calculational proof grammar (`fig:grm`, L831–874) | `ProofType`, `PropRel`, `CalcAtom`, `Hint`, `CalcStep`, `PropChain`, `TermChain`, `SimpleProof`, `InductiveProof`, `CalcProof` |
| §4 ACL2 theories & theory expressions (L915–961) | `TheoryName`, `TheoryExpr`, `TheoryExpr.eval`, `TheoryEnv`, `TheoryEnv.contract`, `TheoryEnv.minExecutable`, `TheoryEnv.full` |
| §4 Hint effects (`tab:hints`, L1024–1062) | `HintEffect`, `HintLookup`, `hintEffect`, `evalHints`, `hintEffect_arith_aliases`, `hintEffect_readability_empty` |
| §4 Exportation (`export(E)`, L534–537, L1081, L1148) | `splitImp`, `exportation`, `exportation_idemp`, `exportation_equiv_ipl` |
| §4 Algorithm 1 `CheckProofStep` (`alg:proof-step`, L1090–1107) | `CheckProofStep`, `checkProofStep_sound`, `checkProofStep_valid` |
| §4 Algorithm 2 `CheckNonInductiveProof` (`alg:semantics-simple-phase1`, L1128–1187) | `CheckDerivedContext`, `checkDerivedContext_sound`, `CheckNonInductiveProof`, `checkNonInductiveProof_sound_completed`, `checkNonInductiveProof_sound`, `checkNonInductiveProof_sound_no_cc`, `nontrivial_contract_completion_not_sound` |
| §4 Inductive proof obligation bijection (L1199–1205) | `CheckInductiveProof`, `checkInductiveProof_sound`, `checkInductiveProof_sound_of_scheme` |
| §4 Phase II proof-builder & `:retain-or-skip` (L1207–1267) | `GoalState`, `ProofState`, `ProofBuilderInstr`, `ProofBuilderStep`, `ProofBuilderRun`, `retainOrSkip_idempotent`, `proofBuilderStep_sound`, `proofBuilderRun_empty_sound`, `nonInductiveGenerate`, `nonInductiveGenerate_succeeds` |
| §2 + §4 End-to-end CPC instantiations | `ewd1297_5_end_to_end`, `qsort_inductive_end_to_end` |

## Formalization Notes

During formalization of Algorithm 2 (`alg:semantics-simple-phase1`, `main.tex:1128-1187` of
`arXiv:2307.12224`), two typographical discrepancies in the pseudocode were identified and
repaired with compiling counterexamples under standard Lean axioms:

1. **Contract-completion hypothesis inclusion (`main.tex:1155`, `arXiv:2307.12224`).**
   Line 1155 of `alg:semantics-simple-phase1` writes
   $\mathrm{chk}_e(\mathrm{Hyp}_C \subseteq \mathrm{Hyp}_E)$ immediately before
   $\mathrm{chk}_e(\vdash_{\mathrm{min}} \bigwedge \mathrm{Hyp}_C \equiv (\mathrm{Hyp}_E \wedge \mathrm{guards}(E)))$.
   Because contract completion adds guard hypotheses to $E$ (`main.tex:989-992`), the literal
   inclusion $\mathrm{Hyp}_C \subseteq \mathrm{Hyp}_E$ together with line 1156 forces
   $\vdash_{\mathrm{min}} \bigwedge \mathrm{Hyp}_E \Rightarrow \bigwedge \mathrm{guards}(E)$
   (`Papers.«arxiv-2307.12224».literal_contract_subset_forces_completed`), so every
   non-trivial contract completion is rejected
   (`Papers.«arxiv-2307.12224».literal_contract_subset_rejects_nontrivial`).
   The intended check is the reverse inclusion $\mathrm{Hyp}_E \subseteq \mathrm{Hyp}_C$,
   used in `Papers.«arxiv-2307.12224».CheckNonInductiveProof.contract_hyps_subset`.

2. **Final proof-step implication check (`main.tex:1184`, `arXiv:2307.12224`).**
   Line 1184 of `alg:semantics-simple-phase1` writes
   $\mathrm{chk}_e(\vdash_{\mathrm{min}} \bigwedge_{(\mathrm{lhs}, r, H, \mathrm{rhs}) \in P} \mathrm{lhs} \Rightarrow G)$,
   omitting $r\;\mathrm{rhs}$ from each conjunct. Taken literally, this check is both unsound
   for arbitrary propositional goals — accepting a single tautological step `p == p` for an
   unprovable atomic goal `p` (`Papers.«arxiv-2307.12224».literal_final_check_unsound`) —
   and incomplete for valid relational steps such as `p == q`
   (`Papers.«arxiv-2307.12224».literal_final_check_incomplete`).
   Replacing `lhs` by the step formula `lhs r rhs`
   ($\vdash_{\mathrm{min}} \bigwedge_{(\mathrm{lhs}, r, H, \mathrm{rhs}) \in P} (\mathrm{lhs}\;r\;\mathrm{rhs}) \Rightarrow G$)
   restores both soundness (`Papers.«arxiv-2307.12224».checkNonInductiveProof_sound`) and
   Phase II compilation completeness (`Papers.«arxiv-2307.12224».nonInductiveGenerate_succeeds`).
