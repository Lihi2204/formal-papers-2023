# Simplifying the Axiomatization for Ordered Affine Geometry via a Theorem Prover

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dafa Li, *"Simplifying the axiomatization for the ordered affine geometry
via a theorem prover"*, `arXiv:2301.11206v2` (*Journal of Geometry* 114, no. 2, paper no. 9, 2023).

## Source & Attribution

- **Title**: *Simplifying the axiomatization for the ordered affine geometry via a theorem prover*
- **Author(s)**: Dafa Li
- **Copyright**: Copyright © 2023 Dafa Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.11206 (`arXiv:2301.11206v2`); J. of Geometry 114, no. 2, paper no. 9 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

Every definition, decomposition, lemma, and theorem in `arXiv:2301.11206v2` is formalized under
standard Lean axioms, with all core axiomatic derivations in `Defs.lean` proved using zero axioms
in Lean's kernel:

- **Direct constructive derivations and independence models (`Defs.lean`)**: Built directly on the
  canonical directed-line definitions and predicates `OrderedAffineGeometry.{Con, Dir, Opp, Inopp,
  AxiomI5, AxiomI6, AxiomI7, AxiomI8, IsVonPlatoDirected, comapUndir, comapRev, orientedSlopeRev}`
  from `PaperLib.Geometry.OrderedAffine.{Basic, AxiomIndependence}`. Formalizes the four
  conjunctive clauses `FormulaW1`–`FormulaW4` of `AxiomI7`, Dafa Li's replacement symmetry axiom
  `AxiomSym`, the simplified axiom system `IsSimplifiedDirectedAxioms`, Lemmas 1–3, Theorems 1–3,
  sharpened `AxiomI8`-free derivations, convergence symmetry and reversal invariance, equivalence
  transfer, and finite independence models separating `FormulaW2`, `AxiomSym`, `AxiomI5`,
  `AxiomI6`, and `AxiomI8`.
- **Intuitionistic first-order signature and syntactic Hilbert derivations (`IntuitionisticLogic.lean`)**:
  Built on Mathlib's `FirstOrder.Language` and
  `PaperLib.Logic.Intuitionistic.Predicate.{Syntax, Hilbert}` (`directedLineLang`,
  `sentenceI5`–`sentenceI8`, `sentenceConv`, `sentenceW1`–`sentenceW4`, `sentenceSym`,
  `vonPlatoSentenceSet`, `simplifiedSentenceSet`, `IntFOEquivTheory`). Formalizes constructive
  intuitionistic Hilbert derivations `IntBoundedFormula.Provable` for every decomposition, lemma,
  and theorem in the paper (`provable_lemma1`, `provable_lemma2`, `provable_theorem1`,
  `provable_lemma3`, `provable_theorem2`, `equivTheory_simplified_vonPlato`,
  `provable_theorem3_biimp`).
- **Single-world and multi-world Kripke semantics (`KripkeSemantics.lean`)**: Built on
  `PaperLib.Logic.Intuitionistic.Predicate.Kripke` (`IntKripkeCarrier`, `IsIntKripke`,
  `IsConstantDomain`). Establishes single-world semantic equivalence bridges (`singleWorldKripke`,
  `forall_mem_vonPlatoSentenceSet_validInKripke_singleWorld_iff`,
  `forall_mem_simplifiedSentenceSet_validInKripke_singleWorld_iff`), constructs a two-world
  constant-domain Kripke countermodel `undirEMCounterCarrier` showing that direction excluded
  middle `∀ l m, Undir(l, m) ∨ ¬ Undir(l, m)` is not intuitionistically derivable, and proves
  syntactic consistency (`not_provable_simplified_bot`, `not_provable_vonPlato_bot`).
- **Geometric realization on directed affine lines (`OrderedAffineGeometry.lean`)**: Built on
  Mathlib's `Module.Ray` and `AffineSubspace` via the canonical oriented affine line carrier
  `OrderedAffineGeometry.DirectedAffineLine` from `PaperLib.Geometry.OrderedAffine.PlaneModel`.
  Verifies `IsSimplifiedDirectedAxioms` on module rays and directed affine lines, realizes von
  Plato's geometric constructions (`parLine`, `joinLine`, `interPt`), recalls planar convergence
  and dimension-1/dimension-3 boundary results, and instantiates concrete Euclidean plane
  witnesses (`isSimplifiedDirectedAxioms_euclideanPlane`, `interPt_xAxisLine_yAxisLine`,
  `euclideanPlane_simplified_and_convergence`).

## Module Structure & Paper Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Von Plato's primitives (`Undir`, `rev`, `par`, `ln`, `pt`) | `Papers/arxiv_2301_11206/OrderedAffineGeometry.lean` | `DirectedAffineLine.Undir`, `DirectedAffineLine.rev`, `parLine`, `joinLine`, `interPt` |
| Section 2, Eqs. (1)–(4): Axioms I.5–I.8 | `Papers/arxiv_2301_11206/Defs.lean`, `Papers/arxiv_2301_11206/IntuitionisticLogic.lean` | `AxiomI5`–`AxiomI8`, `IsVonPlatoDirected`, `axiomI6_iff_forall₃`, `sentenceI5`–`sentenceI8`, `vonPlatoSentenceSet` |
| Section 2, Eq. (5): Convergence `Con(l, m)` | `Papers/arxiv_2301_11206/Defs.lean`, `Papers/arxiv_2301_11206/IntuitionisticLogic.lean`, `Papers/arxiv_2301_11206/OrderedAffineGeometry.lean` | `Con`, `axiomI7_iff_forall_con`, `conFormula`, `sentenceConv`, `provable_sentenceConv_biimp_sentenceI7`, `con_directedAffineLine_iff_existsUnique_mem_recall` |
| Section 2, Eqs. (6)–(9) (`\label{W-1}`–`\label{W-4}`): Decomposition `w1`–`w4` | `Papers/arxiv_2301_11206/Defs.lean`, `Papers/arxiv_2301_11206/IntuitionisticLogic.lean` | `FormulaW1`–`FormulaW4`, `axiomI7_iff_formulaW`, `sentenceW1`–`sentenceW4`, `provable_sentenceI7_biimp_conj_w` |
| Section 3, Eq. (10): Symmetry axiom `SYM` | `Papers/arxiv_2301_11206/Defs.lean`, `Papers/arxiv_2301_11206/IntuitionisticLogic.lean` | `AxiomSym`, `IsSimplifiedDirectedAxioms`, `sentenceSym`, `simplifiedSentenceSet` |
| Section 3.1: Redundancy of `w1` and `w4` under `I.6` | `Papers/arxiv_2301_11206/Defs.lean`, `Papers/arxiv_2301_11206/IntuitionisticLogic.lean` | `formulaW1_of_axiomI6`, `formulaW4_of_axiomI6`, `provable_w1_of_i6`, `provable_w4_of_i6` |
| Section 3.1.1, Lemma 1: `I.5, I.6, SYM` constructively imply `w2` | `Papers/arxiv_2301_11206/Defs.lean`, `Papers/arxiv_2301_11206/IntuitionisticLogic.lean` | `formulaW2_of_axiomI5_axiomI6_axiomSym`, `provable_lemma1` |
| Section 3.1.2, Lemma 2: `I.5, I.6, SYM` constructively imply `w3` | `Papers/arxiv_2301_11206/Defs.lean`, `Papers/arxiv_2301_11206/IntuitionisticLogic.lean` | `formulaW3_of_axiomI5_axiomI6_axiomSym`, `provable_lemma2` |
| Section 3.1, Theorem 1: `I.5, I.6, SYM` constructively imply `I.7` | `Papers/arxiv_2301_11206/Defs.lean`, `Papers/arxiv_2301_11206/IntuitionisticLogic.lean` | `axiomI7_of_axiomI5_axiomI6_axiomSym`, `provable_theorem1` |
| Section 3.2, Lemma 3: `I.5, I.6, I.8, w2` constructively imply `SYM` | `Papers/arxiv_2301_11206/Defs.lean`, `Papers/arxiv_2301_11206/IntuitionisticLogic.lean` | `axiomSym_of_axiomI5_axiomI6_axiomI8_formulaW2`, `provable_lemma3` |
| Section 3.2, Theorem 2: `I.5–I.8` constructively imply `SYM` | `Papers/arxiv_2301_11206/Defs.lean`, `Papers/arxiv_2301_11206/IntuitionisticLogic.lean` | `axiomSym_of_axiomI5_axiomI6_axiomI7_axiomI8`, `provable_theorem2` |
| Section 3.2, Theorem 3: Constructive equivalence of `{I.5, I.6, I.8, SYM}` and `{I.5–I.8}` | `Papers/arxiv_2301_11206/Defs.lean`, `Papers/arxiv_2301_11206/IntuitionisticLogic.lean`, `Papers/arxiv_2301_11206/KripkeSemantics.lean` | `isSimplifiedDirectedAxioms_iff_isVonPlatoDirected`, `axiomI7_iff_axiomSym_of_axiomI5_axiomI6_axiomI8`, `equivTheory_simplified_vonPlato`, `provable_theorem3_biimp` |
| Kripke non-classicality, consistency, and non-vacuity bridges | `Papers/arxiv_2301_11206/KripkeSemantics.lean`, `Papers/arxiv_2301_11206.lean` | `undirEMCounterCarrier`, `not_provable_simplified_sentenceUndirExcludedMiddle`, `not_provable_simplified_bot`, `not_provable_vonPlato_bot`, `not_provable_simplified_forall_not_con` |
