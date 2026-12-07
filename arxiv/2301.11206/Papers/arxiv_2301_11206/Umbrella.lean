module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dafa Li, "Simplifying the axiomatization
   for the ordered affine geometry via a theorem prover", arXiv:2301.11206,
   https://arxiv.org/abs/2301.11206v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11206.Defs
public import Papers.arxiv_2301_11206.IntuitionisticLogic
public import Papers.arxiv_2301_11206.KripkeSemantics
public import Papers.arxiv_2301_11206.OrderedAffineGeometry

/-!
# Simplifying the Axiomatization for Ordered Affine Geometry via a Theorem Prover

Paper: Dafa Li, *"Simplifying the axiomatization for the ordered affine geometry via a theorem
prover"*, `arXiv:2301.11206v2` (*Journal of Geometry* 114, no. 2, paper no. 9, 2023).

## Mathematical Scope

This umbrella module re-exports the formalization of `arXiv:2301.11206v2` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem`s and all
core axiomatic derivations in `Defs.lean` proved using zero axioms in Lean's kernel:

1. **Directed-line axioms, constructive derivations, and axiom independence**
   (`Papers.arxiv_2301_11206.Defs`):
   - Built directly on `OrderedAffineGeometry.{Con, Dir, Opp, Inopp, AxiomI5, AxiomI6, AxiomI7,
     AxiomI8, IsVonPlatoDirected, comapUndir, comapRev, orientedSlopeRev}` from
     `PaperLib.Geometry.OrderedAffine.{Basic, AxiomIndependence}`.
   - Conjunctive clauses `FormulaW1`–`FormulaW4`, Dafa Li's replacement symmetry axiom `AxiomSym`,
     simplified axiom conjunction `IsSimplifiedDirectedAxioms`, constructive equivalence
     `axiomI7_iff_formulaW`, redundancy of `FormulaW1` and `FormulaW4` under `AxiomI6`,
     constructive derivations of `FormulaW2`, `FormulaW3`, and `AxiomI7` from
     `{AxiomI5, AxiomI6, AxiomSym}` (Lemmas 1–2 and Theorem 1), constructive derivations of
     `AxiomSym` from `{AxiomI5, AxiomI6, AxiomI8, FormulaW2}` and from
     `{AxiomI5, AxiomI6, AxiomI7, AxiomI8}` (Lemma 3 and Theorem 2), mutual equivalence
     `isSimplifiedDirectedAxioms_iff_isVonPlatoDirected` and
     `axiomI7_iff_axiomSym_of_axiomI5_axiomI6_axiomI8` (Theorem 3), sharpened `AxiomI8`-free
     equivalences, and finite independence models for `FormulaW2`, `AxiomSym`, `AxiomI5`, `AxiomI6`,
     and `AxiomI8`.
2. **Intuitionistic first-order signature and syntactic derivations**
   (`Papers.arxiv_2301_11206.IntuitionisticLogic`):
   - Built on Mathlib's `FirstOrder.Language` and
     `PaperLib.Logic.Intuitionistic.Predicate.{Syntax, Hilbert}` (`directedLineLang`,
     `sentenceI5`–`sentenceI8`, `sentenceConv`, `sentenceW1`–`sentenceW4`, `sentenceSym`,
     `vonPlatoSentenceSet`, `simplifiedSentenceSet`, `IntFOEquivTheory`).
   - Syntactic intuitionistic derivations `provable_sentenceConv_biimp_sentenceI7`,
     `provable_sentenceI7_biimp_conj_w`, `provable_w1_of_i6`, `provable_w4_of_i6`,
     `provable_lemma1`, `provable_lemma2`, `provable_theorem1`, `provable_lemma3`,
     `provable_theorem2`, `equivTheory_simplified_vonPlato`, and `provable_theorem3_biimp`.
3. **Single-world and multi-world Kripke semantics**
   (`Papers.arxiv_2301_11206.KripkeSemantics`):
   - Built on `PaperLib.Logic.Intuitionistic.Predicate.Kripke`: single-world semantic bridges
     (`singleWorldKripke`, `forall_mem_vonPlatoSentenceSet_validInKripke_singleWorld_iff`,
     `forall_mem_simplifiedSentenceSet_validInKripke_singleWorld_iff`), two-world constant-domain
     Kripke countermodel `undirEMCounterCarrier` refuting intuitionistic provability of direction
     excluded middle `∀ l m, Undir(l, m) ∨ ¬ Undir(l, m)`, and syntactic consistency
     `not_provable_simplified_bot` and `not_provable_vonPlato_bot`.
4. **Geometric realization on directed affine lines and planar convergence**
   (`Papers.arxiv_2301_11206.OrderedAffineGeometry`):
   - Built on `Module.Ray` and `OrderedAffineGeometry.DirectedAffineLine` from
     `PaperLib.Geometry.OrderedAffine.PlaneModel`: module-ray models, directed affine line
     axioms (`axiomSym_directedAffineLine`, `isSimplifiedDirectedAxioms_directedAffineLine`),
     von Plato's geometric constructions (`parLine`, `joinLine`, `interPt`), dimensional
     recalls, and concrete Euclidean plane witnesses (`isSimplifiedDirectedAxioms_euclideanPlane`,
     `interPt_xAxisLine_yAxisLine`, `euclideanPlane_simplified_and_convergence`).
5. **Cross-module semantic non-vacuity bridge** (below):
   - `not_provable_simplified_forall_not_con`.

## Source correspondence

- `main.tex` (`arXiv:2301.11206v2`):
  - Section 1 (von Plato's primitives `Undir`, `ln`, `pt`, `par`, `rev`):
    `Papers.arxiv_2301_11206.OrderedAffineGeometry`
  - Section 2, eqs. (1)–(9) (`\label{I-6}`,
    `\label{W-1}`–`\label{W-4}`): `Papers.arxiv_2301_11206.Defs`,
    `Papers.arxiv_2301_11206.IntuitionisticLogic`, and
    `Papers.arxiv_2301_11206.KripkeSemantics`
  - Section 3, eq. (10), Lemmas 1–3, and Theorems 1–3:
    `Papers.arxiv_2301_11206.Defs`, `Papers.arxiv_2301_11206.IntuitionisticLogic`, and
    `Papers.arxiv_2301_11206.KripkeSemantics`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11206

open FirstOrder FirstOrder.Language PaperLib.OrderedAffineGeometry

/-- Non-vacuity of line convergence in `IntBoundedFormula.Provable`: Dafa Li's simplified axiom
set `simplifiedSentenceSet` does not derive universal non-convergence `∀ l m, ¬ Con(l, m)`,
witnessed geometrically by orthogonal directed lines in the Euclidean plane `ℝ²`. -/
theorem not_provable_simplified_forall_not_con :
    ¬ IntBoundedFormula.Provable simplifiedSentenceSet
      (((conFormula (Term.var (.inr 0)) (Term.var (.inr 1))).neg).all.all :
        directedLineLang.IntSentence) := by
  intro hProv
  have : Nonempty
      (DirectedAffineLine ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :=
    ⟨xAxisLine⟩
  have hValid := hProv.validInKripke
    ((forall_mem_simplifiedSentenceSet_validInKripke_singleWorld_iff
      (DirectedAffineLine.Undir (k := ℝ) (V := EuclideanSpace ℝ (Fin 2))
        (P := EuclideanSpace ℝ (Fin 2)))
      DirectedAffineLine.rev).mpr isSimplifiedDirectedAxioms_euclideanPlane)
  rw [singleWorldKripke_def, IntKripkeCarrier.validInKripke_iff] at hValid
  simp only [conFormula_def, undirFormula_def, revTerm_def, IntKripkeCarrier.forces_all,
    IntKripkeCarrier.forces_neg, IntKripkeCarrier.forces_and, IntKripkeCarrier.forces_rel]
    at hValid
  exact hValid () Empty.elim Fin.elim0 (le_refl _) xAxisLine (le_refl _) yAxisLine (le_refl _)
    (con_iff.mp con_xAxisLine_yAxisLine)

end Papers.arxiv_2301_11206
