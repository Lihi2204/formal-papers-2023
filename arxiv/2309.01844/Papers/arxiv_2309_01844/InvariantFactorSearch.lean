module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Layth Al-Hellawi, Rachael Alvir, Barbara F.
   Csima, Xinyue Xie, "Effectiveness of Walker's Cancellation Theorem", arXiv:2309.01844,
   https://arxiv.org/abs/2309.01844. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01844.InvariantDecomposition
import all Papers.arxiv_2309_01844.NumberedGroups
import PaperLib.Computability.TuringDegree.Enumeration.Basic
import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import TauCeti.Computability.RecursiveIn

/-!
# $\mathbf{0}'$-Computable Invariant-Factor Decomposition (Lemma 2.5)

Complete $\mathbf{0}'$-computable invariant-factor decomposition for finitely generated computable
abelian groups and subgroups of known rank, formalizing Lemma 2.5
of Layth Al-Hellawi, Rachael Alvir, Barbara F. Csima, and Xinyue Xie, *"Effectiveness of Walker's
Cancellation Theorem"* (`arXiv:2309.01844`, `Draft2.tex`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_01844.DetObstruction`,
  `Papers.arxiv_2309_01844.IsValidFreeTuple`: $\Sigma^0_1$ determinant obstruction and
  $\mathbf{0}'$-testable validity predicate for candidate torsion-free basis tuples
  `free : List ℕ` modulo finite torsion `T` and torsion generators `af`.
- `Papers.arxiv_2309_01844.findFreeGenerators`,
  `Papers.arxiv_2309_01844.recursiveIn_zeroJump_findFreeGenerators`,
  `Papers.arxiv_2309_01844.findFreeGenerators_spec`: $\mathbf{0}'$-recursive selector for
  infinite-order generators complementing the torsion decomposition.
- `Papers.arxiv_2309_01844.invariantFactorGenerators`,
  `Papers.arxiv_2309_01844.recursiveIn_zeroJump_invariantFactorGenerators`: full
  $\mathbf{0}'$-recursive invariant-factor generator search `(e, a, r) ↦ (af, qs, free)`.
- `Papers.arxiv_2309_01844.cyclic_decomposition_of_compSubgroup`,
  `Papers.arxiv_2309_01844.cyclic_decomposition_of_compGroup`: Lemma 2.5 for computable
  finitely generated abelian subgroups and groups of known rank.

## Source correspondence

- Lemma 2.5, Claim 2.5.1, and full $\mathbf{0}'$-computable
  invariant-factor decomposition: `Draft2.tex`, lines 303–406
  (`arXiv:2309.01844`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_01844

open Encodable Denumerable
open scoped DirectSum Matrix

/-! ### $\Sigma^0_1$ determinant obstruction and $\mathbf{0}'$-computable free generators -/

/-- Concatenate the `i`-th length-`k` block `(M.drop (i * k)).take k` of `M` with the `i`-th
length-`r` block `(N.drop (i * r)).take r` of `N`, yielding the `i`-th row when `M` and `N`
encode row-major integer matrices of widths `k` and `r`. -/
def sliceCoeffs (M : List ℤ) (N : List ℤ) (k r i : ℕ) : List ℤ :=
  (M.drop (i * k)).take k ++ (N.drop (i * r)).take r

theorem sliceCoeffs_def (M : List ℤ) (N : List ℤ) (k r i : ℕ) :
    sliceCoeffs M N k r i = (M.drop (i * k)).take k ++ (N.drop (i * r)).take r := by rfl

private theorem computable_sliceCoeffs :
    Computable (fun p : (List ℤ × List ℤ) × (ℕ × ℕ) × ℕ ↦
      sliceCoeffs p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) := by
  let mc : (List ℤ × List ℤ) × (ℕ × ℕ) × ℕ → List ℤ := fun p ↦ p.1.1
  let nc : (List ℤ × List ℤ) × (ℕ × ℕ) × ℕ → List ℤ := fun p ↦ p.1.2
  let kc : (List ℤ × List ℤ) × (ℕ × ℕ) × ℕ → ℕ := fun p ↦ p.2.1.1
  let rc : (List ℤ × List ℤ) × (ℕ × ℕ) × ℕ → ℕ := fun p ↦ p.2.1.2
  let ic : (List ℤ × List ℤ) × (ℕ × ℕ) × ℕ → ℕ := fun p ↦ p.2.2
  have hmc : Computable mc := Computable.fst.comp Computable.fst
  have hnc : Computable nc := Computable.snd.comp Computable.fst
  have hkc : Computable kc := Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hrc : Computable rc := Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hic : Computable ic := Computable.snd.comp Computable.snd
  have hM : Computable (fun p ↦ (mc p).drop (ic p * kc p) |>.take (kc p)) :=
    Primrec.list_take.to_comp.comp hkc
      (Primrec.list_drop.to_comp.comp (Primrec.nat_mul.to_comp.comp hic hkc) hmc)
  have hN : Computable (fun p ↦ (nc p).drop (ic p * rc p) |>.take (rc p)) :=
    Primrec.list_take.to_comp.comp hrc
      (Primrec.list_drop.to_comp.comp (Primrec.nat_mul.to_comp.comp hic hrc) hnc)
  exact (Computable.list_append.comp hM hN).of_eq fun _ ↦ rfl

/-- The $\Sigma^0_1$ determinant-obstruction witness predicate for free generator tuples
`free : List ℕ` relative to `(e, a, r, T, af)` (`Draft2.tex` lines 400–404). -/
def DetObstruction (p : ℕ × ℕ × ℕ × List ℕ × List ℕ) (free : List ℕ) : Prop :=
  let e := p.1
  let a := p.2.1
  let r := p.2.2.1
  let T := p.2.2.2.1
  let af := p.2.2.2.2
  ∃ w : List ℕ × List ℤ × List ℤ,
    w.1.length = r ∧ w.2.1.length = r * af.length ∧ w.2.2.length = r * r ∧
      (∀ x ∈ w.1, x ∈ compSet a ∧ x ∉ T) ∧
      (detList r w.2.2 ≠ 1 ∧ detList r w.2.2 ≠ -1) ∧
      ∀ i ∈ List.range r,
        ∃ fi ∈ free[i]?, fi ∈ evalGroupLinComb e (sliceCoeffs w.2.1 w.2.2 af.length r i)
          (af ++ w.1)

theorem detObstruction_def (p : ℕ × ℕ × ℕ × List ℕ × List ℕ) (free : List ℕ) :
    DetObstruction p free =
      (∃ w : List ℕ × List ℤ × List ℤ,
        w.1.length = p.2.2.1 ∧ w.2.1.length = p.2.2.1 * p.2.2.2.2.length ∧
          w.2.2.length = p.2.2.1 * p.2.2.1 ∧
          (∀ x ∈ w.1, x ∈ compSet p.2.1 ∧ x ∉ p.2.2.2.1) ∧
          (detList p.2.2.1 w.2.2 ≠ 1 ∧ detList p.2.2.1 w.2.2 ≠ -1) ∧
          ∀ i ∈ List.range p.2.2.1,
            ∃ fi ∈ free[i]?,
              fi ∈ evalGroupLinComb p.1 (sliceCoeffs w.2.1 w.2.2 p.2.2.2.2.length p.2.2.1 i)
                (p.2.2.2.2 ++ w.1)) := by rfl

/-- $\mathbf{0}'$-testable validity predicate for candidate infinite-order basis tuples `free`
relative to `(e, a, r, T, af)`. -/
def IsValidFreeTuple (p : ℕ × ℕ × ℕ × List ℕ × List ℕ) (free : List ℕ) : Prop :=
  free.length = p.2.2.1 ∧ (∀ x ∈ free, x ∈ compSet p.2.1 ∧ x ∉ p.2.2.2.1) ∧
    ¬ DetObstruction p free

theorem isValidFreeTuple_def (p : ℕ × ℕ × ℕ × List ℕ × List ℕ) (free : List ℕ) :
    IsValidFreeTuple p free =
      (free.length = p.2.2.1 ∧ (∀ x ∈ free, x ∈ compSet p.2.1 ∧ x ∉ p.2.2.2.1) ∧
        ¬ DetObstruction p free) := by rfl

private abbrev FreeCtx := (ℕ × ℕ × ℕ × List ℕ × List ℕ) × List ℕ
private abbrev FreeWitCtx := FreeCtx × (List ℕ × List ℤ × List ℤ)

private def fcE (q : FreeCtx) : ℕ := q.1.1
private def fcA (q : FreeCtx) : ℕ := q.1.2.1
private def fcR (q : FreeCtx) : ℕ := q.1.2.2.1
private def fcT (q : FreeCtx) : List ℕ := q.1.2.2.2.1
private def fcAf (q : FreeCtx) : List ℕ := q.1.2.2.2.2
private def fcFree (q : FreeCtx) : List ℕ := q.2

private theorem primrec_fcE : Primrec fcE := Primrec.fst.comp Primrec.fst
private theorem primrec_fcA : Primrec fcA :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
private theorem primrec_fcR : Primrec fcR :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
private theorem primrec_fcT : Primrec fcT :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
private theorem primrec_fcAf : Primrec fcAf :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
private theorem primrec_fcFree : Primrec fcFree := Primrec.snd

private theorem rePred_det_lens :
    REPred (fun q : FreeWitCtx ↦
      q.2.1.length = fcR q.1 ∧
      q.2.2.1.length = fcR q.1 * (fcAf q.1).length ∧
      q.2.2.2.length = fcR q.1 * fcR q.1) := by
  have hr : Primrec (fun q : FreeWitCtx ↦ fcR q.1) := primrec_fcR.comp Primrec.fst
  have kaf : Primrec (fun q : FreeWitCtx ↦ (fcAf q.1).length) :=
    Primrec.list_length.comp (primrec_fcAf.comp Primrec.fst)
  have h1 : REPred (fun q : FreeWitCtx ↦ q.2.1.length = fcR q.1) :=
    (Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      hr).computablePred.to_re
  have h2 : REPred (fun q : FreeWitCtx ↦ q.2.2.1.length = fcR q.1 * (fcAf q.1).length) :=
    (Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp hr kaf)).computablePred.to_re
  have h3 : REPred (fun q : FreeWitCtx ↦ q.2.2.2.length = fcR q.1 * fcR q.1) :=
    (Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp hr hr)).computablePred.to_re
  exact h1.and (h2.and h3)

private theorem rePred_det_tilde_mem_elem :
    REPred (fun r : ((ℕ × List ℕ) × List ℕ) × ℕ ↦ r.2 ∈ compSet r.1.1.1 ∧ r.2 ∉ r.1.1.2) := by
  have ha : REPred (fun r : ((ℕ × List ℕ) × List ℕ) × ℕ ↦ r.2 ∈ compSet r.1.1.1) :=
    (rePred_preimage rePred_mem_compSet
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)).of_eq
      fun _ ↦ Iff.rfl
  have hnT : REPred (fun r : ((ℕ × List ℕ) × List ℕ) × ℕ ↦ r.2 ∉ r.1.1.2) :=
    (primrecPred_mem_list_nat.comp
      (Primrec.snd.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).not.computablePred.to_re
  exact ha.and hnT

private theorem rePred_det_tilde_mem_list :
    REPred (fun p : (ℕ × List ℕ) × List ℕ ↦ ∀ x ∈ p.2, x ∈ compSet p.1.1 ∧ x ∉ p.1.2) :=
  (PaperLib.REPred.forall_mem_list Computable.snd rePred_det_tilde_mem_elem).of_eq fun _ ↦ Iff.rfl

private theorem rePred_det_tilde_mem :
    REPred (fun q : FreeWitCtx ↦ ∀ x ∈ q.2.1, x ∈ compSet (fcA q.1) ∧ x ∉ fcT q.1) :=
  (rePred_preimage rePred_det_tilde_mem_list
    (((primrec_fcA.comp Primrec.fst).pair (primrec_fcT.comp Primrec.fst)).pair
      (Primrec.fst.comp Primrec.snd)).to_comp).of_eq fun _ ↦ Iff.rfl

private theorem rePred_det_neq_pair :
    REPred (fun p : ℕ × List ℤ ↦ detList p.1 p.2 ≠ 1 ∧ detList p.1 p.2 ≠ -1) := by
  have h1b : Computable (fun p : ℕ × List ℤ ↦ !(detList p.1 p.2 == 1)) :=
    Primrec.not.to_comp.comp
      (Primrec.beq.to_comp.comp computable₂_detList (Computable.const (1 : ℤ)))
  have h2b : Computable (fun p : ℕ × List ℤ ↦ !(detList p.1 p.2 == -1)) :=
    Primrec.not.to_comp.comp
      (Primrec.beq.to_comp.comp computable₂_detList (Computable.const (-1 : ℤ)))
  have hb : ComputablePred (fun p : ℕ × List ℤ ↦
      (!(detList p.1 p.2 == 1) && !(detList p.1 p.2 == -1)) = true) :=
    (Primrec.and.to_comp.comp h1b h2b).computablePred
  exact hb.to_re.of_eq fun p ↦ by simp

private theorem rePred_det_neq :
    REPred (fun q : FreeWitCtx ↦
      detList (fcR q.1) q.2.2.2 ≠ 1 ∧ detList (fcR q.1) q.2.2.2 ≠ -1) := by
  let proj : FreeWitCtx → ℕ × List ℤ := fun q ↦ (fcR q.1, q.2.2.2)
  have hproj : Computable proj :=
    (primrec_fcR.comp Primrec.fst).to_comp.pair
      (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact (rePred_preimage rePred_det_neq_pair hproj).of_eq fun _ ↦ Iff.rfl

private abbrev DetRowCtx :=
  (ℕ × List ℕ × List ℕ × List ℤ × List ℤ × List ℕ) × ℕ

private def drE (w : DetRowCtx × ℕ) : ℕ := w.1.1.1
private def drFree (w : DetRowCtx × ℕ) : List ℕ := w.1.1.2.1
private def drAf (w : DetRowCtx × ℕ) : List ℕ := w.1.1.2.2.1
private def drM (w : DetRowCtx × ℕ) : List ℤ := w.1.1.2.2.2.1
private def drN (w : DetRowCtx × ℕ) : List ℤ := w.1.1.2.2.2.2.1
private def drAT (w : DetRowCtx × ℕ) : List ℕ := w.1.1.2.2.2.2.2
private def drR (w : DetRowCtx × ℕ) : ℕ := w.1.2

private theorem primrec_drE : Primrec drE := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
private theorem primrec_drFree : Primrec drFree :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
private theorem primrec_drAf : Primrec drAf :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
private theorem primrec_drM : Primrec drM :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.fst.comp Primrec.fst))))
private theorem primrec_drN : Primrec drN :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.fst.comp Primrec.fst)))))
private theorem primrec_drAT : Primrec drAT :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.fst.comp Primrec.fst)))))
private theorem primrec_drR : Primrec drR := Primrec.snd.comp Primrec.fst

private theorem rePred_det_row_step :
    REPred (fun r : (List ℕ × (ℕ × List ℤ × List ℕ)) × ℕ ↦
      ∃ fi ∈ r.1.1[r.2]?, fi ∈ evalGroupLinComb r.1.2.1 r.1.2.2.1 r.1.2.2.2) := by
  have hlist : Computable (fun r : (List ℕ × (ℕ × List ℤ × List ℕ)) × ℕ ↦ r.1.1[r.2]?.toList) :=
    Primrec.optionToList.to_comp.comp
      (Computable.list_getElem?.comp (Computable.fst.comp Computable.fst) Computable.snd)
  have hcomb : REPred (fun w : ((List ℕ × (ℕ × List ℤ × List ℕ)) × ℕ) × ℕ ↦
      w.2 ∈ evalGroupLinComb w.1.1.2.1 w.1.1.2.2.1 w.1.1.2.2.2) :=
    (rePred_preimage rePred_mem_evalGroupLinComb
      ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)).of_eq
      fun _ ↦ Iff.rfl
  exact (PaperLib.REPred.exists_mem_list hlist hcomb).of_eq fun _ ↦ by simp [Option.mem_toList]

private def sliceCoeffsDr (r : DetRowCtx × ℕ) : List ℤ :=
  sliceCoeffs (drM r) (drN r) (drAf r).length (drR r) r.2

private theorem computable_sliceCoeffsDr : Computable sliceCoeffsDr := by
  have h1 : Computable (fun r : DetRowCtx × ℕ ↦ (drM r, drN r)) :=
    (primrec_drM.pair primrec_drN).to_comp
  have h2 : Computable (fun r : DetRowCtx × ℕ ↦ (((drAf r).length, drR r), r.2)) :=
    (((Primrec.list_length.comp primrec_drAf).pair primrec_drR).to_comp).pair Computable.snd
  exact (computable_sliceCoeffs.comp (h1.pair h2)).of_eq fun _ ↦ rfl

private theorem rePred_det_row_flat :
    REPred (fun r : DetRowCtx × ℕ ↦
      ∃ fi ∈ r.1.1.2.1[r.2]?, fi ∈ evalGroupLinComb r.1.1.1
        (sliceCoeffs r.1.1.2.2.2.1 r.1.1.2.2.2.2.1 r.1.1.2.2.1.length r.1.2
          r.2)
        (r.1.1.2.2.1 ++ r.1.1.2.2.2.2.2)) := by
  have hgs : Computable (fun r : DetRowCtx × ℕ ↦ drAf r ++ drAT r) :=
    (Primrec.list_append.comp primrec_drAf primrec_drAT).to_comp
  have hf : Computable (fun r : DetRowCtx × ℕ ↦
      ((drFree r, (drE r, sliceCoeffsDr r, drAf r ++ drAT r)), r.2)) :=
    (primrec_drFree.to_comp.pair
      (primrec_drE.to_comp.pair (computable_sliceCoeffsDr.pair hgs))).pair Computable.snd
  exact (rePred_preimage rePred_det_row_step hf).of_eq fun _ ↦ Iff.rfl

private theorem rePred_det_rows_flat :
    REPred (fun q : DetRowCtx ↦ ∀ i ∈ List.range q.2,
      ∃ fi ∈ q.1.2.1[i]?, fi ∈ evalGroupLinComb q.1.1
        (sliceCoeffs q.1.2.2.2.1 q.1.2.2.2.2.1 q.1.2.2.1.length q.2 i)
        (q.1.2.2.1 ++ q.1.2.2.2.2.2)) :=
  PaperLib.REPred.forall_mem_list (Primrec.list_range.comp Primrec.snd).to_comp rePred_det_row_flat

private theorem rePred_det_rows :
    REPred (fun q : FreeWitCtx ↦ ∀ i ∈ List.range (fcR q.1),
      ∃ fi ∈ (fcFree q.1)[i]?, fi ∈ evalGroupLinComb (fcE q.1)
        (sliceCoeffs q.2.2.1 q.2.2.2 (fcAf q.1).length (fcR q.1) i)
        (fcAf q.1 ++ q.2.1)) := by
  let pack : FreeWitCtx → DetRowCtx := fun q ↦
    ((fcE q.1, fcFree q.1, fcAf q.1, q.2.2.1, q.2.2.2, q.2.1), fcR q.1)
  have hpack : Primrec pack :=
    ((primrec_fcE.comp Primrec.fst).pair
      ((primrec_fcFree.comp Primrec.fst).pair
        ((primrec_fcAf.comp Primrec.fst).pair
          ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
            ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
              (Primrec.fst.comp Primrec.snd)))))).pair (primrec_fcR.comp Primrec.fst)
  exact (rePred_preimage rePred_det_rows_flat hpack.to_comp).of_eq fun _ ↦ Iff.rfl

private theorem rePred_detObstruction :
    REPred (fun q : FreeCtx ↦ DetObstruction q.1 q.2) := by
  have hpred : REPred (fun q : FreeWitCtx ↦
      (q.2.1.length = fcR q.1 ∧
       q.2.2.1.length = fcR q.1 * (fcAf q.1).length ∧
       q.2.2.2.length = fcR q.1 * fcR q.1) ∧
      (∀ x ∈ q.2.1, x ∈ compSet (fcA q.1) ∧ x ∉ fcT q.1) ∧
      (detList (fcR q.1) q.2.2.2 ≠ 1 ∧ detList (fcR q.1) q.2.2.2 ≠ -1) ∧
      (∀ i ∈ List.range (fcR q.1),
        ∃ fi ∈ (fcFree q.1)[i]?, fi ∈ evalGroupLinComb (fcE q.1)
          (sliceCoeffs q.2.2.1 q.2.2.2 (fcAf q.1).length (fcR q.1) i)
          (fcAf q.1 ++ q.2.1))) :=
    rePred_det_lens.and (rePred_det_tilde_mem.and (rePred_det_neq.and rePred_det_rows))
  refine (PaperLib.REPred.exists_primcodable hpred).of_eq fun q ↦ ?_
  simp only [detObstruction_def, fcE, fcA, fcR, fcT, fcAf, fcFree]
  constructor
  · rintro ⟨w, h1, h2, h3, h4⟩
    exact ⟨w, h1.1, h1.2.1, h1.2.2, h2, h3, h4⟩
  · rintro ⟨w, h1, h2, h3, h4, h5, h6⟩
    exact ⟨w, ⟨h1, h2, h3⟩, h4, h5, h6⟩

private theorem computablePredIn_isValidFreeTuple :
    ComputablePredIn {(∅ : Set ℕ).jump.oracle}
      (fun q : FreeCtx ↦ IsValidFreeTuple q.1 q.2) := by
  let O : Set (ℕ →. ℕ) := {(∅ : Set ℕ).jump.oracle}
  have hlen : ComputablePredIn O (fun q : FreeCtx ↦ (fcFree q).length = fcR q) :=
    computablePredIn_of_computablePred
      (Primrec.eq.comp (Primrec.list_length.comp primrec_fcFree) primrec_fcR).computablePred
  have hfree : ComputablePredIn O
      (fun q : FreeCtx ↦ ∀ x ∈ fcFree q, x ∈ compSet (fcA q) ∧ x ∉ fcT q) :=
    computablePredIn_zeroJump_of_rePred <|
      (rePred_preimage rePred_det_tilde_mem_list
        ((primrec_fcA.pair primrec_fcT).pair primrec_fcFree).to_comp).of_eq fun _ ↦ Iff.rfl
  have hndet : ComputablePredIn O (fun q : FreeCtx ↦ ¬ DetObstruction q.1 q.2) :=
    (computablePredIn_zeroJump_of_rePred rePred_detObstruction).not
  exact (hlen.and (hfree.and hndet)).of_eq fun _ ↦ Iff.rfl

private theorem exists_findFreeGenerators :
    ∃ s : (ℕ × ℕ × ℕ × List ℕ × List ℕ) →. List ℕ,
      RecursiveIn {(∅ : Set ℕ).jump.oracle} s ∧
      (∀ p, (s p).Dom ↔ ∃ free, IsValidFreeTuple p free) ∧
      ∀ p, ∀ free ∈ s p, IsValidFreeTuple p free :=
  exists_zeroJump_selector computablePredIn_isValidFreeTuple.rePredIn

/-- $\mathbf{0}'$-recursive partial selector searching for `r` infinite-order generators
completing a torsion decomposition `af` of `T` inside `compSubgroup he ha`. -/
noncomputable def findFreeGenerators :
    (ℕ × ℕ × ℕ × List ℕ × List ℕ) →. List ℕ :=
  exists_findFreeGenerators.choose

theorem recursiveIn_zeroJump_findFreeGenerators :
    RecursiveIn {(∅ : Set ℕ).jump.oracle} findFreeGenerators :=
  exists_findFreeGenerators.choose_spec.1

private theorem findFreeGenerators_dom_iff (p : ℕ × ℕ × ℕ × List ℕ × List ℕ) :
    (findFreeGenerators p).Dom ↔ ∃ free, IsValidFreeTuple p free :=
  exists_findFreeGenerators.choose_spec.2.1 p

private theorem findFreeGenerators_sound {p : ℕ × ℕ × ℕ × List ℕ × List ℕ} {free : List ℕ}
    (h : free ∈ findFreeGenerators p) : IsValidFreeTuple p free :=
  exists_findFreeGenerators.choose_spec.2.2 p free h

private theorem isOfFinAddOrder_map_addMonoidHom {A B : Type*} [AddMonoid A] [AddMonoid B]
    (f : A →+ B) {x : A} (hx : IsOfFinAddOrder x) : IsOfFinAddOrder (f x) := by
  rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp hx with ⟨n, hn, hnx⟩
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, hnx, map_zero]⟩

private theorem exists_free_basis_of_fg {A : Type*} [AddCommGroup A] [AddGroup.FG A] :
    ∃ free : Fin (Module.finrank ℤ A) → A,
      (∀ j, free j ∉ AddCommGroup.torsion A) ∧
      AddSubgroup.closure (Set.range free) ⊔ AddCommGroup.torsion A = ⊤ := by
  classical
  obtain ⟨n, ι, _, p, hp, e, ⟨eA⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := A)
  have _ : ∀ i, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  let T := ⨁ i : ι, ZMod (p i ^ e i)
  have _ : Finite T := Finite.of_equiv _ (DirectSum.addEquivProd _).symm.toEquiv
  let eqv : A ≃+ (Fin n → ℤ) × T :=
    eA.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv.prodCongr (AddEquiv.refl T))
  let πFree : A →+ (Fin n → ℤ) := (AddMonoidHom.fst _ T).comp eqv.toAddMonoidHom
  have hker : πFree.ker = AddCommGroup.torsion A := by
    ext x; rw [AddMonoidHom.mem_ker, AddCommGroup.mem_torsion]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite (eqv x).2)
        with ⟨m, hm, hmt⟩
      have hx1 : m • (eqv x).1 = 0 := by
        have h0 : (eqv x).1 = 0 := hx
        rw [h0, smul_zero]
      simpa using isOfFinAddOrder_map_addMonoidHom eqv.symm.toAddMonoidHom
        (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, Prod.ext hx1 hmt⟩)
    · rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_map_addMonoidHom πFree hx)
        with ⟨m, hm, hmx⟩
      ext j
      have h0 : m • (πFree x j) = 0 := congrFun hmx j
      rw [nsmul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Int.natCast_ne_zero.mpr hm.ne')
  have hsurj : Function.Surjective πFree := (Prod.fst_surjective (β := T)).comp eqv.surjective
  have hkerLin : LinearMap.ker πFree.toIntLinearMap = (AddCommGroup.torsion A).toIntSubmodule :=
    Submodule.ext fun x ↦ SetLike.ext_iff.mp hker x
  have hn : n = Module.finrank ℤ A := by
    have h := (LinearMap.quotKerEquivOfSurjective πFree.toIntLinearMap hsurj).finrank_eq
    rw [hkerLin, finrank_quotient_torsion_eq, Module.finrank_fin_fun] at h
    exact h.symm
  let bFin : Fin (Module.finrank ℤ A) → A := fun j ↦
    eqv.symm (Pi.single (Fin.cast hn.symm j) (1 : ℤ), 0)
  refine ⟨bFin, fun j hj ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · have hpi : πFree (bFin j) = Pi.single (Fin.cast hn.symm j) (1 : ℤ) := by
      change (eqv (eqv.symm (Pi.single (Fin.cast hn.symm j) (1 : ℤ), 0))).1 = _
      rw [eqv.apply_symm_apply]
    have h0 : πFree (bFin j) = 0 := AddMonoidHom.mem_ker.mp (hker ▸ hj)
    rw [hpi] at h0
    exact one_ne_zero (α := ℤ) (by simpa using congrFun h0 (Fin.cast hn.symm j))
  · let c : Fin (Module.finrank ℤ A) → ℤ := fun j ↦ (eqv x).1 (Fin.cast hn.symm j)
    let y : A := ∑ j, c j • bFin j
    have hy_fst : πFree y = πFree x := by
      ext m
      change (eqv (∑ j, c j • bFin j)).1 m = (eqv x).1 m
      rw [map_sum]
      simp only [Finset.sum_apply, Prod.fst_sum]
      have hterm : ∀ j : Fin (Module.finrank ℤ A),
          (eqv (c j • bFin j)).1 m =
            c j * Pi.single (M := fun _ : Fin n ↦ ℤ) (Fin.cast hn.symm j) (1 : ℤ) m := by
        intro j
        have hb : (eqv (bFin j)).1 =
            Pi.single (M := fun _ : Fin n ↦ ℤ) (Fin.cast hn.symm j) (1 : ℤ) := by
          dsimp only [bFin]; rw [eqv.apply_symm_apply]
        rw [map_zsmul, Prod.smul_fst, Pi.smul_apply, hb, zsmul_eq_mul, Int.cast_id]
      simp_rw [hterm]
      rw [Finset.sum_eq_single (Fin.cast hn m) (fun j _ hj ↦ by
        have hne : m ≠ Fin.cast hn.symm j := fun h ↦
          hj (Fin.ext (by simpa [Fin.ext_iff] using h.symm))
        rw [Pi.single_eq_of_ne hne, mul_zero])
        (fun hm ↦ by simp at hm)]
      simp [c]
    have hxt : x - y ∈ AddCommGroup.torsion A := by
      rw [← hker, AddMonoidHom.mem_ker, map_sub, hy_fst, sub_self]
    have hy_cl : y ∈ AddSubgroup.closure (Set.range bFin) :=
      AddSubgroup.sum_mem _ fun j _ ↦
        AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self j)) (c j)
    exact AddSubgroup.mem_sup.mpr ⟨y, hy_cl, x - y, hxt, by abel⟩

private theorem closure_af_eq_torsion_of_isInternal {A : Type*} [AddCommGroup A]
    {k : ℕ} {af : Fin k → A} (haf_mem : ∀ i, af i ∈ AddCommGroup.torsion A)
    (haf_int : DirectSum.IsInternal
      (fun i : Fin k ↦ (AddSubgroup.zmultiples (af i)).comap (AddCommGroup.torsion A).subtype)) :
    AddSubgroup.closure (Set.range af) = AddCommGroup.torsion A := by
  let Af := AddCommGroup.torsion A
  let SubAf : Fin k → AddSubgroup Af := fun i ↦ (AddSubgroup.zmultiples (af i)).comap Af.subtype
  refine le_antisymm ((AddSubgroup.closure_le Af).mpr ?_) fun t ht ↦ ?_
  · rintro _ ⟨i, rfl⟩; exact haf_mem i
  · obtain ⟨y, hy⟩ := haf_int.surjective ⟨t, ht⟩
    have hcoe : DirectSum.coeAddMonoidHom SubAf y = ∑ i : Fin k, (y i : Af) := by
      conv_lhs => rw [← DirectSum.sum_univ_of y, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ DirectSum.coeAddMonoidHom_of SubAf i (y i)
    have hval : (∑ i : Fin k, (y i : Af).1) = t := by
      have h1 := congrArg Af.subtype (hcoe.symm.trans hy)
      exact (map_sum Af.subtype _ Finset.univ).symm.trans h1
    rw [← hval]
    refine AddSubgroup.sum_mem _ fun i _ ↦ ?_
    rcases AddSubgroup.mem_zmultiples_iff.mp (y i).2 with ⟨m, hm⟩
    have hm' : m • af i = (y i : Af).1 := hm
    rw [← hm']
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) m

private theorem directSum_isInternal_reindex {A : Type*} [AddCommGroup A] {m n : ℕ}
    (e : Fin m ≃ Fin n) (F : Fin m → AddSubgroup A) (F' : Fin n → AddSubgroup A)
    (hFF' : ∀ i, F i = F' (e i)) (h : DirectSum.IsInternal F') : DirectSum.IsInternal F := by
  let gMap : (⨁ i, F i) →+ (⨁ j, F' j) :=
    DirectSum.toAddMonoid fun i ↦
      (DirectSum.of (fun j ↦ ↥(F' j)) (e i)).comp
        (AddMonoidHom.mk' (M := F i) (G := F' (e i))
          (fun v ↦ ⟨v.1, (hFF' i) ▸ v.2⟩) (fun _ _ ↦ rfl))
  let hMap : (⨁ j, F' j) →+ (⨁ i, F i) :=
    DirectSum.toAddMonoid fun j ↦
      (DirectSum.of (fun i ↦ ↥(F i)) (e.symm j)).comp
        (AddMonoidHom.mk' (M := F' j) (G := F (e.symm j))
          (fun v ↦ ⟨v.1, by
            have h1 := (hFF' (e.symm j)).symm
            rw [e.apply_symm_apply] at h1
            exact h1 ▸ v.2⟩) (fun _ _ ↦ rfl))
  have of_eq : ∀ {ι : Type} [DecidableEq ι] {β : ι → AddSubgroup A} {i₁ i₂ : ι} (hi : i₁ = i₂)
      (x₁ : β i₁) (x₂ : β i₂), x₁.1 = x₂.1 →
      DirectSum.of (fun k ↦ ↥(β k)) i₁ x₁ = DirectSum.of (fun k ↦ ↥(β k)) i₂ x₂ := by
    intro ι _ β i₁ i₂ hi x₁ x₂ hx
    subst hi
    congr 1
    exact Subtype.ext hx
  have hg_bij : Function.Bijective gMap := by
    refine Function.bijective_iff_has_inverse.mpr ⟨hMap, fun x ↦ ?_, fun y ↦ ?_⟩
    · induction x using DirectSum.induction_on with
      | zero => simp
      | of i v =>
        simp only [gMap, hMap, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp,
          Function.comp_apply, AddMonoidHom.mk'_apply]
        exact of_eq (e.symm_apply_apply i) _ v rfl
      | add x y hx hy => simp [map_add, hx, hy]
    · induction y using DirectSum.induction_on with
      | zero => simp
      | of j v =>
        simp only [gMap, hMap, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp,
          Function.comp_apply, AddMonoidHom.mk'_apply]
        exact of_eq (e.apply_symm_apply j) _ v rfl
      | add x y hx hy => simp [map_add, hx, hy]
  have hfac : DirectSum.coeAddMonoidHom F = (DirectSum.coeAddMonoidHom F').comp gMap := by
    apply AddMonoidHom.ext
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i v => simp [gMap, DirectSum.coeAddMonoidHom_of]
    | add x y hx hy => simp [map_add, hx, hy]
  change Function.Bijective (DirectSum.coeAddMonoidHom F)
  rw [hfac]
  exact ⟨h.injective.comp hg_bij.1, h.surjective.comp hg_bij.2⟩

private theorem directSum_isInternal_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (eqv : A ≃+ B) {n : ℕ} (F : Fin n → AddSubgroup A) (G : Fin n → AddSubgroup B)
    (hG : ∀ i, G i = (F i).map eqv.toAddMonoidHom) (h : DirectSum.IsInternal F) :
    DirectSum.IsInternal G := by
  let recMap : ∀ i, G i →+ F i := fun i ↦
    AddMonoidHom.mk' (M := G i) (G := F i)
      (fun y ↦ ⟨eqv.symm y.1, by
        let y0 : B := y.1
        have hy : y0 ∈ G i := y.2
        rw [hG i] at hy
        rcases hy with ⟨z, hz, hzy⟩
        have hxz : eqv.symm y0 = z := by rw [← hzy]; exact eqv.left_inv z
        rwa [hxz]⟩) (fun _ _ ↦ Subtype.ext (eqv.symm.map_add _ _))
  let gMap : (⨁ i, F i) →+ (⨁ i, G i) :=
    DirectSum.toAddMonoid fun i ↦
      (DirectSum.of (fun j ↦ G j) i).comp
        (AddMonoidHom.mk' (M := F i) (G := G i)
          (fun x ↦ ⟨eqv x.1, by rw [hG i]; exact ⟨x.1, x.2, rfl⟩⟩)
          (fun _ _ ↦ Subtype.ext (eqv.map_add _ _)))
  let hMap : (⨁ i, G i) →+ (⨁ i, F i) :=
    DirectSum.toAddMonoid fun i ↦ (DirectSum.of (fun j ↦ ↥(F j)) i).comp (recMap i)
  have hh_bij : Function.Bijective hMap := by
    refine Function.bijective_iff_has_inverse.mpr ⟨gMap, fun y ↦ ?_, fun x ↦ ?_⟩
    · induction y using DirectSum.induction_on with
      | zero => simp
      | of i v =>
        simp only [gMap, hMap, recMap, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp,
          Function.comp_apply, AddMonoidHom.mk'_apply]
        congr 1; exact Subtype.ext (eqv.right_inv v.1)
      | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
    · induction x using DirectSum.induction_on with
      | zero => simp
      | of i v =>
        simp only [gMap, hMap, recMap, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp,
          Function.comp_apply, AddMonoidHom.mk'_apply]
        congr 1; exact Subtype.ext (eqv.left_inv v.1)
      | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  have hfac : DirectSum.coeAddMonoidHom G =
      eqv.toAddMonoidHom.comp ((DirectSum.coeAddMonoidHom F).comp hMap) := by
    apply AddMonoidHom.ext
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i v =>
      simp only [hMap, recMap, DirectSum.coeAddMonoidHom_of, AddMonoidHom.coe_comp,
        Function.comp_apply, DirectSum.toAddMonoid_of, AddMonoidHom.mk'_apply]
      exact (eqv.right_inv v.1).symm
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  change Function.Bijective (DirectSum.coeAddMonoidHom G)
  rw [hfac]
  exact ⟨eqv.injective.comp (h.injective.comp hh_bij.1),
    eqv.surjective.comp (h.surjective.comp hh_bij.2)⟩

/-- Specification of `findFreeGenerators`: given torsion generators `af` forming an internal
direct sum of `AddCommGroup.torsion (compSubgroup he ha)` and rank `r`, `findFreeGenerators`
converges to `free : List ℕ` of length `r` yielding infinite-order elements that together with `af`
form an internal direct-sum decomposition of `compSubgroup he ha`. -/
theorem findFreeGenerators_spec {e a r : ℕ} (he : IsCompAbelianGroupIndex e)
    (ha : IsCompSubgroupIndex he a) [AddGroup.FG (compSubgroup he ha)]
    (hr : Module.finrank ℤ (compSubgroup he ha) = r) {T af : List ℕ}
    (hT_tor : ∀ x : compSubgroup he ha, x.1.val ∈ T ↔ x ∈ AddCommGroup.torsion (compSubgroup he ha))
    (haf_a : ∀ x ∈ af, x ∈ compSet a) (haf_T : ∀ x ∈ af, x ∈ T)
    (haf_int : DirectSum.IsInternal (fun i : Fin af.length ↦
      (AddSubgroup.zmultiples (compSubgroupElem he ha af[i.1])).comap
        (AddCommGroup.torsion (compSubgroup he ha)).subtype)) :
    ∃ free ∈ findFreeGenerators (e, a, r, T, af),
      free.length = r ∧
      (∀ x ∈ free, x ∈ compSet a) ∧
      (∀ (j : Fin r), ¬ IsOfFinAddOrder (compSubgroupElem he ha (free[j.1]? |>.getD 0))) ∧
      DirectSum.IsInternal (fun idx : Fin (af.length + r) ↦
        AddSubgroup.zmultiples (Fin.append
          (fun i : Fin af.length ↦ compSubgroupElem he ha af[i.1])
          (fun j : Fin r ↦ compSubgroupElem he ha (free[j.1]?.getD 0)) idx)) := by
  let A := compSubgroup he ha
  let afElt : Fin af.length → A := fun i ↦ compSubgroupElem he ha af[i.1]
  have haf_tor : ∀ i : Fin af.length, afElt i ∈ AddCommGroup.torsion A := fun i ↦
    (hT_tor (afElt i)).mp (by
      rw [compSubgroupElem_val (haf_a _ (List.getElem_mem i.2))]
      exact haf_T _ (List.getElem_mem i.2))
  have haf_gen : AddSubgroup.closure (Set.range afElt) = AddCommGroup.torsion A :=
    closure_af_eq_torsion_of_isInternal haf_tor haf_int
  obtain ⟨bFin, hb_nontor, hb_sup⟩ := exists_free_basis_of_fg (A := A)
  let free₀ : List ℕ := List.ofFn fun j : Fin r ↦ (bFin (Fin.cast hr.symm j)).1.val
  have hfree₀_len : free₀.length = r := by simp [free₀]
  have hfree₀_mem : ∀ x ∈ free₀, x ∈ compSet a ∧ x ∉ T := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    let y : A := bFin (Fin.cast hr.symm j)
    refine ⟨(mem_compSubgroup_iff y.1).mp y.2, fun hyT ↦ hb_nontor _ ((hT_tor y).mp hyT)⟩
  have hb_gen_eq : AddSubgroup.closure
      (Set.range afElt ∪ Set.range (fun j : Fin (Module.finrank ℤ A) ↦ bFin j)) = ⊤ := by
    rw [AddSubgroup.closure_union, haf_gen, sup_comm]
    exact hb_sup
  have hvalid₀ : IsValidFreeTuple (e, a, r, T, af) free₀ := by
    refine ⟨hfree₀_len, hfree₀_mem, ?_⟩
    rintro ⟨⟨aTildeList, MList, NList⟩, hlen_aT, hlen_M, hlen_N, haT_mem, hdet_ne, hrows⟩
    dsimp only at hlen_aT hlen_M hlen_N haT_mem hdet_ne hrows
    let aTildeElt : Fin (Module.finrank ℤ A) → A := fun j ↦
      compSubgroupElem he ha (aTildeList[j.1]?.getD 0)
    have haT_nontor : ∀ j : Fin (Module.finrank ℤ A), aTildeElt j ∉ AddCommGroup.torsion A := by
      intro j hj
      have hj_r : j.1 < r := hr ▸ j.2
      have hjm : j.1 < aTildeList.length := by rw [hlen_aT]; exact hj_r
      have haT_a := (haT_mem _ (List.getElem_mem hjm)).1
      have haT_nT := (haT_mem _ (List.getElem_mem hjm)).2
      have hval : (aTildeElt j).1.val = aTildeList[j.1] := by
        dsimp only [aTildeElt]
        rw [List.getElem?_eq_getElem hjm, Option.getD_some, compSubgroupElem_val haT_a]
      exact haT_nT (hval ▸ (hT_tor (aTildeElt j)).mpr hj)
    let M : Matrix (Fin (Module.finrank ℤ A)) (Fin af.length) ℤ := Matrix.of fun i s ↦
      MList.getD (i.1 * af.length + s.1) 0
    let N : Matrix (Fin (Module.finrank ℤ A)) (Fin (Module.finrank ℤ A)) ℤ := Matrix.of fun i j ↦
      NList.getD (i.1 * r + j.1) 0
    have hdetN : N.det = detList r NList := by
      let N' : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j ↦ NList.getD (i.1 * r + j.1) 0
      have hdet_eq : detList r NList = N'.det :=
        detList_eq_matrix_det N' NList fun i j ↦ rfl
      have hmat : N = Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) N' := by
        ext i j
        simp [N, N', Matrix.reindex_apply]
      rw [hdet_eq, hmat, Matrix.det_reindex_self]
    have hrow_eq : ∀ i : Fin (Module.finrank ℤ A),
        bFin i = ∑ s : Fin af.length, M i s • afElt s +
          ∑ j : Fin (Module.finrank ℤ A), N i j • aTildeElt j := by
      intro i
      have hi_lt : i.1 < r := hr ▸ i.2
      have hi_r : i.1 ∈ List.range r := List.mem_range.mpr hi_lt
      obtain ⟨fi, hfi_opt, hfi_comb⟩ := hrows i.1 hi_r
      have hi_free : i.1 < free₀.length := by rw [hfree₀_len]; exact hi_lt
      rw [List.getElem?_eq_getElem hi_free, Option.mem_def, Option.some.injEq] at hfi_opt
      have hfi_val : fi = (bFin i).1.val := by
        rw [← hfi_opt]; simp [free₀]
      have hcsM : ∀ s : Fin af.length,
          ((MList.drop (i.1 * af.length)).take af.length)[s.1]? = some (M i s) := by
        intro s
        have hs2 : i.1 * af.length + s.1 < MList.length := by
          rw [hlen_M]
          have : i.1 * af.length + s.1 < i.1 * af.length + af.length := Nat.add_lt_add_left s.2 _
          calc i.1 * af.length + s.1 < (i.1 + 1) * af.length := by rw [Nat.succ_mul]; exact this
            _ ≤ r * af.length := Nat.mul_le_mul_right _ (by omega)
        have hslen : s.1 < ((MList.drop (i.1 * af.length)).take af.length).length := by
          rw [List.length_take, List.length_drop]
          exact lt_min s.2 (Nat.le_sub_of_add_le (by
            rw [hlen_M]
            have hsle : s.1.succ ≤ af.length := s.2
            have h1 : s.1.succ + i.1 * af.length ≤ af.length + i.1 * af.length :=
              Nat.add_le_add_right hsle _
            have h2 : af.length + i.1 * af.length = (i.1 + 1) * af.length := by
              rw [Nat.add_comm, Nat.succ_mul]
            exact h1.trans (h2 ▸ Nat.mul_le_mul_right _ hi_lt)))
        rw [List.getElem?_eq_getElem hslen, List.getElem_take, List.getElem_drop]
        change some (MList[i.1 * af.length + s.1]) = some (M i s)
        congr 1
        simp only [M, Matrix.of_apply]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs2, Option.getD_some]
      have hcsN : ∀ j : Fin r,
          ((NList.drop (i.1 * r)).take r)[j.1]? =
            some (N i (Fin.cast hr.symm j)) := by
        intro j
        have hj2 : i.1 * r + j.1 < NList.length := by
          rw [hlen_N]
          have : i.1 * r + j.1 < i.1 * r + r := Nat.add_lt_add_left j.2 _
          calc i.1 * r + j.1 < (i.1 + 1) * r := by rw [Nat.succ_mul]; exact this
            _ ≤ r * r := Nat.mul_le_mul_right _ (by omega)
        have hjlen : j.1 < ((NList.drop (i.1 * r)).take r).length := by
          rw [List.length_take, List.length_drop]
          exact lt_min j.2 (Nat.le_sub_of_add_le (by
            rw [hlen_N]
            have hjle : j.1.succ ≤ r := j.2
            have h1 : j.1.succ + i.1 * r ≤ r + i.1 * r := Nat.add_le_add_right hjle _
            have h2 : r + i.1 * r = (i.1 + 1) * r := by rw [Nat.add_comm, Nat.succ_mul]
            exact h1.trans (h2 ▸ Nat.mul_le_mul_right _ hi_lt)))
        rw [List.getElem?_eq_getElem hjlen, List.getElem_take, List.getElem_drop]
        change some (NList[i.1 * r + j.1]) = some (N i (Fin.cast hr.symm j))
        congr 1
        simp only [N, Matrix.of_apply, Fin.val_cast]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]
      have hslice_eq : sliceCoeffs MList NList af.length r i.1 =
          List.ofFn (Fin.append (fun s : Fin af.length ↦ M i s)
            (fun j : Fin r ↦ N i (Fin.cast hr.symm j))) := by
        have hlenM : ((MList.drop (i.1 * af.length)).take af.length).length = af.length := by
          rw [List.length_take, List.length_drop]
          refine min_eq_left (Nat.le_sub_of_add_le ?_)
          rw [hlen_M]
          have hadd : af.length + i.1 * af.length = (i.1 + 1) * af.length := by
            rw [Nat.add_comm, Nat.succ_mul]
          rw [hadd]
          exact Nat.mul_le_mul_right _ hi_lt
        have hlenN : ((NList.drop (i.1 * r)).take r).length = r := by
          rw [List.length_take, List.length_drop]
          refine min_eq_left (Nat.le_sub_of_add_le ?_)
          rw [hlen_N]
          have hadd : r + i.1 * r = (i.1 + 1) * r := by rw [Nat.add_comm, Nat.succ_mul]
          rw [hadd]
          exact Nat.mul_le_mul_right _ hi_lt
        refine List.ext_getElem (by simp [sliceCoeffs, hlenM, hlenN]) fun k hk1 hk2 ↦ ?_
        have hk_sum : k < af.length + r := by simpa [sliceCoeffs, hlenM, hlenN] using hk1
        by_cases hka : k < af.length
        · have hk_m : k < ((MList.drop (i.1 * af.length)).take af.length).length := by omega
          have h1 : (sliceCoeffs MList NList af.length r i.1)[k]'hk1 =
              ((MList.drop (i.1 * af.length)).take af.length)[k]'hk_m :=
            List.getElem_append_left hk_m
          have hget := hcsM ⟨k, hka⟩
          rw [List.getElem?_eq_getElem hk_m, Option.some.injEq] at hget
          rw [h1, hget, List.getElem_ofFn]
          have hcast : (⟨k, hk_sum⟩ : Fin (af.length + r)) = Fin.castAdd r ⟨k, hka⟩ := rfl
          exact (congrArg (Fin.append (fun s : Fin af.length ↦ M i s)
            (fun j : Fin r ↦ N i (Fin.cast hr.symm j))) hcast).trans
            (Fin.append_left _ _ _) |>.symm
        · have hkr : k - af.length < r := by omega
          have hk_ge : ((MList.drop (i.1 * af.length)).take af.length).length ≤ k := by omega
          have hk_n : k - ((MList.drop (i.1 * af.length)).take af.length).length <
              ((NList.drop (i.1 * r)).take r).length := by omega
          have h1 : (sliceCoeffs MList NList af.length r i.1)[k]'hk1 =
              ((NList.drop (i.1 * r)).take r)[k -
                ((MList.drop (i.1 * af.length)).take af.length).length]'hk_n :=
            List.getElem_append_right hk_ge
          have hget := hcsN ⟨k - af.length, hkr⟩
          have hsub_eq :
              k - ((MList.drop (i.1 * af.length)).take af.length).length = k - af.length := by
            rw [hlenM]
          simp only [hsub_eq] at hk_n h1
          rw [List.getElem?_eq_getElem hk_n, Option.some.injEq] at hget
          rw [h1, hget, List.getElem_ofFn]
          have hcast : (⟨k, hk_sum⟩ : Fin (af.length + r)) =
              Fin.natAdd af.length ⟨k - af.length, hkr⟩ := by
            ext; simp; omega
          exact (congrArg (Fin.append (fun s : Fin af.length ↦ M i s)
            (fun j : Fin r ↦ N i (Fin.cast hr.symm j))) hcast).trans
            (Fin.append_right _ _ _) |>.symm
      have hgens_eq : af ++ aTildeList =
          List.ofFn (fun idx : Fin (af.length + r) ↦
            (Fin.append (fun s : Fin af.length ↦ (afElt s).1)
              (fun j : Fin r ↦ (aTildeElt (Fin.cast hr.symm j)).1) idx).val) := by
        refine List.ext_getElem (by simp [hlen_aT]) fun k hk1 hk2 ↦ ?_
        have hk_sum : k < af.length + r := by simpa [hlen_aT] using hk1
        by_cases hka : k < af.length
        · rw [List.getElem_append_left hka, List.getElem_ofFn]
          have hcast : (⟨k, hk_sum⟩ : Fin (af.length + r)) = Fin.castAdd r ⟨k, hka⟩ := rfl
          have happ : (Fin.append (fun s : Fin af.length ↦ (afElt s).1)
              (fun j : Fin r ↦ (aTildeElt (Fin.cast hr.symm j)).1) ⟨k, hk_sum⟩).val =
              ((afElt ⟨k, hka⟩).1).val := by
            rw [hcast, Fin.append_left]
          rw [happ, compSubgroupElem_val (haf_a _ (List.getElem_mem hka))]
        · have hkr : k - af.length < r := by omega
          have hk_aT : k - af.length < aTildeList.length := by rw [hlen_aT]; exact hkr
          rw [List.getElem_append_right (by omega), List.getElem_ofFn]
          have hcast : (⟨k, hk_sum⟩ : Fin (af.length + r)) =
              Fin.natAdd af.length ⟨k - af.length, hkr⟩ := by
            ext; simp; omega
          have happ : (Fin.append (fun s : Fin af.length ↦ (afElt s).1)
              (fun j : Fin r ↦ (aTildeElt (Fin.cast hr.symm j)).1) ⟨k, hk_sum⟩).val =
              ((aTildeElt (Fin.cast hr.symm ⟨k - af.length, hkr⟩)).1).val := by
            rw [hcast, Fin.append_right]
          rw [happ]
          have hmem_aT := (haT_mem _ (List.getElem_mem hk_aT)).1
          dsimp only [aTildeElt]
          have hget_aT : aTildeList[k - af.length]? = some aTildeList[k - af.length] :=
            List.getElem?_eq_getElem hk_aT
          change aTildeList[k - af.length] =
            (compSubgroupElem he ha (aTildeList[k - af.length]?.getD 0)).1.val
          rw [hget_aT, Option.getD_some, compSubgroupElem_val hmem_aT]
      have hlin := evalGroupLinComb_val he
        (Fin.append (fun s : Fin af.length ↦ M i s)
          (fun j : Fin r ↦ N i (Fin.cast hr.symm j)))
        (Fin.append (fun s : Fin af.length ↦ (afElt s).1)
          (fun j : Fin r ↦ (aTildeElt (Fin.cast hr.symm j)).1))
      rw [← hslice_eq, ← hgens_eq] at hlin
      rw [hlin, Part.mem_some_iff, hfi_val] at hfi_comb
      apply Subtype.ext; apply CompGroup.ext
      refine hfi_comb.trans ?_
      rw [Fin.sum_univ_add]
      have hcoe_add : ∀ x y : A, (x + y).1 = x.1 + y.1 := fun _ _ ↦ rfl
      have hcoe_sum : ∀ {m : ℕ} (f : Fin m → A), (∑ t : Fin m, f t).1 = ∑ t : Fin m, (f t).1 :=
        fun f ↦ (map_sum A.subtype f Finset.univ).trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
      have hleft : (∑ s : Fin af.length,
          Fin.append (fun s : Fin af.length ↦ M i s)
            (fun j : Fin r ↦ N i (Fin.cast hr.symm j)) (Fin.castAdd r s) •
          Fin.append (fun s : Fin af.length ↦ (afElt s).1)
            (fun j : Fin r ↦ (aTildeElt (Fin.cast hr.symm j)).1) (Fin.castAdd r s)) =
          ∑ s : Fin af.length, (M i s • afElt s).1 :=
        Finset.sum_congr rfl fun s _ ↦ by rw [Fin.append_left, Fin.append_left]; rfl
      have hright : (∑ j : Fin r,
          Fin.append (fun s : Fin af.length ↦ M i s)
            (fun j : Fin r ↦ N i (Fin.cast hr.symm j)) (Fin.natAdd af.length j) •
          Fin.append (fun s : Fin af.length ↦ (afElt s).1)
            (fun j : Fin r ↦ (aTildeElt (Fin.cast hr.symm j)).1) (Fin.natAdd af.length j)) =
          ∑ j : Fin r, (N i (Fin.cast hr.symm j) • aTildeElt (Fin.cast hr.symm j)).1 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Fin.append_right, Fin.append_right]; rfl
      have hright' : (∑ j : Fin r,
          (N i (Fin.cast hr.symm j) • aTildeElt (Fin.cast hr.symm j)).1) =
          ∑ j : Fin (Module.finrank ℤ A), (N i j • aTildeElt j).1 :=
        Fintype.sum_equiv (finCongr hr.symm) _ _ fun _ ↦ rfl
      rw [hleft, hright, hright', ← hcoe_sum, ← hcoe_sum, ← hcoe_add]
    have hcontra := (claim_2_5_1_not_generates_iff_det_ne_unit afElt haf_tor haf_gen bFin
      hb_nontor).mpr ⟨aTildeElt, M, N, haT_nontor, hrow_eq, by
        rw [hdetN]; exact hdet_ne⟩
    exact hcontra hb_gen_eq
  obtain ⟨free, hfree⟩ :=
    Part.dom_iff_mem.mp ((findFreeGenerators_dom_iff (e, a, r, T, af)).mpr ⟨free₀, hvalid₀⟩)
  obtain ⟨hfree_len, hfree_mem, hndet⟩ := findFreeGenerators_sound hfree
  dsimp only at hfree_len hfree_mem hndet
  let freeElt : Fin r → A := fun j ↦ compSubgroupElem he ha (free[j.1]?.getD 0)
  have hfree_nontor : ∀ j : Fin r, freeElt j ∉ AddCommGroup.torsion A := fun j hj ↦ by
    have hj_len : j.1 < free.length := by omega
    have hjm := hfree_mem _ (List.getElem_mem hj_len)
    have hval : (freeElt j).1.val = free[j.1] := by
      dsimp only [freeElt]
      rw [List.getElem?_eq_getElem hj_len, Option.getD_some, compSubgroupElem_val hjm.1]
    exact hjm.2 (hval ▸ (hT_tor (freeElt j)).mpr hj)
  have hgen : AddSubgroup.closure (Set.range afElt ∪ Set.range freeElt) = ⊤ := by
    by_contra hnot
    let freeElt' : Fin (Module.finrank ℤ A) → A := fun j ↦ freeElt (Fin.cast hr j)
    have hnot' : AddSubgroup.closure (Set.range afElt ∪ Set.range freeElt') ≠ ⊤ := by
      convert hnot using 2
      ext x
      simp only [Set.mem_union, Set.mem_range]
      refine or_congr_right ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast hr j, hj⟩,
        fun ⟨j, hj⟩ ↦ ⟨Fin.cast hr.symm j, by simpa [freeElt'] using hj⟩⟩
    obtain ⟨aTilde, M, N, haT_nontor, heq_rows, hdet_ne⟩ :=
      (claim_2_5_1_not_generates_iff_det_ne_unit afElt haf_tor haf_gen freeElt'
        (fun j ↦ hfree_nontor (Fin.cast hr j))).mp hnot'
    let aTildeList : List ℕ := List.ofFn fun j : Fin r ↦ (aTilde (Fin.cast hr.symm j)).1.val
    let MList : List ℤ := List.ofFn fun idx : Fin (r * af.length) ↦
      M (Fin.cast hr.symm ⟨idx.1 / af.length,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.2 (le_of_eq (Nat.mul_comm r af.length)))⟩)
        ⟨idx.1 % af.length,
          Nat.mod_lt _ (Nat.pos_of_ne_zero fun haf0 ↦
            Nat.not_lt_zero idx.1 (by simpa [haf0] using idx.2))⟩
    let NList : List ℤ := List.ofFn fun idx : Fin (r * r) ↦
      N (Fin.cast hr.symm ⟨idx.1 / r, Nat.div_lt_of_lt_mul idx.2⟩)
        (Fin.cast hr.symm ⟨idx.1 % r,
          Nat.mod_lt _ (Nat.pos_of_ne_zero fun hr0 ↦
            Nat.not_lt_zero idx.1 (by simpa [hr0] using idx.2))⟩)
    refine hndet ⟨(aTildeList, MList, NList), by simp [aTildeList], by simp [MList],
      by simp [NList], fun x hx ↦ ?_, ?_, fun i hi_rng ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      let y := aTilde (Fin.cast hr.symm j)
      exact ⟨(mem_compSubgroup_iff y.1).mp y.2, fun hyT ↦ haT_nontor _ ((hT_tor y).mp hyT)⟩
    · let N' : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j ↦
        N (Fin.cast hr.symm i) (Fin.cast hr.symm j)
      have hdet_eq : detList r NList = N'.det := by
        refine detList_eq_matrix_det N' NList fun i j ↦ ?_
        have hidx : i.1 * r + j.1 < NList.length := by
          rw [List.length_ofFn]
          nlinarith [i.2, j.2]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
          List.getElem_ofFn]
        have hr0 : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
        have hdiv : (i.1 * r + j.1) / r = i.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr0, Nat.div_eq_of_lt j.2, zero_add]
        have hmod : (i.1 * r + j.1) % r = j.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
        simp [N', hdiv, hmod]
      have hmat : N' = Matrix.reindex (finCongr hr) (finCongr hr) N := by
        ext i j; simp [N', Matrix.reindex_apply]
      rw [hdet_eq, hmat, Matrix.det_reindex_self]
      exact hdet_ne
    · have hi : i < r := List.mem_range.mp hi_rng
      have hi_free : i < free.length := by omega
      refine ⟨free[i], by rw [List.getElem?_eq_getElem hi_free]; rfl, ?_⟩
      let iFin : Fin r := ⟨i, hi⟩
      let i' : Fin (Module.finrank ℤ A) := Fin.cast hr.symm iFin
      have hrow := heq_rows i'
      have hfree_eq : freeElt' i' = freeElt iFin := rfl
      have hval_free : (freeElt iFin).1.val = free[i] := by
        dsimp only [freeElt]
        rw [List.getElem?_eq_getElem hi_free, Option.getD_some,
          compSubgroupElem_val (hfree_mem _ (List.getElem_mem hi_free)).1]
      have hslice_eq : sliceCoeffs MList NList af.length r i =
          List.ofFn (Fin.append (fun s : Fin af.length ↦ M i' s)
            (fun j : Fin r ↦ N i' (Fin.cast hr.symm j))) := by
        have hlenM : ((MList.drop (i * af.length)).take af.length).length = af.length := by
          rw [List.length_take, List.length_drop, List.length_ofFn]
          exact min_eq_left (Nat.le_sub_of_add_le (by
            have : af.length + i * af.length = (i + 1) * af.length := by
              rw [Nat.succ_mul, Nat.add_comm]
            rw [this]
            exact Nat.mul_le_mul_right af.length hi))
        have hlenN : ((NList.drop (i * r)).take r).length = r := by
          rw [List.length_take, List.length_drop, List.length_ofFn]
          exact min_eq_left (Nat.le_sub_of_add_le (by
            have : r + i * r = (i + 1) * r := by rw [Nat.succ_mul, Nat.add_comm]
            rw [this]
            exact Nat.mul_le_mul_right r hi))
        refine List.ext_getElem (by simp [sliceCoeffs, hlenM, hlenN]) fun k hk1 hk2 ↦ ?_
        have hk_sum : k < af.length + r := by simpa [sliceCoeffs, hlenM, hlenN] using hk1
        by_cases hka : k < af.length
        · have hk_m : k < ((MList.drop (i * af.length)).take af.length).length := by omega
          have h1 : (sliceCoeffs MList NList af.length r i)[k]'hk1 =
              ((MList.drop (i * af.length)).take af.length)[k]'hk_m :=
            List.getElem_append_left hk_m
          rw [h1, List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
          have haf0 : 0 < af.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hka
          have hdiv : (i * af.length + k) / af.length = i := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ haf0, Nat.div_eq_of_lt hka, zero_add]
          have hmod : (i * af.length + k) % af.length = k := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hka]
          have hcast : (⟨k, hk_sum⟩ : Fin (af.length + r)) = Fin.castAdd r ⟨k, hka⟩ := rfl
          have happ : Fin.append (fun s : Fin af.length ↦ M i' s)
              (fun j : Fin r ↦ N i' (Fin.cast hr.symm j)) ⟨k, hk_sum⟩ = M i' ⟨k, hka⟩ := by
            rw [hcast, Fin.append_left]
          rw [happ]
          simp [i', iFin, hdiv, hmod]
        · have hkr : k - af.length < r := by omega
          have hk_ge : ((MList.drop (i * af.length)).take af.length).length ≤ k := by omega
          have hk_n : k - ((MList.drop (i * af.length)).take af.length).length <
              ((NList.drop (i * r)).take r).length := by omega
          have h1 : (sliceCoeffs MList NList af.length r i)[k]'hk1 =
              ((NList.drop (i * r)).take r)[k -
                ((MList.drop (i * af.length)).take af.length).length]'hk_n :=
            List.getElem_append_right hk_ge
          have hsub_eq :
              k - ((MList.drop (i * af.length)).take af.length).length = k - af.length := by
            rw [hlenM]
          simp only [hsub_eq] at hk_n h1
          rw [h1, List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
          have hr0 : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hkr
          have hdiv : (i * r + (k - af.length)) / r = i := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr0, Nat.div_eq_of_lt hkr, zero_add]
          have hmod : (i * r + (k - af.length)) % r = k - af.length := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hkr]
          have hcast : (⟨k, hk_sum⟩ : Fin (af.length + r)) =
              Fin.natAdd af.length ⟨k - af.length, hkr⟩ := by
            ext; simp; omega
          have happ : Fin.append (fun s : Fin af.length ↦ M i' s)
              (fun j : Fin r ↦ N i' (Fin.cast hr.symm j)) ⟨k, hk_sum⟩ =
              N i' (Fin.cast hr.symm ⟨k - af.length, hkr⟩) := by
            rw [hcast, Fin.append_right]
          rw [happ]
          simp [i', iFin, hdiv, hmod]
      have hgens_eq : af ++ aTildeList =
          List.ofFn (fun idx : Fin (af.length + r) ↦
            (Fin.append (fun s : Fin af.length ↦ (afElt s).1)
              (fun j : Fin r ↦ (aTilde (Fin.cast hr.symm j)).1) idx).val) := by
        refine List.ext_getElem (by simp [aTildeList]) fun k hk1 hk2 ↦ ?_
        have hk_sum : k < af.length + r := by simpa [aTildeList] using hk1
        by_cases hka : k < af.length
        · rw [List.getElem_append_left hka, List.getElem_ofFn]
          have hcast : (⟨k, hk_sum⟩ : Fin (af.length + r)) = Fin.castAdd r ⟨k, hka⟩ := rfl
          have happ : (Fin.append (fun s : Fin af.length ↦ (afElt s).1)
              (fun j : Fin r ↦ (aTilde (Fin.cast hr.symm j)).1) ⟨k, hk_sum⟩).val =
              ((afElt ⟨k, hka⟩).1).val := by
            rw [hcast, Fin.append_left]
          rw [happ, compSubgroupElem_val (haf_a _ (List.getElem_mem hka))]
        · have hkr : k - af.length < r := by omega
          rw [List.getElem_append_right (by omega), List.getElem_ofFn]
          have hcast : (⟨k, hk_sum⟩ : Fin (af.length + r)) =
              Fin.natAdd af.length ⟨k - af.length, hkr⟩ := by
            ext; simp; omega
          have happ : (Fin.append (fun s : Fin af.length ↦ (afElt s).1)
              (fun j : Fin r ↦ (aTilde (Fin.cast hr.symm j)).1) ⟨k, hk_sum⟩).val =
              ((aTilde (Fin.cast hr.symm ⟨k - af.length, hkr⟩)).1).val := by
            rw [hcast, Fin.append_right]
          have hRHS : (List.ofFn fun idx : Fin (af.length + r) ↦
              (Fin.append (fun s : Fin af.length ↦ (afElt s).1)
                (fun j : Fin r ↦ (aTilde (Fin.cast hr.symm j)).1) idx).val)[k] =
              ((aTilde (Fin.cast hr.symm ⟨k - af.length, hkr⟩)).1).val := by
            rw [List.getElem_ofFn]; exact happ
          exact hRHS.symm
      have hlin := evalGroupLinComb_val he
        (Fin.append (fun s : Fin af.length ↦ M i' s)
          (fun j : Fin r ↦ N i' (Fin.cast hr.symm j)))
        (Fin.append (fun s : Fin af.length ↦ (afElt s).1)
          (fun j : Fin r ↦ (aTilde (Fin.cast hr.symm j)).1))
      rw [← hslice_eq, ← hgens_eq] at hlin
      rw [hlin, Part.mem_some_iff, ← hval_free]
      congr 1; apply CompGroup.ext
      have hsum_val : (∑ idx : Fin (af.length + r),
          Fin.append (fun s : Fin af.length ↦ M i' s)
            (fun j : Fin r ↦ N i' (Fin.cast hr.symm j)) idx •
          Fin.append (fun s : Fin af.length ↦ (afElt s).1)
            (fun j : Fin r ↦ (aTilde (Fin.cast hr.symm j)).1) idx) =
          (freeElt iFin).1 := by
        rw [Fin.sum_univ_add]
        have hleft : (∑ s : Fin af.length,
            Fin.append (fun s : Fin af.length ↦ M i' s)
              (fun j : Fin r ↦ N i' (Fin.cast hr.symm j)) (Fin.castAdd r s) •
            Fin.append (fun s : Fin af.length ↦ (afElt s).1)
              (fun j : Fin r ↦ (aTilde (Fin.cast hr.symm j)).1) (Fin.castAdd r s)) =
            ∑ s : Fin af.length, M i' s • (afElt s).1 :=
          Finset.sum_congr rfl fun s _ ↦ by rw [Fin.append_left, Fin.append_left]
        have hright : (∑ j : Fin r,
            Fin.append (fun s : Fin af.length ↦ M i' s)
              (fun j : Fin r ↦ N i' (Fin.cast hr.symm j)) (Fin.natAdd af.length j) •
            Fin.append (fun s : Fin af.length ↦ (afElt s).1)
              (fun j : Fin r ↦ (aTilde (Fin.cast hr.symm j)).1) (Fin.natAdd af.length j)) =
            ∑ j : Fin r, N i' (Fin.cast hr.symm j) • (aTilde (Fin.cast hr.symm j)).1 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Fin.append_right, Fin.append_right]
        have hs1' : (∑ s : Fin af.length, M i' s • (afElt s).1) =
            (∑ s : Fin af.length, M i' s • afElt s).1 := by
          have hm := (map_sum A.subtype (fun s : Fin af.length ↦ M i' s • afElt s)
            Finset.univ).symm
          exact (Finset.sum_congr rfl fun s _ ↦ (map_zsmul A.subtype (M i' s) (afElt s)).symm).trans
            hm
        have hs2' : (∑ j : Fin r, N i' (Fin.cast hr.symm j) • (aTilde (Fin.cast hr.symm j)).1) =
            (∑ j : Fin (Module.finrank ℤ A), N i' j • aTilde j).1 := by
          have hs_eq : (∑ j : Fin r, N i' (Fin.cast hr.symm j) • (aTilde (Fin.cast hr.symm j)).1) =
              ∑ j : Fin (Module.finrank ℤ A), N i' j • (aTilde j).1 :=
            Fintype.sum_equiv (finCongr hr.symm)
              (fun j ↦ N i' (Fin.cast hr.symm j) • (aTilde (Fin.cast hr.symm j)).1)
              (fun j ↦ N i' j • (aTilde j).1) (fun _ ↦ rfl)
          have hm := (map_sum A.subtype (fun j : Fin (Module.finrank ℤ A) ↦ N i' j • aTilde j)
            Finset.univ).symm
          exact hs_eq.trans
            ((Finset.sum_congr rfl fun j _ ↦ (map_zsmul A.subtype (N i' j) (aTilde j)).symm).trans
              hm)
        rw [hleft, hright, hs1', hs2']
        exact congrArg (fun z : A ↦ z.1) (hrow.symm.trans hfree_eq)
      exact congrArg CompGroup.val hsum_val.symm
  let freeElt' : Fin (Module.finrank ℤ A) → A := fun j ↦ freeElt (Fin.cast hr j)
  have hgen' : AddSubgroup.closure (Set.range afElt ∪ Set.range freeElt') = ⊤ := by
    convert hgen using 2
    ext x
    simp only [Set.mem_union, Set.mem_range]
    exact or_congr_right ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast hr j, hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨Fin.cast hr.symm j, by simpa [freeElt'] using hj⟩⟩
  obtain ⟨hinf', hint'⟩ :=
    isInternal_of_generates_modulo_torsion afElt haf_tor haf_int freeElt' hgen'
  refine ⟨free, hfree, hfree_len, fun x hx ↦ (hfree_mem x hx).1,
    fun j ↦ hinf' (Fin.cast hr.symm j), ?_⟩
  let eqvIdx := finCongr (congrArg (af.length + ·) hr.symm)
  have hreidx : ∀ idx : Fin (af.length + r),
      AddSubgroup.zmultiples (Fin.append afElt freeElt idx) =
        AddSubgroup.zmultiples (Fin.append afElt freeElt' (eqvIdx idx)) := by
    intro idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · have hcast : eqvIdx (Fin.castAdd r i) =
          Fin.castAdd (Module.finrank ℤ A) i := by ext; simp [eqvIdx]
      rw [Fin.append_left, hcast, Fin.append_left]
    · have hcast : eqvIdx (Fin.natAdd af.length j) =
          Fin.natAdd af.length (Fin.cast hr.symm j) := by ext; simp [eqvIdx]
      rw [Fin.append_right, hcast, Fin.append_right]
      rfl
  exact directSum_isInternal_reindex eqvIdx _ _ hreidx hint'

/-! ### Full $\mathbf{0}'$-computable invariant-factor decomposition (Lemma 2.5) -/

private theorem recursiveIn_bind_ctx {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {O : Set (ℕ →. ℕ)} {f : α →. β} {g : α × β →. γ}
    (hf : RecursiveIn O f) (hg : RecursiveIn O g) :
    RecursiveIn O (fun a ↦ (f a).bind fun b ↦ g (a, b)) := by
  have hp : RecursiveIn O (fun a ↦ (f a).map fun b ↦ (a, b)) := by
    change Nat.RecursiveIn O fun n ↦
      (decode (α := α) n : Part α).bind fun a ↦ Part.map encode ((f a).map fun b ↦ (a, b))
    have hid₀ : Nat.RecursiveIn O fun n ↦
        (decode (α := α) n : Part α).bind fun a ↦ Part.map encode (Part.some a) :=
      (Computable.id (α := α)).recursiveIn
    have hid : Nat.RecursiveIn O fun n ↦ (decode (α := α) n : Part α).map encode :=
      hid₀.of_eq fun n ↦ by
        cases hd : decode (α := α) n with
        | none => simp
        | some a => simp [Part.bind_some_eq_map]
    have hf' : Nat.RecursiveIn O fun n ↦
        (decode (α := α) n : Part α).bind fun a ↦ (f a).map encode := hf
    refine (Nat.RecursiveIn.pair hid hf').of_eq fun n ↦ ?_
    cases hd : decode (α := α) n with
    | none => simp [Seq.seq]
    | some a =>
      simp only [Part.coe_some, Part.map_some, Part.bind_some, Seq.seq, Functor.map]
      ext k
      rw [Part.mem_map_iff, Part.mem_map_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).mp hy
        exact ⟨(a, b), Part.mem_map (fun b ↦ (a, b)) hb, by simp [encode_prod_val]⟩
      · rintro ⟨p, hp', rfl⟩
        obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).mp hp'
        exact ⟨encode b, Part.mem_map encode hb, by simp [encode_prod_val]⟩
  refine (RecursiveIn.bind hp hg).of_eq fun a ↦ Part.ext fun z ↦ ?_
  constructor
  · intro hz
    obtain ⟨p, hp', hzp⟩ := Part.mem_bind_iff.mp hz
    obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).mp hp'
    exact Part.mem_bind hb hzp
  · intro hz
    obtain ⟨b, hb, hzb⟩ := Part.mem_bind_iff.mp hz
    exact Part.mem_bind (Part.mem_map (fun b ↦ (a, b)) hb) hzb

/-- $\mathbf{0}'$-recursive search returning `(af, qs, free)` for the invariant-factor
decomposition of a finitely generated computable subgroup `compSubgroup he ha` of rank `r`. -/
noncomputable def invariantFactorGenerators (p : ℕ × ℕ × ℕ) : Part (List ℕ × List ℕ × List ℕ) :=
  (findTorsionList (p.1, p.2.1)).bind fun T ↦
    (decomposeFiniteTorsion (p.1, T)).bind fun res ↦
      (findFreeGenerators (p.1, p.2.1, p.2.2, T, res.1)).map fun free ↦
        (res.1, res.2, free)

theorem invariantFactorGenerators_def (p : ℕ × ℕ × ℕ) :
    invariantFactorGenerators p =
      (findTorsionList (p.1, p.2.1)).bind fun T ↦
        (decomposeFiniteTorsion (p.1, T)).bind fun res ↦
          (findFreeGenerators (p.1, p.2.1, p.2.2, T, res.1)).map fun free ↦
            (res.1, res.2, free) := by rfl

theorem recursiveIn_zeroJump_invariantFactorGenerators :
    RecursiveIn {(∅ : Set ℕ).jump.oracle} invariantFactorGenerators := by
  let O : Set (ℕ →. ℕ) := {(∅ : Set ℕ).jump.oracle}
  have h1 : RecursiveIn O (fun p : ℕ × ℕ × ℕ ↦ findTorsionList (p.1, p.2.1)) :=
    (RecursiveIn.bind (ComputableIn.fst.pair (ComputableIn.fst.comp ComputableIn.snd)).recursiveIn
      recursiveIn_zeroJump_findTorsionList).of_eq fun p ↦ Part.bind_some _ _
  have h2 : RecursiveIn O (fun q : (ℕ × ℕ × ℕ) × List ℕ ↦ decomposeFiniteTorsion (q.1.1, q.2)) :=
    (RecursiveIn.bind ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd).recursiveIn
      partrec_decomposeFiniteTorsion.recursiveIn).of_eq fun q ↦ Part.bind_some _ _
  have h3 : RecursiveIn O (fun q : ((ℕ × ℕ × ℕ) × List ℕ) × (List ℕ × List ℕ) ↦
      findFreeGenerators (q.1.1.1, q.1.1.2.1, q.1.1.2.2, q.1.2, q.2.1)) :=
    (RecursiveIn.bind
      ((ComputableIn.fst.comp (ComputableIn.fst.comp ComputableIn.fst)).pair
        ((ComputableIn.fst.comp (ComputableIn.snd.comp (ComputableIn.fst.comp
          ComputableIn.fst))).pair
          ((ComputableIn.snd.comp (ComputableIn.snd.comp (ComputableIn.fst.comp
            ComputableIn.fst))).pair
            ((ComputableIn.snd.comp ComputableIn.fst).pair
              (ComputableIn.fst.comp ComputableIn.snd))))).recursiveIn
      recursiveIn_zeroJump_findFreeGenerators).of_eq fun q ↦ Part.bind_some _ _
  have hpack : Primrec (fun w : (((ℕ × ℕ × ℕ) × List ℕ) × (List ℕ × List ℕ)) × List ℕ ↦
      (w.1.2.1, w.1.2.2, w.2)) :=
    Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have h3m : RecursiveIn O (fun q : ((ℕ × ℕ × ℕ) × List ℕ) × (List ℕ × List ℕ) ↦
      (findFreeGenerators (q.1.1.1, q.1.1.2.1, q.1.1.2.2, q.1.2, q.2.1)).map fun free ↦
        (q.2.1, q.2.2, free)) :=
    (recursiveIn_bind_ctx h3 hpack.computableIn.recursiveIn).of_eq fun q ↦
      Part.bind_some_eq_map _ _
  have h23 : RecursiveIn O (fun q : (ℕ × ℕ × ℕ) × List ℕ ↦
      (decomposeFiniteTorsion (q.1.1, q.2)).bind fun res ↦
        (findFreeGenerators (q.1.1, q.1.2.1, q.1.2.2, q.2, res.1)).map fun free ↦
          (res.1, res.2, free)) :=
    recursiveIn_bind_ctx h2 h3m
  exact (recursiveIn_bind_ctx h1 h23).of_eq fun _ ↦ rfl

/-- Lemma 2.5 for a computable finitely generated subgroup
`compSubgroup he ha` of known rank `r`: `invariantFactorGenerators (e, a, r)` converges to
generators `(af, qs, free)` yielding an internal invariant-factor direct-sum decomposition
$A = \left(\bigoplus_i \langle a^f_i \rangle\right) \oplus
  \left(\bigoplus_j \langle a_j \rangle\right)$. -/
theorem cyclic_decomposition_of_compSubgroup {e a r : ℕ} (he : IsCompAbelianGroupIndex e)
    (ha : IsCompSubgroupIndex he a) [AddGroup.FG (compSubgroup he ha)]
    (hr : Module.finrank ℤ (compSubgroup he ha) = r) :
    ∃ af qs free : List ℕ, (af, qs, free) ∈ invariantFactorGenerators (e, a, r) ∧
      af.length = qs.length ∧ free.length = r ∧
      (∀ x ∈ af, x ∈ compSet a) ∧ (∀ x ∈ free, x ∈ compSet a) ∧
      AddCommGroup.IsInvariantFactorChain qs ∧
      qs = @AddCommGroup.invariantFactors (AddCommGroup.torsion (compSubgroup he ha)) _
        (finite_torsion_of_fg (compSubgroup he ha)) ∧
      (∀ (i : Fin qs.length),
        addOrderOf (compSubgroupElem he ha (af[i.1]?.getD 0)) = qs[i.1]) ∧
      (∀ (j : Fin r), ¬ IsOfFinAddOrder (compSubgroupElem he ha (free[j.1]?.getD 0))) ∧
      DirectSum.IsInternal (fun idx : Fin (af.length + r) ↦
        AddSubgroup.zmultiples (Fin.append
          (fun i : Fin af.length ↦ compSubgroupElem he ha af[i.1])
          (fun j : Fin r ↦ compSubgroupElem he ha (free[j.1]?.getD 0)) idx)) := by
  obtain ⟨T, hT, hT_nodup, hT_sub, hT_tor⟩ := findTorsionList_spec he ha
  obtain ⟨af, qs, haf, hlen, haf_a, haf_T, hqs_chain, hqs_eq, hord, haf_int⟩ :=
    decomposeFiniteTorsion_spec he ha hT_nodup hT_sub hT_tor
  obtain ⟨free, hfree, hfree_len, hfree_a, hfree_nontor, hfull_int⟩ :=
    findFreeGenerators_spec he ha hr hT_tor haf_a haf_T haf_int
  have hmem : (af, qs, free) ∈ invariantFactorGenerators (e, a, r) :=
    Part.mem_bind hT (Part.mem_bind haf (Part.mem_map _ hfree))
  refine ⟨af, qs, free, hmem, hlen, hfree_len, haf_a, hfree_a, hqs_chain, hqs_eq, fun i ↦ ?_,
    hfree_nontor, hfull_int⟩
  have hi_af : i.1 < af.length := by omega
  rw [List.getElem?_eq_getElem hi_af, Option.getD_some]
  exact hord i.1 hi_af i.2

/-- The full domain `groupDomIdx e` is a computable subgroup index of $\mathcal{G}_e$. -/
theorem isCompSubgroupIndex_dom {e : ℕ} (he : IsCompAbelianGroupIndex e) :
    IsCompSubgroupIndex he (groupDomIdx e) :=
  ⟨he.dom_isCompSetIndex, fun _ h ↦ h, ⟨⊤, fun x ↦ by simp [x.property]⟩⟩

private noncomputable def compGroupTopAddEquiv {e : ℕ} (he : IsCompAbelianGroupIndex e) :
    compSubgroup he (isCompSubgroupIndex_dom he) ≃+ CompGroup he where
  toFun x := x.1
  invFun x := ⟨x, (mem_compSubgroup_iff x).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Lemma 2.5 for a full computable finitely generated abelian
group `CompGroup he` of known rank `r`. -/
theorem cyclic_decomposition_of_compGroup {e r : ℕ} (he : IsCompAbelianGroupIndex e)
    [AddGroup.FG (CompGroup he)] (hr : Module.finrank ℤ (CompGroup he) = r) :
    ∃ af qs free : List ℕ,
      (af, qs, free) ∈ invariantFactorGenerators (e, groupDomIdx e, r) ∧
      af.length = qs.length ∧ free.length = r ∧
      (∀ x ∈ af, x ∈ compSet (groupDomIdx e)) ∧
      (∀ x ∈ free, x ∈ compSet (groupDomIdx e)) ∧
      AddCommGroup.IsInvariantFactorChain qs ∧
      qs = @AddCommGroup.invariantFactors (AddCommGroup.torsion (CompGroup he)) _
        (finite_torsion_of_fg (CompGroup he)) ∧
      (∀ (i : Fin qs.length),
        addOrderOf (compSubgroupElem he (isCompSubgroupIndex_dom he) (af[i.1]?.getD 0)).1 =
          qs[i.1]) ∧
      (∀ (j : Fin r),
        ¬ IsOfFinAddOrder (compSubgroupElem he (isCompSubgroupIndex_dom he)
          (free[j.1]?.getD 0)).1) ∧
      DirectSum.IsInternal (fun idx : Fin (af.length + r) ↦
        AddSubgroup.zmultiples (Fin.append
          (fun i : Fin af.length ↦
            (compSubgroupElem he (isCompSubgroupIndex_dom he) af[i.1]).1)
          (fun j : Fin r ↦
            (compSubgroupElem he (isCompSubgroupIndex_dom he) (free[j.1]?.getD 0)).1) idx)) := by
  let ha := isCompSubgroupIndex_dom he
  let eqv := compGroupTopAddEquiv he
  have hfg_sub : AddGroup.FG (compSubgroup he ha) :=
    AddGroup.fg_of_surjective (f := eqv.symm.toAddMonoidHom) eqv.symm.surjective
  have hr_sub : Module.finrank ℤ (compSubgroup he ha) = r := by
    rw [eqv.toIntLinearEquiv.finrank_eq, hr]
  obtain ⟨af, qs, free, hmem, hlen, hfree_len, haf_a, hfree_a, hqs_chain, hqs_eq, hord,
      hfree_nontor, hfull_int⟩ := cyclic_decomposition_of_compSubgroup he ha hr_sub
  let _ : Finite (AddCommGroup.torsion (compSubgroup he ha)) := finite_torsion_of_fg _
  let _ : Finite (AddCommGroup.torsion (CompGroup he)) := finite_torsion_of_fg _
  let eqvTor : AddCommGroup.torsion (compSubgroup he ha) ≃+ AddCommGroup.torsion (CompGroup he) :=
    { toFun := fun t ↦ ⟨eqv t.1, isOfFinAddOrder_map_addMonoidHom eqv.toAddMonoidHom t.2⟩
      invFun := fun t ↦ ⟨eqv.symm t.1,
        isOfFinAddOrder_map_addMonoidHom eqv.symm.toAddMonoidHom t.2⟩
      left_inv := fun t ↦ Subtype.ext (eqv.left_inv t.1)
      right_inv := fun t ↦ Subtype.ext (eqv.right_inv t.1)
      map_add' := fun t₁ t₂ ↦ Subtype.ext (eqv.map_add t₁.1 t₂.1) }
  have hqs_eq' : qs = @AddCommGroup.invariantFactors (AddCommGroup.torsion (CompGroup he)) _
      (finite_torsion_of_fg (CompGroup he)) := by
    rw [hqs_eq]
    exact AddCommGroup.invariantFactors_congr eqvTor
  refine ⟨af, qs, free, hmem, hlen, hfree_len, haf_a, hfree_a, hqs_chain, hqs_eq',
    fun i ↦ ?_, fun j hj ↦
      hfree_nontor j (isOfFinAddOrder_map_addMonoidHom eqv.symm.toAddMonoidHom hj), ?_⟩
  · exact (AddSubgroup.addOrderOf_mk (compSubgroupElem he ha (af[i.1]?.getD 0)).1
      (compSubgroupElem he ha (af[i.1]?.getD 0)).2).symm.trans (hord i)
  · refine directSum_isInternal_map eqv _ _ (fun idx ↦ ?_) hfull_int
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Fin.append_left, AddMonoidHom.map_zmultiples]; rfl
    · simp only [Fin.append_right, AddMonoidHom.map_zmultiples]; rfl

end Papers.arxiv_2309_01844
