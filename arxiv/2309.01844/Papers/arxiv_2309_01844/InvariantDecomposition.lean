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

public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import Mathlib.GroupTheory.Finiteness
public import Papers.arxiv_2309_01844.NumberedGroups
public import Papers.arxiv_2309_01844.WalkerAlgebra
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.EffectiveAlgebra.Basic
import PaperLib.Computability.TuringDegree.Enumeration.Basic
import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import TauCeti.Computability.Primrec.Bitwise

/-!
# $\mathbf{0}'$-Computable Torsion Search and Finite Invariant-Factor Decomposition

Computable and $\mathbf{0}'$-computable group-algebraic primitives for Layth Al-Hellawi, Rachael
Alvir, Barbara F. Csima, and Xinyue Xie, *"Effectiveness of Walker's Cancellation Theorem"*
(`arXiv:2309.01844`, `Draft2.tex`) under standard Lean axioms:

1. `REPred` closure for numbered group operations and bounded universal quantification under
   `ComputablePredIn` (`ComputablePredIn.forall_mem_list`).
2. Partial recursive integer linear combinations (`evalGroupLinComb`,
   `partrec_evalGroupLinComb`) and computable subset-DP matrix determinants (`detList`,
   `computable₂_detList`, `detList_eq_matrix_det`).
3. $\mathbf{0}'$-computable enumeration of the finite torsion subgroup $A_f \le A$ of a finitely
   generated computable abelian group (`findTorsionList`, `findTorsionList_spec`).
4. Computable search (`Partrec` / `Partrec₂`) for an invariant-factor decomposition of $A_f$
   (`decomposeFiniteTorsion`, `decomposeFiniteTorsion_spec`).

## Main declarations

- `Papers.arxiv_2309_01844.rePred_mem_compSet`,
  `Papers.arxiv_2309_01844.rePred_mem_evalGroupAdd`,
  `Papers.arxiv_2309_01844.rePred_mem_evalGroupSub`,
  `Papers.arxiv_2309_01844.rePred_mem_evalGroupNSMul`,
  `Papers.arxiv_2309_01844.rePred_mem_evalGroupZSMul`,
  `Papers.arxiv_2309_01844.ComputablePredIn.forall_mem_list`.
- `Papers.arxiv_2309_01844.evalGroupLinComb`,
  `Papers.arxiv_2309_01844.evalGroupLinComb_val`,
  `Papers.arxiv_2309_01844.partrec_evalGroupLinComb`,
  `Papers.arxiv_2309_01844.rePred_mem_evalGroupLinComb`.
- `Papers.arxiv_2309_01844.detList`,
  `Papers.arxiv_2309_01844.computable₂_detList`,
  `Papers.arxiv_2309_01844.detList_eq_matrix_det`.
- `Papers.arxiv_2309_01844.findTorsionList`,
  `Papers.arxiv_2309_01844.recursiveIn_zeroJump_findTorsionList`,
  `Papers.arxiv_2309_01844.findTorsionList_spec`.
- `Papers.arxiv_2309_01844.decomposeFiniteTorsion`,
  `Papers.arxiv_2309_01844.partrec_decomposeFiniteTorsion`,
  `Papers.arxiv_2309_01844.partrec₂_decomposeFiniteTorsion`,
  `Papers.arxiv_2309_01844.decomposeFiniteTorsion_spec`.

## Source correspondence

- Lemma 2.5, torsion and finite invariant-factor steps:
  `Draft2.tex`, lines 303–319 (`arXiv:2309.01844`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_01844

open Encodable Denumerable
open scoped DirectSum Matrix

/-! ### `REPred` and $\mathbf{0}'$-computable group combinators -/

/-- The graph `(i, x, y) ↦ y ∈ evalCode i x` is computably enumerable. -/
theorem rePred_mem_evalCode :
    REPred (fun p : (ℕ × ℕ) × ℕ ↦ p.2 ∈ evalCode p.1.1 p.1.2) :=
  PaperLib.partrec_iff_rePred_graph.mp partrec₂_evalCode

/-- Set membership `(s, x) ↦ x ∈ compSet s` is computably enumerable. -/
theorem rePred_mem_compSet : REPred (fun p : ℕ × ℕ ↦ p.2 ∈ compSet p.1) :=
  (rePred_preimage rePred_mem_evalCode (Computable.id.pair (Computable.const 1))).of_eq fun _ ↦
    (mem_compSet_iff.trans Part.eq_some_iff).symm

/-- Addition graph `((e, x, y), z) ↦ z ∈ evalGroupAdd e x y` is computably enumerable. -/
theorem rePred_mem_evalGroupAdd :
    REPred (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ p.2 ∈ evalGroupAdd p.1.1 p.1.2.1 p.1.2.2) :=
  PaperLib.partrec_iff_rePred_graph.mp partrec_evalGroupAdd

/-- Subtraction graph `((e, x, y), z) ↦ z ∈ evalGroupSub e x y` is computably enumerable. -/
theorem rePred_mem_evalGroupSub :
    REPred (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ p.2 ∈ evalGroupSub p.1.1 p.1.2.1 p.1.2.2) :=
  PaperLib.partrec_iff_rePred_graph.mp partrec_evalGroupSub

/-- `ℕ`-scalar multiplication graph `((e, n, x), y) ↦ y ∈ evalGroupNSMul e n x` is c.e. -/
theorem rePred_mem_evalGroupNSMul :
    REPred (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ p.2 ∈ evalGroupNSMul p.1.1 p.1.2.1 p.1.2.2) :=
  PaperLib.partrec_iff_rePred_graph.mp partrec_evalGroupNSMul

/-- `ℤ`-scalar multiplication graph `((e, z, x), y) ↦ y ∈ evalGroupZSMul e z x` is c.e. -/
theorem rePred_mem_evalGroupZSMul :
    REPred (fun p : (ℕ × ℤ × ℕ) × ℕ ↦ p.2 ∈ evalGroupZSMul p.1.1 p.1.2.1 p.1.2.2) :=
  PaperLib.partrec_iff_rePred_graph.mp partrec_evalGroupZSMul

private theorem computableIn_option_elim {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {G : Set (ℕ →. ℕ)} {o : α → Option β} {g : α → σ} {h : α → β → σ}
    (ho : ComputableIn G o) (hg : ComputableIn G g) (hh : ComputableIn₂ G h) :
    ComputableIn G (fun a ↦ Option.elim (o a) (g a) (h a)) := by
  let encPair : ℕ → ℕ := fun n ↦
    ((decode (α := α × Option β) n).bind fun p ↦ p.2.map fun b ↦ encode (p.1, b)).getD 0
  have hencPair : Nat.Primrec encPair := Primrec.nat_iff.mp <|
    Primrec.option_getD.comp
      (Primrec.option_bind Primrec.decode
        (Primrec.option_map (Primrec.snd.comp Primrec.snd)
          (Primrec.encode.comp ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
            Primrec.snd)).to₂).to₂)
      (Primrec.const 0)
  let c : ℕ → Bool := fun n ↦
    ((decode (α := α × Option β) n).map fun p ↦ p.2.isSome).getD false
  have hc : ComputableIn G c := (Primrec.option_getD.comp
    (Primrec.option_map Primrec.decode (Primrec.option_isSome.comp
      (Primrec.snd.comp Primrec.snd)).to₂) (Primrec.const false)).computableIn
  have hh_comp : Nat.RecursiveIn G (fun n ↦
      (decode (α := α × β) (encPair n) : Part (α × β)).bind fun q ↦
        (Part.some (h q.1 q.2)).map encode) :=
    Nat.RecursiveIn.comp_primrec hh hencPair
  have hmain : ComputableIn G (fun p : α × Option β ↦ Option.elim p.2 (g p.1) (h p.1)) := by
    refine (Nat.RecursiveIn.cond hc hh_comp
      (hg.comp (ComputableIn.fst (α := α) (β := Option β)))).of_eq fun n ↦ ?_
    cases hd : decode (α := α × Option β) n with
    | none => simp [-decode_prod_val, c, hd]
    | some p =>
      cases ho2 : p.2 with
      | none => simp [-decode_prod_val, c, hd, ho2]
      | some b => simp [-decode_prod_val, -encode_prod_val, c, encPair, hd, ho2, encodek]
  exact hmain.comp (ComputableIn.id.pair ho)

/-- Oracle-computable predicates are closed under bounded universal quantification along a
computable list-valued map `L : α → List β`. -/
theorem ComputablePredIn.forall_mem_list {α β : Type*} [Primcodable α] [Primcodable β]
    {G : Set (ℕ →. ℕ)} {L : α → List β} {R : α × β → Prop}
    (hL : ComputableIn G L) (hR : ComputablePredIn G R) :
    ComputablePredIn G (fun a ↦ ∀ b ∈ L a, R (a, b)) := by
  obtain ⟨f, hf, hfR⟩ := computablePredIn_iff.mp hR
  let step : α → ℕ × Bool → Bool := fun a q ↦
    q.2 && Option.elim ((L a)[q.1]?) true fun b ↦ f (a, b)
  have hstep_opt : ComputableIn G (fun p : α × ℕ × Bool ↦
      Option.elim ((L p.1)[p.2.1]?) true fun b ↦ f (p.1, b)) :=
    computableIn_option_elim
      (Primrec.list_getElem?.computableIn.comp
        ((hL.comp ComputableIn.fst).pair (ComputableIn.fst.comp ComputableIn.snd)))
      (ComputableIn.const true)
      (hf.comp ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd))
  have hstep : ComputableIn₂ G step := Primrec.and.computableIn.comp
    ((ComputableIn.snd.comp ComputableIn.snd).pair hstep_opt)
  let g : α → Bool := fun a ↦ Nat.rec true (fun k acc ↦ step a (k, acc)) (L a).length
  have hg : ComputableIn G g :=
    ComputableIn.nat_rec (Primrec.list_length.computableIn.comp hL)
      (ComputableIn.const true) hstep
  refine computablePredIn_iff.mpr ⟨g, hg, fun a ↦ ?_⟩
  have hind : ∀ n (hn : n ≤ (L a).length),
      (Nat.rec true (fun k acc ↦ step a (k, acc)) n = true ↔
        ∀ k (hk : k < n), R (a, (L a)[k]'(lt_of_lt_of_le hk hn))) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hget : (L a)[n]? = some ((L a)[n]'(lt_of_lt_of_le (Nat.lt_succ_self n) hn)) :=
        List.getElem?_eq_getElem (lt_of_lt_of_le (Nat.lt_succ_self n) hn)
      change (Nat.rec true (fun k acc ↦ step a (k, acc)) n &&
        Option.elim ((L a)[n]?) true fun b ↦ f (a, b)) = true ↔ _
      rw [Bool.and_eq_true_iff, ih (Nat.le_of_lt hn), hget, Option.elim_some, ← hfR]
      exact ⟨fun ⟨h1, h2⟩ k hk ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl; exacts [h1 k hlt, h2],
        fun h ↦ ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩⟩
  refine Iff.trans ⟨fun h k hk ↦ ?_, fun h b hb ↦ ?_⟩
    (hind (L a).length le_rfl).symm
  · exact h _ (List.getElem_mem hk)
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb; exact h k hk

theorem primrecPred_list_nodup : PrimrecPred (fun L : List ℕ ↦ L.Nodup) := by
  have hinner : PrimrecRel (fun (p : List ℕ × ℕ) (j : ℕ) ↦ p.1[p.2]? ≠ p.1[j]?) :=
    (((Primrec.eq.comp
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
        Primrec.snd)).not).primrecRel).of_eq fun _ _ ↦ Iff.rfl
  have hlt : PrimrecRel (fun (L : List ℕ) (i : ℕ) ↦ ∀ j < i, L[i]? ≠ L[j]?) :=
    (hinner.forall_lt_bound Primrec.snd).primrecRel.of_eq fun _ _ ↦ Iff.rfl
  refine (hlt.forall_lt_bound Primrec.list_length).of_eq fun L ↦ ?_
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro hinj i j heq
    change L[i.1] = L[j.1] at heq
    rcases lt_trichotomy i.1 j.1 with hlt' | heq' | hgt'
    · exact False.elim (hinj j.1 j.2 i.1 hlt'
        (by rw [List.getElem?_eq_getElem j.2, List.getElem?_eq_getElem i.2, heq]))
    · exact Fin.ext heq'
    · exact False.elim (hinj i.1 i.2 j.1 hgt'
        (by rw [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem j.2, heq]))
  · intro h i hi j hj heq
    have h1 := List.getElem?_eq_getElem hi
    have h2 := List.getElem?_eq_getElem (lt_trans hj hi)
    rw [h1, h2, Option.some.injEq] at heq
    exact hj.ne.symm (congrArg Fin.val (@h ⟨i, hi⟩ ⟨j, lt_trans hj hi⟩ heq))

theorem primrecPred_mem_list_nat :
    PrimrecPred (fun p : ℕ × List ℕ ↦ p.1 ∈ p.2) :=
  ((PrimrecRel.exists_mem_list (Primrec.eq (α := ℕ))).comp
    Primrec.snd Primrec.fst).of_eq fun ⟨x, L⟩ ↦ by simp

private theorem primrecPred_isInvariantFactorChain :
    PrimrecPred AddCommGroup.IsInvariantFactorChain := by
  have h1 : PrimrecPred (fun qs : List ℕ ↦ ∀ q ∈ qs, 1 < q) :=
    PrimrecPred.forall_mem_list (Primrec.nat_lt.comp (Primrec.const 1) Primrec.id)
  have hp : PrimrecPred (fun p : List ℕ × ℕ ↦ p.2 + 1 < p.1.length) :=
    Primrec.nat_lt.comp (Primrec.succ.comp Primrec.snd) (Primrec.list_length.comp Primrec.fst)
  have hq : PrimrecPred (fun p : List ℕ × ℕ ↦ p.1[p.2]?.getD 0 ∣ p.1[p.2 + 1]?.getD 0) :=
    Primrec.nat_dvd.comp
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
        (Primrec.const 0))
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst
        (Primrec.succ.comp Primrec.snd)) (Primrec.const 0))
  have hstep : PrimrecRel (fun (qs : List ℕ) (i : ℕ) ↦
      i + 1 < qs.length → qs[i]?.getD 0 ∣ qs[i + 1]?.getD 0) :=
    (hp.not.or hq).primrecRel.of_eq fun _ _ ↦ imp_iff_not_or.symm
  have h2 : PrimrecPred (fun qs : List ℕ ↦ qs.IsChain (· ∣ ·)) :=
    (PrimrecRel.forall_lt_bound Primrec.list_length hstep).of_eq fun qs ↦ by
      rw [List.isChain_iff_getElem]
      refine ⟨fun h i hi ↦ ?_, fun h i _ hi ↦ ?_⟩
      · have h' := h i (Nat.lt_of_succ_lt hi) hi
        rwa [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi), List.getElem?_eq_getElem hi] at h'
      · rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi), List.getElem?_eq_getElem hi]
        exact h i hi
  exact (h1.and h2).of_eq fun qs ↦ AddCommGroup.isInvariantFactorChain_iff.symm

/-! ### Partial recursive linear combinations and computable determinants -/

private def linCombStep (e : ℕ) (cs : List ℤ) (gs : List ℕ) (i s : ℕ) : Part ℕ :=
  (evalGroupZSMul e (cs[i]?.getD 0) (gs[i]?.getD 0)).bind fun t ↦ evalGroupAdd e s t

private def evalGroupLinCombAux (e : ℕ) (cs : List ℤ) (gs : List ℕ) : Part ℕ :=
  Nat.rec (Part.some (groupZeroCode e)) (fun i acc ↦ acc.bind (linCombStep e cs gs i)) gs.length

/-- Partial recursive evaluation of the integer linear combination `∑ i, cs[i] • gs[i]` in
$\mathcal{G}_e$, returning `Part.none` if `cs.length ≠ gs.length`. -/
def evalGroupLinComb (e : ℕ) (cs : List ℤ) (gs : List ℕ) : Part ℕ :=
  if cs.length = gs.length then evalGroupLinCombAux e cs gs else Part.none

theorem evalGroupLinComb_val {e k : ℕ} (he : IsCompAbelianGroupIndex e)
    (cs : Fin k → ℤ) (gs : Fin k → CompGroup he) :
    evalGroupLinComb e (List.ofFn cs) (List.ofFn fun i ↦ (gs i).val) =
      Part.some (∑ i : Fin k, cs i • gs i).val := by
  have hlen : (List.ofFn cs).length = (List.ofFn fun i ↦ (gs i).val).length := by simp
  rw [evalGroupLinComb, ite_eq_left_iff.mpr fun h ↦ absurd hlen h, evalGroupLinCombAux,
    List.length_ofFn]
  let step : ℕ → Part ℕ → Part ℕ :=
    fun i acc ↦ acc.bind (linCombStep e (List.ofFn cs) (List.ofFn fun j ↦ (gs j).val) i)
  have hind : ∀ n (hn : n ≤ k),
      Nat.rec (Part.some (groupZeroCode e)) step n =
        Part.some (∑ i : Fin n, cs (Fin.castLE hn i) • gs (Fin.castLE hn i)).val := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hle : n ≤ k := Nat.le_of_lt hn
      have hlt : n < k := hn
      change step n (Nat.rec (Part.some (groupZeroCode e)) step n) = _
      rw [ih hle]
      dsimp only [step]
      rw [Part.bind_some, linCombStep]
      have hcs : (List.ofFn cs)[n]? = some (cs ⟨n, hlt⟩) := by simp [hlt]
      have hgs : (List.ofFn fun j ↦ (gs j).val)[n]? = some (gs ⟨n, hlt⟩).val := by simp [hlt]
      rw [hcs, hgs, Option.getD_some, Option.getD_some, evalGroupZSMul_val, Part.bind_some,
        evalGroupAdd_val]
      congr 1
      rw [Fin.sum_univ_castSucc]
      rfl
  simpa using hind k le_rfl

private theorem partrec₂_linCombStep :
    Partrec₂ (fun (p : ℕ × List ℤ × List ℕ) (q : ℕ × ℕ) ↦
      linCombStep p.1 p.2.1 p.2.2 q.1 q.2) := by
  have hcsIdx : Computable (fun r : (ℕ × List ℤ × List ℕ) × (ℕ × ℕ) ↦
      r.1.2.1[r.2.1]?.getD 0) :=
    Computable.option_getD
      (Computable.list_getElem?.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (Computable.fst.comp Computable.snd))
      (Computable.const (0 : ℤ))
  have hgsIdx : Computable (fun r : (ℕ × List ℤ × List ℕ) × (ℕ × ℕ) ↦
      r.1.2.2[r.2.1]?.getD 0) :=
    Computable.option_getD
      (Computable.list_getElem?.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (Computable.fst.comp Computable.snd))
      (Computable.const 0)
  have hz : Partrec (fun r : (ℕ × List ℤ × List ℕ) × (ℕ × ℕ) ↦
      evalGroupZSMul r.1.1 (r.1.2.1[r.2.1]?.getD 0) (r.1.2.2[r.2.1]?.getD 0)) :=
    partrec_evalGroupZSMul.comp ((Computable.fst.comp Computable.fst).pair (hcsIdx.pair hgsIdx))
  have hadd : Partrec₂ (fun (r : (ℕ × List ℤ × List ℕ) × (ℕ × ℕ)) (t : ℕ) ↦
      evalGroupAdd r.1.1 r.2.2 t) :=
    (partrec_evalGroupAdd.comp
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))).to₂
  exact Partrec.to₂ ((Partrec.bind hz hadd).of_eq fun _ ↦ rfl)

private theorem partrec_evalGroupLinCombAux :
    Partrec (fun p : ℕ × List ℤ × List ℕ ↦ evalGroupLinCombAux p.1 p.2.1 p.2.2) :=
  (Partrec.nat_rec (Computable.list_length.comp (Computable.snd.comp Computable.snd))
    (Computable.partrec (primrec_groupZeroCode.to_comp.comp Computable.fst))
    partrec₂_linCombStep).of_eq fun _ ↦ rfl

theorem partrec_evalGroupLinComb :
    Partrec (fun p : ℕ × List ℤ × List ℕ ↦ evalGroupLinComb p.1 p.2.1 p.2.2) := by
  have hcond : Computable (fun p : ℕ × List ℤ × List ℕ ↦
      decide (p.2.1.length = p.2.2.length)) :=
    (Primrec.eq.decide.to_comp.comp
      (Computable.list_length.comp (Computable.fst.comp Computable.snd))
      (Computable.list_length.comp (Computable.snd.comp Computable.snd)))
  refine (Partrec.cond hcond partrec_evalGroupLinCombAux Partrec.none).of_eq fun p ↦ ?_
  dsimp only [evalGroupLinComb]
  by_cases h : p.2.1.length = p.2.2.length
  · rw [decide_eq_true h, Bool.cond_true]; exact (ite_eq_left_iff.mpr fun h' ↦ absurd h h').symm
  · rw [decide_eq_false h, Bool.cond_false]; exact (ite_eq_right_iff.mpr fun h' ↦ absurd h' h).symm

theorem rePred_mem_evalGroupLinComb :
    REPred (fun p : (ℕ × List ℤ × List ℕ) × ℕ ↦ p.2 ∈ evalGroupLinComb p.1.1 p.1.2.1 p.1.2.2) :=
  (PaperLib.partrec_iff_rePred_graph.mp partrec_evalGroupLinComb).of_eq fun _ ↦ Iff.rfl

private def bitIn (mask c : ℕ) : Bool :=
  (mask / 2 ^ c) % 2 == 1

private theorem primrec₂_bitIn : Primrec₂ bitIn :=
  (Primrec.beq.comp
    (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
      (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd)) (Primrec.const 2))
    (Primrec.const 1)).to₂

private def colsMask (r mask : ℕ) : List ℕ :=
  (List.range r).filter (bitIn mask)

private theorem primrec₂_colsMask : Primrec₂ colsMask := by
  refine (PrimrecRel.listFilter (R := fun c mask ↦ bitIn mask c = true) ?_).comp
    (Primrec.list_range.comp Primrec.fst) Primrec.snd |>.of_eq fun ⟨r, mask⟩ ↦ ?_
  · exact (Primrec.eq.comp (primrec₂_bitIn.comp Primrec.snd Primrec.fst) (Primrec.const true))
  · simp [colsMask]

private def detRowStep (r : ℕ) (nFlat : List ℤ) (k : ℕ) (prev : List ℤ)
    (mask idx : ℕ) (acc : ℤ) : ℤ :=
  let col := (colsMask r mask).getD idx 0
  let sign : ℤ := if idx % 2 = 0 then 1 else -1
  let entry := nFlat.getD ((r - (k + 1)) * r + col) 0
  let minor := prev.getD (mask - 2 ^ col) 0
  sign * entry * minor + acc

private def detRowRec (r : ℕ) (nFlat : List ℤ) (k : ℕ) (prev : List ℤ) (mask : ℕ) : ℤ :=
  Nat.rec (0 : ℤ) (fun idx acc ↦ detRowStep r nFlat k prev mask idx acc) (k + 1)

private def detRowSum (r : ℕ) (nFlat prev : List ℤ) (k mask : ℕ) : ℤ :=
  if (colsMask r mask).length = k + 1 then detRowRec r nFlat k prev mask else 0

private def repOnes (n : ℕ) : List ℤ :=
  Nat.rec [] (fun _ acc ↦ (1 : ℤ) :: acc) n

private def detTable (r : ℕ) (nFlat : List ℤ) (k : ℕ) : List ℤ :=
  Nat.rec (repOnes (2 ^ r))
    (fun m prev ↦ (List.range (2 ^ r)).map (detRowSum r nFlat prev m)) k

/-- Computable subset-DP determinant of an `r × r` integer matrix flattened row-major as `nFlat`.
-/
def detList (r : ℕ) (nFlat : List ℤ) : ℤ :=
  (detTable r nFlat r).getD (2 ^ r - 1) 0

private theorem computable_getD_int : Computable₂ (fun (l : List ℤ) (i : ℕ) ↦ l.getD i 0) :=
  Computable₂.mk <|
    Computable.option_getD (Computable.list_getElem?.comp Computable.fst Computable.snd)
      (Computable.const (0 : ℤ))

private theorem computable_getD_nat : Computable₂ (fun (l : List ℕ) (i : ℕ) ↦ l.getD i 0) :=
  Computable₂.mk <|
    Computable.option_getD (Computable.list_getElem?.comp Computable.fst Computable.snd)
      (Computable.const 0)

private theorem computable_repOnes : Computable repOnes :=
  (Computable.nat_rec Computable.id (Computable.const ([] : List ℤ))
    (Computable.list_cons.comp (Computable.const (1 : ℤ))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun _ ↦ rfl

private theorem computable₂_detRowStep :
    Computable₂ (fun (q : ((ℕ × List ℤ) × (ℕ × List ℤ)) × ℕ) (idxAcc : ℕ × ℤ) ↦
      detRowStep q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2 idxAcc.1 idxAcc.2) := by
  let Q := ((ℕ × List ℤ) × (ℕ × List ℤ)) × ℕ
  let rC : Computable (fun x : Q × ℕ × ℤ ↦ x.1.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  let nFC : Computable (fun x : Q × ℕ × ℤ ↦ x.1.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  let kC : Computable (fun x : Q × ℕ × ℤ ↦ x.1.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  let prevC : Computable (fun x : Q × ℕ × ℤ ↦ x.1.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  let maskC : Computable (fun x : Q × ℕ × ℤ ↦ x.1.2) := Computable.snd.comp Computable.fst
  let idxC : Computable (fun x : Q × ℕ × ℤ ↦ x.2.1) := Computable.fst.comp Computable.snd
  let accC : Computable (fun x : Q × ℕ × ℤ ↦ x.2.2) := Computable.snd.comp Computable.snd
  let colC := computable_getD_nat.comp (primrec₂_colsMask.to_comp.comp rC maskC) idxC
  let sgnC := Computable.cond
    (Primrec.beq.to_comp.comp (Primrec.nat_mod.to_comp.comp idxC (Computable.const 2))
      (Computable.const 0))
    (Computable.const (1 : ℤ)) (Computable.const (-1 : ℤ))
  let rowIdxC := Primrec.nat_sub.to_comp.comp rC (Primrec.succ.to_comp.comp kC)
  let entC := computable_getD_int.comp nFC (Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp rowIdxC rC) colC)
  let minC := computable_getD_int.comp prevC (Primrec.nat_sub.to_comp.comp maskC
    (Primrec.nat_pow.to_comp.comp (Computable.const 2) colC))
  refine Computable₂.mk <| (Computability.primrec_int_add.to_comp.comp
    (Computability.primrec_int_mul.to_comp.comp
      (Computability.primrec_int_mul.to_comp.comp sgnC entC) minC) accC).of_eq fun x ↦ ?_
  dsimp only [detRowStep]
  by_cases h : x.2.1 % 2 = 0 <;> simp [h]

private theorem computable_detRowRec :
    Computable (fun q : ((ℕ × List ℤ) × (ℕ × List ℤ)) × ℕ ↦
      detRowRec q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2) :=
  (Computable.nat_rec
    (Primrec.succ.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)))
    (Computable.const (0 : ℤ)) computable₂_detRowStep).of_eq fun _ ↦ rfl

private theorem computable₂_detRowSum :
    Computable₂ (fun (p : (ℕ × List ℤ) × (ℕ × List ℤ)) (mask : ℕ) ↦
      detRowSum p.1.1 p.1.2 p.2.2 p.2.1 mask) := by
  let Q := ((ℕ × List ℤ) × (ℕ × List ℤ)) × ℕ
  have hcond : Computable (fun q : Q ↦
      decide ((colsMask q.1.1.1 q.2).length = q.1.2.1 + 1)) :=
    Primrec.eq.decide.to_comp.comp
      (Computable.list_length.comp (primrec₂_colsMask.to_comp.comp
        (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd))
      (Primrec.succ.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)))
  refine Computable₂.mk <|
    (Computable.cond hcond computable_detRowRec (Computable.const (0 : ℤ))).of_eq fun q ↦ ?_
  dsimp only [detRowSum]
  by_cases h : (colsMask q.1.1.1 q.2).length = q.1.2.1 + 1
  · rw [decide_eq_true h, Bool.cond_true]; exact (ite_eq_left_iff.mpr fun h' ↦ absurd h h').symm
  · rw [decide_eq_false h, Bool.cond_false]; exact (ite_eq_right_iff.mpr fun h' ↦ absurd h' h).symm

theorem computable₂_detList : Computable₂ detList := by
  have hmap : Computable₂ (fun (p : ℕ × List ℤ) (kPrev : ℕ × List ℤ) ↦
      (List.range (2 ^ p.1)).map (detRowSum p.1 p.2 kPrev.2 kPrev.1)) :=
    Computable₂.mk <| Computable.list_map
      (Primrec.list_range.to_comp.comp
        (Primrec.nat_pow.to_comp.comp (Computable.const 2) (Computable.fst.comp Computable.fst)))
      computable₂_detRowSum
  have hrep : Computable (fun p : ℕ × List ℤ ↦ repOnes (2 ^ p.1)) :=
    computable_repOnes.comp (Primrec.nat_pow.to_comp.comp (Computable.const 2) Computable.fst)
  have htab : Computable (fun p : ℕ × List ℤ ↦ detTable p.1 p.2 p.1) :=
    (Computable.nat_rec Computable.fst hrep hmap).of_eq fun _ ↦ rfl
  refine Computable₂.mk <| (computable_getD_int.comp htab (Primrec.pred.to_comp.comp
    (Primrec.nat_pow.to_comp.comp (Computable.const 2) Computable.fst))).of_eq fun p ↦ ?_
  rfl

/-! ### Correctness of `detList` against `Matrix.det` -/

private theorem two_pow_le_of_bitIn {mask c : ℕ} (h : bitIn mask c = true) : 2 ^ c ≤ mask := by
  simp only [bitIn, beq_iff_eq] at h
  have hq : 0 < mask / 2 ^ c := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at h)
  exact (Nat.div_pos_iff.mp hq).2

private theorem sub_div_of_dvd {a b d : ℕ} (hba : b ≤ a) (hd : d ∣ b) :
    (a - b) / d = a / d - b / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp
  · obtain ⟨k, rfl⟩ := hd
    have hsub : (a - d * k) + d * k = a := Nat.sub_add_cancel hba
    have hdiv := congrArg (· / d) hsub
    rw [Nat.add_mul_div_left _ _ hd0] at hdiv
    have hdk : d * k / d = k := Nat.mul_div_cancel_left k hd0
    rw [hdk]; exact Nat.eq_sub_of_add_eq hdiv

private theorem bitIn_sub_two_pow_self {mask c : ℕ} (h : bitIn mask c = true) :
    bitIn (mask - 2 ^ c) c = false := by
  have hle := two_pow_le_of_bitIn h
  simp only [bitIn, beq_iff_eq, beq_eq_false_iff_ne] at h ⊢
  rw [sub_div_of_dvd hle dvd_rfl, Nat.div_self (pow_pos (by decide) c)]
  omega

private theorem bitIn_sub_two_pow_of_lt {mask c d : ℕ} (hc : bitIn mask c = true) (hcd : c < d) :
    bitIn (mask - 2 ^ c) d = bitIn mask d := by
  simp only [bitIn, beq_iff_eq] at hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hcd
  let B : ℕ := 2 ^ (c + k + 1)
  let q : ℕ := mask / B
  let rem : ℕ := mask % B
  have hmask : mask = B * q + rem := (Nat.div_add_mod mask B).symm
  have hrem_lt : rem < B := Nat.mod_lt mask (pow_pos (by decide) _)
  have hB : B = 2 ^ c * 2 ^ (k + 1) := by
    change 2 ^ (c + k + 1) = 2 ^ c * 2 ^ (k + 1)
    rw [← pow_add, add_assoc]
  have hrem_ge : 2 ^ c ≤ rem := by
    by_contra hlt
    push Not at hlt
    have hdiv : mask / 2 ^ c = 2 ^ (k + 1) * q + rem / 2 ^ c := by
      conv_lhs => rw [hmask, hB, mul_assoc]
      exact Nat.mul_add_div (pow_pos (by decide) c) _ _
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    rw [hdiv, Nat.div_eq_of_lt hlt, add_zero] at hc
    obtain ⟨m, hm⟩ := h2
    rw [hm, mul_assoc] at hc
    omega
  have hsub : mask - 2 ^ c = B * q + (rem - 2 ^ c) := by omega
  have hsub_lt : rem - 2 ^ c < B := lt_of_le_of_lt (Nat.sub_le _ _) hrem_lt
  have hsub_div : (mask - 2 ^ c) / B = q := by
    rw [hsub, Nat.mul_add_div (pow_pos (by decide) _), Nat.div_eq_of_lt hsub_lt, add_zero]
  dsimp only [bitIn]
  rw [show (mask - 2 ^ c) / 2 ^ (c + k + 1) = q from hsub_div]

private theorem bitIn_sub_two_pow_of_gt {mask c d : ℕ} (hc : bitIn mask c = true) (hdc : d < c) :
    bitIn (mask - 2 ^ c) d = bitIn mask d := by
  have hle := two_pow_le_of_bitIn hc
  simp only [bitIn, beq_iff_eq] at hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hdc
  have hdvd : 2 ^ d ∣ 2 ^ (d + k + 1) := Nat.pow_dvd_pow 2 (by omega)
  rw [bitIn, bitIn, sub_div_of_dvd hle hdvd]
  have hpow : 2 ^ (d + k + 1) = 2 ^ d * 2 ^ (k + 1) := by
    rw [← pow_add, add_assoc]
  have hquot : 2 ^ (d + k + 1) / 2 ^ d = 2 ^ (k + 1) := by
    rw [hpow, Nat.mul_div_right _ (pow_pos (by decide) d)]
  have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
  have hsub_ge : 2 ^ (k + 1) ≤ mask / 2 ^ d := by
    rw [← hquot]; exact Nat.div_le_div_right hle
  obtain ⟨m, hm⟩ := h2
  have hmod : (mask / 2 ^ d - 2 ^ (k + 1)) % 2 = (mask / 2 ^ d) % 2 := by
    rw [hm]; omega
  rw [hquot, hmod]

private theorem mem_colsMask_iff {r mask c : ℕ} :
    c ∈ colsMask r mask ↔ c < r ∧ bitIn mask c = true := by
  simp [colsMask]

private theorem colsMask_nodup (r mask : ℕ) : (colsMask r mask).Nodup :=
  List.Nodup.filter _ List.nodup_range

private theorem colsMask_sub_two_pow {r mask c : ℕ} (hcr : c < r) (hc : bitIn mask c = true) :
    colsMask r (mask - 2 ^ c) = (colsMask r mask).filter (· != c) := by
  simp only [colsMask, List.filter_filter]
  refine List.filter_congr fun d hd ↦ ?_
  have hdr : d < r := List.mem_range.mp hd
  rcases lt_trichotomy d c with hdc | rfl | hcd
  · have hne : (d != c) = true := bne_iff_ne.mpr hdc.ne
    simp [bitIn_sub_two_pow_of_gt hc hdc, hne]
  · simp [bitIn_sub_two_pow_self hc]
  · have hne : (d != c) = true := bne_iff_ne.mpr hcd.ne'
    simp [bitIn_sub_two_pow_of_lt hc hcd, hne]

private theorem filter_bne_getElem_eq_succAbove {L : List ℕ} (hnodup : L.Nodup) {k : ℕ}
    (hlen : L.length = k + 1) (idx : Fin (k + 1)) :
    (L.filter (· != L[idx.1])).length = k ∧
      ∀ j : Fin k, (L.filter (· != L[idx.1]))[j.1]? = L[(idx.succAbove j).1]? := by
  let p : ℕ → Bool := (· != L[idx.1])
  have hidx_lt : idx.1 < L.length := by omega
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  have htake : (L.take idx.1).filter p = L.take idx.1 := by
    refine List.filter_eq_self.mpr fun x hx ↦ ?_
    rw [bne_iff_ne]
    intro heq
    obtain ⟨m, hm, hxm⟩ := List.mem_iff_getElem.mp hx
    have hmlt : m < L.length := lt_of_lt_of_le hm (List.length_take_le' idx.1 L)
    have hm_idx : m < idx.1 := lt_of_lt_of_le hm (List.length_take_le (i := idx.1) (l := L))
    rw [List.getElem_take] at hxm
    have hmeq : m = idx.1 := congrArg Fin.val (@hinj ⟨m, hmlt⟩ ⟨idx.1, hidx_lt⟩ (hxm.trans heq))
    omega
  have hdrop : (L.drop (idx.1 + 1)).filter p = L.drop (idx.1 + 1) := by
    refine List.filter_eq_self.mpr fun x hx ↦ ?_
    rw [bne_iff_ne]
    intro heq
    obtain ⟨m, hm, hxm⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_drop] at hm
    rw [List.getElem_drop] at hxm
    have hmeq : idx.1 + 1 + m = idx.1 :=
      congrArg Fin.val (@hinj ⟨idx.1 + 1 + m, by omega⟩ ⟨idx.1, hidx_lt⟩ (hxm.trans heq))
    omega
  have hsplit : L = L.take idx.1 ++ L[idx.1] :: L.drop (idx.1 + 1) := by
    conv_lhs => rw [← List.take_append_drop idx.1 L]
    rw [List.drop_eq_getElem_cons hidx_lt]
  have hfilt : L.filter p = L.take idx.1 ++ L.drop (idx.1 + 1) := by
    conv_lhs => rw [hsplit, List.filter_append, List.filter_cons]
    simp [p, htake, hdrop]
  have hflen : (L.filter p).length = k := by
    rw [hfilt, List.length_append, List.length_take_of_le (by omega), List.length_drop]
    omega
  refine ⟨hflen, fun j ↦ ?_⟩
  rw [hfilt]
  by_cases hj : j.1 < idx.1
  · have hj_take : j.1 < (L.take idx.1).length := by
      rw [List.length_take_of_le (by omega)]; exact hj
    rw [List.getElem?_append_left hj_take, List.getElem?_take_of_lt hj,
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_iff_succ_le.mpr (Nat.succ_le_of_lt hj))]
    rfl
  · have hj_ge : idx.1 ≤ j.1 := Nat.le_of_not_lt hj
    have hj_take : (L.take idx.1).length ≤ j.1 := by
      rw [List.length_take_of_le (by omega)]; exact hj_ge
    rw [List.getElem?_append_right hj_take, List.length_take_of_le (by omega), List.getElem?_drop,
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hj_ge)]
    congr 1; simp only [Fin.val_succ]; omega

private def submatOfMask {r : ℕ} (N : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) (hk : k ≤ r)
    (mask : ℕ) (hlen : (colsMask r mask).length = k) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j ↦
    N ⟨r - k + i.1, by omega⟩
      ⟨(colsMask r mask)[j.1]'(hlen ▸ j.2),
        (mem_colsMask_iff.mp (List.getElem_mem (hlen ▸ j.2))).1⟩

private theorem detTable_length (r : ℕ) (nFlat : List ℤ) (k : ℕ) :
    (detTable r nFlat k).length = 2 ^ r := by
  induction k with
  | zero =>
    change (repOnes (2 ^ r)).length = 2 ^ r
    suffices ∀ m : ℕ, (repOnes m).length = m from this (2 ^ r)
    intro m; induction m with
    | zero => rfl
    | succ m ih => change ((1 : ℤ) :: repOnes m).length = m + 1; simp [ih]
  | succ k ih =>
    change ((List.range (2 ^ r)).map (detRowSum r nFlat (detTable r nFlat k) k)).length = 2 ^ r
    simp

private theorem detTable_getD_eq_det {r : ℕ} (N : Matrix (Fin r) (Fin r) ℤ) (nFlat : List ℤ)
    (hn : ∀ i j : Fin r, nFlat.getD (i.1 * r + j.1) 0 = N i j) :
    ∀ k (hk : k ≤ r) mask (_hmask : mask < 2 ^ r) (hlen : (colsMask r mask).length = k),
      (detTable r nFlat k).getD mask 0 = (submatOfMask N k hk mask hlen).det := by
  intro k
  induction k with
  | zero =>
    intro hk mask hmask hlen
    have hrep : ∀ n i, i < n → (repOnes n).getD i 0 = 1 := by
      intro n
      induction n with
      | zero => intro i hi; omega
      | succ n ih =>
        intro i hi
        cases i with
        | zero => rfl
        | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)
    change (repOnes (2 ^ r)).getD mask 0 = (submatOfMask N 0 hk mask hlen).det
    rw [hrep (2 ^ r) mask hmask, Matrix.det_isEmpty]
  | succ k ih =>
    intro hk mask hmask hlen
    have htab_get : (detTable r nFlat (k + 1)).getD mask 0 =
        detRowSum r nFlat (detTable r nFlat k) k mask := by
      change ((List.range (2 ^ r)).map
        (detRowSum r nFlat (detTable r nFlat k) k)).getD mask 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hmask]
      rfl
    rw [htab_get, detRowSum, ite_eq_left_iff.mpr fun h ↦ absurd hlen h, detRowRec]
    have hsum : ∀ m (hm : m ≤ k + 1),
        Nat.rec (0 : ℤ)
          (fun idx acc ↦ detRowStep r nFlat k (detTable r nFlat k) mask idx acc) m =
          ∑ idx : Fin m,
            (if idx.1 % 2 = 0 then (1 : ℤ) else -1) *
              nFlat.getD ((r - (k + 1)) * r +
                (colsMask r mask)[idx.1]'(lt_of_lt_of_le idx.2 (by omega))) 0 *
              (detTable r nFlat k).getD
                (mask - 2 ^ ((colsMask r mask)[idx.1]'(lt_of_lt_of_le idx.2 (by omega)))) 0 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ihm =>
        change detRowStep r nFlat k (detTable r nFlat k) mask m
          (Nat.rec (0 : ℤ)
            (fun idx acc ↦ detRowStep r nFlat k (detTable r nFlat k) mask idx acc) m) = _
        rw [ihm (Nat.le_of_lt hm), detRowStep]
        have hcol : (colsMask r mask).getD m 0 =
            (colsMask r mask)[m]'(lt_of_lt_of_le (Nat.lt_succ_self m) (by omega)) := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (lt_of_lt_of_le (Nat.lt_succ_self m) (by omega))]
          rfl
        rw [hcol, Fin.sum_univ_castSucc, add_comm]
        rfl
    rw [hsum (k + 1) le_rfl, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hidx_len : idx.1 < (colsMask r mask).length := by omega
    let c := (colsMask r mask)[idx.1]'hidx_len
    have hc_mem : c ∈ colsMask r mask := List.getElem_mem hidx_len
    have hcr : c < r := (mem_colsMask_iff.mp hc_mem).1
    have hcb : bitIn mask c = true := (mem_colsMask_iff.mp hc_mem).2
    have hsgn : (if idx.1 % 2 = 0 then (1 : ℤ) else -1) = (-1 : ℤ) ^ idx.1 := by
      split_ifs with h
      · exact (Even.neg_one_pow (Nat.even_iff.mpr h)).symm
      · exact (Odd.neg_one_pow (Nat.not_even_iff_odd.mp (Nat.even_iff.not.mpr h))).symm
    have hent : nFlat.getD ((r - (k + 1)) * r + c) 0 =
        submatOfMask N (k + 1) hk mask hlen 0 idx := by
      simpa [submatOfMask, c] using hn ⟨r - (k + 1), by omega⟩ ⟨c, hcr⟩
    have hmask' : mask - 2 ^ c < 2 ^ r := lt_of_le_of_lt (Nat.sub_le _ _) hmask
    obtain ⟨hlen', hget'⟩ := filter_bne_getElem_eq_succAbove (colsMask_nodup r mask) hlen idx
    have hlen_sub : (colsMask r (mask - 2 ^ c)).length = k := by
      rw [colsMask_sub_two_pow hcr hcb]; exact hlen'
    have hih := ih (Nat.le_of_lt hk) (mask - 2 ^ c) hmask' hlen_sub
    have hsub_eq : submatOfMask N k (Nat.le_of_lt hk) (mask - 2 ^ c) hlen_sub =
        (submatOfMask N (k + 1) hk mask hlen).submatrix Fin.succ idx.succAbove := by
      ext i j
      simp only [submatOfMask, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ]
      have hcol_j := hget' j
      have hj_sub : j.1 < (colsMask r (mask - 2 ^ c)).length := by omega
      have hs_len : (idx.succAbove j).1 < (colsMask r mask).length := by omega
      rw [← colsMask_sub_two_pow hcr hcb,
        List.getElem?_eq_getElem hj_sub,
        List.getElem?_eq_getElem hs_len,
        Option.some.injEq] at hcol_j
      congr 1
      · exact Fin.ext (show r - k + i.1 = r - (k + 1) + (i.1 + 1) by omega)
      · exact Fin.ext hcol_j
    rw [hsgn, hent, hih, hsub_eq]

private theorem colsMask_all_ones (r : ℕ) : colsMask r (2 ^ r - 1) = List.range r := by
  simp only [colsMask]
  refine List.filter_eq_self.mpr fun c hc ↦ ?_
  have hcr : c < r := List.mem_range.mp hc
  have hpow : 2 ^ r = 2 ^ c * 2 ^ (r - c) := by
    rw [← pow_add, Nat.add_sub_of_le hcr.le]
  have hge1 : 1 ≤ 2 ^ (r - c) := Nat.one_le_pow _ _ (by decide)
  have hge2 : 2 ∣ 2 ^ (r - c) := dvd_pow_self 2 (by omega)
  have hdiv : (2 ^ r - 1) / 2 ^ c = 2 ^ (r - c) - 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge1
    have hsplit : 2 ^ r - 1 = 2 ^ c * m + (2 ^ c - 1) := by
      rw [hpow, hm, mul_add, mul_one]; have := Nat.one_le_pow c 2 (by decide); omega
    rw [hsplit, Nat.mul_add_div (pow_pos (by decide) c),
      Nat.div_eq_of_lt (by have := Nat.one_le_pow c 2 (by decide); omega), add_zero]
    omega
  simp only [bitIn, beq_iff_eq, hdiv]
  obtain ⟨k, hk⟩ := hge2
  rw [hk]; omega

/-- Correctness of the computable determinant `detList`: for any `r × r` integer matrix `N` whose
row-major entries match `nFlat`, `detList r nFlat = N.det`. -/
theorem detList_eq_matrix_det {r : ℕ} (N : Matrix (Fin r) (Fin r) ℤ) (nFlat : List ℤ)
    (hn : ∀ i j : Fin r, nFlat.getD (i.1 * r + j.1) 0 = N i j) :
    detList r nFlat = N.det := by
  have hmask : 2 ^ r - 1 < 2 ^ r := Nat.sub_lt (pow_pos (by decide) r) zero_lt_one
  have hlen : (colsMask r (2 ^ r - 1)).length = r := by
    rw [colsMask_all_ones, List.length_range]
  have hdp := detTable_getD_eq_det N nFlat hn r le_rfl (2 ^ r - 1) hmask hlen
  change (detTable r nFlat r).getD (2 ^ r - 1) 0 = (submatOfMask N r le_rfl (2 ^ r - 1) hlen).det
    at hdp
  have hmat : submatOfMask N r le_rfl (2 ^ r - 1) hlen = N := by
    ext i j
    simp only [submatOfMask, Matrix.of_apply]
    have hj_len : j.1 < (colsMask r (2 ^ r - 1)).length := by omega
    have h1 : (colsMask r (2 ^ r - 1))[j.1]'hj_len = j.1 := by
      have hmask_get : (colsMask r (2 ^ r - 1))[j.1]? = (List.range r)[j.1]? := by
        rw [colsMask_all_ones]
      rw [List.getElem?_eq_getElem hj_len,
        List.getElem?_eq_getElem (by rw [List.length_range]; exact j.2),
        Option.some.injEq, List.getElem_range] at hmask_get
      exact hmask_get
    congr 1
    · exact Fin.ext (by simp)
    · exact Fin.ext h1
  rw [detList, hdp, hmat]

/-! ### Subgroup code coercion and $\mathbf{0}'$-computable torsion search -/

/-- Partial coercion lifting a code `x ∈ compSet a` to an element of `compSubgroup he ha`,
defaulting to `0` if `x ∉ compSet a`. -/
noncomputable def compSubgroupElem {e a : ℕ} (he : IsCompAbelianGroupIndex e)
    (ha : IsCompSubgroupIndex he a) (x : ℕ) : compSubgroup he ha :=
  by
    classical
    exact if hx : x ∈ compSet a then ⟨⟨x, ha.subset_dom hx⟩, (mem_compSubgroup_iff _).mpr hx⟩
      else 0

@[simp]
theorem compSubgroupElem_val {e a : ℕ} {he : IsCompAbelianGroupIndex e}
    {ha : IsCompSubgroupIndex he a} {x : ℕ} (hx : x ∈ compSet a) :
    (compSubgroupElem he ha x).1.val = x := by
  dsimp only [compSubgroupElem]
  split_ifs
  rfl

theorem compSubgroupElem_injective_on {e a : ℕ} {he : IsCompAbelianGroupIndex e}
    {ha : IsCompSubgroupIndex he a} {x y : ℕ} (hx : x ∈ compSet a) (hy : y ∈ compSet a)
    (h : compSubgroupElem he ha x = compSubgroupElem he ha y) : x = y := by
  have hval := congrArg (fun z : compSubgroup he ha ↦ z.1.val) h
  simpa [hx, hy] using hval

/-- Predicate characterizing a duplicate-free list `T` enumerating the torsion subgroup
`AddCommGroup.torsion (compSubgroup he ha)`. -/
def IsTorsionCodeList (e a : ℕ) (T : List ℕ) : Prop :=
  T.Nodup ∧
    (∀ x ∈ T, x ∈ compSet a ∧ ∃ n : ℕ, 0 < n ∧ groupZeroCode e ∈ evalGroupNSMul e n x) ∧
    ¬ (∃ p : ℕ × ℕ, 0 < p.2 ∧ p.1 ∈ compSet a ∧ p.1 ∉ T ∧
      groupZeroCode e ∈ evalGroupNSMul e p.2 p.1)

theorem isTorsionCodeList_def (e a : ℕ) (T : List ℕ) :
    IsTorsionCodeList e a T =
      (T.Nodup ∧
        (∀ x ∈ T, x ∈ compSet a ∧ ∃ n : ℕ, 0 < n ∧ groupZeroCode e ∈ evalGroupNSMul e n x) ∧
        ¬ (∃ p : ℕ × ℕ, 0 < p.2 ∧ p.1 ∈ compSet a ∧ p.1 ∉ T ∧
          groupZeroCode e ∈ evalGroupNSMul e p.2 p.1)) := by rfl

private theorem computablePredIn_isTorsionCodeList :
    ComputablePredIn {(∅ : Set ℕ).jump.oracle}
      (fun p : (ℕ × ℕ) × List ℕ ↦ IsTorsionCodeList p.1.1 p.1.2 p.2) := by
  let O : Set (ℕ →. ℕ) := {(∅ : Set ℕ).jump.oracle}
  have h1 : ComputablePredIn O (fun p : (ℕ × ℕ) × List ℕ ↦ p.2.Nodup) :=
    computablePredIn_of_computablePred (primrecPred_list_nodup.comp Primrec.snd).computablePred
  have hmem_a : REPred (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦ q.2 ∈ compSet q.1.1.2) :=
    (rePred_preimage rePred_mem_compSet
      ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)).of_eq
      fun _ ↦ Iff.rfl
  have hnsmul : REPred (fun r : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ ↦
      groupZeroCode r.1.1.1.1 ∈ evalGroupNSMul r.1.1.1.1 r.2 r.1.2) :=
    (rePred_preimage rePred_mem_evalGroupNSMul
      (((Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))).pair
        (Computable.snd.pair (Computable.snd.comp Computable.fst))).pair
        (primrec_groupZeroCode.to_comp.comp
          (Computable.fst.comp (Computable.fst.comp
            (Computable.fst.comp Computable.fst)))))).of_eq fun _ ↦ Iff.rfl
  have hpos : REPred (fun r : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ ↦ 0 < r.2) :=
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).computablePred.to_re
  have hex_n : REPred (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦
      ∃ n : ℕ, 0 < n ∧ groupZeroCode q.1.1.1 ∈ evalGroupNSMul q.1.1.1 n q.2) :=
    PaperLib.REPred.exists_primcodable (hpos.and hnsmul)
  have hR_comp : ComputablePredIn O (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦
      q.2 ∈ compSet q.1.1.2 ∧
        ∃ n : ℕ, 0 < n ∧ groupZeroCode q.1.1.1 ∈ evalGroupNSMul q.1.1.1 n q.2) :=
    computablePredIn_zeroJump_of_rePred (hmem_a.and hex_n)
  have h2 : ComputablePredIn O (fun p : (ℕ × ℕ) × List ℕ ↦
      ∀ x ∈ p.2, x ∈ compSet p.1.2 ∧
        ∃ n : ℕ, 0 < n ∧ groupZeroCode p.1.1 ∈ evalGroupNSMul p.1.1 n x) :=
    ComputablePredIn.forall_mem_list ComputableIn.snd hR_comp
  have h3_pos : REPred (fun q : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) ↦ 0 < q.2.2) :=
    (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp Primrec.snd)).computablePred.to_re
  have h3_mem : REPred (fun q : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) ↦ q.2.1 ∈ compSet q.1.1.2) :=
    (rePred_preimage rePred_mem_compSet
      ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.fst.comp Computable.snd))).of_eq fun _ ↦ Iff.rfl
  have h3_not : REPred (fun q : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) ↦ q.2.1 ∉ q.1.2) :=
    (primrecPred_mem_list_nat.comp
      ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.fst))).not.computablePred.to_re
  have h3_nsmul : REPred (fun q : ((ℕ × ℕ) × List ℕ) × (ℕ × ℕ) ↦
      groupZeroCode q.1.1.1 ∈ evalGroupNSMul q.1.1.1 q.2.2 q.2.1) :=
    (rePred_preimage rePred_mem_evalGroupNSMul
      (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.snd.comp Computable.snd).pair (Computable.fst.comp Computable.snd))).pair
        (primrec_groupZeroCode.to_comp.comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst))))).of_eq fun _ ↦ Iff.rfl
  have h3_re : REPred (fun p : (ℕ × ℕ) × List ℕ ↦
      ∃ q : ℕ × ℕ, 0 < q.2 ∧ q.1 ∈ compSet p.1.2 ∧ q.1 ∉ p.2 ∧
        groupZeroCode p.1.1 ∈ evalGroupNSMul p.1.1 q.2 q.1) :=
    PaperLib.REPred.exists_primcodable (h3_pos.and (h3_mem.and (h3_not.and h3_nsmul)))
  have h3 : ComputablePredIn O (fun p : (ℕ × ℕ) × List ℕ ↦
      ¬ ∃ q : ℕ × ℕ, 0 < q.2 ∧ q.1 ∈ compSet p.1.2 ∧ q.1 ∉ p.2 ∧
        groupZeroCode p.1.1 ∈ evalGroupNSMul p.1.1 q.2 q.1) :=
    (computablePredIn_zeroJump_of_rePred h3_re).not
  exact (h1.and (h2.and h3)).of_eq fun _ ↦ Iff.rfl

private theorem exists_findTorsionList :
    ∃ s : ℕ × ℕ →. List ℕ, RecursiveIn {(∅ : Set ℕ).jump.oracle} s ∧
      (∀ p, (s p).Dom ↔ ∃ T, IsTorsionCodeList p.1 p.2 T) ∧
      ∀ p, ∀ T ∈ s p, IsTorsionCodeList p.1 p.2 T :=
  exists_zeroJump_selector computablePredIn_isTorsionCodeList.rePredIn

/-- $\mathbf{0}'$-recursive partial selector computing a duplicate-free list of codes for the
torsion subgroup of $C_a \le \mathcal{G}_e$. -/
noncomputable def findTorsionList : ℕ × ℕ →. List ℕ :=
  exists_findTorsionList.choose

theorem recursiveIn_zeroJump_findTorsionList :
    RecursiveIn {(∅ : Set ℕ).jump.oracle} findTorsionList :=
  exists_findTorsionList.choose_spec.1

private theorem findTorsionList_dom_iff (p : ℕ × ℕ) :
    (findTorsionList p).Dom ↔ ∃ T, IsTorsionCodeList p.1 p.2 T :=
  exists_findTorsionList.choose_spec.2.1 p

private theorem findTorsionList_sound {p : ℕ × ℕ} {T : List ℕ} (hT : T ∈ findTorsionList p) :
    IsTorsionCodeList p.1 p.2 T :=
  exists_findTorsionList.choose_spec.2.2 p T hT

/-- The torsion subgroup of any finitely generated abelian group is finite. -/
theorem finite_torsion_of_fg (A : Type*) [AddCommGroup A] [AddGroup.FG A] :
    Finite (AddCommGroup.torsion A) := by
  classical
  obtain ⟨n, ι, _, p, hp, e, ⟨eA⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := A)
  have _ : ∀ i, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  let T := ⨁ i : ι, ZMod (p i ^ e i)
  have _ : Finite T := Finite.of_equiv _ (DirectSum.addEquivProd _).symm.toEquiv
  let f : AddCommGroup.torsion A → T := fun t ↦ (eA t.1).2
  refine Finite.of_injective f fun t₁ t₂ h ↦ Subtype.ext (eA.injective (Prod.ext ?_ h))
  have htf : ∀ (g : Fin n →₀ ℤ), IsOfFinAddOrder g → g = 0 := fun g hg ↦ by
    rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp hg with ⟨m, hm, hmg⟩
    ext j
    have hmul : (m : ℤ) * g j = 0 := by
      have := congrFun (congrArg DFunLike.coe hmg) j
      simpa [nsmul_eq_mul] using this
    exact (mul_eq_zero.mp hmul).resolve_left (Int.natCast_ne_zero.mpr hm.ne')
  have ht1 : (eA t₁.1).1 = 0 := htf _ (by
    rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp
      ((AddCommGroup.mem_torsion t₁.1).mp t₁.2) with ⟨m, hm, h1⟩
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, ?_⟩
    have hm_map : m • (eA t₁.1) = 0 := by rw [← map_nsmul, h1, map_zero]
    exact congrArg Prod.fst hm_map)
  have ht2 : (eA t₂.1).1 = 0 := htf _ (by
    rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp
      ((AddCommGroup.mem_torsion t₂.1).mp t₂.2) with ⟨m, hm, h2⟩
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, ?_⟩
    have hm_map : m • (eA t₂.1) = 0 := by rw [← map_nsmul, h2, map_zero]
    exact congrArg Prod.fst hm_map)
  rw [ht1, ht2]

/-- Specification of `findTorsionList`: for any finitely generated computable subgroup
`A = compSubgroup he ha`, `findTorsionList (e, a)` converges to a duplicate-free list `T` of
codes in `compSet a` enumerating `AddCommGroup.torsion A`. -/
theorem findTorsionList_spec {e a : ℕ} (he : IsCompAbelianGroupIndex e)
    (ha : IsCompSubgroupIndex he a) [AddGroup.FG (compSubgroup he ha)] :
    ∃ T ∈ findTorsionList (e, a),
      T.Nodup ∧ (∀ x ∈ T, x ∈ compSet a) ∧
        ∀ x : compSubgroup he ha, x.1.val ∈ T ↔ x ∈ AddCommGroup.torsion (compSubgroup he ha) := by
  classical
  have _ : Finite (AddCommGroup.torsion (compSubgroup he ha)) :=
    finite_torsion_of_fg (compSubgroup he ha)
  let _ : Fintype (AddCommGroup.torsion (compSubgroup he ha)) := Fintype.ofFinite _
  let T₀ : List ℕ := (Finset.univ : Finset (AddCommGroup.torsion (compSubgroup he ha))).toList.map
    fun t ↦ t.1.1.val
  have hT₀_nodup : T₀.Nodup := by
    refine List.Nodup.map (fun t₁ t₂ h ↦ Subtype.ext (Subtype.ext (CompGroup.ext h))) ?_
    exact Finset.nodup_toList _
  have hT₀_mem : ∀ x, x ∈ T₀ ↔ ∃ t : AddCommGroup.torsion (compSubgroup he ha), t.1.1.val = x :=
    fun x ↦ by simp [T₀]
  have hT₀_valid : IsTorsionCodeList e a T₀ := by
    refine ⟨hT₀_nodup, fun x hx ↦ ?_, ?_⟩
    · obtain ⟨t, rfl⟩ := (hT₀_mem x).mp hx
      refine ⟨(mem_compSubgroup_iff t.1.1).mp t.1.2, ?_⟩
      rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp
        ((AddCommGroup.mem_torsion t.1).mp t.2) with ⟨n, hn, hnt⟩
      refine ⟨n, hn, ?_⟩
      have hnt_val : (n • t.1.1).val = groupZeroCode e := by
        have h0 : n • t.1.1 = 0 := by
          have := congrArg (fun u : compSubgroup he ha ↦ u.1) hnt
          simpa using this
        rw [h0, CompGroup.zero_val he]
      rw [evalGroupNSMul_val he n t.1.1, hnt_val]
      exact Part.mem_some _
    · rintro ⟨⟨x, n⟩, hn, hx_a, hx_nT, hns⟩
      let g : compSubgroup he ha := compSubgroupElem he ha x
      have hg_val : g.1.val = x := compSubgroupElem_val hx_a
      have hns_val : evalGroupNSMul e n g.1.val = Part.some (n • g.1).val :=
        evalGroupNSMul_val he n g.1
      rw [hg_val] at hns_val
      rw [hns_val, Part.mem_some_iff] at hns
      have hg0 : n • g = 0 :=
        Subtype.ext (CompGroup.ext (hns.symm.trans (CompGroup.zero_val he).symm))
      have hg_tor : g ∈ AddCommGroup.torsion (compSubgroup he ha) :=
        (AddCommGroup.mem_torsion g).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, hg0⟩)
      exact hx_nT ((hT₀_mem x).mpr ⟨⟨g, hg_tor⟩, hg_val⟩)
  obtain ⟨T, hT⟩ := Part.dom_iff_mem.mp ((findTorsionList_dom_iff (e, a)).mpr ⟨T₀, hT₀_valid⟩)
  obtain ⟨hT_nodup, hT_mem, hT_complete⟩ := findTorsionList_sound hT
  refine ⟨T, hT, hT_nodup, fun x hx ↦ (hT_mem x hx).1, fun x ↦ ⟨fun hxT ↦ ?_, fun hxtor ↦ ?_⟩⟩
  · obtain ⟨_, n, hn, hns⟩ := hT_mem x.1.val hxT
    rw [evalGroupNSMul_val he n x.1, Part.mem_some_iff] at hns
    exact (AddCommGroup.mem_torsion x).mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨n, hn, Subtype.ext (CompGroup.ext (hns.symm.trans (CompGroup.zero_val he).symm))⟩)
  · by_contra hx_nT
    rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp
      ((AddCommGroup.mem_torsion x).mp hxtor) with ⟨n, hn, hnx⟩
    have hnx_val : (n • x.1).val = groupZeroCode e := by
      have h0 : n • x.1 = 0 := by
        have := congrArg (AddSubgroup.subtype (compSubgroup he ha)) hnx
        simpa [map_nsmul] using this
      rw [h0, CompGroup.zero_val he]
    exact hT_complete ⟨(x.1.val, n), hn, (mem_compSubgroup_iff x.1).mp x.2, hx_nT,
      by rw [evalGroupNSMul_val he n x.1, hnx_val]; exact Part.mem_some _⟩

/-! ### Computable invariant-factor decomposition of a finite torsion list -/

/-- Predicate characterizing an invariant-factor decomposition `(af, qs)` of a torsion list `T`
in $\mathcal{G}_e$. -/
def IsTorsionFactorDecomp (p : ℕ × List ℕ) (res : List ℕ × List ℕ) : Prop :=
  res.1.length = res.2.length ∧
    (∀ x ∈ res.1, x ∈ p.2) ∧
    AddCommGroup.IsInvariantFactorChain res.2 ∧
    (∀ i < res.1.length,
      groupZeroCode p.1 ∈ evalGroupNSMul p.1 (res.2[i]?.getD 0) (res.1[i]?.getD 0) ∧
      ∀ m < res.2[i]?.getD 0, 0 < m →
        ∃ y ∈ evalGroupNSMul p.1 m (res.1[i]?.getD 0), y ≠ groupZeroCode p.1) ∧
    res.2.prod = p.2.length ∧
    ∀ x ∈ p.2, ∃ cs : List ℤ, cs.length = res.1.length ∧ x ∈ evalGroupLinComb p.1 cs res.1

theorem isTorsionFactorDecomp_def (p : ℕ × List ℕ) (res : List ℕ × List ℕ) :
    IsTorsionFactorDecomp p res =
      (res.1.length = res.2.length ∧
        (∀ x ∈ res.1, x ∈ p.2) ∧
        AddCommGroup.IsInvariantFactorChain res.2 ∧
        (∀ i < res.1.length,
          groupZeroCode p.1 ∈ evalGroupNSMul p.1 (res.2[i]?.getD 0) (res.1[i]?.getD 0) ∧
          ∀ m < res.2[i]?.getD 0, 0 < m →
            ∃ y ∈ evalGroupNSMul p.1 m (res.1[i]?.getD 0), y ≠ groupZeroCode p.1) ∧
        res.2.prod = p.2.length ∧
        ∀ x ∈ p.2, ∃ cs : List ℤ, cs.length = res.1.length ∧
          x ∈ evalGroupLinComb p.1 cs res.1) := by rfl

private theorem rePred_tfd_h4_zero :
    REPred (fun r : (ℕ × List ℕ × List ℕ) × ℕ ↦
      groupZeroCode r.1.1 ∈
        evalGroupNSMul r.1.1 (r.1.2.2[r.2]?.getD 0) (r.1.2.1[r.2]?.getD 0)) := by
  have he : Computable (fun r : (ℕ × List ℕ × List ℕ) × ℕ ↦ r.1.1) :=
    Computable.fst.comp Computable.fst
  have hqi : Computable (fun r : (ℕ × List ℕ × List ℕ) × ℕ ↦ r.1.2.2[r.2]?.getD 0) :=
    Computable.option_getD
      (Computable.list_getElem?.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
        Computable.snd)
      (Computable.const 0)
  have hafi : Computable (fun r : (ℕ × List ℕ × List ℕ) × ℕ ↦ r.1.2.1[r.2]?.getD 0) :=
    Computable.option_getD
      (Computable.list_getElem?.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
        Computable.snd)
      (Computable.const 0)
  have hz : Computable (fun r : (ℕ × List ℕ × List ℕ) × ℕ ↦ groupZeroCode r.1.1) :=
    primrec_groupZeroCode.to_comp.comp he
  exact (rePred_preimage rePred_mem_evalGroupNSMul
    ((he.pair (hqi.pair hafi)).pair hz)).of_eq fun _ ↦ Iff.rfl

private theorem rePred_tfd_h4_ne :
    REPred (fun r : ((ℕ × List ℕ) × ℕ) × ℕ ↦
      ∃ y ∈ evalGroupNSMul r.1.1.1 r.2 (r.1.1.2[r.1.2]?.getD 0), y ≠ groupZeroCode r.1.1.1) := by
  have he : Computable (fun w : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ ↦ w.1.1.1.1) :=
    (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have hafi : Computable (fun w : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ ↦ w.1.1.1.2[w.1.1.2]?.getD 0) :=
    Computable.option_getD
      (Computable.list_getElem?.comp
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to_comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).to_comp)
      (Computable.const 0)
  have hmem : REPred (fun w : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ ↦
      w.2 ∈ evalGroupNSMul w.1.1.1.1 w.1.2 (w.1.1.1.2[w.1.1.2]?.getD 0)) :=
    (rePred_preimage rePred_mem_evalGroupNSMul
      ((he.pair ((Primrec.snd.comp Primrec.fst).to_comp.pair hafi)).pair Computable.snd)).of_eq
      fun _ ↦ Iff.rfl
  have hne : REPred (fun w : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ ↦
      w.2 ≠ groupZeroCode w.1.1.1.1) :=
    (Primrec.eq.comp Primrec.snd (primrec_groupZeroCode.comp
      (Primrec.fst.comp (Primrec.fst.comp
        (Primrec.fst.comp Primrec.fst))))).not.computablePred.to_re
  exact PaperLib.REPred.exists_primcodable (hmem.and hne)

private theorem rePred_tfd_h4_inner :
    REPred (fun r : ((ℕ × List ℕ) × ℕ) × ℕ ↦
      0 < r.2 → ∃ y ∈ evalGroupNSMul r.1.1.1 r.2 (r.1.1.2[r.1.2]?.getD 0),
        y ≠ groupZeroCode r.1.1.1) := by
  have h0 : REPred (fun r : ((ℕ × List ℕ) × ℕ) × ℕ ↦ ¬ 0 < r.2) :=
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).not.computablePred.to_re
  exact (h0.or rePred_tfd_h4_ne).of_eq fun _ ↦ imp_iff_not_or.symm

private theorem rePred_tfd_h4_lt_aux :
    REPred (fun r : ((ℕ × List ℕ) × ℕ) × List ℕ ↦
      ∀ m ∈ r.2, 0 < m →
        ∃ y ∈ evalGroupNSMul r.1.1.1 m (r.1.1.2[r.1.2]?.getD 0), y ≠ groupZeroCode r.1.1.1) := by
  have hinner : REPred (fun q : (((ℕ × List ℕ) × ℕ) × List ℕ) × ℕ ↦
      0 < q.2 → ∃ y ∈ evalGroupNSMul q.1.1.1.1 q.2 (q.1.1.1.2[q.1.1.2]?.getD 0),
        y ≠ groupZeroCode q.1.1.1.1) :=
    (rePred_preimage rePred_tfd_h4_inner
      ((Computable.fst.comp Computable.fst).pair Computable.snd)).of_eq fun _ ↦ Iff.rfl
  exact (PaperLib.REPred.forall_mem_list Computable.snd hinner).of_eq fun _ ↦ Iff.rfl

private theorem rePred_tfd_h4_lt :
    REPred (fun p : (ℕ × List ℕ × List ℕ) × ℕ ↦
      ∀ m < p.1.2.2[p.2]?.getD 0, 0 < m →
        ∃ y ∈ evalGroupNSMul p.1.1 m (p.1.2.1[p.2]?.getD 0), y ≠ groupZeroCode p.1.1) := by
  let proj : (ℕ × List ℕ × List ℕ) × ℕ → ((ℕ × List ℕ) × ℕ) × List ℕ :=
    fun p ↦ (((p.1.1, p.1.2.1), p.2), List.range (p.1.2.2[p.2]?.getD 0))
  have hproj : Computable proj :=
    ((Computable.fst.comp Computable.fst).pair
      (Computable.fst.comp (Computable.snd.comp Computable.fst))).pair Computable.snd |>.pair
      (Primrec.list_range.to_comp.comp <| Computable.option_getD
        (Computable.list_getElem?.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
          Computable.snd)
        (Computable.const 0))
  exact (rePred_preimage rePred_tfd_h4_lt_aux hproj).of_eq fun p ↦
    forall_congr' fun m ↦ imp_congr_left List.mem_range

private theorem rePred_tfd_h4 :
    REPred (fun q : ℕ × List ℕ × List ℕ ↦
      ∀ i < q.2.1.length,
        groupZeroCode q.1 ∈ evalGroupNSMul q.1 (q.2.2[i]?.getD 0) (q.2.1[i]?.getD 0) ∧
        ∀ m < q.2.2[i]?.getD 0, 0 < m →
          ∃ y ∈ evalGroupNSMul q.1 m (q.2.1[i]?.getD 0), y ≠ groupZeroCode q.1) := by
  have hlen : Computable (fun q : ℕ × List ℕ × List ℕ ↦ List.range q.2.1.length) :=
    Primrec.list_range.to_comp.comp
      (Computable.list_length.comp (Computable.fst.comp Computable.snd))
  exact (PaperLib.REPred.forall_mem_list hlen
    (rePred_tfd_h4_zero.and rePred_tfd_h4_lt)).of_eq fun q ↦
    forall_congr' fun i ↦ imp_congr_left List.mem_range

private theorem rePred_tfd_h6 :
    REPred (fun q : (ℕ × List ℕ) × List ℕ ↦
      ∀ x ∈ q.1.2, ∃ cs : List ℤ, cs.length = q.2.length ∧ x ∈ evalGroupLinComb q.1.1 cs q.2) := by
  have hlen : REPred (fun r : (((ℕ × List ℕ) × List ℕ) × ℕ) × List ℤ ↦
      r.2.length = r.1.1.2.length) :=
    ((Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp
        Primrec.fst)))).computablePred.to_re).of_eq fun _ ↦ Iff.rfl
  have hlin : REPred (fun r : (((ℕ × List ℕ) × List ℕ) × ℕ) × List ℤ ↦
      r.1.2 ∈ evalGroupLinComb r.1.1.1.1 r.2 r.1.1.2) :=
    (rePred_preimage rePred_mem_evalGroupLinComb
      (((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to_comp.pair
        (Computable.snd.pair
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).to_comp)).pair
        (Primrec.snd.comp Primrec.fst).to_comp)).of_eq fun _ ↦ Iff.rfl
  exact PaperLib.REPred.forall_mem_list (Computable.snd.comp Computable.fst)
    (PaperLib.REPred.exists_primcodable (hlen.and hlin))

private theorem rePred_isTorsionFactorDecomp :
    REPred (fun q : (ℕ × List ℕ) × (List ℕ × List ℕ) ↦ IsTorsionFactorDecomp q.1 q.2) := by
  have h1 : REPred (fun q : (ℕ × List ℕ) × (List ℕ × List ℕ) ↦ q.2.1.length = q.2.2.length) :=
    (Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))).computablePred.to_re
  have h2 : REPred (fun q : (ℕ × List ℕ) × (List ℕ × List ℕ) ↦ ∀ x ∈ q.2.1, x ∈ q.1.2) :=
    PaperLib.REPred.forall_mem_list (Computable.fst.comp Computable.snd) <|
      (primrecPred_mem_list_nat.comp
        (Primrec.snd.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).computablePred.to_re
  have h3 : REPred (fun q : (ℕ × List ℕ) × (List ℕ × List ℕ) ↦
      AddCommGroup.IsInvariantFactorChain q.2.2) :=
    (primrecPred_isInvariantFactorChain.comp
      (Primrec.snd.comp Primrec.snd)).computablePred.to_re
  have h4 : REPred (fun q : (ℕ × List ℕ) × (List ℕ × List ℕ) ↦
      ∀ i < q.2.1.length,
        groupZeroCode q.1.1 ∈ evalGroupNSMul q.1.1 (q.2.2[i]?.getD 0) (q.2.1[i]?.getD 0) ∧
        ∀ m < q.2.2[i]?.getD 0, 0 < m →
          ∃ y ∈ evalGroupNSMul q.1.1 m (q.2.1[i]?.getD 0), y ≠ groupZeroCode q.1.1) :=
    (rePred_preimage rePred_tfd_h4
      ((Primrec.fst.comp Primrec.fst).to_comp.pair Computable.snd)).of_eq fun _ ↦ Iff.rfl
  have h5 : REPred (fun q : (ℕ × List ℕ) × (List ℕ × List ℕ) ↦ q.2.2.prod = q.1.2.length) := by
    have hprod : Computable (fun q : (ℕ × List ℕ) × (List ℕ × List ℕ) ↦ q.2.2.prod) :=
      computable_list_prod.comp (Computable.snd.comp Computable.snd)
    have hlen : Computable (fun q : (ℕ × List ℕ) × (List ℕ × List ℕ) ↦ q.1.2.length) :=
      Computable.list_length.comp (Computable.snd.comp Computable.fst)
    exact (REPred.of_eq (rePred_preimage
      (Primrec.eq.comp Primrec.fst Primrec.snd).computablePred.to_re
      (hprod.pair hlen))) fun _ ↦ Iff.rfl
  have h6 : REPred (fun q : (ℕ × List ℕ) × (List ℕ × List ℕ) ↦
      ∀ x ∈ q.1.2, ∃ cs : List ℤ, cs.length = q.2.1.length ∧
        x ∈ evalGroupLinComb q.1.1 cs q.2.1) :=
    (rePred_preimage rePred_tfd_h6 (Computable.fst.pair (Computable.fst.comp Computable.snd))).of_eq
      fun _ ↦ Iff.rfl
  exact (h1.and (h2.and (h3.and (h4.and (h5.and h6))))).of_eq fun _ ↦ Iff.rfl

private theorem exists_decomposeFiniteTorsion :
    ∃ s : ℕ × List ℕ →. List ℕ × List ℕ, Partrec s ∧
      (∀ p res, res ∈ s p → IsTorsionFactorDecomp p res) ∧
      ∀ p, (s p).Dom ↔ ∃ res, IsTorsionFactorDecomp p res :=
  PaperLib.REPred.exists_partrec_selector (R := IsTorsionFactorDecomp) rePred_isTorsionFactorDecomp

/-- Partial recursive selector computing an invariant-factor decomposition `(af, qs)` for a finite
list `T` of torsion codes in $\mathcal{G}_e$. -/
noncomputable def decomposeFiniteTorsion : ℕ × List ℕ →. List ℕ × List ℕ :=
  exists_decomposeFiniteTorsion.choose

theorem partrec_decomposeFiniteTorsion : Partrec decomposeFiniteTorsion :=
  exists_decomposeFiniteTorsion.choose_spec.1

theorem partrec₂_decomposeFiniteTorsion : Partrec₂ (fun e T ↦ decomposeFiniteTorsion (e, T)) :=
  Partrec.to₂ partrec_decomposeFiniteTorsion

private theorem decomposeFiniteTorsion_sound {p : ℕ × List ℕ} {res : List ℕ × List ℕ}
    (h : res ∈ decomposeFiniteTorsion p) : IsTorsionFactorDecomp p res :=
  exists_decomposeFiniteTorsion.choose_spec.2.1 p res h

private theorem decomposeFiniteTorsion_dom_iff (p : ℕ × List ℕ) :
    (decomposeFiniteTorsion p).Dom ↔ ∃ res, IsTorsionFactorDecomp p res :=
  exists_decomposeFiniteTorsion.choose_spec.2.2 p

/-- Specification of `decomposeFiniteTorsion`: whenever `T` is a duplicate-free list of codes in
`compSet a` enumerating `AddCommGroup.torsion (compSubgroup he ha)`,
`decomposeFiniteTorsion (e, T)` converges to `(af, qs)` giving the canonical invariant factors `qs`
and internal direct-sum cyclic generators `af` of the torsion subgroup. -/
theorem decomposeFiniteTorsion_spec {e a : ℕ} (he : IsCompAbelianGroupIndex e)
    (ha : IsCompSubgroupIndex he a) [AddGroup.FG (compSubgroup he ha)] {T : List ℕ}
    (hT_nodup : T.Nodup) (hT_sub : ∀ x ∈ T, x ∈ compSet a)
    (hT_tor : ∀ x : compSubgroup he ha,
      x.1.val ∈ T ↔ x ∈ AddCommGroup.torsion (compSubgroup he ha)) :
    ∃ af qs : List ℕ, (af, qs) ∈ decomposeFiniteTorsion (e, T) ∧
      af.length = qs.length ∧
      (∀ x ∈ af, x ∈ compSet a) ∧
      (∀ x ∈ af, x ∈ T) ∧
      AddCommGroup.IsInvariantFactorChain qs ∧
      qs = @AddCommGroup.invariantFactors (AddCommGroup.torsion (compSubgroup he ha)) _
        (finite_torsion_of_fg (compSubgroup he ha)) ∧
      (∀ (i : ℕ) (hi1 : i < af.length) (hi2 : i < qs.length),
        addOrderOf (compSubgroupElem he ha af[i]) = qs[i]) ∧
      DirectSum.IsInternal (fun i : Fin af.length ↦
        (AddSubgroup.zmultiples (compSubgroupElem he ha af[i.1])).comap
          (AddCommGroup.torsion (compSubgroup he ha)).subtype) := by
  classical
  let A := compSubgroup he ha
  let Af := AddCommGroup.torsion A
  have hfinAf : Finite Af := finite_torsion_of_fg A
  let _ : Fintype Af := Fintype.ofFinite Af
  let qs₀ : List ℕ := AddCommGroup.invariantFactors Af
  have hqs₀_chain : AddCommGroup.IsInvariantFactorChain qs₀ :=
    AddCommGroup.isInvariantFactorChain_invariantFactors Af
  obtain ⟨eAf⟩ := AddCommGroup.nonempty_addEquiv_invariantFactors Af
  let basisAf : Fin qs₀.length → Af := fun i ↦ eAf.symm (Pi.single i (1 : ZMod qs₀[i.1]))
  let af₀ : List ℕ := List.ofFn fun i : Fin qs₀.length ↦ (basisAf i).1.1.val
  have hT_card : T.length = Nat.card Af := by
    let f : Af → {x : ℕ // x ∈ T} := fun t ↦ ⟨t.1.1.val, (hT_tor t.1).mpr t.2⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun t₁ t₂ h ↦ Subtype.ext (Subtype.ext (CompGroup.ext (congrArg Subtype.val h))),
        fun ⟨x, hx⟩ ↦ ?_⟩
      let g : A := compSubgroupElem he ha x
      have hg_tor : g ∈ Af := (hT_tor g).mp (by simpa [g, hT_sub x hx] using hx)
      exact ⟨⟨g, hg_tor⟩, Subtype.ext (compSubgroupElem_val (hT_sub x hx))⟩
    have hcard_sub : Fintype.card {x : ℕ // x ∈ T} = T.length := by
      rw [Fintype.card_of_subtype T.toFinset (fun _ ↦ List.mem_toFinset),
        List.toFinset_card_of_nodup hT_nodup]
    rw [Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, hcard_sub]
  have hvalid : IsTorsionFactorDecomp (e, T) (af₀, qs₀) := by
    refine ⟨by simp [af₀], fun x hx ↦ ?_, hqs₀_chain, fun i hi ↦ ?_, ?_, fun x hxT ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact (hT_tor (basisAf i).1).mpr (basisAf i).2
    · have hi' : i < qs₀.length := by simpa [af₀] using hi
      have hqi_pos : 0 < qs₀[i] := hqs₀_chain.pos (List.getElem_mem hi')
      have _ : NeZero qs₀[i] := ⟨hqi_pos.ne'⟩
      have hqs_get : qs₀[i]?.getD 0 = qs₀[i] := by
        rw [List.getElem?_eq_getElem hi', Option.getD_some]
      have haf_get : af₀[i]?.getD 0 = (basisAf ⟨i, hi'⟩).1.1.val := by
        rw [List.getElem?_eq_getElem hi, Option.getD_some]; simp [af₀]
      rw [hqs_get, haf_get]
      have hord_single : addOrderOf (Pi.single ⟨i, hi'⟩ (1 : ZMod qs₀[i]) :
          ∀ j : Fin qs₀.length, ZMod qs₀[j]) = qs₀[i] := by
        rw [addOrderOf_eq_iff hqi_pos]
        refine ⟨?_, fun m hm hm0 heqm ↦ ?_⟩
        · ext j
          simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
          by_cases hj : j = ⟨i, hi'⟩
          · subst hj; simp
          · simp [hj]
        · have h1 : (m • (Pi.single ⟨i, hi'⟩ (1 : ZMod qs₀[i]) :
              ∀ j : Fin qs₀.length, ZMod qs₀[j])) ⟨i, hi'⟩ = 0 := congrFun heqm ⟨i, hi'⟩
          simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one] at h1
          have hlt : m < qs₀[i] := hm
          have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd m qs₀[i]).mp (by simpa using h1)
          exact absurd (Nat.le_of_dvd hm0 (Int.natCast_dvd_natCast.mp hdvd)) (not_le_of_gt hlt)
      have hord_b : addOrderOf (basisAf ⟨i, hi'⟩) = qs₀[i] := by
        simpa [basisAf] using
          (AddEquiv.addOrderOf_eq eAf.symm (Pi.single ⟨i, hi'⟩ (1 : ZMod qs₀[i]))).trans
            hord_single
      refine ⟨?_, fun m hm hm0 ↦ ?_⟩
      · have h0 : qs₀[i] • (basisAf ⟨i, hi'⟩).1.1 = 0 := by
          have h0' : qs₀[i] • basisAf ⟨i, hi'⟩ = 0 := by
            rw [← hord_b]; exact addOrderOf_nsmul_eq_zero _
          have h0'' : qs₀[i] • (basisAf ⟨i, hi'⟩).1 = 0 := by
            have := congrArg (AddSubgroup.subtype Af) h0'
            simpa [map_nsmul] using this
          have := congrArg (AddSubgroup.subtype A) h0''
          simpa [map_nsmul] using this
        rw [evalGroupNSMul_val he qs₀[i] (basisAf ⟨i, hi'⟩).1.1, h0, CompGroup.zero_val he]
        exact Part.mem_some _
      · refine ⟨(m • (basisAf ⟨i, hi'⟩).1.1).val, by
          rw [evalGroupNSMul_val he m (basisAf ⟨i, hi'⟩).1.1]; exact Part.mem_some _, fun heq ↦ ?_⟩
        have hm0' : m • basisAf ⟨i, hi'⟩ = 0 :=
          Subtype.ext (Subtype.ext (CompGroup.ext (heq.trans (CompGroup.zero_val he).symm)))
        exact absurd (Nat.le_of_dvd hm0 (hord_b ▸ addOrderOf_dvd_of_nsmul_eq_zero hm0'))
          (not_le_of_gt hm)
    · rw [hT_card]; exact AddCommGroup.prod_invariantFactors Af
    · let g : A := compSubgroupElem he ha x
      have hg_tor : g ∈ Af := (hT_tor g).mp (by simpa [g, hT_sub x hxT] using hxT)
      let f : ∀ j : Fin qs₀.length, ZMod qs₀[j] := eAf ⟨g, hg_tor⟩
      let cs : List ℤ := List.ofFn fun j : Fin qs₀.length ↦ ((f j).val : ℤ)
      have _ : ∀ m : Fin qs₀.length, NeZero qs₀[m.1] := fun m ↦
        ⟨(hqs₀_chain.pos (List.getElem_mem m.2)).ne'⟩
      have hsum_f : (∑ j : Fin qs₀.length, ((f j).val : ℤ) •
          Pi.single j (1 : ZMod qs₀[j])) = f := by
        ext m
        rw [Finset.sum_apply, Finset.sum_eq_single m (fun j _ hjm ↦ by simp [hjm])
          (fun hm ↦ by simp at hm)]
        simp only [Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, mul_one, Int.cast_natCast]
        exact ZMod.natCast_zmod_val (f m)
      have hsum_b : (∑ j : Fin qs₀.length, ((f j).val : ℤ) • (basisAf j).1.1) = g.1 := by
        have hsub1 := congrArg (AddSubgroup.subtype Af) (congrArg eAf.symm hsum_f)
        have hsub2 := congrArg (AddSubgroup.subtype A) hsub1
        simp only [map_sum, map_zsmul] at hsub2
        change (∑ x : Fin qs₀.length, ((f x).val : ℤ) • (basisAf x).1.1) =
          (eAf.symm f).1.1 at hsub2
        rwa [eAf.symm_apply_apply ⟨g, hg_tor⟩] at hsub2
      refine ⟨cs, by simp [cs, af₀], ?_⟩
      have hlin := evalGroupLinComb_val he (fun j : Fin qs₀.length ↦ ((f j).val : ℤ))
        (fun j : Fin qs₀.length ↦ (basisAf j).1.1)
      have hlist_af : (List.ofFn fun j : Fin qs₀.length ↦ (basisAf j).1.1.val) = af₀ := rfl
      rw [hlist_af] at hlin
      change evalGroupLinComb e cs af₀ = Part.some _ at hlin
      rw [hlin, hsum_b]
      have hgx : g.1.val = x := compSubgroupElem_val (hT_sub x hxT)
      rw [hgx]; exact Part.mem_some _
  obtain ⟨⟨af, qs⟩, hmem⟩ :=
    Part.dom_iff_mem.mp ((decomposeFiniteTorsion_dom_iff (e, T)).mpr ⟨(af₀, qs₀), hvalid⟩)
  obtain ⟨hlen, haf_T, hqs_chain, hord_spec, hprod_eq, hgen_spec⟩ :=
    decomposeFiniteTorsion_sound hmem
  dsimp only at hlen haf_T hqs_chain hord_spec hprod_eq hgen_spec
  have hlen' : af.length = qs.length := hlen
  have haf_a : ∀ x ∈ af, x ∈ compSet a := fun x hx ↦ hT_sub x (haf_T x hx)
  let afElt : Fin af.length → A := fun i ↦ compSubgroupElem he ha af[i.1]
  have haf_tor : ∀ i : Fin af.length, afElt i ∈ Af := fun i ↦
    (hT_tor (afElt i)).mp (by
      simpa [afElt, compSubgroupElem_val (haf_a _ (List.getElem_mem i.2))] using
        haf_T af[i.1] (List.getElem_mem i.2))
  let tElt : Fin qs.length → Af := fun i ↦
    ⟨afElt (Fin.cast hlen'.symm i), haf_tor (Fin.cast hlen'.symm i)⟩
  have hord_elt : ∀ i : Fin qs.length, addOrderOf (tElt i) = qs[i.1] := by
    intro i
    have hi_af : i.1 < af.length := by omega
    obtain ⟨hzero, hlt_ne⟩ := hord_spec i.1 hi_af
    have hqs_get : qs[i.1]?.getD 0 = qs[i.1] := by
      rw [List.getElem?_eq_getElem i.2, Option.getD_some]
    have haf_get : af[i.1]?.getD 0 = af[i.1] := by
      rw [List.getElem?_eq_getElem hi_af, Option.getD_some]
    rw [hqs_get, haf_get] at hzero hlt_ne
    have hq_pos : 0 < qs[i.1] := hqs_chain.pos (List.getElem_mem i.2)
    have hval : (tElt i).1.1.val = af[i.1] :=
      compSubgroupElem_val (haf_a _ (List.getElem_mem hi_af))
    refine (addOrderOf_eq_iff hq_pos).mpr ⟨?_, fun m hm hm0 hm_zero ↦ ?_⟩
    · have hns := evalGroupNSMul_val he qs[i.1] (tElt i).1.1
      rw [hval] at hns
      rw [hns, Part.mem_some_iff] at hzero
      exact Subtype.ext (Subtype.ext (CompGroup.ext
        (hzero.symm.trans (CompGroup.zero_val he).symm)))
    · obtain ⟨y, hy_mem, hy_ne⟩ := hlt_ne m hm hm0
      have hns := evalGroupNSMul_val he m (tElt i).1.1
      rw [hval] at hns
      rw [hns, Part.mem_some_iff] at hy_mem
      have hm_val : (m • (tElt i).1.1).val = groupZeroCode e := by
        have h0' : m • (tElt i).1 = 0 := by
          have := congrArg (AddSubgroup.subtype Af) hm_zero
          simpa [map_nsmul] using this
        have h0 : m • (tElt i).1.1 = 0 := by
          have := congrArg (AddSubgroup.subtype A) h0'
          simpa [map_nsmul] using this
        rw [h0, CompGroup.zero_val he]
      exact hy_ne (hy_mem.trans hm_val)
  let SubAf : Fin af.length → AddSubgroup Af :=
    fun i ↦ (AddSubgroup.zmultiples (afElt i)).comap Af.subtype
  have _ : ∀ i : Fin qs.length, NeZero qs[i.1] := fun i ↦
    ⟨(hqs_chain.pos (List.getElem_mem i.2)).ne'⟩
  have hSubAf_ord : ∀ i : Fin qs.length,
      ZMod qs[i.1] ≃+ SubAf (Fin.cast hlen'.symm i) := fun i ↦ by
    let gen : SubAf (Fin.cast hlen'.symm i) :=
      ⟨tElt i, AddSubgroup.mem_comap.mpr (AddSubgroup.mem_zmultiples _)⟩
    have hgen : ∀ x : SubAf (Fin.cast hlen'.symm i), x ∈ AddSubgroup.zmultiples gen := by
      rintro ⟨y, hy⟩
      rcases AddSubgroup.mem_zmultiples_iff.mp hy with ⟨c, hc⟩
      exact ⟨c, Subtype.ext (Subtype.ext (by simpa [gen, tElt] using hc))⟩
    have hord_sub : addOrderOf (1 : ZMod qs[i.1]) = addOrderOf gen := by
      rw [ZMod.addOrderOf_one, AddSubgroup.addOrderOf_mk, hord_elt i]
    exact addEquivOfAddOrderOfEq
      (fun z ↦ ⟨(z.val : ℤ), by
        dsimp only
        rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]⟩) hgen hord_sub
  let Φ : (∀ i : Fin qs.length, ZMod qs[i.1]) →+ Af :=
    AddMonoidHom.mk' (fun g ↦ ∑ i : Fin qs.length, ((hSubAf_ord i (g i)).1 : Af))
      (fun g₁ g₂ ↦ by
        simp only [Pi.add_apply, map_add, AddSubgroup.coe_add]
        exact Finset.sum_add_distrib)
  have hΦ_apply : ∀ (g : ∀ i : Fin qs.length, ZMod qs[i.1]),
      Φ g = ∑ i : Fin qs.length, ((hSubAf_ord i (g i)).1 : Af) := fun _ ↦ rfl
  have hΦ_surj : Function.Surjective Φ := by
    intro t
    have ht_mem : t.1.1.val ∈ T := (hT_tor t.1).mpr t.2
    obtain ⟨cs, hcs_len, hcs_mem⟩ := hgen_spec t.1.1.val ht_mem
    have hcs_af : ∀ i : Fin af.length, i.1 < cs.length := fun i ↦ by omega
    have hcs_qs : ∀ i : Fin qs.length, i.1 < cs.length := fun i ↦ by omega
    have hcs_fin : List.ofFn (fun i : Fin af.length ↦ cs[i.1]'(hcs_af i)) = cs := by
      refine List.ext_getElem (by simp [hcs_len]) fun i hi _ ↦ by simp
    have haf_fin : List.ofFn (fun i : Fin af.length ↦ (afElt i).1.val) = af := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ by
        have hi' : i < af.length := by simpa using hi
        simp [afElt, compSubgroupElem_val (haf_a _ (List.getElem_mem hi'))]
    have hlin := evalGroupLinComb_val he (fun i : Fin af.length ↦ cs[i.1]'(hcs_af i))
      (fun i : Fin af.length ↦ (afElt i).1)
    change evalGroupLinComb e (List.ofFn fun i : Fin af.length ↦ cs[i.1]'(hcs_af i))
      (List.ofFn fun i : Fin af.length ↦ (afElt i).1.val) =
      Part.some (∑ i : Fin af.length, cs[i.1]'(hcs_af i) • (afElt i).1).val at hlin
    rw [hcs_fin, haf_fin] at hlin
    rw [hlin, Part.mem_some_iff] at hcs_mem
    have hsum_t : (∑ i : Fin af.length, cs[i.1]'(hcs_af i) •
        (⟨afElt i, haf_tor i⟩ : Af)) = t := by
      apply Subtype.ext; apply Subtype.ext; apply CompGroup.ext
      have hcoe : (∑ i : Fin af.length, cs[i.1]'(hcs_af i) •
          (⟨afElt i, haf_tor i⟩ : Af)).1.1 =
          ∑ i : Fin af.length, cs[i.1]'(hcs_af i) • (afElt i).1 := by
        have h1 : (∑ i : Fin af.length, cs[i.1]'(hcs_af i) •
            (⟨afElt i, haf_tor i⟩ : Af)).1 =
            ∑ i : Fin af.length, cs[i.1]'(hcs_af i) • afElt i := by
          exact (map_sum Af.subtype _ Finset.univ).trans (Finset.sum_congr rfl fun i _ ↦ rfl)
        rw [h1]
        exact (map_sum A.subtype _ Finset.univ).trans (Finset.sum_congr rfl fun i _ ↦ rfl)
      rw [hcoe]; exact hcs_mem.symm
    let g : ∀ i : Fin qs.length, ZMod qs[i.1] := fun i ↦
      (hSubAf_ord i).symm ⟨cs[i.1]'(hcs_qs i) • tElt i, by
        simp only [SubAf, AddSubgroup.mem_comap]
        exact ⟨cs[i.1]'(hcs_qs i), rfl⟩⟩
    refine ⟨g, ?_⟩
    rw [hΦ_apply g]
    have h1 : ∀ i : Fin qs.length,
        ((hSubAf_ord i (g i)).1 : Af) = cs[i.1]'(hcs_qs i) • tElt i :=
      fun i ↦ congrArg Subtype.val ((hSubAf_ord i).apply_symm_apply _)
    simp_rw [h1]
    exact (Fintype.sum_equiv (finCongr hlen'.symm) _ _ fun _ ↦ rfl).trans hsum_t
  have hcard_dom : Nat.card (∀ i : Fin qs.length, ZMod qs[i.1]) = Nat.card Af := by
    rw [Nat.card_pi]
    have hprod_zmod : (∏ i : Fin qs.length, Nat.card (ZMod qs[i.1])) =
        ∏ i : Fin qs.length, qs[i.1] :=
      Finset.prod_congr rfl fun i _ ↦ Nat.card_zmod qs[i.1]
    rw [hprod_zmod, Fin.prod_univ_getElem, hprod_eq, hT_card]
  let _ : Fintype (∀ i : Fin qs.length, ZMod qs[i.1]) := Fintype.ofFinite _
  have hΦ_bij : Function.Bijective Φ := (Fintype.bijective_iff_surjective_and_card Φ).mpr
    ⟨hΦ_surj, by rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hcard_dom]⟩
  let eIso : Af ≃+ ∀ i : Fin qs.length, ZMod qs[i.1] := (AddEquiv.ofBijective Φ hΦ_bij).symm
  have hqs_eq : qs = AddCommGroup.invariantFactors Af :=
    (AddCommGroup.invariantFactors_eq_iff.mpr ⟨hqs_chain, ⟨eIso⟩⟩).symm
  let ψ : (⨁ i : Fin af.length, SubAf i) →+ ∀ i : Fin qs.length, ZMod qs[i.1] :=
    AddMonoidHom.mk'
      (fun x (i : Fin qs.length) ↦ (hSubAf_ord i).symm (x (Fin.cast hlen'.symm i)))
      (fun x₁ x₂ ↦ funext fun i ↦ by rw [DirectSum.add_apply, map_add]; rfl)
  have hψ_bij : Function.Bijective ψ := by
    let gFun : (∀ i : Fin qs.length, ZMod qs[i.1]) → ⨁ i : Fin af.length, SubAf i :=
      fun f ↦ ∑ j : Fin qs.length,
        DirectSum.of (fun i : Fin af.length ↦ SubAf i) (Fin.cast hlen'.symm j)
          (hSubAf_ord j (f j))
    refine ⟨fun x₁ x₂ hx ↦ DirectSum.ext fun i ↦ ?_, fun f ↦ ⟨gFun f, funext fun i ↦ ?_⟩⟩
    · have hxi : (hSubAf_ord (Fin.cast hlen' i)).symm (x₁ i) =
          (hSubAf_ord (Fin.cast hlen' i)).symm (x₂ i) :=
        congrFun hx (Fin.cast hlen' i)
      exact (hSubAf_ord (Fin.cast hlen' i)).symm.injective hxi
    · change (hSubAf_ord i).symm ((∑ j : Fin qs.length,
        DirectSum.of (fun i : Fin af.length ↦ SubAf i) (Fin.cast hlen'.symm j)
          (hSubAf_ord j (f j))) (Fin.cast hlen'.symm i)) = f i
      rw [DirectSum.sum_apply, Finset.sum_eq_single i
        (fun j _ hji ↦ by
          rw [DirectSum.of_eq_of_ne]
          intro h
          exact hji (Fin.ext (congrArg Fin.val h).symm))
        (fun hi ↦ by simp at hi),
        DirectSum.of_eq_same, (hSubAf_ord i).symm_apply_apply]
  have hfac : DirectSum.coeAddMonoidHom SubAf = Φ.comp ψ := by
    refine AddMonoidHom.ext fun x ↦ ?_
    change DirectSum.coeAddMonoidHom SubAf x = Φ (ψ x)
    rw [hΦ_apply (ψ x)]
    have hcoe : DirectSum.coeAddMonoidHom SubAf x = ∑ i : Fin af.length, (x i : Af) := by
      conv_lhs => rw [← DirectSum.sum_univ_of x, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ DirectSum.coeAddMonoidHom_of SubAf i (x i)
    rw [hcoe]
    refine Fintype.sum_equiv (finCongr hlen') _ _ fun i ↦ ?_
    change (x i : Af) = ((hSubAf_ord (Fin.cast hlen' i) ((hSubAf_ord (Fin.cast hlen' i)).symm
      (x (Fin.cast hlen'.symm (Fin.cast hlen' i))))).1 : Af)
    rw [(hSubAf_ord (Fin.cast hlen' i)).apply_symm_apply]
    rfl
  have hSubAf_int : DirectSum.IsInternal SubAf := by
    change Function.Bijective (DirectSum.coeAddMonoidHom SubAf)
    rw [hfac]
    exact hΦ_bij.comp hψ_bij
  refine ⟨af, qs, hmem, hlen, haf_a, haf_T, hqs_chain, hqs_eq, fun i hi1 hi2 ↦ ?_, hSubAf_int⟩
  have h1 : addOrderOf (tElt ⟨i, hi2⟩) = qs[i] := hord_elt ⟨i, hi2⟩
  rwa [AddSubgroup.addOrderOf_mk] at h1

end Papers.arxiv_2309_01844
