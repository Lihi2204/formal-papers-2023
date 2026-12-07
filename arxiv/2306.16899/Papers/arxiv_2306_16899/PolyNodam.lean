module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, Anthony Perez, "An improved
   kernelization algorithm for Trivially Perfect Editing", arXiv:2306.16899v2,
   https://arxiv.org/abs/2306.16899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16899.PolyRule3

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Algorithm for Lemma 5 (`lem:nodam`)

This module formalizes the constructive polynomial-time comb decomposition algorithm of
**Lemma 5 (`lem:nodam`)** from Section 3.2 of Dumas and Perez (2023),
*"An improved kernelization algorithm for Trivially Perfect Editing"* (`arXiv:2306.16899v2`),
matching the sharp repaired structural statement `lem_nodam_repaired`:

* `nodamCombAux` and `nodamComb`: executable algorithm that, on a connected trivially perfect
  graph `G[vs]` with maximum anti-matching size `α = |(compGraph G vs).maximumMatching|`,
  returns `none` iff `G[vs]` is complete (`⊤`), and otherwise returns
  `some ((Cparts, Rparts), U_last)` representing a valid comb `(C, R)` and (possibly empty)
  terminal critical clique `U_last = V_f` with `V_p = ∅`, `V = C ∪ R ∪ U_last`, `|R| ≤ 4α`
  when `U_last = ∅`, and `|R| ≤ α` when `U_last ≠ ∅`.
* `lem_nodam_polyTime` / `computableInPolyTime_nodamCombAux`: polynomial-time computability
  (`ComputableInPolyTime`) in `CslibFrontier`'s multi-tape Turing machine model.

Soundness, completeness, and size bounds are proved in `PolyNodamCorrect.lean`.
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

attribute [local instance] fintypeMemList

/-! ### Universal clique primitive and iterative step -/

/-- The universal clique of `G` induced on `cur`: all vertices `u ∈ cur` adjacent to every other
vertex of `cur`. -/
@[expose] def univCliqueList (G : Cslib.Complexity.Graph) (cur : List ℕ) : List ℕ :=
  cur.filter fun u => cur.all fun v => decide (v = u) || G.adjBool u v

theorem univCliqueList_sublist (G : Cslib.Complexity.Graph) (cur : List ℕ) :
    (univCliqueList G cur).Sublist cur :=
  List.filter_sublist

theorem mem_univCliqueList_iff (G : Cslib.Complexity.Graph) {cur : List ℕ} {u : ℕ} :
    u ∈ univCliqueList G cur ↔
      u ∈ cur ∧ ∀ v ∈ cur, v = u ∨ G.toSimpleGraph.Adj u v := by
  simp [univCliqueList, Graph.adjBool_eq_true_iff]

@[fun_prop]
theorem computableInPolyTime_univCliqueList :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ => univCliqueList p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  unfold univCliqueList
  have hall : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        q.1.2.all fun v => decide (v = q.2) || q.1.1.adjBool q.2 v)
      (encPair (encPair encGraph (encList encNat)) encNat) encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.filterWith
    (encP := encPair encGraph (encList encNat)) (encA := encNat)
    (par := fun p => p) (list := fun p => p.2)
    (test := fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
      q.1.2.all fun v => decide (v = q.2) || q.1.1.adjBool q.2 v)
    hall (by fun_prop) (by fun_prop)

/-- Loop state for the constructive Lemma 5 decomposition:
`(((Cparts_rev, Rparts_rev), Vf), cur)`. -/
abbrev NodamState := ((List (List ℕ) × List (List ℕ)) × List ℕ) × List ℕ

/-- Encoding of `NodamState`. -/
abbrev encNodamState : NodamState ↪ List Bool :=
  encPair
    (encPair
      (encPair (encList (encList encNat)) (encList (encList encNat)))
      (encList encNat))
    (encList encNat)

/-- One peel step of the Lemma 5 comb-decomposition algorithm on `cur`, given graph `G` and
anti-matching bound `α`. -/
@[expose] def nodamStep (G : Cslib.Complexity.Graph) (α : ℕ) (st : NodamState) : NodamState :=
  let Cparts_rev := st.1.1.1
  let Rparts_rev := st.1.1.2
  let Vf := st.1.2
  let cur := st.2
  if cur.isEmpty then st else
  let U1 := univCliqueList G cur
  let rest := cur.filter fun v => !U1.contains v
  if rest.isEmpty then
    (((Cparts_rev, Rparts_rev), cur), [])
  else
    (rest.find? (fun u => decide (α < (compOf G rest u).length))).elim
      (((U1 :: Cparts_rev, rest :: Rparts_rev), Vf), [])
      (fun u =>
        let K1 := compOf G rest u
        let R0 := rest.filter fun v => !K1.contains v
        (((U1 :: Cparts_rev, R0 :: Rparts_rev), Vf), K1))

/-- Constructive Lemma 5 comb-decomposition algorithm parameterized by an anti-matching bound `α`.
Returns `none` when `G[vs]` is complete (`⊤`), and otherwise `some ((Cparts, Rparts), U_last)`. -/
@[expose] def nodamCombAux (G : Cslib.Complexity.Graph) (vs : List ℕ) (α : ℕ) :
    Option ((List (List ℕ) × List (List ℕ)) × List ℕ) :=
  let res := (nodamStep G α)^[vs.length] ((([], []), []), vs)
  if res.1.1.1.isEmpty then none
  else some ((res.1.1.1.reverse, res.1.1.2.reverse), res.1.2)

/-- Constructive Lemma 5 comb-decomposition algorithm computing `α` as the exact maximum
anti-matching size `|(compGraph G vs).maximumMatching|`. -/
@[expose] def nodamComb (G : Cslib.Complexity.Graph) (vs : List ℕ) :
    Option ((List (List ℕ) × List (List ℕ)) × List ℕ) :=
  nodamCombAux G vs (compGraph G vs).maximumMatching.length

/-! ### Polynomial-time computability of `nodamCombAux` and `nodamComb` -/

private theorem computableInPolyTime_filterNotContains_pn :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1.filter fun v => !p.2.contains v)
      (encPair (encList encNat) (encList encNat)) (encList encNat) :=
  ComputableInPolyTime.filterWith
    (encP := encList encNat) (encA := encNat)
    (par := fun p : List ℕ × List ℕ => p.2)
    (list := fun p : List ℕ × List ℕ => p.1)
    (test := fun q : List ℕ × ℕ => !q.1.contains q.2)
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains
        (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)))
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)

private def nodamFindLarge (G : Cslib.Complexity.Graph) (α : ℕ) (rest : List ℕ) : Option ℕ :=
  rest.find? fun u => decide (α < (compOf G rest u).length)

private def nodamNoneBranch (G : Cslib.Complexity.Graph) (st : NodamState) : NodamState :=
  let U1 := univCliqueList G st.2
  let rest := st.2.filter fun v => !U1.contains v
  (((U1 :: st.1.1.1, rest :: st.1.1.2), st.1.2), [])

private def nodamSomeBranch (G : Cslib.Complexity.Graph) (st : NodamState) (u : ℕ) :
    NodamState :=
  let U1 := univCliqueList G st.2
  let rest := st.2.filter fun v => !U1.contains v
  let K1 := compOf G rest u
  let R0 := rest.filter fun v => !K1.contains v
  (((U1 :: st.1.1.1, R0 :: st.1.1.2), st.1.2), K1)

private theorem computableInPolyTime_nodamFindLarge :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
        nodamFindLarge p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) (encList encNat)) (encOption encNat) := by
  let encIn := encPair (encPair encGraph encUnary) (encList encNat)
  have hrest : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ => p.2) encIn (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hqFst : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => q.1)
      (encPair encIn encNat) encIn :=
    ComputableInPolyTime.fst _ _
  have hqG : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => q.1.1.1)
      (encPair encIn encNat) encGraph :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp hqFst
  have hqα : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => q.1.1.2)
      (encPair encIn encNat) encUnary :=
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp hqFst
  have hqrest : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => q.1.2)
      (encPair encIn encNat) (encList encNat) :=
    hrest.comp hqFst
  have hqu : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => q.2)
      (encPair encIn encNat) encNat :=
    ComputableInPolyTime.snd _ _
  have hlen : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ =>
        (compOf q.1.1.1 q.1.2 q.2).length)
      (encPair encIn encNat) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (computableInPolyTime_compOf.comp ((hqG.prod hqrest).prod hqu))
  have hres := ComputableInPolyTime.findWithInput
    (test := fun (p : (Cslib.Complexity.Graph × ℕ) × List ℕ) u =>
      decide (p.1.2 < (compOf p.1.1 p.2 u).length))
    hrest (ComputableInPolyTime.unary_lt' hqα hlen)
  have heq :
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
        p.2.find? fun u => decide (p.1.2 < (compOf p.1.1 p.2 u).length)) =
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ => nodamFindLarge p.1.1 p.1.2 p.2) := by
    funext p; unfold nodamFindLarge; rfl
  exact Eq.mp (congrArg (fun f => ComputableInPolyTime f encIn (encOption encNat)) heq) hres

private theorem computableInPolyTime_nodamNoneBranch :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × NodamState =>
        nodamNoneBranch p.1.1 p.2)
      (encPair (encPair encGraph encUnary) encNodamState) encNodamState := by
  let encIn := encPair (encPair encGraph encUnary) encNodamState
  have hfstIn := ComputableInPolyTime.fst (encPair encGraph encUnary) encNodamState
  have hG := (ComputableInPolyTime.fst encGraph encUnary).comp hfstIn
  have hst := ComputableInPolyTime.snd (encPair encGraph encUnary) encNodamState
  have hst1 := (ComputableInPolyTime.fst
    (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) (encList encNat))
    (encList encNat)).comp hst
  have hst11 := (ComputableInPolyTime.fst
    (encPair (encList (encList encNat)) (encList (encList encNat)))
    (encList encNat)).comp hst1
  have hCr := (ComputableInPolyTime.fst (encList (encList encNat))
    (encList (encList encNat))).comp hst11
  have hRr := (ComputableInPolyTime.snd (encList (encList encNat))
    (encList (encList encNat))).comp hst11
  have hVf := (ComputableInPolyTime.snd
    (encPair (encList (encList encNat)) (encList (encList encNat)))
    (encList encNat)).comp hst1
  have hcur := (ComputableInPolyTime.snd
    (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) (encList encNat))
    (encList encNat)).comp hst
  have hU1 := computableInPolyTime_univCliqueList.comp (hG.prod hcur)
  have hrest := computableInPolyTime_filterNotContains_pn.comp (hcur.prod hU1)
  have hres :=
    ((((ComputableInPolyTime.cons (encList encNat)).comp (hU1.prod hCr)).prod
      ((ComputableInPolyTime.cons (encList encNat)).comp (hrest.prod hRr))).prod hVf).prod
      (ComputableInPolyTime.const (encOut := encList encNat) ([] : List ℕ))
  have heq :
      (fun p : (Cslib.Complexity.Graph × ℕ) × NodamState =>
        (((univCliqueList p.1.1 p.2.2 :: p.2.1.1.1,
          (p.2.2.filter fun v => !(univCliqueList p.1.1 p.2.2).contains v) :: p.2.1.1.2),
          p.2.1.2), ([] : List ℕ))) =
      (fun p : (Cslib.Complexity.Graph × ℕ) × NodamState => nodamNoneBranch p.1.1 p.2) := by
    funext p; unfold nodamNoneBranch; rfl
  exact Eq.mp (congrArg (fun f => ComputableInPolyTime f encIn encNodamState) heq) hres

private theorem computableInPolyTime_nodamSomeBranch :
    ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × NodamState) × ℕ =>
        nodamSomeBranch q.1.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encGraph encUnary) encNodamState) encNat) encNodamState := by
  let encIn := encPair (encPair encGraph encUnary) encNodamState
  have hqFst := ComputableInPolyTime.fst encIn encNat
  have hqG := ((ComputableInPolyTime.fst encGraph encUnary).comp
    (ComputableInPolyTime.fst (encPair encGraph encUnary) encNodamState)).comp hqFst
  have hqSt := (ComputableInPolyTime.snd (encPair encGraph encUnary) encNodamState).comp hqFst
  have hqSt1 := (ComputableInPolyTime.fst
    (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) (encList encNat))
    (encList encNat)).comp hqSt
  have hqSt11 := (ComputableInPolyTime.fst
    (encPair (encList (encList encNat)) (encList (encList encNat)))
    (encList encNat)).comp hqSt1
  have hqCr := (ComputableInPolyTime.fst (encList (encList encNat))
    (encList (encList encNat))).comp hqSt11
  have hqRr := (ComputableInPolyTime.snd (encList (encList encNat))
    (encList (encList encNat))).comp hqSt11
  have hqVf := (ComputableInPolyTime.snd
    (encPair (encList (encList encNat)) (encList (encList encNat)))
    (encList encNat)).comp hqSt1
  have hqcur := (ComputableInPolyTime.snd
    (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) (encList encNat))
    (encList encNat)).comp hqSt
  have hqu := ComputableInPolyTime.snd encIn encNat
  have hqU1 := computableInPolyTime_univCliqueList.comp (hqG.prod hqcur)
  have hqrest := computableInPolyTime_filterNotContains_pn.comp (hqcur.prod hqU1)
  have hqK1 := computableInPolyTime_compOf.comp ((hqG.prod hqrest).prod hqu)
  have hqR0 := computableInPolyTime_filterNotContains_pn.comp (hqrest.prod hqK1)
  have hres :=
    ((((ComputableInPolyTime.cons (encList encNat)).comp (hqU1.prod hqCr)).prod
      ((ComputableInPolyTime.cons (encList encNat)).comp (hqR0.prod hqRr))).prod hqVf).prod hqK1
  have heq :
      (fun q : ((Cslib.Complexity.Graph × ℕ) × NodamState) × ℕ =>
        let U1 := univCliqueList q.1.1.1 q.1.2.2
        let rest := q.1.2.2.filter fun v => !U1.contains v
        let K1 := compOf q.1.1.1 rest q.2
        let R0 := rest.filter fun v => !K1.contains v
        (((U1 :: q.1.2.1.1.1, R0 :: q.1.2.1.1.2), q.1.2.1.2), K1)) =
      (fun q : ((Cslib.Complexity.Graph × ℕ) × NodamState) × ℕ =>
        nodamSomeBranch q.1.1.1 q.1.2 q.2) := by
    funext q; unfold nodamSomeBranch; rfl
  exact Eq.mp (congrArg (fun f => ComputableInPolyTime f (encPair encIn encNat) encNodamState)
    heq) hres

theorem computableInPolyTime_nodamStep :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × NodamState =>
        nodamStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) encNodamState) encNodamState := by
  let encIn := encPair (encPair encGraph encUnary) encNodamState
  have hfstIn := ComputableInPolyTime.fst (encPair encGraph encUnary) encNodamState
  have hG := (ComputableInPolyTime.fst encGraph encUnary).comp hfstIn
  have hα := (ComputableInPolyTime.snd encGraph encUnary).comp hfstIn
  have hst := ComputableInPolyTime.snd (encPair encGraph encUnary) encNodamState
  have hst1 := (ComputableInPolyTime.fst
    (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) (encList encNat))
    (encList encNat)).comp hst
  have hst11 := (ComputableInPolyTime.fst
    (encPair (encList (encList encNat)) (encList (encList encNat)))
    (encList encNat)).comp hst1
  have hCr := (ComputableInPolyTime.fst (encList (encList encNat))
    (encList (encList encNat))).comp hst11
  have hRr := (ComputableInPolyTime.snd (encList (encList encNat))
    (encList (encList encNat))).comp hst11
  have hcur := (ComputableInPolyTime.snd
    (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) (encList encNat))
    (encList encNat)).comp hst
  have hcurEmpty := (ComputableInPolyTime.listIsEmpty' encNat).comp hcur
  have hU1 := computableInPolyTime_univCliqueList.comp (hG.prod hcur)
  have hrest := computableInPolyTime_filterNotContains_pn.comp (hcur.prod hU1)
  have hrestEmpty := (ComputableInPolyTime.listIsEmpty' encNat).comp hrest
  have hComplete := ((hCr.prod hRr).prod hcur).prod
    (ComputableInPolyTime.const (encOut := encList encNat) ([] : List ℕ))
  have hfind0 := computableInPolyTime_nodamFindLarge.comp ((hG.prod hα).prod hrest)
  have hElim := ComputableInPolyTime.optionElimWithInput
    (value := fun p : (Cslib.Complexity.Graph × ℕ) × NodamState =>
      nodamFindLarge p.1.1 p.1.2
        (p.2.2.filter fun v => !(univCliqueList p.1.1 p.2.2).contains v))
    (fallback := fun p : (Cslib.Complexity.Graph × ℕ) × NodamState =>
      nodamNoneBranch p.1.1 p.2)
    (body := fun (p : (Cslib.Complexity.Graph × ℕ) × NodamState) u =>
      nodamSomeBranch p.1.1 p.2 u)
    hfind0 computableInPolyTime_nodamNoneBranch computableInPolyTime_nodamSomeBranch
  have hRes := hcurEmpty.ite hst (hrestEmpty.ite hComplete hElim)
  have heq :
      (fun p : (Cslib.Complexity.Graph × ℕ) × NodamState =>
        if p.2.2.isEmpty then p.2
        else if (p.2.2.filter fun v => !(univCliqueList p.1.1 p.2.2).contains v).isEmpty then
          (((p.2.1.1.1, p.2.1.1.2), p.2.2), ([] : List ℕ))
        else (nodamFindLarge p.1.1 p.1.2
          (p.2.2.filter fun v => !(univCliqueList p.1.1 p.2.2).contains v)).elim
          (nodamNoneBranch p.1.1 p.2) (nodamSomeBranch p.1.1 p.2)) =
      (fun p : (Cslib.Complexity.Graph × ℕ) × NodamState => nodamStep p.1.1 p.1.2 p.2) := by
    funext p
    unfold nodamStep nodamFindLarge nodamNoneBranch nodamSomeBranch
    rfl
  exact Eq.mp (congrArg (fun f => ComputableInPolyTime f encIn encNodamState) heq) hRes

private theorem nodamStep_state_inv (G : Cslib.Complexity.Graph) (vs : List ℕ) (α i : ℕ) :
    let st := (nodamStep G α)^[i] ((([], []), []), vs)
    st.2.Sublist vs ∧
    st.1.2.Sublist vs ∧
    (∀ Ci ∈ st.1.1.1, Ci.Sublist vs) ∧
    (∀ Ri ∈ st.1.1.2, Ri.Sublist vs) ∧
    st.1.1.1.length ≤ i ∧
    st.1.1.2.length ≤ i := by
  induction i with
  | zero =>
    simp [List.Sublist.refl]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨hcur, hVf, hC, hR, hClen, hRlen⟩
    dsimp only [nodamStep]
    split_ifs with h1 h2
    · exact ⟨hcur, hVf, hC, hR, Nat.le_succ_of_le hClen, Nat.le_succ_of_le hRlen⟩
    · exact ⟨List.nil_sublist vs, hcur, hC, hR,
        Nat.le_succ_of_le hClen, Nat.le_succ_of_le hRlen⟩
    · set cur := ((nodamStep G α)^[i] ((([], []), []), vs)).2
      set U1 := univCliqueList G cur
      set rest := cur.filter fun v => !U1.contains v
      have hU1_sub : U1.Sublist vs := (univCliqueList_sublist G cur).trans hcur
      have hrest_sub : rest.Sublist vs := List.filter_sublist.trans hcur
      cases hfind : rest.find? (fun u => decide (α < (compOf G rest u).length)) with
      | none =>
        simp only [Option.elim_none]
        refine ⟨List.nil_sublist vs, hVf, ?_, ?_, by simp; omega, by simp; omega⟩
        · intro Ci hCi
          rcases List.mem_cons.mp hCi with rfl | hCi'
          · exact hU1_sub
          · exact hC Ci hCi'
        · intro Ri hRi
          rcases List.mem_cons.mp hRi with rfl | hRi'
          · exact hrest_sub
          · exact hR Ri hRi'
      | some u =>
        simp only [Option.elim_some]
        have hK1_sub : (compOf G rest u).Sublist vs := (compOf_sublist G rest u).trans hrest_sub
        have hR0_sub : (rest.filter fun v => !(compOf G rest u).contains v).Sublist vs :=
          List.filter_sublist.trans hrest_sub
        refine ⟨hK1_sub, hVf, ?_, ?_, by simp; omega, by simp; omega⟩
        · intro Ci hCi
          rcases List.mem_cons.mp hCi with rfl | hCi'
          · exact hU1_sub
          · exact hC Ci hCi'
        · intro Ri hRi
          rcases List.mem_cons.mp hRi with rfl | hRi'
          · exact hR0_sub
          · exact hR Ri hRi'

private theorem nodamState_enc_length_le (G : Cslib.Complexity.Graph) (vs : List ℕ)
    (α i : ℕ) (hi : i ≤ vs.length) :
    (encNodamState ((nodamStep G α)^[i] ((([], []), []), vs))).length ≤
      24 * (encList encNat vs).length * (encList encNat vs).length +
        15 * (encList encNat vs).length + 7 := by
  obtain ⟨hcur, hVf, hC, hR, hClen, hRlen⟩ := nodamStep_state_inv G vs α i
  set st := (nodamStep G α)^[i] ((([], []), []), vs)
  set L := (encList encNat vs).length
  have hvs_le_L : vs.length ≤ L :=
    SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) vs
  have hcur_le : (encList encNat st.2).length ≤ L := length_encList_sublist encNat hcur
  have hVf_le : (encList encNat st.1.2).length ≤ L := length_encList_sublist encNat hVf
  have hC_le : (encList (encList encNat) st.1.1.1).length ≤ L * (2 * L + 1) := by
    refine (length_encList_le (encList encNat) st.1.1.1 (b := L) fun Ci hCi => ?_).trans ?_
    · exact length_encList_sublist encNat (hC Ci hCi)
    · exact Nat.mul_le_mul_right _ (hClen.trans (hi.trans hvs_le_L))
  have hR_le : (encList (encList encNat) st.1.1.2).length ≤ L * (2 * L + 1) := by
    refine (length_encList_le (encList encNat) st.1.1.2 (b := L) fun Ri hRi => ?_).trans ?_
    · exact length_encList_sublist encNat (hR Ri hRi)
    · exact Nat.mul_le_mul_right _ (hRlen.trans (hi.trans hvs_le_L))
  rw [length_encPair, length_encPair, length_encPair]
  nlinarith

private theorem nodamCombAux_iter_polyTime :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        (nodamStep p.1.1 p.2)^[p.1.2.length] ((([], []), []), p.1.2))
      (encPair (encPair encGraph (encList encNat)) encUnary) encNodamState := by
  let encIn := encPair (encPair encGraph (encList encNat)) encUnary
  have hGvs : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1)
      encIn (encPair encGraph (encList encNat)) :=
    ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encUnary
  have hG' : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1.1) encIn encGraph :=
    (ComputableInPolyTime.fst encGraph (encList encNat)).comp hGvs
  have hvs : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1.2) encIn (encList encNat) :=
    (ComputableInPolyTime.snd encGraph (encList encNat)).comp hGvs
  have hα : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encUnary
  have hinit : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => ((([], []), []), p.1.2))
      encIn encNodamState :=
    (((ComputableInPolyTime.const [] :
        ComputableInPolyTime (fun _ => ([] : List (List ℕ))) encIn
          (encList (encList encNat))).prod
      (ComputableInPolyTime.const [] :
        ComputableInPolyTime (fun _ => ([] : List (List ℕ))) encIn
          (encList (encList encNat)))).prod
      (ComputableInPolyTime.const [] :
        ComputableInPolyTime (fun _ => ([] : List ℕ)) encIn (encList encNat))).prod hvs
  refine ComputableInPolyTime.iterateWith
    (encPar := encPair encGraph encUnary)
    (encState := encNodamState)
    (par := fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => (p.1.1, p.2))
    (count := fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1.2.length)
    (init := fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => ((([], []), []), p.1.2))
    (step := fun q st => nodamStep q.1 q.2 st)
    (hG'.prod hα)
    ((ComputableInPolyTime.length_list encNat).comp hvs)
    hinit computableInPolyTime_nodamStep
    (bound := fun p =>
      24 * (encList encNat p.1.2).length * (encList encNat p.1.2).length +
        15 * (encList encNat p.1.2).length + 7)
    ?_ ?_
  · have hL : PolyBounded (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => (encIn p).length)
        (fun p => (encList encNat p.1.2).length) :=
      hvs.polyBounded_length
    exact ((((PolyBounded.const 24).mul hL).mul hL).add ((PolyBounded.const 15).mul hL)).add
      (PolyBounded.const 7)
  · intro p i hi
    exact nodamState_enc_length_le p.1.1 p.1.2 p.2 i hi

/-- **Lemma 5 (polynomial-time computability, parameterized bound)** (`lem:nodam`):
`nodamCombAux` is computable in polynomial time in `(G, vs, α)` (with `α` in unary). -/
theorem computableInPolyTime_nodamCombAux :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        nodamCombAux p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encUnary)
      (encOption (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
        (encList encNat))) := by
  let encIn := encPair (encPair encGraph (encList encNat)) encUnary
  let encBody := encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
    (encList encNat)
  let encOut := encOption encBody
  have hres := nodamCombAux_iter_polyTime
  have hres1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        ((nodamStep p.1.1 p.2)^[p.1.2.length] ((([], []), []), p.1.2)).1)
      encIn _ :=
    (ComputableInPolyTime.fst _ _).comp hres
  have hres11' : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        ((nodamStep p.1.1 p.2)^[p.1.2.length] ((([], []), []), p.1.2)).1.1)
      encIn (encPair (encList (encList encNat)) (encList (encList encNat))) :=
    (ComputableInPolyTime.fst _ _).comp hres1
  have hCr := (ComputableInPolyTime.fst (encList (encList encNat))
    (encList (encList encNat))).comp hres11'
  have hRr := (ComputableInPolyTime.snd (encList (encList encNat))
    (encList (encList encNat))).comp hres11'
  have hVf := (ComputableInPolyTime.snd _ (encList encNat)).comp hres1
  have hcond : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        ((nodamStep p.1.1 p.2)^[p.1.2.length] ((([], []), []), p.1.2)).1.1.1.isEmpty)
      encIn encBool :=
    (ComputableInPolyTime.listIsEmpty' (encList encNat)).comp hCr
  have hsome : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        let res := (nodamStep p.1.1 p.2)^[p.1.2.length] ((([], []), []), p.1.2)
        some ((res.1.1.1.reverse, res.1.1.2.reverse), res.1.2))
      encIn encOut :=
    (ComputableInPolyTime.optionSome encBody).comp
      ((((ComputableInPolyTime.listReverse (encList encNat)).comp hCr).prod
        ((ComputableInPolyTime.listReverse (encList encNat)).comp hRr)).prod hVf)
  have hcomb := hcond.ite (ComputableInPolyTime.const (none : Option
    ((List (List ℕ) × List (List ℕ)) × List ℕ))) hsome
  have heq :
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        if ((nodamStep p.1.1 p.2)^[p.1.2.length] ((([], []), []), p.1.2)).1.1.1.isEmpty
        then none
        else
          let res := (nodamStep p.1.1 p.2)^[p.1.2.length] ((([], []), []), p.1.2)
          some ((res.1.1.1.reverse, res.1.1.2.reverse), res.1.2)) =
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        nodamCombAux p.1.1 p.1.2 p.2) := by
    funext p
    unfold nodamCombAux
    rfl
  exact Eq.mp (congrArg (fun f => ComputableInPolyTime f encIn encOut) heq) hcomb

/-- **Lemma 5 (polynomial-time computability)** (`lem:nodam`):
`nodamComb` computes the comb decomposition (and maximum anti-matching size `α` via
`(compGraph G vs).maximumMatching`) in polynomial time on `(G, vs)`. -/
theorem lem_nodam_polyTime :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ => nodamComb p.1 p.2)
      (encPair encGraph (encList encNat))
      (encOption (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
        (encList encNat))) := by
  have hα : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ => (compGraph p.1 p.2).maximumMatching.length)
      (encPair encGraph (encList encNat)) encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp
      (Graph.computableInPolyTime_maximumMatching.comp computableInPolyTime_compGraph)
  have hcomp := computableInPolyTime_nodamCombAux.comp
    ((ComputableInPolyTime.id' (encIn := encPair encGraph (encList encNat))).prod hα)
  have heq :
      ((fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => nodamCombAux p.1.1 p.1.2 p.2) ∘
        fun p : Cslib.Complexity.Graph × List ℕ =>
          (p, (compGraph p.1 p.2).maximumMatching.length)) =
      (fun p : Cslib.Complexity.Graph × List ℕ => nodamComb p.1 p.2) := by
    funext p
    unfold nodamComb
    rfl
  exact Eq.mp (congrArg (fun f => ComputableInPolyTime f _ _) heq) hcomp

theorem nodamStep_eq (G : Cslib.Complexity.Graph) (α : ℕ) (st : NodamState) :
    nodamStep G α st =
      let Cparts_rev := st.1.1.1
      let Rparts_rev := st.1.1.2
      let Vf := st.1.2
      let cur := st.2
      if cur.isEmpty then st else
      let U1 := univCliqueList G cur
      let rest := cur.filter fun v => !U1.contains v
      if rest.isEmpty then
        (((Cparts_rev, Rparts_rev), cur), [])
      else
        (rest.find? (fun u => decide (α < (compOf G rest u).length))).elim
          (((U1 :: Cparts_rev, rest :: Rparts_rev), Vf), [])
          (fun u =>
            let K1 := compOf G rest u
            let R0 := rest.filter fun v => !K1.contains v
            (((U1 :: Cparts_rev, R0 :: Rparts_rev), Vf), K1)) := rfl

theorem nodamStep_nil (G : Cslib.Complexity.Graph) (α : ℕ)
    (Cr Rr : List (List ℕ)) (Vf : List ℕ) :
    nodamStep G α (((Cr, Rr), Vf), []) = (((Cr, Rr), Vf), []) := by
  simp [nodamStep]

theorem nodamCombAux_eq (G : Cslib.Complexity.Graph) (vs : List ℕ) (α : ℕ) :
    nodamCombAux G vs α =
      let res := (nodamStep G α)^[vs.length] ((([], []), []), vs)
      if res.1.1.1.isEmpty then none
      else some ((res.1.1.1.reverse, res.1.1.2.reverse), res.1.2) := rfl

end Papers.arxiv_2306_16899

end
