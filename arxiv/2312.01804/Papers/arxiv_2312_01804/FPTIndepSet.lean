module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01804.FPTIndepSetSpec
import Papers.arxiv_2312_01804.LenstraPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.List.GetD

/-!
# FPT Algorithm Parameterized by Independent-Set Modules (Theorem 11)

This module proves **Theorem 11** (`main.tex:941`, unlabeled theorem of Chiarelli et al.,
`arXiv:2312.01804`): `CG Min-Max Dissatisfaction` is fixed-parameter tractable (`FPT`) with respect
to the minimum number `d = minISModuleCount G` of independent-set modules partitioning `V(G)`, even
when the number `k` of agents is part of the input.

## Main results

* `Papers.arxiv_2312_01804.computableInPolyTime_fptIndepSetDecider`: polynomial-time
  computability of the budgeted decider `fptIndepSetDecider` on `(inst, budget)` with unary
  `budget`.
* `Papers.arxiv_2312_01804.computableInPolyTime_isModuleParam`: polynomial-time computability of
  `isModuleParam` in unary.
* `Papers.arxiv_2312_01804.minMaxProblem_mem_FPT_isModules`: **Theorem 11** —
  `MinMaxProblem ∈ FPT encMinMax (fun inst => minISModuleCount inst.graph.toDigraph)`.
-/

namespace Papers.arxiv_2312_01804

public section

open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Unary List-Sum, Capped Power-of-Two, Bit-Test, and Projection Primitives -/

private theorem elem_le_length_encList_unary' (L : List ℕ) :
    ∀ x ∈ L, x ≤ (encList encUnary L).length := by
  induction L with
  | nil => intro x hx; simp at hx
  | cons a tl ih =>
    intro x hx
    simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have := ih x hx'; omega

private theorem computableInPolyTime_listSum_unary' :
    ComputableInPolyTime (fun L : List ℕ => L.sum) (encList encUnary) encUnary := by
  let encL := encList encUnary
  let encS := encPair encUnary encUnary
  have hlen : ComputableInPolyTime (fun L : List ℕ => L.length) encL encUnary :=
    length_list encUnary
  have hinit : ComputableInPolyTime (fun _ : List ℕ => ((0 : ℕ), (0 : ℕ))) encL encS :=
    (const (encOut := encUnary) (0 : ℕ)).prod (const (encOut := encUnary) (0 : ℕ))
  have hstep : ComputableInPolyTime
      (fun q : List ℕ × (ℕ × ℕ) => (q.2.1 + q.1.getD q.2.2 0, q.2.2 + 1))
      (encPair encL encS) encS := by
    have hL : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => q.1) (encPair encL encS) encL :=
      fst _ _
    have hacc : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => q.2.1)
        (encPair encL encS) encUnary := (fst _ _).comp (snd _ _)
    have hidx : ComputableInPolyTime (fun q : List ℕ × (ℕ × ℕ) => q.2.2)
        (encPair encL encS) encUnary := (snd _ _).comp (snd _ _)
    exact (unary_add' hacc (listGetDWithInput hL hidx 0)).prod (unary_add' hidx (const 1))
  have hgrow_pb : PolyBounded (fun L : List ℕ => (encL L).length)
      (fun L : List ℕ => 2 * (encList encUnary L).length + 1) :=
    ⟨fun m => 2 * m + 1, ⟨2, Filter.eventually_atTop.mpr ⟨3, fun x hx => by nlinarith⟩⟩,
      fun L => by dsimp only [encL]; omega⟩
  have hiter : ComputableInPolyTime
      (fun L : List ℕ =>
        (fun st : ℕ × ℕ => (st.1 + L.getD st.2 0, st.2 + 1))^[L.length] (0, 0))
      encL encS := by
    refine iterateWithInput_of_bounded_growth hlen hinit hstep
      (growth := fun L => 2 * (encList encUnary L).length + 1) ⟨hgrow_pb, ?_⟩
    intro L st
    have hle : L.getD st.2 0 ≤ (encList encUnary L).length := by
      by_cases hi : st.2 < L.length
      · rw [List.getD_eq_getElem _ _ hi]
        exact elem_le_length_encList_unary' L _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; exact Nat.zero_le _
    simp only [encS, encPair_apply, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    omega
  have hfst := (fst encUnary encUnary).comp hiter
  have heq : (fun L : List ℕ =>
      ((fun st : ℕ × ℕ => (st.1 + L.getD st.2 0, st.2 + 1))^[L.length] (0, 0)).1) =
      fun L : List ℕ => L.sum := by
    funext L
    have htake : ∀ t, t ≤ L.length →
        ((fun st : ℕ × ℕ => (st.1 + L.getD st.2 0, st.2 + 1))^[t] (0, 0)) =
          ((L.take t).sum, t) := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        rw [Function.iterate_succ_apply', ih (by omega)]
        ext
        · dsimp only
          rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton,
            List.getD_eq_getElem _ _ (by omega)]
        · rfl
    have h := htake L.length le_rfl
    rw [List.take_length] at h
    exact congrArg Prod.fst h
  exact heq ▸ hfst

private theorem computableInPolyTime_capTwoPow' :
    ComputableInPolyTime (fun p : ℕ × ℕ => capTwoPow p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  let encP := encPair encUnary encUnary
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encP encUnary := snd _ _
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 1) encP encUnary :=
    unary_min' (fst _ _) (const 1)
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => min q.1.1 (2 * q.2))
      (encPair encP encUnary) encUnary :=
    unary_min' ((fst _ _).comp (fst _ _)) (unary_mul' (const 2) (snd _ _))
  have hgrow : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encP encUnary := fst _ _
  refine iterateWithInput_of_bounded_growth hk hinit hstep (growth := fun p => p.1)
    ⟨hgrow.polyBounded, ?_⟩
  intro p st
  simp only [encUnary_apply, List.length_replicate]
  exact le_trans (min_le_left _ _) (Nat.le_add_left _ _)

private theorem computableInPolyTime_bitTestNat' :
    ComputableInPolyTime (fun p : ℕ × ℕ => bitTestNat p.1 p.2)
      (encPair encUnary encUnary) encBool := by
  let encP := encPair encUnary encUnary
  have hiter : ComputableInPolyTime (fun p : ℕ × ℕ => (fun x : ℕ => x / 2)^[p.2] p.1)
      encP encUnary := by
    refine iterateWithInput_of_bounded_growth (snd encUnary encUnary) (fst encUnary encUnary)
      ((unary_div_const 2).comp (snd encP encUnary))
      (growth := fun _ => 0) ⟨(const (encOut := encUnary) (0 : ℕ)).polyBounded, ?_⟩
    intro _ st
    simp only [encUnary_apply, List.length_replicate, add_zero]
    exact Nat.div_le_self _ _
  exact unary_beq
    ((snd encUnary encUnary).comp (unary_divMod.comp (hiter.prod (const 2)))) (const 1)

private theorem pt_minMax_graph :
    ComputableInPolyTime (fun inst : MinMaxInstance => inst.graph) encMinMax encDigraphRep := by
  fun_prop

private theorem pt_minMax_numAgents :
    ComputableInPolyTime (fun inst : MinMaxInstance => inst.numAgents) encMinMax encNat := by
  fun_prop

private theorem pt_minMax_threshold :
    ComputableInPolyTime (fun inst : MinMaxInstance => inst.threshold) encMinMax encNat := by
  fun_prop

private theorem pt_digraph_numVertices_u :
    ComputableInPolyTime (fun G : DigraphRep => G.numVertices) encDigraphRep encUnary := by
  fun_prop

private theorem pt_digraph_numVertices_b :
    ComputableInPolyTime (fun G : DigraphRep => G.numVertices) encDigraphRep encNat :=
  unary_to_binary.comp pt_digraph_numVertices_u

/-! ### Polynomial-Time Computability of Theorem 11 Decider Components -/

section IndepSetPolyTime

attribute [local irreducible] encDigraphRep encMinMax encIntLinearSystem encIntBin encNat
  encUnary encList encPair encBool encBits

private theorem computableInPolyTime_isModulesReachBool :
    ComputableInPolyTime
      (fun p : ((DigraphRep × List (List ℕ)) × ℕ) × ℕ =>
        isModulesReachBool p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encDigraphRep (encList (encList encUnary))) encUnary) encUnary)
      encBool := by
  let encBlks := encList (encList encUnary)
  let encP := encPair (encPair (encPair encDigraphRep encBlks) encUnary) encUnary
  have hG : ComputableInPolyTime (fun p : _ => p.1.1.1) encP encDigraphRep :=
    (fst encDigraphRep encBlks).comp ((fst _ encUnary).comp (fst _ encUnary))
  have hblks : ComputableInPolyTime (fun p : _ => p.1.1.2) encP encBlks :=
    (snd encDigraphRep encBlks).comp ((fst _ encUnary).comp (fst _ encUnary))
  have hi : ComputableInPolyTime (fun p : _ => p.1.2) encP encUnary :=
    (snd (encPair encDigraphRep encBlks) encUnary).comp (fst _ encUnary)
  have hj : ComputableInPolyTime (fun p : _ => p.2) encP encUnary := snd _ encUnary
  have hri := listHeadDWithInput (listGetDWithInput hblks hi []) (const (encOut := encUnary) 0)
  have hrj := listHeadDWithInput (listGetDWithInput hblks hj []) (const (encOut := encUnary) 0)
  exact (bitsGetDWithInput (computableInPolyTime_reachFrom.comp (hG.prod hri)) hrj false).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_isAssignableMask :
    ComputableInPolyTime
      (fun p : (DigraphRep × List (List ℕ)) × ℕ => isAssignableMask p.1.1 p.1.2 p.2)
      (encPair (encPair encDigraphRep (encList (encList encUnary))) encUnary) encBool := by
  let encBlks := encList (encList encUnary)
  let encP := encPair (encPair encDigraphRep encBlks) encUnary
  have hG : ComputableInPolyTime (fun p : _ => p.1.1) encP encDigraphRep :=
    (fst encDigraphRep encBlks).comp (fst _ encUnary)
  have hblks : ComputableInPolyTime (fun p : _ => p.1.2) encP encBlks :=
    (snd encDigraphRep encBlks).comp (fst _ encUnary)
  have hmask : ComputableInPolyTime (fun p : _ => p.2) encP encUnary := snd _ encUnary
  have hd := (length_list (encList encUnary)).comp hblks
  have hany := anyWith computableInPolyTime_bitTestNat' hmask (range.comp hd)
  let encQ := encPair encP encUnary
  let encR := encPair encQ encUnary
  have hGr := hG.comp ((fst encP encUnary).comp (fst encQ encUnary))
  have hblksr := hblks.comp ((fst encP encUnary).comp (fst encQ encUnary))
  have hmaskr := hmask.comp ((fst encP encUnary).comp (fst encQ encUnary))
  have hir : ComputableInPolyTime (fun r : _ => r.1.2) encR encUnary :=
    (snd encP encUnary).comp (fst encQ encUnary)
  have hjr : ComputableInPolyTime (fun r : _ => r.2) encR encUnary := snd encQ encUnary
  have hbi := computableInPolyTime_bitTestNat'.comp (hmaskr.prod hir)
  have hbj := computableInPolyTime_bitTestNat'.comp (hmaskr.prod hjr)
  have hpairTest := bool_or'
    (bool_not.comp (bool_and' (bool_and' hbi hbj) (bool_not.comp (unary_beq hir hjr))))
    (bool_not.comp (computableInPolyTime_isModulesReachBool.comp
      (((hGr.prod hblksr).prod hir).prod hjr)))
  have hinner := allWith hpairTest id' (range.comp (hd.comp (fst encP encUnary)))
  have hall := allWith hinner id' (range.comp hd)
  exact (bool_and' hany hall).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_assignableMasks :
    ComputableInPolyTime
      (fun p : (DigraphRep × List (List ℕ)) × ℕ => assignableMasks p.1.1 p.1.2 p.2)
      (encPair (encPair encDigraphRep (encList (encList encUnary))) encUnary)
      (encList encUnary) := by
  let encBlks := encList (encList encUnary)
  exact (filterWith computableInPolyTime_isAssignableMask
    (fst (encPair encDigraphRep encBlks) encUnary)
    (range.comp (snd (encPair encDigraphRep encBlks) encUnary))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_undomCountOfMask :
    ComputableInPolyTime
      (fun p : (DigraphRep × List (List ℕ)) × ℕ => undomCountOfMask p.1.1 p.1.2 p.2)
      (encPair (encPair encDigraphRep (encList (encList encUnary))) encUnary) encUnary := by
  let encBlks := encList (encList encUnary)
  let encP := encPair (encPair encDigraphRep encBlks) encUnary
  have hG : ComputableInPolyTime (fun p : _ => p.1.1) encP encDigraphRep :=
    (fst encDigraphRep encBlks).comp (fst _ encUnary)
  have hblks : ComputableInPolyTime (fun p : _ => p.1.2) encP encBlks :=
    (snd encDigraphRep encBlks).comp (fst _ encUnary)
  have hmask : ComputableInPolyTime (fun p : _ => p.2) encP encUnary := snd _ encUnary
  let encQ := encPair encP encUnary
  let encR := encPair encQ encUnary
  have hGr := hG.comp ((fst encP encUnary).comp (fst encQ encUnary))
  have hblksr := hblks.comp ((fst encP encUnary).comp (fst encQ encUnary))
  have hmaskr := hmask.comp ((fst encP encUnary).comp (fst encQ encUnary))
  have hwr : ComputableInPolyTime (fun r : _ => r.1.2) encR encUnary :=
    (snd encP encUnary).comp (fst encQ encUnary)
  have hir : ComputableInPolyTime (fun r : _ => r.2) encR encUnary := snd encQ encUnary
  have hbi := computableInPolyTime_bitTestNat'.comp (hmaskr.prod hir)
  have hblki := listGetDWithInput hblksr hir []
  have hmemBlk := anyWith (unary_beq (snd encUnary encUnary) (fst encUnary encUnary)) hwr hblki
  have hri := listHeadDWithInput hblki (const (encOut := encUnary) 0)
  have hreach := bitsGetDWithInput (computableInPolyTime_reachFrom.comp (hGr.prod hri)) hwr false
  have hdom := anyWith (bool_and' hbi (bool_or' hmemBlk hreach)) id'
    (range.comp ((length_list (encList encUnary)).comp (hblks.comp (fst encP encUnary))))
  exact (countPWith (bool_not.comp hdom) id'
    (range.comp (pt_digraph_numVertices_u.comp hG))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_unionCardOfMask :
    ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ => unionCardOfMask p.1 p.2)
      (encPair (encList (encList encUnary)) encUnary) encUnary := by
  let encBlks := encList (encList encUnary)
  let encP := encPair encBlks encUnary
  have hblks : ComputableInPolyTime (fun p : _ => p.1) encP encBlks := fst encBlks encUnary
  have hmask : ComputableInPolyTime (fun p : _ => p.2) encP encUnary := snd encBlks encUnary
  have hfilt := filterWith computableInPolyTime_bitTestNat' hmask
    (range.comp ((length_list (encList encUnary)).comp hblks))
  have hlens := mapWith
    ((length_list encUnary).comp
      (listGetDWithInput (fst encBlks encUnary) (snd encBlks encUnary) []))
    hblks hfilt
  exact (computableInPolyTime_listSum_unary'.comp hlens).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_activeMasksOfSubMask :
    ComputableInPolyTime
      (fun p : List ℕ × ℕ => activeMasksOfSubMask p.1 p.2)
      (encPair (encList encUnary) encUnary) (encList encUnary) := by
  let encL := encList encUnary
  have hass : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1) (encPair encL encUnary) encL :=
    fst encL encUnary
  have hsub : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2) (encPair encL encUnary) encUnary :=
    snd encL encUnary
  have hfilt := filterWith computableInPolyTime_bitTestNat' hsub
    (range.comp ((length_list encUnary).comp hass))
  exact (mapWith (listGetDWithInput (fst encL encUnary) (snd encL encUnary) 0) hass hfilt).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_activePairsOfMasks :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ => activePairsOfMasks p.1 p.2)
      (encPair encUnary (encList encUnary)) (encList (encPair encUnary encUnary)) := by
  let encL := encList encUnary
  let encP := encPair encUnary encL
  let encQ := encPair encP encUnary
  have hd : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q.1.1) encQ encUnary :=
    (fst encUnary encL).comp (fst encP encUnary)
  have hact : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q.1.2) encQ encL :=
    (snd encUnary encL).comp (fst encP encUnary)
  have hsIdx : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q.2) encQ encUnary :=
    snd encP encUnary
  have hmask := listGetDWithInput hact hsIdx 0
  have hfilt := filterWith computableInPolyTime_bitTestNat' hmask (range.comp hd)
  have hrow := mapWith ((fst encUnary encUnary).prod (snd encUnary encUnary)) hsIdx hfilt
  exact (flatMapWith hrow id'
    (range.comp ((length_list encUnary).comp (snd encUnary encL)))).of_enc_eq fun _ => rfl

private def buildDissatRows (G : DigraphRep) (δ : ℕ) (blks : List (List ℕ))
    (act : List ℕ) (pairs : List (ℕ × ℕ)) : List (List ℤ × ℤ) :=
  let p := act.length + pairs.length
  (List.range act.length).map fun sIdx =>
    let S := act.getD sIdx 0
    let c : ℤ := ((undomCountOfMask G blks S + unionCardOfMask blks S : ℕ) : ℤ) - (δ : ℤ)
    ((List.range p).map fun col =>
      if col == sIdx then c
      else if decide (act.length ≤ col) &&
        ((pairs.getD (col - act.length) (0, 0)).1 == sIdx) then (-1 : ℤ)
      else 0, (0 : ℤ))

private theorem computableInPolyTime_buildDissatRows :
    ComputableInPolyTime
      (fun q : ((((DigraphRep × ℕ) × List (List ℕ)) × List ℕ) × List (ℕ × ℕ)) =>
        buildDissatRows q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encDigraphRep encUnary) (encList (encList encUnary)))
        (encList encUnary)) (encList (encPair encUnary encUnary)))
      (encList (encPair (encList encIntBin) encIntBin)) := by
  let encBlks := encList (encList encUnary)
  let encPr := encPair encUnary encUnary
  let encPrs := encList encPr
  let encQ := encPair (encPair (encPair (encPair encDigraphRep encUnary) encBlks)
    (encList encUnary)) encPrs
  let encS := encPair encQ encUnary
  have hG : ComputableInPolyTime (fun q : _ => q.1.1.1.1) encQ encDigraphRep :=
    (fst encDigraphRep encUnary).comp ((fst _ encBlks).comp ((fst _ (encList encUnary)).comp
      (fst _ encPrs)))
  have hδ : ComputableInPolyTime (fun q : _ => q.1.1.1.2) encQ encUnary :=
    (snd encDigraphRep encUnary).comp ((fst _ encBlks).comp ((fst _ (encList encUnary)).comp
      (fst _ encPrs)))
  have hblks : ComputableInPolyTime (fun q : _ => q.1.1.2) encQ encBlks :=
    (snd (encPair encDigraphRep encUnary) encBlks).comp ((fst _ (encList encUnary)).comp
      (fst _ encPrs))
  have hact : ComputableInPolyTime (fun q : _ => q.1.2) encQ (encList encUnary) :=
    (snd _ (encList encUnary)).comp (fst _ encPrs)
  have hpairs : ComputableInPolyTime (fun q : _ => q.2) encQ encPrs := snd _ encPrs
  have hactLen := (length_list encUnary).comp hact
  have hp := unary_add' hactLen ((length_list encPr).comp hpairs)
  have hGs := hG.comp (fst encQ encUnary)
  have hδs := hδ.comp (fst encQ encUnary)
  have hblkss := hblks.comp (fst encQ encUnary)
  have hacts := hact.comp (fst encQ encUnary)
  have hpairss := hpairs.comp (fst encQ encUnary)
  have hactLens := hactLen.comp (fst encQ encUnary)
  have hps := hp.comp (fst encQ encUnary)
  have hsIdx : ComputableInPolyTime (fun s : _ => s.2) encS encUnary := snd encQ encUnary
  have hS := listGetDWithInput hacts hsIdx 0
  have hc := intBin_sub'
    (intBin_natCast_unary.comp
      (unary_add'
        (computableInPolyTime_undomCountOfMask.comp ((hGs.prod hblkss).prod hS))
        (computableInPolyTime_unionCardOfMask.comp (hblkss.prod hS))))
    (intBin_natCast_unary.comp hδs)
  let encC := encPair encS encUnary
  have hcol : ComputableInPolyTime (fun t : _ => t.2) encC encUnary := snd encS encUnary
  have hsIdxC := hsIdx.comp (fst encS encUnary)
  have hactLenC := hactLens.comp (fst encS encUnary)
  have hpairsC := hpairss.comp (fst encS encUnary)
  have hpr1 := (fst encUnary encUnary).comp
    (listGetDWithInput hpairsC (unary_sub' hcol hactLenC) (0, 0))
  have hentry := (unary_beq hcol hsIdxC).ite (hc.comp (fst encS encUnary))
    ((bool_and' (unary_le' hactLenC hcol) (unary_beq hpr1 hsIdxC)).ite
      (const (encOut := encIntBin) (-1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ)))
  have hrow := (mapWith hentry id' (range.comp hps)).prod (const (encOut := encIntBin) (0 : ℤ))
  exact (mapWith hrow id' (range.comp hactLen)).of_enc_eq fun _ => rfl

private def buildModCapRows (blks : List (List ℕ)) (actLen : ℕ) (pairs : List (ℕ × ℕ)) :
    List (List ℤ × ℤ) :=
  let p := actLen + pairs.length
  (List.range blks.length).map fun iIdx =>
    ((List.range p).map fun col =>
      if decide (actLen ≤ col) &&
        ((pairs.getD (col - actLen) (0, 0)).2 == iIdx) then (1 : ℤ)
      else 0, ((blks.getD iIdx []).length : ℤ))

private theorem computableInPolyTime_buildModCapRows :
    ComputableInPolyTime
      (fun q : (List (List ℕ) × ℕ) × List (ℕ × ℕ) => buildModCapRows q.1.1 q.1.2 q.2)
      (encPair (encPair (encList (encList encUnary)) encUnary)
        (encList (encPair encUnary encUnary)))
      (encList (encPair (encList encIntBin) encIntBin)) := by
  let encBlks := encList (encList encUnary)
  let encPr := encPair encUnary encUnary
  let encPrs := encList encPr
  let encQ := encPair (encPair encBlks encUnary) encPrs
  let encI := encPair encQ encUnary
  have hblks : ComputableInPolyTime (fun q : _ => q.1.1) encQ encBlks :=
    (fst encBlks encUnary).comp (fst _ encPrs)
  have hactLen : ComputableInPolyTime (fun q : _ => q.1.2) encQ encUnary :=
    (snd encBlks encUnary).comp (fst _ encPrs)
  have hpairs : ComputableInPolyTime (fun q : _ => q.2) encQ encPrs := snd _ encPrs
  have hp := unary_add' hactLen ((length_list encPr).comp hpairs)
  have hcol : ComputableInPolyTime (fun t : _ => t.2) (encPair encI encUnary) encUnary :=
    snd encI encUnary
  have hiC : ComputableInPolyTime (fun t : _ => t.1.2) (encPair encI encUnary) encUnary :=
    (snd encQ encUnary).comp (fst encI encUnary)
  have hactLenC := hactLen.comp ((fst encQ encUnary).comp (fst encI encUnary))
  have hpairsC := hpairs.comp ((fst encQ encUnary).comp (fst encI encUnary))
  have hpr2 := (snd encUnary encUnary).comp
    (listGetDWithInput hpairsC (unary_sub' hcol hactLenC) (0, 0))
  have hentry := (bool_and' (unary_le' hactLenC hcol) (unary_beq hpr2 hiC)).ite
    (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ))
  have hrhs := intBin_natCast_unary.comp ((length_list encUnary).comp
    (listGetDWithInput (hblks.comp (fst encQ encUnary)) (snd encQ encUnary) []))
  have hrow := (mapWith hentry id' (range.comp (hp.comp (fst encQ encUnary)))).prod hrhs
  exact (mapWith hrow id' (range.comp ((length_list (encList encUnary)).comp hblks))).of_enc_eq
    fun _ => rfl

private def buildYBoundRows (blks : List (List ℕ)) (actLen : ℕ) (pairs : List (ℕ × ℕ)) :
    List (List ℤ × ℤ) :=
  let p := actLen + pairs.length
  (List.range pairs.length).flatMap fun qIdx =>
    let pr := pairs.getD qIdx (0, 0)
    [ ((List.range p).map fun col =>
        if col == pr.1 then (1 : ℤ)
        else if col == actLen + qIdx then (-1 : ℤ)
        else 0, (0 : ℤ)),
      ((List.range p).map fun col => if col == actLen + qIdx then (-1 : ℤ) else 0, (0 : ℤ)),
      ((List.range p).map fun col => if col == actLen + qIdx then (1 : ℤ) else 0,
        ((blks.getD pr.2 []).length : ℤ)) ]

private theorem computableInPolyTime_buildYBoundRows :
    ComputableInPolyTime
      (fun q : (List (List ℕ) × ℕ) × List (ℕ × ℕ) => buildYBoundRows q.1.1 q.1.2 q.2)
      (encPair (encPair (encList (encList encUnary)) encUnary)
        (encList (encPair encUnary encUnary)))
      (encList (encPair (encList encIntBin) encIntBin)) := by
  let encBlks := encList (encList encUnary)
  let encPr := encPair encUnary encUnary
  let encPrs := encList encPr
  let encRow := encPair (encList encIntBin) encIntBin
  let encQ := encPair (encPair encBlks encUnary) encPrs
  let encI := encPair encQ encUnary
  have hblks : ComputableInPolyTime (fun q : _ => q.1.1) encQ encBlks :=
    (fst encBlks encUnary).comp (fst _ encPrs)
  have hactLen : ComputableInPolyTime (fun q : _ => q.1.2) encQ encUnary :=
    (snd encBlks encUnary).comp (fst _ encPrs)
  have hpairs : ComputableInPolyTime (fun q : _ => q.2) encQ encPrs := snd _ encPrs
  have hp := unary_add' hactLen ((length_list encPr).comp hpairs)
  have hpr := listGetDWithInput (hpairs.comp (fst encQ encUnary)) (snd encQ encUnary) (0, 0)
  have hpr1 := (fst encUnary encUnary).comp hpr
  have hpr2 := (snd encUnary encUnary).comp hpr
  have hcolIdx := unary_add' (hactLen.comp (fst encQ encUnary)) (snd encQ encUnary)
  have hcol : ComputableInPolyTime (fun t : _ => t.2) (encPair encI encUnary) encUnary :=
    snd encI encUnary
  have hps := hp.comp (fst encQ encUnary)
  have hr1 := (mapWith
    ((unary_beq hcol (hpr1.comp (fst encI encUnary))).ite (const (encOut := encIntBin) (1 : ℤ))
      ((unary_beq hcol (hcolIdx.comp (fst encI encUnary))).ite
        (const (encOut := encIntBin) (-1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ))))
    id' (range.comp hps)).prod (const (encOut := encIntBin) (0 : ℤ))
  have hr2 := (mapWith
    ((unary_beq hcol (hcolIdx.comp (fst encI encUnary))).ite
      (const (encOut := encIntBin) (-1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ)))
    id' (range.comp hps)).prod (const (encOut := encIntBin) (0 : ℤ))
  have hr3 := (mapWith
    ((unary_beq hcol (hcolIdx.comp (fst encI encUnary))).ite
      (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ)))
    id' (range.comp hps)).prod
    (intBin_natCast_unary.comp ((length_list encUnary).comp
      (listGetDWithInput (hblks.comp (fst encQ encUnary)) hpr2 [])))
  have h3 := (cons encRow).comp (hr1.prod ((cons encRow).comp (hr2.prod
    ((cons encRow).comp (hr3.prod (const (encOut := encList encRow) []))))))
  exact (flatMapWith h3 id' (range.comp ((length_list encPr).comp hpairs))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_buildIndepSetILP :
    ComputableInPolyTime
      (fun p : (((((DigraphRep × ℕ) × ℕ) × List (List ℕ)) × List ℕ) × ℕ) =>
        buildIndepSetILP p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encDigraphRep encUnary) encUnary)
        (encList (encList encUnary))) (encList encUnary)) encUnary)
      encIntLinearSystem := by
  let encBlks := encList (encList encUnary)
  let encPr := encPair encUnary encUnary
  let encRow := encPair (encList encIntBin) encIntBin
  let encP := encPair (encPair (encPair (encPair (encPair encDigraphRep encUnary) encUnary)
    encBlks) (encList encUnary)) encUnary
  have hG : ComputableInPolyTime (fun p : _ => p.1.1.1.1.1) encP encDigraphRep :=
    (fst encDigraphRep encUnary).comp ((fst _ encUnary).comp ((fst _ encBlks).comp
      ((fst _ (encList encUnary)).comp (fst _ encUnary))))
  have hk : ComputableInPolyTime (fun p : _ => p.1.1.1.1.2) encP encUnary :=
    (snd encDigraphRep encUnary).comp ((fst _ encUnary).comp ((fst _ encBlks).comp
      ((fst _ (encList encUnary)).comp (fst _ encUnary))))
  have hδ : ComputableInPolyTime (fun p : _ => p.1.1.1.2) encP encUnary :=
    (snd (encPair encDigraphRep encUnary) encUnary).comp ((fst _ encBlks).comp
      ((fst _ (encList encUnary)).comp (fst _ encUnary)))
  have hblks : ComputableInPolyTime (fun p : _ => p.1.1.2) encP encBlks :=
    (snd _ encBlks).comp ((fst _ (encList encUnary)).comp (fst _ encUnary))
  have hass : ComputableInPolyTime (fun p : _ => p.1.2) encP (encList encUnary) :=
    (snd _ (encList encUnary)).comp (fst _ encUnary)
  have hsub : ComputableInPolyTime (fun p : _ => p.2) encP encUnary := snd _ encUnary
  have hact := computableInPolyTime_activeMasksOfSubMask.comp (hass.prod hsub)
  have hd := (length_list (encList encUnary)).comp hblks
  have hpairs := computableInPolyTime_activePairsOfMasks.comp (hd.prod hact)
  have hactLen := (length_list encUnary).comp hact
  have hp := unary_add' hactLen ((length_list encPr).comp hpairs)
  have hdissat := computableInPolyTime_buildDissatRows.comp
    ((((hG.prod hδ).prod hblks).prod hact).prod hpairs)
  have hag1 := (mapWith
    ((unary_lt' (snd encUnary encUnary) (fst encUnary encUnary)).ite
      (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ)))
    hactLen (range.comp hp)).prod (intBin_natCast_unary.comp hk)
  have hag2 := (mapWith
    ((unary_lt' (snd encUnary encUnary) (fst encUnary encUnary)).ite
      (const (encOut := encIntBin) (-1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ)))
    hactLen (range.comp hp)).prod (intBin_neg.comp (intBin_natCast_unary.comp hk))
  have hagent := (cons encRow).comp (hag1.prod ((cons encRow).comp
    (hag2.prod (const (encOut := encList encRow) []))))
  have hmodCap := computableInPolyTime_buildModCapRows.comp ((hblks.prod hactLen).prod hpairs)
  let encX := encPair encP encUnary
  have hx1 := (mapWith
    ((unary_beq (snd encUnary encUnary) (fst encUnary encUnary)).ite
      (const (encOut := encIntBin) (-1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ)))
    (snd encP encUnary) (range.comp (hp.comp (fst encP encUnary)))).prod
    (const (encOut := encIntBin) (-1 : ℤ))
  have hx2 := (mapWith
    ((unary_beq (snd encUnary encUnary) (fst encUnary encUnary)).ite
      (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (0 : ℤ)))
    (snd encP encUnary) (range.comp (hp.comp (fst encP encUnary)))).prod
    (intBin_natCast_unary.comp (hk.comp (fst encP encUnary)))
  have hxPair := (cons encRow).comp (hx1.prod ((cons encRow).comp
    (hx2.prod (const (encOut := encList encRow) []))))
  have hxBound := flatMapWith hxPair id' (range.comp hactLen)
  have hyBound := computableInPolyTime_buildYBoundRows.comp ((hblks.prod hactLen).prod hpairs)
  have hrows := (listAppend encRow).comp
    (((listAppend encRow).comp
      (((listAppend encRow).comp
        (((listAppend encRow).comp (hdissat.prod hagent)).prod hmodCap)).prod hxBound)).prod
      hyBound)
  exact (computableInPolyTime_intLinearSystem_mk.comp (hp.prod hrows)).of_enc_eq fun _ => rfl

/-- `fptIndepSetDecider` is computable in polynomial time when `budget` is supplied in unary. -/
theorem computableInPolyTime_fptIndepSetDecider :
    ComputableInPolyTime fptIndepSetDecider (encPair encMinMax encUnary) encBool := by
  let encP := encPair encMinMax encUnary
  have hG : ComputableInPolyTime (fun p : MinMaxInstance × ℕ => p.1.graph) encP encDigraphRep :=
    pt_minMax_graph.comp (fst encMinMax encUnary)
  have hn_u : ComputableInPolyTime (fun p : MinMaxInstance × ℕ => p.1.graph.numVertices)
      encP encUnary := pt_digraph_numVertices_u.comp hG
  have hn_b : ComputableInPolyTime (fun p : MinMaxInstance × ℕ => p.1.graph.numVertices)
      encP encNat := pt_digraph_numVertices_b.comp hG
  have hk_b : ComputableInPolyTime (fun p : MinMaxInstance × ℕ => p.1.numAgents) encP encNat :=
    pt_minMax_numAgents.comp (fst encMinMax encUnary)
  have hd_b : ComputableInPolyTime (fun p : MinMaxInstance × ℕ => p.1.threshold) encP encNat :=
    pt_minMax_threshold.comp (fst encMinMax encUnary)
  have hbud : ComputableInPolyTime (fun p : MinMaxInstance × ℕ => p.2) encP encUnary :=
    snd encMinMax encUnary
  have hdag := computableInPolyTime_isDAGBool.comp hG
  have hk0 := beq hk_b (const (encOut := encNat) (0 : ℕ))
  have hkn := binary_lt' hn_b hk_b
  have hnd := binary_le' hn_b hd_b
  have hk_u := binary_min_unary' hn_u hk_b
  have hδ_u := binary_min_unary' hn_u hd_b
  have hblks := computableInPolyTime_computeISModularPartition.comp hG
  have hcap1 := computableInPolyTime_capTwoPow'.comp
    (hbud.prod ((length_list (encList encUnary)).comp hblks))
  have hassigns := computableInPolyTime_assignableMasks.comp ((hG.prod hblks).prod hcap1)
  have hcap2 := computableInPolyTime_capTwoPow'.comp
    (hbud.prod ((length_list encUnary).comp hassigns))
  let encQ := encPair encP encUnary
  have hsys := computableInPolyTime_buildIndepSetILP.comp
    ((((((hG.comp (fst encP encUnary)).prod (hk_u.comp (fst encP encUnary))).prod
      (hδ_u.comp (fst encP encUnary))).prod (hblks.comp (fst encP encUnary))).prod
      (hassigns.comp (fst encP encUnary))).prod (snd encP encUnary))
  have hsubChk := bool_and'
    (bool_not.comp (unary_beq (snd encP encUnary) (const (encOut := encUnary) 0)))
    (computableInPolyTime_lenstraDecider.comp (hsys.prod (hbud.comp (fst encP encUnary))))
  have hsearch := anyWith hsubChk id' (range.comp hcap2)
  have hcomb := (bool_not.comp hdag).ite (const (encOut := encBool) false)
    (hk0.ite (const (encOut := encBool) true) (hkn.ite hnd hsearch))
  refine hcomb.of_enc_eq fun p => congrArg encBool ?_
  rw [fptIndepSetDecider_eq]
  dsimp only [Function.comp_apply]
  by_cases h1 : (!p.1.graph.isDAGBool) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have h0 : (p.1.numAgents == 0) = decide (p.1.numAgents = 0) := by
      apply Bool.eq_iff_iff.mpr; simp
    rw [h0]

/-- `isModuleParam` is computable in polynomial time in unary. -/
theorem computableInPolyTime_isModuleParam :
    ComputableInPolyTime isModuleParam encMinMax encUnary := by
  have hdag := computableInPolyTime_isDAGBool.comp pt_minMax_graph
  have hd_u := (length_list (encList encUnary)).comp
    (computableInPolyTime_computeISModularPartition.comp pt_minMax_graph)
  exact (hdag.ite hd_u (const (encOut := encUnary) 0)).of_enc_eq fun _ => rfl

end IndepSetPolyTime

/-! ### Theorem 11 (`main.tex:941`) -/

/-- **Theorem 11 (`main.tex:941`)**: `CG Min-Max Dissatisfaction` is fixed-parameter tractable
with respect to the minimum number `d = minISModuleCount G` of independent-set modules
partitioning `V(G)` (even for an arbitrary number `k` of agents). -/
theorem minMaxProblem_mem_FPT_isModules :
    MinMaxProblem ∈ FPT encMinMax (fun inst => minISModuleCount inst.graph.toDigraph) := by
  refine mem_FPT_of_tower_pad 7 computableInPolyTime_fptIndepSetDecider
    computableInPolyTime_isModuleParam ?_ mem_minMaxProblem_iff_fptIndepSetDecider
  intro inst
  rw [isModuleParam_eq]
  split_ifs with hdag
  · have hDAG := inst.graph.isDAGBool_eq_true_iff.mp hdag
    rw [(computeISModularPartition_spec inst.graph hDAG.irrefl).2.2.2]
  · exact Nat.zero_le _

end

end Papers.arxiv_2312_01804
