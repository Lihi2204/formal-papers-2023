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

public import Papers.arxiv_2312_01804.FPTPathISSpec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.List.GetD

/-!
# FPT Algorithm for Agents Plus Path/Independent-Set Modules (Theorem 10)

This module proves **Theorem 10 (`thm:nd`)** of Chiarelli et al. (arXiv:2312.01804):
`CG Min-Max Dissatisfaction` is fixed-parameter tractable (`FPT`) with respect to `k + d`, where
`k` is the number of agents and `d = minPathISModuleCount G` is the minimum number of path modules
and independent set modules partitioning `V(G)`.

## Main results

* `Papers.arxiv_2312_01804.computableInPolyTime_fptPathISDecider`: polynomial-time computability
  of the budgeted decider `fptPathISDecider` on `(inst, budget)` with unary `budget`.
* `Papers.arxiv_2312_01804.minMaxProblem_mem_FPT_agents_add_pathISModules`: **Theorem 10** —
  `MinMaxProblem ∈ FPT encMinMax (fun inst => inst.numAgents +`
  `minPathISModuleCount inst.graph.toDigraph)`.
-/

namespace Papers.arxiv_2312_01804

public section

open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Polynomial-Time Primitives for Unary List Sum, Digit Extraction, and Bit Testing -/

private theorem elem_le_length_encList_unary (L : List ℕ) :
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

private theorem computableInPolyTime_listSum_unary :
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
    have hval := listGetDWithInput hL hidx 0
    exact (unary_add' hacc hval).prod (unary_add' hidx (const 1))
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
        exact elem_le_length_encList_unary L _ (List.getElem_mem hi)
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

private theorem computableInPolyTime_decodeDigits :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decodeDigits p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encUnary) := by
  let encP := encPair (encPair encUnary encUnary) encUnary
  let encS := encPair encUnary (encList encUnary)
  have hlen : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encP encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.2, ([] : List ℕ))) encP encS :=
    (snd _ _).prod (const ([] : List ℕ))
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × List ℕ) => decodeDigitsStep q.1.1.1 q.2)
      (encPair encP encS) encS := by
    have hbase : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × List ℕ) => q.1.1.1)
        (encPair encP encS) encUnary := (fst _ _).comp ((fst _ _).comp (fst _ _))
    have hq : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × List ℕ) => q.2.1)
        (encPair encP encS) encUnary := (fst _ _).comp (snd _ _)
    have hacc : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × List ℕ) => q.2.2)
        (encPair encP encS) (encList encUnary) := (snd _ _).comp (snd _ _)
    have hdm := unary_divMod.comp (hq.prod hbase)
    exact ((fst encUnary encUnary).comp hdm).prod
      ((cons encUnary).comp (((snd encUnary encUnary).comp hdm).prod hacc))
  have hgrow : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.1.1 + 1) encP encUnary :=
    unary_add' (unary_mul' (const 2) ((fst _ _).comp (fst _ _))) (const 1)
  have hiter : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => (decodeDigitsStep p.1.1)^[p.1.2] (p.2, []))
      encP encS := by
    refine iterateWithInput_of_bounded_growth hlen hinit hstep
      (growth := fun p => 2 * p.1.1 + 1) ⟨hgrow.polyBounded, ?_⟩
    intro p st
    simp only [encS, decodeDigitsStep_eq, encPair_apply, encList_cons, List.length_append,
      length_frame, encUnary_apply, List.length_replicate]
    by_cases hb : p.1.1 = 0
    · simp only [hb, Nat.div_zero, Nat.mod_zero]; omega
    · have hdiv : st.1 / p.1.1 ≤ st.1 := Nat.div_le_self _ _
      have hmod : st.1 % p.1.1 < p.1.1 := Nat.mod_lt _ (Nat.pos_of_ne_zero hb)
      omega
  exact (listReverse encUnary).comp ((snd encUnary (encList encUnary)).comp hiter)

private theorem computableInPolyTime_capTwoPow :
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

private theorem computableInPolyTime_bitTestNat :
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

/-! ### Polynomial-Time Computability of `fptPathISDecider` and `pathISParam` -/

private theorem computableInPolyTime_guessBaseVerts :
    ComputableInPolyTime
      (fun p : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ =>
        guessBaseVerts p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList (encPair encBool (encList encUnary))))
        (encList encUnary)) encUnary) (encList encUnary) := by
  let encBlk := encPair encBool (encList encUnary)
  let encParts := encList encBlk
  let encP := encPair (encPair (encPair encUnary encParts) (encList encUnary)) encUnary
  let encQ := encPair encP encUnary
  have hr : ComputableInPolyTime
      (fun p : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ => List.range p.1.1.2.length)
      encP (encList encUnary) :=
    range.comp ((length_list encBlk).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
  have hblk_body : ComputableInPolyTime
      (fun q : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
        let blk := q.1.1.1.2.getD q.2 (false, [])
        if blk.1 then
          ((List.range (min q.1.1.1.1 blk.2.length)).filter fun r =>
            q.1.1.2.getD (q.2 * q.1.1.1.1 + r) 0 == q.1.2).map fun r => blk.2.getD r 0
        else if q.1.1.2.getD (q.2 * q.1.1.1.1 + q.1.2) 0 == 1 then
          [blk.2.getD ((List.range q.1.2).countP fun j' =>
            q.1.1.2.getD (q.2 * q.1.1.1.1 + j') 0 == 1) 0]
        else [])
      encQ (encList encUnary) := by
    have hk : ComputableInPolyTime (fun q : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
        q.1.1.1.1) encQ encUnary := (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
    have hparts : ComputableInPolyTime (fun q : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
        q.1.1.1.2) encQ encParts := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
    have hdig : ComputableInPolyTime (fun q : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
        q.1.1.2) encQ (encList encUnary) := (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hj : ComputableInPolyTime (fun q : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
        q.1.2) encQ encUnary := (snd _ _).comp (fst _ _)
    have hi : ComputableInPolyTime (fun q : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
        q.2) encQ encUnary := snd _ _
    have hblk := listGetDWithInput hparts hi (false, [])
    have hblk1 : ComputableInPolyTime
        (fun q : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
          (q.1.1.1.2.getD q.2 (false, [])).1) encQ encBool := (fst _ _).comp hblk
    have hblk2 : ComputableInPolyTime
        (fun q : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
          (q.1.1.1.2.getD q.2 (false, [])).2) encQ (encList encUnary) := (snd _ _).comp hblk
    have hik := unary_mul' hi hk
    have hthen : ComputableInPolyTime
        (fun q : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
          ((List.range (min q.1.1.1.1 (q.1.1.1.2.getD q.2 (false, [])).2.length)).filter fun r =>
            q.1.1.2.getD (q.2 * q.1.1.1.1 + r) 0 == q.1.2).map fun r =>
            (q.1.1.1.2.getD q.2 (false, [])).2.getD r 0)
        encQ (encList encUnary) := by
      have hrm := range.comp (unary_min' hk ((length_list encUnary).comp hblk2))
      have hfilt := filterWithInput
        (test := fun (q : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ) (r : ℕ) =>
          q.1.1.2.getD (q.2 * q.1.1.1.1 + r) 0 == q.1.2)
        hrm
        (unary_beq
          (listGetDWithInput (hdig.comp (fst _ _)) (unary_add' (hik.comp (fst _ _)) (snd _ _)) 0)
          (hj.comp (fst _ _)))
      exact mapWith (listGetDWithInput (hblk2.comp (fst _ _)) (snd _ _) 0) id' hfilt
    have hcond_is := unary_beq (listGetDWithInput hdig (unary_add' hik hj) 0) (const 1)
    have hrank : ComputableInPolyTime
        (fun q : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
          (List.range q.1.2).countP fun j' => q.1.1.2.getD (q.2 * q.1.1.1.1 + j') 0 == 1)
        encQ encUnary :=
      countPWithInput
        (test := fun (q : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ) (j' : ℕ) =>
          q.1.1.2.getD (q.2 * q.1.1.1.1 + j') 0 == 1)
        (range.comp hj)
        (unary_beq
          (listGetDWithInput (hdig.comp (fst _ _)) (unary_add' (hik.comp (fst _ _)) (snd _ _)) 0)
          (const 1))
    have his_then : ComputableInPolyTime
        (fun q : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
          [(q.1.1.1.2.getD q.2 (false, [])).2.getD
            ((List.range q.1.2).countP fun j' => q.1.1.2.getD (q.2 * q.1.1.1.1 + j') 0 == 1) 0])
        encQ (encList encUnary) :=
      (cons encUnary).comp ((listGetDWithInput hblk2 hrank 0).prod (const ([] : List ℕ)))
    exact hblk1.ite hthen (hcond_is.ite his_then (const ([] : List ℕ)))
  exact flatMapWithInput hr hblk_body

private theorem computableInPolyTime_guessIsValid :
    ComputableInPolyTime
      (fun p : (ℕ × List (Bool × List ℕ)) × List ℕ => guessIsValid p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encBool (encList encUnary))))
        (encList encUnary)) encBool := by
  let encBlk := encPair encBool (encList encUnary)
  let encParts := encList encBlk
  let encP := encPair (encPair encUnary encParts) (encList encUnary)
  let encQ := encPair encP encUnary
  have hr : ComputableInPolyTime
      (fun p : (ℕ × List (Bool × List ℕ)) × List ℕ => List.range p.1.2.length)
      encP (encList encUnary) :=
    range.comp ((length_list encBlk).comp ((snd _ _).comp (fst _ _)))
  have hblk_check : ComputableInPolyTime
      (fun q : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ =>
        let blk := q.1.1.2.getD q.2 (false, [])
        if blk.1 then
          let m := min q.1.1.1 blk.2.length
          (List.range m).all fun r₁ =>
            (List.range m).all fun r₂ =>
              (r₁ == r₂) || decide (q.1.1.1 ≤ q.1.2.getD (q.2 * q.1.1.1 + r₁) 0) ||
                !(q.1.2.getD (q.2 * q.1.1.1 + r₁) 0 == q.1.2.getD (q.2 * q.1.1.1 + r₂) 0)
        else
          decide (((List.range q.1.1.1).countP fun j =>
            q.1.2.getD (q.2 * q.1.1.1 + j) 0 == 1) ≤ blk.2.length))
      encQ encBool := by
    have hk : ComputableInPolyTime (fun q : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ => q.1.1.1)
        encQ encUnary := (fst _ _).comp ((fst _ _).comp (fst _ _))
    have hparts : ComputableInPolyTime
        (fun q : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ => q.1.1.2)
        encQ encParts := (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hdig : ComputableInPolyTime
        (fun q : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ => q.1.2)
        encQ (encList encUnary) := (snd _ _).comp (fst _ _)
    have hi : ComputableInPolyTime (fun q : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ => q.2)
        encQ encUnary := snd _ _
    have hblk := listGetDWithInput hparts hi (false, [])
    have hblk1 := (fst _ _).comp hblk
    have hblk2 := (snd _ _).comp hblk
    have hm := unary_min' hk ((length_list encUnary).comp hblk2)
    have hrm := range.comp hm
    have hik := unary_mul' hi hk
    have hpath_ok : ComputableInPolyTime
        (fun q : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ =>
          let m := min q.1.1.1 (q.1.1.2.getD q.2 (false, [])).2.length
          (List.range m).all fun r₁ =>
            (List.range m).all fun r₂ =>
              (r₁ == r₂) || decide (q.1.1.1 ≤ q.1.2.getD (q.2 * q.1.1.1 + r₁) 0) ||
                !(q.1.2.getD (q.2 * q.1.1.1 + r₁) 0 == q.1.2.getD (q.2 * q.1.1.1 + r₂) 0))
        encQ encBool := by
      let encR := encPair encQ encUnary
      let encS := encPair encR encUnary
      have hkS := hk.comp ((fst encQ encUnary).comp (fst encR encUnary))
      have hdigS := hdig.comp ((fst encQ encUnary).comp (fst encR encUnary))
      have hikS := hik.comp ((fst encQ encUnary).comp (fst encR encUnary))
      have hr1S : ComputableInPolyTime
          (fun s : ((((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ => s.1.2)
          encS encUnary := (snd _ _).comp (fst _ _)
      have hr2S : ComputableInPolyTime
          (fun s : ((((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ => s.2)
          encS encUnary := snd _ _
      have hd1 := listGetDWithInput hdigS (unary_add' hikS hr1S) 0
      have hd2 := listGetDWithInput hdigS (unary_add' hikS hr2S) 0
      have htest := bool_or' (bool_or' (unary_beq hr1S hr2S) (unary_le' hkS hd1))
        (bool_not.comp (unary_beq hd1 hd2))
      have hinner := allWithInput
        (test := fun (r : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ) (r₂ : ℕ) =>
          (r.2 == r₂) || decide (r.1.1.1.1 ≤ r.1.1.2.getD (r.1.2 * r.1.1.1.1 + r.2) 0) ||
            !(r.1.1.2.getD (r.1.2 * r.1.1.1.1 + r.2) 0 ==
              r.1.1.2.getD (r.1.2 * r.1.1.1.1 + r₂) 0))
        (hrm.comp (fst _ _)) htest
      exact allWithInput
        (test := fun (q : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) (r₁ : ℕ) =>
          (List.range (min q.1.1.1 (q.1.1.2.getD q.2 (false, [])).2.length)).all fun r₂ =>
            (r₁ == r₂) || decide (q.1.1.1 ≤ q.1.2.getD (q.2 * q.1.1.1 + r₁) 0) ||
              !(q.1.2.getD (q.2 * q.1.1.1 + r₁) 0 == q.1.2.getD (q.2 * q.1.1.1 + r₂) 0))
        hrm hinner
    have hcnt := countPWithInput
      (test := fun (q : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) (j : ℕ) =>
        q.1.2.getD (q.2 * q.1.1.1 + j) 0 == 1)
      (range.comp hk)
      (unary_beq
        (listGetDWithInput (hdig.comp (fst _ _)) (unary_add' (hik.comp (fst _ _)) (snd _ _)) 0)
        (const 1))
    have his_ok := unary_le' hcnt ((length_list encUnary).comp hblk2)
    exact hblk1.ite hpath_ok his_ok
  exact allWithInput hr hblk_check

private theorem computableInPolyTime_guessIsAntichainCompat :
    ComputableInPolyTime
      (fun p : ((DigraphRep × ℕ) × List (Bool × List ℕ)) × List ℕ =>
        guessIsAntichainCompat p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encDigraphRep encUnary)
        (encList (encPair encBool (encList encUnary)))) (encList encUnary)) encBool := by
  let encBlk := encPair encBool (encList encUnary)
  let encParts := encList encBlk
  let encP := encPair (encPair (encPair encDigraphRep encUnary) encParts) (encList encUnary)
  let encQ := encPair encP encUnary
  let encR := encPair encQ encUnary
  let encS := encPair encR encUnary
  have hkP : ComputableInPolyTime
      (fun p : ((DigraphRep × ℕ) × List (Bool × List ℕ)) × List ℕ => p.1.1.2)
      encP encUnary := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hG_S : ComputableInPolyTime
      (fun s : (((((DigraphRep × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ =>
        s.1.1.1.1.1.1) encS encDigraphRep := by fun_prop
  have hpartsR : ComputableInPolyTime
      (fun r : ((((DigraphRep × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ => r.1.1.1.2)
      encR encParts := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hdigR : ComputableInPolyTime
      (fun r : ((((DigraphRep × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ => r.1.1.2)
      encR (encList encUnary) := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hkR : ComputableInPolyTime
      (fun r : ((((DigraphRep × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ => r.1.1.1.1.2)
      encR encUnary := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have hjR : ComputableInPolyTime
      (fun r : ((((DigraphRep × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ => r.1.2)
      encR encUnary := (snd _ _).comp (fst _ _)
  have hiR : ComputableInPolyTime
      (fun r : ((((DigraphRep × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ => r.2)
      encR encUnary := snd _ _
  have hblkR := listGetDWithInput hpartsR hiR (false, [])
  have hblk1R := (fst _ _).comp hblkR
  have hblk2R := (snd _ _).comp hblkR
  have hheadS := (headD (encA := encUnary) 0).comp (hblk2R.comp (fst encR encUnary))
  have hinS := anyWithInput
    (test := fun (s : (((((DigraphRep × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ)
        (x : ℕ) => x == s.2)
    (hblk2R.comp (fst encR encUnary))
    (unary_beq (snd encS encUnary) ((snd encR encUnary).comp (fst encS encUnary)))
  have hreachS := bitsGetDWithInput
    (computableInPolyTime_reachFrom.comp (hG_S.prod (snd _ _))) hheadS false
  have hu_all : ComputableInPolyTime
      (fun r : ((((DigraphRep × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
        (guessBaseVerts r.1.1.1.1.2 r.1.1.1.2 r.1.1.2 r.1.2).all fun u =>
          (r.1.1.1.2.getD r.2 (false, [])).2.any (fun x => x == u) ||
            !((r.1.1.1.1.1.reachFrom u).getD ((r.1.1.1.2.getD r.2 (false, [])).2.headD 0) false))
      encR encBool :=
    allWithInput
      (test := fun (r : ((((DigraphRep × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ) (u : ℕ) =>
        (r.1.1.1.2.getD r.2 (false, [])).2.any (fun x => x == u) ||
          !((r.1.1.1.1.1.reachFrom u).getD ((r.1.1.1.2.getD r.2 (false, [])).2.headD 0) false))
      (computableInPolyTime_guessBaseVerts.comp
        (((hkR.prod hpartsR).prod hdigR).prod hjR))
      (bool_or' hinS (bool_not.comp hreachS))
  have htestR := bool_or' (bool_or' hblk1R
    (bool_not.comp (unary_beq (listGetDWithInput hdigR (unary_add' (unary_mul' hiR hkR) hjR) 0)
      (const 1)))) hu_all
  have hi_all := allWithInput
    (test := fun (q : (((DigraphRep × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) (i : ℕ) =>
      let blk := q.1.1.2.getD i (false, [])
      blk.1 || !(q.1.2.getD (i * q.1.1.1.2 + q.2) 0 == 1) ||
        (guessBaseVerts q.1.1.1.2 q.1.1.2 q.1.2 q.2).all fun u =>
          blk.2.any (fun x => x == u) || !((q.1.1.1.1.reachFrom u).getD (blk.2.headD 0) false))
    (range.comp ((length_list encBlk).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))))
    htestR
  exact allWithInput (range.comp hkP) hi_all

private theorem computableInPolyTime_guessDemand :
    ComputableInPolyTime
      (fun p : ((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ =>
        guessDemand p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encDigraphRep encUnary) encUnary)
        (encList (encPair encBool (encList encUnary)))) (encList encUnary)) encUnary) encUnary := by
  let encBlk := encPair encBool (encList encUnary)
  let encParts := encList encBlk
  let encP := encPair (encPair (encPair (encPair (encPair encDigraphRep encUnary) encUnary)
    encParts) (encList encUnary)) encUnary
  let encQ := encPair encP encUnary
  have hG : ComputableInPolyTime (fun p : ((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) ×
      List ℕ) × ℕ => p.1.1.1.1.1) encP encDigraphRep := by fun_prop
  have hk : ComputableInPolyTime (fun p : ((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) ×
      List ℕ) × ℕ => p.1.1.1.1.2) encP encUnary := by fun_prop
  have hδ : ComputableInPolyTime (fun p : ((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) ×
      List ℕ) × ℕ => p.1.1.1.2) encP encUnary := by fun_prop
  have hparts : ComputableInPolyTime (fun p : ((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) ×
      List ℕ) × ℕ => p.1.1.2) encP encParts :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hdig : ComputableInPolyTime (fun p : ((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) ×
      List ℕ) × ℕ => p.1.2) encP (encList encUnary) := (snd _ _).comp (fst _ _)
  have hj : ComputableInPolyTime (fun p : ((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) ×
      List ℕ) × ℕ => p.2) encP encUnary := snd _ _
  have hB := computableInPolyTime_guessBaseVerts.comp (((hk.prod hparts).prod hdig).prod hj)
  have hdom_test : ComputableInPolyTime
      (fun q : (((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
        (guessBaseVerts q.1.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2).any fun u =>
          (q.1.1.1.1.1.1.reachFrom u).getD q.2 false)
      encQ encBool :=
    anyWithInput
      (test := fun (q : (((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ)
          (u : ℕ) => (q.1.1.1.1.1.1.reachFrom u).getD q.2 false)
      (hB.comp (fst _ _))
      (bitsGetDWithInput
        (computableInPolyTime_reachFrom.comp ((hG.comp ((fst _ _).comp (fst _ _))).prod (snd _ _)))
        ((snd _ _).comp (fst _ _)) false)
  have hn : ComputableInPolyTime (fun p : ((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) ×
      List ℕ) × ℕ => p.1.1.1.1.1.numVertices) encP encUnary := by fun_prop
  have hsat := countPWithInput
    (test := fun (p : ((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) (w : ℕ) =>
      (guessBaseVerts p.1.1.1.1.2 p.1.1.2 p.1.2 p.2).any fun u =>
        (p.1.1.1.1.1.reachFrom u).getD w false)
    (range.comp hn) hdom_test
  exact unary_sub' (unary_sub' hn hδ) hsat

private theorem computableInPolyTime_guessSupply :
    ComputableInPolyTime
      (fun p : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ =>
        guessSupply p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList (encPair encBool (encList encUnary))))
        (encList encUnary)) encUnary) encUnary := by
  let encBlk := encPair encBool (encList encUnary)
  let encParts := encList encBlk
  let encP := encPair (encPair (encPair encUnary encParts) (encList encUnary)) encUnary
  have hk : ComputableInPolyTime (fun p : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ => p.1.1.1)
      encP encUnary := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hparts : ComputableInPolyTime (fun p : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ => p.1.1.2)
      encP encParts := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hdig : ComputableInPolyTime (fun p : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ => p.1.2)
      encP (encList encUnary) := (snd _ _).comp (fst _ _)
  have hi : ComputableInPolyTime (fun p : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ => p.2)
      encP encUnary := snd _ _
  have hblk := listGetDWithInput hparts hi (false, [])
  have hcnt := countPWithInput
    (test := fun (p : ((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) (j : ℕ) =>
      p.1.2.getD (p.2 * p.1.1.1 + j) 0 == 1)
    (range.comp hk)
    (unary_beq
      (listGetDWithInput (hdig.comp (fst _ _))
        (unary_add' ((unary_mul' hi hk).comp (fst _ _)) (snd _ _)) 0)
      (const 1))
  exact ((fst _ _).comp hblk).ite (const 0)
    (unary_sub' ((length_list encUnary).comp ((snd _ _).comp hblk)) hcnt)

private theorem computableInPolyTime_guessCompat :
    ComputableInPolyTime
      (fun p : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
        guessCompat p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary (encList (encPair encBool (encList encUnary))))
        (encList encUnary)) encUnary) encUnary) encBool := by
  let encBlk := encPair encBool (encList encUnary)
  let encParts := encList encBlk
  let encP := encPair (encPair (encPair (encPair encUnary encParts) (encList encUnary)) encUnary)
    encUnary
  have hk : ComputableInPolyTime (fun p : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
      p.1.1.1.1) encP encUnary := (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hparts : ComputableInPolyTime (fun p : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
      p.1.1.1.2) encP encParts := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hdig : ComputableInPolyTime (fun p : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
      p.1.1.2) encP (encList encUnary) := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hj : ComputableInPolyTime (fun p : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
      p.1.2) encP encUnary := (snd _ _).comp (fst _ _)
  have hi : ComputableInPolyTime (fun p : (((ℕ × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
      p.2) encP encUnary := snd _ _
  have hblk := listGetDWithInput hparts hi (false, [])
  exact bool_and' (bool_not.comp ((fst _ _).comp hblk))
    (unary_beq (listGetDWithInput hdig (unary_add' (unary_mul' hi hk) hj) 0) (const 1))

private theorem computableInPolyTime_hallCheckBool :
    ComputableInPolyTime
      (fun p : ((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ =>
        hallCheckBool p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encDigraphRep encUnary) encUnary)
        (encList (encPair encBool (encList encUnary)))) (encList encUnary)) encUnary) encBool := by
  let encBlk := encPair encBool (encList encUnary)
  let encParts := encList encBlk
  let encCtx := encPair (encPair (encPair (encPair encDigraphRep encUnary) encUnary) encParts)
    (encList encUnary)
  let encP := encPair encCtx encUnary
  let encQ := encPair encP encUnary
  have hmask_test : ComputableInPolyTime
      (fun q : (((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
        let lhs := (((List.range q.1.1.1.1.1.2).filter fun j => bitTestNat q.2 j).map
          (guessDemand q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2)).sum
        let rhs := (((List.range q.1.1.1.2.length).filter fun i =>
          (List.range q.1.1.1.1.1.2).any fun j =>
            bitTestNat q.2 j && guessCompat q.1.1.1.1.1.2 q.1.1.1.2 q.1.1.2 j i).map
          (guessSupply q.1.1.1.1.1.2 q.1.1.1.2 q.1.1.2)).sum
        decide (lhs ≤ rhs))
      encQ encBool := by
    have hctx : ComputableInPolyTime
        (fun q : (((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ => q.1.1)
        encQ encCtx := (fst _ _).comp (fst _ _)
    have hk : ComputableInPolyTime
        (fun q : (((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
          q.1.1.1.1.1.2) encQ encUnary :=
      (snd _ _).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp hctx)))
    have hparts : ComputableInPolyTime
        (fun q : (((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
          q.1.1.1.2) encQ encParts := (snd _ _).comp ((fst _ _).comp hctx)
    have hdig : ComputableInPolyTime
        (fun q : (((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ =>
          q.1.1.2) encQ (encList encUnary) := (snd _ _).comp hctx
    have hmask : ComputableInPolyTime
        (fun q : (((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ => q.2)
        encQ encUnary := snd _ _
    have hU := filterWithInput
      (test := fun (q : (((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ)
          (j : ℕ) => bitTestNat q.2 j)
      (range.comp hk)
      (computableInPolyTime_bitTestNat.comp ((hmask.comp (fst _ _)).prod (snd _ _)))
    have hlhs := computableInPolyTime_listSum_unary.comp
      (mapWith computableInPolyTime_guessDemand hctx hU)
    have hNU_test : ComputableInPolyTime
        (fun r : ((((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ =>
          (List.range r.1.1.1.1.1.1.2).any fun j =>
            bitTestNat r.1.2 j && guessCompat r.1.1.1.1.1.1.2 r.1.1.1.1.2 r.1.1.1.2 j r.2)
        (encPair encQ encUnary) encBool :=
      anyWithInput
        (test := fun (r : ((((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) ×
            ℕ) × ℕ) (j : ℕ) =>
          bitTestNat r.1.2 j && guessCompat r.1.1.1.1.1.1.2 r.1.1.1.1.2 r.1.1.1.2 j r.2)
        (range.comp (hk.comp (fst _ _)))
        (bool_and'
          (computableInPolyTime_bitTestNat.comp
            ((hmask.comp ((fst _ _).comp (fst _ _))).prod (snd _ _)))
          (computableInPolyTime_guessCompat.comp
            ((((((hk.comp (fst _ _)).prod (hparts.comp (fst _ _))).prod
              (hdig.comp (fst _ _))).comp (fst _ _)).prod (snd _ _)).prod
              ((snd _ _).comp (fst _ _)))))
    have hNU := filterWithInput
      (test := fun (q : (((((DigraphRep × ℕ) × ℕ) × List (Bool × List ℕ)) × List ℕ) × ℕ) × ℕ)
          (i : ℕ) =>
        (List.range q.1.1.1.1.1.2).any fun j =>
          bitTestNat q.2 j && guessCompat q.1.1.1.1.1.2 q.1.1.1.2 q.1.1.2 j i)
      (range.comp ((length_list encBlk).comp hparts)) hNU_test
    have hrhs := computableInPolyTime_listSum_unary.comp
      (mapWith computableInPolyTime_guessSupply ((hk.prod hparts).prod hdig) hNU)
    exact unary_le' hlhs hrhs
  exact allWithInput (range.comp (snd encCtx encUnary)) hmask_test

/-- The budgeted decider `fptPathISDecider` is computable in polynomial time when `budget` is
provided in unary. -/
theorem computableInPolyTime_fptPathISDecider :
    ComputableInPolyTime fptPathISDecider (encPair encMinMax encUnary) encBool := by
  let encP := encPair encMinMax encUnary
  let encBlk := encPair encBool (encList encUnary)
  let encParts := encList encBlk
  have hG : ComputableInPolyTime (fun p : MinMaxInstance × ℕ => p.1.graph)
      encP encDigraphRep := by fun_prop
  have hn_u : ComputableInPolyTime (fun p : MinMaxInstance × ℕ => p.1.graph.numVertices)
      encP encUnary := by fun_prop
  have hn_b : ComputableInPolyTime (fun p : MinMaxInstance × ℕ => p.1.graph.numVertices)
      encP encNat := unary_to_binary.comp hn_u
  have hk_b : ComputableInPolyTime (fun p : MinMaxInstance × ℕ => p.1.numAgents)
      encP encNat := by fun_prop
  have hd_b : ComputableInPolyTime (fun p : MinMaxInstance × ℕ => p.1.threshold)
      encP encNat := by fun_prop
  have hbud : ComputableInPolyTime (fun p : MinMaxInstance × ℕ => p.2) encP encUnary := snd _ _
  have hdag := computableInPolyTime_isDAGBool.comp hG
  have hk0 := beq hk_b (const (encOut := encNat) (0 : ℕ))
  have hkn := binary_lt' hn_b hk_b
  have hnd := binary_le' hn_b hd_b
  have hk_u := binary_min_unary' hn_u hk_b
  have hδ_u := binary_min_unary' hn_u hd_b
  have hparts : ComputableInPolyTime
      (fun p : MinMaxInstance × ℕ => computePathISModularPartition p.1.graph)
      encP encParts := computableInPolyTime_computePathISModularPartition.comp hG
  have htwo := computableInPolyTime_capTwoPow.comp (hbud.prod hk_u)
  have hchk_code : ComputableInPolyTime
      (fun q : (MinMaxInstance × ℕ) × ℕ =>
        fptPathISCheckGuess q.1.1.graph (min q.1.1.graph.numVertices q.1.1.numAgents)
          (min q.1.1.graph.numVertices q.1.1.threshold)
          (computePathISModularPartition q.1.1.graph)
          (capTwoPow q.1.2 (min q.1.1.graph.numVertices q.1.1.numAgents)) q.2)
      (encPair encP encUnary) encBool := by
    have hGq := hG.comp (fst encP encUnary)
    have hkq := hk_u.comp (fst encP encUnary)
    have hδq := hδ_u.comp (fst encP encUnary)
    have hpq := hparts.comp (fst encP encUnary)
    have htq := htwo.comp (fst encP encUnary)
    have hdig := computableInPolyTime_decodeDigits.comp
      (((unary_add' hkq (const 1)).prod (unary_mul' hkq ((length_list encBlk).comp hpq))).prod
        (snd encP encUnary))
    have hval := computableInPolyTime_guessIsValid.comp ((hkq.prod hpq).prod hdig)
    have hanti := computableInPolyTime_guessIsAntichainCompat.comp
      (((hGq.prod hkq).prod hpq).prod hdig)
    have hhall := computableInPolyTime_hallCheckBool.comp
      (((((hGq.prod hkq).prod hδq).prod hpq).prod hdig).prod htq)
    exact bool_and' (bool_and' hval hanti) hhall
  have hsearch := anyWithInput
    (test := fun (p : MinMaxInstance × ℕ) (code : ℕ) =>
      fptPathISCheckGuess p.1.graph (min p.1.graph.numVertices p.1.numAgents)
        (min p.1.graph.numVertices p.1.threshold)
        (computePathISModularPartition p.1.graph)
        (capTwoPow p.2 (min p.1.graph.numVertices p.1.numAgents)) code)
    (range.comp hbud) hchk_code
  have hcomb := (bool_not.comp hdag).ite (const false)
    (hk0.ite (const true) (hkn.ite hnd hsearch))
  have heq : (fun p : MinMaxInstance × ℕ =>
      if !(p.1.graph.isDAGBool) then false
      else if p.1.numAgents == 0 then true
      else if decide (p.1.graph.numVertices < p.1.numAgents) then
        decide (p.1.graph.numVertices ≤ p.1.threshold)
      else (List.range p.2).any fun code =>
        fptPathISCheckGuess p.1.graph (min p.1.graph.numVertices p.1.numAgents)
          (min p.1.graph.numVertices p.1.threshold)
          (computePathISModularPartition p.1.graph)
          (capTwoPow p.2 (min p.1.graph.numVertices p.1.numAgents)) code) = fptPathISDecider := by
    funext ⟨inst, budget⟩
    rw [fptPathISDecider_eq]
    dsimp only
    by_cases h1 : (!inst.graph.isDAGBool) = true <;> simp [h1]
  dsimp only [Function.comp_apply] at hcomb
  rwa [heq] at hcomb

/-- `pathISParam` is computable in polynomial time in unary. -/
theorem computableInPolyTime_pathISParam :
    ComputableInPolyTime pathISParam encMinMax encUnary := by
  have hG : ComputableInPolyTime (fun inst : MinMaxInstance => inst.graph)
      encMinMax encDigraphRep := by fun_prop
  have hn_u : ComputableInPolyTime (fun inst : MinMaxInstance => inst.graph.numVertices)
      encMinMax encUnary := by fun_prop
  have hk_b : ComputableInPolyTime (fun inst : MinMaxInstance => inst.numAgents)
      encMinMax encNat := by fun_prop
  have hdag := computableInPolyTime_isDAGBool.comp hG
  have hk_u := binary_min_unary' hn_u hk_b
  have hd_u := (length_list (encPair encBool (encList encUnary))).comp
    (computableInPolyTime_computePathISModularPartition.comp hG)
  exact hdag.ite (unary_add' hk_u hd_u) (const 0)

/-! ### Tower-Height Bounds and Theorem 10 (`thm:nd`) -/

private theorem cube_le_tower_two (m : ℕ) : m * (m * m) ≤ tower 2 m := by
  have h3m : ∀ n ≥ 4, 3 * n ≤ 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h4 : n ≥ 4
      · have := ih h4
        rw [pow_succ]; omega
      · have hn3 : n = 3 := by omega
        subst hn3; decide
  by_cases h4 : m ≥ 4
  · have h1 : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
    have hpow3 : m * (m * m) ≤ 2 ^ (3 * m) := by
      calc m * (m * m) ≤ 2 ^ m * (2 ^ m * 2 ^ m) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1)
        _ = 2 ^ (3 * m) := by rw [← pow_add, ← pow_add]; congr 1; omega
    rw [tower_succ, tower_succ, tower_zero]
    exact le_trans hpow3 (Nat.pow_le_pow_right (by omega) (h3m m h4))
  · interval_cases m <;> simp [tower_succ, tower_zero]

private theorem guess_bound_le_tower_three (k d : ℕ) :
    (k + 1) ^ (k * d) ≤ tower 3 (k + d) ∧ 2 ^ k ≤ tower 3 (k + d) := by
  set m := k + d
  have h1 : k + 1 ≤ 2 ^ m :=
    le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (Nat.le_add_right k d))
  have hkd : k * d ≤ m * m := Nat.mul_le_mul (Nat.le_add_right k d) (Nat.le_add_left d k)
  have hguess : (k + 1) ^ (k * d) ≤ tower 3 m := by
    calc (k + 1) ^ (k * d)
        ≤ (2 ^ m) ^ (k * d) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (m * (k * d)) := (pow_mul 2 m (k * d)).symm
      _ ≤ 2 ^ (m * (m * m)) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left m hkd)
      _ ≤ 2 ^ tower 2 m := Nat.pow_le_pow_right (by omega) (cube_le_tower_two m)
      _ = tower 3 m := (tower_succ 2 m).symm
  have hpow : 2 ^ k ≤ tower 3 m := by
    have hle1 : k ≤ m := Nat.le_add_right k d
    have hle2 : m ≤ tower 1 m := by
      rw [tower_succ, tower_zero]; exact Nat.le_of_lt Nat.lt_two_pow_self
    have hle3 : tower 1 m ≤ tower 2 m := by
      rw [tower_succ 1 m]; exact Nat.le_of_lt Nat.lt_two_pow_self
    rw [tower_succ 2 m]
    exact Nat.pow_le_pow_right (by omega) (hle1.trans (hle2.trans hle3))
  exact ⟨hguess, hpow⟩

/-- **Theorem 10 (`thm:nd`)**: `CG Min-Max Dissatisfaction` is fixed-parameter tractable with
respect to `k + d`, where `k` is the number of agents and `d` is the minimum number of path modules
and independent set modules partitioning `V(G)`. -/
theorem minMaxProblem_mem_FPT_agents_add_pathISModules :
    MinMaxProblem ∈ FPT encMinMax
      (fun inst => inst.numAgents + minPathISModuleCount inst.graph.toDigraph) := by
  refine mem_FPT_of_tower_pad 3 computableInPolyTime_fptPathISDecider
    computableInPolyTime_pathISParam ?_ ?_
  · intro inst
    rw [pathISParam_eq]
    split_ifs with hdag
    · have hDAG := (inst.graph.isDAGBool_eq_true_iff).mp hdag
      rw [(computePathISModularPartition_spec inst.graph hDAG).2.2.2]
      exact Nat.add_le_add_right (min_le_right _ _) _
    · exact Nat.zero_le _
  · intro inst
    refine mem_minMaxProblem_iff_fptPathISDecider inst (tower 3 (pathISParam inst)) ?_ ?_
    · intro hdag _ hk_le
      have hpar : pathISParam inst =
          inst.numAgents + (computePathISModularPartition inst.graph).length := by
        simp [pathISParam_eq, hdag, min_eq_right hk_le]
      rw [hpar]
      exact (guess_bound_le_tower_three _ _).1
    · intro hdag _ hk_le
      have hpar : pathISParam inst =
          inst.numAgents + (computePathISModularPartition inst.graph).length := by
        simp [pathISParam_eq, hdag, min_eq_right hk_le]
      rw [hpar]
      exact (guess_bound_le_tower_three _ _).2

end

end Papers.arxiv_2312_01804
