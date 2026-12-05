module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08505.ArborescenceApprox
public import Papers.arxiv_2307_08505.PolyTimeHelpers

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Directed Tree Burning Algorithms (`arXiv:2307.08505`, Theorems 2, 3, and 4)

Certifies `Turing.MultiTapeTM.ComputableInPolyTime` on `Cslib.Complexity.DigraphInstance`
(`Cslib.Complexity.encDigraph` → `encList encUnary`) for:

* **Theorem 2** (`exists_polyTime_polytree_approx_3`, `main.tex:556`): polynomial-time
  `3`-approximation (`≤ 3 * b(T) - 1`) for graph burning on polytrees.
* **Theorem 3** (`exists_polyTime_arborescence_approx_2`, `main.tex:566`): polynomial-time
  `2`-approximation (`≤ 2 * b(T) - 1`) for graph burning on single-rooted directed trees.
* **Theorem 4** (`exists_polyTime_arborescence_approx_1905`, `main.tex:873-876`): polynomial-time
  `1.905`-approximation (`≤ (381 * b(T)) / 200 ≤ 1.905 * b(T)`) for graph burning on single-rooted
  directed trees.

Also provides concrete non-degenerate joint-hypothesis witnesses (`witness_nontrivial_polytree`,
`witness_nontrivial_arborescence`).
-/

public section

namespace Papers.arxiv_2307_08505

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Adjacency matching for `digraphInstanceToAdj` -/

lemma matchesDigraphAdj_digraphInstanceToAdj (G : DigraphInstance) :
    MatchesDigraphAdj (digraphInstanceToAdj G) (digraphOfInstance G) :=
  ⟨digraphInstanceToAdj_length G, fun u v ↦ by
    rw [digraphAdjGet_eq, digraphOfInstance_adj]
    exact digraphInstanceToAdj_getD G u v⟩

/-! ### Polynomial-time certificates for Algorithms 2 & 3 (Theorems 2 & 3) -/

section PolyTimePolytree

private theorem computableInPolyTime_digraphAdjGet' {γ : Type} {encIn : γ ↪ List Bool}
    {adj : γ → List (List Bool)} {u v : γ → ℕ}
    (hadj : ComputableInPolyTime adj encIn encBoolMatrix)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x ↦ digraphAdjGet (adj x) (u x) (v x)) encIn encBool :=
  (listGetDWithInput (listGetDWithInput hadj hu []) hv false).of_enc_eq fun x ↦
    congrArg _ (digraphAdjGet_eq (adj x) (u x) (v x)).symm

private theorem computableInPolyTime_digraphInDeg' {γ : Type} {encIn : γ ↪ List Bool}
    {adj : γ → List (List Bool)} {act : γ → List Bool} {v : γ → ℕ}
    (hadj : ComputableInPolyTime adj encIn encBoolMatrix)
    (hact : ComputableInPolyTime act encIn (encList encBool))
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x ↦ digraphInDeg (adj x) (act x) (v x)) encIn encUnary := by
  have hfilt := filterWithInput
    (test := fun (x : γ) (u : ℕ) ↦ (act x).getD u false && digraphAdjGet (adj x) u (v x))
    (range.comp ((length_list (encList encBool)).comp hadj))
    (bool_and'
      (listGetDWithInput (hact.comp (fst _ _)) (snd _ _) false)
      (computableInPolyTime_digraphAdjGet' (hadj.comp (fst _ _)) (snd _ _) (hv.comp (fst _ _))))
  exact ((length_list encUnary).comp hfilt).of_enc_eq fun x ↦
    congrArg _ (digraphInDeg_eq (adj x) (act x) (v x)).symm

private theorem computableInPolyTime_digraphOutDeg' {γ : Type} {encIn : γ ↪ List Bool}
    {adj : γ → List (List Bool)} {act : γ → List Bool} {v : γ → ℕ}
    (hadj : ComputableInPolyTime adj encIn encBoolMatrix)
    (hact : ComputableInPolyTime act encIn (encList encBool))
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x ↦ digraphOutDeg (adj x) (act x) (v x)) encIn encUnary := by
  have hfilt := filterWithInput
    (test := fun (x : γ) (u : ℕ) ↦ (act x).getD u false && digraphAdjGet (adj x) (v x) u)
    (range.comp ((length_list (encList encBool)).comp hadj))
    (bool_and'
      (listGetDWithInput (hact.comp (fst _ _)) (snd _ _) false)
      (computableInPolyTime_digraphAdjGet' (hadj.comp (fst _ _)) (hv.comp (fst _ _)) (snd _ _)))
  exact ((length_list encUnary).comp hfilt).of_enc_eq fun x ↦
    congrArg _ (digraphOutDeg_eq (adj x) (act x) (v x)).symm

private theorem computableInPolyTime_cutLayerStep :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool ↦ cutLayerStep p.1 p.2)
      (encPair encBoolMatrix (encList encBool)) (encList encBool) := by
  let E := encPair encBoolMatrix (encList encBool)
  let Q := encPair E encUnary
  have hadj : ComputableInPolyTime (fun q : (List (List Bool) × List Bool) × ℕ ↦ q.1.1)
      Q encBoolMatrix := (fst encBoolMatrix _).comp (fst _ _)
  have hact : ComputableInPolyTime (fun q : (List (List Bool) × List Bool) × ℕ ↦ q.1.2)
      Q (encList encBool) := (snd encBoolMatrix _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun q : (List (List Bool) × List Bool) × ℕ ↦ q.2) Q encUnary :=
    snd _ _
  have hbody := bool_and' (listGetDWithInput hact hv false)
    (bool_not.comp (bool_and'
      (unary_beq (computableInPolyTime_digraphInDeg' hadj hact hv) (const 1))
      (unary_beq (computableInPolyTime_digraphOutDeg' hadj hact hv) (const 0))))
  exact (mapWithInput
    (f := fun (p : List (List Bool) × List Bool) (v : ℕ) ↦
      p.2.getD v false && !(digraphInDeg p.1 p.2 v == 1 && digraphOutDeg p.1 p.2 v == 0))
    (range.comp ((length_list (encList encBool)).comp (fst _ _))) hbody).of_enc_eq fun p ↦
    congrArg _ (cutLayerStep_eq p.1 p.2).symm

private lemma bCuttingList_length_le (adj : List (List Bool)) (act : List Bool) :
    ∀ (l : List ℕ), (l.foldl (fun a _ ↦ cutLayerStep adj a) act).length ≤
      max act.length adj.length
  | [] => le_max_left _ _
  | _ :: xs => by
    simp only [List.foldl_cons]
    have hstep : (cutLayerStep adj act).length = adj.length := cutLayerStep_length adj act
    exact (bCuttingList_length_le adj (cutLayerStep adj act) xs).trans (by rw [hstep]; omega)

private theorem computableInPolyTime_bCuttingList :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List Bool) × ℕ ↦ bCuttingList p.1.1 p.1.2 p.2)
      (encPair (encPair encBoolMatrix (encList encBool)) encUnary) (encList encBool) := by
  let E := encPair (encPair encBoolMatrix (encList encBool)) encUnary
  have hpar : ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × ℕ ↦ p.1.1)
      E encBoolMatrix := (fst encBoolMatrix _).comp (fst _ _)
  have hlist : ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × ℕ ↦ List.range p.2)
      E (encList encUnary) := range.comp (snd _ _)
  have hinit : ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × ℕ ↦ p.1.2)
      E (encList encBool) := (snd encBoolMatrix _).comp (fst _ _)
  have hstep : ComputableInPolyTime
      (fun q : (List (List Bool) × List Bool) × ℕ ↦ cutLayerStep q.1.1 q.1.2)
      (encPair (encPair encBoolMatrix (encList encBool)) encUnary) (encList encBool) :=
    computableInPolyTime_cutLayerStep.comp (fst _ _)
  have hB : PolyBounded (fun p : (List (List Bool) × List Bool) × ℕ ↦ (E p).length)
      (fun p ↦ 3 * (E p).length) :=
    PolyBounded.of_forall_le 3 1 fun p ↦ by simp only [pow_one]; omega
  have hfold : ComputableInPolyTime
      (fun p : (List (List Bool) × List Bool) × ℕ ↦
        (List.range p.2).foldl (fun a _ ↦ cutLayerStep p.1.1 a) p.1.2) E (encList encBool) := by
    refine foldlWith (encA := encUnary) (encB := encList encBool) (encL := encList encUnary)
      (encP := encBoolMatrix) (step := fun adj a _ ↦ cutLayerStep adj a)
      hpar hlist hinit hstep hB fun p i _ ↦ ?_
    have hlen := bCuttingList_length_le p.1.1 p.1.2 ((List.range p.2).take i)
    have hcode := length_encList_bool_le
      (((List.range p.2).take i).foldl (fun a _ ↦ cutLayerStep p.1.1 a) p.1.2)
    have h1 : p.1.1.length ≤ (E p).length := by
      have ha := list_length_le_encBoolMatrix p.1.1
      simp only [E, length_encPair]; omega
    have h2 : p.1.2.length ≤ (E p).length := by
      have hb := SizedListEncoding.length_le (encA := encBool) (encL := encList encBool) p.1.2
      simp only [E, length_encPair]; omega
    omega
  exact hfold.of_enc_eq fun p ↦ congrArg _ (bCuttingList_eq p.1.1 p.1.2 p.2).symm

private theorem computableInPolyTime_outStepMask :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List Bool) × List Bool ↦ outStepMask p.1.1 p.1.2 p.2)
      (encPair (encPair encBoolMatrix (encList encBool)) (encList encBool)) (encList encBool) := by
  let E := encPair (encPair encBoolMatrix (encList encBool)) (encList encBool)
  have hadj : ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × List Bool ↦ p.1.1)
      E encBoolMatrix := (fst encBoolMatrix _).comp (fst _ _)
  let Q := encPair E encUnary
  have hadjQ : ComputableInPolyTime (fun q : ((List (List Bool) × List Bool) × List Bool) × ℕ ↦
      q.1.1.1) Q encBoolMatrix := hadj.comp (fst _ _)
  have hactQ : ComputableInPolyTime (fun q : ((List (List Bool) × List Bool) × List Bool) × ℕ ↦
      q.1.1.2) Q (encList encBool) := ((snd encBoolMatrix _).comp (fst _ _)).comp (fst _ _)
  have hmaskQ : ComputableInPolyTime (fun q : ((List (List Bool) × List Bool) × List Bool) × ℕ ↦
      q.1.2) Q (encList encBool) := (snd _ _).comp (fst _ _)
  have hvQ : ComputableInPolyTime (fun q : ((List (List Bool) × List Bool) × List Bool) × ℕ ↦ q.2)
      Q encUnary := snd _ _
  have hany : ComputableInPolyTime
      (fun q : ((List (List Bool) × List Bool) × List Bool) × ℕ ↦
        (List.range q.1.1.1.length).any fun u ↦
          q.1.2.getD u false && digraphAdjGet q.1.1.1 u q.2) Q encBool :=
    anyWithInput (range.comp ((length_list (encList encBool)).comp hadjQ)) <|
      bool_and' (listGetDWithInput (hmaskQ.comp (fst _ _)) (snd _ _) false)
        (computableInPolyTime_digraphAdjGet' (hadjQ.comp (fst _ _)) (snd _ _)
          (hvQ.comp (fst _ _)))
  have hbody := bool_or.comp ((listGetDWithInput hmaskQ hvQ false).prod
    (bool_and' (listGetDWithInput hactQ hvQ false) hany))
  exact (mapWithInput
    (f := fun (p : (List (List Bool) × List Bool) × List Bool) (v : ℕ) ↦
      p.2.getD v false ||
        (p.1.2.getD v false &&
          (List.range p.1.1.length).any fun u ↦ p.2.getD u false && digraphAdjGet p.1.1 u v))
    (range.comp ((length_list (encList encBool)).comp hadj)) hbody).of_enc_eq fun p ↦
    congrArg _ (outStepMask_eq p.1.1 p.1.2 p.2).symm

private lemma outBallMask_fold_length (adj : List (List Bool)) (act : List Bool) :
    ∀ (l : List ℕ) (m : List Bool), m.length = adj.length →
      (l.foldl (fun cur _ ↦ outStepMask adj act cur) m).length = adj.length
  | [], _, hm => hm
  | _ :: xs, m, _ =>
    outBallMask_fold_length adj act xs (outStepMask adj act m) (outStepMask_length adj act m)

private theorem computableInPolyTime_outBallMask :
    ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦ outBallMask p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encBoolMatrix (encList encBool)) encUnary) encUnary)
      (encList encBool) := by
  let E := encPair (encPair (encPair encBoolMatrix (encList encBool)) encUnary) encUnary
  have hpar : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦ p.1.1)
      E (encPair encBoolMatrix (encList encBool)) := (fst _ encUnary).comp (fst _ _)
  have hlist : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦ List.range p.2)
      E (encList encUnary) := range.comp (snd _ _)
  have hadj : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦ p.1.1.1) E encBoolMatrix :=
    (fst encBoolMatrix _).comp hpar
  have hv : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦ p.1.2) E encUnary :=
    (snd _ encUnary).comp (fst _ _)
  have hinit : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦
        (List.replicate p.1.1.1.length false).set p.1.2 true) E (encList encBool) :=
    computableInPolyTime_listSetWithInput false
      (computableInPolyTime_listReplicateConst false ((length_list (encList encBool)).comp hadj))
      hv (const true)
  have hstep : ComputableInPolyTime
      (fun q : ((List (List Bool) × List Bool) × List Bool) × ℕ ↦
        outStepMask q.1.1.1 q.1.1.2 q.1.2)
      (encPair (encPair (encPair encBoolMatrix (encList encBool)) (encList encBool)) encUnary)
      (encList encBool) :=
    computableInPolyTime_outStepMask.comp (fst _ _)
  have hB : PolyBounded (fun p : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦ (E p).length)
      (fun p ↦ 3 * (E p).length) :=
    PolyBounded.of_forall_le 3 1 fun p ↦ by simp only [pow_one]; omega
  have hfold : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦
        (List.range p.2).foldl (fun m _ ↦ outStepMask p.1.1.1 p.1.1.2 m)
          ((List.replicate p.1.1.1.length false).set p.1.2 true)) E (encList encBool) := by
    refine foldlWith (encA := encUnary) (encB := encList encBool) (encL := encList encUnary)
      (encP := encPair encBoolMatrix (encList encBool))
      (step := fun pa m _ ↦ outStepMask pa.1 pa.2 m)
      hpar hlist hinit hstep hB fun p i _ ↦ ?_
    have hlen := outBallMask_fold_length p.1.1.1 p.1.1.2 ((List.range p.2).take i)
      ((List.replicate p.1.1.1.length false).set p.1.2 true) (by simp)
    have hcode := length_encList_bool_le
      (((List.range p.2).take i).foldl (fun cur _ ↦ outStepMask p.1.1.1 p.1.1.2 cur)
        ((List.replicate p.1.1.1.length false).set p.1.2 true))
    have h1 : p.1.1.1.length ≤ (E p).length := by
      have ha := list_length_le_encBoolMatrix p.1.1.1
      simp only [E, length_encPair]; omega
    omega
  exact hfold.of_enc_eq fun p ↦ congrArg _ (outBallMask_eq p.1.1.1 p.1.1.2 p.1.2 p.2).symm

private theorem computableInPolyTime_diffMask' {γ : Type} {encIn : γ ↪ List Bool}
    {act rem : γ → List Bool}
    (hact : ComputableInPolyTime act encIn (encList encBool))
    (hrem : ComputableInPolyTime rem encIn (encList encBool)) :
    ComputableInPolyTime (fun x ↦ diffMask (act x) (rem x)) encIn (encList encBool) :=
  (mapWithInput (f := fun (x : γ) (v : ℕ) ↦ (act x).getD v false && !((rem x).getD v false))
    (range.comp ((length_list encBool).comp hact))
    (bool_and'
      (listGetDWithInput (hact.comp (fst _ _)) (snd _ _) false)
      (bool_not.comp (listGetDWithInput (hrem.comp (fst _ _)) (snd _ _) false)))).of_enc_eq
    fun x ↦ congrArg _ (diffMask_eq (act x) (rem x)).symm

/-- Encoding of the Algorithm 3 state `(act, bs, bs')`. -/
private abbrev encExtractState : List Bool × List ℕ × List ℕ ↪ List Bool :=
  encPair (encList encBool) (encPair (encList encUnary) (encList encUnary))

private def extractCenterSome (adj : List (List Bool)) (b : ℕ)
    (st : List Bool × List ℕ × List ℕ) (act' : List Bool) (v : ℕ) :
    List Bool × List ℕ × List ℕ :=
  let rem := outBallMask adj st.1 v (b - 1)
  let actNext := diffMask st.1 rem
  if digraphInDeg adj act' v ≤ 1 then
    (actNext, st.2.1 ++ [v], st.2.2)
  else
    (actNext, st.2.1, st.2.2 ++ [v])

private abbrev encExtractWithAct :
    ((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool ↪ List Bool :=
  encPair (encPair (encPair encBoolMatrix encUnary) encExtractState) (encList encBool)

private def extractCenterWithAct (adj : List (List Bool)) (b : ℕ)
    (st : List Bool × List ℕ × List ℕ) (act' : List Bool) : List Bool × List ℕ × List ℕ :=
  ((List.range adj.length).find? fun v ↦
      act'.getD v false && digraphOutDeg adj act' v == 0).elim st
    fun v ↦ extractCenterSome adj b st act' v

private lemma extractCenterStep_eq_withAct (adj : List (List Bool)) (b : ℕ)
    (st : List Bool × List ℕ × List ℕ) :
    extractCenterStep adj b st =
      extractCenterWithAct adj b st (bCuttingList adj st.1 (b - 1)) := by
  rw [extractCenterStep_eq]
  unfold extractCenterWithAct
  dsimp only
  generalize bCuttingList adj st.1 (b - 1) = act'
  cases (List.range adj.length).find? fun v ↦
      act'.getD v false && digraphOutDeg adj act' v == 0 with
  | none => rfl
  | some v => unfold extractCenterSome; rfl

private theorem computableInPolyTime_extractCenterSome :
    ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        extractCenterSome q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair encExtractWithAct encUnary) encExtractState := by
  let E := encExtractWithAct
  have h1 : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        q.1.1) (encPair E encUnary) (encPair (encPair encBoolMatrix encUnary) encExtractState) :=
    (fst _ _).comp (fst E encUnary)
  have hadj_q : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        q.1.1.1.1) (encPair E encUnary) encBoolMatrix :=
    (fst encBoolMatrix encUnary).comp ((fst _ _).comp h1)
  have hb_q : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        q.1.1.1.2) (encPair E encUnary) encUnary :=
    (snd encBoolMatrix encUnary).comp ((fst _ _).comp h1)
  have hst_q : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        q.1.1.2) (encPair E encUnary) encExtractState :=
    (snd _ _).comp h1
  have hact_q : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        q.1.1.2.1) (encPair E encUnary) (encList encBool) :=
    (fst (encList encBool) _).comp hst_q
  have hbs_q : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        q.1.1.2.2.1) (encPair E encUnary) (encList encUnary) :=
    (fst (encList encUnary) _).comp ((snd (encList encBool) _).comp hst_q)
  have hbs'_q : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        q.1.1.2.2.2) (encPair E encUnary) (encList encUnary) :=
    (snd (encList encUnary) _).comp ((snd (encList encBool) _).comp hst_q)
  have hact'_q : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        q.1.2) (encPair E encUnary) (encList encBool) :=
    (snd _ _).comp (fst E encUnary)
  have hbm1_q : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        q.1.1.1.2 - 1) (encPair E encUnary) encUnary :=
    unary_sub.comp (hb_q.prod (const 1))
  have hrem : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        outBallMask q.1.1.1.1 q.1.1.2.1 q.2 (q.1.1.1.2 - 1))
      (encPair E encUnary) (encList encBool) :=
    (computableInPolyTime_outBallMask.comp
      (((hadj_q.prod hact_q).prod (snd E encUnary)).prod hbm1_q)).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  have hactNext := computableInPolyTime_diffMask' hact_q hrem
  have hindeg := computableInPolyTime_digraphInDeg' hadj_q hact'_q (snd E encUnary)
  have hcond : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        decide (digraphInDeg q.1.1.1.1 q.1.2 q.2 ≤ 1))
      (encPair E encUnary) encBool :=
    (unary_le.comp (hindeg.prod (const 1))).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  have hsing : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦ [q.2])
      (encPair E encUnary) (encList encUnary) :=
    (cons encUnary).comp ((snd E encUnary).prod (const []))
  have hbs1 : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        q.1.1.2.2.1 ++ [q.2]) (encPair E encUnary) (encList encUnary) :=
    (listAppend encUnary).comp (hbs_q.prod hsing)
  have hbs2 : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        q.1.1.2.2.2 ++ [q.2]) (encPair E encUnary) (encList encUnary) :=
    (listAppend encUnary).comp (hbs'_q.prod hsing)
  exact (ite_decide hcond
    (hactNext.prod (hbs1.prod hbs'_q))
    (hactNext.prod (hbs_q.prod hbs2))).of_enc_eq fun _ ↦
    congrArg _ (by unfold extractCenterSome; rfl)

private theorem computableInPolyTime_extractCenterFind :
    ComputableInPolyTime
      (fun p : ((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool ↦
        (List.range p.1.1.1.length).find? fun v ↦
          p.2.getD v false && digraphOutDeg p.1.1.1 p.2 v == 0)
      encExtractWithAct (encOption encUnary) := by
  let E := encExtractWithAct
  have hadj : ComputableInPolyTime
      (fun p : ((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool ↦ p.1.1.1)
      E encBoolMatrix := (fst encBoolMatrix encUnary).comp ((fst _ _).comp (fst _ _))
  have hact' : ComputableInPolyTime
      (fun p : ((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool ↦ p.2)
      E (encList encBool) := snd _ _
  have hadj_q : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        q.1.1.1.1) (encPair E encUnary) encBoolMatrix := hadj.comp (fst E encUnary)
  have hact'_q : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        q.1.2) (encPair E encUnary) (encList encBool) := hact'.comp (fst E encUnary)
  have hrange : ComputableInPolyTime
      (fun p : ((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool ↦
        List.range p.1.1.1.length) E (encList encUnary) :=
    range.comp ((length_list (encList encBool)).comp hadj)
  have hpred : ComputableInPolyTime
      (fun q : (((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool) × ℕ ↦
        q.1.2.getD q.2 false && digraphOutDeg q.1.1.1.1 q.1.2 q.2 == 0)
      (encPair E encUnary) encBool :=
    (bool_and'
      (listGetDWithInput hact'_q (snd E encUnary) false)
      (unary_beq (computableInPolyTime_digraphOutDeg' hadj_q hact'_q (snd E encUnary))
        (const 0))).of_enc_eq fun _ ↦ congrArg _ (by dsimp only [Function.comp_apply])
  exact findWithInput
    (test := fun (p : ((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool)
        (v : ℕ) ↦ p.2.getD v false && digraphOutDeg p.1.1.1 p.2 v == 0)
    hrange hpred

private theorem computableInPolyTime_extractCenterWithAct :
    ComputableInPolyTime
      (fun p : ((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool ↦
        extractCenterWithAct p.1.1.1 p.1.1.2 p.1.2 p.2)
      encExtractWithAct encExtractState := by
  have hst : ComputableInPolyTime
      (fun p : ((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool ↦ p.1.2)
      encExtractWithAct encExtractState := (snd _ _).comp (fst _ _)
  exact optionElimWithInput
    (body := fun (p : ((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × List Bool)
        (v : ℕ) ↦ extractCenterSome p.1.1.1 p.1.1.2 p.1.2 p.2 v)
    computableInPolyTime_extractCenterFind hst computableInPolyTime_extractCenterSome

private theorem computableInPolyTime_extractCenterStep :
    ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ) ↦
        extractCenterStep p.1.1 p.1.2 p.2)
      (encPair (encPair encBoolMatrix encUnary) encExtractState) encExtractState := by
  let E := encPair (encPair encBoolMatrix encUnary) encExtractState
  have hadj : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ) ↦ p.1.1)
      E encBoolMatrix := (fst encBoolMatrix encUnary).comp (fst _ _)
  have hb : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ) ↦ p.1.2)
      E encUnary := (snd encBoolMatrix encUnary).comp (fst _ _)
  have hact : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ) ↦ p.2.1)
      E (encList encBool) := (fst (encList encBool) _).comp (snd _ _)
  have hbm1 : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ) ↦ p.1.2 - 1)
      E encUnary := unary_sub.comp (hb.prod (const 1))
  have hact' : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ) ↦
        bCuttingList p.1.1 p.2.1 (p.1.2 - 1)) E (encList encBool) :=
    (computableInPolyTime_bCuttingList.comp ((hadj.prod hact).prod hbm1)).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  exact (computableInPolyTime_extractCenterWithAct.comp
    ((id' (encIn := E)).prod hact')).of_enc_eq fun p ↦ congrArg _ (by
      dsimp only [Function.comp_apply, id_eq]
      exact extractCenterStep_eq_withAct p.1.1 p.1.2 p.2)

private lemma extractCenterStep_bounds (adj : List (List Bool)) (b : ℕ)
    (st : List Bool × List ℕ × List ℕ)
    (h1 : st.1.length = adj.length)
    (h2 : ∀ x ∈ st.2.1, x < adj.length)
    (h3 : ∀ x ∈ st.2.2, x < adj.length) :
    let st' := extractCenterStep adj b st
    st'.1.length = adj.length ∧
    st'.2.1.length + st'.2.2.length ≤ st.2.1.length + st.2.2.length + 1 ∧
    (∀ x ∈ st'.2.1, x < adj.length) ∧
    (∀ x ∈ st'.2.2, x < adj.length) := by
  rw [extractCenterStep_eq]
  dsimp only
  cases hfind : (List.range adj.length).find? _ with
  | none =>
    dsimp only
    exact ⟨h1, by omega, h2, h3⟩
  | some v =>
    dsimp only
    have hv : v < adj.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    split_ifs
    · refine ⟨by simp [diffMask_length, h1], by simp; omega, fun x hx ↦ ?_, h3⟩
      rcases List.mem_append.mp hx with h | h
      · exact h2 x h
      · exact List.mem_singleton.mp h ▸ hv
    · refine ⟨by simp [diffMask_length, h1], by simp; omega, h2, fun x hx ↦ ?_⟩
      rcases List.mem_append.mp hx with h | h
      · exact h3 x h
      · exact List.mem_singleton.mp h ▸ hv

private lemma extractCenterStep_fold_bounds (adj : List (List Bool)) (b : ℕ) :
    ∀ (l : List ℕ) (st : List Bool × List ℕ × List ℕ),
      st.1.length = adj.length →
      (∀ x ∈ st.2.1, x < adj.length) →
      (∀ x ∈ st.2.2, x < adj.length) →
      let st' := l.foldl (fun s _ ↦ extractCenterStep adj b s) st
      st'.1.length = adj.length ∧
      st'.2.1.length + st'.2.2.length ≤ st.2.1.length + st.2.2.length + l.length ∧
      (∀ x ∈ st'.2.1, x < adj.length) ∧
      (∀ x ∈ st'.2.2, x < adj.length)
  | [], st, h1, h2, h3 => ⟨h1, by simp, h2, h3⟩
  | _ :: xs, st, h1, h2, h3 => by
    simp only [List.foldl_cons]
    obtain ⟨ha, hb, hc, hd⟩ := extractCenterStep_bounds adj b st h1 h2 h3
    obtain ⟨ha', hb', hc', hd'⟩ :=
      extractCenterStep_fold_bounds adj b xs (extractCenterStep adj b st) ha hc hd
    exact ⟨ha', by simp only [List.length_cons]; omega, hc', hd'⟩

private theorem computableInPolyTime_getCentersPolytreeList :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ getCentersPolytreeList p.1 p.2)
      (encPair encBoolMatrix encUnary) (encPair (encList encUnary) (encList encUnary)) := by
  let E := encPair encBoolMatrix encUnary
  have hadj : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.1) E encBoolMatrix :=
    fst encBoolMatrix encUnary
  have hlist : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ List.range p.1.length)
      E (encList encUnary) :=
    range.comp ((length_list (encList encBool)).comp hadj)
  have hinit : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦ (List.replicate p.1.length true, ([] : List ℕ),
        ([] : List ℕ)))
      E encExtractState :=
    (computableInPolyTime_listReplicateConst true
      ((length_list (encList encBool)).comp hadj)).prod ((const []).prod (const []))
  have hstep : ComputableInPolyTime
      (fun q : ((List (List Bool) × ℕ) × (List Bool × List ℕ × List ℕ)) × ℕ ↦
        extractCenterStep q.1.1.1 q.1.1.2 q.1.2)
      (encPair (encPair E encExtractState) encUnary) encExtractState :=
    computableInPolyTime_extractCenterStep.comp (fst _ _)
  have hB : PolyBounded (fun p : List (List Bool) × ℕ ↦ (E p).length)
      (fun p ↦ 12 * ((E p).length + 1) ^ 2) :=
    PolyBounded.of_forall_le 12 2 fun _ ↦ le_rfl
  have hfold : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        (List.range p.1.length).foldl (fun st _ ↦ extractCenterStep p.1 p.2 st)
          (List.replicate p.1.length true, [], []))
      E encExtractState := by
    refine foldlWith (encA := encUnary) (encB := encExtractState) (encL := encList encUnary)
      (encP := E) (step := fun par st _ ↦ extractCenterStep par.1 par.2 st)
      id' hlist hinit hstep hB fun p i _ ↦ ?_
    obtain ⟨h1, h2, h3, h4⟩ := extractCenterStep_fold_bounds p.1 p.2
      ((List.range p.1.length).take i) (List.replicate p.1.length true, [], [])
      (by simp) (by simp) (by simp)
    set st := ((List.range p.1.length).take i).foldl (fun s _ ↦ extractCenterStep p.1 p.2 s)
      (List.replicate p.1.length true, [], [])
    have hn : p.1.length ≤ (E p).length := by
      have := list_length_le_encBoolMatrix p.1
      simp only [E, length_encPair]; omega
    have htake : ((List.range p.1.length).take i).length ≤ p.1.length := by simp
    have hs1 : (encList encBool st.1).length ≤ 3 * p.1.length := by
      have := length_encList_bool_le st.1; omega
    have hs2 : (encList encUnary st.2.1).length ≤ st.2.1.length * (2 * p.1.length + 1) :=
      length_encList_unary_le st.2.1 fun x hx ↦ Nat.le_of_lt (h3 x hx)
    have hs3 : (encList encUnary st.2.2).length ≤ st.2.2.length * (2 * p.1.length + 1) :=
      length_encList_unary_le st.2.2 fun x hx ↦ Nat.le_of_lt (h4 x hx)
    simp only [encExtractState, length_encPair]
    simp only [List.length_nil, zero_add] at h2
    have hsum : st.2.1.length + st.2.2.length ≤ (E p).length := by omega
    nlinarith
  exact hfold.snd'.of_enc_eq fun p ↦ congrArg _ (getCentersPolytreeList_eq p.1 p.2).symm

private theorem computableInPolyTime_polytreeBurnApproxList :
    ComputableInPolyTime polytreeBurnApproxList encBoolMatrix (encList encUnary) := by
  have hrange : ComputableInPolyTime (fun adj : List (List Bool) ↦ List.range adj.length)
      encBoolMatrix (encList encUnary) :=
    range.comp (length_list (encList encBool))
  have hbody : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        let b := p.2 + 1
        let res := getCentersPolytreeList p.1 b
        if res.1.length ≤ b && res.2.length ≤ b then
          some (res.1 ++ res.2 ++ List.replicate (b - 1) 0)
        else none)
      (encPair encBoolMatrix encUnary) (encOption (encList encUnary)) := by
    have hb : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.2 + 1)
        (encPair encBoolMatrix encUnary) encUnary :=
      unary_add.comp ((snd encBoolMatrix encUnary).prod (const 1))
    have hres := computableInPolyTime_getCentersPolytreeList.comp ((fst _ _).prod hb)
    have hcond : ComputableInPolyTime
        (fun p : List (List Bool) × ℕ ↦
          decide ((getCentersPolytreeList p.1 (p.2 + 1)).1.length ≤ p.2 + 1) &&
          decide ((getCentersPolytreeList p.1 (p.2 + 1)).2.length ≤ p.2 + 1))
        (encPair encBoolMatrix encUnary) encBool :=
      bool_and'
        (unary_le.comp (((length_list encUnary).comp hres.fst').prod hb))
        (unary_le.comp (((length_list encUnary).comp hres.snd').prod hb))
    have hrep : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ List.replicate (p.2 + 1 - 1) 0)
        (encPair encBoolMatrix encUnary) (encList encUnary) :=
      computableInPolyTime_listReplicateConst 0 (unary_sub.comp (hb.prod (const 1)))
    have hseq : ComputableInPolyTime
        (fun p : List (List Bool) × ℕ ↦
          (getCentersPolytreeList p.1 (p.2 + 1)).1 ++ (getCentersPolytreeList p.1 (p.2 + 1)).2 ++
            List.replicate (p.2 + 1 - 1) 0)
        (encPair encBoolMatrix encUnary) (encList encUnary) :=
      (listAppend encUnary).comp
        (((listAppend encUnary).comp (hres.fst'.prod hres.snd')).prod hrep)
    exact (ite hcond ((optionSome (encList encUnary)).comp hseq) (const none)).of_enc_eq fun _ ↦ rfl
  have hfs := computableInPolyTime_findSomeWithInput
    (f := fun adj k ↦
      let b := k + 1
      let res := getCentersPolytreeList adj b
      if res.1.length ≤ b && res.2.length ≤ b then
        some (res.1 ++ res.2 ++ List.replicate (b - 1) 0)
      else none)
    hrange hbody
  have helim := optionElimWithInput (body := fun _ seq ↦ seq) hfs hrange (snd _ _)
  exact helim.of_enc_eq fun adj ↦ congrArg _ (by
    rw [polytreeBurnApproxList_eq]
    dsimp only
    cases (List.range adj.length).findSome? _ <;> rfl)

private theorem computableInPolyTime_arborescenceBurnApprox2List :
    ComputableInPolyTime arborescenceBurnApprox2List encBoolMatrix (encList encUnary) := by
  have hrange : ComputableInPolyTime (fun adj : List (List Bool) ↦ List.range adj.length)
      encBoolMatrix (encList encUnary) :=
    range.comp (length_list (encList encBool))
  have hbody : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        let b := p.2 + 1
        let res := getCentersPolytreeList p.1 b
        if res.1.length ≤ b then some (res.1 ++ List.replicate (b - 1) 0) else none)
      (encPair encBoolMatrix encUnary) (encOption (encList encUnary)) := by
    have hb : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.2 + 1)
        (encPair encBoolMatrix encUnary) encUnary :=
      unary_add.comp ((snd encBoolMatrix encUnary).prod (const 1))
    have hres := computableInPolyTime_getCentersPolytreeList.comp ((fst _ _).prod hb)
    have hcond : ComputableInPolyTime
        (fun p : List (List Bool) × ℕ ↦
          decide ((getCentersPolytreeList p.1 (p.2 + 1)).1.length ≤ p.2 + 1))
        (encPair encBoolMatrix encUnary) encBool :=
      unary_le.comp (((length_list encUnary).comp hres.fst').prod hb)
    have hrep : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ List.replicate (p.2 + 1 - 1) 0)
        (encPair encBoolMatrix encUnary) (encList encUnary) :=
      computableInPolyTime_listReplicateConst 0 (unary_sub.comp (hb.prod (const 1)))
    have hseq : ComputableInPolyTime
        (fun p : List (List Bool) × ℕ ↦
          (getCentersPolytreeList p.1 (p.2 + 1)).1 ++ List.replicate (p.2 + 1 - 1) 0)
        (encPair encBoolMatrix encUnary) (encList encUnary) :=
      (listAppend encUnary).comp (hres.fst'.prod hrep)
    exact ite_decide hcond ((optionSome (encList encUnary)).comp hseq) (const none)
  have hfs := computableInPolyTime_findSomeWithInput
    (f := fun adj k ↦
      let b := k + 1
      let res := getCentersPolytreeList adj b
      if res.1.length ≤ b then some (res.1 ++ List.replicate (b - 1) 0) else none)
    hrange hbody
  have helim := optionElimWithInput (body := fun _ seq ↦ seq) hfs hrange (snd _ _)
  exact helim.of_enc_eq fun adj ↦ congrArg _ (by
    rw [arborescenceBurnApprox2List_eq]
    dsimp only
    cases (List.range adj.length).findSome? _ <;> rfl)

/-- Polynomial-time certificate for **Theorem 2** on `DigraphInstance`. -/
theorem computableInPolyTime_polytreeBurnApprox :
    ComputableInPolyTime (fun G : DigraphInstance ↦
      polytreeBurnApproxList (digraphInstanceToAdj G)) encDigraph (encList encUnary) :=
  computableInPolyTime_polytreeBurnApproxList.comp computableInPolyTime_digraphInstanceToAdj

/-- Polynomial-time certificate for **Theorem 3** on `DigraphInstance`. -/
theorem computableInPolyTime_arborescenceBurnApprox2 :
    ComputableInPolyTime (fun G : DigraphInstance ↦
      arborescenceBurnApprox2List (digraphInstanceToAdj G)) encDigraph (encList encUnary) :=
  computableInPolyTime_arborescenceBurnApprox2List.comp computableInPolyTime_digraphInstanceToAdj

end PolyTimePolytree

/-! ### Polynomial-time certificates for Algorithms 4 & 5 (Theorem 4) -/

section PolyTimeArborescence1905

private theorem computableInPolyTime_parentOfList' {γ : Type} {encIn : γ ↪ List Bool}
    {adj : γ → List (List Bool)} {v : γ → ℕ}
    (hadj : ComputableInPolyTime adj encIn encBoolMatrix)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x ↦ parentOfList (adj x) (v x)) encIn (encOption encUnary) :=
  (findWithInput (test := fun (x : γ) (u : ℕ) ↦ digraphAdjGet (adj x) u (v x))
    (range.comp ((length_list (encList encBool)).comp hadj))
    (computableInPolyTime_digraphAdjGet' (hadj.comp (fst _ _)) (snd _ _)
      (hv.comp (fst _ _)))).of_enc_eq fun x ↦ congrArg _ (parentOfList_eq (adj x) (v x)).symm

private theorem computableInPolyTime_ancStepList :
    ComputableInPolyTime (fun p : List (List Bool) × List ℕ ↦ ancStepList p.1 p.2)
      (encPair encBoolMatrix (encList encUnary)) (encList encUnary) := by
  let E := encPair encBoolMatrix (encList encUnary)
  have hadj : ComputableInPolyTime (fun p : List (List Bool) × List ℕ ↦ p.1) E encBoolMatrix :=
    fst encBoolMatrix (encList encUnary)
  have hst : ComputableInPolyTime (fun p : List (List Bool) × List ℕ ↦ p.2)
      E (encList encUnary) := snd encBoolMatrix (encList encUnary)
  have hhead : ComputableInPolyTime (fun p : List (List Bool) × List ℕ ↦ p.2.head?)
      E (encOption encUnary) :=
    (head? encUnary).comp hst
  have hsome : ComputableInPolyTime
      (fun q : (List (List Bool) × List ℕ) × ℕ ↦
        (parentOfList q.1.1 q.2).elim q.1.2 fun p ↦ p :: q.1.2)
      (encPair E encUnary) (encList encUnary) :=
    optionElimWithInput
      (body := fun (q : (List (List Bool) × List ℕ) × ℕ) (p : ℕ) ↦ p :: q.1.2)
      (computableInPolyTime_parentOfList' (hadj.comp (fst _ _)) (snd _ _))
      (hst.comp (fst _ _))
      ((cons encUnary).comp ((snd _ _).prod (hst.comp ((fst _ _).comp (fst _ _)))))
  have helim := optionElimWithInput
    (body := fun (p : List (List Bool) × List ℕ) (cur : ℕ) ↦
      (parentOfList p.1 cur).elim p.2 fun par ↦ par :: p.2)
    hhead (const []) hsome
  exact helim.of_enc_eq fun p ↦ by
    apply congrArg
    cases h : p.2 with
    | nil =>
      simp only [ancStepList_nil, List.head?_nil, Option.elim_none]
    | cons cur tl =>
      simp only [ancStepList_cons, List.head?_cons, Option.elim_some]
      cases hp : parentOfList p.1 cur <;> rfl

private lemma ancStepList_bounds (adj : List (List Bool)) (v : ℕ) :
    ∀ (l : List ℕ) (st : List ℕ),
      (∀ x ∈ st, x ≤ max v adj.length) →
      let st' := l.foldl (fun s _ ↦ ancStepList adj s) st
      st'.length ≤ st.length + l.length ∧ (∀ x ∈ st', x ≤ max v adj.length)
  | [], st, h => ⟨by simp, h⟩
  | _ :: xs, st, h => by
    simp only [List.foldl_cons]
    have hstep : (ancStepList adj st).length ≤ st.length + 1 ∧
        ∀ x ∈ ancStepList adj st, x ≤ max v adj.length := by
      cases st with
      | nil => simp [ancStepList_nil]
      | cons cur tl =>
        rw [ancStepList_cons]
        cases hp : parentOfList adj cur with
        | none =>
          dsimp only
          exact ⟨by omega, h⟩
        | some p =>
          dsimp only
          have hp_lt : p < adj.length := List.mem_range.mp (List.mem_of_find?_eq_some hp)
          refine ⟨by simp, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | htl
          · exact Nat.le_of_lt (lt_of_lt_of_le hp_lt (le_max_right _ _))
          · exact h x htl
    obtain ⟨hl, hm⟩ := ancStepList_bounds adj v xs (ancStepList adj st) hstep.2
    exact ⟨by simp only [List.length_cons]; omega, hm⟩

private theorem computableInPolyTime_ancChainList :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ ancChainList p.1 p.2)
      (encPair encBoolMatrix encUnary) (encList encUnary) := by
  let E := encPair encBoolMatrix encUnary
  have hadj : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.1) E encBoolMatrix :=
    fst encBoolMatrix encUnary
  have hv : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.2) E encUnary :=
    snd encBoolMatrix encUnary
  have hlist : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ List.range p.1.length)
      E (encList encUnary) :=
    range.comp ((length_list (encList encBool)).comp hadj)
  have hinit : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ [p.2]) E (encList encUnary) :=
    (cons encUnary).comp (hv.prod (const []))
  have hstep : ComputableInPolyTime
      (fun q : (List (List Bool) × List ℕ) × ℕ ↦ ancStepList q.1.1 q.1.2)
      (encPair (encPair encBoolMatrix (encList encUnary)) encUnary) (encList encUnary) :=
    computableInPolyTime_ancStepList.comp (fst _ _)
  have hB : PolyBounded (fun p : List (List Bool) × ℕ ↦ (E p).length)
      (fun p ↦ 4 * ((E p).length + 1) ^ 2) :=
    PolyBounded.of_forall_le 4 2 fun _ ↦ le_rfl
  have hfold : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        (List.range p.1.length).foldl (fun st _ ↦ ancStepList p.1 st) [p.2])
      E (encList encUnary) := by
    refine foldlWith (encA := encUnary) (encB := encList encUnary) (encL := encList encUnary)
      (encP := encBoolMatrix) (step := fun adj st _ ↦ ancStepList adj st)
      hadj hlist hinit hstep hB fun p i _ ↦ ?_
    obtain ⟨hl, hm⟩ := ancStepList_bounds p.1 p.2 ((List.range p.1.length).take i) [p.2]
      fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact le_max_left _ _
    have hcode := length_encList_unary_le
      (((List.range p.1.length).take i).foldl (fun s _ ↦ ancStepList p.1 s) [p.2]) hm
    have hn : p.1.length ≤ (E p).length := by
      have := list_length_le_encBoolMatrix p.1; simp only [E, length_encPair]; omega
    have hv_le : p.2 ≤ (E p).length := by
      simp only [E, length_encPair, encUnary_apply, List.length_replicate]; omega
    have htake : ((List.range p.1.length).take i).length ≤ p.1.length := by simp
    have hlen_le :
        (((List.range p.1.length).take i).foldl (fun s _ ↦ ancStepList p.1 s) [p.2]).length ≤
        (E p).length + 1 := by simp only [List.length_singleton] at hl; omega
    have hmax_le : max p.2 p.1.length ≤ (E p).length := max_le hv_le hn
    nlinarith
  exact hfold.of_enc_eq fun p ↦ congrArg _ (ancChainList_eq p.1 p.2).symm

private theorem computableInPolyTime_commonPrefixLenList' {γ : Type} {encIn : γ ↪ List Bool}
    {bound : γ → ℕ} {cu cv : γ → List ℕ}
    (hb : ComputableInPolyTime bound encIn encUnary)
    (hcu : ComputableInPolyTime cu encIn (encList encUnary))
    (hcv : ComputableInPolyTime cv encIn (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ commonPrefixLenList (bound x) (cu x) (cv x)) encIn encUnary := by
  have h1 : ComputableInPolyTime (fun p : γ × ℕ ↦ decide (p.2 < (cu p.1).length))
      (encPair encIn encUnary) encBool :=
    unary_lt.comp ((snd _ _).prod (((length_list encUnary).comp hcu).comp (fst _ _)))
  have h2 : ComputableInPolyTime (fun p : γ × ℕ ↦ decide (p.2 < (cv p.1).length))
      (encPair encIn encUnary) encBool :=
    unary_lt.comp ((snd _ _).prod (((length_list encUnary).comp hcv).comp (fst _ _)))
  have h3 : ComputableInPolyTime (fun p : γ × ℕ ↦ (cu p.1).getD p.2 0 == (cv p.1).getD p.2 0)
      (encPair encIn encUnary) encBool :=
    unary_beq (listGetDWithInput (hcu.comp (fst _ _)) (snd _ _) 0)
      (listGetDWithInput (hcv.comp (fst _ _)) (snd _ _) 0)
  have hfilt := filterWithInput
    (test := fun (x : γ) (i : ℕ) ↦
      decide (i < (cu x).length) && decide (i < (cv x).length) &&
        ((cu x).getD i 0 == (cv x).getD i 0))
    (range.comp hb) (bool_and' (bool_and' h1 h2) h3)
  exact ((length_list encUnary).comp hfilt).of_enc_eq fun x ↦
    congrArg _ (commonPrefixLenList_eq (bound x) (cu x) (cv x)).symm

private theorem computableInPolyTime_lcaWithDistsList' {γ : Type} {encIn : γ ↪ List Bool}
    {adj : γ → List (List Bool)} {u v : γ → ℕ}
    (hadj : ComputableInPolyTime adj encIn encBoolMatrix)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x ↦ lcaWithDistsList (adj x) (u x) (v x))
      encIn (encPair encUnary (encPair encUnary encUnary)) := by
  have hcu : ComputableInPolyTime (fun x ↦ ancChainList (adj x) (u x)) encIn (encList encUnary) :=
    computableInPolyTime_ancChainList.comp (hadj.prod hu)
  have hcv : ComputableInPolyTime (fun x ↦ ancChainList (adj x) (v x)) encIn (encList encUnary) :=
    computableInPolyTime_ancChainList.comp (hadj.prod hv)
  have hk := computableInPolyTime_commonPrefixLenList'
    (unary_add.comp (((length_list (encList encBool)).comp hadj).prod (const 1))) hcu hcv
  have hlca := listGetDWithInput hcu (unary_sub.comp (hk.prod (const 1))) 0
  have hd1 := unary_sub.comp (((length_list encUnary).comp hcu).prod hk)
  have hd2 := unary_sub.comp (((length_list encUnary).comp hcv).prod hk)
  exact (hlca.prod (hd1.prod hd2)).of_enc_eq fun _ ↦ rfl

/-- Encoding of the Algorithm 4 state `(rem, merged, unmerged)`. -/
private abbrev encMergeState : List ℕ × List ℕ × List ℕ ↪ List Bool :=
  encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary))

/-- Encoding of the Algorithm 4 parameters `(adj, mCap, dMerge)`. -/
private abbrev encMergePar : List (List Bool) × ℕ × ℕ ↪ List Bool :=
  encPair encBoolMatrix (encPair encUnary encUnary)

private theorem computableInPolyTime_mergeStepList :
    ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ↦
        mergeStepList p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encMergePar encMergeState) encMergeState := by
  let E := encPair encMergePar encMergeState
  have hpar : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ↦ p.1)
      E encMergePar := fst encMergePar encMergeState
  have hadj : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ↦ p.1.1)
      E encBoolMatrix := (fst encBoolMatrix _).comp hpar
  have hmCap : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ↦ p.1.2.1)
      E encUnary := (fst encUnary encUnary).comp ((snd encBoolMatrix _).comp hpar)
  have hdMerge : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ↦ p.1.2.2)
      E encUnary := (snd encUnary encUnary).comp ((snd encBoolMatrix _).comp hpar)
  have hst : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ↦ p.2)
      E encMergeState := snd encMergePar encMergeState
  have hrem : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ↦ p.2.1)
      E (encList encUnary) := (fst (encList encUnary) _).comp hst
  have hmrg : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ↦ p.2.2.1)
      E (encList encUnary) := (fst (encList encUnary) _).comp ((snd (encList encUnary) _).comp hst)
  have hunm : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ↦ p.2.2.2)
      E (encList encUnary) := (snd (encList encUnary) _).comp ((snd (encList encUnary) _).comp hst)
  have hu : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ↦ p.2.1.headD 0)
      E encUnary :=
    listHeadDWithInput hrem (const 0)
  have hrest : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ↦ p.2.1.tail)
      E (encList encUnary) :=
    (listTail encUnary).comp hrem
  have hpush_unm : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ↦
        (p.2.1.tail, p.2.2.1, p.2.2.2 ++ [p.2.1.headD 0])) E encMergeState :=
    hrest.prod (hmrg.prod ((listAppend encUnary).comp
      (hunm.prod ((cons encUnary).comp (hu.prod (const []))))))
  have hfind : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ↦
        p.2.1.tail.find? fun v ↦
          let info := lcaWithDistsList p.1.1 (p.2.1.headD 0) v
          info.2.1 ≤ p.1.2.2 && info.2.2 ≤ p.1.2.2) E (encOption encUnary) := by
    refine findWithInput hrest ?_
    have hinfo := computableInPolyTime_lcaWithDistsList'
      (hadj.comp (fst _ _)) (hu.comp (fst _ _)) (snd _ _)
    exact bool_and'
      (unary_le.comp (hinfo.snd'.fst'.prod (hdMerge.comp (fst _ _))))
      (unary_le.comp (hinfo.snd'.snd'.prod (hdMerge.comp (fst _ _))))
  have hsome : ComputableInPolyTime
      (fun q : ((List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) × ℕ ↦
        let info := lcaWithDistsList q.1.1.1 (q.1.2.1.headD 0) q.2
        (q.1.2.1.tail.erase q.2, q.1.2.2.1 ++ [info.1], q.1.2.2.2))
      (encPair E encUnary) encMergeState := by
    have hinfo := computableInPolyTime_lcaWithDistsList'
      (hadj.comp (fst _ _)) (hu.comp (fst _ _)) (snd _ _)
    have herase := computableInPolyTime_listEraseNatWithInput (hrest.comp (fst _ _)) (snd _ _)
    have hmrg' := (listAppend encUnary).comp
      ((hmrg.comp (fst _ _)).prod ((cons encUnary).comp (hinfo.fst'.prod (const []))))
    exact herase.prod (hmrg'.prod (hunm.comp (fst _ _)))
  have hcap : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ↦
        decide (p.2.2.1.length < p.1.2.1)) E encBool :=
    unary_lt.comp (((length_list encUnary).comp hmrg).prod hmCap)
  have helim := optionElimWithInput
    (body := fun p v ↦
      let info := lcaWithDistsList p.1.1 (p.2.1.headD 0) v
      (p.2.1.tail.erase v, p.2.2.1 ++ [info.1], p.2.2.2))
    hfind hpush_unm hsome
  have hbranch := ite_decide hcap helim hpush_unm
  have hfull := ite ((listIsEmpty' encUnary).comp hrem) hst hbranch
  exact hfull.of_enc_eq fun ⟨⟨adj, mCap, dMerge⟩, rem, mrg, unm⟩ ↦ by
    apply congrArg
    cases rem with
    | nil =>
      simp only [mergeStepList_nil, Function.comp_apply, List.isEmpty_nil, ↓reduceIte]
    | cons u rest =>
      rw [mergeStepList_cons]
      dsimp only [Function.comp_apply, List.isEmpty_cons, List.headD_cons, List.tail_cons]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hc : mrg.length < mCap
      · simp only [hc, ↓reduceIte]
        cases rest.find? fun x ↦
            decide ((lcaWithDistsList adj u x).2.1 ≤ dMerge) &&
            decide ((lcaWithDistsList adj u x).2.2 ≤ dMerge) <;> rfl
      · simp only [hc, ↓reduceIte]

private lemma lcaWithDistsList_fst_le (adj : List (List Bool)) (u v M : ℕ)
    (hu : u ≤ M) (hn : adj.length ≤ M) :
    (lcaWithDistsList adj u v).1 ≤ M := by
  rw [lcaWithDistsList_fst]
  set cu := ancChainList adj u
  have hmem := (ancStepList_bounds adj u (List.range adj.length) [u] fun x hx ↦ by
    rw [List.mem_singleton.mp hx]; exact le_max_left _ _).2
  change ∀ x ∈ cu, x ≤ max u adj.length at hmem
  by_cases hlt : commonPrefixLenList (adj.length + 1) cu (ancChainList adj v) - 1 < cu.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact (hmem _ (List.getElem_mem hlt)).trans (max_le hu hn)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
    exact Nat.zero_le M

private lemma mergeStepList_bounds (adj : List (List Bool)) (mCap dMerge M : ℕ)
    (hn : adj.length ≤ M) (st : List ℕ × List ℕ × List ℕ)
    (h1 : ∀ x ∈ st.1, x ≤ M) (h2 : ∀ x ∈ st.2.1, x ≤ M) (h3 : ∀ x ∈ st.2.2, x ≤ M) :
    let st' := mergeStepList adj mCap dMerge st
    st'.1.length + st'.2.1.length + st'.2.2.length ≤
      st.1.length + st.2.1.length + st.2.2.length ∧
    (∀ x ∈ st'.1, x ≤ M) ∧ (∀ x ∈ st'.2.1, x ≤ M) ∧ (∀ x ∈ st'.2.2, x ≤ M) := by
  rcases st with ⟨rem, mrg, unm⟩
  cases rem with
  | nil =>
    rw [mergeStepList_nil]
    exact ⟨le_rfl, h1, h2, h3⟩
  | cons u rest =>
    rw [mergeStepList_cons]
    dsimp only at h1 h2 h3 ⊢
    have hu : u ≤ M := h1 u List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ≤ M := fun x hx ↦ h1 x (List.mem_cons_of_mem u hx)
    split_ifs
    · cases hfind : rest.find? _ with
      | none =>
        dsimp only
        refine ⟨by simp; omega, hrest, h2, fun x hx ↦ ?_⟩
        rcases List.mem_append.mp hx with h | h
        · exact h3 x h
        · exact List.mem_singleton.mp h ▸ hu
      | some v =>
        dsimp only
        have hv_le : (rest.erase v).length ≤ rest.length := List.length_erase_le
        refine ⟨by simp; omega, fun x hx ↦ hrest x (List.mem_of_mem_erase hx), fun x hx ↦ ?_, h3⟩
        rcases List.mem_append.mp hx with h | h
        · exact h2 x h
        · rw [List.mem_singleton.mp h]
          exact lcaWithDistsList_fst_le adj u v M hu hn
    · refine ⟨by simp; omega, hrest, h2, fun x hx ↦ ?_⟩
      rcases List.mem_append.mp hx with h | h
      · exact h3 x h
      · exact List.mem_singleton.mp h ▸ hu

private lemma mergeStepList_fold_bounds (adj : List (List Bool)) (mCap dMerge M : ℕ)
    (hn : adj.length ≤ M) :
    ∀ (l : List ℕ) (st : List ℕ × List ℕ × List ℕ),
      (∀ x ∈ st.1, x ≤ M) → (∀ x ∈ st.2.1, x ≤ M) → (∀ x ∈ st.2.2, x ≤ M) →
      let st' := l.foldl (fun s _ ↦ mergeStepList adj mCap dMerge s) st
      st'.1.length + st'.2.1.length + st'.2.2.length ≤
        st.1.length + st.2.1.length + st.2.2.length ∧
      (∀ x ∈ st'.1, x ≤ M) ∧ (∀ x ∈ st'.2.1, x ≤ M) ∧ (∀ x ∈ st'.2.2, x ≤ M)
  | [], st, h1, h2, h3 => ⟨le_rfl, h1, h2, h3⟩
  | _ :: xs, st, h1, h2, h3 => by
    simp only [List.foldl_cons]
    obtain ⟨hl, ha, hb, hc⟩ := mergeStepList_bounds adj mCap dMerge M hn st h1 h2 h3
    obtain ⟨hl', ha', hb', hc'⟩ :=
      mergeStepList_fold_bounds adj mCap dMerge M hn xs (mergeStepList adj mCap dMerge st) ha hb hc
    exact ⟨hl'.trans hl, ha', hb', hc'⟩

/-- Post-processing of the Algorithm 4 merge state `(rem, merged, unmerged)` given `(b, M, N)`. -/
private def mergeAndBurnPost (b : ℕ) (finalSt : List ℕ × List ℕ × List ℕ) : Option (List ℕ) :=
  let M := (381 * b) / 200
  let N := M - b + 1
  if finalSt.2.1.length + finalSt.2.2.length ≤ N then
    some (finalSt.2.1 ++ finalSt.2.2 ++
      List.replicate (M - finalSt.2.1.length - finalSt.2.2.length) 0)
  else none

private theorem computableInPolyTime_mergeAndBurnPost :
    ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ × List ℕ) ↦ mergeAndBurnPost p.1 p.2)
      (encPair encUnary encMergeState) (encOption (encList encUnary)) := by
  let Q := encPair encUnary encMergeState
  have hb : ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ × List ℕ) ↦ p.1) Q encUnary :=
    fst encUnary encMergeState
  have hst : ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ × List ℕ) ↦ p.2)
      Q encMergeState := snd encUnary encMergeState
  have hmrg : ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ × List ℕ) ↦ p.2.2.1)
      Q (encList encUnary) :=
    (fst (encList encUnary) _).comp ((snd (encList encUnary) _).comp hst)
  have hunm : ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ × List ℕ) ↦ p.2.2.2)
      Q (encList encUnary) :=
    (snd (encList encUnary) _).comp ((snd (encList encUnary) _).comp hst)
  have hM : ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ × List ℕ) ↦ (381 * p.1) / 200)
      Q encUnary :=
    (unary_div_const 200).comp (unary_mul.comp ((const 381).prod hb))
  have hN : ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ × List ℕ) ↦ (381 * p.1) / 200 - p.1 +
    1)
      Q encUnary :=
    unary_add.comp ((unary_sub.comp (hM.prod hb)).prod (const 1))
  have hmlen := (length_list encUnary).comp hmrg
  have hulen := (length_list encUnary).comp hunm
  have hcond : ComputableInPolyTime
      (fun p : ℕ × (List ℕ × List ℕ × List ℕ) ↦
        decide (p.2.2.1.length + p.2.2.2.length ≤ (381 * p.1) / 200 - p.1 + 1)) Q encBool :=
    unary_le.comp ((unary_add.comp (hmlen.prod hulen)).prod hN)
  have hpad : ComputableInPolyTime
      (fun p : ℕ × (List ℕ × List ℕ × List ℕ) ↦
        List.replicate ((381 * p.1) / 200 - p.2.2.1.length - p.2.2.2.length) 0)
      Q (encList encUnary) :=
    computableInPolyTime_listReplicateConst 0
      (unary_sub.comp ((unary_sub.comp (hM.prod hmlen)).prod hulen))
  have hseq := (listAppend encUnary).comp
    (((listAppend encUnary).comp (hmrg.prod hunm)).prod hpad)
  exact (ite_decide hcond ((optionSome (encList encUnary)).comp hseq) (const none)).of_enc_eq
    fun _ ↦ rfl

private theorem computableInPolyTime_mergeAndBurnList :
    ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × List ℕ ↦ mergeAndBurnList p.1.1 p.1.2 p.2)
      (encPair (encPair encBoolMatrix encUnary) (encList encUnary))
      (encOption (encList encUnary)) := by
  let E := encPair (encPair encBoolMatrix encUnary) (encList encUnary)
  have hadj : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × List ℕ ↦ p.1.1)
      E encBoolMatrix := (fst encBoolMatrix encUnary).comp (fst _ _)
  have hb : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × List ℕ ↦ p.1.2)
      E encUnary := (snd encBoolMatrix encUnary).comp (fst _ _)
  have hbs : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × List ℕ ↦ p.2)
      E (encList encUnary) := snd _ _
  have hM : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × List ℕ ↦ (381 * p.1.2) / 200)
      E encUnary :=
    (unary_div_const 200).comp (unary_mul.comp ((const 381).prod hb))
  have hmCap : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × List ℕ ↦ 2 * p.1.2 - (381 * p.1.2) / 200 - 1) E encUnary :=
    unary_sub.comp ((unary_sub.comp ((unary_mul.comp ((const 2).prod hb)).prod hM)).prod (const 1))
  have hdMerge : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × List ℕ ↦ 2 * ((381 * p.1.2) / 200) - 3 * p.1.2 + 2)
      E encUnary :=
    unary_add.comp ((unary_sub.comp
      ((unary_mul.comp ((const 2).prod hM)).prod (unary_mul.comp ((const 3).prod hb)))).prod
      (const 2))
  have hpar : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × List ℕ ↦
        (p.1.1, 2 * p.1.2 - (381 * p.1.2) / 200 - 1, 2 * ((381 * p.1.2) / 200) - 3 * p.1.2 + 2))
      E encMergePar :=
    hadj.prod (hmCap.prod hdMerge)
  have hlist : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × List ℕ ↦ List.range p.1.1.length)
      E (encList encUnary) :=
    range.comp ((length_list (encList encBool)).comp hadj)
  have hinit : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × List ℕ ↦ (p.2, ([] : List ℕ), ([] : List ℕ)))
      E encMergeState :=
    hbs.prod ((const []).prod (const []))
  have hstep : ComputableInPolyTime
      (fun q : ((List (List Bool) × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)) × ℕ ↦
        mergeStepList q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2)
      (encPair (encPair encMergePar encMergeState) encUnary) encMergeState :=
    computableInPolyTime_mergeStepList.comp (fst _ _)
  have hB : PolyBounded (fun p : (List (List Bool) × ℕ) × List ℕ ↦ (E p).length)
      (fun p ↦ 12 * ((E p).length + 1) ^ 2) :=
    PolyBounded.of_forall_le 12 2 fun _ ↦ le_rfl
  have hfold := foldlWith (encA := encUnary) (encB := encMergeState) (encL := encList encUnary)
    (encP := encMergePar) (step := fun par st _ ↦ mergeStepList par.1 par.2.1 par.2.2 st)
    hpar hlist hinit hstep hB fun p i _ ↦ by
      set L := (E p).length
      have hn : p.1.1.length ≤ L := by
        have := list_length_le_encBoolMatrix p.1.1; simp only [L, E, length_encPair]; omega
      have hbs_len : p.2.length ≤ L := by
        have := list_length_le_encList_unary p.2; simp only [L, E, length_encPair]; omega
      have hbs_mem : ∀ x ∈ p.2, x ≤ L := fun x hx ↦ by
        have := mem_le_encList_unary p.2 hx; simp only [L, E, length_encPair]; omega
      obtain ⟨hl, h1, h2, h3⟩ := mergeStepList_fold_bounds p.1.1
        (2 * p.1.2 - (381 * p.1.2) / 200 - 1) (2 * ((381 * p.1.2) / 200) - 3 * p.1.2 + 2) L hn
        ((List.range p.1.1.length).take i) (p.2, [], []) hbs_mem (by simp) (by simp)
      set st := ((List.range p.1.1.length).take i).foldl _ (p.2, [], [])
      have hs1 := length_encList_unary_le st.1 h1
      have hs2 := length_encList_unary_le st.2.1 h2
      have hs3 := length_encList_unary_le st.2.2 h3
      simp only [List.length_nil, add_zero] at hl
      simp only [encMergeState, length_encPair]
      nlinarith
  have hbranch10 : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × List ℕ ↦ some (p.2 ++ List.replicate (p.1.2 - 1) 0))
      E (encOption (encList encUnary)) :=
    (optionSome (encList encUnary)).comp
      ((listAppend encUnary).comp
        (hbs.prod (computableInPolyTime_listReplicateConst 0 (unary_sub.comp (hb.prod (const 1))))))
  have hbranch11 := computableInPolyTime_mergeAndBurnPost.comp (hb.prod hfold)
  have hle_b : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × List ℕ ↦
      decide (p.2.length ≤ p.1.2)) E encBool :=
    unary_le.comp (((length_list encUnary).comp hbs).prod hb)
  have hle10 : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × List ℕ ↦
      decide (p.1.2 ≤ 10)) E encBool :=
    unary_le.comp (hb.prod (const 10))
  exact (ite_decide hle_b (ite_decide hle10 hbranch10 hbranch11) (const none)).of_enc_eq fun p ↦ by
    apply congrArg
    rw [mergeAndBurnList_eq]
    unfold mergeAndBurnPost
    rfl

private theorem computableInPolyTime_getCentersSingleRootedList :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ getCentersSingleRootedList p.1 p.2)
      (encPair encBoolMatrix encUnary) (encOption (encList encUnary)) :=
  (computableInPolyTime_mergeAndBurnList.comp
    ((id' (encIn := encPair encBoolMatrix encUnary)).prod
      computableInPolyTime_getCentersPolytreeList.fst')).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_arborescenceBurnApprox1905List :
    ComputableInPolyTime arborescenceBurnApprox1905List encBoolMatrix (encList encUnary) := by
  have hrange : ComputableInPolyTime (fun adj : List (List Bool) ↦ List.range adj.length)
      encBoolMatrix (encList encUnary) :=
    range.comp (length_list (encList encBool))
  have hkp1 : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.2 + 1)
      (encPair encBoolMatrix encUnary) encUnary :=
    unary_add.comp ((snd encBoolMatrix encUnary).prod (const 1))
  have hbody : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦ getCentersSingleRootedList p.1 (p.2 + 1))
      (encPair encBoolMatrix encUnary) (encOption (encList encUnary)) :=
    (computableInPolyTime_getCentersSingleRootedList.comp
      ((fst encBoolMatrix encUnary).prod hkp1)).of_enc_eq fun _ ↦
      congrArg _ (by dsimp only [Function.comp_apply])
  have hfs := computableInPolyTime_findSomeWithInput
    (f := fun adj k ↦ getCentersSingleRootedList adj (k + 1)) hrange hbody
  have helim := optionElimWithInput (body := fun _ seq ↦ seq) hfs hrange (snd _ _)
  exact helim.of_enc_eq fun adj ↦ congrArg _ (by
    rw [arborescenceBurnApprox1905List_eq]
    cases (List.range adj.length).findSome? fun k ↦ getCentersSingleRootedList adj (k + 1) <;>
      rfl)

/-- Polynomial-time certificate for **Theorem 4** on `DigraphInstance`. -/
theorem computableInPolyTime_arborescenceBurnApprox1905 :
    ComputableInPolyTime (fun G : DigraphInstance ↦
      arborescenceBurnApprox1905List (digraphInstanceToAdj G)) encDigraph (encList encUnary) :=
  computableInPolyTime_arborescenceBurnApprox1905List.comp computableInPolyTime_digraphInstanceToAdj

end PolyTimeArborescence1905

/-! ### Headline Polynomial-Time Theorems 2, 3, and 4 on `DigraphInstance` -/

section HeadlineDirected

/-- **Theorem 2 (`main.tex:556`, polynomial-time form)**:
there exists a polynomial-time computable function `f : DigraphInstance → List ℕ` (with respect to
`encDigraph` and `encList encUnary`) that, on every polytree `G : DigraphInstance`, outputs a valid
directed burning sequence of length at most `3 * b(G) - 1` (hence at most `3 * b(G)`). -/
theorem exists_polyTime_polytree_approx_3 :
    ∃ f : DigraphInstance → List ℕ,
      ComputableInPolyTime f encDigraph (encList encUnary) ∧
      ∀ (G : DigraphInstance), IsPolytree (digraphOfInstance G) →
        let seq := f G
        (∀ x ∈ seq, x < G.n) ∧
        (∃ hlt : ∀ i : Fin seq.length, seq[i.val] < G.n,
          DigraphIsBurningSeq (digraphOfInstance G) seq.length
            (fun i : Fin seq.length ↦ (⟨seq[i.val], hlt i⟩ : Fin G.n))) ∧
        seq.length ≤ 3 * digraphBurningNumber (digraphOfInstance G) - 1 ∧
        seq.length ≤ 3 * digraphBurningNumber (digraphOfInstance G) := by
  refine ⟨fun G ↦ polytreeBurnApproxList (digraphInstanceToAdj G),
    computableInPolyTime_polytreeBurnApprox, fun G hP ↦ ?_⟩
  have hspec := polytreeBurnApproxList_spec hP (matchesDigraphAdj_digraphInstanceToAdj G)
  exact ⟨hspec.1, hspec.2.1, hspec.2.2, by dsimp only; omega⟩

/-- **Theorem 3 (`main.tex:566`, polynomial-time form)**:
there exists a polynomial-time computable function `f : DigraphInstance → List ℕ` (with respect to
`encDigraph` and `encList encUnary`) that, on every single-rooted directed tree (arborescence)
`G : DigraphInstance`, outputs a valid directed burning sequence of length at most `2 * b(G) - 1`
(hence at most `2 * b(G)`). -/
theorem exists_polyTime_arborescence_approx_2 :
    ∃ f : DigraphInstance → List ℕ,
      ComputableInPolyTime f encDigraph (encList encUnary) ∧
      ∀ (G : DigraphInstance), IsSingleRootedTree (digraphOfInstance G) →
        let seq := f G
        (∀ x ∈ seq, x < G.n) ∧
        (∃ hlt : ∀ i : Fin seq.length, seq[i.val] < G.n,
          DigraphIsBurningSeq (digraphOfInstance G) seq.length
            (fun i : Fin seq.length ↦ (⟨seq[i.val], hlt i⟩ : Fin G.n))) ∧
        seq.length ≤ 2 * digraphBurningNumber (digraphOfInstance G) - 1 ∧
        seq.length ≤ 2 * digraphBurningNumber (digraphOfInstance G) := by
  refine ⟨fun G ↦ arborescenceBurnApprox2List (digraphInstanceToAdj G),
    computableInPolyTime_arborescenceBurnApprox2, fun G hT ↦ ?_⟩
  have hspec := arborescenceBurnApprox2List_spec hT (matchesDigraphAdj_digraphInstanceToAdj G)
  exact ⟨hspec.1, hspec.2.1, hspec.2.2, by dsimp only; omega⟩

/-- **Theorem 4 (`main.tex:873-876`, polynomial-time form)**:
there exists a polynomial-time computable function `f : DigraphInstance → List ℕ` (with respect to
`encDigraph` and `encList encUnary`) that, on every single-rooted directed tree (arborescence)
`G : DigraphInstance`, outputs a valid directed burning sequence of length at most
`(381 * b(G)) / 200`, hence at most `1.905 * b(G)`. -/
theorem exists_polyTime_arborescence_approx_1905 :
    ∃ f : DigraphInstance → List ℕ,
      ComputableInPolyTime f encDigraph (encList encUnary) ∧
      ∀ (G : DigraphInstance), IsSingleRootedTree (digraphOfInstance G) →
        let seq := f G
        (∀ x ∈ seq, x < G.n) ∧
        (∃ hlt : ∀ i : Fin seq.length, seq[i.val] < G.n,
          DigraphIsBurningSeq (digraphOfInstance G) seq.length
            (fun i : Fin seq.length ↦ (⟨seq[i.val], hlt i⟩ : Fin G.n))) ∧
        seq.length ≤ (381 * digraphBurningNumber (digraphOfInstance G)) / 200 ∧
        (seq.length : ℝ) ≤ (1.905 : ℝ) * (digraphBurningNumber (digraphOfInstance G) : ℝ) := by
  refine ⟨fun G ↦ arborescenceBurnApprox1905List (digraphInstanceToAdj G),
    computableInPolyTime_arborescenceBurnApprox1905, fun G hT ↦ ?_⟩
  exact arborescenceBurnApprox1905List_spec hT (matchesDigraphAdj_digraphInstanceToAdj G)

end HeadlineDirected

/-! ### Non-degenerate joint-hypothesis witnesses for Theorems 2, 3, and 4 -/

section DirectedWitnesses

/-- A 4-vertex multi-rooted polytree (`0 → 2`, `1 → 2`, `2 → 3`) with two distinct sources (`0`,
`1`) and an in-degree-`2` merge vertex (`2`). -/
private abbrev witnessPolytreeInst : DigraphInstance :=
  ⟨4, fun a b ↦ (a.val == 0 && b.val == 2) || (a.val == 1 && b.val == 2) ||
    (a.val == 2 && b.val == 3)⟩

/-- Non-vacuity witness for **Theorem 2**: there exists a non-degenerate `4`-vertex multi-rooted
polytree `G` (`¬ IsSingleRootedTree`) with `IsPolytree (digraphOfInstance G)` and burning number at
least `2`. -/
theorem witness_nontrivial_polytree :
    ∃ G : DigraphInstance,
      G.n = 4 ∧
      IsPolytree (digraphOfInstance G) ∧
      ¬ IsSingleRootedTree (digraphOfInstance G) ∧
      2 ≤ digraphBurningNumber (digraphOfInstance G) := by
  refine ⟨witnessPolytreeInst, rfl, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro u h
      fin_cases u <;> simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessPolytreeInst] at h
    · intro u v h1 h2
      fin_cases u <;> fin_cases v <;>
        simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessPolytreeInst] at h1 h2
    · set U := SimpleGraph.fromRel (digraphOfInstance witnessPolytreeInst).Adj
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
      · have h02 : U.Adj 0 2 := ⟨by decide, Or.inl (by
          simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessPolytreeInst])⟩
        have h12 : U.Adj 1 2 := ⟨by decide, Or.inl (by
          simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessPolytreeInst])⟩
        have h23 : U.Adj 2 3 := ⟨by decide, Or.inl (by
          simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessPolytreeInst])⟩
        have hto2 : ∀ w : Fin 4, U.Reachable w 2 := fun w ↦ by
          fin_cases w
          · exact h02.reachable
          · exact h12.reachable
          · exact .refl _
          · exact h23.symm.reachable
        exact (hto2 u).trans (hto2 v).symm
      · have hedge : U.edgeSet =
            (({s(0, 2), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            simp only [SimpleGraph.mem_edgeSet, U, SimpleGraph.fromRel_adj, digraphOfInstance_adj,
              DigraphInstance.Adj, witnessPolytreeInst, Finset.mem_coe, Finset.mem_insert,
              Finset.mem_singleton, Sym2.eq_iff]
            fin_cases a <;> fin_cases b <;> simp
        have hcard3 : ({s(0, 2), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4))).card = 3 := by decide
        rw [hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard3,
          Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [isSingleRootedTree_iff]
    rintro ⟨r, hr⟩
    have hreach := (Digraph.isOutArborescence_iff.mp hr).2.2
    have hno0 : ∀ u : Fin 4, ¬ (digraphOfInstance witnessPolytreeInst).Adj u 0 := fun u ↦ by
      fin_cases u <;> simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessPolytreeInst]
    have hno1 : ∀ u : Fin 4, ¬ (digraphOfInstance witnessPolytreeInst).Adj u 1 := fun u ↦ by
      fin_cases u <;> simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessPolytreeInst]
    have hr0 : r = 0 := by
      rcases Relation.ReflTransGen.cases_tail (hreach 0) with heq | ⟨y, -, hy0⟩
      · exact heq.symm
      · exact absurd hy0 (hno0 y)
    have hr1 : r = 1 := by
      rcases Relation.ReflTransGen.cases_tail (hreach 1) with heq | ⟨y, -, hy1⟩
      · exact heq.symm
      · exact absurd hy1 (hno1 y)
    exact absurd (hr0.symm.trans hr1) (by decide)
  · classical
    have h0 : (0 : Fin 4) ∈ Finset.univ.filter fun v : Fin 4 ↦
        ∀ u : Fin 4, ¬ (digraphOfInstance witnessPolytreeInst).Adj u v := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u; fin_cases u <;>
        simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessPolytreeInst]
    have h1 : (1 : Fin 4) ∈ Finset.univ.filter fun v : Fin 4 ↦
        ∀ u : Fin 4, ¬ (digraphOfInstance witnessPolytreeInst).Adj u v := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u; fin_cases u <;>
        simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessPolytreeInst]
    have hsub : ({0, 1} : Finset (Fin 4)) ⊆ Finset.univ.filter fun v : Fin 4 ↦
        ∀ u : Fin 4, ¬ (digraphOfInstance witnessPolytreeInst).Adj u v := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h0
      · rw [Finset.mem_singleton.mp hx]; exact h1
    have hcard : 2 ≤ (Finset.univ.filter fun v : Fin 4 ↦
        ∀ u : Fin 4, ¬ (digraphOfInstance witnessPolytreeInst).Adj u v).card := by
      calc 2 = ({0, 1} : Finset (Fin 4)).card := by decide
        _ ≤ _ := Finset.card_le_card hsub
    exact le_trans hcard
      (card_inDegZero_le_digraphBurningNumber (digraphOfInstance witnessPolytreeInst))

/-- A 5-vertex branching out-arborescence (`0 → 1`, `0 → 2`, `1 → 3`, `1 → 4`, root `0`,
non-path). -/
private abbrev witnessArbInst : DigraphInstance :=
  ⟨5, fun a b ↦ (a.val == 0 && b.val == 1) || (a.val == 0 && b.val == 2) ||
    (a.val == 1 && b.val == 3) || (a.val == 1 && b.val == 4)⟩

/-- Non-vacuity witness for **Theorems 3 and 4**: there exists a non-degenerate `5`-vertex
branching single-rooted directed tree `G` with `IsSingleRootedTree (digraphOfInstance G)` and
burning number at least `2`. -/
theorem witness_nontrivial_arborescence :
    ∃ G : DigraphInstance,
      G.n = 5 ∧
      IsSingleRootedTree (digraphOfInstance G) ∧
      2 ≤ digraphBurningNumber (digraphOfInstance G) := by
  refine ⟨witnessArbInst, rfl, ?_, ?_⟩
  · rw [isSingleRootedTree_iff]
    refine ⟨0, Digraph.isOutArborescence_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · intro u; fin_cases u <;> simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessArbInst]
    · intro v hv
      fin_cases v
      · exact absurd rfl hv
      · refine ⟨0, by simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessArbInst],
          fun u hu ↦ ?_⟩
        fin_cases u <;> simp_all [digraphOfInstance_adj, DigraphInstance.Adj, witnessArbInst]
      · refine ⟨0, by simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessArbInst],
          fun u hu ↦ ?_⟩
        fin_cases u <;> simp_all [digraphOfInstance_adj, DigraphInstance.Adj, witnessArbInst]
      · refine ⟨1, by simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessArbInst],
          fun u hu ↦ ?_⟩
        fin_cases u <;> simp_all [digraphOfInstance_adj, DigraphInstance.Adj, witnessArbInst]
      · refine ⟨1, by simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessArbInst],
          fun u hu ↦ ?_⟩
        fin_cases u <;> simp_all [digraphOfInstance_adj, DigraphInstance.Adj, witnessArbInst]
    · intro v
      have h01 : (digraphOfInstance witnessArbInst).Adj 0 1 := by
        simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessArbInst]
      have h02 : (digraphOfInstance witnessArbInst).Adj 0 2 := by
        simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessArbInst]
      have h13 : (digraphOfInstance witnessArbInst).Adj 1 3 := by
        simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessArbInst]
      have h14 : (digraphOfInstance witnessArbInst).Adj 1 4 := by
        simp [digraphOfInstance_adj, DigraphInstance.Adj, witnessArbInst]
      fin_cases v
      · exact .refl
      · exact .single h01
      · exact .single h02
      · exact .head h01 (.single h13)
      · exact .head h01 (.single h14)
  · by_contra hlt
    push Not at hlt
    have h1 : digraphBurningNumber (digraphOfInstance witnessArbInst) ≤ 1 := by omega
    obtain ⟨x, hx⟩ := digraphBurningNumber_le_iff.mp h1
    have hcard : (digraphBurnedFinset (digraphOfInstance witnessArbInst) 1 x).card = 5 := by
      rw [digraphIsBurningSeq_iff_burnedFinset.mp hx]; simp
    have hle : (digraphBurnedFinset (digraphOfInstance witnessArbInst) 1 x).card ≤ 1 := by
      have hsub : digraphBurnedFinset (digraphOfInstance witnessArbInst) 1 x ⊆ {x 0} := by
        intro w hw
        rw [mem_digraphBurnedFinset] at hw
        obtain ⟨k, hk⟩ := hw
        have hk0 : k = 0 := Fin.ext (by omega)
        subst hk0
        have h0 : DigraphReachIn (digraphOfInstance witnessArbInst) 0 (x 0) w := by
          simpa using hk
        exact Finset.mem_singleton.mpr (digraphReachIn_zero_iff.mp h0).symm
      exact le_trans (Finset.card_le_card hsub) (by simp)
    omega

end DirectedWitnesses

end Papers.arxiv_2307_08505
