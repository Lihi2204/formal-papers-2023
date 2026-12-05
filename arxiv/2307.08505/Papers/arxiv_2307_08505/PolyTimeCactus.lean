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

public import Papers.arxiv_2307_08505.PolyTimeCactusDP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Cactus Graph Burning Algorithm (`arXiv:2307.08505`, Theorem 1)

Certifies `Turing.MultiTapeTM.ComputableInPolyTime` on `Cslib.Complexity.UGraphInstance`
(`Cslib.Complexity.encUGraph` → `encList encUnary`) for the exact ear-peeling cactus
`r`-dominating-set solver (`cactusRDomList`) and the resulting `2`-approximation
(`cactusBurnApproxList`, hence `≤ 2.75`-approximation), establishing **Theorem 1**
(`exists_polyTime_cactus_approx_275`, `main.tex:369-371`) unconditionally under standard Lean
axioms, together with a non-degenerate bowtie-cactus joint-hypothesis witness
(`witness_nontrivial_cactus`).
-/

public section

namespace Papers.arxiv_2307_08505

open Cslib Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-time ear-peeling, `cactusRDomList`, and `cactusBurnApproxList` -/

section PolyTimeCactusApprox

private abbrev encPeelState : List Bool × List DPTable ↪ List Bool :=
  encPair (encList encBool) (encList encDPTable)

private theorem computableInPolyTime_adjGet' {γ : Type} {encIn : γ ↪ List Bool}
    {adj : γ → List (List Bool)} {u v : γ → ℕ}
    (hadj : ComputableInPolyTime adj encIn encBoolMatrix)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x ↦ adjGet (adj x) (u x) (v x)) encIn encBool :=
  (listGetDWithInput (listGetDWithInput hadj hu []) hv false).of_enc_eq fun x ↦
    congrArg _ (adjGet_eq (adj x) (u x) (v x)).symm

private theorem computableInPolyTime_activeNeighbors' {γ : Type} {encIn : γ ↪ List Bool}
    {adj : γ → List (List Bool)} {act : γ → List Bool} {u : γ → ℕ}
    (hadj : ComputableInPolyTime adj encIn encBoolMatrix)
    (hact : ComputableInPolyTime act encIn (encList encBool))
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x ↦ activeNeighbors (adj x) (act x) (u x))
      encIn (encList encUnary) := by
  have hpred : ComputableInPolyTime
      (fun q : γ × ℕ ↦ u q.1 != q.2 && (act q.1).getD q.2 false && adjGet (adj q.1) (u q.1) q.2)
      (encPair encIn encUnary) encBool := by
    have hneq := bool_not.comp (unary_beq (hu.comp (fst encIn encUnary)) (snd encIn encUnary))
    have hactv := listGetDWithInput (hact.comp (fst encIn encUnary)) (snd encIn encUnary) false
    have hadjv := computableInPolyTime_adjGet' (hadj.comp (fst encIn encUnary))
      (hu.comp (fst encIn encUnary)) (snd encIn encUnary)
    exact (bool_and' (bool_and' hneq hactv) hadjv).of_enc_eq fun _ ↦ rfl
  have hfilt := filterWithInput
    (test := fun (x : γ) (v : ℕ) ↦ u x != v && (act x).getD v false && adjGet (adj x) (u x) v)
    (range.comp ((length_list (encList encBool)).comp hadj)) hpred
  exact hfilt.of_enc_eq fun x ↦ congrArg _ (activeNeighbors_eq (adj x) (act x) (u x)).symm

private theorem computableInPolyTime_findLeafVertex :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool ↦ findLeafVertex p.1 p.2)
      (encPair encBoolMatrix (encList encBool)) (encOption (encPair encUnary encUnary)) := by
  let E := encPair encBoolMatrix (encList encBool)
  have hrange := range.comp ((length_list (encList encBool)).comp
    (fst encBoolMatrix (encList encBool)))
  let Q := encPair E encUnary
  have hadj : ComputableInPolyTime (fun q : (List (List Bool) × List Bool) × ℕ ↦ q.1.1)
      Q encBoolMatrix := (fst encBoolMatrix (encList encBool)).comp (fst E encUnary)
  have hact : ComputableInPolyTime (fun q : (List (List Bool) × List Bool) × ℕ ↦ q.1.2)
      Q (encList encBool) := (snd encBoolMatrix (encList encBool)).comp (fst E encUnary)
  have hu : ComputableInPolyTime (fun q : (List (List Bool) × List Bool) × ℕ ↦ q.2)
      Q encUnary := snd E encUnary
  have hns := computableInPolyTime_activeNeighbors' hadj hact hu
  have hdeg1 := unary_beq ((length_list encUnary).comp hns) (const 1)
  have hpair := hu.prod (listGetDWithInput hns (const 0) 0)
  have hbody : ComputableInPolyTime
      (fun q : (List (List Bool) × List Bool) × ℕ ↦
        if q.1.2.getD q.2 false then
          let ns := activeNeighbors q.1.1 q.1.2 q.2
          if ns.length == 1 then some (q.2, ns.getD 0 0) else none
        else none) Q (encOption (encPair encUnary encUnary)) :=
    ite (listGetDWithInput hact hu false)
      (ite hdeg1 ((optionSome (encPair encUnary encUnary)).comp hpair) (const none))
      (const none)
  exact (computableInPolyTime_findSomeWithInput
    (f := fun (p : List (List Bool) × List Bool) (u : ℕ) ↦
      if p.2.getD u false then
        let ns := activeNeighbors p.1 p.2 u
        if ns.length == 1 then some (u, ns.getD 0 0) else none
      else none) hrange hbody).of_enc_eq fun _ ↦ rfl

/-- One iterative step simulating `walkDeg2Aux` with an explicit `done : Bool` flag. -/
private def walkDeg2Step (adj : List (List Bool)) (active : List Bool) (start : ℕ)
    (st : Bool × ℕ × ℕ × List ℕ) : Bool × ℕ × ℕ × List ℕ :=
  if st.1 then st
  else if st.2.2.1 == start then (true, st.2.1, start, st.2.2.2)
  else
    let ns := activeNeighbors adj active st.2.2.1
    if ns.length == 2 then
      let next := if ns.getD 0 0 == st.2.1 then ns.getD 1 0 else ns.getD 0 0
      (false, st.2.2.1, next, st.2.2.1 :: st.2.2.2)
    else (true, st.2.1, st.2.2.1, st.2.2.2)

private lemma foldl_const_range_succ {α : Type} (f : α → α) (k : ℕ) (s : α) :
    (List.range (k + 1)).foldl (fun st _ ↦ f st) s =
      (List.range k).foldl (fun st _ ↦ f st) (f s) := by
  have h1 : ∀ (l : List ℕ) (x : α), l.foldl (fun st _ ↦ f st) x = f^[l.length] x := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons _ tl ih =>
      intro x
      simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
      exact ih (f x)
  rw [h1, h1, List.length_range, List.length_range, Function.iterate_succ_apply]

private lemma walkDeg2Step_done (adj : List (List Bool)) (active : List Bool) (start : ℕ)
    (x : ℕ × ℕ × List ℕ) (k : ℕ) :
    (List.range k).foldl (fun st _ ↦ walkDeg2Step adj active start st) (true, x) = (true, x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [foldl_const_range_succ]
    simpa [walkDeg2Step] using ih

private lemma walkDeg2Step_fold_eq (adj : List (List Bool)) (active : List Bool) (start : ℕ) :
    ∀ (fuel prev cur : ℕ) (acc : List ℕ),
      ((List.range fuel).foldl (fun st _ ↦ walkDeg2Step adj active start st)
        (false, prev, cur, acc)).2.2 =
      walkDeg2Aux adj active start fuel prev cur acc
  | 0, _, _, _ => rfl
  | fuel + 1, prev, cur, acc => by
    rw [foldl_const_range_succ]
    change ((List.range fuel).foldl (fun st _ ↦ walkDeg2Step adj active start st)
      (if (cur == start) = true then (true, prev, start, acc)
       else if ((activeNeighbors adj active cur).length == 2) = true then
         let ns := activeNeighbors adj active cur
         let next := if ns.getD 0 0 == prev then ns.getD 1 0 else ns.getD 0 0
         (false, cur, next, cur :: acc)
       else (true, prev, cur, acc))).2.2 =
      walkDeg2Aux adj active start (fuel + 1) prev cur acc
    unfold walkDeg2Aux
    cases hcs : (cur == start) with
    | true =>
      simp only [↓reduceIte, walkDeg2Step_done]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : ((activeNeighbors adj active cur).length == 2) with
      | true =>
        simp only [↓reduceIte]
        exact walkDeg2Step_fold_eq adj active start fuel cur _ (cur :: acc)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, walkDeg2Step_done]

private lemma walkDeg2Step_fold_bounds (adj : List (List Bool)) (active : List Bool) (start M : ℕ)
    (hs : start ≤ M) (hn : adj.length ≤ M) :
    ∀ (l : List ℕ) (st : Bool × ℕ × ℕ × List ℕ),
      st.2.1 ≤ M → st.2.2.1 ≤ M → (∀ x ∈ st.2.2.2, x ≤ M) →
      let st' := l.foldl (fun s _ ↦ walkDeg2Step adj active start s) st
      st'.2.1 ≤ M ∧ st'.2.2.1 ≤ M ∧ st'.2.2.2.length ≤ st.2.2.2.length + l.length ∧
        (∀ x ∈ st'.2.2.2, x ≤ M)
  | [], st, h1, h2, h3 => ⟨h1, h2, by simp, h3⟩
  | _ :: xs, st, h1, h2, h3 => by
    simp only [List.foldl_cons]
    have hstep : let s := walkDeg2Step adj active start st
        s.2.1 ≤ M ∧ s.2.2.1 ≤ M ∧ s.2.2.2.length ≤ st.2.2.2.length + 1 ∧
        (∀ x ∈ s.2.2.2, x ≤ M) := by
      unfold walkDeg2Step
      dsimp only
      cases hd : st.1 with
      | true =>
        simp only [↓reduceIte]; exact ⟨h1, h2, by omega, h3⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hcs : (st.2.2.1 == start) with
        | true =>
          simp only [↓reduceIte]; exact ⟨h1, hs, by omega, h3⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h2n : ((activeNeighbors adj active st.2.2.1).length == 2) with
          | true =>
            simp only [↓reduceIte]
            have hns_le : ∀ i, (activeNeighbors adj active st.2.2.1).getD i 0 ≤ M := fun i ↦ by
              by_cases hi : i < (activeNeighbors adj active st.2.2.1).length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                have hr := List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hi)).1
                omega
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none]
                exact Nat.zero_le M
            refine ⟨h2, ?_, by simp, fun x hx ↦ ?_⟩
            · split_ifs <;> exact hns_le _
            · rcases List.mem_cons.mp hx with rfl | htl
              · exact h2
              · exact h3 x htl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨h1, h2, by omega, h3⟩
    obtain ⟨a, b, c, d⟩ := walkDeg2Step_fold_bounds adj active start M hs hn xs _ hstep.1 hstep.2.1
      hstep.2.2.2
    exact ⟨a, b, by simp only [List.length_cons]; omega, d⟩

private abbrev encWalkPar : (List (List Bool) × List Bool) × ℕ ↪ List Bool :=
  encPair (encPair encBoolMatrix (encList encBool)) encUnary

private abbrev encWalkState : Bool × ℕ × ℕ × List ℕ ↪ List Bool :=
  encPair encBool (encPair encUnary (encPair encUnary (encList encUnary)))

private theorem computableInPolyTime_walkDeg2Step :
    ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × (Bool × ℕ × ℕ × List ℕ) ↦
        walkDeg2Step p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair encWalkPar encWalkState) encWalkState := by
  unfold walkDeg2Step
  let E := encPair encWalkPar encWalkState
  have hpar : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × (Bool × ℕ × ℕ × List ℕ) ↦ p.1)
      E encWalkPar := fst encWalkPar encWalkState
  have hadj : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × (Bool × ℕ × ℕ × List ℕ) ↦ p.1.1.1)
      E encBoolMatrix := (fst encBoolMatrix _).comp ((fst _ encUnary).comp hpar)
  have hact : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × (Bool × ℕ × ℕ × List ℕ) ↦ p.1.1.2)
      E (encList encBool) := (snd encBoolMatrix _).comp ((fst _ encUnary).comp hpar)
  have hstart : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × (Bool × ℕ × ℕ × List ℕ) ↦ p.1.2)
      E encUnary := (snd _ encUnary).comp hpar
  have hst : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × (Bool × ℕ × ℕ × List ℕ) ↦ p.2)
      E encWalkState := snd encWalkPar encWalkState
  have hdone : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × (Bool × ℕ × ℕ × List ℕ) ↦ p.2.1)
      E encBool := (fst encBool _).comp hst
  have hprev : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × (Bool × ℕ × ℕ × List ℕ) ↦ p.2.2.1)
      E encUnary := (fst encUnary _).comp ((snd encBool _).comp hst)
  have hcur : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × (Bool × ℕ × ℕ × List ℕ) ↦ p.2.2.2.1)
      E encUnary := (fst encUnary _).comp ((snd encUnary _).comp ((snd encBool _).comp hst))
  have hacc : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × (Bool × ℕ × ℕ × List ℕ) ↦ p.2.2.2.2)
      E (encList encUnary) :=
        (snd encUnary _).comp ((snd encUnary _).comp ((snd encBool _).comp hst))
  have hns := computableInPolyTime_activeNeighbors' hadj hact hcur
  have hnext := ite (unary_beq (listGetDWithInput hns (const 0) 0) hprev)
    (listGetDWithInput hns (const 1) 0) (listGetDWithInput hns (const 0) 0)
  have hstep2 :=
    (const (encOut := encBool) false).prod
      (hcur.prod (hnext.prod ((cons encUnary).comp (hcur.prod hacc))))
  have hstop := (const (encOut := encBool) true).prod (hprev.prod (hcur.prod hacc))
  have hhit := (const (encOut := encBool) true).prod (hprev.prod (hstart.prod hacc))
  exact ite hdone hst
    (ite (unary_beq hcur hstart) hhit
      (ite (unary_beq ((length_list encUnary).comp hns) (const 2)) hstep2 hstop))

private theorem computableInPolyTime_walkDeg2Aux :
    ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦
        walkDeg2Aux p.1.1.1 p.1.1.2 p.1.2 p.1.1.1.length p.1.2 p.2 [])
      (encPair encWalkPar encUnary) (encPair encUnary (encList encUnary)) := by
  let E := encPair encWalkPar encUnary
  have hpar : ComputableInPolyTime (fun p : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦ p.1)
      E encWalkPar := fst encWalkPar encUnary
  have hadj : ComputableInPolyTime (fun p : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦ p.1.1.1)
      E encBoolMatrix := (fst encBoolMatrix _).comp ((fst _ encUnary).comp hpar)
  have hstart : ComputableInPolyTime (fun p : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦ p.1.2)
      E encUnary := (snd _ encUnary).comp hpar
  have hcur : ComputableInPolyTime (fun p : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦ p.2)
      E encUnary := snd encWalkPar encUnary
  have hlist := range.comp ((length_list (encList encBool)).comp hadj)
  have hinit : ComputableInPolyTime
      (fun p : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦ (false, p.1.2, p.2, ([] : List ℕ)))
      E encWalkState := (const false).prod (hstart.prod (hcur.prod (const [])))
  have hstep : ComputableInPolyTime
      (fun q : (((List (List Bool) × List Bool) × ℕ) × (Bool × ℕ × ℕ × List ℕ)) × ℕ ↦
        walkDeg2Step q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2)
      (encPair (encPair encWalkPar encWalkState) encUnary) encWalkState :=
    computableInPolyTime_walkDeg2Step.comp (fst (encPair encWalkPar encWalkState) encUnary)
  have hB : PolyBounded (fun p : ((List (List Bool) × List Bool) × ℕ) × ℕ ↦ (E p).length)
      (fun p ↦ 12 * ((E p).length + 1) ^ 2) :=
    PolyBounded.of_forall_le 12 2 fun _ ↦ le_rfl
  have hfold := foldlWith (encA := encUnary) (encB := encWalkState) (encL := encList encUnary)
    (encP := encWalkPar) (step := fun par st _ ↦ walkDeg2Step par.1.1 par.1.2 par.2 st)
    hpar hlist hinit hstep hB fun p i _ ↦ by
      set L := (E p).length
      have hn : p.1.1.1.length ≤ L := by
        have := list_length_le_encBoolMatrix p.1.1.1
        simp only [L, E, encWalkPar, length_encPair]; omega
      have hs : p.1.2 ≤ L := by
        simp only [L, E, encWalkPar, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hc : p.2 ≤ L := by
        simp only [L, E, encWalkPar, length_encPair, encUnary_apply, List.length_replicate]; omega
      obtain ⟨h1, h2, h3, h4⟩ := walkDeg2Step_fold_bounds p.1.1.1 p.1.1.2 p.1.2 L hs hn
        ((List.range p.1.1.1.length).take i) (false, p.1.2, p.2, []) hs hc (by simp)
      set st := ((List.range p.1.1.1.length).take i).foldl
        (fun s _ ↦ walkDeg2Step p.1.1.1 p.1.1.2 p.1.2 s) (false, p.1.2, p.2, [])
      have htake : ((List.range p.1.1.1.length).take i).length ≤ L := by
        have : ((List.range p.1.1.1.length).take i).length ≤ p.1.1.1.length := by simp
        omega
      have hacc := length_encList_unary_le st.2.2.2 h4
      simp only [List.length_nil, zero_add] at h3
      simp only [encWalkState, length_encPair, encBool_apply, List.length_singleton,
        encUnary_apply, List.length_replicate, Function.comp_apply]
      nlinarith
  exact hfold.snd'.snd'.of_enc_eq fun p ↦ by
    apply congrArg
    exact (walkDeg2Step_fold_eq p.1.1.1 p.1.1.2 p.1.2 p.1.1.1.length p.1.2 p.2 []).symm

private theorem computableInPolyTime_traceLeafCycleFrom :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List Bool) × ℕ ↦ traceLeafCycleFrom p.1.1 p.1.2 p.2)
      encWalkPar (encOption (encPair encUnary (encList encUnary))) := by
  have hadj : ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × ℕ ↦ p.1.1)
      encWalkPar encBoolMatrix := (fst encBoolMatrix _).comp (fst _ _)
  have hact : ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × ℕ ↦ p.1.2)
      encWalkPar (encList encBool) := (snd encBoolMatrix _).comp (fst _ _)
  have hu : ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × ℕ ↦ p.2)
      encWalkPar encUnary := snd _ _
  have hns := computableInPolyTime_activeNeighbors' hadj hact hu
  have hn₁ := listGetDWithInput hns (const 0) 0
  have hn₂ := listGetDWithInput hns (const 1) 0
  have hr₁ := computableInPolyTime_walkDeg2Aux.comp ((id' (encIn := encWalkPar)).prod hn₁)
  have hr₂ := computableInPolyTime_walkDeg2Aux.comp ((id' (encIn := encWalkPar)).prod hn₂)
  have hr₁rev := (listReverse encUnary).comp hr₁.snd'
  have hr₂rev := (listReverse encUnary).comp hr₂.snd'
  have hvs := (listAppend encUnary).comp (hr₁.snd'.prod ((cons encUnary).comp (hu.prod hr₂rev)))
  have hbr1 := ite_decide
    (unary_le.comp ((const 2).prod ((length_list encUnary).comp hr₁.snd')))
    ((optionSome (encPair encUnary (encList encUnary))).comp (hu.prod hr₁rev))
    (const none)
  have hbr2 := ite (unary_beq hr₁.fst' hr₂.fst')
    (ite_decide (unary_le.comp ((const 2).prod ((length_list encUnary).comp hvs)))
      ((optionSome (encPair encUnary (encList encUnary))).comp (hr₁.fst'.prod hvs))
      (const none))
    (const none)
  exact (ite (listGetDWithInput hact hu false)
    (ite (unary_beq ((length_list encUnary).comp hns) (const 2))
      (ite (unary_beq hr₁.fst' hu) hbr1 hbr2)
      (const none))
    (const none)).of_enc_eq fun p ↦ congrArg _ (by
      rw [traceLeafCycleFrom_eq]
      dsimp only [Function.comp_apply])

private theorem computableInPolyTime_findLeafCycle :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool ↦ findLeafCycle p.1 p.2)
      (encPair encBoolMatrix (encList encBool))
      (encOption (encPair encUnary (encList encUnary))) :=
  (computableInPolyTime_findSomeWithInput
    (f := fun (p : List (List Bool) × List Bool) (u : ℕ) ↦ traceLeafCycleFrom p.1 p.2 u)
    (range.comp ((length_list (encList encBool)).comp (fst encBoolMatrix (encList encBool))))
    computableInPolyTime_traceLeafCycleFrom).of_enc_eq fun p ↦
    congrArg _ (findLeafCycle_eq p.1 p.2).symm

private theorem computableInPolyTime_deactivateList :
    ComputableInPolyTime (fun p : List Bool × List ℕ ↦ deactivateList p.1 p.2)
      (encPair (encList encBool) (encList encUnary)) (encList encBool) := by
  let E := encPair (encList encBool) (encList encUnary)
  have hstep : ComputableInPolyTime (fun q : List Bool × ℕ ↦ q.1.set q.2 false)
      (encPair (encList encBool) encUnary) (encList encBool) :=
    computableInPolyTime_listSetWithInput false (fst (encList encBool) encUnary)
      (snd (encList encBool) encUnary) (const false)
  have hB : PolyBounded (fun p : List Bool × List ℕ ↦ (E p).length)
      (fun p ↦ 3 * (E p).length) :=
    PolyBounded.of_forall_le 3 1 fun _ ↦ by simp only [pow_one]; omega
  have hfold : ComputableInPolyTime
      (fun p : List Bool × List ℕ ↦ p.2.foldl (fun a v ↦ a.set v false) p.1)
      E (encList encBool) := by
    refine foldl' (encA := encUnary) (encB := encList encBool) (encL := encList encUnary)
      (snd (encList encBool) (encList encUnary)) (fst (encList encBool) (encList encUnary))
      hstep hB fun p i _ ↦ ?_
    have hlen : (((p.2.take i).foldl (fun a v ↦ a.set v false) p.1)).length = p.1.length := by
      rw [← deactivateList_eq]; exact length_deactivateList p.1 (p.2.take i)
    have hcode := length_encList_bool_le ((p.2.take i).foldl (fun a v ↦ a.set v false) p.1)
    have h1 : p.1.length ≤ (E p).length := by
      have := SizedListEncoding.length_le (encA := encBool) (encL := encList encBool) p.1
      simp only [E, length_encPair]; omega
    omega
  exact hfold.of_enc_eq fun p ↦ congrArg _ (deactivateList_eq p.1 p.2).symm

private theorem computableInPolyTime_cactusPeelStep :
    ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × (List Bool × List DPTable) ↦
        cactusPeelStep p.1.1 p.1.2 p.2)
      (encPair (encPair encBoolMatrix encUnary) encPeelState) encPeelState := by
  let E := encPair (encPair encBoolMatrix encUnary) encPeelState
  have hadj : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × (List Bool × List DPTable) ↦
      p.1.1) E encBoolMatrix := (fst encBoolMatrix encUnary).comp (fst _ _)
  have hr : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × (List Bool × List DPTable) ↦
      p.1.2) E encUnary := (snd encBoolMatrix encUnary).comp (fst _ _)
  have hst : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × (List Bool × List DPTable) ↦
      p.2) E encPeelState := snd _ _
  have hact : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × (List Bool × List DPTable) ↦
      p.2.1) E (encList encBool) := (fst (encList encBool) _).comp hst
  have htabs : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × (List Bool × List DPTable) ↦
      p.2.2) E (encList encDPTable) := (snd (encList encBool) _).comp hst
  have hn : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × (List Bool × List DPTable) ↦
      p.1.1.length) E encUnary := (length_list (encList encBool)).comp hadj
  have hleaf : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × (List Bool × List DPTable) ↦ findLeafVertex p.1.1 p.2.1)
      E (encOption (encPair encUnary encUnary)) :=
    computableInPolyTime_findLeafVertex.comp (hadj.prod hact)
  have hcyc : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × (List Bool × List DPTable) ↦ findLeafCycle p.1.1 p.2.1)
      E (encOption (encPair encUnary (encList encUnary))) :=
    computableInPolyTime_findLeafCycle.comp (hadj.prod hact)
  let Q1 := encPair E (encPair encUnary encUnary)
  have hleafSome : ComputableInPolyTime
      (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × ℕ) ↦
        let tU := q.1.2.2.getD q.2.1 (initVertexTable q.1.1.2 q.2.1)
        let tP := q.1.2.2.getD q.2.2 (initVertexTable q.1.1.2 q.2.2)
        let tP' := combinePointTable q.1.1.1.length q.1.1.2 tP
          (shiftEdgeTable q.1.1.1.length q.1.1.2 tU)
        (q.1.2.1.set q.2.1 false, q.1.2.2.set q.2.2 tP')) Q1 encPeelState := by
    have hq1 : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × ℕ) ↦ q.1) Q1 E :=
      fst E (encPair encUnary encUnary)
    have hnQ : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × ℕ) ↦ q.1.1.1.length)
        Q1 encUnary := hn.comp hq1
    have hrQ : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × ℕ) ↦ q.1.1.2)
        Q1 encUnary := hr.comp hq1
    have hactQ : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × ℕ) ↦ q.1.2.1)
        Q1 (encList encBool) := hact.comp hq1
    have htabsQ : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × ℕ) ↦ q.1.2.2)
        Q1 (encList encDPTable) := htabs.comp hq1
    have huQ : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × ℕ) ↦ q.2.1)
        Q1 encUnary := (fst encUnary encUnary).comp (snd E (encPair encUnary encUnary))
    have hpQ : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × ℕ) ↦ q.2.2)
        Q1 encUnary := (snd encUnary encUnary).comp (snd E (encPair encUnary encUnary))
    have htU := computableInPolyTime_getTableOrInit' hrQ huQ htabsQ
    have htP := computableInPolyTime_getTableOrInit' hrQ hpQ htabsQ
    have hsh : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × ℕ) ↦
          shiftEdgeTable q.1.1.1.length q.1.1.2
            (q.1.2.2.getD q.2.1 (initVertexTable q.1.1.2 q.2.1)))
        Q1 encDPTable :=
      (computableInPolyTime_shiftEdgeTable.comp ((hnQ.prod hrQ).prod htU)).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    have htP' : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × ℕ) ↦
          combinePointTable q.1.1.1.length q.1.1.2
            (q.1.2.2.getD q.2.2 (initVertexTable q.1.1.2 q.2.2))
            (shiftEdgeTable q.1.1.1.length q.1.1.2
              (q.1.2.2.getD q.2.1 (initVertexTable q.1.1.2 q.2.1))))
        Q1 encDPTable :=
      (computableInPolyTime_combinePointTable.comp ((hnQ.prod hrQ).prod (htP.prod hsh))).of_enc_eq
        fun _ ↦ congrArg _ (by dsimp only [Function.comp_apply])
    exact (computableInPolyTime_listSetWithInput false hactQ huQ (const false)).prod
      (computableInPolyTime_listSetWithInput ([], []) htabsQ hpQ htP')
  let Q2 := encPair E (encPair encUnary (encList encUnary))
  have hcycSome : ComputableInPolyTime
      (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × List ℕ) ↦
        let tC := peelCycleTable q.1.1.1.length q.1.1.2 q.2.2 q.1.2.2
        let tP := q.1.2.2.getD q.2.1 (initVertexTable q.1.1.2 q.2.1)
        let tP' := combinePointTable q.1.1.1.length q.1.1.2 tP tC
        (deactivateList q.1.2.1 q.2.2, q.1.2.2.set q.2.1 tP')) Q2 encPeelState := by
    have hq2 : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × List ℕ) ↦ q.1) Q2 E :=
      fst E (encPair encUnary (encList encUnary))
    have hnQ : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × List ℕ) ↦
          q.1.1.1.length) Q2 encUnary := hn.comp hq2
    have hrQ : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × List ℕ) ↦ q.1.1.2)
        Q2 encUnary := hr.comp hq2
    have hactQ : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × List ℕ) ↦ q.1.2.1)
        Q2 (encList encBool) := hact.comp hq2
    have htabsQ : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × List ℕ) ↦ q.1.2.2)
        Q2 (encList encDPTable) := htabs.comp hq2
    have hpQ : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × List ℕ) ↦ q.2.1)
        Q2 encUnary :=
      (fst encUnary (encList encUnary)).comp (snd E (encPair encUnary (encList encUnary)))
    have hvsQ : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × List ℕ) ↦ q.2.2)
        Q2 (encList encUnary) :=
      (snd encUnary (encList encUnary)).comp (snd E (encPair encUnary (encList encUnary)))
    have htC : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × List ℕ) ↦
          peelCycleTable q.1.1.1.length q.1.1.2 q.2.2 q.1.2.2) Q2 encDPTable :=
      (computableInPolyTime_peelCycleTable.comp (((hnQ.prod hrQ).prod hvsQ).prod htabsQ)).of_enc_eq
        fun _ ↦ congrArg _ (by dsimp only [Function.comp_apply])
    have htP := computableInPolyTime_getTableOrInit' hrQ hpQ htabsQ
    have htP' : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × (ℕ × List ℕ) ↦
          combinePointTable q.1.1.1.length q.1.1.2
            (q.1.2.2.getD q.2.1 (initVertexTable q.1.1.2 q.2.1))
            (peelCycleTable q.1.1.1.length q.1.1.2 q.2.2 q.1.2.2)) Q2 encDPTable :=
      (computableInPolyTime_combinePointTable.comp ((hnQ.prod hrQ).prod (htP.prod htC))).of_enc_eq
        fun _ ↦ congrArg _ (by dsimp only [Function.comp_apply])
    exact (computableInPolyTime_deactivateList.comp (hactQ.prod hvsQ)).prod
      (computableInPolyTime_listSetWithInput ([], []) htabsQ hpQ htP')
  have hcycElim := optionElimWithInput
    (body := fun (p : (List (List Bool) × ℕ) × (List Bool × List DPTable)) (pv : ℕ × List ℕ) ↦
      let tC := peelCycleTable p.1.1.length p.1.2 pv.2 p.2.2
      let tP := p.2.2.getD pv.1 (initVertexTable p.1.2 pv.1)
      let tP' := combinePointTable p.1.1.length p.1.2 tP tC
      (deactivateList p.2.1 pv.2, p.2.2.set pv.1 tP'))
    hcyc hst hcycSome
  have hleafElim := optionElimWithInput
    (body := fun (p : (List (List Bool) × ℕ) × (List Bool × List DPTable)) (up : ℕ × ℕ) ↦
      let tU := p.2.2.getD up.1 (initVertexTable p.1.2 up.1)
      let tP := p.2.2.getD up.2 (initVertexTable p.1.2 up.2)
      let tP' := combinePointTable p.1.1.length p.1.2 tP
        (shiftEdgeTable p.1.1.length p.1.2 tU)
      (p.2.1.set up.1 false, p.2.2.set up.2 tP'))
    hleaf hcycElim hleafSome
  have hcnt := unary_le.comp ((countWithInput hact (const true)).prod (const 1))
  exact (ite_decide hcnt hst hleafElim).of_enc_eq fun p ↦ by
    apply congrArg
    rw [cactusPeelStep_eq]
    dsimp only [Function.comp_apply]
    by_cases h1 : p.2.1.count true ≤ 1
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      cases findLeafVertex p.1.1 p.2.1 with
      | some up => rfl
      | none =>
        dsimp only [Option.elim_none]
        cases findLeafCycle p.1.1 p.2.1 <;> rfl

private lemma findLeafVertex_bounds {adj : List (List Bool)} {act : List Bool} {u p : ℕ}
    (h : findLeafVertex adj act = some (u, p)) :
    u ≤ adj.length ∧ p ≤ adj.length := by
  rw [findLeafVertex_eq] at h
  obtain ⟨u', hu'_mem, hsome⟩ := List.exists_of_findSome?_eq_some h
  have hu'_lt : u' < adj.length := List.mem_range.mp hu'_mem
  dsimp only at hsome
  split_ifs at hsome with h1 h2
  injection hsome with hpair
  injection hpair with hu_eq hp_eq
  subst hu_eq hp_eq
  refine ⟨Nat.le_of_lt hu'_lt, ?_⟩
  have hlen : (activeNeighbors adj act u').length = 1 := by simpa using h2
  have h0 : 0 < (activeNeighbors adj act u').length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
  exact Nat.le_of_lt (List.mem_range.mp (List.mem_filter.mp (List.getElem_mem h0)).1)

private lemma findLeafCycle_bounds {adj : List (List Bool)} {act : List Bool} {p : ℕ} {vs : List ℕ}
    (h : findLeafCycle adj act = some (p, vs)) :
    p ≤ adj.length ∧ ∀ v ∈ vs, v ≤ adj.length := by
  rw [findLeafCycle_eq] at h
  obtain ⟨u, hu_mem, hsome⟩ := List.exists_of_findSome?_eq_some h
  have hu_lt : u < adj.length := List.mem_range.mp hu_mem
  rw [traceLeafCycleFrom_eq] at hsome
  dsimp only at hsome
  have hns_le : ∀ i, (activeNeighbors adj act u).getD i 0 ≤ adj.length := fun i ↦ by
    by_cases hi : i < (activeNeighbors adj act u).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact Nat.le_of_lt (List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hi)).1)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
        Option.getD_none]; exact Nat.zero_le _
  have hwb1 := walkDeg2Step_fold_bounds adj act u adj.length (Nat.le_of_lt hu_lt) le_rfl
    (List.range adj.length) (false, u, (activeNeighbors adj act u).getD 0 0, [])
    (Nat.le_of_lt hu_lt) (hns_le 0) (by simp)
  have hwb2 := walkDeg2Step_fold_bounds adj act u adj.length (Nat.le_of_lt hu_lt) le_rfl
    (List.range adj.length) (false, u, (activeNeighbors adj act u).getD 1 0, [])
    (Nat.le_of_lt hu_lt) (hns_le 1) (by simp)
  dsimp only at hwb1 hwb2
  rw [walkDeg2Step_fold_eq] at hwb1 hwb2
  split_ifs at hsome with hact hdeg hloop hlen1 hsame hlen2
  · injection hsome with hp; injection hp with hp_eq hvs_eq; subst hp_eq hvs_eq
    exact ⟨Nat.le_of_lt hu_lt, fun v hv ↦ hwb1.2.2.2 v (List.mem_reverse.mp hv)⟩
  · injection hsome with hp; injection hp with hp_eq hvs_eq; subst hp_eq hvs_eq
    refine ⟨hwb1.2.1, fun v hv ↦ ?_⟩
    rcases List.mem_append.mp hv with h1 | h2
    · exact hwb1.2.2.2 v h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact Nat.le_of_lt hu_lt
      · exact hwb2.2.2.2 v (List.mem_reverse.mp h3)

private lemma cactusPeelStep_hardBounds (adj : List (List Bool)) (r : ℕ)
    (st : List Bool × List DPTable)
    (h1 : st.1.length = adj.length) (h2 : st.2.length = adj.length)
    (h3 : ∀ t ∈ st.2, TableHardBound adj.length r t) :
    let st' := cactusPeelStep adj r st
    st'.1.length = adj.length ∧ st'.2.length = adj.length ∧
      ∀ t ∈ st'.2, TableHardBound adj.length r t := by
  have hget : ∀ v ≤
    adj.length, TableHardBound adj.length r (st.2.getD v (initVertexTable r v)) := by
    intro v hv
    by_cases hlt : v < st.2.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact h3 _ (List.getElem_mem hlt)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
      Option.getD_none]
      exact tableHardBound_init hv
  have hset : ∀ (p : ℕ) (t' : DPTable), TableHardBound adj.length r t' →
      ∀ t ∈ st.2.set p t', TableHardBound adj.length r t := by
    intro p t' ht' t ht
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ht
    rw [List.getElem_set] at heq
    split_ifs at heq
    · exact heq ▸ ht'
    · exact heq ▸ h3 _ (List.getElem_mem (by simpa using hi))
  rw [cactusPeelStep_eq]
  dsimp only
  split_ifs
  · exact ⟨h1, h2, h3⟩
  · cases hl : findLeafVertex adj st.1 with
    | some up =>
      dsimp only
      obtain ⟨hu, hp⟩ := findLeafVertex_bounds hl
      have htP' := tableHardBound_combine (hget up.2 hp) (tableHardBound_shift (hget up.1 hu))
      exact ⟨by simp [h1], by simp [h2], hset up.2 _ htP'⟩
    | none =>
      dsimp only
      cases hc : findLeafCycle adj st.1 with
      | some pvs =>
        dsimp only
        obtain ⟨hp, hvs⟩ := findLeafCycle_bounds hc
        have htC := tableHardBound_peelCycle hvs h3
        have htP' := tableHardBound_combine (hget pvs.1 hp) htC
        exact ⟨by rw [length_deactivateList, h1], by simp [h2], hset pvs.1 _ htP'⟩
      | none => exact ⟨h1, h2, h3⟩

private lemma cactusPeelStep_fold_hardBounds (adj : List (List Bool)) (r : ℕ) :
    ∀ (l : List ℕ) (st : List Bool × List DPTable),
      st.1.length = adj.length → st.2.length = adj.length →
      (∀ t ∈ st.2, TableHardBound adj.length r t) →
      let st' := l.foldl (fun s _ ↦ cactusPeelStep adj r s) st
      st'.1.length = adj.length ∧ st'.2.length = adj.length ∧
        ∀ t ∈ st'.2, TableHardBound adj.length r t
  | [], st, h1, h2, h3 => ⟨h1, h2, h3⟩
  | _ :: xs, st, h1, h2, h3 => by
    simp only [List.foldl_cons]
    obtain ⟨a, b, c⟩ := cactusPeelStep_hardBounds adj r st h1 h2 h3
    exact cactusPeelStep_fold_hardBounds adj r xs _ a b c

/-- Post-processing of the `cactusRDomList` final state `(active, tables)`. -/
private def cactusRDomPost (n r : ℕ) (finalSt : List Bool × List DPTable) : DPEntry :=
  match (List.range n).find? fun u ↦ finalSt.1.getD u false with
  | some root => getEntry n (finalSt.2.getD root (initVertexTable r root)).1 0
  | none => infEntry n

private theorem computableInPolyTime_cactusRDomPost :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List DPTable) ↦ cactusRDomPost p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encPeelState) encDPEntry := by
  let Q := encPair (encPair encUnary encUnary) encPeelState
  have hn :
      ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List DPTable) ↦ p.1.1) Q encUnary :=
    (fst encUnary encUnary).comp (fst _ _)
  have hr :
      ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List DPTable) ↦ p.1.2) Q encUnary :=
    (snd encUnary encUnary).comp (fst _ _)
  have hst : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List DPTable) ↦ p.2)
      Q encPeelState := snd _ _
  have hact : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List DPTable) ↦ p.2.1)
      Q (encList encBool) := (fst (encList encBool) _).comp hst
  have htabs : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List DPTable) ↦ p.2.2)
      Q (encList encDPTable) := (snd (encList encBool) _).comp hst
  have hfind : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List DPTable) ↦
        (List.range p.1.1).find? fun u ↦ p.2.1.getD u false) Q (encOption encUnary) :=
    findWithInput (range.comp hn)
      (listGetDWithInput (hact.comp (fst Q encUnary)) (snd Q encUnary) false)
  have hsome : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List DPTable)) × ℕ ↦
        getEntry q.1.1.1 (q.1.2.2.getD q.2 (initVertexTable q.1.1.2 q.2)).1 0)
      (encPair Q encUnary) encDPEntry :=
    computableInPolyTime_getEntry' (hn.comp (fst Q encUnary))
      (computableInPolyTime_getTableOrInit' (hr.comp (fst Q encUnary)) (snd Q encUnary)
        (htabs.comp (fst Q encUnary))).fst' (const 0)
  have helim := optionElimWithInput
    (body := fun (p : (ℕ × ℕ) × (List Bool × List DPTable)) (root : ℕ) ↦
      getEntry p.1.1 (p.2.2.getD root (initVertexTable p.1.2 root)).1 0)
    hfind (computableInPolyTime_infEntry' hn) hsome
  exact helim.of_enc_eq fun p ↦ congrArg _ (by
    unfold cactusRDomPost
    cases (List.range p.1.1).find? _ <;> rfl)

private theorem computableInPolyTime_cactusRDomList :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ cactusRDomList p.1 p.2)
      (encPair encBoolMatrix encUnary) encDPEntry := by
  let E := encPair encBoolMatrix encUnary
  have hadj : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.1) E encBoolMatrix :=
    fst encBoolMatrix encUnary
  have hr : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.2) E encUnary :=
    snd encBoolMatrix encUnary
  have hn : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.1.length) E encUnary :=
    (length_list (encList encBool)).comp hadj
  have hrange : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ List.range p.1.length)
      E (encList encUnary) := range.comp hn
  have hinitAct := computableInPolyTime_listReplicateConst (encA := encBool) true hn
  have hinitTabs := mapWithInput
    (f := fun (p : List (List Bool) × ℕ) (i : ℕ) ↦ initVertexTable p.2 i)
    hrange (computableInPolyTime_initVertexTable' (hr.comp (fst E encUnary)) (snd E encUnary))
  have hstep : ComputableInPolyTime
      (fun q : ((List (List Bool) × ℕ) × (List Bool × List DPTable)) × ℕ ↦
        cactusPeelStep q.1.1.1 q.1.1.2 q.1.2)
      (encPair (encPair E encPeelState) encUnary) encPeelState :=
    computableInPolyTime_cactusPeelStep.comp (fst (encPair E encPeelState) encUnary)
  have hB : PolyBounded (fun p : List (List Bool) × ℕ ↦ (E p).length)
      (fun p ↦ 120 * ((E p).length + 1) ^ 4) :=
    PolyBounded.of_forall_le 120 4 fun _ ↦ le_rfl
  have hfold := foldlWith (encA := encUnary) (encB := encPeelState) (encL := encList encUnary)
    (encP := E) (step := fun par st _ ↦ cactusPeelStep par.1 par.2 st)
    id' hrange (hinitAct.prod hinitTabs) hstep hB fun p i _ ↦ by
      set L := (E p).length
      have hn_le : p.1.length ≤ L := by
        have := list_length_le_encBoolMatrix p.1; simp only [L, E, length_encPair]; omega
      have hr_le : p.2 ≤ L := by
        simp only [L, E, length_encPair, encUnary_apply, List.length_replicate]; omega
      obtain ⟨h1, h2, h3⟩ := cactusPeelStep_fold_hardBounds p.1 p.2 ((List.range p.1.length).take i)
        (List.replicate p.1.length true, (List.range p.1.length).map fun j ↦ initVertexTable p.2 j)
        (by simp) (by simp) fun t ht ↦ by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
          exact tableHardBound_init (Nat.le_of_lt (List.mem_range.mp hj))
      set st := ((List.range p.1.length).take i).foldl (fun s _ ↦ cactusPeelStep p.1 p.2 s)
        (List.replicate p.1.length true, (List.range p.1.length).map fun j ↦ initVertexTable p.2 j)
      have hs1 : (encList encBool st.1).length ≤ 3 * L := by
        have := length_encList_bool_le st.1; omega
      have htab_each : ∀ t ∈ st.2, (encDPTable t).length ≤ 30 * (L + 1) ^ 3 := by
        intro t ht
        have hsb := length_encDPTable_of_softBound (tableHardBound_to_softBound (h3 t ht))
        have hle_B : (p.1.length + 1) * (2 * p.1.length + 1) ≤ 3 * (L + 1) ^ 2 := by nlinarith
        have hle_f : 2 * (2 * (p.1.length + 1) + 1 + (p.1.length + 1) * (2 * p.1.length + 1)) + 1 ≤
            9 * (L + 1) ^ 2 + 1 := by nlinarith
        have hle_prod : (p.2 + 1) *
            (2 * (2 * (p.1.length + 1) + 1 + (p.1.length + 1) * (2 * p.1.length + 1)) + 1) ≤
            (L + 1) * (9 * (L + 1) ^ 2 + 1) := Nat.mul_le_mul (by omega) hle_f
        nlinarith
      have hs2 : (encList encDPTable st.2).length ≤ L * (60 * (L + 1) ^ 3 + 1) := by
        have hlen_l := length_encList_le encDPTable st.2 htab_each
        have h60 : 2 * (30 * (L + 1) ^ 3) + 1 = 60 * (L + 1) ^ 3 + 1 := by ring
        rw [h2, h60] at hlen_l
        exact hlen_l.trans (Nat.mul_le_mul_right _ hn_le)
      simp only [encPeelState, length_encPair]
      have hpow : (L + 1) ^ 4 = (L + 1) * (L + 1) ^ 3 := by ring
      have hcube : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) (Nat.succ_pos L)
      have hhs2 : L * (60 * (L + 1) ^ 3 + 1) ≤ 61 * (L + 1) ^ 4 := by
        calc L * (60 * (L + 1) ^ 3 + 1)
            ≤ (L + 1) * (61 * (L + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
          _ = 61 * (L + 1) ^ 4 := by rw [hpow]; ring
      have hlin : 2 * (3 * L) + 1 ≤ 7 * (L + 1) ^ 4 := by nlinarith
      omega
  exact (computableInPolyTime_cactusRDomPost.comp ((hn.prod hr).prod hfold)).of_enc_eq fun p ↦
    congrArg _ (by
      dsimp only [Function.comp_apply]
      rw [cactusRDomList_eq]
      unfold cactusRDomPost
      rfl)

private theorem computableInPolyTime_cactusBurnApproxList :
    ComputableInPolyTime cactusBurnApproxList encBoolMatrix (encList encUnary) := by
  have hrange : ComputableInPolyTime (fun adj : List (List Bool) ↦ List.range adj.length)
      encBoolMatrix (encList encUnary) :=
    range.comp (length_list (encList encBool))
  have hbody : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        let b := p.2 + 1
        let res := cactusRDomList p.1 (b - 1)
        if res.1 ≤ b then some (res.2 ++ List.replicate (b - 1) 0) else none)
      (encPair encBoolMatrix encUnary) (encOption (encList encUnary)) := by
    have hb : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.2 + 1)
        (encPair encBoolMatrix encUnary) encUnary :=
      unary_add.comp ((snd encBoolMatrix encUnary).prod (const 1))
    have hbm1 : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.2 + 1 - 1)
        (encPair encBoolMatrix encUnary) encUnary :=
      unary_sub.comp (hb.prod (const 1))
    have hres : ComputableInPolyTime
        (fun p : List (List Bool) × ℕ ↦ cactusRDomList p.1 (p.2 + 1 - 1))
        (encPair encBoolMatrix encUnary) encDPEntry :=
      (computableInPolyTime_cactusRDomList.comp
        ((fst encBoolMatrix encUnary).prod hbm1)).of_enc_eq fun _ ↦
        congrArg _ (by dsimp only [Function.comp_apply])
    have hcond : ComputableInPolyTime
        (fun p : List (List Bool) × ℕ ↦ decide ((cactusRDomList p.1 (p.2 + 1 - 1)).1 ≤ p.2 + 1))
        (encPair encBoolMatrix encUnary) encBool :=
      unary_le.comp (hres.fst'.prod hb)
    have hrep : ComputableInPolyTime
        (fun p : List (List Bool) × ℕ ↦ List.replicate (p.2 + 1 - 1) 0)
        (encPair encBoolMatrix encUnary) (encList encUnary) :=
      computableInPolyTime_listReplicateConst 0 hbm1
    have hseq : ComputableInPolyTime
        (fun p : List (List Bool) × ℕ ↦
          (cactusRDomList p.1 (p.2 + 1 - 1)).2 ++ List.replicate (p.2 + 1 - 1) 0)
        (encPair encBoolMatrix encUnary) (encList encUnary) :=
      (listAppend encUnary).comp (hres.snd'.prod hrep)
    exact ite_decide hcond ((optionSome (encList encUnary)).comp hseq) (const none)
  have hfs := computableInPolyTime_findSomeWithInput
    (f := fun adj k ↦
      let b := k + 1
      let res := cactusRDomList adj (b - 1)
      if res.1 ≤ b then some (res.2 ++ List.replicate (b - 1) 0) else none)
    hrange hbody
  have helim := optionElimWithInput (body := fun _ seq ↦ seq) hfs hrange (snd _ _)
  exact helim.of_enc_eq fun adj ↦ congrArg _ (by
    rw [cactusBurnApproxList_eq]
    dsimp only
    cases (List.range adj.length).findSome? _ <;> rfl)

/-- Polynomial-time certificate for **Theorem 1** on `UGraphInstance`. -/
theorem computableInPolyTime_cactusBurnApprox :
    ComputableInPolyTime (fun G : UGraphInstance ↦
      cactusBurnApproxList (ugraphInstanceToAdj G)) encUGraph (encList encUnary) :=
  computableInPolyTime_cactusBurnApproxList.comp computableInPolyTime_ugraphInstanceToAdj

end PolyTimeCactusApprox

/-! ### Headline Polynomial-Time Theorem 1 on `UGraphInstance` & Non-Vacuity Witness -/

section HeadlineCactus

/-- **Theorem 1 (`main.tex:369-371`, polynomial-time form)**:
there exists a polynomial-time computable function `f : UGraphInstance → List ℕ` (with respect to
`encUGraph` and `encList encUnary`) that, on every nonempty finite connected cactus graph
`G : UGraphInstance`, outputs a valid burning sequence of length at most `2 * b(G) - 1`, hence at
most `(11 * b(G)) / 4` and at most `2.75 * b(G)`. -/
theorem exists_polyTime_cactus_approx_275 :
    ∃ f : UGraphInstance → List ℕ,
      ComputableInPolyTime f encUGraph (encList encUnary) ∧
      ∀ (G : UGraphInstance), 1 ≤ G.n → G.graph.Connected → IsCactus G.graph →
        let seq := f G
        (∀ x ∈ seq, x < G.n) ∧
        (∃ hlt : ∀ i : Fin seq.length, seq[i.val] < G.n,
          G.graph.IsBurningSeq seq.length
            (fun i : Fin seq.length ↦ (⟨seq[i.val], hlt i⟩ : Fin G.n))) ∧
        seq.length ≤ 2 * G.graph.burningNumber - 1 ∧
        seq.length ≤ (11 * G.graph.burningNumber) / 4 ∧
        (seq.length : ℝ) ≤ (2.75 : ℝ) * (G.graph.burningNumber : ℝ) := by
  refine ⟨fun G ↦ cactusBurnApproxList (ugraphInstanceToAdj G),
    computableInPolyTime_cactusBurnApprox, fun G hn hconn hC ↦ ?_⟩
  have hadj := matchesAdjMatrix_ugraphInstanceToAdj G
  have hspec := cactusBurnApproxList_spec hconn hC hadj hn
  have h275 := cactusBurnApproxList_length_le_275 hconn hC hadj hn
  exact ⟨hspec.1, hspec.2.1, hspec.2.2, h275.1, h275.2⟩

/-- A non-degenerate 5-vertex bowtie cactus: two triangles `{0, 1, 2}` and `{0, 3, 4}` sharing the
cut-vertex `0` (neither a tree nor a single cycle). -/
private abbrev witnessBowtieInst : UGraphInstance where
  n := 5
  adj a b :=
    (a.val == 0 && b.val == 1) || (a.val == 1 && b.val == 0) ||
    (a.val == 1 && b.val == 2) || (a.val == 2 && b.val == 1) ||
    (a.val == 2 && b.val == 0) || (a.val == 0 && b.val == 2) ||
    (a.val == 0 && b.val == 3) || (a.val == 3 && b.val == 0) ||
    (a.val == 3 && b.val == 4) || (a.val == 4 && b.val == 3) ||
    (a.val == 4 && b.val == 0) || (a.val == 0 && b.val == 4)
  symm a b := by fin_cases a <;> fin_cases b <;> decide
  loopless a := by fin_cases a <;> decide

/-- Non-vacuity witness for **Theorem 1**: there exists a non-degenerate `5`-vertex connected
bowtie cactus `G` (containing two distinct triangles sharing cut-vertex `0`, so neither a tree nor a
single cycle) with `1 ≤ G.n`, `G.graph.Connected`, `IsCactus G.graph`, and
`2 ≤ G.graph.burningNumber`. -/
theorem witness_nontrivial_cactus :
    ∃ G : UGraphInstance,
      G.n = 5 ∧
      1 ≤ G.n ∧
      G.graph.Connected ∧
      IsCactus G.graph ∧
      ¬ G.graph.IsTree ∧
      2 ≤ G.graph.burningNumber := by
  refine ⟨witnessBowtieInst, rfl, by decide, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    have h01 : witnessBowtieInst.graph.Adj 0 1 := by simp [witnessBowtieInst]
    have h02 : witnessBowtieInst.graph.Adj 0 2 := by simp [witnessBowtieInst]
    have h03 : witnessBowtieInst.graph.Adj 0 3 := by simp [witnessBowtieInst]
    have h04 : witnessBowtieInst.graph.Adj 0 4 := by simp [witnessBowtieInst]
    have hto0 : ∀ w : Fin 5, witnessBowtieInst.graph.Reachable w 0 := fun w ↦ by
      fin_cases w
      · exact .refl _
      · exact h01.symm.reachable
      · exact h02.symm.reachable
      · exact h03.symm.reachable
      · exact h04.symm.reachable
    exact (hto0 u).trans (hto0 v).symm
  · rw [isCactus_iff]
    have hside : ∀ {u : Fin 5} (c : witnessBowtieInst.graph.Walk u u), c.IsCycle →
        (∀ x ∈ c.support, x = 0 ∨ x = 1 ∨ x = 2) ∨ (∀ x ∈ c.support, x = 0 ∨ x = 3 ∨ x = 4) := by
      intro u c hc
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨x, hx_mem, hx0, hx1, hx2⟩, ⟨y, hy_mem, hy0, hy3, hy4⟩⟩ := hboth
      have hx_wing : x = 3 ∨ x = 4 := by fin_cases x <;> simp_all
      have hy_wing : y = 1 ∨ y = 2 := by fin_cases y <;> simp_all
      have hsep : ∀ {a b : Fin 5} (w : witnessBowtieInst.graph.Walk a b),
          (a = 1 ∨ a = 2) → (b = 3 ∨ b = 4) → (0 : Fin 5) ∈ w.support := by
        intro a b w ha hb
        induction w with
        | nil => rcases ha with rfl | rfl <;> rcases hb with h | h <;> exact absurd h (by decide)
        | @cons a b' c' hadj rest ih =>
          by_cases hb0 : b' = 0
          · subst hb0; exact List.mem_cons_of_mem _ rest.start_mem_support
          · have hb12 : b' = 1 ∨ b' = 2 := by
              rcases ha with rfl | rfl <;> fin_cases b' <;> simp_all [witnessBowtieInst]
            exact List.mem_cons_of_mem _ (ih hb12 hb)
      let c' := c.rotate x hx_mem
      have hc' : c'.IsCycle := hc.rotate hx_mem
      have hy' : y ∈ c'.support := (Walk.mem_support_rotate_iff c x hx_mem).mpr hy_mem
      let p₁ := c'.takeUntil y hy'
      let p₂ := c'.dropUntil y hy'
      have h0_p1 : (0 : Fin 5) ∈ p₁.support := by
        have := hsep p₁.reverse hy_wing hx_wing
        rwa [Walk.support_reverse, List.mem_reverse] at this
      have h0_p2 : (0 : Fin 5) ∈ p₂.support := hsep p₂ hy_wing hx_wing
      have hcat : p₁.support.tail ++ p₂.support.tail = c'.support.tail := by
        have hspec := Walk.take_spec c' hy'
        have hsup := congrArg Walk.support hspec
        rw [Walk.support_append] at hsup
        cases hp1 : p₁.support with
        | nil => exact absurd p₁.support_ne_nil (by simp [hp1])
        | cons a as =>
          cases hp2 : p₂.support with
          | nil => exact absurd p₂.support_ne_nil (by simp [hp2])
          | cons b bs =>
            rw [hp1, hp2] at hsup
            simp only [List.tail_cons] at hsup ⊢
            cases hc's : c'.support with
            | nil => exact absurd c'.support_ne_nil (by simp [hc's])
            | cons d ds =>
              rw [hc's] at hsup
              simp only [List.cons_append, List.cons.injEq] at hsup
              exact hsup.2
      have hmem_tail : ∀ {a b : Fin 5} (w : witnessBowtieInst.graph.Walk a b),
          (0 : Fin 5) ∈ w.support → a ≠ 0 → (0 : Fin 5) ∈ w.support.tail := by
        intro a b w hw ha
        cases w with
        | nil => simp [Walk.support_nil] at hw; exact absurd hw.symm ha
        | cons _ q =>
          rw [Walk.support_cons] at hw ⊢
          rcases List.mem_cons.mp hw with h0 | hm
          · exact absurd h0.symm ha
          · exact hm
      have h0_t1 : (0 : Fin 5) ∈ p₁.support.tail := hmem_tail p₁ h0_p1 hx0
      have h0_t2 : (0 : Fin 5) ∈ p₂.support.tail := hmem_tail p₂ h0_p2 hy0
      have hnod := hc'.support_nodup
      rw [← hcat, List.nodup_append] at hnod
      exact hnod.2.2 0 h0_t1 0 h0_t2 rfl
    have hedge_wing : ∀ {u : Fin 5} (c : witnessBowtieInst.graph.Walk u u), c.IsCycle →
        (∀ x ∈ c.support, x = 0 ∨ x = 1 ∨ x = 2) →
        {ed : Sym2 (Fin 5) | ed ∈ c.edges} = {s(0, 1), s(1, 2), s(2, 0)} := by
      intro u c hc hsub
      have hlen : 3 ≤ c.edges.length := by rw [Walk.length_edges]; exact hc.three_le_length
      have hnod : c.edges.Nodup := hc.edges_nodup
      have hsub_e : c.edges.toFinset ⊆ {s(0, 1), s(1, 2), s(2, 0)} := by
        intro ed hed
        rw [List.mem_toFinset] at hed
        induction ed using Sym2.ind with
        | _ a b =>
          have hadj := c.adj_of_mem_edges hed
          have ha := hsub a (Walk.fst_mem_support_of_mem_edges c hed)
          have hb := hsub b (Walk.snd_mem_support_of_mem_edges c hed)
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            simp_all [witnessBowtieInst]
      have hcard : c.edges.toFinset.card =
          ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 5))).card := by
        rw [List.toFinset_card_of_nodup hnod]
        have hle := Finset.card_le_card hsub_e
        rw [List.toFinset_card_of_nodup hnod] at hle
        have h3 : ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 5))).card = 3 := by decide
        omega
      have heq := Finset.eq_of_subset_of_card_le hsub_e (by omega)
      ext ed
      simpa using Finset.ext_iff.mp heq ed
    have hedge_wing2 : ∀ {u : Fin 5} (c : witnessBowtieInst.graph.Walk u u), c.IsCycle →
        (∀ x ∈ c.support, x = 0 ∨ x = 3 ∨ x = 4) →
        {ed : Sym2 (Fin 5) | ed ∈ c.edges} = {s(0, 3), s(3, 4), s(4, 0)} := by
      intro u c hc hsub
      have hlen : 3 ≤ c.edges.length := by rw [Walk.length_edges]; exact hc.three_le_length
      have hnod : c.edges.Nodup := hc.edges_nodup
      have hsub_e : c.edges.toFinset ⊆ {s(0, 3), s(3, 4), s(4, 0)} := by
        intro ed hed
        rw [List.mem_toFinset] at hed
        induction ed using Sym2.ind with
        | _ a b =>
          have hadj := c.adj_of_mem_edges hed
          have ha := hsub a (Walk.fst_mem_support_of_mem_edges c hed)
          have hb := hsub b (Walk.snd_mem_support_of_mem_edges c hed)
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            simp_all [witnessBowtieInst]
      have hcard : c.edges.toFinset.card =
          ({s(0, 3), s(3, 4), s(4, 0)} : Finset (Sym2 (Fin 5))).card := by
        rw [List.toFinset_card_of_nodup hnod]
        have hle := Finset.card_le_card hsub_e
        rw [List.toFinset_card_of_nodup hnod] at hle
        have h3 : ({s(0, 3), s(3, 4), s(4, 0)} : Finset (Sym2 (Fin 5))).card = 3 := by decide
        omega
      have heq := Finset.eq_of_subset_of_card_le hsub_e (by omega)
      ext ed
      simpa using Finset.ext_iff.mp heq ed
    intro u₁ u₂ c₁ c₂ hc₁ hc₂ hne_e a ha b hb
    rcases hside c₁ hc₁ with h1 | h1 <;> rcases hside c₂ hc₂ with h2 | h2
    · exact absurd ((hedge_wing c₁ hc₁ h1).trans (hedge_wing c₂ hc₂ h2).symm) hne_e
    · have ha1 := h1 a ha.1; have ha2 := h2 a ha.2
      have hb1 := h1 b hb.1; have hb2 := h2 b hb.2
      have ha0 : a = 0 := by
        rcases ha1 with rfl | rfl | rfl <;> rcases ha2 with h | h | h <;>
          first | rfl | exact absurd h (by decide)
      have hb0 : b = 0 := by
        rcases hb1 with rfl | rfl | rfl <;> rcases hb2 with h | h | h <;>
          first | rfl | exact absurd h (by decide)
      exact ha0.trans hb0.symm
    · have ha1 := h1 a ha.1; have ha2 := h2 a ha.2
      have hb1 := h1 b hb.1; have hb2 := h2 b hb.2
      have ha0 : a = 0 := by
        rcases ha1 with rfl | rfl | rfl <;> rcases ha2 with h | h | h <;>
          first | rfl | exact absurd h (by decide)
      have hb0 : b = 0 := by
        rcases hb1 with rfl | rfl | rfl <;> rcases hb2 with h | h | h <;>
          first | rfl | exact absurd h (by decide)
      exact ha0.trans hb0.symm
    · exact absurd ((hedge_wing2 c₁ hc₁ h1).trans (hedge_wing2 c₂ hc₂ h2).symm) hne_e
  · intro htree
    have h01 : witnessBowtieInst.graph.Adj 0 1 := by simp [witnessBowtieInst]
    have h12 : witnessBowtieInst.graph.Adj 1 2 := by simp [witnessBowtieInst]
    have h20 : witnessBowtieInst.graph.Adj 2 0 := by simp [witnessBowtieInst]
    let tri : witnessBowtieInst.graph.Walk 0 0 := .cons h01 (.cons h12 (.cons h20 .nil))
    have htri : tri.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨by simp [tri]⟩, by simp [tri], by simp [tri]⟩
    exact htree.isAcyclic tri htri
  · by_contra hlt
    push Not at hlt
    have h1 : witnessBowtieInst.graph.burningNumber ≤ 1 := by omega
    obtain ⟨x, hx⟩ := witnessBowtieInst.graph.burningNumber_le_iff.mp h1
    rw [SimpleGraph.isBurningSeq_one_iff] at hx
    exact absurd ((hx 0).trans (hx 1).symm) (by decide)

end HeadlineCactus

end Papers.arxiv_2307_08505
