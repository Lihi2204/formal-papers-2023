module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay K. Garg, Robert P. Streit, "Parallel
   Algorithms for Equilevel Predicates", arXiv:2311.06206, https://arxiv.org/abs/2311.06206.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SubsetSum
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2311_06206.Lattice

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD

/-!
# NP-Completeness of Level-`k` Conjunctive Predicate Detection (Section 3, Theorem 1)

This module formalizes the first theorem of Vijay K. Garg and Robert P. Streit,
*Parallel Algorithms for Equilevel Predicates* (`arXiv:2311.06206`, `main.tex:419-442`):

* **Theorem (`main.tex:419-423`)**: Given a distributed computation (represented using compressed
  local states recording their local event counts and local-predicate values, together with
  inter-process causal dependencies as in `main.tex:437-441`), deciding whether there exists a
  consistent global state with exactly `k` total events satisfying a given conjunctive predicate
  is `NP`-complete (`LevelConjunctive_npComplete`).
* Membership in `NP` (`LevelConjunctive_mem_NP`) is proved via a genuine polynomial-time
  multi-tape Turing-machine verifier (`Cslib.Complexity.mem_NP_of_check`).
* `NP`-hardness (`LevelConjunctive_npHard`) is proved via the exact polynomial-time reduction
  from `Cslib.Complexity.SubsetSum` (`main.tex:428-441`), invoking upstream
  `Cslib.Complexity.SubsetSum_npComplete`.
-/

public section

namespace Papers.arxiv_2311_06206

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped List

/-! ## Compressed Distributed Computation Instances -/

/-- A local state on a process in a compressed distributed computation (`main.tex:437-441`),
recording the number of local events executed so far and whether the local predicate `l_i` holds. -/
@[ext]
structure LocalState where
  /-- Number of local events executed up to this local state (encoded in binary). -/
  events : ℕ
  /-- Value of the process's local predicate `l_i` at this local state. -/
  localPred : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `LocalState`: framed binary event count followed by the Boolean flag. -/
enc_structure encLocalState : LocalState where
  events : encNat,
  localPred : encBool

/-- An inter-process causal dependency `(srcProc, srcState) ≤ (dstProc, dstState)`: any consistent
global state reaching at least local state `dstState` on process `dstProc` must have reached at
least local state `srcState` on process `srcProc`. -/
@[ext]
structure CausalDep where
  /-- Source process index. -/
  srcProc : ℕ
  /-- Required minimum local state index on `srcProc`. -/
  srcState : ℕ
  /-- Destination process index. -/
  dstProc : ℕ
  /-- Triggering local state index on `dstProc`. -/
  dstState : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `CausalDep`. -/
enc_structure encCausalDep : CausalDep where
  srcProc : encNat,
  srcState : encNat,
  dstProc : encNat,
  dstState : encNat

/-- An instance of **Level-`k` Conjunctive Predicate Detection** (`main.tex:419-442`):
a list of processes (each given by its sequence of local states with event counts and local
predicate flags), a list of inter-process causal dependencies, and a target level `target = k`. -/
@[ext]
structure LevelConjunctiveInstance where
  /-- Processes `P_0, ..., P_{n-1}`, each represented by its list of local states. -/
  processes : List (List LocalState)
  /-- Inter-process causal dependencies defining consistent global states (order ideals). -/
  deps : List CausalDep
  /-- Target total number of events `k`. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `LevelConjunctiveInstance`. -/
enc_structure encLevelConjunctiveInstance : LevelConjunctiveInstance where
  processes : (encList (encList encLocalState)),
  deps : (encList encCausalDep),
  target : encNat

/-- A global state vector `c : List ℕ` (choosing local state `c[i]` on process `i`) is a
valid consistent global state satisfying the conjunctive predicate at level `x.target`. -/
def IsLevelConjunctiveState (x : LevelConjunctiveInstance) (c : List ℕ) : Prop :=
  c.length = x.processes.length ∧
  (∀ p ∈ x.processes.zip c, p.2 < p.1.length ∧ (p.1.getD p.2 default).localPred = true) ∧
  (∀ d ∈ x.deps, d.dstState ≤ c.getD d.dstProc 0 → d.srcState ≤ c.getD d.srcProc 0) ∧
  ((x.processes.zip c).map fun p => (p.1.getD p.2 default).events).sum = x.target

/-- **Level-`k` Conjunctive Predicate Detection** (`main.tex:419-423`):
instances admitting a consistent global state with `x.target` total events in which every
process's local predicate holds. -/
def LevelConjunctive : Set LevelConjunctiveInstance :=
  {x | ∃ c : List ℕ, IsLevelConjunctiveState x c}

theorem mem_LevelConjunctive {x : LevelConjunctiveInstance} :
    x ∈ LevelConjunctive ↔ ∃ c : List ℕ, IsLevelConjunctiveState x c :=
  Iff.rfl

/-- Every `LevelConjunctiveInstance` with unit event increments induces an equilevel predicate on
`ChainPoset.productChains`: all satisfying global states lie at level `x.target`
(`main.tex:414-416`). -/
theorem isEquilevel_levelConjunctive_of_unitEvents (x : LevelConjunctiveInstance)
    (hlen : ∀ i : Fin x.processes.length, (x.processes[i]).length > 0)
    (hevent : ∀ (i : Fin x.processes.length) (k : ℕ) (hk : k < (x.processes[i]).length),
      ((x.processes[i])[k]).events = k) :
    let P := ChainPoset.productChains fun i : Fin x.processes.length => (x.processes[i]).length - 1
    IsEquilevel P fun G =>
      IsLevelConjunctiveState x (List.ofFn fun i : Fin x.processes.length => P.coord G i) := by
  intro P G H hG hH
  have hsum : ∀ I : P.Ideal,
      ((x.processes.zip (List.ofFn fun i : Fin x.processes.length => P.coord I i)).map
        fun p => (p.1.getD p.2 default).events).sum = P.level I := by
    intro I
    rw [← P.sum_coord_eq_level]
    have hzip :
        ((x.processes.zip (List.ofFn fun i : Fin x.processes.length => P.coord I i)).map
          fun p => (p.1.getD p.2 default).events) =
        List.ofFn fun i : Fin x.processes.length => P.coord I i := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      have hi : i < x.processes.length := by simpa using hi₂
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
      have hcoord_le : P.coord I ⟨i, hi⟩ ≤ (x.processes[i]'hi).length - 1 := by
        have := P.coord_le_chainLen I ⟨i, hi⟩
        simpa [P, ChainPoset.productChains_chainLen] using this
      have hpos : 0 < (x.processes[i]'hi).length := hlen ⟨i, hi⟩
      have hlt : P.coord I ⟨i, hi⟩ < (x.processes[i]'hi).length := by omega
      rw [List.getD_eq_getElem _ _ hlt]
      exact hevent ⟨i, hi⟩ (P.coord I ⟨i, hi⟩) hlt
    rw [hzip, List.sum_ofFn]
  rw [← hsum G, ← hsum H, hG.2.2.2, hH.2.2.2]

/-! ## Membership in NP (`main.tex:425-426`) -/

/-- Polynomial-time witness checker for `LevelConjunctive`: checks length, bounds and local
predicates, causal consistency, and total event count equal to `x.target`. -/
def levelConjunctiveCheck (p : LevelConjunctiveInstance × List ℕ) : Bool :=
  decide (p.2.length = p.1.processes.length) &&
  (p.1.processes.zip p.2).all (fun q =>
    decide (q.2 < q.1.length) && (q.1.getD q.2 default).localPred) &&
  p.1.deps.all (fun d =>
    !decide (d.dstState ≤ p.2.getD d.dstProc 0) || decide (d.srcState ≤ p.2.getD d.srcProc 0)) &&
  decide (((p.1.processes.zip p.2).map fun q => (q.1.getD q.2 default).events).sum = p.1.target)

theorem levelConjunctiveCheck_eq_true_iff (x : LevelConjunctiveInstance) (c : List ℕ) :
    levelConjunctiveCheck (x, c) = true ↔ IsLevelConjunctiveState x c := by
  simp only [levelConjunctiveCheck, IsLevelConjunctiveState, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨hlen, hloc⟩, hdep⟩, hsum⟩
    refine ⟨hlen, hloc, fun d hd hdst => ?_, hsum⟩
    rcases hdep d hd with hnot | hsrc
    · exact absurd hdst hnot
    · exact hsrc
  · rintro ⟨hlen, hloc, hdep, hsum⟩
    refine ⟨⟨⟨hlen, hloc⟩, fun d hd => ?_⟩, hsum⟩
    by_cases hdst : d.dstState ≤ c.getD d.dstProc 0
    · exact Or.inr (hdep d hd hdst)
    · exact Or.inl hdst

private theorem length_encNat_le (k : ℕ) : (encNat k).length ≤ k := by
  induction k using Nat.binaryRec with
  | zero =>
    change (Nat.bits 0).length ≤ 0
    simp
  | bit b n ih =>
    change (Nat.bits (Nat.bit b n)).length ≤ Nat.bit b n
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩
      simp
    · rw [Nat.bits_append_bit n b (fun hn => by cases b <;> simp_all), List.length_cons]
      have hih : (Nat.bits n).length ≤ n := ih
      cases b with
      | false =>
        have hn : n ≠ 0 := fun hn => h ⟨hn, rfl⟩
        simp only [Nat.bit_false]
        omega
      | true =>
        simp only [Nat.bit_true]
        omega

private theorem length_encList_nat_le_of_forall_lt {procs : List (List LocalState)} {c : List ℕ}
    (hlen : c.length = procs.length)
    (hbound : ∀ p ∈ procs.zip c, p.2 < p.1.length) :
    (encList encNat c).length ≤ (encList (encList encLocalState) procs).length := by
  induction procs generalizing c with
  | nil =>
    cases c with
    | nil => exact le_rfl
    | cons _ _ => simp at hlen
  | cons proc rest ih =>
    cases c with
    | nil => simp at hlen
    | cons k cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hk : k < proc.length :=
        hbound (proc, k) (by simp)
      have hrest : ∀ p ∈ rest.zip cs, p.2 < p.1.length :=
        fun p hp => hbound p (by simp [hp])
      have hih := ih hlen hrest
      have hproc : proc.length ≤ (encList encLocalState proc).length :=
        length_le_length_encList encLocalState proc
      have hnat : (encNat k).length ≤ k := length_encNat_le k
      simp only [encList_cons, List.length_append, length_frame]
      omega

private theorem computableInPolyTime_levelConjunctiveCheck :
    ComputableInPolyTime levelConjunctiveCheck
      (encPair encLevelConjunctiveInstance (encList encNat)) encBool := by
  have hzip :
      ComputableInPolyTime
        (fun p : LevelConjunctiveInstance × List ℕ => p.1.processes.zip p.2)
        (encPair encLevelConjunctiveInstance (encList encNat))
        (encList (encPair (encList encLocalState) encNat)) := by
    have hp : ComputableInPolyTime
        (fun p : LevelConjunctiveInstance × List ℕ => p.1.processes)
        (encPair encLevelConjunctiveInstance (encList encNat))
        (encList (encList encLocalState)) := by fun_prop
    exact (ComputableInPolyTime.zip (encList encLocalState) encNat).comp
      (hp.prod (snd encLevelConjunctiveInstance (encList encNat)))
  have hgetLocal :
      ComputableInPolyTime
        (fun q : List LocalState × ℕ => q.1.getD q.2 default)
        (encPair (encList encLocalState) encNat) encLocalState :=
    ComputableInPolyTime.listGetD_binary (encL := encList encLocalState) default
      (fst (encList encLocalState) encNat) (snd (encList encLocalState) encNat)
  have hlocTest :
      ComputableInPolyTime
        (fun q : List LocalState × ℕ =>
          decide (q.2 < q.1.length) && (q.1.getD q.2 default).localPred)
        (encPair (encList encLocalState) encNat) encBool := by
    have hlt : ComputableInPolyTime (fun q : List LocalState × ℕ => decide (q.2 < q.1.length))
        (encPair (encList encLocalState) encNat) encBool := by fun_prop
    have hpred :
        ComputableInPolyTime (fun q : List LocalState × ℕ => (q.1.getD q.2 default).localPred)
          (encPair (encList encLocalState) encNat) encBool :=
      encLocalState_localPred_polyTime hgetLocal
    exact ComputableInPolyTime.bool_and' hlt hpred
  have hlocAll :
      ComputableInPolyTime
        (fun p : LevelConjunctiveInstance × List ℕ =>
          (p.1.processes.zip p.2).all fun q =>
            decide (q.2 < q.1.length) && (q.1.getD q.2 default).localPred)
        (encPair encLevelConjunctiveInstance (encList encNat)) encBool :=
    ComputableInPolyTime.allWith (encP := encBool)
      (test := fun z : Bool × (List LocalState × ℕ) =>
        decide (z.2.2 < z.2.1.length) && (z.2.1.getD z.2.2 default).localPred)
      (par := fun _ : LevelConjunctiveInstance × List ℕ => false)
      (hlocTest.comp (snd encBool (encPair (encList encLocalState) encNat)))
      (.const false) hzip
  have hdepTest :
      ComputableInPolyTime
        (fun z : List ℕ × CausalDep =>
          !decide (z.2.dstState ≤ z.1.getD z.2.dstProc 0) ||
            decide (z.2.srcState ≤ z.1.getD z.2.srcProc 0))
        (encPair (encList encNat) encCausalDep) encBool := by
    have hgetDst :
        ComputableInPolyTime (fun z : List ℕ × CausalDep => z.1.getD z.2.dstProc 0)
          (encPair (encList encNat) encCausalDep) encNat :=
      ComputableInPolyTime.listGetD_binary (encL := encList encNat) 0
        (fst (encList encNat) encCausalDep)
        (encCausalDep_dstProc_polyTime (snd (encList encNat) encCausalDep))
    have hgetSrc :
        ComputableInPolyTime (fun z : List ℕ × CausalDep => z.1.getD z.2.srcProc 0)
          (encPair (encList encNat) encCausalDep) encNat :=
      ComputableInPolyTime.listGetD_binary (encL := encList encNat) 0
        (fst (encList encNat) encCausalDep)
        (encCausalDep_srcProc_polyTime (snd (encList encNat) encCausalDep))
    fun_prop
  have hdepAll :
      ComputableInPolyTime
        (fun p : LevelConjunctiveInstance × List ℕ =>
          p.1.deps.all fun d =>
            !decide (d.dstState ≤ p.2.getD d.dstProc 0) ||
              decide (d.srcState ≤ p.2.getD d.srcProc 0))
        (encPair encLevelConjunctiveInstance (encList encNat)) encBool :=
    ComputableInPolyTime.allWith hdepTest
      (snd encLevelConjunctiveInstance (encList encNat))
      (encLevelConjunctiveInstance_deps_polyTime
        (fst encLevelConjunctiveInstance (encList encNat)))
  have hsum :
      ComputableInPolyTime
        (fun p : LevelConjunctiveInstance × List ℕ =>
          decide (((p.1.processes.zip p.2).map fun q => (q.1.getD q.2 default).events).sum =
            p.1.target))
        (encPair encLevelConjunctiveInstance (encList encNat)) encBool := by
    have hev :
        ComputableInPolyTime (fun q : List LocalState × ℕ => (q.1.getD q.2 default).events)
          (encPair (encList encLocalState) encNat) encNat :=
      encLocalState_events_polyTime hgetLocal
    have hmap :
        ComputableInPolyTime
          (fun p : LevelConjunctiveInstance × List ℕ =>
            (p.1.processes.zip p.2).map fun q => (q.1.getD q.2 default).events)
          (encPair encLevelConjunctiveInstance (encList encNat)) (encList encNat) :=
      (ComputableInPolyTime.map hev).comp hzip
    fun_prop
  have hlenEq :
      ComputableInPolyTime
        (fun p : LevelConjunctiveInstance × List ℕ => decide (p.2.length = p.1.processes.length))
        (encPair encLevelConjunctiveInstance (encList encNat)) encBool := by
    fun_prop
  unfold levelConjunctiveCheck
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlenEq hlocAll) hdepAll) hsum

/-- `LevelConjunctive` lies in `NP` (`main.tex:425-426`). -/
theorem LevelConjunctive_mem_NP :
    LevelConjunctive ∈ NP encLevelConjunctiveInstance := by
  refine mem_NP_of_check (p := Polynomial.X) (Decoder.list Decoder.nat)
    computableInPolyTime_levelConjunctiveCheck
    (fun x c hc => ⟨c, (levelConjunctiveCheck_eq_true_iff x c).1 hc⟩) ?_
  rintro x ⟨c, hc⟩
  refine ⟨c, (levelConjunctiveCheck_eq_true_iff x c).2 hc, ?_⟩
  rw [Polynomial.eval_X]
  have h1 := length_encList_nat_le_of_forall_lt hc.1 (fun p hp => (hc.2.1 p hp).1)
  exact h1.trans (encLevelConjunctiveInstance_processes_length_le x)

/-! ## Polynomial-Time Reduction from SubsetSum (`main.tex:428-441`) -/

/-- The paper's polynomial-time reduction from `SubsetSum` to `LevelConjunctive`
(`main.tex:428-441`): each number `a` becomes a process with two local states `(0, true)` and
`(a, true)`, with no inter-process causal dependencies and target `x.target`. -/
def subsetSumToLevelConjunctive (x : SubsetSumInstance) : LevelConjunctiveInstance where
  processes := x.numbers.map fun a => [⟨0, true⟩, ⟨a, true⟩]
  deps := []
  target := x.target

theorem subsetSumToLevelConjunctive_mem_iff (x : SubsetSumInstance) :
    subsetSumToLevelConjunctive x ∈ LevelConjunctive ↔ x ∈ SubsetSum := by
  rw [mem_LevelConjunctive, mem_SubsetSum_iff_sublist]
  constructor
  · rintro ⟨c, hlen, hloc, -, hsum⟩
    have hrec : ∀ (nums : List ℕ) (cs : List ℕ),
        cs.length = nums.length →
        (∀ p ∈ (nums.map fun a => [LocalState.mk 0 true, LocalState.mk a true]).zip cs,
          p.2 < p.1.length) →
        ∃ s, s <+ nums ∧
          s.sum = (((nums.map fun a => [LocalState.mk 0 true, LocalState.mk a true]).zip cs).map
            fun p => (p.1.getD p.2 default).events).sum := by
      intro nums
      induction nums with
      | nil =>
        intro cs hcs _
        cases cs with
        | nil => exact ⟨[], List.Sublist.slnil, rfl⟩
        | cons _ _ => simp at hcs
      | cons a rest ih =>
        intro cs hcs hb
        cases cs with
        | nil => simp at hcs
        | cons k ks =>
          simp only [List.length_cons, Nat.succ.injEq] at hcs
          have hk : k < 2 := by
            have := hb ([⟨0, true⟩, ⟨a, true⟩], k) (by simp)
            simpa using this
          obtain ⟨s, hs, hssum⟩ := ih ks hcs fun p hp => hb p (by simp [hp])
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
          · refine ⟨s, List.Sublist.cons a hs, ?_⟩
            simpa [List.getD] using hssum
          · refine ⟨a :: s, List.Sublist.cons_cons a hs, ?_⟩
            simpa [List.getD] using congrArg (a + ·) hssum
    obtain ⟨s, hs, hssum⟩ := hrec x.numbers c
      (by simpa [subsetSumToLevelConjunctive] using hlen)
      (fun p hp => (hloc p hp).1)
    exact ⟨s, hs, hssum.trans hsum⟩
  · rintro ⟨s, hs, hsum⟩
    have hrec : ∀ {s nums : List ℕ}, s <+ nums →
        ∃ cs : List ℕ,
          cs.length = nums.length ∧
          (∀ p ∈ (nums.map fun a => [LocalState.mk 0 true, LocalState.mk a true]).zip cs,
            p.2 < p.1.length ∧ (p.1.getD p.2 default).localPred = true) ∧
          (((nums.map fun a => [LocalState.mk 0 true, LocalState.mk a true]).zip cs).map
            fun p => (p.1.getD p.2 default).events).sum = s.sum := by
      intro s nums hsub
      induction hsub with
      | slnil => exact ⟨[], rfl, by simp, rfl⟩
      | @cons s nums a _ ih =>
        obtain ⟨cs, hcs, hloc, hsum'⟩ := ih
        refine ⟨0 :: cs, by simp [hcs], ?_, ?_⟩
        · intro p hp
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | hp
          · simp [List.getD]
          · exact hloc p hp
        · simpa [List.getD] using hsum'
      | @cons_cons s nums a _ ih =>
        obtain ⟨cs, hcs, hloc, hsum'⟩ := ih
        refine ⟨1 :: cs, by simp [hcs], ?_, ?_⟩
        · intro p hp
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | hp
          · simp [List.getD]
          · exact hloc p hp
        · simpa [List.getD] using congrArg (a + ·) hsum'
    obtain ⟨cs, hcs, hloc, hcsum⟩ := hrec hs
    refine ⟨cs, by simpa [subsetSumToLevelConjunctive] using hcs, hloc,
      by simp [subsetSumToLevelConjunctive], hcsum.trans hsum⟩

theorem computableInPolyTime_subsetSumToLevelConjunctive :
    ComputableInPolyTime subsetSumToLevelConjunctive encSubsetSum encLevelConjunctiveInstance := by
  unfold subsetSumToLevelConjunctive
  fun_prop

/-- `SubsetSum` reduces in polynomial time to `LevelConjunctive` (`main.tex:428-441`). -/
theorem polyTimeReducible_SubsetSum_LevelConjunctive :
    PolyTimeReducible encSubsetSum encLevelConjunctiveInstance SubsetSum LevelConjunctive :=
  ⟨subsetSumToLevelConjunctive, computableInPolyTime_subsetSumToLevelConjunctive,
    fun x => (subsetSumToLevelConjunctive_mem_iff x).symm⟩

/-- `LevelConjunctive` is `NP`-hard. -/
theorem LevelConjunctive_npHard :
    NPHard encLevelConjunctiveInstance LevelConjunctive :=
  SubsetSum_npHard.trans polyTimeReducible_SubsetSum_LevelConjunctive

/-- **Theorem 1 (`main.tex:419-423`)**: Given a distributed computation, deciding whether there
exists a consistent global state with `k` events satisfying a given conjunctive predicate is
`NP`-complete. -/
theorem LevelConjunctive_npComplete :
    NPComplete encLevelConjunctiveInstance LevelConjunctive :=
  ⟨LevelConjunctive_mem_NP, LevelConjunctive_npHard⟩

end Papers.arxiv_2311_06206
