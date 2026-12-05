module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pelc, "Explorable families of
   graphs", arXiv:2303.10394, https://arxiv.org/abs/2303.10394. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10394.ViewsAndExploration

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.TakeDrop

/-!
# Characterization of Explorable Families of Graphs (`arXiv:2303.10394`, Section 2)

Formalization of Section 2 from Andrzej Pelc, *"Explorable families of graphs"*
(`arXiv:2303.10394`):

* **Condition `C`** (`SatisfiesConditionC`, `main.tex:196-201`), depth witnesses `depthWitness`
  and range witnesses `rangeWitness` (`main.tex:218-219`).
* **Lemma 2.1 (, `not_isExplorable_of_not_conditionC`)**: every infinite family
  violating Condition `C` is not explorable (`main.tex:205-215`).
* **Procedure `Check(v, i)`** (`ViewCheckState`, `viewCheck_spec`), **Procedure `Find Success`**,
  and **Algorithm `Explo(F)`** (`exploAlg`, `main.tex:223-276`).
* **Lemma 2.2 (, `exploAlg_explores`)**: for every infinite family `F` satisfying
  Condition `C`, `exploAlg` explores every graph of `F` from every starting node
  (`main.tex:279-285`).
* **Theorem 2.1 (`isExplorable_iff_conditionC`)**: an infinite family of graphs is explorable
  if and only if it satisfies Condition `C` (`main.tex:289-291`).
-/

public section

namespace Papers.arxiv_2303_10394

open Cslib.Distributed.LocalGraph

/-! ### Condition `C` and Lemma 2.1 (Necessity, ) -/

/-- Pelc's Condition `C` (`main.tex:196-201`) for an infinite family `F : Set CanonGraph`:
for every index `i` and every node `v` in `G_i = canonEnum F i`, there exist `k > 0` and `m`
such that the depth-`k` truncated view from `v` in `G_i` differs from the depth-`k` truncated
view from every node `w` in every graph `G_j` with `j > m`. -/
@[expose] def SatisfiesConditionC (F : Set CanonGraph) : Prop :=
  ∀ (i : ℕ) (v : Fin (canonEnum F i).1.size),
    ∃ k > 0, ∃ m : ℕ,
      ∀ j > m, ∀ w : Fin (canonEnum F j).1.size,
        truncatedView (canonEnum F i).1.toPortNumbering v k ≠
          truncatedView (canonEnum F j).1.toPortNumbering w k

/-- **Lemma 2.1 (, `main.tex:205-207`)**: an infinite family `F` of graphs that does
not satisfy Condition `C` is not explorable. -/
theorem not_isExplorable_of_not_conditionC {F : Set CanonGraph} (hInf : F.Infinite)
    (hNotC : ¬ SatisfiesConditionC F) : ¬ IsExplorable F := by
  rintro ⟨alg, hExp⟩
  dsimp only [SatisfiesConditionC] at hNotC
  push Not at hNotC
  obtain ⟨i, v, hfail⟩ := hNotC
  have hGi : canonEnum F i ∈ F := canonEnum_mem hInf i
  obtain ⟨x, hxHalt, _⟩ := hExp (canonEnum F i) hGi v
  obtain ⟨m, hm⟩ := exists_forall_canonEnum_size_gt hInf (x + 1)
  obtain ⟨j, hj_gt, w, htv⟩ := hfail (x + 1) (Nat.succ_pos x) m
  have hSizeGt : x + 1 < (canonEnum F j).1.size := hm j hj_gt
  have hEq := runState_eq_of_truncatedView_eq alg x htv
  have hHalt₂ : (runState (canonEnum F j).1.toPortNumbering alg w x).halted = true :=
    hEq.2.1.symm.trans hxHalt
  obtain ⟨t, htHalt, htAll⟩ := hExp (canonEnum F j) (canonEnum_mem hInf j) w
  have hVisAtX : ∀ u : Fin (canonEnum F j).1.size,
      u ∈ (runState (canonEnum F j).1.toPortNumbering alg w x).visited := by
    intro u
    by_cases htx : t ≤ x
    · exact runState_visited_subset _ alg w htx (htAll u)
    · have hxt : x ≤ t := Nat.le_of_not_le htx
      have hstEq := runState_eq_of_halted (canonEnum F j).1.toPortNumbering alg w hxt hHalt₂
      rw [← hstEq]
      exact htAll u
  have hCardLe : Fintype.card (Fin (canonEnum F j).1.size) ≤ x + 1 :=
    card_le_of_visited_all (canonEnum F j).1.toPortNumbering alg w x hVisAtX
  rw [Fintype.card_fin] at hCardLe
  omega

/-- Lexicographically first depth witness `k(v, i) > 0` (`main.tex:218-219`). -/
noncomputable def depthWitness (F : Set CanonGraph) (hC : SatisfiesConditionC F)
    (i : ℕ) (v : Fin (canonEnum F i).1.size) : ℕ := by
  classical
  exact Nat.find (hC i v)

/-- Lexicographically first range witness `m(v, i)` paired with `depthWitness`
(`main.tex:218-219`). -/
noncomputable def rangeWitness (F : Set CanonGraph) (hC : SatisfiesConditionC F)
    (i : ℕ) (v : Fin (canonEnum F i).1.size) : ℕ := by
  classical
  exact Nat.find (Nat.find_spec (hC i v)).2

/-- `depthWitness` is strictly positive. -/
theorem depthWitness_pos {F : Set CanonGraph} (hC : SatisfiesConditionC F)
    (i : ℕ) (v : Fin (canonEnum F i).1.size) : 0 < depthWitness F hC i v := by
  classical
  exact (Nat.find_spec (hC i v)).1

/-- Distinguishing property of `(depthWitness, rangeWitness)`. -/
theorem depthWitness_rangeWitness_spec {F : Set CanonGraph} (hC : SatisfiesConditionC F)
    (i : ℕ) (v : Fin (canonEnum F i).1.size) {j : ℕ}
    (hj : rangeWitness F hC i v < j) (w : Fin (canonEnum F j).1.size) :
    truncatedView (canonEnum F i).1.toPortNumbering v (depthWitness F hC i v) ≠
      truncatedView (canonEnum F j).1.toPortNumbering w (depthWitness F hC i v) := by
  classical
  exact Nat.find_spec (Nat.find_spec (hC i v)).2 j hj w

/-- Maximum size of the graphs `G_t` for `t ≤ m` (`main.tex:271, 343`). -/
noncomputable def maxSizeUpTo (F : Set CanonGraph) (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).image fun t => (canonEnum F t).1.size).max'
    (Finset.image_nonempty.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos m)⟩)

/-- Every graph `G_t` with `t ≤ m` has size at most `maxSizeUpTo F m`. -/
theorem size_le_maxSizeUpTo (F : Set CanonGraph) {t m : ℕ} (ht : t ≤ m) :
    (canonEnum F t).1.size ≤ maxSizeUpTo F m := by
  dsimp only [maxSizeUpTo]
  exact Finset.le_max' ((Finset.range (m + 1)).image fun k => (canonEnum F k).1.size) _
    (Finset.mem_image.2 ⟨t, Finset.mem_range.2 (Nat.lt_succ_of_le ht), rfl⟩)

/-! ### Reusable view-checking DFS subroutine (`Procedure Check(v, i)`, `main.tex:223-228`) -/

/-- Expected degree in `target` at the endpoint of `revWalk.reverse` starting from `targetNode`. -/
def expectedDegree (target : FinPortGraph) (targetNode : ℕ) (revWalk : List (ℕ × ℕ)) : Option ℕ :=
  if h : targetNode < target.size then
    (followWalk target.toPortNumbering ⟨targetNode, h⟩ revWalk.reverse).map
      fun y => target.toSimpleGraph.degree y
  else none

/-- Check whether extending `revWalk.reverse` by step `(p, q)` is a valid walk in `target` from
`targetNode`. -/
def checkStepValid (target : FinPortGraph) (targetNode : ℕ) (revWalk : List (ℕ × ℕ))
    (p q : ℕ) : Bool :=
  if h : targetNode < target.size then
    (followWalk target.toPortNumbering ⟨targetNode, h⟩ (revWalk.reverse ++ [(p, q)])).isSome
  else false

/-- Internal state of Procedure `Check(v, i)` verifying whether the depth-`depth` truncated view
from the agent's position equals `truncatedView target.toPortNumbering targetNode depth`,
interrupting and returning to the starting node on any mismatch (`main.tex:223-228`). -/
structure ViewCheckState where
  /-- Reference graph `G_i`. -/
  target : FinPortGraph
  /-- Reference starting vertex index `v` in `G_i`. -/
  targetNode : ℕ
  /-- Target depth `k`. -/
  depth : ℕ
  /-- Next outgoing port to explore at the current node. -/
  curPort : ℕ
  /-- Ancestor stack of `(parentNextPort, returnPortFromHere)` frames. -/
  ancestors : List (ℕ × ℕ)
  /-- Reversed port-coded walk from the check's starting vertex to the current vertex. -/
  revWalk : List (ℕ × ℕ)
  /-- `true` if the next step descends, `false` if backtracking or finished. -/
  descending : Bool
  /-- `true` iff no mismatch has been observed so far. -/
  matched : Bool

namespace ViewCheckState

/-- Initialize a depth-`depth` view check against `(target, targetNode)` at a vertex of degree
`initDeg`. -/
def init (target : FinPortGraph) (targetNode depth initDeg : ℕ) : ViewCheckState :=
  let m := if 0 < depth then decide (expectedDegree target targetNode [] = some initDeg) else true
  { target := target
    targetNode := targetNode
    depth := depth
    curPort := 0
    ancestors := []
    revWalk := []
    descending := m && decide (0 < depth ∧ 0 < initDeg)
    matched := m }

/-- Whether the view-check DFS has returned to its starting node and completed. -/
def isDone (s : ViewCheckState) : Bool :=
  s.ancestors.isEmpty && !s.descending

/-- Next graph port action of the view-check DFS, or `none` once completed at the starting node. -/
def step (d : ℕ) (s : ViewCheckState) : Option (Fin d) :=
  if h : s.descending = true ∧ s.curPort < d then
    some ⟨s.curPort, h.2⟩
  else
    match s.ancestors with
    | [] => none
    | (_, retPort) :: _ =>
      if hr : retPort < d then some ⟨retPort, hr⟩ else none

/-- Once a `ViewCheckState` reports `isDone = true`, `step` returns `none` for every degree. -/
theorem step_none_of_isDone {s : ViewCheckState} (hs : s.isDone = true) (d : ℕ) :
    s.step d = none := by
  simp only [ViewCheckState.isDone, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hs
  rcases hs with ⟨hanc, hdesc⟩
  dsimp only [ViewCheckState.step]
  have hnot : ¬ (s.descending = true ∧ s.curPort < d) := by simp [hdesc]
  rw [dite_eq_right_of_eq_false (eq_false hnot), hanc]

/-- For `0 < depth` and `ht : targetNode < target.size`, `ViewCheckState.init` matches initially
iff `targetNode`'s degree in `target` equals `initDeg`. -/
theorem init_matched_iff (target : FinPortGraph) (targetNode depth initDeg : ℕ)
    (hdepth : 0 < depth) (ht : targetNode < target.size) :
    (ViewCheckState.init target targetNode depth initDeg).matched = true ↔
      target.toSimpleGraph.degree ⟨targetNode, ht⟩ = initDeg := by
  simp only [ViewCheckState.init, hdepth, ↓reduceIte, decide_eq_true_eq]
  dsimp only [expectedDegree]
  rw [dite_eq_left_of_eq_true (eq_true ht), List.reverse_nil, followWalk_nil]
  simp

/-- For `0 < depth`, `ViewCheckState.init` is immediately done iff either `matched = false`
or `initDeg = 0`. -/
theorem init_isDone_iff (target : FinPortGraph) (targetNode depth initDeg : ℕ)
    (hdepth : 0 < depth) :
    (ViewCheckState.init target targetNode depth initDeg).isDone = true ↔
      (ViewCheckState.init target targetNode depth initDeg).matched = false ∨ initDeg = 0 := by
  simp only [ViewCheckState.isDone, ViewCheckState.init, List.isEmpty_nil, Bool.true_and,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · rintro (hm | hnot)
    · exact Or.inl hm
    · exact Or.inr (by omega)
  · rintro (hm | rfl)
    · exact Or.inl hm
    · exact Or.inr (by omega)

/-- State update of the view-check DFS after traversing an edge and observing `(entryPort, newDeg)`.
-/
def update (s : ViewCheckState) (entryPort newDeg : ℕ) : ViewCheckState :=
  if s.descending then
    let anc' := (s.curPort + 1, entryPort) :: s.ancestors
    let rw' := (s.curPort, entryPort) :: s.revWalk
    let stepOk := checkStepValid s.target s.targetNode s.revWalk s.curPort entryPort
    let degOk :=
      if anc'.length < s.depth then
        decide (expectedDegree s.target s.targetNode rw' = some newDeg)
      else true
    let m' := s.matched && stepOk && degOk
    { s with
      curPort := 0
      ancestors := anc'
      revWalk := rw'
      descending := m' && decide (anc'.length < s.depth ∧ 0 < newDeg)
      matched := m' }
  else
    match s.ancestors, s.revWalk with
    | (parentNext, _) :: rest, _ :: rwRest =>
      { s with
        curPort := parentNext
        ancestors := rest
        revWalk := rwRest
        descending := s.matched && decide (rest.length < s.depth ∧ parentNext < newDeg) }
    | _, _ => s

/-- Standalone `AgentMachine` running a single `ViewCheckState` and halting upon completion. -/
def toMachine (target : FinPortGraph) (targetNode depth : ℕ) : AgentMachine ViewCheckState where
  init d := ViewCheckState.init target targetNode depth d
  step := ViewCheckState.step
  update := ViewCheckState.update

end ViewCheckState

/-- Specification of running `ViewCheckState` embedded inside any step-transition system (used by
both Section 2 `Explo(F)` and Section 3 `Universal Exploration`):
a single `ViewCheck` started at vertex `u` with valid `targetNode < target.size` always terminates
in finitely many graph moves, returns to `u` with `ancestors = []`, `revWalk = []`,
`descending = false`, and `matched = true` iff
`truncatedView N u depth = truncatedView target.toPortNumbering ⟨targetNode, h⟩ depth`. -/
structure ViewCheckRunSpec {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (posAt : ℕ → V) (vcAt : ℕ → ViewCheckState) (tStart : ℕ)
    (target : FinPortGraph) (targetNode depth : ℕ) : Prop where
  /-- Whenever `vcAt t` has `step (G.degree (posAt t)) (vcAt t) = some p`, the next step moves
  along `p` and updates `vcAt` via `ViewCheckState.update`. -/
  step_valid : ∀ t ≥ tStart, ∀ p : Fin (G.degree (posAt t)),
    (vcAt t).step (G.degree (posAt t)) = some p →
    posAt (t + 1) = stepVertex N (posAt t) p ∧
    vcAt (t + 1) = (vcAt t).update (entryPort N (posAt t) p).val
      (G.degree (stepVertex N (posAt t) p))

private theorem viewCheck_step_desc (d : ℕ) (s : ViewCheckState)
    (h : s.descending = true ∧ s.curPort < d) :
    s.step d = some ⟨s.curPort, h.2⟩ := by
  dsimp only [ViewCheckState.step]
  rw [dite_eq_left_of_eq_true (eq_true h)]

private theorem viewCheck_step_back (d : ℕ) (s : ViewCheckState) (parentNext retPort : ℕ)
    (rest : List (ℕ × ℕ)) (hanc : s.ancestors = (parentNext, retPort) :: rest)
    (hdesc : s.descending = false) (hr : retPort < d) :
    s.step d = some ⟨retPort, hr⟩ := by
  dsimp only [ViewCheckState.step]
  have hnot : ¬ (s.descending = true ∧ s.curPort < d) := by simp [hdesc]
  rw [dite_eq_right_of_eq_false (eq_false hnot), hanc]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hr)]

private theorem viewCheck_unwind {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (posAt : ℕ → V) (vcAt : ℕ → ViewCheckState) (tStart : ℕ)
    (target : FinPortGraph) (targetNode depth : ℕ)
    (hRun : ViewCheckRunSpec N posAt vcAt tStart target targetNode depth)
    (u₀ : V) :
    ∀ (n : ℕ) (t : ℕ) (u : V) (p : ℕ) (anc rwL : List (ℕ × ℕ)),
      tStart ≤ t →
      (hancL : anc.length = n) →
      (hrwL : rwL.length = n) →
      followWalk N u₀ rwL.reverse = some u →
      (∀ (a : ℕ × ℕ) (restA : List (ℕ × ℕ)) (b : ℕ × ℕ) (restW : List (ℕ × ℕ)),
        anc = a :: restA → rwL = b :: restW → a.2 = b.2) →
      (∀ i (hi : i < n), (anc[i]'(by omega)).2 = (rwL[i]'(by omega)).2) →
      posAt t = u →
      vcAt t = ⟨target, targetNode, depth, p, anc, rwL, false, false⟩ →
      ∃ t' ≥ t,
        posAt t' = u₀ ∧
        vcAt t' = ⟨target, targetNode, depth, (anc.getLast?.map Prod.fst).getD p, [], [],
          false, false⟩ := by
  intro n
  induction n with
  | zero =>
    intro t u p anc rwL _ hancL hrwL hfw _ _ hpos hvc
    cases anc with
    | cons _ _ => simp at hancL
    | nil =>
      cases rwL with
      | cons _ _ => simp at hrwL
      | nil =>
        simp only [List.reverse_nil, followWalk_nil, Option.some.injEq] at hfw
        subst hfw
        exact ⟨t, le_rfl, hpos, hvc⟩
  | succ n ih =>
    intro t u p anc rwL ht hancL hrwL hfw hhd hpair hpos hvc
    cases anc with
    | nil => simp at hancL
    | cons a restA =>
      cases rwL with
      | nil => simp at hrwL
      | cons b restW =>
        rcases a with ⟨parentNext, retPort⟩
        rcases b with ⟨p₀, q₀⟩
        have hretEq : retPort = q₀ := hhd (parentNext, retPort) restA (p₀, q₀) restW rfl rfl
        subst hretEq
        rw [List.reverse_cons, followWalk_concat_iff] at hfw
        rcases hfw with ⟨z, hz, hp₀, hq₀, hzu⟩
        have hqLt : retPort < G.degree u := by
          rw [← hzu, ← hq₀]
          exact (entryPort N z ⟨p₀, hp₀⟩).isLt
        have hstepEq : (vcAt t).step (G.degree (posAt t)) =
            some ⟨retPort, hpos.symm ▸ hqLt⟩ := by
          rw [hvc]
          exact viewCheck_step_back (G.degree (posAt t)) _ parentNext retPort restA rfl
            rfl (hpos.symm ▸ hqLt)
        obtain ⟨hpos1, hvc1⟩ := hRun.step_valid t ht ⟨retPort, hpos.symm ▸ hqLt⟩ hstepEq
        have hpos1_z : posAt (t + 1) = z := by
          have hcast : ∀ (u' : V) (hu' : u' = u) (hr' : retPort < G.degree u'),
              stepVertex N u' ⟨retPort, hr'⟩ = z := by
            rintro _ rfl hr'
            subst hzu
            have hfin : (⟨retPort, hr'⟩ : Fin (G.degree (stepVertex N z ⟨p₀, hp₀⟩))) =
                entryPort N z ⟨p₀, hp₀⟩ := Fin.ext hq₀.symm
            rw [hfin, stepVertex_entryPort]
          exact hpos1.trans (hcast _ hpos _)
        have hvc1_eq : vcAt (t + 1) =
            ⟨target, targetNode, depth, parentNext, restA, restW, false, false⟩ := by
          rw [hvc1, hvc]
          rfl
        have hpair' : ∀ i (hi : i < n),
            (restA[i]'(by simp at hancL; omega)).2 = (restW[i]'(by simp at hrwL; omega)).2 := by
          intro i hi
          simpa using hpair (i + 1) (Nat.succ_lt_succ hi)
        have hhd' : ∀ (a' : ℕ × ℕ) (rA' : List (ℕ × ℕ)) (b' : ℕ × ℕ) (rW' : List (ℕ × ℕ)),
            restA = a' :: rA' → restW = b' :: rW' → a'.2 = b'.2 := by
          intro a' rA' b' rW' h1 h2
          have := hpair' 0 (by rw [h1] at hancL; simp at hancL; omega)
          simpa [h1, h2] using this
        obtain ⟨t', ht', hpos', hvc'⟩ := ih (t + 1) z parentNext restA restW (by omega)
          (by simp at hancL; omega) (by simp at hrwL; omega) hz hhd' hpair' hpos1_z hvc1_eq
        refine ⟨t', by omega, hpos', ?_⟩
        cases restA with
        | nil => exact hvc'
        | cons _ _ => exact hvc'

/-- Core subtree lemma for `ViewCheckState`: running from any valid node `(u, anc, rwL)` at depth
`depth - rem` either finds a mismatch (returning `matched = false` at `u₀`) or completes the
entire subtree of depth `≤ rem` from `u` with `matched = true` returning to `u` with all degrees
and entry ports verified against `(target, targetNode)`. -/
private theorem viewCheck_subtree {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (posAt : ℕ → V) (vcAt : ℕ → ViewCheckState) (tStart : ℕ)
    (target : FinPortGraph) (targetNode depth : ℕ) (htNode : targetNode < target.size)
    (hRun : ViewCheckRunSpec N posAt vcAt tStart target targetNode depth)
    (u₀ : V) :
    ∀ (rem : ℕ) (t : ℕ) (u : V) (y : Fin target.size) (p : ℕ) (anc rwL : List (ℕ × ℕ)),
      tStart ≤ t →
      anc.length + rem = depth →
      (hrwL : rwL.length = anc.length) →
      p ≤ G.degree u →
      followWalk N u₀ rwL.reverse = some u →
      followWalk target.toPortNumbering ⟨targetNode, htNode⟩ rwL.reverse = some y →
      (0 < rem → G.degree u = target.toSimpleGraph.degree y) →
      (∀ i (hi : i < anc.length), (anc[i]'hi).2 = (rwL[i]'(by omega)).2) →
      posAt t = u →
      vcAt t = ⟨target, targetNode, depth, p, anc, rwL,
        decide (anc.length < depth ∧ p < G.degree u), true⟩ →
      (∃ t' ≥ t, ∃ p', posAt t' = u₀ ∧
          vcAt t' = ⟨target, targetNode, depth, p', [], [], false, false⟩ ∧
          truncatedView N u₀ depth ≠
            truncatedView target.toPortNumbering ⟨targetNode, htNode⟩ depth) ∨
      (∃ t' ≥ t, posAt t' = u ∧
        (∃ p', vcAt t' = ⟨target, targetNode, depth, p', anc, rwL, false, true⟩ ∧
          (anc.length < depth → p' = G.degree u)) ∧
        ∀ (w : List (ℕ × ℕ)), w.length ≤ rem →
          (∀ (p' q' : ℕ) (rest : List (ℕ × ℕ)), w = (p', q') :: rest → p ≤ p') →
          ((followWalk N u w).isSome ↔
            (followWalk target.toPortNumbering y w).isSome)) := by
  intro rem
  induction rem with
  | zero =>
    intro t u y p anc rwL _ hlen _ _ _ _ _ _ hpos hvc
    have hanc : anc.length = depth := by omega
    have hdesc : decide (anc.length < depth ∧ p < G.degree u) = false := by simp [hanc]
    right
    refine ⟨t, le_rfl, hpos, ⟨p, hdesc ▸ hvc, fun hlt => by omega⟩, ?_⟩
    intro w hw _
    cases w with
    | nil => simp
    | cons _ _ => simp at hw
  | succ rem ih =>
    intro t u y p anc rwL ht hlen hrwL hp hfwU hfwY hdegUY hpair hpos hvc
    have hanc_lt : anc.length < depth := by omega
    have hdegEq : G.degree u = target.toSimpleGraph.degree y := hdegUY (Nat.succ_pos rem)
    have hloop : ∀ (k : ℕ) (t₀ : ℕ) (p₀ : ℕ),
        tStart ≤ t₀ →
        p₀ + k = G.degree u →
        posAt t₀ = u →
        vcAt t₀ = ⟨target, targetNode, depth, p₀, anc, rwL,
          decide (anc.length < depth ∧ p₀ < G.degree u), true⟩ →
        (∃ t' ≥ t₀, ∃ p', posAt t' = u₀ ∧
            vcAt t' = ⟨target, targetNode, depth, p', [], [], false, false⟩ ∧
            truncatedView N u₀ depth ≠
              truncatedView target.toPortNumbering ⟨targetNode, htNode⟩ depth) ∨
        (∃ t' ≥ t₀, posAt t' = u ∧
          vcAt t' = ⟨target, targetNode, depth, G.degree u, anc, rwL, false, true⟩ ∧
          ∀ (w : List (ℕ × ℕ)), w.length ≤ rem + 1 →
            (∀ (p' q' : ℕ) (rest : List (ℕ × ℕ)), w = (p', q') :: rest → p₀ ≤ p') →
            ((followWalk N u w).isSome ↔
              (followWalk target.toPortNumbering y w).isSome)) := by
      intro k
      induction k with
      | zero =>
        intro t₀ p₀ _ hp₀ hpos₀ hvc₀
        have hp_eq : p₀ = G.degree u := by omega
        subst hp_eq
        have hdesc : decide (anc.length < depth ∧ G.degree u < G.degree u) = false := by simp
        right
        refine ⟨t₀, le_rfl, hpos₀, hdesc ▸ hvc₀, ?_⟩
        intro w _ hge
        cases w with
        | nil => simp
        | cons s rest =>
          rcases s with ⟨p', q'⟩
          have hp'_ge : G.degree u ≤ p' := hge p' q' rest rfl
          have hp'_not1 : ¬ p' < G.degree u := by omega
          have hp'_not2 : ¬ p' < target.toSimpleGraph.degree y := by omega
          rw [followWalk_cons, followWalk_cons,
              dite_eq_right_of_eq_false (eq_false hp'_not1),
              dite_eq_right_of_eq_false (eq_false hp'_not2)]
          rfl
      | succ k ihk =>
        intro t₀ p₀ ht₀ hp₀ hpos₀ hvc₀
        have hp_lt : p₀ < G.degree u := by omega
        have hp_lt_y : p₀ < target.toSimpleGraph.degree y := hdegEq ▸ hp_lt
        let u₁ := stepVertex N u ⟨p₀, hp_lt⟩
        let q₁ := entryPort N u ⟨p₀, hp_lt⟩
        let y₁ := stepVertex target.toPortNumbering y ⟨p₀, hp_lt_y⟩
        let qY := entryPort target.toPortNumbering y ⟨p₀, hp_lt_y⟩
        have hdesc0 : decide (anc.length < depth ∧ p₀ < G.degree u) = true :=
          decide_eq_true ⟨hanc_lt, hp_lt⟩
        have hstep1Eq : (vcAt t₀).step (G.degree (posAt t₀)) =
            some ⟨p₀, hpos₀.symm ▸ hp_lt⟩ := by
          rw [hvc₀]
          exact viewCheck_step_desc (G.degree (posAt t₀)) _ ⟨hdesc0, hpos₀.symm ▸ hp_lt⟩
        obtain ⟨hpos1, hvc1⟩ := hRun.step_valid t₀ ht₀ ⟨p₀, hpos₀.symm ▸ hp_lt⟩ hstep1Eq
        have hpos1_u1 : posAt (t₀ + 1) = u₁ := by
          have hcast : ∀ (u' : V) (hu' : u' = u) (hp' : p₀ < G.degree u'),
              stepVertex N u' ⟨p₀, hp'⟩ = u₁ := by rintro _ rfl _; rfl
          exact hpos1.trans (hcast _ hpos₀ _)
        have hq1_eq : (entryPort N (posAt t₀) ⟨p₀, hpos₀.symm ▸ hp_lt⟩).val = q₁.val := by
          have hcast : ∀ (u' : V) (hu' : u' = u) (hp' : p₀ < G.degree u'),
              (entryPort N u' ⟨p₀, hp'⟩).val = q₁.val := by rintro _ rfl _; rfl
          exact hcast _ hpos₀ _
        have hdeg1_eq : G.degree (stepVertex N (posAt t₀) ⟨p₀, hpos₀.symm ▸ hp_lt⟩) =
            G.degree u₁ := congrArg (fun x => G.degree x) (hpos1.symm.trans hpos1_u1)
        let anc' := (p₀ + 1, q₁.val) :: anc
        let rw' := (p₀, q₁.val) :: rwL
        have hfwU1 : followWalk N u₀ rw'.reverse = some u₁ := by
          rw [show rw'.reverse = rwL.reverse ++ [(p₀, q₁.val)] from List.reverse_cons,
            followWalk_concat_iff]
          exact ⟨u, hfwU, hp_lt, rfl, rfl⟩
        have hpair' : ∀ i (hi : i < anc'.length),
            (anc'[i]'hi).2 =
              (rw'[i]'(by simp only [anc', rw', List.length_cons, hrwL] at hi ⊢; exact hi)).2 := by
          intro i hi
          cases i with
          | zero => rfl
          | succ i => exact hpair i (by simp only [anc', List.length_cons] at hi; omega)
        have hhd' : ∀ (a' : ℕ × ℕ) (rA' : List (ℕ × ℕ)) (b' : ℕ × ℕ) (rW' : List (ℕ × ℕ)),
            anc' = a' :: rA' → rw' = b' :: rW' → a'.2 = b'.2 := by
          intro a' rA' b' rW' h1 h2
          dsimp only [anc', rw'] at h1 h2
          cases h1; cases h2; rfl
        have hstepOk_iff : checkStepValid target targetNode rwL p₀ q₁.val = true ↔
            qY.val = q₁.val := by
          dsimp only [checkStepValid]
          rw [dite_eq_left_of_eq_true (eq_true htNode), Option.isSome_iff_exists]
          simp only [followWalk_concat_iff]
          constructor
          · rintro ⟨_, y', hy', hp', hq', _⟩
            have hy_eq : y' = y := Option.some.inj (hy'.symm.trans hfwY)
            subst hy_eq
            exact hq'
          · intro hqeq
            exact ⟨y₁, y, hfwY, hp_lt_y, hqeq, rfl⟩
        have hvc1_body : vcAt (t₀ + 1) =
            let stepOk := checkStepValid target targetNode rwL p₀ q₁.val
            let degOk :=
              if anc'.length < depth then
                decide (expectedDegree target targetNode rw' = some (G.degree u₁))
              else true
            let m' := stepOk && degOk
            ⟨target, targetNode, depth, 0, anc', rw',
              m' && decide (anc'.length < depth ∧ 0 < G.degree u₁), m'⟩ := by
          rw [hvc1, hvc₀, hdesc0, hq1_eq, hdeg1_eq]
          simp [ViewCheckState.update, anc', rw']
        by_cases hqMatch : qY.val = q₁.val
        · have hstepOk : checkStepValid target targetNode rwL p₀ q₁.val = true :=
            hstepOk_iff.2 hqMatch
          have hfwY1 : followWalk target.toPortNumbering ⟨targetNode, htNode⟩ rw'.reverse =
              some y₁ := by
            rw [show rw'.reverse = rwL.reverse ++ [(p₀, q₁.val)] from List.reverse_cons,
              followWalk_concat_iff]
            exact ⟨y, hfwY, hp_lt_y, hqMatch, rfl⟩
          have hexpDeg1 : expectedDegree target targetNode rw' =
              some (target.toSimpleGraph.degree y₁) := by
            dsimp only [expectedDegree]
            rw [dite_eq_left_of_eq_true (eq_true htNode), hfwY1]
            rfl
          by_cases hdegMatch : 0 < rem → G.degree u₁ = target.toSimpleGraph.degree y₁
          · have hdegOk : (if anc'.length < depth then
                decide (expectedDegree target targetNode rw' = some (G.degree u₁)) else true) =
                true := by
              split_ifs with hlt
              · rw [hexpDeg1, decide_eq_true_eq, Option.some.injEq]
                exact (hdegMatch (by simp [anc'] at hlt; omega)).symm
              · rfl
            have hvc1_ok : vcAt (t₀ + 1) =
                ⟨target, targetNode, depth, 0, anc', rw',
                  decide (anc'.length < depth ∧ 0 < G.degree u₁), true⟩ := by
              simpa [hstepOk, hdegOk] using hvc1_body
            rcases ih (t₀ + 1) u₁ y₁ 0 anc' rw' (by omega) (by simp [anc']; omega)
              (by simp [anc', rw', hrwL]) (Nat.zero_le _) hfwU1 hfwY1 hdegMatch hpair'
              hpos1_u1 hvc1_ok with hFail | hOk
            · left
              rcases hFail with ⟨t', ht', p', hpos', hvc', hneq⟩
              exact ⟨t', by omega, p', hpos', hvc', hneq⟩
            · rcases hOk with ⟨t₁, ht₁, hpos_t1, ⟨p₁, hvc_t1, _⟩, hwalk_y1⟩
              have hstep2Eq : (vcAt t₁).step (G.degree (posAt t₁)) =
                  some ⟨q₁.val, hpos_t1.symm ▸ q₁.isLt⟩ := by
                rw [hvc_t1]
                exact viewCheck_step_back (G.degree (posAt t₁)) _ (p₀ + 1) q₁.val anc rfl
                  rfl (hpos_t1.symm ▸ q₁.isLt)
              obtain ⟨hpos2, hvc2⟩ :=
                hRun.step_valid t₁ (by omega) ⟨q₁.val, hpos_t1.symm ▸ q₁.isLt⟩ hstep2Eq
              have hpos2_u : posAt (t₁ + 1) = u := by
                have hcast : ∀ (u' : V) (hu' : u' = u₁) (hq' : q₁.val < G.degree u'),
                    stepVertex N u' ⟨q₁.val, hq'⟩ = u := by
                  rintro _ rfl hq'
                  exact stepVertex_entryPort N u ⟨p₀, hp_lt⟩
                exact hpos2.trans (hcast _ hpos_t1 _)
              have hdeg2_eq :
                  G.degree (stepVertex N (posAt t₁) ⟨q₁.val, hpos_t1.symm ▸ q₁.isLt⟩) =
                    G.degree u := congrArg (fun x => G.degree x) (hpos2.symm.trans hpos2_u)
              have hvc2_eq : vcAt (t₁ + 1) =
                  ⟨target, targetNode, depth, p₀ + 1, anc, rwL,
                    decide (anc.length < depth ∧ p₀ + 1 < G.degree u), true⟩ := by
                rw [hvc2, hvc_t1]
                simp only [ViewCheckState.update, Bool.false_eq_true, ↓reduceIte, anc', rw',
                  Bool.true_and, hdeg2_eq]
              rcases ihk (t₁ + 1) (p₀ + 1) (by omega) (by omega) hpos2_u hvc2_eq with
                hFail2 | hOk2
              · left
                rcases hFail2 with ⟨t', ht', p', hpos', hvc', hneq⟩
                exact ⟨t', by omega, p', hpos', hvc', hneq⟩
              · right
                rcases hOk2 with ⟨t', ht', hpos', hvc', hwalk_rest⟩
                refine ⟨t', by omega, hpos', hvc', ?_⟩
                intro w hwlen hge
                cases w with
                | nil => simp
                | cons s rest =>
                  rcases s with ⟨p', q'⟩
                  have hp'_ge : p₀ ≤ p' := hge p' q' rest rfl
                  by_cases hpeq : p' = p₀
                  · subst hpeq
                    rw [followWalk_cons, followWalk_cons,
                        dite_eq_left_of_eq_true (eq_true hp_lt),
                        dite_eq_left_of_eq_true (eq_true hp_lt_y)]
                    change (if q₁.val = q' then followWalk N u₁ rest else none).isSome ↔
                      (if qY.val = q' then
                        followWalk target.toPortNumbering y₁ rest else none).isSome
                    rw [hqMatch]
                    split_ifs with hqq
                    · exact hwalk_y1 rest (by simp at hwlen; omega) (fun _ _ _ _ => Nat.zero_le _)
                    · rfl
                  · exact hwalk_rest ((p', q') :: rest) hwlen (fun p'' q'' r'' hceq => by
                      cases hceq; omega)
          · -- Degree mismatch at `u₁` (depth `anc'.length < depth`).
            push Not at hdegMatch
            rcases hdegMatch with ⟨hremPos, hdegNe⟩
            have hlt_anc' : anc'.length < depth := by simp [anc']; omega
            have hdegOk : (if anc'.length < depth then
                decide (expectedDegree target targetNode rw' = some (G.degree u₁)) else true) =
                false := by
              simp only [hlt_anc', ↓reduceIte, hexpDeg1, decide_eq_false_iff_not]
              intro heq
              exact hdegNe (Option.some.inj heq).symm
            have hvc1_fail : vcAt (t₀ + 1) =
                ⟨target, targetNode, depth, 0, anc', rw', false, false⟩ := by
              simpa [hstepOk, hdegOk] using hvc1_body
            obtain ⟨t', ht', hpos', hvc'⟩ := viewCheck_unwind N posAt vcAt tStart target
              targetNode depth hRun u₀ anc'.length (t₀ + 1) u₁ 0 anc' rw' (by omega) rfl
              (by simp [anc', rw', hrwL]) hfwU1 hhd' hpair' hpos1_u1 hvc1_fail
            left
            refine ⟨t', by omega, _, hpos', hvc', fun htvEq => ?_⟩
            have hlen' : rw'.reverse.length + 1 ≤ depth := by simp [rw', anc'] at hlt_anc' ⊢; omega
            have htv' := truncatedView_eq_of_le hlen' htvEq
            have hdegSame := (degree_and_entryPort_eq_of_truncatedView_eq htv'
              (w := rw'.reverse) le_rfl hfwU1 hfwY1).1
            exact hdegNe hdegSame
        · -- Entry-port mismatch at `(p₀, q₁.val)`.
          have hstepOk : checkStepValid target targetNode rwL p₀ q₁.val = false := by
            rw [Bool.eq_false_iff]
            intro h
            exact hqMatch (hstepOk_iff.1 h)
          have hvc1_fail : vcAt (t₀ + 1) =
              ⟨target, targetNode, depth, 0, anc', rw', false, false⟩ := by
            simpa [hstepOk] using hvc1_body
          obtain ⟨t', ht', hpos', hvc'⟩ := viewCheck_unwind N posAt vcAt tStart target
            targetNode depth hRun u₀ anc'.length (t₀ + 1) u₁ 0 anc' rw' (by omega) rfl
            (by simp [anc', rw', hrwL]) hfwU1 hhd' hpair' hpos1_u1 hvc1_fail
          left
          refine ⟨t', by omega, _, hpos', hvc', fun htvEq => ?_⟩
          have hlen' : rwL.reverse.length + 1 ≤ depth := by simp [hrwL]; omega
          have htv' := truncatedView_eq_of_le hlen' htvEq
          have hqSame := (degree_and_entryPort_eq_of_truncatedView_eq htv'
            (w := rwL.reverse) le_rfl hfwU hfwY).2 p₀ hp_lt hp_lt_y
          exact hqMatch hqSame.symm
    rcases hloop (G.degree u - p) t p ht (by omega) hpos hvc with hFail | hOk
    · exact Or.inl hFail
    · rcases hOk with ⟨t', ht', hpos', hvc', hwalk⟩
      exact Or.inr ⟨t', ht', hpos', ⟨G.degree u, hvc', fun _ => rfl⟩, hwalk⟩

/-- Master specification of Procedure `Check(v, i)`: starting `ViewCheckState.init` at vertex `u₀`
and step `tStart` always finishes at some step `t' ≥ tStart` back at `u₀` with `ancestors = []`,
`revWalk = []`, `descending = false`, and `matched = true` iff
`truncatedView N u₀ depth = truncatedView target.toPortNumbering ⟨targetNode, htNode⟩ depth`. -/
theorem viewCheck_spec {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (posAt : ℕ → V) (vcAt : ℕ → ViewCheckState) (tStart : ℕ)
    (target : FinPortGraph) (targetNode depth : ℕ) (htNode : targetNode < target.size)
    (hRun : ViewCheckRunSpec N posAt vcAt tStart target targetNode depth)
    (u₀ : V) (hpos0 : posAt tStart = u₀)
    (hvc0 : vcAt tStart = ViewCheckState.init target targetNode depth (G.degree u₀)) :
    ∃ t' ≥ tStart, ∃ p' matched,
      posAt t' = u₀ ∧
      vcAt t' = ⟨target, targetNode, depth, p', [], [], false, matched⟩ ∧
      (matched = true ↔
        truncatedView N u₀ depth =
          truncatedView target.toPortNumbering ⟨targetNode, htNode⟩ depth) := by
  have hexp0 : expectedDegree target targetNode [] =
      some (target.toSimpleGraph.degree ⟨targetNode, htNode⟩) := by
    dsimp only [expectedDegree]
    rw [dite_eq_left_of_eq_true (eq_true htNode), List.reverse_nil, followWalk_nil]
    rfl
  by_cases hdepth : 0 < depth
  · by_cases hdeg0 : G.degree u₀ = target.toSimpleGraph.degree ⟨targetNode, htNode⟩
    · have hvc_eq : vcAt tStart =
          ⟨target, targetNode, depth, 0, [], [],
            decide (([] : List (ℕ × ℕ)).length < depth ∧ 0 < G.degree u₀), true⟩ := by
        rw [hvc0]
        simp [ViewCheckState.init, hdepth, hexp0, hdeg0]
      rcases viewCheck_subtree N posAt vcAt tStart target targetNode depth htNode hRun u₀
        depth tStart u₀ ⟨targetNode, htNode⟩ 0 [] [] le_rfl (by simp) rfl (Nat.zero_le _)
        (followWalk_nil _ _) (followWalk_nil _ _) (fun _ => hdeg0) (fun _ hi => by simp at hi)
        hpos0 hvc_eq with hFail | hOk
      · rcases hFail with ⟨t', ht', p', hpos', hvc', hneq⟩
        exact ⟨t', ht', p', false, hpos', hvc', by simp [hneq]⟩
      · rcases hOk with ⟨t', ht', hpos', ⟨p', hvc', _⟩, hwalk⟩
        refine ⟨t', ht', p', true, hpos', hvc', ?_⟩
        simp only [true_iff]
        rw [truncatedView_eq_iff_allWalksView_eq]
        ext w
        simp only [mem_allWalksView_iff]
        exact ⟨fun ⟨hl, hs⟩ => ⟨hl, (hwalk w hl (fun _ _ _ _ => Nat.zero_le _)).1 hs⟩,
          fun ⟨hl, hs⟩ => ⟨hl, (hwalk w hl (fun _ _ _ _ => Nat.zero_le _)).2 hs⟩⟩
    · have hvc_fail : vcAt tStart =
          ⟨target, targetNode, depth, 0, [], [], false, false⟩ := by
        rw [hvc0]
        simp only [ViewCheckState.init, hdepth, ↓reduceIte, hexp0, Option.some.injEq]
        have hne : target.toSimpleGraph.degree ⟨targetNode, htNode⟩ ≠ G.degree u₀ :=
          fun h => hdeg0 h.symm
        simp [hne]
      refine ⟨tStart, le_rfl, 0, false, hpos0, hvc_fail, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      intro htv
      have htv1 := truncatedView_eq_of_le (Nat.succ_le_of_lt hdepth) htv
      have hdeg := (degree_and_entryPort_eq_of_truncatedView_eq htv1 (w := []) (by simp)
        (followWalk_nil _ _) (followWalk_nil _ _)).1
      exact hdeg0 hdeg
  · have hd0 : depth = 0 := by omega
    subst hd0
    have hvc_done : vcAt tStart = ⟨target, targetNode, 0, 0, [], [], false, true⟩ := by
      rw [hvc0]
      simp [ViewCheckState.init]
    refine ⟨tStart, le_rfl, 0, true, hpos0, hvc_done, ?_⟩
    simp only [true_iff]
    ext w
    simp only [mem_truncatedView_iff, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro ⟨rfl, _, _⟩; exact ⟨rfl, trivial, by simp⟩
    · rintro ⟨rfl, _, _⟩; exact ⟨rfl, trivial, by simp⟩

/-- First-completion trajectory of `ViewCheckState.toMachine` starting from an active initial
state (`isDone = false`): produces the exact step `K₀ > 0` at which `isDone` first becomes `true`,
returning to `u₀` with `matched = true` iff the depth-`depth` truncated views match, and stepping
validly at every `k < K₀`. -/
theorem viewCheck_first_done {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (target : FinPortGraph) (targetNode depth : ℕ)
    (htNode : targetNode < target.size) (u₀ : V)
    (hnotDone₀ : (ViewCheckState.init target targetNode depth (G.degree u₀)).isDone = false) :
    let M_vc := ViewCheckState.toMachine target targetNode depth
    (runState N M_vc.toAlg u₀ 0).pos = u₀ ∧
    M_vc.stateOf (runState N M_vc.toAlg u₀ 0).history =
      ViewCheckState.init target targetNode depth (G.degree u₀) ∧
    ∃ K₀ > 0, ∃ matched : Bool,
      (runState N M_vc.toAlg u₀ K₀).pos = u₀ ∧
      (M_vc.stateOf (runState N M_vc.toAlg u₀ K₀).history).isDone = true ∧
      (M_vc.stateOf (runState N M_vc.toAlg u₀ K₀).history).matched = matched ∧
      (matched = true ↔
        truncatedView N u₀ depth =
          truncatedView target.toPortNumbering ⟨targetNode, htNode⟩ depth) ∧
      ∀ k < K₀,
        (M_vc.stateOf (runState N M_vc.toAlg u₀ k).history).isDone = false ∧
        ∃ p : Fin (G.degree (runState N M_vc.toAlg u₀ k).pos),
          (M_vc.stateOf (runState N M_vc.toAlg u₀ k).history).step
            (G.degree (runState N M_vc.toAlg u₀ k).pos) = some p ∧
          (runState N M_vc.toAlg u₀ (k + 1)).pos =
            stepVertex N (runState N M_vc.toAlg u₀ k).pos p ∧
          M_vc.stateOf (runState N M_vc.toAlg u₀ (k + 1)).history =
            (M_vc.stateOf (runState N M_vc.toAlg u₀ k).history).update
              (entryPort N (runState N M_vc.toAlg u₀ k).pos p).val
              (G.degree (stepVertex N (runState N M_vc.toAlg u₀ k).pos p)) := by
  let M_vc := ViewCheckState.toMachine target targetNode depth
  let posVC : ℕ → V := fun k => (runState N M_vc.toAlg u₀ k).pos
  let stVC : ℕ → ViewCheckState := fun k => M_vc.stateOf (runState N M_vc.toAlg u₀ k).history
  have hpos0 : posVC 0 = u₀ := by simp [posVC, runState_zero]
  have hst0 : stVC 0 = ViewCheckState.init target targetNode depth (G.degree u₀) := by
    simp [stVC, M_vc, ViewCheckState.toMachine, runState_zero]
  have hnone_of_halted : ∀ m, (runState N M_vc.toAlg u₀ m).halted = true →
      (stVC m).step (G.degree (posVC m)) = none := by
    intro m
    induction m with
    | zero => intro hz; simp [runState_zero] at hz
    | succ m ihm =>
      intro hm
      rw [runState_succ] at hm
      cases hhm : (runState N M_vc.toAlg u₀ m).halted
      · cases ha : M_vc.toAlg (runState N M_vc.toAlg u₀ m).history with
        | none =>
          have hsucc : runState N M_vc.toAlg u₀ (m + 1) =
              { runState N M_vc.toAlg u₀ m with halted := true } := by
            rw [runState_succ, runStep_of_none N _ hhm ha]
          have hpos_eq : posVC (m + 1) = posVC m := by dsimp only [posVC]; rw [hsucc]
          have hst_eq : stVC (m + 1) = stVC m := by dsimp only [stVC]; rw [hsucc]
          rw [hst_eq, congrArg (fun x => G.degree x) hpos_eq]
          have hdeg := runState_currentDeg N M_vc.toAlg u₀ m
          rw [AgentMachine.toAlg_apply, hdeg] at ha
          exact ha
        | some q =>
          have hq : q.val < G.degree (runState N M_vc.toAlg u₀ m).pos :=
            runState_currentDeg N M_vc.toAlg u₀ m ▸ q.isLt
          rw [runStep_of_some N _ hhm ha hq] at hm
          simp at hm
      · have hsucc : runState N M_vc.toAlg u₀ (m + 1) = runState N M_vc.toAlg u₀ m := by
          rw [runState_succ, runStep_of_halted N _ hhm]
        have hpos_eq : posVC (m + 1) = posVC m := congrArg ExecState.pos hsucc
        have hst_eq : stVC (m + 1) = stVC m :=
          congrArg (fun x => M_vc.stateOf x.history) hsucc
        rw [hst_eq, congrArg (fun x => G.degree x) hpos_eq]
        exact ihm hhm
  have hRunVC : ViewCheckRunSpec N posVC stVC 0 target targetNode depth := by
    refine ⟨fun k _ p hact => ?_⟩
    have hh : (runState N M_vc.toAlg u₀ k).halted = false := by
      cases hc : (runState N M_vc.toAlg u₀ k).halted
      · rfl
      · rw [hnone_of_halted k hc] at hact
        cases hact
    have hstep := AgentMachine.runState_succ_of_step_some N M_vc u₀ k hh hact
    exact ⟨hstep.1, hstep.2.2.1⟩
  obtain ⟨K, _, pK, matched, hposK, hvcK, hmatch_iff⟩ :=
    viewCheck_spec N posVC stVC 0 target targetNode depth htNode hRunVC u₀ hpos0 hst0
  have hfreeze : ∀ m, (stVC m).step (G.degree (posVC m)) = none →
      ∀ n ≥ m, posVC n = posVC m ∧ stVC n = stVC m := by
    intro m hstepNone n hnm
    cases hhm : (runState N M_vc.toAlg u₀ m).halted
    · have h1 := runStep_of_none N M_vc.toAlg hhm (by
        rw [AgentMachine.toAlg_apply, runState_currentDeg]
        exact hstepNone)
      have hsucc_eq : runState N M_vc.toAlg u₀ (m + 1) =
          { runState N M_vc.toAlg u₀ m with halted := true } := by
        rw [runState_succ, h1]
      rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
      · exact ⟨rfl, rfl⟩
      · have heq := runState_eq_of_halted N M_vc.toAlg u₀ (Nat.succ_le_of_lt hlt)
          (by rw [hsucc_eq])
        rw [hsucc_eq] at heq
        exact ⟨by dsimp only [posVC]; rw [heq], by dsimp only [stVC]; rw [heq]⟩
    · have heq := runState_eq_of_halted N M_vc.toAlg u₀ hnm hhm
      exact ⟨congrArg ExecState.pos heq, congrArg (fun x => M_vc.stateOf x.history) heq⟩
  have hK_done : (stVC K).isDone = true := by rw [hvcK]; rfl
  classical
  have hexDone : ∃ k, (stVC k).isDone = true := ⟨K, hK_done⟩
  let K₀ := Nat.find hexDone
  have hK0_done : (stVC K₀).isDone = true := Nat.find_spec hexDone
  have hK0_le : K₀ ≤ K := Nat.find_min' hexDone hK_done
  have hK0_pos : 0 < K₀ := by
    by_contra h0
    have hz : K₀ = 0 := by omega
    rw [hz, hst0] at hK0_done
    exact Bool.false_ne_true (hnotDone₀.symm.trans hK0_done)
  have hK0_eq_K : posVC K₀ = u₀ ∧
      stVC K₀ = ⟨target, targetNode, depth, pK, [], [], false, matched⟩ := by
    have hfr := hfreeze K₀ (ViewCheckState.step_none_of_isDone hK0_done _) K hK0_le
    exact ⟨hfr.1.symm.trans hposK, hfr.2.symm.trans hvcK⟩
  refine ⟨hpos0, hst0, K₀, hK0_pos, matched, hK0_eq_K.1, hK0_done,
    congrArg ViewCheckState.matched hK0_eq_K.2, hmatch_iff, fun k hk => ?_⟩
  have hnotDone : (stVC k).isDone = false := by
    have hne : (stVC k).isDone ≠ true := Nat.find_min hexDone hk
    cases hc : (stVC k).isDone <;> simp [hc] at hne ⊢
  have hstepSome : ∃ p : Fin (G.degree (posVC k)),
      (stVC k).step (G.degree (posVC k)) = some p := by
    cases hs : (stVC k).step (G.degree (posVC k)) with
    | none =>
      exfalso
      have hfr := hfreeze k hs K (by omega)
      have : (stVC k).isDone = true := by rw [← hfr.2]; exact hK_done
      rw [hnotDone] at this
      cases this
    | some p => exact ⟨p, rfl⟩
  rcases hstepSome with ⟨p, hp⟩
  have hnotHalt : (runState N M_vc.toAlg u₀ k).halted = false := by
    cases hc : (runState N M_vc.toAlg u₀ k).halted
    · rfl
    · rw [hnone_of_halted k hc] at hp
      cases hp
  have hstep := AgentMachine.runState_succ_of_step_some N M_vc u₀ k hnotHalt hp
  exact ⟨hnotDone, p, hp, hstep.1, hstep.2.2.1⟩

/-! ### Algorithm `Explo(F)`, Lemma 2.2, and Theorem 2.1 -/

/-- Helper recursion for `pairAt`. -/
noncomputable def pairAtGo (F : Set CanonGraph) (i rem : ℕ) :
    Σ j : ℕ, Fin (canonEnum F j).1.size :=
  if h : rem < (canonEnum F i).1.size then ⟨i, ⟨rem, h⟩⟩
  else pairAtGo F (i + 1) (rem - (canonEnum F i).1.size)
termination_by rem
decreasing_by
  have hpos : 0 < (canonEnum F i).1.size := (canonEnum F i).1.valid.nonempty
  omega

/-- Enumerate pairs `(i, v)` with `i : ℕ` and `v : Fin (canonEnum F i).1.size` by a single index
`idx : ℕ` (matching the nested loop of Procedure `Find Success`, `main.tex:242-250`). -/
noncomputable def pairAt (F : Set CanonGraph) (idx : ℕ) : Σ i : ℕ, Fin (canonEnum F i).1.size :=
  pairAtGo F 0 idx

private theorem pairAtGo_surj (F : Set CanonGraph) :
    ∀ (d i : ℕ) (v : Fin (canonEnum F (d + i)).1.size),
      ∃ rem : ℕ, pairAtGo F i rem = ⟨d + i, v⟩ := by
  intro d
  induction d with
  | zero =>
    intro i v
    refine ⟨v.val, ?_⟩
    rw [pairAtGo]
    have hlt : v.val < (canonEnum F i).1.size := by simpa only [Nat.zero_add] using v.isLt
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    have hcast : ∀ k (hk : k = i) (w : Fin (canonEnum F k).1.size)
        (hw : w.val < (canonEnum F i).1.size),
        (⟨i, ⟨w.val, hw⟩⟩ : Σ j, Fin (canonEnum F j).1.size) = ⟨k, w⟩ := by
      rintro _ rfl _ _; rfl
    exact hcast (0 + i) (Nat.zero_add i) v hlt
  | succ d ih =>
    intro i v
    have hidx : d + (i + 1) = d + 1 + i := by omega
    let v' : Fin (canonEnum F (d + (i + 1))).1.size :=
      Fin.cast (congrArg (fun k => (canonEnum F k).1.size) hidx.symm) v
    obtain ⟨rem, hrem⟩ := ih (i + 1) v'
    refine ⟨(canonEnum F i).1.size + rem, ?_⟩
    rw [pairAtGo]
    have hnot : ¬ ((canonEnum F i).1.size + rem < (canonEnum F i).1.size) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot), Nat.add_sub_cancel_left, hrem]
    have hcast : ∀ a b (hab : a = b) (w : Fin (canonEnum F b).1.size),
        (⟨a, Fin.cast (congrArg (fun k => (canonEnum F k).1.size) hab.symm) w⟩ :
          Σ j, Fin (canonEnum F j).1.size) = ⟨b, w⟩ := by
      rintro _ _ rfl _; rfl
    exact hcast (d + (i + 1)) (d + 1 + i) hidx v

/-- Every pair `(i, v)` appears at some index of `pairAt F`. -/
theorem exists_pairAt_eq (F : Set CanonGraph) (i : ℕ) (v : Fin (canonEnum F i).1.size) :
    ∃ idx : ℕ, pairAt F idx = ⟨i, v⟩ :=
  pairAtGo_surj F i 0 v

/-- Internal state of Algorithm `Explo(F)` (`main.tex:265-273`). -/
inductive ExploState where
  /-- Executing Procedure `Check(v, i)` at pair index `idx`. -/
  | checking (idx : ℕ) (vc : ViewCheckState) : ExploState
  /-- Executing Procedure `R(M)` after `Find Success` succeeded. -/
  | exploring (maxDepth : ℕ) (dfs : BoundedDFSState) : ExploState
  /-- Halted (only if no graph in `F` has any vertex of the starting degree). -/
  | failed : ExploState

/-- Advance from pair index `startIdx` at a starting node of degree `d` to the first pair
`idx ≥ startIdx` whose initial `ViewCheckState` matches `d`, switching immediately to `R(M)`
if `d = 0` or entering `checking idx vc` if `d > 0`. -/
noncomputable def advanceExplo (F : Set CanonGraph) (hC : SatisfiesConditionC F)
    (d startIdx : ℕ) : ExploState := by
  classical
  let P : ℕ → Prop := fun idx =>
    startIdx ≤ idx ∧
    let pv := pairAt F idx
    (ViewCheckState.init (canonEnum F pv.1).1 pv.2.val (depthWitness F hC pv.1 pv.2) d).matched =
      true
  if h : ∃ idx, P idx then
    let idx := Nat.find h
    let pv := pairAt F idx
    let vc := ViewCheckState.init (canonEnum F pv.1).1 pv.2.val (depthWitness F hC pv.1 pv.2) d
    if vc.descending then
      exact .checking idx vc
    else
      let M := maxSizeUpTo F (rangeWitness F hC pv.1 pv.2)
      exact .exploring M ((boundedDFSMachine M).init d)
  else
    exact .failed

/-- Stateful machine for Algorithm `Explo(F)` (`main.tex:265-273`). -/
noncomputable def exploMachine (F : Set CanonGraph) (hC : SatisfiesConditionC F) :
    AgentMachine ExploState where
  init d := advanceExplo F hC d 0
  step d s :=
    match s with
    | .checking _ vc => vc.step d
    | .exploring M dfs => (boundedDFSMachine M).step d dfs
    | .failed => none
  update s entryPort newDeg :=
    match s with
    | .checking idx vc =>
      let vc' := vc.update entryPort newDeg
      if vc'.isDone then
        if vc'.matched then
          let pv := pairAt F idx
          let M := maxSizeUpTo F (rangeWitness F hC pv.1 pv.2)
          .exploring M ((boundedDFSMachine M).init newDeg)
        else
          advanceExplo F hC newDeg (idx + 1)
      else
        .checking idx vc'
    | .exploring M dfs => .exploring M ((boundedDFSMachine M).update dfs entryPort newDeg)
    | .failed => .failed

/-- Dedicated exploration algorithm `Explo(F)` (`main.tex:265-273`). -/
@[expose] noncomputable def exploAlg (F : Set CanonGraph) (hC : SatisfiesConditionC F) :
    ExplorationAlg :=
  (exploMachine F hC).toAlg

private theorem exploMachine_update_exploring (F : Set CanonGraph) (hC : SatisfiesConditionC F)
    (M : ℕ) (dfs : BoundedDFSState) (entryPort newDeg : ℕ) :
    (exploMachine F hC).update (.exploring M dfs) entryPort newDeg =
      .exploring M ((boundedDFSMachine M).update dfs entryPort newDeg) := rfl

private theorem exploMachine_update_checking (F : Set CanonGraph) (hC : SatisfiesConditionC F)
    (idx : ℕ) (vc : ViewCheckState) (entryPort newDeg : ℕ) :
    (exploMachine F hC).update (.checking idx vc) entryPort newDeg =
      let vc' := vc.update entryPort newDeg
      if vc'.isDone then
        if vc'.matched then
          let pv := pairAt F idx
          let M := maxSizeUpTo F (rangeWitness F hC pv.1 pv.2)
          .exploring M ((boundedDFSMachine M).init newDeg)
        else
          advanceExplo F hC newDeg (idx + 1)
      else
        .checking idx vc' := rfl

/-- Once `exploMachine` enters `.exploring M (init (G.degree u))` at vertex `u` with
`Fintype.card V ≤ M`, it explores the entire graph and halts. -/
private theorem exploMachine_from_exploring {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hConn : G.Connected) (N : PortNumbering G)
    (F : Set CanonGraph) (hC : SatisfiesConditionC F) (v₀ u : V) (t₀ M : ℕ)
    (hSize : Fintype.card V ≤ M)
    (hpos₀ : (runState N (exploAlg F hC) v₀ t₀).pos = u)
    (hh₀ : (runState N (exploAlg F hC) v₀ t₀).halted = false)
    (hst₀ : (exploMachine F hC).stateOf (runState N (exploAlg F hC) v₀ t₀).history =
      .exploring M ((boundedDFSMachine M).init (G.degree u))) :
    ExploresGraph (exploAlg F hC) N v₀ := by
  classical
  dsimp only [exploAlg] at hpos₀ hh₀ hst₀ ⊢
  have hsim : ∀ k,
      let st1 := runState N (exploMachine F hC).toAlg v₀ (t₀ + k)
      let st2 := runState N (boundedDFSMachine M).toAlg u k
      st1.pos = st2.pos ∧
      st1.halted = st2.halted ∧
      (exploMachine F hC).stateOf st1.history =
        .exploring M ((boundedDFSMachine M).stateOf st2.history) ∧
      ∀ w ∈ st2.visited, w ∈ st1.visited := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, runState_zero, AgentMachine.stateOf_init, List.mem_singleton]
      refine ⟨hpos₀, hh₀, hst₀, fun w hw => ?_⟩
      subst hw
      exact hpos₀ ▸ runState_pos_mem_visited N _ v₀ t₀
    | succ k ih =>
      rcases ih with ⟨hpos, hhalt, hst, hvis⟩
      rw [← Nat.add_assoc]
      cases hh2 : (runState N (boundedDFSMachine M).toAlg u k).halted
      · have hh1 : (runState N (exploMachine F hC).toAlg v₀ (t₀ + k)).halted = false :=
          hhalt.trans hh2
        cases hact2 : (boundedDFSMachine M).step
            (G.degree (runState N (boundedDFSMachine M).toAlg u k).pos)
            ((boundedDFSMachine M).stateOf
              (runState N (boundedDFSMachine M).toAlg u k).history) with
        | none =>
          have hact1 : (exploMachine F hC).step
              (G.degree (runState N (exploMachine F hC).toAlg v₀ (t₀ + k)).pos)
              ((exploMachine F hC).stateOf
                (runState N (exploMachine F hC).toAlg v₀ (t₀ + k)).history) = none := by
            rw [hst, hpos]
            exact hact2
          have h1 := AgentMachine.runState_succ_of_step_none N (exploMachine F hC) v₀ (t₀ + k)
            hh1 hact1
          have h2 := AgentMachine.runState_succ_of_step_none N (boundedDFSMachine M) u k hh2 hact2
          have ha1 : (exploMachine F hC).toAlg
              (runState N (exploMachine F hC).toAlg v₀ (t₀ + k)).history = none := by
            rw [AgentMachine.toAlg_apply, runState_currentDeg]; exact hact1
          have ha2 : (boundedDFSMachine M).toAlg
              (runState N (boundedDFSMachine M).toAlg u k).history = none := by
            rw [AgentMachine.toAlg_apply, runState_currentDeg]; exact hact2
          have hpos' : (runState N (exploMachine F hC).toAlg v₀ (t₀ + k + 1)).pos =
              (runState N (boundedDFSMachine M).toAlg u (k + 1)).pos := by
            rw [runState_succ, runState_succ, runStep_of_none N _ hh1 ha1,
                runStep_of_none N _ hh2 ha2]
            exact hpos
          have hst' : (exploMachine F hC).stateOf
              (runState N (exploMachine F hC).toAlg v₀ (t₀ + k + 1)).history =
              .exploring M ((boundedDFSMachine M).stateOf
                (runState N (boundedDFSMachine M).toAlg u (k + 1)).history) := by
            rw [runState_succ, runState_succ, runStep_of_none N _ hh1 ha1,
                runStep_of_none N _ hh2 ha2]
            exact hst
          refine ⟨hpos', h1.1.trans h2.1.symm, hst', fun w hw => ?_⟩
          rw [h1.2]
          exact hvis w (h2.2 ▸ hw)
        | some p =>
          have hact1 : (exploMachine F hC).step
              (G.degree (runState N (exploMachine F hC).toAlg v₀ (t₀ + k)).pos)
              ((exploMachine F hC).stateOf
                (runState N (exploMachine F hC).toAlg v₀ (t₀ + k)).history) =
              some ⟨p.val, hpos.symm ▸ p.isLt⟩ := by
            rw [hst]
            change (boundedDFSMachine M).step _ _ = _
            have hcast : ∀ (x₁ : V) (hx : x₁ = (runState N (boundedDFSMachine M).toAlg u k).pos),
                (boundedDFSMachine M).step (G.degree x₁)
                  ((boundedDFSMachine M).stateOf
                    (runState N (boundedDFSMachine M).toAlg u k).history) =
                  some ⟨p.val, hx.symm ▸ p.isLt⟩ := by
              rintro _ rfl; exact hact2
            exact hcast _ hpos
          have h1 := AgentMachine.runState_succ_of_step_some N (exploMachine F hC) v₀ (t₀ + k)
            hh1 hact1
          have h2 := AgentMachine.runState_succ_of_step_some N (boundedDFSMachine M) u k hh2 hact2
          have hpos_eq : stepVertex N (runState N (exploMachine F hC).toAlg v₀ (t₀ + k)).pos
              ⟨p.val, hpos.symm ▸ p.isLt⟩ =
              stepVertex N (runState N (boundedDFSMachine M).toAlg u k).pos p := by
            have hcast : ∀ (x₁ : V) (hx : x₁ = (runState N (boundedDFSMachine M).toAlg u k).pos),
                stepVertex N x₁ ⟨p.val, hx.symm ▸ p.isLt⟩ =
                  stepVertex N (runState N (boundedDFSMachine M).toAlg u k).pos p := by
              rintro _ rfl; rfl
            exact hcast _ hpos
          have hq_eq : (entryPort N (runState N (exploMachine F hC).toAlg v₀ (t₀ + k)).pos
              ⟨p.val, hpos.symm ▸ p.isLt⟩).val =
              (entryPort N (runState N (boundedDFSMachine M).toAlg u k).pos p).val := by
            have hcast : ∀ (x₁ : V) (hx : x₁ = (runState N (boundedDFSMachine M).toAlg u k).pos),
                (entryPort N x₁ ⟨p.val, hx.symm ▸ p.isLt⟩).val =
                  (entryPort N (runState N (boundedDFSMachine M).toAlg u k).pos p).val := by
              rintro _ rfl; rfl
            exact hcast _ hpos
          refine ⟨h1.1.trans (hpos_eq.trans h2.1.symm), h1.2.1.trans h2.2.1.symm,
            ?_, fun w hw => ?_⟩
          · rw [h1.2.2.1, hst, h2.2.2.1, exploMachine_update_exploring, hq_eq,
              congrArg (fun x => G.degree x) hpos_eq]
          · rw [h1.2.2.2, hpos_eq]
            rw [h2.2.2.2] at hw
            rcases List.mem_cons.1 hw with rfl | hwt
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hvis w hwt)
      · have hh1 : (runState N (exploMachine F hC).toAlg v₀ (t₀ + k)).halted = true :=
          hhalt.trans hh2
        rw [runState_succ, runState_succ, runStep_of_halted N _ hh1, runStep_of_halted N _ hh2]
        exact ⟨hpos, hhalt, hst, hvis⟩
  obtain ⟨k, hkHalt, hkAll⟩ := boundedSizeExplore_explores hConn N hSize u
  have hs := hsim k
  exact ⟨t₀ + k, hs.2.1.trans hkHalt, fun w => hs.2.2.2 w (hkAll w)⟩

/-- Helper lemma: running `exploMachine` from `.checking idx vc` (where `vc` was just initialized
with `vc.descending = true`) reaches a later step back at `u` where either `.exploring M ...`
is entered (for a matching pair `idx`), or `advanceExplo F hC (G.degree u) (idx + 1)` is entered.
-/
private theorem exploMachine_finish_check {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (F : Set CanonGraph) (hC : SatisfiesConditionC F)
    (u : V) (idx t₀ : ℕ)
    (hpos₀ : (runState N (exploAlg F hC) u t₀).pos = u)
    (hh₀ : (runState N (exploAlg F hC) u t₀).halted = false)
    (hst₀ : (exploMachine F hC).stateOf (runState N (exploAlg F hC) u t₀).history =
      .checking idx (ViewCheckState.init (canonEnum F (pairAt F idx).1).1 (pairAt F idx).2.val
        (depthWitness F hC (pairAt F idx).1 (pairAt F idx).2) (G.degree u)))
    (hdesc₀ : (ViewCheckState.init (canonEnum F (pairAt F idx).1).1 (pairAt F idx).2.val
        (depthWitness F hC (pairAt F idx).1 (pairAt F idx).2) (G.degree u)).descending = true) :
    ∃ t₁ > t₀,
      (runState N (exploAlg F hC) u t₁).pos = u ∧
      (runState N (exploAlg F hC) u t₁).halted = false ∧
      ((truncatedView N u (depthWitness F hC (pairAt F idx).1 (pairAt F idx).2) =
          truncatedView (canonEnum F (pairAt F idx).1).1.toPortNumbering (pairAt F idx).2
            (depthWitness F hC (pairAt F idx).1 (pairAt F idx).2) ∧
        (exploMachine F hC).stateOf (runState N (exploAlg F hC) u t₁).history =
          .exploring (maxSizeUpTo F (rangeWitness F hC (pairAt F idx).1 (pairAt F idx).2))
            ((boundedDFSMachine
              (maxSizeUpTo F (rangeWitness F hC (pairAt F idx).1 (pairAt F idx).2))).init
                (G.degree u))) ∨
       (truncatedView N u (depthWitness F hC (pairAt F idx).1 (pairAt F idx).2) ≠
           truncatedView (canonEnum F (pairAt F idx).1).1.toPortNumbering (pairAt F idx).2
             (depthWitness F hC (pairAt F idx).1 (pairAt F idx).2) ∧
        (exploMachine F hC).stateOf (runState N (exploAlg F hC) u t₁).history =
          advanceExplo F hC (G.degree u) (idx + 1))) := by
  dsimp only [exploAlg] at hpos₀ hh₀ hst₀ ⊢
  let pv := pairAt F idx
  let target := (canonEnum F pv.1).1
  let targetNode := pv.2.val
  let depth := depthWitness F hC pv.1 pv.2
  let vc0 := ViewCheckState.init target targetNode depth (G.degree u)
  let M_vc := ViewCheckState.toMachine target targetNode depth
  let posVC : ℕ → V := fun k => (runState N M_vc.toAlg u k).pos
  let stVC : ℕ → ViewCheckState := fun k => M_vc.stateOf (runState N M_vc.toAlg u k).history
  have hnotDone₀ : vc0.isDone = false := by
    simp only [ViewCheckState.isDone, Bool.and_eq_false_iff, Bool.not_eq_false']
    exact Or.inr hdesc₀
  obtain ⟨hpos0, hst0, K₀, hK0_pos, matched, hposK0, hK0_done, hK0_mat, hmatch_iff, hBefore⟩ :=
    viewCheck_first_done N target targetNode depth pv.2.isLt u hnotDone₀
  have hstepLock : ∀ k < K₀,
      (runState N (exploMachine F hC).toAlg u (t₀ + k)).pos = posVC k →
      (runState N (exploMachine F hC).toAlg u (t₀ + k)).halted = false →
      (exploMachine F hC).stateOf (runState N (exploMachine F hC).toAlg u (t₀ + k)).history =
        .checking idx (stVC k) →
      (runState N (exploMachine F hC).toAlg u (t₀ + (k + 1))).pos = posVC (k + 1) ∧
      (runState N (exploMachine F hC).toAlg u (t₀ + (k + 1))).halted = false ∧
      (exploMachine F hC).stateOf
          (runState N (exploMachine F hC).toAlg u (t₀ + (k + 1))).history =
        if (stVC (k + 1)).isDone then
          if (stVC (k + 1)).matched then
            let M := maxSizeUpTo F (rangeWitness F hC pv.1 pv.2)
            .exploring M ((boundedDFSMachine M).init (G.degree (posVC (k + 1))))
          else
            advanceExplo F hC (G.degree (posVC (k + 1))) (idx + 1)
        else
          .checking idx (stVC (k + 1)) := by
    intro k hk hposk hhk hstk
    rcases hBefore k hk with ⟨_, p, hp, hposNext, hstNext⟩
    have hact1 : (exploMachine F hC).step
        (G.degree (runState N (exploMachine F hC).toAlg u (t₀ + k)).pos)
        ((exploMachine F hC).stateOf
          (runState N (exploMachine F hC).toAlg u (t₀ + k)).history) =
        some ⟨p.val, hposk.symm ▸ p.isLt⟩ := by
      rw [hstk]
      change (stVC k).step _ = _
      have hcast : ∀ (x₁ : V) (hx : x₁ = posVC k),
          (stVC k).step (G.degree x₁) = some ⟨p.val, hx.symm ▸ p.isLt⟩ := by
        rintro _ rfl; exact hp
      exact hcast _ hposk
    rw [← Nat.add_assoc]
    have h1 := AgentMachine.runState_succ_of_step_some N (exploMachine F hC) u (t₀ + k) hhk hact1
    have hpos_eq : stepVertex N (runState N (exploMachine F hC).toAlg u (t₀ + k)).pos
        ⟨p.val, hposk.symm ▸ p.isLt⟩ = stepVertex N (posVC k) p := by
      have hcast : ∀ (x₁ : V) (hx : x₁ = posVC k),
          stepVertex N x₁ ⟨p.val, hx.symm ▸ p.isLt⟩ = stepVertex N (posVC k) p := by
        rintro _ rfl; rfl
      exact hcast _ hposk
    have hq_eq : (entryPort N (runState N (exploMachine F hC).toAlg u (t₀ + k)).pos
        ⟨p.val, hposk.symm ▸ p.isLt⟩).val = (entryPort N (posVC k) p).val := by
      have hcast : ∀ (x₁ : V) (hx : x₁ = posVC k),
          (entryPort N x₁ ⟨p.val, hx.symm ▸ p.isLt⟩).val = (entryPort N (posVC k) p).val := by
        rintro _ rfl; rfl
      exact hcast _ hposk
    have hpos_succ : (runState N (exploMachine F hC).toAlg u (t₀ + k + 1)).pos = posVC (k + 1) :=
      h1.1.trans (hpos_eq.trans hposNext.symm)
    refine ⟨hpos_succ, h1.2.1, ?_⟩
    rw [h1.2.2.1, hstk, exploMachine_update_checking, hq_eq,
      congrArg (fun x => G.degree x) hpos_eq, ← hstNext,
      ← congrArg (fun x => G.degree x) hposNext]
  have hsync : ∀ k < K₀,
      (runState N (exploMachine F hC).toAlg u (t₀ + k)).pos = posVC k ∧
      (runState N (exploMachine F hC).toAlg u (t₀ + k)).halted = false ∧
      (exploMachine F hC).stateOf (runState N (exploMachine F hC).toAlg u (t₀ + k)).history =
        .checking idx (stVC k) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨by dsimp only [posVC]; rw [Nat.add_zero, hpos0]; exact hpos₀, hh₀,
        by dsimp only [stVC]; rw [Nat.add_zero, hst0]; exact hst₀⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨hposk, hhk, hstk⟩
      rcases hstepLock k (by omega) hposk hhk hstk with ⟨hpos1, hh1, hst1⟩
      have hnd := (hBefore (k + 1) hk).1
      rw [hnd] at hst1
      exact ⟨hpos1, hh1, by simpa using hst1⟩
  have hlast := hsync (K₀ - 1) (by omega)
  have hfin := hstepLock (K₀ - 1) (by omega) hlast.1 hlast.2.1 hlast.2.2
  have hK0_rw : K₀ - 1 + 1 = K₀ := by omega
  rw [hK0_rw] at hfin
  refine ⟨t₀ + K₀, by omega, hfin.1.trans hposK0, hfin.2.1, ?_⟩
  have hstFin := hfin.2.2
  rw [hK0_done, congrArg (fun x => G.degree x) hposK0, hK0_mat] at hstFin
  cases matched with
  | true =>
    left
    exact ⟨hmatch_iff.1 rfl, by simpa using hstFin⟩
  | false =>
    right
    exact ⟨fun heq => by simpa using hmatch_iff.2 heq, by simpa using hstFin⟩

/-- **Lemma 2.2 (, `main.tex:279-281`)**: for every infinite family `F` satisfying
Condition `C`, Algorithm `Explo(F)` explores every graph of `F` starting from any node. -/
theorem exploAlg_explores {F : Set CanonGraph} (hInf : F.Infinite) (hC : SatisfiesConditionC F) :
    ExploresFamily (exploAlg F hC) F := by
  classical
  intro G hG v
  obtain ⟨i₀, hi₀⟩ := exists_canonEnum_eq hInf hG
  subst hi₀
  let N := (canonEnum F i₀).1.toPortNumbering
  let d := (canonEnum F i₀).1.toSimpleGraph.degree v
  obtain ⟨idx₀, hidx₀⟩ := exists_pairAt_eq F i₀ v
  have hP0 : ∀ startIdx ≤ idx₀, ∃ idx, startIdx ≤ idx ∧
      let pv := pairAt F idx
      (ViewCheckState.init (canonEnum F pv.1).1 pv.2.val
        (depthWitness F hC pv.1 pv.2) d).matched = true := by
    intro startIdx hle
    refine ⟨idx₀, hle, ?_⟩
    rw [hidx₀]
    have hdpos := depthWitness_pos hC i₀ v
    simp only [ViewCheckState.init, hdpos, ↓reduceIte, decide_eq_true_eq]
    dsimp only [expectedDegree]
    rw [dite_eq_left_of_eq_true (eq_true v.isLt)]
    simp [d]
  have hfrom : ∀ rem curIdx t₀,
      idx₀ - curIdx = rem →
      curIdx ≤ idx₀ →
      (runState N (exploAlg F hC) v t₀).pos = v →
      (runState N (exploAlg F hC) v t₀).halted = false →
      (exploMachine F hC).stateOf (runState N (exploAlg F hC) v t₀).history =
        advanceExplo F hC d curIdx →
      ExploresGraph (exploAlg F hC) N v := by
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ih =>
      intro curIdx t₀ hrem hle hpos₀ hh₀ hst₀
      have hex := hP0 curIdx hle
      let idx₁ := Nat.find hex
      have hspec := Nat.find_spec hex
      have hidx₁_le : idx₁ ≤ idx₀ := Nat.find_min' hex ⟨hle, by
        rw [hidx₀]
        have hdpos := depthWitness_pos hC i₀ v
        simp only [ViewCheckState.init, hdpos, ↓reduceIte, decide_eq_true_eq]
        dsimp only [expectedDegree]
        rw [dite_eq_left_of_eq_true (eq_true v.isLt)]
        simp [d]⟩
      let pv₁ := pairAt F idx₁
      let vc₁ := ViewCheckState.init (canonEnum F pv₁.1).1 pv₁.2.val
        (depthWitness F hC pv₁.1 pv₁.2) d
      have hadv : advanceExplo F hC d curIdx =
          if vc₁.descending then .checking idx₁ vc₁
          else
            let M := maxSizeUpTo F (rangeWitness F hC pv₁.1 pv₁.2)
            .exploring M ((boundedDFSMachine M).init d) := by
        dsimp only [advanceExplo]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        dsimp only [idx₁, pv₁, vc₁]
        split_ifs <;> rfl
      rw [hadv] at hst₀
      cases hdesc : vc₁.descending
      · simp only [hdesc, Bool.false_eq_true, ↓reduceIte] at hst₀
        have hd_pos : 0 < depthWitness F hC pv₁.1 pv₁.2 := depthWitness_pos hC pv₁.1 pv₁.2
        have hmat : vc₁.matched = true := hspec.2
        have hdeg0 : d = 0 := by
          have : (vc₁.matched && decide (0 < depthWitness F hC pv₁.1 pv₁.2 ∧ 0 < d)) = false :=
            hdesc
          rw [hmat, Bool.true_and, decide_eq_false_iff_not] at this
          omega
        have hdegTarget : (canonEnum F pv₁.1).1.toSimpleGraph.degree pv₁.2 = 0 := by
          simp only [vc₁, ViewCheckState.init, hd_pos, ↓reduceIte, decide_eq_true_eq] at hmat
          dsimp only [expectedDegree] at hmat
          rw [dite_eq_left_of_eq_true (eq_true pv₁.2.isLt)] at hmat
          simp only [List.reverse_nil, followWalk_nil, Option.map_some, Option.some.injEq] at hmat
          exact hmat.trans hdeg0
        have htvEq : truncatedView N v (depthWitness F hC pv₁.1 pv₁.2) =
            truncatedView (canonEnum F pv₁.1).1.toPortNumbering pv₁.2
              (depthWitness F hC pv₁.1 pv₁.2) := by
          ext w
          simp only [mem_truncatedView_iff]
          cases w with
          | nil => simp
          | cons s rest =>
            rcases s with ⟨p, q⟩
            have h1 : followWalk N v ((p, q) :: rest) = none := by
              rw [followWalk_cons]
              have hnot : ¬ p < (canonEnum F i₀).1.toSimpleGraph.degree v := by
                change ¬ p < d; omega
              rw [dite_eq_right_of_eq_false (eq_false hnot)]
            have h2 : followWalk (canonEnum F pv₁.1).1.toPortNumbering pv₁.2 ((p, q) :: rest) =
                none := by
              rw [followWalk_cons]
              have hnot : ¬ p < (canonEnum F pv₁.1).1.toSimpleGraph.degree pv₁.2 := by omega
              rw [dite_eq_right_of_eq_false (eq_false hnot)]
            simp [h1, h2]
        have hi0_le : i₀ ≤ rangeWitness F hC pv₁.1 pv₁.2 := by
          by_contra hgt
          exact depthWitness_rangeWitness_spec hC pv₁.1 pv₁.2 (by omega) v htvEq.symm
        have hSize : Fintype.card (Fin (canonEnum F i₀).1.size) ≤
            maxSizeUpTo F (rangeWitness F hC pv₁.1 pv₁.2) := by
          rw [Fintype.card_fin]
          exact size_le_maxSizeUpTo F hi0_le
        exact exploMachine_from_exploring (canonEnum F i₀).1.valid.connected N F hC v v t₀ _
          hSize hpos₀ hh₀ hst₀
      · simp only [hdesc, ↓reduceIte] at hst₀
        obtain ⟨t₁, _, hpos₁, hh₁, hMatch | hNext⟩ :=
          exploMachine_finish_check N F hC v idx₁ t₀ hpos₀ hh₀ hst₀ hdesc
        · rcases hMatch with ⟨htvEq, hst₁⟩
          have hi0_le : i₀ ≤ rangeWitness F hC pv₁.1 pv₁.2 := by
            by_contra hgt
            exact depthWitness_rangeWitness_spec hC pv₁.1 pv₁.2 (by omega) v htvEq.symm
          have hSize : Fintype.card (Fin (canonEnum F i₀).1.size) ≤
              maxSizeUpTo F (rangeWitness F hC pv₁.1 pv₁.2) := by
            rw [Fintype.card_fin]
            exact size_le_maxSizeUpTo F hi0_le
          exact exploMachine_from_exploring (canonEnum F i₀).1.valid.connected N F hC v v t₁ _
            hSize hpos₁ hh₁ hst₁
        · rcases hNext with ⟨htvNe, hst₁⟩
          have hne_idx : idx₁ ≠ idx₀ := by
            intro heq
            subst heq
            have : pv₁ = ⟨i₀, v⟩ := hidx₀
            apply htvNe
            change truncatedView N v (depthWitness F hC pv₁.1 pv₁.2) =
              truncatedView (canonEnum F pv₁.1).1.toPortNumbering pv₁.2
                (depthWitness F hC pv₁.1 pv₁.2)
            rw [this]
          have hlt_rem : idx₀ - (idx₁ + 1) < rem := by
            have := hspec.1
            omega
          exact ih (idx₀ - (idx₁ + 1)) hlt_rem (idx₁ + 1) t₁ rfl (by omega) hpos₁ hh₁ hst₁
  exact hfrom idx₀ 0 0 (by omega) (Nat.zero_le _)
    (by simp [runState_zero]) (by simp [runState_zero])
    (by simp [runState_zero, exploMachine, d])

/-- **Theorem 2.1 (`main.tex:289-291`)**: an infinite family of graphs is explorable if and only
if it satisfies Condition `C`. -/
theorem isExplorable_iff_conditionC {F : Set CanonGraph} (hInf : F.Infinite) :
    IsExplorable F ↔ SatisfiesConditionC F :=
  ⟨fun hExp => by
    by_contra hNotC
    exact not_isExplorable_of_not_conditionC hInf hNotC hExp,
   fun hC => ⟨exploAlg F hC, exploAlg_explores hInf hC⟩⟩

end Papers.arxiv_2303_10394

end
