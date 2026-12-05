module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krish Matta, Xiaoyuan Liu, Ilya Safro,
   "Decomposition Based Refinement for the Network Interdiction Problem", arXiv:2307.07577,
   https://arxiv.org/abs/2307.07577. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07577.QUBO

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

/-!
# Shortest-Path Hitting Property and Decomposition-Based Refinement Algorithms

This module formalizes Section 4 (`main.tex:141-283`) of Matta, Liu, and Safro
(`arXiv:2307.07577`): the shortest-path arc-hitting necessity property (`main.tex:156`), the
`SOLVE` and `PARTITION` specifications (`main.tex:146-154`), Algorithm 1 (`alg:init`, initial
solution generation, `main.tex:160-207`), Algorithm 2 (`alg:refine`, solution refinement,
`main.tex:209-283`), a counterexample documenting the missing `best-length` update in the literal
pseudocode (`main.tex:194-199, 245-250`), and exact global optimality of a single refinement step
when the partition contains the full vertex set.

## Main definitions

* `Papers.arxiv_2307_07577.findPartition`: partition-block lookup for a node (`alg:init:182-188`).
* `Papers.arxiv_2307_07577.IsValidSubproblemSolver`: specification of `SOLVE`
  (`main.tex:152-154`).
* `Papers.arxiv_2307_07577.CandidateState`, `updateCandidates`, `literalUpdateCandidates`:
  prose-faithful vs. literal pseudocode candidate-set updates (`main.tex:156, 194-199, 245-250`).
* `Papers.arxiv_2307_07577.initialSolutionGen`: Algorithm 1 (`alg:init`).
* `Papers.arxiv_2307_07577.RefineState`, `refineStep`, `solutionRefinement`: Algorithm 2
  (`alg:refine`).

## Main results

* `Papers.arxiv_2307_07577.calcLength_union_eq_of_disjoint_shortestPath` and
  `Papers.arxiv_2307_07577.exists_arc_mem_of_calcLength_lt`: interdicting arcs outside a shortest
  `s`–`t` path cannot increase `CALC-LENGTH`, so any strictly improving increment must intersect
  every current shortest `s`–`t` path (`main.tex:156`).
* `Papers.arxiv_2307_07577.literalUpdateCandidates_empty_counterexample`: without updating
  `best-length ← curr-length`, the literal pseudocode leaves `next-sols = ∅` whenever a strictly
  improving solution is found (`main.tex:194-199, 245-250`).
* `Papers.arxiv_2307_07577.initialSolutionGen_feasible` and
  `Papers.arxiv_2307_07577.initialSolutionGen_monotone`: Algorithm 1 preserves budget feasibility
  and is monotonically non-decreasing in `CALC-LENGTH`.
* `Papers.arxiv_2307_07577.solutionRefinement_feasible` and
  `Papers.arxiv_2307_07577.solutionRefinement_ge_initial`: Algorithm 2 terminates in `λ` steps,
  preserves budget feasibility, and never degrades the initial solution.
* `Papers.arxiv_2307_07577.refineStep_exact_of_univ_partition`: when `Finset.univ` is a partition
  block, `t` is evaluated, and `SOLVE` maximizes Eq. `(3)` over `ℤ` with `P > M`, one refinement
  step attains the exact global `spniOptimum`.
-/

public section

namespace Papers.arxiv_2307_07577

open TauCeti

universe u v w

/-! ### Shortest-Path Hitting Necessity (`main.tex:156`) -/

section ShortestPathHitting

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] [DecidableEq (Arc Q)]
variable [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- **Invariance Outside a Shortest Path (`main.tex:156`)**: if `p` is a shortest `s`–`t` path
under `A'` and `B` contains no arc of `p`, then interdicting `A' ∪ B` leaves `CALC-LENGTH`
unchanged. -/
theorem calcLength_union_eq_of_disjoint_shortestPath
    {P : SPNIInstance Q K} {A' B : InterdictionSet Q} {p : ArrowWalk Q P.source P.sink}
    (hp : IsShortestSTPath P A' p) (hdisj : ∀ a ∈ B, a ∉ p.arrows) :
    calcLength P (A' ∪ B) = calcLength P A' := by
  apply le_antisymm
  · have hcongr : walkLength (effectiveWeight P (A' ∪ B)) p =
        walkLength (effectiveWeight P A') p := by
      refine walkLength_congr_on_arrows p fun a ha ↦ ?_
      have haB : a ∉ B := fun hB ↦ hdisj a hB ha
      by_cases haA : a ∈ A'
      · rw [effectiveWeight_apply_of_mem (Finset.mem_union_left B haA),
          effectiveWeight_apply_of_mem haA]
      · have haAB : a ∉ A' ∪ B := by simp [haA, haB]
        rw [effectiveWeight_apply_of_notMem haAB, effectiveWeight_apply_of_notMem haA]
    calc
      calcLength P (A' ∪ B)
          ≤ ((walkLength (effectiveWeight P (A' ∪ B)) p : K) : WithTop K) :=
        calcLength_le_walkLength P (A' ∪ B) p
      _ = ((walkLength (effectiveWeight P A') p : K) : WithTop K) := by rw [hcongr]
      _ = calcLength P A' := hp.walkLength_eq
  · exact calcLength_mono P Finset.subset_union_left

/-- Single-arc corollary (`main.tex:156`): adding an arc not on a shortest `s`–`t` path `p` does
not change `CALC-LENGTH(P, A')`. -/
theorem calcLength_insert_eq_of_notMem_shortestPath
    {P : SPNIInstance Q K} {A' : InterdictionSet Q} {a : Arc Q}
    {p : ArrowWalk Q P.source P.sink}
    (hp : IsShortestSTPath P A' p) (ha : a ∉ p.arrows) :
    calcLength P (insert a A') = calcLength P A' := by
  have hrew : insert a A' = A' ∪ {a} := by
    ext x
    simp
  rw [hrew]
  exact calcLength_union_eq_of_disjoint_shortestPath hp fun b hb ↦ by
    rw [Finset.mem_singleton.1 hb]
    exact ha

/-- **Shortest-Path Hitting Necessity (`main.tex:156`)**: if adding `B` to `A'` strictly increases
`CALC-LENGTH`, then `B` must contain at least one arc of every shortest `s`–`t` path under `A'`. -/
theorem exists_arc_mem_of_calcLength_lt
    {P : SPNIInstance Q K} {A' B : InterdictionSet Q}
    (hlt : calcLength P A' < calcLength P (A' ∪ B))
    {p : ArrowWalk Q P.source P.sink} (hp : IsShortestSTPath P A' p) :
    ∃ a ∈ B, a ∈ p.arrows := by
  by_contra h
  push Not at h
  exact hlt.ne' (calcLength_union_eq_of_disjoint_shortestPath hp h)

end ShortestPathHitting

/-! ### Partition Lookup, `SOLVE` Specification, and Candidate-Set Updates -/

section Helpers

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

/-- Lookup the partition block containing `node` in `parts` (matching `alg:init:182-188` and
`alg:refine:233-239, 261-267`, returning the last matching block or `∅` if none contains `node`).
-/
def findPartition [DecidableEq V] (parts : List (Finset V)) (node : V) : Finset V :=
  parts.foldl (fun acc N_p' ↦ if node ∈ N_p' then N_p' else acc) ∅

/-- Auxiliary characterization of `findPartition` fold step. -/
private theorem findPartition_foldl_mem [DecidableEq V] (node : V) :
    ∀ (parts : List (Finset V)) (acc : Finset V),
      (∃ N_p ∈ parts, node ∈ N_p) →
      let res := parts.foldl (fun a N_p' ↦ if node ∈ N_p' then N_p' else a) acc
      res ∈ parts ∧ node ∈ res := by
  intro parts
  induction parts with
  | nil =>
    intro _ ⟨_, hmem, _⟩
    exact absurd hmem List.not_mem_nil
  | cons p ps ih =>
    intro acc h
    dsimp only [List.foldl_cons]
    by_cases htail : ∃ N_p ∈ ps, node ∈ N_p
    · obtain ⟨hmem, hnode⟩ := ih (if node ∈ p then p else acc) htail
      exact ⟨List.mem_cons_of_mem p hmem, hnode⟩
    · have hp : node ∈ p := by
        rcases h with ⟨N_p, hmem, hnode⟩
        rcases List.mem_cons.1 hmem with rfl | hmem'
        · exact hnode
        · exact absurd ⟨N_p, hmem', hnode⟩ htail
      have hconst : ∀ (l : List (Finset V)) (a : Finset V),
          (∀ N_p ∈ l, node ∉ N_p) →
          l.foldl (fun x N_p' ↦ if node ∈ N_p' then N_p' else x) a = a := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons q qs ihq =>
          intro a hall
          have hq : node ∉ q := hall q List.mem_cons_self
          have hqs : ∀ N_p ∈ qs, node ∉ N_p := fun N hN ↦ hall N (List.mem_cons_of_mem q hN)
          simp only [List.foldl_cons, hq, ↓reduceIte]
          exact ihq a hqs
      have hall : ∀ N_p ∈ ps, node ∉ N_p := fun N hN hnode ↦ htail ⟨N, hN, hnode⟩
      simp only [hp, ↓reduceIte]
      rw [hconst ps p hall]
      exact ⟨List.mem_cons_self, hp⟩

/-- Whenever `parts` covers `node`, `findPartition parts node` is a member of `parts` containing
`node`. -/
theorem findPartition_mem_of_exists [DecidableEq V] {parts : List (Finset V)} {node : V}
    (h : ∃ N_p ∈ parts, node ∈ N_p) :
    findPartition parts node ∈ parts ∧ node ∈ findPartition parts node :=
  findPartition_foldl_mem node parts ∅ h

/-- If `parts = [Finset.univ]`, `findPartition` returns `Finset.univ` for every node. -/
@[simp]
theorem findPartition_singleton_univ [Fintype V] [DecidableEq V] (node : V) :
    findPartition [Finset.univ] node = Finset.univ := by
  simp [findPartition]

/-- Specification of the subproblem solver `SOLVE(P, N_p, t', A')` (`main.tex:152-154`):
given a budget-feasible working solution `A'`, `SOLVE` returns a budget-feasible solution `A''`
that leaves all arcs outside `A_p` unchanged. -/
def IsValidSubproblemSolver [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [Zero K] [LE K] (P : SPNIInstance Q K)
    (solve : Finset V → V → InterdictionSet Q → InterdictionSet Q) : Prop :=
  (∀ (N_p : Finset V) (t' : V) (A' : InterdictionSet Q),
    IsFeasibleInterdiction P A' → IsFeasibleInterdiction P (solve N_p t' A')) ∧
  (∀ (N_p : Finset V) (t' : V) (A' : InterdictionSet Q),
    IsFeasibleInterdiction P A' →
    ∀ a : Arc Q, a ∉ associatedArcs Q N_p → (a ∈ solve N_p t' A' ↔ a ∈ A'))

/-- Any subproblem solver built by recombining a subproblem-budget-feasible `X_p` with `A'`
satisfies `IsValidSubproblemSolver` (connects directly to `subproblem_qubo_exact_penalty` in
`QUBO.lean`). -/
theorem isValidSubproblemSolver_of_recombine [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [Zero K] [LE K] (P : SPNIInstance Q K)
    (subSolve : Finset V → V → InterdictionSet Q → InterdictionSet Q)
    (hbud : ∀ (N_p : Finset V) (t' : V) (A' : InterdictionSet Q),
      IsFeasibleInterdiction P A' → (subSolve N_p t' A').card ≤ subBudget P A' N_p) :
    IsValidSubproblemSolver P (fun N_p t' A' ↦ recombineSolution A' N_p (subSolve N_p t' A')) := by
  refine ⟨fun N_p t' A' hA' ↦ recombineSolution_feasible hA' (hbud N_p t' A' hA'),
    fun N_p t' A' _ a ha ↦ recombineSolution_outside_iff ha⟩

/-- Candidate-set state `(next-sols, best-length)` maintained during the inner node loop of
Algorithms 1 and 2 (`main.tex:177-200, 219-251`). -/
@[ext]
structure CandidateState {V : Type u} (Q : V → V → Type v) (K : Type w) where
  /-- Current tied best candidate interdiction sets (`next-sols`). -/
  nextSols : Finset (InterdictionSet Q)
  /-- Best `s`–`t` path length found so far (`best-length`). -/
  bestLength : WithTop K

/-- Prose-faithful candidate update (`main.tex:156`): if `currLen > bestLength`, reset
`nextSols := {currSol}` and update `bestLength := currLen`; if `currLen = bestLength`, insert
`currSol` into `nextSols`; otherwise leave unchanged. -/
def updateCandidates [DecidableEq (Arc Q)] [LinearOrder K]
    (st : CandidateState Q K) (currSol : InterdictionSet Q) (currLen : WithTop K) :
    CandidateState Q K :=
  if st.bestLength < currLen then
    { nextSols := {currSol}, bestLength := currLen }
  else if currLen = st.bestLength then
    { nextSols := insert currSol st.nextSols, bestLength := st.bestLength }
  else
    st

/-- Literal pseudocode candidate update (`alg:init:194-199`, `alg:refine:245-250`), which clears
`next-sols ← ∅` when `curr-length > best-length` without updating `best-length`. -/
def literalUpdateCandidates [DecidableEq (Arc Q)] [LinearOrder K]
    (st : CandidateState Q K) (currSol : InterdictionSet Q) (currLen : WithTop K) :
    CandidateState Q K :=
  let s1 := if st.bestLength < currLen then ∅ else st.nextSols
  let s2 := if currLen = st.bestLength then insert currSol s1 else s1
  { nextSols := s2, bestLength := st.bestLength }

/-- **Counterexample to Literal `alg:init:194-199` / `alg:refine:245-250`**: whenever a candidate
strictly improves on `best-length`, the literal pseudocode (omitting `best-length ← curr-length`)
returns `next-sols = ∅`, leaving the subsequent random draw `A' ←_R next-sols` without any
element. -/
theorem literalUpdateCandidates_empty_counterexample [DecidableEq (Arc Q)] [LinearOrder K]
    (st : CandidateState Q K) (currSol : InterdictionSet Q) {currLen : WithTop K}
    (hlt : st.bestLength < currLen) :
    (literalUpdateCandidates st currSol currLen).nextSols = ∅ := by
  unfold literalUpdateCandidates
  have hne : currLen ≠ st.bestLength := hlt.ne'
  simp [hlt, hne]

/-- `updateCandidates` preserves non-emptiness, raises `bestLength` to at least `currLen`, and
maintains that every candidate in `nextSols` is feasible and attains `bestLength`. -/
theorem updateCandidates_invariant [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    {P : SPNIInstance Q K} {st : CandidateState Q K} {currSol : InterdictionSet Q}
    (hne : st.nextSols.Nonempty)
    (hfeas : ∀ S ∈ st.nextSols, IsFeasibleInterdiction P S ∧ calcLength P S = st.bestLength)
    (hcurr : IsFeasibleInterdiction P currSol) :
    let st' := updateCandidates st currSol (calcLength P currSol)
    st'.nextSols.Nonempty ∧
    st.bestLength ≤ st'.bestLength ∧
    calcLength P currSol ≤ st'.bestLength ∧
    ∀ S ∈ st'.nextSols, IsFeasibleInterdiction P S ∧ calcLength P S = st'.bestLength := by
  unfold updateCandidates
  split_ifs with hlt heq
  · refine ⟨Finset.singleton_nonempty currSol, hlt.le, le_rfl, ?_⟩
    intro S hS
    rw [Finset.mem_singleton.1 hS]
    exact ⟨hcurr, rfl⟩
  · refine ⟨⟨currSol, Finset.mem_insert_self _ _⟩, le_rfl, heq.le, ?_⟩
    intro S hS
    rcases Finset.mem_insert.1 hS with rfl | hS'
    · exact ⟨hcurr, heq⟩
    · exact hfeas S hS'
  · have hle : calcLength P currSol ≤ st.bestLength := le_of_not_gt hlt
    exact ⟨hne, le_rfl, hle, hfeas⟩

end Helpers

/-! ### Algorithm 1 (`alg:init`) and Algorithm 2 (`alg:refine`) -/

section Algorithms

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

/-- Inner `for each node ∈ nodes` evaluation loop shared by Algorithm 1 (`main.tex:181-200`) and
the primary phase of Algorithm 2 (`main.tex:232-251`). -/
def evalNodesLoop [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] [DecidableEq (Arc Q)]
    [AddCommMonoid K] [LinearOrder K]
    (P : SPNIInstance Q K) (solve : Finset V → V → InterdictionSet Q → InterdictionSet Q)
    (parts : List (Finset V)) (A' : InterdictionSet Q)
    (nodes : List V) (initState : CandidateState Q K) : CandidateState Q K :=
  nodes.foldl
    (fun st node ↦
      let N_p := findPartition parts node
      let currSol := solve N_p node A'
      updateCandidates st currSol (calcLength P currSol))
    initState

/-- Loop invariant for `evalNodesLoop`: preserves non-emptiness, feasibility, and exact
`bestLength` tracking, while guaranteeing `bestLength` is at least every evaluated node's
`SOLVE` outcome. -/
theorem evalNodesLoop_invariant [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    {P : SPNIInstance Q K} {solve : Finset V → V → InterdictionSet Q → InterdictionSet Q}
    (hsolve : IsValidSubproblemSolver P solve) (parts : List (Finset V))
    {A' : InterdictionSet Q} (hA' : IsFeasibleInterdiction P A') (nodes : List V)
    {st : CandidateState Q K}
    (hne : st.nextSols.Nonempty)
    (hfeas : ∀ S ∈ st.nextSols, IsFeasibleInterdiction P S ∧ calcLength P S = st.bestLength) :
    let st' := evalNodesLoop P solve parts A' nodes st
    st'.nextSols.Nonempty ∧
    st.bestLength ≤ st'.bestLength ∧
    (∀ node ∈ nodes, calcLength P (solve (findPartition parts node) node A') ≤ st'.bestLength) ∧
    ∀ S ∈ st'.nextSols, IsFeasibleInterdiction P S ∧ calcLength P S = st'.bestLength := by
  induction nodes generalizing st with
  | nil =>
    exact ⟨hne, le_rfl, fun _ h ↦ absurd h List.not_mem_nil, hfeas⟩
  | cons u us ih =>
    unfold evalNodesLoop
    rw [List.foldl_cons]
    have hcurr : IsFeasibleInterdiction P (solve (findPartition parts u) u A') :=
      hsolve.1 (findPartition parts u) u A' hA'
    obtain ⟨hne1, hle1, hcurr_le, hfeas1⟩ := updateCandidates_invariant hne hfeas hcurr
    obtain ⟨hne2, hle2, hall2, hfeas2⟩ := ih hne1 hfeas1
    refine ⟨hne2, hle1.trans hle2, ?_, hfeas2⟩
    intro node hnode
    rcases List.mem_cons.1 hnode with rfl | hmem
    · exact hcurr_le.trans hle2
    · exact hall2 node hmem

/-- `evalNodesLoop` unconditionally preserves non-emptiness of `nextSols`. -/
private theorem evalNodesLoop_nonempty [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    (P : SPNIInstance Q K) (solve : Finset V → V → InterdictionSet Q → InterdictionSet Q)
    (parts : List (Finset V)) (A' : InterdictionSet Q) (nodes : List V)
    {st : CandidateState Q K} (hne : st.nextSols.Nonempty) :
    (evalNodesLoop P solve parts A' nodes st).nextSols.Nonempty := by
  induction nodes generalizing st with
  | nil => exact hne
  | cons u us ih =>
    unfold evalNodesLoop
    rw [List.foldl_cons]
    apply ih
    unfold updateCandidates
    dsimp only
    split_ifs
    · exact Finset.singleton_nonempty _
    · exact ⟨_, Finset.mem_insert_self _ _⟩
    · exact hne

/-- State carried across iterations of Algorithm 1 (`alg:init`, `main.tex:160-207`). -/
@[ext]
structure InitState {V : Type u} (Q : V → V → Type v) where
  /-- Current working interdiction solution `A'`. -/
  sol : InterdictionSet Q
  /-- Previous shortest-path node list `prev-nodes`. -/
  prevNodes : List V

/-- One outer iteration of Algorithm 1 (`alg:init:172-205`), parameterized by the partition
`parts`, shortest-path node list `currNodes`, `SOLVE`, and a selector `choose` choosing a member
from the nonempty candidate set `next-sols`. -/
def initStep [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] [DecidableEq (Arc Q)]
    [AddCommMonoid K] [LinearOrder K]
    (P : SPNIInstance Q K) (solve : Finset V → V → InterdictionSet Q → InterdictionSet Q)
    (choose : ∀ s : Finset (InterdictionSet Q), s.Nonempty → InterdictionSet Q)
    (parts : List (Finset V)) (currNodes : List V) (st : InitState Q) : InitState Q :=
  let initCand : CandidateState Q K := { nextSols := {st.sol}, bestLength := calcLength P st.sol }
  let res := evalNodesLoop P solve parts st.sol (currNodes ++ st.prevNodes) initCand
  let hne := evalNodesLoop_nonempty P solve parts st.sol (currNodes ++ st.prevNodes)
    (Finset.singleton_nonempty st.sol)
  { sol := choose res.nextSols hne, prevNodes := currNodes }

/-- One iteration of Algorithm 1 preserves feasibility and never decreases `CALC-LENGTH`. -/
theorem initStep_invariant [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    {P : SPNIInstance Q K} {solve : Finset V → V → InterdictionSet Q → InterdictionSet Q}
    (hsolve : IsValidSubproblemSolver P solve)
    {choose : ∀ s : Finset (InterdictionSet Q), s.Nonempty → InterdictionSet Q}
    (hchoose : ∀ s hs, choose s hs ∈ s)
    (parts : List (Finset V)) (currNodes : List V) {st : InitState Q}
    (hfeas : IsFeasibleInterdiction P st.sol) :
    let st' := initStep P solve choose parts currNodes st
    IsFeasibleInterdiction P st'.sol ∧ calcLength P st.sol ≤ calcLength P st'.sol := by
  let initCand : CandidateState Q K := { nextSols := {st.sol}, bestLength := calcLength P st.sol }
  have h0 : ∀ S ∈ initCand.nextSols,
      IsFeasibleInterdiction P S ∧ calcLength P S = initCand.bestLength := by
    intro S hS
    rw [Finset.mem_singleton.1 hS]
    exact ⟨hfeas, rfl⟩
  obtain ⟨_, hle, _, hall⟩ :=
    evalNodesLoop_invariant hsolve parts hfeas (currNodes ++ st.prevNodes)
      (Finset.singleton_nonempty st.sol) h0
  unfold initStep
  dsimp only
  have hmem := hchoose _ (evalNodesLoop_nonempty P solve parts st.sol (currNodes ++ st.prevNodes)
    (st := initCand) (Finset.singleton_nonempty st.sol))
  obtain ⟨hfeas', heq'⟩ := hall _ hmem
  exact ⟨hfeas', heq' ▸ hle⟩

/-- **Algorithm 1: Initial Solution Generation (`alg:init`, `main.tex:160-207`)** run for `steps`
iterations (`steps = P.budget` in `alg:init:172`), starting from `A' = ∅`. -/
def initialSolutionGen [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] [DecidableEq (Arc Q)]
    [AddCommMonoid K] [LinearOrder K]
    (P : SPNIInstance Q K) (solve : Finset V → V → InterdictionSet Q → InterdictionSet Q)
    (choose : ∀ s : Finset (InterdictionSet Q), s.Nonempty → InterdictionSet Q)
    (partSeq : ℕ → List (Finset V)) (pathNodes : InterdictionSet Q → List V) :
    ℕ → InitState Q
  | 0 => { sol := ∅, prevNodes := pathNodes ∅ }
  | k + 1 =>
    let st := initialSolutionGen P solve choose partSeq pathNodes k
    initStep P solve choose (partSeq k) (pathNodes st.sol) st

/-- **Algorithm 1 Feasibility & Monotonicity (`alg:init`)**: after any `k` iterations (in
particular `k = P.budget`), Algorithm 1 produces a budget-feasible solution whose `CALC-LENGTH`
is monotonically non-decreasing in `k` (and hence `≥ CALC-LENGTH(P, ∅)`). -/
theorem initialSolutionGen_feasible_and_monotone [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq V] [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    {P : SPNIInstance Q K} {solve : Finset V → V → InterdictionSet Q → InterdictionSet Q}
    (hsolve : IsValidSubproblemSolver P solve)
    {choose : ∀ s : Finset (InterdictionSet Q), s.Nonempty → InterdictionSet Q}
    (hchoose : ∀ s hs, choose s hs ∈ s)
    (partSeq : ℕ → List (Finset V)) (pathNodes : InterdictionSet Q → List V) :
    (∀ k : ℕ, IsFeasibleInterdiction P
      (initialSolutionGen P solve choose partSeq pathNodes k).sol) ∧
    (∀ k : ℕ, calcLength P (initialSolutionGen P solve choose partSeq pathNodes k).sol ≤
      calcLength P (initialSolutionGen P solve choose partSeq pathNodes (k + 1)).sol) := by
  have hfeas : ∀ k : ℕ, IsFeasibleInterdiction P
      (initialSolutionGen P solve choose partSeq pathNodes k).sol := by
    intro k
    induction k with
    | zero => exact isFeasibleInterdiction_empty P
    | succ k ih => exact (initStep_invariant hsolve hchoose _ _ ih).1
  refine ⟨hfeas, fun k ↦ (initStep_invariant hsolve hchoose _ _ (hfeas k)).2⟩

/-- Algorithm 1 never produces a worse solution than the empty interdiction set. -/
theorem initialSolutionGen_ge_empty [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    {P : SPNIInstance Q K} {solve : Finset V → V → InterdictionSet Q → InterdictionSet Q}
    (hsolve : IsValidSubproblemSolver P solve)
    {choose : ∀ s : Finset (InterdictionSet Q), s.Nonempty → InterdictionSet Q}
    (hchoose : ∀ s hs, choose s hs ∈ s)
    (partSeq : ℕ → List (Finset V)) (pathNodes : InterdictionSet Q → List V) (k : ℕ) :
    calcLength P ∅ ≤
      calcLength P (initialSolutionGen P solve choose partSeq pathNodes k).sol := by
  have hmono := (initialSolutionGen_feasible_and_monotone hsolve hchoose partSeq pathNodes).2
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (hmono k)

/-- State carried across iterations of Algorithm 2 (`alg:refine`, `main.tex:209-283`). -/
@[ext]
structure RefineState {V : Type u} (Q : V → V → Type v) where
  /-- Current working interdiction solution `A'`. -/
  sol : InterdictionSet Q
  /-- Previous shortest-path node list `prev-nodes`. -/
  prevNodes : List V
  /-- Set of arcs whose temporary deletion did not improve the solution (`good-arcs`). -/
  goodArcs : InterdictionSet Q

/-- Fallback deletion-exploration loop of Algorithm 2 (`alg:refine:257-280`): tries temporarily
removing each candidate arc `arc` from `A' \ good-arcs`, solving over `nodes`, accepting strictly
improving solutions (`curr-length > prev-length`), and recording non-improving arcs in `good-arcs`.
-/
def refineFallbackArcs [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] [DecidableEq (Arc Q)]
    [AddCommMonoid K] [LinearOrder K]
    (P : SPNIInstance Q K) (solve : Finset V → V → InterdictionSet Q → InterdictionSet Q)
    (parts : List (Finset V)) (nodes : List V)
    (arcs : List (Arc Q)) (sol goodArcs : InterdictionSet Q) :
    InterdictionSet Q × InterdictionSet Q :=
  arcs.foldl
    (fun (acc : InterdictionSet Q × InterdictionSet Q) arc ↦
      if arc ∈ acc.1 ∧ arc ∉ acc.2 then
        let deleted := acc.1.erase arc
        let prevLen := calcLength P acc.1
        nodes.foldl
          (fun (inner : InterdictionSet Q × InterdictionSet Q) node ↦
            let part := findPartition parts node
            let currSol := solve part node deleted
            if prevLen < calcLength P currSol ∧ calcLength P inner.1 < calcLength P currSol then
              (currSol, inner.2)
            else
              (inner.1, insert arc inner.2))
          acc
      else
        acc)
    (sol, goodArcs)

/-- Inner node-loop invariant for the fallback phase of Algorithm 2. -/
private theorem refineFallbackInner_invariant [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    {P : SPNIInstance Q K} {solve : Finset V → V → InterdictionSet Q → InterdictionSet Q}
    (hsolve : IsValidSubproblemSolver P solve) (parts : List (Finset V))
    {deleted : InterdictionSet Q} (hdel : IsFeasibleInterdiction P deleted)
    (arc : Arc Q) (prevLen : WithTop K) (nodes : List V)
    (acc : InterdictionSet Q × InterdictionSet Q) (hacc : IsFeasibleInterdiction P acc.1) :
    let res := nodes.foldl
      (fun (inner : InterdictionSet Q × InterdictionSet Q) node ↦
        let part := findPartition parts node
        let currSol := solve part node deleted
        if prevLen < calcLength P currSol ∧ calcLength P inner.1 < calcLength P currSol then
          (currSol, inner.2)
        else
          (inner.1, insert arc inner.2))
      acc
    IsFeasibleInterdiction P res.1 ∧ calcLength P acc.1 ≤ calcLength P res.1 ∧
    acc.2 ⊆ res.2 := by
  induction nodes generalizing acc with
  | nil => exact ⟨hacc, le_rfl, Finset.Subset.refl _⟩
  | cons u us ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hcond
    · have hcurr : IsFeasibleInterdiction P (solve (findPartition parts u) u deleted) :=
        hsolve.1 (findPartition parts u) u deleted hdel
      obtain ⟨h1, h2, h3⟩ := ih (solve (findPartition parts u) u deleted, acc.2) hcurr
      exact ⟨h1, hcond.2.le.trans h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := ih (acc.1, insert arc acc.2) hacc
      exact ⟨h1, h2, (Finset.subset_insert arc acc.2).trans h3⟩

/-- Outer arc-loop invariant for `refineFallbackArcs`. -/
theorem refineFallbackArcs_invariant [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    {P : SPNIInstance Q K} {solve : Finset V → V → InterdictionSet Q → InterdictionSet Q}
    (hsolve : IsValidSubproblemSolver P solve) (parts : List (Finset V)) (nodes : List V)
    (arcs : List (Arc Q)) {sol goodArcs : InterdictionSet Q}
    (hsol : IsFeasibleInterdiction P sol) :
    let res := refineFallbackArcs P solve parts nodes arcs sol goodArcs
    IsFeasibleInterdiction P res.1 ∧ calcLength P sol ≤ calcLength P res.1 ∧
    goodArcs ⊆ res.2 := by
  unfold refineFallbackArcs
  induction arcs generalizing sol goodArcs with
  | nil => exact ⟨hsol, le_rfl, Finset.Subset.refl _⟩
  | cons a as ih =>
    rw [List.foldl_cons]
    split_ifs with hcond
    · have hdel : IsFeasibleInterdiction P (sol.erase a) :=
        hsol.subset (Finset.erase_subset a sol)
      obtain ⟨h1, h2, h3⟩ :=
        refineFallbackInner_invariant hsolve parts hdel a (calcLength P sol) nodes
          (sol, goodArcs) hsol
      obtain ⟨h4, h5, h6⟩ := ih h1
      exact ⟨h4, h2.trans h5, h3.trans h6⟩
    · exact ih hsol

/-- One outer iteration of Algorithm 2 (`alg:refine:227-281`): evaluates subproblems on
`currNodes ++ prevNodes`, adopts a strictly better candidate if found, and otherwise runs the
fallback deletion exploration on `A' \ good-arcs`. -/
def refineStep [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] [DecidableEq (Arc Q)]
    [AddCommMonoid K] [LinearOrder K]
    (P : SPNIInstance Q K) (solve : Finset V → V → InterdictionSet Q → InterdictionSet Q)
    (choose : ∀ s : Finset (InterdictionSet Q), s.Nonempty → InterdictionSet Q)
    (parts : List (Finset V)) (currNodes : List V) (candArcs : List (Arc Q))
    (st : RefineState Q) : RefineState Q :=
  let prevLen := calcLength P st.sol
  let initCand : CandidateState Q K := { nextSols := {st.sol}, bestLength := prevLen }
  let nodes := currNodes ++ st.prevNodes
  let res := evalNodesLoop P solve parts st.sol nodes initCand
  let hne := evalNodesLoop_nonempty P solve parts st.sol nodes (Finset.singleton_nonempty st.sol)
  if prevLen < res.bestLength then
    { sol := choose res.nextSols hne, prevNodes := currNodes, goodArcs := st.goodArcs }
  else
    let fb := refineFallbackArcs P solve parts nodes candArcs st.sol st.goodArcs
    { sol := fb.1, prevNodes := currNodes, goodArcs := fb.2 }

/-- One iteration of Algorithm 2 preserves budget feasibility, never decreases `CALC-LENGTH`,
monotonically expands `good-arcs`, and achieves at least the `CALC-LENGTH` of every evaluated
subproblem call. -/
theorem refineStep_invariant [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    {P : SPNIInstance Q K} {solve : Finset V → V → InterdictionSet Q → InterdictionSet Q}
    (hsolve : IsValidSubproblemSolver P solve)
    {choose : ∀ s : Finset (InterdictionSet Q), s.Nonempty → InterdictionSet Q}
    (hchoose : ∀ s hs, choose s hs ∈ s)
    (parts : List (Finset V)) (currNodes : List V) (candArcs : List (Arc Q))
    {st : RefineState Q} (hfeas : IsFeasibleInterdiction P st.sol) :
    let st' := refineStep P solve choose parts currNodes candArcs st
    IsFeasibleInterdiction P st'.sol ∧
    calcLength P st.sol ≤ calcLength P st'.sol ∧
    st.goodArcs ⊆ st'.goodArcs ∧
    ∀ node ∈ currNodes ++ st.prevNodes,
      calcLength P (solve (findPartition parts node) node st.sol) ≤ calcLength P st'.sol := by
  let prevLen := calcLength P st.sol
  let initCand : CandidateState Q K := { nextSols := {st.sol}, bestLength := prevLen }
  let nodes := currNodes ++ st.prevNodes
  have h0 : ∀ S ∈ initCand.nextSols,
      IsFeasibleInterdiction P S ∧ calcLength P S = initCand.bestLength := by
    intro S hS
    rw [Finset.mem_singleton.1 hS]
    exact ⟨hfeas, rfl⟩
  obtain ⟨_, hle, hnodes, hall⟩ :=
    evalNodesLoop_invariant hsolve parts hfeas nodes (Finset.singleton_nonempty st.sol) h0
  unfold refineStep
  dsimp only
  split_ifs with himp
  · have hmem := hchoose _ (evalNodesLoop_nonempty P solve parts st.sol nodes
      (st := initCand) (Finset.singleton_nonempty st.sol))
    obtain ⟨hfeas', heq'⟩ := hall _ hmem
    refine ⟨hfeas', heq' ▸ himp.le, Finset.Subset.refl _, fun node hnode ↦ ?_⟩
    rw [heq']
    exact hnodes node hnode
  · have hnotlt : (evalNodesLoop P solve parts st.sol nodes initCand).bestLength ≤ prevLen :=
      le_of_not_gt himp
    obtain ⟨hfb1, hfb2, hfb3⟩ :=
      refineFallbackArcs_invariant hsolve parts nodes candArcs hfeas
    refine ⟨hfb1, hfb2, hfb3, fun node hnode ↦ ?_⟩
    exact ((hnodes node hnode).trans hnotlt).trans hfb2

/-- **Algorithm 2: Solution Refinement (`alg:refine`, `main.tex:209-283`)** run for `lam`
iterations starting from initial solution `A₀`. -/
def solutionRefinement [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] [DecidableEq (Arc Q)]
    [AddCommMonoid K] [LinearOrder K]
    (P : SPNIInstance Q K) (solve : Finset V → V → InterdictionSet Q → InterdictionSet Q)
    (choose : ∀ s : Finset (InterdictionSet Q), s.Nonempty → InterdictionSet Q)
    (partSeq : ℕ → List (Finset V)) (pathNodes : InterdictionSet Q → List V)
    (arcOrder : InterdictionSet Q → List (Arc Q)) (A₀ : InterdictionSet Q) :
    ℕ → RefineState Q
  | 0 => { sol := A₀, prevNodes := pathNodes A₀, goodArcs := ∅ }
  | k + 1 =>
    let st := solutionRefinement P solve choose partSeq pathNodes arcOrder A₀ k
    refineStep P solve choose (partSeq k) (pathNodes st.sol) (arcOrder st.sol) st

/-- **Algorithm 2 Feasibility & Monotonicity (`alg:refine`)**: for every `k`, `solutionRefinement`
maintains budget feasibility, monotonically non-decreasing `CALC-LENGTH`, and monotonically
growing `good-arcs`. -/
theorem solutionRefinement_feasible_and_monotone [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq V] [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    {P : SPNIInstance Q K} {solve : Finset V → V → InterdictionSet Q → InterdictionSet Q}
    (hsolve : IsValidSubproblemSolver P solve)
    {choose : ∀ s : Finset (InterdictionSet Q), s.Nonempty → InterdictionSet Q}
    (hchoose : ∀ s hs, choose s hs ∈ s)
    (partSeq : ℕ → List (Finset V)) (pathNodes : InterdictionSet Q → List V)
    (arcOrder : InterdictionSet Q → List (Arc Q))
    {A₀ : InterdictionSet Q} (hA₀ : IsFeasibleInterdiction P A₀) :
    (∀ k : ℕ, IsFeasibleInterdiction P
      (solutionRefinement P solve choose partSeq pathNodes arcOrder A₀ k).sol) ∧
    (∀ k : ℕ,
      calcLength P (solutionRefinement P solve choose partSeq pathNodes arcOrder A₀ k).sol ≤
      calcLength P (solutionRefinement P solve choose partSeq pathNodes arcOrder A₀ (k + 1)).sol) :=
  by
  have hfeas : ∀ k : ℕ, IsFeasibleInterdiction P
      (solutionRefinement P solve choose partSeq pathNodes arcOrder A₀ k).sol := by
    intro k
    induction k with
    | zero => exact hA₀
    | succ k ih => exact (refineStep_invariant hsolve hchoose _ _ _ ih).1
  refine ⟨hfeas, fun k ↦ (refineStep_invariant hsolve hchoose _ _ _ (hfeas k)).2.1⟩

/-- Algorithm 2 never degrades its initial solution `A₀` after any number of iterations `λ`. -/
theorem solutionRefinement_ge_initial [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K]
    {P : SPNIInstance Q K} {solve : Finset V → V → InterdictionSet Q → InterdictionSet Q}
    (hsolve : IsValidSubproblemSolver P solve)
    {choose : ∀ s : Finset (InterdictionSet Q), s.Nonempty → InterdictionSet Q}
    (hchoose : ∀ s hs, choose s hs ∈ s)
    (partSeq : ℕ → List (Finset V)) (pathNodes : InterdictionSet Q → List V)
    (arcOrder : InterdictionSet Q → List (Arc Q))
    {A₀ : InterdictionSet Q} (hA₀ : IsFeasibleInterdiction P A₀) (lam : ℕ) :
    calcLength P A₀ ≤
      calcLength P (solutionRefinement P solve choose partSeq pathNodes arcOrder A₀ lam).sol := by
  have hmono :=
    (solutionRefinement_feasible_and_monotone hsolve hchoose partSeq pathNodes arcOrder hA₀).2
  induction lam with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (hmono k)

/-- **Exact Global Optimality in the Single-Partition Limit**: if the partition is `[Finset.univ]`,
the evaluated node list includes `P.sink`, and `solve` returns the interdiction set of an exact
integer maximizer of Eq. `(3)` with `maxPotentialBound P < penalty`, then a single refinement step
achieves the exact global SPNI optimum `spniOptimum P`. -/
theorem refineStep_exact_of_univ_partition [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)]
    (P : SPNIInstance Q ℤ) {opt : ℤ} (hopt : spniOptimum P = (opt : WithTop ℤ))
    {penalty : ℤ} (hpen : maxPotentialBound P < penalty)
    {solve : Finset V → V → InterdictionSet Q → InterdictionSet Q}
    (hsolve : IsValidSubproblemSolver P solve)
    {choose : ∀ s : Finset (InterdictionSet Q), s.Nonempty → InterdictionSet Q}
    (hchoose : ∀ s hs, choose s hs ∈ s)
    {currNodes : List V} (hsink : P.sink ∈ currNodes) (candArcs : List (Arc Q))
    {st : RefineState Q} (hfeas : IsFeasibleInterdiction P st.sol)
    (Γ : V → ℤ)
    (hqubo : ∃ qstar : SubproblemAssignment Q ℤ,
      IsInSubproblemBounds P Finset.univ qstar ∧
      (∀ q : SubproblemAssignment Q ℤ, IsInSubproblemBounds P Finset.univ q →
        subproblemQUBOObjective P st.sol Finset.univ P.sink Γ penalty q ≤
          subproblemQUBOObjective P st.sol Finset.univ P.sink Γ penalty qstar) ∧
      solve Finset.univ P.sink st.sol = qstar.interdict) :
    calcLength P (refineStep P solve choose [Finset.univ] currNodes candArcs st).sol =
      spniOptimum P := by
  obtain ⟨qstar, hbq, hmax, hsol_eq⟩ := hqubo
  obtain ⟨_, hq_great, hq_opt⟩ := qubo_max_eq_spniOptimum P hopt hpen
  have hbq_full : IsInQUBOBounds P qstar.toQUBO := isInSubproblemBounds_univ_iff.1 hbq
  have hobj_eq : quboObjective P penalty qstar.toQUBO = opt := by
    apply le_antisymm
    · exact hq_great.2 ⟨qstar.toQUBO, hbq_full, rfl⟩
    · obtain ⟨qopt, hqopt_b, hqopt_val⟩ := hq_great.1
      have hqsub_b : IsInSubproblemBounds P Finset.univ qopt.toSubproblem :=
        isInSubproblemBounds_univ_iff.2 (by simpa using hqopt_b)
      have hle := hmax qopt.toSubproblem hqsub_b
      rw [subproblem_eq_full_qubo_of_univ, subproblem_eq_full_qubo_of_univ,
        QUBOAssignment.toSubproblem_toQUBO, hqopt_val] at hle
      exact hle
  obtain ⟨_, _, _, hcalc_star⟩ := hq_opt qstar.toQUBO hbq_full hobj_eq
  rw [SubproblemAssignment.toQUBO_interdict] at hcalc_star
  obtain ⟨hfeas', _, _, hall⟩ :=
    refineStep_invariant hsolve hchoose [Finset.univ] currNodes candArcs hfeas
  have hge := hall P.sink (List.mem_append_left _ hsink)
  rw [findPartition_singleton_univ, hsol_eq] at hge
  apply le_antisymm
  · exact calcLength_le_spniOptimum hfeas'
  · rw [hopt, ← hcalc_star]
    exact hge

end Algorithms

end Papers.arxiv_2307_07577
