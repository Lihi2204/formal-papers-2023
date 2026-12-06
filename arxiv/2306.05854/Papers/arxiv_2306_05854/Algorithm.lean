module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amalee Wilson, Andres Noetzli, Andrew
   Reynolds, Byron Cook, Cesare Tinelli, Clark Barrett, "Partitioning Strategies for Distributed
   SMT Solving", arXiv:2306.05854, https://arxiv.org/abs/2306.05854. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.CDCL.System
public import CslibFrontier.Algorithms.Lean.CDCL.VSIDS
public import Mathlib.Basic.NNReal.Basic
public import Papers.arxiv_2306_05854.Partitioning

/-!
# Algorithm 1, CDCL(T) Atom Selection, Signature Filtering, and Timing Guarantees

This module formalizes the parameterized partitioning algorithm (Algorithm 1,
`main.tex:624-646`) and the CDCL($T$), atom-selection, partition-type, and timing properties of
Sections 2 and 4 (`main.tex:481-486`, `main.tex:584-740`) of *Partitioning Strategies for
Distributed SMT Solving* (`arXiv:2306.05854`):

* **CDCL($T$) conflict clauses, theory lemmas, and decision-trail independence**
  (`main.tex:481-486`, `main.tex:664`), built directly on `Cslib.Algorithms.Lean.CDCL.Trail`,
  `Cslib.Algorithms.Lean.CDCL.Entry`, and `Cslib.Logic.PL.Clause`:
  `conflictClause_trail_inconsistent`, `add_conflictClause_equiv`, and
  `mutuallyEntailing_not_both_decisions`.
* **Atom sources and selection heuristics** (`main.tex:649-678`), integrating
  `Cslib.Algorithms.Lean.CDCL.Activity`, `Cslib.Algorithms.Lean.CDCL.VarOrder`,
  `Cslib.Algorithms.Lean.CDCL.Trail`, and `Cslib.Logic.PL.CNF.occurrences` for `HEAP`, `DECISION`,
  and `CL` with `SPEC` and `RAND` selection plus AST-level filtering of internal solver symbols
  (`collectAtoms`, `heapSpecVars_sorted`, `decisionSpecVars_eq_reverse_decisionVars`,
  `clSpecVars_sorted`, `collectAtoms_usesOnlyOriginal`).
* **Algorithm 1 execution and invariants** (`main.tex:624-646`, `684-740`):
  `algorithm1Step`, `algorithm1Run`, `algorithm1_done_isExactPartition`,
  `algorithm1_done_satisfiable_iff`, `algorithm1_done_cube_count`,
  `algorithm1_done_scatter_count`, `algorithm1_scatter_intermediate_soundness`,
  `scatter_min_calls_to_finish` ($N - 1$ call lower bound, `main.tex:700`),
  `cube_t2_irrelevant` (`main.tex:734`), and `check_timing_deterministic` (`main.tex:737`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_05854

open Cslib.Logic.PL
open Cslib.Algorithms.Lean.CDCL

universe u v w r v'

/-! ### CDCL(T) Conflict Clauses, Lemmas, and Trail Independence (`main.tex:481-486`, `664`) -/

section CDCLTheory

variable {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
variable (T : MSTheory.{u, v, w, r} S V)

/-- A conflict clause relative to partial assignment (trail) `M` is a `T`-valid disjunction of
literals that is falsified by `M` (`main.tex:484`). -/
def IsConflictClause (atomOfVar : ℕ → MSAtom S V) (M : Trail) (c : Clause ℕ) : Prop :=
  Valid T (clauseToFormula (c.relabel atomOfVar)) ∧ M.Falsifies c

theorem isConflictClause_iff {atomOfVar : ℕ → MSAtom S V} {M : Trail} {c : Clause ℕ} :
    IsConflictClause T atomOfVar M c ↔
      Valid T (clauseToFormula (c.relabel atomOfVar)) ∧ M.Falsifies c := by
  rfl

/-- If a trail `M` falsifies a `T`-valid conflict clause, then `M` is `T`-inconsistent: no
`T`-interpretation satisfies all literals assigned on `M` (`main.tex:484`, `486`). -/
theorem conflictClause_trail_inconsistent {atomOfVar : ℕ → MSAtom S V} {M : Trail} {c : Clause ℕ}
    (hc : IsConflictClause T atomOfVar M c) :
    ∀ I ∈ T.models, ¬ Trail.Sat (boolAbstraction I ∘ atomOfVar) M := by
  intro I hI hsat
  have hvalid : Satisfies I (clauseToFormula (c.relabel atomOfVar)) :=
    (valid_iff T).mp hc.1 I hI
  have hev : (c.relabel atomOfVar).eval (boolAbstraction I) = true :=
    (satisfies_clauseToFormula (I := I)).mp hvalid
  rw [Clause.eval_relabel] at hev
  rcases (Clause.eval_eq_true_iff (boolAbstraction I ∘ atomOfVar) c).mp hev with ⟨l, hl, hlval⟩
  have hnegMem : l.negate ∈ Trail.lits M := hc.2 l hl
  have hnegSat : Literal.eval (boolAbstraction I ∘ atomOfVar) l.negate = true :=
    hsat l.negate hnegMem
  rw [Literal.eval_negate] at hnegSat
  have hlSat : Literal.eval (boolAbstraction I ∘ atomOfVar) l = true :=
    (Literal.eval_eq_true_iff (boolAbstraction I ∘ atomOfVar) l).mpr hlval
  rw [hlSat] at hnegSat
  exact Bool.false_ne_true hnegSat

/-- Adding a `T`-valid conflict clause to the original formula `φ` preserves equivalence modulo
`T` (`main.tex:485`). -/
theorem add_conflictClause_equiv {atomOfVar : ℕ → MSAtom S V} {M : Trail} {c : Clause ℕ}
    {φ : MSFormula S V} (hc : IsConflictClause T atomOfVar M c) :
    Equiv T (φ.and (clauseToFormula (c.relabel atomOfVar))) φ :=
  and_valid_equiv T hc.1

/-- Adding a `T`-valid theory lemma to `φ` preserves equivalence modulo `T` (`main.tex:485`). -/
theorem add_theoryLemma_equiv {lem φ : MSFormula S V} (hlem : Valid T lem) :
    Equiv T (φ.and lem) φ :=
  and_valid_equiv T hlem

/-- Two Boolean SAT variables `x` and `y` mutually entail each other modulo `T` when their
associated theory atoms are `T`-equivalent (`main.tex:664`). -/
def MutuallyEntail (atomOfVar : ℕ → MSAtom S V) (x y : ℕ) : Prop :=
  Equiv T (atomOfVar x).formula (atomOfVar y).formula

theorem mutuallyEntail_iff {atomOfVar : ℕ → MSAtom S V} {x y : ℕ} :
    MutuallyEntail T atomOfVar x y ↔ Equiv T (atomOfVar x).formula (atomOfVar y).formula := by
  rfl

/-- An inductive model of a CDCL(`T`) trail under eager propagation of mutually-entailing
variables (`main.tex:664`): a new decision literal may only be pushed when its variable is
unassigned and every variable already on the trail has propagated all of its mutually-entailing
partners. -/
inductive PropagatedTrail (atomOfVar : ℕ → MSAtom S V) : Trail → Prop
  /-- The empty trail. -/
  | nil : PropagatedTrail atomOfVar []
  /-- A propagated (non-decision) entry pushed onto a valid trail. -/
  | propagate {M : Trail} (l : Literal ℕ) :
      PropagatedTrail atomOfVar M → PropagatedTrail atomOfVar (⟨l, false⟩ :: M)
  /-- A decision entry pushed onto a trail where all mutually-entailing partners of assigned
  variables have already been propagated. -/
  | decide {M : Trail} (l : Literal ℕ) :
      PropagatedTrail atomOfVar M →
      l.1 ∉ Trail.vars M →
      (∀ v ∈ Trail.vars M, ∀ u, MutuallyEntail T atomOfVar v u → u ∈ Trail.vars M) →
      PropagatedTrail atomOfVar (⟨l, true⟩ :: M)

/-- Decision variables appearing on trail `M`. -/
def decisionVars (M : Trail) : List ℕ :=
  (M.filter Entry.decision).map Entry.var

private theorem mem_trail_vars_of_mem_decisionVars {M : Trail} {x : ℕ}
    (hx : x ∈ decisionVars M) : x ∈ Trail.vars M := by
  rw [decisionVars, List.mem_map] at hx
  rcases hx with ⟨e, he, rfl⟩
  rw [List.mem_filter] at he
  exact List.mem_map_of_mem he.1

@[simp] theorem decisionVars_nil : decisionVars ([] : Trail) = [] := by
  rfl

@[simp] theorem decisionVars_cons_decision (l : Literal ℕ) (M : Trail) :
    decisionVars (⟨l, true⟩ :: M) = l.1 :: decisionVars M := by
  rfl

@[simp] theorem decisionVars_cons_propagate (l : Literal ℕ) (M : Trail) :
    decisionVars (⟨l, false⟩ :: M) = decisionVars M := by
  rfl

/-- **Decision-trail independence property (`main.tex:664`)**: if two distinct variables `x ≠ y`
mutually entail each other modulo `T`, then deciding on one propagates the other before any
subsequent decision, so `x` and `y` cannot both appear as decisions in the decision trail. -/
theorem mutuallyEntailing_not_both_decisions {atomOfVar : ℕ → MSAtom S V} {M : Trail}
    (hM : PropagatedTrail T atomOfVar M) {x y : ℕ} (hne : x ≠ y)
    (hent : MutuallyEntail T atomOfVar x y) :
    ¬ (x ∈ decisionVars M ∧ y ∈ decisionVars M) := by
  induction hM with
  | nil => simp [decisionVars]
  | propagate l hprev ih =>
      simpa [decisionVars] using ih
  | decide l hprev hundef hclosed ih =>
      rintro ⟨hx, hy⟩
      rw [decisionVars_cons_decision, List.mem_cons] at hx hy
      rcases hx with rfl | hx'
      · rcases hy with heq | hy'
        · exact hne heq.symm
        · have hyM : y ∈ Trail.vars _ := mem_trail_vars_of_mem_decisionVars hy'
          have hsym : MutuallyEntail T atomOfVar y l.1 := equiv_symm T hent
          exact hundef (hclosed y hyM l.1 hsym)
      · rcases hy with rfl | hy'
        · have hxM : x ∈ Trail.vars _ := mem_trail_vars_of_mem_decisionVars hx'
          exact hundef (hclosed x hxM l.1 hent)
        · exact ih ⟨hx', hy'⟩

end CDCLTheory

/-! ### Algorithm 1 Parameters, Atom Sources, and Selection Heuristics (`main.tex:624-678`) -/

/-- Atom source parameter `atomSource ∈ {HEAP, DECISION, CL}` (`main.tex:629`, `650-652`). -/
inductive AtomSource where
  /-- The SAT solver's variable activity priority queue (`HEAP`). -/
  | heap
  /-- The SAT solver's current decision trail (`DECISION`). -/
  | decision
  /-- Atoms occurring in conflict clauses and lemmas sent by theory solvers (`CL`). -/
  | cl
deriving DecidableEq

/-- Atom selection heuristic `atomSelHeur ∈ {RAND, SPEC}` (`main.tex:630`, `653-654`). -/
inductive AtomSelHeur where
  /-- Random selection from the chosen atom source (`RAND`). -/
  | rand
  /-- Source-specific lightweight heuristic (`SPEC`). -/
  | spec
deriving DecidableEq

/-- Partition type `ptype ∈ {CUBE, SCATTER}` (`main.tex:631`, `684-701`). -/
inductive PartitionType where
  /-- Cube-and-conquer partitioning emitting all `2 ^ cubeSize` cubes at once (`CUBE`). -/
  | cube
  /-- Dynamic scattering partitioning emitting one partition per call (`SCATTER`). -/
  | scatter
deriving DecidableEq

/-- Partition timing heuristic `tHeur ∈ {CHECK, TIME}` (`main.tex:632`, `726-740`). -/
inductive TimingHeur where
  /-- Deterministic count of calls to Algorithm 1 (`CHECK`). -/
  | check
  /-- Wall-clock elapsed time (`TIME`). -/
  | time
deriving DecidableEq

/-- Complete configuration parameters of Algorithm 1 (`main.tex:628-632`). -/
structure PartitionConfig where
  /-- Target number of partitions `N ≥ 2` (`main.tex:628`). -/
  numPartitions : ℕ
  /-- Number of atoms per cube (`log₂(N)` in Algorithm 1; may vary for `SCATTER`,
  `main.tex:628`, `698`). -/
  cubeSize : ℕ
  /-- Source from which atoms are collected (`main.tex:629`). -/
  atomSource : AtomSource
  /-- Selection heuristic (`main.tex:630`). -/
  atomSelHeur : AtomSelHeur
  /-- Partition construction method (`main.tex:631`). -/
  ptype : PartitionType
  /-- Wait threshold before the first partition (`main.tex:632`, `733`). -/
  t1 : NNReal
  /-- Wait threshold between consecutive partitions (`main.tex:632`, `733`). -/
  t2 : NNReal
  /-- Timing metric (`main.tex:632`, `730-731`). -/
  tHeur : TimingHeur

/-- Snapshot of the instrumented CDCL(`T`) partitioning solver at a single call to Algorithm 1
(`main.tex:650-678`, `730-738`), built directly on `CslibFrontier.Algorithms.Lean.CDCL`. -/
structure SolverSnapshot (S : MSSignature.{u, v})
    (IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v')
    (V : Option S.Sorts → Type w) where
  /-- Mapping from SAT variable indices to atoms in the extended solver signature
  `S.addInternal IntFuncs` (which may include internal solver symbols, `main.tex:678`). -/
  atomOfVar : ℕ → MSAtom (S.addInternal IntFuncs) V
  /-- SAT solver variable activity scores (`Cslib.Algorithms.Lean.CDCL.Activity`). -/
  activity : Activity
  /-- SAT solver variable priority queue / order heap (`Cslib.Algorithms.Lean.CDCL.VarOrder`). -/
  heapOrder : VarOrder
  /-- SAT solver trail (`Cslib.Algorithms.Lean.CDCL.Trail`, stored newest-first). -/
  trail : Trail
  /-- Conflict clauses and lemmas received from theory solvers (`Cslib.Logic.PL.CNF ℕ`). -/
  clClauses : CNF ℕ
  /-- Candidate random ordering for `AtomSelHeur.rand`. -/
  randOrder : List ℕ
  /-- Wall-clock elapsed time at this call (for `TimingHeur.time`). -/
  elapsedTime : NNReal
  /-- Polarity assigned to each selected atom when forming a single cube for `SCATTER`. -/
  polarities : ℕ → Bool

section AtomSelection

variable {S : MSSignature.{u, v}}
variable {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
variable {V : Option S.Sorts → Type w}

/-- Insert `x` into a descending score-sorted list. -/
private def insertScoreDesc (score : ℕ → ℕ) (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if score y ≤ score x then x :: y :: ys else y :: insertScoreDesc score x ys

/-- Descending insertion sort by a `ℕ`-valued score function `score : ℕ → ℕ`. -/
private def sortByScoreDesc (score : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertScoreDesc score x (sortByScoreDesc score xs)

private theorem insertScoreDesc_perm (score : ℕ → ℕ) (x : ℕ) (xs : List ℕ) :
    (insertScoreDesc score x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
      simp only [insertScoreDesc]
      split_ifs
      · exact List.Perm.refl _
      · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem insertScoreDesc_pairwise (score : ℕ → ℕ) (x : ℕ) {xs : List ℕ}
    (hxs : xs.Pairwise (fun a b => score b ≤ score a)) :
    (insertScoreDesc score x xs).Pairwise (fun a b => score b ≤ score a) := by
  induction xs with
  | nil => simp [insertScoreDesc]
  | cons y ys ih =>
      simp only [insertScoreDesc]
      rw [List.pairwise_cons] at hxs
      split_ifs with hle
      · rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_cons.mpr hxs⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact hle
        · exact le_trans (hxs.1 z hmem) hle
      · rw [List.pairwise_cons]
        refine ⟨?_, ih hxs.2⟩
        intro z hz
        have hmem := (insertScoreDesc_perm score x ys).subset hz
        rcases List.mem_cons.mp hmem with rfl | hys
        · exact le_of_not_ge hle
        · exact hxs.1 z hys

private theorem sortByScoreDesc_pairwise (score : ℕ → ℕ) (xs : List ℕ) :
    (sortByScoreDesc score xs).Pairwise (fun a b => score b ≤ score a) := by
  induction xs with
  | nil => simp [sortByScoreDesc]
  | cons x xs ih => exact insertScoreDesc_pairwise score x ih

private theorem sortByScoreDesc_perm (score : ℕ → ℕ) (xs : List ℕ) :
    (sortByScoreDesc score xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertScoreDesc_perm score x _).trans (List.Perm.cons x ih)

private theorem sortByScoreDesc_eq_self_of_pairwise (score : ℕ → ℕ) {xs : List ℕ}
    (hxs : xs.Pairwise (fun a b => score b ≤ score a)) :
    sortByScoreDesc score xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.pairwise_cons] at hxs
      rw [sortByScoreDesc, ih hxs.2]
      cases xs with
      | nil => rfl
      | cons y ys =>
          have hle : score y ≤ score x := hxs.1 y List.mem_cons_self
          simp only [insertScoreDesc, hle, ↓reduceIte]

/-- `HEAP` + `SPEC` variable order: variables in the SAT heap sorted by descending VSIDS activity
score (`main.tex:657-658`). -/
def heapSpecVars (snap : SolverSnapshot S IntFuncs V) : List ℕ :=
  sortByScoreDesc snap.activity.get snap.heapOrder.heap.toList

/-- `DECISION` + `SPEC` variable order: decision variables in chronological (earliest-first) order
along the current search branch (`main.tex:664-666`). Since `Cslib.Algorithms.Lean.CDCL.Trail`
stores entries newest-first, reversing `snap.trail` yields earliest-to-most-recent order. -/
def decisionSpecVars (snap : SolverSnapshot S IntFuncs V) : List ℕ :=
  ((snap.trail.reverse).filter Entry.decision).map Entry.var

/-- `CL` + `SPEC` variable order: deduplicated variables occurring in theory conflict clauses and
lemmas, sorted by descending occurrence frequency via `Cslib.Logic.PL.CNF.occurrences`
(`main.tex:669-671`). -/
def clSpecVars (snap : SolverSnapshot S IntFuncs V) : List ℕ :=
  sortByScoreDesc snap.clClauses.occurrences snap.clClauses.vars.dedup

/-- `HEAP` + `SPEC` orders all heap variables in non-increasing activity score (`main.tex:658`). -/
theorem heapSpecVars_sorted (snap : SolverSnapshot S IntFuncs V) :
    (heapSpecVars snap).Pairwise (fun a b => snap.activity.get b ≤ snap.activity.get a) :=
  sortByScoreDesc_pairwise snap.activity.get snap.heapOrder.heap.toList

/-- `HEAP` + `SPEC` contains exactly the variables of the SAT heap. -/
theorem heapSpecVars_perm (snap : SolverSnapshot S IntFuncs V) :
    (heapSpecVars snap).Perm snap.heapOrder.heap.toList :=
  sortByScoreDesc_perm snap.activity.get snap.heapOrder.heap.toList

/-- If the heap list is already sorted in non-increasing activity order, `HEAP` + `SPEC`
preserves its exact ordering. -/
theorem heapSpecVars_eq_of_sorted (snap : SolverSnapshot S IntFuncs V)
    (hsorted : snap.heapOrder.heap.toList.Pairwise
      (fun a b => snap.activity.get b ≤ snap.activity.get a)) :
    heapSpecVars snap = snap.heapOrder.heap.toList :=
  sortByScoreDesc_eq_self_of_pairwise snap.activity.get hsorted

/-- `DECISION` + `SPEC` reverses the newest-first decision variables to earliest-first order
(`main.tex:665-666`). -/
theorem decisionSpecVars_eq_reverse_decisionVars (snap : SolverSnapshot S IntFuncs V) :
    decisionSpecVars snap = (decisionVars snap.trail).reverse := by
  change ((snap.trail.reverse).filter Entry.decision).map Entry.var = _
  simp [decisionVars, List.filter_reverse, List.map_reverse]

/-- `CL` + `SPEC` orders conflict/lemma variables in non-increasing occurrence count
(`main.tex:671`). -/
theorem clSpecVars_sorted (snap : SolverSnapshot S IntFuncs V) :
    (clSpecVars snap).Pairwise
      (fun a b => snap.clClauses.occurrences b ≤ snap.clClauses.occurrences a) :=
  sortByScoreDesc_pairwise snap.clClauses.occurrences snap.clClauses.vars.dedup

/-- Collect candidate SAT variable indices from the specified source and selection heuristic
(`main.tex:636`, `650-671`). -/
def collectVars (source : AtomSource) (heur : AtomSelHeur)
    (snap : SolverSnapshot S IntFuncs V) : List ℕ :=
  match heur with
  | .spec =>
      match source with
      | .heap => heapSpecVars snap
      | .decision => decisionSpecVars snap
      | .cl => clSpecVars snap
  | .rand =>
      let avail : List ℕ :=
        match source with
        | .heap => snap.heapOrder.heap.toList
        | .decision => decisionSpecVars snap
        | .cl => snap.clClauses.vars.dedup
      snap.randOrder.filter (fun v => decide (v ∈ avail))

/-- Collect usable atoms (with polarities) from `snap`, filtering out every atom that contains an
internal solver symbol not in the original signature `S` (`main.tex:636`, `678`). -/
def collectAtoms (source : AtomSource) (heur : AtomSelHeur)
    (snap : SolverSnapshot S IntFuncs V) : List (MSLiteral S V) :=
  (collectVars source heur snap).filterMap fun x =>
    (tryRestrictAtom (snap.atomOfVar x)).map fun a₀ => (a₀, snap.polarities x)

@[simp] theorem collectVars_heap_spec (snap : SolverSnapshot S IntFuncs V) :
    collectVars .heap .spec snap = heapSpecVars snap := by rfl

@[simp] theorem collectVars_decision_spec (snap : SolverSnapshot S IntFuncs V) :
    collectVars .decision .spec snap = decisionSpecVars snap := by rfl

@[simp] theorem collectVars_cl_spec (snap : SolverSnapshot S IntFuncs V) :
    collectVars .cl .spec snap = clSpecVars snap := by rfl

/-- Characterization of `collectAtoms` given the collected candidate variable list `vs`. -/
theorem collectAtoms_eq_of_vars {source : AtomSource} {heur : AtomSelHeur}
    {snap : SolverSnapshot S IntFuncs V} {vs : List ℕ}
    (hvs : collectVars source heur snap = vs) :
    collectAtoms source heur snap =
      vs.filterMap fun x =>
        (tryRestrictAtom (snap.atomOfVar x)).map fun a₀ => (a₀, snap.polarities x) := by
  rw [collectAtoms, hvs]

/-- Every atom collected by `collectAtoms` corresponds to an extended-signature atom using only
symbols from the original signature `S` (`main.tex:678`). -/
theorem collectAtoms_usesOnlyOriginal (source : AtomSource) (heur : AtomSelHeur)
    (snap : SolverSnapshot S IntFuncs V) {l : MSLiteral S V}
    (hl : l ∈ collectAtoms source heur snap) :
    ∃ x ∈ collectVars source heur snap,
      embedTerm (IntFuncs := IntFuncs) l.1.formula = (snap.atomOfVar x).formula ∧
      UsesOnlyOriginal (snap.atomOfVar x).formula := by
  rw [collectAtoms, List.mem_filterMap] at hl
  rcases hl with ⟨x, hx, hmap⟩
  simp only [Option.map_eq_some_iff] at hmap
  rcases hmap with ⟨a₀, hres, rfl⟩
  exact ⟨x, hx, tryRestrictAtom_eq_some hres⟩

/-- `collectVars` does not depend on wall-clock `elapsedTime`. -/
theorem collectVars_congr_time (source : AtomSource) (heur : AtomSelHeur)
    (snap₁ snap₂ : SolverSnapshot S IntFuncs V)
    (hact : snap₁.activity = snap₂.activity)
    (hheap : snap₁.heapOrder = snap₂.heapOrder)
    (htrail : snap₁.trail = snap₂.trail)
    (hcl : snap₁.clClauses = snap₂.clClauses)
    (hrand : heur = .spec ∨ snap₁.randOrder = snap₂.randOrder) :
    collectVars source heur snap₁ = collectVars source heur snap₂ := by
  cases heur
  · rcases hrand with hne | hrandEq
    · cases hne
    · cases source with
      | heap => simp only [collectVars, hheap, hrandEq]
      | decision =>
          simp only [collectVars, decisionSpecVars, htrail, hrandEq]
          rfl
      | cl => simp only [collectVars, hcl, hrandEq]
  · cases source <;>
      simp only [collectVars, heapSpecVars, decisionSpecVars, clSpecVars,
        hact, hheap, htrail, hcl]

/-- `collectAtoms` does not depend on wall-clock `elapsedTime` (nor on `randOrder` when
`heur = .spec`). -/
theorem collectAtoms_congr_time (source : AtomSource) (heur : AtomSelHeur)
    (snap₁ snap₂ : SolverSnapshot S IntFuncs V)
    (hatom : snap₁.atomOfVar = snap₂.atomOfVar)
    (hact : snap₁.activity = snap₂.activity)
    (hheap : snap₁.heapOrder = snap₂.heapOrder)
    (htrail : snap₁.trail = snap₂.trail)
    (hcl : snap₁.clClauses = snap₂.clClauses)
    (hpol : snap₁.polarities = snap₂.polarities)
    (hrand : heur = .spec ∨ snap₁.randOrder = snap₂.randOrder) :
    collectAtoms source heur snap₁ = collectAtoms source heur snap₂ := by
  simp only [collectAtoms, hatom, hpol,
    collectVars_congr_time source heur snap₁ snap₂ hact hheap htrail hcl hrand]

end AtomSelection

/-! ### Partition Timing and Algorithm 1 State Machine (`main.tex:624-646`, `726-740`) -/

/-- Current tick (call count for `CHECK`, elapsed time for `TIME`, `main.tex:730-732`). -/
def currentTick (tHeur : TimingHeur) (checks : ℕ) (elapsedTime : NNReal) : NNReal :=
  match tHeur with
  | .check => (checks : NNReal)
  | .time => elapsedTime

@[simp] theorem currentTick_check (checks : ℕ) (elapsedTime : NNReal) :
    currentTick .check checks elapsedTime = (checks : NNReal) := by
  rfl

@[simp] theorem currentTick_time (checks : ℕ) (elapsedTime : NNReal) :
    currentTick .time checks elapsedTime = elapsedTime := by
  rfl

/-- Timing predicate `isTimeToPartition(t₁, t₂, tHeur)` (`main.tex:634`, `732-734`): wait at least
`t₁` before the first partition and at least `t₂` between consecutive partitions. -/
noncomputable def isTimeToPartition (cfg : PartitionConfig) (checks : ℕ)
    (lastTick : Option NNReal) (elapsedTime : NNReal) : Bool := by
  classical
  exact
    let now := currentTick cfg.tHeur checks elapsedTime
    match lastTick with
    | none => decide (cfg.t1 ≤ now)
    | some prev => decide (prev + cfg.t2 ≤ now)

@[simp] theorem isTimeToPartition_none (cfg : PartitionConfig) (checks : ℕ)
    (elapsedTime : NNReal) :
    isTimeToPartition cfg checks none elapsedTime = true ↔
      cfg.t1 ≤ currentTick cfg.tHeur checks elapsedTime := by
  classical
  cases hth : cfg.tHeur <;> simp [isTimeToPartition, hth]

@[simp] theorem isTimeToPartition_some (cfg : PartitionConfig) (checks : ℕ)
    (prev elapsedTime : NNReal) :
    isTimeToPartition cfg checks (some prev) elapsedTime = true ↔
      prev + cfg.t2 ≤ currentTick cfg.tHeur checks elapsedTime := by
  classical
  cases hth : cfg.tHeur <;> simp [isTimeToPartition, hth]

theorem isTimeToPartition_none_eq_true (cfg : PartitionConfig) (checks : ℕ)
    (elapsedTime : NNReal) :
    isTimeToPartition cfg checks none elapsedTime = true ↔
      cfg.t1 ≤ currentTick cfg.tHeur checks elapsedTime :=
  isTimeToPartition_none cfg checks elapsedTime

theorem isTimeToPartition_some_eq_true (cfg : PartitionConfig) (checks : ℕ)
    (prev elapsedTime : NNReal) :
    isTimeToPartition cfg checks (some prev) elapsedTime = true ↔
      prev + cfg.t2 ≤ currentTick cfg.tHeur checks elapsedTime :=
  isTimeToPartition_some cfg checks prev elapsedTime

/-- Mutable state of the partitioning solver across calls to Algorithm 1
(`main.tex:603-613`, `624-646`, `687-701`). -/
structure PartitionState (S : MSSignature.{u, v}) (V : Option S.Sorts → Type w) where
  /-- Partitioning formulas emitted so far. -/
  emitted : List (MSFormula S V)
  /-- Cubes used in prior `SCATTER` calls. -/
  usedCubes : List (MSCube S V)
  /-- Blocking lemmas `¬pᵢ` added to the partitioning solver after each emitted partition. -/
  blocking : List (MSFormula S V)
  /-- Total number of calls to Algorithm 1 so far. -/
  checks : ℕ
  /-- Tick (check count or elapsed time) at which the most recent partition was emitted. -/
  lastPartTick : Option NNReal
  /-- Whether partitioning has completed (`Algorithm 1` returned `true`). -/
  done : Bool

/-- Initial state before any calls to Algorithm 1. -/
def PartitionState.init {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w} :
    PartitionState S V where
  emitted := []
  usedCubes := []
  blocking := []
  checks := 0
  lastPartTick := none
  done := false

@[simp] theorem PartitionState.init_emitted {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w} :
    (PartitionState.init : PartitionState S V).emitted = [] := by
  rfl

@[simp] theorem PartitionState.init_usedCubes {S : MSSignature.{u, v}}
    {V : Option S.Sorts → Type w} :
    (PartitionState.init : PartitionState S V).usedCubes = [] := by
  rfl

@[simp] theorem PartitionState.init_blocking {S : MSSignature.{u, v}}
    {V : Option S.Sorts → Type w} :
    (PartitionState.init : PartitionState S V).blocking = [] := by
  rfl

@[simp] theorem PartitionState.init_checks {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w} :
    (PartitionState.init : PartitionState S V).checks = 0 := by
  rfl

@[simp] theorem PartitionState.init_lastPartTick {S : MSSignature.{u, v}}
    {V : Option S.Sorts → Type w} :
    (PartitionState.init : PartitionState S V).lastPartTick = none := by
  rfl

@[simp] theorem PartitionState.init_done {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w} :
    (PartitionState.init : PartitionState S V).done = false := by
  rfl

section Algorithm1

variable {S : MSSignature.{u, v}}
variable {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
variable {V : Option S.Sorts → Type w}

/-- `makePartitions(ptype, atoms, N)` (`main.tex:639`, `687-701`):
* For `CUBE`, immediately emits all `2 ^ atoms.length` mutually exclusive cubes and returns `true`.
* For `SCATTER`, constructs `p = (¬C₁ ∧ ⋯ ∧ ¬Cₖ) ∧ C`, appends blocking lemma `¬p`, and once
  `N - 1` cubes have been used, immediately emits the final `N`-th partition `¬C₁ ∧ ⋯ ∧ ¬C_{N-1}`
  and returns `true`. -/
def makePartitions (cfg : PartitionConfig) (selected : List (MSLiteral S V))
    (st : PartitionState S V) (tick : NNReal) : PartitionState S V × Bool :=
  match cfg.ptype with
  | .cube =>
      let ps := cubePartitionFormulas (selected.map Prod.fst)
      ({ st with
          emitted := ps
          lastPartTick := some tick
          done := true }, true)
  | .scatter =>
      let p := scatterStepFormula st.usedCubes selected
      let used' := st.usedCubes ++ [selected]
      let emitted' := st.emitted ++ [p]
      let blocking' := st.blocking ++ [p.not]
      if cfg.numPartitions ≤ used'.length + 1 then
        let finalP := negatedCubesPrefix used'
        ({ st with
            emitted := emitted' ++ [finalP]
            usedCubes := used'
            blocking := blocking'
            lastPartTick := some tick
            done := true }, true)
      else
        ({ st with
            emitted := emitted'
            usedCubes := used'
            blocking := blocking'
            lastPartTick := some tick
            done := false }, false)

/-- One invocation of Algorithm 1 (`main.tex:624-646`). Once `st.done = true`,
partitioning has already terminated and subsequent ticks leave `st` unchanged. -/
noncomputable def algorithm1Step (cfg : PartitionConfig) (st : PartitionState S V)
    (snap : SolverSnapshot S IntFuncs V) : PartitionState S V × Bool :=
  if st.done then
    (st, true)
  else
    let checks' := st.checks + 1
    let st' := { st with checks := checks' }
    if isTimeToPartition cfg checks' st.lastPartTick snap.elapsedTime then
      let atoms := collectAtoms cfg.atomSource cfg.atomSelHeur snap
      if cfg.cubeSize ≤ atoms.length then
        let resized := atoms.take cfg.cubeSize
        makePartitions cfg resized st' (currentTick cfg.tHeur checks' snap.elapsedTime)
      else
        (st', false)
    else
      (st', false)

/-- Execute Algorithm 1 over a sequence of solver snapshots (`trace`), starting from
`PartitionState.init`. -/
noncomputable def algorithm1Run (cfg : PartitionConfig)
    (trace : List (SolverSnapshot S IntFuncs V)) : PartitionState S V :=
  trace.foldl (fun st snap => (algorithm1Step cfg st snap).1) PartitionState.init

/-- Helper: running from an arbitrary starting state `st`. -/
noncomputable def algorithm1RunFrom (cfg : PartitionConfig) (st : PartitionState S V)
    (trace : List (SolverSnapshot S IntFuncs V)) : PartitionState S V :=
  trace.foldl (fun s snap => (algorithm1Step cfg s snap).1) st

@[simp] theorem algorithm1Run_nil (cfg : PartitionConfig) :
    algorithm1Run cfg ([] : List (SolverSnapshot S IntFuncs V)) = PartitionState.init := by rfl

theorem algorithm1Run_cons (cfg : PartitionConfig) (snap : SolverSnapshot S IntFuncs V)
    (rest : List (SolverSnapshot S IntFuncs V)) :
    algorithm1Run cfg (snap :: rest) =
      algorithm1RunFrom cfg (algorithm1Step cfg PartitionState.init snap).1 rest := by rfl

@[simp] theorem algorithm1RunFrom_nil (cfg : PartitionConfig) (st : PartitionState S V) :
    algorithm1RunFrom cfg st ([] : List (SolverSnapshot S IntFuncs V)) = st := by rfl

@[simp] theorem algorithm1RunFrom_cons (cfg : PartitionConfig) (st : PartitionState S V)
    (snap : SolverSnapshot S IntFuncs V) (rest : List (SolverSnapshot S IntFuncs V)) :
    algorithm1RunFrom cfg st (snap :: rest) =
      algorithm1RunFrom cfg (algorithm1Step cfg st snap).1 rest := by rfl

/-- Once partitioning has completed, `algorithm1Step` is a no-op returning `true`. -/
theorem algorithm1Step_of_done {cfg : PartitionConfig} {st : PartitionState S V}
    (hdone : st.done = true) (snap : SolverSnapshot S IntFuncs V) :
    algorithm1Step cfg st snap = (st, true) := by
  cases snap
  simp [algorithm1Step, hdone]

/-- State transition of Algorithm 1 when the timing predicate is not yet satisfied
(`main.tex:634`): increments `checks` and returns `false` without emitting partitions. -/
theorem algorithm1Step_not_time {cfg : PartitionConfig} {st : PartitionState S V}
    {snap : SolverSnapshot S IntFuncs V} (hnd : st.done = false)
    (hnot : isTimeToPartition cfg (st.checks + 1) st.lastPartTick snap.elapsedTime = false) :
    algorithm1Step cfg st snap = ({ st with checks := st.checks + 1 }, false) := by
  simp only [algorithm1Step, hnd, Bool.false_eq_true, ↓reduceIte, hnot]

/-- State transition of Algorithm 1 when fewer than `cubeSize` filtered atoms are available
(`main.tex:637`): increments `checks` and returns `false` without emitting partitions. -/
theorem algorithm1Step_too_few_atoms {cfg : PartitionConfig} {st : PartitionState S V}
    {snap : SolverSnapshot S IntFuncs V} (hnd : st.done = false)
    (htime : isTimeToPartition cfg (st.checks + 1) st.lastPartTick snap.elapsedTime = true)
    (hfew : (collectAtoms cfg.atomSource cfg.atomSelHeur snap).length < cfg.cubeSize) :
    algorithm1Step cfg st snap = ({ st with checks := st.checks + 1 }, false) := by
  have hnot : ¬ cfg.cubeSize ≤ (collectAtoms cfg.atomSource cfg.atomSelHeur snap).length := by
    omega
  simp only [algorithm1Step, hnd, Bool.false_eq_true, ↓reduceIte, htime, hnot]

/-- State transition of Algorithm 1 on a `CUBE` emission step (`main.tex:634-644`, `688`). -/
theorem algorithm1Step_emit_cube {cfg : PartitionConfig} {st : PartitionState S V}
    {snap : SolverSnapshot S IntFuncs V}
    (hnd : st.done = false) (hpt : cfg.ptype = .cube)
    (htime : isTimeToPartition cfg (st.checks + 1) st.lastPartTick snap.elapsedTime = true)
    (hlen : cfg.cubeSize ≤ (collectAtoms cfg.atomSource cfg.atomSelHeur snap).length) :
    let atoms := (collectAtoms cfg.atomSource cfg.atomSelHeur snap).take cfg.cubeSize
    let tick := currentTick cfg.tHeur (st.checks + 1) snap.elapsedTime
    algorithm1Step cfg st snap =
      ({ st with
          checks := st.checks + 1
          emitted := cubePartitionFormulas (atoms.map Prod.fst)
          lastPartTick := some tick
          done := true }, true) := by
  simp only [algorithm1Step, hnd, Bool.false_eq_true, ↓reduceIte, htime, hlen, makePartitions, hpt]

/-- State transition of Algorithm 1 on a non-final `SCATTER` emission step
(`main.tex:634-644`, `694-699`). -/
theorem algorithm1Step_emit_scatter_cont {cfg : PartitionConfig} {st : PartitionState S V}
    {snap : SolverSnapshot S IntFuncs V}
    (hnd : st.done = false) (hpt : cfg.ptype = .scatter)
    (htime : isTimeToPartition cfg (st.checks + 1) st.lastPartTick snap.elapsedTime = true)
    (hlen : cfg.cubeSize ≤ (collectAtoms cfg.atomSource cfg.atomSelHeur snap).length)
    (hmore : st.usedCubes.length + 2 < cfg.numPartitions) :
    let selected := (collectAtoms cfg.atomSource cfg.atomSelHeur snap).take cfg.cubeSize
    let p := scatterStepFormula st.usedCubes selected
    let tick := currentTick cfg.tHeur (st.checks + 1) snap.elapsedTime
    algorithm1Step cfg st snap =
      ({ st with
          checks := st.checks + 1
          emitted := st.emitted ++ [p]
          usedCubes := st.usedCubes ++ [selected]
          blocking := st.blocking ++ [p.not]
          lastPartTick := some tick
          done := false }, false) := by
  have hnot : ¬ cfg.numPartitions ≤ (st.usedCubes ++
      [(collectAtoms cfg.atomSource cfg.atomSelHeur snap).take cfg.cubeSize]).length + 1 := by
    simp only [List.length_append, List.length_singleton]
    omega
  simp only [algorithm1Step, hnd, Bool.false_eq_true, ↓reduceIte, htime, hlen, makePartitions, hpt,
    hnot]

/-- State transition of Algorithm 1 on the final `SCATTER` emission step (`main.tex:699-701`). -/
theorem algorithm1Step_emit_scatter_done {cfg : PartitionConfig} {st : PartitionState S V}
    {snap : SolverSnapshot S IntFuncs V}
    (hnd : st.done = false) (hpt : cfg.ptype = .scatter)
    (htime : isTimeToPartition cfg (st.checks + 1) st.lastPartTick snap.elapsedTime = true)
    (hlen : cfg.cubeSize ≤ (collectAtoms cfg.atomSource cfg.atomSelHeur snap).length)
    (hfin : cfg.numPartitions ≤ st.usedCubes.length + 2) :
    let selected := (collectAtoms cfg.atomSource cfg.atomSelHeur snap).take cfg.cubeSize
    let p := scatterStepFormula st.usedCubes selected
    let used' := st.usedCubes ++ [selected]
    let tick := currentTick cfg.tHeur (st.checks + 1) snap.elapsedTime
    algorithm1Step cfg st snap =
      ({ st with
          checks := st.checks + 1
          emitted := (st.emitted ++ [p]) ++ [negatedCubesPrefix used']
          usedCubes := used'
          blocking := st.blocking ++ [p.not]
          lastPartTick := some tick
          done := true }, true) := by
  have hle : cfg.numPartitions ≤ (st.usedCubes ++
      [(collectAtoms cfg.atomSource cfg.atomSelHeur snap).take cfg.cubeSize]).length + 1 := by
    simp only [List.length_append, List.length_singleton]
    omega
  simp only [algorithm1Step, hnd, Bool.false_eq_true, ↓reduceIte, htime, hlen, makePartitions, hpt,
    hle, ↓reduceIte]

/-- Structural invariant maintained at every step of Algorithm 1 when `cfg.numPartitions ≥ 2`. -/
def PartitionState.Inv (cfg : PartitionConfig) (st : PartitionState S V) : Prop :=
  match cfg.ptype with
  | .cube =>
      (st.done = false ∧ st.emitted = [] ∧ st.usedCubes = [] ∧ st.blocking = [] ∧
        st.lastPartTick = none) ∨
      (st.done = true ∧ ∃ atoms : List (MSAtom S V),
        atoms.length = cfg.cubeSize ∧ st.emitted = cubePartitionFormulas atoms)
  | .scatter =>
      (st.done = false ∧
        st.emitted = scatterEmitted st.usedCubes ∧
        st.blocking = st.emitted.map MSTerm.not ∧
        st.usedCubes.length + 1 < cfg.numPartitions ∧
        st.usedCubes.length ≤ st.checks) ∨
      (st.done = true ∧
        st.emitted = scatterPartitionFormulas st.usedCubes ∧
        st.usedCubes.length + 1 = cfg.numPartitions ∧
        st.usedCubes.length ≤ st.checks)

theorem PartitionState.inv_init {cfg : PartitionConfig} (hN : 2 ≤ cfg.numPartitions) :
    PartitionState.Inv cfg (PartitionState.init : PartitionState S V) := by
  unfold PartitionState.Inv
  cases cfg.ptype
  · left
    simp [PartitionState.init]
  · left
    refine ⟨rfl, ?_, rfl, ?_, Nat.zero_le _⟩
    · simp [PartitionState.init]
    · simp [PartitionState.init]
      omega

theorem algorithm1Step_preserves_inv {cfg : PartitionConfig}
    {st : PartitionState S V} (hinv : st.Inv cfg)
    (snap : SolverSnapshot S IntFuncs V) :
    (algorithm1Step cfg st snap).1.Inv cfg := by
  unfold algorithm1Step
  by_cases hdone : st.done = true
  · simp [hdone, hinv]
  · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
    split_ifs with htime hlen
    · unfold makePartitions
      unfold PartitionState.Inv at hinv ⊢
      cases hpt : cfg.ptype
      · rw [hpt] at hinv
        right
        refine ⟨rfl, ((collectAtoms cfg.atomSource cfg.atomSelHeur snap).take cfg.cubeSize).map
          Prod.fst, ?_, rfl⟩
        simp [List.length_take, Nat.min_eq_left hlen]
      · rw [hpt] at hinv
        rcases hinv with ⟨_, hem, hbl, hlt, hchk⟩ | ⟨hd, _⟩
        · dsimp only
          split_ifs with hfin
          · right
            refine ⟨rfl, ?_, ?_, ?_⟩
            · dsimp only
              rw [hem, scatterPartitionFormulas_eq, scatterEmitted_append_singleton]
            · dsimp only
              simp only [List.length_append, List.length_singleton] at hfin ⊢
              omega
            · dsimp only
              simp only [List.length_append, List.length_singleton]
              omega
          · left
            refine ⟨rfl, ?_, ?_, ?_, ?_⟩
            · dsimp only
              rw [hem, scatterEmitted_append_singleton]
            · dsimp only
              simp only [hbl, List.map_append, List.map_singleton]
            · dsimp only
              simp only [List.length_append, List.length_singleton] at hfin ⊢
              omega
            · dsimp only
              simp only [List.length_append, List.length_singleton]
              omega
        · exact False.elim (hdone hd)
    · unfold PartitionState.Inv at hinv ⊢
      cases hpt : cfg.ptype
      · rw [hpt] at hinv
        rcases hinv with ⟨_, hem, hu, hbl, hlt⟩ | ⟨hd, _⟩
        · left; dsimp only; exact ⟨rfl, hem, hu, hbl, hlt⟩
        · exact False.elim (hdone hd)
      · rw [hpt] at hinv
        rcases hinv with ⟨_, hem, hbl, hlt, hchk⟩ | ⟨hd, _⟩
        · left; dsimp only; exact ⟨rfl, hem, hbl, hlt, Nat.le_succ_of_le hchk⟩
        · exact False.elim (hdone hd)
    · unfold PartitionState.Inv at hinv ⊢
      cases hpt : cfg.ptype
      · rw [hpt] at hinv
        rcases hinv with ⟨_, hem, hu, hbl, hlt⟩ | ⟨hd, _⟩
        · left; dsimp only; exact ⟨rfl, hem, hu, hbl, hlt⟩
        · exact False.elim (hdone hd)
      · rw [hpt] at hinv
        rcases hinv with ⟨_, hem, hbl, hlt, hchk⟩ | ⟨hd, _⟩
        · left; dsimp only; exact ⟨rfl, hem, hbl, hlt, Nat.le_succ_of_le hchk⟩
        · exact False.elim (hdone hd)

theorem algorithm1RunFrom_preserves_inv {cfg : PartitionConfig}
    {st : PartitionState S V} (hinv : st.Inv cfg)
    (trace : List (SolverSnapshot S IntFuncs V)) :
    (algorithm1RunFrom cfg st trace).Inv cfg := by
  induction trace generalizing st with
  | nil => exact hinv
  | cons snap rest ih =>
      exact ih (algorithm1Step_preserves_inv hinv snap)

/-- `algorithm1Run` maintains `PartitionState.Inv` for every trace when `N ≥ 2`. -/
theorem algorithm1Run_inv {cfg : PartitionConfig} (hN : 2 ≤ cfg.numPartitions)
    (trace : List (SolverSnapshot S IntFuncs V)) :
    (algorithm1Run cfg trace).Inv cfg :=
  algorithm1RunFrom_preserves_inv (PartitionState.inv_init hN) trace

private theorem algorithm1RunFrom_checks_le (cfg : PartitionConfig) (st : PartitionState S V)
    (trace : List (SolverSnapshot S IntFuncs V)) :
    (algorithm1RunFrom cfg st trace).checks ≤ st.checks + trace.length := by
  induction trace generalizing st with
  | nil => simp [algorithm1RunFrom]
  | cons snap rest ih =>
      have hstep : (algorithm1Step cfg st snap).1.checks ≤ st.checks + 1 := by
        unfold algorithm1Step
        by_cases hdone : st.done = true
        · simp [hdone]
        · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · unfold makePartitions
            cases cfg.ptype
            · simp
            · dsimp only; split_ifs <;> simp
          · simp
          · simp
      have hrec := ih (algorithm1Step cfg st snap).1
      simp only [algorithm1RunFrom, List.foldl_cons, List.length_cons] at hrec ⊢
      omega

/-- **Main soundness theorem for Algorithm 1 (`main.tex:624-646`, `497-508`, `684-701`)**:
whenever Algorithm 1 finishes (`done = true`) for `N ≥ 2` (under either `CUBE` or `SCATTER`, any
atom source, any selection heuristic, and any timing heuristic), the emitted partitioning formulas
form an exact partition (both covering and pairwise disjoint) modulo any theory `T`. -/
theorem algorithm1_done_isExactPartition (T : MSTheory.{u, v, w, r} S V)
    {cfg : PartitionConfig} (hN : 2 ≤ cfg.numPartitions)
    (trace : List (SolverSnapshot S IntFuncs V))
    (hdone : (algorithm1Run cfg trace).done = true) :
    IsExactPartition T (algorithm1Run cfg trace).emitted := by
  have hinv := algorithm1Run_inv hN trace
  unfold PartitionState.Inv at hinv
  cases hpt : cfg.ptype
  · rw [hpt] at hinv
    rcases hinv with ⟨hd, _⟩ | ⟨_, atoms, _, hem⟩
    · rw [hdone] at hd; cases hd
    · rw [hem]
      exact cubePartitionFormulas_isExactPartition T atoms
  · rw [hpt] at hinv
    rcases hinv with ⟨hd, _⟩ | ⟨_, hem, _, _⟩
    · rw [hdone] at hd; cases hd
    · rw [hem]
      exact scatterPartitionFormulas_isExactPartition T _

/-- **Equisatisfiability soundness of Algorithm 1 (`main.tex:497`, `624-646`)**:
when Algorithm 1 finishes (`done = true`), `φ` is satisfiable modulo `T` if and only if at least
one emitted partition `φ ∧ p` is satisfiable modulo `T`. -/
theorem algorithm1_done_satisfiable_iff (T : MSTheory.{u, v, w, r} S V)
    {cfg : PartitionConfig} (hN : 2 ≤ cfg.numPartitions)
    (trace : List (SolverSnapshot S IntFuncs V))
    (hdone : (algorithm1Run cfg trace).done = true)
    (φ : MSFormula S V) :
    Satisfiable T φ ↔
      ∃ p ∈ (algorithm1Run cfg trace).emitted, Satisfiable T (φ.and p) :=
  ((algorithm1_done_isExactPartition T hN trace hdone).isCovering T).satisfiable_iff T

/-- **Partition count for `CUBE` (`main.tex:628`, `688`)**: when Algorithm 1 finishes with
`ptype = .cube`, it emits exactly `2 ^ cfg.cubeSize` partitions (hence `cfg.numPartitions` when
`2 ^ cfg.cubeSize = cfg.numPartitions`). -/
theorem algorithm1_done_cube_count {cfg : PartitionConfig} (hN : 2 ≤ cfg.numPartitions)
    (hpt : cfg.ptype = .cube) (trace : List (SolverSnapshot S IntFuncs V))
    (hdone : (algorithm1Run cfg trace).done = true) :
    (algorithm1Run cfg trace).emitted.length = 2 ^ cfg.cubeSize := by
  have hinv := algorithm1Run_inv hN trace
  unfold PartitionState.Inv at hinv
  rw [hpt] at hinv
  rcases hinv with ⟨hd, _⟩ | ⟨_, atoms, hlen, hem⟩
  · rw [hdone] at hd; cases hd
  · rw [hem, cubePartitionFormulas_length, hlen]

/-- **Partition count for `SCATTER` (`main.tex:508`, `700`)**: when Algorithm 1 finishes with
`ptype = .scatter` and `N ≥ 2`, it emits exactly `N` partitions. -/
theorem algorithm1_done_scatter_count {cfg : PartitionConfig} (hN : 2 ≤ cfg.numPartitions)
    (hpt : cfg.ptype = .scatter) (trace : List (SolverSnapshot S IntFuncs V))
    (hdone : (algorithm1Run cfg trace).done = true) :
    (algorithm1Run cfg trace).emitted.length = cfg.numPartitions := by
  have hinv := algorithm1Run_inv hN trace
  unfold PartitionState.Inv at hinv
  rw [hpt] at hinv
  rcases hinv with ⟨hd, _⟩ | ⟨_, hem, hlen, _⟩
  · rw [hdone] at hd; cases hd
  · rw [hem, scatterPartitionFormulas_length, hlen]

/-- **Intermediate scattering invariant and early-termination soundness (`main.tex:606-613`)**:
before `SCATTER` terminates (`done = false`), the emitted partitioning formulas are pairwise
disjoint, the accumulated blocking lemmas equal `blockingLemmas st.emitted` (and are semantically
equivalent to `negatedCubesPrefix st.usedCubes`), and if the partitioning solver returns UNSAT on
`φ ∧ blockingLemmas st.emitted`, then `φ` is satisfiable iff some emitted partition is
satisfiable. -/
theorem algorithm1_scatter_intermediate_soundness (T : MSTheory.{u, v, w, r} S V)
    {cfg : PartitionConfig} (hN : 2 ≤ cfg.numPartitions) (hpt : cfg.ptype = .scatter)
    (trace : List (SolverSnapshot S IntFuncs V))
    (hnotdone : (algorithm1Run cfg trace).done = false) :
    IsPairwiseDisjoint T (algorithm1Run cfg trace).emitted ∧
    conjFormulas (algorithm1Run cfg trace).blocking =
      blockingLemmas (algorithm1Run cfg trace).emitted ∧
    (∀ I : MSInterp.{u, v, w, r} S V,
      Satisfies I (conjFormulas (algorithm1Run cfg trace).blocking) ↔
        Satisfies I (negatedCubesPrefix (algorithm1Run cfg trace).usedCubes)) ∧
    (∀ φ : MSFormula S V,
      Unsatisfiable T (blockedFormula φ (algorithm1Run cfg trace).emitted) →
        (Satisfiable T φ ↔
          ∃ p ∈ (algorithm1Run cfg trace).emitted, Satisfiable T (φ.and p))) := by
  have hinv := algorithm1Run_inv hN trace
  unfold PartitionState.Inv at hinv
  rw [hpt] at hinv
  rcases hinv with ⟨_, hem, hbl, _, _⟩ | ⟨hd, _⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hem]
      exact scatterEmitted_isPairwiseDisjoint T _
    · rw [hbl, blockingLemmas_eq_conj]
    · intro I
      rw [hbl, ← blockingLemmas_eq_conj, hem]
      exact satisfies_blockingLemmas_scatterEmitted_iff I _
    · intro φ hunsat
      exact early_unsat_with_partitions_satisfiable_iff T hunsat
  · rw [hnotdone] at hd; cases hd

/-- **Call-count lower bound for `SCATTER` (`main.tex:700`)**:
"it takes at least `N - 1` calls to Algorithm 1 to compute `N` partitions with the `SCATTER`
partition type." -/
theorem scatter_min_calls_to_finish {cfg : PartitionConfig} (hN : 2 ≤ cfg.numPartitions)
    (hpt : cfg.ptype = .scatter) (trace : List (SolverSnapshot S IntFuncs V))
    (hdone : (algorithm1Run cfg trace).done = true) :
    cfg.numPartitions - 1 ≤ trace.length := by
  have hinv := algorithm1Run_inv hN trace
  unfold PartitionState.Inv at hinv
  rw [hpt] at hinv
  rcases hinv with ⟨hd, _⟩ | ⟨_, _, hlen, hchk⟩
  · rw [hdone] at hd; cases hd
  · have htr : (algorithm1Run cfg trace).checks ≤ trace.length := by
      simpa [algorithm1Run, algorithm1RunFrom, PartitionState.init] using
        algorithm1RunFrom_checks_le cfg PartitionState.init trace
    omega

/-- **Irrelevance of `t2` for `CUBE` (`main.tex:734`)**:
"Note that for the `CUBE` partition type, `t₂` is irrelevant, because all partitions are created
at once." Changing `cfg.t2` to any `t2'` leaves the entire execution of Algorithm 1 identical. -/
theorem cube_t2_irrelevant {cfg : PartitionConfig} (hN : 2 ≤ cfg.numPartitions)
    (hpt : cfg.ptype = .cube) (t2' : NNReal)
    (trace : List (SolverSnapshot S IntFuncs V)) :
    algorithm1Run { cfg with t2 := t2' } trace = algorithm1Run cfg trace := by
  have haux : ∀ (st : PartitionState S V) (tr : List (SolverSnapshot S IntFuncs V)),
      st.Inv cfg →
      algorithm1RunFrom { cfg with t2 := t2' } st tr = algorithm1RunFrom cfg st tr := by
    intro st tr
    induction tr generalizing st with
    | nil => intro _; rfl
    | cons snap rest ih =>
        intro hinv
        have hstep : (algorithm1Step { cfg with t2 := t2' } st snap).1 =
            (algorithm1Step cfg st snap).1 := by
          unfold algorithm1Step
          by_cases hd : st.done = true
          · simp [hd]
          · have hlast : st.lastPartTick = none := by
              unfold PartitionState.Inv at hinv
              rw [hpt] at hinv
              rcases hinv with ⟨_, _, _, _, hlt⟩ | ⟨hdt, _⟩
              · exact hlt
              · exact False.elim (hd hdt)
            simp only [hd, Bool.false_eq_true, ↓reduceIte, isTimeToPartition, hlast]
            split_ifs <;> simp [makePartitions, hpt]
        simp only [algorithm1RunFrom, List.foldl_cons, hstep]
        exact ih (algorithm1Step cfg st snap).1 (algorithm1Step_preserves_inv hinv snap)
  exact haux PartitionState.init trace (PartitionState.inv_init hN)

/-- Two solver snapshots agree on all deterministic non-timing fields (and also on `randOrder`
unless `heur = .spec`). -/
def SnapshotDetEq (heur : AtomSelHeur)
    (snap₁ snap₂ : SolverSnapshot S IntFuncs V) : Prop :=
  snap₁.atomOfVar = snap₂.atomOfVar ∧
  snap₁.activity = snap₂.activity ∧
  snap₁.heapOrder = snap₂.heapOrder ∧
  snap₁.trail = snap₂.trail ∧
  snap₁.clClauses = snap₂.clClauses ∧
  snap₁.polarities = snap₂.polarities ∧
  (heur = .spec ∨ snap₁.randOrder = snap₂.randOrder)

/-- **Determinism of `CHECK` partition timing (`main.tex:737`)**:
when `tHeur = .check`, the partitioning state and emitted formulas produced by Algorithm 1 are
completely independent of wall-clock timestamps (and of `randOrder` when `atomSelHeur = .spec`). -/
theorem check_timing_deterministic {cfg : PartitionConfig} (hth : cfg.tHeur = .check)
    {trace₁ trace₂ : List (SolverSnapshot S IntFuncs V)}
    (heq : List.Forall₂ (SnapshotDetEq cfg.atomSelHeur) trace₁ trace₂) :
    algorithm1Run cfg trace₁ = algorithm1Run cfg trace₂ := by
  have haux : ∀ (st : PartitionState S V)
      {tr₁ tr₂ : List (SolverSnapshot S IntFuncs V)},
      List.Forall₂ (SnapshotDetEq cfg.atomSelHeur) tr₁ tr₂ →
      algorithm1RunFrom cfg st tr₁ = algorithm1RunFrom cfg st tr₂ := by
    intro st tr₁ tr₂ h
    induction h generalizing st with
    | nil => rfl
    | @cons s₁ s₂ r₁ r₂ hs _ ih =>
        have hstep : (algorithm1Step cfg st s₁).1 = (algorithm1Step cfg st s₂).1 := by
          rcases hs with ⟨hatom, hact, hheap, htrail, hcl, hpol, hrand⟩
          unfold algorithm1Step
          by_cases hd : st.done = true
          · simp [hd]
          · have htick : currentTick cfg.tHeur (st.checks + 1) s₁.elapsedTime =
                currentTick cfg.tHeur (st.checks + 1) s₂.elapsedTime := by
              simp [currentTick, hth]
            have htime : isTimeToPartition cfg (st.checks + 1) st.lastPartTick s₁.elapsedTime =
                isTimeToPartition cfg (st.checks + 1) st.lastPartTick s₂.elapsedTime := by
              simp [isTimeToPartition, htick]
            have hatoms : collectAtoms cfg.atomSource cfg.atomSelHeur s₁ =
                collectAtoms cfg.atomSource cfg.atomSelHeur s₂ :=
              collectAtoms_congr_time cfg.atomSource cfg.atomSelHeur s₁ s₂
                hatom hact hheap htrail hcl hpol hrand
            simp only [hd, Bool.false_eq_true, ↓reduceIte, htime, hatoms, htick]
        simp only [algorithm1RunFrom, List.foldl_cons, hstep]
        exact ih (algorithm1Step cfg st s₂).1
  exact haux PartitionState.init heq

/-- **Signature preservation (`main.tex:678`)**: every partitioning formula emitted by Algorithm 1
lies in the original signature `S`, so embedding it into `S.addInternal IntFuncs` uses no internal
solver symbols and agrees semantically with the reduct interpretation. -/
theorem algorithm1_emitted_usesOnlyOriginal (cfg : PartitionConfig)
    (trace : List (SolverSnapshot S IntFuncs V)) :
    ∀ p ∈ (algorithm1Run cfg trace).emitted,
      UsesOnlyOriginal (embedTerm (IntFuncs := IntFuncs) p) ∧
      ∀ I : MSInterp.{u, max v v', w, r} (S.addInternal IntFuncs) V,
        Satisfies I (embedTerm (IntFuncs := IntFuncs) p) ↔ Satisfies I.reduct p :=
  fun p _ => ⟨usesOnlyOriginal_embedTerm p, fun I => satisfies_embedFormula I p⟩

end Algorithm1

end Papers.arxiv_2306_05854
