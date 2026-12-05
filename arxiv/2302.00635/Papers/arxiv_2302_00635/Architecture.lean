module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergejs Kozlovičs, "Shared SAT Solvers and
   SAT Memory in Distributed Business Applications", arXiv:2302.00635,
   https://arxiv.org/abs/2302.00635, DOI: https://doi.org/10.1007/978-3-031-09850-5_14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

/-!
# WebAppOS Duck Typing, Shared SAT Solver Concurrency, and Parallel Join

Formalization of Sections 2 and 3 of Sergejs Kozlovičs, *Shared SAT Solvers and SAT Memory in
Distributed Business Applications* (`arXiv:2302.00635`, `main.tex:85-170`).

## Main definitions

* `Papers.arxiv_2302_00635.Implements`: the duck-typing interface-implementation relation over a
  distributed code space and multi-inheritance web-memory classes (`main.tex:117-118`, Footnote 6).
* `Papers.arxiv_2302_00635.SolveOutcome`, `SolveOutcome.SoundFor`: SAT solver return outcomes
  (`SAT`, `UNSAT`, `UNKNOWN`) and semantic soundness against `Cslib.Logic.PL.CNF`.
* `Papers.arxiv_2302_00635.SolverStatus`, `solveStart`, `pauseSolver`, `resumeSolver`,
  `cancelSolver`: single-instance per-solver concurrency state machine with `webPid` ownership
  guards (`main.tex:133-155`, Section 3.1).
* `Papers.arxiv_2302_00635.Diversification`: HordeSAT-style `(rank, size, phases)` diversification
  parameters (`main.tex:156-166`, Section 3.2).
* `Papers.arxiv_2302_00635.JoinBarrier`, `portfolioJoin`, `partitionJoin`: `parallelize`/`join`
  barrier counter semantics and parallel solver outcome aggregation (`main.tex:168-170`,
  Section 3.3).

## Main results

* `implements_iff_subset_supportedMethods`, `implements_mono_classes`, `implements_union_iff`:
  algebraic properties of duck typing under multiple inheritance.
* `solveStart_busy_of_ne_idle`, `pauseSolver_unauthorized`, `resumeSolver_unauthorized`,
  `cancelSolver_self`, `pause_resume_roundtrip`: thread-safety, `BUSY` rejection, `webPid`
  ownership, and `cancel`-to-`UNKNOWN` invariants.
* `JoinBarrier.counter_eq_iff_all_some`, `JoinBarrier.record_counter_of_none`,
  `portfolioJoin_sound`, `partitionJoin_sound`: completeness of the `parallelize`/`join` barrier
  and soundness of portfolio and search-space-partition solver joining.
-/

public section

namespace Papers.arxiv_2302_00635

open Cslib.Logic.PL

/-! ### Section 2: Web Memory, Code Space, and Duck Typing -/

section DuckTyping

variable {ClassName MethodName : Type*}

/-- The set of web methods supported by an object belonging to `objClasses` under `codeSpace`:
a method `m` is supported when some class `C ∈ objClasses` provides `(C, m) ∈ codeSpace`
(`main.tex:117-118`, Footnote 6). -/
def supportedMethods (codeSpace : Set (ClassName × MethodName))
    (objClasses : Set ClassName) : Set MethodName :=
  {m | ∃ C ∈ objClasses, (C, m) ∈ codeSpace}

/-- Membership characterization of `supportedMethods`. -/
theorem mem_supportedMethods_iff {codeSpace : Set (ClassName × MethodName)}
    {objClasses : Set ClassName} {m : MethodName} :
    m ∈ supportedMethods codeSpace objClasses ↔ ∃ C ∈ objClasses, (C, m) ∈ codeSpace :=
  Iff.rfl

/-- **Duck-typing `implements` relation** (`main.tex:117-118`, Footnote 6):
an object included in web-memory classes `objClasses` implements interface `iface` in `codeSpace`
iff for every web method `m ∈ iface` there exists a class `C ∈ objClasses` such that
`(C, m) ∈ codeSpace`. -/
def Implements (codeSpace : Set (ClassName × MethodName))
    (objClasses : Set ClassName) (iface : Set MethodName) : Prop :=
  ∀ m ∈ iface, ∃ C ∈ objClasses, (C, m) ∈ codeSpace

/-- Duck typing holds iff the interface is a subset of the object's supported methods. -/
theorem implements_iff_subset_supportedMethods {codeSpace : Set (ClassName × MethodName)}
    {objClasses : Set ClassName} {iface : Set MethodName} :
    Implements codeSpace objClasses iface ↔ iface ⊆ supportedMethods codeSpace objClasses :=
  Iff.rfl

/-- Multiple inheritance is monotone: adding classes preserves interface implementation
(`main.tex:110, 117-118`). -/
theorem implements_mono_classes {codeSpace : Set (ClassName × MethodName)}
    {C₁ C₂ : Set ClassName} {iface : Set MethodName}
    (hC : C₁ ⊆ C₂) (h : Implements codeSpace C₁ iface) :
    Implements codeSpace C₂ iface := fun m hm =>
  let ⟨C, hC₁, hmem⟩ := h m hm
  ⟨C, hC hC₁, hmem⟩

/-- Implementing a larger interface implies implementing any sub-interface. -/
theorem implements_antitone_iface {codeSpace : Set (ClassName × MethodName)}
    {objClasses : Set ClassName} {I₁ I₂ : Set MethodName}
    (hI : I₁ ⊆ I₂) (h : Implements codeSpace objClasses I₂) :
    Implements codeSpace objClasses I₁ := fun m hm =>
  h m (hI hm)

/-- Extending the distributed code space preserves interface implementation. -/
theorem implements_mono_codeSpace {cs₁ cs₂ : Set (ClassName × MethodName)}
    {objClasses : Set ClassName} {iface : Set MethodName}
    (hcs : cs₁ ⊆ cs₂) (h : Implements cs₁ objClasses iface) :
    Implements cs₂ objClasses iface := fun m hm =>
  let ⟨C, hC, hmem⟩ := h m hm
  ⟨C, hC, hcs hmem⟩

/-- Every object implements the empty interface. -/
@[simp]
theorem implements_empty (codeSpace : Set (ClassName × MethodName))
    (objClasses : Set ClassName) :
    Implements codeSpace objClasses ∅ := fun _ hm => False.elim hm

/-- An object implements a union of interfaces iff it implements each component interface. -/
theorem implements_union_iff {codeSpace : Set (ClassName × MethodName)}
    {objClasses : Set ClassName} {I₁ I₂ : Set MethodName} :
    Implements codeSpace objClasses (I₁ ∪ I₂) ↔
      Implements codeSpace objClasses I₁ ∧ Implements codeSpace objClasses I₂ := by
  constructor
  · intro h
    exact ⟨implements_antitone_iface Set.subset_union_left h,
      implements_antitone_iface Set.subset_union_right h⟩
  · rintro ⟨h₁, h₂⟩ m (hm₁ | hm₂)
    · exact h₁ m hm₁
    · exact h₂ m hm₂

end DuckTyping

/-! ### Section 3.1: Per-Solver Concurrency and `webPid` Ownership -/

/-- Return value of a `SatSolver.solve` web call (`main.tex:142-144`):
`SAT` with a model, `UNSAT`, or `UNKNOWN` (on timeout, incomplete search, or cancellation). -/
inductive SolveOutcome where
  /-- Satisfiable, accompanied by a variable assignment (`model`). -/
  | sat (model : ℕ → Bool)
  /-- Unsatisfiable. -/
  | unsat
  /-- Indeterminate (heuristics, interruption, or cancellation). -/
  | unknown

/-- Semantic soundness of a `SolveOutcome` with respect to a CNF formula `φ`
(`main.tex:142-144`). -/
def SolveOutcome.SoundFor (φ : CNF ℕ) : SolveOutcome → Prop
  | .sat σ => φ.eval σ = true
  | .unsat => ¬ φ.Satisfiable
  | .unknown => True

/-- Soundness of `.sat σ` directly witnesses `φ.eval σ = true`. -/
@[simp]
theorem SolveOutcome.soundFor_sat_iff (φ : CNF ℕ) (σ : ℕ → Bool) :
    (SolveOutcome.sat σ).SoundFor φ ↔ φ.eval σ = true := by
  rfl

/-- Soundness of `.unsat` means `¬ φ.Satisfiable`. -/
@[simp]
theorem SolveOutcome.soundFor_unsat_iff (φ : CNF ℕ) :
    SolveOutcome.unsat.SoundFor φ ↔ ¬ φ.Satisfiable := by
  rfl

/-- `.unknown` is always sound for any formula. -/
@[simp]
theorem SolveOutcome.soundFor_unknown (φ : CNF ℕ) :
    SolveOutcome.unknown.SoundFor φ := by
  trivial

/-- A sound `.sat` result witnesses `φ.Satisfiable`. -/
theorem SolveOutcome.satisfiable_of_sound_sat {φ : CNF ℕ} {σ : ℕ → Bool}
    (h : (SolveOutcome.sat σ).SoundFor φ) : φ.Satisfiable :=
  ⟨σ, h⟩

/-- Two sound solver outcomes on the same formula cannot simultaneously report `SAT` and `UNSAT`. -/
theorem SolveOutcome.not_sat_and_unsat {φ : CNF ℕ} {σ : ℕ → Bool}
    (hsat : (SolveOutcome.sat σ).SoundFor φ) (hunsat : SolveOutcome.unsat.SoundFor φ) : False :=
  hunsat ⟨σ, hsat⟩

/-- Per-solver lifecycle state enforcing at most one active SAT instance per solver instance
(`main.tex:136, 146-154`). -/
inductive SolverStatus (WebPid : Type*) where
  /-- Solver is idle and ready to accept a `solve` web call. -/
  | idle
  /-- Solver is currently solving an instance owned by `owner`. -/
  | solving (owner : WebPid)
  /-- Solver has paused an instance owned by `owner`, preserving its search state. -/
  | paused (owner : WebPid)
  deriving DecidableEq

/-- Error codes returned in the `error` attribute of a solver web call (`main.tex:146, 154`). -/
inductive SolverError where
  /-- Solver is already processing another SAT instance (`BUSY`, `main.tex:146`). -/
  | busy
  /-- `pause` or `cancel` called when the solver is not active. -/
  | notActive
  /-- `resume` called when the solver is not paused (`main.tex:154`). -/
  | notPaused
  /-- Caller `webPid` does not match the web process that started `solve` (`main.tex:154`). -/
  | unauthorized
  deriving DecidableEq

/-- Reply envelope for solver web calls: either a value or an error attribute (`main.tex:112`). -/
inductive SolverReply (α : Type*) where
  /-- Successful web call returning `val`. -/
  | ok (val : α)
  /-- Failed web call returning error code `e`. -/
  | err (e : SolverError)
  deriving DecidableEq

section SolverStart

variable {WebPid : Type*}

/-- Execute `solve` from `caller`: accepts only when `idle`, otherwise returns `BUSY`
(`main.tex:140-146`). -/
def solveStart (st : SolverStatus WebPid) (caller : WebPid) :
    SolverStatus WebPid × SolverReply Unit :=
  match st with
  | .idle => (.solving caller, .ok ())
  | .solving owner => (.solving owner, .err .busy)
  | .paused owner => (.paused owner, .err .busy)

/-- Starting `solve` on an idle solver binds ownership to `caller`. -/
@[simp]
theorem solveStart_idle (caller : WebPid) :
    solveStart (SolverStatus.idle) caller = (.solving caller, .ok ()) := by
  simp [solveStart]

/-- Calling `solve` while a solver is not idle returns `BUSY` and leaves state unchanged
(`main.tex:146`). -/
theorem solveStart_busy_of_ne_idle {st : SolverStatus WebPid} (hne : st ≠ .idle)
    (caller : WebPid) :
    solveStart st caller = (st, .err .busy) := by
  cases st with
  | idle => exact False.elim (hne rfl)
  | solving owner => rfl
  | paused owner => rfl

end SolverStart

section SolverStateMachine

variable {WebPid : Type*} [DecidableEq WebPid]

/-- Execute `pause` from `caller`: transitions `solving owner` to `paused owner` only when
`caller = owner` (`main.tex:149, 154`). -/
def pauseSolver (st : SolverStatus WebPid) (caller : WebPid) :
    SolverStatus WebPid × SolverReply Unit :=
  match st with
  | .solving owner =>
    if caller = owner then (.paused owner, .ok ()) else (.solving owner, .err .unauthorized)
  | .idle => (.idle, .err .notActive)
  | .paused owner => (.paused owner, .err .notActive)

/-- Execute `resume` from `caller`: transitions `paused owner` to `solving owner` only when
`caller = owner` (`main.tex:150, 154`). -/
def resumeSolver (st : SolverStatus WebPid) (caller : WebPid) :
    SolverStatus WebPid × SolverReply Unit :=
  match st with
  | .paused owner =>
    if caller = owner then (.solving owner, .ok ()) else (.paused owner, .err .unauthorized)
  | .idle => (.idle, .err .notPaused)
  | .solving owner => (.solving owner, .err .notPaused)

/-- Execute `cancel` from `caller`: permanently terminates a `solving` or `paused` search owned by
`caller`, returning the solver to `idle` and yielding `SolveOutcome.unknown`
(`main.tex:151, 154`). -/
def cancelSolver (st : SolverStatus WebPid) (caller : WebPid) :
    SolverStatus WebPid × SolverReply SolveOutcome :=
  match st with
  | .solving owner =>
    if caller = owner then (.idle, .ok .unknown) else (.solving owner, .err .unauthorized)
  | .paused owner =>
    if caller = owner then (.idle, .ok .unknown) else (.paused owner, .err .unauthorized)
  | .idle => (.idle, .err .notActive)

/-- Complete an active `solve` call by its owner, returning the solver to `idle`. -/
def finishSolve (st : SolverStatus WebPid) (caller : WebPid) (out : SolveOutcome) :
    SolverStatus WebPid × SolverReply SolveOutcome :=
  match st with
  | .solving owner =>
    if caller = owner then (.idle, .ok out) else (.solving owner, .err .unauthorized)
  | .idle => (.idle, .err .notActive)
  | .paused owner => (.paused owner, .err .notActive)

/-- Pausing by the owning `webPid` transitions `solving owner` to `paused owner`
(`main.tex:149`). -/
@[simp]
theorem pauseSolver_self (owner : WebPid) :
    pauseSolver (SolverStatus.solving owner) owner = (.paused owner, .ok ()) := by
  simp [pauseSolver]

/-- Pausing by a different `webPid` returns `unauthorized` and preserves state (`main.tex:154`). -/
theorem pauseSolver_unauthorized {owner caller : WebPid} (hne : caller ≠ owner) :
    pauseSolver (SolverStatus.solving owner) caller =
      (.solving owner, .err .unauthorized) := by
  simp [pauseSolver, hne]

/-- Resuming by the owning `webPid` transitions `paused owner` to `solving owner`
(`main.tex:150`). -/
@[simp]
theorem resumeSolver_self (owner : WebPid) :
    resumeSolver (SolverStatus.paused owner) owner = (.solving owner, .ok ()) := by
  simp [resumeSolver]

/-- Resuming a non-paused solver returns `notPaused` and leaves state unchanged
(`main.tex:154`). -/
theorem resumeSolver_of_not_paused {st : SolverStatus WebPid}
    (hnp : ∀ p, st ≠ .paused p) (caller : WebPid) :
    resumeSolver st caller = (st, .err .notPaused) := by
  cases st with
  | idle => rfl
  | solving owner => rfl
  | paused owner => exact False.elim (hnp owner rfl)

/-- Resuming by a different `webPid` returns `unauthorized` and preserves state (`main.tex:154`). -/
theorem resumeSolver_unauthorized {owner caller : WebPid} (hne : caller ≠ owner) :
    resumeSolver (SolverStatus.paused owner) caller =
      (.paused owner, .err .unauthorized) := by
  simp [resumeSolver, hne]

/-- Pausing and then resuming by the owning `webPid` restores `solving owner`. -/
theorem pause_resume_roundtrip (owner : WebPid) :
    (resumeSolver (pauseSolver (SolverStatus.solving owner) owner).1 owner) =
      (.solving owner, .ok ()) := by
  simp [pauseSolver, resumeSolver]

/-- Canceling a running search by its owner returns `idle` and `SolveOutcome.unknown`
(`main.tex:151`). -/
@[simp]
theorem cancelSolver_solving_self (owner : WebPid) :
    cancelSolver (SolverStatus.solving owner) owner = (.idle, .ok .unknown) := by
  simp [cancelSolver]

/-- Canceling a paused search by its owner returns `idle` and `SolveOutcome.unknown`
(`main.tex:151`). -/
@[simp]
theorem cancelSolver_paused_self (owner : WebPid) :
    cancelSolver (SolverStatus.paused owner) owner = (.idle, .ok .unknown) := by
  simp [cancelSolver]

/-- Canceling by a different `webPid` returns `unauthorized` and preserves state
(`main.tex:154`). -/
theorem cancelSolver_solving_unauthorized {owner caller : WebPid} (hne : caller ≠ owner) :
    cancelSolver (SolverStatus.solving owner) caller =
      (.solving owner, .err .unauthorized) := by
  simp [cancelSolver, hne]

end SolverStateMachine

/-! ### Section 3.2: Diversification Settings -/

/-- HordeSAT-style diversification parameters passed to `SatSolver.solve` (`main.tex:156-164`):
`rank` is the index of this solver among `size` parallel solvers (`rank < size`), and `phases`
optionally specifies the initial polarity tried for each variable index. -/
@[ext]
structure Diversification where
  /-- Index of this solver among all parallel solvers on the current SAT problem. -/
  rank : ℕ
  /-- Total number of parallel solvers working on the current SAT problem. -/
  size : ℕ
  /-- The solver rank is strictly less than the portfolio size. -/
  rank_lt_size : rank < size
  /-- Optional initial Boolean polarity ("phase") for each variable index. -/
  phases : ℕ → Option Bool

/-- Every diversification setting has positive portfolio size. -/
theorem Diversification.size_pos (d : Diversification) : 0 < d.size :=
  Nat.lt_of_le_of_lt (Nat.zero_le d.rank) d.rank_lt_size

/-- A diversification's phase overrides are well-formed for a formula with `numVars` variables when
every specified phase targets a valid variable index `< numVars` (`main.tex:163`). -/
def Diversification.ValidFor (d : Diversification) (numVars : ℕ) : Prop :=
  ∀ i, (d.phases i).isSome = true → i < numVars

/-- Construct a portfolio of `size` diversified solver configurations indexed by `Fin size`. -/
def Diversification.portfolio (size : ℕ) (phaseFn : Fin size → ℕ → Option Bool) :
    Fin size → Diversification :=
  fun i => ⟨i.val, size, i.isLt, phaseFn i⟩

/-- Distinct workers in `Diversification.portfolio` receive distinct ranks. -/
theorem Diversification.portfolio_rank_injective (size : ℕ)
    (phaseFn : Fin size → ℕ → Option Bool) :
    Function.Injective (fun i : Fin size => (Diversification.portfolio size phaseFn i).rank) := by
  intro i j hij
  exact Fin.ext hij

/-! ### Section 3.3: Joining Parallel Solvers (`parallelize` / `join`) -/

/-- State of the web kernel's `parallelize`/`join` barrier for `n` child web calls
(`main.tex:168-170`): stores the partial table of child return values together with a counter
tracking how many child web calls have completed. -/
@[ext]
structure JoinBarrier (n : ℕ) (α : Type*) where
  /-- Stored return value for each child web call `i : Fin n`, or `none` if still running. -/
  results : Fin n → Option α
  /-- Number of completed child web calls. -/
  counter : ℕ
  /-- Counter invariant: `counter` equals the number of completed child web calls. -/
  counter_eq : counter = (Finset.univ.filter fun i : Fin n => (results i).isSome).card

/-- Initial empty barrier for `n` child web calls (`counter = 0`). -/
def JoinBarrier.init (n : ℕ) (α : Type*) : JoinBarrier n α where
  results := fun _ => none
  counter := 0
  counter_eq := by simp

/-- The barrier counter never exceeds the total number of child web calls `n`. -/
theorem JoinBarrier.counter_le {n : ℕ} {α : Type*} (b : JoinBarrier n α) : b.counter ≤ n := by
  rw [b.counter_eq]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The barrier counter reaches `n` iff every child web call has recorded a return value
(`main.tex:169`). -/
theorem JoinBarrier.counter_eq_iff_all_some {n : ℕ} {α : Type*} (b : JoinBarrier n α) :
    b.counter = n ↔ ∀ i : Fin n, (b.results i).isSome = true := by
  rw [b.counter_eq]
  have hle : (Finset.univ.filter fun i : Fin n => (b.results i).isSome).card ≤
      (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  constructor
  · intro h i
    have heq : Finset.univ.filter (fun j : Fin n => (b.results j).isSome) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n => (b.results j).isSome) := by
      rw [heq]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hmem).2
  · intro hall
    have heq : Finset.univ.filter (fun j : Fin n => (b.results j).isSome) = Finset.univ := by
      ext j
      simp [hall j]
    rw [heq, hcard]

/-- Execute a `join` callback recording return value `val` for child `i : Fin n`
(`main.tex:169`). -/
def JoinBarrier.record {n : ℕ} {α : Type*} (b : JoinBarrier n α) (i : Fin n) (val : α) :
    JoinBarrier n α where
  results := Function.update b.results i (some val)
  counter := if (b.results i).isSome then b.counter else b.counter + 1
  counter_eq := by
    let S := Finset.univ.filter (fun j : Fin n => (b.results j).isSome)
    let S' :=
      Finset.univ.filter (fun j : Fin n => (Function.update b.results i (some val) j).isSome)
    have hS' : S' = insert i S := by
      ext j
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [show (Finset.univ.filter fun j : Fin n =>
        (Function.update b.results i (some val) j).isSome) = S' from rfl, hS']
    by_cases hi : (b.results i).isSome = true
    · have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      simp [hi, Finset.insert_eq_of_mem himem, b.counter_eq, S]
    · have himem : i ∉ S := by
        simp [S, hi]
      simp [hi, Finset.card_insert_of_notMem himem, b.counter_eq, S]

/-- Recording the return value of a previously unfinished child increments the barrier counter by 1
(`main.tex:169`). -/
theorem JoinBarrier.record_counter_of_none {n : ℕ} {α : Type*} (b : JoinBarrier n α)
    {i : Fin n} (hnone : b.results i = none) (val : α) :
    (b.record i val).counter = b.counter + 1 := by
  simp [JoinBarrier.record, hnone]

/-- After recording `val` for child `i`, slot `i` holds `some val`. -/
@[simp]
theorem JoinBarrier.record_results_self {n : ℕ} {α : Type*} (b : JoinBarrier n α)
    (i : Fin n) (val : α) :
    (b.record i val).results i = some val := by
  simp [JoinBarrier.record]

/-- Recording child `i` does not alter any other child slot `j ≠ i`. -/
theorem JoinBarrier.record_results_of_ne {n : ℕ} {α : Type*} (b : JoinBarrier n α)
    {i j : Fin n} (hne : j ≠ i) (val : α) :
    (b.record i val).results j = b.results j := by
  simp [JoinBarrier.record, Function.update_of_ne hne]

/-- Collect the full list of child return values once the barrier counter reaches `n`
(`main.tex:169`). -/
def JoinBarrier.collect {n : ℕ} {α : Type*} (b : JoinBarrier n α) (h : b.counter = n) :
    List α :=
  List.ofFn fun i : Fin n =>
    (b.results i).get ((b.counter_eq_iff_all_some.mp h) i)

/-- The collected return list has length `n`. -/
@[simp]
theorem JoinBarrier.length_collect {n : ℕ} {α : Type*} (b : JoinBarrier n α)
    (h : b.counter = n) :
    (b.collect h).length = n := by
  simp [JoinBarrier.collect]

/-- The `i`-th entry of `collect` is the return value stored for child `i`. -/
theorem JoinBarrier.getElem_collect {n : ℕ} {α : Type*} (b : JoinBarrier n α)
    (h : b.counter = n) (i : Fin n) :
    some ((b.collect h)[i.val]'(by simp)) = b.results i := by
  simp [JoinBarrier.collect]

/-- Combine outcomes from a portfolio of parallel solvers running on the same CNF formula
(`main.tex:65, 168-170, 304`): returns the first definite `SAT` or `UNSAT` result, or `UNKNOWN`
if all solvers returned `UNKNOWN`. -/
def portfolioJoin : List SolveOutcome → SolveOutcome
  | [] => .unknown
  | .sat σ :: _ => .sat σ
  | .unsat :: _ => .unsat
  | .unknown :: rest => portfolioJoin rest

/-- **Portfolio join soundness**: if every solver in a portfolio returns a sound outcome for `φ`,
their joined outcome is sound for `φ`. -/
theorem portfolioJoin_sound {φ : CNF ℕ} {outs : List SolveOutcome}
    (h : ∀ o ∈ outs, o.SoundFor φ) :
    (portfolioJoin outs).SoundFor φ := by
  induction outs with
  | nil => exact trivial
  | cons o rest ih =>
    have ho : o.SoundFor φ := h o List.mem_cons_self
    have hrest : ∀ o' ∈ rest, o'.SoundFor φ := fun o' ho' =>
      h o' (List.mem_cons_of_mem o ho')
    cases o with
    | sat σ => exact ho
    | unsat => exact ho
    | unknown => exact ih hrest

/-- Combine outcomes from parallel solvers running on subtasks that partition a search space
(`main.tex:168-170, 201, 304`): returns `SAT` if any branch returns `SAT`, `UNSAT` if every branch
returns `UNSAT`, and `UNKNOWN` otherwise. -/
def partitionJoin : List SolveOutcome → SolveOutcome
  | [] => .unsat
  | .sat σ :: _ => .sat σ
  | .unsat :: rest => partitionJoin rest
  | .unknown :: rest =>
    match partitionJoin rest with
    | .sat σ => .sat σ
    | _ => .unknown

/-- If `partitionJoin outs = .sat σ`, then `.sat σ ∈ outs`. -/
theorem mem_of_partitionJoin_eq_sat {outs : List SolveOutcome} {σ : ℕ → Bool}
    (h : partitionJoin outs = .sat σ) : SolveOutcome.sat σ ∈ outs := by
  induction outs with
  | nil => simp [partitionJoin] at h
  | cons o rest ih =>
    cases o with
    | sat τ =>
      simp only [partitionJoin, SolveOutcome.sat.injEq] at h
      subst h
      exact List.mem_cons_self
    | unsat =>
      simp only [partitionJoin] at h
      exact List.mem_cons_of_mem _ (ih h)
    | unknown =>
      simp only [partitionJoin] at h
      cases hrec : partitionJoin rest with
      | sat τ =>
        rw [hrec] at h
        simp only [SolveOutcome.sat.injEq] at h
        subst h
        exact List.mem_cons_of_mem _ (ih hrec)
      | unsat => rw [hrec] at h; cases h
      | unknown => rw [hrec] at h; cases h

/-- If `partitionJoin outs = .unsat`, then every outcome in `outs` is `.unsat`. -/
theorem forall_unsat_of_partitionJoin_eq_unsat {outs : List SolveOutcome}
    (h : partitionJoin outs = .unsat) : ∀ o ∈ outs, o = .unsat := by
  induction outs with
  | nil => intro o ho; cases ho
  | cons o rest ih =>
    cases o with
    | sat τ => simp [partitionJoin] at h
    | unsat =>
      intro o' ho'
      rcases List.mem_cons.mp ho' with rfl | hmem
      · rfl
      · exact ih h o' hmem
    | unknown =>
      simp only [partitionJoin] at h
      cases hrec : partitionJoin rest with
      | sat τ => rw [hrec] at h; cases h
      | unsat => rw [hrec] at h; cases h
      | unknown => rw [hrec] at h; cases h

/-- **Search-space partition join soundness** (`main.tex:168-170, 201, 304`):
given subtasks `branches` paired with outcomes whose disjunction is equivalent to `φ`
(every model of any branch satisfies `φ`, and every model of `φ` satisfies some branch),
if each branch outcome is sound for its branch formula, then `partitionJoin` is sound for `φ`. -/
theorem partitionJoin_sound {φ : CNF ℕ} {branches : List (CNF ℕ × SolveOutcome)}
    (hrefine : ∀ p ∈ branches, ∀ σ, p.1.eval σ = true → φ.eval σ = true)
    (hcover : φ.Satisfiable → ∃ p ∈ branches, p.1.Satisfiable)
    (hsound : ∀ p ∈ branches, p.2.SoundFor p.1) :
    (partitionJoin (branches.map Prod.snd)).SoundFor φ := by
  cases hj : partitionJoin (branches.map Prod.snd) with
  | unknown => exact trivial
  | sat σ =>
    have hmem : SolveOutcome.sat σ ∈ branches.map Prod.snd := mem_of_partitionJoin_eq_sat hj
    rcases List.mem_map.mp hmem with ⟨⟨ψ, o⟩, hpair, rfl⟩
    have ho : ψ.eval σ = true := hsound (ψ, .sat σ) hpair
    exact hrefine (ψ, .sat σ) hpair σ ho
  | unsat =>
    intro hsat
    rcases hcover hsat with ⟨⟨ψ, o⟩, hpair, hψsat⟩
    have hall := forall_unsat_of_partitionJoin_eq_unsat hj
    have ho : o = .unsat := hall o (List.mem_map.mpr ⟨(ψ, o), hpair, rfl⟩)
    subst ho
    exact hsound (ψ, .unsat) hpair hψsat

/-! ### Non-Vacuity Witness -/

/-- Joint non-vacuity witness for Sections 2 and 3 on concrete non-degenerate carriers:
duck typing with multiple inheritance (2 classes, 2 methods), solver `pause`/`resume`/`cancel`
with 2 distinct `webPid`s, a 3-worker diversification portfolio, and a 2-child `JoinBarrier`. -/
theorem architecture_nonvacuity :
    ∃ (cs : Set (String × String)) (C : Set String) (I : Set String)
      (d : Diversification) (b : JoinBarrier 2 SolveOutcome),
      Implements cs C I ∧
      (pauseSolver (SolverStatus.solving (1 : ℕ)) 2).2 = .err .unauthorized ∧
      (cancelSolver (SolverStatus.solving (1 : ℕ)) 1) = (.idle, .ok .unknown) ∧
      d.size = 3 ∧
      b.counter = 2 := by
  refine ⟨{("SatCnf", "addClause"), ("WebIODevice", "solve")},
    {"SatCnf", "WebIODevice"}, {"addClause", "solve"},
    Diversification.portfolio 3 (fun _ _ => none) ⟨1, by omega⟩,
    ((JoinBarrier.init 2 SolveOutcome).record ⟨0, by omega⟩ .unknown).record
      ⟨1, by omega⟩ .unsat, ?_, ?_, ?_, rfl, ?_⟩
  · intro m hm
    rcases hm with rfl | rfl
    · exact ⟨"SatCnf", Or.inl rfl, Or.inl rfl⟩
    · exact ⟨"WebIODevice", Or.inr rfl, Or.inr rfl⟩
  · simp [pauseSolver]
  · simp
  · decide

end Papers.arxiv_2302_00635

end
