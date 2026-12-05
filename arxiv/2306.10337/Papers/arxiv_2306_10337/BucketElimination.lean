module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randal E. Bryant, "Notes on "Bounds on
   BDD-Based Bucket Elimination''", arXiv:2306.10337, https://arxiv.org/abs/2306.10337. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2306_10337.OBDD
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# BDD-Based Bucket Elimination

This module formalizes generalized (two-order) BDD-based bucket elimination for CNF formulas
using independent BDD variable ordering `bddOrder : V ≃ Fin m` (`πᵥ`) and bucket elimination
ordering `bucketOrder : V ≃ Fin m` (`π_b`), following Section 2 of Randal E. Bryant,
*Notes on "Bounds on BDD-Based Bucket Elimination"* (`arXiv:2306.10337`, `main.tex:248-299`).

## Main definitions

* `Papers.arxiv_2306_10337.BucketState`, `Papers.arxiv_2306_10337.RunOutcome`:
  bucket-table state (buckets, existential-quantification witnesses, trace of all intermediate
  ROBDDs, and operation counter).
* `Papers.arxiv_2306_10337.initBuckets`, `Papers.arxiv_2306_10337.processBucket`,
  `Papers.arxiv_2306_10337.runBucketsUpTo`, `Papers.arxiv_2306_10337.runBucketElim`:
  the Section 2 bucket-elimination algorithm.
* `Papers.arxiv_2306_10337.reconstructModel`: constructive satisfying-assignment generator
  assigning variables in inverse bucket order (`main.tex:279-281`).

## Main results

* `Papers.arxiv_2306_10337.runBucketElim_unsat_sound`: generating `L₀` certifies
  unsatisfiability (`main.tex:268-269`).
* `Papers.arxiv_2306_10337.reconstructModel_satisfies`: completing without `L₀` yields a
  satisfying assignment via inverse-bucket-order reconstruction (`main.tex:278-281`).
* `Papers.arxiv_2306_10337.runBucketElim_isSat_iff`: soundness and completeness of
  BDD-based bucket elimination.
* `Papers.arxiv_2306_10337.runBucketsUpTo_sem`: exact existential-projection semantics
  after processing the first `k` buckets.
* `Papers.arxiv_2306_10337.runBucketElim_ops_le`: total BDD operations are bounded by
  `φ.length + m`.
* `Papers.arxiv_2306_10337.bucketSkip_example`: verification of the Section 2 worked
  example `(x₁ ∨ x₂) ∧ (¬x₁ ∨ x₂) = x₂` moving from bucket `B[x₁]` to `B[x₂]`
  (`main.tex:272-274`).
-/

public section

namespace Papers.arxiv_2306_10337

open Cslib.Logic.PL

variable {V : Type*} {m : ℕ}

/-- State of BDD-based bucket elimination over `m` buckets indexed by `Fin m`. -/
structure BucketState (V : Type*) (m : ℕ) where
  /-- `buckets k` holds the non-terminal ROBDDs currently in bucket `B[π_b⁻¹(k)]`. -/
  buckets : Fin m → List (OBDD V)
  /-- `witnesses k` records the unique ROBDD existentially quantified at bucket `k`, used for
  inverse-bucket-order model reconstruction (`main.tex:279-281`). -/
  witnesses : Fin m → Option (OBDD V)
  /-- All ROBDDs created so far (clause BDDs, conjunctions, and existential quantifications). -/
  trace : List (OBDD V)
  /-- Total number of conjunction and existential-quantification operations performed so far. -/
  ops : ℕ

/-- Outcome of running bucket elimination up to a given stage: either still active with a
`BucketState`, or terminated with constant false `L₀` (unsatisfiable) while preserving the
trace of generated ROBDDs and operation count. -/
inductive RunOutcome (V : Type*) (m : ℕ) where
  /-- Still active with bucket state `st`. -/
  | active (st : BucketState V m) : RunOutcome V m
  /-- Derived constant false node `L₀` (unsatisfiable). -/
  | unsat (trace : List (OBDD V)) (ops : ℕ) : RunOutcome V m

namespace RunOutcome

/-- Whether the outcome has not derived `L₀`. -/
def isSat : RunOutcome V m → Bool
  | .active _ => true
  | .unsat _ _ => false

/-- All ROBDDs generated during the run up to this outcome. -/
def trace : RunOutcome V m → List (OBDD V)
  | .active st => st.trace
  | .unsat tr _ => tr

/-- Number of BDD operations performed up to this outcome. -/
def ops : RunOutcome V m → ℕ
  | .active st => st.ops
  | .unsat _ n => n

@[simp] theorem isSat_active (st : BucketState V m) : (active st).isSat = true := by
  unfold isSat; rfl

@[simp] theorem isSat_unsat (tr : List (OBDD V)) (n : ℕ) :
    (unsat (V := V) (m := m) tr n).isSat = false := by
  unfold isSat; rfl

@[simp] theorem trace_active (st : BucketState V m) : (active st).trace = st.trace := by
  unfold trace; rfl

@[simp] theorem trace_unsat (tr : List (OBDD V)) (n : ℕ) :
    (unsat (V := V) (m := m) tr n).trace = tr := by
  unfold trace; rfl

@[simp] theorem ops_active (st : BucketState V m) : (active st).ops = st.ops := by
  unfold ops; rfl

@[simp] theorem ops_unsat (tr : List (OBDD V)) (n : ℕ) :
    (unsat (V := V) (m := m) tr n).ops = n := by
  unfold ops; rfl

end RunOutcome

namespace BucketState

/-- The empty initial bucket state. -/
def empty : BucketState V m where
  buckets := fun _ => []
  witnesses := fun _ => none
  trace := []
  ops := 0

/-- Conjunction semantics of all ROBDDs currently stored across all buckets. -/
def eval (st : BucketState V m) (σ : V → Bool) : Bool :=
  (List.finRange m).all fun j => (st.buckets j).all fun u => u.eval σ

theorem eval_eq_true_iff (st : BucketState V m) (σ : V → Bool) :
    st.eval σ = true ↔ ∀ (j : Fin m), ∀ u ∈ st.buckets j, u.eval σ = true := by
  simp [eval, List.all_eq_true, List.mem_finRange]

/-- Total number of ROBDDs currently residing across all buckets. -/
def totalBDDs (st : BucketState V m) : ℕ :=
  ∑ j : Fin m, (st.buckets j).length

/-- Updates bucket `k` with a new list of ROBDDs. -/
def setBucket (st : BucketState V m) (k : Fin m) (l : List (OBDD V)) : BucketState V m :=
  { st with buckets := Function.update st.buckets k l }

/-- Prepends an ROBDD `u` to bucket `j` and records `u` in `trace`. -/
def pushBucket (st : BucketState V m) (j : Fin m) (u : OBDD V) : BucketState V m :=
  { st with
    buckets := Function.update st.buckets j (u :: st.buckets j)
    trace := u :: st.trace }

/-- Structural invariant at stage `stage` (buckets `< stage` are empty, every stored node is a
non-terminal ROBDD in its `BVar` bucket, and every trace entry is an ROBDD). -/
structure Inv [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (stage : ℕ)
    (st : BucketState V m) : Prop where
  /-- Buckets strictly earlier than `stage` are empty. -/
  empty_lt : ∀ j : Fin m, (j : ℕ) < stage → st.buckets j = []
  /-- Every BDD in bucket `j` is an ROBDD whose `BVar` is `π_b⁻¹(j)`. -/
  bucket_mem : ∀ (j : Fin m), ∀ u ∈ st.buckets j,
    u.IsROBDD bddOrder ∧ ∃ h : u.vars.Nonempty, bucketOrder (u.bvar bucketOrder h) = j
  /-- Every BDD stored in any bucket is recorded in `trace`. -/
  bucket_subset_trace : ∀ (j : Fin m), ∀ u ∈ st.buckets j, u ∈ st.trace
  /-- Every BDD in `trace` is an ROBDD under `bddOrder`. -/
  trace_robdd : ∀ u ∈ st.trace, u.IsROBDD bddOrder

/-- Every BDD stored in any bucket of a stage-`stage` state has all its variables at bucket
indices `≥ stage`. -/
theorem Inv.bucketOrder_ge_of_mem_bucket [DecidableEq V] {bddOrder bucketOrder : V ≃ Fin m}
    {stage : ℕ} {st : BucketState V m} (hinv : st.Inv bddOrder bucketOrder stage)
    {j : Fin m} {u : OBDD V} (hu : u ∈ st.buckets j) {v : V} (hv : v ∈ u.vars) :
    j ≤ bucketOrder v := by
  obtain ⟨_, hne, hbvar⟩ := hinv.bucket_mem j u hu
  rw [← hbvar]
  exact u.bvar_le_of_mem_vars bucketOrder hne hv

/-- If bucket `k` is empty (and all buckets `< k` are empty), then `st.eval` does not depend on
variable `bucketOrder.symm k`. -/
theorem Inv.eval_update_of_bucket_empty [DecidableEq V] {bddOrder bucketOrder : V ≃ Fin m}
    {k : Fin m} {st : BucketState V m} (hinv : st.Inv bddOrder bucketOrder k)
    (hk : st.buckets k = []) (σ : V → Bool) (b : Bool) :
    st.eval (Function.update σ (bucketOrder.symm k) b) = st.eval σ := by
  rw [Bool.eq_iff_iff, eval_eq_true_iff, eval_eq_true_iff]
  refine forall₂_congr fun j u => forall_congr' fun hu => ?_
  have hnotmem : bucketOrder.symm k ∉ u.vars := by
    intro hmem
    have hle := hinv.bucketOrder_ge_of_mem_bucket hu hmem
    rw [Equiv.apply_symm_apply] at hle
    have hlt : ¬ (j : ℕ) < (k : ℕ) := by
      intro h
      rw [hinv.empty_lt j h] at hu
      simp at hu
    have hne : j ≠ k := by
      intro heq
      subst heq
      rw [hk] at hu
      simp at hu
    have : (j : ℕ) ≤ (k : ℕ) := hle
    exact hne (Fin.ext (by omega))
  rw [OBDD.eval_update_of_not_mem_vars hnotmem]

end BucketState

/-! ### Phase 1: Initializing buckets from a CNF formula (`main.tex:252-254`) -/

/-- Inserts a single clause `c` into the bucket state: converts `c` to an ROBDD, returning
`unsat` on `L₀`, skipping `L₁`, and otherwise placing it in bucket `B[BVar(u)]`. -/
def insertClause [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m)
    (c : Clause V) (out : RunOutcome V m) : RunOutcome V m :=
  match out with
  | .unsat tr ops => .unsat tr ops
  | .active st =>
    let u := OBDD.ofClause bddOrder c
    if h : u.vars.Nonempty then
      .active (st.pushBucket (bucketOrder (u.bvar bucketOrder h)) u)
    else if u = OBDD.leaf0 then
      .unsat (u :: st.trace) st.ops
    else
      .active { st with trace := u :: st.trace }

/-- Initializes buckets from CNF formula `φ` (`main.tex:252-254`). Using `foldr` preserves the
order of clauses within each bucket. -/
def initBuckets [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V) :
    RunOutcome V m :=
  φ.foldr (insertClause bddOrder bucketOrder) (.active BucketState.empty)

theorem initBuckets_trace_robdd [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V) :
    ∀ u ∈ (initBuckets bddOrder bucketOrder φ).trace, u.IsROBDD bddOrder := by
  induction φ with
  | nil => intro u hu; simp [initBuckets, BucketState.empty] at hu
  | cons c cs ih =>
    change ∀ u ∈ (insertClause bddOrder bucketOrder c (initBuckets bddOrder bucketOrder cs)).trace,
      u.IsROBDD bddOrder
    cases hrec : initBuckets bddOrder bucketOrder cs with
    | unsat tr ops =>
      intro u hu
      exact ih u (by simpa [insertClause, hrec] using hu)
    | active st =>
      intro u hu
      simp only [insertClause] at hu
      split_ifs at hu with hne h0
      · simp only [RunOutcome.trace_active, BucketState.pushBucket, List.mem_cons] at hu
        rcases hu with rfl | hmem
        · exact OBDD.isROBDD_ofClause bddOrder c
        · exact ih u (by simpa [hrec] using hmem)
      · simp only [RunOutcome.trace_unsat, List.mem_cons] at hu
        rcases hu with rfl | hmem
        · exact OBDD.isROBDD_ofClause bddOrder c
        · exact ih u (by simpa [hrec] using hmem)
      · simp only [RunOutcome.trace_active, List.mem_cons] at hu
        rcases hu with rfl | hmem
        · exact OBDD.isROBDD_ofClause bddOrder c
        · exact ih u (by simpa [hrec] using hmem)

/-- Initialization correctness: either `initBuckets` returns `unsat` (certifying `¬ φ.Satisfiable`)
or it returns `active st` satisfying `BucketState.Inv` at stage `0`, `st.eval σ = φ.eval σ`,
`st.totalBDDs ≤ φ.length`, `st.ops = 0`, and `st.witnesses = fun _ => none`. -/
theorem initBuckets_spec [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V) :
    match initBuckets bddOrder bucketOrder φ with
    | .unsat _ ops => ¬ φ.Satisfiable ∧ ops = 0
    | .active st =>
      st.Inv bddOrder bucketOrder 0 ∧
      (∀ σ, st.eval σ = φ.eval σ) ∧
      st.totalBDDs ≤ φ.length ∧
      st.ops = 0 ∧
      st.witnesses = fun _ => none := by
  induction φ with
  | nil =>
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, rfl, rfl⟩
    · intro j hj; omega
    · intro j u hu; simp [BucketState.empty] at hu
    · intro j u hu; simp [BucketState.empty] at hu
    · intro u hu; simp [BucketState.empty] at hu
    · intro σ; simp [BucketState.eval, BucketState.empty]
    · simp [BucketState.totalBDDs, BucketState.empty]
  | cons c cs ih =>
    change match insertClause bddOrder bucketOrder c (initBuckets bddOrder bucketOrder cs) with
      | .unsat _ ops => ¬ CNF.Satisfiable (c :: cs) ∧ ops = 0
      | .active st =>
        st.Inv bddOrder bucketOrder 0 ∧
        (∀ σ, st.eval σ = CNF.eval σ (c :: cs)) ∧
        st.totalBDDs ≤ (c :: cs).length ∧
        st.ops = 0 ∧
        st.witnesses = fun _ => none
    cases hrec : initBuckets bddOrder bucketOrder cs with
    | unsat tr ops =>
      rw [hrec] at ih
      obtain ⟨hunsat, hops⟩ := ih
      refine ⟨?_, hops⟩
      rintro ⟨σ, hσ⟩
      simp only [CNF.eval_cons, Bool.and_eq_true] at hσ
      exact hunsat ⟨σ, hσ.2⟩
    | active st =>
      rw [hrec] at ih
      obtain ⟨hinv, heval, htot, hops, hwit⟩ := ih
      simp only [insertClause]
      set u := OBDD.ofClause bddOrder c
      have hu_robdd : u.IsROBDD bddOrder := OBDD.isROBDD_ofClause bddOrder c
      split_ifs with hne h0
      · -- Non-terminal clause BDD pushed into bucket `j = bucketOrder (u.bvar ...)`
        set j₀ := bucketOrder (u.bvar bucketOrder hne)
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, hops, hwit⟩
        · intro j hj; omega
        · intro j w hw
          simp only [BucketState.pushBucket] at hw
          by_cases hjj : j = j₀
          · rw [hjj] at hw ⊢
            simp only [Function.update_self, List.mem_cons] at hw
            rcases hw with rfl | hw'
            · exact ⟨hu_robdd, hne, rfl⟩
            · exact hinv.bucket_mem j₀ w hw'
          · rw [Function.update_of_ne hjj] at hw
            exact hinv.bucket_mem j w hw
        · intro j w hw
          simp only [BucketState.pushBucket] at hw ⊢
          by_cases hjj : j = j₀
          · rw [hjj] at hw
            simp only [Function.update_self, List.mem_cons] at hw
            rcases hw with rfl | hw'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hinv.bucket_subset_trace j₀ w hw')
          · rw [Function.update_of_ne hjj] at hw
            exact List.mem_cons_of_mem _ (hinv.bucket_subset_trace j w hw)
        · intro w hw
          simp only [BucketState.pushBucket, List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact hu_robdd
          · exact hinv.trace_robdd w hw'
        · intro σ
          rw [CNF.eval_cons, ← heval σ, Bool.eq_iff_iff, BucketState.eval_eq_true_iff,
            Bool.and_eq_true, BucketState.eval_eq_true_iff]
          constructor
          · intro hall
            refine ⟨?_, fun j w hw => ?_⟩
            · have := hall j₀ u (by simp [BucketState.pushBucket])
              simpa [u] using this
            · by_cases hjj : j = j₀
              · rw [hjj] at hw
                exact hall j₀ w (by simp [BucketState.pushBucket, hw])
              · exact hall j w (by simp [BucketState.pushBucket, Function.update_of_ne hjj, hw])
          · rintro ⟨hc, hst⟩ j w hw
            simp only [BucketState.pushBucket] at hw
            by_cases hjj : j = j₀
            · rw [hjj] at hw
              simp only [Function.update_self, List.mem_cons] at hw
              rcases hw with rfl | hw'
              · simpa [u] using hc
              · exact hst j₀ w hw'
            · rw [Function.update_of_ne hjj] at hw
              exact hst j w hw
        · have htot_push : (st.pushBucket j₀ u).totalBDDs = st.totalBDDs + 1 := by
            classical
            unfold BucketState.totalBDDs BucketState.pushBucket
            simp only
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            have hsum : ∑ x ∈ Finset.univ.erase j₀,
                (Function.update st.buckets j₀ (u :: st.buckets j₀) x).length =
                ∑ x ∈ Finset.univ.erase j₀, (st.buckets x).length := by
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
            rw [hsum, Function.update_self, List.length_cons]
            omega
          rw [htot_push, List.length_cons]
          omega
      · -- `u = leaf0`: clause `c` is unsatisfiable
        refine ⟨?_, hops⟩
        rintro ⟨σ, hσ⟩
        simp only [CNF.eval_cons, Bool.and_eq_true] at hσ
        have hfalse : u.eval σ = false := by simp [u, h0]
        rw [OBDD.eval_ofClause] at hfalse
        exact Bool.false_ne_true (hfalse.symm.trans hσ.1)
      · -- `u = leaf1`: clause `c` is tautological
        have h1 : u = OBDD.leaf1 := by
          have := OBDD.vars_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
          rcases this with h' | h'
          · exact absurd h' h0
          · exact h'
        refine ⟨⟨hinv.empty_lt, hinv.bucket_mem,
          fun j w hw => List.mem_cons_of_mem _ (hinv.bucket_subset_trace j w hw), ?_⟩,
          ?_, ?_, hops, hwit⟩
        · intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact hu_robdd
          · exact hinv.trace_robdd w hw'
        · intro σ
          have hct : c.eval σ = true := by
            rw [← OBDD.eval_ofClause bddOrder c σ]
            change u.eval σ = true
            simp [h1]
          simpa [BucketState.eval, hct] using heval σ
        · simpa [BucketState.totalBDDs] using htot.trans (Nat.le_succ _)

/-! ### Phase 2: Processing a single bucket (`main.tex:256-277`) -/

/-- Auxiliary recursion implementing Steps 1 and 2 of Section 2 (`main.tex:257-277`) on bucket `k`:
* If bucket `k` is empty, return `active st` (recording witness `none`).
* If bucket `k` has a single node `[u]`, remove `u`, record `some u` as witness for bucket `k`,
  existentially quantify `u` by `π_b⁻¹(k)`, and if the result `v` is non-terminal (`v ≠ L₁`),
  place `v` in bucket `B[BVar(v)]` (guaranteed `> k`).
* If bucket `k` has `≥ 2` nodes `u :: v :: rest`, form `w = u ∧ v`, return `unsat` if `w = L₀`,
  otherwise place `w` in `B[BVar(w)]` (guaranteed `≥ k`) and continue until bucket `k` is empty.
The fuel argument `fuel` bounds `(st.buckets k).length` (we show exact termination with
`fuel = (st.buckets k).length` since every Step 2 strictly decreases `(st.buckets k).length`). -/
def processBucketAux [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (k : Fin m) :
    ℕ → BucketState V m → RunOutcome V m
  | 0, st => .active st
  | fuel + 1, st =>
    match st.buckets k with
    | [] => .active st
    | [u] =>
      let st₁ : BucketState V m :=
        { st with
          buckets := Function.update st.buckets k []
          witnesses := Function.update st.witnesses k (some u)
          ops := st.ops + 1 }
      let v := OBDD.existsVar bddOrder (bucketOrder.symm k) u
      if h : v.vars.Nonempty then
        .active (st₁.pushBucket (bucketOrder (v.bvar bucketOrder h)) v)
      else
        .active { st₁ with trace := v :: st₁.trace }
    | u :: v :: rest =>
      let w := OBDD.and bddOrder u v
      let st₁ : BucketState V m :=
        { st with
          buckets := Function.update st.buckets k rest
          ops := st.ops + 1 }
      if h : w.vars.Nonempty then
        let j := bucketOrder (w.bvar bucketOrder h)
        processBucketAux bddOrder bucketOrder k fuel (st₁.pushBucket j w)
      else if w = OBDD.leaf0 then
        .unsat (w :: st₁.trace) st₁.ops
      else
        processBucketAux bddOrder bucketOrder k fuel { st₁ with trace := w :: st₁.trace }

/-- Processes bucket `k` completely until it is empty or `L₀` is derived. -/
def processBucket [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (k : Fin m)
    (st : BucketState V m) : RunOutcome V m :=
  processBucketAux bddOrder bucketOrder k (st.buckets k).length st

/-- Processes buckets `0, 1, ..., stage - 1` sequentially according to `bucketOrder`
(`main.tex:256`). -/
def runBucketsUpTo [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V) :
    ℕ → RunOutcome V m
  | 0 => initBuckets bddOrder bucketOrder φ
  | k + 1 =>
    match runBucketsUpTo bddOrder bucketOrder φ k with
    | .unsat tr ops => .unsat tr ops
    | .active st =>
      if hk : k < m then
        processBucket bddOrder bucketOrder ⟨k, hk⟩ st
      else
        .active st

/-- Runs full BDD-based bucket elimination over all `m` buckets (`main.tex:248-281`). -/
def runBucketElim [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V) :
    RunOutcome V m :=
  runBucketsUpTo bddOrder bucketOrder φ m

/-- Stage `0` of `runBucketsUpTo` is `initBuckets`. -/
theorem runBucketsUpTo_zero [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V) :
    runBucketsUpTo bddOrder bucketOrder φ 0 = initBuckets bddOrder bucketOrder φ := by
  rw [runBucketsUpTo]

/-- Advancing an active stage `k < m` of `runBucketsUpTo` applies `processBucket` at `k`. -/
theorem runBucketsUpTo_succ_active [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V)
    {k : ℕ} (hk : k < m) {st : BucketState V m}
    (h : runBucketsUpTo bddOrder bucketOrder φ k = .active st) :
    runBucketsUpTo bddOrder bucketOrder φ (k + 1) =
      processBucket bddOrder bucketOrder ⟨k, hk⟩ st := by
  rw [runBucketsUpTo, h]
  simp only [hk, ↓reduceDIte]

/-- Once `runBucketsUpTo` returns `unsat`, all later stages return the same `unsat` outcome. -/
theorem runBucketsUpTo_succ_unsat [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V)
    {k : ℕ} {tr : List (OBDD V)} {ops : ℕ}
    (h : runBucketsUpTo bddOrder bucketOrder φ k = .unsat tr ops) :
    runBucketsUpTo bddOrder bucketOrder φ (k + 1) = .unsat tr ops := by
  rw [runBucketsUpTo, h]

/-- `runBucketElim` is `runBucketsUpTo` at stage `m`. -/
theorem runBucketElim_eq [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V) :
    runBucketElim bddOrder bucketOrder φ = runBucketsUpTo bddOrder bucketOrder φ m := by
  rw [runBucketElim]

/-! ### Trace monotonicity helpers -/

private theorem processBucketAux_trace_subset [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m)
    (k : Fin m) : ∀ (fuel : ℕ) (st : BucketState V m) (u : OBDD V),
      u ∈ st.trace → u ∈ (processBucketAux bddOrder bucketOrder k fuel st).trace
  | 0, _, _, hu => hu
  | fuel + 1, st, u, hu => by
    simp only [processBucketAux]
    cases hbk : st.buckets k with
    | nil => exact hu
    | cons a l =>
      cases l with
      | nil =>
        dsimp only
        split_ifs
        · exact List.mem_cons_of_mem _ hu
        · exact List.mem_cons_of_mem _ hu
      | cons b rest =>
        dsimp only
        split_ifs
        · exact processBucketAux_trace_subset bddOrder bucketOrder k fuel _ u
            (List.mem_cons_of_mem _ hu)
        · exact List.mem_cons_of_mem _ hu
        · exact processBucketAux_trace_subset bddOrder bucketOrder k fuel _ u
            (List.mem_cons_of_mem _ hu)

/-- Any ROBDD present in the trace at stage `k` remains in the trace at every later stage
`k' ≥ k` (including the final `runBucketElim` trace, even if `L₀` is derived later). -/
theorem runBucketsUpTo_trace_mono [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m)
    (φ : CNF V) {k k' : ℕ} (hle : k ≤ k') {u : OBDD V}
    (hu : u ∈ (runBucketsUpTo bddOrder bucketOrder φ k).trace) :
    u ∈ (runBucketsUpTo bddOrder bucketOrder φ k').trace := by
  induction hle with
  | refl => exact hu
  | @step j _ ih =>
    simp only [runBucketsUpTo]
    cases hrun : runBucketsUpTo bddOrder bucketOrder φ j with
    | unsat tr ops => simpa [hrun] using ih
    | active st =>
      split_ifs with hj
      · exact processBucketAux_trace_subset bddOrder bucketOrder ⟨j, hj⟩ _ st u
          (by simpa [hrun] using ih)
      · simpa [hrun] using ih

/-- Any ROBDD present in the trace at stage `k ≤ m` belongs to `(runBucketElim ...).trace`. -/
theorem mem_trace_runBucketElim_of_stage [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m)
    (φ : CNF V) {k : ℕ} (hk : k ≤ m) {u : OBDD V}
    (hu : u ∈ (runBucketsUpTo bddOrder bucketOrder φ k).trace) :
    u ∈ (runBucketElim bddOrder bucketOrder φ).trace :=
  runBucketsUpTo_trace_mono bddOrder bucketOrder φ hk hu

/-! ### Inverse-bucket-order model reconstruction (`main.tex:279-281`) -/

/-- Assigns values to variables `bucketOrder.symm (k - 1), ..., bucketOrder.symm 0` in inverse
bucket order using the recorded bucket witnesses, keeping variables at indices `≥ k` fixed to
their values in `σ`. -/
def reconstructFrom [DecidableEq V] (bucketOrder : V ≃ Fin m) :
    ℕ → (Fin m → Option (OBDD V)) → (V → Bool) → (V → Bool)
  | 0, _, σ => σ
  | k + 1, witnesses, σ =>
    if hk : k < m then
      let x := bucketOrder.symm ⟨k, hk⟩
      let b :=
        match witnesses ⟨k, hk⟩ with
        | none => σ x
        | some u => if u.eval (Function.update σ x false) then false else true
      reconstructFrom bucketOrder k witnesses (Function.update σ x b)
    else
      reconstructFrom bucketOrder k witnesses σ

/-- Constructive model generator assigning all variables in inverse bucket order
(`main.tex:279-281`). -/
def reconstructModel [DecidableEq V] (bucketOrder : V ≃ Fin m)
    (witnesses : Fin m → Option (OBDD V)) : V → Bool :=
  reconstructFrom bucketOrder m witnesses (fun _ => false)

/-- `reconstructFrom` with stage `k` depends only on witnesses at indices `< k`. -/
private theorem reconstructFrom_congr [DecidableEq V] (bucketOrder : V ≃ Fin m) :
    ∀ (k : ℕ) (w₁ w₂ : Fin m → Option (OBDD V)) (σ : V → Bool),
      (∀ j : Fin m, (j : ℕ) < k → w₁ j = w₂ j) →
        reconstructFrom bucketOrder k w₁ σ = reconstructFrom bucketOrder k w₂ σ
  | 0, _, _, _, _ => rfl
  | k + 1, w₁, w₂, σ, hcongr => by
    simp only [reconstructFrom]
    split_ifs with hk
    · have hk_eq : w₁ ⟨k, hk⟩ = w₂ ⟨k, hk⟩ := hcongr ⟨k, hk⟩ (Nat.lt_succ_self k)
      rw [hk_eq]
      exact reconstructFrom_congr bucketOrder k w₁ w₂ _ fun j hj =>
        hcongr j (Nat.lt_succ_of_lt hj)
    · exact reconstructFrom_congr bucketOrder k w₁ w₂ _ fun j hj =>
        hcongr j (Nat.lt_succ_of_lt hj)

/-- `reconstructFrom` with stage `k` leaves every variable at bucket index `≥ k` unchanged. -/
theorem reconstructFrom_eq_of_ge [DecidableEq V] (bucketOrder : V ≃ Fin m) :
    ∀ (k : ℕ) (witnesses : Fin m → Option (OBDD V)) (σ : V → Bool) (v : V),
      k ≤ (bucketOrder v : ℕ) → reconstructFrom bucketOrder k witnesses σ v = σ v
  | 0, _, _, _, _ => rfl
  | k + 1, witnesses, σ, v, hge => by
    simp only [reconstructFrom]
    split_ifs with hk
    · rw [reconstructFrom_eq_of_ge bucketOrder k witnesses _ v (Nat.le_of_succ_le hge)]
      have hne : v ≠ bucketOrder.symm ⟨k, hk⟩ := by
        intro heq
        have : (bucketOrder v : ℕ) = k := by simp [heq]
        omega
      simp [Function.update_of_ne hne]
    · exact reconstructFrom_eq_of_ge bucketOrder k witnesses σ v (Nat.le_of_succ_le hge)

/-! ### Bucket-processing invariants, soundness, completeness & operation bound -/

/-- Exact specification of `processBucketAux` on bucket `k`:
preserves `BucketState.Inv` (advancing stage from `k` to `k + 1`), preserves all witnesses `< k`,
computes the exact existential projection over `bucketOrder.symm k`, and respects the potential
bound `totalBDDs + ops`. -/
private theorem processBucketAux_spec [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m)
    (k : Fin m) :
    ∀ (fuel : ℕ) (st : BucketState V m),
      st.Inv bddOrder bucketOrder k →
      (st.buckets k).length ≤ fuel →
      match processBucketAux bddOrder bucketOrder k fuel st with
      | .unsat tr ops =>
        (∀ σ, st.eval σ = false) ∧ ops ≤ st.totalBDDs + st.ops ∧
          ∀ u ∈ tr, u.IsROBDD bddOrder
      | .active st' =>
        st'.Inv bddOrder bucketOrder (k.val + 1) ∧
        (∀ j : Fin m, j.val < k.val → st'.witnesses j = st.witnesses j) ∧
        (∀ σ, st'.eval σ = true ↔
          ∃ b : Bool, st.eval (Function.update σ (bucketOrder.symm k) b) = true) ∧
        (∀ σ, st'.eval σ = true →
          let x := bucketOrder.symm k
          let b := match st'.witnesses k with
            | none => σ x
            | some u => if u.eval (Function.update σ x false) then false else true
          st.eval (Function.update σ x b) = true) ∧
        st'.totalBDDs + st'.ops ≤ st.totalBDDs + st.ops + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv hlen
    have hnil : st.buckets k = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    rw [processBucketAux]
    refine ⟨⟨?_, hinv.bucket_mem, hinv.bucket_subset_trace, hinv.trace_robdd⟩,
      fun _ _ => rfl, ?_, ?_, by omega⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hinv.empty_lt j hlt
      · exact Fin.ext heq ▸ hnil
    · intro σ
      constructor
      · intro h; exact ⟨σ (bucketOrder.symm k), by simpa using h⟩
      · rintro ⟨b, hb⟩; rwa [hinv.eval_update_of_bucket_empty hnil] at hb
    · intro σ hσ
      exact (hinv.eval_update_of_bucket_empty hnil σ _).trans hσ
  | succ fuel ih =>
    intro st hinv hlen
    rw [processBucketAux]
    cases hbk : st.buckets k with
    | nil =>
      refine ⟨⟨?_, hinv.bucket_mem, hinv.bucket_subset_trace, hinv.trace_robdd⟩,
        fun _ _ => rfl, ?_, ?_, by omega⟩
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hinv.empty_lt j hlt
        · exact Fin.ext heq ▸ hbk
      · intro σ
        constructor
        · intro h; exact ⟨σ (bucketOrder.symm k), by simpa using h⟩
        · rintro ⟨b, hb⟩; rwa [hinv.eval_update_of_bucket_empty hbk] at hb
      · intro σ hσ
        exact (hinv.eval_update_of_bucket_empty hbk σ _).trans hσ
    | cons u tail =>
      cases tail with
      | nil =>
        -- Step 1: single node `[u]` in bucket `k`, existentially quantify over `x = π_b⁻¹(k)`.
        have hu_in : u ∈ st.buckets k := by rw [hbk]; exact List.mem_cons_self
        obtain ⟨hu_robdd, hu_ne, hu_bvar⟩ := hinv.bucket_mem k u hu_in
        set x := bucketOrder.symm k
        set v := OBDD.existsVar bddOrder x u
        have hv_robdd : v.IsROBDD bddOrder := OBDD.isROBDD_existsVar x hu_robdd
        have hux : u.bvar bucketOrder hu_ne = x := by
          apply bucketOrder.injective
          rw [hu_bvar, Equiv.apply_symm_apply]
        set st₁ : BucketState V m :=
          { st with
            buckets := Function.update st.buckets k []
            witnesses := Function.update st.witnesses k (some u)
            ops := st.ops + 1 }
        have hst₁_inv : st₁.Inv bddOrder bucketOrder (k.val + 1) := by
          refine ⟨?_, ?_, ?_, hinv.trace_robdd⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · by_cases hjk : j = k
              · subst hjk; simp [st₁]
              · simp [st₁, Function.update_of_ne hjk, hinv.empty_lt j hlt]
            · have : j = k := Fin.ext heq
              subst this; simp [st₁]
          · intro j w hw
            by_cases hjk : j = k
            · subst hjk; simp [st₁] at hw
            · simp only [st₁, Function.update_of_ne hjk] at hw
              exact hinv.bucket_mem j w hw
          · intro j w hw
            by_cases hjk : j = k
            · subst hjk; simp [st₁] at hw
            · simp only [st₁, Function.update_of_ne hjk] at hw
              exact hinv.bucket_subset_trace j w hw
        have hst₁_eval_iff : ∀ σ, st.eval σ = true ↔ st₁.eval σ = true ∧ u.eval σ = true := by
          intro σ
          rw [BucketState.eval_eq_true_iff, BucketState.eval_eq_true_iff]
          constructor
          · intro hall
            refine ⟨fun j w hw => ?_, hall k u hu_in⟩
            by_cases hjk : j = k
            · subst hjk; simp [st₁] at hw
            · simp only [st₁, Function.update_of_ne hjk] at hw
              exact hall j w hw
          · rintro ⟨h1, hu_t⟩ j w hw
            by_cases hjk : j = k
            · subst hjk
              rw [hbk, List.mem_singleton] at hw
              subst hw; exact hu_t
            · exact h1 j w (by simp [st₁, Function.update_of_ne hjk, hw])
        have hst₁_indep : ∀ σ b, st₁.eval (Function.update σ x b) = st₁.eval σ := fun σ b => by
          have hinv_k : st₁.Inv bddOrder bucketOrder k :=
            ⟨fun j hj => hst₁_inv.empty_lt j (Nat.lt_succ_of_lt hj), hst₁_inv.bucket_mem,
              hst₁_inv.bucket_subset_trace, hst₁_inv.trace_robdd⟩
          exact hinv_k.eval_update_of_bucket_empty (by simp [st₁]) σ b
        have hst₁_tot : st₁.totalBDDs + 1 = st.totalBDDs := by
          classical
          unfold BucketState.totalBDDs
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hsum : ∑ j ∈ Finset.univ.erase k, (st₁.buckets j).length =
              ∑ j ∈ Finset.univ.erase k, (st.buckets j).length :=
            Finset.sum_congr rfl fun j hj => by
              simp [st₁, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hsum]
          simp [st₁, hbk]
          omega
        dsimp only
        split_ifs with hv_ne
        · -- `v` is non-terminal; placed in bucket `j₁ = bucketOrder (v.bvar ...)` with `j₁ > k`
          set j₁ := bucketOrder (v.bvar bucketOrder hv_ne)
          have hgt : k < j₁ := by
            have h := OBDD.bvar_existsVar_gt (πᵥ := bddOrder) (π_b := bucketOrder)
              hu_robdd.isOrdered hu_ne hux hv_ne
            simpa [x, v, j₁] using h
          have heval_push : ∀ σ, (st₁.pushBucket j₁ v).eval σ = true ↔
              st₁.eval σ = true ∧ v.eval σ = true := by
            intro σ
            rw [BucketState.eval_eq_true_iff, BucketState.eval_eq_true_iff]
            constructor
            · intro hall
              refine ⟨fun j w hw => ?_, hall j₁ v (by simp [BucketState.pushBucket])⟩
              by_cases hjj : j = j₁
              · rw [hjj] at hw; exact hall j₁ w (by simp [BucketState.pushBucket, hw])
              · exact hall j w (by simp [BucketState.pushBucket, Function.update_of_ne hjj, hw])
            · rintro ⟨h1, hv_t⟩ j w hw
              simp only [BucketState.pushBucket] at hw
              by_cases hjj : j = j₁
              · rw [hjj] at hw
                simp only [Function.update_self, List.mem_cons] at hw
                rcases hw with rfl | hw'
                · exact hv_t
                · exact h1 j₁ w hw'
              · rw [Function.update_of_ne hjj] at hw
                exact h1 j w hw
          have hpush_tot : (st₁.pushBucket j₁ v).totalBDDs = st₁.totalBDDs + 1 := by
            classical
            unfold BucketState.totalBDDs BucketState.pushBucket
            simp only
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
            have hsum : ∑ j ∈ Finset.univ.erase j₁,
                (Function.update st₁.buckets j₁ (v :: st₁.buckets j₁) j).length =
                ∑ j ∈ Finset.univ.erase j₁, (st₁.buckets j).length :=
              Finset.sum_congr rfl fun j hj => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hsum, Function.update_self, List.length_cons]
            omega
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
          · intro j hj
            have hne_j : j ≠ j₁ := by
              intro heq; subst heq
              have : (k : ℕ) < (j₁ : ℕ) := hgt
              omega
            simp only [BucketState.pushBucket, Function.update_of_ne hne_j]
            exact hst₁_inv.empty_lt j hj
          · intro j w hw
            simp only [BucketState.pushBucket] at hw
            by_cases hjj : j = j₁
            · rw [hjj] at hw ⊢
              simp only [Function.update_self, List.mem_cons] at hw
              rcases hw with rfl | hw'
              · exact ⟨hv_robdd, hv_ne, rfl⟩
              · exact hst₁_inv.bucket_mem j₁ w hw'
            · rw [Function.update_of_ne hjj] at hw
              exact hst₁_inv.bucket_mem j w hw
          · intro j w hw
            simp only [BucketState.pushBucket] at hw ⊢
            by_cases hjj : j = j₁
            · rw [hjj] at hw
              simp only [Function.update_self, List.mem_cons] at hw
              rcases hw with rfl | hw'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hst₁_inv.bucket_subset_trace j₁ w hw')
            · rw [Function.update_of_ne hjj] at hw
              exact List.mem_cons_of_mem _ (hst₁_inv.bucket_subset_trace j w hw)
          · intro w hw
            simp only [BucketState.pushBucket, List.mem_cons] at hw
            rcases hw with rfl | hw'
            · exact hv_robdd
            · exact hst₁_inv.trace_robdd w hw'
          · intro j hj
            have hne_jk : j ≠ k := fun h => by subst h; exact lt_irrefl _ hj
            simp [BucketState.pushBucket, Function.update_of_ne hne_jk]
          · intro σ
            rw [heval_push, OBDD.eval_existsVar x hu_robdd.isOrdered σ]
            constructor
            · rintro ⟨h1, b, hb⟩
              exact ⟨b, (hst₁_eval_iff _).mpr ⟨by rwa [hst₁_indep], hb⟩⟩
            · rintro ⟨b, hb⟩
              obtain ⟨h1, hu_t⟩ := (hst₁_eval_iff _).mp hb
              rw [hst₁_indep] at h1
              exact ⟨h1, b, hu_t⟩
          · intro σ hσ
            obtain ⟨h1, hv_t⟩ := (heval_push σ).mp hσ
            obtain ⟨b₀, hb₀⟩ := (OBDD.eval_existsVar x hu_robdd.isOrdered σ).mp hv_t
            simp only [BucketState.pushBucket, Function.update_self]
            split_ifs with hf
            · exact (hst₁_eval_iff _).mpr ⟨by rwa [hst₁_indep], hf⟩
            · have ht : u.eval (Function.update σ x true) = true := by
                cases b₀ with
                | false => exact absurd hb₀ hf
                | true => exact hb₀
              exact (hst₁_eval_iff _).mpr ⟨by rwa [hst₁_indep], ht⟩
          · change (st₁.pushBucket j₁ v).totalBDDs + (st.ops + 1) ≤ st.totalBDDs + st.ops + 1
            omega
        · -- `v` is terminal; since `u` is non-terminal (`u ≠ L₀`), `v = L₁`
          have hu_ne0 : u ≠ OBDD.leaf0 := (OBDD.vars_nonempty_iff.mp hu_ne).1
          have hv_ne0 : v ≠ OBDD.leaf0 := OBDD.existsVar_ne_leaf0 hu_robdd hu_ne0 x
          have hv_eq1 : v = OBDD.leaf1 := by
            rcases OBDD.vars_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp hv_ne) with
              h0 | h1
            · exact absurd h0 hv_ne0
            · exact h1
          have hv_true : ∀ σ, v.eval σ = true := fun σ => by rw [hv_eq1]; simp
          refine ⟨⟨hst₁_inv.empty_lt, hst₁_inv.bucket_mem,
            fun j w hw => List.mem_cons_of_mem _ (hst₁_inv.bucket_subset_trace j w hw), ?_⟩,
            ?_, ?_, ?_, ?_⟩
          · intro w hw
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw'
            · exact hv_robdd
            · exact hst₁_inv.trace_robdd w hw'
          · intro j hj
            have hne_jk : j ≠ k := fun h => by subst h; exact lt_irrefl _ hj
            simp [Function.update_of_ne hne_jk]
          · intro σ
            have hvt : ∃ b : Bool, u.eval (Function.update σ x b) = true :=
              (OBDD.eval_existsVar x hu_robdd.isOrdered σ).mp (hv_true σ)
            change st₁.eval σ = true ↔ ∃ b, st.eval (Function.update σ x b) = true
            constructor
            · intro h1
              obtain ⟨b, hb⟩ := hvt
              exact ⟨b, (hst₁_eval_iff _).mpr ⟨by rwa [hst₁_indep], hb⟩⟩
            · rintro ⟨b, hb⟩
              obtain ⟨h1, _⟩ := (hst₁_eval_iff _).mp hb
              rwa [hst₁_indep] at h1
          · intro σ hσ
            have h1 : st₁.eval σ = true := hσ
            obtain ⟨b₀, hb₀⟩ := (OBDD.eval_existsVar x hu_robdd.isOrdered σ).mp (hv_true σ)
            simp only [Function.update_self]
            split_ifs with hf
            · exact (hst₁_eval_iff _).mpr ⟨by rwa [hst₁_indep], hf⟩
            · have ht : u.eval (Function.update σ x true) = true := by
                cases b₀ with
                | false => exact absurd hb₀ hf
                | true => exact hb₀
              exact (hst₁_eval_iff _).mpr ⟨by rwa [hst₁_indep], ht⟩
          · change st₁.totalBDDs + (st.ops + 1) ≤ st.totalBDDs + st.ops + 1
            omega
      | cons v rest =>
        -- Step 2: `≥ 2` nodes `u :: v :: rest` in bucket `k`; form conjunction `w = u ∧ v`.
        have hu_in : u ∈ st.buckets k := by rw [hbk]; exact List.mem_cons_self
        have hv_in : v ∈ st.buckets k := by
          rw [hbk]; exact List.mem_cons_of_mem _ List.mem_cons_self
        obtain ⟨hu_robdd, hu_ne, hu_bvar⟩ := hinv.bucket_mem k u hu_in
        obtain ⟨hv_robdd, hv_ne, hv_bvar⟩ := hinv.bucket_mem k v hv_in
        set w := OBDD.and bddOrder u v
        have hw_robdd : w.IsROBDD bddOrder := OBDD.isROBDD_and hu_robdd hv_robdd
        set st₁ : BucketState V m :=
          { st with
            buckets := Function.update st.buckets k rest
            ops := st.ops + 1 }
        have hst₁_tot : st₁.totalBDDs + 2 = st.totalBDDs := by
          classical
          unfold BucketState.totalBDDs
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hsum : ∑ j ∈ Finset.univ.erase k, (st₁.buckets j).length =
              ∑ j ∈ Finset.univ.erase k, (st.buckets j).length :=
            Finset.sum_congr rfl fun j hj => by
              simp [st₁, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hsum]
          simp [st₁, hbk]
          omega
        have hst₁_eval_iff : ∀ σ, st.eval σ = true ↔
            st₁.eval σ = true ∧ u.eval σ = true ∧ v.eval σ = true := by
          intro σ
          rw [BucketState.eval_eq_true_iff, BucketState.eval_eq_true_iff]
          constructor
          · intro hall
            refine ⟨fun j z hz => ?_, hall k u hu_in, hall k v hv_in⟩
            by_cases hjk : j = k
            · rw [hjk] at hz
              simp only [st₁, Function.update_self] at hz
              exact hall k z (by rw [hbk]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
            · simp only [st₁, Function.update_of_ne hjk] at hz
              exact hall j z hz
          · rintro ⟨h1, hu_t, hv_t⟩ j z hz
            by_cases hjk : j = k
            · rw [hjk] at hz
              rw [hbk, List.mem_cons, List.mem_cons] at hz
              rcases hz with rfl | rfl | hz'
              · exact hu_t
              · exact hv_t
              · exact h1 k z (by simp [st₁, hz'])
            · exact h1 j z (by simp [st₁, Function.update_of_ne hjk, hz])
        dsimp only
        split_ifs with hw_ne hw0
        · -- `w` is non-terminal; placed in bucket `j₁ = bucketOrder (w.bvar ...)` with `j₁ ≥ k`
          set j₁ := bucketOrder (w.bvar bucketOrder hw_ne)
          have hge : k ≤ j₁ := by
            have hux : u.bvar bucketOrder hu_ne = bucketOrder.symm k := by
              apply bucketOrder.injective; rw [hu_bvar, Equiv.apply_symm_apply]
            have hvx : v.bvar bucketOrder hv_ne = bucketOrder.symm k := by
              apply bucketOrder.injective; rw [hv_bvar, Equiv.apply_symm_apply]
            have h := OBDD.bvar_and_ge (πᵥ := bddOrder) (π_b := bucketOrder)
              (x := bucketOrder.symm k) hu_ne hv_ne hux hvx hw_ne
            simpa [w, j₁] using h
          set st₂ := st₁.pushBucket j₁ w
          have hst₂_inv : st₂.Inv bddOrder bucketOrder k := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro j hj
              have hne_jk : j ≠ k := fun h => by subst h; exact lt_irrefl _ hj
              have hne_jj₁ : j ≠ j₁ := fun h => by
                subst h; have : (k : ℕ) ≤ (j₁ : ℕ) := hge; omega
              simp only [st₂, BucketState.pushBucket, Function.update_of_ne hne_jj₁, st₁,
                Function.update_of_ne hne_jk]
              exact hinv.empty_lt j hj
            · intro j z hz
              simp only [st₂, BucketState.pushBucket] at hz
              by_cases hjj₁ : j = j₁
              · rw [hjj₁] at hz ⊢
                simp only [Function.update_self, List.mem_cons] at hz
                rcases hz with rfl | hz'
                · exact ⟨hw_robdd, hw_ne, rfl⟩
                · by_cases hjk : j₁ = k
                  · rw [hjk] at hz' ⊢
                    simp only [st₁, Function.update_self] at hz'
                    exact hinv.bucket_mem k z
                      (by rw [hbk]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz'))
                  · simp only [st₁, Function.update_of_ne hjk] at hz'
                    exact hinv.bucket_mem j₁ z hz'
              · rw [Function.update_of_ne hjj₁] at hz
                by_cases hjk : j = k
                · rw [hjk] at hz ⊢
                  simp only [st₁, Function.update_self] at hz
                  exact hinv.bucket_mem k z
                    (by rw [hbk]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
                · simp only [st₁, Function.update_of_ne hjk] at hz
                  exact hinv.bucket_mem j z hz
            · intro j z hz
              simp only [st₂, BucketState.pushBucket] at hz ⊢
              by_cases hjj₁ : j = j₁
              · rw [hjj₁] at hz
                simp only [Function.update_self, List.mem_cons] at hz
                rcases hz with rfl | hz'
                · exact List.mem_cons_self
                · apply List.mem_cons_of_mem
                  by_cases hjk : j₁ = k
                  · rw [hjk] at hz'
                    simp only [st₁, Function.update_self] at hz'
                    exact hinv.bucket_subset_trace k z
                      (by rw [hbk]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz'))
                  · simp only [st₁, Function.update_of_ne hjk] at hz'
                    exact hinv.bucket_subset_trace j₁ z hz'
              · rw [Function.update_of_ne hjj₁] at hz
                apply List.mem_cons_of_mem
                by_cases hjk : j = k
                · rw [hjk] at hz
                  simp only [st₁, Function.update_self] at hz
                  exact hinv.bucket_subset_trace k z
                    (by rw [hbk]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
                · simp only [st₁, Function.update_of_ne hjk] at hz
                  exact hinv.bucket_subset_trace j z hz
            · intro z hz
              simp only [st₂, BucketState.pushBucket, List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact hw_robdd
              · exact hinv.trace_robdd z hz'
          have hst₂_len : (st₂.buckets k).length ≤ fuel := by
            rw [hbk, List.length_cons, List.length_cons] at hlen
            by_cases hjk : k = j₁
            · rw [hjk]
              simp only [st₂, BucketState.pushBucket, Function.update_self, List.length_cons,
                st₁]
              rw [← hjk, Function.update_self]
              omega
            · simp only [st₂, BucketState.pushBucket, Function.update_of_ne hjk, st₁,
                Function.update_self]
              omega
          have hst₂_eval : ∀ σ, st₂.eval σ = st.eval σ := by
            intro σ
            rw [Bool.eq_iff_iff, hst₁_eval_iff, BucketState.eval_eq_true_iff,
              BucketState.eval_eq_true_iff]
            constructor
            · intro hall
              have hw_t : w.eval σ = true := hall j₁ w (by simp [st₂, BucketState.pushBucket])
              rw [OBDD.eval_and, Bool.and_eq_true] at hw_t
              refine ⟨fun j z hz => ?_, hw_t.1, hw_t.2⟩
              by_cases hjj₁ : j = j₁
              · rw [hjj₁] at hz; exact hall j₁ z (by simp [st₂, BucketState.pushBucket, hz])
              · exact hall j z
                  (by simp [st₂, BucketState.pushBucket, Function.update_of_ne hjj₁, hz])
            · rintro ⟨h1, hu_t, hv_t⟩ j z hz
              simp only [st₂, BucketState.pushBucket] at hz
              by_cases hjj₁ : j = j₁
              · rw [hjj₁] at hz
                simp only [Function.update_self, List.mem_cons] at hz
                rcases hz with rfl | hz'
                · simp [w, hu_t, hv_t]
                · exact h1 j₁ z hz'
              · rw [Function.update_of_ne hjj₁] at hz
                exact h1 j z hz
          have hst₂_tot : st₂.totalBDDs = st₁.totalBDDs + 1 := by
            classical
            unfold BucketState.totalBDDs
            simp only [st₂, BucketState.pushBucket]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
            have hsum : ∑ j ∈ Finset.univ.erase j₁,
                (Function.update st₁.buckets j₁ (w :: st₁.buckets j₁) j).length =
                ∑ j ∈ Finset.univ.erase j₁, (st₁.buckets j).length :=
              Finset.sum_congr rfl fun j hj => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hsum, Function.update_self, List.length_cons]
            omega
          have hst₂_pot : st₂.totalBDDs + st₂.ops = st.totalBDDs + st.ops := by
            change st₂.totalBDDs + (st.ops + 1) = st.totalBDDs + st.ops
            omega
          have hrec := ih st₂ hst₂_inv hst₂_len
          cases hout : processBucketAux bddOrder bucketOrder k fuel st₂ with
          | unsat tr ops =>
            rw [hout] at hrec
            refine ⟨fun σ => ?_, by omega, hrec.2.2⟩
            rw [← hst₂_eval σ]
            exact hrec.1 σ
          | active st' =>
            rw [hout] at hrec
            obtain ⟨hinv', hwit', heval', hrec_wit', hpot'⟩ := hrec
            refine ⟨hinv', hwit', fun σ => ?_, fun σ hσ => ?_, by omega⟩
            · simpa [hst₂_eval] using heval' σ
            · rw [← hst₂_eval]; exact hrec_wit' σ hσ
        · -- `w = leaf0`: conjunction is unsatisfiable!
          refine ⟨fun σ => ?_, by omega, fun z hz => ?_⟩
          · apply Bool.eq_false_iff.mpr
            intro hst
            obtain ⟨_, hu_t, hv_t⟩ := (hst₁_eval_iff σ).mp hst
            have hw_f : w.eval σ = false := by simp [w, hw0]
            rw [OBDD.eval_and, hu_t, hv_t] at hw_f
            simp at hw_f
          · rcases List.mem_cons.mp hz with rfl | hz'
            · exact hw_robdd
            · exact hinv.trace_robdd z hz'
        · -- Impossible: `w` cannot be `leaf1` because `u` is non-terminal (`u ≠ leaf1`)
          exfalso
          have hu_ne1 : u ≠ OBDD.leaf1 := (OBDD.vars_nonempty_iff.mp hu_ne).2
          have hw_ne1 : w ≠ OBDD.leaf1 := OBDD.and_ne_leaf1 hu_robdd hu_ne1
          rcases OBDD.vars_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp hw_ne) with
            h0 | h1
          · exact hw0 h0
          · exact hw_ne1 h1

/-- Full inductive specification of `runBucketsUpTo` at every stage `stage ≤ m`. -/
theorem runBucketsUpTo_spec [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V) :
    ∀ stage : ℕ, stage ≤ m →
      match runBucketsUpTo bddOrder bucketOrder φ stage with
      | .unsat tr ops =>
        ¬ φ.Satisfiable ∧ ops ≤ φ.length + stage ∧ ∀ u ∈ tr, u.IsROBDD bddOrder
      | .active st =>
        st.Inv bddOrder bucketOrder stage ∧
        (∀ σ, st.eval σ = true →
          φ.eval (reconstructFrom bucketOrder stage st.witnesses σ) = true) ∧
        (∀ σ, (∃ τ, (∀ v, stage ≤ (bucketOrder v : ℕ) → τ v = σ v) ∧ φ.eval τ = true) →
          st.eval σ = true) ∧
        st.totalBDDs + st.ops ≤ φ.length + stage := by
  intro stage
  induction stage with
  | zero =>
    intro _
    simp only [runBucketsUpTo]
    have hinit := initBuckets_spec bddOrder bucketOrder φ
    have htr := initBuckets_trace_robdd bddOrder bucketOrder φ
    cases h : initBuckets bddOrder bucketOrder φ with
    | unsat tr ops =>
      rw [h] at hinit htr
      exact ⟨hinit.1, by omega, htr⟩
    | active st =>
      rw [h] at hinit
      obtain ⟨hinv, heval, htot, hops, _⟩ := hinit
      refine ⟨hinv, fun σ hσ => ?_, ?_, by omega⟩
      · simpa [reconstructFrom, heval σ] using hσ
      · rintro σ ⟨τ, hτ, hφ⟩
        have hEq : τ = σ := funext fun v => hτ v (Nat.zero_le _)
        subst hEq
        rwa [heval]
  | succ k ih =>
    intro hkm
    have hk : k < m := Nat.lt_of_succ_le hkm
    have ihk := ih (Nat.le_of_lt hk)
    simp only [runBucketsUpTo]
    cases hprev : runBucketsUpTo bddOrder bucketOrder φ k with
    | unsat tr ops =>
      rw [hprev] at ihk
      exact ⟨ihk.1, by omega, ihk.2.2⟩
    | active st =>
      rw [hprev] at ihk
      obtain ⟨hinv, hfwd, hbwd, hpot⟩ := ihk
      simp only [hk, ↓reduceDIte]
      have hproc := processBucketAux_spec bddOrder bucketOrder ⟨k, hk⟩
        (st.buckets ⟨k, hk⟩).length st hinv le_rfl
      change match processBucketAux bddOrder bucketOrder ⟨k, hk⟩ (st.buckets ⟨k, hk⟩).length st with
        | .unsat tr ops =>
          ¬ φ.Satisfiable ∧ ops ≤ φ.length + (k + 1) ∧ ∀ u ∈ tr, u.IsROBDD bddOrder
        | .active st' =>
          st'.Inv bddOrder bucketOrder (k + 1) ∧
          (∀ σ, st'.eval σ = true →
            φ.eval (reconstructFrom bucketOrder (k + 1) st'.witnesses σ) = true) ∧
          (∀ σ, (∃ τ, (∀ v, k + 1 ≤ (bucketOrder v : ℕ) → τ v = σ v) ∧ φ.eval τ = true) →
            st'.eval σ = true) ∧
          st'.totalBDDs + st'.ops ≤ φ.length + (k + 1)
      cases hout : processBucketAux bddOrder bucketOrder ⟨k, hk⟩ (st.buckets ⟨k, hk⟩).length st with
      | unsat tr ops =>
        rw [hout] at hproc
        refine ⟨?_, by omega, hproc.2.2⟩
        rintro ⟨τ, hτ⟩
        have ht : st.eval τ = true := hbwd τ ⟨τ, fun _ _ => rfl, hτ⟩
        exact Bool.false_ne_true ((hproc.1 τ).symm.trans ht)
      | active st' =>
        rw [hout] at hproc
        obtain ⟨hinv', hwit', heval', hrec_wit', hpot'⟩ := hproc
        refine ⟨hinv', ?_, ?_, by omega⟩
        · intro σ hσ
          simp only [reconstructFrom, hk, ↓reduceDIte]
          rw [reconstructFrom_congr bucketOrder k st'.witnesses st.witnesses _ hwit']
          exact hfwd _ (hrec_wit' σ hσ)
        · rintro σ ⟨τ, hτ, hφ⟩
          refine (heval' σ).mpr ⟨τ (bucketOrder.symm ⟨k, hk⟩), ?_⟩
          refine hbwd _ ⟨τ, fun v hv => ?_, hφ⟩
          by_cases hvk : v = bucketOrder.symm ⟨k, hk⟩
          · subst hvk; simp
          · rw [Function.update_of_ne hvk]
            have hne_k : (bucketOrder v : ℕ) ≠ k := by
              intro heq
              exact hvk (bucketOrder.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext heq))
            exact hτ v (by omega)

/-- **Exact stage-`k` semantic projection invariant**: when `runBucketsUpTo` is active at stage
`k ≤ m`, the remaining buckets evaluate to `true` on `σ` iff `σ` restricted to variables at
bucket indices `≥ k` extends to a satisfying assignment of `φ`. -/
theorem runBucketsUpTo_sem [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V)
    {k : ℕ} (hk : k ≤ m) {st : BucketState V m}
    (hact : runBucketsUpTo bddOrder bucketOrder φ k = .active st) (σ : V → Bool) :
    st.eval σ = true ↔
      ∃ τ : V → Bool, (∀ v, k ≤ (bucketOrder v : ℕ) → τ v = σ v) ∧ φ.eval τ = true := by
  have hspec := runBucketsUpTo_spec bddOrder bucketOrder φ k hk
  rw [hact] at hspec
  obtain ⟨_, hfwd, hbwd, _⟩ := hspec
  constructor
  · intro hσ
    exact ⟨reconstructFrom bucketOrder k st.witnesses σ,
      fun v hv => reconstructFrom_eq_of_ge bucketOrder k st.witnesses σ v hv, hfwd σ hσ⟩
  · exact hbwd σ

/-- **Soundness of UNSAT (`main.tex:268-269`)**: if BDD-based bucket elimination derives the
constant node `L₀`, then the input CNF formula `φ` is unsatisfiable. -/
theorem runBucketElim_unsat_sound [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V)
    (hunsat : (runBucketElim bddOrder bucketOrder φ).isSat = false) : ¬ φ.Satisfiable := by
  have hspec := runBucketsUpTo_spec bddOrder bucketOrder φ m le_rfl
  unfold runBucketElim at hunsat
  cases hout : runBucketsUpTo bddOrder bucketOrder φ m with
  | active st => simp [hout] at hunsat
  | unsat tr ops =>
    rw [hout] at hspec
    exact hspec.1

/-- **Completeness & inverse-bucket-order model reconstruction (`main.tex:278-281`)**: if
BDD-based bucket elimination completes all buckets without deriving `L₀`, then assigning
variables in inverse bucket order yields a satisfying assignment of `φ`. -/
theorem reconstructModel_satisfies [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V)
    {st : BucketState V m} (hsat : runBucketElim bddOrder bucketOrder φ = .active st) :
    φ.eval (reconstructModel bucketOrder st.witnesses) = true := by
  have hspec := runBucketsUpTo_spec bddOrder bucketOrder φ m le_rfl
  unfold runBucketElim at hsat
  rw [hsat] at hspec
  obtain ⟨hinv, hfwd, _, _⟩ := hspec
  apply hfwd (fun _ => false)
  rw [BucketState.eval_eq_true_iff]
  intro j u hu
  rw [hinv.empty_lt j j.isLt] at hu
  simp at hu

/-- **Soundness and completeness of BDD-based bucket elimination (`main.tex:268-281`)**:
bucket elimination completes without deriving `L₀` if and only if `φ` is satisfiable. -/
theorem runBucketElim_isSat_iff [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V) :
    (runBucketElim bddOrder bucketOrder φ).isSat = true ↔ φ.Satisfiable := by
  constructor
  · intro hsat
    cases hout : runBucketElim bddOrder bucketOrder φ with
    | unsat tr ops => simp [hout] at hsat
    | active st =>
      exact ⟨reconstructModel bucketOrder st.witnesses,
        reconstructModel_satisfies bddOrder bucketOrder φ hout⟩
  · intro hφ
    cases hout : runBucketElim bddOrder bucketOrder φ with
    | active st => rfl
    | unsat tr ops =>
      exact absurd hφ (runBucketElim_unsat_sound bddOrder bucketOrder φ (by simp [hout]))

/-- **Operation-count bound**: BDD-based bucket elimination performs at most `φ.length + m`
BDD conjunction and existential-quantification operations. -/
theorem runBucketElim_ops_le [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V) :
    (runBucketElim bddOrder bucketOrder φ).ops ≤ φ.length + m := by
  have hspec := runBucketsUpTo_spec bddOrder bucketOrder φ m le_rfl
  unfold runBucketElim
  cases hout : runBucketsUpTo bddOrder bucketOrder φ m with
  | unsat tr ops =>
    rw [hout] at hspec
    simpa using hspec.2.1
  | active st =>
    rw [hout] at hspec
    have hpot := hspec.2.2.2
    simp only [RunOutcome.ops_active]
    omega

/-- Every BDD recorded in the trace of `runBucketElim` is an ROBDD under `bddOrder`. -/
theorem runBucketElim_trace_robdd [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m) (φ : CNF V) :
    ∀ u ∈ (runBucketElim bddOrder bucketOrder φ).trace, u.IsROBDD bddOrder := by
  have hspec := runBucketsUpTo_spec bddOrder bucketOrder φ m le_rfl
  unfold runBucketElim
  cases hout : runBucketsUpTo bddOrder bucketOrder φ m with
  | unsat tr ops => rw [hout] at hspec; exact hspec.2.2
  | active st => rw [hout] at hspec; exact hspec.1.trace_robdd

/-! ### Worked bucket-skipping example (`main.tex:272-274`) -/

/-- **Section 2 bucket-skipping example (`main.tex:272-274`)**:
In bucket `B[x₁]` containing BDDs representing `x₁ ∨ x₂` and `¬x₁ ∨ x₂`, their conjunction is
the ROBDD for `x₂`, which no longer depends on `x₁` and has `BVar = x₂` (placed in `B[x₂]`). -/
theorem bucketSkip_example :
    let π : Fin 2 ≃ Fin 2 := Equiv.refl (Fin 2)
    let u₁ := OBDD.ofClause π [((0 : Fin 2), true), ((1 : Fin 2), true)]
    let u₂ := OBDD.ofClause π [((0 : Fin 2), false), ((1 : Fin 2), true)]
    let w := OBDD.and π u₁ u₂
    ∃ (h₁ : u₁.vars.Nonempty) (h₂ : u₂.vars.Nonempty) (hw : w.vars.Nonempty),
      u₁.bvar π h₁ = 0 ∧ u₂.bvar π h₂ = 0 ∧
      w = OBDD.ofLiteral ((1 : Fin 2), true) ∧ w.bvar π hw = 1 := by
  let π : Fin 2 ≃ Fin 2 := Equiv.refl (Fin 2)
  let u₁ := OBDD.ofClause π [((0 : Fin 2), true), ((1 : Fin 2), true)]
  let u₂ := OBDD.ofClause π [((0 : Fin 2), false), ((1 : Fin 2), true)]
  let w := OBDD.and π u₁ u₂
  have hu₁_robdd : u₁.IsROBDD π := OBDD.isROBDD_ofClause π _
  have hu₂_robdd : u₂.IsROBDD π := OBDD.isROBDD_ofClause π _
  have hw_robdd : w.IsROBDD π := OBDD.isROBDD_and hu₁_robdd hu₂_robdd
  have hw_eq : w = OBDD.ofLiteral ((1 : Fin 2), true) := by
    apply OBDD.eq_of_eval_eq hw_robdd (OBDD.isROBDD_ofLiteral π _)
    intro σ
    simp only [w, u₁, u₂, OBDD.eval_and, OBDD.eval_ofClause, OBDD.eval_ofLiteral,
      Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
    cases σ 0 <;> cases σ 1 <;> rfl
  have h0_u₁ : (0 : Fin 2) ∈ u₁.vars := by
    rw [OBDD.mem_vars_iff_depends hu₁_robdd]
    refine ⟨fun _ => false, ?_⟩
    simp [u₁]
  have h0_u₂ : (0 : Fin 2) ∈ u₂.vars := by
    rw [OBDD.mem_vars_iff_depends hu₂_robdd]
    refine ⟨fun _ => false, ?_⟩
    simp [u₂]
  have h1_w : (1 : Fin 2) ∈ w.vars := by
    rw [hw_eq, OBDD.vars_ofLiteral]
    simp
  refine ⟨⟨0, h0_u₁⟩, ⟨0, h0_u₂⟩, ⟨1, h1_w⟩, ?_, ?_, hw_eq, ?_⟩
  · exact (OBDD.bvar_spec π u₁ ⟨0, h0_u₁⟩ 0).mpr
      ⟨OBDD.mem_vars_iff_exists_node.mp h0_u₁, fun _ _ y _ => Fin.zero_le y⟩
  · exact (OBDD.bvar_spec π u₂ ⟨0, h0_u₂⟩ 0).mpr
      ⟨OBDD.mem_vars_iff_exists_node.mp h0_u₂, fun _ _ y _ => Fin.zero_le y⟩
  · refine (OBDD.bvar_spec π w ⟨1, h1_w⟩ 1).mpr
      ⟨OBDD.mem_vars_iff_exists_node.mp h1_w, fun z hz y hy => ?_⟩
    have hy_mem : y ∈ w.vars := OBDD.mem_vars_iff_exists_node.mpr ⟨z, hz, hy⟩
    rw [hw_eq, OBDD.vars_ofLiteral, Finset.mem_singleton] at hy_mem
    subst hy_mem
    exact le_rfl

/-! ### Deterministic stepping lemmas for structured bucket traces -/

/-- When every clause in `φ` produces a non-terminal ROBDD, `initBuckets` returns an active
state whose buckets contain the clause ROBDDs filtered by `BVar` (preserving clause order) and
whose trace is `φ.map (OBDD.ofClause bddOrder)`. -/
theorem initBuckets_of_all_nonempty [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m)
    (φ : CNF V) (h : ∀ c ∈ φ, (OBDD.ofClause bddOrder c).vars.Nonempty) :
    ∃ st : BucketState V m,
      initBuckets bddOrder bucketOrder φ = .active st ∧
      (∀ j : Fin m, st.buckets j = (φ.map (OBDD.ofClause bddOrder)).filter fun u =>
        decide (u.bvar? bucketOrder = some (bucketOrder.symm j))) ∧
      st.trace = φ.map (OBDD.ofClause bddOrder) := by
  induction φ with
  | nil =>
    exact ⟨BucketState.empty, rfl, fun _ => rfl, rfl⟩
  | cons c cs ih =>
    obtain ⟨st, hst, hbuckets, htrace⟩ := ih
      (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    have hc_ne : (OBDD.ofClause bddOrder c).vars.Nonempty := h c List.mem_cons_self
    set u := OBDD.ofClause bddOrder c
    set j₀ := bucketOrder (u.bvar bucketOrder hc_ne)
    refine ⟨st.pushBucket j₀ u, ?_, ?_, ?_⟩
    · change insertClause bddOrder bucketOrder c (initBuckets bddOrder bucketOrder cs) = _
      rw [hst]
      simp only [insertClause, u, j₀, hc_ne, ↓reduceDIte]
    · intro j
      have hbvar_eq : u.bvar? bucketOrder = some (bucketOrder.symm j₀) := by
        rw [OBDD.bvar?_of_nonempty bucketOrder hc_ne]
        congr 1
        exact (bucketOrder.symm_apply_apply _).symm
      simp only [BucketState.pushBucket, List.map_cons, List.filter_cons]
      rw [hbvar_eq]
      by_cases hjj : j = j₀
      · subst hjj
        simp only [Function.update_self, decide_true, ↓reduceIte, hbuckets, u]
      · have hne_symm : bucketOrder.symm j₀ ≠ bucketOrder.symm j :=
          fun heq => hjj (bucketOrder.symm.injective heq).symm
        simp only [Function.update_of_ne hjj, Option.some.injEq, hne_symm, decide_false,
          Bool.false_eq_true, ↓reduceIte, hbuckets]
    · simp [BucketState.pushBucket, htrace, u]

private theorem processBucketAux_fold_stay [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m)
    (k : Fin m) :
    ∀ (rest : List (OBDD V)) (u₀ : OBDD V) (st : BucketState V m),
      st.buckets k = u₀ :: rest →
      (∀ r, 1 ≤ r → r ≤ rest.length →
        let acc := (rest.take r).foldl (OBDD.and bddOrder) u₀
        ∃ h : acc.vars.Nonempty, bucketOrder (acc.bvar bucketOrder h) = k) →
      let finalAcc := rest.foldl (OBDD.and bddOrder) u₀
      let v := OBDD.existsVar bddOrder (bucketOrder.symm k) finalAcc
      (hv : v.vars.Nonempty) →
      let j₁ := bucketOrder (v.bvar bucketOrder hv)
      j₁ ≠ k →
      ∃ st' : BucketState V m,
        processBucketAux bddOrder bucketOrder k (rest.length + 1) st = .active st' ∧
        st'.buckets k = [] ∧
        st'.buckets j₁ = v :: st.buckets j₁ ∧
        (∀ j, j ≠ k → j ≠ j₁ → st'.buckets j = st.buckets j) ∧
        v ∈ st'.trace ∧
        (∀ w ∈ st'.trace, w ∈ st.trace ∨ w = v ∨
          ∃ r, 1 ≤ r ∧ r ≤ rest.length ∧ w = (rest.take r).foldl (OBDD.and bddOrder) u₀)
  | [], u₀, st, hbk, _, hv, hj₁ => by
    simp only [List.length_nil, List.foldl_nil] at hv hj₁ ⊢
    let v := OBDD.existsVar bddOrder (bucketOrder.symm k) u₀
    let j₁ := bucketOrder (v.bvar bucketOrder hv)
    let st₁ : BucketState V m :=
      { st with
        buckets := Function.update st.buckets k []
        witnesses := Function.update st.witnesses k (some u₀)
        ops := st.ops + 1 }
    refine ⟨st₁.pushBucket j₁ v, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [processBucketAux, hbk]
      simp only [hv, ↓reduceDIte, st₁, v, j₁]
    · change Function.update (Function.update st.buckets k []) j₁ _ k = []
      rw [Function.update_of_ne hj₁.symm, Function.update_self]
    · change Function.update (Function.update st.buckets k []) j₁
        (v :: Function.update st.buckets k [] j₁) j₁ = v :: st.buckets j₁
      rw [Function.update_self, Function.update_of_ne hj₁]
    · intro j hjk hjj₁
      change Function.update (Function.update st.buckets k []) j₁ _ j = st.buckets j
      rw [Function.update_of_ne hjj₁, Function.update_of_ne hjk]
    · exact List.mem_cons_self
    · intro w hw
      simp only [BucketState.pushBucket, st₁, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hw'
  | c :: cs, u₀, st, hbk, hstay, hv, hj₁ => by
    let w₁ := OBDD.and bddOrder u₀ c
    have hw₁_stay : ∃ h : w₁.vars.Nonempty, bucketOrder (w₁.bvar bucketOrder h) = k :=
      hstay 1 le_rfl (by simp)
    obtain ⟨hw₁_ne, hw₁_bvar⟩ := hw₁_stay
    let st₁ : BucketState V m :=
      { st with
        buckets := Function.update st.buckets k cs
        ops := st.ops + 1 }
    let st₂ : BucketState V m := st₁.pushBucket k w₁
    have hst₂_bk : st₂.buckets k = w₁ :: cs := by
      simp [st₂, BucketState.pushBucket, st₁]
    have hstay_cs : ∀ r, 1 ≤ r → r ≤ cs.length →
        let acc := (cs.take r).foldl (OBDD.and bddOrder) w₁
        ∃ h : acc.vars.Nonempty, bucketOrder (acc.bvar bucketOrder h) = k := by
      intro r hr1 hr2
      have h := hstay (r + 1) (by omega) (by simp; omega)
      simpa [List.take_succ_cons, List.foldl_cons, w₁] using h
    obtain ⟨st', hproc', hbk', hbj₁', hboth', hv_tr', htr'⟩ :=
      processBucketAux_fold_stay bddOrder bucketOrder k cs w₁ st₂ hst₂_bk hstay_cs hv hj₁
    refine ⟨st', ?_, hbk', ?_, ?_, hv_tr', ?_⟩
    · rw [List.length_cons, processBucketAux, hbk]
      simp only [w₁, hw₁_ne, ↓reduceDIte, hw₁_bvar]
      exact hproc'
    · refine hbj₁'.trans ?_
      have hj₁' : bucketOrder (OBDD.bvar bucketOrder
          (OBDD.existsVar bddOrder (bucketOrder.symm k)
            (List.foldl (OBDD.and bddOrder) w₁ cs)) hv) ≠ k := hj₁
      change _ :: Function.update (Function.update st.buckets k cs) k _ _ = _
      rw [Function.update_of_ne hj₁', Function.update_of_ne hj₁']
      rfl
    · intro j hjk hjj₁
      rw [hboth' j hjk hjj₁]
      simp [st₂, BucketState.pushBucket, Function.update_of_ne hjk, st₁]
    · intro w hw
      rcases htr' w hw with h1 | h2 | ⟨r, hr1, hr2, rfl⟩
      · simp only [st₂, BucketState.pushBucket, st₁, List.mem_cons] at h1
        rcases h1 with rfl | h1'
        · exact Or.inr (Or.inr ⟨1, le_rfl, by simp, rfl⟩)
        · exact Or.inl h1'
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨r + 1, by omega, by simp; omega, rfl⟩)

/-- Deterministic stepping lemma for `processBucket` when every prefix conjunction in bucket `k`
retains `BVar = π_b⁻¹(k)` and the final existential quantification `v` is non-terminal. -/
theorem processBucket_fold_stay [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m)
    (k : Fin m) {u₀ : OBDD V} {rest : List (OBDD V)} {st : BucketState V m}
    (hbk : st.buckets k = u₀ :: rest)
    (hstay : ∀ r, 1 ≤ r → r ≤ rest.length →
      let acc := (rest.take r).foldl (OBDD.and bddOrder) u₀
      ∃ h : acc.vars.Nonempty, bucketOrder (acc.bvar bucketOrder h) = k)
    (hv : (OBDD.existsVar bddOrder (bucketOrder.symm k)
      (rest.foldl (OBDD.and bddOrder) u₀)).vars.Nonempty)
    (hj₁ : bucketOrder ((OBDD.existsVar bddOrder (bucketOrder.symm k)
      (rest.foldl (OBDD.and bddOrder) u₀)).bvar bucketOrder hv) ≠ k) :
    let v := OBDD.existsVar bddOrder (bucketOrder.symm k) (rest.foldl (OBDD.and bddOrder) u₀)
    let j₁ := bucketOrder (v.bvar bucketOrder hv)
    ∃ st' : BucketState V m,
      processBucket bddOrder bucketOrder k st = .active st' ∧
      st'.buckets k = [] ∧
      st'.buckets j₁ = v :: st.buckets j₁ ∧
      (∀ j, j ≠ k → j ≠ j₁ → st'.buckets j = st.buckets j) ∧
      v ∈ st'.trace ∧
      (∀ w ∈ st'.trace, w ∈ st.trace ∨ w = v ∨
        ∃ r, 1 ≤ r ∧ r ≤ rest.length ∧ w = (rest.take r).foldl (OBDD.and bddOrder) u₀) := by
  unfold processBucket
  rw [hbk, List.length_cons]
  exact processBucketAux_fold_stay bddOrder bucketOrder k rest u₀ st hbk hstay hv hj₁

/-- Deterministic stepping lemma when bucket `k` contains two contradictory ROBDDs `[u, v]`
whose conjunction is `L₀`. -/
theorem processBucket_pair_unsat [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m)
    (k : Fin m) {u v : OBDD V} {st : BucketState V m}
    (hbk : st.buckets k = [u, v]) (h0 : OBDD.and bddOrder u v = OBDD.leaf0) :
    processBucket bddOrder bucketOrder k st = .unsat (OBDD.leaf0 :: st.trace) (st.ops + 1) := by
  unfold processBucket
  rw [hbk, List.length_cons, List.length_singleton, processBucketAux, hbk]
  simp [h0]

/-- Deterministic stepping lemma when bucket `k` contains `[u, v]` whose conjunction `w = u ∧ v`
is non-terminal with `BVar(w)` in a strictly different bucket `j₁ ≠ k` (skipping bucket `k`). -/
theorem processBucket_pair_skip [DecidableEq V] (bddOrder bucketOrder : V ≃ Fin m)
    (k : Fin m) {u v : OBDD V} {st : BucketState V m}
    (hbk : st.buckets k = [u, v])
    (hw : (OBDD.and bddOrder u v).vars.Nonempty)
    (hj₁ : bucketOrder ((OBDD.and bddOrder u v).bvar bucketOrder hw) ≠ k) :
    let w := OBDD.and bddOrder u v
    let j₁ := bucketOrder (w.bvar bucketOrder hw)
    ∃ st' : BucketState V m,
      processBucket bddOrder bucketOrder k st = .active st' ∧
      st'.buckets k = [] ∧
      st'.buckets j₁ = w :: st.buckets j₁ ∧
      (∀ j, j ≠ k → j ≠ j₁ → st'.buckets j = st.buckets j) ∧
      st'.trace = w :: st.trace := by
  let w := OBDD.and bddOrder u v
  let j₁ := bucketOrder (w.bvar bucketOrder hw)
  let st₁ : BucketState V m :=
    { st with buckets := Function.update st.buckets k [], ops := st.ops + 1 }
  let st₂ := st₁.pushBucket j₁ w
  have hbk₂ : st₂.buckets k = [] := by
    change Function.update (Function.update st.buckets k []) j₁ _ k = []
    rw [Function.update_of_ne hj₁.symm, Function.update_self]
  refine ⟨st₂, ?_, hbk₂, ?_, ?_, rfl⟩
  · unfold processBucket
    rw [hbk, List.length_cons, List.length_singleton, processBucketAux, hbk]
    simp only [hw, ↓reduceDIte]
    change processBucketAux bddOrder bucketOrder k 1 st₂ = .active st₂
    rw [processBucketAux, hbk₂]
  · change Function.update (Function.update st.buckets k []) j₁
      (w :: Function.update st.buckets k [] j₁) j₁ = w :: st.buckets j₁
    rw [Function.update_self, Function.update_of_ne hj₁]
  · intro j hjk hjj₁
    change Function.update (Function.update st.buckets k []) j₁ _ j = st.buckets j
    rw [Function.update_of_ne hjj₁, Function.update_of_ne hjk]

end Papers.arxiv_2306_10337
