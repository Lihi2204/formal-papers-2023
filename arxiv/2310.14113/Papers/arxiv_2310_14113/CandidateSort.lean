module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Vitercik, Manolis Zampetakis, David
   Zhang, "Sorting from Crowdsourced Comparisons using Expert Verifications", arXiv:2310.14113,
   https://arxiv.org/abs/2310.14113. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2310_14113.Defs

import Mathlib.Tactic.Linarith

/-!
# The `CandidateSort` Algorithm (Literal and Repaired Guarded Variants)

Executable, oracle-based formalization of `CandidateSort` (Algorithm 1, `alg:candidatesort`,
`main.tex:244-274`) and `subroutine` (Algorithm 2, `alg:subroutine`, `main.tex:275-283`),
together with the appearance counters (`main.tex:338-340`) and verification accounting.

## Main definitions

* `Papers.arxiv_2310_14113.Process`: ascending (`asc`) or descending (`desc`) sorting process.
* `Papers.arxiv_2310_14113.StepPolicy`: selects either the literal Algorithm 1 control flow
  (`StepPolicy.literal`, with the prose-clarified $\max(\cdot, 0)$ thresholds, descending order
  index $n - r_D + 1$, and cross-heap discard from `main.tex:288-317`) or the repaired
  threshold-guarded control flow (`StepPolicy.guarded`, which avoids entering a zero-threshold
  round while the opposite process still has a positive threshold).
* `Papers.arxiv_2310_14113.SortState`: complete execution state including heaps $C_A, C_D$,
  unsorted set $U$, round counters, output array $\tau$, per-vertex appearances
  $\mathrm{app}_A, \mathrm{app}_D$, per-round heap sizes, and exact verification count.
* `Papers.arxiv_2310_14113.candidateSort`: runs `CandidateSort` using ONLY the input graph
  `G` and pairwise queries to the expert comparison oracle `cmp : Fin n → Fin n → Bool`.
* `Papers.arxiv_2310_14113.totalAppearances`, `vertexAppearances`, `logHeapSum`:
  appearance counts $\mathrm{app}(x)$, $\mathrm{app}(G)$, and $\sum_t \log c_t$.

## Main results

* `Papers.arxiv_2310_14113.selectMin_spec` and `selectMax_spec`: exact correctness and
  comparison count of oracle-based extremum selection.
* `Papers.arxiv_2310_14113.candidateSort_totalAppearances_eq_sum_roundSizes` and
  `candidateSort_verifications_eq_sub`: exact algebraic identities relating total appearances,
  per-round heap sizes, and verification oracle queries.
-/

public section

namespace Papers.arxiv_2310_14113

/-- Which of the two simultaneous sorting processes is active: ascending (`A`) or descending (`D`)
(`main.tex:253,290-305`). -/
inductive Process : Type
  | asc
  | desc
  deriving DecidableEq, Repr

/-- Opposite process $\rho^{\mathrm{op}}$ (`main.tex:260`). -/
@[expose] def Process.opp : Process → Process
  | .asc => .desc
  | .desc => .asc

/-- Opposite of `.asc` is `.desc`. -/
@[simp]
theorem Process.opp_asc : Process.asc.opp = .desc := by
  rfl

/-- Opposite of `.desc` is `.asc`. -/
@[simp]
theorem Process.opp_desc : Process.desc.opp = .asc := by
  rfl

/-- Involutive property of `Process.opp`. -/
@[simp]
theorem Process.opp_opp (p : Process) : p.opp.opp = p := by
  cases p <;> rfl

/-- Control-flow policy for choosing which process executes when neither process has a singleton
candidate pool (`|S_ρ| + |C_ρ| ≠ 1`):
* `literal`: Algorithm 1 (`main.tex:257-270`) as written — runs the current process `ρ` and
  swaps to `ρ.opp`.
* `guarded`: repaired Algorithm 1 — if one process has threshold `0` and the other has positive
  threshold, runs the positive-threshold process instead of dumping all remaining elements into a
  zero-threshold heap. -/
inductive StepPolicy : Type
  | literal
  | guarded
  deriving DecidableEq, Repr

/-- Oracle-based minimum selection on a nonempty list `x :: xs`. Calls `cmp y cur` once per
element of `xs`, returning `(minElem, xs.length)`. -/
def selectMin {n : ℕ} (cmp : Fin n → Fin n → Bool) : Fin n → List (Fin n) → Fin n × ℕ
  | cur, [] => (cur, 0)
  | cur, y :: ys =>
    let next := if cmp y cur then y else cur
    let res := selectMin cmp next ys
    (res.1, res.2 + 1)

/-- Oracle-based maximum selection on a nonempty list `x :: xs`. Calls `cmp cur y` once per
element of `xs`, returning `(maxElem, xs.length)`. -/
def selectMax {n : ℕ} (cmp : Fin n → Fin n → Bool) : Fin n → List (Fin n) → Fin n × ℕ
  | cur, [] => (cur, 0)
  | cur, y :: ys =>
    let next := if cmp cur y then y else cur
    let res := selectMax cmp next ys
    (res.1, res.2 + 1)

/-- Exact number of oracle calls made by `selectMin`. -/
@[simp]
theorem selectMin_snd {n : ℕ} (cmp : Fin n → Fin n → Bool) (x : Fin n) (xs : List (Fin n)) :
    (selectMin cmp x xs).2 = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp [selectMin, ih]

/-- Exact number of oracle calls made by `selectMax`. -/
@[simp]
theorem selectMax_snd {n : ℕ} (cmp : Fin n → Fin n → Bool) (x : Fin n) (xs : List (Fin n)) :
    (selectMax cmp x xs).2 = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp [selectMax, ih]

/-- The element returned by `selectMin` belongs to `x :: xs`. -/
theorem selectMin_fst_mem {n : ℕ} (cmp : Fin n → Fin n → Bool) (x : Fin n) (xs : List (Fin n)) :
    (selectMin cmp x xs).1 ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp [selectMin]
  | cons y ys ih =>
    simp only [selectMin]
    split_ifs
    · exact List.mem_cons_of_mem x (ih y)
    · rcases List.mem_cons.1 (ih x) with heq | hmem
      · rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (List.mem_cons_of_mem y hmem)

/-- The element returned by `selectMax` belongs to `x :: xs`. -/
theorem selectMax_fst_mem {n : ℕ} (cmp : Fin n → Fin n → Bool) (x : Fin n) (xs : List (Fin n)) :
    (selectMax cmp x xs).1 ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp [selectMax]
  | cons y ys ih =>
    simp only [selectMax]
    split_ifs
    · exact List.mem_cons_of_mem x (ih y)
    · rcases List.mem_cons.1 (ih x) with heq | hmem
      · rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (List.mem_cons_of_mem y hmem)

/-- When `cmp` is the exact ground-truth comparison oracle for `ℓ`, `selectMin` returns the
minimum element of `x :: xs` under `ℓ`. -/
theorem selectMin_spec {n : ℕ} {ℓ : Fin n → ℝ} {cmp : Fin n → Fin n → Bool}
    (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b)) (x : Fin n) (xs : List (Fin n)) :
    ∀ y ∈ x :: xs, ℓ (selectMin cmp x xs).1 ≤ ℓ y := by
  induction xs generalizing x with
  | nil =>
    intro y hy
    simp only [List.mem_singleton] at hy
    subst hy
    simp [selectMin]
  | cons z zs ih =>
    intro y hy
    simp only [selectMin]
    split_ifs with hcz
    · have hlt : ℓ z < ℓ x := by simpa [hcmp] using hcz
      rcases List.mem_cons.1 hy with rfl | hmem
      · exact le_trans (ih z z List.mem_cons_self) (le_of_lt hlt)
      · exact ih z y hmem
    · have hge : ℓ x ≤ ℓ z := by
        have hnot : ¬(ℓ z < ℓ x) := by simpa [hcmp] using hcz
        linarith
      rcases List.mem_cons.1 hy with rfl | hmem
      · exact ih y y List.mem_cons_self
      · rcases List.mem_cons.1 hmem with rfl | hmem'
        · exact le_trans (ih x x List.mem_cons_self) hge
        · exact ih x y (List.mem_cons_of_mem x hmem')

/-- When `cmp` is the exact ground-truth comparison oracle for `ℓ`, `selectMax` returns the
maximum element of `x :: xs` under `ℓ`. -/
theorem selectMax_spec {n : ℕ} {ℓ : Fin n → ℝ} {cmp : Fin n → Fin n → Bool}
    (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b)) (x : Fin n) (xs : List (Fin n)) :
    ∀ y ∈ x :: xs, ℓ y ≤ ℓ (selectMax cmp x xs).1 := by
  induction xs generalizing x with
  | nil =>
    intro y hy
    simp only [List.mem_singleton] at hy
    subst hy
    simp [selectMax]
  | cons z zs ih =>
    intro y hy
    simp only [selectMax]
    split_ifs with hcz
    · have hlt : ℓ x < ℓ z := by simpa [hcmp] using hcz
      rcases List.mem_cons.1 hy with rfl | hmem
      · exact le_trans (le_of_lt hlt) (ih z z List.mem_cons_self)
      · exact ih z y hmem
    · have hge : ℓ z ≤ ℓ x := by
        have hnot : ¬(ℓ x < ℓ z) := by simpa [hcmp] using hcz
        linarith
      rcases List.mem_cons.1 hy with rfl | hmem
      · exact ih y y List.mem_cons_self
      · rcases List.mem_cons.1 hmem with rfl | hmem'
        · exact le_trans hge (ih x x List.mem_cons_self)
        · exact ih x y (List.mem_cons_of_mem x hmem')

/-- Ascending degree threshold $\max\{n - r_A - \nu_+, 0\}$ where $r_A = \mathrm{sortedAsc} + 1$
(`main.tex:288,296`). -/
def ascThreshold (n νPlus sortedAsc : ℕ) : ℕ :=
  n - (sortedAsc + 1) - νPlus

/-- Descending degree threshold $\max\{(n - r_D + 1) - 1 - \nu_-, 0\} =
\max\{n - r_D - \nu_-, 0\}$ where $r_D = \mathrm{sortedDesc} + 1$ (`main.tex:288,303,332`). -/
def descThreshold (n νMinus sortedDesc : ℕ) : ℕ :=
  n - (sortedDesc + 1) - νMinus

/-- Execution state of `CandidateSort` on `Fin n`. -/
structure SortState (n : ℕ) : Type where
  /-- Currently unsorted elements $U$. -/
  unsorted : Finset (Fin n)
  /-- Ascending candidate heap $C_A$. -/
  candAsc : Finset (Fin n)
  /-- Descending candidate heap $C_D$. -/
  candDesc : Finset (Fin n)
  /-- Number of elements already determined by the ascending process
  ($r_A = \mathrm{sortedAsc} + 1$). -/
  sortedAsc : ℕ
  /-- Number of elements already determined by the descending process
  ($r_D = \mathrm{sortedDesc} + 1$). -/
  sortedDesc : ℕ
  /-- Currently active process $\rho \in \{A, D\}$. -/
  proc : Process
  /-- Partially filled output ordering $\tau$. -/
  output : Fin n → Option (Fin n)
  /-- Number of ascending rounds in which each vertex appeared in the candidate heap ($\app_A$). -/
  appAsc : Fin n → ℕ
  /-- Number of descending rounds in which each vertex appeared in the candidate heap ($\app_D$). -/
  appDesc : Fin n → ℕ
  /-- Candidate heap sizes $c_t = |C_\rho \cup S_\rho|$ recorded in each executed round. -/
  roundSizes : List ℕ
  /-- Exact number of pairwise expert verification calls made so far. -/
  verifications : ℕ
  /-- Universal comparison lower bound for any comparison-based heap implementation in Algorithm 2:
  whenever a round has $|C_\rho \cup S_\rho| > 1$, inserting $|S_\rho|$ new elements into $C_\rho$
  and popping an extremum requires at least $|S_\rho| - \mathbf{1}_{C_\rho = \emptyset}$
  comparisons. -/
  minHeapInsertVerifs : ℕ

/-- Initial state of `CandidateSort` (`main.tex:248-253`). -/
def initSortState (n : ℕ) : SortState n where
  unsorted := Finset.univ
  candAsc := ∅
  candDesc := ∅
  sortedAsc := 0
  sortedDesc := 0
  proc := .asc
  output := fun _ ↦ none
  appAsc := fun _ ↦ 0
  appDesc := fun _ ↦ 0
  roundSizes := []
  verifications := 0
  minHeapInsertVerifs := 0

/-- Newly eligible unsorted elements $S_A$ for the ascending process (`main.tex:255,296`). -/
def newAscCandidates {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (νPlus : ℕ)
    (st : SortState n) : Finset (Fin n) :=
  (st.unsorted \ st.candAsc).filter fun x ↦ ascThreshold n νPlus st.sortedAsc ≤ simpleInDeg G x

/-- Newly eligible unsorted elements $S_D$ for the descending process (`main.tex:256,303`). -/
def newDescCandidates {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (νMinus : ℕ)
    (st : SortState n) : Finset (Fin n) :=
  (st.unsorted \ st.candDesc).filter fun x ↦ descThreshold n νMinus st.sortedDesc ≤ simpleOutDeg G x

/-- Execute one round of `subroutine` (Algorithm 2, `main.tex:275-283`) for process `p`, setting
the next active process to `nextProc`. -/
def runSubroutine {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (p nextProc : Process)
    (st : SortState n) : SortState n :=
  match p with
  | .asc =>
    let S := newAscCandidates G νPlus st
    let pool := st.candAsc ∪ S
    match pool.sort (· ≤ ·) with
    | [] => { st with proc := nextProc }
    | x :: xs =>
      let res := selectMin cmp x xs
      let chosen := res.1
      let cost := res.2
      let lbInc := if pool.card > 1 then
        S.card - (if st.candAsc.card = 0 then 1 else 0) else 0
      { unsorted := st.unsorted.erase chosen
        candAsc := pool.erase chosen
        candDesc := st.candDesc.erase chosen
        sortedAsc := st.sortedAsc + 1
        sortedDesc := st.sortedDesc
        proc := nextProc
        output := fun idx ↦ if idx.val = st.sortedAsc then some chosen else st.output idx
        appAsc := fun y ↦ st.appAsc y + if y ∈ pool then 1 else 0
        appDesc := st.appDesc
        roundSizes := pool.card :: st.roundSizes
        verifications := st.verifications + cost
        minHeapInsertVerifs := st.minHeapInsertVerifs + lbInc }
  | .desc =>
    let S := newDescCandidates G νMinus st
    let pool := st.candDesc ∪ S
    match pool.sort (· ≤ ·) with
    | [] => { st with proc := nextProc }
    | x :: xs =>
      let res := selectMax cmp x xs
      let chosen := res.1
      let cost := res.2
      let lbInc := if pool.card > 1 then
        S.card - (if st.candDesc.card = 0 then 1 else 0) else 0
      { unsorted := st.unsorted.erase chosen
        candAsc := st.candAsc.erase chosen
        candDesc := pool.erase chosen
        sortedAsc := st.sortedAsc
        sortedDesc := st.sortedDesc + 1
        proc := nextProc
        output := fun idx ↦
          if idx.val = n - 1 - st.sortedDesc then some chosen else st.output idx
        appAsc := st.appAsc
        appDesc := fun y ↦ st.appDesc y + if y ∈ pool then 1 else 0
        roundSizes := pool.card :: st.roundSizes
        verifications := st.verifications + cost
        minHeapInsertVerifs := st.minHeapInsertVerifs + lbInc }

/-- Choose `(activeProc, nextProc)` for one iteration of the `while` loop in Algorithm 1
(`main.tex:254-271`) under policy `policy`. -/
def chooseProcess {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (νPlus νMinus : ℕ) (policy : StepPolicy) (st : SortState n) : Process × Process :=
  let szA := st.candAsc.card + (newAscCandidates G νPlus st).card
  let szD := st.candDesc.card + (newDescCandidates G νMinus st).card
  let szCur := match st.proc with | .asc => szA | .desc => szD
  let szOpp := match st.proc with | .asc => szD | .desc => szA
  if szCur = 1 then
    (st.proc, st.proc)
  else if szOpp = 1 then
    (st.proc.opp, st.proc.opp)
  else
    match policy with
    | .literal => (st.proc, st.proc.opp)
    | .guarded =>
      let thA := ascThreshold n νPlus st.sortedAsc
      let thD := descThreshold n νMinus st.sortedDesc
      if thA > 0 ∧ thD = 0 then (.asc, .asc)
      else if thD > 0 ∧ thA = 0 then (.desc, .desc)
      else (st.proc, st.proc.opp)

/-- One iteration of the main `while` loop of `CandidateSort`. -/
def candidateSortStep {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (policy : StepPolicy)
    (st : SortState n) : SortState n :=
  if st.unsorted = ∅ then st
  else
    let choice := chooseProcess G νPlus νMinus policy st
    runSubroutine G cmp νPlus νMinus choice.1 choice.2 st

/-- Run `k` steps of `CandidateSort` starting from `initSortState n`. -/
def candidateSortSteps {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (policy : StepPolicy) :
    ℕ → SortState n
  | 0 => initSortState n
  | k + 1 => candidateSortStep G cmp νPlus νMinus policy
      (candidateSortSteps G cmp νPlus νMinus policy k)

/-- Final state of `CandidateSort` after `n` rounds (`main.tex:244-274`). -/
def candidateSortState {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (policy : StepPolicy) : SortState n :=
  candidateSortSteps G cmp νPlus νMinus policy n

/-- The output ordering $\tau : \mathrm{Fin}\, n \to \mathrm{Fin}\, n$ returned by
`CandidateSort` (defaulting to `i` only if an output slot were unset, which never occurs on valid
inputs by Theorem 3.1). -/
def candidateSortOutput {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (policy : StepPolicy) (i : Fin n) : Fin n :=
  ((candidateSortState G cmp νPlus νMinus policy).output i).getD i

/-- Total appearances $\mathrm{app}(x) = \mathrm{app}_A(x) + \mathrm{app}_D(x)$ of vertex `x`
(Section 3.1, Definition 3.2, `main.tex:338-340`). -/
def vertexAppearances {n : ℕ} (st : SortState n) (x : Fin n) : ℕ :=
  st.appAsc x + st.appDesc x

/-- Total appearances $\mathrm{app}(G) = \sum_{x \in V} \mathrm{app}(x)$
(Section 3.1, Definition 3.2, `main.tex:338-340`). -/
def totalAppearances {n : ℕ} (st : SortState n) : ℕ :=
  ∑ x : Fin n, vertexAppearances st x

/-- Sum of logarithms of per-round candidate heap sizes $\sum_t \log c_t$, corresponding to the
log-heap-size expression in `main.tex:395`. -/
noncomputable def logHeapSum {n : ℕ} (st : SortState n) : ℝ :=
  (st.roundSizes.map fun c : ℕ ↦ Real.log (c : ℝ)).sum

/-- Equation lemma for `candidateSortSteps` at 0. -/
@[simp]
theorem candidateSortSteps_zero {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (policy : StepPolicy) :
    candidateSortSteps G cmp νPlus νMinus policy 0 = initSortState n := by
  rfl

/-- Equation lemma for `candidateSortSteps` at `k + 1`. -/
@[simp]
theorem candidateSortSteps_succ {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (policy : StepPolicy) (k : ℕ) :
    candidateSortSteps G cmp νPlus νMinus policy (k + 1) =
      candidateSortStep G cmp νPlus νMinus policy
        (candidateSortSteps G cmp νPlus νMinus policy k) := by
  rfl

/-- `candidateSortState` equals `n` iterations of `candidateSortStep`. -/
theorem candidateSortState_eq {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (policy : StepPolicy) :
    candidateSortState G cmp νPlus νMinus policy =
      candidateSortSteps G cmp νPlus νMinus policy n := by
  rfl

/-- Output extraction equation for `candidateSortOutput`. -/
theorem candidateSortOutput_eq {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (policy : StepPolicy) (i : Fin n) :
    candidateSortOutput G cmp νPlus νMinus policy i =
      ((candidateSortState G cmp νPlus νMinus policy).output i).getD i := by
  rfl

/-- Initial `unsorted` set is `Finset.univ`. -/
@[simp] theorem initSortState_unsorted (n : ℕ) : (initSortState n).unsorted = Finset.univ := by rfl
/-- Initial `candAsc` heap is empty. -/
@[simp] theorem initSortState_candAsc (n : ℕ) : (initSortState n).candAsc = ∅ := by rfl
/-- Initial `candDesc` heap is empty. -/
@[simp] theorem initSortState_candDesc (n : ℕ) : (initSortState n).candDesc = ∅ := by rfl
/-- Initial `sortedAsc` count is 0. -/
@[simp] theorem initSortState_sortedAsc (n : ℕ) : (initSortState n).sortedAsc = 0 := by rfl
/-- Initial `sortedDesc` count is 0. -/
@[simp] theorem initSortState_sortedDesc (n : ℕ) : (initSortState n).sortedDesc = 0 := by rfl
/-- Initial active process is `.asc`. -/
@[simp] theorem initSortState_proc (n : ℕ) : (initSortState n).proc = .asc := by rfl
/-- Initial `output` map is everywhere `none`. -/
@[simp] theorem initSortState_output (n : ℕ) (i : Fin n) : (initSortState n).output i = none := by
  rfl
/-- Initial `appAsc` count is 0. -/
@[simp] theorem initSortState_appAsc (n : ℕ) (x : Fin n) :
    (initSortState n).appAsc x = 0 := by rfl
/-- Initial `appDesc` count is 0. -/
@[simp] theorem initSortState_appDesc (n : ℕ) (x : Fin n) :
    (initSortState n).appDesc x = 0 := by rfl
/-- Initial `roundSizes` list is empty. -/
@[simp] theorem initSortState_roundSizes (n : ℕ) : (initSortState n).roundSizes = [] := by rfl
/-- Initial `verifications` count is 0. -/
@[simp] theorem initSortState_verifications (n : ℕ) :
    (initSortState n).verifications = 0 := by rfl
/-- Initial `minHeapInsertVerifs` count is 0. -/
@[simp] theorem initSortState_minHeapInsertVerifs (n : ℕ) :
    (initSortState n).minHeapInsertVerifs = 0 := by rfl

/-- Characterization of `vertexAppearances`. -/
theorem vertexAppearances_eq {n : ℕ} (st : SortState n) (x : Fin n) :
    vertexAppearances st x = st.appAsc x + st.appDesc x := by
  rfl

/-- Characterization of `totalAppearances`. -/
theorem totalAppearances_eq {n : ℕ} (st : SortState n) :
    totalAppearances st = ∑ x : Fin n, vertexAppearances st x := by
  rfl

/-- Characterization of `logHeapSum`. -/
theorem logHeapSum_eq {n : ℕ} (st : SortState n) :
    logHeapSum st = (st.roundSizes.map fun c : ℕ ↦ Real.log (c : ℝ)).sum := by
  rfl

/-- Reduction of `candidateSortStep` when `st.unsorted` is nonempty. -/
theorem candidateSortStep_of_nonempty {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (policy : StepPolicy)
    {st : SortState n} (hne : st.unsorted ≠ ∅) :
    candidateSortStep G cmp νPlus νMinus policy st =
      let choice := chooseProcess G νPlus νMinus policy st
      runSubroutine G cmp νPlus νMinus choice.1 choice.2 st := by
  simp [candidateSortStep, hne]

/-- Exact transition specification for `runSubroutine` on `.asc` when `xMin` is the unique
minimum of the ascending candidate pool under injective `ℓ`. -/
theorem runSubroutine_asc_spec {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ) {cmp : Fin n → Fin n → Bool}
    (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b)) (νPlus νMinus : ℕ) (nextProc : Process)
    (st : SortState n) (xMin : Fin n)
    (hmem : xMin ∈ st.candAsc ∪ newAscCandidates G νPlus st)
    (hmin : ∀ y ∈ st.candAsc ∪ newAscCandidates G νPlus st, ℓ xMin ≤ ℓ y) :
    let S := newAscCandidates G νPlus st
    let pool := st.candAsc ∪ S
    runSubroutine G cmp νPlus νMinus .asc nextProc st =
      { unsorted := st.unsorted.erase xMin
        candAsc := pool.erase xMin
        candDesc := st.candDesc.erase xMin
        sortedAsc := st.sortedAsc + 1
        sortedDesc := st.sortedDesc
        proc := nextProc
        output := fun idx ↦ if idx.val = st.sortedAsc then some xMin else st.output idx
        appAsc := fun y ↦ st.appAsc y + if y ∈ pool then 1 else 0
        appDesc := st.appDesc
        roundSizes := pool.card :: st.roundSizes
        verifications := st.verifications + (pool.card - 1)
        minHeapInsertVerifs := st.minHeapInsertVerifs +
          if pool.card > 1 then S.card - (if st.candAsc.card = 0 then 1 else 0) else 0 } := by
  dsimp only [runSubroutine]
  set S := newAscCandidates G νPlus st
  set pool := st.candAsc ∪ S
  cases hsort : pool.sort (· ≤ ·) with
  | nil =>
    exfalso
    have hcard : pool.card = 0 := by
      have h := Finset.length_sort (s := pool) (r := (· ≤ ·))
      rw [hsort, List.length_nil] at h
      exact h.symm
    have hpos : 0 < pool.card := Finset.card_pos.2 ⟨xMin, hmem⟩
    omega
  | cons x xs =>
    have hlen : xs.length = pool.card - 1 := by
      have h := Finset.length_sort (s := pool) (r := (· ≤ ·))
      rw [hsort] at h
      simp only [List.length_cons] at h
      omega
    have hmem_iff : ∀ y, y ∈ x :: xs ↔ y ∈ pool := fun y ↦ by
      rw [← hsort, Finset.mem_sort]
    have hchosen_mem : (selectMin cmp x xs).1 ∈ pool :=
      (hmem_iff _).1 (selectMin_fst_mem cmp x xs)
    have hle1 : ℓ (selectMin cmp x xs).1 ≤ ℓ xMin :=
      selectMin_spec hcmp x xs xMin ((hmem_iff xMin).2 hmem)
    have hle2 : ℓ xMin ≤ ℓ (selectMin cmp x xs).1 := hmin _ hchosen_mem
    have hchosen_eq : (selectMin cmp x xs).1 = xMin := hℓ (le_antisymm hle1 hle2)
    simp [hchosen_eq, hlen]

/-- Exact transition specification for `runSubroutine` on `.desc` when `xMax` is the unique
maximum of the descending candidate pool under injective `ℓ`. -/
theorem runSubroutine_desc_spec {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    {ℓ : Fin n → ℝ} (hℓ : Function.Injective ℓ) {cmp : Fin n → Fin n → Bool}
    (hcmp : ∀ a b, cmp a b = decide (ℓ a < ℓ b)) (νPlus νMinus : ℕ) (nextProc : Process)
    (st : SortState n) (xMax : Fin n)
    (hmem : xMax ∈ st.candDesc ∪ newDescCandidates G νMinus st)
    (hmax : ∀ y ∈ st.candDesc ∪ newDescCandidates G νMinus st, ℓ y ≤ ℓ xMax) :
    let S := newDescCandidates G νMinus st
    let pool := st.candDesc ∪ S
    runSubroutine G cmp νPlus νMinus .desc nextProc st =
      { unsorted := st.unsorted.erase xMax
        candAsc := st.candAsc.erase xMax
        candDesc := pool.erase xMax
        sortedAsc := st.sortedAsc
        sortedDesc := st.sortedDesc + 1
        proc := nextProc
        output := fun idx ↦ if idx.val = n - 1 - st.sortedDesc then some xMax else st.output idx
        appAsc := st.appAsc
        appDesc := fun y ↦ st.appDesc y + if y ∈ pool then 1 else 0
        roundSizes := pool.card :: st.roundSizes
        verifications := st.verifications + (pool.card - 1)
        minHeapInsertVerifs := st.minHeapInsertVerifs +
          if pool.card > 1 then S.card - (if st.candDesc.card = 0 then 1 else 0) else 0 } := by
  dsimp only [runSubroutine]
  set S := newDescCandidates G νMinus st
  set pool := st.candDesc ∪ S
  cases hsort : pool.sort (· ≤ ·) with
  | nil =>
    exfalso
    have hcard : pool.card = 0 := by
      have h := Finset.length_sort (s := pool) (r := (· ≤ ·))
      rw [hsort, List.length_nil] at h
      exact h.symm
    have hpos : 0 < pool.card := Finset.card_pos.2 ⟨xMax, hmem⟩
    omega
  | cons x xs =>
    have hlen : xs.length = pool.card - 1 := by
      have h := Finset.length_sort (s := pool) (r := (· ≤ ·))
      rw [hsort] at h
      simp only [List.length_cons] at h
      omega
    have hmem_iff : ∀ y, y ∈ x :: xs ↔ y ∈ pool := fun y ↦ by
      rw [← hsort, Finset.mem_sort]
    have hchosen_mem : (selectMax cmp x xs).1 ∈ pool :=
      (hmem_iff _).1 (selectMax_fst_mem cmp x xs)
    have hle1 : ℓ xMax ≤ ℓ (selectMax cmp x xs).1 :=
      selectMax_spec hcmp x xs xMax ((hmem_iff xMax).2 hmem)
    have hle2 : ℓ (selectMax cmp x xs).1 ≤ ℓ xMax := hmax _ hchosen_mem
    have hchosen_eq : (selectMax cmp x xs).1 = xMax := hℓ (le_antisymm hle2 hle1)
    simp [hchosen_eq, hlen]

/-- Characterization of `ascThreshold`. -/
theorem ascThreshold_eq (n νPlus sortedAsc : ℕ) :
    ascThreshold n νPlus sortedAsc = n - (sortedAsc + 1) - νPlus := by
  rfl

/-- Characterization of `descThreshold`. -/
theorem descThreshold_eq (n νMinus sortedDesc : ℕ) :
    descThreshold n νMinus sortedDesc = n - (sortedDesc + 1) - νMinus := by
  rfl

/-- Characterization of membership in `newAscCandidates`. -/
theorem mem_newAscCandidates {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (νPlus : ℕ)
    (st : SortState n) (x : Fin n) :
    x ∈ newAscCandidates G νPlus st ↔
      x ∈ st.unsorted ∧ x ∉ st.candAsc ∧ ascThreshold n νPlus st.sortedAsc ≤ simpleInDeg G x := by
  simp [newAscCandidates, and_assoc]

/-- Characterization of membership in `newDescCandidates`. -/
theorem mem_newDescCandidates {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (νMinus : ℕ)
    (st : SortState n) (x : Fin n) :
    x ∈ newDescCandidates G νMinus st ↔
      x ∈ st.unsorted ∧ x ∉ st.candDesc ∧
        descThreshold n νMinus st.sortedDesc ≤ simpleOutDeg G x := by
  simp [newDescCandidates, and_assoc]

/-- Disjointness of `candAsc` and `newAscCandidates`. -/
theorem disjoint_candAsc_newAscCandidates {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (νPlus : ℕ) (st : SortState n) :
    Disjoint st.candAsc (newAscCandidates G νPlus st) := by
  rw [Finset.disjoint_left]
  intro x hx hmem
  exact ((mem_newAscCandidates G νPlus st x).1 hmem).2.1 hx

/-- Disjointness of `candDesc` and `newDescCandidates`. -/
theorem disjoint_candDesc_newDescCandidates {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (νMinus : ℕ) (st : SortState n) :
    Disjoint st.candDesc (newDescCandidates G νMinus st) := by
  rw [Finset.disjoint_left]
  intro x hx hmem
  exact ((mem_newDescCandidates G νMinus st x).1 hmem).2.1 hx

/-- Exact size of the ascending candidate pool `candAsc ∪ newAscCandidates`. -/
theorem card_union_newAscCandidates {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (νPlus : ℕ) (st : SortState n) :
    (st.candAsc ∪ newAscCandidates G νPlus st).card =
      st.candAsc.card + (newAscCandidates G νPlus st).card :=
  Finset.card_union_of_disjoint (disjoint_candAsc_newAscCandidates G νPlus st)

/-- Exact size of the descending candidate pool `candDesc ∪ newDescCandidates`. -/
theorem card_union_newDescCandidates {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (νMinus : ℕ) (st : SortState n) :
    (st.candDesc ∪ newDescCandidates G νMinus st).card =
      st.candDesc.card + (newDescCandidates G νMinus st).card :=
  Finset.card_union_of_disjoint (disjoint_candDesc_newDescCandidates G νMinus st)

/-- When the current process has candidate pool size `1`, `chooseProcess` keeps it active. -/
theorem chooseProcess_eq_of_cur_one {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (νPlus νMinus : ℕ) (policy : StepPolicy) (st : SortState n)
    (hcur : (match st.proc with
      | .asc => st.candAsc.card + (newAscCandidates G νPlus st).card
      | .desc => st.candDesc.card + (newDescCandidates G νMinus st).card) = 1) :
    chooseProcess G νPlus νMinus policy st = (st.proc, st.proc) := by
  cases hp : st.proc <;> simp [chooseProcess, hp] at hcur ⊢ <;> simp [hcur]

/-- When the current process does not have pool size `1` but the opposite process does,
`chooseProcess` switches to and keeps the opposite process. -/
theorem chooseProcess_eq_of_opp_one {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (νPlus νMinus : ℕ) (policy : StepPolicy) (st : SortState n)
    (hcur : (match st.proc with
      | .asc => st.candAsc.card + (newAscCandidates G νPlus st).card
      | .desc => st.candDesc.card + (newDescCandidates G νMinus st).card) ≠ 1)
    (hopp : (match st.proc with
      | .asc => st.candDesc.card + (newDescCandidates G νMinus st).card
      | .desc => st.candAsc.card + (newAscCandidates G νPlus st).card) = 1) :
    chooseProcess G νPlus νMinus policy st = (st.proc.opp, st.proc.opp) := by
  cases hp : st.proc <;> simp [chooseProcess, hp] at hcur hopp ⊢ <;> simp [hcur, hopp]

/-- When neither process has pool size `1`, `StepPolicy.literal` runs `st.proc` and swaps to
`st.proc.opp`. -/
theorem chooseProcess_literal_else {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (νPlus νMinus : ℕ) (st : SortState n)
    (hcur : (match st.proc with
      | .asc => st.candAsc.card + (newAscCandidates G νPlus st).card
      | .desc => st.candDesc.card + (newDescCandidates G νMinus st).card) ≠ 1)
    (hopp : (match st.proc with
      | .asc => st.candDesc.card + (newDescCandidates G νMinus st).card
      | .desc => st.candAsc.card + (newAscCandidates G νPlus st).card) ≠ 1) :
    chooseProcess G νPlus νMinus .literal st = (st.proc, st.proc.opp) := by
  cases hp : st.proc <;> simp [chooseProcess, hp] at hcur hopp ⊢ <;> simp [hcur, hopp]

/-- Under `StepPolicy.guarded`, whenever at least one process has a positive threshold, the
chosen process either has pool size `1` or has a strictly positive threshold. -/
theorem chooseProcess_guarded_spec {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (νPlus νMinus : ℕ) (st : SortState n)
    (hth : 0 < ascThreshold n νPlus st.sortedAsc ∨ 0 < descThreshold n νMinus st.sortedDesc) :
    let p := (chooseProcess G νPlus νMinus .guarded st).1
    (p = .asc →
      (st.candAsc ∪ newAscCandidates G νPlus st).card = 1 ∨
        0 < ascThreshold n νPlus st.sortedAsc) ∧
    (p = .desc →
      (st.candDesc ∪ newDescCandidates G νMinus st).card = 1 ∨
        0 < descThreshold n νMinus st.sortedDesc) := by
  dsimp only [chooseProcess]
  rw [← card_union_newAscCandidates, ← card_union_newDescCandidates]
  cases hp : st.proc with
  | asc =>
    dsimp only [Process.opp]
    split_ifs with h1 h2 h3 h4
    · exact ⟨fun _ ↦ Or.inl h1, False.elim⟩
    · exact ⟨False.elim, fun _ ↦ Or.inl h2⟩
    · exact ⟨fun _ ↦ Or.inr h3.1, False.elim⟩
    · exact ⟨False.elim, fun _ ↦ Or.inr h4.1⟩
    · exact ⟨fun _ ↦ Or.inr (by omega), False.elim⟩
  | desc =>
    dsimp only [Process.opp]
    split_ifs with h1 h2 h3 h4
    · exact ⟨False.elim, fun _ ↦ Or.inl h1⟩
    · exact ⟨fun _ ↦ Or.inl h2, False.elim⟩
    · exact ⟨fun _ ↦ Or.inr h3.1, False.elim⟩
    · exact ⟨False.elim, fun _ ↦ Or.inr h4.1⟩
    · exact ⟨False.elim, fun _ ↦ Or.inr (by omega)⟩

/-- When neither process has pool size `1`, `StepPolicy.guarded` selects a positive-threshold
process if the other has threshold `0`, and otherwise runs `st.proc` and swaps to `st.proc.opp`. -/
theorem chooseProcess_guarded_else {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (νPlus νMinus : ℕ) (st : SortState n)
    (hcur : (match st.proc with
      | .asc => st.candAsc.card + (newAscCandidates G νPlus st).card
      | .desc => st.candDesc.card + (newDescCandidates G νMinus st).card) ≠ 1)
    (hopp : (match st.proc with
      | .asc => st.candDesc.card + (newDescCandidates G νMinus st).card
      | .desc => st.candAsc.card + (newAscCandidates G νPlus st).card) ≠ 1) :
    chooseProcess G νPlus νMinus .guarded st =
      if ascThreshold n νPlus st.sortedAsc > 0 ∧ descThreshold n νMinus st.sortedDesc = 0 then
        (.asc, .asc)
      else if descThreshold n νMinus st.sortedDesc > 0 ∧ ascThreshold n νPlus st.sortedAsc = 0 then
        (.desc, .desc)
      else (st.proc, st.proc.opp) := by
  cases hp : st.proc <;> simp [chooseProcess, hp] at hcur hopp ⊢ <;> simp [hcur, hopp]

/-- Total appearances in `initSortState` is 0. -/
@[simp]
theorem totalAppearances_init (n : ℕ) : totalAppearances (initSortState n) = 0 := by
  simp [totalAppearances, vertexAppearances, initSortState]

/-- A single `runSubroutine` step preserves the invariant `totalAppearances = roundSizes.sum`
and `verifications + roundSizes.length = roundSizes.sum`, and records positive round sizes. -/
theorem runSubroutine_accounting {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (p nextProc : Process)
    (st : SortState n)
    (hApp : totalAppearances st = st.roundSizes.sum)
    (hVer : st.verifications + st.roundSizes.length = st.roundSizes.sum)
    (hPos : ∀ c ∈ st.roundSizes, 1 ≤ c) :
    let st' := runSubroutine G cmp νPlus νMinus p nextProc st
    totalAppearances st' = st'.roundSizes.sum ∧
    st'.verifications + st'.roundSizes.length = st'.roundSizes.sum ∧
    (∀ c ∈ st'.roundSizes, 1 ≤ c) := by
  cases p with
  | asc =>
    dsimp only [runSubroutine]
    set S := newAscCandidates G νPlus st
    set pool := st.candAsc ∪ S
    cases hsort : pool.sort (· ≤ ·) with
    | nil =>
      exact ⟨hApp, hVer, hPos⟩
    | cons x xs =>
      have hlen : xs.length + 1 = pool.card := by
        have h := Finset.length_sort (s := pool) (r := (· ≤ ·))
        rw [hsort] at h
        simpa using h
      have hApp' : totalAppearances { st with
            unsorted := st.unsorted.erase (selectMin cmp x xs).1
            candAsc := pool.erase (selectMin cmp x xs).1
            candDesc := st.candDesc.erase (selectMin cmp x xs).1
            sortedAsc := st.sortedAsc + 1
            proc := nextProc
            output := fun idx ↦ if idx.val = st.sortedAsc then
              some (selectMin cmp x xs).1 else st.output idx
            appAsc := fun y ↦ st.appAsc y + if y ∈ pool then 1 else 0
            roundSizes := pool.card :: st.roundSizes
            verifications := st.verifications + (selectMin cmp x xs).2
            minHeapInsertVerifs := st.minHeapInsertVerifs +
              if pool.card > 1 then S.card - (if st.candAsc.card = 0 then 1 else 0) else 0 } =
          pool.card + st.roundSizes.sum := by
        dsimp only [totalAppearances, vertexAppearances]
        have hrew : (∑ y : Fin n, ((st.appAsc y + if y ∈ pool then 1 else 0) + st.appDesc y)) =
            (∑ y : Fin n, vertexAppearances st y) +
              (∑ y : Fin n, if y ∈ pool then (1 : ℕ) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          dsimp only [vertexAppearances]
          omega
        rw [hrew]
        have hcard : (∑ y : Fin n, if y ∈ pool then (1 : ℕ) else 0) = pool.card := by
          simp
        rw [hcard, show ∑ y : Fin n, vertexAppearances st y = totalAppearances st from rfl, hApp]
        omega
      refine ⟨?_, ?_, ?_⟩
      · simpa only [List.sum_cons] using hApp'
      · simp only [selectMin_snd, List.length_cons, List.sum_cons]
        omega
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc'
        · omega
        · exact hPos c hc'
  | desc =>
    dsimp only [runSubroutine]
    set S := newDescCandidates G νMinus st
    set pool := st.candDesc ∪ S
    cases hsort : pool.sort (· ≤ ·) with
    | nil =>
      exact ⟨hApp, hVer, hPos⟩
    | cons x xs =>
      have hlen : xs.length + 1 = pool.card := by
        have h := Finset.length_sort (s := pool) (r := (· ≤ ·))
        rw [hsort] at h
        simpa using h
      have hApp' : totalAppearances { st with
            unsorted := st.unsorted.erase (selectMax cmp x xs).1
            candAsc := st.candAsc.erase (selectMax cmp x xs).1
            candDesc := pool.erase (selectMax cmp x xs).1
            sortedDesc := st.sortedDesc + 1
            proc := nextProc
            output := fun idx ↦ if idx.val = n - 1 - st.sortedDesc then
              some (selectMax cmp x xs).1 else st.output idx
            appDesc := fun y ↦ st.appDesc y + if y ∈ pool then 1 else 0
            roundSizes := pool.card :: st.roundSizes
            verifications := st.verifications + (selectMax cmp x xs).2
            minHeapInsertVerifs := st.minHeapInsertVerifs +
              if pool.card > 1 then S.card - (if st.candDesc.card = 0 then 1 else 0) else 0 } =
          pool.card + st.roundSizes.sum := by
        dsimp only [totalAppearances, vertexAppearances]
        have hrew : (∑ y : Fin n, (st.appAsc y + (st.appDesc y + if y ∈ pool then 1 else 0))) =
            (∑ y : Fin n, vertexAppearances st y) +
              (∑ y : Fin n, if y ∈ pool then (1 : ℕ) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          dsimp only [vertexAppearances]
          omega
        rw [hrew]
        have hcard : (∑ y : Fin n, if y ∈ pool then (1 : ℕ) else 0) = pool.card := by
          simp
        rw [hcard, show ∑ y : Fin n, vertexAppearances st y = totalAppearances st from rfl, hApp]
        omega
      refine ⟨?_, ?_, ?_⟩
      · simpa only [List.sum_cons] using hApp'
      · simp only [selectMax_snd, List.length_cons, List.sum_cons]
        omega
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc'
        · omega
        · exact hPos c hc'

/-- Accounting invariants preserved at every step `k` of `CandidateSort`. -/
theorem candidateSortSteps_accounting {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (policy : StepPolicy) (k : ℕ) :
    let st := candidateSortSteps G cmp νPlus νMinus policy k
    totalAppearances st = st.roundSizes.sum ∧
    st.verifications + st.roundSizes.length = st.roundSizes.sum ∧
    (∀ c ∈ st.roundSizes, 1 ≤ c) := by
  induction k with
  | zero =>
    simp [candidateSortSteps, initSortState, totalAppearances, vertexAppearances]
  | succ m ih =>
    dsimp only [candidateSortSteps, candidateSortStep]
    split_ifs
    · exact ih
    · exact runSubroutine_accounting G cmp νPlus νMinus _ _ _ ih.1 ih.2.1 ih.2.2

/-- Total appearances equals the sum of per-round heap sizes after `CandidateSort`. -/
theorem candidateSort_totalAppearances_eq_sum_roundSizes {n : ℕ} (G : Digraph (Fin n))
    [DecidableRel G.Adj] (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (policy : StepPolicy) :
    totalAppearances (candidateSortState G cmp νPlus νMinus policy) =
      (candidateSortState G cmp νPlus νMinus policy).roundSizes.sum :=
  (candidateSortSteps_accounting G cmp νPlus νMinus policy n).1

/-- Exact verification identity: `verifications + roundSizes.length = totalAppearances`. -/
theorem candidateSort_verifications_add_rounds {n : ℕ} (G : Digraph (Fin n))
    [DecidableRel G.Adj] (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (policy : StepPolicy) :
    (candidateSortState G cmp νPlus νMinus policy).verifications +
      (candidateSortState G cmp νPlus νMinus policy).roundSizes.length =
      totalAppearances (candidateSortState G cmp νPlus νMinus policy) := by
  have h := candidateSortSteps_accounting G cmp νPlus νMinus policy n
  dsimp only [candidateSortState]
  rw [h.1]
  exact h.2.1

/-- Monotonicity of counters across a single `runSubroutine` call. -/
theorem runSubroutine_mono {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (p nextProc : Process)
    (st : SortState n) :
    let st' := runSubroutine G cmp νPlus νMinus p nextProc st
    st.verifications ≤ st'.verifications ∧
    st.minHeapInsertVerifs ≤ st'.minHeapInsertVerifs ∧
    logHeapSum st ≤ logHeapSum st' ∧
    (∀ x, st.appAsc x ≤ st'.appAsc x) ∧
    (∀ x, st.appDesc x ≤ st'.appDesc x) ∧
    totalAppearances st ≤ totalAppearances st' := by
  cases p with
  | asc =>
    dsimp only [runSubroutine]
    set S := newAscCandidates G νPlus st
    set pool := st.candAsc ∪ S
    cases hsort : pool.sort (· ≤ ·) with
    | nil =>
      refine ⟨le_rfl, le_rfl, le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, le_rfl⟩
    | cons x xs =>
      have hcardPos : 1 ≤ pool.card := by
        have h := Finset.length_sort (s := pool) (r := (· ≤ ·))
        rw [hsort] at h
        simp only [List.length_cons] at h
        omega
      have hlogNonneg : 0 ≤ Real.log (pool.card : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hcardPos)
      refine ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, ?_, fun y ↦ Nat.le_add_right _ _,
        fun _ ↦ le_rfl, ?_⟩
      · simp only [logHeapSum, List.map_cons, List.sum_cons]
        linarith
      · refine Finset.sum_le_sum fun y _ ↦ ?_
        dsimp only [vertexAppearances]
        omega
  | desc =>
    dsimp only [runSubroutine]
    set S := newDescCandidates G νMinus st
    set pool := st.candDesc ∪ S
    cases hsort : pool.sort (· ≤ ·) with
    | nil =>
      refine ⟨le_rfl, le_rfl, le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, le_rfl⟩
    | cons x xs =>
      have hcardPos : 1 ≤ pool.card := by
        have h := Finset.length_sort (s := pool) (r := (· ≤ ·))
        rw [hsort] at h
        simp only [List.length_cons] at h
        omega
      have hlogNonneg : 0 ≤ Real.log (pool.card : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hcardPos)
      refine ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, ?_, fun _ ↦ le_rfl,
        fun y ↦ Nat.le_add_right _ _, ?_⟩
      · simp only [logHeapSum, List.map_cons, List.sum_cons]
        linarith
      · refine Finset.sum_le_sum fun y _ ↦ ?_
        dsimp only [vertexAppearances]
        omega

/-- Monotonicity of counters across `candidateSortSteps` for `t₁ ≤ t₂`. -/
theorem candidateSortSteps_mono {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (policy : StepPolicy)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    let st₁ := candidateSortSteps G cmp νPlus νMinus policy t₁
    let st₂ := candidateSortSteps G cmp νPlus νMinus policy t₂
    st₁.verifications ≤ st₂.verifications ∧
    st₁.minHeapInsertVerifs ≤ st₂.minHeapInsertVerifs ∧
    logHeapSum st₁ ≤ logHeapSum st₂ ∧
    (∀ x, st₁.appAsc x ≤ st₂.appAsc x) ∧
    (∀ x, st₁.appDesc x ≤ st₂.appDesc x) ∧
    totalAppearances st₁ ≤ totalAppearances st₂ := by
  induction hle with
  | refl =>
    exact ⟨le_rfl, le_rfl, le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, le_rfl⟩
  | @step m _ ih =>
    dsimp only [candidateSortSteps, candidateSortStep]
    split_ifs
    · exact ih
    · have hst := runSubroutine_mono G cmp νPlus νMinus
        (chooseProcess G νPlus νMinus policy
          (candidateSortSteps G cmp νPlus νMinus policy m)).1
        (chooseProcess G νPlus νMinus policy
          (candidateSortSteps G cmp νPlus νMinus policy m)).2
        (candidateSortSteps G cmp νPlus νMinus policy m)
      exact ⟨le_trans ih.1 hst.1, le_trans ih.2.1 hst.2.1, le_trans ih.2.2.1 hst.2.2.1,
        fun x ↦ le_trans (ih.2.2.2.1 x) (hst.2.2.2.1 x),
        fun x ↦ le_trans (ih.2.2.2.2.1 x) (hst.2.2.2.2.1 x),
        le_trans ih.2.2.2.2.2 hst.2.2.2.2.2⟩

/-- `logHeapSum` is nonnegative after any number of steps of `CandidateSort`. -/
theorem candidateSortSteps_logHeapSum_nonneg {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (cmp : Fin n → Fin n → Bool) (νPlus νMinus : ℕ) (policy : StepPolicy) (k : ℕ) :
    0 ≤ logHeapSum (candidateSortSteps G cmp νPlus νMinus policy k) := by
  have h := (candidateSortSteps_mono G cmp νPlus νMinus policy (Nat.zero_le k)).2.2.1
  have h0 : logHeapSum (candidateSortSteps G cmp νPlus νMinus policy 0) = 0 := by
    simp [candidateSortSteps, initSortState, logHeapSum]
  linarith

end Papers.arxiv_2310_14113
