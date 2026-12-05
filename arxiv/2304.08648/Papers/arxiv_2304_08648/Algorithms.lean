module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Murhekar, David Arbour, Tung Mai,
   Anup Rao, "Dynamic Vector Bin Packing for Online Resource Allocation in the Cloud",
   arXiv:2304.08648, https://arxiv.org/abs/2304.08648. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2304_08648.Defs

import Mathlib.Tactic.Linarith

/-!
# Any Fit Packing Algorithms for Dynamic Vector Bin Packing

This module formalizes Section 2.2 (Algorithm 1, `alg:anyfit`) of Murhekar, Arbour, Mai, and Rao,
*"Dynamic Vector Bin Packing for Online Resource Allocation in the Cloud"* (`arXiv:2304.08648`).

## Main definitions

- `OnlineState`, `isBinOpenAt`, `binLoadAt`: execution state, open-bin predicate, and current
  active load vector of a bin.
- `AnyFitAlgorithm`: strictly non-clairvoyant Any Fit packing algorithm (Algorithm 1).
- `AnyFitAlgorithm.trace`, `AnyFitAlgorithm.run`, `AnyFitAlgorithm.packing`: online execution
  trace and resulting valid `Packing`.
- `moveToFrontAlg`, `firstFitAlg`, `bestFitAlg` (with `maxLoad`, `sumLoad`, `lpLoad` and
  `IsBestFit`): the concrete Any Fit algorithms studied in the paper.
- `IsCompetitive`, `IsCompetitiveNormalized`: competitive ratio predicates for Any Fit algorithms.

## Main results

- `AnyFitAlgorithm.binActiveSet_eq_Ico`: every bin opened by an Any Fit algorithm has a single
  half-open interval as its usage period.
- `isBestFit_bestFitAlg`: `bestFitAlg d w` satisfies the Best Fit specification `IsBestFit w`.
-/

public section

namespace Papers.arxiv_2304_08648

open MeasureTheory Set
open scoped BigOperators

/-! ### Online Execution State and Bin Load -/

/-- State of an online bin packing execution after processing a prefix of items. -/
public structure OnlineState (d : ℕ) where
  /-- Current ordered list `L` of open bin IDs. -/
  openList : List ℕ
  /-- Number of bins opened so far (fresh bin IDs are `0, 1, ..., nextBin - 1`). -/
  nextBin : ℕ
  /-- Placed `(item, binId)` pairs in arrival order. -/
  placed : List (Item d × ℕ)

/-- Predicate asserting that bin `b` has at least one active item at rational time `t`. -/
@[expose]
public def isBinOpenAt {d : ℕ} (placed : List (Item d × ℕ)) (t : ℚ) (b : ℕ) : Prop :=
  ∃ p ∈ placed, p.2 = b ∧ t < p.1.departure

/-- Current active load vector of bin `b` at arrival time `t` among previously placed items. -/
public noncomputable def binLoadAt {d : ℕ} (placed : List (Item d × ℕ)) (t : ℚ) (b : ℕ) :
    Fin d → ℝ := by
  classical
  exact fun j ↦
    ((placed.filter (fun p ↦ decide (p.2 = b ∧ t < p.1.departure))).map (fun p ↦ p.1.size j)).sum

theorem binLoadAt_nonneg {d : ℕ} (placed : List (Item d × ℕ)) (t : ℚ) (b : ℕ) (j : Fin d) :
    0 ≤ binLoadAt placed t b j := by
  classical
  simp only [binLoadAt]
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
    exact p.1.size_nonneg j

theorem binLoadAt_eq_finset_sum {d : ℕ} (placed : List (Item d × ℕ)) (t : ℚ) (b : ℕ) (j : Fin d) :
    binLoadAt placed t b j =
      ∑ i ∈ (Finset.univ : Finset (Fin placed.length)).filter
        (fun i ↦ placed[i].2 = b ∧ t < placed[i].1.departure), placed[i].1.size j := by
  classical
  simp only [binLoadAt]
  induction placed with
  | nil => simp
  | cons p ps ih =>
    rw [List.filter_cons]
    have hrhs : ∑ i ∈ (Finset.univ : Finset (Fin (p :: ps).length)).filter
          (fun i ↦ (p :: ps)[i].2 = b ∧ t < (p :: ps)[i].1.departure), (p :: ps)[i].1.size j =
        (if p.2 = b ∧ t < p.1.departure then p.1.size j else 0) +
        ∑ i ∈ (Finset.univ : Finset (Fin ps.length)).filter
          (fun i ↦ ps[i].2 = b ∧ t < ps[i].1.departure), ps[i].1.size j := by
      rw [Finset.sum_filter]
      change (∑ i : Fin (ps.length + 1),
        if (p :: ps)[i.1].2 = b ∧ t < (p :: ps)[i.1].1.departure
        then (p :: ps)[i.1].1.size j else 0) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
        ← Finset.sum_filter]
      rfl
    rw [hrhs, ← ih]
    by_cases hp : p.2 = b ∧ t < p.1.departure
    · simp only [hp, and_self, decide_true, ite_true, List.map_cons, List.sum_cons]
    · simp only [hp, decide_false, Bool.false_eq_true, ite_false, zero_add]

/-! ### Any Fit Packing Algorithms (Algorithm 1) -/

/-- An Any Fit packing algorithm (Algorithm 1 of Murhekar et al.): strictly non-clairvoyant
(decisions see only open bin IDs, current active load vectors, and arriving item size `s`),
never opens a new bin when some open bin can accommodate `s`, and never reopens a closed bin. -/
public structure AnyFitAlgorithm (d : ℕ) where
  /-- Select an open bin from `openBins = [(b, load(b)), ...]` for an item of size `s`,
      or return `none` if no open bin can accommodate `s`. -/
  select : List (ℕ × (Fin d → ℝ)) → (Fin d → ℝ) → Option ℕ
  /-- Update the open-bin list order `L` after packing an item into bin `b`. -/
  updateList : List ℕ → ℕ → List ℕ
  /-- Any Fit guarantee: `select` chooses a fitting open bin whenever one exists. -/
  select_spec : ∀ (openBins : List (ℕ × (Fin d → ℝ))) (s : Fin d → ℝ),
    match select openBins s with
    | some b => ∃ load, (b, load) ∈ openBins ∧ ∀ j : Fin d, load j + s j ≤ 1
    | none => ∀ p ∈ openBins, ∃ j : Fin d, 1 < p.2 j + s j
  /-- List update preserves exact membership of open bins plus the used bin `b`. -/
  updateList_mem : ∀ (L : List ℕ) (b x : ℕ), x ∈ updateList L b ↔ x = b ∨ x ∈ L

/-- Filtered list of currently open bins just before processing item `r`. -/
public noncomputable def openBinsBefore {d : ℕ} (st : OnlineState d) (r : Item d) : List ℕ := by
  classical
  exact st.openList.filter (fun b ↦ decide (isBinOpenAt st.placed r.arrival b))

/-- One arrival step of an Any Fit algorithm `A` on item `r`. -/
public noncomputable def AnyFitAlgorithm.step {d : ℕ} (A : AnyFitAlgorithm d)
    (st : OnlineState d) (r : Item d) : OnlineState d := by
  classical
  let openL := openBinsBefore st r
  let openWithLoads := openL.map (fun b ↦ (b, binLoadAt st.placed r.arrival b))
  exact match A.select openWithLoads r.size with
    | some b =>
      { openList := A.updateList openL b
        nextBin := st.nextBin
        placed := st.placed ++ [(r, b)] }
    | none =>
      { openList := A.updateList openL st.nextBin
        nextBin := st.nextBin + 1
        placed := st.placed ++ [(r, st.nextBin)] }

/-- Trace of an Any Fit algorithm `A` after processing the first `k` items of `R`. -/
public noncomputable def AnyFitAlgorithm.trace {d : ℕ} (A : AnyFitAlgorithm d)
    (R : List (Item d)) : ℕ → OnlineState d
  | 0 => { openList := [], nextBin := 0, placed := [] }
  | k + 1 =>
    if h : k < R.length then A.step (A.trace R k) R[k]
    else A.trace R k

/-- Final state of an Any Fit algorithm `A` on `R`. -/
public noncomputable def AnyFitAlgorithm.run {d : ℕ} (A : AnyFitAlgorithm d)
    (R : List (Item d)) : OnlineState d :=
  A.trace R R.length

theorem AnyFitAlgorithm.trace_zero {d : ℕ} (A : AnyFitAlgorithm d) (R : List (Item d)) :
    A.trace R 0 = { openList := [], nextBin := 0, placed := [] } := by
  rfl

theorem AnyFitAlgorithm.trace_succ_of_lt {d : ℕ} (A : AnyFitAlgorithm d) (R : List (Item d))
    {k : ℕ} (hk : k < R.length) : A.trace R (k + 1) = A.step (A.trace R k) R[k] := by
  simp [AnyFitAlgorithm.trace, hk]

theorem AnyFitAlgorithm.run_eq_trace {d : ℕ} (A : AnyFitAlgorithm d) (R : List (Item d)) :
    A.run R = A.trace R R.length := by
  rfl

theorem AnyFitAlgorithm.step_of_select_some {d : ℕ} (A : AnyFitAlgorithm d)
    (st : OnlineState d) (r : Item d) {b : ℕ}
    (hsel : A.select ((openBinsBefore st r).map (fun x ↦ (x, binLoadAt st.placed r.arrival x)))
      r.size = some b) :
    A.step st r =
      { openList := A.updateList (openBinsBefore st r) b
        nextBin := st.nextBin
        placed := st.placed ++ [(r, b)] } := by
  simp [AnyFitAlgorithm.step, hsel]

theorem AnyFitAlgorithm.step_of_select_none {d : ℕ} (A : AnyFitAlgorithm d)
    (st : OnlineState d) (r : Item d)
    (hsel : A.select ((openBinsBefore st r).map (fun x ↦ (x, binLoadAt st.placed r.arrival x)))
      r.size = none) :
    A.step st r =
      { openList := A.updateList (openBinsBefore st r) st.nextBin
        nextBin := st.nextBin + 1
        placed := st.placed ++ [(r, st.nextBin)] } := by
  simp [AnyFitAlgorithm.step, hsel]

theorem AnyFitAlgorithm.step_openList_eq {d : ℕ} (A : AnyFitAlgorithm d)
    (st : OnlineState d) (r : Item d) :
    ∃ b, (A.step st r).openList = A.updateList (openBinsBefore st r) b ∧
      (A.step st r).placed = st.placed ++ [(r, b)] := by
  cases hsel : A.select
      ((openBinsBefore st r).map (fun x ↦ (x, binLoadAt st.placed r.arrival x))) r.size with
  | some b =>
    exact ⟨b, by simp [AnyFitAlgorithm.step_of_select_some A st r hsel],
      by simp [AnyFitAlgorithm.step_of_select_some A st r hsel]⟩
  | none =>
    exact ⟨st.nextBin, by simp [AnyFitAlgorithm.step_of_select_none A st r hsel],
      by simp [AnyFitAlgorithm.step_of_select_none A st r hsel]⟩

theorem openBinsBefore_sublist {d : ℕ} (st : OnlineState d) (r : Item d) :
    List.Sublist (openBinsBefore st r) st.openList := by
  classical
  exact List.filter_sublist

theorem openBinsBefore_head?_cons_of_open {d : ℕ} {st : OnlineState d} {r : Item d}
    {b : ℕ} {rest : List ℕ} (hopenL : st.openList = b :: rest)
    (hb : isBinOpenAt st.placed r.arrival b) :
    (openBinsBefore st r).head? = some b := by
  classical
  simp [openBinsBefore, hopenL, hb]

theorem AnyFitAlgorithm.step_placed_exists {d : ℕ} (A : AnyFitAlgorithm d)
    (st : OnlineState d) (r : Item d) :
    ∃ b, (A.step st r).placed = st.placed ++ [(r, b)] := by
  simp only [AnyFitAlgorithm.step]
  cases A.select _ _ with
  | some b => exact ⟨b, rfl⟩
  | none => exact ⟨st.nextBin, rfl⟩

theorem AnyFitAlgorithm.trace_placed_length {d : ℕ} (A : AnyFitAlgorithm d)
    (R : List (Item d)) : ∀ {k : ℕ}, k ≤ R.length → (A.trace R k).placed.length = k
  | 0, _ => rfl
  | k + 1, hk => by
    have hklt : k < R.length := Nat.lt_of_succ_le hk
    simp only [AnyFitAlgorithm.trace, hklt, dite_true]
    rcases A.step_placed_exists (A.trace R k) R[k] with ⟨b, hb⟩
    rw [hb, List.length_append, A.trace_placed_length R (Nat.le_of_succ_le hk)]
    rfl

theorem AnyFitAlgorithm.trace_placed_prefix {d : ℕ} (A : AnyFitAlgorithm d)
    (R : List (Item d)) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ R.length) :
    (A.trace R k₂).placed.take k₁ = (A.trace R k₁).placed := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0
    rfl
  | succ k ih =>
    by_cases hle : k₁ ≤ k
    · have hklt : k < R.length := by omega
      have hlen : (A.trace R k).placed.length = k := A.trace_placed_length R (by omega)
      simp only [AnyFitAlgorithm.trace, hklt, dite_true]
      rcases A.step_placed_exists (A.trace R k) R[k] with ⟨b, hb⟩
      rw [hb, List.take_append_of_le_length (by omega)]
      exact ih hle (by omega)
    · have heq : k₁ = k + 1 := by omega
      subst heq
      rw [List.take_of_length_le (le_of_eq (A.trace_placed_length R hk₂))]

theorem AnyFitAlgorithm.trace_placed_getElem {d : ℕ} (A : AnyFitAlgorithm d)
    (R : List (Item d)) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ R.length)
    (i : ℕ) (hi : i < k₁) :
    (A.trace R k₂).placed[i]'(by rw [A.trace_placed_length R hk₂]; omega) =
      (A.trace R k₁).placed[i]'(by
        rw [A.trace_placed_length R (le_trans hk₁₂ hk₂)]; omega) := by
  have htake := A.trace_placed_prefix R hk₁₂ hk₂
  have h1 : ((A.trace R k₂).placed.take k₁)[i]'(by
      rw [List.length_take, A.trace_placed_length R hk₂]; omega) =
      (A.trace R k₂).placed[i]'(by rw [A.trace_placed_length R hk₂]; omega) :=
    List.getElem_take
  rw [← h1]
  simp [htake]

theorem AnyFitAlgorithm.trace_placed_item {d : ℕ} (A : AnyFitAlgorithm d)
    (R : List (Item d)) :
    ∀ {k : ℕ} (hk : k ≤ R.length) (i : ℕ) (hi : i < k),
      ((A.trace R k).placed[i]'(by rw [A.trace_placed_length R hk]; omega)).1 =
        R[i]'(by omega)
  | 0, _, _, hi => (Nat.not_lt_zero _ hi).elim
  | k + 1, hk, i, hi => by
    have hklt : k < R.length := Nat.lt_of_succ_le hk
    by_cases hik : i < k
    · have hget := A.trace_placed_getElem R (Nat.le_succ k) hk i hik
      rw [hget]
      exact A.trace_placed_item R (Nat.le_of_succ_le hk) i hik
    · have hik_eq : i = k := by omega
      subst i
      have hlen : (A.trace R k).placed.length = k := A.trace_placed_length R (by omega)
      rcases A.step_placed_exists (A.trace R k) R[k] with ⟨b, hb⟩
      have hpl : (A.trace R (k + 1)).placed = (A.trace R k).placed ++ [(R[k], b)] := by
        simp only [AnyFitAlgorithm.trace, hklt, dite_true, hb]
      simp only [hpl]
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

theorem AnyFitAlgorithm.trace_nextBin_mono {d : ℕ} (A : AnyFitAlgorithm d)
    (R : List (Item d)) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) :
    (A.trace R k₁).nextBin ≤ (A.trace R k₂).nextBin := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0
    exact le_rfl
  | succ k ih =>
    by_cases hle : k₁ ≤ k
    · refine le_trans (ih hle) ?_
      simp only [AnyFitAlgorithm.trace]
      split_ifs with hklt
      · simp only [AnyFitAlgorithm.step]
        cases A.select _ _ with
        | some _ => exact le_rfl
        | none => exact Nat.le_succ _
      · exact le_rfl
    · have heq : k₁ = k + 1 := by omega
      subst heq
      exact le_rfl

/-- Bin ID assigned to item `i` during the execution of `A` on `R`. -/
public noncomputable def AnyFitAlgorithm.binOf {d : ℕ} (A : AnyFitAlgorithm d)
    (R : List (Item d)) (i : Fin R.length) : ℕ :=
  ((A.run R).placed[i.1]'(by rw [AnyFitAlgorithm.run, A.trace_placed_length R le_rfl]; exact i.2)).2

theorem AnyFitAlgorithm.binOf_eq_trace_placed {d : ℕ} (A : AnyFitAlgorithm d)
    (R : List (Item d)) (i : Fin R.length) :
    A.binOf R i = ((A.trace R R.length).placed[i.1]'(by
      rw [A.trace_placed_length R le_rfl]; exact i.2)).2 := by
  rfl

theorem AnyFitAlgorithm.binOf_eq_step_select_some {d : ℕ} (A : AnyFitAlgorithm d)
    (R : List (Item d)) (s : Fin R.length) {b : ℕ}
    (hsel : A.select ((openBinsBefore (A.trace R s.1) R[s]).map
      (fun x ↦ (x, binLoadAt (A.trace R s.1).placed R[s].arrival x))) R[s].size = some b) :
    A.binOf R s = b := by
  have hget := A.trace_placed_getElem R (Nat.succ_le_of_lt s.2) le_rfl s.1 (Nat.lt_succ_self s.1)
  have hlen := A.trace_placed_length R (le_of_lt s.2)
  rw [A.binOf_eq_trace_placed R s, hget]
  have hst : A.trace R (s.1 + 1) = A.step (A.trace R s.1) R[s] := A.trace_succ_of_lt R s.2
  rw [A.step_of_select_some (A.trace R s.1) R[s] hsel] at hst
  simp only [Nat.succ_eq_add_one, hst]
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

theorem AnyFitAlgorithm.binOf_eq_step_select_none {d : ℕ} (A : AnyFitAlgorithm d)
    (R : List (Item d)) (s : Fin R.length)
    (hsel : A.select ((openBinsBefore (A.trace R s.1) R[s]).map
      (fun x ↦ (x, binLoadAt (A.trace R s.1).placed R[s].arrival x))) R[s].size = none) :
    A.binOf R s = (A.trace R s.1).nextBin := by
  have hget := A.trace_placed_getElem R (Nat.succ_le_of_lt s.2) le_rfl s.1 (Nat.lt_succ_self s.1)
  have hlen := A.trace_placed_length R (le_of_lt s.2)
  rw [A.binOf_eq_trace_placed R s, hget]
  have hst : A.trace R (s.1 + 1) = A.step (A.trace R s.1) R[s] := A.trace_succ_of_lt R s.2
  rw [A.step_of_select_none (A.trace R s.1) R[s] hsel] at hst
  simp only [Nat.succ_eq_add_one, hst]
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

theorem AnyFitAlgorithm.trace_openList_succ_eq {d : ℕ} (A : AnyFitAlgorithm d)
    (R : List (Item d)) (s : Fin R.length) :
    (A.trace R (s.1 + 1)).openList =
      A.updateList (openBinsBefore (A.trace R s.1) R[s]) (A.binOf R s) := by
  have hst : A.trace R (s.1 + 1) = A.step (A.trace R s.1) R[s] := A.trace_succ_of_lt R s.2
  cases hsel : A.select ((openBinsBefore (A.trace R s.1) R[s]).map
      (fun x ↦ (x, binLoadAt (A.trace R s.1).placed R[s].arrival x))) R[s].size with
  | some b =>
    rw [A.binOf_eq_step_select_some R s hsel, hst, A.step_of_select_some _ _ hsel]
  | none =>
    rw [A.binOf_eq_step_select_none R s hsel, hst, A.step_of_select_none _ _ hsel]

/-- Structural invariants of an Any Fit trace on a sorted item list `R`. -/
private theorem AnyFitAlgorithm.trace_invariants {d : ℕ} (A : AnyFitAlgorithm d)
    {R : List (Item d)} (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) :
    ∀ k (hk : k ≤ R.length),
      (∀ p ∈ (A.trace R k).placed, p.2 < (A.trace R k).nextBin) ∧
      (∀ b < (A.trace R k).nextBin, ∃ p ∈ (A.trace R k).placed, p.2 = b) ∧
      (∀ b, b ∈ (A.trace R k).openList ↔
        if hk0 : 0 < k then isBinOpenAt (A.trace R k).placed (R[k - 1]'(by omega)).arrival b
        else False) ∧
      (∀ (i : Fin R.length), i.1 < k →
        let stPrev := A.trace R i.1
        let b := A.binOf R i
        (b < stPrev.nextBin → isBinOpenAt stPrev.placed R[i].arrival b) ∧
        (∀ j : Fin d, binLoadAt stPrev.placed R[i].arrival b j + R[i].size j ≤ 1)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ hp ↦ (List.not_mem_nil hp).elim,
      fun _ hb ↦ (Nat.not_lt_zero _ hb).elim,
      fun _ ↦ by simp [AnyFitAlgorithm.trace],
      fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    intro hk
    have hklt : k < R.length := Nat.lt_of_succ_le hk
    obtain ⟨hlt_nb, hnonempty, hopen, hstep_inv⟩ := ih (Nat.le_of_succ_le hk)
    set st := A.trace R k
    set r := R[k]'hklt
    have hlen : st.placed.length = k := A.trace_placed_length R (Nat.le_of_succ_le hk)
    have htrace_eq : A.trace R (k + 1) = A.step st r := by
      simp [AnyFitAlgorithm.trace, hklt, st, r]
    set openL := openBinsBefore st r
    set openWithLoads := openL.map (fun b ↦ (b, binLoadAt st.placed r.arrival b))
    have hopenL_iff : ∀ b, b ∈ openL ↔ isBinOpenAt st.placed r.arrival b := by
      intro b
      simp only [openL, openBinsBefore, List.mem_filter, decide_eq_true_eq]
      constructor
      · exact And.right
      · intro hbo
        refine ⟨?_, hbo⟩
        rcases hbo with ⟨p, hp, rfl, hdep⟩
        have hkpos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          have : st.placed = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [this] at hp
        rw [hopen p.2, dite_eq_left_of_eq_true (eq_true hkpos)]
        have hprev_le : (R[k - 1]'(by omega)).arrival ≤ r.arrival :=
          List.pairwise_iff_getElem.mp hsort (k - 1) k (by omega) hklt (by omega)
        exact ⟨p, hp, rfl, lt_of_le_of_lt hprev_le hdep⟩
    have hsel := A.select_spec openWithLoads r.size
    cases hopt : A.select openWithLoads r.size with
    | some b =>
      rw [hopt] at hsel
      rcases hsel with ⟨load, hmem, hfit⟩
      rcases List.mem_map.mp hmem with ⟨b', hb'L, hb'eq⟩
      rcases Prod.mk.inj hb'eq with ⟨rfl, rfl⟩
      have hb_open : isBinOpenAt st.placed r.arrival b' := (hopenL_iff b').mp hb'L
      have hb_lt : b' < st.nextBin := by
        rcases hb_open with ⟨p, hp, rfl, _⟩
        exact hlt_nb p hp
      have hst1 : A.trace R (k + 1) =
          { openList := A.updateList openL b'
            nextBin := st.nextBin
            placed := st.placed ++ [(r, b')] } := by
        simp [htrace_eq, AnyFitAlgorithm.step, openL, openWithLoads, hopt]
      have hbin_k : A.binOf R ⟨k, hklt⟩ = b' := by
        have hget := A.trace_placed_getElem R hk le_rfl k (Nat.lt_succ_self k)
        change ((A.trace R R.length).placed[k]'(by
          rw [A.trace_placed_length R le_rfl]; exact hklt)).2 = b'
        rw [hget]
        simp only [hst1]
        rw [List.getElem_append_right (by omega)]
        simp [hlen]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        rw [hst1] at hp ⊢
        rcases List.mem_append.mp hp with hp | hp
        · exact hlt_nb p hp
        · simp only [List.mem_singleton] at hp
          rw [hp]
          exact hb_lt
      · intro b₀ hb₀
        rw [hst1] at hb₀ ⊢
        rcases hnonempty b₀ hb₀ with ⟨p, hp, hpb⟩
        exact ⟨p, List.mem_append_left _ hp, hpb⟩
      · intro b₀
        rw [hst1]
        simp only [Nat.succ_pos, dite_true, Nat.add_sub_cancel]
        rw [A.updateList_mem, hopenL_iff]
        constructor
        · rintro (rfl | hbo)
          · exact ⟨(r, b₀), List.mem_append_right _ (List.mem_singleton_self _), rfl,
              r.arrival_lt_departure⟩
          · rcases hbo with ⟨p, hp, rfl, hdep⟩
            exact ⟨p, List.mem_append_left _ hp, rfl, hdep⟩
        · rintro ⟨p, hp, rfl, hdep⟩
          rcases List.mem_append.mp hp with hp | hp
          · exact Or.inr ⟨p, hp, rfl, hdep⟩
          · simp only [List.mem_singleton] at hp
            exact Or.inl (congrArg Prod.snd hp)
      · intro i hi
        by_cases hik : i.1 < k
        · exact hstep_inv i hik
        · have hik_eq : i = ⟨k, hklt⟩ := Fin.ext (show i.1 = k by omega)
          subst hik_eq
          dsimp only
          rw [hbin_k]
          exact ⟨fun _ ↦ hb_open, hfit⟩
    | none =>
      have hst1 : A.trace R (k + 1) =
          { openList := A.updateList openL st.nextBin
            nextBin := st.nextBin + 1
            placed := st.placed ++ [(r, st.nextBin)] } := by
        simp [htrace_eq, AnyFitAlgorithm.step, openL, openWithLoads, hopt]
      have hbin_k : A.binOf R ⟨k, hklt⟩ = st.nextBin := by
        have hget := A.trace_placed_getElem R hk le_rfl k (Nat.lt_succ_self k)
        change ((A.trace R R.length).placed[k]'(by
          rw [A.trace_placed_length R le_rfl]; exact hklt)).2 = st.nextBin
        rw [hget]
        simp only [hst1]
        rw [List.getElem_append_right (by omega)]
        simp [hlen]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        rw [hst1] at hp ⊢
        rcases List.mem_append.mp hp with hp | hp
        · exact Nat.lt_succ_of_lt (hlt_nb p hp)
        · simp only [List.mem_singleton] at hp
          rw [hp]
          exact Nat.lt_succ_self _
      · intro b₀ hb₀
        simp only [hst1] at hb₀ ⊢
        by_cases hlt : b₀ < st.nextBin
        · rcases hnonempty b₀ hlt with ⟨p, hp, hpb⟩
          exact ⟨p, List.mem_append_left _ hp, hpb⟩
        · have hbe : b₀ = st.nextBin := by omega
          exact ⟨(r, st.nextBin), List.mem_append_right _ (List.mem_singleton_self _), hbe.symm⟩
      · intro b₀
        simp only [hst1, Nat.succ_pos, dite_true, Nat.add_sub_cancel]
        rw [A.updateList_mem, hopenL_iff]
        constructor
        · rintro (rfl | hbo)
          · exact ⟨(r, st.nextBin), List.mem_append_right _ (List.mem_singleton_self _), rfl,
              r.arrival_lt_departure⟩
          · rcases hbo with ⟨p, hp, rfl, hdep⟩
            exact ⟨p, List.mem_append_left _ hp, rfl, hdep⟩
        · rintro ⟨p, hp, rfl, hdep⟩
          rcases List.mem_append.mp hp with hp | hp
          · exact Or.inr ⟨p, hp, rfl, hdep⟩
          · simp only [List.mem_singleton] at hp
            exact Or.inl (congrArg Prod.snd hp)
      · intro i hi
        by_cases hik : i.1 < k
        · exact hstep_inv i hik
        · have hik_eq : i = ⟨k, hklt⟩ := Fin.ext (show i.1 = k by omega)
          subst hik_eq
          dsimp only
          rw [hbin_k]
          refine ⟨fun hlt ↦ (lt_irrefl _ hlt).elim, fun j ↦ ?_⟩
          have hload0 : binLoadAt st.placed r.arrival st.nextBin j = 0 := by
            rw [binLoadAt_eq_finset_sum]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have := hlt_nb st.placed[x] (List.getElem_mem _)
            omega
          change binLoadAt st.placed r.arrival st.nextBin j + r.size j ≤ 1
          rw [hload0, zero_add]
          exact r.size_le_one j

theorem AnyFitAlgorithm.trace_bin_lt_nextBin {d : ℕ} (A : AnyFitAlgorithm d)
    {R : List (Item d)} (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    {k : ℕ} (hk : k ≤ R.length) {p : Item d × ℕ} (hp : p ∈ (A.trace R k).placed) :
    p.2 < (A.trace R k).nextBin :=
  (A.trace_invariants hsort k hk).1 p hp

theorem AnyFitAlgorithm.trace_bin_nonempty {d : ℕ} (A : AnyFitAlgorithm d)
    {R : List (Item d)} (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    {k : ℕ} (hk : k ≤ R.length) {b : ℕ} (hb : b < (A.trace R k).nextBin) :
    ∃ p ∈ (A.trace R k).placed, p.2 = b :=
  (A.trace_invariants hsort k hk).2.1 b hb

theorem AnyFitAlgorithm.trace_mem_openList_iff {d : ℕ} (A : AnyFitAlgorithm d)
    {R : List (Item d)} (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    {k : ℕ} (hk : k ≤ R.length) (b : ℕ) :
    b ∈ (A.trace R k).openList ↔
      if hk0 : 0 < k then isBinOpenAt (A.trace R k).placed (R[k - 1]'(by omega)).arrival b
      else False :=
  (A.trace_invariants hsort k hk).2.2.1 b

theorem AnyFitAlgorithm.openBinsBefore_mem_iff {d : ℕ} (A : AnyFitAlgorithm d)
    {R : List (Item d)} (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    {k : ℕ} (hk : k < R.length) (b : ℕ) :
    b ∈ openBinsBefore (A.trace R k) R[k] ↔
      isBinOpenAt (A.trace R k).placed R[k].arrival b := by
  classical
  simp only [openBinsBefore, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro hbo
    refine ⟨?_, hbo⟩
    rcases hbo with ⟨p, hp, rfl, hdep⟩
    have hlen := A.trace_placed_length R (le_of_lt hk)
    have hkpos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have : (A.trace R k).placed = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this] at hp
    rw [A.trace_mem_openList_iff hsort (le_of_lt hk) p.2,
      dite_eq_left_of_eq_true (eq_true hkpos)]
    have hprev_le : (R[k - 1]'(by omega)).arrival ≤ R[k].arrival :=
      List.pairwise_iff_getElem.mp hsort (k - 1) k (by omega) hk (by omega)
    exact ⟨p, hp, rfl, lt_of_le_of_lt hprev_le hdep⟩

theorem AnyFitAlgorithm.binOf_lt_nextBin {d : ℕ} (A : AnyFitAlgorithm d)
    {R : List (Item d)} (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (i : Fin R.length) : A.binOf R i < (A.run R).nextBin :=
  A.trace_bin_lt_nextBin hsort le_rfl (List.getElem_mem _)

theorem AnyFitAlgorithm.binLoadAt_eq_finset_items {d : ℕ} (A : AnyFitAlgorithm d)
    (R : List (Item d)) (k : Fin R.length) (b : ℕ) (j : Fin d) :
    binLoadAt (A.trace R k.1).placed R[k].arrival b j =
      ∑ i ∈ (Finset.univ : Finset (Fin R.length)).filter
        (fun i ↦ i.1 < k.1 ∧ A.binOf R i = b ∧ R[k].arrival < R[i].departure), R[i].size j := by
  classical
  rw [binLoadAt_eq_finset_sum]
  have hlenk : (A.trace R k.1).placed.length = k.1 := A.trace_placed_length R (le_of_lt k.2)
  refine Finset.sum_nbij
    (fun x : Fin (A.trace R k.1).placed.length ↦ (⟨x.1, by omega⟩ : Fin R.length))
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hxlt : x.1 < k.1 := by omega
    have hget := A.trace_placed_getElem R (le_of_lt k.2) le_rfl x.1 hxlt
    have hitem := A.trace_placed_item R le_rfl x.1 (by omega)
    refine ⟨hxlt, ?_, ?_⟩
    · change ((A.trace R R.length).placed[x.1]'(by
        rw [A.trace_placed_length R le_rfl]; omega)).2 = b
      rw [hget]
      exact hx.1
    · change R[k].arrival < (R[x.1]'(by omega)).departure
      rw [← hitem, hget]
      exact hx.2
  · intro x₁ _ x₂ _ h
    exact Fin.ext (congrArg (Fin.val : Fin R.length → ℕ) h)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.1, by omega⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have hget := A.trace_placed_getElem R (le_of_lt k.2) le_rfl i.1 hi.1
    have hitem := A.trace_placed_item R le_rfl i.1 i.2
    refine ⟨?_, ?_⟩
    · change ((A.trace R k.1).placed[i.1]'(by omega)).2 = b
      rw [← hget]
      exact hi.2.1
    · change R[k].arrival < ((A.trace R k.1).placed[i.1]'(by omega)).1.departure
      rw [← hget, hitem]
      exact hi.2.2
  · intro x _
    have hxlt : x.1 < k.1 := by omega
    have hget := A.trace_placed_getElem R (le_of_lt k.2) le_rfl x.1 hxlt
    have hitem := A.trace_placed_item R le_rfl x.1 (by omega)
    change ((A.trace R k.1).placed[x.1]'x.2).1.size j = (R[x.1]'(by omega)).size j
    rw [← hget, hitem]

/-- The valid `Packing R` produced by running Any Fit algorithm `A` on a sorted item list `R`. -/
public noncomputable def AnyFitAlgorithm.packing {d : ℕ} (A : AnyFitAlgorithm d)
    {R : List (Item d)} (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) :
    Packing R :=
  Packing.ofStepFeasible R (A.run R).nextBin
    (fun i ↦ ⟨A.binOf R i, A.binOf_lt_nextBin hsort i⟩)
    (fun k j ↦ by
      have hfit := ((A.trace_invariants hsort R.length le_rfl).2.2.2 k k.2).2 j
      rw [A.binLoadAt_eq_finset_items R k (A.binOf R k) j] at hfit
      have hEq : (Finset.univ : Finset (Fin R.length)).filter
          (fun i ↦ i.1 < k.1 ∧ (⟨A.binOf R i, A.binOf_lt_nextBin hsort i⟩ :
            Fin (A.run R).nextBin) = ⟨A.binOf R k, A.binOf_lt_nextBin hsort k⟩ ∧
            R[k].arrival < R[i].departure) =
          (Finset.univ : Finset (Fin R.length)).filter
            (fun i ↦ i.1 < k.1 ∧ A.binOf R i = A.binOf R k ∧
              R[k].arrival < R[i].departure) := by
        ext i
        simp [Fin.ext_iff]
      simpa only [hEq] using hfit)

theorem AnyFitAlgorithm.packing_assign_val {d : ℕ} (A : AnyFitAlgorithm d)
    {R : List (Item d)} (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (i : Fin R.length) : ((A.packing hsort).assign i).1 = A.binOf R i := by
  rfl

theorem AnyFitAlgorithm.packing_numBins {d : ℕ} (A : AnyFitAlgorithm d)
    {R : List (Item d)} (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) :
    (A.packing hsort).numBins = (A.run R).nextBin := by
  rfl

theorem AnyFitAlgorithm.bin_nonempty {d : ℕ} (A : AnyFitAlgorithm d)
    {R : List (Item d)} (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin (A.packing hsort).numBins) :
    (Finset.univ.filter (fun i : Fin R.length ↦ (A.packing hsort).assign i = b)).Nonempty := by
  rcases A.trace_bin_nonempty hsort le_rfl b.2 with ⟨p, hp, hpb⟩
  rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
  have hlen := A.trace_placed_length R le_rfl
  refine ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  ext
  exact hpb

/-- Every bin opened by an Any Fit algorithm is never reopened after closing, so its active set
is a single half-open interval `[min_{r ∈ R_b} a(r), max_{r ∈ R_b} e(r))`. -/
theorem AnyFitAlgorithm.binActiveSet_eq_Ico {d : ℕ} (A : AnyFitAlgorithm d)
    {R : List (Item d)} (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin (A.packing hsort).numBins) :
    let items := Finset.univ.filter (fun i : Fin R.length ↦ (A.packing hsort).assign i = b)
    let hne := A.bin_nonempty hsort b
    (A.packing hsort).binActiveSet b =
      Set.Ico ((items.inf' hne (fun i ↦ R[i].arrival) : ℚ) : ℝ)
              ((items.sup' hne (fun i ↦ R[i].departure) : ℚ) : ℝ) := by
  classical
  intro items hne
  ext t
  rw [Packing.mem_binActiveSet_iff]
  constructor
  · rintro ⟨i, hi, ht⟩
    have himem : i ∈ items := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    refine ⟨le_trans (by exact_mod_cast Finset.inf'_le (fun x : Fin R.length ↦ R[x].arrival) himem)
      ht.1, lt_of_lt_of_le ht.2
        (by exact_mod_cast Finset.le_sup' (fun x : Fin R.length ↦ R[x].departure) himem)⟩
  · rintro ⟨hlo, hhi⟩
    rcases Finset.exists_mem_eq_inf' hne (fun i : Fin R.length ↦ R[i].arrival) with
      ⟨iMin, hiMin, heqMin⟩
    set S := items.filter (fun i : Fin R.length ↦ (R[i].arrival : ℝ) ≤ t)
    have hSne : S.Nonempty := ⟨iMin, Finset.mem_filter.mpr ⟨hiMin, by rw [← heqMin]; exact hlo⟩⟩
    rcases Finset.exists_mem_eq_sup' hSne (fun i : Fin R.length ↦ R[i].departure) with
      ⟨iBest, hiBest, heqBest⟩
    have hiBest_items : iBest ∈ items := (Finset.mem_filter.mp hiBest).1
    have hiBest_arr : (R[iBest].arrival : ℝ) ≤ t := (Finset.mem_filter.mp hiBest).2
    by_cases hlt : t < (R[iBest].departure : ℝ)
    · exact ⟨iBest, (Finset.mem_filter.mp hiBest_items).2, hiBest_arr, hlt⟩
    · exfalso
      have hdep_le : (R[iBest].departure : ℝ) ≤ t := not_lt.mp hlt
      rcases Finset.exists_mem_eq_sup' hne (fun i : Fin R.length ↦ R[i].departure) with
        ⟨iMax, hiMax, heqMax⟩
      set T := items.filter (fun i : Fin R.length ↦ t < (R[i].arrival : ℝ))
      have hTne : T.Nonempty := by
        refine ⟨iMax, Finset.mem_filter.mpr ⟨hiMax, ?_⟩⟩
        by_contra hle_arr
        have hiMax_S : iMax ∈ S := Finset.mem_filter.mpr ⟨hiMax, not_lt.mp hle_arr⟩
        have hle_best : R[iMax].departure ≤ R[iBest].departure := by
          rw [← heqBest]
          exact Finset.le_sup' (fun i : Fin R.length ↦ R[i].departure) hiMax_S
        have : (R[iMax].departure : ℝ) ≤ t := le_trans (by exact_mod_cast hle_best) hdep_le
        rw [heqMax] at hhi
        linarith
      let k : Fin R.length := T.min' hTne
      have hkT : k ∈ T := Finset.min'_mem T hTne
      have hk_items : k ∈ items := (Finset.mem_filter.mp hkT).1
      have hk_arr : t < (R[k].arrival : ℝ) := (Finset.mem_filter.mp hkT).2
      have hk_bin : A.binOf R k = b.1 := congrArg Fin.val (Finset.mem_filter.mp hk_items).2
      have hiMin_lt_k : iMin.1 < k.1 := by
        by_contra hge
        have hle_arr : R[k].arrival ≤ R[iMin].arrival := by
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt'
          · simp [heq]
          · exact List.pairwise_iff_getElem.mp hsort k.1 iMin.1 k.2 iMin.2 hlt'
        have hle_r : (R[k].arrival : ℝ) ≤ (R[iMin].arrival : ℝ) := by exact_mod_cast hle_arr
        have hmin_r : (R[iMin].arrival : ℝ) ≤ t := by rw [← heqMin]; exact hlo
        linarith
      have hb_lt_prev : b.1 < (A.trace R k.1).nextBin := by
        have hget := A.trace_placed_getElem R (le_of_lt k.2) le_rfl iMin.1 hiMin_lt_k
        have hmem : (A.trace R k.1).placed[iMin.1]'(by
            rw [A.trace_placed_length R (le_of_lt k.2)]; omega) ∈ (A.trace R k.1).placed :=
          List.getElem_mem _
        have hlt_nb := A.trace_bin_lt_nextBin hsort (le_of_lt k.2) hmem
        have hiMin_bin : A.binOf R iMin = b.1 := congrArg Fin.val (Finset.mem_filter.mp hiMin).2
        rw [← hget] at hlt_nb
        exact hiMin_bin ▸ hlt_nb
      have hopen_k := ((A.trace_invariants hsort R.length le_rfl).2.2.2 k k.2).1
      rw [hk_bin] at hopen_k
      rcases hopen_k hb_lt_prev with ⟨p, hp, hpb, hdep_gt⟩
      rcases List.getElem_of_mem hp with ⟨j, hj, rfl⟩
      have hlenk := A.trace_placed_length R (le_of_lt k.2)
      have hjlt : j < k.1 := by omega
      have hget := A.trace_placed_getElem R (le_of_lt k.2) le_rfl j hjlt
      have hitem := A.trace_placed_item R le_rfl j (by omega)
      let jFin : Fin R.length := ⟨j, by omega⟩
      have hj_items : jFin ∈ items := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        ext
        change ((A.trace R R.length).placed[j]'(by
          rw [A.trace_placed_length R le_rfl]; omega)).2 = b.1
        rw [hget]
        exact hpb
      have hj_arr_le : (R[jFin].arrival : ℝ) ≤ t := by
        by_contra hgt
        have hjT : jFin ∈ T := Finset.mem_filter.mpr ⟨hj_items, not_le.mp hgt⟩
        have : k ≤ jFin := Finset.min'_le T jFin hjT
        exact Nat.not_le.mpr hjlt this
      have hjS : jFin ∈ S := Finset.mem_filter.mpr ⟨hj_items, hj_arr_le⟩
      have hj_dep_le : R[jFin].departure ≤ R[iBest].departure := by
        rw [← heqBest]
        exact Finset.le_sup' (fun i : Fin R.length ↦ R[i].departure) hjS
      have hdep_eq : ((A.trace R k.1).placed[j]'hj).1.departure = R[jFin].departure := by
        rw [← hget]
        exact congrArg Item.departure hitem
      rw [hdep_eq] at hdep_gt
      have h1 : (R[k].arrival : ℝ) < (R[jFin].departure : ℝ) := by exact_mod_cast hdep_gt
      have h2 : (R[jFin].departure : ℝ) ≤ (R[iBest].departure : ℝ) := by exact_mod_cast hj_dep_le
      linarith

/-! ### Concrete Any Fit Packing Algorithms -/

/-- Move To Front (`MF`): selects the earliest fitting open bin in `L` and moves the used bin
to the front of `L`. -/
public noncomputable def moveToFrontAlg (d : ℕ) : AnyFitAlgorithm d := by
  classical
  exact
    { select := fun openBins s ↦
        (openBins.find? (fun p ↦ decide (∀ j : Fin d, p.2 j + s j ≤ 1))).map Prod.fst
      updateList := fun L b ↦ b :: L.erase b
      select_spec := fun openBins s ↦ by
        cases hfind : openBins.find? (fun p ↦ decide (∀ j : Fin d, p.2 j + s j ≤ 1)) with
        | some p =>
          simp only [Option.map_some]
          have hpred :=
            List.find?_some (p := fun q : ℕ × (Fin d → ℝ) ↦ decide (∀ j : Fin d, q.2 j + s j ≤ 1))
              hfind
          exact ⟨p.2, List.mem_of_find?_eq_some hfind, of_decide_eq_true hpred⟩
        | none =>
          simp only [Option.map_none]
          intro p hp
          have hfalse := List.find?_eq_none.mp hfind p hp
          have hnot : ¬ ∀ j : Fin d, p.2 j + s j ≤ 1 := fun hall ↦
            hfalse (decide_eq_true hall)
          push Not at hnot
          exact hnot
      updateList_mem := fun L b x ↦ by
        simp only [List.mem_cons]
        by_cases hx : x = b
        · simp [hx]
        · simp [hx, List.mem_erase_of_ne hx] }

theorem moveToFrontAlg_select_cons_of_fit {d : ℕ} {b : ℕ} {load : Fin d → ℝ}
    {rest : List (ℕ × (Fin d → ℝ))} {s : Fin d → ℝ}
    (hfit : ∀ j : Fin d, load j + s j ≤ 1) :
    (moveToFrontAlg d).select ((b, load) :: rest) s = some b := by
  classical
  simp [moveToFrontAlg, hfit]

theorem moveToFrontAlg_updateList {d : ℕ} (L : List ℕ) (b : ℕ) :
    (moveToFrontAlg d).updateList L b = b :: L.erase b := by
  rfl

/-- First Fit (`FF`): selects the earliest fitting open bin in `L` and preserves opening order. -/
public noncomputable def firstFitAlg (d : ℕ) : AnyFitAlgorithm d := by
  classical
  exact
    { select := fun openBins s ↦
        (openBins.find? (fun p ↦ decide (∀ j : Fin d, p.2 j + s j ≤ 1))).map Prod.fst
      updateList := fun L b ↦ if b ∈ L then L else L ++ [b]
      select_spec := fun openBins s ↦ by
        cases hfind : openBins.find? (fun p ↦ decide (∀ j : Fin d, p.2 j + s j ≤ 1)) with
        | some p =>
          simp only [Option.map_some]
          have hpred :=
            List.find?_some (p := fun q : ℕ × (Fin d → ℝ) ↦ decide (∀ j : Fin d, q.2 j + s j ≤ 1))
              hfind
          exact ⟨p.2, List.mem_of_find?_eq_some hfind, of_decide_eq_true hpred⟩
        | none =>
          simp only [Option.map_none]
          intro p hp
          have hfalse := List.find?_eq_none.mp hfind p hp
          have hnot : ¬ ∀ j : Fin d, p.2 j + s j ≤ 1 := fun hall ↦
            hfalse (decide_eq_true hall)
          push Not at hnot
          exact hnot
      updateList_mem := fun L b x ↦ by
        by_cases hb : b ∈ L
        · simp only [hb, ite_true]
          exact ⟨Or.inr, fun h ↦ h.elim (fun hxb ↦ hxb ▸ hb) id⟩
        · simp [hb, or_comm] }

theorem firstFitAlg_updateList {d : ℕ} (L : List ℕ) (b : ℕ) :
    (firstFitAlg d).updateList L b = if b ∈ L then L else L ++ [b] := by
  rfl

/-- If First Fit selects bin `b` (or `none`) from a `Nodup`-ID list `openBins`, then every bin
appearing strictly before `b` in `openBins` (or every bin, if `none`) cannot accommodate `s`. -/
theorem firstFitAlg_select_not_fit_before {d : ℕ} (openBins : List (ℕ × (Fin d → ℝ)))
    (s : Fin d → ℝ) (hnd : (openBins.map Prod.fst).Nodup) :
    match (firstFitAlg d).select openBins s with
    | some b => ∀ (i j : ℕ) (hi : i < openBins.length) (hj : j < openBins.length),
        i < j → openBins[j].1 = b → ∃ c : Fin d, 1 < openBins[i].2 c + s c
    | none => ∀ p ∈ openBins, ∃ c : Fin d, 1 < p.2 c + s c := by
  classical
  cases hfind : openBins.find? (fun p ↦ decide (∀ c : Fin d, p.2 c + s c ≤ 1)) with
  | none =>
    simp only [firstFitAlg, hfind, Option.map_none]
    intro p hp
    have hfalse := List.find?_eq_none.mp hfind p hp
    have hnot : ¬ ∀ c : Fin d, p.2 c + s c ≤ 1 := fun hall ↦ hfalse (decide_eq_true hall)
    push Not at hnot
    exact hnot
  | some p =>
    simp only [firstFitAlg, hfind, Option.map_some]
    intro i j hi hj hij hjb
    by_contra hfit
    push Not at hfit
    have hex : ∀ (l : List (ℕ × (Fin d → ℝ))) (i' : ℕ) (hi' : i' < l.length),
        l.find? (fun q ↦ decide (∀ c : Fin d, q.2 c + s c ≤ 1)) = some p →
        (∀ c : Fin d, l[i'].2 c + s c ≤ 1) →
        ∃ k ≤ i', ∃ hk : k < l.length, l[k] = p := by
      intro l
      induction l with
      | nil => intro _ hi'; exact (Nat.not_lt_zero _ hi').elim
      | cons x xs ih =>
        intro i' hi' hfl hfit'
        rw [List.find?_cons] at hfl
        cases hdec : decide (∀ c : Fin d, x.2 c + s c ≤ 1)
        · rw [hdec] at hfl
          dsimp only at hfl
          cases i' with
          | zero =>
            exact (Bool.false_ne_true (hdec.symm.trans (decide_eq_true hfit'))).elim
          | succ i'' =>
            rcases ih i'' (Nat.lt_of_succ_lt_succ hi') hfl hfit' with ⟨k, hki, hklen, hkeq⟩
            exact ⟨k + 1, Nat.succ_le_succ hki, Nat.succ_lt_succ hklen, hkeq⟩
        · rw [hdec] at hfl
          simp only [Option.some.injEq] at hfl
          exact ⟨0, Nat.zero_le _, Nat.zero_lt_succ _, hfl⟩
    rcases hex openBins i hi hfind hfit with ⟨k, hki, hklen, hkeq⟩
    have hkj : k < j := lt_of_le_of_lt hki hij
    have hEq_id : (openBins.map Prod.fst)[k]'(by simp [hklen]) =
        (openBins.map Prod.fst)[j]'(by simp [hj]) := by
      simp only [List.getElem_map, hkeq, hjb]
    have hkj_eq : k = j := (List.Nodup.getElem_inj_iff hnd).mp hEq_id
    omega

/-- Load function options for Best Fit (Section 2.2): `L_∞` max load. -/
@[expose]
public noncomputable def maxLoad {d : ℕ} (v : Fin d → ℝ) : ℝ := ‖v‖

/-- Load function options for Best Fit (Section 2.2): `L_1` sum of loads. -/
@[expose]
public def sumLoad {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ j : Fin d, |v j|

/-- Load function options for Best Fit (Section 2.2): `L_p` norm of load (`p ≥ 1`). -/
@[expose]
public noncomputable def lpLoad {d : ℕ} (p : ℝ) (v : Fin d → ℝ) : ℝ :=
  (∑ j : Fin d, |v j| ^ p) ^ (1 / p)

theorem maxLoad_strictMono_const {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    maxLoad (fun _ : Fin d ↦ a) < maxLoad (fun _ : Fin d ↦ b) := by
  have hle : maxLoad (fun _ : Fin d ↦ a) ≤ a := by
    rw [maxLoad, pi_norm_le_iff_of_nonneg ha]
    intro _
    simp [Real.norm_eq_abs, abs_of_nonneg ha]
  have hge : b ≤ maxLoad (fun _ : Fin d ↦ b) :=
    coord_le_norm_of_nonneg (fun _ ↦ le_trans ha (le_of_lt hab)) ⟨0, by omega⟩
  linarith

theorem sumLoad_strictMono_const {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    sumLoad (fun _ : Fin d ↦ a) < sumLoad (fun _ : Fin d ↦ b) := by
  simp only [sumLoad, abs_of_nonneg ha, abs_of_nonneg (le_trans ha (le_of_lt hab)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_lt_mul_of_pos_left hab (by exact_mod_cast (by omega : 0 < d))

theorem lpLoad_strictMono_const {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    lpLoad p (fun _ : Fin d ↦ a) < lpLoad p (fun _ : Fin d ↦ b) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h1p : 0 < 1 / p := div_pos zero_lt_one hp
  simp only [lpLoad, abs_of_nonneg ha, abs_of_nonneg (le_trans ha (le_of_lt hab)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply Real.rpow_lt_rpow (mul_nonneg (le_of_lt hdpos) (Real.rpow_nonneg ha p)) _ h1p
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha hab hp) hdpos

/-- Predicate characterizing Best Fit algorithms with respect to a load function `w`:
whenever some open bin fits `s`, `select` chooses a fitting open bin maximizing `w`. -/
@[expose]
public def IsBestFit {d : ℕ} (w : (Fin d → ℝ) → ℝ) (A : AnyFitAlgorithm d) : Prop :=
  ∀ (openBins : List (ℕ × (Fin d → ℝ))) (s : Fin d → ℝ) (b : ℕ),
    A.select openBins s = some b →
    ∃ load, (b, load) ∈ openBins ∧ (∀ j : Fin d, load j + s j ≤ 1) ∧
      ∀ p ∈ openBins, (∀ j : Fin d, p.2 j + s j ≤ 1) → w p.2 ≤ w load

private noncomputable def selectMaxLoad {d : ℕ} (w : (Fin d → ℝ) → ℝ) :
    List (ℕ × (Fin d → ℝ)) → Option (ℕ × (Fin d → ℝ))
  | [] => none
  | p :: ps => by
    classical
    exact match selectMaxLoad w ps with
      | none => some p
      | some q => if w q.2 ≤ w p.2 then some p else some q

private theorem selectMaxLoad_none_iff {d : ℕ} (w : (Fin d → ℝ) → ℝ)
    (l : List (ℕ × (Fin d → ℝ))) : selectMaxLoad w l = none ↔ l = [] := by
  cases l with
  | nil => simp [selectMaxLoad]
  | cons p ps =>
    simp only [selectMaxLoad, List.cons_ne_nil, iff_false]
    cases selectMaxLoad w ps with
    | none => simp
    | some q => dsimp only; split_ifs <;> simp

private theorem selectMaxLoad_spec {d : ℕ} (w : (Fin d → ℝ) → ℝ)
    (l : List (ℕ × (Fin d → ℝ))) (p : ℕ × (Fin d → ℝ))
    (h : selectMaxLoad w l = some p) :
    p ∈ l ∧ ∀ q ∈ l, w q.2 ≤ w p.2 := by
  induction l generalizing p with
  | nil => simp [selectMaxLoad] at h
  | cons a as ih =>
    simp only [selectMaxLoad] at h
    cases hrec : selectMaxLoad w as with
    | none =>
      rw [hrec] at h
      simp only [Option.some.injEq] at h
      subst h
      have has : as = [] := (selectMaxLoad_none_iff w as).mp hrec
      subst has
      exact ⟨List.mem_singleton_self _, fun q hq ↦ by
        simp only [List.mem_singleton] at hq; rw [hq]⟩
    | some b =>
      rw [hrec] at h
      dsimp only at h
      obtain ⟨hbmem, hbmax⟩ := ih b hrec
      split_ifs at h with hle
      · simp only [Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_self, fun q hq ↦ ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqas
        · exact le_rfl
        · exact le_trans (hbmax q hqas) hle
      · simp only [Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_of_mem a hbmem, fun q hq ↦ ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqas
        · exact le_of_lt (not_le.mp hle)
        · exact hbmax q hqas

/-- Concrete Best Fit Any Fit algorithm (`bestFitAlg d w`) for any load function `w`. -/
public noncomputable def bestFitAlg (d : ℕ) (w : (Fin d → ℝ) → ℝ) : AnyFitAlgorithm d := by
  classical
  exact
    { select := fun openBins s ↦
        (selectMaxLoad w (openBins.filter (fun p ↦ decide (∀ j : Fin d, p.2 j + s j ≤ 1)))).map
          Prod.fst
      updateList := fun L b ↦ if b ∈ L then L else L ++ [b]
      select_spec := fun openBins s ↦ by
        set filt := openBins.filter (fun p ↦ decide (∀ j : Fin d, p.2 j + s j ≤ 1))
        cases hsel : selectMaxLoad w filt with
        | some p =>
          simp only [Option.map_some]
          have hmem := (selectMaxLoad_spec w filt p hsel).1
          rw [List.mem_filter] at hmem
          exact ⟨p.2, hmem.1, of_decide_eq_true hmem.2⟩
        | none =>
          simp only [Option.map_none]
          have hemp : filt = [] := (selectMaxLoad_none_iff w filt).mp hsel
          intro p hp
          by_contra hall
          push Not at hall
          have hmem : p ∈ filt := List.mem_filter.mpr ⟨hp, decide_eq_true hall⟩
          rw [hemp] at hmem
          exact List.not_mem_nil hmem
      updateList_mem := fun L b x ↦ by
        by_cases hb : b ∈ L
        · simp only [hb, ite_true]
          exact ⟨Or.inr, fun h ↦ h.elim (fun hxb ↦ hxb ▸ hb) id⟩
        · simp [hb, or_comm] }

/-- `bestFitAlg d w` satisfies `IsBestFit w`. -/
theorem isBestFit_bestFitAlg (d : ℕ) (w : (Fin d → ℝ) → ℝ) :
    IsBestFit w (bestFitAlg d w) := by
  classical
  intro openBins s b hb
  simp only [bestFitAlg] at hb
  set filt := openBins.filter (fun p ↦ decide (∀ j : Fin d, p.2 j + s j ≤ 1))
  cases hsel : selectMaxLoad w filt with
  | none =>
    rw [hsel] at hb
    simp at hb
  | some p =>
    rw [hsel] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    subst hb
    obtain ⟨hmem, hmax⟩ := selectMaxLoad_spec w filt p hsel
    rw [List.mem_filter] at hmem
    refine ⟨p.2, hmem.1, of_decide_eq_true hmem.2, fun q hq hfit ↦ ?_⟩
    exact hmax q (List.mem_filter.mpr ⟨hq, decide_eq_true hfit⟩)

/-! ### Competitive Ratio Definitions -/

/-- An Any Fit algorithm `A` is `α`-competitive for `d`-dimensional DVBP with duration ratio
bound `μ` if `cost(A, R) ≤ α * opt(R)` for every valid instance `R`. -/
@[expose]
public def IsCompetitive {d : ℕ} (A : AnyFitAlgorithm d) (μ : ℚ) (α : ℝ) : Prop :=
  ∀ (R : List (Item d)) (hR : IsValidInstance d μ R), (A.packing hR.1).cost ≤ α * opt R

/-- Normalized-instance competitiveness: `cost(A, R) ≤ α * opt(R)` on all normalized instances
(`min duration = 1`, `max duration = μ`, connected active span `[0, span R)`). -/
@[expose]
public def IsCompetitiveNormalized {d : ℕ} (A : AnyFitAlgorithm d) (μ : ℚ) (α : ℝ) : Prop :=
  ∀ (R : List (Item d)) (hR : IsNormalizedInstance d μ R),
    (A.packing hR.1.1).cost ≤ α * opt R

theorem IsCompetitive.toNormalized {d : ℕ} {A : AnyFitAlgorithm d} {μ : ℚ} {α : ℝ}
    (h : IsCompetitive A μ α) : IsCompetitiveNormalized A μ α :=
  fun R hR ↦ h R hR.1

end Papers.arxiv_2304_08648
