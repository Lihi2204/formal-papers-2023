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

public import Papers.arxiv_2304_08648.Algorithms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Next Fit Upper Bound for Dynamic Vector Bin Packing

This module formalizes Section 5 (`sec:nf`, Theorem 3 / `thm:ub-nextfit`) of Murhekar, Arbour,
Mai, and Rao, *"Dynamic Vector Bin Packing for Online Resource Allocation in the Cloud"*
(`arXiv:2304.08648`).

## Main definitions

- `NextFitState`, `nextFitStep`, `nextFitTrace`, `nextFitRun`, `nextFitBinOf`, `nextFitPacking`:
  formal model of the Next Fit algorithm maintaining a single current bin.
- `IsNextFitCompetitive`, `IsNextFitCompetitiveNormalized`: competitive ratio predicates for
  Next Fit.
- `nfBinItems`, `nfOpenTime`, `nfCloseTime`, `nfReleaseTime`, `nfPSet`, `nfQSet`: usage-interval
  decomposition `I_b = P_b ∪ Q_b` into current-bin and post-release intervals.

## Main results

- `nextFit_binActiveSet_eq_Ico`: every Next Fit bin has usage interval `[I_b^-, I_b^+)`.
- `nf_P_sum_le_span`: `∑_b ℓ(P_b) ≤ span R ≤ opt R` (corrected inequality for Equation (10)).
- `nf_P_sum_lt_span_counterexample`: concrete 2-item normalized instance witnessing strict
  inequality `∑_b ℓ(P_b) < span R` (see `README.md`, Formalization Notes).
- `nf_Q_sum_le`: `∑_b ℓ(Q_b) ≤ 2 * μ * d * opt R`.
- `thm_ub_nextfit`: Theorem 3 (`thm:ub-nextfit`), Next Fit is `(2 * μ * d + 1)`-competitive.
-/

public section

namespace Papers.arxiv_2304_08648

open MeasureTheory Set
open scoped BigOperators

/-! ### Next Fit Algorithm Model -/

/-- Execution state of the Next Fit algorithm, maintaining at most one current bin. -/
public structure NextFitState (d : ℕ) where
  /-- Current active bin ID (`none` before the first item arrives). -/
  currentBin : Option ℕ
  /-- Next fresh bin ID (total number of bins opened so far). -/
  nextBin : ℕ
  /-- Placed `(item, binId)` pairs in arrival order. -/
  placed : List (Item d × ℕ)

/-- One arrival step of Next Fit on item `r`: pack into `currentBin` if it is still open and can
accommodate `r`, otherwise release it and open a fresh current bin `nextBin`. -/
public noncomputable def nextFitStep {d : ℕ} (st : NextFitState d) (r : Item d) :
    NextFitState d := by
  classical
  exact match st.currentBin with
    | some b =>
      if isBinOpenAt st.placed r.arrival b ∧
          ∀ j : Fin d, binLoadAt st.placed r.arrival b j + r.size j ≤ 1 then
        { currentBin := some b
          nextBin := st.nextBin
          placed := st.placed ++ [(r, b)] }
      else
        { currentBin := some st.nextBin
          nextBin := st.nextBin + 1
          placed := st.placed ++ [(r, st.nextBin)] }
    | none =>
      { currentBin := some st.nextBin
        nextBin := st.nextBin + 1
        placed := st.placed ++ [(r, st.nextBin)] }

/-- Trace of Next Fit after processing the first `k` items of `R`. -/
public noncomputable def nextFitTrace {d : ℕ} (R : List (Item d)) : ℕ → NextFitState d
  | 0 => { currentBin := none, nextBin := 0, placed := [] }
  | k + 1 =>
    if h : k < R.length then nextFitStep (nextFitTrace R k) R[k]
    else nextFitTrace R k

/-- Final state of Next Fit on item list `R`. -/
public noncomputable def nextFitRun {d : ℕ} (R : List (Item d)) : NextFitState d :=
  nextFitTrace R R.length

/-- Bin ID assigned by Next Fit to item `i`. -/
public noncomputable def nextFitBinOf {d : ℕ} (R : List (Item d)) (i : Fin R.length) : ℕ := by
  classical
  let st := nextFitTrace R i.1
  exact match st.currentBin with
    | some b =>
      if isBinOpenAt st.placed R[i].arrival b ∧
          ∀ j : Fin d, binLoadAt st.placed R[i].arrival b j + R[i].size j ≤ 1 then
        b
      else st.nextBin
    | none => st.nextBin

/-! ### Trace Invariants for Next Fit -/

theorem nextFitTrace_zero {d : ℕ} (R : List (Item d)) :
    nextFitTrace R 0 = { currentBin := none, nextBin := 0, placed := [] } := by rfl

theorem nextFitRun_eq_trace {d : ℕ} (R : List (Item d)) :
    nextFitRun R = nextFitTrace R R.length := by rfl

theorem nextFitBinOf_of_currentBin_none {d : ℕ} (R : List (Item d)) (i : Fin R.length)
    (hcur : (nextFitTrace R i.1).currentBin = none) :
    nextFitBinOf R i = (nextFitTrace R i.1).nextBin := by
  classical
  simp [nextFitBinOf, hcur]

theorem nextFitBinOf_of_currentBin_some_fit {d : ℕ} (R : List (Item d)) (i : Fin R.length)
    {b : ℕ} (hcur : (nextFitTrace R i.1).currentBin = some b)
    (hopen : isBinOpenAt (nextFitTrace R i.1).placed R[i].arrival b)
    (hfit : ∀ j : Fin d,
      binLoadAt (nextFitTrace R i.1).placed R[i].arrival b j + R[i].size j ≤ 1) :
    nextFitBinOf R i = b := by
  classical
  unfold nextFitBinOf
  dsimp only
  rw [hcur]
  exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hopen, hfit⟩).elim

theorem nextFitBinOf_of_currentBin_some_not_fit {d : ℕ} (R : List (Item d)) (i : Fin R.length)
    {b : ℕ} (hcur : (nextFitTrace R i.1).currentBin = some b)
    (hnot : ¬ (isBinOpenAt (nextFitTrace R i.1).placed R[i].arrival b ∧
      ∀ j : Fin d, binLoadAt (nextFitTrace R i.1).placed R[i].arrival b j + R[i].size j ≤ 1)) :
    nextFitBinOf R i = (nextFitTrace R i.1).nextBin := by
  classical
  unfold nextFitBinOf
  dsimp only
  rw [hcur]
  exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim

theorem nextFitTrace_succ_of_lt {d : ℕ} (R : List (Item d)) {k : ℕ} (hk : k < R.length) :
    nextFitTrace R (k + 1) = nextFitStep (nextFitTrace R k) R[k] := by
  simp [nextFitTrace, hk]

theorem nextFitStep_placed {d : ℕ} (st : NextFitState d) (r : Item d) :
    ∃ b, (nextFitStep st r).placed = st.placed ++ [(r, b)] := by
  classical
  unfold nextFitStep
  cases st.currentBin with
  | none => exact ⟨st.nextBin, rfl⟩
  | some b =>
    dsimp only
    split_ifs
    · exact ⟨b, rfl⟩
    · exact ⟨st.nextBin, rfl⟩

theorem nextFitTrace_placed_succ {d : ℕ} (R : List (Item d)) (i : Fin R.length) :
    (nextFitTrace R (i.1 + 1)).placed =
      (nextFitTrace R i.1).placed ++ [(R[i], nextFitBinOf R i)] := by
  classical
  rw [nextFitTrace_succ_of_lt R i.2]
  unfold nextFitStep nextFitBinOf
  dsimp only
  cases (nextFitTrace R i.1).currentBin with
  | none => rfl
  | some b =>
    dsimp only
    by_cases hfit : isBinOpenAt (nextFitTrace R i.1).placed R[i].arrival b ∧
        ∀ j : Fin d, binLoadAt (nextFitTrace R i.1).placed R[i].arrival b j + R[i].size j ≤ 1
    · have hfit' : isBinOpenAt (nextFitTrace R i.1).placed R[i.1].arrival b ∧
          ∀ j : Fin d, binLoadAt (nextFitTrace R i.1).placed R[i.1].arrival b j +
            R[i.1].size j ≤ 1 := hfit
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hfit').elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hfit).elim)]
      rfl
    · have hfit' : ¬ (isBinOpenAt (nextFitTrace R i.1).placed R[i.1].arrival b ∧
          ∀ j : Fin d, binLoadAt (nextFitTrace R i.1).placed R[i.1].arrival b j +
            R[i.1].size j ≤ 1) := hfit
      rw [ite_eq_right_iff.mpr (fun h ↦ (hfit' h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hfit h).elim)]
      rfl

theorem nextFitTrace_placed_length {d : ℕ} (R : List (Item d)) {k : ℕ} (hk : k ≤ R.length) :
    (nextFitTrace R k).placed.length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hklt : k < R.length := Nat.lt_of_succ_le hk
    rw [nextFitTrace_placed_succ R ⟨k, hklt⟩, List.length_append, List.length_singleton,
      ih (Nat.le_of_succ_le hk)]

theorem nextFitTrace_placed_prefix {d : ℕ} (R : List (Item d)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ∃ rest, (nextFitTrace R k₂).placed = (nextFitTrace R k₁).placed ++ rest := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.eq_zero_of_le_zero h
    exact ⟨[], by simp⟩
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact ⟨[], by simp⟩
    · rcases ih (Nat.le_of_lt_succ hlt) with ⟨rest, hrest⟩
      by_cases hk : k < R.length
      · rw [nextFitTrace_succ_of_lt R hk]
        rcases nextFitStep_placed (nextFitTrace R k) R[k] with ⟨b, hb⟩
        exact ⟨rest ++ [(R[k], b)], by rw [hb, hrest, List.append_assoc]⟩
      · simp only [nextFitTrace, hk, ↓reduceDIte]
        exact ⟨rest, hrest⟩

theorem nextFitTrace_placed_getElem {d : ℕ} (R : List (Item d)) {k₁ k₂ : ℕ}
    (hk₂ : k₂ ≤ R.length) (h : k₁ ≤ k₂) (i : ℕ) (hi : i < k₁) :
    (nextFitTrace R k₁).placed[i]'(by
      rw [nextFitTrace_placed_length R (le_trans h hk₂)]; exact hi) =
    (nextFitTrace R k₂).placed[i]'(by
      rw [nextFitTrace_placed_length R hk₂]; exact lt_of_lt_of_le hi h) := by
  rcases nextFitTrace_placed_prefix R h with ⟨rest, hrest⟩
  have hlen : i < (nextFitTrace R k₁).placed.length := by
    rw [nextFitTrace_placed_length R (le_trans h hk₂)]
    exact hi
  simp only [hrest, List.getElem_append_left hlen]

theorem nextFitTrace_placed_item {d : ℕ} (R : List (Item d)) {k : ℕ} (hk : k ≤ R.length)
    (i : ℕ) (hi : i < k) :
    ((nextFitTrace R k).placed[i]'(by rw [nextFitTrace_placed_length R hk]; exact hi)).1 =
      R[i]'(lt_of_lt_of_le hi hk) := by
  have hi_lt : i < R.length := lt_of_lt_of_le hi hk
  have h1 := nextFitTrace_placed_getElem R hk (Nat.succ_le_of_lt hi) i (Nat.lt_succ_self i)
  rw [← h1]
  have hsucc := nextFitTrace_placed_succ R ⟨i, hi_lt⟩
  have hlen : (nextFitTrace R i).placed.length = i :=
    nextFitTrace_placed_length R (le_of_lt hi_lt)
  simp only [hsucc]
  rw [List.getElem_append_right (le_of_eq hlen)]
  simp [hlen]

theorem nextFitBinOf_eq_trace_placed {d : ℕ} (R : List (Item d)) (i : Fin R.length) :
    nextFitBinOf R i =
      ((nextFitTrace R R.length).placed[i.1]'(by
        rw [nextFitTrace_placed_length R le_rfl]
        exact i.2)).2 := by
  have h1 := nextFitTrace_placed_getElem R le_rfl (Nat.succ_le_of_lt i.2) i.1 (Nat.lt_succ_self i.1)
  rw [← h1]
  have hsucc := nextFitTrace_placed_succ R i
  have hlen : (nextFitTrace R i.1).placed.length = i.1 :=
    nextFitTrace_placed_length R (le_of_lt i.2)
  simp only [hsucc]
  rw [List.getElem_append_right (le_of_eq hlen)]
  simp [hlen]

private theorem nextFitTrace_state_invariants {d : ℕ} (R : List (Item d)) (k : ℕ) :
    (((nextFitTrace R k).nextBin = 0 ∧ (nextFitTrace R k).currentBin = none) ∨
      (0 < (nextFitTrace R k).nextBin ∧
        (nextFitTrace R k).currentBin = some ((nextFitTrace R k).nextBin - 1))) ∧
    (∀ p ∈ (nextFitTrace R k).placed, p.2 < (nextFitTrace R k).nextBin) ∧
    (∀ b < (nextFitTrace R k).nextBin, ∃ p ∈ (nextFitTrace R k).placed, p.2 = b) := by
  induction k with
  | zero =>
    exact ⟨Or.inl ⟨rfl, rfl⟩, fun p hp ↦ (List.not_mem_nil hp).elim,
      fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
  | succ k ih =>
    rcases ih with ⟨hcur, hlt, hsurj⟩
    by_cases hk : k < R.length
    · rw [nextFitTrace_succ_of_lt R hk]
      classical
      unfold nextFitStep
      rcases hcur with ⟨h0, hnone⟩ | ⟨hpos, hsome⟩
      · rw [hnone, h0]
        dsimp only
        refine ⟨Or.inr ⟨Nat.zero_lt_one, rfl⟩, ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · have hlt0 := hlt p hp1
            omega
          · simp only [List.mem_singleton] at hp2
            subst hp2
            exact Nat.zero_lt_one
        · intro b hb
          have hb0 : b = 0 := Nat.lt_one_iff.mp hb
          exact ⟨(R[k], 0), List.mem_append_right _ (List.mem_singleton.mpr rfl), hb0.symm⟩
      · rw [hsome]
        dsimp only
        split_ifs with hfit
        · refine ⟨Or.inr ⟨hpos, rfl⟩, ?_, ?_⟩
          · intro p hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact hlt p hp1
            · simp only [List.mem_singleton] at hp2
              subst hp2
              exact Nat.sub_lt hpos Nat.zero_lt_one
          · intro b hb
            rcases hsurj b hb with ⟨p, hp, rfl⟩
            exact ⟨p, List.mem_append_left _ hp, rfl⟩
        · refine ⟨Or.inr ⟨Nat.succ_pos _, by simp⟩, ?_, ?_⟩
          · intro p hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact lt_trans (hlt p hp1) (Nat.lt_succ_self _)
            · simp only [List.mem_singleton] at hp2
              subst hp2
              exact Nat.lt_succ_self _
          · intro b hb
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb1 | rfl
            · rcases hsurj b hb1 with ⟨p, hp, rfl⟩
              exact ⟨p, List.mem_append_left _ hp, rfl⟩
            · exact ⟨(R[k], (nextFitTrace R k).nextBin),
                List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
    · simp only [nextFitTrace, hk, ↓reduceDIte]
      exact ⟨hcur, hlt, hsurj⟩

theorem nextFitTrace_currentBin_of_pos {d : ℕ} (R : List (Item d)) {k : ℕ}
    (hpos : 0 < (nextFitTrace R k).nextBin) :
    (nextFitTrace R k).currentBin = some ((nextFitTrace R k).nextBin - 1) := by
  rcases (nextFitTrace_state_invariants R k).1 with ⟨h0, _⟩ | ⟨_, hsome⟩
  · omega
  · exact hsome

theorem nextFitTrace_bin_lt_nextBin {d : ℕ} (R : List (Item d)) (k : ℕ)
    {p : Item d × ℕ} (hp : p ∈ (nextFitTrace R k).placed) :
    p.2 < (nextFitTrace R k).nextBin :=
  (nextFitTrace_state_invariants R k).2.1 p hp

theorem nextFitTrace_nextBin_mono {d : ℕ} (R : List (Item d)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (nextFitTrace R k₁).nextBin ≤ (nextFitTrace R k₂).nextBin := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.eq_zero_of_le_zero h
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · refine le_trans (ih (Nat.le_of_lt_succ hlt)) ?_
      by_cases hk : k < R.length
      · rw [nextFitTrace_succ_of_lt R hk]
        classical
        unfold nextFitStep
        cases (nextFitTrace R k).currentBin with
        | none => exact Nat.le_succ _
        | some b =>
          dsimp only
          split_ifs
          · exact le_rfl
          · exact Nat.le_succ _
      · simp only [nextFitTrace, hk, ↓reduceDIte, le_rfl]

theorem nextFitBinOf_eq_nextBin_sub_one {d : ℕ} (R : List (Item d)) (i : Fin R.length) :
    nextFitBinOf R i = (nextFitTrace R (i.1 + 1)).nextBin - 1 ∧
      0 < (nextFitTrace R (i.1 + 1)).nextBin := by
  classical
  rw [nextFitTrace_succ_of_lt R i.2]
  unfold nextFitStep nextFitBinOf
  dsimp only
  rcases (nextFitTrace_state_invariants R i.1).1 with ⟨h0, hnone⟩ | ⟨hpos, hsome⟩
  · rw [hnone, h0]
    exact ⟨rfl, Nat.zero_lt_one⟩
  · rw [hsome]
    dsimp only
    by_cases hfit : isBinOpenAt (nextFitTrace R i.1).placed R[i].arrival
        ((nextFitTrace R i.1).nextBin - 1) ∧
        ∀ j : Fin d, binLoadAt (nextFitTrace R i.1).placed R[i].arrival
          ((nextFitTrace R i.1).nextBin - 1) j + R[i].size j ≤ 1
    · have hfit' : isBinOpenAt (nextFitTrace R i.1).placed R[i.1].arrival
          ((nextFitTrace R i.1).nextBin - 1) ∧
          ∀ j : Fin d, binLoadAt (nextFitTrace R i.1).placed R[i.1].arrival
            ((nextFitTrace R i.1).nextBin - 1) j + R[i.1].size j ≤ 1 := hfit
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hfit).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hfit').elim)]
      exact ⟨rfl, hpos⟩
    · have hfit' : ¬ (isBinOpenAt (nextFitTrace R i.1).placed R[i.1].arrival
          ((nextFitTrace R i.1).nextBin - 1) ∧
          ∀ j : Fin d, binLoadAt (nextFitTrace R i.1).placed R[i.1].arrival
            ((nextFitTrace R i.1).nextBin - 1) j + R[i.1].size j ≤ 1) := hfit
      rw [ite_eq_right_iff.mpr (fun h ↦ (hfit h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hfit' h).elim)]
      exact ⟨by simp, Nat.succ_pos _⟩

theorem nextFitBinOf_mono {d : ℕ} (R : List (Item d)) {i j : Fin R.length} (hij : i ≤ j) :
    nextFitBinOf R i ≤ nextFitBinOf R j := by
  have hi := (nextFitBinOf_eq_nextBin_sub_one R i).1
  have hj := (nextFitBinOf_eq_nextBin_sub_one R j).1
  rw [hi, hj]
  exact Nat.sub_le_sub_right (nextFitTrace_nextBin_mono R (Nat.succ_le_succ hij)) 1

theorem nextFitBinOf_lt_nextBin {d : ℕ} (R : List (Item d)) (i : Fin R.length) :
    nextFitBinOf R i < (nextFitRun R).nextBin := by
  rw [nextFitBinOf_eq_trace_placed R i]
  exact nextFitTrace_bin_lt_nextBin R R.length (List.getElem_mem _)

private theorem nextFit_step_feasible {d : ℕ} (R : List (Item d)) (k : Fin R.length) (j : Fin d) :
    (∑ i ∈ (Finset.univ : Finset (Fin R.length)).filter
      (fun i ↦ i.1 < k.1 ∧ nextFitBinOf R i = nextFitBinOf R k ∧
        R[k].arrival < R[i].departure), R[i].size j) + R[k].size j ≤ 1 := by
  classical
  have hload : binLoadAt (nextFitTrace R k.1).placed R[k].arrival (nextFitBinOf R k) j =
      ∑ i ∈ (Finset.univ : Finset (Fin R.length)).filter
        (fun i ↦ i.1 < k.1 ∧ nextFitBinOf R i = nextFitBinOf R k ∧
          R[k].arrival < R[i].departure), R[i].size j := by
    rw [binLoadAt_eq_finset_sum]
    have hlen : (nextFitTrace R k.1).placed.length = k.1 :=
      nextFitTrace_placed_length R (le_of_lt k.2)
    refine Finset.sum_nbij (fun u ↦ ⟨u.1, by omega⟩) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hult : u.1 < k.1 := by omega
      have hget := nextFitTrace_placed_getElem R le_rfl (le_of_lt k.2) u.1 hult
      have hitem := nextFitTrace_placed_item R (le_of_lt k.2) u.1 hult
      refine ⟨hult, ?_, ?_⟩
      · rw [nextFitBinOf_eq_trace_placed]
        change ((nextFitTrace R R.length).placed[u.1]'(by
          rw [nextFitTrace_placed_length R le_rfl]; exact lt_trans hult k.2)).2 = _
        rw [← hget]
        exact hu.1
      · have hu2 : R[k].arrival < ((nextFitTrace R k.1).placed[u.1]'(by omega)).1.departure := hu.2
        rwa [hitem] at hu2
    · intro u₁ _ u₂ _ h
      dsimp only at h
      exact Fin.ext (Fin.mk.inj h)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      let u : Fin (nextFitTrace R k.1).placed.length := ⟨i.1, by omega⟩
      refine ⟨u, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hget := nextFitTrace_placed_getElem R le_rfl (le_of_lt k.2) i.1 hi.1
      have hitem := nextFitTrace_placed_item R (le_of_lt k.2) i.1 hi.1
      refine ⟨?_, ?_⟩
      · have hb := nextFitBinOf_eq_trace_placed R i
        rw [← hi.2.1, hb]
        exact congrArg Prod.snd hget
      · change R[k].arrival < ((nextFitTrace R k.1).placed[i.1]'(by omega)).1.departure
        rw [hitem]
        exact hi.2.2
    · intro u _
      exact congrArg (fun r : Item d ↦ r.size j)
        (nextFitTrace_placed_item R (le_of_lt k.2) u.1 (by omega))
  rw [← hload]
  unfold nextFitBinOf
  dsimp only
  cases hcur : (nextFitTrace R k.1).currentBin with
  | none =>
    have hzero : binLoadAt (nextFitTrace R k.1).placed R[k].arrival
        (nextFitTrace R k.1).nextBin j = 0 := by
      rw [binLoadAt_eq_finset_sum]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hlt := nextFitTrace_bin_lt_nextBin R k.1 (List.getElem_mem u.2)
      exact (ne_of_lt hlt (Finset.mem_filter.mp hu).2.1).elim
    rw [hzero, zero_add]
    exact R[k].size_le_one j
  | some b =>
    dsimp only
    split_ifs with hfit
    · exact hfit.2 j
    · have hzero : binLoadAt (nextFitTrace R k.1).placed R[k].arrival
          (nextFitTrace R k.1).nextBin j = 0 := by
        rw [binLoadAt_eq_finset_sum]
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hlt := nextFitTrace_bin_lt_nextBin R k.1 (List.getElem_mem u.2)
        exact (ne_of_lt hlt (Finset.mem_filter.mp hu).2.1).elim
      rw [hzero, zero_add]
      exact R[k].size_le_one j

/-- The valid packing produced by Next Fit on item list `R`. -/
public noncomputable def nextFitPacking {d : ℕ} (R : List (Item d)) : Packing R :=
  Packing.ofStepFeasible R (nextFitRun R).nextBin
    (fun i ↦ ⟨nextFitBinOf R i, nextFitBinOf_lt_nextBin R i⟩)
    (fun k j ↦ by
      have h := nextFit_step_feasible R k j
      convert h using 3
      ext i
      simp [Fin.ext_iff])

theorem nextFitPacking_numBins {d : ℕ} (R : List (Item d)) :
    (nextFitPacking R).numBins = (nextFitRun R).nextBin := by rfl

theorem nextFitPacking_assign_val {d : ℕ} (R : List (Item d)) (i : Fin R.length) :
    ((nextFitPacking R).assign i).1 = nextFitBinOf R i := by rfl

/-- Competitive ratio predicate for Next Fit across all valid instances with max duration `μ`. -/
@[expose]
public def IsNextFitCompetitive (d : ℕ) (μ : ℚ) (α : ℝ) : Prop :=
  ∀ (R : List (Item d)), IsValidInstance d μ R → (nextFitPacking R).cost ≤ α * opt R

/-- Competitive ratio predicate for Next Fit on normalized instances (attaining min duration `1`,
max duration `μ`, and connected span `[0, span R)`). -/
@[expose]
public def IsNextFitCompetitiveNormalized (d : ℕ) (μ : ℚ) (α : ℝ) : Prop :=
  ∀ (R : List (Item d)), IsNormalizedInstance d μ R → (nextFitPacking R).cost ≤ α * opt R

theorem IsNextFitCompetitive.toNormalized {d : ℕ} {μ : ℚ} {α : ℝ}
    (h : IsNextFitCompetitive d μ α) : IsNextFitCompetitiveNormalized d μ α :=
  fun R hR ↦ h R hR.toIsValidInstance

/-! ### Bin Usage Intervals `I_b = P_b ∪ Q_b` -/

/-- Items packed into bin `b` by Next Fit. -/
public noncomputable def nfBinItems {d : ℕ} (R : List (Item d))
    (b : Fin (nextFitPacking R).numBins) : Finset (Fin R.length) :=
  Finset.univ.filter (fun i : Fin R.length ↦ (nextFitPacking R).assign i = b)

theorem nfBinItems_nonempty {d : ℕ} (R : List (Item d))
    (b : Fin (nextFitPacking R).numBins) : (nfBinItems R b).Nonempty := by
  rcases (nextFitTrace_state_invariants R R.length).2.2 b.1 b.2 with ⟨p, hp, hpb⟩
  rcases List.getElem_of_mem hp with ⟨idx, hidx, hget⟩
  have hlen : (nextFitTrace R R.length).placed.length = R.length :=
    nextFitTrace_placed_length R le_rfl
  let i : Fin R.length := ⟨idx, hlen ▸ hidx⟩
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩⟩
  rw [nextFitPacking_assign_val, nextFitBinOf_eq_trace_placed]
  have hp2 : ((nextFitTrace R R.length).placed[idx]'hidx).2 = b.1 := by rw [hget]; exact hpb
  exact hp2

/-- First (earliest-indexed) item packed into bin `b` by Next Fit. -/
public noncomputable def nfFirstItem {d : ℕ} (R : List (Item d))
    (b : Fin (nextFitPacking R).numBins) : Fin R.length :=
  (nfBinItems R b).min' (nfBinItems_nonempty R b)

/-- Opening time `I_b^- = min_{r ∈ R_b} a(r)` of bin `b` under Next Fit. -/
public noncomputable def nfOpenTime {d : ℕ} (R : List (Item d))
    (b : Fin (nextFitPacking R).numBins) : ℚ :=
  (nfBinItems R b).inf' (nfBinItems_nonempty R b) (fun i ↦ R[i].arrival)

/-- Closing time `I_b^+ = max_{r ∈ R_b} e(r)` of bin `b` under Next Fit. -/
public noncomputable def nfCloseTime {d : ℕ} (R : List (Item d))
    (b : Fin (nextFitPacking R).numBins) : ℚ :=
  (nfBinItems R b).sup' (nfBinItems_nonempty R b) (fun i ↦ R[i].departure)

theorem nfFirstItem_mem {d : ℕ} (R : List (Item d)) (b : Fin (nextFitPacking R).numBins) :
    nfFirstItem R b ∈ nfBinItems R b :=
  Finset.min'_mem _ _

theorem nfFirstItem_le {d : ℕ} (R : List (Item d)) (b : Fin (nextFitPacking R).numBins)
    {i : Fin R.length} (hi : i ∈ nfBinItems R b) : nfFirstItem R b ≤ i :=
  Finset.min'_le _ i hi

theorem nfOpenTime_eq_firstItem {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin (nextFitPacking R).numBins) :
    nfOpenTime R b = R[nfFirstItem R b].arrival := by
  apply le_antisymm
  · exact Finset.inf'_le (f := fun i : Fin R.length ↦ R[i].arrival) (nfFirstItem_mem R b)
  · refine Finset.le_inf' _ _ fun i hi ↦ ?_
    rcases eq_or_lt_of_le (nfFirstItem_le R b hi) with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort (nfFirstItem R b).1 i.1 (nfFirstItem R b).2 i.2 hlt

theorem nfOpenTime_lt_nfCloseTime {d : ℕ} (R : List (Item d))
    (b : Fin (nextFitPacking R).numBins) : nfOpenTime R b < nfCloseTime R b := by
  rcases nfBinItems_nonempty R b with ⟨i, hi⟩
  exact lt_of_le_of_lt (Finset.inf'_le (f := fun u : Fin R.length ↦ R[u].arrival) hi)
    (lt_of_lt_of_le R[i].arrival_lt_departure
      (Finset.le_sup' (f := fun u : Fin R.length ↦ R[u].departure) hi))

/-- Every bin opened by Next Fit has a single half-open interval `[I_b^-, I_b^+)` as its usage
period. -/
theorem nextFit_binActiveSet_eq_Ico {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin (nextFitPacking R).numBins) :
    (nextFitPacking R).binActiveSet b = Set.Ico (nfOpenTime R b : ℝ) (nfCloseTime R b : ℝ) := by
  ext t
  rw [Packing.mem_binActiveSet_iff, Set.mem_Ico]
  constructor
  · rintro ⟨i, hi_bin, hi_int⟩
    have hi_mem : i ∈ nfBinItems R b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_bin⟩
    have h1 : nfOpenTime R b ≤ R[i].arrival :=
      Finset.inf'_le (f := fun u : Fin R.length ↦ R[u].arrival) hi_mem
    have h2 : R[i].departure ≤ nfCloseTime R b :=
      Finset.le_sup' (f := fun u : Fin R.length ↦ R[u].departure) hi_mem
    exact ⟨le_trans (by exact_mod_cast h1) hi_int.1, lt_of_lt_of_le hi_int.2 (by exact_mod_cast h2)⟩
  · rintro ⟨hlo, hhi⟩
    by_contra hno
    push Not at hno
    set S := (nfBinItems R b).filter (fun i ↦ t < (R[i].departure : ℝ))
    have hSne : S.Nonempty := by
      rcases Finset.exists_mem_eq_sup' (nfBinItems_nonempty R b)
          (fun i : Fin R.length ↦ R[i].departure) with ⟨u, hu, hueq⟩
      have htu : t < (R[u].departure : ℝ) := by
        have hq : nfCloseTime R b = R[u].departure := hueq
        exact hq ▸ hhi
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, htu⟩⟩
    let k := S.min' hSne
    have hkS : k ∈ S := Finset.min'_mem S hSne
    have hk_mem : k ∈ nfBinItems R b := (Finset.mem_filter.mp hkS).1
    have hk_bin : (nextFitPacking R).assign k = b := (Finset.mem_filter.mp hk_mem).2
    have hk_dep : t < (R[k].departure : ℝ) := (Finset.mem_filter.mp hkS).2
    have hk_arr_gt : t < (R[k].arrival : ℝ) := by
      by_contra hle
      exact hno k hk_bin ⟨not_lt.mp hle, hk_dep⟩
    have hfirst_lt : nfFirstItem R b < k := by
      have hle := nfFirstItem_le R b hk_mem
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        have h1 : (R[k].arrival : ℝ) = (nfOpenTime R b : ℝ) := by
          simp only [nfOpenTime_eq_firstItem hsort b, heq]
        linarith
      · exact hlt
    -- Since `nfFirstItem R b < k` and both map to bin `b`, `b < (nextFitTrace R k.1).nextBin`.
    have hb_lt_next : b.1 < (nextFitTrace R k.1).nextBin := by
      have hlen : (nextFitTrace R k.1).placed.length = k.1 :=
        nextFitTrace_placed_length R (le_of_lt k.2)
      have hget := nextFitTrace_placed_getElem R le_rfl (le_of_lt k.2)
        (nfFirstItem R b).1 hfirst_lt
      have hlt := nextFitTrace_bin_lt_nextBin R k.1
        (List.getElem_mem (l := (nextFitTrace R k.1).placed) (n := (nfFirstItem R b).1) (by omega))
      have hb_eq : ((nextFitTrace R k.1).placed[(nfFirstItem R b).1]'(by omega)).2 = b.1 := by
        rw [hget, ← nextFitBinOf_eq_trace_placed, ← nextFitPacking_assign_val]
        exact congrArg Fin.val (Finset.mem_filter.mp (nfFirstItem_mem R b)).2
      rwa [hb_eq] at hlt
    -- Therefore step `k` did NOT open a new bin, so `isBinOpenAt ... R[k].arrival b.1` held!
    have hopen : isBinOpenAt (nextFitTrace R k.1).placed R[k].arrival b.1 := by
      have hbin_k : nextFitBinOf R k = b.1 := by
        rw [← nextFitPacking_assign_val]
        exact congrArg Fin.val hk_bin
      have hcur := nextFitTrace_currentBin_of_pos R (Nat.zero_lt_of_lt hb_lt_next)
      classical
      unfold nextFitBinOf at hbin_k
      dsimp only at hbin_k
      rw [hcur] at hbin_k
      dsimp only at hbin_k
      split_ifs at hbin_k with hfit
      · rw [← hbin_k]
        exact hfit.1
      · omega
    rcases hopen with ⟨p, hp, hpb, hpdep⟩
    rcases List.getElem_of_mem hp with ⟨idx, hidx, hpeq⟩
    have hlen : (nextFitTrace R k.1).placed.length = k.1 :=
      nextFitTrace_placed_length R (le_of_lt k.2)
    have hidx_lt : idx < k.1 := hlen ▸ hidx
    let u : Fin R.length := ⟨idx, lt_trans hidx_lt k.2⟩
    have hu_bin : (nextFitPacking R).assign u = b := by
      apply Fin.ext
      rw [nextFitPacking_assign_val, nextFitBinOf_eq_trace_placed]
      have hget := nextFitTrace_placed_getElem R le_rfl (le_of_lt k.2) idx hidx_lt
      have : ((nextFitTrace R k.1).placed[idx]'hidx).2 = b.1 := by rw [hpeq]; exact hpb
      rw [← this]
      exact (congrArg Prod.snd hget).symm
    have hu_dep : R[k].arrival < R[u].departure := by
      have hitem := nextFitTrace_placed_item R (le_of_lt k.2) idx hidx_lt
      have : ((nextFitTrace R k.1).placed[idx]'hidx).1.departure = R[u].departure :=
        congrArg Item.departure hitem
      rw [← this, hpeq]
      exact hpdep
    have huS : u ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_bin⟩,
        lt_trans hk_arr_gt (by exact_mod_cast hu_dep)⟩
    have hle : k ≤ u := Finset.min'_le S u huS
    exact not_lt.mpr hle hidx_lt

/-- Release time `t_b ∈ [I_b^-, I_b^+]` of bin `b`: when `b + 1 < numBins`, `min(I_b^+, a(r_b))`
where `r_b` is the first item of bin `b + 1`; for the last bin, `I_b^+`. -/
public noncomputable def nfReleaseTime {d : ℕ} (R : List (Item d))
    (b : Fin (nextFitPacking R).numBins) : ℚ :=
  if h : b.1 + 1 < (nextFitPacking R).numBins then
    min (nfCloseTime R b) R[nfFirstItem R ⟨b.1 + 1, h⟩].arrival
  else nfCloseTime R b

/-- Current-bin period `P_b = [I_b^-, t_b)` of bin `b`. -/
@[expose]
public noncomputable def nfPSet {d : ℕ} (R : List (Item d))
    (b : Fin (nextFitPacking R).numBins) : Set ℝ :=
  Set.Ico (nfOpenTime R b : ℝ) (nfReleaseTime R b : ℝ)

/-- Post-release period `Q_b = [t_b, I_b^+)` of bin `b`. -/
@[expose]
public noncomputable def nfQSet {d : ℕ} (R : List (Item d))
    (b : Fin (nextFitPacking R).numBins) : Set ℝ :=
  Set.Ico (nfReleaseTime R b : ℝ) (nfCloseTime R b : ℝ)

theorem nfOpenTime_le_nfReleaseTime {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin (nextFitPacking R).numBins) :
    nfOpenTime R b ≤ nfReleaseTime R b := by
  unfold nfReleaseTime
  split_ifs with h
  · refine le_min (le_of_lt (nfOpenTime_lt_nfCloseTime R b)) ?_
    rw [nfOpenTime_eq_firstItem hsort b]
    have hlt : nfFirstItem R b < nfFirstItem R ⟨b.1 + 1, h⟩ := by
      by_contra hge
      have hmono := nextFitBinOf_mono R (not_lt.mp hge)
      have h1 : nextFitBinOf R (nfFirstItem R b) = b.1 := by
        rw [← nextFitPacking_assign_val]
        exact congrArg Fin.val (Finset.mem_filter.mp (nfFirstItem_mem R b)).2
      have h2 : nextFitBinOf R (nfFirstItem R ⟨b.1 + 1, h⟩) = b.1 + 1 := by
        rw [← nextFitPacking_assign_val]
        exact congrArg Fin.val (Finset.mem_filter.mp (nfFirstItem_mem R ⟨b.1 + 1, h⟩)).2
      omega
    exact List.pairwise_iff_getElem.mp hsort _ _ (nfFirstItem R b).2
      (nfFirstItem R ⟨b.1 + 1, h⟩).2 hlt
  · exact le_of_lt (nfOpenTime_lt_nfCloseTime R b)

theorem nfReleaseTime_le_nfCloseTime {d : ℕ} (R : List (Item d))
    (b : Fin (nextFitPacking R).numBins) : nfReleaseTime R b ≤ nfCloseTime R b := by
  unfold nfReleaseTime
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem nf_binSpan_eq_add {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin (nextFitPacking R).numBins) :
    (nextFitPacking R).binSpan b = volume.real (nfPSet R b) + volume.real (nfQSet R b) := by
  rw [Packing.binSpan_eq_volume_real, nextFit_binActiveSet_eq_Ico hsort b, nfPSet, nfQSet,
    Real.volume_real_Ico, Real.volume_real_Ico, Real.volume_real_Ico]
  have h1 : (nfOpenTime R b : ℝ) ≤ (nfReleaseTime R b : ℝ) := by
    exact_mod_cast nfOpenTime_le_nfReleaseTime hsort b
  have h2 : (nfReleaseTime R b : ℝ) ≤ (nfCloseTime R b : ℝ) := by
    exact_mod_cast nfReleaseTime_le_nfCloseTime R b
  have h3 : (nfOpenTime R b : ℝ) ≤ (nfCloseTime R b : ℝ) := le_trans h1 h2
  rw [max_eq_left (sub_nonneg.mpr h3), max_eq_left (sub_nonneg.mpr h1),
    max_eq_left (sub_nonneg.mpr h2)]
  ring

/-! ### Current-Bin Sum Bound (`eq:nf-span`) and Strict-Inequality Witness -/

theorem nfPSet_pairwise_disjoint {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) :
    Pairwise (fun b₁ b₂ : Fin (nextFitPacking R).numBins ↦
      Disjoint (nfPSet R b₁) (nfPSet R b₂)) := by
  have hlt_disj : ∀ {b₁ b₂ : Fin (nextFitPacking R).numBins}, b₁ < b₂ →
      Disjoint (nfPSet R b₁) (nfPSet R b₂) := by
    intro b₁ b₂ h12
    have hsucc : b₁.1 + 1 < (nextFitPacking R).numBins := lt_of_le_of_lt h12 b₂.2
    have hrel_le : nfReleaseTime R b₁ ≤ R[nfFirstItem R ⟨b₁.1 + 1, hsucc⟩].arrival := by
      unfold nfReleaseTime
      rw [dite_eq_left_of_eq_true (eq_true hsucc)]
      exact min_le_right _ _
    have harr_le : R[nfFirstItem R ⟨b₁.1 + 1, hsucc⟩].arrival ≤ nfOpenTime R b₂ := by
      rw [nfOpenTime_eq_firstItem hsort b₂]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h12) with heq | hlt
      · have hb : (⟨b₁.1 + 1, hsucc⟩ : Fin (nextFitPacking R).numBins) = b₂ := Fin.ext heq
        simp only [hb, le_rfl]
      · have hidx_lt : nfFirstItem R ⟨b₁.1 + 1, hsucc⟩ < nfFirstItem R b₂ := by
          by_contra hge
          have hmono := nextFitBinOf_mono R (not_lt.mp hge)
          have h1 : nextFitBinOf R (nfFirstItem R ⟨b₁.1 + 1, hsucc⟩) = b₁.1 + 1 := by
            rw [← nextFitPacking_assign_val]
            exact congrArg Fin.val (Finset.mem_filter.mp (nfFirstItem_mem R ⟨b₁.1 + 1, hsucc⟩)).2
          have h2 : nextFitBinOf R (nfFirstItem R b₂) = b₂.1 := by
            rw [← nextFitPacking_assign_val]
            exact congrArg Fin.val (Finset.mem_filter.mp (nfFirstItem_mem R b₂)).2
          omega
        exact List.pairwise_iff_getElem.mp hsort _ _
          (nfFirstItem R ⟨b₁.1 + 1, hsucc⟩).2 (nfFirstItem R b₂).2 hidx_lt
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    have hle : (nfReleaseTime R b₁ : ℝ) ≤ (nfOpenTime R b₂ : ℝ) := by
      exact_mod_cast le_trans hrel_le harr_le
    exact not_lt.mpr (le_trans hle ht₂.1) ht₁.2
  intro b₁ b₂ hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt_disj h
  · exact (hlt_disj h).symm

/-- Equation (10) (corrected to `≤`): the current-bin periods `P_b` are pairwise disjoint subsets
of `activeUnion R`, so `∑_b ℓ(P_b) ≤ span R ≤ opt R`. -/
theorem nf_P_sum_le_span {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) :
    ∑ b : Fin (nextFitPacking R).numBins, volume.real (nfPSet R b) ≤ span R := by
  have hsub : (⋃ b : Fin (nextFitPacking R).numBins, nfPSet R b) ⊆ activeUnion R := by
    intro t ht
    rcases Set.mem_iUnion.mp ht with ⟨b, hb⟩
    have hbin : t ∈ (nextFitPacking R).binActiveSet b := by
      rw [nextFit_binActiveSet_eq_Ico hsort b]
      exact ⟨hb.1, lt_of_lt_of_le hb.2 (by exact_mod_cast nfReleaseTime_le_nfCloseTime R b)⟩
    rcases ((nextFitPacking R).mem_binActiveSet_iff b t).mp hbin with ⟨i, _, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hmeas : ∀ b : Fin (nextFitPacking R).numBins, MeasurableSet (nfPSet R b) :=
    fun _ ↦ measurableSet_Ico
  have hfin : ∀ b : Fin (nextFitPacking R).numBins, volume (nfPSet R b) ≠ ⊤ :=
    fun _ ↦ (measure_Ico_lt_top).ne
  have hdisj := nfPSet_pairwise_disjoint hsort
  have hsum_eq : ∑ b : Fin (nextFitPacking R).numBins, volume.real (nfPSet R b) =
      volume.real (⋃ b : Fin (nextFitPacking R).numBins, nfPSet R b) := by
    have hunion : (⋃ b : Fin (nextFitPacking R).numBins, nfPSet R b) =
        ⋃ b ∈ (Finset.univ : Finset (Fin (nextFitPacking R).numBins)), nfPSet R b := by
      simp
    rw [hunion]
    symm
    exact MeasureTheory.measureReal_biUnion_finset
      (fun b₁ _ b₂ _ hne ↦ hdisj hne) (fun b _ ↦ hmeas b) (fun b _ ↦ hfin b)
  rw [hsum_eq, span_eq_volume_real]
  exact MeasureTheory.measureReal_mono hsub (volume_activeUnion_lt_top R).ne

/-- Concrete 2-item normalized instance (`d = 1`, `μ = 10`) demonstrating that literal equality in
Equation (10) (`∑_b ℓ(P_b) = span R`) can fail strictly (`∑_b ℓ(P_b) = 2 < 10 = span R`) when a
released bin outlives the subsequent current bin. -/
theorem nf_P_sum_lt_span_counterexample :
    ∃ R : List (Item 1), IsNormalizedInstance 1 10 R ∧
      ∑ b : Fin (nextFitPacking R).numBins, volume.real (nfPSet R b) < span R := by
  let r₁ : Item 1 :=
    { arrival := 0
      departure := 10
      size := fun _ ↦ (3 : ℝ) / 5
      arrival_nonneg := by norm_num
      arrival_lt_departure := by norm_num
      size_nonneg := fun _ ↦ by norm_num
      size_le_one := fun _ ↦ by norm_num }
  let r₂ : Item 1 :=
    { arrival := 1
      departure := 2
      size := fun _ ↦ (3 : ℝ) / 5
      arrival_nonneg := by norm_num
      arrival_lt_departure := by norm_num
      size_nonneg := fun _ ↦ by norm_num
      size_le_one := fun _ ↦ by norm_num }
  let R : List (Item 1) := [r₁, r₂]
  have hsort : R.Pairwise (fun a b ↦ a.arrival ≤ b.arrival) := by
    simp [R, r₁, r₂]
  have hact : activeUnion R = Set.Ico (0 : ℝ) 10 := by
    ext t
    simp only [mem_activeUnion_iff_exists, Item.mem_activeInterval_iff, Set.mem_Ico]
    constructor
    · rintro ⟨i, hi⟩
      have hilen : i.1 < 2 := by simpa [R] using i.2
      have hcases : i.1 = 0 ∨ i.1 = 1 := by omega
      rcases hcases with hi0 | hi1
      · have hR : R[i] = r₁ := by simp [R, hi0]
        rw [hR] at hi
        simpa [r₁] using hi
      · have hR : R[i] = r₂ := by simp [R, hi1]
        rw [hR] at hi
        simp only [r₂, Rat.cast_one, Rat.cast_ofNat] at hi
        exact ⟨by linarith, by linarith⟩
    · intro ht
      exact ⟨⟨0, by simp [R]⟩, by simpa [R, r₁] using ht⟩
  have hspan : span R = 10 := by
    rw [span_eq_volume_real, hact, Real.volume_real_Ico]
    norm_num
  have hnorm : IsNormalizedInstance 1 10 R := by
    refine ⟨⟨hsort, ?_⟩, by simp [R], ?_, ?_, ?_⟩
    · intro r hr
      simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> norm_num [Item.duration_eq_sub, r₁, r₂]
    · exact ⟨r₂, by simp [R], by norm_num [Item.duration_eq_sub, r₂]⟩
    · exact ⟨r₁, by simp [R], by norm_num [Item.duration_eq_sub, r₁]⟩
    · rw [hact, hspan]
  -- Evaluate the 2-step Next Fit trace explicitly.
  have htr1 : nextFitTrace R 1 = { currentBin := some 0, nextBin := 1, placed := [(r₁, 0)] } := by
    rw [nextFitTrace_succ_of_lt R (by simp [R])]
    classical
    simp [nextFitStep, nextFitTrace, R]
  have hnotfit : ¬ ∀ j : Fin 1, binLoadAt [(r₁, 0)] r₂.arrival 0 j + r₂.size j ≤ 1 := by
    intro h
    have h0 := h 0
    have hload : binLoadAt [(r₁, 0)] r₂.arrival 0 0 = (3 : ℝ) / 5 := by
      rw [binLoadAt_eq_finset_sum]
      have hfilt : (Finset.univ : Finset (Fin [(r₁, 0)].length)).filter
          (fun i ↦ ([(r₁, 0)][i]).2 = 0 ∧ r₂.arrival < ([(r₁, 0)][i]).1.departure) = {0} := by
        ext i
        fin_cases i
        norm_num [r₁, r₂]
      rw [hfilt, Finset.sum_singleton]
      rfl
    rw [hload] at h0
    norm_num [r₂] at h0
  have htr2 : nextFitRun R =
      { currentBin := some 1, nextBin := 2, placed := [(r₁, 0), (r₂, 1)] } := by
    change nextFitTrace R 2 = _
    rw [nextFitTrace_succ_of_lt R (by simp [R]), htr1]
    classical
    unfold nextFitStep
    dsimp only
    have hcond : ¬ (isBinOpenAt [(r₁, 0)] R[1].arrival 0 ∧
        ∀ j : Fin 1, binLoadAt [(r₁, 0)] R[1].arrival 0 j + R[1].size j ≤ 1) :=
      fun hc ↦ hnotfit hc.2
    simp only [hcond, ite_false]
    rfl
  have hnum : (nextFitPacking R).numBins = 2 := by
    rw [nextFitPacking_numBins, htr2]
  have hb0 : ∀ i : Fin R.length, i.1 = 0 → nextFitBinOf R i = 0 := by
    intro i hi
    rw [nextFitBinOf_eq_trace_placed]
    change ((nextFitRun R).placed[i.1]'(by
      rw [nextFitRun, nextFitTrace_placed_length R le_rfl]; exact i.2)).2 = 0
    simp [htr2, hi]
  have hb1 : ∀ i : Fin R.length, i.1 = 1 → nextFitBinOf R i = 1 := by
    intro i hi
    rw [nextFitBinOf_eq_trace_placed]
    change ((nextFitRun R).placed[i.1]'(by
      rw [nextFitRun, nextFitTrace_placed_length R le_rfl]; exact i.2)).2 = 1
    simp [htr2, hi]
  refine ⟨R, hnorm, ?_⟩
  rw [hspan]
  have hsum_le : ∑ b : Fin (nextFitPacking R).numBins, volume.real (nfPSet R b) ≤ 2 := by
    have hbin_le : ∀ b : Fin (nextFitPacking R).numBins, volume.real (nfPSet R b) ≤ 1 := by
      intro b
      rw [nfPSet, Real.volume_real_Ico]
      have hopen : nfOpenTime R b = if b.1 = 0 then 0 else 1 := by
        rw [nfOpenTime_eq_firstItem hsort b]
        have hm := Finset.mem_filter.mp (nfFirstItem_mem R b)
        have hval := congrArg Fin.val hm.2
        rw [nextFitPacking_assign_val] at hval
        have hlen : (nfFirstItem R b).1 < 2 := by simpa [R] using (nfFirstItem R b).2
        have hcases : (nfFirstItem R b).1 = 0 ∨ (nfFirstItem R b).1 = 1 := by omega
        rcases hcases with hi0 | hi1
        · have hbi : nextFitBinOf R (nfFirstItem R b) = 0 := hb0 _ hi0
          rw [hbi] at hval
          have hR : R[nfFirstItem R b] = r₁ := by simp [R, hi0]
          rw [hR, ← hval]
          simp [r₁]
        · have hbi : nextFitBinOf R (nfFirstItem R b) = 1 := hb1 _ hi1
          rw [hbi] at hval
          have hR : R[nfFirstItem R b] = r₂ := by simp [R, hi1]
          rw [hR, ← hval]
          simp [r₂]
      by_cases hb : b.1 = 0
      · have hsucc : b.1 + 1 < (nextFitPacking R).numBins := by omega
        have hfirst1 : (nfFirstItem R ⟨b.1 + 1, hsucc⟩).1 = 1 := by
          have hm := Finset.mem_filter.mp (nfFirstItem_mem R ⟨b.1 + 1, hsucc⟩)
          have hval := congrArg Fin.val hm.2
          rw [nextFitPacking_assign_val] at hval
          dsimp only at hval
          have hlen : (nfFirstItem R ⟨b.1 + 1, hsucc⟩).1 < 2 := by
            simpa [R] using (nfFirstItem R ⟨b.1 + 1, hsucc⟩).2
          have hcases : (nfFirstItem R ⟨b.1 + 1, hsucc⟩).1 = 0 ∨
              (nfFirstItem R ⟨b.1 + 1, hsucc⟩).1 = 1 := by omega
          rcases hcases with hi0 | hi1
          · rw [hb0 _ hi0] at hval; omega
          · exact hi1
        have hrel : nfReleaseTime R b ≤ 1 := by
          unfold nfReleaseTime
          rw [dite_eq_left_of_eq_true (eq_true hsucc)]
          refine le_trans (min_le_right _ _) ?_
          have hR : R[nfFirstItem R ⟨b.1 + 1, hsucc⟩] = r₂ := by simp [R, hfirst1]
          rw [hR]
        have hrelR : (nfReleaseTime R b : ℝ) ≤ 1 := by exact_mod_cast hrel
        rw [hopen]
        simp only [hb, ite_true, Rat.cast_zero, sub_zero, max_le_iff]
        exact ⟨hrelR, by norm_num⟩
      · have hb1eq : b.1 = 1 := by omega
        have hclose : nfCloseTime R b ≤ 2 := by
          refine Finset.sup'_le _ _ fun i hi ↦ ?_
          have hval := congrArg Fin.val (Finset.mem_filter.mp hi).2
          rw [nextFitPacking_assign_val] at hval
          have hlen : i.1 < 2 := by simpa [R] using i.2
          have hcases : i.1 = 0 ∨ i.1 = 1 := by omega
          rcases hcases with hi0 | hi1
          · rw [hb0 _ hi0] at hval; omega
          · have hR : R[i] = r₂ := by simp [R, hi1]
            rw [hR]
        have hrelR : (nfReleaseTime R b : ℝ) ≤ 2 := by
          exact_mod_cast le_trans (nfReleaseTime_le_nfCloseTime R b) hclose
        rw [hopen]
        simp only [hb, ite_false, Rat.cast_one, max_le_iff]
        exact ⟨by linarith, by norm_num⟩
    calc ∑ b : Fin (nextFitPacking R).numBins, volume.real (nfPSet R b)
        ≤ ∑ _b : Fin (nextFitPacking R).numBins, (1 : ℝ) := Finset.sum_le_sum fun b _ ↦ hbin_le b
      _ = ((nextFitPacking R).numBins : ℝ) := by simp
      _ = 2 := by rw [hnum]; norm_num
  linarith

/-! ### Post-Release Sum Bound (`eq:nf-size`) and Theorem 3 (`thm:ub-nextfit`) -/

/-- When bin `b` has a nonempty post-release period `Q_b` (so `t_b < I_b^+`), bin `b` was
released by the first item `s` of bin `b + 1` failing to fit into the active items `R'_b` of `b`. -/
private theorem nf_postRelease_trigger {d : ℕ} {μ : ℚ} {R : List (Item d)}
    (hR : IsValidInstance d μ R) (b : Fin (nextFitPacking R).numBins)
    (hlt : nfReleaseTime R b < nfCloseTime R b) :
    ∃ (hsucc : b.1 + 1 < (nextFitPacking R).numBins),
      volume.real (nfQSet R b) ≤ (μ : ℝ) ∧
        1 < (∑ i ∈ nfBinItems R b, ‖R[i].size‖) +
          ‖R[nfFirstItem R ⟨b.1 + 1, hsucc⟩].size‖ := by
  have hsucc : b.1 + 1 < (nextFitPacking R).numBins := by
    by_contra hge
    unfold nfReleaseTime at hlt
    rw [dite_eq_right_of_eq_false (eq_false hge)] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hsucc, ?_⟩
  let bNext : Fin (nextFitPacking R).numBins := ⟨b.1 + 1, hsucc⟩
  let s : Fin R.length := nfFirstItem R bNext
  have hrel_eq : nfReleaseTime R b = R[s].arrival := by
    unfold nfReleaseTime at hlt ⊢
    rw [dite_eq_left_of_eq_true (eq_true hsucc)] at hlt ⊢
    have hlt' : R[s].arrival < nfCloseTime R b := by
      by_contra hle
      rw [min_eq_left (not_lt.mp hle)] at hlt
      exact lt_irrefl _ hlt
    exact min_eq_right (le_of_lt hlt')
  have harr_lt_close : R[s].arrival < nfCloseTime R b := hrel_eq ▸ hlt
  -- Every item in bin `b` precedes `s` in arrival order, so `nfCloseTime R b ≤ R[s].arrival + μ`.
  have hbin_lt_s : ∀ i ∈ nfBinItems R b, i.1 < s.1 := by
    intro i hi
    by_contra hge
    have hmono := nextFitBinOf_mono R (not_lt.mp hge)
    have h1 : nextFitBinOf R i = b.1 := by
      rw [← nextFitPacking_assign_val]
      exact congrArg Fin.val (Finset.mem_filter.mp hi).2
    have h2 : nextFitBinOf R s = b.1 + 1 := by
      rw [← nextFitPacking_assign_val]
      exact congrArg Fin.val (Finset.mem_filter.mp (nfFirstItem_mem R bNext)).2
    omega
  have hQ_le_mu : volume.real (nfQSet R b) ≤ (μ : ℝ) := by
    rw [nfQSet, hrel_eq, Real.volume_real_Ico]
    have hclose_le : nfCloseTime R b ≤ R[s].arrival + μ := by
      refine Finset.sup'_le _ _ fun i hi ↦ ?_
      have hi_arr : R[i].arrival ≤ R[s].arrival :=
        List.pairwise_iff_getElem.mp hR.1 i.1 s.1 i.2 s.2 (hbin_lt_s i hi)
      have hi_dur : R[i].duration ≤ μ := (hR.2 R[i] (List.getElem_mem i.2)).2
      rw [Item.duration_eq_sub] at hi_dur
      linarith
    have hclose_leR : (nfCloseTime R b : ℝ) ≤ (R[s].arrival : ℝ) + (μ : ℝ) := by
      exact_mod_cast hclose_le
    have hμ0 : (0 : ℝ) ≤ (μ : ℝ) := by
      rcases nfBinItems_nonempty R b with ⟨i, _⟩
      have hd := hR.2 R[i] (List.getElem_mem i.2)
      exact_mod_cast le_trans (by norm_num : (0 : ℚ) ≤ 1) (le_trans hd.1 hd.2)
    rw [max_le_iff]
    exact ⟨by linarith, hμ0⟩
  -- At step `s`, `(nextFitTrace R s.1).nextBin = b.1 + 1`, so `currentBin = some b.1`.
  have hnext_eq : (nextFitTrace R s.1).nextBin = b.1 + 1 := by
    apply le_antisymm
    · -- No item `i < s` has bin `≥ b + 1`, so `(nextFitTrace R s.1).nextBin ≤ b.1 + 1`.
      by_contra hgt
      push Not at hgt
      have hblt : b.1 + 1 < (nextFitTrace R s.1).nextBin := hgt
      rcases (nextFitTrace_state_invariants R s.1).2.2 (b.1 + 1) hblt with ⟨p, hp, hpb⟩
      rcases List.getElem_of_mem hp with ⟨idx, hidx, hpeq⟩
      have hlen : (nextFitTrace R s.1).placed.length = s.1 :=
        nextFitTrace_placed_length R (le_of_lt s.2)
      have hidx_lt : idx < s.1 := hlen ▸ hidx
      let u : Fin R.length := ⟨idx, lt_trans hidx_lt s.2⟩
      have hu_mem : u ∈ nfBinItems R bNext := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
        rw [nextFitPacking_assign_val, nextFitBinOf_eq_trace_placed]
        have hget := nextFitTrace_placed_getElem R le_rfl (le_of_lt s.2) idx hidx_lt
        have hval : ((nextFitTrace R s.1).placed[idx]'hidx).2 = b.1 + 1 := by rw [hpeq]; exact hpb
        change ((nextFitTrace R R.length).placed[idx]'(by
          rw [nextFitTrace_placed_length R le_rfl]; exact lt_trans hidx_lt s.2)).2 = b.1 + 1
        rw [← hval]
        exact (congrArg Prod.snd hget).symm
      exact not_lt.mpr (nfFirstItem_le R bNext hu_mem) hidx_lt
    · -- Any item `i ∈ nfBinItems R b` has `i < s`, so `b < (nextFitTrace R s.1).nextBin`.
      rcases nfBinItems_nonempty R b with ⟨i, hi⟩
      have hi_lt := hbin_lt_s i hi
      have hlen : (nextFitTrace R s.1).placed.length = s.1 :=
        nextFitTrace_placed_length R (le_of_lt s.2)
      have hget := nextFitTrace_placed_getElem R le_rfl (le_of_lt s.2) i.1 hi_lt
      have hlt_b := nextFitTrace_bin_lt_nextBin R s.1
        (List.getElem_mem (l := (nextFitTrace R s.1).placed) (n := i.1) (by omega))
      have hb_eq : ((nextFitTrace R s.1).placed[i.1]'(by omega)).2 = b.1 := by
        rw [hget, ← nextFitBinOf_eq_trace_placed, ← nextFitPacking_assign_val]
        exact congrArg Fin.val (Finset.mem_filter.mp hi).2
      rw [hb_eq] at hlt_b
      exact Nat.succ_le_of_lt hlt_b
  -- Bin `b` is still open at `R[s].arrival` since `R[s].arrival < nfCloseTime R b`.
  have hopen : isBinOpenAt (nextFitTrace R s.1).placed R[s].arrival b.1 := by
    rcases Finset.exists_mem_eq_sup' (nfBinItems_nonempty R b)
        (fun i : Fin R.length ↦ R[i].departure) with ⟨u, hu, hueq⟩
    have hu_lt := hbin_lt_s u hu
    have hlen : (nextFitTrace R s.1).placed.length = s.1 :=
      nextFitTrace_placed_length R (le_of_lt s.2)
    have hget := nextFitTrace_placed_getElem R le_rfl (le_of_lt s.2) u.1 hu_lt
    have hitem := nextFitTrace_placed_item R (le_of_lt s.2) u.1 hu_lt
    refine ⟨(nextFitTrace R s.1).placed[u.1]'(by omega), List.getElem_mem _, ?_, ?_⟩
    · rw [hget, ← nextFitBinOf_eq_trace_placed, ← nextFitPacking_assign_val]
      exact congrArg Fin.val (Finset.mem_filter.mp hu).2
    · have hdeq : ((nextFitTrace R s.1).placed[u.1]'(by omega)).1.departure = R[u].departure :=
        congrArg Item.departure hitem
      rw [hdeq, ← hueq]
      exact harr_lt_close
  -- Since `nextFitBinOf R s = b.1 + 1 ≠ b.1`, `R[s]` did not fit into bin `b`.
  have hnotfit : ∃ c : Fin d,
      1 < binLoadAt (nextFitTrace R s.1).placed R[s].arrival b.1 c + R[s].size c := by
    by_contra hall
    push Not at hall
    have hcur : (nextFitTrace R s.1).currentBin = some b.1 := by
      have h := nextFitTrace_currentBin_of_pos R (by omega : 0 < (nextFitTrace R s.1).nextBin)
      rw [hnext_eq] at h
      simpa using h
    have hs_bin : nextFitBinOf R s = b.1 + 1 := by
      rw [← nextFitPacking_assign_val]
      exact congrArg Fin.val (Finset.mem_filter.mp (nfFirstItem_mem R bNext)).2
    have hc : isBinOpenAt (nextFitTrace R s.1).placed R[s].arrival b.1 ∧
        ∀ j : Fin d, binLoadAt (nextFitTrace R s.1).placed R[s].arrival b.1 j + R[s].size j ≤ 1 :=
      ⟨hopen, hall⟩
    classical
    unfold nextFitBinOf at hs_bin
    dsimp only at hs_bin
    rw [hcur] at hs_bin
    dsimp only at hs_bin
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hc).elim)] at hs_bin
    omega
  rcases hnotfit with ⟨c, hc⟩
  -- Rewrite `binLoadAt` as the sum over `(nfBinItems R b).filter (R[s].arrival < R[i].departure)`.
  have hload_eq : binLoadAt (nextFitTrace R s.1).placed R[s].arrival b.1 c =
      ∑ i ∈ (nfBinItems R b).filter (fun i ↦ R[s].arrival < R[i].departure), R[i].size c := by
    rw [binLoadAt_eq_finset_sum]
    have hlen : (nextFitTrace R s.1).placed.length = s.1 :=
      nextFitTrace_placed_length R (le_of_lt s.2)
    refine Finset.sum_nbij (fun u ↦ ⟨u.1, by omega⟩) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, nfBinItems] at hu ⊢
      have hult : u.1 < s.1 := by omega
      have hget := nextFitTrace_placed_getElem R le_rfl (le_of_lt s.2) u.1 hult
      have hitem := nextFitTrace_placed_item R (le_of_lt s.2) u.1 hult
      refine ⟨Fin.ext ?_, ?_⟩
      · rw [nextFitPacking_assign_val, nextFitBinOf_eq_trace_placed]
        change ((nextFitTrace R R.length).placed[u.1]'(by
          rw [nextFitTrace_placed_length R le_rfl]; exact lt_trans hult s.2)).2 = b.1
        rw [← hget]
        exact hu.1
      · have hu2 : R[s].arrival < ((nextFitTrace R s.1).placed[u.1]'(by omega)).1.departure := hu.2
        rwa [hitem] at hu2
    · intro u₁ _ u₂ _ h
      dsimp only at h
      exact Fin.ext (Fin.mk.inj h)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, nfBinItems, Finset.mem_univ, true_and] at hi
      have hilt : i.1 < s.1 :=
        hbin_lt_s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩)
      let u : Fin (nextFitTrace R s.1).placed.length := ⟨i.1, by omega⟩
      refine ⟨u, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hget := nextFitTrace_placed_getElem R le_rfl (le_of_lt s.2) i.1 hilt
      have hitem := nextFitTrace_placed_item R (le_of_lt s.2) i.1 hilt
      refine ⟨?_, ?_⟩
      · change ((nextFitTrace R s.1).placed[i.1]'(by omega)).2 = b.1
        rw [hget, ← nextFitBinOf_eq_trace_placed, ← nextFitPacking_assign_val]
        exact congrArg Fin.val hi.1
      · change R[s].arrival < ((nextFitTrace R s.1).placed[i.1]'(by omega)).1.departure
        rw [hitem]
        exact hi.2
    · intro u _
      exact congrArg (fun r : Item d ↦ r.size c)
        (nextFitTrace_placed_item R (le_of_lt s.2) u.1 (by omega))
  refine ⟨hQ_le_mu, ?_⟩
  have hnorm_gt : 1 < ‖(∑ i ∈ (nfBinItems R b).filter (fun i ↦ R[s].arrival < R[i].departure),
      R[i].size) + R[s].size‖ := by
    apply one_lt_norm_of_exists_coord_gt
    · intro j
      simp only [Pi.add_apply, Finset.sum_apply]
      exact add_nonneg (Finset.sum_nonneg fun i _ ↦ R[i].size_nonneg j) (R[s].size_nonneg j)
    · refine ⟨c, ?_⟩
      simp only [Pi.add_apply, Finset.sum_apply]
      rwa [← hload_eq]
  have htri : ‖(∑ i ∈ (nfBinItems R b).filter (fun i ↦ R[s].arrival < R[i].departure),
      R[i].size) + R[s].size‖ ≤ (∑ i ∈ nfBinItems R b, ‖R[i].size‖) + ‖R[s].size‖ := by
    refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
    refine le_trans (norm_sum_le _ _) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ norm_nonneg _
  exact lt_of_lt_of_le hnorm_gt htri

/-- Post-release sum bound: `∑_b ℓ(Q_b) ≤ 2 * μ * d * opt R`. -/
theorem nf_Q_sum_le {d : ℕ} {μ : ℚ} (hμ : 0 ≤ μ) {R : List (Item d)}
    (hR : IsValidInstance d μ R) :
    ∑ b : Fin (nextFitPacking R).numBins, volume.real (nfQSet R b) ≤
      2 * (μ : ℝ) * (d : ℝ) * opt R := by
  have hμR : (0 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  -- For each bin `b`, bound `volume.real (nfQSet R b)` by `μ * (∑_{i ∈ R_b} ‖s(i)‖ + trigger_b)`.
  let trig : Fin (nextFitPacking R).numBins → ℝ := fun b ↦
    if h : b.1 + 1 < (nextFitPacking R).numBins then ‖R[nfFirstItem R ⟨b.1 + 1, h⟩].size‖ else 0
  have hper_b : ∀ b : Fin (nextFitPacking R).numBins,
      volume.real (nfQSet R b) ≤
        (μ : ℝ) * ((∑ i ∈ nfBinItems R b, ‖R[i].size‖) + trig b) := by
    intro b
    rcases eq_or_lt_of_le (nfReleaseTime_le_nfCloseTime R b) with heq | hlt
    · have hzero : volume.real (nfQSet R b) = 0 := by
        rw [nfQSet, heq, Set.Ico_self, MeasureTheory.measureReal_empty]
      rw [hzero]
      refine mul_nonneg hμR (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ?_)
      unfold trig
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    · obtain ⟨hsucc, hQle, hsum_gt⟩ := nf_postRelease_trigger hR b hlt
      have htrig : trig b = ‖R[nfFirstItem R ⟨b.1 + 1, hsucc⟩].size‖ :=
        dite_eq_left_of_eq_true (eq_true hsucc)
      rw [← htrig] at hsum_gt
      have hpos_rhs : 0 ≤ (∑ i ∈ nfBinItems R b, ‖R[i].size‖) + trig b :=
        le_trans zero_le_one (le_of_lt hsum_gt)
      calc volume.real (nfQSet R b)
          = 1 * volume.real (nfQSet R b) := (one_mul _).symm
        _ ≤ ((∑ i ∈ nfBinItems R b, ‖R[i].size‖) + trig b) * (μ : ℝ) :=
            mul_le_mul (le_of_lt hsum_gt) hQle MeasureTheory.measureReal_nonneg hpos_rhs
        _ = (μ : ℝ) * ((∑ i ∈ nfBinItems R b, ‖R[i].size‖) + trig b) := mul_comm _ _
  have hsum_bins : ∑ b : Fin (nextFitPacking R).numBins, ∑ i ∈ nfBinItems R b, ‖R[i].size‖ =
      ∑ i : Fin R.length, ‖R[i].size‖ :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hsum_trig : ∑ b : Fin (nextFitPacking R).numBins, trig b ≤
      ∑ i : Fin R.length, ‖R[i].size‖ := by
    let activeB := (Finset.univ : Finset (Fin (nextFitPacking R).numBins)).filter
      (fun b ↦ b.1 + 1 < (nextFitPacking R).numBins)
    have h1 : ∑ b : Fin (nextFitPacking R).numBins, trig b =
        ∑ b ∈ activeB.attach,
          ‖R[nfFirstItem R ⟨b.1.1 + 1, (Finset.mem_filter.mp b.2).2⟩].size‖ := by
      have hfilt : ∑ b : Fin (nextFitPacking R).numBins, trig b = ∑ b ∈ activeB, trig b := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hnb ↦ ?_
        have hnot : ¬ (b.1 + 1 < (nextFitPacking R).numBins) := by
          intro h; exact hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact dite_eq_right_of_eq_false (eq_false hnot)
      rw [hfilt, ← Finset.sum_attach activeB]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact dite_eq_left_of_eq_true (eq_true (Finset.mem_filter.mp b.2).2)
    rw [h1]
    let f : { x // x ∈ activeB } → Fin R.length :=
      fun b ↦ nfFirstItem R ⟨b.1.1 + 1, (Finset.mem_filter.mp b.2).2⟩
    have hinj : Set.InjOn f ↑activeB.attach := by
      intro b₁ _ b₂ _ heq
      have hbin₁ : ((nextFitPacking R).assign (f b₁)).1 = b₁.1.1 + 1 :=
        congrArg Fin.val (Finset.mem_filter.mp (nfFirstItem_mem R _)).2
      have hbin₂ : ((nextFitPacking R).assign (f b₂)).1 = b₂.1.1 + 1 :=
        congrArg Fin.val (Finset.mem_filter.mp (nfFirstItem_mem R _)).2
      rw [heq] at hbin₁
      exact Subtype.ext (Fin.ext (by omega))
    calc ∑ b ∈ activeB.attach, ‖R[f b].size‖
        = ∑ i ∈ activeB.attach.image f, ‖R[i].size‖ :=
          (Finset.sum_image (f := fun i : Fin R.length ↦ ‖R[i].size‖) hinj).symm
      _ ≤ ∑ i : Fin R.length, ‖R[i].size‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ norm_nonneg _
  have hnorm_le_util : ∑ i : Fin R.length, ‖R[i].size‖ ≤
      ∑ i : Fin R.length, ‖R[i].size‖ * (R[i].duration : ℝ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdur1 : (1 : ℝ) ≤ (R[i].duration : ℝ) := by
      exact_mod_cast (hR.2 R[i] (List.getElem_mem i.2)).1
    exact le_mul_of_one_le_right (norm_nonneg _) hdur1
  calc ∑ b : Fin (nextFitPacking R).numBins, volume.real (nfQSet R b)
      ≤ ∑ b : Fin (nextFitPacking R).numBins,
          (μ : ℝ) * ((∑ i ∈ nfBinItems R b, ‖R[i].size‖) + trig b) :=
        Finset.sum_le_sum fun b _ ↦ hper_b b
    _ = (μ : ℝ) * ((∑ b : Fin (nextFitPacking R).numBins, ∑ i ∈ nfBinItems R b, ‖R[i].size‖) +
          ∑ b : Fin (nextFitPacking R).numBins, trig b) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (μ : ℝ) * ((∑ i : Fin R.length, ‖R[i].size‖) + ∑ i : Fin R.length, ‖R[i].size‖) := by
        rw [hsum_bins]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_trig) hμR
    _ = 2 * (μ : ℝ) * ∑ i : Fin R.length, ‖R[i].size‖ := by ring
    _ ≤ 2 * (μ : ℝ) * ∑ i : Fin R.length, ‖R[i].size‖ * (R[i].duration : ℝ) :=
        mul_le_mul_of_nonneg_left hnorm_le_util (by linarith)
    _ ≤ 2 * (μ : ℝ) * ((d : ℝ) * opt R) :=
        mul_le_mul_of_nonneg_left (lem_lb_opt_utilization_mul R) (by linarith)
    _ = 2 * (μ : ℝ) * (d : ℝ) * opt R := by ring

/-- Theorem 3 (`thm:ub-nextfit`): on every valid `d`-dimensional instance with item durations in
`[1, μ]`, Next Fit satisfies `cost(NF, R) ≤ (2 * μ * d + 1) * opt R`. -/
theorem thm_ub_nextfit_instance {d : ℕ} {μ : ℚ} (hμ : 0 ≤ μ) {R : List (Item d)}
    (hR : IsValidInstance d μ R) :
    (nextFitPacking R).cost ≤ (2 * (μ : ℝ) * (d : ℝ) + 1) * opt R := by
  rw [Packing.cost_eq_sum_binSpan]
  have hsplit : ∑ b : Fin (nextFitPacking R).numBins, (nextFitPacking R).binSpan b =
      (∑ b : Fin (nextFitPacking R).numBins, volume.real (nfPSet R b)) +
      (∑ b : Fin (nextFitPacking R).numBins, volume.real (nfQSet R b)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ nf_binSpan_eq_add hR.1 b
  rw [hsplit]
  have hP : ∑ b : Fin (nextFitPacking R).numBins, volume.real (nfPSet R b) ≤ opt R :=
    le_trans (nf_P_sum_le_span hR.1) (lem_lb_opt_span R)
  have hQ := nf_Q_sum_le hμ hR
  linarith

/-- Theorem 3 (`thm:ub-nextfit`): Next Fit is `(2 * μ * d + 1)`-competitive for the MinUsageTime
Dynamic Vector Bin Packing problem. -/
theorem thm_ub_nextfit (d : ℕ) {μ : ℚ} (hμ : 0 ≤ μ) :
    IsNextFitCompetitive d μ (2 * (μ : ℝ) * (d : ℝ) + 1) :=
  fun _ hR ↦ thm_ub_nextfit_instance hμ hR

end Papers.arxiv_2304_08648
