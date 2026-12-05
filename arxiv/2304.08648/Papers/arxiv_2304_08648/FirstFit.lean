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
import Mathlib.Tactic.Ring

/-!
# Upper Bound on the Competitive Ratio of First Fit

This module formalizes Section 4 (`sec:ff`) of Murhekar, Arbour, Mai, and Rao,
*"Dynamic Vector Bin Packing for Online Resource Allocation in the Cloud"* (`arXiv:2304.08648`).

## Main definitions

- `ffOpenTime`, `ffCloseTime`, `ffThreshold`, `ffSplitPoint`: opening time `I_i^-`, closing time
  `I_i^+`, previous-bin closing envelope `t_i`, and partition point `min(I_i^+, t_i)` of bin `i`.
- `ffPSet`, `ffQSet`: decomposition `I_i = P_i ∪ Q_i` of each bin's usage interval.
- `ffMinimalCover`, `ffPSlice`: inclusion-wise minimal cover `R'_i ⊆ R_i` of `P_i` and induced
  partition `{P_{i,j}}` of `P_i`.
- `ffBlockingBin`, `ffBlockingActive`: the blocking (supplier) bin `B(i, j)` and its active item
  set `R_{i,j}` at the arrival of `r_{i,j}`.

## Main results

- `clm_ff_Q_eq_span`, `clm_ff_Q_le_opt` (Claim 4, `clm:ff-0`): `∑ ℓ(Q_i) = span R ≤ opt R`.
- `clm_ff_P_item_bound` (Claim 5, `clm:ff-1`): `∑ ‖s(r_{i,j})‖_∞ * ℓ(P_{i,j}) ≤ d * opt R`.
- `clm_ff_P_blocking_bound` (Claim 6, `clm:ff-2`):
  `∑ ‖s(R_{i,j})‖_∞ * ℓ(P_{i,j}) ≤ (μ + 1) * d * opt R`.
- `thm_ub_ff` (Theorem 2, `thm:ub-ff`): First Fit is `((μ + 2) * d + 1)`-competitive.
-/

public section

namespace Papers.arxiv_2304_08648

open MeasureTheory Set
open scoped BigOperators

/-! ### First Fit Open-List Ordering and Blocking Invariant -/

private theorem ff_trace_openList_sorted {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) :
    ∀ k ≤ R.length, ((firstFitAlg d).trace R k).openList.Pairwise (· < ·) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [(firstFitAlg d).trace_zero]
    exact List.Pairwise.nil
  | succ k ih =>
    intro hk
    have hklt : k < R.length := Nat.lt_of_succ_le hk
    have hprev := ih (Nat.le_of_succ_le hk)
    let kFin : Fin R.length := ⟨k, hklt⟩
    rw [(firstFitAlg d).trace_openList_succ_eq R kFin, firstFitAlg_updateList]
    have hfilt : (openBinsBefore ((firstFitAlg d).trace R k) R[kFin]).Pairwise (· < ·) :=
      hprev.sublist (openBinsBefore_sublist _ _)
    split_ifs with hmem
    · exact hfilt
    · rw [List.pairwise_append]
      refine ⟨hfilt, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb
      -- Since `a ∈ openBinsBefore`, `a < (ff.trace R k).nextBin`, while
      -- `binOf R kFin ∉ openBinsBefore` means `select` returned `none`,
      -- so `binOf R kFin = (ff.trace R k).nextBin`.
      have ha_open : isBinOpenAt ((firstFitAlg d).trace R k).placed R[kFin].arrival a :=
        ((firstFitAlg d).openBinsBefore_mem_iff hsort hklt a).mp ha
      have ha_lt : a < ((firstFitAlg d).trace R k).nextBin := by
        rcases ha_open with ⟨p, hp, rfl, _⟩
        exact (firstFitAlg d).trace_bin_lt_nextBin hsort (Nat.le_of_succ_le hk) hp
      cases hsel : (firstFitAlg d).select
          ((openBinsBefore ((firstFitAlg d).trace R k) R[kFin]).map
            (fun x ↦ (x, binLoadAt ((firstFitAlg d).trace R k).placed R[kFin].arrival x)))
          R[kFin].size with
      | some b₀ =>
        exfalso
        have hbin_eq : (firstFitAlg d).binOf R kFin = b₀ :=
          (firstFitAlg d).binOf_eq_step_select_some R kFin hsel
        have hspec := (firstFitAlg d).select_spec
          ((openBinsBefore ((firstFitAlg d).trace R k) R[kFin]).map
            (fun x ↦ (x, binLoadAt ((firstFitAlg d).trace R k).placed R[kFin].arrival x)))
          R[kFin].size
        rw [hsel] at hspec
        rcases hspec with ⟨_, hmem_map, _⟩
        rcases List.mem_map.mp hmem_map with ⟨x, hx, hxeq⟩
        have hxb : x = b₀ := congrArg Prod.fst hxeq
        rw [hbin_eq, ← hxb] at hmem
        exact hmem hx
      | none =>
        rw [(firstFitAlg d).binOf_eq_step_select_none R kFin hsel]
        exact ha_lt

/-- If bin `b₀ < ff.binOf R s` is open when item `s` arrives, First Fit could not pack `R[s]` into
bin `b₀`, so `1 < ‖R[s].size + binLoadAt ... b₀‖`. -/
theorem ff_not_fit_earlier_open {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (s : Fin R.length) {b₀ : ℕ}
    (hb₀_lt : b₀ < (firstFitAlg d).binOf R s)
    (hb₀_open : isBinOpenAt ((firstFitAlg d).trace R s.1).placed R[s].arrival b₀) :
    ∃ c : Fin d, 1 < binLoadAt ((firstFitAlg d).trace R s.1).placed R[s].arrival b₀ c +
      R[s].size c := by
  set openL := openBinsBefore ((firstFitAlg d).trace R s.1) R[s]
  set openWithLoads := openL.map
    (fun x ↦ (x, binLoadAt ((firstFitAlg d).trace R s.1).placed R[s].arrival x))
  have hsorted : openL.Pairwise (· < ·) :=
    (ff_trace_openList_sorted hsort s.1 (le_of_lt s.2)).sublist (openBinsBefore_sublist _ _)
  have hnd_openL : openL.Nodup := hsorted.imp ne_of_lt
  have hnd : (openWithLoads.map Prod.fst).Nodup := by
    have hmap : openWithLoads.map Prod.fst = openL := by
      simp [openWithLoads, List.map_map, Function.comp_def]
    rw [hmap]
    exact hnd_openL
  have hb₀_mem : b₀ ∈ openL := ((firstFitAlg d).openBinsBefore_mem_iff hsort s.2 b₀).mpr hb₀_open
  have hspec := firstFitAlg_select_not_fit_before openWithLoads R[s].size hnd
  cases hsel : (firstFitAlg d).select openWithLoads R[s].size with
  | none =>
    rw [hsel] at hspec
    exact hspec (b₀, binLoadAt ((firstFitAlg d).trace R s.1).placed R[s].arrival b₀)
      (List.mem_map.mpr ⟨b₀, hb₀_mem, rfl⟩)
  | some b =>
    rw [hsel] at hspec
    have hbin_eq : (firstFitAlg d).binOf R s = b :=
      (firstFitAlg d).binOf_eq_step_select_some R s hsel
    have hb_mem : b ∈ openL := by
      have hsel_spec := (firstFitAlg d).select_spec openWithLoads R[s].size
      rw [hsel] at hsel_spec
      rcases hsel_spec with ⟨_, hmem_map, _⟩
      rcases List.mem_map.mp hmem_map with ⟨x, hx, hxeq⟩
      have hxb : x = b := congrArg Prod.fst hxeq
      exact hxb ▸ hx
    rcases List.getElem_of_mem hb₀_mem with ⟨idx₀, hidx₀, heq₀⟩
    rcases List.getElem_of_mem hb_mem with ⟨idx, hidx, heq⟩
    have hidx_lt : idx₀ < idx := by
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heqi | hlti
      · subst heqi
        rw [heq₀] at heq
        omega
      · have hlt_val : openL[idx] < openL[idx₀] :=
          List.pairwise_iff_getElem.mp hsorted idx idx₀ hidx hidx₀ hlti
        rw [heq₀, heq] at hlt_val
        omega
    have hres := hspec idx₀ idx (by simp [openWithLoads, hidx₀]) (by simp [openWithLoads, hidx])
      hidx_lt (by simp [openWithLoads, heq])
    simpa [openWithLoads, heq₀] using hres

/-! ### Bin Usage Intervals `I_i = P_i ∪ Q_i` and Claim 4 (`clm:ff-0`) -/

/-- Set of item indices assigned to bin `b` by First Fit. -/
public noncomputable def ffBinItems {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) : Finset (Fin R.length) :=
  Finset.univ.filter (fun i : Fin R.length ↦ ((firstFitAlg d).packing hsort).assign i = b)

/-- Opening time `I_b^- = min_{r ∈ R_b} a(r)` of bin `b` under First Fit. -/
public noncomputable def ffOpenTime {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) : ℚ :=
  (ffBinItems hsort b).inf' ((firstFitAlg d).bin_nonempty hsort b) (fun i ↦ R[i].arrival)

/-- Closing time `I_b^+ = max_{r ∈ R_b} e(r)` of bin `b` under First Fit. -/
public noncomputable def ffCloseTime {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) : ℚ :=
  (ffBinItems hsort b).sup' ((firstFitAlg d).bin_nonempty hsort b) (fun i ↦ R[i].departure)

theorem ff_binActiveSet_eq_Ico {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) :
    ((firstFitAlg d).packing hsort).binActiveSet b =
      Set.Ico (ffOpenTime hsort b : ℝ) (ffCloseTime hsort b : ℝ) :=
  (firstFitAlg d).binActiveSet_eq_Ico hsort b

theorem ffOpenTime_lt_ffCloseTime {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) :
    ffOpenTime hsort b < ffCloseTime hsort b := by
  rcases (firstFitAlg d).bin_nonempty hsort b with ⟨i, hi⟩
  have h1 : ffOpenTime hsort b ≤ R[i].arrival :=
    Finset.inf'_le (f := fun j : Fin R.length ↦ R[j].arrival) hi
  have h2 : R[i].departure ≤ ffCloseTime hsort b :=
    Finset.le_sup' (f := fun j : Fin R.length ↦ R[j].departure) hi
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le R[i].arrival_lt_departure h2)

/-- Bin opening times under First Fit are nondecreasing: `b₁ < b₂ → I_{b₁}^- ≤ I_{b₂}^-`. -/
theorem ffOpenTime_mono {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    {b₁ b₂ : Fin ((firstFitAlg d).packing hsort).numBins} (h12 : b₁ < b₂) :
    ffOpenTime hsort b₁ ≤ ffOpenTime hsort b₂ := by
  let k₂ : Fin R.length := (ffBinItems hsort b₂).min' ((firstFitAlg d).bin_nonempty hsort b₂)
  have hk₂_mem : k₂ ∈ ffBinItems hsort b₂ := Finset.min'_mem _ _
  have hk₂_arr_eq : ffOpenTime hsort b₂ = R[k₂].arrival := by
    apply le_antisymm
    · exact Finset.inf'_le (f := fun i : Fin R.length ↦ R[i].arrival) hk₂_mem
    · refine Finset.le_inf' _ _ fun i hi ↦ ?_
      have hle : k₂ ≤ i := Finset.min'_le _ i hi
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsort k₂.1 i.1 k₂.2 i.2 hlt
  -- At step `k₂`, `b₂` was not yet opened, so `b₂.1 = (ff.trace R k₂.1).nextBin`,
  -- hence `b₁.1 < (ff.trace R k₂.1).nextBin` and some item `i₁ < k₂` was placed in `b₁`.
  have hb₂_not_lt : ¬ b₂.1 < ((firstFitAlg d).trace R k₂.1).nextBin := by
    intro hlt
    rcases (firstFitAlg d).trace_bin_nonempty hsort (le_of_lt k₂.2) hlt with ⟨p, hp, hpb⟩
    rcases List.getElem_of_mem hp with ⟨j, hj, rfl⟩
    have hlen := (firstFitAlg d).trace_placed_length R (le_of_lt k₂.2)
    have hjlt : j < k₂.1 := by omega
    have hget := (firstFitAlg d).trace_placed_getElem R (le_of_lt k₂.2) le_rfl j hjlt
    let jFin : Fin R.length := ⟨j, by omega⟩
    have hj_mem : jFin ∈ ffBinItems hsort b₂ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
      rw [(firstFitAlg d).packing_assign_val, (firstFitAlg d).binOf_eq_trace_placed, hget]
      exact hpb
    have := Finset.min'_le _ jFin hj_mem
    exact Nat.not_le.mpr hjlt this
  have hb₂_lt_succ : b₂.1 < ((firstFitAlg d).trace R (k₂.1 + 1)).nextBin := by
    have hget := (firstFitAlg d).trace_placed_getElem R (Nat.succ_le_of_lt k₂.2) le_rfl k₂.1
      (Nat.lt_succ_self k₂.1)
    have hlen : ((firstFitAlg d).trace R (k₂.1 + 1)).placed.length = k₂.1 + 1 :=
      (firstFitAlg d).trace_placed_length R (Nat.succ_le_of_lt k₂.2)
    have hmem : ((firstFitAlg d).trace R (k₂.1 + 1)).placed[k₂.1]'(by omega) ∈
        ((firstFitAlg d).trace R (k₂.1 + 1)).placed := List.getElem_mem _
    have hlt := (firstFitAlg d).trace_bin_lt_nextBin hsort (Nat.succ_le_of_lt k₂.2) hmem
    have hval : (((firstFitAlg d).trace R (k₂.1 + 1)).placed[k₂.1]'(by omega)).2 = b₂.1 := by
      rw [← hget, ← (firstFitAlg d).binOf_eq_trace_placed, ← (firstFitAlg d).packing_assign_val]
      exact congrArg Fin.val (Finset.mem_filter.mp hk₂_mem).2
    rwa [hval] at hlt
  have hnext_succ : ((firstFitAlg d).trace R (k₂.1 + 1)).nextBin ≤
      ((firstFitAlg d).trace R k₂.1).nextBin + 1 := by
    have hst := (firstFitAlg d).trace_succ_of_lt R k₂.2
    cases hsel : (firstFitAlg d).select
        ((openBinsBefore ((firstFitAlg d).trace R k₂.1) R[k₂]).map
          (fun x ↦ (x, binLoadAt ((firstFitAlg d).trace R k₂.1).placed R[k₂].arrival x)))
        R[k₂].size with
    | some b₀ =>
      have := (firstFitAlg d).step_of_select_some ((firstFitAlg d).trace R k₂.1) R[k₂] hsel
      change ((firstFitAlg d).trace R (k₂.1 + 1)).nextBin ≤ _
      rw [hst]
      change ((firstFitAlg d).step ((firstFitAlg d).trace R k₂.1) R[k₂]).nextBin ≤ _
      rw [this]
      exact Nat.le_succ _
    | none =>
      have := (firstFitAlg d).step_of_select_none ((firstFitAlg d).trace R k₂.1) R[k₂] hsel
      change ((firstFitAlg d).trace R (k₂.1 + 1)).nextBin ≤ _
      rw [hst]
      change ((firstFitAlg d).step ((firstFitAlg d).trace R k₂.1) R[k₂]).nextBin ≤ _
      rw [this]
  have hb₁_lt_prev : b₁.1 < ((firstFitAlg d).trace R k₂.1).nextBin := by omega
  rcases (firstFitAlg d).trace_bin_nonempty hsort (le_of_lt k₂.2) hb₁_lt_prev with ⟨p, hp, hpb⟩
  rcases List.getElem_of_mem hp with ⟨j, hj, rfl⟩
  have hlen := (firstFitAlg d).trace_placed_length R (le_of_lt k₂.2)
  have hjlt : j < k₂.1 := by omega
  have hget := (firstFitAlg d).trace_placed_getElem R (le_of_lt k₂.2) le_rfl j hjlt
  let jFin : Fin R.length := ⟨j, by omega⟩
  have hj_mem : jFin ∈ ffBinItems hsort b₁ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
    rw [(firstFitAlg d).packing_assign_val, (firstFitAlg d).binOf_eq_trace_placed, hget]
    exact hpb
  have h1 : ffOpenTime hsort b₁ ≤ R[jFin].arrival :=
    Finset.inf'_le (f := fun i : Fin R.length ↦ R[i].arrival) hj_mem
  have h2 : R[jFin].arrival ≤ R[k₂].arrival :=
    List.pairwise_iff_getElem.mp hsort j k₂.1 (by omega) k₂.2 hjlt
  rw [hk₂_arr_eq]
  exact le_trans h1 h2

/-- Earlier-bin closing envelope `t_b = max(I_b^-, max_{j < b} I_j^+)` for bin `b`. -/
public noncomputable def ffThreshold {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) : ℚ :=
  let prev := (Finset.univ : Finset (Fin ((firstFitAlg d).packing hsort).numBins)).filter (· < b)
  if h : prev.Nonempty then max (ffOpenTime hsort b) (prev.sup' h (ffCloseTime hsort))
  else ffOpenTime hsort b

/-- Split point `min(I_b^+, t_b)` dividing `I_b` into `P_b` and `Q_b`. -/
public noncomputable def ffSplitPoint {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) : ℚ :=
  min (ffCloseTime hsort b) (ffThreshold hsort b)

/-- Prefix interval `P_b = [I_b^-, min(I_b^+, t_b))` of bin `b`. -/
@[expose]
public noncomputable def ffPSet {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) : Set ℝ :=
  Set.Ico (ffOpenTime hsort b : ℝ) (ffSplitPoint hsort b : ℝ)

/-- Suffix interval `Q_b = [min(I_b^+, t_b), I_b^+)` of bin `b`. -/
@[expose]
public noncomputable def ffQSet {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) : Set ℝ :=
  Set.Ico (ffSplitPoint hsort b : ℝ) (ffCloseTime hsort b : ℝ)

theorem ffOpenTime_le_ffThreshold {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) :
    ffOpenTime hsort b ≤ ffThreshold hsort b := by
  unfold ffThreshold
  dsimp only
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem ffOpenTime_le_ffSplitPoint {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) :
    ffOpenTime hsort b ≤ ffSplitPoint hsort b :=
  le_min (le_of_lt (ffOpenTime_lt_ffCloseTime hsort b)) (ffOpenTime_le_ffThreshold hsort b)

theorem ffSplitPoint_le_ffCloseTime {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) :
    ffSplitPoint hsort b ≤ ffCloseTime hsort b :=
  min_le_left _ _

theorem ff_lt_threshold_iff {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) {t : ℝ}
    (ht : (ffOpenTime hsort b : ℝ) ≤ t) :
    t < (ffThreshold hsort b : ℝ) ↔
      ∃ j : Fin ((firstFitAlg d).packing hsort).numBins,
        j < b ∧ t < (ffCloseTime hsort j : ℝ) := by
  set prev := (Finset.univ : Finset (Fin ((firstFitAlg d).packing hsort).numBins)).filter (· < b)
  by_cases hne : prev.Nonempty
  · have hth : ffThreshold hsort b =
        max (ffOpenTime hsort b) (prev.sup' hne (ffCloseTime hsort)) := by
      unfold ffThreshold
      exact dite_eq_left_of_eq_true (eq_true hne)
    rw [hth, Rat.cast_max, lt_max_iff]
    constructor
    · rintro (hlt | hlt)
      · exact (not_lt.mpr ht hlt).elim
      · rcases Finset.exists_mem_eq_sup' hne (ffCloseTime hsort) with ⟨j, hj, hjeq⟩
        rw [hjeq] at hlt
        exact ⟨j, (Finset.mem_filter.mp hj).2, hlt⟩
    · rintro ⟨j, hjb, hlt⟩
      right
      have hjmem : j ∈ prev := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjb⟩
      have hle : ffCloseTime hsort j ≤ prev.sup' hne (ffCloseTime hsort) :=
        Finset.le_sup' (f := ffCloseTime hsort) hjmem
      exact lt_of_lt_of_le hlt (by exact_mod_cast hle)
  · have hth : ffThreshold hsort b = ffOpenTime hsort b := by
      unfold ffThreshold
      exact dite_eq_right_of_eq_false (eq_false hne)
    rw [hth]
    constructor
    · intro hlt
      exact (not_lt.mpr ht hlt).elim
    · rintro ⟨j, hjb, _⟩
      exact (hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjb⟩⟩).elim

/-- `Q_b` is the exact disjointified remainder `I_b \ ⋃_{j < b} I_j`. -/
theorem ffQSet_eq_sdiff {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) :
    ffQSet hsort b =
      ((firstFitAlg d).packing hsort).binActiveSet b \
        ⋃ (j : Fin ((firstFitAlg d).packing hsort).numBins) (_ : j < b),
          ((firstFitAlg d).packing hsort).binActiveSet j := by
  ext t
  simp only [ffQSet, ff_binActiveSet_eq_Ico, Set.mem_sdiff, Set.mem_iUnion, Set.mem_Ico,
    exists_prop, not_exists, not_and]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hopen_le : (ffOpenTime hsort b : ℝ) ≤ t :=
      le_trans (by exact_mod_cast ffOpenTime_le_ffSplitPoint hsort b) hlo
    refine ⟨⟨hopen_le, hhi⟩, fun j hjb _ ht_j2 ↦ ?_⟩
    have hlt_thresh : t < (ffThreshold hsort b : ℝ) :=
      (ff_lt_threshold_iff hsort b hopen_le).mpr ⟨j, hjb, ht_j2⟩
    have hlt_split : t < (ffSplitPoint hsort b : ℝ) := by
      simp only [ffSplitPoint, Rat.cast_min, lt_min_iff]
      exact ⟨hhi, hlt_thresh⟩
    linarith
  · rintro ⟨⟨hopen_le, hhi⟩, hnot⟩
    refine ⟨?_, hhi⟩
    by_contra hlt_split
    push Not at hlt_split
    have hlt_thresh : t < (ffThreshold hsort b : ℝ) :=
      lt_of_lt_of_le hlt_split (by exact_mod_cast min_le_right _ _)
    rcases (ff_lt_threshold_iff hsort b hopen_le).mp hlt_thresh with ⟨j, hjb, ht_j⟩
    have hopen_j : (ffOpenTime hsort j : ℝ) ≤ t :=
      le_trans (by exact_mod_cast ffOpenTime_mono hsort hjb) hopen_le
    exact hnot j hjb hopen_j ht_j

/-- Claim 4 (`clm:ff-0`): `∑_{i=1}^m ℓ(Q_i) = span R`. -/
theorem clm_ff_Q_eq_span {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) :
    ∑ b : Fin ((firstFitAlg d).packing hsort).numBins,
      volume.real (ffQSet hsort b) = span R := by
  have hdisj : Pairwise fun b₁ b₂ : Fin ((firstFitAlg d).packing hsort).numBins ↦
      Disjoint (ffQSet hsort b₁) (ffQSet hsort b₂) := by
    intro b₁ b₂ hne
    rw [Set.disjoint_left]
    intro t h1 h2
    rw [ffQSet_eq_sdiff] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.2 (Set.mem_iUnion₂.mpr ⟨b₁, hlt, h1.1⟩)
    · exact h1.2 (Set.mem_iUnion₂.mpr ⟨b₂, hgt, h2.1⟩)
  have hunion : (⋃ b : Fin ((firstFitAlg d).packing hsort).numBins, ffQSet hsort b) =
      activeUnion R := by
    classical
    ext t
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨b, hb⟩
      rw [ffQSet_eq_sdiff] at hb
      rcases (Packing.mem_binActiveSet_iff _ _ t).mp hb.1 with ⟨i, _, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro ht
      rcases Set.mem_iUnion.mp ht with ⟨i, hi⟩
      set B := Finset.univ.filter
        (fun b : Fin ((firstFitAlg d).packing hsort).numBins ↦
          t ∈ ((firstFitAlg d).packing hsort).binActiveSet b)
      have hBne : B.Nonempty :=
        ⟨((firstFitAlg d).packing hsort).assign i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Packing.mem_binActiveSet_iff _ _ t).mpr ⟨i, rfl, hi⟩⟩⟩
      let bMin := B.min' hBne
      have hbMin : bMin ∈ B := Finset.min'_mem B hBne
      refine ⟨bMin, ?_⟩
      rw [ffQSet_eq_sdiff]
      refine ⟨(Finset.mem_filter.mp hbMin).2, ?_⟩
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro j hjb hj_act
      have : bMin ≤ j := Finset.min'_le B j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_act⟩)
      exact not_lt.mpr this hjb
  have hfin : ∀ b : Fin ((firstFitAlg d).packing hsort).numBins, volume (ffQSet hsort b) ≠ ⊤ := by
    intro b
    rw [ffQSet, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top.ne
  rw [span_eq_volume_real, ← hunion,
    MeasureTheory.measureReal_iUnion_fintype hdisj (fun _ ↦ measurableSet_Ico) hfin]

/-- Claim 4 (`clm:ff-0`): `∑_{i=1}^m ℓ(Q_i) ≤ opt R`. -/
theorem clm_ff_Q_le_opt {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) :
    ∑ b : Fin ((firstFitAlg d).packing hsort).numBins,
      volume.real (ffQSet hsort b) ≤ opt R := by
  rw [clm_ff_Q_eq_span hsort]
  exact lem_lb_opt_span R

/-- Equation (7) (`eq:ff-cost-0`): `cost(FF, R) = ∑ ℓ(P_i) + ∑ ℓ(Q_i)`. -/
theorem ff_cost_eq_P_add_Q {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) :
    ((firstFitAlg d).packing hsort).cost =
      (∑ b : Fin ((firstFitAlg d).packing hsort).numBins, volume.real (ffPSet hsort b)) +
      (∑ b : Fin ((firstFitAlg d).packing hsort).numBins, volume.real (ffQSet hsort b)) := by
  rw [Packing.cost_eq_sum_binSpan, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Packing.binSpan_eq_volume_real, ff_binActiveSet_eq_Ico, ffPSet, ffQSet]
  have h1 : (ffOpenTime hsort b : ℝ) ≤ (ffSplitPoint hsort b : ℝ) := by
    exact_mod_cast ffOpenTime_le_ffSplitPoint hsort b
  have h2 : (ffSplitPoint hsort b : ℝ) ≤ (ffCloseTime hsort b : ℝ) := by
    exact_mod_cast ffSplitPoint_le_ffCloseTime hsort b
  rw [Real.volume_real_Ico_of_le (le_trans h1 h2), Real.volume_real_Ico_of_le h1,
    Real.volume_real_Ico_of_le h2]
  ring

/-! ### Minimal Cover `R'_i`, Partition `P_{i,j}`, and Blocking Bins -/

/-- A subset `C ⊆ ffBinItems hsort b` covering `ffPSet hsort b`. -/
private def IsFFPCover {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) (C : Finset (Fin R.length)) : Prop :=
  C ⊆ ffBinItems hsort b ∧ ffPSet hsort b ⊆ ⋃ i ∈ C, R[i].activeInterval

private theorem exists_min_card_cover {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) :
    ∃ C : Finset (Fin R.length), IsFFPCover hsort b C ∧
      ∀ C' : Finset (Fin R.length), IsFFPCover hsort b C' → C.card ≤ C'.card := by
  classical
  set fam := (ffBinItems hsort b).powerset.filter (fun C ↦ IsFFPCover hsort b C)
  have hfull : ffBinItems hsort b ∈ fam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, Subset.rfl, ?_⟩
    intro t ht
    have ht_bin : t ∈ ((firstFitAlg d).packing hsort).binActiveSet b := by
      rw [ff_binActiveSet_eq_Ico]
      exact ⟨ht.1, lt_of_lt_of_le ht.2 (by exact_mod_cast ffSplitPoint_le_ffCloseTime hsort b)⟩
    rcases (Packing.mem_binActiveSet_iff _ _ t).mp ht_bin with ⟨i, hi_bin, hi_int⟩
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_bin⟩, hi_int⟩
  rcases Finset.exists_min_image fam Finset.card ⟨ffBinItems hsort b, hfull⟩ with ⟨C, hC, hmin⟩
  refine ⟨C, (Finset.mem_filter.mp hC).2, fun C' hC' ↦ ?_⟩
  exact hmin C' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC'.1, hC'⟩)

/-- Inclusion-wise minimal cover `R'_b ⊆ R_b` of `P_b` (chosen of minimum cardinality). -/
public noncomputable def ffMinimalCover {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) : Finset (Fin R.length) :=
  (exists_min_card_cover hsort b).choose

private theorem ffMinimalCover_spec {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) :
    IsFFPCover hsort b (ffMinimalCover hsort b) ∧
      ∀ C' : Finset (Fin R.length), IsFFPCover hsort b C' →
        (ffMinimalCover hsort b).card ≤ C'.card :=
  (exists_min_card_cover hsort b).choose_spec

theorem ffMinimalCover_subset_binItems {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) :
    ffMinimalCover hsort b ⊆ ffBinItems hsort b :=
  (ffMinimalCover_spec hsort b).1.1

theorem ffMinimalCover_minimal {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) {i : Fin R.length}
    (hi : i ∈ ffMinimalCover hsort b) :
    ¬ ffPSet hsort b ⊆ ⋃ j ∈ (ffMinimalCover hsort b).erase i, R[j].activeInterval := by
  classical
  intro hcov
  have hle := (ffMinimalCover_spec hsort b).2 ((ffMinimalCover hsort b).erase i)
    ⟨Subset.trans (Finset.erase_subset i _) (ffMinimalCover_subset_binItems hsort b), hcov⟩
  have hlt : ((ffMinimalCover hsort b).erase i).card < (ffMinimalCover hsort b).card :=
    Finset.card_erase_lt_of_mem hi
  omega

/-- Every item in `ffMinimalCover hsort b` arrives strictly inside `[I_b^-, min(I_b^+, t_b))`. -/
theorem ffMinimalCover_arrival_bounds {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) {i : Fin R.length}
    (hi : i ∈ ffMinimalCover hsort b) :
    ffOpenTime hsort b ≤ R[i].arrival ∧ R[i].arrival < ffSplitPoint hsort b := by
  refine ⟨Finset.inf'_le (f := fun j : Fin R.length ↦ R[j].arrival)
    (ffMinimalCover_subset_binItems hsort b hi), ?_⟩
  by_contra hge
  push Not at hge
  apply ffMinimalCover_minimal hsort b hi
  intro t ht
  have hcov := (ffMinimalCover_spec hsort b).1.2 ht
  rcases Set.mem_iUnion₂.mp hcov with ⟨j, hj, htj⟩
  have hne : j ≠ i := by
    rintro rfl
    have : (ffSplitPoint hsort b : ℝ) ≤ (R[j].arrival : ℝ) := by exact_mod_cast hge
    linarith [ht.2, htj.1]
  exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, htj⟩

/-- Minimality implies distinct arrivals and strictly matching departure order on `R'_b`. -/
theorem ffMinimalCover_arrival_ne_and_dep_mono {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) {i₁ i₂ : Fin R.length}
    (h₁ : i₁ ∈ ffMinimalCover hsort b) (h₂ : i₂ ∈ ffMinimalCover hsort b) (hne : i₁ ≠ i₂) :
    R[i₁].arrival ≠ R[i₂].arrival ∧
      (R[i₁].arrival < R[i₂].arrival → R[i₁].departure < R[i₂].departure) := by
  have hnot_sub : ∀ {u v : Fin R.length}, u ∈ ffMinimalCover hsort b → v ∈ ffMinimalCover hsort b →
      u ≠ v → ¬ R[u].activeInterval ⊆ R[v].activeInterval := by
    intro u v hu hv huv hsub
    apply ffMinimalCover_minimal hsort b hu
    intro t ht
    rcases Set.mem_iUnion₂.mp ((ffMinimalCover_spec hsort b).1.2 ht) with ⟨w, hw, htw⟩
    by_cases hwu : w = u
    · subst hwu
      exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_erase.mpr ⟨huv.symm, hv⟩, hsub htw⟩
    · exact Set.mem_iUnion₂.mpr ⟨w, Finset.mem_erase.mpr ⟨hwu, hw⟩, htw⟩
  constructor
  · intro heq
    rcases le_total R[i₁].departure R[i₂].departure with hle | hle
    · exact hnot_sub h₁ h₂ hne fun t ht ↦
        ⟨by rw [← heq]; exact ht.1, lt_of_lt_of_le ht.2 (by exact_mod_cast hle)⟩
    · exact hnot_sub h₂ h₁ hne.symm fun t ht ↦
        ⟨by rw [heq]; exact ht.1, lt_of_lt_of_le ht.2 (by exact_mod_cast hle)⟩
  · intro harr
    by_contra hge
    push Not at hge
    exact hnot_sub h₂ h₁ hne.symm fun t ht ↦
      ⟨le_trans (by exact_mod_cast le_of_lt harr) ht.1,
        lt_of_lt_of_le ht.2 (by exact_mod_cast hge)⟩

/-- Right endpoint of the partition slice `P_{b, i}`: the arrival time of the next item in `R'_b`,
or `min(I_b^+, t_b)` if `i` is the last item of `R'_b`. -/
public noncomputable def ffSliceEnd {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) (i : Fin R.length) : ℚ := by
  classical
  let after := (ffMinimalCover hsort b).filter (fun j ↦ R[i].arrival < R[j].arrival)
  exact if h : after.Nonempty then after.inf' h (fun j ↦ R[j].arrival) else ffSplitPoint hsort b

/-- Partition slice `P_{b, i} = [a(r_i), ffSliceEnd b i)` for `i ∈ ffMinimalCover hsort b`. -/
@[expose]
public noncomputable def ffPSlice {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) (i : Fin R.length) : Set ℝ :=
  Set.Ico (R[i].arrival : ℝ) (ffSliceEnd hsort b i : ℝ)

theorem ffSliceEnd_le_splitPoint {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) (i : Fin R.length) :
    ffSliceEnd hsort b i ≤ ffSplitPoint hsort b := by
  classical
  simp only [ffSliceEnd]
  split_ifs with hne
  · rcases hne with ⟨j, hj⟩
    have hj_cov : j ∈ ffMinimalCover hsort b := (Finset.mem_filter.mp hj).1
    exact le_trans (Finset.inf'_le (f := fun k : Fin R.length ↦ R[k].arrival) hj)
      (le_of_lt (ffMinimalCover_arrival_bounds hsort b hj_cov).2)
  · exact le_rfl

/-- Every partition slice `P_{b, i}` satisfies `P_{b, i} ⊆ I(r_i)`. -/
theorem ffPSlice_subset_activeInterval {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) {i : Fin R.length}
    (hi : i ∈ ffMinimalCover hsort b) :
    ffPSlice hsort b i ⊆ R[i].activeInterval := by
  classical
  have hle_dep : ffSliceEnd hsort b i ≤ R[i].departure := by
    by_contra hgt
    push Not at hgt
    have hmemP : (R[i].departure : ℝ) ∈ ffPSet hsort b := by
      refine ⟨?_, ?_⟩
      · exact_mod_cast le_of_lt
          (lt_of_le_of_lt (ffMinimalCover_arrival_bounds hsort b hi).1 R[i].arrival_lt_departure)
      · exact_mod_cast lt_of_lt_of_le hgt (ffSliceEnd_le_splitPoint hsort b i)
    rcases Set.mem_iUnion₂.mp ((ffMinimalCover_spec hsort b).1.2 hmemP) with ⟨u, hu, htu⟩
    by_cases hui : u = i
    · subst hui
      exact lt_irrefl _ htu.2
    · rcases lt_or_gt_of_ne (ffMinimalCover_arrival_ne_and_dep_mono hsort b hi hu
          (Ne.symm hui)).1 with harr_lt | harr_gt
      · -- `R[i].arrival < R[u].arrival`, so `ffSliceEnd ≤ R[u].arrival ≤ R[i].departure`.
        have hu_after : u ∈ (ffMinimalCover hsort b).filter
            (fun j ↦ R[i].arrival < R[j].arrival) := Finset.mem_filter.mpr ⟨hu, harr_lt⟩
        have hle_u : ffSliceEnd hsort b i ≤ R[u].arrival := by
          simp only [ffSliceEnd]
          rw [dite_eq_left_of_eq_true (eq_true ⟨u, hu_after⟩)]
          exact Finset.inf'_le (f := fun j : Fin R.length ↦ R[j].arrival) hu_after
        have h1 : (R[u].arrival : ℝ) ≤ (R[i].departure : ℝ) := htu.1
        have h2 : (R[i].departure : ℝ) < (R[u].arrival : ℝ) := by
          exact_mod_cast lt_of_lt_of_le hgt hle_u
        linarith
      · -- `R[u].arrival < R[i].arrival`, so `R[u].departure < R[i].departure`.
        have hdep_lt := (ffMinimalCover_arrival_ne_and_dep_mono hsort b hu hi hui).2 harr_gt
        have : (R[i].departure : ℝ) < (R[i].departure : ℝ) :=
          lt_trans htu.2 (by exact_mod_cast hdep_lt)
        exact lt_irrefl _ this
  intro t ht
  exact ⟨ht.1, lt_of_lt_of_le ht.2 (by exact_mod_cast hle_dep)⟩

theorem pairwise_disjoint_ffPSlice {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) :
    Set.Pairwise (↑(ffMinimalCover hsort b) : Set (Fin R.length))
      (fun i₁ i₂ ↦ Disjoint (ffPSlice hsort b i₁) (ffPSlice hsort b i₂)) := by
  classical
  intro i₁ h₁ i₂ h₂ hne
  rw [Finset.mem_coe] at h₁ h₂
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  rcases lt_or_gt_of_ne (ffMinimalCover_arrival_ne_and_dep_mono hsort b h₁ h₂ hne).1 with hlt | hgt
  · have hmem : i₂ ∈ (ffMinimalCover hsort b).filter (fun j ↦ R[i₁].arrival < R[j].arrival) :=
      Finset.mem_filter.mpr ⟨h₂, hlt⟩
    have hle : ffSliceEnd hsort b i₁ ≤ R[i₂].arrival := by
      simp only [ffSliceEnd]
      rw [dite_eq_left_of_eq_true (eq_true ⟨i₂, hmem⟩)]
      exact Finset.inf'_le (f := fun j : Fin R.length ↦ R[j].arrival) hmem
    have : (ffSliceEnd hsort b i₁ : ℝ) ≤ (R[i₂].arrival : ℝ) := by exact_mod_cast hle
    linarith [ht₁.2, ht₂.1]
  · have hmem : i₁ ∈ (ffMinimalCover hsort b).filter (fun j ↦ R[i₂].arrival < R[j].arrival) :=
      Finset.mem_filter.mpr ⟨h₁, hgt⟩
    have hle : ffSliceEnd hsort b i₂ ≤ R[i₁].arrival := by
      simp only [ffSliceEnd]
      rw [dite_eq_left_of_eq_true (eq_true ⟨i₁, hmem⟩)]
      exact Finset.inf'_le (f := fun j : Fin R.length ↦ R[j].arrival) hmem
    have : (ffSliceEnd hsort b i₂ : ℝ) ≤ (R[i₁].arrival : ℝ) := by exact_mod_cast hle
    linarith [ht₂.2, ht₁.1]

theorem ffPSet_eq_biUnion_slices {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) :
    ffPSet hsort b = ⋃ i ∈ ffMinimalCover hsort b, ffPSlice hsort b i := by
  classical
  ext t
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro ht
    rcases Set.mem_iUnion₂.mp ((ffMinimalCover_spec hsort b).1.2 ht) with ⟨u, hu, htu⟩
    set L := (ffMinimalCover hsort b).filter (fun i ↦ (R[i].arrival : ℝ) ≤ t)
    have hLne : L.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, htu.1⟩⟩
    rcases Finset.exists_mem_eq_sup' hLne (fun i : Fin R.length ↦ R[i].arrival) with
      ⟨iStar, hiStar, hmax⟩
    have hiStar_cov : iStar ∈ ffMinimalCover hsort b := (Finset.mem_filter.mp hiStar).1
    have hiStar_arr : (R[iStar].arrival : ℝ) ≤ t := (Finset.mem_filter.mp hiStar).2
    refine ⟨iStar, hiStar_cov, hiStar_arr, ?_⟩
    simp only [ffSliceEnd]
    set after := (ffMinimalCover hsort b).filter (fun j ↦ R[iStar].arrival < R[j].arrival)
    split_ifs with hne
    · rcases Finset.exists_mem_eq_inf' hne (fun j : Fin R.length ↦ R[j].arrival) with
        ⟨jMin, hjMin, hjEq⟩
      rw [hjEq]
      by_contra hge
      push Not at hge
      have hjL : jMin ∈ L := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjMin).1, hge⟩
      have hle := Finset.le_sup' (f := fun i : Fin R.length ↦ R[i].arrival) hjL
      rw [hmax] at hle
      exact not_lt.mpr hle (Finset.mem_filter.mp hjMin).2
    · exact ht.2
  · rintro ⟨i, hi, hti⟩
    exact ⟨le_trans (by exact_mod_cast (ffMinimalCover_arrival_bounds hsort b hi).1) hti.1,
      lt_of_lt_of_le hti.2 (by exact_mod_cast ffSliceEnd_le_splitPoint hsort b i)⟩

theorem volume_real_ffPSet_eq_sum_slices {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) :
    volume.real (ffPSet hsort b) =
      ∑ i ∈ ffMinimalCover hsort b, volume.real (ffPSlice hsort b i) := by
  rw [ffPSet_eq_biUnion_slices hsort b]
  refine MeasureTheory.measureReal_biUnion_finset (pairwise_disjoint_ffPSlice hsort b)
    (fun _ _ ↦ measurableSet_Ico) fun i _ ↦ ?_
  rw [ffPSlice, Real.volume_Ico]
  exact ENNReal.ofReal_lt_top.ne

/-! ### Blocking Bin `B(i, j)` and Active Set `R_{i,j}` -/

/-- Earlier bins `< b` that are open when item `i` arrives. -/
private noncomputable def ffOpenEarlierBins {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) (i : Fin R.length) :
    Finset (Fin ((firstFitAlg d).packing hsort).numBins) := by
  classical
  exact Finset.univ.filter (fun j ↦ j < b ∧
    isBinOpenAt ((firstFitAlg d).trace R i.1).placed R[i].arrival j.1)

private theorem mem_ffOpenEarlierBins_iff {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) (i : Fin R.length)
    (j : Fin ((firstFitAlg d).packing hsort).numBins) :
    j ∈ ffOpenEarlierBins hsort b i ↔
      j < b ∧ isBinOpenAt ((firstFitAlg d).trace R i.1).placed R[i].arrival j.1 := by
  classical
  simp [ffOpenEarlierBins]

private theorem ffOpenEarlierBins_nonempty {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) {i : Fin R.length}
    (hi : i ∈ ffMinimalCover hsort b) :
    (ffOpenEarlierBins hsort b i).Nonempty := by
  classical
  obtain ⟨hlo, hhi⟩ := ffMinimalCover_arrival_bounds hsort b hi
  have hlt_thresh : (R[i].arrival : ℝ) < (ffThreshold hsort b : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hhi (min_le_right _ _)
  rcases (ff_lt_threshold_iff hsort b (by exact_mod_cast hlo)).mp hlt_thresh with ⟨j, hjb, hjclose⟩
  refine ⟨j, (mem_ffOpenEarlierBins_iff hsort b i j).mpr ⟨hjb, ?_⟩⟩
  by_contra hnot_open
  have hne_j : (ffBinItems hsort j).Nonempty := (firstFitAlg d).bin_nonempty hsort j
  rcases Finset.exists_mem_eq_sup' hne_j
      (fun u : Fin R.length ↦ R[u].departure) with ⟨uMax, huMax_mem, huMax_eq⟩
  have hlt_dep : R[i].arrival < R[uMax].departure := by
    have hq : R[i].arrival < ffCloseTime hsort j := by exact_mod_cast hjclose
    have hclose : ffCloseTime hsort j = R[uMax].departure := huMax_eq
    exact hclose ▸ hq
  have huMax_ge : i.1 ≤ uMax.1 := by
    by_contra hlt_i
    have hget :=
      (firstFitAlg d).trace_placed_getElem R (le_of_lt i.2) le_rfl uMax.1 (not_le.mp hlt_i)
    have hitem := (firstFitAlg d).trace_placed_item R le_rfl uMax.1 uMax.2
    have hleni := (firstFitAlg d).trace_placed_length R (le_of_lt i.2)
    apply hnot_open
    refine ⟨((firstFitAlg d).trace R i.1).placed[uMax.1]'(by omega), List.getElem_mem _, ?_, ?_⟩
    · rw [← hget, ← (firstFitAlg d).binOf_eq_trace_placed, ← (firstFitAlg d).packing_assign_val]
      exact congrArg Fin.val (Finset.mem_filter.mp huMax_mem).2
    · have hdeq : (((firstFitAlg d).trace R i.1).placed[uMax.1]'(by omega)).1.departure =
          R[uMax].departure := by
        rw [← hget]
        exact congrArg Item.departure hitem
      rwa [hdeq]
  set T := (ffBinItems hsort j).filter (fun u ↦ i.1 ≤ u.1)
  have hTne : T.Nonempty := ⟨uMax, Finset.mem_filter.mpr ⟨huMax_mem, huMax_ge⟩⟩
  let k := T.min' hTne
  have hkT : k ∈ T := Finset.min'_mem T hTne
  have hk_j : k ∈ ffBinItems hsort j := (Finset.mem_filter.mp hkT).1
  have hk_ge : i.1 ≤ k.1 := (Finset.mem_filter.mp hkT).2
  have hj_lt_next : j.1 < ((firstFitAlg d).trace R k.1).nextBin := by
    have hk_ne_i : k ≠ i := by
      intro hki
      have h1 : ((firstFitAlg d).packing hsort).assign k = j := (Finset.mem_filter.mp hk_j).2
      have h2 : ((firstFitAlg d).packing hsort).assign i = b :=
        (Finset.mem_filter.mp (ffMinimalCover_subset_binItems hsort b hi)).2
      rw [hki, h2] at h1
      exact ne_of_lt hjb h1.symm
    have hi_lt_k : i.1 < k.1 := Nat.lt_of_le_of_ne hk_ge (fun heq ↦ hk_ne_i (Fin.ext heq.symm))
    have hget := (firstFitAlg d).trace_placed_getElem R (le_of_lt k.2) le_rfl i.1 hi_lt_k
    have hlenk := (firstFitAlg d).trace_placed_length R (le_of_lt k.2)
    have hb_lt := (firstFitAlg d).trace_bin_lt_nextBin hsort (le_of_lt k.2)
      (List.getElem_mem (l := ((firstFitAlg d).trace R k.1).placed) (n := i.1) (by omega))
    have hb_eq : (((firstFitAlg d).trace R k.1).placed[i.1]'(by omega)).2 = b.1 := by
      rw [← hget, ← (firstFitAlg d).binOf_eq_trace_placed, ← (firstFitAlg d).packing_assign_val]
      exact congrArg Fin.val (Finset.mem_filter.mp (ffMinimalCover_subset_binItems hsort b hi)).2
    rw [hb_eq] at hb_lt
    exact lt_trans hjb hb_lt
  -- Since `j` was already opened before step `k`, `j` must be open at `R[k].arrival`!
  -- Use `AnyFitAlgorithm.binActiveSet_eq_Ico`? Better: directly from `select` / `openBinsBefore`!
  have hopen_k : isBinOpenAt ((firstFitAlg d).trace R k.1).placed R[k].arrival j.1 := by
    have hk_bin : (firstFitAlg d).binOf R k = j.1 := by
      rw [← (firstFitAlg d).packing_assign_val]
      exact congrArg Fin.val (Finset.mem_filter.mp hk_j).2
    cases hsel : (firstFitAlg d).select
        ((openBinsBefore ((firstFitAlg d).trace R k.1) R[k]).map
          (fun x ↦ (x, binLoadAt ((firstFitAlg d).trace R k.1).placed R[k].arrival x)))
        R[k].size with
    | none =>
      have := (firstFitAlg d).binOf_eq_step_select_none R k hsel
      omega
    | some b' =>
      have hb'eq := (firstFitAlg d).binOf_eq_step_select_some R k hsel
      have hspec := (firstFitAlg d).select_spec
        ((openBinsBefore ((firstFitAlg d).trace R k.1) R[k]).map
          (fun x ↦ (x, binLoadAt ((firstFitAlg d).trace R k.1).placed R[k].arrival x)))
        R[k].size
      rw [hsel] at hspec
      rcases hspec with ⟨_, hmem_map, _⟩
      rcases List.mem_map.mp hmem_map with ⟨x, hx, hxeq⟩
      have hxj : x = j.1 := (congrArg Prod.fst hxeq).trans (hb'eq.symm.trans hk_bin)
      exact ((firstFitAlg d).openBinsBefore_mem_iff hsort k.2 j.1).mp (hxj ▸ hx)
  rcases hopen_k with ⟨p, hp, hpb, hdep_k⟩
  rcases List.getElem_of_mem hp with ⟨m, hm, rfl⟩
  have hlenk := (firstFitAlg d).trace_placed_length R (le_of_lt k.2)
  have hmlt : m < k.1 := by omega
  have hget := (firstFitAlg d).trace_placed_getElem R (le_of_lt k.2) le_rfl m hmlt
  have hitem := (firstFitAlg d).trace_placed_item R le_rfl m (by omega)
  let mFin : Fin R.length := ⟨m, by omega⟩
  have hm_j : mFin ∈ ffBinItems hsort j := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
    rw [(firstFitAlg d).packing_assign_val, (firstFitAlg d).binOf_eq_trace_placed, hget]
    exact hpb
  have hm_lt_i : m < i.1 := by
    by_contra hge_i
    have hmT : mFin ∈ T := Finset.mem_filter.mpr ⟨hm_j, not_lt.mp hge_i⟩
    have := Finset.min'_le T mFin hmT
    exact Nat.not_le.mpr hmlt this
  have hget_i := (firstFitAlg d).trace_placed_getElem R (le_of_lt i.2) le_rfl m hm_lt_i
  have hleni := (firstFitAlg d).trace_placed_length R (le_of_lt i.2)
  apply hnot_open
  refine ⟨((firstFitAlg d).trace R i.1).placed[m]'(by omega), List.getElem_mem _, ?_, ?_⟩
  · rw [← hget_i, hget]
    exact hpb
  · have harr_ik : R[i].arrival ≤ R[k].arrival := by
      rcases eq_or_lt_of_le hk_ge with heq | hlt
      · simp [heq]
      · exact List.pairwise_iff_getElem.mp hsort i.1 k.1 i.2 k.2 hlt
    have hdeq : (((firstFitAlg d).trace R i.1).placed[m]'(by omega)).1.departure =
        (((firstFitAlg d).trace R k.1).placed[m]'hm).1.departure := by
      rw [← hget_i, hget]
    rw [hdeq]
    exact lt_of_le_of_lt harr_ik hdep_k

/-- The blocking (supplier) bin `B(b, i)` for `i ∈ ffMinimalCover hsort b`: the largest-index bin
`< b` that is open when item `i` arrives. -/
public noncomputable def ffBlockingBin {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) (i : Fin R.length)
    (hi : i ∈ ffMinimalCover hsort b) : Fin ((firstFitAlg d).packing hsort).numBins :=
  (ffOpenEarlierBins hsort b i).max' (ffOpenEarlierBins_nonempty hsort b hi)

/-- Active items `R_{b, i}` in the blocking bin `B(b, i)` at the arrival of item `i`. -/
public noncomputable def ffBlockingActive {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) (i : Fin R.length)
    (hi : i ∈ ffMinimalCover hsort b) : Finset (Fin R.length) := by
  classical
  exact Finset.univ.filter (fun r ↦ r.1 < i.1 ∧
    (firstFitAlg d).binOf R r = (ffBlockingBin hsort b i hi).1 ∧ R[i].arrival < R[r].departure)

theorem mem_ffBlockingActive_iff {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) (i : Fin R.length)
    (hi : i ∈ ffMinimalCover hsort b) (r : Fin R.length) :
    r ∈ ffBlockingActive hsort b i hi ↔
      r.1 < i.1 ∧ (firstFitAlg d).binOf R r = (ffBlockingBin hsort b i hi).1 ∧
        R[i].arrival < R[r].departure := by
  classical
  simp [ffBlockingActive]

theorem ffBlockingBin_one_lt_norm {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((firstFitAlg d).packing hsort).numBins) (i : Fin R.length)
    (hi : i ∈ ffMinimalCover hsort b) :
    1 < ‖R[i].size + ∑ r ∈ ffBlockingActive hsort b i hi, R[r].size‖ := by
  have hmem := (mem_ffOpenEarlierBins_iff hsort b i (ffBlockingBin hsort b i hi)).mp
    (Finset.max'_mem (ffOpenEarlierBins hsort b i) (ffOpenEarlierBins_nonempty hsort b hi))
  have hB_lt : (ffBlockingBin hsort b i hi).1 < (firstFitAlg d).binOf R i := by
    have hlt_b : ffBlockingBin hsort b i hi < b := hmem.1
    have hbin_i : (firstFitAlg d).binOf R i = b.1 := by
      rw [← (firstFitAlg d).packing_assign_val]
      exact congrArg Fin.val (Finset.mem_filter.mp (ffMinimalCover_subset_binItems hsort b hi)).2
    rw [hbin_i]
    exact hlt_b
  have hB_open : isBinOpenAt ((firstFitAlg d).trace R i.1).placed R[i].arrival
      (ffBlockingBin hsort b i hi).1 := hmem.2
  rcases ff_not_fit_earlier_open hsort i hB_lt hB_open with ⟨c, hc⟩
  have hload : (∑ r ∈ ffBlockingActive hsort b i hi, R[r].size) c =
      binLoadAt ((firstFitAlg d).trace R i.1).placed R[i].arrival
        (ffBlockingBin hsort b i hi).1 c := by
    rw [Finset.sum_apply, (firstFitAlg d).binLoadAt_eq_finset_items R i _ c]
    rfl
  refine one_lt_norm_of_exists_coord_gt ?_ ⟨c, ?_⟩
  · intro c'
    simp only [Pi.add_apply, Finset.sum_apply]
    exact add_nonneg (R[i].size_nonneg c') (Finset.sum_nonneg fun r _ ↦ R[r].size_nonneg c')
  · simp only [Pi.add_apply, hload]
    linarith

/-! ### Claim 5 (`clm:ff-1`) and Claim 6 (`clm:ff-2`) -/

/-- Claim 5 (`clm:ff-1`): `∑_{b} ∑_{i ∈ R'_b} ‖s(r_i)‖_∞ * ℓ(P_{b, i}) ≤ d * opt R`. -/
theorem clm_ff_P_item_bound {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) :
    ∑ b : Fin ((firstFitAlg d).packing hsort).numBins,
      ∑ i ∈ ffMinimalCover hsort b, ‖R[i].size‖ * volume.real (ffPSlice hsort b i) ≤
        (d : ℝ) * opt R := by
  classical
  calc
    ∑ b : Fin ((firstFitAlg d).packing hsort).numBins,
        ∑ i ∈ ffMinimalCover hsort b, ‖R[i].size‖ * volume.real (ffPSlice hsort b i)
      ≤ ∑ b : Fin ((firstFitAlg d).packing hsort).numBins,
          ∑ i ∈ ffMinimalCover hsort b, ‖R[i].size‖ * (R[i].duration : ℝ) := by
        refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [← R[i].volume_real_activeInterval]
        exact MeasureTheory.measureReal_mono (ffPSlice_subset_activeInterval hsort b hi)
          R[i].volume_activeInterval_lt_top.ne
    _ ≤ ∑ b : Fin ((firstFitAlg d).packing hsort).numBins,
          ∑ i ∈ ffBinItems hsort b, ‖R[i].size‖ * (R[i].duration : ℝ) := by
        refine Finset.sum_le_sum fun b _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (ffMinimalCover_subset_binItems hsort b)
            fun i _ _ ↦ mul_nonneg (norm_nonneg _) (by exact_mod_cast le_of_lt R[i].duration_pos)
    _ = ∑ i : Fin R.length, ‖R[i].size‖ * (R[i].duration : ℝ) := by
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    _ ≤ (d : ℝ) * opt R := lem_lb_opt_utilization_mul R

/-- Claim 6 (`clm:ff-2`):
`∑_b ∑_{i ∈ R'_b} ‖s(R_{b,i})‖_∞ * ℓ(P_{b, i}) ≤ (μ + 1) * d * opt R`. -/
theorem clm_ff_P_blocking_bound {d : ℕ} {μ : ℚ} (hμ : 0 ≤ μ) {R : List (Item d)}
    (hR : IsValidInstance d μ R) :
    ∑ b : Fin ((firstFitAlg d).packing hR.1).numBins,
      ∑ i ∈ (ffMinimalCover hR.1 b).attach,
        ‖∑ r ∈ ffBlockingActive hR.1 b i.1 i.2, R[r].size‖ *
          volume.real (ffPSlice hR.1 b i.1) ≤
      ((μ : ℝ) + 1) * (d : ℝ) * opt R := by
  classical
  let m := ((firstFitAlg d).packing hR.1).numBins
  let inBlock : Fin m → Fin R.length → Fin R.length → Prop := fun b i r ↦
    ∃ hi : i ∈ ffMinimalCover hR.1 b, r ∈ ffBlockingActive hR.1 b i hi
  -- Step 1: apply triangle inequality and rewrite as double sum over `(b, i)` and `r`.
  have hstep1 :
      ∑ b : Fin m, ∑ i ∈ (ffMinimalCover hR.1 b).attach,
          ‖∑ r ∈ ffBlockingActive hR.1 b i.1 i.2, R[r].size‖ *
            volume.real (ffPSlice hR.1 b i.1) ≤
      ∑ r : Fin R.length, ‖R[r].size‖ *
        ∑ p ∈ (Finset.univ : Finset (Fin m × Fin R.length)).filter (fun p ↦ inBlock p.1 p.2 r),
          volume.real (ffPSlice hR.1 p.1 p.2) := by
    have htri : ∀ (b : Fin m) (i : { x // x ∈ ffMinimalCover hR.1 b }),
        ‖∑ r ∈ ffBlockingActive hR.1 b i.1 i.2, R[r].size‖ * volume.real (ffPSlice hR.1 b i.1) ≤
          ∑ r ∈ ffBlockingActive hR.1 b i.1 i.2,
            ‖R[r].size‖ * volume.real (ffPSlice hR.1 b i.1) := by
      intro b i
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) MeasureTheory.measureReal_nonneg
    calc
      ∑ b : Fin m, ∑ i ∈ (ffMinimalCover hR.1 b).attach,
          ‖∑ r ∈ ffBlockingActive hR.1 b i.1 i.2, R[r].size‖ *
            volume.real (ffPSlice hR.1 b i.1)
        ≤ ∑ b : Fin m, ∑ i ∈ (ffMinimalCover hR.1 b).attach,
            ∑ r ∈ ffBlockingActive hR.1 b i.1 i.2,
              ‖R[r].size‖ * volume.real (ffPSlice hR.1 b i.1) :=
          Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun i _ ↦ htri b i
      _ = ∑ p : Fin m × Fin R.length,
            ∑ r ∈ Finset.univ.filter (fun r : Fin R.length ↦ inBlock p.1 p.2 r),
              ‖R[r].size‖ * volume.real (ffPSlice hR.1 p.1 p.2) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hsub_eq :
              ∑ i ∈ ffMinimalCover hR.1 b,
                ∑ r ∈ Finset.univ.filter (fun r : Fin R.length ↦ inBlock b i r),
                  ‖R[r].size‖ * volume.real (ffPSlice hR.1 b i) =
              ∑ i : Fin R.length,
                ∑ r ∈ Finset.univ.filter (fun r : Fin R.length ↦ inBlock b i r),
                  ‖R[r].size‖ * volume.real (ffPSlice hR.1 b i) := by
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hni ↦ ?_
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            rcases (Finset.mem_filter.mp hr).2 with ⟨hi, _⟩
            exact (hni hi).elim
          rw [← hsub_eq, ← Finset.sum_attach (ffMinimalCover hR.1 b)]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, inBlock]
          exact ⟨fun hr ↦ ⟨i.2, hr⟩, fun ⟨_, hr⟩ ↦ hr⟩
      _ = ∑ r : Fin R.length,
            ∑ p ∈ (Finset.univ : Finset (Fin m × Fin R.length)).filter
              (fun p ↦ inBlock p.1 p.2 r),
              ‖R[r].size‖ * volume.real (ffPSlice hR.1 p.1 p.2) := by
          simp_rw [Finset.sum_filter]
          exact Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
  -- Step 2: for each fixed `r : Fin R.length`, slices `P_{b, i}` with `inBlock b i r` are
  -- pairwise disjoint and contained in `[a(r), e(r) + μ)`.
  have hper_r : ∀ r : Fin R.length,
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin R.length)).filter (fun p ↦ inBlock p.1 p.2 r),
        volume.real (ffPSlice hR.1 p.1 p.2) ≤ (R[r].duration : ℝ) + (μ : ℝ) := by
    intro r
    set Pr := (Finset.univ : Finset (Fin m × Fin R.length)).filter (fun p ↦ inBlock p.1 p.2 r)
    have hdisj : Set.Pairwise (↑Pr : Set (Fin m × Fin R.length))
        (fun p₁ p₂ ↦ Disjoint (ffPSlice hR.1 p₁.1 p₁.2) (ffPSlice hR.1 p₂.1 p₂.2)) := by
      -- Prove the asymmetric case `p₁.1 < p₂.1` once.
      have hdisj_lt : ∀ {b₁ b₂ : Fin m} {i₁ i₂ : Fin R.length},
          b₁ < b₂ → inBlock b₁ i₁ r → inBlock b₂ i₂ r →
          Disjoint (ffPSlice hR.1 b₁ i₁) (ffPSlice hR.1 b₂ i₂) := by
        intro b₁ b₂ i₁ i₂ h12 ⟨hi₁, hr₁⟩ ⟨hi₂, hr₂⟩
        have hB₁_eq : (ffBlockingBin hR.1 b₁ i₁ hi₁).1 = (firstFitAlg d).binOf R r :=
          ((mem_ffBlockingActive_iff hR.1 b₁ i₁ hi₁ r).mp hr₁).2.1.symm
        have hB₂_eq : (ffBlockingBin hR.1 b₂ i₂ hi₂).1 = (firstFitAlg d).binOf R r :=
          ((mem_ffBlockingActive_iff hR.1 b₂ i₂ hi₂ r).mp hr₂).2.1.symm
        have hB₁_lt_b₁ : ffBlockingBin hR.1 b₁ i₁ hi₁ < b₁ :=
          ((mem_ffOpenEarlierBins_iff hR.1 b₁ i₁ _).mp
            (Finset.max'_mem _ (ffOpenEarlierBins_nonempty hR.1 b₁ hi₁))).1
        have hB₂_lt_b₁ : ffBlockingBin hR.1 b₂ i₂ hi₂ < b₁ := by
          change (ffBlockingBin hR.1 b₂ i₂ hi₂).1 < b₁.1
          rw [hB₂_eq, ← hB₁_eq]
          exact hB₁_lt_b₁
        -- Therefore `b₁` cannot be open at step `i₂` (else `b₁ ≤ B(b₂, i₂)`, contradiction!).
        have hb₁_closed :
            ¬ isBinOpenAt ((firstFitAlg d).trace R i₂.1).placed R[i₂].arrival b₁.1 := by
          intro hopen
          have hb₁_mem : b₁ ∈ ffOpenEarlierBins hR.1 b₂ i₂ :=
            (mem_ffOpenEarlierBins_iff hR.1 b₂ i₂ b₁).mpr ⟨h12, hopen⟩
          have hle : b₁ ≤ ffBlockingBin hR.1 b₂ i₂ hi₂ := Finset.le_max' _ b₁ hb₁_mem
          exact not_le.mpr hB₂_lt_b₁ hle
        -- Hence every item in bin `b₁` (in particular `i₁`) has `R[i₁].departure ≤ R[i₂].arrival`.
        have hdep_le : R[i₁].departure ≤ R[i₂].arrival := by
          by_contra hgt
          push Not at hgt
          -- Show `i₁.1 < i₂.1` or else `b₁` was opened before `b₂` (hence before `i₂`) and
          -- `ffCloseTime b₁ ≥ R[i₁].departure > R[i₂].arrival`, forcing `b₁` open at `i₂`.
          have hi₁_bin : i₁ ∈ ffBinItems hR.1 b₁ := ffMinimalCover_subset_binItems hR.1 b₁ hi₁
          have hclose_gt : R[i₂].arrival < ffCloseTime hR.1 b₁ :=
            lt_of_lt_of_le hgt
              (Finset.le_sup' (f := fun u : Fin R.length ↦ R[u].departure) hi₁_bin)
          have hopen_le_arr : ffOpenTime hR.1 b₁ ≤ R[i₂].arrival :=
            le_trans (ffOpenTime_mono hR.1 h12) (ffMinimalCover_arrival_bounds hR.1 b₂ hi₂).1
          -- Since `R[i₂].arrival ∈ [ffOpenTime b₁, ffCloseTime b₁) = binActiveSet b₁`, some
          -- item `w` in bin `b₁` is active at `R[i₂].arrival`.
          have ht_in : (R[i₂].arrival : ℝ) ∈ ((firstFitAlg d).packing hR.1).binActiveSet b₁ := by
            rw [ff_binActiveSet_eq_Ico]
            exact ⟨by exact_mod_cast hopen_le_arr, by exact_mod_cast hclose_gt⟩
          rcases (Packing.mem_binActiveSet_iff _ _ _).mp ht_in with ⟨w, hw_bin, hw_int⟩
          -- If `w.1 < i₂.1`, then `w` directly witnesses `isBinOpenAt ... b₁.1`!
          by_cases hwlt : w.1 < i₂.1
          · have hget := (firstFitAlg d).trace_placed_getElem R (le_of_lt i₂.2) le_rfl w.1 hwlt
            have hitem := (firstFitAlg d).trace_placed_item R le_rfl w.1 w.2
            have hleni₂ := (firstFitAlg d).trace_placed_length R (le_of_lt i₂.2)
            apply hb₁_closed
            refine ⟨((firstFitAlg d).trace R i₂.1).placed[w.1]'(by omega),
              List.getElem_mem _, ?_, ?_⟩
            · rw [← hget, ← (firstFitAlg d).binOf_eq_trace_placed,
                ← (firstFitAlg d).packing_assign_val]
              exact congrArg Fin.val hw_bin
            · have hdeq : (((firstFitAlg d).trace R i₂.1).placed[w.1]'(by omega)).1.departure =
                  R[w].departure := by
                rw [← hget]
                exact congrArg Item.departure hitem
              rw [hdeq]
              exact_mod_cast hw_int.2
          · -- If `i₂.1 ≤ w.1`, pick the smallest item `k ≥ i₂` in `ffBinItems hR.1 b₁`.
            -- Just as in `ffOpenEarlierBins_nonempty`, `b₁ < b₂` means `b₁` was already opened
            -- before step `k`, so `b₁` was open at `R[k].arrival ≥ R[i₂].arrival`, giving an item
            -- `m < i₂` in `b₁` with `R[i₂].arrival ≤ R[k].arrival < R[m].departure`!
            have hw_mem : w ∈ ffBinItems hR.1 b₁ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_bin⟩
            set T := (ffBinItems hR.1 b₁).filter (fun u ↦ i₂.1 ≤ u.1)
            have hTne : T.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw_mem, not_lt.mp hwlt⟩⟩
            let k := T.min' hTne
            have hkT : k ∈ T := Finset.min'_mem T hTne
            have hk_b₁ : k ∈ ffBinItems hR.1 b₁ := (Finset.mem_filter.mp hkT).1
            have hk_ge : i₂.1 ≤ k.1 := (Finset.mem_filter.mp hkT).2
            have hk_ne_i₂ : k ≠ i₂ := by
              intro heq
              have h1 : ((firstFitAlg d).packing hR.1).assign k = b₁ :=
                (Finset.mem_filter.mp hk_b₁).2
              have h2 : ((firstFitAlg d).packing hR.1).assign i₂ = b₂ :=
                (Finset.mem_filter.mp (ffMinimalCover_subset_binItems hR.1 b₂ hi₂)).2
              rw [heq, h2] at h1
              exact ne_of_lt h12 h1.symm
            have hi₂_lt_k : i₂.1 < k.1 :=
              Nat.lt_of_le_of_ne hk_ge (fun heq ↦ hk_ne_i₂ (Fin.ext heq.symm))
            have hb₁_lt_next : b₁.1 < ((firstFitAlg d).trace R k.1).nextBin := by
              have hget :=
                (firstFitAlg d).trace_placed_getElem R (le_of_lt k.2) le_rfl i₂.1 hi₂_lt_k
              have hlenk := (firstFitAlg d).trace_placed_length R (le_of_lt k.2)
              have hb₂_lt := (firstFitAlg d).trace_bin_lt_nextBin hR.1 (le_of_lt k.2)
                (List.getElem_mem (l := ((firstFitAlg d).trace R k.1).placed)
                  (n := i₂.1) (by omega))
              have hb₂_eq : (((firstFitAlg d).trace R k.1).placed[i₂.1]'(by omega)).2 = b₂.1 := by
                rw [← hget, ← (firstFitAlg d).binOf_eq_trace_placed,
                  ← (firstFitAlg d).packing_assign_val]
                exact congrArg Fin.val
                  (Finset.mem_filter.mp (ffMinimalCover_subset_binItems hR.1 b₂ hi₂)).2
              rw [hb₂_eq] at hb₂_lt
              exact lt_trans h12 hb₂_lt
            have hopen_k : isBinOpenAt ((firstFitAlg d).trace R k.1).placed R[k].arrival b₁.1 := by
              have hk_bin : (firstFitAlg d).binOf R k = b₁.1 := by
                rw [← (firstFitAlg d).packing_assign_val]
                exact congrArg Fin.val (Finset.mem_filter.mp hk_b₁).2
              cases hsel : (firstFitAlg d).select
                  ((openBinsBefore ((firstFitAlg d).trace R k.1) R[k]).map
                    (fun x ↦ (x, binLoadAt ((firstFitAlg d).trace R k.1).placed R[k].arrival x)))
                  R[k].size with
              | none =>
                have := (firstFitAlg d).binOf_eq_step_select_none R k hsel
                omega
              | some b' =>
                have hb'eq := (firstFitAlg d).binOf_eq_step_select_some R k hsel
                have hspec := (firstFitAlg d).select_spec
                  ((openBinsBefore ((firstFitAlg d).trace R k.1) R[k]).map
                    (fun x ↦ (x, binLoadAt ((firstFitAlg d).trace R k.1).placed R[k].arrival x)))
                  R[k].size
                rw [hsel] at hspec
                rcases hspec with ⟨_, hmem_map, _⟩
                rcases List.mem_map.mp hmem_map with ⟨x, hx, hxeq⟩
                have hxb₁ : x = b₁.1 := (congrArg Prod.fst hxeq).trans (hb'eq.symm.trans hk_bin)
                exact ((firstFitAlg d).openBinsBefore_mem_iff hR.1 k.2 b₁.1).mp (hxb₁ ▸ hx)
            rcases hopen_k with ⟨p, hp, hpb, hdep_k⟩
            rcases List.getElem_of_mem hp with ⟨q, hq, rfl⟩
            have hlenk := (firstFitAlg d).trace_placed_length R (le_of_lt k.2)
            have hqlt : q < k.1 := by omega
            have hget := (firstFitAlg d).trace_placed_getElem R (le_of_lt k.2) le_rfl q hqlt
            let qFin : Fin R.length := ⟨q, by omega⟩
            have hq_b₁ : qFin ∈ ffBinItems hR.1 b₁ := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
              rw [(firstFitAlg d).packing_assign_val, (firstFitAlg d).binOf_eq_trace_placed, hget]
              exact hpb
            have hq_lt_i₂ : q < i₂.1 := by
              by_contra hge_i₂
              have := Finset.min'_le T qFin (Finset.mem_filter.mpr ⟨hq_b₁, not_lt.mp hge_i₂⟩)
              exact Nat.not_le.mpr hqlt this
            have hget_i₂ := (firstFitAlg d).trace_placed_getElem R (le_of_lt i₂.2) le_rfl q hq_lt_i₂
            have hleni₂ := (firstFitAlg d).trace_placed_length R (le_of_lt i₂.2)
            apply hb₁_closed
            refine ⟨((firstFitAlg d).trace R i₂.1).placed[q]'(by omega), List.getElem_mem _, ?_, ?_⟩
            · rw [← hget_i₂, hget]; exact hpb
            · have harr : R[i₂].arrival ≤ R[k].arrival := hR.arrival_mono (le_of_lt hi₂_lt_k)
              have hdeq : (((firstFitAlg d).trace R i₂.1).placed[q]'(by omega)).1.departure =
                  (((firstFitAlg d).trace R k.1).placed[q]'hq).1.departure := by
                rw [← hget_i₂, hget]
              rw [hdeq]
              exact lt_of_le_of_lt harr hdep_k
        rw [Set.disjoint_left]
        intro t ht₁ ht₂
        have ht₁_act := ffPSlice_subset_activeInterval hR.1 b₁ hi₁ ht₁
        have h1 : (R[i₁].departure : ℝ) ≤ (R[i₂].arrival : ℝ) := by exact_mod_cast hdep_le
        linarith [ht₁_act.2, ht₂.1]
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Finset.mem_coe] at hp₁ hp₂
      have hin₁ := (Finset.mem_filter.mp hp₁).2
      have hin₂ := (Finset.mem_filter.mp hp₂).2
      by_cases hb : p₁.1 = p₂.1
      · rcases p₁ with ⟨b₁, i₁⟩
        rcases p₂ with ⟨b₂, i₂⟩
        dsimp only at hb hne ⊢
        subst hb
        have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (congrArg (Prod.mk b₁) h)
        exact pairwise_disjoint_ffPSlice hR.1 b₁ hin₁.1 hin₂.1 hi_ne
      · rcases lt_or_gt_of_ne hb with hlt | hgt
        · exact hdisj_lt hlt hin₁ hin₂
        · exact (hdisj_lt hgt hin₂ hin₁).symm
    have hsub : (⋃ p ∈ Pr, ffPSlice hR.1 p.1 p.2) ⊆
        Set.Ico (R[r].arrival : ℝ) ((R[r].departure + μ : ℚ) : ℝ) := by
      intro t ht
      rcases Set.mem_iUnion₂.mp ht with ⟨p, hp, htp⟩
      rcases (Finset.mem_filter.mp hp).2 with ⟨hi, hr⟩
      obtain ⟨hr_lt_i, _, hi_lt_dep⟩ := (mem_ffBlockingActive_iff hR.1 p.1 p.2 hi r).mp hr
      have htp_act := ffPSlice_subset_activeInterval hR.1 p.1 hi htp
      have harr_le : R[r].arrival ≤ R[p.2].arrival := hR.arrival_mono (le_of_lt hr_lt_i)
      have hdur_le : R[p.2].duration ≤ μ := (hR.2 R[p.2] (List.getElem_mem p.2.2)).2
      have hdep_le : R[p.2].departure ≤ R[r].departure + μ := by
        have : R[p.2].departure - R[p.2].arrival ≤ μ := hdur_le
        linarith
      exact ⟨le_trans (by exact_mod_cast harr_le) htp_act.1,
        lt_of_lt_of_le htp_act.2 (by exact_mod_cast hdep_le)⟩
    have hfin_box : volume (Set.Ico (R[r].arrival : ℝ) ((R[r].departure + μ : ℚ) : ℝ)) ≠ ⊤ := by
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top.ne
    have hle_box : (R[r].arrival : ℝ) ≤ ((R[r].departure + μ : ℚ) : ℝ) := by
      exact_mod_cast le_trans (le_of_lt R[r].arrival_lt_departure) (le_add_of_nonneg_right hμ)
    calc
      ∑ p ∈ Pr, volume.real (ffPSlice hR.1 p.1 p.2)
        = volume.real (⋃ p ∈ Pr, ffPSlice hR.1 p.1 p.2) :=
          (MeasureTheory.measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico) fun p _ ↦ by
            rw [ffPSlice, Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne).symm
      _ ≤ volume.real (Set.Ico (R[r].arrival : ℝ) ((R[r].departure + μ : ℚ) : ℝ)) :=
          MeasureTheory.measureReal_mono hsub hfin_box
      _ = ((R[r].departure + μ : ℚ) : ℝ) - (R[r].arrival : ℝ) :=
          Real.volume_real_Ico_of_le hle_box
      _ = (R[r].duration : ℝ) + (μ : ℝ) := by
          rw [Item.duration_eq_sub]; push_cast; ring
  -- Step 3: combine Steps 1–2 with Lemma 1 (ii).
  have hμ_r : (0 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  calc
    ∑ b : Fin m, ∑ i ∈ (ffMinimalCover hR.1 b).attach,
        ‖∑ r ∈ ffBlockingActive hR.1 b i.1 i.2, R[r].size‖ * volume.real (ffPSlice hR.1 b i.1)
      ≤ ∑ r : Fin R.length, ‖R[r].size‖ *
          ∑ p ∈ (Finset.univ : Finset (Fin m × Fin R.length)).filter (fun p ↦ inBlock p.1 p.2 r),
            volume.real (ffPSlice hR.1 p.1 p.2) := hstep1
    _ ≤ ∑ r : Fin R.length, ‖R[r].size‖ * ((R[r].duration : ℝ) + (μ : ℝ)) :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hper_r r) (norm_nonneg _)
    _ ≤ ∑ r : Fin R.length, ‖R[r].size‖ * (((μ : ℝ) + 1) * (R[r].duration : ℝ)) := by
        refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have h1 : (1 : ℝ) ≤ (R[r].duration : ℝ) := by
          exact_mod_cast (hR.2 R[r] (List.getElem_mem r.2)).1
        nlinarith
    _ = ((μ : ℝ) + 1) * ∑ r : Fin R.length, ‖R[r].size‖ * (R[r].duration : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
    _ ≤ ((μ : ℝ) + 1) * ((d : ℝ) * opt R) :=
        mul_le_mul_of_nonneg_left (lem_lb_opt_utilization_mul R) (by linarith)
    _ = ((μ : ℝ) + 1) * (d : ℝ) * opt R := by ring

/-! ### Theorem 2 (`thm:ub-ff`): Competitive Ratio Upper Bound for First Fit -/

/-- Theorem 2 (`thm:ub-ff`): First Fit is `((μ + 2) * d + 1)`-competitive for the
MinUsageTime Dynamic Vector Bin Packing problem in `d` dimensions. -/
theorem thm_ub_ff (d : ℕ) {μ : ℚ} (hμ : 0 ≤ μ) :
    IsCompetitive (firstFitAlg d) μ (((μ : ℝ) + 2) * (d : ℝ) + 1) := by
  intro R hR
  rw [ff_cost_eq_P_add_Q hR.1]
  have hQ := clm_ff_Q_le_opt hR.1
  have hP1 := clm_ff_P_item_bound hR.1
  have hP2 := clm_ff_P_blocking_bound hμ hR
  -- Equation (8) (`eq:ff-cost-2`): split each slice via `1 < ‖s(r_i) + s(R_{b, i})‖_∞`.
  have hP : ∑ b : Fin ((firstFitAlg d).packing hR.1).numBins, volume.real (ffPSet hR.1 b) ≤
      (∑ b : Fin ((firstFitAlg d).packing hR.1).numBins,
        ∑ i ∈ ffMinimalCover hR.1 b, ‖R[i].size‖ * volume.real (ffPSlice hR.1 b i)) +
      (∑ b : Fin ((firstFitAlg d).packing hR.1).numBins,
        ∑ i ∈ (ffMinimalCover hR.1 b).attach,
          ‖∑ r ∈ ffBlockingActive hR.1 b i.1 i.2, R[r].size‖ *
            volume.real (ffPSlice hR.1 b i.1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [volume_real_ffPSet_eq_sum_slices hR.1 b]
    rw [← Finset.sum_attach (ffMinimalCover hR.1 b) (fun i ↦ volume.real (ffPSlice hR.1 b i)),
      ← Finset.sum_attach (ffMinimalCover hR.1 b)
        (fun i ↦ ‖R[i].size‖ * volume.real (ffPSlice hR.1 b i)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hgt := ffBlockingBin_one_lt_norm hR.1 b i.1 i.2
    have htri : 1 ≤ ‖R[i.1].size‖ + ‖∑ r ∈ ffBlockingActive hR.1 b i.1 i.2, R[r].size‖ :=
      le_trans (le_of_lt hgt) (norm_add_le _ _)
    have hnonneg : 0 ≤ volume.real (ffPSlice hR.1 b i.1) := MeasureTheory.measureReal_nonneg
    calc
      volume.real (ffPSlice hR.1 b i.1)
        = 1 * volume.real (ffPSlice hR.1 b i.1) := (one_mul _).symm
      _ ≤ (‖R[i.1].size‖ + ‖∑ r ∈ ffBlockingActive hR.1 b i.1 i.2, R[r].size‖) *
            volume.real (ffPSlice hR.1 b i.1) := mul_le_mul_of_nonneg_right htri hnonneg
      _ = ‖R[i.1].size‖ * volume.real (ffPSlice hR.1 b i.1) +
          ‖∑ r ∈ ffBlockingActive hR.1 b i.1 i.2, R[r].size‖ *
            volume.real (ffPSlice hR.1 b i.1) := add_mul _ _ _
  linarith

end Papers.arxiv_2304_08648
