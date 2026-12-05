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
# Upper Bound on the Competitive Ratio of Move To Front

This module formalizes Section 3 (`sec:mtf`) of Murhekar, Arbour, Mai, and Rao,
*"Dynamic Vector Bin Packing for Online Resource Allocation in the Cloud"* (`arXiv:2304.08648`).

## Main definitions

- `arrivedCount`: number of items arriving at or before time `t`.
- `mtfOpenListAt`, `mtfLeaderAt`: the Move To Front open-bin list and leader bin at time `t`.
- `mtfLeadingSet`, `mtfNonLeadingSet`, `mtfNonLeadingSlice`: decomposition of each bin's usage
  period into leading intervals (`P_{i,j}`) and demotion-indexed non-leading intervals (`Q_{i,j}`).

## Main results

- `clm_mtf_leading_le_opt` (Claim 1, `clm:P-int`): total length of leading intervals equals
  `span R ≤ opt R`.
- `clm_mtf_nonleading_trigger` (Claim 2, `clm:Q-int1`): trigger-item contribution to non-leading
  intervals is at most `μ * d * opt R`.
- `clm_mtf_nonleading_active` (Claim 3, `clm:Q-int2`): active-bin contribution to non-leading
  intervals is at most `(μ + 1) * d * opt R`.
- `thm_ub_mtf` (Theorem 1, `thm:ub-mtf`): Move To Front is `((2 * μ + 1) * d + 1)`-competitive,
  together with the `d = 1` specialization `thm_ub_mtf_one_dim` (`2 * μ + 2`).
-/

public section

namespace Papers.arxiv_2304_08648

open MeasureTheory Set
open scoped BigOperators

/-! ### Prefix Arrival Count and MTF Open-Bin List at Time `t` -/

/-- Number of items in `R` whose arrival time is at most `t`. -/
public noncomputable def arrivedCount {d : ℕ} (R : List (Item d)) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin R.length ↦ (R[i].arrival : ℝ) ≤ t)).card

theorem arrivedCount_le_length {d : ℕ} (R : List (Item d)) (t : ℝ) :
    arrivedCount R t ≤ R.length := by
  classical
  simpa [arrivedCount] using
    Finset.card_filter_le (Finset.univ : Finset (Fin R.length))
      (fun i ↦ (R[i].arrival : ℝ) ≤ t)

/-- On a sorted item list `R`, item `i` has arrived at or before `t` iff `i < arrivedCount R t`. -/
theorem arrival_le_iff_lt_arrivedCount {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) (t : ℝ) (i : Fin R.length) :
    (R[i].arrival : ℝ) ≤ t ↔ i.1 < arrivedCount R t := by
  classical
  set S : Finset (Fin R.length) := Finset.univ.filter (fun j ↦ (R[j].arrival : ℝ) ≤ t)
  change (R[i].arrival : ℝ) ≤ t ↔ i.1 < S.card
  have hdown : ∀ (a b : Fin R.length), a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hb
    · have hle : R[a].arrival ≤ R[b].arrival :=
        List.pairwise_iff_getElem.mp hsort a.1 b.1 a.2 b.2 hlt
      exact le_trans (by exact_mod_cast hle) hb
  have hS_eq : S = Finset.univ.filter (fun j : Fin R.length ↦ j.1 < S.card) := by
    by_contra hne
    have hex : ∃ j : Fin R.length, j.1 < S.card ∧ j ∉ S := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ.filter (fun j : Fin R.length ↦ j.1 < S.card) ⊆ S := by
        intro j hj
        exact hall j (Finset.mem_filter.mp hj).2
      have hcard_eq : (Finset.univ.filter (fun j : Fin R.length ↦ j.1 < S.card)).card = S.card := by
        have hle : S.card ≤ R.length := by
          simpa using Finset.card_le_univ S
        have hbij : (Finset.univ.filter (fun j : Fin R.length ↦ j.1 < S.card)).card =
            (Finset.univ : Finset (Fin S.card)).card := by
          refine Finset.card_bij
            (fun (j : Fin R.length)
                (hj : j ∈ Finset.univ.filter (fun j : Fin R.length ↦ j.1 < S.card)) ↦
              (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin S.card)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin S.card → ℕ) h)
          · intro x _
            exact ⟨⟨x.1, lt_of_lt_of_le x.2 hle⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Fin.ext rfl⟩
        simpa using hbij
      exact hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)).symm
    rcases hex with ⟨j, hjlt, hjnot⟩
    have hsub : S ⊆ Finset.univ.filter (fun k : Fin R.length ↦ k.1 < j.1) := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      exact hjnot (hdown j k (Nat.le_of_not_lt hge) hk)
    have hcard_le : S.card ≤ (Finset.univ.filter (fun k : Fin R.length ↦ k.1 < j.1)).card :=
      Finset.card_le_card hsub
    have hcard_j : (Finset.univ.filter (fun k : Fin R.length ↦ k.1 < j.1)).card = j.1 := by
      have hbij : (Finset.univ.filter (fun k : Fin R.length ↦ k.1 < j.1)).card =
          (Finset.univ : Finset (Fin j.1)).card := by
        refine Finset.card_bij
          (fun (k : Fin R.length) (hk : k ∈ Finset.univ.filter (fun k : Fin R.length ↦ k.1 < j.1)) ↦
            (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin j.1)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin j.1 → ℕ) h)
        · intro x _
          exact ⟨⟨x.1, lt_trans x.2 j.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Fin.ext rfl⟩
      simpa using hbij
    omega
  constructor
  · intro hi
    have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [hS_eq] at this
    exact (Finset.mem_filter.mp this).2
  · intro hi
    have : i ∈ Finset.univ.filter (fun j : Fin R.length ↦ j.1 < S.card) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [← hS_eq] at this
    exact (Finset.mem_filter.mp this).2

/-- Measurability of any set defined by a predicate on `(arrivedCount R t, activeIndices R t)`. -/
private theorem measurableSet_of_arrivedCount_activeIndices {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (P : ℕ → Finset (Fin R.length) → Prop) :
    MeasurableSet { t : ℝ | P (arrivedCount R t) (activeIndices R t) } := by
  classical
  have hcell : ∀ (k : ℕ) (S : Finset (Fin R.length)),
      MeasurableSet { t : ℝ | arrivedCount R t = k ∧ activeIndices R t = S } := by
    intro k S
    have hArr : MeasurableSet { t : ℝ | arrivedCount R t = k } := by
      by_cases hk : k ≤ R.length
      · have hEq : { t : ℝ | arrivedCount R t = k } =
            (⋂ i ∈ Finset.univ.filter (fun i : Fin R.length ↦ i.1 < k),
              Set.Ici (R[i].arrival : ℝ)) ∩
            (⋂ i ∈ Finset.univ.filter (fun i : Fin R.length ↦ k ≤ i.1),
              Set.Iio (R[i].arrival : ℝ)) := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter,
            Finset.mem_univ, true_and, Set.mem_Ici, Set.mem_Iio]
          constructor
          · rintro rfl
            refine ⟨fun i hi ↦ (arrival_le_iff_lt_arrivedCount hsort t i).mpr hi, fun i hi ↦ ?_⟩
            by_contra hnot
            have hlt := (arrival_le_iff_lt_arrivedCount hsort t i).mp (not_lt.mp hnot)
            omega
          · rintro ⟨h1, h2⟩
            have hle1 : k ≤ arrivedCount R t := by
              by_contra hlt
              have hk' : arrivedCount R t < R.length := lt_of_lt_of_le (not_le.mp hlt) hk
              have hle_arr := h1 ⟨arrivedCount R t, hk'⟩ (not_le.mp hlt)
              have := (arrival_le_iff_lt_arrivedCount hsort t ⟨arrivedCount R t, hk'⟩).mp hle_arr
              exact lt_irrefl _ this
            have hle2 : arrivedCount R t ≤ k := by
              by_contra hgt
              have hklt : k < R.length :=
                lt_of_lt_of_le (not_le.mp hgt) (arrivedCount_le_length R t)
              have hlt_arr := h2 ⟨k, hklt⟩ le_rfl
              have hle_arr := (arrival_le_iff_lt_arrivedCount hsort t ⟨k, hklt⟩).mpr (not_le.mp hgt)
              linarith
            omega
        rw [hEq]
        refine MeasurableSet.inter ?_ ?_
        · exact Finset.measurableSet_biInter _ fun _ _ ↦ measurableSet_Ici
        · exact Finset.measurableSet_biInter _ fun _ _ ↦ measurableSet_Iio
      · have hemp : { t : ℝ | arrivedCount R t = k } = ∅ := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          have := arrivedCount_le_length R t
          omega
        rw [hemp]
        exact MeasurableSet.empty
    have hAct : MeasurableSet { t : ℝ | activeIndices R t = S } := by
      have hEq : { t : ℝ | activeIndices R t = S } =
          (⋂ i ∈ S, R[i].activeInterval) ∩ (⋂ i ∈ Sᶜ, (R[i].activeInterval)ᶜ) := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl,
          Set.mem_compl_iff, Finset.ext_iff, mem_activeIndices_iff]
        constructor
        · intro h
          exact ⟨fun i hi ↦ (h i).mpr hi, fun i hi ht ↦ hi ((h i).mp ht)⟩
        · rintro ⟨h1, h2⟩ i
          exact ⟨fun ht ↦ by_contra fun hi ↦ h2 i hi ht, h1 i⟩
      rw [hEq]
      refine MeasurableSet.inter ?_ ?_
      · exact Finset.measurableSet_biInter S fun i _ ↦ R[i].measurableSet_activeInterval
      · exact Finset.measurableSet_biInter Sᶜ fun i _ ↦ R[i].measurableSet_activeInterval.compl
    exact hArr.inter hAct
  have hUnion : { t : ℝ | P (arrivedCount R t) (activeIndices R t) } =
      ⋃ k ∈ Finset.range (R.length + 1),
        ⋃ S ∈ (Finset.univ : Finset (Finset (Fin R.length))).filter (fun S ↦ P k S),
          { t : ℝ | arrivedCount R t = k ∧ activeIndices R t = S } := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · intro hP
      exact ⟨arrivedCount R t, Nat.lt_succ_of_le (arrivedCount_le_length R t),
        activeIndices R t, hP, rfl, rfl⟩
    · rintro ⟨k, _, S, hP, rfl, rfl⟩
      exact hP
  rw [hUnion]
  exact Finset.measurableSet_biUnion _ fun k _ ↦
    Finset.measurableSet_biUnion _ fun S _ ↦ hcell k S

/-- Open-bin list of Move To Front at real time `t` (in most-recently-used order). -/
public noncomputable def mtfOpenListAt {d : ℕ} (R : List (Item d)) (t : ℝ) : List ℕ := by
  classical
  let k := arrivedCount R t
  let st := (moveToFrontAlg d).trace R k
  exact st.openList.filter (fun b ↦ decide (∃ i ∈ activeIndices R t,
    (moveToFrontAlg d).binOf R i = b))

/-- Leader bin of Move To Front at real time `t` (front of `mtfOpenListAt R t`). -/
public noncomputable def mtfLeaderAt {d : ℕ} (R : List (Item d)) (t : ℝ) : Option ℕ :=
  (mtfOpenListAt R t).head?

/-- Leading time set of bin `b` under Move To Front (union of leading intervals `P_{i,j}`). -/
@[expose]
public def mtfLeadingSet {d : ℕ} (R : List (Item d)) (b : ℕ) : Set ℝ :=
  { t : ℝ | mtfLeaderAt R t = some b }

/-- Non-leading time set of bin `b` under Move To Front (union of `Q_{i,j}`). -/
@[expose]
public def mtfNonLeadingSet {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((moveToFrontAlg d).packing hsort).numBins) : Set ℝ :=
  { t : ℝ | t ∈ ((moveToFrontAlg d).packing hsort).binActiveSet b ∧ mtfLeaderAt R t ≠ some b.1 }

/-! ### MTF Trace Head Updates and Demotion Steps -/

private theorem mtf_trace_openList_head_succ {d : ℕ} (R : List (Item d))
    (s : Fin R.length) :
    ((moveToFrontAlg d).trace R (s.1 + 1)).openList.head? =
      some ((moveToFrontAlg d).binOf R s) := by
  rw [(moveToFrontAlg d).trace_openList_succ_eq R s, moveToFrontAlg_updateList]
  rfl

/-- Step `s` demotes bin `b` under Move To Front: `b` is at the front of `openBinsBefore`
just before step `s`, yet item `s` is placed into a different bin. -/
@[expose]
public def mtfDemotes {d : ℕ} (R : List (Item d)) (s : Fin R.length) (b : ℕ) : Prop :=
  (openBinsBefore ((moveToFrontAlg d).trace R s.1) R[s]).head? = some b ∧
    (moveToFrontAlg d).binOf R s ≠ b

/-- Active items already packed in bin `b` strictly before step `s` and active at `R[s].arrival`. -/
public noncomputable def mtfActiveInBinBefore {d : ℕ} (R : List (Item d)) (s : Fin R.length)
    (b : ℕ) : Finset (Fin R.length) := by
  classical
  exact Finset.univ.filter (fun i ↦ i.1 < s.1 ∧ (moveToFrontAlg d).binOf R i = b ∧
    R[s].arrival < R[i].departure)

theorem mem_mtfActiveInBinBefore_iff {d : ℕ} (R : List (Item d)) (s : Fin R.length)
    (b : ℕ) (i : Fin R.length) :
    i ∈ mtfActiveInBinBefore R s b ↔
      i.1 < s.1 ∧ (moveToFrontAlg d).binOf R i = b ∧ R[s].arrival < R[i].departure := by
  classical
  simp [mtfActiveInBinBefore]

/-- If step `s` demotes bin `b`, then item `R[s]` could not fit in bin `b` at step `s`,
so `1 < ‖R[s].size + ∑ i ∈ mtfActiveInBinBefore R s b, R[i].size‖`. -/
theorem mtfDemotes_one_lt_norm {d : ℕ} (R : List (Item d)) (s : Fin R.length) (b : ℕ)
    (hdem : mtfDemotes R s b) :
    1 < ‖R[s].size + ∑ i ∈ mtfActiveInBinBefore R s b, R[i].size‖ := by
  classical
  rcases hdem with ⟨hhead, hne⟩
  rcases List.head?_eq_some_iff.mp hhead with ⟨rest, hopenL⟩
  have hnotfit : ¬ ∀ j : Fin d,
      binLoadAt ((moveToFrontAlg d).trace R s.1).placed R[s].arrival b j + R[s].size j ≤ 1 := by
    intro hfit
    have hsel : (moveToFrontAlg d).select
        ((openBinsBefore ((moveToFrontAlg d).trace R s.1) R[s]).map
          (fun x ↦ (x, binLoadAt ((moveToFrontAlg d).trace R s.1).placed R[s].arrival x)))
        R[s].size = some b := by
      rw [hopenL, List.map_cons]
      exact moveToFrontAlg_select_cons_of_fit hfit
    exact hne ((moveToFrontAlg d).binOf_eq_step_select_some R s hsel)
  push Not at hnotfit
  rcases hnotfit with ⟨j, hj⟩
  have hload_eq : (∑ i ∈ mtfActiveInBinBefore R s b, R[i].size) j =
      binLoadAt ((moveToFrontAlg d).trace R s.1).placed R[s].arrival b j := by
    rw [Finset.sum_apply, (moveToFrontAlg d).binLoadAt_eq_finset_items R s b j]
    rfl
  refine one_lt_norm_of_exists_coord_gt ?_ ⟨j, ?_⟩
  · intro j'
    simp only [Pi.add_apply, Finset.sum_apply]
    exact add_nonneg (R[s].size_nonneg j') (Finset.sum_nonneg fun i _ ↦ R[i].size_nonneg j')
  · simp only [Pi.add_apply, hload_eq]
    linarith

/-- Non-leading time slice `Q_s` attributed to demotion step `s : Fin R.length`. -/
@[expose]
public def mtfNonLeadingSlice {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) (s : Fin R.length) : Set ℝ :=
  { t : ℝ | ∃ b : Fin ((moveToFrontAlg d).packing hsort).numBins,
      t ∈ mtfNonLeadingSet hsort b ∧
      mtfDemotes R s b.1 ∧
      s.1 < arrivedCount R t ∧
      ∀ s' : Fin R.length, s'.1 < arrivedCount R t → mtfDemotes R s' b.1 → s' ≤ s }

/-! ### Relating `mtfOpenListAt` to `binActiveSet` -/

theorem mem_mtfOpenListAt_iff {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) (t : ℝ) (b : ℕ) :
    b ∈ mtfOpenListAt R t ↔
      ∃ hb : b < ((moveToFrontAlg d).packing hsort).numBins,
        t ∈ ((moveToFrontAlg d).packing hsort).binActiveSet ⟨b, hb⟩ := by
  classical
  set k := arrivedCount R t
  have hk_le : k ≤ R.length := arrivedCount_le_length R t
  simp only [mtfOpenListAt, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, i, hi_act, hbi⟩
    have hlt : b < ((moveToFrontAlg d).packing hsort).numBins := by
      rw [AnyFitAlgorithm.packing_numBins, ← hbi]
      exact (moveToFrontAlg d).binOf_lt_nextBin hsort i
    refine ⟨hlt, (Packing.mem_binActiveSet_iff _ _ t).mpr
      ⟨i, ?_, (mem_activeIndices_iff R t i).mp hi_act⟩⟩
    exact Fin.ext (by rw [AnyFitAlgorithm.packing_assign_val]; exact hbi)
  · rintro ⟨hb, ht⟩
    rcases (Packing.mem_binActiveSet_iff _ _ t).mp ht with ⟨i, hi_bin, hi_act⟩
    have hbi : (moveToFrontAlg d).binOf R i = b := by
      rw [← (moveToFrontAlg d).packing_assign_val hsort i, hi_bin]
    have hi_lt_k : i.1 < k := (arrival_le_iff_lt_arrivedCount hsort t i).mp hi_act.1
    have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hi_lt_k
    have hmem_open : b ∈ ((moveToFrontAlg d).trace R k).openList := by
      rw [(moveToFrontAlg d).trace_mem_openList_iff hsort hk_le b,
        dite_eq_left_of_eq_true (eq_true hk_pos)]
      have hget := (moveToFrontAlg d).trace_placed_getElem R hk_le le_rfl i.1 hi_lt_k
      have hitem := (moveToFrontAlg d).trace_placed_item R le_rfl i.1 i.2
      have hlenk := (moveToFrontAlg d).trace_placed_length R hk_le
      refine ⟨((moveToFrontAlg d).trace R k).placed[i.1]'(by omega), List.getElem_mem _, ?_, ?_⟩
      · rw [← hget, ← (moveToFrontAlg d).binOf_eq_trace_placed R i]
        exact hbi
      · have hprev_le : ((R[k - 1]'(by omega)).arrival : ℝ) ≤ t :=
          (arrival_le_iff_lt_arrivedCount hsort t ⟨k - 1, by omega⟩).mpr (by
            change k - 1 < k; omega)
        have hdep_eq : (((moveToFrontAlg d).trace R k).placed[i.1]'(by omega)).1.departure =
            R[i].departure := by
          rw [← hget]
          exact congrArg Item.departure hitem
        rw [hdep_eq]
        exact_mod_cast lt_of_le_of_lt hprev_le hi_act.2
    exact ⟨hmem_open, i, (mem_activeIndices_iff R t i).mpr hi_act, hbi⟩

/-! ### Claim 1 (`clm:P-int`): Leading Intervals Partition `activeUnion R` -/

@[measurability]
theorem measurableSet_mtfLeadingSet {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) (b : ℕ) :
    MeasurableSet (mtfLeadingSet R b) := by
  classical
  exact measurableSet_of_arrivedCount_activeIndices hsort fun k S ↦
    (((moveToFrontAlg d).trace R k).openList.filter
      (fun x ↦ decide (∃ i ∈ S, (moveToFrontAlg d).binOf R i = x))).head? = some b

@[measurability]
theorem measurableSet_mtfNonLeadingSet {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((moveToFrontAlg d).packing hsort).numBins) :
    MeasurableSet (mtfNonLeadingSet hsort b) :=
  (((moveToFrontAlg d).packing hsort).measurableSet_binActiveSet b).diff
    (measurableSet_mtfLeadingSet hsort b.1)

@[measurability]
theorem measurableSet_mtfNonLeadingSlice {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) (s : Fin R.length) :
    MeasurableSet (mtfNonLeadingSlice hsort s) := by
  classical
  have hEq : mtfNonLeadingSlice hsort s =
      ⋃ b ∈ (Finset.univ : Finset (Fin ((moveToFrontAlg d).packing hsort).numBins)).filter
        (fun b ↦ mtfDemotes R s b.1),
        mtfNonLeadingSet hsort b ∩
          { t : ℝ | s.1 < arrivedCount R t ∧
            ∀ s' : Fin R.length, s'.1 < arrivedCount R t → mtfDemotes R s' b.1 → s' ≤ s } := by
    ext t
    simp only [mtfNonLeadingSlice, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_inter_iff]
    constructor
    · rintro ⟨b, hnl, hdem, hlt, hmax⟩
      exact ⟨b, hdem, hnl, hlt, hmax⟩
    · rintro ⟨b, hdem, hnl, hlt, hmax⟩
      exact ⟨b, hnl, hdem, hlt, hmax⟩
  rw [hEq]
  refine Finset.measurableSet_biUnion _ fun b _ ↦ (measurableSet_mtfNonLeadingSet hsort b).inter ?_
  exact measurableSet_of_arrivedCount_activeIndices hsort fun k _ ↦
    s.1 < k ∧ ∀ s' : Fin R.length, s'.1 < k → mtfDemotes R s' b.1 → s' ≤ s

/-- Claim 1 (`clm:P-int`): the total length of all Move To Front leading intervals equals
`span R` and is therefore at most `opt R`. -/
theorem clm_mtf_leading_eq_span {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) :
    ∑ b : Fin ((moveToFrontAlg d).packing hsort).numBins,
      volume.real (mtfLeadingSet R b.1) = span R := by
  have hdisj : Pairwise fun b₁ b₂ : Fin ((moveToFrontAlg d).packing hsort).numBins ↦
      Disjoint (mtfLeadingSet R b₁.1) (mtfLeadingSet R b₂.1) := by
    intro b₁ b₂ hne
    rw [Set.disjoint_left]
    intro t h1 h2
    simp only [mtfLeadingSet, Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact hne (Fin.ext (Option.some.inj h2))
  have hunion : (⋃ b : Fin ((moveToFrontAlg d).packing hsort).numBins, mtfLeadingSet R b.1) =
      activeUnion R := by
    ext t
    simp only [Set.mem_iUnion, mtfLeadingSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, hb⟩
      rcases List.head?_eq_some_iff.mp hb with ⟨tail, hL⟩
      have hmem : b.1 ∈ mtfOpenListAt R t := hL ▸ List.mem_cons_self
      rcases (mem_mtfOpenListAt_iff hsort t b.1).mp hmem with ⟨_, hact⟩
      rcases (Packing.mem_binActiveSet_iff _ _ t).mp hact with ⟨i, _, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro ht
      rcases Set.mem_iUnion.mp ht with ⟨i, hi⟩
      set b₀ := ((moveToFrontAlg d).packing hsort).assign i
      have hb₀_mem : b₀.1 ∈ mtfOpenListAt R t :=
        (mem_mtfOpenListAt_iff hsort t b₀.1).mpr
          ⟨b₀.2, (Packing.mem_binActiveSet_iff _ _ t).mpr ⟨i, rfl, hi⟩⟩
      cases hL : mtfOpenListAt R t with
      | nil => rw [hL] at hb₀_mem; exact (List.not_mem_nil hb₀_mem).elim
      | cons head tail =>
        have hhead_mem : head ∈ mtfOpenListAt R t := hL ▸ List.mem_cons_self
        rcases (mem_mtfOpenListAt_iff hsort t head).mp hhead_mem with ⟨hhead_lt, _⟩
        exact ⟨⟨head, hhead_lt⟩, by simp [mtfLeaderAt, hL]⟩
  have hfin : ∀ b : Fin ((moveToFrontAlg d).packing hsort).numBins,
      volume (mtfLeadingSet R b.1) ≠ ⊤ := fun b ↦ by
    have hsub : mtfLeadingSet R b.1 ⊆ activeUnion R := by
      rw [← hunion]
      exact Set.subset_iUnion (fun b : Fin ((moveToFrontAlg d).packing hsort).numBins ↦
        mtfLeadingSet R b.1) b
    exact (lt_of_le_of_lt (measure_mono hsub) (volume_activeUnion_lt_top R)).ne
  rw [span_eq_volume_real, ← hunion, MeasureTheory.measureReal_iUnion_fintype hdisj
    (fun b ↦ measurableSet_mtfLeadingSet hsort b.1) hfin]

/-- Claim 1 (`clm:P-int`): `∑_{i,j} ℓ(P_{i,j}) ≤ opt R`. -/
theorem clm_mtf_leading_le_opt {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) :
    ∑ b : Fin ((moveToFrontAlg d).packing hsort).numBins,
      volume.real (mtfLeadingSet R b.1) ≤ opt R := by
  rw [clm_mtf_leading_eq_span hsort]
  exact lem_lb_opt_span R

/-! ### Demotion Decomposition of Non-Leading Intervals -/

/-- Every non-leading time `t ∈ mtfNonLeadingSet hsort b` is preceded by a demotion step `u` of `b`
strictly after the last item packed into `b` before time `t`. -/
private theorem exists_demotion_after_last_pack {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((moveToFrontAlg d).packing hsort).numBins) {t : ℝ}
    (ht : t ∈ mtfNonLeadingSet hsort b) :
    let k := arrivedCount R t
    ∃ s : Fin R.length, s.1 < k ∧ mtfDemotes R s b.1 ∧
      ∀ i : Fin R.length, i.1 < k → (moveToFrontAlg d).binOf R i = b.1 → i.1 < s.1 := by
  classical
  intro k
  have hk_le : k ≤ R.length := arrivedCount_le_length R t
  set Sb : Finset (Fin R.length) :=
    Finset.univ.filter (fun i ↦ i.1 < k ∧ (moveToFrontAlg d).binOf R i = b.1)
  rcases (Packing.mem_binActiveSet_iff _ _ t).mp ht.1 with ⟨iAct, hiAct_bin, hiAct_int⟩
  have hiAct_k : iAct.1 < k := (arrival_le_iff_lt_arrivedCount hsort t iAct).mp hiAct_int.1
  have hiAct_b : (moveToFrontAlg d).binOf R iAct = b.1 := by
    rw [← (moveToFrontAlg d).packing_assign_val hsort iAct, hiAct_bin]
  have hSb_ne : Sb.Nonempty := ⟨iAct, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiAct_k, hiAct_b⟩⟩
  let s₀ : Fin R.length := Sb.max' hSb_ne
  have hs₀_mem : s₀ ∈ Sb := Finset.max'_mem Sb hSb_ne
  have hs₀_k : s₀.1 < k := (Finset.mem_filter.mp hs₀_mem).2.1
  have hs₀_b : (moveToFrontAlg d).binOf R s₀ = b.1 := (Finset.mem_filter.mp hs₀_mem).2.2
  have hiAct_le_s₀ : iAct.1 ≤ s₀.1 :=
    Finset.le_max' Sb iAct (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiAct_k, hiAct_b⟩)
  have hnot_head_k : ((moveToFrontAlg d).trace R k).openList.head? ≠ some b.1 := by
    intro hhead_k
    rcases List.head?_eq_some_iff.mp hhead_k with ⟨xs, hL⟩
    have hpred_b : decide (∃ i ∈ activeIndices R t, (moveToFrontAlg d).binOf R i = b.1) = true :=
      decide_eq_true ⟨iAct, (mem_activeIndices_iff R t iAct).mpr hiAct_int, hiAct_b⟩
    have hlead : mtfLeaderAt R t = some b.1 := by
      simp only [mtfLeaderAt, mtfOpenListAt, show arrivedCount R t = k from rfl, hL,
        List.filter_cons, hpred_b, ite_true, List.head?_cons]
    exact ht.2 hlead
  have hhead_s₀ : ((moveToFrontAlg d).trace R (s₀.1 + 1)).openList.head? = some b.1 := by
    rw [mtf_trace_openList_head_succ R s₀, hs₀_b]
  have hs₀_succ_lt : s₀.1 + 1 < k := by
    by_contra hge
    have heq : s₀.1 + 1 = k := by omega
    rw [heq] at hhead_s₀
    exact hnot_head_k hhead_s₀
  set U : Finset ℕ := (Finset.Ico (s₀.1 + 1) k).filter
    (fun u ↦ ((moveToFrontAlg d).trace R (u + 1)).openList.head? ≠ some b.1)
  have hUne : U.Nonempty := by
    refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    rwa [Nat.sub_add_cancel (by omega)]
  let u := U.min' hUne
  have hu_mem : u ∈ U := Finset.min'_mem U hUne
  have hu_ge : s₀.1 + 1 ≤ u := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu_mem).1).1
  have hu_lt : u < k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu_mem).1).2
  have hu_not_head : ((moveToFrontAlg d).trace R (u + 1)).openList.head? ≠ some b.1 :=
    (Finset.mem_filter.mp hu_mem).2
  have hu_head_before : ((moveToFrontAlg d).trace R u).openList.head? = some b.1 := by
    by_cases hbase : u = s₀.1 + 1
    · rw [hbase]; exact hhead_s₀
    · by_contra hne
      have hu1_mem : u - 1 ∈ U := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by rwa [Nat.sub_add_cancel (by omega)]⟩
      have := Finset.min'_le U (u - 1) hu1_mem
      omega
  let uFin : Fin R.length := ⟨u, lt_of_lt_of_le hu_lt hk_le⟩
  have huFin_val : uFin.1 = u := rfl
  have hb_open_u : isBinOpenAt ((moveToFrontAlg d).trace R u).placed R[uFin].arrival b.1 := by
    have hiAct_lt_u : iAct.1 < u := by omega
    have hget := (moveToFrontAlg d).trace_placed_getElem R (le_of_lt uFin.2) le_rfl iAct.1
      hiAct_lt_u
    have hitem := (moveToFrontAlg d).trace_placed_item R le_rfl iAct.1 iAct.2
    have hlenu : ((moveToFrontAlg d).trace R u).placed.length = u :=
      (moveToFrontAlg d).trace_placed_length R (le_of_lt uFin.2)
    refine ⟨((moveToFrontAlg d).trace R u).placed[iAct.1]'(by omega), List.getElem_mem _, ?_, ?_⟩
    · rw [← hget, ← (moveToFrontAlg d).binOf_eq_trace_placed R iAct]
      exact hiAct_b
    · have hu_arr_le : (R[uFin].arrival : ℝ) ≤ t :=
        (arrival_le_iff_lt_arrivedCount hsort t uFin).mpr hu_lt
      have hdep_eq : (((moveToFrontAlg d).trace R u).placed[iAct.1]'(by omega)).1.departure =
          R[iAct].departure := by
        rw [← hget]
        exact congrArg Item.departure hitem
      rw [hdep_eq]
      exact_mod_cast lt_of_le_of_lt hu_arr_le hiAct_int.2
  have hopenBefore_head :
      (openBinsBefore ((moveToFrontAlg d).trace R u) R[uFin]).head? = some b.1 := by
    rcases List.head?_eq_some_iff.mp hu_head_before with ⟨xs, hL⟩
    exact openBinsBefore_head?_cons_of_open hL hb_open_u
  have hu_bin_ne : (moveToFrontAlg d).binOf R uFin ≠ b.1 := by
    intro heq
    have hhead_u1 := mtf_trace_openList_head_succ R uFin
    rw [heq] at hhead_u1
    exact hu_not_head hhead_u1
  refine ⟨uFin, hu_lt, ⟨hopenBefore_head, hu_bin_ne⟩, fun i hik hib ↦ ?_⟩
  have hle_s₀ : i.1 ≤ s₀.1 :=
    Finset.le_max' Sb i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hib⟩)
  rw [huFin_val]
  omega

/-- Every non-leading time `t` belongs to `mtfNonLeadingSlice hsort s` for a unique step `s`. -/
theorem mtfNonLeadingSet_eq_biUnion_slices {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((moveToFrontAlg d).packing hsort).numBins) :
    mtfNonLeadingSet hsort b =
      ⋃ (s : Fin R.length) (_ : mtfDemotes R s b.1), mtfNonLeadingSlice hsort s := by
  classical
  ext t
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro ht
    set D : Finset (Fin R.length) :=
      Finset.univ.filter (fun s ↦ s.1 < arrivedCount R t ∧ mtfDemotes R s b.1)
    rcases exists_demotion_after_last_pack hsort b ht with ⟨s, hsk, hsdem, _⟩
    have hDne : D.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk, hsdem⟩⟩
    let sMax : Fin R.length := D.max' hDne
    have hsMax_mem : sMax ∈ D := Finset.max'_mem D hDne
    have hsMax_k : sMax.1 < arrivedCount R t := (Finset.mem_filter.mp hsMax_mem).2.1
    have hsMax_dem : mtfDemotes R sMax b.1 := (Finset.mem_filter.mp hsMax_mem).2.2
    refine ⟨sMax, hsMax_dem, b, ht, hsMax_dem, hsMax_k, fun s' hs'k hs'dem ↦ ?_⟩
    exact Finset.le_max' D s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'k, hs'dem⟩)
  · rintro ⟨s, hsdem, b', hnl', hsdem', _, _⟩
    have hbeq : b' = b := by
      ext
      have h1 := hsdem.1
      have h2 := hsdem'.1
      rw [h1] at h2
      exact (Option.some.inj h2).symm
    exact hbeq ▸ hnl'

/-- The non-leading slices `{mtfNonLeadingSlice hsort s | s}` for a fixed bin `b` are pairwise
disjoint. -/
theorem pairwise_disjoint_mtfNonLeadingSlice_bin {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival))
    (b : Fin ((moveToFrontAlg d).packing hsort).numBins) :
    Set.Pairwise { s : Fin R.length | mtfDemotes R s b.1 }
      (fun s₁ s₂ ↦ Disjoint (mtfNonLeadingSlice hsort s₁) (mtfNonLeadingSlice hsort s₂)) := by
  intro s₁ hs₁ s₂ hs₂ hne
  simp only [Set.mem_ofPred_eq] at hs₁ hs₂
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  rcases ht₁ with ⟨b₁, _, hdem₁, hlt₁, hmax₁⟩
  rcases ht₂ with ⟨b₂, _, hdem₂, hlt₂, hmax₂⟩
  have hb₁ : b₁.1 = b.1 := Option.some.inj (hdem₁.1.symm.trans hs₁.1)
  have hb₂ : b₂.1 = b.1 := Option.some.inj (hdem₂.1.symm.trans hs₂.1)
  have h12 : s₂ ≤ s₁ := hmax₁ s₂ hlt₂ (hb₁.symm ▸ hs₂)
  have h21 : s₁ ≤ s₂ := hmax₂ s₁ hlt₁ (hb₂.symm ▸ hs₁)
  exact hne (le_antisymm h21 h12)

/-- Every time `t ∈ mtfNonLeadingSlice hsort s` lies in `[R[s].arrival, R[s].arrival + μ)`. -/
theorem mtfNonLeadingSlice_subset_Ico {d : ℕ} {μ : ℚ} {R : List (Item d)}
    (hR : IsValidInstance d μ R) (s : Fin R.length) :
    mtfNonLeadingSlice hR.1 s ⊆
      Set.Ico (R[s].arrival : ℝ) ((R[s].arrival + μ : ℚ) : ℝ) := by
  intro t ht
  rcases ht with ⟨b, hnl, _, hlt_k, hmax⟩
  have hlo : (R[s].arrival : ℝ) ≤ t := (arrival_le_iff_lt_arrivedCount hR.1 t s).mpr hlt_k
  rcases (Packing.mem_binActiveSet_iff _ _ t).mp hnl.1 with ⟨i, hi_bin, hi_int⟩
  have hi_k : i.1 < arrivedCount R t := (arrival_le_iff_lt_arrivedCount hR.1 t i).mp hi_int.1
  have hi_b : (moveToFrontAlg d).binOf R i = b.1 := by
    rw [← (moveToFrontAlg d).packing_assign_val hR.1 i, hi_bin]
  rcases exists_demotion_after_last_pack hR.1 b hnl with ⟨u, hu_k, hu_dem, hu_gt⟩
  have hi_lt_u : i.1 < u.1 := hu_gt i hi_k hi_b
  have hu_le_s : u ≤ s := hmax u hu_k hu_dem
  have hi_lt_s : i.1 < s.1 := lt_of_lt_of_le hi_lt_u hu_le_s
  have hi_arr_le : R[i].arrival ≤ R[s].arrival := hR.arrival_mono (le_of_lt hi_lt_s)
  have hi_dur_le : R[i].duration ≤ μ := (hR.2 R[i] (List.getElem_mem i.2)).2
  have hdep_le : R[i].departure ≤ R[s].arrival + μ := by
    have : R[i].departure - R[i].arrival ≤ μ := hi_dur_le
    linarith
  exact ⟨hlo, lt_of_lt_of_le hi_int.2 (by exact_mod_cast hdep_le)⟩

theorem volume_real_mtfNonLeadingSlice_le_mu {d : ℕ} {μ : ℚ} (hμ : 0 ≤ μ) {R : List (Item d)}
    (hR : IsValidInstance d μ R) (s : Fin R.length) :
    volume.real (mtfNonLeadingSlice hR.1 s) ≤ (μ : ℝ) := by
  have hsub := mtfNonLeadingSlice_subset_Ico hR s
  have hle_arr : (R[s].arrival : ℝ) ≤ ((R[s].arrival + μ : ℚ) : ℝ) := by
    exact_mod_cast (le_add_of_nonneg_right hμ : R[s].arrival ≤ R[s].arrival + μ)
  have hfin : volume (Set.Ico (R[s].arrival : ℝ) ((R[s].arrival + μ : ℚ) : ℝ)) ≠ ⊤ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top.ne
  calc
    volume.real (mtfNonLeadingSlice hR.1 s)
      ≤ volume.real (Set.Ico (R[s].arrival : ℝ) ((R[s].arrival + μ : ℚ) : ℝ)) :=
        MeasureTheory.measureReal_mono hsub hfin
    _ = ((R[s].arrival + μ : ℚ) : ℝ) - (R[s].arrival : ℝ) := Real.volume_real_Ico_of_le hle_arr
    _ = (μ : ℝ) := by push_cast; ring

/-- Cost decomposition (Equation (3), `eq:mtf-cost`): MTF cost equals the sum of leading
lengths plus the sum of non-leading slice lengths. -/
theorem mtf_cost_eq_leading_add_slices {d : ℕ} {R : List (Item d)}
    (hsort : R.Pairwise (fun r₁ r₂ ↦ r₁.arrival ≤ r₂.arrival)) :
    ((moveToFrontAlg d).packing hsort).cost =
      (∑ b : Fin ((moveToFrontAlg d).packing hsort).numBins,
        volume.real (mtfLeadingSet R b.1)) +
      (∑ s : Fin R.length, volume.real (mtfNonLeadingSlice hsort s)) := by
  classical
  have hbin_split : ∀ b : Fin ((moveToFrontAlg d).packing hsort).numBins,
      ((moveToFrontAlg d).packing hsort).binSpan b =
        volume.real (mtfLeadingSet R b.1) + volume.real (mtfNonLeadingSet hsort b) := by
    intro b
    have hunion : ((moveToFrontAlg d).packing hsort).binActiveSet b =
        mtfLeadingSet R b.1 ∪ mtfNonLeadingSet hsort b := by
      ext t
      simp only [Set.mem_union, mtfLeadingSet, mtfNonLeadingSet, Set.mem_ofPred_eq]
      constructor
      · intro ht
        by_cases hl : mtfLeaderAt R t = some b.1
        · exact Or.inl hl
        · exact Or.inr ⟨ht, hl⟩
      · rintro (hl | ⟨ht, _⟩)
        · rcases List.head?_eq_some_iff.mp hl with ⟨_, hL⟩
          have hmem : b.1 ∈ mtfOpenListAt R t := hL ▸ List.mem_cons_self
          rcases (mem_mtfOpenListAt_iff hsort t b.1).mp hmem with ⟨_, hact⟩
          exact hact
        · exact ht
    have hdisj : Disjoint (mtfLeadingSet R b.1) (mtfNonLeadingSet hsort b) := by
      rw [Set.disjoint_left]
      intro t h1 h2
      exact h2.2 h1
    have hfin1 : volume (mtfLeadingSet R b.1) ≠ ⊤ := by
      have hsub : mtfLeadingSet R b.1 ⊆ ((moveToFrontAlg d).packing hsort).binActiveSet b := by
        rw [hunion]; exact Set.subset_union_left
      exact (lt_of_le_of_lt (measure_mono hsub)
        (((moveToFrontAlg d).packing hsort).volume_binActiveSet_lt_top b)).ne
    have hfin2 : volume (mtfNonLeadingSet hsort b) ≠ ⊤ := by
      have hsub : mtfNonLeadingSet hsort b ⊆ ((moveToFrontAlg d).packing hsort).binActiveSet b :=
        fun _ h ↦ h.1
      exact (lt_of_le_of_lt (measure_mono hsub)
        (((moveToFrontAlg d).packing hsort).volume_binActiveSet_lt_top b)).ne
    rw [Packing.binSpan_eq_volume_real, hunion,
      MeasureTheory.measureReal_union hdisj (measurableSet_mtfNonLeadingSet hsort b) hfin1 hfin2]
  have hslice_sum :
      ∑ b : Fin ((moveToFrontAlg d).packing hsort).numBins,
        volume.real (mtfNonLeadingSet hsort b) =
      ∑ s : Fin R.length, volume.real (mtfNonLeadingSlice hsort s) := by
    have hper_bin : ∀ b : Fin ((moveToFrontAlg d).packing hsort).numBins,
        volume.real (mtfNonLeadingSet hsort b) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin R.length ↦ mtfDemotes R s b.1),
            volume.real (mtfNonLeadingSlice hsort s) := by
      intro b
      have hbi : mtfNonLeadingSet hsort b =
          ⋃ s ∈ Finset.univ.filter (fun s : Fin R.length ↦ mtfDemotes R s b.1),
            mtfNonLeadingSlice hsort s := by
        rw [mtfNonLeadingSet_eq_biUnion_slices hsort b]
        ext t
        simp [Finset.mem_filter]
      rw [hbi]
      refine MeasureTheory.measureReal_biUnion_finset
        ((pairwise_disjoint_mtfNonLeadingSlice_bin hsort b).mono fun s hs ↦
          (Finset.mem_filter.mp hs).2)
        (fun s _ ↦ measurableSet_mtfNonLeadingSlice hsort s) fun s hs ↦ ?_
      have hsub : mtfNonLeadingSlice hsort s ⊆ mtfNonLeadingSet hsort b := by
        rw [hbi]
        exact Set.subset_biUnion_of_mem hs
      have hfin_nl : volume (mtfNonLeadingSet hsort b) < ⊤ :=
        lt_of_le_of_lt (measure_mono fun _ h ↦ h.1)
          (((moveToFrontAlg d).packing hsort).volume_binActiveSet_lt_top b)
      exact (lt_of_le_of_lt (measure_mono hsub) hfin_nl).ne
    calc
      ∑ b : Fin ((moveToFrontAlg d).packing hsort).numBins,
          volume.real (mtfNonLeadingSet hsort b)
        = ∑ b : Fin ((moveToFrontAlg d).packing hsort).numBins,
            ∑ s ∈ Finset.univ.filter (fun s : Fin R.length ↦ mtfDemotes R s b.1),
              volume.real (mtfNonLeadingSlice hsort s) :=
          Finset.sum_congr rfl fun b _ ↦ hper_bin b
      _ = ∑ s : Fin R.length,
            ∑ b ∈ Finset.univ.filter
              (fun b : Fin ((moveToFrontAlg d).packing hsort).numBins ↦ mtfDemotes R s b.1),
              volume.real (mtfNonLeadingSlice hsort s) := by
          simp_rw [Finset.sum_filter]
          exact Finset.sum_comm
      _ = ∑ s : Fin R.length, volume.real (mtfNonLeadingSlice hsort s) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          set B := (Finset.univ : Finset (Fin ((moveToFrontAlg d).packing hsort).numBins)).filter
            (fun b ↦ mtfDemotes R s b.1)
          by_cases hB : B = ∅
          · rw [hB, Finset.sum_empty]
            have hemp : mtfNonLeadingSlice hsort s = ∅ := by
              ext t
              simp only [mtfNonLeadingSlice, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨b, _, hdem, _, _⟩
              have : b ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdem⟩
              rw [hB] at this
              exact Finset.notMem_empty b this
            simp [hemp]
          · rcases Finset.nonempty_iff_ne_empty.mpr hB with ⟨b₀, hb₀⟩
            have hBeq : B = {b₀} := by
              ext b
              simp only [Finset.mem_singleton]
              constructor
              · intro hb
                have h1 := (Finset.mem_filter.mp hb).2.1
                have h2 := (Finset.mem_filter.mp hb₀).2.1
                rw [h1] at h2
                exact Fin.ext (Option.some.inj h2)
              · rintro rfl; exact hb₀
            rw [hBeq, Finset.sum_singleton]
  rw [Packing.cost_eq_sum_binSpan]
  simp_rw [hbin_split]
  rw [Finset.sum_add_distrib, hslice_sum]

/-! ### Claim 2 (`clm:Q-int1`) and Claim 3 (`clm:Q-int2`) -/

/-- Claim 2 (`clm:Q-int1`): `∑_{s} ‖s(r_s)‖_∞ * ℓ(Q_s) ≤ μ * d * opt R`. -/
theorem clm_mtf_nonleading_trigger {d : ℕ} {μ : ℚ} (hμ : 0 ≤ μ) {R : List (Item d)}
    (hR : IsValidInstance d μ R) :
    ∑ s : Fin R.length, ‖R[s].size‖ * volume.real (mtfNonLeadingSlice hR.1 s) ≤
      (μ : ℝ) * (d : ℝ) * opt R := by
  have hμ_r : (0 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  calc
    ∑ s : Fin R.length, ‖R[s].size‖ * volume.real (mtfNonLeadingSlice hR.1 s)
      ≤ ∑ s : Fin R.length, ‖R[s].size‖ * (μ : ℝ) :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (volume_real_mtfNonLeadingSlice_le_mu hμ hR s) (norm_nonneg _)
    _ = (μ : ℝ) * ∑ s : Fin R.length, ‖R[s].size‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    _ ≤ (μ : ℝ) * ∑ s : Fin R.length, ‖R[s].size‖ * (R[s].duration : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) hμ_r
        have h1 : (1 : ℝ) ≤ (R[s].duration : ℝ) := by
          exact_mod_cast (hR.2 R[s] (List.getElem_mem s.2)).1
        exact le_mul_of_one_le_right (norm_nonneg _) h1
    _ ≤ (μ : ℝ) * ((d : ℝ) * opt R) :=
        mul_le_mul_of_nonneg_left (lem_lb_opt_utilization_mul R) hμ_r
    _ = (μ : ℝ) * (d : ℝ) * opt R := by ring

/-- Active-bin vector at demotion step `s` (zero if step `s` demotes no bin). -/
public noncomputable def mtfDemotedActiveVec {d : ℕ} (R : List (Item d)) (s : Fin R.length) :
    Fin d → ℝ :=
  match (openBinsBefore ((moveToFrontAlg d).trace R s.1) R[s]).head? with
  | some b => ∑ i ∈ mtfActiveInBinBefore R s b, R[i].size
  | none => 0

theorem mtfDemotedActiveVec_eq_of_demotes {d : ℕ} (R : List (Item d)) (s : Fin R.length) (b : ℕ)
    (hdem : mtfDemotes R s b) :
    mtfDemotedActiveVec R s = ∑ i ∈ mtfActiveInBinBefore R s b, R[i].size := by
  unfold mtfDemotedActiveVec
  have hh : (openBinsBefore ((moveToFrontAlg d).trace R s.1) R[s]).head? = some b := hdem.1
  rw [hh]

/-- Claim 3 (`clm:Q-int2`): `∑_{s} ‖s(R_s)‖_∞ * ℓ(Q_s) ≤ (μ + 1) * d * opt R`. -/
theorem clm_mtf_nonleading_active {d : ℕ} {μ : ℚ} (hμ : 0 ≤ μ) {R : List (Item d)}
    (hR : IsValidInstance d μ R) :
    ∑ s : Fin R.length, ‖mtfDemotedActiveVec R s‖ * volume.real (mtfNonLeadingSlice hR.1 s) ≤
      ((μ : ℝ) + 1) * (d : ℝ) * opt R := by
  classical
  have hμ_r : (0 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  let inDem : Fin R.length → Fin R.length → Prop := fun s i ↦
    mtfDemotes R s ((moveToFrontAlg d).binOf R i) ∧
      i ∈ mtfActiveInBinBefore R s ((moveToFrontAlg d).binOf R i)
  have htri : ∀ s : Fin R.length,
      ‖mtfDemotedActiveVec R s‖ * volume.real (mtfNonLeadingSlice hR.1 s) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin R.length ↦ inDem s i),
          ‖R[i].size‖ * volume.real (mtfNonLeadingSlice hR.1 s) := by
    intro s
    by_cases hne : (mtfNonLeadingSlice hR.1 s).Nonempty
    · rcases hne with ⟨t₀, b, _, hdem, _, _⟩
      have hvec := mtfDemotedActiveVec_eq_of_demotes R s b.1 hdem
      have hset : Finset.univ.filter (fun i : Fin R.length ↦ inDem s i) =
          mtfActiveInBinBefore R s b.1 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, inDem,
          mem_mtfActiveInBinBefore_iff]
        constructor
        · rintro ⟨hdem_i, hilt, hdep⟩
          have hbeq : (moveToFrontAlg d).binOf R i = b.1 :=
            Option.some.inj (hdem_i.1.symm.trans hdem.1)
          exact ⟨hilt, hbeq, hdep⟩
        · rintro ⟨hilt, hbeq, hdep⟩
          exact ⟨hbeq.symm ▸ hdem, hilt, hdep⟩
      rw [hvec, hset, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) MeasureTheory.measureReal_nonneg
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hper_item : ∀ i : Fin R.length,
      ∑ s ∈ Finset.univ.filter (fun s : Fin R.length ↦ inDem s i),
        volume.real (mtfNonLeadingSlice hR.1 s) ≤ (R[i].duration : ℝ) + (μ : ℝ) := by
    intro i
    set Si := Finset.univ.filter
      (fun s : Fin R.length ↦ inDem s i ∧ (mtfNonLeadingSlice hR.1 s).Nonempty)
    have hEq_Si : ∑ s ∈ Finset.univ.filter (fun s : Fin R.length ↦ inDem s i),
        volume.real (mtfNonLeadingSlice hR.1 s) =
        ∑ s ∈ Si, volume.real (mtfNonLeadingSlice hR.1 s) := by
      symm
      refine Finset.sum_subset (fun s hs ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.1⟩) fun s hs hnot ↦ ?_
      have hemp : mtfNonLeadingSlice hR.1 s = ∅ := by
        by_contra hne'
        exact hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2, Set.nonempty_iff_ne_empty.mpr hne'⟩)
      simp [hemp]
    rw [hEq_Si]
    by_cases hSi : Si = ∅
    · rw [hSi, Finset.sum_empty]
      have hdur : (0 : ℝ) ≤ (R[i].duration : ℝ) := by exact_mod_cast le_of_lt R[i].duration_pos
      linarith
    · have hSne : Si.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSi
      let sMax : Fin R.length := Si.max' hSne
      have hsMax_mem : sMax ∈ Si := Finset.max'_mem Si hSne
      have hsMax_in : inDem sMax i := (Finset.mem_filter.mp hsMax_mem).2.1
      rw [← Finset.add_sum_erase Si _ hsMax_mem, add_comm]
      have hlast : volume.real (mtfNonLeadingSlice hR.1 sMax) ≤ (μ : ℝ) :=
        volume_real_mtfNonLeadingSlice_le_mu hμ hR sMax
      have hsub_all : (⋃ s ∈ Si.erase sMax, mtfNonLeadingSlice hR.1 s) ⊆ R[i].activeInterval := by
        intro t ht
        simp only [Set.mem_iUnion, exists_prop] at ht
        rcases ht with ⟨s, hs_er, ht_s⟩
        rcases Finset.mem_erase.mp hs_er with ⟨hs_ne, hs_Si⟩
        have hs_in : inDem s i := (Finset.mem_filter.mp hs_Si).2.1
        have hs_lt_max : s < sMax := lt_of_le_of_ne (Finset.le_max' Si s hs_Si) hs_ne
        rcases ht_s with ⟨b, _, hdem_s, hs_lt_k, hmax_s⟩
        have hb_eq : b.1 = (moveToFrontAlg d).binOf R i :=
          Option.some.inj (hdem_s.1.symm.trans hs_in.1.1)
        have hi_lt_s : i.1 < s.1 := ((mem_mtfActiveInBinBefore_iff R s _ i).mp hs_in.2).1
        have hlo : (R[i].arrival : ℝ) ≤ t := by
          have h1 : R[i].arrival ≤ R[s].arrival := hR.arrival_mono (le_of_lt hi_lt_s)
          have h2 : (R[s].arrival : ℝ) ≤ t := (arrival_le_iff_lt_arrivedCount hR.1 t s).mpr hs_lt_k
          exact le_trans (by exact_mod_cast h1) h2
        have hlt_arr_max : t < (R[sMax].arrival : ℝ) := by
          by_contra hge
          have hmax_k : sMax.1 < arrivedCount R t :=
            (arrival_le_iff_lt_arrivedCount hR.1 t sMax).mp (not_lt.mp hge)
          have hle := hmax_s sMax hmax_k (hb_eq.symm ▸ hsMax_in.1)
          exact not_le.mpr hs_lt_max hle
        have hmax_dep : R[sMax].arrival < R[i].departure :=
          ((mem_mtfActiveInBinBefore_iff R sMax _ i).mp hsMax_in.2).2.2
        exact ⟨hlo, lt_trans hlt_arr_max (by exact_mod_cast hmax_dep)⟩
      have hdisj : Set.Pairwise (↑(Si.erase sMax) : Set (Fin R.length))
          (fun s₁ s₂ ↦ Disjoint (mtfNonLeadingSlice hR.1 s₁) (mtfNonLeadingSlice hR.1 s₂)) := by
        let bFin : Fin ((moveToFrontAlg d).packing hR.1).numBins :=
          ((moveToFrontAlg d).packing hR.1).assign i
        refine (pairwise_disjoint_mtfNonLeadingSlice_bin hR.1 bFin).mono ?_
        intro s hs
        rw [Finset.mem_coe, Finset.mem_erase] at hs
        have hbval : bFin.1 = (moveToFrontAlg d).binOf R i :=
          (moveToFrontAlg d).packing_assign_val hR.1 i
        change mtfDemotes R s bFin.1
        rw [hbval]
        exact (Finset.mem_filter.mp hs.2).2.1.1
      have hrest : ∑ s ∈ Si.erase sMax, volume.real (mtfNonLeadingSlice hR.1 s) ≤
          (R[i].duration : ℝ) := by
        rw [← MeasureTheory.measureReal_biUnion_finset hdisj
          (fun s _ ↦ measurableSet_mtfNonLeadingSlice hR.1 s)
          (fun s hs ↦ (lt_of_le_of_lt (measure_mono (Set.Subset.trans
            (Set.subset_biUnion_of_mem hs) hsub_all)) R[i].volume_activeInterval_lt_top).ne)]
        rw [← R[i].volume_real_activeInterval]
        exact MeasureTheory.measureReal_mono hsub_all R[i].volume_activeInterval_lt_top.ne
      linarith
  calc
    ∑ s : Fin R.length, ‖mtfDemotedActiveVec R s‖ * volume.real (mtfNonLeadingSlice hR.1 s)
      ≤ ∑ s : Fin R.length, ∑ i ∈ Finset.univ.filter (fun i : Fin R.length ↦ inDem s i),
          ‖R[i].size‖ * volume.real (mtfNonLeadingSlice hR.1 s) :=
        Finset.sum_le_sum fun s _ ↦ htri s
    _ = ∑ i : Fin R.length, ∑ s ∈ Finset.univ.filter (fun s : Fin R.length ↦ inDem s i),
          ‖R[i].size‖ * volume.real (mtfNonLeadingSlice hR.1 s) := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
    _ = ∑ i : Fin R.length, ‖R[i].size‖ *
          ∑ s ∈ Finset.univ.filter (fun s : Fin R.length ↦ inDem s i),
            volume.real (mtfNonLeadingSlice hR.1 s) := by
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i : Fin R.length, ‖R[i].size‖ * ((R[i].duration : ℝ) + (μ : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hper_item i) (norm_nonneg _)
    _ ≤ ∑ i : Fin R.length, ‖R[i].size‖ * (((μ : ℝ) + 1) * (R[i].duration : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have h1 : (1 : ℝ) ≤ (R[i].duration : ℝ) := by
          exact_mod_cast (hR.2 R[i] (List.getElem_mem i.2)).1
        nlinarith
    _ = ((μ : ℝ) + 1) * ∑ i : Fin R.length, ‖R[i].size‖ * (R[i].duration : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ((μ : ℝ) + 1) * ((d : ℝ) * opt R) :=
        mul_le_mul_of_nonneg_left (lem_lb_opt_utilization_mul R) (by linarith)
    _ = ((μ : ℝ) + 1) * (d : ℝ) * opt R := by ring

/-! ### Theorem 1 (`thm:ub-mtf`): Competitive Ratio Upper Bound for Move To Front -/

/-- Theorem 1 (`thm:ub-mtf`): Move To Front is `((2 * μ + 1) * d + 1)`-competitive for the
MinUsageTime Dynamic Vector Bin Packing problem in `d` dimensions. -/
theorem thm_ub_mtf (d : ℕ) {μ : ℚ} (hμ : 0 ≤ μ) :
    IsCompetitive (moveToFrontAlg d) μ ((2 * (μ : ℝ) + 1) * (d : ℝ) + 1) := by
  intro R hR
  rw [mtf_cost_eq_leading_add_slices hR.1]
  have h1 := clm_mtf_leading_le_opt hR.1
  have h2 := clm_mtf_nonleading_trigger hμ hR
  have h3 := clm_mtf_nonleading_active hμ hR
  have hQ : ∑ s : Fin R.length, volume.real (mtfNonLeadingSlice hR.1 s) ≤
      (∑ s : Fin R.length, ‖R[s].size‖ * volume.real (mtfNonLeadingSlice hR.1 s)) +
      (∑ s : Fin R.length, ‖mtfDemotedActiveVec R s‖ *
        volume.real (mtfNonLeadingSlice hR.1 s)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    by_cases hne : (mtfNonLeadingSlice hR.1 s).Nonempty
    · rcases hne with ⟨_, b, _, hdem, _, _⟩
      have hgt : 1 < ‖R[s].size + mtfDemotedActiveVec R s‖ := by
        rw [mtfDemotedActiveVec_eq_of_demotes R s b.1 hdem]
        exact mtfDemotes_one_lt_norm R s b.1 hdem
      have htri : 1 ≤ ‖R[s].size‖ + ‖mtfDemotedActiveVec R s‖ :=
        le_trans (le_of_lt hgt) (norm_add_le _ _)
      have hnonneg : 0 ≤ volume.real (mtfNonLeadingSlice hR.1 s) :=
        MeasureTheory.measureReal_nonneg
      calc
        volume.real (mtfNonLeadingSlice hR.1 s)
          = 1 * volume.real (mtfNonLeadingSlice hR.1 s) := (one_mul _).symm
        _ ≤ (‖R[s].size‖ + ‖mtfDemotedActiveVec R s‖) *
              volume.real (mtfNonLeadingSlice hR.1 s) :=
            mul_le_mul_of_nonneg_right htri hnonneg
        _ = ‖R[s].size‖ * volume.real (mtfNonLeadingSlice hR.1 s) +
            ‖mtfDemotedActiveVec R s‖ * volume.real (mtfNonLeadingSlice hR.1 s) :=
            add_mul _ _ _
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  linarith

/-- One-dimensional corollary of Theorem 1 (Section 3, p. 5): for `d = 1`, Move To Front has
competitive ratio at most `2 * μ + 2`, improving upon `6 * μ + 7`. -/
theorem thm_ub_mtf_one_dim {μ : ℚ} (hμ : 0 ≤ μ) :
    IsCompetitive (moveToFrontAlg 1) μ (2 * (μ : ℝ) + 2) := by
  intro R hR
  have h := thm_ub_mtf 1 hμ R hR
  have hcast : ((2 * (μ : ℝ) + 1) * ((1 : ℕ) : ℝ) + 1) = 2 * (μ : ℝ) + 2 := by
    push_cast; ring
  rwa [hcast] at h

end Papers.arxiv_2304_08648
